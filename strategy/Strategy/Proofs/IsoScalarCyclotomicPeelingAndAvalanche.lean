module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factors
public import Assumptions.Helpers
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm
public import Strategy.Proofs.CyclotomicInDegreeBarrier
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Front 1 (Unconditional Core) — Iso-Scalar Cyclotomic Peeling & `ℓ`-Avalanche

100% unconditional, pure `ℕ` / `ZMod` formalization (zero `ℝ`, zero `sorry`, zero `axiom`,
zero new global `instance`) of the unconditional Wall-1 barriers:
1. `sigma_prime_pow_lt_two_mul_pow` & `iso_scalar_omega_le_and_lt_two_max`;
2. `iso_scalar_cyclotomic_max_barrier` & `iso_scalar_multicolor_max_barrier`;
3. `iso_scalar_dyadic_bandwidth_peeling` (`L_q = 1` on `A_clean`);
4. `opn_uniform_exp_ell_avalanche` & `opn_two_prime_exp_forced_bipartite`;
5. `wall1_peeling_avalanche_antispoof_filter` (Descartes, Voight `13167`, `(397, 29)`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Prime-Power `σ` Upper Bound & Iso-Scalar Multiplicity Cap -/

private theorem geom_sum_mul_pred_add_one_p1 (q : ℕ) (hq : 1 ≤ q) :
    ∀ N : ℕ, 1 + (q - 1) * ∑ i ∈ Finset.range N, q ^ i = q ^ N
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero]
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, geom_sum_mul_pred_add_one_p1 q hq N,
      pow_succ', show q ^ N + (q - 1) * q ^ N = (1 + (q - 1)) * q ^ N by ring,
      Nat.add_sub_of_le hq]

private theorem sigma_prime_pow_gt_pow {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    q ^ (2 * e) < σ 1 (q ^ (2 * e)) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hpos : 0 < ∑ i ∈ Finset.range (2 * e), q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  omega

/-- For every prime `q` and every `e : ℕ`, `σ 1 (q ^ (2 * e)) < 2 * q ^ (2 * e)`. -/
theorem sigma_prime_pow_lt_two_mul_pow {q e : ℕ} (hq : q.Prime) :
    σ 1 (q ^ (2 * e)) < 2 * q ^ (2 * e) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hgeom : 1 + (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) := by
    rw [sigma_one_prime_pow hq]; exact geom_sum_mul_pred_add_one_p1 q hq.one_le (2 * e + 1)
  have hlt : (q - 1) * σ 1 (q ^ (2 * e)) < (q - 1) * (2 * q ^ (2 * e)) := calc
    (q - 1) * σ 1 (q ^ (2 * e)) < q ^ (2 * e + 1) := by omega
    _ = q * q ^ (2 * e) := by rw [pow_succ']
    _ ≤ (2 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ (by omega)
    _ = (q - 1) * (2 * q ^ (2 * e)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **Iso-Scalar Multiplicity Cap & Max-Prime Upper Bound**:
from `1 ≤ e_A`, `M_q.primeFactors ⊆ B`, `L_q * M_q = σ 1 (q ^ (2 * e_A))`, `L_q ≤ 2 ^ (2 * e_A)`,
and `2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1)`, proves
`Ω(M_q) ≤ 2 * e_A`, `q < 2 * B.max' hBne`, and `L_q = 1 → q < B.max' hBne`. -/
theorem iso_scalar_omega_le_and_lt_two_max {q e_A L_q M_q : ℕ} {B : Finset ℕ}
    (hq : q.Prime) (heA : 1 ≤ e_A) (hBne : B.Nonempty)
    (hM_sub : M_q.primeFactors ⊆ B) (hfac : L_q * M_q = σ 1 (q ^ (2 * e_A)))
    (hL_le : L_q ≤ 2 ^ (2 * e_A))
    (hscale : 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1)) :
    (∑ r ∈ M_q.primeFactors, M_q.factorization r) ≤ 2 * e_A ∧
    q < 2 * B.max' hBne ∧
    (L_q = 1 → q < B.max' hBne) := by
  set Ω := ∑ r ∈ M_q.primeFactors, M_q.factorization r
  set bMin := B.min' hBne; set rMax := B.max' hBne
  have hσ_gt : q ^ (2 * e_A) < σ 1 (q ^ (2 * e_A)) := sigma_prime_pow_gt_pow hq heA
  have hσ_lt : σ 1 (q ^ (2 * e_A)) < 2 * q ^ (2 * e_A) := sigma_prime_pow_lt_two_mul_pow hq
  have hσ_pos : 0 < σ 1 (q ^ (2 * e_A)) := lt_of_le_of_lt (Nat.zero_le _) hσ_gt
  have hL_pos : 0 < L_q := Nat.pos_of_mul_pos_right (hfac.symm ▸ hσ_pos)
  have hM_pos : 0 < M_q := Nat.pos_of_mul_pos_left (hfac.symm ▸ hσ_pos)
  have hbMin_pos : 0 < bMin := by
    by_contra h0
    rw [show bMin = 0 by omega, zero_pow (by omega)] at hscale
    have : 0 < 2 * q ^ (2 * e_A) := Nat.mul_pos (by decide) (pow_pos hq.pos _)
    omega
  have hrMax_ge1 : 1 ≤ rMax := Nat.lt_of_lt_of_le hbMin_pos (Finset.min'_le B rMax (Finset.max'_mem B hBne))
  have hM_eq : ∏ r ∈ M_q.primeFactors, r ^ M_q.factorization r = M_q := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hM_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
  have hbMin_pow_le : bMin ^ Ω ≤ M_q := by
    rw [← hM_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun r hr ↦ Nat.pow_le_pow_left (Finset.min'_le B r (hM_sub hr)) _
  have hM_le_rMax : M_q ≤ rMax ^ Ω := by
    rw [← hM_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun r hr ↦ Nat.pow_le_pow_left (Finset.le_max' B r (hM_sub hr)) _
  have hΩ_le : Ω ≤ 2 * e_A := by
    by_contra hgt
    have hcontra : 2 * q ^ (2 * e_A) < 2 * q ^ (2 * e_A) := calc
      2 * q ^ (2 * e_A) ≤ bMin ^ (2 * e_A + 1) := hscale
      _ ≤ bMin ^ Ω := Nat.pow_le_pow_right hbMin_pos (by omega)
      _ ≤ M_q := hbMin_pow_le
      _ ≤ L_q * M_q := Nat.le_mul_of_pos_left M_q hL_pos
      _ = σ 1 (q ^ (2 * e_A)) := hfac
      _ < 2 * q ^ (2 * e_A) := hσ_lt
    exact lt_irrefl _ hcontra
  have hM_le_pow : M_q ≤ rMax ^ (2 * e_A) :=
    hM_le_rMax.trans (Nat.pow_le_pow_right hrMax_ge1 hΩ_le)
  have hlt_two : q < 2 * rMax := by
    by_contra hge
    have hpow : (2 * rMax) ^ (2 * e_A) ≤ q ^ (2 * e_A) := Nat.pow_le_pow_left (by omega) _
    have hchain : q ^ (2 * e_A) < (2 * rMax) ^ (2 * e_A) := calc
      q ^ (2 * e_A) < σ 1 (q ^ (2 * e_A)) := hσ_gt
      _ = L_q * M_q := hfac.symm
      _ ≤ 2 ^ (2 * e_A) * rMax ^ (2 * e_A) := Nat.mul_le_mul hL_le hM_le_pow
      _ = (2 * rMax) ^ (2 * e_A) := (mul_pow 2 rMax (2 * e_A)).symm
    omega
  refine ⟨hΩ_le, hlt_two, fun hL1 ↦ ?_⟩
  by_contra hge
  have hpow : rMax ^ (2 * e_A) ≤ q ^ (2 * e_A) := Nat.pow_le_pow_left (by omega) _
  rw [hL1, one_mul] at hfac
  have : q ^ (2 * e_A) < rMax ^ (2 * e_A) := lt_of_lt_of_le (hfac ▸ hσ_gt) hM_le_pow
  omega

/-! ### Block 2 — Cyclotomic Max-Prime & Multi-Color Barriers -/

private theorem card_le_sdiff_add (S T : Finset ℕ) : S.card ≤ (S \ T).card + T.card :=
  (Finset.card_le_card fun q hq ↦ by
    by_cases ht : q ∈ T
    · exact Finset.mem_union_right _ ht
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, ht⟩)).trans (Finset.card_union_le _ _)

/-- **Iso-Scalar Cyclotomic Max-Prime Barrier**:
for `1 ≤ e_A` and odd prime `r_max := B.max' hBne` with `¬ r_max ∣ 2 * e_A + 1`,
`S(r_max).card ≤ Nat.gcd (r_max - 1) (2 * e_A + 1) - 1 + A_leak.card ≤ 2 * e_A + A_leak.card`,
killing simple `(6, 10)`-biregular blocks (`e_A = 3`) for all `A_leak.card ≤ 3`. -/
theorem iso_scalar_cyclotomic_max_barrier {A A_leak B : Finset ℕ} {e_A : ℕ}
    (heA : 1 ≤ e_A) (hBne : B.Nonempty)
    (hr_prime : (B.max' hBne).Prime) (hr_odd : Odd (B.max' hBne))
    (hndvd : ¬ B.max' hBne ∣ 2 * e_A + 1)
    (hA : ∀ q ∈ A, q.Prime ∧ Odd q)
    (hclean : ∀ q ∈ A \ A_leak, ∃ L_q M_q : ℕ,
      M_q.primeFactors ⊆ B ∧ L_q * M_q = σ 1 (q ^ (2 * e_A)) ∧
      L_q ≤ 2 ^ (2 * e_A) ∧ 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1)) :
    let rMax := B.max' hBne
    let S := A.filter fun q ↦ rMax ∣ σ 1 (q ^ (2 * e_A))
    S.card ≤ Nat.gcd (rMax - 1) (2 * e_A + 1) - 1 + A_leak.card ∧
    S.card ≤ 2 * e_A + A_leak.card := by
  dsimp only
  set rMax := B.max' hBne
  set S := A.filter fun q ↦ rMax ∣ σ 1 (q ^ (2 * e_A))
  have hfilter_eq : (S \ A_leak).filter (fun q ↦ q < 2 * rMax) = S \ A_leak := by
    refine Finset.filter_true_of_mem fun q hq ↦ ?_
    have hqS := (Finset.mem_sdiff.mp hq).1
    obtain ⟨L_q, M_q, hMsub, hfac, hLle, hsc⟩ :=
      hclean q (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hqS).1, (Finset.mem_sdiff.mp hq).2⟩)
    exact (iso_scalar_omega_le_and_lt_two_max (hA q (Finset.mem_filter.mp hqS).1).1 heA hBne
      hMsub hfac hLle hsc).2.1
  have hsmall : (S \ A_leak).card ≤ Nat.gcd (rMax - 1) (2 * e_A + 1) - 1 := by
    rw [← hfilter_eq]
    refine cyclotomic_in_degree_small_card_le (S := S \ A_leak) hr_prime hr_odd (by omega) hndvd
      fun q hq ↦ ?_
    have hqS := Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1
    exact ⟨(hA q hqS.1).1, (hA q hqS.1).2, by simpa only [Nat.add_sub_cancel] using hqS.2⟩
  have hgcd_le : Nat.gcd (rMax - 1) (2 * e_A + 1) - 1 ≤ 2 * e_A := by
    have := Nat.gcd_le_right (rMax - 1) (by omega : 0 < 2 * e_A + 1); omega
  exact ⟨(card_le_sdiff_add S A_leak).trans (Nat.add_le_add_right hsmall _),
    (card_le_sdiff_add S A_leak).trans (Nat.add_le_add_right (hsmall.trans hgcd_le) _)⟩

/-- **Multi-Color Iso-Scalar Max-Prime Barrier**:
summing over any finite exponent color set `E` (`1 ≤ e`, `¬ r_max ∣ 2 * e + 1`) gives
`S.card ≤ (∑ e ∈ E, (Nat.gcd (r_max - 1) (2 * e + 1) - 1)) + A_leak.card ≤ (∑ e ∈ E, 2 * e) + A_leak.card`. -/
theorem iso_scalar_multicolor_max_barrier {A A_leak B E : Finset ℕ} {eA : ℕ → ℕ}
    (hBne : B.Nonempty)
    (hr_prime : (B.max' hBne).Prime) (hr_odd : Odd (B.max' hBne))
    (hE : ∀ e ∈ E, 1 ≤ e ∧ ¬ B.max' hBne ∣ 2 * e + 1)
    (hA : ∀ q ∈ A, q.Prime ∧ Odd q ∧ eA q ∈ E)
    (hclean : ∀ q ∈ A \ A_leak, ∃ L_q M_q : ℕ,
      M_q.primeFactors ⊆ B ∧ L_q * M_q = σ 1 (q ^ (2 * eA q)) ∧
      L_q ≤ 2 ^ (2 * eA q) ∧ 2 * q ^ (2 * eA q) ≤ (B.min' hBne) ^ (2 * eA q + 1)) :
    let rMax := B.max' hBne
    let S := A.filter fun q ↦ rMax ∣ σ 1 (q ^ (2 * eA q))
    S.card ≤ (∑ e ∈ E, (Nat.gcd (rMax - 1) (2 * e + 1) - 1)) + A_leak.card ∧
    S.card ≤ (∑ e ∈ E, 2 * e) + A_leak.card := by
  dsimp only
  set rMax := B.max' hBne
  set S := A.filter fun q ↦ rMax ∣ σ 1 (q ^ (2 * eA q))
  have hfiber_sub : S \ A_leak ⊆ E.biUnion fun e ↦ (S \ A_leak).filter fun q ↦ eA q = e :=
    fun q hq ↦ Finset.mem_biUnion.mpr
      ⟨eA q, (hA q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1).2.2,
        Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  have hclean_le : (S \ A_leak).card ≤ ∑ e ∈ E, (Nat.gcd (rMax - 1) (2 * e + 1) - 1) := by
    refine (Finset.card_le_card hfiber_sub).trans ((Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun e he ↦ ?_))
    set Se := (S \ A_leak).filter fun q ↦ eA q = e
    have hfeq : Se.filter (fun q ↦ q < 2 * rMax) = Se := by
      refine Finset.filter_true_of_mem fun q hq ↦ ?_
      have hq1 := Finset.mem_filter.mp hq; have hq2 := Finset.mem_sdiff.mp hq1.1
      have hq3 := Finset.mem_filter.mp hq2.1
      obtain ⟨L_q, M_q, hMsub, hfac, hLle, hsc⟩ := hclean q (Finset.mem_sdiff.mpr ⟨hq3.1, hq2.2⟩)
      rw [hq1.2] at hfac hLle hsc
      exact (iso_scalar_omega_le_and_lt_two_max (hA q hq3.1).1 (hE e he).1 hBne
        hMsub hfac hLle hsc).2.1
    rw [← hfeq]
    refine cyclotomic_in_degree_small_card_le (S := Se) hr_prime hr_odd
      (by have := (hE e he).1; omega) (hE e he).2 fun q hq ↦ ?_
    have hq1 := Finset.mem_filter.mp hq; have hq3 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hq1.1).1
    exact ⟨(hA q hq3.1).1, (hA q hq3.1).2.1, by rw [Nat.add_sub_cancel, ← hq1.2]; exact hq3.2⟩
  have hsum_le : (∑ e ∈ E, (Nat.gcd (rMax - 1) (2 * e + 1) - 1)) ≤ ∑ e ∈ E, 2 * e :=
    Finset.sum_le_sum fun e he ↦ by
      have := Nat.gcd_le_right (rMax - 1) (by have := (hE e he).1; omega : 0 < 2 * e + 1); omega
  exact ⟨(card_le_sdiff_add S A_leak).trans (Nat.add_le_add_right hclean_le _),
    (card_le_sdiff_add S A_leak).trans (Nat.add_le_add_right (hclean_le.trans hsum_le) _)⟩

/-! ### Block 3 — Dyadic Bandwidth Peeling (`L_q = 1` on `A_clean`) -/

private theorem prod_primes_dvd_of_dvd {S : Finset ℕ} {M : ℕ}
    (hp : ∀ r ∈ S, r.Prime) (hdvd : ∀ r ∈ S, r ∣ M) : (∏ r ∈ S, r) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes (hp a (Finset.mem_insert_self a s))
        (hp r (Finset.mem_insert_of_mem hr))).mpr (fun h ↦ ha (h ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun r hr ↦ hp r (Finset.mem_insert_of_mem hr))
        (fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr)))

private theorem out_deg_le_two_mul_exp {q e_A : ℕ} {B : Finset ℕ}
    (hq : q.Prime) (hBne : B.Nonempty) (hBp : ∀ r ∈ B, r.Prime)
    (hscale : 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1)) :
    (B.filter fun r ↦ r ∣ σ 1 (q ^ (2 * e_A))).card ≤ 2 * e_A := by
  set S := B.filter fun r ↦ r ∣ σ 1 (q ^ (2 * e_A)); set bMin := B.min' hBne
  have hb2 : 2 ≤ bMin := (hBp bMin (Finset.min'_mem B hBne)).two_le
  have hσ_pos : 0 < σ 1 (q ^ (2 * e_A)) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hpow_lt : bMin ^ S.card < bMin ^ (2 * e_A + 1) := calc
    bMin ^ S.card = ∏ _r ∈ S, bMin := by rw [Finset.prod_const]
    _ ≤ ∏ r ∈ S, r := Finset.prod_le_prod fun r hr ↦ Finset.min'_le B r (Finset.mem_filter.mp hr).1
    _ ≤ σ 1 (q ^ (2 * e_A)) := Nat.le_of_dvd hσ_pos (prod_primes_dvd_of_dvd
        (fun r hr ↦ hBp r (Finset.mem_filter.mp hr).1) (fun r hr ↦ (Finset.mem_filter.mp hr).2))
    _ < 2 * q ^ (2 * e_A) := sigma_prime_pow_lt_two_mul_pow hq
    _ ≤ bMin ^ (2 * e_A + 1) := hscale
  by_contra hgt
  have : bMin ^ (2 * e_A + 1) ≤ bMin ^ S.card := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem peeling_telescoping_nat (e_A Δ A_leak : ℕ) (U : ℕ → ℕ)
    (hU0 : U 0 = 0)
    (hstep : ∀ t, Δ * U (t + 1) ≤ (Δ + 4 * e_A ^ 2) * U t + 2 * e_A * A_leak) :
    ∀ t, 2 * e_A * Δ ^ t * U t + Δ ^ t * A_leak ≤ (Δ + 4 * e_A ^ 2) ^ t * A_leak
  | 0 => by simp only [pow_zero, hU0, mul_zero, one_mul, zero_add, le_rfl]
  | t + 1 => by
    have ih := peeling_telescoping_nat e_A Δ A_leak U hU0 hstep t
    calc
      2 * e_A * Δ ^ (t + 1) * U (t + 1) + Δ ^ (t + 1) * A_leak
          = 2 * e_A * Δ ^ t * (Δ * U (t + 1)) + Δ ^ (t + 1) * A_leak := by ring
      _ ≤ 2 * e_A * Δ ^ t * ((Δ + 4 * e_A ^ 2) * U t + 2 * e_A * A_leak) +
            Δ ^ (t + 1) * A_leak :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (hstep t)) _
      _ = (Δ + 4 * e_A ^ 2) * (2 * e_A * Δ ^ t * U t + Δ ^ t * A_leak) := by ring
      _ ≤ (Δ + 4 * e_A ^ 2) * ((Δ + 4 * e_A ^ 2) ^ t * A_leak) := Nat.mul_le_mul_left _ ih
      _ = (Δ + 4 * e_A ^ 2) ^ (t + 1) * A_leak := by ring

private theorem small_in_deg_le_two_exp {r e_A : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hr_odd : Odd r) (hndvd : ¬ r ∣ 2 * e_A + 1)
    (hS : ∀ q ∈ S, q.Prime ∧ Odd q ∧ r ∣ σ 1 (q ^ (2 * e_A))) :
    (S.filter fun q ↦ q < 2 * r).card ≤ 2 * e_A := by
  have h1 := cyclotomic_in_degree_small_card_le (S := S) hr hr_odd (by omega : 1 ≤ 2 * e_A + 1)
    hndvd (fun q hq ↦ ⟨(hS q hq).1, (hS q hq).2.1, by simpa only [Nat.add_sub_cancel] using (hS q hq).2.2⟩)
  have h2 := Nat.gcd_le_right (r - 1) (by omega : 0 < 2 * e_A + 1)
  omega

/-- **Dyadic Bandwidth Peeling (`L_q = 1` on `A_clean`)**:
with `1 ≤ e_A`, `Δ := K - 2 * e_A ≥ 1`, `L_q = 1` on `A \ A_leak`, `¬ r ∣ 2 * e_A + 1` on `B`,
and dyadic bandwidth `B.max' hBne < 2 ^ L * B.min' hBne`:
`2 * e_A * Δ ^ L * B.card ≤ ((Δ + 4 * e_A ^ 2) ^ L - Δ ^ L) * A_leak.card`. -/
theorem iso_scalar_dyadic_bandwidth_peeling {A A_leak B : Finset ℕ} {e_A K L : ℕ}
    (heA : 1 ≤ e_A) (hBne : B.Nonempty) (hK : 2 * e_A + 1 ≤ K)
    (hA : ∀ q ∈ A, q.Prime ∧ Odd q ∧ 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1))
    (hB : ∀ r ∈ B, r.Prime ∧ Odd r ∧ ¬ r ∣ 2 * e_A + 1)
    (hdeg : ∀ r ∈ B, K ≤ (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).card)
    (hclean : ∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * e_A))).primeFactors ⊆ B)
    (hband : B.max' hBne < 2 ^ L * B.min' hBne) :
    let Δ := K - 2 * e_A
    2 * e_A * Δ ^ L * B.card ≤ ((Δ + 4 * e_A ^ 2) ^ L - Δ ^ L) * A_leak.card := by
  dsimp only
  set Δ := K - 2 * e_A; set M := B.max' hBne
  let U : ℕ → Finset ℕ := fun t ↦ B.filter fun r ↦ M < 2 ^ t * r
  have hU0 : (U 0).card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun r hr ↦ by simpa only [pow_zero, one_mul, not_lt] using Finset.le_max' B r hr)
  have hUL : U L = B := Finset.filter_true_of_mem fun r hr ↦
    lt_of_lt_of_le hband (Nat.mul_le_mul_left _ (Finset.min'_le B r hr))
  have hclean_max : ∀ q ∈ A \ A_leak, ∃ r_q ∈ B,
      r_q ∣ σ 1 (q ^ (2 * e_A)) ∧ q < r_q ∧ ∀ r' ∈ B, r' ∣ σ 1 (q ^ (2 * e_A)) → r' ≤ r_q := by
    intro q hq
    have hqA := (Finset.mem_sdiff.mp hq).1
    have hσ_gt1 : 1 < σ 1 (q ^ (2 * e_A)) :=
      lt_of_le_of_lt (Nat.one_le_pow _ _ (hA q hqA).1.pos) (sigma_prime_pow_gt_pow (hA q hqA).1 heA)
    have hPq_ne : (σ 1 (q ^ (2 * e_A))).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hσ_gt1
    set Pq := (σ 1 (q ^ (2 * e_A))).primeFactors; have hsub : Pq ⊆ B := hclean q hq
    have hsc : 2 * q ^ (2 * e_A) ≤ (Pq.min' hPq_ne) ^ (2 * e_A + 1) :=
      (hA q hqA).2.2.trans (Nat.pow_le_pow_left (Finset.min'_le B _ (hsub (Finset.min'_mem Pq hPq_ne))) _)
    have hlt := (iso_scalar_omega_le_and_lt_two_max (hA q hqA).1 heA hPq_ne
      Finset.Subset.rfl (one_mul _) (Nat.one_le_pow _ _ (by decide)) hsc).2.2 rfl
    exact ⟨Pq.max' hPq_ne, hsub (Finset.max'_mem Pq hPq_ne),
      Nat.dvd_of_mem_primeFactors (Finset.max'_mem Pq hPq_ne), hlt, fun r' hr' hdvd ↦
        Finset.le_max' Pq r' (Nat.mem_primeFactors.mpr ⟨(hB r' hr').1, hdvd, by omega⟩)⟩
  have hstep : ∀ t, Δ * (U (t + 1)).card ≤ (Δ + 4 * e_A ^ 2) * (U t).card + 2 * e_A * A_leak.card := by
    intro t
    set St := U (t + 1) \ U t
    have hUsub : U t ⊆ U (t + 1) := fun r hr ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hr).1, lt_of_lt_of_le (Finset.mem_filter.mp hr).2
        (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))⟩
    set Ahit := (A \ A_leak).filter fun q ↦ ∃ r' ∈ U t, r' ∣ σ 1 (q ^ (2 * e_A))
    set Adirty := (A ∩ A_leak) ∪ Ahit
    have hAhit_card : Ahit.card ≤ 2 * e_A * (U t).card := by
      have hsub : Ahit ⊆ (U t).biUnion fun r' ↦
          (A.filter fun q ↦ r' ∣ σ 1 (q ^ (2 * e_A))).filter fun q ↦ q < 2 * r' := by
        intro q hq; rcases Finset.mem_filter.mp hq with ⟨hq_cl, r', hr'U, hdvd'⟩
        obtain ⟨rq, hrqB, hdvd_q, hq_lt, hmax_q⟩ := hclean_max q hq_cl
        have hrqU : rq ∈ U t := Finset.mem_filter.mpr ⟨hrqB,
          lt_of_lt_of_le (Finset.mem_filter.mp hr'U).2
            (Nat.mul_le_mul_left _ (hmax_q r' (Finset.mem_filter.mp hr'U).1 hdvd'))⟩
        exact Finset.mem_biUnion.mpr ⟨rq, hrqU, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq_cl).1, hdvd_q⟩, by omega⟩⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      have hsum : (∑ r' ∈ U t, ((A.filter fun q ↦ r' ∣ σ 1 (q ^ (2 * e_A))).filter
          fun q ↦ q < 2 * r').card) ≤ ∑ _r' ∈ U t, 2 * e_A := Finset.sum_le_sum fun r' hr' ↦
        small_in_deg_le_two_exp (hB r' (Finset.mem_filter.mp hr').1).1
          (hB r' (Finset.mem_filter.mp hr').1).2.1 (hB r' (Finset.mem_filter.mp hr').1).2.2
          fun q hq ↦ ⟨(hA q (Finset.mem_filter.mp hq).1).1, (hA q (Finset.mem_filter.mp hq).1).2.1,
            (Finset.mem_filter.mp hq).2⟩
      simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
    have hAdirty_sub : Adirty ⊆ A := Finset.union_subset Finset.inter_subset_left
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    have hAdirty_card : Adirty.card ≤ 2 * e_A * (U t).card + A_leak.card :=
      (Finset.card_union_le (A ∩ A_leak) Ahit).trans
        (by rw [add_comm]; exact Nat.add_le_add hAhit_card (Finset.card_le_card Finset.inter_subset_right))
    have hlow : Δ * St.card ≤ ∑ r ∈ St, (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).card := by
      have hrow : ∀ r ∈ St, Δ ≤ (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).card := by
        intro r hr
        have hrU1 := (Finset.mem_sdiff.mp hr).1; have hrB := (Finset.mem_filter.mp hrU1).1
        let Nr := A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))
        have hsub : Nr ⊆ (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))) ∪ (Nr \ Adirty) :=
          fun q hq ↦ by
            by_cases hd : q ∈ Adirty
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, (Finset.mem_filter.mp hq).2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq, hd⟩)
        have hsmall_eq : (Nr \ Adirty).filter (fun q ↦ q < 2 * r) = Nr \ Adirty := by
          refine Finset.filter_true_of_mem fun q hq ↦ ?_
          have hqNr := (Finset.mem_sdiff.mp hq).1; have hqnd := (Finset.mem_sdiff.mp hq).2
          have hqA := (Finset.mem_filter.mp hqNr).1
          have hq_cl : q ∈ A \ A_leak := Finset.mem_sdiff.mpr ⟨hqA, fun hl ↦
            hqnd (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hqA, hl⟩))⟩
          obtain ⟨rq, hrqB, hdvd_q, hq_lt, _⟩ := hclean_max q hq_cl
          have hrq_nU : rq ∉ U t := fun hrqU ↦ hqnd (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hq_cl, rq, hrqU, hdvd_q⟩))
          have h2t_rq : 2 ^ t * rq ≤ M := by
            by_contra hlt; exact hrq_nU (Finset.mem_filter.mpr ⟨hrqB, by omega⟩)
          have hM_lt : M < 2 ^ t * (2 * r) := by
            have h := (Finset.mem_filter.mp hrU1).2; rw [pow_succ, mul_assoc] at h; exact h
          exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_left hq_lt (pow_pos (by decide) t)) (h2t_rq.trans_lt hM_lt).le)
        have hclean_deg : (Nr \ Adirty).card ≤ 2 * e_A := by
          rw [← hsmall_eq]
          exact small_in_deg_le_two_exp (hB r hrB).1 (hB r hrB).2.1 (hB r hrB).2.2 fun q hq ↦ by
            have hqF := Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1
            exact ⟨(hA q hqF.1).1, (hA q hqF.1).2.1, hqF.2⟩
        have hcard : K ≤ (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).card + (Nr \ Adirty).card :=
          (hdeg r hrB).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
        omega
      simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hrow
    have hswap : (∑ r ∈ St, (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).card) =
        ∑ q ∈ Adirty, (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * e_A))).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hup : (∑ q ∈ Adirty, (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * e_A))).card) ≤
        2 * e_A * Adirty.card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum fun q hq ↦
        (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.sdiff_subset.trans (Finset.filter_subset _ _)))).trans
          (out_deg_le_two_mul_exp (hA q (hAdirty_sub hq)).1 hBne
            (fun r hr ↦ (hB r hr).1) (hA q (hAdirty_sub hq)).2.2)
    have hSt_card : (U (t + 1)).card = (U t).card + St.card := by
      have h := Finset.card_sdiff_add_card_eq_card hUsub
      dsimp only [St]; omega
    have hSt_bound : Δ * St.card ≤ 4 * e_A ^ 2 * (U t).card + 2 * e_A * A_leak.card := calc
      Δ * St.card ≤ 2 * e_A * Adirty.card := hlow.trans (hswap ▸ hup)
      _ ≤ 2 * e_A * (2 * e_A * (U t).card + A_leak.card) := Nat.mul_le_mul_left _ hAdirty_card
      _ = 4 * e_A ^ 2 * (U t).card + 2 * e_A * A_leak.card := by ring
    calc
      Δ * (U (t + 1)).card = Δ * (U t).card + Δ * St.card := by rw [hSt_card, mul_add]
      _ ≤ Δ * (U t).card + (4 * e_A ^ 2 * (U t).card + 2 * e_A * A_leak.card) :=
          Nat.add_le_add_left hSt_bound _
      _ = (Δ + 4 * e_A ^ 2) * (U t).card + 2 * e_A * A_leak.card := by ring
  have htel := peeling_telescoping_nat e_A Δ A_leak.card (fun t ↦ (U t).card) hU0 hstep L
  rw [hUL] at htel; rw [Nat.sub_mul]; exact Nat.le_sub_of_add_le htel

/-! ### Block 4 — Uniform-Exponent `ℓ`-Avalanche & Forced Bipartiteness -/

private theorem exists_prime_dvd_sigma_of_dvd_sigma {q r L : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hL : 1 ≤ L) (hndvd : ¬ r ∣ L)
    (hdvd : r ∣ σ 1 (q ^ (L - 1))) :
    ∃ ℓ ∈ L.primeFactors, ℓ ∣ r - 1 ∧ ℓ ∣ σ 1 (r ^ (L - 1)) := by
  have hne1 : Nat.gcd (r - 1) L ≠ 1 := fun hgcd ↦
    (Finset.singleton_nonempty q).ne_empty ((cyclotomic_in_degree_max_lower_bound hr hL hndvd
      (S := {q}) (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact ⟨hq, hdvd⟩)).1 hgcd)
  obtain ⟨ℓ, hℓp, hℓg⟩ := Nat.exists_prime_and_dvd hne1
  have hℓr : ℓ ∣ r - 1 := hℓg.trans (Nat.gcd_dvd_left _ _)
  have hℓL : ℓ ∣ L := hℓg.trans (Nat.gcd_dvd_right _ _)
  have hr1 : (r : ZMod ℓ) = 1 := by
    have hsub : ((r - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓr
    rw [Nat.cast_sub hr.one_le, Nat.cast_one, sub_eq_zero] at hsub; exact hsub
  have hσ_dvd : ℓ ∣ σ 1 (r ^ (L - 1)) := by
    rw [sigma_one_prime_pow hr, Nat.sub_add_cancel hL, ← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_sum, Nat.cast_pow, hr1, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_zero_iff L ℓ).mpr hℓL
  exact ⟨ℓ, Nat.mem_primeFactors.mpr ⟨hℓp, hℓL, by omega⟩, hℓr, hσ_dvd⟩

private theorem odd_prime_pow_dvd_n_of_dvd_two_mul {n ℓ k : ℕ}
    (hℓp : ℓ.Prime) (hℓ_odd : Odd ℓ) (hdvd : ℓ ^ k ∣ 2 * n) : ℓ ^ k ∣ n :=
  (((Nat.coprime_primes hℓp Nat.prime_two).mpr fun h ↦ by
    rw [h] at hℓ_odd; exact (Nat.not_odd_iff_even.mpr even_two) hℓ_odd).pow_left k).dvd_of_dvd_mul_left hdvd

/-- **Uniform-Exponent `ℓ`-Avalanche**:
for any OPN `n` with `P : OddPerfectParams n`, `1 ≤ e`, and `V₀ ⊆ P.m.primeFactors` where
every `q ∈ V₀` has `n.factorization q = 2 * e` and every `r ∈ V₀` has `∃ q ∈ V₀, r ∣ σ 1 (q ^ (2 * e))`,
we have `V₀.card ≤ omega (2 * e + 1) + ∑ ℓ ∈ (2 * e + 1).primeFactors, n.factorization ℓ`. -/
theorem opn_uniform_exp_ell_avalanche {n e : ℕ} (_hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (he : 1 ≤ e) {V₀ : Finset ℕ}
    (hV₀_sub : V₀ ⊆ P.m.primeFactors)
    (hV₀_exp : ∀ q ∈ V₀, n.factorization q = 2 * e)
    (hV₀_in : ∀ r ∈ V₀, ∃ q ∈ V₀, r ∣ σ 1 (q ^ (2 * e))) :
    V₀.card ≤ omega (2 * e + 1) + ∑ ℓ ∈ (2 * e + 1).primeFactors, n.factorization ℓ := by
  set L := 2 * e + 1; have hn_pos : 0 < n := hperf.2; have hn0 : n ≠ 0 := hn_pos.ne'
  have hV₀_n : V₀ ⊆ n.primeFactors := fun r hr ↦ by
    have hrm := hV₀_sub hr
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hrm, ?_, hn0⟩
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hrm) (by decide)) _
  set Vdiv := V₀.filter fun r ↦ r ∣ L; set Vprim := V₀.filter fun r ↦ ¬ r ∣ L
  have hV₀_split : V₀.card = Vdiv.card + Vprim.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _r ∈ V₀, 1
    · simp only [Finset.sum_const, smul_eq_mul, mul_one]
    · exact Finset.sum_congr rfl fun r _ ↦ by by_cases h : r ∣ L <;> simp [h]
  have hVdiv_le : Vdiv.card ≤ omega L := Finset.card_le_card fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (hV₀_n (Finset.mem_filter.mp hr).1),
      (Finset.mem_filter.mp hr).2, by omega⟩
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  let F : ℕ → Finset ℕ := fun ℓ ↦ Vprim.filter fun r ↦ ℓ ∣ σ 1 (r ^ (2 * e))
  have hprim_sub : Vprim ⊆ L.primeFactors.biUnion F := fun r hr ↦ by
    rcases Finset.mem_filter.mp hr with ⟨hrV, hndvd⟩
    obtain ⟨q, hqV, hqr⟩ := hV₀_in r hrV
    obtain ⟨ℓ, hℓL, _, hℓσ⟩ := exists_prime_dvd_sigma_of_dvd_sigma
      (Nat.prime_of_mem_primeFactors (hV₀_n hqV)) (Nat.prime_of_mem_primeFactors (hV₀_n hrV))
      (by omega : 1 ≤ L) hndvd (by simpa only [L, Nat.add_sub_cancel] using hqr)
    exact Finset.mem_biUnion.mpr ⟨ℓ, hℓL,
      Finset.mem_filter.mpr ⟨hr, by simpa only [L, Nat.add_sub_cancel] using hℓσ⟩⟩
  have hVprim_le : Vprim.card ≤ ∑ ℓ ∈ L.primeFactors, n.factorization ℓ := by
    refine (Finset.card_le_card hprim_sub).trans ((Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun ℓ hℓ ↦ ?_))
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
    have hℓ_odd : Odd ℓ := by
      rcases hℓp.eq_two_or_odd with rfl | hm
      · have h2L := Nat.dvd_of_mem_primeFactors hℓ; omega
      · exact Nat.odd_iff.mpr hm
    have hpow_dvd : ℓ ^ (F ℓ).card ∣ ∏ r ∈ F ℓ, σ 1 (r ^ n.factorization r) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ by
        rw [hV₀_exp r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1]
        exact (Finset.mem_filter.mp hr).2
    have hF_sub : F ℓ ⊆ n.primeFactors :=
      (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hV₀_n)
    have hdvd_2n : ℓ ^ (F ℓ).card ∣ 2 * n := by
      rw [← hσ_eq]; exact hpow_dvd.trans (Finset.prod_dvd_prod_of_subset _ _ _ hF_sub)
    exact (hℓp.pow_dvd_iff_le_factorization hn0).mp
      (odd_prime_pow_dvd_n_of_dvd_two_mul hℓp hℓ_odd hdvd_2n)
  omega

/-- **Two-Prime-Exponent Forced Bipartiteness**:
for primes `L₁ = 2 * e₁ + 1 < L₂ = 2 * e₂ + 1` not dividing OPN `n`, `V₁` and `V₂` are disjoint
and have ZERO internal `σ`-edges inside `V₁` or `V₂`. -/
theorem opn_two_prime_exp_forced_bipartite {n e₁ e₂ : ℕ}
    (_hodd : Odd n) (hperf : Nat.Perfect n)
    (hL₁ : (2 * e₁ + 1).Prime) (hL₂ : (2 * e₂ + 1).Prime) (hlt : 2 * e₁ + 1 < 2 * e₂ + 1)
    (hndvd₁ : ¬ (2 * e₁ + 1) ∣ n) (hndvd₂ : ¬ (2 * e₂ + 1) ∣ n) :
    let V₁ := n.primeFactors.filter fun q ↦ n.factorization q = 2 * e₁
    let V₂ := n.primeFactors.filter fun q ↦ n.factorization q = 2 * e₂
    Disjoint V₁ V₂ ∧
    (∀ q ∈ V₁, ∀ r ∈ V₁, ¬ r ∣ σ 1 (q ^ (2 * e₁))) ∧
    (∀ q ∈ V₂, ∀ r ∈ V₂, ¬ r ∣ σ 1 (q ^ (2 * e₂))) := by
  dsimp only
  have hn_pos : 0 < n := hperf.2; have hn0 : n ≠ 0 := hn_pos.ne'
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hno_int : ∀ (e : ℕ), (2 * e + 1).Prime → ¬ (2 * e + 1) ∣ n →
      ∀ q ∈ n.primeFactors.filter fun x ↦ n.factorization x = 2 * e,
      ∀ r ∈ n.primeFactors.filter fun x ↦ n.factorization x = 2 * e,
      ¬ r ∣ σ 1 (q ^ (2 * e)) := by
    intro e hLp hndvd q hq r hr hqr
    rcases Finset.mem_filter.mp hq with ⟨hqn, _⟩; rcases Finset.mem_filter.mp hr with ⟨hrn, hre⟩
    have hrp := Nat.prime_of_mem_primeFactors hrn
    have hr_ndvd : ¬ r ∣ 2 * e + 1 := fun hd ↦
      hndvd ((Nat.prime_dvd_prime_iff_eq hrp hLp).mp hd ▸ Nat.dvd_of_mem_primeFactors hrn)
    obtain ⟨ℓ, hℓm, _, hℓσ⟩ := exists_prime_dvd_sigma_of_dvd_sigma
      (Nat.prime_of_mem_primeFactors hqn) hrp (by omega) hr_ndvd
      (by simpa only [Nat.add_sub_cancel] using hqr)
    have hℓ_eq : ℓ = 2 * e + 1 := (Nat.prime_dvd_prime_iff_eq
      (Nat.prime_of_mem_primeFactors hℓm) hLp).mp (Nat.dvd_of_mem_primeFactors hℓm)
    rw [hℓ_eq, Nat.add_sub_cancel] at hℓσ
    have hL_dvd_2n : (2 * e + 1) ^ 1 ∣ 2 * n := by
      rw [pow_one, ← hσ_eq]
      exact (by rwa [hre] : 2 * e + 1 ∣ σ 1 (r ^ n.factorization r)).trans
        (Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ n.factorization x)) hrn)
    have hL_dvd_n := odd_prime_pow_dvd_n_of_dvd_two_mul hLp ⟨e, by ring⟩ hL_dvd_2n
    rw [pow_one] at hL_dvd_n; exact hndvd hL_dvd_n
  exact ⟨Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega,
    hno_int e₁ hL₁ hndvd₁, hno_int e₂ hL₂ hndvd₂⟩

/-! ### Block 5 — Anti-Spoof & Concrete Witness Certificate -/

private theorem factorization_13167_le_two (q : ℕ) : (13167 : ℕ).factorization q ≤ 2 := by
  rw [show (13167 : ℕ) = 3 ^ 2 * (7 * (11 * 19)) by norm_num,
    Nat.factorization_mul (by decide) (by decide), Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow,
    (by norm_num : Nat.Prime 3).factorization, (by norm_num : Nat.Prime 7).factorization,
    (by norm_num : Nat.Prime 11).factorization, (by norm_num : Nat.Prime 19).factorization]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  split_ifs <;> omega

/-- **Anti-Spoof & Wall-1 Witness Filter** (Descartes, Voight `13167`, and `(397, 29)`). -/
theorem wall1_peeling_avalanche_antispoof_filter :
    (IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 3 ^ 2 ∣ σ 1 (7 ^ 2) * σ 1 (13 ^ 2)) ∧
    ((13167 : ℕ) = 3 ^ 2 * 7 * 11 * 19 ∧ (∀ q : ℕ, (13167 : ℕ).factorization q ≤ 2) ∧
      (-127 : ℤ) < 0 ∧ 3 ^ 2 ∣ σ 1 (7 ^ 2) * σ 1 (19 ^ 2)) ∧
    (Nat.Prime 29 ∧ Nat.Prime 397 ∧ 29 < 397 ∧
      29 ∣ σ 1 (397 ^ 6) ∧ 7 ∣ σ 1 (29 ^ 6) ∧ 11 ∣ σ 1 (397 ^ 10)) := by
  have h29 : Nat.Prime 29 := by norm_num
  have h397 : Nat.Prime 397 := by norm_num
  have hσ7 : σ 1 (7 ^ 2) = 57 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; norm_num [Finset.sum_range_succ]
  have hσ13 : σ 1 (13 ^ 2) = 183 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]; norm_num [Finset.sum_range_succ]
  have hσ19 : σ 1 (19 ^ 2) = 381 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 19)]; norm_num [Finset.sum_range_succ]
  refine ⟨⟨descartesSpoof_isSpoofPerfect, by norm_num, by rw [hσ7, hσ13]; decide⟩,
    ⟨by norm_num, factorization_13167_le_two, by decide, by rw [hσ7, hσ19]; decide⟩,
    ⟨h29, h397, by decide,
      by rw [sigma_one_prime_pow h397]; norm_num [Finset.sum_range_succ],
      by rw [sigma_one_prime_pow h29, ← ZMod.natCast_eq_zero_iff]; decide,
      by rw [sigma_one_prime_pow h397, ← ZMod.natCast_eq_zero_iff]; decide⟩⟩

end Strategy.Proofs
