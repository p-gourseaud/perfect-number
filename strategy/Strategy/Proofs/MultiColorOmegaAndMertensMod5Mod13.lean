module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.BipartiteMonsterOmegaAndMertensKill
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.SigmaCutBalanceAndPowerIndex
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.CyclotomicInDegreeBarrier
import Strategy.Proofs.IsoScalarCyclotomicPeelingAndAvalanche

/-!
# Multi-Color `Ω`-Conservation Iso-Scalarity Kill, Integral-Free Mertens (`mod 5`, `mod 13`),
and Direct-Exponent Scale Spread for Tripartite `(6, 10, 12)` & 4-Color `(4, 6, 10, 12)` Graphs

100% unconditional formalization (`0 abc`, `0 JRB`, `0 GRH`, `0 MeasureTheory`, `0 PNT`,
`0 sorry`, `0 axiom`, `0 instance`):
1. **Part 1 — Universal Pure-`ℕ` `Ω`-Conservation Iso-Scalarity Kill** (`P₀ = 0`, all `k`-color
   graphs): `opn_isoscalar_omega_conservation_forces_alpha_gt_two_E`,
   `opn_alpha_one_no_isoscalar_pure_nat`, `iso_scalar_subgraph_injection_lower_bound`.
2. **Part 2 — Integral-Free Mertens Mod 5 (`1/4`) & Mod 13 (`1/12`)**:
   `mertens_mod5_one_upper` (`C = 146`), `mertens_mod13_one_upper` (`C = 203`).
3. **Part 3 — Direct-Exponent Tripartite `(6, 10, 12)` & 4-Color `(4, 6, 10, 12)` Scale Spread +
   Anti-Spoof**: `opn_bounded_exp_congruence_outside_euler_pure_nat`,
   `tripartite_6_10_12_mertens_scale_spread`, `fourcolor_4_6_10_12_mertens_scale_spread`,
   `multicolor_omega_mertens_antispoof_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped Nat sigma

/-! ### Private Foundation Helpers (`_mc`) -/

private lemma odd_of_dvd_odd_mc {a b : ℕ} (hb : Odd b) (h : a ∣ b) : Odd a :=
  Nat.not_even_iff_odd.mp fun hev ↦
    (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) h))

private lemma odd_sigma_pow_two_mul_mc {q : ℕ} (hq : q.Prime) (e : ℕ) :
    Odd (σ 1 (q ^ (2 * e))) := by
  rcases hq.eq_two_or_odd with rfl | hq_odd
  · have hg := sigma_one_prime_pow_geom_eq Nat.prime_two (2 * e)
    have hpow_ge : 2 ≤ 2 ^ (2 * e + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_left 2 (pow_pos (by decide) _)
    have hev : 2 ∣ 2 ^ (2 * e + 1) := dvd_pow_self 2 (Nat.succ_ne_zero _)
    exact Nat.odd_iff.mpr (by omega)
  · rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq (Nat.odd_iff.mpr hq_odd),
      Nat.not_odd_iff_even]
    exact ⟨e, by omega⟩

private lemma odd_m_and_opn_mc {n : ℕ} (P : OddPerfectParams n) :
    Odd P.m ∧ Odd n ∧ Nat.Perfect n := by
  have hsum_mod : ∀ (r k N : ℕ), r % k = 1 → (∑ i ∈ Finset.range N, r ^ i) % k = N % k :=
    fun r k N hr ↦ by
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
      | succ N ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow, ← Nat.add_mod]
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hσm : Odd (σ 1 (P.m ^ 2)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne')]
    refine Finset.prod_induction (fun q ↦ σ 1 (q ^ (P.m ^ 2).factorization q)) Odd
      (fun _ _ ha hb ↦ ha.mul hb) (by decide) fun q hq ↦ ?_
    rw [show (P.m ^ 2).factorization q = 2 * P.m.factorization q by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]]
    exact odd_sigma_pow_two_mul_mc (Nat.prime_of_mem_primeFactors hq) _
  rw [P.hsigma_m] at hσm
  have hs_odd : Odd P.s := odd_of_dvd_odd_mc hσm ⟨P.p ^ P.α * P.u ^ 2, by ring⟩
  have hu_odd : Odd P.u := odd_of_dvd_odd_mc hσm ⟨P.p ^ P.α * P.s * P.u, by ring⟩
  have hv_odd : Odd P.v := Nat.odd_iff.mpr (by
    have hσp := P.hsigma_p; rw [sigma_one_prime_pow P.hp_prime] at hσp
    have hmod2 : (2 * P.s * P.v ^ 2) % 4 = 2 := by
      rw [← hσp, hsum_mod P.p 4 _ P.hp4]; have := P.hα4; omega
    by_contra h
    rcases (show 2 ∣ P.v by omega) with ⟨t, ht⟩
    have : 4 ∣ 2 * P.s * P.v ^ 2 := ⟨2 * P.s * t ^ 2, by rw [ht]; ring⟩
    omega)
  have hm_odd : Odd P.m := (hs_odd.mul hu_odd).mul hv_odd
  have hn_odd : Odd n := by
    rw [P.hn_eq]; exact (Nat.odd_iff.mpr (by have := P.hp4; omega)).pow.mul hm_odd.pow
  have hn_pos : 0 < n := by
    rw [P.hn_eq]; exact Nat.mul_pos (pow_pos P.hp_prime.pos _) (pow_pos hm_pos 2)
  have hσn : σ 1 n = 2 * n :=
    calc σ 1 n = σ 1 (P.p ^ P.α * P.m ^ 2) := congrArg (σ 1) P.hn_eq
      _ = σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) :=
          isMultiplicative_sigma.map_mul_of_coprime ((P.hcop.pow_left P.α).pow_right 2)
      _ = 2 * (P.p ^ P.α * P.m ^ 2) := by
          rw [P.hsigma_p, P.hsigma_m]; dsimp only [OddPerfectParams.m]; ring
      _ = 2 * n := congrArg (2 * ·) P.hn_eq.symm
  exact ⟨hm_odd, hn_odd,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mpr (by rw [← sigma_one_apply]; exact hσn)⟩

private lemma le_nthLargestPrimeFactor_one_of_mem_mc {n q : ℕ} (hq : q ∈ n.primeFactors) :
    q ≤ nthLargestPrimeFactor n 1 := by
  unfold nthLargestPrimeFactor
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
  have hmem : q ∈ n.primeFactors.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hq
  have hpair : (n.primeFactors.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Finset.pairwise_sort n.primeFactors (· ≥ ·)
  cases hL : n.primeFactors.sort (· ≥ ·) with
  | nil => rw [hL] at hmem; exact absurd hmem List.not_mem_nil
  | cons a t =>
    rw [hL] at hmem hpair
    simp only [List.getD_cons_zero]
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact le_rfl
    · exact (List.pairwise_cons.mp hpair).1 q ht

private lemma n_factorization_eq_two_mul_m_mc {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : n.factorization q = 2 * P.m.factorization q := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hp_not := (omega_and_radical_eq_of_params n P).2.1
  conv_lhs => rw [P.hn_eq]
  rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
    add_apply, Nat.factorization_pow, smul_apply,
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hp_not (((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) P.hp_prime).mp hd) ▸ hq),
    smul_zero, zero_add, Nat.factorization_pow, smul_apply, smul_eq_mul]

private lemma one_le_bigOmega_of_one_lt_mc {x : ℕ} (hx : 1 < x) : 1 ≤ bigOmega x := by
  by_contra h0
  have hlen0 : x.primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by unfold bigOmega at h0; omega)
  have hprod := Nat.prod_primeFactorsList (by omega : x ≠ 0)
  rw [hlen0, List.prod_nil] at hprod; omega

private lemma prime_dvd_finset_prod_mc {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private lemma isoscalar_scale_down_mc {p₁ P₁ q e E : ℕ} (hp₁_pos : 0 < p₁)
    (hp₁_le : p₁ ≤ P₁) (hq_le : q ≤ P₁) (he : e ≤ E)
    (hiso : 2 * P₁ ^ (2 * E) ≤ p₁ ^ (2 * E + 1)) :
    2 * q ^ (2 * e) ≤ p₁ ^ (2 * e + 1) := by
  have hmul : (2 * q ^ (2 * e)) * p₁ ^ (2 * (E - e)) ≤ p₁ ^ (2 * e + 1) * p₁ ^ (2 * (E - e)) :=
    calc (2 * q ^ (2 * e)) * p₁ ^ (2 * (E - e))
        ≤ (2 * P₁ ^ (2 * e)) * P₁ ^ (2 * (E - e)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq_le _))
            (Nat.pow_le_pow_left hp₁_le _)
      _ = 2 * P₁ ^ (2 * e + 2 * (E - e)) := by rw [mul_assoc, ← pow_add]
      _ = 2 * P₁ ^ (2 * E) := by rw [show 2 * e + 2 * (E - e) = 2 * E by omega]
      _ ≤ p₁ ^ (2 * E + 1) := hiso
      _ = p₁ ^ ((2 * e + 1) + 2 * (E - e)) := by rw [show (2 * e + 1) + 2 * (E - e) = 2 * E + 1 by omega]
      _ = p₁ ^ (2 * e + 1) * p₁ ^ (2 * (E - e)) := pow_add _ _ _
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp₁_pos _)

/-! ### Part 1 — Universal Pure-`ℕ` `Ω`-Conservation Iso-Scalarity Kill (ALL `k`-Color Graphs, `P₀ = 0`) -/

/-- **Universal Pure-`ℕ` `Ω`-Conservation Iso-Scalarity Kill**:
for every OPN `n` with `P : OddPerfectParams n`, every uniform exponent cap `1 ≤ E`
(`∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ E`), and iso-scalar condition
`2 * P₁(n) ^ (2 * E) ≤ p₁(n) ^ (2 * E + 1)`:
- `P.α + 2 ≤ bigOmega (σ 1 (P.p ^ P.α))`,
- `n.minFac ^ (P.α + 1) ≤ P.s * P.v ^ 2 ∧ P.s * P.v ^ 2 < P.p ^ P.α`,
- `2 * E < P.α` (for ALL `k`-color graphs with `P₀ = 0`). -/
theorem opn_isoscalar_omega_conservation_forces_alpha_gt_two_E {n E : ℕ}
    (P : OddPerfectParams n) (hE : 1 ≤ E)
    (hbound : ∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ E)
    (hiso : 2 * (nthLargestPrimeFactor n 1) ^ (2 * E) ≤ n.minFac ^ (2 * E + 1)) :
    P.α + 2 ≤ bigOmega (σ 1 (P.p ^ P.α)) ∧
    (n.minFac ^ (P.α + 1) ≤ P.s * P.v ^ 2 ∧ P.s * P.v ^ 2 < P.p ^ P.α) ∧
    2 * E < P.α := by
  set p₁ := n.minFac; set P₁ := nthLargestPrimeFactor n 1
  obtain ⟨_, _, _⟩ := odd_m_and_opn_mc P
  obtain ⟨hpf_eq, _, _, _⟩ := omega_and_radical_eq_of_params n P
  obtain ⟨hp₁_mem, he₁_ge1, hΩ_p₁⟩ := minFac_omega_sigma_lt_two_mul_e P
  have hp₁_pr : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
  have hp₁_le_P₁ : p₁ ≤ P₁ :=
    le_nthLargestPrimeFactor_one_of_mem_mc (hpf_eq ▸ Finset.mem_insert_of_mem hp₁_mem)
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hσm2_dvd_2n : σ 1 (P.m ^ 2) ∣ 2 * n := ⟨σ 1 (P.p ^ P.α), by
    (conv_lhs => rw [P.hn_eq]); rw [P.hsigma_p, P.hsigma_m]; ring⟩
  have hΩ_le_all : ∀ q ∈ P.m.primeFactors,
      bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) ≤ 2 * P.m.factorization q := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_le_P₁ : q ≤ P₁ :=
      le_nthLargestPrimeFactor_one_of_mem_mc (hpf_eq ▸ Finset.mem_insert_of_mem hq)
    have hsc := isoscalar_scale_down_mc hp₁_pr.pos hp₁_le_P₁ hq_le_P₁ (hbound q hq) hiso
    have hσ_odd : Odd (σ 1 (q ^ (2 * P.m.factorization q))) := odd_sigma_pow_two_mul_mc hq_pr _
    have hσ_ne0 : σ 1 (q ^ (2 * P.m.factorization q)) ≠ 0 :=
      fun h0 ↦ Nat.not_odd_zero (h0 ▸ hσ_odd)
    have hσq_dvd : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
        Nat.primeFactors_pow P.m (by decide),
        ← show (P.m ^ 2).factorization q = 2 * P.m.factorization q by
          rw [Nat.factorization_pow, smul_apply, smul_eq_mul]]
      exact Finset.dvd_prod_of_mem _ hq
    have hpow_le : p₁ ^ bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) ≤
        σ 1 (q ^ (2 * P.m.factorization q)) :=
      pow_bigOmega_le_of_forall_prime_dvd hσ_ne0 fun r hr hdvd ↦ by
        have hr_dvd_n : r ∣ n :=
          (hr.dvd_mul.mp (dvd_trans (dvd_trans hdvd hσq_dvd) hσm2_dvd_2n)).resolve_left fun h2 ↦
            (Nat.not_even_iff_odd.mpr hσ_odd)
              (even_iff_two_dvd.mpr (((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2) ▸ hdvd))
        exact Nat.minFac_le_of_dvd hr.two_le hr_dvd_n
    have hpow_lt : p₁ ^ bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) <
        p₁ ^ (2 * P.m.factorization q + 1) :=
      lt_of_le_of_lt hpow_le (lt_of_lt_of_le (sigma_prime_pow_lt_two_mul_pow hq_pr) hsc)
    have hlt := (Nat.pow_lt_pow_iff_right hp₁_pr.one_lt).mp hpow_lt
    omega
  have hsum_strict :
      (∑ q ∈ P.m.primeFactors, bigOmega (σ 1 (q ^ (2 * P.m.factorization q)))) + 1 ≤
        ∑ q ∈ P.m.primeFactors, (2 * P.m.factorization q) := by
    rw [← Finset.add_sum_erase _ _ hp₁_mem, ← Finset.add_sum_erase _ _ hp₁_mem]
    have hrest :
        ∑ q ∈ P.m.primeFactors.erase n.minFac, bigOmega (σ 1 (q ^ (2 * P.m.factorization q))) ≤
          ∑ q ∈ P.m.primeFactors.erase n.minFac, (2 * P.m.factorization q) :=
      Finset.sum_le_sum fun q hq ↦ hΩ_le_all q (Finset.mem_of_mem_erase hq)
    omega
  have hcons := (opn_bigOmega_conservation_law P).1
  have hΩ_p : P.α + 2 ≤ bigOmega (σ 1 (P.p ^ P.α)) := by omega
  have hsv_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hΩ_sv : P.α + 1 ≤ bigOmega (P.s * P.v ^ 2) := by
    have hσp_eq : σ 1 (P.p ^ P.α) = 2 * (P.s * P.v ^ 2) := by rw [P.hsigma_p]; ring
    rw [hσp_eq, bigOmega_mul_eq (by decide) hsv_pos.ne',
      show bigOmega 2 = 1 from by
        simp only [bigOmega, Nat.primeFactorsList_prime Nat.prime_two, List.length_singleton]] at hΩ_p
    omega
  have hp₁_pow_le_sv : p₁ ^ (P.α + 1) ≤ P.s * P.v ^ 2 :=
    (Nat.pow_le_pow_right hp₁_pr.pos hΩ_sv).trans
      (pow_bigOmega_le_of_forall_prime_dvd hsv_pos.ne' fun r hr hdvd ↦ by
        have hr_dvd_n : r ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_trans hdvd ⟨P.s * P.u ^ 2, by ring⟩) _
        exact Nat.minFac_le_of_dvd hr.two_le hr_dvd_n)
  have hsv_lt_pα : P.s * P.v ^ 2 < P.p ^ P.α := by
    have hab := (odd_perfect_abundancy_bounds P).1
    rw [P.hsigma_p, show 4 * (2 * P.s * P.v ^ 2) = 8 * (P.s * P.v ^ 2) by ring] at hab; omega
  have hp_le_P₁ : P.p ≤ P₁ :=
    le_nthLargestPrimeFactor_one_of_mem_mc (hpf_eq ▸ Finset.mem_insert_self _ _)
  have hp₁_lt_P₁ : p₁ ^ (P.α + 1) < P₁ ^ P.α :=
    lt_of_le_of_lt hp₁_pow_le_sv (lt_of_lt_of_le hsv_lt_pα (Nat.pow_le_pow_left hp_le_P₁ P.α))
  have hpow_chain : p₁ ^ (2 * E * (P.α + 1)) < p₁ ^ ((2 * E + 1) * P.α) :=
    calc p₁ ^ (2 * E * (P.α + 1))
        = (p₁ ^ (P.α + 1)) ^ (2 * E) := by rw [mul_comm, pow_mul]
      _ < (P₁ ^ P.α) ^ (2 * E) := Nat.pow_lt_pow_left hp₁_lt_P₁ (by omega)
      _ = (P₁ ^ (2 * E)) ^ P.α := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 * P₁ ^ (2 * E)) ^ P.α := Nat.pow_le_pow_left (by omega) P.α
      _ ≤ (p₁ ^ (2 * E + 1)) ^ P.α := Nat.pow_le_pow_left hiso P.α
      _ = p₁ ^ ((2 * E + 1) * P.α) := (pow_mul _ _ _).symm
  have hexp_lt : 2 * E * (P.α + 1) < (2 * E + 1) * P.α :=
    (Nat.pow_lt_pow_iff_right hp₁_pr.one_lt).mp hpow_chain
  have h2E_lt_α : 2 * E < P.α := by nlinarith
  exact ⟨hΩ_p, ⟨hp₁_pow_le_sv, hsv_lt_pα⟩, h2E_lt_α⟩

/-- **Corollary (`P.α = 1`, `P₀ = 0`, all `k`-color graphs)**:
no odd perfect number with `P.α = 1` and bounded even-part exponents `≤ E` (`1 ≤ E`) can satisfy
`2 * P₁(n) ^ (2 * E) ≤ p₁(n) ^ (2 * E + 1)`. -/
theorem opn_alpha_one_no_isoscalar_pure_nat {n E : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hE : 1 ≤ E)
    (hbound : ∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ E) :
    2 * (nthLargestPrimeFactor n 1) ^ (2 * E) ≤ n.minFac ^ (2 * E + 1) → False := fun hiso ↦ by
  have h := (opn_isoscalar_omega_conservation_forces_alpha_gt_two_E P hE hbound hiso).2.2
  omega

/-- **Iso-Scalar Subgraph Injection Lower Bound**:
for any nonempty iso-scalar subgraph `V ⊆ P.m.primeFactors` (`∀ q ∈ V, v_q(m) ≤ E`,
`2 * (V.max')^(2E) ≤ (V.min')^(2E+1)`), the number of strictly upward-pointing vertices in `V`
is bounded above by `Ω(sigmaFlow n (n.primeFactors \ V) V)` (which is at least `1`). -/
theorem iso_scalar_subgraph_injection_lower_bound {n E : ℕ}
    (P : OddPerfectParams n) {V : Finset ℕ} (hVne : V.Nonempty)
    (hV : V ⊆ P.m.primeFactors) (hE : 1 ≤ E)
    (hbound : ∀ q ∈ V, P.m.factorization q ≤ E)
    (hiso : 2 * (V.max' hVne) ^ (2 * E) ≤ (V.min' hVne) ^ (2 * E + 1)) :
    ({q ∈ V | ∀ r ∈ V, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) → q < r}).card ≤
      bigOmega (sigmaFlow n (n.primeFactors \ V) V) ∧
    1 ≤ bigOmega (sigmaFlow n (n.primeFactors \ V) V) := by
  have _ := hE
  obtain ⟨hm_odd, _, _⟩ := odd_m_and_opn_mc P
  obtain ⟨hpf_eq, hp_not_m, _, _⟩ := omega_and_radical_eq_of_params n P
  have hV_n : V ⊆ n.primeFactors := hV.trans (hpf_eq ▸ Finset.subset_insert _ _)
  have hp_not_V : P.p ∉ V := fun h ↦ hp_not_m (hV h)
  have hcut := sigmaFlow_cut_balance_nat P hV_n hp_not_V
  have hpart_eq : partPow n V = sigmaFlow n V V * sigmaFlow n (n.primeFactors \ V) V := hcut.1
  have hin_gt1 : 1 < sigmaFlow n (n.primeFactors \ V) V := (hcut.2.2.2 hVne).1
  have hΩ_in_ge1 : 1 ≤ bigOmega (sigmaFlow n (n.primeFactors \ V) V) :=
    one_le_bigOmega_of_one_lt_mc hin_gt1
  set vMin := V.min' hVne; set vMax := V.max' hVne
  have hvMin_pr : vMin.Prime := Nat.prime_of_mem_primeFactors (hV (Finset.min'_mem V hVne))
  have hvMin_le_vMax : vMin ≤ vMax := Finset.min'_le V vMax (Finset.max'_mem V hVne)
  let F : ℕ → ℕ := fun q ↦ ∏ r ∈ V, r ^ (σ 1 (q ^ n.factorization q)).factorization r
  have hF_ne0 : ∀ q ∈ V, F q ≠ 0 := fun q _ ↦
    (Finset.prod_pos fun r hr ↦ pow_pos (Nat.prime_of_mem_primeFactors (hV hr)).pos _).ne'
  have hF_props : ∀ q ∈ V,
      F q ∣ σ 1 (q ^ (2 * P.m.factorization q)) ∧
      (∀ r : ℕ, r.Prime → r ∣ F q → r ∈ V ∧ r ∣ σ 1 (q ^ (2 * P.m.factorization q))) := by
    intro q hq
    set S := σ 1 (q ^ (2 * P.m.factorization q))
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hV hq)
    have hS_ne0 : S ≠ 0 := (fun h0 ↦ Nat.not_odd_zero (h0 ▸ odd_sigma_pow_two_mul_mc hq_pr _))
    have hFq_eq : F q = ∏ r ∈ V, r ^ S.factorization r := by
      dsimp only [F]; rw [n_factorization_eq_two_mul_m_mc P (hV hq)]
    have hFq_dvd : F q ∣ S := by
      rw [hFq_eq]
      have hsub_eq : ∏ r ∈ V ∩ S.primeFactors, r ^ S.factorization r =
          ∏ r ∈ V, r ^ S.factorization r :=
        Finset.prod_subset Finset.inter_subset_left fun r hr hnot ↦ by
          have hr_not : r ∉ S.primeFactors := fun hmem ↦ hnot (Finset.mem_inter.mpr ⟨hr, hmem⟩)
          rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hr_not
          rw [hr_not, pow_zero]
      rw [← hsub_eq]
      calc ∏ r ∈ V ∩ S.primeFactors, r ^ S.factorization r
          ∣ ∏ r ∈ S.primeFactors, r ^ S.factorization r :=
            Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
        _ = S := (Nat.prod_primeFactors_pow_factorization hS_ne0).symm
    refine ⟨hFq_dvd, fun r hr hdvd ↦ ?_⟩
    rw [hFq_eq] at hdvd
    obtain ⟨r', hr'V, hrr'⟩ := prime_dvd_finset_prod_mc V (fun r' ↦ r' ^ S.factorization r') hr hdvd
    have hr_eq : r = r' :=
      (Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors (hV hr'V))).mp
        (hr.dvd_of_dvd_pow hrr')
    exact ⟨hr_eq ▸ hr'V, dvd_trans (hFq_eq ▸ hdvd) hFq_dvd⟩
  have hΩ_F_le : ∀ q ∈ V, bigOmega (F q) ≤ 2 * P.m.factorization q := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hV hq)
    have hS_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) :=
      Nat.pos_of_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ odd_sigma_pow_two_mul_mc hq_pr _)
    have hsc := isoscalar_scale_down_mc hvMin_pr.pos hvMin_le_vMax (Finset.le_max' V q hq)
      (hbound q hq) hiso
    have hpow_lt : vMin ^ bigOmega (F q) < vMin ^ (2 * P.m.factorization q + 1) :=
      calc vMin ^ bigOmega (F q)
          ≤ F q := pow_bigOmega_le_of_forall_prime_dvd (hF_ne0 q hq) fun r hr hdvd ↦
            Finset.min'_le V r ((hF_props q hq).2 r hr hdvd).1
        _ ≤ σ 1 (q ^ (2 * P.m.factorization q)) := Nat.le_of_dvd hS_pos (hF_props q hq).1
        _ < 2 * q ^ (2 * P.m.factorization q) := sigma_prime_pow_lt_two_mul_pow hq_pr
        _ ≤ vMin ^ (2 * P.m.factorization q + 1) := hsc
    have hlt := (Nat.pow_lt_pow_iff_right hvMin_pr.one_lt).mp hpow_lt
    omega
  set V_up := {q ∈ V | ∀ r ∈ V, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) → q < r}
  have hΩ_F_up : ∀ q ∈ V_up, bigOmega (F q) + 1 ≤ 2 * P.m.factorization q := by
    intro q hq
    obtain ⟨hqV, hgt⟩ := Finset.mem_filter.mp hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hV hqV)
    have hq_odd : Odd q := odd_of_dvd_odd_mc hm_odd (Nat.dvd_of_mem_primeFactors (hV hqV))
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_odd; omega
    have he1 : 1 ≤ P.m.factorization q := by
      have : P.m.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hV hqV
      omega
    have hS_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) :=
      Nat.pos_of_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ odd_sigma_pow_two_mul_mc hq_pr _)
    have hpow_lt : (q + 2) ^ bigOmega (F q) < (q + 2) ^ (2 * P.m.factorization q) :=
      calc (q + 2) ^ bigOmega (F q)
          ≤ F q := pow_bigOmega_le_of_forall_prime_dvd (hF_ne0 q hqV) fun r hr hdvd ↦ by
            obtain ⟨hrV, hrσ⟩ := (hF_props q hqV).2 r hr hdvd
            have hqr : q < r := hgt r hrV hrσ
            have hr_odd : Odd r := odd_of_dvd_odd_mc hm_odd (Nat.dvd_of_mem_primeFactors (hV hrV))
            have := Nat.odd_iff.mp hq_odd; have := Nat.odd_iff.mp hr_odd; omega
        _ ≤ σ 1 (q ^ (2 * P.m.factorization q)) := Nat.le_of_dvd hS_pos (hF_props q hqV).1
        _ < (q + 2) ^ (2 * P.m.factorization q) :=
            sigma_prime_pow_lt_add_two_pow hq_pr hq3 (by omega)
    have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < q + 2)).mp hpow_lt
    omega
  have hΩ_part : bigOmega (partPow n V) = ∑ q ∈ V, (2 * P.m.factorization q) := by
    unfold partPow
    rw [bigOmega_prod V (fun q ↦ q ^ n.factorization q)
      (fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hV hq)).ne_zero)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [bigOmega_prime_pow (Nat.prime_of_mem_primeFactors (hV hq)),
      n_factorization_eq_two_mul_m_mc P (hV hq)]
  have hΩ_VV : bigOmega (sigmaFlow n V V) = ∑ q ∈ V, bigOmega (F q) := by
    change bigOmega (∏ q ∈ V, F q) = ∑ q ∈ V, bigOmega (F q)
    exact bigOmega_prod V F hF_ne0
  have hΩ_eq : ∑ q ∈ V, (2 * P.m.factorization q) =
      (∑ q ∈ V, bigOmega (F q)) + bigOmega (sigmaFlow n (n.primeFactors \ V) V) := by
    have hVV_ne0 : sigmaFlow n V V ≠ 0 := Finset.prod_ne_zero_iff.mpr hF_ne0
    have hin_ne0 : sigmaFlow n (n.primeFactors \ V) V ≠ 0 := by omega
    rw [← hΩ_part, ← hΩ_VV, ← bigOmega_mul_eq hVV_ne0 hin_ne0, ← hpart_eq]
  have hsum_card : (∑ q ∈ V, bigOmega (F q)) + V_up.card ≤ ∑ q ∈ V, (2 * P.m.factorization q) := by
    have hV_split : ∑ q ∈ V, bigOmega (F q) =
        (∑ q ∈ V_up, bigOmega (F q)) + ∑ q ∈ V \ V_up, bigOmega (F q) :=
      (Finset.sum_sdiff (Finset.filter_subset _ V)).symm.trans (add_comm _ _)
    have hE_split : ∑ q ∈ V, (2 * P.m.factorization q) =
        (∑ q ∈ V_up, (2 * P.m.factorization q)) + ∑ q ∈ V \ V_up, (2 * P.m.factorization q) :=
      (Finset.sum_sdiff (Finset.filter_subset _ V)).symm.trans (add_comm _ _)
    rw [hV_split, hE_split]
    have h1 : (∑ q ∈ V_up, bigOmega (F q)) + V_up.card ≤ ∑ q ∈ V_up, (2 * P.m.factorization q) := by
      have hcard : V_up.card = ∑ _q ∈ V_up, (1 : ℕ) := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [hcard, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q hq ↦ hΩ_F_up q hq
    have h2 : ∑ q ∈ V \ V_up, bigOmega (F q) ≤ ∑ q ∈ V \ V_up, (2 * P.m.factorization q) :=
      Finset.sum_le_sum fun q hq ↦ hΩ_F_le q (Finset.mem_sdiff.mp hq).1
    omega
  exact ⟨by omega, hΩ_in_ge1⟩

/-! ### Part 2 — Integral-Free Mertens Mod 5 (`1/4`) & Mod 13 (`1/12`) -/

/-- Primitive `4`-th root of unity `ζ₄ = i` (algebraic, zero trigonometry). -/
@[expose] def ζ₄ : ℂ := Complex.I
/-- Discrete logarithm modulo `5` in base `2`. -/
@[expose] def dlog5 (r : ℕ) : ℕ :=
  match r with | 1 => 0 | 2 => 1 | 4 => 2 | 3 => 3 | _ => 0
/-- Dirichlet character `χ₅^j` modulo `5`. -/
@[expose] noncomputable def chi5 (j n : ℕ) : ℂ :=
  if n % 5 = 0 then 0 else ζ₄ ^ (j * dlog5 (n % 5))

private def re5Z (j r : ℕ) : ℤ :=
  if r % 5 = 0 then 0 else match (j * dlog5 (r % 5)) % 4 with | 0 => 1 | 2 => -1 | _ => 0
private def im5Z (j r : ℕ) : ℤ :=
  if r % 5 = 0 then 0 else match (j * dlog5 (r % 5)) % 4 with | 1 => 1 | 3 => -1 | _ => 0

private lemma chi5_props_mc (j : ℕ) :
    (∀ a b, chi5 j (a * b) = chi5 j a * chi5 j b) ∧ (∀ n, ‖chi5 j n‖ ≤ 1) ∧
    (∀ n, (chi5 j n).re = (re5Z j (n % 5) : ℝ) ∧ (chi5 j n).im = (im5Z j (n % 5) : ℝ)) := by
  have hnorm4 : ‖ζ₄‖ = 1 := Complex.norm_I
  have hz2 : ζ₄ ^ 2 = -1 := Complex.I_sq
  have hz3 : ζ₄ ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hz2, neg_one_mul]; rfl
  have hz4 : ζ₄ ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hz2, neg_one_sq]
  have hmod4 : ∀ k : ℕ, ζ₄ ^ k = ζ₄ ^ (k % 4) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, hz4, one_pow, one_mul]
  obtain ⟨hmul, hnorm⟩ := pow_dlog_mul_norm_bm (q := 5) (d := 4) (by decide) hz4 hnorm4
    (by decide : ∀ a b : Fin 5, a.val ≠ 0 → b.val ≠ 0 →
      (a.val * b.val) % 5 ≠ 0 ∧ dlog5 ((a.val * b.val) % 5) % 4 = (dlog5 a.val + dlog5 b.val) % 4) j
  refine ⟨hmul, hnorm, fun n ↦ ?_⟩
  unfold chi5 re5Z im5Z; rw [Nat.mod_mod]; split_ifs
  · simp only [Complex.zero_re, Complex.zero_im, Int.cast_zero, and_self]
  · rw [hmod4]
    have hlt : (j * dlog5 (n % 5)) % 4 < 4 := Nat.mod_lt _ (by decide)
    set m := (j * dlog5 (n % 5)) % 4
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with h | h | h | h <;> rw [h]
    · exact ⟨by simp only [pow_zero, Complex.one_re, Int.cast_one],
        by simp only [pow_zero, Complex.one_im, Int.cast_zero]⟩
    · exact ⟨by simp only [pow_one, ζ₄, Complex.I_re, Int.cast_zero],
        by simp only [pow_one, ζ₄, Complex.I_im, Int.cast_one]⟩
    · exact ⟨by rw [hz2]; simp only [Complex.neg_re, Complex.one_re, Int.cast_neg, Int.cast_one],
        by rw [hz2]; simp only [Complex.neg_im, Complex.one_im, neg_zero, Int.cast_zero]⟩
    · exact ⟨by rw [hz3]; simp only [Complex.neg_re, Complex.I_re, neg_zero, Int.cast_zero],
        by rw [hz3]; simp only [Complex.neg_im, Complex.I_im, Int.cast_neg, Int.cast_one]⟩

private lemma abs_re_M_chi5_le_mc {j N : ℕ} (hj : j = 1 ∨ j = 2) (hN : 1 ≤ N) :
    |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (chi5 j p).re * (Real.log (p : ℝ) / (p : ℝ))| ≤ 96 := by
  have hcert : ∀ j ∈ ({1, 2} : Finset ℕ),
      (∑ n ∈ Finset.Icc 1 5, re5Z j n = 0) ∧
      (∀ k ∈ Finset.range 5, |∑ n ∈ Finset.Icc 1 k, re5Z j n| ≤ 1) ∧
      (∑ n ∈ Finset.Icc 1 5, im5Z j n = 0) ∧
      (∀ k ∈ Finset.range 5, |∑ n ∈ Finset.Icc 1 k, im5Z j n| ≤ 1) ∧
      (∀ M ∈ Finset.Icc 1 5, (10 : ℤ) ≤ ∑ m ∈ Finset.Icc 1 M, re5Z j m * ((60 / m : ℕ) : ℤ)) ∧
      ((20 : ℤ) ≤ ∑ m ∈ Finset.Icc 1 5, re5Z j m * ((60 / m : ℕ) : ℤ)) := by decide
  obtain ⟨hmul, hnorm, hreim⟩ := chi5_props_mc j
  obtain ⟨hre0, hreB, him0, himB, hTsmall, hTbig⟩ :=
    hcert j (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hj)
  have hre_sum : ∀ k, ∑ n ∈ Finset.Icc 1 k, (chi5 j n).re = ((∑ n ∈ Finset.Icc 1 k, re5Z j n : ℤ) : ℝ) :=
    fun k ↦ by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [(hreim n).1]; unfold re5Z; rw [Nat.mod_mod]
  have him_sum : ∀ k, ∑ n ∈ Finset.Icc 1 k, (chi5 j n).im = ((∑ n ∈ Finset.Icc 1 k, im5Z j n : ℤ) : ℝ) :=
    fun k ↦ by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [(hreim n).2]; unfold im5Z; rw [Nat.mod_mod]
  have hT_scale : ∀ M ≤ 5, 60 * ∑ m ∈ Finset.Icc 1 M, (chi5 j m).re / (m : ℝ) =
      ((∑ m ∈ Finset.Icc 1 M, re5Z j m * ((60 / m : ℕ) : ℤ) : ℤ) : ℝ) := fun M hM ↦ by
    have hs := scale_harmonic_sum_bm (L := 60) (q := 5) (by decide) hM (fun m ↦ (chi5 j m).re)
    push_cast at hs; rw [hs, Int.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have hre_m : (chi5 j m).re = (re5Z j m : ℝ) := by
        rw [(hreim m).1]; unfold re5Z; rw [Nat.mod_mod]
      rw [hre_m, Int.cast_mul, Int.cast_natCast]
  refine abs_re_M_periodic_le_bm (q := 5) (B_r := 1) (B_i := 1) (c₀ := 1 / 6) (Bout := 96)
    (by decide) hN (by norm_num) (by norm_num) (by norm_num) hmul hnorm
    (fun n ↦ by rw [(hreim _).1, (hreim _).1, Nat.add_mod_right])
    (fun n ↦ by rw [(hreim _).2, (hreim _).2, Nat.add_mod_right])
    (by rw [hre_sum, hre0, Int.cast_zero]) (by rw [him_sum, him0, Int.cast_zero])
    (fun k hk ↦ by
      rw [hre_sum, ← Int.cast_abs]; exact_mod_cast hreB k (Finset.mem_range.mpr hk))
    (fun k hk ↦ by
      rw [him_sum, ← Int.cast_abs]; exact_mod_cast himB k (Finset.mem_range.mpr hk))
    (fun M hM ↦ by
      have hsc := hT_scale M (Finset.mem_Icc.mp hM).2
      have hle : (10 : ℝ) ≤ ((∑ m ∈ Finset.Icc 1 M, re5Z j m * ((60 / m : ℕ) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hTsmall M hM
      linarith)
    (by
      have hsc := hT_scale 5 le_rfl
      have hle : (20 : ℝ) ≤ ((∑ m ∈ Finset.Icc 1 5, re5Z j m * ((60 / m : ℕ) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hTbig
      push_cast; linarith)
    (by norm_num)

/-- Explicit integral-free Mertens' second theorem for `p ≡ 1 (mod 5)` (`6 ≤ a ≤ N`, coeff `1/4`). -/
theorem mertens_mod5_one_upper {a N : ℕ} (ha : 6 ≤ a) (haN : a ≤ N) :
    ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 5 = 1), (1 : ℝ) / (p : ℝ) ≤
      (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + (146 : ℝ) / Real.log (a : ℝ) := by
  have horth : ∀ r ∈ Finset.Icc 1 4, (1 : ℤ) + 2 * re5Z 1 r + re5Z 2 r = if r = 1 then 4 else 0 := by
    decide
  refine mertens_prog_upper_bm (q₀ := 5)
    (w := fun p ↦ 1 + 2 * (chi5 1 p).re + (chi5 2 p).re)
    (D := 4) (B := 288) (C := 146) (by norm_num) ha haN (by norm_num)
    (by simp only [chi5, Nat.mod_self, ↓reduceIte, Complex.zero_re]; norm_num) (by decide)
    (fun p hp hp5 ↦ ?_) (fun k hk ↦ ?_) (by norm_num)
  · have hmod0 : p % 5 ≠ 0 := fun h0 ↦
      hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hrc := congrArg (fun z : ℤ ↦ (z : ℝ))
      (horth (p % 5) (Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt p (by decide : 0 < 5); omega⟩))
    rw [((chi5_props_mc 1).2.2 p).1, ((chi5_props_mc 2).2.2 p).1]
    push_cast at hrc; split_ifs at hrc ⊢ <;> linarith
  · rw [show ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
        (1 + 2 * (chi5 1 p).re + (chi5 2 p).re - 1) * (Real.log (p : ℝ) / (p : ℝ)) =
        2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi5 1 p).re * (Real.log (p : ℝ) / (p : ℝ))) +
        (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi5 2 p).re * (Real.log (p : ℝ) / (p : ℝ))) by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring]
    have h1 := abs_le.mp (abs_re_M_chi5_le_mc (Or.inl rfl) hk)
    have h2 := abs_le.mp (abs_re_M_chi5_le_mc (Or.inr rfl) hk)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Primitive `12`-th root of unity `ζ₁₂ = √3 / 2 + i / 2` (algebraic, zero trigonometry). -/
@[expose] noncomputable def ζ₁₂ : ℂ := ⟨Real.sqrt 3 / 2, (1 : ℝ) / 2⟩
/-- Discrete logarithm modulo `13` in base `2`. -/
@[expose] def dlog13 (r : ℕ) : ℕ :=
  match r with
  | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3 | 3 => 4 | 6 => 5
  | 12 => 6 | 11 => 7 | 9 => 8 | 5 => 9 | 10 => 10 | 7 => 11 | _ => 0
/-- Dirichlet character `χ₁₃^j` modulo `13`. -/
@[expose] noncomputable def chi13 (j n : ℕ) : ℂ :=
  if n % 13 = 0 then 0 else ζ₁₂ ^ (j * dlog13 (n % 13))

private def re13AZ (j r : ℕ) : ℤ :=
  if r % 13 = 0 then 0 else
    match (j * dlog13 (r % 13)) % 12 with
    | 0 => 2 | 2 => 1 | 4 => -1 | 6 => -2 | 8 => -1 | 10 => 1 | _ => 0
private def re13BZ (j r : ℕ) : ℤ :=
  if r % 13 = 0 then 0 else
    match (j * dlog13 (r % 13)) % 12 with
    | 1 => 1 | 5 => -1 | 7 => -1 | 11 => 1 | _ => 0
private def im13AZ (j r : ℕ) : ℤ :=
  if r % 13 = 0 then 0 else
    match (j * dlog13 (r % 13)) % 12 with
    | 1 => 1 | 3 => 2 | 5 => 1 | 7 => -1 | 9 => -2 | 11 => -1 | _ => 0
private def im13BZ (j r : ℕ) : ℤ :=
  if r % 13 = 0 then 0 else
    match (j * dlog13 (r % 13)) % 12 with
    | 2 => 1 | 4 => 1 | 8 => -1 | 10 => -1 | _ => 0
private def r3LoZ (a b : ℤ) : ℤ := 100 * a + if 0 ≤ b then 173 * b else 174 * b
private def r3HiZ (a b : ℤ) : ℤ := 100 * a + if 0 ≤ b then 174 * b else 173 * b

private lemma sqrt3_bounds_mc : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num : ((173 : ℝ) / 100) ^ 2 < 3),
   (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma chi13_props_mc (j : ℕ) :
    (∀ a b, chi13 j (a * b) = chi13 j a * chi13 j b) ∧ (∀ n, ‖chi13 j n‖ ≤ 1) ∧
    (∀ n,
      (chi13 j n).re = ((re13AZ j (n % 13) : ℝ) + (re13BZ j (n % 13) : ℝ) * Real.sqrt 3) / 2 ∧
      (chi13 j n).im = ((im13AZ j (n % 13) : ℝ) + (im13BZ j (n % 13) : ℝ) * Real.sqrt 3) / 2) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm12 : ‖ζ₁₂‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; dsimp only [ζ₁₂]
    rw [show (Real.sqrt 3 / 2) ^ 2 + ((1 : ℝ) / 2) ^ 2 = 1 by linear_combination (1 / 4 : ℝ) * hs3,
      Real.sqrt_one]
  have hz2 : ζ₁₂ ^ 2 = ⟨(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := by
    rw [sq]; exact Complex.ext
      (by simp only [ζ₁₂, Complex.mul_re]; linear_combination (1 / 4 : ℝ) * hs3)
      (by simp only [ζ₁₂, Complex.mul_im]; ring)
  have hz3 : ζ₁₂ ^ 3 = ⟨0, 1⟩ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hz2]
    exact Complex.ext
      (by simp only [ζ₁₂, Complex.mul_re]; ring)
      (by simp only [ζ₁₂, Complex.mul_im]; linear_combination (1 / 4 : ℝ) * hs3)
  have hz4 : ζ₁₂ ^ 4 = ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hz3]
    exact Complex.ext (by simp only [ζ₁₂, Complex.mul_re]; ring)
      (by simp only [ζ₁₂, Complex.mul_im]; ring)
  have hz5 : ζ₁₂ ^ 5 = ⟨-(Real.sqrt 3 / 2), (1 : ℝ) / 2⟩ := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, hz4]
    exact Complex.ext (by simp only [ζ₁₂, Complex.mul_re]; ring)
      (by simp only [ζ₁₂, Complex.mul_im]; linear_combination (1 / 4 : ℝ) * hs3)
  have hz6 : ζ₁₂ ^ 6 = -1 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hz3, sq]
    exact Complex.ext (by simp only [Complex.mul_re, Complex.neg_re, Complex.one_re]; norm_num)
      (by simp only [Complex.mul_im, Complex.neg_im, Complex.one_im]; norm_num)
  have hz12 : ζ₁₂ ^ 12 = 1 := by
    rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, hz6, neg_one_sq]
  have hmod12 : ∀ k : ℕ, ζ₁₂ ^ k = ζ₁₂ ^ (k % 12) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 12]
    rw [pow_add, pow_mul, hz12, one_pow, one_mul]
  have hpow_neg : ∀ m : ℕ, ζ₁₂ ^ (m + 6) = -(ζ₁₂ ^ m) := fun m ↦ by
    rw [pow_add, hz6, mul_neg_one]
  obtain ⟨hmul, hnorm⟩ := pow_dlog_mul_norm_bm (q := 13) (d := 12) (by decide) hz12 hnorm12
    (by decide : ∀ a b : Fin 13, a.val ≠ 0 → b.val ≠ 0 →
      (a.val * b.val) % 13 ≠ 0 ∧ dlog13 ((a.val * b.val) % 13) % 12 = (dlog13 a.val + dlog13 b.val) % 12) j
  refine ⟨hmul, hnorm, fun n ↦ ?_⟩
  unfold chi13 re13AZ re13BZ im13AZ im13BZ; rw [Nat.mod_mod]; split_ifs
  · simp only [Complex.zero_re, Complex.zero_im, Int.cast_zero, zero_mul, add_zero, zero_div, and_self]
  · rw [hmod12]
    have hlt : (j * dlog13 (n % 13)) % 12 < 12 := Nat.mod_lt _ (by decide)
    set m := (j * dlog13 (n % 13)) % 12
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨
        m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with
      h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨by simp only [pow_zero, Complex.one_re]; norm_num,
        by simp only [pow_zero, Complex.one_im]; norm_num⟩
    · exact ⟨by simp only [pow_one, ζ₁₂]; push_cast; ring,
        by simp only [pow_one, ζ₁₂]; push_cast; ring⟩
    · exact ⟨by rw [hz2]; push_cast; ring, by rw [hz2]; push_cast; ring⟩
    · exact ⟨by rw [hz3]; push_cast; ring, by rw [hz3]; push_cast; ring⟩
    · exact ⟨by rw [hz4]; push_cast; ring, by rw [hz4]; push_cast; ring⟩
    · exact ⟨by rw [hz5]; push_cast; ring, by rw [hz5]; push_cast; ring⟩
    · exact ⟨by rw [hz6]; simp only [Complex.neg_re, Complex.one_re]; norm_num,
        by rw [hz6]; simp only [Complex.neg_im, Complex.one_im]; norm_num⟩
    · exact ⟨by rw [show (7 : ℕ) = 1 + 6 from rfl, hpow_neg, pow_one, Complex.neg_re]; dsimp only [ζ₁₂]; push_cast; ring,
        by rw [show (7 : ℕ) = 1 + 6 from rfl, hpow_neg, pow_one, Complex.neg_im]; dsimp only [ζ₁₂]; push_cast; ring⟩
    · exact ⟨by rw [show (8 : ℕ) = 2 + 6 from rfl, hpow_neg, hz2, Complex.neg_re]; push_cast; ring,
        by rw [show (8 : ℕ) = 2 + 6 from rfl, hpow_neg, hz2, Complex.neg_im]; push_cast; ring⟩
    · exact ⟨by rw [show (9 : ℕ) = 3 + 6 from rfl, hpow_neg, hz3, Complex.neg_re]; push_cast; ring,
        by rw [show (9 : ℕ) = 3 + 6 from rfl, hpow_neg, hz3, Complex.neg_im]; push_cast; ring⟩
    · exact ⟨by rw [show (10 : ℕ) = 4 + 6 from rfl, hpow_neg, hz4, Complex.neg_re]; push_cast; ring,
        by rw [show (10 : ℕ) = 4 + 6 from rfl, hpow_neg, hz4, Complex.neg_im]; push_cast; ring⟩
    · exact ⟨by rw [show (11 : ℕ) = 5 + 6 from rfl, hpow_neg, hz5, Complex.neg_re]; push_cast; ring,
        by rw [show (11 : ℕ) = 5 + 6 from rfl, hpow_neg, hz5, Complex.neg_im]; push_cast; ring⟩

private lemma abs_re_M_chi13_le_mc {j N : ℕ}
    (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) (hN : 1 ≤ N) :
    |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (chi13 j p).re * (Real.log (p : ℝ) / (p : ℝ))| ≤ 110 := by
  have hcert : ∀ j ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
      (∑ n ∈ Finset.Icc 1 13, re13AZ j n = 0) ∧ (∑ n ∈ Finset.Icc 1 13, re13BZ j n = 0) ∧
      (∀ k ∈ Finset.range 13,
        -(400 : ℤ) ≤ r3LoZ (∑ n ∈ Finset.Icc 1 k, re13AZ j n) (∑ n ∈ Finset.Icc 1 k, re13BZ j n) ∧
        r3HiZ (∑ n ∈ Finset.Icc 1 k, re13AZ j n) (∑ n ∈ Finset.Icc 1 k, re13BZ j n) ≤ 400) ∧
      (∑ n ∈ Finset.Icc 1 13, im13AZ j n = 0) ∧ (∑ n ∈ Finset.Icc 1 13, im13BZ j n = 0) ∧
      (∀ k ∈ Finset.range 13,
        -(600 : ℤ) ≤ r3LoZ (∑ n ∈ Finset.Icc 1 k, im13AZ j n) (∑ n ∈ Finset.Icc 1 k, im13BZ j n) ∧
        r3HiZ (∑ n ∈ Finset.Icc 1 k, im13AZ j n) (∑ n ∈ Finset.Icc 1 k, im13BZ j n) ≤ 600) ∧
      (∀ M ∈ Finset.Icc 1 13,
        (24024000 : ℤ) ≤ r3LoZ
          (∑ m ∈ Finset.Icc 1 M, re13AZ j m * ((360360 / m : ℕ) : ℤ))
          (∑ m ∈ Finset.Icc 1 M, re13BZ j m * ((360360 / m : ℕ) : ℤ))) ∧
      ((34320000 : ℤ) ≤ r3LoZ
        (∑ m ∈ Finset.Icc 1 13, re13AZ j m * ((360360 / m : ℕ) : ℤ))
        (∑ m ∈ Finset.Icc 1 13, re13BZ j m * ((360360 / m : ℕ) : ℤ))) := by decide
  have hr3_int : ∀ a b : ℤ,
      (r3LoZ a b : ℝ) ≤ 100 * ((a : ℝ) + (b : ℝ) * Real.sqrt 3) ∧
      100 * ((a : ℝ) + (b : ℝ) * Real.sqrt 3) ≤ (r3HiZ a b : ℝ) := fun a b ↦ by
    obtain ⟨hlo, hhi⟩ := sqrt3_bounds_mc; unfold r3LoZ r3HiZ
    split_ifs with hb <;> push_cast
    · have hbr : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      exact ⟨by nlinarith, by nlinarith⟩
    · have hbr : (b : ℝ) < 0 := by exact_mod_cast not_le.mp hb
      exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hmul, hnorm, hreim⟩ := chi13_props_mc j
  obtain ⟨hreA0, hreB0, hreB, himA0, himB0, himB, hTsmall, hTbig⟩ :=
    hcert j (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hj)
  have hre_sum : ∀ k, ∑ n ∈ Finset.Icc 1 k, (chi13 j n).re =
      (((∑ n ∈ Finset.Icc 1 k, re13AZ j n : ℤ) : ℝ) +
       ((∑ n ∈ Finset.Icc 1 k, re13BZ j n : ℤ) : ℝ) * Real.sqrt 3) / 2 := fun k ↦ by
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [(hreim n).1]; unfold re13AZ re13BZ; rw [Nat.mod_mod]
  have him_sum : ∀ k, ∑ n ∈ Finset.Icc 1 k, (chi13 j n).im =
      (((∑ n ∈ Finset.Icc 1 k, im13AZ j n : ℤ) : ℝ) +
       ((∑ n ∈ Finset.Icc 1 k, im13BZ j n : ℤ) : ℝ) * Real.sqrt 3) / 2 := fun k ↦ by
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [(hreim n).2]; unfold im13AZ im13BZ; rw [Nat.mod_mod]
  have hT_scale : ∀ M ≤ 13, 2 * 360360 * ∑ m ∈ Finset.Icc 1 M, (chi13 j m).re / (m : ℝ) =
      ((∑ m ∈ Finset.Icc 1 M, re13AZ j m * ((360360 / m : ℕ) : ℤ) : ℤ) : ℝ) +
      ((∑ m ∈ Finset.Icc 1 M, re13BZ j m * ((360360 / m : ℕ) : ℤ) : ℤ) : ℝ) * Real.sqrt 3 :=
    fun M hM ↦ by
      have hs := scale_harmonic_sum_bm (L := 360360) (q := 13) (by decide) hM (fun m ↦ (chi13 j m).re)
      push_cast at hs
      rw [show (2 : ℝ) * 360360 * ∑ m ∈ Finset.Icc 1 M, (chi13 j m).re / (m : ℝ) =
          2 * ((360360 : ℝ) * ∑ m ∈ Finset.Icc 1 M, (chi13 j m).re / (m : ℝ)) by ring,
        hs, Finset.mul_sum, Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by
        have hre_m : (chi13 j m).re = ((re13AZ j m : ℝ) + (re13BZ j m : ℝ) * Real.sqrt 3) / 2 := by
          rw [(hreim m).1]; unfold re13AZ re13BZ; rw [Nat.mod_mod]
        rw [hre_m, Int.cast_mul, Int.cast_mul, Int.cast_natCast]; ring
  refine abs_re_M_periodic_le_bm (q := 13) (B_r := 2) (B_i := 3) (c₀ := 1 / 3) (Bout := 110)
    (by decide) hN (by norm_num) (by norm_num) (by norm_num) hmul hnorm
    (fun n ↦ by rw [(hreim _).1, (hreim _).1, Nat.add_mod_right])
    (fun n ↦ by rw [(hreim _).2, (hreim _).2, Nat.add_mod_right])
    (by rw [hre_sum, hreA0, hreB0]; simp only [Int.cast_zero, zero_mul, add_zero, zero_div])
    (by rw [him_sum, himA0, himB0]; simp only [Int.cast_zero, zero_mul, add_zero, zero_div])
    (fun k hk ↦ by
      rw [hre_sum]
      have ⟨h1, h2⟩ := hr3_int (∑ n ∈ Finset.Icc 1 k, re13AZ j n) (∑ n ∈ Finset.Icc 1 k, re13BZ j n)
      have ⟨hc1, hc2⟩ := hreB k (Finset.mem_range.mpr hk)
      have h1' : -(400 : ℝ) ≤ ((r3LoZ (∑ n ∈ Finset.Icc 1 k, re13AZ j n)
          (∑ n ∈ Finset.Icc 1 k, re13BZ j n) : ℤ) : ℝ) := by exact_mod_cast hc1
      have h2' : ((r3HiZ (∑ n ∈ Finset.Icc 1 k, re13AZ j n)
          (∑ n ∈ Finset.Icc 1 k, re13BZ j n) : ℤ) : ℝ) ≤ 400 := by exact_mod_cast hc2
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun k hk ↦ by
      rw [him_sum]
      have ⟨h1, h2⟩ := hr3_int (∑ n ∈ Finset.Icc 1 k, im13AZ j n) (∑ n ∈ Finset.Icc 1 k, im13BZ j n)
      have ⟨hc1, hc2⟩ := himB k (Finset.mem_range.mpr hk)
      have h1' : -(600 : ℝ) ≤ ((r3LoZ (∑ n ∈ Finset.Icc 1 k, im13AZ j n)
          (∑ n ∈ Finset.Icc 1 k, im13BZ j n) : ℤ) : ℝ) := by exact_mod_cast hc1
      have h2' : ((r3HiZ (∑ n ∈ Finset.Icc 1 k, im13AZ j n)
          (∑ n ∈ Finset.Icc 1 k, im13BZ j n) : ℤ) : ℝ) ≤ 600 := by exact_mod_cast hc2
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun M hM ↦ by
      have hsc := hT_scale M (Finset.mem_Icc.mp hM).2
      have hlo : (24024000 : ℝ) ≤ ((r3LoZ
          (∑ m ∈ Finset.Icc 1 M, re13AZ j m * ((360360 / m : ℕ) : ℤ))
          (∑ m ∈ Finset.Icc 1 M, re13BZ j m * ((360360 / m : ℕ) : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast hTsmall M hM
      have hint := (hr3_int (∑ m ∈ Finset.Icc 1 M, re13AZ j m * ((360360 / m : ℕ) : ℤ))
        (∑ m ∈ Finset.Icc 1 M, re13BZ j m * ((360360 / m : ℕ) : ℤ))).1
      linarith)
    (by
      have hsc := hT_scale 13 le_rfl
      have hlo : (34320000 : ℝ) ≤ ((r3LoZ
          (∑ m ∈ Finset.Icc 1 13, re13AZ j m * ((360360 / m : ℕ) : ℤ))
          (∑ m ∈ Finset.Icc 1 13, re13BZ j m * ((360360 / m : ℕ) : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast hTbig
      have hint := (hr3_int (∑ m ∈ Finset.Icc 1 13, re13AZ j m * ((360360 / m : ℕ) : ℤ))
        (∑ m ∈ Finset.Icc 1 13, re13BZ j m * ((360360 / m : ℕ) : ℤ))).1
      push_cast; linarith)
    (by norm_num)

/-- Explicit integral-free Mertens' second theorem for `p ≡ 1 (mod 13)` (`14 ≤ a ≤ N`, coeff `1/12`). -/
theorem mertens_mod13_one_upper {a N : ℕ} (ha : 14 ≤ a) (haN : a ≤ N) :
    ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 13 = 1), (1 : ℝ) / (p : ℝ) ≤
      (1 / 12 : ℝ) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + (203 : ℝ) / Real.log (a : ℝ) := by
  have horth : ∀ r ∈ Finset.Icc 1 12,
      ((2 : ℤ) + 2 * re13AZ 1 r + 2 * re13AZ 2 r + 2 * re13AZ 3 r + 2 * re13AZ 4 r +
        2 * re13AZ 5 r + re13AZ 6 r = if r = 1 then 24 else 0) ∧
      (2 * re13BZ 1 r + 2 * re13BZ 2 r + 2 * re13BZ 3 r + 2 * re13BZ 4 r +
        2 * re13BZ 5 r + re13BZ 6 r = 0) := by decide
  refine mertens_prog_upper_bm (q₀ := 13)
    (w := fun p ↦ 1 + 2 * (chi13 1 p).re + 2 * (chi13 2 p).re + 2 * (chi13 3 p).re +
      2 * (chi13 4 p).re + 2 * (chi13 5 p).re + (chi13 6 p).re)
    (D := 12) (B := 1210) (C := 203) (by norm_num) ha haN (by norm_num)
    (by simp only [chi13, Nat.mod_self, ↓reduceIte, Complex.zero_re]; norm_num) (by decide)
    (fun p hp hp13 ↦ ?_) (fun k hk ↦ ?_) (by norm_num)
  · have hmod0 : p % 13 ≠ 0 := fun h0 ↦
      hp13 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    obtain ⟨hrA, hrB⟩ := horth (p % 13)
      (Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt p (by decide : 0 < 13); omega⟩)
    rw [((chi13_props_mc 1).2.2 p).1, ((chi13_props_mc 2).2.2 p).1, ((chi13_props_mc 3).2.2 p).1,
      ((chi13_props_mc 4).2.2 p).1, ((chi13_props_mc 5).2.2 p).1, ((chi13_props_mc 6).2.2 p).1]
    have hA := congrArg (fun z : ℤ ↦ (z : ℝ)) hrA
    have hB := congrArg (fun z : ℤ ↦ (z : ℝ)) hrB
    push_cast at hA hB
    split_ifs at hA ⊢ <;> linear_combination (1 / 2 : ℝ) * hA + (Real.sqrt 3 / 2) * hB
  · rw [show ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
        (1 + 2 * (chi13 1 p).re + 2 * (chi13 2 p).re + 2 * (chi13 3 p).re +
          2 * (chi13 4 p).re + 2 * (chi13 5 p).re + (chi13 6 p).re - 1) *
          (Real.log (p : ℝ) / (p : ℝ)) =
        2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi13 1 p).re * (Real.log (p : ℝ) / (p : ℝ))) +
        2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi13 2 p).re * (Real.log (p : ℝ) / (p : ℝ))) +
        2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi13 3 p).re * (Real.log (p : ℝ) / (p : ℝ))) +
        2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi13 4 p).re * (Real.log (p : ℝ) / (p : ℝ))) +
        2 * (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi13 5 p).re * (Real.log (p : ℝ) / (p : ℝ))) +
        (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (chi13 6 p).re * (Real.log (p : ℝ) / (p : ℝ))) by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring]
    have h1 := abs_le.mp (abs_re_M_chi13_le_mc (Or.inl rfl) hk)
    have h2 := abs_le.mp (abs_re_M_chi13_le_mc (Or.inr (Or.inl rfl)) hk)
    have h3 := abs_le.mp (abs_re_M_chi13_le_mc (Or.inr (Or.inr (Or.inl rfl))) hk)
    have h4 := abs_le.mp (abs_re_M_chi13_le_mc (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hk)
    have h5 := abs_le.mp (abs_re_M_chi13_le_mc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hk)
    have h6 := abs_le.mp (abs_re_M_chi13_le_mc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hk)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Part 3 — Direct-Exponent Tripartite `(6, 10, 12)` & 4-Color `(4, 6, 10, 12)` Scale Spread + Anti-Spoof -/

private lemma prod_prime_pow_dvd_of_dvd_mc {S : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hp : ∀ r ∈ S, r.Prime) (hdvd : ∀ r ∈ S, r ^ f r ∣ M) :
    (∏ r ∈ S, r ^ f r) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hp a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) :=
      Nat.Coprime.prod_right fun r hr ↦
        ((Nat.coprime_primes ha_pr (hp r (Finset.mem_insert_of_mem hr))).mpr
          fun heq ↦ ha (heq ▸ hr)).pow (f a) (f r)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun r hr ↦ hp r (Finset.mem_insert_of_mem hr))
        (fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr)))

/-- **Pure-`ℕ` Congruence Outside the Pure-Euler Exceptional Set**:
defining `E_pure := P.m.primeFactors.filter (fun r ↦ ¬ (r ∣ σ 1 (P.m ^ 2)))`,
every `r ∈ E_pure` satisfies `r ^ (2 * e_r) ∣ P.s * P.v ^ 2 < P.p ^ P.α`, giving
`∏ r ∈ E_pure, r ^ (2 * v_r(m)) < P.p ^ P.α` and `p₁ ^ (2 * e_min * |E_pure|) < P₁ ^ P.α`,
while every `r ∈ P.m.primeFactors \ E_pure` with `L_max < r` satisfies `r % L = 1` for some
prime `L = 2 * v_q(m) + 1 ∈ L_set`. -/
theorem opn_bounded_exp_congruence_outside_euler_pure_nat {n e_min L_max : ℕ}
    (P : OddPerfectParams n) {L_set : Finset ℕ}
    (hL_pr : ∀ L ∈ L_set, L.Prime ∧ L ≤ L_max)
    (he_min : ∀ q ∈ P.m.primeFactors, e_min ≤ P.m.factorization q)
    (hexp : ∀ q ∈ P.m.primeFactors, 2 * P.m.factorization q + 1 ∈ L_set) :
    let E_pure := P.m.primeFactors.filter (fun r ↦ ¬ (r ∣ σ 1 (P.m ^ 2)))
    (∏ r ∈ E_pure, r ^ (2 * P.m.factorization r) < P.p ^ P.α) ∧
    (n.minFac ^ (2 * e_min * E_pure.card) < (nthLargestPrimeFactor n 1) ^ P.α) ∧
    (∀ r ∈ P.m.primeFactors \ E_pure, L_max < r → ∃ L ∈ L_set, r % L = 1) := by
  dsimp only
  set E_pure := P.m.primeFactors.filter (fun r ↦ ¬ (r ∣ σ 1 (P.m ^ 2)))
  obtain ⟨hpf_eq, _, _, _⟩ := omega_and_radical_eq_of_params n P
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hsv_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hE_dvd : (∏ r ∈ E_pure, r ^ (2 * P.m.factorization r)) ∣ P.s * P.v ^ 2 := by
    refine prod_prime_pow_dvd_of_dvd_mc
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) fun r hr ↦ ?_
    obtain ⟨hrm, hr_ndvd⟩ := Finset.mem_filter.mp hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hr_ndvd_su2 : ¬ (r ∣ P.s * P.u ^ 2) := fun hd ↦
      hr_ndvd (by rw [P.hsigma_m, mul_assoc]; exact dvd_mul_of_dvd_right hd _)
    have hcop : Nat.Coprime (r ^ (2 * P.m.factorization r)) (P.s * P.u ^ 2) :=
      (hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_su2).pow_left _
    have hr_dvd_m2 : r ^ (2 * P.m.factorization r) ∣ (P.s * P.u ^ 2) * (P.s * P.v ^ 2) := by
      rw [show (P.s * P.u ^ 2) * (P.s * P.v ^ 2) = P.m ^ 2 by dsimp only [OddPerfectParams.m]; ring,
        mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m r) 2
    exact hcop.dvd_of_dvd_mul_left hr_dvd_m2
  have hsv_lt_pα : P.s * P.v ^ 2 < P.p ^ P.α := by
    have hab := (odd_perfect_abundancy_bounds P).1
    rw [P.hsigma_p, show 4 * (2 * P.s * P.v ^ 2) = 8 * (P.s * P.v ^ 2) by ring] at hab; omega
  have hprod_lt : ∏ r ∈ E_pure, r ^ (2 * P.m.factorization r) < P.p ^ P.α :=
    lt_of_le_of_lt (Nat.le_of_dvd hsv_pos hE_dvd) hsv_lt_pα
  have hmf_pr : n.minFac.Prime :=
    Nat.prime_of_mem_primeFactors (minFac_omega_sigma_lt_two_mul_e P).1
  have hp_le_P₁ : P.p ≤ nthLargestPrimeFactor n 1 :=
    le_nthLargestPrimeFactor_one_of_mem_mc (hpf_eq ▸ Finset.mem_insert_self _ _)
  have hcard_lt : n.minFac ^ (2 * e_min * E_pure.card) < (nthLargestPrimeFactor n 1) ^ P.α := by
    have hle_prod : n.minFac ^ (2 * e_min * E_pure.card) ≤
        ∏ r ∈ E_pure, r ^ (2 * P.m.factorization r) := by
      rw [pow_mul, ← Finset.prod_const]
      refine Finset.prod_le_prod fun r hr ↦ ?_
      have hrm : r ∈ P.m.primeFactors := (Finset.mem_filter.mp hr).1
      have hrn : r ∈ n.primeFactors := hpf_eq ▸ Finset.mem_insert_of_mem hrm
      have hmf_le_r : n.minFac ≤ r :=
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hrn).two_le
          (Nat.dvd_of_mem_primeFactors hrn)
      exact (Nat.pow_le_pow_right hmf_pr.pos (Nat.mul_le_mul_left 2 (he_min r hrm))).trans
        (Nat.pow_le_pow_left hmf_le_r _)
    exact lt_of_le_of_lt hle_prod (lt_of_lt_of_le hprod_lt (Nat.pow_le_pow_left hp_le_P₁ P.α))
  refine ⟨hprod_lt, hcard_lt, fun r hr hr_gt ↦ ?_⟩
  obtain ⟨hrm, hr_notE⟩ := Finset.mem_sdiff.mp hr
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hrm
  have hr_dvd_σm2 : r ∣ σ 1 (P.m ^ 2) := by
    by_contra hndvd; exact hr_notE (Finset.mem_filter.mpr ⟨hrm, hndvd⟩)
  have hσm2_eq : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
      Nat.primeFactors_pow P.m (by decide)]
    exact Finset.prod_congr rfl fun q _ ↦ by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  rw [hσm2_eq] at hr_dvd_σm2
  obtain ⟨q, hqm, hr_dvd_σq⟩ := prime_dvd_finset_prod_mc P.m.primeFactors
    (fun q ↦ σ 1 (q ^ (2 * P.m.factorization q))) hr_pr hr_dvd_σm2
  set L := 2 * P.m.factorization q + 1
  have hL_mem : L ∈ L_set := hexp q hqm
  obtain ⟨hL_prime, hL_le⟩ := hL_pr L hL_mem
  have hr_ndvd_L : ¬ r ∣ L := fun hd ↦ by
    have := Nat.le_of_dvd hL_prime.pos hd; omega
  have hgcd_ne1 : Nat.gcd (r - 1) L ≠ 1 := fun hgcd ↦
    (Finset.singleton_nonempty q).ne_empty
      ((cyclotomic_in_degree_max_lower_bound hr_pr hL_prime.one_le hr_ndvd_L (S := {q})
        (fun x hx ↦ by
          rw [Finset.mem_singleton.mp hx]
          exact ⟨Nat.prime_of_mem_primeFactors hqm,
            by simpa only [L, Nat.add_sub_cancel] using hr_dvd_σq⟩)).1 hgcd)
  have hgcd_eq_L : Nat.gcd (r - 1) L = L :=
    (hL_prime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (r - 1) L)).resolve_left hgcd_ne1
  have hL_dvd : L ∣ r - 1 := hgcd_eq_L ▸ Nat.gcd_dvd_left (r - 1) L
  obtain ⟨k, hk⟩ := hL_dvd
  have hr_eq : r = L * k + 1 := by have := hr_pr.one_le; omega
  have hr_mod : r % L = 1 := by
    rw [hr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hL_prime.one_lt]
  exact ⟨L, hL_mem, hr_mod⟩

private lemma sum_union_le_of_nonneg_mc {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have hu := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg hf
  linarith

private lemma mertens_family_cong_scale_spread_mc {L_set : Finset ℕ} {c a₀ : ℕ} {α C_m : ℝ}
    (hα : 0 < α) (hgap : α * Real.log (c : ℝ) < Real.log 2)
    (hmert : ∀ a N, a₀ ≤ a → a ≤ N →
      ∑ q ∈ (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L_set, q % L = 1), (1 : ℝ) / (q : ℝ) ≤
        α * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ)) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (∀ q ∈ n.primeFactors, ∃ L ∈ L_set, q % L = 1) →
      (n.minFac : ℝ) ^ c < (nthLargestPrimeFactor n 1 : ℝ) := by
  obtain ⟨P₀', hP₀'⟩ := exists_nat_gt (Real.exp ((C_m + 2) / (Real.log 2 - α * Real.log (c : ℝ))))
  refine ⟨max a₀ P₀', fun n hodd hperf hge hmod ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  set p₁ := n.minFac; set P₁ := nthLargestPrimeFactor n 1
  set S := (Finset.Icc p₁ P₁).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L_set, q % L = 1)
  have hpf := (omega_and_radical_eq_of_params n P).1
  have hsub : P.m.primeFactors ⊆ S := fun q hq ↦ by
    have hqn : q ∈ n.primeFactors := hpf ▸ Finset.mem_insert_of_mem hq
    have hq_pr := Nat.prime_of_mem_primeFactors hqn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.minFac_le_of_dvd hq_pr.two_le (Nat.dvd_of_mem_primeFactors hqn),
        le_nthLargestPrimeFactor_one_of_mem_mc hqn⟩, hq_pr, hmod q hqn⟩
  obtain ⟨hmf3, hmf_lt_P1, hab⟩ := opn_abundancy_sub_bm P S hsub
  have hm := hmert p₁ P₁ (le_trans (le_max_left _ _) hge) (le_of_lt hmf_lt_P1)
  have hspread : Real.log 2 <
      α * Real.log (Real.log (P₁ : ℝ) / Real.log (p₁ : ℝ)) + (C_m + 2) / Real.log (p₁ : ℝ) := by
    have hadd : C_m / Real.log (p₁ : ℝ) + 2 / Real.log (p₁ : ℝ) = (C_m + 2) / Real.log (p₁ : ℝ) := by
      ring
    linarith
  exact scale_spread_contradiction_bm hmf3 (le_of_lt hmf_lt_P1) hα hspread hgap
    (lt_of_lt_of_le hP₀' (by exact_mod_cast le_trans (le_max_right _ _) hge))

private lemma mertens_family_direct_exp_scale_spread_mc {L_set : Finset ℕ}
    {c a₀ e_min L_max : ℕ} {α C_m : ℝ}
    (he_min : 1 ≤ e_min) (hL : ∀ L ∈ L_set, L.Prime ∧ L ≤ L_max)
    (hα : 0 < α) (hgap : α * Real.log (c : ℝ) < Real.log 2)
    (hmert : ∀ a N, a₀ ≤ a → a ≤ N →
      ∑ q ∈ (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L_set, q % L = 1), (1 : ℝ) / (q : ℝ) ≤
        α * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ)) :
    ∀ A : ℕ, 1 ≤ A → ∃ P₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), P₀ ≤ n.minFac → P.α ≤ A →
      (∀ q ∈ P.m.primeFactors, e_min ≤ P.m.factorization q ∧ 2 * P.m.factorization q + 1 ∈ L_set) →
      (n.minFac : ℝ) ^ c < (nthLargestPrimeFactor n 1 : ℝ) := by
  intro A _hA
  set C : ℝ := C_m + 2 + ((c * A : ℕ) : ℝ)
  obtain ⟨P₀', hP₀'⟩ := exists_nat_gt (Real.exp (C / (Real.log 2 - α * Real.log (c : ℝ))))
  refine ⟨max (max a₀ (L_max + 1)) P₀', fun n P hge hαA hexp ↦ ?_⟩
  set p₁ := n.minFac; set P₁ := nthLargestPrimeFactor n 1
  set E_pure := P.m.primeFactors.filter (fun r ↦ ¬ (r ∣ σ 1 (P.m ^ 2)))
  set S := (Finset.Icc p₁ P₁).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L_set, q % L = 1)
  have hpf := (omega_and_radical_eq_of_params n P).1
  obtain ⟨_, hE_pow, hcong⟩ := opn_bounded_exp_congruence_outside_euler_pure_nat P hL
    (fun q hq ↦ (hexp q hq).1) (fun q hq ↦ (hexp q hq).2)
  have hsub : P.m.primeFactors ⊆ E_pure ∪ S := fun r hrm ↦ by
    by_cases hrE : r ∈ E_pure
    · exact Finset.mem_union_left _ hrE
    · have hrn : r ∈ n.primeFactors := hpf ▸ Finset.mem_insert_of_mem hrm
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hrn
      have hp₁_le_r : p₁ ≤ r := Nat.minFac_le_of_dvd hr_pr.two_le (Nat.dvd_of_mem_primeFactors hrn)
      have hr_gt : L_max < r := by
        have h1 : L_max + 1 ≤ p₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge
        omega
      obtain ⟨L, hLm, hrL⟩ := hcong r (Finset.mem_sdiff.mpr ⟨hrm, hrE⟩) hr_gt
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp₁_le_r, le_nthLargestPrimeFactor_one_of_mem_mc hrn⟩,
          hr_pr, ⟨L, hLm, hrL⟩⟩)
  obtain ⟨hmf3, hmf_lt_P1, hab⟩ := opn_abundancy_sub_bm P (E_pure ∪ S) hsub
  by_contra hle
  have hP₁_le : (P₁ : ℝ) ≤ (p₁ : ℝ) ^ c := not_lt.mp hle
  have hP₁_le_nat : P₁ ≤ p₁ ^ c := by
    rw [← Nat.cast_pow] at hP₁_le
    exact Nat.cast_le.mp hP₁_le
  have hE_pow_lt : p₁ ^ (2 * e_min * E_pure.card) < p₁ ^ (c * A) :=
    calc p₁ ^ (2 * e_min * E_pure.card)
        < P₁ ^ P.α := hE_pow
      _ ≤ (p₁ ^ c) ^ P.α := Nat.pow_le_pow_left hP₁_le_nat P.α
      _ = p₁ ^ (c * P.α) := (pow_mul _ _ _).symm
      _ ≤ p₁ ^ (c * A) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c hαA)
  have hE_mul_lt : 2 * e_min * E_pure.card < c * A :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < p₁)).mp hE_pow_lt
  have hE_card_le : E_pure.card ≤ c * A := by nlinarith
  have hlogp_pos : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p₁ by omega))
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (show 0 < p₁ by omega)
  have hE_sum : ∑ q ∈ E_pure, (1 : ℝ) / (q : ℝ) ≤ ((c * A : ℕ) : ℝ) / Real.log (p₁ : ℝ) := by
    have h1 : ∑ q ∈ E_pure, (1 : ℝ) / (q : ℝ) ≤ (E_pure.card : ℝ) / (p₁ : ℝ) := by
      calc ∑ q ∈ E_pure, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ E_pure, (1 : ℝ) / (p₁ : ℝ) := Finset.sum_le_sum fun q hq ↦ by
            have hqn : q ∈ n.primeFactors := hpf ▸ Finset.mem_insert_of_mem (Finset.mem_filter.mp hq).1
            exact one_div_le_one_div_of_le hp₁_pos (by
              exact_mod_cast Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hqn).two_le
                (Nat.dvd_of_mem_primeFactors hqn))
        _ = (E_pure.card : ℝ) / (p₁ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have h2 : (E_pure.card : ℝ) / (p₁ : ℝ) ≤ ((c * A : ℕ) : ℝ) / (p₁ : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hE_card_le) hp₁_pos.le
    have hlog_le : Real.log (p₁ : ℝ) ≤ (p₁ : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hp₁_pos]
    have h3 : ((c * A : ℕ) : ℝ) / (p₁ : ℝ) ≤ ((c * A : ℕ) : ℝ) / Real.log (p₁ : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlogp_pos hlog_le
    exact h1.trans (h2.trans h3)
  have hu := sum_union_le_of_nonneg_mc E_pure S (fun q ↦ (1 : ℝ) / (q : ℝ)) (fun _ _ ↦ by positivity)
  have hm := hmert p₁ P₁ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge)
    (le_of_lt hmf_lt_P1)
  have hspread : Real.log 2 <
      α * Real.log (Real.log (P₁ : ℝ) / Real.log (p₁ : ℝ)) + C / Real.log (p₁ : ℝ) := by
    have hCeq : ((c * A : ℕ) : ℝ) / Real.log (p₁ : ℝ) + C_m / Real.log (p₁ : ℝ) +
        2 / Real.log (p₁ : ℝ) = C / Real.log (p₁ : ℝ) := by
      dsimp only [C]; ring
    linarith
  exact hle (scale_spread_contradiction_bm hmf3 (le_of_lt hmf_lt_P1) hα hspread hgap
    (lt_of_lt_of_le hP₀' (by exact_mod_cast le_trans (le_max_right _ _) hge)))

/-- **Tripartite `(6, 10, 12)` Mertens Scale Spread (`P₁ > p₁ ^ 7`)**:
using combined density `1/6 + 1/10 + 1/12 = 7/20` and `7^7 < 2^20`, establishes both:
1. Unbounded-`α` congruence form (`q % 7 = 1 ∨ q % 11 = 1 ∨ q % 13 = 1`),
2. Bounded-`α` direct-exponent form (`v_q(m) ∈ {3, 5, 6}`). -/
theorem tripartite_6_10_12_mertens_scale_spread :
    (∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (∀ q ∈ n.primeFactors, q % 7 = 1 ∨ q % 11 = 1 ∨ q % 13 = 1) →
      (n.minFac : ℝ) ^ (7 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ)) ∧
    (∀ A : ℕ, 1 ≤ A → ∃ P₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), P₀ ≤ n.minFac → P.α ≤ A →
      (∀ q ∈ P.m.primeFactors,
        P.m.factorization q = 3 ∨ P.m.factorization q = 5 ∨ P.m.factorization q = 6) →
      (n.minFac : ℝ) ^ (7 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ)) := by
  set L_set : Finset ℕ := {7, 11, 13}
  have hgap : (7 / 20 : ℝ) * Real.log ((7 : ℕ) : ℝ) < Real.log 2 := by
    have hpow : Real.log ((7 : ℝ) ^ (7 : ℕ)) < Real.log ((2 : ℝ) ^ (20 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow; push_cast at hpow ⊢; linarith
  have hmert : ∀ a N, 14 ≤ a → a ≤ N →
      ∑ q ∈ (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L_set, q % L = 1), (1 : ℝ) / (q : ℝ) ≤
        (7 / 20 : ℝ) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + (783 : ℝ) / Real.log (a : ℝ) := by
    intro a N ha haN
    set S₇ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 7 = 1)
    set S₁₁ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 11 = 1)
    set S₁₃ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 13 = 1)
    have hsub : (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L_set, q % L = 1) ⊆
        (S₇ ∪ S₁₁) ∪ S₁₃ := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hI, hpr, L, hLm, hqL⟩
      simp only [L_set, Finset.mem_insert, Finset.mem_singleton] at hLm
      simp only [Finset.mem_union, S₇, S₁₁, S₁₃, Finset.mem_filter]
      rcases hLm with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨hI, hpr, hqL⟩)
      · exact Or.inl (Or.inr ⟨hI, hpr, hqL⟩)
      · exact Or.inr ⟨hI, hpr, hqL⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
      hsub (fun _ _ _ ↦ by positivity)
    have hu1 := sum_union_le_of_nonneg_mc (S₇ ∪ S₁₁) S₁₃ (fun q ↦ (1 : ℝ) / (q : ℝ)) (fun _ _ ↦ by positivity)
    have hu2 := sum_union_le_of_nonneg_mc S₇ S₁₁ (fun q ↦ (1 : ℝ) / (q : ℝ)) (fun _ _ ↦ by positivity)
    have hm7 := mertens_mod7_one_upper (a := a) (N := N) (by omega) haN
    have hm11 := mertens_mod11_one_upper (a := a) (N := N) (by omega) haN
    have hm13 := mertens_mod13_one_upper (a := a) (N := N) ha haN
    linarith [show (250 : ℝ) / Real.log (a : ℝ) + 330 / Real.log (a : ℝ) + 203 / Real.log (a : ℝ) =
      783 / Real.log (a : ℝ) by ring]
  have hcong := mertens_family_cong_scale_spread_mc (L_set := L_set) (c := 7) (a₀ := 14)
    (α := 7 / 20) (C_m := 783) (by norm_num) hgap hmert
  have hL : ∀ L ∈ L_set, L.Prime ∧ L ≤ 13 := fun L hL ↦ by
    simp only [L_set, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl <;> exact ⟨by norm_num, by decide⟩
  have hdir := mertens_family_direct_exp_scale_spread_mc (L_set := L_set) (c := 7) (a₀ := 14)
    (e_min := 3) (L_max := 13) (α := 7 / 20) (C_m := 783) (by decide) hL (by norm_num) hgap hmert
  refine ⟨?_, ?_⟩
  · obtain ⟨P₀, hP₀⟩ := hcong
    refine ⟨P₀, fun n hodd hperf hge hmod ↦ hP₀ n hodd hperf hge fun q hq ↦ ?_⟩
    rcases hmod q hq with h7 | h11 | h13
    · exact ⟨7, by simp only [L_set, Finset.mem_insert, Finset.mem_singleton, true_or], h7⟩
    · exact ⟨11, by simp only [L_set, Finset.mem_insert, Finset.mem_singleton, true_or, or_true], h11⟩
    · exact ⟨13, by simp only [L_set, Finset.mem_insert, Finset.mem_singleton, or_true], h13⟩
  · intro A hA
    obtain ⟨P₀, hP₀⟩ := hdir A hA
    refine ⟨P₀, fun n P hge hαA hexp ↦ hP₀ n P hge hαA fun q hq ↦ ?_⟩
    rcases hexp q hq with h3 | h5 | h6
    · rw [h3]; exact ⟨le_rfl, by dsimp only [L_set]; decide⟩
    · rw [h5]; exact ⟨by decide, by dsimp only [L_set]; decide⟩
    · rw [h6]; exact ⟨by decide, by dsimp only [L_set]; decide⟩

/-- **4-Color `(4, 6, 10, 12)` (`P₁ > p₁ ^ 3`) & Tripartite `(4, 10, 12)` (`P₁ > p₁ ^ 4`) Mertens Scale Spread**:
using `1/4 + 1/6 + 1/10 + 1/12 = 3/5` (`3^3 < 2^5`) and `1/4 + 1/10 + 1/12 = 13/30` (`4^13 < 2^30`),
establishes both unbounded-`α` congruence forms and bounded-`α` direct-exponent forms. -/
theorem fourcolor_4_6_10_12_mertens_scale_spread :
    (∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (∀ q ∈ n.primeFactors, q % 5 = 1 ∨ q % 7 = 1 ∨ q % 11 = 1 ∨ q % 13 = 1) →
      (n.minFac : ℝ) ^ (3 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ)) ∧
    (∀ A : ℕ, 1 ≤ A → ∃ P₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), P₀ ≤ n.minFac → P.α ≤ A →
      (∀ q ∈ P.m.primeFactors,
        P.m.factorization q = 2 ∨ P.m.factorization q = 3 ∨
        P.m.factorization q = 5 ∨ P.m.factorization q = 6) →
      (n.minFac : ℝ) ^ (3 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ)) ∧
    (∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (∀ q ∈ n.primeFactors, q % 5 = 1 ∨ q % 11 = 1 ∨ q % 13 = 1) →
      (n.minFac : ℝ) ^ (4 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ)) ∧
    (∀ A : ℕ, 1 ≤ A → ∃ P₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), P₀ ≤ n.minFac → P.α ≤ A →
      (∀ q ∈ P.m.primeFactors,
        P.m.factorization q = 2 ∨ P.m.factorization q = 5 ∨ P.m.factorization q = 6) →
      (n.minFac : ℝ) ^ (4 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ)) := by
  set L4 : Finset ℕ := {5, 7, 11, 13}
  have hgap4 : (3 / 5 : ℝ) * Real.log ((3 : ℕ) : ℝ) < Real.log 2 := by
    have hpow : Real.log ((3 : ℝ) ^ (3 : ℕ)) < Real.log ((2 : ℝ) ^ (5 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow; push_cast at hpow ⊢; linarith
  have hmert4 : ∀ a N, 14 ≤ a → a ≤ N →
      ∑ q ∈ (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L4, q % L = 1), (1 : ℝ) / (q : ℝ) ≤
        (3 / 5 : ℝ) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + (929 : ℝ) / Real.log (a : ℝ) := by
    intro a N ha haN
    set S₅ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 5 = 1)
    set S₇ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 7 = 1)
    set S₁₁ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 11 = 1)
    set S₁₃ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 13 = 1)
    have hsub : (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L4, q % L = 1) ⊆
        ((S₅ ∪ S₇) ∪ S₁₁) ∪ S₁₃ := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hI, hpr, L, hLm, hqL⟩
      simp only [L4, Finset.mem_insert, Finset.mem_singleton] at hLm
      simp only [Finset.mem_union, S₅, S₇, S₁₁, S₁₃, Finset.mem_filter]
      rcases hLm with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl ⟨hI, hpr, hqL⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hI, hpr, hqL⟩))
      · exact Or.inl (Or.inr ⟨hI, hpr, hqL⟩)
      · exact Or.inr ⟨hI, hpr, hqL⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
      hsub (fun _ _ _ ↦ by positivity)
    have hu1 := sum_union_le_of_nonneg_mc ((S₅ ∪ S₇) ∪ S₁₁) S₁₃ (fun q ↦ (1 : ℝ) / (q : ℝ)) (fun _ _ ↦ by positivity)
    have hu2 := sum_union_le_of_nonneg_mc (S₅ ∪ S₇) S₁₁ (fun q ↦ (1 : ℝ) / (q : ℝ)) (fun _ _ ↦ by positivity)
    have hu3 := sum_union_le_of_nonneg_mc S₅ S₇ (fun q ↦ (1 : ℝ) / (q : ℝ)) (fun _ _ ↦ by positivity)
    have hm5 := mertens_mod5_one_upper (a := a) (N := N) (by omega) haN
    have hm7 := mertens_mod7_one_upper (a := a) (N := N) (by omega) haN
    have hm11 := mertens_mod11_one_upper (a := a) (N := N) (by omega) haN
    have hm13 := mertens_mod13_one_upper (a := a) (N := N) ha haN
    linarith [show (146 : ℝ) / Real.log (a : ℝ) + 250 / Real.log (a : ℝ) + 330 / Real.log (a : ℝ) +
      203 / Real.log (a : ℝ) = 929 / Real.log (a : ℝ) by ring]
  have hL4 : ∀ L ∈ L4, L.Prime ∧ L ≤ 13 := fun L hL ↦ by
    simp only [L4, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by decide⟩
  set L3 : Finset ℕ := {5, 11, 13}
  have hgap3 : (13 / 30 : ℝ) * Real.log ((4 : ℕ) : ℝ) < Real.log 2 := by
    have hpow : Real.log ((4 : ℝ) ^ (13 : ℕ)) < Real.log ((2 : ℝ) ^ (30 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow; push_cast at hpow ⊢; linarith
  have hmert3 : ∀ a N, 14 ≤ a → a ≤ N →
      ∑ q ∈ (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L3, q % L = 1), (1 : ℝ) / (q : ℝ) ≤
        (13 / 30 : ℝ) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + (679 : ℝ) / Real.log (a : ℝ) := by
    intro a N ha haN
    set S₅ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 5 = 1)
    set S₁₁ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 11 = 1)
    set S₁₃ := (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ q % 13 = 1)
    have hsub : (Finset.Icc a N).filter (fun q ↦ q.Prime ∧ ∃ L ∈ L3, q % L = 1) ⊆
        (S₅ ∪ S₁₁) ∪ S₁₃ := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hI, hpr, L, hLm, hqL⟩
      simp only [L3, Finset.mem_insert, Finset.mem_singleton] at hLm
      simp only [Finset.mem_union, S₅, S₁₁, S₁₃, Finset.mem_filter]
      rcases hLm with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨hI, hpr, hqL⟩)
      · exact Or.inl (Or.inr ⟨hI, hpr, hqL⟩)
      · exact Or.inr ⟨hI, hpr, hqL⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
      hsub (fun _ _ _ ↦ by positivity)
    have hu1 := sum_union_le_of_nonneg_mc (S₅ ∪ S₁₁) S₁₃ (fun q ↦ (1 : ℝ) / (q : ℝ)) (fun _ _ ↦ by positivity)
    have hu2 := sum_union_le_of_nonneg_mc S₅ S₁₁ (fun q ↦ (1 : ℝ) / (q : ℝ)) (fun _ _ ↦ by positivity)
    have hm5 := mertens_mod5_one_upper (a := a) (N := N) (by omega) haN
    have hm11 := mertens_mod11_one_upper (a := a) (N := N) (by omega) haN
    have hm13 := mertens_mod13_one_upper (a := a) (N := N) ha haN
    linarith [show (146 : ℝ) / Real.log (a : ℝ) + 330 / Real.log (a : ℝ) + 203 / Real.log (a : ℝ) =
      679 / Real.log (a : ℝ) by ring]
  have hL3 : ∀ L ∈ L3, L.Prime ∧ L ≤ 13 := fun L hL ↦ by
    simp only [L3, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl <;> exact ⟨by norm_num, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨P₀, hP₀⟩ := mertens_family_cong_scale_spread_mc (L_set := L4) (c := 3) (a₀ := 14)
      (α := 3 / 5) (C_m := 929) (by norm_num) hgap4 hmert4
    refine ⟨P₀, fun n hodd hperf hge hmod ↦ hP₀ n hodd hperf hge fun q hq ↦ ?_⟩
    rcases hmod q hq with h5 | h7 | h11 | h13
    · exact ⟨5, by simp only [L4, Finset.mem_insert, Finset.mem_singleton, true_or], h5⟩
    · exact ⟨7, by simp only [L4, Finset.mem_insert, Finset.mem_singleton, true_or, or_true], h7⟩
    · exact ⟨11, by simp only [L4, Finset.mem_insert, Finset.mem_singleton, true_or, or_true], h11⟩
    · exact ⟨13, by simp only [L4, Finset.mem_insert, Finset.mem_singleton, or_true], h13⟩
  · intro A hA
    obtain ⟨P₀, hP₀⟩ := mertens_family_direct_exp_scale_spread_mc (L_set := L4) (c := 3) (a₀ := 14)
      (e_min := 2) (L_max := 13) (α := 3 / 5) (C_m := 929) (by decide) hL4 (by norm_num) hgap4 hmert4 A hA
    refine ⟨P₀, fun n P hge hαA hexp ↦ hP₀ n P hge hαA fun q hq ↦ ?_⟩
    rcases hexp q hq with h2 | h3 | h5 | h6
    · rw [h2]; exact ⟨le_rfl, by dsimp only [L4]; decide⟩
    · rw [h3]; exact ⟨by decide, by dsimp only [L4]; decide⟩
    · rw [h5]; exact ⟨by decide, by dsimp only [L4]; decide⟩
    · rw [h6]; exact ⟨by decide, by dsimp only [L4]; decide⟩
  · obtain ⟨P₀, hP₀⟩ := mertens_family_cong_scale_spread_mc (L_set := L3) (c := 4) (a₀ := 14)
      (α := 13 / 30) (C_m := 679) (by norm_num) hgap3 hmert3
    refine ⟨P₀, fun n hodd hperf hge hmod ↦ hP₀ n hodd hperf hge fun q hq ↦ ?_⟩
    rcases hmod q hq with h5 | h11 | h13
    · exact ⟨5, by simp only [L3, Finset.mem_insert, Finset.mem_singleton, true_or], h5⟩
    · exact ⟨11, by simp only [L3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true], h11⟩
    · exact ⟨13, by simp only [L3, Finset.mem_insert, Finset.mem_singleton, or_true], h13⟩
  · intro A hA
    obtain ⟨P₀, hP₀⟩ := mertens_family_direct_exp_scale_spread_mc (L_set := L3) (c := 4) (a₀ := 14)
      (e_min := 2) (L_max := 13) (α := 13 / 30) (C_m := 679) (by decide) hL3 (by norm_num) hgap3 hmert3 A hA
    refine ⟨P₀, fun n P hge hαA hexp ↦ hP₀ n P hge hαA fun q hq ↦ ?_⟩
    rcases hexp q hq with h2 | h5 | h6
    · rw [h2]; exact ⟨le_rfl, by dsimp only [L3]; decide⟩
    · rw [h5]; exact ⟨by decide, by dsimp only [L3]; decide⟩
    · rw [h6]; exact ⟨by decide, by dsimp only [L3]; decide⟩

/-- **Anti-Spoof & Power-Threshold Filter**:
separates Descartes' spoof (`22021 = 19^2 * 61` composite, `¬ Nat.Perfect 198585576189`) and
Voight's negative spoof (`-127 < 0`, `13167 = 3^2 * 7 * 11 * 19`), and certifies the exact
Mertens scale-spread power thresholds `7^7 < 2^20`, `3^3 < 2^5`, `4^13 < 2^30`. -/
theorem multicolor_omega_mertens_antispoof_filter :
    (IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ (22021 : ℕ) = 19 ^ 2 * 61 ∧
      ¬ Nat.Perfect 198585576189) ∧
    ((-127 : ℤ) < 0 ∧ (13167 : ℕ) = 3 ^ 2 * 7 * 11 * 19) ∧
    (7 ^ 7 < 2 ^ 20 ∧ 3 ^ 3 < 2 ^ 5 ∧ 4 ^ 13 < 2 ^ 30) := by
  have hdes_np : ¬ Nat.Perfect 198585576189 := by
    have h := descartesSpoof_true_radical_eq_and_not_perfect.2
    have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := by
      unfold descartesSpoof spoofValue; norm_num
    rwa [hval] at h
  exact ⟨⟨descartesSpoof_isSpoofPerfect, by norm_num, by norm_num, hdes_np⟩,
    ⟨by decide, by norm_num⟩, ⟨by decide, by decide, by decide⟩⟩

end Strategy.Proofs
