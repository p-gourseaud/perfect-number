module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factors
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm
public import Strategy.Proofs.AsymmetricScaleBipartiteJRBKill
public import Strategy.Proofs.IsoScalarCyclotomicPeelingAndAvalanche
public import Strategy.Proofs.IsoScalarDirectedExcessAndJRBKill
public import Strategy.Proofs.MonochromaticCoreABCKill
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CyclotomicInDegreeBarrier
import Strategy.Proofs.SuperNortonPastenCoupling

/-!
# Sharp Leaking Cascade Peeling & Global Top-Shell `K`-Color Rigidity

Formalizes sharp unconditional peeling and conditional `ABCConjectureStmt` + fixed rank-2
`JointRadicalBoundStmt` walls (ZERO `sorry`, ZERO `axiom`, ZERO new global `instance`):

1. **Sharp Unconditional Peeling (`2 * e_A * (2 * e_A - 1)`)**:
   - `iso_scalar_multicolor_dyadic_peeling_sharp`
   - `iso_scalar_dyadic_bandwidth_peeling_sharp`
   - `iso_scalar_peeling_base_lt_pow_two` (`Δ + 2e_A(2e_A - 1) < Δ · 2^{2e_A}` for all `1 ≤ e_A < e_B`)
2. **Mixed-Exponent Rank-2 Shared-Square Kill (`JointRadicalBoundStmt`)**:
   - `iso_scalar_mixed_exp_shared_square_kill_of_jrb_rank2`
3. **Polynomial-Band Leaking Cascade & Abundancy Vanishing (`ABC` + rank-2 `JRB`)**:
   - `opn_polyband_leaking_cascade_kill_of_abc_jrb`
   - `opn_polyband_leaking_cascade_abundancy_vanish`
4. **Global Top-Shell `K`-Color Rigidity (ZERO Scale-Band Hypothesis on `n`!)**:
   - `opn_global_top_shell_kcolor_rigidity_of_abc_jrb`
   - `opn_global_top_shell_superadditive_kill`
   - `opn_global_top_shell_tripartite_6_10_12_rigidity`
5. **Anti-Spoof & Top-Shell Sharpness Filter**:
   - `leaking_cascade_top_shell_antispoof_filter` (Descartes, Voight `-127`, `463`, `53`, and
     `313^2 + 313 + 1 = 3 * 181^2` certifying `v_r = 2` in the top shell).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Sharp Unconditional Multi-Color & Single-Color Dyadic Peeling -/

private theorem prod_primes_dvd_of_dvd_lc {S : Finset ℕ} {M : ℕ}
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

private theorem out_deg_le_two_mul_exp_lc {q e_A : ℕ} {B : Finset ℕ}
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
    _ ≤ σ 1 (q ^ (2 * e_A)) := Nat.le_of_dvd hσ_pos (prod_primes_dvd_of_dvd_lc
        (fun r hr ↦ hBp r (Finset.mem_filter.mp hr).1) (fun r hr ↦ (Finset.mem_filter.mp hr).2))
    _ < 2 * q ^ (2 * e_A) := sigma_prime_pow_lt_two_mul_pow hq
    _ ≤ bMin ^ (2 * e_A + 1) := hscale
  by_contra hgt
  have : bMin ^ (2 * e_A + 1) ≤ bMin ^ S.card := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem small_in_deg_le_two_exp_lc {r e_A : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hr_odd : Odd r) (hndvd : ¬ r ∣ 2 * e_A + 1)
    (hS : ∀ q ∈ S, q.Prime ∧ Odd q ∧ r ∣ σ 1 (q ^ (2 * e_A))) :
    (S.filter fun q ↦ q < 2 * r).card ≤ 2 * e_A := by
  have h1 := cyclotomic_in_degree_small_card_le (S := S) hr hr_odd (by omega : 1 ≤ 2 * e_A + 1)
    hndvd (fun q hq ↦ ⟨(hS q hq).1, (hS q hq).2.1, by simpa only [Nat.add_sub_cancel] using (hS q hq).2.2⟩)
  have h2 := Nat.gcd_le_right (r - 1) (by omega : 0 < 2 * e_A + 1)
  omega

private theorem small_in_deg_multicolor_le_lc {r : ℕ} {S E_A : Finset ℕ} {eA : ℕ → ℕ}
    (hr : r.Prime) (hr_odd : Odd r)
    (hE : ∀ e ∈ E_A, 1 ≤ e ∧ ¬ r ∣ 2 * e + 1)
    (hS : ∀ q ∈ S, q.Prime ∧ Odd q ∧ eA q ∈ E_A ∧ r ∣ σ 1 (q ^ (2 * eA q))) :
    (S.filter fun q ↦ q < 2 * r).card ≤ ∑ e ∈ E_A, 2 * e := by
  set Sf := S.filter fun q ↦ q < 2 * r
  have hsub : Sf ⊆ E_A.biUnion fun e ↦ (S.filter fun q ↦ eA q = e).filter fun q ↦ q < 2 * r := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqS, hqlt⟩
    exact Finset.mem_biUnion.mpr ⟨eA q, (hS q hqS).2.2.1,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqS, rfl⟩, hqlt⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun e he ↦ ?_))
  exact small_in_deg_le_two_exp_lc hr hr_odd (hE e he).2 fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqS, hqe⟩
    exact ⟨(hS q hqS).1, (hS q hqS).2.1, hqe ▸ (hS q hqS).2.2.2⟩

private theorem peeling_telescoping_sharp_nat (c d Δ A_leak : ℕ) (U : ℕ → ℕ)
    (hU0 : U 0 = 0)
    (hstep : ∀ t, Δ * U (t + 1) ≤ (Δ + c * d) * U t + c * A_leak) :
    ∀ t, d * Δ ^ t * U t + Δ ^ t * A_leak ≤ (Δ + c * d) ^ t * A_leak
  | 0 => by simp only [pow_zero, hU0, mul_zero, one_mul, zero_add, le_rfl]
  | t + 1 => by
    have ih := peeling_telescoping_sharp_nat c d Δ A_leak U hU0 hstep t
    calc
      d * Δ ^ (t + 1) * U (t + 1) + Δ ^ (t + 1) * A_leak
          = d * Δ ^ t * (Δ * U (t + 1)) + Δ ^ (t + 1) * A_leak := by ring
      _ ≤ d * Δ ^ t * ((Δ + c * d) * U t + c * A_leak) + Δ ^ (t + 1) * A_leak :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (hstep t)) _
      _ = (Δ + c * d) * (d * Δ ^ t * U t + Δ ^ t * A_leak) := by ring
      _ ≤ (Δ + c * d) * ((Δ + c * d) ^ t * A_leak) := Nat.mul_le_mul_left _ ih
      _ = (Δ + c * d) ^ (t + 1) * A_leak := by ring

private theorem clean_max_factor_lc {q e_A : ℕ} {B : Finset ℕ}
    (hq : q.Prime) (heA : 1 ≤ e_A) (hBne : B.Nonempty) (hBp : ∀ r ∈ B, r.Prime)
    (hscale : 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1))
    (hclean : (σ 1 (q ^ (2 * e_A))).primeFactors ⊆ B) :
    ∃ r_q ∈ B, r_q ∣ σ 1 (q ^ (2 * e_A)) ∧ q < r_q ∧
      ∀ r' ∈ B, r' ∣ σ 1 (q ^ (2 * e_A)) → r' ≤ r_q := by
  have hσ_gt1 : 1 < σ 1 (q ^ (2 * e_A)) := by
    rw [sigma_one_prime_pow hq]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (2 * e_A + 1) := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) hsub
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle
    have := hq.two_le; omega
  have hPq_ne : (σ 1 (q ^ (2 * e_A))).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hσ_gt1
  set Pq := (σ 1 (q ^ (2 * e_A))).primeFactors
  have hsc : 2 * q ^ (2 * e_A) ≤ (Pq.min' hPq_ne) ^ (2 * e_A + 1) :=
    hscale.trans (Nat.pow_le_pow_left (Finset.min'_le B _ (hclean (Finset.min'_mem Pq hPq_ne))) _)
  have hlt := (iso_scalar_omega_le_and_lt_two_max hq heA hPq_ne
    Finset.Subset.rfl (one_mul _) (Nat.one_le_pow _ _ (by decide)) hsc).2.2 rfl
  exact ⟨Pq.max' hPq_ne, hclean (Finset.max'_mem Pq hPq_ne),
    Nat.dvd_of_mem_primeFactors (Finset.max'_mem Pq hPq_ne), hlt, fun r' hr' hdvd ↦
      Finset.le_max' Pq r' (Nat.mem_primeFactors.mpr ⟨hBp r' hr', hdvd, by omega⟩)⟩

/-- **Sharp Multi-Color Dyadic Bandwidth Peeling**:
with `A` carrying exponents `eA q ∈ E_A` (`∀ e ∈ E_A, 1 ≤ e`), `S_E := ∑ e ∈ E_A, 2 * e`,
`e_max := E_A.sup id`, `Δ := K - S_E ≥ 1`, and `B.max' hBne < 2 ^ L * B.min' hBne`:
`(2 * e_max - 1) * Δ ^ L * B.card ≤ ((Δ + S_E * (2 * e_max - 1)) ^ L - Δ ^ L) * A_leak.card`. -/
theorem iso_scalar_multicolor_dyadic_peeling_sharp {A A_leak B E_A : Finset ℕ} {eA : ℕ → ℕ}
    {K L : ℕ}
    (hE : ∀ e ∈ E_A, 1 ≤ e) (hBne : B.Nonempty)
    (hK : (∑ e ∈ E_A, 2 * e) + 1 ≤ K)
    (hA : ∀ q ∈ A, q.Prime ∧ Odd q ∧ eA q ∈ E_A ∧
      2 * q ^ (2 * eA q) ≤ (B.min' hBne) ^ (2 * eA q + 1))
    (hB : ∀ r ∈ B, r.Prime ∧ Odd r ∧ ∀ e ∈ E_A, ¬ r ∣ 2 * e + 1)
    (hdeg : ∀ r ∈ B, K ≤ (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).card)
    (hclean : ∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * eA q))).primeFactors ⊆ B)
    (hband : B.max' hBne < 2 ^ L * B.min' hBne) :
    let S_E := ∑ e ∈ E_A, 2 * e
    let e_max := E_A.sup id
    let Δ := K - S_E
    (2 * e_max - 1) * Δ ^ L * B.card ≤
      ((Δ + S_E * (2 * e_max - 1)) ^ L - Δ ^ L) * A_leak.card := by
  dsimp only
  set S_E := ∑ e ∈ E_A, 2 * e
  set e_max := E_A.sup id
  set Δ := K - S_E
  set M := B.max' hBne
  have hE_ne : E_A.Nonempty := by
    obtain ⟨r, hr⟩ := hBne
    have hpos : 0 < (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).card :=
      lt_of_lt_of_le (by omega) (hdeg r hr)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    exact ⟨eA q, (hA q (Finset.mem_filter.mp hq).1).2.2.1⟩
  obtain ⟨e₀, he₀_mem, he₀_eq⟩ := Finset.exists_mem_eq_sup E_A hE_ne id
  have he_max_ge1 : 1 ≤ e_max := by rw [show e_max = e₀ from he₀_eq]; exact hE e₀ he₀_mem
  have h2emax_le_SE : 2 * e_max ≤ S_E := by
    rw [show e_max = e₀ from he₀_eq]
    exact Finset.single_le_sum (f := fun e ↦ 2 * e) (fun _ _ ↦ Nat.zero_le _) he₀_mem
  let U : ℕ → Finset ℕ := fun t ↦ B.filter fun r ↦ M < 2 ^ t * r
  have hU0 : (U 0).card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun r hr ↦ by simpa only [pow_zero, one_mul, not_lt] using Finset.le_max' B r hr)
  have hUL : U L = B := Finset.filter_true_of_mem fun r hr ↦
    lt_of_lt_of_le hband (Nat.mul_le_mul_left _ (Finset.min'_le B r hr))
  have hstep : ∀ t, Δ * (U (t + 1)).card ≤
      (Δ + S_E * (2 * e_max - 1)) * (U t).card + S_E * A_leak.card := by
    intro t
    set St := U (t + 1) \ U t
    have hUsub : U t ⊆ U (t + 1) := fun r hr ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hr).1, lt_of_lt_of_le (Finset.mem_filter.mp hr).2
        (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))⟩
    set Ahit := (A \ A_leak).filter fun q ↦ ∃ r' ∈ U t, r' ∣ σ 1 (q ^ (2 * eA q))
    set Adirty := (A ∩ A_leak) ∪ Ahit
    have hAhit_card : Ahit.card ≤ S_E * (U t).card := by
      have hsub : Ahit ⊆ (U t).biUnion fun r' ↦
          (A.filter fun q ↦ r' ∣ σ 1 (q ^ (2 * eA q))).filter fun q ↦ q < 2 * r' := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq_cl, r', hr'U, hdvd'⟩
        have hqA := (Finset.mem_sdiff.mp hq_cl).1
        obtain ⟨rq, hrqB, hdvd_q, hq_lt, hmax_q⟩ := clean_max_factor_lc
          (hA q hqA).1 (hE _ (hA q hqA).2.2.1) hBne (fun r hr ↦ (hB r hr).1)
          (hA q hqA).2.2.2 (hclean q hq_cl)
        have hrqU : rq ∈ U t := Finset.mem_filter.mpr ⟨hrqB,
          lt_of_lt_of_le (Finset.mem_filter.mp hr'U).2
            (Nat.mul_le_mul_left _ (hmax_q r' (Finset.mem_filter.mp hr'U).1 hdvd'))⟩
        exact Finset.mem_biUnion.mpr ⟨rq, hrqU, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hqA, hdvd_q⟩, by omega⟩⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      have hsum : (∑ r' ∈ U t, ((A.filter fun q ↦ r' ∣ σ 1 (q ^ (2 * eA q))).filter
          fun q ↦ q < 2 * r').card) ≤ ∑ _r' ∈ U t, S_E := Finset.sum_le_sum fun r' hr' ↦
        small_in_deg_multicolor_le_lc (hB r' (Finset.mem_filter.mp hr').1).1
          (hB r' (Finset.mem_filter.mp hr').1).2.1
          (fun e he ↦ ⟨hE e he, (hB r' (Finset.mem_filter.mp hr').1).2.2 e he⟩)
          fun q hq ↦ ⟨(hA q (Finset.mem_filter.mp hq).1).1, (hA q (Finset.mem_filter.mp hq).1).2.1,
            (hA q (Finset.mem_filter.mp hq).1).2.2.1, (Finset.mem_filter.mp hq).2⟩
      simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
    have hlow : Δ * St.card ≤ ∑ r ∈ St, (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).card := by
      have hrow : ∀ r ∈ St, Δ ≤ (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).card := by
        intro r hr
        have hrU1 := (Finset.mem_sdiff.mp hr).1; have hrB := (Finset.mem_filter.mp hrU1).1
        let Nr := A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))
        have hsub : Nr ⊆ (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))) ∪ (Nr \ Adirty) :=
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
          obtain ⟨rq, hrqB, hdvd_q, hq_lt, _⟩ := clean_max_factor_lc
            (hA q hqA).1 (hE _ (hA q hqA).2.2.1) hBne (fun x hx ↦ (hB x hx).1)
            (hA q hqA).2.2.2 (hclean q hq_cl)
          have hrq_nU : rq ∉ U t := fun hrqU ↦ hqnd (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hq_cl, rq, hrqU, hdvd_q⟩))
          have h2t_rq : 2 ^ t * rq ≤ M := by
            by_contra hlt; exact hrq_nU (Finset.mem_filter.mpr ⟨hrqB, by omega⟩)
          have hM_lt : M < 2 ^ t * (2 * r) := by
            have h := (Finset.mem_filter.mp hrU1).2; rw [pow_succ, mul_assoc] at h; exact h
          exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_left hq_lt (pow_pos (by decide) t)) (h2t_rq.trans_lt hM_lt).le)
        have hclean_deg : (Nr \ Adirty).card ≤ S_E := by
          rw [← hsmall_eq]
          exact small_in_deg_multicolor_le_lc (hB r hrB).1 (hB r hrB).2.1
            (fun e he ↦ ⟨hE e he, (hB r hrB).2.2 e he⟩) fun q hq ↦ by
              have hqF := Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1
              exact ⟨(hA q hqF.1).1, (hA q hqF.1).2.1, (hA q hqF.1).2.2.1, hqF.2⟩
        have hcard : K ≤ (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).card + (Nr \ Adirty).card :=
          (hdeg r hrB).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
        omega
      simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hrow
    have hswap : (∑ r ∈ St, (Adirty.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).card) =
        ∑ q ∈ Adirty, (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hdisj : Disjoint (A ∩ A_leak) Ahit := Finset.disjoint_left.mpr fun q h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).2
    have hup_leak : ∑ q ∈ A ∩ A_leak, (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))).card ≤
        S_E * A_leak.card := by
      have h1 : ∑ q ∈ A ∩ A_leak, (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))).card ≤
          ∑ _q ∈ A ∩ A_leak, S_E := Finset.sum_le_sum fun q hq ↦ by
        have hqA := (Finset.mem_inter.mp hq).1
        have hout := out_deg_le_two_mul_exp_lc (hA q hqA).1 hBne
          (fun r hr ↦ (hB r hr).1) (hA q hqA).2.2.2
        have he_le : eA q ≤ e_max := Finset.le_sup (f := id) (hA q hqA).2.2.1
        have hsub : St.filter (fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))) ⊆
            B.filter (fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))) :=
          Finset.filter_subset_filter _ (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
        exact (Finset.card_le_card hsub).trans (hout.trans (by omega))
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans (Nat.mul_le_mul_left S_E (Finset.card_le_card Finset.inter_subset_right))
    have hup_hit : ∑ q ∈ Ahit, (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))).card ≤
        (2 * e_max - 1) * Ahit.card := by
      have h1 : ∑ q ∈ Ahit, (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))).card ≤
          ∑ _q ∈ Ahit, (2 * e_max - 1) := Finset.sum_le_sum fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hq_cl, r', hr'U, hdvd'⟩
        have hqA := (Finset.mem_sdiff.mp hq_cl).1
        have hout := out_deg_le_two_mul_exp_lc (hA q hqA).1 hBne
          (fun r hr ↦ (hB r hr).1) (hA q hqA).2.2.2
        have he_le : eA q ≤ e_max := Finset.le_sup (f := id) (hA q hqA).2.2.1
        have hr'_not_St : r' ∉ St.filter (fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))) := fun hmem ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 hr'U
        have hins_sub : insert r' (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))) ⊆
            B.filter fun r ↦ r ∣ σ 1 (q ^ (2 * eA q)) := by
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hrSt
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr'U).1, hdvd'⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp
              (Finset.mem_filter.mp hrSt).1).1).1, (Finset.mem_filter.mp hrSt).2⟩
        have hcard_ins := Finset.card_le_card hins_sub
        rw [Finset.card_insert_of_notMem hr'_not_St] at hcard_ins
        omega
      simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using h1
    have hSt_card : (U (t + 1)).card = (U t).card + St.card := by
      have h := Finset.card_sdiff_add_card_eq_card hUsub
      dsimp only [St]; omega
    have hSt_bound : Δ * St.card ≤ S_E * (2 * e_max - 1) * (U t).card + S_E * A_leak.card := calc
      Δ * St.card ≤ (∑ q ∈ A ∩ A_leak, (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))).card) +
          ∑ q ∈ Ahit, (St.filter fun r ↦ r ∣ σ 1 (q ^ (2 * eA q))).card := by
            rw [← Finset.sum_union hdisj, ← hswap]; exact hlow
      _ ≤ S_E * A_leak.card + (2 * e_max - 1) * Ahit.card := Nat.add_le_add hup_leak hup_hit
      _ ≤ S_E * A_leak.card + (2 * e_max - 1) * (S_E * (U t).card) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hAhit_card) _
      _ = S_E * (2 * e_max - 1) * (U t).card + S_E * A_leak.card := by ring
    calc
      Δ * (U (t + 1)).card = Δ * (U t).card + Δ * St.card := by rw [hSt_card, mul_add]
      _ ≤ Δ * (U t).card + (S_E * (2 * e_max - 1) * (U t).card + S_E * A_leak.card) :=
          Nat.add_le_add_left hSt_bound _
      _ = (Δ + S_E * (2 * e_max - 1)) * (U t).card + S_E * A_leak.card := by ring
  have htel := peeling_telescoping_sharp_nat S_E (2 * e_max - 1) Δ A_leak.card
    (fun t ↦ (U t).card) hU0 hstep L
  rw [hUL] at htel
  have hsub := Nat.le_sub_of_add_le htel
  rwa [← Nat.sub_mul] at hsub

/-- **Sharp Single-Color Dyadic Bandwidth Peeling (`4 * e_A ^ 2` sharpened to `2 * e_A * (2 * e_A - 1)`)**:
same hypotheses as `iso_scalar_dyadic_bandwidth_peeling`, yielding
`(2 * e_A - 1) * Δ ^ L * B.card ≤ ((Δ + 2 * e_A * (2 * e_A - 1)) ^ L - Δ ^ L) * A_leak.card`. -/
theorem iso_scalar_dyadic_bandwidth_peeling_sharp {A A_leak B : Finset ℕ} {e_A K L : ℕ}
    (heA : 1 ≤ e_A) (hBne : B.Nonempty) (hK : 2 * e_A + 1 ≤ K)
    (hA : ∀ q ∈ A, q.Prime ∧ Odd q ∧ 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1))
    (hB : ∀ r ∈ B, r.Prime ∧ Odd r ∧ ¬ r ∣ 2 * e_A + 1)
    (hdeg : ∀ r ∈ B, K ≤ (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).card)
    (hclean : ∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * e_A))).primeFactors ⊆ B)
    (hband : B.max' hBne < 2 ^ L * B.min' hBne) :
    let Δ := K - 2 * e_A
    (2 * e_A - 1) * Δ ^ L * B.card ≤
      ((Δ + 2 * e_A * (2 * e_A - 1)) ^ L - Δ ^ L) * A_leak.card := by
  have h := iso_scalar_multicolor_dyadic_peeling_sharp (E_A := {e_A}) (eA := fun _ ↦ e_A)
    (fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact heA) hBne
    (by simpa only [Finset.sum_singleton] using hK)
    (fun q hq ↦ ⟨(hA q hq).1, (hA q hq).2.1, Finset.mem_singleton_self e_A, (hA q hq).2.2⟩)
    (fun r hr ↦ ⟨(hB r hr).1, (hB r hr).2.1, fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact (hB r hr).2.2⟩)
    hdeg hclean hband
  simpa only [Finset.sum_singleton, Finset.sup_singleton, id_eq] using h

private theorem one_add_sharp_lt_pow_two_lc : ∀ n : ℕ, 1 ≤ n → 1 + 2 * n * (2 * n - 1) < 2 ^ (2 * n)
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := one_add_sharp_lt_pow_two_lc (n + 1) (by omega)
    have hpow : 2 ^ (2 * (n + 2)) = 4 * 2 ^ (2 * (n + 1)) := by
      rw [show 2 * (n + 2) = 2 * (n + 1) + 2 by ring, pow_add]; ring
    rw [hpow]
    have h1 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
    have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h1]; rw [h2] at ih
    have hle : 1 + 2 * (n + 2) * (2 * n + 3) < 4 * (2 + 2 * (n + 1) * (2 * n + 1)) := by
      have : 4 * (2 + 2 * (n + 1) * (2 * n + 1)) =
          (1 + 2 * (n + 2) * (2 * n + 3)) + (12 * n ^ 2 + 10 * n + 3) := by ring
      omega
    omega

/-- **Pure-`ℕ` Strict Peeling Base Inequality**: for all `1 ≤ e_A < e_B`, setting
`Δ := 2 * (e_B - e_A) - 1`, we have `Δ + 2 * e_A * (2 * e_A - 1) < Δ * 2 ^ (2 * e_A)`
(equivalently `γ := log (1 + 2 e_A (2 e_A - 1) / Δ) / log 2 < 2 * e_A`). -/
theorem iso_scalar_peeling_base_lt_pow_two {e_A e_B : ℕ} (heA : 1 ≤ e_A) (heAB : e_A < e_B) :
    let Δ := 2 * (e_B - e_A) - 1
    Δ + 2 * e_A * (2 * e_A - 1) < Δ * 2 ^ (2 * e_A) := by
  dsimp only
  set Δ := 2 * (e_B - e_A) - 1
  have hΔ : 1 ≤ Δ := by omega
  have h1 := one_add_sharp_lt_pow_two_lc e_A heA
  have hpow1 : 1 ≤ 2 ^ (2 * e_A) := Nat.one_le_pow _ _ (by decide)
  have hmul : 2 ^ (2 * e_A) - 1 ≤ Δ * (2 ^ (2 * e_A) - 1) := Nat.le_mul_of_pos_left _ hΔ
  have hsub : Δ + Δ * (2 ^ (2 * e_A) - 1) = Δ * 2 ^ (2 * e_A) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have : Δ ≤ Δ * 2 ^ (2 * e_A) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

/-! ### Block 2 — Mixed-Exponent Rank-2 Shared-Square Kill (`JointRadicalBoundStmt`) -/

private theorem nat_prod_dvd_of_coprime_lc {a b M : ℕ} (hcop : Nat.Coprime a b)
    (ha : a ∣ M) (hb : b ∣ M) : a * b ∣ M :=
  hcop.mul_dvd_of_dvd_of_dvd ha hb

private theorem radical_dvd_of_prime_dvd_lc {a M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ a → p ∣ M) : radical a ∣ M := by
  have hself : radical M ∣ M := prod_primes_dvd_of_dvd_lc
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) (fun _ hp ↦ Nat.dvd_of_mem_primeFactors hp)
  exact (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,
      h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hM.ne'⟩).trans hself

private theorem le_pow_two_mul_of_rpow_half_le_lc {x C : ℝ} {Δ m : ℕ}
    (hx1 : 1 ≤ x) (hΔ : 1 ≤ Δ) (hle : x ^ ((Δ : ℝ) / 2) ≤ C ^ m) : x ≤ C ^ (2 * m) := by
  have hx0 : 0 ≤ x := by linarith
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hx0 _) hle 2
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0,
    show ((Δ : ℝ) / 2) * ((2 : ℕ) : ℝ) = (Δ : ℝ) by push_cast; ring,
    Real.rpow_natCast, ← pow_mul, show m * 2 = 2 * m by ring] at hsq
  exact (le_self_pow₀ hx1 (Nat.one_le_iff_ne_zero.mp hΔ)).trans hsq

/-- **Mixed-Exponent Rank-2 Shared-Square Kill (`JointRadicalBoundStmt`)**:
for any exponent cap `E ≥ 1` and `1 ≤ a, b` with `2 * b < 3 * a`, a SINGLE rank-2 polynomial
`P₂ ≠ 0` and constant `C > 0` uniformly control ALL distinct prime pairs `q₁ ≠ q₂` with arbitrary
exponents `1 ≤ e₁, e₂ ≤ E` sharing a squared divisor `r ^ 2 ∣ σ 1 (q_i ^ (2 * e_i))`. -/
theorem iso_scalar_mixed_exp_shared_square_kill_of_jrb_rank2 (hJ : JointRadicalBoundStmt)
    (E a b : ℕ) (_hE : 1 ≤ E) (_ha : 1 ≤ a) (hb : 1 ≤ b) (hba : 2 * b < 3 * a) :
    ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (C : ℝ), P₂ ≠ 0 ∧ 0 < C ∧
      ∀ q₁ q₂ e₁ e₂ r : ℕ, q₁.Prime → q₂.Prime → r.Prime → q₁ ≠ q₂ →
        1 ≤ e₁ → e₁ ≤ E → 1 ≤ e₂ → e₂ ≤ E →
        q₁ ^ a ≤ r ^ b → q₂ ^ a ≤ r ^ b →
        r ^ 2 ∣ σ 1 (q₁ ^ (2 * e₁)) → r ^ 2 ∣ σ 1 (q₂ ^ (2 * e₂)) →
        MvPolynomial.aeval
          (fun i : Fin 2 ↦ (1 : ℚ) /
            (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^ (2 * (if i = 0 then e₁ else e₂) + 1)))
          P₂ = 0 ∨ (r : ℝ) ≤ C ^ (2 * a) := by
  let Δ := 3 * a - 2 * b; have hΔ : 1 ≤ Δ := by omega
  let D := 4 * b * (2 * E + 1); let η : ℝ := (Δ : ℝ) / (D : ℝ)
  have hη_pos : 0 < η := div_pos (Nat.cast_pos.mpr hΔ) (by positivity)
  obtain ⟨P₂, C, hP_ne, hC_pos, hbound⟩ := hJ 2 η hη_pos
  refine ⟨P₂, C, hP_ne, hC_pos,
    fun q₁ q₂ e₁ e₂ r hq₁ hq₂ hr _hqne _he₁ he₁E _he₂ he₂E hsc₁ hsc₂ hd₁ hd₂ ↦ ?_⟩
  let qT : Fin 2 → ℕ := fun i ↦ if i = 0 then q₁ else q₂
  let eT : Fin 2 → ℕ := fun i ↦ if i = 0 then e₁ else e₂
  by_cases hzero : MvPolynomial.aeval
      (fun i : Fin 2 ↦ (1 : ℚ) / ((qT i : ℚ) ^ (2 * eT i + 1))) P₂ = 0
  · exact Or.inl hzero
  · right
    have hqT_p : ∀ i, (qT i).Prime := fun i ↦ by dsimp only [qT]; split_ifs <;> assumption
    let a' : Fin 2 → ℕ := fun _ ↦ 1
    let b' : Fin 2 → ℕ := fun i ↦ (qT i - 1) * σ 1 ((qT i) ^ (2 * eT i))
    let c' : Fin 2 → ℕ := fun i ↦ (qT i) ^ (2 * eT i + 1)
    let Q := q₁ * q₂
    let Cprod := ∏ i : Fin 2, c' i
    have hCprod_eq : Cprod = q₁ ^ (2 * e₁ + 1) * q₂ ^ (2 * e₂ + 1) := by
      simp only [Cprod, Fin.prod_univ_two, c', qT, eT, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
    have hQ_pos : 0 < Q := Nat.mul_pos hq₁.pos hq₂.pos
    have hC_pos_nat : 0 < Cprod :=
      hCprod_eq ▸ Nat.mul_pos (pow_pos hq₁.pos _) (pow_pos hq₂.pos _)
    have hC_rpos : (0 : ℝ) < (Cprod : ℝ) := Nat.cast_pos.mpr hC_pos_nat
    have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
    have hjrb : (Cprod : ℝ) ^ (1 - η) ≤ C * (radical (∏ i : Fin 2, a' i * b' i * c' i) : ℝ) := by
      simpa only [Cprod, Nat.cast_prod] using hbound a' b' c'
        (fun i ↦ (sigma_triple_valid (hqT_p i) (eT i)).1)
        (fun i ↦ (sigma_triple_valid (hqT_p i) (eT i)).2.1)
        (fun i ↦ (sigma_triple_valid (hqT_p i) (eT i)).2.2.1)
        (fun i ↦ (sigma_triple_valid (hqT_p i) (eT i)).2.2.2)
        (by simpa only [a', c', Nat.cast_one, Nat.cast_pow] using hzero)
    have hcomp_nat : radical (∏ i : Fin 2, a' i * b' i * c' i) * r ^ 3 < Q * Cprod := by
      let Bprod := b' 0 * b' 1
      have hB_pos : 0 < Bprod := Nat.mul_pos (sigma_triple_valid hq₁ e₁).2.1
        (sigma_triple_valid hq₂ e₂).2.1
      have hB_lt_C : Bprod < Cprod := by
        have h0 := (sigma_triple_valid hq₁ e₁).2.2.1
        have h1 := (sigma_triple_valid hq₂ e₂).2.2.1
        have hb0_lt : b' 0 < q₁ ^ (2 * e₁ + 1) := by
          change (q₁ - 1) * σ 1 (q₁ ^ (2 * e₁)) < _; omega
        have hb1_lt : b' 1 < q₂ ^ (2 * e₂ + 1) := by
          change (q₂ - 1) * σ 1 (q₂ ^ (2 * e₂)) < _; omega
        rw [hCprod_eq]
        exact Nat.mul_lt_mul_of_lt_of_le hb0_lt hb1_lt.le (pow_pos hq₂.pos _)
      have hr4_dvd : r ^ 4 ∣ Bprod := by
        have h0 : r ^ 2 ∣ b' 0 := dvd_mul_of_dvd_right hd₁ (q₁ - 1)
        have h1 : r ^ 2 ∣ b' 1 := dvd_mul_of_dvd_right hd₂ (q₂ - 1)
        rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]; exact mul_dvd_mul h0 h1
      obtain ⟨T, hT⟩ := hr4_dvd
      have hT_pos : 0 < T := Nat.pos_of_mul_pos_left (hT ▸ hB_pos)
      have hM_pos : 0 < Q * r * T := Nat.mul_pos (Nat.mul_pos hQ_pos hr.pos) hT_pos
      have hrad_dvd : radical (∏ i : Fin 2, a' i * b' i * c' i) ∣ Q * r * T := by
        refine radical_dvd_of_prime_dvd_lc hM_pos fun p hp hpM ↦ ?_
        have hprod_eq : (∏ i : Fin 2, a' i * b' i * c' i) = Bprod * Cprod := by
          simp only [Fin.prod_univ_two, a', one_mul, Bprod, Cprod]; ring
        rw [hprod_eq] at hpM
        rcases hp.dvd_mul.mp hpM with hpB | hpC
        · rw [hT] at hpB
          rcases hp.dvd_mul.mp hpB with hpr4 | hpT
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpr4) Q) T
          · exact dvd_mul_of_dvd_right hpT (Q * r)
        · rw [hCprod_eq] at hpC
          rcases hp.dvd_mul.mp hpC with hp1 | hp2
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hp1) q₂) r) T
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hp2) q₁) r) T
      have hrad_le : radical (∏ i : Fin 2, a' i * b' i * c' i) ≤ Q * r * T :=
        Nat.le_of_dvd hM_pos hrad_dvd
      calc
        radical (∏ i : Fin 2, a' i * b' i * c' i) * r ^ 3
            ≤ (Q * r * T) * r ^ 3 := Nat.mul_le_mul_right _ hrad_le
        _ = Q * (r ^ 4 * T) := by ring
        _ = Q * Bprod := by rw [← hT]
        _ < Q * Cprod := Nat.mul_lt_mul_of_pos_left hB_lt_C hQ_pos
    have hcomp_r : (radical (∏ i : Fin 2, a' i * b' i * c' i) : ℝ) * (r : ℝ) ^ 3 ≤
        (Q : ℝ) * (Cprod : ℝ) := by exact_mod_cast hcomp_nat.le
    have hCprod_le_Q : (Cprod : ℝ) ≤ (Q : ℝ) ^ (2 * E + 1) := by
      exact_mod_cast (show Cprod ≤ Q ^ (2 * E + 1) by
        rw [hCprod_eq, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hq₁.pos (by omega))
          (Nat.pow_le_pow_right hq₂.pos (by omega)))
    have hr3_le : (r : ℝ) ^ 3 ≤ C * (Q : ℝ) * (Q : ℝ) ^ (((2 * E + 1 : ℕ) : ℝ) * η) := by
      have h1 : (r : ℝ) ^ 3 ≤ C * (Q : ℝ) * (Cprod : ℝ) ^ η :=
        le_of_mul_le_mul_left (calc
          (Cprod : ℝ) ^ (1 - η) * (r : ℝ) ^ 3
              ≤ C * ((radical (∏ i : Fin 2, a' i * b' i * c' i) : ℝ) * (r : ℝ) ^ 3) := by
                have := mul_le_mul_of_nonneg_right hjrb (pow_nonneg hr_rpos.le 3); linarith
          _ ≤ C * ((Q : ℝ) * (Cprod : ℝ)) := mul_le_mul_of_nonneg_left hcomp_r hC_pos.le
          _ = (Cprod : ℝ) ^ (1 - η) * (C * (Q : ℝ) * (Cprod : ℝ) ^ η) := by
                conv_lhs => rw [← Real.rpow_one (Cprod : ℝ), ← sub_add_cancel (1 : ℝ) η,
                  Real.rpow_add hC_rpos]
                ring) (Real.rpow_pos_of_pos hC_rpos (1 - η))
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (Nat.cast_nonneg Cprod) hCprod_le_Q hη_pos.le).trans_eq
          (by rw [← Real.rpow_natCast (Q : ℝ), ← Real.rpow_mul (Nat.cast_nonneg Q)]))
        (by positivity))
    have hQa_le : (Q : ℝ) ^ a ≤ (r : ℝ) ^ (2 * b) := by
      exact_mod_cast (show Q ^ a ≤ r ^ (2 * b) by
        rw [mul_pow, show 2 * b = b + b by ring, pow_add]; exact Nat.mul_le_mul hsc₁ hsc₂)
    have hexp_half : (2 * b : ℝ) * (((2 * E + 1 : ℕ) : ℝ) * η) = (Δ : ℝ) / 2 := by
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he0 : ((2 * E + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [η, D]; push_cast; field_simp [hb0, he0]; ring
    have hpow_a : (r : ℝ) ^ (3 * a) ≤ C ^ a * (r : ℝ) ^ (2 * b) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
      have h1 := pow_le_pow_left₀ (pow_nonneg hr_rpos.le 3) hr3_le a
      calc
        (r : ℝ) ^ (3 * a) = ((r : ℝ) ^ 3) ^ a := by rw [← pow_mul]
        _ ≤ C ^ a * (Q : ℝ) ^ a * ((Q : ℝ) ^ (((2 * E + 1 : ℕ) : ℝ) * η)) ^ a := by
              simpa only [mul_pow] using h1
        _ = C ^ a * (Q : ℝ) ^ a * ((Q : ℝ) ^ a) ^ (((2 * E + 1 : ℕ) : ℝ) * η) := by
              congr 1
              rw [← Real.rpow_natCast ((Q : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg Q),
                ← Real.rpow_natCast (Q : ℝ), ← Real.rpow_mul (Nat.cast_nonneg Q), mul_comm]
        _ ≤ C ^ a * (r : ℝ) ^ (2 * b) * ((r : ℝ) ^ (2 * b)) ^ (((2 * E + 1 : ℕ) : ℝ) * η) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hQa_le (pow_nonneg hC_pos.le _))
                (Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg Q) _) hQa_le (by positivity))
                (by positivity) (by positivity)
        _ = C ^ a * (r : ℝ) ^ (2 * b) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
              rw [← Real.rpow_natCast (r : ℝ), ← Real.rpow_mul hr_rpos.le,
                show ((2 * b : ℕ) : ℝ) = (2 * b : ℝ) by push_cast; ring, hexp_half]
    have hhalf : (r : ℝ) ^ ((Δ : ℝ) / 2) ≤ C ^ a := by
      have hsplit : (r : ℝ) ^ (3 * a) =
          ((r : ℝ) ^ (2 * b) * (r : ℝ) ^ ((Δ : ℝ) / 2)) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
        rw [show 3 * a = 2 * b + Δ by omega, pow_add, mul_assoc,
          ← Real.rpow_add hr_rpos, add_halves, Real.rpow_natCast]
      exact le_of_mul_le_mul_left (by rw [← hsplit]; linarith) (by positivity)
    exact le_pow_two_mul_of_rpow_half_le_lc (by exact_mod_cast hr.one_le) hΔ hhalf

/-! ### Block 3 — Polynomial-Band Leaking Cascade & Abundancy Vanishing (`ABC` + Rank-2 `JRB`) -/

private theorem odd_of_odd_mem_primeFactors_lc {n q : ℕ} (hodd : Odd n)
    (hq : q ∈ n.primeFactors) : Odd q := by
  rcases (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd with rfl | hm
  · exact absurd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
      (Nat.not_even_iff_odd.mpr hodd)
  · exact Nat.odd_iff.mpr hm

private theorem clean_A_card_le_two_exp_mul_B_lc {A A_leak B : Finset ℕ} {e_A : ℕ}
    (heA : 1 ≤ e_A) (hBne : B.Nonempty)
    (hA : ∀ q ∈ A, q.Prime ∧ Odd q ∧ 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1))
    (hB : ∀ r ∈ B, r.Prime ∧ Odd r ∧ ¬ r ∣ 2 * e_A + 1)
    (hclean : ∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * e_A))).primeFactors ⊆ B) :
    A.card ≤ 2 * e_A * B.card + A_leak.card := by
  have hsub : A \ A_leak ⊆ B.biUnion fun r ↦
      (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).filter fun q ↦ q < 2 * r := by
    intro q hq
    have hqA := (Finset.mem_sdiff.mp hq).1
    obtain ⟨rq, hrqB, hdvd_q, hq_lt, _⟩ := clean_max_factor_lc (hA q hqA).1 heA hBne
      (fun r hr ↦ (hB r hr).1) (hA q hqA).2.2 (hclean q hq)
    exact Finset.mem_biUnion.mpr ⟨rq, hrqB, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hqA, hdvd_q⟩, by omega⟩⟩
  have hcl_le : (A \ A_leak).card ≤ 2 * e_A * B.card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have hsum : (∑ r ∈ B, ((A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).filter
        fun q ↦ q < 2 * r).card) ≤ ∑ _r ∈ B, 2 * e_A := Finset.sum_le_sum fun r hr ↦
      small_in_deg_le_two_exp_lc (hB r hr).1 (hB r hr).2.1 (hB r hr).2.2 fun q hq ↦
        ⟨(hA q (Finset.mem_filter.mp hq).1).1, (hA q (Finset.mem_filter.mp hq).1).2.1,
          (Finset.mem_filter.mp hq).2⟩
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
  have hcov : A ⊆ (A \ A_leak) ∪ A_leak := fun q hq ↦ by
    by_cases hl : q ∈ A_leak
    · exact Finset.mem_union_right _ hl
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hl⟩)
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right hcl_le _))

/-- **Polynomial-Band Leaking Cascade Kill under `ABC` + Rank-2 `JRB`**:
for `1 ≤ e_A < e_B`, `Δ := 2 * (e_B - e_A) - 1`, `ρ := 1 + 2 e_A (2 e_A - 1) / Δ`,
`γ := log ρ / log 2 < 2 * e_A`, off the fixed rank-2 hypersurface `P₂ = 0` and above `M`:
`|B| ≤ (ρ / (2 * e_A - 1)) * (B_max / B_min) ^ γ * |A_leak|`. -/
theorem opn_polyband_leaking_cascade_kill_of_abc_jrb
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt)
    (e_A e_B a b : ℕ) (heA : 1 ≤ e_A) (heAB : e_A < e_B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : 2 * b < 3 * a) :
    let Δ := 2 * (e_B - e_A) - 1
    let ρ : ℝ := 1 + ((2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) / (Δ : ℝ)
    let γ : ℝ := Real.log ρ / Real.log 2
    γ < (2 * e_A : ℝ) ∧
    ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (M : ℝ), P₂ ≠ 0 ∧ 0 < M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (A A_leak B : Finset ℕ) (hBne : B.Nonempty),
          A ⊆ n.primeFactors → B ⊆ n.primeFactors →
          M < (B.min' hBne : ℝ) →
          (∀ r ∈ B, ¬ r ∣ 2 * e_A + 1) →
          (∀ q ∈ A, n.factorization q = 2 * e_A ∧
            2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1) ∧
            q ^ a ≤ (B.min' hBne) ^ b) →
          (∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * e_A))).primeFactors ⊆ B) →
          (∀ r ∈ B, 2 * e_B ≤ ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization r) →
          (∃ q₁ ∈ A, ∃ q₂ ∈ A, q₁ ≠ q₂ ∧
            MvPolynomial.aeval
              (fun i : Fin 2 ↦ (1 : ℚ) / (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^ (2 * e_A + 1)))
              P₂ = 0) ∨
          ((B.card : ℝ) ≤
            (ρ / ((2 * e_A - 1 : ℕ) : ℝ)) *
              ((B.max' hBne : ℝ) / (B.min' hBne : ℝ)) ^ γ * (A_leak.card : ℝ) ∧
            (A.card : ℝ) ≤ (2 * e_A : ℝ) * (B.card : ℝ) + (A_leak.card : ℝ)) := by
  dsimp only
  set Δ := 2 * (e_B - e_A) - 1
  have hΔ : 1 ≤ Δ := by omega
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  set ρ : ℝ := 1 + ((2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) / (Δ : ℝ)
  set γ : ℝ := Real.log ρ / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum_pos : (0 : ℝ) < ((2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; linarith [div_pos hnum_pos hΔ_pos]
  have hρ_pos : 0 < ρ := by linarith
  have hγ_pos : 0 < γ := div_pos (Real.log_pos hρ_gt1) hlog2_pos
  have hρ_eq_div : ρ = ((Δ + 2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) / (Δ : ℝ) := by
    dsimp only [ρ]; push_cast; field_simp [hΔ_pos.ne']
  have hγ_lt : γ < (2 * e_A : ℝ) := by
    have hnat := iso_scalar_peeling_base_lt_pow_two heA heAB
    have hρ_lt : ρ < (2 : ℝ) ^ (2 * e_A) := by
      rw [hρ_eq_div, div_lt_iff₀ hΔ_pos]
      have hcast : ((Δ + 2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) < ((Δ * 2 ^ (2 * e_A) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hcast
    have hlog_lt := Real.log_lt_log hρ_pos hρ_lt
    rw [Real.log_pow] at hlog_lt
    dsimp only [γ]; rw [div_lt_iff₀ hlog2_pos]; push_cast at hlog_lt ⊢; linarith
  obtain ⟨M₁, hM₁_pos, hABC_cap⟩ :=
    iso_scalar_sigma_valuation_le_two_of_abc hABC e_A a b heA ha hb (by omega)
  obtain ⟨P₂, C, hP₂_ne, hC_pos, hJRB_sq⟩ :=
    iso_scalar_shared_square_kill_of_jrb_rank2 hJ e_A a b heA ha hb hba
  refine ⟨hγ_lt, P₂, max M₁ (C ^ (2 * a)), hP₂_ne, lt_of_lt_of_le hM₁_pos (le_max_left _ _),
    fun n hodd _hperf A A_leak B hBne hAsub hBsub hMlt hndvd hAinfo hclean hval ↦ ?_⟩
  by_cases hpoly : ∃ q₁ ∈ A, ∃ q₂ ∈ A, q₁ ≠ q₂ ∧
      MvPolynomial.aeval
        (fun i : Fin 2 ↦ (1 : ℚ) / (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^ (2 * e_A + 1)))
        P₂ = 0
  · exact Or.inl hpoly
  · right
    have hA_p : ∀ q ∈ A, q.Prime ∧ Odd q ∧ 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1) :=
      fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors (hAsub hq),
        odd_of_odd_mem_primeFactors_lc hodd (hAsub hq), (hAinfo q hq).2.1⟩
    have hB_p : ∀ r ∈ B, r.Prime ∧ Odd r ∧ ¬ r ∣ 2 * e_A + 1 :=
      fun r hr ↦ ⟨Nat.prime_of_mem_primeFactors (hBsub hr),
        odd_of_odd_mem_primeFactors_lc hodd (hBsub hr), hndvd r hr⟩
    have hdeg : ∀ r ∈ B, 2 * e_B - 1 ≤ (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).card := by
      intro r hr
      have hrp := (hB_p r hr).1
      have hr_gt_M : max M₁ (C ^ (2 * a)) < (r : ℝ) :=
        lt_of_lt_of_le hMlt (by exact_mod_cast Finset.min'_le B r hr)
      have hsc_r : ∀ q ∈ A, q ^ a ≤ r ^ b := fun q hq ↦
        (hAinfo q hq).2.2.trans (Nat.pow_le_pow_left (Finset.min'_le B r hr) b)
      have hσ_ne0 : ∀ q ∈ A, σ 1 (q ^ (2 * e_A)) ≠ 0 := fun q hq ↦
        (Nat.pos_of_mul_pos_left (sigma_triple_valid (hA_p q hq).1 e_A).2.1).ne'
      set Sr := A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))
      let v : ℕ → ℕ := fun q ↦ (σ 1 (q ^ (2 * e_A))).factorization r
      have hv_le2 : ∀ q ∈ Sr, v q ≤ 2 := by
        intro q hq
        by_contra h3
        have hqA := (Finset.mem_filter.mp hq).1
        have hd3 : r ^ 3 ∣ σ 1 (q ^ (2 * e_A)) :=
          (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q hqA)).mpr (by dsimp only [v] at h3; omega)
        have hleM : (r : ℝ) ≤ max M₁ (C ^ (2 * a)) :=
          (hABC_cap q r (hA_p q hqA).1 hrp (hsc_r q hqA) hd3).trans (le_max_left M₁ (C ^ (2 * a)))
        linarith
      set S₂ := Sr.filter fun q ↦ 2 ≤ v q
      have hS₂_le1 : S₂.card ≤ 1 := by
        by_contra hgt1
        obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S₂.card)
        have hq₁A := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1
        have hq₂A := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1
        have hd₁ : r ^ 2 ∣ σ 1 (q₁ ^ (2 * e_A)) :=
          (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q₁ hq₁A)).mpr (Finset.mem_filter.mp hq₁).2
        have hd₂ : r ^ 2 ∣ σ 1 (q₂ ^ (2 * e_A)) :=
          (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q₂ hq₂A)).mpr (Finset.mem_filter.mp hq₂).2
        rcases hJRB_sq q₁ q₂ r (hA_p q₁ hq₁A).1 (hA_p q₂ hq₂A).1 hrp hne
            (hsc_r q₁ hq₁A) (hsc_r q₂ hq₂A) hd₁ hd₂ with h0 | hleC
        · exact hpoly ⟨q₁, hq₁A, q₂, hq₂A, hne, h0⟩
        · linarith [hleC.trans (le_max_right M₁ (C ^ (2 * a)))]
      have hsum_eq : ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization r = ∑ q ∈ Sr, v q := by
        rw [Finset.sum_congr rfl fun q hq ↦ by rw [(hAinfo q hq).1]]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q hqA hqnS ↦
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hqnS (Finset.mem_filter.mpr ⟨hqA, hd⟩)
      have hsum_le : ∑ q ∈ Sr, v q ≤ Sr.card + S₂.card := calc
        ∑ q ∈ Sr, v q ≤ ∑ q ∈ Sr, (1 + if 2 ≤ v q then 1 else 0) := Finset.sum_le_sum fun q hq ↦ by
          have := hv_le2 q hq; split_ifs <;> omega
        _ = Sr.card + S₂.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
      have hvalr := hval r hr
      omega
    set bMin := B.min' hBne; set bMax := B.max' hBne
    have hbMin_pos : 0 < bMin := (hB_p bMin (Finset.min'_mem B hBne)).1.pos
    have hbMin_le_max : bMin ≤ bMax := Finset.min'_le B bMax (Finset.max'_mem B hBne)
    set L : ℕ := Nat.log 2 (bMax / bMin) + 1
    have hband : bMax < 2 ^ L * bMin := by
      have h1 : bMax / bMin < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) (bMax / bMin)
      have h2 : bMax < bMin * (bMax / bMin + 1) := Nat.lt_mul_div_succ bMax hbMin_pos
      have h3 : (bMax / bMin + 1) * bMin ≤ 2 ^ L * bMin := Nat.mul_le_mul_right bMin (by omega)
      linarith
    have hpeel := iso_scalar_dyadic_bandwidth_peeling_sharp (K := 2 * e_B - 1) (L := L)
      heA hBne (by omega) hA_p hB_p hdeg hclean hband
    have hK_sub : 2 * e_B - 1 - 2 * e_A = Δ := by omega
    rw [hK_sub] at hpeel
    have hpeel_le : (2 * e_A - 1) * Δ ^ L * B.card ≤
        (Δ + 2 * e_A * (2 * e_A - 1)) ^ L * A_leak.card :=
      hpeel.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have hpeel_R : ((2 * e_A - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ L * (B.card : ℝ) ≤
        ((Δ + 2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) ^ L * (A_leak.card : ℝ) := by
      exact_mod_cast hpeel_le
    have h2e1_pos : (0 : ℝ) < ((2 * e_A - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_le_rhoL : (B.card : ℝ) ≤ (1 / ((2 * e_A - 1 : ℕ) : ℝ)) * ρ ^ L * (A_leak.card : ℝ) := by
      rw [hρ_eq_div, div_pow]
      have hden_pos : (0 : ℝ) < ((2 * e_A - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ L :=
        mul_pos h2e1_pos (pow_pos hΔ_pos L)
      have h1 := (le_div_iff₀ hden_pos).mpr (by linarith : (B.card : ℝ) * (((2 * e_A - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ L) ≤
        ((Δ + 2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) ^ L * (A_leak.card : ℝ))
      calc (B.card : ℝ) ≤ (((Δ + 2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) ^ L * (A_leak.card : ℝ)) /
            (((2 * e_A - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ L) := h1
        _ = (1 / ((2 * e_A - 1 : ℕ) : ℝ)) *
            (((Δ + 2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) ^ L / (Δ : ℝ) ^ L) * (A_leak.card : ℝ) := by
              field_simp [h2e1_pos.ne', (pow_pos hΔ_pos L).ne']
    have h2_rpow_γ : (2 : ℝ) ^ γ = ρ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [γ]
      rw [mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log hρ_pos]
    have h2L_le : ((2 ^ L : ℕ) : ℝ) ≤ 2 * ((bMax : ℝ) / (bMin : ℝ)) := by
      have hdiv_ne0 : bMax / bMin ≠ 0 := (Nat.div_pos hbMin_le_max hbMin_pos).ne'
      have hpow_le : 2 ^ Nat.log 2 (bMax / bMin) ≤ bMax / bMin := Nat.pow_log_le_self 2 hdiv_ne0
      have hR : ((2 ^ Nat.log 2 (bMax / bMin) : ℕ) : ℝ) ≤ (bMax : ℝ) / (bMin : ℝ) :=
        le_trans (by exact_mod_cast hpow_le) Nat.cast_div_le
      have hL_cast : ((2 ^ L : ℕ) : ℝ) = 2 * ((2 ^ Nat.log 2 (bMax / bMin) : ℕ) : ℝ) := by
        dsimp only [L]; rw [pow_succ']; push_cast; ring
      linarith
    have hrhoL_le : ρ ^ L ≤ ρ * ((bMax : ℝ) / (bMin : ℝ)) ^ γ := by
      have hratio_nn : 0 ≤ (bMax : ℝ) / (bMin : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc
        ρ ^ L = ((2 : ℝ) ^ γ) ^ L := by rw [h2_rpow_γ]
        _ = ((2 : ℝ) ^ L) ^ γ := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ γ), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (2 * ((bMax : ℝ) / (bMin : ℝ))) ^ γ := by
              simpa only [Nat.cast_pow, Nat.cast_ofNat] using
                Real.rpow_le_rpow (by positivity) h2L_le hγ_pos.le
        _ = (2 : ℝ) ^ γ * ((bMax : ℝ) / (bMin : ℝ)) ^ γ := Real.mul_rpow (by norm_num) hratio_nn
        _ = ρ * ((bMax : ℝ) / (bMin : ℝ)) ^ γ := by rw [h2_rpow_γ]
    have hB_final : (B.card : ℝ) ≤
        (ρ / ((2 * e_A - 1 : ℕ) : ℝ)) * ((bMax : ℝ) / (bMin : ℝ)) ^ γ * (A_leak.card : ℝ) := by
      calc
        (B.card : ℝ) ≤ (1 / ((2 * e_A - 1 : ℕ) : ℝ)) * ρ ^ L * (A_leak.card : ℝ) := hB_le_rhoL
        _ ≤ (1 / ((2 * e_A - 1 : ℕ) : ℝ)) * (ρ * ((bMax : ℝ) / (bMin : ℝ)) ^ γ) * (A_leak.card : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrhoL_le (one_div_nonneg.mpr h2e1_pos.le))
                (Nat.cast_nonneg _)
        _ = (ρ / ((2 * e_A - 1 : ℕ) : ℝ)) * ((bMax : ℝ) / (bMin : ℝ)) ^ γ * (A_leak.card : ℝ) := by
              ring
    have hA_final : (A.card : ℝ) ≤ (2 * e_A : ℝ) * (B.card : ℝ) + (A_leak.card : ℝ) := by
      have hnat := clean_A_card_le_two_exp_mul_B_lc heA hBne hA_p hB_p hclean
      exact_mod_cast hnat
    exact ⟨hB_final, hA_final⟩

/-- **Polynomial-Leakage Abundancy Vanishing Corollary**:
if `B_max ≤ B_min ^ (1 + δ)`, `|A_leak| ≤ C₀ * B_min ^ β`, `∀ q ∈ A, B_min ≤ q`, and
`β + δ * γ < 1`, then off `P₂ = 0` and above `M`:
`∑ q ∈ A ∪ B, 1 / q ≤ C₂ * B_min ^ (-(1 - β - δ * γ))`. -/
theorem opn_polyband_leaking_cascade_abundancy_vanish
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt)
    (e_A e_B a b : ℕ) (heA : 1 ≤ e_A) (heAB : e_A < e_B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : 2 * b < 3 * a)
    {δ β C₀ : ℝ} (hδ : 0 ≤ δ) (_hβ : 0 ≤ β) (hC₀ : 0 < C₀)
    (hsub1 : β + δ * (Real.log (1 + ((2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) /
        ((2 * (e_B - e_A) - 1 : ℕ) : ℝ)) / Real.log 2) < 1) :
    let Δ := 2 * (e_B - e_A) - 1
    let ρ : ℝ := 1 + ((2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) / (Δ : ℝ)
    let γ : ℝ := Real.log ρ / Real.log 2
    ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (M C₂ : ℝ), P₂ ≠ 0 ∧ 0 < M ∧ 0 < C₂ ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (A A_leak B : Finset ℕ) (hBne : B.Nonempty),
          A ⊆ n.primeFactors → B ⊆ n.primeFactors →
          M < (B.min' hBne : ℝ) →
          (∀ r ∈ B, ¬ r ∣ 2 * e_A + 1) →
          (∀ q ∈ A, n.factorization q = 2 * e_A ∧
            B.min' hBne ≤ q ∧
            2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1) ∧
            q ^ a ≤ (B.min' hBne) ^ b) →
          (∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * e_A))).primeFactors ⊆ B) →
          (∀ r ∈ B, 2 * e_B ≤ ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization r) →
          (B.max' hBne : ℝ) ≤ (B.min' hBne : ℝ) ^ (1 + δ) →
          (A_leak.card : ℝ) ≤ C₀ * (B.min' hBne : ℝ) ^ β →
          (∃ q₁ ∈ A, ∃ q₂ ∈ A, q₁ ≠ q₂ ∧
            MvPolynomial.aeval
              (fun i : Fin 2 ↦ (1 : ℚ) / (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^ (2 * e_A + 1)))
              P₂ = 0) ∨
          ∑ q ∈ A ∪ B, (1 : ℝ) / (q : ℝ) ≤ C₂ * (B.min' hBne : ℝ) ^ (-(1 - β - δ * γ)) := by
  dsimp only
  set Δ := 2 * (e_B - e_A) - 1
  set ρ : ℝ := 1 + ((2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) / (Δ : ℝ)
  set γ : ℝ := Real.log ρ / Real.log 2
  have _ := hsub1
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2e1_pos : (0 : ℝ) < ((2 * e_A - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_gt1 : 1 < ρ := by
    dsimp only [ρ]
    have hnum : (0 : ℝ) < ((2 * e_A * (2 * e_A - 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    linarith [div_pos hnum hΔ_pos]
  have hγ_pos : 0 < γ := div_pos (Real.log_pos hρ_gt1) (Real.log_pos (by norm_num))
  obtain ⟨_, P₂, M, hP₂_ne, hM_pos, hkill⟩ :=
    opn_polyband_leaking_cascade_kill_of_abc_jrb hABC hJ e_A e_B a b heA heAB ha hb hba
  let C₂ : ℝ := ((2 * e_A + 1 : ℝ) * (ρ / ((2 * e_A - 1 : ℕ) : ℝ)) + 1) * C₀
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨P₂, M, C₂, hP₂_ne, hM_pos, hC₂_pos,
    fun n hodd hperf A A_leak B hBne hAsub hBsub hMlt hndvd hAinfo hclean hval hband hleak ↦ ?_⟩
  rcases hkill n hodd hperf A A_leak B hBne hAsub hBsub hMlt hndvd
      (fun q hq ↦ ⟨(hAinfo q hq).1, (hAinfo q hq).2.2.1, (hAinfo q hq).2.2.2⟩)
      hclean hval with hpoly | ⟨hB_bd, hA_bd⟩
  · exact Or.inl hpoly
  · right
    set X : ℝ := (B.min' hBne : ℝ)
    have hX_ge1 : 1 ≤ X := by
      dsimp only [X]
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hBsub (Finset.min'_mem B hBne))).one_le
    have hX_pos : 0 < X := by linarith
    have hratio : ((B.max' hBne : ℝ) / X) ^ γ ≤ X ^ (δ * γ) := by
      have h1 : (B.max' hBne : ℝ) / X ≤ X ^ δ := by
        rw [div_le_iff₀ hX_pos]
        calc (B.max' hBne : ℝ) ≤ X ^ (1 + δ) := hband
          _ = X ^ (1 : ℝ) * X ^ δ := Real.rpow_add hX_pos 1 δ
          _ = X ^ δ * X := by rw [Real.rpow_one]; ring
      calc
        ((B.max' hBne : ℝ) / X) ^ γ ≤ (X ^ δ) ^ γ :=
          Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hX_pos.le) h1 hγ_pos.le
        _ = X ^ (δ * γ) := (Real.rpow_mul hX_pos.le δ γ).symm
    have hB_pow : (B.card : ℝ) ≤ (ρ / ((2 * e_A - 1 : ℕ) : ℝ)) * C₀ * X ^ (β + δ * γ) := calc
      (B.card : ℝ) ≤ (ρ / ((2 * e_A - 1 : ℕ) : ℝ)) * ((B.max' hBne : ℝ) / X) ^ γ * (A_leak.card : ℝ) := hB_bd
      _ ≤ (ρ / ((2 * e_A - 1 : ℕ) : ℝ)) * X ^ (δ * γ) * (C₀ * X ^ β) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hleak
              (Nat.cast_nonneg _) (by positivity)
      _ = (ρ / ((2 * e_A - 1 : ℕ) : ℝ)) * C₀ * (X ^ β * X ^ (δ * γ)) := by ring
      _ = (ρ / ((2 * e_A - 1 : ℕ) : ℝ)) * C₀ * X ^ (β + δ * γ) := by rw [← Real.rpow_add hX_pos]
    have hleak_pow : (A_leak.card : ℝ) ≤ C₀ * X ^ (β + δ * γ) :=
      hleak.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith [mul_nonneg hδ hγ_pos.le])) hC₀.le)
    have hunion_card : ((A ∪ B).card : ℝ) ≤ C₂ * X ^ (β + δ * γ) := by
      have hcu : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast Finset.card_union_le A B
      have h1 : (A.card : ℝ) + (B.card : ℝ) ≤ (2 * e_A + 1 : ℝ) * (B.card : ℝ) + (A_leak.card : ℝ) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left hB_pow (by positivity : (0 : ℝ) ≤ 2 * e_A + 1)
      dsimp only [C₂]; linarith
    have hmem_ge : ∀ q ∈ A ∪ B, X ≤ (q : ℝ) := fun q hq ↦ by
      dsimp only [X]
      rcases Finset.mem_union.mp hq with hqA | hqB
      · exact_mod_cast (hAinfo q hqA).2.1
      · exact_mod_cast Finset.min'_le B q hqB
    calc
      ∑ q ∈ A ∪ B, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ A ∪ B, (1 : ℝ) / X :=
            Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le hX_pos (hmem_ge q hq)
      _ = ((A ∪ B).card : ℝ) / X := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (C₂ * X ^ (β + δ * γ)) / X := div_le_div_of_nonneg_right hunion_card hX_pos.le
      _ = C₂ * (X ^ (β + δ * γ) / X ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = C₂ * X ^ (-(1 - β - δ * γ)) := by rw [← Real.rpow_sub hX_pos]; congr 2; ring

/-! ### Block 4 — Global Top-Shell `K`-Color Rigidity (ZERO Scale-Band Hypothesis on `n`) -/

private theorem finite_exp_abc_cubic_cap_lc (hABC : ABCConjectureStmt) (E_set : Finset ℕ)
    (hE : ∀ e ∈ E_set, 1 ≤ e) :
    ∃ M : ℝ, 0 < M ∧ ∀ e ∈ E_set, ∀ q r : ℕ, q.Prime → r.Prime →
      q ^ 3 ≤ r ^ 4 → r ^ 3 ∣ σ 1 (q ^ (2 * e)) → (r : ℝ) ≤ M := by
  induction E_set using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ he ↦ absurd he (Finset.notMem_empty _)⟩
  | @insert e s he_not ih =>
    obtain ⟨M_s, hMs_pos, hMs⟩ := ih fun x hx ↦ hE x (Finset.mem_insert_of_mem hx)
    obtain ⟨M_e, hMe_pos, hMe⟩ := iso_scalar_sigma_valuation_le_two_of_abc hABC e 3 4
      (hE e (Finset.mem_insert_self e s)) (by decide) (by decide) (by decide)
    refine ⟨max M_e M_s, lt_of_lt_of_le hMe_pos (le_max_left _ _), fun x hx q r hq hr hsc hd ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact (hMe q r hq hr hsc hd).trans (le_max_left _ _)
    · exact (hMs x hxs q r hq hr hsc hd).trans (le_max_right _ _)

private theorem params_factorization_eq_two_mul_lc {n : ℕ} (P : OddPerfectParams n)
    {r : ℕ} (hr : r ∈ P.m.primeFactors) :
    r ≠ P.p ∧ n.factorization r = 2 * P.m.factorization r := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hrp : r ≠ P.p := fun h ↦
    P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (h ▸ Nat.dvd_of_mem_primeFactors hr))
  have h1 : n.factorization r = (P.p ^ P.α * P.m ^ 2).factorization r :=
    congrArg (fun x ↦ x.factorization r) P.hn_eq
  rw [h1, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
    add_apply, P.hp_prime.factorization_pow, Nat.factorization_pow]
  exact ⟨hrp, by simp [hrp.symm]⟩

/-- **Global Top-Shell `K`-Color Rigidity under `ABC` + Rank-2 `JRB` (ZERO Scale-Band Hypothesis)**:
for any finite prime-exponent color set `E_set` (`∀ e ∈ E_set, 1 ≤ e ∧ (2 * e + 1).Prime`),
there exist `P₂ ≠ 0` and `M > 0` such that for EVERY OPN `n` with `P.α = 1`, all `P.m`-exponents
in `E_set`, and `∀ e ∈ E_set, ¬ (2 * e + 1) ∣ n`, off `P₂ = 0`, EVERY prime `r ∈ P.m.primeFactors`
in the top dyadic shell `(nthLargestPrimeFactor n 1 + 1) / 2 < r` with `M < (r : ℝ)` satisfies:
`2 * P.m.factorization r ≤ 1 + ∑ e ∈ E_set.filter (fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)), 2 * e`. -/
theorem opn_global_top_shell_kcolor_rigidity_of_abc_jrb
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt)
    (E_set : Finset ℕ) (hE : ∀ e ∈ E_set, 1 ≤ e ∧ (2 * e + 1).Prime) :
    ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (M : ℝ), P₂ ≠ 0 ∧ 0 < M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 →
        (∀ q ∈ P.m.primeFactors, P.m.factorization q ∈ E_set) →
        (∀ e ∈ E_set, ¬ (2 * e + 1) ∣ n) →
        (∃ q₁ ∈ P.m.primeFactors, ∃ q₂ ∈ P.m.primeFactors, q₁ ≠ q₂ ∧
          MvPolynomial.aeval
            (fun i : Fin 2 ↦ (1 : ℚ) /
              (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^
                (2 * P.m.factorization (if i = 0 then q₁ else q₂) + 1)))
            P₂ = 0) ∨
        ∀ r ∈ P.m.primeFactors, M < (r : ℝ) → (nthLargestPrimeFactor n 1 + 1) / 2 < r →
          2 * P.m.factorization r ≤
            1 + ∑ e ∈ E_set.filter (fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)), 2 * e := by
  let E_cap : ℕ := max 1 (E_set.sup id)
  obtain ⟨M₁, hM₁_pos, hABC_cap⟩ := finite_exp_abc_cubic_cap_lc hABC E_set fun e he ↦ (hE e he).1
  obtain ⟨P₂, C, hP₂_ne, hC_pos, hJRB_sq⟩ :=
    iso_scalar_mixed_exp_shared_square_kill_of_jrb_rank2 hJ E_cap 3 4 (le_max_left _ _)
      (by decide) (by decide) (by decide)
  let M : ℝ := max 8 (max M₁ (C ^ (2 * 3)))
  refine ⟨P₂, M, hP₂_ne, by positivity, fun n hodd hperf P hα1 hcolors hndvd ↦ ?_⟩
  by_cases hpoly : ∃ q₁ ∈ P.m.primeFactors, ∃ q₂ ∈ P.m.primeFactors, q₁ ≠ q₂ ∧
      MvPolynomial.aeval
        (fun i : Fin 2 ↦ (1 : ℚ) /
          (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^
            (2 * P.m.factorization (if i = 0 then q₁ else q₂) + 1)))
        P₂ = 0
  · exact Or.inl hpoly
  · right
    intro r hrM hr_gtM hr_shell
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    have hn0 : n ≠ 0 := hperf.2.ne'
    have hm_sub_n : P.m.primeFactors ⊆ n.primeFactors := fun x hx ↦ by
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hx, ?_, hn0⟩
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hx) (by decide)) _
    have hrn : r ∈ n.primeFactors := hm_sub_n hrM
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrn
    have hr_odd : Odd r := odd_of_odd_mem_primeFactors_lc hodd hrn
    have hr_gt8 : 8 < r := by
      have h8 : (8 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_left 8 _) hr_gtM
      exact_mod_cast h8
    set P₁ := nthLargestPrimeFactor n 1
    have hq_lt_2r : ∀ q ∈ P.m.primeFactors, q < 2 * r := fun q hq ↦ by
      have hq_le : q ≤ P₁ := le_nthLargestPrimeFactor_one_of_mem (hm_sub_n hq)
      omega
    have hq_scale : ∀ q ∈ P.m.primeFactors, q ^ 3 ≤ r ^ 4 := fun q hq ↦ by
      have h1 : q ≤ 2 * r := (hq_lt_2r q hq).le
      calc q ^ 3 ≤ (2 * r) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = 8 * r ^ 3 := by ring
        _ ≤ r * r ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = r ^ 4 := by ring
    have hr_ndvd_σp : ¬ r ∣ σ 1 (P.p ^ P.α) := by
      rw [hα1, pow_one, show (P.p : ℕ) = P.p ^ 1 from (pow_one P.p).symm,
        sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      intro hdvd
      have hp_mem : P.p ∈ n.primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, hn0⟩
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
      have hp_le : P.p ≤ P₁ := le_nthLargestPrimeFactor_one_of_mem hp_mem
      have h2_dvd : 2 ∣ 1 + P.p := by have := P.hp4; omega
      have hcop2 : Nat.Coprime r 2 := by
        have hr_ne2 : r ≠ 2 := by omega
        exact (Nat.coprime_primes hrp Nat.prime_two).mpr hr_ne2
      have hdvd_half : r ∣ (1 + P.p) / 2 := by
        have hmul : 2 * ((1 + P.p) / 2) = 1 + P.p := Nat.mul_div_cancel' h2_dvd
        exact hcop2.dvd_of_dvd_mul_left (hmul.symm ▸ hdvd)
      have hhalf_pos : 0 < (1 + P.p) / 2 := by have := P.hp_prime.pos; omega
      have hle : r ≤ (1 + P.p) / 2 := Nat.le_of_dvd hhalf_pos hdvd_half
      omega
    have hσ_mul : σ 1 (P.p ^ P.α) * ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) = 2 * n := by
      have hσm : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
        rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      rw [← hσm, P.hsigma_p, P.hsigma_m]
      conv_rhs => rw [P.hn_eq]
      ring
    have hσ_ne0 : ∀ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ≠ 0 := fun q hq ↦
      (Nat.pos_of_mul_pos_left (sigma_triple_valid (Nat.prime_of_mem_primeFactors hq) _).2.1).ne'
    have hσp_ne0 : σ 1 (P.p ^ P.α) ≠ 0 :=
      (Nat.pos_of_mul_pos_left (by
        rw [hα1, pow_one, show (P.p : ℕ) = P.p ^ 1 from (pow_one P.p).symm,
          sigma_one_prime_pow P.hp_prime]
        exact Nat.mul_pos Nat.one_pos (Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i)
          ⟨0, Finset.mem_range.mpr (by decide)⟩))).ne'
    have hval_eq : 2 * P.m.factorization r =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization r := by
      have h2r0 : (2 : ℕ).factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
      have hfact := congrArg (fun x ↦ x.factorization r) hσ_mul
      rw [Nat.factorization_mul hσp_ne0 (Finset.prod_ne_zero_iff.mpr hσ_ne0),
        add_apply, Nat.factorization_eq_zero_of_not_dvd hr_ndvd_σp, zero_add,
        Nat.factorization_prod_apply hσ_ne0, Nat.factorization_mul (by decide) hn0,
        add_apply, h2r0, zero_add, (params_factorization_eq_two_mul_lc P hrM).2] at hfact
      exact hfact.symm
    set S := P.m.primeFactors.filter fun q ↦ r ∣ σ 1 (q ^ (2 * P.m.factorization q))
    let v : ℕ → ℕ := fun q ↦ (σ 1 (q ^ (2 * P.m.factorization q))).factorization r
    have hval_S : 2 * P.m.factorization r = ∑ q ∈ S, v q := by
      rw [hval_eq]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hqnS ↦
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hqnS (Finset.mem_filter.mpr ⟨hq, hd⟩)
    have hv_le2 : ∀ q ∈ S, v q ≤ 2 := by
      intro q hq
      by_contra h3
      have hqM := (Finset.mem_filter.mp hq).1
      have hd3 : r ^ 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
        (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q hqM)).mpr (by dsimp only [v] at h3; omega)
      have hleM : (r : ℝ) ≤ M := (hABC_cap (P.m.factorization q) (hcolors q hqM) q r
        (Nat.prime_of_mem_primeFactors hqM) hrp (hq_scale q hqM) hd3).trans
        ((le_max_left M₁ (C ^ (2 * 3))).trans (le_max_right 8 _))
      linarith
    set S₂ := S.filter fun q ↦ 2 ≤ v q
    have hS₂_le1 : S₂.card ≤ 1 := by
      by_contra hgt1
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S₂.card)
      have hq₁M := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1
      have hq₂M := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1
      have he₁E : P.m.factorization q₁ ∈ E_set := hcolors q₁ hq₁M
      have he₂E : P.m.factorization q₂ ∈ E_set := hcolors q₂ hq₂M
      have hd₁ : r ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) :=
        (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q₁ hq₁M)).mpr (Finset.mem_filter.mp hq₁).2
      have hd₂ : r ^ 2 ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) :=
        (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q₂ hq₂M)).mpr (Finset.mem_filter.mp hq₂).2
      rcases hJRB_sq q₁ q₂ (P.m.factorization q₁) (P.m.factorization q₂) r
          (Nat.prime_of_mem_primeFactors hq₁M) (Nat.prime_of_mem_primeFactors hq₂M) hrp hne
          (hE _ he₁E).1 ((Finset.le_sup (f := id) he₁E).trans (le_max_right 1 _))
          (hE _ he₂E).1 ((Finset.le_sup (f := id) he₂E).trans (le_max_right 1 _))
          (hq_scale q₁ hq₁M) (hq_scale q₂ hq₂M) hd₁ hd₂ with h0 | hleC
      · have hfun :
            (fun i : Fin 2 ↦ (1 : ℚ) /
              (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^
                (2 * P.m.factorization (if i = 0 then q₁ else q₂) + 1))) =
            (fun i : Fin 2 ↦ (1 : ℚ) /
              (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^
                (2 * (if i = 0 then P.m.factorization q₁ else P.m.factorization q₂) + 1))) := by
          funext i; split_ifs <;> rfl
        exact hpoly ⟨q₁, hq₁M, q₂, hq₂M, hne, hfun.symm ▸ h0⟩
      · have hleM : (r : ℝ) ≤ M := hleC.trans ((le_max_right M₁ (C ^ (2 * 3))).trans (le_max_right 8 _))
        linarith
    have hval_le_S : 2 * P.m.factorization r ≤ 1 + S.card := by
      rw [hval_S]
      have hsum_le : ∑ q ∈ S, v q ≤ S.card + S₂.card := calc
        ∑ q ∈ S, v q ≤ ∑ q ∈ S, (1 + if 2 ≤ v q then 1 else 0) := Finset.sum_le_sum fun q hq ↦ by
          have := hv_le2 q hq; split_ifs <;> omega
        _ = S.card + S₂.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
      omega
    set E_act := E_set.filter fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)
    have hS_sub : S ⊆ E_act.biUnion fun e ↦ S.filter fun q ↦ P.m.factorization q = e := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqM, hqr⟩
      set e_q := P.m.factorization q
      have heq_mem : e_q ∈ E_set := hcolors q hqM
      have hLp : (2 * e_q + 1).Prime := (hE e_q heq_mem).2
      have hne_er : e_q ≠ P.m.factorization r := by
        intro heq
        have hno := opn_no_monochromatic_edge_of_not_prime_dvd_succ hodd hperf P (hE e_q heq_mem).1
          (fun ℓ hℓ ↦ by
            have hℓeq : ℓ = 2 * e_q + 1 :=
              (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hℓ) hLp).mp
                (Nat.dvd_of_mem_primeFactors hℓ)
            rw [hℓeq]; exact hndvd e_q heq_mem)
        exact hno q hqM r hrM (params_factorization_eq_two_mul_lc P hqM).2
          (by rw [(params_factorization_eq_two_mul_lc P hrM).2, heq]) hqr
      have hr_ndvd_L : ¬ r ∣ 2 * e_q + 1 := fun hd ↦
        hndvd e_q heq_mem ((Nat.prime_dvd_prime_iff_eq hrp hLp).mp hd ▸ Nat.dvd_of_mem_primeFactors hrn)
      have hgcd_ne1 : Nat.gcd (r - 1) (2 * e_q + 1) ≠ 1 := fun h1 ↦
        no_dvd_sigma_prime_pow_of_gcd_eq_one hrp (Nat.prime_of_mem_primeFactors hqM)
          (by omega : 1 ≤ 2 * e_q + 1) hr_ndvd_L h1
          (by simpa only [Nat.add_sub_cancel] using hqr)
      have hL_dvd : (2 * e_q + 1) ∣ (r - 1) := by
        rcases (Nat.dvd_prime hLp).mp (Nat.gcd_dvd_right (r - 1) (2 * e_q + 1)) with h1 | hEq
        · exact absurd h1 hgcd_ne1
        · exact hEq ▸ Nat.gcd_dvd_left (r - 1) (2 * e_q + 1)
      exact Finset.mem_biUnion.mpr ⟨e_q, Finset.mem_filter.mpr ⟨heq_mem, hne_er, hL_dvd⟩,
        Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
    have hS_card : S.card ≤ ∑ e ∈ E_act, 2 * e := by
      refine (Finset.card_le_card hS_sub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun e he ↦ ?_))
      have heE := (Finset.mem_filter.mp he).1
      have hLp := (hE e heE).2
      have hr_ndvd_L : ¬ r ∣ 2 * e + 1 := fun hd ↦
        hndvd e heE ((Nat.prime_dvd_prime_iff_eq hrp hLp).mp hd ▸ Nat.dvd_of_mem_primeFactors hrn)
      set Se := S.filter fun q ↦ P.m.factorization q = e
      have hfeq : Se.filter (fun q ↦ q < 2 * r) = Se :=
        Finset.filter_true_of_mem fun q hq ↦ hq_lt_2r q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      rw [← hfeq]
      exact small_in_deg_le_two_exp_lc hrp hr_odd hr_ndvd_L fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqS, hqe⟩
        rcases Finset.mem_filter.mp hqS with ⟨hqM, hqr⟩
        exact ⟨Nat.prime_of_mem_primeFactors hqM, odd_of_odd_mem_primeFactors_lc hodd (hm_sub_n hqM),
          hqe ▸ hqr⟩
    omega

/-- **Super-Additive Top-Color Kill (`(2, 6, 10)`, `(4, 6, 12)`, any bipartite, etc.)**:
if `e_max ∈ E_set` satisfies `1 + ∑_{e ∈ E_set, e ≠ e_max} 2 * e < 2 * e_max`, then off `P₂ = 0`,
ZERO primes in the top dyadic shell `((P₁ + 1) / 2, P₁]` above `M` carry exponent `2 * e_max`. -/
theorem opn_global_top_shell_superadditive_kill
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt)
    (E_set : Finset ℕ) (hE : ∀ e ∈ E_set, 1 ≤ e ∧ (2 * e + 1).Prime)
    (e_max : ℕ) (_he_max : e_max ∈ E_set)
    (hsuper : 1 + ∑ e ∈ E_set.filter (fun e ↦ e ≠ e_max), 2 * e < 2 * e_max) :
    ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (M : ℝ), P₂ ≠ 0 ∧ 0 < M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 →
        (∀ q ∈ P.m.primeFactors, P.m.factorization q ∈ E_set) →
        (∀ e ∈ E_set, ¬ (2 * e + 1) ∣ n) →
        (∃ q₁ ∈ P.m.primeFactors, ∃ q₂ ∈ P.m.primeFactors, q₁ ≠ q₂ ∧
          MvPolynomial.aeval
            (fun i : Fin 2 ↦ (1 : ℚ) /
              (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^
                (2 * P.m.factorization (if i = 0 then q₁ else q₂) + 1)))
            P₂ = 0) ∨
        ∀ r ∈ P.m.primeFactors, M < (r : ℝ) → (nthLargestPrimeFactor n 1 + 1) / 2 < r →
          P.m.factorization r ≠ e_max := by
  obtain ⟨P₂, M, hP₂_ne, hM_pos, hrig⟩ :=
    opn_global_top_shell_kcolor_rigidity_of_abc_jrb hABC hJ E_set hE
  refine ⟨P₂, M, hP₂_ne, hM_pos, fun n hodd hperf P hα1 hcolors hndvd ↦ ?_⟩
  rcases hrig n hodd hperf P hα1 hcolors hndvd with hpoly | hbound
  · exact Or.inl hpoly
  · right
    intro r hrM hr_gtM hr_shell hreq
    have h1 := hbound r hrM hr_gtM hr_shell
    rw [hreq] at h1
    have hsub : E_set.filter (fun e ↦ e ≠ e_max ∧ (2 * e + 1) ∣ (r - 1)) ⊆
        E_set.filter (fun e ↦ e ≠ e_max) :=
      fun e he ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
    have h2 : ∑ e ∈ E_set.filter (fun e ↦ e ≠ e_max ∧ (2 * e + 1) ∣ (r - 1)), 2 * e ≤
        ∑ e ∈ E_set.filter (fun e ↦ e ≠ e_max), 2 * e :=
      Finset.sum_le_sum_of_subset hsub
    omega

private theorem mod_eq_one_of_dvd_pred_lc {r m : ℕ} (hr : 1 ≤ r) (hm : 1 < m) (hd : m ∣ r - 1) :
    r % m = 1 := by
  rcases hd with ⟨t, ht⟩
  have hreq : r = m * t + 1 := by omega
  rw [hreq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

/-- **Tripartite `(6, 10, 12)` Top-Shell Rigidity (`E_set = {3, 5, 6}`)**:
off `P₂ = 0`, EVERY prime `r ∈ P.m.primeFactors` in the top dyadic shell `((P₁ + 1) / 2, P₁]`
above `M` satisfies `(e_r = 5 → r % 13 = 1) ∧ (e_r = 6 → r % 77 = 1) ∧ (e_r = 3 → r % 11 = 1 ∨ r % 13 = 1)`. -/
theorem opn_global_top_shell_tripartite_6_10_12_rigidity
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt) :
    ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (M : ℝ), P₂ ≠ 0 ∧ 0 < M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 →
        (∀ q ∈ P.m.primeFactors, P.m.factorization q ∈ ({3, 5, 6} : Finset ℕ)) →
        (¬ 7 ∣ n ∧ ¬ 11 ∣ n ∧ ¬ 13 ∣ n) →
        (∃ q₁ ∈ P.m.primeFactors, ∃ q₂ ∈ P.m.primeFactors, q₁ ≠ q₂ ∧
          MvPolynomial.aeval
            (fun i : Fin 2 ↦ (1 : ℚ) /
              (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^
                (2 * P.m.factorization (if i = 0 then q₁ else q₂) + 1)))
            P₂ = 0) ∨
        ∀ r ∈ P.m.primeFactors, M < (r : ℝ) → (nthLargestPrimeFactor n 1 + 1) / 2 < r →
          (P.m.factorization r = 5 → r % 13 = 1) ∧
          (P.m.factorization r = 6 → r % 77 = 1) ∧
          (P.m.factorization r = 3 → r % 11 = 1 ∨ r % 13 = 1) := by
  have hE : ∀ e ∈ ({3, 5, 6} : Finset ℕ), 1 ≤ e ∧ (2 * e + 1).Prime := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨by decide, by norm_num⟩
  obtain ⟨P₂, M, hP₂_ne, hM_pos, hrig⟩ :=
    opn_global_top_shell_kcolor_rigidity_of_abc_jrb hABC hJ ({3, 5, 6} : Finset ℕ) hE
  refine ⟨P₂, M, hP₂_ne, hM_pos, fun n hodd hperf P hα1 hcolors ⟨hn7, hn11, hn13⟩ ↦ ?_⟩
  have hndvd : ∀ e ∈ ({3, 5, 6} : Finset ℕ), ¬ (2 * e + 1) ∣ n := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  rcases hrig n hodd hperf P hα1 hcolors hndvd with hpoly | hbound
  · exact Or.inl hpoly
  · right
    intro r hrM hr_gtM hr_shell
    have hr1 : 1 ≤ r := (Nat.prime_of_mem_primeFactors hrM).one_le
    have h1 := hbound r hrM hr_gtM hr_shell
    have hsum_expand : ∀ p : ℕ → Prop, [DecidablePred p] →
        ∑ e ∈ ({3, 5, 6} : Finset ℕ).filter p, 2 * e =
          (if p 3 then 6 else 0) + (if p 5 then 10 else 0) + (if p 6 then 12 else 0) := by
      intro p _
      rw [Finset.sum_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      ring
    refine ⟨fun h5 ↦ ?_, fun h6 ↦ ?_, fun h3 ↦ ?_⟩
    · rw [h5, hsum_expand] at h1
      change 2 * 5 ≤ 1 + ((if (3 : ℕ) ≠ 5 ∧ 7 ∣ r - 1 then 6 else 0) +
        (if (5 : ℕ) ≠ 5 ∧ 11 ∣ r - 1 then 10 else 0) +
        (if (6 : ℕ) ≠ 5 ∧ 13 ∣ r - 1 then 12 else 0)) at h1
      have hd13 : 13 ∣ r - 1 := by
        by_contra hnd
        have hle : (if (3 : ℕ) ≠ 5 ∧ 7 ∣ r - 1 then 6 else 0) +
            (if (5 : ℕ) ≠ 5 ∧ 11 ∣ r - 1 then 10 else 0) +
            (if (6 : ℕ) ≠ 5 ∧ 13 ∣ r - 1 then 12 else 0) ≤ 6 := by
          split_ifs <;> omega
        omega
      exact mod_eq_one_of_dvd_pred_lc hr1 (by decide) hd13
    · rw [h6, hsum_expand] at h1
      change 2 * 6 ≤ 1 + ((if (3 : ℕ) ≠ 6 ∧ 7 ∣ r - 1 then 6 else 0) +
        (if (5 : ℕ) ≠ 6 ∧ 11 ∣ r - 1 then 10 else 0) +
        (if (6 : ℕ) ≠ 6 ∧ 13 ∣ r - 1 then 12 else 0)) at h1
      have hd7 : 7 ∣ r - 1 := by
        by_contra hnd
        have hle : (if (3 : ℕ) ≠ 6 ∧ 7 ∣ r - 1 then 6 else 0) +
            (if (5 : ℕ) ≠ 6 ∧ 11 ∣ r - 1 then 10 else 0) +
            (if (6 : ℕ) ≠ 6 ∧ 13 ∣ r - 1 then 12 else 0) ≤ 10 := by
          split_ifs <;> omega
        omega
      have hd11 : 11 ∣ r - 1 := by
        by_contra hnd
        have hle : (if (3 : ℕ) ≠ 6 ∧ 7 ∣ r - 1 then 6 else 0) +
            (if (5 : ℕ) ≠ 6 ∧ 11 ∣ r - 1 then 10 else 0) +
            (if (6 : ℕ) ≠ 6 ∧ 13 ∣ r - 1 then 12 else 0) ≤ 6 := by
          split_ifs <;> omega
        omega
      have hd77 : 77 ∣ r - 1 :=
        nat_prod_dvd_of_coprime_lc (by decide : Nat.Coprime 7 11) hd7 hd11
      exact mod_eq_one_of_dvd_pred_lc hr1 (by decide) hd77
    · rw [h3, hsum_expand] at h1
      change 2 * 3 ≤ 1 + ((if (3 : ℕ) ≠ 3 ∧ 7 ∣ r - 1 then 6 else 0) +
        (if (5 : ℕ) ≠ 3 ∧ 11 ∣ r - 1 then 10 else 0) +
        (if (6 : ℕ) ≠ 3 ∧ 13 ∣ r - 1 then 12 else 0)) at h1
      by_cases hd11 : 11 ∣ r - 1
      · exact Or.inl (mod_eq_one_of_dvd_pred_lc hr1 (by decide) hd11)
      · right
        have hd13 : 13 ∣ r - 1 := by
          by_contra hnd
          have hle : (if (3 : ℕ) ≠ 3 ∧ 7 ∣ r - 1 then 6 else 0) +
              (if (5 : ℕ) ≠ 3 ∧ 11 ∣ r - 1 then 10 else 0) +
              (if (6 : ℕ) ≠ 3 ∧ 13 ∣ r - 1 then 12 else 0) = 0 := by
            split_ifs <;> omega
          omega
        exact mod_eq_one_of_dvd_pred_lc hr1 (by decide) hd13

/-! ### Block 5 — Pure `ℕ`/`ℤ` Anti-Spoof & Top-Shell Sharpness Certificate -/

/-- **Leaking Cascade & Top-Shell Anti-Spoof / Sharpness Filter**:
certifies Descartes' spoof (`198585576189`, `¬ Nat.Prime 22021`, `¬ Nat.Perfect`), Voight's
`-127 < 0`, top-shell tripartite residue witnesses (`463 % 77 = 1`, `53 % 13 = 1`), and the exact
prober-discovered top-shell valuation-2 witness `q = 313, r = 181` (`σ 1 (313 ^ 2) = 3 * 181 ^ 2`,
`(313 + 1) / 2 < 181`). -/
theorem leaking_cascade_top_shell_antispoof_filter :
    (IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect 198585576189 ∧ (-127 : ℤ) < 0) ∧
    (Nat.Prime 463 ∧ 463 % 77 = 1) ∧
    (Nat.Prime 53 ∧ 53 % 13 = 1) ∧
    (Nat.Prime 313 ∧ Nat.Prime 181 ∧ (313 + 1) / 2 < 181 ∧
      σ 1 (313 ^ 2) = 3 * 181 ^ 2 ∧ 181 ^ 2 ∣ σ 1 (313 ^ 2)) := by
  have hnot_perf : ¬ Nat.Perfect 198585576189 :=
    monochromatic_core_abc_antispoof_filter.2.2.2.2.2.2.2.2.2.1
  have hp313 : Nat.Prime 313 := by norm_num
  have hσ313 : σ 1 (313 ^ 2) = 3 * 181 ^ 2 := by
    rw [sigma_one_prime_pow hp313]; norm_num [Finset.sum_range_succ]
  refine ⟨⟨descartesSpoof_isSpoofPerfect, rfl, by norm_num, hnot_perf, by decide⟩,
    ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩,
    ⟨hp313, by norm_num, by decide, hσ313, by rw [hσ313]; exact dvd_mul_left _ _⟩⟩

end Strategy.Proofs
