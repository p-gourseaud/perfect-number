module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockCEoGeThreeComplete
public import Strategy.Proofs.LockCEoTwoComplete
public import Strategy.Proofs.LockCPolyVanishingDim3

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCEoOneOmegaThreeB5Complete
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.LockCJointRadical
import Strategy.Proofs.LockCOmegaGeThreeDeep
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.LockCOmegaThreeEoFourAllQ0Complete
import Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2
import Strategy.Proofs.SmallEulerPowerBounds

/-!
# Lock C Dimension-3 Minimal Exceptional Sets (`0 Poly`, `0 Fin 4`), Cyclotomic Cylinders & 4-Term Surfaces

Formalizes the Voie 1 breakthrough in Lean `v4.37.0` + Mathlib `v4.37.0` (zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global `instance` [`IMP-06`], strictly anti-`IMP-12`):

- **Block 0**: Pure-`ℕ` LTE for geometric sums (`odd_prime_geom_sum_factorization_eq_of_mod_eq_one`),
  two-coordinate-fixing `0 Poly` closure (`lock_c_omega_three_two_coords_fixed_closed`), reduced `Eq2`
  arithmetic properties (`mixedEq2_reduced_coord_properties`), sharp `e₀ = 3, ¬ q₂ ∣ g` *abc* engine
  and closure (`e0_three_q2_not_dvd_g_sharp_abc`, `lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed`),
  and Browkin–Brzeziński sharpness counterexample (`fourTermABC_exponent_lt_two_false_browkin_brzezinski`).
- **Block 1**: Complete `0 Poly` closure under `EffectiveABC` alone of all general forced cyclotomic
  cylinders `H^{(a, b)}_{i, j}` (`2 ≤ a, 2 ≤ b, b ≠ 5`), including `b = 7` (**Headline Theorem 1**:
  `lock_c_omega_three_general_cyclotomic_cylinder_closed`).
- **Block 2**: Pure Diophantine `IsMinimalExceptional2`, `IsMinimalExceptional3`,
  `MinimalJointRadicalException2Stmt`, `MinimalJointRadicalException3Stmt`, noncomputable prime
  pigeonhole reduction (`minimalJointRadicalException3_imp_dim2_and_effective_abc`), `Fin 3` Case A
  engine (`e0_two_omega_three_caseA_fin3_engine`, `0 Fin 4`), and complete OPN closure of all minimal
  exceptional families (`mixedEq2_all_minimal_exceptions_closed`).
- **Block 3**: **Headline Theorem 2** (`lock_c_omega_three_complete_zero_poly_of_minimal_exception3`):
  complete `0 Poly`, `0 Fin 4` closure of `P.α = 1 ∧ omega P.index = 3` under
  `MinimalJointRadicalException3Stmt`.
- **Block 4**: Multilinear surfaces (`EffectiveABC` alone), Newton-polytope `FourTermABC` bound,
  4-term quadrics with `coeff 0 ≠ 0` and no hyperplane factor, and pure `ℕ`/`ℤ`/`ℚ` anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Helpers (`_me3`) -/

private theorem m_pos_me3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_me3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_me3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_me3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
  exact odd_of_dvd_odd_me3 hodd hd_dvd_n

private theorem prime_ge3_of_mem_index_me3 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqo : Odd q := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors hq)
  rcases hqo with ⟨k, hk⟩
  have := hqp.two_le
  omega

private theorem prime_mem_m_of_mem_index_me3 {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_me3 P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_me3 P).ne').mp hqm⟩

private theorem q0_mem_index_pf_me3 {n q₀ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    q₀ ∈ P.index.primeFactors := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_m : q₀ ∣ P.m := Nat.dvd_of_mem_primeFactors hq₀
  have hq₀_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hq₀_m (by decide : 2 ≠ 0)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_me3 hodd hq₀_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_pos : 1 ≤ e₀ := (hq₀_p.dvd_iff_one_le_factorization (m_pos_me3 P).ne').mp hq₀_m
  refine Nat.mem_primeFactors.mpr ⟨hq₀_p, ?_, (index_pos_me3 P).ne'⟩
  by_contra hndvd
  have hfs : P.s.factorization q₀ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hs ↦ hndvd (dvd_mul_of_dvd_left hs (P.u ^ 2))
  have hfu : P.u.factorization q₀ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hu ↦
      hndvd (dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) P.s)
  have hfm : P.m.factorization q₀ = P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ := by
    dsimp only [OddPerfectParams.m]
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply]
  have hfv : e₀ = P.v.factorization q₀ := by omega
  have hq₀e_dvd_v : q₀ ^ e₀ ∣ P.v :=
    (hq₀_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr (by omega)
  have hq2e_le_v2 : q₀ ^ (2 * e₀) ≤ P.v ^ 2 := by
    have h1 : q₀ ^ (2 * e₀) ∣ P.v ^ 2 := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hq₀e_dvd_v 2
    exact Nat.le_of_dvd (pow_pos P.hv_pos 2) h1
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime 1] at h
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add, add_comm] using h
  have hσ_lt : σ 1 (q₀ ^ (2 * e₀)) < 2 * q₀ ^ (2 * e₀) := by
    have h1 := geom_sum_lt_two_mul_pow (t := q₀) (by omega) (2 * e₀)
    rwa [← sigma_one_prime_pow hq₀_p] at h1
  have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
    rw [sigma_one_prime_pow hq₀_p]
    exact Finset.sum_pos (fun j _ ↦ pow_pos hq₀_p.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) := Nat.le_of_dvd hσ_pos hp_dvd
  have h2v2_le : 2 * q₀ ^ (2 * e₀) ≤ P.p + 1 := by
    rw [hp1_eq]
    have hs1 : 1 ≤ P.s := P.hs_pos
    calc 2 * q₀ ^ (2 * e₀) ≤ 2 * P.v ^ 2 := Nat.mul_le_mul_left 2 hq2e_le_v2
      _ = 2 * 1 * P.v ^ 2 := by ring
      _ ≤ 2 * P.s * P.v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs1)
  have hne_eq : σ 1 (q₀ ^ (2 * e₀)) ≠ 2 * q₀ ^ (2 * e₀) - 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e₀)
    have hpow_ge : 9 ≤ q₀ ^ (2 * e₀) :=
      le_trans (by decide : 9 ≤ 3 ^ 2) (le_trans (Nat.pow_le_pow_left hq₀_ge3 2)
        (Nat.pow_le_pow_right hq₀_p.pos (by omega)))
    have hmul : (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) < (q₀ - 1) * (2 * q₀ ^ (2 * e₀) - 1) := by
      have h1 : (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) = q₀ * q₀ ^ (2 * e₀) - 1 := by
        rw [← pow_succ']; omega
      have h2 : q₀ * q₀ ^ (2 * e₀) + (q₀ - 1) ≤ (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by
        have : q₀ + 1 ≤ 2 * (q₀ - 1) := by omega
        calc q₀ * q₀ ^ (2 * e₀) + (q₀ - 1)
            ≤ q₀ * q₀ ^ (2 * e₀) + q₀ ^ (2 * e₀) := by
              have : q₀ ≤ q₀ ^ (2 * e₀) := Nat.le_self_pow (by omega) q₀; omega
          _ = (q₀ + 1) * q₀ ^ (2 * e₀) := by ring
          _ ≤ (2 * (q₀ - 1)) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ this
          _ = (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by ring
      have h3 : (q₀ - 1) * (2 * q₀ ^ (2 * e₀) - 1) = (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) - (q₀ - 1) := by
        simpa only [mul_one] using Nat.mul_sub_left_distrib (q₀ - 1) (2 * q₀ ^ (2 * e₀)) 1
      have hle : q₀ - 1 ≤ (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hpos : 1 ≤ q₀ * q₀ ^ (2 * e₀) := Nat.mul_pos hq₀_p.pos (by omega)
      omega
    intro heq; rw [heq] at hmul; exact lt_irrefl _ hmul
  omega

private theorem radical_pos_me3 (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem radical_le_of_prime_dvd_me3 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
        Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem prime_dvd_prod_iff_me3 {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, hr.not_dvd_one, Finset.notMem_empty, false_and, exists_false]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem abc_nat_pow_me3 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_me3 (a * b * c)) hrad
  have hrad_r : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hrad
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by positivity)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg c) hN.ne'
  have hrpow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN_rpos.ne']; push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, hrpow] at hpow
  exact hpow

private theorem third_idx_fin3_me3 {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ x : Fin 3, x = i ∨ x = j ∨ x = k := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨2, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact ⟨1, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact ⟨2, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact absurd rfl hij
  · exact ⟨0, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact ⟨1, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact ⟨0, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact absurd rfl hij

private theorem pow_lt_sigma_me3 {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hs : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_lt_two_mul_pow_me3 {q k : ℕ} (hq : q.Prime) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have h1 := geom_sum_lt_two_mul_pow (t := q) hq.two_le k
  rwa [← sigma_one_prime_pow hq] at h1

private theorem sigma_prime_pow_mod_self_me3 {q k : ℕ} (hq : q.Prime) :
    σ 1 (q ^ k) % q = 1 := by
  have h1 : σ 1 (q ^ k) = 1 + q * ∑ i ∈ Finset.range k, q ^ i := by
    rw [sigma_one_prime_pow hq, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ pow_succ' q i
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.one_lt]

private theorem dvd_index_avoid_prime_factor_me3 {n p₁ p₂ p₃ x : ℕ}
    (P : OddPerfectParams n) (hpf : P.index.primeFactors = {p₁, p₂, p₃})
    (h12 : p₁ ≠ p₂) (hx_pos : 0 < x) (hx_dvd : x ∣ P.index) (hndvd : ¬ p₃ ∣ x) :
    x = p₁ ^ x.factorization p₁ * p₂ ^ x.factorization p₂ ∧
      x.factorization p₁ ≤ 2 * P.m.factorization p₁ ∧
      x.factorization p₂ ≤ 2 * P.m.factorization p₂ := by
  have hd_pos : 0 < P.index := index_pos_me3 P
  have hm_pos : 0 < P.m := m_pos_me3 P
  have hx_dvd_m2 : x ∣ P.m ^ 2 := dvd_trans hx_dvd
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hsub : x.primeFactors ⊆ ({p₁, p₂} : Finset ℕ) := by
    intro r hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
        dvd_trans (Nat.dvd_of_mem_primeFactors hr) hx_dvd, hd_pos.ne'⟩
    rw [hpf] at hr_d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d ⊢
    rcases hr_d with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Nat.dvd_of_mem_primeFactors hr) hndvd
  have hprod : x = p₁ ^ x.factorization p₁ * p₂ ^ x.factorization p₂ := by
    have hself := Nat.prod_factorization_pow_eq_self hx_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hself
    conv_lhs => rw [← hself]
    rw [Finset.prod_subset hsub]
    · rw [Finset.prod_pair h12]
    · intro r _ hr_not
      have h0 : x.factorization r = 0 := by
        by_contra hne
        exact hr_not (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hne)
      rw [h0, pow_zero]
  have hfac_le : ∀ r, x.factorization r ≤ 2 * P.m.factorization r := fun r ↦ by
    have h1 := (Nat.factorization_le_iff_dvd hx_pos.ne' (pow_ne_zero 2 hm_pos.ne')).mpr hx_dvd_m2 r
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at h1
    exact h1
  exact ⟨hprod, hfac_le p₁, hfac_le p₂⟩

private theorem pow2_pow4_le_me3 {a b : ℕ} (h : a ≤ b) : 2 ^ (4 ^ a) ≤ 2 ^ (4 ^ b) :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

private theorem sigma_other_dvd_index_me3 {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq : q ∈ P.m.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have heq : q₀ = q₀' := hrest.1 q₀ hq₀ hp_dvd
  rw [← heq] at hrest
  exact hrest.2.2.2.1 q hq hne

/-- Generic *abc* bound for `∑_{s < a} q ^ s = c * r ^ k` (`3 ≤ a`, `1 ≤ c ≤ M`, `3 ≤ k`) at `ε = 1 / 24`:
uniformly gives `(q : ℝ) ^ 16 < K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75`. -/
private theorem geom_sum_eq_c_mul_prime_pow_ge3_abc_me3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r a c k M : ℕ} (hq : q.Prime) (hr : r.Prime) (ha3 : 3 ≤ a)
    (hc : 1 ≤ c) (hcM : c ≤ M) (hk3 : 3 ≤ k)
    (heq : ∑ s ∈ Finset.range a, q ^ s = c * r ^ k) :
    (q : ℝ) ^ 16 < K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hsum : 1 + (q - 1) * (c * r ^ k) = q ^ a := by
    rw [← heq]; exact one_add_pred_mul_geom_sum_range hq.one_le a
  have hB_pos : 0 < (q - 1) * (c * r ^ k) := Nat.mul_pos (by omega) (Nat.mul_pos hc (pow_pos hr.pos k))
  have hR_pos : 0 < c * r * (q - 1) * q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc hr.pos) (by omega)) hq.pos
  have hrad_le : radical (1 * ((q - 1) * (c * r ^ k)) * q ^ a) ≤ c * r * (q - 1) * q := by
    refine radical_le_of_prime_dvd_me3 hR_pos fun p hp hpd ↦ ?_
    rw [one_mul] at hpd
    rcases hp.dvd_mul.mp hpd with h1 | hqa
    · rcases hp.dvd_mul.mp h1 with hqm1 | hcrk
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqm1 _) q
      · rcases hp.dvd_mul.mp hcrk with hpc | hprk
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc r) _) q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hprk) c) _) q
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hqa) _
  have hr3_lt : r ^ 3 < 2 * q ^ (a - 1) := by
    have h1 : r ^ 3 ≤ c * r ^ k :=
      le_trans (Nat.pow_le_pow_right hr.pos hk3) (Nat.le_mul_of_pos_left _ hc)
    have h2 : ∑ s ∈ Finset.range a, q ^ s < 2 * q ^ (a - 1) := by
      simpa only [show (a - 1) + 1 = a by omega] using geom_sum_lt_two_mul_pow hq2 (a - 1)
    omega
  have hR3_lt : (c * r * (q - 1) * q) ^ 3 < 2 * M ^ 3 * q ^ (a + 5) := by
    have h1 : c ^ 3 * r ^ 3 < M ^ 3 * (2 * q ^ (a - 1)) :=
      Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hcM 3) hr3_lt (pow_pos (by omega : 0 < M) 3)
    have h2 : (q - 1) ^ 3 * q ^ 3 ≤ q ^ 6 := by
      have : (q - 1) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (Nat.sub_le q 1) 3
      calc (q - 1) ^ 3 * q ^ 3 ≤ q ^ 3 * q ^ 3 := Nat.mul_le_mul_right _ this
        _ = q ^ 6 := by ring
    calc (c * r * (q - 1) * q) ^ 3 = (c ^ 3 * r ^ 3) * ((q - 1) ^ 3 * q ^ 3) := by ring
      _ < (M ^ 3 * (2 * q ^ (a - 1))) * q ^ 6 :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (pow_pos hq.pos 6)
      _ = 2 * M ^ 3 * (q ^ (a - 1) * q ^ 6) := by ring
      _ = 2 * M ^ 3 * q ^ (a + 5) := by rw [← pow_add, show (a - 1) + 6 = a + 5 by omega]
  have habc := abc_nat_pow_me3 K hABC 24 Nat.one_pos hB_pos hsum (Nat.coprime_one_left _) hrad_le (by decide)
  rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at habc
  have hcube := pow_lt_pow_left₀ habc (by positivity) (by decide : 3 ≠ 0)
  have hR3_r : ((c * r * (q - 1) * q : ℕ) : ℝ) ^ 3 < 2 * (M : ℝ) ^ 3 * (q : ℝ) ^ (a + 5) := by
    exact_mod_cast hR3_lt
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq.one_le
  have hcomb : (q : ℝ) ^ (47 * a - 125) * (q : ℝ) ^ (25 * (a + 5)) <
      (K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75) * (q : ℝ) ^ (25 * (a + 5)) := by
    have hL : (q : ℝ) ^ (47 * a - 125) * (q : ℝ) ^ (25 * (a + 5)) = (((q ^ a : ℕ) : ℝ) ^ 24) ^ 3 := by
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
      exact congrArg ((q : ℝ) ^ ·) (by omega)
    rw [hL]
    calc (((q ^ a : ℕ) : ℝ) ^ 24) ^ 3
        < (K (1 / 24) ^ 24 * ((c * r * (q - 1) * q : ℕ) : ℝ) ^ 25) ^ 3 := hcube
      _ = K (1 / 24) ^ 72 * (((c * r * (q - 1) * q : ℕ) : ℝ) ^ 3) ^ 25 := by ring
      _ < K (1 / 24) ^ 72 * (2 * (M : ℝ) ^ 3 * (q : ℝ) ^ (a + 5)) ^ 25 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR3_r (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75) * (q : ℝ) ^ (25 * (a + 5)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have hgap := lt_of_mul_lt_mul_right hcomb (by positivity)
  exact lt_of_le_of_lt (pow_le_pow_right₀ hq_ge1 (by omega : 16 ≤ 47 * a - 125)) hgap

/-- Generic *abc* bound for `∑_{s < a} q ^ s = c * r ^ k` (`5 ≤ a`, `1 ≤ c ≤ M`, `2 ≤ k`) at `ε = 1 / 12`:
uniformly gives `(q ^ a : ℝ) ^ 3 < K (1 / 12) ^ 24 * 2 ^ 13 * (M : ℝ) ^ 26` (and hence bounds `q ^ a`). -/
private theorem geom_sum_eq_c_mul_prime_pow_ge2_a_ge5_abc_me3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r a c k M : ℕ} (hq : q.Prime) (hr : r.Prime) (ha5 : 5 ≤ a)
    (hc : 1 ≤ c) (hcM : c ≤ M) (hk2 : 2 ≤ k)
    (heq : ∑ s ∈ Finset.range a, q ^ s = c * r ^ k) :
    ((q ^ a : ℕ) : ℝ) ^ 2 < K (1 / 12) ^ 24 * 2 ^ 13 * (M : ℝ) ^ 26 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hsum : 1 + (q - 1) * (c * r ^ k) = q ^ a := by
    rw [← heq]; exact one_add_pred_mul_geom_sum_range hq.one_le a
  have hB_pos : 0 < (q - 1) * (c * r ^ k) := Nat.mul_pos (by omega) (Nat.mul_pos hc (pow_pos hr.pos k))
  have hR_pos : 0 < c * r * (q - 1) * q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc hr.pos) (by omega)) hq.pos
  have hrad_le : radical (1 * ((q - 1) * (c * r ^ k)) * q ^ a) ≤ c * r * (q - 1) * q := by
    refine radical_le_of_prime_dvd_me3 hR_pos fun p hp hpd ↦ ?_
    rw [one_mul] at hpd
    rcases hp.dvd_mul.mp hpd with h1 | hqa
    · rcases hp.dvd_mul.mp h1 with hqm1 | hcrk
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqm1 _) q
      · rcases hp.dvd_mul.mp hcrk with hpc | hprk
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc r) _) q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hprk) c) _) q
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hqa) _
  have hr2_lt : r ^ 2 < 2 * q ^ (a - 1) := by
    have h1 : r ^ 2 ≤ c * r ^ k :=
      le_trans (Nat.pow_le_pow_right hr.pos hk2) (Nat.le_mul_of_pos_left _ hc)
    have h2 : ∑ s ∈ Finset.range a, q ^ s < 2 * q ^ (a - 1) := by
      simpa only [show (a - 1) + 1 = a by omega] using geom_sum_lt_two_mul_pow hq2 (a - 1)
    omega
  have hR2_lt : (c * r * (q - 1) * q) ^ 2 < 2 * M ^ 2 * q ^ (a + 3) := by
    have h1 : c ^ 2 * r ^ 2 < M ^ 2 * (2 * q ^ (a - 1)) :=
      Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hcM 2) hr2_lt (pow_pos (by omega : 0 < M) 2)
    have h2 : (q - 1) ^ 2 * q ^ 2 ≤ q ^ 4 := by
      have : (q - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.sub_le q 1) 2
      calc (q - 1) ^ 2 * q ^ 2 ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ this
        _ = q ^ 4 := by ring
    calc (c * r * (q - 1) * q) ^ 2 = (c ^ 2 * r ^ 2) * ((q - 1) ^ 2 * q ^ 2) := by ring
      _ < (M ^ 2 * (2 * q ^ (a - 1))) * q ^ 4 :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (pow_pos hq.pos 4)
      _ = 2 * M ^ 2 * (q ^ (a - 1) * q ^ 4) := by ring
      _ = 2 * M ^ 2 * q ^ (a + 3) := by rw [← pow_add, show (a - 1) + 4 = a + 3 by omega]
  have habc := abc_nat_pow_me3 K hABC 12 Nat.one_pos hB_pos hsum (Nat.coprime_one_left _) hrad_le (by decide)
  rw [show ((12 : ℕ) : ℝ) = 12 by norm_num] at habc
  have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
  have hR2_r : ((c * r * (q - 1) * q : ℕ) : ℝ) ^ 2 < 2 * (M : ℝ) ^ 2 * (q : ℝ) ^ (a + 3) := by
    exact_mod_cast hR2_lt
  have hK_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq.one_le
  have hcomb : (q : ℝ) ^ (11 * a - 39) * (q : ℝ) ^ (13 * (a + 3)) <
      (K (1 / 12) ^ 24 * 2 ^ 13 * (M : ℝ) ^ 26) * (q : ℝ) ^ (13 * (a + 3)) := by
    have hL : (q : ℝ) ^ (11 * a - 39) * (q : ℝ) ^ (13 * (a + 3)) = (((q ^ a : ℕ) : ℝ) ^ 12) ^ 2 := by
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
      exact congrArg ((q : ℝ) ^ ·) (by omega)
    rw [hL]
    calc (((q ^ a : ℕ) : ℝ) ^ 12) ^ 2
        < (K (1 / 12) ^ 12 * ((c * r * (q - 1) * q : ℕ) : ℝ) ^ 13) ^ 2 := hsq
      _ = K (1 / 12) ^ 24 * (((c * r * (q - 1) * q : ℕ) : ℝ) ^ 2) ^ 13 := by ring
      _ < K (1 / 12) ^ 24 * (2 * (M : ℝ) ^ 2 * (q : ℝ) ^ (a + 3)) ^ 13 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR2_r (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 12) ^ 24 * 2 ^ 13 * (M : ℝ) ^ 26) * (q : ℝ) ^ (13 * (a + 3)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have hgap := lt_of_mul_lt_mul_right hcomb (by positivity)
  have h2a_le : 2 * a ≤ 11 * a - 39 := by omega
  have hL2 : ((q ^ a : ℕ) : ℝ) ^ 2 ≤ (q : ℝ) ^ (11 * a - 39) := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ hq_ge1 h2a_le
  exact lt_of_le_of_lt hL2 hgap

private theorem two_pow_rpow_gt_eventually_me3 {δ M : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → M < ((2 ^ m : ℕ) : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  set N : ℕ := max N₀ 1
  have hN_pos : 0 < N := by omega
  have h1N_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN_rpos]
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (M' ^ N)
  refine ⟨max m₁ 3, le_max_right _ _, fun m hm ↦ ?_⟩
  have hm_ge_m1 : m₁ ≤ m := le_trans (le_max_left m₁ 3) hm
  have h2m_ge1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow m 2 (by decide)
  have h2m_gt_MN : M' ^ N < ((2 ^ m : ℕ) : ℝ) := by
    have hm_lt : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hm1_le : (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_m1
    linarith
  have hM'_lt : M' < ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
    refine lt_of_pow_lt_pow_left₀ N (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
    rw [← Real.rpow_natCast (((2 ^ m : ℕ) : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hcancel : (1 : ℝ) / (N : ℝ) * (N : ℕ) = 1 := by
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [hN_ne]
    rw [hcancel, Real.rpow_one]
    exact h2m_gt_MN
  have hmono : ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) ≤ ((2 ^ m : ℕ) : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le h2m_ge1 h1N_lt.le
  exact lt_of_le_of_lt (le_max_left M 1) (lt_of_lt_of_le hM'_lt hmono)

/-! ### Block 0 — Pure-`ℕ` LTE, Two-Coords Fixed, Reduced `Eq2`, `e₀ = 3, ¬ q₂ ∣ g` Engine & Browkin–Brzeziński -/

private theorem geom_sum_mul_split_me3 (x a b : ℕ) :
    ∑ s ∈ Finset.range (a * b), x ^ s =
      (∑ j ∈ Finset.range b, (x ^ a) ^ j) * ∑ r ∈ Finset.range a, x ^ r := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, add_mul, ih]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add, ← pow_mul]

private theorem geom_sum_odd_prime_factorization_one_me3 {p x : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hx : x ≡ 1 [MOD p]) :
    (∑ r ∈ Finset.range p, x ^ r).factorization p = 1 := by
  have hx_ge1 : 1 ≤ x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0] at hx
    have h1 : 0 = 1 % p := hx
    rw [Nat.mod_eq_of_lt hp.one_lt] at h1
    omega
  have hp_dvd_sub : p ∣ x - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 := hx
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h1
    have hdm : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
    have hsub : x - 1 = p * (x / p) := by omega
    rw [hsub, Nat.mul_mod_right]
  rcases hp_dvd_sub with ⟨k, hk⟩
  have hx_eq : x = 1 + p * k := by omega
  have hpow_mod : ∀ r : ℕ, x ^ r ≡ 1 + r * p * k [MOD p ^ 2] := by
    intro r
    induction r with
    | zero => simp [Nat.ModEq]
    | succ r ih =>
      have hmul := ih.mul_right (1 + p * k)
      have hexp : (1 + r * p * k) * (1 + p * k) =
          (1 + (r + 1) * p * k) + p ^ 2 * (r * k ^ 2) := by ring
      rw [hexp] at hmul
      have htrans : x ^ r * (1 + p * k) ≡ 1 + (r + 1) * p * k [MOD p ^ 2] :=
        hmul.trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
      rw [pow_succ x r]
      conv_lhs => arg 2; rw [hx_eq]
      exact htrans
  have hsum_mod : ∑ r ∈ Finset.range p, x ^ r ≡
      ∑ r ∈ Finset.range p, (1 + r * p * k) [MOD p ^ 2] := by
    clear hx_ge1 hx_eq hk hx
    suffices ∀ n : ℕ, ∑ r ∈ Finset.range n, x ^ r ≡
        ∑ r ∈ Finset.range n, (1 + r * p * k) [MOD p ^ 2] from this p
    intro n
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add (hpow_mod n)
  have hlin_sum : ∑ r ∈ Finset.range p, (1 + r * p * k) =
      p + p * k * ∑ r ∈ Finset.range p, r := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have htri : 2 * ∑ r ∈ Finset.range p, r = p * (p - 1) := by
    have h := Finset.sum_range_id_mul_two p
    rw [mul_comm] at h
    exact h
  have hp_odd : Odd p := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  have h2_dvd_pm1 : 2 ∣ p - 1 := by
    rcases hp_odd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  rcases h2_dvd_pm1 with ⟨t, ht⟩
  have hsum_id_eq : ∑ r ∈ Finset.range p, r = p * t := by
    rw [ht] at htri
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [htri]; ring)
  rw [hsum_id_eq] at hlin_sum
  have hmod_p : ∑ r ∈ Finset.range p, x ^ r ≡ p [MOD p ^ 2] := by
    refine hsum_mod.trans ?_
    rw [hlin_sum, show p + p * k * (p * t) = p + p ^ 2 * (k * t) by ring]
    rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  have hp_lt_p2 : p < p ^ 2 := by
    rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  have hrem : (∑ r ∈ Finset.range p, x ^ r) % p ^ 2 = p := by
    rw [Nat.ModEq] at hmod_p
    rw [hmod_p, Nat.mod_eq_of_lt hp_lt_p2]
  have hS_pos : 0 < ∑ r ∈ Finset.range p, x ^ r :=
    Finset.sum_pos (fun r _ ↦ pow_pos (by omega) r) ⟨0, Finset.mem_range.mpr hp.pos⟩
  have hp_dvd_S : p ∣ ∑ r ∈ Finset.range p, x ^ r := by
    have hdm : ∑ r ∈ Finset.range p, x ^ r =
        p ^ 2 * ((∑ r ∈ Finset.range p, x ^ r) / p ^ 2) + p := by
      conv_lhs => rw [← Nat.div_add_mod (∑ r ∈ Finset.range p, x ^ r) (p ^ 2), hrem]
    rw [hdm, sq]
    exact ⟨p * ((∑ r ∈ Finset.range p, x ^ r) / p ^ 2) + 1, by ring⟩
  have hp2_ndvd_S : ¬ p ^ 2 ∣ ∑ r ∈ Finset.range p, x ^ r := by
    intro hd
    have hz := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [hrem] at hz
    omega
  have hge1 : 1 ≤ (∑ r ∈ Finset.range p, x ^ r).factorization p :=
    (hp.dvd_iff_one_le_factorization hS_pos.ne').mp hp_dvd_S
  have hlt2 : ¬ 2 ≤ (∑ r ∈ Finset.range p, x ^ r).factorization p := fun h2 ↦
    hp2_ndvd_S ((hp.pow_dvd_iff_le_factorization hS_pos.ne').mpr h2)
  omega

/-- **[Block 0 — Thm 1: Pure-`ℕ` LTE for Geometric Sums]**:
For any odd prime `p ≥ 3`, `x ≡ 1 [MOD p]`, and `1 ≤ b`, the `p`-adic valuation of
`∑_{s < b} x^s` equals `b.factorization p`, and in particular `p ^ (∑_{s < b} x^s).factorization p ∣ b`. -/
theorem odd_prime_geom_sum_factorization_eq_of_mod_eq_one
    {p x b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hx : x ≡ 1 [MOD p]) (hb : 1 ≤ b) :
    (∑ s ∈ Finset.range b, x ^ s).factorization p = b.factorization p ∧
    p ^ (∑ s ∈ Finset.range b, x ^ s).factorization p ∣ b := by
  have heq : ∀ n : ℕ, 1 ≤ n → ∀ y : ℕ, y ≡ 1 [MOD p] →
      (∑ s ∈ Finset.range n, y ^ s).factorization p = n.factorization p := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn y hy
      by_cases hpdvd : p ∣ n
      · rcases hpdvd with ⟨b', rfl⟩
        have hb'_pos : 1 ≤ b' := by
          by_contra h0; have : b' = 0 := by omega
          rw [this, mul_zero] at hn; omega
        have hb'_lt : b' < p * b' := lt_mul_of_one_lt_left (by omega) hp.one_lt
        rw [geom_sum_mul_split_me3 y p b']
        have hy_pos : 1 ≤ y := by
          by_contra h0; have hy0 : y = 0 := by omega
          rw [hy0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at hy
          omega
        have hS1_pos : 0 < ∑ j ∈ Finset.range b', (y ^ p) ^ j :=
          Finset.sum_pos (fun j _ ↦ pow_pos (pow_pos (by omega) p) j)
            ⟨0, Finset.mem_range.mpr (by omega)⟩
        have hS2_pos : 0 < ∑ r ∈ Finset.range p, y ^ r :=
          Finset.sum_pos (fun r _ ↦ pow_pos (by omega) r) ⟨0, Finset.mem_range.mpr hp.pos⟩
        rw [Nat.factorization_mul hS1_pos.ne' hS2_pos.ne', add_apply,
          Nat.factorization_mul hp.ne_zero (by omega : b' ≠ 0), add_apply,
          hp.factorization_self]
        have hyp : y ^ p ≡ 1 [MOD p] := by simpa only [one_pow] using hy.pow p
        rw [ih b' hb'_lt hb'_pos (y ^ p) hyp, geom_sum_odd_prime_factorization_one_me3 hp hp3 hy,
          add_comm]
      · have hS_mod : ∑ s ∈ Finset.range n, y ^ s ≡ n [MOD p] := by
          have h1 : ∀ m : ℕ, ∑ s ∈ Finset.range m, y ^ s ≡ m [MOD p] := by
            intro m
            induction m with
            | zero => simp [Nat.ModEq]
            | succ m ihm =>
              rw [Finset.sum_range_succ]
              exact ihm.add (by simpa only [one_pow] using hy.pow m)
          exact h1 n
        have hndvd_S : ¬ p ∣ ∑ s ∈ Finset.range n, y ^ s := by
          intro hd
          apply hpdvd
          rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
          rw [Nat.ModEq] at hS_mod
          rw [← hS_mod, hd]
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd_S,
          Nat.factorization_eq_zero_of_not_dvd hpdvd]
  have hval := heq b hb x hx
  exact ⟨hval, hval ▸ Nat.ordProj_dvd b p⟩

/-- **[Block 0 — Thm 2: Two-Coordinate-Fixing `0 Poly` Closure (ALL `e₀ ≥ 1`)]**:
Under `EffectiveABCConjectureStmt K` alone (`0 Poly`), fixing ANY two distinct coordinates
`q i₁ ^ (2 * e i₁ + 1) ≤ M` and `q i₂ ^ (2 * e i₂ + 1) ≤ M` (`i₁ ≠ i₂`) in `P.α = 1 ∧ ω(d) = 3`
explicitly bounds `n < B` for ALL `e₀ ≥ 1` (including `e₀ = 2` via `T17-B`). -/
theorem lock_c_omega_three_two_coords_fixed_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (M : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q : Fin 3 → ℕ),
        Function.Injective q →
        (∀ i, q i ∈ P.index.primeFactors) →
        P.index.primeFactors = {q 0, q 1, q 2} →
        ∀ (i₁ i₂ : Fin 3), i₁ ≠ i₂ →
          q i₁ ^ (2 * P.m.factorization (q i₁) + 1) ≤ M →
          q i₂ ^ (2 * P.m.factorization (q i₂) + 1) ≤ M →
          n < B := by
  obtain ⟨B₁, hB₁⟩ := lock_c_omega_three_coord_fixed_elim_part1 K hABC M
  refine ⟨max B₁ (2 ^ (4 ^ (4 * M + 6))),
    fun n hodd hperf P hα1 q hq_inj hq_mem hpf i₁ i₂ h12 hfix1 hfix2 ↦ ?_⟩
  obtain ⟨q₀, hq₀_m, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_me3 hodd P hα1 hq₀_m hp_dvd
  have hex_i0 : ∃ i₀ : Fin 3, q i₀ = q₀ := by
    rw [hpf] at hq₀_d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq₀_d
    rcases hq₀_d with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  obtain ⟨i₀, hi₀_eq⟩ := hex_i0
  have hp_dvd' : P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))) := by rwa [hi₀_eq]
  by_cases h01 : i₀ = i₁
  · exact lt_of_lt_of_le
      (hB₁ n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i₁ hp_dvd' hfix1 (Or.inr h01.symm))
      (le_max_left _ _)
  · by_cases h02 : i₀ = i₂
    · exact lt_of_lt_of_le
        (hB₁ n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i₂ hp_dvd' hfix2 (Or.inr h02.symm))
        (le_max_left _ _)
    · by_cases he2 : P.m.factorization (q i₀) ≠ 2
      · exact lt_of_lt_of_le
          (hB₁ n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i₁ hp_dvd' hfix1 (Or.inl he2))
          (le_max_left _ _)
      · have he0_eq2 : P.m.factorization (q i₀) = 2 := by omega
        obtain ⟨k, hki1, hki2, hall⟩ := third_idx_fin3_me3 h12
        have hi0_eq_k : i₀ = k := by
          rcases hall i₀ with rfl | rfl | rfl
          · exact absurd rfl h01
          · exact absurd rfl h02
          · rfl
        have hpf_set : P.index.primeFactors = {q i₁, q i₂, q i₀} := by
          ext r; rw [hpf, hi0_eq_k]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · rcases hall 0 with h | h | h <;> [left; (right; left); (right; right)] <;> rw [h]
            · rcases hall 1 with h | h | h <;> [left; (right; left); (right; right)] <;> rw [h]
            · rcases hall 2 with h | h | h <;> [left; (right; left); (right; right)] <;> rw [h]
          · rintro (rfl | rfl | rfl)
            · fin_cases i₁ <;> simp
            · fin_cases i₂ <;> simp
            · fin_cases k <;> simp
        have he_le_M : ∀ i : Fin 3, q i ^ (2 * P.m.factorization (q i) + 1) ≤ M →
            P.m.factorization (q i) ≤ M := fun i hle ↦ by
          have h2 : 2 ≤ q i := (Nat.prime_of_mem_primeFactors (hq_mem i)).two_le
          have hlt : 2 * P.m.factorization (q i) + 1 < 2 ^ (2 * P.m.factorization (q i) + 1) :=
            Nat.lt_two_pow_self
          have hpow : 2 ^ (2 * P.m.factorization (q i) + 1) ≤
              q i ^ (2 * P.m.factorization (q i) + 1) := Nat.pow_le_pow_left h2 _
          omega
        have he1_le : P.m.factorization (q i₁) ≤ M := he_le_M i₁ hfix1
        have he2_le : P.m.factorization (q i₂) ≤ M := he_le_M i₂ hfix2
        have hne12 : q i₁ ≠ q i₂ := fun h ↦ h12 (hq_inj h)
        have hne10 : q i₁ ≠ q i₀ := fun h ↦ h01 (hq_inj h).symm
        have hne20 : q i₂ ≠ q i₀ := fun h ↦ h02 (hq_inj h).symm
        have hsum_e : ∑ r ∈ P.index.primeFactors, P.m.factorization r =
            P.m.factorization (q i₁) + P.m.factorization (q i₂) + P.m.factorization (q i₀) := by
          rw [hpf_set, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · ring
          · simp [hne20]
          · simp [hne12, hne10]
        have ht17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
        have hΩ_le : bigOmega P.index ≤ 4 * M + 4 := by
          have h := ht17.2.1; rw [hsum_e, he0_eq2] at h; omega
        have hn_lt : n < 2 ^ (4 ^ (4 * M + 6)) :=
          lt_of_lt_of_le ht17.2.2 (pow2_pow4_le_me3 (by omega))
        exact lt_of_lt_of_le hn_lt (le_max_right _ _)

/-- **[Block 0 — Thm 3: Reduced `Eq2` Arithmetic Properties]**:
For any OPN with `P.α = 1`, `q₀ ∈ P.m.primeFactors`, and `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`, letting
`A₀ := g * (q₀ - 1) - 1`, `B₀ := q₀ ^ (2 * e₀ + 1)`, `C₀ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2`,
`G := Nat.gcd A₀ B₀`, and `(A₀', B₀', C₀') := (A₀ / G, B₀ / G, C₀ / G)`:
1. `0 < A₀' ∧ 0 < B₀' ∧ 0 < C₀' ∧ A₀' + B₀' = C₀'`;
2. `Nat.Coprime A₀' B₀' ∧ Nat.Coprime A₀' C₀' ∧ Nat.Coprime B₀' C₀'`;
3. `Odd A₀' ∧ Odd B₀'`;
4. `4 ∣ C₀'`;
5. `4 * A₀' < C₀'`;
6. `G ∣ P.s * P.v ^ 2`;
7. `q₀ ^ 2 ∣ B₀'`;
8. `(q₀ - 1 ∣ A₀' + 1) ∧ (A₀' = 1 → q₀ = 3)`;
9. `∀ M : ℕ, C₀' ≤ M → q₀ ^ (2 * e₀ + 1) < M ^ 2`. -/
theorem mixedEq2_reduced_coord_properties
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    let A₀ := g * (q₀ - 1) - 1
    let B₀ := q₀ ^ (2 * e₀ + 1)
    let C₀ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
    let G := Nat.gcd A₀ B₀
    let A₀' := A₀ / G
    let B₀' := B₀ / G
    let C₀' := C₀ / G
    (0 < A₀' ∧ 0 < B₀' ∧ 0 < C₀' ∧ A₀' + B₀' = C₀') ∧
    (Nat.Coprime A₀' B₀' ∧ Nat.Coprime A₀' C₀' ∧ Nat.Coprime B₀' C₀') ∧
    (Odd A₀' ∧ Odd B₀') ∧
    (4 ∣ C₀') ∧
    (4 * A₀' < C₀') ∧
    (G ∣ P.s * P.v ^ 2) ∧
    (q₀ ^ 2 ∣ B₀') ∧
    ((q₀ - 1 ∣ A₀' + 1) ∧ (A₀' = 1 → q₀ = 3)) ∧
    (∀ M : ℕ, C₀' ≤ M → q₀ ^ (2 * e₀ + 1) < M ^ 2) := by
  intro e₀ g A₀ B₀ C₀ G A₀' B₀' C₀'
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_me3 hodd P hα1 hq₀ hp_dvd
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors hq₀_d)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have hA₀_pos : 1 ≤ A₀ := hstruct.2.2.2.2.2.2.2.2.1
  have habc_eq : A₀ + B₀ = C₀ := hstruct.2.2.2.2.2.2.2.2.2.1
  have hB₀_pos : 0 < B₀ := pow_pos hq₀_p.pos _
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀ hA₀_pos
  have hG_dvd_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀
  have hG_dvd_B : G ∣ B₀ := Nat.gcd_dvd_right A₀ B₀
  have hG_dvd_C : G ∣ C₀ := by rw [← habc_eq]; exact dvd_add hG_dvd_A hG_dvd_B
  have hA_eq : G * A₀' = A₀ := Nat.mul_div_cancel' hG_dvd_A
  have hB_eq : G * B₀' = B₀ := Nat.mul_div_cancel' hG_dvd_B
  have hC_eq : G * C₀' = C₀ := Nat.mul_div_cancel' hG_dvd_C
  have hA'_pos : 0 < A₀' := Nat.div_pos (Nat.le_of_dvd hA₀_pos hG_dvd_A) hG_pos
  have hB'_pos : 0 < B₀' := Nat.div_pos (Nat.le_of_dvd hB₀_pos hG_dvd_B) hG_pos
  have hsum' : A₀' + B₀' = C₀' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact habc_eq)
  have hC'_pos : 0 < C₀' := by omega
  have hcop_AB : Nat.Coprime A₀' B₀' := Nat.coprime_div_gcd_div_gcd hG_pos
  have hcop_AC : Nat.Coprime A₀' C₀' := by rw [← hsum']; exact Nat.coprime_self_add_right.mpr hcop_AB
  have hcop_BC : Nat.Coprime B₀' C₀' := by
    rw [← hsum', add_comm]; exact Nat.coprime_self_add_right.mpr hcop_AB.symm
  have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hA₀_odd : Odd A₀ := by
    rcases h2_dvd_qm1 with ⟨t, ht⟩
    have ht_pos : 1 ≤ t := by omega
    have hgt : 1 ≤ g * t := Nat.mul_pos hg_pos ht_pos
    refine ⟨g * t - 1, ?_⟩
    dsimp only [A₀]; rw [ht]
    have hmul2 : g * (2 * t) = 2 * (g * t) := by ring
    omega
  have hB₀_odd : Odd B₀ := hq₀_odd.pow
  have hA'_odd : Odd A₀' := odd_of_dvd_odd_me3 hA₀_odd ⟨G, by rw [mul_comm]; exact hA_eq.symm⟩
  have hB'_odd : Odd B₀' := odd_of_dvd_odd_me3 hB₀_odd ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
  have hG_odd : Odd G := odd_of_dvd_odd_me3 hB₀_odd hG_dvd_B
  have h4_dvd_C₀ : 4 ∣ C₀ := by
    rcases h2_dvd_qm1 with ⟨t, ht⟩
    exact ⟨g * t * P.s * P.v ^ 2, by dsimp only [C₀]; rw [ht]; ring⟩
  have h4_dvd_C' : 4 ∣ C₀' := by
    have hcop4G : Nat.Coprime 4 G := by
      have h2_cop : Nat.Coprime 2 G :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
          (Nat.not_even_iff_odd.mpr hG_odd) (even_iff_two_dvd.mpr h2)
      exact by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using h2_cop.pow_left 2
    exact hcop4G.dvd_of_dvd_mul_left (hC_eq.symm ▸ h4_dvd_C₀)
  have h4A'_lt_C' : 4 * A₀' < C₀' := by
    have h3A_lt_B : 3 * A₀ < B₀ := by
      have h1 : A₀ < g * q₀ := by
        have : g * (q₀ - 1) ≤ g * q₀ := Nat.mul_le_mul_left g (Nat.sub_le q₀ 1)
        dsimp only [A₀]; omega
      calc 3 * A₀ < 3 * (g * q₀) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = (3 * g) * q₀ := by ring
        _ < q₀ ^ (2 * e₀) * q₀ := Nat.mul_lt_mul_of_pos_right h3g_lt hq₀_p.pos
        _ = B₀ := (pow_succ q₀ (2 * e₀)).symm
    have h4A_lt_C : 4 * A₀ < C₀ := by omega
    have hmul : G * (4 * A₀') < G * C₀' := by
      rw [show G * (4 * A₀') = 4 * (G * A₀') by ring, hA_eq, hC_eq]; exact h4A_lt_C
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- `G = q₀ ^ k` for some `k`, coprime to `2 * g * (q₀ - 1)`, so `G ∣ P.s * P.v ^ 2`.
  obtain ⟨k, _, hG_pow⟩ := (Nat.dvd_prime_pow hq₀_p).mp hG_dvd_B
  have hG_dvd_sv2 : G ∣ P.s * P.v ^ 2 := by
    have hcop_q0_2 : Nat.Coprime q₀ 2 :=
      hq₀_p.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
    have hcop_q0_qm1 : Nat.Coprime q₀ (q₀ - 1) :=
      hq₀_p.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
    have hcop_G_pref : Nat.Coprime G (2 * g * (q₀ - 1)) := by
      rw [hG_pow]
      exact ((hcop_q0_2.mul_right hcop_g_q₀.symm).mul_right hcop_q0_qm1).pow_left k
    have hG_dvd_prod : G ∣ (2 * g * (q₀ - 1)) * (P.s * P.v ^ 2) := by
      simpa only [C₀, mul_assoc] using hG_dvd_C
    exact hcop_G_pref.dvd_of_dvd_mul_left hG_dvd_prod
  -- `v_{q₀}(G) ≤ v_{q₀}(P.s * P.v ^ 2) ≤ 2 * e₀ - 1`, so `q₀ ^ 2 ∣ B₀'`.
  have hq02_dvd_B' : q₀ ^ 2 ∣ B₀' := by
    have hsv2_ne : P.s * P.v ^ 2 ≠ 0 := Nat.mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne')
    have hk_le_sv2 : k ≤ (P.s * P.v ^ 2).factorization q₀ :=
      (hq₀_p.pow_dvd_iff_le_factorization hsv2_ne).mp (hG_pow ▸ hG_dvd_sv2)
    have hfac_sv2 : (P.s * P.v ^ 2).factorization q₀ =
        P.s.factorization q₀ + 2 * P.v.factorization q₀ := by
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hfac_m : e₀ = P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ := by
      dsimp only [e₀, OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply]
    have hfac_d : 1 ≤ P.s.factorization q₀ + 2 * P.u.factorization q₀ := by
      have h1 : 1 ≤ P.index.factorization q₀ :=
        (hq₀_p.dvd_iff_one_le_factorization (index_pos_me3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_d)
      dsimp only [OddPerfectParams.index] at h1
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul] at h1
      exact h1
    have hk_le : k + 2 ≤ 2 * e₀ + 1 := by omega
    have hB'_eq : B₀' = q₀ ^ (2 * e₀ + 1 - k) := by
      refine Nat.eq_of_mul_eq_mul_left hG_pos ?_
      rw [hB_eq, hG_pow, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hB'_eq]
    exact Nat.pow_dvd_pow q₀ (by omega)
  -- `q₀ - 1 ∣ A₀' + 1`, and hence `A₀' = 1 → q₀ = 3`.
  have hqm1_dvd : q₀ - 1 ∣ A₀' + 1 := by
    have hq_mod : q₀ ≡ 1 [MOD q₀ - 1] := by
      rw [Nat.ModEq]
      have : q₀ = 1 + (q₀ - 1) * 1 := by omega
      conv_lhs => arg 1; rw [this]
      rw [Nat.add_mul_mod_self_left]
    have hG_mod : G ≡ 1 [MOD q₀ - 1] := by
      rw [hG_pow]; simpa only [one_pow] using hq_mod.pow k
    have hA1_eq : G * A₀' + 1 = g * (q₀ - 1) := by
      rw [hA_eq]; dsimp only [A₀]; have : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega); omega
    have hmod_sum : G * A₀' + 1 ≡ A₀' + 1 [MOD q₀ - 1] := by
      simpa only [one_mul] using (hG_mod.mul_right A₀').add_right 1
    rw [hA1_eq] at hmod_sum
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.ModEq, Nat.mul_mod_left] at hmod_sum
    exact hmod_sum.symm
  have hA1_imp : A₀' = 1 → q₀ = 3 := fun h1 ↦ by
    rw [h1] at hqm1_dvd
    have := Nat.le_of_dvd (by decide : 0 < 1 + 1) hqm1_dvd
    omega
  -- `C₀' ≤ M → q₀ ^ (2 * e₀ + 1) < M ^ 2` via `G < C₀'` and `B₀' < C₀'`.
  have hbound_C' : ∀ M : ℕ, C₀' ≤ M → q₀ ^ (2 * e₀ + 1) < M ^ 2 := fun M hCM ↦ by
    rcases hG_dvd_sv2 with ⟨t, ht⟩
    have ht_pos : 1 ≤ t := by
      have hsv_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
      by_contra h0; have : t = 0 := by omega
      rw [this, mul_zero] at ht; omega
    have hC'_eq_t : C₀' = 2 * g * (q₀ - 1) * t := by
      refine Nat.eq_of_mul_eq_mul_left hG_pos ?_
      rw [hC_eq]; dsimp only [C₀]; rw [show 2 * g * (q₀ - 1) * P.s * P.v ^ 2 =
        2 * g * (q₀ - 1) * (P.s * P.v ^ 2) by ring, ht]; ring
    have hG_lt_C' : G < C₀' := by
      have h1 : G ≤ G * A₀' := Nat.le_mul_of_pos_right G hA'_pos
      have h2 : A₀ < g * (q₀ - 1) := by
        have : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega); dsimp only [A₀]; omega
      have h3 : g * (q₀ - 1) ≤ 2 * g * (q₀ - 1) * t := by
        calc g * (q₀ - 1) = 1 * (g * (q₀ - 1)) * 1 := by ring
          _ ≤ 2 * (g * (q₀ - 1)) * t := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) ht_pos
          _ = 2 * g * (q₀ - 1) * t := by ring
      rw [hA_eq] at h1; rw [hC'_eq_t]; omega
    have hB'_lt_C' : B₀' < C₀' := by omega
    calc q₀ ^ (2 * e₀ + 1) = G * B₀' := hB_eq.symm
      _ < C₀' * C₀' := Nat.mul_lt_mul'' hG_lt_C' hB'_lt_C'
      _ ≤ M * M := Nat.mul_le_mul hCM hCM
      _ = M ^ 2 := (sq M).symm
  exact ⟨⟨hA'_pos, hB'_pos, hC'_pos, hsum'⟩, ⟨hcop_AB, hcop_AC, hcop_BC⟩,
    ⟨hA'_odd, hB'_odd⟩, h4_dvd_C', h4A'_lt_C', hG_dvd_sv2, hq02_dvd_B',
    ⟨hqm1_dvd, hA1_imp⟩, hbound_C'⟩

/-- **[Block 0 — Thm 4a: Sharp `e₀ = 3, ¬ q₂ ∣ g` *abc* Engine (`N ≥ 21`)]**:
Under `EffectiveABCConjectureStmt K`, for `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}`
(distinct primes, `e₀ = 3`, `¬ q₂ ∣ g`), and ANY `21 ≤ N`:
`(q₀ : ℝ) ^ (N - 20) < 4 ^ (N + 1) * K (1 / N) ^ (3 * N) * q₁ ^ (3 * (N + 1)) * q₂ ^ (N + 1)`.
Works uniformly for ALL `G ≥ 1` (by cancelling one factor of `q₂` against `P.s ≥ q₂` whenever
`q₂ ∣ P.s`, and taking `R_g = q₁` in `e0_three_eq1_exact_n_abc`). -/
theorem e0_three_q2_not_dvd_g_sharp_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN21 : 21 ≤ N)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ ≠ q₂) (hq₁₀ : q₁ ≠ q₀) (hq₂₀ : q₂ ≠ q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hndvd_g : ¬ q₂ ∣ eulerGeneratorCofactor P q₀) :
    (q₀ : ℝ) ^ (N - 20) <
      (4 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (3 * N) *
        (q₁ : ℝ) ^ (3 * (N + 1)) * (q₂ : ℝ) ^ (N + 1) := by
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_me3 hodd P hα1 hq₀ hp_dvd
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors hq₀_d)
  have hq₀_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_index_me3 hodd P hq₀_d
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ 6 := by have h := hstruct.2.2.2.2.2.2.2.1; rw [he3] at h; exact h
  have hA₀_pos : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have heq2 : (g * (q₀ - 1) - 1) + q₀ ^ 7 = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.2.2.1; rw [he3] at h; exact h
  -- Step 1: Every prime dividing `g` equals `q₁`, so `e0_three_eq1_exact_n_abc` applies with `R_g = q₁`.
  have hg_supp : ∀ r ∈ g.primeFactors, r ∣ q₁ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_g := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hg_dvd_d, (index_pos_me3 P).ne'⟩
    rw [hpf_d] at hr_d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exact dvd_rfl
    · exact absurd hr_g hndvd_g
    · exfalso
      exact hq₀_p.not_dvd_one (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hr_g dvd_rfl)
  have heq1 := e0_three_eq1_exact_n_abc K hABC N (by omega) hodd hperf P hα1 hq₀ hp_dvd he3
    hq₁_p.pos hg_supp
  dsimp only at heq1
  -- Step 2: Reduced `Eq2` with `G = gcd(A₀, q₀^7)` and radical `R_nat` satisfying `G^2 * R_nat^2 < g * q₁^2 * q₂ * q₀^12`.
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀ : ℕ := q₀ ^ 7
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  set G : ℕ := Nat.gcd A₀ B₀
  set A₀' : ℕ := A₀ / G
  set B₀' : ℕ := B₀ / G
  set C₀' : ℕ := C₀ / G
  have hB₀_pos : 0 < B₀ := pow_pos hq₀_p.pos 7
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀ hA₀_pos
  have hG_dvd_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀
  have hG_dvd_B : G ∣ B₀ := Nat.gcd_dvd_right A₀ B₀
  have hG_dvd_C : G ∣ C₀ := by rw [← heq2]; exact dvd_add hG_dvd_A hG_dvd_B
  have hA_eq : G * A₀' = A₀ := Nat.mul_div_cancel' hG_dvd_A
  have hB_eq : G * B₀' = B₀ := Nat.mul_div_cancel' hG_dvd_B
  have hC_eq : G * C₀' = C₀ := Nat.mul_div_cancel' hG_dvd_C
  have hA'_pos : 0 < A₀' := Nat.div_pos (Nat.le_of_dvd hA₀_pos hG_dvd_A) hG_pos
  have hB'_pos : 0 < B₀' := Nat.div_pos (Nat.le_of_dvd hB₀_pos hG_dvd_B) hG_pos
  have hsum' : A₀' + B₀' = C₀' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact heq2)
  have hcop' : Nat.Coprime A₀' B₀' := Nat.coprime_div_gcd_div_gcd hG_pos
  have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hC0_lt_2B0 : C₀ < 2 * B₀ := by
    have h1 : A₀ < B₀ := by
      have h1a : g * (q₀ - 1) < g * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
      have h1b : g * q₀ < q₀ ^ 7 := by
        rw [show q₀ ^ 7 = q₀ ^ 6 * q₀ by ring]
        exact Nat.mul_lt_mul_of_pos_right (by omega : g < q₀ ^ 6) hq₀_p.pos
      dsimp only [A₀]; omega
    omega
  have hgv2_s_lt : g * (q₀ - 1) * P.s * P.v ^ 2 < q₀ ^ 7 := by
    have hC0_eq : C₀ = 2 * (g * (q₀ - 1) * P.s * P.v ^ 2) := by dsimp only [C₀]; ring
    dsimp only [B₀] at hC0_lt_2B0; omega
  have hqm1_pos : 0 < q₀ - 1 := by omega
  have hq₀_pos : 0 < q₀ := hq₀_p.pos
  have hq₁_pos : 0 < q₁ := hq₁_p.pos
  have hq₂_pos : 0 < q₂ := hq₂_p.pos
  have hA₀_lt : A₀ < g * (q₀ - 1) := by
    have : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega); dsimp only [A₀]; omega
  -- Construct `R_eq2` and prove `radical (A₀' * B₀' * C₀') ≤ R_eq2` and `G^2 * R_eq2^2 < g * q₁^2 * q₂ * q₀^12`.
  have hR_exists : ∃ R_eq2 : ℕ, radical (A₀' * B₀' * C₀') ≤ R_eq2 ∧
      G ^ 2 * R_eq2 ^ 2 < g * q₁ ^ 2 * q₂ * q₀ ^ 12 := by
    by_cases hq2_s : q₂ ∣ P.s
    · refine ⟨A₀' * (q₀ - 1) * q₀ * q₁ * q₂ * P.v, ?_, ?_⟩
      · refine radical_le_of_prime_dvd_me3
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA'_pos (by omega))
            hq₀_p.pos) hq₁_p.pos) hq₂_p.pos) P.hv_pos) fun r hr hpd ↦ ?_
        have hdvd_C0 : ∀ x, r ∣ x → x ∣ P.index → r ∣ q₀ * q₁ * q₂ := fun x hrx hxd ↦ by
          have hr_d : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrx hxd, (index_pos_me3 P).ne'⟩
          rw [hpf_d] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
          rcases hr_d with rfl | rfl | rfl
          · exact dvd_mul_of_dvd_left (dvd_mul_left r q₀) q₂
          · exact dvd_mul_left r (q₀ * q₁)
          · exact dvd_mul_of_dvd_left (dvd_mul_right r q₁) q₂
        have hlift : r ∣ q₀ * q₁ * q₂ → r ∣ A₀' * (q₀ - 1) * q₀ * q₁ * q₂ * P.v := fun h ↦
          dvd_trans h ⟨A₀' * (q₀ - 1) * P.v, by ring⟩
        rcases hr.dvd_mul.mp hpd with hab | hc'
        · rcases hr.dvd_mul.mp hab with ha' | hb'
          · exact dvd_trans ha' ⟨(q₀ - 1) * q₀ * q₁ * q₂ * P.v, by ring⟩
          · have hrb : r ∣ q₀ ^ 7 := dvd_trans hb' ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
            exact hlift (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hrb) q₁) q₂)
        · have hrc : r ∣ C₀ := dvd_trans hc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
          dsimp only [C₀] at hrc
          rcases hr.dvd_mul.mp hrc with h1 | hv2
          · rcases hr.dvd_mul.mp h1 with h2 | hs
            · rcases hr.dvd_mul.mp h2 with h3 | hqm1
              · rcases hr.dvd_mul.mp h3 with hr2 | hrg
                · exact dvd_trans (dvd_trans hr2 h2_dvd_qm1) ⟨A₀' * q₀ * q₁ * q₂ * P.v, by ring⟩
                · exact hlift (hdvd_C0 g hrg hg_dvd_d)
              · exact dvd_trans hqm1 ⟨A₀' * q₀ * q₁ * q₂ * P.v, by ring⟩
            · exact hlift (hdvd_C0 P.s hs ⟨P.u ^ 2, rfl⟩)
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
      · have hq2_le_s : q₂ ≤ P.s := Nat.le_of_dvd P.hs_pos hq2_s
        have hgv2_q2 : g * (q₀ - 1) * q₂ * P.v ^ 2 < q₀ ^ 7 :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq2_le_s)) hgv2_s_lt
        have hGA_sq : G ^ 2 * A₀' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
          rw [show G ^ 2 * A₀' ^ 2 = (G * A₀') ^ 2 by ring, hA_eq, ← mul_pow]
          exact Nat.pow_lt_pow_left hA₀_lt (by decide)
        calc G ^ 2 * (A₀' * (q₀ - 1) * q₀ * q₁ * q₂ * P.v) ^ 2
            = (G ^ 2 * A₀' ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * q₁ ^ 2 * q₂ ^ 2 * P.v ^ 2 := by ring
          _ < (g ^ 2 * (q₀ - 1) ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * q₁ ^ 2 * q₂ ^ 2 * P.v ^ 2 := by
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos P.hv_pos 2)
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₂_p.pos 2)
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₁_p.pos 2)
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 2)
              exact Nat.mul_lt_mul_of_pos_right hGA_sq (pow_pos (by omega : 0 < q₀ - 1) 2)
          _ = g * (q₀ - 1) ^ 3 * q₀ ^ 2 * q₁ ^ 2 * q₂ * (g * (q₀ - 1) * q₂ * P.v ^ 2) := by ring
          _ < g * (q₀ - 1) ^ 3 * q₀ ^ 2 * q₁ ^ 2 * q₂ * q₀ ^ 7 :=
              Nat.mul_lt_mul_of_pos_left hgv2_q2 (by positivity)
          _ < g * q₀ ^ 3 * q₀ ^ 2 * q₁ ^ 2 * q₂ * q₀ ^ 7 := by
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 7)
              refine Nat.mul_lt_mul_of_pos_right ?_ hq₂_p.pos
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₁_p.pos 2)
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 2)
              exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega : q₀ - 1 < q₀) (by decide)) hg_pos
          _ = g * q₁ ^ 2 * q₂ * q₀ ^ 12 := by ring
    · refine ⟨A₀' * (q₀ - 1) * q₀ * q₁ * P.v, ?_, ?_⟩
      · refine radical_le_of_prime_dvd_me3
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA'_pos (by omega))
            hq₀_p.pos) hq₁_p.pos) P.hv_pos) fun r hr hpd ↦ ?_
        have hdvd_avoid : ∀ x, r ∣ x → x ∣ P.index → ¬ q₂ ∣ x → r ∣ q₀ * q₁ := fun x hrx hxd hnx ↦ by
          have hr_d : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrx hxd, (index_pos_me3 P).ne'⟩
          rw [hpf_d] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
          rcases hr_d with rfl | rfl | rfl
          · exact dvd_mul_left r q₀
          · exact absurd hrx hnx
          · exact dvd_mul_right r q₁
        have hlift : r ∣ q₀ * q₁ → r ∣ A₀' * (q₀ - 1) * q₀ * q₁ * P.v := fun h ↦
          dvd_trans h ⟨A₀' * (q₀ - 1) * P.v, by ring⟩
        rcases hr.dvd_mul.mp hpd with hab | hc'
        · rcases hr.dvd_mul.mp hab with ha' | hb'
          · exact dvd_trans ha' ⟨(q₀ - 1) * q₀ * q₁ * P.v, by ring⟩
          · have hrb : r ∣ q₀ ^ 7 := dvd_trans hb' ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
            exact hlift (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hrb) q₁)
        · have hrc : r ∣ C₀ := dvd_trans hc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
          dsimp only [C₀] at hrc
          rcases hr.dvd_mul.mp hrc with h1 | hv2
          · rcases hr.dvd_mul.mp h1 with h2 | hs
            · rcases hr.dvd_mul.mp h2 with h3 | hqm1
              · rcases hr.dvd_mul.mp h3 with hr2 | hrg
                · exact dvd_trans (dvd_trans hr2 h2_dvd_qm1) ⟨A₀' * q₀ * q₁ * P.v, by ring⟩
                · exact hlift (hdvd_avoid g hrg hg_dvd_d hndvd_g)
              · exact dvd_trans hqm1 ⟨A₀' * q₀ * q₁ * P.v, by ring⟩
            · exact hlift (hdvd_avoid P.s hs ⟨P.u ^ 2, rfl⟩ hq2_s)
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
      · have hgv2_lt : g * (q₀ - 1) * P.v ^ 2 < q₀ ^ 7 := by
          calc g * (q₀ - 1) * P.v ^ 2 = g * (q₀ - 1) * 1 * P.v ^ 2 := by ring
            _ ≤ g * (q₀ - 1) * P.s * P.v ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ P.hs_pos)
            _ < q₀ ^ 7 := hgv2_s_lt
        have hGA_sq : G ^ 2 * A₀' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
          rw [show G ^ 2 * A₀' ^ 2 = (G * A₀') ^ 2 by ring, hA_eq, ← mul_pow]
          exact Nat.pow_lt_pow_left hA₀_lt (by decide)
        calc G ^ 2 * (A₀' * (q₀ - 1) * q₀ * q₁ * P.v) ^ 2
            = (G ^ 2 * A₀' ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * q₁ ^ 2 * P.v ^ 2 := by ring
          _ < (g ^ 2 * (q₀ - 1) ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * q₁ ^ 2 * P.v ^ 2 := by
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos P.hv_pos 2)
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₁_p.pos 2)
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 2)
              exact Nat.mul_lt_mul_of_pos_right hGA_sq (pow_pos (by omega : 0 < q₀ - 1) 2)
          _ = g * (q₀ - 1) ^ 3 * q₀ ^ 2 * q₁ ^ 2 * (g * (q₀ - 1) * P.v ^ 2) := by ring
          _ < g * (q₀ - 1) ^ 3 * q₀ ^ 2 * q₁ ^ 2 * q₀ ^ 7 :=
              Nat.mul_lt_mul_of_pos_left hgv2_lt (by positivity)
          _ < g * q₀ ^ 3 * q₀ ^ 2 * q₁ ^ 2 * q₀ ^ 7 := by
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 7)
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₁_p.pos 2)
              refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 2)
              exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega : q₀ - 1 < q₀) (by decide)) hg_pos
          _ = g * q₁ ^ 2 * 1 * q₀ ^ 12 := by ring
          _ ≤ g * q₁ ^ 2 * q₂ * q₀ ^ 12 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq₂_p.one_le)
  obtain ⟨R_eq2, hrad_eq2, hGR_sq⟩ := hR_exists
  have habc2 := abc_nat_pow_me3 K hABC N hA'_pos hB'_pos hsum' hcop' hrad_eq2 (by omega)
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
  have hq7_lt : (q₀ : ℝ) ^ (7 * N) < (G : ℝ) ^ N * (C₀' : ℝ) ^ N := by
    have h1 : q₀ ^ 7 < G * C₀' := by
      have : B₀' < C₀' := by omega
      calc q₀ ^ 7 = G * B₀' := hB_eq.symm
        _ < G * C₀' := Nat.mul_lt_mul_of_pos_left this hG_pos
    have h2 : ((q₀ ^ 7 : ℕ) : ℝ) ^ N < ((G * C₀' : ℕ) : ℝ) ^ N :=
      pow_lt_pow_left₀ (by exact_mod_cast h1) (Nat.cast_nonneg _) (by omega)
    simpa only [Nat.cast_pow, Nat.cast_mul, ← pow_mul, mul_pow] using h2
  have hsq : (q₀ : ℝ) ^ (14 * N) <
      K (1 / (N : ℝ)) ^ (2 * N) * ((G : ℝ) ^ 2 * (R_eq2 : ℝ) ^ 2) ^ (N + 1) := by
    have h1 := pow_lt_pow_left₀ hq7_lt (by positivity) (by decide : 2 ≠ 0)
    have h2 := pow_lt_pow_left₀ habc2 (by positivity) (by decide : 2 ≠ 0)
    have hG_le : (G : ℝ) ^ (2 * N) ≤ (G : ℝ) ^ (2 * (N + 1)) :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by omega)
    calc (q₀ : ℝ) ^ (14 * N) = ((q₀ : ℝ) ^ (7 * N)) ^ 2 := by rw [← pow_mul, show 7 * N * 2 = 14 * N by ring]
      _ < ((G : ℝ) ^ N * (C₀' : ℝ) ^ N) ^ 2 := h1
      _ = (G : ℝ) ^ (2 * N) * ((C₀' : ℝ) ^ N) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm N 2]
      _ < (G : ℝ) ^ (2 * N) * (K (1 / (N : ℝ)) ^ N * (R_eq2 : ℝ) ^ (N + 1)) ^ 2 :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = K (1 / (N : ℝ)) ^ (2 * N) * ((G : ℝ) ^ (2 * N) * (R_eq2 : ℝ) ^ (2 * (N + 1))) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 2, mul_comm (N + 1) 2]; ring
      _ ≤ K (1 / (N : ℝ)) ^ (2 * N) * ((G : ℝ) ^ (2 * (N + 1)) * (R_eq2 : ℝ) ^ (2 * (N + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG_le (by positivity)) (by positivity)
      _ = K (1 / (N : ℝ)) ^ (2 * N) * ((G : ℝ) ^ 2 * (R_eq2 : ℝ) ^ 2) ^ (N + 1) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
  have hGR_pow : ((G : ℝ) ^ 2 * (R_eq2 : ℝ) ^ 2) ^ (N + 1) <
      ((g : ℝ) * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) * (q₀ : ℝ) ^ 12) ^ (N + 1) :=
    pow_lt_pow_left₀ (by exact_mod_cast hGR_sq) (by positivity) (by omega)
  have hcomb : (q₀ : ℝ) ^ (N - 20) * (q₀ : ℝ) ^ (13 * N + 20) <
      (K (1 / (N : ℝ)) ^ (3 * N) * (q₁ : ℝ) ^ (3 * (N + 1)) * (q₂ : ℝ) ^ (N + 1)) *
        (q₀ : ℝ) ^ (13 * N + 20) := by
    have hL : (q₀ : ℝ) ^ (N - 20) * (q₀ : ℝ) ^ (13 * N + 20) = (q₀ : ℝ) ^ (14 * N) := by
      rw [← pow_add]; exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
    rw [hL]
    calc (q₀ : ℝ) ^ (14 * N)
        < K (1 / (N : ℝ)) ^ (2 * N) * ((G : ℝ) ^ 2 * (R_eq2 : ℝ) ^ 2) ^ (N + 1) := hsq
      _ < K (1 / (N : ℝ)) ^ (2 * N) * ((g : ℝ) * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) * (q₀ : ℝ) ^ 12) ^ (N + 1) :=
          mul_lt_mul_of_pos_left hGR_pow (by positivity)
      _ = K (1 / (N : ℝ)) ^ (2 * N) * (g : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ (2 * (N + 1)) *
            (q₂ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (12 * (N + 1)) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
      _ < K (1 / (N : ℝ)) ^ (2 * N) *
            (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 8)) *
            (q₁ : ℝ) ^ (2 * (N + 1)) * (q₂ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (12 * (N + 1)) := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left heq1 (by positivity)) (by positivity)) (by positivity)) (by positivity)
      _ = (K (1 / (N : ℝ)) ^ (2 * N) * K (1 / (N : ℝ)) ^ N) *
            ((q₁ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ (2 * (N + 1))) * (q₂ : ℝ) ^ (N + 1) *
            ((q₀ : ℝ) ^ (N + 8) * (q₀ : ℝ) ^ (12 * (N + 1))) := by ring
      _ = (K (1 / (N : ℝ)) ^ (3 * N) * (q₁ : ℝ) ^ (3 * (N + 1)) * (q₂ : ℝ) ^ (N + 1)) *
            (q₀ : ℝ) ^ (13 * N + 20) := by
          rw [← pow_add, ← pow_add, ← pow_add,
            show 2 * N + N = 3 * N by ring,
            show (N + 1) + 2 * (N + 1) = 3 * (N + 1) by ring,
            show (N + 8) + 12 * (N + 1) = 13 * N + 20 by ring]
  have hsharp := lt_of_mul_lt_mul_right hcomb (by positivity)
  have h1le4 : (1 : ℝ) ≤ (4 : ℝ) ^ (N + 1) := one_le_pow₀ (by norm_num)
  calc (q₀ : ℝ) ^ (N - 20)
      < 1 * (K (1 / (N : ℝ)) ^ (3 * N) * (q₁ : ℝ) ^ (3 * (N + 1)) * (q₂ : ℝ) ^ (N + 1)) := by
        rwa [one_mul]
    _ ≤ (4 : ℝ) ^ (N + 1) *
          (K (1 / (N : ℝ)) ^ (3 * N) * (q₁ : ℝ) ^ (3 * (N + 1)) * (q₂ : ℝ) ^ (N + 1)) :=
        mul_le_mul_of_nonneg_right h1le4 (by positivity)
    _ = (4 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (3 * N) *
          (q₁ : ℝ) ^ (3 * (N + 1)) * (q₂ : ℝ) ^ (N + 1) := by ring

/-- Pure `ℤ` Bézout identities for `Φ₇(x² + x + 1)` against `Φ₇(x)` (`86 = 2 * 43`) and
`Φ₁₄(x)` (`98 = 2 * 7²`). -/
private theorem phi7_bezout_identities_me3 (x : ℤ) :
    let phi7y := ∑ s ∈ Finset.range 7, (x ^ 2 + x + 1) ^ s
    let phi7x := ∑ s ∈ Finset.range 7, x ^ s
    let phi14x := ∑ s ∈ Finset.range 7, (-x) ^ s
    (21 * x ^ 11 + 105 * x ^ 10 + 301 * x ^ 9 + 538 * x ^ 8 + 631 * x ^ 7 + 364 * x ^ 6 -
      203 * x ^ 5 - 770 * x ^ 4 - 980 * x ^ 3 - 805 * x ^ 2 - 436 * x - 159) * phi7x +
      (-21 * x ^ 5 + 35 * x ^ 3 - 20 * x ^ 2 - 20 * x + 35) * phi7y = 86 ∧
    (-16 * x ^ 11 - 80 * x ^ 10 - 265 * x ^ 9 - 594 * x ^ 8 - 1060 * x ^ 7 - 1479 * x ^ 6 -
      1715 * x ^ 5 - 1568 * x ^ 4 - 1155 * x ^ 3 - 574 * x ^ 2 - 175 * x + 35) * phi14x +
      (16 * x ^ 5 - 32 * x ^ 4 + 41 * x ^ 3 - 29 * x ^ 2 + 3 * x + 9) * phi7y = 98 := by
  constructor <;> (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring)

/-- Pure `ℕ` fact: `3 ∤ Φ₇(x)` for every `x : ℕ`. -/
private theorem not_three_dvd_phi7_me3 (x : ℕ) :
    ¬ 3 ∣ ∑ s ∈ Finset.range 7, x ^ s := by
  intro hd
  have h0 : ((∑ s ∈ Finset.range 7, x ^ s : ℕ) : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_add,
    Nat.cast_pow, zero_add, pow_zero, Nat.cast_one] at h0
  have hcheck : ∀ y : ZMod 3,
      (1 : ZMod 3) + y ^ 1 + y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 ≠ 0 := by decide
  exact hcheck (x : ZMod 3) h0

/-- Pure `ℕ` modular lemma: if `q₁ ≠ 7` is an odd prime dividing `Φ₇(q₀)`, `q₂² + q₂ + 1 = q₀`,
and `q₂ ^ a₂ * q₀ ^ a₀ ≡ 1 [MOD q₁]` with `a₂ ≤ 2` and `1 ≤ a₀ ≤ 6` (or `a₀ = 0, 1 ≤ a₂ ≤ 2`),
then `q₁ ≤ 1093`. -/
private theorem phi3_q0_q1_dvd_phi7_const_bound_me3
    {q₁ q₂ q₀ a₂ a₀ : ℕ} (hq₁ : q₁.Prime) (hq₁_odd : Odd q₁) (hq₁_ne7 : q₁ ≠ 7)
    (hphi7 : q₁ ∣ ∑ s ∈ Finset.range 7, q₀ ^ s) (hq0_eq : q₂ ^ 2 + q₂ + 1 = q₀)
    (hmod : q₂ ^ a₂ * q₀ ^ a₀ ≡ 1 [MOD q₁]) (ha₂ : a₂ ≤ 2) (ha₀ : a₀ ≤ 6)
    (hpos : 1 ≤ a₂ ∨ 1 ≤ a₀) : q₁ ≤ 1093 := by
  have : Fact q₁.Prime := ⟨hq₁⟩
  have hq0_pow7 : (q₀ : ZMod q₁) ^ 7 = 1 := by
    have hgeom : 1 + (q₀ - 1) * ∑ s ∈ Finset.range 7, q₀ ^ s = q₀ ^ 7 :=
      one_add_pred_mul_geom_sum_range (by omega) 7
    have hcast : ((1 + (q₀ - 1) * ∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) =
        ((q₀ ^ 7 : ℕ) : ZMod q₁) := congrArg Nat.cast hgeom
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at hcast
    have hz : ((∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hphi7
    rw [hz, mul_zero, add_zero] at hcast
    exact hcast.symm
  have hq0_ne1 : (q₀ : ZMod q₁) ≠ 1 := by
    intro h1
    have h7 : ((7 : ℕ) : ZMod q₁) = 0 := by
      have hz : ((∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hphi7
      rw [Nat.cast_sum] at hz
      simpa only [Nat.cast_pow, h1, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] using hz
    have hd7 : q₁ ∣ 7 := (ZMod.natCast_eq_zero_iff 7 q₁).mp h7
    exact hq₁_ne7 ((Nat.prime_dvd_prime_iff_eq hq₁ (by decide : Nat.Prime 7)).mp hd7)
  have hmod_z : (q₂ : ZMod q₁) ^ a₂ * (q₀ : ZMod q₁) ^ a₀ = 1 := by
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ q₁).mpr hmod
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using h1
  have hq2_pow7a : (q₂ : ZMod q₁) ^ (7 * a₂) = 1 := by
    have h7 := congrArg (· ^ 7) hmod_z
    rw [mul_pow, ← pow_mul (q₂ : ZMod q₁), ← pow_mul (q₀ : ZMod q₁), mul_comm a₀ 7,
      pow_mul (q₀ : ZMod q₁), hq0_pow7, one_pow, mul_one, one_pow, mul_comm a₂ 7] at h7
    exact h7
  have hq2_pow7_cases : (q₂ : ZMod q₁) ^ 7 = 1 → q₁ ≤ 1093 := by
    intro h7
    have hfac : ((q₂ : ZMod q₁) - 1) * ∑ s ∈ Finset.range 7, (q₂ : ZMod q₁) ^ s = 0 := by
      have hid : ((q₂ : ZMod q₁) - 1) * ∑ s ∈ Finset.range 7, (q₂ : ZMod q₁) ^ s =
          (q₂ : ZMod q₁) ^ 7 - 1 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
      rw [hid, h7, sub_self]
    rcases mul_eq_zero.mp hfac with hq2_1 | hphi7_q2
    · have hq2_eq1 : (q₂ : ZMod q₁) = 1 := sub_eq_zero.mp hq2_1
      have hq0_eq3 : (q₀ : ZMod q₁) = 3 := by
        have hcast : ((q₂ ^ 2 + q₂ + 1 : ℕ) : ZMod q₁) = (q₀ : ZMod q₁) := congrArg Nat.cast hq0_eq
        push_cast at hcast
        rw [hq2_eq1] at hcast
        norm_num at hcast
        exact hcast.symm
      have h1093 : ((1093 : ℕ) : ZMod q₁) = 0 := by
        have hz : ((∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hphi7
        rw [Nat.cast_sum] at hz
        simp only [Nat.cast_pow, hq0_eq3, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty] at hz
        norm_num at hz
        exact hz
      exact Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1093 q₁).mp h1093)
    · have hbez := congrArg (Int.cast (R := ZMod q₁)) (phi7_bezout_identities_me3 (q₂ : ℤ)).1
      have hphi7y_z : ((∑ s ∈ Finset.range 7, ((q₂ : ℤ) ^ 2 + (q₂ : ℤ) + 1) ^ s : ℤ) : ZMod q₁) = 0 := by
        have hz : ((∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hphi7
        have hq0_z : ((q₂ : ℤ) ^ 2 + (q₂ : ℤ) + 1) = (q₀ : ℤ) := by exact_mod_cast hq0_eq
        rw [hq0_z]
        simpa only [Int.cast_sum, Int.cast_pow, Int.cast_natCast, Nat.cast_sum, Nat.cast_pow] using hz
      have hphi7x_z : ((∑ s ∈ Finset.range 7, (q₂ : ℤ) ^ s : ℤ) : ZMod q₁) = 0 := by
        simpa only [Int.cast_sum, Int.cast_pow, Int.cast_natCast] using hphi7_q2
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, hphi7x_z, hphi7y_z, mul_zero, mul_zero,
        add_zero] at hbez
      have h86 : q₁ ∣ 86 := (ZMod.natCast_eq_zero_iff 86 q₁).mp (by simpa using hbez.symm)
      exact le_trans (Nat.le_of_dvd (by decide) h86) (by decide)
  rcases (by omega : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2) with rfl | rfl | rfl
  · exfalso
    rw [pow_zero, one_mul] at hmod_z
    have ha0_pos : 1 ≤ a₀ := by omega
    have hord_dvd7 : orderOf (q₀ : ZMod q₁) ∣ 7 := orderOf_dvd_of_pow_eq_one hq0_pow7
    have hord_ne1 : orderOf (q₀ : ZMod q₁) ≠ 1 := fun h1 ↦
      hq0_ne1 (by simpa [h1] using pow_orderOf_eq_one (q₀ : ZMod q₁))
    have hord_eq7 : orderOf (q₀ : ZMod q₁) = 7 :=
      ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hord_dvd7).resolve_left hord_ne1
    have h7_dvd : 7 ∣ a₀ := hord_eq7 ▸ orderOf_dvd_of_pow_eq_one hmod_z
    have := Nat.le_of_dvd ha0_pos h7_dvd
    omega
  · exact hq2_pow7_cases (by simpa only [mul_one] using hq2_pow7a)
  · have h14 : ((q₂ : ZMod q₁) ^ 7 - 1) * ((q₂ : ZMod q₁) ^ 7 + 1) = 0 := by
      have hid : ((q₂ : ZMod q₁) ^ 7 - 1) * ((q₂ : ZMod q₁) ^ 7 + 1) =
          (q₂ : ZMod q₁) ^ 14 - 1 := by ring
      rw [hid, hq2_pow7a, sub_self]
    rcases mul_eq_zero.mp h14 with hpos7 | hneg7
    · exact hq2_pow7_cases (sub_eq_zero.mp hpos7)
    · exfalso
      have hfac : ((q₂ : ZMod q₁) + 1) * ∑ s ∈ Finset.range 7, (-(q₂ : ZMod q₁)) ^ s = 0 := by
        have hid : ((q₂ : ZMod q₁) + 1) * ∑ s ∈ Finset.range 7, (-(q₂ : ZMod q₁)) ^ s =
            (q₂ : ZMod q₁) ^ 7 + 1 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
        rw [hid, hneg7]
      rcases mul_eq_zero.mp hfac with hq2_m1 | hphi14_q2
      · have hq2_eq : (q₂ : ZMod q₁) = -1 := eq_neg_of_add_eq_zero_left hq2_m1
        have hq0_eq1 : (q₀ : ZMod q₁) = 1 := by
          have hcast : ((q₂ ^ 2 + q₂ + 1 : ℕ) : ZMod q₁) = (q₀ : ZMod q₁) := congrArg Nat.cast hq0_eq
          push_cast at hcast
          rw [hq2_eq] at hcast
          norm_num at hcast
          exact hcast.symm
        exact hq0_ne1 hq0_eq1
      · have hbez := congrArg (Int.cast (R := ZMod q₁)) (phi7_bezout_identities_me3 (q₂ : ℤ)).2
        have hphi7y_z : ((∑ s ∈ Finset.range 7, ((q₂ : ℤ) ^ 2 + (q₂ : ℤ) + 1) ^ s : ℤ) : ZMod q₁) = 0 := by
          have hz : ((∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hphi7
          have hq0_z : ((q₂ : ℤ) ^ 2 + (q₂ : ℤ) + 1) = (q₀ : ℤ) := by exact_mod_cast hq0_eq
          rw [hq0_z]
          simpa only [Int.cast_sum, Int.cast_pow, Int.cast_natCast, Nat.cast_sum, Nat.cast_pow] using hz
        have hphi14x_z : ((∑ s ∈ Finset.range 7, (-(q₂ : ℤ)) ^ s : ℤ) : ZMod q₁) = 0 := by
          simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_natCast] using hphi14_q2
        rw [Int.cast_add, Int.cast_mul, Int.cast_mul, hphi14x_z, hphi7y_z, mul_zero, mul_zero,
          add_zero] at hbez
        have h98 : q₁ ∣ 98 := (ZMod.natCast_eq_zero_iff 98 q₁).mp (by simpa using hbez.symm)
        have h27 : q₁ ∣ 2 * 7 ^ 2 := h98
        rcases hq₁.dvd_mul.mp h27 with h2 | h72
        · have := Nat.le_of_dvd (by decide) h2
          rcases hq₁_odd with ⟨t, ht⟩; have := hq₁.two_le; omega
        · exact hq₁_ne7 ((Nat.prime_dvd_prime_iff_eq hq₁ (by decide : Nat.Prime 7)).mp
            (hq₁.dvd_of_dvd_pow h72))

/-- Helper: combine `e0_three_q2_not_dvd_g_sharp_abc` with a bound `q₁ ^ A * q₂ ^ B < C * q₀ ^ D`
where `q₁ ^ 3 * q₂` has exponent `< 1` relative to `q₀`. Here specialized to `q₁ ≤ C₁` and `q₂^2 < 2 * q₀`
at `N = 42` (`2 * (42 - 20) = 44 > 43 = 42 + 1`). -/
private theorem e0_three_q2_ndvd_g_from_const_q1_me3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ C₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hndvd_g : ¬ q₂ ∣ eulerGeneratorCofactor P q₀)
    (hq1_le : q₁ ≤ C₁) (hC1_pos : 1 ≤ C₁) (hq2_sq : q₂ ^ 2 < 2 * q₀) :
    (radical P.index : ℝ) <
      ((4 : ℝ) ^ 86 * (max (K (1 / 42)) 1) ^ 252 * (C₁ : ℝ) ^ 258 * 2 ^ 43) ^ 3 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hsharp := e0_three_q2_not_dvd_g_sharp_abc K hABC 42 (by decide) hodd hperf P hα1
    hq₁₂.ne (lt_trans hq₁₂ hq₂₀).ne hq₂₀.ne hpf_d hq₀ hp_dvd he3 hndvd_g
  rw [show ((42 : ℕ) : ℝ) = 42 by norm_num] at hsharp
  set M₄₂ : ℝ := max (K (1 / 42)) 1
  have hK_pos : 0 < K (1 / 42) := (hABC (1 / 42) (by norm_num)).1
  have hKM : K (1 / 42) ≤ M₄₂ := le_max_left _ _
  have hsq := pow_lt_pow_left₀ hsharp (by positivity) (by decide : 2 ≠ 0)
  have hq2_sq_r : (q₂ : ℝ) ^ 2 < 2 * (q₀ : ℝ) := by exact_mod_cast hq2_sq
  have hq1_le_r : (q₁ : ℝ) ≤ (C₁ : ℝ) := Nat.cast_le.mpr hq1_le
  have hq₀_lt : (q₀ : ℝ) < (4 : ℝ) ^ 86 * M₄₂ ^ 252 * (C₁ : ℝ) ^ 258 * 2 ^ 43 := by
    have hcomb : (q₀ : ℝ) * (q₀ : ℝ) ^ 43 <
        ((4 : ℝ) ^ 86 * M₄₂ ^ 252 * (C₁ : ℝ) ^ 258 * 2 ^ 43) * (q₀ : ℝ) ^ 43 := by
      calc (q₀ : ℝ) * (q₀ : ℝ) ^ 43 = ((q₀ : ℝ) ^ (42 - 20)) ^ 2 := by
            rw [← pow_succ', ← pow_mul]
        _ < ((4 : ℝ) ^ 43 * K (1 / 42) ^ 126 * (q₁ : ℝ) ^ 129 * (q₂ : ℝ) ^ 43) ^ 2 := hsq
        _ = (4 : ℝ) ^ 86 * K (1 / 42) ^ 252 * (q₁ : ℝ) ^ 258 * ((q₂ : ℝ) ^ 2) ^ 43 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ (4 : ℝ) ^ 86 * M₄₂ ^ 252 * (C₁ : ℝ) ^ 258 * ((q₂ : ℝ) ^ 2) ^ 43 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hK_pos.le hKM 252) (by positivity))
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hq1_le_r 258) (by positivity) (by positivity))
              (by positivity)
        _ < (4 : ℝ) ^ 86 * M₄₂ ^ 252 * (C₁ : ℝ) ^ 258 * (2 * (q₀ : ℝ)) ^ 43 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_sq_r (by positivity) (by decide))
              (by have : (0 : ℝ) < (C₁ : ℝ) := Nat.cast_pos.mpr hC1_pos; positivity)
        _ = ((4 : ℝ) ^ 86 * M₄₂ ^ 252 * (C₁ : ℝ) ^ 258 * 2 ^ 43) * (q₀ : ℝ) ^ 43 := by
            rw [mul_pow, ← mul_assoc]
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hrad_lt : radical P.index < q₀ ^ 3 := by
    have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
      unfold radical
      rw [hpf_d, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_singleton, mul_assoc]
    rw [hrad_eq]
    have h12 : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀
    calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right h12 hq₀_p.pos
      _ = q₀ ^ 3 := by ring
  calc (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt
    _ < ((4 : ℝ) ^ 86 * M₄₂ ^ 252 * (C₁ : ℝ) ^ 258 * 2 ^ 43) ^ 3 :=
        pow_lt_pow_left₀ hq₀_lt (Nat.cast_nonneg _) (by decide)

/-- Helper: combine `e0_three_q2_not_dvd_g_sharp_abc` at `N = 170` with `q₁ ^ 8 < 2 * q₀` and
`q₂ ^ 2 < 2 * q₀` (giving `8 * (170 - 20) = 1200 > 1197 = 7 * 171`). -/
private theorem e0_three_q2_ndvd_g_from_q1_pow8_me3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hndvd_g : ¬ q₂ ∣ eulerGeneratorCofactor P q₀)
    (hq1_8 : q₁ ^ 8 < 2 * q₀) (hq2_2 : q₂ ^ 2 < 2 * q₀) :
    (radical P.index : ℝ) < (4 : ℝ) ^ 1368 * (max (K (1 / 170)) 1) ^ 4080 * 2 ^ 1197 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hsharp := e0_three_q2_not_dvd_g_sharp_abc K hABC 170 (by decide) hodd hperf P hα1
    hq₁₂.ne (lt_trans hq₁₂ hq₂₀).ne hq₂₀.ne hpf_d hq₀ hp_dvd he3 hndvd_g
  rw [show ((170 : ℕ) : ℝ) = 170 by norm_num] at hsharp
  set M₁₇₀ : ℝ := max (K (1 / 170)) 1
  have hK_pos : 0 < K (1 / 170) := (hABC (1 / 170) (by norm_num)).1
  have hKM : K (1 / 170) ≤ M₁₇₀ := le_max_left _ _
  have hpow8 := pow_lt_pow_left₀ hsharp (by positivity) (by decide : 8 ≠ 0)
  have hq1_8r : (q₁ : ℝ) ^ 8 < 2 * (q₀ : ℝ) := by exact_mod_cast hq1_8
  have hq2_2r : (q₂ : ℝ) ^ 2 < 2 * (q₀ : ℝ) := by exact_mod_cast hq2_2
  have hq₀_3 : (q₀ : ℝ) ^ 3 < (4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 2 ^ 1197 := by
    have hcomb : (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 1197 <
        ((4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 2 ^ 1197) * (q₀ : ℝ) ^ 1197 := by
      calc (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 1197 = ((q₀ : ℝ) ^ (170 - 20)) ^ 8 := by
            rw [← pow_add, ← pow_mul]
        _ < ((4 : ℝ) ^ 171 * K (1 / 170) ^ 510 * (q₁ : ℝ) ^ 513 * (q₂ : ℝ) ^ 171) ^ 8 := hpow8
        _ = (4 : ℝ) ^ 1368 * K (1 / 170) ^ 4080 * ((q₁ : ℝ) ^ 8) ^ 513 * ((q₂ : ℝ) ^ 2) ^ 684 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ (4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * ((q₁ : ℝ) ^ 8) ^ 513 * ((q₂ : ℝ) ^ 2) ^ 684 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hK_pos.le hKM 4080) (by positivity)) (by positivity)) (by positivity)
        _ < (4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * (2 * (q₀ : ℝ)) ^ 513 * (2 * (q₀ : ℝ)) ^ 684 := by
            have h1 := pow_lt_pow_left₀ hq1_8r (by positivity) (by decide : 513 ≠ 0)
            have h2 := pow_lt_pow_left₀ hq2_2r (by positivity) (by decide : 684 ≠ 0)
            exact mul_lt_mul'' (mul_lt_mul_of_pos_left h1 (by positivity)) h2 (by positivity) (by positivity)
        _ = ((4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 2 ^ 1197) * (q₀ : ℝ) ^ 1197 := by
            rw [mul_pow, mul_pow]
            have h2 : (2 : ℝ) ^ 513 * (2 : ℝ) ^ 684 = (2 : ℝ) ^ 1197 := by rw [← pow_add]
            have hq : (q₀ : ℝ) ^ 513 * (q₀ : ℝ) ^ 684 = (q₀ : ℝ) ^ 1197 := by rw [← pow_add]
            calc (4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * ((2 : ℝ) ^ 513 * (q₀ : ℝ) ^ 513) *
                  ((2 : ℝ) ^ 684 * (q₀ : ℝ) ^ 684)
                = ((4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * ((2 : ℝ) ^ 513 * (2 : ℝ) ^ 684)) *
                  ((q₀ : ℝ) ^ 513 * (q₀ : ℝ) ^ 684) := by ac_rfl
              _ = ((4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 2 ^ 1197) * (q₀ : ℝ) ^ 1197 := by rw [h2, hq]
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hrad_lt : radical P.index < q₀ ^ 3 := by
    have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
      unfold radical
      rw [hpf_d, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_singleton, mul_assoc]
    rw [hrad_eq]
    have h12 : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀
    calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right h12 hq₀_p.pos
      _ = q₀ ^ 3 := by ring
  exact lt_trans (by exact_mod_cast hrad_lt) hq₀_3

/-- Helper: when `q₁ < q₂ < q₀`, `e₀ = 3`, `¬ q₂ ∣ g`, and `q₁, q₂` are both bounded by `B_q`,
`e0_three_q2_not_dvd_g_sharp_abc` at `N = 21` immediately bounds `radical P.index`. -/
private theorem e0_three_q2_ndvd_g_from_both_small_me3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} {B_q : ℝ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hndvd_g : ¬ q₂ ∣ eulerGeneratorCofactor P q₀)
    (hBq_pos : 0 < B_q) (hq₂_lt : (q₂ : ℝ) < B_q) :
    (radical P.index : ℝ) <
      ((4 : ℝ) ^ 22 * (max (K (1 / 21)) 1) ^ 63 * B_q ^ 88) ^ 3 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hsharp := e0_three_q2_not_dvd_g_sharp_abc K hABC 21 (by decide) hodd hperf P hα1
    hq₁₂.ne (lt_trans hq₁₂ hq₂₀).ne hq₂₀.ne hpf_d hq₀ hp_dvd he3 hndvd_g
  rw [show ((21 : ℕ) : ℝ) = 21 by norm_num, show 21 - 20 = 1 by decide, pow_one] at hsharp
  have hK_pos : 0 < K (1 / 21) := (hABC (1 / 21) (by norm_num)).1
  have hq₁_lt : (q₁ : ℝ) < B_q := lt_trans (Nat.cast_lt.mpr hq₁₂) hq₂_lt
  have hq₀_lt : (q₀ : ℝ) < (4 : ℝ) ^ 22 * (max (K (1 / 21)) 1) ^ 63 * B_q ^ 88 := by
    calc (q₀ : ℝ) < (4 : ℝ) ^ 22 * K (1 / 21) ^ 63 * (q₁ : ℝ) ^ 66 * (q₂ : ℝ) ^ 22 := hsharp
      _ ≤ (4 : ℝ) ^ 22 * (max (K (1 / 21)) 1) ^ 63 * B_q ^ 66 * B_q ^ 22 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hK_pos.le (le_max_left _ _) 63) (by positivity))
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hq₁_lt.le 66) (by positivity) (by positivity))
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hq₂_lt.le 22) (by positivity) (by positivity)
      _ = (4 : ℝ) ^ 22 * (max (K (1 / 21)) 1) ^ 63 * B_q ^ 88 := by
          rw [mul_assoc, ← pow_add]
  have hrad_lt : radical P.index < q₀ ^ 3 := by
    have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
      unfold radical
      rw [hpf_d, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_singleton, mul_assoc]
    rw [hrad_eq]
    have h12 : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀
    calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right h12 hq₀_p.pos
      _ = q₀ ^ 3 := by ring
  calc (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt
    _ < ((4 : ℝ) ^ 22 * (max (K (1 / 21)) 1) ^ 63 * B_q ^ 88) ^ 3 :=
        pow_lt_pow_left₀ hq₀_lt (Nat.cast_nonneg _) (by decide)

/-- Helper: when `q₁ < q₂ < q₀`, `e₀ = 3`, `¬ q₂ ∣ g`, `q₁ ∣ g`, `q₁ ≠ 7`, and
`σ(q₁^(2 e₁)) = q₂ ^ a₂`, `radical P.index` is uniformly bounded (covering `a₂ = 1` with `q₂^2 < 2 q₀`
and `a₂ ≥ 2` unconditionally). -/
private theorem e0_three_q2_ndvd_g_a0_zero_rad_me3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ a₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hndvd_g : ¬ q₂ ∣ eulerGeneratorCofactor P q₀)
    (hσ1 : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₂ ^ a₂)
    (hcase : (2 ≤ a₂) ∨ (a₂ = 1 ∧ 2 ≤ P.m.factorization q₁ ∧ q₂ ^ 2 < 2 * q₀)) :
    (radical P.index : ℝ) <
      max (((4 : ℝ) ^ 22 * (max (K (1 / 21)) 1) ^ 63 *
            (K (1 / 12) ^ 24 * 2 ^ 13) ^ 88) ^ 3)
          ((4 : ℝ) ^ 1368 * (max (K (1 / 170)) 1) ^ 4080 * 2 ^ 1197) := by
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have he₁_pos : 1 ≤ P.m.factorization q₁ := (prime_mem_m_of_mem_index_me3 P hq₁_d).2
  rcases hcase with ha₂_ge2 | ⟨ha₂_1, he₁_ge2, hq2_sq⟩
  · have he₁_ge2 : 2 ≤ P.m.factorization q₁ := by
      by_contra hlt
      have he1 : P.m.factorization q₁ = 1 := by omega
      rw [he1, mul_one, sigma_one_prime_pow hq₁_p] at hσ1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hσ1
      have h1 : q₂ ^ 2 ≤ q₂ ^ a₂ := Nat.pow_le_pow_right hq₂_p.pos ha₂_ge2
      have h2 : q₁ + 2 ≤ q₂ := by
        have ho1 := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors hq₁_d)
        have ho2 := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors hq₂_d)
        have := Nat.odd_iff.mp ho1; have := Nat.odd_iff.mp ho2; omega
      have h3 : (q₁ + 2) ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left h2 2
      nlinarith
    have hsum_eq : ∑ s ∈ Finset.range (2 * P.m.factorization q₁ + 1), q₁ ^ s = 1 * q₂ ^ a₂ := by
      rw [one_mul, ← sigma_one_prime_pow hq₁_p]; exact hσ1
    have hbd := geom_sum_eq_c_mul_prime_pow_ge2_a_ge5_abc_me3 K hABC hq₁_p hq₂_p
      (by omega : 5 ≤ 2 * P.m.factorization q₁ + 1) le_rfl le_rfl ha₂_ge2 hsum_eq
    simp only [Nat.cast_one, one_pow, mul_one] at hbd
    have hq₂_lt : (q₂ : ℝ) < K (1 / 12) ^ 24 * 2 ^ 13 := by
      have h1 : q₂ ^ 2 < q₁ ^ (2 * P.m.factorization q₁ + 1) := by
        have hlt := sigma_lt_two_mul_pow_me3 (q := q₁) (k := 2 * P.m.factorization q₁) hq₁_p
        have hq₁_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_index_me3 hodd P hq₁_d
        have h2 : 2 * q₁ ^ (2 * P.m.factorization q₁) < q₁ ^ (2 * P.m.factorization q₁ + 1) := by
          rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hq₁_p.pos _)
        have h3 : q₂ ^ 2 ≤ q₂ ^ a₂ := Nat.pow_le_pow_right hq₂_p.pos ha₂_ge2
        omega
      have h2 : (q₂ : ℝ) ^ 2 < ((q₁ ^ (2 * P.m.factorization q₁ + 1) : ℕ) : ℝ) ^ 2 := by
        calc (q₂ : ℝ) ^ 2 < ((q₁ ^ (2 * P.m.factorization q₁ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ ((q₁ ^ (2 * P.m.factorization q₁ + 1) : ℕ) : ℝ) ^ 2 :=
              le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ hq₁_p.pos) (by decide)
      have h3 : (q₂ : ℝ) ≤ (q₂ : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hq₂_p.one_le) (by decide)
      exact lt_of_le_of_lt h3 (lt_trans h2 hbd)
    have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
    exact lt_of_lt_of_le (e0_three_q2_ndvd_g_from_both_small_me3 K hABC hodd hperf P hα1
      hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g (by positivity) hq₂_lt) (le_max_left _ _)
  · rw [ha₂_1, pow_one] at hσ1
    have hq1_4_lt : q₁ ^ 4 < q₂ :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega))
        (hσ1 ▸ pow_lt_sigma_me3 hq₁_p (by omega))
    have hq1_8_lt : q₁ ^ 8 < 2 * q₀ := by
      have hsq : q₁ ^ 8 < q₂ ^ 2 := by
        simpa only [← pow_mul] using Nat.pow_lt_pow_left hq1_4_lt (by decide : 2 ≠ 0)
      omega
    exact lt_of_lt_of_le (e0_three_q2_ndvd_g_from_q1_pow8_me3 K hABC hodd hperf P hα1
      hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g hq1_8_lt hq2_sq) (le_max_right _ _)

/-- Helper: `e₂ = 3` subcase of `lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed` (under `EffectiveABC`). -/
private theorem e0_three_q2_ndvd_g_e2_three_rad_me3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3) (he2_3 : P.m.factorization q₂ = 3)
    (hndvd_g : ¬ q₂ ∣ eulerGeneratorCofactor P q₀) (hq₁_ne7 : q₁ ≠ 7)
    (hq1_dvd_g : q₁ ∣ eulerGeneratorCofactor P q₀) :
    (radical P.index : ℝ) <
      max ((max (K (1 / 480)) 1) ^ 745)
        (max (((4 : ℝ) ^ 22 * (max (K (1 / 21)) 1) ^ 63 *
                (K (1 / 12) ^ 24 * 2 ^ 13) ^ 88) ^ 3)
          (max ((4 : ℝ) ^ 1368 * (max (K (1 / 170)) 1) ^ 4080 * 2 ^ 1197)
            (max ((2 * (max (K (1 / 48)) 1) ^ 72) ^ 3)
              ((4 : ℝ) ^ 3264 * (max (K (1 / 48)) 1) ^ 14000 * (max (K (1 / 400)) 1) ^ 28800)))) := by
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_me3 hodd P hα1 hq₀ hp_dvd
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₀_pos : 0 < q₀ := hq₀_p.pos
  have hq₁_pos : 0 < q₁ := hq₁_p.pos
  have hq₂_pos : 0 < q₂ := hq₂_p.pos
  obtain ⟨hq₁_m, he₁_pos⟩ := prime_mem_m_of_mem_index_me3 P hq₁_d
  obtain ⟨hq₂_m, _⟩ := prime_mem_m_of_mem_index_me3 P hq₂_d
  set e₁ : ℕ := P.m.factorization q₁
  by_cases he1_7 : 7 ≤ e₁
  · have href := (alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC n hodd hperf P
      hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3).2.2.1 ⟨he2_3, he1_7⟩
    exact lt_of_lt_of_le href (le_max_left _ _)
  · -- First get `q₂ ^ 189 < M₄₈ ^ 48 * q₀ ^ 49` via *abc* on `1 + (q₂ - 1) * σ(q₂^6) = q₂^7` at `N = 48`!
    have hσ2_dvd : σ 1 (q₂ ^ 6) ∣ P.index := by
      have h := sigma_other_dvd_index_me3 hodd hperf P hα1 hq₀ hp_dvd hq₂_m hq₂₀.ne
      rwa [he2_3] at h
    have hσ2_pos : 0 < σ 1 (q₂ ^ 6) := lt_trans (pow_pos hq₂_p.pos 6) (pow_lt_sigma_me3 hq₂_p (by decide))
    have hσ2_ndvd : ¬ q₂ ∣ σ 1 (q₂ ^ 6) := fun hd ↦ by
      have h1 := Nat.dvd_iff_mod_eq_zero.mp hd; rw [sigma_prime_pow_mod_self_me3 hq₂_p] at h1; omega
    have hpf_rot2 : P.index.primeFactors = {q₁, q₀, q₂} := by
      rw [hpf_d]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
    have hσ2_fac := dvd_index_avoid_prime_factor_me3 P hpf_rot2 (lt_trans hq₁₂ hq₂₀).ne
      hσ2_pos hσ2_dvd hσ2_ndvd
    have hrad_q2' : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ 6)) * q₂ ^ 7) ≤ q₂ ^ 2 * q₁ * q₀ := by
      have hM_pos : 0 < (q₂ - 1) * q₂ * q₁ * q₀ :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hq₂_p.two_le; omega) hq₂_p.pos) hq₁_p.pos) hq₀_p.pos
      have h1 : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ 6)) * q₂ ^ 7) ≤ (q₂ - 1) * q₂ * q₁ * q₀ := by
        refine radical_le_of_prime_dvd_me3 hM_pos fun r hr hd ↦ ?_
        rw [one_mul] at hd
        rcases hr.dvd_mul.mp hd with h1 | hq7
        · rcases hr.dvd_mul.mp h1 with hqm1 | hrσ
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 q₂) q₁) q₀
          · rw [hσ2_fac.1] at hrσ
            rcases hr.dvd_mul.mp hrσ with h1' | h0'
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h1') _) q₀
            · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h0') _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq7) _) q₁) q₀
      have h2 : (q₂ - 1) * q₂ ≤ q₂ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q₂ (Nat.sub_le q₂ 1)
      exact le_trans h1 (Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right q₁ h2))
    set M₄₈ : ℝ := max (K (1 / 48)) 1
    have hM48_1 : (1 : ℝ) ≤ M₄₈ := le_max_right _ _
    have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
    have hq2_189 : (q₂ : ℝ) ^ 189 < M₄₈ ^ 48 * (q₀ : ℝ) ^ 49 := by
      have habc := abc_nat_pow_me3 K hABC 48 Nat.one_pos
        (Nat.mul_pos (by have := hq₂_p.two_le; omega) hσ2_pos)
        (one_add_pred_mul_sigma_one_prime_pow hq₂_p 6) (Nat.coprime_one_left _) hrad_q2' (by decide)
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at habc
      have hq1_lt : (q₁ : ℝ) < (q₂ : ℝ) := Nat.cast_lt.mpr hq₁₂
      have hcomb : (q₂ : ℝ) ^ 189 * (q₂ : ℝ) ^ 147 < (M₄₈ ^ 48 * (q₀ : ℝ) ^ 49) * (q₂ : ℝ) ^ 147 := by
        calc (q₂ : ℝ) ^ 189 * (q₂ : ℝ) ^ 147 = ((q₂ ^ 7 : ℕ) : ℝ) ^ 48 := by push_cast; ring
          _ < K (1 / 48) ^ 48 * ((q₂ ^ 2 * q₁ * q₀ : ℕ) : ℝ) ^ 49 := habc
          _ ≤ M₄₈ ^ 48 * ((q₂ : ℝ) ^ 2 * (q₂ : ℝ) * (q₀ : ℝ)) ^ 49 := by
              push_cast
              refine mul_le_mul (pow_le_pow_left₀ hK48_pos.le (le_max_left _ _) 48)
                (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hq1_lt.le (by positivity)) (by positivity)) 49)
                (by positivity) (by positivity)
          _ = (M₄₈ ^ 48 * (q₀ : ℝ) ^ 49) * (q₂ : ℝ) ^ 147 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq0_rad_bound : (q₀ : ℝ) < 2 * M₄₈ ^ 72 →
        (radical P.index : ℝ) < (2 * M₄₈ ^ 72) ^ 3 := fun hq0_lt ↦ by
      have hrad_lt : radical P.index < q₀ ^ 3 := by
        have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
          unfold radical
          rw [hpf_d, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
            Finset.prod_singleton, mul_assoc]
        rw [hrad_eq]
        calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀) hq₀_p.pos
          _ = q₀ ^ 3 := by ring
      calc (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt
        _ < (2 * M₄₈ ^ 72) ^ 3 := pow_lt_pow_left₀ hq0_lt (Nat.cast_nonneg _) (by decide)
    -- Helper: from `(q₁ : ℝ) ^ 24 < M₄₈ ^ 16 * (q₀ : ℝ) ^ 5` and `hq2_189`, close via `N = 400`!
    have hfrom_q1_24 : (q₁ : ℝ) ^ 24 < M₄₈ ^ 16 * (q₀ : ℝ) ^ 5 →
        (radical P.index : ℝ) <
          (4 : ℝ) ^ 3264 * M₄₈ ^ 14000 * (max (K (1 / 400)) 1) ^ 28800 := by
      intro hq1_24
      set M₄₀₀ : ℝ := max (K (1 / 400)) 1
      have hM400_1 : (1 : ℝ) ≤ M₄₀₀ := le_max_right _ _
      have hK400_pos : 0 < K (1 / 400) := (hABC (1 / 400) (by norm_num)).1
      have hsharp := e0_three_q2_not_dvd_g_sharp_abc K hABC 400 (by decide) hodd hperf P hα1
        hq₁₂.ne (lt_trans hq₁₂ hq₂₀).ne hq₂₀.ne hpf_d hq₀ hp_dvd he3 hndvd_g
      rw [show ((400 : ℕ) : ℝ) = 400 by norm_num] at hsharp
      -- Raise `hsharp` to power `24 * 189`? Easier: `q₂ ^ 4 < M₄₈ ^ 2 * q₀` (No: `q₂^189 < M₄₈^48 q₀^49`, `49/189 < 7/27`,
      -- `q₁^24 < M₄₈^16 q₀^5`, `3*(5/24) + 49/189 = 5/8 + 7/27 = 191/216 < 1`!).
      -- Check `216 * (400 - 20) = 216 * 380 = 82080`, `191 * 401 = 76591`, gap `5489`!
      -- Even simpler: raise `hsharp` to `24` (using `q₂^189 < M₄₈^48 * q₀^49` -> `q₂^27 < M₄₈^7 * q₀^7`! Check: `7*7 = 49, 7*27 = 189, 48 ≤ 49 = 7*7`!)
      have hq2_27 : (q₂ : ℝ) ^ 27 < M₄₈ ^ 7 * (q₀ : ℝ) ^ 7 := by
        refine lt_of_pow_lt_pow_left₀ 7 (by positivity) ?_
        calc ((q₂ : ℝ) ^ 27) ^ 7 = (q₂ : ℝ) ^ 189 := by ring
          _ < M₄₈ ^ 48 * (q₀ : ℝ) ^ 49 := hq2_189
          _ ≤ M₄₈ ^ 49 * (q₀ : ℝ) ^ 49 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM48_1 (by decide)) (by positivity)
          _ = (M₄₈ ^ 7 * (q₀ : ℝ) ^ 7) ^ 7 := by ring
      -- Raise `hsharp` to `24`? No, `24` divides `3 * 401 * 8` (`216 = 8 * 27`) -> raise `hsharp` to `216`!
      -- Wait: `401` is not divisible by 27; `216 = 8 * 27` gives `3 * 216 = 27 * 24` and `216 = 8 * 27`!
      -- Exponents: `(q₁^24)^(27 * 401)` and `(q₂^27)^(8 * 401)`!
      -- Let's use `24` with `q₂^3 < M₄₈ * q₀` (since `49/189 < 1/3`! Check: `3*49 = 147 < 189`, `48 ≤ 63`!)!!
      have hq2_3 : (q₂ : ℝ) ^ 3 < M₄₈ * (q₀ : ℝ) := by
        refine lt_of_pow_lt_pow_left₀ 63 (by positivity) ?_
        calc ((q₂ : ℝ) ^ 3) ^ 63 = (q₂ : ℝ) ^ 189 := by ring
          _ < M₄₈ ^ 48 * (q₀ : ℝ) ^ 49 := hq2_189
          _ ≤ M₄₈ ^ 63 * (q₀ : ℝ) ^ 63 :=
              mul_le_mul (pow_le_pow_right₀ hM48_1 (by decide))
                (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide))
                (by positivity) (by positivity)
          _ = (M₄₈ * (q₀ : ℝ)) ^ 63 := by ring
      -- Check `5/8 + 1/3 = 23/24 < 1`! Raise `hsharp` to `8`: `8*(400-20) = 3040` vs `(5 + 8/3)` -> raise to `24`:
      -- `24 * 380 = 9120` vs `3 * 401 * 5 + 8 * 401 = 23 * 401 = 9223`? Oh, `N = 400` with `23/24`: `380/401 = 0.9476 < 23/24 = 0.9583`!
      -- So use `hq2_27` (`7/27`, `5/8 + 7/27 = 191/216 = 0.884 < 0.9476`!):
      -- Wait: `8 * 27 = 216`: `216 * 380 = 82080`, `191 * 401 = 76591`, gap `5489`!
      -- Even simpler: `hq2_9`: `q₂^9 < M₄₈^3 * q₀^(3)`? No, `7/27`: `q₂^27 < M₄₈^7 * q₀^7`!
      -- Raise `hsharp` to `216`? Check `216`: `(4^401)^216` -> `4^(401*216)` is huge, so take 27th root of `hsharp^216` via `lt_of_pow_lt_pow_left₀`!
      -- Actually `3 * 8 = 24`: `q₁^3 < (M₄₈^16 * q₀^5)^(1/8)`, wait keep PURE INTEGER POWERS!
      -- Notice `q₁^24 < M₄₈^16 * q₀^5` and `q₂^27 < M₄₈^7 * q₀^7` => raise `hsharp` to `24`: wait `24 * 380 = 9120`, we need `27` to divide `24`? No, `lcm(8, 27) = 216`!
      -- Wait: `216` works directly in Lean! Just use `lt_of_pow_lt_pow_left₀ 5489`? No, `3 * 5489`!
      -- Even better: `q₀^3`! Check `216 * 380 - 191 * 401 = 5489 > 216 * 3 = 648`, so `q₀ ^ 5489 < (4^401 * M₄₀₀^1200)^216 * (M₄₈^16)^(27 * 401) * (M₄₈^7)^(8 * 401)`:
      -- Check exponents divided by `216` vs `5489`:
      -- `4^(401*216) ≤ (4^3264)^1829`? Check: `401 * 216 = 86616`, `86616 / 1829 = 47.3`!
      -- `3 * 1829 = 5487 ≤ 5489`!!
      -- `M₄₀₀^(1200 * 216) = M₄₀₀^259200 ≤ (M₄₀₀^28800)^1829` (259200 / 1829 = 141.7 << 28800)!
      -- `M₄₈^(16 * 27 * 401 + 7 * 8 * 401) = M₄₈^(488 * 401) = M₄₈^195688 ≤ (M₄₈^14000)^1829` (195688 / 1829 = 107 << 14000)!
      have hpow216 := pow_lt_pow_left₀ hsharp (by positivity) (by decide : 216 ≠ 0)
      have hq1_pow := pow_lt_pow_left₀ hq1_24 (by positivity) (by decide : 27 * 401 ≠ 0)
      have hq2_pow := pow_lt_pow_left₀ hq2_27 (by positivity) (by decide : 8 * 401 ≠ 0)
      have hq0_5489 : (q₀ : ℝ) ^ 5489 <
          (4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) * M₄₈ ^ (488 * 401) := by
        have hcomb : (q₀ : ℝ) ^ 5489 * (q₀ : ℝ) ^ 76591 <
            ((4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) * M₄₈ ^ (488 * 401)) * (q₀ : ℝ) ^ 76591 := by
          calc (q₀ : ℝ) ^ 5489 * (q₀ : ℝ) ^ 76591 = ((q₀ : ℝ) ^ (400 - 20)) ^ 216 := by
                rw [← pow_add, ← pow_mul]
            _ < ((4 : ℝ) ^ 401 * K (1 / 400) ^ 1200 * (q₁ : ℝ) ^ 1203 * (q₂ : ℝ) ^ 401) ^ 216 := hpow216
            _ = (4 : ℝ) ^ (401 * 216) * K (1 / 400) ^ (1200 * 216) *
                  ((q₁ : ℝ) ^ 24) ^ (27 * 401) * ((q₂ : ℝ) ^ 27) ^ (8 * 401) := by
                rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
                  ← pow_mul, ← pow_mul]
            _ ≤ (4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) *
                  ((q₁ : ℝ) ^ 24) ^ (27 * 401) * ((q₂ : ℝ) ^ 27) ^ (8 * 401) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hK400_pos.le (le_max_left _ _) _) (by positivity))
                  (by positivity)) (by positivity)
            _ < (4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) *
                  (M₄₈ ^ 16 * (q₀ : ℝ) ^ 5) ^ (27 * 401) * (M₄₈ ^ 7 * (q₀ : ℝ) ^ 7) ^ (8 * 401) :=
                mul_lt_mul'' (mul_lt_mul_of_pos_left hq1_pow (by positivity)) hq2_pow
                  (by positivity) (by positivity)
            _ = ((4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) * M₄₈ ^ (488 * 401)) *
                  (q₀ : ℝ) ^ 76591 := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
                have hM : M₄₈ ^ (16 * (27 * 401)) * M₄₈ ^ (7 * (8 * 401)) = M₄₈ ^ (488 * 401) := by
                  rw [← pow_add]
                have hq : (q₀ : ℝ) ^ (5 * (27 * 401)) * (q₀ : ℝ) ^ (7 * (8 * 401)) = (q₀ : ℝ) ^ 76591 := by
                  rw [← pow_add]
                calc (4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) *
                      (M₄₈ ^ (16 * (27 * 401)) * (q₀ : ℝ) ^ (5 * (27 * 401))) *
                      (M₄₈ ^ (7 * (8 * 401)) * (q₀ : ℝ) ^ (7 * (8 * 401)))
                    = ((4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) *
                        (M₄₈ ^ (16 * (27 * 401)) * M₄₈ ^ (7 * (8 * 401)))) *
                        ((q₀ : ℝ) ^ (5 * (27 * 401)) * (q₀ : ℝ) ^ (7 * (8 * 401))) := by ac_rfl
                  _ = ((4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) * M₄₈ ^ (488 * 401)) *
                        (q₀ : ℝ) ^ 76591 := by rw [hM, hq]
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq0_3 : (q₀ : ℝ) ^ 3 < (4 : ℝ) ^ 3264 * M₄₈ ^ 14000 * M₄₀₀ ^ 28800 := by
        refine lt_of_pow_lt_pow_left₀ 1829 (by positivity) ?_
        have hL : ((q₀ : ℝ) ^ 3) ^ 1829 ≤ (q₀ : ℝ) ^ 5489 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
        have hR : (4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) * M₄₈ ^ (488 * 401) ≤
            ((4 : ℝ) ^ 3264 * M₄₈ ^ 14000 * M₄₀₀ ^ 28800) ^ 1829 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          calc (4 : ℝ) ^ (401 * 216) * M₄₀₀ ^ (1200 * 216) * M₄₈ ^ (488 * 401)
              = (4 : ℝ) ^ (401 * 216) * M₄₈ ^ (488 * 401) * M₄₀₀ ^ (1200 * 216) := by ac_rfl
            _ ≤ (4 : ℝ) ^ (3264 * 1829) * M₄₈ ^ (14000 * 1829) * M₄₀₀ ^ (28800 * 1829) :=
                mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide))
                  (pow_le_pow_right₀ hM48_1 (by decide)) (by positivity) (by positivity))
                  (pow_le_pow_right₀ hM400_1 (by decide)) (by positivity) (by positivity)
        exact lt_of_le_of_lt hL (lt_of_lt_of_le hq0_5489 hR)
      have hrad_lt : radical P.index < q₀ ^ 3 := by
        have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
          unfold radical
          rw [hpf_d, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
            Finset.prod_singleton, mul_assoc]
        rw [hrad_eq]
        calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀) hq₀_p.pos
          _ = q₀ ^ 3 := by ring
      exact lt_trans (by exact_mod_cast hrad_lt) hq0_3
    -- Now split on `e₁ ∈ {1, 2, 3}` vs `e₁ ∈ {4, 5, 6}`!
    have hσ1_dvd : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
      sigma_other_dvd_index_me3 hodd hperf P hα1 hq₀ hp_dvd hq₁_m (lt_trans hq₁₂ hq₂₀).ne
    have hσ1_pos : 0 < σ 1 (q₁ ^ (2 * e₁)) :=
      lt_trans (pow_pos hq₁_p.pos _) (pow_lt_sigma_me3 hq₁_p (by omega))
    have hσ1_ndvd : ¬ q₁ ∣ σ 1 (q₁ ^ (2 * e₁)) := fun hd ↦ by
      have h1 := Nat.dvd_iff_mod_eq_zero.mp hd; rw [sigma_prime_pow_mod_self_me3 hq₁_p] at h1; omega
    have hpf_rot1 : P.index.primeFactors = {q₂, q₀, q₁} := by
      rw [hpf_d]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
    have hσ1_fac := dvd_index_avoid_prime_factor_me3 P hpf_rot1 hq₂₀.ne hσ1_pos hσ1_dvd hσ1_ndvd
    set a₂ : ℕ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
    set a₀ : ℕ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
    by_cases he1_4 : 4 ≤ e₁
    · -- `4 ≤ e₁`: *abc* on `1 + (q₁ - 1) σ(q₁^(2e₁)) = q₁^(2e₁+1)` (`≥ q₁^9`) at `N = 48`!
      have hrad_q1 : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ≤
          q₁ ^ 2 * q₂ * q₀ := by
        have hM_pos : 0 < (q₁ - 1) * q₁ * q₂ * q₀ :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hq₁_p.two_le; omega) hq₁_p.pos) hq₂_p.pos) hq₀_p.pos
        have h1 : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ≤
            (q₁ - 1) * q₁ * q₂ * q₀ := by
          refine radical_le_of_prime_dvd_me3 hM_pos fun r hr hd ↦ ?_
          rw [one_mul] at hd
          rcases hr.dvd_mul.mp hd with h1 | hq1p
          · rcases hr.dvd_mul.mp h1 with hqm1 | hrσ
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 q₁) q₂) q₀
            · rw [hσ1_fac.1] at hrσ
              rcases hr.dvd_mul.mp hrσ with h2' | h0'
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h2') _) q₀
              · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h0') _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _) q₂) q₀
        have h2 : (q₁ - 1) * q₁ ≤ q₁ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q₁ (Nat.sub_le q₁ 1)
        exact le_trans h1 (Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right q₂ h2))
      have habc := abc_nat_pow_me3 K hABC 48 Nat.one_pos
        (Nat.mul_pos (by have := hq₁_p.two_le; omega) hσ1_pos)
        (one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)) (Nat.coprime_one_left _) hrad_q1 (by decide)
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at habc
      have hq1_334 : (q₁ : ℝ) ^ 334 < M₄₈ ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49 := by
        have h9 : (q₁ : ℝ) ^ 432 ≤ ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 48 := by
          rw [Nat.cast_pow, ← pow_mul]
          exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
        have hcomb : (q₁ : ℝ) ^ 334 * (q₁ : ℝ) ^ 98 <
            (M₄₈ ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49) * (q₁ : ℝ) ^ 98 := by
          calc (q₁ : ℝ) ^ 334 * (q₁ : ℝ) ^ 98 = (q₁ : ℝ) ^ 432 := by ring
            _ ≤ ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 48 := h9
            _ < K (1 / 48) ^ 48 * ((q₁ ^ 2 * q₂ * q₀ : ℕ) : ℝ) ^ 49 := habc
            _ ≤ M₄₈ ^ 48 * ((q₁ : ℝ) ^ 2 * (q₂ : ℝ) * (q₀ : ℝ)) ^ 49 := by
                push_cast
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK48_pos.le (le_max_left _ _) 48)
                  (by positivity)
            _ = (M₄₈ ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49) * (q₁ : ℝ) ^ 98 := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      -- Combine `q₁^334 < M₄₈^48 * q₂^49 * q₀^49` with `q₂^189 < M₄₈^48 * q₀^49`!
      -- `q₁^(334 * 189) = q₁^63126 < M₄₈^(48*189 + 48*49) * q₀^(49*189 + 49*49) = M₄₈^11424 * q₀^11662`!
      -- Compare `11662 / 63126 = 0.1847 < 5/24 = 0.2083`!! (`5 * 63126 = 315630 > 279888 = 24 * 11662`!)
      have hq1_24 : (q₁ : ℝ) ^ 24 < M₄₈ ^ 16 * (q₀ : ℝ) ^ 5 := by
        refine lt_of_pow_lt_pow_left₀ 2630 (by positivity) ?_
        have hL : ((q₁ : ℝ) ^ 24) ^ 2630 ≤ (q₁ : ℝ) ^ 63126 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
        have h1 := pow_lt_pow_left₀ hq1_334 (by positivity) (by decide : 189 ≠ 0)
        have h2 := pow_lt_pow_left₀ hq2_189 (by positivity) (by decide : 49 ≠ 0)
        have h3 : (q₁ : ℝ) ^ 63126 < M₄₈ ^ 11424 * (q₀ : ℝ) ^ 11662 := by
          calc (q₁ : ℝ) ^ 63126 = ((q₁ : ℝ) ^ 334) ^ 189 := by ring
            _ < (M₄₈ ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49) ^ 189 := h1
            _ = M₄₈ ^ (48 * 189) * ((q₂ : ℝ) ^ 189) ^ 49 * (q₀ : ℝ) ^ (49 * 189) := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 49 189]
            _ < M₄₈ ^ (48 * 189) * (M₄₈ ^ 48 * (q₀ : ℝ) ^ 49) ^ 49 * (q₀ : ℝ) ^ (49 * 189) :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2 (by positivity)) (by positivity)
            _ = M₄₈ ^ 11424 * (q₀ : ℝ) ^ 11662 := by
                rw [mul_pow, ← pow_mul, ← pow_mul]
                have hM : M₄₈ ^ (48 * 189) * M₄₈ ^ (48 * 49) = M₄₈ ^ 11424 := by rw [← pow_add]
                have hq : (q₀ : ℝ) ^ (49 * 49) * (q₀ : ℝ) ^ (49 * 189) = (q₀ : ℝ) ^ 11662 := by rw [← pow_add]
                calc M₄₈ ^ (48 * 189) * (M₄₈ ^ (48 * 49) * (q₀ : ℝ) ^ (49 * 49)) * (q₀ : ℝ) ^ (49 * 189)
                    = (M₄₈ ^ (48 * 189) * M₄₈ ^ (48 * 49)) * ((q₀ : ℝ) ^ (49 * 49) * (q₀ : ℝ) ^ (49 * 189)) := by ring
                  _ = M₄₈ ^ 11424 * (q₀ : ℝ) ^ 11662 := by rw [hM, hq]
        have hR : M₄₈ ^ 11424 * (q₀ : ℝ) ^ 11662 ≤ (M₄₈ ^ 16 * (q₀ : ℝ) ^ 5) ^ 2630 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          exact mul_le_mul (pow_le_pow_right₀ hM48_1 (by decide))
            (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide))
            (by positivity) (by positivity)
        exact lt_of_le_of_lt hL (lt_of_lt_of_le h3 hR)
      exact lt_of_lt_of_le (hfrom_q1_24 hq1_24)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    · -- `e₁ ∈ {1, 2, 3}`! First check `a₀ = 0`, then `a₀ ≥ 1`!
      by_cases ha0_0 : a₀ = 0
      · have hσ1_q2 : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ := by
          have h := hσ1_fac.1; rw [ha0_0, pow_zero, mul_one] at h; exact h
        by_cases ha2_2 : 2 ≤ a₂
        · have hbd := e0_three_q2_ndvd_g_a0_zero_rad_me3 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
            hq₀ hp_dvd he3 hndvd_g hσ1_q2 (Or.inl ha2_2)
          exact lt_of_lt_of_le hbd (max_le
            (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        · have ha2_1 : a₂ = 1 := by
            by_contra hne
            have h0 : a₂ = 0 := by omega
            rw [h0, pow_zero] at hσ1_q2
            have := pow_lt_sigma_me3 hq₁_p (by omega : 1 ≤ 2 * e₁)
            have := Nat.one_le_pow (2 * e₁) q₁ hq₁_p.pos
            omega
          rw [ha2_1, pow_one] at hσ1_q2
          have hq1_2_lt : q₁ ^ 2 < q₂ :=
            lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega))
              (hσ1_q2 ▸ pow_lt_sigma_me3 hq₁_p (by omega))
          -- `q₁^2 < q₂` AND `q₂^189 < M₄₈^48 * q₀^49` ⇒ `q₁^378 < M₄₈^48 * q₀^49` ⇒ `q₁^24 < M₄₈^16 * q₀^5`!
          have hq1_24 : (q₁ : ℝ) ^ 24 < M₄₈ ^ 16 * (q₀ : ℝ) ^ 5 := by
            refine lt_of_pow_lt_pow_left₀ 15 (by positivity) ?_
            have hL : ((q₁ : ℝ) ^ 24) ^ 15 ≤ (q₁ : ℝ) ^ 378 := by
              rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
            have h1 : (q₁ : ℝ) ^ 378 < (q₂ : ℝ) ^ 189 := by
              have hq1_2r : (q₁ : ℝ) ^ 2 < (q₂ : ℝ) := by exact_mod_cast hq1_2_lt
              simpa only [← pow_mul] using pow_lt_pow_left₀ hq1_2r (by positivity) (by decide : 189 ≠ 0)
            have hR : M₄₈ ^ 48 * (q₀ : ℝ) ^ 49 ≤ (M₄₈ ^ 16 * (q₀ : ℝ) ^ 5) ^ 15 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              exact mul_le_mul (pow_le_pow_right₀ hM48_1 (by decide))
                (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide))
                (by positivity) (by positivity)
            exact lt_of_le_of_lt hL (lt_trans h1 (lt_of_lt_of_le hq2_189 hR))
          exact lt_of_lt_of_le (hfrom_q1_24 hq1_24)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      · -- `a₀ ≥ 1` and `e₁ ∈ {1, 2, 3}`!
        have hσ1_lt_q2 : σ 1 (q₁ ^ (2 * e₁)) < 2 * q₂ ^ (2 * e₁) := by
          have h1 := sigma_lt_two_mul_pow_me3 (q := q₁) (k := 2 * e₁) hq₁_p
          have h2 : q₁ ^ (2 * e₁) < q₂ ^ (2 * e₁) := Nat.pow_lt_pow_left hq₁₂ (by omega)
          omega
        -- Check `2 * q₂ ^ 6 < 2 * M₄₈^(48*6/189) * q₀^(294/189)` ⇒ if `a₀ ≥ 2`, `q₀^2 < 2 * q₂^6` bounds `q₀`!
        by_cases ha0_ge2 : 2 ≤ a₀
        · have hq02_lt : q₀ ^ 2 < 2 * q₂ ^ 6 := by
            have h1 : q₀ ^ 2 ≤ q₂ ^ a₂ * q₀ ^ a₀ :=
              le_trans (Nat.pow_le_pow_right hq₀_p.pos ha0_ge2)
                (Nat.le_mul_of_pos_left _ (pow_pos hq₂_p.pos a₂))
            have h2 : q₂ ^ (2 * e₁) ≤ q₂ ^ 6 := Nat.pow_le_pow_right hq₂_p.pos (by omega)
            rw [← hσ1_fac.1] at h1; omega
          have hq0_lt : (q₀ : ℝ) < 2 * M₄₈ ^ 72 := by
            have hpow := pow_lt_pow_left₀ (by exact_mod_cast hq02_lt : (q₀ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ 6)
              (by positivity) (by decide : 63 ≠ 0)
            have hq2_sq := pow_lt_pow_left₀ hq2_189 (by positivity) (by decide : 2 ≠ 0)
            have hcomb : (q₀ : ℝ) ^ 28 * (q₀ : ℝ) ^ 98 < (2 * M₄₈ ^ 72) ^ 28 * (q₀ : ℝ) ^ 98 := by
              calc (q₀ : ℝ) ^ 28 * (q₀ : ℝ) ^ 98 = ((q₀ : ℝ) ^ 2) ^ 63 := by ring
                _ < (2 * (q₂ : ℝ) ^ 6) ^ 63 := hpow
                _ = 2 ^ 63 * ((q₂ : ℝ) ^ 189) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul]
                _ < 2 ^ 63 * (M₄₈ ^ 48 * (q₀ : ℝ) ^ 49) ^ 2 :=
                    mul_lt_mul_of_pos_left hq2_sq (by positivity)
                _ = (2 ^ 63 * M₄₈ ^ 96) * (q₀ : ℝ) ^ 98 := by
                    rw [mul_pow, ← pow_mul, ← pow_mul]; ac_rfl
                _ ≤ (2 ^ 28 * M₄₈ ^ (72 * 28)) * (q₀ : ℝ) ^ 98 := by
                    have h10 : (10 : ℝ) < M₄₈ := lt_of_lt_of_le
                      (by simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 48 (by decide))
                      (le_max_left _ _)
                    have h2_35 : (2 : ℝ) ^ 35 < M₄₈ ^ 12 := by
                      calc (2 : ℝ) ^ 35 < (10 : ℝ) ^ 12 := by norm_num
                        _ < M₄₈ ^ 12 := pow_lt_pow_left₀ h10 (by norm_num) (by decide)
                    have hM : (2 : ℝ) ^ 63 * M₄₈ ^ 96 ≤ 2 ^ 28 * M₄₈ ^ (72 * 28) := by
                      calc (2 : ℝ) ^ 63 * M₄₈ ^ 96 = 2 ^ 28 * (2 ^ 35 * M₄₈ ^ 96) := by
                            rw [← mul_assoc, ← pow_add]
                        _ ≤ 2 ^ 28 * (M₄₈ ^ 12 * M₄₈ ^ 96) :=
                            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_35.le (by positivity))
                              (by positivity)
                        _ = 2 ^ 28 * M₄₈ ^ 108 := by rw [← pow_add]
                        _ ≤ 2 ^ 28 * M₄₈ ^ (72 * 28) :=
                            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM48_1 (by decide)) (by positivity)
                    exact mul_le_mul_of_nonneg_right hM (by positivity)
                _ = (2 * M₄₈ ^ 72) ^ 28 * (q₀ : ℝ) ^ 98 := by rw [mul_pow, ← pow_mul]
            exact lt_of_pow_lt_pow_left₀ 28 (by positivity) (lt_of_mul_lt_mul_right hcomb (by positivity))
          exact lt_of_lt_of_le (hq0_rad_bound hq0_lt)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        · -- `a₀ = 1` and `e₁ ∈ {1, 2, 3}`!
          have ha0_1 : a₀ = 1 := by omega
          -- Check `a₂ = 0`: `σ(q₁^(2 e₁)) = q₀` ⇒ `q₀ ≡ 1 [MOD q₁]` ⇒ `q₁ ∣ Φ₇(q₀) ≡ 7`, contradicting `q₁ ≠ 7`!
          have ha2_pos : 1 ≤ a₂ := by
            by_contra h0
            have ha2_0 : a₂ = 0 := by omega
            have hq0_eq : σ 1 (q₁ ^ (2 * e₁)) = q₀ := by
              have h := hσ1_fac.1; rw [ha2_0, ha0_1, pow_zero, pow_one, one_mul] at h; exact h
            have hq0_mod1 : q₀ % q₁ = 1 := by rw [← hq0_eq, sigma_prime_pow_mod_self_me3 hq₁_p]
            have hq1_dvd7 : q₁ ∣ 7 := by
              have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
              have hq1_phi7 : q₁ ∣ σ 1 (q₀ ^ 6) := by
                have h := dvd_trans hq1_dvd_g hstruct.2.2.2.2.2.2.1; rwa [he3] at h
              rw [sigma_one_prime_pow hq₀_p] at hq1_phi7
              have : Fact q₁.Prime := ⟨hq₁_p⟩
              have hz : ((∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) = 0 :=
                (ZMod.natCast_eq_zero_iff _ _).mpr hq1_phi7
              have hq0_z : (q₀ : ZMod q₁) = 1 := by
                have : q₀ % q₁ = 1 % q₁ := by rw [hq0_mod1, Nat.mod_eq_of_lt hq₁_p.one_lt]
                exact_mod_cast (ZMod.natCast_eq_natCast_iff' q₀ 1 q₁).mpr this
              rw [Nat.cast_sum] at hz
              simp only [Nat.cast_pow, hq0_z, one_pow, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, mul_one] at hz
              exact (ZMod.natCast_eq_zero_iff 7 q₁).mp hz
            exact hq₁_ne7 ((Nat.prime_dvd_prime_iff_eq hq₁_p (by decide : Nat.Prime 7)).mp hq1_dvd7)
          -- Note `q₂ ^ a₂ * q₀ = σ(q₁^(2 e₁)) < 2 * q₂^(2 e₁)`.
          have hq0_lt_2q2 : q₀ * q₂ ^ a₂ < 2 * q₂ ^ (2 * e₁) := by
            rw [mul_comm, ← pow_one q₀, ← ha0_1, ← hσ1_fac.1]; exact hσ1_lt_q2
          -- If `2 * e₁ - a₂ ≤ 3`: `q₀ < 2 * q₂^3` ⇒ `q₀^63 < 2^63 * M₄₈^48 * q₀^49` ⇒ `q₀^14` bounded!
          by_cases hgap3 : 2 * e₁ ≤ a₂ + 3
          · have hq0_lt_q23 : q₀ < 2 * q₂ ^ 3 := by
              have h1 : q₂ ^ (2 * e₁) ≤ q₂ ^ (a₂ + 3) := Nat.pow_le_pow_right hq₂_p.pos hgap3
              have h2 : q₀ * q₂ ^ a₂ < (2 * q₂ ^ 3) * q₂ ^ a₂ := by
                calc q₀ * q₂ ^ a₂ < 2 * q₂ ^ (2 * e₁) := hq0_lt_2q2
                  _ ≤ 2 * q₂ ^ (a₂ + 3) := Nat.mul_le_mul_left 2 h1
                  _ = (2 * q₂ ^ 3) * q₂ ^ a₂ := by rw [pow_add]; ring
              exact Nat.lt_of_mul_lt_mul_right h2
            have hq0_lt : (q₀ : ℝ) < 2 * M₄₈ ^ 72 := by
              have h10 : (10 : ℝ) < M₄₈ := lt_of_lt_of_le
                (by simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 48 (by decide))
                (le_max_left _ _)
              have hpow := pow_lt_pow_left₀ (by exact_mod_cast hq0_lt_q23 : (q₀ : ℝ) < 2 * (q₂ : ℝ) ^ 3)
                (by positivity) (by decide : 63 ≠ 0)
              have hcomb : (q₀ : ℝ) ^ 14 * (q₀ : ℝ) ^ 49 < (2 * M₄₈ ^ 72) ^ 14 * (q₀ : ℝ) ^ 49 := by
                have h2_49 : (2 : ℝ) ^ 49 < M₄₈ ^ 16 := by
                  calc (2 : ℝ) ^ 49 < (10 : ℝ) ^ 16 := by norm_num
                    _ < M₄₈ ^ 16 := pow_lt_pow_left₀ h10 (by norm_num) (by decide)
                calc (q₀ : ℝ) ^ 14 * (q₀ : ℝ) ^ 49 = (q₀ : ℝ) ^ 63 := by rw [← pow_add]
                  _ < (2 * (q₂ : ℝ) ^ 3) ^ 63 := hpow
                  _ = 2 ^ 63 * (q₂ : ℝ) ^ 189 := by rw [mul_pow, ← pow_mul]
                  _ < 2 ^ 63 * (M₄₈ ^ 48 * (q₀ : ℝ) ^ 49) := mul_lt_mul_of_pos_left hq2_189 (by positivity)
                  _ = (2 ^ 14 * (2 ^ 49 * M₄₈ ^ 48)) * (q₀ : ℝ) ^ 49 := by
                      have h2 : (2 : ℝ) ^ 63 = (2 : ℝ) ^ 14 * (2 : ℝ) ^ 49 := by rw [← pow_add]
                      rw [h2]; ac_rfl
                  _ ≤ (2 ^ 14 * (M₄₈ ^ 16 * M₄₈ ^ 48)) * (q₀ : ℝ) ^ 49 :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right h2_49.le (by positivity)) (by positivity)) (by positivity)
                  _ = (2 ^ 14 * M₄₈ ^ 64) * (q₀ : ℝ) ^ 49 := by rw [← pow_add]
                  _ ≤ (2 * M₄₈ ^ 72) ^ 14 * (q₀ : ℝ) ^ 49 := by
                      rw [mul_pow, ← pow_mul]
                      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                        (pow_le_pow_right₀ hM48_1 (by decide)) (by positivity)) (by positivity)
              exact lt_of_pow_lt_pow_left₀ 14 (by positivity) (lt_of_mul_lt_mul_right hcomb (by positivity))
            exact lt_of_lt_of_le (hq0_rad_bound hq0_lt)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
          · -- Remaining: `e₁ = 3` (`2 * e₁ = 6`) and `a₂ ∈ {1, 2}`!
            have he1_3 : e₁ = 3 := by omega
            have ha2_le2 : a₂ ≤ 2 := by omega
            rcases (by omega : a₂ = 1 ∨ a₂ = 2) with ha2_1 | ha2_2
            · -- `e₁ = 3, a₂ = 1, a₀ = 1`: `q₁^6 < q₂ * q₀`, `q₂^27 < M₄₈^7 * q₀^7` ⇒ `q₁^81 < M₄₈^4 * q₀^17`; close via `N = 400`!
              have hq1_6 : q₁ ^ 6 < q₂ * q₀ := by
                have h1 := pow_lt_sigma_me3 hq₁_p (by decide : 1 ≤ 6)
                have h2 := hσ1_fac.1
                rw [he1_3, ha2_1, ha0_1, pow_one, pow_one] at h2
                rw [← h2]; exact h1
              have hq2_27 : (q₂ : ℝ) ^ 27 < M₄₈ ^ 7 * (q₀ : ℝ) ^ 7 := by
                refine lt_of_pow_lt_pow_left₀ 7 (by positivity) ?_
                calc ((q₂ : ℝ) ^ 27) ^ 7 = (q₂ : ℝ) ^ 189 := by ring
                  _ < M₄₈ ^ 48 * (q₀ : ℝ) ^ 49 := hq2_189
                  _ ≤ M₄₈ ^ 49 * (q₀ : ℝ) ^ 49 :=
                      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM48_1 (by decide)) (by positivity)
                  _ = (M₄₈ ^ 7 * (q₀ : ℝ) ^ 7) ^ 7 := by ring
              have hq1_81 : (q₁ : ℝ) ^ 81 < M₄₈ ^ 4 * (q₀ : ℝ) ^ 17 := by
                refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
                have h1 := pow_lt_pow_left₀ (by exact_mod_cast hq1_6 : (q₁ : ℝ) ^ 6 < (q₂ : ℝ) * (q₀ : ℝ))
                  (by positivity) (by decide : 27 ≠ 0)
                calc ((q₁ : ℝ) ^ 81) ^ 2 = ((q₁ : ℝ) ^ 6) ^ 27 := by ring
                  _ < ((q₂ : ℝ) * (q₀ : ℝ)) ^ 27 := h1
                  _ = (q₂ : ℝ) ^ 27 * (q₀ : ℝ) ^ 27 := mul_pow _ _ 27
                  _ < (M₄₈ ^ 7 * (q₀ : ℝ) ^ 7) * (q₀ : ℝ) ^ 27 :=
                      mul_lt_mul_of_pos_right hq2_27 (by positivity)
                  _ = M₄₈ ^ 7 * (q₀ : ℝ) ^ 34 := by ring
                  _ ≤ M₄₈ ^ 8 * (q₀ : ℝ) ^ 34 :=
                      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM48_1 (by decide)) (by positivity)
                  _ = (M₄₈ ^ 4 * (q₀ : ℝ) ^ 17) ^ 2 := by ring
              set M₄₀₀ : ℝ := max (K (1 / 400)) 1
              have hM400_1 : (1 : ℝ) ≤ M₄₀₀ := le_max_right _ _
              have hK400_pos : 0 < K (1 / 400) := (hABC (1 / 400) (by norm_num)).1
              have hsharp := e0_three_q2_not_dvd_g_sharp_abc K hABC 400 (by decide) hodd hperf P hα1
                hq₁₂.ne (lt_trans hq₁₂ hq₂₀).ne hq₂₀.ne hpf_d hq₀ hp_dvd he3 hndvd_g
              rw [show ((400 : ℕ) : ℝ) = 400 by norm_num] at hsharp
              have hpow27 := pow_lt_pow_left₀ hsharp (by positivity) (by decide : 27 ≠ 0)
              have hq1_pow := pow_lt_pow_left₀ hq1_81 (by positivity) (by decide : 401 ≠ 0)
              have hq2_pow := pow_lt_pow_left₀ hq2_27 (by positivity) (by decide : 401 ≠ 0)
              have hq0_636 : (q₀ : ℝ) ^ 636 <
                  (4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) * M₄₈ ^ (11 * 401) := by
                have hcomb : (q₀ : ℝ) ^ 636 * (q₀ : ℝ) ^ 9624 <
                    ((4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) * M₄₈ ^ (11 * 401)) * (q₀ : ℝ) ^ 9624 := by
                  calc (q₀ : ℝ) ^ 636 * (q₀ : ℝ) ^ 9624 = ((q₀ : ℝ) ^ (400 - 20)) ^ 27 := by
                        rw [← pow_add, ← pow_mul]
                    _ < ((4 : ℝ) ^ 401 * K (1 / 400) ^ 1200 * (q₁ : ℝ) ^ 1203 * (q₂ : ℝ) ^ 401) ^ 27 := hpow27
                    _ = (4 : ℝ) ^ (401 * 27) * K (1 / 400) ^ (1200 * 27) *
                          ((q₁ : ℝ) ^ 81) ^ 401 * ((q₂ : ℝ) ^ 27) ^ 401 := by
                        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
                          ← pow_mul, ← pow_mul]
                    _ ≤ (4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) *
                          ((q₁ : ℝ) ^ 81) ^ 401 * ((q₂ : ℝ) ^ 27) ^ 401 :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ hK400_pos.le (le_max_left _ _) _) (by positivity))
                          (by positivity)) (by positivity)
                    _ < (4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) *
                          (M₄₈ ^ 4 * (q₀ : ℝ) ^ 17) ^ 401 * (M₄₈ ^ 7 * (q₀ : ℝ) ^ 7) ^ 401 :=
                        mul_lt_mul'' (mul_lt_mul_of_pos_left hq1_pow (by positivity)) hq2_pow
                          (by positivity) (by positivity)
                    _ = ((4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) * M₄₈ ^ (11 * 401)) *
                          (q₀ : ℝ) ^ 9624 := by
                        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
                        have hM : M₄₈ ^ (4 * 401) * M₄₈ ^ (7 * 401) = M₄₈ ^ (11 * 401) := by
                          rw [← pow_add]
                        have hq : (q₀ : ℝ) ^ (17 * 401) * (q₀ : ℝ) ^ (7 * 401) = (q₀ : ℝ) ^ 9624 := by
                          rw [← pow_add]
                        calc (4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) *
                              (M₄₈ ^ (4 * 401) * (q₀ : ℝ) ^ (17 * 401)) *
                              (M₄₈ ^ (7 * 401) * (q₀ : ℝ) ^ (7 * 401))
                            = ((4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) *
                                (M₄₈ ^ (4 * 401) * M₄₈ ^ (7 * 401))) *
                                ((q₀ : ℝ) ^ (17 * 401) * (q₀ : ℝ) ^ (7 * 401)) := by ac_rfl
                          _ = ((4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) * M₄₈ ^ (11 * 401)) *
                                (q₀ : ℝ) ^ 9624 := by rw [hM, hq]
                exact lt_of_mul_lt_mul_right hcomb (by positivity)
              have hq0_3 : (q₀ : ℝ) ^ 3 < (4 : ℝ) ^ 3264 * M₄₈ ^ 14000 * M₄₀₀ ^ 28800 := by
                refine lt_of_pow_lt_pow_left₀ 212 (by positivity) ?_
                have hL : ((q₀ : ℝ) ^ 3) ^ 212 = (q₀ : ℝ) ^ 636 := by rw [← pow_mul]
                have hR : (4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) * M₄₈ ^ (11 * 401) ≤
                    ((4 : ℝ) ^ 3264 * M₄₈ ^ 14000 * M₄₀₀ ^ 28800) ^ 212 := by
                  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
                  calc (4 : ℝ) ^ (401 * 27) * M₄₀₀ ^ (1200 * 27) * M₄₈ ^ (11 * 401)
                      = (4 : ℝ) ^ (401 * 27) * M₄₈ ^ (11 * 401) * M₄₀₀ ^ (1200 * 27) := by ac_rfl
                    _ ≤ (4 : ℝ) ^ (3264 * 212) * M₄₈ ^ (14000 * 212) * M₄₀₀ ^ (28800 * 212) :=
                        mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide))
                          (pow_le_pow_right₀ hM48_1 (by decide)) (by positivity) (by positivity))
                          (pow_le_pow_right₀ hM400_1 (by decide)) (by positivity) (by positivity)
                rw [hL]; exact lt_of_lt_of_le hq0_636 hR
              have hrad_lt : radical P.index < q₀ ^ 3 := by
                have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
                  unfold radical
                  rw [hpf_d, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
                    Finset.prod_singleton, mul_assoc]
                rw [hrad_eq]
                calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ :=
                      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀) hq₀_p.pos
                  _ = q₀ ^ 3 := by ring
              exact lt_of_lt_of_le (lt_trans (by exact_mod_cast hrad_lt) hq0_3)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            · -- `e₁ = 3, a₂ = 2, a₀ = 1`: check `b₀` in `σ(q₂^6) = q₁^b₁ * q₀^b₀`!
              set b₁ : ℕ := (σ 1 (q₂ ^ 6)).factorization q₁
              set b₀ : ℕ := (σ 1 (q₂ ^ 6)).factorization q₀
              by_cases hb0_0 : b₀ = 0
              · have hσ2_q1 : ∑ s ∈ Finset.range 7, q₂ ^ s = 1 * q₁ ^ b₁ := by
                  rw [one_mul, ← sigma_one_prime_pow hq₂_p]
                  have h := hσ2_fac.1; rw [hb0_0, pow_zero, mul_one] at h; exact h
                have hb1_ge3 : 3 ≤ b₁ := by
                  by_contra hlt
                  have hb1_2 : b₁ ≤ 2 := by omega
                  have h1 : q₁ ^ b₁ ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq₁_p.pos hb1_2
                  have h2 : q₁ ^ 2 < q₂ ^ 2 := Nat.pow_lt_pow_left hq₁₂ (by decide)
                  have h3 : q₂ ^ 6 < σ 1 (q₂ ^ 6) := pow_lt_sigma_me3 hq₂_p (by decide)
                  have h4 : q₂ ^ 2 ≤ q₂ ^ 6 := Nat.pow_le_pow_right hq₂_p.pos (by decide)
                  rw [← sigma_one_prime_pow hq₂_p, one_mul] at hσ2_q1; omega
                have hbd := geom_sum_eq_c_mul_prime_pow_ge2_a_ge5_abc_me3 K hABC hq₂_p hq₁_p
                  (by decide : 5 ≤ 7) le_rfl le_rfl (by omega : 2 ≤ b₁) hσ2_q1
                simp only [Nat.cast_one, one_pow, mul_one] at hbd
                have hq₂_lt : (q₂ : ℝ) < K (1 / 12) ^ 24 * 2 ^ 13 := by
                  calc (q₂ : ℝ) ≤ ((q₂ ^ 7 : ℕ) : ℝ) ^ 2 := by
                        rw [Nat.cast_pow, ← pow_mul]; exact le_self_pow₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by decide)
                    _ < K (1 / 12) ^ 24 * 2 ^ 13 := hbd
                have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
                exact lt_of_lt_of_le (e0_three_q2_ndvd_g_from_both_small_me3 K hABC hodd hperf P hα1
                  hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g (by positivity) hq₂_lt)
                  (le_trans (le_max_left _ _) (le_max_right _ _))
              · by_cases hb0_2 : 2 ≤ b₀
                · have hq02_lt : q₀ ^ 2 < 2 * q₂ ^ 6 := by
                    have h1 : q₀ ^ 2 ≤ q₁ ^ b₁ * q₀ ^ b₀ :=
                      le_trans (Nat.pow_le_pow_right hq₀_p.pos hb0_2)
                        (Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos b₁))
                    rw [← hσ2_fac.1] at h1
                    have := sigma_lt_two_mul_pow_me3 (q := q₂) (k := 6) hq₂_p; omega
                  have hq0_lt : (q₀ : ℝ) < 2 * M₄₈ ^ 72 := by
                    have h10 : (10 : ℝ) < M₄₈ := lt_of_lt_of_le
                      (by simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 48 (by decide))
                      (le_max_left _ _)
                    have hpow := pow_lt_pow_left₀ (by exact_mod_cast hq02_lt : (q₀ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ 6)
                      (by positivity) (by decide : 63 ≠ 0)
                    have hq2_sq := pow_lt_pow_left₀ hq2_189 (by positivity) (by decide : 2 ≠ 0)
                    have hcomb : (q₀ : ℝ) ^ 28 * (q₀ : ℝ) ^ 98 < (2 * M₄₈ ^ 72) ^ 28 * (q₀ : ℝ) ^ 98 := by
                      have h2_35 : (2 : ℝ) ^ 35 < M₄₈ ^ 12 := by
                        calc (2 : ℝ) ^ 35 < (10 : ℝ) ^ 12 := by norm_num
                          _ < M₄₈ ^ 12 := pow_lt_pow_left₀ h10 (by norm_num) (by decide)
                      calc (q₀ : ℝ) ^ 28 * (q₀ : ℝ) ^ 98 = ((q₀ : ℝ) ^ 2) ^ 63 := by ring
                        _ < (2 * (q₂ : ℝ) ^ 6) ^ 63 := hpow
                        _ = 2 ^ 63 * ((q₂ : ℝ) ^ 189) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul]
                        _ < 2 ^ 63 * (M₄₈ ^ 48 * (q₀ : ℝ) ^ 49) ^ 2 :=
                            mul_lt_mul_of_pos_left hq2_sq (by positivity)
                        _ = (2 ^ 28 * (2 ^ 35 * M₄₈ ^ 96)) * (q₀ : ℝ) ^ 98 := by
                            rw [mul_pow, ← pow_mul, ← pow_mul]
                            have h2 : (2 : ℝ) ^ 63 = (2 : ℝ) ^ 28 * (2 : ℝ) ^ 35 := by rw [← pow_add]
                            rw [h2]; ac_rfl
                        _ ≤ (2 ^ 28 * (M₄₈ ^ 12 * M₄₈ ^ 96)) * (q₀ : ℝ) ^ 98 :=
                            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                              (mul_le_mul_of_nonneg_right h2_35.le (by positivity)) (by positivity)) (by positivity)
                        _ = (2 ^ 28 * M₄₈ ^ 108) * (q₀ : ℝ) ^ 98 := by rw [← pow_add]
                        _ ≤ (2 * M₄₈ ^ 72) ^ 28 * (q₀ : ℝ) ^ 98 := by
                            rw [mul_pow, ← pow_mul]
                            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                              (pow_le_pow_right₀ hM48_1 (by decide)) (by positivity)) (by positivity)
                    exact lt_of_pow_lt_pow_left₀ 28 (by positivity) (lt_of_mul_lt_mul_right hcomb (by positivity))
                  exact lt_of_lt_of_le (hq0_rad_bound hq0_lt)
                    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
                · -- `b₀ = 1` and `a₀ = 1` with `e₁ = e₂ = 3` ⇒ impossible by `omega_three_q0_max_equal_small_exps_impossible_pure_nat`!
                  exfalso
                  have hb0_1 : b₀ = 1 := by omega
                  have hσ1_eq : σ 1 (q₁ ^ (2 * 3)) = q₂ ^ a₂ * q₀ := by
                    have h := hσ1_fac.1; rw [he1_3, ha0_1, pow_one] at h; exact h
                  have hσ2_eq : σ 1 (q₂ ^ (2 * 3)) = q₁ ^ b₁ * q₀ := by
                    have h := hσ2_fac.1; rw [hb0_1, pow_one] at h; exact h
                  exact omega_three_q0_max_equal_small_exps_impossible_pure_nat
                    hq₁_p hq₂_p hq₀_p hq₁₂ hq₂₀ (Or.inr (Or.inr rfl)) hσ1_eq hσ2_eq

/-- **[Block 0 — Thm 4b: Complete `0 Poly` Closure of `e₀ = 3, q₀ = q_max, ¬ q₂ ∣ g` (`EffectiveABC` Alone)]**:
Under `EffectiveABCConjectureStmt K` alone, closes every OPN with `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}`
(`q₁ < q₂ < q₀`), `e₀ = 3`, `¬ q₂ ∣ g`, and EITHER `q₂ ^ 2 < 2 * q₀` OR
`P.m.factorization q₂ = 1 ∧ (σ 1 (q₂ ^ 2)).factorization q₁ ≤ 2`. -/
theorem lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        ¬ q₂ ∣ eulerGeneratorCofactor P q₀ →
        (q₂ ^ 2 < 2 * q₀ ∨ (P.m.factorization q₂ = 1 ∧ (σ 1 (q₂ ^ 2)).factorization q₁ ≤ 2)) →
        n < B := by
  -- Collect a single uniform radical bound `R_u` covering every branch.
  set M₂₁ : ℝ := max (K (1 / 21)) 1
  set M₂₄ : ℝ := max (K (1 / 24)) 1
  set M₄₂ : ℝ := max (K (1 / 42)) 1
  set M₄₈ : ℝ := max (K (1 / 48)) 1
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  set M₁₇₀ : ℝ := max (K (1 / 170)) 1
  set M₄₀₀ : ℝ := max (K (1 / 400)) 1
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  let B_rad_real : ℝ :=
    max (M₉₆ ^ 36)
      (max (M₉₆ ^ 13)
        (max (M₄₈₀ ^ 745)
          (max (M₂₄ ^ 15)
            (max (((4 : ℝ) ^ 86 * M₄₂ ^ 252 * (1093 : ℝ) ^ 258 * 2 ^ 43) ^ 3)
              (max (((4 : ℝ) ^ 22 * M₂₁ ^ 63 * (max (K (1 / 12) ^ 24 * 2 ^ 13) (M₂₄ ^ 5)) ^ 88) ^ 3)
                (max ((4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 2 ^ 1197)
                  (max ((2 * M₄₈ ^ 72) ^ 3)
                    ((4 : ℝ) ^ 3264 * M₄₈ ^ 14000 * M₄₀₀ ^ 28800))))))))
  obtain ⟨R_u, hR_u⟩ := exists_nat_gt B_rad_real
  obtain ⟨B_fin, hB_fin⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_u
  refine ⟨B_fin, fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g hhyp ↦ ?_⟩
  have hfrom_rad : (radical P.index : ℝ) < B_rad_real → n < B_fin := fun hr ↦
    hB_fin n hodd hperf P (Nat.cast_lt.mp (lt_trans hr hR_u)).le
  have hB1 : M₉₆ ^ 36 ≤ B_rad_real := le_max_left _ _
  have hB2 : M₉₆ ^ 13 ≤ B_rad_real := le_max_of_le_right (le_max_left _ _)
  have hB3 : M₄₈₀ ^ 745 ≤ B_rad_real := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hB5 : ((4 : ℝ) ^ 86 * M₄₂ ^ 252 * (1093 : ℝ) ^ 258 * 2 ^ 43) ^ 3 ≤ B_rad_real :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  have hB6 : ((4 : ℝ) ^ 22 * M₂₁ ^ 63 * (max (K (1 / 12) ^ 24 * 2 ^ 13) (M₂₄ ^ 5)) ^ 88) ^ 3 ≤ B_rad_real :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  have hB7 : (4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 2 ^ 1197 ≤ B_rad_real :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))
  have hB8 : (2 * M₄₈ ^ 72) ^ 3 ≤ B_rad_real :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))
  have hB9 : (4 : ℝ) ^ 3264 * M₄₈ ^ 14000 * M₄₀₀ ^ 28800 ≤ B_rad_real :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))))
  have hB6_12 : ((4 : ℝ) ^ 22 * M₂₁ ^ 63 * (K (1 / 12) ^ 24 * 2 ^ 13) ^ 88) ^ 3 ≤ B_rad_real := by
    have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
    exact le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 88) (by positivity)) 3) hB6
  have hB6_24 : ((4 : ℝ) ^ 22 * M₂₁ ^ 63 * (M₂₄ ^ 5) ^ 88) ^ 3 ≤ B_rad_real :=
    le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 88) (by positivity)) 3) hB6
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_me3 hodd P hα1 hq₀ hp_dvd
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₀_pos : 0 < q₀ := hq₀_p.pos
  have hq₁_pos : 0 < q₁ := hq₁_p.pos
  have hq₂_pos : 0 < q₂ := hq₂_p.pos
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors hq₁_d)
  have hq₂_odd : Odd q₂ := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors hq₂_d)
  obtain ⟨hq₁_m, he₁_pos⟩ := prime_mem_m_of_mem_index_me3 P hq₁_d
  obtain ⟨hq₂_m, he₂_pos⟩ := prime_mem_m_of_mem_index_me3 P hq₂_d
  set g : ℕ := eulerGeneratorCofactor P q₀
  set e₁ : ℕ := P.m.factorization q₁
  set e₂ : ℕ := P.m.factorization q₂
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hg_dvd_σ0 : g ∣ σ 1 (q₀ ^ 6) := by have h := hstruct.2.2.2.2.2.2.1; rw [he3] at h; exact h
  -- First discharge `g = 1` and `g = 7` immediately!
  by_cases hg1 : g = 1
  · exact hfrom_rad (lt_of_lt_of_le
      (alpha_one_omega_three_e0_three_g1_complete_abc K hABC n hodd hperf P hα1
        q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hg1).2 hB1)
  · -- Now `g ≥ 2`, and since `¬ q₂ ∣ g` and `¬ q₀ ∣ g`, `g = q₁ ^ c` (`c ≥ 1`), so `q₁ ∣ g`.
    have hq1_dvd_g : q₁ ∣ g := by
      obtain ⟨r, hr_p, hr_g⟩ := Nat.exists_prime_and_dvd hg1
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hg_dvd_d, (index_pos_me3 P).ne'⟩
      rw [hpf_d] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
      rcases hr_d with rfl | rfl | rfl
      · exact hr_g
      · exact absurd hr_g hndvd_g
      · exact absurd (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hr_g dvd_rfl) hq₀_p.not_dvd_one
    have hq1_phi7 : q₁ ∣ ∑ s ∈ Finset.range 7, q₀ ^ s := by
      rw [← sigma_one_prime_pow hq₀_p]; exact dvd_trans hq1_dvd_g hg_dvd_σ0
    have hq1_ne3 : q₁ ≠ 3 := fun h3 ↦ not_three_dvd_phi7_me3 q₀ (h3 ▸ hq1_phi7)
    by_cases hq1_7 : q₁ = 7
    · -- `q₁ = 7` and `49 ∤ Φ₇(q₀)` forces `g = 7`!
      have hg7 : g = 7 := by
        have hpf_g : g.primeFactors = {7} := by
          ext r; simp only [Nat.mem_primeFactors, Finset.mem_singleton]
          constructor
          · rintro ⟨hr_p, hr_g, _⟩
            have hr_d : r ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hg_dvd_d, (index_pos_me3 P).ne'⟩
            rw [hpf_d] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
            rcases hr_d with rfl | rfl | rfl
            · exact hq1_7
            · exact absurd hr_g hndvd_g
            · exact absurd (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hr_g dvd_rfl) hq₀_p.not_dvd_one
          · rintro rfl; exact ⟨by decide, hq1_7 ▸ hq1_dvd_g, hg_pos.ne'⟩
        have hg_self : g = 7 ^ g.factorization 7 := by
          have h := Nat.prod_factorization_pow_eq_self hg_pos.ne'
          rw [Finsupp.prod, Nat.support_factorization, hpf_g, Finset.prod_singleton] at h
          exact h.symm
        have hndvd49 : ¬ 49 ∣ g := fun h49 ↦ by
          have h49_σ : 49 ∣ σ 1 (q₀ ^ 6) := dvd_trans h49 hg_dvd_σ0
          rw [sigma_one_prime_pow hq₀_p] at h49_σ
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h49_σ
          exact not_49_dvd_phi7_pure_nat q₀ (by convert h49_σ using 1; ring)
        have hge1 : 1 ≤ g.factorization 7 :=
          ((by decide : Nat.Prime 7).dvd_iff_one_le_factorization hg_pos.ne').mp (hq1_7 ▸ hq1_dvd_g)
        have hlt2 : g.factorization 7 < 2 := by
          by_contra h2
          exact hndvd49 (by rw [hg_self]; exact dvd_trans (by decide : 49 ∣ 7 ^ 2) (Nat.pow_dvd_pow 7 (by omega)))
        rw [hg_self, show g.factorization 7 = 1 by omega, pow_one]
      exact hfrom_rad (lt_of_lt_of_le
        (alpha_one_omega_three_e0_three_g7_complete_abc K hABC n hodd hperf P hα1
          q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hg7).2 hB2)
    · -- Now `q₁ ≠ 3`, `q₁ ≠ 7`, `q₁ ∣ g ∣ Φ₇(q₀)`. Prepare factorizations of `σ(q₁^(2e₁))` and `σ(q₂^(2e₂))`.
      have hσ1_dvd : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
        sigma_other_dvd_index_me3 hodd hperf P hα1 hq₀ hp_dvd hq₁_m (lt_trans hq₁₂ hq₂₀).ne
      have hσ2_dvd : σ 1 (q₂ ^ (2 * e₂)) ∣ P.index :=
        sigma_other_dvd_index_me3 hodd hperf P hα1 hq₀ hp_dvd hq₂_m hq₂₀.ne
      have hσ1_pos : 0 < σ 1 (q₁ ^ (2 * e₁)) := lt_trans (pow_pos hq₁_p.pos _) (pow_lt_sigma_me3 hq₁_p (by omega))
      have hσ2_pos : 0 < σ 1 (q₂ ^ (2 * e₂)) := lt_trans (pow_pos hq₂_p.pos _) (pow_lt_sigma_me3 hq₂_p (by omega))
      have hσ1_ndvd : ¬ q₁ ∣ σ 1 (q₁ ^ (2 * e₁)) := fun hd ↦ by
        have h1 := Nat.dvd_iff_mod_eq_zero.mp hd; rw [sigma_prime_pow_mod_self_me3 hq₁_p] at h1; omega
      have hσ2_ndvd : ¬ q₂ ∣ σ 1 (q₂ ^ (2 * e₂)) := fun hd ↦ by
        have h1 := Nat.dvd_iff_mod_eq_zero.mp hd; rw [sigma_prime_pow_mod_self_me3 hq₂_p] at h1; omega
      have hpf_rot1 : P.index.primeFactors = {q₂, q₀, q₁} := by
        rw [hpf_d]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
          fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
      have hpf_rot2 : P.index.primeFactors = {q₁, q₀, q₂} := by
        rw [hpf_d]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
          fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
      have hσ1_fac := dvd_index_avoid_prime_factor_me3 P hpf_rot1 hq₂₀.ne hσ1_pos hσ1_dvd hσ1_ndvd
      have hσ2_fac := dvd_index_avoid_prime_factor_me3 P hpf_rot2 (lt_trans hq₁₂ hq₂₀).ne hσ2_pos hσ2_dvd hσ2_ndvd
      set a₂ : ℕ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
      set a₀ : ℕ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
      set b₁ : ℕ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
      set b₀ : ℕ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀
      -- Modular miracle: if `1 ≤ b₁` and `Nat.Coprime (2 * e₂ + 1) 7`, then `a₀ = 0`!
      have hcop_imp_a0_zero : 1 ≤ b₁ → Nat.Coprime (2 * e₂ + 1) 7 → a₀ = 0 := fun hb1 hcop7 ↦ by
        have : Fact q₁.Prime := ⟨hq₁_p⟩
        have hq0_pow7 : (q₀ : ZMod q₁) ^ 7 = 1 := by
          have hgeom := one_add_pred_mul_geom_sum_range hq₀_p.one_le 7
          have hcast := congrArg (Nat.cast (R := ZMod q₁)) hgeom
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at hcast
          have hz : ((∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hq1_phi7
          rw [hz, mul_zero, add_zero] at hcast; exact hcast.symm
        have hq0_ne1 : (q₀ : ZMod q₁) ≠ 1 := by
          intro h1
          have hz : ((∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hq1_phi7
          rw [Nat.cast_sum] at hz
          simp only [Nat.cast_pow, h1, one_pow, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one] at hz
          exact hq1_7 ((Nat.prime_dvd_prime_iff_eq hq₁_p (by decide : Nat.Prime 7)).mp
            ((ZMod.natCast_eq_zero_iff 7 q₁).mp hz))
        have hq2_pow : (q₂ : ZMod q₁) ^ (2 * e₂ + 1) = 1 := by
          have hq1_dvd_σ2 : q₁ ∣ σ 1 (q₂ ^ (2 * e₂)) :=
            hσ2_fac.1 ▸ dvd_mul_of_dvd_left (dvd_pow_self q₁ (by omega)) _
          have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂)
          have hcast := congrArg (Nat.cast (R := ZMod q₁)) hgeom
          push_cast at hcast
          have hz : ((σ 1 (q₂ ^ (2 * e₂)) : ℕ) : ZMod q₁) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hq1_dvd_σ2
          rw [hz, mul_zero, add_zero] at hcast; exact hcast.symm
        have hmod1 : (q₂ : ZMod q₁) ^ a₂ * (q₀ : ZMod q₁) ^ a₀ = 1 := by
          have h1 : (q₂ ^ a₂ * q₀ ^ a₀) % q₁ = 1 % q₁ := by
            rw [← hσ1_fac.1, sigma_prime_pow_mod_self_me3 hq₁_p, Nat.mod_eq_of_lt hq₁_p.one_lt]
          have h2 := (ZMod.natCast_eq_natCast_iff' _ _ q₁).mpr h1
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using h2
        have hpow_m := congrArg (· ^ (2 * e₂ + 1)) hmod1
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a₂ (2 * e₂ + 1), pow_mul, hq2_pow,
          one_pow, one_mul, one_pow] at hpow_m
        have hord_eq7 : orderOf (q₀ : ZMod q₁) = 7 := by
          have hd := orderOf_dvd_of_pow_eq_one hq0_pow7
          have hne1 : orderOf (q₀ : ZMod q₁) ≠ 1 := fun h1 ↦
            hq0_ne1 (by simpa [h1] using pow_orderOf_eq_one (q₀ : ZMod q₁))
          exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hd).resolve_left hne1
        have h7_dvd_prod : 7 ∣ a₀ * (2 * e₂ + 1) := hord_eq7 ▸ orderOf_dvd_of_pow_eq_one hpow_m
        have h7_dvd_a0 : 7 ∣ a₀ := hcop7.symm.dvd_of_dvd_mul_right h7_dvd_prod
        have ha0_le6 : a₀ ≤ 6 := by have := hσ1_fac.2.2; rw [he3] at this; exact this
        rcases h7_dvd_a0 with ⟨k, hk⟩
        omega
      -- Helper for `e₂ = 1` (covers BOTH `q₂^2 < 2 * q₀ ∧ e₂ = 1` AND `e₂ = 1 ∧ b₁ ≤ 2`!):
      have hclose_e2_one : e₂ = 1 → (q₂ ^ 2 < 2 * q₀ ∨ b₁ ≤ 2) → n < B_fin := fun he2_1 hcond ↦ by
        have hσ2_eq : q₂ ^ 2 + q₂ + 1 = q₁ ^ b₁ * q₀ ^ b₀ := by
          have h := hσ2_fac.1
          rw [he2_1, mul_one, sigma_one_prime_pow hq₂_p] at h
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
          convert h using 1; ring
        by_cases hb0_0 : b₀ = 0
        · rw [hb0_0, pow_zero, mul_one] at hσ2_eq
          have hq2_lt := sector2_phi3_prime_pow_n24_abc K hABC hq₂_p hq₁_p hq₁₂ hσ2_eq
          have hbd := e0_three_q2_ndvd_g_from_both_small_me3 K hABC hodd hperf P hα1
            hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g (by positivity) hq2_lt
          exact hfrom_rad (lt_of_lt_of_le hbd hB6_24)
        · have hb0_1 : b₀ = 1 := by
            have hb0_ge1 : 1 ≤ b₀ := by omega
            by_contra hne
            have hb0_ge2 : 2 ≤ b₀ := by omega
            have h1 : q₀ ^ 2 ≤ q₁ ^ b₁ * q₀ ^ b₀ :=
              le_trans (Nat.pow_le_pow_right hq₀_p.pos hb0_ge2)
                (Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos b₁))
            have h2 : q₂ ^ 2 + q₂ + 1 < q₀ ^ 2 := by
              have ho0 := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors hq₀_d)
              have : q₂ + 2 ≤ q₀ := by have := Nat.odd_iff.mp hq₂_odd; have := Nat.odd_iff.mp ho0; omega
              nlinarith
            omega
          rw [hb0_1, pow_one] at hσ2_eq
          by_cases hb1_0 : b₁ = 0
          · -- `q₂ ^ 2 + q₂ + 1 = q₀`: `a₂ ≤ 2 * e₂ = 2`, so `q₁ ≤ 1093` by Bézout!
            rw [hb1_0, pow_zero, one_mul] at hσ2_eq
            have ha₂_le2 : a₂ ≤ 2 := by
              have h := hσ1_fac.2.1; change a₂ ≤ 2 * e₂ at h; rw [he2_1] at h; exact h
            have ha₀_le6 : a₀ ≤ 6 := by
              have h := hσ1_fac.2.2; rw [he3] at h; exact h
            have hpos : 1 ≤ a₂ ∨ 1 ≤ a₀ := by
              by_contra h0; push Not at h0
              have ha20 : a₂ = 0 := by omega
              have ha00 : a₀ = 0 := by omega
              have h := hσ1_fac.1; rw [ha20, ha00, pow_zero, pow_zero, mul_one] at h
              have := pow_lt_sigma_me3 hq₁_p (by omega : 1 ≤ 2 * e₁)
              have := Nat.one_le_pow (2 * e₁) q₁ hq₁_p.pos; omega
            have hmod : q₂ ^ a₂ * q₀ ^ a₀ ≡ 1 [MOD q₁] := by
              rw [Nat.ModEq, ← hσ1_fac.1, sigma_prime_pow_mod_self_me3 hq₁_p, Nat.mod_eq_of_lt hq₁_p.one_lt]
            have hq1_le : q₁ ≤ 1093 :=
              phi3_q0_q1_dvd_phi7_const_bound_me3 hq₁_p hq₁_odd hq1_7 hq1_phi7 hσ2_eq
                hmod ha₂_le2 ha₀_le6 hpos
            have hq2_sq : q₂ ^ 2 < 2 * q₀ := by omega
            have hbd := e0_three_q2_ndvd_g_from_const_q1_me3 K hABC hodd hperf P hα1
              hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g hq1_le (by decide) hq2_sq
            exact hfrom_rad (lt_of_lt_of_le hbd hB5)
          · -- `1 ≤ b₁`: `gcd(3, 7) = 1` ⇒ `a₀ = 0`, `σ(q₁^(2 e₁)) = q₂ ^ a₂`, and `q₂` has order `3` mod `q₁` ⇒ `3 ∣ a₂` ⇒ `a₂ ≥ 3`!
            have ha0_0 : a₀ = 0 := hcop_imp_a0_zero (by omega) (by rw [he2_1]; decide)
            have hσ1_q2 : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ := by
              have h := hσ1_fac.1; rw [ha0_0, pow_zero, mul_one] at h; exact h
            have h3_dvd_a2 : 3 ∣ a₂ := by
              have : Fact q₁.Prime := ⟨hq₁_p⟩
              have hq1_dvd_phi3 : q₁ ∣ q₂ ^ 2 + q₂ + 1 :=
                hσ2_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self q₁ hb1_0) q₀
              have hq2_ne1 : (q₂ : ZMod q₁) ≠ 1 := by
                intro h1
                have hz : ((q₂ ^ 2 + q₂ + 1 : ℕ) : ZMod q₁) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr hq1_dvd_phi3
                push_cast at hz; rw [h1] at hz
                have h3z : ((3 : ℕ) : ZMod q₁) = 0 := by norm_num at hz; exact hz
                exact hq1_ne3 ((Nat.prime_dvd_prime_iff_eq hq₁_p (by decide : Nat.Prime 3)).mp
                  ((ZMod.natCast_eq_zero_iff 3 q₁).mp h3z))
              have hq2_pow3 : (q₂ : ZMod q₁) ^ 3 = 1 := by
                have hid : (q₂ - 1) * (q₂ ^ 2 + q₂ + 1) + 1 = q₂ ^ 3 := by
                  zify [hq₂_p.one_le]; ring
                have hcast := congrArg (Nat.cast (R := ZMod q₁)) hid
                push_cast at hcast
                have hz : ((q₂ ^ 2 + q₂ + 1 : ℕ) : ZMod q₁) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr hq1_dvd_phi3
                push_cast at hz
                rw [hz, mul_zero, zero_add] at hcast; exact hcast.symm
              have hord3 : orderOf (q₂ : ZMod q₁) = 3 := by
                have hd := orderOf_dvd_of_pow_eq_one hq2_pow3
                have hne1 : orderOf (q₂ : ZMod q₁) ≠ 1 := fun h1 ↦
                  hq2_ne1 (by simpa [h1] using pow_orderOf_eq_one (q₂ : ZMod q₁))
                exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hd).resolve_left hne1
              have hq2_powa : (q₂ : ZMod q₁) ^ a₂ = 1 := by
                have h1 : q₂ ^ a₂ % q₁ = 1 % q₁ := by
                  rw [← hσ1_q2, sigma_prime_pow_mod_self_me3 hq₁_p, Nat.mod_eq_of_lt hq₁_p.one_lt]
                have h2 := (ZMod.natCast_eq_natCast_iff' _ _ q₁).mpr h1
                simpa only [Nat.cast_pow, Nat.cast_one] using h2
              exact hord3 ▸ orderOf_dvd_of_pow_eq_one hq2_powa
            have ha2_pos : 1 ≤ a₂ := by
              by_contra h0; have ha20 : a₂ = 0 := by omega
              rw [ha20, pow_zero] at hσ1_q2
              have := pow_lt_sigma_me3 hq₁_p (by omega : 1 ≤ 2 * e₁)
              have := Nat.one_le_pow (2 * e₁) q₁ hq₁_p.pos; omega
            have ha2_ge3 : 3 ≤ a₂ := by rcases h3_dvd_a2 with ⟨k, hk⟩; omega
            have hbd := e0_three_q2_ndvd_g_a0_zero_rad_me3 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
              hq₀ hp_dvd he3 hndvd_g hσ1_q2 (Or.inl (by omega))
            exact hfrom_rad (lt_of_lt_of_le hbd (max_le hB6_12 hB7))
      rcases hhyp with hq2_sq | ⟨he2_1, hb1_le2⟩
      · -- Branch 1: `q₂ ^ 2 < 2 * q₀`! Split on `e₂ ∈ {1, 2, 3, 4}` vs `5 ≤ e₂`!
        by_cases he2_5 : 5 ≤ e₂
        · have href := (alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC n hodd hperf P
            hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3).1 he2_5
          have hM : M₄₈₀ ^ 56 ≤ M₄₈₀ ^ 745 := pow_le_pow_right₀ (le_max_right _ _) (by decide)
          exact hfrom_rad (lt_of_lt_of_le (lt_of_lt_of_le href.2 hM) hB3)
        · rcases (by omega : e₂ = 1 ∨ e₂ = 2 ∨ e₂ = 3 ∨ e₂ = 4) with he2_1 | he2_2 | he2_3 | he2_4
          · exact hclose_e2_one he2_1 (Or.inl hq2_sq)
          · -- `e₂ = 2`: `gcd(5, 7) = 1`!
            by_cases hb1_0 : b₁ = 0
            · have hσ2_q0 : σ 1 (q₂ ^ 4) = q₀ ^ b₀ := by
                have h := hσ2_fac.1; rw [he2_2, hb1_0, pow_zero, one_mul] at h; exact h
              by_cases hb0_2 : 2 ≤ b₀
              · have hsum_eq : ∑ s ∈ Finset.range 5, q₂ ^ s = 1 * q₀ ^ b₀ := by
                  rw [one_mul, ← sigma_one_prime_pow hq₂_p]; exact hσ2_q0
                have hbd := geom_sum_eq_c_mul_prime_pow_ge2_a_ge5_abc_me3 K hABC hq₂_p hq₀_p
                  le_rfl le_rfl le_rfl hb0_2 hsum_eq
                simp only [Nat.cast_one, one_pow, mul_one] at hbd
                have hq2_lt : (q₂ : ℝ) < K (1 / 12) ^ 24 * 2 ^ 13 :=
                  lt_of_le_of_lt (by rw [Nat.cast_pow, ← pow_mul]; exact le_self_pow₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by decide)) hbd
                have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
                have hbd2 := e0_three_q2_ndvd_g_from_both_small_me3 K hABC hodd hperf P hα1
                  hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g (by positivity) hq2_lt
                exact hfrom_rad (lt_of_lt_of_le hbd2 hB6_12)
              · -- `b₀ = 1`: `σ(q₂^4) = q₀` ⇒ `q₂ ^ 4 < q₀`!
                have hb0_1 : b₀ = 1 := by
                  by_contra hne; have hb00 : b₀ = 0 := by omega
                  rw [hb00, pow_zero] at hσ2_q0
                  have := pow_lt_sigma_me3 hq₂_p (by decide : 1 ≤ 4)
                  have := Nat.one_le_pow 4 q₂ hq₂_p.pos; omega
                rw [hb0_1, pow_one] at hσ2_q0
                have hq2_4_lt : q₂ ^ 4 < q₀ := hσ2_q0 ▸ pow_lt_sigma_me3 hq₂_p (by decide)
                by_cases ha0_0 : a₀ = 0
                · have hσ1_q2 : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ := by
                    have h := hσ1_fac.1; rw [ha0_0, pow_zero, mul_one] at h; exact h
                  by_cases ha2_2 : 2 ≤ a₂
                  · have hbd := e0_three_q2_ndvd_g_a0_zero_rad_me3 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
                      hq₀ hp_dvd he3 hndvd_g hσ1_q2 (Or.inl ha2_2)
                    exact hfrom_rad (lt_of_lt_of_le hbd (max_le hB6_12 hB7))
                  · have ha2_1 : a₂ = 1 := by
                      by_contra hne; have ha20 : a₂ = 0 := by omega
                      rw [ha20, pow_zero] at hσ1_q2
                      have := pow_lt_sigma_me3 hq₁_p (by omega : 1 ≤ 2 * e₁)
                      have := Nat.one_le_pow (2 * e₁) q₁ hq₁_p.pos; omega
                    rw [ha2_1, pow_one] at hσ1_q2
                    have hq1_2_lt : q₁ ^ 2 < q₂ :=
                      lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega))
                        (hσ1_q2 ▸ pow_lt_sigma_me3 hq₁_p (by omega))
                    have hq1_8_lt : q₁ ^ 8 < 2 * q₀ := by
                      have h1 : q₁ ^ 8 < q₂ ^ 4 := by
                        simpa only [← pow_mul] using Nat.pow_lt_pow_left hq1_2_lt (by decide : 4 ≠ 0)
                      omega
                    exact hfrom_rad (lt_of_lt_of_le
                      (e0_three_q2_ndvd_g_from_q1_pow8_me3 K hABC hodd hperf P hα1
                        hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g hq1_8_lt hq2_sq) hB7)
                · -- `a₀ ≥ 1` with `σ(q₂^4) = q₀` (`q₂^4 < q₀`): check `e₁ ≤ 2`, `e₁ = 3`, `4 ≤ e₁`!
                  have he1_ge3 : 3 ≤ e₁ := by
                    by_contra hlt
                    have he1_le2 : e₁ ≤ 2 := by omega
                    have h1 : σ 1 (q₁ ^ (2 * e₁)) < σ 1 (q₂ ^ 4) := by
                      rw [sigma_one_prime_pow hq₁_p, sigma_one_prime_pow hq₂_p]
                      have hsub : ∑ s ∈ Finset.range (2 * e₁ + 1), q₁ ^ s ≤
                          ∑ s ∈ Finset.range 5, q₁ ^ s :=
                        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
                      have hlt2 : ∑ s ∈ Finset.range 5, q₁ ^ s < ∑ s ∈ Finset.range 5, q₂ ^ s :=
                        Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hq₁₂.le i)
                          ⟨1, Finset.mem_range.mpr (by decide), by simpa using hq₁₂⟩
                      exact lt_of_le_of_lt hsub hlt2
                    have h2 : q₀ ≤ σ 1 (q₁ ^ (2 * e₁)) := by
                      rw [hσ1_fac.1]
                      exact le_trans (Nat.le_self_pow ha0_0 q₀) (Nat.le_mul_of_pos_left _ (pow_pos hq₂_p.pos a₂))
                    rw [hσ2_q0] at h1; omega
                  by_cases he1_3 : e₁ = 3
                  · -- `e₁ = 3`: `σ(q₁^6) < q₂^6 < q₂^2 * q₀`, so `a₀ = 1` and `a₂ ≤ 1` (`a₂ = 0` impossible since `q₁ ≠ 7`)!
                    have hσ1_lt_q26' : σ 1 (q₁ ^ 6) < q₂ ^ 6 := by
                      have hq1_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_index_me3 hodd P hq₁_d
                      have h1 : σ 1 (q₁ ^ 6) < q₁ ^ 6 + 2 * q₁ ^ 5 := by
                        have hgeom : 1 + (q₁ - 1) * σ 1 (q₁ ^ 6) = q₁ ^ 7 :=
                          one_add_pred_mul_sigma_one_prime_pow hq₁_p 6
                        have hmul : (q₁ - 1) * σ 1 (q₁ ^ 6) < (q₁ - 1) * (q₁ ^ 6 + 2 * q₁ ^ 5) := by
                          have h2le : 2 * q₁ ^ 5 < q₁ ^ 6 := by
                            rw [show q₁ ^ 6 = q₁ * q₁ ^ 5 by ring]
                            exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hq₁_p.pos 5)
                          have hsub : (q₁ - 1) * (q₁ ^ 6 + 2 * q₁ ^ 5) + 2 * q₁ ^ 5 = q₁ ^ 7 + q₁ ^ 6 := by
                            zify [hq₁_p.one_le]; ring
                          omega
                        exact Nat.lt_of_mul_lt_mul_left hmul
                      have hq2_ge : q₁ + 2 ≤ q₂ := by
                        have := Nat.odd_iff.mp hq₁_odd; have := Nat.odd_iff.mp hq₂_odd; omega
                      have h2 : q₁ ^ 6 + 2 * q₁ ^ 5 < (q₁ + 2) ^ 6 := by
                        have : (q₁ + 2) ^ 6 = q₁ ^ 6 + 12 * q₁ ^ 5 + 60 * q₁ ^ 4 + 160 * q₁ ^ 3 +
                            240 * q₁ ^ 2 + 192 * q₁ + 64 := by ring
                        omega
                      have h3 : (q₁ + 2) ^ 6 ≤ q₂ ^ 6 := Nat.pow_le_pow_left hq2_ge 6
                      omega
                    have ha0_1 : a₀ = 1 := by
                      by_contra hne; have ha02 : 2 ≤ a₀ := by omega
                      have h1 : q₂ ^ 8 < q₀ ^ 2 := by
                        simpa only [← pow_mul] using Nat.pow_lt_pow_left hq2_4_lt (by decide : 2 ≠ 0)
                      have h2 : q₀ ^ 2 ≤ σ 1 (q₁ ^ 6) := by
                        rw [show (6 : ℕ) = 2 * e₁ by omega, hσ1_fac.1]
                        exact le_trans (Nat.pow_le_pow_right hq₀_p.pos ha02)
                          (Nat.le_mul_of_pos_left _ (pow_pos hq₂_p.pos a₂))
                      have h3 : q₂ ^ 6 ≤ q₂ ^ 8 := Nat.pow_le_pow_right hq₂_p.pos (by decide)
                      omega
                    have ha2_le1 : a₂ ≤ 1 := by
                      by_contra h2
                      have h1 : q₂ ^ 2 * q₀ ≤ σ 1 (q₁ ^ 6) := by
                        rw [show (6 : ℕ) = 2 * e₁ by omega, hσ1_fac.1, ha0_1, pow_one]
                        exact Nat.mul_le_mul_right q₀ (Nat.pow_le_pow_right hq₂_p.pos (by omega))
                      have h2' : q₂ ^ 6 < q₂ ^ 2 * q₀ := by
                        calc q₂ ^ 6 = q₂ ^ 2 * q₂ ^ 4 := by ring
                          _ < q₂ ^ 2 * q₀ := Nat.mul_lt_mul_of_pos_left hq2_4_lt (pow_pos hq₂_p.pos 2)
                      omega
                    have ha2_1 : a₂ = 1 := by
                      by_contra hne; have ha20 : a₂ = 0 := by omega
                      have hq0_eq : σ 1 (q₁ ^ (2 * e₁)) = q₀ := by
                        have h := hσ1_fac.1; rw [ha20, ha0_1, pow_zero, pow_one, one_mul] at h; exact h
                      have hq0_mod1 : q₀ % q₁ = 1 := by rw [← hq0_eq, sigma_prime_pow_mod_self_me3 hq₁_p]
                      have : Fact q₁.Prime := ⟨hq₁_p⟩
                      have hz : ((∑ s ∈ Finset.range 7, q₀ ^ s : ℕ) : ZMod q₁) = 0 :=
                        (ZMod.natCast_eq_zero_iff _ _).mpr hq1_phi7
                      have hq0_z : (q₀ : ZMod q₁) = 1 := by
                        have : q₀ % q₁ = 1 % q₁ := by rw [hq0_mod1, Nat.mod_eq_of_lt hq₁_p.one_lt]
                        exact_mod_cast (ZMod.natCast_eq_natCast_iff' q₀ 1 q₁).mpr this
                      rw [Nat.cast_sum] at hz
                      simp only [Nat.cast_pow, hq0_z, one_pow, Finset.sum_const, Finset.card_range,
                        nsmul_eq_mul, mul_one] at hz
                      exact hq1_7 ((Nat.prime_dvd_prime_iff_eq hq₁_p (by decide : Nat.Prime 7)).mp
                        ((ZMod.natCast_eq_zero_iff 7 q₁).mp hz))
                    -- `q₁^6 < q₂ * q₀` and `q₂^4 < q₀` ⇒ `q₁^24 < q₀^5` and `q₂^4 < q₀` ⇒ `N = 170`!
                    have hq1_6 : q₁ ^ 6 < q₂ * q₀ := by
                      have h := hσ1_fac.1; rw [he1_3, ha2_1, ha0_1, pow_one, pow_one] at h
                      exact h ▸ pow_lt_sigma_me3 hq₁_p (by decide)
                    have hq1_24 : (q₁ : ℝ) ^ 24 < (q₀ : ℝ) ^ 5 := by
                      have hnat : q₁ ^ 24 < q₀ ^ 5 := by
                        calc q₁ ^ 24 = (q₁ ^ 6) ^ 4 := by ring
                          _ < (q₂ * q₀) ^ 4 := Nat.pow_lt_pow_left hq1_6 (by decide)
                          _ = q₂ ^ 4 * q₀ ^ 4 := by ring
                          _ < q₀ * q₀ ^ 4 := Nat.mul_lt_mul_of_pos_right hq2_4_lt (pow_pos hq₀_p.pos 4)
                          _ = q₀ ^ 5 := by ring
                      exact_mod_cast hnat
                    -- `q₁^24 < q₀^5` and `q₂^4 < q₀` ⇒ `(q₁^3 * q₂)^8 = q₁^24 * q₂^8 < q₀^5 * q₀^2 = q₀^7`!
                    have hsharp := e0_three_q2_not_dvd_g_sharp_abc K hABC 170 (by decide) hodd hperf P hα1
                      hq₁₂.ne (lt_trans hq₁₂ hq₂₀).ne hq₂₀.ne hpf_d hq₀ hp_dvd he3 hndvd_g
                    rw [show ((170 : ℕ) : ℝ) = 170 by norm_num] at hsharp
                    have hK170_pos : 0 < K (1 / 170) := (hABC (1 / 170) (by norm_num)).1
                    have hpow8 := pow_lt_pow_left₀ hsharp (by positivity) (by decide : 8 ≠ 0)
                    have hq2_8r : (q₂ : ℝ) ^ 8 < (q₀ : ℝ) ^ 2 := by
                      have : q₂ ^ 8 < q₀ ^ 2 := by
                        simpa only [← pow_mul] using Nat.pow_lt_pow_left hq2_4_lt (by decide : 2 ≠ 0)
                      exact_mod_cast this
                    have hq0_3 : (q₀ : ℝ) ^ 3 < (4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 2 ^ 1197 := by
                      have hcomb : (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 1197 <
                          ((4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 2 ^ 1197) * (q₀ : ℝ) ^ 1197 := by
                        calc (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 1197 = ((q₀ : ℝ) ^ (170 - 20)) ^ 8 := by
                              rw [← pow_add, ← pow_mul]
                          _ < ((4 : ℝ) ^ 171 * K (1 / 170) ^ 510 * (q₁ : ℝ) ^ 513 * (q₂ : ℝ) ^ 171) ^ 8 := hpow8
                          _ = (4 : ℝ) ^ 1368 * K (1 / 170) ^ 4080 * ((q₁ : ℝ) ^ 24) ^ 171 * ((q₂ : ℝ) ^ 8) ^ 171 := by
                              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
                          _ ≤ (4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * ((q₁ : ℝ) ^ 24) ^ 171 * ((q₂ : ℝ) ^ 8) ^ 171 :=
                              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                                (pow_le_pow_left₀ hK170_pos.le (le_max_left _ _) 4080) (by positivity))
                                (by positivity)) (by positivity)
                          _ < (4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * ((q₀ : ℝ) ^ 5) ^ 171 * ((q₀ : ℝ) ^ 2) ^ 171 :=
                              mul_lt_mul'' (mul_lt_mul_of_pos_left
                                (pow_lt_pow_left₀ hq1_24 (by positivity) (by decide)) (by positivity))
                                (pow_lt_pow_left₀ hq2_8r (by positivity) (by decide))
                                (by positivity) (by positivity)
                          _ = ((4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 1) * (q₀ : ℝ) ^ 1197 := by
                              rw [← pow_mul, ← pow_mul, mul_one, mul_assoc, ← pow_add]
                          _ ≤ ((4 : ℝ) ^ 1368 * M₁₇₀ ^ 4080 * 2 ^ 1197) * (q₀ : ℝ) ^ 1197 :=
                              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by positivity))
                                (by positivity)
                      exact lt_of_mul_lt_mul_right hcomb (by positivity)
                    have hrad_lt : radical P.index < q₀ ^ 3 := by
                      have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
                        unfold radical
                        rw [hpf_d, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
                          Finset.prod_singleton, mul_assoc]
                      rw [hrad_eq]
                      calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ :=
                            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀) hq₀_p.pos
                        _ = q₀ ^ 3 := by ring
                    exact hfrom_rad (lt_of_lt_of_le (lt_trans (by exact_mod_cast hrad_lt) hq0_3) hB7)
                  · -- `4 ≤ e₁` with `q₂^4 < q₀`: *abc* on `q₁^9` at `N = 48` gives `q₁^334 < M₄₈^48 q₂^49 q₀^49` ⇒ `q₁^1336 < M₄₈^192 q₀^245` ⇒ `q₁^24 < M₄₈^16 q₀^5`!
                    have he1_4 : 4 ≤ e₁ := by omega
                    have hrad_q1 : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ≤
                        q₁ ^ 2 * q₂ * q₀ := by
                      have hM_pos : 0 < (q₁ - 1) * q₁ * q₂ * q₀ :=
                        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hq₁_p.two_le; omega) hq₁_p.pos) hq₂_p.pos) hq₀_p.pos
                      have h1 : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ≤
                          (q₁ - 1) * q₁ * q₂ * q₀ := by
                        refine radical_le_of_prime_dvd_me3 hM_pos fun r hr hd ↦ ?_
                        rw [one_mul] at hd
                        rcases hr.dvd_mul.mp hd with h1 | hq1p
                        · rcases hr.dvd_mul.mp h1 with hqm1 | hrσ
                          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 q₁) q₂) q₀
                          · rw [hσ1_fac.1] at hrσ
                            rcases hr.dvd_mul.mp hrσ with h2' | h0'
                            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h2') _) q₀
                            · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h0') _
                        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _) q₂) q₀
                      have h2 : (q₁ - 1) * q₁ ≤ q₁ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q₁ (Nat.sub_le q₁ 1)
                      exact le_trans h1 (Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right q₂ h2))
                    have habc := abc_nat_pow_me3 K hABC 48 Nat.one_pos
                      (Nat.mul_pos (by have := hq₁_p.two_le; omega) hσ1_pos)
                      (one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)) (Nat.coprime_one_left _) hrad_q1 (by decide)
                    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at habc
                    have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
                    have hq1_334 : (q₁ : ℝ) ^ 334 < M₄₈ ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49 := by
                      have h9 : (q₁ : ℝ) ^ 432 ≤ ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 48 := by
                        rw [Nat.cast_pow, ← pow_mul]
                        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
                      have hcomb : (q₁ : ℝ) ^ 334 * (q₁ : ℝ) ^ 98 <
                          (M₄₈ ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49) * (q₁ : ℝ) ^ 98 := by
                        calc (q₁ : ℝ) ^ 334 * (q₁ : ℝ) ^ 98 = (q₁ : ℝ) ^ 432 := by ring
                          _ ≤ ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 48 := h9
                          _ < K (1 / 48) ^ 48 * ((q₁ ^ 2 * q₂ * q₀ : ℕ) : ℝ) ^ 49 := habc
                          _ ≤ M₄₈ ^ 48 * ((q₁ : ℝ) ^ 2 * (q₂ : ℝ) * (q₀ : ℝ)) ^ 49 := by
                              push_cast
                              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK48_pos.le (le_max_left _ _) 48)
                                (by positivity)
                          _ = (M₄₈ ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49) * (q₁ : ℝ) ^ 98 := by ring
                      exact lt_of_mul_lt_mul_right hcomb (by positivity)
                    -- `q₁^1336 < M₄₈^192 * q₀^245`, so `q₁^24 < M₄₈^4 * q₀^5` (`24 * 55 = 1320 ≤ 1336`, `5 * 55 = 275 ≥ 245`, `4 * 55 = 220 ≥ 192`)!
                    have hq1_24 : (q₁ : ℝ) ^ 24 < M₄₈ ^ 4 * (q₀ : ℝ) ^ 5 := by
                      refine lt_of_pow_lt_pow_left₀ 55 (by positivity) ?_
                      have hL : ((q₁ : ℝ) ^ 24) ^ 55 ≤ (q₁ : ℝ) ^ 1336 := by
                        rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
                      have h1 := pow_lt_pow_left₀ hq1_334 (by positivity) (by decide : 4 ≠ 0)
                      have hq2_4r : (q₂ : ℝ) ^ 4 < (q₀ : ℝ) := by exact_mod_cast hq2_4_lt
                      have h2 : (q₁ : ℝ) ^ 1336 < M₄₈ ^ 192 * (q₀ : ℝ) ^ 245 := by
                        calc (q₁ : ℝ) ^ 1336 = ((q₁ : ℝ) ^ 334) ^ 4 := by ring
                          _ < (M₄₈ ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49) ^ 4 := h1
                          _ = M₄₈ ^ 192 * ((q₂ : ℝ) ^ 4) ^ 49 * (q₀ : ℝ) ^ 196 := by ring
                          _ < M₄₈ ^ 192 * (q₀ : ℝ) ^ 49 * (q₀ : ℝ) ^ 196 :=
                              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
                                (pow_lt_pow_left₀ hq2_4r (by positivity) (by decide)) (by positivity)) (by positivity)
                          _ = M₄₈ ^ 192 * (q₀ : ℝ) ^ 245 := by ring
                      have hR : M₄₈ ^ 192 * (q₀ : ℝ) ^ 245 ≤ (M₄₈ ^ 4 * (q₀ : ℝ) ^ 5) ^ 55 := by
                        rw [mul_pow, ← pow_mul, ← pow_mul]
                        exact mul_le_mul (pow_le_pow_right₀ (le_max_right _ _) (by decide))
                          (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide))
                          (by positivity) (by positivity)
                      exact lt_of_le_of_lt hL (lt_of_lt_of_le h2 hR)
                    -- Combine `q₁^24 < M₄₈^4 * q₀^5` and `q₂^8 < q₀^2` at `N = 400` (`8 * 380 = 3040 > 7 * 401 = 2807`, gap `233`)!
                    have hsharp := e0_three_q2_not_dvd_g_sharp_abc K hABC 400 (by decide) hodd hperf P hα1
                      hq₁₂.ne (lt_trans hq₁₂ hq₂₀).ne hq₂₀.ne hpf_d hq₀ hp_dvd he3 hndvd_g
                    rw [show ((400 : ℕ) : ℝ) = 400 by norm_num] at hsharp
                    have hK400_pos : 0 < K (1 / 400) := (hABC (1 / 400) (by norm_num)).1
                    have hpow8 := pow_lt_pow_left₀ hsharp (by positivity) (by decide : 8 ≠ 0)
                    have hq2_8r : (q₂ : ℝ) ^ 8 < (q₀ : ℝ) ^ 2 := by
                      have : q₂ ^ 8 < q₀ ^ 2 := by
                        simpa only [← pow_mul] using Nat.pow_lt_pow_left hq2_4_lt (by decide : 2 ≠ 0)
                      exact_mod_cast this
                    have hq0_233 : (q₀ : ℝ) ^ 233 < (4 : ℝ) ^ 3208 * M₄₀₀ ^ 9600 * M₄₈ ^ 1604 := by
                      have hcomb : (q₀ : ℝ) ^ 233 * (q₀ : ℝ) ^ 2807 <
                          ((4 : ℝ) ^ 3208 * M₄₀₀ ^ 9600 * M₄₈ ^ 1604) * (q₀ : ℝ) ^ 2807 := by
                        calc (q₀ : ℝ) ^ 233 * (q₀ : ℝ) ^ 2807 = ((q₀ : ℝ) ^ (400 - 20)) ^ 8 := by
                              rw [← pow_add, ← pow_mul]
                          _ < ((4 : ℝ) ^ 401 * K (1 / 400) ^ 1200 * (q₁ : ℝ) ^ 1203 * (q₂ : ℝ) ^ 401) ^ 8 := hpow8
                          _ = (4 : ℝ) ^ 3208 * K (1 / 400) ^ 9600 * ((q₁ : ℝ) ^ 24) ^ 401 * ((q₂ : ℝ) ^ 8) ^ 401 := by
                              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
                          _ ≤ (4 : ℝ) ^ 3208 * M₄₀₀ ^ 9600 * ((q₁ : ℝ) ^ 24) ^ 401 * ((q₂ : ℝ) ^ 8) ^ 401 :=
                              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                                (pow_le_pow_left₀ hK400_pos.le (le_max_left _ _) 9600) (by positivity))
                                (by positivity)) (by positivity)
                          _ < (4 : ℝ) ^ 3208 * M₄₀₀ ^ 9600 * (M₄₈ ^ 4 * (q₀ : ℝ) ^ 5) ^ 401 * ((q₀ : ℝ) ^ 2) ^ 401 :=
                              mul_lt_mul'' (mul_lt_mul_of_pos_left
                                (pow_lt_pow_left₀ hq1_24 (by positivity) (by decide)) (by positivity))
                                (pow_lt_pow_left₀ hq2_8r (by positivity) (by decide))
                                (by positivity) (by positivity)
                          _ = ((4 : ℝ) ^ 3208 * M₄₀₀ ^ 9600 * M₄₈ ^ 1604) * (q₀ : ℝ) ^ 2807 := by
                              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
                              have hq : (q₀ : ℝ) ^ (5 * 401) * (q₀ : ℝ) ^ (2 * 401) = (q₀ : ℝ) ^ 2807 := by rw [← pow_add]
                              calc (4 : ℝ) ^ 3208 * M₄₀₀ ^ 9600 * (M₄₈ ^ (4 * 401) * (q₀ : ℝ) ^ (5 * 401)) *
                                    (q₀ : ℝ) ^ (2 * 401)
                                  = ((4 : ℝ) ^ 3208 * M₄₀₀ ^ 9600 * M₄₈ ^ 1604) *
                                    ((q₀ : ℝ) ^ (5 * 401) * (q₀ : ℝ) ^ (2 * 401)) := by ac_rfl
                                _ = ((4 : ℝ) ^ 3208 * M₄₀₀ ^ 9600 * M₄₈ ^ 1604) * (q₀ : ℝ) ^ 2807 := by rw [hq]
                      exact lt_of_mul_lt_mul_right hcomb (by positivity)
                    have hrad_lt : radical P.index < q₀ ^ 3 := by
                      have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
                        unfold radical
                        rw [hpf_d, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
                          Finset.prod_singleton, mul_assoc]
                      rw [hrad_eq]
                      calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ :=
                            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀) hq₀_p.pos
                        _ = q₀ ^ 3 := by ring
                    have hq0_3 : (q₀ : ℝ) ^ 3 < (4 : ℝ) ^ 3264 * M₄₈ ^ 14000 * M₄₀₀ ^ 28800 := by
                      calc (q₀ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 233 :=
                            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
                        _ < (4 : ℝ) ^ 3208 * M₄₀₀ ^ 9600 * M₄₈ ^ 1604 := hq0_233
                        _ = (4 : ℝ) ^ 3208 * M₄₈ ^ 1604 * M₄₀₀ ^ 9600 := by ac_rfl
                        _ ≤ (4 : ℝ) ^ 3264 * M₄₈ ^ 14000 * M₄₀₀ ^ 28800 :=
                            mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide))
                              (pow_le_pow_right₀ (le_max_right _ _) (by decide)) (by positivity) (by positivity))
                              (pow_le_pow_right₀ (le_max_right _ _) (by decide)) (by positivity) (by positivity)
                    exact hfrom_rad (lt_of_lt_of_le (lt_trans (by exact_mod_cast hrad_lt) hq0_3) hB9)
            · -- `e₂ = 2, 1 ≤ b₁`: `gcd(5, 7) = 1` ⇒ `a₀ = 0`, `σ(q₁^(2 e₁)) = q₂ ^ a₂`!
              have ha0_0 : a₀ = 0 := hcop_imp_a0_zero (by omega) (by rw [he2_2]; decide)
              have hσ1_q2 : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ := by
                have h := hσ1_fac.1; rw [ha0_0, pow_zero, mul_one] at h; exact h
              by_cases ha2_2 : 2 ≤ a₂
              · have hbd := e0_three_q2_ndvd_g_a0_zero_rad_me3 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
                  hq₀ hp_dvd he3 hndvd_g hσ1_q2 (Or.inl ha2_2)
                exact hfrom_rad (lt_of_lt_of_le hbd (max_le hB6_12 hB7))
              · have ha2_1 : a₂ = 1 := by
                  by_contra hne; have ha20 : a₂ = 0 := by omega
                  rw [ha20, pow_zero] at hσ1_q2
                  have := pow_lt_sigma_me3 hq₁_p (by omega : 1 ≤ 2 * e₁)
                  have := Nat.one_le_pow (2 * e₁) q₁ hq₁_p.pos; omega
                by_cases he1_2 : 2 ≤ e₁
                · have hbd := e0_three_q2_ndvd_g_a0_zero_rad_me3 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
                    hq₀ hp_dvd he3 hndvd_g hσ1_q2 (Or.inr ⟨ha2_1, he1_2, hq2_sq⟩)
                  exact hfrom_rad (lt_of_lt_of_le hbd (max_le hB6_12 hB7))
                · -- `e₁ = 1, a₂ = 1`: `q₁^2 + q₁ + 1 = q₂` ⇒ `q₂ ≡ 1 [MOD q₁]` ⇒ `q₁ ∣ σ(q₂^4) ≡ 5 [MOD q₁]` ⇒ `q₁ = 5 ≤ 1093`!
                  have hq2_mod1 : q₂ % q₁ = 1 := by
                    rw [ha2_1, pow_one] at hσ1_q2; rw [← hσ1_q2, sigma_prime_pow_mod_self_me3 hq₁_p]
                  have hq1_dvd5 : q₁ ∣ 5 := by
                    have hq1_dvd_σ2 : q₁ ∣ σ 1 (q₂ ^ 4) := by
                      have h := hσ2_fac.1; rw [he2_2] at h
                      exact h ▸ dvd_mul_of_dvd_left (dvd_pow_self q₁ hb1_0) _
                    have : Fact q₁.Prime := ⟨hq₁_p⟩
                    have hq2_z : (q₂ : ZMod q₁) = 1 := by
                      have : q₂ % q₁ = 1 % q₁ := by rw [hq2_mod1, Nat.mod_eq_of_lt hq₁_p.one_lt]
                      exact_mod_cast (ZMod.natCast_eq_natCast_iff' q₂ 1 q₁).mpr this
                    have hz : ((σ 1 (q₂ ^ 4) : ℕ) : ZMod q₁) = 0 :=
                      (ZMod.natCast_eq_zero_iff _ _).mpr hq1_dvd_σ2
                    rw [sigma_one_prime_pow hq₂_p, Nat.cast_sum] at hz
                    simp only [Nat.cast_pow, hq2_z, one_pow, Finset.sum_const, Finset.card_range,
                      nsmul_eq_mul, mul_one] at hz
                    exact (ZMod.natCast_eq_zero_iff 5 q₁).mp hz
                  have hq1_le : q₁ ≤ 1093 := le_trans (Nat.le_of_dvd (by decide) hq1_dvd5) (by decide)
                  exact hfrom_rad (lt_of_lt_of_le
                    (e0_three_q2_ndvd_g_from_const_q1_me3 K hABC hodd hperf P hα1
                      hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g hq1_le (by decide) hq2_sq) hB5)
          · -- `e₂ = 3`!
            have hbd := e0_three_q2_ndvd_g_e2_three_rad_me3 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
              hq₀ hp_dvd he3 he2_3 hndvd_g hq1_7 hq1_dvd_g
            exact hfrom_rad (lt_of_lt_of_le hbd (max_le hB3 (max_le hB6_12 (max_le hB7 (max_le hB8 hB9)))))
          · -- `e₂ = 4`: `e₁ = 1 ∨ 5 ≤ e₁` closed by `refined_compression`, and `e₁ ∈ {2, 3, 4}` has `gcd(9, 7) = 1`!
            by_cases he1_out : e₁ = 1 ∨ 5 ≤ e₁
            · have href := (alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC n hodd hperf P
                hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3).2.1 ⟨he2_4, he1_out⟩
              have hM : M₄₈₀ ^ 141 ≤ M₄₈₀ ^ 745 := pow_le_pow_right₀ (le_max_right _ _) (by decide)
              exact hfrom_rad (lt_of_lt_of_le (lt_of_lt_of_le href hM) hB3)
            · have he1_ge2 : 2 ≤ e₁ := by omega
              by_cases hb1_0 : b₁ = 0
              · have hσ2_q0 : σ 1 (q₂ ^ 8) = q₀ ^ b₀ := by
                  have h := hσ2_fac.1; rw [he2_4, hb1_0, pow_zero, one_mul] at h; exact h
                by_cases hb0_2 : 2 ≤ b₀
                · have hsum_eq : ∑ s ∈ Finset.range 9, q₂ ^ s = 1 * q₀ ^ b₀ := by
                    rw [one_mul, ← sigma_one_prime_pow hq₂_p]; exact hσ2_q0
                  have hbd := geom_sum_eq_c_mul_prime_pow_ge2_a_ge5_abc_me3 K hABC hq₂_p hq₀_p
                    (by decide) le_rfl le_rfl hb0_2 hsum_eq
                  simp only [Nat.cast_one, one_pow, mul_one] at hbd
                  have hq2_lt : (q₂ : ℝ) < K (1 / 12) ^ 24 * 2 ^ 13 :=
                    lt_of_le_of_lt (by rw [Nat.cast_pow, ← pow_mul]; exact le_self_pow₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by decide)) hbd
                  have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
                  have hbd2 := e0_three_q2_ndvd_g_from_both_small_me3 K hABC hodd hperf P hα1
                    hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g (by positivity) hq2_lt
                  exact hfrom_rad (lt_of_lt_of_le hbd2 hB6_12)
                · have hb0_1 : b₀ = 1 := by
                    by_contra hne; have hb00 : b₀ = 0 := by omega
                    rw [hb00, pow_zero] at hσ2_q0
                    have := pow_lt_sigma_me3 hq₂_p (by decide : 1 ≤ 8)
                    have := Nat.one_le_pow 8 q₂ hq₂_p.pos; omega
                  rw [hb0_1, pow_one] at hσ2_q0
                  have hq2_8_lt : q₂ ^ 8 < q₀ := hσ2_q0 ▸ pow_lt_sigma_me3 hq₂_p (by decide)
                  have hq1_8_lt : q₁ ^ 8 < 2 * q₀ := by
                    have : q₁ ^ 8 < q₂ ^ 8 := Nat.pow_lt_pow_left hq₁₂ (by decide); omega
                  exact hfrom_rad (lt_of_lt_of_le
                    (e0_three_q2_ndvd_g_from_q1_pow8_me3 K hABC hodd hperf P hα1
                      hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g hq1_8_lt hq2_sq) hB7)
              · have ha0_0 : a₀ = 0 := hcop_imp_a0_zero (by omega) (by rw [he2_4]; decide)
                have hσ1_q2 : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ := by
                  have h := hσ1_fac.1; rw [ha0_0, pow_zero, mul_one] at h; exact h
                have hcase : (2 ≤ a₂) ∨ (a₂ = 1 ∧ 2 ≤ e₁ ∧ q₂ ^ 2 < 2 * q₀) := by
                  by_cases ha2_2 : 2 ≤ a₂
                  · exact Or.inl ha2_2
                  · right
                    have ha2_1 : a₂ = 1 := by
                      by_contra hne; have ha20 : a₂ = 0 := by omega
                      rw [ha20, pow_zero] at hσ1_q2
                      have := pow_lt_sigma_me3 hq₁_p (by omega : 1 ≤ 2 * e₁)
                      have := Nat.one_le_pow (2 * e₁) q₁ hq₁_p.pos; omega
                    exact ⟨ha2_1, he1_ge2, hq2_sq⟩
                have hbd := e0_three_q2_ndvd_g_a0_zero_rad_me3 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
                  hq₀ hp_dvd he3 hndvd_g hσ1_q2 hcase
                exact hfrom_rad (lt_of_lt_of_le hbd (max_le hB6_12 hB7))
      · -- Branch 2: `e₂ = 1 ∧ b₁ ≤ 2`!
        exact hclose_e2_one he2_1 (Or.inr (by dsimp only [b₁]; rw [he2_1]; exact hb1_le2))

/-- **[Block 0 — Thm 5: Browkin–Brzeziński Sharpness Counterexample (`α < 2` FALSE for `FourTermABC`)]**:
The explicit family `L n = [2^(2n), -2^(n+1), 1, -(2^n - 1)^2]` (`n ≥ 3`) satisfies all 5
hypotheses of `FourTermABC`, has `radical (∏ |x|) < 2^(n+1)` and max term `2^(2n)`, disproving
any `FourTermABC` bound with exponent `α < 2`. -/
theorem fourTermABC_exponent_lt_two_false_browkin_brzezinski (α : ℝ) (hα : α < 2) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ L : List ℤ, L.length = 4 → (∀ x ∈ L, x ≠ 0) →
        L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 →
        L.sum = 0 →
        (∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0) →
        ∀ x ∈ L, (x.natAbs : ℝ) < C * (radical (L.map Int.natAbs).prod : ℝ) ^ α := by
  rintro ⟨C, hC_pos, hbound⟩
  let L : ℕ → List ℤ := fun n ↦
    [((2 ^ (2 * n) : ℕ) : ℤ), -((2 ^ (n + 1) : ℕ) : ℤ), 1, -(((2 ^ n - 1) ^ 2 : ℕ) : ℤ)]
  have hvalid : ∀ n : ℕ, 3 ≤ n →
      (L n).length = 4 ∧
      (∀ x ∈ L n, x ≠ 0) ∧
      (L n).foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 ∧
      (L n).sum = 0 ∧
      (∀ S : List ℤ, S.Sublist (L n) → S ≠ [] → S.length < (L n).length → S.sum ≠ 0) ∧
      radical ((L n).map Int.natAbs).prod < 2 ^ (n + 1) := by
    intro n hn
    have h2n_ge8 : 8 ≤ 2 ^ n := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hn)
    have ha_eq : 2 ^ (2 * n) = (2 ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    have hb_eq : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    set t : ℕ := 2 ^ n
    have ht8 : 8 ≤ t := h2n_ge8
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · positivity
      · have : (0 : ℤ) < ((2 ^ (n + 1) : ℕ) : ℤ) := by positivity
        omega
      · decide
      · have : 1 ≤ (2 ^ n - 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        have : (0 : ℤ) < (((2 ^ n - 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast this
        omega
    · dsimp only [L]
      simp only [List.foldr_cons, List.foldr_nil, Int.natAbs_one, Nat.gcd_one_left, Nat.gcd_one_right]
    · dsimp only [L]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      have h1 : 1 ≤ t := by omega
      have hsq : (((t - 1) ^ 2 : ℕ) : ℤ) = ((t : ℤ) - 1) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_sub h1, Nat.cast_one]
      have ha_z : ((2 ^ (2 * n) : ℕ) : ℤ) = (t : ℤ) ^ 2 := by exact_mod_cast ha_eq
      have hb_z : ((2 ^ (n + 1) : ℕ) : ℤ) = 2 * (t : ℤ) := by exact_mod_cast hb_eq
      change ((2 ^ (2 * n) : ℕ) : ℤ) + (-((2 ^ (n + 1) : ℕ) : ℤ) + (1 + -(((t - 1) ^ 2 : ℕ) : ℤ))) = 0
      rw [ha_z, hb_z, hsq]; ring
    · intro S hsub hne hlen
      have hsub_cases : ∀ {a b c d : ℤ} {S : List ℤ}, S.Sublist [a, b, c, d] →
          S = [] ∨ S = [a] ∨ S = [b] ∨ S = [c] ∨ S = [d] ∨
          S = [a, b] ∨ S = [a, c] ∨ S = [a, d] ∨ S = [b, c] ∨ S = [b, d] ∨ S = [c, d] ∨
          S = [a, b, c] ∨ S = [a, b, d] ∨ S = [a, c, d] ∨ S = [b, c, d] ∨ S = [a, b, c, d] := by
        intro a b c d S' h
        cases h with
        | cons _ h1 =>
          cases h1 with
          | cons _ h2 =>
            cases h2 with
            | cons _ h3 =>
              cases h3 with
              | cons _ h4 => cases h4; tauto
              | cons_cons _ h4 => cases h4; tauto
            | cons_cons _ h3 =>
              cases h3 with
              | cons _ h4 => cases h4; tauto
              | cons_cons _ h4 => cases h4; tauto
          | cons_cons _ h2 =>
            cases h2 with
            | cons _ h3 =>
              cases h3 with
              | cons _ h4 => cases h4; tauto
              | cons_cons _ h4 => cases h4; tauto
            | cons_cons _ h3 =>
              cases h3 with
              | cons _ h4 => cases h4; tauto
              | cons_cons _ h4 => cases h4; tauto
        | cons_cons _ h1 =>
          cases h1 with
          | cons _ h2 =>
            cases h2 with
            | cons _ h3 =>
              cases h3 with
              | cons _ h4 => cases h4; tauto
              | cons_cons _ h4 => cases h4; tauto
            | cons_cons _ h3 =>
              cases h3 with
              | cons _ h4 => cases h4; tauto
              | cons_cons _ h4 => cases h4; tauto
          | cons_cons _ h2 =>
            cases h2 with
            | cons _ h3 =>
              cases h3 with
              | cons _ h4 => cases h4; tauto
              | cons_cons _ h4 => cases h4; tauto
            | cons_cons _ h3 =>
              cases h3 with
              | cons _ h4 => cases h4; tauto
              | cons_cons _ h4 => cases h4; tauto
      have ha_z : ((2 ^ (2 * n) : ℕ) : ℤ) = (t : ℤ) ^ 2 := by exact_mod_cast ha_eq
      have hb_z : ((2 ^ (n + 1) : ℕ) : ℤ) = 2 * (t : ℤ) := by exact_mod_cast hb_eq
      have hd_z : (((2 ^ n - 1) ^ 2 : ℕ) : ℤ) = ((t : ℤ) - 1) ^ 2 := by
        change (((t - 1) ^ 2 : ℕ) : ℤ) = _; rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
      have ht8_z : (8 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht8
      rcases hsub_cases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · simp only [List.sum_cons, List.sum_nil, add_zero, ha_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, hb_z]; nlinarith
      · decide
      · simp only [List.sum_cons, List.sum_nil, add_zero, hd_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, ha_z, hb_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, ha_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, ha_z, hd_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, hb_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, hb_z, hd_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, hd_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, ha_z, hb_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, ha_z, hb_z, hd_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, ha_z, hd_z]; nlinarith
      · simp only [List.sum_cons, List.sum_nil, add_zero, hb_z, hd_z]; nlinarith
      · simp [L] at hlen
    · have hprod_eq : ((L n).map Int.natAbs).prod = 2 ^ (2 * n) * 2 ^ (n + 1) * 1 * (2 ^ n - 1) ^ 2 := by
        dsimp only [L]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.natAbs_neg,
          Int.natAbs_natCast, Int.natAbs_one, mul_one]
        ring
      have hrad_le : radical ((L n).map Int.natAbs).prod ≤ 2 * (2 ^ n - 1) := by
        rw [hprod_eq]
        refine radical_le_of_prime_dvd_me3 (Nat.mul_pos (by decide) (by omega)) fun p hp hpd ↦ ?_
        rw [mul_one] at hpd
        rcases hp.dvd_mul.mp hpd with h2pow | hsq
        · rcases hp.dvd_mul.mp h2pow with h1 | h2
          · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h1) _
          · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h2) _
        · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hsq) 2
      have hlt : 2 * (2 ^ n - 1) < 2 ^ (n + 1) := by rw [pow_succ']; omega
      exact lt_of_le_of_lt hrad_le hlt
  by_cases hα_pos : 0 < α
  · have hδ_pos : 0 < 2 - α := by linarith
    obtain ⟨m₀, hm₀_ge3, hm₀_gt⟩ := two_pow_rpow_gt_eventually_me3 (M := C * (2 : ℝ) ^ α) hδ_pos
    have hv := hvalid m₀ hm₀_ge3
    have hmem : ((2 ^ (2 * m₀) : ℕ) : ℤ) ∈ L m₀ := by simp [L]
    have hbd := hbound (L m₀) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 _ hmem
    rw [Int.natAbs_natCast] at hbd
    have hrad_r : (radical ((L m₀).map Int.natAbs).prod : ℝ) ^ α ≤
        ((2 ^ (m₀ + 1) : ℕ) : ℝ) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hv.2.2.2.2.2.le) hα_pos.le
    have h2m_rpos : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by positivity
    have h2m_eq : ((2 ^ (m₀ + 1) : ℕ) : ℝ) ^ α = (2 : ℝ) ^ α * ((2 ^ m₀ : ℕ) : ℝ) ^ α := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    have hL_eq : ((2 ^ (2 * m₀) : ℕ) : ℝ) = ((2 ^ m₀ : ℕ) : ℝ) ^ (2 - α) * ((2 ^ m₀ : ℕ) : ℝ) ^ α := by
      rw [← Real.rpow_add h2m_rpos, show (2 - α) + α = ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, ← Nat.cast_pow, ← pow_mul, mul_comm]
    have hcomb : ((2 ^ m₀ : ℕ) : ℝ) ^ (2 - α) * ((2 ^ m₀ : ℕ) : ℝ) ^ α <
        (C * (2 : ℝ) ^ α) * ((2 ^ m₀ : ℕ) : ℝ) ^ α := by
      rw [← hL_eq]
      calc ((2 ^ (2 * m₀) : ℕ) : ℝ)
          < C * (radical ((L m₀).map Int.natAbs).prod : ℝ) ^ α := hbd
        _ ≤ C * ((2 ^ (m₀ + 1) : ℕ) : ℝ) ^ α := mul_le_mul_of_nonneg_left hrad_r hC_pos.le
        _ = (C * (2 : ℝ) ^ α) * ((2 ^ m₀ : ℕ) : ℝ) ^ α := by rw [h2m_eq]; ring
    have hlt := lt_of_mul_lt_mul_right hcomb (Real.rpow_nonneg h2m_rpos.le α)
    linarith [hm₀_gt m₀ le_rfl]
  · -- `α ≤ 0`: `rad ^ α ≤ 1`, so `2^(2n) < C` for all `n ≥ 3`, contradicting Archimedean!
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt C
    set n : ℕ := max m₀ 3
    have hv := hvalid n (le_max_right _ _)
    have hmem : ((2 ^ (2 * n) : ℕ) : ℤ) ∈ L n := by simp [L]
    have hbd := hbound (L n) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 _ hmem
    rw [Int.natAbs_natCast] at hbd
    have hrad_ge1 : (1 : ℝ) ≤ (radical ((L n).map Int.natAbs).prod : ℝ) :=
      Nat.one_le_cast.mpr (radical_pos_me3 _)
    have hrpow_le1 : (radical ((L n).map Int.natAbs).prod : ℝ) ^ α ≤ 1 := by
      calc (radical ((L n).map Int.natAbs).prod : ℝ) ^ α
          ≤ (radical ((L n).map Int.natAbs).prod : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hrad_ge1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hC_lt : C < ((2 ^ (2 * n) : ℕ) : ℝ) := by
      have h1 : (m₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have h2 : n < 2 ^ (2 * n) := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h3 : (n : ℝ) < ((2 ^ (2 * n) : ℕ) : ℝ) := Nat.cast_lt.mpr h2
      linarith
    have hbd' : ((2 ^ (2 * n) : ℕ) : ℝ) < C := by
      calc ((2 ^ (2 * n) : ℕ) : ℝ)
          < C * (radical ((L n).map Int.natAbs).prod : ℝ) ^ α := hbd
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hrpow_le1 hC_pos.le
        _ = C := mul_one C
    linarith

/-! ### Block 1 — General Forced Cyclotomic Cylinders `H^{(a,b)}_{i,j}` (`0 Poly`, `EffectiveABC` Alone) -/

/-- **[Block 1 — Thm 6: Integrality & Parity of Forced Cyclotomic Cylinders `H^{(a,b)}_{i,j}`]**:
If two distinct odd prime powers `q_i ^ (2 e_i + 1)` and `q_j ^ (2 e_j + 1)` lie on the rational
cylinder `x_i = 1 / t ^ a`, `x_j = 1 / (∑_{s < a} t ^ s) ^ b` with `t > 0` and `2 ≤ a, 2 ≤ b`,
then `t = T ∈ ℕ`, `Odd a`, `Odd b`, `3 ≤ a`, `3 ≤ b`, `T = q_i ^ m`, `∑_{s < a} T ^ s = q_j ^ k`,
with odd `m, k ≥ 1`, `2 e_i + 1 = a * m`, and `2 e_j + 1 = b * k`. -/
theorem cyclotomic_cylinder_integrality_and_parity
    {q_i q_j e_i e_j a b : ℕ} (hq_i : q_i.Prime) (hq_j : q_j.Prime)
    (_he_i : 1 ≤ e_i) (_he_j : 1 ≤ e_j) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (t : ℚ) (ht_pos : 0 < t)
    (hx_i : (1 : ℚ) / (q_i ^ (2 * e_i + 1) : ℕ) = 1 / t ^ a)
    (hx_j : (1 : ℚ) / (q_j ^ (2 * e_j + 1) : ℕ) = 1 / (∑ s ∈ Finset.range a, t ^ s) ^ b) :
    ∃ T m k : ℕ,
      (t = (T : ℚ)) ∧
      Odd a ∧ Odd b ∧ 3 ≤ a ∧ 3 ≤ b ∧
      Odd m ∧ Odd k ∧ 1 ≤ m ∧ 1 ≤ k ∧
      2 * e_i + 1 = a * m ∧
      2 * e_j + 1 = b * k ∧
      T = q_i ^ m ∧
      ∑ s ∈ Finset.range a, T ^ s = q_j ^ k := by
  have hqi_pow_pos : (0 : ℚ) < ((q_i ^ (2 * e_i + 1) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (pow_pos hq_i.pos _)
  have hqj_pow_pos : (0 : ℚ) < ((q_j ^ (2 * e_j + 1) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (pow_pos hq_j.pos _)
  have hta_eq : t ^ a = ((q_i ^ (2 * e_i + 1) : ℕ) : ℚ) := by
    have h1 := congrArg (fun z : ℚ ↦ z⁻¹) hx_i
    simpa only [one_div, inv_inv] using h1.symm
  -- Write `t = T / d` with `Coprime T d` and prove `d = 1`.
  have hnum_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
  set T : ℕ := t.num.natAbs
  have hnum_eq : t.num = (T : ℤ) := (Int.natAbs_of_nonneg hnum_pos.le).symm
  have ht_div : t = (T : ℚ) / (t.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den t, hnum_eq]
    simp only [Int.cast_natCast]
  have hden_pos : (0 : ℚ) < (t.den : ℚ) := Nat.cast_pos.mpr t.den_pos
  have hT_pow_eq : T ^ a = q_i ^ (2 * e_i + 1) * t.den ^ a := by
    have hdiv : (T : ℚ) ^ a = t ^ a * (t.den : ℚ) ^ a := by
      have h1 : (T : ℚ) = t * (t.den : ℚ) := ((eq_div_iff hden_pos.ne').mp ht_div).symm
      rw [h1, mul_pow]
    rw [hta_eq] at hdiv
    have hq_eq : ((T ^ a : ℕ) : ℚ) = ((q_i ^ (2 * e_i + 1) * t.den ^ a : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow t.den a]; exact hdiv
    exact Nat.cast_injective hq_eq
  have hcop_Td : Nat.Coprime (T ^ a) (t.den ^ a) := (t.reduced.pow_left a).pow_right a
  have hden_pow_eq1 : t.den ^ a = 1 := by
    have hdvd : t.den ^ a ∣ T ^ a := ⟨q_i ^ (2 * e_i + 1), by rw [mul_comm]; exact hT_pow_eq⟩
    exact Nat.eq_one_of_dvd_one (by rw [← hcop_Td.gcd_eq_one]; exact Nat.dvd_gcd hdvd dvd_rfl)
  have hden_eq1 : t.den = 1 := by
    by_contra hne
    have hge2 : 2 ≤ t.den := by have := t.den_pos; omega
    have hpow : 2 ≤ t.den ^ a := le_trans (by omega : 2 ≤ 2 ^ 1)
      (le_trans (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ a)) (Nat.pow_le_pow_left hge2 a))
    omega
  have ht_eq_T : t = (T : ℚ) := by rw [ht_div, hden_eq1, Nat.cast_one, div_one]
  have hTa_nat : T ^ a = q_i ^ (2 * e_i + 1) := by
    rw [hden_eq1, one_pow, mul_one] at hT_pow_eq; exact hT_pow_eq
  -- `T ∣ q_i ^ (2 * e_i + 1)`, so `T = q_i ^ m` and `a * m = 2 * e_i + 1`.
  have hT_dvd : T ∣ q_i ^ (2 * e_i + 1) := by
    rw [← hTa_nat]; exact dvd_pow_self T (by omega)
  obtain ⟨m, _, hT_eq⟩ := (Nat.dvd_prime_pow hq_i).mp hT_dvd
  have ham_eq : 2 * e_i + 1 = a * m := by
    have h1 : q_i ^ (m * a) = q_i ^ (2 * e_i + 1) := by rw [pow_mul, ← hT_eq]; exact hTa_nat
    have h2 : m * a = 2 * e_i + 1 := Nat.pow_right_injective hq_i.two_le h1
    rw [← h2, mul_comm]
  have ha_odd : Odd a := odd_of_dvd_odd_me3 (b := 2 * e_i + 1) (Nat.odd_iff.mpr (by omega)) ⟨m, ham_eq⟩
  have hm_odd : Odd m := odd_of_dvd_odd_me3 (b := 2 * e_i + 1) (Nat.odd_iff.mpr (by omega))
    ⟨a, by rw [mul_comm m a]; exact ham_eq⟩
  have ha3 : 3 ≤ a := by rcases ha_odd with ⟨r, hr⟩; omega
  have hm1 : 1 ≤ m := by rcases hm_odd with ⟨r, hr⟩; omega
  -- Similarly for `q_j`!
  have hsum_pow_q : ((∑ s ∈ Finset.range a, T ^ s : ℕ) : ℚ) ^ b = ((q_j ^ (2 * e_j + 1) : ℕ) : ℚ) := by
    have h1 := congrArg (fun z : ℚ ↦ z⁻¹) hx_j
    simp only [one_div, inv_inv] at h1
    rw [ht_eq_T] at h1
    simpa only [Nat.cast_sum, Nat.cast_pow] using h1.symm
  have hsum_pow_nat : (∑ s ∈ Finset.range a, T ^ s) ^ b = q_j ^ (2 * e_j + 1) := by
    exact Nat.cast_injective (R := ℚ) (by rw [Nat.cast_pow]; exact hsum_pow_q)
  have hsum_dvd : ∑ s ∈ Finset.range a, T ^ s ∣ q_j ^ (2 * e_j + 1) := by
    rw [← hsum_pow_nat]; exact dvd_pow_self _ (by omega)
  obtain ⟨k, _, hsum_eq⟩ := (Nat.dvd_prime_pow hq_j).mp hsum_dvd
  have hbk_eq : 2 * e_j + 1 = b * k := by
    have h1 : q_j ^ (k * b) = q_j ^ (2 * e_j + 1) := by rw [pow_mul, ← hsum_eq]; exact hsum_pow_nat
    have h2 : k * b = 2 * e_j + 1 := Nat.pow_right_injective hq_j.two_le h1
    rw [← h2, mul_comm]
  have hb_odd : Odd b := odd_of_dvd_odd_me3 (b := 2 * e_j + 1) (Nat.odd_iff.mpr (by omega)) ⟨k, hbk_eq⟩
  have hk_odd : Odd k := odd_of_dvd_odd_me3 (b := 2 * e_j + 1) (Nat.odd_iff.mpr (by omega))
    ⟨b, by rw [mul_comm k b]; exact hbk_eq⟩
  have hb3 : 3 ≤ b := by rcases hb_odd with ⟨r, hr⟩; omega
  have hk1 : 1 ≤ k := by rcases hk_odd with ⟨r, hr⟩; omega
  exact ⟨T, m, k, ht_eq_T, ha_odd, hb_odd, ha3, hb3, hm_odd, hk_odd, hm1, hk1,
    ham_eq, hbk_eq, hT_eq, hsum_eq⟩

/-- **[Block 1 — Thm 7: Uniform `k ≥ 3` Nagell–Ljunggren *abc* Bound on `H^{(a,b)}_{i,j}`]**:
For any integer `T ≥ 2`, prime `q_j`, `3 ≤ a`, and `3 ≤ k` satisfying `∑_{s < a} T ^ s = q_j ^ k`,
`EffectiveABC` at `ε = 1 / 24` gives `(T : ℝ) ^ 16 < K (1 / 24) ^ 72 * 2 ^ 25`, UNIFORM in `a, b`! -/
theorem cyclotomic_cylinder_k_ge3_uniform_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {T q_j a k : ℕ} (hT : 2 ≤ T) (hq_j : q_j.Prime)
    (ha3 : 3 ≤ a) (hk3 : 3 ≤ k)
    (heq : ∑ s ∈ Finset.range a, T ^ s = q_j ^ k) :
    (T : ℝ) ^ 16 < K (1 / 24) ^ 72 * 2 ^ 25 := by
  have hT_pos : 0 < T := by omega
  have hsum : 1 + (T - 1) * q_j ^ k = T ^ a := by
    rw [← heq]; exact one_add_pred_mul_geom_sum_range (by omega) a
  have hB_pos : 0 < (T - 1) * q_j ^ k := Nat.mul_pos (by omega) (pow_pos hq_j.pos k)
  have hR_pos : 0 < q_j * (T - 1) * T := Nat.mul_pos (Nat.mul_pos hq_j.pos (by omega)) hT_pos
  have hrad_le : radical (1 * ((T - 1) * q_j ^ k) * T ^ a) ≤ q_j * (T - 1) * T := by
    refine radical_le_of_prime_dvd_me3 hR_pos fun p hp hpd ↦ ?_
    rw [one_mul] at hpd
    rcases hp.dvd_mul.mp hpd with h1 | hTa
    · rcases hp.dvd_mul.mp h1 with hTm1 | hqjk
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hTm1 _) T
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hqjk) _) T
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hTa) _
  have hqj3_lt : q_j ^ 3 < 2 * T ^ (a - 1) := by
    have h1 : q_j ^ 3 ≤ q_j ^ k := Nat.pow_le_pow_right hq_j.pos hk3
    have h2 : ∑ s ∈ Finset.range a, T ^ s < 2 * T ^ (a - 1) := by
      simpa only [show (a - 1) + 1 = a by omega] using geom_sum_lt_two_mul_pow hT (a - 1)
    omega
  have hR3_lt : (q_j * (T - 1) * T) ^ 3 < 2 * T ^ (a + 5) := by
    have h2 : (T - 1) ^ 3 * T ^ 3 ≤ T ^ 6 := by
      have : (T - 1) ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left (Nat.sub_le T 1) 3
      calc (T - 1) ^ 3 * T ^ 3 ≤ T ^ 3 * T ^ 3 := Nat.mul_le_mul_right _ this
        _ = T ^ 6 := by ring
    calc (q_j * (T - 1) * T) ^ 3 = q_j ^ 3 * ((T - 1) ^ 3 * T ^ 3) := by ring
      _ < (2 * T ^ (a - 1)) * T ^ 6 := Nat.mul_lt_mul_of_lt_of_le hqj3_lt h2 (pow_pos hT_pos 6)
      _ = 2 * (T ^ (a - 1) * T ^ 6) := by ring
      _ = 2 * T ^ (a + 5) := by rw [← pow_add, show (a - 1) + 6 = a + 5 by omega]
  have habc := abc_nat_pow_me3 K hABC 24 Nat.one_pos hB_pos hsum (Nat.coprime_one_left _) hrad_le (by decide)
  rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at habc
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hcube := pow_lt_pow_left₀ habc (by positivity) (by decide : 3 ≠ 0)
  have hR3_r : ((q_j * (T - 1) * T : ℕ) : ℝ) ^ 3 < 2 * (T : ℝ) ^ (a + 5) := by exact_mod_cast hR3_lt
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hcomb : (T : ℝ) ^ (47 * a - 125) * (T : ℝ) ^ (25 * (a + 5)) <
      (K (1 / 24) ^ 72 * 2 ^ 25) * (T : ℝ) ^ (25 * (a + 5)) := by
    have hL : (T : ℝ) ^ (47 * a - 125) * (T : ℝ) ^ (25 * (a + 5)) = (((T ^ a : ℕ) : ℝ) ^ 24) ^ 3 := by
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
      exact congrArg ((T : ℝ) ^ ·) (by omega)
    rw [hL]
    calc (((T ^ a : ℕ) : ℝ) ^ 24) ^ 3
        < (K (1 / 24) ^ 24 * ((q_j * (T - 1) * T : ℕ) : ℝ) ^ 25) ^ 3 := hcube
      _ = K (1 / 24) ^ 72 * (((q_j * (T - 1) * T : ℕ) : ℝ) ^ 3) ^ 25 := by ring
      _ < K (1 / 24) ^ 72 * (2 * (T : ℝ) ^ (a + 5)) ^ 25 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR3_r (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 24) ^ 72 * 2 ^ 25) * (T : ℝ) ^ (25 * (a + 5)) := by
          rw [mul_pow, ← pow_mul, ← mul_assoc, mul_comm (a + 5) 25]
  have hgap := lt_of_mul_lt_mul_right hcomb (by positivity)
  exact lt_of_le_of_lt (pow_le_pow_right₀ hT_ge1 (by omega : 16 ≤ 47 * a - 125)) hgap

/-- Helper: Position C (`q₀ = 3`) with `b = 3, q_j ^ 2 + q_j + 1 = 3 * q_l ^ 2`, `3 ≤ m`,
`T = 3 ^ m`, `q_j = ∑_{s < a} T ^ s` (`3 ≤ a`): proves `1 + T = 4 * P.v ^ 2` and bounds `T`
uniformly via *abc* at `ε = 1 / 4`. -/
private theorem cyclotomic_cylinder_posC_q0_eq3_T_bound_me3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q_j q_l a m : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hpf_set : P.index.primeFactors = {3, q_j, q_l})
    (h3_m : 3 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)))
    (ha3 : 3 ≤ a) (hm3 : 3 ≤ m)
    (hei_eq : 2 * P.m.factorization 3 + 1 = a * m)
    (hqj_eq : ∑ s ∈ Finset.range a, (3 ^ m) ^ s = q_j)
    (hql_eq : q_j ^ 2 + q_j + 1 = 3 * q_l ^ 2) :
    ((3 ^ m : ℕ) : ℝ) < 4 * (K (1 / 4) ^ 4 * 6 ^ 5) ^ 2 := by
  set T : ℕ := 3 ^ m
  have hT_ge27 : 27 ≤ T := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) hm3)
  have hqj_gt_T2 : T ^ 2 < q_j := by
    rw [← hqj_eq]
    have hsub : ∑ s ∈ Finset.range 3, T ^ s ≤ ∑ s ∈ Finset.range a, T ^ s :=
      Finset.sum_le_sum_of_subset (Finset.range_mono ha3)
    have h3 : ∑ s ∈ Finset.range 3, T ^ s = 1 + T + T ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
    omega
  have hqj_gt_T : T < q_j := lt_of_le_of_lt (Nat.le_self_pow (by decide) T) hqj_gt_T2
  have hql_gt_T : T < q_l := by
    have h1 : 3 * T ^ 2 < 3 * q_l ^ 2 := by
      have hT4 : 3 * T ^ 2 < T ^ 4 := by
        have hsq : 3 < T ^ 2 := by nlinarith
        calc 3 * T ^ 2 < T ^ 2 * T ^ 2 := Nat.mul_lt_mul_of_pos_right hsq (by positivity)
          _ = T ^ 4 := by ring
      have hqj2 : T ^ 4 < q_j ^ 2 := by
        simpa only [← pow_mul] using Nat.pow_lt_pow_left hqj_gt_T2 (by decide : 2 ≠ 0)
      omega
    have h2 : T ^ 2 < q_l ^ 2 := Nat.lt_of_mul_lt_mul_left h1
    nlinarith
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 3 h3_m hp_dvd
  set g : ℕ := eulerGeneratorCofactor P 3
  have hg_pos : 0 < g := hstruct.1
  have hpg_eq : P.p * g = σ 1 (3 ^ (2 * P.m.factorization 3)) := hstruct.2.1
  have hT_odd : Odd T := Odd.pow ⟨1, rfl⟩
  have h2_dvd_Tm1 : 2 ∣ T - 1 := by rcases hT_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hσ3_eq : σ 1 (3 ^ (2 * P.m.factorization 3)) = ((T - 1) / 2) * q_j := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow (by decide : Nat.Prime 3) (2 * P.m.factorization 3)
    have hTa_eq : 3 ^ (2 * P.m.factorization 3 + 1) = T ^ a := by
      dsimp only [T]; rw [hei_eq, mul_comm a m, pow_mul]
    rw [hTa_eq] at hgeom
    have h1 : 2 * σ 1 (3 ^ (2 * P.m.factorization 3)) + 1 = T ^ a := by omega
    have h2 : 1 + (T - 1) * q_j = T ^ a := by
      rw [← hqj_eq]; exact one_add_pred_mul_geom_sum_range (by omega) a
    have h3 : 2 * (((T - 1) / 2) * q_j) = (T - 1) * q_j := by
      rw [← mul_assoc, Nat.mul_div_cancel' h2_dvd_Tm1]
    omega
  rw [hσ3_eq] at hpg_eq
  have hp_ndvd_qj : ¬ P.p ∣ q_j := by
    intro hd
    have hqj_d : q_j ∈ P.index.primeFactors := by rw [hpf_set]; simp
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
    have hp_m : P.p ∣ P.m := P.hp_prime.dvd_of_dvd_pow
      (dvd_trans (dvd_trans hd (Nat.dvd_of_mem_primeFactors hqj_d)) hd_dvd_m2)
    exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_m)
  have hp_dvd_half : P.p ∣ (T - 1) / 2 :=
    (P.hp_prime.dvd_mul.mp ⟨g, hpg_eq.symm⟩).resolve_right hp_ndvd_qj
  rcases hp_dvd_half with ⟨h, hh⟩
  have hg_eq_hqj : g = h * q_j :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by rw [hpg_eq, hh]; ring)
  have hh_eq1 : h = 1 := by
    by_contra hne1
    have hh_pos : 0 < h := by
      by_contra h0; have hz : h = 0 := by omega
      rw [hz, zero_mul] at hg_eq_hqj; omega
    obtain ⟨r, hr_p, hr_dvd_h⟩ := Nat.exists_prime_and_dvd hne1
    have hr_dvd_g : r ∣ g := dvd_trans hr_dvd_h ⟨q_j, hg_eq_hqj⟩
    have hr_mem : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd_g hstruct.2.2.2.2.2.1, (index_pos_me3 P).ne'⟩
    rw [hpf_set] at hr_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    have hr_le_h : r ≤ h := Nat.le_of_dvd hh_pos hr_dvd_h
    have hh_lt_T : h < T := by
      have h1 : h ≤ P.p * h := Nat.le_mul_of_pos_left h P.hp_prime.pos
      have h2 : (T - 1) / 2 < T := Nat.div_lt_of_lt_mul (by omega)
      omega
    rcases hr_mem with rfl | rfl | rfl
    · exact (by decide : ¬ (3 : ℕ) ∣ 1)
        (by rw [← hstruct.2.2.2.1.gcd_eq_one]; exact Nat.dvd_gcd hr_dvd_g dvd_rfl)
    · omega
    · omega
  have h2p_eq : 2 * P.p = T - 1 := by
    rw [hh_eq1, mul_one] at hh; rw [← hh, Nat.mul_div_cancel' h2_dvd_Tm1]
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime 1] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add] at h
    omega
  have h1T_eq : 1 + T = 4 * P.s * P.v ^ 2 := by
    have h4 : 4 * P.s * P.v ^ 2 = 2 * (2 * P.s * P.v ^ 2) := by ring
    omega
  have hs_eq1 : P.s = 1 := by
    by_contra hne1
    obtain ⟨r, hr_p, hr_dvd_s⟩ := Nat.exists_prime_and_dvd hne1
    have hr_mem : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd_s (dvd_mul_right P.s (P.u ^ 2)), (index_pos_me3 P).ne'⟩
    rw [hpf_set] at hr_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    have hr_dvd_1T : r ∣ 1 + T := dvd_trans hr_dvd_s ⟨4 * P.v ^ 2, by rw [h1T_eq]; ring⟩
    have hr_le : 4 * r ≤ 1 + T := by
      have h1 : 4 * r ≤ 4 * P.s := Nat.mul_le_mul_left 4 (Nat.le_of_dvd P.hs_pos hr_dvd_s)
      have h2 : 4 * P.s ≤ 4 * P.s * P.v ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos P.hv_pos 2)
      omega
    rcases hr_mem with rfl | rfl | rfl
    · have h3T : 3 ∣ T := dvd_pow_self 3 (by omega)
      have h31 : 3 ∣ 1 := (Nat.dvd_add_left h3T).mp hr_dvd_1T
      exact (by decide : ¬ 3 ∣ 1) h31
    · omega
    · omega
  rw [hs_eq1, mul_one] at h1T_eq
  have hrad_le : radical (1 * T * (4 * P.v ^ 2)) ≤ 6 * P.v := by
    refine radical_le_of_prime_dvd_me3 (Nat.mul_pos (by decide) P.hv_pos) fun p hp hpd ↦ ?_
    rw [one_mul] at hpd
    rcases hp.dvd_mul.mp hpd with hT' | h4v2
    · exact dvd_mul_of_dvd_left (dvd_trans (hp.dvd_of_dvd_pow hT') (by decide : 3 ∣ 6)) P.v
    · rcases hp.dvd_mul.mp h4v2 with h4 | hv2
      · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using h4)
        exact dvd_mul_of_dvd_left (dvd_trans hp2 (by decide : 2 ∣ 6)) P.v
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hv2) 6
  have habc := abc_nat_pow_me3 K hABC 4 Nat.one_pos (by omega : 0 < T)
    h1T_eq (Nat.coprime_one_left T) hrad_le (by decide)
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at habc
  have hv_pos : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
  have hv_lt : (P.v : ℝ) < K (1 / 4) ^ 4 * 6 ^ 5 := by
    have hcomb : (P.v : ℝ) ^ 3 * (P.v : ℝ) ^ 5 < (K (1 / 4) ^ 4 * 6 ^ 5) * (P.v : ℝ) ^ 5 := by
      calc (P.v : ℝ) ^ 3 * (P.v : ℝ) ^ 5 ≤ 256 * (P.v : ℝ) ^ 8 := by nlinarith [pow_pos hv_pos 8]
        _ = ((4 * P.v ^ 2 : ℕ) : ℝ) ^ 4 := by push_cast; ring
        _ < K (1 / 4) ^ 4 * ((6 * P.v : ℕ) : ℝ) ^ 5 := habc
        _ = (K (1 / 4) ^ 4 * 6 ^ 5) * (P.v : ℝ) ^ 5 := by push_cast; ring
    have hv3 : (P.v : ℝ) ^ 3 < K (1 / 4) ^ 4 * 6 ^ 5 := lt_of_mul_lt_mul_right hcomb (by positivity)
    calc (P.v : ℝ) ≤ (P.v : ℝ) ^ 3 := le_self_pow₀ (Nat.one_le_cast.mpr P.hv_pos) (by decide)
      _ < K (1 / 4) ^ 4 * 6 ^ 5 := hv3
  have hT_lt : (T : ℝ) < 4 * (P.v : ℝ) ^ 2 := by
    have : T < 4 * P.v ^ 2 := by omega
    exact_mod_cast this
  calc (T : ℝ) < 4 * (P.v : ℝ) ^ 2 := hT_lt
    _ < 4 * (K (1 / 4) ^ 4 * 6 ^ 5) ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv_lt hv_pos.le (by decide)) (by norm_num)

/-- **[Block 1 — Thm 8: Complete Closure of Position B (`q₀ = q_l`) & Position C (`q₀ = q_i`) on `H^{(a,b)}_{i,j}`]**:
Under `EffectiveABCConjectureStmt K` alone (`0 Poly`), closes EVERY OPN with `P.α = 1`, `ω(d) = 3`
lying on the general cyclotomic cylinder `H^{(a,b)}_{i,j}` (`2 ≤ a, 2 ≤ b`, including `b = 5, 7`)
whenever `j ≠ i₀` (i.e., both Position B and Position C!). -/
theorem cyclotomic_cylinder_posB_posC_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q : Fin 3 → ℕ), Function.Injective q →
        (∀ i, q i ∈ P.index.primeFactors) →
        P.index.primeFactors = {q 0, q 1, q 2} →
        ∀ (i₀ i j : Fin 3),
          P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))) →
          i ≠ j → j ≠ i₀ →
          (∃ t : ℚ, 0 < t ∧
            (1 : ℚ) / (q i ^ (2 * P.m.factorization (q i) + 1) : ℕ) = 1 / t ^ a ∧
            (1 : ℚ) / (q j ^ (2 * P.m.factorization (q j) + 1) : ℕ) =
              1 / (∑ s ∈ Finset.range a, t ^ s) ^ b) →
          n < B := by
  -- Assemble a single bound `M_coord` for two-coordinate fixing, `R_u` for radical bounding, and `T17-B`.
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
  have hK4_pos : 0 < K (1 / 4) := (hABC (1 / 4) (by norm_num)).1
  set M_q_real : ℝ :=
    max (max (K (1 / 24) ^ 72 * 2 ^ 25 * ((b : ℝ) ^ 75 + 1))
          (K (1 / 12) ^ 24 * 2 ^ 13 * ((b : ℝ) ^ 26 + 1)))
      (max (4 * (K (1 / 4) ^ 4 * 6 ^ 5) ^ 2) ((b ^ 2 + b + 3 : ℕ) : ℝ))
  obtain ⟨M_T, hM_T⟩ := exists_nat_gt M_q_real
  set M_coord : ℕ := max (M_T ^ a) ((2 * M_T ^ a) ^ b)
  obtain ⟨B_two, hB_two⟩ := lock_c_omega_three_two_coords_fixed_closed K hABC M_coord
  set M₂₄ : ℝ := max (K (1 / 24)) 1
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  obtain ⟨R_u, hR_u⟩ := exists_nat_gt (max (M₂₄ ^ 15) (M₉₆ ^ 169))
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_u
  obtain ⟨B_t17, hB_t17⟩ : ∃ B : ℕ, 2 ^ (4 ^ (2 * (a + b + 4) + 2)) ≤ B := ⟨_, le_rfl⟩
  refine ⟨max B_two (max B_rad B_t17),
    fun n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i j hp_dvd hij hj0 ⟨t, ht_pos, hxi, hxj⟩ ↦ ?_⟩
  have hqi_p : (q i).Prime := Nat.prime_of_mem_primeFactors (hq_mem i)
  have hqj_p : (q j).Prime := Nat.prime_of_mem_primeFactors (hq_mem j)
  have hqi_odd : Odd (q i) := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors (hq_mem i))
  have hqi_ge3 : 3 ≤ q i := prime_ge3_of_mem_index_me3 hodd P (hq_mem i)
  obtain ⟨hqi_m, hei_pos⟩ := prime_mem_m_of_mem_index_me3 P (hq_mem i)
  obtain ⟨hqj_m, hej_pos⟩ := prime_mem_m_of_mem_index_me3 P (hq_mem j)
  obtain ⟨hq0_m, _⟩ := prime_mem_m_of_mem_index_me3 P (hq_mem i₀)
  obtain ⟨T, m, k, _, ha_odd, hb_odd, ha3, hb3, hm_odd, hk_odd, hm1, hk1,
    ham_eq, hbk_eq, hT_eq, hsum_eq⟩ :=
    cyclotomic_cylinder_integrality_and_parity hqi_p hqj_p hei_pos hej_pos ha hb t ht_pos hxi hxj
  have hT_ge3 : 3 ≤ T := by rw [hT_eq]; exact le_trans hqi_ge3 (Nat.le_self_pow (by omega) _)
  -- Helper: if `T ≤ M_T`, both coordinates `i, j` are `≤ M_coord`, closing via `hB_two`!
  have hclose_T_le : T ≤ M_T → n < max B_two (max B_rad B_t17) := fun hT_le ↦ by
    have hfix_i : q i ^ (2 * P.m.factorization (q i) + 1) ≤ M_coord := by
      rw [ham_eq, mul_comm a m, pow_mul, ← hT_eq]
      exact le_trans (Nat.pow_le_pow_left hT_le a) (le_max_left _ _)
    have hfix_j : q j ^ (2 * P.m.factorization (q j) + 1) ≤ M_coord := by
      have hsum_le : ∑ s ∈ Finset.range a, T ^ s ≤ 2 * M_T ^ a := by
        have h1 : ∑ s ∈ Finset.range a, T ^ s < 2 * T ^ (a - 1) := by
          simpa only [show (a - 1) + 1 = a by omega] using geom_sum_lt_two_mul_pow (by omega) (a - 1)
        have h2 : T ^ (a - 1) ≤ T ^ a := Nat.pow_le_pow_right (by omega) (Nat.sub_le a 1)
        have h3 : T ^ a ≤ M_T ^ a := Nat.pow_le_pow_left hT_le a
        omega
      rw [hbk_eq, mul_comm b k, pow_mul, ← hsum_eq]
      exact le_trans (Nat.pow_le_pow_left hsum_le b) (le_max_right _ _)
    exact lt_of_lt_of_le (hB_two n hodd hperf P hα1 q hq_inj hq_mem hpf i j hij hfix_i hfix_j)
      (le_max_left _ _)
  -- Step 1: If `3 ≤ k`, uniform Nagell–Ljunggren *abc* bounds `T ≤ M_T`!
  by_cases hk3 : 3 ≤ k
  · have hT16 := cyclotomic_cylinder_k_ge3_uniform_abc K hABC (by omega : 2 ≤ T) hqj_p ha3 hk3 hsum_eq
    have hT_lt : (T : ℝ) < (M_T : ℝ) := by
      have h1 : (T : ℝ) ≤ (T : ℝ) ^ 16 := le_self_pow₀ (Nat.one_le_cast.mpr (by omega)) (by decide)
      have h2 : K (1 / 24) ^ 72 * 2 ^ 25 ≤ K (1 / 24) ^ 72 * 2 ^ 25 * ((b : ℝ) ^ 75 + 1) :=
        le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 75])
      exact lt_trans (lt_of_le_of_lt h1 (lt_of_lt_of_le hT16 (le_trans h2
        (le_trans (le_max_left _ _) (le_max_left _ _))))) hM_T
    exact hclose_T_le (Nat.cast_lt.mp hT_lt).le
  · -- Step 2: `k = 1`, so `2 * e_j + 1 = b` and `q_j = ∑_{s < a} T ^ s`.
    have hk_eq1 : k = 1 := by rcases hk_odd with ⟨r, hr⟩; omega
    have hqj_eq : ∑ s ∈ Finset.range a, T ^ s = q j := by rw [hsum_eq, hk_eq1, pow_one]
    have hT_lt_qj : T < q j := by
      rw [← hqj_eq]
      have hsub : ∑ s ∈ Finset.range 3, T ^ s ≤ ∑ s ∈ Finset.range a, T ^ s :=
        Finset.sum_le_sum_of_subset (Finset.range_mono ha3)
      have h3 : ∑ s ∈ Finset.range 3, T ^ s = 1 + T + T ^ 2 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
      omega
    have hqj_le_close : q j ≤ M_T → n < max B_two (max B_rad B_t17) := fun h ↦
      hclose_T_le (by omega)
    obtain ⟨l, hli, hlj, hall⟩ := third_idx_fin3_me3 hij
    have hql_p : (q l).Prime := Nat.prime_of_mem_primeFactors (hq_mem l)
    obtain ⟨hql_m, hel_pos⟩ := prime_mem_m_of_mem_index_me3 P (hq_mem l)
    have hpf_ijl : P.index.primeFactors = {q i, q l, q j} := by
      rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · rcases hall 0 with h | h | h <;> rw [h] <;> simp
        · rcases hall 1 with h | h | h <;> rw [h] <;> simp
        · rcases hall 2 with h | h | h <;> rw [h] <;> simp
      · rintro (rfl | rfl | rfl)
        · fin_cases i <;> simp
        · fin_cases l <;> simp
        · fin_cases j <;> simp
    have hne_il : q i ≠ q l := fun h ↦ hli (hq_inj h).symm
    have hne_ij : q i ≠ q j := fun h ↦ hij (hq_inj h)
    have hne_jl : q j ≠ q l := fun h ↦ hlj (hq_inj h).symm
    -- Factor `σ 1 (q_j ^ (2 * e_j)) = q_i ^ c_i * q_l ^ c_l` and apply pure-`ℕ` LTE!
    have hσj_dvd : σ 1 (q j ^ (2 * P.m.factorization (q j))) ∣ P.index :=
      sigma_other_dvd_index_me3 hodd hperf P hα1 hq0_m hp_dvd hqj_m (fun h ↦ hj0 (hq_inj h))
    have hσj_pos : 0 < σ 1 (q j ^ (2 * P.m.factorization (q j))) :=
      lt_trans (pow_pos hqj_p.pos _) (pow_lt_sigma_me3 hqj_p (by omega))
    have hσj_ndvd : ¬ q j ∣ σ 1 (q j ^ (2 * P.m.factorization (q j))) := fun hd ↦ by
      have h1 := Nat.dvd_iff_mod_eq_zero.mp hd; rw [sigma_prime_pow_mod_self_me3 hqj_p] at h1; omega
    have hσj_fac := dvd_index_avoid_prime_factor_me3 P hpf_ijl hne_il hσj_pos hσj_dvd hσj_ndvd
    set c_i : ℕ := (σ 1 (q j ^ (2 * P.m.factorization (q j)))).factorization (q i)
    set c_l : ℕ := (σ 1 (q j ^ (2 * P.m.factorization (q j)))).factorization (q l)
    have h2ej_eq : 2 * P.m.factorization (q j) + 1 = b := by rw [hbk_eq, hk_eq1, mul_one]
    have hσj_sum : ∑ s ∈ Finset.range b, (q j) ^ s = q i ^ c_i * q l ^ c_l := by
      rw [← h2ej_eq, ← sigma_one_prime_pow hqj_p]; exact hσj_fac.1
    -- Pure-`ℕ` LTE: `q_j ≡ 1 [MOD q_i]`, so `c := q_i ^ c_i ∣ b` and `1 ≤ c ≤ b`!
    have hqj_mod1 : q j ≡ 1 [MOD q i] := by
      rw [Nat.ModEq, ← hqj_eq]
      have hqi_dvd_T : q i ∣ T := by rw [hT_eq]; exact dvd_pow_self (q i) (by omega)
      have hsplit : ∑ s ∈ Finset.range a, T ^ s = 1 + T * ∑ s ∈ Finset.range (a - 1), T ^ s := by
        have ha_s : a = (a - 1) + 1 := by omega
        conv_lhs => rw [ha_s, Finset.sum_range_succ']
        rw [pow_zero, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ by rw [pow_succ']
      rw [hsplit]
      rcases hqi_dvd_T with ⟨w, hw⟩
      rw [hw, mul_assoc, Nat.add_mul_mod_self_left]
    have hlte := odd_prime_geom_sum_factorization_eq_of_mod_eq_one hqi_p hqi_ge3 hqj_mod1 (by omega : 1 ≤ b)
    set c : ℕ := q i ^ c_i
    have hc_dvd_b : c ∣ b := by
      have hci_eq : c_i = (∑ s ∈ Finset.range b, (q j) ^ s).factorization (q i) := by
        dsimp only [c_i]; rw [sigma_one_prime_pow hqj_p, h2ej_eq]
      dsimp only [c]; rw [hci_eq]; exact hlte.2
    have hc_pos : 1 ≤ c := pow_pos hqi_p.pos c_i
    have hc_le_b : c ≤ b := Nat.le_of_dvd (by omega) hc_dvd_b
    -- Split on `c_l = 0`, `3 ≤ c_l`, `c_l = 2`, `c_l = 1`!
    by_cases hcl0 : c_l = 0
    · -- `c_l = 0`: `q_j < b ≤ M_T`!
      rw [hcl0, pow_zero, mul_one] at hσj_sum
      have hqj_lt_b : q j < b := by
        have h1 : q j ^ (b - 1) < ∑ s ∈ Finset.range b, q j ^ s := by
          rw [← h2ej_eq, ← sigma_one_prime_pow hqj_p, Nat.add_sub_cancel]
          exact pow_lt_sigma_me3 hqj_p (by omega)
        have h2 : q j ≤ q j ^ (b - 1) := Nat.le_self_pow (by omega) (q j)
        change ∑ s ∈ Finset.range b, q j ^ s = c at hσj_sum
        omega
      have hM_ge_b : b ≤ M_T := by
        have hb_r : (b : ℝ) < (M_T : ℝ) := by
          have : (b : ℝ) ≤ ((b ^ 2 + b + 3 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          exact lt_of_le_of_lt (le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))) hM_T
        exact (Nat.cast_lt.mp hb_r).le
      exact hqj_le_close (by omega)
    · by_cases hcl3 : 3 ≤ c_l
      · -- `3 ≤ c_l`: *abc* at `ε = 1 / 24` bounds `q_j ≤ M_T`!
        have hbd := geom_sum_eq_c_mul_prime_pow_ge3_abc_me3 K hABC hqj_p hql_p hb3 hc_pos hc_le_b hcl3 hσj_sum
        have hqj_lt : (q j : ℝ) < (M_T : ℝ) := by
          have h1 : (q j : ℝ) ≤ (q j : ℝ) ^ 16 := le_self_pow₀ (Nat.one_le_cast.mpr hqj_p.one_le) (by decide)
          have h2 : K (1 / 24) ^ 72 * 2 ^ 25 * (b : ℝ) ^ 75 ≤
              K (1 / 24) ^ 72 * 2 ^ 25 * ((b : ℝ) ^ 75 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact lt_trans (lt_of_le_of_lt h1 (lt_of_lt_of_le hbd (le_trans h2
            (le_trans (le_max_left _ _) (le_max_left _ _))))) hM_T
        exact hqj_le_close (Nat.cast_lt.mp hqj_lt).le
      · by_cases hcl2 : c_l = 2
        · -- `c_l = 2`: `5 ≤ b` via *abc* at `ε = 1 / 12`; `b = 3` via `q_i = 3`!
          by_cases hb5 : 5 ≤ b
          · have hbd := geom_sum_eq_c_mul_prime_pow_ge2_a_ge5_abc_me3 K hABC hqj_p hql_p
              hb5 hc_pos hc_le_b (by omega) hσj_sum
            have hqj_lt : (q j : ℝ) < (M_T : ℝ) := by
              have h1 : (q j : ℝ) ≤ ((q j ^ b : ℕ) : ℝ) ^ 2 := by
                rw [Nat.cast_pow, ← pow_mul]
                exact le_self_pow₀ (Nat.one_le_cast.mpr hqj_p.one_le) (by omega)
              have h2 : K (1 / 12) ^ 24 * 2 ^ 13 * (b : ℝ) ^ 26 ≤
                  K (1 / 12) ^ 24 * 2 ^ 13 * ((b : ℝ) ^ 26 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              exact lt_trans (lt_of_le_of_lt h1 (lt_of_lt_of_le hbd (le_trans h2
                (le_trans (le_max_right _ _) (le_max_left _ _))))) hM_T
            exact hqj_le_close (Nat.cast_lt.mp hqj_lt).le
          · -- `b = 3` and `c_l = 2`: `q_j ^ 2 + q_j + 1 = c * q_l ^ 2` with `c ∣ 3`, forcing `c = 3, q_i = 3`!
            have hb_eq3 : b = 3 := by omega
            have hphi3_eq : q j ^ 2 + q j + 1 = c * q l ^ 2 := by
              rw [hb_eq3, hcl2] at hσj_sum
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hσj_sum
              change 0 + (q j) ^ 0 + (q j) ^ 1 + (q j) ^ 2 = c * q l ^ 2 at hσj_sum
              linarith [pow_zero (q j), pow_one (q j)]
            have hc_eq3 : c = 3 := by
              have hle3 : c ≤ 3 := by omega
              rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with hc1 | hc2 | hc3
              · exfalso; rw [hc1, one_mul] at hphi3_eq
                have h1 : q j ^ 2 < q l ^ 2 := by rw [← hphi3_eq]; omega
                have h2 : q l ^ 2 < (q j + 1) ^ 2 := by
                  rw [← hphi3_eq]
                  have hexp : (q j + 1) ^ 2 = q j ^ 2 + 2 * q j + 1 := by ring
                  have hqj_pos : 0 < q j := hqj_p.pos
                  clear * - hexp hqj_pos; omega
                have hlt1 : q j < q l := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
                have hlt2 : q l < q j + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
                clear * - hlt1 hlt2; omega
              · exfalso; rw [hb_eq3, hc2] at hc_dvd_b; exact (by decide : ¬ (2 : ℕ) ∣ 3) hc_dvd_b
              · exact hc3
            have hqi_eq3 : q i = 3 := by
              have hci_pos : 1 ≤ c_i := by
                by_contra h0; have : c_i = 0 := by omega
                dsimp only [c] at hc_eq3; rw [this, pow_zero] at hc_eq3; omega
              have h3 : q i ∣ 3 := hc_eq3 ▸ dvd_pow_self (q i) (by omega)
              exact (Nat.prime_dvd_prime_iff_eq hqi_p (by decide : Nat.Prime 3)).mp h3
            rw [hc_eq3] at hphi3_eq
            -- Split on `m = 1` (`T = 3 ≤ M_T`) vs `3 ≤ m`!
            by_cases hm1_eq : m = 1
            · have hT_eq3 : T = 3 := by rw [hT_eq, hqi_eq3, hm1_eq, pow_one]
              have h3_lt : (3 : ℝ) < (M_T : ℝ) := by
                have h1 : (3 : ℝ) ≤ ((b ^ 2 + b + 3 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_left 3 (b ^ 2 + b))
                exact lt_of_le_of_lt (le_trans h1 (le_trans (le_max_right _ _) (le_max_right _ _))) hM_T
              exact hclose_T_le (by rw [hT_eq3]; exact (Nat.cast_lt.mp h3_lt).le)
            · have hm3 : 3 ≤ m := by clear * - hm_odd hm1_eq hm1; rcases hm_odd with ⟨r, hr⟩; omega
              -- Split on Position C (`i₀ = i`) vs Position B (`i₀ = l`)!
              rcases hall i₀ with hi0_i | hi0_j | hi0_l
              · -- Position C (`i₀ = i`, `q₀ = 3`): `cyclotomic_cylinder_posC_q0_eq3_T_bound_me3` bounds `T ≤ M_T`!
                rw [hi0_i] at hp_dvd
                have hpf3 : P.index.primeFactors = {3, q j, q l} := by
                  rw [hpf_ijl, hqi_eq3]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
                have h3_m : 3 ∈ P.m.primeFactors := hqi_eq3 ▸ hqi_m
                have hp_dvd3 : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) := hqi_eq3 ▸ hp_dvd
                have hei3 : 2 * P.m.factorization 3 + 1 = a * m := hqi_eq3 ▸ ham_eq
                have hqj3 : ∑ s ∈ Finset.range a, (3 ^ m) ^ s = q j := by
                  rw [← hqi_eq3, ← hT_eq]; exact hqj_eq
                have hT_bd := cyclotomic_cylinder_posC_q0_eq3_T_bound_me3 K hABC hodd hperf P hα1
                  hpf3 h3_m hp_dvd3 ha3 hm3 hei3 hqj3 hphi3_eq
                have hT_lt : (T : ℝ) < (M_T : ℝ) := by
                  rw [hT_eq, hqi_eq3]
                  exact lt_trans (lt_of_lt_of_le hT_bd (le_trans (le_max_left _ _) (le_max_right _ _))) hM_T
                exact hclose_T_le (Nat.cast_lt.mp hT_lt).le
              · exact absurd hi0_j.symm hj0
              · -- Position B (`i₀ = l`, `q₀ = q_l`): `σ 1 (3 ^ (m - 1)) ∣ P.index` has `1 < σ < T < min(q_j, q_l)`, impossible!
                exfalso
                rw [hi0_l] at hq0_m hp_dvd
                have hT_ge27 : 27 ≤ T := by
                  rw [hT_eq, hqi_eq3]; exact le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) hm3)
                have hqj_gt_T2 : T ^ 2 < q j := by
                  rw [← hqj_eq]
                  have hsub : ∑ s ∈ Finset.range 3, T ^ s ≤ ∑ s ∈ Finset.range a, T ^ s :=
                    Finset.sum_le_sum_of_subset (Finset.range_mono ha3)
                  have h3 : ∑ s ∈ Finset.range 3, T ^ s = 1 + T + T ^ 2 := by
                    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
                  clear * - hsub h3; omega
                have hql_gt_T : T < q l := by
                  have h1 : 3 * T ^ 2 < 3 * q l ^ 2 := by
                    have hT4 : 3 * T ^ 2 < T ^ 4 := by
                      have h3lt : 3 < T ^ 2 := lt_of_lt_of_le (by decide : 3 < 27 ^ 2) (Nat.pow_le_pow_left hT_ge27 2)
                      calc 3 * T ^ 2 < T ^ 2 * T ^ 2 := Nat.mul_lt_mul_of_pos_right h3lt (pow_pos (by omega) 2)
                        _ = T ^ 4 := by ring
                    have hqj2 : T ^ 4 < q j ^ 2 := by
                      simpa only [← pow_mul] using Nat.pow_lt_pow_left hqj_gt_T2 (by decide : 2 ≠ 0)
                    clear * - hT4 hqj2 hphi3_eq; omega
                  have h2 : T ^ 2 < q l ^ 2 := Nat.lt_of_mul_lt_mul_left h1
                  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
                have hσm_dvd_σi : σ 1 (q i ^ (m - 1)) ∣ σ 1 (q i ^ (2 * P.m.factorization (q i))) := by
                  rw [sigma_one_prime_pow hqi_p, sigma_one_prime_pow hqi_p,
                    show m - 1 + 1 = m by omega, ham_eq, mul_comm a m, geom_sum_mul_split_me3]
                  exact dvd_mul_left _ _
                have hσm_dvd_d : σ 1 (q i ^ (m - 1)) ∣ P.index :=
                  dvd_trans hσm_dvd_σi
                    (sigma_other_dvd_index_me3 hodd hperf P hα1 hq0_m hp_dvd hqi_m hne_il)
                have hσm_gt1 : 1 < σ 1 (q i ^ (m - 1)) :=
                  lt_of_le_of_lt (Nat.one_le_pow _ _ hqi_p.pos) (pow_lt_sigma_me3 hqi_p (by omega))
                have hσm_lt_T : σ 1 (q i ^ (m - 1)) < T := by
                  have hgeom := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
                  rw [show m - 1 + 1 = m by omega, ← hT_eq] at hgeom
                  have h2le : 2 * σ 1 (q i ^ (m - 1)) ≤ (q i - 1) * σ 1 (q i ^ (m - 1)) :=
                    Nat.mul_le_mul_right _ (by omega)
                  omega
                obtain ⟨r, hr_p, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : σ 1 (q i ^ (m - 1)) ≠ 1)
                have hr_mem : r ∈ P.index.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd hσm_dvd_d, (index_pos_me3 P).ne'⟩
                have hr_le : r ≤ σ 1 (q i ^ (m - 1)) := Nat.le_of_dvd (by omega) hr_dvd
                rw [hpf_ijl] at hr_mem
                simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
                rcases hr_mem with rfl | rfl | rfl
                · have hmod := Nat.dvd_iff_mod_eq_zero.mp hr_dvd
                  rw [sigma_prime_pow_mod_self_me3 hqi_p] at hmod; omega
                · omega
                · omega
        · -- `c_l = 1`: `∑_{s < b} q_j ^ s = c * q_l` (`1 ≤ c ≤ b`)!
          have hcl_eq1 : c_l = 1 := by omega
          rw [hcl_eq1, pow_one] at hσj_sum
          by_cases hqj_le_b : q j ≤ b
          · have hb_le : b ≤ M_T := by
              have : (b : ℝ) ≤ ((b ^ 2 + b + 3 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              exact (Nat.cast_lt.mp (lt_of_le_of_lt (le_trans this
                (le_trans (le_max_right _ _) (le_max_right _ _))) hM_T)).le
            exact hqj_le_close (le_trans hqj_le_b hb_le)
          · -- `b < q_j` ⇒ `q_i < q_j < q_l` (`q_l = q_max`)!
            have hqi_lt_qj : q i < q j :=
              lt_of_le_of_lt (by rw [hT_eq]; exact Nat.le_self_pow (by omega) _) hT_lt_qj
            have hqj_lt_ql : q j < q l := by
              have h1 : q j ^ (b - 1) < c * q l := by
                change ∑ s ∈ Finset.range b, q j ^ s = c * q l at hσj_sum
                rw [← hσj_sum, ← h2ej_eq, ← sigma_one_prime_pow hqj_p, Nat.add_sub_cancel]
                exact pow_lt_sigma_me3 hqj_p (by omega)
              have h2 : q j ^ 2 ≤ q j ^ (b - 1) := Nat.pow_le_pow_right hqj_p.pos (by omega)
              have h3 : c * q l < q j * q l := Nat.mul_lt_mul_of_pos_right (by omega) hql_p.pos
              have h4 : q j * q j < q j * q l := by rw [← sq]; omega
              exact Nat.lt_of_mul_lt_mul_left h4
            have hpf_ord : P.index.primeFactors = {q i, q j, q l} := by
              rw [hpf_ijl]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
            have hfrom_rad : (radical P.index : ℝ) < max (M₂₄ ^ 15) (M₉₆ ^ 169) →
                n < max B_two (max B_rad B_t17) := fun hr ↦
              lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_lt.mp (lt_trans hr hR_u)).le)
                (le_max_of_le_right (le_max_left _ _))
            -- Split on Position C (`i₀ = i`) vs Position B (`i₀ = l`)!
            rcases hall i₀ with hi0_i | hi0_j | hi0_l
            · -- Position C (`i₀ = i`, `q₀ = q_i < q_j < q_l`):
              rw [hi0_i] at hq0_m hp_dvd
              by_cases hel2 : 2 ≤ P.m.factorization (q l)
              · -- `2 ≤ e_l`: `T12.1` (`alpha_one_non_max_prime_large_exp_effective_abc`) bounds `q_l`!
                have hω3 : omega P.index = 3 := by
                  unfold omega; rw [hpf_ord, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_singleton]
                  · simp only [Finset.mem_singleton]; omega
                  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
                have hql_max : ∀ r ∈ P.index.primeFactors, r ≤ q l := fun r hr ↦ by
                  rw [hpf_ord] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                  rcases hr with rfl | rfl | rfl <;> omega
                have ht12 := (alpha_one_non_max_prime_large_exp_effective_abc K hABC n 3 hodd hperf P hα1
                  (by decide) hω3 (q i) hqi_m hp_dvd (q l) (hq_mem l) hql_max hne_il.symm (by omega)).2 rfl
                have hrad_lt : (radical P.index : ℝ) < M₂₄ ^ 15 := by
                  have hrad_eq : radical P.index = q i * q j * q l := by
                    unfold radical; rw [hpf_ord, Finset.prod_insert (by simp; omega),
                      Finset.prod_insert (by simp; omega), Finset.prod_singleton, mul_assoc]
                  have hrad_nat : radical P.index < q l ^ 3 := by
                    rw [hrad_eq]
                    calc q i * q j * q l < q l * q l * q l :=
                          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans hqi_lt_qj hqj_lt_ql) hqj_lt_ql) hql_p.pos
                      _ = q l ^ 3 := by ring
                  have hql_lt : (q l : ℝ) < M₂₄ ^ 5 := by
                    refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
                    calc (q l : ℝ) ^ 5 < K (1 / 24) ^ 6 := ht12.1
                      _ ≤ M₂₄ ^ 6 := pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 6
                      _ ≤ M₂₄ ^ 25 := pow_le_pow_right₀ (le_max_right _ _) (by decide)
                      _ = (M₂₄ ^ 5) ^ 5 := by ring
                  calc (radical P.index : ℝ) < (q l : ℝ) ^ 3 := by exact_mod_cast hrad_nat
                    _ < (M₂₄ ^ 5) ^ 3 := pow_lt_pow_left₀ hql_lt (Nat.cast_nonneg _) (by decide)
                    _ = M₂₄ ^ 15 := by ring
                exact hfrom_rad (lt_of_lt_of_le hrad_lt (le_max_left _ _))
              · -- `e_l = 1`: factor `q_l ^ 2 + q_l + 1 = q_i ^ d_i * q_j ^ d_j`!
                have hel1 : P.m.factorization (q l) = 1 := by omega
                have hσl_dvd : σ 1 (q l ^ 2) ∣ P.index := by
                  have h := sigma_other_dvd_index_me3 hodd hperf P hα1 hq0_m hp_dvd hql_m hne_il.symm
                  rwa [hel1] at h
                have hσl_pos : 0 < σ 1 (q l ^ 2) := lt_trans (pow_pos hql_p.pos 2) (pow_lt_sigma_me3 hql_p (by decide))
                have hσl_ndvd : ¬ q l ∣ σ 1 (q l ^ 2) := fun hd ↦ by
                  have h1 := Nat.dvd_iff_mod_eq_zero.mp hd; rw [sigma_prime_pow_mod_self_me3 hql_p] at h1; omega
                have hσl_fac := dvd_index_avoid_prime_factor_me3 P hpf_ord hne_ij hσl_pos hσl_dvd hσl_ndvd
                set d_i : ℕ := (σ 1 (q l ^ 2)).factorization (q i)
                set d_j : ℕ := (σ 1 (q l ^ 2)).factorization (q j)
                have hσl_eq : q l ^ 2 + q l + 1 = q i ^ d_i * q j ^ d_j := by
                  have h := hσl_fac.1
                  rw [sigma_one_prime_pow hql_p] at h
                  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
                  linarith [pow_zero (q l), pow_one (q l)]
                by_cases hdj0 : d_j = 0
                · -- `q_l ^ 2 + q_l + 1 = q_i ^ d_i`: closed by `sector2_phi3_prime_pow_n24_abc`!
                  rw [hdj0, pow_zero, mul_one] at hσl_eq
                  have hql_lt := sector2_phi3_prime_pow_n24_abc K hABC hql_p hqi_p
                    (lt_trans hqi_lt_qj hqj_lt_ql) hσl_eq
                  have hrad_nat : radical P.index < q l ^ 3 := by
                    have hrad_eq : radical P.index = q i * q j * q l := by
                      unfold radical; rw [hpf_ord, Finset.prod_insert (by simp; omega),
                        Finset.prod_insert (by simp; omega), Finset.prod_singleton, mul_assoc]
                    rw [hrad_eq]
                    calc q i * q j * q l < q l * q l * q l :=
                          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans hqi_lt_qj hqj_lt_ql) hqj_lt_ql) hql_p.pos
                      _ = q l ^ 3 := by ring
                  have hrad_lt : (radical P.index : ℝ) < M₂₄ ^ 15 := by
                    calc (radical P.index : ℝ) < (q l : ℝ) ^ 3 := by exact_mod_cast hrad_nat
                      _ < (M₂₄ ^ 5) ^ 3 := pow_lt_pow_left₀ hql_lt (Nat.cast_nonneg _) (by decide)
                      _ = M₂₄ ^ 15 := by ring
                  exact hfrom_rad (lt_of_lt_of_le hrad_lt (le_max_left _ _))
                · -- `1 ≤ d_j`: `q_j ∣ q_l ^ 2 + q_l + 1` AND `c * q_l ≡ 1 [MOD q_j]` ⇒ `q_j ∣ c ^ 2 + c + 1 ≤ b ^ 2 + b + 1`!
                  have hqj_dvd_phi3 : q j ∣ q l ^ 2 + q l + 1 := by
                    rw [hσl_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self (q j) hdj0) _
                  have hqj_dvd_c : q j ∣ c ^ 2 + c + 1 := by
                    have : Fact (q j).Prime := ⟨hqj_p⟩
                    have hcq_z : ((c : ZMod (q j)) * (q l : ZMod (q j))) = 1 := by
                      have hmod : c * q l % q j = 1 := by
                        change ∑ s ∈ Finset.range b, q j ^ s = c * q l at hσj_sum
                        rw [← hσj_sum, ← h2ej_eq, ← sigma_one_prime_pow hqj_p, sigma_prime_pow_mod_self_me3 hqj_p]
                      have h1 : (c * q l) % q j = 1 % q j := by rw [hmod, Nat.mod_eq_of_lt hqj_p.one_lt]
                      have h2 := (ZMod.natCast_eq_natCast_iff' (c * q l) 1 (q j)).mpr h1
                      simpa only [Nat.cast_mul, Nat.cast_one] using h2
                    have hz : ((q l ^ 2 + q l + 1 : ℕ) : ZMod (q j)) = 0 :=
                      (ZMod.natCast_eq_zero_iff _ _).mpr hqj_dvd_phi3
                    push_cast at hz
                    have hmul : (c : ZMod (q j)) ^ 2 * ((q l : ZMod (q j)) ^ 2 + (q l : ZMod (q j)) + 1) = 0 := by
                      rw [hz, mul_zero]
                    have hid : (c : ZMod (q j)) ^ 2 * ((q l : ZMod (q j)) ^ 2 + (q l : ZMod (q j)) + 1) =
                        ((c : ZMod (q j)) * (q l : ZMod (q j))) ^ 2 +
                        (c : ZMod (q j)) * ((c : ZMod (q j)) * (q l : ZMod (q j))) + (c : ZMod (q j)) ^ 2 := by ring
                    rw [hid, hcq_z, one_pow, mul_one] at hmul
                    have hc_z : ((c ^ 2 + c + 1 : ℕ) : ZMod (q j)) = 0 := by
                      push_cast; linear_combination hmul
                    exact (ZMod.natCast_eq_zero_iff _ _).mp hc_z
                  have hqj_le : q j ≤ b ^ 2 + b + 1 :=
                    le_trans (Nat.le_of_dvd (by positivity) hqj_dvd_c)
                      (by have := Nat.pow_le_pow_left hc_le_b 2; omega)
                  have hM_ge : b ^ 2 + b + 1 ≤ M_T := by
                    have h1 : ((b ^ 2 + b + 1 : ℕ) : ℝ) < (M_T : ℝ) :=
                      lt_of_le_of_lt (le_trans (Nat.cast_le.mpr (by omega : b ^ 2 + b + 1 ≤ b ^ 2 + b + 3))
                        (le_trans (le_max_right _ _) (le_max_right _ _))) hM_T
                    exact (Nat.cast_lt.mp h1).le
                  exact hqj_le_close (le_trans hqj_le hM_ge)
            · exact absurd hi0_j.symm hj0
            · -- Position B (`i₀ = l`, `q₀ = q_l > q_j > q_i`):
              rw [hi0_l] at hq0_m hp_dvd
              -- `m ≥ 3` is impossible (`σ(q_i^(m-1)) ∣ P.index` and `< T < q_j < q_l`)!
              have hm_eq1 : m = 1 := by
                by_contra hne1
                have hm3 : 3 ≤ m := by rcases hm_odd with ⟨r, hr⟩; omega
                have hσm_dvd_σi : σ 1 (q i ^ (m - 1)) ∣ σ 1 (q i ^ (2 * P.m.factorization (q i))) := by
                  rw [sigma_one_prime_pow hqi_p, sigma_one_prime_pow hqi_p,
                    show m - 1 + 1 = m by omega, ham_eq, mul_comm a m, geom_sum_mul_split_me3]
                  exact dvd_mul_left _ _
                have hσm_dvd_d : σ 1 (q i ^ (m - 1)) ∣ P.index :=
                  dvd_trans hσm_dvd_σi
                    (sigma_other_dvd_index_me3 hodd hperf P hα1 hq0_m hp_dvd hqi_m hne_il)
                have hσm_gt1 : 1 < σ 1 (q i ^ (m - 1)) :=
                  lt_of_le_of_lt (Nat.one_le_pow _ _ hqi_p.pos) (pow_lt_sigma_me3 hqi_p (by omega))
                have hσm_lt_T : σ 1 (q i ^ (m - 1)) < T := by
                  have hgeom := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
                  rw [show m - 1 + 1 = m by omega, ← hT_eq] at hgeom
                  have h2le : 2 * σ 1 (q i ^ (m - 1)) ≤ (q i - 1) * σ 1 (q i ^ (m - 1)) :=
                    Nat.mul_le_mul_right _ (by omega)
                  omega
                obtain ⟨r, hr_p, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : σ 1 (q i ^ (m - 1)) ≠ 1)
                have hr_mem : r ∈ P.index.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd hσm_dvd_d, (index_pos_me3 P).ne'⟩
                have hr_le : r ≤ σ 1 (q i ^ (m - 1)) := Nat.le_of_dvd (by omega) hr_dvd
                rw [hpf_ord] at hr_mem
                simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
                rcases hr_mem with rfl | rfl | rfl
                · have hmod := Nat.dvd_iff_mod_eq_zero.mp hr_dvd
                  rw [sigma_prime_pow_mod_self_me3 hqi_p] at hmod; omega
                · omega
                · omega
              -- Now `m = 1`: `e_i = (a - 1) / 2`, `e_j = (b - 1) / 2`!
              by_cases hel5 : 5 ≤ P.m.factorization (q l)
              · exact hfrom_rad (lt_of_lt_of_le
                  (alpha_one_omega_three_e0_ge_five_any_g_abc K hABC n hodd hperf P hα1
                    (q i) (q j) (q l) hqi_lt_qj hqj_lt_ql hpf_ord hql_m hp_dvd hel5).2
                  (le_max_right _ _))
              · -- `e_l ≤ 4`: unconditionally closed by `T17-B`!
                have ht17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hql_m hp_dvd
                have hsum_e : ∑ r ∈ P.index.primeFactors, P.m.factorization r =
                    P.m.factorization (q i) + P.m.factorization (q j) + P.m.factorization (q l) := by
                  rw [hpf_ord, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                    Finset.sum_singleton]; ring
                have hΩ_le : bigOmega P.index ≤ 2 * (a + b + 4) := by
                  rw [hm_eq1, mul_one] at ham_eq
                  have h := ht17.2.1; rw [hsum_e] at h; omega
                exact lt_of_lt_of_le
                  (lt_of_lt_of_le (lt_of_lt_of_le ht17.2.2 (pow2_pow4_le_me3 (by omega))) hB_t17)
                  (le_max_of_le_right (le_max_right _ _))

/-- Helper: for `e₀ = 3` and `q₁ < q₂ < q₀` with `q₁ * q₂ ≤ 42`, `alpha_one_universal_two_eq_abc_elim_g`
at `ε = 1 / 24` bounds `(radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 72 * 42 ^ 75`. -/
private theorem e0_three_small_R_rad_bound_me3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_ord : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0_3 : P.m.factorization q₀ = 3) (hprod : q₁ * q₂ ≤ 42) :
    (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 72 * (42 : ℝ) ^ 75 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  set M₂₄ : ℝ := max (K (1 / 24)) 1
  have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
    unfold radical; rw [hpf_ord, Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton, mul_assoc]
  have hR'_le : radical P.index / q₀ ≤ 42 := by
    rw [hrad_eq, Nat.mul_div_cancel _ hq₀_p.pos]; exact hprod
  have helim := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀
    hq₀_m hp_dvd (1 / 24) (by norm_num)
  dsimp only at helim
  rw [he0_3] at helim
  have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hR'_rle : ((radical P.index / q₀ : ℕ) : ℝ) ≤ 42 := by exact_mod_cast hR'_le
  have hR'_rpos : (0 : ℝ) ≤ ((radical P.index / q₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow24 : (q₀ : ℝ) ^ 336 < M₂₄ ^ 72 * (42 : ℝ) ^ 75 * (q₀ : ℝ) ^ 332 := by
    have h1 := pow_lt_pow_left₀ helim (by positivity) (by decide : 24 ≠ 0)
    have hL : ((q₀ : ℝ) ^ (4 * 3 + 2)) ^ 24 = (q₀ : ℝ) ^ 336 := by ring
    have hK : K (1 / 24) ^ 72 ≤ M₂₄ ^ 72 := pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 72
    have hR42 : (((radical P.index / q₀ : ℕ) : ℝ) ^ ((3 : ℝ) + 3 * (1 / 24))) ^ 24 ≤ (42 : ℝ) ^ 75 := by
      rw [← Real.rpow_natCast _ 24, ← Real.rpow_mul hR'_rpos,
        show ((3 : ℝ) + 3 * (1 / 24)) * (24 : ℕ) = ((75 : ℕ) : ℝ) by push_cast; norm_num,
        Real.rpow_natCast]
      exact pow_le_pow_left₀ hR'_rpos hR'_rle 75
    have hq332 : ((q₀ : ℝ) ^ (((2 * 3 + 7 : ℕ) : ℝ) + ((4 * 3 + 8 : ℕ) : ℝ) * (1 / 24))) ^ 24 =
        (q₀ : ℝ) ^ 332 := by
      rw [← Real.rpow_natCast _ 24, ← Real.rpow_mul hq0_rpos.le,
        show (((2 * 3 + 7 : ℕ) : ℝ) + ((4 * 3 + 8 : ℕ) : ℝ) * (1 / 24)) * (24 : ℕ) =
          ((332 : ℕ) : ℝ) by push_cast; norm_num, Real.rpow_natCast]
    rw [hL, mul_pow, mul_pow, ← pow_mul, hq332] at h1
    have hstep : K (1 / 24) ^ (3 * 24) *
        (((radical P.index / q₀ : ℕ) : ℝ) ^ ((3 : ℝ) + 3 * (1 / 24))) ^ 24 * (q₀ : ℝ) ^ 332 ≤
        M₂₄ ^ 72 * (42 : ℝ) ^ 75 * (q₀ : ℝ) ^ 332 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hK hR42 (by positivity) (by positivity)) (by positivity)
    exact lt_of_lt_of_le h1 hstep
  have hq0_4 : (q₀ : ℝ) ^ 4 < M₂₄ ^ 72 * (42 : ℝ) ^ 75 :=
    lt_of_mul_lt_mul_right
      (show (q₀ : ℝ) ^ 4 * (q₀ : ℝ) ^ 332 < (M₂₄ ^ 72 * (42 : ℝ) ^ 75) * (q₀ : ℝ) ^ 332 by
        rw [← pow_add]; exact hpow24) (by positivity)
  have hrad_nat : radical P.index < q₀ ^ 3 := by
    rw [hrad_eq]
    calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀) hq₀_p.pos
      _ = q₀ ^ 3 := by ring
  calc (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_nat
    _ ≤ (q₀ : ℝ) ^ 4 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
    _ < M₂₄ ^ 72 * (42 : ℝ) ^ 75 := hq0_4

/-- Helper: pure-`ℕ` impossibility for `b = 7`, `q_i < q_l < q_j`, `5 ≤ m`, `T = q_i ^ m`,
`q_l = σ(q_i^(m-1))`, `q_j = ∑_{s < a} T^s`, and `σ(q_l^4) = q_i^b₁ * q_j^b₀` with `1 ≤ b₀`. -/
private theorem cyclotomic_cylinder_b7_el2_b0_pos_impossible_me3
    {q_i q_l q_j a m T b₁ b₀ : ℕ} (hqi_p : q_i.Prime) (hql_p : q_l.Prime) (hqj_p : q_j.Prime)
    (hqi_ge3 : 3 ≤ q_i) (ha_odd : Odd a) (ha3 : 3 ≤ a) (hm5 : 5 ≤ m) (hT_ge3 : 3 ≤ T)
    (hT_eq : T = q_i ^ m) (hqj_eq : ∑ s ∈ Finset.range a, T ^ s = q_j)
    (hT2_lt_qj : T ^ 2 < q_j) (hql_eq_σm : σ 1 (q_i ^ (m - 1)) = q_l)
    (h2ql_lt_T : 2 * q_l < T) (hσl_fac : σ 1 (q_l ^ 4) = q_i ^ b₁ * q_j ^ b₀)
    (hb1_eq : b₁ = (σ 1 (q_l ^ 4)).factorization q_i) (hb0_0 : b₀ ≠ 0) : False := by
  have hσl_lt_T4 : 8 * σ 1 (q_l ^ 4) < T ^ 4 := by
    have h1 := sigma_lt_two_mul_pow_me3 (q := q_l) (k := 4) hql_p
    have h2 : (2 * q_l) ^ 4 < T ^ 4 := Nat.pow_lt_pow_left h2ql_lt_T (by decide)
    have h3 : (2 * q_l) ^ 4 = 16 * q_l ^ 4 := by ring
    omega
  have ha_eq3 : a = 3 := by
    by_contra hne3
    have ha5 : 5 ≤ a := by rcases ha_odd with ⟨r, hr⟩; omega
    have hT4_lt_qj : T ^ 4 < q_j := by
      rw [← hqj_eq]
      have hsub : ∑ s ∈ Finset.range 5, T ^ s ≤ ∑ s ∈ Finset.range a, T ^ s :=
        Finset.sum_le_sum_of_subset (Finset.range_mono ha5)
      have h5 : ∑ s ∈ Finset.range 5, T ^ s = 1 + T + T ^ 2 + T ^ 3 + T ^ 4 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
      omega
    have hqj_le : q_j ≤ σ 1 (q_l ^ 4) := by
      rw [hσl_fac]
      exact le_trans (Nat.le_self_pow hb0_0 q_j) (Nat.le_mul_of_pos_left _ (pow_pos hqi_p.pos b₁))
    omega
  have hqj_3 : q_j = T ^ 2 + T + 1 := by
    rw [← hqj_eq, ha_eq3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
  have hb0_1 : b₀ = 1 := by
    by_contra hne1; have hb02 : 2 ≤ b₀ := by omega
    have h1 : q_j ^ 2 ≤ σ 1 (q_l ^ 4) := by
      rw [hσl_fac]
      exact le_trans (Nat.pow_le_pow_right hqj_p.pos hb02)
        (Nat.le_mul_of_pos_left _ (pow_pos hqi_p.pos b₁))
    have h2 : T ^ 4 < q_j ^ 2 := by
      simpa only [← pow_mul] using Nat.pow_lt_pow_left hT2_lt_qj (by decide : 2 ≠ 0)
    omega
  have hσl_eq : σ 1 (q_l ^ 4) = q_i ^ b₁ * q_j := by rw [hσl_fac, hb0_1, pow_one]
  by_cases hb1_0 : b₁ = 0
  · rw [hb1_0, pow_zero, one_mul] at hσl_eq
    have hqi_ql_gt : T < q_i * q_l := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
      rw [show m - 1 + 1 = m by omega, ← hT_eq, hql_eq_σm] at hgeom
      have hsub : (q_i - 1) * q_l + q_l = q_i * q_l := by zify [hqi_p.one_le]; ring
      have hql2 : 2 ≤ q_l := hql_p.two_le
      omega
    have hT4_lt : T ^ 4 < q_i ^ 4 * (2 * T ^ 2) := by
      have h1 : T ^ 4 < (q_i * q_l) ^ 4 := Nat.pow_lt_pow_left hqi_ql_gt (by decide)
      have h2 : q_l ^ 4 < 2 * T ^ 2 := by
        have hlt := pow_lt_sigma_me3 hql_p (by decide : 1 ≤ 4)
        rw [hσl_eq, hqj_3] at hlt
        have hT_sq : T + 1 < T ^ 2 := by
          rw [sq]; exact lt_of_lt_of_le (by omega : T + 1 < 3 * T) (Nat.mul_le_mul_right T hT_ge3)
        omega
      rw [mul_pow] at h1
      exact lt_trans h1 (Nat.mul_lt_mul_of_pos_left h2 (pow_pos hqi_p.pos 4))
    have hT2_ge : q_i ^ 4 * (2 * T ^ 2) ≤ T ^ 4 := by
      have hT_ge5 : q_i ^ 5 ≤ T := by rw [hT_eq]; exact Nat.pow_le_pow_right hqi_p.pos hm5
      have h2_le : 2 * q_i ^ 4 ≤ q_i ^ 10 := by
        have h6 : 2 ≤ q_i ^ 6 := le_trans (by decide : 2 ≤ 3 ^ 6) (Nat.pow_le_pow_left hqi_ge3 6)
        calc 2 * q_i ^ 4 ≤ q_i ^ 6 * q_i ^ 4 := Nat.mul_le_mul_right _ h6
          _ = q_i ^ 10 := by ring
      have h10_le : q_i ^ 10 ≤ T ^ 2 := by
        simpa only [← pow_mul] using Nat.pow_le_pow_left hT_ge5 2
      calc q_i ^ 4 * (2 * T ^ 2) = (2 * q_i ^ 4) * T ^ 2 := by ring
        _ ≤ T ^ 2 * T ^ 2 := Nat.mul_le_mul_right _ (le_trans h2_le h10_le)
        _ = T ^ 4 := by ring
    omega
  · have hql_mod1 : q_l ≡ 1 [MOD q_i] := by
      rw [Nat.ModEq, ← hql_eq_σm, sigma_prime_pow_mod_self_me3 hqi_p, Nat.mod_eq_of_lt hqi_p.one_lt]
    have hlte5 := odd_prime_geom_sum_factorization_eq_of_mod_eq_one hqi_p hqi_ge3 hql_mod1 (by decide : 1 ≤ 5)
    have hdvd5 : q_i ^ b₁ ∣ 5 := by
      have hbi_eq : b₁ = (∑ s ∈ Finset.range 5, q_l ^ s).factorization q_i := by
        rw [hb1_eq, sigma_one_prime_pow hql_p]
      rw [hbi_eq]; exact hlte5.2
    have hqi5 : q_i = 5 :=
      (Nat.prime_dvd_prime_iff_eq hqi_p (by decide : Nat.Prime 5)).mp
        (dvd_trans (dvd_pow_self q_i hb1_0) hdvd5)
    have hb1_1 : b₁ = 1 := by
      have hd5 : 5 ^ b₁ ∣ 5 := by rwa [hqi5] at hdvd5
      have hle5 : 5 ^ b₁ ≤ 5 := Nat.le_of_dvd (by decide) hd5
      by_contra hne; have hb12 : 2 ≤ b₁ := by omega
      have : 25 ≤ 5 ^ b₁ := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) hb12)
      omega
    have h4ql : 4 * q_l = T - 1 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
      rw [show m - 1 + 1 = m by omega, ← hT_eq, hql_eq_σm, hqi5] at hgeom; omega
    have hT_ge3125 : 3125 ≤ T := by
      rw [hT_eq, hqi5]; exact le_trans (by decide : 3125 ≤ 5 ^ 5) (Nat.pow_le_pow_right (by decide) hm5)
    have hlt_1280 : (T - 1) ^ 4 < 1280 * (T ^ 2 + T + 1) := by
      have h1 : q_l ^ 4 < 5 * (T ^ 2 + T + 1) := by
        have := pow_lt_sigma_me3 hql_p (by decide : 1 ≤ 4)
        rwa [hσl_eq, hqi5, hb1_1, pow_one, hqj_3] at this
      calc (T - 1) ^ 4 = (4 * q_l) ^ 4 := by rw [h4ql]
        _ = 256 * q_l ^ 4 := by ring
        _ < 256 * (5 * (T ^ 2 + T + 1)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 1280 * (T ^ 2 + T + 1) := by ring
    have hge_1280 : 1280 * (T ^ 2 + T + 1) ≤ (T - 1) ^ 4 := by
      have hTm1_ge : 3124 ≤ T - 1 := by omega
      have h1 : 2560 ≤ (T - 1) ^ 2 :=
        le_trans (by decide : 2560 ≤ 3124 ^ 2) (Nat.pow_le_pow_left hTm1_ge 2)
      have h2 : T ^ 2 + T + 1 ≤ 2 * (T - 1) ^ 2 := by
        have hTm1 : T = (T - 1) + 1 := by omega
        set u : ℕ := T - 1
        have hexp : ((u + 1) ^ 2 + (u + 1) + 1) + (u * (u - 3)) = 2 * u ^ 2 + 3 := by
          zify [show 3 ≤ u by omega]; ring
        have hu2 : 3 ≤ u * (u - 3) :=
          le_trans (by decide : 3 ≤ 3124 * (3124 - 3)) (Nat.mul_le_mul hTm1_ge (by omega))
        rw [hTm1]; omega
      calc 1280 * (T ^ 2 + T + 1) ≤ 1280 * (2 * (T - 1) ^ 2) := Nat.mul_le_mul_left _ h2
        _ = 2560 * (T - 1) ^ 2 := by ring
        _ ≤ (T - 1) ^ 2 * (T - 1) ^ 2 := Nat.mul_le_mul_right _ h1
        _ = (T - 1) ^ 4 := by ring
    omega

/-- **[Block 1 — Thm 9 (HEADLINE THEOREM 1): Complete `0-Poly` Closure of General Cyclotomic Cylinders `H^{(a,b)}_{i,j}` (`b ≠ 5`)]**:
Under `EffectiveABCConjectureStmt K` ALONE (`0 Poly`), for EVERY pair `(a, b)` with `2 ≤ a`, `2 ≤ b`,
and `b ≠ 5` (including `b = 7` powered by `lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed`!),
there exists `B : ℕ` bounding EVERY OPN with `P.α = 1`, `ω(d) = 3` lying on the cylinder `H^{(a,b)}_{i,j}`. -/
theorem lock_c_omega_three_general_cyclotomic_cylinder_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hb5 : b ≠ 5) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q : Fin 3 → ℕ), Function.Injective q →
        (∀ i, q i ∈ P.index.primeFactors) →
        P.index.primeFactors = {q 0, q 1, q 2} →
        ∀ (i j : Fin 3), i ≠ j →
          (∃ t : ℚ, 0 < t ∧
            (1 : ℚ) / (q i ^ (2 * P.m.factorization (q i) + 1) : ℕ) = 1 / t ^ a ∧
            (1 : ℚ) / (q j ^ (2 * P.m.factorization (q j) + 1) : ℕ) =
              1 / (∑ s ∈ Finset.range a, t ^ s) ^ b) →
          n < B := by
  obtain ⟨B_BC, hB_BC⟩ := cyclotomic_cylinder_posB_posC_closed K hABC ha hb
  obtain ⟨B_e3, hB_e3⟩ := lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed K hABC
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
  set M_T_real : ℝ := max (K (1 / 24) ^ 72 * 2 ^ 25) ((K (1 / 12) ^ 24 * 2 ^ 13) ^ 2 + 1)
  obtain ⟨M_T, hM_T⟩ := exists_nat_gt M_T_real
  set M_coord : ℕ := max (M_T ^ a) ((2 * M_T ^ a) ^ b)
  obtain ⟨B_two, hB_two⟩ := lock_c_omega_three_two_coords_fixed_closed K hABC M_coord
  set M₂₄ : ℝ := max (K (1 / 24)) 1
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  set B_rad_real : ℝ :=
    max (M₂₄ ^ 15)
      (max (M₉₆ ^ 169)
        (max (max ((9 ^ 21 : ℝ) * M₂₄ ^ 33) (M₉₆ ^ 169))
          (max (M₂₄ ^ 72 * (42 : ℝ) ^ 75)
            (M₄₈₀ ^ 745))))
  obtain ⟨R_u, hR_u⟩ := exists_nat_gt B_rad_real
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_u
  obtain ⟨B_t17, hB_t17⟩ : ∃ B : ℕ, 2 ^ (4 ^ (2 * (2 * a + b + 7) + 2)) ≤ B := ⟨_, le_rfl⟩
  refine ⟨max B_BC (max B_e3 (max B_two (max B_rad B_t17))),
    fun n hodd hperf P hα1 q hq_inj hq_mem hpf i j hij hcyl ↦ ?_⟩
  obtain ⟨q₀, hq₀_m, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_me3 hodd P hα1 hq₀_m hp_dvd
  have hex_i0 : ∃ i₀ : Fin 3, q i₀ = q₀ := by
    rw [hpf] at hq₀_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hq₀_d
    rcases hq₀_d with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  obtain ⟨i₀, hi₀_eq⟩ := hex_i0
  have hp_dvd' : P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))) := by rwa [hi₀_eq]
  by_cases hj0 : j ≠ i₀
  · exact lt_of_lt_of_le (hB_BC n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i j hp_dvd' hij hj0 hcyl)
      (le_max_left _ _)
  · -- Position A: `j = i₀` (`q₀ = q j`)!
    have hj_eq : j = i₀ := not_ne_iff.mp hj0
    subst hj_eq
    rcases hcyl with ⟨t, ht_pos, hxi, hxj⟩
    have hqi_p : (q i).Prime := Nat.prime_of_mem_primeFactors (hq_mem i)
    have hqj_p : (q j).Prime := Nat.prime_of_mem_primeFactors (hq_mem j)
    have hqi_ge3 : 3 ≤ q i := prime_ge3_of_mem_index_me3 hodd P (hq_mem i)
    obtain ⟨hqi_m, hei_pos⟩ := prime_mem_m_of_mem_index_me3 P (hq_mem i)
    obtain ⟨hqj_m, hej_pos⟩ := prime_mem_m_of_mem_index_me3 P (hq_mem j)
    obtain ⟨T, m, k, _, ha_odd, hb_odd, ha3, hb3, hm_odd, hk_odd, hm1, hk1,
      ham_eq, hbk_eq, hT_eq, hsum_eq⟩ :=
      cyclotomic_cylinder_integrality_and_parity hqi_p hqj_p hei_pos hej_pos ha hb t ht_pos hxi hxj
    have hT_ge3 : 3 ≤ T := by rw [hT_eq]; exact le_trans hqi_ge3 (Nat.le_self_pow (by omega) _)
    have hclose_T_le : T ≤ M_T → n < max B_BC (max B_e3 (max B_two (max B_rad B_t17))) := fun hT_le ↦ by
      have hfix_i : q i ^ (2 * P.m.factorization (q i) + 1) ≤ M_coord := by
        rw [ham_eq, mul_comm a m, pow_mul, ← hT_eq]
        exact le_trans (Nat.pow_le_pow_left hT_le a) (le_max_left _ _)
      have hfix_j : q j ^ (2 * P.m.factorization (q j) + 1) ≤ M_coord := by
        have hsum_le : ∑ s ∈ Finset.range a, T ^ s ≤ 2 * M_T ^ a := by
          have h1 : ∑ s ∈ Finset.range a, T ^ s < 2 * T ^ (a - 1) := by
            simpa only [show (a - 1) + 1 = a by omega] using geom_sum_lt_two_mul_pow (by omega) (a - 1)
          have h2 : T ^ (a - 1) ≤ T ^ a := Nat.pow_le_pow_right (by omega) (Nat.sub_le a 1)
          have h3 : T ^ a ≤ M_T ^ a := Nat.pow_le_pow_left hT_le a
          omega
        rw [hbk_eq, mul_comm b k, pow_mul, ← hsum_eq]
        exact le_trans (Nat.pow_le_pow_left hsum_le b) (le_max_right _ _)
      exact lt_of_lt_of_le (hB_two n hodd hperf P hα1 q hq_inj hq_mem hpf i j hij hfix_i hfix_j)
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have hfrom_rad : (radical P.index : ℝ) < B_rad_real →
        n < max B_BC (max B_e3 (max B_two (max B_rad B_t17))) := fun hr ↦
      lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_lt.mp (lt_trans hr hR_u)).le)
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    have hR1 : M₂₄ ^ 15 ≤ B_rad_real := le_max_left _ _
    have hR2 : M₉₆ ^ 169 ≤ B_rad_real := le_max_of_le_right (le_max_left _ _)
    have hR3 : max ((9 ^ 21 : ℝ) * M₂₄ ^ 33) (M₉₆ ^ 169) ≤ B_rad_real :=
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have hR4 : M₂₄ ^ 72 * (42 : ℝ) ^ 75 ≤ B_rad_real :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have hR5 : M₄₈₀ ^ 745 ≤ B_rad_real :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    -- Step 1: `3 ≤ k` closed by uniform Nagell–Ljunggren *abc* + two coords fixed!
    by_cases hk3 : 3 ≤ k
    · have hT16 := cyclotomic_cylinder_k_ge3_uniform_abc K hABC (by omega : 2 ≤ T) hqj_p ha3 hk3 hsum_eq
      have hT_lt : (T : ℝ) < (M_T : ℝ) :=
        lt_trans (lt_of_le_of_lt (le_self_pow₀ (Nat.one_le_cast.mpr (by omega)) (by decide))
          (lt_of_lt_of_le hT16 (le_max_left _ _))) hM_T
      exact hclose_T_le (Nat.cast_lt.mp hT_lt).le
    · -- Step 2: `k = 1`, so `2 * e₀ + 1 = b`, `q₀ = q j = ∑_{s < a} T ^ s`!
      have hk_eq1 : k = 1 := by rcases hk_odd with ⟨r, hr⟩; omega
      have hqj_eq : ∑ s ∈ Finset.range a, T ^ s = q j := by rw [hsum_eq, hk_eq1, pow_one]
      have h2ej_eq : 2 * P.m.factorization (q j) + 1 = b := by rw [hbk_eq, hk_eq1, mul_one]
      have hT2_lt_qj : T ^ 2 < q j := by
        rw [← hqj_eq]
        have hsub : ∑ s ∈ Finset.range 3, T ^ s ≤ ∑ s ∈ Finset.range a, T ^ s :=
          Finset.sum_le_sum_of_subset (Finset.range_mono ha3)
        have h3 : ∑ s ∈ Finset.range 3, T ^ s = 1 + T + T ^ 2 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
        omega
      have hT_lt_qj : T < q j := lt_of_le_of_lt (Nat.le_self_pow (by decide) T) hT2_lt_qj
      have hqi_lt_qj : q i < q j :=
        lt_of_le_of_lt (by rw [hT_eq]; exact Nat.le_self_pow (by omega) _) hT_lt_qj
      obtain ⟨l, hli, hlj, hall⟩ := third_idx_fin3_me3 hij
      have hql_p : (q l).Prime := Nat.prime_of_mem_primeFactors (hq_mem l)
      obtain ⟨hql_m, hel_pos⟩ := prime_mem_m_of_mem_index_me3 P (hq_mem l)
      have hne_il : q i ≠ q l := fun h ↦ hli (hq_inj h).symm
      have hne_ij : q i ≠ q j := fun h ↦ hij (hq_inj h)
      have hne_jl : q j ≠ q l := fun h ↦ hlj (hq_inj h).symm
      have hpf_ijl : P.index.primeFactors = {q i, q l, q j} := by
        rw [hpf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · rcases hall 0 with h | h | h <;> rw [h] <;> simp
          · rcases hall 1 with h | h | h <;> rw [h] <;> simp
          · rcases hall 2 with h | h | h <;> rw [h] <;> simp
        · rintro (rfl | rfl | rfl)
          · fin_cases i <;> simp
          · fin_cases l <;> simp
          · fin_cases j <;> simp
      have hω3 : omega P.index = 3 := by
        unfold omega; rw [hpf_ijl, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp only [Finset.mem_singleton]; exact hne_jl.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hne_il, hne_ij⟩
      -- Split on Sector 2 (`q j < q l`) vs `q₀ = q_max` (`q l < q j`)!
      rcases lt_or_gt_of_ne hne_jl with hqj_lt_ql | hql_lt_qj
      · -- Case A1 (`q j < q l`, Sector 2): `m = 1` (else `σ(q_i^(m-1)) < T < q_j < q_l`, impossible)!
        have hm_eq1 : m = 1 := by
          by_contra hne1
          have hm3 : 3 ≤ m := by rcases hm_odd with ⟨r, hr⟩; omega
          have hσm_dvd_σi : σ 1 (q i ^ (m - 1)) ∣ σ 1 (q i ^ (2 * P.m.factorization (q i))) := by
            rw [sigma_one_prime_pow hqi_p, sigma_one_prime_pow hqi_p,
              show m - 1 + 1 = m by omega, ham_eq, mul_comm a m, geom_sum_mul_split_me3]
            exact dvd_mul_left _ _
          have hσm_dvd_d : σ 1 (q i ^ (m - 1)) ∣ P.index :=
            dvd_trans hσm_dvd_σi
              (sigma_other_dvd_index_me3 hodd hperf P hα1 hqj_m hp_dvd' hqi_m hne_ij)
          have hσm_gt1 : 1 < σ 1 (q i ^ (m - 1)) :=
            lt_of_le_of_lt (Nat.one_le_pow _ _ hqi_p.pos) (pow_lt_sigma_me3 hqi_p (by omega))
          have hσm_lt_T : σ 1 (q i ^ (m - 1)) < T := by
            have hgeom := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
            rw [show m - 1 + 1 = m by omega, ← hT_eq] at hgeom
            have h2le : 2 * σ 1 (q i ^ (m - 1)) ≤ (q i - 1) * σ 1 (q i ^ (m - 1)) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          obtain ⟨r, hr_p, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : σ 1 (q i ^ (m - 1)) ≠ 1)
          have hr_mem : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd hσm_dvd_d, (index_pos_me3 P).ne'⟩
          have hr_le : r ≤ σ 1 (q i ^ (m - 1)) := Nat.le_of_dvd (by omega) hr_dvd
          rw [hpf_ijl] at hr_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with rfl | rfl | rfl
          · have hmod := Nat.dvd_iff_mod_eq_zero.mp hr_dvd
            rw [sigma_prime_pow_mod_self_me3 hqi_p] at hmod; omega
          · omega
          · omega
        by_cases hel2 : 2 ≤ P.m.factorization (q l)
        · -- `2 ≤ e_l`: `T12.1` bounds `q_l`, hence `radical P.index < M₂₄ ^ 15`!
          have hql_max : ∀ r ∈ P.index.primeFactors, r ≤ q l := fun r hr ↦ by
            rw [hpf_ijl] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> omega
          have ht12 := (alpha_one_non_max_prime_large_exp_effective_abc K hABC n 3 hodd hperf P hα1
            (by decide) hω3 (q j) hqj_m hp_dvd' (q l) (hq_mem l) hql_max hne_jl.symm (by omega)).2 rfl
          have hrad_nat : radical P.index < q l ^ 3 := by
            have hrad_eq : radical P.index = q i * q l * q j := by
              unfold radical; rw [hpf_ijl, Finset.prod_insert (by simp; omega),
                Finset.prod_insert (by simp; omega), Finset.prod_singleton, mul_assoc]
            rw [hrad_eq]
            calc q i * q l * q j = (q i * q j) * q l := by ring
              _ < (q l * q l) * q l := Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul'' (lt_trans hqi_lt_qj hqj_lt_ql) hqj_lt_ql) hql_p.pos
              _ = q l ^ 3 := by ring
          have hql_lt : (q l : ℝ) < M₂₄ ^ 5 := by
            refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
            calc (q l : ℝ) ^ 5 < K (1 / 24) ^ 6 := ht12.1
              _ ≤ M₂₄ ^ 6 := pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 6
              _ ≤ M₂₄ ^ 25 := pow_le_pow_right₀ (le_max_right _ _) (by decide)
              _ = (M₂₄ ^ 5) ^ 5 := by ring
          exact hfrom_rad (lt_of_lt_of_le (by
            calc (radical P.index : ℝ) < (q l : ℝ) ^ 3 := by exact_mod_cast hrad_nat
              _ < (M₂₄ ^ 5) ^ 3 := pow_lt_pow_left₀ hql_lt (Nat.cast_nonneg _) (by decide)
              _ = M₂₄ ^ 15 := by ring) hR1)
        · -- `e_l = 1`: `T17-B` unconditionally bounds `n < B_t17`!
          have ht17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hqj_m hp_dvd'
          have hsum_e : ∑ r ∈ P.index.primeFactors, P.m.factorization r =
              P.m.factorization (q i) + P.m.factorization (q l) + P.m.factorization (q j) := by
            rw [hpf_ijl, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
              Finset.sum_singleton]; ring
          have hΩ_le : bigOmega P.index ≤ 2 * (2 * a + b + 7) := by
            rw [hm_eq1, mul_one] at ham_eq
            have h := ht17.2.1; rw [hsum_e] at h; omega
          exact lt_of_lt_of_le
            (lt_of_lt_of_le (lt_of_lt_of_le ht17.2.2 (pow2_pow4_le_me3 (by omega))) hB_t17)
            (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
      · -- Case A2 (`q l < q j`, `q₀ = q_max`): split on `b = 3, 7, 9, ≥ 11` (`b ≠ 5`)!
        have hb_cases : b = 3 ∨ b = 7 ∨ b = 9 ∨ 11 ≤ b := by
          clear * - hb_odd hb3 hb5; rcases hb_odd with ⟨r, hr⟩; omega
        rcases hb_cases with hb3' | hb7' | hb9' | hb11'
        · -- `b = 3` (`e₀ = 1`): closed by `alpha_one_omega_three_e0_one_complete_all_g_n480_abc`!
          have he0_1 : P.m.factorization (q j) = 1 := by omega
          have hK480_pos : 0 < K (1 / (480 : ℝ)) := (hABC (1 / 480) (by norm_num)).1
          have hbd := alpha_one_omega_three_e0_one_complete_all_g_n480_abc K hABC hodd hperf P hα1 hω3
            hqj_m hp_dvd' he0_1
          have hle : K (1 / (480 : ℝ)) ^ 317 ≤ M₄₈₀ ^ 745 :=
            le_trans (pow_le_pow_left₀ hK480_pos.le (le_max_left _ _) 317)
              (pow_le_pow_right₀ (le_max_right _ _) (by decide))
          exact hfrom_rad (lt_of_lt_of_le (lt_of_lt_of_le hbd hle) hR5)
        · -- `b = 7` (`e₀ = 3`): split on `q_l < q_i < q₀` vs `q_i < q_l < q₀`!
          have he0_3 : P.m.factorization (q j) = 3 := by omega
          rcases lt_or_gt_of_ne hne_il with hqi_lt_ql | hql_lt_qi
          · -- Subcase A2b: `q_i < q_l < q_j = q₀`!
            have hpf_ord : P.index.primeFactors = {q i, q l, q j} := hpf_ijl
            by_cases hm_small : m = 1 ∨ m = 3
            · -- `m ∈ {1, 3}`: `e_i` is fixed (`≤ 2 * a`)!
              by_cases hel5 : 5 ≤ P.m.factorization (q l)
              · have href := (alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC n hodd hperf P
                  hα1 (q i) (q l) (q j) hqi_lt_ql hql_lt_qj hpf_ord hqj_m hp_dvd' he0_3).1 hel5
                exact hfrom_rad (lt_of_lt_of_le (lt_of_lt_of_le href.2
                  (pow_le_pow_right₀ (le_max_right _ _) (by decide))) hR5)
              · have ht17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hqj_m hp_dvd'
                have hsum_e : ∑ r ∈ P.index.primeFactors, P.m.factorization r =
                    P.m.factorization (q i) + P.m.factorization (q l) + P.m.factorization (q j) := by
                  rw [hpf_ord, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                    Finset.sum_singleton]; ring
                have hei_le : P.m.factorization (q i) ≤ 2 * a := by rcases hm_small with rfl | rfl <;> omega
                have hΩ_le : bigOmega P.index ≤ 2 * (2 * a + b + 7) := by
                  have h := ht17.2.1; rw [hsum_e] at h; omega
                exact lt_of_lt_of_le
                  (lt_of_lt_of_le (lt_of_lt_of_le ht17.2.2 (pow2_pow4_le_me3 (by omega))) hB_t17)
                  (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
            · -- `5 ≤ m` (hence `7 ≤ e_i`)!
              have hm5 : 5 ≤ m := by rcases hm_odd with ⟨r, hr⟩; omega
              have hei7 : 7 ≤ P.m.factorization (q i) := by
                have : 15 ≤ a * m := Nat.mul_le_mul ha3 hm5; omega
              have href := alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC n hodd hperf P
                hα1 (q i) (q l) (q j) hqi_lt_ql hql_lt_qj hpf_ord hqj_m hp_dvd' he0_3
              by_cases hel3 : 3 ≤ P.m.factorization (q l)
              · -- `e_l = 3, 4, or ≥ 5`: all closed by `refined_compression`!
                by_cases hel5 : 5 ≤ P.m.factorization (q l)
                · exact hfrom_rad (lt_of_lt_of_le (lt_of_lt_of_le (href.1 hel5).2
                    (pow_le_pow_right₀ (le_max_right _ _) (by decide))) hR5)
                · rcases (by omega : P.m.factorization (q l) = 3 ∨ P.m.factorization (q l) = 4) with hel_3 | hel_4
                  · exact hfrom_rad (lt_of_lt_of_le (href.2.2.1 ⟨hel_3, hei7⟩) hR5)
                  · exact hfrom_rad (lt_of_lt_of_le (lt_of_lt_of_le
                      (href.2.1 ⟨hel_4, Or.inr (by omega)⟩)
                      (pow_le_pow_right₀ (le_max_right _ _) (by decide))) hR5)
              · -- `e_l ∈ {1, 2}`: `σ 1 (q_i ^ (m - 1)) = q_l ^ c`!
                have hσm_dvd_σi : σ 1 (q i ^ (m - 1)) ∣ σ 1 (q i ^ (2 * P.m.factorization (q i))) := by
                  rw [sigma_one_prime_pow hqi_p, sigma_one_prime_pow hqi_p,
                    show m - 1 + 1 = m by omega, ham_eq, mul_comm a m, geom_sum_mul_split_me3]
                  exact dvd_mul_left _ _
                have hσm_dvd_d : σ 1 (q i ^ (m - 1)) ∣ P.index :=
                  dvd_trans hσm_dvd_σi
                    (sigma_other_dvd_index_me3 hodd hperf P hα1 hqj_m hp_dvd' hqi_m hne_ij)
                have hσm_pos : 0 < σ 1 (q i ^ (m - 1)) :=
                  lt_trans (pow_pos hqi_p.pos _) (pow_lt_sigma_me3 hqi_p (by omega))
                have hσm_lt_T : σ 1 (q i ^ (m - 1)) < T := by
                  have hgeom := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
                  rw [show m - 1 + 1 = m by omega, ← hT_eq] at hgeom
                  have h2le : 2 * σ 1 (q i ^ (m - 1)) ≤ (q i - 1) * σ 1 (q i ^ (m - 1)) :=
                    Nat.mul_le_mul_right _ (by omega)
                  omega
                have hσm_ndvd_qi : ¬ q i ∣ σ 1 (q i ^ (m - 1)) := fun hd ↦ by
                  have h1 := Nat.dvd_iff_mod_eq_zero.mp hd; rw [sigma_prime_pow_mod_self_me3 hqi_p] at h1; omega
                have hσm_ndvd_qj : ¬ q j ∣ σ 1 (q i ^ (m - 1)) := fun hd ↦ by
                  have := Nat.le_of_dvd hσm_pos hd; omega
                have hpf_rot : P.index.primeFactors = {q l, q j, q i} := by
                  rw [hpf_ord]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
                have hσm_fac := dvd_index_avoid_prime_factor_me3 P hpf_rot hql_lt_qj.ne
                  hσm_pos hσm_dvd_d hσm_ndvd_qi
                have hfac_qj0 : (σ 1 (q i ^ (m - 1))).factorization (q j) = 0 :=
                  Nat.factorization_eq_zero_of_not_dvd hσm_ndvd_qj
                set c_m : ℕ := (σ 1 (q i ^ (m - 1))).factorization (q l)
                have hσm_eq : ∑ s ∈ Finset.range m, (q i) ^ s = 1 * q l ^ c_m := by
                  rw [one_mul, show m = m - 1 + 1 by omega, ← sigma_one_prime_pow hqi_p]
                  have h := hσm_fac.1; rw [hfac_qj0, pow_zero, mul_one] at h; exact h
                by_cases hcm2 : 2 ≤ c_m
                · -- `2 ≤ c_m`: `geom_sum_eq_c_mul_prime_pow_ge2_a_ge5_abc_me3` bounds `T ≤ M_T`!
                  have hbd := geom_sum_eq_c_mul_prime_pow_ge2_a_ge5_abc_me3 K hABC hqi_p hql_p
                    hm5 le_rfl le_rfl hcm2 hσm_eq
                  simp only [Nat.cast_one, one_pow, mul_one] at hbd
                  have hT_lt : (T : ℝ) < (M_T : ℝ) := by
                    rw [hT_eq]
                    have h1 : ((q i ^ m : ℕ) : ℝ) ≤ ((q i ^ m : ℕ) : ℝ) ^ 2 :=
                      le_self_pow₀ (Nat.one_le_cast.mpr (pow_pos hqi_p.pos m)) (by decide)
                    have h2 : K (1 / 12) ^ 24 * 2 ^ 13 ≤ (K (1 / 12) ^ 24 * 2 ^ 13) ^ 2 + 1 := by
                      nlinarith [sq_nonneg (K (1 / 12) ^ 24 * 2 ^ 13 - 1)]
                    exact lt_trans (lt_of_le_of_lt h1 (lt_of_lt_of_le hbd (le_trans h2 (le_max_right _ _)))) hM_T
                  exact hclose_T_le (Nat.cast_lt.mp hT_lt).le
                · -- `c_m = 1`: `q_l = σ 1 (q_i ^ (m - 1))`, so `2 * q_l < T`!
                  have hcm1 : c_m = 1 := by
                    by_contra hne; have h0 : c_m = 0 := by omega
                    rw [h0, pow_zero, mul_one, show m = m - 1 + 1 by omega,
                      ← sigma_one_prime_pow hqi_p] at hσm_eq
                    have := pow_lt_sigma_me3 hqi_p (by omega : 1 ≤ m - 1)
                    have := Nat.one_le_pow (m - 1) (q i) hqi_p.pos; omega
                  have hql_eq_σm : σ 1 (q i ^ (m - 1)) = q l := by
                    rw [hcm1, pow_one, one_mul, show m = m - 1 + 1 by omega,
                      ← sigma_one_prime_pow hqi_p] at hσm_eq
                    exact hσm_eq
                  have h2ql_lt_T : 2 * q l < T := by
                    have hgeom := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
                    rw [show m - 1 + 1 = m by omega, ← hT_eq, hql_eq_σm] at hgeom
                    have h2le : 2 * q l ≤ (q i - 1) * q l := Nat.mul_le_mul_right _ (by omega)
                    omega
                  rcases (by omega : P.m.factorization (q l) = 1 ∨ P.m.factorization (q l) = 2) with hel_1 | hel_2
                  · -- `e_l = 1`: `σ(q_l^2) = q_l^2 + q_l + 1 < T^2 < q_j`, so `¬ q_j ∣ σ(q_l^2)` → `refined_compression.2.2.2`!
                    have hndvd : ¬ q j ∣ σ 1 (q l ^ 2) := fun hd ↦ by
                      have h1 : σ 1 (q l ^ 2) = q l ^ 2 + q l + 1 := by
                        rw [sigma_one_prime_pow hql_p]
                        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
                        linarith [pow_zero (q l), pow_one (q l)]
                      have h2 : q l ^ 2 + q l + 1 < T ^ 2 := by nlinarith
                      have h3 := Nat.le_of_dvd (by omega) hd
                      omega
                    exact hfrom_rad (lt_of_lt_of_le (lt_of_lt_of_le (href.2.2.2 ⟨hel_1, hndvd⟩)
                      (pow_le_pow_right₀ (le_max_right _ _) (by decide))) hR2)
                  · -- `e_l = 2`: factor `σ(q_l^4) = q_i^b₁ * q_j^b₀`!
                    have hσl_dvd : σ 1 (q l ^ 4) ∣ P.index := by
                      have h := sigma_other_dvd_index_me3 hodd hperf P hα1 hqj_m hp_dvd' hql_m hql_lt_qj.ne
                      rwa [hel_2] at h
                    have hσl_pos : 0 < σ 1 (q l ^ 4) := lt_trans (pow_pos hql_p.pos 4) (pow_lt_sigma_me3 hql_p (by decide))
                    have hσl_ndvd : ¬ q l ∣ σ 1 (q l ^ 4) := fun hd ↦ by
                      have h1 := Nat.dvd_iff_mod_eq_zero.mp hd; rw [sigma_prime_pow_mod_self_me3 hql_p] at h1; omega
                    have hpf_rotl : P.index.primeFactors = {q i, q j, q l} := by
                      rw [hpf_ord]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                        fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
                    have hσl_fac := dvd_index_avoid_prime_factor_me3 P hpf_rotl hqi_lt_qj.ne
                      hσl_pos hσl_dvd hσl_ndvd
                    set b₁ : ℕ := (σ 1 (q l ^ 4)).factorization (q i)
                    set b₀ : ℕ := (σ 1 (q l ^ 4)).factorization (q j)
                    by_cases hb0_0 : b₀ = 0
                    · -- `∑_{s < 5} q_l ^ s = q_i ^ b₁` (`b₁ ≥ 2`): bounds `q_l`, hence `T < q_l ^ 2 ≤ M_T`!
                      have hsum5 : ∑ s ∈ Finset.range 5, (q l) ^ s = 1 * q i ^ b₁ := by
                        rw [one_mul, ← sigma_one_prime_pow hql_p]
                        have h := hσl_fac.1; rw [hb0_0, pow_zero, mul_one] at h; exact h
                      have hb1_2 : 2 ≤ b₁ := by
                        by_contra hlt; have hb1_le1 : b₁ ≤ 1 := by omega
                        have h1 : q i ^ b₁ ≤ q i := by
                          rcases (by omega : b₁ = 0 ∨ b₁ = 1) with hb1_z | hb1_o
                          · rw [hb1_z, pow_zero]; exact hqi_p.one_le
                          · rw [hb1_o, pow_one]
                        have h2 := pow_lt_sigma_me3 hql_p (by decide : 1 ≤ 4)
                        have h3 : q l ≤ q l ^ 4 := Nat.le_self_pow (by decide) (q l)
                        rw [← sigma_one_prime_pow hql_p, one_mul] at hsum5; omega
                      have hbd := geom_sum_eq_c_mul_prime_pow_ge2_a_ge5_abc_me3 K hABC hql_p hqi_p
                        le_rfl le_rfl le_rfl hb1_2 hsum5
                      simp only [Nat.cast_one, one_pow, mul_one] at hbd
                      have hql_lt : (q l : ℝ) < K (1 / 12) ^ 24 * 2 ^ 13 :=
                        lt_of_le_of_lt (by rw [Nat.cast_pow, ← pow_mul]; exact le_self_pow₀ (Nat.one_le_cast.mpr hql_p.one_le) (by decide)) hbd
                      have hT_lt_ql2 : T < q l ^ 2 := by
                        have hgeom := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
                        rw [show m - 1 + 1 = m by omega, ← hT_eq, hql_eq_σm] at hgeom
                        have h1 : 1 + (q i - 1) * q l < q l * q l := by
                          have hle : q i - 1 ≤ q l - 1 := by omega
                          have hsub : (q l - 1) * q l + q l = q l * q l := by
                            zify [hql_p.one_le]; ring
                          have hm : (q i - 1) * q l ≤ (q l - 1) * q l := Nat.mul_le_mul_right (q l) hle
                          have hql2 : 1 < q l := hql_p.one_lt
                          clear * - hsub hm hql2; omega
                        rw [← sq] at h1; rw [← hgeom]; exact h1
                      have hT_lt : (T : ℝ) < (M_T : ℝ) := by
                        have hT_r : (T : ℝ) < (q l : ℝ) ^ 2 := by exact_mod_cast hT_lt_ql2
                        have hsq : (q l : ℝ) ^ 2 < (K (1 / 12) ^ 24 * 2 ^ 13) ^ 2 :=
                          pow_lt_pow_left₀ hql_lt (Nat.cast_nonneg _) (by decide)
                        exact lt_trans (lt_trans hT_r (lt_of_lt_of_le hsq
                          (le_trans (by linarith) (le_max_right _ _)))) hM_T
                      exact hclose_T_le (Nat.cast_lt.mp hT_lt).le
                    · -- `1 ≤ b₀`: pure-`ℕ` impossibility (`cyclotomic_cylinder_b7_el2_b0_pos_impossible_me3`)!
                      exact False.elim (cyclotomic_cylinder_b7_el2_b0_pos_impossible_me3
                        hqi_p hql_p hqj_p hqi_ge3 ha_odd ha3 hm5 hT_ge3 hT_eq hqj_eq hT2_lt_qj
                        hql_eq_σm h2ql_lt_T hσl_fac.1 rfl hb0_0)
          · -- Subcase A2a: `q_l < q_i < q_j = q₀`!
            have hpf_ord : P.index.primeFactors = {q l, q i, q j} := by
              rw [hpf_ijl]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
            by_cases hqi7 : q i = 7
            · -- `q_i = 7`: `q_l * q_i ≤ 42`, closed by `e0_three_small_R_rad_bound_me3`!
              have hprod : q l * q i ≤ 42 := by
                have : q l ≤ 6 := by clear * - hql_lt_qi hqi7; omega
                rw [hqi7]; clear * - this; omega
              exact hfrom_rad (lt_of_lt_of_le
                (e0_three_small_R_rad_bound_me3 K hABC hodd hperf P hα1 hql_lt_qi hqi_lt_qj
                  hpf_ord hqj_m hp_dvd' he0_3 hprod) hR4)
            · -- `q_i ≠ 7`: `¬ q_i ∣ g` AND `q_i ^ 2 < 2 * q₀` ⇒ DIRECT HIT on `lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed`!
              have hndvd_g : ¬ q i ∣ eulerGeneratorCofactor P (q j) := by
                intro hd
                have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 (q j) hqj_m hp_dvd'
                have hphi7 : q i ∣ σ 1 (q j ^ 6) := by
                  have h := dvd_trans hd hstruct.2.2.2.2.2.2.1; rwa [he0_3] at h
                have hqj_mod1 : q j ≡ 1 [MOD q i] := by
                  rw [Nat.ModEq, ← hqj_eq]
                  have hqi_dvd_T : q i ∣ T := by rw [hT_eq]; exact dvd_pow_self (q i) (by omega)
                  have hsplit : ∑ s ∈ Finset.range a, T ^ s = 1 + T * ∑ s ∈ Finset.range (a - 1), T ^ s := by
                    have ha_s : a = (a - 1) + 1 := by omega
                    conv_lhs => rw [ha_s, Finset.sum_range_succ']
                    rw [pow_zero, add_comm, Finset.mul_sum]
                    congr 1; refine Finset.sum_congr rfl fun s _ ↦ by rw [pow_succ']
                  rw [hsplit]; rcases hqi_dvd_T with ⟨w, hw⟩; rw [hw, mul_assoc, Nat.add_mul_mod_self_left]
                have : Fact (q i).Prime := ⟨hqi_p⟩
                have hqj_z : (q j : ZMod (q i)) = 1 := by
                  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ (q i)).mpr hqj_mod1
                have hz : ((σ 1 (q j ^ 6) : ℕ) : ZMod (q i)) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr hphi7
                rw [sigma_one_prime_pow hqj_p, Nat.cast_sum] at hz
                simp only [Nat.cast_pow, hqj_z, one_pow, Finset.sum_const, Finset.card_range,
                  nsmul_eq_mul, mul_one] at hz
                have hd7 : q i ∣ 7 := (ZMod.natCast_eq_zero_iff 7 (q i)).mp hz
                exact hqi7 ((Nat.prime_dvd_prime_iff_eq hqi_p (by decide : Nat.Prime 7)).mp hd7)
              have hqi2_lt : q i ^ 2 < 2 * q j := by
                have h1 : q i ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left
                  (by rw [hT_eq]; exact Nat.le_self_pow (by omega) _) 2
                omega
              exact lt_of_lt_of_le
                (hB_e3 n hodd hperf P hα1 (q l) (q i) (q j) hql_lt_qi hqi_lt_qj hpf_ord
                  hqj_m hp_dvd' he0_3 hndvd_g (Or.inl hqi2_lt))
                (le_max_of_le_right (le_max_left _ _))
        · -- `b = 9` (`e₀ = 4`): closed by `alpha_one_omega_three_e0_four_all_q0_complete_abc`!
          have he0_4 : P.m.factorization (q j) = 4 := by omega
          exact hfrom_rad (lt_of_lt_of_le
            (alpha_one_omega_three_e0_four_all_q0_complete_abc K hABC hodd hperf P hα1 hω3
              hqj_m hp_dvd' he0_4) hR3)
        · -- `11 ≤ b` (`5 ≤ e₀`): closed by `alpha_one_omega_three_e0_ge_five_any_g_abc`!
          have he0_5 : 5 ≤ P.m.factorization (q j) := by omega
          rcases lt_or_gt_of_ne hne_il with hqi_lt_ql | hql_lt_qi
          · exact hfrom_rad (lt_of_lt_of_le
              (alpha_one_omega_three_e0_ge_five_any_g_abc K hABC n hodd hperf P hα1
                (q i) (q l) (q j) hqi_lt_ql hql_lt_qj hpf_ijl hqj_m hp_dvd' he0_5).2 hR2)
          · have hpf_ord : P.index.primeFactors = {q l, q i, q j} := by
              rw [hpf_ijl]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
            exact hfrom_rad (lt_of_lt_of_le
              (alpha_one_omega_three_e0_ge_five_any_g_abc K hABC n hodd hperf P hα1
                (q l) (q i) (q j) hql_lt_qi hqi_lt_qj hpf_ord hqj_m hp_dvd' he0_5).2 hR2)

/-! ### Block 2 — `MinimalJointRadicalException3Stmt`, Pigeonhole Reduction & `Fin 3` Case A Engine -/

/-- Helper selecting either `x` (`s = false`) or `1 - x` (`s = true`), giving a pure Diophantine
encoding of sign-symmetric cross-ratio, binomial, and cyclotomic-cylinder relations. -/
@[expose] def minimalCoordOrComplement (x : ℚ) (s : Bool) : ℚ :=
  if s then 1 - x else x

/-- **[Block 2 — Def 10a: Minimal Exceptional Set in Dimension 2 (`Fin 2`)]**:
Pure Diophantine predicate (zero OPN / `σ` mention) capturing the 3 forced low-degree exceptional
families for `JointRadicalBound` in dimension 2:
1. Coordinate hyperplanes (`(x i).den ≤ M`);
2. 2-variable power/binomial relations `Y_i ^ a = Y_j ^ b` (`1 ≤ a, b ≤ M`, `Y ∈ {x, 1 - x}`);
3. Forced cyclotomic cylinders `H^{(a,b)}` (`2 ≤ a, b ≤ M`) and `Φ₆` (`a = 6, b = 3`). -/
@[expose] def IsMinimalExceptional2 (M : ℕ) (x : Fin 2 → ℚ) : Prop :=
  (∃ i : Fin 2, (x i).den ≤ M) ∨
  (∃ (i j : Fin 2) (si sj : Bool) (a b : ℕ),
    i ≠ j ∧ 1 ≤ a ∧ a ≤ M ∧ 1 ≤ b ∧ b ≤ M ∧
    minimalCoordOrComplement (x i) si ^ a = minimalCoordOrComplement (x j) sj ^ b) ∨
  (∃ (i j : Fin 2) (si sj : Bool) (a b : ℕ) (t : ℚ),
    i ≠ j ∧ 2 ≤ a ∧ a ≤ M ∧ 2 ≤ b ∧ b ≤ M ∧ t ≠ 0 ∧
    minimalCoordOrComplement (x i) si = 1 / t ^ a ∧
    minimalCoordOrComplement (x j) sj = 1 / (∑ s ∈ Finset.range a, t ^ s) ^ b) ∨
  (∃ (i j : Fin 2) (si sj : Bool) (t : ℚ),
    i ≠ j ∧ t ≠ 0 ∧
    minimalCoordOrComplement (x i) si = 1 / t ^ 6 ∧
    minimalCoordOrComplement (x j) sj = 1 / (t ^ 2 - t + 1) ^ 3)

/-- **[Block 2 — Def 10b: Minimal Exceptional Set in Dimension 3 (`Fin 3`)]**:
Pure Diophantine predicate (zero OPN / `σ` mention) capturing ALL 4 forced exceptional families
for `JointRadicalBound` in dimension 3:
1. Coordinate hyperplanes (`(x i).den ≤ M`);
2. 2-variable power/binomial relations `Y_i ^ a = Y_j ^ b` (`1 ≤ a, b ≤ M`);
3. All 24 cross-ratio flips `Y_l = Y_i * Y_j` (`{l, i, j} = Fin 3`, `Y ∈ {x, 1 - x}`);
4. Forced cyclotomic cylinders `H^{(a,b)}` (`2 ≤ a, b ≤ M`) and `Φ₆` (`a = 6, b = 3`). -/
@[expose] def IsMinimalExceptional3 (M : ℕ) (x : Fin 3 → ℚ) : Prop :=
  (∃ i : Fin 3, (x i).den ≤ M) ∨
  (∃ (i j : Fin 3) (si sj : Bool) (a b : ℕ),
    i ≠ j ∧ 1 ≤ a ∧ a ≤ M ∧ 1 ≤ b ∧ b ≤ M ∧
    minimalCoordOrComplement (x i) si ^ a = minimalCoordOrComplement (x j) sj ^ b) ∨
  (∃ (l i j : Fin 3) (sl si sj : Bool),
    l ≠ i ∧ l ≠ j ∧ i ≠ j ∧
    minimalCoordOrComplement (x l) sl =
      minimalCoordOrComplement (x i) si * minimalCoordOrComplement (x j) sj) ∨
  (∃ (i j : Fin 3) (si sj : Bool) (a b : ℕ) (t : ℚ),
    i ≠ j ∧ 2 ≤ a ∧ a ≤ M ∧ 2 ≤ b ∧ b ≤ M ∧ t ≠ 0 ∧
    minimalCoordOrComplement (x i) si = 1 / t ^ a ∧
    minimalCoordOrComplement (x j) sj = 1 / (∑ s ∈ Finset.range a, t ^ s) ^ b) ∨
  (∃ (i j : Fin 3) (si sj : Bool) (t : ℚ),
    i ≠ j ∧ t ≠ 0 ∧
    minimalCoordOrComplement (x i) si = 1 / t ^ 6 ∧
    minimalCoordOrComplement (x j) sj = 1 / (t ^ 2 - t + 1) ^ 3)

/-- **[Block 2 — Def 10c: Dimension-2 Minimal-Exception Joint Radical Bound Statement]**:
Pure Diophantine strengthening of `JointRadicalBound` in dimension 2 with explicit minimal
exceptional locus `IsMinimalExceptional2 M`. -/
abbrev MinimalJointRadicalException2Stmt : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ (M : ℕ) (C : ℝ), 0 < C ∧
      ∀ (a b c : Fin 2 → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        ¬ IsMinimalExceptional2 M (fun i ↦ (a i : ℚ) / (c i : ℚ)) →
        (∏ i : Fin 2, (c i : ℝ)) ^ (1 - η) ≤
          C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ)

/-- **[Block 2 — Def 10d: Dimension-3 Minimal-Exception Joint Radical Bound Statement]**:
Pure Diophantine strengthening of `JointRadicalBound` in dimension 3 with explicit minimal
exceptional locus `IsMinimalExceptional3 M`. -/
abbrev MinimalJointRadicalException3Stmt : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ (M : ℕ) (C : ℝ), 0 < C ∧
      ∀ (a b c : Fin 3 → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        ¬ IsMinimalExceptional3 M (fun i ↦ (a i : ℚ) / (c i : ℚ)) →
        (∏ i : Fin 3, (c i : ℝ)) ^ (1 - η) ≤
          C * (radical (∏ i : Fin 3, a i * b i * c i) : ℝ)

/-- Noncomputable construction of `N` distinct primes strictly greater than `B` via Euclid's theorem
(`Nat.exists_infinite_primes`), avoiding any kernel primality blowup. -/
private theorem exists_prime_finset_gt_me3 (N B : ℕ) :
    ∃ S : Finset ℕ, S.card = N ∧ ∀ p ∈ S, p.Prime ∧ B < p := by
  induction N with
  | zero => exact ⟨∅, rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | succ n ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    set M := max B (S.sup id) + 1
    obtain ⟨p, hMp, hp_p⟩ := Nat.exists_infinite_primes M
    have hp_gtB : B < p := by omega
    have hp_not_mem : p ∉ S := fun hmem ↦ by
      have hle : p ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    refine ⟨insert p S, by rw [Finset.card_insert_of_notMem hp_not_mem, hcard], fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact ⟨hp_p, hp_gtB⟩
    · exact hS q hqS

/-- Pure `ℚ`/`ℕ` helper: denominator of `(a : ℚ) / (c : ℚ)` equals `c` whenever `0 < c` and
`Nat.Coprime a c`. -/
private theorem rat_div_den_of_coprime_me3 {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ((a : ℚ) / (c : ℚ)).den = c := by
  set q : ℚ := (a : ℚ) / (c : ℚ)
  have hq_nn : (0 : ℚ) ≤ q := by positivity
  have hnum_nn : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hq_nn
  have hden_pos : 0 < q.den := q.den_pos
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (c : ℚ) := Rat.num_div_den q
  have hmul_q : (q.num : ℚ) * (c : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr hden_pos.ne') (Nat.cast_ne_zero.mpr hc.ne')).mp hq_eq
  have hnum_eq : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
  have hmul_nat : q.num.natAbs * c = a * q.den := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_mul, Nat.cast_mul, hnum_eq]
    exact hmul_q
  have hc_dvd : c ∣ q.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [← hmul_nat, mul_comm]⟩
  have hd_dvd : q.den ∣ c :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a, by rw [hmul_nat, mul_comm]⟩
  exact Nat.dvd_antisymm hd_dvd hc_dvd

/-- Pure `ℚ`/`ℕ` helper: for a prime `p` and `d ≥ 2`, neither `1 / p` nor `1 - 1 / p` can equal
`1 / w ^ d` for any nonzero `w : ℚ`. -/
private theorem rat_inv_pow_ne_prime_coord_me3
    {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (s : Bool) (w : ℚ) (hw : w ≠ 0) :
    minimalCoordOrComplement ((1 : ℚ) / (p : ℚ)) s ≠ 1 / w ^ d := by
  intro heq
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hnum_ne : w.num ≠ 0 := Rat.num_ne_zero.mpr hw
  set u : ℕ := w.num.natAbs
  set v : ℕ := w.den
  have hu_pos : 0 < u := Int.natAbs_pos.mpr hnum_ne
  have hv_pos : 0 < v := w.den_pos
  have hcop_uv : Nat.Coprime u v := w.reduced
  have habs_w : |w| = (u : ℚ) / (v : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den w]
    rw [abs_div, show |(v : ℚ)| = (v : ℚ) from abs_of_pos (Nat.cast_pos.mpr hv_pos)]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hw_pow_abs : |w ^ d| = ((u ^ d : ℕ) : ℚ) / ((v ^ d : ℕ) : ℚ) := by
    rw [abs_pow, habs_w, div_pow, Nat.cast_pow, Nat.cast_pow]
  have hcop_pow : Nat.Coprime (u ^ d) (v ^ d) := (hcop_uv.pow_left d).pow_right d
  cases s
  · -- `1 / p = 1 / w ^ d` ⇒ `|w ^ d| = p` ⇒ `u ^ d = p * v ^ d` ⇒ `u ^ d = p`, contradicting `hp.Prime`!
    dsimp only [minimalCoordOrComplement] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
    have hwd : w ^ d = (p : ℚ) := by
      have h1 := congrArg (fun z : ℚ ↦ z⁻¹) heq
      simpa only [one_div, inv_inv] using h1.symm
    have habs_eq : ((u ^ d : ℕ) : ℚ) / ((v ^ d : ℕ) : ℚ) = (p : ℚ) := by
      rw [← hw_pow_abs, hwd, abs_of_pos hp_pos]
    have hnat : u ^ d = p * v ^ d := by
      have hvq : ((v ^ d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero d hv_pos.ne')
      have hq : ((u ^ d : ℕ) : ℚ) = ((p * v ^ d : ℕ) : ℚ) := by
        rw [Nat.cast_mul]; exact (div_eq_iff hvq).mp habs_eq
      exact Nat.cast_injective hq
    have hv1 : v ^ d = 1 :=
      Nat.eq_one_of_dvd_one (by rw [← hcop_pow.gcd_eq_one]; exact Nat.dvd_gcd ⟨p, by rw [mul_comm]; exact hnat⟩ dvd_rfl)
    rw [hv1, mul_one] at hnat
    have hu_dvd : u ∣ p := by rw [← hnat]; exact dvd_pow_self u (by omega)
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu1 | hup
    · rw [hu1, one_pow] at hnat; have := hp.two_le; omega
    · rw [hup] at hnat
      have hgt : p < p ^ d := lt_of_lt_of_le (by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt)
        (Nat.pow_le_pow_right hp.pos hd)
      omega
  · -- `1 - 1 / p = 1 / w ^ d` ⇒ `(p - 1) / p = 1 / w ^ d` ⇒ `u ^ d * (p - 1) = p * v ^ d` ⇒ `u ^ d = p`, impossible!
    dsimp only [minimalCoordOrComplement] at heq; simp only [↓reduceIte] at heq
    have hsub : (1 : ℚ) - 1 / (p : ℚ) = ((p - 1 : ℕ) : ℚ) / (p : ℚ) := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one, sub_div, div_self hp_pos.ne']
    rw [hsub] at heq
    have hpm1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by have := hp.two_le; omega)
    have hwd : w ^ d = (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
      have h1 := congrArg (fun z : ℚ ↦ z⁻¹) heq
      simpa only [one_div, inv_div, inv_inv] using h1.symm
    have habs_eq : ((u ^ d : ℕ) : ℚ) / ((v ^ d : ℕ) : ℚ) = (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
      rw [← hw_pow_abs, hwd, abs_of_pos (div_pos hp_pos hpm1_pos)]
    have hnat : u ^ d * (p - 1) = p * v ^ d := by
      have hvq : ((v ^ d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero d hv_pos.ne')
      have hq : ((u ^ d * (p - 1) : ℕ) : ℚ) = ((p * v ^ d : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_mul]; exact (div_eq_div_iff hvq hpm1_pos.ne').mp habs_eq
      exact Nat.cast_injective hq
    have hcop_p : Nat.Coprime p (p - 1) :=
      hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have hp2 := hp.two_le
        have hle := Nat.le_of_dvd (by omega) h
        omega
    have hu_dvd_p : u ^ d ∣ p := hcop_pow.dvd_of_dvd_mul_right ⟨p - 1, hnat.symm⟩
    have hp_dvd_u : p ∣ u ^ d := hcop_p.dvd_of_dvd_mul_right ⟨v ^ d, hnat⟩
    have hud_eq_p : u ^ d = p := Nat.dvd_antisymm hu_dvd_p hp_dvd_u
    have hu_dvd : u ∣ p := by rw [← hud_eq_p]; exact dvd_pow_self u (by omega)
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu1 | hup
    · rw [hu1, one_pow] at hud_eq_p; have := hp.two_le; omega
    · rw [hup] at hud_eq_p
      have hgt : p < p ^ d := lt_of_lt_of_le (by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt)
        (Nat.pow_le_pow_right hp.pos hd)
      omega

/-- Injectivity of `p ↦ (minimalCoordOrComplement (1 / p) s) ^ u` on primes (`u ≥ 1`). -/
private theorem prime_coord_pow_inj_me3 {p₁ p₂ u : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hu : 1 ≤ u) (s : Bool)
    (heq : minimalCoordOrComplement ((1 : ℚ) / (p₁ : ℚ)) s ^ u =
      minimalCoordOrComplement ((1 : ℚ) / (p₂ : ℚ)) s ^ u) : p₁ = p₂ := by
  have hpos : ∀ p : ℕ, p.Prime → (0 : ℚ) < minimalCoordOrComplement ((1 : ℚ) / (p : ℚ)) s := fun p hp ↦ by
    have h1 : (1 : ℚ) < (p : ℚ) := Nat.one_lt_cast.mpr hp.one_lt
    cases s <;> dsimp only [minimalCoordOrComplement]
    · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [↓reduceIte]
      have : (1 : ℚ) / (p : ℚ) < 1 := (div_lt_one (by positivity)).mpr h1
      linarith
  have hbase : minimalCoordOrComplement ((1 : ℚ) / (p₁ : ℚ)) s =
      minimalCoordOrComplement ((1 : ℚ) / (p₂ : ℚ)) s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_pow_left₀ hlt (hpos p₁ hp₁).le (by omega)) heq
    · exact ne_of_gt (pow_lt_pow_left₀ hgt (hpos p₂ hp₂).le (by omega)) heq
  cases s <;> dsimp only [minimalCoordOrComplement] at hbase
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbase
    have h1 := congrArg (fun z : ℚ ↦ z⁻¹) hbase
    simp only [one_div, inv_inv] at h1
    exact Nat.cast_injective h1
  · simp only [↓reduceIte] at hbase
    have h1 : (1 : ℚ) / (p₁ : ℚ) = 1 / (p₂ : ℚ) := by linarith
    have h2 := congrArg (fun z : ℚ ↦ z⁻¹) h1
    simp only [one_div, inv_inv] at h2
    exact Nat.cast_injective h2

/-- **[Block 2 — Thm 11: Noncomputable Prime-Pigeonhole Reduction `Dim 3 → Dim 2 → EffectiveABC`]**:
`MinimalJointRadicalException3Stmt` implies BOTH `MinimalJointRadicalException2Stmt` AND
`∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K` via pure `Nat.exists_infinite_primes` pigeonhole
(zero kernel primality checks, zero finite tables). -/
theorem minimalJointRadicalException3_imp_dim2_and_effective_abc
    (hMin3 : MinimalJointRadicalException3Stmt) :
    MinimalJointRadicalException2Stmt ∧ ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  -- Part 1: `MinimalJointRadicalException3Stmt → MinimalJointRadicalException2Stmt`!
  have hMin2 : MinimalJointRadicalException2Stmt := by
    classical
    intro η hη
    obtain ⟨M, C, hC_pos, h3⟩ := hMin3 η hη
    obtain ⟨S, hS_card, hS_mem⟩ := exists_prime_finset_gt_me3 (8 * M ^ 2 + 49) (max M 2)
    set P_max : ℕ := S.sup id + 1
    have hPmax_pos : (0 : ℝ) < (P_max : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hPmax_ge1 : (1 : ℝ) ≤ (P_max : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
    set C' : ℝ := C * (P_max : ℝ) ^ 2 * (P_max : ℝ) ^ (max (η - 1) 0)
    refine ⟨M, C', by positivity, fun a b c ha hb hab hcop hnotEx2 ↦ ?_⟩
    set x : Fin 2 → ℚ := fun i ↦ (a i : ℚ) / (c i : ℚ)
    have hx_pos : ∀ i : Fin 2, ∀ s : Bool, 0 < minimalCoordOrComplement (x i) s := fun i s ↦ by
      have ha_pos : (0 : ℚ) < (a i : ℚ) := Nat.cast_pos.mpr (ha i)
      have hb_pos : (0 : ℚ) < (b i : ℚ) := Nat.cast_pos.mpr (hb i)
      have hc_pos : (0 : ℚ) < (c i : ℚ) := Nat.cast_pos.mpr (by have := ha i; have := hab i; omega)
      cases s <;> dsimp only [minimalCoordOrComplement, x]
      · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
      · simp only [↓reduceIte]
        have : (1 : ℚ) - (a i : ℚ) / (c i : ℚ) = (b i : ℚ) / (c i : ℚ) := by
          rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, add_comm, hab i, div_self hc_pos.ne']
        rw [this]; positivity
    -- Count bad primes in `S`: ≤ `8 * M ^ 2` from Family 2 + ≤ `48` from Family 3!
    let bad2 : Finset ℕ := S.filter fun p ↦
      ∃ (k : Fin 2) (s₂ sk : Bool) (u v : ℕ),
        1 ≤ u ∧ u ≤ M ∧ 1 ≤ v ∧ v ≤ M ∧
        minimalCoordOrComplement ((1 : ℚ) / (p : ℚ)) s₂ ^ u =
          minimalCoordOrComplement (x k) sk ^ v
    let bad3 : Finset ℕ := S.filter fun p ↦
      ∃ (l i j : Fin 3) (sl si sj : Bool),
        l ≠ i ∧ l ≠ j ∧ i ≠ j ∧
        minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p : ℚ)] l) sl =
          minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p : ℚ)] i) si *
          minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p : ℚ)] j) sj
    have hbad2_card : bad2.card ≤ 8 * M ^ 2 := by
      let T2 := (Finset.univ : Finset (Fin 2)) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M))))
      have hT2_card : T2.card = 8 * M ^ 2 := by
        simp only [T2, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
          Nat.card_Icc, Nat.add_sub_cancel]; ring
      have hex : ∀ p ∈ bad2, ∃ t ∈ T2,
          minimalCoordOrComplement ((1 : ℚ) / (p : ℚ)) t.2.1 ^ t.2.2.2.1 =
            minimalCoordOrComplement (x t.1) t.2.2.1 ^ t.2.2.2.2 := fun p hp ↦ by
        obtain ⟨_, k, s₂, sk, u, v, hu1, huM, hv1, hvM, heq⟩ := Finset.mem_filter.mp hp
        refine ⟨(k, s₂, sk, u, v), ?_, heq⟩
        simp only [T2, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
        exact ⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩
      choose f hf_mem hf_eq using hex
      have hinj : ∀ p₁ (hp₁ : p₁ ∈ bad2) p₂ (hp₂ : p₂ ∈ bad2), f p₁ hp₁ = f p₂ hp₂ → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ hfeq
        have h1 := hf_eq p₁ hp₁
        have h2 := hf_eq p₂ hp₂
        rw [hfeq] at h1
        have hmem2 := hf_mem p₂ hp₂
        simp only [T2, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hmem2
        exact prime_coord_pow_inj_me3 (hS_mem p₁ (Finset.mem_filter.mp hp₁).1).1
          (hS_mem p₂ (Finset.mem_filter.mp hp₂).1).1 hmem2.1.1 _ (h1.trans h2.symm)
      rw [← hT2_card]
      exact Finset.card_le_card_of_injOn (fun p ↦ if h : p ∈ bad2 then f p h else (0, false, false, 1, 1))
        (fun p hp ↦ by
          have hp' : p ∈ bad2 := Finset.mem_coe.mp hp
          simp only [hp', ↓reduceDIte]
          exact Finset.mem_coe.mpr (hf_mem p hp'))
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have hp₁' : p₁ ∈ bad2 := Finset.mem_coe.mp hp₁
          have hp₂' : p₂ ∈ bad2 := Finset.mem_coe.mp hp₂
          simp only [hp₁', hp₂', ↓reduceDIte] at h
          exact hinj p₁ hp₁' p₂ hp₂' h)
    have hbad3_card : bad3.card ≤ 48 := by
      let T3 := (Finset.univ : Finset (Fin 3)) ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ
        ((Finset.univ : Finset (Fin 3)) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
          ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)))))
      let T3_dist := T3.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1
      have hT3_card : T3_dist.card = 48 := by decide
      have hex : ∀ p ∈ bad3, ∃ t ∈ T3_dist,
          minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p : ℚ)] t.1) t.2.2.2.1 =
            minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p : ℚ)] t.2.1) t.2.2.2.2.1 *
            minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p : ℚ)] t.2.2.1) t.2.2.2.2.2 := fun p hp ↦ by
        obtain ⟨_, l, i, j, sl, si, sj, hli, hlj, hij, heq⟩ := Finset.mem_filter.mp hp
        refine ⟨(l, i, j, sl, si, sj), ?_, heq⟩
        simp only [T3_dist, T3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hli, hlj, hij⟩
      choose f hf_mem hf_eq using hex
      have hinj : ∀ p₁ (hp₁ : p₁ ∈ bad3) p₂ (hp₂ : p₂ ∈ bad3), f p₁ hp₁ = f p₂ hp₂ → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ hfeq
        have h1 := hf_eq p₁ hp₁
        have h2 := hf_eq p₂ hp₂
        rw [hfeq] at h1
        set t := f p₂ hp₂
        have hdist := (Finset.mem_filter.mp (hf_mem p₂ hp₂)).2
        have hp1_p := (hS_mem p₁ (Finset.mem_filter.mp hp₁).1).1
        have hp2_p := (hS_mem p₂ (Finset.mem_filter.mp hp₂).1).1
        have h2_mem : t.1 = 2 ∨ t.2.1 = 2 ∨ t.2.2.1 = 2 := by
          have hv1 : t.1.val ≠ t.2.1.val := fun h ↦ hdist.1 (Fin.ext h)
          have hv2 : t.1.val ≠ t.2.2.1.val := fun h ↦ hdist.2.1 (Fin.ext h)
          have hv3 : t.2.1.val ≠ t.2.2.1.val := fun h ↦ hdist.2.2 (Fin.ext h)
          have hlt1 := t.1.isLt; have hlt2 := t.2.1.isLt; have hlt3 := t.2.2.1.isLt
          rcases (by omega : t.1.val = 2 ∨ t.2.1.val = 2 ∨ t.2.2.1.val = 2) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        have hcoord_eq : ∀ s : Bool,
            minimalCoordOrComplement ((1 : ℚ) / (p₁ : ℚ)) s =
              minimalCoordOrComplement ((1 : ℚ) / (p₂ : ℚ)) s → p₁ = p₂ := fun s heq ↦
          prime_coord_pow_inj_me3 hp1_p hp2_p le_rfl s (by simpa only [pow_one] using heq)
        have hnot2 : ∀ idx : Fin 3, idx ≠ 2 →
            ![x 0, x 1, (1 : ℚ) / (p₁ : ℚ)] idx = ![x 0, x 1, (1 : ℚ) / (p₂ : ℚ)] idx := fun idx hne ↦ by
          fin_cases idx
          · rfl
          · rfl
          · exact absurd rfl hne
        have hpos_not2 : ∀ idx : Fin 3, idx ≠ 2 → ∀ s : Bool,
            0 < minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p₂ : ℚ)] idx) s := fun idx hne s ↦ by
          fin_cases idx
          · exact hx_pos 0 s
          · exact hx_pos 1 s
          · exact absurd rfl hne
        rcases h2_mem with ht1 | ht2 | ht3
        · rw [ht1] at h1 h2
          have hi2 : t.2.1 ≠ 2 := fun h ↦ hdist.1 (ht1.trans h.symm)
          have hj2 : t.2.2.1 ≠ 2 := fun h ↦ hdist.2.1 (ht1.trans h.symm)
          rw [hnot2 _ hi2, hnot2 _ hj2] at h1
          exact hcoord_eq _ (h1.trans h2.symm)
        · rw [ht2] at h1 h2
          have hl2 : t.1 ≠ 2 := fun h ↦ hdist.1 (h.trans ht2.symm)
          have hj2 : t.2.2.1 ≠ 2 := fun h ↦ hdist.2.2 (ht2.trans h.symm)
          rw [hnot2 _ hl2, hnot2 _ hj2] at h1
          have hmul : minimalCoordOrComplement ((1 : ℚ) / (p₁ : ℚ)) t.2.2.2.2.1 *
              minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p₂ : ℚ)] t.2.2.1) t.2.2.2.2.2 =
              minimalCoordOrComplement ((1 : ℚ) / (p₂ : ℚ)) t.2.2.2.2.1 *
              minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p₂ : ℚ)] t.2.2.1) t.2.2.2.2.2 :=
            h1.symm.trans h2
          exact hcoord_eq _ (mul_right_cancel₀ (hpos_not2 _ hj2 _).ne' hmul)
        · rw [ht3] at h1 h2
          have hl2 : t.1 ≠ 2 := fun h ↦ hdist.2.1 (h.trans ht3.symm)
          have hi2 : t.2.1 ≠ 2 := fun h ↦ hdist.2.2 (h.trans ht3.symm)
          rw [hnot2 _ hl2, hnot2 _ hi2] at h1
          have hmul : minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p₂ : ℚ)] t.2.1) t.2.2.2.2.1 *
              minimalCoordOrComplement ((1 : ℚ) / (p₁ : ℚ)) t.2.2.2.2.2 =
              minimalCoordOrComplement (![x 0, x 1, (1 : ℚ) / (p₂ : ℚ)] t.2.1) t.2.2.2.2.1 *
              minimalCoordOrComplement ((1 : ℚ) / (p₂ : ℚ)) t.2.2.2.2.2 :=
            h1.symm.trans h2
          exact hcoord_eq _ (mul_left_cancel₀ (hpos_not2 _ hi2 _).ne' hmul)
      rw [← hT3_card]
      exact Finset.card_le_card_of_injOn
        (fun p ↦ if h : p ∈ bad3 then f p h else (0, 1, 2, false, false, false))
        (fun p hp ↦ by
          have hp' : p ∈ bad3 := Finset.mem_coe.mp hp
          simp only [hp', ↓reduceDIte]
          exact Finset.mem_coe.mpr (hf_mem p hp'))
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have hp₁' : p₁ ∈ bad3 := Finset.mem_coe.mp hp₁
          have hp₂' : p₂ ∈ bad3 := Finset.mem_coe.mp hp₂
          simp only [hp₁', hp₂', ↓reduceDIte] at h
          exact hinj p₁ hp₁' p₂ hp₂' h)
    -- Pigeonhole: `∃ p ∈ S \ (bad2 ∪ bad3)`!
    have hex_good : ∃ p ∈ S, p ∉ bad2 ∧ p ∉ bad3 := by
      have hlt : (bad2 ∪ bad3).card < S.card := by
        have hu := Finset.card_union_le bad2 bad3; omega
      obtain ⟨p, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨p, hp.1, fun h ↦ hp.2 (Finset.mem_union_left _ h),
        fun h ↦ hp.2 (Finset.mem_union_right _ h)⟩
    obtain ⟨p, hpS, hp_nb2, hp_nb3⟩ := hex_good
    have hp_p : p.Prime := (hS_mem p hpS).1
    have hp_gtM : M < p := lt_of_le_of_lt (le_max_left M 2) (hS_mem p hpS).2
    have hp_gt2 : 2 < p := lt_of_le_of_lt (le_max_right M 2) (hS_mem p hpS).2
    let a3 : Fin 3 → ℕ := ![a 0, a 1, 1]
    let b3 : Fin 3 → ℕ := ![b 0, b 1, p - 1]
    let c3 : Fin 3 → ℕ := ![c 0, c 1, p]
    have hx3_eq : (fun i : Fin 3 ↦ (a3 i : ℚ) / (c3 i : ℚ)) = ![x 0, x 1, (1 : ℚ) / (p : ℚ)] := by
      funext i; fin_cases i <;> simp [a3, c3, x]
    have hnotEx3 : ¬ IsMinimalExceptional3 M (fun i : Fin 3 ↦ (a3 i : ℚ) / (c3 i : ℚ)) := by
      rw [hx3_eq]
      rintro (⟨i, hi⟩ | ⟨i, j, si, sj, u, v, hij, hu1, huM, hv1, hvM, heq⟩ |
        ⟨l, i, j, sl, si, sj, hli, hlj, hij, heq⟩ |
        ⟨i, j, si, sj, u, v, t, hij, hu2, huM, hv2, hvM, ht0, hti, htj⟩ |
        ⟨i, j, si, sj, t, hij, ht0, hti, htj⟩)
      · fin_cases i
        · exact hnotEx2 (Or.inl ⟨0, hi⟩)
        · exact hnotEx2 (Or.inl ⟨1, hi⟩)
        · change ((1 : ℚ) / (p : ℚ)).den ≤ M at hi
          have hden : ((1 : ℚ) / (p : ℚ)).den = p := by
            simpa only [Nat.cast_one] using rat_div_den_of_coprime_me3 hp_p.pos (Nat.coprime_one_left p)
          rw [hden] at hi; omega
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hnotEx2 (Or.inr (Or.inl ⟨0, 1, si, sj, u, v, by decide, hu1, huM, hv1, hvM, heq⟩))
        · exact hp_nb2 (Finset.mem_filter.mpr ⟨hpS, 0, sj, si, v, u, hv1, hvM, hu1, huM, heq.symm⟩)
        · exact hnotEx2 (Or.inr (Or.inl ⟨1, 0, si, sj, u, v, by decide, hu1, huM, hv1, hvM, heq⟩))
        · exact absurd rfl hij
        · exact hp_nb2 (Finset.mem_filter.mpr ⟨hpS, 1, sj, si, v, u, hv1, hvM, hu1, huM, heq.symm⟩)
        · exact hp_nb2 (Finset.mem_filter.mpr ⟨hpS, 0, si, sj, u, v, hu1, huM, hv1, hvM, heq⟩)
        · exact hp_nb2 (Finset.mem_filter.mpr ⟨hpS, 1, si, sj, u, v, hu1, huM, hv1, hvM, heq⟩)
        · exact absurd rfl hij
      · exact hp_nb3 (Finset.mem_filter.mpr ⟨hpS, l, i, j, sl, si, sj, hli, hlj, hij, heq⟩)
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hnotEx2 (Or.inr (Or.inr (Or.inl ⟨0, 1, si, sj, u, v, t, by decide, hu2, huM, hv2, hvM, ht0, hti, htj⟩)))
        · have hne0 : ∑ s ∈ Finset.range u, t ^ s ≠ 0 := by
            intro h0; rw [h0, zero_pow (by omega), div_zero] at htj
            change minimalCoordOrComplement ((1 : ℚ) / (p : ℚ)) sj = 0 at htj
            have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_p.pos
            cases sj <;> dsimp only [minimalCoordOrComplement] at htj
            · simp only [Bool.false_eq_true, ↓reduceIte] at htj; exact absurd htj (by positivity)
            · simp only [↓reduceIte] at htj
              have : (1 : ℚ) / (p : ℚ) < 1 := (div_lt_one hp_pos).mpr (Nat.one_lt_cast.mpr hp_p.one_lt)
              linarith
          exact rat_inv_pow_ne_prime_coord_me3 hp_p hv2 sj _ hne0 htj
        · exact hnotEx2 (Or.inr (Or.inr (Or.inl ⟨1, 0, si, sj, u, v, t, by decide, hu2, huM, hv2, hvM, ht0, hti, htj⟩)))
        · exact absurd rfl hij
        · have hne0 : ∑ s ∈ Finset.range u, t ^ s ≠ 0 := by
            intro h0; rw [h0, zero_pow (by omega), div_zero] at htj
            change minimalCoordOrComplement ((1 : ℚ) / (p : ℚ)) sj = 0 at htj
            have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_p.pos
            cases sj <;> dsimp only [minimalCoordOrComplement] at htj
            · simp only [Bool.false_eq_true, ↓reduceIte] at htj; exact absurd htj (by positivity)
            · simp only [↓reduceIte] at htj
              have : (1 : ℚ) / (p : ℚ) < 1 := (div_lt_one hp_pos).mpr (Nat.one_lt_cast.mpr hp_p.one_lt)
              linarith
          exact rat_inv_pow_ne_prime_coord_me3 hp_p hv2 sj _ hne0 htj
        · exact rat_inv_pow_ne_prime_coord_me3 hp_p hu2 si t ht0 hti
        · exact rat_inv_pow_ne_prime_coord_me3 hp_p hu2 si t ht0 hti
        · exact absurd rfl hij
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hnotEx2 (Or.inr (Or.inr (Or.inr ⟨0, 1, si, sj, t, by decide, ht0, hti, htj⟩)))
        · have hne0 : t ^ 2 - t + 1 ≠ 0 := by
            have : (0 : ℚ) < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (2 * t - 1)]
            exact this.ne'
          exact rat_inv_pow_ne_prime_coord_me3 hp_p (by decide) sj _ hne0 htj
        · exact hnotEx2 (Or.inr (Or.inr (Or.inr ⟨1, 0, si, sj, t, by decide, ht0, hti, htj⟩)))
        · exact absurd rfl hij
        · have hne0 : t ^ 2 - t + 1 ≠ 0 := by
            have : (0 : ℚ) < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (2 * t - 1)]
            exact this.ne'
          exact rat_inv_pow_ne_prime_coord_me3 hp_p (by decide) sj _ hne0 htj
        · exact rat_inv_pow_ne_prime_coord_me3 hp_p (by decide) si t ht0 hti
        · exact rat_inv_pow_ne_prime_coord_me3 hp_p (by decide) si t ht0 hti
        · exact absurd rfl hij
    have h3_bound := h3 a3 b3 c3
      (fun i ↦ match i with | 0 => ha 0 | 1 => ha 1 | 2 => Nat.one_pos)
      (fun i ↦ match i with | 0 => hb 0 | 1 => hb 1 | 2 => by change 0 < p - 1; omega)
      (fun i ↦ match i with | 0 => hab 0 | 1 => hab 1 | 2 => by change 1 + (p - 1) = p; omega)
      (fun i ↦ match i with | 0 => hcop 0 | 1 => hcop 1 | 2 => Nat.coprime_one_left _)
      hnotEx3
    -- Unpack `Fin 3` product into `Fin 2` product × `p`!
    have hprod_c : (∏ i : Fin 3, (c3 i : ℝ)) = (∏ i : Fin 2, (c i : ℝ)) * (p : ℝ) := by
      rw [Fin.prod_univ_three, Fin.prod_univ_two]; simp [c3]
    have hprod_abc : (∏ i : Fin 3, a3 i * b3 i * c3 i) =
        (∏ i : Fin 2, a i * b i * c i) * (1 * (p - 1) * p) := by
      rw [Fin.prod_univ_three, Fin.prod_univ_two]; simp [a3, b3, c3]
    have hrad_le : radical ((∏ i : Fin 2, a i * b i * c i) * (1 * (p - 1) * p)) ≤
        radical (∏ i : Fin 2, a i * b i * c i) * P_max ^ 2 := by
      have hpos2 : 0 < ∏ i : Fin 2, a i * b i * c i :=
        Finset.prod_pos fun i _ ↦ Nat.mul_pos (Nat.mul_pos (ha i) (hb i))
          (by have := ha i; have := hab i; omega)
      have hp_le : p ≤ P_max := le_trans (Finset.le_sup (f := id) hpS) (Nat.le_succ _)
      have hrad_sub : radical ((∏ i : Fin 2, a i * b i * c i) * (1 * (p - 1) * p)) ≤
          radical (∏ i : Fin 2, a i * b i * c i) * ((p - 1) * p) := by
        refine radical_le_of_prime_dvd_me3
          (Nat.mul_pos (radical_pos_me3 _) (Nat.mul_pos (by omega) hp_p.pos)) fun r hr hd ↦ ?_
        rcases hr.dvd_mul.mp hd with hL | hR
        · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hr, hL, hpos2.ne'⟩)) _
        · rw [one_mul] at hR; exact dvd_mul_of_dvd_right hR _
      have hpm1_p : (p - 1) * p ≤ P_max ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (le_trans (Nat.sub_le p 1) hp_le) hp_le
      exact le_trans hrad_sub (Nat.mul_le_mul_left _ hpm1_p)
    have hprod2_nonneg : (0 : ℝ) ≤ ∏ i : Fin 2, (c i : ℝ) :=
      Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
    have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_p.pos
    have hp_rge1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp_p.one_le
    have hp_rle : (p : ℝ) ≤ (P_max : ℝ) :=
      Nat.cast_le.mpr (le_trans (Finset.le_sup (f := id) hpS) (Nat.le_succ _))
    rw [hprod_c, hprod_abc, Real.mul_rpow hprod2_nonneg hp_rpos.le] at h3_bound
    have hrad_rle : (radical ((∏ i : Fin 2, a i * b i * c i) * (1 * (p - 1) * p)) : ℝ) ≤
        (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) * (P_max : ℝ) ^ 2 := by exact_mod_cast hrad_le
    have hinv_le : (p : ℝ) ^ (-(1 - η)) ≤ (P_max : ℝ) ^ (max (η - 1) 0) := by
      have h1 : (p : ℝ) ^ (-(1 - η)) = (p : ℝ) ^ (η - 1) := by ring_nf
      rw [h1]
      calc (p : ℝ) ^ (η - 1) ≤ (p : ℝ) ^ (max (η - 1) 0) :=
            Real.rpow_le_rpow_of_exponent_le hp_rge1 (le_max_left _ _)
        _ ≤ (P_max : ℝ) ^ (max (η - 1) 0) :=
            Real.rpow_le_rpow hp_rpos.le hp_rle (le_max_right _ _)
    calc (∏ i : Fin 2, (c i : ℝ)) ^ (1 - η)
        = ((∏ i : Fin 2, (c i : ℝ)) ^ (1 - η) * (p : ℝ) ^ (1 - η)) * (p : ℝ) ^ (-(1 - η)) := by
          rw [mul_assoc, ← Real.rpow_add hp_rpos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (C * (radical ((∏ i : Fin 2, a i * b i * c i) * (1 * (p - 1) * p)) : ℝ)) *
            (p : ℝ) ^ (-(1 - η)) := mul_le_mul_of_nonneg_right h3_bound (Real.rpow_nonneg hp_rpos.le _)
      _ ≤ (C * ((radical (∏ i : Fin 2, a i * b i * c i) : ℝ) * (P_max : ℝ) ^ 2)) *
            (P_max : ℝ) ^ (max (η - 1) 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrad_rle hC_pos.le) hinv_le
            (Real.rpow_nonneg hp_rpos.le _) (by positivity)
      _ = C' * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) := by dsimp only [C']; ring
  -- Part 2: `MinimalJointRadicalException2Stmt → ∃ K, EffectiveABCConjectureStmt K`!
  refine ⟨hMin2, ?_⟩
  have hex_K : ∀ ε : ℝ, 0 < ε → ∃ Kε : ℝ, 0 < Kε ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < Kε * (radical (a * b * c) : ℝ) ^ (1 + ε) := by
    classical
    intro ε hε
    set η : ℝ := ε / (1 + ε)
    have hη_pos : 0 < η := div_pos hε (by linarith)
    have h1mη_pos : 0 < 1 - η := by
      have : 1 - η = 1 / (1 + ε) := by dsimp only [η]; field_simp; ring
      rw [this]; positivity
    have hinv_eq : 1 / (1 - η) = 1 + ε := by dsimp only [η]; field_simp; ring
    obtain ⟨M, C, hC_pos, h2⟩ := hMin2 η hη_pos
    obtain ⟨S, hS_card, hS_mem⟩ := exists_prime_finset_gt_me3 (4 * M ^ 2 + 1) (max M 2)
    set P_max : ℕ := S.sup id + 1
    set Kε : ℝ := max ((M : ℝ) + 1) ((C * (P_max : ℝ) ^ 2) ^ (1 + ε) + 1)
    have hKε_pos : 0 < Kε := lt_of_lt_of_le (by positivity : (0 : ℝ) < (M : ℝ) + 1) (le_max_left _ _)
    refine ⟨Kε, hKε_pos, fun a b c ha hb hab hcop ↦ ?_⟩
    have hrad_ge1 : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) := Nat.one_le_cast.mpr (radical_pos_me3 _)
    have hrad_pow_ge1 : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) :=
      Real.one_le_rpow hrad_ge1 (by linarith)
    by_cases hcM : c ≤ M
    · calc (c : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hcM
        _ < (M : ℝ) + 1 := by linarith
        _ ≤ Kε := le_max_left _ _
        _ ≤ Kε * (radical (a * b * c) : ℝ) ^ (1 + ε) := le_mul_of_one_le_right hKε_pos.le hrad_pow_ge1
    · -- `M < c`: pick `p ∈ S` avoiding Family 2 (≤ `4 * M ^ 2` bad primes)!
      set x₀ : ℚ := (a : ℚ) / (c : ℚ)
      let bad : Finset ℕ := S.filter fun p ↦
        ∃ (s₁ s₀ : Bool) (u v : ℕ), 1 ≤ u ∧ u ≤ M ∧ 1 ≤ v ∧ v ≤ M ∧
          minimalCoordOrComplement ((1 : ℚ) / (p : ℚ)) s₁ ^ u =
            minimalCoordOrComplement x₀ s₀ ^ v
      have hbad_card : bad.card ≤ 4 * M ^ 2 := by
        let T := (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
          ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)))
        have hT_card : T.card = 4 * M ^ 2 := by
          simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc,
            Nat.add_sub_cancel]; ring
        classical
        have hex : ∀ p ∈ bad, ∃ t ∈ T,
            minimalCoordOrComplement ((1 : ℚ) / (p : ℚ)) t.1 ^ t.2.2.1 =
              minimalCoordOrComplement x₀ t.2.1 ^ t.2.2.2 := fun p hp ↦ by
          obtain ⟨_, s₁, s₀, u, v, hu1, huM, hv1, hvM, heq⟩ := Finset.mem_filter.mp hp
          refine ⟨(s₁, s₀, u, v), ?_, heq⟩
          simp only [T, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
          exact ⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩
        choose f hf_mem hf_eq using hex
        rw [← hT_card]
        exact Finset.card_le_card_of_injOn (fun p ↦ if h : p ∈ bad then f p h else (false, false, 1, 1))
          (fun p hp ↦ by
            have hp' : p ∈ bad := Finset.mem_coe.mp hp
            simp only [hp', ↓reduceDIte]
            exact Finset.mem_coe.mpr (hf_mem p hp'))
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            have hp₁' : p₁ ∈ bad := Finset.mem_coe.mp hp₁
            have hp₂' : p₂ ∈ bad := Finset.mem_coe.mp hp₂
            simp only [hp₁', hp₂', ↓reduceDIte] at h
            have h1 := hf_eq p₁ hp₁'; have h2 := hf_eq p₂ hp₂'; rw [h] at h1
            have hm := hf_mem p₂ hp₂'
            simp only [T, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hm
            exact prime_coord_pow_inj_me3 (hS_mem p₁ (Finset.mem_filter.mp hp₁').1).1
              (hS_mem p₂ (Finset.mem_filter.mp hp₂').1).1 hm.1.1 _ (h1.trans h2.symm))
      have hex_good : ∃ p ∈ S, p ∉ bad := by
        obtain ⟨p, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : bad.card < S.card)
        exact ⟨p, hp.1, hp.2⟩
      obtain ⟨p, hpS, hp_nb⟩ := hex_good
      have hp_p : p.Prime := (hS_mem p hpS).1
      have hp_gtM : M < p := lt_of_le_of_lt (le_max_left M 2) (hS_mem p hpS).2
      have hp_gt2 : 2 < p := lt_of_le_of_lt (le_max_right M 2) (hS_mem p hpS).2
      let a2 : Fin 2 → ℕ := ![a, 1]
      let b2 : Fin 2 → ℕ := ![b, p - 1]
      let c2 : Fin 2 → ℕ := ![c, p]
      have hx2_eq : (fun i : Fin 2 ↦ (a2 i : ℚ) / (c2 i : ℚ)) = ![x₀, (1 : ℚ) / (p : ℚ)] := by
        funext i; fin_cases i <;> simp [a2, c2, x₀]
      have hcop_ac : Nat.Coprime a c := by rw [← hab]; exact Nat.coprime_self_add_right.mpr hcop
      have hx0_den : x₀.den = c := rat_div_den_of_coprime_me3 (by omega) hcop_ac
      have hnotEx2 : ¬ IsMinimalExceptional2 M (fun i : Fin 2 ↦ (a2 i : ℚ) / (c2 i : ℚ)) := by
        rw [hx2_eq]
        rintro (⟨i, hi⟩ | ⟨i, j, si, sj, u, v, hij, hu1, huM, hv1, hvM, heq⟩ |
          ⟨i, j, si, sj, u, v, t, hij, hu2, huM, hv2, hvM, ht0, hti, htj⟩ |
          ⟨i, j, si, sj, t, hij, ht0, hti, htj⟩)
        · fin_cases i
          · change x₀.den ≤ M at hi; rw [hx0_den] at hi; omega
          · change ((1 : ℚ) / (p : ℚ)).den ≤ M at hi
            have hden : ((1 : ℚ) / (p : ℚ)).den = p := by
              simpa only [Nat.cast_one] using rat_div_den_of_coprime_me3 hp_p.pos (Nat.coprime_one_left p)
            rw [hden] at hi; omega
        · fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hp_nb (Finset.mem_filter.mpr ⟨hpS, sj, si, v, u, hv1, hvM, hu1, huM, heq.symm⟩)
          · exact hp_nb (Finset.mem_filter.mpr ⟨hpS, si, sj, u, v, hu1, huM, hv1, hvM, heq⟩)
          · exact absurd rfl hij
        · fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · have hne0 : ∑ s ∈ Finset.range u, t ^ s ≠ 0 := by
              intro h0; rw [h0, zero_pow (by omega), div_zero] at htj
              change minimalCoordOrComplement ((1 : ℚ) / (p : ℚ)) sj = 0 at htj
              have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_p.pos
              cases sj <;> dsimp only [minimalCoordOrComplement] at htj
              · simp only [Bool.false_eq_true, ↓reduceIte] at htj; exact absurd htj (by positivity)
              · simp only [↓reduceIte] at htj
                have : (1 : ℚ) / (p : ℚ) < 1 := (div_lt_one hp_pos).mpr (Nat.one_lt_cast.mpr hp_p.one_lt)
                linarith
            exact rat_inv_pow_ne_prime_coord_me3 hp_p hv2 sj _ hne0 htj
          · exact rat_inv_pow_ne_prime_coord_me3 hp_p hu2 si t ht0 hti
          · exact absurd rfl hij
        · fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · have hne0 : t ^ 2 - t + 1 ≠ 0 := by
              have : (0 : ℚ) < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (2 * t - 1)]
              exact this.ne'
            exact rat_inv_pow_ne_prime_coord_me3 hp_p (by decide) sj _ hne0 htj
          · exact rat_inv_pow_ne_prime_coord_me3 hp_p (by decide) si t ht0 hti
          · exact absurd rfl hij
      have h2_bound := h2 a2 b2 c2
        (fun i ↦ match i with | 0 => ha | 1 => Nat.one_pos)
        (fun i ↦ match i with | 0 => hb | 1 => by change 0 < p - 1; omega)
        (fun i ↦ match i with | 0 => hab | 1 => by change 1 + (p - 1) = p; omega)
        (fun i ↦ match i with | 0 => hcop | 1 => Nat.coprime_one_left _)
        hnotEx2
      have hprod_c : (∏ i : Fin 2, (c2 i : ℝ)) = (c : ℝ) * (p : ℝ) := by rw [Fin.prod_univ_two]; simp [c2]
      have hprod_abc : (∏ i : Fin 2, a2 i * b2 i * c2 i) = (a * b * c) * (1 * (p - 1) * p) := by
        rw [Fin.prod_univ_two]; simp [a2, b2, c2]
      have hrad_le : radical ((a * b * c) * (1 * (p - 1) * p)) ≤ radical (a * b * c) * P_max ^ 2 := by
        have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) (by omega)
        have hp_le : p ≤ P_max := le_trans (Finset.le_sup (f := id) hpS) (Nat.le_succ _)
        have h1 : radical ((a * b * c) * (1 * (p - 1) * p)) ≤ radical (a * b * c) * ((p - 1) * p) := by
          refine radical_le_of_prime_dvd_me3
            (Nat.mul_pos (radical_pos_me3 _) (Nat.mul_pos (by omega) hp_p.pos)) fun r hr hd ↦ ?_
          rcases hr.dvd_mul.mp hd with hL | hR
          · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hr, hL, habc_pos.ne'⟩)) _
          · rw [one_mul] at hR; exact dvd_mul_of_dvd_right hR _
        exact le_trans h1 (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul (le_trans (Nat.sub_le p 1) hp_le) hp_le))
      rw [hprod_c, hprod_abc, Real.mul_rpow (Nat.cast_nonneg c) (Nat.cast_nonneg p)] at h2_bound
      have hp_rge1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 - η) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hp_p.one_le) h1mη_pos.le
      have hc_1mη : (c : ℝ) ^ (1 - η) ≤ (C * (P_max : ℝ) ^ 2) * (radical (a * b * c) : ℝ) := by
        have hrad_r : (radical ((a * b * c) * (1 * (p - 1) * p)) : ℝ) ≤
            (radical (a * b * c) : ℝ) * (P_max : ℝ) ^ 2 := by exact_mod_cast hrad_le
        calc (c : ℝ) ^ (1 - η) ≤ (c : ℝ) ^ (1 - η) * (p : ℝ) ^ (1 - η) :=
              le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg c) _) hp_rge1
          _ ≤ C * (radical ((a * b * c) * (1 * (p - 1) * p)) : ℝ) := h2_bound
          _ ≤ C * ((radical (a * b * c) : ℝ) * (P_max : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hrad_r hC_pos.le
          _ = (C * (P_max : ℝ) ^ 2) * (radical (a * b * c) : ℝ) := by ring
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg c) _) hc_1mη (by linarith : 0 ≤ 1 + ε)
      rw [← Real.rpow_mul (Nat.cast_nonneg c), ← hinv_eq,
        mul_one_div_cancel h1mη_pos.ne', Real.rpow_one, hinv_eq,
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at hrpow
      calc (c : ℝ) ≤ (C * (P_max : ℝ) ^ 2) ^ (1 + ε) * (radical (a * b * c) : ℝ) ^ (1 + ε) := hrpow
        _ < ((C * (P_max : ℝ) ^ 2) ^ (1 + ε) + 1) * (radical (a * b * c) : ℝ) ^ (1 + ε) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ ≤ Kε * (radical (a * b * c) : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hex_K ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [hε, ↓reduceDIte]
  exact (hex_K ε hε).choose_spec

/-- Helper: derives the integer-power `2 N` master inequality on `mixedEq2EvalPoint` directly from
`MinimalJointRadicalException3Stmt` at `η = 1 / N` (or any smaller `η ≤ 1 / N`). -/
private theorem mixedEq2_jrb_pow2N_of_minimal_me3
    {M N : ℕ} {C η : ℝ} (hN : 2 ≤ N) (hC_pos : 0 < C) (hη_le : η ≤ 1 / (N : ℝ))
    (hbound : ∀ (a b c : Fin 3 → ℕ),
      (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
      (∀ i, Nat.Coprime (a i) (b i)) →
      ¬ IsMinimalExceptional3 M (fun i ↦ (a i : ℚ) / (c i : ℚ)) →
      (∏ i : Fin 3, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin 3, a i * b i * c i) : ℝ))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (q : Fin 3 → ℕ) (i₀ : Fin 3) (hα1 : P.α = 1) (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))))
    (hnotEx : ¬ IsMinimalExceptional3 M (mixedEq2EvalPoint P q i₀)) :
    let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
    let q₀ : ℕ := q i₀
    let g : ℕ := eulerGeneratorCofactor P q₀
    let R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
    let P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
    (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e i₀ + 1)) * P_rest ^ (2 * N - 2) <
      C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * e i₀ + 6)) := by
  classical
  intro e q₀ g R' P_rest
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_me3 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_me3 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_index_me3 hodd P (hq_d i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e i₀) := hstruct.2.2.2.2.2.2.2.1
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀ : ℕ := q₀ ^ (2 * e i₀ + 1)
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  set G : ℕ := Nat.gcd A₀ B₀
  set A₀' : ℕ := A₀ / G
  set B₀' : ℕ := B₀ / G
  set C₀' : ℕ := C₀ / G
  have hred := mixedEq2_reduced_coord_properties hodd hperf P hα1 (hq_m i₀) hp_dvd
  have hA'_pos : 0 < A₀' := hred.1.1
  have hB'_pos : 0 < B₀' := hred.1.2.1
  have hsum' : A₀' + B₀' = C₀' := hred.1.2.2.2
  have hcop' : Nat.Coprime A₀' B₀' := hred.2.1.1
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀ hstruct.2.2.2.2.2.2.2.2.1
  have hA_eq : G * A₀' = A₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left A₀ B₀)
  have hB_eq : G * B₀' = B₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right A₀ B₀)
  have hC_eq : G * C₀' = C₀ := Nat.mul_div_cancel' (by
    have hsum0 : A₀ + B₀ = C₀ := hstruct.2.2.2.2.2.2.2.2.2.1
    rw [← hsum0]; exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  -- Build the `Fin 3` triple `(a, b, c)` representing `mixedEq2EvalPoint P q i₀`.
  let a : Fin 3 → ℕ := fun i ↦ if i = i₀ then A₀' else 1
  let b : Fin 3 → ℕ := fun i ↦ if i = i₀ then B₀' else q i ^ (2 * e i + 1) - 1
  let c : Fin 3 → ℕ := fun i ↦ if i = i₀ then C₀' else q i ^ (2 * e i + 1)
  have hpt_eq : (fun i : Fin 3 ↦ (a i : ℚ) / (c i : ℚ)) = mixedEq2EvalPoint P q i₀ := by
    funext i; dsimp only [a, c, mixedEq2EvalPoint]
    split_ifs with hi
    · change (A₀' : ℚ) / (C₀' : ℚ) = (A₀ : ℚ) / (C₀ : ℚ)
      rw [← hA_eq, ← hC_eq, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hG_pos.ne')]
    · simp only [Nat.cast_one, Nat.cast_pow, e]
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by dsimp only [a]; split_ifs <;> [exact hA'_pos; exact Nat.one_pos]
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by
    dsimp only [b]; split_ifs
    · exact hB'_pos
    · have : 2 ≤ q i ^ (2 * e i + 1) := le_trans (hq_p i).two_le (Nat.le_self_pow (by omega) _)
      omega
  have hab : ∀ i, a i + b i = c i := fun i ↦ by
    dsimp only [a, b, c]; split_ifs
    · exact hsum'
    · have : 1 ≤ q i ^ (2 * e i + 1) := pow_pos (hq_p i).pos _; omega
  have hcop : ∀ i, Nat.Coprime (a i) (b i) := fun i ↦ by
    dsimp only [a, b]; split_ifs <;> [exact hcop'; exact Nat.coprime_one_left _]
  have hJ := hbound a b c ha_pos hb_pos hab hcop (by rwa [hpt_eq])
  -- Since `∏ c ≥ 1` and `1 - 1 / N ≤ 1 - η`, upgrade to exponent `1 - 1 / N`.
  have hprod_c_ge1 : (1 : ℝ) ≤ ∏ i : Fin 3, (c i : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.mpr (Nat.succ_le_of_lt
      (Finset.prod_pos fun i _ ↦ by have := ha_pos i; have := hab i; omega))
  have hJ_N : (∏ i : Fin 3, (c i : ℝ)) ^ (1 - 1 / (N : ℝ)) ≤
      C * (radical (∏ i : Fin 3, a i * b i * c i) : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hprod_c_ge1 (by linarith)) hJ
  -- Bound `radical (∏ a * b * c) ≤ A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v`!
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hR_bound' : radical (∏ i : Fin 3, a i * b i * c i) ≤ A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v := by
    set Q_sub : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j - 1)
    have hQ_pos : 0 < Q_sub := Finset.prod_pos fun j _ ↦ by have := (hq_p j).two_le; omega
    have hQ_le_R' : Q_sub ≤ R' :=
      Finset.prod_le_prod fun j _ ↦ Nat.sub_le (q j) 1
    have hM_pos : 0 < A₀' * (q₀ - 1) * q₀ * R' * Q_sub * P.v :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA'_pos (by omega))
        hq₀_p.pos) hR'_pos) hQ_pos) P.hv_pos
    have hR'_mul : R' * q₀ = ∏ i : Fin 3, q i := by
      dsimp only [R', q₀]; rw [mul_comm, Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)]
    have hindex_dvd : ∀ r : ℕ, r.Prime → r ∣ P.index → r ∣ q₀ * R' := fun r hr hd ↦ by
      have hr_mem : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hd, (index_pos_me3 P).ne'⟩
      rw [← hq_img] at hr_mem
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr_mem
      rw [mul_comm, hR'_mul]; exact Finset.dvd_prod_of_mem q (Finset.mem_univ j)
    have hlift_qR : ∀ {r : ℕ}, r ∣ q₀ * R' → r ∣ A₀' * (q₀ - 1) * q₀ * R' * Q_sub * P.v := fun h ↦
      dvd_trans h ⟨A₀' * (q₀ - 1) * Q_sub * P.v, by ring⟩
    have hrad1 : radical (∏ i : Fin 3, a i * b i * c i) ≤ A₀' * (q₀ - 1) * q₀ * R' * Q_sub * P.v := by
      refine radical_le_of_prime_dvd_me3 hM_pos fun r hr hd ↦ ?_
      obtain ⟨i, _, hi_dvd⟩ := (prime_dvd_prod_iff_me3 Finset.univ _ hr).mp hd
      by_cases hi0 : i = i₀
      · rw [hi0] at hi_dvd; dsimp only [a, b, c] at hi_dvd; simp only [↓reduceIte] at hi_dvd
        rcases hr.dvd_mul.mp hi_dvd with hab' | hc'
        · rcases hr.dvd_mul.mp hab' with ha' | hb'
          · exact dvd_trans ha' ⟨(q₀ - 1) * q₀ * R' * Q_sub * P.v, by ring⟩
          · have hrb : r ∣ B₀ := dvd_trans hb' ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
            exact hlift_qR (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hrb) R')
        · have hrc : r ∣ C₀ := dvd_trans hc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
          dsimp only [C₀] at hrc
          rcases hr.dvd_mul.mp hrc with h1 | hv2
          · rcases hr.dvd_mul.mp h1 with h2 | hs
            · rcases hr.dvd_mul.mp h2 with h3 | hqm1
              · rcases hr.dvd_mul.mp h3 with hr2 | hrg
                · have h2_dvd : 2 ∣ q₀ - 1 := by
                    have ho := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors (hq_d i₀))
                    rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
                  exact dvd_trans (dvd_trans hr2 h2_dvd) ⟨A₀' * q₀ * R' * Q_sub * P.v, by ring⟩
                · exact hlift_qR (hindex_dvd r hr (dvd_trans hrg hstruct.2.2.2.2.2.1))
              · exact dvd_trans hqm1 ⟨A₀' * q₀ * R' * Q_sub * P.v, by ring⟩
            · exact hlift_qR (hindex_dvd r hr (dvd_trans hs ⟨P.u ^ 2, rfl⟩))
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
      · dsimp only [a, b, c] at hi_dvd; simp only [hi0, ↓reduceIte, one_mul] at hi_dvd
        have hqi_er : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
        rcases hr.dvd_mul.mp hi_dvd with hbm | hcm
        · have hsub_eq : q i ^ (2 * e i + 1) - 1 = (q i - 1) * σ 1 (q i ^ (2 * e i)) := by
            have := one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i); omega
          rw [hsub_eq] at hbm
          rcases hr.dvd_mul.mp hbm with hqm1 | hrσ
          · exact dvd_trans (dvd_trans hqm1 (Finset.dvd_prod_of_mem (fun j ↦ q j - 1) hqi_er))
              ⟨A₀' * (q₀ - 1) * q₀ * R' * P.v, by ring⟩
          · exact hlift_qR (hindex_dvd r hr
              (dvd_trans hrσ (sigma_other_dvd_index_me3 hodd hperf P hα1 (hq_m i₀) hp_dvd (hq_m i)
                (fun h ↦ hi0 (hq_inj h)))))
        · exact hlift_qR (dvd_mul_of_dvd_right (dvd_trans (hr.dvd_of_dvd_pow hcm)
            (Finset.dvd_prod_of_mem q hqi_er)) q₀)
    calc radical (∏ i : Fin 3, a i * b i * c i) ≤ A₀' * (q₀ - 1) * q₀ * R' * Q_sub * P.v := hrad1
      _ ≤ A₀' * (q₀ - 1) * q₀ * R' * R' * P.v :=
          Nat.mul_le_mul_right P.v (Nat.mul_le_mul_left _ hQ_le_R')
      _ = A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v := by ring
  -- Now raise `hJ_N` to power `2 * N` and combine with `G ^ 2 * (A₀' (q₀-1) q₀ R'^2 P.v)^2 < g * R'^4 * q₀^(2e₀+6)`!
  have hprod_c_eq : (∏ i : Fin 3, (c i : ℝ)) = (C₀' : ℝ) * P_rest := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (c i : ℝ)) (Finset.mem_univ i₀)]
    have hc0 : (c i₀ : ℝ) = (C₀' : ℝ) := by simp [c]
    have hrest : ∏ j ∈ Finset.univ.erase i₀, (c j : ℝ) = P_rest := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      dsimp only [c]; simp only [hne, ↓reduceIte, Nat.cast_pow]
    rw [hc0, hrest]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow2N : ((C₀' : ℝ) * P_rest) ^ (2 * N - 2) ≤
      C ^ (2 * N) * ((A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v : ℕ) : ℝ) ^ (2 * N) := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hJ_N (2 * N)
    rw [← Real.rpow_natCast _ (2 * N), ← Real.rpow_mul (by positivity),
      show (1 - 1 / (N : ℝ)) * ((2 * N : ℕ) : ℝ) = ((2 * N - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; field_simp,
      Real.rpow_natCast, hprod_c_eq] at h1
    have hR_r : (radical (∏ i : Fin 3, a i * b i * c i) : ℝ) ≤
        ((A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v : ℕ) : ℝ) := by exact_mod_cast hR_bound'
    calc ((C₀' : ℝ) * P_rest) ^ (2 * N - 2)
        ≤ (C * (radical (∏ i : Fin 3, a i * b i * c i) : ℝ)) ^ (2 * N) := h1
      _ = C ^ (2 * N) * (radical (∏ i : Fin 3, a i * b i * c i) : ℝ) ^ (2 * N) := mul_pow _ _ _
      _ ≤ C ^ (2 * N) * ((A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v : ℕ) : ℝ) ^ (2 * N) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_r (2 * N)) (by positivity)
  have hGR_sq : G ^ 2 * (A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v) ^ 2 <
      g * R' ^ 4 * q₀ ^ (2 * e i₀ + 6) := by
    have hA₀_lt : A₀ < g * (q₀ - 1) := by
      have : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega); dsimp only [A₀]; omega
    have hC0_lt_2B0 : C₀ < 2 * B₀ := by
      have h1 : A₀ < B₀ := by
        have h1a : g * (q₀ - 1) < g * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
        have h1b : g * q₀ < q₀ ^ (2 * e i₀ + 1) := by
          rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right (by omega : g < q₀ ^ (2 * e i₀)) hq₀_p.pos
        dsimp only [A₀, B₀]; omega
      have hsum0 := hstruct.2.2.2.2.2.2.2.2.2.1; change A₀ + B₀ = C₀ at hsum0; omega
    have hgv2_lt : g * (q₀ - 1) * P.v ^ 2 < q₀ ^ (2 * e i₀ + 1) := by
      have h1 : g * (q₀ - 1) * P.v ^ 2 ≤ g * (q₀ - 1) * P.s * P.v ^ 2 := by
        calc g * (q₀ - 1) * P.v ^ 2 = g * (q₀ - 1) * 1 * P.v ^ 2 := by ring
          _ ≤ g * (q₀ - 1) * P.s * P.v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ P.hs_pos)
      have hC0_eq : C₀ = 2 * (g * (q₀ - 1) * P.s * P.v ^ 2) := by dsimp only [C₀]; ring
      dsimp only [B₀] at hC0_lt_2B0; omega
    have hGA_sq : G ^ 2 * A₀' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
      rw [show G ^ 2 * A₀' ^ 2 = (G * A₀') ^ 2 by ring, hA_eq, ← mul_pow]
      exact Nat.pow_lt_pow_left hA₀_lt (by decide)
    have hqm1_pos : 0 < q₀ - 1 := by omega
    have hq₀_pos : 0 < q₀ := hq₀_p.pos
    calc G ^ 2 * (A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v) ^ 2
        = (G ^ 2 * A₀' ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * P.v ^ 2 := by ring
      _ < (g ^ 2 * (q₀ - 1) ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * P.v ^ 2 := by
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos P.hv_pos 2)
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 2)
          exact Nat.mul_lt_mul_of_pos_right hGA_sq (pow_pos hqm1_pos 2)
      _ = g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * (g * (q₀ - 1) * P.v ^ 2) := by ring
      _ < g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * q₀ ^ (2 * e i₀ + 1) :=
          Nat.mul_lt_mul_of_pos_left hgv2_lt (by positivity)
      _ < g * q₀ ^ 3 * q₀ ^ 2 * R' ^ 4 * q₀ ^ (2 * e i₀ + 1) := by
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos _)
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 2)
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega : q₀ - 1 < q₀) (by decide)) hg_pos
      _ = g * R' ^ 4 * (q₀ ^ 5 * q₀ ^ (2 * e i₀ + 1)) := by ring
      _ = g * R' ^ 4 * q₀ ^ (2 * e i₀ + 6) := by rw [← pow_add, show 5 + (2 * e i₀ + 1) = 2 * e i₀ + 6 by omega]
  have hq0_lt_GC : q₀ ^ (2 * e i₀ + 1) < G * C₀' := by
    have : B₀' < C₀' := by omega
    calc q₀ ^ (2 * e i₀ + 1) = G * B₀' := hB_eq.symm
      _ < G * C₀' := Nat.mul_lt_mul_of_pos_left this hG_pos
  have hq0_r : (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e i₀ + 1)) < ((G : ℝ) * (C₀' : ℝ)) ^ (2 * N - 2) := by
    have h := pow_lt_pow_left₀ (by exact_mod_cast hq0_lt_GC : ((q₀ ^ (2 * e i₀ + 1) : ℕ) : ℝ) < (G : ℝ) * (C₀' : ℝ))
      (Nat.cast_nonneg _) (by omega : 2 * N - 2 ≠ 0)
    simpa only [Nat.cast_pow, ← pow_mul, mul_comm (2 * e i₀ + 1)] using h
  have hG_le : (G : ℝ) ^ (2 * N - 2) ≤ (G : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by omega)
  have hGR_r : ((G : ℝ) ^ 2 * ((A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v : ℕ) : ℝ) ^ 2) ^ N <
      ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e i₀ + 6)) ^ N :=
    pow_lt_pow_left₀ (by exact_mod_cast hGR_sq) (by positivity) (by omega)
  have hPrest_pos : 0 < P_rest := Finset.prod_pos fun j _ ↦ pow_pos (Nat.cast_pos.mpr (hq_p j).pos) _
  calc (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e i₀ + 1)) * P_rest ^ (2 * N - 2)
      < ((G : ℝ) * (C₀' : ℝ)) ^ (2 * N - 2) * P_rest ^ (2 * N - 2) :=
        mul_lt_mul_of_pos_right hq0_r (pow_pos hPrest_pos _)
    _ = (G : ℝ) ^ (2 * N - 2) * ((C₀' : ℝ) * P_rest) ^ (2 * N - 2) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (G : ℝ) ^ (2 * N) * (C ^ (2 * N) * ((A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v : ℕ) : ℝ) ^ (2 * N)) :=
        mul_le_mul hG_le hpow2N (by positivity) (by positivity)
    _ = C ^ (2 * N) * ((G : ℝ) ^ 2 * ((A₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v : ℕ) : ℝ) ^ 2) ^ N := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ < C ^ (2 * N) * ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e i₀ + 6)) ^ N :=
        mul_lt_mul_of_pos_left hGR_r (by positivity)
    _ = C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * e i₀ + 6)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * e i₀ + 6) N]; ring

/-- Helper for `e0_two_omega_three_caseA_fin3_engine`: bounds `G^2 * (r^e_r * R_A)^2` cleanly in a
separate theorem to keep heartbeat usage low. -/
private theorem e0_two_caseA_fin3_rad_sq_me3
    {n q_a q_b q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_b0 : q_b ≠ q₀)
    (hpf_d : P.index.primeFactors = {q_a, q_b, q₀})
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 2)
    (hr_m : r ∈ P.m.primeFactors) (hr_nd : r ∉ P.index.primeFactors) :
    let g := eulerGeneratorCofactor P q₀
    let A₀ := g * (q₀ - 1) - 1
    let B₀ := q₀ ^ 5
    let C₀ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
    let G := Nat.gcd A₀ B₀
    let X_b := q_b ^ (2 * P.m.factorization q_b + 1)
    let X_r := r ^ (2 * P.m.factorization r + 1)
    let a : Fin 3 → ℕ := ![A₀ / G, 1, 1]
    let b : Fin 3 → ℕ := ![B₀ / G, X_b - 1, X_r - 1]
    let c : Fin 3 → ℕ := ![C₀ / G, X_b, X_r]
    G ^ 2 * (r ^ P.m.factorization r * radical (∏ i : Fin 3, a i * b i * c i)) ^ 2 <
      g * q_a ^ 2 * q_b ^ 4 * r ^ 4 * q₀ ^ 10 := by
  intro g A₀ B₀ C₀ G X_b X_r a b c
  have hqa_d : q_a ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hqb_d : q_b ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq0_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_me3 hodd P hα1 hq₀_m hp_dvd
  have hqa_p : q_a.Prime := Nat.prime_of_mem_primeFactors hqa_d
  have hqb_p : q_b.Prime := Nat.prime_of_mem_primeFactors hqb_d
  have hq0_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq0_d
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hq0_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_index_me3 hodd P hq0_d
  obtain ⟨hqb_m, _⟩ := prime_mem_m_of_mem_index_me3 P hqb_d
  set e_r : ℕ := P.m.factorization r
  set A₀' : ℕ := A₀ / G
  set B₀' : ℕ := B₀ / G
  set C₀' : ℕ := C₀ / G
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have h3g_lt : 3 * g < q₀ ^ 4 := by have h := hstruct.2.2.2.2.2.2.2.1; rwa [he0] at h
  have hred := mixedEq2_reduced_coord_properties hodd hperf P hα1 hq₀_m hp_dvd
  rw [he0] at hred
  have hA'_pos : 0 < A₀' := hred.1.1
  have hA_eq : G * A₀' = A₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left A₀ B₀)
  have hB_eq : G * B₀' = B₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right A₀ B₀)
  have hC_eq : G * C₀' = C₀ := Nat.mul_div_cancel' (by
    have h := hstruct.2.2.2.2.2.2.2.2.2.1; rw [he0] at h
    have hsum0 : A₀ + B₀ = C₀ := h
    rw [← hsum0]; exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hr_v_eq : P.v.factorization r = e_r := by
    have hndvd_d : ¬ r ∣ P.index := fun hd ↦ hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p, hd, (index_pos_me3 P).ne'⟩)
    have hs0 : P.s.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hs ↦ hndvd_d (dvd_trans hs (dvd_mul_right _ _))
    have hu0 : P.u.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hu ↦ hndvd_d (dvd_trans (dvd_pow hu (by decide)) (dvd_mul_left _ _))
    have hm_f : e_r = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
      dsimp only [e_r, OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply]
    omega
  have hr_pow_dvd_v : r ^ e_r ∣ P.v := (hr_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr hr_v_eq.ge
  set v_rem : ℕ := P.v / r ^ e_r
  have hv_split : r ^ e_r * v_rem = P.v := Nat.mul_div_cancel' hr_pow_dvd_v
  have hv_rem_pos : 0 < v_rem := Nat.div_pos (Nat.le_of_dvd P.hv_pos hr_pow_dvd_v) (pow_pos hr_p.pos e_r)
  set R_A : ℕ := radical (∏ i : Fin 3, a i * b i * c i)
  have hR_mul_le : r ^ e_r * R_A ≤ A₀' * (q₀ - 1) * q₀ * q_a * q_b ^ 2 * r ^ 2 * P.v := by
    have hM_pos : 0 < A₀' * (q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * r * (r - 1) * v_rem :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos hA'_pos (by omega)) hq0_p.pos) hqa_p.pos) hqb_p.pos) (by have := hqb_p.two_le; omega))
        hr_p.pos) (by have := hr_p.two_le; omega)) hv_rem_pos
    have hdvd_d : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ P.index → ℓ ∣ q_a * q_b * q₀ := fun ℓ hℓ hd ↦ by
      have hm : ℓ ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hd, (index_pos_me3 P).ne'⟩
      rw [hpf_d] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    have hlift_d : ∀ {ℓ : ℕ}, ℓ ∣ q_a * q_b * q₀ →
        ℓ ∣ A₀' * (q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * r * (r - 1) * v_rem := fun h ↦
      dvd_trans h ⟨A₀' * (q₀ - 1) * (q_b - 1) * r * (r - 1) * v_rem, by ring⟩
    have hR_le : R_A ≤ A₀' * (q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * r * (r - 1) * v_rem := by
      refine radical_le_of_prime_dvd_me3 hM_pos fun ℓ hℓ hd ↦ ?_
      obtain ⟨i, _, hi_dvd⟩ := (prime_dvd_prod_iff_me3 Finset.univ _ hℓ).mp hd
      fin_cases i
      · change ℓ ∣ A₀' * B₀' * C₀' at hi_dvd
        rcases hℓ.dvd_mul.mp hi_dvd with hab' | hc'
        · rcases hℓ.dvd_mul.mp hab' with ha' | hb'
          · exact dvd_trans ha' ⟨(q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * r * (r - 1) * v_rem, by ring⟩
          · have hrb : ℓ ∣ B₀ := dvd_trans hb' ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
            exact hlift_d (dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow hrb) _)
        · have hrc : ℓ ∣ C₀ := dvd_trans hc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
          dsimp only [C₀] at hrc
          rcases hℓ.dvd_mul.mp hrc with h1 | hv2
          · rcases hℓ.dvd_mul.mp h1 with h2 | hs
            · rcases hℓ.dvd_mul.mp h2 with h3 | hqm1
              · rcases hℓ.dvd_mul.mp h3 with h2' | hrg
                · have h2_dvd : 2 ∣ q₀ - 1 := by
                    have ho := odd_of_dvd_odd_me3 (index_odd_me3 hodd P) (Nat.dvd_of_mem_primeFactors hq0_d)
                    rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
                  exact dvd_trans (dvd_trans h2' h2_dvd) ⟨A₀' * q₀ * q_a * q_b * (q_b - 1) * r * (r - 1) * v_rem, by ring⟩
                · exact hlift_d (hdvd_d ℓ hℓ (dvd_trans hrg hstruct.2.2.2.2.2.1))
              · exact dvd_trans hqm1 ⟨A₀' * q₀ * q_a * q_b * (q_b - 1) * r * (r - 1) * v_rem, by ring⟩
            · exact hlift_d (hdvd_d ℓ hℓ (dvd_trans hs ⟨P.u ^ 2, rfl⟩))
          · have hℓv : ℓ ∣ P.v := hℓ.dvd_of_dvd_pow hv2
            rw [← hv_split] at hℓv
            rcases hℓ.dvd_mul.mp hℓv with hrr | hvr
            · exact dvd_trans (hℓ.dvd_of_dvd_pow hrr) ⟨A₀' * (q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * (r - 1) * v_rem, by ring⟩
            · exact dvd_mul_of_dvd_right hvr _
      · change ℓ ∣ 1 * (X_b - 1) * X_b at hi_dvd; rw [one_mul] at hi_dvd
        rcases hℓ.dvd_mul.mp hi_dvd with hbm | hcm
        · have hsub : X_b - 1 = (q_b - 1) * σ 1 (q_b ^ (2 * P.m.factorization q_b)) := by
            have := one_add_pred_mul_sigma_one_prime_pow hqb_p (2 * P.m.factorization q_b); dsimp only [X_b]; omega
          rw [hsub] at hbm
          rcases hℓ.dvd_mul.mp hbm with hqm1 | hrσ
          · exact dvd_trans hqm1 ⟨A₀' * (q₀ - 1) * q₀ * q_a * q_b * r * (r - 1) * v_rem, by ring⟩
          · exact hlift_d (hdvd_d ℓ hℓ (dvd_trans hrσ
              (sigma_other_dvd_index_me3 hodd hperf P hα1 hq₀_m hp_dvd hqb_m hq_b0)))
        · exact hlift_d (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow hcm) q_a) q₀)
      · change ℓ ∣ 1 * (X_r - 1) * X_r at hi_dvd; rw [one_mul] at hi_dvd
        rcases hℓ.dvd_mul.mp hi_dvd with hbm | hcm
        · have hsub : X_r - 1 = (r - 1) * σ 1 (r ^ (2 * e_r)) := by
            have := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * e_r)
            change r ^ (2 * e_r + 1) - 1 = (r - 1) * σ 1 (r ^ (2 * e_r)); omega
          rw [hsub] at hbm
          rcases hℓ.dvd_mul.mp hbm with hrm1 | hrσ
          · exact dvd_trans hrm1 ⟨A₀' * (q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * r * v_rem, by ring⟩
          · have hr_ne0 : r ≠ q₀ := fun h ↦ hr_nd (h ▸ hq0_d)
            exact hlift_d (hdvd_d ℓ hℓ (dvd_trans hrσ
              (sigma_other_dvd_index_me3 hodd hperf P hα1 hq₀_m hp_dvd hr_m hr_ne0)))
        · exact dvd_trans (hℓ.dvd_of_dvd_pow hcm)
            ⟨A₀' * (q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * (r - 1) * v_rem, by ring⟩
    calc r ^ e_r * R_A ≤ r ^ e_r * (A₀' * (q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * r * (r - 1) * v_rem) :=
          Nat.mul_le_mul_left _ hR_le
      _ = A₀' * (q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * r * (r - 1) * (r ^ e_r * v_rem) := by ring
      _ = A₀' * (q₀ - 1) * q₀ * q_a * q_b * (q_b - 1) * r * (r - 1) * P.v := by rw [hv_split]
      _ ≤ A₀' * (q₀ - 1) * q₀ * q_a * q_b * q_b * r * r * P.v := by
          refine Nat.mul_le_mul_right P.v (Nat.mul_le_mul ?_ (Nat.sub_le r 1))
          refine Nat.mul_le_mul_right r (Nat.mul_le_mul_left _ (Nat.sub_le q_b 1))
      _ = A₀' * (q₀ - 1) * q₀ * q_a * q_b ^ 2 * r ^ 2 * P.v := by ring
  have hA₀_lt : A₀ < g * (q₀ - 1) := by
    have : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega); dsimp only [A₀]; omega
  have hC0_lt_2B0 : C₀ < 2 * B₀ := by
    have h1 : A₀ < B₀ := by
      have h1a : g * (q₀ - 1) < g * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
      have h1b : g * q₀ < q₀ ^ 5 := by
        rw [show q₀ ^ 5 = q₀ ^ 4 * q₀ by ring]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq0_p.pos
      dsimp only [A₀, B₀]; omega
    have h := hstruct.2.2.2.2.2.2.2.2.2.1; rw [he0] at h; change A₀ + B₀ = C₀ at h; omega
  have hgv2_lt : g * (q₀ - 1) * P.v ^ 2 < q₀ ^ 5 := by
    have h1 : g * (q₀ - 1) * P.v ^ 2 ≤ g * (q₀ - 1) * P.s * P.v ^ 2 := by
      calc g * (q₀ - 1) * P.v ^ 2 = g * (q₀ - 1) * 1 * P.v ^ 2 := by ring
        _ ≤ g * (q₀ - 1) * P.s * P.v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ P.hs_pos)
    have hC0_eq : C₀ = 2 * (g * (q₀ - 1) * P.s * P.v ^ 2) := by dsimp only [C₀]; ring
    dsimp only [B₀] at hC0_lt_2B0; omega
  have hGA_sq : G ^ 2 * A₀' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
    rw [show G ^ 2 * A₀' ^ 2 = (G * A₀') ^ 2 by ring, hA_eq, ← mul_pow]
    exact Nat.pow_lt_pow_left hA₀_lt (by decide)
  have hqm1_pos : 0 < q₀ - 1 := by omega
  have hq0_pos : 0 < q₀ := hq0_p.pos
  have hqa_pos : 0 < q_a := hqa_p.pos
  have hqb_pos : 0 < q_b := hqb_p.pos
  have hr_pos : 0 < r := hr_p.pos
  calc G ^ 2 * (r ^ e_r * R_A) ^ 2
      ≤ G ^ 2 * (A₀' * (q₀ - 1) * q₀ * q_a * q_b ^ 2 * r ^ 2 * P.v) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR_mul_le 2)
    _ = (G ^ 2 * A₀' ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * q_a ^ 2 * q_b ^ 4 * r ^ 4 * P.v ^ 2 := by ring
    _ < (g ^ 2 * (q₀ - 1) ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * q_a ^ 2 * q_b ^ 4 * r ^ 4 * P.v ^ 2 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos P.hv_pos 2)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hr_p.pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hqb_p.pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hqa_p.pos 2)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq0_p.pos 2)
        exact Nat.mul_lt_mul_of_pos_right hGA_sq (pow_pos hqm1_pos 2)
    _ = g * (q₀ - 1) ^ 3 * q₀ ^ 2 * q_a ^ 2 * q_b ^ 4 * r ^ 4 * (g * (q₀ - 1) * P.v ^ 2) := by ring
    _ < g * (q₀ - 1) ^ 3 * q₀ ^ 2 * q_a ^ 2 * q_b ^ 4 * r ^ 4 * q₀ ^ 5 :=
        Nat.mul_lt_mul_of_pos_left hgv2_lt (by positivity)
    _ < g * q₀ ^ 3 * q₀ ^ 2 * q_a ^ 2 * q_b ^ 4 * r ^ 4 * q₀ ^ 5 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq0_p.pos 5)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hr_p.pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hqb_p.pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hqa_p.pos 2)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq0_p.pos 2)
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega : q₀ - 1 < q₀) (by decide)) hg_pos
    _ = g * q_a ^ 2 * q_b ^ 4 * r ^ 4 * q₀ ^ 10 := by ring

/-- **[Block 2 — Thm 12: Pure `Fin 3` Case A Engine (`e₀ = 2`, `η = 1 / 50`, `0 Fin 4`!)]**:
Under `EffectiveABC` and the `Fin 3` bound at `η = 1 / 50` on the reduced 3-coordinate point
`x^{(r)} := ![A₀' / C₀', 1 / q_b^(2e_b+1), 1 / r^(2e_r+1)]` (with `q_a < q_b`, `r ∈ P.m \ P.index`,
`q₀ ∣ σ(r^(2e_r))`), combined with `hA1 : (q_a^(2e_a-1) * q_b^(2e_b-1))^329 < M_B^1008 * q₀^352`,
uniformly bounds `n` across ALL `(e_a, e_b)`:
- `e_a = 1 ∧ e_b = 1` → unconditional `T17-B` (`n < 2^(4^10)`);
- `2 ≤ e_b` → exact margin `490 - 402 = 88` (`q₀^31 * q_b^88 < 2^97 * M_A^150`);
- `e_b = 1 ∧ 2 ≤ e_a` → exact margin `10199 - 9504 = 695` (`4 * 695 = 2780 = 55932 - 53152`)! -/
theorem e0_two_omega_three_caseA_fin3_engine
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {M_A_ex : ℕ} {C_A M_B : ℝ} (hCA_pos : 0 < C_A) (hMB1 : 1 ≤ M_B)
    (hJ50 : ∀ (a b c : Fin 3 → ℕ),
      (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
      (∀ i, Nat.Coprime (a i) (b i)) →
      ¬ IsMinimalExceptional3 M_A_ex (fun i ↦ (a i : ℚ) / (c i : ℚ)) →
      (∏ i : Fin 3, (c i : ℝ)) ^ (1 - (1 : ℝ) / 50) ≤
        C_A * (radical (∏ i : Fin 3, a i * b i * c i) : ℝ))
    {n q_a q_b q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_ab : q_a < q_b) (hq_a0 : q_a ≠ q₀) (hq_b0 : q_b ≠ q₀)
    (hpf_d : P.index.primeFactors = {q_a, q_b, q₀})
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 2)
    (hr_m : r ∈ P.m.primeFactors) (hr_nd : r ∉ P.index.primeFactors)
    (hq0_dvd_σr : q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    (hA1 : ((q_a ^ (2 * P.m.factorization q_a - 1) *
      q_b ^ (2 * P.m.factorization q_b - 1) : ℕ) : ℝ) ^ 329 < M_B ^ 1008 * (q₀ : ℝ) ^ 352)
    (hnotEx_r :
      let g := eulerGeneratorCofactor P q₀
      let A₀ := g * (q₀ - 1) - 1
      let B₀ := q₀ ^ (2 * P.m.factorization q₀ + 1)
      let C₀ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
      let G := Nat.gcd A₀ B₀
      ¬ IsMinimalExceptional3 M_A_ex
        ![((A₀ / G : ℕ) : ℚ) / ((C₀ / G : ℕ) : ℚ),
          (1 : ℚ) / ((q_b ^ (2 * P.m.factorization q_b + 1) : ℕ) : ℚ),
          (1 : ℚ) / ((r ^ (2 * P.m.factorization r + 1) : ℕ) : ℚ)]) :
    n < 2 ^ (4 ^ 10) ∨
      (radical P.index : ℝ) <
        max ((2 : ℝ) ^ 97 * (max (max C_A (K (1 / 50))) 1) ^ 150)
          (((2 : ℝ) ^ 46 * (max (max C_A (K (1 / 50))) 1) ^ 72 * M_B ^ 40) ^ 3 * M_B ^ 4) := by
  have hqa_d : q_a ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hqb_d : q_b ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq0_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_me3 hodd P hα1 hq₀_m hp_dvd
  have hqa_p : q_a.Prime := Nat.prime_of_mem_primeFactors hqa_d
  have hqb_p : q_b.Prime := Nat.prime_of_mem_primeFactors hqb_d
  have hq0_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq0_d
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hq0_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_index_me3 hodd P hq0_d
  obtain ⟨hqa_m, hea_pos⟩ := prime_mem_m_of_mem_index_me3 P hqa_d
  obtain ⟨hqb_m, heb_pos⟩ := prime_mem_m_of_mem_index_me3 P hqb_d
  set e_a : ℕ := P.m.factorization q_a
  set e_b : ℕ := P.m.factorization q_b
  set e_r : ℕ := P.m.factorization r
  have her_pos : 1 ≤ e_r :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization P.m ▸ hr_m))
  -- Branch 0: `e_a = 1 ∧ e_b = 1` → unconditional `T17-B` (`n < 2^(4^10)`)!
  by_cases hsmall : e_a = 1 ∧ e_b = 1
  · left
    have ht17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
    have hsum_e : ∑ s ∈ P.index.primeFactors, P.m.factorization s = e_a + e_b + 2 := by
      rw [hpf_d, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton, he0]; ring
    have hΩ_le : bigOmega P.index ≤ 8 := by
      have h := ht17.2.1; rw [hsum_e, hsmall.1, hsmall.2] at h; omega
    exact lt_of_lt_of_le ht17.2.2 (pow2_pow4_le_me3 (by omega))
  · -- Now `2 ≤ e_b ∨ (e_b = 1 ∧ 2 ≤ e_a)`: apply `hJ50` on `x^{(r)}`!
    right
    set g : ℕ := eulerGeneratorCofactor P q₀
    set A₀ : ℕ := g * (q₀ - 1) - 1
    set B₀ : ℕ := q₀ ^ 5
    set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
    set G : ℕ := Nat.gcd A₀ B₀
    set A₀' : ℕ := A₀ / G
    set B₀' : ℕ := B₀ / G
    set C₀' : ℕ := C₀ / G
    set X_b : ℕ := q_b ^ (2 * e_b + 1)
    set X_r : ℕ := r ^ (2 * e_r + 1)
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
    have hg_pos : 0 < g := hstruct.1
    have hred := mixedEq2_reduced_coord_properties hodd hperf P hα1 hq₀_m hp_dvd
    rw [he0] at hred
    have hA'_pos : 0 < A₀' := hred.1.1
    have hB'_pos : 0 < B₀' := hred.1.2.1
    have hsum' : A₀' + B₀' = C₀' := hred.1.2.2.2
    have hcop' : Nat.Coprime A₀' B₀' := hred.2.1.1
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀ hstruct.2.2.2.2.2.2.2.2.1
    have hB_eq : G * B₀' = B₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right A₀ B₀)
    -- Apply `hJ50` to `(a, b, c) := (![A₀', 1, 1], ![B₀', X_b - 1, X_r - 1], ![C₀', X_b, X_r])`!
    let a : Fin 3 → ℕ := ![A₀', 1, 1]
    let b : Fin 3 → ℕ := ![B₀', X_b - 1, X_r - 1]
    let c : Fin 3 → ℕ := ![C₀', X_b, X_r]
    have hXb_ge2 : 2 ≤ X_b := le_trans hqb_p.two_le (Nat.le_self_pow (by omega) _)
    have hXr_ge2 : 2 ≤ X_r := le_trans hr_p.two_le (Nat.le_self_pow (by omega) _)
    have hpt_eq : (fun i : Fin 3 ↦ (a i : ℚ) / (c i : ℚ)) =
        ![((A₀ / G : ℕ) : ℚ) / ((C₀ / G : ℕ) : ℚ), (1 : ℚ) / (X_b : ℚ), (1 : ℚ) / (X_r : ℚ)] := by
      funext i; fin_cases i <;> simp [a, c, A₀', C₀']
    have hnotEx' : ¬ IsMinimalExceptional3 M_A_ex (fun i : Fin 3 ↦ (a i : ℚ) / (c i : ℚ)) := by
      rw [hpt_eq]; dsimp only at hnotEx_r; rw [he0] at hnotEx_r; exact hnotEx_r
    have h50 := hJ50 a b c
      (fun i ↦ match i with | 0 => hA'_pos | 1 => Nat.one_pos | 2 => Nat.one_pos)
      (fun i ↦ match i with | 0 => hB'_pos | 1 => by change 0 < X_b - 1; omega | 2 => by change 0 < X_r - 1; omega)
      (fun i ↦ match i with | 0 => hsum' | 1 => by change 1 + (X_b - 1) = X_b; omega | 2 => by change 1 + (X_r - 1) = X_r; omega)
      (fun i ↦ match i with | 0 => hcop' | 1 => Nat.coprime_one_left _ | 2 => Nat.coprime_one_left _)
      hnotEx'
    set R_A : ℕ := radical (∏ i : Fin 3, a i * b i * c i)
    have hGR_sq : G ^ 2 * (r ^ e_r * R_A) ^ 2 < g * q_a ^ 2 * q_b ^ 4 * r ^ 4 * q₀ ^ 10 :=
      e0_two_caseA_fin3_rad_sq_me3 hodd hperf P hα1 hq_b0 hpf_d hq₀_m hp_dvd he0 hr_m hr_nd
    -- Raise `h50` to power `100` and combine with `Eq1` at `N = 50`!
    set M_A : ℝ := max (max C_A (K (1 / 50))) 1
    have hMA1 : (1 : ℝ) ≤ M_A := le_max_right _ _
    have hK50_pos : 0 < K (1 / 50) := (hABC (1 / 50) (by norm_num)).1
    have heq1 := alpha_one_eq1_cofactor_abc_bound K hABC 50 (by decide) (e₀ := 2) P hq0_p hq0_ge3 hg_pos
      (Nat.mul_pos hqa_p.pos hqb_p.pos)
      (by have h := hstruct.2.1; rw [he0] at h; rw [mul_comm g P.p]; exact h.symm)
      (fun ℓ hℓ hd ↦ by
        have hm : ℓ ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hd hstruct.2.2.2.2.2.1, (index_pos_me3 P).ne'⟩
        rw [hpf_d] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact dvd_mul_right _ _
        · exact dvd_mul_left _ _
        · exact absurd (by rw [← hstruct.2.2.2.1.gcd_eq_one]; exact Nat.dvd_gcd hd dvd_rfl) hq0_p.not_dvd_one)
    rw [show ((50 : ℕ) : ℝ) = 50 by norm_num] at heq1
    have hprod_c_eq : (∏ i : Fin 3, (c i : ℝ)) = (C₀' : ℝ) * (X_b : ℝ) * (X_r : ℝ) := by
      rw [Fin.prod_univ_three]; simp [c, mul_assoc]
    have h50_100 : ((C₀' : ℝ) * (X_b : ℝ) * (X_r : ℝ)) ^ 98 ≤ C_A ^ 100 * (R_A : ℝ) ^ 100 := by
      have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin 3, (c i : ℝ) :=
        Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) h50 100
      rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul hprod_nn,
        show (1 - (1 : ℝ) / 50) * ((100 : ℕ) : ℝ) = ((98 : ℕ) : ℝ) by push_cast; norm_num,
        Real.rpow_natCast, hprod_c_eq, mul_pow C_A (R_A : ℝ)] at h1
      exact h1
    have hq0_lt_GC : (q₀ : ℝ) ^ 5 < (G : ℝ) * (C₀' : ℝ) := by
      have : q₀ ^ 5 < G * C₀' := by
        have : B₀' < C₀' := by omega
        calc q₀ ^ 5 = G * B₀' := hB_eq.symm
          _ < G * C₀' := Nat.mul_lt_mul_of_pos_left this hG_pos
      exact_mod_cast this
    have hq0_pos_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq0_p.pos
    have hqa_pos_r : (0 : ℝ) < (q_a : ℝ) := Nat.cast_pos.mpr hqa_p.pos
    have hqb_pos_r : (0 : ℝ) < (q_b : ℝ) := Nat.cast_pos.mpr hqb_p.pos
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
    -- Derive `q₀ ^ 31 * X_b ^ 98 < 2 ^ 97 * M_A ^ 150 * q_a ^ 151 * q_b ^ 251`!
    have hcore : (q₀ : ℝ) ^ 31 * (X_b : ℝ) ^ 98 <
        (2 : ℝ) ^ 97 * M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 := by
      have hstep1 : (q₀ : ℝ) ^ 490 * (X_b : ℝ) ^ 98 * (r : ℝ) ^ (296 * e_r + 98) <
          M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 * (r : ℝ) ^ 200 * (q₀ : ℝ) ^ 556 := by
        have hq5_98 := pow_lt_pow_left₀ hq0_lt_GC (by positivity) (by decide : 98 ≠ 0)
        have hG_le : (G : ℝ) ^ 98 ≤ (G : ℝ) ^ 100 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by decide)
        have hGR50 : ((G : ℝ) ^ 2 * ((r : ℝ) ^ e_r * (R_A : ℝ)) ^ 2) ^ 50 <
            ((g : ℝ) * (q_a : ℝ) ^ 2 * (q_b : ℝ) ^ 4 * (r : ℝ) ^ 4 * (q₀ : ℝ) ^ 10) ^ 50 :=
          pow_lt_pow_left₀ (by exact_mod_cast hGR_sq) (by positivity) (by decide : 50 ≠ 0)
        have hXr_eq : ((X_r : ℝ) ^ 98) * ((r : ℝ) ^ e_r) ^ 100 = (r : ℝ) ^ (296 * e_r + 98) := by
          dsimp only [X_r]; rw [Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
          exact congrArg ((r : ℝ) ^ ·) (by omega)
        have hid1 : ∀ u v w t s : ℝ,
            (u * v) * (w * (t * s)) = u * (s * (v * w * t)) := fun _ _ _ _ _ ↦ by ring
        have hid2 : ∀ u s c r1 : ℝ,
            u * (s * (c * r1)) = c * (u * (s * r1)) := fun _ _ _ _ ↦ by ring
        have hid4 : ∀ m1 m2 a1 a2 b1 b2 r1 q1 q2 : ℝ,
            m1 * (m2 * (a1 * b1) * q1) * a2 * b2 * r1 * q2 =
              (m1 * m2) * (a1 * a2) * (b1 * b2) * r1 * (q1 * q2) := fun _ _ _ _ _ _ _ _ _ ↦ by ring
        calc (q₀ : ℝ) ^ 490 * (X_b : ℝ) ^ 98 * (r : ℝ) ^ (296 * e_r + 98)
            = ((q₀ : ℝ) ^ 5) ^ 98 * ((X_b : ℝ) ^ 98 * ((X_r : ℝ) ^ 98 * ((r : ℝ) ^ e_r) ^ 100)) := by
              rw [← pow_mul, hXr_eq, mul_assoc]
          _ < ((G : ℝ) * (C₀' : ℝ)) ^ 98 * ((X_b : ℝ) ^ 98 * ((X_r : ℝ) ^ 98 * ((r : ℝ) ^ e_r) ^ 100)) :=
              mul_lt_mul_of_pos_right hq5_98 (by positivity)
          _ = (G : ℝ) ^ 98 * (((r : ℝ) ^ e_r) ^ 100 * ((C₀' : ℝ) * (X_b : ℝ) * (X_r : ℝ)) ^ 98) := by
              rw [mul_pow, mul_pow, mul_pow]; exact hid1 _ _ _ _ _
          _ ≤ (G : ℝ) ^ 100 * (((r : ℝ) ^ e_r) ^ 100 * (C_A ^ 100 * (R_A : ℝ) ^ 100)) :=
              mul_le_mul hG_le (mul_le_mul_of_nonneg_left h50_100 (by positivity)) (by positivity) (by positivity)
          _ = C_A ^ 100 * ((G : ℝ) ^ 2 * ((r : ℝ) ^ e_r * (R_A : ℝ)) ^ 2) ^ 50 := by
              rw [mul_pow ((G : ℝ) ^ 2), mul_pow ((r : ℝ) ^ e_r), mul_pow (((r : ℝ) ^ e_r) ^ 2),
                ← pow_mul (G : ℝ) 2 50, ← pow_mul ((r : ℝ) ^ e_r) 2 50, ← pow_mul (R_A : ℝ) 2 50]
              exact hid2 _ _ _ _
          _ < C_A ^ 100 * ((g : ℝ) * (q_a : ℝ) ^ 2 * (q_b : ℝ) ^ 4 * (r : ℝ) ^ 4 * (q₀ : ℝ) ^ 10) ^ 50 :=
              mul_lt_mul_of_pos_left hGR50 (by positivity)
          _ = C_A ^ 100 * (g : ℝ) ^ 50 * (q_a : ℝ) ^ 100 * (q_b : ℝ) ^ 200 * (r : ℝ) ^ 200 * (q₀ : ℝ) ^ 500 := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
              simp only [mul_assoc]
          _ < C_A ^ 100 * (K (1 / 50) ^ 50 * ((q_a * q_b : ℕ) : ℝ) ^ 51 * (q₀ : ℝ) ^ 56) *
                (q_a : ℝ) ^ 100 * (q_b : ℝ) ^ 200 * (r : ℝ) ^ 200 * (q₀ : ℝ) ^ 500 := by
              refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
                (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left heq1 (by positivity)) (by positivity))
                (by positivity)) (by positivity)) (by positivity)
          _ ≤ M_A ^ 100 * (M_A ^ 50 * ((q_a : ℝ) * (q_b : ℝ)) ^ 51 * (q₀ : ℝ) ^ 56) *
                (q_a : ℝ) ^ 100 * (q_b : ℝ) ^ 200 * (r : ℝ) ^ 200 * (q₀ : ℝ) ^ 500 := by
              push_cast
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul
                  (pow_le_pow_left₀ hCA_pos.le (le_trans (le_max_left _ _) (le_max_left _ _)) 100)
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ hK50_pos.le (le_trans (le_max_right _ _) (le_max_left _ _)) 50)
                    (by positivity)) (by positivity)) (by positivity) (by positivity))
                (by positivity)) (by positivity)) (by positivity)) (by positivity)
          _ = M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 * (r : ℝ) ^ 200 * (q₀ : ℝ) ^ 556 := by
              rw [mul_pow, show M_A ^ 150 = M_A ^ 100 * M_A ^ 50 by rw [← pow_add],
                show (q_a : ℝ) ^ 151 = (q_a : ℝ) ^ 51 * (q_a : ℝ) ^ 100 by rw [← pow_add],
                show (q_b : ℝ) ^ 251 = (q_b : ℝ) ^ 51 * (q_b : ℝ) ^ 200 by rw [← pow_add],
                show (q₀ : ℝ) ^ 556 = (q₀ : ℝ) ^ 56 * (q₀ : ℝ) ^ 500 by rw [← pow_add]]
              exact hid4 _ _ _ _ _ _ _ _ _
      have hstep2 : (X_b : ℝ) ^ 98 * (r : ℝ) ^ (194 * e_r) <
          M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 * (q₀ : ℝ) ^ 66 := by
        have hcomb : ((X_b : ℝ) ^ 98 * (r : ℝ) ^ (194 * e_r)) * ((q₀ : ℝ) ^ 490 * (r : ℝ) ^ 200) <
            (M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 * (q₀ : ℝ) ^ 66) * ((q₀ : ℝ) ^ 490 * (r : ℝ) ^ 200) := by
          have hr_le : (r : ℝ) ^ (194 * e_r) * (r : ℝ) ^ 200 ≤ (r : ℝ) ^ (296 * e_r + 98) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by omega)
          have hid5 : ∀ x y z w : ℝ, (x * y) * (z * w) = z * x * (y * w) := fun _ _ _ _ ↦ by ring
          have hid6 : ∀ m1 r1 q1 q2 : ℝ,
              m1 * r1 * (q1 * q2) = (m1 * q1) * (q2 * r1) := fun _ _ _ _ ↦ by ring
          calc ((X_b : ℝ) ^ 98 * (r : ℝ) ^ (194 * e_r)) * ((q₀ : ℝ) ^ 490 * (r : ℝ) ^ 200)
              = (q₀ : ℝ) ^ 490 * (X_b : ℝ) ^ 98 * ((r : ℝ) ^ (194 * e_r) * (r : ℝ) ^ 200) :=
                hid5 _ _ _ _
            _ ≤ (q₀ : ℝ) ^ 490 * (X_b : ℝ) ^ 98 * (r : ℝ) ^ (296 * e_r + 98) :=
                mul_le_mul_of_nonneg_left hr_le (by positivity)
            _ < M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 * (r : ℝ) ^ 200 * (q₀ : ℝ) ^ 556 := hstep1
            _ = (M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 * (q₀ : ℝ) ^ 66) *
                  ((q₀ : ℝ) ^ 490 * (r : ℝ) ^ 200) := by
                rw [show (q₀ : ℝ) ^ 556 = (q₀ : ℝ) ^ 66 * (q₀ : ℝ) ^ 490 by rw [← pow_add]]
                exact hid6 _ _ _ _
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq0_lt_r : (q₀ : ℝ) < 2 * (r : ℝ) ^ (2 * e_r) := by
        have h1 : q₀ < 2 * r ^ (2 * e_r) :=
          lt_of_le_of_lt (Nat.le_of_dvd (lt_trans (pow_pos hr_p.pos _) (pow_lt_sigma_me3 hr_p (by omega))) hq0_dvd_σr)
            (sigma_lt_two_mul_pow_me3 hr_p)
        exact_mod_cast h1
      have hq0_97 := pow_lt_pow_left₀ hq0_lt_r (by positivity) (by decide : 97 ≠ 0)
      have hcomb : ((q₀ : ℝ) ^ 31 * (X_b : ℝ) ^ 98) * (q₀ : ℝ) ^ 66 <
          ((2 : ℝ) ^ 97 * M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251) * (q₀ : ℝ) ^ 66 := by
        calc ((q₀ : ℝ) ^ 31 * (X_b : ℝ) ^ 98) * (q₀ : ℝ) ^ 66
            = (q₀ : ℝ) ^ 97 * (X_b : ℝ) ^ 98 := by
              rw [mul_assoc, mul_comm ((X_b : ℝ) ^ 98), ← mul_assoc, ← pow_add]
          _ < (2 * (r : ℝ) ^ (2 * e_r)) ^ 97 * (X_b : ℝ) ^ 98 := mul_lt_mul_of_pos_right hq0_97 (by positivity)
          _ = (2 : ℝ) ^ 97 * ((X_b : ℝ) ^ 98 * (r : ℝ) ^ (194 * e_r)) := by
              rw [mul_pow, ← pow_mul, show 2 * e_r * 97 = 194 * e_r by ring, mul_assoc, mul_comm ((r : ℝ) ^ (194 * e_r))]
          _ < (2 : ℝ) ^ 97 * (M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 * (q₀ : ℝ) ^ 66) :=
              mul_lt_mul_of_pos_left hstep2 (by positivity)
          _ = ((2 : ℝ) ^ 97 * M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251) * (q₀ : ℝ) ^ 66 := by
              simp only [mul_assoc]
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hrad_eq : radical P.index = q_a * q_b * q₀ := by
      unfold radical
      rw [hpf_d, Finset.prod_insert (by simp [hq_ab.ne, hq_a0]),
        Finset.prod_insert (by simp [hq_b0]), Finset.prod_singleton, mul_assoc]
    -- Split on `2 ≤ e_b` (margin `88`) vs `e_b = 1 ∧ 2 ≤ e_a` (margin `695` = `2780 / 4`)!
    by_cases heb2 : 2 ≤ e_b
    · -- Margin `490 - 402 = 88`: `q₀ ^ 31 * q_b ^ 88 < 2 ^ 97 * M_A ^ 150`!
      have hqb_88 : (q₀ : ℝ) ^ 31 * (q_b : ℝ) ^ 88 < (2 : ℝ) ^ 97 * M_A ^ 150 := by
        have hcomb : ((q₀ : ℝ) ^ 31 * (q_b : ℝ) ^ 88) * (q_b : ℝ) ^ 402 <
            ((2 : ℝ) ^ 97 * M_A ^ 150) * (q_b : ℝ) ^ 402 := by
          have hXb_ge : (q_b : ℝ) ^ 490 ≤ (X_b : ℝ) ^ 98 := by
            dsimp only [X_b]; rw [Nat.cast_pow, ← pow_mul]
            exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hqb_p.one_le) (by omega)
          have hqa_lt : (q_a : ℝ) ^ 151 ≤ (q_b : ℝ) ^ 151 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hq_ab.le) 151
          calc ((q₀ : ℝ) ^ 31 * (q_b : ℝ) ^ 88) * (q_b : ℝ) ^ 402
              = (q₀ : ℝ) ^ 31 * (q_b : ℝ) ^ 490 := by rw [mul_assoc, ← pow_add]
            _ ≤ (q₀ : ℝ) ^ 31 * (X_b : ℝ) ^ 98 := mul_le_mul_of_nonneg_left hXb_ge (by positivity)
            _ < (2 : ℝ) ^ 97 * M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 := hcore
            _ ≤ (2 : ℝ) ^ 97 * M_A ^ 150 * (q_b : ℝ) ^ 151 * (q_b : ℝ) ^ 251 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqa_lt (by positivity)) (by positivity)
            _ = ((2 : ℝ) ^ 97 * M_A ^ 150) * (q_b : ℝ) ^ 402 := by
                rw [mul_assoc ((2 : ℝ) ^ 97 * M_A ^ 150), ← pow_add]
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 97 * M_A ^ 150 := by
        have h1 : (radical P.index : ℝ) ≤ (q₀ : ℝ) ^ 31 * (q_b : ℝ) ^ 88 := by
          rw [hrad_eq]; push_cast
          calc (q_a : ℝ) * (q_b : ℝ) * (q₀ : ℝ) ≤ (q_b : ℝ) * (q_b : ℝ) * (q₀ : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq_ab.le) (by positivity)) (by positivity)
            _ = (q₀ : ℝ) * (q_b : ℝ) ^ 2 := by ring
            _ ≤ (q₀ : ℝ) ^ 31 * (q_b : ℝ) ^ 88 :=
                mul_le_mul (le_self_pow₀ (Nat.one_le_cast.mpr hq0_p.one_le) (by decide))
                  (pow_le_pow_right₀ (Nat.one_le_cast.mpr hqb_p.one_le) (by decide)) (by positivity) (by positivity)
        exact lt_of_le_of_lt h1 hqb_88
      exact lt_of_lt_of_le hrad_lt (le_max_left _ _)
    · -- `e_b = 1 ∧ 2 ≤ e_a`: exact margin `10199 - 9504 = 695` (`4 * 695 = 2780`)!
      have heb1 : e_b = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp heb2)) heb_pos
      have hea2 : 2 ≤ e_a := by
        by_contra hlt
        have hea1 : e_a = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)) hea_pos
        exact hsmall ⟨hea1, heb1⟩
      have hq0_31 : (q₀ : ℝ) ^ 31 < (2 : ℝ) ^ 97 * M_A ^ 150 * (q_a : ℝ) ^ 108 := by
        have hcomb : (q₀ : ℝ) ^ 31 * ((q_a : ℝ) ^ 43 * (q_b : ℝ) ^ 251) <
            ((2 : ℝ) ^ 97 * M_A ^ 150 * (q_a : ℝ) ^ 108) * ((q_a : ℝ) ^ 43 * (q_b : ℝ) ^ 251) := by
          have hXb_eq : (X_b : ℝ) ^ 98 = (q_b : ℝ) ^ 43 * (q_b : ℝ) ^ 251 := by
            dsimp only [X_b]; rw [heb1, Nat.cast_pow, ← pow_mul, ← pow_add]
          have hqa43 : (q_a : ℝ) ^ 43 ≤ (q_b : ℝ) ^ 43 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hq_ab.le) 43
          calc (q₀ : ℝ) ^ 31 * ((q_a : ℝ) ^ 43 * (q_b : ℝ) ^ 251)
              ≤ (q₀ : ℝ) ^ 31 * ((q_b : ℝ) ^ 43 * (q_b : ℝ) ^ 251) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqa43 (by positivity)) (by positivity)
            _ = (q₀ : ℝ) ^ 31 * (X_b : ℝ) ^ 98 := by rw [hXb_eq]
            _ < (2 : ℝ) ^ 97 * M_A ^ 150 * (q_a : ℝ) ^ 151 * (q_b : ℝ) ^ 251 := hcore
            _ = ((2 : ℝ) ^ 97 * M_A ^ 150 * (q_a : ℝ) ^ 108) * ((q_a : ℝ) ^ 43 * (q_b : ℝ) ^ 251) := by
                have hq : (q_a : ℝ) ^ 151 = (q_a : ℝ) ^ 108 * (q_a : ℝ) ^ 43 := by rw [← pow_add]
                rw [hq]; simp only [mul_assoc]
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      -- From `hA1` and `q_a ^ 4 < q_a ^ (2 e_a - 1) * q_b`, get `q_a ^ 1316 < M_B ^ 1008 * q₀ ^ 352`!
      have hqa_1316 : (q_a : ℝ) ^ 1316 < M_B ^ 1008 * (q₀ : ℝ) ^ 352 := by
        have hnat : q_a ^ 4 ≤ q_a ^ (2 * e_a - 1) * q_b ^ (2 * e_b - 1) := by
          rw [heb1, show 2 * 1 - 1 = 1 by decide, pow_one]
          calc q_a ^ 4 = q_a ^ 3 * q_a := by ring
            _ ≤ q_a ^ (2 * e_a - 1) * q_b :=
                Nat.mul_le_mul (Nat.pow_le_pow_right hqa_p.pos (by omega)) hq_ab.le
        have hr4 : (q_a : ℝ) ^ 4 ≤ ((q_a ^ (2 * e_a - 1) * q_b ^ (2 * e_b - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        calc (q_a : ℝ) ^ 1316 = ((q_a : ℝ) ^ 4) ^ 329 := by rw [← pow_mul]
          _ ≤ ((q_a ^ (2 * e_a - 1) * q_b ^ (2 * e_b - 1) : ℕ) : ℝ) ^ 329 :=
              pow_le_pow_left₀ (by positivity) hr4 329
          _ < M_B ^ 1008 * (q₀ : ℝ) ^ 352 := hA1
      -- Combine `hq0_31 ^ 329` with `hqa_1316 ^ 27` (`31*329 = 10199`, `352*27 = 9504`, margin `695`!)
      have hq0_lt : (q₀ : ℝ) < (2 : ℝ) ^ 46 * M_A ^ 72 * M_B ^ 40 := by
        have h1 := pow_lt_pow_left₀ hq0_31 (by positivity) (by decide : 329 ≠ 0)
        have h2 := pow_lt_pow_left₀ hqa_1316 (by positivity) (by decide : 27 ≠ 0)
        have hcomb : (q₀ : ℝ) ^ 695 * (q₀ : ℝ) ^ 9504 <
            ((2 : ℝ) ^ 46 * M_A ^ 72 * M_B ^ 40) ^ 695 * (q₀ : ℝ) ^ 9504 := by
          have h2le : (2 : ℝ) ^ (97 * 329) ≤ (2 : ℝ) ^ (46 * 695) :=
            pow_le_pow_right₀ (by norm_num) (by decide)
          have hMAle : M_A ^ (150 * 329) ≤ M_A ^ (72 * 695) := pow_le_pow_right₀ hMA1 (by decide)
          have hMBle : M_B ^ (1008 * 27) ≤ M_B ^ (40 * 695) := pow_le_pow_right₀ hMB1 (by decide)
          calc (q₀ : ℝ) ^ 695 * (q₀ : ℝ) ^ 9504 = ((q₀ : ℝ) ^ 31) ^ 329 := by rw [← pow_add, ← pow_mul]
            _ < ((2 : ℝ) ^ 97 * M_A ^ 150 * (q_a : ℝ) ^ 108) ^ 329 := h1
            _ = (2 : ℝ) ^ (97 * 329) * M_A ^ (150 * 329) * ((q_a : ℝ) ^ 1316) ^ 27 := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
            _ < (2 : ℝ) ^ (97 * 329) * M_A ^ (150 * 329) * (M_B ^ 1008 * (q₀ : ℝ) ^ 352) ^ 27 :=
                mul_lt_mul_of_pos_left h2 (by positivity)
            _ = ((2 : ℝ) ^ (97 * 329) * M_A ^ (150 * 329) * M_B ^ (1008 * 27)) * (q₀ : ℝ) ^ 9504 := by
                rw [mul_pow, ← pow_mul, ← pow_mul]; simp only [mul_assoc]
            _ ≤ ((2 : ℝ) ^ (46 * 695) * M_A ^ (72 * 695) * M_B ^ (40 * 695)) * (q₀ : ℝ) ^ 9504 :=
                mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h2le hMAle (by positivity) (by positivity))
                  hMBle (by positivity) (by positivity)) (by positivity)
            _ = ((2 : ℝ) ^ 46 * M_A ^ 72 * M_B ^ 40) ^ 695 * (q₀ : ℝ) ^ 9504 := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        exact lt_of_pow_lt_pow_left₀ 695 (by positivity) (lt_of_mul_lt_mul_right hcomb (by positivity))
      -- Bound `q_a * q_b ≤ B < (M_B ^ 4 * q₀ ^ 2)` from `hA1`!
      have hR'_lt : ((q_a * q_b : ℕ) : ℝ) < M_B ^ 4 * (q₀ : ℝ) ^ 2 := by
        have hle : q_a * q_b ≤ q_a ^ (2 * e_a - 1) * q_b ^ (2 * e_b - 1) :=
          Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)
        refine lt_of_pow_lt_pow_left₀ 329 (by positivity) ?_
        calc ((q_a * q_b : ℕ) : ℝ) ^ 329
            ≤ ((q_a ^ (2 * e_a - 1) * q_b ^ (2 * e_b - 1) : ℕ) : ℝ) ^ 329 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) 329
          _ < M_B ^ 1008 * (q₀ : ℝ) ^ 352 := hA1
          _ ≤ M_B ^ (4 * 329) * (q₀ : ℝ) ^ (2 * 329) :=
              mul_le_mul (pow_le_pow_right₀ hMB1 (by decide))
                (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq0_p.one_le) (by decide)) (by positivity) (by positivity)
          _ = (M_B ^ 4 * (q₀ : ℝ) ^ 2) ^ 329 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      have hrad_lt : (radical P.index : ℝ) < ((2 : ℝ) ^ 46 * M_A ^ 72 * M_B ^ 40) ^ 3 * M_B ^ 4 := by
        rw [hrad_eq]
        have hq0_3 : (q₀ : ℝ) ^ 3 < ((2 : ℝ) ^ 46 * M_A ^ 72 * M_B ^ 40) ^ 3 :=
          pow_lt_pow_left₀ hq0_lt (Nat.cast_nonneg _) (by decide)
        calc ((q_a * q_b * q₀ : ℕ) : ℝ) = ((q_a * q_b : ℕ) : ℝ) * (q₀ : ℝ) := by push_cast; rfl
          _ < (M_B ^ 4 * (q₀ : ℝ) ^ 2) * (q₀ : ℝ) := mul_lt_mul_of_pos_right hR'_lt hq0_pos_r
          _ = (q₀ : ℝ) ^ 3 * M_B ^ 4 := by ring
          _ < ((2 : ℝ) ^ 46 * M_A ^ 72 * M_B ^ 40) ^ 3 * M_B ^ 4 :=
              mul_lt_mul_of_pos_right hq0_3 (by positivity)
      exact lt_of_lt_of_le hrad_lt (le_max_right _ _)

end Strategy.Proofs
