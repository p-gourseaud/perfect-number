module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.ResidualLocksTight

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.NagellLjunggren
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.LockCEoTwoComplete
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10
import Strategy.Proofs.LockCOmegaThreeEoFourComplete

/-!
# Lock C (`P.α = 1`, `ω(d) = 3`) — `100%` Closure of `e₀ = 3, e₂ ≥ 3` & Sector 2 (`T28b`)

Under `EffectiveABCConjectureStmt K` alone (`0 Poly = 0`, zero cost on `R` and `B` in
`AssemblyStatus.lean`):
1. Pure `ℕ` foundation (`not_49_dvd_phi7_pure_nat`, `(e₁, e₂) ∈ {(1,1), (2,2), (3,3)}` impossible,
   `a₂ = 2`, `e₂ = 4 ∧ b₁ = 2`, `Case 3A` `e₂ = 2`, pure `ℕ` Sector 2, dichotomies `e₁ ∈ {5, 6}`);
2. Exact *abc* engines for `e₀ = 3` (`Eq1`, `Eq2` at `G = 1`, `q₀ ∣ g + 1`) and Sector 2 `e₀ ≥ 6`;
3. Closure of `Case 3A` (`e₂ ≥ 2`), `Case 3B` (`a₂ ≥ 2`, all `e₂ ≤ 4`), and full `e₂ = 4`;
4. `100%` closure of `e₀ = 3, q₀ = q_max, 3 ≤ e₂` (zero exceptions!);
5. Deep closure of Sector 2 (`q₀ < q_max, e_max = 1, ω(d) = 3`), zero-cost
   `AssemblyStatus.lean` bridge, 4-variant *abc* finiteness, and anti-*spoof* filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Private helpers (`_t28b`) -/

private theorem m_pos_t28b {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_t28b {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_t28b {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_t28b {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_t28b hodd hd_dvd_n

private theorem radical_pos_t28b (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem radical_le_of_dvd_t28b {a R : ℕ} (hR : 0 < R)
    (hdvd : ∀ p ∈ a.primeFactors, p ∣ R) : radical a ≤ R := by
  unfold radical
  have hsub : a.primeFactors ⊆ R.primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd p hp, hR.ne'⟩
  exact Nat.le_of_dvd hR (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd R))

private theorem sigma_prime_pow_pos_t28b {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem pow_lt_sigma_t28b {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hs : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_lt_two_mul_pow_t28b {q k : ℕ} (hq : q.Prime) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq k
  have hq2 : 2 ≤ q := hq.two_le
  have h1 : (q - 1) * σ 1 (q ^ k) < q * q ^ k := by
    rw [← pow_succ']; omega
  have h2 : q ≤ 2 * (q - 1) := by omega
  have h3 : (q - 1) * σ 1 (q ^ k) < (q - 1) * (2 * q ^ k) := by
    calc (q - 1) * σ 1 (q ^ k) < q * q ^ k := h1
      _ ≤ (2 * (q - 1)) * q ^ k := Nat.mul_le_mul_right _ h2
      _ = (q - 1) * (2 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

private theorem prime_dvd_sigma_prime_pow_pred_cases_t28b
    {p q ℓ : ℕ} (hp : p.Prime) (hq : q.Prime) (hℓ : ℓ.Prime)
    (hdvd : p ∣ σ 1 (q ^ (ℓ - 1))) :
    p = ℓ ∨ p % ℓ = 1 := by
  have hgeom : 1 + (q - 1) * σ 1 (q ^ (ℓ - 1)) = q ^ ℓ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq (ℓ - 1)
    rwa [Nat.sub_add_cancel hℓ.one_le] at h
  have : Fact p.Prime := ⟨hp⟩
  by_cases hq1 : (q : ZMod p) = 1
  · left
    have hσ_mod : ((σ 1 (q ^ (ℓ - 1)) : ℕ) : ZMod p) = (ℓ : ZMod p) := by
      rw [sigma_one_prime_pow hq, Nat.sub_add_cancel hℓ.one_le, Nat.cast_sum]
      simp only [Nat.cast_pow, hq1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hz : ((σ 1 (q ^ (ℓ - 1)) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hz] at hσ_mod
    have hp_dvd_ℓ : p ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ p).mp hσ_mod.symm
    exact (Nat.prime_dvd_prime_iff_eq hp hℓ).mp hp_dvd_ℓ
  · right
    have hq_pow : (q : ZMod p) ^ ℓ = 1 := by
      have hcast : ((1 + (q - 1) * σ 1 (q ^ (ℓ - 1)) : ℕ) : ZMod p) = ((q ^ ℓ : ℕ) : ZMod p) :=
        congrArg Nat.cast hgeom
      push_cast at hcast
      have hz : ((σ 1 (q ^ (ℓ - 1)) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [hz, mul_zero, add_zero] at hcast
      exact hcast.symm
    have hq_ne0 : (q : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hℓ.ne_zero] at hq_pow
      exact zero_ne_one hq_pow
    have hord_dvd_ℓ : orderOf (q : ZMod p) ∣ ℓ := orderOf_dvd_of_pow_eq_one hq_pow
    have hord_ne1 : orderOf (q : ZMod p) ≠ 1 := fun h1 ↦ hq1 (by simpa [h1] using pow_orderOf_eq_one (q : ZMod p))
    have hord_eq : orderOf (q : ZMod p) = ℓ := (hℓ.eq_one_or_self_of_dvd _ hord_dvd_ℓ).resolve_left hord_ne1
    have hfermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_ne0
    have hℓ_dvd : ℓ ∣ p - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hfermat
    rcases hℓ_dvd with ⟨k, hk⟩
    have hp_ge2 : 2 ≤ p := hp.two_le
    have h1 : p = ℓ * k + 1 := by omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓ.one_lt]

private theorem not_9_dvd_phi3_t28b (x : ℕ) : ¬ (9 ∣ x ^ 2 + x + 1) := by
  intro hdvd
  have h0 : ((x ^ 2 + x + 1 : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  have hcheck : ∀ y : ZMod 9, y ^ 2 + y + 1 ≠ 0 := by decide
  exact hcheck (x : ZMod 9) h0

/-! ### Stage 1 — Pure `ℕ` foundation (`T28b`) -/

/-- For every natural number `x : ℕ`, `49 ∤ Φ₇(x)`. -/
theorem not_49_dvd_phi7_pure_nat (x : ℕ) :
    ¬ (49 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  intro hdvd
  have h0 : ((x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 : ℕ) : ZMod 49) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  have hcheck : ∀ y : ZMod 49, y ^ 6 + y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1 ≠ 0 := by decide
  exact hcheck (x : ZMod 49) h0

/-- Pure `ℕ` elimination of the pairs `(e₁, e₂) ∈ {(1, 1), (2, 2), (3, 3)}` in `e₀ = 3, q₀ = q_max`
(in particular eliminating the final tuple `(3, 3, a₂ = 1, b₁ = 2)`). -/
theorem omega_three_q0_max_equal_small_exps_impossible_pure_nat
    {q₁ q₂ q₀ e a₂ b₁ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (he : e = 1 ∨ e = 2 ∨ e = 3)
    (hσ1 : σ 1 (q₁ ^ (2 * e)) = q₂ ^ a₂ * q₀)
    (hσ2 : σ 1 (q₂ ^ (2 * e)) = q₁ ^ b₁ * q₀) : False := by
  have hσ_lt : σ 1 (q₁ ^ (2 * e)) < σ 1 (q₂ ^ (2 * e)) := by
    rw [sigma_one_prime_pow hq₁, sigma_one_prime_pow hq₂]
    refine Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hq₁₂.le i) ⟨1, ?_, by simpa using hq₁₂⟩
    rw [Finset.mem_range]; omega
  by_cases hb0 : b₁ = 0
  · rw [hb0, pow_zero, one_mul] at hσ2
    have hge : q₀ ≤ q₂ ^ a₂ * q₀ := Nat.le_mul_of_pos_left q₀ (pow_pos hq₂.pos a₂)
    omega
  · have hb1_ge1 : 1 ≤ b₁ := by omega
    have hq1_dvd_σ2 : q₁ ∣ σ 1 (q₂ ^ (2 * e)) := hσ2 ▸ dvd_mul_of_dvd_left (dvd_pow_self q₁ hb0) q₀
    have hℓ_prime : (2 * e + 1).Prime := by rcases he with rfl | rfl | rfl <;> decide
    have hsub : 2 * e = (2 * e + 1) - 1 := by omega
    have hcases := prime_dvd_sigma_prime_pow_pred_cases_t28b hq₁ hq₂ hℓ_prime (hsub ▸ hq1_dvd_σ2)
    rcases hcases with hq1_eq_ℓ | hq1_mod1
    · rcases he with rfl | rfl | rfl
      · rw [hq1_eq_ℓ] at hσ1 hσ2 hq₁₂
        have h13 : σ 1 (3 ^ (2 * 1)) = 13 := by
          rw [sigma_one_prime_pow Nat.prime_three]; decide
        rw [h13] at hσ1
        have hq₀_le : q₀ ≤ 13 := Nat.le_of_dvd (by decide) ⟨q₂ ^ a₂, by linarith⟩
        have hq₂_lt : q₂ < 13 := lt_of_lt_of_le hq₂₀ hq₀_le
        have hb1_le1 : b₁ ≤ 1 := by
          by_contra h2
          have h9 : 9 ∣ σ 1 (q₂ ^ (2 * 1)) := hσ2 ▸ dvd_mul_of_dvd_left
            (show 3 ^ 2 ∣ 3 ^ b₁ from Nat.pow_dvd_pow 3 (by omega)) q₀
          rw [mul_one, sigma_one_prime_pow hq₂] at h9
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h9
          exact not_9_dvd_phi3_t28b q₂ (by convert h9 using 1; ring)
        have hb1_eq1 : b₁ = 1 := by omega
        rw [hb1_eq1, pow_one, mul_one, sigma_one_prime_pow hq₂] at hσ2
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hσ2
        have hq2_ge5 : 5 ≤ q₂ := by
          have := hq₂.two_le; have hne4 : q₂ ≠ 4 := fun h4 ↦ by rw [h4] at hq₂; exact (by decide : ¬ Nat.Prime 4) hq₂
          omega
        have hq0_eq13 : q₀ = 13 := by
          have h13p : Nat.Prime 13 := by decide
          exact (h13p.eq_one_or_self_of_dvd q₀ ⟨q₂ ^ a₂, by linarith⟩).resolve_left hq₀.ne_one
        rw [hq0_eq13] at hσ2
        have hq2_le6 : q₂ ≤ 6 := by nlinarith
        interval_cases q₂ <;> norm_num at hσ2
      · rw [hq1_eq_ℓ] at hσ1 hσ2 hq₁₂
        have h781 : σ 1 (5 ^ (2 * 2)) = 781 := by
          rw [sigma_one_prime_pow (by decide : Nat.Prime 5)]; decide
        rw [h781] at hσ1
        have hb1_le1 : b₁ ≤ 1 := by
          by_contra h2
          have h25 : 25 ∣ σ 1 (q₂ ^ (2 * 2)) := hσ2 ▸ dvd_mul_of_dvd_left
            (show 5 ^ 2 ∣ 5 ^ b₁ from Nat.pow_dvd_pow 5 (by omega)) q₀
          rw [show 2 * 2 = 4 by decide, sigma_one_prime_pow hq₂] at h25
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h25
          exact not_twentyfive_dvd_phi5 q₂ (by convert h25 using 1; ring)
        have hb1_eq1 : b₁ = 1 := by omega
        have hq2_ge7 : 7 ≤ q₂ := by
          have hne6 : q₂ ≠ 6 := fun h6 ↦ by rw [h6] at hq₂; exact (by decide : ¬ Nat.Prime 6) hq₂
          omega
        have hq₂_gt : q₂ ^ 4 < σ 1 (q₂ ^ 4) := pow_lt_sigma_t28b hq₂ (by decide)
        rw [hb1_eq1, pow_one] at hσ2
        have hq0_dvd : q₀ ∣ 11 * 71 := ⟨q₂ ^ a₂, by linarith⟩
        rcases hq₀.dvd_mul.mp hq0_dvd with h11 | h71
        · have hq0_11 : q₀ = 11 := ((by decide : Nat.Prime 11).eq_one_or_self_of_dvd q₀ h11).resolve_left hq₀.ne_one
          rw [hq0_11] at hσ2 hq₂₀; nlinarith [pow_pos hq₂.pos 2]
        · have hq0_71 : q₀ = 71 := ((by decide : Nat.Prime 71).eq_one_or_self_of_dvd q₀ h71).resolve_left hq₀.ne_one
          rw [hq0_71] at hσ2
          have hq2_4_lt : q₂ ^ 4 < 5 * 71 := by linarith
          have : 7 ^ 4 ≤ q₂ ^ 4 := Nat.pow_le_pow_left hq2_ge7 4
          omega
      · rw [hq1_eq_ℓ] at hσ1 hσ2 hq₁₂
        have h137 : σ 1 (7 ^ (2 * 3)) = 29 * 4733 := by
          rw [sigma_one_prime_pow (by decide : Nat.Prime 7)]; decide
        rw [h137] at hσ1
        have hb1_le1 : b₁ ≤ 1 := by
          by_contra h2
          have h49 : 49 ∣ σ 1 (q₂ ^ (2 * 3)) := hσ2 ▸ dvd_mul_of_dvd_left
            (show 7 ^ 2 ∣ 7 ^ b₁ from Nat.pow_dvd_pow 7 (by omega)) q₀
          rw [show 2 * 3 = 6 by decide, sigma_one_prime_pow hq₂] at h49
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h49
          exact not_49_dvd_phi7_pure_nat q₂ (by convert h49 using 1; ring)
        have hb1_eq1 : b₁ = 1 := by omega
        have hq0_dvd : q₀ ∣ 29 * 4733 := ⟨q₂ ^ a₂, by linarith⟩
        have hq0_le : q₀ ≤ 4733 := by
          rcases hq₀.dvd_mul.mp hq0_dvd with h29 | h4733
          · have := Nat.le_of_dvd (by decide) h29; omega
          · exact Nat.le_of_dvd (by decide) h4733
        have hq2_ge11 : 11 ≤ q₂ := by
          have hne8 : q₂ ≠ 8 := fun h ↦ by rw [h] at hq₂; exact (by decide : ¬ Nat.Prime 8) hq₂
          have hne9 : q₂ ≠ 9 := fun h ↦ by rw [h] at hq₂; exact (by decide : ¬ Nat.Prime 9) hq₂
          have hne10 : q₂ ≠ 10 := fun h ↦ by rw [h] at hq₂; exact (by decide : ¬ Nat.Prime 10) hq₂
          omega
        have hq2_6_lt : q₂ ^ 6 < 7 * 4733 := by
          have hlt := pow_lt_sigma_t28b hq₂ (by decide : 1 ≤ 6)
          rw [hb1_eq1, pow_one, show 2 * 3 = 6 by decide] at hσ2
          omega
        have : 11 ^ 6 ≤ q₂ ^ 6 := Nat.pow_le_pow_left hq2_ge11 6
        omega
    · have hℓ_lt_q1 : 2 * e + 1 < q₁ := by
        have hq1_ge2 : 2 ≤ q₁ := hq₁.two_le
        have hdm : q₁ = (2 * e + 1) * (q₁ / (2 * e + 1)) + q₁ % (2 * e + 1) := (Nat.div_add_mod q₁ (2 * e + 1)).symm
        have hq_pos : 1 ≤ q₁ / (2 * e + 1) := by
          by_contra h0
          have hzero : q₁ / (2 * e + 1) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
          rw [hzero, mul_zero, zero_add, hq1_mod1] at hdm; omega
        nlinarith
      have hℓ_dvd_σ1 : (2 * e + 1) ∣ σ 1 (q₁ ^ (2 * e)) := by
        have : Fact (2 * e + 1).Prime := ⟨hℓ_prime⟩
        refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
        have hq1_z : (q₁ : ZMod (2 * e + 1)) = 1 := by
          have : q₁ % (2 * e + 1) = 1 % (2 * e + 1) := by
            rw [hq1_mod1, Nat.mod_eq_of_lt hℓ_prime.one_lt]
          exact_mod_cast (ZMod.natCast_eq_natCast_iff' q₁ 1 (2 * e + 1)).mpr this
        rw [sigma_one_prime_pow hq₁, Nat.cast_sum]
        simp only [Nat.cast_pow, hq1_z, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ZMod.natCast_self]
      rw [hσ1] at hℓ_dvd_σ1
      rcases hℓ_prime.dvd_mul.mp hℓ_dvd_σ1 with hq2 | hq0
      · have h2 : 2 * e + 1 = q₂ := (Nat.prime_dvd_prime_iff_eq hℓ_prime hq₂).mp (hℓ_prime.dvd_of_dvd_pow hq2)
        omega
      · have h0 : 2 * e + 1 = q₀ := (Nat.prime_dvd_prime_iff_eq hℓ_prime hq₀).mp hq0
        omega

/-- Pure `ℕ` simplification for `a₂ = 2`: `2 * e₂ + 3 ≤ 2 * e₁ + b₁` and
`q₁ ^ (2 * e₂ + 3) < 2 * q₂ ^ (2 * e₂ + 2)`. -/
theorem a2_eq_two_two_mul_e1_add_b1_ge_pure_nat
    {q₁ q₂ q₀ e₁ e₂ b₁ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (hq₁₂ : q₁ < q₂)
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ 2 * q₀)
    (hσ2 : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀) :
    2 * e₂ + 3 ≤ 2 * e₁ + b₁ ∧ q₁ ^ (2 * e₂ + 3) < 2 * q₂ ^ (2 * e₂ + 2) := by
  have heq : q₁ ^ b₁ * σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ 2 * σ 1 (q₂ ^ (2 * e₂)) := by
    rw [hσ1, hσ2]; ring
  have hge : 2 * e₂ + 3 ≤ 2 * e₁ + b₁ := by
    by_contra hlt
    have hle : 2 * e₁ + b₁ ≤ 2 * e₂ + 2 := by omega
    have hsub_sum : q₁ ^ b₁ * σ 1 (q₁ ^ (2 * e₁)) ≤ σ 1 (q₁ ^ (2 * e₂ + 2)) := by
      rw [sigma_one_prime_pow hq₁, sigma_one_prime_pow hq₁, Finset.mul_sum]
      have hinj : ∀ a ∈ Finset.range (2 * e₁ + 1), ∀ b ∈ Finset.range (2 * e₁ + 1),
          b₁ + a = b₁ + b → a = b := fun _ _ _ _ h ↦ by omega
      have hmap : ∑ i ∈ Finset.range (2 * e₁ + 1), q₁ ^ b₁ * q₁ ^ i =
          ∑ k ∈ (Finset.range (2 * e₁ + 1)).image (fun i ↦ b₁ + i), q₁ ^ k := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun i _ ↦ (pow_add q₁ b₁ i).symm
      rw [hmap]
      refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi ⊢; omega
    have hsplit : σ 1 (q₁ ^ (2 * e₂ + 2)) = 1 + q₁ + q₁ ^ 2 * σ 1 (q₁ ^ (2 * e₂)) := by
      rw [sigma_one_prime_pow hq₁, sigma_one_prime_pow hq₁, Finset.mul_sum]
      have h2 : ∑ i ∈ Finset.range (2 * e₂ + 3), q₁ ^ i =
          1 + q₁ + ∑ i ∈ Finset.range (2 * e₂ + 1), q₁ ^ (i + 2) := by
        have hstep : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 2), q₁ ^ i =
            1 + q₁ + ∑ i ∈ Finset.range m, q₁ ^ (i + 2) := by
          intro m
          induction m with
          | zero => simp [Finset.sum_range_succ]
          | succ m ih =>
            rw [show m + 1 + 2 = (m + 2) + 1 by omega, Finset.sum_range_succ, ih,
              Finset.sum_range_succ]
            ring
        exact hstep (2 * e₂ + 1)
      rw [h2]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add, mul_comm]
    have hq2_ge : q₁ + 2 ≤ q₂ := by
      have := Nat.odd_iff.mp hq₁_odd; have := Nat.odd_iff.mp hq₂_odd; omega
    have hstrict : 1 + q₁ + q₁ ^ 2 * σ 1 (q₁ ^ (2 * e₂)) < q₂ ^ 2 * σ 1 (q₂ ^ (2 * e₂)) := by
      have htail : q₁ ^ 2 * (σ 1 (q₁ ^ (2 * e₂)) - 1) ≤ q₂ ^ 2 * (σ 1 (q₂ ^ (2 * e₂)) - 1) := by
        refine Nat.mul_le_mul (Nat.pow_le_pow_left hq₁₂.le 2) ?_
        have hle_σ : σ 1 (q₁ ^ (2 * e₂)) ≤ σ 1 (q₂ ^ (2 * e₂)) := by
          rw [sigma_one_prime_pow hq₁, sigma_one_prime_pow hq₂]
          exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hq₁₂.le i
        omega
      have h1le1 : 1 ≤ σ 1 (q₁ ^ (2 * e₂)) := by
        have := pow_lt_sigma_t28b hq₁ (by omega : 1 ≤ 2 * e₂); omega
      have h1le2 : 1 ≤ σ 1 (q₂ ^ (2 * e₂)) := by
        have := pow_lt_sigma_t28b hq₂ (by omega : 1 ≤ 2 * e₂); omega
      have hexp1 : q₁ ^ 2 * σ 1 (q₁ ^ (2 * e₂)) = q₁ ^ 2 + q₁ ^ 2 * (σ 1 (q₁ ^ (2 * e₂)) - 1) := by
        zify [h1le1]; ring
      have hexp2 : q₂ ^ 2 * σ 1 (q₂ ^ (2 * e₂)) = q₂ ^ 2 + q₂ ^ 2 * (σ 1 (q₂ ^ (2 * e₂)) - 1) := by
        zify [h1le2]; ring
      nlinarith
    omega
  refine ⟨hge, ?_⟩
  have h1 : q₁ ^ (2 * e₂ + 3) ≤ q₁ ^ (2 * e₁ + b₁) := Nat.pow_le_pow_right hq₁.pos hge
  have h2 : q₁ ^ (2 * e₁ + b₁) < q₁ ^ b₁ * σ 1 (q₁ ^ (2 * e₁)) := by
    rw [add_comm, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (pow_lt_sigma_t28b hq₁ (by omega)) (pow_pos hq₁.pos b₁)
  have h3 : q₂ ^ 2 * σ 1 (q₂ ^ (2 * e₂)) < 2 * q₂ ^ (2 * e₂ + 2) := by
    have hs := sigma_lt_two_mul_pow_t28b (q := q₂) (k := 2 * e₂) hq₂
    calc q₂ ^ 2 * σ 1 (q₂ ^ (2 * e₂)) < q₂ ^ 2 * (2 * q₂ ^ (2 * e₂)) :=
          Nat.mul_lt_mul_of_pos_left hs (pow_pos hq₂.pos 2)
      _ = 2 * (q₂ ^ 2 * q₂ ^ (2 * e₂)) := by ring
      _ = 2 * q₂ ^ (2 * e₂ + 2) := by rw [← pow_add, add_comm]
  omega

/-- For `e₂ = 4, b₁ = 2, a₂ ≤ 1`, forces `4 ≤ e₁` in pure `ℕ`. -/
theorem e2_eq_four_b1_eq_two_forces_e1_ge_four_pure_nat
    {q₁ q₂ q₀ e₁ a₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (hq₁₂ : q₁ < q₂)
    (he₁ : 1 ≤ e₁) (ha₂ : a₂ ≤ 1)
    (hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀)
    (hσ2 : σ 1 (q₂ ^ 8) = q₁ ^ 2 * q₀) : 4 ≤ e₁ := by
  by_contra hlt
  have he1_le3 : e₁ ≤ 3 := by omega
  have hq1_ge3 : 3 ≤ q₁ := by have := hq₁.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  have hq2_ge : q₁ + 2 ≤ q₂ := by
    have := Nat.odd_iff.mp hq₁_odd; have := Nat.odd_iff.mp hq₂_odd; omega
  have hq2_8_lt : q₂ ^ 8 < q₁ ^ 2 * q₀ := hσ2 ▸ pow_lt_sigma_t28b hq₂ (by decide)
  have hσ1_lt : σ 1 (q₁ ^ (2 * e₁)) < 2 * q₁ ^ 6 := by
    have h1 : σ 1 (q₁ ^ (2 * e₁)) < 2 * q₁ ^ (2 * e₁) := sigma_lt_two_mul_pow_t28b hq₁
    have h2 : q₁ ^ (2 * e₁) ≤ q₁ ^ 6 := Nat.pow_le_pow_right hq₁.pos (by omega)
    omega
  rcases (by omega : a₂ = 0 ∨ a₂ = 1) with rfl | rfl
  · rw [pow_zero, one_mul] at hσ1
    have hq2_8_ge : q₁ ^ 8 + 16 * q₁ ^ 7 < q₂ ^ 8 := by
      have h1 : (q₁ + 2) ^ 8 ≤ q₂ ^ 8 := Nat.pow_le_pow_left hq2_ge 8
      have h2 : q₁ ^ 8 + 16 * q₁ ^ 7 < (q₁ + 2) ^ 8 := by
        have : (q₁ + 2) ^ 8 = q₁ ^ 8 + 16 * q₁ ^ 7 + 112 * q₁ ^ 6 + 448 * q₁ ^ 5 +
            1120 * q₁ ^ 4 + 1792 * q₁ ^ 3 + 1792 * q₁ ^ 2 + 1024 * q₁ + 256 := by ring
        omega
      omega
    have hq1_σ_lt : q₁ ^ 2 * q₀ < q₁ ^ 8 + 2 * q₁ ^ 7 := by
      rw [← hσ1]
      have h1 : σ 1 (q₁ ^ (2 * e₁)) ≤ σ 1 (q₁ ^ 6) := by
        rw [sigma_one_prime_pow hq₁, sigma_one_prime_pow hq₁]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have h2 : σ 1 (q₁ ^ 6) < q₁ ^ 6 + 2 * q₁ ^ 5 := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁ 6
        have hmul : (q₁ - 1) * σ 1 (q₁ ^ 6) < (q₁ - 1) * (q₁ ^ 6 + 2 * q₁ ^ 5) := by
          have h2le : 2 * q₁ ^ 5 < q₁ ^ 6 := by nlinarith [pow_pos hq₁.pos 4]
          have hpow7 : q₁ ^ (6 + 1) = q₁ ^ 7 := rfl
          have hsub : (q₁ - 1) * (q₁ ^ 6 + 2 * q₁ ^ 5) + 2 * q₁ ^ 5 = q₁ ^ 7 + q₁ ^ 6 := by
            zify [(by omega : 1 ≤ q₁)]; ring
          omega
        exact Nat.lt_of_mul_lt_mul_left hmul
      nlinarith
    omega
  · rw [pow_one] at hσ1
    have hq2_q0_lt : q₂ * q₀ < 2 * q₁ ^ 6 := by omega
    have hq0_pos : 0 < q₀ := by
      have hlt := pow_lt_sigma_t28b hq₁ (by omega : 1 ≤ 2 * e₁)
      have hp : 0 < q₂ * q₀ := by omega
      exact Nat.pos_of_mul_pos_left hp
    have hq0_lt : q₀ < 2 * q₁ ^ 5 := by
      have : q₁ * q₀ < q₂ * q₀ := Nat.mul_lt_mul_of_pos_right hq₁₂ hq0_pos
      have : q₁ * q₀ < q₁ * (2 * q₁ ^ 5) := by
        calc q₁ * q₀ < 2 * q₁ ^ 6 := by omega
          _ = q₁ * (2 * q₁ ^ 5) := by ring
      exact Nat.lt_of_mul_lt_mul_left this
    have hq2_8_gt : 2 * q₁ ^ 7 < q₂ ^ 8 := by
      have h1 : q₁ ^ 8 < q₂ ^ 8 := Nat.pow_lt_pow_left hq₁₂ (by decide)
      have h2 : 2 * q₁ ^ 7 < q₁ ^ 8 := by nlinarith [pow_pos hq₁.pos 6]
      omega
    nlinarith

/-- For `Case 3A` (`e₂ = 2, a₂ = 1`), `b₁ ≤ 1`, and `e₁ = 1 → b₁ = 0`. -/
theorem a2_eq_one_e2_eq_two_b1_pure_nat
    {q₁ q₂ q₀ e₁ b₁ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (he₁ : 1 ≤ e₁) (hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₂) (hσ2 : σ 1 (q₂ ^ 4) = q₁ ^ b₁ * q₀) :
    b₁ ≤ 1 ∧ (e₁ = 1 → b₁ = 0) := by
  have hq2_mod : q₂ % q₁ = 1 := by
    have hsplit : σ 1 (q₁ ^ (2 * e₁)) = 1 + q₁ * σ 1 (q₁ ^ (2 * e₁ - 1)) := by
      have h1 := one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e₁)
      have h2 := one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e₁ - 1)
      have hpow : q₁ ^ (2 * e₁ + 1) = q₁ * q₁ ^ (2 * e₁ - 1 + 1) := by
        rw [← pow_succ']; congr 1; omega
      have hmul : (q₁ - 1) * σ 1 (q₁ ^ (2 * e₁)) =
          (q₁ - 1) * (1 + q₁ * σ 1 (q₁ ^ (2 * e₁ - 1))) := by
        zify [hq₁.one_le] at h1 h2 ⊢
        have hpz : (q₁ : ℤ) ^ (2 * e₁ + 1) = (q₁ : ℤ) * (q₁ : ℤ) ^ (2 * e₁ - 1 + 1) := by exact_mod_cast hpow
        nlinarith
      exact Nat.eq_of_mul_eq_mul_left (by have := hq₁.two_le; omega) hmul
    rw [← hσ1, hsplit, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq₁.one_lt]
  have hb1_imp_q1_eq5 : 1 ≤ b₁ → q₁ = 5 := by
    intro hb1
    have hdvd : q₁ ∣ σ 1 (q₂ ^ 4) := hσ2 ▸ dvd_mul_of_dvd_left (dvd_pow_self q₁ (by omega)) q₀
    have : Fact q₁.Prime := ⟨hq₁⟩
    have hq2_z : (q₂ : ZMod q₁) = 1 := by
      have : q₂ % q₁ = 1 % q₁ := by rw [hq2_mod, Nat.mod_eq_of_lt hq₁.one_lt]
      exact_mod_cast (ZMod.natCast_eq_natCast_iff' q₂ 1 q₁).mpr this
    have h5_z : ((5 : ℕ) : ZMod q₁) = 0 := by
      have hz : ((σ 1 (q₂ ^ 4) : ℕ) : ZMod q₁) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [sigma_one_prime_pow hq₂, Nat.cast_sum] at hz
      simpa only [Nat.cast_pow, hq2_z, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] using hz
    have hq1_dvd5 : q₁ ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q₁).mp h5_z
    exact (Nat.prime_dvd_prime_iff_eq hq₁ (by decide : Nat.Prime 5)).mp hq1_dvd5
  have hb1_le1 : b₁ ≤ 1 := by
    by_contra h2
    have hq1_5 : q₁ = 5 := hb1_imp_q1_eq5 (by omega)
    rw [hq1_5] at hσ2
    have h25 : 25 ∣ σ 1 (q₂ ^ 4) := hσ2 ▸ dvd_mul_of_dvd_left (show 5 ^ 2 ∣ 5 ^ b₁ from Nat.pow_dvd_pow 5 (by omega)) q₀
    rw [sigma_one_prime_pow hq₂] at h25
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h25
    exact not_twentyfive_dvd_phi5 q₂ (by convert h25 using 1; ring)
  refine ⟨hb1_le1, fun he1_eq1 ↦ ?_⟩
  by_contra hb0
  have hb1_eq1 : b₁ = 1 := by omega
  have hq1_5 : q₁ = 5 := hb1_imp_q1_eq5 (by omega)
  rw [hq1_5, he1_eq1, mul_one] at hσ1
  have hq2_31 : q₂ = 31 := by
    rw [← hσ1, sigma_one_prime_pow (by decide : Nat.Prime 5)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [hq1_5, hb1_eq1, pow_one, hq2_31] at hσ2
  have hval : σ 1 (31 ^ 4) = 5 * (11 * 17351) := by
    rw [sigma_one_prime_pow (by decide : Nat.Prime 31)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [hval] at hσ2
  have hq0_eq : q₀ = 11 * 17351 := by omega
  rw [hq0_eq] at hq₀
  exact (Nat.not_prime_mul (by decide : 11 ≠ 1) (by decide : 17351 ≠ 1)) hq₀

/-- Sector 2 (`v = 1, e_b = 1, a_b = 2`): watertight pure `ℕ` elimination via `5 * L^2 + 8 * L + 8 ≡ 5 [8]`. -/
theorem sector2_v1_eb1_ab2_impossible_pure_nat
    {L M qb q₃ : ℕ} (hL_odd : Odd L) (hqb_odd : Odd qb) (hq3_odd : Odd q₃)
    (hqb3 : qb < q₃) (_hqb_ge3 : 3 ≤ qb)
    (h1 : qb ^ 2 + qb + 1 = L * q₃) (h2 : q₃ ^ 2 + q₃ + 1 = M * qb ^ 2) : False := by
  have hq3_ge : qb + 2 ≤ q₃ := by
    have := Nat.odd_iff.mp hqb_odd; have := Nat.odd_iff.mp hq3_odd; omega
  have hL_lt_qb : L < qb := by
    have : L * (qb + 2) ≤ qb ^ 2 + qb + 1 := by nlinarith
    nlinarith
  have hL_le : L + 2 ≤ qb := by
    have := Nat.odd_iff.mp hL_odd; have := Nat.odd_iff.mp hqb_odd; omega
  have hid : (L * q₃) ^ 2 + L * (L * q₃) + L ^ 2 = L ^ 2 * M * qb ^ 2 := by
    calc (L * q₃) ^ 2 + L * (L * q₃) + L ^ 2 = L ^ 2 * (q₃ ^ 2 + q₃ + 1) := by ring
      _ = L ^ 2 * (M * qb ^ 2) := by rw [h2]
      _ = L ^ 2 * M * qb ^ 2 := by ring
  rw [← h1] at hid
  set S : ℕ := (L + 2) * qb + L ^ 2 + L + 1
  have hS_dvd : qb ^ 2 ∣ S := by
    have hsplit : (qb ^ 2 + qb + 1) ^ 2 + L * (qb ^ 2 + qb + 1) + L ^ 2 =
        qb ^ 2 * (qb ^ 2 + 2 * qb + 3 + L) + S := by dsimp only [S]; ring
    rw [hsplit] at hid
    exact (Nat.dvd_add_right (dvd_mul_right (qb ^ 2) _)).mp ⟨L ^ 2 * M, by rw [hid]; ring⟩
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hS_lt : S < 2 * qb ^ 2 := by dsimp only [S]; nlinarith
  rcases hS_dvd with ⟨k, hk⟩
  have hk_eq1 : k = 1 := by
    have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hk_lt2 : k < 2 := by
      by_contra h2; have : 2 * qb ^ 2 ≤ qb ^ 2 * k := by nlinarith
      omega
    omega
  rw [hk_eq1, mul_one] at hk
  have hsq : (2 * qb - (L + 2)) ^ 2 = 5 * L ^ 2 + 8 * L + 8 := by
    have hsub : L + 2 ≤ 2 * qb := by omega
    zify [hsub]
    have hkz : (L + 2 : ℤ) * (qb : ℤ) + (L : ℤ) ^ 2 + (L : ℤ) + 1 = (qb : ℤ) ^ 2 := by
      exact_mod_cast hk
    nlinarith
  have hmod_rhs : (5 * L ^ 2 + 8 * L + 8) % 8 = 5 := by
    rcases hL_odd with ⟨t, rfl⟩
    rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have : 5 * (2 * (u + u) + 1) ^ 2 + 8 * (2 * (u + u) + 1) + 8 =
          8 * (10 * u ^ 2 + 9 * u + 2) + 5 := by ring
      omega
    · have : 5 * (2 * (2 * u + 1) + 1) ^ 2 + 8 * (2 * (2 * u + 1) + 1) + 8 =
          8 * (10 * u ^ 2 + 19 * u + 9) + 5 := by ring
      omega
  have hmod_lhs : ((2 * qb - (L + 2)) ^ 2) % 8 ≠ 5 := by
    set u := (2 * qb - (L + 2)) % 8
    have hu : u < 8 := Nat.mod_lt _ (by decide)
    have hpow : ((2 * qb - (L + 2)) ^ 2) % 8 = (u ^ 2) % 8 := Nat.pow_mod _ 2 8
    rw [hpow]
    have hcheck : ∀ y : Fin 8, (y.val ^ 2) % 8 ≠ 5 := by decide
    exact hcheck ⟨u, hu⟩
  exact hmod_lhs (hsq ▸ hmod_rhs)

/-- Sector 2 (`v = 0, u = 1, a₀ ≥ 3`): pure `ℕ` bound `(q₀ * q_b)^7 < 8 * q₃^6`. -/
theorem sector2_v0_u1_a0_ge_three_pure_nat
    {q₀ qb q₃ a₀ ab eb : ℕ} (hqb : qb.Prime)
    (heb : 1 ≤ eb) (ha0 : 3 ≤ a₀) (hab : 1 ≤ ab)
    (hσb : σ 1 (qb ^ (2 * eb)) = q₀) (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * qb ^ ab) :
    (q₀ * qb) ^ 7 < 8 * q₃ ^ 6 := by
  have hqb2_lt : qb ^ 2 < q₀ := lt_of_le_of_lt (Nat.pow_le_pow_right hqb.pos (by omega : 2 ≤ 2 * eb))
    (hσb ▸ pow_lt_sigma_t28b hqb (by omega))
  have hq0_pos : 0 < q₀ := by have := pow_pos hqb.pos 2; omega
  have hq03_qb_lt : q₀ ^ 3 * qb < 2 * q₃ ^ 2 := by
    have h1 : q₀ ^ 3 * qb ≤ q₀ ^ a₀ * qb ^ ab := by
      have hqb1 : qb ≤ qb ^ ab := by simpa only [pow_one] using Nat.pow_le_pow_right hqb.pos hab
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hq0_pos ha0) hqb1
    have h2 : q₃ ^ 2 + q₃ + 1 < 2 * q₃ ^ 2 := by
      have hq0_ge5 : 5 ≤ q₀ := by have := hqb.two_le; nlinarith
      have h27 : 27 ≤ q₀ ^ 3 * qb := by
        have h3 : 27 ≤ q₀ ^ 3 := le_trans (by decide : 27 ≤ 5 ^ 3) (Nat.pow_le_pow_left hq0_ge5 3)
        have := hqb.two_le; nlinarith
      have : 2 ≤ q₃ := by
        by_contra hlt; interval_cases q₃ <;> norm_num at hσ3 <;> omega
      nlinarith
    omega
  have hmul : q₀ ^ 2 * (q₀ * qb) ^ 7 < q₀ ^ 2 * (8 * q₃ ^ 6) := by
    calc q₀ ^ 2 * (q₀ * qb) ^ 7 = (q₀ ^ 3 * qb) ^ 3 * (qb ^ 2) ^ 2 := by ring
      _ < (2 * q₃ ^ 2) ^ 3 * q₀ ^ 2 :=
          Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hq03_qb_lt (by decide)) (Nat.pow_lt_pow_left hqb2_lt (by decide))
      _ = q₀ ^ 2 * (8 * q₃ ^ 6) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Sector 2 (`v = 1, u = 0, a₀ = 2`): pure `ℕ` elimination via `(2q₀ - 1)(2q₀ + 1) = 3^(4eb + 1)`. -/
theorem sector2_v1_u0_a0_eq_two_impossible_pure_nat
    {q₀ q₃ eb : ℕ} (hq₀ : q₀.Prime) (_heb : 1 ≤ eb)
    (hσ3 : σ 1 (3 ^ (2 * eb)) = q₃) (hphi : q₃ ^ 2 + q₃ + 1 = 3 * q₀ ^ 2) : False := by
  have hgeom : 2 * q₃ + 1 = 3 ^ (2 * eb + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * eb)
    rw [hσ3] at h; omega
  have hid : (2 * q₀ - 1) * (2 * q₀ + 1) = 3 ^ (4 * eb + 1) := by
    have h4 : 12 * q₀ ^ 2 = (2 * q₃ + 1) ^ 2 + 3 := by linarith
    rw [hgeom] at h4
    have hpow : (3 ^ (2 * eb + 1)) ^ 2 = 3 * 3 ^ (4 * eb + 1) := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    rw [hpow] at h4
    have h3 : 4 * q₀ ^ 2 - 1 = 3 ^ (4 * eb + 1) := by omega
    have hfac : (2 * q₀ - 1) * (2 * q₀ + 1) + 1 = 4 * q₀ ^ 2 := by
      zify [(by have := hq₀.two_le; omega : 1 ≤ 2 * q₀)]; ring
    omega
  have hcop : Nat.Coprime (2 * q₀ - 1) (2 * q₀ + 1) := by
    have hd : (2 * q₀ - 1).gcd (2 * q₀ + 1) ∣ 2 := by
      set g := (2 * q₀ - 1).gcd (2 * q₀ + 1)
      have h1 : g ∣ 2 * q₀ - 1 := Nat.gcd_dvd_left _ _
      have h2 : g ∣ 2 * q₀ + 1 := Nat.gcd_dvd_right _ _
      have hsub : (2 * q₀ + 1) - (2 * q₀ - 1) = 2 := by have := hq₀.two_le; omega
      rw [← hsub]; exact Nat.dvd_sub h2 h1
    have hodd_l : Odd (2 * q₀ - 1) := ⟨q₀ - 1, by have := hq₀.one_le; omega⟩
    have hodd_g : Odd ((2 * q₀ - 1).gcd (2 * q₀ + 1)) := by
      rcases Nat.even_or_odd ((2 * q₀ - 1).gcd (2 * q₀ + 1)) with hev | hod
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd_l)
          (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) (Nat.gcd_dvd_left _ _)))
      · exact hod
    have hle : (2 * q₀ - 1).gcd (2 * q₀ + 1) ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < (2 * q₀ - 1).gcd (2 * q₀ + 1) := Nat.gcd_pos_of_pos_right _ (by omega)
    have := Nat.odd_iff.mp hodd_g; omega
  have hdvd3 : 2 * q₀ - 1 ∣ 3 ^ (4 * eb + 1) := ⟨2 * q₀ + 1, hid.symm⟩
  rcases (Nat.dvd_prime_pow Nat.prime_three).mp hdvd3 with ⟨k, _, hk⟩
  rcases (by omega : k = 0 ∨ 1 ≤ k) with rfl | hk1
  · rw [pow_zero] at hk; have := hq₀.two_le; omega
  · have h3_l : 3 ∣ 2 * q₀ - 1 := hk ▸ dvd_pow_self 3 (by omega)
    have h3_r : 3 ∣ 2 * q₀ + 1 := by
      have hdvd_r : 2 * q₀ + 1 ∣ 3 ^ (4 * eb + 1) := ⟨2 * q₀ - 1, by linarith⟩
      rcases (Nat.dvd_prime_pow Nat.prime_three).mp hdvd_r with ⟨j, _, hj⟩
      have hj1 : 1 ≤ j := by
        by_contra h0; have : j = 0 := by omega
        rw [this, pow_zero] at hj; have := hq₀.two_le; omega
      exact hj ▸ dvd_pow_self 3 (by omega)
    have h3_g : 3 ∣ (2 * q₀ - 1).gcd (2 * q₀ + 1) := Nat.dvd_gcd h3_l h3_r
    rw [hcop.gcd_eq_one] at h3_g
    exact (by decide : ¬ 3 ∣ 1) h3_g

/-- `omega` dichotomies for `(e₁ = 5, b₁ = 2, a₂ = 1)` and `(e₁ = 6, b₁ = 3, a₂ = 1)`. -/
theorem omega_dichotomy_e1_five_six_pure_nat :
    (∀ g₁ g₂ : ℕ, g₁ ≤ 8 → g₂ ≤ 5 →
      7 * g₁ + 12 * g₂ ≤ 76 ∨ (78 ≤ 7 * g₁ + 12 * g₂ ∧ 1 ≤ g₁ ∧ 1 ≤ g₂)) ∧
    (∀ g₁ g₂ : ℕ, g₁ ≤ 9 → g₂ ≤ 5 →
      7 * g₁ + 15 * g₂ ≤ 91 ∨ (93 ≤ 7 * g₁ + 15 * g₂ ∧ 1 ≤ g₁ ∧ 1 ≤ g₂)) := by
  constructor <;> intro g₁ g₂ h1 h2 <;> omega

/-! ### Stage 2 — `e₀ = 3` *abc* engines (`Eq1`, `Eq2`, `q₀ ∣ g + 1`) & combinators -/

private theorem abc_nat_pow_t28b (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_t28b (a * b * c)) hrad
  have hrad_r : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by positivity)) hK_pos.le)
  have hpow : (c : ℝ) ^ N < (K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N :=
    pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg c) hN.ne'
  have hrpow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN_rpos.ne']; push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, hrpow] at hpow
  exact hpow

private theorem lt_pow_of_pow_lt_pow_mul_t28b
    {x M : ℝ} {a b E : ℕ} (hM1 : 1 ≤ M) (_ha : 0 < a)
    (hlt : x ^ a < M ^ b) (hbe : b ≤ E * a) :
    x < M ^ E := by
  have h1 : x ^ a < (M ^ E) ^ a := by
    calc x ^ a < M ^ b := hlt
      _ ≤ M ^ (E * a) := pow_le_pow_right₀ hM1 hbe
      _ = (M ^ E) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (pow_nonneg (by linarith) E) h1

/-- Exact `Eq1` engine for `e₀ = 3` (all `N ≥ 1`, all `R_g ≥ rad(g)`). -/
theorem e0_three_eq1_exact_n_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 0 < N)
    {n q₀ R_g : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hRg_pos : 0 < R_g) (hRg : ∀ r ∈ (eulerGeneratorCofactor P q₀).primeFactors, r ∣ R_g) :
    let g := eulerGeneratorCofactor P q₀
    (g : ℝ) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (R_g : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 8) := by
  intro g
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ 6) := by
    have h := hstruct.2.1; rw [he3] at h; exact h
  clear hstruct
  have hgeom : 1 + (q₀ - 1) * (g * P.p) = q₀ ^ 7 := by
    rw [mul_comm g P.p, hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
  have hrad : radical (1 * ((q₀ - 1) * (g * P.p)) * q₀ ^ 7) ≤ q₀ * (q₀ - 1) * R_g * P.p := by
    refine radical_le_of_dvd_t28b (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀_p.pos (by have := hq₀_p.two_le; omega)) hRg_pos) P.hp_prime.pos) fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    rw [one_mul] at hd
    rcases hr_p.dvd_mul.mp hd with h1 | h2
    · rcases hr_p.dvd_mul.mp h1 with hq1 | hgp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1 q₀) R_g) P.p
      · rcases hr_p.dvd_mul.mp hgp with hrg | hrp
        · have hr_mem : r ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_p, hrg, hg_pos.ne'⟩
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hRg r hr_mem) _) P.p
        · exact dvd_mul_of_dvd_right hrp _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr_p.dvd_of_dvd_pow h2) _) R_g) P.p
  have habc := abc_nat_pow_t28b K hABC N (by decide : 0 < 1)
    (Nat.mul_pos (by have := hq₀_p.two_le; omega) (Nat.mul_pos hg_pos P.hp_prime.pos))
    hgeom (Nat.coprime_one_left _) hrad hN
  have hR_mul_g : (q₀ * (q₀ - 1) * R_g * P.p) * g < q₀ ^ 8 * R_g := by
    have h1 : (q₀ - 1) * (g * P.p) < q₀ ^ 7 := by omega
    calc (q₀ * (q₀ - 1) * R_g * P.p) * g = q₀ * R_g * ((q₀ - 1) * (g * P.p)) := by ring
      _ < q₀ * R_g * q₀ ^ 7 := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos hq₀_p.pos hRg_pos)
      _ = q₀ ^ 8 * R_g := by ring
  have hR_mul_g_r : ((q₀ * (q₀ - 1) * R_g * P.p : ℕ) : ℝ) * (g : ℝ) < (q₀ : ℝ) ^ 8 * (R_g : ℝ) := by
    exact_mod_cast hR_mul_g
  have hmul := mul_lt_mul_of_pos_right habc (pow_pos (Nat.cast_pos.mpr hg_pos) (N + 1))
  have hL : ((q₀ ^ 7 : ℕ) : ℝ) ^ N * (g : ℝ) ^ (N + 1) = (q₀ : ℝ) ^ (7 * N) * (g : ℝ) ^ (N + 1) := by
    rw [Nat.cast_pow, ← pow_mul]
  have hR_bd : K (1 / (N : ℝ)) ^ N * ((q₀ * (q₀ - 1) * R_g * P.p : ℕ) : ℝ) ^ (N + 1) * (g : ℝ) ^ (N + 1) <
      (q₀ : ℝ) ^ (7 * N) * (K (1 / (N : ℝ)) ^ N * (R_g : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 8)) := by
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
    have hpow := pow_lt_pow_left₀ hR_mul_g_r (by positivity) (by omega : N + 1 ≠ 0)
    rw [mul_pow, mul_pow, ← pow_mul] at hpow
    calc K (1 / (N : ℝ)) ^ N * ((q₀ * (q₀ - 1) * R_g * P.p : ℕ) : ℝ) ^ (N + 1) * (g : ℝ) ^ (N + 1)
        = K (1 / (N : ℝ)) ^ N * (((q₀ * (q₀ - 1) * R_g * P.p : ℕ) : ℝ) ^ (N + 1) * (g : ℝ) ^ (N + 1)) := by ring
      _ < K (1 / (N : ℝ)) ^ N * ((q₀ : ℝ) ^ (8 * (N + 1)) * (R_g : ℝ) ^ (N + 1)) :=
          mul_lt_mul_of_pos_left hpow (by positivity)
      _ = (q₀ : ℝ) ^ (7 * N) * (K (1 / (N : ℝ)) ^ N * (R_g : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 8)) := by
          have hexp : (q₀ : ℝ) ^ (8 * (N + 1)) = (q₀ : ℝ) ^ (7 * N) * (q₀ : ℝ) ^ (N + 8) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]; ring
  rw [hL] at hmul
  exact lt_of_mul_lt_mul_left (lt_trans hmul hR_bd) (by positivity)

/-- Exact `Eq2` engine (`G = 1`, `g < q₀^2`) for `e₀ = 3` (all `N ≥ 7`). -/
theorem e0_three_eq2_G1_exact_n_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 7 ≤ N)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (_hq₁₂ : q₁ < q₂) (_hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hg_lt : eulerGeneratorCofactor P q₀ < q₀ ^ 2)
    (hG1 : ¬ (q₀ ∣ eulerGeneratorCofactor P q₀ + 1)) :
    let g := eulerGeneratorCofactor P q₀
    (q₀ : ℝ) ^ (2 * N - 12) <
      (4 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (g : ℝ) ^ (N + 1) *
        ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * (N + 1)) := by
  intro g
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_ge7 : 7 ≤ q₀ := by
    have hq1_ge2 : 2 ≤ q₁ := hq₁_p.two_le
    have hq1_ne2 : q₁ ≠ 2 := by
      intro h2
      have h2n : 2 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        have hd_m2 : P.index ∣ P.m ^ 2 := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
        exact dvd_mul_of_dvd_right (dvd_trans (h2 ▸ Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2) _
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    have hq2_ge5 : 5 ≤ q₂ := by
      have hne4 : q₂ ≠ 4 := fun h4 ↦ by rw [h4] at hq₂_p; exact (by decide : ¬ Nat.Prime 4) hq₂_p
      omega
    have hne6 : q₀ ≠ 6 := fun h6 ↦ by rw [h6] at hq₀_p; exact (by decide : ¬ Nat.Prime 6) hq₀_p
    omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ 6) := by have h := hstruct.2.1; rw [he3] at h; exact h
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have heq2 : (g * (q₀ - 1) - 1) + q₀ ^ 7 = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.2.2.1; rw [he3] at h; exact h
  clear hstruct
  have hcop : Nat.Coprime (g * (q₀ - 1) - 1) (q₀ ^ 7) := by
    refine Nat.Coprime.pow_right 7 (hq₀_p.coprime_iff_not_dvd.mpr fun hq_dvd ↦ hG1 ?_).symm
    have hsum : (g * (q₀ - 1) - 1) + (g + 1) = g * q₀ := by
      have h1 : 1 ≤ g * (q₀ - 1) := by omega
      zify [h1, hq₀_p.one_le]; ring
    exact (Nat.dvd_add_right hq_dvd).mp (hsum.symm ▸ dvd_mul_left q₀ g)
  set a := g * (q₀ - 1) - 1
  set R_nat := a * q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v
  have hR_pos : 0 < R_nat := by
    dsimp only [R_nat]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq₀_p.pos) (by omega))
      (Nat.mul_pos hq₁_p.pos hq₂_p.pos)) P.hv_pos
  have hrad : radical (a * q₀ ^ 7 * (2 * g * (q₀ - 1) * P.s * P.v ^ 2)) ≤ R_nat := by
    refine radical_le_of_dvd_t28b hR_pos fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    have hr_gs : ∀ {x : ℕ}, x ∣ P.index → r ∣ x → r ∣ q₀ * (q₁ * q₂) := by
      intro x hx hrx
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hrx hx, (index_pos_t28b P).ne'⟩
      rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
      rcases hr_d with rfl | rfl | rfl
      · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      · exact dvd_mul_right _ _
    have hdvd_R_of_q012 : r ∣ q₀ * (q₁ * q₂) → r ∣ R_nat := fun h ↦
      dvd_trans h ⟨a * (2 * (q₀ - 1)) * P.v, by dsimp only [R_nat]; ring⟩
    rcases hr_p.dvd_mul.mp hd with h1 | h2
    · rcases hr_p.dvd_mul.mp h1 with hra | hrq
      · exact dvd_trans hra ⟨q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v, by dsimp only [R_nat]; ring⟩
      · exact dvd_trans (hr_p.dvd_of_dvd_pow hrq) ⟨a * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v, by dsimp only [R_nat]; ring⟩
    · rcases hr_p.dvd_mul.mp h2 with h2a | hrv2
      · rcases hr_p.dvd_mul.mp h2a with h2b | hrs
        · rcases hr_p.dvd_mul.mp h2b with h2c | hrq1
          · rcases hr_p.dvd_mul.mp h2c with hr2 | hrg
            · exact dvd_trans hr2 ⟨a * q₀ * (q₀ - 1) * (q₁ * q₂) * P.v, by dsimp only [R_nat]; ring⟩
            · exact hdvd_R_of_q012 (hr_gs hg_dvd_d hrg)
          · exact dvd_trans hrq1 ⟨a * q₀ * 2 * (q₁ * q₂) * P.v, by dsimp only [R_nat]; ring⟩
        · exact hdvd_R_of_q012 (hr_gs ⟨P.u ^ 2, rfl⟩ hrs)
      · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrv2) _
  have habc := abc_nat_pow_t28b K hABC N (by omega : 0 < a) (pow_pos hq₀_p.pos 7) heq2 hcop hrad (by omega)
  have hc_gt : (q₀ : ℝ) ^ (7 * N) < ((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℝ) ^ N := by
    have hc_nat : q₀ ^ 7 < 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by omega
    have h1 : (q₀ ^ 7 : ℝ) < ((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc_nat
    have h2 := pow_lt_pow_left₀ h1 (by positivity) (by omega : N ≠ 0)
    rwa [← pow_mul] at h2
  have hgv2 : g * P.v ^ 2 < q₀ ^ 6 := by
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        zero_add, add_comm] using h
    have h2gv : 2 * g * P.v ^ 2 ≤ σ 1 (q₀ ^ 6) + g := by
      have hs1 : 1 ≤ P.s := P.hs_pos
      have hmul : g * (P.p + 1) = σ 1 (q₀ ^ 6) + g := by linarith
      calc 2 * g * P.v ^ 2 = 2 * 1 * g * P.v ^ 2 := by ring
        _ ≤ 2 * P.s * g * P.v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs1))
        _ = g * (2 * P.s * P.v ^ 2) := by ring
        _ = σ 1 (q₀ ^ 6) + g := by rw [← hp1, hmul]
    have hσ_lt : 6 * σ 1 (q₀ ^ 6) < 7 * q₀ ^ 6 := by
      have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ 6) = q₀ ^ 7 := one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
      have h1 : 6 * (q₀ - 1) * σ 1 (q₀ ^ 6) < 6 * q₀ ^ 7 := by
        have : (q₀ - 1) * σ 1 (q₀ ^ 6) < q₀ ^ 7 := by omega
        nlinarith
      have h2 : 6 * q₀ ≤ 7 * (q₀ - 1) := by omega
      have h3 : (q₀ - 1) * (6 * σ 1 (q₀ ^ 6)) < (q₀ - 1) * (7 * q₀ ^ 6) := by
        calc (q₀ - 1) * (6 * σ 1 (q₀ ^ 6)) = 6 * (q₀ - 1) * σ 1 (q₀ ^ 6) := by ring
          _ < 6 * q₀ ^ 7 := h1
          _ = (6 * q₀) * q₀ ^ 6 := by ring
          _ ≤ (7 * (q₀ - 1)) * q₀ ^ 6 := Nat.mul_le_mul_right _ h2
          _ = (q₀ - 1) * (7 * q₀ ^ 6) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have hg_small : 6 * g < 5 * q₀ ^ 6 := by
      have hq4 : 6 ≤ q₀ ^ 4 := le_trans (by decide : 6 ≤ 7 ^ 4) (Nat.pow_le_pow_left hq₀_ge7 4)
      calc 6 * g < 6 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_left hg_lt (by decide)
        _ ≤ q₀ ^ 4 * q₀ ^ 2 := Nat.mul_le_mul_right _ hq4
        _ = q₀ ^ 6 := by ring
        _ ≤ 5 * q₀ ^ 6 := by omega
    have hsum6 : 6 * (2 * g * P.v ^ 2) < 6 * (2 * q₀ ^ 6) := by omega
    nlinarith
  have hR_sq : R_nat ^ 2 < 4 * q₀ ^ 12 * g * (q₁ * q₂) ^ 2 := by
    have ha_lt : a < g * q₀ := by
      have : g * (q₀ - 1) ≤ g * q₀ := Nat.mul_le_mul_left g (Nat.sub_le q₀ 1)
      omega
    have hR_lt : R_nat < 2 * g * q₀ ^ 3 * (q₁ * q₂) * P.v := by
      dsimp only [R_nat]
      have h1 : a * q₀ * (2 * (q₀ - 1)) < (g * q₀) * q₀ * (2 * q₀) := by
        have haq : a * q₀ < g * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right ha_lt hq₀_p.pos
        have h2q : 2 * (q₀ - 1) < 2 * q₀ := by omega
        exact Nat.mul_lt_mul'' haq h2q
      calc a * q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v
          < (g * q₀ * q₀ * (2 * q₀)) * (q₁ * q₂) * P.v :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hq₁_p.pos hq₂_p.pos)) P.hv_pos
        _ = 2 * g * q₀ ^ 3 * (q₁ * q₂) * P.v := by ring
    calc R_nat ^ 2 < (2 * g * q₀ ^ 3 * (q₁ * q₂) * P.v) ^ 2 := Nat.pow_lt_pow_left hR_lt (by decide)
      _ = 4 * q₀ ^ 6 * g * (q₁ * q₂) ^ 2 * (g * P.v ^ 2) := by ring
      _ < 4 * q₀ ^ 6 * g * (q₁ * q₂) ^ 2 * q₀ ^ 6 :=
          Nat.mul_lt_mul_of_pos_left hgv2 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hq₀_p.pos 6)) hg_pos) (pow_pos (Nat.mul_pos hq₁_p.pos hq₂_p.pos) 2))
      _ = 4 * q₀ ^ 12 * g * (q₁ * q₂) ^ 2 := by ring
  have hsq := pow_lt_pow_left₀ (lt_trans hc_gt habc) (by positivity) (by decide : 2 ≠ 0)
  have hR_sq_r : ((R_nat : ℝ) ^ 2) ^ (N + 1) <
      ((4 : ℝ) * (q₀ : ℝ) ^ 12 * (g : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) ^ 2) ^ (N + 1) := by
    refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
    exact_mod_cast hR_sq
  have hcomb : (q₀ : ℝ) ^ (14 * N) <
      (q₀ : ℝ) ^ (12 * (N + 1)) *
        ((4 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (g : ℝ) ^ (N + 1) * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * (N + 1))) := by
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
    calc (q₀ : ℝ) ^ (14 * N) = ((q₀ : ℝ) ^ (7 * N)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      _ < (K (1 / (N : ℝ)) ^ N * (R_nat : ℝ) ^ (N + 1)) ^ 2 := hsq
      _ = K (1 / (N : ℝ)) ^ (2 * N) * ((R_nat : ℝ) ^ 2) ^ (N + 1) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm N 2, mul_comm (N + 1) 2]
      _ < K (1 / (N : ℝ)) ^ (2 * N) * ((4 : ℝ) * (q₀ : ℝ) ^ 12 * (g : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) ^ 2) ^ (N + 1) :=
          mul_lt_mul_of_pos_left hR_sq_r (by positivity)
      _ = (q₀ : ℝ) ^ (12 * (N + 1)) *
            ((4 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (g : ℝ) ^ (N + 1) * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * (N + 1))) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have hexp : (q₀ : ℝ) ^ (14 * N) = (q₀ : ℝ) ^ (12 * (N + 1)) * (q₀ : ℝ) ^ (2 * N - 12) := by
    rw [← pow_add]; congr 1; omega
  rw [hexp] at hcomb
  exact lt_of_mul_lt_mul_left hcomb (by positivity)

/-- Unified `q₀ ∣ g + 1` engine (`G = q₀` and `g = q₀^2 - q₀ - 1`) at `N = 96` for `e₀ = 3`. -/
theorem e0_three_q0_dvd_g_add_one_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (_hq₁₂ : q₁ < q₂) (_hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hg_lt : eulerGeneratorCofactor P q₀ < q₀ ^ 2)
    (hqv : q₀ ∣ P.v → eulerGeneratorCofactor P q₀ = q₀ ^ 2 - q₀ - 1)
    (hG : q₀ ∣ eulerGeneratorCofactor P q₀ + 1) :
    (q₀ : ℝ) ^ 175 <
      (4 : ℝ) ^ 97 * (max (K (1 / 96)) 1) ^ 288 * ((q₁ * q₂ : ℕ) : ℝ) ^ 291 := by
  set g := eulerGeneratorCofactor P q₀
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hKM : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_ge7 : 7 ≤ q₀ := by
    have hq1_ge2 : 2 ≤ q₁ := hq₁_p.two_le
    have hq1_ne2 : q₁ ≠ 2 := by
      intro h2
      have h2n : 2 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        have hd_m2 : P.index ∣ P.m ^ 2 := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
        exact dvd_mul_of_dvd_right (dvd_trans (h2 ▸ Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2) _
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    have hq2_ge5 : 5 ≤ q₂ := by
      have hne4 : q₂ ≠ 4 := fun h4 ↦ by rw [h4] at hq₂_p; exact (by decide : ¬ Nat.Prime 4) hq₂_p
      omega
    have hne6 : q₀ ≠ 6 := fun h6 ↦ by rw [h6] at hq₀_p; exact (by decide : ¬ Nat.Prime 6) hq₀_p
    omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hg_odd : Odd g := hstruct.2.2.1
  have hpg : P.p * g = σ 1 (q₀ ^ 6) := by have h := hstruct.2.1; rw [he3] at h; exact h
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have heq2 : (g * (q₀ - 1) - 1) + q₀ ^ 7 = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.2.2.1; rw [he3] at h; exact h
  have hq0_p1_iff : q₀ ∣ P.p + 1 ↔ q₀ ∣ g + 1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hstruct
  have hg_supp : ∀ r ∈ g.primeFactors, r ∣ q₁ * q₂ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_g := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hg_dvd_d, (index_pos_t28b P).ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exfalso
      have hr_σ : r ∣ σ 1 (r ^ 6) := hpg ▸ dvd_mul_of_dvd_right hr_g P.p
      exact hq₀_p.not_dvd_one (by
        rw [← (coprime_prime_sigma_one_prime_pow hq₀_p 6).gcd_eq_one]
        exact Nat.dvd_gcd dvd_rfl hr_σ)
  have heq1_96 : (g : ℝ) ^ 97 < M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97 * (q₀ : ℝ) ^ 104 := by
    have h := e0_three_eq1_exact_n_abc K hABC 96 (by decide) hodd hperf P hα1 hq₀ hp_dvd he3
      (Nat.mul_pos hq₁_p.pos hq₂_p.pos) hg_supp
    have hK_M : K (1 / ((96 : ℕ) : ℝ)) ^ 96 ≤ M₉₆ ^ 96 := by
      have : ((96 : ℕ) : ℝ) = 96 := by norm_num
      rw [this]; exact pow_le_pow_left₀ hK_pos.le hKM 96
    exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_M (by positivity)) (by positivity))
  have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_p.one_le
  have hq12_ge1 : (1 : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hq₁_p.pos hq₂_p.pos)
  by_cases hgeq : g = q₀ ^ 2 - q₀ - 1
  · have hq02_lt : q₀ ^ 2 < 2 * g := by
      have hsub : q₀ + 1 ≤ q₀ ^ 2 := by nlinarith
      rw [hgeq, Nat.sub_sub]; zify [hsub]; nlinarith
    have hq02_r : (q₀ : ℝ) ^ 2 < 2 * (g : ℝ) := by exact_mod_cast hq02_lt
    have hpow := pow_lt_pow_left₀ hq02_r (by positivity) (by decide : 97 ≠ 0)
    rw [← pow_mul, mul_pow] at hpow
    have hq0_90 : (q₀ : ℝ) ^ 90 < (2 : ℝ) ^ 97 * M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97 := by
      have h1 : (q₀ : ℝ) ^ 104 * (q₀ : ℝ) ^ 90 <
          (q₀ : ℝ) ^ 104 * ((2 : ℝ) ^ 97 * M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97) := by
        calc (q₀ : ℝ) ^ 104 * (q₀ : ℝ) ^ 90 = (q₀ : ℝ) ^ (2 * 97) := by rw [← pow_add]
          _ < (2 : ℝ) ^ 97 * (g : ℝ) ^ 97 := hpow
          _ < (2 : ℝ) ^ 97 * (M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97 * (q₀ : ℝ) ^ 104) :=
              mul_lt_mul_of_pos_left heq1_96 (by positivity)
          _ = (q₀ : ℝ) ^ 104 * ((2 : ℝ) ^ 97 * M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97) := by ring
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    have hsq := pow_lt_pow_left₀ hq0_90 (by positivity) (by decide : 2 ≠ 0)
    calc (q₀ : ℝ) ^ 175 ≤ ((q₀ : ℝ) ^ 90) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hq0_ge1 (by decide)
      _ < ((2 : ℝ) ^ 97 * M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97) ^ 2 := hsq
      _ = (4 : ℝ) ^ 97 * M₉₆ ^ 192 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            show ((2 : ℝ) ^ (97 * 2)) = (4 : ℝ) ^ 97 by rw [mul_comm, pow_mul]; norm_num]
      _ ≤ (4 : ℝ) ^ 97 * M₉₆ ^ 288 * ((q₁ * q₂ : ℕ) : ℝ) ^ 291 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by decide)) (by positivity))
            (pow_le_pow_right₀ hq12_ge1 (by decide)) (by positivity) (by positivity)
  · have hndvd_v : ¬ (q₀ ∣ P.v) := fun hv ↦ hgeq (hqv hv)
    have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        zero_add, add_comm] using h
    have hq0_dvd_p1 : q₀ ∣ P.p + 1 := hq0_p1_iff.mpr hG
    have hq0_dvd_s : q₀ ∣ P.s := by
      rw [hp1_eq] at hq0_dvd_p1
      rcases hq₀_p.dvd_mul.mp hq0_dvd_p1 with h2s | hv2
      · rcases hq₀_p.dvd_mul.mp h2s with h2 | hs
        · exfalso; have := Nat.le_of_dvd (by decide) h2; omega
        · exact hs
      · exact False.elim (hndvd_v (hq₀_p.dvd_of_dvd_pow hv2))
    rcases hG with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hg1_lt : g + 1 < q₀ ^ 2 := by
      have hq02_odd : Odd (q₀ ^ 2) := (Nat.odd_iff.mpr (by
        have hq0_d : q₀ ∈ P.index.primeFactors := by rw [hpf_d]; simp
        have hq0_n : q₀ ∣ n := by
          conv_rhs => rw [P.hn_eq]
          have hd_m2 : P.index ∣ P.m ^ 2 := by
            dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
          exact dvd_mul_of_dvd_right (dvd_trans (Nat.dvd_of_mem_primeFactors hq0_d) hd_m2) _
        rcases Nat.even_or_odd q₀ with hev | hod
        · exfalso; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hq0_n))
        · exact Nat.odd_iff.mp hod)).pow
      have hg1_ev : Even (g + 1) := hg_odd.add_odd odd_one
      have hne : g + 1 ≠ q₀ ^ 2 := fun heq ↦ (Nat.not_even_iff_odd.mpr hq02_odd) (heq ▸ hg1_ev)
      omega
    have hk_le : k ≤ q₀ - 2 := by
      have hk_lt : k < q₀ := by nlinarith
      have hk_ne : k ≠ q₀ - 1 := by
        intro heq
        apply hgeq
        have h1 : q₀ * (q₀ - 1) + q₀ = q₀ ^ 2 := by zify [hq₀_p.one_le]; ring
        rw [heq] at hk; omega
      omega
    set a' : ℕ := k * q₀ - (k + 1)
    have hkq_ge : 7 * k ≤ k * q₀ := by
      calc 7 * k = k * 7 := by ring
        _ ≤ k * q₀ := Nat.mul_le_mul_left k hq₀_ge7
    have ha'_pos : 0 < a' := by dsimp only [a']; omega
    have hkq_eq : k * q₀ = q₀ * k := mul_comm k q₀
    have ha'_lt : a' < g := by dsimp only [a']; omega
    have ha'_eq : q₀ * a' = g * (q₀ - 1) - 1 := by
      have h1 : k + 1 ≤ k * q₀ := by omega
      have h2 : 1 ≤ g * (q₀ - 1) := by omega
      dsimp only [a']
      zify [h1, h2, hq₀_p.one_le]
      have hkz : (g : ℤ) + 1 = (q₀ : ℤ) * (k : ℤ) := by exact_mod_cast hk
      nlinarith
    have hcop : Nat.Coprime a' (q₀ ^ 6) := by
      refine Nat.Coprime.pow_right 6 (hq₀_p.coprime_iff_not_dvd.mpr fun hq_a' ↦ ?_).symm
      have hsum : a' + (k + 1) = k * q₀ := Nat.sub_add_cancel (by omega : k + 1 ≤ k * q₀)
      have hq_k1 : q₀ ∣ k + 1 := (Nat.dvd_add_right hq_a').mp (hsum.symm ▸ dvd_mul_left q₀ k)
      have := Nat.le_of_dvd (by omega) hq_k1; omega
    set s' : ℕ := P.s / q₀
    have hs'_eq : q₀ * s' = P.s := Nat.mul_div_cancel' hq0_dvd_s
    have hs'_pos : 0 < s' := Nat.pos_of_mul_pos_left (by rw [hs'_eq]; exact P.hs_pos)
    have heq2' : a' + q₀ ^ 6 = 2 * g * (q₀ - 1) * s' * P.v ^ 2 := by
      have hmul : q₀ * (a' + q₀ ^ 6) = q₀ * (2 * g * (q₀ - 1) * s' * P.v ^ 2) := by
        calc q₀ * (a' + q₀ ^ 6) = q₀ * a' + q₀ ^ 7 := by ring
          _ = (g * (q₀ - 1) - 1) + q₀ ^ 7 := by rw [ha'_eq]
          _ = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := heq2
          _ = 2 * g * (q₀ - 1) * (q₀ * s') * P.v ^ 2 := by rw [← hs'_eq]
          _ = q₀ * (2 * g * (q₀ - 1) * s' * P.v ^ 2) := by ring
      exact Nat.mul_left_cancel hq₀_p.pos hmul
    set R' : ℕ := a' * q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v
    have hR'_pos : 0 < R' := by
      dsimp only [R']
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha'_pos hq₀_p.pos) (by omega))
        (Nat.mul_pos hq₁_p.pos hq₂_p.pos)) P.hv_pos
    have hrad : radical (a' * q₀ ^ 6 * (2 * g * (q₀ - 1) * s' * P.v ^ 2)) ≤ R' := by
      refine radical_le_of_dvd_t28b hR'_pos fun r hr ↦ ?_
      have hr_p := Nat.prime_of_mem_primeFactors hr
      have hd := Nat.dvd_of_mem_primeFactors hr
      have hr_gs : ∀ {x : ℕ}, x ∣ P.index → r ∣ x → r ∣ q₀ * (q₁ * q₂) := by
        intro x hx hrx
        have hr_d : r ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hrx hx, (index_pos_t28b P).ne'⟩
        rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
        rcases hr_d with rfl | rfl | rfl
        · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
        · exact dvd_mul_right _ _
      have hdvd_R'_of_q012 : r ∣ q₀ * (q₁ * q₂) → r ∣ R' := fun h ↦
        dvd_trans h ⟨a' * (2 * (q₀ - 1)) * P.v, by dsimp only [R']; ring⟩
      rcases hr_p.dvd_mul.mp hd with h1 | h2
      · rcases hr_p.dvd_mul.mp h1 with hra | hrq
        · exact dvd_trans hra ⟨q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v, by dsimp only [R']; ring⟩
        · exact dvd_trans (hr_p.dvd_of_dvd_pow hrq) ⟨a' * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v, by dsimp only [R']; ring⟩
      · rcases hr_p.dvd_mul.mp h2 with h2a | hrv2
        · rcases hr_p.dvd_mul.mp h2a with h2b | hrs'
          · rcases hr_p.dvd_mul.mp h2b with h2c | hrq1
            · rcases hr_p.dvd_mul.mp h2c with hr2 | hrg
              · exact dvd_trans hr2 ⟨a' * q₀ * (q₀ - 1) * (q₁ * q₂) * P.v, by dsimp only [R']; ring⟩
              · exact hdvd_R'_of_q012 (hr_gs hg_dvd_d hrg)
            · exact dvd_trans hrq1 ⟨a' * q₀ * 2 * (q₁ * q₂) * P.v, by dsimp only [R']; ring⟩
          · exact hdvd_R'_of_q012 (hr_gs (dvd_trans ⟨q₀, by rw [mul_comm, hs'_eq]⟩ ⟨P.u ^ 2, rfl⟩) hrs')
        · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrv2) _
    have habc := abc_nat_pow_t28b K hABC 96 ha'_pos (pow_pos hq₀_p.pos 6) heq2' hcop hrad (by decide)
    have hgv2 : g * P.v ^ 2 < q₀ ^ 5 := by
      have h2gqv : 2 * g * q₀ * P.v ^ 2 ≤ σ 1 (q₀ ^ 6) + g := by
        have hq0_le_s : q₀ ≤ P.s := Nat.le_of_dvd P.hs_pos hq0_dvd_s
        have hmul : g * (P.p + 1) = σ 1 (q₀ ^ 6) + g := by rw [mul_add, mul_one, mul_comm g P.p, hpg]
        calc 2 * g * q₀ * P.v ^ 2 ≤ 2 * g * P.s * P.v ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq0_le_s)
          _ = g * (2 * P.s * P.v ^ 2) := by ring
          _ = σ 1 (q₀ ^ 6) + g := by rw [← hp1_eq, hmul]
      have hσ_lt : 6 * σ 1 (q₀ ^ 6) < 7 * q₀ ^ 6 := by
        have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ 6) = q₀ ^ 7 := one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
        have h0 : (q₀ - 1) * σ 1 (q₀ ^ 6) < q₀ ^ 7 := Nat.lt_of_add_lt_add_right (by omega : (q₀ - 1) * σ 1 (q₀ ^ 6) + 1 < q₀ ^ 7 + 1)
        have h1 : 6 * (q₀ - 1) * σ 1 (q₀ ^ 6) < 6 * q₀ ^ 7 := by
          rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h0 (by decide)
        have h2 : 6 * q₀ ≤ 7 * (q₀ - 1) := by omega
        have h3 : (q₀ - 1) * (6 * σ 1 (q₀ ^ 6)) < (q₀ - 1) * (7 * q₀ ^ 6) := by
          calc (q₀ - 1) * (6 * σ 1 (q₀ ^ 6)) = 6 * (q₀ - 1) * σ 1 (q₀ ^ 6) := by ring
            _ < 6 * q₀ ^ 7 := h1
            _ = (6 * q₀) * q₀ ^ 6 := by ring
            _ ≤ (7 * (q₀ - 1)) * q₀ ^ 6 := Nat.mul_le_mul_right _ h2
            _ = (q₀ - 1) * (7 * q₀ ^ 6) := by ring
        exact Nat.lt_of_mul_lt_mul_left h3
      have hg_small : 6 * g < 5 * q₀ ^ 6 := by
        have hq4 : 6 ≤ q₀ ^ 4 := le_trans (by decide : 6 ≤ 7 ^ 4) (Nat.pow_le_pow_left hq₀_ge7 4)
        calc 6 * g < 6 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_left hg_lt (by decide)
          _ ≤ q₀ ^ 4 * q₀ ^ 2 := Nat.mul_le_mul_right _ hq4
          _ = q₀ ^ 6 := by ring
          _ ≤ 5 * q₀ ^ 6 := Nat.le_mul_of_pos_left _ (by decide)
      have hmul_q : q₀ * (g * P.v ^ 2) < q₀ * q₀ ^ 5 := by
        have h12 : 12 * (q₀ * (g * P.v ^ 2)) < 12 * (q₀ * q₀ ^ 5) := by
          calc 12 * (q₀ * (g * P.v ^ 2)) = 6 * (2 * g * q₀ * P.v ^ 2) := by ring
            _ ≤ 6 * (σ 1 (q₀ ^ 6) + g) := Nat.mul_le_mul_left 6 h2gqv
            _ = 6 * σ 1 (q₀ ^ 6) + 6 * g := by ring
            _ < 7 * q₀ ^ 6 + 5 * q₀ ^ 6 := Nat.add_lt_add hσ_lt hg_small
            _ = 12 * (q₀ * q₀ ^ 5) := by ring
        exact Nat.lt_of_mul_lt_mul_left h12
      exact Nat.lt_of_mul_lt_mul_left hmul_q
    have hR'_sq : R' ^ 2 < 4 * q₀ ^ 9 * g * (q₁ * q₂) ^ 2 := by
      have hR'_lt : R' < 2 * g * q₀ ^ 2 * (q₁ * q₂) * P.v := by
        dsimp only [R']
        have h1 : a' * q₀ * (2 * (q₀ - 1)) < g * q₀ * (2 * q₀) := by
          have haq : a' * q₀ < g * q₀ := Nat.mul_lt_mul_of_pos_right ha'_lt hq₀_p.pos
          have h2q : 2 * (q₀ - 1) < 2 * q₀ := by omega
          exact Nat.mul_lt_mul'' haq h2q
        calc a' * q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v
            < (g * q₀ * (2 * q₀)) * (q₁ * q₂) * P.v :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hq₁_p.pos hq₂_p.pos)) P.hv_pos
          _ = 2 * g * q₀ ^ 2 * (q₁ * q₂) * P.v := by ring
      calc R' ^ 2 < (2 * g * q₀ ^ 2 * (q₁ * q₂) * P.v) ^ 2 := Nat.pow_lt_pow_left hR'_lt (by decide)
        _ = 4 * q₀ ^ 4 * g * (q₁ * q₂) ^ 2 * (g * P.v ^ 2) := by ring
        _ < 4 * q₀ ^ 4 * g * (q₁ * q₂) ^ 2 * q₀ ^ 5 :=
            Nat.mul_lt_mul_of_pos_left hgv2 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hq₀_p.pos 4)) hg_pos) (pow_pos (Nat.mul_pos hq₁_p.pos hq₂_p.pos) 2))
        _ = 4 * q₀ ^ 9 * g * (q₁ * q₂) ^ 2 := by ring
    have hc_gt : (q₀ : ℝ) ^ 576 < ((2 * g * (q₀ - 1) * s' * P.v ^ 2 : ℕ) : ℝ) ^ 96 := by
      have hc_nat : q₀ ^ 6 < 2 * g * (q₀ - 1) * s' * P.v ^ 2 := by
        rw [← heq2']; exact Nat.lt_add_of_pos_left ha'_pos
      have h1 : (q₀ ^ 6 : ℝ) < ((2 * g * (q₀ - 1) * s' * P.v ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc_nat
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 96 ≠ 0)
      rwa [← pow_mul] at h2
    have hsq := pow_lt_pow_left₀ (lt_trans hc_gt habc) (by positivity) (by decide : 2 ≠ 0)
    have hR'_sq_r : ((R' : ℝ) ^ 2) ^ 97 <
        ((4 : ℝ) * (q₀ : ℝ) ^ 9 * (g : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) ^ 2) ^ 97 := by
      refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
      exact_mod_cast hR'_sq
    have hK_M : K (1 / ((96 : ℕ) : ℝ)) ^ 192 ≤ M₉₆ ^ 192 := by
      have : ((96 : ℕ) : ℝ) = 96 := by norm_num
      rw [this]; exact pow_le_pow_left₀ hK_pos.le hKM 192
    have hq0_279 : (q₀ : ℝ) ^ 279 < (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194 := by
      have hcomb : (q₀ : ℝ) ^ 873 * (q₀ : ℝ) ^ 279 <
          (q₀ : ℝ) ^ 873 * ((4 : ℝ) ^ 97 * M₉₆ ^ 192 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194) := by
        calc (q₀ : ℝ) ^ 873 * (q₀ : ℝ) ^ 279 = ((q₀ : ℝ) ^ 576) ^ 2 := by rw [← pow_add, ← pow_mul]
          _ < (K (1 / ((96 : ℕ) : ℝ)) ^ 96 * (R' : ℝ) ^ 97) ^ 2 := hsq
          _ = K (1 / ((96 : ℕ) : ℝ)) ^ 192 * ((R' : ℝ) ^ 2) ^ 97 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          _ ≤ M₉₆ ^ 192 * ((R' : ℝ) ^ 2) ^ 97 := mul_le_mul_of_nonneg_right hK_M (by positivity)
          _ < M₉₆ ^ 192 * ((4 : ℝ) * (q₀ : ℝ) ^ 9 * (g : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) ^ 2) ^ 97 :=
              mul_lt_mul_of_pos_left hR'_sq_r (by positivity)
          _ = M₉₆ ^ 192 * ((4 : ℝ) ^ 97 * (q₀ : ℝ) ^ 873 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          _ = (q₀ : ℝ) ^ 873 * ((4 : ℝ) ^ 97 * M₉₆ ^ 192 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194) := by ring
      exact lt_of_mul_lt_mul_left hcomb (by positivity)
    have hfinal : (q₀ : ℝ) ^ 104 * (q₀ : ℝ) ^ 175 <
        (q₀ : ℝ) ^ 104 * ((4 : ℝ) ^ 97 * M₉₆ ^ 288 * ((q₁ * q₂ : ℕ) : ℝ) ^ 291) := by
      calc (q₀ : ℝ) ^ 104 * (q₀ : ℝ) ^ 175 = (q₀ : ℝ) ^ 279 := by rw [← pow_add]
        _ < (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194 := hq0_279
        _ < (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97 * (q₀ : ℝ) ^ 104) *
              ((q₁ * q₂ : ℕ) : ℝ) ^ 194 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left heq1_96 (by positivity)) (by positivity)
        _ = (q₀ : ℝ) ^ 104 * ((4 : ℝ) ^ 97 * (M₉₆ ^ 192 * M₉₆ ^ 96) *
              (((q₁ * q₂ : ℕ) : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194)) := by ring
        _ = (q₀ : ℝ) ^ 104 * ((4 : ℝ) ^ 97 * M₉₆ ^ 288 * ((q₁ * q₂ : ℕ) : ℝ) ^ 291) := by
            rw [← pow_add, ← pow_add]
    exact lt_of_mul_lt_mul_left hfinal (by positivity)

/-- Sector 2 (`v = 0, u = 1, a₀ = 2, 6 ≤ e₀`, all `a_b ≥ 1, e_b ≥ 1`): `rad(d) < M₉₆^15`. -/
theorem sector2_v0_u1_a0_eq_two_e0_ge_six_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ qb q₃ ab eb : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (_hq₀_lt : q₀ < q₃) (_hqb_lt : qb < q₃) (_hne : q₀ ≠ qb)
    (hpf_d : P.index.primeFactors = {q₀, qb, q₃})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0_ge6 : 6 ≤ P.m.factorization q₀)
    (hab : ab ≤ 2 * eb) (heb : 1 ≤ eb)
    (hσb : σ 1 (qb ^ (2 * eb)) = q₀)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ 2 * qb ^ ab) :
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 15 := by
  have hqb_d : qb ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hqb_p : qb.Prime := Nat.prime_of_mem_primeFactors hqb_d
  have hrad_eq : radical P.index = q₀ * (qb * q₃) := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton]
  have hR'_eq : radical P.index / q₀ = qb * q₃ := by
    rw [hrad_eq, Nat.mul_div_right _ hq₀_p.pos]
  have hqb_pow_lt : qb ^ (2 * eb) < q₀ := by
    rw [← hσb, sigma_one_prime_pow hqb_p, Finset.sum_range_succ]
    have hs : 0 < ∑ i ∈ Finset.range (2 * eb), qb ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hqb_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hqb2_lt : qb ^ 2 < q₀ := lt_of_le_of_lt (Nat.pow_le_pow_right hqb_p.pos (by omega)) hqb_pow_lt
  have hqb_ab_lt : qb ^ ab < q₀ := lt_of_le_of_lt (Nat.pow_le_pow_right hqb_p.pos hab) hqb_pow_lt
  have hq3_sq_lt : q₃ ^ 2 < q₀ ^ 3 := by
    have h1 : q₃ ^ 2 < q₀ ^ 2 * qb ^ ab := by omega
    have h2 : q₀ ^ 2 * qb ^ ab < q₀ ^ 2 * q₀ := Nat.mul_lt_mul_of_pos_left hqb_ab_lt (pow_pos hq₀_p.pos 2)
    have h3 : q₀ ^ 2 * q₀ = q₀ ^ 3 := by ring
    omega
  have hR'_lt : qb * q₃ < q₀ ^ 2 := by
    have hsq : (qb * q₃) ^ 2 < (q₀ ^ 2) ^ 2 := by
      calc (qb * q₃) ^ 2 = qb ^ 2 * q₃ ^ 2 := by ring
        _ < q₀ * q₀ ^ 3 := Nat.mul_lt_mul'' hqb2_lt hq3_sq_lt
        _ = (q₀ ^ 2) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hrad_lt_q03 : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by
    have : radical P.index < q₀ ^ 3 := by
      rw [hrad_eq]
      calc q₀ * (qb * q₃) < q₀ * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_left hR'_lt hq₀_p.pos
        _ = q₀ ^ 3 := by ring
    exact_mod_cast this
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hKM : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have ht12 := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd (1 / 96) (by norm_num)
  dsimp only at ht12
  rw [hR'_eq] at ht12
  set e₀ := P.m.factorization q₀
  have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_p.one_le
  have hR'_rlt : ((qb * q₃ : ℕ) : ℝ) < (q₀ : ℝ) ^ 2 := by exact_mod_cast hR'_lt
  have hR'_rpow : ((qb * q₃ : ℕ) : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96)) <
      ((q₀ : ℝ) ^ 2) ^ ((3 : ℝ) + 3 * (1 / 96)) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg _) hR'_rlt (by norm_num)
  have hR'_q0 : ((q₀ : ℝ) ^ 2) ^ ((3 : ℝ) + 3 * (1 / 96)) = (q₀ : ℝ) ^ ((6 : ℝ) + 6 / 96) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0_rpos.le]; congr 1; norm_num
  have hcomb : (q₀ : ℝ) ^ (((4 * e₀ + 2 : ℕ) : ℝ)) <
      M₉₆ ^ 3 * (q₀ : ℝ) ^ ((((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) + ((6 : ℝ) + 6 / 96)) := by
    rw [← Real.rpow_natCast (q₀ : ℝ) (4 * e₀ + 2)] at ht12
    calc (q₀ : ℝ) ^ (((4 * e₀ + 2 : ℕ) : ℝ))
        < K (1 / 96) ^ 3 * ((qb * q₃ : ℕ) : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96)) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) := ht12
      _ ≤ M₉₆ ^ 3 * ((qb * q₃ : ℕ) : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96)) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            exact pow_le_pow_left₀ hK_pos.le hKM 3
      _ < M₉₆ ^ 3 * ((q₀ : ℝ) ^ ((6 : ℝ) + 6 / 96)) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) := by
            rw [← hR'_q0]
            exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hR'_rpow (by positivity)) (by positivity)
      _ = M₉₆ ^ 3 * (q₀ : ℝ) ^ ((((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) + ((6 : ℝ) + 6 / 96)) := by
            rw [mul_assoc, mul_comm ((q₀ : ℝ) ^ ((6 : ℝ) + 6 / 96)), ← Real.rpow_add hq0_rpos]
  have hnet_ge : (58 : ℝ) / 96 ≤
      (((4 * e₀ + 2 : ℕ) : ℝ)) -
        ((((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) + ((6 : ℝ) + 6 / 96)) := by
    have he6_r : (6 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he0_ge6
    push_cast; linarith
  have hq0_pow : (q₀ : ℝ) ^ ((58 : ℝ) / 96) < M₉₆ ^ 3 := by
    set E_rhs : ℝ := (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) + ((6 : ℝ) + 6 / 96)
    have hsplit : (q₀ : ℝ) ^ E_rhs * (q₀ : ℝ) ^ ((58 : ℝ) / 96) ≤ (q₀ : ℝ) ^ (((4 * e₀ + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hq0_rpos]
      exact Real.rpow_le_rpow_of_exponent_le hq0_ge1 (by linarith)
    have hlt : (q₀ : ℝ) ^ E_rhs * (q₀ : ℝ) ^ ((58 : ℝ) / 96) < (q₀ : ℝ) ^ E_rhs * M₉₆ ^ 3 := by
      rw [mul_comm ((q₀ : ℝ) ^ E_rhs) (M₉₆ ^ 3)]
      exact lt_of_le_of_lt hsplit hcomb
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hq0_58 : (q₀ : ℝ) ^ 58 < M₉₆ ^ 288 := by
    have hp := pow_lt_pow_left₀ hq0_pow (by positivity) (by decide : 96 ≠ 0)
    rw [← Real.rpow_natCast ((q₀ : ℝ) ^ ((58 : ℝ) / 96)) 96, ← Real.rpow_mul hq0_rpos.le,
      show ((58 : ℝ) / 96) * (96 : ℕ) = (58 : ℕ) by norm_num, Real.rpow_natCast,
      ← pow_mul] at hp
    exact hp
  have hq0_3 : (q₀ : ℝ) ^ 3 < M₉₆ ^ 15 := by
    refine lt_of_pow_lt_pow_left₀ 58 (by positivity) ?_
    calc ((q₀ : ℝ) ^ 3) ^ 58 = ((q₀ : ℝ) ^ 58) ^ 3 := by rw [← pow_mul, ← pow_mul]
      _ < (M₉₆ ^ 288) ^ 3 := pow_lt_pow_left₀ hq0_58 (by positivity) (by decide)
      _ = M₉₆ ^ 864 := by rw [← pow_mul]
      _ ≤ M₉₆ ^ 870 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₉₆ ^ 15) ^ 58 := by rw [← pow_mul]
  exact lt_trans hrad_lt_q03 hq0_3

private theorem e0_three_elim_g_pow_t28b
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) {q₁ q₂ q₀ : ℕ} (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (N : ℕ) (hN21 : 21 ≤ N) :
    let M : ℝ := max (K (1 / (N : ℝ))) 1
    (q₀ : ℝ) ^ (N - 20) < M ^ (3 * N) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1)) := by
  intro M
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, mul_assoc]
  have hR'_eq : radical P.index / q₀ = q₁ * q₂ := by
    rw [hrad_eq, Nat.mul_div_cancel _ hq₀_p.pos]
  have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd
    (1 / (N : ℝ)) hε_pos
  dsimp only at hu
  rw [hR'_eq, he3] at hu
  have hKM : K (1 / (N : ℝ)) ≤ M := le_max_left _ _
  have huM : (q₀ : ℝ) ^ 14 <
      M ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ))) *
        (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ))) := by
    have hu1 : (q₀ : ℝ) ^ 14 <
        K (1 / (N : ℝ)) ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ))) *
          (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ))) := by
      simpa only [show 4 * 3 + 2 = 14 by decide, show 2 * 3 + 7 = 13 by decide,
        show 4 * 3 + 8 = 20 by decide, Nat.cast_ofNat] using hu
    exact lt_of_lt_of_le hu1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hKM 3) (by positivity))
      (by positivity))
  have hpowN := pow_lt_pow_left₀ huM (by positivity) hN_pos.ne'
  have hL : ((q₀ : ℝ) ^ 14) ^ N = (q₀ : ℝ) ^ (N - 20) * (q₀ : ℝ) ^ (13 * N + 20) := by
    rw [← pow_mul, ← pow_add]
    exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
  have hq12_rpow : (((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ)))) ^ N =
      ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1)) := by
    rw [← Real.rpow_natCast (((q₁ * q₂ : ℕ) : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hexp : (3 + 3 * (1 / (N : ℝ))) * (N : ℝ) = ((3 * (N + 1) : ℕ) : ℝ) := by
      push_cast; field_simp [hN_rpos.ne']
    rw [hexp, Real.rpow_natCast]
  have hq0_rpow : ((q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ)))) ^ N =
      (q₀ : ℝ) ^ (13 * N + 20) := by
    rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) N, ← Real.rpow_mul hq₀_rpos.le]
    have hexp : ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ))) * (N : ℝ) = ((13 * N + 20 : ℕ) : ℝ) := by
      push_cast; field_simp [hN_rpos.ne']
    rw [hexp, Real.rpow_natCast]
  have hR : (M ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ))) *
        (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ)))) ^ N =
      (M ^ (3 * N) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1))) * (q₀ : ℝ) ^ (13 * N + 20) := by
    rw [mul_pow, mul_pow, ← pow_mul, hq12_rpow, hq0_rpow]
  rw [hL, hR] at hpowN
  exact lt_of_mul_lt_mul_right hpowN (by positivity)

private theorem e0_three_from_q12_bound_t28b
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) {q₁ q₂ q₀ : ℕ} (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    {N D Pm Pq E : ℕ} (hN21 : 21 ≤ N) (hD_pos : 0 < D)
    (hq12_bd : ((q₁ * q₂ : ℕ) : ℝ) ^ D < (max (K (1 / (N : ℝ))) 1) ^ Pm * (q₀ : ℝ) ^ Pq)
    (hDelta_pos : 0 < (N - 20) * D - 3 * (N + 1) * Pq)
    (hE_ineq : Pm * ((N - 20) * D - 3 * (N + 1) * Pq) +
        (D + Pq) * (3 * N * D + 3 * (N + 1) * Pm) ≤
      E * (D * ((N - 20) * D - 3 * (N + 1) * Pq))) :
    (radical P.index : ℝ) < (max (K (1 / (N : ℝ))) 1) ^ E := by
  set M : ℝ := max (K (1 / (N : ℝ))) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hrad_eq : (radical P.index : ℝ) = ((q₁ * q₂ : ℕ) : ℝ) * (q₀ : ℝ) := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, ← mul_assoc, Nat.cast_mul]
  have hq0_bd := e0_three_elim_g_pow_t28b K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 N hN21
  dsimp only at hq0_bd
  set Delta : ℕ := (N - 20) * D - 3 * (N + 1) * Pq
  set Q_M : ℕ := 3 * N * D + 3 * (N + 1) * Pm
  have hq0_Delta : (q₀ : ℝ) ^ Delta < M ^ Q_M := by
    have h1 := pow_lt_pow_left₀ hq0_bd (by positivity) hD_pos.ne'
    rw [← pow_mul, mul_pow, ← pow_mul ((q₁ * q₂ : ℕ) : ℝ) (3 * (N + 1)) D, ← pow_mul M (3 * N) D] at h1
    have h2 := pow_lt_pow_left₀ hq12_bd (pow_nonneg (Nat.cast_nonneg _) D) (by omega : 3 * (N + 1) ≠ 0)
    rw [mul_pow, ← pow_mul ((q₁ * q₂ : ℕ) : ℝ) D (3 * (N + 1)), ← pow_mul M Pm (3 * (N + 1)),
      ← pow_mul (q₀ : ℝ) Pq (3 * (N + 1)), mul_comm D (3 * (N + 1))] at h2
    have hcomb := lt_trans h1 (mul_lt_mul_of_pos_left h2 (by positivity))
    have hL : (q₀ : ℝ) ^ ((N - 20) * D) = (q₀ : ℝ) ^ Delta * (q₀ : ℝ) ^ (Pq * (3 * (N + 1))) := by
      rw [← pow_add]; refine congrArg ((q₀ : ℝ) ^ ·) ?_
      have hlt : 3 * (N + 1) * Pq < (N - 20) * D := Nat.lt_of_sub_pos hDelta_pos
      dsimp only [Delta]; rw [mul_comm Pq (3 * (N + 1)), Nat.sub_add_cancel hlt.le]
    have hM_c : M ^ (3 * N * D) * M ^ (Pm * (3 * (N + 1))) = M ^ Q_M := by
      rw [← pow_add]; exact congrArg (M ^ ·) (by dsimp only [Q_M]; ring)
    have hR : M ^ (3 * N * D) * (M ^ (Pm * (3 * (N + 1))) * (q₀ : ℝ) ^ (Pq * (3 * (N + 1)))) =
        M ^ Q_M * (q₀ : ℝ) ^ (Pq * (3 * (N + 1))) := by rw [← mul_assoc, hM_c]
    rw [hL, hR] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hrad_D : (radical P.index : ℝ) ^ D < M ^ Pm * (q₀ : ℝ) ^ (D + Pq) := by
    rw [hrad_eq, mul_pow]
    have h1 := mul_lt_mul_of_pos_right hq12_bd (pow_pos hq₀_pos D)
    have hR : M ^ Pm * (q₀ : ℝ) ^ Pq * (q₀ : ℝ) ^ D = M ^ Pm * (q₀ : ℝ) ^ (D + Pq) := by
      rw [mul_assoc, ← pow_add, add_comm Pq D]
    rwa [hR] at h1
  have hrad_fin : (radical P.index : ℝ) ^ (D * Delta) < M ^ (Pm * Delta + (D + Pq) * Q_M) := by
    have h1 := pow_lt_pow_left₀ hrad_D (pow_nonneg (Nat.cast_nonneg _) D) hDelta_pos.ne'
    rw [← pow_mul] at h1
    have hR1 : (M ^ Pm * (q₀ : ℝ) ^ (D + Pq)) ^ Delta = M ^ (Pm * Delta) * ((q₀ : ℝ) ^ Delta) ^ (D + Pq) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (D + Pq) Delta]
    rw [hR1] at h1
    have h2 := pow_lt_pow_left₀ hq0_Delta (pow_nonneg hq₀_pos.le Delta) (by omega : D + Pq ≠ 0)
    have hcomb := lt_trans h1 (mul_lt_mul_of_pos_left h2 (by positivity))
    rw [← pow_mul M Q_M (D + Pq)] at hcomb
    have hM_c : M ^ (Pm * Delta) * M ^ (Q_M * (D + Pq)) = M ^ (Pm * Delta + (D + Pq) * Q_M) := by
      rw [← pow_add]; exact congrArg (M ^ ·) (by ring)
    rwa [hM_c] at hcomb
  exact lt_pow_of_pow_lt_pow_mul_t28b hM1 (Nat.mul_pos hD_pos hDelta_pos) hrad_fin hE_ineq

private theorem abc_sigma_pow_pair_t28b
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q a q₀ e : ℕ} (N : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (ha : a.Prime) (hq₀ : q₀.Prime)
    (he : 1 ≤ e) (hN2 : 2 ≤ N)
    (hsupp : ∀ r ∈ (σ 1 (q ^ (2 * e))).primeFactors, r ∣ a * q₀) :
    (q : ℝ) ^ ((2 * e + 1) * N - 2 * (N + 1)) <
      K (1 / (N : ℝ)) ^ N * (a : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) := by
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos_t28b hq (2 * e)
  have heq := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  set B : ℕ := (q - 1) * (a * q₀) * q
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos ha.pos hq₀.pos)) hq.pos
  have hrad : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ B := by
    refine radical_le_of_dvd_t28b hB_pos fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp hr_dvd with hrb | hrq
    · rcases hr_p.dvd_mul.mp hrb with hr1 | hrσ
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 (a * q₀)) q
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (hsupp r (Nat.mem_primeFactors.mpr ⟨hr_p, hrσ, hσ_pos.ne'⟩)) (q - 1)) q
    · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq) _
  have hB_lt : B < q ^ 2 * (a * q₀) := by
    have h1 : (q - 1) * q < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos
    calc B = ((q - 1) * q) * (a * q₀) := by dsimp only [B]; ring
      _ < q ^ 2 * (a * q₀) := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos ha.pos hq₀.pos)
  have habc := abc_nat_pow_t28b K hABC N Nat.zero_lt_one (Nat.mul_pos (by omega) hσ_pos)
    heq (Nat.coprime_one_left _) hrad (by omega)
  have hK_pos := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr (by omega)))).1
  have hB_pow : (B : ℝ) ^ (N + 1) < ((q : ℝ) ^ 2 * (a : ℝ) * (q₀ : ℝ)) ^ (N + 1) := by
    have h1 : (B : ℝ) < (q : ℝ) ^ 2 * (a : ℝ) * (q₀ : ℝ) := by
      have : (B : ℝ) < ((q ^ 2 * (a * q₀) : ℕ) : ℝ) := by exact_mod_cast hB_lt
      simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using this
    exact pow_lt_pow_left₀ h1 (Nat.cast_nonneg _) (by omega)
  have hq_pow := lt_trans habc (mul_lt_mul_of_pos_left hB_pow (pow_pos hK_pos N))
  have hL : ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ N =
      (q : ℝ) ^ ((2 * e + 1) * N - 2 * (N + 1)) * (q : ℝ) ^ (2 * (N + 1)) := by
    rw [Nat.cast_pow, ← pow_mul, ← pow_add]
    exact congrArg ((q : ℝ) ^ ·) (by
      have h1 : 3 ≤ 2 * e + 1 := by omega
      have h2 : 3 * N ≤ (2 * e + 1) * N := Nat.mul_le_mul_right N h1
      omega)
  have hR : K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (a : ℝ) * (q₀ : ℝ)) ^ (N + 1) =
      (K (1 / (N : ℝ)) ^ N * (a : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1)) * (q : ℝ) ^ (2 * (N + 1)) := by
    rw [mul_pow, mul_pow, ← pow_mul]; ring
  rw [hL, hR] at hq_pow
  exact lt_of_mul_lt_mul_right hq_pow (by positivity)

end Strategy.Proofs
