#!/usr/bin/env python3
"""
Sprint 47 (Cycle 73) — Track B Read-Only Lean 4 Probe for Module 2 of T28
(`LockCOmegaThreeEoThreeAndSector2.lean`, via `lake env lean -DwarningAsError=true --stdin`)

Verifies in the Lean v4.37.0 kernel (0 sorry, 0 warning, pure axioms):
  1. `not_49_dvd_phi7_pure_nat`
  2. `omega_three_q0_max_equal_small_exps_impossible_pure_nat` (kills (1,1), (2,2), (3,3) incl. (3,3,a2=1,b1=2)!)
  3. `a2_eq_two_two_mul_e1_add_b1_ge_pure_nat` (5-line pure N proof: 2*e2 + 3 <= 2*e1 + b1 & q1^(2*e2+3) < 2*q2^(2*e2+2))
  4. `e2_eq_four_b1_eq_two_forces_e1_ge_four_pure_nat` (4 <= e1 pure N)
  5. `a2_eq_one_e2_eq_two_b1_pure_nat` (b1 <= 1 for all e1 >= 1, and b1 = 0 for e1 = 1!)
  6. `sector2_v1_eb1_ab2_impossible_pure_nat` (watertight 5*L^2 + 8*L + 8 ≡ 5 [8] proof!)
  7. `sector2_v0_u1_a0_ge_three_pure_nat` ((q0 * qb)^7 < 8 * q3^6)
  8. `sector2_v1_u0_a0_eq_two_impossible_pure_nat` (q3 = sigma(3^(2*eb)) & q3^2+q3+1 = 3*q0^2 impossible!)
  9. `omega_dichotomy_e1_five_six_pure_nat` (7*g1 + 12*g2 <= 76 \/ 78 <= 7*g1 + 12*g2 & 7*g1 + 15*g2 <= 91 \/ 93 <= 7*g1 + 15*g2!)

STRICT ISOLATION: Zero `.lean` files modified, zero `lake build` invoked.
"""

import subprocess
import sys
import time

LEAN_CODE = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoTwoComplete

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

public section

namespace Strategy.Proofs.T28Mod2Probe

private theorem pow_lt_sigma_m2 {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hs : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_lt_two_mul_pow_m2 {q k : ℕ} (hq : q.Prime) :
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

private theorem prime_dvd_sigma_prime_pow_pred_cases_m2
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

/-! ### 1. `49 ∤ Φ₇(x)` & `9 ∤ Φ₃(x)` -/

theorem not_49_dvd_phi7_pure_nat (x : ℕ) :
    ¬ (49 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  intro hdvd
  have h0 : ((x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 : ℕ) : ZMod 49) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  have hcheck : ∀ y : ZMod 49, y ^ 6 + y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1 ≠ 0 := by decide
  exact hcheck (x : ZMod 49) h0

private theorem not_9_dvd_phi3_m2 (x : ℕ) : ¬ (9 ∣ x ^ 2 + x + 1) := by
  intro hdvd
  have h0 : ((x ^ 2 + x + 1 : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  have hcheck : ∀ y : ZMod 9, y ^ 2 + y + 1 ≠ 0 := by decide
  exact hcheck (x : ZMod 9) h0

/-! ### 2. Kill pur `ℕ` `(e₁, e₂) ∈ {(1, 1), (2, 2), (3, 3)}` (incl. `(3, 3, a₂ = 1, b₁ = 2)`) -/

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
    have hcases := prime_dvd_sigma_prime_pow_pred_cases_m2 hq₁ hq₂ hℓ_prime (hsub ▸ hq1_dvd_σ2)
    rcases hcases with hq1_eq_ℓ | hq1_mod1
    · -- q₁ = 2*e + 1 ∈ {3, 5, 7}
      rcases he with rfl | rfl | rfl
      · -- e = 1, q₁ = 3: σ(3^2) = 13 = q₂^a₂ * q₀ ⇒ a₂ = 0, q₀ = 13; 9 ∤ Φ₃(q₂) ⇒ b₁ = 1 ⇒ σ(q₂^2) = 39 impossible!
        rw [hq1_eq_ℓ] at hσ1 hσ2 hq₁₂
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
          exact not_9_dvd_phi3_m2 q₂ (by convert h9 using 1; ring)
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
      · -- e = 2, q₁ = 5: σ(5^4) = 781 = 11 * 71 ⇒ q₂ = 11, q₀ = 71; 25 ∤ Φ₅(11) ⇒ b₁ = 1 ⇒ σ(11^4) = 5*71 impossible!
        rw [hq1_eq_ℓ] at hσ1 hσ2 hq₁₂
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
        have hq₀_le : q₀ ≤ 781 := Nat.le_of_dvd (by decide) ⟨q₂ ^ a₂, by linarith⟩
        have hq2_ge7 : 7 ≤ q₂ := by
          have hne6 : q₂ ≠ 6 := fun h6 ↦ by rw [h6] at hq₂; exact (by decide : ¬ Nat.Prime 6) hq₂
          omega
        have hq₂_gt : q₂ ^ 4 < σ 1 (q₂ ^ 4) := pow_lt_sigma_m2 hq₂ (by decide)
        rw [hb1_eq1, pow_one] at hσ2
        have h781_fac : (781 : ℕ) = 11 * 71 := by decide
        have hq0_dvd : q₀ ∣ 11 * 71 := ⟨q₂ ^ a₂, by linarith⟩
        rcases hq₀.dvd_mul.mp hq0_dvd with h11 | h71
        · have hq0_11 : q₀ = 11 := ((by decide : Nat.Prime 11).eq_one_or_self_of_dvd q₀ h11).resolve_left hq₀.ne_one
          rw [hq0_11] at hσ2 hq₂₀; nlinarith [pow_pos hq₂.pos 2]
        · have hq0_71 : q₀ = 71 := ((by decide : Nat.Prime 71).eq_one_or_self_of_dvd q₀ h71).resolve_left hq₀.ne_one
          rw [hq0_71] at hσ2
          have hq2_4_lt : q₂ ^ 4 < 5 * 71 := by linarith
          have : 7 ^ 4 ≤ q₂ ^ 4 := Nat.pow_le_pow_left hq2_ge7 4
          omega
      · -- e = 3, q₁ = 7: σ(7^6) = 137257 = 29 * 4733; 49 ∤ Φ₇(q₂) ⇒ b₁ = 1 ⇒ σ(q₂^6) = 7 * q₀ ≤ 7 * 4733 < 11^6!
        rw [hq1_eq_ℓ] at hσ1 hσ2 hq₁₂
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
          have hlt := pow_lt_sigma_m2 hq₂ (by decide : 1 ≤ 6)
          rw [hb1_eq1, pow_one, show 2 * 3 = 6 by decide] at hσ2
          omega
        have : 11 ^ 6 ≤ q₂ ^ 6 := Nat.pow_le_pow_left hq2_ge11 6
        omega
    · -- q₁ % ℓ = 1 ⇒ ℓ < q₁ < q₂ < q₀ AND ℓ ∣ σ(q₁^(2e)) = q₂^a₂ * q₀ ⇒ ℓ ∈ {q₂, q₀}, IMPOSSIBLE!
      have hℓ_lt_q1 : 2 * e + 1 < q₁ := by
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

/-! ### 3. Méga-simplification pure `ℕ` pour `a₂ = 2` : `2 * e₂ + 3 ≤ 2 * e₁ + b₁` & `q₁^(2e₂+3) < 2*q₂^(2e₂+2)` -/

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
        have := pow_lt_sigma_m2 hq₁ (by omega : 1 ≤ 2 * e₂); omega
      have h1le2 : 1 ≤ σ 1 (q₂ ^ (2 * e₂)) := by
        have := pow_lt_sigma_m2 hq₂ (by omega : 1 ≤ 2 * e₂); omega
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
    exact Nat.mul_lt_mul_of_pos_left (pow_lt_sigma_m2 hq₁ (by omega)) (pow_pos hq₁.pos b₁)
  have h3 : q₂ ^ 2 * σ 1 (q₂ ^ (2 * e₂)) < 2 * q₂ ^ (2 * e₂ + 2) := by
    have hs := sigma_lt_two_mul_pow_m2 (q := q₂) (k := 2 * e₂) hq₂
    calc q₂ ^ 2 * σ 1 (q₂ ^ (2 * e₂)) < q₂ ^ 2 * (2 * q₂ ^ (2 * e₂)) :=
          Nat.mul_lt_mul_of_pos_left hs (pow_pos hq₂.pos 2)
      _ = 2 * (q₂ ^ 2 * q₂ ^ (2 * e₂)) := by ring
      _ = 2 * q₂ ^ (2 * e₂ + 2) := by rw [← pow_add, add_comm]
  omega

/-! ### 4. `e₂ = 4, b₁ = 2, a₂ ≤ 1 ⇒ 4 ≤ e₁` (pure `ℕ`) -/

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
  have hq2_8_lt : q₂ ^ 8 < q₁ ^ 2 * q₀ := hσ2 ▸ pow_lt_sigma_m2 hq₂ (by decide)
  have hσ1_lt : σ 1 (q₁ ^ (2 * e₁)) < 2 * q₁ ^ 6 := by
    have h1 : σ 1 (q₁ ^ (2 * e₁)) < 2 * q₁ ^ (2 * e₁) := sigma_lt_two_mul_pow_m2 hq₁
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
      have hlt := pow_lt_sigma_m2 hq₁ (by omega : 1 ≤ 2 * e₁)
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

/-! ### 5. `Case 3A` `e₂ = 2, a₂ = 1` pure `ℕ` kill (`b₁ ≤ 1`, et `e₁ = 1 → b₁ = 0`) -/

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

/-! ### 6. Sector 2 (`v = 1, e_b = 1, a_b = 2`) — Kill pur `ℕ` étanche (`5*L^2 + 8*L + 8 ≡ 5 [8]`) -/

theorem sector2_v1_eb1_ab2_impossible_pure_nat
    {L M qb q₃ : ℕ} (hL_odd : Odd L) (hqb_odd : Odd qb) (hq3_odd : Odd q₃)
    (hqb3 : qb < q₃) (hqb_ge3 : 3 ≤ qb)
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

/-! ### 7. Sector 2 (`v = 0, u = 1, a₀ ≥ 3`) — `(q₀ * qb)^7 < 8 * q₃^6` (pure `ℕ`) -/

theorem sector2_v0_u1_a0_ge_three_pure_nat
    {q₀ qb q₃ a₀ ab eb : ℕ} (hqb : qb.Prime)
    (heb : 1 ≤ eb) (ha0 : 3 ≤ a₀) (hab : 1 ≤ ab)
    (hσb : σ 1 (qb ^ (2 * eb)) = q₀) (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * qb ^ ab) :
    (q₀ * qb) ^ 7 < 8 * q₃ ^ 6 := by
  have hqb2_lt : qb ^ 2 < q₀ := lt_of_le_of_lt (Nat.pow_le_pow_right hqb.pos (by omega : 2 ≤ 2 * eb))
    (hσb ▸ pow_lt_sigma_m2 hqb (by omega))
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

/-! ### 8. Sector 2 (`v = 1, u = 0, a₀ = 2`) — Kill pur `ℕ` -/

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

/-! ### 9. Dichotomies `omega` pour `(e₁ = 5, b₁ = 2, a₂ = 1)` et `(e₁ = 6, b₁ = 3, a₂ = 1)` -/

theorem omega_dichotomy_e1_five_six_pure_nat :
    (∀ g₁ g₂ : ℕ, g₁ ≤ 8 → g₂ ≤ 5 →
      7 * g₁ + 12 * g₂ ≤ 76 ∨ (78 ≤ 7 * g₁ + 12 * g₂ ∧ 1 ≤ g₁ ∧ 1 ≤ g₂)) ∧
    (∀ g₁ g₂ : ℕ, g₁ ≤ 9 → g₂ ≤ 5 →
      7 * g₁ + 15 * g₂ ≤ 91 ∨ (93 ≤ 7 * g₁ + 15 * g₂ ∧ 1 ≤ g₁ ∧ 1 ≤ g₂)) := by
  constructor <;> intro g₁ g₂ h1 h2 <;> omega

end Strategy.Proofs.T28Mod2Probe

end

#print axioms Strategy.Proofs.T28Mod2Probe.not_49_dvd_phi7_pure_nat
#print axioms Strategy.Proofs.T28Mod2Probe.omega_three_q0_max_equal_small_exps_impossible_pure_nat
#print axioms Strategy.Proofs.T28Mod2Probe.a2_eq_two_two_mul_e1_add_b1_ge_pure_nat
#print axioms Strategy.Proofs.T28Mod2Probe.e2_eq_four_b1_eq_two_forces_e1_ge_four_pure_nat
#print axioms Strategy.Proofs.T28Mod2Probe.a2_eq_one_e2_eq_two_b1_pure_nat
#print axioms Strategy.Proofs.T28Mod2Probe.sector2_v1_eb1_ab2_impossible_pure_nat
#print axioms Strategy.Proofs.T28Mod2Probe.sector2_v0_u1_a0_ge_three_pure_nat
#print axioms Strategy.Proofs.T28Mod2Probe.sector2_v1_u0_a0_eq_two_impossible_pure_nat
#print axioms Strategy.Proofs.T28Mod2Probe.omega_dichotomy_e1_five_six_pure_nat
"""

t0 = time.perf_counter()
proc = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=LEAN_CODE,
    text=True,
    capture_output=True,
)
elapsed = time.perf_counter() - t0
print(f"Exit code: {proc.returncode} (elapsed: {elapsed:.2f}s)")
if proc.stdout:
    print("STDOUT:\n" + proc.stdout)
if proc.stderr:
    print("STDERR:\n" + proc.stderr)
sys.exit(proc.returncode)
