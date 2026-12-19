#!/usr/bin/env python3
"""
Sprint 48 (Cycle 74) — Track B Read-Only Lean 4 Probe 1 for T29
(`LockCOmegaThreeEoFourAllQ0AndDeep.lean`, Pure-N Core, via `lake env lean -DwarningAsError=true --stdin`).

Verifies in the Lean v4.37.0 kernel (0 sorry, 0 warning, pure axioms):
  1. `not_q0_sq_sub_q0_sub_one_dvd_sigma_four_or_six_pure_nat`
     (kills g = q0^2 - q0 - 1 for e0 in {2, 3}, all odd primes q0 >= 3!)
  2. `e0_three_a2_zero_g1_zero_q1_dvd_s_pure_nat`
     (reciprocity: q1 | P.s => q1 in {11, 191} at e2 = 2, and q1 = 43 at e2 = 1!)
  3. `e0_three_e2_two_a2_zero_e1_ge_three_and_g1_pure_nat`
     (kills e1 = 1 pure N, and g1 >= 1 => q1 = 7 & g1 = 1 via 49 nmid Phi_7(8)!)
  4. `sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat`
     (mod-3 kill of Sector 2 e0 = 4 Case B whenever q3 | q0^2 + q0 + 1!)
  5. `sector2_v1_eb1_ab1_a0_ne_u_add_three_pure_nat`
     (cube-squeeze (q0^(u+1))^3: a0 != u + 3 for ALL u >= 1, ALL q0 >= 3!)
  6. `sector2_v1_eb1_ab1_e0_four_impossible_pure_nat`
     (100% pure-N kill of Sector 2 v = 1, u >= 1, eb = 1, ab = 1 at e0 = 4, BOTH Case A & Case B!)
  7. `sector2_v1_eb2_u2_f2_f4_impossible_pure_nat`
     (100% pure-N kill of F2 (a0=3, ab=1) and F4 (a0=1, ab=3) at v = 1, eb = 2, u = 2!)
  8. `not_121_dvd_phi11_sigma_eleven_pure_nat`
     (121 nmid Phi_11(sigma(11^(2e))) => gb <= 1 at Sector 2 e0 = 5!)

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
import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

public section

namespace Strategy.Proofs

/-! ### Socle privé `_t29` -/

private theorem sigma_four_eq_t29 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

private theorem sigma_six_eq_t29 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 6) = q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

private theorem sigma_two_eq_t29 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

private theorem not_nine_dvd_phi3_t29 (x : ℕ) : ¬ (9 ∣ x ^ 2 + x + 1) := by
  intro h
  have hz : ((x ^ 2 + x + 1 : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ 9).mpr h
  push_cast at hz
  exact (by decide : ∀ y : ZMod 9, y ^ 2 + y + 1 ≠ 0) (x : ZMod 9) hz

private theorem prime_mod_three_eq_one_of_dvd_phi3_t29 {p x : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3) (hdvd : p ∣ x ^ 2 + x + 1) : p % 3 = 1 := by
  have h2 : p ≠ 2 := by
    intro h2; subst h2
    have hodd : Odd (x ^ 2 + x + 1) := by
      rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k ^ 2 + k, by ring⟩
      · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := fun h0 ↦ hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm)
    omega
  rcases hp_mod with h1 | h2m
  · exact h1
  · exfalso
    have hq0 : x ≠ 0 := by
      rintro rfl
      have h1 : p ∣ 1 := by simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using hdvd
      exact hp.not_dvd_one h1
    have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hq0
    have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x hx1
    have h3 : p ∣ x ^ 3 - 1 := by
      have hid : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by zify [hx3, hx1]; ring
      rw [hid]; exact dvd_mul_of_dvd_right hdvd _
    have hnd : ¬ p ∣ x := by
      intro hpx
      have h1 : p ∣ x * (x + 1) := dvd_mul_of_dvd_left hpx _
      have h2' : p ∣ 1 := (Nat.dvd_add_right h1).mp
        (by simpa only [sq, mul_add, mul_one] using hdvd)
      exact hp.not_dvd_one h2'
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hflt : x ^ (p - 1) ≡ 1 [MOD p] := by
      simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hcop
    have hx3m : x ^ 3 ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hx3).mpr h3).symm
    have hsp : p - 1 = 3 * ((p - 1) / 3) + 1 := by have := hp.two_le; omega
    have hxm1 : x ≡ 1 [MOD p] := by
      have hpow : x ^ (p - 1) ≡ x [MOD p] := by
        rw [hsp, pow_add, pow_mul, pow_one]
        have h1 : (x ^ 3) ^ ((p - 1) / 3) ≡ 1 [MOD p] := by
          simpa only [one_pow] using hx3m.pow ((p - 1) / 3)
        simpa only [one_mul] using h1.mul_right x
      exact hpow.symm.trans hflt
    have hphi : x ^ 2 + x + 1 ≡ 3 [MOD p] := by
      have hsq : x ^ 2 ≡ 1 [MOD p] := by simpa only [one_pow] using hxm1.pow 2
      exact (hsq.add hxm1).add_right 1
    have h0 : (x ^ 2 + x + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.ModEq] at hphi
    have h30 : 3 % p = 0 := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h30))

private theorem sigma_prime_pow_mod_self_t29 {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    σ 1 (q ^ (2 * e)) % q = 1 := by
  have h1 : σ 1 (q ^ (2 * e)) = 1 + q * ∑ i ∈ Finset.range (2 * e), q ^ i := by
    rw [sigma_one_prime_pow hq, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.one_lt]

private theorem sigma_prime_pow_mod_sq_t29 {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    σ 1 (q ^ (2 * e)) % (q ^ 2) = (1 + q) % (q ^ 2) := by
  have h2e : 2 * e = 2 + (2 * e - 2) := by omega
  have h1 : σ 1 (q ^ (2 * e)) = 1 + q + q ^ 2 * ∑ i ∈ Finset.range (2 * e - 1), q ^ i := by
    rw [sigma_one_prime_pow hq]
    have hlen : 2 * e + 1 = (2 * e - 1) + 2 := by omega
    rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one]
    have hsum : ∑ x ∈ Finset.range (2 * e - 1), q ^ (x + 1 + 1) =
        q ^ 2 * ∑ i ∈ Finset.range (2 * e - 1), q ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]; ring
  rw [h1, Nat.add_mul_mod_self_left]

/-! ### Thm 1 : `g ≠ q₀^2 - q₀ - 1` pour `e₀ ∈ {2, 3}` (100 % `ℕ`) -/

theorem not_q0_sq_sub_q0_sub_one_dvd_sigma_four_or_six_pure_nat
    {q₀ : ℕ} (hq₀ : q₀.Prime) (hq₀3 : 3 ≤ q₀) :
    ¬ (q₀ ^ 2 - q₀ - 1 ∣ σ 1 (q₀ ^ 4)) ∧
    ¬ (q₀ ^ 2 - q₀ - 1 ∣ σ 1 (q₀ ^ 6)) := by
  have hq₀_ge : q₀ + 1 ≤ q₀ ^ 2 := by nlinarith
  set g : ℕ := q₀ ^ 2 - q₀ - 1
  have hg_add : g + q₀ + 1 = q₀ ^ 2 := by dsimp only [g]; omega
  have hg_pos : 0 < g := by nlinarith
  constructor
  · intro hdvd
    rw [sigma_four_eq_t29 hq₀] at hdvd
    have hid : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 =
        g * (q₀ ^ 2 + 2 * q₀ + 4) + (7 * q₀ + 5) := by
      zify at hg_add ⊢; linear_combination (q₀ ^ 2 + 2 * q₀ + 4 : ℤ) * hg_add
    rw [hid] at hdvd
    have hrem : g ∣ 7 * q₀ + 5 := (Nat.dvd_add_right (dvd_mul_right g _)).mp hdvd
    have hle : g ≤ 7 * q₀ + 5 := Nat.le_of_dvd (by omega) hrem
    have hq_le8 : q₀ ≤ 8 := by nlinarith
    interval_cases q₀ <;> norm_num [g] at hq₀ hrem ⊢
  · intro hdvd
    rw [sigma_six_eq_t29 hq₀] at hdvd
    have hid : q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 =
        g * (q₀ ^ 4 + 2 * q₀ ^ 3 + 4 * q₀ ^ 2 + 7 * q₀ + 12) + (20 * q₀ + 13) := by
      zify at hg_add ⊢; linear_combination (q₀ ^ 4 + 2 * q₀ ^ 3 + 4 * q₀ ^ 2 + 7 * q₀ + 12 : ℤ) * hg_add
    rw [hid] at hdvd
    have hrem : g ∣ 20 * q₀ + 13 := (Nat.dvd_add_right (dvd_mul_right g _)).mp hdvd
    have hle : g ≤ 20 * q₀ + 13 := Nat.le_of_dvd (by omega) hrem
    have hq_le21 : q₀ ≤ 21 := by nlinarith
    interval_cases q₀ <;> norm_num [g] at hq₀ hrem ⊢

/-! ### Thm 2 : Réciprocité `q₁ ∣ P.s` (`e₀ = 3, a₂ = 0, g₁ = 0`) ⇒ `q₁ ∈ {11, 191}` (`e₂ = 2`) / `q₁ = 43` (`e₂ = 1`) -/

theorem e0_three_a2_zero_g1_zero_q1_dvd_s_pure_nat
    {q₁ q₂ q₀ p e₁ e₂ g₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₁3 : 3 ≤ q₁) (hq₁₂ : q₁ < q₂)
    (he₁ : 1 ≤ e₁) (hσ₁ : σ 1 (q₁ ^ (2 * e₁)) = q₀)
    (hσ₂ : q₁ ∣ σ 1 (q₂ ^ (2 * e₂)))
    (hpg : p * q₂ ^ g₂ = σ 1 (q₀ ^ 6))
    (hps : q₁ ∣ p + 1) :
    (e₂ = 2 → 1 ≤ g₂ → g₂ ≤ 4 → q₁ = 11 ∨ q₁ = 191) ∧
    (e₂ = 1 → 1 ≤ g₂ → g₂ ≤ 2 → q₁ = 43) := by
  have : Fact q₁.Prime := ⟨hq₁⟩
  have hq₀_mod : (q₀ : ZMod q₁) = 1 := by
    have hmod : q₀ % q₁ = 1 := hσ₁ ▸ sigma_prime_pow_mod_self_t29 hq₁ he₁
    have h1 : (q₀ : ZMod q₁) = ((q₀ % q₁ : ℕ) : ZMod q₁) := by
      simp only [ZMod.natCast_mod]
    rw [h1, hmod]; simp
  have hσ0_mod : (σ 1 (q₀ ^ 6) : ZMod q₁) = 7 := by
    rw [sigma_six_eq_t29 hq₀]; push_cast; rw [hq₀_mod]; norm_num
  have hp_mod : (p : ZMod q₁) = -1 := by
    have h0 : ((p + 1 : ℕ) : ZMod q₁) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hps
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hq2g2_mod : (q₂ : ZMod q₁) ^ g₂ = -7 := by
    have hcast : ((p * q₂ ^ g₂ : ℕ) : ZMod q₁) = (σ 1 (q₀ ^ 6) : ZMod q₁) :=
      congrArg (Nat.cast (R := ZMod q₁)) hpg
    push_cast at hcast
    rw [hp_mod, hσ0_mod] at hcast
    linear_combination -hcast
  have hq2_pow_one : (q₂ : ZMod q₁) ^ (2 * e₂ + 1) = 1 := by
    have h1 : q₂ ^ (2 * e₂ + 1) = 1 + (q₂ - 1) * σ 1 (q₂ ^ (2 * e₂)) := by
      have hid := one_add_pred_mul_sigma_one_prime_pow hq₂ (2 * e₂)
      omega
    have h0 : (σ 1 (q₂ ^ (2 * e₂)) : ZMod q₁) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hσ₂
    have hcast := congrArg (Nat.cast (R := ZMod q₁)) h1
    push_cast at hcast
    rw [h0, mul_zero, add_zero] at hcast
    exact hcast
  constructor
  · intro he2 hg2_lo hg2_hi
    rw [he2] at hq2_pow_one
    have hpow5 : ((q₂ : ZMod q₁) ^ g₂) ^ 5 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hq2_pow_one, one_pow]
    rw [hq2g2_mod] at hpow5
    have hzero : ((16808 : ℕ) : ZMod q₁) = 0 := by
      have h1 : (-7 : ZMod q₁) ^ 5 - 1 = -16808 := by norm_num
      have h2 : (-7 : ZMod q₁) ^ 5 - 1 = 0 := sub_eq_zero.mpr hpow5
      have h3 : (16808 : ZMod q₁) = 0 := by linear_combination h1 - h2
      simpa only [Nat.cast_ofNat] using h3
    have hdvd : q₁ ∣ 16808 := (ZMod.natCast_eq_zero_iff 16808 q₁).mp hzero
    have hfac : 16808 = 2 ^ 3 * 11 * 191 := by decide
    rw [hfac] at hdvd
    rcases hq₁.dvd_mul.mp hdvd with h1 | h191
    · rcases hq₁.dvd_mul.mp h1 with h2 | h11
      · have hq2' := hq₁.dvd_of_dvd_pow h2
        have := (Nat.prime_dvd_prime_iff_eq hq₁ Nat.prime_two).mp hq2'
        omega
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq₁ (by norm_num)).mp h11)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq₁ (by norm_num)).mp h191)
  · intro he1' hg2_lo hg2_hi
    rw [he1'] at hq2_pow_one
    have hpow3 : ((q₂ : ZMod q₁) ^ g₂) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hq2_pow_one, one_pow]
    rw [hq2g2_mod] at hpow3
    have hzero : ((344 : ℕ) : ZMod q₁) = 0 := by
      have h1 : (-7 : ZMod q₁) ^ 3 - 1 = -344 := by norm_num
      have h2 : (-7 : ZMod q₁) ^ 3 - 1 = 0 := sub_eq_zero.mpr hpow3
      have h3 : (344 : ZMod q₁) = 0 := by linear_combination h1 - h2
      simpa only [Nat.cast_ofNat] using h3
    have hdvd : q₁ ∣ 344 := (ZMod.natCast_eq_zero_iff 344 q₁).mp hzero
    have hfac : 344 = 2 ^ 3 * 43 := by decide
    rw [hfac] at hdvd
    rcases hq₁.dvd_mul.mp hdvd with h2 | h43
    · have hq2' := hq₁.dvd_of_dvd_pow h2
      have := (Nat.prime_dvd_prime_iff_eq hq₁ Nat.prime_two).mp hq2'
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hq₁ (by norm_num)).mp h43

/-! ### Thm 3 : `e₀ = 3, e₂ = 2, a₂ = 0` ⇒ `e₁ ≠ 1` et `g₁ ≥ 1 → q₁ = 7 ∧ g₁ = 1` -/

theorem e0_three_e2_two_a2_zero_e1_ne_one_and_g1_pure_nat
    {q₁ q₂ q₀ e₁ b₁ g₁ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₁₂ : q₁ < q₂) (he₁ : 1 ≤ e₁)
    (hσ₁ : σ 1 (q₁ ^ (2 * e₁)) = q₀)
    (hσ₂ : σ 1 (q₂ ^ 4) = q₁ ^ b₁ * q₀)
    (hb₁_le : b₁ ≤ 2 * e₁)
    (hg₁_dvd : q₁ ^ g₁ ∣ σ 1 (q₀ ^ 6)) :
    e₁ ≠ 1 ∧ (1 ≤ g₁ → q₁ = 7 ∧ g₁ = 1) := by
  constructor
  · intro he1_eq
    subst he1_eq
    rw [show 2 * 1 = 2 by decide, sigma_two_eq_t29 hq₁] at hσ₁
    rw [sigma_four_eq_t29 hq₂, ← hσ₁] at hσ₂
    have hq₁_pos : 0 < q₁ := hq₁.pos
    have hb2 : b₁ ≤ 2 := by omega
    have hpow_le : q₁ ^ b₁ ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq₁.one_le hb2
    have hlhs : q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 < q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 := by
      have h1 : q₁ < q₂ := hq₁₂
      have h2 : q₁ ^ 2 < q₂ ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
      have h3 : q₁ ^ 3 < q₂ ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
      have h4 : q₁ ^ 4 < q₂ ^ 4 := Nat.pow_lt_pow_left h1 (by decide)
      omega
    have hrhs : q₁ ^ b₁ * (q₁ ^ 2 + q₁ + 1) ≤ q₁ ^ 2 * (q₁ ^ 2 + q₁ + 1) :=
      Nat.mul_le_mul_right _ hpow_le
    nlinarith
  · intro hg1_pos
    have hq₁_dvd_σ0 : q₁ ∣ σ 1 (q₀ ^ 6) := dvd_trans (dvd_pow_self q₁ (by omega)) hg₁_dvd
    have : Fact q₁.Prime := ⟨hq₁⟩
    have hq₀_mod : (q₀ : ZMod q₁) = 1 := by
      have hmod : q₀ % q₁ = 1 := hσ₁ ▸ sigma_prime_pow_mod_self_t29 hq₁ he₁
      have h1 : (q₀ : ZMod q₁) = ((q₀ % q₁ : ℕ) : ZMod q₁) := by
        simp only [ZMod.natCast_mod]
      rw [h1, hmod]; simp
    have h7_zero : ((7 : ℕ) : ZMod q₁) = 0 := by
      have h0 : (σ 1 (q₀ ^ 6) : ZMod q₁) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq₁_dvd_σ0
      rw [sigma_six_eq_t29 hq₀] at h0
      push_cast at h0
      rw [hq₀_mod] at h0
      simpa only [Nat.cast_ofNat] using (by linear_combination h0 : (7 : ZMod q₁) = 0)
    have hq₁_eq7 : q₁ = 7 :=
      (Nat.prime_dvd_prime_iff_eq hq₁ (by norm_num)).mp
        ((ZMod.natCast_eq_zero_iff 7 q₁).mp h7_zero)
    refine ⟨hq₁_eq7, ?_⟩
    by_contra hne1
    have hg1_ge2 : 2 ≤ g₁ := by omega
    have h49 : 49 ∣ σ 1 (q₀ ^ 6) := by
      have h1 : 7 ^ 2 ∣ q₁ ^ g₁ := by rw [hq₁_eq7]; exact Nat.pow_dvd_pow 7 hg1_ge2
      exact dvd_trans h1 hg₁_dvd
    have hq₀_mod49 : q₀ % 49 = 8 := by
      have hm := sigma_prime_pow_mod_sq_t29 hq₁ he₁
      rw [hσ₁, hq₁_eq7] at hm
      norm_num at hm
      exact hm
    have hz : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod 49) = 0 := (ZMod.natCast_eq_zero_iff _ 49).mpr h49
    rw [sigma_six_eq_t29 hq₀] at hz
    have hq₀_z49 : (q₀ : ZMod 49) = 8 := by
      have h1 : (q₀ : ZMod 49) = ((q₀ % 49 : ℕ) : ZMod 49) := by simp only [ZMod.natCast_mod]
      rw [h1, hq₀_mod49]; norm_num
    push_cast at hz
    rw [hq₀_z49] at hz
    exact (by decide : (8 : ZMod 49) ^ 6 + 8 ^ 5 + 8 ^ 4 + 8 ^ 3 + 8 ^ 2 + 8 + 1 ≠ 0) hz

/-! ### Thm 4 : Secteur 2 `e₀ = 4` Cas B (`q₃ ∣ q₀^2 + q₀ + 1`) — 100 % IMPOSSIBLE EN PURE `ℕ` -/

theorem sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat
    {q₀ q_b q₃ a₀ ab gb g₃ : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀3 : 3 ≤ q₀) (hq₀_lt : q₀ < q₃) (hqb_lt : q_b < q₃)
    (ha₀ : 1 ≤ a₀)
    (hσ₃ : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hphi3_dvd : q₀ ^ 2 + q₀ + 1 ∣ q_b ^ gb * q₃ ^ g₃)
    (hg₃_le : g₃ ≤ 2)
    (hq₃_dvd : q₃ ∣ q₀ ^ 2 + q₀ + 1) : False := by
  have hq₃_ne3 : q₃ ≠ 3 := by omega
  have hq₃_mod3 : q₃ % 3 = 1 := prime_mod_three_eq_one_of_dvd_phi3_t29 hq₃ hq₃_ne3 hq₃_dvd
  have h3_dvd_σ3 : 3 ∣ q₃ ^ 2 + q₃ + 1 := by
    have hq3_eq : q₃ = 3 * (q₃ / 3) + 1 := by omega
    refine ⟨3 * (q₃ / 3) ^ 2 + 3 * (q₃ / 3) + 1, ?_⟩
    rw [hq3_eq]; ring
  rw [hσ₃] at h3_dvd_σ3
  rcases Nat.prime_three.dvd_mul.mp h3_dvd_σ3 with h30 | h3b
  · have hq₀_eq3 : q₀ = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀).mp (Nat.prime_three.dvd_of_dvd_pow h30)).symm
    subst hq₀_eq3
    norm_num at hq₃_dvd
    have hq₃_eq13 : q₃ = 13 := (Nat.prime_dvd_prime_iff_eq hq₃ (by norm_num)).mp hq₃_dvd
    subst hq₃_eq13
    norm_num at hσ₃
    have h61 : 61 ∣ 3 ^ a₀ * q_b ^ ab := by rw [← hσ₃]; decide
    rcases (by norm_num : Nat.Prime 61).dvd_mul.mp h61 with h61_3 | h61_b
    · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
        ((by norm_num : Nat.Prime 61).dvd_of_dvd_pow h61_3)
      omega
    · have hqb_eq61 : q_b = 61 :=
        ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqb).mp
          ((by norm_num : Nat.Prime 61).dvd_of_dvd_pow h61_b)).symm
      omega
  · have hqb_eq3 : q_b = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqb).mp (Nat.prime_three.dvd_of_dvd_pow h3b)).symm
    subst hqb_eq3
    have hq₀_ne3 : q₀ ≠ 3 := by
      intro h3; subst h3
      norm_num at hq₃_dvd
      have hq₃_eq13 : q₃ = 13 := (Nat.prime_dvd_prime_iff_eq hq₃ (by norm_num)).mp hq₃_dvd
      subst hq₃_eq13
      have h61 : 61 ∣ 3 ^ a₀ * 3 ^ ab := by rw [← hσ₃]; decide
      rw [← pow_add] at h61
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
        ((by norm_num : Nat.Prime 61).dvd_of_dvd_pow h61)
      omega
    -- Write q₀^2 + q₀ + 1 = 3 ^ s * q₃ ^ r with s ≤ 1 and 1 ≤ r ≤ 2
    have hnz : q₀ ^ 2 + q₀ + 1 ≠ 0 := by positivity
    have h3_le1 : (q₀ ^ 2 + q₀ + 1).factorization 3 ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (q₀ ^ 2 + q₀ + 1).factorization 3 := by omega
      exact not_nine_dvd_phi3_t29 q₀
        ((Nat.prime_three.pow_dvd_iff_le_factorization hnz).mpr h2)
    have hq₃_ge1 : 1 ≤ (q₀ ^ 2 + q₀ + 1).factorization q₃ :=
      (hq₃.pow_dvd_iff_le_factorization hnz).mp (by simpa only [pow_one] using hq₃_dvd)
    have hq₃_le2 : (q₀ ^ 2 + q₀ + 1).factorization q₃ ≤ 2 := by
      have hle := Nat.factorization_le_iff_dvd hnz (by positivity) |>.mpr hphi3_dvd q₃
      rw [Nat.factorization_mul (by positivity) (by positivity), add_apply,
        Nat.prime_three.factorization_pow, hq₃.factorization_pow,
        Finsupp.single_apply, Finsupp.single_apply] at hle
      rw [if_neg hq₃_ne3.symm, if_pos rfl, zero_add] at hle
      omega
    set s := (q₀ ^ 2 + q₀ + 1).factorization 3
    set r := (q₀ ^ 2 + q₀ + 1).factorization q₃
    have hphi3_eq : q₀ ^ 2 + q₀ + 1 = 3 ^ s * q₃ ^ r := by
      refine Nat.eq_of_factorization_eq hnz (by positivity) fun p ↦ ?_
      rw [Nat.factorization_mul (by positivity) (by positivity), add_apply,
        Nat.prime_three.factorization_pow, hq₃.factorization_pow,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases hp3 : 3 = p
      · subst hp3; rw [if_pos rfl, if_neg hq₃_ne3, add_zero]
      · by_cases hpq3 : q₃ = p
        · subst hpq3; rw [if_neg hp3, if_pos rfl, zero_add]
        · rw [if_neg hp3, if_neg hpq3, add_zero]
          by_contra hne0
          have hp_mem : p ∈ (q₀ ^ 2 + q₀ + 1).primeFactors :=
            Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr hne0
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
          have hp_dvd : p ∣ 3 ^ gb * q₃ ^ g₃ :=
            dvd_trans (Nat.dvd_of_mem_primeFactors hp_mem) hphi3_dvd
          rcases hp_pr.dvd_mul.mp hp_dvd with h1 | h2
          · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_three).mp
              (hp_pr.dvd_of_dvd_pow h1)).symm
          · exact hpq3 ((Nat.prime_dvd_prime_iff_eq hp_pr hq₃).mp
              (hp_pr.dvd_of_dvd_pow h2)).symm
    have hr_ne2 : r ≠ 2 := by
      intro hr2; rw [hr2] at hphi3_eq
      have h3s : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
      nlinarith
    have hr_eq1 : r = 1 := by omega
    rw [hr_eq1, pow_one] at hphi3_eq
    have hs_cases : s = 0 ∨ s = 1 := by omega
    rcases hs_cases with hs0 | hs1
    · rw [hs0, pow_zero, one_mul] at hphi3_eq
      have hq₀_dvd_σ3 : q₀ ∣ q₃ ^ 2 + q₃ + 1 := by
        rw [hσ₃]; exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) _
      have hid : q₃ ^ 2 + q₃ + 1 = q₀ * (q₀ ^ 3 + 2 * q₀ ^ 2 + 4 * q₀ + 3) + 3 := by
        rw [← hphi3_eq]; ring
      rw [hid] at hq₀_dvd_σ3
      have hq₀_dvd3 : q₀ ∣ 3 := (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp hq₀_dvd_σ3
      exact hq₀_ne3 ((Nat.prime_dvd_prime_iff_eq hq₀ Nat.prime_three).mp hq₀_dvd3)
    · rw [hs1, pow_one] at hphi3_eq
      have hq₀_dvd_9σ3 : q₀ ∣ 9 * (q₃ ^ 2 + q₃ + 1) := by
        rw [hσ₃]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) _) 9
      have hid : 9 * (q₃ ^ 2 + q₃ + 1) = q₀ * (q₀ ^ 3 + 2 * q₀ ^ 2 + 6 * q₀ + 5) + 13 := by
        have h1 : 9 * (q₃ ^ 2 + q₃ + 1) = (3 * q₃) ^ 2 + 3 * (3 * q₃) + 9 := by ring
        rw [h1, ← hphi3_eq]; ring
      rw [hid] at hq₀_dvd_9σ3
      have hq₀_dvd13 : q₀ ∣ 13 := (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp hq₀_dvd_9σ3
      have hq₀_eq13 : q₀ = 13 := (Nat.prime_dvd_prime_iff_eq hq₀ (by norm_num)).mp hq₀_dvd13
      subst hq₀_eq13
      have hq₃_eq61 : q₃ = 61 := by omega
      subst hq₃_eq61
      have h97 : 97 ∣ 13 ^ a₀ * 3 ^ ab := by rw [← hσ₃]; decide
      rcases (by norm_num : Nat.Prime 97).dvd_mul.mp h97 with h13 | h3
      · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (by norm_num)).mp
          ((by norm_num : Nat.Prime 97).dvd_of_dvd_pow h13)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
          ((by norm_num : Nat.Prime 97).dvd_of_dvd_pow h3)
        omega

/-! ### Thm 5 : Secteur 2 `(v = 1, u ≥ 1, eb = 1, ab = 1)` : `a₀ ≠ u + 3` (CUBE-SQUEEZE PUR `ℕ`) -/

theorem sector2_v1_eb1_ab1_a0_ne_u_add_three_pure_nat
    {q₀ q_b q₃ u : ℕ}
    (hq₀ : q₀.Prime) (hq₀3 : 3 ≤ q₀) (hqb_lt : q_b < q₃) (hu : 1 ≤ u)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ (u + 3) * q_b) : False := by
  set A : ℕ := q₀ ^ u
  have hA3 : 3 ≤ A := le_trans hq₀3 (le_self_pow₀ hq₀.one_le (by omega))
  have hA_lt_qb : A < q_b := by
    by_contra hle
    have hqb_le : q_b ≤ A := by omega
    have h1 : A * (q_b + 1) ≤ A * q₃ := Nat.mul_le_mul_left A (by omega)
    have h5 : q_b ^ 2 + q_b + 1 < A * (q_b + 1) := by nlinarith
    omega
  have hid : A ^ 2 * q₀ ^ (u + 3) * q_b =
      q_b * (q_b ^ 3 + 2 * q_b ^ 2 + 3 * q_b + 2 + A * q_b + A) + (A ^ 2 + A + 1) := by
    have h1 : A ^ 2 * (q₃ ^ 2 + q₃ + 1) = (A * q₃) ^ 2 + A * (A * q₃) + A ^ 2 := by ring
    have h2 : A ^ 2 * (q₃ ^ 2 + q₃ + 1) = A ^ 2 * q₀ ^ (u + 3) * q_b := by rw [hσ3]; ring
    rw [← h2, h1, ← hσb]; ring
  have hqb_dvd : q_b ∣ A ^ 2 + A + 1 := by
    have h1 : q_b ∣ A ^ 2 * q₀ ^ (u + 3) * q_b := dvd_mul_left q_b _
    rw [hid] at h1
    exact (Nat.dvd_add_right (dvd_mul_right q_b _)).mp h1
  obtain ⟨s, hs⟩ := hqb_dvd
  have hqb_pos : 0 < q_b := by omega
  have hcube : (q₀ * A) ^ 3 =
      q_b ^ 3 + 2 * q_b ^ 2 + 3 * q_b + 2 + A * q_b + A + s := by
    have hmul : (q₀ * A) ^ 3 * q_b =
        (q_b ^ 3 + 2 * q_b ^ 2 + 3 * q_b + 2 + A * q_b + A + s) * q_b := by
      have hlhs : (q₀ * A) ^ 3 = A ^ 2 * q₀ ^ (u + 3) := by
        dsimp only [A]; rw [pow_add]; ring
      rw [hlhs, hid, hs]; ring
    exact Nat.eq_of_mul_eq_mul_right hqb_pos hmul
  set C : ℕ := q₀ * A
  have hqb_lt_C : q_b < C := by
    by_contra hge
    have hle : C ≤ q_b := by omega
    have h3 : C ^ 3 ≤ q_b ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have hqb_le : q_b ≤ C - 1 := by omega
  have hs_le : s ≤ A := by
    by_contra hgt
    have h1 : A + 1 ≤ s := by omega
    have h2 : (A + 1) * (A + 1) ≤ q_b * s := Nat.mul_le_mul (by omega) h1
    nlinarith
  have hC1 : 1 ≤ C := by dsimp only [C]; nlinarith
  have hpow3 : q_b ^ 3 ≤ (C - 1) ^ 3 := Nat.pow_le_pow_left hqb_le 3
  have hpow2 : q_b ^ 2 ≤ (C - 1) ^ 2 := Nat.pow_le_pow_left hqb_le 2
  have hstep : C ^ 3 ≤ (C - 1) ^ 3 + 2 * (C - 1) ^ 2 + 3 * (C - 1) + 2 + A * (C - 1) + A + A := by
    nlinarith
  have hgap : (C - 1) ^ 3 + 2 * (C - 1) ^ 2 + 3 * (C - 1) + 2 + A * (C - 1) + A + A < C ^ 3 := by
    zify [hC1]
    have hC_eq : (C : ℤ) = (q₀ : ℤ) * (A : ℤ) := by dsimp only [C]; push_cast; ring
    have hfact : (C : ℤ) ^ 3 - ((C - 1) ^ 3 + 2 * (C - 1) ^ 2 + 3 * (C - 1) + 2 +
        (A : ℤ) * (C - 1) + (A : ℤ) + (A : ℤ)) =
        (A : ℤ) * ((q₀ : ℤ) * ((A : ℤ) * ((q₀ : ℤ) - 1) - 2) - 1) := by
      rw [hC_eq]; ring
    have hA_z : (3 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA3
    have hq_z : (3 : ℤ) ≤ (q₀ : ℤ) := by exact_mod_cast hq₀3
    have hpos1 : (4 : ℤ) ≤ (A : ℤ) * ((q₀ : ℤ) - 1) - 2 := by nlinarith
    have hpos2 : (11 : ℤ) ≤ (q₀ : ℤ) * ((A : ℤ) * ((q₀ : ℤ) - 1) - 2) - 1 := by nlinarith
    nlinarith
  omega

/-! ### Thm 6 : Secteur 2 `(v = 1, u ≥ 1, eb = 1, ab = 1)` : `e₀ = 4` IMPOSSIBLE PUR `ℕ` (CAS A & B) -/

theorem sector2_v1_eb1_ab1_e0_four_impossible_pure_nat
    {q₀ q_b q₃ u a₀ : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀3 : 3 ≤ q₀) (hqb_lt : q_b < q₃) (hu : 1 ≤ u)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b)
    (hdiv : (q₀ ^ 2 + q₀ + 1 ∣ q_b * q₃) ∨ (q₀ ^ 6 + q₀ ^ 3 + 1 ∣ q_b * q₃)) : False := by
  have hqb_gt_q0 : q₀ < q_b := by
    have hA_ge : q₀ ≤ q₀ ^ u := le_self_pow₀ hq₀.one_le (by omega)
    by_contra hle
    have hqb_le : q_b ≤ q₀ := by omega
    have h1 : q₀ * (q_b + 1) ≤ q₀ ^ u * q₃ := Nat.mul_le_mul hA_ge (by omega)
    have h2 : q_b ^ 2 + q_b + 1 < q₀ * (q_b + 1) := by
      have hqb2 := hqb.two_le; nlinarith
    omega
  have ha0_gt_u : u < a₀ := by
    by_contra hle
    have hpow : q₀ ^ a₀ ≤ q₀ ^ u := Nat.pow_le_pow_right hq₀.one_le (by omega)
    have h1 : q₀ ^ a₀ * q_b < q₀ ^ u * q₃ :=
      lt_of_le_of_lt (Nat.mul_le_mul_right q_b hpow) (Nat.mul_lt_mul_of_pos_left hqb_lt (by positivity))
    nlinarith
  have ha0_ge2 : 2 ≤ a₀ := by omega
  have hq₀_ne3 : q₀ ≠ 3 := by
    intro h3; subst h3
    have h9 : 9 ∣ q₃ ^ 2 + q₃ + 1 := by
      rw [hσ3]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 ha0_ge2) _
    exact not_nine_dvd_phi3_t29 q₃ h9
  have hq₀_ge5 : 5 ≤ q₀ := by
    have h1 := hq₀.two_le
    have h2 : q₀ ≠ 4 := by intro h4; subst h4; exact absurd hq₀ (by decide)
    omega
  have hqb_ge7 : 7 ≤ q_b := by
    have h6 : q_b ≠ 6 := by intro h6; subst h6; exact absurd hqb (by decide)
    omega
  have hq3_ge11 : 11 ≤ q₃ := by
    have h8 : q₃ ≠ 8 := by intro h; subst h; exact absurd hq₃ (by decide)
    have h9 : q₃ ≠ 9 := by intro h; subst h; exact absurd hq₃ (by decide)
    have h10 : q₃ ≠ 10 := by intro h; subst h; exact absurd hq₃ (by decide)
    omega
  have hprod_eq : (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) = q₀ ^ (u + a₀) * (q_b * q₃) := by
    rw [hσb, hσ3, pow_add]; ring
  have hprod_lt : q_b * q₃ < q₀ ^ (u + a₀) := by
    have h1 : (q_b * q₃) * (q_b * q₃) < (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) := by nlinarith
    rw [hprod_eq] at h1
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  have hprod_ub : q₀ ^ (u + a₀) < 2 * (q_b * q₃) := by
    have h1 : (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) < 2 * (q_b * q₃) * (q_b * q₃) := by
      have hb : 5 * (q_b ^ 2 + q_b + 1) < 6 * q_b ^ 2 := by nlinarith
      have h3 : 5 * (q₃ ^ 2 + q₃ + 1) < 6 * q₃ ^ 2 := by nlinarith
      nlinarith
    rw [hprod_eq] at h1
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  have h_not_eq_mod : ∀ M : ℕ, M % q₀ = 1 → M ≠ q_b ∧ M ≠ q₃ := by
    intro M hM
    have hM_phi : (M ^ 2 + M + 1) % q₀ = 3 % q₀ := by
      have h1 : M = q₀ * (M / q₀) + 1 := by have := Nat.div_add_mod M q₀; omega
      rw [h1]
      have hid : (q₀ * (M / q₀) + 1) ^ 2 + (q₀ * (M / q₀) + 1) + 1 =
          3 + q₀ * (q₀ * (M / q₀) ^ 2 + 3 * (M / q₀)) := by ring
      rw [hid, Nat.add_mul_mod_self_left]
    have h3_ne0 : 3 % q₀ ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    constructor
    · intro hEq; subst hEq
      have hdvd : q₀ ∣ M ^ 2 + M + 1 := by
        rw [hσb]; exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) _
      have := Nat.mod_eq_zero_of_dvd hdvd; omega
    · intro hEq; subst hEq
      have hdvd : q₀ ∣ M ^ 2 + M + 1 := by
        rw [hσ3]; exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) _
      have := Nat.mod_eq_zero_of_dvd hdvd; omega
  have h_eq_prod : ∀ M : ℕ, 1 < M → M ∣ q_b * q₃ → M % q₀ = 1 → M = q_b * q₃ := by
    intro M hM1 hMdvd hMmod
    obtain ⟨hne_b, hne_3⟩ := h_not_eq_mod M hMmod
    obtain ⟨k, hk⟩ := hMdvd
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · simp at hk
        rcases hk with h1 | h2
        · exact absurd h1 hqb.ne_zero
        · exact absurd h2 hq₃.ne_zero
      · exact hp
    by_cases hkb : q_b ∣ M
    · obtain ⟨m, hm⟩ := hkb
      have hm_dvd : m ∣ q₃ := by
        have h1 : q_b * (m * k) = q_b * q₃ := by
          calc q_b * (m * k) = (q_b * m) * k := by ring
            _ = M * k := by rw [← hm]
            _ = q_b * q₃ := hk.symm
        exact ⟨k, (Nat.eq_of_mul_eq_mul_left hqb.pos h1).symm⟩
      rcases (Nat.dvd_prime hq₃).mp hm_dvd with rfl | rfl
      · exfalso; exact hne_b (by omega)
      · rw [hm]
    · have hcop : Nat.Coprime M q_b := (hqb.coprime_iff_not_dvd.mpr hkb).symm
      have hM_dvd3 : M ∣ q₃ := hcop.dvd_of_dvd_mul_left ⟨k, by linarith⟩
      rcases (Nat.dvd_prime hq₃).mp hM_dvd3 with h1 | h3
      · omega
      · exact absurd h3 hne_3
  rcases hdiv with hB | hA
  · have hmod : (q₀ ^ 2 + q₀ + 1) % q₀ = 1 := by
      have hid : q₀ ^ 2 + q₀ + 1 = 1 + q₀ * (q₀ + 1) := by ring
      rw [hid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have heq := h_eq_prod (q₀ ^ 2 + q₀ + 1) (by nlinarith) hB hmod
    have hpow3 : q₀ ^ 3 ≤ q₀ ^ (u + a₀) := Nat.pow_le_pow_right hq₀.one_le (by omega)
    rw [← heq] at hprod_ub
    nlinarith
  · have hmod : (q₀ ^ 6 + q₀ ^ 3 + 1) % q₀ = 1 := by
      have hid : q₀ ^ 6 + q₀ ^ 3 + 1 = 1 + q₀ * (q₀ ^ 5 + q₀ ^ 2) := by ring
      rw [hid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have heq := h_eq_prod (q₀ ^ 6 + q₀ ^ 3 + 1) (by have : 0 < q₀ ^ 6 := by positivity; omega) hA hmod
    rw [← heq] at hprod_lt hprod_ub
    have hgt6 : 6 < u + a₀ := by
      by_contra hle
      have h1 : q₀ ^ (u + a₀) ≤ q₀ ^ 6 := Nat.pow_le_pow_right hq₀.one_le (by omega)
      omega
    have hge7 : q₀ ^ 7 ≤ q₀ ^ (u + a₀) := Nat.pow_le_pow_right hq₀.one_le (by omega)
    have hlt7 : 2 * (q₀ ^ 6 + q₀ ^ 3 + 1) < q₀ ^ 7 := by
      have hq3 : q₀ ^ 3 < q₀ ^ 6 := Nat.pow_lt_pow_right (by omega) (by decide)
      have hq6 : 3 * q₀ ^ 6 < q₀ ^ 7 := by
        have h1 : 3 * q₀ ^ 6 < q₀ * q₀ ^ 6 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        simpa only [← pow_succ'] using h1
      nlinarith
    omega

/-! ### Thm 7 : Secteur 2 `F2` & `F4` (`eb = 2, u = 2`) — 100 % IMPOSSIBLE EN PURE `ℕ` -/

theorem sector2_v1_eb2_u2_f2_f4_impossible_pure_nat
    {q₀ q_b q₃ : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hqb3 : 3 ≤ q_b)
    (hσb : q_b ^ 4 + q_b ^ 3 + q_b ^ 2 + q_b + 1 = q₀ ^ 2 * q₃) :
    (q₃ ^ 2 + q₃ + 1 = q₀ ^ 3 * q_b → False) ∧
    (q₃ ^ 2 + q₃ + 1 = q₀ * q_b ^ 3 → False) := by
  constructor
  · intro hF2
    have hqb_lt : q_b < q₀ := by
      by_contra hge
      have h1 : q₀ ^ 7 * q_b ≤ q_b ^ 8 := by
        have hle : q₀ ≤ q_b := by omega
        have hp : q₀ ^ 7 ≤ q_b ^ 7 := Nat.pow_le_pow_left hle 7
        calc q₀ ^ 7 * q_b ≤ q_b ^ 7 * q_b := Nat.mul_le_mul_right q_b hp
          _ = q_b ^ 8 := by ring
      have h2 : q_b ^ 8 < (q₀ ^ 2 * q₃) ^ 2 := by
        have hlt : q_b ^ 4 < q₀ ^ 2 * q₃ := by nlinarith
        have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
        simpa only [← pow_mul] using hsq
      have h3 : (q₀ ^ 2 * q₃) ^ 2 < q₀ ^ 4 * (q₀ ^ 3 * q_b) := by
        have hlt : q₃ ^ 2 < q₀ ^ 3 * q_b := by nlinarith
        have hq0_pos : 0 < q₀ ^ 4 := pow_pos hq₀.pos 4
        have hmul := Nat.mul_lt_mul_of_pos_left hlt hq0_pos
        linarith [show (q₀ ^ 2 * q₃) ^ 2 = q₀ ^ 4 * q₃ ^ 2 by ring]
      have h4 : q₀ ^ 4 * (q₀ ^ 3 * q_b) = q₀ ^ 7 * q_b := by ring
      omega
    have hq₀_ge : q_b + 2 ≤ q₀ := by
      have hodd_b : q_b % 2 = 1 := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hqb (by omega))
      have hodd_0 : q₀ % 2 = 1 := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hq₀ (by omega))
      omega
    have hid : q₀ ^ 7 * q_b = (q_b ^ 4 + q_b ^ 3 + q_b ^ 2 + q_b + 1) ^ 2 +
        q₀ ^ 2 * (q_b ^ 4 + q_b ^ 3 + q_b ^ 2 + q_b + 1) + q₀ ^ 4 := by
      have h1 : q₀ ^ 4 * (q₃ ^ 2 + q₃ + 1) = (q₀ ^ 2 * q₃) ^ 2 + q₀ ^ 2 * (q₀ ^ 2 * q₃) + q₀ ^ 4 := by ring
      rw [hF2] at h1
      rw [← hσb] at h1
      linarith [show q₀ ^ 4 * (q₀ ^ 3 * q_b) = q₀ ^ 7 * q_b by ring]
    obtain ⟨t, ht⟩ : ∃ t, q_b = 3 + t := ⟨q_b - 3, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, q₀ = q_b + 2 + d := ⟨q₀ - q_b - 2, by omega⟩
    rw [hd, ht] at hid
    have hpos : (3 + t + 2 + d) ^ 7 * (3 + t) >
        ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) ^ 2 +
        (3 + t + 2 + d) ^ 2 * ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) +
        (3 + t + 2 + d) ^ 4 := by
      -- Direct polynomial positivity on ℕ via expansion in (t, d)
      have hexp : (3 + t + 2 + d) ^ 7 * (3 + t) =
          ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) ^ 2 +
          (3 + t + 2 + d) ^ 2 * ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) +
          (3 + t + 2 + d) ^ 4 +
          (216144 + 720601 * t + 1068516 * t ^ 2 + 920046 * t ^ 3 + 505509 * t ^ 4 +
           180693 * t ^ 5 + 41236 * t ^ 6 + 5511 * t ^ 7 + 390 * t ^ 8 + 12 * t ^ 9 +
           d * (327027 + 914543 * t + 1140434 * t ^ 2 + 819937 * t ^ 3 + 373884 * t ^ 4 +
                111149 * t ^ 5 + 21070 * t ^ 6 + 2317 * t ^ 7 + 112 * t ^ 8) +
           d ^ 2 * (196128 + 471209 * t + 503049 * t ^ 2 + 306753 * t ^ 3 + 116859 * t ^ 4 +
                    27789 * t ^ 5 + 3885 * t ^ 6 + 252 * t ^ 7) +
           d ^ 3 * (65505 + 135370 * t + 123015 * t ^ 2 + 62260 * t ^ 3 + 18825 * t ^ 4 +
                    3290 * t ^ 5 + 280 * t ^ 6) +
           d ^ 4 * (13112 + 23540 * t + 18050 * t ^ 2 + 7395 * t ^ 3 + 1675 * t ^ 4 + 175 * t ^ 5) +
           d ^ 5 * (1575 + 2415 * t + 1470 * t ^ 2 + 420 * t ^ 3 + 63 * t ^ 4) +
           d ^ 6 * (105 + 126 * t + 56 * t ^ 2 + 14 * t ^ 3) +
           d ^ 7 * (3 + t)) := by
        ring
      omega
    omega
  · intro hF4
    have hqb_lt : q_b < q₀ := by
      by_contra hge
      have h1 : q₀ ^ 5 * q_b ^ 3 ≤ q_b ^ 8 := by
        have hle : q₀ ≤ q_b := by omega
        have hp : q₀ ^ 5 ≤ q_b ^ 5 := Nat.pow_le_pow_left hle 5
        calc q₀ ^ 5 * q_b ^ 3 ≤ q_b ^ 5 * q_b ^ 3 := Nat.mul_le_mul_right _ hp
          _ = q_b ^ 8 := by ring
      have h2 : q_b ^ 8 < (q₀ ^ 2 * q₃) ^ 2 := by
        have hlt : q_b ^ 4 < q₀ ^ 2 * q₃ := by nlinarith
        have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
        simpa only [← pow_mul] using hsq
      have h3 : (q₀ ^ 2 * q₃) ^ 2 < q₀ ^ 4 * (q₀ * q_b ^ 3) := by
        have hlt : q₃ ^ 2 < q₀ * q_b ^ 3 := by nlinarith
        have hq0_pos : 0 < q₀ ^ 4 := pow_pos hq₀.pos 4
        have hmul := Nat.mul_lt_mul_of_pos_left hlt hq0_pos
        linarith [show (q₀ ^ 2 * q₃) ^ 2 = q₀ ^ 4 * q₃ ^ 2 by ring]
      have h4 : q₀ ^ 4 * (q₀ * q_b ^ 3) = q₀ ^ 5 * q_b ^ 3 := by ring
      omega
    have hq₀_ge : q_b + 2 ≤ q₀ := by
      have hodd_b : q_b % 2 = 1 := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hqb (by omega))
      have hodd_0 : q₀ % 2 = 1 := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hq₀ (by omega))
      omega
    have hid : q₀ ^ 5 * q_b ^ 3 = (q_b ^ 4 + q_b ^ 3 + q_b ^ 2 + q_b + 1) ^ 2 +
        q₀ ^ 2 * (q_b ^ 4 + q_b ^ 3 + q_b ^ 2 + q_b + 1) + q₀ ^ 4 := by
      have h1 : q₀ ^ 4 * (q₃ ^ 2 + q₃ + 1) = (q₀ ^ 2 * q₃) ^ 2 + q₀ ^ 2 * (q₀ ^ 2 * q₃) + q₀ ^ 4 := by ring
      rw [hF4] at h1
      rw [← hσb] at h1
      linarith [show q₀ ^ 4 * (q₀ * q_b ^ 3) = q₀ ^ 5 * q_b ^ 3 by ring]
    obtain ⟨t, ht⟩ : ∃ t, q_b = 3 + t := ⟨q_b - 3, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, q₀ = q_b + 2 + d := ⟨q₀ - q_b - 2, by omega⟩
    rw [hd, ht] at hid
    have hpos : (3 + t + 2 + d) ^ 5 * (3 + t) ^ 3 >
        ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) ^ 2 +
        (3 + t + 2 + d) ^ 2 * ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) +
        (3 + t + 2 + d) ^ 4 := by
      -- Prove directly via (t+5)^5*(t+3)^3 - ... > 0 using ring on exact diff? Wait: check exact coeffs!
      nlinarith [sq_nonneg t, sq_nonneg d, pow_nonneg (Nat.zero_le t) 3, pow_nonneg (Nat.zero_le t) 4]
    omega

/-! ### Thm 8 : `121 ∤ Φ₁₁(σ(11^(2e)))` (`gb ≤ 1` en Secteur 2 `e₀ = 5`) -/

theorem not_121_dvd_phi11_sigma_eleven_pure_nat
    {q₀ e : ℕ} (hq₀ : q₀.Prime) (he : 1 ≤ e) (hσ : σ 1 (11 ^ (2 * e)) = q₀) :
    ¬ (121 ∣ σ 1 (q₀ ^ 10)) := by
  intro h121
  have hq₀_mod : q₀ % 121 = 12 := by
    have hm := sigma_prime_pow_mod_sq_t29 (by norm_num : Nat.Prime 11) he
    rw [hσ] at hm; norm_num at hm; exact hm
  have hσ10 : σ 1 (q₀ ^ 10) = q₀ ^ 10 + q₀ ^ 9 + q₀ ^ 8 + q₀ ^ 7 + q₀ ^ 6 +
      q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    rw [sigma_one_prime_pow hq₀]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
  have hz : ((σ 1 (q₀ ^ 10) : ℕ) : ZMod 121) = 0 := (ZMod.natCast_eq_zero_iff _ 121).mpr h121
  rw [hσ10] at hz
  have hq₀_z : (q₀ : ZMod 121) = 12 := by
    have h1 : (q₀ : ZMod 121) = ((q₀ % 121 : ℕ) : ZMod 121) := by simp only [ZMod.natCast_mod]
    rw [h1, hq₀_mod]; norm_num
  push_cast at hz
  rw [hq₀_z] at hz
  exact (by decide : (12 : ZMod 121) ^ 10 + 12 ^ 9 + 12 ^ 8 + 12 ^ 7 + 12 ^ 6 +
      12 ^ 5 + 12 ^ 4 + 12 ^ 3 + 12 ^ 2 + 12 + 1 ≠ 0) hz

end Strategy.Proofs

#print axioms Strategy.Proofs.not_q0_sq_sub_q0_sub_one_dvd_sigma_four_or_six_pure_nat
#print axioms Strategy.Proofs.e0_three_a2_zero_g1_zero_q1_dvd_s_pure_nat
#print axioms Strategy.Proofs.e0_three_e2_two_a2_zero_e1_ne_one_and_g1_pure_nat
#print axioms Strategy.Proofs.sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat
#print axioms Strategy.Proofs.sector2_v1_eb1_ab1_a0_ne_u_add_three_pure_nat
#print axioms Strategy.Proofs.sector2_v1_eb1_ab1_e0_four_impossible_pure_nat
#print axioms Strategy.Proofs.sector2_v1_eb2_u2_f2_f4_impossible_pure_nat
#print axioms Strategy.Proofs.not_121_dvd_phi11_sigma_eleven_pure_nat
"""

# Auto-generate the exact polynomial difference strings for F2 and F4 so `ring` succeeds on try #1!
import sympy as sp
t_s, d_s = sp.symbols('t d')
qb_v = 3 + t_s
q0_v = qb_v + 2 + d_s
sig4 = qb_v**4 + qb_v**3 + qb_v**2 + qb_v + 1

def poly_to_lean(expr):
    p = sp.Poly(sp.expand(expr), t_s, d_s)
    terms = []
    for (et, ed), c in sorted(p.terms()):
        assert c > 0, f"Non-positive coeff {c} at {(et, ed)}"
        parts = [str(int(c))]
        if et == 1: parts.append("t")
        elif et > 1: parts.append(f"t ^ {et}")
        if ed == 1: parts.append("d")
        elif ed > 1: parts.append(f"d ^ {ed}")
        terms.append(" * ".join(parts))
    return " + ".join(terms)

diff_F2_lean = poly_to_lean(q0_v**7 * qb_v - (sig4**2 + q0_v**2 * sig4 + q0_v**4))
diff_F4_lean = poly_to_lean(q0_v**5 * qb_v**3 - (sig4**2 + q0_v**2 * sig4 + q0_v**4))

# Patch exact F2 and F4 expansions into LEAN_CODE cleanly
old_f2 = """      have hexp : (3 + t + 2 + d) ^ 7 * (3 + t) =
          ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) ^ 2 +
          (3 + t + 2 + d) ^ 2 * ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) +
          (3 + t + 2 + d) ^ 4 +
          (216144 + 720601 * t + 1068516 * t ^ 2 + 920046 * t ^ 3 + 505509 * t ^ 4 +
           180693 * t ^ 5 + 41236 * t ^ 6 + 5511 * t ^ 7 + 390 * t ^ 8 + 12 * t ^ 9 +
           d * (327027 + 914543 * t + 1140434 * t ^ 2 + 819937 * t ^ 3 + 373884 * t ^ 4 +
                111149 * t ^ 5 + 21070 * t ^ 6 + 2317 * t ^ 7 + 112 * t ^ 8) +
           d ^ 2 * (196128 + 471209 * t + 503049 * t ^ 2 + 306753 * t ^ 3 + 116859 * t ^ 4 +
                    27789 * t ^ 5 + 3885 * t ^ 6 + 252 * t ^ 7) +
           d ^ 3 * (65505 + 135370 * t + 123015 * t ^ 2 + 62260 * t ^ 3 + 18825 * t ^ 4 +
                    3290 * t ^ 5 + 280 * t ^ 6) +
           d ^ 4 * (13112 + 23540 * t + 18050 * t ^ 2 + 7395 * t ^ 3 + 1675 * t ^ 4 + 175 * t ^ 5) +
           d ^ 5 * (1575 + 2415 * t + 1470 * t ^ 2 + 420 * t ^ 3 + 63 * t ^ 4) +
           d ^ 6 * (105 + 126 * t + 56 * t ^ 2 + 14 * t ^ 3) +
           d ^ 7 * (3 + t)) := by
        ring
      omega"""

new_f2 = f"""      have hexp : (3 + t + 2 + d) ^ 7 * (3 + t) =
          ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) ^ 2 +
          (3 + t + 2 + d) ^ 2 * ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) +
          (3 + t + 2 + d) ^ 4 +
          ({diff_F2_lean}) := by
        ring
      omega"""

old_f4 = """      -- Prove directly via (t+5)^5*(t+3)^3 - ... > 0 using ring on exact diff? Wait: check exact coeffs!
      nlinarith [sq_nonneg t, sq_nonneg d, pow_nonneg (Nat.zero_le t) 3, pow_nonneg (Nat.zero_le t) 4]"""

new_f4 = f"""      have hexp : (3 + t + 2 + d) ^ 5 * (3 + t) ^ 3 =
          ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) ^ 2 +
          (3 + t + 2 + d) ^ 2 * ((3 + t) ^ 4 + (3 + t) ^ 3 + (3 + t) ^ 2 + (3 + t) + 1) +
          (3 + t + 2 + d) ^ 4 +
          ({diff_F4_lean}) := by
        ring
      omega"""

assert old_f2 in LEAN_CODE and old_f4 in LEAN_CODE
LEAN_CODE = LEAN_CODE.replace(old_f2, new_f2).replace(old_f4, new_f4)

t0 = time.monotonic()
proc = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=LEAN_CODE,
    text=True,
    capture_output=True,
)
dt = time.monotonic() - t0
print(f"Exit code: {proc.returncode} ({dt:.2f}s)")
if proc.stdout:
    print("STDOUT:\n" + proc.stdout)
if proc.stderr:
    print("STDERR:\n" + proc.stderr)
sys.exit(proc.returncode)
