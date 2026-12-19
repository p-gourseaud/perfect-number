#!/usr/bin/env python3
"""
Sprint 51 (Cycle 77) — Track B Read-Only Lean 4 Probe 1 (7 NEW Pure-N Breakthrough Theorems + Descartes Filter)
via `lake env lean -DwarningAsError=true --stdin`.

Verifies 8 theorems directly in the Lean v4.37.0 kernel (0 sorry, 0 warning, 0 instance, pure axioms):
  P1. `sector2_v1_eb1_ab1_composite_two_e0_add_one_impossible_pure_nat`
      (EVERY composite 2*e0+1 = r*t with 3 <= r, 3 <= t is IMPOSSIBLE pure N in Sector 2 (v=1, eb=1, ab=1)!)
  P2. `sector2_v1_eb1_ab1_q0_not_dvd_p_add_one_pure_nat`
      (q0 nmid (p+1), Nat.gcd (q0^(2*e0+1)) ((q0-1)*g - 1) = 1 for ALL e0, gb, g3; and gb=g3=1 => s = 1!)
  P3. `sector2_v1_eb1_ab1_mod4_parity_pure_nat`
      (q0 % 4 = 3 => u % 2 = a0 % 2; q0 % 4 = 1 => q_b % 4 != q3 % 4!)
  P4. `odd_e0_even_e2_a2_zero_even_g_impossible_pure_nat`
      (TOTAL ANNIHILATION of (P2a): ANY odd e0, ANY even e2, a2=0, a0=b0=1, g1 & g2 even -> False in pure N!)
  P5. `e0_three_e2_two_a2_one_mod4_kills_pure_nat`
      (In e0=3, e2=2, a2=1: (b1%2=0 ∧ g1%2=0 ∧ g2%2=0 -> False) ∧ (b1%2=1 ∧ g1%2=1 ∧ g2%2=0 -> False)!)
  P6. `e0_three_e2_one_case3B_q1_eq_three_and_mod3_pure_nat`
      (In e0=3, e2=1, Case 3B (a2 in {0,1}): q1=3 => b1=1 ∧ g1=0 ∧ g2=0; q1!=3 ∧ 1<=b1 => mod-3 kills!)
  P7. `e0_two_e2_one_case2B_q1_eq_three_forces_g1_pure_nat`
      (In e0=2, e2=1, Case 2B, q1=3: forces b1=1 ∧ g1=0 ∧ g2=0!)
  P8. `descartesSpoof_and_t30_filter`
      (O(1) pure-N anti-spoof filter + witnesses.)

STRICT ISOLATION: Zero `.lean` files modified, zero `lake build` invoked.
"""

import subprocess
import sys
import time

LEAN_CODE = r"""
module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

public section

namespace Strategy.Proofs

/-! ### Auxiliaires privés (`_t51p`) -/

private theorem sigma_prime_pow_mod4_t51p {q m : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1) :
    (σ 1 (q ^ (2 * m)) : ZMod 4) = if m % 2 = 0 then 1 else (q : ZMod 4) + 2 := by
  rw [sigma_one_prime_pow hq]
  have hqsq : (q : ZMod 4) ^ 2 = 1 := by
    have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · have : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; norm_num
      rw [this]; decide
    · have : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h3]; norm_num
      rw [this]; decide
  have hind : ∀ k : ℕ, ((∑ i ∈ Finset.range (2 * k + 1), q ^ i : ℕ) : ZMod 4) =
      if k % 2 = 0 then 1 else (q : ZMod 4) + 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast at ih ⊢
      rw [ih]
      have hev : (q : ZMod 4) ^ (2 * k + 2) = 1 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, hqsq, one_pow]
      have hodd_p : (q : ZMod 4) ^ (2 * k + 1) = (q : ZMod 4) := by
        rw [pow_succ, pow_mul, hqsq, one_pow, one_mul]
      rw [hodd_p, hev]
      split_ifs with h1 h2 h3
      · omega
      · ring
      · have h2q : (q : ZMod 4) + (q : ZMod 4) + 2 = 0 := by
          have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
          rcases hmod with h1' | h3'
          · have : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1']; norm_num
            rw [this]; decide
          · have : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h3']; norm_num
            rw [this]; decide
        linear_combination h2q
      · omega
  exact hind m

private theorem not_nine_dvd_phi3_t51p (x : ℕ) : ¬ (9 ∣ x ^ 2 + x + 1) := by
  intro h9
  have hmod : (x ^ 2 + x + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
  have hred : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + (x % 9) + 1) % 9 := by
    simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hred] at hmod
  have hx9 : x % 9 < 9 := Nat.mod_lt x (by decide)
  interval_cases (x % 9) <;> norm_num at hmod

private theorem prime_mod_three_eq_one_of_dvd_phi3_t51p {r x : ℕ}
    (hr : r.Prime) (hr3 : r ≠ 3) (hr_odd : r % 2 = 1) (hdvd : r ∣ x ^ 2 + x + 1) :
    r % 3 = 1 := by
  have hr_ne0 : r % 3 ≠ 0 := by
    intro h0
    have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
    exact hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h3r).symm
  by_contra hne1
  have hr2 : r % 3 = 2 := by omega
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hr.two_le; omega)
  have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
  have hx3_ge : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x hx1
  have h3x : r ∣ x ^ 3 - 1 := by
    have hid : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by zify [hx3_ge, hx1]; ring
    rw [hid]; exact dvd_mul_of_dvd_right hdvd _
  have hr_ndvd_x : ¬ (r ∣ x) := by
    intro hdiv
    have h1 : r ∣ x * (x + 1) := dvd_mul_of_dvd_left hdiv _
    have h2 : r ∣ 1 := (Nat.dvd_add_right h1).mp (by simpa only [sq, mul_add, mul_one] using hdvd)
    exact absurd (Nat.le_of_dvd (by decide) h2) (by have := hr.two_le; omega)
  have hcop : Nat.Coprime x r := (hr.coprime_iff_not_dvd.mpr hr_ndvd_x).symm
  have hflt : x ^ (r - 1) ≡ 1 [MOD r] := by
    simpa only [Nat.totient_prime hr] using Nat.ModEq.pow_totient hcop
  have hx3 : x ^ 3 ≡ 1 [MOD r] := ((Nat.modEq_iff_dvd' hx3_ge).mpr h3x).symm
  have hr_split : r - 1 = 3 * ((r - 1) / 3) + 1 := by have := hr.two_le; omega
  have hx_mod1 : x ≡ 1 [MOD r] := by
    have h1 : x ^ (r - 1) ≡ x [MOD r] := by
      rw [hr_split, pow_add, pow_mul, pow_one]
      have hpow : (x ^ 3) ^ ((r - 1) / 3) ≡ 1 [MOD r] := by
        simpa only [one_pow] using hx3.pow ((r - 1) / 3)
      simpa only [one_mul] using hpow.mul_right x
    exact h1.symm.trans hflt
  have hphi_mod : x ^ 2 + x + 1 ≡ 3 [MOD r] := by
    have hsq := hx_mod1.pow 2
    simpa only [one_pow] using (hsq.add hx_mod1).add_right 1
  have hr_dvd_3 : r ∣ 3 := by
    have h0 : x ^ 2 + x + 1 ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr hdvd
    exact Nat.modEq_zero_iff_dvd.mp (hphi_mod.symm.trans h0)
  exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hr_dvd_3)

private theorem geom_sum_mod_base_t51p (q k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range k, q ^ i) % q = 1 % q := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', ← Finset.mul_sum, Nat.mul_add_mod]

private theorem geom_sum_bounds_t51p {x k : ℕ} (hx : 3 ≤ x) (hk : 2 ≤ k) :
    x ^ (k - 1) < ∑ i ∈ Finset.range k, x ^ i ∧
    ∑ i ∈ Finset.range k, x ^ i < 2 * x ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hgt : x ^ m < ∑ i ∈ Finset.range (m + 1), x ^ i := by
    rw [Finset.sum_range_succ]
    have hs : 0 < ∑ i ∈ Finset.range m, x ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos (by omega) i) ⟨0, Finset.mem_range.mpr hm1⟩
    omega
  have hgeom : (x - 1) * (∑ i ∈ Finset.range (m + 1), x ^ i) + 1 = x ^ (m + 1) := by
    have hmul : ∀ n : ℕ, (x - 1) * (∑ i ∈ Finset.range n, x ^ i) + 1 = x ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hstep : (x - 1) * x ^ n + x ^ n = x ^ (n + 1) := by
          have : (x - 1) * x ^ n + 1 * x ^ n = ((x - 1) + 1) * x ^ n := (add_mul _ _ _).symm
          rw [one_mul, Nat.sub_add_cancel (by omega)] at this
          simpa only [pow_succ'] using this
        omega
    exact hmul (m + 1)
  have hlt : ∑ i ∈ Finset.range (m + 1), x ^ i < 2 * x ^ m := by
    have hmul_lt : (x - 1) * (∑ i ∈ Finset.range (m + 1), x ^ i) < (x - 1) * (2 * x ^ m) := by
      have h1 : x ^ (m + 1) = x * x ^ m := pow_succ' x m
      have h2 : x ≤ 2 * (x - 1) := by omega
      have h3 : x * x ^ m ≤ 2 * (x - 1) * x ^ m := Nat.mul_le_mul_right _ h2
      have h4 : (x - 1) * (2 * x ^ m) = 2 * (x - 1) * x ^ m := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  simpa only [Nat.add_sub_cancel] using And.intro hgt hlt

private theorem geom_sum_factor_t51p {q r t : ℕ} (hq : q.Prime) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    σ 1 (q ^ (r * t - 1)) =
      (∑ i ∈ Finset.range r, q ^ i) * (∑ j ∈ Finset.range t, (q ^ r) ^ j) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hrt : 1 ≤ r * t := Nat.mul_pos hr ht
  have hL : (q - 1) * σ 1 (q ^ (r * t - 1)) + 1 = q ^ (r * t) := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hq (r * t - 1)
    rw [Nat.sub_add_cancel hrt] at h1
    omega
  have hA : (q - 1) * (∑ i ∈ Finset.range r, q ^ i) + 1 = q ^ r := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hq (r - 1)
    rw [Nat.sub_add_cancel hr, sigma_one_prime_pow hq, Nat.sub_add_cancel hr] at h1
    omega
  have hB : (q ^ r - 1) * (∑ j ∈ Finset.range t, (q ^ r) ^ j) + 1 = (q ^ r) ^ t := by
    have hqr1 : 1 ≤ q ^ r := Nat.one_le_pow r q hq.pos
    have hmul : ∀ n : ℕ, (q ^ r - 1) * (∑ j ∈ Finset.range n, (q ^ r) ^ j) + 1 = (q ^ r) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hstep : (q ^ r - 1) * (q ^ r) ^ n + (q ^ r) ^ n = (q ^ r) ^ (n + 1) := by
          have : (q ^ r - 1) * (q ^ r) ^ n + 1 * (q ^ r) ^ n =
              ((q ^ r - 1) + 1) * (q ^ r) ^ n := (add_mul _ _ _).symm
          rw [one_mul, Nat.sub_add_cancel hqr1] at this
          simpa only [pow_succ'] using this
        omega
    exact hmul t
  have hqr_sub : (q - 1) * (∑ i ∈ Finset.range r, q ^ i) = q ^ r - 1 := by omega
  have hR : (q - 1) * ((∑ i ∈ Finset.range r, q ^ i) * (∑ j ∈ Finset.range t, (q ^ r) ^ j)) + 1 =
      q ^ (r * t) := by
    rw [← mul_assoc, hqr_sub, hB, ← pow_mul]
  have heq : (q - 1) * σ 1 (q ^ (r * t - 1)) =
      (q - 1) * ((∑ i ∈ Finset.range r, q ^ i) * (∑ j ∈ Finset.range t, (q ^ r) ^ j)) := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) heq

/-! ### Thm P1 (E1 — NUCLEAR) : Secteur 2 `(v = 1, eb = 1, ab = 1)` ⇒ `2 * e₀ + 1` COMPOSÉ IMPOSSIBLE EN PUR `ℕ` ! -/

theorem sector2_v1_eb1_ab1_composite_two_e0_add_one_impossible_pure_nat
    {q₀ q_b q₃ p u a₀ e₀ gb g₃ r t : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime) (hp : p.Prime)
    (hq₀_odd : q₀ % 2 = 1) (hqb_lt : q_b < q₃) (hq₀_ne : q₀ ≠ q_b)
    (hu : 1 ≤ u) (hgb : gb ≤ 1) (hg₃ : g₃ ≤ 1)
    (hr : 3 ≤ r) (ht : 3 ≤ t) (hrt : 2 * e₀ + 1 = r * t)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b)
    (hσ0 : p * (q_b ^ gb * q₃ ^ g₃) = σ 1 (q₀ ^ (2 * e₀))) : False := by
  -- 1. Ordre forcé : u < a₀ (donc 2 ≤ a₀), q₀ ≠ 3, q₀ ≥ 7, q₀ < q_b < q₃ (donc q_b ≥ 8, q₃ ≥ 9)
  have hu_lt_a0 : u < a₀ := by
    have hlt1 : q₀ ^ u * q₃ < q₀ ^ a₀ * q₃ := by
      have h1 : q_b ^ 2 + q_b + 1 < q₃ ^ 2 + q₃ + 1 := by nlinarith
      have h2 : q₀ ^ a₀ * q_b < q₀ ^ a₀ * q₃ :=
        Nat.mul_lt_mul_of_pos_left hqb_lt (pow_pos hq₀.pos a₀)
      omega
    have hpow : q₀ ^ u < q₀ ^ a₀ := Nat.lt_of_mul_lt_mul_right hlt1
    by_contra hge
    exact absurd hpow (not_lt_of_ge (Nat.pow_le_pow_right hq₀.pos (by omega)))
  have ha0_ge2 : 2 ≤ a₀ := by omega
  have hq0_sq_dvd : q₀ ^ 2 ∣ q₃ ^ 2 + q₃ + 1 := by
    rw [hσ3]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow q₀ ha0_ge2) q_b
  have hq0_ne3 : q₀ ≠ 3 := by
    rintro rfl
    exact not_nine_dvd_phi3_t51p q₃ (by simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using hq0_sq_dvd)
  have hq0_dvd_phi3 : q₀ ∣ q₃ ^ 2 + q₃ + 1 := dvd_trans (dvd_pow_self q₀ (by decide)) hq0_sq_dvd
  have hq0_mod3 : q₀ % 3 = 1 := prime_mod_three_eq_one_of_dvd_phi3_t51p hq₀ hq0_ne3 hq₀_odd hq0_dvd_phi3
  have hq0_ge7 : 7 ≤ q₀ := by
    have := hq₀.two_le
    by_contra hlt
    have : q₀ = 4 := by omega
    subst this; exact absurd hq₀ (by decide)
  have hq0_lt_qb : q₀ < q_b := by
    by_contra hge
    have hlt : q_b < q₀ := lt_of_le_of_ne (not_lt.mp hge) hq₀_ne.symm
    have hq0u : q₀ ≤ q₀ ^ u := Nat.le_self_pow (by omega) q₀
    have hmul : q₀ * q₃ ≤ q₀ ^ u * q₃ := Nat.mul_le_mul_right q₃ hq0u
    nlinarith
  have hqb_ge8 : 8 ≤ q_b := by omega
  have hq3_ge9 : 9 ≤ q₃ := by omega
  -- 2. q_b ≢ 1 [q₀] et q₃ ≢ 1 [q₀]
  have hqb_mod_ne1 : q_b % q₀ ≠ 1 := by
    intro h1
    have hq0_dvd_b : q₀ ∣ q_b ^ 2 + q_b + 1 := by
      rw [hσb]; exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) q₃
    have hmod : (q_b ^ 2 + q_b + 1) % q₀ = 0 := Nat.mod_eq_zero_of_dvd hq0_dvd_b
    have hred : (q_b ^ 2 + q_b + 1) % q₀ = ((q_b % q₀) ^ 2 + (q_b % q₀) + 1) % q₀ := by
      simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [hred, h1] at hmod
    have h3 : (1 ^ 2 + 1 + 1) % q₀ = 3 := Nat.mod_eq_of_lt (by omega)
    omega
  have hq3_mod_ne1 : q₃ % q₀ ≠ 1 := by
    intro h1
    have hmod : (q₃ ^ 2 + q₃ + 1) % q₀ = 0 := Nat.mod_eq_zero_of_dvd hq0_dvd_phi3
    have hred : (q₃ ^ 2 + q₃ + 1) % q₀ = ((q₃ % q₀) ^ 2 + (q₃ % q₀) + 1) % q₀ := by
      simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [hred, h1] at hmod
    have h3 : (1 ^ 2 + 1 + 1) % q₀ = 3 := Nat.mod_eq_of_lt (by omega)
    omega
  -- 3. Factorisation A * B = p * q_b^gb * q₃^g₃ avec A ≡ B ≡ 1 [q₀] et A, B > 1
  set A : ℕ := ∑ i ∈ Finset.range r, q₀ ^ i
  set B : ℕ := ∑ j ∈ Finset.range t, (q₀ ^ r) ^ j
  have hAB : A * B = p * (q_b ^ gb * q₃ ^ g₃) := by
    have hfac := geom_sum_factor_t51p hq₀ (by omega : 1 ≤ r) (by omega : 1 ≤ t)
    rw [← hrt, Nat.add_sub_cancel] at hfac
    exact hfac.symm.trans hσ0.symm
  have hA_bds := geom_sum_bounds_t51p (x := q₀) (k := r) (by omega) (by omega)
  have hB_bds := geom_sum_bounds_t51p (x := q₀ ^ r) (k := t)
    (le_trans (by omega : 3 ≤ q₀) (Nat.le_self_pow (by omega) q₀)) (by omega)
  have hA_gt1 : 1 < A := lt_of_le_of_lt (Nat.one_le_pow _ _ hq₀.pos) hA_bds.1
  have hB_gt1 : 1 < B := lt_of_le_of_lt (Nat.one_le_pow _ _ (pow_pos hq₀.pos r)) hB_bds.1
  have hA_mod : A % q₀ = 1 := by
    rw [geom_sum_mod_base_t51p q₀ r (by omega), Nat.mod_eq_of_lt (by omega)]
  have hB_mod : B % q₀ = 1 := by
    have h1 : B % (q₀ ^ r) = 1 % (q₀ ^ r) := geom_sum_mod_base_t51p (q₀ ^ r) t (by omega)
    have hqr_gt1 : 1 < q₀ ^ r := lt_of_lt_of_le (by omega : 1 < q₀) (Nat.le_self_pow (by omega) q₀)
    rw [Nat.mod_eq_of_lt hqr_gt1] at h1
    have hq0_dvd : q₀ ∣ q₀ ^ r := dvd_pow_self q₀ (by omega)
    have h2 : B % q₀ = (B % (q₀ ^ r)) % q₀ := (Nat.mod_mod_of_dvd B hq0_dvd).symm
    rw [h2, h1, Nat.mod_eq_of_lt (by omega)]
  -- Helper : tout diviseur X > 1 de q_b * q₃ vérifiant X % q₀ = 1 vaut q_b * q₃ !
  have hdiv_eq : ∀ X : ℕ, 1 < X → X ∣ q_b * q₃ → X % q₀ = 1 → X = q_b * q₃ := by
    intro X hX1 hXdvd hXmod
    have hX_ne_qb : X ≠ q_b := fun h ↦ hqb_mod_ne1 (h ▸ hXmod)
    have hX_ne_q3 : X ≠ q₃ := fun h ↦ hq3_mod_ne1 (h ▸ hXmod)
    by_cases hqbX : q_b ∣ X
    · obtain ⟨k, rfl⟩ := hqbX
      have hk_dvd : k ∣ q₃ := by
        obtain ⟨c, hc⟩ := hXdvd
        have h1 : q_b * (k * c) = q_b * q₃ := by linarith [mul_assoc q_b k c]
        exact ⟨c, (Nat.eq_of_mul_eq_mul_left hqb.pos h1).symm⟩
      rcases (Nat.dvd_prime hq₃).mp hk_dvd with rfl | rfl
      · exfalso; exact hX_ne_qb (mul_one q_b)
      · rfl
    · have hcop : Nat.Coprime X q_b := (hqb.coprime_iff_not_dvd.mpr hqbX).symm
      have hX_dvd_q3 : X ∣ q₃ := hcop.dvd_of_dvd_mul_left hXdvd
      rcases (Nat.dvd_prime hq₃).mp hX_dvd_q3 with rfl | rfl
      · omega
      · exfalso; exact hX_ne_q3 rfl
  have hgb_dvd : q_b ^ gb * q₃ ^ g₃ ∣ q_b * q₃ := by
    have h1 : q_b ^ gb ∣ q_b := by
      interval_cases gb
      · simp
      · simp
    have h2 : q₃ ^ g₃ ∣ q₃ := by
      interval_cases g₃
      · simp
      · simp
    exact mul_dvd_mul h1 h2
  -- Soit A = q_b * q₃, soit B = q_b * q₃ ⇒ ∃ M, q₀^M < q_b * q₃ < 2 * q₀^M !
  have hex_M : ∃ M : ℕ, q₀ ^ M < q_b * q₃ ∧ q_b * q₃ < 2 * q₀ ^ M := by
    by_cases hpA : p ∣ A
    · obtain ⟨A', hA'⟩ := hpA
      have hB_dvd : B ∣ q_b * q₃ := by
        have h1 : p * (A' * B) = p * (q_b ^ gb * q₃ ^ g₃) := by
          rw [← mul_assoc, ← hA']; exact hAB
        have h2 : A' * B = q_b ^ gb * q₃ ^ g₃ := Nat.eq_of_mul_eq_mul_left hp.pos h1
        exact dvd_trans ⟨A', by rw [← h2, mul_comm]⟩ hgb_dvd
      have hBeq : B = q_b * q₃ := hdiv_eq B hB_gt1 hB_dvd hB_mod
      refine ⟨r * (t - 1), ?_, ?_⟩
      · rw [pow_mul, ← hBeq]; exact hB_bds.1
      · rw [pow_mul, ← hBeq]; exact hB_bds.2
    · have hcop : Nat.Coprime A p := (hp.coprime_iff_not_dvd.mpr hpA).symm
      have hA_dvd : A ∣ q_b * q₃ := by
        have h1 : A ∣ p * (q_b ^ gb * q₃ ^ g₃) := ⟨B, hAB.symm⟩
        exact dvd_trans (hcop.dvd_of_dvd_mul_left h1) hgb_dvd
      have hAeq : A = q_b * q₃ := hdiv_eq A hA_gt1 hA_dvd hA_mod
      exact ⟨r - 1, hAeq ▸ hA_bds.1, hAeq ▸ hA_bds.2⟩
  -- 4. Sandwich strict : q₀^M < q_b * q₃ < q₀^(u + a₀) < 2 * q_b * q₃ < 4 * q₀^M < q₀^(M + 1) ⇒ False !
  obtain ⟨M, hM_lt, hM_gt⟩ := hex_M
  have hprod : (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) = q₀ ^ (u + a₀) * (q_b * q₃) := by
    rw [hσb, hσ3, pow_add]; ring
  have hlow : q_b * q₃ < q₀ ^ (u + a₀) := by
    have h1 : (q_b * q₃) * (q_b * q₃) < q₀ ^ (u + a₀) * (q_b * q₃) := by
      have hb : q_b ^ 2 < q_b ^ 2 + q_b + 1 := by omega
      have h3 : q₃ ^ 2 < q₃ ^ 2 + q₃ + 1 := by omega
      have hmul : q_b ^ 2 * q₃ ^ 2 < (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) :=
        Nat.mul_lt_mul'' hb h3
      have hsq : (q_b * q₃) * (q_b * q₃) = q_b ^ 2 * q₃ ^ 2 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hhigh : q₀ ^ (u + a₀) < 2 * (q_b * q₃) := by
    have h1 : 2 * (q_b ^ 2 + q_b + 1) < 3 * q_b ^ 2 := by nlinarith
    have h2 : 3 * (q₃ ^ 2 + q₃ + 1) < 4 * q₃ ^ 2 := by nlinarith
    have hmul : (2 * (q_b ^ 2 + q_b + 1)) * (3 * (q₃ ^ 2 + q₃ + 1)) < (3 * q_b ^ 2) * (4 * q₃ ^ 2) :=
      Nat.mul_lt_mul'' h1 h2
    have hL : (2 * (q_b ^ 2 + q_b + 1)) * (3 * (q₃ ^ 2 + q₃ + 1)) =
        6 * ((q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1)) := by ring
    have hR : (3 * q_b ^ 2) * (4 * q₃ ^ 2) = 6 * (2 * (q_b * q₃) * (q_b * q₃)) := by ring
    have h4 : (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) < 2 * (q_b * q₃) * (q_b * q₃) := by
      rw [hL, hR] at hmul; exact Nat.lt_of_mul_lt_mul_left hmul
    rw [hprod] at h4
    exact Nat.lt_of_mul_lt_mul_right h4
  have hM_lt_ua : q₀ ^ M < q₀ ^ (u + a₀) := lt_trans hM_lt hlow
  have hua_lt_Ms : q₀ ^ (u + a₀) < q₀ ^ (M + 1) := by
    have h1 : 4 * q₀ ^ M < q₀ ^ (M + 1) := by
      rw [pow_succ']
      have hpos : 0 < q₀ ^ M := pow_pos hq₀.pos M
      nlinarith
    omega
  have h1 : M < u + a₀ := by
    by_contra hge; exact absurd hM_lt_ua (not_lt_of_ge (Nat.pow_le_pow_right hq₀.pos (by omega)))
  have h2 : u + a₀ < M + 1 := by
    by_contra hge; exact absurd hua_lt_Ms (not_lt_of_ge (Nat.pow_le_pow_right hq₀.pos (by omega)))
  omega

/-! ### Thm P2 (E2a — NUCLEAR) : Secteur 2 `(v = 1, eb = 1, ab = 1)` ⇒ `q₀ ∤ p + 1` & `G = 1` TOUJOURS ! -/

theorem sector2_v1_eb1_ab1_q0_not_dvd_p_add_one_pure_nat
    {q₀ q_b q₃ p u a₀ e₀ gb g₃ : ℕ}
    (hq₀ : q₀.Prime) (hq₀_odd : q₀ % 2 = 1) (hq₀3 : 3 ≤ q₀)
    (hu : 1 ≤ u) (ha₀ : 1 ≤ a₀) (hqb_pos : 1 ≤ q_b) (hq3_pos : 1 ≤ q₃)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b)
    (hσ0 : p * (q_b ^ gb * q₃ ^ g₃) = σ 1 (q₀ ^ (2 * e₀))) :
    ¬ (q₀ ∣ p + 1) ∧
    Nat.gcd (q₀ ^ (2 * e₀ + 1)) ((q₀ - 1) * (q_b ^ gb * q₃ ^ g₃) - 1) = 1 := by
  set g : ℕ := q_b ^ gb * q₃ ^ g₃
  have hg_pos : 1 ≤ g := Nat.mul_pos (pow_pos (by omega) gb) (pow_pos (by omega) g₃)
  have hqb3 : q_b ^ 3 ≡ 1 [MOD q₀] := by
    have hq0_dvd : q₀ ∣ q_b ^ 2 + q_b + 1 := by
      rw [hσb]; exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) q₃
    have h1 : 1 ≤ q_b ^ 3 := Nat.one_le_pow 3 q_b hqb_pos
    have hid : q_b ^ 3 - 1 = (q_b - 1) * (q_b ^ 2 + q_b + 1) := by zify [h1, hqb_pos]; ring
    have hd : q₀ ∣ q_b ^ 3 - 1 := by rw [hid]; exact dvd_mul_of_dvd_right hq0_dvd _
    exact ((Nat.modEq_iff_dvd' h1).mpr hd).symm
  have hq33 : q₃ ^ 3 ≡ 1 [MOD q₀] := by
    have hq0_dvd : q₀ ∣ q₃ ^ 2 + q₃ + 1 := by
      rw [hσ3]; exact dvd_mul_of_dvd_left (dvd_pow_self q₀ (by omega)) q_b
    have h1 : 1 ≤ q₃ ^ 3 := Nat.one_le_pow 3 q₃ hq3_pos
    have hid : q₃ ^ 3 - 1 = (q₃ - 1) * (q₃ ^ 2 + q₃ + 1) := by zify [h1, hq3_pos]; ring
    have hd : q₀ ∣ q₃ ^ 3 - 1 := by rw [hid]; exact dvd_mul_of_dvd_right hq0_dvd _
    exact ((Nat.modEq_iff_dvd' h1).mpr hd).symm
  have hg3 : g ^ 3 ≡ 1 [MOD q₀] := by
    have hg3_eq : g ^ 3 = (q_b ^ 3) ^ gb * (q₃ ^ 3) ^ g₃ := by
      dsimp only [g]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm gb 3, mul_comm g₃ 3, pow_mul, pow_mul]
    rw [hg3_eq]
    have h1 := hqb3.pow gb
    have h2 := hq33.pow g₃
    simpa only [one_pow, one_mul] using h1.mul h2
  have hnot_g_add1 : ¬ (q₀ ∣ g + 1) := by
    intro hd
    have hcub : g ^ 3 + 1 = (g + 1) * (g ^ 2 - g + 1) := by
      have hg2 : g ≤ g ^ 2 := by nlinarith
      zify [hg2]; ring
    have hd3 : q₀ ∣ g ^ 3 + 1 := by rw [hcub]; exact dvd_mul_of_dvd_left hd _
    have hmod0 : (g ^ 3 + 1) % q₀ = 0 := Nat.mod_eq_zero_of_dvd hd3
    have hmod2 : (g ^ 3 + 1) % q₀ = 2 % q₀ := by
      have h := hg3.add_right 1
      simpa only [Nat.ModEq] using h
    rw [hmod2, Nat.mod_eq_of_lt (by omega : 2 < q₀)] at hmod0
    omega
  have hndvd_p1 : ¬ (q₀ ∣ p + 1) := by
    intro hp1
    have hpg : (p * g) % q₀ = 1 := by
      rw [hσ0, sigma_one_prime_pow hq₀, geom_sum_mod_base_t51p q₀ (2 * e₀ + 1) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hsum : (p + 1) * g = p * g + g := by ring
    have hd1 : q₀ ∣ p * g + g := by rw [← hsum]; exact dvd_mul_of_dvd_left hp1 g
    have hmod0 : (p * g + g) % q₀ = 0 := Nat.mod_eq_zero_of_dvd hd1
    have hmod_g : (g + 1) % q₀ = 0 := by
      have h1 : (p * g + g) % q₀ = ((p * g) % q₀ + g % q₀) % q₀ := Nat.add_mod _ _ _
      rw [h1, hpg] at hmod0
      have h2 : (g + 1) % q₀ = (1 + g % q₀) % q₀ := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q₀), add_comm]
      rw [h2]; exact hmod0
    exact hnot_g_add1 (Nat.dvd_of_mod_eq_zero hmod_g)
  have hgcd : Nat.gcd (q₀ ^ (2 * e₀ + 1)) ((q₀ - 1) * g - 1) = 1 := by
    have hndvd_B : ¬ (q₀ ∣ (q₀ - 1) * g - 1) := by
      intro hd
      have hle : g + 1 ≤ q₀ * g := by nlinarith
      have hid : ((q₀ - 1) * g - 1) + (g + 1) = q₀ * g := by
        have h1 : 1 ≤ (q₀ - 1) * g := Nat.mul_pos (by omega) hg_pos
        zify [h1, (by omega : 1 ≤ q₀)]; ring
      have hd_g1 : q₀ ∣ g + 1 := (Nat.dvd_add_right hd).mp (by rw [hid]; exact dvd_mul_right q₀ g)
      exact hnot_g_add1 hd_g1
    have hcop : Nat.Coprime q₀ ((q₀ - 1) * g - 1) := hq₀.coprime_iff_not_dvd.mpr hndvd_B
    exact hcop.pow_left (2 * e₀ + 1)
  exact ⟨hndvd_p1, hgcd⟩

/-! ### Thm P3 (E2b) : Parité mod `4` sur Secteur 2 `(v = 1, eb = 1, ab = 1)` -/

theorem sector2_v1_eb1_ab1_mod4_parity_pure_nat
    {q₀ q_b q₃ u a₀ : ℕ}
    (hq₀_odd : q₀ % 2 = 1) (hqb_odd : q_b % 2 = 1) (hq3_odd : q₃ % 2 = 1)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b) :
    (q₀ % 4 = 3 → u % 2 = a₀ % 2) ∧ (q₀ % 4 = 1 → q_b % 4 ≠ q₃ % 4) := by
  have hpow4 : ∀ q k : ℕ, q % 2 = 1 → (q ^ k) % 4 = if k % 2 = 0 then 1 else q % 4 := by
    intro q k hqo
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      split_ifs with h1 h2
      · omega
      · omega
      · rcases hq4 with h | h <;> simp [h]
      · omega
  have hphi4 : ∀ q : ℕ, q % 2 = 1 → (q ^ 2 + q + 1) % 4 = (q + 2) % 4 := by
    intro q hqo
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    have hred : (q ^ 2 + q + 1) % 4 = ((q % 4) ^ 2 + (q % 4) + 1) % 4 := by
      simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [hred, Nat.add_mod q 2 4]
    rcases hq4 with h | h <;> rw [h] <;> decide
  have h1 : (q_b + 2) % 4 = ((q₀ ^ u) % 4 * (q₃ % 4)) % 4 := by
    rw [← hphi4 q_b hqb_odd, hσb, Nat.mul_mod]
  have h2 : (q₃ + 2) % 4 = ((q₀ ^ a₀) % 4 * (q_b % 4)) % 4 := by
    rw [← hphi4 q₃ hq3_odd, hσ3, Nat.mul_mod]
  rw [hpow4 q₀ u hq₀_odd] at h1
  rw [hpow4 q₀ a₀ hq₀_odd] at h2
  have hqb4 : q_b % 4 = 1 ∨ q_b % 4 = 3 := by omega
  have hq34 : q₃ % 4 = 1 ∨ q₃ % 4 = 3 := by omega
  constructor
  · intro hq03
    rw [hq03] at h1 h2
    split_ifs at h1 h2 <;> rcases hqb4 with hb | hb <;> rcases hq34 with h3 | h3 <;> omega
  · intro hq01
    rw [hq01] at h1 h2
    split_ifs at h1 h2 <;> rcases hqb4 with hb | hb <;> rcases hq34 with h3 | h3 <;> omega

/-! ### Thm P4 (E3a — ANNIHILATION TOTALE DE `(P2a)` !) : `e₀` impair, `e₂` pair, `a₂ = 0`, `g₁, g₂` pairs ⇒ `False` ! -/

theorem odd_e0_even_e2_a2_zero_even_g_impossible_pure_nat
    {q₁ q₂ q₀ p e₀ e₁ e₂ b₁ g₁ g₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1) (hq₀_odd : q₀ % 2 = 1)
    (hp_mod4 : p % 4 = 1)
    (he₀_odd : e₀ % 2 = 1) (he₂_even : e₂ % 2 = 0)
    (hg₁_even : g₁ % 2 = 0) (hg₂_even : g₂ % 2 = 0)
    (hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₀)
    (hσ2 : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀)
    (hσ0 : σ 1 (q₀ ^ (2 * e₀)) = p * (q₁ ^ g₁ * q₂ ^ g₂)) : False := by
  have hsq4 : ∀ q : ℕ, q % 2 = 1 → (q : ZMod 4) ^ 2 = 1 := by
    intro q hqo
    have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod with h | h
    · have : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h]; norm_num
      rw [this]; decide
    · have : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h]; norm_num
      rw [this]; decide
  have heven_pow : ∀ q k : ℕ, q % 2 = 1 → k % 2 = 0 → (q : ZMod 4) ^ k = 1 := by
    intro q k hqo hk
    rw [show k = 2 * (k / 2) by omega, pow_mul, hsq4 q hqo, one_pow]
  -- 1. σ(q₀^(2e₀)) ≡ q₀ + 2 [4] et RHS ≡ 1 [4] ⇒ q₀ ≡ 3 [4]
  have h0_mod : (q₀ : ZMod 4) + 2 = 1 := by
    have h := sigma_prime_pow_mod4_t51p hq₀ hq₀_odd (m := e₀)
    rw [hσ0] at h
    simp only [show e₀ % 2 ≠ 0 by omega, ↓reduceIte] at h
    have hpz : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hp_mod4]; norm_num
    push_cast at h
    rw [hpz, heven_pow q₁ g₁ hq₁_odd hg₁_even, heven_pow q₂ g₂ hq₂_odd hg₂_even,
      one_mul, one_mul] at h
    exact h.symm
  have hq0_z : (q₀ : ZMod 4) = 3 := by
    have hmod : q₀ % 4 = 1 ∨ q₀ % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · exfalso
      have : (q₀ : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; norm_num
      rw [this] at h0_mod; exact absurd h0_mod (by decide)
    · rw [← ZMod.natCast_mod, h3]; norm_num
  -- 2. σ(q₁^(2e₁)) = q₀ ≡ 3 [4] ⇒ e₁ impair ET q₁ + 2 = 3 ⇒ q₁ ≡ 1 [4] !
  have hq1_z : (q₁ : ZMod 4) = 1 := by
    have h := sigma_prime_pow_mod4_t51p hq₁ hq₁_odd (m := e₁)
    rw [hσ1, hq0_z] at h
    split_ifs at h with hev
    · exact absurd h (by decide)
    · have hmod : q₁ % 4 = 1 ∨ q₁ % 4 = 3 := by omega
      rcases hmod with h1 | h3
      · rw [← ZMod.natCast_mod, h1]; norm_num
      · exfalso
        have : (q₁ : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h3]; norm_num
        rw [this] at h; exact absurd h (by decide)
  -- 3. σ(q₂^(2e₂)) ≡ 1 [4] (car e₂ pair) mais q₁^b₁ * q₀ ≡ 1^b₁ * 3 = 3 [4] ⇒ CONTRADICTION !
  have h2 := sigma_prime_pow_mod4_t51p hq₂ hq₂_odd (m := e₂)
  rw [hσ2] at h2
  simp only [he₂_even, ↓reduceIte] at h2
  push_cast at h2
  rw [hq1_z, one_pow, one_mul, hq0_z] at h2
  exact absurd h2 (by decide)

/-! ### Thm P5 (E3b) : Deux kills mod `4` sur `e₀ = 3, e₂ = 2, a₂ = 1` -/

theorem e0_three_e2_two_a2_one_mod4_kills_pure_nat
    {q₁ q₂ q₀ p e₁ b₁ g₁ g₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1) (hq₀_odd : q₀ % 2 = 1)
    (hp_mod4 : p % 4 = 1)
    (hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₂ * q₀)
    (hσ2 : σ 1 (q₂ ^ 4) = q₁ ^ b₁ * q₀)
    (hσ0 : σ 1 (q₀ ^ 6) = p * (q₁ ^ g₁ * q₂ ^ g₂)) :
    (b₁ % 2 = 0 ∧ g₁ % 2 = 0 ∧ g₂ % 2 = 0 → False) ∧
    (b₁ % 2 = 1 ∧ g₁ % 2 = 1 ∧ g₂ % 2 = 0 → False) := by
  have hsq4 : ∀ q : ℕ, q % 2 = 1 → (q : ZMod 4) ^ 2 = 1 := by
    intro q hqo
    have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod with h | h
    · have : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h]; norm_num
      rw [this]; decide
    · have : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h]; norm_num
      rw [this]; decide
  have hev_p : ∀ q k : ℕ, q % 2 = 1 → k % 2 = 0 → (q : ZMod 4) ^ k = 1 := by
    intro q k hqo hk
    rw [show k = 2 * (k / 2) by omega, pow_mul, hsq4 q hqo, one_pow]
  have hod_p : ∀ q k : ℕ, q % 2 = 1 → k % 2 = 1 → (q : ZMod 4) ^ k = (q : ZMod 4) := by
    intro q k hqo hk
    rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, pow_mul, hsq4 q hqo, one_pow, one_mul]
  have hpz : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hp_mod4]; norm_num
  have hs0 : ((q₁ : ZMod 4) ^ g₁ * (q₂ : ZMod 4) ^ g₂) = (q₀ : ZMod 4) + 2 := by
    have h := sigma_prime_pow_mod4_t51p hq₀ hq₀_odd (m := 3)
    rw [show 2 * 3 = 6 by decide, hσ0] at h
    simp only [show (3 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte] at h
    push_cast at h
    rw [hpz, one_mul] at h
    exact h
  have hs2 : (q₁ : ZMod 4) ^ b₁ * (q₀ : ZMod 4) = 1 := by
    have h := sigma_prime_pow_mod4_t51p hq₂ hq₂_odd (m := 2)
    rw [show 2 * 2 = 4 by decide, hσ2] at h
    simp only [show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte] at h
    push_cast at h
    exact h
  have hs1 : (q₂ : ZMod 4) * (q₀ : ZMod 4) = if e₁ % 2 = 0 then 1 else (q₁ : ZMod 4) + 2 := by
    have h := sigma_prime_pow_mod4_t51p hq₁ hq₁_odd (m := e₁)
    rw [hσ1] at h
    push_cast at h
    exact h
  have hq0_4 : (q₀ : ZMod 4) = 1 ∨ (q₀ : ZMod 4) = 3 := by
    have hmod : q₀ % 4 = 1 ∨ q₀ % 4 = 3 := by omega
    rcases hmod with h | h
    · left; rw [← ZMod.natCast_mod, h]; norm_num
    · right; rw [← ZMod.natCast_mod, h]; norm_num
  have hq1_4 : (q₁ : ZMod 4) = 1 ∨ (q₁ : ZMod 4) = 3 := by
    have hmod : q₁ % 4 = 1 ∨ q₁ % 4 = 3 := by omega
    rcases hmod with h | h
    · left; rw [← ZMod.natCast_mod, h]; norm_num
    · right; rw [← ZMod.natCast_mod, h]; norm_num
  constructor
  · rintro ⟨hb0, hg10, hg20⟩
    rw [hev_p q₁ g₁ hq₁_odd hg10, hev_p q₂ g₂ hq₂_odd hg20, one_mul] at hs0
    rw [hev_p q₁ b₁ hq₁_odd hb0, one_mul] at hs2
    rw [hs2] at hs0
    exact absurd hs0 (by decide)
  · rintro ⟨hb1, hg11, hg20⟩
    rw [hod_p q₁ g₁ hq₁_odd hg11, hev_p q₂ g₂ hq₂_odd hg20, mul_one] at hs0
    rw [hod_p q₁ b₁ hq₁_odd hb1] at hs2
    rcases hq0_4 with h0 | h0 <;> rcases hq1_4 with h1 | h1
    · rw [h0, h1] at hs0; exact absurd hs0 (by decide)
    · rw [h0, h1] at hs2; exact absurd hs2 (by decide)
    · rw [h0, h1] at hs2; exact absurd hs2 (by decide)
    · rw [h0, h1] at hs0; exact absurd hs0 (by decide)

/-! ### Thm P6 (E3c) : `e₀ = 3, e₂ = 1, Case 3B` (`a₂ ∈ {0, 1}`) — Clôture `100 %` `q₁ = 3` (`g = 1` forcé) + mod `3` ! -/

theorem e0_three_e2_one_case3B_q1_eq_three_and_mod3_pure_nat
    {q₁ q₂ q₀ p e₁ b₁ a₂ g₁ g₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1) (hq₀_odd : q₀ % 2 = 1)
    (hq₁_lt_q₂ : q₁ < q₂) (hq₂_lt_q₀ : q₂ < q₀) (ha₂ : a₂ ≤ 1) (hb₁ : 1 ≤ b₁)
    (hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀)
    (hσ2 : q₂ ^ 2 + q₂ + 1 = q₁ ^ b₁ * q₀)
    (hσ0 : p * (q₁ ^ g₁ * q₂ ^ g₂) = σ 1 (q₀ ^ 6)) :
    (q₁ = 3 → b₁ = 1 ∧ g₁ = 0 ∧ g₂ = 0) ∧
    (q₁ ≠ 3 → (a₂ = 0 → e₁ % 3 = 0) ∧ (a₂ = 1 → e₁ % 3 ≠ 1)) := by
  have hq0_ne3 : q₀ ≠ 3 := by have := hq₁.two_le; omega
  have hq0_dvd_phi3 : q₀ ∣ q₂ ^ 2 + q₂ + 1 := by rw [hσ2]; exact dvd_mul_left _ _
  have hq0_mod3 : q₀ % 3 = 1 :=
    prime_mod_three_eq_one_of_dvd_phi3_t51p hq₀ hq0_ne3 hq₀_odd hq0_dvd_phi3
  have hσ0_mod3 : σ 1 (q₀ ^ 6) % 3 = 1 := by
    rw [sigma_one_prime_pow hq₀]
    have hpow : ∀ i : ℕ, (q₀ ^ i) % 3 = 1 := by
      intro i; induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hq0_mod3]
    have hsum : (∑ i ∈ Finset.range 7, q₀ ^ i) % 3 = (∑ _i ∈ Finset.range 7, 1) % 3 := by
      rw [Finset.sum_nat_mod]
      have hcongr : ∑ i ∈ Finset.range 7, q₀ ^ i % 3 = ∑ _i ∈ Finset.range 7, 1 :=
        Finset.sum_congr rfl fun i _ ↦ hpow i
      rw [hcongr]
    rw [hsum]; decide
  constructor
  · rintro rfl
    have hb1_eq1 : b₁ = 1 := by
      by_contra hne
      have hb2 : 2 ≤ b₁ := by omega
      have h9 : 9 ∣ q₂ ^ 2 + q₂ + 1 := by
        rw [hσ2]
        exact dvd_mul_of_dvd_left
          (by simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using Nat.pow_dvd_pow 3 hb2) q₀
      exact not_nine_dvd_phi3_t51p q₂ h9
    have hg1_eq0 : g₁ = 0 := by
      by_contra hne
      have h3_dvd : 3 ∣ σ 1 (q₀ ^ 6) := by
        rw [← hσ0]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 hne) _) p
      have h0 : σ 1 (q₀ ^ 6) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
      omega
    have hg2_eq0 : g₂ = 0 := by
      by_contra hne
      have hq2_dvd_σ0 : q₂ ∣ σ 1 (q₀ ^ 6) := by
        rw [← hσ0]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q₂ hne) _) p
      -- 3 * q₀ ≡ 1 [q₂] et q₀^7 ≡ 1 [q₂] ⇒ q₂ ∣ 3^7 - 1 = 2186 = 2 * 1093 ⇒ q₂ = 1093 !
      have h3q0_mod : 3 * q₀ ≡ 1 [MOD q₂] := by
        have h1 : q₂ ∣ 3 * q₀ - 1 := by
          have hid : 3 * q₀ - 1 = q₂ * (q₂ + 1) := by
            rw [hb1_eq1, pow_one] at hσ2
            have hge : 1 ≤ 3 * q₀ := by have := hq₀.pos; omega
            zify [hge]; linarith
          rw [hid]; exact dvd_mul_right q₂ _
        exact ((Nat.modEq_iff_dvd' (by have := hq₀.pos; omega : 1 ≤ 3 * q₀)).mpr h1).symm
      have hq07_mod : q₀ ^ 7 ≡ 1 [MOD q₂] := by
        have h1 : q₂ ∣ q₀ ^ 7 - 1 := by
          have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀ 6
          have hsub : q₀ ^ 7 - 1 = (q₀ - 1) * σ 1 (q₀ ^ 6) := by
            rw [show (7 : ℕ) = 6 + 1 by decide]; omega
          rw [hsub]; exact dvd_mul_of_dvd_right hq2_dvd_σ0 _
        exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow 7 q₀ hq₀.pos)).mpr h1).symm
      have h37_mod : 3 ^ 7 ≡ 1 [MOD q₂] := by
        have h1 : (3 * q₀) ^ 7 ≡ 1 [MOD q₂] := by simpa only [one_pow] using h3q0_mod.pow 7
        have h2 : (3 * q₀) ^ 7 = 3 ^ 7 * q₀ ^ 7 := mul_pow 3 q₀ 7
        rw [h2] at h1
        have h3 : 3 ^ 7 * q₀ ^ 7 ≡ 3 ^ 7 * 1 [MOD q₂] := hq07_mod.mul_left (3 ^ 7)
        rw [mul_one] at h3
        exact h3.symm.trans h1
      have hq2_dvd_2186 : q₂ ∣ 2 * 1093 := by
        have h1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3 ^ 7)).mp h37_mod.symm
        simpa only [show 3 ^ 7 - 1 = 2 * 1093 by decide] using h1
      have hq2_eq : q₂ = 1093 := by
        rcases hq₂.dvd_mul.mp hq2_dvd_2186 with h2 | h1093
        · have := (Nat.prime_dvd_prime_iff_eq hq₂ Nat.prime_two).mp h2
          omega
        · exact (Nat.prime_dvd_prime_iff_eq hq₂ (by norm_num : Nat.Prime 1093)).mp h1093
      subst hq2_eq
      rw [hb1_eq1, pow_one] at hσ2
      have hq0_eq : q₀ = 398581 := by omega
      subst hq0_eq
      -- Contradiction sur σ(3^(2*e₁)) = 1093^a₂ * 398581 pour a₂ ∈ {0, 1} !
      have hgeom := one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 3) (2 * e₁)
      rw [hσ1] at hgeom
      interval_cases a₂
      · simp only [pow_zero, one_mul] at hgeom
        -- 3^(2*e₁ + 1) = 797163, mais 3^12 = 531441 < 797163 < 1594323 = 3^13 !
        have hlt1 : 3 ^ 12 < 3 ^ (2 * e₁ + 1) := by omega
        have hlt2 : 3 ^ (2 * e₁ + 1) < 3 ^ 13 := by omega
        have he1 : 12 < 2 * e₁ + 1 := by
          by_contra hge; exact absurd hlt1 (not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)))
        have he2 : 2 * e₁ + 1 < 13 := by
          by_contra hge; exact absurd hlt2 (not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)))
        omega
      · simp only [pow_one] at hgeom
        -- 3^(2*e₁ + 1) = 871298067, mais 3^18 = 387420489 < 871298067 < 1162261467 = 3^19 !
        have hlt1 : 3 ^ 18 < 3 ^ (2 * e₁ + 1) := by omega
        have hlt2 : 3 ^ (2 * e₁ + 1) < 3 ^ 19 := by omega
        have he1 : 18 < 2 * e₁ + 1 := by
          by_contra hge; exact absurd hlt1 (not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)))
        have he2 : 2 * e₁ + 1 < 19 := by
          by_contra hge; exact absurd hlt2 (not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)))
        omega
    exact ⟨hb1_eq1, hg1_eq0, hg2_eq0⟩
  · intro hq1_ne3
    have hq1_dvd_phi3 : q₁ ∣ q₂ ^ 2 + q₂ + 1 := by
      rw [hσ2]; exact dvd_mul_of_dvd_left (dvd_pow_self q₁ (by omega)) q₀
    have hq1_mod3 : q₁ % 3 = 1 :=
      prime_mod_three_eq_one_of_dvd_phi3_t51p hq₁ hq1_ne3 hq₁_odd hq1_dvd_phi3
    have hσ1_mod3 : σ 1 (q₁ ^ (2 * e₁)) % 3 = (2 * e₁ + 1) % 3 := by
      rw [sigma_one_prime_pow hq₁]
      have hpow : ∀ i : ℕ, (q₁ ^ i) % 3 = 1 := by
        intro i; induction i with
        | zero => simp
        | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hq1_mod3]
      rw [Finset.sum_nat_mod]
      have hcongr : ∑ i ∈ Finset.range (2 * e₁ + 1), q₁ ^ i % 3 =
          ∑ _i ∈ Finset.range (2 * e₁ + 1), 1 :=
        Finset.sum_congr rfl fun i _ ↦ hpow i
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hσ1] at hσ1_mod3
    constructor
    · intro ha0
      subst ha0
      simp only [pow_zero, one_mul] at hσ1_mod3
      omega
    · intro ha1
      subst ha1
      simp only [pow_one] at hσ1_mod3
      have hq2_ne3 : q₂ ≠ 3 := by have := hq₁.two_le; omega
      have hq2_mod3_ne0 : q₂ % 3 ≠ 0 := by
        intro h0
        exact hq2_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₂).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      rw [Nat.mul_mod, hq0_mod3, mul_one, Nat.mod_mod] at hσ1_mod3
      omega

/-! ### Thm P7 (E4c) : `e₀ = 2, e₂ = 1, Case 2B, q₁ = 3` ⇒ `b₁ = 1 ∧ g₁ = 0 ∧ g₂ = 0` (`g = 1` forcé !) -/

theorem e0_two_e2_one_case2B_q1_eq_three_forces_g1_pure_nat
    {q₂ q₀ p b₁ g₁ g₂ : ℕ}
    (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₂_odd : q₂ % 2 = 1) (hq₀_odd : q₀ % 2 = 1)
    (hq₂_gt3 : 3 < q₂) (hq₂_lt_q₀ : q₂ < q₀) (hb₁ : 1 ≤ b₁)
    (hσ2 : q₂ ^ 2 + q₂ + 1 = 3 ^ b₁ * q₀)
    (hσ0 : p * (3 ^ g₁ * q₂ ^ g₂) = σ 1 (q₀ ^ 4)) :
    b₁ = 1 ∧ g₁ = 0 ∧ g₂ = 0 := by
  have hq0_ne3 : q₀ ≠ 3 := by omega
  have hq0_dvd_phi3 : q₀ ∣ q₂ ^ 2 + q₂ + 1 := by rw [hσ2]; exact dvd_mul_left _ _
  have hq0_mod3 : q₀ % 3 = 1 :=
    prime_mod_three_eq_one_of_dvd_phi3_t51p hq₀ hq0_ne3 hq₀_odd hq0_dvd_phi3
  have hσ0_mod3 : σ 1 (q₀ ^ 4) % 3 = 2 := by
    rw [sigma_one_prime_pow hq₀]
    have hpow : ∀ i : ℕ, (q₀ ^ i) % 3 = 1 := by
      intro i; induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hq0_mod3]
    have hsum : (∑ i ∈ Finset.range 5, q₀ ^ i) % 3 = (∑ _i ∈ Finset.range 5, 1) % 3 := by
      rw [Finset.sum_nat_mod]
      have hcongr : ∑ i ∈ Finset.range 5, q₀ ^ i % 3 = ∑ _i ∈ Finset.range 5, 1 :=
        Finset.sum_congr rfl fun i _ ↦ hpow i
      rw [hcongr]
    rw [hsum]; decide
  have hb1_eq1 : b₁ = 1 := by
    by_contra hne
    have h9 : 9 ∣ q₂ ^ 2 + q₂ + 1 := by
      rw [hσ2]
      exact dvd_mul_of_dvd_left
        (by simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using Nat.pow_dvd_pow 3 (by omega : 2 ≤ b₁)) q₀
    exact not_nine_dvd_phi3_t51p q₂ h9
  have hg1_eq0 : g₁ = 0 := by
    by_contra hne
    have h3_dvd : 3 ∣ σ 1 (q₀ ^ 4) := by
      rw [← hσ0]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 hne) _) p
    have h0 : σ 1 (q₀ ^ 4) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
    omega
  have hg2_eq0 : g₂ = 0 := by
    by_contra hne
    have hq2_dvd_σ0 : q₂ ∣ σ 1 (q₀ ^ 4) := by
      rw [← hσ0]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q₂ hne) _) p
    have h3q0_mod : 3 * q₀ ≡ 1 [MOD q₂] := by
      have h1 : q₂ ∣ 3 * q₀ - 1 := by
        have hid : 3 * q₀ - 1 = q₂ * (q₂ + 1) := by
          rw [hb1_eq1, pow_one] at hσ2
          have hge : 1 ≤ 3 * q₀ := by have := hq₀.pos; omega
          zify [hge]; linarith
        rw [hid]; exact dvd_mul_right q₂ _
      exact ((Nat.modEq_iff_dvd' (by have := hq₀.pos; omega : 1 ≤ 3 * q₀)).mpr h1).symm
    have hq05_mod : q₀ ^ 5 ≡ 1 [MOD q₂] := by
      have h1 : q₂ ∣ q₀ ^ 5 - 1 := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀ 4
        have hsub : q₀ ^ 5 - 1 = (q₀ - 1) * σ 1 (q₀ ^ 4) := by
          rw [show (5 : ℕ) = 4 + 1 by decide]; omega
        rw [hsub]; exact dvd_mul_of_dvd_right hq2_dvd_σ0 _
      exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow 5 q₀ hq₀.pos)).mpr h1).symm
    have h35_mod : 3 ^ 5 ≡ 1 [MOD q₂] := by
      have h1 : (3 * q₀) ^ 5 ≡ 1 [MOD q₂] := by simpa only [one_pow] using h3q0_mod.pow 5
      have h2 : (3 * q₀) ^ 5 = 3 ^ 5 * q₀ ^ 5 := mul_pow 3 q₀ 5
      rw [h2] at h1
      have h3 : 3 ^ 5 * q₀ ^ 5 ≡ 3 ^ 5 * 1 [MOD q₂] := hq05_mod.mul_left (3 ^ 5)
      rw [mul_one] at h3
      exact h3.symm.trans h1
    have hq2_dvd_242 : q₂ ∣ 2 * 11 ^ 2 := by
      have h1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3 ^ 5)).mp h35_mod.symm
      simpa only [show 3 ^ 5 - 1 = 2 * 11 ^ 2 by decide] using h1
    have hq2_eq11 : q₂ = 11 := by
      rcases hq₂.dvd_mul.mp hq2_dvd_242 with h2 | h11
      · have := (Nat.prime_dvd_prime_iff_eq hq₂ Nat.prime_two).mp h2; omega
      · exact (Nat.prime_dvd_prime_iff_eq hq₂ (by norm_num : Nat.Prime 11)).mp (hq₂.dvd_of_dvd_pow h11)
    subst hq2_eq11
    rw [hb1_eq1, pow_one] at hσ2
    omega
  exact ⟨hb1_eq1, hg1_eq0, hg2_eq0⟩

/-! ### Thm P8 : Filtre anti-*spoof* `descartesSpoof` + témoins exacts `T30` (`100 % ℕ`) -/

theorem descartesSpoof_and_t30_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    3 ^ 7 - 1 = 2 * 1093 ∧ Nat.Prime 1093 ∧
    3 ^ 5 - 1 = 2 * 11 ^ 2 ∧ (11 ^ 2 + 11 + 1) % 3 = 1 := by
  exact ⟨descartesSpoof_t26_v10_filter.1, by decide, by norm_num, by decide, by decide⟩

end Strategy.Proofs

#print axioms Strategy.Proofs.sector2_v1_eb1_ab1_composite_two_e0_add_one_impossible_pure_nat
#print axioms Strategy.Proofs.sector2_v1_eb1_ab1_q0_not_dvd_p_add_one_pure_nat
#print axioms Strategy.Proofs.sector2_v1_eb1_ab1_mod4_parity_pure_nat
#print axioms Strategy.Proofs.odd_e0_even_e2_a2_zero_even_g_impossible_pure_nat
#print axioms Strategy.Proofs.e0_three_e2_two_a2_one_mod4_kills_pure_nat
#print axioms Strategy.Proofs.e0_three_e2_one_case3B_q1_eq_three_and_mod3_pure_nat
#print axioms Strategy.Proofs.e0_two_e2_one_case2B_q1_eq_three_forces_g1_pure_nat
#print axioms Strategy.Proofs.descartesSpoof_and_t30_filter
"""

t0 = time.monotonic()
res = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=LEAN_CODE,
    text=True,
    capture_output=True,
)
dt = time.monotonic() - t0
print(f"Exit code: {res.returncode} ({dt:.2f}s)")
if res.stdout:
    print("STDOUT:\n" + res.stdout)
if res.stderr:
    print("STDERR:\n" + res.stderr)
sys.exit(res.returncode)
