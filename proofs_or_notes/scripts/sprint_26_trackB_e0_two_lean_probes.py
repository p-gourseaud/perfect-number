#!/usr/bin/env python3
"""
Sprint 26 (Cycle 52) — Track B (`T15a` — `LockCEoTwoComplete.lean`) :
Sondes Lean `v4.37.0` 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`),
zéro `sorry`, zéro `lake build`, zéro modification de `.lean`.

  - SONDE 1 (Bloc 1) : Lemmes modulaires purs ℕ (`not_twentyfive_dvd_phi5`,
                       `prime_dvd_phi5_t_of_dvd_phi3_and_phi5` unifié `a ∈ {1, 2}`,
                       `q0_pow_eight_lt_32_mul_qj_pow_seven_of_ge_three`,
                       `q0_cube_lt_two_mul_g_of_v_index_eq_one`),
                       vacuité pure ℕ `T17` (`not_dvd_phi3_of_prime_mod_three_eq_two`),
                       et filtre anti-spoof `descartesSpoof_and_eo_two_complete_filter`.
  - SONDE 2 (Bloc 2) : Cas A — Percée 3F `Fin (k + 1)` (`mixedEq2ExtraEvalPoint`,
                       `lock_c_mixed_eq2_extra_jrb_pow2N_master`,
                       `lock_c_any_k_e0_two_extra_v_prime_of_joint_radical` à `N = 38`,
                       `radical P.index < 16 * M ^ 6 ∧ n < B_fin` sous `hJ` seul).
  - SONDE 3 (Bloc 3) : Cas B unifié `Fin k` à `N = 336` (`B.0 + B.1 + B.2 + B.3.b [g³] + B.3.c [3F-Mod]`),
                       réutilisant `lock_c_mixed_eq2_jrb_pow2N_master` et `alpha_one_eq1_cofactor_abc_bound`
                       de `Strategy.Proofs.LockCEoGeThreeComplete` (`q₀ < 2^20 M^42, B < 2^22 M^48, rad < 2^42 M^90`).
  - SONDE 4 (Bloc 4) : Assemblage complet `lock_c_any_k_e0_two_complete_of_joint_radical` +
                       `lock_c_bounded_omega_d_e0_two_uniform_bound` + compatibilité `AssemblyStatusV6` → `V7`.
"""

from __future__ import annotations

import subprocess
import sys
import time


PROBE_1 = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoGeThreeComplete

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Probe1

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

/-- M1 (`100 % ℕ`) : `25 ∤ x^4 + x^3 + x^2 + x + 1` pour tout `x : ℕ`. -/
theorem not_twentyfive_dvd_phi5 (x : ℕ) : ¬ (25 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  intro hdvd
  have hmod : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 25 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hr : x % 25 < 25 := Nat.mod_lt x (by decide)
  have hcong : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ≡
      (x % 25) ^ 4 + (x % 25) ^ 3 + (x % 25) ^ 2 + (x % 25) + 1 [MOD 25] := by
    have hx : x ≡ x % 25 [MOD 25] := (Nat.mod_modEq x 25).symm
    exact ((((hx.pow 4).add (hx.pow 3)).add (hx.pow 2)).add hx).add_right 1
  have h0 : ((x % 25) ^ 4 + (x % 25) ^ 3 + (x % 25) ^ 2 + (x % 25) + 1) % 25 = 0 := by
    rw [← hcong]; exact hmod
  have hne : ∀ r : Fin 25, (r.1 ^ 4 + r.1 ^ 3 + r.1 ^ 2 + r.1 + 1) % 25 ≠ 0 := by decide
  exact hne ⟨x % 25, hr⟩ h0

private theorem phi5_lt_two_pow4 {t : ℕ} (ht : 2 ≤ t) :
    t ^ 4 + t ^ 3 + t ^ 2 + t + 1 < 2 * t ^ 4 := by
  have h1 : t ^ 2 ≥ 2 * t := by nlinarith
  have h2 : t ^ 3 ≥ 2 * t ^ 2 := by nlinarith
  have h3 : t ^ 4 ≥ 2 * t ^ 3 := by nlinarith
  omega

private theorem phi3_lt_two_pow2 {q : ℕ} (hq : 2 ≤ q) :
    q ^ 2 + q + 1 < 2 * q ^ 2 := by
  nlinarith

/-- M2 unifié (`a ∈ {1, 2}`) : si `q_j ≠ 5` est premier, `q_j ∣ Φ₅(q₀)` et `q_j² + q_j + 1 = t * q₀^a`
avec `a ∈ {1, 2}`, alors `2 ≤ t`, `q_j ∣ Φ₅(t)` et `q₀ ^ (4 * a) < 32 * q_j ^ 7`. -/
theorem prime_dvd_phi5_t_of_dvd_phi3_and_phi5
    {q₀ qj t a : ℕ} (hqj : qj.Prime) (hqj_ne5 : qj ≠ 5)
    (hqj_phi5 : qj ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
    (hphi3 : qj ^ 2 + qj + 1 = t * q₀ ^ a) (ha : a = 1 ∨ a = 2) :
    2 ≤ t ∧ qj ∣ t ^ 4 + t ^ 3 + t ^ 2 + t + 1 ∧ q₀ ^ (4 * a) < 32 * qj ^ 7 := by
  have hqj2 : 2 ≤ qj := hqj.two_le
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [zero_mul] at hphi3; nlinarith
    · exact hpos
  have hq0_pos : 0 < q₀ := by
    rcases Nat.eq_zero_or_pos q₀ with rfl | hpos
    · rcases ha with rfl | rfl <;> norm_num at hphi3
    · exact hpos
  -- 1. `q₀ ≢ 1 [MOD qj]` (sinon `Φ₅(q₀) ≡ 5 [MOD qj]`, donc `qj ∣ 5`, absurde car `qj ≠ 5`).
  have hq0_ne1 : ¬ (q₀ ≡ 1 [MOD qj]) := by
    intro h1
    have h5 : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ≡ 5 [MOD qj] := by
      have hsum := ((((h1.pow 4).add (h1.pow 3)).add (h1.pow 2)).add h1).add_right 1
      simpa only [show 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 = 5 by decide] using hsum
    have hqj_dvd5 : qj ∣ 5 :=
      Nat.dvd_iff_mod_eq_zero.mpr (by rw [← h5]; exact Nat.dvd_iff_mod_eq_zero.mp hqj_phi5)
    have h5p : Nat.Prime 5 := by decide
    exact hqj_ne5 ((h5p.eq_one_or_self_of_dvd qj hqj_dvd5).resolve_left hqj.ne_one)
  -- 2. `q₀ ^ 5 ≡ 1 [MOD qj]`
  have hq0_pow5 : q₀ ^ 5 ≡ 1 [MOD qj] := by
    have hmul : qj ∣ (q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) := dvd_mul_of_dvd_right hqj_phi5 _
    have hid : (q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) + 1 = q₀ ^ 5 := by
      zify [show 1 ≤ q₀ by omega]; ring
    exact Nat.modEq_iff_dvd.mpr (by
      rcases hmul with ⟨k, hk⟩
      exact ⟨-(k : ℤ), by zify [← hid, hk]; ring⟩)
  -- 3. `q₀ ^ a ≢ 1 [MOD qj]` pour `a ∈ {1, 2}`
  have hq0_powa_ne1 : ¬ (q₀ ^ a ≡ 1 [MOD qj]) := by
    rcases ha with rfl | rfl
    · simpa only [pow_one] using hq0_ne1
    · intro h2
      have h4 : q₀ ^ 4 ≡ 1 [MOD qj] := by
        simpa only [← pow_mul, show 2 * 2 = 4 by decide, one_pow] using h2.pow 2
      have h5 : q₀ ^ 5 ≡ q₀ [MOD qj] := by
        simpa only [show q₀ ^ 5 = q₀ ^ 4 * q₀ by ring, one_mul] using h4.mul_right q₀
      exact hq0_ne1 (h5.symm.trans hq0_pow5)
  -- 4. `t * q₀ ^ a ≡ 1 [MOD qj]`
  have htq_mod : t * q₀ ^ a ≡ 1 [MOD qj] := by
    rw [← hphi3]
    exact Nat.modEq_iff_dvd.mpr ⟨-((qj + 1 : ℕ) : ℤ), by push_cast; ring⟩
  -- 5. `t ≢ 1 [MOD qj]` et donc `2 ≤ t`
  have ht_ne1 : ¬ (t ≡ 1 [MOD qj]) := by
    intro ht1
    have h1 : q₀ ^ a ≡ t * q₀ ^ a [MOD qj] := by
      simpa only [one_mul] using ht1.symm.mul_right (q₀ ^ a)
    exact hq0_powa_ne1 (h1.trans htq_mod)
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    exact ht_ne1 (by rw [ht1])
  -- 6. `t ^ 5 ≡ 1 [MOD qj]` ⇒ `qj ∣ (t - 1) * Φ₅(t)` ⇒ `qj ∣ Φ₅(t)`
  have ht_pow5 : t ^ 5 ≡ 1 [MOD qj] := by
    have hpow5 : (t * q₀ ^ a) ^ 5 ≡ 1 [MOD qj] := by
      simpa only [one_pow] using htq_mod.pow 5
    have hq5a : (q₀ ^ a) ^ 5 ≡ 1 [MOD qj] := by
      rw [← pow_mul, mul_comm, pow_mul]
      simpa only [one_pow] using hq0_pow5.pow a
    have h1 : t ^ 5 ≡ t ^ 5 * (q₀ ^ a) ^ 5 [MOD qj] := by
      simpa only [mul_one] using hq5a.symm.mul_left (t ^ 5)
    rw [← mul_pow] at h1
    exact h1.trans hpow5
  have hqj_dvd_t5 : qj ∣ (t - 1) * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) := by
    have hid : (t - 1) * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) + 1 = t ^ 5 := by
      zify [show 1 ≤ t by omega]
      ring
    have hsub : qj ∣ t ^ 5 - 1 := by
      have h1le : 1 ≤ t ^ 5 := one_le_pow₀ (by omega)
      exact Nat.dvd_iff_mod_eq_zero.mpr (by
        rcases Nat.modEq_iff_dvd.mp ht_pow5.symm with ⟨k, hk⟩
        have h1z : (1 : ℤ) ≤ ((t ^ 5 : ℕ) : ℤ) := by exact_mod_cast h1le
        have hqj_zpos : (0 : ℤ) < (qj : ℤ) := by omega
        have hsub_nn : (0 : ℤ) ≤ ((t ^ 5 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by push_cast at h1z ⊢; linarith
        have hk_nn : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ hsub_nn) hqj_zpos
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nn
        have hnat : t ^ 5 - 1 = qj * m := by omega
        rw [hnat, Nat.mul_mod_right])
    rwa [show t ^ 5 - 1 = (t - 1) * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) by omega] at hsub
  have hqj_ndvd_t1 : ¬ (qj ∣ t - 1) := by
    intro hd
    apply ht_ne1
    rcases hd with ⟨m, hm⟩
    exact Nat.modEq_iff_dvd.mpr ⟨-(m : ℤ), by zify [show 1 ≤ t by omega] at hm ⊢; linarith⟩
  have hqj_dvd_phi5t : qj ∣ t ^ 4 + t ^ 3 + t ^ 2 + t + 1 :=
    (hqj.dvd_mul.mp hqj_dvd_t5).resolve_left hqj_ndvd_t1
  -- 7. Inégalité pure `ℕ` : `q₀ ^ (4 * a) < 32 * qj ^ 7`
  have hqj_lt_2t4 : qj < 2 * t ^ 4 :=
    lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hqj_dvd_phi5t) (phi5_lt_two_pow4 ht_ge2)
  have htq_lt : t * q₀ ^ a < 2 * qj ^ 2 := hphi3 ▸ phi3_lt_two_pow2 hqj2
  have hpow4 : (t * q₀ ^ a) ^ 4 < (2 * qj ^ 2) ^ 4 := Nat.pow_lt_pow_left htq_lt (by decide)
  have hineq_mul : qj * q₀ ^ (4 * a) < qj * (32 * qj ^ 7) := by
    have h1 : qj * q₀ ^ (4 * a) < (2 * t ^ 4) * q₀ ^ (4 * a) :=
      Nat.mul_lt_mul_of_pos_right hqj_lt_2t4 (pow_pos hq0_pos _)
    have h2 : (2 * t ^ 4) * q₀ ^ (4 * a) = 2 * (t * q₀ ^ a) ^ 4 := by
      rw [mul_pow, ← pow_mul, mul_comm a 4]; ring
    have h3 : 2 * (t * q₀ ^ a) ^ 4 < 2 * (2 * qj ^ 2) ^ 4 :=
      Nat.mul_lt_mul_of_pos_left hpow4 (by decide)
    have h4 : 2 * (2 * qj ^ 2) ^ 4 = qj * (32 * qj ^ 7) := by ring
    exact lt_trans (h2 ▸ h1) (h4 ▸ h3)
  exact ⟨ht_ge2, hqj_dvd_phi5t, Nat.lt_of_mul_lt_mul_left hineq_mul⟩

/-- M2 (`3 ≤ a`) : si `qj^2 + qj + 1 = t * q₀^a` avec `3 ≤ a`, `0 < t`, `2 ≤ qj`, `1 ≤ q₀`, alors `q₀^8 < 32 * qj^7`. -/
theorem q0_pow_eight_lt_32_mul_qj_pow_seven_of_ge_three
    {q₀ qj t a : ℕ} (hqj2 : 2 ≤ qj) (hq0_ge1 : 1 ≤ q₀) (ht_pos : 0 < t)
    (hphi3 : qj ^ 2 + qj + 1 = t * q₀ ^ a) (ha : 3 ≤ a) :
    q₀ ^ 8 < 32 * qj ^ 7 := by
  have hq3_lt : q₀ ^ 3 < 2 * qj ^ 2 := by
    have h1 : q₀ ^ 3 ≤ q₀ ^ a := Nat.pow_le_pow_right hq0_ge1 ha
    have h2 : q₀ ^ a ≤ t * q₀ ^ a := Nat.le_mul_of_pos_left _ ht_pos
    exact lt_of_le_of_lt (le_trans h1 h2) (hphi3 ▸ phi3_lt_two_pow2 hqj2)
  have hq9 : q₀ ^ 9 < 8 * qj ^ 6 := by
    have h := Nat.pow_lt_pow_left hq3_lt (by decide : 3 ≠ 0)
    simpa only [← pow_mul, mul_pow, show 3 * 3 = 9 by decide, show 2 ^ 3 = 8 by decide,
      show 2 * 3 = 6 by decide] using h
  have h8le9 : q₀ ^ 8 ≤ q₀ ^ 9 := Nat.pow_le_pow_right hq0_ge1 (by decide)
  have h6le7 : 8 * qj ^ 6 ≤ 32 * qj ^ 7 := by
    have : qj ^ 6 ≤ qj ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  exact lt_of_le_of_lt h8le9 (lt_of_lt_of_le hq9 h6le7)

/-- B.1 pur `ℕ` : si `P.α = 1`, `P.m.factorization q₀ = 2` et `P.index.factorization q₀ = 1`,
alors `q₀ ^ 3 < 2 * eulerGeneratorCofactor P q₀`. -/
theorem q0_cube_lt_two_mul_g_of_v_index_eq_one
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 2) (hvd : P.index.factorization q₀ = 1) :
    q₀ ^ 3 < 2 * eulerGeneratorCofactor P q₀ := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq₀_odd : Odd q₀ := by
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    have hq_n : q₀ ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n
    rcases Nat.even_or_odd q₀ with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hq_n))
    · exact hod
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hvd_sum : P.s.factorization q₀ + 2 * P.u.factorization q₀ = 1 := by
    have h := hvd
    dsimp only [OddPerfectParams.index] at h
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul] at h
    exact h
  have hvm_sum : P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ = 2 := by
    have h := he0
    dsimp only [OddPerfectParams.m] at h
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at h
    exact h
  have hvs : P.s.factorization q₀ = 1 := by omega
  have hvv : P.v.factorization q₀ = 1 := by omega
  have hq_dvd_s : q₀ ∣ P.s :=
    (hq₀_p.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)
  have hq_dvd_v : q₀ ∣ P.v :=
    (hq₀_p.dvd_iff_one_le_factorization P.hv_pos.ne').mpr (by omega)
  have hq3_dvd_p1 : q₀ ^ 3 ∣ P.p + 1 := by
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p
      rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        add_comm] using h
    rw [hp1, show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring,
      show q₀ ^ 3 = q₀ * q₀ ^ 2 by ring]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hq_dvd_s (pow_dvd_pow_of_dvd hq_dvd_v 2)) 2
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  set g := eulerGeneratorCofactor P q₀
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq : σ 1 (q₀ ^ 4) = g * P.p := by
    have h := hstruct.2.1; rw [he0] at h; rw [mul_comm] at h; exact h.symm
  have hσ_val : σ 1 (q₀ ^ 4) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    rw [sigma_one_prime_pow hq₀_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hq3_dvd_sum : q₀ ^ 3 ∣ q₀ ^ 2 + q₀ + 1 + g := by
    have h1 : q₀ ^ 3 ∣ g * (P.p + 1) := dvd_mul_of_dvd_right hq3_dvd_p1 g
    have h2 : g * (P.p + 1) = q₀ ^ 3 * (q₀ + 1) + (q₀ ^ 2 + q₀ + 1 + g) := by
      have : g * (P.p + 1) = g * P.p + g := by ring
      rw [this, ← hσ_eq, hσ_val]; ring
    rw [h2] at h1
    exact (Nat.dvd_add_right (dvd_mul_right (q₀ ^ 3) (q₀ + 1))).mp h1
  have hle : q₀ ^ 3 ≤ q₀ ^ 2 + q₀ + 1 + g := Nat.le_of_dvd (by positivity) hq3_dvd_sum
  have hq3_gt : q₀ ^ 3 < 2 * (q₀ ^ 3 - (q₀ ^ 2 + q₀ + 1)) := by
    have hcub : 2 * (q₀ ^ 2 + q₀ + 1) < q₀ ^ 3 := by
      have hsq : 3 * q₀ ^ 2 ≤ q₀ ^ 3 := by nlinarith
      nlinarith
    omega
  omega

/-- Bonus `T17` pur `ℕ` : si `q₀` est premier et `q₀ % 3 = 2`, alors `∀ r : ℕ, ¬ (q₀ ∣ r^2 + r + 1)`. -/
theorem not_dvd_phi3_of_prime_mod_three_eq_two {q₀ : ℕ} (hq₀ : q₀.Prime) (hmod : q₀ % 3 = 2)
    (r : ℕ) : ¬ (q₀ ∣ r ^ 2 + r + 1) := by
  intro hdvd
  have : Fact q₀.Prime := ⟨hq₀⟩
  have hr3 : (r : ZMod q₀) ^ 3 = 1 := by
    have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    have hmul : ((r : ZMod q₀) - 1) * ((r : ZMod q₀) ^ 2 + (r : ZMod q₀) + 1) = 0 := by
      rw [h0, mul_zero]
    have hsub : (r : ZMod q₀) ^ 3 - 1 = 0 := by linear_combination hmul
    exact sub_eq_zero.mp hsub
  have hr_ne0 : (r : ZMod q₀) ≠ 0 := by
    intro hr0
    rw [hr0, zero_pow (by decide : 3 ≠ 0)] at hr3
    exact zero_ne_one hr3
  have hflt : (r : ZMod q₀) ^ (q₀ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
  have hq_div : q₀ - 1 = 3 * ((q₀ - 1) / 3) + 1 := by omega
  have hr_eq1 : (r : ZMod q₀) = 1 := by
    rw [hq_div, pow_add, pow_mul, hr3, one_pow, one_mul, pow_one] at hflt
    exact hflt
  have h3_zero : (3 : ZMod q₀) = 0 := by
    have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    rw [hr_eq1] at h0
    norm_num at h0
    exact h0
  have hq_dvd3 : q₀ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q₀).mp h3_zero
  have hq_eq3 : q₀ = 3 := ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd q₀ hq_dvd3).resolve_left hq₀.ne_one
  omega

/-- Filtre anti-spoof & témoins `100 % ℕ` pour `LockCEoTwoComplete.lean`. -/
theorem descartesSpoof_and_eo_two_complete_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), (3003 : ℕ).factorization q = 1)) ∧
    (10 * 5 ^ 7 < 31 ^ 4 ∧ 31 ^ 4 < 32 * 5 ^ 7 ∧
      ¬ (25 ∣ 31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 1)) ∧
    (313 ^ 2 + 313 + 1 = 3 * 181 ^ 2 ∧ ¬ (313 ∣ 3 ^ 5 - 1)) ∧
    (21 * 336 = 42 * 168 ∧ 1008 + 42 * 352 = 48 * 329) := by
  have h3e := descartesSpoof_and_eo_ge_three_complete_filter
  refine ⟨h3e.1, ⟨by decide, by decide, not_twentyfive_dvd_phi5 31⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end Probe1
"""


PROBE_2 = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoGeThreeComplete

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Probe2

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

/-- Point d'évaluation canonique `Fin (k + 1) → ℚ` de la Percée 3F (Cas A : prime extra `r ∣ P.v, r ∤ P.index`). -/
@[expose] def mixedEq2ExtraEvalPoint {n k : ℕ} (P : OddPerfectParams n)
    (q : Fin k → ℕ) (i₀ : Fin k) (r : ℕ) : Fin (k + 1) → ℚ :=
  Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * P.m.factorization r + 1)))
    (mixedEq2EvalPoint P q i₀)

private theorem m_pos_p2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_p2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_p2 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_p2 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prime_dvd_prod_iff_p2 {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, hr.not_dvd_one, Finset.notMem_empty, false_and, exists_false]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem radical_le_of_prime_dvd_p2 {a M : ℕ} (hM : 0 < M)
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

private theorem prime_mem_m_of_mem_index_p2 {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_p2 P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_p2 P).ne').mp hq_m⟩

private theorem sigma_other_dvd_index_p2 {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hq : q ∈ P.m.primeFactors) (hne : q ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_p2 P).ne'
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  set a₀ := 2 * P.m.factorization q₀
  set a := 2 * P.m.factorization q
  have hfact₀ : (P.m ^ 2).factorization q₀ = a₀ := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hfact : (P.m ^ 2).factorization q = a := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hdvd₀ : q₀ ^ a₀ ∣ P.m ^ 2 := by rw [← hfact₀]; exact Nat.ordProj_dvd (P.m ^ 2) q₀
  have hdvd : q ^ a ∣ P.m ^ 2 := by rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
  have hcop_qq₀ : Nat.Coprime (q₀ ^ a₀) (q ^ a) :=
    ((Nat.coprime_primes hq₀_p hq_p).mpr hne.symm).pow _ _
  have hprod_dvd : q₀ ^ a₀ * q ^ a ∣ P.m ^ 2 := hcop_qq₀.mul_dvd_of_dvd_of_dvd hdvd₀ hdvd
  set rest := (P.m ^ 2) / (q₀ ^ a₀ * q ^ a)
  have hsplit : P.m ^ 2 = (q₀ ^ a₀ * q ^ a) * rest := (Nat.mul_div_cancel' hprod_dvd).symm
  have hcop_rest : Nat.Coprime (q₀ ^ a₀ * q ^ a) rest := by
    have hcop0 : Nat.Coprime q₀ rest := by
      refine hq₀_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      rcases hd with ⟨t, ht⟩
      have hpow_dvd : q₀ ^ (a₀ + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]; exact ⟨q ^ a * t, by rw [ht]; ring⟩
      have hle := (hq₀_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    have hcopq : Nat.Coprime q rest := by
      refine hq_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      rcases hd with ⟨t, ht⟩
      have hpow_dvd : q ^ (a + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]; exact ⟨q₀ ^ a₀ * t, by rw [ht]; ring⟩
      have hle := (hq_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    exact (hcop0.pow_left a₀).mul_left (hcopq.pow_left a)
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ a₀) * σ 1 (q ^ a) * σ 1 rest := by
    conv_lhs => rw [hsplit]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_rest,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_qq₀]
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  rcases hp_dvd with ⟨k₀, hk₀⟩
  have hmul_eq : P.p * (k₀ * σ 1 (q ^ a) * σ 1 rest) = P.p * P.index := by
    rw [← hσ_eq, hσ_mul, hk₀]; ring
  have hdvd_d : k₀ * σ 1 (q ^ a) * σ 1 rest = P.index :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul_eq
  exact ⟨k₀ * σ 1 rest, by rw [← hdvd_d]; ring⟩

private theorem bound_n_of_rad_bound_p2
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R : ℕ) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B_fin := by
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  refine ⟨max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1, fun n hodd hperf P hrad ↦ ?_⟩
  have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
    (le_max_right _ _)
    (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _)
    (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    n hodd hperf P hrad
  exact lt_of_le_of_lt hle (Nat.lt_succ_self _)

private theorem q0_lt_two_mul_r_pow_p2 {q₀ r er : ℕ} (hr : r.Prime)
    (hdvd : q₀ ∣ σ 1 (r ^ (2 * er))) : q₀ < 2 * r ^ (2 * er) := by
  have hσ_lt : σ 1 (r ^ (2 * er)) < 2 * r ^ (2 * er) := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hr (2 * er)
    have hr2 := hr.two_le
    have hmul : (r - 1) * σ 1 (r ^ (2 * er)) < (r - 1) * (2 * r ^ (2 * er)) := by
      have hL : (r - 1) * σ 1 (r ^ (2 * er)) = r ^ (2 * er + 1) - 1 := by omega
      rw [hL, pow_succ]
      have hqle : r ≤ 2 * (r - 1) := by omega
      calc
        r ^ (2 * er) * r - 1 < r ^ (2 * er) * r :=
            Nat.sub_lt (Nat.mul_pos (pow_pos hr.pos _) hr.pos) Nat.zero_lt_one
        _ ≤ r ^ (2 * er) * (2 * (r - 1)) := Nat.mul_le_mul_left _ hqle
        _ = (r - 1) * (2 * r ^ (2 * er)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_p2 hr (2 * er)) hdvd) hσ_lt

private theorem gr_sq_extra_lt_p2
    {A₀ B₀ C₀ G a₀' R_joint g q₀ e₀ R' s v r er : ℕ}
    (hg_pos : 0 < g) (hq₀_pos : 0 < q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hR'_pos : 0 < R') (hs_pos : 0 < s) (hv_pos : 0 < v) (hr_pos : 0 < r)
    (hA0_def : A₀ = g * (q₀ - 1) - 1)
    (hB0_def : B₀ = q₀ ^ (2 * e₀ + 1))
    (hC0_def : C₀ = 2 * g * (q₀ - 1) * s * v ^ 2)
    (h3g_lt : 3 * g < q₀ ^ (2 * e₀))
    (habc2_eq : A₀ + B₀ = C₀)
    (hA_eq : G * a₀' = A₀)
    (hR_mul_le : r ^ er * R_joint ≤ a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * v) :
    r ^ (2 * er) * (G ^ 2 * R_joint ^ 2) < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) * r ^ 4 := by
  have hB₀_pos : 0 < B₀ := by rw [hB0_def]; exact pow_pos hq₀_pos _
  have hA_lt : A₀ < g * (q₀ - 1) := by
    have h1 : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega)
    omega
  have hgv2_lt : g * (q₀ - 1) * v ^ 2 < B₀ := by
    have hC_lt2B : C₀ < 2 * B₀ := by
      have hgb : g * (q₀ - 1) < B₀ := by
        have h1 : g * (q₀ - 1) < 3 * g * q₀ := by
          have h1a : g * (q₀ - 1) < g * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
          have h1b : g * q₀ ≤ 3 * g * q₀ := by nlinarith
          exact lt_of_lt_of_le h1a h1b
        have h2 : 3 * g * q₀ < q₀ ^ (2 * e₀ + 1) := by
          rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right h3g_lt hq₀_pos
        rw [hB0_def]; exact lt_trans h1 h2
      omega
    have h1 : 2 * (g * (q₀ - 1) * v ^ 2) ≤ C₀ := by
      rw [hC0_def]
      calc
        2 * (g * (q₀ - 1) * v ^ 2) = 2 * g * (q₀ - 1) * 1 * v ^ 2 := by ring
        _ ≤ 2 * g * (q₀ - 1) * s * v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_pos)
    omega
  have hGa'_sq : G ^ 2 * a₀' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
    rw [show G ^ 2 * a₀' ^ 2 = (G * a₀') ^ 2 by ring, hA_eq, ← mul_pow]
    exact Nat.pow_lt_pow_left hA_lt (by decide)
  have hq1_pos : 0 < q₀ - 1 := by omega
  have hsq : r ^ (2 * er) * R_joint ^ 2 ≤ (a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * v) ^ 2 := by
    have h1 := Nat.pow_le_pow_left hR_mul_le 2
    simpa only [mul_pow, ← pow_mul, mul_comm er 2] using h1
  calc
    r ^ (2 * er) * (G ^ 2 * R_joint ^ 2) = G ^ 2 * (r ^ (2 * er) * R_joint ^ 2) := by ring
    _ ≤ G ^ 2 * (a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * v) ^ 2 := Nat.mul_le_mul_left _ hsq
    _ = (G ^ 2 * a₀' ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * v ^ 2 * r ^ 4 := by ring
    _ < (g ^ 2 * (q₀ - 1) ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * v ^ 2 * r ^ 4 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hr_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hv_pos 2)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_pos 2)
        exact Nat.mul_lt_mul_of_pos_right hGa'_sq (pow_pos hq1_pos 2)
    _ = g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * (g * (q₀ - 1) * v ^ 2) * r ^ 4 := by ring
    _ < g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * B₀ * r ^ 4 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hr_pos 4)
        exact Nat.mul_lt_mul_of_pos_left hgv2_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_pos
          (pow_pos hq1_pos 3)) (pow_pos hq₀_pos 2)) (pow_pos hR'_pos 4))
    _ < g * q₀ ^ 3 * q₀ ^ 2 * R' ^ 4 * B₀ * r ^ 4 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hr_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ hB₀_pos
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_pos 2)
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega : q₀ - 1 < q₀) (by decide)) hg_pos
    _ = g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) * r ^ 4 := by
        rw [hB0_def, show q₀ ^ (2 * e₀ + 6) = q₀ ^ 3 * q₀ ^ 2 * q₀ ^ (2 * e₀ + 1) by
          rw [← pow_add, ← pow_add]; congr 1; omega]; ring

/-- Inégalité maître `★_3F` (`Fin (k + 1)`, puissance entière `2 * N`) pour Cas A. -/
theorem lock_c_mixed_eq2_extra_jrb_pow2N_master
    (hJ : JointRadicalBoundStmt) (k N : ℕ) (hN : 2 ≤ N) :
    ∃ (Poly : MvPolynomial (Fin (k + 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ : Fin k) (r : ℕ),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let q₀ : ℕ := q i₀
        let g : ℕ := eulerGeneratorCofactor P q₀
        let R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
        let P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
        let er : ℕ := P.m.factorization r
        P.p ∣ σ 1 (q₀ ^ (2 * e i₀)) →
        r ∈ P.m.primeFactors →
        r ∉ P.index.primeFactors →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly ≠ 0 →
        (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e i₀ + 1)) * P_rest ^ (2 * N - 2) *
            (r : ℝ) ^ ((2 * N - 2) * (2 * er + 1) + 2 * N * er) <
          C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * e i₀ + 6)) *
            (r : ℝ) ^ (4 * N) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ (k + 1) (1 / (N : ℝ)) (by positivity)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set e₀ : ℕ := e i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set er : ℕ := P.m.factorization r
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_p2 P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_ne_q₀ : r ≠ q₀ := fun heq ↦ hr_nd (heq ▸ hq_d i₀)
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_p2 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hr_v_eq : P.v.factorization r = er := by
    have hr_ns : P.s.factorization r = 0 := by
      by_contra hne0
      have hr_s : r ∣ P.s := (hr_p.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)
      exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p, dvd_mul_of_dvd_left hr_s _, (index_pos_p2 P).ne'⟩)
    have hr_nu : P.u.factorization r = 0 := by
      by_contra hne0
      have hr_u : r ∣ P.u := (hr_p.dvd_iff_one_le_factorization P.hu_pos.ne').mpr (by omega)
      exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p,
        dvd_mul_of_dvd_right (dvd_pow hr_u (by decide : 2 ≠ 0)) _, (index_pos_p2 P).ne'⟩)
    have hm_f : er = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
      dsimp only [er, OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    omega
  have hr_pow_dvd_v : r ^ er ∣ P.v := (hr_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr hr_v_eq.ge
  set v_rem : ℕ := P.v / r ^ er
  have hv_split : r ^ er * v_rem = P.v := Nat.mul_div_cancel' hr_pow_dvd_v
  have hv_rem_pos : 0 < v_rem := Nat.div_pos (Nat.le_of_dvd P.hv_pos hr_pow_dvd_v) (pow_pos hr_p.pos _)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have habc2_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hstruct.2.2.2.2.2.2.2.2.2.1
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_g_dvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ ∣ R' := by
    intro ℓ hℓ hℓg
    have hℓ_d : ℓ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓg hg_dvd_d, (index_pos_p2 P).ne'⟩
    have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
    have hℓ_ne : ℓ ≠ q₀ := fun heq ↦ hℓ.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hℓg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hℓ hq₀_p).mpr hℓ_ne).dvd_of_dvd_mul_left hℓ_rad
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀ : ℕ := q₀ ^ (2 * e₀ + 1)
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  have hB₀_pos : 0 < B₀ := pow_pos hq₀_p.pos (2 * e₀ + 1)
  set G : ℕ := Nat.gcd A₀ B₀
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀ ha_ge1
  have hG_dvd_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀
  have hG_dvd_B : G ∣ B₀ := Nat.gcd_dvd_right A₀ B₀
  have hG_dvd_C : G ∣ C₀ := by rw [← habc2_eq]; exact dvd_add hG_dvd_A hG_dvd_B
  set a₀' : ℕ := A₀ / G
  set b₀' : ℕ := B₀ / G
  set c₀' : ℕ := C₀ / G
  have hA_eq : G * a₀' = A₀ := Nat.mul_div_cancel' hG_dvd_A
  have hB_eq : G * b₀' = B₀ := Nat.mul_div_cancel' hG_dvd_B
  have hC_eq : G * c₀' = C₀ := Nat.mul_div_cancel' hG_dvd_C
  have ha₀'_pos : 0 < a₀' := Nat.div_pos (Nat.le_of_dvd ha_ge1 hG_dvd_A) hG_pos
  have hb₀'_pos : 0 < b₀' := Nat.div_pos (Nat.le_of_dvd hB₀_pos hG_dvd_B) hG_pos
  have habc'_eq : a₀' + b₀' = c₀' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact habc2_eq)
  have hcop' : Nat.Coprime a₀' b₀' := Nat.coprime_div_gcd_div_gcd hG_pos
  let a : Fin (k + 1) → ℕ := Fin.cases 1 (fun i ↦ if i = i₀ then a₀' else 1)
  let b : Fin (k + 1) → ℕ := Fin.cases ((r - 1) * σ 1 (r ^ (2 * er)))
    (fun i ↦ if i = i₀ then b₀' else (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
  let c : Fin (k + 1) → ℕ := Fin.cases (r ^ (2 * er + 1))
    (fun i ↦ if i = i₀ then c₀' else (q i) ^ (2 * e i + 1))
  have htriplets : ∀ i : Fin (k + 1), 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hr2 := hr_p.two_le
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_p2 hr_p (2 * er)),
        one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er), Nat.coprime_one_left _⟩
    · by_cases hj : j = i₀
      · subst hj; simp only [a, b, c, Fin.cases_succ, ↓reduceIte]
        exact ⟨ha₀'_pos, hb₀'_pos, habc'_eq, hcop'⟩
      · simp only [a, b, c, Fin.cases_succ, hj, ↓reduceIte]
        have hqj2 := (hq_p j).two_le
        exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_p2 (hq_p j) (2 * e j)),
          one_add_pred_mul_sigma_one_prime_pow (hq_p j) (2 * e j), Nat.coprime_one_left _⟩
  have hne' : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) Poly ≠ 0 := by
    have hpt : (fun i ↦ (a i : ℚ) / (c i : ℚ)) = mixedEq2ExtraEvalPoint P q i₀ r := by
      ext i
      unfold mixedEq2ExtraEvalPoint
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [a, c, er, Fin.cases_zero, Nat.cast_one, Nat.cast_pow]
      · simp only [a, c, Fin.cases_succ]
        unfold mixedEq2EvalPoint
        by_cases hj : j = i₀
        · subst hj; simp only [↓reduceIte]
          have hG_q : (G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
          have hAq : (A₀ : ℚ) = (G : ℚ) * (a₀' : ℚ) := by exact_mod_cast hA_eq.symm
          have hCq : (C₀ : ℚ) = (G : ℚ) * (c₀' : ℚ) := by exact_mod_cast hC_eq.symm
          change (a₀' : ℚ) / (c₀' : ℚ) = (A₀ : ℚ) / (C₀ : ℚ)
          rw [hAq, hCq, mul_div_mul_left _ _ hG_q]
        · simp only [hj, ↓reduceIte, e, Nat.cast_one, Nat.cast_pow]
    rwa [hpt]
  set R_joint : ℕ := radical (∏ i : Fin (k + 1), a i * b i * c i)
  have hR_mul_le : r ^ er * R_joint ≤ a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * P.v := by
    set M_rad : ℕ := a₀' * (q₀ - 1) * (∏ j ∈ Finset.univ.erase i₀, (q j - 1)) * (r - 1) * (q₀ * R') * (r * v_rem)
    have hM_rad_pos : 0 < M_rad :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha₀'_pos (by omega))
        (Finset.prod_pos fun j _ ↦ by have := (hq_p j).two_le; omega)) (by have := hr_p.two_le; omega))
        (Nat.mul_pos hq₀_p.pos hR'_pos)) (Nat.mul_pos hr_p.pos hv_rem_pos)
    have h1 : R_joint ≤ M_rad := by
      refine radical_le_of_prime_dvd_p2 hM_rad_pos fun ℓ hℓ hℓ_prod ↦ ?_
      obtain ⟨i, -, hℓ_i⟩ := (prime_dvd_prod_iff_p2 Finset.univ _ hℓ).mp hℓ_prod
      refine Fin.cases ?_ (fun j ↦ ?_) i hℓ_i
      · intro hℓ0
        simp only [a, b, c, Fin.cases_zero, one_mul] at hℓ0
        rcases hℓ.dvd_mul.mp hℓ0 with hℓb | hℓc
        · rcases hℓ.dvd_mul.mp hℓb with hℓr1 | hℓσ
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓr1 _) _) _
          · have hσ_d := sigma_other_dvd_index_p2 P hα1 (hq_m i₀) hr_m hr_ne_q₀ hp_dvd
            have hℓ_d : ℓ ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓσ hσ_d, (index_pos_p2 P).ne'⟩
            have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_rad _) _
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow hℓc) _) _
      · intro hℓj
        by_cases hj : j = i₀
        · subst hj; simp only [a, b, c, Fin.cases_succ, ↓reduceIte] at hℓj
          rcases hℓ.dvd_mul.mp hℓj with hℓab | hℓc'
          · rcases hℓ.dvd_mul.mp hℓab with hℓa' | hℓb'
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hℓa' _) _) _) _) _
            · have hℓb : ℓ ∣ B₀ := dvd_trans hℓb' ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow hℓb) R') _) _
          · have hℓc : ℓ ∣ C₀ := dvd_trans hℓc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
            dsimp only [C₀] at hℓc
            rcases hℓ.dvd_mul.mp hℓc with hℓc1 | hℓv2
            · rcases hℓ.dvd_mul.mp hℓc1 with hℓc2 | hℓs
              · rcases hℓ.dvd_mul.mp hℓc2 with hℓ2g | hℓq1
                · rcases hℓ.dvd_mul.mp hℓ2g with hℓ2 | hℓg
                  · have h2_q1 : 2 ∣ q₀ - 1 := by have := Nat.odd_iff.mp hq₀_odd; omega
                    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hℓ2 h2_q1) _) _) _) _) _
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                      (dvd_mul_of_dvd_right (hrad_g_dvd ℓ hℓ hℓg) q₀) _) _
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓq1 _) _) _) _) _
              · have hℓ_d : ℓ ∈ P.index.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hℓ, dvd_mul_of_dvd_left hℓs (P.u ^ 2), (index_pos_p2 P).ne'⟩
                have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_rad _) _
            · have hℓv : ℓ ∣ P.v := hℓ.dvd_of_dvd_pow hℓv2
              rw [← hv_split] at hℓv
              rcases hℓ.dvd_mul.mp hℓv with hℓrp | hℓvr
              · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow hℓrp) _) _
              · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hℓvr _) _
        · simp only [a, b, c, Fin.cases_succ, hj, ↓reduceIte, one_mul] at hℓj
          rcases hℓ.dvd_mul.mp hℓj with hℓb | hℓc
          · rcases hℓ.dvd_mul.mp hℓb with hℓq1 | hℓσ
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (dvd_trans hℓq1 (Finset.dvd_prod_of_mem (fun j' ↦ q j' - 1)
                  (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))) _) _) _) _
            · have hσ_d := sigma_other_dvd_index_p2 P hα1 (hq_m i₀) (hq_m j) (fun h ↦ hj (hq_inj h)) hp_dvd
              have hℓ_d : ℓ ∈ P.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓσ hσ_d, (index_pos_p2 P).ne'⟩
              have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_rad _) _
          · have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x)
              (Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans (hℓ.dvd_of_dvd_pow hℓc)
                (Nat.dvd_of_mem_primeFactors (hq_d j)), (index_pos_p2 P).ne'⟩)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_rad _) _
    have hpred_le : ∏ j ∈ Finset.univ.erase i₀, (q j - 1) ≤ R' :=
      Finset.prod_le_prod fun j _ ↦ Nat.sub_le (q j) 1
    have h2 : M_rad ≤ a₀' * (q₀ - 1) * R' * r * (q₀ * R') * (r * v_rem) := by
      dsimp only [M_rad]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpred_le) (Nat.sub_le r 1)))
    calc
      r ^ er * R_joint ≤ r ^ er * (a₀' * (q₀ - 1) * R' * r * (q₀ * R') * (r * v_rem)) :=
        Nat.mul_le_mul_left _ (le_trans h1 h2)
      _ = a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * (r ^ er * v_rem) := by ring
      _ = a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * P.v := by rw [hv_split]
  have hGR_sq : r ^ (2 * er) * (G ^ 2 * R_joint ^ 2) < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) * r ^ 4 :=
    gr_sq_extra_lt_p2 hg_pos hq₀_p.pos hq₀_ge3 hR'_pos P.hs_pos P.hv_pos hr_p.pos
      rfl rfl rfl h3g_lt habc2_eq hA_eq hR_mul_le
  have hmain := hbound a b c (fun i ↦ (htriplets i).1) (fun i ↦ (htriplets i).2.1)
    (fun i ↦ (htriplets i).2.2.1) (fun i ↦ (htriplets i).2.2.2) hne'
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hP_rest_pos : 0 < P_rest := Finset.prod_pos fun j _ ↦ pow_pos (Nat.cast_pos.mpr (hq_p j).pos) _
  have hc_split : (∏ i : Fin (k + 1), (c i : ℝ)) = (r : ℝ) ^ (2 * er + 1) * ((c₀' : ℝ) * P_rest) := by
    rw [Fin.prod_univ_succ]
    simp only [c, Fin.cases_zero, Fin.cases_succ, Nat.cast_pow]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin k ↦ ((if j = i₀ then c₀' else q j ^ (2 * e j + 1) : ℕ) : ℝ))
      (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne_j : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    simp only [hne_j, ↓reduceIte, Nat.cast_pow]
  rw [hc_split] at hmain
  have hb_lt_c : (r : ℝ) ^ (2 * er + 1) * ((b₀' : ℝ) * P_rest) <
      (r : ℝ) ^ (2 * er + 1) * ((c₀' : ℝ) * P_rest) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : b₀' < c₀')) hP_rest_pos)
      (pow_pos (Nat.cast_pos.mpr hr_p.pos) _)
  have h1_sub_pos : (0 : ℝ) < 1 - 1 / (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [sub_pos, div_lt_one hN_pos]; linarith
  have hstep_b : ((r : ℝ) ^ (2 * er + 1) * ((b₀' : ℝ) * P_rest)) ^ (1 - 1 / (N : ℝ)) < C * (R_joint : ℝ) :=
    lt_of_lt_of_le (Real.rpow_lt_rpow (by positivity) hb_lt_c h1_sub_pos) hmain
  have hpow2N := pow_lt_pow_left₀ hstep_b (by positivity) (by omega : 2 * N ≠ 0)
  have hL2N : (((r : ℝ) ^ (2 * er + 1) * ((b₀' : ℝ) * P_rest)) ^ (1 - 1 / (N : ℝ))) ^ (2 * N) =
      (r : ℝ) ^ ((2 * N - 2) * (2 * er + 1)) * (b₀' : ℝ) ^ (2 * N - 2) * P_rest ^ (2 * N - 2) := by
    rw [← Real.rpow_natCast (_ ^ _) (2 * N), ← Real.rpow_mul (by positivity)]
    have hexp : (1 - 1 / (N : ℝ)) * ((2 * N : ℕ) : ℝ) = ((2 * N - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]; push_cast; field_simp [hN_pos.ne']
    rw [hexp, Real.rpow_natCast, mul_pow, mul_pow, ← pow_mul, mul_comm (2 * er + 1) (2 * N - 2), mul_assoc]
  rw [hL2N, mul_pow] at hpow2N
  have hG_le : (G : ℝ) ^ (2 * N - 2) ≤ (G : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by omega)
  have hGR_N : ((r : ℝ) ^ (2 * er) * ((G : ℝ) ^ 2 * (R_joint : ℝ) ^ 2)) ^ N <
      ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e₀ + 6) * (r : ℝ) ^ 4) ^ N :=
    pow_lt_pow_left₀ (by exact_mod_cast hGR_sq) (by positivity) (by omega)
  have hG_b : (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e₀ + 1)) = (G : ℝ) ^ (2 * N - 2) * (b₀' : ℝ) ^ (2 * N - 2) := by
    have hnat : q₀ ^ ((2 * N - 2) * (2 * e₀ + 1)) = G ^ (2 * N - 2) * b₀' ^ (2 * N - 2) := by
      rw [← mul_pow, hB_eq]; dsimp only [B₀]; rw [← pow_mul, mul_comm]
    exact_mod_cast hnat
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
  have hG_rpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  calc
    (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e₀ + 1)) * P_rest ^ (2 * N - 2) *
        (r : ℝ) ^ ((2 * N - 2) * (2 * er + 1) + 2 * N * er)
        = (G : ℝ) ^ (2 * N - 2) * (r : ℝ) ^ (2 * N * er) *
            ((r : ℝ) ^ ((2 * N - 2) * (2 * er + 1)) * (b₀' : ℝ) ^ (2 * N - 2) * P_rest ^ (2 * N - 2)) := by
          rw [hG_b, pow_add]; ring
    _ ≤ (G : ℝ) ^ (2 * N) * (r : ℝ) ^ (2 * N * er) *
          ((r : ℝ) ^ ((2 * N - 2) * (2 * er + 1)) * (b₀' : ℝ) ^ (2 * N - 2) * P_rest ^ (2 * N - 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG_le (by positivity)) (by positivity)
    _ < (G : ℝ) ^ (2 * N) * (r : ℝ) ^ (2 * N * er) * (C ^ (2 * N) * (R_joint : ℝ) ^ (2 * N)) :=
        mul_lt_mul_of_pos_left hpow2N (by positivity)
    _ = C ^ (2 * N) * ((r : ℝ) ^ (2 * er) * ((G : ℝ) ^ 2 * (R_joint : ℝ) ^ 2)) ^ N := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 2 * er * N = 2 * N * er by ring]; ring
    _ < C ^ (2 * N) * ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e₀ + 6) * (r : ℝ) ^ 4) ^ N :=
        mul_lt_mul_of_pos_left hGR_N (by positivity)
    _ = C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * e₀ + 6)) *
          (r : ℝ) ^ (4 * N) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 * e₀ + 6) N]; ring

/-- Cas A complet (`N = 38`, Percée 3F) sous `hJ : JointRadicalBoundStmt` SEUL :
`radical P.index < 16 * M ^ 6 ∧ n < B_fin`. -/
theorem lock_c_any_k_e0_two_extra_v_prime_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin (k + 1)) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ : Fin k) (r : ℕ),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 2 →
        r ∈ P.m.primeFactors →
        r ∉ P.index.primeFactors →
        q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly ≠ 0 →
        (radical P.index : ℝ) < 16 * M ^ 6 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_extra_jrb_pow2N_master hJ k 38 (by decide)
  set M : ℝ := max (max C (K (1 / 38))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 38) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_pos : 0 < K (1 / 38) := (hABC (1 / 38) (by norm_num)).1
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_p2 K hABC (Nat.ceil (16 * M ^ 6))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1, fun n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd he0 hr_m hr_nd hq0_dvd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set er : ℕ := P.m.factorization r
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_p2 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_p2 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have her_pos : 1 ≤ er := (hr_p.dvd_iff_one_le_factorization (m_pos_p2 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_p2 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * e i₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hrad_g_dvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ ∣ R' := by
    intro ℓ hℓ hℓg
    have hℓ_d : ℓ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓg hg_dvd_d, (index_pos_p2 P).ne'⟩
    have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
    have hℓ_ne : ℓ ≠ q₀ := fun heq ↦ hℓ.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hℓg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hℓ hq₀_p).mpr hℓ_ne).dvd_of_dvd_mul_left hℓ_rad
  have hEq3F := hmaster n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd hne
  dsimp only at hEq3F
  have hEq1 := alpha_one_eq1_cofactor_abc_bound K hABC 38 (by decide) P hq₀_p hq₀_ge3 hg_pos hR'_pos
    hσ_eq_gp hrad_g_dvd
  have hEq3F' : (q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74) <
      C ^ 76 * (g : ℝ) ^ 38 * (R' : ℝ) ^ 152 * (q₀ : ℝ) ^ 380 * (r : ℝ) ^ 152 := by
    have he0' : P.m.factorization (q i₀) = 2 := he0
    rw [he0'] at hEq3F
    rw [show (2 * 38 - 2) * (2 * 2 + 1) = 370 by decide, show 2 * 38 - 2 = 74 by decide,
      show 2 * 38 = 76 by decide, show 4 * 38 = 152 by decide,
      show 38 * (2 * 2 + 6) = 380 by decide,
      show 74 * (2 * P.m.factorization r + 1) + 76 * P.m.factorization r = 224 * er + 74 by
        dsimp only [er]; ring] at hEq3F
    exact hEq3F
  have hEq1' : (g : ℝ) ^ 38 < K (1 / 38) ^ 38 * (R' : ℝ) ^ 39 * (q₀ : ℝ) ^ 44 := by
    have he0' : e i₀ = 2 := he0
    rw [he0'] at hEq1; norm_num only at hEq1; exact hEq1
  have hC76K38 : C ^ 76 * K (1 / 38) ^ 38 ≤ M ^ 114 := by
    calc
      C ^ 76 * K (1 / 38) ^ 38 ≤ M ^ 76 * M ^ 38 :=
        mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM 76) (pow_le_pow_left₀ hK_pos.le hKM 38)
          (by positivity) (by positivity)
      _ = M ^ 114 := by rw [← pow_add]
  have hcomb : (q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74) <
      M ^ 114 * (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152 := by
    have hR'_rpos : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
    have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
    have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
    calc
      (q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74)
          < C ^ 76 * (g : ℝ) ^ 38 * (R' : ℝ) ^ 152 * (q₀ : ℝ) ^ 380 * (r : ℝ) ^ 152 := hEq3F'
      _ < C ^ 76 * (K (1 / 38) ^ 38 * (R' : ℝ) ^ 39 * (q₀ : ℝ) ^ 44) *
            (R' : ℝ) ^ 152 * (q₀ : ℝ) ^ 380 * (r : ℝ) ^ 152 := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left hEq1' (by positivity)) (by positivity)) (by positivity)) (by positivity)
      _ = (C ^ 76 * K (1 / 38) ^ 38) * (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152 := by ring
      _ ≤ M ^ 114 * (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC76K38 (by positivity)) (by positivity)) (by positivity)
  have hq0_lt_r : (q₀ : ℝ) < 2 * (r : ℝ) ^ (2 * er) := by
    exact_mod_cast q0_lt_two_mul_r_pow_p2 hr_p hq0_dvd
  have hq0_73 : (q₀ : ℝ) ^ 73 < (2 : ℝ) ^ 73 * (r : ℝ) ^ (146 * er) := by
    have h := pow_lt_pow_left₀ hq0_lt_r (Nat.cast_nonneg _) (by decide : 73 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 2 * er * 73 = 146 * er by ring] using h
  have hr_low : (r : ℝ) ^ (146 * er) * (r : ℝ) ^ 152 ≤ (r : ℝ) ^ (224 * er + 74) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by omega)
  have hP_low : (R' : ℝ) ^ 19 * (R' : ℝ) ^ 191 ≤ P_rest ^ 74 := by
    rw [← pow_add]; dsimp only [R', P_rest]; push_cast
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
  have hrad_lt : (radical P.index : ℝ) < 16 * M ^ 6 := by
    have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
    have hpos_f : (0 : ℝ) < (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152 := by
      have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
      have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
      have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
      positivity
    have hL : (radical P.index : ℝ) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) <
        (2 : ℝ) ^ 73 * ((q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74)) := by
      rw [hrad_r, mul_pow]
      have h1 : (q₀ : ℝ) ^ 19 * (R' : ℝ) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) =
          (q₀ : ℝ) ^ 370 * ((R' : ℝ) ^ 19 * (R' : ℝ) ^ 191) * ((q₀ : ℝ) ^ 73 * (r : ℝ) ^ 152) := by ring
      rw [h1]
      have h2 : (q₀ : ℝ) ^ 73 * (r : ℝ) ^ 152 < (2 : ℝ) ^ 73 * (r : ℝ) ^ (224 * er + 74) := by
        calc
          (q₀ : ℝ) ^ 73 * (r : ℝ) ^ 152
              < ((2 : ℝ) ^ 73 * (r : ℝ) ^ (146 * er)) * (r : ℝ) ^ 152 :=
            mul_lt_mul_of_pos_right hq0_73 (pow_pos (Nat.cast_pos.mpr hr_p.pos) 152)
          _ = (2 : ℝ) ^ 73 * ((r : ℝ) ^ (146 * er) * (r : ℝ) ^ 152) := by ring
          _ ≤ (2 : ℝ) ^ 73 * (r : ℝ) ^ (224 * er + 74) :=
            mul_le_mul_of_nonneg_left hr_low (by positivity)
      calc
        (q₀ : ℝ) ^ 370 * ((R' : ℝ) ^ 19 * (R' : ℝ) ^ 191) * ((q₀ : ℝ) ^ 73 * (r : ℝ) ^ 152)
            < (q₀ : ℝ) ^ 370 * ((R' : ℝ) ^ 19 * (R' : ℝ) ^ 191) * ((2 : ℝ) ^ 73 * (r : ℝ) ^ (224 * er + 74)) := by
              have hq0_p' : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
              have hR'_p' : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
              exact mul_lt_mul_of_pos_left h2 (by positivity)
        _ ≤ (q₀ : ℝ) ^ 370 * P_rest ^ 74 * ((2 : ℝ) ^ 73 * (r : ℝ) ^ (224 * er + 74)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_low (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ 73 * ((q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74)) := by ring
    have hlt : (radical P.index : ℝ) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) <
        (16 * M ^ 6) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) := by
      have h2le : (2 : ℝ) ^ 73 ≤ (16 : ℝ) ^ 19 := by norm_num
      calc
        (radical P.index : ℝ) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152)
            < (2 : ℝ) ^ 73 * ((q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74)) := hL
        _ < (2 : ℝ) ^ 73 * (M ^ 114 * (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) :=
            mul_lt_mul_of_pos_left hcomb (by positivity)
        _ = ((2 : ℝ) ^ 73 * M ^ 114) * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) := by ring
        _ ≤ (16 * M ^ 6) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) := by
            rw [mul_pow, ← pow_mul, show 6 * 19 = 114 by decide]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
    exact lt_of_pow_lt_pow_left₀ 19 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_f.le)
  have hrad_ceil : radical P.index ≤ Nat.ceil (16 * M ^ 6) :=
    Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _))
  exact ⟨hrad_lt, hB_fin n hodd hperf P hrad_ceil⟩

end Probe2
"""


def run_probe(name: str, code: str) -> bool:
    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=code,
        text=True,
        capture_output=True,
        cwd="/home/pg/projects/perfect-number",
    )
    dt = time.monotonic() - t0
    if res.returncode == 0:
        print(f"[PASS] {name} ({dt:.2f}s, exit 0, 0 warning, 0 sorry)")
        return True
    print(f"[FAIL] {name} ({dt:.2f}s, exit {res.returncode})")
    if res.stdout:
        print("STDOUT:\n" + res.stdout[:4000])
    if res.stderr:
        print("STDERR:\n" + res.stderr[:4000])
    return False


def main() -> None:
    ok = True
    for name, code in [("SONDE 1 (Bloc 1 — Modulaire 3F-Mod + B.1 + T17 + anti-spoof)", PROBE_1),
                       ("SONDE 2 (Bloc 2 — Cas A Percée 3F Fin (k+1), N = 38)", PROBE_2)]:
        ok = run_probe(name, code) and ok
    if not ok:
        sys.exit(1)
    print("Sondes 1–2 : 100 % PASS !")


if __name__ == "__main__":
    main()
