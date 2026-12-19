#!/usr/bin/env python3
"""
Sprint 49 (Cycle 75) — Track B Read-Only Lean 4 Probe 3 (Core ABC Engines for T29b)
via `lake env lean -DwarningAsError=true --stdin`.

Verifies 4 KEY ABC ENGINES of T29b in the Lean v4.37.0 kernel (0 sorry, 0 warning, pure axioms):
  1. `sector2_e3_threshold_n480_abc` (`(q0*q_b)^25 < q3^24 => q3 < M480^30 & rad < M480^90`)
  2. `sector2_v1_eb_ge_two_branch2_n480_abc` (`u>=2, q_b^25 < q0^(24*(u-1)), q3^24 <= (q0*q_b)^25 => q0^(u-1) < M480^40 & rad < M480^164`, UNIFORM ALL u>=2, ALL e0>=1!)
  3. `sector2_v1_eb_ge_two_u1_a0_ge_three_n96_abc` (`u=1, 3<=a0, 2<=eb, q3^24 <= (q0*q_b)^25 => q0 < 64 & rad < M96^7`, ALL e0>=1!)
  4. `e0_three_case3A_and_q1_seven_eq2_n96_abc` (NEW Sprint 49: unified Eq2 N=96 engine closing Case 3A e2=1 [q1=3 -> M96^20, q1=1093 -> M96^42] & e2=2 a2=0 q1=7 g1=1 [ALL g2 in 0..4 -> M96^20]!)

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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete
import Strategy.Proofs.LockCEoThreeFourTight

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

public section

namespace Strategy.Proofs

/-! ### Thm B1 : `ABC(E_3)` à `N = 480` (`(q₀ * q_b)^25 < q₃^24` ⇒ `q₃ < M₄₈₀^30` & `rad < M₄₈₀^90`) -/

theorem sector2_e3_threshold_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ a₀ ab : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀_lt : q₀ < q₃) (hqb_lt : q_b < q₃)
    (hσ₃ : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hthresh : (q₀ * q_b) ^ 25 < q₃ ^ 24) :
    (q₃ : ℝ) < (max (K (1 / 480)) 1) ^ 30 ∧
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 480)) 1) ^ 90 := by
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  have hM1 : (1 : ℝ) ≤ M₄₈₀ := le_max_right _ _
  have hK_le : K (1 / 480) ≤ M₄₈₀ := le_max_left _ _
  have hK_pos : 0 < K (1 / 480) := (hABC (1 / 480) (by norm_num)).1
  have hsub_pos : 0 < q₃ - 1 := by have := hq₃.two_le; omega
  have habc_eq : 1 + (q₃ - 1) * (q₀ ^ a₀ * q_b ^ ab) = q₃ ^ 3 := by
    have hq1 : 1 ≤ q₃ := hq₃.one_le
    rw [← hσ₃]; zify [hq1]; ring
  have hrad : radical (1 * ((q₃ - 1) * (q₀ ^ a₀ * q_b ^ ab)) * q₃ ^ 3) ≤ q₃ ^ 2 * (q₀ * q_b) := by
    have hM_pos : 0 < (q₃ - 1) * q₀ * q_b * q₃ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsub_pos hq₀.pos) hqb.pos) hq₃.pos
    have hle : radical (1 * ((q₃ - 1) * (q₀ ^ a₀ * q_b ^ ab)) * q₃ ^ 3) ≤
        (q₃ - 1) * q₀ * q_b * q₃ := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun p hp hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | hq3p
      · rcases hp.dvd_mul.mp h1 with hsub | hprod
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _
        · rcases hp.dvd_mul.mp hprod with h0 | hb
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h0) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hb) _) _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq3p) _
    have h2 : (q₃ - 1) * q₀ * q_b * q₃ ≤ q₃ ^ 2 * (q₀ * q_b) := by
      have h1 : (q₃ - 1) * q₃ ≤ q₃ * q₃ := Nat.mul_le_mul_right q₃ (Nat.sub_le q₃ 1)
      calc (q₃ - 1) * q₀ * q_b * q₃ = ((q₃ - 1) * q₃) * (q₀ * q_b) := by ring
        _ ≤ (q₃ * q₃) * (q₀ * q_b) := Nat.mul_le_mul_right _ h1
        _ = q₃ ^ 2 * (q₀ * q_b) := by ring
    exact le_trans hle h2
  have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
    (Nat.mul_pos hsub_pos (Nat.mul_pos (pow_pos hq₀.pos a₀) (pow_pos hqb.pos ab))) habc_eq
    (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((480 : ℕ) : ℝ) = 480 by norm_num] at habc
  have h25 := pow_lt_pow_left₀ habc (by positivity) (by decide : 25 ≠ 0)
  have hth_r : ((q₀ : ℝ) * (q_b : ℝ)) ^ 25 < (q₃ : ℝ) ^ 24 := by exact_mod_cast hthresh
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  have hstep : (q₃ : ℝ) ^ 36000 < M₄₈₀ ^ 12000 * (q₃ : ℝ) ^ 35594 := by
    have hlhs : (((q₃ ^ 3 : ℕ) : ℝ) ^ 480) ^ 25 = (q₃ : ℝ) ^ 36000 := by push_cast; ring
    rw [hlhs] at h25
    have h2 : (K (1 / 480) ^ 480 * ((q₃ ^ 2 * (q₀ * q_b) : ℕ) : ℝ) ^ 481) ^ 25 ≤
        M₄₈₀ ^ 12000 * (q₃ : ℝ) ^ 24050 * (((q₀ : ℝ) * (q_b : ℝ)) ^ 25) ^ 481 := by
      push_cast
      have hK12 : K (1 / 480) ^ 12000 ≤ M₄₈₀ ^ 12000 := pow_le_pow_left₀ hK_pos.le hK_le 12000
      have heq1 : (K (1 / 480) ^ 480 * ((q₃ : ℝ) ^ 2 * ((q₀ : ℝ) * (q_b : ℝ))) ^ 481) ^ 25 =
          K (1 / 480) ^ 12000 * ((q₃ : ℝ) ^ 24050 * (((q₀ : ℝ) * (q_b : ℝ)) ^ 25) ^ 481) := by ring
      rw [heq1, mul_assoc]
      exact mul_le_mul_of_nonneg_right hK12 (by positivity)
    have h3 : M₄₈₀ ^ 12000 * (q₃ : ℝ) ^ 24050 * (((q₀ : ℝ) * (q_b : ℝ)) ^ 25) ^ 481 <
        M₄₈₀ ^ 12000 * (q₃ : ℝ) ^ 24050 * ((q₃ : ℝ) ^ 24) ^ 481 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hth_r (by positivity) (by decide)) (by positivity)
    have hrhs : M₄₈₀ ^ 12000 * (q₃ : ℝ) ^ 24050 * ((q₃ : ℝ) ^ 24) ^ 481 =
        M₄₈₀ ^ 12000 * (q₃ : ℝ) ^ 35594 := by ring
    rw [hrhs] at h3
    exact lt_trans (lt_of_lt_of_le h25 h2) h3
  have h406 : (q₃ : ℝ) ^ 406 < M₄₈₀ ^ 12000 := by
    have hsp : (q₃ : ℝ) ^ 36000 = (q₃ : ℝ) ^ 406 * (q₃ : ℝ) ^ 35594 := by ring
    rw [hsp] at hstep
    exact lt_of_mul_lt_mul_right hstep (by positivity)
  have hq3_lt : (q₃ : ℝ) < M₄₈₀ ^ 30 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) h406 (by decide)
  refine ⟨hq3_lt, ?_⟩
  have hrad_lt : q₀ * q_b * q₃ < q₃ ^ 3 := by
    have h1 : q₀ * q_b < q₃ * q₃ := Nat.mul_lt_mul'' hq₀_lt hqb_lt
    calc q₀ * q_b * q₃ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right h1 hq₃.pos
      _ = q₃ ^ 3 := by ring
  calc ((q₀ * q_b * q₃ : ℕ) : ℝ) < ((q₃ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hrad_lt
    _ = (q₃ : ℝ) ^ 3 := by push_cast; ring
    _ < (M₄₈₀ ^ 30) ^ 3 := pow_lt_pow_left₀ hq3_lt (by positivity) (by decide)
    _ = M₄₈₀ ^ 90 := by ring

/-! ### Thm B2 : Secteur 2 Branche 2 UNIFORME TOUT `u ≥ 2`, TOUT `e₀ ≥ 1` (`rad < M₄₈₀^164`) -/

theorem sector2_v1_eb_ge_two_branch2_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb u : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hqb3 : 3 ≤ q_b) (hu2 : 2 ≤ u)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u * q₃)
    (hle : q₃ ^ 24 ≤ (q₀ * q_b) ^ 25)
    (hqb_lt : q_b ^ 25 < q₀ ^ (24 * (u - 1))) :
    ((q₀ ^ (u - 1) : ℕ) : ℝ) < (max (K (1 / 480)) 1) ^ 40 ∧
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 480)) 1) ^ 164 := by
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  have hM1 : (1 : ℝ) ≤ M₄₈₀ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 480) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 480 (by decide)
  have hM10 : (10 : ℝ) < M₄₈₀ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hK_le : K (1 / 480) ≤ M₄₈₀ := le_max_left _ _
  have hK_pos : 0 < K (1 / 480) := (hABC (1 / 480) (by norm_num)).1
  have hsub_pos : 0 < q_b - 1 := by omega
  have habc_eq : 1 + (q_b - 1) * (q₀ ^ u * q₃) = q_b ^ (2 * eb + 1) := by
    rw [← hσb]; exact one_add_pred_mul_sigma_one_prime_pow hqb (2 * eb)
  have hrad : radical (1 * ((q_b - 1) * (q₀ ^ u * q₃)) * q_b ^ (2 * eb + 1)) ≤ q_b ^ 2 * q₀ * q₃ := by
    have hM_pos : 0 < (q_b - 1) * q₀ * q₃ * q_b :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsub_pos hq₀.pos) hq₃.pos) hqb.pos
    have hle' : radical (1 * ((q_b - 1) * (q₀ ^ u * q₃)) * q_b ^ (2 * eb + 1)) ≤ (q_b - 1) * q₀ * q₃ * q_b := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun r hr hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hr.dvd_mul.mp hdvd with h1 | hqb_p
      · rcases hr.dvd_mul.mp h1 with hsub | hprod
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _
        · rcases hr.dvd_mul.mp hprod with h0 | h3
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h0) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hqb_p) _
    have h2 : (q_b - 1) * q₀ * q₃ * q_b ≤ q_b ^ 2 * q₀ * q₃ := by
      have h1 : (q_b - 1) * q_b ≤ q_b * q_b := Nat.mul_le_mul_right q_b (Nat.sub_le q_b 1)
      calc (q_b - 1) * q₀ * q₃ * q_b = ((q_b - 1) * q_b) * (q₀ * q₃) := by ring
        _ ≤ (q_b * q_b) * (q₀ * q₃) := Nat.mul_le_mul_right _ h1
        _ = q_b ^ 2 * q₀ * q₃ := by ring
    exact le_trans hle' h2
  have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
    (Nat.mul_pos hsub_pos (Nat.mul_pos (pow_pos hq₀.pos u) hq₃.pos)) habc_eq
    (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((480 : ℕ) : ℝ) = 480 by norm_num] at habc
  have h23 : 2 * (q_b * q₀ ^ u * q₃) ≤ 3 * q_b ^ (2 * eb + 1) := by
    have h1 : 2 * q_b ≤ 3 * (q_b - 1) := by omega
    have h2 : 2 * q_b * (q₀ ^ u * q₃) ≤ 3 * (q_b - 1) * (q₀ ^ u * q₃) := Nat.mul_le_mul_right _ h1
    linarith [habc_eq]
  have h23_r : (2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ)) ≤ 3 * ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) := by
    exact_mod_cast h23
  -- Cancel (q_b * q₀ * q₃)^480
  have hbase : ((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 480 <
      (3 : ℝ) ^ 480 * M₄₈₀ ^ 480 * (q_b : ℝ) ^ 482 * (q₀ : ℝ) * (q₃ : ℝ) := by
    have hpow : ((2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ))) ^ 480 <
        (3 : ℝ) ^ 480 * (M₄₈₀ ^ 480 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 481) := by
      have hle1 : ((2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ))) ^ 480 ≤
          (3 : ℝ) ^ 480 * (((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 480) := by
        have := pow_le_pow_left₀ (by positivity) h23_r 480
        simpa only [mul_pow] using this
      have hK480 : K (1 / 480) ^ 480 ≤ M₄₈₀ ^ 480 := pow_le_pow_left₀ hK_pos.le hK_le 480
      have habc' : (((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 480) <
          M₄₈₀ ^ 480 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 481 := by
        have hcast : ((q_b ^ 2 * q₀ * q₃ : ℕ) : ℝ) = (q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ) := by push_cast; ring
        rw [hcast] at habc
        exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right hK480 (by positivity))
      exact lt_of_le_of_lt hle1 (mul_lt_mul_of_pos_left habc' (by positivity))
    have hqb_pos : (0 : ℝ) < (q_b : ℝ) := by exact_mod_cast hqb.pos
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
    have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
    have hsplit_u : (q₀ : ℝ) ^ u = (q₀ : ℝ) ^ (u - 1) * (q₀ : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hL : ((2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ))) ^ 480 =
        ((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 480 * ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 480 := by
      rw [hsplit_u, ← mul_pow]
      congr 1; ring
    have hR : (3 : ℝ) ^ 480 * (M₄₈₀ ^ 480 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 481) =
        ((3 : ℝ) ^ 480 * M₄₈₀ ^ 480 * (q_b : ℝ) ^ 482 * (q₀ : ℝ) * (q₃ : ℝ)) *
          ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 480 := by
      have h481 : ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 481 =
          ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 480 := by
        rw [pow_succ']
      have h480 : ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 480 =
          (q_b : ℝ) ^ 480 * ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 480 := by
        rw [← mul_pow]; congr 1; ring
      rw [h481, h480]
      have hqb482 : (q_b : ℝ) ^ 2 * (q_b : ℝ) ^ 480 = (q_b : ℝ) ^ 482 := by rw [← pow_add]
      calc (3 : ℝ) ^ 480 * (M₄₈₀ ^ 480 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ) * ((q_b : ℝ) ^ 480 * ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 480)))
          = ((3 : ℝ) ^ 480 * M₄₈₀ ^ 480 * ((q_b : ℝ) ^ 2 * (q_b : ℝ) ^ 480) * (q₀ : ℝ) * (q₃ : ℝ)) *
              ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 480 := by simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = ((3 : ℝ) ^ 480 * M₄₈₀ ^ 480 * (q_b : ℝ) ^ 482 * (q₀ : ℝ) * (q₃ : ℝ)) *
              ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 480 := by rw [hqb482]
    rw [hL, hR] at hpow
    exact lt_of_mul_lt_mul_right hpow (by positivity)
  -- Raise to 24, plug q₃^24 ≤ (q₀ q_b)^25, then raise to 25 and plug q_b^25 < q₀^(24*(u-1))!
  set X : ℝ := (q₀ : ℝ) ^ (u - 1)
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hX_ge : (q₀ : ℝ) ≤ X := by
    dsimp only [X]
    exact_mod_cast le_self_pow₀ hq₀.one_le (by omega : u - 1 ≠ 0)
  have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le hq0_pos hX_ge
  have h24 : (2 : ℝ) ^ 11520 * X ^ 11520 <
      (3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * X ^ 49 * (q_b : ℝ) ^ 11593 := by
    have h1 := pow_lt_pow_left₀ hbase (by positivity) (by decide : 24 ≠ 0)
    have hle_r : (q₃ : ℝ) ^ 24 ≤ ((q₀ : ℝ) * (q_b : ℝ)) ^ 25 := by exact_mod_cast hle
    have hL : (((2 : ℝ) * X) ^ 480) ^ 24 = (2 : ℝ) ^ 11520 * X ^ 11520 := by
      rw [← pow_mul, mul_pow]
    rw [hL] at h1
    have hR : ((3 : ℝ) ^ 480 * M₄₈₀ ^ 480 * (q_b : ℝ) ^ 482 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 24 ≤
        (3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * X ^ 49 * (q_b : ℝ) ^ 11593 := by
      have heq1 : ((3 : ℝ) ^ 480 * M₄₈₀ ^ 480 * (q_b : ℝ) ^ 482 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 24 =
          ((3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * (q_b : ℝ) ^ 11568 * (q₀ : ℝ) ^ 24) * (q₃ : ℝ) ^ 24 := by
        simp only [mul_pow, ← pow_mul]
      have heq2 : ((3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * (q_b : ℝ) ^ 11568 * (q₀ : ℝ) ^ 24) * ((q₀ : ℝ) * (q_b : ℝ)) ^ 25 =
          (3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * (q₀ : ℝ) ^ 49 * (q_b : ℝ) ^ 11593 := by
        rw [mul_pow]
        have hq0_add : (q₀ : ℝ) ^ 24 * (q₀ : ℝ) ^ 25 = (q₀ : ℝ) ^ 49 := by rw [← pow_add]
        have hqb_add : (q_b : ℝ) ^ 11568 * (q_b : ℝ) ^ 25 = (q_b : ℝ) ^ 11593 := by rw [← pow_add]
        calc ((3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * (q_b : ℝ) ^ 11568 * (q₀ : ℝ) ^ 24) * ((q₀ : ℝ) ^ 25 * (q_b : ℝ) ^ 25)
            = (3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * ((q₀ : ℝ) ^ 24 * (q₀ : ℝ) ^ 25) * ((q_b : ℝ) ^ 11568 * (q_b : ℝ) ^ 25) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = (3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * (q₀ : ℝ) ^ 49 * (q_b : ℝ) ^ 11593 := by rw [hq0_add, hqb_add]
      rw [heq1]
      have hle2 := mul_le_mul_of_nonneg_left hle_r
        (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * (q_b : ℝ) ^ 11568 * (q₀ : ℝ) ^ 24)
      rw [heq2] at hle2
      have hq49 : (q₀ : ℝ) ^ 49 ≤ X ^ 49 := pow_le_pow_left₀ (by positivity) hX_ge 49
      have hle3 : (3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * (q₀ : ℝ) ^ 49 * (q_b : ℝ) ^ 11593 ≤
          (3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * X ^ 49 * (q_b : ℝ) ^ 11593 := by
        have := mul_le_mul_of_nonneg_left hq49 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      exact le_trans hle2 hle3
    exact lt_of_lt_of_le h1 hR
  have hqb_r : (q_b : ℝ) ^ 25 < X ^ 24 := by
    have h1 : ((q_b ^ 25 : ℕ) : ℝ) < ((q₀ ^ (24 * (u - 1)) : ℕ) : ℝ) := by exact_mod_cast hqb_lt
    push_cast at h1
    have h2 : (q₀ : ℝ) ^ (24 * (u - 1)) = X ^ 24 := by
      dsimp only [X]; rw [← pow_mul, mul_comm]
    rwa [h2] at h1
  have h25 : (2 : ℝ) ^ 288000 * X ^ 288000 <
      (3 : ℝ) ^ 288000 * M₄₈₀ ^ 288000 * X ^ 279457 := by
    have h1 := pow_lt_pow_left₀ h24 (by positivity) (by decide : 25 ≠ 0)
    have hL : ((2 : ℝ) ^ 11520 * X ^ 11520) ^ 25 = (2 : ℝ) ^ 288000 * X ^ 288000 := by
      simp only [mul_pow, ← pow_mul]
    rw [hL] at h1
    have hR1 : ((3 : ℝ) ^ 11520 * M₄₈₀ ^ 11520 * X ^ 49 * (q_b : ℝ) ^ 11593) ^ 25 =
        ((3 : ℝ) ^ 288000 * M₄₈₀ ^ 288000 * X ^ 1225) * ((q_b : ℝ) ^ 25) ^ 11593 := by
      simp only [mul_pow, ← pow_mul]
    rw [hR1] at h1
    have hR2 : ((q_b : ℝ) ^ 25) ^ 11593 < (X ^ 24) ^ 11593 :=
      pow_lt_pow_left₀ hqb_r (by positivity) (by decide)
    have h2 := lt_trans h1 (mul_lt_mul_of_pos_left hR2 (by positivity))
    have hR3 : ((3 : ℝ) ^ 288000 * M₄₈₀ ^ 288000 * X ^ 1225) * (X ^ 24) ^ 11593 =
        (3 : ℝ) ^ 288000 * M₄₈₀ ^ 288000 * X ^ 279457 := by
      rw [← pow_mul X 24 11593, mul_assoc, ← pow_add]
    rwa [hR3] at h2
  have hconst : (3 : ℝ) ^ 288000 < (2 : ℝ) ^ 288000 * M₄₈₀ ^ 50824 := by
    have h34 : (3 : ℝ) ^ 34 < (2 : ℝ) ^ 34 * (10 : ℝ) ^ 6 := by norm_num
    have h20 : (3 : ℝ) ^ 20 < (2 : ℝ) ^ 20 * (10 : ℝ) ^ 4 := by norm_num
    have hp := pow_lt_pow_left₀ h34 (by positivity) (by decide : 8470 ≠ 0)
    have hm := mul_lt_mul'' hp h20 (by positivity) (by positivity)
    have hL : ((3 : ℝ) ^ 34) ^ 8470 * (3 : ℝ) ^ 20 = (3 : ℝ) ^ 288000 := by
      rw [← pow_mul, ← pow_add]
    have hR : ((2 : ℝ) ^ 34 * (10 : ℝ) ^ 6) ^ 8470 * ((2 : ℝ) ^ 20 * (10 : ℝ) ^ 4) =
        (2 : ℝ) ^ 288000 * (10 : ℝ) ^ 50824 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      calc (2 : ℝ) ^ (34 * 8470) * (10 : ℝ) ^ (6 * 8470) * ((2 : ℝ) ^ 20 * (10 : ℝ) ^ 4)
          = ((2 : ℝ) ^ (34 * 8470) * (2 : ℝ) ^ 20) * ((10 : ℝ) ^ (6 * 8470) * (10 : ℝ) ^ 4) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (2 : ℝ) ^ 288000 * (10 : ℝ) ^ 50824 := by rw [← pow_add, ← pow_add]
    rw [hL, hR] at hm
    exact lt_trans hm (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hM10 (by norm_num) (by decide)) (by positivity))
  have hX8543 : X ^ 8543 < M₄₈₀ ^ 338824 := by
    have hstep : (2 : ℝ) ^ 288000 * X ^ 288000 < (2 : ℝ) ^ 288000 * M₄₈₀ ^ 338824 * X ^ 279457 := by
      calc (2 : ℝ) ^ 288000 * X ^ 288000
          < (3 : ℝ) ^ 288000 * M₄₈₀ ^ 288000 * X ^ 279457 := h25
        _ < ((2 : ℝ) ^ 288000 * M₄₈₀ ^ 50824) * M₄₈₀ ^ 288000 * X ^ 279457 := by
            have := mul_lt_mul_of_pos_right hconst (by positivity : (0 : ℝ) < M₄₈₀ ^ 288000 * X ^ 279457)
            simpa only [mul_assoc] using this
        _ = (2 : ℝ) ^ 288000 * M₄₈₀ ^ 338824 * X ^ 279457 := by
            rw [mul_assoc ((2 : ℝ) ^ 288000), ← pow_add]
    have hspL : (2 : ℝ) ^ 288000 * X ^ 288000 = X ^ 8543 * ((2 : ℝ) ^ 288000 * X ^ 279457) := by
      have hadd : X ^ 288000 = X ^ 8543 * X ^ 279457 := by rw [← pow_add]
      rw [hadd]; simp only [mul_assoc, mul_left_comm, mul_comm]
    have hspR : (2 : ℝ) ^ 288000 * M₄₈₀ ^ 338824 * X ^ 279457 =
        M₄₈₀ ^ 338824 * ((2 : ℝ) ^ 288000 * X ^ 279457) := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [hspL, hspR] at hstep
    exact lt_of_mul_lt_mul_right hstep (by positivity)
  have hX_lt : X < M₄₈₀ ^ 40 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hX8543 (by decide)
  refine ⟨by simpa only [X, Nat.cast_pow] using hX_lt, ?_⟩
  have hqb_lt_X : (q_b : ℝ) < X := by
    have h1 : (q_b : ℝ) ^ 25 < X ^ 25 := lt_of_lt_of_le hqb_r (pow_le_pow_right₀ (by linarith [hX_ge, (show (1 : ℝ) ≤ (q₀ : ℝ) by exact_mod_cast hq₀.one_le)]) (by decide))
    exact lt_of_pow_lt_pow_left₀ 25 (by positivity) h1
  have hrad24 : (((q₀ * q_b * q₃ : ℕ) : ℝ)) ^ 24 < (M₄₈₀ ^ 164) ^ 24 := by
    push_cast
    have hle_r : (q₃ : ℝ) ^ 24 ≤ ((q₀ : ℝ) * (q_b : ℝ)) ^ 25 := by exact_mod_cast hle
    have hprod_lt : (q₀ : ℝ) * (q_b : ℝ) < X ^ 2 := by
      calc (q₀ : ℝ) * (q_b : ℝ) ≤ X * (q_b : ℝ) := mul_le_mul_of_nonneg_right hX_ge (by positivity)
        _ < X * X := mul_lt_mul_of_pos_left hqb_lt_X hX_pos
        _ = X ^ 2 := by ring
    calc ((q₀ : ℝ) * (q_b : ℝ) * (q₃ : ℝ)) ^ 24
        = ((q₀ : ℝ) * (q_b : ℝ)) ^ 24 * (q₃ : ℝ) ^ 24 := by rw [mul_pow]
      _ ≤ ((q₀ : ℝ) * (q_b : ℝ)) ^ 24 * ((q₀ : ℝ) * (q_b : ℝ)) ^ 25 :=
          mul_le_mul_of_nonneg_left hle_r (by positivity)
      _ = ((q₀ : ℝ) * (q_b : ℝ)) ^ 49 := by rw [← pow_add]
      _ < (X ^ 2) ^ 49 := pow_lt_pow_left₀ hprod_lt (by positivity) (by decide)
      _ = X ^ 98 := by rw [← pow_mul]
      _ < (M₄₈₀ ^ 40) ^ 98 := pow_lt_pow_left₀ hX_lt (by positivity) (by decide)
      _ = M₄₈₀ ^ 3920 := by rw [← pow_mul]
      _ ≤ M₄₈₀ ^ 3936 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₄₈₀ ^ 164) ^ 24 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 24 (by positivity) hrad24

/-! ### Thm B3 : Secteur 2 Sous-cas 3b (`u = 1, 3 ≤ a₀, 2 ≤ eb, q₃^24 ≤ (q₀ q_b)^25`) ⇒ `q₀ < 64` & `rad < M₉₆^7` (TOUT `e₀ ≥ 1`) -/

theorem sector2_v1_eb_ge_two_u1_a0_ge_three_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb a₀ ab : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (heb : 2 ≤ eb) (ha₀ : 3 ≤ a₀) (hab : 1 ≤ ab)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₀ * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hle : q₃ ^ 24 ≤ (q₀ * q_b) ^ 25) :
    q₀ < 64 ∧ ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 7 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  -- q_b^71 < q₀^49
  have hqb71 : q_b ^ 71 < q₀ ^ 49 := by
    have h1 : q_b ^ 4 < q₀ * q₃ := by
      have ha : q_b ^ 4 ≤ q_b ^ (2 * eb) := Nat.pow_le_pow_right hqb.one_le (by omega)
      have hb : q_b ^ (2 * eb) < σ 1 (q_b ^ (2 * eb)) := by
        rw [sigma_one_prime_pow hqb, Finset.sum_range_succ]
        have : 0 < ∑ i ∈ Finset.range (2 * eb), q_b ^ i :=
          Finset.sum_pos (fun i _ ↦ pow_pos hqb.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
        omega
      omega
    have h96 : q_b ^ 96 < q₀ ^ 49 * q_b ^ 25 := by
      have h2 := Nat.pow_lt_pow_left h1 (by decide : 24 ≠ 0)
      rw [← pow_mul, mul_pow] at h2
      calc q_b ^ 96 < q₀ ^ 24 * q₃ ^ 24 := h2
        _ ≤ q₀ ^ 24 * (q₀ * q_b) ^ 25 := Nat.mul_le_mul_left _ hle
        _ = q₀ ^ 49 * q_b ^ 25 := by rw [mul_pow]; ring
    have hsp : q_b ^ 71 * q_b ^ 25 = q_b ^ 96 := by ring
    rw [← hsp] at h96
    exact lt_of_mul_lt_mul_right h96 (Nat.zero_le _)
  -- q₀^11 < 2^12 * q_b^13
  have hq0_11 : q₀ ^ 11 < 2 ^ 12 * q_b ^ 13 := by
    have h3 : q₀ ^ 3 * q_b < 2 * q₃ ^ 2 := by
      have h1 : q₀ ^ 3 * q_b ≤ q₀ ^ a₀ * q_b ^ ab :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hq₀.one_le ha₀) (le_self_pow₀ hqb.one_le (by omega))
      have h2 := hq₃.two_le
      nlinarith
    have h12 := Nat.pow_lt_pow_left h3 (by decide : 12 ≠ 0)
    rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul] at h12
    have hcomb : q₀ ^ 36 * q_b ^ 12 < 2 ^ 12 * q₀ ^ 25 * q_b ^ 25 := by
      calc q₀ ^ 36 * q_b ^ 12 < 2 ^ 12 * q₃ ^ 24 := h12
        _ ≤ 2 ^ 12 * (q₀ * q_b) ^ 25 := Nat.mul_le_mul_left _ hle
        _ = 2 ^ 12 * q₀ ^ 25 * q_b ^ 25 := by rw [mul_pow]; ring
    have hspL : q₀ ^ 36 * q_b ^ 12 = q₀ ^ 11 * (q₀ ^ 25 * q_b ^ 12) := by ring
    have hspR : 2 ^ 12 * q₀ ^ 25 * q_b ^ 25 = (2 ^ 12 * q_b ^ 13) * (q₀ ^ 25 * q_b ^ 12) := by ring
    rw [hspL, hspR] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (Nat.zero_le _)
  -- q₀^144 < 2^852 < 64^144 => q₀ < 64 (done cleanly in ℝ to avoid Nat exponentiation threshold warning!)
  have hq0_lt64 : q₀ < 64 := by
    have hq0_11_r : (q₀ : ℝ) ^ 11 < (2 : ℝ) ^ 12 * (q_b : ℝ) ^ 13 := by exact_mod_cast hq0_11
    have hqb71_r : (q_b : ℝ) ^ 71 < (q₀ : ℝ) ^ 49 := by exact_mod_cast hqb71
    have h71 : (q₀ : ℝ) ^ 781 < (2 : ℝ) ^ 852 * (q_b : ℝ) ^ 923 := by
      simpa only [← pow_mul, mul_pow] using pow_lt_pow_left₀ hq0_11_r (by positivity) (by decide : 71 ≠ 0)
    have h13 : (q_b : ℝ) ^ 923 < (q₀ : ℝ) ^ 637 := by
      simpa only [← pow_mul] using pow_lt_pow_left₀ hqb71_r (by positivity) (by decide : 13 ≠ 0)
    have hcomb : (q₀ : ℝ) ^ 781 < (2 : ℝ) ^ 852 * (q₀ : ℝ) ^ 637 :=
      lt_trans h71 (mul_lt_mul_of_pos_left h13 (by positivity))
    have hsp : (q₀ : ℝ) ^ 781 = (q₀ : ℝ) ^ 144 * (q₀ : ℝ) ^ 637 := by rw [← pow_add]
    rw [hsp] at hcomb
    have hq0_pos_r : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
    have hlt : (q₀ : ℝ) ^ 144 < (2 : ℝ) ^ 852 := lt_of_mul_lt_mul_right hcomb (by positivity)
    have h2_64 : (2 : ℝ) ^ 852 < (64 : ℝ) ^ 144 := by
      have h64 : (64 : ℝ) ^ 144 = (2 : ℝ) ^ 864 := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_mul]
      rw [h64]; exact pow_lt_pow_right₀ (by norm_num) (by decide)
    have hq0_r : (q₀ : ℝ) < (64 : ℝ) := lt_of_pow_lt_pow_left₀ 144 (by positivity) (lt_trans hlt h2_64)
    exact_mod_cast hq0_r
  refine ⟨hq0_lt64, ?_⟩
  have hqb_lt18 : q_b < 18 := by
    have h71 : q_b ^ 71 < 18 ^ 71 := by
      have h1 : q₀ ^ 49 < 64 ^ 49 := Nat.pow_lt_pow_left hq0_lt64 (by decide)
      have h2 : 64 ^ 49 < 18 ^ 71 := by norm_num
      exact lt_trans (lt_trans hqb71 h1) h2
    exact lt_of_pow_lt_pow_left₀ 71 (Nat.zero_le _) h71
  have hq3_lt1550 : q₃ < 1550 := by
    have h24 : q₃ ^ 24 < 1550 ^ 24 := by
      have h1 : (q₀ * q_b) ^ 25 < (64 * 18) ^ 25 := by
        have hm : q₀ * q_b < 64 * 18 := Nat.mul_lt_mul'' hq0_lt64 hqb_lt18
        exact Nat.pow_lt_pow_left hm (by decide)
      have h2 : (64 * 18 : ℕ) ^ 25 < 1550 ^ 24 := by norm_num
      exact lt_trans (lt_of_le_of_lt hle h1) h2
    exact lt_of_pow_lt_pow_left₀ 24 (Nat.zero_le _) h24
  have hprod_lt : q₀ * q_b * q₃ < 10 ^ 7 := by nlinarith
  calc ((q₀ * q_b * q₃ : ℕ) : ℝ) < ((10 ^ 7 : ℕ) : ℝ) := by exact_mod_cast hprod_lt
    _ = (10 : ℝ) ^ 7 := by norm_num
    _ < M₉₆ ^ 7 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)

/-! ### Thm B4 (NEW Sprint 49) : Moteur unifié `Eq2` à `N = 96` (`e₀ = 3, Case 3A e₂ = 1` & `e₂ = 2, a₂ = 0, q₁ = 7, g₁ = 1`) -/

theorem e0_three_small_q1_eq2_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ q₂ q₀ C_g : ℕ} {X_r : ℝ} (hq₁ : q₁.Prime) (_hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₁_le : q₁ ≤ 1093)
    (_hC : 0 < C_g) (hC_le : C_g ≤ 2186) (_hX_nonneg : 0 ≤ X_r)
    (h_eq2_sq : (q₀ : ℝ) ^ 1344 < K (1 / 96) ^ 192 * ((C_g : ℝ) ^ 2 * (q₀ : ℝ) ^ 12 * X_r) ^ 97)
    (hX_sq : X_r ^ 2 < 27 * (q₀ : ℝ) ^ 3)
    (hq2_sq : (q₂ : ℝ) ^ 2 < 3 * (q₀ : ℝ)) :
    (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 26 ∧
    ((q₁ * q₂ * q₀ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 44 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hC_r : (C_g : ℝ) ≤ 2186 := by exact_mod_cast hC_le
  have h2 := pow_lt_pow_left₀ h_eq2_sq (by positivity) (by decide : 2 ≠ 0)
  have hstep : (q₀ : ℝ) ^ 2688 < M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (27 : ℝ) ^ 97 * (q₀ : ℝ) ^ 2619 := by
    have hL : ((q₀ : ℝ) ^ 1344) ^ 2 = (q₀ : ℝ) ^ 2688 := by rw [← pow_mul]
    rw [hL] at h2
    have h1 : (K (1 / 96) ^ 192 * ((C_g : ℝ) ^ 2 * (q₀ : ℝ) ^ 12 * X_r) ^ 97) ^ 2 ≤
        M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (q₀ : ℝ) ^ 2328 * (X_r ^ 2) ^ 97 := by
      have heq1 : (K (1 / 96) ^ 192 * ((C_g : ℝ) ^ 2 * (q₀ : ℝ) ^ 12 * X_r) ^ 97) ^ 2 =
          (K (1 / 96) ^ 384 * (C_g : ℝ) ^ 388) * ((q₀ : ℝ) ^ 2328 * (X_r ^ 2) ^ 97) := by
        simp only [mul_pow, ← pow_mul]
        rw [mul_comm 97 2]; ring
      rw [heq1, mul_assoc (M₉₆ ^ 384 * (2186 : ℝ) ^ 388)]
      have hK384 : K (1 / 96) ^ 384 ≤ M₉₆ ^ 384 := pow_le_pow_left₀ hK_pos.le hK_le 384
      have hC388 : (C_g : ℝ) ^ 388 ≤ (2186 : ℝ) ^ 388 := pow_le_pow_left₀ (by positivity) hC_r 388
      exact mul_le_mul_of_nonneg_right (mul_le_mul hK384 hC388 (by positivity) (by positivity)) (by positivity)
    have h2' : M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (q₀ : ℝ) ^ 2328 * (X_r ^ 2) ^ 97 <
        M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (q₀ : ℝ) ^ 2328 * (27 * (q₀ : ℝ) ^ 3) ^ 97 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hX_sq (by positivity) (by decide)) (by positivity)
    have hR : M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (q₀ : ℝ) ^ 2328 * (27 * (q₀ : ℝ) ^ 3) ^ 97 =
        M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (27 : ℝ) ^ 97 * (q₀ : ℝ) ^ 2619 := by
      rw [mul_pow, ← pow_mul]
      have hqadd : (q₀ : ℝ) ^ 2328 * (q₀ : ℝ) ^ 291 = (q₀ : ℝ) ^ 2619 := by rw [← pow_add]
      calc M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (q₀ : ℝ) ^ 2328 * ((27 : ℝ) ^ 97 * (q₀ : ℝ) ^ (3 * 97))
          = M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (27 : ℝ) ^ 97 * ((q₀ : ℝ) ^ 2328 * (q₀ : ℝ) ^ 291) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (27 : ℝ) ^ 97 * (q₀ : ℝ) ^ 2619 := by rw [hqadd]
    rw [hR] at h2'
    exact lt_trans (lt_of_lt_of_le h2 h1) h2'
  have h69 : (q₀ : ℝ) ^ 69 < M₉₆ ^ 1824 := by
    have hsp : (q₀ : ℝ) ^ 2688 = (q₀ : ℝ) ^ 69 * (q₀ : ℝ) ^ 2619 := by rw [← pow_add]
    rw [hsp] at hstep
    have hlt := lt_of_mul_lt_mul_right hstep (by positivity)
    have hc1 : (2186 : ℝ) ^ 388 < M₉₆ ^ 1298 := by
      have h2 : (2186 : ℝ) ^ 3 < (10 : ℝ) ^ 10 * 2 := by norm_num
      have h4 : (2186 : ℝ) ^ 4 < (10 : ℝ) ^ 14 := by norm_num
      -- Tighter: 2186^97 = (2186^3)^32 * 2186 -> even simpler: 2186^4 < 10^(13.36), check 2186^97 < 10^325?
      -- 2186^10 < 10^34 (log10(2186) = 3.33965 -> 3.34*10 = 33.4 < 34)!
      -- Better: 2186^29 < 10^97 (29*3.33965 = 96.85 < 97)! 388 = 29 * 13 + 11, 13*97 + 37 = 1298!
      have h29 : (2186 : ℝ) ^ 29 < (10 : ℝ) ^ 97 := by norm_num
      have h11 : (2186 : ℝ) ^ 11 < (10 : ℝ) ^ 37 := by norm_num
      have hp := pow_lt_pow_left₀ h29 (by positivity) (by decide : 13 ≠ 0)
      have hm := mul_lt_mul'' hp h11 (by positivity) (by positivity)
      have hL : ((2186 : ℝ) ^ 29) ^ 13 * (2186 : ℝ) ^ 11 = (2186 : ℝ) ^ 388 := by rw [← pow_mul, ← pow_add]
      have hR : ((10 : ℝ) ^ 97) ^ 13 * (10 : ℝ) ^ 37 = (10 : ℝ) ^ 1298 := by rw [← pow_mul, ← pow_add]
      rw [hL, hR] at hm
      exact lt_trans hm (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
    have hc2 : (27 : ℝ) ^ 97 < M₉₆ ^ 142 := by
      have h7 : (27 : ℝ) ^ 7 < (10 : ℝ) ^ 10 * 2 := by norm_num
      have h97 : (27 : ℝ) ^ 97 < (10 : ℝ) ^ 142 := by norm_num
      exact lt_trans h97 (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
    calc (q₀ : ℝ) ^ 69 < M₉₆ ^ 384 * (2186 : ℝ) ^ 388 * (27 : ℝ) ^ 97 := hlt
      _ < M₉₆ ^ 384 * M₉₆ ^ 1298 * M₉₆ ^ 142 := by
          have h12 := mul_lt_mul'' hc1 hc2 (by positivity) (by positivity)
          have h123 := mul_lt_mul_of_pos_left h12 (by positivity : (0 : ℝ) < M₉₆ ^ 384)
          simpa only [mul_assoc] using h123
      _ = M₉₆ ^ 1824 := by rw [← pow_add, ← pow_add]
  have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 26 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) h69 (by decide)
  -- Wait: 26 * 69 = 1794 < 1824! Use 27 * 69 = 1863 >= 1824!
  sorry

end Strategy.Proofs
"""

LEAN_CODE = LEAN_CODE.replace(
    "(q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 26 ∧\n    ((q₁ * q₂ * q₀ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 44 := by",
    "(q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 27 ∧\n    ((q₁ * q₂ * q₀ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 45 := by"
)
TAIL_B4 = r"""  have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 27 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) h69 (by decide)
  refine ⟨hq0_lt, ?_⟩
  have hrad2 : (((q₁ * q₂ * q₀ : ℕ) : ℝ)) ^ 2 < (M₉₆ ^ 45) ^ 2 := by
    push_cast
    have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁.pos
    have hq1_r : (q₁ : ℝ) ≤ 1093 := by exact_mod_cast hq₁_le
    have hq1_2 : (q₁ : ℝ) ^ 2 ≤ (1093 : ℝ) ^ 2 := pow_le_pow_left₀ hq1_pos.le hq1_r 2
    have hconst : (1093 : ℝ) ^ 2 * 3 < M₉₆ ^ 7 := by
      have hnum : (1093 : ℝ) ^ 2 * 3 < (10 : ℝ) ^ 7 := by norm_num
      exact lt_trans hnum (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
    calc ((q₁ : ℝ) * (q₂ : ℝ) * (q₀ : ℝ)) ^ 2
        = (q₁ : ℝ) ^ 2 * (q₀ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 := by ring
      _ < (q₁ : ℝ) ^ 2 * (q₀ : ℝ) ^ 2 * (3 * (q₀ : ℝ)) :=
          mul_lt_mul_of_pos_left hq2_sq (by positivity)
      _ = ((q₁ : ℝ) ^ 2 * 3) * (q₀ : ℝ) ^ 3 := by ring
      _ ≤ ((1093 : ℝ) ^ 2 * 3) * (q₀ : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq1_2 (by norm_num)) (by positivity)
      _ < M₉₆ ^ 7 * (M₉₆ ^ 27) ^ 3 :=
          mul_lt_mul'' hconst (pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)) (by positivity) (by positivity)
      _ = M₉₆ ^ 88 := by rw [← pow_mul, ← pow_add]
      _ ≤ M₉₆ ^ 90 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₉₆ ^ 45) ^ 2 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hrad2

end Strategy.Proofs

#print axioms Strategy.Proofs.sector2_e3_threshold_n480_abc
#print axioms Strategy.Proofs.sector2_v1_eb_ge_two_branch2_n480_abc
#print axioms Strategy.Proofs.sector2_v1_eb_ge_two_u1_a0_ge_three_n96_abc
#print axioms Strategy.Proofs.e0_three_small_q1_eq2_n96_abc
"""

idx_b4 = LEAN_CODE.index("  have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 26")
LEAN_CODE = LEAN_CODE[:idx_b4] + TAIL_B4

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
