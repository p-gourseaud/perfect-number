#!/usr/bin/env python3
"""
Sprint 49 (Cycle 75) — Track B Read-Only Lean 4 Probe 2 (Core ABC Engines for T29a)
via `lake env lean -DwarningAsError=true --stdin`.

Verifies 5 CORE ABC ENGINES of T29a in the Lean v4.37.0 kernel (0 sorry, 0 warning, pure axioms):
  1. `sector2_phi3_prime_pow_n24_abc` (`q3^2 + q3 + 1 = r^c, r < q3 => q3 < M0^5`, closes a0=0 or ab=0)
  2. `sector2_e3_threshold_n96_abc` (`(q0*q_b)^13 < q3^12 => q3 < M96^22`, rad < M96^66)
  3. `sector2_e0_four_caseA_branchA1_n96_abc` (`(q_b*q3)^2 < q0^9 => q0 < M96^4 & rad < M96^22`)
  4. `sector2_v1_eb_ge_two_e0_four_caseA_branchA3_n96_abc` (`q0^9 <= (q_b*q3)^2, q3^12 <= (q0*q_b)^13, u+a0<=8, 2<=eb => rad < M96^72`)
  5. `sector2_v1_eb_ge_two_e0_four_caseB_k1_n96_abc` (`q_b = q0^2+q0+1, 2<=eb, q3^12 <= (q0*q_b)^13 => q0 < M96 & rad < M96^8`)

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

/-! ### Thm A1 : `q₃^2 + q₃ + 1 = r^c` (`r < q₃` premiers) ⇒ `q₃ < M₀^5` (`rad(d) < M₀^15`) -/

theorem sector2_phi3_prime_pow_n24_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₃ r c : ℕ} (hq₃ : q₃.Prime) (hr : r.Prime) (hr_lt : r < q₃)
    (heq : q₃ ^ 2 + q₃ + 1 = r ^ c) :
    (q₃ : ℝ) < (max (K (1 / 24)) 1) ^ 5 := by
  set M₀ : ℝ := max (K (1 / 24)) 1
  have hK10 : (10 : ℝ) < K (1 / 24) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 24 (by decide)
  have hM10 : (10 : ℝ) < M₀ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hM1 : (1 : ℝ) ≤ M₀ := le_max_right _ _
  have hc3 : 3 ≤ c := by
    by_contra hlt
    have hc2 : c ≤ 2 := by omega
    have hpow : r ^ c ≤ r ^ 2 := Nat.pow_le_pow_right hr.one_le hc2
    have hlt2 : r ^ 2 < q₃ ^ 2 := Nat.pow_lt_pow_left hr_lt (by decide)
    omega
  have hr3_lt : r ^ 3 < 2 * q₃ ^ 2 := by
    have h1 : r ^ 3 ≤ r ^ c := Nat.pow_le_pow_right hr.one_le hc3
    have hq3_2 := hq₃.two_le
    nlinarith
  have habc_eq : 1 + (q₃ - 1) * r ^ c = q₃ ^ 3 := by
    have hq1 : 1 ≤ q₃ := hq₃.one_le
    rw [← heq]; zify [hq1]; ring
  have hsub_pos : 0 < q₃ - 1 := by have := hq₃.two_le; omega
  have hrad : radical (1 * ((q₃ - 1) * r ^ c) * q₃ ^ 3) ≤ q₃ ^ 2 * r := by
    have hM_pos : 0 < (q₃ - 1) * r * q₃ := Nat.mul_pos (Nat.mul_pos hsub_pos hr.pos) hq₃.pos
    have hle : radical (1 * ((q₃ - 1) * r ^ c) * q₃ ^ 3) ≤ (q₃ - 1) * r * q₃ := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun p hp hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | hq3p
      · rcases hp.dvd_mul.mp h1 with hsub | hrp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hrp) _) _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq3p) _
    have h2 : (q₃ - 1) * r * q₃ ≤ q₃ ^ 2 * r := by
      have h1 : (q₃ - 1) * q₃ ≤ q₃ * q₃ := Nat.mul_le_mul_right q₃ (Nat.sub_le q₃ 1)
      calc (q₃ - 1) * r * q₃ = ((q₃ - 1) * q₃) * r := by ring
        _ ≤ (q₃ * q₃) * r := Nat.mul_le_mul_right r h1
        _ = q₃ ^ 2 * r := by ring
    exact le_trans hle h2
  have habc := abc_nat_pow_e1o3 K hABC 24 (by decide)
    (Nat.mul_pos hsub_pos (pow_pos hr.pos c)) habc_eq
    (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at habc
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hr3_r : (r : ℝ) ^ 3 < 2 * (q₃ : ℝ) ^ 2 := by exact_mod_cast hr3_lt
  have hcube : (q₃ : ℝ) ^ 216 < M₀ ^ 72 * (q₃ : ℝ) ^ 150 * (2 * (q₃ : ℝ) ^ 2) ^ 25 := by
    have h1 := pow_lt_pow_left₀ habc (by positivity) (by decide : 3 ≠ 0)
    have hK_le : K (1 / 24) ≤ M₀ := le_max_left _ _
    have h2 : (K (1 / 24) ^ 24 * ((q₃ ^ 2 * r : ℕ) : ℝ) ^ 25) ^ 3 ≤
        M₀ ^ 72 * (q₃ : ℝ) ^ 150 * ((r : ℝ) ^ 3) ^ 25 := by
      push_cast
      have hK72 : K (1 / 24) ^ 72 ≤ M₀ ^ 72 :=
        pow_le_pow_left₀ (by linarith) hK_le 72
      have hre : (K (1 / 24) ^ 24 * ((q₃ : ℝ) ^ 2 * (r : ℝ)) ^ 25) ^ 3 =
          K (1 / 24) ^ 72 * ((q₃ : ℝ) ^ 150 * ((r : ℝ) ^ 3) ^ 25) := by ring
      rw [hre, mul_assoc]
      exact mul_le_mul_of_nonneg_right hK72 (by positivity)
    have h3 : M₀ ^ 72 * (q₃ : ℝ) ^ 150 * ((r : ℝ) ^ 3) ^ 25 <
        M₀ ^ 72 * (q₃ : ℝ) ^ 150 * (2 * (q₃ : ℝ) ^ 2) ^ 25 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr3_r (by positivity) (by decide)) (by positivity)
    have hlhs : (((q₃ ^ 3 : ℕ) : ℝ) ^ 24) ^ 3 = (q₃ : ℝ) ^ 216 := by push_cast; ring
    rw [hlhs] at h1
    exact lt_trans (lt_of_lt_of_le h1 h2) h3
  have hq16 : (q₃ : ℝ) ^ 16 < M₀ ^ 80 := by
    have hsplit : (q₃ : ℝ) ^ 216 = (q₃ : ℝ) ^ 16 * (q₃ : ℝ) ^ 200 := by ring
    have hrhs : M₀ ^ 72 * (q₃ : ℝ) ^ 150 * (2 * (q₃ : ℝ) ^ 2) ^ 25 =
        (2 : ℝ) ^ 25 * M₀ ^ 72 * (q₃ : ℝ) ^ 200 := by ring
    rw [hsplit, hrhs] at hcube
    have hlt := lt_of_mul_lt_mul_right hcube (by positivity)
    have h2_25 : (2 : ℝ) ^ 25 < M₀ ^ 8 := by
      calc (2 : ℝ) ^ 25 < (10 : ℝ) ^ 8 := by norm_num
        _ < M₀ ^ 8 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)
    calc (q₃ : ℝ) ^ 16 < (2 : ℝ) ^ 25 * M₀ ^ 72 := hlt
      _ < M₀ ^ 8 * M₀ ^ 72 := mul_lt_mul_of_pos_right h2_25 (by positivity)
      _ = M₀ ^ 80 := by ring
  exact lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq16 (by decide)

/-! ### Thm A2 : Helper `ABC(E_3)` à `N = 96` (`(q₀ * q_b)^13 < q₃^12` ⇒ `q₃ < M₉₆^22`, `rad < M₉₆^66`) -/

theorem sector2_e3_threshold_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ a₀ ab : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hσ₃ : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hthresh : (q₀ * q_b) ^ 13 < q₃ ^ 12) :
    (q₃ : ℝ) < (max (K (1 / 96)) 1) ^ 22 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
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
  have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
    (Nat.mul_pos hsub_pos (Nat.mul_pos (pow_pos hq₀.pos a₀) (pow_pos hqb.pos ab))) habc_eq
    (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at habc
  have h13 := pow_lt_pow_left₀ habc (by positivity) (by decide : 13 ≠ 0)
  have hth_r : ((q₀ : ℝ) * (q_b : ℝ)) ^ 13 < (q₃ : ℝ) ^ 12 := by exact_mod_cast hthresh
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  have hstep : (q₃ : ℝ) ^ 3744 < M₉₆ ^ 1248 * (q₃ : ℝ) ^ 3686 := by
    have hlhs : (((q₃ ^ 3 : ℕ) : ℝ) ^ 96) ^ 13 = (q₃ : ℝ) ^ 3744 := by push_cast; ring
    rw [hlhs] at h13
    have h2 : (K (1 / 96) ^ 96 * ((q₃ ^ 2 * (q₀ * q_b) : ℕ) : ℝ) ^ 97) ^ 13 ≤
        M₉₆ ^ 1248 * (q₃ : ℝ) ^ 2522 * (((q₀ : ℝ) * (q_b : ℝ)) ^ 13) ^ 97 := by
      push_cast
      have hK1248 : K (1 / 96) ^ 1248 ≤ M₉₆ ^ 1248 := pow_le_pow_left₀ hK_pos.le hK_le 1248
      have heq1 : (K (1 / 96) ^ 96 * ((q₃ : ℝ) ^ 2 * ((q₀ : ℝ) * (q_b : ℝ))) ^ 97) ^ 13 =
          K (1 / 96) ^ 1248 * ((q₃ : ℝ) ^ 2522 * (((q₀ : ℝ) * (q_b : ℝ)) ^ 13) ^ 97) := by ring
      rw [heq1, mul_assoc]
      exact mul_le_mul_of_nonneg_right hK1248 (by positivity)
    have h3 : M₉₆ ^ 1248 * (q₃ : ℝ) ^ 2522 * (((q₀ : ℝ) * (q_b : ℝ)) ^ 13) ^ 97 <
        M₉₆ ^ 1248 * (q₃ : ℝ) ^ 2522 * ((q₃ : ℝ) ^ 12) ^ 97 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hth_r (by positivity) (by decide)) (by positivity)
    have hrhs : M₉₆ ^ 1248 * (q₃ : ℝ) ^ 2522 * ((q₃ : ℝ) ^ 12) ^ 97 =
        M₉₆ ^ 1248 * (q₃ : ℝ) ^ 3686 := by ring
    rw [hrhs] at h3
    exact lt_trans (lt_of_lt_of_le h13 h2) h3
  have h58 : (q₃ : ℝ) ^ 58 < M₉₆ ^ 1248 := by
    have hsp : (q₃ : ℝ) ^ 3744 = (q₃ : ℝ) ^ 58 * (q₃ : ℝ) ^ 3686 := by ring
    rw [hsp] at hstep
    exact lt_of_mul_lt_mul_right hstep (by positivity)
  exact lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) h58 (by decide)

/-! ### Thm A3 : Secteur 2 `e₀ = 4` Cas A Branche A1 (`(q_b * q₃)^2 < q₀^9`) ⇒ `q₀ < M₉₆^4` & `rad < M₉₆^22` -/

theorem sector2_e0_four_caseA_branchA1_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ p g : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hp_pos : 0 < p) (hg_pos : 0 < g)
    (hpg : p * g = σ 1 (q₀ ^ 8))
    (hp_le : p ≤ q₀ ^ 2 + q₀ + 1)
    (hg_supp : ∀ r ∈ g.primeFactors, r ∣ q_b * q₃)
    (hA1 : (q_b * q₃) ^ 2 < q₀ ^ 9) :
    (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 4 ∧
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 22 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hsub_pos : 0 < q₀ - 1 := by have := hq₀.two_le; omega
  have habc_eq : 1 + (q₀ - 1) * (p * g) = q₀ ^ 9 := by
    rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀ 8
  have hp_lt : p < 2 * q₀ ^ 2 := by have := hq₀.two_le; nlinarith
  have hrad : radical (1 * ((q₀ - 1) * (p * g)) * q₀ ^ 9) ≤ 2 * q₀ ^ 4 * (q_b * q₃) := by
    have hM_pos : 0 < (q₀ - 1) * p * (q_b * q₃) * q₀ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsub_pos hp_pos) (Nat.mul_pos hqb.pos hq₃.pos)) hq₀.pos
    have h1 : radical (1 * ((q₀ - 1) * (p * g)) * q₀ ^ 9) ≤ (q₀ - 1) * p * (q_b * q₃) * q₀ := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun r hr hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hr.dvd_mul.mp hdvd with h1 | hq0p
      · rcases hr.dvd_mul.mp h1 with hsub | hpg'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _
        · rcases hr.dvd_mul.mp hpg' with hrp | hrg
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrp _) _) _
          · have hmem : r ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrg, hg_pos.ne'⟩
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hg_supp r hmem) _) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _
    have h2 : (q₀ - 1) * p * (q_b * q₃) * q₀ ≤ 2 * q₀ ^ 4 * (q_b * q₃) := by
      have hq0p : (q₀ - 1) * p * q₀ ≤ 2 * q₀ ^ 4 := by
        have h1' : (q₀ - 1) * p ≤ q₀ * (2 * q₀ ^ 2) := Nat.mul_le_mul (Nat.sub_le q₀ 1) hp_lt.le
        calc (q₀ - 1) * p * q₀ ≤ (q₀ * (2 * q₀ ^ 2)) * q₀ := Nat.mul_le_mul_right q₀ h1'
          _ = 2 * q₀ ^ 4 := by ring
      calc (q₀ - 1) * p * (q_b * q₃) * q₀ = ((q₀ - 1) * p * q₀) * (q_b * q₃) := by ring
        _ ≤ (2 * q₀ ^ 4) * (q_b * q₃) := Nat.mul_le_mul_right _ hq0p
    exact le_trans h1 h2
  have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
    (Nat.mul_pos hsub_pos (Nat.mul_pos hp_pos hg_pos)) habc_eq (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at habc
  have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
  have hA1_r : ((q_b : ℝ) * (q₃ : ℝ)) ^ 2 < (q₀ : ℝ) ^ 9 := by exact_mod_cast hA1
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hstep : (q₀ : ℝ) ^ 1728 < (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 1649 := by
    have hlhs : (((q₀ ^ 9 : ℕ) : ℝ) ^ 96) ^ 2 = (q₀ : ℝ) ^ 1728 := by push_cast; ring
    rw [hlhs] at hsq
    have h2 : (K (1 / 96) ^ 96 * ((2 * q₀ ^ 4 * (q_b * q₃) : ℕ) : ℝ) ^ 97) ^ 2 ≤
        (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97 := by
      push_cast
      have hK192 : K (1 / 96) ^ 192 ≤ M₉₆ ^ 192 := pow_le_pow_left₀ (by linarith) hK_le 192
      have heq1 : (K (1 / 96) ^ 96 * (2 * (q₀ : ℝ) ^ 4 * ((q_b : ℝ) * (q₃ : ℝ))) ^ 97) ^ 2 =
          K (1 / 96) ^ 192 * ((4 : ℝ) ^ 97 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97) := by
        have h4 : (2 : ℝ) ^ 194 = (4 : ℝ) ^ 97 := by norm_num
        calc (K (1 / 96) ^ 96 * (2 * (q₀ : ℝ) ^ 4 * ((q_b : ℝ) * (q₃ : ℝ))) ^ 97) ^ 2
            = K (1 / 96) ^ 192 * ((2 : ℝ) ^ 194 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97) := by ring
          _ = K (1 / 96) ^ 192 * ((4 : ℝ) ^ 97 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97) := by rw [h4]
      rw [heq1]
      have hle := mul_le_mul_of_nonneg_right hK192 (by positivity :
        (0 : ℝ) ≤ (4 : ℝ) ^ 97 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97)
      linarith
    have h3 : (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 776 * (((q_b : ℝ) * (q₃ : ℝ)) ^ 2) ^ 97 <
        (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 776 * ((q₀ : ℝ) ^ 9) ^ 97 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hA1_r (by positivity) (by decide)) (by positivity)
    have hrhs : (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 776 * ((q₀ : ℝ) ^ 9) ^ 97 =
        (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (q₀ : ℝ) ^ 1649 := by ring
    rw [hrhs] at h3
    exact lt_trans (lt_of_lt_of_le hsq h2) h3
  have h79 : (q₀ : ℝ) ^ 79 < M₉₆ ^ 251 := by
    have hsp : (q₀ : ℝ) ^ 1728 = (q₀ : ℝ) ^ 79 * (q₀ : ℝ) ^ 1649 := by ring
    rw [hsp] at hstep
    have hlt := lt_of_mul_lt_mul_right hstep (by positivity)
    have h4_97 : (4 : ℝ) ^ 97 < M₉₆ ^ 59 := by
      calc (4 : ℝ) ^ 97 < (10 : ℝ) ^ 59 := by norm_num
        _ < M₉₆ ^ 59 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)
    calc (q₀ : ℝ) ^ 79 < (4 : ℝ) ^ 97 * M₉₆ ^ 192 := hlt
      _ < M₉₆ ^ 59 * M₉₆ ^ 192 := mul_lt_mul_of_pos_right h4_97 (by positivity)
      _ = M₉₆ ^ 251 := by ring
  have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 4 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) h79 (by decide)
  refine ⟨hq0_lt, ?_⟩
  have hrad_sq : (((q₀ * q_b * q₃ : ℕ) : ℝ)) ^ 2 < (M₉₆ ^ 22) ^ 2 := by
    push_cast
    calc ((q₀ : ℝ) * (q_b : ℝ) * (q₃ : ℝ)) ^ 2
        = (q₀ : ℝ) ^ 2 * ((q_b : ℝ) * (q₃ : ℝ)) ^ 2 := by ring
      _ < (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 9 := mul_lt_mul_of_pos_left hA1_r (by positivity)
      _ = (q₀ : ℝ) ^ 11 := by ring
      _ < (M₉₆ ^ 4) ^ 11 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
      _ = (M₉₆ ^ 22) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hrad_sq

/-! ### Helper ABC(E_b) à `N = 96` (`σ(q_b^(2eb)) = q₀^u * q₃`, `1 ≤ u`) -/

private theorem abc_eb_n96_t29
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb u : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hqb3 : 3 ≤ q_b) (hu : 1 ≤ u)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u * q₃) :
    ((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 96 <
      (3 : ℝ) ^ 96 * (max (K (1 / 96)) 1) ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ) := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hsub_pos : 0 < q_b - 1 := by omega
  have habc_eq : 1 + (q_b - 1) * (q₀ ^ u * q₃) = q_b ^ (2 * eb + 1) := by
    rw [← hσb]; exact one_add_pred_mul_sigma_one_prime_pow hqb (2 * eb)
  have hrad : radical (1 * ((q_b - 1) * (q₀ ^ u * q₃)) * q_b ^ (2 * eb + 1)) ≤ q_b ^ 2 * q₀ * q₃ := by
    have hM_pos : 0 < (q_b - 1) * q₀ * q₃ * q_b :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsub_pos hq₀.pos) hq₃.pos) hqb.pos
    have hle : radical (1 * ((q_b - 1) * (q₀ ^ u * q₃)) * q_b ^ (2 * eb + 1)) ≤ (q_b - 1) * q₀ * q₃ * q_b := by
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
    exact le_trans hle h2
  have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
    (Nat.mul_pos hsub_pos (Nat.mul_pos (pow_pos hq₀.pos u) hq₃.pos)) habc_eq
    (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at habc
  have h23 : 2 * (q_b * q₀ ^ u * q₃) ≤ 3 * q_b ^ (2 * eb + 1) := by
    have h1 : 2 * q_b ≤ 3 * (q_b - 1) := by omega
    have h2 : 2 * q_b * (q₀ ^ u * q₃) ≤ 3 * (q_b - 1) * (q₀ ^ u * q₃) :=
      Nat.mul_le_mul_right _ h1
    linarith [habc_eq]
  have h23_r : (2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ)) ≤ 3 * ((q_b ^ (2 * eb + 1) : ℕ) : ℝ) := by
    exact_mod_cast h23
  have hpow : ((2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ))) ^ 96 <
      (3 : ℝ) ^ 96 * (M₉₆ ^ 96 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 97) := by
    have hle1 : ((2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ))) ^ 96 ≤
        (3 : ℝ) ^ 96 * (((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 96) := by
      have := pow_le_pow_left₀ (by positivity) h23_r 96
      simpa only [mul_pow] using this
    have hK96 : K (1 / 96) ^ 96 ≤ M₉₆ ^ 96 := pow_le_pow_left₀ hK_pos.le hK_le 96
    have habc' : (((q_b ^ (2 * eb + 1) : ℕ) : ℝ) ^ 96) <
        M₉₆ ^ 96 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 97 := by
      have hcast : ((q_b ^ 2 * q₀ * q₃ : ℕ) : ℝ) = (q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ) := by push_cast; ring
      rw [hcast] at habc
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right hK96 (by positivity))
    exact lt_of_le_of_lt hle1 (mul_lt_mul_of_pos_left habc' (by positivity))
  have hqb_pos : (0 : ℝ) < (q_b : ℝ) := by exact_mod_cast hqb.pos
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  have hsplit_u : (q₀ : ℝ) ^ u = (q₀ : ℝ) ^ (u - 1) * (q₀ : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hu]
  have hL : ((2 : ℝ) * ((q_b : ℝ) * (q₀ : ℝ) ^ u * (q₃ : ℝ))) ^ 96 =
      ((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 96 * ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 96 := by
    rw [hsplit_u]; ring
  have hR : (3 : ℝ) ^ 96 * (M₉₆ ^ 96 * ((q_b : ℝ) ^ 2 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 97) =
      ((3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ)) *
        ((q_b : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 96 := by ring
  rw [hL, hR] at hpow
  exact lt_of_mul_lt_mul_right hpow (by positivity)

/-! ### Thm A4 : Secteur 2 `e₀ = 4` Cas B `k = 1` (`q_b = q₀^2 + q₀ + 1, 2 ≤ eb, q₃^12 ≤ (q₀ q_b)^13`) ⇒ `rad < M₉₆^8` -/

theorem sector2_v1_eb_ge_two_e0_four_caseB_k1_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb u : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hq₀3 : 3 ≤ q₀) (heb : 2 ≤ eb)
    (hqb_eq : q_b = q₀ ^ 2 + q₀ + 1)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u * q₃)
    (hle : q₃ ^ 12 ≤ (q₀ * q_b) ^ 13) :
    (q₀ : ℝ) < max (K (1 / 96)) 1 ∧
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 8 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hqb_gt : q₀ ^ 2 < q_b := by omega
  have hqb_lt : q_b < 2 * q₀ ^ 2 := by nlinarith
  have hq3_lt : q₃ < q_b ^ 2 := by
    have h24 : q₃ ^ 24 < (q_b ^ 2) ^ 24 := by
      have hsq : q₃ ^ 24 ≤ (q₀ * q_b) ^ 26 := by
        have := Nat.pow_le_pow_left hle 2
        simpa only [← pow_mul] using this
      have hq0_26 : q₀ ^ 26 < q_b ^ 13 := by
        have := Nat.pow_lt_pow_left hqb_gt (by decide : 13 ≠ 0)
        simpa only [← pow_mul] using this
      have h1 : (q₀ * q_b) ^ 26 < q_b ^ 39 := by
        rw [mul_pow]
        calc q₀ ^ 26 * q_b ^ 26 < q_b ^ 13 * q_b ^ 26 := Nat.mul_lt_mul_of_pos_right hq0_26 (pow_pos hqb.pos 26)
          _ = q_b ^ 39 := by ring
      have h2 : q_b ^ 39 < (q_b ^ 2) ^ 24 := by
        rw [← pow_mul]; exact Nat.pow_lt_pow_right hqb.one_lt (by decide)
      omega
    exact lt_of_pow_lt_pow_left₀ 24 (Nat.zero_le _) h24
  have hu5 : 5 ≤ u := by
    have hqb4 : q_b ^ 4 < q₀ ^ u * q₃ := by
      have h1 : q_b ^ 4 ≤ q_b ^ (2 * eb) := Nat.pow_le_pow_right hqb.one_le (by omega)
      have h2 : q_b ^ (2 * eb) < σ 1 (q_b ^ (2 * eb)) := by
        rw [sigma_one_prime_pow hqb, Finset.sum_range_succ]
        have : 0 < ∑ i ∈ Finset.range (2 * eb), q_b ^ i :=
          Finset.sum_pos (fun i _ ↦ pow_pos hqb.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
        omega
      omega
    have hqb2_lt : q_b ^ 2 < q₀ ^ u := by
      have h1 : q_b ^ 2 * q_b ^ 2 < q₀ ^ u * q_b ^ 2 := by
        calc q_b ^ 2 * q_b ^ 2 = q_b ^ 4 := by ring
          _ < q₀ ^ u * q₃ := hqb4
          _ < q₀ ^ u * q_b ^ 2 := Nat.mul_lt_mul_of_pos_left hq3_lt (pow_pos hq₀.pos u)
      exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
    have hq04_lt : q₀ ^ 4 < q₀ ^ u := by
      have h1 : (q₀ ^ 2) ^ 2 < q_b ^ 2 := Nat.pow_lt_pow_left hqb_gt (by decide)
      have h2 : (q₀ ^ 2) ^ 2 = q₀ ^ 4 := by ring
      omega
    by_contra hle4
    have := Nat.pow_le_pow_right hq₀.one_le (by omega : u ≤ 4)
    omega
  have habc := abc_eb_n96_t29 K hABC hq₀ hqb hq₃ (by omega) (by omega) hσb
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hqb_lt_r : (q_b : ℝ) < 2 * (q₀ : ℝ) ^ 2 := by exact_mod_cast hqb_lt
  have hq3_lt_r : (q₃ : ℝ) < 4 * (q₀ : ℝ) ^ 4 := by
    have : q₃ < 4 * q₀ ^ 4 := by nlinarith
    exact_mod_cast this
  have hstep : (2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 384 <
      (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (2 : ℝ) ^ 100 * (q₀ : ℝ) ^ 201 := by
    have hL : (2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 384 ≤ ((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 96 := by
      rw [mul_pow, ← pow_mul]
      have h1 : (q₀ : ℝ) ^ 384 ≤ (q₀ : ℝ) ^ ((u - 1) * 96) :=
        pow_le_pow_right₀ (by exact_mod_cast hq₀.one_le) (by omega)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hR1 : (q_b : ℝ) ^ 98 < (2 * (q₀ : ℝ) ^ 2) ^ 98 :=
      pow_lt_pow_left₀ hqb_lt_r (by positivity) (by decide)
    have hR : (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ) <
        (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (2 : ℝ) ^ 100 * (q₀ : ℝ) ^ 201 := by
      have hmul : (q_b : ℝ) ^ 98 * (q₃ : ℝ) < (2 * (q₀ : ℝ) ^ 2) ^ 98 * (4 * (q₀ : ℝ) ^ 4) :=
        mul_lt_mul'' hR1 hq3_lt_r (by positivity) (by positivity)
      have hmul2 := mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q₀ : ℝ))
      have heq1 : (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q₀ : ℝ) * ((q_b : ℝ) ^ 98 * (q₃ : ℝ)) =
          (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ) := by ring
      have heq2 : (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q₀ : ℝ) * ((2 * (q₀ : ℝ) ^ 2) ^ 98 * (4 * (q₀ : ℝ) ^ 4)) =
          (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (2 : ℝ) ^ 100 * (q₀ : ℝ) ^ 201 := by ring
      linarith
    exact lt_trans (lt_of_le_of_lt hL habc) hR
  have hq183 : (q₀ : ℝ) ^ 183 < M₉₆ ^ 144 := by
    have hspL : (2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 384 = (q₀ : ℝ) ^ 183 * ((2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 201) := by ring
    have hspR : (3 : ℝ) ^ 96 * M₉₆ ^ 96 * (2 : ℝ) ^ 100 * (q₀ : ℝ) ^ 201 =
        ((3 : ℝ) ^ 96 * 16 * M₉₆ ^ 96) * ((2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 201) := by ring
    rw [hspL, hspR] at hstep
    have hlt := lt_of_mul_lt_mul_right hstep (by positivity)
    have hc : (3 : ℝ) ^ 96 * 16 < M₉₆ ^ 48 := by
      calc (3 : ℝ) ^ 96 * 16 < (10 : ℝ) ^ 48 := by norm_num
        _ < M₉₆ ^ 48 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)
    calc (q₀ : ℝ) ^ 183 < (3 : ℝ) ^ 96 * 16 * M₉₆ ^ 96 := hlt
      _ < M₉₆ ^ 48 * M₉₆ ^ 96 := mul_lt_mul_of_pos_right hc (by positivity)
      _ = M₉₆ ^ 144 := by ring
  have hq0_lt : (q₀ : ℝ) < M₉₆ := by
    have h := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq183 (by decide : 144 ≤ 1 * 183)
    simpa only [pow_one] using h
  refine ⟨hq0_lt, ?_⟩
  push_cast
  have h8 : (8 : ℝ) < M₉₆ := by linarith
  calc (q₀ : ℝ) * (q_b : ℝ) * (q₃ : ℝ)
      < (q₀ : ℝ) * (2 * (q₀ : ℝ) ^ 2) * (4 * (q₀ : ℝ) ^ 4) := by
        have h1 : (q₀ : ℝ) * (q_b : ℝ) < (q₀ : ℝ) * (2 * (q₀ : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_left hqb_lt_r hq0_pos
        exact mul_lt_mul'' h1 hq3_lt_r (by positivity) (by positivity)
    _ = 8 * (q₀ : ℝ) ^ 7 := by ring
    _ < M₉₆ * M₉₆ ^ 7 := mul_lt_mul'' h8 (pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)) (by positivity) (by positivity)
    _ = M₉₆ ^ 8 := by ring

/-! ### Thm A5 : Secteur 2 `e₀ = 4` Cas A Branche A3 (`q₀^9 ≤ (q_b q₃)^2`, `q₃^12 ≤ (q₀ q_b)^13`, `u + a₀ ≤ 8`, `2 ≤ eb`) ⇒ `rad < M₉₆^72` -/

theorem sector2_v1_eb_ge_two_e0_four_caseA_branchA3_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q_b q₃ eb u a₀ ab : ℕ}
    (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hqb3 : 3 ≤ q_b) (heb : 2 ≤ eb) (hu : 1 ≤ u) (ha₀ : 1 ≤ a₀)
    (hab_le : ab ≤ 2 * eb) (hua : u + a₀ ≤ 8)
    (hσb : σ 1 (q_b ^ (2 * eb)) = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hge : q₀ ^ 9 ≤ (q_b * q₃) ^ 2)
    (hle : q₃ ^ 12 ≤ (q₀ * q_b) ^ 13) :
    4 ≤ u ∧ (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 9 ∧
    ((q₀ * q_b * q₃ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 72 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  -- Step 1: q₀^41 ≤ q_b^25
  have hq0_41 : q₀ ^ 41 ≤ q_b ^ 25 := by
    have h108 : q₀ ^ 108 ≤ q₀ ^ 26 * q_b ^ 50 := by
      have h1 : q₀ ^ 108 ≤ (q_b * q₃) ^ 24 := by
        simpa only [← pow_mul] using Nat.pow_le_pow_left hge 12
      have h2 : q₃ ^ 24 ≤ (q₀ * q_b) ^ 26 := by
        simpa only [← pow_mul] using Nat.pow_le_pow_left hle 2
      calc q₀ ^ 108 ≤ (q_b * q₃) ^ 24 := h1
        _ = q_b ^ 24 * q₃ ^ 24 := by rw [mul_pow]
        _ ≤ q_b ^ 24 * (q₀ * q_b) ^ 26 := Nat.mul_le_mul_left _ h2
        _ = q₀ ^ 26 * q_b ^ 50 := by rw [mul_pow]; ring
    have h82 : q₀ ^ 82 ≤ q_b ^ 50 := by
      have : q₀ ^ 26 * q₀ ^ 82 ≤ q₀ ^ 26 * q_b ^ 50 := by
        calc q₀ ^ 26 * q₀ ^ 82 = q₀ ^ 108 := by rw [← pow_add]
          _ ≤ q₀ ^ 26 * q_b ^ 50 := h108
      exact le_of_mul_le_mul_left this (pow_pos hq₀.pos 26)
    have hsq : (q₀ ^ 41) ^ 2 ≤ (q_b ^ 25) ^ 2 := by
      rw [← pow_mul, ← pow_mul]; exact h82
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
  -- Step 2: q_b^35 < q₀^(12*u + 13)
  have hqb_pow_lt : q_b ^ (2 * eb) < q₀ ^ u * q₃ := by
    rw [← hσb, sigma_one_prime_pow hqb, Finset.sum_range_succ]
    have : 0 < ∑ i ∈ Finset.range (2 * eb), q_b ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hqb.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hqb_35 : q_b ^ 35 < q₀ ^ (12 * u + 13) := by
    have h48 : q_b ^ 48 < q₀ ^ (12 * u + 13) * q_b ^ 13 := by
      have h1 : q_b ^ 4 ≤ q_b ^ (2 * eb) := Nat.pow_le_pow_right hqb.one_le (by omega)
      have h2 : q_b ^ 4 < q₀ ^ u * q₃ := lt_of_le_of_lt h1 hqb_pow_lt
      have h3 : q_b ^ 48 < q₀ ^ (u * 12) * q₃ ^ 12 := by
        simpa only [← pow_mul, mul_pow] using Nat.pow_lt_pow_left h2 (by decide : 12 ≠ 0)
      calc q_b ^ 48 < q₀ ^ (u * 12) * q₃ ^ 12 := h3
        _ ≤ q₀ ^ (u * 12) * (q₀ * q_b) ^ 13 := Nat.mul_le_mul_left _ hle
        _ = q₀ ^ (12 * u + 13) * q_b ^ 13 := by rw [mul_pow, ← mul_assoc, ← pow_add, mul_comm u 12]
    have hsplit : q_b ^ 35 * q_b ^ 13 = q_b ^ 48 := by rw [← pow_add]
    rw [← hsplit] at h48
    exact lt_of_mul_lt_mul_right h48 (Nat.zero_le _)
  -- Step 3: u ≥ 4 (clean exponents ≤ 49 via gcd(35, 49) = 7!)
  have hu4 : 4 ≤ u := by
    by_contra hlt4
    have hu3 : 12 * u + 13 ≤ 49 := by omega
    have hqb35_49 : q_b ^ 35 < q₀ ^ 49 :=
      lt_of_lt_of_le hqb_35 (Nat.pow_le_pow_right hq₀.one_le hu3)
    have hqb5 : q_b ^ 5 < q₀ ^ 7 := by
      have h7 : (q_b ^ 5) ^ 7 < (q₀ ^ 7) ^ 7 := by
        simpa only [← pow_mul] using hqb35_49
      exact lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) h7
    have hqb25 : q_b ^ 25 < q₀ ^ 35 := by
      simpa only [← pow_mul] using Nat.pow_lt_pow_left hqb5 (by decide : 5 ≠ 0)
    have hq0_35 : q₀ ^ 35 < q₀ ^ 41 := Nat.pow_lt_pow_right hq₀.one_lt (by decide)
    omega
  -- Step 4: q_b^(4*eb - ab) < q₀^(2*u + a₀)
  have hqb_elim : q_b ^ (4 * eb - ab) < q₀ ^ (2 * u + a₀) := by
    have hsq : q_b ^ (4 * eb) < q₀ ^ (2 * u + a₀) * q_b ^ ab := by
      have h1 : q_b ^ (2 * eb * 2) < q₀ ^ (u * 2) * q₃ ^ 2 := by
        simpa only [← pow_mul, mul_pow] using Nat.pow_lt_pow_left hqb_pow_lt (by decide : 2 ≠ 0)
      have h2 : q₃ ^ 2 < q₀ ^ a₀ * q_b ^ ab := by omega
      calc q_b ^ (4 * eb) = q_b ^ (2 * eb * 2) := by congr 1; omega
        _ < q₀ ^ (u * 2) * q₃ ^ 2 := h1
        _ < q₀ ^ (u * 2) * (q₀ ^ a₀ * q_b ^ ab) := Nat.mul_lt_mul_of_pos_left h2 (pow_pos hq₀.pos _)
        _ = q₀ ^ (2 * u + a₀) * q_b ^ ab := by rw [← mul_assoc, ← pow_add, mul_comm u 2]
    have hsp : q_b ^ (4 * eb - ab) * q_b ^ ab = q_b ^ (4 * eb) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [← hsp] at hsq
    exact lt_of_mul_lt_mul_right hsq (Nat.zero_le _)
  -- Step 5: Unified bound
  have hqb4_bound : (u = 4 → q_b ^ 4 < q₀ ^ 11) ∧ (5 ≤ u → q_b ^ 4 < q₀ ^ (u + 8)) := by
    constructor
    · intro hu_eq
      by_cases ha4 : a₀ = 4
      · have hab_odd : ab % 2 = 1 := by
          by_contra hev
          have hab_eq : ab / 2 * 2 = ab := by omega
          have hsq_eq : q₃ ^ 2 + q₃ + 1 = (q₀ ^ 2 * q_b ^ (ab / 2)) ^ 2 := by
            rw [hσ3, ha4, mul_pow, ← pow_mul, ← pow_mul, hab_eq]
          set y := q₀ ^ 2 * q_b ^ (ab / 2)
          have hq3_pos : 0 < q₃ := hq₃.pos
          have hlt1 : q₃ < y := by nlinarith
          have hlt2 : y < q₃ + 1 := by nlinarith
          omega
        have hdet5 : 5 ≤ 4 * eb - ab := by omega
        have hqb5 : q_b ^ 5 < q₀ ^ 12 :=
          lt_of_le_of_lt (Nat.pow_le_pow_right hqb.one_le hdet5) (by simpa only [hu_eq, ha4] using hqb_elim)
        have h20 : (q_b ^ 4) ^ 5 < (q₀ ^ 11) ^ 5 := by
          have h1 := Nat.pow_lt_pow_left hqb5 (by decide : 4 ≠ 0)
          rw [← pow_mul, ← pow_mul] at h1
          have h2 : q₀ ^ 48 < q₀ ^ 55 := Nat.pow_lt_pow_right hq₀.one_lt (by decide)
          calc (q_b ^ 4) ^ 5 = q_b ^ (5 * 4) := by rw [← pow_mul]
            _ < q₀ ^ (12 * 4) := h1
            _ = q₀ ^ 48 := by ring
            _ < q₀ ^ 55 := h2
            _ = (q₀ ^ 11) ^ 5 := by rw [← pow_mul]
        exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h20
      · have hdet4 : 4 ≤ 4 * eb - ab := by omega
        have hle11 : 2 * u + a₀ ≤ 11 := by omega
        exact lt_of_le_of_lt (Nat.pow_le_pow_right hqb.one_le hdet4)
          (lt_of_lt_of_le hqb_elim (Nat.pow_le_pow_right hq₀.one_le hle11))
    · intro hu5
      have hdet4 : 4 ≤ 4 * eb - ab := by omega
      have hle_u8 : 2 * u + a₀ ≤ u + 8 := by omega
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hqb.one_le hdet4)
        (lt_of_lt_of_le hqb_elim (Nat.pow_le_pow_right hq₀.one_le hle_u8))
  -- Step 6: Plug into ABC(E_b) at N = 96 -> raise to 48!
  have habc := abc_eb_n96_t29 K hABC hq₀ hqb hq₃ hqb3 hu hσb
  have h48 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (4608 * (u - 1)) <
      (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q_b : ℝ) ^ 4) ^ 1189 := by
    have h1 := pow_lt_pow_left₀ habc (by positivity) (by decide : 48 ≠ 0)
    have hle_r : (q₃ : ℝ) ^ 12 ≤ ((q₀ : ℝ) * (q_b : ℝ)) ^ 13 := by exact_mod_cast hle
    have hle4 : (q₃ : ℝ) ^ 48 ≤ ((q₀ : ℝ) * (q_b : ℝ)) ^ 52 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hle_r 4
    have hL : (((2 : ℝ) * (q₀ : ℝ) ^ (u - 1)) ^ 96) ^ 48 =
        (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (4608 * (u - 1)) := by
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
      congr 1; congr 1; omega
    rw [hL] at h1
    have hR : ((3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 48 ≤
        (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q_b : ℝ) ^ 4) ^ 1189 := by
      have heq1 : ((3 : ℝ) ^ 96 * M₉₆ ^ 96 * (q_b : ℝ) ^ 98 * (q₀ : ℝ) * (q₃ : ℝ)) ^ 48 =
          ((3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q_b : ℝ) ^ 4704 * (q₀ : ℝ) ^ 48) * (q₃ : ℝ) ^ 48 := by
        simp only [mul_pow, ← pow_mul]
      have heq2 : ((3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q_b : ℝ) ^ 4704 * (q₀ : ℝ) ^ 48) * ((q₀ : ℝ) * (q_b : ℝ)) ^ 52 =
          (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q_b : ℝ) ^ 4) ^ 1189 := by
        rw [mul_pow, ← pow_mul]
        have hq0_add : (q₀ : ℝ) ^ 48 * (q₀ : ℝ) ^ 52 = (q₀ : ℝ) ^ 100 := by rw [← pow_add]
        have hqb_add : (q_b : ℝ) ^ 4704 * (q_b : ℝ) ^ 52 = (q_b : ℝ) ^ 4756 := by rw [← pow_add]
        calc ((3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q_b : ℝ) ^ 4704 * (q₀ : ℝ) ^ 48) * ((q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52)
            = (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * ((q₀ : ℝ) ^ 48 * (q₀ : ℝ) ^ 52) * ((q_b : ℝ) ^ 4704 * (q_b : ℝ) ^ 52) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * (q_b : ℝ) ^ (4 * 1189) := by rw [hq0_add, hqb_add]
      rw [heq1, ← heq2]
      exact mul_le_mul_of_nonneg_left hle4 (by positivity)
    exact lt_of_lt_of_le h1 hR
  have hconst_bound : (3 : ℝ) ^ 4608 < (2 : ℝ) ^ 4608 * M₉₆ ^ 814 := by
    have h34 : (3 : ℝ) ^ 34 < (2 : ℝ) ^ 34 * (10 : ℝ) ^ 6 := by norm_num
    have h18 : (3 : ℝ) ^ 18 < (2 : ℝ) ^ 18 * (10 : ℝ) ^ 4 := by norm_num
    have h135 := pow_lt_pow_left₀ h34 (by positivity) (by decide : 135 ≠ 0)
    have hmul := mul_lt_mul'' h135 h18 (by positivity) (by positivity)
    have hL : ((3 : ℝ) ^ 34) ^ 135 * (3 : ℝ) ^ 18 = (3 : ℝ) ^ 4608 := by rw [← pow_mul, ← pow_add]
    have hR : ((2 : ℝ) ^ 34 * (10 : ℝ) ^ 6) ^ 135 * ((2 : ℝ) ^ 18 * (10 : ℝ) ^ 4) =
        (2 : ℝ) ^ 4608 * (10 : ℝ) ^ 814 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      calc (2 : ℝ) ^ (34 * 135) * (10 : ℝ) ^ (6 * 135) * ((2 : ℝ) ^ 18 * (10 : ℝ) ^ 4)
          = ((2 : ℝ) ^ (34 * 135) * (2 : ℝ) ^ 18) * ((10 : ℝ) ^ (6 * 135) * (10 : ℝ) ^ 4) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (2 : ℝ) ^ 4608 * (10 : ℝ) ^ 814 := by rw [← pow_add, ← pow_add]
    rw [hL, hR] at hmul
    have hM814 : (10 : ℝ) ^ 814 < M₉₆ ^ 814 := pow_lt_pow_left₀ hM10 (by norm_num) (by decide)
    exact lt_trans hmul (mul_lt_mul_of_pos_left hM814 (by positivity))
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀.one_le
  have hle_r : (q₃ : ℝ) ^ 12 ≤ ((q₀ : ℝ) * (q_b : ℝ)) ^ 13 := by exact_mod_cast hle
  by_cases hu_eq4 : u = 4
  · have hqb4_r : (q_b : ℝ) ^ 4 < (q₀ : ℝ) ^ 11 := by exact_mod_cast hqb4_bound.1 hu_eq4
    have hq0_645 : (q₀ : ℝ) ^ 645 < M₉₆ ^ 5422 := by
      have h1 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13824 <
          (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179 := by
        have hstep1 : (q₀ : ℝ) ^ (4608 * (u - 1)) = (q₀ : ℝ) ^ 13824 := by rw [hu_eq4]
        rw [hstep1] at h48
        have hstep2 : ((q_b : ℝ) ^ 4) ^ 1189 < ((q₀ : ℝ) ^ 11) ^ 1189 :=
          pow_lt_pow_left₀ hqb4_r (by positivity) (by decide)
        have hstep3 := lt_trans h48 (mul_lt_mul_of_pos_left hstep2 (by positivity))
        have hR : (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q₀ : ℝ) ^ 11) ^ 1189 =
            (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179 := by
          rw [← pow_mul, mul_assoc, ← pow_add]
        rwa [hR] at hstep3
      have h2 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13824 <
          (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ 13179 := by
        calc (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13824
            < (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179 := h1
          _ < ((2 : ℝ) ^ 4608 * M₉₆ ^ 814) * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179 := by
              have := mul_lt_mul_of_pos_right hconst_bound (by positivity : (0 : ℝ) < M₉₆ ^ 4608 * (q₀ : ℝ) ^ 13179)
              simpa only [mul_assoc] using this
          _ = (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ 13179 := by
              rw [mul_assoc ((2 : ℝ) ^ 4608), ← pow_add]
      have hspL : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13824 = (q₀ : ℝ) ^ 645 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13179) := by
        have hadd : (q₀ : ℝ) ^ 13824 = (q₀ : ℝ) ^ 645 * (q₀ : ℝ) ^ 13179 := by rw [← pow_add]
        rw [hadd]; simp only [mul_assoc, mul_left_comm, mul_comm]
      have hspR : (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ 13179 = M₉₆ ^ 5422 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13179) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
      rw [hspL, hspR] at h2
      exact lt_of_mul_lt_mul_right h2 (by positivity)
    have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 9 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_645 (by decide)
    refine ⟨hu4, hq0_lt, ?_⟩
    have hrad48 : (((q₀ * q_b * q₃ : ℕ) : ℝ)) ^ 48 < (M₉₆ ^ 72) ^ 48 := by
      push_cast
      have hqb_100 : (q_b : ℝ) ^ 100 < (q₀ : ℝ) ^ 275 := by
        simpa only [← pow_mul] using pow_lt_pow_left₀ hqb4_r (by positivity) (by decide : 25 ≠ 0)
      have hq3_48 : (q₃ : ℝ) ^ 48 ≤ (q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52 := by
        simpa only [← pow_mul, mul_pow] using pow_le_pow_left₀ (by positivity) hle_r 4
      calc ((q₀ : ℝ) * (q_b : ℝ) * (q₃ : ℝ)) ^ 48
          = (q₀ : ℝ) ^ 48 * (q_b : ℝ) ^ 48 * (q₃ : ℝ) ^ 48 := by rw [mul_pow, mul_pow]
        _ ≤ (q₀ : ℝ) ^ 48 * (q_b : ℝ) ^ 48 * ((q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52) :=
            mul_le_mul_of_nonneg_left hq3_48 (by positivity)
        _ = ((q₀ : ℝ) ^ 48 * (q₀ : ℝ) ^ 52) * ((q_b : ℝ) ^ 48 * (q_b : ℝ) ^ 52) := by ring
        _ = (q₀ : ℝ) ^ 100 * (q_b : ℝ) ^ 100 := by rw [← pow_add, ← pow_add]
        _ < (q₀ : ℝ) ^ 100 * (q₀ : ℝ) ^ 275 := mul_lt_mul_of_pos_left hqb_100 (by positivity)
        _ = (q₀ : ℝ) ^ 375 := by rw [← pow_add]
        _ ≤ (q₀ : ℝ) ^ 384 := pow_le_pow_right₀ hq0_ge1 (by decide)
        _ < (M₉₆ ^ 9) ^ 384 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
        _ = (M₉₆ ^ 72) ^ 48 := by rw [← pow_mul, ← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 48 (by positivity) hrad48
  · have hu5 : 5 ≤ u := by omega
    have hu7 : u ≤ 7 := by omega
    have hqb4_r : (q_b : ℝ) ^ 4 < (q₀ : ℝ) ^ (u + 8) := by exact_mod_cast hqb4_bound.2 hu5
    have hq0_2875 : (q₀ : ℝ) ^ 2875 < M₉₆ ^ 5422 := by
      have hexp_ge : 2875 + (100 + 1189 * (u + 8)) ≤ 4608 * (u - 1) := by omega
      have h1 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8))) <
          (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
        have hL : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8))) ≤
            (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (4608 * (u - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq0_ge1 hexp_ge) (by positivity)
        have hstep2 : ((q_b : ℝ) ^ 4) ^ 1189 < ((q₀ : ℝ) ^ (u + 8)) ^ 1189 :=
          pow_lt_pow_left₀ hqb4_r (by positivity) (by decide)
        have hstep3 := lt_trans (lt_of_le_of_lt hL h48) (mul_lt_mul_of_pos_left hstep2 (by positivity))
        have hR : (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ 100 * ((q₀ : ℝ) ^ (u + 8)) ^ 1189 =
            (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
          rw [← pow_mul, mul_assoc, ← pow_add, mul_comm (u + 8) 1189]
        rwa [hR] at hstep3
      have h2 : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8))) <
          (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
        calc (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8)))
            < (3 : ℝ) ^ 4608 * M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := h1
          _ < ((2 : ℝ) ^ 4608 * M₉₆ ^ 814) * M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
              have := mul_lt_mul_of_pos_right hconst_bound
                (by positivity : (0 : ℝ) < M₉₆ ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)))
              simpa only [mul_assoc] using this
          _ = (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) := by
              rw [mul_assoc ((2 : ℝ) ^ 4608), ← pow_add]
      have hspL : (2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (2875 + (100 + 1189 * (u + 8))) =
          (q₀ : ℝ) ^ 2875 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8))) := by
        rw [pow_add]; simp only [mul_assoc, mul_left_comm, mul_comm]
      have hspR : (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) =
          M₉₆ ^ 5422 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8))) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
      rw [hspL, hspR] at h2
      exact lt_of_mul_lt_mul_right h2 (by positivity)
    have hq0_lt2 : (q₀ : ℝ) < M₉₆ ^ 2 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_2875 (by decide)
    have hq0_lt9 : (q₀ : ℝ) < M₉₆ ^ 9 := lt_of_lt_of_le hq0_lt2 (pow_le_pow_right₀ hM1 (by decide))
    refine ⟨hu4, hq0_lt9, ?_⟩
    have hrad48 : (((q₀ * q_b * q₃ : ℕ) : ℝ)) ^ 48 < (M₉₆ ^ 72) ^ 48 := by
      push_cast
      have hqb4_15 : (q_b : ℝ) ^ 4 < (q₀ : ℝ) ^ 15 :=
        lt_of_lt_of_le hqb4_r (pow_le_pow_right₀ hq0_ge1 (by omega))
      have hqb_100 : (q_b : ℝ) ^ 100 < (q₀ : ℝ) ^ 375 := by
        simpa only [← pow_mul] using pow_lt_pow_left₀ hqb4_15 (by positivity) (by decide : 25 ≠ 0)
      have hq3_48 : (q₃ : ℝ) ^ 48 ≤ (q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52 := by
        simpa only [← pow_mul, mul_pow] using pow_le_pow_left₀ (by positivity) hle_r 4
      calc ((q₀ : ℝ) * (q_b : ℝ) * (q₃ : ℝ)) ^ 48
          = (q₀ : ℝ) ^ 48 * (q_b : ℝ) ^ 48 * (q₃ : ℝ) ^ 48 := by rw [mul_pow, mul_pow]
        _ ≤ (q₀ : ℝ) ^ 48 * (q_b : ℝ) ^ 48 * ((q₀ : ℝ) ^ 52 * (q_b : ℝ) ^ 52) :=
            mul_le_mul_of_nonneg_left hq3_48 (by positivity)
        _ = ((q₀ : ℝ) ^ 48 * (q₀ : ℝ) ^ 52) * ((q_b : ℝ) ^ 48 * (q_b : ℝ) ^ 52) := by ring
        _ = (q₀ : ℝ) ^ 100 * (q_b : ℝ) ^ 100 := by rw [← pow_add, ← pow_add]
        _ < (q₀ : ℝ) ^ 100 * (q₀ : ℝ) ^ 375 := mul_lt_mul_of_pos_left hqb_100 (by positivity)
        _ = (q₀ : ℝ) ^ 475 := by rw [← pow_add]
        _ ≤ (q₀ : ℝ) ^ 1728 := pow_le_pow_right₀ hq0_ge1 (by decide)
        _ < (M₉₆ ^ 2) ^ 1728 := pow_lt_pow_left₀ hq0_lt2 (by positivity) (by decide)
        _ = (M₉₆ ^ 72) ^ 48 := by rw [← pow_mul, ← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 48 (by positivity) hrad48

end Strategy.Proofs

#print axioms Strategy.Proofs.sector2_phi3_prime_pow_n24_abc
#print axioms Strategy.Proofs.sector2_e3_threshold_n96_abc
#print axioms Strategy.Proofs.sector2_e0_four_caseA_branchA1_n96_abc
#print axioms Strategy.Proofs.sector2_v1_eb_ge_two_e0_four_caseB_k1_n96_abc
#print axioms Strategy.Proofs.sector2_v1_eb_ge_two_e0_four_caseA_branchA3_n96_abc
"""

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
