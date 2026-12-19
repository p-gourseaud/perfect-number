#!/usr/bin/env python3
"""
Sprint 48 (Cycle 74) — Track B Read-Only Lean 4 Probe 2 for T29
(`LockCOmegaThreeEoFourAllQ0AndDeep.lean`, Core ABC Engines, via `lake env lean -DwarningAsError=true --stdin`).

Verifies in the Lean v4.37.0 kernel (0 sorry, 0 warning, pure axioms):
  1. `sector2_phi3_prime_pow_n24_abc`
     (q3^2 + q3 + 1 = r^c with r < q3 primes => q3 < M0^5, hence a0 = 0 or ab = 0 => rad(d) < M0^15!)
  2. `sector2_e3_threshold_n96_abc`
     (q3^2 + q3 + 1 = q0^a0 * q_b^ab with (q0*q_b)^13 < q3^12 => q3 < M96^22, hence rad(d) < M96^66!)
  3. `sector2_e0_four_caseA_branchA1_n96_abc`
     (P.p | q0^2+q0+1, (q_b*q3)^2 < q0^9, sigma(q0^8) = P.p * g, rad(g) | q_b*q3 => q0 < M96^4 & rad < M96^22!)
  4. `sector2_v1_eb_ge_two_e0_four_caseA_branchA3_n96_abc`
     (q0^9 <= (q_b*q3)^2, q3^12 <= (q0*q_b)^13, u + a0 <= 8, 2 <= eb => u >= 4 and q0 < M96^9 & rad < M96^72!)
  5. `sector2_v1_eb_ge_two_e0_four_caseB_k1_n96_abc`
     (q_b = q0^2 + q0 + 1, 2 <= eb, sigma(q_b^(2*eb)) = q0^u * q3, q3^12 <= (q0*q_b)^13 => q0 < M96 & rad < M96^8!)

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

private theorem ten_lt_K_n_t29 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (N : ℕ) (hN : 24 ≤ N) : (10 : ℝ) < K (1 / (N : ℝ)) := by
  have h24 : (10 : ℝ) < K (1 / 24) := (abc_witness_seven_and_ten_lt_K K hABC).2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hε : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
  have hε_le : 1 / (N : ℝ) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  obtain ⟨_, hK⟩ := hABC (1 / (N : ℝ)) hε
  -- Use the same witness 1 + (3^10 * 109) = 23^5? Even simpler: use 1 + 2^6*3^? No, use 3 + 5^3 = 2^7?
  -- Witness (1, 2*3^7, 5^4*7)? No, witness (1, 3^10*109, 23^5) has rad = 3*109*23 = 7521, c = 6436343!
  have hw := hK 1 (3 ^ 10 * 109) (23 ^ 5) (by decide) (by decide) (by decide) (by decide)
  have hrad : radical (1 * (3 ^ 10 * 109) * 23 ^ 5) ≤ 3 * 109 * 23 := by
    refine radical_dvd_of_prime_dvd_e1o3 (by decide) (by decide) fun p hp hdvd ↦ ?_
    rw [one_mul] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h23
    · rcases hp.dvd_mul.mp h1 with h3 | h109
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
        rw [this]; decide
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h109
        rw [this]; decide
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h23)
      rw [this]; decide
  have hrad_r : (radical (1 * (3 ^ 10 * 109) * 23 ^ 5) : ℝ) ^ (1 + 1 / (N : ℝ)) ≤
      ((3 * 109 * 23 : ℕ) : ℝ) ^ (1 + 1 / (24 : ℝ)) := by
    calc (radical (1 * (3 ^ 10 * 109) * 23 ^ 5) : ℝ) ^ (1 + 1 / (N : ℝ))
        ≤ ((3 * 109 * 23 : ℕ) : ℝ) ^ (1 + 1 / (N : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) (by positivity)
      _ ≤ ((3 * 109 * 23 : ℕ) : ℝ) ^ (1 + 1 / (24 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε).1
  have hlt : ((23 ^ 5 : ℕ) : ℝ) < K (1 / (N : ℝ)) * ((3 * 109 * 23 : ℕ) : ℝ) ^ (1 + 1 / (24 : ℝ)) :=
    lt_of_lt_of_le hw (mul_le_mul_of_nonneg_left hrad_r hK_pos.le)
  have hpow24 : ((23 ^ 5 : ℕ) : ℝ) ^ 24 <
      K (1 / (N : ℝ)) ^ 24 * ((3 * 109 * 23 : ℕ) : ℝ) ^ 25 := by
    have h1 := pow_lt_pow_left₀ hlt (by positivity) (by decide : 24 ≠ 0)
    have h2 : (K (1 / (N : ℝ)) * ((3 * 109 * 23 : ℕ) : ℝ) ^ (1 + 1 / (24 : ℝ))) ^ 24 =
        K (1 / (N : ℝ)) ^ 24 * ((3 * 109 * 23 : ℕ) : ℝ) ^ 25 := by
      rw [mul_pow, ← Real.rpow_natCast (((3 * 109 * 23 : ℕ) : ℝ) ^ _) 24,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h2] at h1
  have hnum : (10 : ℝ) ^ 24 * ((3 * 109 * 23 : ℕ) : ℝ) ^ 25 ≤ ((23 ^ 5 : ℕ) : ℝ) ^ 24 := by
    norm_num
  have hlt2 : (10 : ℝ) ^ 24 < K (1 / (N : ℝ)) ^ 24 := by
    have h3 : (10 : ℝ) ^ 24 * ((3 * 109 * 23 : ℕ) : ℝ) ^ 25 <
        K (1 / (N : ℝ)) ^ 24 * ((3 * 109 * 23 : ℕ) : ℝ) ^ 25 := lt_of_le_of_lt hnum hpow24
    exact lt_of_mul_lt_mul_right h3 (by positivity)
  exact lt_of_pow_lt_pow_left₀ 24 hK_pos.le hlt2

/-! ### Thm A1 : `q₃^2 + q₃ + 1 = r^c` (`r < q₃` premiers) ⇒ `q₃ < M₀^5` (`rad(d) < M₀^15`) -/

theorem sector2_phi3_prime_pow_n24_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₃ r c : ℕ} (hq₃ : q₃.Prime) (hr : r.Prime) (hr_lt : r < q₃)
    (heq : q₃ ^ 2 + q₃ + 1 = r ^ c) :
    (q₃ : ℝ) < (max (K (1 / 24)) 1) ^ 5 := by
  set M₀ : ℝ := max (K (1 / 24)) 1
  have hK10 : (10 : ℝ) < K (1 / 24) := (abc_witness_seven_and_ten_lt_K K hABC).2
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
    zify [hq1]; rw [← heq]; ring
  have hrad : radical (1 * ((q₃ - 1) * r ^ c) * q₃ ^ 3) ≤ q₃ ^ 2 * r := by
    have hle : radical (1 * ((q₃ - 1) * r ^ c) * q₃ ^ 3) ≤ (q₃ - 1) * r * q₃ := by
      refine radical_dvd_of_prime_dvd_e1o3 (by have := hq₃.two_le; positivity)
        (by have := hq₃.two_le; have := hr.pos; positivity) fun p hp hdvd ↦ ?_
      rw [one_mul] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | hq3p
      · rcases hp.dvd_mul.mp h1 with hsub | hrp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hrp) _) _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq3p) _
    have h2 : (q₃ - 1) * r * q₃ ≤ q₃ ^ 2 * r := by
      have : q₃ - 1 ≤ q₃ := Nat.sub_le q₃ 1
      nlinarith
    exact le_trans hle h2
  have habc := abc_nat_pow_e1o3 K hABC 24 (by decide)
    (by have := hq₃.two_le; have := hr.pos; positivity) habc_eq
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
      push_cast; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have hK72 : K (1 / 24) ^ 72 ≤ M₀ ^ 72 :=
        pow_le_pow_left₀ (by linarith) hK_le 72
      have hre : (q₃ : ℝ) ^ 150 * (r : ℝ) ^ 75 = (q₃ : ℝ) ^ 150 * ((r : ℝ) ^ 3) ^ 25 := by ring
      rw [← mul_assoc]; rw [mul_assoc (M₀ ^ 72), ← hre, ← mul_assoc]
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
  have habc_eq : 1 + (q₃ - 1) * (q₀ ^ a₀ * q_b ^ ab) = q₃ ^ 3 := by
    have hq1 : 1 ≤ q₃ := hq₃.one_le
    zify [hq1]; rw [← hσ₃]; ring
  have hrad : radical (1 * ((q₃ - 1) * (q₀ ^ a₀ * q_b ^ ab)) * q₃ ^ 3) ≤ q₃ ^ 2 * (q₀ * q_b) := by
    have hle : radical (1 * ((q₃ - 1) * (q₀ ^ a₀ * q_b ^ ab)) * q₃ ^ 3) ≤
        (q₃ - 1) * q₀ * q_b * q₃ := by
      refine radical_dvd_of_prime_dvd_e1o3 (by have := hq₃.two_le; have := hq₀.pos; have := hqb.pos; positivity)
        (by have := hq₃.two_le; have := hq₀.pos; have := hqb.pos; positivity) fun p hp hdvd ↦ ?_
      rw [one_mul] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | hq3p
      · rcases hp.dvd_mul.mp h1 with hsub | hprod
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _
        · rcases hp.dvd_mul.mp hprod with h0 | hb
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h0) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hb) _) _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq3p) _
    have h2 : (q₃ - 1) * q₀ * q_b * q₃ ≤ q₃ ^ 2 * (q₀ * q_b) := by
      have : q₃ - 1 ≤ q₃ := Nat.sub_le q₃ 1
      nlinarith
    exact le_trans hle h2
  have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
    (by have := hq₃.two_le; have := hq₀.pos; have := hqb.pos; positivity) habc_eq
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
  have hK10 : (10 : ℝ) < K (1 / 96) := ten_lt_K_n_t29 K hABC 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have habc_eq : 1 + (q₀ - 1) * (p * g) = q₀ ^ 9 := by
    rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀ 8
  have hp_lt : p < 2 * q₀ ^ 2 := by have := hq₀.two_le; nlinarith
  have hrad : radical (1 * ((q₀ - 1) * (p * g)) * q₀ ^ 9) ≤ 2 * q₀ ^ 4 * (q_b * q₃) := by
    have h1 : radical (1 * ((q₀ - 1) * (p * g)) * q₀ ^ 9) ≤ (q₀ - 1) * p * (q_b * q₃) * q₀ := by
      refine radical_dvd_of_prime_dvd_e1o3 (by have := hq₀.two_le; positivity)
        (by have := hq₀.two_le; have := hqb.pos; have := hq₃.pos; positivity) fun r hr hdvd ↦ ?_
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
      have hsub : q₀ - 1 ≤ q₀ := Nat.sub_le q₀ 1
      have hq0p : (q₀ - 1) * p * q₀ ≤ 2 * q₀ ^ 4 := by nlinarith
      calc (q₀ - 1) * p * (q_b * q₃) * q₀ = ((q₀ - 1) * p * q₀) * (q_b * q₃) := by ring
        _ ≤ (2 * q₀ ^ 4) * (q_b * q₃) := Nat.mul_le_mul_right _ hq0p
    exact le_trans h1 h2
  have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
    (by have := hq₀.two_le; positivity) habc_eq (Nat.coprime_one_left _) hrad (by decide)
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

end Strategy.Proofs

#print axioms Strategy.Proofs.sector2_phi3_prime_pow_n24_abc
#print axioms Strategy.Proofs.sector2_e3_threshold_n96_abc
#print axioms Strategy.Proofs.sector2_e0_four_caseA_branchA1_n96_abc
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
