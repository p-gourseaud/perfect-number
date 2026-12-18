#!/usr/bin/env python3
"""
Sprint 17 (Cycle 43) — Track B (T10 : LockCOmegaTwoComplete.lean)
Sondes Lean v4.37.0 lecture seule (`lake env lean --stdin -DwarningAsError=true`), 0 `sorry`, `#print axioms` :
  - Sonde D : Moteurs complets S1 :
              `s1_e_star_eq_one_nat_bound` (100 % N) et
              `s1_e_star_ge_two_abc_bound` (abc eps = 1/24, exposants 42 / 96 / 100).
  - Sonde E : Moteur S2 Cas 2 (100 % N, zéro R) :
              `s2_large_w_primes_nat_bound` (`q₀ < 2 ^ 16 * q₁ ^ (4 * D + 4)`).
  - Sonde F : Moteur S2 Cas 2b (`M = 40, eps = 1 / 239`, anti-IMP-04 sur 239/240) :
              `s2_case2b_three_in_sv_abc_bound` (`q₀ < max (2 ^ 160) (3 ^ 240 * M₂₃₉ ^ 239)`).
"""

import subprocess
import sys
import time

HEADER = """module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockCOmegaTwoDeep
public import Strategy.Proofs.AssemblyStatusV3
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma
"""


def run_lean_probe(code: str, warn_as_error: bool = True) -> tuple[int, float, str, str]:
    cmd = ["lake", "env", "lean", "--stdin"]
    if warn_as_error:
        cmd.append("-DwarningAsError=true")
    t0 = time.monotonic()
    proc = subprocess.run(cmd, input=code, text=True, capture_output=True)
    dt = time.monotonic() - t0
    return proc.returncode, dt, proc.stdout, proc.stderr


def sonde_d() -> bool:
    print("=" * 92)
    print("SONDE D — Moteurs S1 (`s1_e_star_eq_one_nat_bound` + `s1_e_star_ge_two_abc_bound`)")
    print("=" * 92)

    code_d = HEADER + """
public section

/-- Moteur S1 (`e* = 1`, 100 % `ℕ`) : si `q₀ = σ 1 (q₁ ^ (D + t))`, `2 v₀^2 r*^2 = q₀^2 + q₀ + 2`
et `r*^2 + r* + 1 = q₀ q₁^t`, alors `q₀ < 2 * v₀ ^ 2 * (q₁ - 1) * (2 * v₀ + 1)`. -/
theorem s1_e_star_eq_one_nat_bound
    {q₀ q₁ v₀ rstar D t : ℕ} (hq₁ : q₁.Prime) (hv₀ : 0 < v₀)
    (hσ_q₀ : q₀ = σ 1 (q₁ ^ (D + t)))
    (h2v2 : 2 * v₀ ^ 2 * rstar ^ 2 = q₀ ^ 2 + q₀ + 2)
    (hσ_r : rstar ^ 2 + rstar + 1 = q₀ * q₁ ^ t) :
    q₀ < 2 * v₀ ^ 2 * (q₁ - 1) * (2 * v₀ + 1) := by
  have hq₁_ge2 : 2 ≤ q₁ := hq₁.two_le
  by_cases hsmall : q₀ ≤ 2 * v₀ ^ 2 + 2
  · have h1 : 2 * v₀ ^ 2 + 2 < 2 * v₀ ^ 2 * (2 * v₀ + 1) := by
      have hv1 : 1 ≤ v₀ := hv₀
      have hv2 : 1 ≤ v₀ ^ 2 := one_le_pow₀ hv1
      nlinarith
    have h2 : 2 * v₀ ^ 2 * (2 * v₀ + 1) ≤ 2 * v₀ ^ 2 * (q₁ - 1) * (2 * v₀ + 1) := by
      have hqm1 : 1 ≤ q₁ - 1 := by omega
      have hmul : 2 * v₀ ^ 2 * 1 ≤ 2 * v₀ ^ 2 * (q₁ - 1) := Nat.mul_le_mul_left _ hqm1
      simpa only [mul_one] using Nat.mul_le_mul_right (2 * v₀ + 1) hmul
    omega
  · have hsmall : 2 * v₀ ^ 2 + 2 < q₀ := Nat.lt_of_not_ge hsmall
    have hv1 : 1 ≤ v₀ := hv₀
    have hv2_ge1 : 1 ≤ v₀ ^ 2 := one_le_pow₀ hv1
    have hq₀_ge5 : 5 ≤ q₀ := by nlinarith
    have hvr_lt : v₀ * rstar < q₀ := by
      have hsq : (v₀ * rstar) ^ 2 < q₀ ^ 2 := by
        have h1 : 2 * (v₀ * rstar) ^ 2 = q₀ ^ 2 + q₀ + 2 := by
          calc
            2 * (v₀ * rstar) ^ 2 = 2 * v₀ ^ 2 * rstar ^ 2 := by ring
            _ = q₀ ^ 2 + q₀ + 2 := h2v2
        nlinarith
      nlinarith
    have hsum : q₀ ^ 2 + q₀ + 2 + 2 * v₀ ^ 2 * (rstar + 1) = 2 * v₀ ^ 2 * q₀ * q₁ ^ t := by
      calc
        q₀ ^ 2 + q₀ + 2 + 2 * v₀ ^ 2 * (rstar + 1)
            = 2 * v₀ ^ 2 * rstar ^ 2 + 2 * v₀ ^ 2 * (rstar + 1) := by rw [h2v2]
        _ = 2 * v₀ ^ 2 * (rstar ^ 2 + rstar + 1) := by ring
        _ = 2 * v₀ ^ 2 * (q₀ * q₁ ^ t) := by rw [hσ_r]
        _ = 2 * v₀ ^ 2 * q₀ * q₁ ^ t := by ring
    have hq₀_lt_lhs : q₀ + 1 < 2 * v₀ ^ 2 * q₁ ^ t := by
      have hmul : q₀ * (q₀ + 1) < q₀ * (2 * v₀ ^ 2 * q₁ ^ t) := by
        calc
          q₀ * (q₀ + 1) = q₀ ^ 2 + q₀ := by ring
          _ < q₀ ^ 2 + q₀ + 2 + 2 * v₀ ^ 2 * (rstar + 1) := by omega
          _ = 2 * v₀ ^ 2 * q₀ * q₁ ^ t := hsum
          _ = q₀ * (2 * v₀ ^ 2 * q₁ ^ t) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    set M : ℕ := 2 * v₀ ^ 2 * q₁ ^ t - q₀
    have hM_ge2 : 2 ≤ M := by dsimp only [M]; omega
    have hM_add : q₀ + M = 2 * v₀ ^ 2 * q₁ ^ t := by dsimp only [M]; omega
    have hq₀M : q₀ * M = q₀ + 2 + 2 * v₀ ^ 2 * (rstar + 1) := by
      have h1 : q₀ * (q₀ + M) = 2 * v₀ ^ 2 * q₀ * q₁ ^ t := by
        rw [hM_add]; ring
      nlinarith
    have hM_le : M ≤ 2 * v₀ + 1 := by
      have hmul : q₀ * M < q₀ * (2 * v₀ + 2) := by
        have hvr_mul : 2 * v₀ * (v₀ * rstar) < 2 * v₀ * q₀ :=
          Nat.mul_lt_mul_of_pos_left hvr_lt (by omega)
        have hre : 2 * v₀ ^ 2 * (rstar + 1) = 2 * v₀ * (v₀ * rstar) + 2 * v₀ ^ 2 := by ring
        nlinarith
      have hlt : M < 2 * v₀ + 2 := Nat.lt_of_mul_lt_mul_left hmul
      omega
    have hgeom : 1 + (q₁ - 1) * q₀ = q₁ ^ (D + 1) * q₁ ^ t := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq₁ (D + t)
      rw [← hσ_q₀, show D + t + 1 = (D + 1) + t by omega, pow_add] at h
      exact h
    have hid : 2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t + 1 = q₁ ^ (D + 1) * q₁ ^ t + (q₁ - 1) * M := by
      have h1 : (q₁ - 1) * (q₀ + M) = (q₁ - 1) * (2 * v₀ ^ 2 * q₁ ^ t) :=
        congrArg ((q₁ - 1) * ·) hM_add
      calc
        2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t + 1
            = (q₁ - 1) * (2 * v₀ ^ 2 * q₁ ^ t) + 1 := by ring
        _ = (q₁ - 1) * (q₀ + M) + 1 := by rw [← h1]
        _ = (1 + (q₁ - 1) * q₀) + (q₁ - 1) * M := by ring
        _ = q₁ ^ (D + 1) * q₁ ^ t + (q₁ - 1) * M := by rw [hgeom]
    have hqm1_M_ge2 : 2 ≤ (q₁ - 1) * M := by
      have hqm1 : 1 ≤ q₁ - 1 := by omega
      nlinarith
    have hqD1_lt : q₁ ^ (D + 1) < 2 * v₀ ^ 2 * (q₁ - 1) := by
      have hmul : q₁ ^ (D + 1) * q₁ ^ t < (2 * v₀ ^ 2 * (q₁ - 1)) * q₁ ^ t := by omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    set Δ : ℕ := 2 * v₀ ^ 2 * (q₁ - 1) - q₁ ^ (D + 1)
    have hΔ_ge1 : 1 ≤ Δ := by dsimp only [Δ]; omega
    have hΔ_eq : Δ * q₁ ^ t + 1 = (q₁ - 1) * M := by
      have hsub : Δ + q₁ ^ (D + 1) = 2 * v₀ ^ 2 * (q₁ - 1) := by dsimp only [Δ]; omega
      have hmul : (Δ + q₁ ^ (D + 1)) * q₁ ^ t = 2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t :=
        congrArg (· * q₁ ^ t) hsub
      rw [add_mul] at hmul
      omega
    have hqt_lt : q₁ ^ t < (q₁ - 1) * M := by
      have hle : q₁ ^ t ≤ Δ * q₁ ^ t := by
        simpa only [one_mul] using Nat.mul_le_mul_right (q₁ ^ t) hΔ_ge1
      omega
    have hmul_q₀ : (q₁ - 1) * q₀ < (q₁ - 1) * (2 * v₀ ^ 2 * (q₁ - 1) * M) := by
      calc
        (q₁ - 1) * q₀ < 1 + (q₁ - 1) * q₀ := by omega
        _ = q₁ ^ (D + 1) * q₁ ^ t := hgeom
        _ < (2 * v₀ ^ 2 * (q₁ - 1)) * ((q₁ - 1) * M) := Nat.mul_lt_mul'' hqD1_lt hqt_lt
        _ = (q₁ - 1) * (2 * v₀ ^ 2 * (q₁ - 1) * M) := by ring
    have hq₀_lt_M : q₀ < 2 * v₀ ^ 2 * (q₁ - 1) * M := Nat.lt_of_mul_lt_mul_left hmul_q₀
    exact lt_of_lt_of_le hq₀_lt_M (Nat.mul_le_mul_left _ hM_le)

/-- Moteur S1 (`e* ≥ 2`, *abc* à `ε = 1 / 24`) :
de `7 + (2 q₀ + 1)^2 = 8 v₀^2 r*^(2 e*)`, `2 ≤ e*`, `¬(7 ∣ v₀ * r*^e*)`,
on déduit `q₀^42 < K(1/24)^96 * (14 v₀)^100` et, dès `K(1/24) < M₀`, `q₀ < M₀^3 * (14 v₀)^3`. -/
theorem s1_e_star_ge_two_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ v₀ rstar estar : ℕ} (hv₀ : 0 < v₀) (hrstar : 0 < rstar)
    (hestar : 2 ≤ estar) (hndvd7 : ¬ (7 ∣ v₀ * rstar ^ estar))
    (heq : 7 + (2 * q₀ + 1) ^ 2 = 8 * v₀ ^ 2 * rstar ^ (2 * estar)) :
    ((q₀ : ℝ) ^ 42 < K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100) ∧
    (∀ M₀ : ℕ, K (1 / 24) < (M₀ : ℝ) → q₀ < M₀ ^ 3 * (14 * v₀) ^ 3) := by
  set a_abc : ℕ := 7
  set b_abc : ℕ := (2 * q₀ + 1) ^ 2
  set c_abc : ℕ := 8 * v₀ ^ 2 * rstar ^ (2 * estar)
  have ha_pos : 0 < a_abc := by decide
  have hb_pos : 0 < b_abc := pow_pos (by omega) 2
  have hc_pos : 0 < c_abc := by dsimp only [c_abc]; positivity
  have hab_eq : a_abc + b_abc = c_abc := heq
  have h7_prime : Nat.Prime 7 := by norm_num
  have hcop : Nat.Coprime a_abc b_abc := by
    dsimp only [a_abc, b_abc]
    refine Nat.Coprime.pow_right 2 ?_
    rw [h7_prime.coprime_iff_not_dvd]
    intro h7
    have h7_b : 7 ∣ (2 * q₀ + 1) ^ 2 := dvd_pow h7 (by decide : 2 ≠ 0)
    have h7_c : 7 ∣ 8 * v₀ ^ 2 * rstar ^ (2 * estar) := by
      change 7 ∣ c_abc
      rw [← hab_eq]
      exact dvd_add (dvd_refl 7) h7_b
    have h7_sq : 7 ∣ 8 * (v₀ * rstar ^ estar) ^ 2 := by
      have hre : 8 * (v₀ * rstar ^ estar) ^ 2 = 8 * v₀ ^ 2 * rstar ^ (2 * estar) := by
        rw [mul_pow, ← pow_mul, mul_comm estar 2]; ring
      rwa [hre]
    rcases h7_prime.dvd_mul.mp h7_sq with h78 | h7v
    · exact absurd h78 (by decide)
    · exact hndvd7 (h7_prime.dvd_of_dvd_pow h7v)
  -- Majoration du radical : rad(a_abc * b_abc * c_abc) ≤ 14 * v₀ * (2 * q₀ + 1) * rstar
  have hB_pos : 0 < 14 * v₀ * (2 * q₀ + 1) * rstar := by positivity
  have hrad_le : radical (a_abc * b_abc * c_abc) ≤ 14 * v₀ * (2 * q₀ + 1) * rstar := by
    refine radical_le_of_primeFactors_dvd hB_pos fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ a_abc * b_abc * c_abc := Nat.dvd_of_mem_primeFactors hp
    dsimp only [a_abc, b_abc, c_abc] at hp_dvd
    rcases hp_prime.dvd_mul.mp hp_dvd with hab | hc
    · rcases hp_prime.dvd_mul.mp hab with h7 | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_trans h7 (by decide : 7 ∣ 14)) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_prime.dvd_of_dvd_pow hb) _) _
    · rcases hp_prime.dvd_mul.mp hc with h8v2 | hrp
      · rcases hp_prime.dvd_mul.mp h8v2 with h8 | hv2
        · have hp2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow
            (by simpa only [show (8 : ℕ) = 2 ^ 3 by decide] using h8)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans hp2 (by decide : 2 ∣ 14)) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hp_prime.dvd_of_dvd_pow hv2) _) _) _
      · exact dvd_mul_of_dvd_right (hp_prime.dvd_of_dvd_pow hrp) _
  -- rad^4 < (14 * v₀)^4 * c^3
  have hb_lt_c : b_abc < c_abc := by omega
  have hr4_le_c : rstar ^ 4 ≤ c_abc := by
    dsimp only [c_abc]
    have hpow : rstar ^ 4 ≤ rstar ^ (2 * estar) :=
      Nat.pow_le_pow_right hrstar (by omega : 4 ≤ 2 * estar)
    have h8v : 1 ≤ 8 * v₀ ^ 2 := by
      have : 1 ≤ v₀ ^ 2 := one_le_pow₀ hv₀
      omega
    calc
      rstar ^ 4 ≤ rstar ^ (2 * estar) := hpow
      _ = 1 * rstar ^ (2 * estar) := (one_mul _).symm
      _ ≤ (8 * v₀ ^ 2) * rstar ^ (2 * estar) := Nat.mul_le_mul_right _ h8v
  have hrad4_lt : radical (a_abc * b_abc * c_abc) ^ 4 < (14 * v₀) ^ 4 * c_abc ^ 3 := by
    have hb2_lt : b_abc ^ 2 < c_abc ^ 2 := Nat.pow_lt_pow_left hb_lt_c (by decide : 2 ≠ 0)
    have hbr_lt : b_abc ^ 2 * rstar ^ 4 < c_abc ^ 3 := by
      calc
        b_abc ^ 2 * rstar ^ 4 < c_abc ^ 2 * rstar ^ 4 :=
            Nat.mul_lt_mul_of_pos_right hb2_lt (pow_pos hrstar 4)
        _ ≤ c_abc ^ 2 * c_abc := Nat.mul_le_mul_left _ hr4_le_c
        _ = c_abc ^ 3 := by ring
    calc
      radical (a_abc * b_abc * c_abc) ^ 4
          ≤ (14 * v₀ * (2 * q₀ + 1) * rstar) ^ 4 := Nat.pow_le_pow_left hrad_le 4
      _ = (14 * v₀) ^ 4 * (b_abc ^ 2 * rstar ^ 4) := by dsimp only [b_abc]; ring
      _ < (14 * v₀) ^ 4 * c_abc ^ 3 :=
          Nat.mul_lt_mul_of_pos_left hbr_lt (pow_pos (by positivity) 4)
  -- Application d'abc à ε = 1 / 24 ==> c^21 < K(1/24)^96 * (14 * v₀)^100
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  have habc := hABC_bound a_abc b_abc c_abc ha_pos hb_pos hab_eq hcop
  have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
  rw [h25] at habc
  have hpow24 := pow_lt_pow_left₀ habc (Nat.cast_nonneg _) (by decide : 24 ≠ 0)
  have hR24 : (K (1 / 24) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) ^ 24 =
      K (1 / 24) ^ 24 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 25 := by
    rw [mul_pow, ← Real.rpow_natCast ((radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) 24,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have h25' : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
    rw [h25', Real.rpow_natCast]
  rw [hR24] at hpow24
  have hpow96 := pow_lt_pow_left₀ hpow24 (by positivity) (by decide : 4 ≠ 0)
  have hrad4_r : (radical (a_abc * b_abc * c_abc) : ℝ) ^ 4 <
      ((14 * v₀ : ℕ) : ℝ) ^ 4 * (c_abc : ℝ) ^ 3 := by exact_mod_cast hrad4_lt
  have hrad100_r : (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 <
      ((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75 := by
    have h := pow_lt_pow_left₀ hrad4_r (by positivity) (by decide : 25 ≠ 0)
    calc
      (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100
          = ((radical (a_abc * b_abc * c_abc) : ℝ) ^ 4) ^ 25 := by rw [← pow_mul]
      _ < (((14 * v₀ : ℕ) : ℝ) ^ 4 * (c_abc : ℝ) ^ 3) ^ 25 := h
      _ = ((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hc96_lt : (c_abc : ℝ) ^ 96 <
      K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75 := by
    calc
      (c_abc : ℝ) ^ 96 = ((c_abc : ℝ) ^ 24) ^ 4 := by rw [← pow_mul]
      _ < (K (1 / 24) ^ 24 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 25) ^ 4 := hpow96
      _ = K (1 / 24) ^ 96 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ < K (1 / 24) ^ 96 * (((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75) :=
          mul_lt_mul_of_pos_left hrad100_r (pow_pos hK_pos 96)
      _ = K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75 := by ring
  have hc21_lt : (c_abc : ℝ) ^ 21 < K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 := by
    have hsplit : (c_abc : ℝ) ^ 21 * (c_abc : ℝ) ^ 75 <
        (K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100) * (c_abc : ℝ) ^ 75 := by
      simpa [← pow_add] using hc96_lt
    exact lt_of_mul_lt_mul_right hsplit (pow_nonneg (Nat.cast_nonneg _) 75)
  -- q₀^2 < c_abc ==> q₀^42 < c_abc^21 < K(1/24)^96 * (14 * v₀)^100
  have hq2_lt_c : q₀ ^ 2 < c_abc := by
    have h1 : 4 * q₀ ^ 2 < 7 + (2 * q₀ + 1) ^ 2 := by nlinarith
    have h2 : q₀ ^ 2 ≤ 4 * q₀ ^ 2 := by nlinarith
    omega
  have hq42_lt_c21 : (q₀ : ℝ) ^ 42 < (c_abc : ℝ) ^ 21 := by
    have hq2_r : (q₀ : ℝ) ^ 2 < (c_abc : ℝ) := by exact_mod_cast hq2_lt_c
    have h := pow_lt_pow_left₀ hq2_r (by positivity) (by decide : 21 ≠ 0)
    simpa only [← pow_mul] using h
  have hpart1 : (q₀ : ℝ) ^ 42 < K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 :=
    lt_trans hq42_lt_c21 hc21_lt
  refine ⟨hpart1, fun M₀ hM₀ ↦ ?_⟩
  have hM₀_pos : 0 < M₀ := by
    have : (0 : ℝ) < (M₀ : ℝ) := lt_trans hK_pos hM₀
    exact Nat.cast_pos.mp this
  have hM₀_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have h14v_ge1 : (1 : ℝ) ≤ ((14 * v₀ : ℕ) : ℝ) := by
    have : 1 ≤ 14 * v₀ := by omega
    exact_mod_cast this
  have hK96_lt : K (1 / 24) ^ 96 < (M₀ : ℝ) ^ 126 := by
    calc
      K (1 / 24) ^ 96 < (M₀ : ℝ) ^ 96 := pow_lt_pow_left₀ hM₀ hK_pos.le (by decide : 96 ≠ 0)
      _ ≤ (M₀ : ℝ) ^ 126 := pow_le_pow_right₀ hM₀_ge1 (by decide : 96 ≤ 126)
  have hv100_le : ((14 * v₀ : ℕ) : ℝ) ^ 100 ≤ ((14 * v₀ : ℕ) : ℝ) ^ 126 :=
    pow_le_pow_right₀ h14v_ge1 (by decide : 100 ≤ 126)
  have h42_lt : (q₀ : ℝ) ^ 42 < ((M₀ ^ 3 * (14 * v₀) ^ 3 : ℕ) : ℝ) ^ 42 := by
    calc
      (q₀ : ℝ) ^ 42 < K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 := hpart1
      _ < (M₀ : ℝ) ^ 126 * ((14 * v₀ : ℕ) : ℝ) ^ 100 :=
          mul_lt_mul_of_pos_right hK96_lt (by positivity)
      _ ≤ (M₀ : ℝ) ^ 126 * ((14 * v₀ : ℕ) : ℝ) ^ 126 :=
          mul_le_mul_of_nonneg_left hv100_le (by positivity)
      _ = ((M₀ : ℝ) ^ 3 * ((14 * v₀ : ℕ) : ℝ) ^ 3) ^ 42 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = ((M₀ ^ 3 * (14 * v₀) ^ 3 : ℕ) : ℝ) ^ 42 := by push_cast; rfl
  have hq₀_r : (q₀ : ℝ) < ((M₀ ^ 3 * (14 * v₀) ^ 3 : ℕ) : ℝ) :=
    lt_of_pow_lt_pow_left₀ 42 (Nat.cast_nonneg _) h42_lt
  exact Nat.cast_lt.mp hq₀_r

end

#print axioms s1_e_star_eq_one_nat_bound
#print axioms s1_e_star_ge_two_abc_bound
"""

    rc, dt, out, err = run_lean_probe(code_d, warn_as_error=True)
    print(f"[Sonde D (-DwarningAsError=true)] rc={rc}, time={dt:.2f}s")
    if out.strip():
        print("  stdout:\n" + out.strip())
    if err.strip():
        print("  stderr:\n" + err.strip())
    return rc == 0


def sonde_e() -> bool:
    print("\n" + "=" * 92)
    print("SONDE E — Moteur S2 Cas 2 (`s2_large_w_primes_nat_bound`, 100 % N, zéro R)")
    print("=" * 92)

    code_e = HEADER + """
public section

/-- Moteur S2 Cas 2 (100 % `ℕ`, zéro `ℝ`) :
si `2 * (v₀ * w)^2 = q₀^4 + q₀^3 + q₀^2 + q₀ + 2`, `q₁` premier `≥ 13`, `q₀ = σ 1 (q₁ ^ (D + t))`,
`17 ≤ R`, `q₀ ≤ R^4`, `q₀^3 * q₁^t * (R - 1)^3 < R^3 * w^2` et `w^2 < q₀^3 * q₁^t`,
alors `q₀ < 2 ^ 16 * q₁ ^ (4 * D + 4)`. -/
theorem s2_large_w_primes_nat_bound
    {q₀ q₁ v₀ w R D t : ℕ} (hq₁_prime : q₁.Prime) (hq₁ : 13 ≤ q₁)
    (h2v2 : 2 * (v₀ * w) ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2)
    (hσ : q₀ = σ 1 (q₁ ^ (D + t)))
    (hR : 17 ≤ R) (hq₀_le : q₀ ≤ R ^ 4)
    (hlow : q₀ ^ 3 * q₁ ^ t * (R - 1) ^ 3 < R ^ 3 * w ^ 2)
    (hhigh : w ^ 2 < q₀ ^ 3 * q₁ ^ t) :
    q₀ < 2 ^ 16 * q₁ ^ (4 * D + 4) := by
  have hq₁_pos : 0 < q₁ := by omega
  by_cases hq₀_ge3 : 3 ≤ q₀
  · have hq₀_pos : 0 < q₀ := by omega
    have hv₀_pos : 0 < v₀ := by
      by_contra hv0
      have : v₀ = 0 := by omega
      rw [this, zero_mul] at h2v2
      omega
    -- 1. Minoration M := 2 * v₀^2 * q₁^t - q₀ ≥ 2
    have h2v2_split : 2 * v₀ ^ 2 * w ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by
      calc
        2 * v₀ ^ 2 * w ^ 2 = 2 * (v₀ * w) ^ 2 := by ring
        _ = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := h2v2
    have hq₀_plus1_lt : q₀ + 1 < 2 * v₀ ^ 2 * q₁ ^ t := by
      have hmul : q₀ ^ 3 * (q₀ + 1) < q₀ ^ 3 * (2 * v₀ ^ 2 * q₁ ^ t) := by
        calc
          q₀ ^ 3 * (q₀ + 1) = q₀ ^ 4 + q₀ ^ 3 := by ring
          _ < q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by omega
          _ = 2 * v₀ ^ 2 * w ^ 2 := h2v2_split.symm
          _ < 2 * v₀ ^ 2 * (q₀ ^ 3 * q₁ ^ t) :=
              Nat.mul_lt_mul_of_pos_left hhigh (by positivity)
          _ = q₀ ^ 3 * (2 * v₀ ^ 2 * q₁ ^ t) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    set M : ℕ := 2 * v₀ ^ 2 * q₁ ^ t - q₀
    have hM_ge2 : 2 ≤ M := by dsimp only [M]; omega
    have hM_add : q₀ + M = 2 * v₀ ^ 2 * q₁ ^ t := by dsimp only [M]; omega
    -- 2. Majoration 100 % N : M * R < 4 * q₀ + 3 * R (via 3 R^3 ≤ 4 (R-1)^3 et 2 R^3 ≤ 3 (R-1)^3)
    have hstep1 : q₀ ^ 3 * (q₀ + M) * (R - 1) ^ 3 < R ^ 3 * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) := by
      calc
        q₀ ^ 3 * (q₀ + M) * (R - 1) ^ 3
            = q₀ ^ 3 * (2 * v₀ ^ 2 * q₁ ^ t) * (R - 1) ^ 3 := by rw [hM_add]
        _ = (2 * v₀ ^ 2) * (q₀ ^ 3 * q₁ ^ t * (R - 1) ^ 3) := by ring
        _ < (2 * v₀ ^ 2) * (R ^ 3 * w ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hlow (by positivity)
        _ = R ^ 3 * (2 * v₀ ^ 2 * w ^ 2) := by ring
        _ = R ^ 3 * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) := by rw [h2v2_split]
    have hR_diff : R ^ 3 ≤ (R - 1) ^ 3 + 3 * R ^ 2 := by
      have hsub : (R - 1) + 1 = R := by omega
      have hcub : R ^ 3 = (R - 1) ^ 3 + 3 * (R - 1) ^ 2 + 3 * (R - 1) + 1 := by
        calc
          R ^ 3 = ((R - 1) + 1) ^ 3 := by rw [hsub]
          _ = (R - 1) ^ 3 + 3 * (R - 1) ^ 2 + 3 * (R - 1) + 1 := by ring
      have hle : (R - 1) ^ 2 + (R - 1) < R ^ 2 := by nlinarith
      nlinarith
    have hq_tail : q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 3 := by
      have h1 : q₀ ^ 2 + q₀ + 2 < q₀ ^ 3 := by nlinarith
      omega
    have hstep2 : M * (R - 1) ^ 3 < 3 * R ^ 2 * q₀ + 2 * R ^ 3 := by
      have hmul : (M * (R - 1) ^ 3) * q₀ ^ 3 < (3 * R ^ 2 * q₀ + 2 * R ^ 3) * q₀ ^ 3 := by
        have hA : R ^ 3 * q₀ ^ 4 ≤ (R - 1) ^ 3 * q₀ ^ 4 + 3 * R ^ 2 * q₀ ^ 4 := by
          have := Nat.mul_le_mul_right (q₀ ^ 4) hR_diff
          rwa [add_mul] at this
        have hB : R ^ 3 * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) < R ^ 3 * (2 * q₀ ^ 3) :=
          Nat.mul_lt_mul_of_pos_left hq_tail (pow_pos (by omega) 3)
        have hL : q₀ ^ 3 * (q₀ + M) * (R - 1) ^ 3 =
            (R - 1) ^ 3 * q₀ ^ 4 + (M * (R - 1) ^ 3) * q₀ ^ 3 := by ring
        have hR' : R ^ 3 * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) =
            R ^ 3 * q₀ ^ 4 + R ^ 3 * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) := by ring
        have hT : (3 * R ^ 2 * q₀ + 2 * R ^ 3) * q₀ ^ 3 =
            3 * R ^ 2 * q₀ ^ 4 + R ^ 3 * (2 * q₀ ^ 3) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    have h34 : 3 * R ^ 3 ≤ 4 * (R - 1) ^ 3 := by
      set u : ℕ := R - 11
      have hRu : R = u + 11 := by omega
      have hRm1 : R - 1 = u + 10 := by omega
      rw [hRm1, hRu]
      nlinarith [sq_nonneg u]
    have h23 : 2 * R ^ 3 ≤ 3 * (R - 1) ^ 3 := by
      set u : ℕ := R - 11
      have hRu : R = u + 11 := by omega
      have hRm1 : R - 1 = u + 10 := by omega
      rw [hRm1, hRu]
      nlinarith [sq_nonneg u]
    have hMR_lt : M * R < 4 * q₀ + 3 * R := by
      have hmul : (M * R) * (R - 1) ^ 3 < (4 * q₀ + 3 * R) * (R - 1) ^ 3 := by
        have h1 : (M * R) * (R - 1) ^ 3 < (3 * R ^ 3) * q₀ + (2 * R ^ 3) * R := by
          have := Nat.mul_lt_mul_of_pos_right hstep2 (by omega : 0 < R)
          calc
            (M * R) * (R - 1) ^ 3 = M * (R - 1) ^ 3 * R := by ring
            _ < (3 * R ^ 2 * q₀ + 2 * R ^ 3) * R := this
            _ = (3 * R ^ 3) * q₀ + (2 * R ^ 3) * R := by ring
        have h2 : (3 * R ^ 3) * q₀ ≤ (4 * (R - 1) ^ 3) * q₀ := Nat.mul_le_mul_right q₀ h34
        have h3 : (2 * R ^ 3) * R ≤ (3 * (R - 1) ^ 3) * R := Nat.mul_le_mul_right R h23
        have h4 : (4 * (R - 1) ^ 3) * q₀ + (3 * (R - 1) ^ 3) * R =
            (4 * q₀ + 3 * R) * (R - 1) ^ 3 := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    -- 3. Identité géométrique : q₀ < q₁^(D + 1) * M
    have hgeom : 1 + (q₁ - 1) * q₀ = q₁ ^ (D + 1) * q₁ ^ t := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq₁_prime (D + t)
      rw [← hσ, show D + t + 1 = (D + 1) + t by omega, pow_add] at h
      exact h
    have hid : 2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t + 1 = q₁ ^ (D + 1) * q₁ ^ t + (q₁ - 1) * M := by
      have h1 : (q₁ - 1) * (q₀ + M) = (q₁ - 1) * (2 * v₀ ^ 2 * q₁ ^ t) :=
        congrArg ((q₁ - 1) * ·) hM_add
      calc
        2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t + 1
            = (q₁ - 1) * (2 * v₀ ^ 2 * q₁ ^ t) + 1 := by ring
        _ = (q₁ - 1) * (q₀ + M) + 1 := by rw [← h1]
        _ = (1 + (q₁ - 1) * q₀) + (q₁ - 1) * M := by ring
        _ = q₁ ^ (D + 1) * q₁ ^ t + (q₁ - 1) * M := by rw [hgeom]
    have hqm1_M_ge2 : 2 ≤ (q₁ - 1) * M := by
      have hqm1 : 1 ≤ q₁ - 1 := by omega
      nlinarith
    have hqD1_lt : q₁ ^ (D + 1) < 2 * v₀ ^ 2 * (q₁ - 1) := by
      have hmul : q₁ ^ (D + 1) * q₁ ^ t < (2 * v₀ ^ 2 * (q₁ - 1)) * q₁ ^ t := by omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    set Δ : ℕ := 2 * v₀ ^ 2 * (q₁ - 1) - q₁ ^ (D + 1)
    have hΔ_ge1 : 1 ≤ Δ := by dsimp only [Δ]; omega
    have hΔ_eq : Δ * q₁ ^ t + 1 = (q₁ - 1) * M := by
      have hsub : Δ + q₁ ^ (D + 1) = 2 * v₀ ^ 2 * (q₁ - 1) := by dsimp only [Δ]; omega
      have hmul : (Δ + q₁ ^ (D + 1)) * q₁ ^ t = 2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t :=
        congrArg (· * q₁ ^ t) hsub
      rw [add_mul] at hmul
      omega
    have hqt_lt : q₁ ^ t < (q₁ - 1) * M := by
      have hle : q₁ ^ t ≤ Δ * q₁ ^ t := by
        simpa only [one_mul] using Nat.mul_le_mul_right (q₁ ^ t) hΔ_ge1
      omega
    have hq₀_lt_qD1M : q₀ < q₁ ^ (D + 1) * M := by
      have hmul : (q₁ - 1) * q₀ < (q₁ - 1) * (q₁ ^ (D + 1) * M) := by
        calc
          (q₁ - 1) * q₀ < 1 + (q₁ - 1) * q₀ := by omega
          _ = q₁ ^ (D + 1) * q₁ ^ t := hgeom
          _ < q₁ ^ (D + 1) * ((q₁ - 1) * M) :=
              Nat.mul_lt_mul_of_pos_left hqt_lt (pow_pos hq₁_pos (D + 1))
          _ = (q₁ - 1) * (q₁ ^ (D + 1) * M) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- 4. Disjonction M ≤ 3 vs 4 ≤ M ==> q₀ < 2^16 * q₁^(4*D + 4)
    by_cases hM3 : M ≤ 3
    · have hpow_le : q₁ ^ (D + 1) ≤ q₁ ^ (4 * D + 4) :=
        Nat.pow_le_pow_right hq₁_pos (by omega : D + 1 ≤ 4 * D + 4)
      calc
        q₀ < q₁ ^ (D + 1) * M := hq₀_lt_qD1M
        _ ≤ q₁ ^ (D + 1) * 3 := Nat.mul_le_mul_left _ hM3
        _ = 3 * q₁ ^ (D + 1) := by ring
        _ < 2 ^ 16 * q₁ ^ (D + 1) :=
            Nat.mul_lt_mul_of_pos_right (by decide : 3 < 2 ^ 16) (pow_pos hq₁_pos (D + 1))
        _ ≤ 2 ^ 16 * q₁ ^ (4 * D + 4) := Nat.mul_le_mul_left _ hpow_le
    · have hM_ge4 : 4 ≤ M := by omega
      have hM_le4 : M ≤ 4 * (M - 3) := by omega
      have hsub_lt : (M - 3) * R < 4 * q₀ := by
        have hre : (M - 3) * R + 3 * R = M * R := by
          rw [← add_mul, Nat.sub_add_cancel (by omega : 3 ≤ M)]
        omega
      have hMR_16 : M * R < 16 * q₀ := by
        calc
          M * R ≤ 4 * (M - 3) * R := Nat.mul_le_mul_right R hM_le4
          _ = 4 * ((M - 3) * R) := by ring
          _ < 4 * (4 * q₀) := Nat.mul_lt_mul_of_pos_left hsub_lt (by decide)
          _ = 16 * q₀ := by ring
      have hM4_lt : M ^ 4 < 2 ^ 16 * q₀ ^ 3 := by
        have hpow4 : (M * R) ^ 4 < (16 * q₀) ^ 4 :=
          Nat.pow_lt_pow_left hMR_16 (by decide : 4 ≠ 0)
        have hmul : M ^ 4 * q₀ < (2 ^ 16 * q₀ ^ 3) * q₀ := by
          calc
            M ^ 4 * q₀ ≤ M ^ 4 * R ^ 4 := Nat.mul_le_mul_left (M ^ 4) hq₀_le
            _ = (M * R) ^ 4 := (mul_pow M R 4).symm
            _ < (16 * q₀) ^ 4 := hpow4
            _ = (2 ^ 16 * q₀ ^ 3) * q₀ := by
                rw [mul_pow, show (16 : ℕ) ^ 4 = 2 ^ 16 by decide]; ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hq4_lt : q₀ ^ 4 < (2 ^ 16 * q₁ ^ (4 * D + 4)) * q₀ ^ 3 := by
        have hpow4 := Nat.pow_lt_pow_left hq₀_lt_qD1M (by decide : 4 ≠ 0)
        have hexp : (q₁ ^ (D + 1)) ^ 4 = q₁ ^ (4 * D + 4) := by
          rw [← pow_mul]; congr 1; omega
        calc
          q₀ ^ 4 < (q₁ ^ (D + 1) * M) ^ 4 := hpow4
          _ = q₁ ^ (4 * D + 4) * M ^ 4 := by rw [mul_pow, hexp]
          _ < q₁ ^ (4 * D + 4) * (2 ^ 16 * q₀ ^ 3) :=
              Nat.mul_lt_mul_of_pos_left hM4_lt (pow_pos hq₁_pos (4 * D + 4))
          _ = (2 ^ 16 * q₁ ^ (4 * D + 4)) * q₀ ^ 3 := by ring
      have hsplit : q₀ * q₀ ^ 3 < (2 ^ 16 * q₁ ^ (4 * D + 4)) * q₀ ^ 3 := by
        simpa only [show q₀ ^ 4 = q₀ * q₀ ^ 3 by ring] using hq4_lt
      exact Nat.lt_of_mul_lt_mul_right hsplit
  · have hq1_pow_ge1 : 1 ≤ q₁ ^ (4 * D + 4) := Nat.one_le_pow _ _ hq₁_pos
    have h216 : 3 ≤ 2 ^ 16 := by decide
    nlinarith

end

#print axioms s2_large_w_primes_nat_bound
"""

    rc, dt, out, err = run_lean_probe(code_e, warn_as_error=True)
    print(f"[Sonde E (-DwarningAsError=true)] rc={rc}, time={dt:.2f}s")
    if out.strip():
        print("  stdout:\n" + out.strip())
    if err.strip():
        print("  stderr:\n" + err.strip())
    return rc == 0


def sonde_f() -> bool:
    print("\n" + "=" * 92)
    print("SONDE F — Moteur S2 Cas 2b (`s2_case2b_three_in_sv_abc_bound`, M = 40, eps = 1 / 239)")
    print("=" * 92)

    code_f = HEADER + """
public section

/-- Moteur S2 Cas 2b (`M = 40, ε = 1 / 239`, anti-`IMP-04` sans expansion de `3 ^ 240` ni `2 ^ 160`) :
donné `q₀` impair `≥ 3`, `0 < v`, `2 v^2 = q₀^4 + q₀^3 + q₀^2 + q₀ + 2`, `1 ≤ e₃`, `3 ^ e₃ ∣ v`,
`q₀ < 2^32 * 3^(32 * e₃)` et `K(1/239) < M₂₃₉`, on déduit `q₀ < max (2 ^ 160) (3 ^ 240 * M₂₃₉ ^ 239)`. -/
theorem s2_case2b_three_in_sv_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ v e₃ M₂₃₉ : ℕ} (hq₀_odd : Odd q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hv_pos : 0 < v) (h2v2 : 2 * v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2)
    (he₃ : 1 ≤ e₃) (h3_dvd : 3 ^ e₃ ∣ v)
    (hq₀_lt : q₀ < 2 ^ 32 * 3 ^ (32 * e₃))
    (hM : K (1 / 239) < (M₂₃₉ : ℝ)) :
    q₀ < max (2 ^ 160) (3 ^ 240 * M₂₃₉ ^ 239) := by
  by_cases hside : 3 ^ (40 * e₃) < q₀
  · -- Côté A : 3^(40 e₃) < q₀ < 2^32 * 3^(32 e₃) ==> 3^(8 e₃) < 2^32 ==> q₀ < 2^160
    have h3_8e : 3 ^ (8 * e₃) < 2 ^ 32 := by
      have hmul : 3 ^ (8 * e₃) * 3 ^ (32 * e₃) < 2 ^ 32 * 3 ^ (32 * e₃) := by
        calc
          3 ^ (8 * e₃) * 3 ^ (32 * e₃) = 3 ^ (40 * e₃) := by
            rw [← pow_add]; congr 1; omega
          _ < q₀ := hside
          _ < 2 ^ 32 * 3 ^ (32 * e₃) := hq₀_lt
      exact Nat.lt_of_mul_lt_mul_right hmul
    have h3_32e : 3 ^ (32 * e₃) < 2 ^ 128 := by
      have h4 := Nat.pow_lt_pow_left h3_8e (by decide : 4 ≠ 0)
      calc
        3 ^ (32 * e₃) = (3 ^ (8 * e₃)) ^ 4 := by rw [← pow_mul]; congr 1; omega
        _ < (2 ^ 32) ^ 4 := h4
        _ = 2 ^ 128 := by rw [← pow_mul]
    have hq₀_160 : q₀ < 2 ^ 160 := by
      calc
        q₀ < 2 ^ 32 * 3 ^ (32 * e₃) := hq₀_lt
        _ < 2 ^ 32 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_left h3_32e (pow_pos (by decide) 32)
        _ = 2 ^ 160 := by rw [← pow_add]
    exact lt_of_lt_of_le hq₀_160 (le_max_left _ _)
  · -- Côté B : q₀ ≤ 3^(40 e₃) ==> abc à ε = 1 / 239 ==> q₀ < 3^240 * M₂₃₉^239
    have hq₀_le_3 : q₀ ≤ 3 ^ (40 * e₃) := Nat.le_of_not_lt hside
    have hq₀_pos : 0 < q₀ := by omega
    -- 1. v < q₀^2 (pour q₀ ≥ 3)
    have hv_lt_q₀2 : v < q₀ ^ 2 := by
      have hsq : v ^ 2 < (q₀ ^ 2) ^ 2 := by
        have hpoly : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 4 := by
          have h1 : 3 * q₀ ^ 3 ≤ q₀ ^ 4 := by
            calc
              3 * q₀ ^ 3 ≤ q₀ * q₀ ^ 3 := Nat.mul_le_mul_right _ hq₀_ge3
              _ = q₀ ^ 4 := by ring
          have h2 : q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 3 := by nlinarith
          omega
        nlinarith
      nlinarith
    -- 2. rad(v) * 3^e₃ < 3 * q₀^2
    have hrad_v_3 : radical v * 3 ^ e₃ < 3 * q₀ ^ 2 := by
      obtain ⟨k, hk⟩ := h3_dvd
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have hrad_le_3k : radical v ≤ 3 * k := by
        refine radical_le_of_primeFactors_dvd (Nat.mul_pos (by decide) hk_pos) fun p hp ↦ ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ 3 ^ e₃ * k := hk ▸ Nat.dvd_of_mem_primeFactors hp
        rcases hp_prime.dvd_mul.mp hp_dvd with h3p | hpk
        · exact dvd_mul_of_dvd_left (hp_prime.dvd_of_dvd_pow h3p) k
        · exact dvd_mul_of_dvd_right hpk 3
      have hmul_e1 : radical v * 3 ^ (e₃ - 1) ≤ v := by
        calc
          radical v * 3 ^ (e₃ - 1) ≤ (3 * k) * 3 ^ (e₃ - 1) := Nat.mul_le_mul_right _ hrad_le_3k
          _ = (3 ^ (e₃ - 1) * 3) * k := by ring
          _ = 3 ^ e₃ * k := by rw [← pow_succ, Nat.sub_add_cancel he₃]
          _ = v := hk.symm
      have h3_eq : 3 ^ e₃ = 3 * 3 ^ (e₃ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel he₃]
      calc
        radical v * 3 ^ e₃ = 3 * (radical v * 3 ^ (e₃ - 1)) := by rw [h3_eq]; ring
        _ ≤ 3 * v := Nat.mul_le_mul_left 3 hmul_e1
        _ < 3 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_left hv_lt_q₀2 (by decide)
    -- 3. Triplet abc copremier : q₀^5 + (q₀ - 2) = 2 * (q₀ - 1) * v^2
    set a_abc : ℕ := q₀ ^ 5
    set b_abc : ℕ := q₀ - 2
    set c_abc : ℕ := 2 * (q₀ - 1) * v ^ 2
    have ha_pos : 0 < a_abc := pow_pos hq₀_pos 5
    have hb_pos : 0 < b_abc := by dsimp only [b_abc]; omega
    have hab_eq : a_abc + b_abc = c_abc := by
      dsimp only [a_abc, b_abc, c_abc]
      have hmul : 2 * (q₀ - 1) * v ^ 2 = (q₀ - 1) * (2 * v ^ 2) := by ring
      rw [hmul, h2v2]
      zify [show 1 ≤ q₀ by omega, show 2 ≤ q₀ by omega]
      ring
    have hcop : Nat.Coprime a_abc b_abc := by
      dsimp only [a_abc, b_abc]
      refine Nat.Coprime.pow_left 5 ?_
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      set g := Nat.gcd q₀ (q₀ - 2)
      have hp : g.minFac.Prime := Nat.minFac_prime hne1
      have hd1 : g.minFac ∣ q₀ := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
      have hd2 : g.minFac ∣ q₀ - 2 := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
      have hd_sub : g.minFac ∣ 2 := by
        have hadd : (q₀ - 2) + 2 = q₀ := by omega
        exact (Nat.dvd_add_right hd2).mp (hadd ▸ hd1)
      have h2 : g.minFac = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd_sub
      have heven : 2 ∣ q₀ := h2 ▸ hd1
      rcases hq₀_odd with ⟨k, hk⟩
      omega
    -- 4. rad(abc) < q₀^3 * rad(v) ==> rad(abc)^40 < 3^40 * q₀^199
    have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by
      rcases hq₀_odd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hrad_v_pos : 0 < radical v := (radical_dvd_self hv_pos.ne').2
    have hrad_abc_le : radical (a_abc * b_abc * c_abc) ≤ q₀ * (q₀ - 2) * (q₀ - 1) * radical v := by
      have hB_pos : 0 < q₀ * (q₀ - 2) * (q₀ - 1) * radical v :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀_pos (by omega)) (by omega)) hrad_v_pos
      refine radical_le_of_primeFactors_dvd hB_pos fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ a_abc * b_abc * c_abc := Nat.dvd_of_mem_primeFactors hp
      dsimp only [a_abc, b_abc, c_abc] at hp_dvd
      rcases hp_prime.dvd_mul.mp hp_dvd with hab | hc
      · rcases hp_prime.dvd_mul.mp hab with ha | hb
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (hp_prime.dvd_of_dvd_pow ha) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _) _
      · rcases hp_prime.dvd_mul.mp hc with h2qm1 | hv2
        · rcases hp_prime.dvd_mul.mp h2qm1 with hp2 | hqm1
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hp2 h2_dvd_qm1) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqm1 _) _
        · have hpv : p ∣ v := hp_prime.dvd_of_dvd_pow hv2
          have hmem_v : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpv, hv_pos.ne'⟩
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hmem_v) _
    have hrad_abc_lt : radical (a_abc * b_abc * c_abc) < q₀ ^ 3 * radical v := by
      have h1 : q₀ * (q₀ - 2) * (q₀ - 1) < q₀ ^ 3 := by
        have hmul1 : (q₀ - 2) * (q₀ - 1) < q₀ * q₀ :=
          Nat.mul_lt_mul'' (by omega : q₀ - 2 < q₀) (by omega : q₀ - 1 < q₀)
        calc
          q₀ * (q₀ - 2) * (q₀ - 1) = q₀ * ((q₀ - 2) * (q₀ - 1)) := by ring
          _ < q₀ * (q₀ * q₀) := Nat.mul_lt_mul_of_pos_left hmul1 hq₀_pos
          _ = q₀ ^ 3 := by ring
      exact lt_of_le_of_lt hrad_abc_le (Nat.mul_lt_mul_of_pos_right h1 hrad_v_pos)
    have hrad_3e_lt : radical (a_abc * b_abc * c_abc) * 3 ^ e₃ < 3 * q₀ ^ 5 := by
      calc
        radical (a_abc * b_abc * c_abc) * 3 ^ e₃
            < (q₀ ^ 3 * radical v) * 3 ^ e₃ :=
              Nat.mul_lt_mul_of_pos_right hrad_abc_lt (pow_pos (by decide) e₃)
        _ = q₀ ^ 3 * (radical v * 3 ^ e₃) := by ring
        _ < q₀ ^ 3 * (3 * q₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hrad_v_3 (pow_pos hq₀_pos 3)
        _ = 3 * q₀ ^ 5 := by ring
    have hrad40_lt : radical (a_abc * b_abc * c_abc) ^ 40 < 3 ^ 40 * q₀ ^ 199 := by
      have hpow40 := Nat.pow_lt_pow_left hrad_3e_lt (by decide : 40 ≠ 0)
      have hmul : radical (a_abc * b_abc * c_abc) ^ 40 * q₀ < (3 ^ 40 * q₀ ^ 199) * q₀ := by
        calc
          radical (a_abc * b_abc * c_abc) ^ 40 * q₀
              ≤ radical (a_abc * b_abc * c_abc) ^ 40 * 3 ^ (40 * e₃) :=
                Nat.mul_le_mul_left _ hq₀_le_3
          _ = (radical (a_abc * b_abc * c_abc) * 3 ^ e₃) ^ 40 := by
                rw [mul_pow, ← pow_mul, mul_comm e₃ 40]
          _ < (3 * q₀ ^ 5) ^ 40 := hpow40
          _ = 3 ^ 40 * q₀ ^ 200 := by rw [mul_pow, ← pow_mul]
          _ = (3 ^ 40 * q₀ ^ 199) * q₀ := by rw [mul_assoc, ← pow_succ]
      exact Nat.lt_of_mul_lt_mul_right hmul
    -- 5. Application d'abc à ε = 1 / 239 (5*239 = 1195, 199*6 = 1194, 240 = 40*6, 100% symbolique)
    obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 239) (by norm_num)
    have habc := hABC_bound a_abc b_abc c_abc ha_pos hb_pos hab_eq hcop
    have h240 : (1 : ℝ) + 1 / 239 = 240 / 239 := by norm_num
    rw [h240] at habc
    have hq5_lt_c : a_abc < c_abc := by omega
    have hq5_lt_R : ((q₀ : ℝ) ^ 5) <
        K (1 / 239) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((240 : ℝ) / 239) := by
      have hcast : ((q₀ : ℝ) ^ 5) < (c_abc : ℝ) := by exact_mod_cast hq5_lt_c
      exact lt_trans hcast habc
    have hpow239 := pow_lt_pow_left₀ hq5_lt_R (by positivity) (by decide : 239 ≠ 0)
    have hR239 : (K (1 / 239) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((240 : ℝ) / 239)) ^ 239 =
        K (1 / 239) ^ 239 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 240 := by
      rw [mul_pow,
        ← Real.rpow_natCast ((radical (a_abc * b_abc * c_abc) : ℝ) ^ ((240 : ℝ) / 239)) 239,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h240' : (240 : ℝ) / 239 * (239 : ℕ) = (240 : ℕ) := by norm_num
      rw [h240', Real.rpow_natCast]
    rw [hR239] at hpow239
    have hrad40_r : (radical (a_abc * b_abc * c_abc) : ℝ) ^ 40 <
        (3 : ℝ) ^ 40 * (q₀ : ℝ) ^ 199 := by exact_mod_cast hrad40_lt
    have hrad240_r : (radical (a_abc * b_abc * c_abc) : ℝ) ^ 240 <
        (3 : ℝ) ^ 240 * (q₀ : ℝ) ^ 1194 := by
      have h6 := pow_lt_pow_left₀ hrad40_r (by positivity) (by decide : 6 ≠ 0)
      calc
        (radical (a_abc * b_abc * c_abc) : ℝ) ^ 240
            = ((radical (a_abc * b_abc * c_abc) : ℝ) ^ 40) ^ 6 := by rw [← pow_mul]
        _ < ((3 : ℝ) ^ 40 * (q₀ : ℝ) ^ 199) ^ 6 := h6
        _ = (3 : ℝ) ^ 240 * (q₀ : ℝ) ^ 1194 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have h1195_lt : (q₀ : ℝ) * (q₀ : ℝ) ^ 1194 <
        ((3 : ℝ) ^ 240 * K (1 / 239) ^ 239) * (q₀ : ℝ) ^ 1194 := by
      calc
        (q₀ : ℝ) * (q₀ : ℝ) ^ 1194 = (q₀ : ℝ) ^ 1195 := (pow_succ' (q₀ : ℝ) 1194).symm
        _ = ((q₀ : ℝ) ^ 5) ^ 239 := by rw [← pow_mul]
        _ < K (1 / 239) ^ 239 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 240 := hpow239
        _ < K (1 / 239) ^ 239 * ((3 : ℝ) ^ 240 * (q₀ : ℝ) ^ 1194) :=
            mul_lt_mul_of_pos_left hrad240_r (pow_pos hK_pos 239)
        _ = ((3 : ℝ) ^ 240 * K (1 / 239) ^ 239) * (q₀ : ℝ) ^ 1194 := by
            rw [← mul_assoc, mul_comm (K (1 / 239) ^ 239) ((3 : ℝ) ^ 240)]
    have hq₀_lt_K : (q₀ : ℝ) < (3 : ℝ) ^ 240 * K (1 / 239) ^ 239 :=
      lt_of_mul_lt_mul_right h1195_lt (pow_nonneg (Nat.cast_nonneg _) 1194)
    have hK239_lt : K (1 / 239) ^ 239 < (M₂₃₉ : ℝ) ^ 239 :=
      pow_lt_pow_left₀ hM hK_pos.le (by decide : 239 ≠ 0)
    have hq₀_lt_M_r : (q₀ : ℝ) < ((3 ^ 240 * M₂₃₉ ^ 239 : ℕ) : ℝ) := by
      calc
        (q₀ : ℝ) < (3 : ℝ) ^ 240 * K (1 / 239) ^ 239 := hq₀_lt_K
        _ < (3 : ℝ) ^ 240 * (M₂₃₉ : ℝ) ^ 239 :=
            mul_lt_mul_of_pos_left hK239_lt (pow_pos (by norm_num) 240)
        _ = ((3 ^ 240 * M₂₃₉ ^ 239 : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact lt_of_lt_of_le (Nat.cast_lt.mp hq₀_lt_M_r) (le_max_right _ _)

end

#print axioms s2_case2b_three_in_sv_abc_bound
"""

    rc, dt, out, err = run_lean_probe(code_f, warn_as_error=True)
    print(f"[Sonde F (-DwarningAsError=true)] rc={rc}, time={dt:.2f}s")
    if out.strip():
        print("  stdout:\n" + out.strip())
    if err.strip():
        print("  stderr:\n" + err.strip())
    return rc == 0


def main() -> None:
    t0 = time.monotonic()
    ok_d = sonde_d()
    ok_e = sonde_e()
    ok_f = sonde_f()
    print("\n" + "=" * 92)
    print(f"RÉSUMÉ SONDES LEAN v4.37.0 — SPRINT 17 (temps total : {time.monotonic() - t0:.2f}s) :")
    print(f"  - Sonde D (S1 : s1_e_star_eq_one_nat_bound + s1_e_star_ge_two_abc_bound) : {'OK' if ok_d else 'KO'}")
    print(f"  - Sonde E (S2 Cas 2 : s2_large_w_primes_nat_bound, 100 % N)              : {'OK' if ok_e else 'KO'}")
    print(f"  - Sonde F (S2 Cas 2b : s2_case2b_three_in_sv_abc_bound, M=40, eps=1/239) : {'OK' if ok_f else 'KO'}")
    print("=" * 92)
    sys.exit(0 if (ok_d and ok_e and ok_f) else 1)


if __name__ == "__main__":
    main()
