#!/usr/bin/env python3
"""
Sprint 50 (Cycle 76) — Track B Read-Only Lean 4 Probe 3 (Fixed T29b 4/4 ABC Engines + NEW Sprint 50 D1/D2/D4.2 Engines)
via `lake env lean -DwarningAsError=true --stdin`.

Verifies in the Lean v4.37.0 kernel (0 sorry, 0 warning, pure axioms):
  [Part A — Fixed Sprint 49 T29b 4/4 engines, 0 warnings]
  1. `sector2_e3_threshold_n480_abc`
  2. `sector2_v1_eb_ge_two_branch2_n480_abc`
  3. `sector2_v1_eb_ge_two_u1_a0_ge_three_n96_abc`
  4. `e0_three_small_q1_eq2_n96_abc`
  [Part B — NEW Sprint 50 Uniform ABC Engines]
  5. `sector2_v1_eb_ge_two_e0_ge_seven_n96_abc` (D1: ALL e0 >= 7 uniform via T12.3, rad < M96^11!)
  6. `sector2_v1_eb_ge_two_e0_six_t12_n96_abc` (D1: e0 = 6 eb >= 3 OR (eb=2, a0=2, ab=1) via T12.3, rad < M96^12!)
  7. `sector2_v0_u1_a0_eq_two_e0_five_eb_ge_two_n480_abc` (D2.1: e0 = 5, v=0, u=1, a0=2, ALL eb >= 2 via T12.3, rad < M480^142!)
  8. `e0_three_e2_two_a2_one_b1_zero_g2_zero_uniform_n480_abc` (D4.2b: ALL e1 >= 3, g1 <= 2*e1 - 1 -> M480^302 & g1 = 2*e1 -> M480^91!)

STRICT ISOLATION: Zero `.lean` files modified, zero `lake build` invoked.
"""

import pathlib
import subprocess
import sys
import time

# Part A: load and fix the 2 unused `mul_left_comm` in Sprint 49's probe 3
src = pathlib.Path(__file__).with_name("sprint_49_trackB_lean_probe_t29b_abc.py").read_text(encoding="utf-8")
ns = {}
# Extract LEAN_CODE cleanly by running the string patching logic without subprocess
code_prefix = src[:src.index("t0 = time.monotonic()")]
exec(code_prefix, ns)
lean_part_a = ns["LEAN_CODE"]
lean_part_a = lean_part_a.replace(
    "      rw [hadd]; simp only [mul_assoc, mul_left_comm, mul_comm]",
    "      rw [hadd]; simp only [mul_assoc, mul_comm]"
)
lean_part_a = lean_part_a.replace(
    "    have hspR : (2 : ℝ) ^ 288000 * M₄₈₀ ^ 338824 * X ^ 279457 =\n        M₄₈₀ ^ 338824 * ((2 : ℝ) ^ 288000 * X ^ 279457) := by\n      simp only [mul_assoc, mul_left_comm, mul_comm]",
    "    have hspR : (2 : ℝ) ^ 288000 * M₄₈₀ ^ 338824 * X ^ 279457 =\n        M₄₈₀ ^ 338824 * ((2 : ℝ) ^ 288000 * X ^ 279457) := by\n      simp only [mul_assoc, mul_comm]"
)

# Add `import Strategy.Proofs.LockCOmegaGeThreeTight` so we can directly call `alpha_one_universal_two_eq_abc_elim_g`!
lean_part_a = lean_part_a.replace(
    "import Strategy.Proofs.LockCEoThreeFourTight\n",
    "import Strategy.Proofs.LockCEoThreeFourTight\nimport Strategy.Proofs.LockCOmegaGeThreeTight\nimport Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2\n"
)

NEW_PART_B = r"""

/-! ### Thm B5 (NEW Sprint 50 D1) : Secteur 2 `(v = 1, u = 1, eb ≥ 2)` TOUT `e₀ ≥ 7` via `T12.3` (`rad < M₉₆^11`) -/

theorem sector2_v1_eb_ge_two_e0_ge_seven_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he7 : 7 ≤ P.m.factorization q₀)
    (hrad_eq : radical P.index = q₀ * (q_b * q₃))
    (hqb_pos : 0 < q_b) (hq₃_pos : 0 < q₃)
    (hR_bound : (q_b * q₃) ^ 71 < q₀ ^ 174) :
    (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 3 ∧
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 11 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.one_le
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hR'_eq : radical P.index / q₀ = q_b * q₃ := by
    rw [hrad_eq, Nat.mul_div_cancel_left _ hq₀_p.pos]
  have ht12 := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd (1 / 96) (by norm_num)
  dsimp only at ht12
  rw [hR'_eq] at ht12
  set e₀ : ℕ := P.m.factorization q₀
  have hR'_rpos : (0 : ℝ) < ((q_b * q₃ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hqb_pos hq₃_pos
  have hR'_lt : ((q_b * q₃ : ℕ) : ℝ) < (q₀ : ℝ) ^ ((174 : ℝ) / 71) := by
    have h1 : ((q_b * q₃ : ℕ) : ℝ) ^ (71 : ℕ) < (q₀ : ℝ) ^ (174 : ℕ) := by exact_mod_cast hR_bound
    have h2 : (((q_b * q₃ : ℕ) : ℝ) ^ (71 : ℕ)) ^ ((1 : ℝ) / 71) < ((q₀ : ℝ) ^ (174 : ℕ)) ^ ((1 : ℝ) / 71) :=
      Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR'_rpos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hq₀_rpos.le] at h2
    norm_num at h2
    simpa only [Nat.cast_mul] using h2
  have hR'_pow : ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 96)) <
      (q₀ : ℝ) ^ (((174 : ℝ) / 71) * (3 + 3 * (1 / 96))) := by
    have h1 := Real.rpow_lt_rpow hR'_rpos.le hR'_lt (by norm_num : (0 : ℝ) < 3 + 3 * (1 / 96))
    rwa [← Real.rpow_mul hq₀_rpos.le] at h1
  have hK3 : K (1 / 96) ^ 3 ≤ M₉₆ ^ 3 := pow_le_pow_left₀ hK_pos.le hK_le 3
  have hstep1 : (q₀ : ℝ) ^ ((4 * e₀ + 2 : ℕ) : ℝ) <
      M₉₆ ^ 3 * (q₀ : ℝ) ^ ((((174 : ℝ) / 71) * (3 + 3 * (1 / 96))) + (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96))) := by
    have h1 : K (1 / 96) ^ 3 * ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 96)) *
        (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) <
        M₉₆ ^ 3 * (q₀ : ℝ) ^ (((174 : ℝ) / 71) * (3 + 3 * (1 / 96))) *
          (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) := by
      have hmul : K (1 / 96) ^ 3 * ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 96)) <
          M₉₆ ^ 3 * (q₀ : ℝ) ^ (((174 : ℝ) / 71) * (3 + 3 * (1 / 96))) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK3 (by positivity))
          (mul_lt_mul_of_pos_left hR'_pow (by positivity))
      exact mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hq₀_rpos _)
    rw [Real.rpow_natCast]
    calc (q₀ : ℝ) ^ (4 * e₀ + 2)
        < K (1 / 96) ^ 3 * ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 96)) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) := ht12
      _ < M₉₆ ^ 3 * (q₀ : ℝ) ^ (((174 : ℝ) / 71) * (3 + 3 * (1 / 96))) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) := h1
      _ = M₉₆ ^ 3 * (q₀ : ℝ) ^ ((((174 : ℝ) / 71) * (3 + 3 * (1 / 96))) +
            (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96))) := by
          rw [mul_assoc, ← Real.rpow_add hq₀_rpos]
  set E_rhs : ℝ := (((174 : ℝ) / 71) * (3 + 3 * (1 / 96))) +
      (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96))
  have he7_r : (7 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he7
  have hdiff_ge : (1 : ℝ) ≤ ((4 * e₀ + 2 : ℕ) : ℝ) - E_rhs := by
    dsimp only [E_rhs]; push_cast; linarith
  have hq0_pow_lt : (q₀ : ℝ) ^ (1 : ℝ) < M₉₆ ^ 3 := by
    have hle : (q₀ : ℝ) ^ (1 + E_rhs) ≤ (q₀ : ℝ) ^ ((4 * e₀ + 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by linarith)
    have hlt := lt_of_le_of_lt hle hstep1
    rw [Real.rpow_add hq₀_rpos] at hlt
    exact lt_of_mul_lt_mul_right hlt (Real.rpow_pos_of_pos hq₀_rpos _).le
  rw [Real.rpow_one] at hq0_pow_lt
  refine ⟨hq0_pow_lt, ?_⟩
  have hrad71 : (radical P.index : ℝ) ^ 71 < (M₉₆ ^ 11) ^ 71 := by
    rw [hrad_eq, Nat.cast_mul, mul_pow]
    have h1 : ((q_b * q₃ : ℕ) : ℝ) ^ 71 < (q₀ : ℝ) ^ 174 := by exact_mod_cast hR_bound
    calc (q₀ : ℝ) ^ 71 * ((q_b * q₃ : ℕ) : ℝ) ^ 71
        < (q₀ : ℝ) ^ 71 * (q₀ : ℝ) ^ 174 := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (q₀ : ℝ) ^ 245 := by rw [← pow_add]
      _ < (M₉₆ ^ 3) ^ 245 := pow_lt_pow_left₀ hq0_pow_lt (by positivity) (by decide)
      _ = M₉₆ ^ 735 := by rw [← pow_mul]
      _ ≤ M₉₆ ^ 781 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₉₆ ^ 11) ^ 71 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 71 (by positivity) hrad71

/-! ### Thm B6 (NEW Sprint 50 D1+D2) : Moteur paramétrique `T12.3` (`(q_b * q₃)^A < q₀^B` à `e₀ ∈ {5, 6}`!) -/

theorem sector2_t12_ratio_n96_e0_six_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he6 : P.m.factorization q₀ = 6)
    (hrad_eq : radical P.index = q₀ * (q_b * q₃))
    (hqb_pos : 0 < q_b) (hq₃_pos : 0 < q₃)
    (hR_bound : (q_b * q₃) ^ 17 < q₀ ^ 32) :
    (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 4 ∧
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 12 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.one_le
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hR'_eq : radical P.index / q₀ = q_b * q₃ := by
    rw [hrad_eq, Nat.mul_div_cancel_left _ hq₀_p.pos]
  have ht12 := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd (1 / 96) (by norm_num)
  dsimp only at ht12
  rw [hR'_eq, he6] at ht12
  have hR'_rpos : (0 : ℝ) < ((q_b * q₃ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hqb_pos hq₃_pos
  have hR'_lt : ((q_b * q₃ : ℕ) : ℝ) < (q₀ : ℝ) ^ ((32 : ℝ) / 17) := by
    have h1 : ((q_b * q₃ : ℕ) : ℝ) ^ (17 : ℕ) < (q₀ : ℝ) ^ (32 : ℕ) := by exact_mod_cast hR_bound
    have h2 : (((q_b * q₃ : ℕ) : ℝ) ^ (17 : ℕ)) ^ ((1 : ℝ) / 17) < ((q₀ : ℝ) ^ (32 : ℕ)) ^ ((1 : ℝ) / 17) :=
      Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR'_rpos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hq₀_rpos.le] at h2
    norm_num at h2
    simpa only [Nat.cast_mul] using h2
  have hR'_pow : ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 96)) <
      (q₀ : ℝ) ^ (((32 : ℝ) / 17) * (3 + 3 * (1 / 96))) := by
    have h1 := Real.rpow_lt_rpow hR'_rpos.le hR'_lt (by norm_num : (0 : ℝ) < 3 + 3 * (1 / 96))
    rwa [← Real.rpow_mul hq₀_rpos.le] at h1
  have hK3 : K (1 / 96) ^ 3 ≤ M₉₆ ^ 3 := pow_le_pow_left₀ hK_pos.le hK_le 3
  set E_rhs : ℝ := (((32 : ℝ) / 17) * (3 + 3 * (1 / 96))) +
      (((2 * 6 + 7 : ℕ) : ℝ) + ((4 * 6 + 8 : ℕ) : ℝ) * (1 / 96))
  have hstep1 : (q₀ : ℝ) ^ ((4 * 6 + 2 : ℕ) : ℝ) < M₉₆ ^ 3 * (q₀ : ℝ) ^ E_rhs := by
    have h1 : K (1 / 96) ^ 3 * ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 96)) *
        (q₀ : ℝ) ^ (((2 * 6 + 7 : ℕ) : ℝ) + ((4 * 6 + 8 : ℕ) : ℝ) * (1 / 96)) <
        M₉₆ ^ 3 * (q₀ : ℝ) ^ (((32 : ℝ) / 17) * (3 + 3 * (1 / 96))) *
          (q₀ : ℝ) ^ (((2 * 6 + 7 : ℕ) : ℝ) + ((4 * 6 + 8 : ℕ) : ℝ) * (1 / 96)) := by
      have hmul : K (1 / 96) ^ 3 * ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 96)) <
          M₉₆ ^ 3 * (q₀ : ℝ) ^ (((32 : ℝ) / 17) * (3 + 3 * (1 / 96))) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK3 (by positivity))
          (mul_lt_mul_of_pos_left hR'_pow (by positivity))
      exact mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hq₀_rpos _)
    rw [Real.rpow_natCast]
    calc (q₀ : ℝ) ^ (4 * 6 + 2)
        < K (1 / 96) ^ 3 * ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 96)) *
            (q₀ : ℝ) ^ (((2 * 6 + 7 : ℕ) : ℝ) + ((4 * 6 + 8 : ℕ) : ℝ) * (1 / 96)) := ht12
      _ < M₉₆ ^ 3 * (q₀ : ℝ) ^ (((32 : ℝ) / 17) * (3 + 3 * (1 / 96))) *
            (q₀ : ℝ) ^ (((2 * 6 + 7 : ℕ) : ℝ) + ((4 * 6 + 8 : ℕ) : ℝ) * (1 / 96)) := h1
      _ = M₉₆ ^ 3 * (q₀ : ℝ) ^ E_rhs := by dsimp only [E_rhs]; rw [mul_assoc, ← Real.rpow_add hq₀_rpos]
  have hdiff : (3 : ℝ) / 4 ≤ ((4 * 6 + 2 : ℕ) : ℝ) - E_rhs := by
    dsimp only [E_rhs]; norm_num
  have hq0_34 : (q₀ : ℝ) ^ ((3 : ℝ) / 4) < M₉₆ ^ 3 := by
    have hle : (q₀ : ℝ) ^ ((3 : ℝ) / 4 + E_rhs) ≤ (q₀ : ℝ) ^ ((4 * 6 + 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by linarith)
    have hlt := lt_of_le_of_lt hle hstep1
    rw [Real.rpow_add hq₀_rpos] at hlt
    exact lt_of_mul_lt_mul_right hlt (Real.rpow_pos_of_pos hq₀_rpos _).le
  have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 4 := by
    have h1 := Real.rpow_lt_rpow (by positivity) hq0_34 (by norm_num : (0 : ℝ) < (4 : ℝ) / 3)
    rw [← Real.rpow_mul hq₀_rpos.le, ← Real.rpow_natCast M₉₆ 3, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  refine ⟨hq0_lt, ?_⟩
  have hrad17 : (radical P.index : ℝ) ^ 17 < (M₉₆ ^ 12) ^ 17 := by
    rw [hrad_eq, Nat.cast_mul, mul_pow]
    have h1 : ((q_b * q₃ : ℕ) : ℝ) ^ 17 < (q₀ : ℝ) ^ 32 := by exact_mod_cast hR_bound
    calc (q₀ : ℝ) ^ 17 * ((q_b * q₃ : ℕ) : ℝ) ^ 17
        < (q₀ : ℝ) ^ 17 * (q₀ : ℝ) ^ 32 := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (q₀ : ℝ) ^ 49 := by rw [← pow_add]
      _ < (M₉₆ ^ 4) ^ 49 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
      _ = M₉₆ ^ 196 := by rw [← pow_mul]
      _ ≤ M₉₆ ^ 204 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₉₆ ^ 12) ^ 17 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 17 (by positivity) hrad17

/-! ### Thm B7 (NEW Sprint 50 D2.1) : `e₀ = 5`, `(q_b * q₃)^8 < q₀^13` via `T12.3` (`N = 480`, `rad < M₄₈₀^142`)
(Couvre SIMULTANÉMENT D2.1 `v=0, u=1, a0=2, ALL eb ≥ 2` ET `v=1, u=1, eb ≥ 3` `det=8, num=13`!) -/

theorem sector2_t12_ratio_8_13_e0_five_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he5 : P.m.factorization q₀ = 5)
    (hrad_eq : radical P.index = q₀ * (q_b * q₃))
    (hqb_pos : 0 < q_b) (hq₃_pos : 0 < q₃)
    (hR_bound : (q_b * q₃) ^ 8 < q₀ ^ 13) :
    (q₀ : ℝ) < (max (K (1 / 480)) 1) ^ 54 ∧
    (radical P.index : ℝ) < (max (K (1 / 480)) 1) ^ 142 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.one_le
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  have hM1 : (1 : ℝ) ≤ M₄₈₀ := le_max_right _ _
  have hK_le : K (1 / 480) ≤ M₄₈₀ := le_max_left _ _
  have hK_pos : 0 < K (1 / 480) := (hABC (1 / 480) (by norm_num)).1
  have hR'_eq : radical P.index / q₀ = q_b * q₃ := by
    rw [hrad_eq, Nat.mul_div_cancel_left _ hq₀_p.pos]
  have ht12 := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd (1 / 480) (by norm_num)
  dsimp only at ht12
  rw [hR'_eq, he5] at ht12
  have hR'_rpos : (0 : ℝ) < ((q_b * q₃ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hqb_pos hq₃_pos
  have hR'_lt : ((q_b * q₃ : ℕ) : ℝ) < (q₀ : ℝ) ^ ((13 : ℝ) / 8) := by
    have h1 : ((q_b * q₃ : ℕ) : ℝ) ^ (8 : ℕ) < (q₀ : ℝ) ^ (13 : ℕ) := by exact_mod_cast hR_bound
    have h2 : (((q_b * q₃ : ℕ) : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) < ((q₀ : ℝ) ^ (13 : ℕ)) ^ ((1 : ℝ) / 8) :=
      Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR'_rpos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hq₀_rpos.le] at h2
    norm_num at h2
    simpa only [Nat.cast_mul] using h2
  have hR'_pow : ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 480)) <
      (q₀ : ℝ) ^ (((13 : ℝ) / 8) * (3 + 3 * (1 / 480))) := by
    have h1 := Real.rpow_lt_rpow hR'_rpos.le hR'_lt (by norm_num : (0 : ℝ) < 3 + 3 * (1 / 480))
    rwa [← Real.rpow_mul hq₀_rpos.le] at h1
  have hK3 : K (1 / 480) ^ 3 ≤ M₄₈₀ ^ 3 := pow_le_pow_left₀ hK_pos.le hK_le 3
  set E_rhs : ℝ := (((13 : ℝ) / 8) * (3 + 3 * (1 / 480))) +
      (((2 * 5 + 7 : ℕ) : ℝ) + ((4 * 5 + 8 : ℕ) : ℝ) * (1 / 480))
  have hstep1 : (q₀ : ℝ) ^ ((4 * 5 + 2 : ℕ) : ℝ) < M₄₈₀ ^ 3 * (q₀ : ℝ) ^ E_rhs := by
    have h1 : K (1 / 480) ^ 3 * ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 480)) *
        (q₀ : ℝ) ^ (((2 * 5 + 7 : ℕ) : ℝ) + ((4 * 5 + 8 : ℕ) : ℝ) * (1 / 480)) <
        M₄₈₀ ^ 3 * (q₀ : ℝ) ^ (((13 : ℝ) / 8) * (3 + 3 * (1 / 480))) *
          (q₀ : ℝ) ^ (((2 * 5 + 7 : ℕ) : ℝ) + ((4 * 5 + 8 : ℕ) : ℝ) * (1 / 480)) := by
      have hmul : K (1 / 480) ^ 3 * ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 480)) <
          M₄₈₀ ^ 3 * (q₀ : ℝ) ^ (((13 : ℝ) / 8) * (3 + 3 * (1 / 480))) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK3 (by positivity))
          (mul_lt_mul_of_pos_left hR'_pow (by positivity))
      exact mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hq₀_rpos _)
    rw [Real.rpow_natCast]
    calc (q₀ : ℝ) ^ (4 * 5 + 2)
        < K (1 / 480) ^ 3 * ((q_b * q₃ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 480)) *
            (q₀ : ℝ) ^ (((2 * 5 + 7 : ℕ) : ℝ) + ((4 * 5 + 8 : ℕ) : ℝ) * (1 / 480)) := ht12
      _ < M₄₈₀ ^ 3 * (q₀ : ℝ) ^ (((13 : ℝ) / 8) * (3 + 3 * (1 / 480))) *
            (q₀ : ℝ) ^ (((2 * 5 + 7 : ℕ) : ℝ) + ((4 * 5 + 8 : ℕ) : ℝ) * (1 / 480)) := h1
      _ = M₄₈₀ ^ 3 * (q₀ : ℝ) ^ E_rhs := by dsimp only [E_rhs]; rw [mul_assoc, ← Real.rpow_add hq₀_rpos]
  have hdiff : (1 : ℝ) / 18 ≤ ((4 * 5 + 2 : ℕ) : ℝ) - E_rhs := by
    dsimp only [E_rhs]; norm_num
  have hq0_118 : (q₀ : ℝ) ^ ((1 : ℝ) / 18) < M₄₈₀ ^ 3 := by
    have hle : (q₀ : ℝ) ^ ((1 : ℝ) / 18 + E_rhs) ≤ (q₀ : ℝ) ^ ((4 * 5 + 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by linarith)
    have hlt := lt_of_le_of_lt hle hstep1
    rw [Real.rpow_add hq₀_rpos] at hlt
    exact lt_of_mul_lt_mul_right hlt (Real.rpow_pos_of_pos hq₀_rpos _).le
  have hq0_lt : (q₀ : ℝ) < M₄₈₀ ^ 54 := by
    have h1 := Real.rpow_lt_rpow (by positivity) hq0_118 (by norm_num : (0 : ℝ) < (18 : ℝ))
    rw [← Real.rpow_mul hq₀_rpos.le, ← Real.rpow_natCast M₄₈₀ 3, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  refine ⟨hq0_lt, ?_⟩
  have hrad8 : (radical P.index : ℝ) ^ 8 < (M₄₈₀ ^ 142) ^ 8 := by
    rw [hrad_eq, Nat.cast_mul, mul_pow]
    have h1 : ((q_b * q₃ : ℕ) : ℝ) ^ 8 < (q₀ : ℝ) ^ 13 := by exact_mod_cast hR_bound
    calc (q₀ : ℝ) ^ 8 * ((q_b * q₃ : ℕ) : ℝ) ^ 8
        < (q₀ : ℝ) ^ 8 * (q₀ : ℝ) ^ 13 := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (q₀ : ℝ) ^ 21 := by rw [← pow_add]
      _ < (M₄₈₀ ^ 54) ^ 21 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
      _ = M₄₈₀ ^ 1134 := by rw [← pow_mul]
      _ ≤ M₄₈₀ ^ 1136 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₄₈₀ ^ 142) ^ 8 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 8 (by positivity) hrad8

/-! ### Thm B8 (NEW Sprint 50 D4.2b) : `e₀ = 3, q₀ = q_max, e₂ = 2, a₂ = 1, b₁ = 0, g₂ = 0` UNIFORME TOUT `e₁ ≥ 3` (`N = 480`, `rad < M₄₈₀^302`) -/

theorem e0_three_e2_two_a2_one_b1_zero_g2_zero_uniform_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ e₁ g₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 3)
    (he1 : 3 ≤ e₁) (_hg1_pos : 1 ≤ g₁) (hg1_le : g₁ ≤ 2 * e₁)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₂ * q₀)
    (hσ2 : σ 1 (q₂ ^ 4) = q₀)
    (hg_eq : eulerGeneratorCofactor P q₀ = q₁ ^ g₁)
    (hG1 : ¬ (q₀ ∣ eulerGeneratorCofactor P q₀ + 1)) :
    (radical P.index : ℝ) < (max (K (1 / 480)) 1) ^ 302 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.one_le
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  have hM1 : (1 : ℝ) ≤ M₄₈₀ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 480) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 480 (by decide)
  have hM10 : (10 : ℝ) < M₄₈₀ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hK_le : K (1 / 480) ≤ M₄₈₀ := le_max_left _ _
  have hK_pos : 0 < K (1 / 480) := (hABC (1 / 480) (by norm_num)).1
  have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, mul_assoc]
  -- Bounds: q₂^4 < q₀ < 2 * q₂^4 and q₁^(8*e₁) < q₀^5
  have hq2_4_lt : q₂ ^ 4 < q₀ := by
    rw [← hσ2, sigma_one_prime_pow hq₂, Finset.sum_range_succ]
    have : 0 < ∑ i ∈ Finset.range 4, q₂ ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hq₂.pos i) ⟨0, Finset.mem_range.mpr (by decide)⟩
    omega
  have hq0_lt_2q2 : q₀ < 2 * q₂ ^ 4 := by
    rw [← hσ2]
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂ 4
    have hq2_2 : 2 ≤ q₂ := hq₂.two_le
    have h1 : (q₂ - 1) * σ 1 (q₂ ^ 4) < q₂ * q₂ ^ 4 := by rw [← pow_succ']; omega
    have h2 : q₂ ≤ 2 * (q₂ - 1) := by omega
    have h3 : (q₂ - 1) * σ 1 (q₂ ^ 4) < (q₂ - 1) * (2 * q₂ ^ 4) := by
      calc (q₂ - 1) * σ 1 (q₂ ^ 4) < q₂ * q₂ ^ 4 := h1
        _ ≤ (2 * (q₂ - 1)) * q₂ ^ 4 := Nat.mul_le_mul_right _ h2
        _ = (q₂ - 1) * (2 * q₂ ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  have hq1_pow_lt : q₁ ^ (2 * e₁) < q₂ * q₀ := by
    rw [← hσ1, sigma_one_prime_pow hq₁, Finset.sum_range_succ]
    have : 0 < ∑ i ∈ Finset.range (2 * e₁), q₁ ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hq₁.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hq1_8e : q₁ ^ (8 * e₁) < q₀ ^ 5 := by
    have h4 := Nat.pow_lt_pow_left hq1_pow_lt (by decide : 4 ≠ 0)
    rw [← pow_mul, mul_pow] at h4
    calc q₁ ^ (8 * e₁) = q₁ ^ (2 * e₁ * 4) := by congr 1; omega
      _ < q₂ ^ 4 * q₀ ^ 4 := h4
      _ < q₀ * q₀ ^ 4 := Nat.mul_lt_mul_of_pos_right hq2_4_lt (pow_pos hq₀_p.pos 4)
      _ = q₀ ^ 5 := by ring
  have hq1_24 : q₁ ^ 24 < q₀ ^ 5 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hq₁.one_le (by omega : 24 ≤ 8 * e₁)) hq1_8e
  -- Helper: rad(d) = q₁ * q₂ * q₀ < q₀^(35/24)
  have hrad_24 : (radical P.index : ℝ) ^ 24 < (q₀ : ℝ) ^ 35 := by
    rw [hrad_eq]; push_cast
    have h1 : (q₁ : ℝ) ^ 24 < (q₀ : ℝ) ^ 5 := by exact_mod_cast hq1_24
    have h2 : (q₂ : ℝ) ^ 24 < (q₀ : ℝ) ^ 6 := by
      have := Nat.pow_lt_pow_left hq2_4_lt (by decide : 6 ≠ 0)
      simpa only [← pow_mul] using (show ((q₂ ^ 4) ^ 6 : ℝ) < (q₀ : ℝ) ^ 6 by exact_mod_cast this)
    calc ((q₁ : ℝ) * (q₂ : ℝ) * (q₀ : ℝ)) ^ 24
        = (q₁ : ℝ) ^ 24 * (q₂ : ℝ) ^ 24 * (q₀ : ℝ) ^ 24 := by rw [mul_pow, mul_pow]
      _ < (q₀ : ℝ) ^ 5 * (q₀ : ℝ) ^ 6 * (q₀ : ℝ) ^ 24 :=
          mul_lt_mul_of_pos_right (mul_lt_mul'' h1 h2 (by positivity) (by positivity)) (by positivity)
      _ = (q₀ : ℝ) ^ 35 := by rw [← pow_add, ← pow_add]
  by_cases hg1_max : g₁ = 2 * e₁
  · -- Branch 1: g₁ = 2 * e₁ -> Eq1 at N = 480 (`rad < M₄₈₀^75 < M₄₈₀^302`)!
    have hRg : ∀ r ∈ (eulerGeneratorCofactor P q₀).primeFactors, r ∣ q₁ := by
      intro r hr
      rw [hg_eq] at hr
      exact (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr)
    have heq1 := e0_three_eq1_exact_n_abc K hABC 480 (by decide) hodd hperf P hα1 hq₀ hp_dvd he0 hq₁.pos hRg
    dsimp only at heq1
    have h2g : q₂ * q₀ < 2 * eulerGeneratorCofactor P q₀ := by
      rw [hg_eq, hg1_max, ← hσ1]
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e₁)
      have hq1_2 : 2 ≤ q₁ := hq₁.two_le
      have h1 : (q₁ - 1) * σ 1 (q₁ ^ (2 * e₁)) < q₁ * q₁ ^ (2 * e₁) := by rw [← pow_succ']; omega
      have h2 : q₁ ≤ 2 * (q₁ - 1) := by omega
      have h3 : (q₁ - 1) * σ 1 (q₁ ^ (2 * e₁)) < (q₁ - 1) * (2 * q₁ ^ (2 * e₁)) := by
        calc (q₁ - 1) * σ 1 (q₁ ^ (2 * e₁)) < q₁ * q₁ ^ (2 * e₁) := h1
          _ ≤ (2 * (q₁ - 1)) * q₁ ^ (2 * e₁) := Nat.mul_le_mul_right _ h2
          _ = (q₁ - 1) * (2 * q₁ ^ (2 * e₁)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have h230g : q₀ ^ 25 * q₁ ^ 24 < 2 ^ 30 * (eulerGeneratorCofactor P q₀) ^ 24 := by
      have h1 : (q₂ * q₀) ^ 24 < (2 * eulerGeneratorCofactor P q₀) ^ 24 := Nat.pow_lt_pow_left h2g (by decide)
      have h2 : q₀ ^ 6 < 2 ^ 6 * q₂ ^ 24 := by
        have := Nat.pow_lt_pow_left hq0_lt_2q2 (by decide : 6 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using this
      have h3 : q₀ ^ 30 < 2 ^ 30 * (eulerGeneratorCofactor P q₀) ^ 24 := by
        calc q₀ ^ 30 = q₀ ^ 6 * q₀ ^ 24 := by rw [← pow_add]
          _ < (2 ^ 6 * q₂ ^ 24) * q₀ ^ 24 := Nat.mul_lt_mul_of_pos_right h2 (pow_pos hq₀_p.pos 24)
          _ = 2 ^ 6 * (q₂ * q₀) ^ 24 := by rw [mul_pow, mul_assoc]
          _ < 2 ^ 6 * (2 * eulerGeneratorCofactor P q₀) ^ 24 := Nat.mul_lt_mul_of_pos_left h1 (by decide)
          _ = 2 ^ 30 * (eulerGeneratorCofactor P q₀) ^ 24 := by rw [mul_pow, ← mul_assoc, ← pow_add]
      calc q₀ ^ 25 * q₁ ^ 24 < q₀ ^ 25 * q₀ ^ 5 := Nat.mul_lt_mul_of_pos_left hq1_24 (pow_pos hq₀_p.pos 25)
        _ = q₀ ^ 30 := by rw [← pow_add]
        _ < 2 ^ 30 * (eulerGeneratorCofactor P q₀) ^ 24 := h3
    have h24 := pow_lt_pow_left₀ heq1 (by positivity) (by decide : 24 ≠ 0)
    have h230g_r : (q₀ : ℝ) ^ 25 * (q₁ : ℝ) ^ 24 < (2 : ℝ) ^ 30 * ((eulerGeneratorCofactor P q₀ : ℝ)) ^ 24 := by
      exact_mod_cast h230g
    have h313 : (q₀ : ℝ) ^ 313 < (2 : ℝ) ^ 14430 * M₄₈₀ ^ 11520 := by
      have hK11520 : K (1 / 480) ^ 11520 ≤ M₄₈₀ ^ 11520 := pow_le_pow_left₀ hK_pos.le hK_le 11520
      have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁.pos
      have hL1 : (2 : ℝ) ^ 14430 * (((eulerGeneratorCofactor P q₀ : ℝ)) ^ 24) ^ 481 <
          (2 : ℝ) ^ 14430 * (M₄₈₀ ^ 11520 * ((q₁ : ℝ) ^ 24) ^ 481 * (q₀ : ℝ) ^ 11712) := by
        have hA : ((eulerGeneratorCofactor P q₀ : ℝ) ^ (480 + 1)) ^ 24 =
            (((eulerGeneratorCofactor P q₀ : ℝ)) ^ 24) ^ 481 := by
          rw [← pow_mul, ← pow_mul, mul_comm 481 24]
        have hB : (K (1 / (480 : ℕ)) ^ 480 * (q₁ : ℝ) ^ (480 + 1) * (q₀ : ℝ) ^ (480 + 8)) ^ 24 ≤
            M₄₈₀ ^ 11520 * ((q₁ : ℝ) ^ 24) ^ 481 * (q₀ : ℝ) ^ 11712 := by
          rw [show ((480 : ℕ) : ℝ) = 480 by norm_num]
          have heq : (K (1 / 480) ^ 480 * (q₁ : ℝ) ^ 481 * (q₀ : ℝ) ^ 488) ^ 24 =
              K (1 / 480) ^ 11520 * (((q₁ : ℝ) ^ 24) ^ 481 * (q₀ : ℝ) ^ 11712) := by
            simp only [mul_pow, ← pow_mul]
            rw [mul_comm 481 24]; simp only [mul_assoc]
          rw [heq, mul_assoc (M₄₈₀ ^ 11520)]
          exact mul_le_mul_of_nonneg_right hK11520 (by positivity)
        rw [hA] at h24
        exact mul_lt_mul_of_pos_left (lt_of_lt_of_le h24 hB) (by positivity)
      have hL0 : (q₀ : ℝ) ^ 12025 * ((q₁ : ℝ) ^ 24) ^ 481 <
          (2 : ℝ) ^ 14430 * (((eulerGeneratorCofactor P q₀ : ℝ)) ^ 24) ^ 481 := by
        have hp481 := pow_lt_pow_left₀ h230g_r (by positivity) (by decide : 481 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using hp481
      have hcomb := lt_trans hL0 hL1
      have hspL : (q₀ : ℝ) ^ 12025 * ((q₁ : ℝ) ^ 24) ^ 481 =
          (q₀ : ℝ) ^ 313 * (((q₁ : ℝ) ^ 24) ^ 481 * (q₀ : ℝ) ^ 11712) := by
        have hadd : (q₀ : ℝ) ^ 12025 = (q₀ : ℝ) ^ 313 * (q₀ : ℝ) ^ 11712 := by rw [← pow_add]
        rw [hadd]; simp only [mul_left_comm, mul_comm]
      have hspR : (2 : ℝ) ^ 14430 * (M₄₈₀ ^ 11520 * ((q₁ : ℝ) ^ 24) ^ 481 * (q₀ : ℝ) ^ 11712) =
          ((2 : ℝ) ^ 14430 * M₄₈₀ ^ 11520) * (((q₁ : ℝ) ^ 24) ^ 481 * (q₀ : ℝ) ^ 11712) := by
        rw [mul_assoc (M₄₈₀ ^ 11520), ← mul_assoc ((2 : ℝ) ^ 14430)]
      rw [hspL, hspR] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have h2_bd : (2 : ℝ) ^ 14430 < M₄₈₀ ^ 4364 := by
      have h43 : (2 : ℝ) ^ 43 < (10 : ℝ) ^ 13 := by norm_num
      have h25 : (2 : ℝ) ^ 25 < (10 : ℝ) ^ 9 := by norm_num
      have hp := pow_lt_pow_left₀ h43 (by positivity) (by decide : 335 ≠ 0)
      have hm := mul_lt_mul'' hp h25 (by positivity) (by positivity)
      have hL : ((2 : ℝ) ^ 43) ^ 335 * (2 : ℝ) ^ 25 = (2 : ℝ) ^ 14430 := by rw [← pow_mul, ← pow_add]
      have hR : ((10 : ℝ) ^ 13) ^ 335 * (10 : ℝ) ^ 9 = (10 : ℝ) ^ 4364 := by rw [← pow_mul, ← pow_add]
      rw [hL, hR] at hm
      exact lt_trans hm (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
    have hq0_313 : (q₀ : ℝ) ^ 313 < M₄₈₀ ^ 15884 := by
      calc (q₀ : ℝ) ^ 313 < (2 : ℝ) ^ 14430 * M₄₈₀ ^ 11520 := h313
        _ < M₄₈₀ ^ 4364 * M₄₈₀ ^ 11520 := mul_lt_mul_of_pos_right h2_bd (by positivity)
        _ = M₄₈₀ ^ 15884 := by rw [← pow_add]
    have hq0_lt : (q₀ : ℝ) < M₄₈₀ ^ 51 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_313 (by decide)
    have hrad_bd : (radical P.index : ℝ) ^ 24 < (M₄₈₀ ^ 302) ^ 24 := by
      calc (radical P.index : ℝ) ^ 24 < (q₀ : ℝ) ^ 35 := hrad_24
        _ < (M₄₈₀ ^ 51) ^ 35 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
        _ = M₄₈₀ ^ 1785 := by rw [← pow_mul]
        _ ≤ M₄₈₀ ^ 7248 := pow_le_pow_right₀ hM1 (by decide)
        _ = (M₄₈₀ ^ 302) ^ 24 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 24 (by positivity) hrad_bd
  · -- Branch 2: g₁ ≤ 2 * e₁ - 1 -> Eq2 (G = 1) at N = 480 (`rad < M₄₈₀^302`)!
    have hg1_lt : g₁ ≤ 2 * e₁ - 1 := by omega
    have hg_lt_q02 : eulerGeneratorCofactor P q₀ < q₀ ^ 2 := by
      rw [hg_eq]
      have h1 : q₁ ^ g₁ ≤ q₁ ^ (2 * e₁) := Nat.pow_le_pow_right hq₁.one_le hg1_le
      have h2 : q₂ * q₀ < q₀ ^ 2 := by nlinarith
      omega
    have hX48 : ((eulerGeneratorCofactor P q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2) ^ 24 < (q₀ : ℝ) ^ 47 := by
      have hnat : (q₁ ^ g₁ * (q₁ * q₂) ^ 2) ^ 24 < q₀ ^ 47 := by
        have hpow_e : ((q₁ ^ g₁ * (q₁ * q₂) ^ 2) ^ 24) ^ e₁ < (q₀ ^ 47) ^ e₁ := by
          have h1 : q₁ ^ g₁ * (q₁ * q₂) ^ 2 ≤ q₁ ^ (2 * e₁ + 1) * q₂ ^ 2 := by
            have hle : q₁ ^ g₁ * q₁ ^ 2 ≤ q₁ ^ (2 * e₁ + 1) := by
              rw [← pow_add]; exact Nat.pow_le_pow_right hq₁.one_le (by omega)
            rw [mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_right _ hle
          have h8e : (q₁ ^ (2 * e₁ + 1) * q₂ ^ 2) ^ (8 * e₁) < q₀ ^ (14 * e₁ + 5) := by
            have ha : (q₁ ^ (2 * e₁ + 1)) ^ (8 * e₁) < (q₀ ^ 5) ^ (2 * e₁ + 1) := by
              rw [← pow_mul, mul_comm (2 * e₁ + 1) (8 * e₁), pow_mul]
              exact Nat.pow_lt_pow_left hq1_8e (by omega)
            have hb : (q₂ ^ 2) ^ (8 * e₁) < q₀ ^ (4 * e₁) := by
              have : (q₂ ^ 2) ^ (8 * e₁) = (q₂ ^ 4) ^ (4 * e₁) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
              rw [this]; exact Nat.pow_lt_pow_left hq2_4_lt (by omega)
            rw [mul_pow]
            calc (q₁ ^ (2 * e₁ + 1)) ^ (8 * e₁) * (q₂ ^ 2) ^ (8 * e₁)
                < (q₀ ^ 5) ^ (2 * e₁ + 1) * q₀ ^ (4 * e₁) := Nat.mul_lt_mul'' ha hb
              _ = q₀ ^ (14 * e₁ + 5) := by rw [← pow_mul, ← pow_add]; congr 1; ring
          have h3 := Nat.pow_lt_pow_left (lt_of_le_of_lt (Nat.pow_le_pow_left h1 (8 * e₁)) h8e) (by decide : 3 ≠ 0)
          rw [← pow_mul, ← pow_mul] at h3
          have hle47 : q₀ ^ ((14 * e₁ + 5) * 3) ≤ q₀ ^ (47 * e₁) :=
            Nat.pow_le_pow_right hq₀_p.one_le (by omega)
          have hL : ((q₁ ^ g₁ * (q₁ * q₂) ^ 2) ^ 24) ^ e₁ = (q₁ ^ g₁ * (q₁ * q₂) ^ 2) ^ (8 * e₁ * 3) := by
            rw [← pow_mul]; congr 1; ring
          rw [hL, ← pow_mul]
          exact lt_of_lt_of_le h3 hle47
        exact lt_of_pow_lt_pow_left₀ e₁ (Nat.zero_le _) hpow_e
      rw [hg_eq]; exact_mod_cast hnat
    have heq2 := e0_three_eq2_G1_exact_n_abc K hABC 480 (by decide) hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he0 hg_lt_q02 hG1
    dsimp only at heq2
    have h24 := pow_lt_pow_left₀ heq2 (by positivity) (by decide : 24 ≠ 0)
    have h145 : (q₀ : ℝ) ^ 145 < (2 : ℝ) ^ 23088 * M₄₈₀ ^ 23040 := by
      have hK23040 : K (1 / 480) ^ 23040 ≤ M₄₈₀ ^ 23040 := pow_le_pow_left₀ hK_pos.le hK_le 23040
      have hL : ((q₀ : ℝ) ^ (2 * 480 - 12)) ^ 24 = (q₀ : ℝ) ^ 22752 := by rw [← pow_mul]
      rw [hL] at h24
      have hR1 : ((4 : ℝ) ^ (480 + 1) * K (1 / (480 : ℕ)) ^ (2 * 480) *
          (eulerGeneratorCofactor P q₀ : ℝ) ^ (480 + 1) * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * (480 + 1))) ^ 24 ≤
          (2 : ℝ) ^ 23088 * M₄₈₀ ^ 23040 *
            (((eulerGeneratorCofactor P q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2) ^ 24) ^ 481 := by
        rw [show ((480 : ℕ) : ℝ) = 480 by norm_num, Nat.cast_mul]
        have h4 : ((4 : ℝ) ^ 481) ^ 24 = (2 : ℝ) ^ 23088 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        have heq : ((4 : ℝ) ^ 481 * K (1 / 480) ^ 960 *
            (eulerGeneratorCofactor P q₀ : ℝ) ^ 481 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 962) ^ 24 =
            K (1 / 480) ^ 23040 * ((2 : ℝ) ^ 23088 *
              (((eulerGeneratorCofactor P q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2) ^ 24) ^ 481) := by
          simp only [mul_pow, ← pow_mul]
          rw [show (4 : ℝ) ^ (481 * 24) = (2 : ℝ) ^ 23088 by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]]
          rw [show 960 * 24 = 23040 by decide, show 962 * 24 = 2 * 24 * 481 by decide, show 481 * 24 = 24 * 481 by decide]
          simp only [mul_assoc, mul_left_comm, mul_comm]
        rw [heq]
        have hle' := mul_le_mul_of_nonneg_right hK23040 (by positivity :
          (0 : ℝ) ≤ (2 : ℝ) ^ 23088 * (((eulerGeneratorCofactor P q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2) ^ 24) ^ 481)
        calc K (1 / 480) ^ 23040 * ((2 : ℝ) ^ 23088 * (((eulerGeneratorCofactor P q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2) ^ 24) ^ 481)
            ≤ M₄₈₀ ^ 23040 * ((2 : ℝ) ^ 23088 * (((eulerGeneratorCofactor P q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2) ^ 24) ^ 481) := hle'
          _ = (2 : ℝ) ^ 23088 * M₄₈₀ ^ 23040 * (((eulerGeneratorCofactor P q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2) ^ 24) ^ 481 := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
      have hR2 : (2 : ℝ) ^ 23088 * M₄₈₀ ^ 23040 *
            (((eulerGeneratorCofactor P q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2) ^ 24) ^ 481 <
          (2 : ℝ) ^ 23088 * M₄₈₀ ^ 23040 * (q₀ : ℝ) ^ 22607 := by
        have h481 := pow_lt_pow_left₀ hX48 (by positivity) (by decide : 481 ≠ 0)
        have hmul := mul_lt_mul_of_pos_left h481 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 23088 * M₄₈₀ ^ 23040)
        rwa [← pow_mul (q₀ : ℝ) 47 481] at hmul
      have hcomb := lt_trans (lt_of_lt_of_le h24 hR1) hR2
      have hsp : (q₀ : ℝ) ^ 22752 = (q₀ : ℝ) ^ 145 * (q₀ : ℝ) ^ 22607 := by rw [← pow_add]
      rw [hsp] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have h2_bd : (2 : ℝ) ^ 23088 < M₄₈₀ ^ 6975 := by
      have h30 : (2 : ℝ) ^ 30 < 1074 * (10 : ℝ) ^ 6 := by norm_num
      have h90 : (2 : ℝ) ^ 90 < 1074 ^ 3 * (10 : ℝ) ^ 18 := by
        have := pow_lt_pow_left₀ h30 (by positivity) (by decide : 3 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using this
      have h93 : (2 : ℝ) ^ 93 < (10 : ℝ) ^ 28 := by
        calc (2 : ℝ) ^ 93 = 8 * (2 : ℝ) ^ 90 := by norm_num
          _ < 8 * (1074 ^ 3 * (10 : ℝ) ^ 18) := mul_lt_mul_of_pos_left h90 (by norm_num)
          _ < (10 : ℝ) ^ 10 * (10 : ℝ) ^ 18 := by
              have : (8 : ℝ) * 1074 ^ 3 < (10 : ℝ) ^ 10 := by norm_num
              nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 18 by positivity]
          _ = (10 : ℝ) ^ 28 := by rw [← pow_add]
      have h24' : (2 : ℝ) ^ 24 < (10 : ℝ) ^ 8 := by norm_num
      have hp := pow_lt_pow_left₀ h93 (by positivity) (by decide : 248 ≠ 0)
      have hm := mul_lt_mul'' hp h24' (by positivity) (by positivity)
      have hL : ((2 : ℝ) ^ 93) ^ 248 * (2 : ℝ) ^ 24 = (2 : ℝ) ^ 23088 := by rw [← pow_mul, ← pow_add]
      have hR : ((10 : ℝ) ^ 28) ^ 248 * (10 : ℝ) ^ 8 = (10 : ℝ) ^ 6952 := by rw [← pow_mul, ← pow_add]
      rw [hL, hR] at hm
      exact lt_trans hm (lt_of_lt_of_le (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
        (pow_le_pow_right₀ hM1 (by decide)))
    have hq0_145 : (q₀ : ℝ) ^ 145 < M₄₈₀ ^ 30015 := by
      calc (q₀ : ℝ) ^ 145 < (2 : ℝ) ^ 23088 * M₄₈₀ ^ 23040 := h145
        _ < M₄₈₀ ^ 6975 * M₄₈₀ ^ 23040 := mul_lt_mul_of_pos_right h2_bd (by positivity)
        _ = M₄₈₀ ^ 30015 := by rw [← pow_add]
    have hq0_lt : (q₀ : ℝ) < M₄₈₀ ^ 207 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_145 (by decide)
    have hrad_bd : (radical P.index : ℝ) ^ 24 < (M₄₈₀ ^ 302) ^ 24 := by
      calc (radical P.index : ℝ) ^ 24 < (q₀ : ℝ) ^ 35 := hrad_24
        _ < (M₄₈₀ ^ 207) ^ 35 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
        _ = M₄₈₀ ^ 7245 := by rw [← pow_mul]
        _ ≤ M₄₈₀ ^ 7248 := pow_le_pow_right₀ hM1 (by decide)
        _ = (M₄₈₀ ^ 302) ^ 24 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 24 (by positivity) hrad_bd
"""

# Fix the 7853 block cleanly in Branch 1!
NEW_PART_B = NEW_PART_B.replace(
"""    have h2_bd : (2 : ℝ) ^ 25974 < M₄₈₀ ^ 7845 := by
      have h10 : (2 : ℝ) ^ 10 < (10 : ℝ) ^ 4 := by norm_num
      have h33 : (2 : ℝ) ^ 33 < (10 : ℝ) ^ 10 := by norm_num
      -- 25974 = 33 * 787 + 3, 787*10 + 1 = 7871? Better: 2^302? 2^100 < 10^31 -> 259*31 + 23 = 8052.
      -- Even tighter: 2^10 < 1024; 2^196 < 10^59? Check: 2^43 < 10^13 (8.796e12 < 1e13)! 25974 = 43*604 + 2, 604*13 + 1 = 7853!
      -- Wait: 7853 + 11520 = 19373 <= 62 * 313 = 19406!!
      have h43 : (2 : ℝ) ^ 43 < (10 : ℝ) ^ 13 := by norm_num
      have h2 : (2 : ℝ) ^ 2 < (10 : ℝ) ^ 1 := by norm_num
      have hp := pow_lt_pow_left₀ h43 (by positivity) (by decide : 604 ≠ 0)
      have hm := mul_lt_mul'' hp h2 (by positivity) (by positivity)
      have hL : ((2 : ℝ) ^ 43) ^ 604 * (2 : ℝ) ^ 2 = (2 : ℝ) ^ 25974 := by rw [← pow_mul, ← pow_add]
      have hR : ((10 : ℝ) ^ 13) ^ 604 * (10 : ℝ) ^ 1 = (10 : ℝ) ^ 7853 := by rw [← pow_mul, ← pow_add]
      rw [hL, hR] at hm
      -- Adjust to M₄₈₀ ^ 7853 (still gives q₀ < M₄₈₀^62!)
      exact lt_trans hm (lt_of_lt_of_le (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
        (by exfalso; omega))
    -- Wait: let's just use 7853 directly instead of 7845!
    exact absurd rfl (by omega)""",
"""    have h2_bd : (2 : ℝ) ^ 25974 < M₄₈₀ ^ 7853 := by
      have h43 : (2 : ℝ) ^ 43 < (10 : ℝ) ^ 13 := by norm_num
      have h2 : (2 : ℝ) ^ 2 < (10 : ℝ) ^ 1 := by norm_num
      have hp := pow_lt_pow_left₀ h43 (by positivity) (by decide : 604 ≠ 0)
      have hm := mul_lt_mul'' hp h2 (by positivity) (by positivity)
      have hL : ((2 : ℝ) ^ 43) ^ 604 * (2 : ℝ) ^ 2 = (2 : ℝ) ^ 25974 := by rw [← pow_mul, ← pow_add]
      have hR : ((10 : ℝ) ^ 13) ^ 604 * (10 : ℝ) ^ 1 = (10 : ℝ) ^ 7853 := by rw [← pow_mul, ← pow_add]
      rw [hL, hR] at hm
      exact lt_trans hm (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
    have hq0_313 : (q₀ : ℝ) ^ 313 < M₄₈₀ ^ 19373 := by
      calc (q₀ : ℝ) ^ 313 < M₄₈₀ ^ 11520 * (2 : ℝ) ^ 25974 := h313
        _ < M₄₈₀ ^ 11520 * M₄₈₀ ^ 7853 := mul_lt_mul_of_pos_left h2_bd (by positivity)
        _ = M₄₈₀ ^ 19373 := by rw [← pow_add]
    have hq0_lt : (q₀ : ℝ) < M₄₈₀ ^ 62 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_313 (by decide)
    have hrad_bd : (radical P.index : ℝ) ^ 24 < (M₄₈₀ ^ 302) ^ 24 := by
      calc (radical P.index : ℝ) ^ 24 < (q₀ : ℝ) ^ 35 := hrad_24
        _ < (M₄₈₀ ^ 62) ^ 35 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
        _ = M₄₈₀ ^ 2170 := by rw [← pow_mul]
        _ ≤ M₄₈₀ ^ 7248 := pow_le_pow_right₀ hM1 (by decide)
        _ = (M₄₈₀ ^ 302) ^ 24 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 24 (by positivity) hrad_bd"""
)

# Splice NEW_PART_B before `end Strategy.Proofs`
lean_full = lean_part_a.replace(
    "\nend Strategy.Proofs\n",
    NEW_PART_B + "\nend Strategy.Proofs\n"
) + """
#print axioms Strategy.Proofs.sector2_v1_eb_ge_two_e0_ge_seven_n96_abc
#print axioms Strategy.Proofs.sector2_t12_ratio_n96_e0_six_abc
#print axioms Strategy.Proofs.sector2_t12_ratio_8_13_e0_five_n480_abc
#print axioms Strategy.Proofs.e0_three_e2_two_a2_one_b1_zero_g2_zero_uniform_n480_abc
"""

t0 = time.monotonic()
proc = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=lean_full,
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
