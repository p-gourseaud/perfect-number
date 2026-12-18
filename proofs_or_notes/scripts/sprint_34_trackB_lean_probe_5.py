#!/usr/bin/env python3
"""
Sprint 34 Track B — Read-only Lean 4.37.0 Probe 5:
Tests the end-to-end Reciprocity-ABC absorption into `3^75 * K(1/24)^144`,
`lock_b_not3_preimages_volet_a_tight`, `lock_b_alpha_ge17_preimages_volet_a_tight`,
`alpha_five_preimages_sharp_volet_a_upgrade`, `lock_b_p_mod_three_eq_two_card_ge_four_five_abc`,
`assembly_v7_lock_b_general_alpha_bridge` and `descartesSpoof_and_lock_b_general_alpha_filter`
via `lake env lean --stdin -DwarningAsError=true`.
Strictly read-only: NEVER modifies any .lean file, NEVER runs `lake build`.
"""
import subprocess
import sys
import time

PROBE_5 = r"""
module

public import Strategy.Proofs.AssemblyStatusV7
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockCEoThreeFourTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

namespace Probe5

/-- Verify exact constant absorption of Reciprocity-ABC (`N = 24`) into `3^75 * K(1/24)^144`
using ONLY `7 < K(1/24)` (ZERO big numerical constants in Lean!). -/
theorem reciprocity_abc_n_lt_three75_K144
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n a : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)
    (ha_thresh : 29 * P.α + 77 ≤ 77 * a)
    (hrec_abc : (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (77 * a) <
      (3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 * (P.p : ℝ) ^ (54 * ((P.α + 1) / 2) + 50)) :
    (n : ℝ) < (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := by
  have hK7 : (7 : ℝ) < K (1 / 24) := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
  have hK1 : (1 : ℝ) < K (1 / 24) := by linarith
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hk_eq : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
  have h54k : 54 * ((P.α + 1) / 2) + 50 = 27 * P.α + 77 := by omega
  rw [h54k] at hrec_abc
  have hp2a : (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (2 * P.α) < (3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 := by
    have hsplit : (P.p : ℝ) ^ (2 * P.α) * (P.p : ℝ) ^ (27 * P.α + 77) ≤ (P.p : ℝ) ^ (77 * a) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r (by omega)
    have h1 : (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (2 * P.α) * (P.p : ℝ) ^ (27 * P.α + 77) <
        ((3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48) * (P.p : ℝ) ^ (27 * P.α + 77) := by
      calc (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (2 * P.α) * (P.p : ℝ) ^ (27 * P.α + 77)
          = (2 : ℝ) ^ 23 * ((P.p : ℝ) ^ (2 * P.α) * (P.p : ℝ) ^ (27 * P.α + 77)) := by ring
        _ ≤ (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (77 * a) := mul_le_mul_of_nonneg_left hsplit (by positivity)
        _ < (3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 * (P.p : ℝ) ^ (27 * P.α + 77) := hrec_abc
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hn2_lt : (n : ℝ) ^ 2 < ((P.p : ℝ) ^ (2 * P.α)) ^ 3 := by
    have hnat : n ^ 2 < (P.p ^ (2 * P.α)) ^ 3 := by
      have hm2 : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      have hn3 : n < (P.p ^ P.α) ^ 3 := by
        calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
          _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos P.α)
          _ = (P.p ^ P.α) ^ 3 := by ring
      calc n ^ 2 < ((P.p ^ P.α) ^ 3) ^ 2 := Nat.pow_lt_pow_left hn3 (by decide)
        _ = (P.p ^ (2 * P.α)) ^ 3 := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    exact_mod_cast hnat
  have hcube := pow_lt_pow_left₀ hp2a (by positivity) (by decide : 3 ≠ 0)
  have h2_69 : (2 : ℝ) ^ 69 * (n : ℝ) ^ 2 < (3 : ℝ) ^ 150 * 7 ^ 81 * K (1 / 24) ^ 144 := by
    have hL : ((2 : ℝ) ^ 23 * (P.p : ℝ) ^ (2 * P.α)) ^ 3 = (2 : ℝ) ^ 69 * ((P.p : ℝ) ^ (2 * P.α)) ^ 3 := by
      rw [mul_pow, ← pow_mul]
    have hR : ((3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48) ^ 3 = (3 : ℝ) ^ 150 * 7 ^ 81 * K (1 / 24) ^ 144 := by
      ring
    rw [hL, hR] at hcube
    exact lt_trans (mul_lt_mul_of_pos_left hn2_lt (by positivity)) hcube
  have h7_le : (7 : ℝ) ^ 81 ≤ (2 : ℝ) ^ 69 * K (1 / 24) ^ 144 := by
    have h1 : (7 : ℝ) ^ 81 < K (1 / 24) ^ 81 := pow_lt_pow_left₀ hK7 (by norm_num) (by decide)
    have h2 : K (1 / 24) ^ 81 ≤ K (1 / 24) ^ 144 := pow_le_pow_right₀ hK1.le (by decide)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ 69 := one_le_pow₀ (by norm_num)
    calc (7 : ℝ) ^ 81 ≤ K (1 / 24) ^ 144 := le_trans h1.le h2
      _ = 1 * K (1 / 24) ^ 144 := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ 69 * K (1 / 24) ^ 144 := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hfinal2 : (2 : ℝ) ^ 69 * (n : ℝ) ^ 2 < (2 : ℝ) ^ 69 * ((3 : ℝ) ^ 75 * K (1 / 24) ^ 144) ^ 2 := by
    have hR : (3 : ℝ) ^ 150 * 7 ^ 81 * K (1 / 24) ^ 144 ≤
        (2 : ℝ) ^ 69 * ((3 : ℝ) ^ 75 * K (1 / 24) ^ 144) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h7_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ 150 * K (1 / 24) ^ 144)
      calc (3 : ℝ) ^ 150 * 7 ^ 81 * K (1 / 24) ^ 144
          = (3 : ℝ) ^ 150 * K (1 / 24) ^ 144 * 7 ^ 81 := by ring
        _ ≤ (3 : ℝ) ^ 150 * K (1 / 24) ^ 144 * ((2 : ℝ) ^ 69 * K (1 / 24) ^ 144) := hmul
        _ = (2 : ℝ) ^ 69 * ((3 : ℝ) ^ 75 * K (1 / 24) ^ 144) ^ 2 := by ring
    exact lt_of_lt_of_le h2_69 hR
  have hn2_final : (n : ℝ) ^ 2 < ((3 : ℝ) ^ 75 * K (1 / 24) ^ 144) ^ 2 :=
    lt_of_mul_lt_mul_left hfinal2 (by positivity)
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hn2_final

/-- Verify `e >= 2, 3 * a >= alpha + 1 => n < K(1/24)^144 <= 3^75 * K(1/24)^144` for ALL `9 <= alpha`! -/
theorem preimage_e_ge2_3a_ge_alpha_add1_n_lt_K144
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n a e : ℕ} (P : OddPerfectParams n) (hα9 : 9 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)
    (he2 : 2 ≤ e) (h3a : P.α + 1 ≤ 3 * a)
    (hpre : (P.p : ℝ) ^ ((a - 1) * (73 * e - 26)) <
      K (1 / 24) ^ (72 * e) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 26))) :
    (n : ℝ) < (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := by
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hexp : 2 * (P.α + 1) * (2 * e + 26) + 3 * e * P.α ≤ 2 * (a - 1) * (73 * e - 26) := by
    have hα_cases : P.α = 9 ∨ P.α = 13 ∨ 17 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with h9 | h13 | h17
    · have ha4 : 4 ≤ a := by omega
      have hmul : 2 * 3 * (73 * e - 26) ≤ 2 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have ha5 : 5 ≤ a := by omega
      have hmul : 2 * 4 * (73 * e - 26) ≤ 2 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · set ep : ℕ := e - 2
      have he_eq : e = 2 + ep := by omega
      have hmul3 : 2 * (P.α - 2) * (73 * e - 26) ≤ 3 * (2 * (a - 1) * (73 * e - 26)) := by
        have h3a1 : P.α - 2 ≤ 3 * (a - 1) := by omega
        calc 2 * (P.α - 2) * (73 * e - 26) ≤ 2 * (3 * (a - 1)) * (73 * e - 26) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h3a1)
          _ = 3 * (2 * (a - 1) * (73 * e - 26)) := by ring
      have hkey : 3 * (2 * (P.α + 1) * (2 * e + 26) + 3 * e * P.α) ≤ 2 * (P.α - 2) * (73 * e - 26) := by
        rw [he_eq]
        have hsub1 : 2 ≤ P.α := by omega
        have hsub2 : 26 ≤ 73 * (2 + ep) := by omega
        zify [hsub1, hsub2]
        nlinarith
      omega
  have hsq := pow_lt_pow_left₀ hpre (by positivity) (by decide : 2 ≠ 0)
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hsq
  have hp3ea : (P.p : ℝ) ^ (3 * e * P.α) < K (1 / 24) ^ (144 * e) := by
    have hsplit : (P.p : ℝ) ^ (3 * e * P.α) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 26) * 2) ≤
        (P.p : ℝ) ^ ((a - 1) * (73 * e - 26) * 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r (by omega)
    have h1 := lt_of_le_of_lt hsplit hsq
    rw [show 72 * e * 2 = 144 * e by ring] at h1
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hpow_pa : ((P.p : ℝ) ^ P.α) ^ (3 * e) < (K (1 / 24) ^ 48) ^ (3 * e) := by
    rw [← pow_mul, ← pow_mul]
    simpa only [show P.α * (3 * e) = 3 * e * P.α by ring, show 48 * (3 * e) = 144 * e by ring] using hp3ea
  have hpa_lt : (P.p : ℝ) ^ P.α < K (1 / 24) ^ 48 :=
    lt_of_pow_lt_pow_left₀ (3 * e) (by positivity) hpow_pa
  have hn_lt : (n : ℝ) < ((P.p : ℝ) ^ P.α) ^ 3 := by
    have hnat : n < (P.p ^ P.α) ^ 3 := by
      have hm2 : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos P.α)
        _ = (P.p ^ P.α) ^ 3 := by ring
    exact_mod_cast hnat
  have hn_K144 : (n : ℝ) < K (1 / 24) ^ 144 := by
    have h3 := pow_lt_pow_left₀ hpa_lt (by positivity) (by decide : 3 ≠ 0)
    rw [← pow_mul] at h3
    exact lt_trans hn_lt h3
  have h1le3 : (1 : ℝ) ≤ (3 : ℝ) ^ 75 := one_le_pow₀ (by norm_num)
  calc (n : ℝ) < K (1 / 24) ^ 144 := hn_K144
    _ = 1 * K (1 / 24) ^ 144 := (one_mul _).symm
    _ ≤ (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := mul_le_mul_of_nonneg_right h1le3 (by positivity)

/-- Verify `p % 3 = 2 ∧ 17 <= alpha ∧ 4 * a >= alpha + 1 => n < K(1/96)^864` (forcing `5 <= |S_p|`!). -/
theorem preimage_p_mod3_eq2_card_ge5_core
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n a e : ℕ} (P : OddPerfectParams n) (hα17 : 17 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)
    (he2 : 2 ≤ e) (h4a : P.α + 1 ≤ 4 * a)
    (hpre96 : (P.p : ℝ) ^ ((a - 1) * (289 * e - 98)) <
      K (1 / 96) ^ (288 * e) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 98))) :
    (n : ℝ) < K (1 / 96) ^ 864 := by
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have h4a_exact : P.α + 3 ≤ 4 * a := by have := P.hα4; omega
  have hexp : (P.α + 1) * (2 * e + 98) + e * P.α ≤ (a - 1) * (289 * e - 98) := by
    set ep : ℕ := e - 2
    have he_eq : e = 2 + ep := by omega
    have hmul4 : (P.α - 1) * (289 * e - 98) ≤ 4 * ((a - 1) * (289 * e - 98)) := by
      have h1 : P.α - 1 ≤ 4 * (a - 1) := by omega
      calc (P.α - 1) * (289 * e - 98) ≤ (4 * (a - 1)) * (289 * e - 98) := Nat.mul_le_mul_right _ h1
        _ = 4 * ((a - 1) * (289 * e - 98)) := by ring
    have hkey : 4 * ((P.α + 1) * (2 * e + 98) + e * P.α) ≤ (P.α - 1) * (289 * e - 98) := by
      rw [he_eq]
      have hsub1 : 1 ≤ P.α := by omega
      have hsub2 : 98 ≤ 289 * (2 + ep) := by omega
      zify [hsub1, hsub2]
      nlinarith
    omega
  have hpea : (P.p : ℝ) ^ (e * P.α) < K (1 / 96) ^ (288 * e) := by
    have hsplit : (P.p : ℝ) ^ (e * P.α) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 98)) ≤
        (P.p : ℝ) ^ ((a - 1) * (289 * e - 98)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r (by omega)
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hsplit hpre96) (by positivity)
  have hpow : ((P.p : ℝ) ^ P.α) ^ e < (K (1 / 96) ^ 288) ^ e := by
    rw [← pow_mul, ← pow_mul]
    simpa only [mul_comm P.α e] using hpea
  have hpa : (P.p : ℝ) ^ P.α < K (1 / 96) ^ 288 := lt_of_pow_lt_pow_left₀ e (by positivity) hpow
  have hn_lt : (n : ℝ) < ((P.p : ℝ) ^ P.α) ^ 3 := by
    have hnat : n < (P.p ^ P.α) ^ 3 := by
      have hm2 : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos P.α)
        _ = (P.p ^ P.α) ^ 3 := by ring
    exact_mod_cast hnat
  have h3 := pow_lt_pow_left₀ hpa (by positivity) (by decide : 3 ≠ 0)
  rw [← pow_mul] at h3
  exact lt_trans hn_lt h3

/-- Verify Anti-Spoof & Sharpness filter (100% pure N, O(1), zero big Nat.pow!). -/
theorem descartesSpoof_and_lock_b_general_alpha_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    (7 ∣ 3 ^ 2 - 3 + 1 ∧ 3 ∣ 7 ^ 2 + 7 + 1 ∧ ¬ (3 ^ 2 ∣ 7 ^ 2 + 7 + 1)) ∧
    (3 ∣ (13 - 1) / 4 ∧ 3 ^ 2 + 3 + 1 = 13) ∧
    (Nat.Prime 181 ∧ Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) := by
  have hf := descartesSpoof_assembly_status_v7_filter
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by norm_num, by norm_num, by decide⟩⟩

end Probe5
"""

t0 = time.time()
proc = subprocess.run(
    ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
    input=PROBE_5,
    text=True,
    capture_output=True,
    timeout=240,
)
dt = time.time() - t0
ok = (proc.returncode == 0)
print(f"[PROBE_5_ABSORPTION_CARD5_FILTER] exit={proc.returncode} ({dt:.2f}s) {'PASS' if ok else 'FAIL'}")
if not ok:
    print("--- STDOUT ---")
    print(proc.stdout[-4000:])
    print("--- STDERR ---")
    print(proc.stderr[-4000:])
sys.exit(0 if ok else 1)
