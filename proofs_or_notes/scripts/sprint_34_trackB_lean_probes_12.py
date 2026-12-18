#!/usr/bin/env python3
"""
Sprint 34 Track B — Read-only Lean 4.37.0 probes (Probes 1 & 2: Bloc 1 Pure-N & Bloc 2 ABC Engines)
via `lake env lean --stdin -DwarningAsError=true`.
Strictly read-only: NEVER modifies any .lean file, NEVER runs `lake build`.
"""
import subprocess
import sys
import time

def run_probe(name: str, code: str) -> bool:
    t0 = time.time()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=code,
        text=True,
        capture_output=True,
        timeout=240,
    )
    dt = time.time() - t0
    ok = (proc.returncode == 0)
    print(f"[{name}] exit={proc.returncode} ({dt:.2f}s) {'PASS' if ok else 'FAIL'}")
    if not ok:
        print("--- STDOUT ---")
        print(proc.stdout[-4000:])
        print("--- STDERR ---")
        print(proc.stderr[-4000:])
    return ok

PROBE_1 = r"""
module

public import Strategy.Proofs.LockBAlphaFiveJointRadical
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

namespace Probe1

/-- Bloc 1 Thm 1: Pure-N quadratic cyclotomic reciprocity for ALL Q >= 2 (even 3 | Q!). -/
theorem quadratic_cyclotomic_reciprocity_not_sq_dvd
    (Q q : ℕ) (hQ2 : 2 ≤ Q)
    (hq : q ∣ Q ^ 2 - Q + 1 ∨ q ∣ Q ^ 2 + Q + 1) :
    ¬ (Q ^ 2 ∣ q ^ 2 + q + 1) := by
  intro hQ2_dvd
  have hQ_le_Q2 : Q ≤ Q ^ 2 := by nlinarith
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · rcases hq with h1 | h2
      · have := zero_dvd_iff.mp h1; omega
      · have := zero_dvd_iff.mp h2; omega
    · exact hpos
  have hsmall_case : q ≤ Q + 1 → False := by
    intro hle
    rcases (by omega : q ≤ Q - 1 ∨ q = Q ∨ q = Q + 1) with hlt | hqeq | hqeq
    · have hq1 : q + 1 ≤ Q := by omega
      have h1 : q ^ 2 + q + 1 < Q ^ 2 := by nlinarith
      have h2 : Q ^ 2 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hQ2_dvd
      omega
    · rw [hqeq] at hQ2_dvd
      have h1 : Q ^ 2 < Q ^ 2 + Q + 1 := by omega
      have h2 : Q ^ 2 + Q + 1 < 2 * Q ^ 2 := by nlinarith
      obtain ⟨t, ht⟩ := hQ2_dvd
      rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
      · omega
      · omega
      · have : 2 * Q ^ 2 ≤ Q ^ 2 * t := by nlinarith
        omega
    · rw [hqeq] at hQ2_dvd
      rcases (by omega : Q = 2 ∨ Q = 3 ∨ 4 ≤ Q) with rfl | rfl | hQ4
      · revert hQ2_dvd; decide
      · revert hQ2_dvd; decide
      · have h1 : Q ^ 2 < (Q + 1) ^ 2 + (Q + 1) + 1 := by nlinarith
        have h2 : (Q + 1) ^ 2 + (Q + 1) + 1 < 2 * Q ^ 2 := by nlinarith
        obtain ⟨t, ht⟩ := hQ2_dvd
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
        · omega
        · omega
        · have : 2 * Q ^ 2 ≤ Q ^ 2 * t := by nlinarith
          omega
  rcases hq with ⟨M, hMq⟩ | ⟨M, hMq⟩
  · have hM_pos : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with rfl | hpos
      · rw [mul_zero] at hMq; omega
      · exact hpos
    by_cases hMQ : Q ≤ M
    · apply hsmall_case
      have hmul : Q * q ≤ Q ^ 2 - Q + 1 := by
        calc
          Q * q ≤ M * q := Nat.mul_le_mul_right q hMQ
          _ = q * M := mul_comm M q
          _ = Q ^ 2 - Q + 1 := hMq.symm
      zify [hQ_le_Q2] at hmul
      have : (q : ℤ) ≤ (Q : ℤ) + 1 := by nlinarith
      exact_mod_cast this
    · have hM_lt : M ≤ Q - 1 := by omega
      have hQ2_dvd_M : (Q : ℤ) ^ 2 ∣ (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
        obtain ⟨t, ht⟩ := hQ2_dvd
        refine ⟨(M : ℤ) ^ 2 * (t : ℤ), ?_⟩
        have htZ : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (Q : ℤ) ^ 2 * (t : ℤ) := by exact_mod_cast ht
        rw [htZ]; ring
      have hMqZ : (M : ℤ) * (q : ℤ) = (Q : ℤ) ^ 2 - (Q : ℤ) + 1 := by
        have h1 : M * q = Q ^ 2 - Q + 1 := by rw [mul_comm, ← hMq]
        zify [hQ_le_Q2] at h1; exact h1
      have hid : (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
          (Q : ℤ) ^ 2 * ((Q : ℤ) ^ 2 - 2 * (Q : ℤ) + ((M : ℤ) + 3)) +
            (-((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1)) := by
        have h1 : (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
            ((M : ℤ) * (q : ℤ)) ^ 2 + (M : ℤ) * ((M : ℤ) * (q : ℤ)) + (M : ℤ) ^ 2 := by ring
        rw [h1, hMqZ]; ring
      rw [hid] at hQ2_dvd_M
      have hQ2_rem : (Q : ℤ) ^ 2 ∣ -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) :=
        (Int.dvd_add_right (dvd_mul_right ((Q : ℤ) ^ 2) _)).mp hQ2_dvd_M
      have hQ_dvd_MM : (Q : ℤ) ∣ (M : ℤ) ^ 2 + (M : ℤ) + 1 := by
        have hQ_rem : (Q : ℤ) ∣ -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) :=
          dvd_trans ⟨(Q : ℤ), by ring⟩ hQ2_rem
        exact (Int.dvd_add_right (dvd_mul_left (Q : ℤ) _)).mp hQ_rem
      obtain ⟨L, hL⟩ := hQ_dvd_MM
      have hL_pos : 1 ≤ L := by nlinarith
      have hL_le_M : L ≤ (M : ℤ) := by
        have h1 : (M : ℤ) ^ 2 + (M : ℤ) + 1 ≤ (M : ℤ) * (Q : ℤ) + 1 := by nlinarith
        have hne : L * (Q : ℤ) ≠ (M : ℤ) * (Q : ℤ) + 1 := by
          intro heq
          have hdvd1 : (Q : ℤ) ∣ 1 := ⟨L - (M : ℤ), by linarith⟩
          have := Int.le_of_dvd (by decide) hdvd1
          omega
        nlinarith
      have hQ_dvd_diff : (Q : ℤ) ∣ L - (M : ℤ) - 2 := by
        have hsub : -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) =
            (Q : ℤ) * (L - (M : ℤ) - 2) := by rw [hL]; ring
        rw [hsub] at hQ2_rem
        obtain ⟨k, hk⟩ := hQ2_rem
        refine ⟨k, ?_⟩
        have hQne : (Q : ℤ) ≠ 0 := by omega
        apply mul_left_cancel₀ hQne
        calc
          (Q : ℤ) * (L - (M : ℤ) - 2) = (Q : ℤ) ^ 2 * k := hk
          _ = (Q : ℤ) * ((Q : ℤ) * k) := by ring
      obtain ⟨k, hk⟩ := hQ_dvd_diff
      have hk_eq : k = -1 := by
        have hlo : -(Q : ℤ) ≤ L - (M : ℤ) - 2 := by omega
        have hhi : L - (M : ℤ) - 2 ≤ -2 := by omega
        nlinarith
      rw [hk_eq] at hk
      have hL1 : L = 1 := by omega
      have hMQ1 : (M : ℤ) = (Q : ℤ) - 1 := by omega
      rw [hL1, hMQ1] at hL
      nlinarith
  · have hM_pos : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with rfl | hpos
      · rw [mul_zero] at hMq; omega
      · exact hpos
    by_cases hMQ : Q ≤ M
    · apply hsmall_case
      have hmul : Q * q ≤ Q ^ 2 + Q + 1 := by
        calc
          Q * q ≤ M * q := Nat.mul_le_mul_right q hMQ
          _ = q * M := mul_comm M q
          _ = Q ^ 2 + Q + 1 := hMq.symm
      nlinarith
    · have hM_lt : M ≤ Q - 1 := by omega
      have hQ2_dvd_M : (Q : ℤ) ^ 2 ∣ (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
        obtain ⟨t, ht⟩ := hQ2_dvd
        refine ⟨(M : ℤ) ^ 2 * (t : ℤ), ?_⟩
        have htZ : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (Q : ℤ) ^ 2 * (t : ℤ) := by exact_mod_cast ht
        rw [htZ]; ring
      have hMqZ : (M : ℤ) * (q : ℤ) = (Q : ℤ) ^ 2 + (Q : ℤ) + 1 := by
        have h1 : M * q = Q ^ 2 + Q + 1 := by rw [mul_comm, ← hMq]
        exact_mod_cast h1
      have hid : (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
          (Q : ℤ) ^ 2 * ((Q : ℤ) ^ 2 + 2 * (Q : ℤ) + ((M : ℤ) + 3)) +
            (((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1)) := by
        have h1 : (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
            ((M : ℤ) * (q : ℤ)) ^ 2 + (M : ℤ) * ((M : ℤ) * (q : ℤ)) + (M : ℤ) ^ 2 := by ring
        rw [h1, hMqZ]; ring
      rw [hid] at hQ2_dvd_M
      have hQ2_rem : (Q : ℤ) ^ 2 ∣ ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) :=
        (Int.dvd_add_right (dvd_mul_right ((Q : ℤ) ^ 2) _)).mp hQ2_dvd_M
      have hQ_dvd_MM : (Q : ℤ) ∣ (M : ℤ) ^ 2 + (M : ℤ) + 1 := by
        have hQ_rem : (Q : ℤ) ∣ ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) :=
          dvd_trans ⟨(Q : ℤ), by ring⟩ hQ2_rem
        exact (Int.dvd_add_right (dvd_mul_left (Q : ℤ) _)).mp hQ_rem
      obtain ⟨L, hL⟩ := hQ_dvd_MM
      have hL_pos : 1 ≤ L := by nlinarith
      have hL_le_M : L ≤ (M : ℤ) := by
        have h1 : (M : ℤ) ^ 2 + (M : ℤ) + 1 ≤ (M : ℤ) * (Q : ℤ) + 1 := by nlinarith
        have hne : L * (Q : ℤ) ≠ (M : ℤ) * (Q : ℤ) + 1 := by
          intro heq
          have hdvd1 : (Q : ℤ) ∣ 1 := ⟨L - (M : ℤ), by linarith⟩
          have := Int.le_of_dvd (by decide) hdvd1
          omega
        nlinarith
      have hQ_dvd_sum : (Q : ℤ) ∣ (M : ℤ) + L + 2 := by
        have hsum : ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) =
            (Q : ℤ) * ((M : ℤ) + L + 2) := by rw [hL]; ring
        rw [hsum] at hQ2_rem
        obtain ⟨k, hk⟩ := hQ2_rem
        refine ⟨k, ?_⟩
        have hQne : (Q : ℤ) ≠ 0 := by omega
        apply mul_left_cancel₀ hQne
        calc
          (Q : ℤ) * ((M : ℤ) + L + 2) = (Q : ℤ) ^ 2 * k := hk
          _ = (Q : ℤ) * ((Q : ℤ) * k) := by ring
      obtain ⟨k, hk⟩ := hQ_dvd_sum
      have hk_cases : k = 1 ∨ k = 2 := by
        have hlo : 4 ≤ (M : ℤ) + L + 2 := by omega
        have hhi : (M : ℤ) + L + 2 ≤ 2 * (Q : ℤ) := by omega
        have hk_pos : 1 ≤ k := by nlinarith
        have hk_le2 : k ≤ 2 := by nlinarith
        omega
      rcases hk_cases with rfl | rfl
      · have hL_eq : L = (Q : ℤ) - (M : ℤ) - 2 := by linarith
        have hsq : (2 * (M : ℤ) + (Q : ℤ) + 1) ^ 2 = 5 * (Q : ℤ) ^ 2 - 6 * (Q : ℤ) - 3 := by
          rw [hL_eq] at hL; linarith [show (2 * (M : ℤ) + (Q : ℤ) + 1) ^ 2 -
            (5 * (Q : ℤ) ^ 2 - 6 * (Q : ℤ) - 3) =
            4 * ((M : ℤ) ^ 2 + (M : ℤ) + 1 - (Q : ℤ) * ((Q : ℤ) - (M : ℤ) - 2)) by ring]
        set X : ℤ := 2 * (M : ℤ) + (Q : ℤ) + 1
        set a : ℤ := X % 9
        set b : ℤ := (Q : ℤ) % 9
        have hdivX : 9 * (X / 9) + a = X := Int.mul_ediv_add_emod X 9
        have hdivQ : 9 * ((Q : ℤ) / 9) + b = (Q : ℤ) := Int.mul_ediv_add_emod (Q : ℤ) 9
        have h9dvd : (9 : ℤ) ∣ a ^ 2 - (5 * b ^ 2 - 6 * b - 3) := by
          refine ⟨5 * ((Q : ℤ) / 9) * ((Q : ℤ) + b) - 6 * ((Q : ℤ) / 9) - (X / 9) * (X + a), ?_⟩
          have h1 : X ^ 2 - a ^ 2 = 9 * ((X / 9) * (X + a)) := by
            have : X - a = 9 * (X / 9) := by linarith
            calc X ^ 2 - a ^ 2 = (X - a) * (X + a) := by ring
              _ = 9 * (X / 9) * (X + a) := by rw [this]
              _ = 9 * ((X / 9) * (X + a)) := by ring
          have h2 : (5 * (Q : ℤ) ^ 2 - 6 * (Q : ℤ) - 3) - (5 * b ^ 2 - 6 * b - 3) =
              9 * (5 * ((Q : ℤ) / 9) * ((Q : ℤ) + b) - 6 * ((Q : ℤ) / 9)) := by
            have : (Q : ℤ) - b = 9 * ((Q : ℤ) / 9) := by linarith
            calc (5 * (Q : ℤ) ^ 2 - 6 * (Q : ℤ) - 3) - (5 * b ^ 2 - 6 * b - 3)
                = 5 * ((Q : ℤ) - b) * ((Q : ℤ) + b) - 6 * ((Q : ℤ) - b) := by ring
              _ = 5 * (9 * ((Q : ℤ) / 9)) * ((Q : ℤ) + b) - 6 * (9 * ((Q : ℤ) / 9)) := by rw [this]
              _ = 9 * (5 * ((Q : ℤ) / 9) * ((Q : ℤ) + b) - 6 * ((Q : ℤ) / 9)) := by ring
          linarith
        have ha_lo : 0 ≤ a := Int.emod_nonneg X (by decide)
        have ha_hi : a < 9 := Int.emod_lt_of_pos X (by decide)
        have hb_lo : 0 ≤ b := Int.emod_nonneg (Q : ℤ) (by decide)
        have hb_hi : b < 9 := Int.emod_lt_of_pos (Q : ℤ) (by decide)
        interval_cases a <;> interval_cases b <;> revert h9dvd <;> decide
      · have hMQ1 : (M : ℤ) = (Q : ℤ) - 1 := by omega
        have hLQ1 : L = (Q : ℤ) - 1 := by omega
        rw [hMQ1, hLQ1] at hL
        nlinarith

/-- Bloc 1 Thm 2: Pure-N half-equation reciprocity for odd Q >= 5 and odd q >= 3. -/
theorem odd_div_half_add_one_and_sub_one_phi3_reciprocity
    (Q q : ℕ) (hQ_odd : Odd Q) (hQ5 : 5 ≤ Q) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    (q ∣ (Q + 1) / 2 → ¬ (Q ∣ q ^ 2 + q + 1)) ∧
    (4 ∣ Q - 1 → q ∣ (Q - 1) / 4 → (Q ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = Q)) := by
  constructor
  · intro hq_dvd hQ_dvd
    have h2Q : 2 * ((Q + 1) / 2) = Q + 1 := by obtain ⟨t, rfl⟩ := hQ_odd; omega
    obtain ⟨M, hM⟩ := hq_dvd
    have h2Mq : 2 * M * q = Q + 1 := by
      calc 2 * M * q = 2 * (q * M) := by ring
        _ = 2 * ((Q + 1) / 2) := by rw [← hM]
        _ = Q + 1 := h2Q
    have hM_pos : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with rfl | hp
      · rw [mul_zero, zero_mul] at h2Mq; omega
      · exact hp
    rcases (by obtain ⟨t, rfl⟩ := hq_odd; omega : q = 3 ∨ q = 5 ∨ 7 ≤ q) with rfl | rfl | hq7
    · have hQ13 : Q ∣ 13 := by simpa using hQ_dvd
      have hQ_eq : Q = 13 := ((by decide : Nat.Prime 13).eq_one_or_self_of_dvd Q hQ13).resolve_left (by omega)
      omega
    · have hQ31 : Q ∣ 31 := by simpa using hQ_dvd
      have hQ_eq : Q = 31 := ((by decide : Nat.Prime 31).eq_one_or_self_of_dvd Q hQ31).resolve_left (by omega)
      omega
    · have hid : 4 * M ^ 2 * (q ^ 2 + q + 1) = Q ^ 2 + 2 * (M + 1) * Q + (4 * M ^ 2 + 2 * M + 1) := by
        calc 4 * M ^ 2 * (q ^ 2 + q + 1) = (2 * M * q) ^ 2 + 2 * M * (2 * M * q) + 4 * M ^ 2 := by ring
          _ = (Q + 1) ^ 2 + 2 * M * (Q + 1) + 4 * M ^ 2 := by rw [h2Mq]
          _ = Q ^ 2 + 2 * (M + 1) * Q + (4 * M ^ 2 + 2 * M + 1) := by ring
      have hQ_dvd_4M : Q ∣ 4 * M ^ 2 + 2 * M + 1 := by
        have hd1 : Q ∣ Q ^ 2 + 2 * (M + 1) * Q + (4 * M ^ 2 + 2 * M + 1) :=
          hid ▸ dvd_mul_of_dvd_right hQ_dvd (4 * M ^ 2)
        have hd2 : Q ∣ Q ^ 2 + 2 * (M + 1) * Q := ⟨Q + 2 * (M + 1), by ring⟩
        exact (Nat.dvd_add_right hd2).mp hd1
      have h4M_ge : Q ≤ 4 * M ^ 2 + 2 * M + 1 := Nat.le_of_dvd (by positivity) hQ_dvd_4M
      have h14M : 14 * M ≤ Q + 1 := by
        calc 14 * M = 2 * M * 7 := by ring
          _ ≤ 2 * M * q := Nat.mul_le_mul_left (2 * M) hq7
          _ = Q + 1 := h2Mq
      have hlt2Q : q ^ 2 + q + 1 < 2 * Q := by
        have hmul : 4 * M ^ 2 * (q ^ 2 + q + 1) < 4 * M ^ 2 * (2 * Q) := by
          rw [hid]
          nlinarith
        exact Nat.lt_of_mul_lt_mul_left hmul
      obtain ⟨t, ht⟩ := hQ_dvd
      have ht1 : t = 1 := by
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
        · omega
        · rfl
        · nlinarith
      rw [ht1, mul_one] at ht
      have hq_dvd_Q1 : q ∣ Q + 1 := ⟨2 * M, by linarith⟩
      have hq_dvd_2 : q ∣ 2 := by
        have hsum : Q + 1 = q * (q + 1) + 2 := by linarith
        rw [hsum] at hq_dvd_Q1
        exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).mp hq_dvd_Q1
      have := Nat.le_of_dvd (by decide) hq_dvd_2
      omega
  · intro h4Q hq_dvd
    refine ⟨fun hQ_dvd ↦ ?_, fun heq ↦ heq ▸ dvd_rfl⟩
    obtain ⟨M, hM⟩ := hq_dvd
    set L0 : ℕ := 4 * M
    have h4eq : 4 * ((Q - 1) / 4) = Q - 1 := Nat.mul_div_cancel' h4Q
    have hL0q : L0 * q = Q - 1 := by
      calc L0 * q = 4 * (q * M) := by dsimp only [L0]; ring
        _ = 4 * ((Q - 1) / 4) := by rw [← hM]
        _ = Q - 1 := h4eq
    have hL0_pos : 1 ≤ L0 := by
      rcases Nat.eq_zero_or_pos L0 with h0 | hp
      · rw [h0, zero_mul] at hL0q; omega
      · exact hp
    have hid : L0 ^ 2 * (q ^ 2 + q + 1) + (2 * Q + L0) = Q ^ 2 + L0 * Q + L0 ^ 2 + 1 := by
      have h1 : L0 * q + 1 = Q := by omega
      zify at h1 ⊢
      have h3 : (L0 : ℤ) * (q : ℤ) = (Q : ℤ) - 1 := by linarith
      have h2Z : (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
          ((L0 : ℤ) * (q : ℤ)) ^ 2 + (L0 : ℤ) * ((L0 : ℤ) * (q : ℤ)) + (L0 : ℤ) ^ 2 := by ring
      rw [h2Z, h3]; ring
    have hsub : L0 ≤ L0 ^ 2 := by nlinarith
    have hQ_dvd_L0 : Q ∣ L0 ^ 2 - L0 + 1 := by
      have hZ : (Q : ℤ) ∣ (L0 : ℤ) ^ 2 - (L0 : ℤ) + 1 := by
        have hd : (Q : ℤ) ∣ (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
          obtain ⟨t, ht⟩ := hQ_dvd
          refine ⟨(L0 : ℤ) ^ 2 * (t : ℤ), ?_⟩
          have htZ : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (Q : ℤ) * (t : ℤ) := by exact_mod_cast ht
          rw [htZ]; ring
        have hidZ : (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
            (Q : ℤ) * ((Q : ℤ) + (L0 : ℤ) - 2) + ((L0 : ℤ) ^ 2 - (L0 : ℤ) + 1) := by
          have hcast : (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) + (2 * (Q : ℤ) + (L0 : ℤ)) =
              (Q : ℤ) ^ 2 + (L0 : ℤ) * (Q : ℤ) + (L0 : ℤ) ^ 2 + 1 := by exact_mod_cast hid
          linarith
        rw [hidZ] at hd
        exact (Int.dvd_add_right (dvd_mul_right (Q : ℤ) _)).mp hd
      have hZnat : ((Q : ℕ) : ℤ) ∣ (((L0 ^ 2 - L0 + 1 : ℕ) : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_one]
        exact hZ
      exact Int.ofNat_dvd.mp hZnat
    have hL0_ge : Q ≤ L0 ^ 2 - L0 + 1 := Nat.le_of_dvd (by omega) hQ_dvd_L0
    have hlt2Q : q ^ 2 + q + 1 < 2 * Q := by
      have hmul : L0 ^ 2 * (q ^ 2 + q + 1) < L0 ^ 2 * (2 * Q) := by
        zify [hsub] at hL0_ge
        zify at hid ⊢
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left hmul
    obtain ⟨t, ht⟩ := hQ_dvd
    have ht1 : t = 1 := by
      rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
      · omega
      · rfl
      · nlinarith
    rw [ht1, mul_one] at ht
    exact ht

/-- Bloc 1 Thm 3: Unconditional pure-N corollary for ALL odd perfect numbers with 5 <= alpha (Verrou B & C). -/
theorem alpha_ge_five_sigma_p_divisors_phi3_pure_nat
    {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hq : q.Prime) (hq_sv : q ∣ P.s * P.v) :
    let k := (P.α + 1) / 2
    (3 ∣ k → ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)) ∧
    (q ∣ (P.p ^ k + 1) / 2 → ¬ (P.p ^ k ∣ q ^ 2 + q + 1)) ∧
    (q ∣ σ 1 (P.p ^ (k - 1)) → (P.p ^ k ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = P.p ^ k)) ∧
    ¬ (P.p ^ (k + 1) ∣ q ^ 2 + q + 1) := by
  intro k
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk3 : 3 ≤ k := by omega
  have hq_odd : Odd q := by
    have hq_m : q ∣ P.m := by
      have hm_eq : P.m = P.s * P.v * P.u := by dsimp only [OddPerfectParams.m]; ring
      exact hm_eq ▸ dvd_mul_of_dvd_left hq_sv P.u
    have hq_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hq_m (by decide)) _
    have hq_ne2 : q ≠ 2 := fun h2 ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hq_n))
    exact hq.odd_of_ne_two hq_ne2
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hpk_odd : Odd (P.p ^ k) := (P.hp_prime.odd_of_ne_two (by omega)).pow
  have hpk5 : 5 ≤ P.p ^ k := by
    calc 5 ≤ P.p := hp5
      _ = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ k := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
  have hpk4 : 4 ∣ P.p ^ k - 1 := by
    have hmod : P.p ^ k % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; decide
    omega
  have hrec := odd_div_half_add_one_and_sub_one_phi3_reciprocity (P.p ^ k) q hpk_odd hpk5 hq_odd hq3
  have hσ_split : 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
    have h1 : (P.p - 1) * (2 * (P.s * P.v ^ 2)) = (P.p - 1) * (σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1)) := by
      have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      have hpow : P.p ^ (P.α + 1) = P.p ^ k * P.p ^ k := by rw [← pow_add, show k + k = P.α + 1 by omega]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hg2
      rw [show 2 * (P.s * P.v ^ 2) = 2 * P.s * P.v ^ 2 by ring, ← P.hsigma_p]
      have hge1 : 1 ≤ P.p ^ k := by omega
      have hge2 : 1 ≤ P.p ^ (P.α + 1) := by omega
      zify [hge1, hge2] at hg1 hg2 hpow ⊢
      have ha : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ P.α) : ℤ) = (P.p : ℤ) ^ (P.α + 1) - 1 := by
        have h1le : 1 ≤ P.p := by omega
        zify [h1le] at hg1; linarith
      have hb : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ (k - 1)) : ℤ) = (P.p : ℤ) ^ k - 1 := by
        have h1le : 1 ≤ P.p := by omega
        zify [h1le] at hg2; linarith
      have h1le : 1 ≤ P.p := by omega
      rw [Nat.cast_sub h1le, Nat.cast_one]
      calc ((P.p : ℤ) - 1) * (σ 1 (P.p ^ P.α) : ℤ)
          = (P.p : ℤ) ^ (P.α + 1) - 1 := ha
        _ = (P.p : ℤ) ^ k * (P.p : ℤ) ^ k - 1 := by exact_mod_cast (by rw [hpow] : (P.p ^ (P.α + 1) : ℤ) - 1 = (P.p ^ k * P.p ^ k : ℤ) - 1)
        _ = ((P.p : ℤ) ^ k - 1) * ((P.p : ℤ) ^ k + 1) := by ring
        _ = (((P.p : ℤ) - 1) * (σ 1 (P.p ^ (k - 1)) : ℤ)) * ((P.p : ℤ) ^ k + 1) := by rw [← hb]
        _ = ((P.p : ℤ) - 1) * ((σ 1 (P.p ^ (k - 1)) : ℤ) * ((P.p : ℤ) ^ k + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p - 1) h1
  have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := by obtain ⟨t, ht⟩ := hpk_odd; omega
  have hsv2_split : P.s * P.v ^ 2 = σ 1 (P.p ^ (k - 1)) * ((P.p ^ k + 1) / 2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    have hmul : σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) =
        σ 1 (P.p ^ (k - 1)) * (2 * ((P.p ^ k + 1) / 2)) := congrArg (σ 1 (P.p ^ (k - 1)) * ·) h2pk.symm
    linarith [hσ_split, hmul]
  have hσ_dvd_q4 : σ 1 (P.p ^ (k - 1)) ∣ (P.p ^ k - 1) / 4 := by
    have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1] at hg2
    have h4p : 4 ∣ P.p - 1 := by have := P.hp4; omega
    refine ⟨(P.p - 1) / 4, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    rw [Nat.mul_div_cancel' hpk4]
    have h4p_eq : 4 * ((P.p - 1) / 4) = P.p - 1 := Nat.mul_div_cancel' h4p
    have hmul : (P.p - 1) * σ 1 (P.p ^ (k - 1)) = 4 * ((P.p - 1) / 4) * σ 1 (P.p ^ (k - 1)) :=
      congrArg (· * σ 1 (P.p ^ (k - 1))) h4p_eq.symm
    linarith [show P.p ^ k - 1 = (P.p - 1) * σ 1 (P.p ^ (k - 1)) by omega, hmul]
  refine ⟨?_, hrec.1, fun hqA ↦ hrec.2 hpk4 (dvd_trans hqA hσ_dvd_q4), ?_⟩
  · intro hk3_dvd
    set r : ℕ := k / 3
    have h3r : 3 * r = k := Nat.mul_div_cancel' hk3_dvd
    have hr1 : 1 ≤ r := by omega
    have h2r_eq : (P.α + 1) / 3 = r * 2 := by omega
    rw [h2r_eq, pow_mul]
    set Q : ℕ := P.p ^ r
    have hQ5 : 5 ≤ Q := by
      calc 5 ≤ P.p := hp5
        _ = P.p ^ 1 := (pow_one P.p).symm
        _ ≤ P.p ^ r := Nat.pow_le_pow_right P.hp_prime.pos hr1
    have hQ3 : Q ^ 3 = P.p ^ k := by dsimp only [Q]; rw [← pow_mul, mul_comm, h3r]
    have hQ_odd : Odd Q := (P.hp_prime.odd_of_ne_two (by omega)).pow
    have h2Q1 : 2 * ((Q + 1) / 2) = Q + 1 := by obtain ⟨t, ht⟩ := hQ_odd; omega
    have hfac6 : P.s * P.v ^ 2 = σ 1 (P.p ^ (r - 1)) * ((Q + 1) / 2) * (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * (P.p - 1))
      have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (r - 1)
      have hr_s : r - 1 + 1 = r := by omega
      rw [hr_s] at hg2
      have hQ_le : Q ≤ Q ^ 2 := by nlinarith
      have h1p : 1 ≤ P.p := by omega
      have hpow6 : P.p ^ (P.α + 1) = Q ^ 6 := by
        dsimp only [Q]; rw [← pow_mul]; congr 1; omega
      have hlhs : 2 * (P.p - 1) * (P.s * P.v ^ 2) = P.p ^ (P.α + 1) - 1 := by
        have h1 : 2 * (P.p - 1) * (P.s * P.v ^ 2) = (P.p - 1) * σ 1 (P.p ^ P.α) := by
          rw [P.hsigma_p]; ring
        rw [h1]
        exact Nat.eq_sub_of_add_eq (by linarith [hg1])
      rw [hlhs, hpow6]
      have h1Q6 : 1 ≤ Q ^ 6 := pow_pos (by omega : 0 < Q) 6
      have hQ1Z : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ) = (Q : ℤ) - 1 := by
        have hg2Z : 1 + ((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ) = (Q : ℤ) := by
          dsimp only [Q]; zify [h1p] at hg2; exact hg2
        linarith
      have h2Q1Z : 2 * (((Q + 1) / 2 : ℕ) : ℤ) = (Q : ℤ) + 1 := by exact_mod_cast h2Q1
      zify [hQ_le, h1p, h1Q6]
      calc (Q : ℤ) ^ 6 - 1
          = ((Q : ℤ) - 1) * ((Q : ℤ) + 1) * ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) := by ring
        _ = (((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ)) * (2 * (((Q + 1) / 2 : ℕ) : ℤ)) *
              ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) := by rw [← hQ1Z, ← h2Q1Z]
        _ = 2 * ((P.p : ℤ) - 1) * ((σ 1 (P.p ^ (r - 1)) : ℤ) * (((Q + 1) / 2 : ℕ) : ℤ) *
              ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1)) := by ring
    have hq_sv2 : q ∣ P.s * P.v ^ 2 := by rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v
    rw [hfac6] at hq_sv2
    rcases hq.dvd_mul.mp hq_sv2 with h123 | h4
    · rcases hq.dvd_mul.mp h123 with h12 | h3
      · rcases hq.dvd_mul.mp h12 with h1 | h2
        · intro hQ2_dvd
          have hσ_lt : σ 1 (P.p ^ (r - 1)) < Q := by
            have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (r - 1)
            have hr_s : r - 1 + 1 = r := by omega
            rw [hr_s] at hg2
            have h4le : 4 ≤ P.p - 1 := by omega
            have hmul : 4 * σ 1 (P.p ^ (r - 1)) ≤ (P.p - 1) * σ 1 (P.p ^ (r - 1)) :=
              Nat.mul_le_mul_right _ h4le
            dsimp only [Q]; omega
          have hq_le : q ≤ Q - 1 := by
            have := Nat.le_of_dvd (by
              rw [sigma_one_prime_pow P.hp_prime]
              exact Finset.sum_pos (fun j _ ↦ pow_pos P.hp_prime.pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩) h1
            omega
          have hlt : q ^ 2 + q + 1 < Q ^ 2 := by
            have : q + 1 ≤ Q := by omega
            nlinarith
          have hle : Q ^ 2 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hQ2_dvd
          omega
        · intro hQ2_dvd
          have hq_le : q ≤ (Q + 1) / 2 := Nat.le_of_dvd (by omega) h2
          have hlt : q ^ 2 + q + 1 < Q ^ 2 := by nlinarith
          have hle : Q ^ 2 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hQ2_dvd
          omega
      · exact quadratic_cyclotomic_reciprocity_not_sq_dvd Q q (by omega) (Or.inl h3)
    · exact quadratic_cyclotomic_reciprocity_not_sq_dvd Q q (by omega) (Or.inr h4)
  · intro hpk1_dvd
    have hpk_dvd : P.p ^ k ∣ q ^ 2 + q + 1 := dvd_trans (pow_dvd_pow P.p (by omega)) hpk1_dvd
    have hq_sv2 : q ∣ P.s * P.v ^ 2 := by rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v
    rw [hsv2_split] at hq_sv2
    rcases hq.dvd_mul.mp hq_sv2 with hqA | hqB
    · have heq := (hrec.2 hpk4 (dvd_trans hqA hσ_dvd_q4)).mp hpk_dvd
      have hle : P.p ^ (k + 1) ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hpk1_dvd
      rw [heq, pow_succ] at hle
      have : P.p ^ k * 5 ≤ P.p ^ k * P.p := Nat.mul_le_mul_left _ hp5
      omega
    · exact hrec.1 hqB hpk_dvd

end Probe1
"""

PROBE_2 = r"""
module

public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockCEoThreeFourTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

namespace Probe2

private theorem radical_dvd_of_prime_dvd_p2 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ∣ M := by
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
  exact dvd_trans hdvd hself

private theorem rpow_one_add_inv_pow_p2 {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    (x ^ (1 + (1 : ℝ) / (N : ℝ))) ^ N = x ^ (N + 1) := by
  have hNne : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast (x ^ _) N, ← Real.rpow_mul hx]
  have hexp : (1 + (1 : ℝ) / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hexp, Real.rpow_natCast]

/-- Bloc 2 Thm 4 (core): Universal Euler ABC `(4v)^(N+1) < K(1/N)^N * p^(alpha + N + 2)` for ALL 5 <= alpha, N >= 1. -/
theorem alpha_ge_five_euler_abc_four_v_param
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (_hα5 : 5 ≤ P.α)
    (N : ℕ) (hN : 1 ≤ N) :
    (4 * (P.v : ℝ)) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hv_rpos : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) hε
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
    rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hb_pos : 0 < (P.p - 1) * (2 * P.s * P.v ^ 2) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  have habc := hbound 1 ((P.p - 1) * (2 * P.s * P.v ^ 2)) (P.p ^ (P.α + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1))
  have h4_dvd_p1 : 4 ∣ P.p - 1 := by have := P.hp4; omega
  have hR_le : 4 * P.v * R < P.p ^ (P.α + 2) := by
    set q4 : ℕ := (P.p - 1) / 4
    have hq4_eq : 4 * q4 = P.p - 1 := Nat.mul_div_cancel' h4_dvd_p1
    have hq4_pos : 0 < q4 := by omega
    have hMpos : 0 < 2 * q4 * P.s * P.v * P.p :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq4_pos) P.hs_pos) P.hv_pos) P.hp_prime.pos
    have hR_dvd : R ≤ 2 * q4 * P.s * P.v * P.p := by
      refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_p2 hMpos fun r hr hr_d ↦ ?_)
      rw [one_mul] at hr_d
      rcases hr.dvd_mul.mp hr_d with hrb | hrp
      · rcases hr.dvd_mul.mp hrb with hrp1 | hr2sv
        · rw [← hq4_eq] at hrp1
          rcases hr.dvd_mul.mp hrp1 with hr4 | hrq4
          · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 q4) P.s) P.v) P.p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq4 2) P.s) P.v) P.p
        · rcases hr.dvd_mul.mp hr2sv with hr2s | hrv2
          · rcases hr.dvd_mul.mp hr2s with hr2 | hrs
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 q4) P.s) P.v) P.p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs (2 * q4)) P.v) P.p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrv2) (2 * q4 * P.s)) P.p
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) _
    have hsub : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by omega
    calc
      4 * P.v * R ≤ 4 * P.v * (2 * q4 * P.s * P.v * P.p) := Nat.mul_le_mul_left _ hR_dvd
      _ = (4 * q4) * (2 * P.s * P.v ^ 2) * P.p := by ring
      _ = (P.p - 1) * (2 * P.s * P.v ^ 2) * P.p := by rw [hq4_eq]
      _ < P.p ^ (P.α + 1) * P.p := Nat.mul_lt_mul_of_pos_right hsub P.hp_prime.pos
      _ = P.p ^ (P.α + 2) := by rw [← pow_succ]
  have habcN : (P.p : ℝ) ^ (N * (P.α + 1)) < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
    have h1 : (P.p : ℝ) ^ (P.α + 1) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
      simpa only [Nat.cast_pow] using habc
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by omega : N ≠ 0)
    rw [← pow_mul, mul_comm (P.α + 1) N, mul_pow, rpow_one_add_inv_pow_p2 (Nat.cast_nonneg R) hN] at hpow
    exact hpow
  have h4vR : (4 * (P.v : ℝ) * (R : ℝ)) ^ (N + 1) < ((P.p : ℝ) ^ (P.α + 2)) ^ (N + 1) :=
    pow_lt_pow_left₀ (by exact_mod_cast hR_le) (by positivity) (by omega)
  have hcomb : (4 * (P.v : ℝ)) ^ (N + 1) * (P.p : ℝ) ^ (N * (P.α + 1)) <
      K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((P.α + 2) * (N + 1)) := by
    calc
      (4 * (P.v : ℝ)) ^ (N + 1) * (P.p : ℝ) ^ (N * (P.α + 1))
          < (4 * (P.v : ℝ)) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
            mul_lt_mul_of_pos_left habcN (by positivity)
      _ = K (1 / (N : ℝ)) ^ N * (4 * (P.v : ℝ) * (R : ℝ)) ^ (N + 1) := by rw [mul_pow]; ring
      _ < K (1 / (N : ℝ)) ^ N * ((P.p : ℝ) ^ (P.α + 2)) ^ (N + 1) :=
            mul_lt_mul_of_pos_left h4vR (by positivity)
      _ = K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((P.α + 2) * (N + 1)) := by rw [← pow_mul]
  have hR_split : K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((P.α + 2) * (N + 1)) =
      (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2)) * (P.p : ℝ) ^ (N * (P.α + 1)) := by
    rw [mul_assoc, ← pow_add]; congr 2; ring
  rw [hR_split] at hcomb
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

/-- Bloc 2 Thm 6 (core): Unified Reciprocity-ABC on `3 + X^2 = 4 * L * p^a` (ZERO extra factor 3!). -/
theorem reciprocity_ternary_abc_core
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {p a L X : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hL_pos : 0 < L) (hX_pos : 0 < X)
    (heq : 3 + X ^ 2 = 4 * L * p ^ a)
    (N : ℕ) (hN : 1 ≤ N) :
    (4 : ℝ) ^ (2 * N) * (p : ℝ) ^ (2 * N * a) <
      K (1 / (N : ℝ)) ^ (2 * N) * 144 ^ (N + 1) * (L : ℝ) ^ (N + 3) * (p : ℝ) ^ ((N + 1) * (a + 2)) := by
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) hε
  have hstep : ((4 * L * p ^ a : ℕ) : ℝ) <
      K (1 / (N : ℝ)) * ((6 * X * L * p : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
    by_cases h3X : 3 ∣ X
    · obtain ⟨W, hW⟩ := h3X
      have hW_pos : 0 < W := by omega
      have h3_dvd_rhs : 3 ∣ 4 * L * p ^ a := by
        rw [← heq, hW]; exact ⟨1 + 3 * W ^ 2, by ring⟩
      have h3_not_p : ¬ 3 ∣ p := fun h ↦ by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
        omega
      have h3_dvd_L : 3 ∣ L := by
        have hcop : Nat.Coprime 3 (4 * p ^ a) :=
          (by decide : Nat.Coprime 3 4).mul_right (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3_not_p).pow_right a)
        exact hcop.dvd_of_dvd_mul_left (by simpa [mul_comm, mul_left_comm, mul_assoc] using h3_dvd_rhs)
      obtain ⟨L', hL'⟩ := h3_dvd_L
      have hL'_pos : 0 < L' := by omega
      have heq' : 1 + 3 * W ^ 2 = 4 * L' * p ^ a := by
        have h3eq : 3 * (1 + 3 * W ^ 2) = 3 * (4 * L' * p ^ a) := by
          calc 3 * (1 + 3 * W ^ 2) = 3 + (3 * W) ^ 2 := by ring
            _ = 3 + X ^ 2 := by rw [← hW]
            _ = 4 * L * p ^ a := heq
            _ = 4 * (3 * L') * p ^ a := by rw [hL']
            _ = 3 * (4 * L' * p ^ a) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3eq
      have habc := hbound 1 (3 * W ^ 2) (4 * L' * p ^ a)
        Nat.zero_lt_one (by positivity) heq' (Nat.coprime_one_left _)
      set R' : ℕ := radical (1 * (3 * W ^ 2) * (4 * L' * p ^ a))
      have hMpos : 0 < 6 * W * L' * p := by positivity
      have hR'_le : R' ≤ 6 * W * L' * p := by
        refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_p2 hMpos fun r hr hr_d ↦ ?_)
        rw [one_mul] at hr_d
        rcases hr.dvd_mul.mp hr_d with hr3W | hr4Lp
        · rcases hr.dvd_mul.mp hr3W with hr3 | hrW2
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hr3 (by decide : 3 ∣ 6)) W) L') p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrW2) 6) L') p
        · rcases hr.dvd_mul.mp hr4Lp with hr4L | hrpa
          · rcases hr.dvd_mul.mp hr4L with hr4 | hrL'
            · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hr2 (by decide : 2 ∣ 6)) W) L') p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrL' (6 * W)) p
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrpa) _
      have h3R'_le : 3 * R' ≤ 6 * X * L * p := by
        have h1 : 3 * (6 * W * L' * p) = 2 * X * L * p := by rw [hW, hL']; ring
        nlinarith
      have h3_le : (3 : ℝ) ≤ (3 : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
        calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
          _ ≤ (3 : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hcast_eq : ((4 * L * p ^ a : ℕ) : ℝ) = 3 * ((4 * L' * p ^ a : ℕ) : ℝ) := by
        rw [hL']; push_cast; ring
      rw [hcast_eq]
      calc
        3 * ((4 * L' * p ^ a : ℕ) : ℝ)
            < 3 * (K (1 / (N : ℝ)) * (R' : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ))) :=
              mul_lt_mul_of_pos_left habc (by norm_num)
        _ = K (1 / (N : ℝ)) * ((3 : ℝ) * (R' : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ))) := by ring
        _ ≤ K (1 / (N : ℝ)) * ((3 : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) * (R' : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3_le (by positivity)) hK_pos.le
        _ = K (1 / (N : ℝ)) * ((3 * (R' : ℝ)) ^ (1 + (1 : ℝ) / (N : ℝ))) := by
              rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg R')]
        _ ≤ K (1 / (N : ℝ)) * ((6 * X * L * p : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hK_pos.le
              exact_mod_cast h3R'_le
    · have hcop : Nat.Coprime 3 (X ^ 2) :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3X).pow_right 2
      have habc := hbound 3 (X ^ 2) (4 * L * p ^ a)
        (by decide) (by positivity) heq hcop
      set R : ℕ := radical (3 * X ^ 2 * (4 * L * p ^ a))
      have hMpos : 0 < 6 * X * L * p := by positivity
      have hR_le : R ≤ 6 * X * L * p := by
        refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_p2 hMpos fun r hr hr_d ↦ ?_)
        rcases hr.dvd_mul.mp hr_d with hr3X | hr4Lp
        · rcases hr.dvd_mul.mp hr3X with hr3 | hrX2
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hr3 (by decide : 3 ∣ 6)) X) L) p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrX2) 6) L) p
        · rcases hr.dvd_mul.mp hr4Lp with hr4L | hrpa
          · rcases hr.dvd_mul.mp hr4L with hr4 | hrL
            · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hr2 (by decide : 2 ∣ 6)) X) L) p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrL (6 * X)) p
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrpa) _
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg R) (by exact_mod_cast hR_le) (by positivity)) hK_pos.le)
  have hpowN := pow_lt_pow_left₀ hstep (by positivity) (by omega : N ≠ 0)
  rw [mul_pow, rpow_one_add_inv_pow_p2 (by positivity) hN] at hpowN
  have hsq := pow_lt_pow_left₀ hpowN (by positivity) (by decide : 2 ≠ 0)
  have hX2_lt : (X : ℝ) ^ 2 < 4 * (L : ℝ) * (p : ℝ) ^ a := by
    have : X ^ 2 < 4 * L * p ^ a := by omega
    exact_mod_cast this
  have h6_sq : (((6 * X * L * p : ℕ) : ℝ) ^ (N + 1)) ^ 2 <
      (144 * (L : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ (N + 1) := by
    rw [← pow_mul, mul_comm (N + 1) 2, pow_mul]
    refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
    have hL1 : (((6 * X * L * p : ℕ) : ℝ)) ^ 2 = 36 * (X : ℝ) ^ 2 * (L : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
      push_cast; ring
    rw [hL1]
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hX2_lt (by norm_num : (0 : ℝ) < 36))
      (by positivity : (0 : ℝ) < (L : ℝ) ^ 2 * (p : ℝ) ^ 2)
    calc
      36 * (X : ℝ) ^ 2 * (L : ℝ) ^ 2 * (p : ℝ) ^ 2
          = 36 * (X : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (p : ℝ) ^ 2) := by ring
      _ < 36 * (4 * (L : ℝ) * (p : ℝ) ^ a) * ((L : ℝ) ^ 2 * (p : ℝ) ^ 2) := hmul
      _ = 144 * (L : ℝ) ^ 3 * (p : ℝ) ^ (a + 2) := by rw [pow_add]; ring
  have hcomb : (((4 * L * p ^ a : ℕ) : ℝ) ^ N) ^ 2 <
      (K (1 / (N : ℝ)) ^ N) ^ 2 * (144 * (L : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ (N + 1) := by
    rw [mul_pow] at hsq
    exact lt_trans hsq (mul_lt_mul_of_pos_left h6_sq (by positivity))
  have hL_rew : (((4 * L * p ^ a : ℕ) : ℝ) ^ N) ^ 2 =
      ((4 : ℝ) ^ (2 * N) * (p : ℝ) ^ (2 * N * a)) * (L : ℝ) ^ (2 * N) := by
    push_cast
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul]
    rw [show a * (N * 2) = 2 * N * a by ring, show N * 2 = 2 * N by ring]
    ring
  have hR_rew : (K (1 / (N : ℝ)) ^ N) ^ 2 * (144 * (L : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ (N + 1) =
      (K (1 / (N : ℝ)) ^ (2 * N) * 144 ^ (N + 1) * (L : ℝ) ^ (N + 3) * (p : ℝ) ^ ((N + 1) * (a + 2))) *
        (L : ℝ) ^ (2 * N) := by
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [show N * 2 = 2 * N by ring, show (a + 2) * (N + 1) = (N + 1) * (a + 2) by ring]
    have hLexp : (L : ℝ) ^ (3 * (N + 1)) = (L : ℝ) ^ (N + 3) * (L : ℝ) ^ (2 * N) := by
      rw [← pow_add]; congr 1; ring
    rw [hLexp]; ring
  rw [hL_rew, hR_rew] at hcomb
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

end Probe2
"""

ok1 = run_probe("PROBE_1_PURE_NAT_RECIPROCITY", PROBE_1)
ok2 = run_probe("PROBE_2_ABC_ENGINES", PROBE_2)
sys.exit(0 if (ok1 and ok2) else 1)
