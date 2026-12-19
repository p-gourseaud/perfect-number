#!/usr/bin/env python3
"""
Sprint 50 (Cycle 76) — Track B Read-Only Lean 4 Probe 2 (Fixed T29a 5/5 ABC Engines, 0 warnings)
via `lake env lean -DwarningAsError=true --stdin`.

Fixes the 3 unused `mul_left_comm` warnings from Sprint 49's `sprint_49_trackB_lean_probe_t29a_abc.py`
and verifies all 5 T29a ABC engines pass `-DwarningAsError=true` with pure axioms:
  1. `sector2_phi3_prime_pow_n24_abc`
  2. `sector2_e3_threshold_n96_abc`
  3. `sector2_e0_four_caseA_branchA1_n96_abc`
  4. `sector2_v1_eb_ge_two_e0_four_caseB_k1_n96_abc`
  5. `sector2_v1_eb_ge_two_e0_four_caseA_branchA3_n96_abc`

STRICT ISOLATION: Zero `.lean` files modified, zero `lake build` invoked.
"""

import pathlib
import subprocess
import sys
import time

src = pathlib.Path(__file__).with_name("sprint_49_trackB_lean_probe_t29a_abc.py").read_text(encoding="utf-8")
start = src.index('LEAN_CODE = r"""\n') + len('LEAN_CODE = r"""\n')
end = src.index('\n"""\n\nt0 = time.monotonic()')
lean_code = src[start:end]

# Remove the 3 unused `mul_left_comm` arguments flagged by Lean v4.37.0 linter:
lean_code = lean_code.replace(
    "        rw [hadd]; simp only [mul_assoc, mul_left_comm, mul_comm]",
    "        rw [hadd]; simp only [mul_assoc, mul_comm]"
)
lean_code = lean_code.replace(
    "      have hspR : (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ 13179 = M₉₆ ^ 5422 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13179) := by\n        simp only [mul_assoc, mul_left_comm, mul_comm]",
    "      have hspR : (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ 13179 = M₉₆ ^ 5422 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ 13179) := by\n        simp only [mul_assoc, mul_comm]"
)
lean_code = lean_code.replace(
    "      have hspR : (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) =\n          M₉₆ ^ 5422 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8))) := by\n        simp only [mul_assoc, mul_left_comm, mul_comm]",
    "      have hspR : (2 : ℝ) ^ 4608 * M₉₆ ^ 5422 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8)) =\n          M₉₆ ^ 5422 * ((2 : ℝ) ^ 4608 * (q₀ : ℝ) ^ (100 + 1189 * (u + 8))) := by\n        simp only [mul_assoc, mul_comm]"
)

t0 = time.monotonic()
proc = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=lean_code,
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
