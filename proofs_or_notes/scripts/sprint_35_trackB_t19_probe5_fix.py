#!/usr/bin/env python3
"""
Sprint 35 Track B — Validation lecture seule des 4 micro-correctifs de PROBE_5 (`T19`)
sans modifier aucun fichier de Sprint 34 ni aucun `.lean`.
"""
from __future__ import annotations
import pathlib
import subprocess
import sys
import time

src = pathlib.Path("proofs_or_notes/scripts/sprint_34_trackB_lean_probe_5.py").read_text()
start = src.index('PROBE_5 = r"""') + len('PROBE_5 = r"""')
end = src.index('"""\n\nt0 = time.time()')
code = src[start:end]

replacements = [
    (
        "{n a : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)",
        "{n a : ℕ} (P : OddPerfectParams n) (_hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)",
    ),
    (
        """    · have ha4 : 4 ≤ a := by omega
      have hmul : 2 * 3 * (73 * e - 26) ≤ 2 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have ha5 : 5 ≤ a := by omega
      have hmul : 2 * 4 * (73 * e - 26) ≤ 2 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (by omega)
      omega""",
        """    · have ha4 : 4 ≤ a := by omega
      have hmul : 2 * 3 * (73 * e - 26) ≤ 2 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [h9]; omega
    · have ha5 : 5 ≤ a := by omega
      have hmul : 2 * 4 * (73 * e - 26) ≤ 2 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [h13]; omega""",
    ),
    (
        """    have hsplit : (P.p : ℝ) ^ (3 * e * P.α) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 26) * 2) ≤
        (P.p : ℝ) ^ ((a - 1) * (73 * e - 26) * 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r (by omega)""",
        """    have hsplit : (P.p : ℝ) ^ (3 * e * P.α) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 26) * 2) ≤
        (P.p : ℝ) ^ ((a - 1) * (73 * e - 26) * 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r (by linarith [hexp])""",
    ),
    (
        """    have h3 := pow_lt_pow_left₀ hpa_lt (by positivity) (by decide : 3 ≠ 0)
    rw [← pow_mul] at h3
    exact lt_trans hn_lt h3""",
        """    have h3 := pow_lt_pow_left₀ hpa_lt (by positivity) (by decide : 3 ≠ 0)
    conv_rhs at h3 => rw [← pow_mul]
    exact lt_trans hn_lt h3""",
    ),
    (
        """  have h3 := pow_lt_pow_left₀ hpa (by positivity) (by decide : 3 ≠ 0)
  rw [← pow_mul] at h3
  exact lt_trans hn_lt h3""",
        """  have h3 := pow_lt_pow_left₀ hpa (by positivity) (by decide : 3 ≠ 0)
  conv_rhs at h3 => rw [← pow_mul]
  exact lt_trans hn_lt h3""",
    ),
    (
        """  have hf := descartesSpoof_assembly_status_v7_filter
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by norm_num, by norm_num, by decide⟩⟩""",
        """  have hf := descartesSpoof_assembly_status_v7_filter
  refine ⟨hf.1.1.1, hf.1.1.2.1, hf.1.1.2.2.1, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, hf.1.2.1⟩""",
    ),
]
for old, new in replacements:
    assert old in code, f"Pattern not found: {old[:60]}"
    code = code.replace(old, new, 1)

t0 = time.time()
proc = subprocess.run(
    ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
    input=code,
    text=True,
    capture_output=True,
    timeout=240,
)
dt = time.time() - t0
ok = proc.returncode == 0
print(f"[PROBE_5_FIXED] exit={proc.returncode} ({dt:.2f}s) {'PASS' if ok else 'FAIL'}")
if not ok:
    print(proc.stdout[-3000:])
    print(proc.stderr[-3000:])
sys.exit(0 if ok else 1)
