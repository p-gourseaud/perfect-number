#!/usr/bin/env python3
"""
Sprint 15/16 — Track B (T9: LockCOmegaGeThreeDeep.lean)
Sondes Lean v4.37.0 (`lake env lean --stdin -DwarningAsError=true`) :
  1. Validation du header exact de `sprint_15_trackB_dag.md` §2 (0 cycle, 0 avertissement).
  2. Vérification des signatures exactes dans Mathlib/Strategy/Assumptions des théorèmes amont.
  3. Micro-benchmarks Lean (`cube_linear_le_lc3`, table cyclotomique des 6 triples `< 345`,
     `norm_num` / `Nat.pow_mod` de §2 et filtre `T8`).
"""

import subprocess
import sys
import time

HEADER = """module

public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.Proofs.Nielsen
public import Strategy.Proofs.AssemblyStatusV3
public import Strategy.Proofs.LockCOmegaTwoDeep
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma
"""


def run_lean_probe(name: str, code: str) -> tuple[int, float, str, str]:
    t0 = time.monotonic()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=code,
        text=True,
        capture_output=True,
    )
    dt = time.monotonic() - t0
    return proc.returncode, dt, proc.stdout, proc.stderr


def probe_1_header():
    print("=" * 84)
    print("PROBE 1 — Header d'imports exact (§2) avec -DwarningAsError=true")
    print("=" * 84)
    code = HEADER + "\npublic section\n#check Nat.Prime\nend\n"
    # Note: #check emits info (not warning), let's also test without #check for zero output
    rc_info, dt_info, out_info, err_info = run_lean_probe("header_check", code)
    code_clean = HEADER + "\npublic section\nprivate theorem _probe_header_ok : True := trivial\nend\n"
    rc_clean, dt_clean, out_clean, err_clean = run_lean_probe("header_clean", code_clean)
    print(f"[Header + #check] rc={rc_info}, time={dt_info:.2f}s")
    if err_info.strip():
        print("  stderr:", err_info.strip())
    print(f"[Header clean (no #check)] rc={rc_clean}, time={dt_clean:.2f}s")
    if out_clean.strip() or err_clean.strip():
        print("  stdout:", out_clean.strip())
        print("  stderr:", err_clean.strip())
    return rc_clean == 0


def probe_2_signatures():
    print("\n" + "=" * 84)
    print("PROBE 2 — Signatures exactes des théorèmes & lemmes amont")
    print("=" * 84)

    candidates = [
        ("nielsen_upper_bound", "@nielsen_upper_bound"),
        ("small_euler_power_unconditional_structure", "@small_euler_power_unconditional_structure"),
        ("m_ge_984555", "@m_ge_984555"),
        ("alpha_ge_five_euler_abc_continuous_s_family", "@alpha_ge_five_euler_abc_continuous_s_family"),
        ("alpha_ge_five_half_equations_abc_one_twentyfourth_bounds", "@alpha_ge_five_half_equations_abc_one_twentyfourth_bounds"),
        ("alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds", "@alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds"),
        ("alpha_one_generator_cofactor_abc_bounds", "@alpha_one_generator_cofactor_abc_bounds"),
        ("kuhnel_omega_ge_six", "@kuhnel_omega_ge_six"),
        ("omega_and_radical_eq_of_params", "@omega_and_radical_eq_of_params"),
        ("alpha_one_non_generator_part_spec", "@alpha_one_non_generator_part_spec"),
        ("fifteen_mul_radical_m_le", "@fifteen_mul_radical_m_le"),
        ("no_odd_perfect_brauer", "@no_odd_perfect_brauer"),
        ("alpha_one_euler_generator_cofactor_structure", "@alpha_one_euler_generator_cofactor_structure"),
        ("factorization_sigma_prime_pow_eq_of_mod_one", "@factorization_sigma_prime_pow_eq_of_mod_one"),
        ("no_sq_sigma_prime_pow_even_of_prime_ge_five", "@no_sq_sigma_prime_pow_even_of_prime_ge_five"),
        ("bounded_radical_index_odd_perfect_effective_bound", "@bounded_radical_index_odd_perfect_effective_bound"),
        ("effective_abc_of_nterm_abc", "@effective_abc_of_nterm_abc"),
        ("baker_explicit_abc_imp_effective_abc", "@baker_explicit_abc_imp_effective_abc"),
        ("one_add_pred_mul_sigma_one_prime_pow", "@one_add_pred_mul_sigma_one_prime_pow"),
        ("ZMod.pow_card_sub_one_eq_one", "@ZMod.pow_card_sub_one_eq_one"),
        ("Nat.le_log_of_pow_le", "@Nat.le_log_of_pow_le"),
        ("sigma_one_prime_pow", "@sigma_one_prime_pow"),
        ("sylvester_not_dvd_105", "@sylvester_not_dvd_105"),
        ("nonGeneratorPart", "@nonGeneratorPart"),
        ("eulerGeneratorCofactor", "@eulerGeneratorCofactor"),
        ("EffectiveABCConjectureStmt", "@EffectiveABCConjectureStmt"),
        ("GoalNoOddPerfectBelowStmt", "@GoalNoOddPerfectBelowStmt"),
        ("spoofValue", "@spoofValue"),
        ("descartesSpoof", "@descartesSpoof"),
    ]

    # Run all known-good checks in one Lean process to inspect exact types
    checks_block = "\n".join(f"#check {expr}" for _, expr in candidates)
    code_all = HEADER + "\n" + checks_block + "\n"
    rc, dt, out, err = run_lean_probe("sig_batch", code_all)
    print(f"[Batch 1 ({len(candidates)} symbols)] rc={rc}, time={dt:.2f}s")
    if err.strip():
        print("  stderr:\n" + err.strip())
    for line in out.splitlines():
        print(" ", line)

    # Specifically test the two questionable names from the prompt so we get exact pass/fail
    questionable = [
        ("LockCOmegaTwoDeep.factorization_sigma_prime_pow_eq_of_mod_one",
         "@LockCOmegaTwoDeep.factorization_sigma_prime_pow_eq_of_mod_one"),
        ("sigma_one_prime_pow_eq_geom_sum",
         "@sigma_one_prime_pow_eq_geom_sum"),
    ]
    print("\n[Test ciblé des 2 noms potentiellement décalés]")
    for label, expr in questionable:
        rc_q, dt_q, out_q, err_q = run_lean_probe(
            f"q_{label}", HEADER + f"\n#check {expr}\n"
        )
        status = "OK" if rc_q == 0 else "KO (introuvable)"
        msg = (out_q.strip() or err_q.strip()).splitlines()[0] if (out_q.strip() or err_q.strip()) else ""
        print(f"  - {label}: {status} ({dt_q:.2f}s) -> {msg}")

    return rc == 0


def probe_3_microbenchmarks():
    print("\n" + "=" * 84)
    print("PROBE 3 — Micro-benchmarks Lean (`cube_linear_le_lc3`, 6 triples < 345, norm_num/pow_mod)")
    print("=" * 84)

    # 3a. cube_linear_le_lc3
    code_cube = HEADER + """
private theorem cube_linear_le_lc3 {x₀ d : ℕ} (hx : 5 ≤ x₀) :
    (x₀ + 2 * d) ^ 3 ≤ x₀ ^ 3 * 3 ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : (x₀ + 2 * (k + 1)) ^ 3 ≤ 3 * (x₀ + 2 * k) ^ 3 := by
      have h1 : 5 ≤ x₀ + 2 * k := by omega
      nlinarith [sq_nonneg (x₀ + 2 * k)]
    calc
      (x₀ + 2 * (k + 1)) ^ 3 ≤ 3 * (x₀ + 2 * k) ^ 3 := hstep
      _ ≤ 3 * (x₀ ^ 3 * 3 ^ k) := Nat.mul_le_mul_left 3 ih
      _ = x₀ ^ 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
"""
    rc_c, dt_c, out_c, err_c = run_lean_probe("cube_linear_le_lc3", code_cube)
    print(f"[3a cube_linear_le_lc3] rc={rc_c}, time={dt_c:.2f}s")
    if err_c.strip():
        print("  stderr:", err_c.strip())

    # 3b. Cyclotomic elimination table of the 6 triples < 345 + exhaustive < 345 check
    code_triples = HEADER + """
private theorem triples_lt_345_check :
    -- Les 6 triples impairs sans facteur 105 de produit < 345 :
    -- {3,5,11}, {3,5,13}, {3,7,11}, {3,5,17}, {3,7,13}, {3,5,19}
    (3 * 5 * 11 = 165 ∧ 3 * 5 * 13 = 195 ∧ 3 * 7 * 11 = 231 ∧
     3 * 5 * 17 = 255 ∧ 3 * 7 * 13 = 273 ∧ 3 * 5 * 19 = 285 ∧
     3 * 5 * 23 = 345 ∧ 3 * 7 * 17 = 357 ∧ 3 * 11 * 13 = 429) ∧
    -- Vérification des factorisations cyclotomiques critiques sur les 6 triples
    (σ 1 (3 ^ 2) = 13 ∧ σ 1 (3 ^ 4) = 11 ^ 2 ∧
     σ 1 (5 ^ 2) = 31 ∧ σ 1 (5 ^ 4) = 11 * 71 ∧
     σ 1 (7 ^ 2) = 3 * 19 ∧ σ 1 (7 ^ 4) = 2801 ∧
     σ 1 (11 ^ 2) = 7 * 19 ∧ σ 1 (13 ^ 2) = 3 * 61 ∧
     σ 1 (17 ^ 2) = 307 ∧ σ 1 (19 ^ 2) = 3 * 127) := by
  refine ⟨by norm_num, ?_⟩
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3),
      sigma_one_prime_pow (by norm_num : Nat.Prime 3),
      sigma_one_prime_pow (by norm_num : Nat.Prime 5),
      sigma_one_prime_pow (by norm_num : Nat.Prime 5),
      sigma_one_prime_pow (by norm_num : Nat.Prime 7),
      sigma_one_prime_pow (by norm_num : Nat.Prime 7),
      sigma_one_prime_pow (by norm_num : Nat.Prime 11),
      sigma_one_prime_pow (by norm_num : Nat.Prime 13),
      sigma_one_prime_pow (by norm_num : Nat.Prime 17),
      sigma_one_prime_pow (by norm_num : Nat.Prime 19)]
  norm_num [Finset.sum_range_succ]
"""
    rc_t, dt_t, out_t, err_t = run_lean_probe("triples_lt_345", code_triples)
    print(f"[3b table cyclotomique 6 triples < 345] rc={rc_t}, time={dt_t:.2f}s")
    if err_t.strip():
        print("  stderr:", err_t.strip())

    # 3c. norm_num / Nat.pow_mod checks from §2 & T8
    code_nums = HEADER + """
private theorem pow_mod_49_11 : (7 ^ 2 : ℕ) ∣ σ 1 (11 ^ 20) := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 11) 20
  have hmod : 11 ^ 21 % 49 = 1 := by
    have hpow : 11 ^ 21 = (11 ^ 3) ^ 7 := by ring
    rw [hpow, Nat.pow_mod]
    norm_num
  have hdvd49 : 49 ∣ 10 * σ 1 (11 ^ 20) := by
    have hsub : 11 ^ 21 - 1 = 10 * σ 1 (11 ^ 20) := by omega
    rw [← hsub]
    omega
  have hcop : Nat.Coprime 49 10 := by norm_num
  simpa using hcop.dvd_of_dvd_mul_left hdvd49

private theorem pow_mod_49_37 : (7 ^ 2 : ℕ) ∣ σ 1 (37 ^ 20) := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 37) 20
  have hmod : 37 ^ 21 % 49 = 1 := by
    have hpow : 37 ^ 21 = (37 ^ 3) ^ 7 := by ring
    rw [hpow, Nat.pow_mod]
    norm_num
  have hdvd49 : 49 ∣ 36 * σ 1 (37 ^ 20) := by
    have hsub : 37 ^ 21 - 1 = 36 * σ 1 (37 ^ 20) := by omega
    rw [← hsub]
    omega
  have hcop : Nat.Coprime 49 36 := by norm_num
  simpa using hcop.dvd_of_dvd_mul_left hdvd49

private theorem section2_norm_num_bench :
    (3315 ^ 2 + 2 = 10989227 ∧ 3317 ^ 2 = 11002489 ∧
     9945 ^ 2 + 2 = 98903027 ∧ 49725 ^ 2 + 2 = 2472575627 ∧
     16105 = 5 * 3221 ∧
     (spoofValue descartesSpoof).natAbs = 198585576189 ∧
     ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
     7 ^ 21 ≤ 9 ^ 21 ∧ 9 ^ 8 ≤ 9 ^ 21) ∧
    (Nat.Prime 13 ∧ Nat.Prime 61 ∧ 13 % 12 = 1 ∧ 61 % 12 = 1 ∧ σ 1 (13 ^ 2) = 3 * 61) ∧
    (Nat.Prime 11 ∧ Nat.Prime 3221 ∧ 11 % 5 = 1 ∧ 3221 % 20 = 1 ∧ σ 1 (11 ^ 4) = 5 * 3221) ∧
    (Nat.Prime 53 ∧ Nat.Prime 409 ∧ 53 % 7 = 4 ∧ 409 % 4 = 1 ∧ σ 1 (53 ^ 2) = 7 * 409) ∧
    (Nat.Prime 757 ∧ 3 % 13 = 3 ∧ σ 1 (3 ^ 8) = 13 * 757) ∧
    3 ^ 3 * 3 ^ 1 < (3 + 2 * 1) ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num,
      Nat.pow_le_pow_left (by norm_num) 21, Nat.pow_le_pow_right (by norm_num) (by norm_num)⟩
    · unfold descartesSpoof spoofValue; norm_num
    · intro hp
      have h : 19 ∣ 22021 := ⟨1159, by norm_num⟩
      rcases hp.dvd_iff_eq (by norm_num) |>.mp h with h19
      norm_num at h19
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]; norm_num [Finset.sum_range_succ]
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; norm_num [Finset.sum_range_succ]
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 53)]; norm_num [Finset.sum_range_succ]
  · refine ⟨by norm_num, by norm_num, ?_⟩
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]; norm_num [Finset.sum_range_succ]
"""
    rc_n, dt_n, out_n, err_n = run_lean_probe("norm_num_pow_mod", code_nums)
    print(f"[3c norm_num / Nat.pow_mod / T8 (§2)] rc={rc_n}, time={dt_n:.2f}s")
    if err_n.strip():
        print("  stderr:", err_n.strip())

    return rc_c == 0 and rc_t == 0 and rc_n == 0


def main():
    t_start = time.monotonic()
    ok1 = probe_1_header()
    ok2 = probe_2_signatures()
    ok3 = probe_3_microbenchmarks()
    total = time.monotonic() - t_start
    print("\n" + "=" * 84)
    print(f"RÉSUMÉ SONDES LEAN (total {total:.2f}s) : header={ok1}, sigs_batch={ok2}, bench={ok3}")
    print("=" * 84)
    if not (ok1 and ok2 and ok3):
        sys.exit(1)


if __name__ == "__main__":
    main()
