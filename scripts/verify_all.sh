#!/usr/bin/env bash
set -euo pipefail

# ==============================================================================
# One-Command Full Verification Suite for `perfect-number` (Lean v4.37.0)
# ==============================================================================
# Verifies:
#   1. Full Lake compilation (`lake build`)
#   2. Strict warning-free compilation (`-DwarningAsError=true`) on entry points
#   3. Code-only forbidden-primitive audit (strictly 2 open-conjecture `sorry`s;
#      zero `axiom`, `admit`, `unsafe`, `native_decide`)
#   4. `#print axioms` purity on Euclid-Euler, EvenPerfect/radical corollaries
#      & all 12 `AssemblyStatus` master theorems
#   5. Shell script syntax checks (`bash -n scripts/*.sh`)
# ==============================================================================

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

echo "========================================================================"
echo "[1/5] Running full lake build..."
echo "========================================================================"
lake build

echo ""
echo "========================================================================"
echo "[2/5] Checking -DwarningAsError=true on core entry points..."
echo "========================================================================"
lake env lean -DwarningAsError=true PerfectNumber/Basic.lean
lake env lean -DwarningAsError=true assumptions/Assumptions.lean
lake env lean -DwarningAsError=true strategy/Strategy.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeEightThirteenths.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeOchemCore.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeSubThreeFifthsOuter.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeInnerC1.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeInnerC2.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeOchemMaster.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeC2BAnnihilation.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeSub73Resultants.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeInnerC1Sub73.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeInnerC2ASub73.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeInnerC2CSub73Core.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeInnerC2CSub73Tight.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeWorldRecord55_92.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeAllPerfect55_92.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeWorldRecord49_82.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalHalfWallUnconditionalRegimes.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeNotThreeDvdNineSixteenths.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeH1Phi5Resultants.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalRegimeH1ClassicABC.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/RadicalWallHalfJointRadical.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/AssemblyStatus.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/BigOmegaLinearBounds.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/MinFacMod210.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/TopPrimesEngine.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/TopTwoPrimes.lean
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/TopThreePrimes.lean
echo "[OK] Strict warning-free check passed."

echo ""
echo "========================================================================"
echo "[3/5] Auditing forbidden primitives outside comments..."
echo "========================================================================"
python3 - <<'PY'
import pathlib, re, sys

allowed_sorry = {
    pathlib.Path("PerfectNumber/OddPerfect.lean"),
    pathlib.Path("PerfectNumber/EvenPerfect.lean"),
}
forb_re = re.compile(r"\b(sorry|axiom|admit|unsafe|native_decide)\b")

def strip_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        ch = src[i]
        if depth == 0 and ch == '"':
            out.append(ch); i += 1
            while i < n:
                c = src[i]
                out.append(c); i += 1
                if c == '\\' and i < n:
                    out.append(src[i]); i += 1
                elif c == '"':
                    break
        elif depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i+2] == "/-":
            depth += 1; i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1; i += 2
        else:
            if depth == 0:
                out.append(ch)
            i += 1
    return "".join(out)

errors = []
sorry_files = []
file_count = 0
for root in ["PerfectNumber.lean", "PerfectNumber", "assumptions", "strategy"]:
    p = pathlib.Path(root)
    files = [p] if p.is_file() else sorted(p.rglob("*.lean"))
    for f in files:
        file_count += 1
        code = strip_comments(f.read_text(encoding="utf-8"))
        for m in forb_re.finditer(code):
            tok = m.group(1)
            if tok == "sorry" and f in allowed_sorry:
                sorry_files.append(str(f))
            else:
                errors.append(f"{f}: forbidden primitive '{tok}' outside comments")

if errors:
    for e in errors:
        print(f"[ERROR] {e}", file=sys.stderr)
    sys.exit(1)

print(f"[OK] Checked {file_count} core .lean files: 0 forbidden primitives, {len(sorry_files)} open-conjecture sorry(s) ({', '.join(sorry_files)}).")
PY

echo ""
echo "========================================================================"
echo "[4/5] Verifying #print axioms purity on 101 key & master declarations..."
echo "========================================================================"
AXIOM_OUT="$(lake env lean --stdin <<'EOF' 2>&1
import PerfectNumber
import Assumptions
import Strategy
#print axioms PerfectNumber.euclid_euler
#print axioms PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes
#print axioms PerfectNumber.even_perfect_is_triangular
#print axioms PerfectNumber.even_perfect_mod_ten
#print axioms PerfectNumber.even_perfect_mod_nine
#print axioms PerfectNumber.even_perfect_sum_odd_cubes
#print axioms PerfectNumber.perfect_not_square
#print axioms PerfectNumber.sum_inv_divisors_eq_two
#print axioms Strategy.Proofs.luca_pomerance_perfect_radical_bound
#print axioms Strategy.Proofs.klurman_perfect_radical_bound
#print axioms Strategy.Proofs.odd_perfect_radical_pow_thirteen_lt_pow_eight
#print axioms Strategy.Proofs.odd_perfect_radical_pow_thirteen_tight
#print axioms Strategy.Proofs.odd_perfect_radical_pow_eight_upgraded
#print axioms Strategy.Proofs.odd_perfect_radical_pow_eight_of_ochem_rao
#print axioms Strategy.Proofs.odd_perfect_radical_pow_eight_of_ochem_rao_elementary
#print axioms Strategy.Proofs.eight_thirteenths_lp_certificates
#print axioms Strategy.Proofs.descartesSpoof_eight_thirteenths_filter
#print axioms Strategy.Proofs.odd_perfect_radical_eight_thirteenths_master
#print axioms Strategy.Proofs.odd_perfect_radical_pow_eighteen_lt_pow_eleven
#print axioms Strategy.Proofs.odd_perfect_radical_pow_eighteen_tight
#print axioms Strategy.Proofs.odd_perfect_radical_pow_thirteen_ochem_blast
#print axioms Strategy.Proofs.odd_perfect_radical_pow_eight_ochem_blast
#print axioms Strategy.Proofs.odd_perfect_radical_of_ochem_rao_1500_only
#print axioms Strategy.Proofs.odd_perfect_radical_of_ochem_rao_2012_2014
#print axioms Strategy.Proofs.odd_perfect_radical_of_ochem_rao_updated
#print axioms Strategy.Proofs.descartesSpoof_eleven_eighteenths_filter
#print axioms Strategy.Proofs.odd_perfect_radical_ochem_blast_master
#print axioms Strategy.Proofs.c2_B_annihilation_exfalso
#print axioms Strategy.Proofs.odd_perfect_case_C1_ndvd_h_sub_55_92
#print axioms Strategy.Proofs.odd_perfect_case_C2_A_sub_55_92
#print axioms Strategy.Proofs.odd_perfect_case_C2_C_sub_55_92
#print axioms Strategy.Proofs.odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive
#print axioms Strategy.Proofs.odd_perfect_radical_beats_taylor_unconditionally
#print axioms Strategy.Proofs.odd_perfect_radical_of_ochem_rao_1500_world_record
#print axioms Strategy.Proofs.odd_perfect_radical_of_ochem_rao_2000_world_record
#print axioms Strategy.Proofs.odd_perfect_radical_of_ochem_rao_2200_world_record
#print axioms Strategy.Proofs.descartesSpoof_fiftyfive_ninetyseconds_filter
#print axioms Strategy.Proofs.odd_perfect_radical_world_record_55_92_master
#print axioms Strategy.Proofs.odd_perfect_bigOmega_ge_51_19
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_bigOmega_ge_78_29
#print axioms Strategy.Proofs.descartesSpoof_violates_51_19
#print axioms Strategy.Proofs.minFac_mod210_bound_tight
#print axioms Strategy.Proofs.odd_perfect_top_two_primes_prod_lt
#print axioms Strategy.Proofs.odd_perfect_top_two_primes_prod_lt_15_31
#print axioms Strategy.Proofs.odd_perfect_sqfree_gen_largest_prime_lt
#print axioms Strategy.Proofs.descartesSpoof_top_two_primes_filter
#print axioms Strategy.Proofs.odd_perfect_top_three_primes_prod_lt
#print axioms Strategy.Proofs.odd_perfect_top_three_primes_prod_lt_7_12
#print axioms Strategy.Proofs.odd_perfect_unconditional_master_summary
#print axioms Strategy.Proofs.odd_perfect_lt_bound_of_effective_abc_and_locks
#print axioms Strategy.Proofs.no_odd_perfect_of_effective_abc_and_locks
#print axioms Strategy.Proofs.no_odd_perfect_of_nterm_abc_and_locks
#print axioms Strategy.Proofs.odd_perfect_bounded_and_finite_of_baker_abc_and_locks
#print axioms Strategy.Proofs.odd_perfect_bounded_of_joint_radical_and_five_locks
#print axioms Strategy.Proofs.global_captured_odd_perfect_finite_of_abc
#print axioms Strategy.Proofs.descartesSpoof_assembly_status_filter
#print axioms Strategy.Proofs.odd_perfect_radical_pow_eightytwo_lt_pow_fortynine
#print axioms Strategy.Proofs.perfect_radical_pow_eightytwo_lt_pow_fortynine_of_gt_8128
#print axioms Strategy.Proofs.perfect_radical_pow_eightytwo_lt_two_pow_86_mul_pow_fortynine
#print axioms Strategy.Proofs.odd_perfect_radical_49_82_beats_55_92_and_taylor
#print axioms Strategy.Proofs.descartesSpoof_fortynine_eightyseconds_filter
#print axioms Strategy.Proofs.perfect_radical_49_82_sharpness_witnesses
#print axioms Strategy.Proofs.perfect_radical_pow_ninetytwo_lt_pow_fiftyfive_of_gt_8128
#print axioms Strategy.Proofs.perfect_radical_pow_ninetytwo_lt_two_pow_96_mul_pow_fiftyfive
#print axioms Strategy.Proofs.perfect_radical_55_92_sharpness_witnesses
#print axioms Strategy.Proofs.odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp
#print axioms Strategy.Proofs.odd_perfect_radical_sq_of_euler_gen_exp_four
#print axioms Strategy.Proofs.odd_perfect_radical_sq_lt_self_of_e2_f_ge_two
#print axioms Strategy.Proofs.odd_perfect_radical_sq_lt_self_of_non_dominant_sqfree_part
#print axioms Strategy.Proofs.odd_perfect_radical_sq_lt_self_of_high_omega
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_radical_sq_lt_self_of_high_omega
#print axioms Strategy.Proofs.odd_perfect_tier_C_product_pinch
#print axioms Strategy.Proofs.no_odd_perfect_euler_prime_eq_phi3_and_two_sq_sub_one
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_euler_prime_lt_two_mul_K_pow_four
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_radical_pow_twelve_lt_24_mul_pow_seven
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_radical_pow_100_lt_const_mul_pow_57
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_large
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_ochem_rao_stmt
#print axioms Strategy.Proofs.descartesSpoof_three_dvd
#print axioms Strategy.Proofs.phi5_resultant_bound_mod_r
#print axioms Strategy.Proofs.phi5_resultant_bound_mod_r_sq_unified
#print axioms Strategy.Proofs.odd_perfect_H1_e2_fq_eq_two_tier_C
#print axioms Strategy.Proofs.odd_perfect_branch_H1_f_ge_one_radical_pow_20_lt_pow_11
#print axioms Strategy.Proofs.odd_perfect_branch_H1_radical_pow_26_lt_pow_15
#print axioms Strategy.Proofs.odd_perfect_branch_H1_radical_pow_26_lt_const_mul_pow_15
#print axioms Strategy.Proofs.odd_perfect_branch_H1_radical_sq_lt_three_mul_of_sq_dvd_h
#print axioms Strategy.Proofs.odd_perfect_branch_H1_radical_of_exact_dvd_h
#print axioms Strategy.Proofs.odd_perfect_branch_H1_e_ge_three_of_abc
#print axioms Strategy.Proofs.odd_perfect_branch_H1_e_eq_three_of_abc
#print axioms Strategy.Proofs.odd_perfect_branch_H1_e_eq_four_of_abc
#print axioms Strategy.Proofs.odd_perfect_branch_H1_e_eq_five_of_abc
#print axioms Strategy.Proofs.master_layered_joint_radical_lt
#print axioms Strategy.Proofs.odd_perfect_radical_depth_L_of_joint_radical_witness
#print axioms Strategy.Proofs.odd_perfect_radical_four_sevenths_of_joint_radical
#print axioms Strategy.Proofs.odd_perfect_radical_six_elevenths_of_joint_radical
#print axioms Strategy.Proofs.odd_perfect_radical_tier_B_of_joint_radical
#print axioms Strategy.Proofs.odd_perfect_index_largest_prime_subpoly_of_joint_radical
#print axioms Strategy.Proofs.odd_perfect_superpoly_of_rad_ge_sqrt_and_P1_gt_p
#print axioms Strategy.Proofs.descartesSpoof_radical_wall_half_anti_spoof
#print axioms Strategy.Proofs.odd_perfect_radical_wall_half_wave2_master
EOF
)"
echo "$AXIOM_OUT"
python3 - "$AXIOM_OUT" <<'PY'
import re, sys
text = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S)
if len(matches) != 101:
    print(f"[ERROR] Expected 101 #print axioms declarations, found {len(matches)}", file=sys.stderr)
    sys.exit(1)
for decl, raw in matches:
    axioms = [a.strip() for a in raw.split(",") if a.strip()]
    bad = [a for a in axioms if a not in allowed]
    if bad:
        print(f"[ERROR] Non-standard axiom(s) on {decl}: {bad}", file=sys.stderr)
        sys.exit(1)
print(f"[OK] All {len(matches)} verified declarations depend strictly on [propext, Classical.choice, Quot.sound].")
PY

echo ""
echo "========================================================================"
echo "[5/5] Checking shell scripts syntax..."
echo "========================================================================"
bash -n scripts/verify_all.sh scripts/verify_external_proofs.sh scripts/run_autonomous_teamwork.sh
echo "[OK] All shell scripts pass bash -n."

echo ""
echo "========================================================================"
echo "[SUCCESS] Full verification suite passed cleanly."
echo "========================================================================"
