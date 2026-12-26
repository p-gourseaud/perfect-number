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
#   4. `#print axioms` purity on Euclid-Euler, EvenPerfect/radical corollaries,
#      all 12 `AssemblyStatus` master theorems, all 3 `RoadmapMasterSynthesis` master theorems,
#      all 3 `GrandAttackSynthesis` master theorems (Parts L, M & N), and all 4
#      `SolsticeAttackSynthesis` master theorems (Crown Jewel + Parts O, P & Q)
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
echo "[2/5] Checking -DwarningAsError=true on 198 core, roadmap, grand-attack, solstice, dawn, even-perfect, team-campaign, marathon, categorical-bridges, wall1-conditional & overnight-breakthrough modules..."
echo "========================================================================"
STRICT_FILES=(
  PerfectNumber/Basic.lean
  assumptions/Assumptions.lean
  strategy/Strategy.lean
  strategy/Strategy/Proofs/RadicalRegimeEightThirteenths.lean
  strategy/Strategy/Proofs/RadicalRegimeOchemCore.lean
  strategy/Strategy/Proofs/RadicalRegimeSubThreeFifthsOuter.lean
  strategy/Strategy/Proofs/RadicalRegimeInnerC1.lean
  strategy/Strategy/Proofs/RadicalRegimeInnerC2.lean
  strategy/Strategy/Proofs/RadicalRegimeOchemMaster.lean
  strategy/Strategy/Proofs/RadicalRegimeC2BAnnihilation.lean
  strategy/Strategy/Proofs/RadicalRegimeSub73Resultants.lean
  strategy/Strategy/Proofs/RadicalRegimeInnerC1Sub73.lean
  strategy/Strategy/Proofs/RadicalRegimeInnerC2ASub73.lean
  strategy/Strategy/Proofs/RadicalRegimeInnerC2CSub73CoreBase.lean
  strategy/Strategy/Proofs/RadicalRegimeInnerC2CSub73Core.lean
  strategy/Strategy/Proofs/RadicalRegimeInnerC2CSub73Tight.lean
  strategy/Strategy/Proofs/RadicalRegimeWorldRecord55_92.lean
  strategy/Strategy/Proofs/RadicalRegimeAllPerfect55_92.lean
  strategy/Strategy/Proofs/RadicalRegimeWorldRecord49_82.lean
  strategy/Strategy/Proofs/RadicalHalfWallUnconditionalRegimes.lean
  strategy/Strategy/Proofs/RadicalRegimeNotThreeDvdNineSixteenths.lean
  strategy/Strategy/Proofs/RadicalRegimeH1Phi5Resultants.lean
  strategy/Strategy/Proofs/RadicalRegimeH1ClassicABC.lean
  strategy/Strategy/Proofs/RadicalWallHalfJointRadical.lean
  strategy/Strategy/Proofs/AssemblyStatus.lean
  strategy/Strategy/Proofs/BigOmegaLinearBounds.lean
  strategy/Strategy/Proofs/MinFacMod210.lean
  strategy/Strategy/Proofs/TopPrimesEngine.lean
  strategy/Strategy/Proofs/TopTwoPrimes.lean
  strategy/Strategy/Proofs/TopThreePrimes.lean
  strategy/Strategy/Proofs/LogScaleBounds.lean
  strategy/Strategy/Proofs/LinearForms2Log/AlgHeight.lean
  strategy/Strategy/Proofs/LinearForms2Log/GaussValuation.lean
  strategy/Strategy/Proofs/LinearForms2Log/ZeroEstimate.lean
  strategy/Strategy/Proofs/LinearForms2Log/TwistedLattice.lean
  strategy/Strategy/Proofs/LinearForms2Log/OPNApplications.lean
  strategy/Strategy/Proofs/LinearForms2Log/ComplexTwoLog.lean
  strategy/Strategy/Proofs/DrisGlobalValuationInvariant.lean
  strategy/Strategy/Proofs/LinearForms2Log/Pell7AndDrisApplications.lean
  strategy/Strategy/Proofs/LinearForms2Log/Pell7SkolemSieve.lean
  strategy/Strategy/Proofs/LockCPolyVanishingDim3.lean
  strategy/Strategy/Proofs/LockCMinimalExceptionDim3.lean
  strategy/Strategy/Proofs/LockCEoThreeQmaxTight.lean
  strategy/Strategy/Proofs/LockBAlphaFiveCardThreeAndFourTight.lean
  strategy/Strategy/Proofs/SecondPrimeFourTwentyFirsts.lean
  strategy/Strategy/Proofs/UniversalFixedExponentAndPell7.lean
  strategy/Strategy/Proofs/Phi3Phi5Obstruction.lean
  strategy/Strategy/Proofs/RestrainedBigOmega.lean
  strategy/Strategy/Proofs/OneRestrainedQ0Three.lean
  strategy/Strategy/Proofs/CyclotomicResidueDensity.lean
  strategy/Strategy/Proofs/SuperNortonPastenCoupling.lean
  strategy/Strategy/Proofs/Voie5BakerSharpBridge.lean
  strategy/Strategy/Proofs/Voie5OchemRaoWave2Hybrid.lean
  strategy/Strategy/Proofs/RoadmapMasterSynthesis.lean
  strategy/Strategy/Proofs/RadicalRegimeWorldRecord43_72.lean
  strategy/Strategy/Proofs/GrandCouplingSmoothnessSelberg.lean
  strategy/Strategy/Proofs/OneRestrainedCompleteAttack.lean
  strategy/Strategy/Proofs/LockBAlphaFiveCompleteZeroPoly.lean
  strategy/Strategy/Proofs/LockBGeneralDrisJointRadical.lean
  strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyClosure.lean
  strategy/Strategy/Proofs/TopPrimeSubCubicUnconditionalAndABC.lean
  strategy/Strategy/Proofs/Voie5BakerOchemImpossibilities.lean
  strategy/Strategy/Proofs/FlatLocksTightenedZeroPolyAndJRB.lean
  strategy/Strategy/Proofs/RadicalTierCConditionalCorridor.lean
  strategy/Strategy/Proofs/OneRestrainedAndTopPrimeCoupling.lean
  strategy/Strategy/Proofs/GrandAttackSynthesis.lean
  strategy/Strategy/Proofs/RadicalRegimeWorldRecordSub43.lean
  strategy/Strategy/Proofs/DengFiveSixthsBound.lean
  strategy/Strategy/Proofs/TopPrimeZeroPolyE0TwoAndResidual.lean
  strategy/Strategy/Proofs/LockCZeroPolyDeepClosure.lean
  strategy/Strategy/Proofs/LockBDrisDeepClosure.lean
  strategy/Strategy/Proofs/OneRestrainedKillAndOchemZelinsky.lean
  strategy/Strategy/Proofs/TierCCorridorCrushAndNoOpnReduction.lean
  strategy/Strategy/Proofs/Voie5NuclearBakerOchemImpossibilities.lean
  strategy/Strategy/Proofs/SolsticeAttackSynthesis.lean
  strategy/Strategy/Proofs/TierCFinalThreeSlicesDawn.lean
  strategy/Strategy/Proofs/Voie5DengGotoOhnoNuclearDawn.lean
  strategy/Strategy/Proofs/TopPrimesUnconditionalRecordsDawn.lean
  strategy/Strategy/Proofs/DawnWave2Synthesis.lean
  strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean
  strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean
  strategy/Strategy/Proofs/RamanujanNagellPure.lean
  strategy/Strategy/Proofs/EvenPerfectToOPNBridges.lean
  strategy/Strategy/Proofs/EvenPerfectGRHAndERH.lean
  strategy/Strategy/Proofs/EvenPerfectLockBQRBridge.lean
  strategy/Strategy/Proofs/EvenPerfectMasterSynthesis.lean
  strategy/Strategy/Proofs/SelfContainedSigmaGraphObstructions.lean
  strategy/Strategy/Proofs/PrimePowerCyclotomicConservation.lean
  strategy/Strategy/Proofs/SigmaIncidence.lean
  strategy/Strategy/Proofs/SigmaQROrientation.lean
  strategy/Strategy/Proofs/CharacterParityLaws.lean
  strategy/Strategy/Proofs/ClassicalGapFillers.lean
  strategy/Strategy/Proofs/EulerPrimePivotPack.lean
  strategy/Strategy/Proofs/NoTwoCycleDris.lean
  strategy/Strategy/Proofs/NoTwoCycleDrisD1.lean
  strategy/Strategy/Proofs/SigmaGraphConnectivityAndFlow.lean
  strategy/Strategy/Proofs/PrimalityAblation.lean
  strategy/Strategy/Proofs/DeficiencyIdentity.lean
  strategy/Strategy/Proofs/SelfContainedParetoAndShape.lean
  strategy/Strategy/Proofs/ConditionalAuditSupplement.lean
  strategy/Strategy/Proofs/EulerSupportAndFlowLaws.lean
  strategy/Strategy/Proofs/MultiEllSmoothBarrier.lean
  strategy/Strategy/Proofs/MultiEllCorollaries.lean
  strategy/Strategy/Proofs/FermatFluxBounds.lean
  strategy/Strategy/Proofs/ImagQuadClassGroupDescent.lean
  strategy/Strategy/Proofs/ImagQuadMinkowskiBounds.lean
  strategy/Strategy/Proofs/UniformAndBoundedExpFiniteness.lean
  strategy/Strategy/Proofs/SigmaPowerResidueOrientation.lean
  strategy/Strategy/Proofs/ProthAndFermatFluxLaws.lean
  strategy/Strategy/Proofs/ImagQuadUniversalDescentAndGenus.lean
  strategy/Strategy/Proofs/NoTwoCycleDrisResultant.lean
  strategy/Strategy/Proofs/NoTwoCycleDrisSharp.lean
  strategy/Strategy/Proofs/LockBAlphaFiveTotalZeroPolyKill.lean
  strategy/Strategy/Proofs/ImagQuadHigherBoundsAndFermatCoupling.lean
  strategy/Strategy/Proofs/ImagQuadSevenDescentAndFermat.lean
  strategy/Strategy/Proofs/LockCOmegaThreeUnboundedGZeroPolyCollapse.lean
  strategy/Strategy/Proofs/NoTwoCycleDrisSingleTwoPivot.lean
  strategy/Strategy/Proofs/PierpontAndPrimePowerProthFlux.lean
  strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaTwoClosure.lean
  strategy/Strategy/Proofs/KthPrimeFourOverEightKAddThree.lean
  strategy/Strategy/Proofs/TierCThreeFourthsHighOmegaAndPinch.lean
  strategy/Strategy/Proofs/MultiPrimeAcyclicAndClassNumberFiniteness.lean
  strategy/Strategy/Proofs/AlphaOneNarrowBandAndLargestPrimeRecord.lean
  strategy/Strategy/Proofs/LockBGeneralAlphaCardTight.lean
  strategy/Strategy/Proofs/BiquadraticReciprocitySigmaGraph.lean
  strategy/Strategy/Proofs/SigmaStokesSpectralEntropy.lean
  strategy/Strategy/Proofs/SigmaCutBalanceAndPowerIndex.lean
  strategy/Strategy/Proofs/RealQuadStormerPellAndRunge.lean
  strategy/Strategy/Proofs/SubTwoTotientSylvesterGapAndExponentBarrier.lean
  strategy/Strategy/Proofs/EllipticRankZeroPhi10Descent.lean
  strategy/Strategy/Proofs/AlphaOneSpectralGapAndSubTwoTotient.lean
  strategy/Strategy/Proofs/CubicReciprocityEisensteinCore.lean
  strategy/Strategy/Proofs/DrisNarrowBandCyclotomicSieveRecord.lean
  strategy/Strategy/Proofs/UltrametricHalfFactorPacking.lean
  strategy/Strategy/Proofs/CubicReciprocitySigmaObstructions.lean
  strategy/Strategy/Proofs/SigmaTwoSylowCohomologyAndExactDivisibility.lean
  strategy/Strategy/Proofs/RealQuadGenusAndImagCoupling.lean
  strategy/Strategy/Proofs/AlphaOneNarrowBandFortyThreeKRecord.lean
  strategy/Strategy/Proofs/ExplicitMertensNortonAndMod3Quartic.lean
  strategy/Strategy/Proofs/FourTermMinimalExceptionTopPrime.lean
  strategy/Strategy/Proofs/LockCHirzebruchTruncatedVojta.lean
  strategy/Strategy/Proofs/ImagQuadRedeiFourRank.lean
  strategy/Strategy/Proofs/HyperellipticInvolutionSplitting.lean
  strategy/Strategy/Proofs/LockBFreyCurve.lean
  strategy/Strategy/Proofs/CyclotomicInDegreeBarrier.lean
  strategy/Strategy/Proofs/AsymmetricScaleBipartiteJRBKill.lean
  strategy/Strategy/Proofs/LegendreTernaryMinkowskiCylinder.lean
  strategy/Strategy/Proofs/LockCEoTwoHirzebruchDeepCollapse.lean
  strategy/Strategy/Proofs/UniversalPowerResidueAndCubicSigmaGraph.lean
  strategy/Strategy/Proofs/RedeiLegendreUnconditionalQRBridge.lean
  strategy/Strategy/Proofs/H1UnboundedGHirzebruchAtlas.lean
  strategy/Strategy/Proofs/LockBHyperellipticInvolutionSplitting.lean
  strategy/Strategy/Proofs/GlobalHilbertBrauerOPNObstructions.lean
  strategy/Strategy/Proofs/CategoricalBridgesSynthesis.lean
  strategy/Strategy/Proofs/MoonshotNarrowBandAndAlphaClosureSynthesis.lean
  strategy/Strategy/Proofs/IsoScalarCyclotomicPeelingAndAvalanche.lean
  strategy/Strategy/Proofs/IsoScalarDirectedExcessAndJRBKill.lean
  strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyHirzebruch.lean
  strategy/Strategy/Proofs/RadicalWallHalfZeroPolyHirzebruch.lean
  strategy/Strategy/Proofs/PolyDimThreeTrinomialAndRefutation.lean
  strategy/Strategy/Proofs/LockBTelescopingAndCofactorGraph.lean
  strategy/Strategy/Proofs/CyclotomicOrderABCSmoothWall.lean
  strategy/Strategy/Proofs/GRHSuperNortonDischargeAndSmoothFiniteness.lean
  strategy/Strategy/Proofs/WallOneConditionalSynthesis.lean
  strategy/Strategy/Proofs/BipartiteMonsterOmegaAndMertensKill.lean
  strategy/Strategy/Proofs/MultiColorOmegaAndMertensMod5Mod13.lean
  strategy/Strategy/Proofs/MonochromaticCoreABCKill.lean
  strategy/Strategy/Proofs/LeakingCascadeAndTopShellKColorKill.lean
  strategy/Strategy/Proofs/ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean
  strategy/Strategy/Proofs/LockCOmegaThreeTotalZeroPolyClosure.lean
  strategy/Strategy/Proofs/LockCOmegaFourZeroPolyHirzebruch.lean
  strategy/Strategy/Proofs/LockCOmegaFourG1AndE0FourZeroPoly.lean
  strategy/Strategy/Proofs/LockCOmegaFourQminAndQ3ZeroPoly.lean
  strategy/Strategy/Proofs/LockCOmegaFourNuclearZeroPolyClosure.lean
  strategy/Strategy/Proofs/LockCOmegaFourFinalPocketsZeroPolyClosure.lean
  strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaThreeEngine.lean
  strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaThreeZeroPolyClosure.lean
  strategy/Strategy/Proofs/PolyQuadrinomialAndWhiteBoxOPNKill.lean
  strategy/Strategy/Proofs/LockBRecordTelescopingAndStaircaseKill.lean
  strategy/Strategy/Proofs/LockBZeroPolySchwartzZippelJRB.lean
  strategy/Strategy/Proofs/LockBZeroPolyInterWallSynergy.lean
  strategy/Strategy/Proofs/AlphaMod16AndCompositeClosure.lean
  strategy/Strategy/Proofs/UniformMordellAndGRHLittlewoodOPNClosure.lean
  strategy/Strategy/Proofs/TargetDSliceClosureBreakthrough.lean
  strategy/Strategy/Proofs/TargetDRadicalAtlasAndPell7.lean
  strategy/Strategy/Proofs/SliceIIICase1bThreeDvdGapCutoff.lean
  strategy/Strategy/Proofs/TargetDSliceIISharpenedAndAlphaMod8Closure.lean
  strategy/Strategy/Proofs/TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths.lean
  strategy/Strategy/Proofs/ModLConservationAndSublinearH2Wall.lean
  strategy/Strategy/Proofs/JointRadicalCriticalTwoThirdsWall.lean
  strategy/Strategy/Proofs/UnconditionalSelbergSieveSuperNorton.lean
  strategy/Strategy/Proofs/AllOddPrimeSelbergAndUnconditionalSuperNorton.lean
  strategy/Strategy/Proofs/TwoZoneSelbergStretchedExpSuperNorton.lean
  strategy/Strategy/Proofs/BakerWigertAndReducedTauCriticalWall.lean
  strategy/Strategy/Proofs/ModelM3ExtremalConcentrationAndUnboundedEllPowerWall.lean
  strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean
  strategy/Strategy/Proofs/SelbergBrunTitchmarshAndEffectiveABCM1M3Breakthrough.lean
  strategy/Strategy/Proofs/UniformMordellEffectiveABCSynergy.lean
)
printf '%s\n' "${STRICT_FILES[@]}" | xargs -P 3 -n 1 lake env lean -DwarningAsError=true
echo "[OK] Strict warning-free check passed (${#STRICT_FILES[@]} modules)."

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
echo "[4/5] Verifying #print axioms purity on 1258 key & master declarations..."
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
#print axioms Strategy.Proofs.odd_perfect_second_prime_pow_twentyone_lt
#print axioms Strategy.Proofs.odd_perfect_third_prime_pow_thirteen_lt
#print axioms Strategy.Proofs.odd_perfect_kth_prime_pow_bound
#print axioms Strategy.Proofs.odd_perfect_top_k_primes_prod_pow_82_lt
#print axioms Strategy.Proofs.odd_perfect_top_four_primes_prod_tight
#print axioms Strategy.Proofs.descartesSpoof_second_prime_and_top_k_filter
#print axioms Strategy.Proofs.phi3_phi5_eisenstein_universal_obstruction
#print axioms Strategy.Proofs.composite_36_pell_counterexample
#print axioms Strategy.Proofs.odd_perfect_bigOmega_ge_11_4_minus_n4
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_bigOmega_ge_178_57
#print axioms Strategy.Proofs.descartesSpoof_violates_11_4
#print axioms Strategy.Proofs.k_restrained_mod2_three_dvd
#print axioms Strategy.Proofs.one_restrained_three_dvd
#print axioms Strategy.Proofs.one_restrained_q0_eq_three
#print axioms Strategy.Proofs.one_restrained_three_adic_conservation
#print axioms Strategy.Proofs.descartes_spoof_fails_three_adic_conservation
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_omega1_sandwich
#print axioms Strategy.Proofs.filteredK1Density_43
#print axioms Strategy.Proofs.opn_bad_class_high_exp
#print axioms Strategy.Proofs.LinearForms2Log.real_two_log_lower_explicit
#print axioms Strategy.Proofs.LinearForms2Log.finite_setOf_pow_sub_pow_eq_unconditional
#print axioms Strategy.Proofs.ramanujan_nagell_pell7_t13_complete
#print axioms Strategy.Proofs.ramanujan_nagell_pell7_t19_complete
#print axioms Strategy.Proofs.ramanujan_nagell_pell7_t31_complete
#print axioms Strategy.Proofs.ramanujan_nagell_pell7_t61_empty
#print axioms Strategy.Proofs.ramanujan_nagell_pell7_t97_empty
#print axioms Strategy.Proofs.pell7_locked_t_ge_19_sharp
#print axioms Strategy.Proofs.pell7_locked_t_ge_37_of_b_ge_two
#print axioms Strategy.Proofs.pell7_bounded_local_val_breaks_one_third_sharp
#print axioms Strategy.Proofs.pell7_unconditional_three_tenths_dichotomy_b_ge_eight
#print axioms Strategy.Proofs.dris_global_valuation_master_inequality
#print axioms Strategy.Proofs.fermat_euler_prime_dris_and_tierC
#print axioms Strategy.Proofs.lock_c_omega_three_forced_phi3_hypersurface_closed
#print axioms Strategy.Proofs.lock_c_omega_three_general_cyclotomic_cylinder_closed
#print axioms Strategy.Proofs.e0_three_q2_dvd_g_cyclotomic_gcd_obstruction
#print axioms Strategy.Proofs.lock_c_omega_three_e0_three_qmax_q2_ndvd_g_unconditional_closed
#print axioms Strategy.Proofs.lock_c_omega_three_e0_three_qmax_master_reduction_abc
#print axioms Strategy.Proofs.resLockBAlpha5_effective_abc_master_tight
#print axioms Strategy.Proofs.baker_explicit_abc_imp_effective_abc_sharp
#print axioms Strategy.Proofs.dris_narrow_band_impossible_of_ochem_rao_crushed
#print axioms Strategy.Proofs.odd_perfect_radical_49_82_ochem_rao_amplifications
#print axioms Strategy.Proofs.odd_perfect_tier_C_ochem_rao_super_corridor
#print axioms Strategy.Proofs.opn_global_radical_superpoly_of_pasten_dec2026
#print axioms Strategy.Proofs.super_norton_abc_spread_degree_trilemma
#print axioms Strategy.Proofs.effectiveLinnikERH_of_bach_theta_lower
#print axioms Strategy.Proofs.explicit_grh_super_norton_pasten_trilemma
#print axioms Strategy.Proofs.odd_perfect_roadmap_unconditional_master
#print axioms Strategy.Proofs.odd_perfect_roadmap_conditional_master
#print axioms Strategy.Proofs.descartesSpoof_roadmap_master_filter
#print axioms Strategy.Proofs.odd_perfect_radical_pow_72_lt_pow_43
#print axioms Strategy.Proofs.perfect_radical_pow_72_lt_pow_43_of_gt_8128
#print axioms Strategy.Proofs.perfect_radical_pow_72_lt_two_pow_75_mul_pow_43
#print axioms Strategy.Proofs.odd_perfect_radical_43_72_beats_49_82_and_taylor
#print axioms Strategy.Proofs.descartesSpoof_43_72_anti_spoof_filter
#print axioms Strategy.Proofs.perfect_radical_43_72_sharpness_witnesses
#print axioms Strategy.Proofs.opn_v_and_m_largest_prime_subpoly_of_joint_radical
#print axioms Strategy.Proofs.opn_alpha_ge_five_euler_prime_bound_of_joint_radical
#print axioms Strategy.Proofs.opn_alpha_one_bounded_e0_P1_subpoly
#print axioms Strategy.Proofs.opn_alpha_one_high_vq0_h_euler_prime_bounded
#print axioms Strategy.Proofs.opn_T_q0_cofactor_n_free_lower
#print axioms Strategy.Proofs.opn_fermat_q0_euler_prime_subpoly_unconditional
#print axioms Strategy.Proofs.zero_omega_selberg_abc_component_radical_explosion
#print axioms Strategy.Proofs.zero_omega_selberg_abc_spread_degree_dichotomy
#print axioms Strategy.Proofs.one_restrained_three_structure_all_alpha
#print axioms Strategy.Proofs.one_restrained_three_not_dvd_v
#print axioms Strategy.Proofs.one_restrained_alpha_one_three_structure
#print axioms Strategy.Proofs.one_restrained_bounded_v3_finite_unconditional
#print axioms Strategy.Proofs.one_restrained_bounded_v3_all_alpha_finite_of_effective_abc
#print axioms Strategy.Proofs.one_restrained_factorial_lower_and_ochem_zelinsky
#print axioms Strategy.Proofs.finite_k_restrained_bounded_v3_of_jrb
#print axioms Strategy.Proofs.lock_b_all_alpha_mod3_eq2_closed_of_effective_abc
#print axioms Strategy.Proofs.resLockBAlpha5_surplus_preimage_closed_of_effective_abc
#print axioms Strategy.Proofs.quadratic_reciprocity_sq_jump_general_e
#print axioms Strategy.Proofs.sigma_p5_not_dvd_sq_of_dvd_phi3_unconditional
#print axioms Strategy.Proofs.alpha_five_e1_preimage_not_dvd_v
#print axioms Strategy.Proofs.resLockBAlpha5_complete_zero_poly_master
#print axioms Strategy.Proofs.lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc
#print axioms Strategy.Proofs.lock_b_fixed_alpha_surplus_preimages_empty_of_effective_abc
#print axioms Strategy.Proofs.lock_b_dris_uniform_escape_of_joint_radical
#print axioms Strategy.Proofs.not_minimalJointRadicalException2_and_3
#print axioms Strategy.Proofs.granville_rad_phi5_add_one_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_three_e0_two_g1_qmax_closed_of_effective_abc
#print axioms Strategy.Proofs.odd_perfect_h1_e0_two_g1_radical_four_sevenths_zero_poly
#print axioms Strategy.Proofs.e0_three_qmax_a2_zero_not_q1_dvd_g_pure_nat
#print axioms Strategy.Proofs.e0_three_qmax_a2_zero_divergent_and_e2_two_tight_abc
#print axioms Strategy.Proofs.phi5_eq_sq_iff
#print axioms Strategy.Proofs.alpha_one_q0_mod3_eq2_unconditional_radical
#print axioms Strategy.Proofs.alpha_one_e1_q0_mod3_eq2_four_thirteenths
#print axioms Strategy.Proofs.abc_uniform_global_rupture_e_ge_three_and_mod3_eq2
#print axioms Strategy.Proofs.pell7_breaks_one_third_three_tenths_of_effective_abc
#print axioms Strategy.Proofs.odd_perfect_largest_prime_quarter_plus_delta_of_jrb
#print axioms Strategy.Proofs.dris_narrow_band_baker_method1C_impossible
#print axioms Strategy.Proofs.lock_b_bounded_and_subpower_s_baker_impossible
#print axioms Strategy.Proofs.not_three_dvd_q0_mod3_eq2_tier_C_baker_impossible
#print axioms Strategy.Proofs.direct_baker_rad_d_bounded_omega_impossible
#print axioms Strategy.Proofs.not_three_dvd_tier_C_of_abc_and_jrb
#print axioms Strategy.Proofs.large_minFac_tier_C_of_super_norton_and_grh
#print axioms Strategy.Proofs.h1_tier_C_a2_a1_a0_closures
#print axioms Strategy.Proofs.lock_b_all_alpha_mod3_eq2_impossible_of_ochem_rao_abc
#print axioms Strategy.Proofs.resLockBAlpha5_surplus_and_card4_impossible_of_ochem_rao_abc
#print axioms Strategy.Proofs.lock_b_tightened_zero_poly_master
#print axioms Strategy.Proofs.lock_c_omega_three_tightened_zero_poly_master
#print axioms Strategy.Proofs.odd_perfect_grand_jrb_abc_structural_master
#print axioms Strategy.Proofs.odd_perfect_tier_C_of_sq_dvd_h_unconditional
#print axioms Strategy.Proofs.odd_perfect_tier_C_unconditional_atlas
#print axioms Strategy.Proofs.jrb_ochem_rao_tier_C_R_gt_p_superpoly_omega_explosion
#print axioms Strategy.Proofs.one_restrained_tier_C_corridor_and_fermat_q0_three
#print axioms Strategy.Proofs.odd_perfect_minimal_tier_C_corridor_master
#print axioms Strategy.Proofs.one_restrained_q0_three_euler_prime_subpoly_unconditional
#print axioms Strategy.Proofs.one_restrained_alpha_five_no_preimage_dvd_v
#print axioms Strategy.Proofs.one_restrained_lock_b_master_coupling
#print axioms Strategy.Proofs.top_prime_sub_cubic_effective_abc_and_unconditional_atlas
#print axioms Strategy.Proofs.top_prime_sub_cubic_zero_poly_residual_isolation
#print axioms Strategy.Proofs.top_prime_jrb_quarter_and_five_smoothness_regimes_master
#print axioms Strategy.Proofs.odd_perfect_grand_attack_unconditional_master
#print axioms Strategy.Proofs.odd_perfect_grand_attack_conditional_master
#print axioms Strategy.Proofs.descartesSpoof_grand_attack_master_filter
#print axioms Strategy.Proofs.odd_perfect_branch_H2a_sub_37_62
#print axioms Strategy.Proofs.odd_perfect_branch_H2b_sub_37_62
#print axioms Strategy.Proofs.odd_perfect_branch_C1_r_dvd_h_sub_37_62
#print axioms Strategy.Proofs.odd_perfect_case_C1_ndvd_h_sub_37_62
#print axioms Strategy.Proofs.odd_perfect_case_C2_A_sub_37_62
#print axioms Strategy.Proofs.odd_perfect_case_C2_C_reduce_to_tight_37_62
#print axioms Strategy.Proofs.odd_perfect_case_C2_C_tight_L1_sub_37_62
#print axioms Strategy.Proofs.odd_perfect_case_C2_C_tight_L2_sub_37_62
#print axioms Strategy.Proofs.odd_perfect_radical_pow_62_lt_pow_37_of_branches
#print axioms Strategy.Proofs.perfect_radical_pow_62_lt_pow_37_of_gt_8128_of_odd
#print axioms Strategy.Proofs.perfect_radical_pow_62_lt_two_pow_65_mul_pow_37_of_odd
#print axioms Strategy.Proofs.odd_perfect_radical_37_62_domination_and_ochem_rao
#print axioms Strategy.Proofs.perfect_radical_37_62_sharpness_witnesses
#print axioms Strategy.Proofs.descartesSpoof_37_62_anti_spoof_filter
#print axioms Strategy.Proofs.odd_perfect_radical_pow_62_lt_pow_37
#print axioms Strategy.Proofs.perfect_radical_pow_62_lt_pow_37_of_gt_8128
#print axioms Strategy.Proofs.perfect_radical_pow_62_lt_two_pow_65_mul_pow_37
#print axioms Strategy.Proofs.odd_perfect_radical_37_62_unconditional_domination_and_ochem_rao
#print axioms Strategy.Proofs.odd_perfect_top_k_and_top_four_prod_pow_62_lt
#print axioms Strategy.Proofs.odd_perfect_radical_deficit_25_62_and_tier_C_pinch
#print axioms Strategy.Proofs.odd_perfect_radical_deng_sub_half_omega_record
#print axioms Strategy.Proofs.odd_perfect_wall1_37_62_general_eta_and_smoothness_safe_upgrade
#print axioms Strategy.Proofs.deng_two_component_estimate
#print axioms Strategy.Proofs.deng_five_sixths_sharp_bound
#print axioms Strategy.Proofs.odd_perfect_pow_six_lt_two_pow_five_mul_four_pow_omega
#print axioms Strategy.Proofs.taylor_seven_eighths_and_nielsen_of_deng
#print axioms Strategy.Proofs.deng_five_sixths_omega_amplifications
#print axioms Strategy.Proofs.descartesSpoof_deng_five_sixths_filter
#print axioms Strategy.Proofs.parity_elimination_q_sq_lt_54_t_pow_four
#print axioms Strategy.Proofs.alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
#print axioms Strategy.Proofs.odd_perfect_second_prime_pow_eleven_lt
#print axioms Strategy.Proofs.odd_perfect_top_k_and_top_four_prod_pow_72_lt
#print axioms Strategy.Proofs.alpha_one_e0_two_unconditional_subcubic_atlas
#print axioms Strategy.Proofs.odd_perfect_largest_prime_sub_cubic_global_zero_poly
#print axioms Strategy.Proofs.odd_perfect_largest_prime_33_103_global_zero_poly
#print axioms Strategy.Proofs.granville_rad_phi5_add_const_of_effective_abc
#print axioms Strategy.Proofs.top_prime_four_thirteenths_zero_poly_residual_isolation
#print axioms Strategy.Proofs.top_prime_nine_twentyninths_zero_poly_residual_isolation
#print axioms Strategy.Proofs.odd_perfect_top_two_primes_prod_eight_seventeenths_zero_poly
#print axioms Strategy.Proofs.descartesSpoof_top_prime_e0_two_filter
#print axioms Strategy.Proofs.granville_rad_sigma_add_const_of_effective_abc
#print axioms Strategy.Proofs.lock_c_sector2_eb1_e31_mutual_phi3_impossible_pure_nat
#print axioms Strategy.Proofs.lock_c_e0_three_qmax_q0_dvd_v_even_pow_impossible_unconditional
#print axioms Strategy.Proofs.lock_c_omega_three_g1_total_zero_poly_closure
#print axioms Strategy.Proofs.lock_c_omega_three_bounded_g_total_zero_poly_closure
#print axioms Strategy.Proofs.odd_perfect_h1_fixed_e_bounded_g_radical_and_top_prime_atlas_zero_poly
#print axioms Strategy.Proofs.lock_c_omega_three_e0_three_qmax_dim2_vojta_closure
#print axioms Strategy.Proofs.descartesSpoof_lockC_deep_closure_filter
#print axioms Strategy.Proofs.reciprocal_phi3_vieta_jumping_pure_nat
#print axioms Strategy.Proofs.resLockBAlpha5_card4_total_annihilation_zero_poly
#print axioms Strategy.Proofs.resLockBAlpha5_card4_impossible_of_ochem_rao_zero_poly
#print axioms Strategy.Proofs.cyclotomic_order_d_pair_jumps_pure_nat
#print axioms Strategy.Proofs.resLockBAlpha5_card5_collapse_zero_poly
#print axioms Strategy.Proofs.lock_b_general_alpha_vieta_val_cap_halving
#print axioms Strategy.Proofs.conics_C3_C5_exact_vojta_excess_and_not_in_box
#print axioms Strategy.Proofs.lock_b_alpha_five_three_factor_product_miracle_impossible
#print axioms Strategy.Proofs.lock_b_mod3_eq2_parametric_N_impossible
#print axioms Strategy.Proofs.dris_narrow_band_baker_prime_power_62_alone_impossible
#print axioms Strategy.Proofs.lock_b_baker_prime_prod_sixth_quarter_cert
#print axioms Strategy.Proofs.lock_b_alpha_ge9_baker_five_twelfths_impossible
#print axioms Strategy.Proofs.descartesSpoof_lockB_dris_deep_filter
#print axioms Strategy.Proofs.one_restrained_dris_narrow_band_impossible_unconditional
#print axioms Strategy.Proofs.one_restrained_alpha_one_euler_prime_lt_m
#print axioms Strategy.Proofs.not_five_dvd_sigma_three_pow_even
#print axioms Strategy.Proofs.one_restrained_v3_eight_p_757_impossible_unconditional
#print axioms Strategy.Proofs.one_restrained_q0_three_tier_C_of_composite_sigma_unconditional
#print axioms Strategy.Proofs.one_restrained_q0_three_tier_C_failure_repunit_anatomy
#print axioms Strategy.Proofs.one_restrained_lock_b_three_in_Sp_e3_bound_unconditional
#print axioms Strategy.Proofs.one_restrained_lock_b_three_not_in_Sp_of_ochem_zelinsky
#print axioms Strategy.Proofs.one_restrained_alpha_five_coprime_splitting_and_lock_b_v_lb
#print axioms Strategy.Proofs.one_restrained_bounded_v3_alpha_explicit_nielsen_and_oz_omega_21
#print axioms Strategy.Proofs.one_restrained_lock_b_three_in_Sp_fixed_alpha_finite_unconditional
#print axioms Strategy.Proofs.one_restrained_lock_b_fixed_alpha_finite_of_jrb
#print axioms Strategy.Proofs.one_restrained_alpha_five_lock_b_oz_effective_abc_impossible
#print axioms Strategy.Proofs.one_restrained_alpha_five_lock_b_oz_baker_closed_form_impossible
#print axioms Strategy.Proofs.one_restrained_lock_b_alpha_ge9_and_tier_C_oz_baker_impossible
#print axioms Strategy.Proofs.descartesSpoof_one_restrained_kill_filter
#print axioms Strategy.Proofs.tier_C_q0_mod3_eq2_e0_ge_two_unconditional
#print axioms Strategy.Proofs.tier_C_e0_one_not_q0_dvd_h_unconditional
#print axioms Strategy.Proofs.tier_C_a_eq_one_full_anatomy_unconditional
#print axioms Strategy.Proofs.tier_C_e0_two_a_eq_one_ochem_rao_explosion
#print axioms Strategy.Proofs.one_restrained_e3_eq_four_p_757_impossible
#print axioms Strategy.Proofs.tier_C_q0_three_repunit_pinch_unconditional
#print axioms Strategy.Proofs.phi_odd_prime_add_one_squarefree_rat
#print axioms Strategy.Proofs.tier_C_v_q0_sigma_M2_le_four_unconditional
#print axioms Strategy.Proofs.jrb_tier_C_bounded_e0_omega_q0_p_explosion
#print axioms Strategy.Proofs.tier_C_crushed_corridor_unconditional_synthesis
#print axioms Strategy.Proofs.odd_perfect_bounded_and_no_odd_perfect_of_selfContainedOddProductABC
#print axioms Strategy.Proofs.odd_perfect_log_lt_omega_sq_of_smoothnessSafeUniformJRB
#print axioms Strategy.Proofs.odd_perfect_multi_layer_lockB_factorial_root_obstruction
#print axioms Strategy.Proofs.wall1_anti_imp12_safeguards_and_descartes_filter
#print axioms Strategy.Proofs.baker_prime_prod_half_half_cert
#print axioms Strategy.Proofs.baker_imp_effective_abc_eps_one
#print axioms Strategy.Proofs.baker_prime_prod_third_half_cert
#print axioms Strategy.Proofs.baker_prime_prod_third_third_cert
#print axioms Strategy.Proofs.baker_prime_prod_sixth_half_cert
#print axioms Strategy.Proofs.baker_prime_prod_sixth_twofifths_cert
#print axioms Strategy.Proofs.baker_prime_prod_sixth_quarter_cert
#print axioms Strategy.Proofs.dris_narrow_band_baker_prime_power_62_impossible
#print axioms Strategy.Proofs.deng_five_sixths_ochem_rao_omega_ge_seven
#print axioms Strategy.Proofs.direct_baker_D0_V0_split_all_a_impossible
#print axioms Strategy.Proofs.lock_b_alpha_ge_nine_baker_nuclear_impossible
#print axioms Strategy.Proofs.lock_b_alpha_five_three_factor_miracle_impossible
#print axioms Strategy.Proofs.lock_b_p_mod3_eq2_parametric_N_impossible
#print axioms Strategy.Proofs.not_three_dvd_all_q0_tier_C_baker_and_abc_impossible
#print axioms Strategy.Proofs.not_three_dvd_q0_mod3_eq1_direct_baker_omega_le_87_impossible
#print axioms Strategy.Proofs.canonical_s_one_g_one_tier_C_impossible
#print axioms Strategy.Proofs.zero_abc_small_q0_e0_and_fifteen_not_dvd_parabolic
#print axioms Strategy.Proofs.lock_c_omega3_e0_three_even_c2_q0_dvd_v_unconditional_impossible
#print axioms Strategy.Proofs.sub_cubic_top_prime_constant_one_baker_and_abc_impossible
#print axioms Strategy.Proofs.erh_baker_spread_degree_and_super_norton_tier_C_impossible
#print axioms Strategy.Proofs.descartesSpoof_voie5_nuclear_filter
#print axioms Strategy.Proofs.one_restrained_resLockBAlpha5_total_zero_poly_crown_jewel
#print axioms Strategy.Proofs.odd_perfect_solstice_unconditional_master
#print axioms Strategy.Proofs.odd_perfect_solstice_conditional_master
#print axioms Strategy.Proofs.descartesSpoof_solstice_master_filter
#print axioms Strategy.Proofs.alpha_one_max_S11_lt_Q_and_M12_sq_le_Q_unconditional
#print axioms Strategy.Proofs.alpha_one_tier_C_n_le_of_q0_e0_bound
#print axioms Strategy.Proofs.slice_i_q0_three_P1_eq_p_quasipoly_n_and_or_r0_ge_53_unconditional
#print axioms Strategy.Proofs.repunit_prime_dvd_sv_mod_six_r0
#print axioms Strategy.Proofs.slice_i_zero_table_baker_oz_impossibilities
#print axioms Strategy.Proofs.slice_i_zero_oz_all_theta_finite_of_baker
#print axioms Strategy.Proofs.slice_i_subpoly_P1_zero_jrb_of_effective_abc
#print axioms Strategy.Proofs.slice_ii_a1_unconditional_deep_anatomy
#print axioms Strategy.Proofs.slice_ii_a1_bounded_e0_mu_finite_unconditional
#print axioms Strategy.Proofs.slice_ii_a1_abc_master_bound
#print axioms Strategy.Proofs.slice_ii_a1_not_three_dvd_sharp_kills
#print axioms Strategy.Proofs.slice_ii_a0_unconditional_prime_r0_and_Kp_ge_3
#print axioms Strategy.Proofs.slice_ii_a0_unbounded_g_s1_kills_and_belyi_bounded_g_finite
#print axioms Strategy.Proofs.slice_iii_unconditional_anatomy_and_53_le_q0
#print axioms Strategy.Proofs.slice_iii_case1a_total_zero_poly_finite_and_or_impossible
#print axioms Strategy.Proofs.slice_iii_case1b_collapse_zero_poly
#print axioms Strategy.Proofs.descartesSpoof_tierC_final_three_slices_filter
#print axioms Strategy.Proofs.baker_prime_prod_dawn_certs
#print axioms Strategy.Proofs.deng_five_sixths_radical_omega_ge_seven_and_wall1_upgrades
#print axioms Strategy.Proofs.zero_ochem_rao_goto_ohno_iannucci_constant_one_bounds
#print axioms Strategy.Proofs.global_constant_one_top_prime_effective_abc_impossible
#print axioms Strategy.Proofs.global_constant_one_top_two_effective_abc_impossible
#print axioms Strategy.Proofs.uniform_baker_five_twelfths_top_prime_and_top_two_impossible
#print axioms Strategy.Proofs.lock_b_alpha_five_zero_bpf_direct_baker_impossible
#print axioms Strategy.Proofs.lock_b_p_mod3_eq2_and_general_alpha_ge9_direct_baker_impossible
#print axioms Strategy.Proofs.not_three_dvd_all_a_direct_baker_omega_346_impossible
#print axioms Strategy.Proofs.parabolic_three_dvd_and_fifteen_not_dvd_zero_n2200_kills
#print axioms Strategy.Proofs.erh_baker_six_fifths_floor_collapse_impossible
#print axioms Strategy.Proofs.direct_baker_D0_V0_iannucci_rescued_impossible
#print axioms Strategy.Proofs.descartesSpoof_voie5_deng_goto_ohno_dawn_filter
#print axioms Strategy.Proofs.subcase_4b_refined_bounds_dawn
#print axioms Strategy.Proofs.odd_perfect_top_two_primes_prod_six_thirteenths_unconditional
#print axioms Strategy.Proofs.odd_perfect_top_three_primes_prod_fifteen_twenty_sixths_unconditional
#print axioms Strategy.Proofs.third_prime_four_twenty_sevenths_depth1_and_isolation
#print axioms Strategy.Proofs.odd_perfect_top_three_primes_prod_thirteen_twenty_fourths_unconditional
#print axioms Strategy.Proofs.descartesSpoof_top_primes_dawn_filter
#print axioms Strategy.Proofs.odd_perfect_top_primes_unconditional_dawn_master
#print axioms Strategy.Proofs.odd_perfect_dawn_wave2_unconditional_master
#print axioms Strategy.Proofs.odd_perfect_dawn_wave2_conditional_master
#print axioms Strategy.Proofs.descartesSpoof_dawn_wave2_master_filter
#print axioms Strategy.Proofs.mersennePrimeExponentCount_127_eq_twelve
#print axioms Strategy.Proofs.even_perfect_unconditional_master
#print axioms Strategy.Proofs.even_perfect_conditional_abc_grh_erh_master
#print axioms Strategy.Proofs.even_perfect_to_opn_bridges_master
#print axioms Strategy.Proofs.even_perfect_barriers_and_anti_spoof_master
#print axioms Strategy.Proofs.ramanujan_nagell_nat
#print axioms Strategy.Proofs.jointRadicalBound_poly_degreeOf_ge_of_mersenne_chains
#print axioms Strategy.Proofs.mersenne_abc_barrier_no_go
#print axioms Strategy.Proofs.tier_C_a_eq_one_q0_mod_twelve_eq_one
#print axioms Strategy.Proofs.hasse_seven_twentyfourths_tendsto_of_erh
#print axioms Strategy.Proofs.infinite_irreducible_mersenne_poly_zmod2_of_hooley
#print axioms Strategy.Proofs.opn_euler_prime_qr_mod_every_euler_gen
#print axioms Strategy.Proofs.opn_euler_prime_jacobiSym_eq_one
#print axioms Strategy.Proofs.opn_euler_gen_three_forces_p_mod_twelve_eq_one
#print axioms Strategy.Proofs.opn_p_mod_three_eq_two_not_three_euler_gen
#print axioms Strategy.Proofs.opn_euler_gen_five_and_seven_congruences
#print axioms Strategy.Proofs.opn_euler_gen_set_qr_density_collapse
#print axioms Strategy.Proofs.opn_euler_gen_missing_small_prime_of_ankeny_grh
#print axioms Strategy.Proofs.lockB_qr_bridge_anti_spoof_check
#print axioms Strategy.Proofs.selfContained_card_ge_three
#print axioms Strategy.Proofs.selfContained_divisors_card_le_card
#print axioms Strategy.Proofs.odd_perfect_divisors_card_le_omega
#print axioms Strategy.Proofs.selfContained_v2_zero_radical_cube_lt_prod_sq
#print axioms Strategy.Proofs.selfContained_sharpness_witnesses_and_descartesSpoof_filter
#print axioms Strategy.Proofs.odd_perfect_universal_ell_flux
#print axioms Strategy.Proofs.odd_perfect_uniform_Q_regular_omega_le
#print axioms Strategy.Proofs.odd_perfect_all_prime_pow_uniform_alpha_ne_one
#print axioms Strategy.Proofs.odd_perfect_alpha_one_unique_leaked_prime
#print axioms Strategy.Proofs.descartesSpoof_prime_pow_conservation_filter
#print axioms Strategy.Proofs.valuation_conservation
#print axioms Strategy.Proofs.parity_cover
#print axioms Strategy.Proofs.support_nonempty
#print axioms Strategy.Proofs.collision_or_pivot
#print axioms Strategy.Proofs.legendreSym_eq_one_of_dvd_sigma_even
#print axioms Strategy.Proofs.no_two_cycle_odd_perfect
#print axioms Strategy.Proofs.parity_law_mod8
#print axioms Strategy.Proofs.forced_three_mod_four_prime
#print axioms Strategy.Proofs.mod_three_law
#print axioms Strategy.Proofs.euler_prime_of_not_three_dvd
#print axioms Strategy.Proofs.three_not_dvd_forces_exponent_class
#print axioms Strategy.Proofs.pivot_pack_b
#print axioms Strategy.Proofs.pivot_fourth_power
#print axioms Strategy.Proofs.pivot_valuation
#print axioms Strategy.Proofs.pivot_params_unique_pivot
#print axioms Strategy.Proofs.notwo_A3
#print axioms Strategy.Proofs.notwo_B1
#print axioms Strategy.Proofs.notwo_general
#print axioms Strategy.Proofs.notwo_B2
#print axioms Strategy.Proofs.notwo_D1
#print axioms Strategy.Proofs.notwo_D2_alpha_five
#print axioms Strategy.Proofs.notwo_B2_large_q_dris
#print axioms Strategy.Proofs.sigma_graph_strongly_connected_of_perfect
#print axioms Strategy.Proofs.exists_prime_dvd_mod_one
#print axioms Strategy.Proofs.prod_sigmaQ_dvd
#print axioms Strategy.Proofs.descartes_valuation_conservation
#print axioms Strategy.Proofs.not_forall_formal_even_val_of_ne_euler
#print axioms Strategy.Proofs.voight_spoof
#print axioms Strategy.Proofs.deficiency_identity
#print axioms Strategy.Proofs.selfContained_closed_odd_squares_finite
#print axioms Strategy.Proofs.selfContained_euler_shape
#print axioms Strategy.Proofs.odd_perfect_pareto_of_selfContainedOddProductABC
#print axioms Strategy.Proofs.not_selfContainedOddProductABC_of_infinite_sigmaClosedOddSquares
#print axioms Strategy.Proofs.not_selfContainedOddProductABC_of_euler_alpha_ge_five_large
#print axioms Strategy.Proofs.exists_odd_val_sigma_euler_of_alpha_ge_five
#print axioms Strategy.Proofs.fermat_flux_law
#print axioms Strategy.Proofs.partPow_avoidSet_dvd_euler_form
#print axioms Strategy.Proofs.pivot_not_mem_avoidSet
#print axioms Strategy.Proofs.max_primeFactor_ne_fermat
#print axioms Strategy.Proofs.fermat_size_bound_sharp
#print axioms Strategy.Proofs.fermat_17_sharp_bounds
#print axioms Strategy.Proofs.fermat_257_sharp_bounds
#print axioms Strategy.Proofs.imagQuad_exists_classGroup_orderOf_eq
#print axioms Strategy.Proofs.imagQuad_exact_order_and_k_dvd_classNumber
#print axioms Strategy.Proofs.opn_alpha_ge_five_k_dvd_classNumber_dA
#print axioms Strategy.Proofs.opn_non_euler_mod4_eq1_dvd_classNumber
#print axioms Strategy.Proofs.imagQuadClassNumber_le_minkowski_log
#print axioms Strategy.Proofs.opn_alpha_ge_five_dA_growth_lower_bound
#print axioms Strategy.Proofs.opn_alpha_ge_five_dA_ge_23_unconditional
#print axioms Strategy.Proofs.opn_non_euler_mod4_eq1_dq_ge_23_unconditional
#print axioms Strategy.Proofs.imagQuad_sharpness_and_anti_spoof_filter
#print axioms Strategy.Proofs.no_odd_perfect_all_prime_pow_euler_eq_ell
#print axioms Strategy.Proofs.euler_prime_mod_four_mul_ell_of_all_prime_pow
#print axioms Strategy.Proofs.odd_perfect_omega_le_of_bounded_exp_mul_two_primes
#print axioms Strategy.Proofs.finite_euler_primes_of_bounded_exp_and_ell_pow
#print axioms Strategy.Proofs.finite_odd_perfect_prime_power_tower_pure_mathlib
#print axioms Strategy.Proofs.finite_odd_perfect_same_radical_composite_pure_mathlib
#print axioms Strategy.Proofs.uniform_opn_all_e_master_pure_mathlib
#print axioms Strategy.Proofs.descartesSpoof_uniform_bounded_exp_filter
#print axioms Strategy.Proofs.non_euler_sigma_edge_power_residue
#print axioms Strategy.Proofs.euler_sigma_edge_power_residue
#print axioms Strategy.Proofs.euler_edge_legendre_neg_one_iff
#print axioms Strategy.Proofs.no_euler_two_cycle_of_three_mod_four_dvd_B_half
#print axioms Strategy.Proofs.universal_biquadratic_pivot
#print axioms Strategy.Proofs.sigma_two_adic_filtration_cut
#print axioms Strategy.Proofs.euler_five_mod_eight_forced_bridge
#print axioms Strategy.Proofs.descartes_power_residue_filter
#print axioms Strategy.Proofs.proth_flux_law
#print axioms Strategy.Proofs.three_proth_flux_law
#print axioms Strategy.Proofs.proth_fermat_collapse_bounds
#print axioms Strategy.Proofs.three_proth_forced_phi3_source
#print axioms Strategy.Proofs.fermat_size_bound_sharp_not_neg_one
#print axioms Strategy.Proofs.fermat_universal_dichotomy
#print axioms Strategy.Proofs.fermat_65537_sharp_bounds
#print axioms Strategy.Proofs.fermat_65537_euler_eq_bounds
#print axioms Strategy.Proofs.descartes_proth_flux_filter
#print axioms Strategy.Proofs.imagQuad_exact_order_and_k_dvd_classNumber_all_odd
#print axioms Strategy.Proofs.imagQuad_genus_two_pow_dvd_classNumber
#print axioms Strategy.Proofs.imagQuad_genus_mul_k_dvd_classNumber_and_growth
#print axioms Strategy.Proofs.opn_non_euler_all_dvd_classNumber_and_bounds
#print axioms Strategy.Proofs.opn_non_euler_exp_one_dvd_classNumber
#print axioms Strategy.Proofs.imagQuad_universal_sharpness_and_descartes_filter
#print axioms Strategy.Proofs.notwo_three_mem_pivotSet_mod_twelve
#print axioms Strategy.Proofs.notwo_H0_sharp_bounds
#print axioms Strategy.Proofs.notwo_D1_const_universal
#print axioms Strategy.Proofs.notwo_quad_ne_pow_five
#print axioms Strategy.Proofs.notwo_quad_minus_cube_bound
#print axioms Strategy.Proofs.notwo_quad_plus_cube_bound
#print axioms Strategy.Proofs.notwo_H1_cube_bound
#print axioms Strategy.Proofs.notwo_D1_alpha_mod_twelve_eq_five
#print axioms Strategy.Proofs.notwo_phi3_prime_ne_cube
#print axioms Strategy.Proofs.notwo_D2_alpha_five_world_record
#print axioms Strategy.Proofs.descartesSpoof_dris_sharp_filter
#print axioms Strategy.Proofs.p_sub_one_eq_two_mul_sq_of_vieta_minus
#print axioms Strategy.Proofs.euler_eq_v_sq_sharpened_of_p_sub_one_two_sq
#print axioms Strategy.Proofs.resLockBAlpha5_total_zero_poly_bound
#print axioms Strategy.Proofs.resLockBAlpha5_impossible_of_ochem_rao_zero_poly
#print axioms Strategy.Proofs.odd_perfect_lt_bound_of_effective_abc_and_five_locks
#print axioms Strategy.Proofs.no_odd_perfect_of_effective_abc_and_five_locks
#print axioms Strategy.Proofs.odd_perfect_bounded_and_finite_of_effective_abc_and_five_locks
#print axioms Strategy.Proofs.odd_perfect_alpha_five_lock_b_finite_of_abc
#print axioms Strategy.Proofs.descartesSpoof_lockB_alpha5_total_kill_filter
#print axioms Strategy.Proofs.minkowski_coprime_order_criterion
#print axioms Strategy.Proofs.imagQuad_classNumber_coprime_of_coprime_six_le_46
#print axioms Strategy.Proofs.imagQuad_classNumber_coprime_six_at_61
#print axioms Strategy.Proofs.opn_dA_ge_47_and_dq_ge_47_of_prime_ge_five_dvd
#print axioms Strategy.Proofs.isSquare_fermat_prime_sub_one
#print axioms Strategy.Proofs.sigma_prime_pow_mod4_and_prime_dvd_phi3_phi5
#print axioms Strategy.Proofs.opn_isSquare_p_sub_one_sA_bounds
#print axioms Strategy.Proofs.descartesSpoof_imagQuad_higher_filter
#print axioms Strategy.Proofs.lock_c_omega_three_q0_min_unbounded_g_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_three_e0_ge_five_unbounded_g_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_three_unbounded_g_master_collapse_zero_poly
#print axioms Strategy.Proofs.resLockC_omega_three_ggt1_unbounded_g_collapse_zero_poly
#print axioms Strategy.Proofs.descartesSpoof_lockC_omega3_unbounded_g_filter
#print axioms Strategy.Proofs.sigma_prime_pow_even_ne_three_pow
#print axioms Strategy.Proofs.notwo_B2_dvd_half_pred_dris
#print axioms Strategy.Proofs.notwo_B2_alpha_five_three_or_F0_dris
#print axioms Strategy.Proofs.notwo_B2_alpha_five_sharp
#print axioms Strategy.Proofs.notwo_C2_two_pivots_alpha_five
#print axioms Strategy.Proofs.descartesSpoof_dris_single_two_pivot_filter
#print axioms Strategy.Proofs.imagQuad_classNumber_47_eq_five
#print axioms Strategy.Proofs.imagQuad_classNumber_71_eq_seven
#print axioms Strategy.Proofs.imagQuad_classNumber_coprime_seven_le_70
#print axioms Strategy.Proofs.opn_dA_ge_71_and_dq_ge_71_of_prime_ge_seven_dvd
#print axioms Strategy.Proofs.opn_isSquare_p_sub_one_sA_ge_71_of_prime_ge_seven_dvd
#print axioms Strategy.Proofs.descartesSpoof_imagQuad_seven_filter
#print axioms Strategy.Proofs.ellPowProth_flux_law
#print axioms Strategy.Proofs.pierpont_flux_law
#print axioms Strategy.Proofs.pierpont_no_nine_collapse_to_phi3
#print axioms Strategy.Proofs.ellPowProth_full_collapse_universal_dichotomy
#print axioms Strategy.Proofs.pierpont_full_collapse_four_mul_upgrade
#print axioms Strategy.Proofs.sigma_ell_adic_filtration_cut
#print axioms Strategy.Proofs.sigma_pow_three_dvd_109
#print axioms Strategy.Proofs.pierpont_209953_sharp_bounds
#print axioms Strategy.Proofs.pierpont_209953_euler_eq_bounds
#print axioms Strategy.Proofs.descartes_pierpont_flux_filter
#print axioms Strategy.Proofs.alpha_ge_five_omega_le_one_p_pow_bound
#print axioms Strategy.Proofs.lock_c_alpha_ge_five_omega_le_two_p_pow_bound
#print axioms Strategy.Proofs.lock_c_alpha_ge_five_omega_le_two_closed_of_effective_abc
#print axioms Strategy.Proofs.resLockCAlphaGe5_omega_ge_three_of_effective_abc
#print axioms Strategy.Proofs.descartesSpoof_lockC_alpha_ge5_omega2_filter
#print axioms Strategy.Proofs.depth1_k_add_one_defect
#print axioms Strategy.Proofs.coprime_complement_q_sq_dvd_sigma_A_elim
#print axioms Strategy.Proofs.odd_perfect_third_prime_pow_twentyseven_lt
#print axioms Strategy.Proofs.odd_perfect_kth_prime_pow_eight_k_add_three_lt
#print axioms Strategy.Proofs.odd_perfect_fourth_prime_pow_thirtyfive_lt
#print axioms Strategy.Proofs.odd_perfect_third_fourth_fifth_ochem_rao_const_one
#print axioms Strategy.Proofs.odd_perfect_top_four_and_kth_prime_world_record_coupling
#print axioms Strategy.Proofs.descartesSpoof_kth_prime_world_record_filter
#print axioms Strategy.Proofs.three_pow_three_omega_le_K_pow_eight
#print axioms Strategy.Proofs.minFac_pow_three_omega_le_K_pow_eight_of_le_thirteen
#print axioms Strategy.Proofs.minFac_pow_twenty_omega_le_K_pow_58_universal
#print axioms Strategy.Proofs.not_three_dvd_cube_omega_le_K_sq
#print axioms Strategy.Proofs.odd_perfect_radical_sq_lt_self_sharp_high_omega
#print axioms Strategy.Proofs.odd_perfect_tier_C_sharp_product_pinch
#print axioms Strategy.Proofs.descartesSpoof_tier_C_three_fourths_anti_spoof_filter
#print axioms Strategy.Proofs.omega_le_of_acyclic_multi_prime_composite
#print axioms Strategy.Proofs.finite_opn_of_acyclic_multi_prime_mod3_composite
#print axioms Strategy.Proofs.omega_le_of_acyclic_multi_prime_bounded_alpha
#print axioms Strategy.Proofs.finite_opn_of_acyclic_multi_prime_bounded_alpha
#print axioms Strategy.Proofs.euler_alpha_le_of_classNumber_or_dA
#print axioms Strategy.Proofs.non_euler_exp_le_of_classNumber_or_dq
#print axioms Strategy.Proofs.finite_uniform_opn_all_e_of_bounded_euler_classNumber_or_dA
#print axioms Strategy.Proofs.finite_acyclic_multi_prime_composite_of_bounded_non_euler_classNumber_or_dq
#print axioms Strategy.Proofs.finite_acyclic_multi_prime_all_exp_of_bounded_classNumbers_or_discs
#print axioms Strategy.Proofs.finite_two_prime_conjunctive_of_bounded_non_euler_classNumber_or_dq
#print axioms Strategy.Proofs.descartesSpoof_and_bipartite_sharpness_filter
#print axioms Strategy.Proofs.sigma_even_pow_eq_prime_pow_not_mod_one
#print axioms Strategy.Proofs.sigma_even_pow_eq_prime_pow_prime_index
#print axioms Strategy.Proofs.weierstrass_prod_ge
#print axioms Strategy.Proofs.geom_tail_sum_inv_lt
#print axioms Strategy.Proofs.narrow_band_abundancy_lb
#print axioms Strategy.Proofs.narrow_band_contra_of_split
#print axioms Strategy.Proofs.narrow_band_no_five_smooth_pred
#print axioms Strategy.Proofs.narrow_band_q_ge_127
#print axioms Strategy.Proofs.dris_narrow_band_record_127_and_10_pow_102
#print axioms Strategy.Proofs.alpha_one_euler_prime_lt_m_of_small_or_five_smooth_gen
#print axioms Strategy.Proofs.alpha_one_sixty_three_mul_p_sq_lt_127_mul_m_sq
#print axioms Strategy.Proofs.odd_perfect_sixty_three_mul_largest_prime_cube_lt_127_mul_n
#print axioms Strategy.Proofs.descartesSpoof_violates_63_127
#print axioms Strategy.Proofs.lock_b_half_factor_pair_val_cap_pure_nat
#print axioms Strategy.Proofs.lock_b_general_alpha_vieta_val_cap_halving_96
#print axioms Strategy.Proofs.resLockBAlphaGe17_card_ge_seven_zero_poly
#print axioms Strategy.Proofs.lock_b_dual_reciprocity_abc_96
#print axioms Strategy.Proofs.resLockBNot3_alpha_ge_13_card_ge_four_zero_poly
#print axioms Strategy.Proofs.resLockBNot3_alpha_ge_21_card_ge_four_zero_poly
#print axioms Strategy.Proofs.descartesSpoof_lockB_general_alpha_card_tight_filter
#print axioms Strategy.Proofs.quarticSym
#print axioms Strategy.Proofs.quarticSym_cast
#print axioms Strategy.Proofs.quarticSym_eq_one_iff_exists_pow_four
#print axioms Strategy.Proofs.quarticChar
#print axioms Strategy.Proofs.jacobiSum
#print axioms Strategy.Proofs.jacobi_norm_and_parity
#print axioms Strategy.Proofs.eq_of_prime_eq_sq_add_sq
#print axioms Strategy.Proofs.jacobi_abs_eq_of_sq_add_sq
#print axioms Strategy.Proofs.legendreSym_odd_sum_two_sq_eq_one
#print axioms Strategy.Proofs.burde_biquadratic_reciprocity
#print axioms Strategy.Proofs.no_non_euler_two_cycle_one_mod_four_of_burde_neg
#print axioms Strategy.Proofs.no_euler_two_cycle_one_mod_four_burde
#print axioms Strategy.Proofs.quarticSym_five_iff
#print axioms Strategy.Proofs.sigma_five_even_prime_one_mod_four_form
#print axioms Strategy.Proofs.euler_five_sigma_prime_one_mod_eight_form
#print axioms Strategy.Proofs.euler_nine_mod_sixteen_biquadratic_bridge
#print axioms Strategy.Proofs.descartes_biquadratic_sigma_filter
#print axioms Strategy.Proofs.sigmaLogWeight
#print axioms Strategy.Proofs.sigmaOutWeight
#print axioms Strategy.Proofs.sigmaInWeight
#print axioms Strategy.Proofs.sigmaForwardProb
#print axioms Strategy.Proofs.sigmaBackwardProb
#print axioms Strategy.Proofs.sigmaRowEntropy
#print axioms Strategy.Proofs.sigmaColEntropy
#print axioms Strategy.Proofs.sigma_discrete_stokes_identity
#print axioms Strategy.Proofs.exists_unique_sigma_hitting_potential
#print axioms Strategy.Proofs.sigma_harmonic_hitting_stokes_law
#print axioms Strategy.Proofs.sigma_backward_rational_hitting_stokes_law
#print axioms Strategy.Proofs.sigma_entropy_conservation_and_cap
#print axioms Strategy.Proofs.descartesSpoof_stokes_spectral_filter
#print axioms Strategy.Proofs.sigmaFlow
#print axioms Strategy.Proofs.bfsBall
#print axioms Strategy.Proofs.bfsLayer
#print axioms Strategy.Proofs.sigmaFlow_cut_balance_nat
#print axioms Strategy.Proofs.sigmaFlow_threshold_attractor
#print axioms Strategy.Proofs.sigma_nonresidue_index_factorization
#print axioms Strategy.Proofs.sigma_branchB_square_closure_le_index
#print axioms Strategy.Proofs.sigma_alpha_one_descartes_breaker
#print axioms Strategy.Proofs.sigma_euler_girth_domination
#print axioms Strategy.Proofs.sigma_euler_two_cycle_of_u_le_v
#print axioms Strategy.Proofs.sigma_cyclotomic_cut_escape_bound
#print axioms Strategy.Proofs.descartesSpoof_cut_balance_breaker
#print axioms Strategy.Proofs.IsMinGenPell
#print axioms Strategy.Proofs.genPellPair
#print axioms Strategy.Proofs.genPell_fundamental_unit_min
#print axioms Strategy.Proofs.genPell_vieta_descent_int
#print axioms Strategy.Proofs.genPell_orbit_complete
#print axioms Strategy.Proofs.genPell_binomial_and_strong_dvd
#print axioms Strategy.Proofs.genPell_strong_dvd
#print axioms Strategy.Proofs.genPell_split_rigidity
#print axioms Strategy.Proofs.genPell_neg_pell_impossible
#print axioms Strategy.Proofs.genPell_split_two_impossible
#print axioms Strategy.Proofs.prime_pow_sub_one_pell_minimal_and_unique
#print axioms Strategy.Proofs.prime_pow_add_one_pell_minimal_and_unique
#print axioms Strategy.Proofs.no_sq_alt_sigma_prime_pow_odd
#print axioms Strategy.Proofs.alt_geom_dvd_and_eval
#print axioms Strategy.Proofs.runge_sigma_two_mul_not_pow
#print axioms Strategy.Proofs.runge_alt_sigma_not_pow
#print axioms Strategy.Proofs.sigma_prime_pow_composite_exp_ne_prime_pow
#print axioms Strategy.Proofs.realQuad_pell_3r_no_even_odd
#print axioms Strategy.Proofs.phi3_phi6_parity_duality_3r
#print axioms Strategy.Proofs.no_odd_pell_four_of_sq_add_one
#print axioms Strategy.Proofs.phi3_phi6_ne_37_mul_sq
#print axioms Strategy.Proofs.descartesSpoof_stormer_runge_filter
#print axioms Strategy.Proofs.sub_two_prod_last_step_gap
#print axioms Strategy.Proofs.sub_two_prod_sylvester_gap
#print axioms Strategy.Proofs.odd_totient_prod_ne_two
#print axioms Strategy.Proofs.odd_cube_inv_telescoping_bound
#print axioms Strategy.Proofs.opn_global_sub_super_two_dichotomy
#print axioms Strategy.Proofs.opn_forced_sub_two_small_euler_and_minFac
#print axioms Strategy.Proofs.descartesSpoof_totient_dichotomy_filter
#print axioms Strategy.Proofs.coprime_mul_eq_125_mul_fourth
#print axioms Strategy.Proofs.quartic_E5_mod32_and_mod4_contra
#print axioms Strategy.Proofs.fermat_descent_E5_quartic
#print axioms Strategy.Proofs.phi10_and_phi5_ne_five_mul_sq
#print axioms Strategy.Proofs.sigma_prime_pow_four_ne_five_pow_mul_sq
#print axioms Strategy.Proofs.opn_alpha_nine_sA_sB_lower_bounds
#print axioms Strategy.Proofs.descartesSpoof_elliptic_E5_filter
#print axioms Strategy.Proofs.omegaOdd
#print axioms Strategy.Proofs.odd_perfect_largest_prime_cube_spectral_gap
#print axioms Strategy.Proofs.largest_prime_cube_lt_two_mul_iff_no_narrow_band
#print axioms Strategy.Proofs.mu_ell_hensel_lift
#print axioms Strategy.Proofs.sigma_even_pow_bucket_gap
#print axioms Strategy.Proofs.narrow_band_bucket_tail_sum_lt
#print axioms Strategy.Proofs.rat_one_add_pow_three_q_le_pow_four
#print axioms Strategy.Proofs.rat_one_add_inv_pow_three_q_gt_sixteen
#print axioms Strategy.Proofs.narrow_band_v_totient_prod_lt_two
#print axioms Strategy.Proofs.sigma_one_prime_pow_mod_of_mod_one
#print axioms Strategy.Proofs.narrow_band_small_prime_mod_cascade
#print axioms Strategy.Proofs.finset_totient_prod_le_of_card
#print axioms Strategy.Proofs.finset_prod_ge_of_card
#print axioms Strategy.Proofs.two_mul_odd_primeFactors_prod_dvd
#print axioms Strategy.Proofs.narrow_band_head_split
#print axioms Strategy.Proofs.narrow_band_omega_odd_q_sub_one_ge_four
#print axioms Strategy.Proofs.dris_narrow_band_record_4621_and_10_pow_175
#print axioms Strategy.Proofs.odd_perfect_largest_prime_cube_of_q_lb
#print axioms Strategy.Proofs.odd_perfect_largest_prime_cube_record_2311
#print axioms Strategy.Proofs.odd_perfect_radical_rank_stratified_records
#print axioms Strategy.Proofs.descartesSpoof_sub_two_totient_filter
#print axioms Strategy.Proofs.CubicEis
#print axioms Strategy.Proofs.isThreePrimary
#print axioms Strategy.Proofs.isPrimary
#print axioms Strategy.Proofs.eis_norm_eq
#print axioms Strategy.Proofs.four_mul_norm_eq
#print axioms Strategy.Proofs.isPrimary_star
#print axioms Strategy.Proofs.eis_isUnit_iff_norm_eq_one
#print axioms Strategy.Proofs.eis_units_classification
#print axioms Strategy.Proofs.prime_four_mul_eq_sq_add_27_sq_unique
#print axioms Strategy.Proofs.omegaPi
#print axioms Strategy.Proofs.phiPi
#print axioms Strategy.Proofs.chiPi
#print axioms Strategy.Proofs.cubicRes
#print axioms Strategy.Proofs.cubicJacobiSum
#print axioms Strategy.Proofs.prime_exists_primary_eisenstein
#print axioms Strategy.Proofs.phiPi_mul
#print axioms Strategy.Proofs.phiPi_chiPi
#print axioms Strategy.Proofs.chiPi_mul
#print axioms Strategy.Proofs.chiPi_cube
#print axioms Strategy.Proofs.phiPi_eq_zero_iff_dvd
#print axioms Strategy.Proofs.chiPi_eq_one_iff
#print axioms Strategy.Proofs.cubicJacobiSum_mul_star
#print axioms Strategy.Proofs.cubicJacobiSum_eq_primary
#print axioms Strategy.Proofs.eisenstein_cubic_reciprocity
#print axioms Strategy.Proofs.williams_rational_cubic_reciprocity
#print axioms Strategy.Proofs.modQ
#print axioms Strategy.Proofs.eisenstein_cubic_reciprocity_inert
#print axioms Strategy.Proofs.gauss_cubic_criterion_two
#print axioms Strategy.Proofs.psi3
#print axioms Strategy.Proofs.psi3_of_isPrimary
#print axioms Strategy.Proofs.chiPi_three_eq
#print axioms Strategy.Proofs.gauss_cubic_criterion_three
#print axioms Strategy.Proofs.narrow_band_ord_q_mod_r
#print axioms Strategy.Proofs.narrow_band_ord_ne_three
#print axioms Strategy.Proofs.narrow_band_ord_eq_five
#print axioms Strategy.Proofs.narrow_band_ord_eq_seven
#print axioms Strategy.Proofs.narrow_band_amortized_ratio_bound
#print axioms Strategy.Proofs.narrow_band_q_mod4_eq3_e_ge_149
#print axioms Strategy.Proofs.narrow_band_q_mod4_eq1_e_ge_128
#print axioms Strategy.Proofs.dris_narrow_band_record_10_pow_1640
#print axioms Strategy.Proofs.descartesSpoof_cyclotomic_sieve_filter
#print axioms Strategy.Proofs.opposite_branch_pair_sq_gt_cube
#print axioms Strategy.Proofs.two_branch_ultrametric_partition
#print axioms Strategy.Proofs.lock_b_half_factor_pair_five_cap
#print axioms Strategy.Proofs.lock_b_half_factor_m_prime_cap_and_flat_kill
#print axioms Strategy.Proofs.multi_level_ultrametric_tournament_bound
#print axioms Strategy.Proofs.sigma_sv1_cycle_cover_impossibility
#print axioms Strategy.Proofs.descartesSpoof_ultrametric_filter
#print axioms Strategy.Proofs.phi3_forced_cubic_nonresidue_two
#print axioms Strategy.Proofs.phi3_forced_cubic_nonresidue_three
#print axioms Strategy.Proofs.phi3_pure_cube_obstruction
#print axioms Strategy.Proofs.opn_sigma_three_out_neighborhood_cubic_law
#print axioms Strategy.Proofs.opn_cubic_disjointness_three_out_neighborhood
#print axioms Strategy.Proofs.opn_not_three_dvd_williams_orientation
#print axioms Strategy.Proofs.descartesSpoof_cubic_reciprocity_filter
#print axioms Strategy.Proofs.burdeSym
#print axioms Strategy.Proofs.burdeSym_eq_legendreSym
#print axioms Strategy.Proofs.sigma_exact_forward_potential_dvd
#print axioms Strategy.Proofs.non_todd_euler_part_lt_su2
#print axioms Strategy.Proofs.sigma_exact_backward_potential_dvd
#print axioms Strategy.Proofs.pure_u_preimages_val_bound
#print axioms Strategy.Proofs.euler_two_sylow_projection_and_91pct_escape_bridge
#print axioms Strategy.Proofs.sigma_burde_row_conservation
#print axioms Strategy.Proofs.sigma_burde_global_cohomology_of_V3_empty
#print axioms Strategy.Proofs.descartesSpoof_two_sylow_and_burde_filter
#print axioms Strategy.Proofs.RealQuadField
#print axioms Strategy.Proofs.realQuadClassNumber
#print axioms Strategy.Proofs.not_isSquare_natCast_of_squarefree
#print axioms Strategy.Proofs.realQuadClassNumber_eq
#print axioms Strategy.Proofs.realQuad_genus_of_genPell
#print axioms Strategy.Proofs.no_alt_sigma_eq_ell_sq_of_odd_pow_ge_three
#print axioms Strategy.Proofs.opn_alpha_ge_five_sB_lower_bound_and_composite_s
#print axioms Strategy.Proofs.opn_simultaneous_imag_real_quad_coupling
#print axioms Strategy.Proofs.descartesSpoof_realQuad_genus_filter
#print axioms Strategy.Proofs.narrow_band_omega_odd_q_sub_one_ge_five
#print axioms Strategy.Proofs.odd_perfect_largest_prime_cube_world_record
#print axioms Strategy.Proofs.odd_perfect_largest_prime_cube_43891_record
#print axioms Strategy.Proofs.odd_perfect_narrow_band_lower_bound_of_e_and_q_43891
#print axioms Strategy.Proofs.odd_perfect_narrow_band_10_pow_3565_of_e_ge_128
#print axioms Strategy.Proofs.dris_narrow_band_record_78541_and_10_pow_240
#print axioms Strategy.Proofs.odd_perfect_narrow_band_10_pow_234
#print axioms Strategy.Proofs.four_term_sigma_pivot_identity_and_coprime
#print axioms Strategy.Proofs.four_term_minimal_exception_e0_two_two_sevenths
#print axioms Strategy.Proofs.odd_perfect_largest_prime_four_thirteenths_of_abc_and_minimal_four_term
#print axioms Strategy.Proofs.logCanonical_self_intersection_pos
#print axioms Strategy.Proofs.lock_c_structural_wall_2_closed_of_hirzebruch_vojta_and_jrb
#print axioms Strategy.Proofs.odd_perfect_largest_prime_four_thirteenths_global_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.prod_primeDiscOf_eq_fundDisc
#print axioms Strategy.Proofs.card_fourTorsion_eq_twoTorsion_mul_sq_inter
#print axioms Strategy.Proofs.opn_grh_littlewood_class_group_bounds
#print axioms Strategy.Proofs.sigma_six_involution_elliptic_splitting
#print axioms Strategy.Proofs.opn_exp_three_prime_count_bound_of_uniform_mordell
#print axioms Strategy.Proofs.freyCurve_c4_c6_Delta
#print axioms Strategy.Proofs.opn_lock_b_euler_exponent_smooth_of_sB_bound
#print axioms Strategy.Proofs.card_cyclotomicRootSet_eq
#print axioms Strategy.Proofs.opn_cubic_in_degree_barrier
#print axioms Strategy.Proofs.radical_prod_mul_shared_lt
#print axioms Strategy.Proofs.opn_biregular_four_two_chain_bounded_of_jrb
#print axioms Strategy.Proofs.legendre_ternary_exists_primitive_sol
#print axioms Strategy.Proofs.legendre_two_sq_exists_primitive_sol
#print axioms Strategy.Proofs.hirzebruch_e0_two_full_cube_powerful_direct_zero_poly_kill
#print axioms Strategy.Proofs.lock_c_omega_three_hirzebruch_e0_two_and_ge_three_master
#print axioms Strategy.Proofs.opn_sigma_edge_maximal_power_residue
#print axioms Strategy.Proofs.prime_four_mul_eq_sq_add_27_sq
#print axioms Strategy.Proofs.opn_euler_prime_ge_61_of_three_in_preimages
#print axioms Strategy.Proofs.imagQuad_four_dvd_classNumber_of_prime_mod_eight_eq_one
#print axioms Strategy.Proofs.imagQuad_two_pow_ramified_dvd_of_qr_splitting
#print axioms Strategy.Proofs.opn_lock_b_redei_legendre_unconditional
#print axioms Strategy.Proofs.hirzebruch_h1_unbounded_g_radical_atlas_all_f
#print axioms Strategy.Proofs.hirzebruch_h1_unbounded_g_euler_prime_atlas
#print axioms Strategy.Proofs.four_term_minimal_exception_h1_unbounded_g_atlas
#print axioms Strategy.Proofs.opn_lock_b_five_dvd_k_phi10_conic_splitting
#print axioms Strategy.Proofs.opn_lock_b_seven_dvd_k_phi14_elliptic_splitting
#print axioms Strategy.Proofs.hilbert_product_formula
#print axioms Strategy.Proofs.hilbertSym_eq_one_of_conic_sol
#print axioms Strategy.Proofs.opn_p_mod_eight_eq_five_sB_has_non_preimage
#print axioms Strategy.Proofs.voight_and_descartes_brauer_hilbert_separation
#print axioms Strategy.Proofs.odd_perfect_categorical_bridges_unconditional_master
#print axioms Strategy.Proofs.odd_perfect_categorical_bridges_conditional_master
#print axioms Strategy.Proofs.descartes_and_voight_categorical_bridges_master_filter
#print axioms Strategy.Proofs.M₁
#print axioms Strategy.Proofs.chi3
#print axioms Strategy.Proofs.log_factorial_bounds
#print axioms Strategy.Proofs.sum_prime_log_div_mul_pred_lt
#print axioms Strategy.Proofs.mertens_first_bounds
#print axioms Strategy.Proofs.abel_mertens_sum_inv_upper
#print axioms Strategy.Proofs.mertens_second_upper
#print axioms Strategy.Proofs.abs_sum_chi3_mul_antitone_le
#print axioms Strategy.Proofs.mertens_mod3_two_upper
#print axioms Strategy.Proofs.odd_perfect_norton_quadratic
#print axioms Strategy.Proofs.odd_perfect_not_three_dvd_quartic_dichotomy
#print axioms Strategy.Proofs.odd_perfect_tierC_exponential_euler_pinch_and_high_exp_tradeoff
#print axioms Strategy.Proofs.descartesSpoof_mertens_norton_filter
#print axioms Strategy.Proofs.dris_narrow_band_world_record_10_pow_3759
#print axioms Strategy.Proofs.odd_perfect_largest_prime_cube_spectral_gap_with_10_pow_3759
#print axioms Strategy.Proofs.opn_alpha_five_to_twentythree_complete_closure
#print axioms Strategy.Proofs.descartesSpoof_moonshot_synergy_filter
#print axioms Strategy.Proofs.sigma_prime_pow_lt_two_mul_pow
#print axioms Strategy.Proofs.iso_scalar_omega_le_and_lt_two_max
#print axioms Strategy.Proofs.iso_scalar_cyclotomic_max_barrier
#print axioms Strategy.Proofs.iso_scalar_multicolor_max_barrier
#print axioms Strategy.Proofs.iso_scalar_dyadic_bandwidth_peeling
#print axioms Strategy.Proofs.opn_uniform_exp_ell_avalanche
#print axioms Strategy.Proofs.opn_two_prime_exp_forced_bipartite
#print axioms Strategy.Proofs.wall1_peeling_avalanche_antispoof_filter
#print axioms Strategy.Proofs.directed_indegree_radical_compression
#print axioms Strategy.Proofs.iso_scalar_sigma_valuation_le_two_of_abc
#print axioms Strategy.Proofs.isoscalar_bipartite_excess_kill_of_jrb
#print axioms Strategy.Proofs.iso_scalar_shared_square_kill_of_jrb_rank2
#print axioms Strategy.Proofs.opn_isoscalar_asymmetric_exp_bipartite_kill_of_abc_jrb
#print axioms Strategy.Proofs.directed_two_core_scale_free_kill_of_jrb
#print axioms Strategy.Proofs.directed_excess_wide_band_kill_of_jrb
#print axioms Strategy.Proofs.lock_c_omega_three_eq2_uniform_g_rad_bound_48
#print axioms Strategy.Proofs.lock_c_omega_three_qmin_total_zero_poly_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_three_qmax_e0_three_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.resLockC_gt1_omega_three_qmax_e0_three_closed_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.lock_c_omega_three_e0_ne_two_total_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.lock_c_omega_three_zero_poly_hirzebruch_collapse_master
#print axioms Strategy.Proofs.descartes_and_voight_lock_c_omega3_hirzebruch_filter
#print axioms Strategy.Proofs.hirzebruch_vojta_unbounded_g_v_pinch_and_H1_radical_atlas_zero_poly
#print axioms Strategy.Proofs.not_three_dvd_s_coprime_decomp
#print axioms Strategy.Proofs.slice_ii_not3_total_finite_of_truncated_vojta
#print axioms Strategy.Proofs.slice_ii_not3_total_finite_of_effective_abc_alone
#print axioms Strategy.Proofs.slice_ii_not3_direct_false_of_effective_abc_and_ochem_rao
#print axioms Strategy.Proofs.tier_C_slice_ii_unbounded_g_hirzebruch_vojta_crush
#print axioms Strategy.Proofs.tier_C_slice_i_unconditional_sqrt_and_slice_iii_case1b_half_plus_delta
#print axioms Strategy.Proofs.descartes_and_voight_radical_wall_half_filter
#print axioms Strategy.Proofs.pattern_A_q_adic_bound
#print axioms Strategy.Proofs.monomial_prime_power_ne_zero
#print axioms Strategy.Proofs.binomial_poly_coord_bounded
#print axioms Strategy.Proofs.deg_one_poly_all_active_coords_bounded
#print axioms Strategy.Proofs.deg_two_with_pure_square_bounded
#print axioms Strategy.Proofs.nonzero_const_term_min_coord_bounded
#print axioms Strategy.Proofs.mvPolynomial_fin3_trinomial_all_active_coords_bounded_of_effective_abc
#print axioms Strategy.Proofs.mvPolynomial_fin3_le_three_terms_elim_of_effective_abc
#print axioms Strategy.Proofs.mvPolynomial_fin2_le_three_terms_elim_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_three_trinomial_poly_elim_of_effective_abc
#print axioms Strategy.Proofs.sharpnessTrinomialThreeThreeThree_witness
#print axioms Strategy.Proofs.gapPolyTwoVar_ne_zero
#print axioms Strategy.Proofs.gapPolyTwoVar_vanishes_on_cube_gap
#print axioms Strategy.Proofs.zhangPoly_ne_zero
#print axioms Strategy.Proofs.blackbox_two_var_poly_elim_refuted_by_bounded_prime_gaps
#print axioms Strategy.Proofs.blackbox_two_var_poly_elim_imp_finite_twin_primes
#print axioms Strategy.Proofs.threeAPPolyThreeVar_ne_zero
#print axioms Strategy.Proofs.threeAPPolyThreeVar_vanishes_on_cube_3AP
#print axioms Strategy.Proofs.blackbox_three_var_poly_elim_refuted_by_van_der_corput
#print axioms Strategy.Proofs.ce5_smooth_shifted_cyclotomic_chain_defeats_poly_free_jrb
#print axioms Strategy.Proofs.not_poly_free_jrb_dim2_at_one_eighteenth
#print axioms Strategy.Proofs.concrete_witnesses_and_descartes_anti_spoof_filter
#print axioms Strategy.Proofs.same_branch_two_pow_dvd_sub
#print axioms Strategy.Proofs.single_branch_telescoping_factorial_bound
#print axioms Strategy.Proofs.two_branch_telescoping_factorial_bound
#print axioms Strategy.Proofs.two_branch_telescoping_empty_safe
#print axioms Strategy.Proofs.lockB_cofactor_Uout_master_pure_nat
#print axioms Strategy.Proofs.lockB_no_length_two_path_obstruction_pure_nat
#print axioms Strategy.Proofs.not_dvd_half_add_one_of_dvd_phi3_odd_primes
#print axioms Strategy.Proofs.resLockBAlphaGe17_F1_F2_halved_val_cap_96
#print axioms Strategy.Proofs.resLockBAlphaGe17_both_half_factors_nonempty
#print axioms Strategy.Proofs.lockB_k2_euler_single_prime_jrb
#print axioms Strategy.Proofs.lockB_k2_edge_jrb
#print axioms Strategy.Proofs.lockB_k3_path_jrb
#print axioms Strategy.Proofs.descartes_and_p1801_lockB_filter
#print axioms Strategy.Proofs.tau_le_const_mul_rpow
#print axioms Strategy.Proofs.prime_mem_order_bucket_of_dvd_sigma
#print axioms Strategy.Proofs.bucket_prod_le_min_bounds
#print axioms Strategy.Proofs.log_radical_sigma_prime_pow_le_order_split
#print axioms Strategy.Proofs.opn_exponent_and_largest_prime_two_thirds_of_abc
#print axioms Strategy.Proofs.finite_m_smooth_opn_lt_two_thirds_of_abc
#print axioms Strategy.Proofs.opn_bounded_tau_largest_prime_loglog_sq_of_pasten
#print axioms Strategy.Proofs.descartesSpoof_cyclotomic_order_anti_spoof
#print axioms Strategy.Proofs.mem_allowedClassesSmooth
#print axioms Strategy.Proofs.mem_allowedClassesSmooth_iff_castHom
#print axioms Strategy.Proofs.card_allowedClassesSmooth_div_totient_le
#print axioms Strategy.Proofs.opn_smooth_mem_allowedClasses
#print axioms Strategy.Proofs.log_le_eight_mul_rpow_one_eighth
#print axioms Strategy.Proofs.grh_ap_euler_prod_lt
#print axioms Strategy.Proofs.grh_slab_prime_recip_sum_le
#print axioms Strategy.Proofs.explicit_grh_smooth_super_norton
#print axioms Strategy.Proofs.explicit_grh_super_norton_bridge_exists
#print axioms Strategy.Proofs.super_norton_concentration_of_grh
#print axioms Strategy.Proofs.super_norton_high_exp_count_of_grh
#print axioms Strategy.Proofs.finite_opn_of_grh_poly_omega_and_smooth_exp
#print axioms Strategy.Proofs.finite_opn_of_grh_sharp_quadratic_spread
#print axioms Strategy.Proofs.finite_opn_of_grh_spread_lt_two
#print axioms Strategy.Proofs.opn_non_tierC_superexp_euler_prime_unconditional
#print axioms Strategy.Proofs.finite_opn_non_tierC_superexp_euler_prime_unconditional
#print axioms Strategy.Proofs.opn_poly_spread_regime_two_forces_small_emin
#print axioms Strategy.Proofs.descartes_grh_super_norton_anti_spoof
#print axioms Strategy.Proofs.wall_one_global_zero_poly_prime_corridor_and_discharged_grh_trilemma
#print axioms Strategy.Proofs.wall_one_campaign_unconditional_master
#print axioms Strategy.Proofs.wall_one_campaign_conditional_master
#print axioms Strategy.Proofs.wall_one_campaign_antispoof_master
#print axioms Strategy.Proofs.sigma_prime_pow_lt_add_two_pow
#print axioms Strategy.Proofs.minFac_ne_euler_prime
#print axioms Strategy.Proofs.opn_out_neighbors_gt_implies_bigOmega_sigma_lt
#print axioms Strategy.Proofs.minFac_omega_sigma_lt_two_mul_e
#print axioms Strategy.Proofs.minFac_exp_two_sigma_prime
#print axioms Strategy.Proofs.no_out_regular_sigma_graph_opn
#print axioms Strategy.Proofs.opn_bigOmega_conservation_law
#print axioms Strategy.Proofs.opn_zero_m_omega_defect_cunningham_pinning
#print axioms Strategy.Proofs.norm_M_dirichlet_le
#print axioms Strategy.Proofs.mertens_mod7_one_upper
#print axioms Strategy.Proofs.mertens_mod11_one_upper
#print axioms Strategy.Proofs.mertens_mod8_five_upper
#print axioms Strategy.Proofs.bipartite_mertens_scale_spread
#print axioms Strategy.Proofs.mod8_five_mertens_scale_spread
#print axioms Strategy.Proofs.descartes_and_voight_monster_kill_filter
#print axioms Strategy.Proofs.abel_mertens_sum_inv_lower
#print axioms Strategy.Proofs.mertens_prog_lower
#print axioms Strategy.Proofs.mertens_mod_odd_prime_one_bounds
#print axioms Strategy.Proofs.selberg_L_rankin_lower_bound_general
#print axioms Strategy.Proofs.opn_odd_prime_dvd_exp_succ_selberg_card_le_of_mertens
#print axioms Strategy.Proofs.opn_odd_prime_dvd_exp_succ_selberg_card_le
#print axioms Strategy.Proofs.psUpTo_prime_odd
#print axioms Strategy.Proofs.unconditional_smooth_super_norton_superpoly
#print axioms Strategy.Proofs.super_norton_concentration_unconditional
#print axioms Strategy.Proofs.unconditional_super_norton_high_exp_norton_scale
#print axioms Strategy.Proofs.finite_opn_of_poly_spread_or_omega_and_smooth_exp_unconditional
#print axioms Strategy.Proofs.unconditional_bounded_m_exp_superpoly_and_poly_spread_finite
#print axioms Strategy.Proofs.super_polynomial_max_exp_of_few_high_exp_unconditional
#print axioms Strategy.Proofs.subquadratic_high_exp_pasten_spread_or_local_radical_zero_grh
#print axioms Strategy.Proofs.super_norton_abc_component_radical_dichotomy_zero_grh
#print axioms Strategy.Proofs.super_norton_abc_spread_degree_trilemma_zero_grh
#print axioms Strategy.Proofs.norton_scale_abc_high_radical_count_zero_grh
#print axioms Strategy.Proofs.finite_opn_quad_spread_PS_or_p1_rough_of_jointRadical
#print axioms Strategy.Proofs.descartesSpoof_all_odd_prime_selberg_anti_spoof
#print axioms Strategy.Proofs.opn_plus_one_mod_sixteen_sB_congruence
#print axioms Strategy.Proofs.opn_alpha_ge_five_mod_sixteen_sB_upgrade
#print axioms Strategy.Proofs.prime_dvd_p_add_one_of_alt_sigma_eq_ell_sq
#print axioms Strategy.Proofs.legendreSym_eq_one_of_dvd_pow_sub_one
#print axioms Strategy.Proofs.opn_alpha_33_81_145_forced_anatomy
#print axioms Strategy.Proofs.opn_alpha_ge_five_sB_mod8_general_prime_upgrade
#print axioms Strategy.Proofs.opn_alpha_five_to_173_unconditional_closure
#print axioms Strategy.Proofs.opn_alpha_ge_five_sB_effective_abc_bound
#print axioms Strategy.Proofs.descartes_voight_alpha_mod16_filter
#print axioms Strategy.Proofs.log_tau_le_wigert_explicit
#print axioms Strategy.Proofs.omega_le_eight_log_rad_div_loglog
#print axioms Strategy.Proofs.baker_explicit_abc_one_plus_o_one
#print axioms Strategy.Proofs.effective_abc_of_baker_explicit_abc
#print axioms Strategy.Proofs.opn_subpoly_three_halves_all_exp_of_abc
#print axioms Strategy.Proofs.opn_subpoly_three_halves_all_exp_of_baker_abc
#print axioms Strategy.Proofs.reducedTau_prime_pow
#print axioms Strategy.Proofs.reducedTau_two_mul_prime_pow
#print axioms Strategy.Proofs.geom_sum_min_prime_pow_le_four_sqrt
#print axioms Strategy.Proofs.log_radical_prod_sigma_same_L_le_reduced_tau_split
#print axioms Strategy.Proofs.opn_reduced_tau_exact_three_halves_of_abc
#print axioms Strategy.Proofs.opn_reduced_tau_log_little_o_three_halves_of_jointRadical
#print axioms Strategy.Proofs.finite_reduced_tau_critical_two_thirds_opn_of_jointRadical
#print axioms Strategy.Proofs.finite_prime_pow_exp_critical_two_thirds_opn_of_jointRadical
#print axioms Strategy.Proofs.descartesSpoof_baker_wigert_reduced_tau_anti_spoof
#print axioms Strategy.Proofs.exists_inj_mvPolynomial_aeval_ne_zero
#print axioms Strategy.Proofs.abc_one_of_jointRadicalBound
#print axioms Strategy.Proofs.log_radical_prod_sigma_same_L_le_order_split
#print axioms Strategy.Proofs.opn_frequent_exponent_cap_of_jointRadicalBound
#print axioms Strategy.Proofs.opn_bounded_tau_log_little_o_three_halves_of_jointRadical
#print axioms Strategy.Proofs.finite_bounded_tau_critical_two_thirds_opn_of_jointRadical
#print axioms Strategy.Proofs.opn_quad_spread_p1_rough_card_and_recip_of_jointRadical
#print axioms Strategy.Proofs.descartesSpoof_joint_radical_critical_anti_spoof
#print axioms Strategy.Proofs.iso_scalar_multicolor_dyadic_peeling_sharp
#print axioms Strategy.Proofs.iso_scalar_dyadic_bandwidth_peeling_sharp
#print axioms Strategy.Proofs.iso_scalar_peeling_base_lt_pow_two
#print axioms Strategy.Proofs.iso_scalar_mixed_exp_shared_square_kill_of_jrb_rank2
#print axioms Strategy.Proofs.opn_polyband_leaking_cascade_kill_of_abc_jrb
#print axioms Strategy.Proofs.opn_polyband_leaking_cascade_abundancy_vanish
#print axioms Strategy.Proofs.opn_global_top_shell_kcolor_rigidity_of_abc_jrb
#print axioms Strategy.Proofs.opn_global_top_shell_superadditive_kill
#print axioms Strategy.Proofs.opn_global_top_shell_tripartite_6_10_12_rigidity
#print axioms Strategy.Proofs.leaking_cascade_top_shell_antispoof_filter
#print axioms Strategy.Proofs.sqfreeS_prod_mul_p_sq_sub_one_lt_pure_nat
#print axioms Strategy.Proofs.lockB_flat_val_one_full_sqfreeS_impossible_pure_nat
#print axioms Strategy.Proofs.lockB_sinkless_and_cycle_closure_pure_nat
#print axioms Strategy.Proofs.single_prime_phi3_abc_lower
#print axioms Strategy.Proofs.single_branch_record_telescoping_pure_nat
#print axioms Strategy.Proofs.record_telescoping_abc_master
#print axioms Strategy.Proofs.lockB_small_p_card_sublinear_pure_nat
#print axioms Strategy.Proofs.lockB_small_p_card_sublinear_abc
#print axioms Strategy.Proofs.lockB_no_length_two_path_closed_zero_poly_abc
#print axioms Strategy.Proofs.lockB_no_length_L_walk_closed_zero_poly_abc
#print axioms Strategy.Proofs.lockB_k2_two_cycle_jrb
#print axioms Strategy.Proofs.lockB_all_cycles_small_valuation_jrb
#print axioms Strategy.Proofs.lockB_functional_graph_four_way_cover_pure_nat
#print axioms Strategy.Proofs.lockB_bounded_val_or_bounded_indeg_finite_jrb
#print axioms Strategy.Proofs.resLockBNot3_bounded_val_or_bounded_indeg_finite_jrb
#print axioms Strategy.Proofs.resLockBAlphaGe17_bounded_val_or_bounded_indeg_finite_jrb
#print axioms Strategy.Proofs.descartes_and_p1801_record_telescoping_filter
#print axioms Strategy.Proofs.jointRadicalBoundAt_of_stmt
#print axioms Strategy.Proofs.lockB_good_edge_val_collapse_zero_poly_k2
#print axioms Strategy.Proofs.lockB_fixed_k3_high_indeg_annih_and_kill_zero_poly
#print axioms Strategy.Proofs.lockB_good_twocycles_zero_poly_annihilation_k2
#print axioms Strategy.Proofs.descartes_and_p1801_interwall_synergy_filter
#print axioms Strategy.Proofs.mvPolyEvalFirst_aeval
#print axioms Strategy.Proofs.mvPolynomial_eval_first_inv_ne_zero_of_gt
#print axioms Strategy.Proofs.lockB_euler_all_but_D_primes_zero_poly_jrb
#print axioms Strategy.Proofs.lockB_kstar_radical_compression_pure_nat
#print axioms Strategy.Proofs.lockB_kstar_zero_poly_jrb_and_high_indeg_collapse
#print axioms Strategy.Proofs.lockB_k2_bad_edges_bounded_deg_zero_poly
#print axioms Strategy.Proofs.descartes_and_p1801_schwartz_zippel_lockB_filter
#print axioms Strategy.Proofs.rad_le_of_dvd_pow_lc53
#print axioms Strategy.Proofs.abc_nat_pow_of_rad_le_lc53
#print axioms Strategy.Proofs.abc240_pow_of_rad_le_lc53
#print axioms Strategy.Proofs.nineteen_lt_K_240_lc53
#print axioms Strategy.Proofs.const_mul_K_pow_lt_lc53
#print axioms Strategy.Proofs.elim_pow_lc53
#print axioms Strategy.Proofs.p_pow_alpha_lt_of_scaled_lc53
#print axioms Strategy.Proofs.euler_abc_240_s_bound_lc53
#print axioms Strategy.Proofs.euler_abc_240_sA_bound_lc53
#print axioms Strategy.Proofs.euler_abc_240_sB_bound_lc53
#print axioms Strategy.Proofs.sigma_even_abc_240_lc53
#print axioms Strategy.Proofs.two_pow_241_lt_K240_pow_61_lc53
#print axioms Strategy.Proofs.phi3_eq_prime_pow_ge3_abc240_lc53
#print axioms Strategy.Proofs.k_pow_ten_le_lc53
#print axioms Strategy.Proofs.not_nine_dvd_quad_pm_self_add_one_lc53
#print axioms Strategy.Proofs.no_sq_sigma_three_even_pow_eq_one_mod_four
#print axioms Strategy.Proofs.lte_alt_pow_odd_prime
#print axioms Strategy.Proofs.opn_alpha_ge_five_exists_small_index_prime
#print axioms Strategy.Proofs.dual_modulus_pow_cap_u2a
#print axioms Strategy.Proofs.mod_p_phi3_cap_u2b
#print axioms Strategy.Proofs.quad_factor_cap_u2c
#print axioms Strategy.Proofs.half_add_one_e2_cap_u2d
#print axioms Strategy.Proofs.alpha5_quartic_e2_cap_u2e
#print axioms Strategy.Proofs.lock_c_alpha_ge_nine_omega_three_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_alpha_ge_five_general_k_large_emax_closed_of_effective_abc
#print axioms Strategy.Proofs.descartes_and_voight_alpha_ge5_omega3_engine_filter
#print axioms Strategy.Proofs.not_isSquare_phi3
#print axioms Strategy.Proofs.no_v_prime_sigma_eq_euler_prime_alpha_five
#print axioms Strategy.Proofs.lock_c_alpha_five_omega_s_two_omega3_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_alpha_five_omega_s_three_e3_one_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_alpha_five_omega_s_three_e3_ge_two_closed_of_hirzebruch_vojta
#print axioms Strategy.Proofs.lock_c_alpha_ge_five_omega_three_total_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.lock_c_all_alpha_omega_le_three_total_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.descartes_and_voight_alpha_ge5_omega3_total_filter
#print axioms Strategy.Proofs.lock_c_omega_four_all_g_q1_q2_both_hit_and_q2_ndvd_closed_of_abc
#print axioms Strategy.Proofs.lock_c_omega_four_pocket1_q4_e4_one_two_hit_of_four_term_abc
#print axioms Strategy.Proofs.lock_c_omega_four_pocket1_q4_g1_bounded_triple_closed_of_abc
#print axioms Strategy.Proofs.lock_c_omega_four_pocket2c_q3_anatomy_and_two_hit_closed
#print axioms Strategy.Proofs.descartes_and_voight_omega4_final_pockets_filter
#print axioms Strategy.Proofs.gb_g1_elim_q0
#print axioms Strategy.Proofs.lock_c_parametric_k_qmax_g1_k_add_two_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_g1_q3_e3_ge3_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_g1_q3_e3_two_e2_ge4_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_g1_qmax_e0_two_collapse_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_qmax_e0_four_all_g_collapse_zero_poly
#print axioms Strategy.Proofs.lock_c_omega_four_all_g_q1_e3_two_e2_ge3_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_g1_q2_e3_two_e2_ge3_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_g1_master_synthesis
#print axioms Strategy.Proofs.descartes_and_voight_omega4_g1_e0_four_filter
#print axioms Strategy.Proofs.lock_c_general_k_bounded_non_star_index_sum_closed_of_abc
#print axioms Strategy.Proofs.lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc
#print axioms Strategy.Proofs.lock_c_general_k_two_unbounded_exps_forced_of_abc
#print axioms Strategy.Proofs.lock_c_parametric_k_qmax_g1_k_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_parametric_k_qmax_3k_sub_6_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.lock_c_omega_four_all_g_q1_q2_e3_ge2_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_all_g_q3_e3_ge3_closed_zero_poly
#print axioms Strategy.Proofs.lock_c_omega_four_all_g_q4_e4_two_e3_ge2_closed_zero_poly
#print axioms Strategy.Proofs.lock_c_omega_four_g1_q3_e3_ge2_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_g1_nuclear_master_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_all_g_nuclear_master_zero_poly
#print axioms Strategy.Proofs.descartes_and_voight_omega4_nuclear_closure_filter
#print axioms Strategy.Proofs.phi3_reciprocal_no_sq_dvd_pure_nat
#print axioms Strategy.Proofs.lock_c_omega_four_q3_e0_ge11_zero_poly_of_abc
#print axioms Strategy.Proofs.lock_c_omega_four_q3_e0_ge6_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.lock_c_omega_four_qmin_e3_two_and_nonrecip_zero_poly_abc
#print axioms Strategy.Proofs.lock_c_omega_four_qmin_recip_q1_3_or_ndvd_total_zero_poly_abc
#print axioms Strategy.Proofs.descartes_and_voight_omega4_qmin_q3_filter
#print axioms Strategy.Proofs.hv_elim_g_general_k
#print axioms Strategy.Proofs.lock_c_parametric_k_qmax_3k_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.lock_c_omega_four_qmax_e0_ge5_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.lock_c_omega_four_qmax_e0_four_collapse_zero_poly
#print axioms Strategy.Proofs.lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_q1_q2_e3_ge3_closed_of_effective_abc
#print axioms Strategy.Proofs.lock_c_omega_four_m_matrix_all_orderings_zero_poly_master
#print axioms Strategy.Proofs.descartes_and_voight_omega4_hirzebruch_filter
#print axioms Strategy.Proofs.micro_pocket_q0_lt_q1_pow_two_c
#print axioms Strategy.Proofs.micro_pocket_branch1_not_r_dvd_s_closed
#print axioms Strategy.Proofs.sigma_prime_pow_eq_prime_pow_ge2_abc48
#print axioms Strategy.Proofs.goormaghtigh_even_ge2_abc12
#print axioms Strategy.Proofs.micro_pocket_branch2_r_dvd_s_closed
#print axioms Strategy.Proofs.lock_c_omega_three_total_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.lock_c_omega_le_three_total_zero_poly_of_hirzebruch_vojta
#print axioms Strategy.Proofs.descartes_and_voight_omega3_total_closure_filter
#print axioms Strategy.Proofs.phi_prime_mod_sq_eq_ell
#print axioms Strategy.Proofs.prime_dvd_phi_prime_mod_one
#print axioms Strategy.Proofs.opn_mod_ell_one_card_le_val
#print axioms Strategy.Proofs.opn_mod_ell_card_and_prod_conservation
#print axioms Strategy.Proofs.opn_mod3_omega_bigOmega_log_and_uniform_exp
#print axioms Strategy.Proofs.opn_omega_bigOmega_log_le_of_abc_and_Hne2
#print axioms Strategy.Proofs.finite_m_smooth_opn_gt_two_thirds_of_abc_and_sublinear_Hne2
#print axioms Strategy.Proofs.finite_m_smooth_k_restrained_opn_lt_two_of_abc
#print axioms Strategy.Proofs.descartesSpoof_mod3_conservation_anti_spoof
#print axioms Strategy.Proofs.opn_subpoly_three_halves_all_exp_of_jointRadical
#print axioms Strategy.Proofs.opn_reduced_tau_partial_sum_little_o_three_halves_of_jointRadical
#print axioms Strategy.Proofs.finite_sublinear_high_reduced_tau_critical_two_thirds_of_jointRadical
#print axioms Strategy.Proofs.opn_critical_two_thirds_triple_extremal_concentration_of_jointRadical
#print axioms Strategy.Proofs.opn_unbounded_ell_power_conservation_pure_nat
#print axioms Strategy.Proofs.opn_not_dvd_ell_unbounded_divisible_omega_conservation_pure_nat
#print axioms Strategy.Proofs.opn_unbounded_ell_power_log_wall_uniform_of_abc
#print axioms Strategy.Proofs.finite_unbounded_ell_power_gt_two_thirds_uniform_of_abc
#print axioms Strategy.Proofs.finite_not_dvd_ell_unbounded_ell_power_gt_two_thirds_uniform_of_abc
#print axioms Strategy.Proofs.finite_not_dvd_ell_unbounded_divisible_gt_two_thirds_of_abc
#print axioms Strategy.Proofs.descartes_and_model_m3_antispoof_filter
#print axioms Strategy.Proofs.opn_no_monochromatic_edge_of_not_prime_dvd_succ
#print axioms Strategy.Proofs.opn_no_monochromatic_edge_of_minFac_gt
#print axioms Strategy.Proofs.opn_monochromatic_hit_ell_avalanche_multi_level
#print axioms Strategy.Proofs.opn_local_exponent_two_thirds_of_abc
#print axioms Strategy.Proofs.opn_monochromatic_core_card_and_escape_of_abc
#print axioms Strategy.Proofs.opn_monochromatic_upper_half_abundancy_vanish_and_finite_of_abc
#print axioms Strategy.Proofs.opn_monochromatic_fourth_root_band_sub_log2_of_abc
#print axioms Strategy.Proofs.monochromatic_core_abc_antispoof_filter
#print axioms Strategy.Proofs.opn_isoscalar_omega_conservation_forces_alpha_gt_two_E
#print axioms Strategy.Proofs.opn_alpha_one_no_isoscalar_pure_nat
#print axioms Strategy.Proofs.iso_scalar_subgraph_injection_lower_bound
#print axioms Strategy.Proofs.mertens_mod5_one_upper
#print axioms Strategy.Proofs.mertens_mod13_one_upper
#print axioms Strategy.Proofs.opn_bounded_exp_congruence_outside_euler_pure_nat
#print axioms Strategy.Proofs.tripartite_6_10_12_mertens_scale_spread
#print axioms Strategy.Proofs.fourcolor_4_6_10_12_mertens_scale_spread
#print axioms Strategy.Proofs.multicolor_omega_mertens_antispoof_filter
#print axioms Strategy.Proofs.overnight_global_zero_poly_prime_corridor_three_tenths_and_subpoly_two_thirds
#print axioms Strategy.Proofs.overnight_zero_grh_super_norton_and_all_alpha_lock_c_flat_upgrade
#print axioms Strategy.Proofs.overnight_walls_breakthrough_unconditional_master
#print axioms Strategy.Proofs.overnight_walls_breakthrough_conditional_master
#print axioms Strategy.Proofs.overnight_walls_breakthrough_antispoof_master
#print axioms Strategy.Proofs.int_sum_four_split_or_primitive
#print axioms Strategy.Proofs.mvPolynomial_fink_card_four_elim_of_four_term_abc
#print axioms Strategy.Proofs.mvPolynomial_fin3_le_four_terms_elim_of_abc_and_four_term_abc
#print axioms Strategy.Proofs.mvPolynomial_fink_card_four_codim2_dichotomy_of_minimal_four_term
#print axioms Strategy.Proofs.diagonal_quadrinomial_unconditional_finite
#print axioms Strategy.Proofs.gapPolyTwoVar_vanishes_iff_gap
#print axioms Strategy.Proofs.threeAPPolyThreeVar_vanishes_iff_3AP
#print axioms Strategy.Proofs.gapPolyTwoVar_fixed_exp_sigma_edge_unconditional_bound
#print axioms Strategy.Proofs.zhangPoly_unconditional_whitebox_kill_on_opn_omega3
#print axioms Strategy.Proofs.threeAPPolyThreeVar_unbounded_exp_midpoint_obstruction
#print axioms Strategy.Proofs.threeAPPolyThreeVar_impossible_on_opn_omega3_e1
#print axioms Strategy.Proofs.sharpnessTrinomialThreeThreeThree_ne_zero_on_odd_primes
#print axioms Strategy.Proofs.descartes_and_voight_quadrinomial_whitebox_filter
#print axioms Strategy.Proofs.slice_iii_case1b_exact_balance_and_S11_card_le
#print axioms Strategy.Proofs.slice_iii_case1b_three_dvd_gap_cutoff_r_lt
#print axioms Strategy.Proofs.slice_iii_case1b_three_dvd_bounded_S11_and_e3_zero_poly_finite
#print axioms Strategy.Proofs.slice_iii_case1b_bounded_e3_zero_poly_finite
#print axioms Strategy.Proofs.descartes_and_voight_slice_iii_gap_cutoff_filter
#print axioms Strategy.Proofs.alpha_one_e1_prime_sq_dvd_half_succ_le_71
#print axioms Strategy.Proofs.odd_perfect_unconditional_radical_thirtynine_sixtyseconds
#print axioms Strategy.Proofs.odd_perfect_unconditional_radical_39_62_real_and_e1_sqfree_8_31
#print axioms Strategy.Proofs.alpha_one_e1_all_top_prime_two_sevenths_of_effective_abc
#print axioms Strategy.Proofs.descartes_and_voight_unconditional_radical_39_62_filter
#print axioms Strategy.Proofs.alpha_one_H1_f1_unconditional_rad_bound
#print axioms Strategy.Proofs.alpha_one_e0_two_f0_rad_atlas_zero_poly
#print axioms Strategy.Proofs.alpha_one_e1_pell7_effective_abc_master
#print axioms Strategy.Proofs.alpha_one_q0_mod3_eq2_two_sevenths_four_sevenths_of_abc
#print axioms Strategy.Proofs.alpha_one_e1_singleton_preimage_rad_half_plus_delta_of_abc
#print axioms Strategy.Proofs.alpha_one_e1_rad_two_thirds_plus_delta_of_minimal_four_term
#print axioms Strategy.Proofs.descartes_and_voight_radical_atlas_pell7_filter
#print axioms Strategy.Proofs.not_three_dvd_sigma_M12_feedback
#print axioms Strategy.Proofs.slice_ii_not3_total_finite_of_effective_abc_all_ge_five
#print axioms Strategy.Proofs.slice_ii_not3_e0_three_a1_vojta_sg12
#print axioms Strategy.Proofs.slice_ii_not3_e0_two_three_minimal_four_term
#print axioms Strategy.Proofs.slice_iii_case1b_q0_cube_and_r_mod3_eq2_finite_zero_poly
#print axioms Strategy.Proofs.slice_iii_case1b_r_dvd_v_finite_zero_poly
#print axioms Strategy.Proofs.slice_iii_case1b_not_three_dvd_total_finite_zero_poly
#print axioms Strategy.Proofs.slice_iii_case1b_surviving_pocket_zero_poly
#print axioms Strategy.Proofs.slice_i_r0_ne_71_and_103_unconditional
#print axioms Strategy.Proofs.slice_i_max_S11_dichotomy_and_prime_s_anatomy
#print axioms Strategy.Proofs.descartes_and_voight_slice_closure_filter
#print axioms Strategy.Proofs.alt_geom_mod_eight_eq_one
#print axioms Strategy.Proofs.no_alt_sigma_eq_ell_sq_of_mod8_ne_one
#print axioms Strategy.Proofs.opn_alpha_ge_five_sB_mod8_upgrade
#print axioms Strategy.Proofs.opn_alpha_five_to_seventy_nine_unconditional_closure
#print axioms Strategy.Proofs.not_three_dvd_sigma_M12_sharpened_S21_S22_feedback
#print axioms Strategy.Proofs.slice_ii_not3_e0_three_a0_sharpened_m4_closure
#print axioms Strategy.Proofs.slice_ii_not3_e0_two_a0_sharpened_m4_closure
#print axioms Strategy.Proofs.slice_i_prime_s_k_eq_one_kill_mod4_eq3
#print axioms Strategy.Proofs.descartes_voight_mod8_and_slice_ii_sharpened_filter
#print axioms Strategy.Proofs.selberg_L_rankin_lower_bound_any_weight
#print axioms Strategy.Proofs.opn_odd_prime_two_zone_selberg_card_le
#print axioms Strategy.Proofs.opn_bounded_m_exp_zero_density_all_scales
#print axioms Strategy.Proofs.sum_inv_arith_prog_log_le
#print axioms Strategy.Proofs.unconditional_smooth_super_norton_stretched_exp
#print axioms Strategy.Proofs.unconditional_bounded_m_exp_stretched_exp_and_quasipoly_finite
#print axioms Strategy.Proofs.opn_regime_two_min_exp_euler_prime_unconditional
#print axioms Strategy.Proofs.finite_regime_two_min_exp_sub_log_sq_unconditional
#print axioms Strategy.Proofs.descartesSpoof_two_zone_selberg_anti_spoof
#print axioms Strategy.Proofs.crt_forbidden_count_approx
#print axioms Strategy.Proofs.selberg_sieve_upper_bound
#print axioms Strategy.Proofs.selberg_L_rankin_lower_bound
#print axioms Strategy.Proofs.mertens_second_lower
#print axioms Strategy.Proofs.mertens_mod3_one_lower
#print axioms Strategy.Proofs.opn_three_dvd_exp_succ_selberg_card_le
#print axioms Strategy.Proofs.opn_regime_two_super_quadratic_unconditional
#print axioms Strategy.Proofs.finite_regime_two_opn_sub_log_sq_unconditional
#print axioms Strategy.Proofs.unconditional_super_norton_K1_superpoly
#print axioms Strategy.Proofs.descartesSpoof_selberg_super_norton_anti_spoof
#print axioms Strategy.Proofs.geom_sum_factor_dvd_sigma_of_dvd_succ
#print axioms Strategy.Proofs.opn_divisible_exp_prime_count_of_uniform_mordell
#print axioms Strategy.Proofs.odd_ge_seven_smooth_dvd_finite_cover
#print axioms Strategy.Proofs.opn_smooth_exp_and_bounded_exp_finiteness_of_uniform_mordell
#print axioms Strategy.Proofs.opn_euler_composite_k_and_lockB_smooth_s_finiteness_of_uniform_mordell
#print axioms Strategy.Proofs.opn_grh_littlewood_loglog_and_near_quad_growth
#print axioms Strategy.Proofs.opn_grh_littlewood_uniform_mordell_coupled_finiteness
#print axioms Strategy.Proofs.descartes_voight_uniform_mordell_littlewood_filter
#print axioms Strategy.Proofs.prime_pow_inv_inj
#print axioms Strategy.Proofs.iso_scalar_mixed_exp_shared_square_card_le_zero_poly
#print axioms Strategy.Proofs.subscale_sigma_valuation_le_one_of_abc
#print axioms Strategy.Proofs.opn_global_top_shell_high_exp_cap_zero_poly
#print axioms Strategy.Proofs.opn_multicolor_leaking_cascade_kill_and_abundancy_zero_poly
#print axioms Strategy.Proofs.opn_subscale_kcolor_and_tripartite_6_10_12_rigidity_of_abc
#print axioms Strategy.Proofs.unconditional_roughness_bounded_stretched_exp_and_quasipoly_finite
#print axioms Strategy.Proofs.opn_subquartic_spread_p1_rough_prime_and_mod_ell_cap_of_abc
#print axioms Strategy.Proofs.opn_model_m1_beyond_D2_dual_forcing_and_finite_of_abc
#print axioms Strategy.Proofs.opn_quad_spread_c0_p1_rough_crush_of_jointRadical
#print axioms Strategy.Proofs.descartes_and_subscale_kcolor_m1_antispoof_filter
#print axioms Strategy.Proofs.brun_titchmarsh_mod_one_elementary
#print axioms Strategy.Proofs.log_abs_eval_cyclotomic_le_two_totient_log
#print axioms Strategy.Proofs.log_radical_sigma_prime_pow_le_reduced_tau_bt
#print axioms Strategy.Proofs.opn_prime_exp_bt_cap_of_abc
#print axioms Strategy.Proofs.opn_subquartic_spread_bt_prime_cap_of_abc
#print axioms Strategy.Proofs.opn_quad_spread_shrinking_rough_empty_of_abc
#print axioms Strategy.Proofs.opn_model_m1_superquad_log_total_finiteness_of_abc
#print axioms Strategy.Proofs.opn_reduced_tau_bt_three_halves_div_sqrt_log_of_abc
#print axioms Strategy.Proofs.finite_reduced_tau_beyond_two_thirds_loglog_of_abc
#print axioms Strategy.Proofs.descartes_voight_bt_m1_m3_antispoof_filter
#print axioms Strategy.Proofs.opn_div_exp_tau_and_smooth_exp_cap_of_uniform_mordell
#print axioms Strategy.Proofs.opn_euler_alpha_cap_of_uniform_mordell
#print axioms Strategy.Proofs.opn_all_alpha_bounded_non_star_index_sum_closed_of_abc
#print axioms Strategy.Proofs.opn_all_alpha_smooth_index_zero_M_closed_of_abc_uniform_mordell
#print axioms Strategy.Proofs.opn_all_alpha_littlewood_or_smooth_index_zero_M_closed
#print axioms Strategy.Proofs.lock_c_omega_four_dual_nonsmooth_forcing_of_abc_uniform_mordell
#print axioms Strategy.Proofs.lock_c_omega_four_dual_nonsmooth_and_large_disc_forcing_of_grh
#print axioms Strategy.Proofs.descartes_voight_uniform_mordell_abc_synergy_filter
EOF
)"
echo "$AXIOM_OUT"
AXIOM_TMP="$(mktemp)"
trap 'rm -f "$AXIOM_TMP"' EXIT
printf '%s\n' "$AXIOM_OUT" > "$AXIOM_TMP"
python3 - "$AXIOM_TMP" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S)
zero_ax = re.findall(r"'([^']+)' does not depend on any axioms", text)
total = len(matches) + len(zero_ax)
if total != 1258:
    print(f"[ERROR] Expected 1258 #print axioms declarations, found {total} ({len(matches)} with axioms, {len(zero_ax)} zero-axiom)", file=sys.stderr)
    sys.exit(1)
for decl, raw in matches:
    axioms = [a.strip() for a in raw.split(",") if a.strip()]
    bad = [a for a in axioms if a not in allowed]
    if bad:
        print(f"[ERROR] Non-standard axiom(s) on {decl}: {bad}", file=sys.stderr)
        sys.exit(1)
print(f"[OK] All {total} verified declarations depend strictly on [propext, Classical.choice, Quot.sound].")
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
