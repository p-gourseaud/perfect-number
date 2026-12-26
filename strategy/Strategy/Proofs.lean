module

-- Canonical foundation, cyclotomic, p-adic, Eisenstein, and multi-component *abc* tools
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.EulerExponent
public import Strategy.Proofs.CyclotomicAndGraph
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.MultiComponentABC
public import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.PadicLogarithms
public import Strategy.Proofs.CyclotomicValuations
public import Strategy.Proofs.EisensteinDescent
public import Strategy.Proofs.CyclotomicReciprocityAndPurePower

-- Track 5: Dris narrow band, abundancy index, and lock reductions
public import Strategy.Proofs.DrisAndIndex
public import Strategy.Proofs.DrisNarrowBandABC
public import Strategy.Proofs.IndexBounds
public import Strategy.Proofs.IndexABC
public import Strategy.Proofs.DrisNarrowBandTight
public import Strategy.Proofs.AlphaGeFiveStructure
public import Strategy.Proofs.SmallEulerPowerBounds
public import Strategy.Proofs.ResidualLocksTight

-- Track 4: Lower bounds (`ω(n) ≥ 6`, `n ≥ 10^17`, `m ≥ 984555`), Grün, Zelinsky–Roberts & radical regime
public import Strategy.Proofs.GrunAndMinFac
public import Strategy.Proofs.MinFacMod210
public import Strategy.Proofs.ZelinskyAndRoberts
public import Strategy.Proofs.TopPrimesEngine
public import Strategy.Proofs.TopTwoPrimes
public import Strategy.Proofs.TopThreePrimes
public import Strategy.Proofs.SteuerwaldExtended
public import Strategy.Proofs.EvenExponentsObstructions
public import Strategy.Proofs.EvenExponentsTight
public import Strategy.Proofs.OmegaSixAndLowerBound
public import Strategy.Proofs.OmegaSixBase
public import Strategy.Proofs.OmegaSixRegimes
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.RadicalRegimeCore
public import Strategy.Proofs.RadicalRegimeTight
public import Strategy.Proofs.RadicalRegimeEightThirteenths
public import Strategy.Proofs.RadicalRegimeOchemCore
public import Strategy.Proofs.RadicalRegimeSubThreeFifthsOuter
public import Strategy.Proofs.RadicalRegimeInnerC1
public import Strategy.Proofs.RadicalRegimeInnerC2
public import Strategy.Proofs.RadicalRegimeOchemMaster
public import Strategy.Proofs.RadicalRegimeC2BAnnihilation
public import Strategy.Proofs.RadicalRegimeSub73Resultants
public import Strategy.Proofs.RadicalRegimeInnerC1Sub73
public import Strategy.Proofs.RadicalRegimeInnerC2ASub73
public import Strategy.Proofs.RadicalRegimeInnerC2CSub73CoreBase
public import Strategy.Proofs.RadicalRegimeInnerC2CSub73Core
public import Strategy.Proofs.RadicalRegimeInnerC2CSub73Tight
public import Strategy.Proofs.RadicalRegimeWorldRecord55_92
public import Strategy.Proofs.RadicalRegimeAllPerfect55_92
public import Strategy.Proofs.RadicalRegimeWorldRecord49_82
public import Strategy.Proofs.RadicalHalfWallUnconditionalRegimes
public import Strategy.Proofs.RadicalRegimeNotThreeDvdNineSixteenths
public import Strategy.Proofs.RadicalRegimeH1Phi5Resultants
public import Strategy.Proofs.RadicalRegimeH1ClassicABC
public import Strategy.Proofs.RadicalWallHalfJointRadical
public import Strategy.Proofs.EisensteinPhi3
public import Strategy.Proofs.Phi3LinkingMap
public import Strategy.Proofs.BigOmegaLinearBounds

-- Track 3: Kanold uniform exponents (`e ∉ {5, 10, 12, 16, 17, 25, 31, 34, 49, 62}`)
public import Strategy.Proofs.KanoldUniformExponents
public import Strategy.Proofs.KanoldUniformExponentsV2
public import Strategy.Proofs.KanoldUniformExponentsV3

-- Track 1: Lock B (`5 ≤ α`, `m < p ^ α`)
public import Strategy.Proofs.LockBFactorization
public import Strategy.Proofs.LockBTightBounds
public import Strategy.Proofs.LockBAlphaFiveAndPadicTight
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockBGeneralAlphaDeep
public import Strategy.Proofs.LockBProductMiracleAndVoletA

-- Track 2: Lock C (`p ^ α < m`, `ω(d) = 2`, `ω(d) = 3`, `ω(d) ≥ 3`, `JointRadicalBound`)
public import Strategy.Proofs.LockCAlphaOneStrata
public import Strategy.Proofs.LockCStrataTight
public import Strategy.Proofs.LockCOmegaTwoDeep
public import Strategy.Proofs.LockCOmegaTwoComplete
public import Strategy.Proofs.LockCOmegaGeThreeDeep
public import Strategy.Proofs.LockCOmegaGeThreeTight
public import Strategy.Proofs.LockCJointRadical
public import Strategy.Proofs.LockCEoThreeFourTight
public import Strategy.Proofs.LockCEoGeThreeComplete
public import Strategy.Proofs.LockCEoTwoComplete
public import Strategy.Proofs.LockCEoOneCore
public import Strategy.Proofs.LockCEoOneAllKComplete
public import Strategy.Proofs.LockCEoOneGOneVoletADeep
public import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete
public import Strategy.Proofs.LockCEoOneOmegaThreeMod3Eq2
public import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10
public import Strategy.Proofs.LockCEoOneOmegaThreeB5Bounds
public import Strategy.Proofs.LockCEoOneOmegaThreeB5Complete
public import Strategy.Proofs.LockCOmegaThreeEoFourComplete
public import Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2
public import Strategy.Proofs.LockCOmegaThreeEoFourAllQ0Complete
public import Strategy.Proofs.LockCPolyVanishingDim3
public import Strategy.Proofs.LockCMinimalExceptionDim3
public import Strategy.Proofs.LockCEoThreeQmaxTight

-- Logarithmic-scale automation (`HasLogBound` + `IntervalDyadicReal`) & unconditional 2-log Laurent/p-adic/complex stack
public import Strategy.Proofs.LogScaleBounds
public import Strategy.Proofs.LinearForms2Log.AlgHeight
public import Strategy.Proofs.LinearForms2Log.GaussValuation
public import Strategy.Proofs.LinearForms2Log.ZeroEstimate
public import Strategy.Proofs.LinearForms2Log.TwistedLattice
public import Strategy.Proofs.LinearForms2Log.OPNApplications
public import Strategy.Proofs.LinearForms2Log.ComplexTwoLog
public import Strategy.Proofs.DrisGlobalValuationInvariant
public import Strategy.Proofs.LinearForms2Log.Pell7AndDrisApplications
public import Strategy.Proofs.LinearForms2Log.Pell7SkolemSieve

-- Voie 3 & Voie 5: second-prime `4/21` world record, fixed-exponent / Pell-7 wall, restrained/Phi3Phi5, Baker bridge & Ochem–Rao Wave 2
public import Strategy.Proofs.SecondPrimeFourTwentyFirsts
public import Strategy.Proofs.UniversalFixedExponentAndPell7
public import Strategy.Proofs.Phi3Phi5Obstruction
public import Strategy.Proofs.RestrainedBigOmega
public import Strategy.Proofs.OneRestrainedQ0Three
public import Strategy.Proofs.Voie5BakerSharpBridge
public import Strategy.Proofs.Voie5OchemRaoWave2Hybrid

-- Voie 2 & Horizon 3: CRT cyclotomic residue density, Super-Norton × Pasten × GRH coupling & Lock B α=5 tight closure
public import Strategy.Proofs.CyclotomicResidueDensity
public import Strategy.Proofs.SuperNortonPastenCoupling
public import Strategy.Proofs.LockBAlphaFiveCardThreeAndFourTight

-- Unified master synthesis (Parts 0, A, B, C, D, E, F, G & H) + Roadmap Master Synthesis (Parts I, J & K)
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.RoadmapMasterSynthesis

-- Grand Attack campaign: global 43/72 world record, JRB/Selberg smoothness, 1-restrained, Lock B/C 0-Poly, Top-Prime, Baker/Ochem–Rao & Tier C corridor
public import Strategy.Proofs.RadicalRegimeWorldRecord43_72
public import Strategy.Proofs.GrandCouplingSmoothnessSelberg
public import Strategy.Proofs.OneRestrainedCompleteAttack
public import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
public import Strategy.Proofs.LockBGeneralDrisJointRadical
public import Strategy.Proofs.LockCOmegaThreeZeroPolyClosure
public import Strategy.Proofs.TopPrimeSubCubicUnconditionalAndABC
public import Strategy.Proofs.Voie5BakerOchemImpossibilities
public import Strategy.Proofs.FlatLocksTightenedZeroPolyAndJRB
public import Strategy.Proofs.RadicalTierCConditionalCorridor
public import Strategy.Proofs.OneRestrainedAndTopPrimeCoupling

-- Grand Attack Master Synthesis (Parts L, M & N)
public import Strategy.Proofs.GrandAttackSynthesis

-- Solstice Attack campaign: global 37/62 world record, Deng 5/6, Top-Prime 0-Poly, Lock B/C 0-Poly,
-- 1-restrained kills & Ochem-Zelinsky, Tier C corridor crush & Wall-1, Voie 5 nuclear Baker/Ochem-Rao
public import Strategy.Proofs.RadicalRegimeWorldRecordSub43
public import Strategy.Proofs.DengFiveSixthsBound
public import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
public import Strategy.Proofs.LockCZeroPolyDeepClosure
public import Strategy.Proofs.LockBDrisDeepClosure
public import Strategy.Proofs.OneRestrainedKillAndOchemZelinsky
public import Strategy.Proofs.TierCCorridorCrushAndNoOpnReduction
public import Strategy.Proofs.Voie5NuclearBakerOchemImpossibilities

-- Solstice Attack Master Synthesis (Crown Jewel + Parts O, P & Q)
public import Strategy.Proofs.SolsticeAttackSynthesis

-- Dawn Wave 2 campaign: Top-Prime unconditional world records (6/13, 13/24, 4/27),
-- Tier C final three micro-slices crush, Voie 5 Deng 5/6 x 37/62 x Goto-Ohno x Baker nuclear dawn
public import Strategy.Proofs.TierCFinalThreeSlicesDawn
public import Strategy.Proofs.Voie5DengGotoOhnoNuclearDawn
public import Strategy.Proofs.TopPrimesUnconditionalRecordsDawn

-- Dawn Wave 2 Master Synthesis (Parts R, S & T)
public import Strategy.Proofs.DawnWave2Synthesis

-- OPN Constructive Wall-1 Campaign: unconditional self-contained odd σ-graph obstructions,
-- prime-power cyclotomic conservation, F4 kill, and α = 1 unique-leaked-prime / 1-spoof law
public import Strategy.Proofs.SelfContainedSigmaGraphObstructions
public import Strategy.Proofs.PrimePowerCyclotomicConservation

-- Team campaign (2026-12-25): σ-incidence / conservation, QR orientation, character-parity laws,
-- classical gap fillers, Euler-prime pivot pack, α ≥ 5 no-2-cycle Dris theorem, σ-graph strong
-- connectivity & cyclotomic flow, primality-ablation (Descartes/Voight spoofs), deficiency identity,
-- and the audited self-contained abc Pareto/shape/falsifiability layer.
public import Strategy.Proofs.SigmaIncidence
public import Strategy.Proofs.SigmaQROrientation
public import Strategy.Proofs.CharacterParityLaws
public import Strategy.Proofs.ClassicalGapFillers
public import Strategy.Proofs.EulerPrimePivotPack
public import Strategy.Proofs.NoTwoCycleDris
public import Strategy.Proofs.SigmaGraphConnectivityAndFlow
public import Strategy.Proofs.PrimalityAblation
public import Strategy.Proofs.DeficiencyIdentity
public import Strategy.Proofs.SelfContainedParetoAndShape
public import Strategy.Proofs.ConditionalAuditSupplement
public import Strategy.Proofs.EulerSupportAndFlowLaws
public import Strategy.Proofs.MultiEllSmoothBarrier
public import Strategy.Proofs.MultiEllCorollaries
public import Strategy.Proofs.FermatFluxBounds
public import Strategy.Proofs.NoTwoCycleDrisD1

-- Grand Horizon OPN Campaign (2026-12-25): infinite-family imaginary-quadratic class-group
-- descent (k ∣ h(-d_A), d_A > (9/16)(k/(1+log k))^2, 23 ≤ d_A) and pure-Mathlib unconditional
-- Book-Proof Euler kill (P.p ≠ ℓ) + uniform/prime-power/same-radical exponent finiteness
public import Strategy.Proofs.ImagQuadClassGroupDescent
public import Strategy.Proofs.ImagQuadMinkowskiBounds
public import Strategy.Proofs.UniformAndBoundedExpFiniteness

-- Marathon Campaign Wave 1 Lot 1 (2026-12-25): 2^k power-residue σ-graph orientation,
-- exact ℓ-Proth & universal Fermat flux (F₄ = 65537 → 10^781449), and universal odd-Q
-- imaginary-quadratic descent + pure-Mathlib Gauss genus theory (2^(t-1) * k ∣ h(-d))
public import Strategy.Proofs.SigmaPowerResidueOrientation
public import Strategy.Proofs.ProthAndFermatFluxLaws
public import Strategy.Proofs.ImagQuadUniversalDescentAndGenus

-- Marathon Campaign Lot 2 (2026-12-25): cyclotomic resultants & sharp universal F₀ bounds
-- (72 p^(3α+2) < 3125 m^6), α % 12 = 5 (p^(3α+4) < 75 m^6) & α = 5 world record (p^7 < 6 m^2),
-- and 100% 0-Poly elimination of ResLockBAlpha5 under EffectiveABC alone (6 -> 5 flat locks)
public import Strategy.Proofs.NoTwoCycleDrisResultant
public import Strategy.Proofs.NoTwoCycleDrisSharp
public import Strategy.Proofs.LockBAlphaFiveTotalZeroPolyKill

-- Marathon Campaign Lot 3 (2026-12-25): 16 Minkowski witnesses (47 <= d_A/d_q, 58 <= d_q,
-- Fermat 31/101 <= s_A), 0-Poly unbounded-g ω(d)=3 collapse (100% q₀=q_min & 5 <= e₀),
-- and single/two-pivot Dris breakthroughs (all-α p^α < m, p^29 < 40 m^6, p^23 < 136 m^6)
public import Strategy.Proofs.ImagQuadHigherBoundsAndFermatCoupling
public import Strategy.Proofs.ImagQuadSevenDescentAndFermat
public import Strategy.Proofs.LockCOmegaThreeUnboundedGZeroPolyCollapse
public import Strategy.Proofs.NoTwoCycleDrisSingleTwoPivot

-- Marathon Campaign Lot 4 (2026-12-25): exact ℓ^m-Proth & Pierpont flux + ℓ-adic σ-graph
-- orientation (r=209953 -> 10^2798474 < n, Ω >= 419907), 0-Poly 5 <= α ∧ ω(d) <= 2 closure
-- (ResLockCAlphaGe5 -> 3 <= ω(d)), and zero-residual P₃^27 < 12500 n^4 & universal P_k^(8k+3)
public import Strategy.Proofs.PierpontAndPrimePowerProthFlux
public import Strategy.Proofs.LockCAlphaGeFiveOmegaTwoClosure
public import Strategy.Proofs.KthPrimeFourOverEightKAddThree

-- Marathon Campaign Lot 5 (2026-12-25): exact Tier C 3/4, global 20/29 & 3 ∤ n 3.000 high-ω /
-- product-pinch upgrades, and acyclic multi-prime finiteness coupled with ImagQuad class-number
-- descent (eliminating all a priori bounds on E, p, α, ω(n))
public import Strategy.Proofs.TierCThreeFourthsHighOmegaAndPinch
public import Strategy.Proofs.MultiPrimeAcyclicAndClassNumberFiniteness

-- Marathon Campaign Lot 6A (2026-12-25): GLOBAL LARGEST-PRIME WORLD RECORD
-- 63 * P₁(n)³ < 127 * n (smashing Acquaah-Konyagin 2012 P₁³ < 3 n by 98.41% toward 2),
-- all shifted 5-smooth primes annihilated, 127 ≤ q & 10^102 < n in narrow band (0 ℝ)
public import Strategy.Proofs.AlphaOneNarrowBandAndLargestPrimeRecord

-- Marathon Campaign Lot 6B (2026-12-25): 0-Poly single-ε (1/96) ResLockB tightening —
-- ResLockBAlphaGe17 → 7 ≤ |S_p| (K^350), dual reciprocity (t, L) α/4 cap,
-- ResLockBNot3 (13 ≤ α at K^366, 21 ≤ α at K^2688) → 4 ≤ |S_p|
public import Strategy.Proofs.LockBGeneralAlphaCardTight

-- Moonshot Campaign Lot 7A (2026-12-25): Pure-Mathlib (0 ℂ, 0 ℝ) Burde (1969) Rational
-- Biquadratic Reciprocity via Jacobi sums in ℤ[i], Gauss-Lehmer q = 5 (r ≥ 101 / 401),
-- and 75% Euler biquadratic bridge (p ≡ 9 [16])
public import Strategy.Proofs.BiquadraticReciprocitySigmaGraph

-- Moonshot Campaign Lot 7B (2026-12-25): Discrete Stokes identity, forward & backward rational
-- spectral Markov hitting potentials, exact Kullback-Leibler divergence, and Shannon branching
-- entropy conservation & integrality cap on the σ-graph (0 MeasureTheory, 0 Matrix.det)
public import Strategy.Proofs.SigmaStokesSpectralEntropy

-- Moonshot Campaign Lot 8A (2026-12-25): Pure ℕ/ZMod multiplicative cut-balance, exact
-- 2^t-non-residue factorization of d = s u², BFS exponential girth domination (sv²)^(g-1) < m²,
-- forced Euler 2-cycle (u ≤ v), and cyclotomic cut-escape (0 ℝ)
public import Strategy.Proofs.SigmaCutBalanceAndPowerIndex

-- Moonshot Campaign Lot 8B (2026-12-25): Pure-ℤ Størmer-Ljunggren generalized Pell engine,
-- negative-sign Nagell-Ljunggren ((p^k+1)/(p+1) ≠ □), universal 2-parameter pure-ℕ Runge
-- engine, and 2-adic Brauer-Manin Φ₃/Φ₆ obstructions (r = 12 m² + 1 odd, r = 37)
public import Strategy.Proofs.RealQuadStormerPellAndRunge

-- Moonshot Campaign Lot 8C (2026-12-25): Global Sylvester-Fermat Sub-2/Super-2 totient
-- dichotomy beating Nielsen 2^(4^ω) (p < 4(4ω)^(2^ω - 2)), universal ω-independent
-- exponent barrier, sharp optimum p ∈ {5, 13, 17} & ¬3∣m ∧ p ≤ 73 → T(m) < 2 (0 ℝ)
public import Strategy.Proofs.SubTwoTotientSylvesterGapAndExponentBarrier

-- Moonshot Campaign Lot 8D (2026-12-25): Pure-ℤ Fermat infinite descent (rank-0 2-isogeny)
-- on E_5 : W² = U⁴ + 50 U² V² + 125 V⁴, proving 5 y² ≠ Φ₁₀(x), Φ₅(x), σ(q⁴) ≠ 5^a y²,
-- and α = 9 → 11 ≤ s_A ∧ 11 ≤ s_B ∧ 341 ≤ P.s ∧ 2 ≤ ω(P.s) (0 ℝ)
public import Strategy.Proofs.EllipticRankZeroPhi10Descent

-- Moonshot Campaign Lot 8F (2026-12-25): Exact Spectral Gap P₁³ < n ∨ 2 n < P₁³,
-- Hensel μ_ℓ gap, Pure-ℚ Sub-2 Totient, 4 ≤ ω_odd(q-1), 4621 ≤ q (3 ∤ n → 9699691 ≤ q),
-- WORLD RECORD 2310 * P₁(n)³ < 4621 * n (10^175 < n), and rank-stratified radical family (0 ℝ)
public import Strategy.Proofs.AlphaOneSpectralGapAndSubTwoTotient

-- Moonshot Campaign Lot 8E (2026-12-25): 100% Pure-Mathlib (0 ℂ, 0 ℝ) Complete Eisenstein
-- Cubic Reciprocity (split + inert), Williams (1976) Rational Cubic Reciprocity, and exact
-- Gauss-Jacobi cubic criteria for 2 (x² + 27 y²) and 3 (L² + 243 M₀²)
public import Strategy.Proofs.CubicReciprocityEisensteinCore

-- Moonshot Campaign Lot 8G (2026-12-25): WORLD RECORD 10^1640 < n IN PURE LEAN 4 (0 ℝ) —
-- Dris narrow-band cyclotomic sieve (128 ≤ e, 257 ≤ 2e+1, 137^128 ≤ P.u, 137^256 < P.p),
-- surpassing Ochem-Rao 10^1500 unconditionally via 0-branch amortized ℚ certificates
public import Strategy.Proofs.DrisNarrowBandCyclotomicSieveRecord

-- Moonshot Campaign Lot 8H (2026-12-25): Ultrametric 2-branch half-factor packing,
-- 5*min v₁ v₂ ≤ α + 1 (≤ α same branch), 2*m*a ≤ α - 1, unconditional flat-regime kill
-- (9 ≤ α → |S_{sv1}| ≤ α - 1), 50/50 staircase tournament & S_{sv1} cycle-cover impossibility
public import Strategy.Proofs.UltrametricHalfFactorPacking

-- Moonshot Campaign Lot 8I (2026-12-25): Beyond-local cubic obstructions (Ψ₂, Ψ₃) on Φ₃(q),
-- σ(3^(2e)) cubic law (61 ≤ r, L₀² + 243 M₀²), N⁺(3) cubic disjointness, Williams (1976)
-- rational cubic orientation on 3 ∤ n, and direct disproof of Nat.Prime 22021 (0 ℂ, 0 ℝ)
public import Strategy.Proofs.CubicReciprocitySigmaObstructions

-- Moonshot Campaign Lot 8J (2026-12-25): Pure-ℕ exact forward/backward divisibilities
-- (D_non(s v²) < s u², P.p^V(U₀) < 2 s u²), 91.67% (11/12) 2-Sylow Euler escape bridge,
-- and global Burde biquadratic cohomology law on V₃ = ∅ (0 ℝ, 0 ℂ)
public import Strategy.Proofs.SigmaTwoSylowCohomologyAndExactDivisibility

-- Moonshot Campaign Lot 8K (2026-12-25): Pure-Mathlib Real-Quadratic Genus Theory
-- (2^(t-2) ∣ h(D), 2^ω(s_B) ∣ h(2 p s_B)), Simultaneous Real × Imaginary Class-Group
-- Coupling on all OPNs, (p^(ℓ^a)+1)/(p+1) ≠ ℓ w² (a ≥ 2), and 2ℓ+1 ≤ s_B ∧ 2 ≤ ω(P.s)
public import Strategy.Proofs.RealQuadGenusAndImagCoupling

-- Moonshot Campaign Lot 8L (2026-12-25): GLOBAL LARGEST-PRIME WORLD RECORD
-- 39270 * P₁(n)³ < 78541 * n (2.0000255 n — 99.9975% toward 2!), 5 ≤ ω_odd(q-1),
-- 78541 ≤ q (e = 8 → 106261 ≤ q), 10^240 < n, and 128 ≤ e → 10^3759 < n (0 ℝ)
public import Strategy.Proofs.AlphaOneNarrowBandFortyThreeKRecord

-- Moonshot Campaign Lot 8M (2026-12-25): Zero-integral Mertens 1st, 2nd, and mod-3 (χ₃)
-- theorems, Explicit Quadratic Norton (p₁²/log p₁, P₀ = 0), Quartic 3 ∤ n Dichotomy
-- (p₁⁴/log p₁), and Exponential Exact Tier-C Closure without abc or GRH (0 MeasureTheory)
public import Strategy.Proofs.ExplicitMertensNortonAndMod3Quartic

-- Categorical & Arithmetic-Geometric Bridges Campaign (2026-12-25): 14 pure-Mathlib modules +
-- convergence synthesis (Parts U, V & W): 4-term Vojta/Hirzebruch blowup & unbounded-g H1 atlas,
-- Rédei 4-rank & 3D Minkowski Cylinder Legendre theorem, hyperelliptic involution splittings
-- (C_{3,d}, Φ₁₀, Φ₁₄), Bennett–Skinner Frey curve, cyclotomic in-degree & asymmetric bipartite
-- Wall-1 kill, universal power-residue + pure-ℤ[ω] cubic Jacobi sum, global Hilbert–Brauer Br₂(ℚ)
public import Strategy.Proofs.FourTermMinimalExceptionTopPrime
public import Strategy.Proofs.LockCHirzebruchTruncatedVojta
public import Strategy.Proofs.ImagQuadRedeiFourRank
public import Strategy.Proofs.HyperellipticInvolutionSplitting
public import Strategy.Proofs.LockBFreyCurve
public import Strategy.Proofs.CyclotomicInDegreeBarrier
public import Strategy.Proofs.AsymmetricScaleBipartiteJRBKill
public import Strategy.Proofs.LegendreTernaryMinkowskiCylinder
public import Strategy.Proofs.LockCEoTwoHirzebruchDeepCollapse
public import Strategy.Proofs.UniversalPowerResidueAndCubicSigmaGraph
public import Strategy.Proofs.RedeiLegendreUnconditionalQRBridge
public import Strategy.Proofs.H1UnboundedGHirzebruchAtlas
public import Strategy.Proofs.LockBHyperellipticInvolutionSplitting
public import Strategy.Proofs.GlobalHilbertBrauerOPNObstructions
public import Strategy.Proofs.CategoricalBridgesSynthesis

-- Moonshot Campaign Lot 8O (2026-12-25): Grand Synergy Capstone (0 ℝ) —
-- Unconditional 10^3759 < n narrow-band world record (DrisNarrowBandCyclotomicSieveRecord ×
-- AlphaOneNarrowBandFortyThreeKRecord), upgraded spectral gap P₁³ < n ∨ (39270 P₁³ < 78541 n ∧
-- 10^3759 < n), and 100% unconditional closure of 5 ≤ P.α ≤ 23 (E₅ × RealQuadGenus)
public import Strategy.Proofs.MoonshotNarrowBandAndAlphaClosureSynthesis

-- Wall-1 & Wall-2 Conditional Assault Campaign (2026-12-25): 8 thematic modules + capstone
-- synthesis (Parts X, Y & Z): iso-scalar (6, 10) Ramanujan monster kill & scale-free directed
-- 2-core kill, Lock C ω(d) = 3 zero-Poly Hirzebruch collapse, H1 4/7 + δ & 3 ∤ n Slice (ii)
-- zero-Poly e₀ ≥ 5 crush, dim-3 trinomial Poly = 0 elimination & Zhang/van der Corput/CE-5
-- refutations, Lock B ℤ_p-branch telescoping & cofactor-graph kill, 2/3 m-smooth abc wall,
-- and zero-integral GRH discharge of all 3 Super-Norton bridges + Non-Tier-C p₁ ≤ 356 wall
public import Strategy.Proofs.IsoScalarCyclotomicPeelingAndAvalanche
public import Strategy.Proofs.IsoScalarDirectedExcessAndJRBKill
public import Strategy.Proofs.LockCOmegaThreeZeroPolyHirzebruch
public import Strategy.Proofs.RadicalWallHalfZeroPolyHirzebruch
public import Strategy.Proofs.PolyDimThreeTrinomialAndRefutation
public import Strategy.Proofs.LockBTelescopingAndCofactorGraph
public import Strategy.Proofs.CyclotomicOrderABCSmoothWall
public import Strategy.Proofs.GRHSuperNortonDischargeAndSmoothFiniteness
public import Strategy.Proofs.WallOneConditionalSynthesis

-- Constructive Monster-Kill Breakthrough (2026-12-25): 100% unconditional pure-Mathlib
-- (0 MeasureTheory, 0 PNT, 0 conjectures): Ω(σ(q_min^(2e))) ≤ 2e - 1 killing all strict
-- (2e_q)-out-regular OPNs (including the strict (6, 10)-biregular Ramanujan monster),
-- exact Ω-conservation + Cunningham-Euler pinning (p + 1 = 2 r*, r* ≠ w₀), and
-- integral-free Mertens mod 7 (1/6), mod 11 (1/10), mod 8 (1/4) destroying iso-scalarity
-- (P₁ > p₁^13 on (1 mod 7) ∪ (1 mod 11), P₁ > p₁^15 on 5 mod 8)
public import Strategy.Proofs.BipartiteMonsterOmegaAndMertensKill

-- Overnight Walls Breakthrough Campaign (2026-12-26): 30 thematic modules across Targets A–E
-- + capstone master synthesis (`OvernightWallsBreakthroughSynthesis`, Synergy Gems + Parts AA,
-- BB & CC):
-- * Target A (Wall 1): Ω-conservation & integral-free Mertens mod 5/13, monochromatic cores,
--   sharp peeling & zero-Poly k-color leaking cascades, zero-JRB sub-scale (6, 10, 12) rigidity;
-- * Target B (Wall 2 & Lock C): 100% zero-Poly closure of ω(P.index) ≤ 3 across ALL P.α ≥ 1
--   (upgrading all 3 Lock C flat locks to 4 ≤ ω(P.index)), general-k nuclear two-unbounded-exp
--   theorem, 5-module zero-Poly ω(d) = 4 sweep, and white-box Poly = 0 OPN kills;
-- * Target C (Lock B): universal Mod-8/Mod-16 s_B obstructions closing 40/43 values in [5, 173],
--   forced anatomy at α ∈ {33, 81, 145}, EffectiveABC s_B bound, 0-Poly Record-Telescoping &
--   fixed-k=2,3 Schwartz–Zippel JRB kills, Uniform Mordell × GRH-Littlewood closure;
-- * Target D (Radical Wall 1/2 & Tier C): pure-ℕ r² ∣ (P.p+1)/2 ⇒ r ≤ 71 annihilation,
--   autonomous 39/62 radical & 8/31 top-prime bounds, EffectiveABC-only 2/7+δ for all e₀ = 1,
--   Pell-7 4/7+δ, H1 f ≥ 1 11/20, and Tier C Slice (ii)/(iii)/(i) closures;
-- * Target E (Asymptotic m-Smooth): 100% UNCONDITIONAL (0 GRH!) SuperNortonConcentrationStmt
--   discharge via all-odd-prime Selberg sieve, stretched-exponential exp(p₁^{c₀}) < P₁(n), ω(n)
--   & quasi-polynomial finiteness (bounded-m-exp & roughness-bounded), Model M1 beyond D = 2
--   (D < 4 / D < 8/3), Baker–Wigert sub-polynomial 3/2 wall, reducedTau & Model M3 triple-extremal
--   concentration, and uniform-in-ℓ unbounded ℓ-power θ > 2/3 finiteness.
public import Strategy.Proofs.MultiColorOmegaAndMertensMod5Mod13
public import Strategy.Proofs.MonochromaticCoreABCKill
public import Strategy.Proofs.LeakingCascadeAndTopShellKColorKill
public import Strategy.Proofs.ZeroPolyKColorCascadeAndBeyondQuadModelM1
public import Strategy.Proofs.LockCOmegaThreeTotalZeroPolyClosure
public import Strategy.Proofs.LockCOmegaFourZeroPolyHirzebruch
public import Strategy.Proofs.LockCOmegaFourG1AndE0FourZeroPoly
public import Strategy.Proofs.LockCOmegaFourQminAndQ3ZeroPoly
public import Strategy.Proofs.LockCOmegaFourNuclearZeroPolyClosure
public import Strategy.Proofs.LockCOmegaFourFinalPocketsZeroPolyClosure
public import Strategy.Proofs.LockCAlphaGeFiveOmegaThreeEngine
public import Strategy.Proofs.LockCAlphaGeFiveOmegaThreeZeroPolyClosure
public import Strategy.Proofs.PolyQuadrinomialAndWhiteBoxOPNKill
public import Strategy.Proofs.LockBRecordTelescopingAndStaircaseKill
public import Strategy.Proofs.LockBZeroPolySchwartzZippelJRB
public import Strategy.Proofs.LockBZeroPolyInterWallSynergy
public import Strategy.Proofs.AlphaMod16AndCompositeClosure
public import Strategy.Proofs.UniformMordellAndGRHLittlewoodOPNClosure
public import Strategy.Proofs.TargetDSliceClosureBreakthrough
public import Strategy.Proofs.TargetDRadicalAtlasAndPell7
public import Strategy.Proofs.SliceIIICase1bThreeDvdGapCutoff
public import Strategy.Proofs.TargetDSliceIISharpenedAndAlphaMod8Closure
public import Strategy.Proofs.TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths
public import Strategy.Proofs.ModLConservationAndSublinearH2Wall
public import Strategy.Proofs.JointRadicalCriticalTwoThirdsWall
public import Strategy.Proofs.UnconditionalSelbergSieveSuperNorton
public import Strategy.Proofs.AllOddPrimeSelbergAndUnconditionalSuperNorton
public import Strategy.Proofs.TwoZoneSelbergStretchedExpSuperNorton
public import Strategy.Proofs.BakerWigertAndReducedTauCriticalWall
public import Strategy.Proofs.ModelM3ExtremalConcentrationAndUnboundedEllPowerWall
public import Strategy.Proofs.OvernightWallsBreakthroughSynthesis

-- Post-Overnight Point #5 Breakthrough Wave (2026-12-26):
-- * Elementary Selberg Brun–Titchmarsh (κ = 1, 0 GRH, 0 ℂ) + pure-real Φ_d(q) bound + log Y-free
--   reducedTau splitting: crushes D = 2 shrinking rough set to ∅, closes Model M1 up to
--   P₁(n) ≤ (1/256) p₁² log p₁ (0 fiber/image assumptions, 0 JRB), and breaks critical θ = 2/3
--   by (log log n)^(1/3) (even for unbounded reducedTau ≤ C₀ (log P₁)^α) under EffectiveABC alone;
-- * Uniform Mordell divisor-chain exponent-bounding miracle (explicit v_q(m) ≤ E_um(K, B) and
--   P.α ≤ A_max(K_s, B_k) removing B_s-smoothness of P.s) coupled with EffectiveABC + GRH-Littlewood:
--   all-α, all-K, ZERO-M, one-exception effective finiteness and dual non-smooth / large-discriminant
--   forcing on both surviving ω(d) = 4 zero-Poly pockets.
public import Strategy.Proofs.SelbergBrunTitchmarshAndEffectiveABCM1M3Breakthrough
public import Strategy.Proofs.UniformMordellEffectiveABCSynergy
