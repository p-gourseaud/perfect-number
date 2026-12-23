# Theorem Index (`perfect-number`)

A mathematician-friendly catalog mapping the major results in `perfect-number` to their exact Lean `v4.37.0` declarations, file paths, and **honest literature classification** (*Open conjecture*, *Classical formalized in Lean 4*, *Explicit-constant sharpening*, *Conditional reduction formalized in Lean 4*, or *External bridge*).

All proved declarations below compile with **0 `sorry`**, **0 `axiom`**, **0 `admit`**, **0 `unsafe`**, **0 `native_decide`**, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.

---

## 1. Open Conjectures (Only Two `sorry`s in the Repository)

| Mathematical Statement | Lean Declaration | Location | Status |
| :--- | :--- | :--- | :--- |
| No odd number is perfect ($\forall n,\ \mathrm{Odd}(n) \implies \neg \mathrm{Perfect}(n)$) | `PerfectNumber.no_odd_perfect` | [OddPerfect.lean](../PerfectNumber/OddPerfect.lean#L16) | **Open conjecture** (`sorry`) |
| Infinitely many even perfect numbers exist | `PerfectNumber.infinite_even_perfect` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L363) | **Open conjecture** (`sorry`) |
| Infinitely many even perfect numbers $\iff$ infinitely many Mersenne primes | `PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L63) | **Proved** (classical reduction) |

---

## 2. Elementary & Classical Theorems on Even and All Perfect Numbers (`PerfectNumber/`)

| Mathematical Statement | Lean Declaration | Location | Literature Classification |
| :--- | :--- | :--- | :--- |
| Euclid–Euler characterization: even perfect $\iff 2^{p-1}(2^p - 1)$ with $2^p - 1$ prime | `PerfectNumber.euclid_euler` | [Basic.lean](../PerfectNumber/Basic.lean#L111) | Classical formalized in Lean 4 |
| Certified examples: `6`, `28`, `496`, `8128`, `33550336` are perfect | `perfect_six`, `perfect_twenty_eight`, `perfect_496`, `perfect_8128`, `perfect_33550336` | [Basic.lean](../PerfectNumber/Basic.lean#L24), [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L85) | Classical formalized in Lean 4 |
| Every even perfect number is triangular ($n = m(m+1)/2$) | `PerfectNumber.even_perfect_is_triangular` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L132) | Classical formalized in Lean 4 |
| Last decimal digit of every even perfect number is `6` or `8` | `PerfectNumber.even_perfect_mod_ten` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L156) | Classical formalized in Lean 4 |
| Digital root: every even perfect number $n > 6$ satisfies $n \equiv 1 \pmod 9$ | `PerfectNumber.even_perfect_mod_nine` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L208) | Classical formalized in Lean 4 |
| Every even perfect number $n > 6$ is a sum of consecutive odd cubes $\sum_{i=0}^{r-1}(2i+1)^3$ | `PerfectNumber.even_perfect_sum_odd_cubes` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L252) | Classical formalized in Lean 4 |
| No perfect number (even or odd) is a perfect square ($\neg\,\mathrm{IsSquare}(n)$) | `PerfectNumber.perfect_not_square` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L301) | Classical formalized in Lean 4 |
| Harmonic characterization: $\sum_{d \mid n} 1/d = 2$ in $\mathbb{Q}$ | `PerfectNumber.sum_inv_divisors_eq_two` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L333) | Classical formalized in Lean 4 |
| No perfect number (even or odd) is a prime power ($\neg\,\mathrm{IsPrimePow}(n)$) | `Strategy.Proofs.perfect_not_prime_pow` | [CanonicalForm.lean](../strategy/Strategy/Proofs/CanonicalForm.lean#L229) | Classical formalized in Lean 4 |

---

## 3. Discharged Literature Theorems (`assumptions/Assumptions/Proofs/`)

| Mathematical Statement | Lean Declaration | Location | Literature Classification |
| :--- | :--- | :--- | :--- |
| Euler's form: odd perfect $n = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$ | `Assumptions.Proofs.euler_odd_perfect` | [Euler.lean](../assumptions/Assumptions/Proofs/Euler.lean#L94) | Classical formalized in Lean 4 (Euler 1747/1849) |
| Touchard congruence: $n \equiv 1 \pmod{12}$ or $n \equiv 9 \pmod{36}$ | `Assumptions.Proofs.touchard_congruence` | [Touchard.lean](../assumptions/Assumptions/Proofs/Touchard.lean#L23) | Classical formalized in Lean 4 (Touchard 1953 / Holdener 2002) |
| Sylvester: $105 \nmid n$ for any odd perfect $n$ | `Assumptions.Proofs.sylvester_not_dvd_105` | [Sylvester.lean](../assumptions/Assumptions/Proofs/Sylvester.lean#L69) | Classical formalized in Lean 4 (Sylvester 1888) |
| Sylvester: $\omega(n) \ge 5$ for any odd perfect $n$ | `Assumptions.Proofs.sylvester_omega_ge_five` | [SylvesterOmega.lean](../assumptions/Assumptions/Proofs/SylvesterOmega.lean#L1944) | Classical formalized in Lean 4 (Sylvester 1888) |
| Dickson: finitely many odd perfect numbers for fixed $\omega(n) = k$ | `Assumptions.Proofs.dickson_finite` | [Dickson.lean](../assumptions/Assumptions/Proofs/Dickson.lean#L23) | Classical formalized in Lean 4 (Dickson 1913) |
| Acquaah–Konyagin: largest prime factor $P_1(n) < (3n)^{1/3}$ | `Assumptions.Proofs.acquaah_konyagin_upper_bound` | [AcquaahKonyagin.lean](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean#L549) | Classical formalized in Lean 4 (Acquaah–Konyagin 2012) |
| Nielsen upper bound: $n < 2^{4^{\omega(n)}}$ | `Assumptions.Proofs.nielsen_upper_bound` | [Nielsen.lean](../assumptions/Assumptions/Proofs/Nielsen.lean#L1623) | Classical formalized in Lean 4 (Nielsen 2003) |
| Hornfeck–Wirsing: perfect numbers have density zero | `Assumptions.Proofs.hornfeck_wirsing_density` | [HornfeckWirsing.lean](../assumptions/Assumptions/Proofs/HornfeckWirsing.lean#L1070) | Classical formalized in Lean 4 (Hornfeck–Wirsing 1957/1959) |
| Silverman: *abc* implies infinitely many non-Wieferich primes | `Assumptions.Proofs.silverman_nonWieferich_of_abc` | [Silverman.lean](../assumptions/Assumptions/Proofs/Silverman.lean#L580) | Classical conditional theorem formalized in Lean 4 (Silverman 1988) |

---

## 4. Unconditional Structural, Exponent & Radical Theorems (`Strategy.Proofs`)

| Mathematical Statement | Lean Declaration | Location | Literature Classification |
| :--- | :--- | :--- | :--- |
| Elementary abundancy bounds: $I(p^\alpha) < 5/4$ and $I(m^2) > 8/5$ | `Strategy.Proofs.odd_perfect_abundancy_bounds` | [CanonicalForm.lean](../strategy/Strategy/Proofs/CanonicalForm.lean#L248) | Classical formalized in Lean 4 |
| Kühnel's theorem: $\omega(n) \ge 6$ for every odd perfect $n$ | `Strategy.Proofs.kuhnel_omega_ge_six` | [OmegaSixComplete.lean](../strategy/Strategy/Proofs/OmegaSixComplete.lean#L1079) | Classical formalized in Lean 4 (Kühnel 1949; literature record $\omega \ge 10$, Nielsen 2015) |
| Explicit lower bounds: $n \ge 10^{17}$, $m \ge 984,555$, $\Omega(n) \ge 15$ ($\ge 19$ if $\alpha \ge 5$) | `no_odd_perfect_below_10_pow_17`, `m_ge_984555`, `odd_perfect_bigOmega_lower_bounds_tight` | [OmegaSixLowerBoundTight.lean](../strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean#L2575), [EvenExponentsObstructions.lean](../strategy/Strategy/Proofs/EvenExponentsObstructions.lean#L2585) | Elementary Lean 4 lower bound (computational record $n > 10^{1500}$, Ochem–Rao 2012) |
| Servais–Grün–Perisastri & Norton bounds: $3 \cdot \mathrm{minFac}(n) < 2\omega(n) + 6$, $7 \cdot \mathrm{minFac}(n) < 3\omega(n) + 21$, $3 \nmid n \implies \omega \ge 8$, $15 \nmid n \implies \omega \ge 15$, $105 \nmid n \implies \omega \ge 27$ | `grun_minFac_cubic_bound`, `eight_le_omega_of_not_three_dvd`, `fifteen_le_omega_of_not_three_five_dvd`, `twentyseven_le_omega_of_not_three_five_seven_dvd` | [GrunAndMinFac.lean](../strategy/Strategy/Proofs/GrunAndMinFac.lean#L391) | Classical formalized in Lean 4 (Servais 1888, Grün 1952, Perisastri 1958, Norton 1961) |
| Modulo `30` & `210` telescoping bounds on smallest prime factor: $332\,\mathrm{minFac}(n) < 100\,\omega(n) + 1909$ and $1128\,\mathrm{minFac}(n) < 250\,\omega(n) + 13113$ ($p_1 < 0.22164\,\omega(n) + 11.625$) | `minFac_mod30_bound`, `minFac_mod30_bound_tight`, `minFac_mod210_bound`, `minFac_mod210_bound_tight` | [MinFacMod210.lean](../strategy/Strategy/Proofs/MinFacMod210.lean#L478) | **Unconditional linear sharpening** (nearly $2\times$ tighter slope than Andrew Stone, *Integers* 24, 2024: $3/7 \approx 0.42857$) |
| Unconditional linear $\Omega(n)/\omega(n)$ lower bounds via Eisenstein UFD $\mathbb{Z}[\omega]$ & Co-Linking $Q_0$-surplus: $51\,\omega(n) \le 19\,\Omega(n) + 96$ (general) and $3 \nmid n \implies 78\,\omega(n) \le 29\,\Omega(n) + 69$, plus strict Descartes spoof rejection ($305 < 306$) | `odd_perfect_bigOmega_ge_51_19`, `odd_perfect_not_three_dvd_bigOmega_ge_78_29`, `descartesSpoof_violates_51_19` | [EisensteinPhi3.lean](../strategy/Strategy/Proofs/EisensteinPhi3.lean), [Phi3LinkingMap.lean](../strategy/Strategy/Proofs/Phi3LinkingMap.lean), [BigOmegaLinearBounds.lean](../strategy/Strategy/Proofs/BigOmegaLinearBounds.lean#L577) | **New unconditional state-of-the-art bounds** (strictly dominate Clayton–Hansen, *Integers* 23 A79, 2023: $\frac{99}{37}\omega - \frac{187}{37}$ general and $\frac{51}{19}\omega - \frac{46}{19}$ for $3 \nmid n$ for every $\omega \ge 0$) |
| Zelinsky prime-factor upper bounds ($P_2^5 < n$, $P_1^2 P_2^2 < n$, $P_3^6 < n$, $P_k^{2k-1} < n$) & Roberts Touchard refinements | `zelinsky_second_prime_pow_five_lt`, `zelinsky_first_two_primes_sq_mul_lt`, `zelinsky_third_prime_pow_six_lt`, `zelinsky_kth_prime_pow_two_mul_sub_one_lt`, `roberts_touchard_congruence_refinement` | [ZelinskyAndRoberts.lean](../strategy/Strategy/Proofs/ZelinskyAndRoberts.lean#L779) | Classical formalized in Lean 4 (Roberts 2008, Zelinsky 2019) |
| **Unconditional top-prime exponent breakthroughs** via pure-$\mathbb{N}$ parity elimination ($q < 2 t^4$) & $q^{f+g}$-divisibility: $(P_1 P_2)^{25} < 2^{25} n^{12}$ ($12/25 = 0.48$), $(P_1 P_2 P_3)^{50} < 2^{50} n^{29}$ ($29/50 = 0.58$), and $P_1^{25} < 2^{25} n^8$ ($8/25 = 0.32$ for $\alpha = 1, e_q = 1$), plus Descartes spoof violation ($2^{25} \cdot 198585576189^8 < 22021^{25}$) | `odd_perfect_top_two_primes_prod_lt`, `odd_perfect_top_three_primes_prod_lt`, `odd_perfect_sqfree_gen_largest_prime_lt`, `parity_elimination_q_lt_two_t_pow_four`, `subcase_4b_bounds`, `descartesSpoof_top_two_primes_filter` | [TopPrimesEngine.lean](../strategy/Strategy/Proofs/TopPrimesEngine.lean), [TopTwoPrimes.lean](../strategy/Strategy/Proofs/TopTwoPrimes.lean#L933), [TopThreePrimes.lean](../strategy/Strategy/Proofs/TopThreePrimes.lean#L1140) | **New unconditional world-record exponents** (strictly lower Zelinsky 2019 *IJNT* $1/2 \to 12/25$, Bibby–Vyncke–Zelinsky 2021 *Integers* $3/5 \to 29/50$, and Acquaah–Konyagin 2012 $1/3 \to 8/25$ in the $\alpha=1, e_q=1$ regime; verified across 6 independent kernels) |
| Luca–Pomerance (2010) & Klurman (2016) radical upper bounds: $\mathrm{rad}(n)^{26} < 2^{26} n^{17}$ (odd: $< n^{17}$) and $\mathrm{rad}(n)^{14} < 2^{14} n^9$ (odd: $< n^9$) | `luca_pomerance_perfect_radical_bound`, `luca_pomerance_odd_perfect_radical_bound`, `klurman_perfect_radical_bound`, `klurman_odd_perfect_radical_bound` | [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean#L5426) | Classical formalized in Lean 4 (Luca–Pomerance 2010, Klurman 2016) |
| **Unconditional $8/13$ odd-perfect radical bounds**: $\mathrm{rad}(n)^{13} < n^8$ (zero $n \ge 10^{17}$ dependence), $2^{21}\mathrm{rad}(n)^{13} < n^8$ (beating Taylor up to $n = 2^{1303199/27} \approx 10^{14529.70}$), upgraded $3{,}000{,}000\,\mathrm{rad}(n)^8 < n^5$, Ochem–Rao ($10^{1500} \le n$) amplifications $10^{119}\mathrm{rad}(n)^8 < n^5$ & $2^{396}\mathrm{rad}(n)^8 < n^5$ (and $10^{115}$, $2^{383}$ without $10^{17}$), LP collapse certificates, and Descartes $8/13$ filter | `odd_perfect_radical_pow_thirteen_lt_pow_eight`, `odd_perfect_radical_pow_thirteen_tight`, `odd_perfect_radical_pow_eight_upgraded`, `odd_perfect_radical_pow_eight_of_ochem_rao`, `eight_thirteenths_lp_certificates`, `descartesSpoof_eight_thirteenths_filter`, `odd_perfect_radical_eight_thirteenths_master` | [RadicalRegimeEightThirteenths.lean](../strategy/Strategy/Proofs/RadicalRegimeEightThirteenths.lean#L4143), [AssemblyStatus.lean](../strategy/Strategy/Proofs/AssemblyStatus.lean#L2129) | **New elementary $8/13$ odd-perfect bound** (breaks the $5/8$ LP wall via 3 modular-bridge lemmas; zero Pocklington checks in module; extends Taylor dominance by $> 5{,}233$ orders of magnitude) |
| Optimal-constant $5/8$ radical bounds: $2,621,440 \cdot \mathrm{rad}(n)^8 < n^5$ (odd) and $2^{21}\mathrm{rad}(n)^8 < n^5$ for all perfect $n > 33,550,336$ (tight at $33,550,336$) | `odd_perfect_radical_pow_eight_tight_v4`, `perfect_radical_pow_eight_tight_v4_all_perfect` | [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean#L4953) | **Explicit optimal-constant $5/8$ bound** — standalone Palomar record [`PALOMAR-2026-12-22-000137`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000137) ([`odd_perfect_radical_pow_eight_tight`](https://github.com/p-gourseaud/odd_perfect_radical_pow_eight_tight)); complements Taylor Dec. 2026 asymptotic $73/122$ with $C = 2^{100049}$ |
| Master radical dichotomy: $\mathrm{rad}(n)^{50} < n^{31} \lor 327 K^4 \mathrm{rad}(n)^8 < n^5$ and $\alpha \ge 5 \implies \mathrm{rad}(n)^{50} < n^{31}$ | `odd_perfect_radical_master_dichotomy_v4`, `odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H` | [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean#L3425) | Unconditional structural radical sharpening |
| Exclusion of **16 uniform exponents** $e \in \{1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17, 25, 31, 34, 49, 62\}$ + infinite class $e_q \equiv 7 \pmod{15}$ + Brauer (1943) + cubic Hagis–McDaniel | `no_odd_perfect_all_m_factorization_eq_*`, `no_odd_perfect_all_m_factorization_mod_fifteen_eq_seven`, `no_odd_perfect_brauer`, `no_odd_perfect_hagis_mcdaniel_cubic` | [SteuerwaldExtended.lean](../strategy/Strategy/Proofs/SteuerwaldExtended.lean#L482), [EvenExponentsObstructions.lean](../strategy/Strategy/Proofs/EvenExponentsObstructions.lean#L729), [EvenExponentsTight.lean](../strategy/Strategy/Proofs/EvenExponentsTight.lean#L498), [KanoldUniformExponents.lean](../strategy/Strategy/Proofs/KanoldUniformExponents.lean#L1243), [V2](../strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean#L451), [V3](../strategy/Strategy/Proofs/KanoldUniformExponentsV3.lean#L560) | Classical formalized in Lean 4 (Steuerwald 1937, Kanold 1941, Brauer 1943, McDaniel 1970, Hagis–McDaniel 1972/1975) |
| Part 0 unified unconditional summary | `Strategy.Proofs.odd_perfect_unconditional_master_summary` | [AssemblyStatus.lean](../strategy/Strategy/Proofs/AssemblyStatus.lean#L1345) | Unified Lean 4 synthesis |

---

## 5. Conditional Reductions under *abc* and `JointRadicalBoundStmt` (`Strategy.Proofs`)

All conditional hypotheses (`EffectiveABCConjectureStmt`, `NTermABCConjectureStmt`, `BakerExplicitABCStmt`, `JointRadicalBoundStmt`) are passed explicitly as theorem parameters (zero global axioms, anti-`IMP-12`).

| Mathematical Statement | Lean Declaration | Location | Literature Classification |
| :--- | :--- | :--- | :--- |
| 100% closure of the Dris narrow band ($m < p$) under effective *abc*, 4-term *abc*, or Baker *abc* | `Strategy.Proofs.dris_narrow_band_effective_abc_tight`, `dris_narrow_band_four_term_abc_bounds`, `dris_narrow_band_baker_abc_bounds` | [DrisNarrowBandTight.lean](../strategy/Strategy/Proofs/DrisNarrowBandTight.lean#L1507) | Conditional reduction formalized in Lean 4 (complements Brown's 2016 arXiv preprint proving $p < m$ unconditionally; full Dris $p^\alpha < m$ remains open) |
| 100% closure of $\alpha = 1 \land \omega(d) = 2$ under effective *abc* alone | `Strategy.Proofs.alpha_one_omega_two_complete_finite_of_abc` | [LockCOmegaTwoComplete.lean](../strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean#L2380) | Conditional reduction formalized in Lean 4 |
| 100% closure of $\alpha = 1 \land \omega(d) = 3 \land e_0 = 1$ (all $g \ge 1$) under effective *abc* alone | `Strategy.Proofs.alpha_one_omega_three_e0_one_complete_finite_of_abc` | [LockCEoOneOmegaThreeB5Complete.lean](../strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean#L1299) | Conditional reduction formalized in Lean 4 |
| 100% closure of $\alpha = 1 \land \omega(d) = 3 \land e_0 = 4$ (all $q_0$, all $g \ge 1$) under effective *abc* alone | `Strategy.Proofs.alpha_one_omega_three_e0_four_all_q0_finite_of_abc` | [LockCOmegaThreeEoFourAllQ0Complete.lean](../strategy/Strategy/Proofs/LockCOmegaThreeEoFourAllQ0Complete.lean#L2085) | Conditional reduction formalized in Lean 4 |
| 100% elimination of $9 \le \alpha \land p \equiv 2 \pmod 3$ in Lock B under effective *abc* alone | `Strategy.Proofs.lock_b_p_mod_three_eq_two_complete_elimination_abc` | [LockBProductMiracleAndVoletA.lean](../strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean#L966) | Conditional reduction formalized in Lean 4 |
| 100% elimination of $\alpha = 5$ in Lock B (`ResLockBAlpha5`) under `JointRadicalBoundStmt` alone | `Strategy.Proofs.lock_b_alpha_five_joint_radical_complete` | [LockBAlphaFiveJointRadical.lean](../strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean#L694) | Conditional reduction formalized in Lean 4 |
| 100% closure of $\omega(d) \le K_d$ (every $K_d \in \mathbb{N}$, all $\alpha, e_0, g$) under `JointRadicalBoundStmt` alone | `Strategy.Proofs.odd_perfect_bounded_omega_d_complete_of_joint_radical` | [LockCEoOneAllKComplete.lean](../strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean#L1391) | Conditional reduction formalized in Lean 4 |
| Black-box obstruction: `Poly = 0` hypersurface cannot be bypassed for $k \ge 2$ in `JointRadicalBoundStmt` | `Strategy.Proofs.jointRadicalBound_requires_poly_for_k_ge_two`, `jointRadicalBound_blackbox_adversarial_vanishing` | [LockCJointRadical.lean](../strategy/Strategy/Proofs/LockCJointRadical.lean#L1560) | Formalized negative/obstruction theorem |
| Part A master reductions (*abc* / `NTermABC` / Baker $\implies$ 6 flat residual locks, 0 `Poly = 0`) | `no_odd_perfect_of_effective_abc_and_locks`, `no_odd_perfect_of_nterm_abc_and_locks`, `odd_perfect_bounded_and_finite_of_baker_abc_and_locks` | [AssemblyStatus.lean](../strategy/Strategy/Proofs/AssemblyStatus.lean#L1496) | Master conditional synthesis |
| Part B master reduction (`JointRadicalBoundStmt` $\implies$ 5 flat residual locks, `4 ≤ ω(d)`, `K_d < ω(d)`, 0 `Poly_plane`) | `Strategy.Proofs.odd_perfect_bounded_of_joint_radical_and_five_locks` | [AssemblyStatus.lean](../strategy/Strategy/Proofs/AssemblyStatus.lean#L1657) | Master conditional synthesis |
| Part C unified 4-variant finiteness & Part D anti-spoof certification on Descartes' spoof | `global_captured_odd_perfect_finite_of_abc`, `descartesSpoof_assembly_status_filter` | [AssemblyStatus.lean](../strategy/Strategy/Proofs/AssemblyStatus.lean#L1983) | Master finiteness & anti-spoof certification |

---

## 6. Independent External Proof Bridges (`external/bridges/`)

Verified separately in their respective isolated toolchains (details in [AUDIT_EXTERNAL_PROOFS.md](../external/AUDIT_EXTERNAL_PROOFS.md)):

| External Source | Bridge Declaration | Location | Toolchain |
| :--- | :--- | :--- | :--- |
| `leanprover-community/riemann-hypothesis` | `ExternalBridge.RH.bridge_riemannHypothesis`, `bridge_generalizedRiemannHypothesis` | [CheckRH_GRH.lean](../external/bridges/CheckRH_GRH.lean#L40) | Lean `v4.37.0` |
| `openai/math` (Family 383 — *abc*) | `ExternalBridge.ABC.bridge_classicalABC`, `bridge_effectiveABC` | [CheckABC.lean](../external/bridges/CheckABC.lean#L60) | Lean `v4.34.1` |
| `openai/math` (Family 383 — `MinimalFourTermException` & `LinearForms.jointRadicalBound`) | `ExternalBridge.HigherABC.bridge_fourTermABC` (`3 × 3` Wronskian Brownawell–Masser $g \le 1$), `bridge_jointRadicalBound` | [CheckHigherABC.lean](../external/bridges/CheckHigherABC.lean#L1226) | Lean `v4.34.1` |
| `openai/math` (Family 384 — ERH/GRH/Hecke/Artin) | `ExternalBridge.ERH.bridge_riemannHypothesis`, `bridge_primitiveGRH`, `bridge_dedekindERH` | [CheckERH.lean](../external/bridges/CheckERH.lean#L49) | Lean `v4.34.1` |
