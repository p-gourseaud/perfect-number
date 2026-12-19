# Theorem Index (`perfect-number`)

A mathematician-friendly catalog mapping the major results in `perfect-number` to their exact Lean `v4.37.0` declarations, file paths, and **honest literature classification** (*Open conjecture*, *Classical formalized in Lean 4*, *Explicit-constant sharpening*, *Conditional reduction formalized in Lean 4*, or *External bridge*).

All proved declarations below compile with **0 `sorry`**, **0 `axiom`**, **0 `admit`**, **0 `unsafe`**, **0 `native_decide`**, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.

---

## 1. Open Conjectures (Only Two `sorry`s in the Repository)

| Mathematical Statement | Lean Declaration | Location | Status |
| :--- | :--- | :--- | :--- |
| No odd number is perfect ($\forall n,\ \mathrm{Odd}(n) \implies \neg \mathrm{Perfect}(n)$) | `PerfectNumber.no_odd_perfect` | [OddPerfect.lean](../PerfectNumber/OddPerfect.lean#L16) | **Open conjecture** (`sorry`) |
| Infinitely many even perfect numbers exist | `PerfectNumber.infinite_even_perfect` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L70) | **Open conjecture** (`sorry`) |
| Infinitely many even perfect numbers $\iff$ infinitely many Mersenne primes | `PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes` | [EvenPerfect.lean](../PerfectNumber/EvenPerfect.lean#L48) | **Proved** (classical reduction) |

---

## 2. Discharged Classical Theorems (`PerfectNumber/` & `assumptions/Assumptions/Proofs/`)

| Mathematical Statement | Lean Declaration | Location | Literature Classification |
| :--- | :--- | :--- | :--- |
| Euclid–Euler characterization: even perfect $\iff 2^{p-1}(2^p - 1)$ with $2^p - 1$ prime | `PerfectNumber.euclid_euler` | [Basic.lean](../PerfectNumber/Basic.lean#L111) | Classical formalized in Lean 4 |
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

## 3. Unconditional Structural & Lower-Bound Theorems (`Strategy.Proofs`)

| Mathematical Statement | Lean Declaration | Location | Literature Classification |
| :--- | :--- | :--- | :--- |
| Kühnel's theorem: $\omega(n) \ge 6$ for every odd perfect $n$ | `Strategy.Proofs.kuhnel_omega_ge_six` | [OmegaSixComplete.lean](../strategy/Strategy/Proofs/OmegaSixComplete.lean#L1079) | Classical formalized in Lean 4 (Kühnel 1949; literature record $\omega \ge 10$, Nielsen 2015) |
| Explicit lower bounds: $n \ge 10^{17}$ and $m \ge 984,555$ | `Strategy.Proofs.no_odd_perfect_below_10_pow_17`, `m_ge_984555` | [OmegaSixLowerBoundTight.lean](../strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean#L2575) | Elementary Lean 4 lower bound (computational record $n > 10^{1500}$, Ochem–Rao 2012) |
| Grün's bound & $3 \nmid n \implies \omega(n) \ge 8$ (and $\ge 15$, $\ge 27$ for $15 \nmid n$, $105 \nmid n$) | `Strategy.Proofs.grun_minFac_cubic_bound`, `eight_le_omega_of_not_three_dvd` | [GrunAndMinFac.lean](../strategy/Strategy/Proofs/GrunAndMinFac.lean#L391) | Classical formalized in Lean 4 (Grün 1952 / Sylvester 1888) |
| Optimal-constant $5/8$ radical bound (odd): $2,621,440 \cdot \mathrm{rad}(n)^8 < n^5$ | `Strategy.Proofs.odd_perfect_radical_pow_eight_tight_v4` | [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean#L4953) | **Explicit small-constant $5/8$ bound** (complements Taylor Dec. 2026 asymptotic $73/122$ with $C = 2^{100049}$) |
| Optimal-constant $5/8$ radical bound (all perfect $n > 33,550,336$): $2^{21}\mathrm{rad}(n)^8 < n^5$ (tight at $33,550,336$) | `Strategy.Proofs.perfect_radical_pow_eight_tight_v4_all_perfect` | [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean#L5143) | **Explicit optimal-constant dual bound** (all perfect numbers) |
| Master dichotomy: $\mathrm{rad}(n)^{50} < n^{31} \lor 327 K^4 \mathrm{rad}(n)^8 < n^5$ and $\alpha \ge 5 \implies \mathrm{rad}(n)^{50} < n^{31}$ | `Strategy.Proofs.odd_perfect_radical_master_dichotomy_v4`, `odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H` | [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean#L3425) | Unconditional structural radical sharpening |
| Exclusion of 10 uniform exponents $e \in \{5, 10, 12, 16, 17, 25, 31, 34, 49, 62\}$ | `no_odd_perfect_all_m_factorization_eq_{five,ten,twelve,sixteen,seventeen,twentyfive,thirtyone,thirtyfour,fortynine,sixtytwo}` | [KanoldUniformExponents.lean](../strategy/Strategy/Proofs/KanoldUniformExponents.lean#L1243), [V2](../strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean#L451), [V3](../strategy/Strategy/Proofs/KanoldUniformExponentsV3.lean#L560) | Classical formalized in Lean 4 (covered on paper by McDaniel 1970 & McDaniel–Hagis 1975) |
| Part 0 unified unconditional summary | `Strategy.Proofs.odd_perfect_unconditional_master_summary` | [AssemblyStatus.lean](../strategy/Strategy/Proofs/AssemblyStatus.lean#L1345) | Unified Lean 4 synthesis |

---

## 4. Conditional Reductions under *abc* and `JointRadicalBoundStmt` (`Strategy.Proofs`)

All conditional hypotheses (`EffectiveABCConjectureStmt`, `NTermABCConjectureStmt`, `BakerExplicitABCStmt`, `JointRadicalBoundStmt`) are passed explicitly as theorem parameters (zero global axioms, anti-`IMP-12`).

| Mathematical Statement | Lean Declaration | Location | Literature Classification |
| :--- | :--- | :--- | :--- |
| 100% closure of the Dris narrow band ($m < p$) under effective *abc*, 4-term *abc*, or Baker *abc* | `Strategy.Proofs.dris_narrow_band_effective_abc_tight`, `dris_narrow_band_four_term_abc_bounds`, `dris_narrow_band_baker_abc_bounds` | [DrisNarrowBandTight.lean](../strategy/Strategy/Proofs/DrisNarrowBandTight.lean#L1507) | Conditional reduction formalized in Lean 4 (Dris's $p < m$ is open unconditionally) |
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

## 5. Independent External Proof Bridges (`external/bridges/`)

Verified separately in their respective isolated toolchains (details in [AUDIT_EXTERNAL_PROOFS.md](../external/AUDIT_EXTERNAL_PROOFS.md)):

| External Source | Bridge Declaration | Location | Toolchain |
| :--- | :--- | :--- | :--- |
| `leanprover-community/riemann-hypothesis` | `ExternalBridge.RH.bridge_riemannHypothesis`, `bridge_generalizedRiemannHypothesis` | [CheckRH_GRH.lean](../external/bridges/CheckRH_GRH.lean#L40) | Lean `v4.37.0` |
| `openai/math` (Family 383 — *abc*) | `ExternalBridge.ABC.bridge_classicalABC`, `bridge_effectiveABC` | [CheckABC.lean](../external/bridges/CheckABC.lean#L60) | Lean `v4.34.1` |
| `openai/math` (Family 383 — `MinimalFourTermException` & `LinearForms.jointRadicalBound`) | `ExternalBridge.HigherABC.bridge_fourTermABC` (`3 × 3` Wronskian Brownawell–Masser $g \le 1$), `bridge_jointRadicalBound` | [CheckHigherABC.lean](../external/bridges/CheckHigherABC.lean#L1226) | Lean `v4.34.1` |
| `openai/math` (Family 384 — ERH/GRH/Hecke/Artin) | `ExternalBridge.ERH.bridge_riemannHypothesis`, `bridge_primitiveGRH`, `bridge_dedekindERH` | [CheckERH.lean](../external/bridges/CheckERH.lean#L49) | Lean `v4.34.1` |
