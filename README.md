# perfect-number

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.0-3B82F6)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.37.0-6366F1)](lake-manifest.json)
[![CI](https://img.shields.io/github/actions/workflow/status/p-gourseaud/perfect-number/ci.yml?branch=main&logo=githubactions&logoColor=white&label=CI)](https://github.com/p-gourseaud/perfect-number/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/p-gourseaud/perfect-number?logo=github&logoColor=white&label=Release&color=0969DA)](https://github.com/p-gourseaud/perfect-number/releases)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-2EA44F?logo=apache&logoColor=white)](LICENSE)<br>
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25443766-1682D4?logo=zenodo&logoColor=white)](https://doi.org/10.5281/zenodo.25443766)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000137.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000137)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-23-000143.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000143)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000091.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000091)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000286.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000286)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0007--6909--4737-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0007-6909-4737)

Formalization in **Lean `v4.37.0`** + **Mathlib `v4.37.0`** of classical, unconditional, and conditional results surrounding the **perfect number problem** (`Nat.Perfect n`, i.e. $\sigma(n) = 2n$), structured around two strictly separated open conjectures:

1. **Nonexistence of odd perfect numbers** — [`PerfectNumber/OddPerfect.lean`](PerfectNumber/OddPerfect.lean):
   `PerfectNumber.no_odd_perfect : ∀ n : ℕ, Odd n → ¬ Nat.Perfect n`.
2. **Infinitude of even perfect numbers** — [`PerfectNumber/EvenPerfect.lean`](PerfectNumber/EvenPerfect.lean):
   `PerfectNumber.infinite_even_perfect` and its proven equivalence with the infinitude of Mersenne primes (`PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes`).

The **Euclid–Euler theorem** characterizing even perfect numbers is fully proved in [`PerfectNumber/Basic.lean`](PerfectNumber/Basic.lean).

> **Formal transparency:** only the two open conjectures (`PerfectNumber/OddPerfect.lean:17` and `PerfectNumber/EvenPerfect.lean:364`) contain `sorry`. All **146 core Lean files** (**228,137 lines**, including **104 top-level proof modules**, 8 `LinearForms2Log/` submodules, and 6 `PadicLog/` submodules in `strategy/Strategy/Proofs/`) compile with **0 `axiom`**, **0 `admit`**, **0 `unsafe`**, **0 `native_decide`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
>
> **AI assistance disclosure:** this library was built by an independent AI engineer (`Pierre Gourseaud`) with substantial AI assistance from **Gemini 4 Neon (`xhigh`)** orchestrated via Antigravity CLI under deterministic Lean kernel gating and semantic-fidelity audits. See [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) for full methodology and human-responsibility details.

## Quick Verification (2 minutes)

```bash
lake exe cache get
./scripts/verify_all.sh
```

[`scripts/verify_all.sh`](scripts/verify_all.sh) runs the full `lake build`, strict `-DwarningAsError=true` checks on **53** core & roadmap modules (`Basic.lean`, `Assumptions.lean`, `Strategy.lean`, all `8/13`, `11/18`, `55/92` and Wave-2 wall-`1/2` modules, `AssemblyStatus.lean`, all 24 Horizon 1–3 roadmap modules including `LinearForms2Log/*`, `LockCMinimalExceptionDim3`, `LockCEoThreeQmaxTight`, `LockBAlphaFiveCardThreeAndFourTight`, `SecondPrimeFourTwentyFirsts`, `Phi3Phi5Obstruction`, `RestrainedBigOmega`, `OneRestrainedQ0Three`, `CyclotomicResidueDensity`, `SuperNortonPastenCoupling`, `Voie5BakerSharpBridge`, `Voie5OchemRaoWave2Hybrid`, and `RoadmapMasterSynthesis.lean`), a code-only scan across all **146** core `.lean` files confirming strictly 2 `sorry`s and 0 forbidden primitives, `#print axioms` on **150** key & master declarations (including all **12 master theorems** of [`AssemblyStatus.lean`](strategy/Strategy/Proofs/AssemblyStatus.lean) and all **3 master theorems** of [`RoadmapMasterSynthesis.lean`](strategy/Strategy/Proofs/RoadmapMasterSynthesis.lean)), and shell syntax checks.

## Key Formalized Results (0 `sorry`, standard axioms)

For a concise theorem-by-theorem catalog mapping mathematical statements to Lean declarations and honest literature status, see **[`docs/THEOREM_INDEX.md`](docs/THEOREM_INDEX.md)** (and the strategic research report **[`docs/RAPPORT_STRATEGIQUE_NOMBRES_PARFAITS_IMPAIRS.md`](docs/RAPPORT_STRATEGIQUE_NOMBRES_PARFAITS_IMPAIRS.md)**). The master Lean convergence hubs are **[`strategy/Strategy/Proofs/AssemblyStatus.lean`](strategy/Strategy/Proofs/AssemblyStatus.lean)** (6 named residual lock structures, **12 master theorems** — Parts 0, A–H) and **[`strategy/Strategy/Proofs/RoadmapMasterSynthesis.lean`](strategy/Strategy/Proofs/RoadmapMasterSynthesis.lean)** (**3 master theorems** — Parts I, J & K, covering all 23 pure-Mathlib Horizon 1–3 roadmap modules).

### 1. 100% Unconditional Results (Part 0, zero external conjectures)

| Domain | Key Result Proved in Lean 4 | Module |
| :--- | :--- | :--- |
| **Discharged classics & even corollaries** | Euclid–Euler (triangular form, last digit `6`/`8`, `≡ 1 mod 9`, sum of odd cubes, `496`/`8128`/`33550336`, `¬ IsSquare`, `¬ IsPrimePow`, `∑ 1/d = 2`), Euler (`p^α m^2`), Sylvester (`105 ∤ n`, `ω(n) ≥ 5`), Touchard, Dickson, Acquaah–Konyagin (`p < (3n)^{1/3}`), Nielsen (`n < 2^{4^ω}`), Hornfeck–Wirsing | [`PerfectNumber/EvenPerfect.lean`](PerfectNumber/EvenPerfect.lean), [`assumptions/Assumptions/Proofs/`](assumptions/Assumptions/Proofs.lean) |
| **Kühnel, Zelinsky, `minFac`, `Ω/ω` & top-primes bounds** | Complete **`ω(n) ≥ 6`** (Kühnel 1949), **`n ≥ 10^{17}`**, **`m ≥ 984,555`**, `15 · rad(m) ≤ m`, `Ω(n) ≥ 15` (`≥ 19` if `α ≥ 5`), Servais–Grün–Perisastri, Norton (`3/15/105 ∤ n ⇒ ω ≥ 8/15/27`), mod-`210` **`1128 · minFac(n) < 250 · ω(n) + 13113`** (`0.2216 ω`), **new unconditional `Ω/ω` records** (Palomar-verified `PALOMAR-2026-12-24-000091`) **`51 · ω(n) ≤ 19 · Ω(n) + 96`** (general, rejecting Descartes' spoof `305 < 306`) and **`78 · ω(n) ≤ 29 · Ω(n) + 69`** (`3 ∤ n`, strictly dominating Clayton–Hansen 2023), **new unconditional top-prime exponent records** (Palomar-verified `PALOMAR-2026-12-24-000286`) **`(P₁ · P₂)^{25} < 2^{25} · n^{12}`** (`12/25 = 0.48 < 1/2` of Zelinsky 2019), **`(P₁ · P₂ · P₃)^{50} < 2^{50} · n^{29}`** (`29/50 = 0.58 < 3/5` of Bibby–Vyncke–Zelinsky 2021), and **`P₁^{25} < 2^{25} · n^8`** (`8/25 = 0.32 < 1/3` for `α = 1, e_q = 1`, rejected by Descartes' spoof by `> 4.5 × 10^{10}`), Zelinsky (`P_k^{2k-1} < n`), Roberts | [`OmegaSixComplete.lean`](strategy/Strategy/Proofs/OmegaSixComplete.lean), [`GrunAndMinFac.lean`](strategy/Strategy/Proofs/GrunAndMinFac.lean), [`MinFacMod210.lean`](strategy/Strategy/Proofs/MinFacMod210.lean), [`BigOmegaLinearBounds.lean`](strategy/Strategy/Proofs/BigOmegaLinearBounds.lean), [`TopPrimesEngine.lean`](strategy/Strategy/Proofs/TopPrimesEngine.lean), [`TopTwoPrimes.lean`](strategy/Strategy/Proofs/TopTwoPrimes.lean), [`TopThreePrimes.lean`](strategy/Strategy/Proofs/TopThreePrimes.lean), [`ZelinskyAndRoberts.lean`](strategy/Strategy/Proofs/ZelinskyAndRoberts.lean) |
| **Explicit radical regime (`49/82` global world record, `3 ∤ n` `9/16`, `H1` `15/26`, Exact Tier C `rad^2 < n` & `55/92`)** | **New unconditional all-perfect & odd-perfect world record (`49/82 ≈ 0.59756 < 55/92 < 73/122 < 3/5`)**: **`rad(n)^{82} < n^{49}`** for every odd perfect $n$ and every **perfect (even or odd) $n > 8128$** (sharp at $8128$), and universally **`rad(n)^{82} < 2^{86} n^{49}`** for all perfect $n \ge 1$ (sharp at $6$), strictly dominating `55/92` (`2 · rad^{92} < n^{55}`), Bradley Taylor Dec. 2026 (`45 · rad^{122} < n^{73}`, vs `2^{100049}`, **zero crossover**), and `3/5` (`rad^5 < n^3`); **new unconditional `3 ∤ n` world record (`9/16 = 0.5625`)**: **`rad(n)^{16} < 2^{24} n^9`**, `rad(n)^{100} < 2^{150} n^{57}`, 5-line `rad(n)^{12} < 24 n^7` (`7/12`), and constant-`1` `rad(n)^7 < n^4` for $n \ge 10^{56}$ (or under Ochem–Rao); **new unconditional Branch `H1` (`e_q ≥ 2`) world record (`15/26 ≈ 0.5769`)**: **`rad(n)^{26} < n^{15}`** (const `1`, and `rad(n)^{20} < n^{11}` for `q ∣ (p+1)/2`); **Exact Tier C (`rad(n)^2 < n`) unconditional atlas** (composite $2e+1 \ge 15$, $e=4$, $e=2 \land q^2 \mid (p+1)/2$, non-dominant $M_1$, high-$\omega$, product pinch, `(k=1,s=1)` Pell kill); plus `55/92` all-perfect & Ochem–Rao amplifications, `11/18`, `8/13`, Palomar $5/8$, Luca–Pomerance (`17/26`), and Klurman (`9/14`) | [`RadicalRegimeWorldRecord49_82.lean`](strategy/Strategy/Proofs/RadicalRegimeWorldRecord49_82.lean), [`RadicalRegimeNotThreeDvdNineSixteenths.lean`](strategy/Strategy/Proofs/RadicalRegimeNotThreeDvdNineSixteenths.lean), [`RadicalRegimeH1Phi5Resultants.lean`](strategy/Strategy/Proofs/RadicalRegimeH1Phi5Resultants.lean), [`RadicalHalfWallUnconditionalRegimes.lean`](strategy/Strategy/Proofs/RadicalHalfWallUnconditionalRegimes.lean), [`RadicalRegimeAllPerfect55_92.lean`](strategy/Strategy/Proofs/RadicalRegimeAllPerfect55_92.lean), [`RadicalRegimeWorldRecord55_92.lean`](strategy/Strategy/Proofs/RadicalRegimeWorldRecord55_92.lean), [`RadicalRegimeOchemMaster.lean`](strategy/Strategy/Proofs/RadicalRegimeOchemMaster.lean), [`RadicalRegimeEightThirteenths.lean`](strategy/Strategy/Proofs/RadicalRegimeEightThirteenths.lean), [`RadicalRegimeTight.lean`](strategy/Strategy/Proofs/RadicalRegimeTight.lean) |
| **Uniform & constrained exponents** | Lean 4 formalization of the exclusion of **16 uniform exponents** $e \in \{1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17, 25, 31, 34, 49, 62\}$ + infinite class $e_q \equiv 7 \pmod{15}$ + Brauer (1943) + cubic Hagis–McDaniel (covered on paper by Steuerwald 1937, Kanold 1941, McDaniel 1970, Hagis–McDaniel 1972/1975) | [`SteuerwaldExtended.lean`](strategy/Strategy/Proofs/SteuerwaldExtended.lean), [`EvenExponentsTight.lean`](strategy/Strategy/Proofs/EvenExponentsTight.lean), [`KanoldUniformExponents.lean`](strategy/Strategy/Proofs/KanoldUniformExponents.lean), [`V2`](strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean), [`V3`](strategy/Strategy/Proofs/KanoldUniformExponentsV3.lean) |
| **Structural tooling & Horizon 1–3 pure-Mathlib breakthroughs (Part I)** | **New unconditional world-record `P₂(n)^{21} < 2700 n^4`** (`4/21 < 1/5`), `P₃(n)^{13} < 28 n^2`, universal `P_k(n)^{4k+1} < 8k^3 n^2`, top-`k` prime product `49/82`; **Voie III restrained & `Φ₃(Φ₅)`** (`11 ω ≤ 4 Ω + n₄ + 21`, `3 ∤ n ⇒ 178 ω ≤ 57 Ω + 74 n₄ + 185`, Ochem–Zelinsky July 2026 `q₀ = 3` (`3^4 ∣ n`) for 1-restrained OPNs, `k ≤ 13`, 3-adic conservation law, universal `Φ₃(Φ₅)` Eisenstein obstruction); **unconditional 2-log Laurent/$p$-adic/complex stack (`LinearForms2Log/*`)** (`real_two_log_lower_explicit`, finiteness of `|a^x - b^y| = k`); **Pell-7 Skolem sieve** (`t ∈ {1, 3, 13, 19, 31, 61, 97}` completely solved, sharp `19 ≤ t` for `b ≥ 1`, `37 ≤ t` for `b ≥ 2`, `19^2 > 7^3` & `37^6 > 7^{11}` local `1/3`-rupture, `8 ≤ b_r ∧ 37 ≤ t_r` `3/10`-dichotomy); **Dris global valuation invariant**, Fermat Euler prime Dris + Tier C closure, CRT cyclotomic residue density (`filteredK1Density 43 = 1360/6561`), and `LogScaleBounds` (`HasLogBound` + `IntervalDyadicReal`) | [`SecondPrimeFourTwentyFirsts.lean`](strategy/Strategy/Proofs/SecondPrimeFourTwentyFirsts.lean), [`Phi3Phi5Obstruction.lean`](strategy/Strategy/Proofs/Phi3Phi5Obstruction.lean), [`RestrainedBigOmega.lean`](strategy/Strategy/Proofs/RestrainedBigOmega.lean), [`OneRestrainedQ0Three.lean`](strategy/Strategy/Proofs/OneRestrainedQ0Three.lean), [`LinearForms2Log/`](strategy/Strategy/Proofs/LinearForms2Log/Pell7SkolemSieve.lean), [`DrisGlobalValuationInvariant.lean`](strategy/Strategy/Proofs/DrisGlobalValuationInvariant.lean), [`CyclotomicResidueDensity.lean`](strategy/Strategy/Proofs/CyclotomicResidueDensity.lean), [`LogScaleBounds.lean`](strategy/Strategy/Proofs/LogScaleBounds.lean), [`RoadmapMasterSynthesis.lean`](strategy/Strategy/Proofs/RoadmapMasterSynthesis.lean) |

<details>
<summary><strong>Figure:</strong> Quantitative comparison of unconditional radical upper bounds (new odd-perfect 11/18 bound 2<sup>37</sup>rad<sup>18</sup> &lt; n<sup>11</sup>, 2<sup>30</sup> at 8/13, Palomar 5/8 sharpness, Descartes anti-spoof filter &amp; exact Taylor crossover at 10<sup>19409.94</sup>)</summary>

![Quantitative comparison of unconditional radical upper bounds for perfect numbers](docs/figures/radical_bounds_comparison.svg)

*Generated reproducibly from exact Lean-verified constants via [`scripts/generate_figures.py`](scripts/generate_figures.py). See also the conditional regime coverage atlas in [`strategy/README.md`](strategy/README.md#3-residual-locks--open-fronts).*

</details>

### 2. Conditional Reductions under *abc* and `JointRadicalBound`

- **Part A (*abc* alone, 0 `Poly = 0` hypersurface, anti-`IMP-12`)** — `no_odd_perfect_of_effective_abc_and_locks`, `no_odd_perfect_of_nterm_abc_and_locks`, `odd_perfect_bounded_and_finite_of_baker_abc_and_locks`:
  - **100%** of the Dris narrow band ($m < p$), **100%** of $\alpha = 1 \land \omega(d) = 2$ ([`LockCOmegaTwoComplete.lean`](strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean)), **100%** of $\alpha = 1 \land \omega(d) = 3 \land e_0 \in \{1, 4\}$ ([`LockCEoOneOmegaThreeB5Complete.lean`](strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean), [`LockCOmegaThreeEoFourAllQ0Complete.lean`](strategy/Strategy/Proofs/LockCOmegaThreeEoFourAllQ0Complete.lean)), and **100%** of $9 \le \alpha \land p \equiv 2 \pmod 3$ ([`LockBProductMiracleAndVoletA.lean`](strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean)) are closed under effective *abc* alone.
  - The problem is reduced to **6 flat residual locks** (`ResLockBNot3`, `ResLockBAlpha5`, `ResLockBAlphaGe17`, `ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) and a single finite bound `B`.
- **Part B (`JointRadicalBoundStmt` alone, 0 `Poly_plane`)** — `odd_perfect_bounded_of_joint_radical_and_five_locks`:
  - **`ResLockBAlpha5` is 100% eliminated** (`6 → 5` residual locks, [`LockBAlphaFiveJointRadical.lean`](strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean)).
  - **100%** of $\omega(d) \le \max(K_d, 3)$ is closed for every $K_d \in \mathbb{N}$ (all $\alpha \ge 1, e_0 \ge 1, g \ge 1$, [`LockCEoOneAllKComplete.lean`](strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean)): all 5 remaining residual locks satisfy $4 \le \omega(d)$ and $K_d < \omega(d)$ (as well as $K_p < |S_p|$ on both Lock `B` residuals).
- **Part C (`global_captured_odd_perfect_finite_of_abc`)**: unified finiteness of all captured regimes (0 `Poly = 0`) across all 4 *abc* variants.
- **Part D (`descartesSpoof_assembly_status_filter`)**: symbolic anti-spoof certification on $198,585,576,189 = 22021 \cdot 3003^2$.
- **Part H (`odd_perfect_radical_wall_half_wave2_master`) — Breaking the Asymptotic `1/2` Radical Wall (`Tier B`) & Classical *abc* `H1`**:
  - **Tier B breakthrough (`JointRadicalBoundStmt`, independent of $\omega(n)$)**: for every $\delta > 0$, $\mathrm{rad}(n) \le A \cdot n^{1/2 + \delta}$ outside finitely many fixed nonzero hypersurfaces `Poly r = 0` (`1 ≤ r ≤ Rmax`, with explicit low-rank slices `4/7 + ε` at `r ≤ 8` and `6/11 + ε` at `r ≤ 16`), together with sub-polynomial smoothness of the index $d = \sigma(m^2)/p^\alpha$ ($P_1(d) \le A \cdot n^\delta$) and super-polynomial gap $c_L R^{2(5/3)^L} < n$ whenever $n \le \mathrm{rad}(n)^2$ and $p < R \mid m$ ([`RadicalWallHalfJointRadical.lean`](strategy/Strategy/Proofs/RadicalWallHalfJointRadical.lean)).
  - **Classical *abc* (`ABCConjectureStmt`, zero `Poly = 0`)**: $\mathrm{rad}(n) \le C \cdot n^{1/2 + 1/(8e - 4) + \varepsilon}$ for every $e \ge 3$ in Branch `H1` ([`RadicalRegimeH1ClassicABC.lean`](strategy/Strategy/Proofs/RadicalRegimeH1ClassicABC.lean)).
- **Parts I, J & K (`RoadmapMasterSynthesis.lean`) — Horizon 1–3 Roadmap Consolidation**:
  - **Lock B `ResLockBAlpha5` tight upgrade (`EffectiveABC` alone)** ([`LockBAlphaFiveCardThreeAndFourTight.lean`](strategy/Strategy/Proofs/LockBAlphaFiveCardThreeAndFourTight.lean)): **100%** of `|S_p| = 3` closed for **all `P.p`** (`< K(1/96)^68`, upgrading `3 ≤ |S_p| ≤ 5` → **`4 ≤ |S_p| ≤ 5`**), forced `q ∣ P.u` for every `v_p = 2` preimage, and **100%** of `|S_p| = 4` (`< K(1/96)^337`) and `gcd(P.p - 1, 105) = 1` (`< K(1/96)^302`) closed when `P.p % 3 = 2` (forcing `|S_p| = 5`, `v_p = 1`, and `5 ∣ p - 1 ∨ 7 ∣ p - 1`).
  - **Lock C dim-3 (`EffectiveABC` alone, 0 `Poly`)** ([`LockCPolyVanishingDim3.lean`](strategy/Strategy/Proofs/LockCPolyVanishingDim3.lean), [`LockCMinimalExceptionDim3.lean`](strategy/Strategy/Proofs/LockCMinimalExceptionDim3.lean), [`LockCEoThreeQmaxTight.lean`](strategy/Strategy/Proofs/LockCEoThreeQmaxTight.lean)): **100%** of `¬ (q₂ ∣ g)` (zero side conditions), `a₀ + b₀ ≠ 2`, and `3 ≤ e₂` (all `g ≥ 1`) closed at `ω(d) = 3, e₀ = 3, q₀ = q_max`, plus all forced cyclotomic cylinders (`b ≠ 5`) and the pure-`ℕ` cyclotomic gcd obstruction (`a₂ ≥ 1 ∧ q₂ ∣ g ⇒ 1 < gcd(2e₁ + 1, 7b₁)`).
  - **Voie 5 sharp Baker bridge & Ochem–Rao Wave 2** ([`Voie5BakerSharpBridge.lean`](strategy/Strategy/Proofs/Voie5BakerSharpBridge.lean), [`Voie5OchemRaoWave2Hybrid.lean`](strategy/Strategy/Proofs/Voie5OchemRaoWave2Hybrid.lean)): optimal prime-product `BakerExplicitABC → EffectiveABC`, crushed Dris narrow-band impossibility under Ochem–Rao + explicit Baker, `49/82` Ochem–Rao amplifications, and Tier C super-corridor.
  - **Horizon 3 Super-Norton × Pasten Dec 2026 × `abc` × GRH** ([`SuperNortonPastenCoupling.lean`](strategy/Strategy/Proofs/SuperNortonPastenCoupling.lean)): uniform-in-`ω` global super-polynomial radical growth under Pasten Dec 2026, Super-Norton × `abc` spread-degree trilemma, pure-Mathlib discharge of `EffectiveLinnikERHStmt` from Bach's explicit `θ`-lower bound, and explicit GRH × Pasten × `abc` trilemma.

### 3. What Remains Open (Honest Frontier)

The conjecture `PerfectNumber.no_odd_perfect` remains open. The irreducible residual obstructions identified are:
1. the unbounded regime $\omega(d) \to \infty$ and $|S_p| \to \infty$ (beyond any finite ceiling $K_d, K_p$);
2. the unavoidable presence of exceptional hypersurfaces `Poly = 0` for $k \ge 2$ in `JointRadicalBoundStmt` (proved as a black-box obstruction in [`LockCJointRadical.lean`](strategy/Strategy/Proofs/LockCJointRadical.lean));
3. under *abc* alone (Part A), the residuals `ω(d) = 3, e₀ ∈ {2, 3}` (including the unique $e_0 = 2$ survivor at $g = 1, q_0 = q_{\max}$) and the simultaneous growth of squarefree parts `s₀, s₁, s₂, sA, sB > S` in Lock B.

## Methodology & AI Disclosure

This repository was developed as an AI-assisted formalization and proof-engineering project using **Gemini 4 Neon (`xhigh`)** orchestrated through **Antigravity CLI** (agent specs in [`.agents/agents/`](.agents/agents/), historical sprint harness in [`scripts/run_autonomous_teamwork.sh`](scripts/run_autonomous_teamwork.sh) — whose sprint state files `PROOF_PLAN.md`, `PROGRESS.md`, `state/backlog.md` are preserved on Git tag `archive/pre-cleanup-v11`). Every proved theorem is deterministically checked by the Lean `v4.37.0` kernel (`0` non-standard axioms), and human-readable statement audits (`IMP-06`, `IMP-08`, `IMP-12`, anti-spoof) are documented transparently in [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md).

## Repository Architecture

```text
.
├── PerfectNumber.lean           # Root entry point
├── PerfectNumber/               # Basic (Euclid–Euler), OddPerfect (conjecture), EvenPerfect (conjecture + Mersenne)
├── assumptions/                 # Literature statements (...Stmt / Assume...) + discharged proofs (0 sorry)
├── strategy/                    # 5 tracks, 104 top-level proof modules (+ 14 submodules), AssemblyStatus & RoadmapMasterSynthesis (0 sorry)
├── docs/                        # LEAN4_GUIDE.md, THEOREM_INDEX.md, RAPPORT_STRATEGIQUE_NOMBRES_PARFAITS_IMPAIRS.md & SVG figures
├── literature/                  # Chronological literature review (DOIs, theorems, 2026 Lean 4 advances)
├── external/                    # Isolated Git submodules (RH/GRH, openai/math abc/HigherABC/ERH) + bridges & audit
├── scripts/                     # verify_all.sh (one-command audit), verify_external_proofs.sh, generate_figures.py & swarm runner
├── AGENTS.md & .agents/         # Rules and configuration for specialized Lean 4 agents
├── AI_DISCLOSURE.md             # Full transparency statement on Gemini 4 Neon (xhigh) & human verification
├── CITATION.cff & LICENSE       # Citation metadata (v1.0.0) and Apache-2.0 license
├── lean-toolchain               # leanprover/lean4:v4.37.0
└── lakefile.toml                # Lake libraries: PerfectNumber, Assumptions, Strategy
```

```mermaid
flowchart LR
    subgraph Root["Core Library (Lean v4.37.0 - Standard Axioms Only)"]
        PN["PerfectNumber/ (Euclid-Euler + 2 open sorrys)"]
        AS["Assumptions/ (Specs + discharged proofs, 0 sorry)"]
        subgraph Tracks["Strategy/ (5 Tracks, 104 Top-Level Modules + 14 Submodules, 0 sorry)"]
            T4["Track 4: Radical 49/82 & 9/16 (3∤n), P2^21, Restrained q0=3, Tier B 1/2+δ"]
            T3["Track 3: 16 Uniform Exponents & Phi3(Phi5)"]
            T5["Track 5: Dris Global Valuation, Pell-7 Skolem & Baker Bridge"]
            T1["Track 1: Lock B (m < p^a, |S_p|>=4)"]
            T2["Track 2: Lock C (p^a < m, Dim-3 Poly=0 & e0=3) + Super-Norton x Pasten"]
        end
        ASM["AssemblyStatus (Parts 0, A-H) & RoadmapMasterSynthesis (Parts I-K)"]
    end

    subgraph Ext["Isolated external/ Submodules (NOT imported by root)"]
        RH["RH / GRH (v4.37.0)"]
        ABC["openai/math: abc, HigherABC, ERH (v4.34.1)"]
    end

    PN --> AS
    AS --> Tracks
    T4 & T3 & T5 & T1 & T2 --> ASM
    RH -. "separate audit bridges" .-> AS
    ABC -. "separate audit bridges" .-> AS
```

## Standalone Palomar / `lake comparator` Packages

Selected self-contained results from this library are also packaged as standalone Lean 4 `Challenge`/`Solution` repositories verified by `lake comparator` (Lean kernel + independent checkers) for registration in the [Palomar registry](https://palomar-registry.org/):

- **Explicit $5/8$ radical bound (unconditional)** — [`p-gourseaud/odd_perfect_radical_pow_eight_tight`](https://github.com/p-gourseaud/odd_perfect_radical_pow_eight_tight) — **Registered as [`PALOMAR-2026-12-22-000137`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000137)** (`v1`).
- **Effective finiteness under *abc* and `JointRadicalBound` $P = 0$ obstruction** — [`p-gourseaud/odd_perfect_abc_finiteness`](https://github.com/p-gourseaud/odd_perfect_abc_finiteness) — **Registered as [`PALOMAR-2026-12-23-000143`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000143&version=1)** (`v1`).
- **Unconditional linear $\Omega(n)/\omega(n)$ lower bounds ($51/19$ general and $78/29$ for $3 \nmid n$)** — [`p-gourseaud/odd_perfect_bigomega_linear_bounds`](https://github.com/p-gourseaud/odd_perfect_bigomega_linear_bounds) — **Registered as [`PALOMAR-2026-12-24-000091`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000091)** (`v1`).
- **Unconditional upper bounds on the products of the two and three largest prime factors ($12/25$, $29/50$, and $8/25$)** — [`p-gourseaud/odd_perfect_top_primes`](https://github.com/p-gourseaud/odd_perfect_top_primes) — **Registered as [`PALOMAR-2026-12-24-000286`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000286)** (`v1`).
- **Elementary $11/18$ odd-perfect radical bounds & Ochem–Rao amplifications** — [`p-gourseaud/odd_perfect_radical_eleven_eighteenths`](https://github.com/p-gourseaud/odd_perfect_radical_eleven_eighteenths) — standalone 52-module `Challenge`/`Solution` package locally verified across all 6 independent kernels via `lake comparator --paranoid` (prepared for Palomar submission).

## Documentation and External Verification

- **[`docs/THEOREM_INDEX.md`](docs/THEOREM_INDEX.md)**: mathematician-friendly index of all major Lean 4 theorems and their literature status.
- **[`strategy/README.md`](strategy/README.md)**: detailed map of the 5 tracks, 104 top-level proof modules (+ 14 submodules), and 6 flat locks.
- **[`docs/LEAN4_GUIDE.md`](docs/LEAN4_GUIDE.md)**: Lean `v4.37.0` conventions, `module` system, guardrails, and audit commands.
- **[`literature/README.md`](literature/README.md)**: scientific review and DOI references (including Klurman 2016 and Taylor Dec. 2026).
- **[`AI_DISCLOSURE.md`](AI_DISCLOSURE.md)**: AI assistance disclosure, human accountability, and semantic-fidelity audit design.
- **[`external/AUDIT_EXTERNAL_PROOFS.md`](external/AUDIT_EXTERNAL_PROOFS.md)**: independent audit of external proofs (RH/GRH, ERH, *abc* & `HigherABC`):
  ```bash
  ./scripts/verify_external_proofs.sh --rh
  ./scripts/verify_external_proofs.sh --abc
  ./scripts/verify_external_proofs.sh --four-term --higher-abc
  ```
- **Pre-cleanup archive**: the full history of autonomous sprints and exploratory logs prior to publication cleanup is preserved on Git tag `archive/pre-cleanup-v11`.

## Citation & License

Licensed under the [Apache License 2.0](LICENSE) (matching Mathlib). Citation metadata — including the Zenodo Concept DOI [`10.5281/zenodo.25443766`](https://doi.org/10.5281/zenodo.25443766) (all versions; `v1.0.0`: [`10.5281/zenodo.25443767`](https://doi.org/10.5281/zenodo.25443767)) and author ORCID [`0009-0007-6909-4737`](https://orcid.org/0009-0007-6909-4737) — is provided in [`CITATION.cff`](CITATION.cff).
