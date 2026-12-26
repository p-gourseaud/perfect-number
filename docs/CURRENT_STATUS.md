# Current Status & Honest Frontier (`perfect-number`)

> **Snapshot date:** December 26, 2026 (`HEAD`: `44cdb65` on `feat/categorical-bridges-opn`)  
> **Toolchain:** Lean `v4.37.0` + Mathlib `v4.37.0` (100% pure Mathlib at root, zero external `TauCeti` dependency)  
> **One-command verification:** [`scripts/verify_all.sh`](../scripts/verify_all.sh) — **EXIT `0`**

This document gives a single, up-to-date, honest view of what has been formally proved in Lean 4, **which historical walls have already been broken through**, and **what genuinely remains open** for both conjectures of the perfect number problem. Older campaign snapshots and superseded wall reports have been retired from `docs/` (all remain preserved in Git history). For a strict ranking of results publishable as scientific advances over the state of the art, see [`docs/PUBLISHABLE_RESULTS.md`](PUBLISHABLE_RESULTS.md).

---

## 1. Machine-Verified Repository Dashboard

| Metric | Verified Value | Audit Basis |
| :--- | :---: | :--- |
| **Core `.lean` files** | **291** (`446,181` lines) | `PerfectNumber.lean` (1) + `PerfectNumber/` (3) + `assumptions/` (15) + `strategy/` (272) |
| **Proof modules in `strategy/Strategy/Proofs/`** | **263** (`249` top-level + `8` `LinearForms2Log/` + `6` `PadicLog/`) | `0 sorry`, `0` forbidden primitives, `0` new global `instance` (`IMP-06`) |
| **Master convergence synthesis hubs** | **10** acyclic hubs (Parts `0`, `A–Z`, `AA–CC`, `E1–E4`) | See §5 |
| **Full `lake build`** | **8,869 jobs** (`EXIT 0`) | `./scripts/verify_all.sh` |
| **Strict `-DwarningAsError=true` check** | **198 / 198 modules** | `./scripts/verify_all.sh` |
| **Axiom purity (`#print axioms`)** | **1,258 / 1,258 declarations** | Strictly `⊆ [propext, Classical.choice, Quot.sound]` |
| **Open-conjecture `sorry`s** | **Exactly 2** | [`PerfectNumber/OddPerfect.lean`](../PerfectNumber/OddPerfect.lean#L17) & [`PerfectNumber/EvenPerfect.lean`](../PerfectNumber/EvenPerfect.lean#L364) |
| **Forbidden primitives (`axiom`/`admit`/`unsafe`/`native_decide`)** | **0** | Code-only scan across all 291 core `.lean` files |

### Epistemic Labels Used Throughout

- **`[PROVED IN LEAN]`**: 100% unconditional theorem (zero external conjectures, zero unformalized numerical tables), standard axioms only.
- **`[CONDITIONAL — PROVED IN LEAN]`**: formally proved implication or direct impossibility (`→ False`) under explicit standard literature hypotheses from [`ExternalConjectures.lean`](../assumptions/Assumptions/ExternalConjectures.lean) or [`OddPerfect.lean`](../assumptions/Assumptions/OddPerfect.lean) (zero global axioms, strictly anti-`IMP-12`).
- **`[REFUTED + COUNTEREXAMPLE]`**: candidate lemma, shortcut, or hypothesis formally disproved in Lean 4 or falsified by an explicit counterexample.
- **`[OPEN BARRIER]`**: genuine remaining mathematical obstruction.

---

## 2. Headline Verdict on the Two Open Conjectures

| Conjecture | Current Status (Dec. 26, 2026) | Label |
| :--- | :--- | :---: |
| **`PerfectNumber.no_odd_perfect`** ($\forall n,\ \mathrm{Odd}(n) \implies \neg\mathrm{Perfect}(n)$) | **OPEN.** Both unconditionally and under standard literature conjectures (`abc`, `EffectiveABC`, `BakerExplicitABC`, `FourTermABC`, `MinimalFourTermException`, `JointRadicalBound`, `TruncatedVojtaSigmaSurface`, `UniformMordell`, `RH`/`GRH`/`ERH`, `PastenDec2026`, `Ochem–Rao`), the global nonexistence theorem remains unproved — though major walls across **all 5 tracks** have fallen (see §3). | **`[OPEN BARRIER]`** |
| **`PerfectNumber.infinite_even_perfect`** ($\iff$ infinitely many Mersenne primes $M_p = 2^p - 1$) | **OPEN over $\mathbb{Z}$.** Four structural barriers (**M1–M4**, §6.2) block all known sieve, *abc*/Vojta, and GRH/ERH methods (with **M2** and **M3** formally proved as no-go theorems in Lean 4). The exact **$\mathbb{F}_2[T]$ function-field analogue** (infinitely many irreducible $\Phi_p(T) = (T^p-1)/(T-1)$) **is proved under ERH**. | **`[OPEN BARRIER]`** ($\mathbb{Z}$) / **`[CONDITIONAL — PROVED IN LEAN]`** ($\mathbb{F}_2[T]$) |

---

## 3. Historical Walls Broken Through (What Fell)

Every former wall below was previously an open bottleneck in earlier phases of the repository and has since been **formally breached or closed in Lean `v4.37.0`**:

| # | Former Wall / Bottleneck | Current Breakthrough Proved in Lean `v4.37.0` | Epistemic Status | Primary Module(s) |
| :-: | :--- | :--- | :---: | :--- |
| **1** | **Global radical barrier `< 3/5` (`5/8 → 8/13 → 11/18 → 55/92 → 49/82 → 43/72`) & Taylor's `2^{100049}` constant** | **$\operatorname{rad}(n)^{62} < n^{37}$** (`37/62 ≈ 0.596774`, constant `1`) for all OPNs and all perfect $n > 8128$ ($2^{65}$ universal, zero crossover over Taylor `73/122`), coupled with **Haowen Deng (Dec. 2026) `5/6`** ($441 n^6 < 2^{5 \cdot 4^{\omega(n)}}$) to yield the **first unconditional sub-`1/2` radical bound in $\omega(n)$**: **$\operatorname{rad}(n)^2 < 2^{4^{\omega(n)}}$** (`185/372 < 1/2`). | **`[PROVED IN LEAN]`** | [`RadicalRegimeWorldRecordSub43.lean`](../strategy/Strategy/Proofs/RadicalRegimeWorldRecordSub43.lean), [`DengFiveSixthsBound.lean`](../strategy/Strategy/Proofs/DengFiveSixthsBound.lean) |
| **2** | **Acquaah–Konyagin cubic barrier $P_1(n)^3 < 3n$ & narrow-band lower bound ($10^{17}$)** | **Unconditional global world record:** **$39270\,P_1(n)^3 < 78541\,n$** ($2.0000255\,n$, crushing `3` by 99.9975% toward `2`) and exact spectral gap $P_1^3 < n \lor (2n < P_1^3 \land 39270 P_1^3 < 78541 n \land \mathbf{10^{3759} < n})$ (**pure Lean 4, `0 ℝ`**, surpassing Ochem–Rao's $10^{1500}$ by $>2.5\times$ in the Dris narrow band). **Conditionally (0-`Poly`, 0-`JRB`, 0-GRH):** global ALL-OPN two-sided corridor **$(\log n)^{2/3}\exp(-C_2 \frac{\log\log n}{\log\log\log n}) \le P_1(n) \le C_\delta\,n^{\mathbf{3/10}+\delta}$** (with **$2/7 + \delta$** for 100% of $e_0 = 1$ under `EffectiveABC` alone). | **`[PROVED IN LEAN]`** + **`[CONDITIONAL]`** | [`AlphaOneNarrowBandFortyThreeKRecord.lean`](../strategy/Strategy/Proofs/AlphaOneNarrowBandFortyThreeKRecord.lean), [`MoonshotNarrowBandAndAlphaClosureSynthesis.lean`](../strategy/Strategy/Proofs/MoonshotNarrowBandAndAlphaClosureSynthesis.lean), [`TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths.lean`](../strategy/Strategy/Proofs/TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths.lean), [`OvernightWallsBreakthroughSynthesis.lean`](../strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean) |
| **3** | **Top-prime & $k$-th prime walls ($P_2^{5}$, $P_3^{6}$, $P_k^{2k-1}$, $P_1 P_2 < n^{1/2}$, $P_1 P_2 P_3 < n^{3/5}$)** | **Unconditional world records across the entire board:** $P_2(n)^{11} < 1000\,n^2$ (`2/11`), zero-residual $P_3(n)^{27} < 12500\,n^4$ (`4/27`), universal $P_k(n)^{8k+3} < (2k+2)^{14} n^4$, $(P_1 P_2)^{13} < 38095\,n^6$ (`6/13`), $(P_1 P_2 P_3)^{24} < 2^{64} n^{13}$ (`13/24`), plus $P_1 \le C_\delta n^{1/4+\delta}$ under `JRB`. | **`[PROVED IN LEAN]`** | [`TopPrimeZeroPolyE0TwoAndResidual.lean`](../strategy/Strategy/Proofs/TopPrimeZeroPolyE0TwoAndResidual.lean), [`KthPrimeFourOverEightKAddThree.lean`](../strategy/Strategy/Proofs/KthPrimeFourOverEightKAddThree.lean), [`TopPrimesUnconditionalRecordsDawn.lean`](../strategy/Strategy/Proofs/TopPrimesUnconditionalRecordsDawn.lean) |
| **4** | **Lock B `ResLockBAlpha5` (`6` flat locks under `EffectiveABC` alone) & *Staircase* models** | **`ResLockBAlpha5` is 100% ELIMINATED at 0-`Poly`, 0-`JRB` under `EffectiveABC` ALONE** ($n < K(1/96)^{714}$, reducing **`6 → 5` flat locks even in Part A**!). Unconditionally: **`p^7 < 6 m^2`** at $\alpha = 5$, **$5 \le \alpha \le 23$** 100% closed and **`40/43` values in $[5, 173]$** closed via Mod-8/Mod-16 $s_B$ obstructions + rank-0 $E_5$ descent + real/imaginary quadratic genus theory. Conditionally: Record-Telescoping kills bounded-walk graphs (0-`Poly` `EffectiveABC`) and certified fixed-rank `JointRadicalBoundAt 2/3` Schwartz–Zippel kills *Staircases* and bounded-valuation high-indegree graphs with **0 `Poly`**. | **`[PROVED IN LEAN]`** + **`[CONDITIONAL]`** | [`LockBAlphaFiveTotalZeroPolyKill.lean`](../strategy/Strategy/Proofs/LockBAlphaFiveTotalZeroPolyKill.lean), [`NoTwoCycleDrisSharp.lean`](../strategy/Strategy/Proofs/NoTwoCycleDrisSharp.lean), [`AlphaMod16AndCompositeClosure.lean`](../strategy/Strategy/Proofs/AlphaMod16AndCompositeClosure.lean), [`LockBRecordTelescopingAndStaircaseKill.lean`](../strategy/Strategy/Proofs/LockBRecordTelescopingAndStaircaseKill.lean), [`LockBZeroPolySchwartzZippelJRB.lean`](../strategy/Strategy/Proofs/LockBZeroPolySchwartzZippelJRB.lean) |
| **5** | **Wall 2 / Lock C: `ω(d) = 3` (`e₀ ∈ {2, 3}`, unbounded `g`, and `α ≥ 5`)** | **100% ZERO-`Poly`, ZERO-`JRB` CLOSURE of `ω(P.index) ≤ 3` across ALL `P.α ≥ 1` and ALL unbounded `g`** (`9 ≤ α` closed under `EffectiveABC` alone; `α ∈ {1, 5}` closed under `EffectiveABC + TruncatedVojtaSigmaSurfaceStmt`), **simultaneously upgrading all 3 Lock C flat locks to `4 ≤ ω(P.index)`!** Plus General-$k$ Nuclear Two-Unbounded-Exponents Theorem (`EffectiveABC` alone), 5-module `ω(d) = 4` zero-`Poly` sweep, and unconditional white-box `Poly = 0` kills (`zhangPoly`, `threeAPPolyThreeVar`, `gapPolyTwoVar`, diagonal quadrinomials). | **`[CONDITIONAL — PROVED IN LEAN]`** + **`[PROVED IN LEAN]`** | [`LockCOmegaThreeTotalZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeTotalZeroPolyClosure.lean), [`LockCAlphaGeFiveOmegaThreeEngine.lean`](../strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaThreeEngine.lean), [`LockCAlphaGeFiveOmegaThreeZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaThreeZeroPolyClosure.lean), [`LockCOmegaFour*`](../strategy/Strategy/Proofs/LockCOmegaFourFinalPocketsZeroPolyClosure.lean), [`PolyQuadrinomialAndWhiteBoxOPNKill.lean`](../strategy/Strategy/Proofs/PolyQuadrinomialAndWhiteBoxOPNKill.lean) |
| **6** | **Wall 1: Canonical `(6, 10)`-biregular Ramanujan monster & `(6, 10, 12)` iso-scalar graphs** | **100% UNCONDITIONAL KILL** of all strict $(2e_q)$-out-regular OPNs (including the strict `(6, 10)` monster) via pure `Ω`-conservation (`minFac_omega_sigma_lt_two_mul_e`) and integral-free Mertens mod 7/11/8/5/13 (scale spread $P_1 > p_1^{13}, p_1^{15}, p_1^7$). Plus **100% unconditional destruction of `(6, 10, 12)` and ALL bounded-$m$-exponent / roughness-bounded OPNs on every polynomial and quasi-polynomial band** ($\exp(p_1^{c_0}) < P_1(n), \omega(n)$), plus 0-`Poly` $k$-color leaking cascade kills & sub-scale `(6, 10, 12)` rigidity under `ABC` alone. | **`[PROVED IN LEAN]`** + **`[CONDITIONAL]`** | [`BipartiteMonsterOmegaAndMertensKill.lean`](../strategy/Strategy/Proofs/BipartiteMonsterOmegaAndMertensKill.lean), [`IsoScalarCyclotomicPeelingAndAvalanche.lean`](../strategy/Strategy/Proofs/IsoScalarCyclotomicPeelingAndAvalanche.lean), [`TwoZoneSelbergStretchedExpSuperNorton.lean`](../strategy/Strategy/Proofs/TwoZoneSelbergStretchedExpSuperNorton.lean), [`ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean`](../strategy/Strategy/Proofs/ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean) |
| **7** | **GRH dependency for Super-Norton concentration (`SuperNortonConcentrationStmt`)** | **100% UNCONDITIONAL (ZERO GRH!) DISCHARGE** of `SuperNortonConcentrationStmt` ($\forall K \ge 1$) in pure Mathlib via bilateral Mertens mod every odd prime $r \ge 3$ + uniform `Finset` Selberg sieve ($\kappa(r) = 2$), plus Two-Zone Selberg stretched-exponential growth $\exp(p_1^{c_0}) < P_1(n), \omega(n)$ and $p_1^{c_0} < \log\log n$ (0 GRH, 0 `abc`, 0 `JRB`). | **`[PROVED IN LEAN]`** | [`UnconditionalSelbergSieveSuperNorton.lean`](../strategy/Strategy/Proofs/UnconditionalSelbergSieveSuperNorton.lean), [`AllOddPrimeSelbergAndUnconditionalSuperNorton.lean`](../strategy/Strategy/Proofs/AllOddPrimeSelbergAndUnconditionalSuperNorton.lean), [`TwoZoneSelbergStretchedExpSuperNorton.lean`](../strategy/Strategy/Proofs/TwoZoneSelbergStretchedExpSuperNorton.lean) |
| **8** | **Asymptotic `$m$-smooth` walls (`D = 2` on Model M1; `θ = 2/3` on Models M2/M3) & Uniform Mordell `M`/`B_s` barriers** | **Elementary Selberg Brun–Titchmarsh (`κ = 1`, 0 GRH, 0 `ℂ`) + `EffectiveABC` ALONE (0 `JRB`, 0 `Poly`)** crushes Model M1 at `D = 2` (`H_{16√C p₁/√log p₁} = ∅`), proves **total finiteness up to $P_1 \le \frac{1}{256} p_1^2 \log p_1$** (0 fiber/image assumptions), sharpens $2 \le D < 4$ to $L \le 16\sqrt{C} p_1^{D/2}/\sqrt{\log p_1}$, and **breaks $\theta = 2/3$ by $(\log\log n)^{1/3}$** even for unbounded `reducedTau` $\le C_0 (\log P_1)^\alpha$ ($\alpha < 1/2$) & sublinear exceptions! Plus uniform-in-$\ell$ unbounded $\ell$-power finiteness up to **$\theta < 1$** / **$\theta < 2$**, and **Uniform Mordell divisor-chain miracle + `EffectiveABC` (+ `GRH-Littlewood`)**: explicit $v_q(m) \le E_{\text{um}}(K, B)$, $P.\alpha \le A_{\max}(K_s, B_k)$ removing `B_s`-smoothness of $P.s$, all-`α` all-`K` **zero-`M`** finiteness, and dual non-smooth / large-discriminant forcing on both surviving `ω(d) = 4` pockets! | **`[PROVED IN LEAN]`** + **`[CONDITIONAL]`** | [`SelbergBrunTitchmarshAndEffectiveABCM1M3Breakthrough.lean`](../strategy/Strategy/Proofs/SelbergBrunTitchmarshAndEffectiveABCM1M3Breakthrough.lean), [`UniformMordellEffectiveABCSynergy.lean`](../strategy/Strategy/Proofs/UniformMordellEffectiveABCSynergy.lean), [`ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean`](../strategy/Strategy/Proofs/ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean), [`BakerWigertAndReducedTauCriticalWall.lean`](../strategy/Strategy/Proofs/BakerWigertAndReducedTauCriticalWall.lean), [`ModelM3ExtremalConcentrationAndUnboundedEllPowerWall.lean`](../strategy/Strategy/Proofs/ModelM3ExtremalConcentrationAndUnboundedEllPowerWall.lean) |
| **9** | **Radical Wall `1/2` (`H1`, Pell-7, Exact Tier C micro-slices)** | Unconditional `H1 f ≥ 1` **$\operatorname{rad}^{12e_0-4} < 2 n^{6e_0-1}$ (`11/20` at $e_0=2$)**, pure-$\mathbb{N}$ $r^2 \mid (p+1)/2 \implies r \le 71$ ($q_0 \le 5113$), $q_0^2 \mid sv^2 \implies \operatorname{rad}^2 < n$, Slice (i) $r_0 \ge 541$; conditionally (0-`Poly`): **unbounded-$g$ `H1` atlas $\frac{2e_0}{4e_0-1} + \delta \to \frac{1}{2}+\delta$**, Pell-7 **`4/7 + δ`** for all $q_0 \equiv 2 \pmod 3$, $3 \nmid n$ Slice (ii) closed for all $e_0 \ge 5$ (and $e_0 \in \{2,3\}, a = 1$ under `M4`), Slice (iii) Case 1a closed & Case 1b closed for $3 \nmid n$, $r \equiv 2 \pmod 3$, $r \mid v$, or bounded $|S_{11}|$ / $e_3$. | **`[PROVED IN LEAN]`** + **`[CONDITIONAL]`** | [`H1UnboundedGHirzebruchAtlas.lean`](../strategy/Strategy/Proofs/H1UnboundedGHirzebruchAtlas.lean), [`RadicalWallHalfZeroPolyHirzebruch.lean`](../strategy/Strategy/Proofs/RadicalWallHalfZeroPolyHirzebruch.lean), [`TargetDSliceClosureBreakthrough.lean`](../strategy/Strategy/Proofs/TargetDSliceClosureBreakthrough.lean), [`TargetDRadicalAtlasAndPell7.lean`](../strategy/Strategy/Proofs/TargetDRadicalAtlasAndPell7.lean), [`SliceIIICase1bThreeDvdGapCutoff.lean`](../strategy/Strategy/Proofs/SliceIIICase1bThreeDvdGapCutoff.lean) |
| **10** | **Arithmetic-geometric & reciprocity core (cubic, biquadratic, ternary quadratic, Hilbert–Brauer, genus theory)** | All formalized **100% pure Mathlib (`0 ℂ`, `0 ℝ`)**: Eisenstein & Williams (1976) cubic reciprocity, Burde (1969) biquadratic reciprocity, Mordell 3D Minkowski cylinder proof of Legendre's ternary quadratic form theorem, global Hilbert–Brauer product formula $\prod_v (a,b)_v = 1$, Rédei 4-rank + witness-free $4 \mid h(-p)$ ($p \equiv 1 \pmod 8$), simultaneous real × imaginary quadratic genus theory, and rank-0 $E_5$ descent. | **`[PROVED IN LEAN]`** | [`CubicReciprocityEisensteinCore.lean`](../strategy/Strategy/Proofs/CubicReciprocityEisensteinCore.lean), [`BiquadraticReciprocitySigmaGraph.lean`](../strategy/Strategy/Proofs/BiquadraticReciprocitySigmaGraph.lean), [`LegendreTernaryMinkowskiCylinder.lean`](../strategy/Strategy/Proofs/LegendreTernaryMinkowskiCylinder.lean), [`GlobalHilbertBrauerOPNObstructions.lean`](../strategy/Strategy/Proofs/GlobalHilbertBrauerOPNObstructions.lean), [`RedeiLegendreUnconditionalQRBridge.lean`](../strategy/Strategy/Proofs/RedeiLegendreUnconditionalQRBridge.lean), [`RealQuadGenusAndImagCoupling.lean`](../strategy/Strategy/Proofs/RealQuadGenusAndImagCoupling.lean) |

### Visual Summary of Recent Breakthroughs

All figures below are deterministically generated from Lean-verified constants via [`scripts/generate_figures.py`](../scripts/generate_figures.py).

![Assault on the Radical Wall 1/2: Global, Stratum & omega(n)-Scale Breakthroughs](figures/radical_exponent_ladder.svg)

![Largest Prime Factor P1(n): Unconditional Spectral Gap & Global Conditional Corridor](figures/largest_prime_spectral_gap_and_corridor.svg)

![Asymptotic omega(n) -> infinity Breakthroughs: Zero-GRH Super-Norton & m-Smooth Regime Map](figures/super_norton_and_msmooth_walls.svg)

<details>
<summary><strong>More Breakthrough Figures:</strong> Radical 37/62 vs. Taylor Dec. 2026, Top-Prime World Records (P2, P3, Pk, P1P2, P1P2P3), Linear Ω/ω &amp; p₁/ω Records, and Higher-α Dris / sB [5, 173] Landscape</summary>

![Quantitative comparison of unconditional radical upper bounds](figures/radical_bounds_comparison.svg)

![Unconditional Top-Prime & k-th Prime World Records vs. Prior State of the Art](figures/top_primes_records.svg)

![Unconditional Linear Prime-Count Bounds: Omega(n)/omega(n) & Smallest Prime Factor p1(n)](figures/linear_prime_count_bounds.svg)

![Higher Euler Exponents (alpha >= 5): Dris Bounds on p & Unconditional sB Landscape (5 <= alpha <= 173)](figures/alpha_sB_and_dris_bounds.svg)

</details>

---

## 4. Even Perfect Numbers, Mersenne Primes & Cross-Bridges to OPN

The pure-Mathlib library ([`EvenPerfectMasterSynthesis.lean`](../strategy/Strategy/Proofs/EvenPerfectMasterSynthesis.lean), [`EvenPerfectLockBQRBridge.lean`](../strategy/Strategy/Proofs/EvenPerfectLockBQRBridge.lean), and 5 supporting modules: **133 public theorems**, `0 sorry`, `0 TauCeti`) establishes:

1. **Unconditional structure & certified records (`[PROVED IN LEAN]`):**
   - Exact GCD law $\gcd(M_m, M_n) = M_{\gcd(m,n)}$, Euler–Lagrange ($q \equiv 1 \pmod{2p}$, $q \equiv \pm 1 \pmod 8$), Sophie Germain dichotomy, Catalan–Mersenne pairwise coprimality, Gerono (1870) ($M_n \ne a^k$), Wieferich–Mersenne equivalence ($q^2 \mid M_p \iff 2^{q-1} \equiv 1 \pmod{q^2}$), **complete pure-Mathlib Ramanujan–Nagell (1948)** ([`RamanujanNagellPure.lean`](../strategy/Strategy/Proofs/RamanujanNagellPure.lean), $\sigma(q^2) = 2^k - 1 \iff q = 5 \land k = 5$), exact count `mersennePrimeExponentCount 127 = 12`, and **14 certified even perfect numbers up to $2^{606}(2^{607}-1)$** (366 digits, `0 native_decide`).
2. **Conditional analytic & algebraic milestones (`[CONDITIONAL — PROVED IN LEAN]`):**
   - Under `abc` / `Baker` / `Pasten Dec 2026`: $P^+(M_p) \ge (1-\delta)\log 2 \cdot p^2/\log p$, $\operatorname{pw}(M_p) \ll_\varepsilon 2^{2\varepsilon p}$, and super-polynomial radical growth $\operatorname{rad}(M_n) \ge \frac{1}{2} n^{\frac{1}{2C}\log\log n}$.
   - Under ERH (`EffectiveChebotarevKummerERHStmt` / `HooleyArtinPrimitiveRootERHStmt`): two-sided **Hasse $7/24$ theorem**, exclusion of **$17/24$** of primes from dividing any $M_p$, and the **exact $\mathbb{F}_2[T]$ function-field analogue of `infinite_even_perfect`** (infinitely many primes $p$ with $\Phi_p(T) \in \mathbb{F}_2[T]$ irreducible).
3. **Genuine Cross-Bridges `Even/Mersenne ↔ OPN` (`[PROVED IN LEAN]` + `[CONDITIONAL]`):**
   - **Mersenne QR → OPN Tier C & Lock B**: `tier_C_a_eq_one_q0_mod_twelve_eq_one` upgrades $q_0 \equiv 1 \pmod 3 \to q_0 \equiv 1 \pmod{12}$ (eliminating all Mersenne primes $M_r$ and $q_0 = 7$); [`EvenPerfectLockBQRBridge.lean`](../strategy/Strategy/Proofs/EvenPerfectLockBQRBridge.lean) yields $p \equiv 2 \pmod 3 \implies 3 \notin S_p$, exponential $2^{-|T|}$ residue-class collapse of $P.p$, and Ankeny GRH small-prime exclusion.
   - **Mersenne chains → Wall 2 (`Poly = 0`)**: `jointRadicalBound_poly_degreeOf_ge_of_mersenne_chains` proves $\deg_Y(P) \ge \lceil 1/\eta\rceil - 3 = \Omega(1/\eta)$ for every $k = 2$ witness of `JointRadicalBoundStmt`.
   - **Wieferich–Silverman duality & Goormaghtigh–OPN**: isolated prime divisors of $\sigma(q^{2e})$ are base-$q$ Wieferich primes; Goormaghtigh $\sigma(q^{2e}) = 2^k - 1$ is completely solved at $e = 1$ ($q=5, k=5$) and effectively finite for all $e \ge 2$ under `EffectiveABC` ($q^{2e-3} < K(1/3)$).
   - **Even-perfect radical obstruction**: `infinite_even_perfect` formally obstructs any all-perfect radical bound below $1/2$ ($6n \le \operatorname{rad}(n)^2 < 8n$ vs Tier C $\operatorname{rad}(n)^2 < n$).

---

## 5. Map of the 10 Acyclic Master Convergence Hubs

All master convergence modules sit strictly acyclically above their constituent proof modules (`0 sorry`, `0` warnings under `-DwarningAsError=true`, all master theorems verified by `#print axioms`):

| # | Hub (`strategy/Strategy/Proofs/...`) | Parts | Role |
| :-: | :--- | :---: | :--- |
| 1 | [`AssemblyStatus.lean`](../strategy/Strategy/Proofs/AssemblyStatus.lean) | `0`, `A–H` | Base flat lock structures (`ResLockB*`, `ResLockC*`), unconditional classics, `5/8 → 8/13 → 11/18 → 55/92 → 49/82`, `abc` & `JRB` master reductions, Tier B `1/2 + δ`, Descartes filter |
| 2 | [`RoadmapMasterSynthesis.lean`](../strategy/Strategy/Proofs/RoadmapMasterSynthesis.lean) | `I, J, K` | Pure-Mathlib `LinearForms2Log/`, Pell-7 Skolem sieve, `P₂^{21}`, Ochem–Zelinsky July 2026 `q₀ = 3`, `Φ₃(Φ₅)`, Baker sharp bridge, Pasten × Super-Norton |
| 3 | [`GrandAttackSynthesis.lean`](../strategy/Strategy/Proofs/GrandAttackSynthesis.lean) | `L, M, N` | `43/72` radical, `1`-restrained 3-adic anatomy, Lock B `p ≡ 2 [3]` & Lock C Belyi–Granville, `JRB` smoothness & $P_1 \le C n^{1/4+\delta}$, Voie 5 Baker/Ochem–Rao |
| 4 | [`SolsticeAttackSynthesis.lean`](../strategy/Strategy/Proofs/SolsticeAttackSynthesis.lean) | Crown Jewel, `O, P, Q` | **Global `37/62` radical world record**, **Deng `5/6`** & `rad² < 2^{4^ω}`, `P₂^{11}`, `8/25` / `33/103` 0-`Poly` `P₁`, `1`-restrained `ResLockBAlpha5` Crown Jewel, nuclear Baker/Ochem–Rao |
| 5 | [`DawnWave2Synthesis.lean`](../strategy/Strategy/Proofs/DawnWave2Synthesis.lean) | `R, S, T` | **Top-prime unconditional world records (`6/13`, `13/24`, `4/27`)**, Tier C final 3 micro-slices, Voie 5 Deng × Goto–Ohno × Baker |
| 6 | [`EvenPerfectMasterSynthesis.lean`](../strategy/Strategy/Proofs/EvenPerfectMasterSynthesis.lean) | `E1–E4` | Complete pure-Mathlib Even Perfect / Mersenne library (`133` theorems, Ramanujan–Nagell, `14` certified even perfects, Hasse `7/24`, Hooley `𝔽₂[T]`, Bridges, Barriers M2–M3) |
| 7 | [`CategoricalBridgesSynthesis.lean`](../strategy/Strategy/Proofs/CategoricalBridgesSynthesis.lean) | `U, V, W` | 14 arithmetic-geometric modules: Hirzebruch `TruncatedVojta`, unbounded-$g$ `H1` atlas, Mordell 3D Legendre, Rédei 4-rank + `4 ∣ h(-p)`, Hilbert–Brauer `Br₂(ℚ)`, hyperelliptic splittings, Bennett–Skinner Frey curve, dual Descartes/Voight filter |
| 8 | [`MoonshotNarrowBandAndAlphaClosureSynthesis.lean`](../strategy/Strategy/Proofs/MoonshotNarrowBandAndAlphaClosureSynthesis.lean) | Synergies `T1–T3` | **Unconditional `10^{3759} < n` narrow-band world record (`0 ℝ`)**, **global `39270 P₁³ < 78541 n` world record**, and **100% unconditional closure of `5 ≤ α ≤ 23`** |
| 9 | [`WallOneConditionalSynthesis.lean`](../strategy/Strategy/Proofs/WallOneConditionalSynthesis.lean) | Gem, `X, Y, Z` | Wall-1 `(6, 10)` peeling/avalanche & directed 2-core kill, dim-3 trinomial elimination & Zhang/van der Corput/`CE-5` refutations, Lock B `ℤ_p` telescoping, `2/3` `m`-smooth wall, zero-integral GRH Super-Norton discharge |
| 10 | [`OvernightWallsBreakthroughSynthesis.lean`](../strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean) | Gems `1–2`, `AA, BB, CC` | **Latest master capstone:** **global 0-`Poly` corridor `(log n)^{2/3} exp(...) ≤ P₁(n) ≤ C_δ n^{3/10 + δ}`**, **0-GRH unconditional Super-Norton + stretched-exponential growth**, **100% 0-`Poly` `ω(d) ≤ 3` closure for ALL `α ≥ 1`** (upgrading all 3 Lock C locks to `4 ≤ ω(d)`), `ω(d) = 4` nuclear sweep, `40/43` in `[5, 173]`, Model M1 `D < 4` & M2/M3 `θ > 2/3` |

---

## 6. Honest Remaining Open Frontier & Refuted Guardrails

![Conditional Coverage Atlas of Odd Perfect Numbers and Remaining 5 Flat Residual Locks](figures/odd_perfect_regime_atlas.svg)

### 6.1 Irreducible Open Barriers for `PerfectNumber.no_odd_perfect` (`[OPEN BARRIER]`)

1. **Asymptotic unbounded rank ($\omega(d) \to \infty$, $|S_p| \to \infty$) & Lock B geometric $B$-ary tree:**
   - Even after eliminating `ResLockBAlpha5` at 0-`Poly` (`6 → 5` flat locks) and killing *Staircases* and bounded-valuation / bounded-indegree graphs via `JointRadicalBoundAt 2/3` Schwartz–Zippel, the two remaining Lock B residuals (`ResLockBNot3`, `ResLockBAlphaGe17`) admit a geometric $B$-ary tree where **both `indeg → ∞` and `v_max → ∞` simultaneously**.
2. **Residual `ω(d) = 4` pockets & unbounded `ω(d) ≥ 5` without `Poly = 0`:**
   - While `ω(d) ≤ 3` is 100% closed across ALL `α ≥ 1` at 0-`Poly` (and all `ω(d) ≤ K_d` is closed under `JRB` modulo `Poly = 0`), two pockets at `ω(d) = 4` remain open at 0-`Poly`: **Pocket (I) Case A** ($q_4$ touches at most one unbounded-exponent prime while $q_1 q_2 q_3$ is unbounded — needs uniform Beukers–Schlickewei) and **Pocket (II-a/b) Branch 4A** ($\neg(q_3 q_4 \mid \sigma(q_{\text{other}}^{2e_{\text{other}}}))$ with $q_0 \mid \sigma(q_3^2)\sigma(q_4^2)$), plus the asymptotic regime $\omega(d) \to \infty$.
3. **Black-box `Poly = 0` obstruction in `JointRadicalBoundStmt` ($k \ge 2$):**
   - Proved unavoidable in black-box form (`LockCJointRadical.jointRadicalBound_requires_poly_for_k_ge_two`, $\deg_Y(P) \ge \lceil 1/\eta\rceil - 3$ via Mersenne chains, and formal twin-prime / Zhang / van der Corput / `CE-5` refutations). Bypassing it requires white-box geometric input on the exceptional subvariety.
4. **Unconditional `s_B = 1` at $\alpha \in \{33, 81, 145\}$:**
   - Reduces to the generalized Fermat equation $p^{17} + 1 = 2 y^2$ (signature $(17, 17, 2)$, requiring modularity / Darmon–Merel). Already closed outside an explicit finite box under `EffectiveABC` ($p^{71} < 2187 K(1/6)^{12}$ at $\alpha = 33$).
5. **Exact Tier C ($\operatorname{rad}(n)^2 < n$) surviving micro-pockets:**
   - **Slice (i)** ($q_0 = 3$, 1-restrained): repunit $4s = 3^{r_0} + 1$ with $r_0 \ge 541$ prime, $P.v = 1$ (fixed base $3$ evades fixed-exponent `UniformMordell` / `hTV`).
   - **Slice (ii)** ($q_0 \equiv 1 \pmod 3$): $3 \nmid n$ with $e_0 \in \{2, 3\}, a = 0, S_{21}^{(=2)} \ne \emptyset$ (exact mock scaling $q_0^{28} = q_0^{28}$ in `M4`), or $3 \mid n$ with $P.v = 1$.
   - **Slice (iii) Case 1b** ($q_0 \equiv 2 \pmod 3, e_0 = 1, a = 0$): Wieferich-type $q_0^2 \mid \Phi_5(r)$ with $3 \mid n$ and simultaneously unbounded $|S_{11}|$ and $e_3$ (0 numerical solutions found up to $q_0 \le 200{,}000$).
6. **Asymptotic `$m$-smooth` frontier:**
   - **Model M1 ($D > 2$)** without constraints on $H_{p_1}$ (at $Y = p_1^{2+\varepsilon}$, $\sum_\ell |B(\ell)|$ can reach $p_1^{2 + 3\varepsilon/2}$).
   - **Models M2/M3** with primorial `reducedTau` ($L = p_k\#$ saturating $\sqrt{Y}\exp((\log 2 + o(1))\log Y / \log\log Y)$).
   - **Global $k$-color top shell** at exact rank $|S_2(r)| \le 1$ off $P_2 = 0$ (Schwartz–Zippel gives $\le \deg P_2 + 1$; exact $\le 1$ requires Faltings/Elkies, though already solved unconditionally/under `ABC` on every sub-scale band).
7. **External specification & effectivity gaps:**
   - Human semantic auditing of `external/openai-math` (Fam. 383–384) and `external/riemann-hypothesis` remains ongoing; `openai/math`'s `Effective.cutoff` is a 4-exponential tower; `BakerExplicitABCStmt` remains an open stronger conjecture; and `EffectiveLinnikERHStmt` has a directional mismatch (existence of a small prime in AP gives neither a sieve upper bound nor a Diophantine exclusion, so it is deliberately not injected — anti-`IMP-12`).

### 6.2 Irreducible Open Barriers for `PerfectNumber.infinite_even_perfect` (`[OPEN BARRIER]`)

| Barrier | Mechanism | Formal Status |
| :--- | :--- | :---: |
| **M1 — Exponential sparsity & Selberg parity** | $\#\{M_p \le X\} \sim \frac{\log X}{\log 2 \cdot \log\log X}$ (level of distribution $\theta = 0$); Selberg parity blocks $\Omega(M_p) = 1$ vs $2$. | `evenPerfectCount_le_primeCounting_log` **`[PROVED IN LEAN]`** + **`[OPEN BARRIER]`** |
| **M2 — Radical blindness of *abc* / Baker / Pasten / `JRB`** | Every finite set $S$ of squarefree $M_p$ (including composite semiprimes `S₀ = {11, 23, 29}`) satisfies `EffectiveABC(K≡1)`, `Baker(C=1)`, `Pasten(C=1)`, and `JRB(C=1, η=0, P=1)`. | **`mersenne_abc_barrier_no_go`** **`[PROVED IN LEAN]`** |
| **M3 — GRH/ERH $\sqrt{X}$ cutoff vs $\sqrt{M_p} = 2^{p/2}$** | GRH error dominates main term below $16 c^2(p-1)^2$, while ruling out divisors up to $2^{p/2}$ requires super-polynomial Kummer indices $k \gg 2^{p/2}/(2p)$. | **`grh_error_dominates_main_below_quadratic`** & **`grh_kummer_index_superpoly_at_sqrt_mersenne`** **`[PROVED IN LEAN]`** |
| **M4 — LPW independence gap** | Independence of $\operatorname{ord}_q(2) = p$ across $(c\,p\log p, 2^{p/2}]$ remains beyond analytic reach. | **`[OPEN BARRIER]`** |

### 6.3 Formally Refuted Hypotheses & Permanent Anti-Hallucination Guardrails (`[REFUTED + COUNTEREXAMPLE]`)

To prevent wasted effort or vacuous (*ex falso*) reductions in future work, the following refuted paths are permanently recorded:

1. **`MinimalJointRadicalException{2,3}Stmt`** — formally disproved (`→ False`) in [`LockCOmegaThreeZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyClosure.lean#L358) (`not_minimalJointRadicalException2_and_3`, Chebyshev unit-square family).
2. **`TruncatedVojtaHirzebruchStmt`** — disproved in Lean (`F(x) = x^4, x = 2^k, g = x^4`) and removed from `ExternalConjectures.lean` (only the optimal `2e - 1` `TruncatedVojtaSigmaSurfaceStmt` survives).
3. **`SiegelTwoVarPowerCurveStmt` & black-box `Poly = 0` elimination (`k = 2, 3`)** — formally refuted in [`PolyDimThreeTrinomialAndRefutation.lean`](../strategy/Strategy/Proofs/PolyDimThreeTrinomialAndRefutation.lean) via `zhangPoly` (twin primes), `threeAPPolyThreeVar` (van der Corput), and **`CE-5`** (`not_poly_free_jrb_dim2_at_one_eighteenth`).
4. **`FourTermABC` over $\mathbb{Q}(\sqrt{-3})$ for Lock B / Lock C** — strictly dominated by rational 3-term *abc* (`0/120` LP gain in Lock B; universal 4-line Mason–Stothers no-go in Lock C).
5. **Small Hensel lifts in $\mathbb{Z}_p$** — exact counterexample $p = 1801$ ($d_0 = 73, d_1 = 147, d_2 = 441, d_3 = 1470 < 1801$) certified in [`LockBTelescopingAndCofactorGraph.lean`](../strategy/Strategy/Proofs/LockBTelescopingAndCofactorGraph.lean).
6. **`α = 5, ω(d) = 3, (2, 2, 2)` under `EffectiveABC` alone** — mock adversary reaches *abc* quality $\le 1.000$ on every 3-term triple (the unique micro-case requiring `TruncatedVojtaSigmaSurfaceStmt` in the total `ω(d) ≤ 3` closure).
7. **`SelfContainedOddProductABCStmt`** (in [`TierCCorridorCrushAndNoOpnReduction.lean`](../strategy/Strategy/Proofs/TierCCorridorCrushAndNoOpnReduction.lean)) — audited as an **OPN-adjacent near-tautological conjecture** (not a standard literature conjecture; explicitly labeled as such in [`ConditionalAuditSupplement.lean`](../strategy/Strategy/Proofs/ConditionalAuditSupplement.lean)).
8. **Historical erratum `IMP-08`** (`Assumptions.LucaPomeranceRadicalStmt`) — reversed inequality direction kept untouched for signature stability; true upper bounds are proved in [`RadicalRegimeTight.lean`](../strategy/Strategy/Proofs/RadicalRegimeTight.lean) through [`RadicalRegimeWorldRecordSub43.lean`](../strategy/Strategy/Proofs/RadicalRegimeWorldRecordSub43.lean).
