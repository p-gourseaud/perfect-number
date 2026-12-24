# Lean 4 Strategy for `OddPerfect` (`strategy/`)

This Lake library (`Strategy`) organizes the formal attack on `PerfectNumber.no_odd_perfect` into **5 mathematical tracks**, **88 top-level proof modules** (plus 6 `PadicLog/` submodules; `0 sorry`, `0 axiom`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`), and a **single flat master synthesis**: **[`Strategy/Proofs/AssemblyStatus.lean`](Strategy/Proofs/AssemblyStatus.lean)**.

## 1. Architectural Principles

- **Target statements (`*Track.lean`)**: `CanonicalForm.lean`, `EulerExponentTrack.lean`, `DrisAndIndexTrack.lean`, `CyclotomicAndGraphTrack.lean`, `RadicalAndSpoofTrack.lean`, and `MultiComponentABCTrack.lean` define the intermediate targets (`Goal...Stmt` / `Goal...`).
- **Abstract reductions (`Reductions.lean`)**: direct logical reductions (`R1`–`R3`, `R5`, `R7`–`R9`) without vacuous reductions (`IMP-12`).
- **Flat synthesis (`Proofs/AssemblyStatus.lean`)**: exposes **6 named residual lock structures** (`ResLockBNot3`, `ResLockBAlpha5`, `ResLockBAlphaGe17`, `ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) and **12 master theorems** spanning 8 parts:
  - **Part 0 (`odd_perfect_unconditional_master_summary`)**: 100% unconditional (`0 abc`, `0 JRB`, `0 Poly = 0`).
  - **Part A (`EffectiveABC` / `NTermABC` / `BakerExplicitABC`)**: anti-`IMP-12` reduction to **6 flat locks**, **0 `Poly = 0`**, with a single explicit bound `B`.
  - **Part B (`JointRadicalBoundStmt` alone)**: **`ResLockBAlpha5` 100% eliminated** (`6 → 5` locks), **100% of `ω(d) ≤ max K_d 3` closed** (`4 ≤ ω(d)` and `K_d < ω(d)` on 5/5 locks, `K_p < |S_p|` on both Lock `B` residuals, **0 `Poly_plane`**).
  - **Parts C & D**: unified 4-variant finiteness (`global_captured_odd_perfect_finite_of_abc`) and anti-spoof certification (`descartesSpoof_assembly_status_filter`).
  - **Part E (`odd_perfect_radical_eight_thirteenths_master`)**: unconditional $8/13$ odd-perfect radical bundle (`rad^13 < n^8` without `10^17`, `2^21 rad^13 < n^8`, `3,000,000 rad^8 < n^5`, and Ochem–Rao `10^1500` amplifications).
  - **Part F (`odd_perfect_radical_ochem_blast_master`)**: unconditional $11/18$ odd-perfect radical bundle (`rad^18 < n^11` zero `10^17`, `10^11 / 2^37 · rad^18 < n^11`, `2^30 / 10^9 · rad^13 < n^8`, `2^23 / 8,000,000 · rad^8 < n^5`, all 4 outer branches `< 73/122`, and parametric Ochem–Rao `2012+2014a` `10^127 / 10^175 / 10^223` & Updated `10^136 / 10^221 / 10^305` (`2^1014`) amplifications).
  - **Part G (`odd_perfect_radical_world_record_55_92_master`)**: unconditional $55/92$ odd-perfect radical bundle (`rad^92 < n^55`, `12 · rad^122 < n^73`, `rad^5 < n^3`, and Ochem–Rao `10^1500 / 10^2000 / 10^2200` amplifications reaching `10^143 / 2^476` at `73/122`, `10^23 / 2^79` at `3/5`, `10^526 / 2^1747` at `11/18`, `10^502 / 2^1668` at `8/13`, `10^478 / 2^1588` at `5/8`).
  - **Part H (`odd_perfect_radical_wall_half_wave2_master`)**: Wave 2 wall-`1/2` synthesis bundling:
    1. **Global unconditional world record `49/82`**: `rad^82 < n^49` for all OPNs & all perfect `n > 8128`, universal `rad^82 < 2^86 n^49` for all perfect `n ≥ 1`, and `2 · rad^92 < n^55 ∧ 45 · rad^122 < n^73 ∧ rad^5 < n^3` (plus companion all-perfect `55/92`);
    2. **Unconditional `3 ∤ n` `9/16 = 0.5625`** (`rad^16 < 2^24 n^9`, `rad^100 < 2^150 n^57`, `rad^12 < 24 n^7`, constant-`1` `rad^7 < n^4` for `n ≥ 10^56` or Ochem–Rao);
    3. **Unconditional Branch `H1` (`e_q ≥ 2`) `15/26`** (`rad^26 < n^15` const `1`, and `rad^20 < n^11` for `q ∣ (p+1)/2`);
    4. **Unconditional Exact Tier C (`rad^2 < n`) atlas** (composite `2e+1 ≥ 15`, `e=4`, `e=2 ∧ q^2 ∣ (p+1)/2`, `p^3 M₁^2 < n`, high-`ω`, product pinch, `(k=1,s=1)` Pell kill);
    5. **Classical *abc* (`ABCConjectureStmt`, zero `Poly = 0`)**: `rad(n) ≤ C n^{1/2 + 1/(8e-4) + ε}` for all `e ≥ 3` in Branch `H1`;
    6. **Tier B (`JointRadicalBoundStmt`, independent of `ω(n)`)**: `rad(n) ≤ A n^{1/2 + δ}` (`∀ δ > 0`, off finitely many fixed `Poly r = 0`), sub-polynomial smoothness `P₁(d) ≤ A n^δ`, and super-polynomial `R`-gap `c_L R^{2(5/3)^L} < n` whenever `n ≤ rad(n)^2` and `p < R ∣ m`.

## 2. Map of the 88 Top-Level Proof Modules (`Strategy/Proofs/`)

Imports are ordered by track in [`Strategy/Proofs.lean`](Strategy/Proofs.lean):

| Group / Track | Key Modules | Main Formalized Results (0 `sorry`) |
| :--- | :--- | :--- |
| **Foundation & Tooling** (`10` modules) | `CanonicalForm`, `EulerExponent`, `CyclotomicAndGraph`, `RadicalAndSpoof`, `MultiComponentABC`, `NagellLjunggren`, `PadicLogarithms`, `CyclotomicValuations`, `EisensteinDescent`, `CyclotomicReciprocityAndPurePower` | Canonical parameterization `(p, α, s, u, v)` (`d = s u^2`), `perfect_not_prime_pow`, `I(p^α) < 5/4` & `I(m^2) > 8/5`, divisibility graph, `descartesSpoof`, multi-component *abc*, Nagell–Ljunggren, dual `Padic.log` LTE, $\mathbb{Z}[\omega]$ descent, cyclotomic reciprocity |
| **Track 5 — Dris & Index** (`8` modules) | `DrisAndIndex`, `DrisNarrowBandABC`, `IndexBounds`, `IndexABC`, `DrisNarrowBandTight`, `AlphaGeFiveStructure`, `SmallEulerPowerBounds`, `ResidualLocksTight` | Dris window `u < 2v ⇔ m < p`, 100% closure of the Dris narrow band under *abc* / Baker, pointwise bound `rad(d) ≤ R ⇒ n < B`, residual lock skeleton |
| **Track 4 — Radical, `ω`, `Ω/ω`, Top Primes & Lower Bounds** (`39` modules) | `GrunAndMinFac`, `MinFacMod210`, `ZelinskyAndRoberts`, `TopPrimesEngine`, `TopTwoPrimes`, `TopThreePrimes`, `SteuerwaldExtended`, `EvenExponentsObstructions`, `EvenExponentsTight`, `OmegaSixAndLowerBound`, `OmegaSixBase`, `OmegaSixRegimes`, `OmegaSixComplete`, `OmegaSixLowerBoundTight`, `RadicalRegimeCore`, `RadicalRegimeTight`, `RadicalRegimeEightThirteenths`, `RadicalRegimeOchemCore`, `RadicalRegimeSubThreeFifthsOuter`, `RadicalRegimeInnerC1`, `RadicalRegimeInnerC2`, `RadicalRegimeOchemMaster`, `RadicalRegimeC2BAnnihilation`, `RadicalRegimeSub73Resultants`, `RadicalRegimeInnerC1Sub73`, `RadicalRegimeInnerC2ASub73`, `RadicalRegimeInnerC2CSub73Core`, `RadicalRegimeInnerC2CSub73Tight`, `RadicalRegimeWorldRecord55_92`, `RadicalRegimeAllPerfect55_92`, `RadicalRegimeWorldRecord49_82`, `RadicalHalfWallUnconditionalRegimes`, `RadicalRegimeNotThreeDvdNineSixteenths`, `RadicalRegimeH1Phi5Resultants`, `RadicalRegimeH1ClassicABC`, `RadicalWallHalfJointRadical`, `EisensteinPhi3`, `Phi3LinkingMap`, `BigOmegaLinearBounds` | Grün–Perisastri, mod-`210` `1128 · minFac < 250 · ω + 13113`, Norton (`3/15/105 ∤ n ⇒ ω ≥ 8/15/27`), Brauer, cubic Hagis–McDaniel, `e ∈ {1,2,3,4,7,13}` & `e ≡ 7 mod 15`, Zelinsky–Roberts, **new unconditional top-prime exponent records** (`(P₁·P₂)^{25} < 2^{25} n^{12}`, `(P₁·P₂·P₃)^{50} < 2^{50} n^{29}`, `P₁^{25} < 2^{25} n^8`), complete **`ω(n) ≥ 6`**, **`n ≥ 10^{17}`**, **`m ≥ 984,555`**, **new `Ω/ω` records** (`PALOMAR-2026-12-24-000091`), **GLOBAL UNCONDITIONAL WORLD-RECORD `49/82`** (`rad^82 < n^49` for all OPNs & all perfect `n > 8128`, `2^86` for all `n ≥ 1`), **`3 ∤ n` `9/16`** (`rad^16 < 2^24 n^9`), **Branch `H1` `15/26`** (`rad^26 < n^15`), **Exact Tier C (`rad^2 < n`) atlas**, **classical *abc* `H1 e ≥ 3`** (zero `Poly`), **Tier B `JointRadicalBound` `1/2 + δ`** (off finitely many fixed `Poly r = 0`, independent of `ω(n)`), plus `55/92` Ochem–Rao amplifications, `11/18`, `8/13`, Luca–Pomerance, Klurman, Palomar $5/8$, and `31/50 ∨ 327 K^4` |
| **Track 3 — Uniform Exponents** (`3` modules) | `KanoldUniformExponents`, `KanoldUniformExponentsV2`, `KanoldUniformExponentsV3` | Unconditional exclusion of **10 additional uniform exponents** `e ∈ {5, 10, 12, 16, 17, 25, 31, 34, 49, 62}` (**16 total** with Track 4) and modular classes (`mod 21, 25, 33, 35, 51`) |
| **Track 1 — Lock B (`5 ≤ α`, `m < p^α`)** (`6` modules) | `LockBFactorization`, `LockBTightBounds`, `LockBAlphaFiveAndPadicTight`, `LockBAlphaFiveJointRadical`, `LockBGeneralAlphaDeep`, `LockBProductMiracleAndVoletA` | `s₀, s₁, s₂, sA, sB` factorization, pairs `s₁·s₂`, `s₀·s₂` at `ε = 1/24`, Candidate A (`3 ≤ |S_p| ≤ 5`), **100% closure of `α = 5` under `JRB`**, **100% elimination of `9 ≤ α ∧ p % 3 = 2` under *abc***, product miracle, and `SqfreeS` preimage domination |
| **Track 2 — Lock C (`p^α < m`, `α = 1`, `JRB`)** (`21` modules) | `LockCAlphaOneStrata`, `LockCStrataTight`, `LockCOmegaTwoDeep`, `LockCOmegaTwoComplete`, `LockCOmegaGeThreeDeep`, `LockCOmegaGeThreeTight`, `LockCJointRadical`, `LockCEoThreeFourTight`, `LockCEoGeThreeComplete`, `LockCEoTwoComplete`, `LockCEoOneCore`, `LockCEoOneAllKComplete`, `LockCEoOneGOneVoletADeep`, `LockCEoOneOmegaThree{VoletAComplete,Mod3Eq2,CompleteV10,B5Bounds,B5Complete}`, `LockCOmegaThreeEoFourComplete`, `LockCOmegaThreeEoThreeAndSector2`, `LockCOmegaThreeEoFourAllQ0Complete` | **100% of `ω(d) = 2`**, **100% of `ω(d) = 3 ∧ e₀ ∈ {1, 4}`** under *abc* alone (all $q_0$, all $g$), **`JRB → EffectiveABC`**, **100% of `ω(d) ≤ K_d` under `JRB` alone** (all `α, e₀, g`, `0 Poly_plane`), black-box `Poly = 0` obstruction (`k ≥ 2`) |
| **Unified Synthesis** (`1` module) | [`AssemblyStatus`](Strategy/Proofs/AssemblyStatus.lean) | 6 flat structures, 12 master theorems (Parts 0, A, B, C, D, E, F, G & H) |

## 3. Residual Locks & Open Fronts

![Conditional coverage atlas of odd perfect numbers under effective abc and JointRadicalBound](../docs/figures/odd_perfect_regime_atlas.svg)

*Generated reproducibly via [`scripts/generate_figures.py`](../scripts/generate_figures.py) directly from the 6→5 residual lock structures in [`AssemblyStatus.lean`](Strategy/Proofs/AssemblyStatus.lean).*

| Flat Lock | Part A (*abc* alone, 0 `Poly = 0`) | Part B (`JRB` alone, 0 `Poly_plane`) |
| :--- | :--- | :--- |
| **`ResLockBNot3`** (`9 ≤ α, 3 ∤ k`) | `p % 12 = 1`, `3 ≤ |S_p| ≤ α`, `sA, sB > S` | + `4 ≤ ω(d)`, `K_d < ω(d)`, `K_p < |S_p|` |
| **`ResLockBAlpha5`** (`α = 5`) | `3 ≤ |S_p| ≤ 5`, `v_p ≤ 2`, score `≤ 24`, pairs `> S` | **100% ELIMINATED** ✅ |
| **`ResLockBAlphaGe17`** (`17 ≤ α, 3 ∣ k`) | `p % 12 = 1`, `4 ≤ |S_p| ≤ α`, `s₀, s₁, s₂, sA, sB > S` | + `4 ≤ ω(d)`, `K_d < ω(d)`, `K_p < |S_p|` |
| **`ResLockCAlphaGe5`** (`5 ≤ α, p^α < m`) | `rad^50 < n^31`, `759375 rad^5 < n^3`, `ω(d) > K_d` or `s_* > S` | + `4 ≤ ω(d)`, `K_d < ω(d)`, `p^8 ≤ m` (`α = 5`) |
| **`ResLockCOmegaGe3G1`** (`α = 1, g = 1`) | `e₀ = 1 ⇒ 4 ≤ ω(d)`, `ω(d) = 3 ⇒ e₀ ≠ 1, 4` (`q₀ = q_max ⇒ e₀ = 2`) | + `4 ≤ ω(d)`, `K_d < ω(d)` |
| **`ResLockCOmegaGe3GGt1`** (`α = 1, g > 1`) | `e₀ = 1 ⇒ 4 ≤ ω(d)`, `ω(d) = 3 ⇒ e₀ ≠ 1, 4 ∧ g ≠ 3` (`q₀ = q_max ⇒ e₀ ∈ {2, 3}`) | + `4 ≤ ω(d)`, `K_d < ω(d)` |

The two fundamental structural obstacles remain: (i) the asymptotic regime $\omega(d), |S_p| \to \infty$ and (ii) eliminating the exceptional hypersurface `Poly = 0` (`k ≥ 2`) in `JointRadicalBoundStmt`.
