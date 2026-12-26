# Audit of External Lean 4 Proofs (`external/`)

- **Audit date**: `December 18, 2026` *(coverage matrix updated December 26, 2026 to cover all 13 hypotheses in `ExternalConjectures.lean`)*
- **Objective**: pin as **isolated Git submodules** the external Lean 4 formalizations of major conjectures referenced in [assumptions/Assumptions/ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean) (RH, GRH, ERH + Hecke/Artin, *abc*, effective *abc*, `SharpHigherABC`, `MinimalFourTermException`, `NTermABC` `k = 4` bridge, and `JointRadicalBound` bridge), verify their compilation and axiom purity (`#print axioms`) in their respective toolchains, and factually document exact signature correspondence — including residual theoretical gaps — without disrupting the root `lake build` (`v4.37.0`).

---

## 1. Isolated Architecture (Zero Regression on `perfect-number`)

The root files [`lakefile.toml`](../lakefile.toml) and [`lean-toolchain`](../lean-toolchain) (`v4.37.0`) remain **strictly unchanged**: root `lake build` passes completely (**8,865 jobs**, **289 core `.lean` files**, `0 sorry` outside the 2 open conjectures `no_odd_perfect` and `infinite_even_perfect`).

| Component | Role | Footprint / Git Policy |
| :--- | :--- | :--- |
| `external/riemann-hypothesis` | Git submodule of `leanprover-community/riemann-hypothesis` (`v4.37.0`) | `shallow = true` (~43 MB sources, ~16 GB with `.lake/` + Mathlib/TauCeti/grh caches) |
| `external/openai-math` | Git submodule of `openai/math` (`v4.34.1`, 226,390 files upstream) | `shallow = true`, **`update = none`** (*opt-in* initialization via blobless clone + targeted sparse-checkout: ~61 MB for the 1,894 extended modules) |
| `external/verify-abc/` | Isolated Lake `v4.34.1` harness (`lakefile.toml`, `lake-manifest.json`, `topo_build.py`, path lists `abc_`, `four_term_`, `higher_abc_`, `erh_sparse_paths.txt`) | Compiles the **unmodified** sources of `external/openai-math/lean` against the **same** Mathlib commit (`d13f23b723b8`) without cloning/patching the 32 third-party dependencies unused by Families 383 & 384 |
| `external/bridges/CheckRH_GRH.lean` | Lean `v4.37.0` signature bridge: `Main.{riemannHypothesis, LFunction_eq_zero_re}` $\to$ `Assumptions.{RiemannHypothesisStmt, GeneralizedRiemannHypothesisStmt}` | Verified via `lake env lean` + `#print axioms` |
| `external/bridges/CheckABC.lean` | Lean `v4.34.1` signature bridge: `OAI.NumberTheory.ABC.{Main, Effective.Main}` $\to$ `Assumptions.{ABCConjectureStmt, EffectiveABCConjectureStmt}` | Verified via `lake env lean` + `#print axioms` |
| `external/bridges/CheckHigherABC.lean` | Complete Lean `v4.34.1` bridge (`1,769` lines, `0 sorry`): Brownawell–Masser (`g ≤ 1`) via `3 × 3` Wronskian + `minimal_four_term_exception` $\to$ exact definitional match to `Assumptions.FourTermABCConjectureStmt` (`k = 4`, `3 + ε`), **+ bridge `LinearForms.jointRadicalBound` $\to$ `Assumptions.JointRadicalBoundStmt`** + `sharp_higher_abc` audit | Verified via `lake env lean` + `#print axioms` (`5/5` pure) |
| `external/bridges/CheckERH.lean` | Lean `v4.34.1` signature bridge: `OAI.NumberTheory.ExtendedRiemannHypothesis.{Main, FormalConjectures}` $\to$ RH, primitive GRH, ERH over any number field `K`, Hecke & Artin `L`-functions | Verified via `lake env lean` + `#print axioms` |
| [`scripts/verify_external_proofs.sh`](../scripts/verify_external_proofs.sh) | Reproducible verification script (`--rh`, `--abc`, `--four-term`, `--higher-abc`, `--erh`, `--all`, `--all-extended`, `--from-source`, `--batch-size`) | Protects RAM via bounded topological waves (`topo_build.py`) and checks multi-line `#print axioms` output |

---

## 2. Exact Inventory of Pinned Repositories and Local Verifications

### A. `external/riemann-hypothesis` — RH & GRH (Alpöge / Anthropic, `grh-lean` edition)

- **Repository**: <https://github.com/leanprover-community/riemann-hypothesis>
- **Pinned commit**: `406bf42fd1aadbe53b8eb5dc31d6796bfd4dd0e6`
- **Toolchain**: `leanprover/lean4:v4.37.0` (**identical to `perfect-number`**)
- **Mathlib commit**: `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (**bit-for-bit identical to `perfect-number`'s `lake-manifest.json`**)
- **Upstream dependencies**: `mathlib` (`b19a33db3379`), `TauCeti` (`v4.37.0` / `8da081f38942`, 5,966 modules with public cache), `literature-links` (`330833d6e53f`).
- **Size**: **827 `.lean` files** (`489,727` lines, `43 MB` of source; `0` uncommented occurrences of `sorry`, `axiom`, `admit`, `unsafe`, or `native_decide` in `src/`).
- **Technical prerequisite**: `scripts/lake-cache-get.py` requires **Python $\ge$ 3.11** (`tomllib`); on a Python 3.10 host, `scripts/verify_external_proofs.sh` automatically falls back to `uv run --python 3.12`.

#### Local Verification Result (December 18, 2026)

1. **Public cache restoration (`3 min 44 s`, exit `0`)**:
   - Mathlib `v4.37.0` (`b19a33db3379`): `9,210` files reused locally (`0` downloads thanks to the identical Mathlib commit shared with `perfect-number`).
   - TauCeti (`8da081f38942`): `5,966` modules restored from `cache.taucetiproject.org`.
   - `grh-lean` (`406bf42fd1aa`): `819/819` artifacts downloaded with `0` SHA-256 errors and unpacked; `lake build --no-build` validated (exit `0`).
2. **Local typechecking of `src/Main.lean`**: `lake env lean src/Main.lean` — exit `0` in `18.2 s`.
3. **Signature bridge and `#print axioms`** (`external/bridges/CheckRH_GRH.lean` — exit `0` in `11 s` in `module` mode, and confirmed in `2 min 27 s` via full non-`module` traversal of `.olean.private`):
   ```text
   'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.RH.bridge_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.RH.bridge_generalizedRiemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

> **Important security note (`CACHE.md`):** downloading and restoring precompiled `.olean` files validates cryptographic SHA-256 matching with the CI build published by the Lean FRO / TauCeti community, but **does not constitute an independent recompilation from source**. For a full independent verification on this machine, run `./scripts/verify_external_proofs.sh --rh --from-source` (inside `tmux`, several hours).

---

### B. `external/openai-math` — *abc* Conjecture, Effective *abc*, `MinimalFourTermException`, `SharpHigherABC` (Family 383) & ERH / Hecke / Artin (Family 384)

- **Repository**: <https://github.com/openai/math>
- **Pinned commit**: `d8a83e95f2784780115951f4e26343f0de305676`
- **Toolchain**: `leanprover/lean4:v4.34.1` (**incompatible with `v4.37.0` → strict isolation mandatory**)
- **Mathlib commit**: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`8,908` official Mathlib cache files)
- **Upstream structure**: massive monorepo of **226,390 files** (`213,049` under `lean/`, `13,341` under `preprints/`), whose `lean/lakefile.lean` declares **33 external Git dependencies** with 16 automatic patches (`post_update`).
- **Transitive closure audit (0 external dependencies outside Mathlib, 0 forbidden primitives)**:
  - **Family 383 — Classical & Effective *abc*** (`abc_sparse_paths.txt`): **585 `OAI.*` modules** (`118,884` lines).
  - **Extended Family 383 — `MinimalFourTermException`** (`four_term_sparse_paths.txt`): **850 `OAI.*` modules** (`177,368` lines).
  - **Extended Family 383 — `SharpHigherAbc`** (`higher_abc_sparse_paths.txt`): **883 `OAI.*` modules** (`192,941` lines); union `MinimalFourTermException ∪ SharpHigherAbc` = **1,075 unique `OAI.*` modules**.
  - **Family 384 — ERH, GRH, RH & Hecke/Artin** (`erh_sparse_paths.txt`): **1,081 `OAI.*` modules** (`199,784` lines, of which `262` are shared with `Vojta.Unbounded`).
  - **Forbidden-primitive scan**: `0` uncommented occurrences of `sorry`, `axiom`, `admit`, `unsafe`, or `native_decide` across all verified modules (`585` *abc* modules + `1,894` unique modules in the `Four ∪ HigherAbc ∪ ERH` extension).
- **Empirically discovered memory guardrail**: on a 32-core / 19 GB RAM WSL host, a direct `lake build` spawns 32 concurrent `lean` processes (OOM risk). The isolated harness [`external/verify-abc/topo_build.py`](verify-abc/topo_build.py) compiles the DAG in **bounded topological waves** (`--batch-size 4` or `6`, with `moreLeanArgs = ["-j", "1"]`), keeping free RAM around `13–14 GB / 19 GB`.

#### 1) Wave 1 — *abc* & Effective *abc* (`OAI.NumberTheory.ABC.{Main, Effective.Main}`) — **Compiled 100% from Source**

1. **Full compilation (`batch_size = 6`, zero project cache)**: **585/585 `OAI.*` modules** (`118,884` lines) compiled by the Lean `v4.34.1` kernel in **15 min 17 s** (`9,508` Lake jobs, exit `0`; footprint `8.7 GB` including `7.7 GB` Mathlib).
2. **Signature bridge and `#print axioms`** (`external/bridges/CheckABC.lean` — exit `0` in `10.9 s`, `0` warnings):
   ```text
   'OAI.NumberTheory.ABC.abc' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ABC.abc.variants.lt_constant_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ABC.Effective.explicit_abc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ABC.bridge_classicalABC' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ABC.bridge_effectiveABC' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

#### 2) Wave 2 — `MinimalFourTermException` & `SharpHigherAbc` (`OAI.NumberTheory.Vojta.Unbounded`) — **Compiled 100% from Source**

1. **Full compilation (`batch_size = 6`, zero project cache)**: **1,075/1,075 `OAI.*` modules** (union of the 850 `Four.MinimalException` modules and 883 `SharpHigherAbc` modules) compiled by the Lean `v4.34.1` kernel in **34 min 16 s** (`5,765` Lake jobs, exit `0`).
2. **Complete `k = 4` & `JointRadicalBound` bridges and `#print axioms`** (`external/bridges/CheckHigherABC.lean`, `1,769` lines — exit `0` in `21 s`, **`0` warnings**, **`0 sorry`**):
   - **Block 1 (`WronskianEngine`)**: `3 × 3` Wronskian engine and formal proof of the **Brownawell–Masser theorem** on every irreducible nonlinear plane curve (`2 ≤ s.m`) of genus `g ≤ 1` (`s.m ≤ 3(s.r - 2)` if `s.g = 0`, `s.m ≤ 3 s.r` if `s.g = 1`).
   - **Block 2 (`exceptional_gt_three_imp_subsum`)**: for every `c > 3`, every curve in `Box c` is a line (`s.m = 1`, `s.r ≤ 2`), so the exceptional locus `exceptional (3 + ε)` is **contained exclusively in the 3 vanishing-subsum lines** (`1 + x₀ = 0`, `1 + x₁ = 0`, `x₀ + x₁ = 0`).
   - **Block 3 (`bridge_fourTermABC`)**: descent of projective height `hgt` (via Bézout on `Fin 4`) and radical `rad` to the minimal subfield `(⊥ : Num) ≃ ℚ` (`𝓞 (⊥ : Num) ≃+* ℤ`), establishing the exact **`k = 4` specialization (exponent `2·4 - 5 + ε = 3 + ε`)** of `Assumptions.NTermABCConjectureStmt`.
   - **Block 4 (`bridge_jointRadicalBound`)**: rational specialization of `OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound` to `ι = Fin k`, `K = ℚ`, `u = 1` (lower bound `log c_i ≤ height (a_i / c_i)` via Bézout, upper bound `Gauge.mean (jointRad z) ≤ log (rad(∏ a_i b_i c_i))` via `radical_smul` and `𝓞 ℚ ≃+* ℤ`, and trivial case `1 ≤ η`), establishing `Assumptions.JointRadicalBoundStmt` definitionally:
   ```text
   'OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.HigherABC.bridge_fourTermABC' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.HigherABC.bridge_jointRadicalBound' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

#### 3) Wave 3 — ERH, GRH, RH & Hecke/Artin (`OAI.NumberTheory.ExtendedRiemannHypothesis.{Main, FormalConjectures}`) — **Compiled 100% from Source**

1. **Full compilation (`batch_size = 6`, zero project cache)**: **1,081/1,081 `OAI.*` modules** (`199,784` lines; `262` reused from Wave 2 + `819` new) compiled by the Lean `v4.34.1` kernel in **33 min 49 s** (`10,004` Lake jobs, exit `0`; combined Waves 2 + 3 footprint in the temporary harness: `12 GB`, including `7.3 GB` Mathlib `v4.34.1` and `4.1 GB` `OAI.*` `.lake/build`).
2. **Signature bridge and `#print axioms`** (`external/bridges/CheckERH.lean` — exit `0` in `12 s`, **`0` warnings**, **`0 sorry`**):
   ```text
   'OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.GRH.generalized_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ERH.extended_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ERH.bridge_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ERH.bridge_primitiveGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ERH.bridge_dedekindERH' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

> **Caution note (*specification gap*):** the full source compilation of the 3 waves above proves **without relying on any project cache** that the Lean `v4.34.1` kernel accepts all proofs and bridges above with no non-standard axioms. Human semantic auditing of the internal architecture of `openai/math` is nevertheless still ongoing in the mathematical community; this is why these statements remain exposed as explicit hypotheses (`Assume...`) in `Assumptions`.

---

## 3. Coverage Matrix for the 13 Hypotheses in `ExternalConjectures.lean`

| Statement in `assumptions/Assumptions/ExternalConjectures.lean` | Actual Usage in `strategy/` | External Source | Formal Correspondence | Local Verification |
| :--- | :--- | :--- | :--- | :--- |
| **`RiemannHypothesisStmt`** (`RiemannHypothesis`) | Analytic hypothesis (reference) | `external/riemann-hypothesis` (`Main.riemannHypothesis`) + `openai/math` (Family 384) | **Definitional equality (`rfl`)** via `CheckRH_GRH.lean` **and** `CheckERH.lean` | ✅ Verified across **2 independent proofs** (`v4.37.0` + `v4.34.1` 100% from source) + `#print axioms` |
| **`GeneralizedRiemannHypothesisStmt`** (`DirichletCharacter.LFunction`) | Analytic hypothesis (reference; note that `SuperNortonConcentrationStmt` is now discharged **100% unconditionally with 0 GRH** in `AllOddPrimeSelbergAndUnconditionalSuperNorton.lean`) | `external/riemann-hypothesis` (`Main.LFunction_eq_zero_re`) + `openai/math` (primitive characters) | **Definitional equality (`rfl`)** via `CheckRH_GRH.lean` (+ `bridge_primitiveGRH` in `CheckERH.lean`) | ✅ Verified on `v4.37.0` + `v4.34.1` (100% from source) + `#print axioms` |
| **`ABCConjectureStmt`** | Used throughout (`AssemblyStatus`, `LockBAlphaFiveTotalZeroPolyKill`, `IsoScalarDirectedExcessAndJRBKill`, `ZeroPolyKColorCascadeAndBeyondQuadModelM1`, `EvenPerfectABCAndBarriers`, etc.) | `external/openai-math` (`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`) | **Direct implication proved** (`CheckABC.lean`, `radical` equal by `rfl`) | ✅ **Compiled 100% from source** (585 modules, 15 min 17 s) + `CheckABC.lean` + `#print axioms` |
| **`EffectiveABCConjectureStmt K`** | Master hypothesis across `AssemblyStatus`, `LockBAlphaFiveTotalZeroPolyKill` (`6 → 5` locks), `LockCAlphaGeFiveOmegaThreeEngine`, `ModelM3*`, `OvernightWallsBreakthroughSynthesis` | `external/openai-math` (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`) | **Direct implication proved** for `K ε := (cutoff ε : ℝ) + 1` (`CheckABC.lean`, 4-exponential-tower `cutoff`) | ✅ **Compiled 100% from source** (585 modules, 15 min 17 s) + `CheckABC.lean` + `#print axioms` |
| **`FourTermABCConjectureStmt K4`** (`k = 4` specialization, `3 + ε`) | Consumed by `DrisNarrowBandTight`, `LockCOmegaFourFinalPocketsZeroPolyClosure`, `PolyQuadrinomialAndWhiteBoxOPNKill`, `Voie5BakerOchemImpossibilities` | `external/openai-math` (`MinimalFourTermException`) | **Exact definitional match** (`PerfectNumber_FourTermABCStmt`) proved via Brownawell–Masser (`g ≤ 1`) + `minimal_four_term_exception` in `CheckHigherABC.lean` (`bridge_fourTermABC`) | ✅ **Compiled 100% from source** (1,075 modules) + `CheckHigherABC.lean` (`0 sorry`, `0` warnings) + `#print axioms` |
| **`MinimalFourTermExceptionStmt`** (plane curve locus `Box c`, `c > 1`) | Consumed by `FourTermMinimalExceptionTopPrime`, `H1UnboundedGHirzebruchAtlas`, `PolyQuadrinomialAndWhiteBoxOPNKill`, `TargetDSliceClosureBreakthrough` | `external/openai-math` (`OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception`) | **Direct specialization over `ℚ`** (`c > 1`) matching `minimal_four_term_exception` audited in `CheckHigherABC.lean` | ✅ **Compiled 100% from source** (1,075 modules) + `#print axioms` |
| **`JointRadicalBoundStmt`** (joint radical bound over `ℚ`, arbitrary `k`) | Consumed by `LockCJointRadical`, `LockCEoOneAllKComplete`, `RadicalWallHalfJointRadical`, `LockBZeroPolySchwartzZippelJRB` (`JointRadicalBoundAt 2/3`), `BakerWigertAndReducedTauCriticalWall`, `ModelM3*` | `external/openai-math` (`OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound`) | **Exact definitional match** (`PerfectNumber_JointRadicalBoundStmt`) proved in `CheckHigherABC.lean` (`bridge_jointRadicalBound`, `0 sorry`) | ✅ **Compiled 100% from source** (1,075 modules) + `CheckHigherABC.lean` (`21 s`, `0` warnings) + `#print axioms` (`5/5` pure) |
| **`NTermABCConjectureStmt K`** (Browkin–Brzeziński, `k ≥ 3`) | Specialized at `k = 3` (`effective_abc_of_nterm_abc`) and `k = 4` (`fourTermABC_of_nTermABC`) — **never `k ≥ 5`** | `external/openai-math` (`MinimalFourTermException` + `SharpHigherAbc`) | **✅ 100% of uses in `strategy/` proved:** `k = 3` via `CheckABC.lean` and `k = 4` via `CheckHigherABC.lean`. For `k ≥ 5`, `sharp_higher_abc` retains an exceptional hypersurface `P = 0`. | ✅ **Compiled 100% from source** (1,075 modules, 34 min 16 s) + `CheckHigherABC.lean` + `#print axioms` |
| **`TruncatedVojtaSigmaSurfaceStmt`** (Vojta 1998 on blown-up Hirzebruch `(𝔽̃_{2e}, D̃_red)`) | Consumed by `LockCHirzebruchTruncatedVojta`, `H1UnboundedGHirzebruchAtlas`, `LockCOmegaThreeTotalZeroPolyClosure`, `LockCAlphaGeFiveOmegaThreeZeroPolyClosure`, `OvernightWallsBreakthroughSynthesis` (`3/10 + δ` corridor & `ω(d) ≤ 3` all `α`) | Standard algebraic-geometry conjecture (Vojta 1998; corresponds to `OAI.ComparatorChallenges.TruncatedVojta` in `openai/math` Fam. 383) | Pure Diophantine specialization (`2e - 1 - ε`, optimal by Pell families; zero OPN predicates, anti-`IMP-12`) | ❌ Direct bridge from `OAI.TruncatedVojta` (`v4.34.1`) not yet written; remains explicit parameter |
| **`UniformMordellHyperellipticTwistStmt`** (Dimitrov–Gao–Habegger 2021 / Kühne 2021) | Consumed by `HyperellipticInvolutionSplitting`, `UniformMordellAndGRHLittlewoodOPNClosure` | Published peer-reviewed theorem (*Annals of Math.* 2021) | Standard literature statement (2-descent + DGH–Kühne bound on `C_{e,d}(ℚ)`) | ❌ No Lean 4 formalization yet; remains explicit parameter |
| **`ExplicitGRHLittlewoodClassNumberStmt`** (Littlewood 1928 / LLS 2015 under GRH) | Consumed by `ImagQuadRedeiFourRank`, `RedeiLegendreUnconditionalQRBridge`, `UniformMordellAndGRHLittlewoodOPNClosure` | Classical conditional theorem under quadratic GRH | Explicit `h(-d) ≤ C √d log log(4d+16)` | ❌ No direct Lean 4 deduction from `CheckRH_GRH.lean` yet; remains explicit parameter |
| **`BakerExplicitABCStmt`** ($C \varepsilon^{-\omega(abc)}$) | Consumed by `AssemblyStatus`, `Voie5*`, `EvenPerfectABCAndBarriers`, `BakerWigertAndReducedTauCriticalWall` | **No public proof** (not implied by `openai/math`) | **❌ Strictly stronger conjecture than *abc***: `Effective.cutoff` in `openai/math` grows as a 4-exponential tower, not as $\varepsilon^{-\omega(abc)}$. | ❌ Remains an open hypothesis in `Assumptions` |
| **`EffectiveLinnikERHStmt`** ($p \le C (\varphi(q)\log q)^2$) | Used only in `EvenPerfectGRHAndERH` and `SuperNortonPastenCoupling` (`effectiveLinnikERH_of_bach_theta_lower`); **not used in OPN walls** (directional mismatch: existence of a small prime gives neither a sieve upper bound nor a Diophantine exclusion) | `external/openai-math` (Family 384: `ERH` + `GRH` + `Hecke/Artin`) | **⚠️ Partial bridge (ERH/GRH proved, analytic deduction at root missing)** | ✅ **ERH + Hecke/Artin compiled 100% from source** (1,081 modules, 33 min 49 s) + `CheckERH.lean` + `#print axioms` |

---

## 4. Reproducible Commands and Notes on Future Direct Integration

### Reproduce Verifications Locally

```bash
./scripts/verify_external_proofs.sh --rh                            # RH & GRH (v4.37.0, CI cache)
./scripts/verify_external_proofs.sh --abc --batch-size 6            # abc & Effective abc (v4.34.1, 585 modules)
./scripts/verify_external_proofs.sh --four-term --higher-abc --batch-size 6  # MinimalFourTermException + SharpHigherAbc + k=4 bridge (1,075 modules)
./scripts/verify_external_proofs.sh --erh --batch-size 6            # ERH + GRH + Hecke/Artin (1,081 modules)
./scripts/verify_external_proofs.sh --all-extended --batch-size 6   # Full suite (RH + abc + FourTerm + HigherABC + ERH)
```

### Notes on Optional Future Direct Integration

- **For RH / GRH (`v4.37.0`)**: because `external/riemann-hypothesis` shares **exactly** Lean `v4.37.0` and the **same Mathlib commit `b19a33db3379`** as `perfect-number`, wiring a `[[require]]` entry in `lakefile.toml` to discharge `instance : AssumeRiemannHypothesis` and `instance : AssumeGeneralizedRiemannHypothesis` is **technically feasible today**, at the cost of adding ~16 GB of dependencies (`TauCeti` + `grh-lean`) to every contributor's build. The current choice (isolated submodule) deliberately keeps the main repository lightweight.
- **For `openai/math` (`v4.34.1`)**: wiring a direct `[[require]]` dependency into `perfect-number` (`v4.37.0`) would require either porting the relevant modules from Lean `v4.34.1` to `v4.37.0` or waiting for a community port to `v4.37.0` (analogous to `leanprover-community/riemann-hypothesis`), while keeping in mind the ongoing human semantic audit (*specification gap*).
- **Alternative upstream verification via `comparator`**: to run `comparator` + `nanoda` directly inside `external/openai-math/lean` on `ComparatorChallenges/{ClassicalABC,EffectiveABC,MinimalFourTermException,SharpHigherABC,ERH,HeckeArtin}.json`, follow `external/openai-math/lean/ComparatorChallenges/README.md` (note: `lake update` there clones and patches all 33 monorepo dependencies and requires `GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1` on very large builds).
- **Analysis of reusable mathematical techniques and intermediate theorems**: for a detailed map of internal engines, portable theorems (`JointRadicalBound`, `PadicLogarithms`, `GaussValuation`, `ImaginaryQuadraticField`, `AlgHeight`), tactic tools (`HasLogBound` / `scale_arith`, `Speed.lean`), and dead ends against the 6 residual locks of `OddPerfect`, see [`literature/2026_Analysis-RH-abc-Techniques-for-OddPerfect.md`](../literature/2026_Analysis-RH-abc-Techniques-for-OddPerfect.md).
