# Analysis of Proof Techniques and Intermediate Theorems from RH and *abc* Reusable for `no_odd_perfect`

> **Historical note (updated Dec. 26, 2026):** This technical source-code audit was conducted on December 18, 2026 and directly guided the subsequent pure-Mathlib implementation wave. Almost all actionable priorities from §5 have since been **completed or definitively settled**:
> - **P1 (`HasLogBound` + `JointRadicalBoundStmt` + `CheckHigherABC`)** — **DONE** ([`LogScaleBounds.lean`](../strategy/Strategy/Proofs/LogScaleBounds.lean), [`ExternalConjectures.lean`](../assumptions/Assumptions/ExternalConjectures.lean), [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean)).
> - **P2 (`PadicLogarithms/Log/*` 1-to-1 port + `LinearForms2Log/*` 2-log stack + $\mathbb{Z}[\omega]$ descent)** — **DONE** ([`PadicLog/`](../strategy/Strategy/Proofs/PadicLog/Def.lean), [`LinearForms2Log/`](../strategy/Strategy/Proofs/LinearForms2Log/Pell7SkolemSieve.lean), [`CubicReciprocityEisensteinCore.lean`](../strategy/Strategy/Proofs/CubicReciprocityEisensteinCore.lean)).
> - **P3 (`FourTermABC` over $\mathbb{Q}(\sqrt{-3})$)** — **REFUTED** (0/120 LP gain in Lock B; universal Mason–Stothers no-go in Lock C); meanwhile **`ResLockBAlpha5` was 100% eliminated at 0-`Poly` under `EffectiveABC` alone**, **`ω(d) ≤ 3` was 100% closed across ALL `α ≥ 1` at 0-`Poly`**, and **`SuperNortonConcentrationStmt` was discharged 100% unconditionally with ZERO GRH**. See [`docs/CURRENT_STATUS.md`](../docs/CURRENT_STATUS.md) for the up-to-date status.

- **Date of analysis**: `December 18, 2026`
- **Lean 4 sources audited directly (source-code inspection, zero extrapolation)**:
  1. **`external/riemann-hypothesis`** (Alpöge / Anthropic, `grh-lean` edition @ `406bf42fd1aa`, **Lean `v4.37.0`**, same Mathlib commit as `perfect-number`, `827` files, `489,727` lines, `0 sorry`).
  2. **`external/openai-math`** (OpenAI Families 383 & 384 @ `d8a83e95f278`, **Lean `v4.34.1`**, `ABC` `330` files / `35,959` lines, `Vojta/Unbounded` `265` files / `28,450` lines, `Transcendence` `628` files / `192,564` lines, `ExtendedRiemannHypothesis` `631` files / `78,078` lines, `0 sorry`, `0` external dependencies outside Mathlib).
- **Reference targets in `perfect-number`**: the **6 residual locks** of [`AssemblyStatus.lean`](../strategy/Strategy/Proofs/AssemblyStatus.lean) (`hResB_not3`, `hResB_alpha5`, `hResB_alpha_ge17`, `hResC_alpha_ge5_tight`, `hResC_omega_ge3_g1_tight`, `hResC_omega_ge3_g_gt1_tight`), the `T12` avenue (working notes `t12_lock_c_omega_ge3_tight_notes.md`), and the unconditional workstreams ($\operatorname{rad}(n) < n^{3/5}$, $\omega(n) \ge 7$, even exponents).

---

## 1. Executive Summary — The 6 Key Takeaways

> **Anti-hallucination convention**: every claim below explicitly distinguishes **[PROVED IN SOURCE]** (verified in the cited `.lean` file), **[TRANSFERABLE AVENUE]** (mathematical strategy to formalize in `perfect-number`), and **[OBSTRUCTION / GAP]** (genuine theoretical or technical limitation).

1. **A powerful theorem in `openai/math` still unexploited for Lock C: `Vojta.Unbounded.LinearForms.jointRadicalBound`** *(**[PROVED IN SOURCE]**, compiled 100% from source)* — Unlike applying *abc* equation by equation (which multiplies the shared prime factors of $\operatorname{rad}(d)$ by $k = \omega(d)$ and stalls on the `k = 3, e_max = 1` wall of `T12`), **`JointRadicalBound`** applies a simultaneous *abc* bound to $k$ equations while counting the **joint radical** $\operatorname{rad}(\operatorname{lcm}_i(a_i b_i c_i))$ **only once** (outside an exceptional polynomial $P \ne 0$). For the $k$ equations $q_i^{2e_i+1} - 1 = (q_i - 1)\sigma(q_i^{2e_i})$ of Lock C ($\alpha = 1$), the net surplus becomes $\sum_{i \neq 0} (2e_i - 1)\log q_i - \log q_0$, which is **strictly positive even for $e_1 = e_2 = 1$** as soon as $q_1 q_2 > q_0^{1+\delta}$ *(**[TRANSFERABLE AVENUE]** subject to controlling the hypersurface $P = 0$ at fixed $k$)*.
2. **Descent over fixed number fields ($K = \mathbb{Q}(\sqrt{-3})$) in Lock B** — `sharp_higher_abc`, `uniformFormsBound`, and `minimal_four_term_exception` hold over **every number field $K$** with error term $C \cdot \operatorname{cost}_u(K) = C [K:\mathbb{Q}]^u (1 + \frac{\log|D_K|}{[K:\mathbb{Q}]})$ *(**[PROVED IN SOURCE]**)*. Over fixed fields such as $\mathbb{Q}(\sqrt{-3})$ (`hResB_alpha5`, `hResB_alpha_ge17`: factorization of $p^2 \pm p + 1 = (p \pm \omega)(p \pm \bar{\omega})$), $\operatorname{cost}_u(K) = O(1)$; on the `riemann-hypothesis` side, `ImaginaryQuadraticField.lean` already provides prime-ideal factorization in $\mathbb{Q}(\sqrt{-d})$ in `v4.37.0` *(**[TRANSFERABLE AVENUE]**, passes the anti-spoof filter)*.
3. **A nearly complete stack to formalize linear forms in 2 logarithms (Laurent / Bugeaud–Laurent) *unconditionally* (without *abc*)** — `openai/math` contains a standalone library of **`864` lines, 100% pure Mathlib**: **`PadicLogarithms/Log/*`** (`Padic.log`, `PadicComplex.log`, `expRadius`, `norm_log`), complemented by **`Transcendence/Arith/AlgHeight/*`** (Weil heights, Liouville, `MvSize`, `mvSize_det`), **`GaussValuation.lean`** (`le_ellVal_geom_sum`, $\ell$-adic valuations of $\zeta^j - 1$), and the interpolation determinant pattern **`TwistedLattice.covolume_add_index_nonneg`** (Laurent 1994) in `riemann-hypothesis` *(**[TRANSFERABLE AVENUE]** with high impact for Lock B and Nagell–Ljunggren/Goormaghtigh)*.
4. **Why `EffectiveABC` from `openai/math` does NOT close the finite bound $B$ of `AssemblyStatus.lean`** *(**[PROVED IN SOURCE]**)* — Inspection of `ABC/Effective/{Statement,ParameterChoice}.lean` shows that `cutoff δ` is a **4-exponential tower**: $s = 2^{\lceil 64000/\eta \rceil} \to k = 2^{s^{50}} \to h_0 = 2^{k^3} \to \operatorname{cutoff}(\delta) = 3^{h_0}$. Plugging `K = cutoff + 1` into `no_odd_perfect_of_effective_abc_and_locks_v4` yields a numerically inaccessible threshold $B$, confirming why **only** explicit Baker/Laurent-type bounds or reductions without a finite bound can bring $B$ down to a verifiable threshold.
5. **Immediately usable Lean `v4.37.0` engineering gains (maximum ROI, 100% pure Mathlib)** — `riemann-hypothesis` contributes the **`HasLogBound` + `scale_arith` / `scale_split`** framework (`Magnitudes.lean`), the **`Speed.lean`** optimizations (`attribute [simp ←, simp]`, `IsVoid`, `GradeZero` priority), documentation of a Lean 4.37 pitfall (`grind` over `ℝ` with large numerals), and highlights tactics **already present in our Mathlib `v4.37.0`** (`IntervalDyadicReal.{Exp,Log,Sqrt}`, `SelbergSieve`, `Chebyshev`). On the `openai/math` side, **`Transcendence/Arith/Scl.lean`** provides the log-linear tactic `scl`.
6. **Acknowledged structural limits (waste avoidance)** — The core machinery of both proofs (unitary groups $U(p,q)$, theta correspondence, discrete series, Shimura varieties, Kisin modules, crystalline cohomology, `GlobalSieve` on the RH side; `TensorHeight`, `Pressure`/`Activation`/`Perceptron`/`SpectralBooks`, `Transcendence/Eff` on the OpenAI side) is **inapplicable** to the 6 Diophantine locks of `OddPerfect` and **does not break the spoof barrier**. Likewise, `Primes.lean` from `riemann-hypothesis` does not prove `EffectiveLinnikERHStmt` (3 independent obstructions).

```mermaid
flowchart LR
  subgraph RH["external/riemann-hypothesis (v4.37.0)"]
    RH_T["Magnitudes (HasLogBound, scale_arith) & Speed.lean"]
    RH_N["GaussValuation, ImaginaryQuadraticField, SUnits, ValuativeIntegrality"]
    RH_D["TwistedLattice (Laurent 1994), SiegelLemma, RootLemma (gaussFiltration)"]
    RH_A["LFunctionGrowth, Tauberian (Gamma), PolyaVinogradov, sum_Icc_vonMangoldt"]
  end

  subgraph OAI["external/openai-math (v4.34.1)"]
    OAI_J["Vojta.LinearForms: jointRadicalBound & uniformFormsBound"]
    OAI_P["PadicLogarithms/Log (864 lines, pure Mathlib)"]
    OAI_H["Transcendence/Arith: AlgHeight, Gauge/Minkowski, Geometry/Count, Scl"]
    OAI_W["ABC/Zero/Wronskian & FrobeniusComparison (no char 0)"]
  end

  subgraph OP["perfect-number targets"]
    LB["Lock B (alpha >= 5, m < p^alpha, Phi_d(p), s v^2)"]
    LC["Lock C (alpha = 1, omega(d) >= 3, T12)"]
    UN["Unconditional (rad(n), omega >= 7, even exponents)"]
    ENG["Lean v4.37.0 engineering (tactics & perf)"]
  end

  OAI_J ==>|"Joint radical counts rad(d) once"| LC
  OAI_J -->|"Fixed fields Q(sqrt(-3))"| LB
  OAI_P ==>|"p-adic linear forms in 2 logs"| LB
  OAI_H -->|"Weil heights / Liouville / Siegel"| LB
  RH_N -->|"LTE valuations & Z[omega]"| LB
  RH_N -->|"Z[omega] / Q(sqrt(-d))"| LC
  RH_D -->|"Interpolation determinants"| LB
  RH_A -->|"psi(x) bound, L'/L, Tauberian"| UN
  RH_T ==>|"Immediate adoption"| ENG
  OAI_H -->|"scl tactic"| ENG
```

---

## 2. Deep Audit of `external/riemann-hypothesis` (Lean `v4.37.0`)

### 2.1 Critical Portability Point: `Mathlib` vs. `TauCeti`
Although `external/riemann-hypothesis` shares the exact same Lean `v4.37.0` toolchain and Mathlib commit (`b19a33db3379`) as `perfect-number`, its `lakefile.toml` depends on **`TauCeti` (`v4.37.0`, ~5,966 modules)**. Several files under `src/Lib/` act as bridges to `TauCeti`. The tables below systematically distinguish:
- **`[Pure Mathlib]`**: directly copyable/adaptable into `perfect-number` with zero new dependencies;
- **`[Depends on TauCeti]`**: inspiring technique and statement, but requires either a short pure-Mathlib rewrite or selective porting;
- **`[Coupled to New]`**: integrated with the adelic GRH data (`Data P`, `CMType`, `HasEnoughRootsOfUnity E 5040`).

### 2.2 Analytic Number Theory (`src/Lib/Analytic/` & `src/New/Reduction/Zeros/`)

| File (lines) | Key declarations (verified) | Status & dependencies | Practical usefulness for `OddPerfect` |
| :--- | :--- | :--- | :--- |
| `src/New/Reduction/Zeros/PrimeNumberTheorem.lean` (229 lines) | `New.sum_Icc_vonMangoldt_le_six_mul` ($\sum_{n \le z} \Lambda(n) \le 6 \lfloor z \rfloor$), `New.abs_primeRemainder_sub_le_log`, `New.eventually_abs_primeRemainder_exp_le_inv_pow` | `sum_Icc_vonMangoldt_le_six_mul` = **`[Pure Mathlib]`** (4 lines via `Chebyshev.psi_le_const_mul_self`); rest `[Depends on TauCeti]` | Copyable in 4 lines for any elementary bound on $\psi(x)$ / $\theta(x)$ (e.g., prime-product estimates). |
| `src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean` (274 lines) | `New.regularL`, `New.norm_regularL_le_linear` ($\le 8 N |s|$ for $\operatorname{Re} s \ge 1/2$), `New.norm_regularL_le_sq` ($\le l^2$ explicit via Hadamard 3-lines), `New.norm_deriv_regularL_le` ($\le 2 l^3$) | `[Depends on TauCeti]` (`LFunction.Bounds`) + Mathlib Hadamard | **Useful only if formalizing `GRH ⇒ EffectiveLinnikERHStmt`** (explicit bounds in $N$ and $|s|$). |
| `src/Lib/Analytic/PrimeNumberTheorem/Tauberian.lean` (359 lines) | `New.eventually_abs_le_inv_pow_of_transform` (Post–Widder / Gamma distribution, **without contour integration**), `New.abs_sub_le_of_unit_steps` | `abs_sub_le_of_unit_steps` = **`[Pure Mathlib]`**; main theorem `[Depends on TauCeti]` | Elegant Lean pattern for avoiding Perron's formula if a Tauberian / asymptotic theorem on prime sums is desired. |
| `src/Lib/Analytic/PolyaVinogradov.lean` (78 lines) & `QuadraticTwist.lean` (801 lines) | `New.polya_vinogradov` ($\|\sum_{v \le X} \chi(v)\| \le 2\sqrt{q}(1 + \log q)$), `two_pow_omega_le_two_mul_sqrt` ($2^{\omega(r)} \le 2\sqrt{r}$), `New.dirichletCharacter_jacobiSym_ne_one`, `New.norm_sum_jacobiSym_le` | `[Depends on TauCeti]` (`PolyaVinogradov`, `Quadratic.*`) | Secondary: useful for controlling Jacobi-symbol sums in the graph $G(N)$ or $2^{\omega(r)}$; does not touch the 6 locks. |
| `src/Lib/Analytic/Primes.lean` (426 lines) | `New.exists_prime_modEq_one_log_mem` ($\forall^{\infty} W,\ \forall k > 1,\ M^k \le W^A \implies \exists p \equiv 1 \pmod{M^k},\ \log p \in [U, U+W]$) via contour-free Newman–Zagier Gaussian cutoff | `[Depends on TauCeti]` (`GaussianCutoff`, `PowerLevel`) | **Does NOT prove `EffectiveLinnikERHStmt`** (see diagnosis below). Instructive Newman–Zagier pattern. |

**Why `Primes.lean` does not yield `EffectiveLinnikERHStmt`** *(**[OBSTRUCTION / GAP]**)*:
1. Ineffective asymptotic quantifier (`∀ᶠ W in atTop`);
2. Modulus restricted to powers `M ^ k` of a **fixed** base `M` (allowing Siegel zeros to be ruled out by descent to the fixed modulus `M ^ 2`);
3. Only the residue class `1 mod M^k`, without a uniform $O((\varphi(q)\log q)^2)$ bound.

### 2.3 Cyclotomy, Quadratic Fields, $S$-Units, and $\ell$-Adic Valuations

| File (lines) | Key declarations (verified) | Status & dependencies | Practical usefulness & anti-spoof filter |
| :--- | :--- | :--- | :--- |
| `src/Lib/General/NumberTheory/GaussValuation.lean` (475 lines) | `New.Selmer.le_ellVal_geom_sum` ($v(\alpha - 1) \ge \rho \le 1 \Rightarrow v(\sum_{i < \ell^n} \alpha^i) \ge n\rho$), `New.Selmer.ellVal_sub_one_of_isPrimitiveRoot` ($v(\zeta - 1) = 1/\varphi(\ell^{h+1})$), `New.Selmer.ellVal_pow_sub_one_of_isPrimitiveRoot` ($v(\zeta^j - 1) = \ell^{v_\ell(j)}/\varphi(\ell^{h+1})$), `gaussVal_mul`, `gaussVal_eq_add_sum_roots` | `[Depends on TauCeti]` + `SelmerModules`, but the proofs of `le_ellVal_geom_sum` and the root-of-unity valuations are short (**~40–60 lines rewritable in pure Mathlib**) | **High (Lock B & C)**: captures precisely the $\ell$-adic valuations of geometric sums $\sigma(p^\alpha)$ and of $\Phi_d(p) = \prod(\zeta - p)$. **Passes the anti-spoof filter** (true valuations $v_\ell$). |
| `src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean` (590 lines) | `New.totient_mul_totient_le_finrank`, `New.QuadField d` ($\mathbb{Q}(\sqrt{-d})$ for $d \equiv 3 \pmod 4$), `New.QuadField.embOfPrimitiveRoot`, `different_eq_span_and_adjoin_betaK` ($\mathcal{O}_K = \mathbb{Z}[\frac{1+\sqrt{-d}}{2}]$), `span_eq_or_exists_span_eq_mul`, `prime_inert_or_eq_mul` | Core **`[Pure Mathlib]`** (a few lemmas via `TauCeti.NumberTheory.Multiquadratic`) | **High (Lock B `hResB_alpha5` / `hResB_alpha_ge17` & Track 3)**: explicit factorization of $p^2 \pm p + 1 = s_i z_i^2$ in $\mathbb{Z}[\omega]$ ($d = 3$) and of $x^2 + d y^2$ in $\mathcal{O}_K$. **Passes the anti-spoof filter** (unique prime-ideal factorization in $\mathcal{O}_K$). |
| `src/Lib/General/NumberTheory/SUnitsAndClassNumber.lean` (149 lines) | `New.exists_ideal_pow_eq_span_singleton`, `New.eq_zero_of_forall_norm_lt_one` (an algebraic integer $< 1$ at every infinite place equals $0$), `New.SUnit.dirichlet_unit_theorem` | First two **`[Pure Mathlib]`**; `SUnit` `[Depends on TauCeti]` | **Good (algebraic foundation)**: recasting Lock B / Nagell–Ljunggren equations as $S$-unit equations in $\mathbb{Q}(\sqrt{-d})$ or $\mathbb{Q}(\zeta_d)$. |
| `src/Lib/General/Algebra/ValuativeIntegrality.lean` (32 lines) & `FrobeniusOrbits.lean` (255 lines) | `RingHom.isIntegralElem_iff_forall_valuationSubring` (32 lines), `FiniteField.finrank_dvd_iff_forall_pow_card_eq`, `New.natDegree_eq_div_gcd_of_common_root` | `ValuativeIntegrality` = **`[Pure Mathlib]`**; `FrobeniusOrbits` mixed | Lightweight building blocks useful for the splitting of $\Phi_d(X) \bmod p$. |
| `src/Lib/ClassField/Global/ArtinReciprocity.lean` (645 lines) | `New.exists_prime_dvd_orderOf` (via `TauCeti` Zsigmondy), `New.artin_reciprocity`, `New.map_eq_one_iff_pos` | Heavy adelic CFT + `TauCeti` | **Redundant / oversized**: `perfect-number` already has `Strategy.zsigmondy_primitive_divisor` in pure Mathlib (`CyclotomicAndGraph.lean`). |

### 2.4 Geometry of Numbers, Interpolation Determinants, and Gauss Filtrations

| File (lines) | Key declarations (verified) | Status & dependencies | Practical usefulness for `OddPerfect` |
| :--- | :--- | :--- | :--- |
| `src/New/Reduction/Lattices/TwistedLattice.lean` (512 lines) & `Colength.lean` (139 lines) | `New.TwistedLattice.covolume_add_index_nonneg` ($0 \le c + 2\delta + n'(b_{\text{short}} + b_{\text{denom}}) + b_{\text{volume}}$: Archimedean size vs. $p$-adic divisibility, inspired by **Bost 2001 / Laurent 1994**), `CovolumeLe.sumElim` (Fischer), `New.ColengthDvd` | `[Coupled to New]` + `[Depends on TauCeti]` | **Very strong conceptual pattern**: the specialized version over $\mathbb{Q}$ (without place-by-place twists: product formula over $\mathbb{Q}$ + Hadamard) is the heart of **Laurent's (1994) interpolation determinant method** for linear forms in 2 logarithms (Lock B, Goormaghtigh). |
| `src/New/Spanning/RemainingTerms/SiegelLemma.lean` (749 lines) & `MinkowskiTheorems.lean` (696 lines) | `New.Filling.siegel_lemma` (adelic Bombieri–Vaaler), `New.minkowski_first`, `New.Core.minkowski_second_theorem` | `[Coupled to New]` + `[Depends on TauCeti]` | Useful methodology, though over $\mathbb{Z}$ an elementary Siegel lemma via the pigeonhole principle (~50 lines pure Mathlib) is more than enough. |
| `src/New/UpperBound/ElementaryDivisors/RootLemma.lean` (249 lines) | `New.gaussFiltration`, `New.algHom_sub_mem_gaussFiltration_of_gain` (preservation of the weighted Gauss filtration on `MvPolynomial σ R` under a perturbation of gain $\delta \ge 0$) | Wrapper `[Depends on TauCeti]` (`MvPolynomial.GaussFiltration`) | The `FrobeniusCycle` part is specific to RH, but the `gaussFiltration` pattern (~50 lines pure Mathlib) transfers to **zero lemmas** / Stepanov's polynomial method. |
| `src/Lib/General/LinearAlgebra/{IntegralLattices,HermiteForm}.lean` (931 + 263 lines) | `New.exists_generalized_inverse`, `New.exists_mul_add_mul_eq_one`, `New.v_matrix_mul_le`, `New.mem_intGL_iff_det` (**`[Pure Mathlib]`**); SNF/HNF (`[Depends on TauCeti]`) | Mixed | Valued linear-algebra building blocks usable for integral lattices and integer matrices. |

### 2.5 Immediately Adoptable Lean `v4.37.0` Tooling (`Magnitudes.lean` & `Speed.lean`)

1. **`src/New/Reduction/Data/Magnitudes.lean` (725 lines, core ~180 lines 100% `[Pure Mathlib]`)**:
   - Defines `class HasLogBound (D : Data P) (u : Bool) (F : ℝ) (l : outParam ℝ)` (`if u then |F| ≤ exp l else exp l ≤ F`), where the exponent `l` is synthesized automatically over the syntax tree (`1`, `exp c`, `ℕ`, `^`, `√`, `*`, `+`, `/`, `∑`, `log`, `A!`).
   - The macros **`scale_arith D`** and **`scale_split D`** discharge multi-scale inequalities (`F < G`, `A ≤ B`) in **a single line** (`D.nat_le_of_hasLogBound`), avoiding the combinatorial explosion of nested `max`/`min` expressions.
   - **Lean `v4.37.0` pitfall documented at lines 188–190**: the Lean 4.37 kernel rejects `grind` proofs over `ℝ` containing overly large numerals (hence `scale_grind` is restricted to numerals $\le 1000$, falling back to `scale_arith`/`scale_split`).
   - **Concrete gain for `perfect-number`**: directly applicable to `OddPerfectParams n` to automate dozens of exponent inequalities in `LockBTightBounds.lean`, `LockCOmegaGeThreeDeep.lean`, `DrisNarrowBandTight.lean`, and `AssemblyStatus.lean`.
2. **`src/Lib/Speed.lean` (110 lines, 100% `[Pure Mathlib]`, 0 axioms)**:
   - Lowers the priority of `SetLike.GradeZero.inst*` instances (`attribute [instance 20]`).
   - Trick **`attribute [simp ←, simp]`**: **persistently** removes (propagating to importing files, unlike `attribute [-simp]`) 46 expensive `simp` lemmas.
   - **`New.IsVoid`** (`@[simp 1001] lemma isEmpty_iff_isVoid : IsEmpty α ↔ IsVoid α := .rfl`) to short-circuit `IsEmpty` instance search inside `simp`.
   - **Tactics already present in our Mathlib `v4.37.0`** (spotted via `Speed.lean`): **`Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.{Exp,Log,Sqrt}`** (certified numerical bounds on `exp`/`log`/`sqrt` without manual ad hoc work!), `Mathlib.Tactic.NormNum.{IsCoprime,IsSquare,LegendreSymbol,ModEq,NatLog,NatSqrt,Prime}`, `Mathlib.NumberTheory.SelbergSieve`, `Mathlib.NumberTheory.Chebyshev`, `Mathlib.RingTheory.Radical.NatInt`.

---

## 3. Deep Audit of `external/openai-math` (Lean `v4.34.1`, `@ d8a83e95f`)

### 3.1 Overall Architecture and Actual Mechanics of `ABC` / `ABC/Effective`
Contrary to standard expectations (IUT / Mochizuki's theory), OpenAI's proof rests on a **contradiction between packet decoding mod $p$ and adelic tensor-price savings** (with zero external dependencies outside Mathlib `d13f23b7`):
1. **Base-$e^{H/k}$ expansion & probes** (`ABC/Rational/ProbesMain.lean`, `ABC/Effective/Rational/Deduction.lean`): a counterexample $(a,b,c)$ to $(1-\eta)\log c < \log\operatorname{rad}(abc)$ ($H = \log c$) yields 3 matrix blocks $M_0, M_1, M_2$ with disjoint row supports achieving an adelic saving `Saving (σ.zeta * H)`.
2. **From qualitative to effective (`Effective/Params.lean`, `Effective/Fold/SimultaneousTransport.lean`)**: for an isolated counterexample, one constructs cheap substitutes congruent mod $\ell^s$ for all primes $\ell \in [H^{50}, H^{100}]$ yet of height $T X^{995} \ll T X^{1000}$, folded via `Fold.simultaneous_transport`.
3. **Polarization, Decoder, Witt & Wronskian without characteristic $0$** (`ABC/Polar.lean`, `ABC/Decoder/Main.lean`, `ABC/Zero/{Wronskian,Main}.lean`, `ABC/Effective/Line/{FrobeniusExtraction,FrobeniusComparison,ValuedZeroEstimate}.lean`):
   - **`ABC/Zero/Wronskian.lean`** (`131` lines): `wronskian_kill` eliminates $Q = D^{[p]}$ without assuming $\operatorname{char} = 0$ via $\det(D^{[i]}(Q^{[j]} f))$, and then `Zero.project` descends the Witt slots (`badBound` $\le (8a)^{2^s}$).
   - **`FrobeniusExtraction.lean` & `FrobeniusComparison.lean`**: greedy extraction `Root.greedy` ($f \mapsto D^{[p-1]}(f X^a)$) preserving a first log-valuation $v$ while bounding the loss in a second log-valuation $w$ (`Root.comparison`), amplified by `Valued.amplify` ($x \mapsto x^H$) to prove `Line.nonvanishing`.
4. **Tensor price & price jump** (`ABC/HeightPrice/{Spec,Close}.lean`, `ABC/Cost/Main.lean`, `Effective/Price/RepeatedTarget.lean`): a `ColdPrice K` simultaneously satisfies an adelic price discount (`HeightPrice.Menu`) and a product formula (`Cost.Recovery`), forcing a strict jump $> 1/(2\sigma.\text{mstar})$ at each probe until contradicting a bounded window.

**Exact anatomy of the 4-exponential tower (`ABC/Effective/Statement.lean` & `ParameterChoice.lean`)**:
$$\eta(\delta) = \frac{\delta}{1+2\delta}, \quad s = \operatorname{wittLength}(\eta) = 2^{\lceil 64000/\eta \rceil}, \quad k = \operatorname{digitCount}(\eta) = 2^{s^{50}}, \quad h_0 = \operatorname{heightThreshold}(\eta) = 2^{k^3}, \quad \operatorname{cutoff}(\delta) = 3^{h_0}.$$
Although `EffectiveBound` even supplies a primitive recursive algorithm (`primrec_threshold`, `primrec_winners`, `primrec_optimum`) for the optimal multiplier, `cutoff(2/11)` is astronomically beyond the reach of any finite enumeration—which explains why the reduction `no_odd_perfect_of_effective_abc_and_locks_v4` with `K = cutoff + 1` does not produce a verifiable finite bound $B$, unlike what `BakerExplicitABCStmt` or direct Laurent/Matveev-type bounds would provide.

### 3.2 Still-Unexploited Theorems of `Vojta/Unbounded` (`265` files, already compiled 100% from source)

| File (`external/openai-math/lean/`) | Exact declarations | Precise mathematical content | Potential effect on `OddPerfect` |
| :--- | :--- | :--- | :--- |
| `OAI/NumberTheory/Vojta/Unbounded/LinearForms/JointRadical.lean` & `Bounds.lean` | **`LinearForms.jointRadicalBound`** (`JointRadicalBound`, `jointRad`) | $\forall$ finite $\iota$, $\forall \eta > 0$, $\exists P \in \mathbb{Q}[\iota] \setminus \{0\}$, $\forall u > 0$, $\exists C$, $\forall$ number fields $K$, $\forall z : \iota \to K \setminus \{0,1\}$ with $P(z) \ne 0$: $(1 - \eta)\sum_{i \in \iota} h(z_i) \le \operatorname{mean}(\operatorname{jointRad}(z)) + C\cdot \operatorname{cost}_u(K)$. | **POTENTIAL BREAKTHROUGH ON LOCK C (`ω(d) ≥ 3, e_i = 1`)**: see detailed calculation in §4.2 below! Counts $\operatorname{rad}(d)$ **only once** across $k$ coupled equations. |
| `OAI/NumberTheory/Vojta/Unbounded/LinearForms/UniformBound.lean` & `Bounds.lean` | **`LinearForms.uniformFormsBound`** (`UniformFormsBound`, `factor`, `JetCount.exceptionalDegree`) | Version of the radical Subspace Theorem uniform over every number field $K$ for changes of basis $M_b \in \mathrm{GL}_\alpha(\mathbb{Z})$, with a computable (`Primrec`) degree bound on the exceptional homogeneous polynomial $P \in \mathbb{Q}[\alpha]$. | **Lock B & C over fixed number fields** (e.g., $\mathbb{Q}(\sqrt{-3})$ for `hResB_alpha5` / `hResB_alpha_ge17`), but ineffective in $C$ and nonuniform in $d$ over $\mathbb{Q}(\zeta_d)$ ($\operatorname{cost}_u \asymp \varphi(d)^u \log d$). |
| `OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean` & `ExceptionalLocus.lean` | `minimal_four_term_exception`, `Four.curve_degree_bound`, `Box`, `Smallest`, `Estimate`, `Forced` | For every $c > 1$, exact minimal exceptional locus `exceptional c` = finite (computable!) union of plane curves satisfying `Box c s` ($g=0 \land m \ge c(r-2)$ or $g=1 \land m \ge cr$). Outside this locus, $h(\operatorname{coords} x) \le c\cdot\operatorname{rad}_E(\operatorname{coords} x) + C\cdot\operatorname{cost}_u(E)$ over **every** number field $E$. | Already bridged over $\mathbb{Q}$ for $c = 3 + \varepsilon$ in [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean); **generalizable to fixed quadratic fields** $E = \mathbb{Q}(\sqrt{-3})$ (same Brownawell–Masser argument, since `exceptional_gt_three_imp_subsum` holds over $\overline{\mathbb{Q}}$!) for 4-term sums in $\mathbb{Z}[\omega]$. |
| `OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean` & `FieldTerms.lean` | `sharp_higher_abc`, `cost`, `charge`, `ProjectiveRadical.{tupleHeight,radical}` | For $n \ge 2$, $[F(\operatorname{ratioField} F\ a) : F] \le b$, and $P(a) \ne 0$, $h_{\text{proj}}(a) \le (1+\varepsilon)(\operatorname{rad}(a) + \operatorname{charge}(F, E)) + C\cdot\operatorname{cost}_u(F)$ ($P = 1$ for $n = 2$). | Explains the genuine geometric obstruction for $n \ge 3$: `Four/Necessity/ForcedCurves.lean` (`Four.necessity`) proves the existence of infinite sequences violating the bound on every curve in `Box c`. |

### 3.3 High-Leverage Standalone Building Blocks in `Transcendence` (`Arith`, `PadicLogarithms`, `Shared`)

| Module (`external/openai-math/lean/OAI/NumberTheory/Transcendence/`) | Size & independence | Key declarations (verified) | Direct usefulness for `OddPerfect` |
| :--- | :--- | :--- | :--- |
| **`PadicLogarithms/Log/{Def,Series,Approximation,Basic,Disc,Exp}.lean`** | **6 files, `864` lines — 100% pure Mathlib (`0` OAI imports)** | `Padic.log`, `PadicComplex.log`, `PadicLogarithms.logCorrect`, `PadicComplex.expRadius` ($p^{-1/(p-1)}$), `expRadiusCorrect`, `norm_log` ($\|\log_p x\| = \|x-1\|$), `log_exp`, `exp_log`, `log_eq_zero`, `PadicComplex.exists_power_close` | **PORTING PRIORITY #1** (`< 1` session to `v4.37.0`): missing Mathlib foundation needed to formalize **unconditionally** $p$-adic linear forms in 2 logarithms (Bugeaud–Laurent 1996) for Lock B ($\sigma(p^\alpha)/2 = sv^2$), Nagell–Ljunggren, and $q^{2e+1} - 1 = (q - 1)d_q$. |
| **`Arith/AlgHeight/{Defs,Basic,Int,Operations,Roots,Mv}.lean`** (+ `Arith/Place/*`) | `8` files (`1,937` lines) + `16` `Place` files (`5,022` lines) — independent of the 4 large engines | `projectiveHeight`, `affineHeight`, `height`, `*_map`, `*_eq`, **Liouville** (`Emb.le_abv`, `le_norm_map`), `height_root_le`, `affineHeight_minpoly_le`, `MvSize`, **`mvSize_det`** (size of a polynomial determinant), `norm_aeval_qbar_le`, `intMvSize_clear` | **PRIORITY #2 for an unconditional Diophantine program**: provides precisely the Weil-height and interpolation-determinant API required for Baker / Laurent / Matveev proofs. |
| **`Arith/Gauge/*` & `Arith/Geometry/*`** | `9` + `9` files (`5,994` lines) — standalone on top of `Place` | `IsGauge.exists_auerbach`, `Pivot.entry_le` (Plücker), `MinkowskiLaws.assemblyStep` (**without adelic volume in high dimension**), `GoN.short_basis` (short basis via parity mod 2), `MahlerCompact.assemblyStep`, `TransferLaws.assemblyStep`, `Hermite.dual_small` | Clean foundation for LLL / lattice reduction / effective Siegel's lemma over number fields. |
| **`Arith/Scl.lean`** (7 files) | `4,716` lines — standalone | Tactic **`scl`** (log-linear programming for `exp`/`log`/`rpow`/`atTop`) | **High engineering value** (complementary to `HasLogBound` from `riemann-hypothesis`, heavier to port to `v4.37.0`). |
| **`Shared/FieldDerivation.lean`** | `1` file, `254` lines — **100% pure Mathlib** | `extend_derivation`, `derivation_of_independent`, `isAlgebraic_iff_deriv_zero`, `algebraicIndependent_iff_deriv` | Compact and clean; already used in our [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean) (Wronskian / Mason–Stothers method). |

### 3.4 Targeted Overview of `ExtendedRiemannHypothesis` (`631` files, `78,078` lines)
- `Main.lean` and `FormalConjectures.lean` prove `dedekindZeta_criticalLine`, `riemannHypothesis`, `exists_heckeLFunction`, `exists_artinLFunction`, `GRH.generalized_riemann_hypothesis`, and `ERH.extended_riemann_hypothesis`.
- Classical building blocks identified: `Zeta/RiemannReal.lean` (`riemannZeta_real_ne_zero` via Mellin transform of $\{t\}$), `Zeta/Continuation.lean` (`dedekindZeta_meromorphicContinuation`), `Primes/Gaussian/Spec.lean` (`Primes.Gaussian.Explicit`, Gaussian explicit formula on a finite rectangle), `Primes/Chebotarev.lean` (qualitative).
- The core (`Pressure`, `Activation`, `SpectralBooks`, `Perceptron/Sphere/GaussianPolar.lean`, `Comparison/CriticalLine.lean`) is coupled to the monolithic `TensorHeight`/`ColdPrice` engine (>100k lines) and targets solely a contradiction from an excess of primes arising from an off-line zero: **not transferable** to the pointwise Diophantine equations of `OddPerfect`.

---

## 4. Cross-Matrix: Techniques & Theorems $\times$ `perfect-number` Targets

### 4.1 Overview by Lock in [`AssemblyStatus.lean`](../strategy/Strategy/Proofs/AssemblyStatus.lean)

| `perfect-number` target | Current mathematical obstruction | Relevant source techniques / theorems | Anti-spoof filter (`descartesSpoof`) | Realistic effect |
| :--- | :--- | :--- | :--- | :--- |
| **Lock C: `hResC_omega_ge3_g1_tight` & `hResC_omega_ge3_g_gt1_tight`** ($\alpha = 1, \omega(d) \ge 3$, `T12` walls including `k = 3, e_max = 1`) | Applying *abc* separately to the $k$ equations $q_i^{2e_i+1}-1=(q_i-1)\sigma(q_i^{2e_i})$ counts $\operatorname{rad}(d)$ **$k$ times**; Pell solutions `(3, 181, 313)` satisfy $q_1 q_2 > q_3$ and block single-equation *abc*. | **`Vojta.LinearForms.jointRadicalBound`** (`openai/math`) + `T12` compression | ✅ **Passes** (finiteness of large-height solutions; `descartesSpoof` has $d = 819$, below the finite bound) | **Strong in the fixed-`k` regime & $q_0 < \prod_{i \neq 0} q_i^{2e_i-1}$** (details in §4.2); still need to handle the hypersurface $P = 0$ and the regime $\omega(d) \to \infty$ |
| **Lock B: `hResB_alpha5` & `hResB_alpha_ge17`** ($3 \mid \frac{\alpha+1}{2}$, $p^2 \pm p + 1 = s_i z_i^2$, $s_i > S$) | Coupled quadratic/exponential equations $p^{2k} \pm p^k + 1 = s_i z_i^2$ and $p^{3k} + 1 = 2 s_B y^2$ with large squarefree part ($s_i > S$, $(p^\alpha)^a < s^b$). | **`ImaginaryQuadraticField.lean`** (`riemann-hypothesis`, $\mathbb{Z}[\omega]$) + **`MinimalFourTermException` / `uniformFormsBound` over $K = \mathbb{Q}(\sqrt{-3})$** + **`PadicLogarithms` + `TwistedLattice` (Laurent 1994)** | ✅ **Passes** (unique factorization in $\mathbb{Z}[\omega]$ + exact valuations $v_\ell$) | **Medium to strong**: linear splitting of $\Phi_3, \Phi_6$ in $\mathbb{Z}[\omega]$ and $p$-adic linear forms in 2 logarithms; *does not by itself eliminate the case where all $s_i$ grow like $p^{\text{max}}$* |
| **Lock B: `hResB_not3`** ($9 \le \alpha, 3 \nmid \frac{\alpha+1}{2}, s_A, s_B > S$) & **Lock C: `hResC_alpha_ge5_tight`** | Cyclotomic factors $\Phi_d(p) \mid \sigma(p^\alpha)$ of arbitrary exponent $\alpha$ and $s_A, s_B > S$ with $(p^\alpha)^a < s^b$. | **`GaussValuation.lean`** (`le_ellVal_geom_sum`, $v_\ell(\zeta^j - 1)$) + **`PadicLogarithms/Log`** + **`AlgHeight`** (Bugeaud–Laurent / $p$-adic linear forms in 2 logs) | ✅ **Passes** (actual primality of $p$ and exact multiplicative order mod $\ell^k$) | **Medium**: yields **unconditional** bounds on $\alpha$ when $s$ or $\omega(s)$ is controlled; remains insufficient for a completely generic $s$ with $(p^\alpha)^a < s^b$ |
| **Unconditional workstreams** ($\operatorname{rad}(n) < n^{3/5}$, $\omega(n) \ge 7$, $N > 10^{17}$, Track 3) | Even-exponent case analysis and prime-product bounds / heavy logarithmic inequalities. | **`HasLogBound` / `scale_arith`** (`Magnitudes.lean`), **`IntervalDyadicReal.{Exp,Log,Sqrt}`** (Mathlib `v4.37.0`), `sum_Icc_vonMangoldt_le_six_mul`, `ImaginaryQuadraticField` ($\mathbb{Z}[\omega]$ for cubic Hagis–McDaniel $q_0 \equiv 1 \pmod 3$ of `T5`!) | ✅ **Passes** (`T5` cubic & $\operatorname{rad}(n)$ tested on `descartesSpoof`) | **Immediate gain** for `T5` (`EvenExponentsTight`) and proof speed on `RadicalRegimeTight` / `OmegaSix` |
| **EvenPerfect / Mersenne** (`Silverman`, `2^p - 1`) | Exponential lacunarity of $2^p - 1$. | **`PadicLogarithms/Log`** + `SUnitsAndClassNumber` (`dirichlet_unit_theorem`) | N/A | Useful for $p$-adic properties of $2^p - 1$ (Wieferich), but does not resolve the infinitude of Mersenne primes |

### 4.2 Mathematical Zoom: `JointRadicalBound` Applied to Lock C (`α = 1`, $\omega(d) = k \ge 3$)

Consider an odd perfect number in Lock C with $\alpha = 1$, $d = \sigma(m^2)/p$, $\omega(d) = k \ge 3$, and denote by $q_0, q_1, \dots, q_{k-1}$ the $k$ distinct prime factors of $d$ (with exponents $e_i = v_{q_i}(m) \ge 1$ and $p \mid \sigma(q_0^{2e_0}) = g p$, so $q_0^{2e_0+1} - 1 = g (q_0 - 1) p$). For each $i \in \{0, \dots, k-1\}$, set:
$$z_i := q_i^{2e_i + 1} \in \mathbb{Q} \setminus \{0, 1\}, \qquad z_i - 1 = (q_i - 1)\,\sigma(q_i^{2e_i}).$$
Since every prime divisor of $\sigma(q_i^{2e_i})$ divides $\sigma(m^2) = p d$, **all prime factors of $\prod_{i=0}^{k-1} \sigma(q_i^{2e_i})$ are contained in $\{p, q_0, \dots, q_{k-1}\}$**. Applying **`Vojta.Unbounded.LinearForms.jointRadicalBound`** over $K = \mathbb{Q}$ ($\operatorname{cost}_u(\mathbb{Q}) = 1$):
- **Left-hand side**: $\sum_{i=0}^{k-1} h(z_i) = \sum_{i=0}^{k-1} (2e_i + 1)\log q_i$.
- **Right-hand side (`jointRad z`)**: every prime $r$ at which some $z_i$ or $1 - z_i$ does not have valuation $1$ divides $p \cdot \prod_{i=0}^{k-1} q_i(q_i - 1)$, and is therefore counted **only once**:
  $$\operatorname{mean}(\operatorname{jointRad}(z)) \le \log p + \sum_{i=0}^{k-1} \log\big(q_i(q_i - 1)\big) < 2e_0 \log q_0 + 2 \sum_{i=0}^{k-1} \log q_i.$$
- **Exponent balance** (outside the exceptional hypersurface $P(z_0, \dots, z_{k-1}) = 0$):
  $$(1 - \eta)\sum_{i=0}^{k-1} (2e_i + 1)\log q_i - 2e_0 \log q_0 - 2\sum_{i=0}^{k-1} \log q_i \le C,$$
  that is, separating $i = 0$ and $i \ge 1$:
  $$\sum_{i=1}^{k-1} \big(2e_i - 1 - \eta(2e_i + 1)\big)\log q_i \;-\; \big(1 + \eta(2e_0 + 1)\big)\log q_0 \;\le\; C.$$
- **Direct consequence (`[TRANSFERABLE AVENUE]`)**:
  - Each prime $q_i$ ($i \ge 1$) contributes a **strictly positive** weight $\approx (2e_i - 1) \ge 1$, **including when $e_i = 1$**!
  - As soon as $\prod_{i=1}^{k-1} q_i^{2e_i - 1} \ge q_0^{1 + \delta}$ (which includes **in particular the entire regime $q_0 < q_{\max}$ for $k \ge 3$**, where `T12` Test 3B hit the Pell solutions `(3, 181, 313)`), the inequality **simultaneously bounds all $q_i$ and $p$** outside $P(z) = 0$!
- **Remaining obstacles to address honestly (`[OBSTRUCTION / GAP]`)**:
  1. **Exceptional locus $P(q_0^{2e_0+1}, \dots, q_{k-1}^{2e_{k-1}+1}) = 0$**: requires showing (or restricting to $k = 3$) that such a nonzero polynomial cannot contain an infinite family of powers of distinct primes satisfying the multiplicative constraint $\sigma(q_i^{2e_i}) \mid pd$ (or inducting on dimension over the subvarieties of $P = 0$).
  2. **Regime $q_0 \gg \prod_{i \ge 1} q_i^{2e_i-1}$**: when $q_0$ strongly dominates the other primes, the surplus turns negative again (precisely the regime already partially captured by `IsLockCOmegaThreeCaptured` + `T12` Wall 1 for $e_0 \ge 3$, yet still open for $e_0 \in \{1, 2\}$).
  3. **Ineffectiveness and dependence on $k = \omega(d)$**: $P$ and $C$ depend on $k$, so this avenue closes strata at fixed $\omega(d) = k$, not $\omega(d) \to \infty$.

---

## 5. Prioritized Reuse Roadmap

### Priority P1 — Immediate Quick Wins (100% pure Mathlib `v4.37.0`, < 1 day each)
1. **Micro-library `HasLogBound` + `scale_arith` / `scale_split`** (adapted from `external/riemann-hypothesis/src/New/Reduction/Data/Magnitudes.lean`, ~180 lines pure Mathlib): drastically simplify chains of inequalities on `OddPerfectParams` in upcoming modules (`LockCOmegaGeThreeTight` `T12`, `RadicalRegimeTight`, `AssemblyStatus`), and leverage **`IntervalDyadicReal.{Exp,Log,Sqrt}`** already present in Mathlib `v4.37.0`.
2. **Selective adoption of `Speed.lean` tricks**: document in `docs/LEAN4_GUIDE.md` the Lean `v4.37.0` large-numeral `grind` pitfall over `ℝ`, `attribute [simp ←, simp]`, and `IsVoid` for future heavy modules.
3. **Statement `JointRadicalBoundStmt` in `assumptions/Assumptions/ExternalConjectures.lean` + verified bridge in `external/bridges/CheckHigherABC.lean`** *(zero recompilation of `openai/math`: `LinearForms/Bounds.lean` is already among the `1,075` modules compiled 100% from source!)*: enables rigorous exploration in Lean `v4.37.0` of the §4.2 avenue on Lock C (`k = 3, e_max = 1`) prior to any heavy porting.

### Priority P2 — Targeted Algebraic and $p$-Adic Building Blocks (high unconditional leverage, 1–3 sessions)
4. **Standalone port of `PadicLogarithms/Log/*`** (`864` lines, 0 OAI imports, `v4.34.1 → v4.37.0`) + short pure-Mathlib adaptation of **`GaussValuation.lean`** (`le_ellVal_geom_sum`, $v_\ell(\zeta^j - 1)$): prepares an unconditional formalization of **$p$-adic linear forms in 2 logarithms** (Bugeaud–Laurent) to attack Nagell–Ljunggren, Goormaghtigh, and the cyclotomic equations of Lock B.
5. **Selective port of `ImaginaryQuadraticField.lean`** (case $d = 3$, $\mathbb{Z}[\omega]$): accelerates the **`T5` (`EvenExponentsTight.lean`)** avenue for cubic Hagis–McDaniel ($q_0 \equiv 1 \pmod 3$, $\sigma(q_0^2) = q_0^2 + q_0 + 1 = (q_0 - \omega)(q_0 - \bar{\omega})$) as well as the analysis of `hResB_alpha5` ($p^2 \pm p + 1$).

### Priority P3 — Exploratory Workstreams (only if a mathematical reduction is validated on paper / in Python)
6. **Laurent's (1994) interpolation determinant over $\mathbb{Q}$**: combine the conceptual blueprint of `TwistedLattice.covolume_add_index_nonneg` (`riemann-hypothesis`) with `AlgHeight/{Operations,Mv}.lean` (`mvSize_det`, `le_norm_map` from `openai/math`) and an elementary Siegel lemma over $\mathbb{Z}$ to bound $|a\log p - b\log q|$ without *abc*.
7. **Extension of `CheckHigherABC.lean` to $K = \mathbb{Q}(\sqrt{-3})$**: our lemma `exceptional_gt_three_imp_subsum` already holds over $\overline{\mathbb{Q}}$; only Block 3 (height/radical over $\mathbb{Z}[\omega]$) would need to be duplicated to obtain a 4-term bound directly in $\mathbb{Z}[\omega]$.
8. **Port of the `Arith/Scl.lean` tactic** (`4,716` lines): useful only if `HasLogBound` + `scale_arith` proves insufficient for future modules.

---

## 6. Explicitly Rejected Dead Ends (DO NOT INVEST)

To preserve contributor effort and avoid zero-ROI dead ends:

1. **Automorphic and cohomological machinery of `external/riemann-hypothesis`**: unitary groups $U(p,q)$, discrete series (`Lib/DiscreteSeries`), theta correspondence (`Lib/Weil`, `Lib/SiegelWeil`), Shimura varieties (`Lib/Shimura`), Galois representations (`Lib/GaloisRep`), Kisin modules and crystalline comparison (`Lib/PadicHodge`, `Lib/PadicComparison`, `Lib/Cohomology`). No known conceptual bridge to a pointwise solution of $\sigma(N) = 2N$ (absence of a motive / Frey curve for arbitrary $\omega(N)$).
2. **`GlobalSieve` / `OneSidedPoisson` (`riemann-hypothesis`)**: adelic harmonic sieve for the second moment of Poincaré series, unrelated to classical multiplicative sieves on $q \equiv 1 \pmod d$ (use `Mathlib.NumberTheory.SelbergSieve` directly).
3. **Qualitative `Voronoi`, `Stickelberger`, `Grunwald`, `Chebotarev` (`riemann-hypothesis`)**: coupled to adelic CFT / `TauCeti`, ineffective, or dedicated to bounds on $|\text{Ш}^{\text{odd}}|$.
4. **Attempting to deduce `EffectiveLinnikERHStmt` from `Primes.lean`**: structurally impossible without new analytic theory (1,500–3,000 lines) and pointless while `EffectiveLinnikERHStmt` has **0 consumers** in `strategy/`.
5. **Monolithic engine of `openai/math`**: do not attempt to port `ABC`, `Vojta/Unbounded`, `ERH`, `Pressure`, `Activation`, `SpectralBooks`, `Perceptron`, or `Schanuel/TensorHeight` to Lean `v4.37.0` (coupled dependency cone $> 150{,}000$–$250{,}000$ lines), nor `Transcendence/Eff` (`Partrec` computability irrelevant to `no_odd_perfect`).
6. **Direct `[[require]]` dependency on `external/riemann-hypothesis`** in `perfect-number/lakefile.toml`: would add ~16 GB (`TauCeti` + `grh-lean`) to every contributor's build merely to discharge two hypotheses (`RH`, `GRH`) that close none of the 6 residual locks (`IMP-07`).
