module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Assumptions.Helpers

/-!
# Major External Assumptions (the *abc* Conjecture, RH, and GRH)

Lean 4 formalization of the major conjectures that were the subject of AI + Lean 4 formalizations
in November–December 2026 (`literature/2026_Alpoge-Anthropic_Riemann-Hypothesis-GRH-Lean4.md`
and `literature/2026_OpenAI_abc-Conjecture-ERH-Lean4.md`).

> **Warning:** These statements are exposed as propositions/typeclasses (`Assume...`) so as
> to avoid any global `axiom` until full human review is complete.
-/

public section

namespace Assumptions

/-- **The *abc* conjecture (standard form over `ℕ`)**:
for every `ε > 0`, there exists `K > 0` such that for all `a, b, c > 0` with `a + b = c` and
`gcd(a, b) = 1`, we have `c < K * rad(a * b * c) ^ (1 + ε)`.
Cf. `literature/2026_OpenAI_abc-Conjecture-ERH-Lean4.md`. -/
abbrev ABCConjectureStmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε)

class AssumeABCConjecture : Prop where
  out : ABCConjectureStmt

/-- **Effective *abc* conjecture**: version equipped with an explicit constant function `K(ε)`.
Cf. `literature/2026_OpenAI_abc-Conjecture-ERH-Lean4.md`. -/
abbrev EffectiveABCConjectureStmt (K : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < K ε ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K ε * (radical (a * b * c) : ℝ) ^ (1 + ε)

class AssumeEffectiveABC (K : ℝ → ℝ) : Prop where
  out : EffectiveABCConjectureStmt K

/-- **Riemann Hypothesis (RH)** — Directly reuses the official Mathlib definition
(`RiemannHypothesis` in `Mathlib.NumberTheory.LSeries.RiemannZeta`).
Cf. `literature/2026_Alpoge-Anthropic_Riemann-Hypothesis-GRH-Lean4.md`. -/
abbrev RiemannHypothesisStmt : Prop :=
  RiemannHypothesis

class AssumeRiemannHypothesis : Prop where
  out : RiemannHypothesisStmt

/-- **Generalized Riemann Hypothesis (GRH)** for Dirichlet `L`-functions:
every nontrivial zero `s` in the critical strip `0 < Re(s) < 1` satisfies `Re(s) = 1 / 2`.
Cf. `literature/2026_Alpoge-Anthropic_Riemann-Hypothesis-GRH-Lean4.md`. -/
abbrev GeneralizedRiemannHypothesisStmt : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

class AssumeGeneralizedRiemannHypothesis : Prop where
  out : GeneralizedRiemannHypothesisStmt

/-- **Baker's explicit *abc* conjecture (1998 / 2004)**:
there exists an absolute constant `C > 0` such that for every `ε > 0` and every coprime triple
`a + b = c` (`a, b > 0`),
`c < C * ε ^ (-(ω(a * b * c) : ℤ)) * rad(a * b * c) ^ (1 + ε)`.
Useful for exploiting the explicit dependence on `ε` and `ω` in multi-component coupling
(cf. `literature/2026_OpenAI_abc-Conjecture-ERH-Lean4.md`, human semantic audit in progress). -/
abbrev BakerExplicitABCStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)

class AssumeBakerExplicitABC : Prop where
  out : BakerExplicitABCStmt

/-- **Multi-term *abc* conjecture (`NTermABC` / Browkin–Brzeziński / `SharpHigherABC`)**:
for every `k ≥ 3` and every `ε > 0`, there exists `K k ε > 0` such that for every list `L : List ℤ`
of length `k` with no zero entries, globally coprime, summing to zero, and with no
nonempty proper sublist summing to zero, every term satisfies
`|x| < K k ε * rad(∏ |y|) ^ (2 * k - 5 + ε)` (recovers standard *abc* for `k = 3`).
Cf. `literature/2026_OpenAI_abc-Conjecture-ERH-Lean4.md` (Family 383, human semantic audit in progress). -/
abbrev NTermABCConjectureStmt (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ε : ℝ, 0 < ε → 0 < K k ε ∧
    ∀ L : List ℤ, L.length = k → (∀ x ∈ L, x ≠ 0) →
      L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 →
      L.sum = 0 →
      (∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0) →
      ∀ x ∈ L, (x.natAbs : ℝ) <
        K k ε * (radical (L.map Int.natAbs).prod : ℝ) ^ (2 * (k : ℝ) - 5 + ε)

class AssumeNTermABC (K : ℕ → ℝ → ℝ) : Prop where
  out : NTermABCConjectureStmt K

/-- **`4`-term *abc* conjecture (`FourTermABC`, exact specialization `k = 4`, exponent `3 + ε`)**:
for every `ε > 0`, there exists `K4 ε > 0` such that for every list `L : List ℤ` of length `4`
with no zero entries, globally coprime, summing to zero, and with no nonempty proper sublist
summing to zero, every term satisfies `|x| < K4 ε * rad(∏ |y|) ^ (3 + ε)`.
Matches **definitionally** `ExternalBridge.HigherABC.PerfectNumber_FourTermABCStmt`,
proved from `openai/math` (`MinimalFourTermException` + Brownawell–Masser theorem) in
`external/bridges/CheckHigherABC.lean`. -/
abbrev FourTermABCConjectureStmt (K4 : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < K4 ε ∧
    ∀ L : List ℤ, L.length = 4 → (∀ x ∈ L, x ≠ 0) →
      L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 →
      L.sum = 0 →
      (∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0) →
      ∀ x ∈ L, (x.natAbs : ℝ) <
        K4 ε * (radical (L.map Int.natAbs).prod : ℝ) ^ (3 + ε)

class AssumeFourTermABC (K4 : ℝ → ℝ) : Prop where
  out : FourTermABCConjectureStmt K4

/-- **Joint radical bound (`JointRadicalBound` over `ℚ`, `openai/math` Family 383)**:
for every `k : ℕ` and every `η > 0`, there exist a nonzero polynomial `P ∈ ℚ[X₀,…,X_{k-1}]` and a
constant `C > 0` such that for every `k`-tuple of positive primitive triples `a i + b i = c i`
(`Nat.Coprime (a i) (b i)`) off the hypersurface `P(a₀/c₀,…,a_{k-1}/c_{k-1}) = 0`, we have
`(∏ i, (c i : ℝ)) ^ (1 - η) ≤ C * rad(∏ i, a i * b i * c i)` (each prime factor shared
among the `k` equations is counted only once).
Exact rational specialization of `OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound`
(verified in `external/bridges/CheckHigherABC.lean`). -/
abbrev JointRadicalBoundStmt : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η →
    ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ (a b c : Fin k → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
        (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
          C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ)

class AssumeJointRadicalBound : Prop where
  out : JointRadicalBoundStmt

/-- `NTermABCConjectureStmt K` specialized to `k = 4` yields `FourTermABCConjectureStmt (K 4)`. -/
theorem fourTermABC_of_nTermABC (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K) :
    FourTermABCConjectureStmt (K 4) := by
  intro ε hε
  obtain ⟨hK_pos, h4⟩ := hNT 4 (by omega) ε hε
  refine ⟨hK_pos, fun L hlen hne hgcd hsum hsub x hx ↦ ?_⟩
  have hbound := h4 L hlen hne hgcd hsum hsub x hx
  have hexp : 2 * ((4 : ℕ) : ℝ) - 5 + ε = 3 + ε := by norm_num
  rwa [hexp] at hbound

/-- **Effective Linnik–Bach–Lagarias–Odlyzko bound under ERH / GRH**:
there exists `C > 0` such that for every modulus `q ≥ 2` and every `a` coprime to `q`, the least
prime `p ≡ a [MOD q]` satisfies `p ≤ C * (φ(q) * log q) ^ 2`.
Operational formulation in `ℕ` / `ℝ` avoiding the analytic continuation gap of
`NumberField.dedekindZeta` in Mathlib `v4.37.0` (`dedekindZeta K s = 0` for `Re(s) ≤ 1`).
Cf. `literature/2026_OpenAI_abc-Conjecture-ERH-Lean4.md` (Family 384, human semantic audit in progress). -/
abbrev EffectiveLinnikERHStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ q a : ℕ, 2 ≤ q → Nat.Coprime a q →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧
        (p : ℝ) ≤ C * ((q.totient : ℝ) * Real.log (q : ℝ)) ^ 2

class AssumeEffectiveLinnikERH : Prop where
  out : EffectiveLinnikERHStmt

/-- **Minimal 4-Term Exception (`openai/math` Family 383, `MinimalFourTermException`)**:
for every `c > 1`, there exist a nonzero projective-plane exceptional polynomial `P ∈ ℚ[X₀, X₁]`
(representing the finite computable union of low-genus curves in `Box c`) and a constant `C > 0`
such that for every primitive 4-term sum `x₀ + x₁ + x₂ + x₃ = 0` of nonzero integers with no
nonempty proper subsum equal to `0` and lying outside the curve locus
`P(x₁ / x₀, x₂ / x₀) = 0`, we have `|x_i| ≤ C * rad(|x₀ * x₁ * x₂ * x₃|) ^ c`.
Directly corresponds to `OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception`
(compiled 100% from source in `external/openai-math` Wave 2, audited in `CheckHigherABC.lean`). -/
abbrev MinimalFourTermExceptionStmt : Prop :=
  ∀ c : ℝ, 1 < c →
    ∃ (P : MvPolynomial (Fin 2) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ x₀ x₁ x₂ x₃ : ℤ, x₀ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
        Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 →
        x₀ + x₁ + x₂ + x₃ = 0 →
        x₀ + x₁ ≠ 0 → x₀ + x₂ ≠ 0 → x₀ + x₃ ≠ 0 →
        MvPolynomial.aeval (fun i : Fin 2 ↦
          if i = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) P ≠ 0 →
        (max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) : ℝ) ≤
          C * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c

class AssumeMinimalFourTermException : Prop where
  out : MinimalFourTermExceptionStmt

/-- **Truncated Vojta Conjecture on Blown-Up Hirzebruch Surfaces `(𝔽̃_{2e}, D̃_red)`** (Vojta 1998)
specialized to the cyclotomic geometric-sum polynomials `F_e(x) = ∑_{j=0}^{2e} x^j`
(`d = 2e ≥ 4`, `F_e(0) = 1`, `F_e + 1` separable in `ℚ[X]` proved unconditionally in
`LockCOmegaThreeZeroPolyClosure.sigma_add_const_isCoprime_derivative`):
for every `e ≥ 2` and every `ε > 0`, there exists `C > 0` such that for all `x ≥ 2` and `g ≥ 1`
with `g ∣ F_e(x)`, we have `x ^ (2e - 1 - ε) ≤ C * rad(g) * rad(F_e(x) / g + 1)`.
Purely Diophantine / algebraic-geometric statement (zero OPN predicates, strictly anti-`IMP-12`),
matching *abc* at `g = F_e(x)` and Granville/1D-Vojta at `g = 1`. -/
abbrev TruncatedVojtaSigmaSurfaceStmt : Prop :=
  ∀ (e : ℕ), 2 ≤ e → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ x g : ℕ, 2 ≤ x → 1 ≤ g → g ∣ (∑ j ∈ Finset.range (2 * e + 1), x ^ j) →
        (x : ℝ) ^ ((2 * e : ℝ) - 1 - ε) ≤
          C * (radical g : ℝ) *
            (radical ((∑ j ∈ Finset.range (2 * e + 1), x ^ j) / g + 1) : ℝ)

class AssumeTruncatedVojtaSigmaSurface : Prop where
  out : TruncatedVojtaSigmaSurfaceStmt

/-- **Uniform Mordell–Lang Bound for Quadratic-Twist Hyperelliptic Curves**
(Dimitrov–Gao–Habegger 2021, *Annals of Math.* 194, & Kühne 2021, *arXiv:2101.10486*):
for every fixed genus `g = e - 1 ≥ 2` (`e ≥ 3`), there exists a constant `c(e) ≥ 2` depending only
on `e` such that for every squarefree integer `d ≥ 1`, the number of positive integer solutions
`(x, y)` to `d * y ^ 2 = ∑_{j=0}^{2e} x ^ j` is bounded by `c(e) ^ (1 + 2 * (e - 1) * (3 + ω(2e+1) + ω(d)))`
(combining DGH–Kühne `#C(ℚ) ≤ c(g)^{1 + rk J(C)(ℚ)}` with standard hyperelliptic 2-descent
`rk J(C_{e,d})(ℚ) ≤ 2g (3 + ω(2e+1) + ω(d))`). -/
abbrev UniformMordellHyperellipticTwistStmt : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    ∃ c : ℕ, 2 ≤ c ∧
      ∀ d : ℕ, 1 ≤ d → Squarefree d →
        ∃ S : Finset ℕ,
          (∀ x : ℕ, 1 ≤ x →
            (∃ y : ℕ, d * y ^ 2 = ∑ j ∈ Finset.range (2 * e + 1), x ^ j) → x ∈ S) ∧
          S.card ≤ c ^ (1 + 2 * (e - 1) * (3 + omega (2 * e + 1) + omega d))

class AssumeUniformMordellHyperellipticTwist : Prop where
  out : UniformMordellHyperellipticTwistStmt

/-- **Explicit GRH Littlewood Upper Bound on Imaginary Quadratic Class Numbers**
(Littlewood 1928; Lamzouri–Li–Soundararajan 2015, *Math. Comp.* 84):
under GRH for quadratic Dirichlet characters `χ_D`, there exists an absolute constant `C > 0`
such that for every squarefree `d ≥ 3`, the class number `h(-d)` satisfies
`h(-d) ≤ C * √d * log (log (4 * d + 16))` (improving Minkowski's `√d * log d` by `log d / log log d`). -/
abbrev ExplicitGRHLittlewoodClassNumberStmt (hClass : ∀ d : ℕ, 0 < d → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (hd : 0 < d), 3 ≤ d → Squarefree d →
      (hClass d hd : ℝ) ≤ C * Real.sqrt (d : ℝ) * Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ))

class AssumeExplicitGRHLittlewoodClassNumber (hClass : ∀ d : ℕ, 0 < d → ℕ) : Prop where
  out : ExplicitGRHLittlewoodClassNumberStmt hClass

end Assumptions
