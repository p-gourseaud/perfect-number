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

end Assumptions
