module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Assumptions.OddPerfect

/-!
# Canonical Parametrization `(p, α, s, u, v)` of an Odd Perfect Number

Shared foundation for the four attack tracks on `OddPerfect`.

From Euler's theorem (`N = p ^ α * m ^ 2`, `p ≡ α ≡ 1 [MOD 4]`, `gcd(p, m) = 1`),
the fundamental integer `d = gcd(m ^ 2, σ(m ^ 2)) = σ(m ^ 2) / p ^ α` satisfies
`m ^ 2 = d * (σ(p ^ α) / 2)`. Thus `d` and `σ(p ^ α) / 2` share the exact same
squarefree part `s`, yielding the canonical parametrization:
- `d = s * u ^ 2`
- `σ(p ^ α) = 2 * s * v ^ 2`
- `m = s * u * v`
- `σ(m ^ 2) = p ^ α * s * u ^ 2`
and exposing the exact *abc* triple `1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)`.
-/

public section

namespace Strategy

open ArithmeticFunction
open scoped sigma

/-- Canonical parametrization `(p, α, s, u, v)` of a hypothetical odd perfect number `n`. -/
structure OddPerfectParams (n : ℕ) where
  /-- Euler prime (unique prime factor with odd exponent). -/
  p : ℕ
  /-- Euler exponent (`α ≡ 1 [MOD 4]`). -/
  α : ℕ
  /-- Common squarefree part of `d = gcd(m ^ 2, σ(m ^ 2))` and `σ(p ^ α) / 2`. -/
  s : ℕ
  /-- Square root of the square part of `d = s * u ^ 2`. -/
  u : ℕ
  /-- Square root of the square part of `σ(p ^ α) / 2 = s * v ^ 2`. -/
  v : ℕ
  hp_prime : Nat.Prime p
  hs_squarefree : Squarefree s
  hs_pos : 0 < s
  hu_pos : 0 < u
  hv_pos : 0 < v
  hcop : Nat.Coprime p (s * u * v)
  hp4 : p % 4 = 1
  hα4 : α % 4 = 1
  hn_eq : n = p ^ α * (s * u * v) ^ 2
  hsigma_p : σ 1 (p ^ α) = 2 * s * v ^ 2
  hsigma_m : σ 1 ((s * u * v) ^ 2) = p ^ α * s * u ^ 2
  hgcd_eq : Nat.gcd ((s * u * v) ^ 2) (σ 1 ((s * u * v) ^ 2)) = s * u ^ 2

/-- Square-root part `m = s * u * v` of the even-exponent component `m ^ 2`. -/
abbrev OddPerfectParams.m {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  P.s * P.u * P.v

/-- Fundamental index `d = gcd(m ^ 2, σ(m ^ 2)) = s * u ^ 2 = σ(m ^ 2) / p ^ α`. -/
abbrev OddPerfectParams.index {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  P.s * P.u ^ 2

/-- **[Level 1 — Provable milestone]** Every odd perfect number admits a canonical
parametrization `OddPerfectParams n`. (Follows directly from `Assumptions.Proofs.euler_odd_perfect`
and the squarefree-part decomposition.) -/
abbrev GoalCanonicalDecompositionStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → Nonempty (OddPerfectParams n)

class GoalCanonicalDecomposition : Prop where
  out : GoalCanonicalDecompositionStmt

/-- **[Level 1 — Provable milestone]** Exact Diophantine identity (*abc* triple) on the
Euler component: `1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)` with trivial coprimality. -/
abbrev GoalEulerABCEquationStmt : Prop :=
  ∀ (n : ℕ) (P : OddPerfectParams n),
    1 + 2 * (P.p - 1) * P.s * P.v ^ 2 = P.p ^ (P.α + 1) ∧
    Nat.Coprime 1 (2 * (P.p - 1) * P.s * P.v ^ 2)

class GoalEulerABCEquation : Prop where
  out : GoalEulerABCEquationStmt

/-- **[Level 1 — Provable milestone]** For every canonical parametrization, `p ^ α ≠ m`
(since `gcd(p, m) = 1` and `m > 1`), which justifies Dris's strict dichotomy
`p ^ α < m ∨ m < p ^ α`. -/
abbrev GoalEulerPowerNeSquareRootStmt : Prop :=
  ∀ (n : ℕ) (P : OddPerfectParams n), P.p ^ P.α ≠ P.m

class GoalEulerPowerNeSquareRoot : Prop where
  out : GoalEulerPowerNeSquareRootStmt

end Strategy
