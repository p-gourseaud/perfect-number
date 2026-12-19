module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Strategy.CanonicalForm

/-!
# Track 3 — Cyclotomic Factorization, Bang–Zsigmondy, Directed Graph `G(N)` and GRH

For every prime-power component `q ^ e ‖ N`, the sum of divisors factors into cyclotomic
polynomials:
`σ(q ^ e) = ∏_{d ∣ (e + 1), d > 1} Φ_d(q)`.

Since `σ(N) = 2 * N`, every odd prime divisor `r` of `σ(q ^ e)` must also divide `N`.
This induces a **closed directed graph** `G(N)` on `N.primeFactors`, strongly constrained by
primitive prime divisors (Bang–Zsigmondy) and potentially by `GRH` + `Ochem–Rao`.
-/

public section

namespace Strategy

open ArithmeticFunction Assumptions Finset Polynomial
open scoped sigma

/-- Edge of the directed prime-factor graph `G(n)`: `q → r` if `q, r ∈ n.primeFactors`
and `r ∣ σ 1 (q ^ n.factorization q)`. -/
@[expose] def primeFactorGraphEdge (n q r : ℕ) : Prop :=
  q ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧ r ∣ σ 1 (q ^ n.factorization q)

/-- **[Level 1 — Provable milestone]** Cyclotomic factorization of `σ 1 (q ^ e)` in `ℤ`:
`σ 1 (q ^ e) = ∏_{d ∣ (e + 1), d > 1} Φ_d(q)`. -/
abbrev GoalCyclotomicSigmaFactorizationStmt : Prop :=
  ∀ (q e : ℕ), Nat.Prime q →
    (σ 1 (q ^ e) : ℤ) =
      ∏ d ∈ (e + 1).divisors.erase 1, (Polynomial.cyclotomic d ℤ).eval (q : ℤ)

class GoalCyclotomicSigmaFactorization : Prop where
  out : GoalCyclotomicSigmaFactorizationStmt

/-- **[Level 1 — Provable milestone]** Closure of the directed graph `G(n)`: for every odd
perfect number `n`, every odd prime factor `r` of `σ 1 (q ^ n.factorization q)` also belongs
to `n.primeFactors` (and therefore defines an edge `q → r` in `G(n)`). -/
abbrev GoalGraphClosureStmt : Prop :=
  ∀ (n q r : ℕ), Odd n → Nat.Perfect n → q ∈ n.primeFactors →
    Nat.Prime r → Odd r → r ∣ σ 1 (q ^ n.factorization q) →
    primeFactorGraphEdge n q r

class GoalGraphClosure : Prop where
  out : GoalGraphClosureStmt

/-- **[Level 1 — Provable milestone]** Congruence property of primitive prime divisors
of `Φ_d(q)` (Bang–Zsigmondy): for every odd prime `q` and `d ≥ 3`, there exists a prime
factor `r ∣ Φ_d(q)` such that `r ≡ 1 [MOD d]`. -/
abbrev GoalZsigmondyPrimitiveDivisorStmt : Prop :=
  ∀ (q d : ℕ), Nat.Prime q → Odd q → 3 ≤ d →
    ∃ r : ℕ, Nat.Prime r ∧ (r : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ∧ r % d = 1

class GoalZsigmondyPrimitiveDivisor : Prop where
  out : GoalZsigmondyPrimitiveDivisorStmt

/-- **[Level 2 — GRH + cyclotomic track]**
Under `GRH` and the `Ochem–Rao` / `Nielsen (ω ≥ 10)` bounds, no odd perfect number can
have all its even exponents bounded by a fixed constant without violating the closure of the
graph `G(n)` (generalizing the family of Ochem–Zelinsky 2026 type results). -/
abbrev GoalGRHBoundedEvenExponentsImpossibleStmt (E : ℕ) : Prop :=
  GeneralizedRiemannHypothesisStmt →
  OchemRaoLowerBoundStmt →
  NielsenOmegaGeTenStmt →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ E) → False

class GoalGRHBoundedEvenExponentsImpossible (E : ℕ) : Prop where
  out : GoalGRHBoundedEvenExponentsImpossibleStmt E

end Strategy
