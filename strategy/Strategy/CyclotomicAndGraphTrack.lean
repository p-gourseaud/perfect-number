module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Strategy.CanonicalForm

/-!
# Axe 3 — Factorisation cyclotomique, Bang–Zsigmondy, graphe dirigé `G(N)` et GRH

Pour toute composante primaire `q ^ e ‖ N`, la somme des diviseurs se factorise en polynômes
cyclotomiques :
`σ(q ^ e) = ∏_{d ∣ (e + 1), d > 1} Φ_d(q)`.

Comme `σ(N) = 2 * N`, tout diviseur premier impair `r` de `σ(q ^ e)` doit encore diviser `N`.
Cela induit un **graphe dirigé fermé** `G(N)` sur `N.primeFactors`, fortement contraint par les
diviseurs premiers primitifs (Bang–Zsigmondy) et potentiellement par `GRH` + `Ochem–Rao`.
-/

public section

namespace Strategy

open ArithmeticFunction Assumptions Finset Polynomial
open scoped sigma

/-- Arête du graphe dirigé des facteurs premiers `G(n)` : `q → r` si `q, r ∈ n.primeFactors`
et `r ∣ σ 1 (q ^ n.factorization q)`. -/
@[expose] def primeFactorGraphEdge (n q r : ℕ) : Prop :=
  q ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧ r ∣ σ 1 (q ^ n.factorization q)

/-- **[Niveau 1 — Jalon démontrable]** Factorisation cyclotomique de `σ 1 (q ^ e)` dans `ℤ` :
`σ 1 (q ^ e) = ∏_{d ∣ (e + 1), d > 1} Φ_d(q)`. -/
abbrev GoalCyclotomicSigmaFactorizationStmt : Prop :=
  ∀ (q e : ℕ), Nat.Prime q →
    (σ 1 (q ^ e) : ℤ) =
      ∏ d ∈ (e + 1).divisors.erase 1, (Polynomial.cyclotomic d ℤ).eval (q : ℤ)

class GoalCyclotomicSigmaFactorization : Prop where
  out : GoalCyclotomicSigmaFactorizationStmt

/-- **[Niveau 1 — Jalon démontrable]** Fermeture du graphe dirigé `G(n)` : pour tout nombre
parfait impair `n`, tout facteur premier impair `r` de `σ 1 (q ^ n.factorization q)` appartient
encore à `n.primeFactors` (et définit donc une arête `q → r` dans `G(n)`). -/
abbrev GoalGraphClosureStmt : Prop :=
  ∀ (n q r : ℕ), Odd n → Nat.Perfect n → q ∈ n.primeFactors →
    Nat.Prime r → Odd r → r ∣ σ 1 (q ^ n.factorization q) →
    primeFactorGraphEdge n q r

class GoalGraphClosure : Prop where
  out : GoalGraphClosureStmt

/-- **[Niveau 1 — Jalon démontrable]** Propriété de congruence des diviseurs premiers primitifs
de `Φ_d(q)` (Bang–Zsigmondy) : pour tout premier impair `q` et `d ≥ 3`, il existe un facteur
premier `r ∣ Φ_d(q)` tel que `r ≡ 1 [MOD d]`. -/
abbrev GoalZsigmondyPrimitiveDivisorStmt : Prop :=
  ∀ (q d : ℕ), Nat.Prime q → Odd q → 3 ≤ d →
    ∃ r : ℕ, Nat.Prime r ∧ (r : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ∧ r % d = 1

class GoalZsigmondyPrimitiveDivisor : Prop where
  out : GoalZsigmondyPrimitiveDivisorStmt

/-- **[Niveau 2 — Piste GRH + cyclotomique]**
Sous `GRH` et les bornes `Ochem–Rao` / `Nielsen (ω ≥ 10)`, tout nombre parfait impair ne peut
avoir tous ses exposants pairs bornés par une constante fixée sans violer la fermeture du graphe
`G(n)` (généralisation de la famille de résultats de type Ochem–Zelinsky 2026). -/
abbrev GoalGRHBoundedEvenExponentsImpossibleStmt (E : ℕ) : Prop :=
  GeneralizedRiemannHypothesisStmt →
  OchemRaoLowerBoundStmt →
  NielsenOmegaGeTenStmt →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ E) → False

class GoalGRHBoundedEvenExponentsImpossible (E : ℕ) : Prop where
  out : GoalGRHBoundedEvenExponentsImpossibleStmt E

end Strategy
