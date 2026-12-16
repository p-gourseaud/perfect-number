module

public import Assumptions.OddPerfect
public import Strategy.CanonicalForm

/-!
# Axe 2 — Conjecture de Dris (`p ^ α < m` vs `m < p ^ α`) et structure de l'indice `d = s * u ^ 2`

Cet axe exploite la comparaison de taille entre la composante d'Euler `p ^ α` et la racine `m = s * u * v` :
- **Borne connue de Dris** : `p ^ α < (2 / 3) * m ^ 2`.
- **Dichotomie stricte** : `p ^ α < m` (conjecture de Dris) ou `m < p ^ α`.
- Lorsque `m < p ^ α`, l'indice `d = σ(m ^ 2) / p ^ α = s * u ^ 2` vérifie `d < 2 * m`,
  c'est-à-dire `u < 2 * v`, ce qui couple fortement `u`, `v` et `s`.
-/

public section

namespace Strategy

open Assumptions

/-- **[Niveau 1 — Jalon démontrable]** Inégalité connue de Dris :
`3 * p ^ α < 2 * m ^ 2` pour tout nombre parfait impair `n = p ^ α * m ^ 2`. -/
abbrev GoalDrisTwoThirdsBoundStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    3 * P.p ^ P.α < 2 * P.m ^ 2

class GoalDrisTwoThirdsBound : Prop where
  out : GoalDrisTwoThirdsBoundStmt

/-- **[Niveau 1 — Jalon démontrable]** Si `m < p ^ α`, alors l'indice `d = s * u ^ 2` vérifie
`d < 2 * m`, ce qui entraîne `u < 2 * v`. -/
abbrev GoalLargeEulerPowerForcesSmallUStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    P.m < P.p ^ P.α → P.u < 2 * P.v

class GoalLargeEulerPowerForcesSmallU : Prop where
  out : GoalLargeEulerPowerForcesSmallUStmt

/-- **[Niveau 1 — Jalon démontrable sous `AssumeAcquaahKonyaginUpperBound`]**
Si le premier d'Euler `p` est le plus grand facteur premier `P₁(n)`, alors `p ^ 3 < 3 * n`,
ce qui relie la taille de `p` à `m ^ 2`. -/
abbrev GoalEulerPrimeCubeBoundStmt : Prop :=
  AcquaahKonyaginUpperBoundStmt →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p = nthLargestPrimeFactor n 1 → P.p ^ 3 < 3 * n

class GoalEulerPrimeCubeBound : Prop where
  out : GoalEulerPrimeCubeBoundStmt

/-- **[Niveau 2 — Conjecture de Dris]** Aucun nombre parfait impair ne vérifie `m < p ^ α`
(équivalent à la conjecture de Dris `p ^ α < m`). -/
abbrev GoalNoOddPerfectLargeEulerPowerStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.m < P.p ^ P.α → False

class GoalNoOddPerfectLargeEulerPower : Prop where
  out : GoalNoOddPerfectLargeEulerPowerStmt

/-- **[Niveau 2 — Verrou C]** Aucun nombre parfait impair ne vérifie `p ^ α < m`. -/
abbrev GoalNoOddPerfectSmallEulerPowerStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.p ^ P.α < P.m → False

class GoalNoOddPerfectSmallEulerPower : Prop where
  out : GoalNoOddPerfectSmallEulerPowerStmt

end Strategy
