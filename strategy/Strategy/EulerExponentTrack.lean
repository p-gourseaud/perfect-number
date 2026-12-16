module

public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm

/-!
# Axe 1 — Exposant d'Euler (`α = 1` vs `α ≥ 5`), Nagell–Ljunggren et *abc* effectif

Comme `α ≡ 1 [MOD 4]`, tout nombre parfait impair tombe dans l'un de deux régimes :
- **Régime `α ≥ 5`** : sur le triplet *abc* `1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)`,
  le radical est majoré par `2 * p * (p - 1) * s * v ≈ p ^ 2 * √(2 * s * p ^ α)`.
  Comme `α + 1 > 2 + α / 2` dès que `α ≥ 5`, la conjecture *abc* effective impose une
  **minoration explicite de `s`** en fonction de `p ^ α`, éliminant le régime `s` petit
  (et notamment `s = 1`, équation de Nagell–Ljunggren `σ(p ^ α) = 2 * v ^ 2`).
- **Régime `α = 1`** : `p + 1 = 2 * s * v ^ 2`. Ce régime contient le *spoof* de Descartes
  (`22021 + 1 = 2 * 91 * 11 ^ 2`) et constitue le principal verrou ouvert sur l'exposant d'Euler.
-/

public section

namespace Strategy

open Assumptions

/-- **[Niveau 1 — Jalon démontrable]** Aucun nombre parfait impair n'a simultanément `α ≥ 5`
et `s = 1` (cas de l'équation de Nagell–Ljunggren `σ(p ^ α) = 2 * v ^ 2`). -/
abbrev GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt : Prop :=
  ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α → P.s ≠ 1

class GoalNoOddPerfectAlphaGeFiveSquarefreeOne : Prop where
  out : GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt

/-- **[Niveau 1 — Jalon démontrable sous `AssumeEffectiveABC K`]**
L'application de la conjecture *abc* effective au triplet `1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)`
borne `p ^ (α + 1)` par `K(ε) * (2 * p * (p - 1) * s * v) ^ (1 + ε)`. -/
abbrev GoalABCBoundOnEulerEquationStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ) (P : OddPerfectParams n) (ε : ℝ), 0 < ε →
      ((P.p ^ (P.α + 1) : ℕ) : ℝ) <
        K ε * (((2 * P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ)) ^ (1 + ε)

class GoalABCBoundOnEulerEquation (K : ℝ → ℝ) : Prop where
  out : GoalABCBoundOnEulerEquationStmt K

/-- **[Niveau 1 — Jalon démontrable sous `AssumeEffectiveABC K`]**
Pour `α ≥ 5` et `ε = 1 / 6` (de sorte que `(1 + ε) * (α / 2 + 2) < α + 1`),
*abc* effectif force une minoration de `s` en fonction de `p` et `α`, écartant le régime
`α ≥ 5` à `s` petit. -/
abbrev GoalABCLowerBoundOnSForAlphaGeFiveStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α →
      ((P.p ^ (P.α + 1) : ℕ) : ℝ) <
        K (1 / 6) * (((2 * P.p ^ 2 * P.s * P.v : ℕ) : ℝ)) ^ ((7 : ℝ) / 6)

class GoalABCLowerBoundOnSForAlphaGeFive (K : ℝ → ℝ) : Prop where
  out : GoalABCLowerBoundOnSForAlphaGeFiveStmt K

/-- **[Niveau 2 — Verrou B]** Il n'existe aucun nombre parfait impair avec `α ≥ 5`. -/
abbrev GoalNoOddPerfectAlphaGeFiveStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 5 ≤ P.α → False

class GoalNoOddPerfectAlphaGeFive : Prop where
  out : GoalNoOddPerfectAlphaGeFiveStmt

/-- **[Niveau 2 — Verrou A]** Il n'existe aucun nombre parfait impair avec `α = 1`.
(Cas critique qui contient le *spoof* de Descartes.) -/
abbrev GoalNoOddPerfectAlphaOneStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 → False

class GoalNoOddPerfectAlphaOne : Prop where
  out : GoalNoOddPerfectAlphaOneStmt

end Strategy
