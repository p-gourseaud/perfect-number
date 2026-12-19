module

public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm

/-!
# Track 1 — Euler Exponent (`α = 1` vs `α ≥ 5`), Nagell–Ljunggren and Effective *abc*

Since `α ≡ 1 [MOD 4]`, every odd perfect number falls into one of two regimes:
- **Regime `α ≥ 5`**: on the *abc* triple `1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)`,
  the radical is bounded above by `2 * p * (p - 1) * s * v ≈ p ^ 2 * √(2 * s * p ^ α)`.
  Since `α + 1 > 2 + α / 2` whenever `α ≥ 5`, the effective *abc* conjecture forces an
  **explicit lower bound on `s`** in terms of `p ^ α`, ruling out the small-`s` regime
  (and in particular `s = 1`, the Nagell–Ljunggren equation `σ(p ^ α) = 2 * v ^ 2`).
- **Regime `α = 1`**: `p + 1 = 2 * s * v ^ 2`. This regime contains Descartes's *spoof*
  (`22021 + 1 = 2 * 91 * 11 ^ 2`) and constitutes the main open lock on the Euler exponent.
-/

public section

namespace Strategy

open Assumptions

/-- **[Level 1 — Provable milestone]** No odd perfect number simultaneously has `α ≥ 5`
and `s = 1` (the case of the Nagell–Ljunggren equation `σ(p ^ α) = 2 * v ^ 2`). -/
abbrev GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt : Prop :=
  ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α → P.s ≠ 1

class GoalNoOddPerfectAlphaGeFiveSquarefreeOne : Prop where
  out : GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt

/-- **[Level 1 — Provable milestone under `AssumeEffectiveABC K`]**
Applying the effective *abc* conjecture to the triple `1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)`
bounds `p ^ (α + 1)` by `K(ε) * (2 * p * (p - 1) * s * v) ^ (1 + ε)`. -/
abbrev GoalABCBoundOnEulerEquationStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ) (P : OddPerfectParams n) (ε : ℝ), 0 < ε →
      ((P.p ^ (P.α + 1) : ℕ) : ℝ) <
        K ε * (((2 * P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ)) ^ (1 + ε)

class GoalABCBoundOnEulerEquation (K : ℝ → ℝ) : Prop where
  out : GoalABCBoundOnEulerEquationStmt K

/-- **[Level 1 — Provable milestone under `AssumeEffectiveABC K`]**
For `α ≥ 5` and `ε = 1 / 6` (so that `(1 + ε) * (α / 2 + 2) < α + 1`),
effective *abc* forces a lower bound on `s` in terms of `p` and `α`, ruling out the
`α ≥ 5` regime with small `s`. -/
abbrev GoalABCLowerBoundOnSForAlphaGeFiveStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α →
      ((P.p ^ (P.α + 1) : ℕ) : ℝ) <
        K (1 / 6) * (((2 * P.p ^ 2 * P.s * P.v : ℕ) : ℝ)) ^ ((7 : ℝ) / 6)

class GoalABCLowerBoundOnSForAlphaGeFive (K : ℝ → ℝ) : Prop where
  out : GoalABCLowerBoundOnSForAlphaGeFiveStmt K

/-- **[Level 2 — Lock B]** There exists no odd perfect number with `α ≥ 5`. -/
abbrev GoalNoOddPerfectAlphaGeFiveStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 5 ≤ P.α → False

class GoalNoOddPerfectAlphaGeFive : Prop where
  out : GoalNoOddPerfectAlphaGeFiveStmt

/-- **[Level 2 — Lock A]** There exists no odd perfect number with `α = 1`.
(Critical case containing Descartes's *spoof*.) -/
abbrev GoalNoOddPerfectAlphaOneStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 → False

class GoalNoOddPerfectAlphaOne : Prop where
  out : GoalNoOddPerfectAlphaOneStmt

end Strategy
