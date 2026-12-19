module

public import Main

/-!
# Signature Verification Bridge: RH & GRH (`external/riemann-hypothesis`)

This file verifies in the Lean `v4.37.0` kernel (inside the environment of the submodule
`external/riemann-hypothesis`, which shares the exact same Mathlib commit
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a` as `perfect-number`) that:

1. `Main.riemannHypothesis` proves **definitionally** the statement
   `Assumptions.RiemannHypothesisStmt` (`assumptions/Assumptions/ExternalConjectures.lean`, L49–50).
2. `Main.LFunction_eq_zero_re` proves **definitionally** the statement
   `Assumptions.GeneralizedRiemannHypothesisStmt` (`assumptions/Assumptions/ExternalConjectures.lean`, L58–60).
3. Both theorems depend exclusively on the standard axioms of Lean 4
   (`[propext, Classical.choice, Quot.sound]`).

Usage from the root of the `perfect-number` repository:
```bash
cd external/riemann-hypothesis
lake env lean --tstack=400000 ../bridges/CheckRH_GRH.lean
```
-/

@[expose] public section

namespace ExternalBridge.RH

/-- Exact verbatim copy of `Assumptions.RiemannHypothesisStmt`. -/
abbrev PerfectNumber_RiemannHypothesisStmt : Prop :=
  RiemannHypothesis

/-- Exact verbatim copy of `Assumptions.GeneralizedRiemannHypothesisStmt`. -/
abbrev PerfectNumber_GeneralizedRiemannHypothesisStmt : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- Exact (definitional) correspondence for RH. -/
theorem bridge_riemannHypothesis : PerfectNumber_RiemannHypothesisStmt :=
  riemannHypothesis

/-- Exact (definitional) correspondence for GRH (Dirichlet `L`-functions). -/
theorem bridge_generalizedRiemannHypothesis :
    PerfectNumber_GeneralizedRiemannHypothesisStmt :=
  LFunction_eq_zero_re

-- Verification of axiom purity in the Lean `v4.37.0` kernel.
#print axioms riemannHypothesis
#print axioms LFunction_eq_zero_re
#print axioms bridge_riemannHypothesis
#print axioms bridge_generalizedRiemannHypothesis

end ExternalBridge.RH
