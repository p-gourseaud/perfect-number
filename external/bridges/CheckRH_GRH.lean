module

public import Main

/-!
# Pont de vérification de signatures : RH & GRH (`external/riemann-hypothesis`)

Ce fichier vérifie dans le noyau Lean `v4.37.0` (dans l'environnement du submodule
`external/riemann-hypothesis`, qui partage exactement le même commit Mathlib
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a` que `perfect-number`) que :

1. `Main.riemannHypothesis` prouve **définitionnellement** l'énoncé
   `Assumptions.RiemannHypothesisStmt` (`assumptions/Assumptions/ExternalConjectures.lean`, L49–50).
2. `Main.LFunction_eq_zero_re` prouve **définitionnellement** l'énoncé
   `Assumptions.GeneralizedRiemannHypothesisStmt` (`assumptions/Assumptions/ExternalConjectures.lean`, L58–60).
3. Les deux théorèmes dépendent exclusivement des axiomes standards de Lean 4
   (`[propext, Classical.choice, Quot.sound]`).

Usage depuis la racine du dépôt `perfect-number` :
```bash
cd external/riemann-hypothesis
lake env lean --tstack=400000 ../bridges/CheckRH_GRH.lean
```
-/

@[expose] public section

namespace ExternalBridge.RH

/-- Copie textuelle exacte de `Assumptions.RiemannHypothesisStmt`. -/
abbrev PerfectNumber_RiemannHypothesisStmt : Prop :=
  RiemannHypothesis

/-- Copie textuelle exacte de `Assumptions.GeneralizedRiemannHypothesisStmt`. -/
abbrev PerfectNumber_GeneralizedRiemannHypothesisStmt : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- Correspondance exacte (définitionnelle) pour RH. -/
theorem bridge_riemannHypothesis : PerfectNumber_RiemannHypothesisStmt :=
  riemannHypothesis

/-- Correspondance exacte (définitionnelle) pour GRH (fonctions `L` de Dirichlet). -/
theorem bridge_generalizedRiemannHypothesis :
    PerfectNumber_GeneralizedRiemannHypothesisStmt :=
  LFunction_eq_zero_re

-- Vérification de pureté axiomatique dans le noyau Lean `v4.37.0`.
#print axioms riemannHypothesis
#print axioms LFunction_eq_zero_re
#print axioms bridge_riemannHypothesis
#print axioms bridge_generalizedRiemannHypothesis

end ExternalBridge.RH
