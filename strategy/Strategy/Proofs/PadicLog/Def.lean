module

public import Mathlib.NumberTheory.Padics.Complex

/-!
# Définition du logarithme $p$-adique (`Padic.log` et `PadicComplex.log`)

Portage en Lean `v4.37.0` + Mathlib `v4.37.0` de
`OAI/NumberTheory/Transcendence/PadicLogarithms/Log/Def.lean` du dépôt `openai/math`
(commit `d8a83e95f2784780115951f4e26343f0de305676`, sous licence **Apache License 2.0**).

## Attribution

Porté depuis `https://github.com/openai/math` (`d8a83e95f278`), distribué sous licence Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace PadicComplex

/-- Spécification du logarithme $p$-adique normalisé : additif sur les produits non nuls,
donné par la série usuelle au voisinage de `1`, annulant `p`, et convention `0` en `0`. -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ ↦ (-1) ^ n * x ^ (n + 1) / ((n : K) + 1)) (f (1 + x))

/-- Logarithme $p$-adique normalisé sur `ℂ_[p]`. -/
def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

end PadicComplex

/-- Logarithme $p$-adique normalisé sur `ℚ_[p]`. -/
def Padic.log {p : ℕ} [Fact p.Prime] : ℚ_[p] → ℚ_[p] :=
  Classical.epsilon (PadicComplex.IsLog p)

namespace Strategy.Proofs.PadicLog

/-- Les deux logarithmes (`ℂ_[p]` et `ℚ_[p]`) sont caractérisés de manière unique par `IsLog p`. -/
def LogCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ f : ℂ_[p] → ℂ_[p], PadicComplex.IsLog p f ↔ f = PadicComplex.log) ∧
    (∀ f : ℚ_[p] → ℚ_[p], PadicComplex.IsLog p f ↔ f = Padic.log)

end Strategy.Proofs.PadicLog
