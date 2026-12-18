module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rayon de convergence de l'exponentielle $p$-adique (`p ^ (-1 / (p - 1))`)

Portage en Lean `v4.37.0` + Mathlib `v4.37.0` de
`OAI/NumberTheory/Transcendence/PadicLogarithms/Log/Disc.lean` du dépôt `openai/math`
(commit `d8a83e95f2784780115951f4e26343f0de305676`, sous licence **Apache License 2.0**).
-/

@[expose] public section

/-- Rayon de convergence `p ^ (-1 / (p - 1))` de l'exponentielle $p$-adique. -/
noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

/-- Le rayon `expRadius p` caractérise exactement le disque ouvert de convergence de `exp`. -/
def Strategy.Proofs.PadicLog.ExpRadiusCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℂ_[p]),
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℂ_[p])) (NormedSpace.exp x) ↔
    ‖x‖ < PadicComplex.expRadius p
