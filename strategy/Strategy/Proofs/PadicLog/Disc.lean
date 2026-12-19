module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Radius of convergence of the $p$-adic exponential (`p ^ (-1 / (p - 1))`)

Port to Lean `v4.37.0` + Mathlib `v4.37.0` of
`OAI/NumberTheory/Transcendence/PadicLogarithms/Log/Disc.lean` from the `openai/math` repository
(commit `d8a83e95f2784780115951f4e26343f0de305676`, licensed under **Apache License 2.0**).
-/

@[expose] public section

/-- Radius of convergence `p ^ (-1 / (p - 1))` of the $p$-adic exponential. -/
noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

/-- The radius `expRadius p` characterizes precisely the open disc of convergence of `exp`. -/
def Strategy.Proofs.PadicLog.ExpRadiusCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℂ_[p]),
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℂ_[p])) (NormedSpace.exp x) ↔
    ‖x‖ < PadicComplex.expRadius p
