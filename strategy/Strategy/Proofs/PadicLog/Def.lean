module

public import Mathlib.NumberTheory.Padics.Complex

/-!
# Definition of the $p$-adic logarithm (`Padic.log` and `PadicComplex.log`)

Port to Lean `v4.37.0` + Mathlib `v4.37.0` of
`OAI/NumberTheory/Transcendence/PadicLogarithms/Log/Def.lean` from the `openai/math` repository
(commit `d8a83e95f2784780115951f4e26343f0de305676`, licensed under **Apache License 2.0**).

## Attribution

Ported from `https://github.com/openai/math` (`d8a83e95f278`), distributed under the Apache-2.0 license.
-/

@[expose] public section

noncomputable section

namespace PadicComplex

/-- Specification of the normalized $p$-adic logarithm: additive on nonzero products,
given by the standard power series near `1`, vanishing at `p`, and taking the value `0` at `0` by convention. -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ ↦ (-1) ^ n * x ^ (n + 1) / ((n : K) + 1)) (f (1 + x))

/-- Normalized $p$-adic logarithm on `ℂ_[p]`. -/
def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

end PadicComplex

/-- Normalized $p$-adic logarithm on `ℚ_[p]`. -/
def Padic.log {p : ℕ} [Fact p.Prime] : ℚ_[p] → ℚ_[p] :=
  Classical.epsilon (PadicComplex.IsLog p)

namespace Strategy.Proofs.PadicLog

/-- Both logarithms (on `ℂ_[p]` and `ℚ_[p]`) are uniquely characterized by `IsLog p`. -/
def LogCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ f : ℂ_[p] → ℂ_[p], PadicComplex.IsLog p f ↔ f = PadicComplex.log) ∧
    (∀ f : ℚ_[p] → ℚ_[p], PadicComplex.IsLog p f ↔ f = Padic.log)

end Strategy.Proofs.PadicLog
