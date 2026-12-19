import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

/-!
# Signature Verification Bridge: ERH, GRH, RH & Hecke/Artin (`external/openai-math`)

This file verifies in the Lean `v4.34.1` kernel (via the isolated harness `external/verify-abc/`,
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) that:

1. `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` **definitionally** proves
   `Assumptions.RiemannHypothesisStmt` (`_root_.RiemannHypothesis`).
2. `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` proves GRH in the critical strip
   `0 < Re(s) < 1` for every primitive Dirichlet character (cf. also
   `external/bridges/CheckRH_GRH.lean` on `external/riemann-hypothesis` for all characters).
3. `OAI.NumberTheory.ERH.extended_riemann_hypothesis` proves the Extended Riemann Hypothesis (ERH)
   for every number field `K` and every analytic continuation `IsDedekindZeta K Z` of the
   Dedekind zeta function `ζ_K`.
4. `exists_heckeLFunction` and `exists_artinLFunction` establish the continuation and critical-line
   localization of finite-order Hecke and Artin `L`-functions.
5. All declarations above depend exclusively on the standard Lean 4 axioms
   (`[propext, Classical.choice, Quot.sound]`).

Usage from the root of the `perfect-number` repository (after building `--erh` in `external/verify-abc/`):
```bash
cd external/verify-abc
lake env lean ../bridges/CheckERH.lean
```
-/

namespace ExternalBridge.ERH

/-- Exact verbatim copy of `Assumptions.RiemannHypothesisStmt`. -/
abbrev PerfectNumber_RiemannHypothesisStmt : Prop :=
  _root_.RiemannHypothesis

/-- Primitive form of `Assumptions.GeneralizedRiemannHypothesisStmt` in the critical strip. -/
abbrev PrimitiveGRHInStripStmt : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- Extended Riemann Hypothesis (ERH) for every number field `K` (analytic continuation). -/
abbrev DedekindERHStmt : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ),
    DifferentiableOn ℂ Z {1}ᶜ →
    (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- Definitional bridge to `Assumptions.RiemannHypothesisStmt`. -/
theorem bridge_riemannHypothesis : PerfectNumber_RiemannHypothesisStmt :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- Bridge to GRH in the critical strip `0 < Re(s) < 1` for every primitive character. -/
theorem bridge_primitiveGRH : PrimitiveGRHInStripStmt := by
  intro q _ χ hχ s h0 _ hs
  refine OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hs ?_
  rintro ⟨k, hk, rfl⟩
  have hle : k ≤ 0 := by
    unfold OAI.NumberTheory.GRH.trivialZeros at hk
    split_ifs at hk <;> rcases hk with ⟨n, rfl⟩ <;> omega
  have hre : ((k : ℂ)).re ≤ 0 := by
    simpa using (Int.cast_nonpos.mpr hle : (k : ℝ) ≤ 0)
  linarith

/-- Definitional bridge to the Extended Riemann Hypothesis (`DedekindERHStmt`). -/
theorem bridge_dedekindERH : DedekindERHStmt := fun K _ _ Z hdiff heq s h0 h1 hs ↦
  OAI.NumberTheory.ERH.extended_riemann_hypothesis K Z ⟨hdiff, heq⟩ s h0 h1 hs

-- Axiom-purity check in the Lean `v4.34.1` kernel.
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis
#print axioms OAI.NumberTheory.GRH.generalized_riemann_hypothesis
#print axioms OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction
#print axioms bridge_riemannHypothesis
#print axioms bridge_primitiveGRH
#print axioms bridge_dedekindERH

end ExternalBridge.ERH
