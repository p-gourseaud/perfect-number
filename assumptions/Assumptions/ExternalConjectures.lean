module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Assumptions.Helpers

/-!
# Hypothèses externes majeures (conjecture *abc*, RH et GRH)

Traduction en Lean 4 des conjectures majeures ayant fait l'objet de formalisations IA + Lean 4
en novembre–décembre 2026 (`litterature/2026_Alpoge-Anthropic_Hypothese-Riemann-GRH-Lean4.md`
et `litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md`).

> **Attention :** Ces énoncés sont exposés comme propositions/typeclasses (`Assume...`) afin
> d'éviter tout `axiom` global tant que la relecture humaine complète n'est pas achevée.
-/

public section

namespace Assumptions

/-- **Conjecture *abc* (forme standard sur `ℕ`)** :
pour tout `ε > 0`, il existe `K > 0` tel que pour tous `a, b, c > 0` avec `a + b = c` et
`gcd(a, b) = 1`, on ait `c < K * rad(a * b * c) ^ (1 + ε)`.
Cf. `litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md`. -/
abbrev ABCConjectureStmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε)

class AssumeABCConjecture : Prop where
  out : ABCConjectureStmt

/-- **Conjecture *abc* effective** : version munie d'une fonction de constante explicite `K(ε)`.
Cf. `litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md`. -/
abbrev EffectiveABCConjectureStmt (K : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < K ε ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K ε * (radical (a * b * c) : ℝ) ^ (1 + ε)

class AssumeEffectiveABC (K : ℝ → ℝ) : Prop where
  out : EffectiveABCConjectureStmt K

/-- **Hypothèse de Riemann (RH)** — Réutilise directement la définition officielle de Mathlib
(`RiemannHypothesis` dans `Mathlib.NumberTheory.LSeries.RiemannZeta`).
Cf. `litterature/2026_Alpoge-Anthropic_Hypothese-Riemann-GRH-Lean4.md`. -/
abbrev RiemannHypothesisStmt : Prop :=
  RiemannHypothesis

class AssumeRiemannHypothesis : Prop where
  out : RiemannHypothesisStmt

/-- **Hypothèse de Riemann Généralisée (GRH)** pour les fonctions `L` de Dirichlet :
tout zéro non trivial `s` dans la bande critique `0 < Re(s) < 1` vérifie `Re(s) = 1 / 2`.
Cf. `litterature/2026_Alpoge-Anthropic_Hypothese-Riemann-GRH-Lean4.md`. -/
abbrev GeneralizedRiemannHypothesisStmt : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

class AssumeGeneralizedRiemannHypothesis : Prop where
  out : GeneralizedRiemannHypothesisStmt

end Assumptions
