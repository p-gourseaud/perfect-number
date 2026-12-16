module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Définitions auxiliaires pour les hypothèses de la littérature

Fonctions arithmétiques usuelles (`omega`, `bigOmega`, `radical`, `nthLargestPrimeFactor`)
et formalisation des factorisations *spoof* (avec vérification en Lean du *spoof* de Descartes).
-/

public section

namespace Assumptions

/-- Nombre de facteurs premiers distincts `ω(n)` d'un entier naturel `n`. -/
@[expose] def omega (n : ℕ) : ℕ :=
  n.primeFactors.card

/-- Nombre total de facteurs premiers `Ω(n)` comptés avec multiplicité. -/
@[expose] def bigOmega (n : ℕ) : ℕ :=
  n.primeFactorsList.length

/-- Radical `rad(n) = ∏_{p ∣ n} p` d'un entier naturel `n`. -/
@[expose] def radical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- `k`-ième plus grand facteur premier distinct de `n` (indexé à partir de `1` :
`k = 1` donne `P₁(n)`, `k = 2` donne `P₂(n)`, `k = 3` donne `P₃(n)`).
Retourne `0` si `n` possède strictement moins de `k` facteurs premiers distincts. -/
@[expose] def nthLargestPrimeFactor (n k : ℕ) : ℕ :=
  if k = 0 then 0
  else (n.primeFactors.sort (· ≥ ·)).getD (k - 1) 0

/-- Factorisation formelle *spoof* : liste de couples `(base, exposant)` dans `ℤ × ℕ`.
Les bases ne sont supposées ni premières, ni distinctes, ni positives. -/
abbrev SpoofFactorization := List (ℤ × ℕ)

/-- Valeur entière `∏ bᵢ ^ eᵢ` associée à une factorisation formelle *spoof*. -/
@[expose] def spoofValue (F : SpoofFactorization) : ℤ :=
  (F.map fun ⟨b, e⟩ ↦ b ^ e).prod

/-- Fonction somme des diviseurs formelle `σ̃(F) = ∏ ∑_{j=0}^{eᵢ} bᵢ ^ j`. -/
@[expose] def spoofSigma (F : SpoofFactorization) : ℤ :=
  (F.map fun ⟨b, e⟩ ↦ ((List.range (e + 1)).map fun j ↦ b ^ j).sum).prod

/-- Une factorisation formelle `F` est *spoof parfaite* si `σ̃(F) = 2 * spoofValue F`. -/
@[expose] def IsSpoofPerfect (F : SpoofFactorization) : Prop :=
  spoofSigma F = 2 * spoofValue F

/-- Exemple historique de René Descartes (1638) :
`3² · 7² · 11² · 13² · 22021¹` (avec `22021 = 19² · 61` composé) est une factorisation *spoof*
impaire parfaite. -/
@[expose] def descartesSpoof : SpoofFactorization :=
  [(3, 2), (7, 2), (11, 2), (13, 2), (22021, 1)]

/-- Vérification directe en Lean que le *spoof* de Descartes satisfait `σ̃(F) = 2F`. -/
theorem descartesSpoof_isSpoofPerfect : IsSpoofPerfect descartesSpoof := by
  unfold IsSpoofPerfect
  decide

end Assumptions
