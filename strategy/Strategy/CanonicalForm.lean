module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Assumptions.OddPerfect

/-!
# Paramétrisation canonique `(p, α, s, u, v)` d'un nombre parfait impair

Socle commun des quatre axes d'attaque de `OddPerfect`.

À partir du théorème d'Euler (`N = p ^ α * m ^ 2`, `p ≡ α ≡ 1 [MOD 4]`, `gcd(p, m) = 1`),
l'entier fondamental `d = gcd(m ^ 2, σ(m ^ 2)) = σ(m ^ 2) / p ^ α` vérifie
`m ^ 2 = d * (σ(p ^ α) / 2)`. Ainsi `d` et `σ(p ^ α) / 2` partagent exactement la même partie
sans facteur carré `s`, ce qui donne la paramétrisation canonique :
- `d = s * u ^ 2`
- `σ(p ^ α) = 2 * s * v ^ 2`
- `m = s * u * v`
- `σ(m ^ 2) = p ^ α * s * u ^ 2`
et fait apparaître le triplet *abc* exact `1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)`.
-/

public section

namespace Strategy

open ArithmeticFunction
open scoped sigma

/-- Paramétrisation canonique `(p, α, s, u, v)` d'un hypothétique nombre parfait impair `n`. -/
structure OddPerfectParams (n : ℕ) where
  /-- Premier d'Euler (unique facteur premier d'exposant impair). -/
  p : ℕ
  /-- Exposant d'Euler (`α ≡ 1 [MOD 4]`). -/
  α : ℕ
  /-- Partie sans facteur carré commune à `d = gcd(m ^ 2, σ(m ^ 2))` et `σ(p ^ α) / 2`. -/
  s : ℕ
  /-- Racine de la partie carrée de `d = s * u ^ 2`. -/
  u : ℕ
  /-- Racine de la partie carrée de `σ(p ^ α) / 2 = s * v ^ 2`. -/
  v : ℕ
  hp_prime : Nat.Prime p
  hs_squarefree : Squarefree s
  hs_pos : 0 < s
  hu_pos : 0 < u
  hv_pos : 0 < v
  hcop : Nat.Coprime p (s * u * v)
  hp4 : p % 4 = 1
  hα4 : α % 4 = 1
  hn_eq : n = p ^ α * (s * u * v) ^ 2
  hsigma_p : σ 1 (p ^ α) = 2 * s * v ^ 2
  hsigma_m : σ 1 ((s * u * v) ^ 2) = p ^ α * s * u ^ 2
  hgcd_eq : Nat.gcd ((s * u * v) ^ 2) (σ 1 ((s * u * v) ^ 2)) = s * u ^ 2

/-- Partie racine carrée `m = s * u * v` de la composante paire `m ^ 2`. -/
abbrev OddPerfectParams.m {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  P.s * P.u * P.v

/-- Indice fondamental `d = gcd(m ^ 2, σ(m ^ 2)) = s * u ^ 2 = σ(m ^ 2) / p ^ α`. -/
abbrev OddPerfectParams.index {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  P.s * P.u ^ 2

/-- **[Niveau 1 — Jalon démontrable]** Tout nombre parfait impair admet une paramétrisation
canonique `OddPerfectParams n`. (Découle directement de `Assumptions.Proofs.euler_odd_perfect`
et de la décomposition en partie sans facteur carré.) -/
abbrev GoalCanonicalDecompositionStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → Nonempty (OddPerfectParams n)

class GoalCanonicalDecomposition : Prop where
  out : GoalCanonicalDecompositionStmt

/-- **[Niveau 1 — Jalon démontrable]** Identité diophantienne exacte (triplet *abc*) sur la
composante d'Euler : `1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)` avec coprimalité triviale. -/
abbrev GoalEulerABCEquationStmt : Prop :=
  ∀ (n : ℕ) (P : OddPerfectParams n),
    1 + 2 * (P.p - 1) * P.s * P.v ^ 2 = P.p ^ (P.α + 1) ∧
    Nat.Coprime 1 (2 * (P.p - 1) * P.s * P.v ^ 2)

class GoalEulerABCEquation : Prop where
  out : GoalEulerABCEquationStmt

/-- **[Niveau 1 — Jalon démontrable]** Pour toute paramétrisation canonique, `p ^ α ≠ m`
(car `gcd(p, m) = 1` et `m > 1`), ce qui justifie la dichotomie stricte de Dris
`p ^ α < m ∨ m < p ^ α`. -/
abbrev GoalEulerPowerNeSquareRootStmt : Prop :=
  ∀ (n : ℕ) (P : OddPerfectParams n), P.p ^ P.α ≠ P.m

class GoalEulerPowerNeSquareRoot : Prop where
  out : GoalEulerPowerNeSquareRootStmt

end Strategy
