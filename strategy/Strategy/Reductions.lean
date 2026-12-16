module

public import Strategy.EulerExponentTrack
public import Strategy.DrisAndIndexTrack
public import Strategy.CyclotomicAndGraphTrack
public import Strategy.RadicalAndSpoofTrack

/-!
# Réductions logiques vérifiées en Lean vers `OddPerfect` (`∀ n, Odd n → ¬ Nat.Perfect n`)

Ce module **démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`)** que chacun des
assemblages de buts intermédiaires proposés dans `Strategy` entraîne formellement l'inexistence
des nombres parfaits impairs.

Il certifie ainsi la **cohérence logique du plan d'attaque** avant même d'attaquer la preuve
individuelle de chaque `Goal...Stmt`.
-/

public section

namespace Strategy

open Assumptions

/-- Énoncé cible d'inexistence des nombres parfaits impairs (identique à
`PerfectNumber.no_odd_perfect`). -/
abbrev OddPerfectTarget : Prop :=
  ∀ n : ℕ, Odd n → ¬ Nat.Perfect n

/-- **Réduction 1 (Axe 1 — Dichotomie sur l'exposant d'Euler `α = 1` vs `α ≥ 5`)** :
Si tout nombre parfait impair admet sa paramétrisation canonique et qu'aucun n'existe ni pour
`α = 1` ni pour `α ≥ 5`, alors il n'existe aucun nombre parfait impair. -/
theorem no_odd_perfect_of_alpha_dichotomy
    (hCanon : GoalCanonicalDecompositionStmt)
    (hAlpha1 : GoalNoOddPerfectAlphaOneStmt)
    (hAlpha5 : GoalNoOddPerfectAlphaGeFiveStmt) :
    OddPerfectTarget := by
  intro n hodd hperf
  obtain ⟨P⟩ := hCanon n hodd hperf
  have hcases : P.α = 1 ∨ 5 ≤ P.α := by
    have := P.hα4
    omega
  rcases hcases with h1 | h5
  · exact hAlpha1 n hodd hperf P h1
  · exact hAlpha5 n hodd hperf P h5

/-- **Réduction 2 (Axe 2 — Dichotomie de Dris `p ^ α < m` vs `m < p ^ α`)** :
Si tout nombre parfait impair admet sa paramétrisation canonique, vérifie `p ^ α ≠ m`, et
qu'aucun n'existe ni dans le cas `p ^ α < m` ni dans le cas `m < p ^ α`, alors il n'existe aucun
nombre parfait impair. -/
theorem no_odd_perfect_of_dris_dichotomy
    (hCanon : GoalCanonicalDecompositionStmt)
    (hNe : GoalEulerPowerNeSquareRootStmt)
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt)
    (hLarge : GoalNoOddPerfectLargeEulerPowerStmt) :
    OddPerfectTarget := by
  intro n hodd hperf
  obtain ⟨P⟩ := hCanon n hodd hperf
  rcases lt_or_gt_of_ne (hNe n P) with hlt | hgt
  · exact hSmall n hodd hperf P hlt
  · exact hLarge n hodd hperf P hgt

/-- **Réduction 3 (Axe 4 — Contraction sur `ω(N)` via Nielsen 2015)** :
Combinée à `NielsenOmegaGeTenStmt` (`10 ≤ ω(n)`), toute borne supérieure uniforme `ω(n) ≤ 9`
entraîne immédiatement l'inexistence des nombres parfaits impairs. -/
theorem no_odd_perfect_of_omega_le_nine
    (hNielsen : NielsenOmegaGeTenStmt)
    (hUpper : GoalGlobalOmegaUpperBoundStmt 9) :
    OddPerfectTarget := by
  intro n hodd hperf
  have hge : 10 ≤ omega n := hNielsen n hodd hperf
  have hle : omega n ≤ 9 := hUpper n hodd hperf
  omega

/-- **Réduction 4 (Axe 4 — Contradiction sur le radical `rad(N)` via Luca–Pomerance + *abc*)** :
Si `LucaPomeranceRadicalStmt` (`8 * n < rad(n) ^ 3` pour `n ≥ N₀`) et
`GoalGlobalRadicalUpperBoundStmt` (`rad(n) ^ 3 ≤ 8 * n` pour `n ≥ M₀`) tiennent simultanément,
alors tout nombre parfait impair est borné par `max N₀ M₀`, et une élimination finie sous cette
borne conclut `OddPerfectTarget`. -/
theorem no_odd_perfect_of_radical_contradiction
    (hLP : LucaPomeranceRadicalStmt)
    (hUpper : GoalGlobalRadicalUpperBoundStmt)
    (hFin : ∀ B : ℕ, GoalNoOddPerfectBelowStmt B) :
    OddPerfectTarget := by
  intro n hodd hperf
  obtain ⟨N₀, hN₀⟩ := hLP
  obtain ⟨M₀, hM₀⟩ := hUpper
  let B := max N₀ M₀
  by_cases hlt : n < B
  · exact hFin B n hlt hodd hperf
  · have hgeN : N₀ ≤ n := le_trans (le_max_left N₀ M₀) (Nat.le_of_not_lt hlt)
    have hgeM : M₀ ≤ n := le_trans (le_max_right N₀ M₀) (Nat.le_of_not_lt hlt)
    have h1 : 8 * n < (radical n) ^ 3 := hN₀ n hgeN hodd hperf
    have h2 : (radical n) ^ 3 ≤ 8 * n := hM₀ n hgeM hodd hperf
    omega

/-- **Corollaire (lien direct avec `OchemRaoLowerBoundStmt`)** :
`OchemRaoLowerBoundStmt` (`10 ^ 1500 < n`) décharge immédiatement `GoalNoOddPerfectBelowStmt (10 ^ 1500)`. -/
theorem no_odd_perfect_below_10_pow_1500 (hOR : OchemRaoLowerBoundStmt) :
    GoalNoOddPerfectBelowStmt (10 ^ 1500) := by
  intro n hlt hodd hperf
  have hgt : 10 ^ 1500 < n := (hOR n hodd hperf).1
  omega

end Strategy
