module

public import Strategy.EulerExponentTrack
public import Strategy.DrisAndIndexTrack
public import Strategy.CyclotomicAndGraphTrack
public import Strategy.RadicalAndSpoofTrack
public import Strategy.MultiComponentABCTrack
import Mathlib.Tactic.Ring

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

open ArithmeticFunction Assumptions
open scoped sigma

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

/-- **Réduction 5 (Axe 5.2 — Fermeture du Verrou A `α = 1` via la fenêtre de Dris)** :
Sous `AcquaahKonyaginUpperBoundStmt`, la fenêtre de Dris `GoalAlphaOneDrisWindowStmt` (`v < u`),
l'élimination de la bande étroite `GoalAlphaOneDrisNarrowBandImpossibleStmt` (`¬ (v < u < 2 * v)`)
et `GoalNoOddPerfectSmallEulerPowerStmt` (`p ^ α < m → False`) ferment ensemble
`GoalNoOddPerfectAlphaOneStmt` (`α = 1`). -/
theorem no_odd_perfect_alpha_one_of_dris_and_narrow_band
    (hAK : AcquaahKonyaginUpperBoundStmt)
    (hWin : GoalAlphaOneDrisWindowStmt)
    (hBand : GoalAlphaOneDrisNarrowBandImpossibleStmt)
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt := by
  intro n hodd hperf P hα1
  have hv_lt_u : P.v < P.u := (hWin hAK n hodd hperf P hα1).1
  by_cases hlt : P.u < 2 * P.v
  · exact hBand n hodd hperf P hα1 hv_lt_u hlt
  · have h2v_le_u : 2 * P.v ≤ P.u := Nat.le_of_not_lt hlt
    have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p
      rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
        Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
      exact h
    have hp_lt_m : P.p ^ P.α < P.m := by
      rw [hα1, pow_one]
      have hmul : 2 * P.s * P.v ^ 2 ≤ P.m := by
        dsimp only [OddPerfectParams.m]
        calc
          2 * P.s * P.v ^ 2 = (P.s * P.v) * (2 * P.v) := by ring
          _ ≤ (P.s * P.v) * P.u := Nat.mul_le_mul_left _ h2v_le_u
          _ = P.s * P.u * P.v := by ring
      omega
    exact hSmall n hodd hperf P hp_lt_m

/-- **Réduction 6 (Axe 5.1 — Voie *abc* multi-composantes + GRH vers `OddPerfect`)** :
Sous *abc* effectif (`EffectiveABCConjectureStmt K`), GRH (`GeneralizedRiemannHypothesisStmt`),
le contrôle du chevauchement des degrés entrants (`GoalBoundedInDegreeOverlapStmt K`),
`LucaPomeranceRadicalStmt` et l'élimination finie sous toute borne explicite, on conclut
formellement `OddPerfectTarget`. -/
theorem no_odd_perfect_of_multicomponent_abc_overlap
    (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K)
    (hGRH : GeneralizedRiemannHypothesisStmt)
    (hOverlap : GoalBoundedInDegreeOverlapStmt K)
    (hLP : LucaPomeranceRadicalStmt)
    (hFin : ∀ B : ℕ, GoalNoOddPerfectBelowStmt B) :
    OddPerfectTarget :=
  no_odd_perfect_of_radical_contradiction hLP (hOverlap hABC hGRH) hFin

/-- **Réduction 7 (Générique — Élimination par borne effective)** :
Dès que tout nombre parfait impair vérifie une majoration effective `n < B` et que
`GoalNoOddPerfectBelowStmt B` est établi, on conclut formellement `OddPerfectTarget`. -/
theorem no_odd_perfect_of_effective_bound (B : ℕ)
    (hBound : ∀ n : ℕ, Odd n → Nat.Perfect n → n < B)
    (hBelow : GoalNoOddPerfectBelowStmt B) :
    OddPerfectTarget := by
  intro n hodd hperf
  exact hBelow n (hBound n hodd hperf) hodd hperf

/-- **Réduction 8 (Axe 5.2 — Fermeture du Verrou A `α = 1` par borne effective sur la bande étroite de Dris)** :
Si toute solution dans la bande étroite de Dris (`P.α = 1`, `P.v < P.u < 2 * P.v`) vérifie une
borne effective `n < B` (comme `dris_narrow_band_effective_abc_bound` sous *abc* effectif),
alors `GoalNoOddPerfectBelowStmt B`, `AcquaahKonyaginUpperBoundStmt`, `GoalAlphaOneDrisWindowStmt`
et `GoalNoOddPerfectSmallEulerPowerStmt` ferment ensemble `GoalNoOddPerfectAlphaOneStmt`. -/
theorem no_odd_perfect_alpha_one_of_narrow_band_bound (B : ℕ)
    (hAK : AcquaahKonyaginUpperBoundStmt)
    (hWin : GoalAlphaOneDrisWindowStmt)
    (hNarrowBound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.v < P.u → P.u < 2 * P.v → n < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt := by
  refine no_odd_perfect_alpha_one_of_dris_and_narrow_band hAK hWin ?_ hSmall
  intro n hodd hperf P hα1 hv hu
  exact hBelow n (hNarrowBound n hodd hperf P hα1 hv hu) hodd hperf

end Strategy
