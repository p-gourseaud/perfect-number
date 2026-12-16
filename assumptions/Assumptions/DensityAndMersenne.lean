module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Assumptions.ExternalConjectures

/-!
# Hypothèses de la littérature — Densité et nombres de Mersenne

Traduction en Lean 4 des résultats de densité (Hornfeck–Wirsing 1957/1959), du pont de
Silverman (1988, *abc* → premiers non-Wieferich) et de la conjecture heuristique de
Lenstra–Pomerance–Wagstaff (1983).

Rappel : le théorème d'Euclide–Euler (`PerfectNumber.euclid_euler`) et le test de
Lucas–Lehmer (`Mathlib.NumberTheory.LucasLehmer`) sont déjà prouvés et ne nécessitent
aucune hypothèse.
-/

public section

namespace Assumptions

open Filter

/-- Fonction de comptage des nombres parfaits `≤ x`. -/
noncomputable def perfectCount (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun n ↦ Nat.Perfect n).card

/-- **Théorème de Hornfeck–Wirsing (1957 / 1959)** — Il existe `c > 0` tel que pour tout `x ≥ 3`
assez grand, `V(x) ≤ exp(c * log x / log (log x))`.
Cf. `litterature/1957_Hornfeck-Wirsing_Densite-nombres-parfaits.md`. -/
abbrev HornfeckWirsingDensityStmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ x : ℕ, X₀ ≤ x →
    (perfectCount x : ℝ) ≤ Real.exp (c * Real.log x / Real.log (Real.log x))

class AssumeHornfeckWirsingDensity : Prop where
  out : HornfeckWirsingDensityStmt

/-- Fonction de comptage des nombres premiers non-Wieferich `p ≤ x` en base `a`
(`a ^ (p - 1) ≢ 1 [MOD p ^ 2]`). -/
noncomputable def nonWieferichCount (a x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun p ↦ Nat.Prime p ∧ a ^ (p - 1) % p ^ 2 ≠ 1).card

/-- **Théorème de Silverman (1988)** — Sous la conjecture *abc*, pour toute base `a ≥ 2`,
il existe `c_a > 0` tel que le nombre de premiers non-Wieferich `≤ x` soit au moins `c_a * log x`
pour tout `x` assez grand.
Cf. `litterature/1988_Silverman_Wieferich-et-conjecture-abc.md`. -/
abbrev SilvermanNonWieferichOfABCStmt : Prop :=
  ABCConjectureStmt →
    ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      c * Real.log x ≤ (nonWieferichCount a x : ℝ)

class AssumeSilvermanNonWieferichOfABC : Prop where
  out : SilvermanNonWieferichOfABCStmt

/-- Fonction de comptage des exposants premiers `p ≤ x` tels que `2 ^ p - 1` est premier. -/
noncomputable def mersennePrimeExponentCount (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun p ↦ Nat.Prime p ∧ Nat.Prime (mersenne p)).card

/-- **Conjecture heuristique de Lenstra–Pomerance–Wagstaff (1983)** (non démontrée) :
le nombre d'exposants `p ≤ x` donnant un nombre premier de Mersenne est équivalent à
`(exp γ / log 2) * log x` (avec `γ` la constante d'Euler–Mascheroni).
Cf. `litterature/1983_Wagstaff_Heuristique-premiers-Mersenne.md`. -/
abbrev WagstaffMersenneConjectureStmt (eulerMascheroni : ℝ) : Prop :=
  Tendsto
    (fun x : ℕ ↦
      (mersennePrimeExponentCount x : ℝ) / ((Real.exp eulerMascheroni / Real.log 2) * Real.log x))
    atTop (nhds 1)

end Assumptions
