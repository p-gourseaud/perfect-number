module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Assumptions.ExternalConjectures

/-!
# Literature Assumptions — Density and Mersenne Numbers

Lean 4 formalization of the density results (Hornfeck–Wirsing 1957/1959), Silverman's
bridge (1988, *abc* → non-Wieferich primes), and the Lenstra–Pomerance–Wagstaff
heuristic conjecture (1983).

Recall: the Euclid–Euler theorem (`PerfectNumber.euclid_euler`) and the Lucas–Lehmer test
(`Mathlib.NumberTheory.LucasLehmer`) are already proved and require no assumption.
-/

public section

namespace Assumptions

open Filter

/-- Counting function of perfect numbers `≤ x`. -/
noncomputable def perfectCount (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun n ↦ Nat.Perfect n).card

/-- **Hornfeck–Wirsing theorem (1957 / 1959)** — There exists `c > 0` such that for all sufficiently
large `x ≥ 3`, `V(x) ≤ exp(c * log x / log (log x))`.
Cf. `literature/1957_Hornfeck-Wirsing_Perfect-Number-Density.md`. -/
abbrev HornfeckWirsingDensityStmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ x : ℕ, X₀ ≤ x →
    (perfectCount x : ℝ) ≤ Real.exp (c * Real.log x / Real.log (Real.log x))

class AssumeHornfeckWirsingDensity : Prop where
  out : HornfeckWirsingDensityStmt

/-- Counting function of non-Wieferich primes `p ≤ x` to base `a`
(`a ^ (p - 1) ≢ 1 [MOD p ^ 2]`). -/
noncomputable def nonWieferichCount (a x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun p ↦ Nat.Prime p ∧ a ^ (p - 1) % p ^ 2 ≠ 1).card

/-- **Silverman's theorem (1988)** — Under the *abc* conjecture, for every base `a ≥ 2`,
there exists `c_a > 0` such that the number of non-Wieferich primes `≤ x` is at least `c_a * log x`
for all sufficiently large `x`.
Cf. `literature/1988_Silverman_Wieferich-and-abc-Conjecture.md`. -/
abbrev SilvermanNonWieferichOfABCStmt : Prop :=
  ABCConjectureStmt →
    ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      c * Real.log x ≤ (nonWieferichCount a x : ℝ)

class AssumeSilvermanNonWieferichOfABC : Prop where
  out : SilvermanNonWieferichOfABCStmt

/-- Counting function of prime exponents `p ≤ x` such that `2 ^ p - 1` is prime. -/
noncomputable def mersennePrimeExponentCount (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun p ↦ Nat.Prime p ∧ Nat.Prime (mersenne p)).card

/-- **Lenstra–Pomerance–Wagstaff heuristic conjecture (1983)** (unproved):
the number of exponents `p ≤ x` yielding a Mersenne prime is asymptotic to
`(exp γ / log 2) * log x` (where `γ` is the Euler–Mascheroni constant).
Cf. `literature/1983_Wagstaff_Mersenne-Prime-Heuristic.md`. -/
abbrev WagstaffMersenneConjectureStmt (eulerMascheroni : ℝ) : Prop :=
  Tendsto
    (fun x : ℕ ↦
      (mersennePrimeExponentCount x : ℝ) / ((Real.exp eulerMascheroni / Real.log 2) * Real.log x))
    atTop (nhds 1)

end Assumptions
