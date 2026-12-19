module

public import Strategy.EulerExponentTrack
public import Strategy.DrisAndIndexTrack
public import Strategy.CyclotomicAndGraphTrack
public import Strategy.RadicalAndSpoofTrack
public import Strategy.MultiComponentABCTrack
import Mathlib.Tactic.Ring

/-!
# Lean-verified logical reductions to `OddPerfect` (`∀ n, Odd n → ¬ Nat.Perfect n`)

This module **proves completely in Lean 4 (zero `sorry`, zero `axiom`)** that each assembly
of intermediate goals proposed in `Strategy` formally implies the nonexistence of odd perfect
numbers.

It thus certifies the **logical consistency of the attack plan** before tackling the individual
proof of each `Goal...Stmt`.
-/

public section

namespace Strategy

open ArithmeticFunction Assumptions
open scoped sigma

/-- Target statement of the nonexistence of odd perfect numbers (identical to
`PerfectNumber.no_odd_perfect`). -/
abbrev OddPerfectTarget : Prop :=
  ∀ n : ℕ, Odd n → ¬ Nat.Perfect n

/-- **Reduction 1 (Track 1 — Dichotomy on the Euler exponent `α = 1` vs. `α ≥ 5`)**:
If every odd perfect number admits its canonical parameterization and none exists for either
`α = 1` or `α ≥ 5`, then no odd perfect number exists. -/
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

/-- **Reduction 2 (Track 2 — Dris dichotomy `p ^ α < m` vs. `m < p ^ α`)**:
If every odd perfect number admits its canonical parameterization, satisfies `p ^ α ≠ m`, and
none exists in either the case `p ^ α < m` or the case `m < p ^ α`, then no odd perfect
number exists. -/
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

/-- **Reduction 3 (Track 4 — Contradiction on `ω(N)` via Nielsen 2015)**:
Combined with `NielsenOmegaGeTenStmt` (`10 ≤ ω(n)`), any uniform upper bound `ω(n) ≤ 9`
immediately implies the nonexistence of odd perfect numbers. -/
theorem no_odd_perfect_of_omega_le_nine
    (hNielsen : NielsenOmegaGeTenStmt)
    (hUpper : GoalGlobalOmegaUpperBoundStmt 9) :
    OddPerfectTarget := by
  intro n hodd hperf
  have hge : 10 ≤ omega n := hNielsen n hodd hperf
  have hle : omega n ≤ 9 := hUpper n hodd hperf
  omega

/-- **Corollary (direct link with `OchemRaoLowerBoundStmt`)**:
`OchemRaoLowerBoundStmt` (`10 ^ 1500 < n`) immediately discharges `GoalNoOddPerfectBelowStmt (10 ^ 1500)`. -/
theorem no_odd_perfect_below_10_pow_1500 (hOR : OchemRaoLowerBoundStmt) :
    GoalNoOddPerfectBelowStmt (10 ^ 1500) := by
  intro n hlt hodd hperf
  have hgt : 10 ^ 1500 < n := (hOR n hodd hperf).1
  omega

/-- **Reduction 5 (Track 5.2 — Closing Lock A `α = 1` via the Dris window)**:
Under `AcquaahKonyaginUpperBoundStmt`, the Dris window `GoalAlphaOneDrisWindowStmt` (`v < u`),
the elimination of the narrow band `GoalAlphaOneDrisNarrowBandImpossibleStmt` (`¬ (v < u < 2 * v)`),
and `GoalNoOddPerfectSmallEulerPowerStmt` (`p ^ α < m → False`) together close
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

/-- **Reduction 7 (Generic — Elimination by effective bound)**:
Whenever every odd perfect number satisfies an effective upper bound `n < B` and
`GoalNoOddPerfectBelowStmt B` is established, we formally conclude `OddPerfectTarget`. -/
theorem no_odd_perfect_of_effective_bound (B : ℕ)
    (hBound : ∀ n : ℕ, Odd n → Nat.Perfect n → n < B)
    (hBelow : GoalNoOddPerfectBelowStmt B) :
    OddPerfectTarget := by
  intro n hodd hperf
  exact hBelow n (hBound n hodd hperf) hodd hperf

/-- **Reduction 8 (Track 5.2 — Closing Lock A `α = 1` by an effective bound on the Dris narrow band)**:
If every solution in the Dris narrow band (`P.α = 1`, `P.v < P.u < 2 * P.v`) satisfies an
effective bound `n < B` (such as `dris_narrow_band_effective_abc_tight` under effective *abc*),
then `GoalNoOddPerfectBelowStmt B`, `AcquaahKonyaginUpperBoundStmt`, `GoalAlphaOneDrisWindowStmt`,
and `GoalNoOddPerfectSmallEulerPowerStmt` together close `GoalNoOddPerfectAlphaOneStmt`. -/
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
