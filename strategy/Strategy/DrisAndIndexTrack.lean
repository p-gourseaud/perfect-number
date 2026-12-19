module

public import Assumptions.OddPerfect
public import Strategy.CanonicalForm

/-!
# Track 2 — Dris's Conjecture (`p ^ α < m` vs `m < p ^ α`) and Structure of the Index `d = s * u ^ 2`

This track exploits the size comparison between the Euler component `p ^ α` and the root `m = s * u * v`:
- **Known bound of Dris**: `p ^ α < (2 / 3) * m ^ 2`.
- **Strict dichotomy**: `p ^ α < m` (Dris's conjecture) or `m < p ^ α`.
- When `m < p ^ α`, the index `d = σ(m ^ 2) / p ^ α = s * u ^ 2` satisfies `d < 2 * m`,
  i.e., `u < 2 * v`, which tightly couples `u`, `v`, and `s`.
-/

public section

namespace Strategy

open Assumptions

/-- **[Level 1 — Provable milestone]** Known inequality of Dris:
`3 * p ^ α < 2 * m ^ 2` for every odd perfect number `n = p ^ α * m ^ 2`. -/
abbrev GoalDrisTwoThirdsBoundStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    3 * P.p ^ P.α < 2 * P.m ^ 2

class GoalDrisTwoThirdsBound : Prop where
  out : GoalDrisTwoThirdsBoundStmt

/-- **[Level 1 — Provable milestone]** If `m < p ^ α`, then the index `d = s * u ^ 2` satisfies
`d < 2 * m`, which implies `u < 2 * v`. -/
abbrev GoalLargeEulerPowerForcesSmallUStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    P.m < P.p ^ P.α → P.u < 2 * P.v

class GoalLargeEulerPowerForcesSmallU : Prop where
  out : GoalLargeEulerPowerForcesSmallUStmt

/-- **[Level 1 — Provable milestone under `AssumeAcquaahKonyaginUpperBound`]**
If the Euler prime `p` is the largest prime factor `P₁(n)`, then `p ^ 3 < 3 * n`,
which relates the size of `p` to `m ^ 2`. -/
abbrev GoalEulerPrimeCubeBoundStmt : Prop :=
  AcquaahKonyaginUpperBoundStmt →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p = nthLargestPrimeFactor n 1 → P.p ^ 3 < 3 * n

class GoalEulerPrimeCubeBound : Prop where
  out : GoalEulerPrimeCubeBoundStmt

/-- **[Level 2 — Dris's conjecture]** No odd perfect number satisfies `m < p ^ α`
(equivalent to Dris's conjecture `p ^ α < m`). -/
abbrev GoalNoOddPerfectLargeEulerPowerStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.m < P.p ^ P.α → False

class GoalNoOddPerfectLargeEulerPower : Prop where
  out : GoalNoOddPerfectLargeEulerPowerStmt

/-- **[Level 2 — Lock C]** No odd perfect number satisfies `p ^ α < m`. -/
abbrev GoalNoOddPerfectSmallEulerPowerStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.p ^ P.α < P.m → False

class GoalNoOddPerfectSmallEulerPower : Prop where
  out : GoalNoOddPerfectSmallEulerPowerStmt

end Strategy
