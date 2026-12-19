module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Strategy.CanonicalForm
public import Strategy.RadicalAndSpoofTrack

/-!
# Track 5 — Multi-component *abc* coupling, in-degrees of `G(N)`, and anti-*spoof* invariants

This track overcomes the single-component limitation of Tracks 1 to 4 by simultaneously coupling
all prime-power components `q ^ (2 * e_q) ‖ m ^ 2` with the true primality of the Euler prime `p`:

- **Part 5.1 (Multi-component *abc* & in-degrees in `G(N)`)**:
  - `1 + (q - 1) * σ 1 (q ^ (2 * e_q)) = q ^ (2 * e_q + 1)` yields a per-component *abc* bound;
  - combined with `index_one_forces_square_sigma_component` (Track 2), an explicit effective bound
    on `q` when `d = 1` (`q ^ (10 * e_q - 16) < 128 * K (1 / 6) ^ 12`, hence `q ^ 4 < 128 * K (1 / 6) ^ 12`);
  - an exact identity relating the product of radicals `∏_{q ∣ m} rad(σ(q ^ (2 * e_q)))` to the
    in-degrees `primeFactorInDegreeFromM P r` in the directed graph `G(N)`;
  - a global multi-component product bound on `m ^ 2 * rad(m)`.

- **Part 5.2 (Refined anti-*spoof* invariants for `α = 1` and the Dris window)**:
  - uniqueness of the generating prime `q_* ∈ P.m.primeFactors` such that `p ‖ σ 1 (q_* ^ (2 * e_*))`
    (a property violated by `descartesSpoof`);
  - under Acquaah–Konyagin: `v < u`, `4 * s * v ^ 2 ≤ 3 * s * u ^ 2 + 3`, and `2 * p < 3 * d + 2`,
    reducing Dris's conjecture for `α = 1` to the narrow band `v < u < 2 * v`.
-/

public section

namespace Strategy

open ArithmeticFunction Assumptions Finset Polynomial
open scoped sigma

/-- In-degree of vertex `r` in the directed graph `G(n)` arising from the prime-power components
of `m`: number of prime factors `q ∈ P.m.primeFactors` such that `r ∣ σ 1 (q ^ (2 * v_q(m)))`. -/
@[expose] def primeFactorInDegreeFromM {n : ℕ} (P : OddPerfectParams n) (r : ℕ) : ℕ :=
  (P.m.primeFactors.filter fun q ↦ r ∣ σ 1 (q ^ (2 * P.m.factorization q))).card

/-- **[Track 5.1 — Level 1 — Provable milestone under `EffectiveABCConjectureStmt K`]**
Per-component *abc* bound for each prime-power component `q ^ (2 * e_q) ‖ m ^ 2`: for every
`q ∈ P.m.primeFactors` and every `ε > 0`,
`q ^ (2 * e_q + 1) < K ε * (q * (q - 1) * rad(σ(q ^ (2 * e_q)))) ^ (1 + ε)` and
`q ^ (2 * e_q + 1) < K ε * ((q - 1) * rad(n)) ^ (1 + ε)`. -/
abbrev GoalPerComponentABCBoundStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ∀ q ∈ P.m.primeFactors, ∀ ε : ℝ, 0 < ε →
        (q : ℝ) ^ (2 * P.m.factorization q + 1) <
          K ε * ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε) ∧
        (q : ℝ) ^ (2 * P.m.factorization q + 1) <
          K ε * (((q - 1) * radical n : ℕ) : ℝ) ^ (1 + ε)

class GoalPerComponentABCBound (K : ℝ → ℝ) : Prop where
  out : GoalPerComponentABCBoundStmt K

/-- **[Track 5.1 — Level 1 — Provable milestone under `EffectiveABCConjectureStmt K`]**
When the index is `d = 1`, the prime factor `q ∣ m` produced by
`index_one_forces_square_sigma_component` (`2 ≤ e_q`, `σ(q ^ (2 * e_q)) = p ^ (2 * t)`) satisfies
the explicit effective bound `q ^ (10 * e_q - 16) < 128 * K (1 / 6) ^ 12`
(and hence `q ^ 4 < 128 * K (1 / 6) ^ 12`). -/
abbrev GoalIndexOneEffectiveQBoundStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.index = 1 →
        ∃ q ∈ P.m.primeFactors,
          2 ≤ P.m.factorization q ∧
          (q : ℝ) ^ (10 * P.m.factorization q - 16) < 128 * K (1 / 6) ^ 12 ∧
          (q : ℝ) ^ 4 < 128 * K (1 / 6) ^ 12

class GoalIndexOneEffectiveQBound (K : ℝ → ℝ) : Prop where
  out : GoalIndexOneEffectiveQBoundStmt K

/-- **[Track 5.1 — Level 1 — Unconditional provable milestone]**
Exact identity between the product of the radicals of the components `σ 1 (q ^ (2 * v_q(m)))`
and the in-degrees `primeFactorInDegreeFromM P r` in the directed graph `G(n)`. -/
abbrev GoalGraphInDegreeRadicalIdentityStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    ∏ q ∈ P.m.primeFactors, radical (σ 1 (q ^ (2 * P.m.factorization q))) =
      ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r

class GoalGraphInDegreeRadicalIdentity : Prop where
  out : GoalGraphInDegreeRadicalIdentityStmt

/-- **[Track 5.1 — Level 1 — Provable milestone under `EffectiveABCConjectureStmt K`]**
Global multi-component *abc* inequality coupling `m ^ 2 * rad(m)`, `K ε ^ ω(m)`, and the
in-degree overlap product `∏_{r ∣ n} r ^ inDeg_m(r)`. -/
abbrev GoalGlobalMultiComponentABCBoundStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ∀ ε : ℝ, 0 < ε →
        ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
          K ε ^ omega P.m *
            ((radical P.m * (radical P.m).totient *
              ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r : ℕ) : ℝ) ^ (1 + ε)

class GoalGlobalMultiComponentABCBound (K : ℝ → ℝ) : Prop where
  out : GoalGlobalMultiComponentABCBoundStmt K

/-- **[Track 5.1 — Level 2 — Research frontier D1]**
Control of the in-degree overlap in `G(n)` under effective *abc* and GRH, yielding the global
radical upper bound `GoalGlobalRadicalUpperBoundStmt` (Lock D). -/
abbrev GoalBoundedInDegreeOverlapStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
  GeneralizedRiemannHypothesisStmt →
    GoalGlobalRadicalUpperBoundStmt

class GoalBoundedInDegreeOverlap (K : ℝ → ℝ) : Prop where
  out : GoalBoundedInDegreeOverlapStmt K

/-- **[Track 5.2 — Level 1 — Unconditional provable milestone]**
Anti-*spoof* invariant for `α = 1`: there exists a **unique** prime factor
`q_* ∈ P.m.primeFactors` such that `P.p ∣ σ 1 (q_* ^ (2 * v_{q_*}(m)))`, satisfying moreover
`¬ (P.p ^ 2 ∣ σ 1 (q_* ^ (2 * v_{q_*}(m))))`, `2 * P.p < 3 * q_* ^ (2 * v_{q_*}(m))`,
`σ 1 (q ^ (2 * v_q(m))) ∣ P.index` for all `q ≠ q_*`, and the existence of a cyclotomic factor
`Φ_c(q_*)` (`c ∣ 2 * v_{q_*}(m) + 1`, `3 ≤ c`) divisible by `P.p`. -/
abbrev GoalAlphaOneUniqueEulerGeneratorStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    P.α = 1 →
      ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        (∀ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) → q = q₀) ∧
        ¬ (P.p ^ 2 ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) ∧
        2 * P.p < 3 * q₀ ^ (2 * P.m.factorization q₀) ∧
        (∀ q ∈ P.m.primeFactors, q ≠ q₀ → σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index) ∧
        ∃ c ∈ (2 * P.m.factorization q₀ + 1).divisors,
          3 ≤ c ∧ (P.p : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (q₀ : ℤ) ∧
          (P.p % c = 1 ∨ (P.p ∣ c ∧ ∀ p' ∈ c.primeFactors, p' ≤ P.p))

class GoalAlphaOneUniqueEulerGenerator : Prop where
  out : GoalAlphaOneUniqueEulerGeneratorStmt

/-- **[Track 5.2 — Level 1 — Provable milestone under `AcquaahKonyaginUpperBoundStmt`]**
Tightening of the Dris window for `α = 1`:
`v < u`, `4 * s * v ^ 2 ≤ 3 * s * u ^ 2 + 3`, and `2 * p < 3 * d + 2`. -/
abbrev GoalAlphaOneDrisWindowStmt : Prop :=
  AcquaahKonyaginUpperBoundStmt →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
        P.v < P.u ∧
        4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3 ∧
        2 * P.p < 3 * P.index + 2

class GoalAlphaOneDrisWindow : Prop where
  out : GoalAlphaOneDrisWindowStmt

/-- **[Track 5.2 — Level 2 — Research frontier D2]**
Elimination of the Dris narrow band (`v < u < 2 * v`) for every odd perfect number with
`α = 1`. Combined with `GoalAlphaOneDrisWindow` and `GoalNoOddPerfectSmallEulerPower`, it
directly closes Lock A (`GoalNoOddPerfectAlphaOne`). -/
abbrev GoalAlphaOneDrisNarrowBandImpossibleStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    P.α = 1 → P.v < P.u → P.u < 2 * P.v → False

class GoalAlphaOneDrisNarrowBandImpossible : Prop where
  out : GoalAlphaOneDrisNarrowBandImpossibleStmt

end Strategy
