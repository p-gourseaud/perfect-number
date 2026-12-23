module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Divisors
public import Assumptions.Helpers

/-!
# Literature Assumptions — Odd Perfect Numbers Part

Lean 4 formalization of the major theorems from `./literature/` concerning odd perfect
numbers, stated as propositions (`...Stmt`) and typeclasses (`class Assume... : Prop`).
No global `axiom` or `sorry` is introduced: each proof consuming an assumption
declares it explicitly and can discharge it via an `instance` as soon as it is proved.
-/

public section

namespace Assumptions

/-- **Euler's theorem (1747 / pub. 1849)** — Form of odd perfect numbers:
`N = p ^ α * m ^ 2` with `p` prime, `gcd(p, m) = 1`, `p ≡ 1 [MOD 4]`, and `α ≡ 1 [MOD 4]`.
Cf. `literature/1849_Euler_Odd-Perfect-Form.md`. -/
abbrev EulerOddPerfectStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n →
    ∃ p α m : ℕ, Nat.Prime p ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ α % 4 = 1 ∧ n = p ^ α * m ^ 2

class AssumeEulerOddPerfect : Prop where
  out : EulerOddPerfectStmt

/-- **Sylvester's theorem (1888)** — No odd perfect number is divisible by `105`.
Cf. `literature/1888_Sylvester_Odd-Perfect-Prime-Factors.md`. -/
abbrev SylvesterNotDvd105Stmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (105 ∣ n)

class AssumeSylvesterNotDvd105 : Prop where
  out : SylvesterNotDvd105Stmt

/-- **Sylvester's theorem (1888)** — Every odd perfect number has at least `5` distinct
prime factors (`ω(n) ≥ 5`).
Cf. `literature/1888_Sylvester_Odd-Perfect-Prime-Factors.md`. -/
abbrev SylvesterOmegaGeFiveStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 5 ≤ omega n

class AssumeSylvesterOmegaGeFive : Prop where
  out : SylvesterOmegaGeFiveStmt

/-- **Dickson's finiteness theorem (1913)** — For every `k ≥ 1`, the set of odd
perfect numbers with exactly `k` distinct prime factors is finite.
Cf. `literature/1913_Dickson_Odd-Perfect-Finiteness.md`. -/
abbrev DicksonFiniteStmt : Prop :=
  ∀ k : ℕ, {n : ℕ | Odd n ∧ Nat.Perfect n ∧ omega n = k}.Finite

class AssumeDicksonFinite : Prop where
  out : DicksonFiniteStmt

/-- **Touchard's (1953) / Holdener's (2002) theorem** — Every odd perfect number satisfies
`n ≡ 1 [MOD 12]` or `n ≡ 9 [MOD 36]`.
Cf. `literature/1953_Touchard-Holdener_Odd-Perfect-Congruences.md`. -/
abbrev TouchardCongruenceStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → n % 12 = 1 ∨ n % 36 = 9

class AssumeTouchardCongruence : Prop where
  out : TouchardCongruenceStmt

/-- **Iannucci's theorem (1999)** — The second largest prime factor of an odd perfect
number exceeds `10 ^ 4`.
Cf. `literature/1999_Iannucci_Prime-Factor-Bounds-P2-P3.md`. -/
abbrev IannucciSecondPrimeStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 4 < nthLargestPrimeFactor n 2

class AssumeIannucciSecondPrime : Prop where
  out : IannucciSecondPrimeStmt

/-- **Iannucci's theorem (2000)** — The third largest prime factor of an odd perfect
number exceeds `100`.
Cf. `literature/1999_Iannucci_Prime-Factor-Bounds-P2-P3.md`. -/
abbrev IannucciThirdPrimeStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 100 < nthLargestPrimeFactor n 3

class AssumeIannucciThirdPrime : Prop where
  out : IannucciThirdPrimeStmt

/-- **Nielsen's theorem (2003)** — Explicit upper bound `n < 2 ^ (4 ^ ω(n))`.
Cf. `literature/2003_Nielsen_Upper-Bound-omega.md`. -/
abbrev NielsenUpperBoundStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → n < 2 ^ (4 ^ omega n)

class AssumeNielsenUpperBound : Prop where
  out : NielsenUpperBoundStmt

/-- **Goto–Ohno theorem (2008)** — The largest prime factor of an odd perfect number
exceeds `10 ^ 8`.
Cf. `literature/2008_Goto-Ohno_Largest-Prime-Factor-Bound.md`. -/
abbrev GotoOhnoLargestPrimeStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 8 < nthLargestPrimeFactor n 1

class AssumeGotoOhnoLargestPrime : Prop where
  out : GotoOhnoLargestPrimeStmt

/-- **Historical statement (erratum `IMP-08`)** — Early formalization intended to capture
Luca–Pomerance (2010), whose inequality direction was inadvertently reversed (`8 * n < rad(n) ^ 3`,
a lower bound that remains open). Retained unchanged per protected-signature discipline (`AGENTS.md`);
the **true** unconditional Luca–Pomerance (2010) and Klurman (2016) upper bounds are proved in
`Strategy.Proofs.RadicalRegimeTight` (`luca_pomerance_perfect_radical_bound`,
`klurman_perfect_radical_bound`).
Cf. `literature/2010_Luca-Pomerance_Perfect-Number-Radical.md`. -/
abbrev LucaPomeranceRadicalStmt : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Odd n → Nat.Perfect n → 8 * n < (radical n) ^ 3

class AssumeLucaPomeranceRadical : Prop where
  out : LucaPomeranceRadicalStmt

/-- **Ochem–Rao theorem (2012)** — Every odd perfect number satisfies `n > 10 ^ 1500`,
`Ω(n) ≥ 101`, and has a prime-power component `p ^ a ‖ n` exceeding `10 ^ 62`.
Cf. `literature/2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md`. -/
abbrev OchemRaoLowerBoundStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n →
    10 ^ 1500 < n ∧
    101 ≤ bigOmega n ∧
    ∃ p ∈ n.primeFactors, 10 ^ 62 < p ^ (n.factorization p)

class AssumeOchemRaoLowerBound : Prop where
  out : OchemRaoLowerBoundStmt

/-- **Acquaah–Konyagin theorem (2012)** — The largest prime factor of an odd perfect
number satisfies `P₁(n) < (3 * n) ^ (1 / 3)`, written without real roots as `P₁(n) ^ 3 < 3 * n`.
Cf. `literature/2012_Acquaah-Konyagin_Largest-Prime-Factor-Upper-Bound.md`. -/
abbrev AcquaahKonyaginUpperBoundStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → (nthLargestPrimeFactor n 1) ^ 3 < 3 * n

class AssumeAcquaahKonyaginUpperBound : Prop where
  out : AcquaahKonyaginUpperBoundStmt

/-- **Nielsen's theorem (2015)** — Every odd perfect number has at least `10` distinct
prime factors (`ω(n) ≥ 10`).
Cf. `literature/2015_Nielsen_Lower-Bound-omega-10.md`. -/
abbrev NielsenOmegaGeTenStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 10 ≤ omega n

class AssumeNielsenOmegaGeTen : Prop where
  out : NielsenOmegaGeTenStmt

/-- **Ochem–Rao theorem (2014a, *Math. Comp.* 83(289), 2435–2439)** — Every odd perfect
number satisfies the linear total-multiplicity bound `Ω(n) ≥ 2 * ω(n) + 51`, which yields
`Ω(m / rad(m)) ≥ 26` and hence `3 ^ 26 ≤ m / rad(m)` when `α = 1`. -/
abbrev OchemRao2014OmegaLinearStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 2 * omega n + 51 ≤ bigOmega n

class AssumeOchemRao2014OmegaLinear : Prop where
  out : OchemRao2014OmegaLinearStmt

/-- **Ochem–Rao theorem (2014b, *Fibonacci Quarterly* 52(3), 215–217)** — If an odd perfect
number satisfies `rad(n) > √n` (written without real roots as `n < (radical n) ^ 2`), then
its Euler prime `p` exceeds `10 ^ 60`. -/
abbrev OchemRao2014RadicalEulerPrimeStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → n < (radical n) ^ 2 →
    ∃ p α m : ℕ, Nat.Prime p ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ α % 4 = 1 ∧
      n = p ^ α * m ^ 2 ∧ 10 ^ 60 < p

class AssumeOchemRao2014RadicalEulerPrime : Prop where
  out : OchemRao2014RadicalEulerPrimeStmt

/-- **Ochem–Rao updated computational bounds** — Extended factor-chain proof-tree bounds
establishing `n > 10 ^ 2200`, `Ω(n) ≥ 121`, and `Ω(n) ≥ 2 * ω(n) + 55` (yielding
`Ω(m / rad(m)) ≥ 28` and `3 ^ 28 ≤ m / rad(m)` when `α = 1`). -/
abbrev OchemRaoUpdatedLowerBoundStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n →
    10 ^ 2200 < n ∧
    121 ≤ bigOmega n ∧
    2 * omega n + 55 ≤ bigOmega n

class AssumeOchemRaoUpdatedLowerBound : Prop where
  out : OchemRaoUpdatedLowerBoundStmt

end Assumptions
