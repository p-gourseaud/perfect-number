module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Helper Definitions for the Literature Assumptions

Standard arithmetic functions (`omega`, `bigOmega`, `radical`, `nthLargestPrimeFactor`)
and formalization of *spoof* factorizations (with Lean verification of Descartes' *spoof*).
-/

public section

namespace Assumptions

/-- Number of distinct prime factors `ω(n)` of a natural number `n`. -/
@[expose] def omega (n : ℕ) : ℕ :=
  n.primeFactors.card

/-- Total number of prime factors with multiplicity `Ω(n)`. -/
@[expose] def bigOmega (n : ℕ) : ℕ :=
  n.primeFactorsList.length

/-- Radical `rad(n) = ∏_{p ∣ n} p` of a natural number `n`. -/
@[expose] def radical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- `k`-th largest distinct prime factor of `n` (`1`-indexed:
`k = 1` gives `P₁(n)`, `k = 2` gives `P₂(n)`, `k = 3` gives `P₃(n)`).
Returns `0` if `n` has strictly fewer than `k` distinct prime factors. -/
@[expose] def nthLargestPrimeFactor (n k : ℕ) : ℕ :=
  if k = 0 then 0
  else (n.primeFactors.sort (· ≥ ·)).getD (k - 1) 0

/-- Formal *spoof* factorization: list of `(base, exponent)` pairs in `ℤ × ℕ`.
The bases are assumed neither prime, nor distinct, nor positive. -/
abbrev SpoofFactorization := List (ℤ × ℕ)

/-- Integer value `∏ bᵢ ^ eᵢ` associated with a formal *spoof* factorization. -/
@[expose] def spoofValue (F : SpoofFactorization) : ℤ :=
  (F.map fun ⟨b, e⟩ ↦ b ^ e).prod

/-- Formal sum-of-divisors function `σ̃(F) = ∏ ∑_{j=0}^{eᵢ} bᵢ ^ j`. -/
@[expose] def spoofSigma (F : SpoofFactorization) : ℤ :=
  (F.map fun ⟨b, e⟩ ↦ ((List.range (e + 1)).map fun j ↦ b ^ j).sum).prod

/-- A formal factorization `F` is *spoof perfect* if `σ̃(F) = 2 * spoofValue F`. -/
@[expose] def IsSpoofPerfect (F : SpoofFactorization) : Prop :=
  spoofSigma F = 2 * spoofValue F

/-- Historical example of René Descartes (1638):
`3² · 7² · 11² · 13² · 22021¹` (with composite `22021 = 19² · 61`) is an odd
*spoof* perfect factorization. -/
@[expose] def descartesSpoof : SpoofFactorization :=
  [(3, 2), (7, 2), (11, 2), (13, 2), (22021, 1)]

/-- Direct Lean verification that Descartes' *spoof* satisfies `σ̃(F) = 2F`. -/
theorem descartesSpoof_isSpoofPerfect : IsSpoofPerfect descartesSpoof := by
  unfold IsSpoofPerfect
  decide

end Assumptions
