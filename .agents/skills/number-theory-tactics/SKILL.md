---
name: number-theory-tactics
description: >-
  Practical tactic patterns for natural-number arithmetic, divisor sums, parity,
  prime factorizations, and congruences in Lean 4 + Mathlib v4.37.0. Use when stuck
  on ℕ subtraction, sigma multiplicativity, Mersenne numbers, or odd/even perfect number proofs.
---

# Number Theory Tactics

Use this skill when proving arithmetic or number-theory goals in `PerfectNumber/`.

## Reference
- Detailed API inventory and partial-result ideas: [04-number-theory-mathlib.md](../../../docs/04-number-theory-mathlib.md).
- General tactic guidelines: [03-proof-engineering.md](../../../docs/03-proof-engineering.md).

## Playbook

1. **Divisor sums (`σ 1`)**:
   - Open `ArithmeticFunction` and `open scoped sigma`.
   - Switch between `Nat.Perfect n` and `σ 1 n = 2 * n` via `Nat.perfect_iff_sum_divisors_eq_two_mul` and `← sigma_one_apply`.
   - Split products of coprime factors with `isMultiplicative_sigma.map_mul_of_coprime`.
2. **Extracting powers of 2 & parity**:
   - Use `Nat.even_or_odd`, `even_iff_two_dvd`, and `Odd.coprime_two_right`.
   - For factoring `n = 2 ^ k * m` with `m` odd, use `multiplicity 2 n` and `pow_multiplicity_dvd` (pattern already used in `PerfectNumber/Basic.lean`).
3. **Avoiding `ℕ` truncated subtraction pitfalls**:
   - Prefer `k + 1` parameterization over `p - 1` whenever possible.
   - Eliminate `p - 1` using `Nat.sub_add_cancel` once `1 ≤ p` is proved.
   - Use `omega` for linear inequalities and modulo arithmetic on `ℕ`, or `zify` to move an algebraic subtraction into `ℤ` before applying `ring` or `linarith`.
4. **Prime factorizations & valuations**:
   - Use `Nat.factorization` (`Finsupp`) for products over `n.primeFactors` (`Nat.factorization_prod_pow_eq_self`).
   - Use `padicValNat` or `multiplicity` for `p`-adic valuations, and `ZMod` or `Nat.ModEq` for congruences (`mod 4`, `mod 8`, `mod 9`).
5. **Positivity & concrete checks**:
   - Close `0 < ...` and `... ≠ 0` side goals with `by positivity`.
   - Close small concrete numeric facts with `by decide` or `by norm_num` (avoid `native_decide`).
