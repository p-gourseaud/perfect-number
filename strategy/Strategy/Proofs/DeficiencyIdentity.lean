module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Strategy.CanonicalForm

/-!
# Deficiency identity for an odd perfect number

With `m` the square root of the even-exponent part and `d = P.index = s * u ^ 2 = gcd(m², σ(m²))`:
`σ(m ^ 2) + d * σ(p ^ (α - 1)) = 2 * m ^ 2`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset
open scoped sigma

/-- `σ 1 (p ^ (k + 1)) = σ 1 (p ^ k) + p ^ (k + 1)` for a prime `p`. -/
theorem sigma_one_prime_pow_succ_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ (k + 1)) = σ 1 (p ^ k) + p ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, sum_range_succ _ (k + 1)]

/-- **Deficiency identity**: `σ(m ^ 2) + d * σ(p ^ (α - 1)) = 2 * m ^ 2`, `d = gcd(m², σ(m²))`. -/
theorem deficiency_identity {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) + P.index * σ 1 (P.p ^ (P.α - 1)) = 2 * P.m ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, P.α = k + 1 := ⟨P.α - 1, by have := P.hα4; omega⟩
  have hsm := P.hsigma_m
  have hsp := P.hsigma_p
  have h1 := sigma_one_prime_pow_succ_eq P.hp_prime k
  rw [hk, Nat.add_sub_cancel]
  rw [hk] at hsm
  have h2 : σ 1 (P.p ^ k) + P.p ^ (k + 1) = 2 * P.s * P.v ^ 2 := by
    rw [← hsp, hk, h1]
  have hm : P.m = P.s * P.u * P.v := rfl
  have hi : P.index = P.s * P.u ^ 2 := rfl
  rw [hsm, hi, hm]
  calc P.p ^ (k + 1) * P.s * P.u ^ 2 + P.s * P.u ^ 2 * σ 1 (P.p ^ k)
      = P.s * P.u ^ 2 * (σ 1 (P.p ^ k) + P.p ^ (k + 1)) := by ring
    _ = 2 * (P.s * P.u * P.v) ^ 2 := by rw [h2]; ring

end Strategy.Proofs
