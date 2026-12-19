module

public import Mathlib.Data.Set.Finite.Basic
public import PerfectNumber.Basic

/-!
# Even Perfect Numbers

Part dedicated to the study of the infinitude of even perfect numbers and its equivalence
with the infinitude of Mersenne primes.
-/

public section

namespace PerfectNumber

/-- Map assigning to `p` the candidate even perfect number `2 ^ (p - 1) * (2 ^ p - 1)`. -/
def evenPerfectOfExponent (p : ℕ) : ℕ :=
  2 ^ (p - 1) * mersenne p

private theorem strictMonoOn_evenPerfectOfExponent :
    StrictMonoOn evenPerfectOfExponent {p : ℕ | 1 ≤ p} := by
  intro a ha b hb hab
  unfold evenPerfectOfExponent
  have hpow : 2 ^ (a - 1) < 2 ^ (b - 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.sub_lt_sub_right ha hab)
  have hmers : mersenne a < mersenne b := strictMono_mersenne hab
  exact Nat.mul_lt_mul_of_lt_of_lt hpow hmers

private theorem image_mersenne_primes_eq_even_perfect :
    evenPerfectOfExponent '' {p : ℕ | Nat.Prime (mersenne p)} =
      {n : ℕ | Even n ∧ Nat.Perfect n} := by
  ext n
  simp only [Set.mem_image, Set.mem_ofPred_eq, euclid_euler]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_zero (by simpa [mersenne] using hp)
    refine ⟨p - 1, ?_, ?_⟩
    · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0)]
    · unfold evenPerfectOfExponent
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0)]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k + 1, hk, rfl⟩

/-- The infinitude of even perfect numbers is equivalent to the infinitude of Mersenne primes. -/
theorem infinite_even_perfect_iff_infinite_mersenne_primes :
    {n : ℕ | Even n ∧ Nat.Perfect n}.Infinite ↔
      {p : ℕ | Nat.Prime (mersenne p)}.Infinite := by
  rw [← image_mersenne_primes_eq_even_perfect]
  constructor
  · exact Set.Infinite.of_image evenPerfectOfExponent
  · intro hinf
    refine hinf.image ?_
    intro a ha b hb hab
    have ha1 : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      subst ha0
      exact Nat.not_prime_zero (by simpa [mersenne] using ha)
    have hb1 : 1 ≤ b := by
      by_contra h
      have hb0 : b = 0 := by omega
      subst hb0
      exact Nat.not_prime_zero (by simpa [mersenne] using hb)
    exact strictMonoOn_evenPerfectOfExponent.injOn ha1 hb1 hab

/-- **Conjecture (open problem)**: there exist infinitely many even perfect numbers. -/
theorem infinite_even_perfect : {n : ℕ | Even n ∧ Nat.Perfect n}.Infinite := by
  sorry

end PerfectNumber
