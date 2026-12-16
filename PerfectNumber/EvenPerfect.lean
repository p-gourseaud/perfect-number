module

public import Mathlib.Data.Set.Finite.Basic
public import PerfectNumber.Basic

/-!
# Nombres parfaits pairs

Volet dédié à l'étude de l'infinité des nombres parfaits pairs et de son équivalence
avec l'infinité des nombres premiers de Mersenne.
-/

public section

namespace PerfectNumber

/-- Application qui associe à `p` le candidat nombre parfait pair `2 ^ (p - 1) * (2 ^ p - 1)`. -/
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

/-- L'infinité des nombres parfaits pairs équivaut à l'infinité des nombres premiers de Mersenne. -/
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

/-- **Conjecture (problème ouvert)** : il existe une infinité de nombres parfaits pairs. -/
theorem infinite_even_perfect : {n : ℕ | Even n ∧ Nat.Perfect n}.Infinite := by
  sorry

end PerfectNumber
