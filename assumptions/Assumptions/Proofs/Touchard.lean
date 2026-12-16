module

public import Assumptions.Proofs.Euler

/-!
# Preuve du théorème de Touchard (1953) via la méthode de Holdener (2002)

Démontre `Assumptions.TouchardCongruenceStmt` sans `sorry` à partir de la forme d'Euler
(`Assumptions.Proofs.euler_odd_perfect`) et décharge `Assumptions.AssumeTouchardCongruence`.

Cf. `litterature/1953_Touchard-Holdener_Congruences-parfaits-impairs.md`.
-/

public section

namespace Assumptions.Proofs

open ArithmeticFunction
open scoped sigma

/-- **Théorème de Touchard (1953) / preuve élémentaire de Holdener (2002)** :
tout nombre parfait impair vérifie `n ≡ 1 [MOD 12]` ou `n ≡ 9 [MOD 36]`. -/
theorem touchard_congruence : TouchardCongruenceStmt := by
  intro n hodd hperf
  obtain ⟨p, α, m, hp_prime, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have hpos : 0 < n := hperf.2
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with hmev | hmod
    · exfalso
      have h2m : 2 ∣ m := even_iff_two_dvd.mp hmev
      have h2n : 2 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow h2m (by decide)) _
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    · exact hmod
  have hn4 : n % 4 = 1 := by
    have hpα4 : p ^ α % 4 = 1 := by
      rw [Nat.pow_mod, hp4, one_pow]
      rfl
    have hm2_4 : m ^ 2 % 4 = 1 := by
      have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
      rw [sq, Nat.mul_mod]
      have : m % 4 = 1 ∨ m % 4 = 3 := by omega
      rcases this with h1 | h3
      · simp [h1]
      · simp [h3]
    rw [hn_eq, Nat.mul_mod, hpα4, hm2_4]
  by_cases h3 : 3 ∣ n
  · right
    have hp_ne3 : p ≠ 3 := by omega
    have h3ndvd_p : ¬ (3 ∣ p) := by
      intro h3p
      have h3eq := (Nat.prime_dvd_prime_iff_eq (by decide) hp_prime).mp h3p
      exact hp_ne3 h3eq.symm
    have h3ndvd_pα : ¬ (3 ∣ p ^ α) := fun h ↦
      h3ndvd_p ((Nat.prime_three.dvd_of_dvd_pow) h)
    have h3dvd_m2 : 3 ∣ m ^ 2 := by
      rw [hn_eq] at h3
      rcases Nat.prime_three.dvd_mul.mp h3 with h | h
      · exact absurd h h3ndvd_pα
      · exact h
    have h3dvd_m : 3 ∣ m := Nat.prime_three.dvd_of_dvd_pow h3dvd_m2
    have h9dvd_n : 9 ∣ n := by
      rw [hn_eq]
      have h9m2 : 9 ∣ m ^ 2 := by
        rcases h3dvd_m with ⟨k, rfl⟩
        exact ⟨k ^ 2, by ring⟩
      exact dvd_mul_of_dvd_right h9m2 _
    have hn9 : n % 9 = 0 := Nat.mod_eq_zero_of_dvd h9dvd_n
    omega
  · left
    have hα_pos : α ≠ 0 := by omega
    have hp3_ne0 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have h3n : 3 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow h3p hα_pos) _
      exact h3 h3n
    have hp3_ne2 : p % 3 ≠ 2 := by
      intro h2
      have h3_p1 : 3 ∣ p + 1 := by omega
      have hα_odd : Odd α := Nat.odd_iff.mpr (by omega)
      have h_p1_dvd : p + 1 ∣ σ 1 (p ^ α) :=
        one_add_dvd_sigma_one_prime_pow_of_odd hp_prime hα_odd
      have hsigma : σ 1 n = 2 * n := by
        rw [sigma_one_apply]
        exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
      have hcop_pow : Nat.Coprime (p ^ α) (m ^ 2) := hcop.pow α 2
      have hsigma_mul : σ 1 n = σ 1 (p ^ α) * σ 1 (m ^ 2) := by
        rw [hn_eq]
        exact isMultiplicative_sigma.map_mul_of_coprime hcop_pow
      have h3_2n : 3 ∣ 2 * n := by
        rw [← hsigma, hsigma_mul]
        exact dvd_mul_of_dvd_left (dvd_trans h3_p1 h_p1_dvd) _
      have h3n : 3 ∣ n := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_2n
      exact h3 h3n
    have hp3 : p % 3 = 1 := by omega
    have hm3_ne0 : m % 3 ≠ 0 := by
      intro h0
      have h3m : 3 ∣ m := Nat.dvd_of_mod_eq_zero h0
      have h3n : 3 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _
      exact h3 h3n
    have hn3 : n % 3 = 1 := by
      have hpα3 : p ^ α % 3 = 1 := by
        rw [Nat.pow_mod, hp3, one_pow]
        rfl
      have hm2_3 : m ^ 2 % 3 = 1 := by
        rw [sq, Nat.mul_mod]
        have : m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases this with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [hn_eq, Nat.mul_mod, hpα3, hm2_3]
    omega

/-- Décharge automatique de `AssumeTouchardCongruence`. -/
instance : AssumeTouchardCongruence := ⟨touchard_congruence⟩

end Assumptions.Proofs
