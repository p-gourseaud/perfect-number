module

public import Assumptions.Proofs.Euler

/-!
# Preuve du théorème de Sylvester (1888) : `105 ∤ N`

Démontre `Assumptions.SylvesterNotDvd105Stmt` sans `sorry` à partir de la forme d'Euler
(`Assumptions.Proofs.euler_odd_perfect`) et d'une minoration d'abondance purement sur `ℕ`,
et décharge `Assumptions.AssumeSylvesterNotDvd105`.

Cf. `litterature/1888_Sylvester_Facteurs-premiers-parfaits-impairs.md`.
-/

public section

namespace Assumptions.Proofs

open ArithmeticFunction Finset
open scoped sigma

private theorem sigma_one_prime_pow_succ {q : ℕ} (hq : q.Prime) (k : ℕ) :
    σ 1 (q ^ (k + 1)) = q * σ 1 (q ^ k) + 1 := by
  rw [sigma_one_prime_pow hq (k + 1), sigma_one_prime_pow hq k, sum_range_succ', pow_zero,
    mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']

/-- Monotonie du rapport d'abondance `σ(q ^ a) / q ^ a ≤ σ(q ^ b) / q ^ b` pour `a ≤ b`
(exprimée sans division sur `ℕ`). -/
theorem abundancy_mono_prime_pow {q : ℕ} (hq : q.Prime) {a b : ℕ} (hab : a ≤ b) :
    σ 1 (q ^ a) * q ^ b ≤ σ 1 (q ^ b) * q ^ a := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [sigma_one_prime_pow_succ hq k, pow_succ]
    calc
      σ 1 (q ^ a) * (q ^ k * q) = (σ 1 (q ^ a) * q ^ k) * q := by ring
      _ ≤ (σ 1 (q ^ k) * q ^ a) * q := Nat.mul_le_mul_right q ih
      _ = q * σ 1 (q ^ k) * q ^ a := by ring
      _ ≤ (q * σ 1 (q ^ k) + 1) * q ^ a := Nat.mul_le_mul_right (q ^ a) (Nat.le_succ _)

private theorem self_le_sigma_one {m : ℕ} (hm : 0 < m) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)

private theorem two_le_factorization_of_prime_mod_four_eq_three
    {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (hq : q.Prime)
    (hq4 : q % 4 = 3) (hqdvd : q ∣ n) : 2 ≤ n.factorization q := by
  obtain ⟨p, α, m, hp_prime, _, hp4, _, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have hqp : q ≠ p := by omega
  have hqndvd_p : ¬ (q ∣ p) := fun h ↦
    hqp ((Nat.prime_dvd_prime_iff_eq hq hp_prime).mp h)
  have hqndvd_pα : ¬ (q ∣ p ^ α) := fun h ↦ hqndvd_p (hq.dvd_of_dvd_pow h)
  have hqdvd_m2 : q ∣ m ^ 2 := by
    rw [hn_eq] at hqdvd
    rcases hq.dvd_mul.mp hqdvd with h | h
    · exact absurd h hqndvd_pα
    · exact h
  have hqdvd_m : q ∣ m := hq.dvd_of_dvd_pow hqdvd_m2
  have hq2_dvd_n : q ^ 2 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqdvd_m 2) _
  exact (hq.pow_dvd_iff_le_factorization hperf.2.ne').mp hq2_dvd_n

/-- **Théorème de Sylvester (1888)** : aucun nombre parfait impair n'est divisible par `105`. -/
theorem sylvester_not_dvd_105 : SylvesterNotDvd105Stmt := by
  intro n hodd hperf h105
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have h3dvd : 3 ∣ n := dvd_trans (by decide : 3 ∣ 105) h105
  have h5dvd : 5 ∣ n := dvd_trans (by decide : 5 ∣ 105) h105
  have h7dvd : 7 ∣ n := dvd_trans (by decide : 7 ∣ 105) h105
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have he3 : 2 ≤ n.factorization 3 :=
    two_le_factorization_of_prime_mod_four_eq_three hodd hperf hp3 rfl h3dvd
  have he5 : 1 ≤ n.factorization 5 := by
    have : 5 ^ 1 ∣ n := by simpa using h5dvd
    exact (hp5.pow_dvd_iff_le_factorization hn0).mp this
  have he7 : 2 ≤ n.factorization 7 :=
    two_le_factorization_of_prime_mod_four_eq_three hodd hperf hp7 rfl h7dvd
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp3, h3dvd, hn0⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp5, h5dvd, hn0⟩
  have h7mem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp7, h7dvd, hn0⟩
  let T : Finset ℕ := {3, 5, 7}
  have hT_sub : T ⊆ n.primeFactors := by
    intro x hx
    simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  let r : ℕ := ∏ q ∈ n.primeFactors \ T, q ^ n.factorization q
  have hr_pos : 0 < r := Finset.prod_pos fun q hq ↦
    pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).pos _
  have hn_split : n = 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7 * r := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_sdiff hT_sub]
    dsimp only [T, r]
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    ring
  have hsigma_split :
      σ 1 n =
        σ 1 (3 ^ n.factorization 3) * σ 1 (5 ^ n.factorization 5) *
          σ 1 (7 ^ n.factorization 7) * σ 1 r := by
    rw [sigma_one_eq_prod_primeFactors hn0, ← Finset.prod_sdiff hT_sub]
    have hsigma_r : σ 1 r = ∏ q ∈ n.primeFactors \ T, σ 1 (q ^ n.factorization q) := by
      dsimp only [r]
      exact isMultiplicative_sigma.map_prod (fun q ↦ q ^ n.factorization q) (n.primeFactors \ T)
        fun p hp q hq hpq ↦
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)
            (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)).mpr hpq).pow _ _
    rw [← hsigma_r]
    dsimp only [T]
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    ring
  have hσ3 : σ 1 (3 ^ 2) = 13 := by rw [sigma_one_prime_pow hp3]; decide
  have hσ5 : σ 1 (5 ^ 1) = 6 := by rw [sigma_one_prime_pow hp5]; decide
  have hσ7 : σ 1 (7 ^ 2) = 57 := by rw [sigma_one_prime_pow hp7]; decide
  have hI3 : 13 * 3 ^ n.factorization 3 ≤ σ 1 (3 ^ n.factorization 3) * 9 := by
    have h := abundancy_mono_prime_pow hp3 he3
    rw [hσ3] at h
    exact h
  have hI5 : 6 * 5 ^ n.factorization 5 ≤ σ 1 (5 ^ n.factorization 5) * 5 := by
    have h := abundancy_mono_prime_pow hp5 he5
    rw [hσ5] at h
    exact h
  have hI7 : 57 * 7 ^ n.factorization 7 ≤ σ 1 (7 ^ n.factorization 7) * 49 := by
    have h := abundancy_mono_prime_pow hp7 he7
    rw [hσ7] at h
    exact h
  have hIr : r ≤ σ 1 r := self_le_sigma_one hr_pos
  have hmul :
      (13 * 3 ^ n.factorization 3) * (6 * 5 ^ n.factorization 5) *
        (57 * 7 ^ n.factorization 7) * r ≤
      (σ 1 (3 ^ n.factorization 3) * 9) * (σ 1 (5 ^ n.factorization 5) * 5) *
        (σ 1 (7 ^ n.factorization 7) * 49) * σ 1 r :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hI3 hI5) hI7) hIr
  have hsigma : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hfinal : 4446 * n ≤ 4410 * n := by
    have hL :
        (13 * 3 ^ n.factorization 3) * (6 * 5 ^ n.factorization 5) *
          (57 * 7 ^ n.factorization 7) * r = 4446 * n := by
      conv_rhs => rw [hn_split]
      ring
    have hR :
        (σ 1 (3 ^ n.factorization 3) * 9) * (σ 1 (5 ^ n.factorization 5) * 5) *
          (σ 1 (7 ^ n.factorization 7) * 49) * σ 1 r = 4410 * n := by
      calc
        (σ 1 (3 ^ n.factorization 3) * 9) * (σ 1 (5 ^ n.factorization 5) * 5) *
            (σ 1 (7 ^ n.factorization 7) * 49) * σ 1 r
          = 2205 * (σ 1 (3 ^ n.factorization 3) * σ 1 (5 ^ n.factorization 5) *
              σ 1 (7 ^ n.factorization 7) * σ 1 r) := by ring
        _ = 2205 * σ 1 n := by rw [← hsigma_split]
        _ = 2205 * (2 * n) := by rw [hsigma]
        _ = 4410 * n := by ring
    rw [← hL, ← hR]
    exact hmul
  omega

/-- Décharge automatique de `AssumeSylvesterNotDvd105`. -/
instance : AssumeSylvesterNotDvd105 := ⟨sylvester_not_dvd_105⟩

end Assumptions.Proofs
