module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic
public import PerfectNumber.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even Perfect Numbers and Elementary Properties of Perfect Numbers

Part dedicated to:
- the equivalence between the infinitude of even perfect numbers and the infinitude
  of Mersenne primes (`infinite_even_perfect_iff_infinite_mersenne_primes`);
- classical elementary corollaries of the Euclid–Euler theorem (triangular form,
  last digit `6` or `8`, congruence `≡ 1 [MOD 9]` for `n > 6`, representation as a
  sum of consecutive odd cubes, certified examples `496`, `8128`, `33550336`);
- universal elementary properties of all perfect numbers (`perfect_not_square`,
  `sum_inv_divisors_eq_two`).
-/

public section

namespace PerfectNumber

open ArithmeticFunction Finset
open scoped sigma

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

/-- `496` is a perfect number (3rd even perfect number, `k = 4`). -/
theorem perfect_496 : Nat.Perfect 496 := by
  have h := perfect_two_pow_mul_mersenne_of_prime 4 (by norm_num [mersenne])
  simpa [mersenne] using h

/-- `8128` is a perfect number (4th even perfect number, `k = 6`). -/
theorem perfect_8128 : Nat.Perfect 8128 := by
  have h := perfect_two_pow_mul_mersenne_of_prime 6 (by norm_num [mersenne])
  simpa [mersenne] using h

/-- `33550336` is a perfect number (5th even perfect number, `k = 12`). -/
theorem perfect_33550336 : Nat.Perfect 33550336 := by
  have h := perfect_two_pow_mul_mersenne_of_prime 12 (by norm_num [mersenne])
  simpa [mersenne] using h

private theorem even_of_mersenne_prime_gt_one {k : ℕ} (hk : 1 < k)
    (hpr : Nat.Prime (mersenne (k + 1))) : Even k := by
  rcases Nat.even_or_odd k with hev | ⟨m, rfl⟩
  · exact hev
  · exfalso
    have hm : 2 ≤ m + 1 := by omega
    have hfac : mersenne (2 * m + 1 + 1) = (2 ^ (m + 1) - 1) * (2 ^ (m + 1) + 1) := by
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (2 * m + 2) := Nat.one_le_pow _ _ (by decide)
      have hpow : 2 ^ (2 * m + 2) = 2 ^ (m + 1) * 2 ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      have hz : ((2 ^ (2 * m + 2) - 1 : ℕ) : ℤ) =
          (((2 ^ (m + 1) - 1) * (2 ^ (m + 1) + 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
        have hpowZ : (2 : ℤ) ^ (2 * m + 2) = (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m + 1) := by
          exact_mod_cast hpow
        rw [hpowZ]
        ring
      exact_mod_cast hz
    have ha : 2 ≤ 2 ^ (m + 1) - 1 := by
      have : 4 ≤ 2 ^ (m + 1) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hm)
      omega
    have hb : 2 ≤ 2 ^ (m + 1) + 1 := by
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    have hmul : (2 ^ (m + 1) - 1) * (2 ^ (m + 1) + 1) = mersenne (2 * m + 1 + 1) := hfac.symm
    rcases hpr.eq_one_or_self_of_dvd (2 ^ (m + 1) - 1) ⟨2 ^ (m + 1) + 1, hmul.symm⟩ with h1 | hself
    · omega
    · have hlt : 2 ^ (m + 1) - 1 < (2 ^ (m + 1) - 1) * (2 ^ (m + 1) + 1) :=
        lt_mul_of_one_lt_right (by omega) (by omega)
      omega

/-- Every even perfect number is a triangular number `k * (k + 1) / 2`. -/
theorem even_perfect_is_triangular {n : ℕ} (hev : Even n) (hperf : Nat.Perfect n) :
    ∃ m : ℕ, n = m * (m + 1) / 2 := by
  obtain ⟨k, _, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect hev hperf
  refine ⟨mersenne (k + 1), ?_⟩
  have hm1 : mersenne (k + 1) + 1 = 2 * 2 ^ k := by
    rw [succ_mersenne, pow_succ']
  rw [hm1, mul_comm (mersenne (k + 1)) (2 * 2 ^ k), mul_assoc,
    Nat.mul_div_cancel_left _ (by decide)]

private theorem two_pow_four_mul_mod_ten (q : ℕ) : 2 ^ (4 * q + 2) % 10 = 4 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h : 2 ^ (4 * (q + 1) + 2) = 2 ^ (4 * q + 2) * 16 := by
      rw [show 4 * (q + 1) + 2 = (4 * q + 2) + 4 by omega, pow_add]; norm_num
    rw [h, Nat.mul_mod, ih]

private theorem two_pow_four_mul_pos_mod_ten {q : ℕ} (hq : 1 ≤ q) : 2 ^ (4 * q) % 10 = 6 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h : 2 ^ (4 * (r + 1)) = 2 ^ (4 * r + 2) * 4 := by
    rw [show 4 * (r + 1) = (4 * r + 2) + 2 by omega, pow_add]; norm_num
  rw [h, Nat.mul_mod, two_pow_four_mul_mod_ten]

/-- Every even perfect number ends in `6` or `8` in base `10`. -/
theorem even_perfect_mod_ten {n : ℕ} (hev : Even n) (hperf : Nat.Perfect n) :
    n % 10 = 6 ∨ n % 10 = 8 := by
  obtain ⟨k, hpr, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect hev hperf
  by_cases hk1 : k ≤ 1
  · have hk_ne0 : k ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_one (by simpa [mersenne] using hpr)
    have hk_eq : k = 1 := by omega
    subst hk_eq
    left
    decide
  · obtain ⟨m, hm_eq⟩ := even_of_mersenne_prime_gt_one (by omega) hpr
    have hm1 : 1 ≤ m := by omega
    have hk_eq : k = 2 * m := by omega
    rw [hk_eq]
    rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq1 : 1 ≤ q := by omega
      have h2m : 2 * m = 4 * q := by omega
      rw [h2m]
      have hpow10 : 2 ^ (4 * q) % 10 = 6 := two_pow_four_mul_pos_mod_ten hq1
      have hmers_pos : 1 ≤ 2 ^ (4 * q + 1) := Nat.one_le_pow _ _ (by decide)
      have hpow_next : 2 ^ (4 * q + 1) % 10 = 2 := by
        rw [pow_succ, Nat.mul_mod, hpow10]
      have hmers_mod : mersenne (4 * q + 1) % 10 = 1 := by
        unfold mersenne
        omega
      left
      rw [Nat.mul_mod, hpow10, hmers_mod]
    · have h2m : 2 * m = 4 * q + 2 := by omega
      rw [h2m]
      have hpow10 : 2 ^ (4 * q + 2) % 10 = 4 := two_pow_four_mul_mod_ten q
      have hmers_pos : 1 ≤ 2 ^ (4 * q + 3) := Nat.one_le_pow _ _ (by decide)
      have hpow_next : 2 ^ (4 * q + 3) % 10 = 8 := by
        rw [show 4 * q + 3 = (4 * q + 2) + 1 by omega, pow_succ, Nat.mul_mod, hpow10]
      have hmers_mod : mersenne (4 * q + 3) % 10 = 7 := by
        unfold mersenne
        omega
      right
      rw [Nat.mul_mod, hpow10, hmers_mod]

private theorem four_pow_mod_nine (m : ℕ) :
    4 ^ m % 9 = 1 ∨ 4 ^ m % 9 = 4 ∨ 4 ^ m % 9 = 7 := by
  induction m with
  | zero => left; decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h]
    · right; left; decide
    · right; right; decide
    · left; decide

/-- Every even perfect number strictly greater than `6` satisfies `n ≡ 1 [MOD 9]`. -/
theorem even_perfect_mod_nine {n : ℕ} (hev : Even n) (hperf : Nat.Perfect n) (h6 : 6 < n) :
    n % 9 = 1 := by
  obtain ⟨k, hpr, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect hev hperf
  have hk_gt1 : 1 < k := by
    by_contra hle
    have hk_ne0 : k ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_one (by simpa [mersenne] using hpr)
    have hk_eq : k = 1 := by omega
    subst hk_eq
    norm_num [mersenne] at h6
  obtain ⟨m, hm_eq⟩ := even_of_mersenne_prime_gt_one hk_gt1 hpr
  have hk_eq : k = 2 * m := by omega
  rw [hk_eq]
  have h2k : 2 ^ (2 * m) = 4 ^ m := by
    rw [pow_mul]; norm_num
  have hmers_pos : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_pow _ _ (by decide)
  have hpow_next : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ', h2k]
  rw [h2k, Nat.mul_mod]
  unfold mersenne
  rw [hpow_next]
  rcases four_pow_mod_nine m with h | h | h
  · rw [h]
    have hsub : (2 * 4 ^ m - 1) % 9 = 1 := by omega
    rw [hsub]
  · rw [h]
    have hsub : (2 * 4 ^ m - 1) % 9 = 7 := by omega
    rw [hsub]
  · rw [h]
    have hsub : (2 * 4 ^ m - 1) % 9 = 4 := by omega
    rw [hsub]

private theorem sum_odd_cubes_add_sq (r : ℕ) :
    (∑ i ∈ Finset.range r, (2 * i + 1) ^ 3) + r ^ 2 = 2 * r ^ 4 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    linarith [ih, show (2 * r + 1) ^ 3 + (r + 1) ^ 2 + 2 * r ^ 4 =
      r ^ 2 + 2 * (r + 1) ^ 4 by ring]

/-- Every even perfect number `n > 6` is a sum of consecutive odd cubes:
`n = ∑_{i=0}^{r-1} (2i + 1)^3` with `r = 2 ^ ((p - 1) / 2)`. -/
theorem even_perfect_sum_odd_cubes {n : ℕ} (hev : Even n) (hperf : Nat.Perfect n) (h6 : 6 < n) :
    ∃ r : ℕ, 1 ≤ r ∧ ∑ i ∈ Finset.range r, (2 * i + 1) ^ 3 = n := by
  obtain ⟨k, hpr, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect hev hperf
  have hk_gt1 : 1 < k := by
    by_contra hle
    have hk_ne0 : k ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_one (by simpa [mersenne] using hpr)
    have hk_eq : k = 1 := by omega
    subst hk_eq
    norm_num [mersenne] at h6
  obtain ⟨m, hm_eq⟩ := even_of_mersenne_prime_gt_one hk_gt1 hpr
  have hk_eq : k = 2 * m := by omega
  refine ⟨2 ^ m, Nat.one_le_pow _ _ (by decide), ?_⟩
  have hsum := sum_odd_cubes_add_sq (2 ^ m)
  have hr2 : (2 ^ m) ^ 2 = 2 ^ k := by rw [← pow_mul, mul_comm, hk_eq]
  have hr4 : 2 * (2 ^ m) ^ 4 = 2 ^ k * 2 ^ (k + 1) := by
    calc 2 * (2 ^ m) ^ 4 = 2 * 2 ^ (m * 4) := by rw [← pow_mul]
      _ = 2 * 2 ^ (4 * m) := by rw [mul_comm m 4]
      _ = 2 ^ (2 * m) * 2 ^ (2 * m + 1) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
      _ = 2 ^ k * 2 ^ (k + 1) := by rw [hk_eq]
  have hn_add : 2 ^ k * mersenne (k + 1) + 2 ^ k = 2 ^ k * 2 ^ (k + 1) := by
    calc 2 ^ k * mersenne (k + 1) + 2 ^ k = 2 ^ k * (mersenne (k + 1) + 1) := by ring
      _ = 2 ^ k * 2 ^ (k + 1) := by rw [succ_mersenne]
  rw [hr2, hr4] at hsum
  omega

private theorem odd_sigma_prime_pow_two_mul {q : ℕ} (hq : q.Prime) (e : ℕ) :
    Odd (σ 1 (q ^ (2 * e))) := by
  rw [sigma_apply_prime_pow hq]
  simp only [mul_one]
  induction e with
  | zero =>
    simp only [mul_zero, Nat.reduceAdd, Finset.sum_range_one]
    exact odd_one
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hev : Even (q ^ (2 * e + 1) + q ^ (2 * e + 1 + 1)) := by
      have hfac : q ^ (2 * e + 1) + q ^ (2 * e + 1 + 1) = q ^ (2 * e + 1) * (1 + q) := by
        rw [pow_succ]; ring
      rw [hfac]
      rcases Nat.even_or_odd q with hq_ev | hq_od
      · exact (hq_ev.pow_of_ne_zero (by omega)).mul_right _
      · exact Even.mul_left (by simpa [add_comm] using hq_od.add_odd odd_one) _
    exact ih.add_even hev

/-- No perfect number (even or odd) is a perfect square. -/
theorem perfect_not_square {n : ℕ} (hperf : Nat.Perfect n) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    exact hperf.2.ne' (by simp)
  have hsq_ne0 : r * r ≠ 0 := mul_ne_zero hr_ne0 hr_ne0
  have hσ_even : Even (σ 1 (r * r)) := by
    rw [sigma_one_apply, (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf]
    exact even_two_mul _
  have hσ_odd : Odd (σ 1 (r * r)) := by
    have hprod : σ 1 (r * r) =
        ∏ q ∈ (r * r).primeFactors, σ 1 (q ^ (r * r).factorization q) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hsq_ne0]
      rw [Finsupp.prod]
      have hsup : (r * r).factorization.support = (r * r).primeFactors :=
        Nat.support_factorization (r * r)
      rw [hsup]
      exact isMultiplicative_sigma.map_prod (fun q ↦ q ^ (r * r).factorization q)
        (r * r).primeFactors
        (fun a ha b hb hab ↦
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
            (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _)
    rw [hprod]
    refine Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one ?_
    intro q hq
    have hfac : (r * r).factorization q = 2 * r.factorization q := by
      rw [Nat.factorization_mul hr_ne0 hr_ne0, add_apply, two_mul]
    rw [hfac]
    exact odd_sigma_prime_pow_two_mul (Nat.prime_of_mem_primeFactors hq) _
  exact (Nat.not_even_iff_odd.mpr hσ_odd) hσ_even

/-- Harmonic characterization of perfect numbers: `∑_{d ∣ n} 1 / d = 2` in `ℚ`. -/
theorem sum_inv_divisors_eq_two {n : ℕ} (hperf : Nat.Perfect n) :
    ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ) = 2 := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  apply mul_left_cancel₀ hn_ne
  rw [Finset.mul_sum]
  have hterm : ∀ d ∈ n.divisors, (n : ℚ) * ((1 : ℚ) / (d : ℚ)) = ((n / d : ℕ) : ℚ) := by
    intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    rw [mul_one_div, div_eq_iff hd_ne, ← Nat.cast_mul, Nat.div_mul_cancel hd_dvd]
  have hbij : ∑ d ∈ n.divisors, n / d = ∑ d ∈ n.divisors, d := by
    refine Finset.sum_nbij (fun d ↦ n / d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn_pos.ne'⟩
    · intro a ha b hb hab
      have h1 : n / (n / a) = a := Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hn_pos.ne'
      have h2 : n / (n / b) = b := Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hn_pos.ne'
      dsimp only at hab
      rw [← h1, hab, h2]
    · intro d hd
      refine ⟨n / d,
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn_pos.ne'⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn_pos.ne'⟩
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, hbij,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf]
  push_cast
  ring

/-- **Conjecture (open problem)**: there exist infinitely many even perfect numbers. -/
theorem infinite_even_perfect : {n : ℕ | Even n ∧ Nat.Perfect n}.Infinite := by
  sorry

end PerfectNumber
