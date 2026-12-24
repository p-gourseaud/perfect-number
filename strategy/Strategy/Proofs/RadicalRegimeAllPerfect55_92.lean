module

public import Strategy.Proofs.RadicalRegimeCore
public import Strategy.Proofs.RadicalRegimeWorldRecord55_92
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Track 4 — All-Perfect `55/92` World-Record Radical Bounds & Exact Sharpness

Extends the unconditional odd-perfect world record `(radical n) ^ 92 < n ^ 55`
(`Strategy.Proofs.RadicalRegimeWorldRecord55_92`) to **ALL perfect numbers** (even and odd),
completely closing the scope gap against Bradley Arthur Taylor's December 2026 Lean 4 bound
(`rad(n)^122 ≤ 2^100049 · n^73`) with strictly better exponent (`55/92 < 73/122`), smaller
denominator (`92 < 122`), and optimal explicit constants:

1. **`perfect_radical_pow_ninetytwo_lt_pow_fiftyfive_of_gt_8128`**:
   Every perfect number `n > 8128` (even or odd) satisfies `(radical n) ^ 92 < n ^ 55`.
2. **`perfect_radical_pow_ninetytwo_lt_two_pow_96_mul_pow_fiftyfive`**:
   Every perfect number `n` (even or odd, all `n ≥ 1`) satisfies
   `(radical n) ^ 92 < 2 ^ 96 * n ^ 55` (dominating Taylor's `2 ^ 100049` pointwise everywhere!).
3. **`perfect_radical_55_92_sharpness_witnesses`**:
   Certifies exact sharpness of BOTH thresholds:
   - `8128 ^ 55 ≤ (radical 8128) ^ 92` (and `496 ^ 55 ≤ (radical 496) ^ 92`), proving `8128 < n`
     is sharp;
   - `2 ^ 95 * 6 ^ 55 ≤ (radical 6) ^ 92`, proving `2 ^ 96` is the exact minimal power of `2`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance` (`IMP-06`), and
zero imports of `PerfectNumber.Basic` inside `Strategy`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Self-Contained Even-Perfect Structure & Mersenne Helpers -/

private theorem even_perfect_decomp_ap (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
    ∃ k M : ℕ, 1 ≤ k ∧ M = 2 ^ (k + 1) - 1 ∧ n = 2 ^ k * M ∧ σ 1 M = M + 1 := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h2_dvd_n : 2 ∣ n := even_iff_two_dvd.mp heven
  set k : ℕ := n.factorization 2
  have hk_ge1 : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2_dvd_n
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  set m : ℕ := n / 2 ^ k
  have hn_eq : n = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · rw [h0, mul_zero] at hn_eq; omega
    · exact hp
  have h2_ndvd_m : ¬ (2 ∣ m) := by
    intro hdiv
    have h2k1 : 2 ^ (k + 1) ∣ n := by
      rw [hn_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) hdiv
    have hle : k + 1 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2k1
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m).pow_left k
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_mul : σ 1 (2 ^ k) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, ← hn_eq, hσn, hn_eq, pow_succ']
    ring
  have h2k1_ge4 : 4 ≤ 2 ^ (k + 1) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set M : ℕ := 2 ^ (k + 1) - 1
  have hσ2k : σ 1 (2 ^ k) = M := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at hgeom
    omega
  have hM_ge3 : 3 ≤ M := by omega
  have hM1 : M + 1 = 2 ^ (k + 1) := by omega
  have hMσ : M * σ 1 m = 2 ^ (k + 1) * m := by rwa [hσ2k] at hσ_mul
  have hM_odd : Odd M := by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨2 ^ k - 1, ?_⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    omega
  have hcop_M : Nat.Coprime M (2 ^ (k + 1)) := hM_odd.coprime_two_right.pow_right (k + 1)
  have hM_dvd_m : M ∣ m := hcop_M.dvd_of_dvd_mul_left ⟨σ 1 m, hMσ.symm⟩
  set t : ℕ := m / M
  have hm_Mt : m = M * t := (Nat.mul_div_cancel' hM_dvd_m).symm
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0, mul_zero] at hm_Mt; omega
    · exact hp
  have hσm : σ 1 m = m + t := by
    have hmul : M * σ 1 m = M * (m + t) := by
      calc
        M * σ 1 m = 2 ^ (k + 1) * m := hMσ
        _ = (M + 1) * (M * t) := by rw [← hM1, ← hm_Mt]
        _ = M * (M * t + t) := by ring
        _ = M * (m + t) := by rw [← hm_Mt]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have ht1 : t = 1 := by
    by_contra hne1
    have ht_ge2 : 2 ≤ t := by omega
    have ht_lt_m : t < m := by
      have : 3 * t ≤ M * t := Nat.mul_le_mul_right t hM_ge3
      omega
    have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨⟨M, by rw [hm_Mt, mul_comm]⟩, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩
    have hsum_le : ∑ x ∈ ({1, t, m} : Finset ℕ), x ≤ σ 1 m := by
      rw [sigma_one_apply]
      exact Finset.sum_le_sum_of_subset hsub
    have hsum_eq : ∑ x ∈ ({1, t, m} : Finset ℕ), x = 1 + t + m := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]
      ring
    omega
  have hm_eq_M : m = M := by rw [hm_Mt, ht1, mul_one]
  exact ⟨k, M, hk_ge1, rfl, hm_eq_M ▸ hn_eq, by rw [hm_eq_M, ht1] at hσm; exact hσm⟩

private theorem sigma_gt_succ_of_proper_dvd_ap {M d : ℕ} (hd1 : 1 < d) (hdM : d < M) (hdvd : d ∣ M) :
    M + 1 < σ 1 M := by
  have hM0 : M ≠ 0 := by omega
  have hsub : ({1, d, M} : Finset ℕ) ⊆ M.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd M, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hM0⟩
  have hsum_le : ∑ x ∈ ({1, d, M} : Finset ℕ), x ≤ σ 1 M := by
    rw [sigma_one_apply]
    exact Finset.sum_le_sum_of_subset hsub
  have hsum_eq : ∑ x ∈ ({1, d, M} : Finset ℕ), x = 1 + d + M := by
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]
    ring
  omega

private theorem mersenne_even_perfect_ap (k : ℕ) (hM : Nat.Prime (2 ^ (k + 1) - 1)) :
    Nat.Perfect (2 ^ k * (2 ^ (k + 1) - 1)) := by
  set M := 2 ^ (k + 1) - 1
  have hM_pos : 0 < M := hM.pos
  have hσ2 : σ 1 (2 ^ k) = M := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at h
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    omega
  have hM_odd : Odd M := by
    refine ⟨2 ^ k - 1, ?_⟩
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    omega
  have hcop : Nat.Coprime (2 ^ k) M := hM_odd.coprime_two_right.symm.pow_left k
  have hσM : σ 1 M = M + 1 := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.Prime.sum_properDivisors hM, add_comm]
  have hσn : σ 1 (2 ^ k * M) = 2 * (2 ^ k * M) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hσ2, hσM]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    rw [show M + 1 = 2 ^ (k + 1) by omega, hpow]
    ring
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul
    (Nat.mul_pos (pow_pos (by decide) k) hM_pos)).mpr (by rwa [← sigma_one_apply])

private theorem radical_two_pow_mul_odd_prime_ap {k M : ℕ} (hk : 1 ≤ k) (hM : M.Prime)
    (hM_ne2 : M ≠ 2) : radical (2 ^ k * M) = 2 * M := by
  unfold radical
  have hpf : (2 ^ k * M).primeFactors = {2, M} := by
    rw [Nat.primeFactors_mul (pow_ne_zero k (by decide)) hM.ne_zero,
      Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, hM.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  rw [hpf, Finset.prod_pair hM_ne2.symm]

/-! ### Block 2 — Headline All-Perfect `55/92` Theorems & Sharpness Witnesses -/

/-- **[Main Theorem 1 — All-Perfect `55/92` Bound Beyond `8128` (Exact Threshold)]**:
Every perfect number `n > 8128` (even or odd) satisfies `(radical n) ^ 92 < n ^ 55`.
Both `n = 496` and `n = 8128` violate this inequality (see
`perfect_radical_55_92_sharpness_witnesses`), so `8128 < n` is sharp. -/
theorem perfect_radical_pow_ninetytwo_lt_pow_fiftyfive_of_gt_8128
    (n : ℕ) (hperf : Nat.Perfect n) (hgt : 8128 < n) :
    (radical n) ^ 92 < n ^ 55 := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨k, M, _, hM_eq, hn_eq, hσM⟩ := even_perfect_decomp_ap n hev hperf
    have hk_ge8 : 8 ≤ k := by
      by_contra hlt8
      by_cases hk6 : k ≤ 6
      · have h2k : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hk6
        have h2k1 : 2 ^ (k + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        have hn_le : n ≤ 8128 := by
          calc
            n = 2 ^ k * M := hn_eq
            _ ≤ 2 ^ 6 * (2 ^ 7 - 1) := Nat.mul_le_mul h2k (by omega)
            _ = 8128 := by decide
        omega
      · have hk7 : k = 7 := by omega
        have hM255 : M = 255 := by rw [hM_eq, hk7]; decide
        rw [hM255] at hσM
        have hgt_σ := sigma_gt_succ_of_proper_dvd_ap (M := 255) (d := 3)
          (by decide) (by decide) ⟨85, by decide⟩
        omega
    have hn_ge : 2 ^ 16 ≤ n := by
      have h2k : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge8
      have h2k1 : 2 ^ 9 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        2 ^ 16 ≤ 2 ^ 8 * (2 ^ 9 - 1) := by decide
        _ ≤ 2 ^ k * M := Nat.mul_le_mul h2k (by omega)
        _ = n := hn_eq.symm
    have h8_le : 8 ^ 46 ≤ n ^ 9 := by
      calc
        8 ^ 46 = 2 ^ 138 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
        _ ≤ 2 ^ 144 := Nat.pow_le_pow_right (by decide) (by decide)
        _ = (2 ^ 16) ^ 9 := by rw [← pow_mul]
        _ ≤ n ^ 9 := Nat.pow_le_pow_left hn_ge 9
    have hsq : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
    calc
      (radical n) ^ 92 = ((radical n) ^ 2) ^ 46 := by ring
      _ < (8 * n) ^ 46 := Nat.pow_lt_pow_left hsq (by decide : 46 ≠ 0)
      _ = 8 ^ 46 * n ^ 46 := by ring
      _ ≤ n ^ 9 * n ^ 46 := Nat.mul_le_mul_right _ h8_le
      _ = n ^ 55 := by ring
  · exact odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive n hodd hperf

/-- **[Main Theorem 2 — Universal All-Perfect `55/92` Bound with Exact Constant `2 ^ 96`]**:
Every perfect number `n` (even or odd, all `n ≥ 1`) satisfies
`(radical n) ^ 92 < 2 ^ 96 * n ^ 55`. The constant `2 ^ 96` is the exact minimal power of `2`
(`2 ^ 95` fails at `n = 6`, see `perfect_radical_55_92_sharpness_witnesses`) and strictly
dominates Taylor's December 2026 bound (`rad(n)^122 ≤ 2^100049 · n^73`) for every perfect number. -/
theorem perfect_radical_pow_ninetytwo_lt_two_pow_96_mul_pow_fiftyfive
    (n : ℕ) (hperf : Nat.Perfect n) :
    (radical n) ^ 92 < 2 ^ 96 * n ^ 55 := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨k, M, hk1, hM_eq, hn_eq, _⟩ := even_perfect_decomp_ap n hev hperf
    by_cases hk_eq1 : k = 1
    · have hn6 : n = 6 := by rw [hn_eq, hM_eq, hk_eq1]; decide
      have hrad6 : radical 6 = 6 := by
        have h := radical_two_pow_mul_odd_prime_ap (k := 1) (M := 3)
          (by decide) (by norm_num) (by decide)
        simpa only [pow_one] using h
      rw [hn6, hrad6]
      have h3_lt : 3 ^ 37 < 2 ^ 59 := by norm_num
      calc
        6 ^ 92 = 3 ^ 37 * (2 ^ 37 * 6 ^ 55) := by ring
        _ < 2 ^ 59 * (2 ^ 37 * 6 ^ 55) :=
            Nat.mul_lt_mul_of_pos_right h3_lt (by positivity)
        _ = 2 ^ 96 * 6 ^ 55 := by ring
    · have hk2 : 2 ≤ k := by omega
      have hn28 : 28 ≤ n := by
        have h2k : 4 ≤ 2 ^ k := by
          calc
            4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
        have h2k1 : 8 ≤ 2 ^ (k + 1) := by
          calc
            8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        calc
          28 = 4 * 7 := by decide
          _ ≤ 2 ^ k * M := Nat.mul_le_mul h2k (by omega)
          _ = n := hn_eq.symm
      have h2_42 : 2 ^ 42 ≤ n ^ 9 := by
        have hstep : 2 ^ 14 ≤ 28 ^ 3 := by decide
        calc
          2 ^ 42 = (2 ^ 14) ^ 3 := by rw [← pow_mul]
          _ ≤ (28 ^ 3) ^ 3 := Nat.pow_le_pow_left hstep 3
          _ = 28 ^ 9 := by rw [← pow_mul]
          _ ≤ n ^ 9 := Nat.pow_le_pow_left hn28 9
      have hsq : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
      calc
        (radical n) ^ 92 = ((radical n) ^ 2) ^ 46 := by ring
        _ < (8 * n) ^ 46 := Nat.pow_lt_pow_left hsq (by decide : 46 ≠ 0)
        _ = 2 ^ 96 * (2 ^ 42 * n ^ 46) := by ring
        _ ≤ 2 ^ 96 * (n ^ 9 * n ^ 46) :=
            Nat.mul_le_mul_left (2 ^ 96) (Nat.mul_le_mul_right _ h2_42)
        _ = 2 ^ 96 * n ^ 55 := by ring
  · exact lt_of_lt_of_le (odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive n hodd hperf)
      (Nat.le_mul_of_pos_left _ (by positivity))

/-- **[Main Theorem 3 — Exact Sharpness Witnesses (`n = 8128`, `n = 6`, `n = 496`)]**:
Certifies simultaneously:
1. `Nat.Perfect 8128`, `radical 8128 = 254`, and `8128 ^ 55 ≤ (radical 8128) ^ 92`
   (so `8128 < n` in `perfect_radical_pow_ninetytwo_lt_pow_fiftyfive_of_gt_8128` cannot be lowered);
2. `Nat.Perfect 6`, `radical 6 = 6`, and `2 ^ 95 * 6 ^ 55 ≤ (radical 6) ^ 92`
   (so `2 ^ 96` in `perfect_radical_pow_ninetytwo_lt_two_pow_96_mul_pow_fiftyfive` is sharp);
3. `Nat.Perfect 496`, `radical 496 = 62`, and `496 ^ 55 ≤ (radical 496) ^ 92`. -/
theorem perfect_radical_55_92_sharpness_witnesses :
    (Nat.Perfect 8128 ∧ radical 8128 = 254 ∧ 8128 ^ 55 ≤ (radical 8128) ^ 92) ∧
    (Nat.Perfect 6 ∧ radical 6 = 6 ∧ 2 ^ 95 * 6 ^ 55 ≤ (radical 6) ^ 92) ∧
    (Nat.Perfect 496 ∧ radical 496 = 62 ∧ 496 ^ 55 ≤ (radical 496) ^ 92) := by
  have h127p : Nat.Prime 127 := by norm_num
  have h3p : Nat.Prime 3 := by norm_num
  have h31p : Nat.Prime 31 := by norm_num
  have hperf8128 : Nat.Perfect 8128 := by
    have h := mersenne_even_perfect_ap 6 (by simpa only [show 2 ^ (6 + 1) - 1 = 127 by decide] using h127p)
    rwa [show 2 ^ 6 * (2 ^ (6 + 1) - 1) = 8128 by decide] at h
  have hrad8128 : radical 8128 = 254 := by
    have h := radical_two_pow_mul_odd_prime_ap (k := 6) (M := 127) (by decide) h127p (by decide)
    simpa only [show 2 ^ 6 * 127 = 8128 by decide, show 2 * 127 = 254 by decide] using h
  have h8128_fail : 8128 ^ 55 ≤ (radical 8128) ^ 92 := by
    rw [hrad8128]
    have hpow : 2 ^ 238 ≤ 127 ^ 37 := by
      have h13 : 2 ^ 13 ≤ 127 ^ 2 := by decide
      have h4 : 2 ^ 4 ≤ 127 := by decide
      calc
        2 ^ 238 = (2 ^ 13) ^ 18 * 2 ^ 4 := by ring
        _ ≤ (127 ^ 2) ^ 18 * 127 := Nat.mul_le_mul (Nat.pow_le_pow_left h13 18) h4
        _ = 127 ^ 37 := by ring
    calc
      8128 ^ 55 = 2 ^ 238 * (2 ^ 92 * 127 ^ 55) := by ring
      _ ≤ 127 ^ 37 * (2 ^ 92 * 127 ^ 55) := Nat.mul_le_mul_right _ hpow
      _ = 254 ^ 92 := by ring
  have hperf6 : Nat.Perfect 6 := by
    have h := mersenne_even_perfect_ap 1 (by simpa only [show 2 ^ (1 + 1) - 1 = 3 by decide] using h3p)
    rwa [show 2 ^ 1 * (2 ^ (1 + 1) - 1) = 6 by decide] at h
  have hrad6 : radical 6 = 6 := by
    have h := radical_two_pow_mul_odd_prime_ap (k := 1) (M := 3) (by decide) h3p (by decide)
    simpa only [pow_one] using h
  have h6_fail : 2 ^ 95 * 6 ^ 55 ≤ (radical 6) ^ 92 := by
    rw [hrad6]
    have h58 : 2 ^ 58 ≤ 3 ^ 37 := by norm_num
    calc
      2 ^ 95 * 6 ^ 55 = 2 ^ 58 * (2 ^ 37 * 6 ^ 55) := by ring
      _ ≤ 3 ^ 37 * (2 ^ 37 * 6 ^ 55) := Nat.mul_le_mul_right _ h58
      _ = 6 ^ 92 := by ring
  have hperf496 : Nat.Perfect 496 := by
    have h := mersenne_even_perfect_ap 4 (by simpa only [show 2 ^ (4 + 1) - 1 = 31 by decide] using h31p)
    rwa [show 2 ^ 4 * (2 ^ (4 + 1) - 1) = 496 by decide] at h
  have hrad496 : radical 496 = 62 := by
    have h := radical_two_pow_mul_odd_prime_ap (k := 4) (M := 31) (by decide) h31p (by decide)
    simpa only [show 2 ^ 4 * 31 = 496 by decide, show 2 * 31 = 62 by decide] using h
  have h496_fail : 496 ^ 55 ≤ (radical 496) ^ 92 := by
    rw [hrad496]
    have hpow : 2 ^ 128 ≤ 31 ^ 37 := by
      have h4 : 2 ^ 4 ≤ 31 := by decide
      calc
        2 ^ 128 = (2 ^ 4) ^ 32 := by ring
        _ ≤ 31 ^ 32 := Nat.pow_le_pow_left h4 32
        _ ≤ 31 ^ 37 := Nat.pow_le_pow_right (by decide) (by decide)
    calc
      496 ^ 55 = 2 ^ 128 * (2 ^ 92 * 31 ^ 55) := by ring
      _ ≤ 31 ^ 37 * (2 ^ 92 * 31 ^ 55) := Nat.mul_le_mul_right _ hpow
      _ = 62 ^ 92 := by ring
  exact ⟨⟨hperf8128, hrad8128, h8128_fail⟩, ⟨hperf6, hrad6, h6_fail⟩, ⟨hperf496, hrad496, h496_fail⟩⟩

end Strategy.Proofs
