module

public import Strategy.Proofs.RadicalRegimeTightV4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Axe 4 — Clôture T18 de `RadicalRegimeTightV4` (Bloc 5)

Complément autonome de `RadicalRegimeTightV4` (sans modifier son `.olean`) :
- **Bloc 5 — Thm 1** (`perfect_radical_pow_eight_tight_v4_all_perfect`) :
  extension de `2^21 = 2097152 * (radical n)^8 < n^5` à **tous les nombres parfaits**
  (`33550336 < n`, pairs via décomposition d'Euclide–Euler + élimination `k ∈ {13, 14, 15}`
  et impairs via `odd_perfect_radical_pow_eight_tight_v4`), avec optimalité duale exacte en
  `33550336 = 2^12 * 8191` et `8589869056 = 2^16 * 131071` (`2^21` maximal) ;
- **Bloc 5 — Thm 2** (`klurman_v4_lp_wall_and_h2a_broken_certificates`) :
  certificats LP primaux & duaux exacts dans `ℚ` brisant le mur `H2a` à `31/50` (`6` cas) et
  quantifiant le mur simple `C1/C2` à `5/8` vs le levier unique (`123/200 < 31/50 < 5/8`) ;
- **Bloc 5 — Thm 3** (`descartesSpoof_radical_regime_tight_v4_filter`) :
  filtre anti-*spoof* `O(1)` complet sur `descartesSpoof` (`198585576189`, `rad = 3480477`,
  écart `> 146×` sur `2^21` et `rad^50 < N^31 < F^50`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

private theorem even_perfect_decomp_v4c (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
    ∃ k M : ℕ, 1 ≤ k ∧ M = 2 ^ (k + 1) - 1 ∧ n = 2 ^ k * M ∧
      σ 1 M = M + 1 ∧ radical n ≤ 2 * M := by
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
    have h2k1 : 2 ^ (k + 1) ∣ n := by rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ k) hdiv
    have hle : k + 1 ≤ n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2k1
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m).pow_left k
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_mul : σ 1 (2 ^ k) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, ← hn_eq, hσn, hn_eq, pow_succ']; ring
  have h2k1_ge4 : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set M : ℕ := 2 ^ (k + 1) - 1
  have hσ2k : σ 1 (2 ^ k) = M := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at hgeom; omega
  have hM_ge3 : 3 ≤ M := by omega
  have hM1 : M + 1 = 2 ^ (k + 1) := by omega
  have hMσ : M * σ 1 m = 2 ^ (k + 1) * m := by rwa [hσ2k] at hσ_mul
  have hM_odd : Odd M := by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨2 ^ k - 1, ?_⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega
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
      calc M * σ 1 m = 2 ^ (k + 1) * m := hMσ
        _ = (M + 1) * (M * t) := by rw [← hM1, ← hm_Mt]
        _ = M * (M * t + t) := by ring
        _ = M * (m + t) := by rw [← hm_Mt]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have ht1 : t = 1 := by
    by_contra hne1
    have ht_ge2 : 2 ≤ t := by omega
    have ht_lt_m : t < m := by have : 3 * t ≤ M * t := Nat.mul_le_mul_right t hM_ge3; omega
    have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨⟨M, by rw [hm_Mt, mul_comm]⟩, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩
    have hsum_le : ∑ x ∈ ({1, t, m} : Finset ℕ), x ≤ σ 1 m := by
      rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
    have hsum_eq : ∑ x ∈ ({1, t, m} : Finset ℕ), x = 1 + t + m := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]; ring
    omega
  have hm_eq_M : m = M := by rw [hm_Mt, ht1, mul_one]
  have hrad_le : radical n ≤ 2 * M := by
    have h1 := radical_mul_le (pow_ne_zero k (by decide : 2 ≠ 0)) hm_pos.ne'
    have h2 : radical (2 ^ k) ≤ 2 :=
      le_trans (radical_pow_le k) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
    have h3 : radical m ≤ m := Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1
    have h4 : radical n ≤ 2 * m := by rw [hn_eq]; exact le_trans h1 (Nat.mul_le_mul h2 h3)
    rwa [hm_eq_M] at h4
  exact ⟨k, M, hk_ge1, rfl, hm_eq_M ▸ hn_eq, by rw [hm_eq_M, ht1] at hσm; exact hσm, hrad_le⟩

private theorem sigma_gt_succ_of_proper_dvd_v4c {M d : ℕ} (hd1 : 1 < d) (hdM : d < M) (hdvd : d ∣ M) :
    M + 1 < σ 1 M := by
  have hM0 : M ≠ 0 := by omega
  have hsub : ({1, d, M} : Finset ℕ) ⊆ M.divisors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd M, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hM0⟩
  have hsum_le : ∑ x ∈ ({1, d, M} : Finset ℕ), x ≤ σ 1 M := by
    rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
  have hsum_eq : ∑ x ∈ ({1, d, M} : Finset ℕ), x = 1 + d + M := by
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]; ring
  omega

/-- **[Bloc 5 — Thm 1]** : Inégalité `2^21 = 2097152 * (radical n)^8 < n^5` pour tout nombre parfait
`n > 33550336` (pairs + impairs) et optimalité duale exacte (`33550336` et `8589869056`). -/
theorem perfect_radical_pow_eight_tight_v4_all_perfect :
    (∀ k : ℕ, 17 ≤ k → Nat.Prime (2 ^ k - 1) →
      2097152 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 <
        (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
    (∀ n : ℕ, Even n → Nat.Perfect n → 33550336 < n →
      2097152 * (radical n) ^ 8 < n ^ 5) ∧
    (∀ n : ℕ, Nat.Perfect n → 33550336 < n →
      2097152 * (radical n) ^ 8 < n ^ 5) ∧
    (Nat.Perfect 33550336 ∧ radical 33550336 = 16382 ∧
      8195 * (radical 33550336) ^ 8 < 33550336 ^ 5 ∧
      33550336 ^ 5 < 8196 * (radical 33550336) ^ 8) ∧
    (Nat.Perfect 8589869056 ∧ radical 8589869056 = 262142 ∧
      2097200 * (radical 8589869056) ^ 8 < 8589869056 ^ 5 ∧
      8589869056 ^ 5 < 2097201 * (radical 8589869056) ^ 8 ∧
      2097152 < 2097200 ∧ 2097201 < 4194304) := by
  have hmers :
      ∀ k : ℕ, 17 ≤ k → Nat.Prime (2 ^ k - 1) →
        2097152 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 <
          (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5 := by
    intro k hk hM_prime
    set M : ℕ := 2 ^ k - 1
    have hM_pos : 0 < M := hM_prime.pos
    have hM_lt : M < 2 ^ k := Nat.sub_lt (pow_pos (by decide) k) (by decide)
    have hrad_le : radical (2 ^ (k - 1) * M) ≤ 2 * M := by
      have h1 := radical_mul_le (pow_ne_zero (k - 1) (by decide : 2 ≠ 0)) hM_pos.ne'
      have h2 : radical (2 ^ (k - 1)) ≤ 2 :=
        le_trans (radical_pow_le (k - 1)) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
      have h3 : radical M ≤ M := Nat.le_of_dvd hM_pos (radical_dvd_self hM_pos.ne').1
      exact le_trans h1 (Nat.mul_le_mul h2 h3)
    have hrad8 : (radical (2 ^ (k - 1) * M)) ^ 8 ≤ 2 ^ 8 * M ^ 8 := by
      calc (radical (2 ^ (k - 1) * M)) ^ 8 ≤ (2 * M) ^ 8 := Nat.pow_le_pow_left hrad_le 8
        _ = 2 ^ 8 * M ^ 8 := by ring
    have hM3 : M ^ 3 < 2 ^ (3 * k) := by
      calc M ^ 3 < (2 ^ k) ^ 3 := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
        _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
    have hexp : 2 ^ (29 + 3 * k) ≤ 2 ^ (5 * (k - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2097152 * (radical (2 ^ (k - 1) * M)) ^ 8 ≤ 2 ^ 21 * (2 ^ 8 * M ^ 8) :=
          Nat.mul_le_mul_left 2097152 hrad8
      _ = (2 ^ 29 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 29 * 2 ^ (3 * k)) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
      _ = 2 ^ (29 + 3 * k) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * (k - 1)) * M ^ 5 := Nat.mul_le_mul_right _ hexp
      _ = (2 ^ (k - 1) * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm 5 (k - 1)]
  have heven_branch :
      ∀ n : ℕ, Even n → Nat.Perfect n → 33550336 < n →
        2097152 * (radical n) ^ 8 < n ^ 5 := by
    intro n hev hperf h33
    obtain ⟨k, M, _, hM_eq, hn_eq, hσM, hrad_le⟩ := even_perfect_decomp_v4c n hev hperf
    have hk_ge16 : 16 ≤ k := by
      by_contra hlt16
      by_cases hk12 : k ≤ 12
      · have h2k : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hk12
        have h2k1 : 2 ^ (k + 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
        have hn_le : n ≤ 33550336 := by
          calc n = 2 ^ k * M := hn_eq
            _ ≤ 2 ^ 12 * (2 ^ 13 - 1) := Nat.mul_le_mul h2k (by omega)
            _ = 33550336 := by norm_num
        omega
      · have hk_cases : k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · have hM : M = 16383 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_v4c (M := 16383) (d := 3)
            (by decide) (by norm_num) ⟨5461, by norm_num⟩
          omega
        · have hM : M = 32767 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_v4c (M := 32767) (d := 7)
            (by decide) (by norm_num) ⟨4681, by norm_num⟩
          omega
        · have hM : M = 65535 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_v4c (M := 65535) (d := 3)
            (by decide) (by norm_num) ⟨21845, by norm_num⟩
          omega
    have hM_pos : 0 < M := by
      have : 2 ^ 17 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hM_lt : M < 2 ^ (k + 1) := by omega
    have hM3 : M ^ 3 < 2 ^ (3 * (k + 1)) := by
      have h := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
      rwa [← pow_mul, mul_comm (k + 1) 3] at h
    have hexp_le : 29 + 3 * (k + 1) ≤ 5 * k := by omega
    have h221 : (2097152 : ℕ) = 2 ^ 21 := by norm_num
    calc 2097152 * (radical n) ^ 8 = 2 ^ 21 * (radical n) ^ 8 := by rw [h221]
      _ ≤ 2 ^ 21 * (2 * M) ^ 8 := Nat.mul_le_mul_left (2 ^ 21) (Nat.pow_le_pow_left hrad_le 8)
      _ = (2 ^ 29 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 29 * 2 ^ (3 * (k + 1))) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
      _ = 2 ^ (29 + 3 * (k + 1)) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * k) * M ^ 5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
      _ = (2 ^ k * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm k 5]
      _ = n ^ 5 := by rw [← hn_eq]
  have hall_branch :
      ∀ n : ℕ, Nat.Perfect n → 33550336 < n →
        2097152 * (radical n) ^ 8 < n ^ 5 := by
    intro n hperf h33
    rcases Nat.even_or_odd n with hev | hod
    · exact heven_branch n hev hperf h33
    · exact (odd_perfect_radical_pow_eight_tight_v4 n hod hperf).2
  have hmers_perf :
      ∀ k : ℕ, Nat.Prime (2 ^ (k + 1) - 1) → Nat.Perfect (2 ^ k * (2 ^ (k + 1) - 1)) := by
    intro k hM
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
      rw [show M + 1 = 2 ^ (k + 1) by omega, hpow]; ring
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul
      (Nat.mul_pos (pow_pos (by decide) k) hM_pos)).mpr (by rwa [← sigma_one_apply])
  refine ⟨hmers, heven_branch, hall_branch, ?_, ?_⟩
  · have h8191 : Nat.Prime (2 ^ (12 + 1) - 1) := by norm_num
    have hperf33 : Nat.Perfect 33550336 := by
      have h := hmers_perf 12 h8191
      rwa [show 2 ^ 12 * (2 ^ (12 + 1) - 1) = 33550336 by norm_num] at h
    have h33_eq : (33550336 : ℕ) = 2 ^ 12 * 8191 := by norm_num
    have h8191p : Nat.Prime 8191 := by norm_num
    have hrad33 : radical 33550336 = 16382 := by
      unfold radical
      have hpf : (33550336 : ℕ).primeFactors = {2, 8191} := by
        rw [h33_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h8191p.primeFactors]
        ext x; simp
      rw [hpf]; norm_num
    refine ⟨hperf33, hrad33, ?_, ?_⟩ <;> (rw [hrad33]; norm_num)
  · have h131071 : Nat.Prime (2 ^ (16 + 1) - 1) := by norm_num
    have hperf85 : Nat.Perfect 8589869056 := by
      have h := hmers_perf 16 h131071
      rwa [show 2 ^ 16 * (2 ^ (16 + 1) - 1) = 8589869056 by norm_num] at h
    have h85_eq : (8589869056 : ℕ) = 2 ^ 16 * 131071 := by norm_num
    have h131071p : Nat.Prime 131071 := by norm_num
    have hrad85 : radical 8589869056 = 262142 := by
      unfold radical
      have hpf : (8589869056 : ℕ).primeFactors = {2, 131071} := by
        rw [h85_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h131071p.primeFactors]
        ext x; simp
      rw [hpf]; norm_num
    refine ⟨hperf85, hrad85, ?_, ?_, by norm_num, by norm_num⟩ <;> (rw [hrad85]; norm_num)

/-- **[Bloc 5 — Thm 2]** : Certificats LP primaux & duaux exacts dans `ℚ` brisant le mur `H2a` à
`31/50` (`6` cas) et quantifiant le mur simple `C1/C2` à `5/8` vs le levier unique (`123/200 < 31/50 < 5/8`). -/
theorem klurman_v4_lp_wall_and_h2a_broken_certificates :
    (∀ xp xq xr xt xrad : ℚ,
      let M0 := xp + 2 * xq + 4 * xr + 2 * xt
      let W2 := 2 * xrad + 2 * xr - xp
      let W3 := xp - 2 * xq
      let W4 := xq - 4 * xr
      let W4t := xq - 2 * xt
      (5 * M0 + 23 * W2 + 21 * W4 + 5 * W4t + 18 * (xp + xr - 2 * xq) = 46 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W4 ≤ 0 → W4t ≤ 0 → xp + xr - 2 * xq ≤ 0 → xrad ≤ 28 / 46)) ∧
      (6 * M0 + 25 * W2 + 19 * W3 + 20 * W4 + 6 * (xq + xr - 2 * xt) = 50 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W3 ≤ 0 → W4 ≤ 0 → xq + xr - 2 * xt ≤ 0 → xrad ≤ 31 / 50)) ∧
      (25 * W2 + 19 * W3 + 20 * W4 + 6 * W4t + 6 * (xp + 2 * xq + 5 * xr + 2 * xt) = 50 * xrad ∧
        (W2 ≤ 1 → W3 ≤ 0 → W4 ≤ 0 → W4t ≤ 0 → xp + 2 * xq + 5 * xr + 2 * xt ≤ 1 → xrad ≤ 31 / 50)) ∧
      (4 * M0 + 22 * W2 + 15 * W4 + 13 * W4t + 18 * (xp + xt - 2 * xq) = 44 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W4 ≤ 0 → W4t ≤ 0 → xp + xt - 2 * xq ≤ 0 → xrad ≤ 26 / 44)) ∧
      (5 * M0 + 26 * W2 + 21 * W3 + 14 * W4t + 18 * (xq + xt - 4 * xr) = 52 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W3 ≤ 0 → W4t ≤ 0 → xq + xt - 4 * xr ≤ 0 → xrad ≤ 31 / 52)) ∧
      (26 * W2 + 20 * W3 + 19 * W4 + 9 * W4t + 6 * (xp + 2 * xq + 4 * xr + 3 * xt) = 52 * xrad ∧
        (W2 ≤ 1 → W3 ≤ 0 → W4 ≤ 0 → W4t ≤ 0 → xp + 2 * xq + 4 * xr + 3 * xt ≤ 1 → xrad ≤ 32 / 52))) ∧
    ((28 : ℚ) / 46 ≤ 31 / 50 ∧ (26 : ℚ) / 44 ≤ 31 / 50 ∧
      (31 : ℚ) / 52 ≤ 31 / 50 ∧ (32 : ℚ) / 52 ≤ 31 / 50) ∧
    ((∀ xp xq xr xrad : ℚ,
        2 * xrad - xp ≤ 1 → xp ≤ 2 * xq → xq ≤ xr → 2 * xq + 2 * xr + 2 * xp ≤ 1 →
        xrad ≤ 5 / 8) ∧
     (∃ xp xm xq xr xrad : ℚ,
        0 ≤ xp ∧ 0 ≤ xm ∧ 0 ≤ xq ∧ 0 ≤ xr ∧ 0 ≤ xrad ∧ xp + 2 * xm = 1 ∧
        2 * xrad - xp ≤ 1 ∧ xp ≤ 2 * xq ∧ xq ≤ xr ∧ 2 * xq + 2 * xr + 2 * xp ≤ 1 ∧
        3 * xp ≤ 1 ∧ xq + xr ≤ xm ∧ xp + xq + xr ≤ xrad ∧ xrad = 5 / 8) ∧
     (∀ xk xrad : ℚ, 4 * xk + 8 * xrad ≤ 5 → 1 / 100 ≤ xk → xrad ≤ 31 / 50) ∧
     (∀ xk xrad : ℚ, 4 * xk + 8 * xrad ≤ 5 → 1 / 50 ≤ xk → xrad ≤ 123 / 200) ∧
     (((4 : ℚ) * (49 / 50) + 1) / 8 = 123 / 200 ∧
      (123 : ℚ) / 200 < 31 / 50 ∧ (31 : ℚ) / 50 < 5 / 8)) := by
  refine ⟨?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro xp xq xr xt xrad M0 W2 W3 W4 W4t
    refine ⟨⟨by dsimp only [M0, W2, W4, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [M0, W2, W4, W4t] at *; linarith⟩,
      ⟨by dsimp only [M0, W2, W3, W4]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [M0, W2, W3, W4] at *; linarith⟩,
      ⟨by dsimp only [W2, W3, W4, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [W2, W3, W4, W4t] at *; linarith⟩,
      ⟨by dsimp only [M0, W2, W4, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [M0, W2, W4, W4t] at *; linarith⟩,
      ⟨by dsimp only [M0, W2, W3, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [M0, W2, W3, W4t] at *; linarith⟩,
      ⟨by dsimp only [W2, W3, W4, W4t]; ring, fun h1 h2 h3 h4 h5 ↦ by dsimp only [W2, W3, W4, W4t] at *; linarith⟩⟩
  · intro xp xq xr xrad h1 h2 h3 h4; linarith
  · exact ⟨1 / 4, 3 / 8, 1 / 8, 1 / 8, 5 / 8, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  · intro xk xrad h1 h2; linarith
  · intro xk xrad h1 h2; linarith
  · exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- **[Bloc 5 — Thm 3]** : Filtre anti-*spoof* `O(1)` complet V4 sur `descartesSpoof`
(`198585576189`, `rad = 3480477`, écart `> 146×` sur `2^21` et `rad^50 < N^31 < F^50`). -/
theorem descartesSpoof_radical_regime_tight_v4_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (1048576 * N ^ 5 < F ^ 8 ∧ N ^ 5 < 2097152 * F ^ 8 ∧ N ^ 31 < F ^ 50) ∧
    (radical N = 3480477 ∧ N ^ 5 < 16384 * (radical N) ^ 8 ∧
      146 * N ^ 5 < 2097152 * (radical N) ^ 8 ∧ N ^ 5 < 2621440 * (radical N) ^ 8) ∧
    ((radical N) ^ 50 < N ^ 31) := by
  intro N F
  set a : ℕ := 3003
  set b : ℕ := 22021
  have hN : N = a * (a * b) := by dsimp only [N, a, b]; unfold descartesSpoof spoofValue; norm_num
  have hF : F = a * b := by dsimp only [F, a, b]; unfold descartesSpoof spoofFormalBaseProduct; norm_num
  have hradN : radical N = 3480477 := descartesSpoof_radical_regime_tight_v2_filter.2.1
  have hN_val : N = 198585576189 := by rw [hN]; dsimp only [a, b]
  have h104_F : 1048576 * N ^ 5 < F ^ 8 := by
    have hcore : 1048576 * a ^ 2 < b ^ 3 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 8 * b ^ 5 := by dsimp only [a, b]; positivity
    calc 1048576 * N ^ 5 = (a ^ 8 * b ^ 5) * (1048576 * a ^ 2) := by rw [hN]; ring
      _ < (a ^ 8 * b ^ 5) * b ^ 3 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 8 := by rw [hF]; ring
  have h209_F : N ^ 5 < 2097152 * F ^ 8 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 1048576))
      (lt_of_lt_of_le h104_F (Nat.le_mul_of_pos_left _ (by decide : 0 < 2097152)))
  have h50_F : N ^ 31 < F ^ 50 := by
    have hcore : a ^ 12 < b ^ 19 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 50 * b ^ 31 := by dsimp only [a, b]; positivity
    calc N ^ 31 = (a ^ 50 * b ^ 31) * a ^ 12 := by rw [hN]; ring
      _ < (a ^ 50 * b ^ 31) * b ^ 19 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 50 := by rw [hF]; ring
  have h16384_N_viol : N ^ 5 < 16384 * (radical N) ^ 8 := by
    rw [hradN, hN_val]
    have h1 : 198585576189 ^ 5 < (199 * 10 ^ 9) ^ 5 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (199 * 10 ^ 9) ^ 5 < 16384 * (348 * 10 ^ 4) ^ 8 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 199 ^ 5 * 10 ^ 13 < 16384 * 348 ^ 8 := by norm_num
      calc 199 ^ 5 * 10 ^ (9 * 5) = (199 ^ 5 * 10 ^ 13) * 10 ^ 32 := by ring
        _ < (16384 * 348 ^ 8) * 10 ^ 32 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 16384 * (348 ^ 8 * 10 ^ (4 * 8)) := by ring
    have h3 : 16384 * (348 * 10 ^ 4) ^ 8 < 16384 * 3480477 ^ 8 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    exact lt_trans (lt_trans h1 h2) h3
  have h146_N_viol : 146 * N ^ 5 < 2097152 * (radical N) ^ 8 := by
    rw [hradN, hN_val]
    have h1 : 146 * 198585576189 ^ 5 < 146 * (1986 * 10 ^ 8) ^ 5 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by decide)
    have h2 : 146 * (1986 * 10 ^ 8) ^ 5 < 2097152 * (34804 * 10 ^ 2) ^ 8 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 146 * 1986 ^ 5 * 10 ^ 24 < 2097152 * 34804 ^ 8 := by norm_num
      calc 146 * (1986 ^ 5 * 10 ^ (8 * 5)) = (146 * 1986 ^ 5 * 10 ^ 24) * 10 ^ 16 := by ring
        _ < (2097152 * 34804 ^ 8) * 10 ^ 16 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 2097152 * (34804 ^ 8 * 10 ^ (2 * 8)) := by ring
    have h3 : 2097152 * (34804 * 10 ^ 2) ^ 8 < 2097152 * 3480477 ^ 8 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    exact lt_trans (lt_trans h1 h2) h3
  have h262_N_viol : N ^ 5 < 2621440 * (radical N) ^ 8 :=
    lt_of_lt_of_le h16384_N_viol (Nat.mul_le_mul_right _ (by decide))
  have h50_N_pass : (radical N) ^ 50 < N ^ 31 := by
    rw [hradN, hN_val]
    have h1 : 3480477 ^ 50 < (35 * 10 ^ 5) ^ 50 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (35 * 10 ^ 5) ^ 50 < (198 * 10 ^ 9) ^ 31 := by
      rw [mul_pow, mul_pow]
      have hc : 35 ^ 50 < 198 ^ 31 * 10 ^ 29 := by norm_num
      have h10 : 10 ^ 29 * (10 ^ 5) ^ 50 = (10 ^ 9) ^ 31 := by rw [← pow_mul, ← pow_mul, ← pow_add]
      calc 35 ^ 50 * (10 ^ 5) ^ 50 < (198 ^ 31 * 10 ^ 29) * (10 ^ 5) ^ 50 :=
            Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 198 ^ 31 * (10 ^ 29 * (10 ^ 5) ^ 50) := by rw [mul_assoc]
        _ = 198 ^ 31 * (10 ^ 9) ^ 31 := by rw [h10]
    have h3 : (198 * 10 ^ 9) ^ 31 < 198585576189 ^ 31 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    exact lt_trans (lt_trans h1 h2) h3
  exact ⟨⟨h104_F, h209_F, h50_F⟩, ⟨hradN, h16384_N_viol, h146_N_viol, h262_N_viol⟩, h50_N_pass⟩

end Strategy.Proofs

end
