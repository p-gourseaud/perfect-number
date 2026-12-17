module

public import Assumptions.Proofs.Touchard
public import Strategy.Proofs.IndexBounds
public import Strategy.Proofs.GrunAndMinFac
import Mathlib.Tactic.NormNum.Prime

/-!
# Théorèmes de Zelinsky (2019), bornes P₁/P₂/P₃, congruences de Roberts (2008) et `Ω(n)`

Démontre intégralement en Lean 4 (**100 % sur `ℕ`**, zéro `ℝ`, zéro `sorry`, zéro `axiom`) :

## Bloc 1 — Théorèmes de Zelinsky (2019) sur `nthLargestPrimeFactor` (inconditionnel)
- `nthLargestPrimeFactor_spec` : spécification complète de `P_k(n)` ;
- `zelinsky_second_prime_pow_five_lt` : `P₂(n) ^ 5 < n` ;
- `zelinsky_first_two_primes_sq_mul_lt` : `P₁(n) ^ 2 * P₂(n) ^ 2 < n` ;
- `zelinsky_third_prime_pow_six_lt` : `P₃(n) ^ 6 < n` ;
- `zelinsky_kth_prime_pow_two_mul_sub_one_lt` : `1 ≤ k → P_k(n) ^ (2 * k - 1) < n`.

## Bloc 2 — Ponts vers Iannucci (1999/2000) et Goto–Ohno (2008)
- `iannucci_third_prime_lower_bounds` (`101 ^ 6 < n`, `1092315 ≤ P.m`, `α = 1 → 1261297 ≤ P.index`) ;
- `iannucci_second_prime_lower_bounds` (`10001 ^ 5 < n`, `11551155 ≤ P.m`, `α = 1 → 13338123 ≤ P.index`) ;
- `goto_ohno_largest_prime_lower_bounds` (`333333333333333334 ≤ n`, `1055723 ≤ P.m`, `α = 1 → 64365959 ≤ P.index`) ;
- `goto_ohno_and_iannucci_combined_lower_bounds` (`(10^8 + 1)^2 * (10^4 + 1)^2 < n`, `10^24 < n`).

## Bloc 3 — Congruences de Roberts (2008), `bigOmega n` et filtre anti-*spoof*
- `roberts_touchard_congruence_refinement` ;
- `euler_s_index_mod_congruences` ;
- `odd_perfect_bigOmega_identity` ;
- `odd_perfect_bigOmega_lower_bounds` ;
- `descartesSpoof_zelinsky_and_roberts_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_zr`) -/

private theorem m_pos_zr {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_zr {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_zr {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_zr {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_zr hodd hd_dvd_n

private theorem sigma_m_sq_eq_pow_mul_index_zr {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
  have h := P.hsigma_m
  change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
  rw [h]
  dsimp only [OddPerfectParams.index]
  ring

private theorem sigma_m_sq_eq_prod_components_zr {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_zr P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem prime_pow_lt_sigma_zr {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_two_eq_zr {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem p_plus_one_mul_d_eq_two_m_sq_zr {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    P.index * (P.p + 1) = 2 * P.m ^ 2 := by
  have h := P.hsigma_p
  rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  rw [h]
  ring

private theorem sigma_mul_eq_two_mul_zr {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
  rw [P.hsigma_p, P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  ring

private theorem sigma_m_sq_lt_two_m_sq_zr {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_lt_σp : P.p ^ P.α < σ 1 (P.p ^ P.α) := prime_pow_lt_sigma_zr P.hp_prime hα1
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_pow_mul_index_zr P]
    exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (index_pos_zr P)
  have hmul : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
    calc
      P.p ^ P.α * σ 1 (P.m ^ 2) < σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) :=
          Nat.mul_lt_mul_of_pos_right hp_lt_σp hσm_pos
      _ = 2 * n := sigma_mul_eq_two_mul_zr P
      _ = P.p ^ P.α * (2 * P.m ^ 2) := by
          conv_lhs => rw [P.hn_eq]
          dsimp only [OddPerfectParams.m]
          ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem odd_sq_mod_eight_zr {q : ℕ} (hq : Odd q) : q ^ 2 % 8 = 1 := by
  have hmod2 : q % 2 = 1 := Nat.odd_iff.mp hq
  have hlt : q % 8 < 8 := Nat.mod_lt q (by decide)
  rw [sq, Nat.mul_mod]
  interval_cases h : q % 8 <;> omega

private theorem odd_pow_odd_mod_eight_zr {q a : ℕ} (hq : Odd q) (ha : Odd a) :
    q ^ a % 8 = q % 8 := by
  rcases ha with ⟨b, rfl⟩
  have hsq : q ^ 2 % 8 = 1 := odd_sq_mod_eight_zr hq
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 8), one_mul, Nat.mod_mod]

private theorem sum_pow_mod_eight_zr {p : ℕ} (hp4 : p % 4 = 1) (a : ℕ) :
    (∑ i ∈ Finset.range (4 * a + 2), p ^ i) % 8 =
      if p % 8 = 1 then (if a % 2 = 0 then 2 else 6)
      else (if a % 2 = 0 then 6 else 2) := by
  have hlt : p % 8 < 8 := Nat.mod_lt p (by decide)
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases hp8 with h1 | h5
  · simp only [h1, ↓reduceIte]
    have hsum : (∑ i ∈ Finset.range (4 * a + 2), p ^ i) % 8 = (4 * a + 2) % 8 := by
      have hgen : ∀ k : ℕ, (∑ i ∈ Finset.range k, p ^ i) % 8 = k % 8 := by
        intro k
        induction k with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
        | succ k ih =>
          rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, h1, one_pow]
          omega
      exact hgen (4 * a + 2)
    rw [hsum]
    split_ifs with ha <;> omega
  · have hne1 : p % 8 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    have hsum : ∀ k : ℕ, (∑ i ∈ Finset.range (2 * k), p ^ i) % 8 = (6 * k) % 8 := by
      intro k
      induction k with
      | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Nat.add_mod, Nat.add_mod (∑ i ∈ Finset.range (2 * k), p ^ i),
          ih]
        have h2k : p ^ (2 * k) % 8 = 1 := by
          have hp2 : p ^ 2 % 8 = 1 := by rw [sq, Nat.mul_mod, h5]
          rw [pow_mul, Nat.pow_mod, hp2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 8)]
        have h2k1 : p ^ (2 * k + 1) % 8 = 5 := by
          rw [pow_succ, Nat.mul_mod, h2k, h5]
        rw [h2k, h2k1]
        omega
    have h42 : 4 * a + 2 = 2 * (2 * a + 1) := by ring
    rw [h42, hsum]
    split_ifs with ha <;> omega

private theorem list_getD_eq_getElem_zr :
    ∀ (L : List ℕ) (i d : ℕ) (hi : i < L.length), L.getD i d = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, i + 1, d, hi => list_getD_eq_getElem_zr t i d (Nat.lt_of_succ_lt_succ hi)

private theorem pairwise_gt_sort_desc_zr (S : Finset ℕ) : (S.sort (· ≥ ·)).Pairwise (· > ·) := by
  have hle : (S.sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
  have hnd : (S.sort (· ≥ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij).symm

private theorem nthLargestPrimeFactor_eq_getElem_zr {n k : ℕ} (hk1 : 1 ≤ k)
    (hk_le : k ≤ omega n) :
    ∃ hk_len : k - 1 < (n.primeFactors.sort (· ≥ ·)).length,
      nthLargestPrimeFactor n k = (n.primeFactors.sort (· ≥ ·))[k - 1]'hk_len := by
  have hlen : (n.primeFactors.sort (· ≥ ·)).length = omega n := Finset.length_sort (· ≥ ·)
  have hk_len : k - 1 < (n.primeFactors.sort (· ≥ ·)).length := by omega
  refine ⟨hk_len, ?_⟩
  unfold nthLargestPrimeFactor
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  exact list_getD_eq_getElem_zr _ (k - 1) 0 hk_len

private theorem nthLargestPrimeFactor_eq_zero_zr {n k : ℕ} (hk : k = 0 ∨ omega n < k) :
    nthLargestPrimeFactor n k = 0 := by
  unfold nthLargestPrimeFactor
  rcases hk with rfl | hgt
  · simp only [↓reduceIte]
  · have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    have hlen : (n.primeFactors.sort (· ≥ ·)).length = omega n := Finset.length_sort (· ≥ ·)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

private theorem nthLargestPrimeFactor_strict_anti_zr {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j)
    (hj_le : j ≤ omega n) :
    nthLargestPrimeFactor n j < nthLargestPrimeFactor n i := by
  have hi_le : i ≤ omega n := le_trans (Nat.le_of_lt hij) hj_le
  have hj1 : 1 ≤ j := le_trans hi1 (Nat.le_of_lt hij)
  obtain ⟨hi_len, hi_eq⟩ := nthLargestPrimeFactor_eq_getElem_zr (n := n) hi1 hi_le
  obtain ⟨hj_len, hj_eq⟩ := nthLargestPrimeFactor_eq_getElem_zr (n := n) hj1 hj_le
  rw [hi_eq, hj_eq]
  have hgt := pairwise_gt_sort_desc_zr n.primeFactors
  exact (List.pairwise_iff_getElem.mp hgt) (i - 1) (j - 1) hi_len hj_len (by omega)

private theorem prod_top_k_primeFactors_dvd_n_zr {n k : ℕ} (hn0 : n ≠ 0) (_hk1 : 1 ≤ k)
    (hk_le : k ≤ omega n) :
    let T := (Finset.range k).image (fun i ↦ nthLargestPrimeFactor n (i + 1))
    T.card = k ∧
    T ⊆ n.primeFactors ∧
    (∀ r ∈ T, nthLargestPrimeFactor n k ≤ r) ∧
    (∏ r ∈ T, r ^ n.factorization r) ∣ n := by
  intro T
  have hinj : Set.InjOn (fun i ↦ nthLargestPrimeFactor n (i + 1)) (Finset.range k : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < k := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < k := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hlt := nthLargestPrimeFactor_strict_anti_zr (n := n) (by omega : 1 ≤ i + 1)
        (by omega : i + 1 < j + 1) (le_trans (by omega : j + 1 ≤ k) hk_le)
      exact absurd heq hlt.ne'
    · rfl
    · have hlt := nthLargestPrimeFactor_strict_anti_zr (n := n) (by omega : 1 ≤ j + 1)
        (by omega : j + 1 < i + 1) (le_trans (by omega : i + 1 ≤ k) hk_le)
      exact absurd heq hlt.ne
  have hcard : T.card = k := by
    dsimp only [T]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : T ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hi' : i < k := Finset.mem_range.mp hi
    obtain ⟨hlen, heq⟩ := nthLargestPrimeFactor_eq_getElem_zr (n := n) (by omega : 1 ≤ i + 1)
      (le_trans (by omega : i + 1 ≤ k) hk_le)
    rw [heq]
    exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen)
  have hlb : ∀ r ∈ T, nthLargestPrimeFactor n k ≤ r := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hi' : i < k := Finset.mem_range.mp hi
    by_cases hik : i + 1 = k
    · rw [hik]
    · have hlt := nthLargestPrimeFactor_strict_anti_zr (n := n) (by omega : 1 ≤ i + 1)
        (by omega : i + 1 < k) hk_le
      exact le_of_lt hlt
  have hdvd : (∏ r ∈ T, r ^ n.factorization r) ∣ n := by
    have hdvd' : (∏ r ∈ T, r ^ n.factorization r) ∣ ∏ r ∈ n.primeFactors, r ^ n.factorization r :=
      ⟨∏ r ∈ n.primeFactors \ T, r ^ n.factorization r, by rw [mul_comm, Finset.prod_sdiff hsub]⟩
    have hself := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hself
    rwa [hself] at hdvd'
  exact ⟨hcard, hsub, hlb, hdvd⟩

private theorem euler_alpha_one_sigma_sq_dvd_other_zr {n q : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hq_e : P.m.factorization q = 1)
    (hp_dvd : P.p ∣ q ^ 2 + q + 1) :
    let m' := P.m / q
    let k := (q ^ 2 + q + 1) / P.p
    let t := σ 1 (m' ^ 2) / q ^ 2
    P.m = q * m' ∧ Nat.Coprime q m' ∧ q ∉ m'.primeFactors ∧ 3 ≤ omega m' ∧
    P.p * k = q ^ 2 + q + 1 ∧ 1 ≤ k ∧ Odd k ∧ Nat.Coprime q k ∧
    σ 1 (m' ^ 2) = t * q ^ 2 ∧ 3 ≤ t ∧ Odd t ∧
    σ 1 (m' ^ 2) < 2 * m' ^ 2 ∧
    2 * m' ^ 2 = k * t * (P.p + 1) ∧
    2 * n = q ^ 2 * (q ^ 2 + q + 1) * t * (P.p + 1) := by
  intro m' k t
  have hm_pos : 0 < P.m := m_pos_zr P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_m : q ∣ P.m := Nat.dvd_of_mem_primeFactors hq_mem
  have hm_eq : P.m = q * m' := (Nat.mul_div_cancel' hq_dvd_m).symm
  have hm'_pos : 0 < m' :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hq_dvd_m) hq_prime.pos
  have hq_ndvd_m' : ¬ (q ∣ m') := by
    intro hqm'
    have hq2 : q ^ 2 ∣ P.m := by
      rw [hm_eq, sq]
      exact mul_dvd_mul_left q hqm'
    have h2le : 2 ≤ P.m.factorization q :=
      (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hq2
    omega
  have hcop_qm' : Nat.Coprime q m' := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_m'
  have hq_not_m' : q ∉ m'.primeFactors := fun hmem ↦
    hq_ndvd_m' (Nat.dvd_of_mem_primeFactors hmem)
  have hω_m' : 3 ≤ omega m' := by
    have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hmpf : P.m.primeFactors = insert q m'.primeFactors := by
      conv_lhs => rw [hm_eq]
      rw [Nat.primeFactors_mul hq_prime.ne_zero hm'_pos.ne', hq_prime.primeFactors,
        Finset.singleton_union]
    have hωm : omega P.m = omega m' + 1 := by
      unfold omega
      rw [hmpf, Finset.card_insert_of_notMem hq_not_m']
    omega
  have hq_dvd_n : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hq_dvd_m (by decide)) _
  have hq_odd : Odd q := odd_of_dvd_odd_zr hodd hq_dvd_n
  have hq3 : 3 ≤ q := by
    have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hpk : P.p * k = q ^ 2 + q + 1 := Nat.mul_div_cancel' hp_dvd
  have hq_sum_odd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨a, ha⟩ := hq_odd
    refine ⟨2 * a ^ 2 + 3 * a + 1, ?_⟩
    rw [ha]
    ring
  have hk_odd : Odd k := odd_of_dvd_odd_zr hq_sum_odd ⟨P.p, by rw [← hpk, mul_comm]⟩
  have hk1 : 1 ≤ k := by
    rcases hk_odd with ⟨a, ha⟩
    rw [ha]
    omega
  have hcop_q_sum : Nat.Coprime q (q ^ 2 + q + 1) := by
    refine hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hdvd_q : q ∣ q ^ 2 + q := by
      rw [sq]
      exact dvd_add (dvd_mul_left q q) dvd_rfl
    exact hq_prime.not_dvd_one ((Nat.dvd_add_right hdvd_q).mp hdvd)
  have hcop_qk : Nat.Coprime q k := hcop_q_sum.coprime_dvd_right ⟨P.p, by rw [← hpk, mul_comm]⟩
  have hσq2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := sigma_prime_pow_two_eq_zr hq_prime
  have hσm_split : σ 1 (P.m ^ 2) = (q ^ 2 + q + 1) * σ 1 (m' ^ 2) := by
    have hm2_eq : P.m ^ 2 = q ^ 2 * m' ^ 2 := by rw [hm_eq]; ring
    rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop_qm'.pow 2 2), hσq2]
  have hd_eq : P.index = k * σ 1 (m' ^ 2) := by
    have h1 : P.p * P.index = P.p * (k * σ 1 (m' ^ 2)) := by
      calc
        P.p * P.index = P.p ^ P.α * P.index := by rw [hα1, pow_one]
        _ = σ 1 (P.m ^ 2) := (sigma_m_sq_eq_pow_mul_index_zr P).symm
        _ = (q ^ 2 + q + 1) * σ 1 (m' ^ 2) := hσm_split
        _ = (P.p * k) * σ 1 (m' ^ 2) := by rw [hpk]
        _ = P.p * (k * σ 1 (m' ^ 2)) := by ring
    exact Nat.mul_left_cancel P.hp_prime.pos h1
  have h2m2 : 2 * q ^ 2 * m' ^ 2 = k * (P.p + 1) * σ 1 (m' ^ 2) := by
    calc
      2 * q ^ 2 * m' ^ 2 = 2 * P.m ^ 2 := by rw [hm_eq]; ring
      _ = P.index * (P.p + 1) := (p_plus_one_mul_d_eq_two_m_sq_zr P hα1).symm
      _ = (k * σ 1 (m' ^ 2)) * (P.p + 1) := by rw [hd_eq]
      _ = k * (P.p + 1) * σ 1 (m' ^ 2) := by ring
  have hq_ndvd_p1 : ¬ (q ∣ P.p + 1) := by
    intro hq_p1
    have hp_neq : P.p ≠ q := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq_mem)
    have hp_odd : Odd P.p := by
      have := P.hp4
      exact Nat.odd_iff.mpr (by omega)
    rcases lt_trichotomy P.p q with hlt | heq | hgt
    · have hle : P.p + 1 < q := by
        have := Nat.odd_iff.mp hp_odd
        have := Nat.odd_iff.mp hq_odd
        omega
      have hp1_pos : 0 < P.p + 1 := Nat.succ_pos P.p
      have := Nat.le_of_dvd hp1_pos hq_p1
      omega
    · exact hp_neq heq
    · have hq_dvd_k1 : q ∣ k + 1 := by
        have hid : (P.p + 1) * k = (q ^ 2 + q) + (k + 1) := by
          calc
            (P.p + 1) * k = P.p * k + k := by ring
            _ = (q ^ 2 + q + 1) + k := by rw [hpk]
            _ = (q ^ 2 + q) + (k + 1) := by ring
        have hq_lhs : q ∣ (P.p + 1) * k := dvd_mul_of_dvd_left hq_p1 k
        have hq_q2q : q ∣ q ^ 2 + q := by rw [sq]; exact dvd_add (dvd_mul_left q q) dvd_rfl
        rw [hid] at hq_lhs
        exact (Nat.dvd_add_right hq_q2q).mp hq_lhs
      have h2_dvd_k1 : 2 ∣ k + 1 := by
        have := Nat.odd_iff.mp hk_odd
        omega
      have h2q_dvd : 2 * q ∣ k + 1 := hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1
      have h2q_le : 2 * q ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) h2q_dvd
      have hprod_le : (q + 1) * (2 * q - 1) ≤ P.p * k :=
        Nat.mul_le_mul (by omega : q + 1 ≤ P.p) (by omega : 2 * q - 1 ≤ k)
      have hmul_eq : (q + 1) * (2 * q - 1) + (q + 1) = (q + 1) * (2 * q) := by
        have hsub : (2 * q - 1) + 1 = 2 * q := by omega
        calc
          (q + 1) * (2 * q - 1) + (q + 1) = (q + 1) * ((2 * q - 1) + 1) := by ring
          _ = (q + 1) * (2 * q) := by rw [hsub]
      have hq2_le2 : q ^ 2 ≤ 2 := by
        have h1 : (q + 1) * (2 * q) = 2 * q ^ 2 + 2 * q := by ring
        have h2 : P.p * k = q ^ 2 + q + 1 := hpk
        omega
      have hq2_ge9 : 9 ≤ q ^ 2 := by
        calc
          9 = 3 ^ 2 := by decide
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
      omega
  have hcop_q_p1 : Nat.Coprime q (P.p + 1) := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_p1
  have hcop_q2_kp1 : Nat.Coprime (q ^ 2) (k * (P.p + 1)) :=
    (hcop_qk.mul_right hcop_q_p1).pow_left 2
  have hq2_dvd_σm' : q ^ 2 ∣ σ 1 (m' ^ 2) := by
    have hdvd : q ^ 2 ∣ k * (P.p + 1) * σ 1 (m' ^ 2) := ⟨2 * m' ^ 2, by rw [← h2m2]; ring⟩
    exact hcop_q2_kp1.dvd_of_dvd_mul_left hdvd
  have hσm'_eq : σ 1 (m' ^ 2) = t * q ^ 2 := (Nat.div_mul_cancel hq2_dvd_σm').symm
  have ht_odd : Odd t := by
    have hd_eq' : P.index = t * (k * q ^ 2) := by
      rw [hd_eq, hσm'_eq]
      ring
    exact odd_of_dvd_odd_zr (index_odd_zr hodd P) ⟨k * q ^ 2, hd_eq'⟩
  have ht_ne1 : t ≠ 1 := by
    intro ht1
    rw [ht1, one_mul] at hσm'_eq
    have hm'20 : m' ^ 2 ≠ 0 := pow_ne_zero 2 hm'_pos.ne'
    have hprod_eq : ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) = q ^ 2 := by
      rw [← hσm'_eq, sigma_one_eq_prod_primeFactors hm'20, Nat.primeFactors_pow m' (by decide)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hq_dvd_comp : ∀ r ∈ m'.primeFactors, q ∣ σ 1 (r ^ (2 * m'.factorization r)) := by
      intro r hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_e : 1 ≤ m'.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
      have hgt1 : 1 < σ 1 (r ^ (2 * m'.factorization r)) := by
        have hlt := prime_pow_lt_sigma_zr hr_prime (by omega : 1 ≤ 2 * m'.factorization r)
        have hge1 := Nat.one_le_pow (2 * m'.factorization r) r hr_prime.pos
        omega
      have hdvd_q2 : σ 1 (r ^ (2 * m'.factorization r)) ∣ q ^ 2 := by
        rw [← hprod_eq]
        exact Finset.dvd_prod_of_mem _ hr
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hq_prime).mp hdvd_q2
      have hj1 : 1 ≤ j := by
        by_contra hj0
        have hjz : j = 0 := by omega
        rw [hjz, pow_zero] at hj_eq
        omega
      rw [hj_eq]
      simpa only [pow_one] using pow_dvd_pow q hj1
    have hqpow_dvd : (∏ _r ∈ m'.primeFactors, q) ∣ q ^ 2 := by
      rw [← hprod_eq]
      exact Finset.prod_dvd_prod_of_dvd _ _ hq_dvd_comp
    rw [Finset.prod_const] at hqpow_dvd
    have hcard_le : m'.primeFactors.card ≤ 2 :=
      (Nat.pow_dvd_pow_iff_le_right hq_prime.one_lt).mp hqpow_dvd
    change omega m' ≤ 2 at hcard_le
    omega
  have ht3 : 3 ≤ t := by
    have ht0 : t ≠ 0 := by
      intro ht0
      have hσ_pos : 0 < σ 1 (m' ^ 2) := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun x hx ↦ Nat.pos_of_mem_divisors hx)
          ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm'_pos.ne')⟩
      have hσ_zero : σ 1 (m' ^ 2) = 0 := by rw [hσm'_eq, ht0, zero_mul]
      rw [hσ_zero] at hσ_pos
      exact Nat.lt_irrefl 0 hσ_pos
    rcases ht_odd with ⟨u, hu⟩
    rcases u with _ | u
    · exact absurd (by omega : t = 1) ht_ne1
    · omega
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 := by
    have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := sigma_m_sq_lt_two_m_sq_zr P
    have hσm'_pos : 0 < σ 1 (m' ^ 2) := by
      rw [hσm'_eq]
      exact Nat.mul_pos (by omega) (pow_pos hq_prime.pos 2)
    have hq2_lt : q ^ 2 < q ^ 2 + q + 1 := by omega
    have hmul : q ^ 2 * σ 1 (m' ^ 2) < q ^ 2 * (2 * m' ^ 2) := by
      calc
        q ^ 2 * σ 1 (m' ^ 2) < (q ^ 2 + q + 1) * σ 1 (m' ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hq2_lt hσm'_pos
        _ = σ 1 (P.m ^ 2) := hσm_split.symm
        _ < 2 * P.m ^ 2 := hσm_lt
        _ = q ^ 2 * (2 * m' ^ 2) := by rw [hm_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2m'2 : 2 * m' ^ 2 = k * t * (P.p + 1) := by
    have hmul : q ^ 2 * (2 * m' ^ 2) = q ^ 2 * (k * t * (P.p + 1)) := by
      calc
        q ^ 2 * (2 * m' ^ 2) = 2 * q ^ 2 * m' ^ 2 := by ring
        _ = k * (P.p + 1) * σ 1 (m' ^ 2) := h2m2
        _ = k * (P.p + 1) * (t * q ^ 2) := by rw [hσm'_eq]
        _ = q ^ 2 * (k * t * (P.p + 1)) := by ring
    exact Nat.mul_left_cancel (pow_pos hq_prime.pos 2) hmul
  have h2n : 2 * n = q ^ 2 * (q ^ 2 + q + 1) * t * (P.p + 1) := by
    calc
      2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := by conv_lhs => rw [P.hn_eq]
      _ = P.p * q ^ 2 * (2 * m' ^ 2) := by rw [hα1, pow_one, hm_eq]; ring
      _ = P.p * q ^ 2 * (k * t * (P.p + 1)) := by rw [h2m'2]
      _ = q ^ 2 * (P.p * k) * t * (P.p + 1) := by ring
      _ = q ^ 2 * (q ^ 2 + q + 1) * t * (P.p + 1) := by rw [hpk]
  exact ⟨hm_eq, hcop_qm', hq_not_m', hω_m', hpk, hk1, hk_odd, hcop_qk,
    hσm'_eq, ht3, ht_odd, hσm'_lt, h2m'2, h2n⟩

private theorem bigOmega_mul_zr {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [hperm.length_eq, List.length_append]

private theorem bigOmega_prime_pow_zr {q : ℕ} (hq : q.Prime) (k : ℕ) :
    bigOmega (q ^ k) = k := by
  unfold bigOmega
  rw [hq.primeFactorsList_pow, List.length_replicate]

private theorem bigOmega_radical_eq_omega_zr {n : ℕ} (_hn : n ≠ 0) :
    bigOmega (radical n) = omega n := by
  unfold radical omega
  have hprod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      bigOmega (∏ q ∈ S, q) = S.card := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, Finset.card_empty]
      unfold bigOmega
      simp only [Nat.primeFactorsList_one, List.length_nil]
    | insert a S ha ih =>
      intro hpr
      have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a S)
      have hS_pr : ∀ q ∈ S, q.Prime := fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)
      have hprod_ne0 : (∏ q ∈ S, q) ≠ 0 :=
        (Finset.prod_pos fun q hq ↦ (hS_pr q hq).pos).ne'
      rw [Finset.prod_insert ha, bigOmega_mul_zr ha_pr.ne_zero hprod_ne0,
        Finset.card_insert_of_notMem ha, ih hS_pr]
      have ha1 : bigOmega a = 1 := by
        simpa only [pow_one] using bigOmega_prime_pow_zr ha_pr 1
      omega
  exact hprod n.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq

private theorem bigOmega_ge_one_of_ne_one_zr {k : ℕ} (hk : 1 < k) : 1 ≤ bigOmega k := by
  have hk_ne1 : k ≠ 1 := by omega
  set r : ℕ := k.minFac
  have hr : r.Prime := Nat.minFac_prime hk_ne1
  have hr_dvd : r ∣ k := Nat.minFac_dvd k
  set q : ℕ := k / r
  have hmul : r * q = k := Nat.mul_div_cancel' hr_dvd
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    omega
  rw [← hmul, bigOmega_mul_zr hr.ne_zero hq0]
  have hr1 : bigOmega r = 1 := by simpa only [pow_one] using bigOmega_prime_pow_zr hr 1
  omega

private theorem bigOmega_ge_two_of_not_prime_zr {k : ℕ} (hk : 1 < k) (hnp : ¬ k.Prime) :
    2 ≤ bigOmega k := by
  have hk_ne1 : k ≠ 1 := by omega
  set r : ℕ := k.minFac
  have hr : r.Prime := Nat.minFac_prime hk_ne1
  have hr_dvd : r ∣ k := Nat.minFac_dvd k
  set q : ℕ := k / r
  have hmul : r * q = k := Nat.mul_div_cancel' hr_dvd
  have hq_pos : 0 < q :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr.pos
  have hq0 : q ≠ 0 := hq_pos.ne'
  have hq_gt1 : 1 < q := by
    by_contra hle
    have hq1 : q = 1 := le_antisymm (Nat.le_of_not_lt hle) hq_pos
    rw [hq1, mul_one] at hmul
    exact hnp (hmul ▸ hr)
  rw [← hmul, bigOmega_mul_zr hr.ne_zero hq0]
  have hr1 : bigOmega r = 1 := by simpa only [pow_one] using bigOmega_prime_pow_zr hr 1
  have hq1 := bigOmega_ge_one_of_ne_one_zr hq_gt1
  omega

/-! ### Bloc 1 — Théorèmes de Zelinsky (2019) sur `nthLargestPrimeFactor` -/

/-- **[Bloc 1 — Théorème 1]** Spécification complète de `nthLargestPrimeFactor n k` pour tout
nombre parfait impair `n`. -/
theorem nthLargestPrimeFactor_spec (n : ℕ) (hodd : Odd n) (_hperf : Nat.Perfect n) :
    (∀ k : ℕ, (k = 0 ∨ omega n < k) → nthLargestPrimeFactor n k = 0) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ omega n →
      nthLargestPrimeFactor n k ∈ n.primeFactors ∧
      (nthLargestPrimeFactor n k).Prime ∧
      Odd (nthLargestPrimeFactor n k) ∧
      3 ≤ nthLargestPrimeFactor n k ∧
      nthLargestPrimeFactor n k ∣ n) ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ omega n →
      nthLargestPrimeFactor n j < nthLargestPrimeFactor n i) := by
  refine ⟨fun k hk ↦ nthLargestPrimeFactor_eq_zero_zr hk, ?_,
    fun i j hi hij hj ↦ nthLargestPrimeFactor_strict_anti_zr hi hij hj⟩
  intro k hk1 hk_le
  obtain ⟨hlen, heq⟩ := nthLargestPrimeFactor_eq_getElem_zr hk1 hk_le
  have hmem : nthLargestPrimeFactor n k ∈ n.primeFactors := by
    rw [heq]
    exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen)
  have hpr : (nthLargestPrimeFactor n k).Prime := Nat.prime_of_mem_primeFactors hmem
  have hdvd : nthLargestPrimeFactor n k ∣ n := Nat.dvd_of_mem_primeFactors hmem
  have hod : Odd (nthLargestPrimeFactor n k) := odd_of_dvd_odd_zr hodd hdvd
  have h2le := hpr.two_le
  have hmod2 := Nat.odd_iff.mp hod
  exact ⟨hmem, hpr, hod, by omega, hdvd⟩

private theorem non_euler_mem_m_and_fact_zr {n r : ℕ} (P : OddPerfectParams n)
    (hr_mem : r ∈ n.primeFactors) (hr_nep : r ≠ P.p) :
    r ∈ P.m.primeFactors ∧ n.factorization r = 2 * P.m.factorization r ∧ 1 ≤ P.m.factorization r := by
  have hm_pos := m_pos_zr P
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hmem_m : r ∈ P.m.primeFactors := by
    have hpf := (omega_and_radical_eq_of_params n P).1
    rw [hpf, Finset.mem_insert] at hr_mem
    exact hr_mem.resolve_left hr_nep
  have hne0 : P.m.factorization r ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hmem_m
  have hp_r : P.p.factorization r = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    right; left
    intro hdvd
    exact hr_nep ((Nat.prime_dvd_prime_iff_eq hr_prime P.hp_prime).mp hdvd)
  have hn_r : n.factorization r = 2 * P.m.factorization r := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      hp_r, smul_zero, zero_add, smul_eq_mul]
  exact ⟨hmem_m, hn_r, by omega⟩

private theorem coprime_pow_mul_div_zr {n r : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors) (hr_e : P.m.factorization r = 1) :
    let A := n / r ^ 2
    n = r ^ 2 * A ∧ 0 < A ∧ (r ^ 2 + r + 1) ∣ A ∧
    (∀ q ∈ P.m.primeFactors, q ≠ r → q ^ (2 * P.m.factorization q) ∣ A) ∧
    (P.p ^ P.α ∣ A) := by
  intro A
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_nep : r ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hr_mem)
  have hr2_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_mem) 2
  have hr2_n : r ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right hr2_m2 _
  have hn_A : n = r ^ 2 * A := (Nat.mul_div_cancel' hr2_n).symm
  have hA_pos : 0 < A :=
    Nat.div_pos (Nat.le_of_dvd hperf.2 hr2_n) (pow_pos hr_prime.pos 2)
  have hr_n_mem : r ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_of_mem hr_mem
  have hnr : n.factorization r = 2 := by
    rw [(non_euler_mem_m_and_fact_zr P hr_n_mem hr_nep).2.1, hr_e]
  have hr_ndvd_A : ¬ (r ∣ A) := by
    intro hdiv
    have hr3 : r ^ 3 ∣ n := by
      rw [hn_A, show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
      exact mul_dvd_mul_left (r ^ 2) hdiv
    have hle3 : 3 ≤ n.factorization r := (hr_prime.pow_dvd_iff_le_factorization hn0).mp hr3
    omega
  have hcop_r2_A : Nat.Coprime (r ^ 2) A :=
    (hr_prime.coprime_iff_not_dvd.mpr hr_ndvd_A).pow_left 2
  have hσ_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσ_split : σ 1 (r ^ 2) * σ 1 A = (2 * r ^ 2) * A := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_r2_A, ← hn_A, hσ_n, hn_A]
    ring
  have hσ_eq : σ 1 (r ^ 2) = r ^ 2 + r + 1 := sigma_prime_pow_two_eq_zr hr_prime
  have hσ_odd : Odd (r ^ 2 + r + 1) := by
    rcases Nat.even_or_odd r with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨2 * a ^ 2 + a, ?_⟩; rw [ha]; ring
    · refine ⟨2 * a ^ 2 + 3 * a + 1, ?_⟩; rw [ha]; ring
  have hcop_2r2 : Nat.Coprime (r ^ 2 + r + 1) (2 * r ^ 2) := by
    have hcop_r : Nat.Coprime (r ^ 2 + r + 1) r := by
      rw [Nat.coprime_comm]
      refine hr_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hdvd_r : r ∣ r ^ 2 + r := by rw [sq]; exact dvd_add (dvd_mul_left r r) dvd_rfl
      exact hr_prime.not_dvd_one ((Nat.dvd_add_right hdvd_r).mp hdvd)
    exact hσ_odd.coprime_two_right.mul_right (hcop_r.pow_right 2)
  have hσ_dvd_A : r ^ 2 + r + 1 ∣ A := by
    have hdvd : r ^ 2 + r + 1 ∣ 2 * r ^ 2 * A := ⟨σ 1 A, by rw [← hσ_eq, hσ_split]⟩
    exact hcop_2r2.dvd_of_dvd_mul_left hdvd
  have hq_dvd_A : ∀ q ∈ P.m.primeFactors, q ≠ r → q ^ (2 * P.m.factorization q) ∣ A := by
    intro q hq hqr
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_e_dvd_m : q ^ P.m.factorization q ∣ P.m := Nat.ordProj_dvd P.m q
    have hq2e_dvd_m2 : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := by
      rw [mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd hq_e_dvd_m 2
    have hq2e_dvd_n : q ^ (2 * P.m.factorization q) ∣ r ^ 2 * A := by
      rw [← hn_A]
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right hq2e_dvd_m2 _
    have hcop_qr : Nat.Coprime (q ^ (2 * P.m.factorization q)) (r ^ 2) :=
      ((Nat.coprime_primes hq_prime hr_prime).mpr hqr).pow (2 * P.m.factorization q) 2
    exact hcop_qr.dvd_of_dvd_mul_left hq2e_dvd_n
  have hp_dvd_A : P.p ^ P.α ∣ A := by
    have hpα_dvd_n : P.p ^ P.α ∣ r ^ 2 * A := by
      rw [← hn_A]
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_right _ _
    have hcop_pr : Nat.Coprime (P.p ^ P.α) (r ^ 2) :=
      ((Nat.coprime_primes P.hp_prime hr_prime).mpr hr_nep.symm).pow P.α 2
    exact hcop_pr.dvd_of_dvd_mul_left hpα_dvd_n
  exact ⟨hn_A, hA_pos, hσ_dvd_A, hq_dvd_A, hp_dvd_A⟩

private theorem lcm_bound_of_prime_pow_and_lt_zr {a b : ℕ} (ha : a.Prime) (hb : b < a ^ 2)
    (hb_pos : 0 < b) :
    a * b ≤ Nat.lcm (a ^ 2) b := by
  set g := Nat.gcd (a ^ 2) b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (a ^ 2) hb_pos
  have hg_dvd_a2 : g ∣ a ^ 2 := Nat.gcd_dvd_left (a ^ 2) b
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right (a ^ 2) b
  have hg_le_b : g ≤ b := Nat.le_of_dvd hb_pos hg_dvd_b
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow ha).mp hg_dvd_a2
  have hj_lt2 : j < 2 := by
    by_contra hge2
    have hj2 : j = 2 := by omega
    rw [hj2] at hj_eq
    omega
  have hg_le_a : g ≤ a := by
    have hj1 : j = 0 ∨ j = 1 := by omega
    rcases hj1 with rfl | rfl
    · rw [hj_eq, pow_zero]; exact ha.one_le
    · rw [hj_eq, pow_one]
  have hmul : g * (a * b) ≤ g * Nat.lcm (a ^ 2) b := by
    calc
      g * (a * b) = (g * a) * b := by ring
      _ ≤ (a * a) * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right a hg_le_a)
      _ = a ^ 2 * b := by ring
      _ = Nat.gcd (a ^ 2) b * Nat.lcm (a ^ 2) b := (Nat.gcd_mul_lcm (a ^ 2) b).symm
      _ = g * Nat.lcm (a ^ 2) b := rfl
  exact Nat.le_of_mul_le_mul_left hmul hg_pos

private theorem two_mul_pow_five_lt_three_mul_zr {p q t : ℕ} (hp_pos : 0 < p) (hpq : p < q)
    (ht3 : 3 ≤ t) :
    2 * p ^ 5 < q ^ 2 * (q ^ 2 + q + 1) * t * (p + 1) := by
  have hp2_lt : p ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hpq (by decide)
  have hp2_lt_sum : p ^ 2 < q ^ 2 + q + 1 := by omega
  have h1 : p ^ 2 * p ^ 2 < q ^ 2 * (q ^ 2 + q + 1) := Nat.mul_lt_mul_of_lt_of_lt hp2_lt hp2_lt_sum
  have h2 : 3 * (p ^ 2 * p ^ 2) * p < 3 * (q ^ 2 * (q ^ 2 + q + 1)) * (p + 1) :=
    Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h1 (by decide)) (Nat.lt_succ_self p)
  have h3 : 3 * (q ^ 2 * (q ^ 2 + q + 1)) * (p + 1) ≤ t * (q ^ 2 * (q ^ 2 + q + 1)) * (p + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht3)
  have hp5_pos : 0 < p ^ 5 := pow_pos hp_pos 5
  have h2lt3 : 2 * p ^ 5 < 3 * (p ^ 2 * p ^ 2) * p := by
    have : 3 * (p ^ 2 * p ^ 2) * p = 3 * p ^ 5 := by ring
    omega
  have hrhs : t * (q ^ 2 * (q ^ 2 + q + 1)) * (p + 1) = q ^ 2 * (q ^ 2 + q + 1) * t * (p + 1) := by
    ring
  exact lt_of_lt_of_le (lt_trans h2lt3 h2) (hrhs ▸ h3)

private theorem two_mul_pow_five_lt_three_mul_self_zr {q p t : ℕ} (hq_pos : 0 < q) (hqp : q < p)
    (ht3 : 3 ≤ t) :
    2 * q ^ 5 < q ^ 2 * (q ^ 2 + q + 1) * t * (p + 1) := by
  have h1 : q ^ 2 * q ^ 2 < q ^ 2 * (q ^ 2 + q + 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hq_pos 2)
  have h2 : 3 * (q ^ 2 * q ^ 2) * q < 3 * (q ^ 2 * (q ^ 2 + q + 1)) * (p + 1) :=
    Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h1 (by decide)) (by omega)
  have h3 : 3 * (q ^ 2 * (q ^ 2 + q + 1)) * (p + 1) ≤ t * (q ^ 2 * (q ^ 2 + q + 1)) * (p + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht3)
  have hq5_pos : 0 < q ^ 5 := pow_pos hq_pos 5
  have h2lt3 : 2 * q ^ 5 < 3 * (q ^ 2 * q ^ 2) * q := by
    have : 3 * (q ^ 2 * q ^ 2) * q = 3 * q ^ 5 := by ring
    omega
  have hrhs : t * (q ^ 2 * (q ^ 2 + q + 1)) * (p + 1) = q ^ 2 * (q ^ 2 + q + 1) * t * (p + 1) := by
    ring
  exact lt_of_lt_of_le (lt_trans h2lt3 h2) (hrhs ▸ h3)

private theorem sq_add_self_add_one_lt_sq_of_odd_lt_zr {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hab : a < b) :
    a ^ 2 + a + 1 < b ^ 2 := by
  have h1 : a + 2 ≤ b := by
    have := Nat.odd_iff.mp ha
    have := Nat.odd_iff.mp hb
    omega
  have h2 : (a + 2) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : a ^ 2 + a + 1 < (a + 2) ^ 2 := by
    have : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    omega
  omega

/-- **[Bloc 1 — Théorème 2 (Zelinsky 2019, `P₂(n) ^ 5 < n`)]** :
Pour tout nombre parfait impair `n`, la puissance cinquième de son deuxième plus grand facteur
premier vérifie `P₂(n) ^ 5 < n`. -/
theorem zelinsky_second_prime_pow_five_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 2) ^ 5 < n := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  obtain ⟨hP₁_mem, hP₁_prime, hP₁_odd, hP₁_ge3, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_prime, hP₂_odd, hP₂_ge3, _⟩ := hspec.2.1 2 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm_pos := m_pos_zr P
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  by_cases hP₂_eq_p : P₂ = P.p
  · have hP₁_nep : P₁ ≠ P.p := by omega
    obtain ⟨hP₁_m, _, hP₁_e1⟩ := non_euler_mem_m_and_fact_zr P hP₁_mem hP₁_nep
    have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with hα1 | hα5
    · by_cases he1_2 : 2 ≤ P.m.factorization P₁
      · have hP₁_4_dvd : P₁ ^ 4 ∣ P.m ^ 2 := by
          have h1 : P₁ ^ 2 ∣ P.m := (hP₁_prime.pow_dvd_iff_le_factorization hm_pos.ne').mpr he1_2
          have h2 : (P₁ ^ 2) ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd h1 2
          rwa [← pow_mul] at h2
        have hn_ge : P.p * P₁ ^ 4 ≤ n := by
          have hdvd : P.p * P₁ ^ 4 ∣ n := by
            conv_rhs => rw [P.hn_eq]
            rw [hα1, pow_one]
            exact mul_dvd_mul_left P.p hP₁_4_dvd
          exact Nat.le_of_dvd hperf.2 hdvd
        have hlt : P₂ ^ 5 < P.p * P₁ ^ 4 := by
          rw [hP₂_eq_p]
          have hp4_lt : P.p ^ 4 < P₁ ^ 4 := Nat.pow_lt_pow_left (by omega : P.p < P₁) (by decide)
          calc
            P.p ^ 5 = P.p * P.p ^ 4 := by ring
            _ < P.p * P₁ ^ 4 := Nat.mul_lt_mul_of_pos_left hp4_lt P.hp_prime.pos
        omega
      · have he1_1 : P.m.factorization P₁ = 1 := by dsimp only [P₁] at he1_2 ⊢; omega
        by_cases hp_dvd : P.p ∣ P₁ ^ 2 + P₁ + 1
        · obtain ⟨_, _, _, _, _, _, _, _, _, ht3, _, _, _, h2n⟩ :=
            euler_alpha_one_sigma_sq_dvd_other_zr hodd hperf P hα1 hP₁_m he1_1 hp_dvd
          have h2n_gt : 2 * P₂ ^ 5 < 2 * n := by
            rw [hP₂_eq_p, h2n]
            exact two_mul_pow_five_lt_three_mul_zr P.hp_prime.pos (by omega : P.p < P₁) ht3
          omega
        · set A := n / P₁ ^ 2
          obtain ⟨hn_A, hA_pos, hσ_dvd_A, _, hp_dvd_A⟩ :=
            coprime_pow_mul_div_zr hperf P hP₁_m he1_1
          rw [hα1, pow_one] at hp_dvd_A
          have hcop : Nat.Coprime P.p (P₁ ^ 2 + P₁ + 1) :=
            P.hp_prime.coprime_iff_not_dvd.mpr hp_dvd
          have hA_ge : P.p * (P₁ ^ 2 + P₁ + 1) ≤ A :=
            Nat.le_of_dvd hA_pos (hcop.mul_dvd_of_dvd_of_dvd hp_dvd_A hσ_dvd_A)
          have hp2_lt : P.p ^ 2 < P₁ ^ 2 := Nat.pow_lt_pow_left (by omega : P.p < P₁) (by decide)
          have hp2_lt_sum : P.p ^ 2 < P₁ ^ 2 + P₁ + 1 := by omega
          have hmul_lt : P.p ^ 2 * P.p ^ 2 < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) :=
            Nat.mul_lt_mul_of_lt_of_lt hp2_lt hp2_lt_sum
          calc
            P₂ ^ 5 = P.p * (P.p ^ 2 * P.p ^ 2) := by rw [hP₂_eq_p]; ring
            _ < P.p * (P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1)) :=
                Nat.mul_lt_mul_of_pos_left hmul_lt P.hp_prime.pos
            _ = P₁ ^ 2 * (P.p * (P₁ ^ 2 + P₁ + 1)) := by ring
            _ ≤ P₁ ^ 2 * A := Nat.mul_le_mul_left _ hA_ge
            _ = n := hn_A.symm
    · have hp5_dvd : P.p ^ 5 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow P.p hα5) _
      have hP₁_dvd : P₁ ∣ n := Nat.dvd_of_mem_primeFactors hP₁_mem
      have hcop : Nat.Coprime (P.p ^ 5) P₁ :=
        ((Nat.coprime_primes P.hp_prime hP₁_prime).mpr hP₁_nep.symm).pow_left 5
      have hmul_le : P.p ^ 5 * P₁ ≤ n :=
        Nat.le_of_dvd hperf.2 (hcop.mul_dvd_of_dvd_of_dvd hp5_dvd hP₁_dvd)
      have hp5_lt : P.p ^ 5 < P.p ^ 5 * P₁ :=
        lt_mul_of_one_lt_right (pow_pos P.hp_prime.pos 5) hP₁_prime.one_lt
      rw [hP₂_eq_p]
      omega
  · obtain ⟨hP₂_m, _, hP₂_e1⟩ := non_euler_mem_m_and_fact_zr P hP₂_mem hP₂_eq_p
    by_cases he2_2 : 2 ≤ P.m.factorization P₂
    · have hP₂_4_dvd : P₂ ^ 4 ∣ P.m ^ 2 := by
        have h1 : P₂ ^ 2 ∣ P.m := (hP₂_prime.pow_dvd_iff_le_factorization hm_pos.ne').mpr he2_2
        have h2 : (P₂ ^ 2) ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd h1 2
        rwa [← pow_mul] at h2
      by_cases hP₁_eq_p : P₁ = P.p
      · have hα1 : 1 ≤ P.α := by have := P.hα4; omega
        have hn_ge : P.p * P₂ ^ 4 ≤ n := by
          have hdvd : P.p * P₂ ^ 4 ∣ n := by
            conv_rhs => rw [P.hn_eq]
            exact mul_dvd_mul (dvd_pow_self P.p (by omega)) hP₂_4_dvd
          exact Nat.le_of_dvd hperf.2 hdvd
        have hlt : P₂ ^ 5 < P.p * P₂ ^ 4 := by
          have hp2_gt : P₂ < P.p := by omega
          calc
            P₂ ^ 5 = P₂ * P₂ ^ 4 := by ring
            _ < P.p * P₂ ^ 4 := Nat.mul_lt_mul_of_pos_right hp2_gt (pow_pos hP₂_prime.pos 4)
        omega
      · obtain ⟨hP₁_m, _, hP₁_e1⟩ := non_euler_mem_m_and_fact_zr P hP₁_mem hP₁_eq_p
        have hP₁_2_dvd : P₁ ^ 2 ∣ P.m ^ 2 :=
          pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₁_m) 2
        have hcop : Nat.Coprime (P₁ ^ 2) (P₂ ^ 4) :=
          ((Nat.coprime_primes hP₁_prime hP₂_prime).mpr (by omega)).pow 2 4
        have hm2_dvd : P₁ ^ 2 * P₂ ^ 4 ∣ P.m ^ 2 := hcop.mul_dvd_of_dvd_of_dvd hP₁_2_dvd hP₂_4_dvd
        have hn_ge : P₁ ^ 2 * P₂ ^ 4 ≤ n := by
          have hdvd : P₁ ^ 2 * P₂ ^ 4 ∣ n := by
            conv_rhs => rw [P.hn_eq]
            exact dvd_mul_of_dvd_right hm2_dvd _
          exact Nat.le_of_dvd hperf.2 hdvd
        have hP₂_lt_sq : P₂ < P₁ ^ 2 := by
          have h1 : P₂ < P₁ := hP₂_lt_P₁
          have h2 : P₁ ≤ P₁ ^ 2 := by rw [sq]; exact Nat.le_mul_self P₁
          omega
        calc
          P₂ ^ 5 = P₂ * P₂ ^ 4 := by ring
          _ < P₁ ^ 2 * P₂ ^ 4 := Nat.mul_lt_mul_of_pos_right hP₂_lt_sq (pow_pos hP₂_prime.pos 4)
          _ ≤ n := hn_ge
    · have he2_1 : P.m.factorization P₂ = 1 := by dsimp only [P₂] at he2_2 ⊢; omega
      set A := n / P₂ ^ 2
      obtain ⟨hn_A, hA_pos, hσ_dvd_A, hq_dvd_A, hp_dvd_A⟩ :=
        coprime_pow_mul_div_zr hperf P hP₂_m he2_1
      by_cases hP₁_eq_p : P₁ = P.p
      · have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
        rcases hα_cases with hα1 | hα5
        · rw [hα1, pow_one] at hp_dvd_A
          by_cases hp_dvd : P.p ∣ P₂ ^ 2 + P₂ + 1
          · obtain ⟨_, _, _, _, _, _, _, _, _, ht3, _, _, _, h2n⟩ :=
              euler_alpha_one_sigma_sq_dvd_other_zr hodd hperf P hα1 hP₂_m he2_1 hp_dvd
            have h2n_gt : 2 * P₂ ^ 5 < 2 * n := by
              rw [h2n]
              exact two_mul_pow_five_lt_three_mul_self_zr hP₂_prime.pos (by omega : P₂ < P.p) ht3
            omega
          · have hcop : Nat.Coprime P.p (P₂ ^ 2 + P₂ + 1) :=
              P.hp_prime.coprime_iff_not_dvd.mpr hp_dvd
            have hA_ge : P.p * (P₂ ^ 2 + P₂ + 1) ≤ A :=
              Nat.le_of_dvd hA_pos (hcop.mul_dvd_of_dvd_of_dvd hp_dvd_A hσ_dvd_A)
            have h1 : P₂ ^ 3 < P.p * (P₂ ^ 2 + P₂ + 1) := by
              have hlt1 : P₂ < P.p := by omega
              have hlt2 : P₂ ^ 2 < P₂ ^ 2 + P₂ + 1 := by omega
              calc
                P₂ ^ 3 = P₂ * P₂ ^ 2 := by ring
                _ < P.p * (P₂ ^ 2 + P₂ + 1) := Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt2
            calc
              P₂ ^ 5 = P₂ ^ 2 * P₂ ^ 3 := by ring
              _ < P₂ ^ 2 * (P.p * (P₂ ^ 2 + P₂ + 1)) :=
                  Nat.mul_lt_mul_of_pos_left h1 (pow_pos hP₂_prime.pos 2)
              _ ≤ P₂ ^ 2 * A := Nat.mul_le_mul_left _ hA_ge
              _ = n := hn_A.symm
        · have hp5_dvd : P.p ^ 5 ∣ n := by
            conv_rhs => rw [P.hn_eq]
            exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow P.p hα5) _
          have hp5_le : P.p ^ 5 ≤ n := Nat.le_of_dvd hperf.2 hp5_dvd
          have hp5_gt : P₂ ^ 5 < P.p ^ 5 := Nat.pow_lt_pow_left (by omega : P₂ < P.p) (by decide)
          omega
      · obtain ⟨hP₁_m, _, hP₁_e1⟩ := non_euler_mem_m_and_fact_zr P hP₁_mem hP₁_eq_p
        have hP₁_2_dvd_A : P₁ ^ 2 ∣ A := by
          have hdvd := hq_dvd_A P₁ hP₁_m (by omega)
          have hpow : P₁ ^ 2 ∣ P₁ ^ (2 * P.m.factorization P₁) :=
            Nat.pow_dvd_pow P₁ (by dsimp only [P₁] at hP₁_e1 ⊢; omega)
          exact dvd_trans hpow hdvd
        have hsum_lt : P₂ ^ 2 + P₂ + 1 < P₁ ^ 2 :=
          sq_add_self_add_one_lt_sq_of_odd_lt_zr hP₂_odd hP₁_odd hP₂_lt_P₁
        have hlcm_dvd : Nat.lcm (P₁ ^ 2) (P₂ ^ 2 + P₂ + 1) ∣ A :=
          Nat.lcm_dvd hP₁_2_dvd_A hσ_dvd_A
        have hlcm_ge : P₁ * (P₂ ^ 2 + P₂ + 1) ≤ Nat.lcm (P₁ ^ 2) (P₂ ^ 2 + P₂ + 1) :=
          lcm_bound_of_prime_pow_and_lt_zr hP₁_prime hsum_lt (by positivity)
        have hA_ge : P₁ * (P₂ ^ 2 + P₂ + 1) ≤ A :=
          le_trans hlcm_ge (Nat.le_of_dvd hA_pos hlcm_dvd)
        have h1 : P₂ ^ 3 < P₁ * (P₂ ^ 2 + P₂ + 1) := by
          have hlt2 : P₂ ^ 2 < P₂ ^ 2 + P₂ + 1 := by omega
          calc
            P₂ ^ 3 = P₂ * P₂ ^ 2 := by ring
            _ < P₁ * (P₂ ^ 2 + P₂ + 1) := Nat.mul_lt_mul_of_lt_of_lt hP₂_lt_P₁ hlt2
        calc
          P₂ ^ 5 = P₂ ^ 2 * P₂ ^ 3 := by ring
          _ < P₂ ^ 2 * (P₁ * (P₂ ^ 2 + P₂ + 1)) :=
              Nat.mul_lt_mul_of_pos_left h1 (pow_pos hP₂_prime.pos 2)
          _ ≤ P₂ ^ 2 * A := Nat.mul_le_mul_left _ hA_ge
          _ = n := hn_A.symm

private theorem sq_lt_m_of_alpha_one_non_narrow_zr {n r : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hr_m : r ∈ P.m.primeFactors) :
    r ^ 2 < P.m := by
  have hm_pos := m_pos_zr P
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  by_cases he2 : 2 ≤ P.m.factorization r
  · have hr2_dvd : r ^ 2 ∣ P.m := (hr_prime.pow_dvd_iff_le_factorization hm_pos.ne').mpr he2
    have hm_ne : P.m ≠ r ^ 2 := by
      intro heq
      have hcard : P.m.primeFactors.card = 1 := by
        rw [heq, Nat.primeFactors_prime_pow (by decide) hr_prime, Finset.card_singleton]
      have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
      have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
      change omega P.m = 1 at hcard
      omega
    have hle := Nat.le_of_dvd hm_pos hr2_dvd
    omega
  · have hne0 : P.m.factorization r ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hr_m
    have he1 : P.m.factorization r = 1 := by omega
    set m' := P.m / r
    have hm_eq : P.m = r * m' := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hr_m)).symm
    have hm'_pos : 0 < m' :=
      Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hr_m)) hr_prime.pos
    have hcop_m' : Nat.Coprime r m' := by
      refine hr_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have h2 : r ^ 2 ∣ P.m := by rw [hm_eq, sq]; exact mul_dvd_mul_left r hdvd
      have := (hr_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2
      omega
    have hr_lt_m' : r < m' := by
      by_cases hp_dvd : P.p ∣ r ^ 2 + r + 1
      · set t := σ 1 (m' ^ 2) / r ^ 2
        obtain ⟨_, _, _, _, _, _, _, _, hσm', ht3, _, hσm'_lt, _, _⟩ :=
          euler_alpha_one_sigma_sq_dvd_other_zr hodd hperf P hα1 hr_m he1 hp_dvd
        have h3_lt : 3 * r ^ 2 < 2 * m' ^ 2 := by
          calc
            3 * r ^ 2 ≤ t * r ^ 2 := Nat.mul_le_mul_right _ ht3
            _ = σ 1 (m' ^ 2) := hσm'.symm
            _ < 2 * m' ^ 2 := hσm'_lt
        have hsq : r ^ 2 < m' ^ 2 := by omega
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      · have hσm_split : σ 1 (P.m ^ 2) = (r ^ 2 + r + 1) * σ 1 (m' ^ 2) := by
          have hm2 : P.m ^ 2 = r ^ 2 * m' ^ 2 := by rw [hm_eq]; ring
          rw [hm2, isMultiplicative_sigma.map_mul_of_coprime (hcop_m'.pow 2 2),
            sigma_prime_pow_two_eq_zr hr_prime]
        have hσ_dvd_d : r ^ 2 + r + 1 ∣ P.index := by
          have h1 : r ^ 2 + r + 1 ∣ P.p * P.index := by
            have h1' : σ 1 (P.m ^ 2) = P.p * P.index := by
              have h := sigma_m_sq_eq_pow_mul_index_zr P
              rwa [hα1, pow_one] at h
            rw [← h1', hσm_split]
            exact dvd_mul_right _ _
          have hcop_p : Nat.Coprime (r ^ 2 + r + 1) P.p :=
            (P.hp_prime.coprime_iff_not_dvd.mpr hp_dvd).symm
          exact hcop_p.dvd_of_dvd_mul_left h1
        have hd_dvd_m2 : P.index ∣ r ^ 2 * m' ^ 2 := by
          have hm2_eq : P.m ^ 2 = r ^ 2 * m' ^ 2 := by rw [hm_eq]; ring
          rw [← hm2_eq]
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]
          exact ⟨P.s * P.v ^ 2, by ring⟩
        have hcop_r_sum : Nat.Coprime (r ^ 2 + r + 1) (r ^ 2) := by
          refine Nat.Coprime.pow_right 2 ?_
          rw [Nat.coprime_comm]
          refine hr_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
          have h2 : r ∣ r ^ 2 + r := by rw [sq]; exact dvd_add (dvd_mul_left r r) dvd_rfl
          exact hr_prime.not_dvd_one ((Nat.dvd_add_right h2).mp hdvd)
        have hsum_dvd_m'2 : r ^ 2 + r + 1 ∣ m' ^ 2 :=
          hcop_r_sum.dvd_of_dvd_mul_left (dvd_trans hσ_dvd_d hd_dvd_m2)
        have hle_m'2 : r ^ 2 + r + 1 ≤ m' ^ 2 :=
          Nat.le_of_dvd (pow_pos hm'_pos 2) hsum_dvd_m'2
        have hsq : r ^ 2 < m' ^ 2 := by omega
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
    rw [hm_eq]
    calc
      r ^ 2 = r * r := by ring
      _ < r * m' := Nat.mul_lt_mul_of_pos_left hr_lt_m' hr_prime.pos

private theorem euler_lt_other_m_of_alpha_one_zr {n q : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_m : q ∈ P.m.primeFactors) (hq_e : P.m.factorization q = 1) (hp_lt_q : P.p < q) :
    P.p < P.m / q := by
  have hm_pos := m_pos_zr P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_m
  set m' := P.m / q
  have hm_eq : P.m = q * m' := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq_m)).symm
  have hm'_pos : 0 < m' :=
    Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq_m)) hq_prime.pos
  have hcop_m' : Nat.Coprime q m' := by
    refine hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have h2 : q ^ 2 ∣ P.m := by rw [hm_eq, sq]; exact mul_dvd_mul_left q hdvd
    have := (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2
    omega
  by_cases hp_dvd : P.p ∣ q ^ 2 + q + 1
  · set t := σ 1 (m' ^ 2) / q ^ 2
    obtain ⟨_, _, _, _, hpk, hk1, _, _, _, ht3, _, _, h2m'2, _⟩ :=
      euler_alpha_one_sigma_sq_dvd_other_zr hodd hperf P hα1 hq_m hq_e hp_dvd
    have h1 : q ^ 2 < P.p * (q ^ 2 + q + 1) / P.p := by
      rw [Nat.mul_div_cancel_left _ P.hp_prime.pos]
      omega
    have h2 : 3 * q ^ 2 < 2 * m' ^ 2 := by
      have hk_pos : 0 < (q ^ 2 + q + 1) / P.p := hk1
      have hq2_lt_pk : q ^ 2 < P.p * ((q ^ 2 + q + 1) / P.p) := by rw [hpk]; omega
      have h3q2 : 3 * q ^ 2 < 3 * (P.p * ((q ^ 2 + q + 1) / P.p)) :=
        Nat.mul_lt_mul_of_pos_left hq2_lt_pk (by decide)
      have hlt_p1 : 3 * P.p < t * (P.p + 1) := by
        have hlt1 : 3 * P.p < 3 * (P.p + 1) := by omega
        have hle2 : 3 * (P.p + 1) ≤ t * (P.p + 1) := Nat.mul_le_mul_right _ ht3
        exact lt_of_lt_of_le hlt1 hle2
      have hmul : (3 * P.p) * ((q ^ 2 + q + 1) / P.p) <
          (t * (P.p + 1)) * ((q ^ 2 + q + 1) / P.p) :=
        Nat.mul_lt_mul_of_pos_right hlt_p1 hk_pos
      have hlhs : (3 * P.p) * ((q ^ 2 + q + 1) / P.p) = 3 * (P.p * ((q ^ 2 + q + 1) / P.p)) := by
        ring
      have hrhs : (t * (P.p + 1)) * ((q ^ 2 + q + 1) / P.p) =
          (q ^ 2 + q + 1) / P.p * t * (P.p + 1) := by ring
      rw [hlhs, hrhs, ← h2m'2] at hmul
      exact lt_trans h3q2 hmul
    have hp2_lt : P.p ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hp_lt_q (by decide)
    have hsq : P.p ^ 2 < m' ^ 2 := by omega
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  · have hσm_split : σ 1 (P.m ^ 2) = (q ^ 2 + q + 1) * σ 1 (m' ^ 2) := by
      have hm2 : P.m ^ 2 = q ^ 2 * m' ^ 2 := by rw [hm_eq]; ring
      rw [hm2, isMultiplicative_sigma.map_mul_of_coprime (hcop_m'.pow 2 2),
        sigma_prime_pow_two_eq_zr hq_prime]
    have hσ_dvd_d : q ^ 2 + q + 1 ∣ P.index := by
      have h1 : q ^ 2 + q + 1 ∣ P.p * P.index := by
        have h1' : σ 1 (P.m ^ 2) = P.p * P.index := by
          have h := sigma_m_sq_eq_pow_mul_index_zr P
          rwa [hα1, pow_one] at h
        rw [← h1', hσm_split]
        exact dvd_mul_right _ _
      have hcop_p : Nat.Coprime (q ^ 2 + q + 1) P.p :=
        (P.hp_prime.coprime_iff_not_dvd.mpr hp_dvd).symm
      exact hcop_p.dvd_of_dvd_mul_left h1
    have hd_dvd_m2 : P.index ∣ q ^ 2 * m' ^ 2 := by
      have hm2_eq : P.m ^ 2 = q ^ 2 * m' ^ 2 := by rw [hm_eq]; ring
      rw [← hm2_eq]
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    have hcop_q_sum : Nat.Coprime (q ^ 2 + q + 1) (q ^ 2) := by
      refine Nat.Coprime.pow_right 2 ?_
      rw [Nat.coprime_comm]
      refine hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have h2 : q ∣ q ^ 2 + q := by rw [sq]; exact dvd_add (dvd_mul_left q q) dvd_rfl
      exact hq_prime.not_dvd_one ((Nat.dvd_add_right h2).mp hdvd)
    have hsum_dvd_m'2 : q ^ 2 + q + 1 ∣ m' ^ 2 :=
      hcop_q_sum.dvd_of_dvd_mul_left (dvd_trans hσ_dvd_d hd_dvd_m2)
    have hle_m'2 : q ^ 2 + q + 1 ≤ m' ^ 2 :=
      Nat.le_of_dvd (pow_pos hm'_pos 2) hsum_dvd_m'2
    have hp2_lt : P.p ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hp_lt_q (by decide)
    have hsq : P.p ^ 2 < m' ^ 2 := by omega
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq

/-- **[Bloc 1 — Théorème 3 (Zelinsky 2019, `P₁(n) ^ 2 * P₂(n) ^ 2 < n`)]** :
Pour tout nombre parfait impair `n`, `P₁(n) ^ 2 * P₂(n) ^ 2 < n`. -/
theorem zelinsky_first_two_primes_sq_mul_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1) ^ 2 * (nthLargestPrimeFactor n 2) ^ 2 < n := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  obtain ⟨hP₁_mem, hP₁_prime, _, hP₁_ge3, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_prime, _, hP₂_ge3, _⟩ := hspec.2.1 2 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm_pos := m_pos_zr P
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  by_cases hP₁_eq_p : P₁ = P.p
  · have hP₂_nep : P₂ ≠ P.p := by omega
    obtain ⟨hP₂_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₂_mem hP₂_nep
    have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with hα1 | hα5
    · by_cases hm_lt_p : P.m < P.p
      · obtain ⟨hs1, hvu, _, _, hωv4, _, _, _, q', hq'_mem, hq'7, he'2, _, hu_eq, _,
            _, h2v2, _, _, _⟩ :=
          dris_narrow_band_characterization n hodd hperf P hα1 hm_lt_p
        have hm_eq_uv : P.m = P.u * P.v := by
          dsimp only [OddPerfectParams.m]
          rw [hs1, one_mul]
        have hP₂_dvd_m : P₂ ∣ P.m := Nat.dvd_of_mem_primeFactors hP₂_m
        have h2P₂_lt_u2 : 2 * P₂ ^ 2 < P.u ^ 2 := by
          rw [hm_eq_uv] at hP₂_dvd_m
          rcases hP₂_prime.dvd_mul.mp hP₂_dvd_m with hP₂_u | hP₂_v
          · have hq'_prime : q'.Prime := Nat.prime_of_mem_primeFactors hq'_mem
            have hP₂_dvd_q' : P₂ ∣ q' := by
              rw [hu_eq] at hP₂_u
              exact hP₂_prime.dvd_of_dvd_pow hP₂_u
            have hP₂_eq_q' : P₂ = q' := (Nat.prime_dvd_prime_iff_eq hP₂_prime hq'_prime).mp hP₂_dvd_q'
            have he'4 : 4 ≤ 2 * P.m.factorization q' := by omega
            have hP₂_4_le : P₂ ^ 4 ≤ P.u ^ 2 := by
              rw [hu_eq, ← pow_mul, mul_comm, hP₂_eq_q']
              exact Nat.pow_le_pow_right hq'_prime.pos he'4
            have hP₂_7 : 7 ≤ P₂ := hP₂_eq_q' ▸ hq'7
            have hP₂_sq_ge49 : 49 ≤ P₂ ^ 2 := by
              calc
                49 = 7 ^ 2 := by decide
                _ ≤ P₂ ^ 2 := Nat.pow_le_pow_left hP₂_7 2
            have h2lt : 2 * P₂ ^ 2 < P₂ ^ 2 * P₂ ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hP₂_prime.pos 2)
            have hsq4 : P₂ ^ 2 * P₂ ^ 2 = P₂ ^ 4 := by ring
            omega
          · have hP₂_v_mem : P₂ ∈ P.v.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hP₂_prime, hP₂_v, P.hv_pos.ne'⟩
            have hcard_er : 3 ≤ (P.v.primeFactors.erase P₂).card := by
              rw [Finset.card_erase_of_mem hP₂_v_mem]
              change 3 ≤ omega P.v - 1
              omega
            have hprod_ge27 : 27 ≤ ∏ r ∈ P.v.primeFactors.erase P₂, r := by
              have h1 : ∏ _r ∈ P.v.primeFactors.erase P₂, (3 : ℕ) ≤
                  ∏ r ∈ P.v.primeFactors.erase P₂, r := by
                refine Finset.prod_le_prod fun r hr ↦ ?_
                have hr_mem : r ∈ P.v.primeFactors := Finset.mem_of_mem_erase hr
                have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
                have hr_dvd_v : r ∣ P.v := Nat.dvd_of_mem_primeFactors hr_mem
                have hr_dvd_n : r ∣ n := by
                  conv_rhs => rw [P.hn_eq]
                  have hr_m : r ∣ P.m := dvd_mul_of_dvd_right hr_dvd_v _
                  exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide)) _
                have hr_odd : Odd r := odd_of_dvd_odd_zr hodd hr_dvd_n
                have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd
                omega
              rw [Finset.prod_const] at h1
              have h27 : 27 ≤ 3 ^ (P.v.primeFactors.erase P₂).card := by
                calc
                  27 = 3 ^ 3 := by decide
                  _ ≤ 3 ^ (P.v.primeFactors.erase P₂).card := Nat.pow_le_pow_right (by decide) hcard_er
              omega
            have hprod_dvd_v : P₂ * (∏ r ∈ P.v.primeFactors.erase P₂, r) ∣ P.v := by
              have hrad_v : P₂ * (∏ r ∈ P.v.primeFactors.erase P₂, r) = radical P.v := by
                unfold radical
                exact Finset.mul_prod_erase P.v.primeFactors (fun r ↦ r) hP₂_v_mem
              rw [hrad_v]
              exact (radical_dvd_self P.hv_pos.ne').1
            have hv_ge : 27 * P₂ ≤ P.v := by
              have hle := Nat.le_of_dvd P.hv_pos hprod_dvd_v
              have h27_le := Nat.mul_le_mul_left P₂ hprod_ge27
              rw [mul_comm P₂ 27] at h27_le
              exact le_trans h27_le hle
            have hv_sq : 729 * P₂ ^ 2 ≤ P.v ^ 2 := by
              calc
                729 * P₂ ^ 2 = (27 * P₂) ^ 2 := by ring
                _ ≤ P.v ^ 2 := Nat.pow_le_pow_left hv_ge 2
            have hvu_sq : P.v ^ 2 < P.u ^ 2 := Nat.pow_lt_pow_left hvu (by decide)
            omega
        have hp_lt_2v2 : P.p < 2 * P.v ^ 2 := by omega
        have hm2_eq : P.m ^ 2 = P.u ^ 2 * P.v ^ 2 := by rw [hm_eq_uv]; ring
        have hmul_lt : 2 * (P.p * P₂ ^ 2) < 2 * P.m ^ 2 := by
          calc
            2 * (P.p * P₂ ^ 2) = P.p * (2 * P₂ ^ 2) := by ring
            _ < P.p * P.u ^ 2 := Nat.mul_lt_mul_of_pos_left h2P₂_lt_u2 P.hp_prime.pos
            _ < (2 * P.v ^ 2) * P.u ^ 2 :=
                Nat.mul_lt_mul_of_pos_right hp_lt_2v2 (pow_pos P.hu_pos 2)
            _ = 2 * P.m ^ 2 := by rw [hm2_eq]; ring
        have hp_m2 : P.p * P₂ ^ 2 < P.m ^ 2 := by omega
        rw [hP₁_eq_p]
        calc
          P.p ^ 2 * P₂ ^ 2 = P.p * (P.p * P₂ ^ 2) := by ring
          _ < P.p * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left hp_m2 P.hp_prime.pos
          _ = n := by conv_rhs => rw [P.hn_eq, hα1, pow_one]
      · have hp_lt_m : P.p < P.m := by
          have hne : P.p ≠ P.m := by
            have h := euler_power_ne_square_root n P
            rwa [hα1, pow_one] at h
          omega
        have hP₂_sq_lt_m : P₂ ^ 2 < P.m :=
          sq_lt_m_of_alpha_one_non_narrow_zr hodd hperf P hα1 hP₂_m
        have hp_m2 : P.p * P₂ ^ 2 < P.m ^ 2 := by
          calc
            P.p * P₂ ^ 2 < P.m * P₂ ^ 2 := Nat.mul_lt_mul_of_pos_right hp_lt_m (pow_pos hP₂_prime.pos 2)
            _ < P.m * P.m := Nat.mul_lt_mul_of_pos_left hP₂_sq_lt_m hm_pos
            _ = P.m ^ 2 := by ring
        rw [hP₁_eq_p]
        calc
          P.p ^ 2 * P₂ ^ 2 = P.p * (P.p * P₂ ^ 2) := by ring
          _ < P.p * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left hp_m2 P.hp_prime.pos
          _ = n := by conv_rhs => rw [P.hn_eq, hα1, pow_one]
    · have hp5_dvd : P.p ^ 5 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow P.p hα5) _
      have hP₂_2_dvd : P₂ ^ 2 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₂_m) 2) _
      have hcop : Nat.Coprime (P.p ^ 5) (P₂ ^ 2) :=
        ((Nat.coprime_primes P.hp_prime hP₂_prime).mpr hP₂_nep.symm).pow 5 2
      have hmul_le : P.p ^ 5 * P₂ ^ 2 ≤ n :=
        Nat.le_of_dvd hperf.2 (hcop.mul_dvd_of_dvd_of_dvd hp5_dvd hP₂_2_dvd)
      have hp2_lt_p5 : P.p ^ 2 < P.p ^ 5 := by
        have hp3_gt1 : 1 < P.p ^ 3 := by
          have : 1 < P.p := P.hp_prime.one_lt
          calc
            1 = 1 ^ 3 := by decide
            _ < P.p ^ 3 := Nat.pow_lt_pow_left this (by decide)
        have h1 : P.p ^ 2 < P.p ^ 2 * P.p ^ 3 := lt_mul_of_one_lt_right (pow_pos P.hp_prime.pos 2) hp3_gt1
        have h2 : P.p ^ 2 * P.p ^ 3 = P.p ^ 5 := by ring
        omega
      rw [hP₁_eq_p]
      calc
        P.p ^ 2 * P₂ ^ 2 < P.p ^ 5 * P₂ ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hp2_lt_p5 (pow_pos hP₂_prime.pos 2)
        _ ≤ n := hmul_le
  · obtain ⟨hP₁_m, _, hP₁_e1⟩ := non_euler_mem_m_and_fact_zr P hP₁_mem hP₁_eq_p
    by_cases hP₂_eq_p : P₂ = P.p
    · have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
      rcases hα_cases with hα1 | hα5
      · by_cases he1_2 : 2 ≤ P.m.factorization P₁
        · have hP₁_4_dvd : P₁ ^ 4 ∣ P.m ^ 2 := by
            have h1 : P₁ ^ 2 ∣ P.m := (hP₁_prime.pow_dvd_iff_le_factorization hm_pos.ne').mpr he1_2
            have h2 : (P₁ ^ 2) ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd h1 2
            rwa [← pow_mul] at h2
          have hn_ge : P.p * P₁ ^ 4 ≤ n := by
            conv_rhs => rw [P.hn_eq, hα1, pow_one]
            exact Nat.le_of_dvd (Nat.mul_pos P.hp_prime.pos (pow_pos hm_pos 2))
              (mul_dvd_mul_left P.p hP₁_4_dvd)
          have hP₁_gt_p : P.p < P₁ := by omega
          have hp2_lt : P.p ^ 2 < P₁ ^ 2 := Nat.pow_lt_pow_left hP₁_gt_p (by decide)
          rw [hP₂_eq_p]
          calc
            P₁ ^ 2 * P.p ^ 2 < P₁ ^ 2 * P₁ ^ 2 :=
                Nat.mul_lt_mul_of_pos_left hp2_lt (pow_pos hP₁_prime.pos 2)
            _ = P₁ ^ 4 := by ring
            _ < P.p * P₁ ^ 4 := lt_mul_of_one_lt_left (pow_pos hP₁_prime.pos 4) P.hp_prime.one_lt
            _ ≤ n := hn_ge
        · have he1_1 : P.m.factorization P₁ = 1 := by dsimp only [P₁] at he1_2 ⊢; omega
          set m' := P.m / P₁
          have hm_eq : P.m = P₁ * m' := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₁_m)).symm
          have hm'_pos : 0 < m' :=
            Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hP₁_m)) hP₁_prime.pos
          have hp_lt_m' : P.p < m' :=
            euler_lt_other_m_of_alpha_one_zr hodd hperf P hα1 hP₁_m he1_1 (by omega : P.p < P₁)
          have hp2_lt_m'2 : P.p ^ 2 < m' ^ 2 := Nat.pow_lt_pow_left hp_lt_m' (by decide)
          have hn_eq : n = P.p * P₁ ^ 2 * m' ^ 2 := by
            have hn_pm : n = P.p * P.m ^ 2 := by
              conv_lhs => rw [P.hn_eq, hα1, pow_one]
            calc
              n = P.p * P.m ^ 2 := hn_pm
              _ = P.p * (P₁ * m') ^ 2 := by rw [hm_eq]
              _ = P.p * P₁ ^ 2 * m' ^ 2 := by ring
          rw [hP₂_eq_p]
          calc
            P₁ ^ 2 * P.p ^ 2 < P₁ ^ 2 * m' ^ 2 :=
                Nat.mul_lt_mul_of_pos_left hp2_lt_m'2 (pow_pos hP₁_prime.pos 2)
            _ < P.p * (P₁ ^ 2 * m' ^ 2) :=
                lt_mul_of_one_lt_left (Nat.mul_pos (pow_pos hP₁_prime.pos 2) (pow_pos hm'_pos 2))
                  P.hp_prime.one_lt
            _ = P.p * P₁ ^ 2 * m' ^ 2 := by ring
            _ = n := hn_eq.symm
      · have hp5_dvd : P.p ^ 5 ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow P.p hα5) _
        have hP₁_2_dvd : P₁ ^ 2 ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₁_m) 2) _
        have hcop : Nat.Coprime (P.p ^ 5) (P₁ ^ 2) :=
          ((Nat.coprime_primes P.hp_prime hP₁_prime).mpr (Ne.symm hP₁_eq_p)).pow 5 2
        have hmul_le : P.p ^ 5 * P₁ ^ 2 ≤ n :=
          Nat.le_of_dvd hperf.2 (hcop.mul_dvd_of_dvd_of_dvd hp5_dvd hP₁_2_dvd)
        have hp2_lt_p5 : P.p ^ 2 < P.p ^ 5 := by
          have hp3_gt1 : 1 < P.p ^ 3 := by
            calc
              1 = 1 ^ 3 := by decide
              _ < P.p ^ 3 := Nat.pow_lt_pow_left P.hp_prime.one_lt (by decide)
          have h1 : P.p ^ 2 < P.p ^ 2 * P.p ^ 3 := lt_mul_of_one_lt_right (pow_pos P.hp_prime.pos 2) hp3_gt1
          have h2 : P.p ^ 2 * P.p ^ 3 = P.p ^ 5 := by ring
          omega
        rw [hP₂_eq_p]
        calc
          P₁ ^ 2 * P.p ^ 2 < P₁ ^ 2 * P.p ^ 5 :=
              Nat.mul_lt_mul_of_pos_left hp2_lt_p5 (pow_pos hP₁_prime.pos 2)
          _ = P.p ^ 5 * P₁ ^ 2 := by ring
          _ ≤ n := hmul_le
    · obtain ⟨hP₂_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₂_mem hP₂_eq_p
      have hp_dvd : P.p ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
      have hP₁_2_dvd : P₁ ^ 2 ∣ P.m ^ 2 :=
        pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₁_m) 2
      have hP₂_2_dvd : P₂ ^ 2 ∣ P.m ^ 2 :=
        pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₂_m) 2
      have hcop12 : Nat.Coprime (P₁ ^ 2) (P₂ ^ 2) :=
        ((Nat.coprime_primes hP₁_prime hP₂_prime).mpr (by omega)).pow 2 2
      have h12_dvd_m2 : P₁ ^ 2 * P₂ ^ 2 ∣ P.m ^ 2 := hcop12.mul_dvd_of_dvd_of_dvd hP₁_2_dvd hP₂_2_dvd
      have h12_dvd_n : P₁ ^ 2 * P₂ ^ 2 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right h12_dvd_m2 _
      have hcop_p1 : Nat.Coprime P.p (P₁ ^ 2) :=
        ((Nat.coprime_primes P.hp_prime hP₁_prime).mpr (Ne.symm hP₁_eq_p)).pow_right 2
      have hcop_p2 : Nat.Coprime P.p (P₂ ^ 2) :=
        ((Nat.coprime_primes P.hp_prime hP₂_prime).mpr (Ne.symm hP₂_eq_p)).pow_right 2
      have hmul_le : P.p * (P₁ ^ 2 * P₂ ^ 2) ≤ n :=
        Nat.le_of_dvd hperf.2 ((hcop_p1.mul_right hcop_p2).mul_dvd_of_dvd_of_dvd hp_dvd h12_dvd_n)
      have hlt : P₁ ^ 2 * P₂ ^ 2 < P.p * (P₁ ^ 2 * P₂ ^ 2) :=
        lt_mul_of_one_lt_left (Nat.mul_pos (pow_pos hP₁_prime.pos 2) (pow_pos hP₂_prime.pos 2))
          P.hp_prime.one_lt
      omega

private theorem gcd_prime_mul_prime_sq_div_lt_zr {p c X : ℕ} (hp : p.Prime) (hc : c.Prime)
    (hpc : p ≠ c) (hX_pos : 0 < X) (hX_lt_pc : X < p * c) (hX_lt_c2 : X < c ^ 2) :
    let g := Nat.gcd (p * c ^ 2) X
    let q := (p * c ^ 2) / g
    g * q = p * c ^ 2 ∧ (p * c ≤ q ∨ c ^ 2 ≤ q) := by
  intro g q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (p * c ^ 2) hX_pos
  have hg_dvd : g ∣ p * c ^ 2 := Nat.gcd_dvd_left (p * c ^ 2) X
  have hg_dvd_X : g ∣ X := Nat.gcd_dvd_right (p * c ^ 2) X
  have hg_le_X : g ≤ X := Nat.le_of_dvd hX_pos hg_dvd_X
  have hgq : g * q = p * c ^ 2 := Nat.mul_div_cancel' hg_dvd
  have hdisj : p * c ≤ q ∨ c ^ 2 ≤ q := by
    by_cases hpg : p ∣ g
    · have hcg : ¬ (c ∣ g) := by
        intro hcg
        have hpc_dvd : p * c ∣ g :=
          ((Nat.coprime_primes hp hc).mpr hpc).mul_dvd_of_dvd_of_dvd hpg hcg
        have hpc_le : p * c ≤ g := Nat.le_of_dvd hg_pos hpc_dvd
        omega
      have hcop_gc2 : Nat.Coprime g (c ^ 2) :=
        (hc.coprime_iff_not_dvd.mpr hcg).symm.pow_right 2
      have hg_dvd_p : g ∣ p := hcop_gc2.dvd_of_dvd_mul_right hg_dvd
      have hq_ge : c ^ 2 ≤ q := by
        have hg_le_p : g ≤ p := Nat.le_of_dvd hp.pos hg_dvd_p
        have hmul : g * c ^ 2 ≤ g * q := by
          calc
            g * c ^ 2 ≤ p * c ^ 2 := Nat.mul_le_mul_right _ hg_le_p
            _ = g * q := hgq.symm
        exact Nat.le_of_mul_le_mul_left hmul hg_pos
      exact Or.inr hq_ge
    · have hcop_pg : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr hpg
      have hg_dvd_c2 : g ∣ c ^ 2 := hcop_pg.symm.dvd_of_dvd_mul_left hg_dvd
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hc).mp hg_dvd_c2
      have hj_lt2 : j < 2 := by
        by_contra hge2
        have hj2 : j = 2 := by omega
        rw [hj2] at hj_eq
        omega
      have hg_le_c : g ≤ c := by
        have hj1 : j = 0 ∨ j = 1 := by omega
        rcases hj1 with rfl | rfl
        · rw [hj_eq, pow_zero]; exact hc.one_le
        · rw [hj_eq, pow_one]
      have hq_ge : p * c ≤ q := by
        have hmul : g * (p * c) ≤ g * q := by
          calc
            g * (p * c) = p * c * g := by ring
            _ ≤ p * c * c := Nat.mul_le_mul_left _ hg_le_c
            _ = p * c ^ 2 := by ring
            _ = g * q := hgq.symm
        exact Nat.le_of_mul_le_mul_left hmul hg_pos
      exact Or.inl hq_ge
  exact ⟨hgq, hdisj⟩

private theorem third_prime_alpha_one_other_case_zr {n P₃ c : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₃_prime : P₃.Prime) (hP₃_odd : Odd P₃) (hP₃_m : P₃ ∈ P.m.primeFactors)
    (hc_prime : c.Prime) (hc_odd : Odd c) (hc_m : c ∈ P.m.primeFactors)
    (hc_ne_p : c ≠ P.p) (hc_ne_P₃ : c ≠ P₃)
    (hP₃_lt_c : P₃ < c) (hP₃_lt_p : P₃ < P.p) (hfour : P₃ + 4 ≤ max P.p c) :
    P₃ ^ 6 < n := by
  have hm_pos := m_pos_zr P
  have hp_odd : Odd P.p := by have := P.hp4; exact Nat.odd_iff.mpr (by omega)
  by_cases he3_2 : 2 ≤ P.m.factorization P₃
  · have hP₃_4 : P₃ ^ 4 ∣ P.m ^ 2 := by
      have h1 : P₃ ^ 2 ∣ P.m := (hP₃_prime.pow_dvd_iff_le_factorization hm_pos.ne').mpr he3_2
      have h2 : (P₃ ^ 2) ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd h1 2
      rwa [← pow_mul] at h2
    have hc_2 : c ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hc_m) 2
    have hcop : Nat.Coprime (c ^ 2) (P₃ ^ 4) :=
      ((Nat.coprime_primes hc_prime hP₃_prime).mpr hc_ne_P₃).pow 2 4
    have hm2_dvd : c ^ 2 * P₃ ^ 4 ∣ P.m ^ 2 := hcop.mul_dvd_of_dvd_of_dvd hc_2 hP₃_4
    have hn_ge : P.p * (c ^ 2 * P₃ ^ 4) ≤ n := by
      conv_rhs => rw [P.hn_eq, hα1, pow_one]
      exact Nat.le_of_dvd (Nat.mul_pos P.hp_prime.pos (pow_pos hm_pos 2))
        (mul_dvd_mul_left P.p hm2_dvd)
    have hlt : P₃ ^ 6 < P.p * (c ^ 2 * P₃ ^ 4) := by
      have h1 : P₃ ^ 2 < c ^ 2 := Nat.pow_lt_pow_left hP₃_lt_c (by decide)
      have hp1 : 1 < P.p := P.hp_prime.one_lt
      have h2 : 1 * (P₃ ^ 2 * P₃ ^ 4) < P.p * (c ^ 2 * P₃ ^ 4) :=
        Nat.mul_lt_mul_of_lt_of_lt hp1
          (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hP₃_prime.pos 4))
      have h3 : P₃ ^ 6 = 1 * (P₃ ^ 2 * P₃ ^ 4) := by ring
      omega
    omega
  · have hne0 : P.m.factorization P₃ ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hP₃_m
    have he3_1 : P.m.factorization P₃ = 1 := by omega
    set A := n / P₃ ^ 2
    obtain ⟨hn_A, hA_pos, hσ_dvd_A, hq_dvd_A, hp_dvd_A⟩ :=
      coprime_pow_mul_div_zr hperf P hP₃_m he3_1
    rw [hα1, pow_one] at hp_dvd_A
    have hc_e1 : 1 ≤ P.m.factorization c :=
      (hc_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hc_m)
    have hc_2_dvd_A : c ^ 2 ∣ A :=
      dvd_trans (Nat.pow_dvd_pow c (by omega : 2 ≤ 2 * P.m.factorization c))
        (hq_dvd_A c hc_m hc_ne_P₃)
    have hcop_p_c2 : Nat.Coprime P.p (c ^ 2) :=
      ((Nat.coprime_primes P.hp_prime hc_prime).mpr hc_ne_p.symm).pow_right 2
    have hpc2_dvd_A : P.p * c ^ 2 ∣ A := hcop_p_c2.mul_dvd_of_dvd_of_dvd hp_dvd_A hc_2_dvd_A
    have h1 : P₃ + 2 ≤ c := by
      have := Nat.odd_iff.mp hP₃_odd; have := Nat.odd_iff.mp hc_odd; omega
    have h2 : P₃ + 2 ≤ P.p := by
      have := Nat.odd_iff.mp hP₃_odd; have := Nat.odd_iff.mp hp_odd; omega
    have hX_lt_c2 : P₃ ^ 2 + P₃ + 1 < c ^ 2 :=
      sq_add_self_add_one_lt_sq_of_odd_lt_zr hP₃_odd hc_odd hP₃_lt_c
    have hX_lt_pc : P₃ ^ 2 + P₃ + 1 < P.p * c := by
      have hprod_ge : (P₃ + 2) * (P₃ + 4) ≤ P.p * c := by
        rcases le_total P.p c with hle | hle
        · have hmax : max P.p c = c := max_eq_right hle
          rw [hmax] at hfour
          exact Nat.mul_le_mul h2 hfour
        · have hmax : max P.p c = P.p := max_eq_left hle
          rw [hmax] at hfour
          rw [mul_comm P.p c]
          exact Nat.mul_le_mul h1 hfour
      have hexp : (P₃ + 2) * (P₃ + 4) = P₃ ^ 2 + 6 * P₃ + 8 := by ring
      omega
    obtain ⟨hgq, hdisj⟩ := gcd_prime_mul_prime_sq_div_lt_zr P.hp_prime hc_prime
      hc_ne_p.symm (by positivity) hX_lt_pc hX_lt_c2
    set g := Nat.gcd (P.p * c ^ 2) (P₃ ^ 2 + P₃ + 1)
    set q := (P.p * c ^ 2) / g
    have hq_gt : P₃ ^ 2 < q := by
      have hX_lt_c2' : P₃ ^ 2 < c ^ 2 := by omega
      have hX_lt_pc' : P₃ ^ 2 < P.p * c := by omega
      rcases hdisj with hle | hle <;> omega
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by positivity)
    have hlcm_ge : q * (P₃ ^ 2 + P₃ + 1) ≤ Nat.lcm (P.p * c ^ 2) (P₃ ^ 2 + P₃ + 1) := by
      have hmul : g * (q * (P₃ ^ 2 + P₃ + 1)) = g * Nat.lcm (P.p * c ^ 2) (P₃ ^ 2 + P₃ + 1) := by
        calc
          g * (q * (P₃ ^ 2 + P₃ + 1)) = (g * q) * (P₃ ^ 2 + P₃ + 1) := by ring
          _ = (P.p * c ^ 2) * (P₃ ^ 2 + P₃ + 1) := by rw [hgq]
          _ = g * Nat.lcm (P.p * c ^ 2) (P₃ ^ 2 + P₃ + 1) := (Nat.gcd_mul_lcm _ _).symm
      exact (Nat.mul_left_cancel hg_pos hmul).le
    have hA_ge : q * (P₃ ^ 2 + P₃ + 1) ≤ A :=
      le_trans hlcm_ge (Nat.le_of_dvd hA_pos (Nat.lcm_dvd hpc2_dvd_A hσ_dvd_A))
    have hlt1 : P₃ ^ 2 * P₃ ^ 2 < q * (P₃ ^ 2 + P₃ + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hq_gt (by omega)
    calc
      P₃ ^ 6 = P₃ ^ 2 * (P₃ ^ 2 * P₃ ^ 2) := by ring
      _ < P₃ ^ 2 * (q * (P₃ ^ 2 + P₃ + 1)) :=
          Nat.mul_lt_mul_of_pos_left hlt1 (pow_pos hP₃_prime.pos 2)
      _ ≤ P₃ ^ 2 * A := Nat.mul_le_mul_left _ hA_ge
      _ = n := hn_A.symm

private theorem third_prime_alpha_one_euler_smallest_zr {n P₁ P₂ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_prime : P₁.Prime) (hP₁_odd : Odd P₁) (hP₁_m : P₁ ∈ P.m.primeFactors)
    (hP₂_prime : P₂.Prime) (hP₂_odd : Odd P₂) (hP₂_m : P₂ ∈ P.m.primeFactors)
    (hp_lt_P₂ : P.p < P₂) (hP₂_lt_P₁ : P₂ < P₁) :
    P.p ^ 6 < n := by
  have hm_pos := m_pos_zr P
  have hp_odd : Odd P.p := by have := P.hp4; exact Nat.odd_iff.mpr (by omega)
  have hP₁_nep : P₁ ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hP₁_m)
  have hP₂_nep : P₂ ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hP₂_m)
  have hP₁_e1 : 1 ≤ P.m.factorization P₁ :=
    (hP₁_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP₁_m)
  have hP₂_e1 : 1 ≤ P.m.factorization P₂ :=
    (hP₂_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP₂_m)
  by_cases he_ge2 : 2 ≤ P.m.factorization P₁ ∨ 2 ≤ P.m.factorization P₂
  · have hm2_ge : P.p ^ 6 ≤ P.m ^ 2 := by
      have hcop12 : Nat.Coprime (P₁ ^ (2 * P.m.factorization P₁))
          (P₂ ^ (2 * P.m.factorization P₂)) :=
        ((Nat.coprime_primes hP₁_prime hP₂_prime).mpr (by omega)).pow _ _
      have h1_dvd : P₁ ^ (2 * P.m.factorization P₁) ∣ P.m ^ 2 := by
        rw [mul_comm 2, pow_mul]
        exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m P₁) 2
      have h2_dvd : P₂ ^ (2 * P.m.factorization P₂) ∣ P.m ^ 2 := by
        rw [mul_comm 2, pow_mul]
        exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m P₂) 2
      have hprod_le : P₁ ^ (2 * P.m.factorization P₁) * P₂ ^ (2 * P.m.factorization P₂) ≤ P.m ^ 2 :=
        Nat.le_of_dvd (pow_pos hm_pos 2) (hcop12.mul_dvd_of_dvd_of_dvd h1_dvd h2_dvd)
      rcases he_ge2 with he1 | he2
      · have hp4 : P.p ^ 4 ≤ P₁ ^ (2 * P.m.factorization P₁) :=
          le_trans (Nat.pow_le_pow_left (by omega : P.p ≤ P₁) 4)
            (Nat.pow_le_pow_right hP₁_prime.pos (by omega))
        have hp2 : P.p ^ 2 ≤ P₂ ^ (2 * P.m.factorization P₂) :=
          le_trans (Nat.pow_le_pow_left (by omega : P.p ≤ P₂) 2)
            (Nat.pow_le_pow_right hP₂_prime.pos (by omega))
        have hmul := Nat.mul_le_mul hp4 hp2
        have hp6 : P.p ^ 6 = P.p ^ 4 * P.p ^ 2 := by ring
        omega
      · have hp2 : P.p ^ 2 ≤ P₁ ^ (2 * P.m.factorization P₁) :=
          le_trans (Nat.pow_le_pow_left (by omega : P.p ≤ P₁) 2)
            (Nat.pow_le_pow_right hP₁_prime.pos (by omega))
        have hp4 : P.p ^ 4 ≤ P₂ ^ (2 * P.m.factorization P₂) :=
          le_trans (Nat.pow_le_pow_left (by omega : P.p ≤ P₂) 4)
            (Nat.pow_le_pow_right hP₂_prime.pos (by omega))
        have hmul := Nat.mul_le_mul hp2 hp4
        have hp6 : P.p ^ 6 = P.p ^ 2 * P.p ^ 4 := by ring
        omega
    calc
      P.p ^ 6 < P.p * P.p ^ 6 := lt_mul_of_one_lt_left (pow_pos P.hp_prime.pos 6) P.hp_prime.one_lt
      _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul_left P.p hm2_ge
      _ = n := by conv_rhs => rw [P.hn_eq, hα1, pow_one]
  · have he1_1 : P.m.factorization P₁ = 1 := by omega
    have he2_1 : P.m.factorization P₂ = 1 := by omega
    by_cases hp_dvd : P.p ∣ P₂ ^ 2 + P₂ + 1
    · set m' := P.m / P₂
      set k := (P₂ ^ 2 + P₂ + 1) / P.p
      set t := σ 1 (m' ^ 2) / P₂ ^ 2
      obtain ⟨hm_eq, _, _, _, hpk, hk1, _, _, hσm'_eq, ht3, ht_odd, _, h2m'2, h2n⟩ :=
        euler_alpha_one_sigma_sq_dvd_other_zr hodd hperf P hα1 hP₂_m he2_1 hp_dvd
      have hm'_pos : 0 < m' :=
        Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hP₂_m)) hP₂_prime.pos
      have hP₁_dvd_m' : P₁ ∣ m' := by
        have h1 : P₁ ∣ P₂ * m' := by rw [← hm_eq]; exact Nat.dvd_of_mem_primeFactors hP₁_m
        exact ((Nat.coprime_primes hP₁_prime hP₂_prime).mpr (by omega)).dvd_of_dvd_mul_left h1
      set m₀ := m' / P₁
      have hm'_eq : m' = P₁ * m₀ := (Nat.mul_div_cancel' hP₁_dvd_m').symm
      have hm₀_pos : 0 < m₀ :=
        Nat.div_pos (Nat.le_of_dvd hm'_pos hP₁_dvd_m') hP₁_prime.pos
      have hm'_fact_P₁ : m'.factorization P₁ = 1 := by
        have hP₂_P₁ : P₂.factorization P₁ = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦ by
            have := (Nat.prime_dvd_prime_iff_eq hP₁_prime hP₂_prime).mp hd
            omega
        have h1 : P.m.factorization P₁ = (P₂ * m').factorization P₁ := by rw [hm_eq]
        rw [Nat.factorization_mul hP₂_prime.ne_zero hm'_pos.ne', add_apply, hP₂_P₁, zero_add] at h1
        omega
      have hcop_P₁_m₀ : Nat.Coprime P₁ m₀ := by
        refine hP₁_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
        have h2 : P₁ ^ 2 ∣ m' := by rw [hm'_eq, sq]; exact mul_dvd_mul_left P₁ hdvd
        have := (hP₁_prime.pow_dvd_iff_le_factorization hm'_pos.ne').mp h2
        omega
      have hσm'_split : σ 1 (m' ^ 2) = (P₁ ^ 2 + P₁ + 1) * σ 1 (m₀ ^ 2) := by
        have hm'2 : m' ^ 2 = P₁ ^ 2 * m₀ ^ 2 := by rw [hm'_eq]; ring
        rw [hm'2, isMultiplicative_sigma.map_mul_of_coprime (hcop_P₁_m₀.pow 2 2),
          sigma_prime_pow_two_eq_zr hP₁_prime]
      have hP₁_sq_dvd_kt : P₁ ^ 2 ∣ k * t := by
        have hP₁_sq_dvd_2m'2 : P₁ ^ 2 ∣ 2 * m' ^ 2 :=
          dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hP₁_dvd_m' 2) 2
        rw [h2m'2] at hP₁_sq_dvd_2m'2
        have hcop_P₁_p1 : Nat.Coprime (P₁ ^ 2) (P.p + 1) := by
          refine (hP₁_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).pow_left 2
          have hlt : P.p + 1 < P₁ := by
            have := Nat.odd_iff.mp hP₁_odd; have := Nat.odd_iff.mp hp_odd; omega
          have := Nat.le_of_dvd (Nat.succ_pos P.p) hdvd
          omega
        exact hcop_P₁_p1.dvd_of_dvd_mul_right hP₁_sq_dvd_2m'2
      have hk_lt_P₁_sq : k < P₁ ^ 2 := by
        have hsum_lt := sq_add_self_add_one_lt_sq_of_odd_lt_zr hP₂_odd hP₁_odd hP₂_lt_P₁
        have hk_le_sum : k ≤ P₂ ^ 2 + P₂ + 1 := by
          rw [← hpk]
          exact Nat.le_mul_of_pos_left k P.hp_prime.pos
        omega
      have hP₁_sq_ndvd_k : ¬ (P₁ ^ 2 ∣ k) := fun hdvd ↦ by
        have := Nat.le_of_dvd hk1 hdvd
        omega
      have ht_ge_3P₁ : 3 * P₁ ≤ t := by
        by_cases hP₁_k : P₁ ∣ k
        · have hP₁_t : P₁ ∣ t := by
            by_contra hnt
            have hcop_P₁_t : Nat.Coprime (P₁ ^ 2) t :=
              (hP₁_prime.coprime_iff_not_dvd.mpr hnt).pow_left 2
            exact hP₁_sq_ndvd_k (hcop_P₁_t.dvd_of_dvd_mul_right hP₁_sq_dvd_kt)
          rcases hP₁_t with ⟨u_t, hu_t⟩
          have hu_t_odd : Odd u_t :=
            odd_of_dvd_odd_zr ht_odd ⟨P₁, by change t = u_t * P₁; rw [hu_t, mul_comm]⟩
          have hu_t_ne1 : u_t ≠ 1 := by
            intro hu1
            have ht_eq_P₁ : t = P₁ := by rw [hu_t, hu1, mul_one]
            have hdiv : P₁ ^ 2 + P₁ + 1 ∣ P₁ * P₂ ^ 2 := by
              conv_rhs => rw [← ht_eq_P₁]
              rw [← hσm'_eq, hσm'_split]
              exact dvd_mul_right _ _
            have hcop_P₁_sum : Nat.Coprime (P₁ ^ 2 + P₁ + 1) P₁ := by
              rw [Nat.coprime_comm]
              refine hP₁_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
              have h2 : P₁ ∣ P₁ ^ 2 + P₁ := by rw [sq]; exact dvd_add (dvd_mul_left P₁ P₁) dvd_rfl
              exact hP₁_prime.not_dvd_one ((Nat.dvd_add_right h2).mp hdvd)
            have hdiv2 : P₁ ^ 2 + P₁ + 1 ∣ P₂ ^ 2 := hcop_P₁_sum.dvd_of_dvd_mul_left hdiv
            have hle := Nat.le_of_dvd (pow_pos hP₂_prime.pos 2) hdiv2
            have hlt_sq : P₂ ^ 2 < P₁ ^ 2 := Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide)
            omega
          have hu_t_ge3 : 3 ≤ u_t := by
            have hu0 : u_t ≠ 0 := by
              intro hz
              have htz : t = 0 := by rw [hu_t, hz, mul_zero]
              have ht_pos : 0 < t := Nat.lt_of_lt_of_le (by decide) ht3
              exact ht_pos.ne' htz
            have := Nat.odd_iff.mp hu_t_odd
            omega
          calc
            3 * P₁ = P₁ * 3 := by ring
            _ ≤ P₁ * u_t := Nat.mul_le_mul_left P₁ hu_t_ge3
            _ = t := hu_t.symm
        · have hcop_P₁_k : Nat.Coprime (P₁ ^ 2) k :=
            (hP₁_prime.coprime_iff_not_dvd.mpr hP₁_k).pow_left 2
          have hP₁_sq_t : P₁ ^ 2 ∣ t := hcop_P₁_k.dvd_of_dvd_mul_left hP₁_sq_dvd_kt
          have ht_pos : 0 < t := Nat.lt_of_lt_of_le (by decide) ht3
          have hP₁_sq_le_t : P₁ ^ 2 ≤ t := Nat.le_of_dvd ht_pos hP₁_sq_t
          have hP₁_ge3 : 3 ≤ P₁ :=
            le_trans (by have := P.hp_prime.two_le; have := P.hp4; omega : 3 ≤ P.p)
              (le_of_lt (lt_trans hp_lt_P₂ hP₂_lt_P₁))
          have h3_le_P₁ : 3 * P₁ ≤ P₁ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right P₁ hP₁_ge3
          exact le_trans h3_le_P₁ hP₁_sq_le_t
      have h3p_lt_t : 3 * P.p < t := by
        have hlt_p : P.p < P₁ := lt_trans hp_lt_P₂ hP₂_lt_P₁
        omega
      have hP₂_sq_gt : P.p ^ 2 < P₂ ^ 2 := Nat.pow_lt_pow_left hp_lt_P₂ (by decide)
      have hp2_lt_sum : P.p ^ 2 < P₂ ^ 2 + P₂ + 1 := lt_of_lt_of_le hP₂_sq_gt (by omega)
      have h1 : P.p ^ 2 * P.p ^ 2 < P₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hP₂_sq_gt hp2_lt_sum
      have h2 : P.p ^ 2 * P.p ^ 2 * (3 * P.p) < P₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) * t :=
        Nat.mul_lt_mul_of_lt_of_lt h1 h3p_lt_t
      have h3 : P.p ^ 2 * P.p ^ 2 * (3 * P.p) * (P.p + 1) <
          P₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) * t * (P.p + 1) :=
        Nat.mul_lt_mul_of_pos_right h2 (Nat.succ_pos P.p)
      have h2p6_lt : 2 * P.p ^ 6 < P.p ^ 2 * P.p ^ 2 * (3 * P.p) * (P.p + 1) := by
        have h6 : P.p ^ 2 * P.p ^ 2 * (3 * P.p) * (P.p + 1) = 3 * P.p ^ 6 + 3 * P.p ^ 5 := by ring
        have hp6_pos : 0 < P.p ^ 6 := pow_pos P.hp_prime.pos 6
        have hp5_pos : 0 < P.p ^ 5 := pow_pos P.hp_prime.pos 5
        omega
      have h2n_gt : 2 * P.p ^ 6 < 2 * n := by rw [h2n]; exact lt_trans h2p6_lt h3
      omega
    · set A := n / P₂ ^ 2
      obtain ⟨hn_A, hA_pos, hσ_dvd_A, hq_dvd_A, hp_dvd_A⟩ :=
        coprime_pow_mul_div_zr hperf P hP₂_m he2_1
      rw [hα1, pow_one] at hp_dvd_A
      have hP₁_2_dvd_A : P₁ ^ 2 ∣ A := by
        have hdvd := hq_dvd_A P₁ hP₁_m (by omega)
        exact dvd_trans (Nat.pow_dvd_pow P₁ (by omega)) hdvd
      have hsum_lt : P₂ ^ 2 + P₂ + 1 < P₁ ^ 2 :=
        sq_add_self_add_one_lt_sq_of_odd_lt_zr hP₂_odd hP₁_odd hP₂_lt_P₁
      have hlcm_ge : P₁ * (P₂ ^ 2 + P₂ + 1) ≤ Nat.lcm (P₁ ^ 2) (P₂ ^ 2 + P₂ + 1) :=
        lcm_bound_of_prime_pow_and_lt_zr hP₁_prime hsum_lt (by positivity)
      have hcop_p_lcm : Nat.Coprime P.p (Nat.lcm (P₁ ^ 2) (P₂ ^ 2 + P₂ + 1)) := by
        refine P.hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
        have hdvd_mul := dvd_trans hdvd (Nat.lcm_dvd_mul (P₁ ^ 2) (P₂ ^ 2 + P₂ + 1))
        rcases P.hp_prime.dvd_mul.mp hdvd_mul with hp1 | hp2
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime hP₁_prime).mp (P.hp_prime.dvd_of_dvd_pow hp1)
          exact hP₁_nep this.symm
        · exact hp_dvd hp2
      have hA_dvd : P.p * Nat.lcm (P₁ ^ 2) (P₂ ^ 2 + P₂ + 1) ∣ A :=
        hcop_p_lcm.mul_dvd_of_dvd_of_dvd hp_dvd_A (Nat.lcm_dvd hP₁_2_dvd_A hσ_dvd_A)
      have hA_ge : P.p * (P₁ * (P₂ ^ 2 + P₂ + 1)) ≤ A :=
        le_trans (Nat.mul_le_mul_left P.p hlcm_ge) (Nat.le_of_dvd hA_pos hA_dvd)
      have hlt1 : P.p ^ 2 < P₂ ^ 2 := Nat.pow_lt_pow_left hp_lt_P₂ (by decide)
      have hlt2 : P.p ^ 2 * P.p < P₂ ^ 2 * P₁ := Nat.mul_lt_mul_of_lt_of_lt hlt1 (by omega)
      have hlt3 : P.p ^ 2 * P.p * P.p ^ 2 < P₂ ^ 2 * P₁ * (P₂ ^ 2 + P₂ + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt2 (by omega)
      calc
        P.p ^ 6 = P.p * (P.p ^ 2 * P.p * P.p ^ 2) := by ring
        _ < P.p * (P₂ ^ 2 * P₁ * (P₂ ^ 2 + P₂ + 1)) :=
            Nat.mul_lt_mul_of_pos_left hlt3 P.hp_prime.pos
        _ = P₂ ^ 2 * (P.p * (P₁ * (P₂ ^ 2 + P₂ + 1))) := by ring
        _ ≤ P₂ ^ 2 * A := Nat.mul_le_mul_left _ hA_ge
        _ = n := hn_A.symm

/-- **[Bloc 1 — Théorème 4 (Zelinsky 2019, `P₃(n) ^ 6 < n`)]** :
Pour tout nombre parfait impair `n`, `P₃(n) ^ 6 < n`. -/
theorem zelinsky_third_prime_pow_six_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 3) ^ 6 < n := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  set P₃ := nthLargestPrimeFactor n 3
  obtain ⟨hP₁_mem, hP₁_prime, hP₁_odd, hP₁_ge3, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_prime, hP₂_odd, hP₂_ge3, _⟩ := hspec.2.1 2 (by decide) (by omega)
  obtain ⟨hP₃_mem, hP₃_prime, hP₃_odd, hP₃_ge3, _⟩ := hspec.2.1 3 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hP₃_lt_P₂ : P₃ < P₂ := hspec.2.2 2 3 (by decide) (by decide) (by omega)
  have hP₃_lt_P₁ : P₃ < P₁ := lt_trans hP₃_lt_P₂ hP₂_lt_P₁
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm_pos := m_pos_zr P
  by_cases hp_in : P.p ∈ ({P₁, P₂, P₃} : Finset ℕ)
  · have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with hα1 | hα5
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      rcases hp_in with hP₁_p | hP₂_p | hP₃_p
      · have hP₂_nep : P₂ ≠ P.p := by omega
        have hP₃_nep : P₃ ≠ P.p := by omega
        obtain ⟨hP₂_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₂_mem hP₂_nep
        obtain ⟨hP₃_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₃_mem hP₃_nep
        have hfour : P₃ + 4 ≤ max P.p P₂ := by
          have := Nat.odd_iff.mp hP₃_odd; have := Nat.odd_iff.mp hP₂_odd
          have := Nat.odd_iff.mp hP₁_odd
          have h1 : P₃ + 4 ≤ P.p := by omega
          exact le_trans h1 (le_max_left _ _)
        exact third_prime_alpha_one_other_case_zr hperf P hα1 hP₃_prime hP₃_odd hP₃_m
          hP₂_prime hP₂_odd hP₂_m hP₂_nep hP₃_lt_P₂.ne' hP₃_lt_P₂ (by omega) hfour
      · have hP₁_nep : P₁ ≠ P.p := by omega
        have hP₃_nep : P₃ ≠ P.p := by omega
        obtain ⟨hP₁_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₁_mem hP₁_nep
        obtain ⟨hP₃_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₃_mem hP₃_nep
        have hfour : P₃ + 4 ≤ max P.p P₁ := by
          have := Nat.odd_iff.mp hP₃_odd; have := Nat.odd_iff.mp hP₂_odd
          have := Nat.odd_iff.mp hP₁_odd
          have h1 : P₃ + 4 ≤ P₁ := by omega
          exact le_trans h1 (le_max_right _ _)
        exact third_prime_alpha_one_other_case_zr hperf P hα1 hP₃_prime hP₃_odd hP₃_m
          hP₁_prime hP₁_odd hP₁_m hP₁_nep hP₃_lt_P₁.ne' hP₃_lt_P₁ (by omega) hfour
      · have hP₁_nep : P₁ ≠ P.p := by omega
        have hP₂_nep : P₂ ≠ P.p := by omega
        obtain ⟨hP₁_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₁_mem hP₁_nep
        obtain ⟨hP₂_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₂_mem hP₂_nep
        rw [← hP₃_p]
        exact third_prime_alpha_one_euler_smallest_zr hodd hperf P hα1 hP₁_prime hP₁_odd hP₁_m
          hP₂_prime hP₂_odd hP₂_m (by omega : P.p < P₂) hP₂_lt_P₁
    · have hp5_dvd : P.p ^ 5 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow P.p hα5) _
      let T : Finset ℕ := ({P₁, P₂, P₃} : Finset ℕ).erase P.p
      have hT_card : T.card = 2 := by
        have h3 : ({P₁, P₂, P₃} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.card_pair (by omega)]
        rw [Finset.card_erase_of_mem hp_in, h3]
      have hT_dvd : (∏ r ∈ T, r ^ 2) ∣ P.m ^ 2 := by
        have hsub : T ⊆ P.m.primeFactors := by
          intro r hr
          have hr_ne : r ≠ P.p := (Finset.mem_erase.mp hr).1
          have hr_mem : r ∈ ({P₁, P₂, P₃} : Finset ℕ) := (Finset.mem_erase.mp hr).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with rfl | rfl | rfl
          · exact (non_euler_mem_m_and_fact_zr P hP₁_mem hr_ne).1
          · exact (non_euler_mem_m_and_fact_zr P hP₂_mem hr_ne).1
          · exact (non_euler_mem_m_and_fact_zr P hP₃_mem hr_ne).1
        have hsplit : (∏ r ∈ P.m.primeFactors \ T, r ^ (2 * P.m.factorization r)) *
            (∏ r ∈ T, r ^ (2 * P.m.factorization r)) = P.m ^ 2 := by
          rw [Finset.prod_sdiff hsub]
          have hself := Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 hm_pos.ne')
          rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow P.m (by decide)] at hself
          conv_rhs => rw [← hself]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
        have hdvd1 : (∏ r ∈ T, r ^ 2) ∣ ∏ r ∈ T, r ^ (2 * P.m.factorization r) := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
          have hr_m := hsub hr
          have hr_prime := Nat.prime_of_mem_primeFactors hr_m
          have hr_e1 : 1 ≤ P.m.factorization r :=
            (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
          exact Nat.pow_dvd_pow r (by omega)
        exact dvd_trans hdvd1 ⟨∏ r ∈ P.m.primeFactors \ T, r ^ (2 * P.m.factorization r),
          by rw [← hsplit, mul_comm]⟩
      have hcop : Nat.Coprime (P.p ^ 5) (∏ r ∈ T, r ^ 2) := by
        refine Nat.Coprime.prod_right fun r hr ↦ ?_
        have hr_ne : r ≠ P.p := (Finset.mem_erase.mp hr).1
        have hr_mem := (Finset.mem_erase.mp hr).2
        have hr_prime : r.Prime := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with rfl | rfl | rfl <;> assumption
        exact ((Nat.coprime_primes P.hp_prime hr_prime).mpr hr_ne.symm).pow 5 2
      have hmul_le : P.p ^ 5 * (∏ r ∈ T, r ^ 2) ≤ n := by
        have hm2_n : (∏ r ∈ T, r ^ 2) ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right hT_dvd _
        exact Nat.le_of_dvd hperf.2 (hcop.mul_dvd_of_dvd_of_dvd hp5_dvd hm2_n)
      have hp_ge_P₃ : P₃ ≤ P.p := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
        rcases hp_in with h | h | h <;> omega
      have hT_ge_P₃ : P₃ ^ 4 ≤ ∏ r ∈ T, r ^ 2 := by
        have h1 : ∏ _r ∈ T, P₃ ^ 2 ≤ ∏ r ∈ T, r ^ 2 := by
          refine Finset.prod_le_prod fun r hr ↦ ?_
          have hr_mem := (Finset.mem_erase.mp hr).2
          have hr_ge : P₃ ≤ r := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
            rcases hr_mem with rfl | rfl | rfl <;> omega
          exact Nat.pow_le_pow_left hr_ge 2
        rw [Finset.prod_const, hT_card, ← pow_mul] at h1
        exact h1
      have hP₃_9_le : P₃ ^ 9 ≤ n := by
        calc
          P₃ ^ 9 = P₃ ^ 5 * P₃ ^ 4 := by ring
          _ ≤ P.p ^ 5 * ∏ r ∈ T, r ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hp_ge_P₃ 5) hT_ge_P₃
          _ ≤ n := hmul_le
      have hP₃_6_lt : P₃ ^ 6 < P₃ ^ 9 := by
        have h3 : 1 < P₃ ^ 3 := by
          calc
            1 = 1 ^ 3 := by decide
            _ < P₃ ^ 3 := Nat.pow_lt_pow_left hP₃_prime.one_lt (by decide)
        have h1 : P₃ ^ 6 < P₃ ^ 6 * P₃ ^ 3 := lt_mul_of_one_lt_right (pow_pos hP₃_prime.pos 6) h3
        have h2 : P₃ ^ 6 * P₃ ^ 3 = P₃ ^ 9 := by ring
        omega
      omega
  · have hP₁_nep : P₁ ≠ P.p := fun h ↦ hp_in (by simp [h])
    have hP₂_nep : P₂ ≠ P.p := fun h ↦ hp_in (by simp [h])
    have hP₃_nep : P₃ ≠ P.p := fun h ↦ hp_in (by simp [h])
    obtain ⟨hP₁_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₁_mem hP₁_nep
    obtain ⟨hP₂_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₂_mem hP₂_nep
    obtain ⟨hP₃_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₃_mem hP₃_nep
    have h1_dvd : P₁ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₁_m) 2
    have h2_dvd : P₂ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₂_m) 2
    have h3_dvd : P₃ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₃_m) 2
    have hcop12 : Nat.Coprime (P₁ ^ 2) (P₂ ^ 2) :=
      ((Nat.coprime_primes hP₁_prime hP₂_prime).mpr (by omega)).pow 2 2
    have hcop13 : Nat.Coprime (P₁ ^ 2) (P₃ ^ 2) :=
      ((Nat.coprime_primes hP₁_prime hP₃_prime).mpr (by omega)).pow 2 2
    have hcop23 : Nat.Coprime (P₂ ^ 2) (P₃ ^ 2) :=
      ((Nat.coprime_primes hP₂_prime hP₃_prime).mpr (by omega)).pow 2 2
    have h123_dvd : P₁ ^ 2 * P₂ ^ 2 * P₃ ^ 2 ∣ P.m ^ 2 := by
      rw [mul_assoc]
      exact (hcop12.mul_right hcop13).mul_dvd_of_dvd_of_dvd h1_dvd
        (hcop23.mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd)
    have h123_n : P₁ ^ 2 * P₂ ^ 2 * P₃ ^ 2 ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right h123_dvd _
    have hn_ge : P₁ ^ 2 * P₂ ^ 2 * P₃ ^ 2 ≤ n := Nat.le_of_dvd hperf.2 h123_n
    have hP₃_2_lt_1 : P₃ ^ 2 < P₁ ^ 2 := Nat.pow_lt_pow_left hP₃_lt_P₁ (by decide)
    have hP₃_2_lt_2 : P₃ ^ 2 < P₂ ^ 2 := Nat.pow_lt_pow_left hP₃_lt_P₂ (by decide)
    have hprod_lt : P₃ ^ 2 * P₃ ^ 2 < P₁ ^ 2 * P₂ ^ 2 :=
      Nat.mul_lt_mul_of_lt_of_lt hP₃_2_lt_1 hP₃_2_lt_2
    calc
      P₃ ^ 6 = (P₃ ^ 2 * P₃ ^ 2) * P₃ ^ 2 := by ring
      _ < (P₁ ^ 2 * P₂ ^ 2) * P₃ ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hprod_lt (pow_pos hP₃_prime.pos 2)
      _ ≤ n := hn_ge

private theorem prod_const_sq_lt_prod_sq_zr (S : Finset ℕ) (c : ℕ) (hS : S.Nonempty)
    (hlt : ∀ r ∈ S, c < r) :
    ∏ _r ∈ S, c ^ 2 < ∏ r ∈ S, r ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : c ^ 2 < a ^ 2 :=
      Nat.pow_lt_pow_left (hlt a (Finset.mem_insert_self a S)) (by decide)
    by_cases hS' : S.Nonempty
    · exact Nat.mul_lt_mul_of_lt_of_lt ha_lt
        (ih hS' fun r hr ↦ hlt r (Finset.mem_insert_of_mem hr))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS']
      simpa only [Finset.prod_empty, mul_one] using ha_lt

/-- **[Bloc 1 — Théorème 5 (Zelinsky 2019, général `P_k(n) ^ (2 * k - 1) < n`)]** :
Pour tout nombre parfait impair `n` et tout `k ≥ 1`, `(nthLargestPrimeFactor n k) ^ (2 * k - 1) < n`. -/
theorem zelinsky_kth_prime_pow_two_mul_sub_one_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (k : ℕ) (hk : 1 ≤ k) :
    (nthLargestPrimeFactor n k) ^ (2 * k - 1) < n := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  by_cases hω_lt : omega n < k
  · have hzero : nthLargestPrimeFactor n k = 0 := hspec.1 k (Or.inr hω_lt)
    rw [hzero, zero_pow (by omega)]
    exact hperf.2
  · have hk_le : k ≤ omega n := by omega
    by_cases hk1 : k = 1
    · subst hk1
      simp only [mul_one, Nat.reduceSub, pow_one]
      obtain ⟨_, hP₁_prime, _, _, hP₁_dvd⟩ := hspec.2.1 1 le_rfl hk_le
      set P₁ := nthLargestPrimeFactor n 1
      set P₂ := nthLargestPrimeFactor n 2
      obtain ⟨_, hP₂_prime, _, _, hP₂_dvd⟩ := hspec.2.1 2 (by decide) (by omega)
      have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
      have hcop : Nat.Coprime P₁ P₂ := (Nat.coprime_primes hP₁_prime hP₂_prime).mpr (by omega)
      have hmul_le : P₁ * P₂ ≤ n := Nat.le_of_dvd hperf.2 (hcop.mul_dvd_of_dvd_of_dvd hP₁_dvd hP₂_dvd)
      have hlt : P₁ < P₁ * P₂ := lt_mul_of_one_lt_right hP₁_prime.pos hP₂_prime.one_lt
      omega
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨P⟩ := canonical_decomposition n hodd hperf
      set Pk := nthLargestPrimeFactor n k
      obtain ⟨hPk_mem, hPk_prime, _, hPk_ge3, _⟩ := hspec.2.1 k hk hk_le
      obtain ⟨hT_card, hT_sub, hT_lb, hT_dvd⟩ := prod_top_k_primeFactors_dvd_n_zr hperf.2.ne' hk hk_le
      set T := (Finset.range k).image (fun i ↦ nthLargestPrimeFactor n (i + 1))
      by_cases hp_in : P.p ∈ T
      · set T' := T.erase P.p
        have hT'_card : T'.card = k - 1 := by
          rw [Finset.card_erase_of_mem hp_in, hT_card]
        have hT'_sub : T' ⊆ P.m.primeFactors := by
          intro r hr
          have hr_ne : r ≠ P.p := (Finset.mem_erase.mp hr).1
          have hr_n : r ∈ n.primeFactors := hT_sub (Finset.mem_of_mem_erase hr)
          exact (non_euler_mem_m_and_fact_zr P hr_n hr_ne).1
        have hT'_dvd : (∏ r ∈ T', r ^ 2) ∣ P.m ^ 2 := by
          have hm_pos := m_pos_zr P
          have hsplit : (∏ r ∈ P.m.primeFactors \ T', r ^ (2 * P.m.factorization r)) *
              (∏ r ∈ T', r ^ (2 * P.m.factorization r)) = P.m ^ 2 := by
            rw [Finset.prod_sdiff hT'_sub]
            have hself := Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 hm_pos.ne')
            rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow P.m (by decide)] at hself
            conv_rhs => rw [← hself]
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
          have hdvd1 : (∏ r ∈ T', r ^ 2) ∣ ∏ r ∈ T', r ^ (2 * P.m.factorization r) := by
            refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
            have hr_m := hT'_sub hr
            have hr_prime := Nat.prime_of_mem_primeFactors hr_m
            have hr_e1 : 1 ≤ P.m.factorization r :=
              (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
            exact Nat.pow_dvd_pow r (by omega)
          exact dvd_trans hdvd1 ⟨∏ r ∈ P.m.primeFactors \ T', r ^ (2 * P.m.factorization r),
            by rw [← hsplit, mul_comm]⟩
        have hα1 : 1 ≤ P.α := by have := P.hα4; omega
        have hn_ge : P.p * ∏ r ∈ T', r ^ 2 ≤ n := by
          have hdvd : P.p * ∏ r ∈ T', r ^ 2 ∣ n := by
            conv_rhs => rw [P.hn_eq]
            exact mul_dvd_mul (dvd_pow_self P.p (by omega)) hT'_dvd
          exact Nat.le_of_dvd hperf.2 hdvd
        have hPk_le_p : Pk ≤ P.p := hT_lb P.p hp_in
        by_cases hp_eq : P.p = Pk
        · have hT'_strict : ∀ r ∈ T', Pk < r := by
            intro r hr
            have hr_ne : r ≠ Pk := hp_eq ▸ (Finset.mem_erase.mp hr).1
            have hr_ge : Pk ≤ r := hT_lb r (Finset.mem_of_mem_erase hr)
            omega
          have hT'_ne : T'.Nonempty := Finset.card_pos.mp (by omega)
          have hprod_lt := prod_const_sq_lt_prod_sq_zr T' Pk hT'_ne hT'_strict
          rw [Finset.prod_const, hT'_card, ← pow_mul] at hprod_lt
          have hexp : 2 * k - 1 = 1 + 2 * (k - 1) := by omega
          calc
            Pk ^ (2 * k - 1) = P.p * Pk ^ (2 * (k - 1)) := by
                rw [hexp, pow_add, pow_one, hp_eq]
            _ < P.p * ∏ r ∈ T', r ^ 2 := Nat.mul_lt_mul_of_pos_left hprod_lt P.hp_prime.pos
            _ ≤ n := hn_ge
        · have hPk_lt_p : Pk < P.p := by omega
          have hprod_le : Pk ^ (2 * (k - 1)) ≤ ∏ r ∈ T', r ^ 2 := by
            have h1 : ∏ _r ∈ T', Pk ^ 2 ≤ ∏ r ∈ T', r ^ 2 := by
              refine Finset.prod_le_prod fun r hr ↦ ?_
              exact Nat.pow_le_pow_left (hT_lb r (Finset.mem_of_mem_erase hr)) 2
            rwa [Finset.prod_const, hT'_card, ← pow_mul] at h1
          have hexp : 2 * k - 1 = 1 + 2 * (k - 1) := by omega
          calc
            Pk ^ (2 * k - 1) = Pk * Pk ^ (2 * (k - 1)) := by rw [hexp, pow_add, pow_one]
            _ < P.p * Pk ^ (2 * (k - 1)) :=
                Nat.mul_lt_mul_of_pos_right hPk_lt_p (pow_pos hPk_prime.pos _)
            _ ≤ P.p * ∏ r ∈ T', r ^ 2 := Nat.mul_le_mul_left P.p hprod_le
            _ ≤ n := hn_ge
      · have hT_even_dvd : (∏ r ∈ T, r ^ 2) ∣ ∏ r ∈ T, r ^ n.factorization r := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
          have hr_ne : r ≠ P.p := fun heq ↦ hp_in (heq ▸ hr)
          have hfact := non_euler_mem_m_and_fact_zr P (hT_sub hr) hr_ne
          exact Nat.pow_dvd_pow r (by omega)
        have hT2_dvd_n : (∏ r ∈ T, r ^ 2) ∣ n := dvd_trans hT_even_dvd hT_dvd
        have hPk_2k_le : Pk ^ (2 * k) ≤ ∏ r ∈ T, r ^ 2 := by
          have h1 : ∏ _r ∈ T, Pk ^ 2 ≤ ∏ r ∈ T, r ^ 2 :=
            Finset.prod_le_prod fun r hr ↦ Nat.pow_le_pow_left (hT_lb r hr) 2
          rwa [Finset.prod_const, hT_card, ← pow_mul] at h1
        have hPk_2k_le_n : Pk ^ (2 * k) ≤ n := le_trans hPk_2k_le (Nat.le_of_dvd hperf.2 hT2_dvd_n)
        have hlt : Pk ^ (2 * k - 1) < Pk ^ (2 * k) := by
          have hexp : 2 * k = (2 * k - 1) + 1 := by omega
          rw [hexp, pow_succ]
          exact lt_mul_of_one_lt_right (pow_pos hPk_prime.pos _) hPk_prime.one_lt
        omega

/-! ### Bloc 2 — Ponts vers `IannucciThirdPrimeStmt`, `IannucciSecondPrimeStmt`, `GotoOhnoLargestPrimeStmt` -/

private theorem alpha_one_index_ge_of_m_ge_zr {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) {M₀ D₀ : ℕ}
    (hm_ge : M₀ ≤ P.m) (hD₀_odd : Odd D₀) (hD₀_ge3 : 3 ≤ D₀)
    (hnum : 3 * (D₀ - 2) ^ 2 + 3 * (D₀ - 2) < 4 * M₀ ^ 2) :
    D₀ ≤ P.index ∧ D₀ * P.p < 2 * P.m ^ 2 := by
  have h4sv2 := (alpha_one_dris_window_unconditional n hodd hperf P hα1).2.1
  have h4m2_eq : 4 * P.m ^ 2 = (4 * P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have h4sv2' : 4 * P.s * P.v ^ 2 ≤ 3 * P.index + 3 := by
    dsimp only [OddPerfectParams.index]
    linarith
  have hlb : 4 * M₀ ^ 2 ≤ 3 * P.index ^ 2 + 3 * P.index := by
    calc
      4 * M₀ ^ 2 ≤ 4 * P.m ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm_ge 2)
      _ = (4 * P.s * P.v ^ 2) * P.index := h4m2_eq
      _ ≤ (3 * P.index + 3) * P.index := Nat.mul_le_mul_right P.index h4sv2'
      _ = 3 * P.index ^ 2 + 3 * P.index := by ring
  have hd_odd : Odd P.index := index_odd_zr hodd P
  have hd_ge : D₀ ≤ P.index := by
    by_contra hlt
    have hmod_d : P.index % 2 = 1 := Nat.odd_iff.mp hd_odd
    have hmod_D₀ : D₀ % 2 = 1 := Nat.odd_iff.mp hD₀_odd
    have hd_le : P.index ≤ D₀ - 2 := by omega
    have hsq_le : P.index ^ 2 ≤ (D₀ - 2) ^ 2 := Nat.pow_le_pow_left hd_le 2
    have hub : 3 * P.index ^ 2 + 3 * P.index ≤ 3 * (D₀ - 2) ^ 2 + 3 * (D₀ - 2) :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 hsq_le) (Nat.mul_le_mul_left 3 hd_le)
    exact absurd (le_trans hlb hub) (not_le_of_gt hnum)
  have hp_lt_σp : P.p < σ 1 (P.p ^ P.α) := by
    have h := prime_pow_lt_sigma_zr P.hp_prime (by have := P.hα4; omega : 1 ≤ P.α)
    conv_lhs at h => rw [hα1, pow_one]
    exact h
  have h2m2 : 2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := by
    rw [P.hsigma_p]
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have hprod_lt : D₀ * P.p < 2 * P.m ^ 2 := by
    rw [h2m2]
    calc
      D₀ * P.p < D₀ * σ 1 (P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hp_lt_σp (by omega)
      _ ≤ P.index * σ 1 (P.p ^ P.α) := Nat.mul_le_mul_right _ hd_ge
  exact ⟨hd_ge, hprod_lt⟩

private theorem m_ge_1155_mul_of_mem_zr {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors) :
    1155 * r ≤ P.m := by
  have hωn5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hcard_er : 3 ≤ (P.m.primeFactors.erase r).card := by
    rw [Finset.card_erase_of_mem hr_mem]
    change 3 ≤ omega P.m - 1
    omega
  set S' := P.m.primeFactors.erase r
  set L := S'.sort (· ≤ ·)
  have hL_len : 3 ≤ L.length := by rw [Finset.length_sort]; exact hcard_er
  have hL_lt : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S' (· ≤ ·)
    have hnd : L.Pairwise (· ≠ ·) := Finset.sort_nodup S' (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)
  have hL_info : ∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n := by
    intro i hi
    have hmem : L[i] ∈ P.m.primeFactors := Finset.mem_of_mem_erase ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    have hp : L[i].Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd_n : L[i] ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hmem) (by decide)) _
    have hod : Odd L[i] := odd_of_dvd_odd_zr hodd hdvd_n
    have := hp.two_le; have := Nat.odd_iff.mp hod
    exact ⟨hp, hod, by omega, hdvd_n⟩
  set a := L[0]'(by omega)
  set b := L[1]'(by omega)
  set c := L[2]'(by omega)
  have hab : a < b := (List.pairwise_iff_getElem.mp hL_lt) 0 1 (by omega) (by omega) (by omega)
  have hbc : b < c := (List.pairwise_iff_getElem.mp hL_lt) 1 2 (by omega) (by omega) (by omega)
  have ha := hL_info 0 (by omega)
  have hb := hL_info 1 (by omega)
  have hc := hL_info 2 (by omega)
  have ha3 : 3 ≤ a := ha.2.2.1
  have hb5 : 5 ≤ b := by have := Nat.odd_iff.mp hb.2.1; dsimp only [a, b] at hab ha3 ⊢; omega
  have hc7 : 7 ≤ c := by have := Nat.odd_iff.mp hc.2.1; dsimp only [b, c] at hbc hb5 ⊢; omega
  have hc_ne7 : c ≠ 7 := by
    intro hc7_eq
    have hb_eq5 : b = 5 := by
      have hb_mod := Nat.odd_iff.mp hb.2.1
      dsimp only [b, c] at hbc hb5 hb_mod hc7_eq ⊢
      omega
    have ha_eq3 : a = 3 := by
      have ha_mod := Nat.odd_iff.mp ha.2.1
      dsimp only [a, b] at hab ha3 ha_mod hb_eq5 ⊢
      omega
    have h3n : 3 ∣ n := by have h := ha.2.2.2; change a ∣ n at h; rwa [ha_eq3] at h
    have h5n : 5 ∣ n := by have h := hb.2.2.2; change b ∣ n at h; rwa [hb_eq5] at h
    have h7n : 7 ∣ n := by have h := hc.2.2.2; change c ∣ n at h; rwa [hc7_eq] at h
    have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3n h5n
    have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7n
    exact sylvester_not_dvd_105 n hodd hperf h105
  have hc9 : 9 ≤ c := by have := Nat.odd_iff.mp hc.2.1; dsimp only [c] at hc7 hc_ne7 ⊢; omega
  have hc11 : 11 ≤ c := by
    by_contra hlt11
    have hcases : c = 9 ∨ c = 10 := by omega
    have hc_pr : c.Prime := hc.1
    rcases hcases with h9 | h10
    · rw [h9] at hc_pr; norm_num at hc_pr
    · rw [h10] at hc_pr; norm_num at hc_pr
  have h165 : 165 ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha3 hb5) hc11
  have habc_le : a * b * c ≤ ∏ q ∈ S', q := by
    have hsub : ({a, b, c} : Finset ℕ) ⊆ S' := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hprod_eq : ∏ q ∈ ({a, b, c} : Finset ℕ), q = a * b * c := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_pair (by omega)]
      ring
    rw [← hprod_eq]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_le)
  have hrad_ge : 165 * r ≤ radical P.m := by
    have hsplit : radical P.m = r * ∏ q ∈ S', q := by
      unfold radical
      exact (Finset.mul_prod_erase P.m.primeFactors (fun q ↦ q) hr_mem).symm
    rw [hsplit]
    calc
      165 * r = r * 165 := by ring
      _ ≤ r * (a * b * c) := Nat.mul_le_mul_left r h165
      _ ≤ r * ∏ q ∈ S', q := Nat.mul_le_mul_left r habc_le
  have h7rad := (seven_mul_radical_m_le n hodd hperf P).1
  calc
    1155 * r = 7 * (165 * r) := by ring
    _ ≤ 7 * radical P.m := Nat.mul_le_mul_left 7 hrad_ge
    _ ≤ P.m := h7rad

/-- **[Bloc 2 — Théorème 1 (Pont vers Iannucci 2000, `P₃(n) ≥ 101`)]** :
Sous `IannucciThirdPrimeStmt`, tout nombre parfait impair `n` vérifie `101 ≤ P₃(n)`,
`101 ^ 6 < n`, `1092315 ≤ P.m`, et lorsque `P.α = 1`, `1261297 ≤ P.index` et
`1261297 * P.p < 2 * P.m ^ 2`. -/
theorem iannucci_third_prime_lower_bounds (hIan3 : IannucciThirdPrimeStmt)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    101 ≤ nthLargestPrimeFactor n 3 ∧
    101 ^ 6 < n ∧
    1092315 ≤ P.m ∧
    (P.α = 1 → 1261297 ≤ P.index ∧ 1261297 * P.p < 2 * P.m ^ 2) := by
  have hP₃_ge : 101 ≤ nthLargestPrimeFactor n 3 := hIan3 n hodd hperf
  have hn_gt : 101 ^ 6 < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hP₃_ge 6) (zelinsky_third_prime_pow_six_lt n hodd hperf)
  have hm_ge : 1092315 ≤ P.m := by
    have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    have hspec := nthLargestPrimeFactor_spec n hodd hperf
    set P₁ := nthLargestPrimeFactor n 1
    set P₂ := nthLargestPrimeFactor n 2
    set P₃ := nthLargestPrimeFactor n 3
    obtain ⟨hP₁_mem, _, _, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
    obtain ⟨hP₂_mem, _, _, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
    obtain ⟨hP₃_mem, _, _, _, _⟩ := hspec.2.1 3 (by decide) (by omega)
    have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
    have hP₃_lt_P₂ : P₃ < P₂ := hspec.2.2 2 3 (by decide) (by decide) (by omega)
    let T : Finset ℕ := ({P₁, P₂, P₃} : Finset ℕ).erase P.p
    have hT_card : 2 ≤ T.card := by
      have h3 : ({P₁, P₂, P₃} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.card_pair (by omega)]
      by_cases hp_in : P.p ∈ ({P₁, P₂, P₃} : Finset ℕ)
      · rw [Finset.card_erase_of_mem hp_in, h3]
      · dsimp only [T]; rw [Finset.erase_eq_self.mpr hp_in, h3]; decide
    have hT_sub : T ⊆ P.m.primeFactors := by
      intro r hr
      have hr_ne : r ≠ P.p := (Finset.mem_erase.mp hr).1
      have hr_mem : r ∈ ({P₁, P₂, P₃} : Finset ℕ) := (Finset.mem_erase.mp hr).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl | rfl
      · exact (non_euler_mem_m_and_fact_zr P hP₁_mem hr_ne).1
      · exact (non_euler_mem_m_and_fact_zr P hP₂_mem hr_ne).1
      · exact (non_euler_mem_m_and_fact_zr P hP₃_mem hr_ne).1
    set LT := T.sort (· ≤ ·)
    have hLT_len : 2 ≤ LT.length := by rw [Finset.length_sort]; exact hT_card
    have hLT_lt : LT.Pairwise (· < ·) := by
      have hle : LT.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
      have hnd : LT.Pairwise (· ≠ ·) := Finset.sort_nodup T (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hle hnd ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)
    set x := LT[0]'(by omega)
    set y := LT[1]'(by omega)
    have hxy : x < y := (List.pairwise_iff_getElem.mp hLT_lt) 0 1 (by omega) (by omega) (by omega)
    have hx_T : x ∈ T := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hy_T : y ∈ T := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hx_m : x ∈ P.m.primeFactors := hT_sub hx_T
    have hy_m : y ∈ P.m.primeFactors := hT_sub hy_T
    have hx_ge101 : 101 ≤ x := by
      have hxm := (Finset.mem_erase.mp hx_T).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
      rcases hxm with hxeq | hxeq | hxeq <;> rw [hxeq] <;> omega
    have hy_odd : Odd y := by
      have hy_dvd : y ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hy_m) (by decide)) _
      exact odd_of_dvd_odd_zr hodd hy_dvd
    have hx_odd : Odd x := by
      have hx_dvd : x ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hx_m) (by decide)) _
      exact odd_of_dvd_odd_zr hodd hx_dvd
    have hy_ge103 : 103 ≤ y := by
      have := Nat.odd_iff.mp hx_odd; have := Nat.odd_iff.mp hy_odd; omega
    set S' := (P.m.primeFactors.erase x).erase y
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hy_in_er : y ∈ P.m.primeFactors.erase x := Finset.mem_erase.mpr ⟨by omega, hy_m⟩
    have hS'_card : 2 ≤ S'.card := by
      dsimp only [S']
      rw [Finset.card_erase_of_mem hy_in_er, Finset.card_erase_of_mem hx_m]
      change 2 ≤ omega P.m - 1 - 1
      omega
    set LS := S'.sort (· ≤ ·)
    have hLS_len : 2 ≤ LS.length := by rw [Finset.length_sort]; exact hS'_card
    have hLS_lt : LS.Pairwise (· < ·) := by
      have hle : LS.Pairwise (· ≤ ·) := Finset.pairwise_sort S' (· ≤ ·)
      have hnd : LS.Pairwise (· ≠ ·) := Finset.sort_nodup S' (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hle hnd ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)
    set a := LS[0]'(by omega)
    set b := LS[1]'(by omega)
    have hab : a < b := (List.pairwise_iff_getElem.mp hLS_lt) 0 1 (by omega) (by omega) (by omega)
    have ha_S' : a ∈ S' := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hb_S' : b ∈ S' := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have ha_m : a ∈ P.m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_S')
    have hb_m : b ∈ P.m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_S')
    have ha_ge3 : 3 ≤ a := by
      have ha_prime := Nat.prime_of_mem_primeFactors ha_m
      have ha_dvd : a ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors ha_m) (by decide)) _
      have ha_odd := odd_of_dvd_odd_zr hodd ha_dvd
      have := ha_prime.two_le; have := Nat.odd_iff.mp ha_odd; omega
    have hb_ge5 : 5 ≤ b := by
      have hb_dvd : b ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hb_m) (by decide)) _
      have hb_odd := odd_of_dvd_odd_zr hodd hb_dvd
      have := Nat.odd_iff.mp hb_odd; omega
    have ha_ne_x : a ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_S')).1
    have ha_ne_y : a ≠ y := (Finset.mem_erase.mp ha_S').1
    have hb_ne_x : b ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_S')).1
    have hb_ne_y : b ≠ y := (Finset.mem_erase.mp hb_S').1
    have hsub4 : ({a, b, x, y} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hprod_eq : ∏ q ∈ ({a, b, x, y} : Finset ℕ), q = a * b * x * y := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_pair (by omega)]
      ring
    have hrad_ge : 3 * 5 * 101 * 103 ≤ radical P.m := by
      have h1 : 3 * 5 * 101 * 103 ≤ a * b * x * y :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha_ge3 hb_ge5) hx_ge101) hy_ge103
      have h2 : a * b * x * y ≤ radical P.m := by
        unfold radical
        rw [← hprod_eq]
        exact Finset.prod_le_prod_of_subset_of_one_le hsub4
          (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
      exact le_trans h1 h2
    have h7rad := (seven_mul_radical_m_le n hodd hperf P).1
    omega
  refine ⟨hP₃_ge, hn_gt, hm_ge, fun hα1 ↦ ?_⟩
  exact alpha_one_index_ge_of_m_ge_zr hodd hperf P hα1 hm_ge ⟨630648, rfl⟩ (by decide) (by norm_num)

/-- **[Bloc 2 — Théorème 2 (Pont vers Iannucci 1999, `P₂(n) ≥ 10001`)]** :
Sous `IannucciSecondPrimeStmt`, tout nombre parfait impair `n` vérifie `10001 ≤ P₂(n)`,
`10001 ^ 5 < n`, `11551155 ≤ P.m`, et lorsque `P.α = 1`, `13338123 ≤ P.index` et
`13338123 * P.p < 2 * P.m ^ 2`. -/
theorem iannucci_second_prime_lower_bounds (hIan2 : IannucciSecondPrimeStmt)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    10001 ≤ nthLargestPrimeFactor n 2 ∧
    10001 ^ 5 < n ∧
    11551155 ≤ P.m ∧
    (P.α = 1 → 13338123 ≤ P.index ∧ 13338123 * P.p < 2 * P.m ^ 2) := by
  have hP₂_ge : 10001 ≤ nthLargestPrimeFactor n 2 := hIan2 n hodd hperf
  have hn_gt : 10001 ^ 5 < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hP₂_ge 5) (zelinsky_second_prime_pow_five_lt n hodd hperf)
  have hm_ge : 11551155 ≤ P.m := by
    have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    have hspec := nthLargestPrimeFactor_spec n hodd hperf
    set P₁ := nthLargestPrimeFactor n 1
    set P₂ := nthLargestPrimeFactor n 2
    obtain ⟨hP₁_mem, hP₁_prime, _, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
    obtain ⟨hP₂_mem, _, _, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
    have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
    by_cases hP₂_eq_p : P₂ = P.p
    · have hp_ge : 10001 ≤ P.p := hP₂_eq_p ▸ hP₂_ge
      have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
      rcases hα_cases with hα1 | hα5
      · have hP₁_nep : P₁ ≠ P.p := by omega
        obtain ⟨hP₁_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₁_mem hP₁_nep
        have hm_pos := m_pos_zr P
        have hp2_lt_m : P.p ^ 2 < P.m := by
          by_cases he1_2 : 2 ≤ P.m.factorization P₁
          · have h1 : P₁ ^ 2 ∣ P.m := (hP₁_prime.pow_dvd_iff_le_factorization hm_pos.ne').mpr he1_2
            have hle : P₁ ^ 2 ≤ P.m := Nat.le_of_dvd hm_pos h1
            have hp2_lt : P.p ^ 2 < P₁ ^ 2 := Nat.pow_lt_pow_left (by omega : P.p < P₁) (by decide)
            omega
          · have hne0 : P.m.factorization P₁ ≠ 0 := by
              rw [← Finsupp.mem_support_iff, Nat.support_factorization]
              exact hP₁_m
            have he1_1 : P.m.factorization P₁ = 1 := by dsimp only [P₁] at he1_2 ⊢; omega
            have hm_eq : P.m = P₁ * (P.m / P₁) :=
              (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₁_m)).symm
            have hp_lt := euler_lt_other_m_of_alpha_one_zr hodd hperf P hα1 hP₁_m he1_1 (by omega : P.p < P₁)
            have hlt1 : P.p * P.p < P₁ * (P.m / P₁) :=
              Nat.mul_lt_mul_of_lt_of_lt (by omega : P.p < P₁) hp_lt
            rw [← sq, ← hm_eq] at hlt1
            exact hlt1
        have h10001 : 11551155 ≤ 10001 ^ 2 := by norm_num
        have hp2_ge : 10001 ^ 2 ≤ P.p ^ 2 := Nat.pow_le_pow_left hp_ge 2
        omega
      · have hp2_lt := (euler_prime_lt_m_of_alpha_ge_five n hodd hperf P hα5).2.1
        have h10001 : 11551155 ≤ 10001 ^ 2 := by norm_num
        have hp2_ge : 10001 ^ 2 ≤ P.p ^ 2 := Nat.pow_le_pow_left hp_ge 2
        omega
    · obtain ⟨hP₂_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₂_mem hP₂_eq_p
      have h1155 := m_ge_1155_mul_of_mem_zr hodd hperf P hP₂_m
      have hmul : 1155 * 10001 ≤ 1155 * P₂ := Nat.mul_le_mul_left 1155 hP₂_ge
      omega
  refine ⟨hP₂_ge, hn_gt, hm_ge, fun hα1 ↦ ?_⟩
  exact alpha_one_index_ge_of_m_ge_zr hodd hperf P hα1 hm_ge ⟨6669061, rfl⟩ (by decide) (by norm_num)

/-- **[Bloc 2 — Théorème 3 (Pont vers Goto–Ohno 2008, `P₁(n) ≥ 10 ^ 8 + 1`)]** :
Sous `GotoOhnoLargestPrimeStmt`, tout nombre parfait impair `n` vérifie `10 ^ 8 + 1 ≤ P₁(n)`,
`(10 ^ 8 + 1) ^ 3 < 3 * n`, `333333333333333334 ≤ n`, `1055723 ≤ P.m`, et lorsque `P.α = 1`,
`64365959 ≤ P.index` et `64365959 * P.p < 2 * P.m ^ 2`. -/
theorem goto_ohno_largest_prime_lower_bounds (hGO : GotoOhnoLargestPrimeStmt)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    10 ^ 8 + 1 ≤ nthLargestPrimeFactor n 1 ∧
    (10 ^ 8 + 1) ^ 3 < 3 * n ∧
    333333333333333334 ≤ n ∧
    1055723 ≤ P.m ∧
    (P.α = 1 → 64365959 ≤ P.index ∧ 64365959 * P.p < 2 * P.m ^ 2) := by
  have hP₁_ge : 10 ^ 8 + 1 ≤ nthLargestPrimeFactor n 1 := hGO n hodd hperf
  have h3n_gt : (10 ^ 8 + 1) ^ 3 < 3 * n :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hP₁_ge 3) (acquaah_konyagin_upper_bound n hodd hperf)
  have hn_ge : 333333333333333334 ≤ n := by
    have hnum : 3 * 333333333333333333 < (10 ^ 8 + 1) ^ 3 := by norm_num
    omega
  have hm_ge : 1055723 ≤ P.m := by
    have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    have hspec := nthLargestPrimeFactor_spec n hodd hperf
    set P₁ := nthLargestPrimeFactor n 1
    obtain ⟨hP₁_mem, _, _, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
    by_cases hP₁_eq_p : P₁ = P.p
    · have hp_ge : 10 ^ 8 + 1 ≤ P.p := hP₁_eq_p ▸ hP₁_ge
      have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
      rcases hα_cases with hα1 | hα5
      · have h22291 := (alpha_one_index_ge_22291 n hodd hperf P hα1).2
        by_contra hlt_m
        have hm_le : P.m ≤ 1055722 := by omega
        have h2m2 : 2 * P.m ^ 2 ≤ 2 * 1055722 ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm_le 2)
        have hnum : 2 * 1055722 ^ 2 < 22291 * (10 ^ 8 + 1) := by norm_num
        have h22291_le : 22291 * (10 ^ 8 + 1) ≤ 22291 * P.p := Nat.mul_le_mul_left 22291 hp_ge
        omega
      · have hp2_lt := (euler_prime_lt_m_of_alpha_ge_five n hodd hperf P hα5).2.1
        have hnum : 1055723 ≤ (10 ^ 8 + 1) ^ 2 := by norm_num
        have hp2_ge : (10 ^ 8 + 1) ^ 2 ≤ P.p ^ 2 := Nat.pow_le_pow_left hp_ge 2
        omega
    · obtain ⟨hP₁_m, _, _⟩ := non_euler_mem_m_and_fact_zr P hP₁_mem hP₁_eq_p
      have h1155 := m_ge_1155_mul_of_mem_zr hodd hperf P hP₁_m
      have hnum : 1055723 ≤ 1155 * (10 ^ 8 + 1) := by norm_num
      have hmul : 1155 * (10 ^ 8 + 1) ≤ 1155 * P₁ := Nat.mul_le_mul_left 1155 hP₁_ge
      omega
  refine ⟨hP₁_ge, h3n_gt, hn_ge, hm_ge, fun hα1 ↦ ?_⟩
  have h4n := (alpha_one_n_lt_two_mul_index_cube n hodd hperf P hα1).1
  have h15d3 : 4 * (10 ^ 8 + 1) ^ 3 < 15 * P.index ^ 3 := by
    calc
      4 * (10 ^ 8 + 1) ^ 3 < 4 * (3 * n) := Nat.mul_lt_mul_of_pos_left h3n_gt (by decide)
      _ = 3 * (4 * n) := by ring
      _ < 3 * (5 * P.index ^ 3) := Nat.mul_lt_mul_of_pos_left h4n (by decide)
      _ = 15 * P.index ^ 3 := by ring
  have hd_ge : 64365959 ≤ P.index := by
    by_contra hlt_d
    have hd_le : P.index ≤ 64365958 := by omega
    have h15_le : 15 * P.index ^ 3 ≤ 15 * 64365958 ^ 3 :=
      Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left hd_le 3)
    have hnum : 15 * 64365958 ^ 3 < 4 * (10 ^ 8 + 1) ^ 3 := by norm_num
    omega
  have hp_lt_σp : P.p < σ 1 (P.p ^ P.α) := by
    have h := prime_pow_lt_sigma_zr P.hp_prime (by have := P.hα4; omega : 1 ≤ P.α)
    conv_lhs at h => rw [hα1, pow_one]
    exact h
  have h2m2 : 2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := by
    rw [P.hsigma_p]
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have hprod_lt : 64365959 * P.p < 2 * P.m ^ 2 := by
    rw [h2m2]
    calc
      64365959 * P.p < 64365959 * σ 1 (P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hp_lt_σp (by decide)
      _ ≤ P.index * σ 1 (P.p ^ P.α) := Nat.mul_le_mul_right _ hd_ge
  exact ⟨hd_ge, hprod_lt⟩

/-- **[Bloc 2 — Théorème 4 (Borne combinée Goto–Ohno × Iannucci–Zelinsky)]** :
Sous `GotoOhnoLargestPrimeStmt` et `IannucciSecondPrimeStmt`, tout nombre parfait impair `n`
vérifie `(10 ^ 8 + 1) ^ 2 * (10 ^ 4 + 1) ^ 2 < n` et `10 ^ 24 < n`. -/
theorem goto_ohno_and_iannucci_combined_lower_bounds
    (hGO : GotoOhnoLargestPrimeStmt) (hIan2 : IannucciSecondPrimeStmt)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (10 ^ 8 + 1) ^ 2 * (10 ^ 4 + 1) ^ 2 < n ∧ 10 ^ 24 < n := by
  have hP₁ : 10 ^ 8 + 1 ≤ nthLargestPrimeFactor n 1 := hGO n hodd hperf
  have hP₂ : 10 ^ 4 + 1 ≤ nthLargestPrimeFactor n 2 := hIan2 n hodd hperf
  have hsq1 : (10 ^ 8 + 1) ^ 2 ≤ (nthLargestPrimeFactor n 1) ^ 2 := Nat.pow_le_pow_left hP₁ 2
  have hsq2 : (10 ^ 4 + 1) ^ 2 ≤ (nthLargestPrimeFactor n 2) ^ 2 := Nat.pow_le_pow_left hP₂ 2
  have hmul : (10 ^ 8 + 1) ^ 2 * (10 ^ 4 + 1) ^ 2 < n :=
    lt_of_le_of_lt (Nat.mul_le_mul hsq1 hsq2) (zelinsky_first_two_primes_sq_mul_lt n hodd hperf)
  have h24 : 10 ^ 24 < (10 ^ 8 + 1) ^ 2 * (10 ^ 4 + 1) ^ 2 := by norm_num
  exact ⟨hmul, lt_trans h24 hmul⟩

/-! ### Bloc 3 : Raffinements de Touchard–Roberts, congruences modulo 8/16/48/144 et Ω(n) -/

private theorem one_add_dvd_sigma_odd_pow_zr {q e : ℕ} (hq : q.Prime) (he : Odd e) :
    q + 1 ∣ σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  rcases he with ⟨k, rfl⟩
  have hlen : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
  rw [hlen]
  induction k + 1 with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty, dvd_zero]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    have hterm : q ^ (2 * m) + q ^ (2 * m + 1) = q ^ (2 * m) * (q + 1) := by ring
    rw [hterm]
    exact dvd_mul_left (q + 1) (q ^ (2 * m))

private theorem pow_odd_mod_three_zr {p a : ℕ} (hp3 : ¬ (3 ∣ p)) (ha : Odd a) :
    p ^ a % 3 = p % 3 := by
  rcases ha with ⟨k, rfl⟩
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hsq : p ^ 2 % 3 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases hmod with hmod | hmod
    · rw [hmod]
    · rw [hmod]
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 3), one_mul, Nat.mod_mod]

private theorem radical_factorization_apply_zr (m q : ℕ) :
    (radical m).factorization q = if q ∈ m.primeFactors then 1 else 0 := by
  unfold radical
  have hne0 : ∀ r ∈ m.primeFactors, r ≠ 0 := fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero
  rw [Nat.factorization_prod hne0, sum_apply]
  have hsum : ∑ r ∈ m.primeFactors, r.factorization q =
      ∑ r ∈ m.primeFactors, (if q = r then 1 else 0) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    rw [hr_pr.factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]

private theorem radical_pos_zr {m : ℕ} : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos

private theorem m_odd_zr {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  apply odd_of_dvd_odd_zr hodd
  conv_rhs => rw [P.hn_eq, sq]
  exact dvd_mul_of_dvd_right (dvd_mul_left P.m P.m) _

private theorem mod_468_of_mod_36_dvd_13_zr {n : ℕ} (h36 : n % 36 = 9) (h13 : 13 ∣ n) :
    n % 468 = 117 := by
  have hmod13 : n % 13 = 0 := Nat.mod_eq_zero_of_dvd h13
  omega

private theorem mod_6084_of_mod_36_dvd_169_zr {n : ℕ} (h36 : n % 36 = 9) (h169 : 169 ∣ n) :
    n % 6084 = 1521 := by
  have hmod169 : n % 169 = 0 := Nat.mod_eq_zero_of_dvd h169
  omega

private theorem mod_324_of_mod_36_dvd_81_zr {n : ℕ} (h36 : n % 36 = 9) (h81 : 81 ∣ n) :
    n % 324 = 81 := by
  have hmod81 : n % 81 = 0 := Nat.mod_eq_zero_of_dvd h81
  omega

private theorem mod_24_iff_mod_8_zr {n p : ℕ} (h12 : n % 12 = 1) (h8 : n % 8 = p % 8) :
    (n % 24 = 1 ↔ p % 8 = 1) ∧ (n % 24 = 13 ↔ p % 8 = 5) := by
  constructor
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

private theorem mod_48_or_144_zr {p : ℕ} (hp16 : p % 16 = 1)
    (h3 : p % 3 = 1 ∨ p % 9 = 8) : p % 48 = 1 ∨ p % 144 = 17 := by
  rcases h3 with h3_1 | h9_8
  · left; omega
  · right; omega

/-- **[Bloc 3 — Théorème 1 (Raffinement de Touchard par Roberts)]** :
Pour tout nombre parfait impair `n` et toute paramétrisation `P : OddPerfectParams n` :
- `n % 12 = 1 ∨ n % 324 = 81 ∨ n % 468 = 117` ;
- si `¬ (3 ∣ n)`, alors `P.p % 12 = 1`, `n % 12 = 1`, `(n % 24 = 1 ↔ P.p % 8 = 1)` et
  `(n % 24 = 13 ↔ P.p % 8 = 5)` ;
- si `3 ∣ n`, alors `n % 36 = 9`, si `P.m.factorization 3 = 1` alors `13 ∣ n`,
  `n % 468 = 117`, `(P.p = 13 → 7 ∣ n ∧ ¬ (5 ∣ n))` et `(P.p ≠ 13 → n % 6084 = 1521)`,
  et si `2 ≤ P.m.factorization 3` alors `n % 324 = 81`. -/
theorem roberts_touchard_congruence_refinement
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (n % 12 = 1 ∨ n % 324 = 81 ∨ n % 468 = 117) ∧
    (¬ (3 ∣ n) →
      P.p % 12 = 1 ∧
      n % 12 = 1 ∧
      (n % 24 = 1 ↔ P.p % 8 = 1) ∧
      (n % 24 = 13 ↔ P.p % 8 = 5)) ∧
    (3 ∣ n →
      n % 36 = 9 ∧
      (P.m.factorization 3 = 1 →
        13 ∣ n ∧
        n % 468 = 117 ∧
        (P.p = 13 → 7 ∣ n ∧ ¬ (5 ∣ n)) ∧
        (P.p ≠ 13 → n % 6084 = 1521)) ∧
      (2 ≤ P.m.factorization 3 → n % 324 = 81)) := by
  have htouch := touchard_congruence n hodd hperf
  have _ := hperf
  have hm_odd : Odd P.m := m_odd_zr hodd P
  have hp_odd : Odd P.p := P.hp_prime.odd_of_ne_two (by have := P.hp4; omega)
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hm2_mod8 : P.m ^ 2 % 8 = 1 := odd_sq_mod_eight_zr hm_odd
  have hpα_mod8 : P.p ^ P.α % 8 = P.p % 8 := odd_pow_odd_mod_eight_zr hp_odd hα_odd
  have hn_mod8 : n % 8 = P.p % 8 := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.mul_mod, hpα_mod8, hm2_mod8, mul_one, Nat.mod_mod]
  have hnot3 :
      ¬ (3 ∣ n) →
        P.p % 12 = 1 ∧
        n % 12 = 1 ∧
        (n % 24 = 1 ↔ P.p % 8 = 1) ∧
        (n % 24 = 13 ↔ P.p % 8 = 5) := by
    intro h3
    have hn12 : n % 12 = 1 := by
      rcases htouch with h12 | h36
      · exact h12
      · exfalso; apply h3; exact Nat.dvd_of_mod_eq_zero (by omega)
    have hp3 : ¬ (3 ∣ P.p) := by
      intro h3p
      apply h3
      have hα_pos : 0 < P.α := by have := P.hα4; omega
      have h3pα : 3 ∣ P.p ^ P.α := dvd_trans h3p (dvd_pow_self P.p hα_pos.ne')
      rw [P.hn_eq]
      exact dvd_mul_of_dvd_left h3pα _
    have hm3 : ¬ (3 ∣ P.m) := by
      intro h3m
      apply h3
      rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_trans h3m (dvd_pow_self P.m (by decide))) _
    have hm2_mod3 : P.m ^ 2 % 3 = 1 := by
      have hm_mod : P.m % 3 = 1 ∨ P.m % 3 = 2 := by omega
      rw [sq, Nat.mul_mod]
      rcases hm_mod with hmod | hmod
      · rw [hmod]
      · rw [hmod]
    have hpα_mod3 : P.p ^ P.α % 3 = P.p % 3 := pow_odd_mod_three_zr hp3 hα_odd
    have hn_mod3 : n % 3 = P.p % 3 := by
      conv_lhs => rw [P.hn_eq]
      rw [Nat.mul_mod, hpα_mod3, hm2_mod3, mul_one, Nat.mod_mod]
    have hp12 : P.p % 12 = 1 := by
      have hn3 : n % 3 = 1 := by omega
      have hp4 := P.hp4
      omega
    have h24 := mod_24_iff_mod_8_zr hn12 hn_mod8
    exact ⟨hp12, hn12, h24.1, h24.2⟩
  have h3dvd :
      3 ∣ n →
        n % 36 = 9 ∧
        (P.m.factorization 3 = 1 →
          13 ∣ n ∧
          n % 468 = 117 ∧
          (P.p = 13 → 7 ∣ n ∧ ¬ (5 ∣ n)) ∧
          (P.p ≠ 13 → n % 6084 = 1521)) ∧
        (2 ≤ P.m.factorization 3 → n % 324 = 81) := by
    intro h3
    have hn36 : n % 36 = 9 := by
      rcases htouch with h12 | h36
      · exfalso; omega
      · exact h36
    have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
    have h3_dvd_m : 3 ∣ P.m := by
      rw [P.hn_eq] at h3
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h3 with h3pα | h3m2
      · exfalso
        have h3p : 3 ∣ P.p := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3pα
        exact hp_ne3 ((P.hp_prime.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp h3p)
      · exact (by decide : Nat.Prime 3).dvd_of_dvd_pow h3m2
    refine ⟨hn36, ?_, ?_⟩
    · intro hm3_eq1
      have h3_mem : 3 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd_m, (m_pos_zr P).ne'⟩
      have hσ3_dvd_σm : σ 1 (3 ^ 2) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_components_zr P]
        have hmem_dvd :=
          Finset.dvd_prod_of_mem (fun q ↦ σ 1 (q ^ (2 * P.m.factorization q))) h3_mem
        rw [hm3_eq1, mul_one] at hmem_dvd
        exact hmem_dvd
      have hσm_dvd_2n : σ 1 (P.m ^ 2) ∣ 2 * n := by
        rw [← sigma_mul_eq_two_mul_zr P]
        exact dvd_mul_left _ _
      have h13_eq : σ 1 (3 ^ 2) = 13 := by
        rw [sigma_prime_pow_two_eq_zr (by decide : Nat.Prime 3)]
        norm_num
      have h13_dvd_2n : 13 ∣ 2 * n := by
        rw [← h13_eq]
        exact dvd_trans hσ3_dvd_σm hσm_dvd_2n
      have h13_dvd_n : 13 ∣ n := (by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left h13_dvd_2n
      have hn468 : n % 468 = 117 := mod_468_of_mod_36_dvd_13_zr hn36 h13_dvd_n
      refine ⟨h13_dvd_n, hn468, ?_, ?_⟩
      · intro hp13
        have h14_dvd_σp : 14 ∣ σ 1 (P.p ^ P.α) := by
          rw [hp13]
          exact one_add_dvd_sigma_odd_pow_zr (by decide : Nat.Prime 13) hα_odd
        have hσp_dvd_2n : σ 1 (P.p ^ P.α) ∣ 2 * n := by
          rw [← sigma_mul_eq_two_mul_zr P]
          exact dvd_mul_right _ _
        have h14_dvd_2n : 14 ∣ 2 * n := dvd_trans h14_dvd_σp hσp_dvd_2n
        have h7_dvd_2n : 7 ∣ 2 * n := dvd_trans ⟨2, rfl⟩ h14_dvd_2n
        have h7_dvd_n : 7 ∣ n := (by decide : Nat.Coprime 7 2).dvd_of_dvd_mul_left h7_dvd_2n
        refine ⟨h7_dvd_n, ?_⟩
        intro h5_dvd_n
        have h21 : 21 ∣ n := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3 h7_dvd_n
        have h105 : 105 ∣ n := (by decide : Nat.Coprime 21 5).mul_dvd_of_dvd_of_dvd h21 h5_dvd_n
        exact sylvester_not_dvd_105 n hodd hperf h105
      · intro hp_ne13
        have h13_dvd_m : 13 ∣ P.m := by
          rw [P.hn_eq] at h13_dvd_n
          rcases (by decide : Nat.Prime 13).dvd_mul.mp h13_dvd_n with h13pα | h13m2
          · exfalso
            have h13p : 13 ∣ P.p := (by decide : Nat.Prime 13).dvd_of_dvd_pow h13pα
            exact hp_ne13 ((P.hp_prime.dvd_iff_eq (by decide : (13 : ℕ) ≠ 1)).mp h13p)
          · exact (by decide : Nat.Prime 13).dvd_of_dvd_pow h13m2
        have h169_dvd_n : 169 ∣ n := by
          have h169_m2 : 169 ∣ P.m ^ 2 := by
            simpa only [sq] using Nat.mul_dvd_mul h13_dvd_m h13_dvd_m
          rw [P.hn_eq]
          exact dvd_mul_of_dvd_right h169_m2 _
        exact mod_6084_of_mod_36_dvd_169_zr hn36 h169_dvd_n
    · intro hm3_ge2
      have h9_dvd_m : 3 ^ 2 ∣ P.m := by
        have hpow_dvd : 3 ^ P.m.factorization 3 ∣ P.m := Nat.ordProj_dvd P.m 3
        exact dvd_trans (Nat.pow_dvd_pow 3 hm3_ge2) hpow_dvd
      have h81_dvd_m2 : 81 ∣ P.m ^ 2 := by
        have hsq : (3 ^ 2) ^ 2 = 81 := by norm_num
        rw [← hsq]
        exact pow_dvd_pow_of_dvd h9_dvd_m 2
      have h81_dvd_n : 81 ∣ n := by
        rw [P.hn_eq]
        exact dvd_mul_of_dvd_right h81_dvd_m2 _
      exact mod_324_of_mod_36_dvd_81_zr hn36 h81_dvd_n
  refine ⟨?_, hnot3, h3dvd⟩
  by_cases h3 : 3 ∣ n
  · have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
    have h3_dvd_m : 3 ∣ P.m := by
      rw [P.hn_eq] at h3
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h3 with h3pα | h3m2
      · exfalso
        have h3p : 3 ∣ P.p := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3pα
        exact hp_ne3 ((P.hp_prime.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp h3p)
      · exact (by decide : Nat.Prime 3).dvd_of_dvd_pow h3m2
    have hm3_ge1 : 1 ≤ P.m.factorization 3 :=
      (by decide : Nat.Prime 3).factorization_pos_of_dvd (m_pos_zr P).ne' h3_dvd_m
    by_cases hm3_eq1 : P.m.factorization 3 = 1
    · exact Or.inr (Or.inr ((h3dvd h3).2.1 hm3_eq1).2.1)
    · have hm3_ge2 : 2 ≤ P.m.factorization 3 := by omega
      exact Or.inr (Or.inl ((h3dvd h3).2.2 hm3_ge2))
  · exact Or.inl (hnot3 h3).2.1

/-- **[Bloc 3 — Théorème 2 (Congruences d'Euler sur s, index, p et α)]** :
Pour tout nombre parfait impair `n` et toute paramétrisation `P : OddPerfectParams n` :
- `P.m ^ 2 % 8 = 1` et `n % 8 = P.p % 8` ;
- `P.index % 4 = P.s % 4` ;
- `P.s % 4 = 1 ↔ (P.p % 8 = 1 ↔ P.α % 8 = 1)` (et en particulier pour `P.s = 1`) ;
- si `P.α = 1` et `P.s = 1`, alors `P.p % 48 = 1 ∨ P.p % 144 = 17`. -/
theorem euler_s_index_mod_congruences
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    P.m ^ 2 % 8 = 1 ∧
    n % 8 = P.p % 8 ∧
    P.index % 4 = P.s % 4 ∧
    (P.s % 4 = 1 ↔ (P.p % 8 = 1 ↔ P.α % 8 = 1)) ∧
    (P.s = 1 → (P.p % 8 = 1 ↔ P.α % 8 = 1)) ∧
    (P.α = 1 → P.s = 1 → P.p % 48 = 1 ∨ P.p % 144 = 17) := by
  have _ := hperf
  have hm_odd : Odd P.m := m_odd_zr hodd P
  have hp_odd : Odd P.p := P.hp_prime.odd_of_ne_two (by have := P.hp4; omega)
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hm2_mod8 : P.m ^ 2 % 8 = 1 := odd_sq_mod_eight_zr hm_odd
  have hpα_mod8 : P.p ^ P.α % 8 = P.p % 8 := odd_pow_odd_mod_eight_zr hp_odd hα_odd
  have hn_mod8 : n % 8 = P.p % 8 := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.mul_mod, hpα_mod8, hm2_mod8, mul_one, Nat.mod_mod]
  have hs_odd : Odd P.s := by
    apply odd_of_dvd_odd_zr hm_odd
    dsimp only [OddPerfectParams.m]
    exact ⟨P.u * P.v, by ring⟩
  have hu_odd : Odd P.u := by
    apply odd_of_dvd_odd_zr hm_odd
    dsimp only [OddPerfectParams.m]
    exact ⟨P.s * P.v, by ring⟩
  have hv_odd : Odd P.v := by
    apply odd_of_dvd_odd_zr hm_odd
    dsimp only [OddPerfectParams.m]
    exact ⟨P.s * P.u, by ring⟩
  have hu2_mod8 : P.u ^ 2 % 8 = 1 := odd_sq_mod_eight_zr hu_odd
  have hv2_mod8 : P.v ^ 2 % 8 = 1 := odd_sq_mod_eight_zr hv_odd
  have hd_mod4 : P.index % 4 = P.s % 4 := by
    dsimp only [OddPerfectParams.index]
    have hu2_mod4 : P.u ^ 2 % 4 = 1 := by omega
    rw [Nat.mul_mod, hu2_mod4, mul_one, Nat.mod_mod]
  have hs_mod4_iff : P.s % 4 = 1 ↔ (P.p % 8 = 1 ↔ P.α % 8 = 1) := by
    set a := P.α / 4
    have hα_eq : P.α = 4 * a + 1 := by have := P.hα4; omega
    have hα_succ : P.α + 1 = 4 * a + 2 := by omega
    have hσp_sum : σ 1 (P.p ^ P.α) % 8 =
        if P.p % 8 = 1 then (if a % 2 = 0 then 2 else 6)
        else (if a % 2 = 0 then 6 else 2) := by
      rw [sigma_one_prime_pow P.hp_prime, hα_succ]
      exact sum_pow_mod_eight_zr P.hp4 a
    have hσp_rhs : σ 1 (P.p ^ P.α) % 8 = (2 * P.s) % 8 := by
      rw [P.hsigma_p, Nat.mul_mod, hv2_mod8, mul_one, Nat.mod_mod]
    have hs4_cases : P.s % 4 = 1 ∨ P.s % 4 = 3 := by
      have := Nat.odd_iff.mp hs_odd
      omega
    have hp8_cases : P.p % 8 = 1 ∨ P.p % 8 = 5 := by
      have := P.hp4
      omega
    have hα8_eq : P.α % 8 = 1 ↔ a % 2 = 0 := by omega
    rw [hσp_rhs] at hσp_sum
    rcases hs4_cases with hs1 | hs3
    · have h2s : (2 * P.s) % 8 = 2 := by omega
      rw [h2s] at hσp_sum
      simp only [hs1, true_iff]
      rcases hp8_cases with hp1 | hp5
      · simp only [hp1, ↓reduceIte] at hσp_sum
        have ha0 : a % 2 = 0 := by
          by_contra hne
          simp only [hne, ↓reduceIte] at hσp_sum
          omega
        simp only [hp1, hα8_eq.mpr ha0]
      · have hp_ne1 : P.p % 8 ≠ 1 := by omega
        simp only [hp_ne1, ↓reduceIte] at hσp_sum
        have ha1 : a % 2 ≠ 0 := by
          intro ha0
          simp only [ha0, ↓reduceIte] at hσp_sum
          omega
        constructor <;> intro h
        · exfalso; exact hp_ne1 h
        · exfalso; exact ha1 (hα8_eq.mp h)
    · have h2s : (2 * P.s) % 8 = 6 := by omega
      rw [h2s] at hσp_sum
      have hs_ne1 : P.s % 4 ≠ 1 := by omega
      constructor
      · intro h; exact absurd h hs_ne1
      · intro heqv
        exfalso
        rcases hp8_cases with hp1 | hp5
        · simp only [hp1, ↓reduceIte] at hσp_sum
          have ha1 : a % 2 ≠ 0 := by
            intro ha0
            simp only [ha0, ↓reduceIte] at hσp_sum
            omega
          exact ha1 (hα8_eq.mp (heqv.mp hp1))
        · have hp_ne1 : P.p % 8 ≠ 1 := by omega
          simp only [hp_ne1, ↓reduceIte] at hσp_sum
          have ha0 : a % 2 = 0 := by
            by_contra ha1
            simp only [ha1, ↓reduceIte] at hσp_sum
            omega
          exact hp_ne1 (heqv.mpr (hα8_eq.mpr ha0))
  refine ⟨hm2_mod8, hn_mod8, hd_mod4, hs_mod4_iff, fun hs1 ↦ hs_mod4_iff.mp (by omega), ?_⟩
  intro hα1 hs1
  have hσp_eq : P.p + 1 = 2 * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    rw [hs1, mul_one] at h
    exact h
  have hp16 : P.p % 16 = 1 := by
    have h2v2 : (2 * P.v ^ 2) % 16 = 2 := by omega
    omega
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hp_not3 : ¬ (3 ∣ P.p) := fun h3p ↦
    hp_ne3 ((P.hp_prime.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp h3p)
  have hp3_cases : P.p % 3 = 1 ∨ P.p % 3 = 2 := by omega
  apply mod_48_or_144_zr hp16
  rcases hp3_cases with hp3_1 | hp3_2
  · exact Or.inl hp3_1
  · right
    have h3_dvd_p1 : 3 ∣ P.p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [hσp_eq] at h3_dvd_p1
    have h3_dvd_v2 : 3 ∣ P.v ^ 2 := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_dvd_p1
    have h3_dvd_v : 3 ∣ P.v := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3_dvd_v2
    have h9_dvd_v2 : 9 ∣ P.v ^ 2 := by simpa only [sq] using Nat.mul_dvd_mul h3_dvd_v h3_dvd_v
    have h9_dvd_p1 : 9 ∣ P.p + 1 := by
      rw [hσp_eq]
      exact dvd_mul_of_dvd_right h9_dvd_v2 2
    have hp_ge5 : 5 ≤ P.p := by have := P.hp4; have := P.hp_prime.two_le; omega
    omega

/-- **[Bloc 3 — Théorème 3 (Identité exacte pour Ω(n))]** :
Pour tout nombre parfait impair `n` et toute paramétrisation `P : OddPerfectParams n` :
- `bigOmega n = P.α + 2 * omega n - 2 + 2 * bigOmega (P.m / radical P.m)` ;
- `1 ≤ bigOmega (P.m / radical P.m)` ;
- si aucun premier `q₀ ∈ P.m.primeFactors` n'a `P.m.factorization q₀ = 2` avec tous les autres à `1`,
  alors `2 ≤ bigOmega (P.m / radical P.m)`. -/
theorem odd_perfect_bigOmega_identity
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    bigOmega n = P.α + 2 * omega n - 2 + 2 * bigOmega (P.m / radical P.m) ∧
    1 ≤ bigOmega (P.m / radical P.m) ∧
    ((¬ ∃ q₀ ∈ P.m.primeFactors, P.m.factorization q₀ = 2 ∧
        ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1) →
      2 ≤ bigOmega (P.m / radical P.m)) := by
  have hm_pos : 0 < P.m := m_pos_zr P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  have hrad_dvd : radical P.m ∣ P.m := (radical_dvd_self hm0).1
  have hrad_pos : 0 < radical P.m := radical_pos_zr
  have hrad0 : radical P.m ≠ 0 := hrad_pos.ne'
  set k := P.m / radical P.m
  have hk_mul : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hk, zero_mul] at hk_mul
    exact hm0 hk_mul.symm
  have hω_rel : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hω_ge1 : 1 ≤ omega n := by omega
  have hΩ_m : bigOmega P.m = bigOmega k + omega P.m := by
    conv_lhs => rw [← hk_mul]
    rw [bigOmega_mul_zr hk0 hrad0, bigOmega_radical_eq_omega_zr hm0]
  have hΩ_n : bigOmega n = P.α + 2 * bigOmega P.m := by
    have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
    have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
    conv_lhs => rw [P.hn_eq]
    rw [bigOmega_mul_zr hpα0 hm20, bigOmega_prime_pow_zr P.hp_prime P.α, sq,
      bigOmega_mul_zr hm0 hm0]
    ring
  have hid : bigOmega n = P.α + 2 * omega n - 2 + 2 * bigOmega k := by
    rw [hΩ_n, hΩ_m, hω_rel]
    omega
  have hst := (radical_bounds_of_steuerwald n hodd hperf P).1
  have hk_ge3 : 3 ≤ k := by
    conv_rhs at hst => rw [← hk_mul]
    exact Nat.le_of_mul_le_mul_right hst hrad_pos
  have hk_gt1 : 1 < k := by omega
  have hk1 : 1 ≤ bigOmega k := bigOmega_ge_one_of_ne_one_zr hk_gt1
  refine ⟨hid, hk1, fun hno ↦ ?_⟩
  apply bigOmega_ge_two_of_not_prime_zr hk_gt1
  intro hk_pr
  apply hno
  have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hk_mul.symm⟩
  have hk_mem : k ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hk_pr, hk_dvd_m, hm0⟩
  have hm_fact : ∀ q : ℕ, P.m.factorization q =
      (if q = k then 1 else 0) + (if q ∈ P.m.primeFactors then 1 else 0) := by
    intro q
    conv_lhs => rw [← hk_mul]
    rw [Nat.factorization_mul hk0 hrad0, add_apply, hk_pr.factorization,
      Finsupp.single_apply, radical_factorization_apply_zr P.m q]
  refine ⟨k, hk_mem, ?_, fun q hq hne ↦ ?_⟩
  · rw [hm_fact k]
    simp only [hk_mem, ↓reduceIte]
  · rw [hm_fact q]
    simp only [hne, hq, ↓reduceIte]

/-- **[Bloc 3 — Théorème 4 (Minorations de Ω(n) à la Zelinsky)]** :
Pour tout nombre parfait impair `n` et toute paramétrisation `P : OddPerfectParams n` :
- `2 * omega n + 1 ≤ bigOmega n` et `11 ≤ bigOmega n` ;
- si `5 ≤ P.α`, alors `2 * omega n + 5 ≤ bigOmega n` et `15 ≤ bigOmega n` ;
- si `¬ (3 ∣ n)`, alors `2 * omega n + 3 ≤ bigOmega n`, `19 ≤ bigOmega n` et `17 ≤ bigOmega n` ;
- sous `¬ (3 ∣ n)` et `¬ (5 ∣ n)`, `33 ≤ bigOmega n` et `31 ≤ bigOmega n` ;
- sous `¬ (3 ∣ n)`, `¬ (5 ∣ n)` et `¬ (7 ∣ n)`, `57 ≤ bigOmega n` et `55 ≤ bigOmega n` ;
- si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 3 = 1`, alors `2 * omega n + 5 ≤ bigOmega n` et
  `15 ≤ bigOmega n`. -/
theorem odd_perfect_bigOmega_lower_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    2 * omega n + 1 ≤ bigOmega n ∧
    11 ≤ bigOmega n ∧
    (5 ≤ P.α → 2 * omega n + 5 ≤ bigOmega n ∧ 15 ≤ bigOmega n) ∧
    (¬ (3 ∣ n) → 2 * omega n + 3 ≤ bigOmega n ∧ 19 ≤ bigOmega n ∧ 17 ≤ bigOmega n) ∧
    (¬ (3 ∣ n) → ¬ (5 ∣ n) → 33 ≤ bigOmega n ∧ 31 ≤ bigOmega n) ∧
    (¬ (3 ∣ n) → ¬ (5 ∣ n) → ¬ (7 ∣ n) → 57 ≤ bigOmega n ∧ 55 ≤ bigOmega n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 3 = 1) →
      2 * omega n + 5 ≤ bigOmega n ∧ 15 ≤ bigOmega n) := by
  obtain ⟨hid, hk1, hk2⟩ := odd_perfect_bigOmega_identity n hodd hperf P
  have hα_ge1 : 1 ≤ P.α := by have := P.hα4; omega
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hid' : bigOmega n + 2 = P.α + 2 * omega n + 2 * bigOmega (P.m / radical P.m) := by
    have hge2 : 2 ≤ P.α + 2 * omega n := by omega
    linarith [Nat.sub_add_cancel hge2, hid]
  clear hid
  have h_base : 2 * omega n + 1 ≤ bigOmega n := by linarith
  have h_11 : 11 ≤ bigOmega n := by linarith
  have h_α5 : 5 ≤ P.α → 2 * omega n + 5 ≤ bigOmega n ∧ 15 ≤ bigOmega n := fun hα5 ↦
    ⟨by linarith, by linarith⟩
  have h_not3 : ¬ (3 ∣ n) →
      2 * omega n + 3 ≤ bigOmega n ∧ 19 ≤ bigOmega n ∧ 17 ≤ bigOmega n := by
    intro h3
    have hno : ¬ ∃ q₀ ∈ P.m.primeFactors, P.m.factorization q₀ = 2 ∧
        ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1 := by
      rintro ⟨q₀, hq₀_mem, hq₀_e, hrest⟩
      exact h3 (brauer_three_dvd n hodd hperf P hq₀_mem hq₀_e hrest)
    have hk_ge2 : 2 ≤ bigOmega (P.m / radical P.m) := hk2 hno
    have hω8 : 8 ≤ omega n := eight_le_omega_of_not_three_dvd n hodd hperf h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have h_not35 : ¬ (3 ∣ n) → ¬ (5 ∣ n) → 33 ≤ bigOmega n ∧ 31 ≤ bigOmega n := by
    intro h3 h5
    have hlb := (h_not3 h3).1
    have hω15 : 15 ≤ omega n := fifteen_le_omega_of_not_three_five_dvd n hodd hperf h3 h5
    exact ⟨by linarith, by linarith⟩
  have h_not357 : ¬ (3 ∣ n) → ¬ (5 ∣ n) → ¬ (7 ∣ n) →
      57 ≤ bigOmega n ∧ 55 ≤ bigOmega n := by
    intro h3 h5 h7
    have hlb := (h_not3 h3).1
    have hω27 : 27 ≤ omega n :=
      twentyseven_le_omega_of_not_three_five_seven_dvd n hodd hperf h3 h5 h7
    exact ⟨by linarith, by linarith⟩
  have h_mod3 : (∀ q ∈ P.m.primeFactors, P.m.factorization q % 3 = 1) →
      2 * omega n + 5 ≤ bigOmega n ∧ 15 ≤ bigOmega n := by
    intro hm_mod3
    obtain ⟨h3_mem, h3_ge4, _⟩ :=
      four_le_m_factorization_three_of_all_mod_three_eq_one n hodd hperf P hm_mod3
    have hm0 : P.m ≠ 0 := (m_pos_zr P).ne'
    have hrad0 : radical P.m ≠ 0 := radical_pos_zr.ne'
    have hrad_dvd : radical P.m ∣ P.m := (radical_dvd_self hm0).1
    set k := P.m / radical P.m
    have hk_mul : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
    have hk0 : k ≠ 0 := by
      intro hk
      rw [hk, zero_mul] at hk_mul
      exact hm0 hk_mul.symm
    have hk3_ge3 : 3 ≤ k.factorization 3 := by
      have hfact_mul : P.m.factorization 3 = k.factorization 3 + (radical P.m).factorization 3 := by
        conv_lhs => rw [← hk_mul]
        rw [Nat.factorization_mul hk0 hrad0, add_apply]
      have hrad3 : (radical P.m).factorization 3 = 1 := by
        rw [radical_factorization_apply_zr P.m 3]
        simp only [h3_mem, ↓reduceIte]
      omega
    have h27_dvd_k : 3 ^ 3 ∣ k :=
      dvd_trans (Nat.pow_dvd_pow 3 hk3_ge3) (Nat.ordProj_dvd k 3)
    rcases h27_dvd_k with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro ht_eq
      rw [ht_eq, mul_zero] at ht
      exact hk0 ht
    have hk_ge3 : 3 ≤ bigOmega (P.m / radical P.m) := by
      change 3 ≤ bigOmega k
      rw [ht, bigOmega_mul_zr (by norm_num) ht0, bigOmega_prime_pow_zr (by decide : Nat.Prime 3) 3]
      omega
    exact ⟨by linarith, by linarith⟩
  exact ⟨h_base, h_11, h_α5, h_not3, h_not35, h_not357, h_mod3⟩

/-- **[Bloc 3 — Théorème 5 (Filtre anti-spoof de Descartes sur Zelinsky et Roberts)]** :
Le *spoof* de Descartes `198585576189 = 3² · 7² · 11² · 13² · 19² · 61¹` satisfait toutes les
congruences de Roberts (`198585576189 % 468 = 117`, `% 6084 = 1521`) et les bornes monomiales
de Zelinsky (`13^5 < n`, `22021^2 * 13^2 < n`, `11^6 < n`, `3 * n < 22021^3`), mais viole
`Nat.Prime 22021` et vérifie `bigOmega 198585576189 = 11 < 13 = 2 * omega 198585576189 + 1`. -/
theorem descartesSpoof_zelinsky_and_roberts_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    198585576189 % 468 = 117 ∧
    198585576189 % 6084 = 1521 ∧
    13 ^ 5 < 198585576189 ∧
    22021 ^ 2 * 13 ^ 2 < 198585576189 ∧
    11 ^ 6 < 198585576189 ∧
    3 * 198585576189 < 22021 ^ 3 ∧
    ¬ Nat.Prime 22021 ∧
    (descartesSpoof.map Prod.snd).sum < 2 * descartesSpoof.length + 1 ∧
    omega 198585576189 = 6 ∧
    bigOmega 198585576189 = 11 ∧
    bigOmega 198585576189 < 2 * omega 198585576189 + 1 := by
  have hspoof : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold spoofValue descartesSpoof
    norm_num
  have hmod468 : 198585576189 % 468 = 117 := by norm_num
  have hmod6084 : 198585576189 % 6084 = 1521 := by norm_num
  have h13_5 : 13 ^ 5 < 198585576189 := by norm_num
  have h22021_13 : 22021 ^ 2 * 13 ^ 2 < 198585576189 := by norm_num
  have h11_6 : 11 ^ 6 < 198585576189 := by norm_num
  have h3_cube : 3 * 198585576189 < 22021 ^ 3 := by norm_num
  have hnp_22021 : ¬ Nat.Prime 22021 := by
    intro hp
    have h := hp.eq_one_or_self_of_dvd 61 ⟨361, by norm_num⟩
    omega
  have hsum_len : (descartesSpoof.map Prod.snd).sum < 2 * descartesSpoof.length + 1 := by
    unfold descartesSpoof
    norm_num
  have hfac : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hp61 : Nat.Prime 61 := by norm_num
  have hΩ : bigOmega 198585576189 = 11 := by
    rw [hfac,
      bigOmega_mul_zr (by norm_num) (by norm_num),
      bigOmega_mul_zr (by norm_num) (by norm_num),
      bigOmega_mul_zr (by norm_num) (by norm_num),
      bigOmega_mul_zr (by norm_num) (by norm_num),
      bigOmega_mul_zr (by norm_num) (by norm_num),
      bigOmega_prime_pow_zr hp3 2,
      bigOmega_prime_pow_zr hp7 2,
      bigOmega_prime_pow_zr hp11 2,
      bigOmega_prime_pow_zr hp13 2,
      bigOmega_prime_pow_zr hp19 2]
    have h61 : bigOmega 61 = 1 := by simpa only [pow_one] using bigOmega_prime_pow_zr hp61 1
    rw [h61]
  have hω : omega 198585576189 = 6 := by
    unfold omega
    rw [hfac,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp3,
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp7,
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp11,
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp13,
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp19,
      hp61.primeFactors]
    rw [Finset.union_singleton, Finset.union_singleton, Finset.union_singleton,
      Finset.union_singleton, Finset.union_singleton,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
      Finset.card_singleton]
  have hlt : bigOmega 198585576189 < 2 * omega 198585576189 + 1 := by omega
  exact ⟨hspoof, hmod468, hmod6084, h13_5, h22021_13, h11_6, h3_cube,
    hnp_22021, hsum_len, hω, hΩ, hlt⟩

end Strategy.Proofs
