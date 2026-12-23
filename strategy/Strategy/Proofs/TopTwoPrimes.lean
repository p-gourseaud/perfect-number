module

public import Strategy.Proofs.TopPrimesEngine
public import Strategy.Proofs.ZelinskyAndRoberts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Upper Bounds on the Top Two Prime Factors of an Odd Perfect Number

Completely proves over `ℕ` (elementary, unconditional, zero external assumptions):

1. **`odd_perfect_top_two_primes_prod_lt`**:
   `(nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2) ^ 25 < 2 ^ 25 * n ^ 12`
   (unconditional improvement on the product `P₁(n) * P₂(n)` to exponent `12 / 25 = 0.48`).
2. **`odd_perfect_top_two_primes_prod_lt_15_31`**:
   `(nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2) ^ 31 < 2 ^ 31 * n ^ 15`.
3. **`odd_perfect_alpha_one_sqfree_gen_largest_prime_lt`** and Mathlib-only
   **`odd_perfect_sqfree_gen_largest_prime_lt`**:
   whenever `n = p * m ^ 2` with a squarefree-component Euler generator `q ∣ m`
   (`m.factorization q = 1` and `p ∣ q ^ 2 + q + 1`), we have
   `nthLargestPrimeFactor n 1 ^ 25 < 2 ^ 25 * n ^ 8` (exponent `8 / 25 = 0.32 < 1 / 3`).
4. **`descartesSpoof_top_two_primes_filter`**:
   anti-spoof verification on Descartes' spoof `198585576189 = 3² · 7² · 11² · 13² · 22021`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared private helpers (`_t2p`) -/

private theorem m_pos_t2p {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_t2p {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem sigma_prime_pow_two_eq_t2p {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem sigma_m_sq_eq_pow_mul_index_t2p {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
  have h := P.hsigma_m
  change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
  rw [h]
  dsimp only [OddPerfectParams.index]
  ring

private theorem p_plus_one_mul_d_eq_two_m_sq_t2p {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    P.index * (P.p + 1) = 2 * P.m ^ 2 := by
  have h := P.hsigma_p
  rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  rw [h]
  ring

private theorem two_mul_n_eq_p_p1_index_t2p {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    2 * n = P.p * (P.p + 1) * P.index := by
  calc
    2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := by conv_lhs => rw [P.hn_eq]
    _ = P.p * (2 * P.m ^ 2) := by rw [hα1, pow_one]; ring
    _ = P.p * (P.index * (P.p + 1)) := by rw [← p_plus_one_mul_d_eq_two_m_sq_t2p P hα1]
    _ = P.p * (P.p + 1) * P.index := by ring

private theorem non_euler_pow_four_lt_t2p {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr : r ∈ n.primeFactors) (hrp : r ≠ P.p) :
    r ^ 4 < n :=
  non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hr hrp

private theorem non_euler_mem_m_t2p {n r : ℕ} (P : OddPerfectParams n)
    (hr : r ∈ n.primeFactors) (hrp : r ≠ P.p) :
    r ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization r := by
  have hpf := (omega_and_radical_eq_of_params n P).1
  rw [hpf, Finset.mem_insert] at hr
  have hr_m : r ∈ P.m.primeFactors := hr.resolve_left hrp
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have he1 : 1 ≤ P.m.factorization r :=
    (hr_pr.dvd_iff_one_le_factorization (m_pos_t2p P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  exact ⟨hr_m, he1⟩

private theorem list_getD_eq_getElem_t2p :
    ∀ (L : List ℕ) (i d : ℕ) (hi : i < L.length), L.getD i d = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, i + 1, d, hi => list_getD_eq_getElem_t2p t i d (Nat.lt_of_succ_lt_succ hi)

/-- Maximality of `P₁(n)` and `P₂(n)` among all prime factors of `n` whenever `2 ≤ omega n`. -/
private theorem primeFactors_le_top_two_t2p {n : ℕ} (hω2 : 2 ≤ omega n) :
    (∀ r ∈ n.primeFactors, r ≤ nthLargestPrimeFactor n 1) ∧
    (∀ r ∈ n.primeFactors, r ≠ nthLargestPrimeFactor n 1 → r ≤ nthLargestPrimeFactor n 2) := by
  set L := n.primeFactors.sort (· ≥ ·)
  have hlen : L.length = omega n := Finset.length_sort (· ≥ ·)
  have h0 : 0 < L.length := by omega
  have h1 : 1 < L.length := by omega
  have hP1 : nthLargestPrimeFactor n 1 = L[0]'h0 := by
    unfold nthLargestPrimeFactor
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    exact list_getD_eq_getElem_t2p L 0 0 h0
  have hP2 : nthLargestPrimeFactor n 2 = L[1]'h1 := by
    unfold nthLargestPrimeFactor
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    exact list_getD_eq_getElem_t2p L 1 0 h1
  have hge : L.Pairwise (· ≥ ·) := Finset.pairwise_sort n.primeFactors (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hge
  constructor
  · intro r hr
    have hrL : r ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrL
    rw [hP1]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact le_rfl
    · exact hge 0 i h0 hi hipos
  · intro r hr hne
    have hrL : r ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrL
    rw [hP2]
    rcases i with _ | i
    · rw [hP1] at hne
      exact absurd rfl hne
    · rcases i with _ | j
      · exact le_rfl
      · exact hge 1 (j + 2) h1 hi (by omega)

private theorem lcm_bound_of_prime_pow_and_lt_t2p {a b : ℕ} (ha : a.Prime) (hb : b < a ^ 2)
    (hb_pos : 0 < b) :
    a * b ≤ Nat.lcm (a ^ 2) b := by
  set g := Nat.gcd (a ^ 2) b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (a ^ 2) hb_pos
  have hg_le_b : g ≤ b := Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right (a ^ 2) b)
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow ha).mp (Nat.gcd_dvd_left (a ^ 2) b)
  have hj_lt2 : j < 2 := by
    by_contra hge2
    have hj2 : j = 2 := by omega
    rw [hj2] at hj_eq
    omega
  have hg_le_a : g ≤ a := by
    have hj1 : j = 0 ∨ j = 1 := by omega
    rcases hj1 with rfl | rfl
    · dsimp only [g]; rw [hj_eq, pow_zero]; exact ha.one_le
    · dsimp only [g]; rw [hj_eq, pow_one]
  have hmul : g * (a * b) ≤ g * Nat.lcm (a ^ 2) b := by
    calc
      g * (a * b) = (g * a) * b := by ring
      _ ≤ (a * a) * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right a hg_le_a)
      _ = a ^ 2 * b := by ring
      _ = Nat.gcd (a ^ 2) b * Nat.lcm (a ^ 2) b := (Nat.gcd_mul_lcm (a ^ 2) b).symm
      _ = g * Nat.lcm (a ^ 2) b := rfl
  exact Nat.le_of_mul_le_mul_left hmul hg_pos

private theorem coprime_pow_mul_div_t2p {n r : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors) (hr_e : P.m.factorization r = 1) :
    let A := n / r ^ 2
    n = r ^ 2 * A ∧ 0 < A ∧ (r ^ 2 + r + 1) ∣ A ∧
    (∀ q ∈ P.m.primeFactors, q ≠ r → q ^ (2 * P.m.factorization q) ∣ A) := by
  intro A
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_nep : r ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hr_mem)
  have hr2_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_mem) 2
  have hr2_n : r ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right hr2_m2 _
  have hn_A : n = r ^ 2 * A := (Nat.mul_div_cancel' hr2_n).symm
  have hA_pos : 0 < A :=
    Nat.div_pos (Nat.le_of_dvd hperf.2 hr2_n) (pow_pos hr_pr.pos 2)
  have hm_pos : 0 < P.m := m_pos_t2p P
  have hnr : n.factorization r = 2 := by
    have hp_r : P.p.factorization r = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hdvd
      exact hr_nep ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hdvd)
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      hp_r, smul_zero, zero_add, smul_eq_mul, hr_e]
  have hr_ndvd_A : ¬ (r ∣ A) := by
    intro hdiv
    have hr3 : r ^ 3 ∣ n := by
      rw [hn_A, show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
      exact mul_dvd_mul_left (r ^ 2) hdiv
    have hle3 : 3 ≤ n.factorization r := (hr_pr.pow_dvd_iff_le_factorization hn0).mp hr3
    omega
  have hcop_r2_A : Nat.Coprime (r ^ 2) A :=
    (hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_A).pow_left 2
  have hσ_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσ_split : σ 1 (r ^ 2) * σ 1 A = (2 * r ^ 2) * A := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_r2_A, ← hn_A, hσ_n, hn_A]
    ring
  have hσ_eq : σ 1 (r ^ 2) = r ^ 2 + r + 1 := sigma_prime_pow_two_eq_t2p hr_pr
  have hσ_odd : Odd (r ^ 2 + r + 1) := by
    rcases Nat.even_or_odd r with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨2 * a ^ 2 + a, ?_⟩; rw [ha]; ring
    · refine ⟨2 * a ^ 2 + 3 * a + 1, ?_⟩; rw [ha]; ring
  have hcop_2r2 : Nat.Coprime (r ^ 2 + r + 1) (2 * r ^ 2) := by
    have hcop_r : Nat.Coprime (r ^ 2 + r + 1) r := by
      rw [Nat.coprime_comm]
      refine hr_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hdvd_r : r ∣ r ^ 2 + r := by rw [sq]; exact dvd_add (dvd_mul_left r r) dvd_rfl
      exact hr_pr.not_dvd_one ((Nat.dvd_add_right hdvd_r).mp hdvd)
    exact hσ_odd.coprime_two_right.mul_right (hcop_r.pow_right 2)
  have hσ_dvd_A : r ^ 2 + r + 1 ∣ A :=
    hcop_2r2.dvd_of_dvd_mul_left ⟨σ 1 A, by rw [← hσ_eq, hσ_split]⟩
  have hq_dvd_A : ∀ q ∈ P.m.primeFactors, q ≠ r → q ^ (2 * P.m.factorization q) ∣ A := by
    intro q hq hqr
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2e_m2 : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := by
      rw [mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m q) 2
    have hq2e_n : q ^ (2 * P.m.factorization q) ∣ r ^ 2 * A := by
      rw [← hn_A]
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right hq2e_m2 _
    have hcop_qr : Nat.Coprime (q ^ (2 * P.m.factorization q)) (r ^ 2) :=
      ((Nat.coprime_primes hq_pr hr_pr).mpr hqr).pow (2 * P.m.factorization q) 2
    exact hcop_qr.dvd_of_dvd_mul_left hq2e_n
  exact ⟨hn_A, hA_pos, hσ_dvd_A, hq_dvd_A⟩

/-- Universal `α = 1` Euler generator decomposition isolating the `q`-valuation `c := v_q(h)`
and the quotient `t' := m' ^ 2 / w`: yields both `P.p ^ 3 * t' < 6 * n` and
`P.p ^ 2 * q ^ (2 * e) < 4 * n` uniformly across `c = 0` and `c ≥ 1`. -/
private theorem alpha_one_euler_gen_tprime_bounds_t2p {n q : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    let e := P.m.factorization q
    let m' := P.m / q ^ e
    let h := (P.p + 1) / 2
    let c := h.factorization q
    let w := h / q ^ c
    let t' := m' ^ 2 / w
    q.Prime ∧ 3 ≤ q ∧ 1 ≤ e ∧
    P.m = q ^ e * m' ∧ 0 < m' ∧ Nat.Coprime q m' ∧
    2 * h = P.p + 1 ∧ 0 < h ∧ h = q ^ c * w ∧ 0 < w ∧ Nat.Coprime q w ∧
    c ≤ 2 * e ∧ m' ^ 2 = w * t' ∧ 0 < t' ∧
    P.index = q ^ (2 * e - c) * t' ∧
    P.p ^ 3 * t' < 6 * n ∧
    P.p ^ 2 * q ^ (2 * e) < 4 * n := by
  intro e m' h c w t'
  obtain ⟨hq_pr, _, hq3, he1, hm_eq, hm'_pos, hcop_qm', hσq_eq, hk1, _, hcop_qk,
    h2h, hh_dvd, hd_eq, hm2_hd, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq_mem hp_dvd
  set k : ℕ := σ 1 (q ^ (2 * e)) / P.p
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hqc_dvd_h : q ^ c ∣ h := Nat.ordProj_dvd h q
  have hh_eq : h = q ^ c * w := (Nat.mul_div_cancel' hqc_dvd_h).symm
  have hw_pos : 0 < w := Nat.div_pos (Nat.le_of_dvd hh_pos hqc_dvd_h) (pow_pos hq_pr.pos c)
  have hcop_qw : Nat.Coprime q w := by
    refine hq_pr.coprime_iff_not_dvd.mpr fun hqw ↦ ?_
    have hqc1 : q ^ (c + 1) ∣ h := by
      rw [hh_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ c) hqw
    have hle : c + 1 ≤ h.factorization q :=
      (hq_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hqc1
    omega
  have hm2_eq : P.m ^ 2 = q ^ (2 * e) * m' ^ 2 := by rw [hm_eq]; ring
  have hc_le : c ≤ 2 * e := by
    have hqc_dvd_m2 : q ^ c ∣ q ^ (2 * e) * m' ^ 2 := by
      rw [← hm2_eq]
      exact dvd_trans hqc_dvd_h hh_dvd
    have hcop_qc_m'2 : Nat.Coprime (q ^ c) (m' ^ 2) := (hcop_qm'.pow_left c).pow_right 2
    exact (Nat.pow_dvd_pow_iff_le_right hq_pr.one_lt).mp (hcop_qc_m'2.dvd_of_dvd_mul_right hqc_dvd_m2)
  have hw_dvd_m'2 : w ∣ m' ^ 2 := by
    have hw_dvd_m2 : w ∣ q ^ (2 * e) * m' ^ 2 := by
      rw [← hm2_eq]
      exact dvd_trans ⟨q ^ c, by change h = w * q ^ c; rw [hh_eq, mul_comm]⟩ hh_dvd
    exact (hcop_qw.symm.pow_right (2 * e)).dvd_of_dvd_mul_left hw_dvd_m2
  have hm'2_wt' : m' ^ 2 = w * t' := (Nat.mul_div_cancel' hw_dvd_m'2).symm
  have ht'_pos : 0 < t' :=
    Nat.div_pos (Nat.le_of_dvd (pow_pos hm'_pos 2) hw_dvd_m'2) hw_pos
  have hd_qt' : P.index = q ^ (2 * e - c) * t' := by
    have hmul : h * P.index = h * (q ^ (2 * e - c) * t') := by
      calc
        h * P.index = P.m ^ 2 := hm2_hd.symm
        _ = q ^ (2 * e) * m' ^ 2 := hm2_eq
        _ = (q ^ c * q ^ (2 * e - c)) * (w * t') := by
            rw [← pow_add, Nat.add_sub_of_le hc_le, hm'2_wt']
        _ = (q ^ c * w) * (q ^ (2 * e - c) * t') := by ring
        _ = h * (q ^ (2 * e - c) * t') := by rw [hh_eq]
    exact Nat.mul_left_cancel hh_pos hmul
  have hk_le_t' : k ≤ t' := by
    have hk_dvd_t' : k ∣ t' :=
      (hcop_qk.symm.pow_right (2 * e - c)).dvd_of_dvd_mul_left
        ⟨σ 1 (m' ^ 2), by rw [← hd_eq, hd_qt']⟩
    exact Nat.le_of_dvd ht'_pos hk_dvd_t'
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ (2 * e + 1) := by
    rw [← hσq_eq]
    exact sigma_one_prime_pow_geom_eq hq_pr (2 * e)
  have hkp_lt : (q - 1) * k * P.p < q * q ^ (2 * e) := by
    have hpow : q ^ (2 * e + 1) = q * q ^ (2 * e) := pow_succ' q (2 * e)
    have hassoc : (q - 1) * k * P.p = (q - 1) * (k * P.p) := by ring
    omega
  have hp_lt_3q : P.p < 3 * q ^ (2 * e - c) ∧ q ^ c < 2 * t' := by
    rcases Nat.eq_zero_or_pos c with hc0 | hc1
    · rw [hc0, Nat.sub_zero, pow_zero]
      have hp_lt_q : P.p < 3 * q ^ (2 * e) := by
        have hq23 : 2 * q ≤ 3 * (q - 1) := by omega
        have hp_le_kp : P.p ≤ k * P.p := by
          simpa only [one_mul] using Nat.mul_le_mul_right P.p hk1
        have hmul : q * (2 * P.p) < q * (3 * q ^ (2 * e)) := by
          calc
            q * (2 * P.p) = (2 * q) * P.p := by ring
            _ ≤ (3 * (q - 1)) * (k * P.p) := Nat.mul_le_mul hq23 hp_le_kp
            _ = 3 * ((q - 1) * k * P.p) := by ring
            _ < 3 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left hkp_lt (by decide)
            _ = q * (3 * q ^ (2 * e)) := by ring
        have h2p := Nat.lt_of_mul_lt_mul_left hmul
        omega
      exact ⟨hp_lt_q, by omega⟩
    · have h2_le : 2 ≤ (q - 1) * k := Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk1
      have hadd : q ^ (2 * e + 1) + ((q - 1) * k - 1) = (q - 1) * k * (P.p + 1) := by
        have hsub : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
        calc
          q ^ (2 * e + 1) + ((q - 1) * k - 1)
            = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
          _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
          _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [hsub]
          _ = (q - 1) * k * (P.p + 1) := by ring
      have hqc_dvd_rhs : q ^ c ∣ (q - 1) * k * (P.p + 1) := by
        refine ⟨2 * (q - 1) * k * w, ?_⟩
        rw [← h2h]
        change (q - 1) * k * (2 * h) = q ^ c * (2 * (q - 1) * k * w)
        rw [hh_eq]
        ring
      have hqc_dvd_pow : q ^ c ∣ q ^ (2 * e + 1) := Nat.pow_dvd_pow q (by omega)
      have hqc_dvd_sub : q ^ c ∣ (q - 1) * k - 1 :=
        (Nat.dvd_add_right hqc_dvd_pow).mp (hadd.symm ▸ hqc_dvd_rhs)
      have hlb : (q - 2) * q ^ c + 1 ≤ (q - 1) * k :=
        (sub_one_mul_k_lower_bound hq3 hc1 hk1 hqc_dvd_sub).1
      have hlb_lt : (q - 2) * q ^ c < (q - 1) * k := by omega
      have hq_split : q ^ (2 * e) = q ^ c * q ^ (2 * e - c) := by
        rw [← pow_add, Nat.add_sub_of_le hc_le]
      have hp_lt_q : P.p < 3 * q ^ (2 * e - c) := by
        have h1 : (q - 2) * P.p < q * q ^ (2 * e - c) := by
          have hmul : q ^ c * ((q - 2) * P.p) < q ^ c * (q * q ^ (2 * e - c)) := by
            calc
              q ^ c * ((q - 2) * P.p) = ((q - 2) * q ^ c) * P.p := by ring
              _ < ((q - 1) * k) * P.p := Nat.mul_lt_mul_of_pos_right hlb_lt P.hp_prime.pos
              _ < q * q ^ (2 * e) := hkp_lt
              _ = q ^ c * (q * q ^ (2 * e - c)) := by rw [hq_split]; ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hq_le3 : q ≤ 3 * (q - 2) := by omega
        have hmul : q * P.p < q * (3 * q ^ (2 * e - c)) := by
          calc
            q * P.p ≤ 3 * (q - 2) * P.p := Nat.mul_le_mul_right P.p hq_le3
            _ = 3 * ((q - 2) * P.p) := by ring
            _ < 3 * (q * q ^ (2 * e - c)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
            _ = q * (3 * q ^ (2 * e - c)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hqc_lt_2t' : q ^ c < 2 * t' := by
        have hq12 : q - 1 ≤ 2 * (q - 2) := by omega
        have hmul : (q - 2) * q ^ c < (q - 2) * (2 * k) := by
          calc
            (q - 2) * q ^ c < (q - 1) * k := hlb_lt
            _ ≤ 2 * (q - 2) * k := Nat.mul_le_mul_right k hq12
            _ = (q - 2) * (2 * k) := by ring
        have hqc_lt_2k : q ^ c < 2 * k := Nat.lt_of_mul_lt_mul_left hmul
        omega
      exact ⟨hp_lt_q, hqc_lt_2t'⟩
  have hp3t'_lt : P.p ^ 3 * t' < 6 * n := by
    have h2n_eq : 2 * n = P.p * (P.p + 1) * (q ^ (2 * e - c) * t') := by
      rw [two_mul_n_eq_p_p1_index_t2p P hα1, hd_qt']
    have h2n_gt : P.p ^ 2 * q ^ (2 * e - c) * t' < 2 * n := by
      rw [h2n_eq]
      have hpos : 0 < P.p * (q ^ (2 * e - c) * t') :=
        Nat.mul_pos P.hp_prime.pos (Nat.mul_pos (pow_pos hq_pr.pos _) ht'_pos)
      calc
        P.p ^ 2 * q ^ (2 * e - c) * t' = P.p * (P.p * (q ^ (2 * e - c) * t')) := by ring
        _ < (P.p + 1) * (P.p * (q ^ (2 * e - c) * t')) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
        _ = P.p * (P.p + 1) * (q ^ (2 * e - c) * t') := by ring
    calc
      P.p ^ 3 * t' = P.p * (P.p ^ 2 * t') := by ring
      _ < (3 * q ^ (2 * e - c)) * (P.p ^ 2 * t') :=
          Nat.mul_lt_mul_of_pos_right hp_lt_3q.1 (Nat.mul_pos (pow_pos P.hp_prime.pos 2) ht'_pos)
      _ = 3 * (P.p ^ 2 * q ^ (2 * e - c) * t') := by ring
      _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt (by decide)
      _ = 6 * n := by ring
  have hp2q2e_lt : P.p ^ 2 * q ^ (2 * e) < 4 * n := by
    have hn_wt' : n = P.p * q ^ (2 * e) * w * t' := by
      conv_lhs => rw [P.hn_eq]
      change P.p ^ P.α * P.m ^ 2 = P.p * q ^ (2 * e) * w * t'
      rw [hα1, pow_one, hm2_eq, hm'2_wt']
      ring
    have hp_lt_4wt' : P.p < 4 * w * t' := by
      have h1 : P.p + 1 < 4 * w * t' := by
        calc
          P.p + 1 = 2 * h := h2h.symm
          _ = (2 * w) * q ^ c := by rw [hh_eq]; ring
          _ < (2 * w) * (2 * t') := Nat.mul_lt_mul_of_pos_left hp_lt_3q.2 (by omega)
          _ = 4 * w * t' := by ring
      omega
    calc
      P.p ^ 2 * q ^ (2 * e) = P.p * (P.p * q ^ (2 * e)) := by ring
      _ < (4 * w * t') * (P.p * q ^ (2 * e)) :=
          Nat.mul_lt_mul_of_pos_right hp_lt_4wt' (Nat.mul_pos P.hp_prime.pos (pow_pos hq_pr.pos _))
      _ = 4 * (P.p * q ^ (2 * e) * w * t') := by ring
      _ = 4 * n := by conv_rhs => rw [hn_wt']
  exact ⟨hq_pr, hq3, he1, hm_eq, hm'_pos, hcop_qm', h2h, hh_pos, hh_eq, hw_pos, hcop_qw,
    hc_le, hm'2_wt', ht'_pos, hd_qt', hp3t'_lt, hp2q2e_lt⟩

/-! ### Block 1 — Case-split helpers for `(P₁ * P₂) ^ 25 < 2 ^ 25 * n ^ 12` -/

/-- Case 1: neither `P₁` nor `P₂` is the Euler prime `P.p`. -/
private theorem top_two_case1_both_non_euler_t2p {n P₁ P₂ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₁_pr : P₁.Prime) (hP₁_od : Odd P₁)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₂_pr : P₂.Prime) (hP₂_od : Odd P₂)
    (hP₂_lt_P₁ : P₂ < P₁) (hP₁_nep : P₁ ≠ P.p) (hP₂_nep : P₂ ≠ P.p) :
    (P₁ * P₂) ^ 25 < 2 ^ 25 * n ^ 12 := by
  have hP₁_4 : P₁ ^ 4 < n := non_euler_pow_four_lt_t2p hodd hperf P hP₁_mem hP₁_nep
  obtain ⟨hP₁_m, he1_1⟩ := non_euler_mem_m_t2p P hP₁_mem hP₁_nep
  obtain ⟨hP₂_m, he2_1⟩ := non_euler_mem_m_t2p P hP₂_mem hP₂_nep
  set e₁ := P.m.factorization P₁
  set e₂ := P.m.factorization P₂
  have hprod_dvd : P₁ ^ (2 * e₁) * P₂ ^ (2 * e₂) ∣ n := by
    have h1 : P₁ ^ (2 * e₁) ∣ P.m ^ 2 := by
      rw [mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m P₁) 2
    have h2 : P₂ ^ (2 * e₂) ∣ P.m ^ 2 := by
      rw [mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m P₂) 2
    have hcop : Nat.Coprime (P₁ ^ (2 * e₁)) (P₂ ^ (2 * e₂)) :=
      ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow (2 * e₁) (2 * e₂)
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (hcop.mul_dvd_of_dvd_of_dvd h1 h2) _
  have hprod_le : P₁ ^ (2 * e₁) * P₂ ^ (2 * e₂) ≤ n := Nat.le_of_dvd hperf.2 hprod_dvd
  by_cases he1_2 : 2 ≤ e₁
  · have h42 : P₁ ^ 4 * P₂ ^ 2 ≤ n :=
      le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right hP₁_pr.pos (by omega))
        (Nat.pow_le_pow_right hP₂_pr.pos (by omega))) hprod_le
    have h3 : (P₁ * P₂) ^ 3 < 2 ^ 3 * n ^ 1 := by
      have hlt : (P₁ * P₂) ^ 3 < P₁ ^ 4 * P₂ ^ 2 := by
        calc
          (P₁ * P₂) ^ 3 = (P₁ ^ 3 * P₂ ^ 2) * P₂ := by ring
          _ < (P₁ ^ 3 * P₂ ^ 2) * P₁ :=
              Nat.mul_lt_mul_of_pos_left hP₂_lt_P₁
                (Nat.mul_pos (pow_pos hP₁_pr.pos 3) (pow_pos hP₂_pr.pos 2))
          _ = P₁ ^ 4 * P₂ ^ 2 := by ring
      have hn1 : n < 2 ^ 3 * n ^ 1 := by
        rw [pow_one]
        have := hperf.2
        omega
      exact lt_trans (lt_of_lt_of_le hlt h42) hn1
    exact pow_lift_two_bound hperf.2 (by decide) h3 (by decide)
  · by_cases he2_2 : 2 ≤ e₂
    · have h24 : P₁ ^ 2 * P₂ ^ 4 ≤ n :=
        le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right hP₁_pr.pos (by omega))
          (Nat.pow_le_pow_right hP₂_pr.pos (by omega))) hprod_le
      have h8 : (P₁ * P₂) ^ 8 < 2 ^ 8 * n ^ 3 := by
        have hlt : (P₁ * P₂) ^ 8 < n ^ 3 := by
          have hsq : (P₁ ^ 2 * P₂ ^ 4) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h24 2
          calc
            (P₁ * P₂) ^ 8 = (P₁ ^ 2 * P₂ ^ 4) ^ 2 * P₁ ^ 4 := by ring
            _ < (P₁ ^ 2 * P₂ ^ 4) ^ 2 * n :=
                Nat.mul_lt_mul_of_pos_left hP₁_4
                  (pow_pos (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 4)) 2)
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hsq
            _ = n ^ 3 := by ring
        have hn3 : n ^ 3 ≤ 2 ^ 8 * n ^ 3 := by
          simpa only [one_mul] using Nat.mul_le_mul_right (n ^ 3) (by decide : 1 ≤ 2 ^ 8)
        exact lt_of_lt_of_le hlt hn3
      exact pow_lift_two_bound hperf.2 (by decide) h8 (by decide)
    · have he1_eq1 : e₁ = 1 := by omega
      have he2_eq1 : e₂ = 1 := by omega
      obtain ⟨hn_A, hA_pos, hσ_dvd_A, hq_dvd_A⟩ := coprime_pow_mul_div_t2p hperf P hP₂_m he2_eq1
      set A := n / P₂ ^ 2
      have hP₁_sq_dvd : P₁ ^ 2 ∣ A := by
        have h := hq_dvd_A P₁ hP₁_m hP₂_lt_P₁.ne'
        change P₁ ^ (2 * e₁) ∣ A at h
        rwa [he1_eq1, mul_one] at h
      have hlcm_dvd : Nat.lcm (P₁ ^ 2) (P₂ ^ 2 + P₂ + 1) ∣ A :=
        Nat.lcm_dvd hP₁_sq_dvd hσ_dvd_A
      have hsum_lt_P₁2 : P₂ ^ 2 + P₂ + 1 < P₁ ^ 2 := by
        have h2 : P₂ + 2 ≤ P₁ := by
          have := Nat.odd_iff.mp hP₁_od
          have := Nat.odd_iff.mp hP₂_od
          omega
        have hsq : (P₂ + 2) ^ 2 ≤ P₁ ^ 2 := Nat.pow_le_pow_left h2 2
        have hexp : (P₂ + 2) ^ 2 = P₂ ^ 2 + 4 * P₂ + 4 := by ring
        omega
      have hP₁_sum_le : P₁ * (P₂ ^ 2 + P₂ + 1) ≤ A :=
        le_trans (lcm_bound_of_prime_pow_and_lt_t2p hP₁_pr hsum_lt_P₁2 (by omega))
          (Nat.le_of_dvd hA_pos hlcm_dvd)
      have h14 : P₁ * P₂ ^ 4 < n := by
        calc
          P₁ * P₂ ^ 4 = P₂ ^ 2 * (P₁ * P₂ ^ 2) := by ring
          _ < P₂ ^ 2 * (P₁ * (P₂ ^ 2 + P₂ + 1)) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_left (by omega) hP₁_pr.pos) (pow_pos hP₂_pr.pos 2)
          _ ≤ P₂ ^ 2 * A := Nat.mul_le_mul_left (P₂ ^ 2) hP₁_sum_le
          _ = n := hn_A.symm
      have h16 : (P₁ * P₂) ^ 16 < 2 ^ 16 * n ^ 7 := by
        have hlt : (P₁ * P₂) ^ 16 < n ^ 7 := by
          have ha : (P₁ * P₂ ^ 4) ^ 4 < n ^ 4 := Nat.pow_lt_pow_left h14 (by decide)
          have hb : (P₁ ^ 4) ^ 3 < n ^ 3 := Nat.pow_lt_pow_left hP₁_4 (by decide)
          calc
            (P₁ * P₂) ^ 16 = (P₁ * P₂ ^ 4) ^ 4 * (P₁ ^ 4) ^ 3 := by ring
            _ < n ^ 4 * n ^ 3 := Nat.mul_lt_mul_of_lt_of_lt ha hb
            _ = n ^ 7 := by ring
        have hn7 : n ^ 7 ≤ 2 ^ 16 * n ^ 7 := by
          simpa only [one_mul] using Nat.mul_le_mul_right (n ^ 7) (by decide : 1 ≤ 2 ^ 16)
        exact lt_of_lt_of_le hlt hn7
      exact pow_lift_two_bound hperf.2 (by decide) h16 (by decide)

/-- Case 2: `5 ≤ P.α` and `P.p ∈ {P₁, P₂}`. -/
private theorem top_two_case2_alpha_ge_five_t2p {n P₁ P₂ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₁_pr : P₁.Prime)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₂_pr : P₂.Prime)
    (hP₂_lt_P₁ : P₂ < P₁) (hp_in : P.p = P₁ ∨ P.p = P₂) :
    (P₁ * P₂) ^ 25 < 2 ^ 25 * n ^ 12 := by
  rcases hp_in with hp1 | hp2
  · have hP₂_nep : P₂ ≠ P.p := by omega
    obtain ⟨hP₂_m, _⟩ := non_euler_mem_m_t2p P hP₂_mem hP₂_nep
    have hdvd : P₁ ^ 5 * P₂ ^ 2 ∣ n := by
      have h1 : P₁ ^ 5 ∣ P.p ^ P.α := by rw [hp1]; exact Nat.pow_dvd_pow P₁ hα5
      have h2 : P₂ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₂_m) 2
      conv_rhs => rw [P.hn_eq]
      exact mul_dvd_mul h1 h2
    have hle : P₁ ^ 5 * P₂ ^ 2 ≤ n := Nat.le_of_dvd hperf.2 hdvd
    have h3 : (P₁ * P₂) ^ 3 < 2 ^ 3 * n ^ 1 := by
      have hlt : (P₁ * P₂) ^ 3 < P₁ ^ 5 * P₂ ^ 2 := by
        have hP1_pos : 0 < P₁ ^ 3 * P₂ ^ 2 :=
          Nat.mul_pos (pow_pos hP₁_pr.pos 3) (pow_pos hP₂_pr.pos 2)
        have hP2_lt_P1_sq : P₂ < P₁ ^ 2 := by nlinarith [hP₁_pr.two_le]
        calc
          (P₁ * P₂) ^ 3 = (P₁ ^ 3 * P₂ ^ 2) * P₂ := by ring
          _ < (P₁ ^ 3 * P₂ ^ 2) * P₁ ^ 2 := Nat.mul_lt_mul_of_pos_left hP2_lt_P1_sq hP1_pos
          _ = P₁ ^ 5 * P₂ ^ 2 := by ring
      have hn1 : n < 2 ^ 3 * n ^ 1 := by rw [pow_one]; have := hperf.2; omega
      exact lt_trans (lt_of_lt_of_le hlt hle) hn1
    exact pow_lift_two_bound hperf.2 (by decide) h3 (by decide)
  · have hP₁_nep : P₁ ≠ P.p := by omega
    obtain ⟨hP₁_m, _⟩ := non_euler_mem_m_t2p P hP₁_mem hP₁_nep
    have hP₁_4 : P₁ ^ 4 < n := non_euler_pow_four_lt_t2p hodd hperf P hP₁_mem hP₁_nep
    have hdvd : P₁ ^ 2 * P₂ ^ 5 ∣ n := by
      have h1 : P₂ ^ 5 ∣ P.p ^ P.α := by rw [hp2]; exact Nat.pow_dvd_pow P₂ hα5
      have h2 : P₁ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hP₁_m) 2
      conv_rhs => rw [P.hn_eq]
      rw [mul_comm (P₁ ^ 2)]
      exact mul_dvd_mul h1 h2
    have hle : P₁ ^ 2 * P₂ ^ 5 ≤ n := Nat.le_of_dvd hperf.2 hdvd
    have h20 : (P₁ * P₂) ^ 20 < 2 ^ 20 * n ^ 7 := by
      have hlt : (P₁ * P₂) ^ 20 < n ^ 7 := by
        have ha : (P₁ ^ 4) ^ 3 < n ^ 3 := Nat.pow_lt_pow_left hP₁_4 (by decide)
        have hb : (P₁ ^ 2 * P₂ ^ 5) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hle 4
        calc
          (P₁ * P₂) ^ 20 = (P₁ ^ 4) ^ 3 * (P₁ ^ 2 * P₂ ^ 5) ^ 4 := by ring
          _ < n ^ 3 * (P₁ ^ 2 * P₂ ^ 5) ^ 4 :=
              Nat.mul_lt_mul_of_pos_right ha
                (pow_pos (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 5)) 4)
          _ ≤ n ^ 3 * n ^ 4 := Nat.mul_le_mul_left (n ^ 3) hb
          _ = n ^ 7 := by ring
      have hn7 : n ^ 7 ≤ 2 ^ 20 * n ^ 7 := by
        simpa only [one_mul] using Nat.mul_le_mul_right (n ^ 7) (by decide : 1 ≤ 2 ^ 20)
      exact lt_of_lt_of_le hlt hn7
    exact pow_lift_two_bound hperf.2 (by decide) h20 (by decide)

/-- Case 3: `P.α = 1` and `P.p = P₂`. -/
private theorem top_two_case3_alpha_one_p_eq_P2_t2p {n P₁ P₂ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_mem : P₁ ∈ n.primeFactors) (hP₁_pr : P₁.Prime)
    (hP₂_pr : P₂.Prime) (hP₂_lt_P₁ : P₂ < P₁) (hp2 : P.p = P₂) :
    (P₁ * P₂) ^ 25 < 2 ^ 25 * n ^ 12 := by
  have hP₁_nep : P₁ ≠ P.p := by omega
  obtain ⟨hP₁_m, he1_1⟩ := non_euler_mem_m_t2p P hP₁_mem hP₁_nep
  set e₁ := P.m.factorization P₁
  set h := (P.p + 1) / 2
  have h2h : 2 * h = P.p + 1 := by have := P.hp4; omega
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hm2_hd : P.m ^ 2 = h * P.index := by
    have h1 : 2 * P.m ^ 2 = 2 * (h * P.index) := by
      calc
        2 * P.m ^ 2 = P.index * (P.p + 1) := (p_plus_one_mul_d_eq_two_m_sq_t2p P hα1).symm
        _ = P.index * (2 * h) := by rw [← h2h]
        _ = 2 * (h * P.index) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) h1
  have hcop_P1_h : Nat.Coprime P₁ h := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hle := Nat.le_of_dvd hh_pos hdvd
    omega
  have hP1_dvd_d : P₁ ^ (2 * e₁) ∣ P.index := by
    have h1 : P₁ ^ (2 * e₁) ∣ h * P.index := by
      rw [← hm2_hd, mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m P₁) 2
    exact (hcop_P1_h.pow_left (2 * e₁)).dvd_of_dvd_mul_left h1
  have h2n_eq : 2 * n = P₂ * (P₂ + 1) * P.index := by
    rw [← hp2]
    exact two_mul_n_eq_p_p1_index_t2p P hα1
  have h_from_P1_4_le_d : P₁ ^ 4 ≤ P.index → (P₁ * P₂) ^ 25 < 2 ^ 25 * n ^ 12 := by
    intro hle_d
    have h3 : (P₁ * P₂) ^ 3 < 2 ^ 3 * n ^ 1 := by
      have h1 : P₁ ^ 4 * P₂ ^ 2 < 2 * n := by
        rw [h2n_eq]
        have hpos : 0 < P₂ * P.index := Nat.mul_pos hP₂_pr.pos (index_pos_t2p P)
        calc
          P₁ ^ 4 * P₂ ^ 2 ≤ P.index * P₂ ^ 2 := Nat.mul_le_mul_right (P₂ ^ 2) hle_d
          _ = P₂ * (P₂ * P.index) := by ring
          _ < (P₂ + 1) * (P₂ * P.index) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
          _ = P₂ * (P₂ + 1) * P.index := by ring
      have h2 : (P₁ * P₂) ^ 3 < P₁ ^ 4 * P₂ ^ 2 := by
        calc
          (P₁ * P₂) ^ 3 = (P₁ ^ 3 * P₂ ^ 2) * P₂ := by ring
          _ < (P₁ ^ 3 * P₂ ^ 2) * P₁ :=
              Nat.mul_lt_mul_of_pos_left hP₂_lt_P₁
                (Nat.mul_pos (pow_pos hP₁_pr.pos 3) (pow_pos hP₂_pr.pos 2))
          _ = P₁ ^ 4 * P₂ ^ 2 := by ring
      rw [pow_one]
      omega
    exact pow_lift_two_bound hperf.2 (by decide) h3 (by decide)
  by_cases he1_2 : 2 ≤ e₁
  · exact h_from_P1_4_le_d
      (le_trans (Nat.pow_le_pow_right hP₁_pr.pos (by omega))
        (Nat.le_of_dvd (index_pos_t2p P) hP1_dvd_d))
  · have he1_eq1 : e₁ = 1 := by omega
    by_cases hp_dvd : P.p ∣ P₁ ^ 2 + P₁ + 1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ht3, _, _, _, h2n⟩ :=
        alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₁_m he1_eq1 hp_dvd
      set t := σ 1 ((P.m / P₁) ^ 2) / P₁ ^ 2
      have h41_lt : P₁ ^ 4 * P₂ < n := by
        have hmul : 2 * (P₁ ^ 4 * P₂) < 2 * n := by
          rw [h2n, hp2]
          have h1 : P₁ ^ 4 < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) := by
            have hpos := pow_pos hP₁_pr.pos 2
            calc
              P₁ ^ 4 = P₁ ^ 2 * P₁ ^ 2 := by ring
              _ < P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
          have h2 : 2 * P₂ < t * (P₂ + 1) := by
            have h32 : 3 * P₂ ≤ t * P₂ := Nat.mul_le_mul_right P₂ ht3
            have h3lt : t * P₂ < t * (P₂ + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega)
            omega
          calc
            2 * (P₁ ^ 4 * P₂) = P₁ ^ 4 * (2 * P₂) := by ring
            _ < (P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1)) * (t * (P₂ + 1)) :=
                Nat.mul_lt_mul_of_lt_of_lt h1 h2
            _ = P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) * t * (P₂ + 1) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h5 : (P₁ * P₂) ^ 5 < 2 ^ 5 * n ^ 2 := by
        have hlt : (P₁ * P₂) ^ 5 < n ^ 2 := by
          have hP23_lt : P₂ ^ 3 < P₁ ^ 3 := Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide)
          have hsq : (P₁ ^ 4 * P₂) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left h41_lt (by decide)
          calc
            (P₁ * P₂) ^ 5 = (P₁ ^ 5 * P₂ ^ 2) * P₂ ^ 3 := by ring
            _ < (P₁ ^ 5 * P₂ ^ 2) * P₁ ^ 3 :=
                Nat.mul_lt_mul_of_pos_left hP23_lt
                  (Nat.mul_pos (pow_pos hP₁_pr.pos 5) (pow_pos hP₂_pr.pos 2))
            _ = (P₁ ^ 4 * P₂) ^ 2 := by ring
            _ < n ^ 2 := hsq
        have hn2 : n ^ 2 ≤ 2 ^ 5 * n ^ 2 := by
          simpa only [one_mul] using Nat.mul_le_mul_right (n ^ 2) (by decide : 1 ≤ 2 ^ 5)
        exact lt_of_lt_of_le hlt hn2
      exact pow_lift_two_bound hperf.2 (by decide) h5 (by decide)
    · have hσ_dvd_d : P₁ ^ 2 + P₁ + 1 ∣ P.index := by
        have hm_split : P.m = P₁ * (P.m / P₁) :=
          (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₁_m)).symm
        have hcop_P1_div : Nat.Coprime P₁ (P.m / P₁) := by
          refine hP₁_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
          have h2dvd : P₁ ^ 2 ∣ P.m := by rw [hm_split, sq]; exact mul_dvd_mul_left P₁ hdiv
          have h2le : 2 ≤ P.m.factorization P₁ :=
            (hP₁_pr.pow_dvd_iff_le_factorization (m_pos_t2p P).ne').mp h2dvd
          omega
        have hσ_dvd_σm : P₁ ^ 2 + P₁ + 1 ∣ σ 1 (P.m ^ 2) := by
          have hm2_eq : P.m ^ 2 = P₁ ^ 2 * (P.m / P₁) ^ 2 := by
            conv_lhs => rw [hm_split]
            ring
          rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop_P1_div.pow 2 2),
            sigma_prime_pow_two_eq_t2p hP₁_pr]
          exact dvd_mul_right _ _
        rw [sigma_m_sq_eq_pow_mul_index_t2p P, hα1, pow_one] at hσ_dvd_σm
        exact (P.hp_prime.coprime_iff_not_dvd.mpr hp_dvd).symm.dvd_of_dvd_mul_left hσ_dvd_σm
      have hcop_P1_sum : Nat.Coprime (P₁ ^ 2) (P₁ ^ 2 + P₁ + 1) := by
        refine (hP₁_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).pow_left 2
        have h1 : P₁ ∣ P₁ ^ 2 + P₁ := by rw [sq]; exact dvd_add (dvd_mul_left P₁ P₁) dvd_rfl
        exact hP₁_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hdvd)
      have hP1_sq_dvd : P₁ ^ 2 ∣ P.index := by simpa only [he1_eq1, mul_one] using hP1_dvd_d
      have hprod_dvd : P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) ∣ P.index :=
        hcop_P1_sum.mul_dvd_of_dvd_of_dvd hP1_sq_dvd hσ_dvd_d
      have hle_d : P₁ ^ 4 ≤ P.index := by
        have h1 : P₁ ^ 4 ≤ P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) := by
          calc
            P₁ ^ 4 = P₁ ^ 2 * P₁ ^ 2 := by ring
            _ ≤ P₁ ^ 2 * (P₁ ^ 2 + P₁ + 1) := Nat.mul_le_mul_left (P₁ ^ 2) (by omega)
        exact le_trans h1 (Nat.le_of_dvd (index_pos_t2p P) hprod_dvd)
      exact h_from_P1_4_le_d hle_d

/-- Case 4: `P.α = 1` and `P.p = P₁`. -/
private theorem top_two_case4_alpha_one_p_eq_P1_t2p {n P₁ P₂ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_mem : P₁ ∈ n.primeFactors)
    (hP₂_mem : P₂ ∈ n.primeFactors) (hP₂_pr : P₂.Prime)
    (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hle_P₂ : ∀ r ∈ n.primeFactors, r ≠ P₁ → r ≤ P₂) :
    (P₁ * P₂) ^ 25 < 2 ^ 25 * n ^ 12 := by
  have hP₂_nep : P₂ ≠ P.p := by omega
  obtain ⟨hP₂_m, he2_1⟩ := non_euler_mem_m_t2p P hP₂_mem hP₂_nep
  have hP₁_3 : P₁ ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hP₁_mem
  have hP₂_4 : P₂ ^ 4 < n := non_euler_pow_four_lt_t2p hodd hperf P hP₂_mem hP₂_nep
  set e₂ := P.m.factorization P₂
  -- Subcase 4A: P.p ∣ σ 1 (P₂ ^ (2 * e₂))
  by_cases hp_dvd_P2 : P.p ∣ σ 1 (P₂ ^ (2 * e₂))
  · by_cases he2_2 : 2 ≤ e₂
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp2P2_lt⟩ :=
        alpha_one_euler_gen_tprime_bounds_t2p hodd hperf P hα1 hP₂_m hp_dvd_P2
      have h24 : P₁ ^ 2 * P₂ ^ 4 < 4 * n := by
        rw [← hp1]
        have hle : P₂ ^ 4 ≤ P₂ ^ (2 * e₂) := Nat.pow_le_pow_right hP₂_pr.pos (by omega)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left (P.p ^ 2) hle) hp2P2_lt
      have h12 : 1 * (P₁ * P₂) ^ 12 < 576 * n ^ 5 := by
        have ha : (P₁ ^ 3) ^ 2 < 9 * n ^ 2 := by
          have h := Nat.pow_lt_pow_left hP₁_3 (by decide : 2 ≠ 0)
          have hrhs : (3 * n) ^ 2 = 9 * n ^ 2 := by ring
          rwa [hrhs] at h
        have hb : (P₁ ^ 2 * P₂ ^ 4) ^ 3 < 64 * n ^ 3 := by
          have h := Nat.pow_lt_pow_left h24 (by decide : 3 ≠ 0)
          have hrhs : (4 * n) ^ 3 = 64 * n ^ 3 := by ring
          rwa [hrhs] at h
        calc
          1 * (P₁ * P₂) ^ 12 = (P₁ ^ 3) ^ 2 * (P₁ ^ 2 * P₂ ^ 4) ^ 3 := by ring
          _ < (9 * n ^ 2) * (64 * n ^ 3) := Nat.mul_lt_mul_of_lt_of_lt ha hb
          _ = 576 * n ^ 5 := by ring
      exact pow_lift_two_bound_mul hperf.2 (by decide) h12 (by norm_num) (by decide)
    · have he2_eq1 : e₂ = 1 := by omega
      have hp_dvd_sum : P.p ∣ P₂ ^ 2 + P₂ + 1 := by
        rwa [he2_eq1, mul_one, sigma_prime_pow_two_eq_t2p hP₂_pr] at hp_dvd_P2
      have hbound := (alpha_one_sqfree_gen_bounds hodd hperf P hα1 hP₂_m he2_eq1 hp_dvd_sum
        (by omega)).2.2.1
      rwa [hp1] at hbound
  -- Subcase 4B: ¬ (P.p ∣ σ 1 (P₂ ^ (2 * e₂))), extract Euler generator q < P₂
  · obtain ⟨q, e, _, k, _, hq_m, hq_pr, _, _, _, he_eq, _, _, _, hσq_eq, _, _, _,
      _, _, _, _, _⟩ := alpha_one_euler_gen_decomp hodd hperf P hα1
    have hp_dvd_q : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
      ⟨k, by rw [← he_eq, hσq_eq, mul_comm]⟩
    have hq_ne_P2 : q ≠ P₂ := by
      intro heq
      apply hp_dvd_P2
      dsimp only [e₂]
      rwa [← heq]
    have hq_n : q ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact Finset.mem_insert_of_mem hq_m
    have hq_ne_P1 : q ≠ P₁ := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 ((heq.trans hp1.symm) ▸ hq_m)
    have hq_lt_P2 : q < P₂ := lt_of_le_of_ne (hle_P₂ q hq_n hq_ne_P1) hq_ne_P2
    obtain ⟨_, _, _, hm_eq, hm'_pos, _, h2h, hh_pos, hh_eq, hw_pos, _,
      _, hm'2_wt', ht'_pos, hd_qt', hp3t'_lt, _⟩ :=
      alpha_one_euler_gen_tprime_bounds_t2p hodd hperf P hα1 hq_m hp_dvd_q
    set m' := P.m / q ^ P.m.factorization q
    set h := (P.p + 1) / 2
    set c := h.factorization q
    set w := h / q ^ c
    set t' := m' ^ 2 / w
    -- Helper: P₂ ^ 2 ≤ t' suffices via (P₁ ^ 3 * P₂ ^ 2) ^ 4 * P₂ ^ 4 < 1296 * n ^ 5
    have h_of_P2_sq_le_t' : P₂ ^ 2 ≤ t' → (P₁ * P₂) ^ 25 < 2 ^ 25 * n ^ 12 := by
      intro hle
      have h32 : P₁ ^ 3 * P₂ ^ 2 < 6 * n := by
        rw [← hp1]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left (P.p ^ 3) hle) hp3t'_lt
      have h12 : 1 * (P₁ * P₂) ^ 12 < 1296 * n ^ 5 := by
        have ha : (P₁ ^ 3 * P₂ ^ 2) ^ 4 < 1296 * n ^ 4 := by
          have h' := Nat.pow_lt_pow_left h32 (by decide : 4 ≠ 0)
          have hrhs : (6 * n) ^ 4 = 1296 * n ^ 4 := by ring
          rwa [hrhs] at h'
        calc
          1 * (P₁ * P₂) ^ 12 = (P₁ ^ 3 * P₂ ^ 2) ^ 4 * P₂ ^ 4 := by ring
          _ < (1296 * n ^ 4) * n := Nat.mul_lt_mul_of_lt_of_lt ha hP₂_4
          _ = 1296 * n ^ 5 := by ring
      exact pow_lift_two_bound_mul hperf.2 (by decide) h12 (by norm_num) (by decide)
    -- Compare valuations of P₂ in m' ^ 2 = w * t' and h = q ^ c * w
    set a := h.factorization P₂
    have hq_fact_P2 : q.factorization P₂ = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hdvd
      exact hq_ne_P2 ((Nat.prime_dvd_prime_iff_eq hP₂_pr hq_pr).mp hdvd).symm
    have hm'_fact_P2 : m'.factorization P₂ = e₂ := by
      have h1 : P.m.factorization P₂ = (q ^ P.m.factorization q * m').factorization P₂ := by
        rw [← hm_eq]
      rw [Nat.factorization_mul (pow_ne_zero _ hq_pr.ne_zero) hm'_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, hq_fact_P2, smul_zero, zero_add] at h1
      exact h1.symm
    have hw_fact_P2 : w.factorization P₂ = a := by
      have h1 : h.factorization P₂ = (q ^ c * w).factorization P₂ := by rw [← hh_eq]
      rw [Nat.factorization_mul (pow_ne_zero c hq_pr.ne_zero) hw_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, hq_fact_P2, smul_zero, zero_add] at h1
      exact h1.symm
    have hval_bal : a + t'.factorization P₂ = 2 * e₂ := by
      have h1 : (m' ^ 2).factorization P₂ = (w * t').factorization P₂ := by rw [hm'2_wt']
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hm'_fact_P2,
        Nat.factorization_mul hw_pos.ne' ht'_pos.ne', add_apply, hw_fact_P2] at h1
      exact h1.symm
    -- If 3 ≤ a: 2 * P₂ ^ 3 ≤ P₁ + 1 ⇒ 5 * P₂ ^ 3 ≤ 3 * P₁ ⇒ 5 ^ 3 * (P₁ * P₂) ^ 9 < 3 ^ 7 * n ^ 4
    by_cases ha3 : 3 ≤ a
    · have hP2_3_dvd_h : P₂ ^ 3 ∣ h :=
        dvd_trans (Nat.pow_dvd_pow P₂ ha3) (Nat.ordProj_dvd h P₂)
      have h2P2_3_le : 2 * P₂ ^ 3 ≤ P₁ + 1 := by
        have hle := Nat.le_of_dvd hh_pos hP2_3_dvd_h
        omega
      have hP1_5 : 5 ≤ P₁ := by
        have := P.hp_prime.two_le
        have := P.hp4
        omega
      have h53 : 5 * P₂ ^ 3 ≤ 3 * P₁ := by
        have h1 : 5 * (2 * P₂ ^ 3) ≤ 5 * (P₁ + 1) := Nat.mul_le_mul_left 5 h2P2_3_le
        have h2 : 5 * (P₁ + 1) ≤ 6 * P₁ := by omega
        omega
      have h9 : 5 ^ 3 * (P₁ * P₂) ^ 9 < 3 ^ 7 * n ^ 4 := by
        have hc3 : 5 ^ 3 * P₂ ^ 9 ≤ 3 ^ 3 * P₁ ^ 3 := by
          have h' := Nat.pow_le_pow_left h53 3
          have hlhs : (5 * P₂ ^ 3) ^ 3 = 5 ^ 3 * P₂ ^ 9 := by ring
          have hrhs : (3 * P₁) ^ 3 = 3 ^ 3 * P₁ ^ 3 := by ring
          rwa [hlhs, hrhs] at h'
        have hp12 : P₁ ^ 12 < 3 ^ 4 * n ^ 4 := by
          have h' := Nat.pow_lt_pow_left hP₁_3 (by decide : 4 ≠ 0)
          have hlhs : (P₁ ^ 3) ^ 4 = P₁ ^ 12 := by ring
          have hrhs : (3 * n) ^ 4 = 3 ^ 4 * n ^ 4 := by ring
          rwa [hlhs, hrhs] at h'
        calc
          5 ^ 3 * (P₁ * P₂) ^ 9 = (5 ^ 3 * P₂ ^ 9) * P₁ ^ 9 := by ring
          _ ≤ (3 ^ 3 * P₁ ^ 3) * P₁ ^ 9 := Nat.mul_le_mul_right (P₁ ^ 9) hc3
          _ = 3 ^ 3 * P₁ ^ 12 := by ring
          _ < 3 ^ 3 * (3 ^ 4 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hp12 (by decide)
          _ = 3 ^ 7 * n ^ 4 := by ring
      exact pow_lift_two_bound_mul hperf.2 (by decide) h9 (by norm_num) (by decide)
    -- Now a ≤ 2
    · by_cases he2_2 : 2 ≤ e₂
      · have h2_le_t' : 2 ≤ t'.factorization P₂ := by omega
        have hP2_sq_dvd : P₂ ^ 2 ∣ t' :=
          (hP₂_pr.pow_dvd_iff_le_factorization ht'_pos.ne').mpr h2_le_t'
        exact h_of_P2_sq_le_t' (Nat.le_of_dvd ht'_pos hP2_sq_dvd)
      · have he2_eq1 : e₂ = 1 := by omega
        have hσ_P2_dvd_d : P₂ ^ 2 + P₂ + 1 ∣ P.index := by
          have hm_split : P.m = P₂ * (P.m / P₂) :=
            (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₂_m)).symm
          have hcop_P2_div : Nat.Coprime P₂ (P.m / P₂) := by
            refine hP₂_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
            have h2dvd : P₂ ^ 2 ∣ P.m := by rw [hm_split, sq]; exact mul_dvd_mul_left P₂ hdiv
            have h2le : 2 ≤ P.m.factorization P₂ :=
              (hP₂_pr.pow_dvd_iff_le_factorization (m_pos_t2p P).ne').mp h2dvd
            omega
          have hσ_dvd_σm : P₂ ^ 2 + P₂ + 1 ∣ σ 1 (P.m ^ 2) := by
            have hm2_eq : P.m ^ 2 = P₂ ^ 2 * (P.m / P₂) ^ 2 := by
              conv_lhs => rw [hm_split]
              ring
            rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop_P2_div.pow 2 2),
              sigma_prime_pow_two_eq_t2p hP₂_pr]
            exact dvd_mul_right _ _
          rw [sigma_m_sq_eq_pow_mul_index_t2p P, hα1, pow_one] at hσ_dvd_σm
          have hp_ndvd_sum : ¬ (P.p ∣ P₂ ^ 2 + P₂ + 1) := by
            intro hdvd
            apply hp_dvd_P2
            rwa [he2_eq1, mul_one, sigma_prime_pow_two_eq_t2p hP₂_pr]
          exact (P.hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_sum).symm.dvd_of_dvd_mul_left hσ_dvd_σm
        have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases ha_cases with ha0 | ha1 | ha2
        · have h2_le_t' : 2 ≤ t'.factorization P₂ := by omega
          have hP2_sq_dvd : P₂ ^ 2 ∣ t' :=
            (hP₂_pr.pow_dvd_iff_le_factorization ht'_pos.ne').mpr h2_le_t'
          exact h_of_P2_sq_le_t' (Nat.le_of_dvd ht'_pos hP2_sq_dvd)
        · have h1_le_t' : 1 ≤ t'.factorization P₂ := by omega
          have hP2_dvd_t' : P₂ ∣ t' :=
            (hP₂_pr.dvd_iff_one_le_factorization ht'_pos.ne').mpr h1_le_t'
          have h31 : P₁ ^ 3 * P₂ < 6 * n := by
            rw [← hp1]
            exact lt_of_le_of_lt (Nat.mul_le_mul_left (P.p ^ 3) (Nat.le_of_dvd ht'_pos hP2_dvd_t'))
              hp3t'_lt
          have hP2_dvd_d : P₂ ∣ P.index := by
            rw [hd_qt']
            exact dvd_mul_of_dvd_right hP2_dvd_t' _
          have hcop_P2_sum : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := by
            refine hP₂_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
            have h1 : P₂ ∣ P₂ ^ 2 + P₂ := by rw [sq]; exact dvd_add (dvd_mul_left P₂ P₂) dvd_rfl
            exact hP₂_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hdvd)
          have hP2_3_lt_d : P₂ ^ 3 < P.index := by
            have hdvd := hcop_P2_sum.mul_dvd_of_dvd_of_dvd hP2_dvd_d hσ_P2_dvd_d
            have hlt : P₂ ^ 3 < P₂ * (P₂ ^ 2 + P₂ + 1) := by
              calc
                P₂ ^ 3 = P₂ * P₂ ^ 2 := by ring
                _ < P₂ * (P₂ ^ 2 + P₂ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hP₂_pr.pos
            exact lt_of_lt_of_le hlt (Nat.le_of_dvd (index_pos_t2p P) hdvd)
          have h23 : P₁ ^ 2 * P₂ ^ 3 < 2 * n := by
            rw [two_mul_n_eq_p_p1_index_t2p P hα1, hp1]
            have hpos1 : 0 < P₁ * P₂ ^ 3 := Nat.mul_pos (by omega) (pow_pos hP₂_pr.pos 3)
            have hpos2 : 0 < P₁ * (P₁ + 1) := Nat.mul_pos (by omega) (by omega)
            calc
              P₁ ^ 2 * P₂ ^ 3 = P₁ * (P₁ * P₂ ^ 3) := by ring
              _ < (P₁ + 1) * (P₁ * P₂ ^ 3) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos1
              _ = P₁ * (P₁ + 1) * P₂ ^ 3 := by ring
              _ < P₁ * (P₁ + 1) * P.index := Nat.mul_lt_mul_of_pos_left hP2_3_lt_d hpos2
          have h7 : 1 * (P₁ * P₂) ^ 7 < 24 * n ^ 3 := by
            have hb : (P₁ ^ 2 * P₂ ^ 3) ^ 2 < 4 * n ^ 2 := by
              have h' := Nat.pow_lt_pow_left h23 (by decide : 2 ≠ 0)
              have hrhs : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
              rwa [hrhs] at h'
            calc
              1 * (P₁ * P₂) ^ 7 = (P₁ ^ 3 * P₂) * (P₁ ^ 2 * P₂ ^ 3) ^ 2 := by ring
              _ < (6 * n) * (4 * n ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h31 hb
              _ = 24 * n ^ 3 := by ring
          exact pow_lift_two_bound_mul hperf.2 (by decide) h7 (by norm_num) (by decide)
        · have hP2_sq_dvd_h : P₂ ^ 2 ∣ h :=
            (hP₂_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
          by_cases hq_dvd_P2 : q ∣ P₂ ^ 2 + P₂ + 1
          · have hsub := (subcase_4b_bounds hodd hperf P hα1 hq_m hP₂_m hq_lt_P2 hp_dvd_q
              he2_eq1 hP2_sq_dvd_h hq_dvd_P2).2.2.2.1
            rwa [hp1] at hsub
          · have hcop_q_sum : Nat.Coprime (q ^ (2 * P.m.factorization q - c)) (P₂ ^ 2 + P₂ + 1) :=
              (hq_pr.coprime_iff_not_dvd.mpr hq_dvd_P2).pow_left _
            have hsum_dvd_t' : P₂ ^ 2 + P₂ + 1 ∣ t' := by
              rw [hd_qt'] at hσ_P2_dvd_d
              exact hcop_q_sum.symm.dvd_of_dvd_mul_left hσ_P2_dvd_d
            have hP2_sq_le : P₂ ^ 2 ≤ t' :=
              le_trans (by omega : P₂ ^ 2 ≤ P₂ ^ 2 + P₂ + 1) (Nat.le_of_dvd ht'_pos hsum_dvd_t')
            exact h_of_P2_sq_le_t' hP2_sq_le

/-! ### Block 2 — Main Theorems on `P₁(n) * P₂(n)` and `P₁(n)` -/

/-- **[Main Theorem 1 — Unconditional bound on `P₁(n) * P₂(n)` to exponent `12 / 25`]**:
For every odd perfect number `n`, the product of its two largest prime factors satisfies
`(P₁(n) * P₂(n)) ^ 25 < 2 ^ 25 * n ^ 12`. -/
theorem odd_perfect_top_two_primes_prod_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2) ^ 25 < 2 ^ 25 * n ^ 12 := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  obtain ⟨hP₁_mem, hP₁_pr, hP₁_od, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_pr, hP₂_od, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hle_P₂ : ∀ r ∈ n.primeFactors, r ≠ P₁ → r ≤ P₂ :=
    (primeFactors_le_top_two_t2p (by omega)).2
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  by_cases hP₁_eq : P₁ = P.p
  · have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with hα1 | hα5
    · exact top_two_case4_alpha_one_p_eq_P1_t2p hodd hperf P hα1 hP₁_mem hP₂_mem hP₂_pr
        hP₂_lt_P₁ hP₁_eq.symm hle_P₂
    · exact top_two_case2_alpha_ge_five_t2p hodd hperf P hα5 hP₁_mem hP₁_pr hP₂_mem hP₂_pr
        hP₂_lt_P₁ (Or.inl hP₁_eq.symm)
  · by_cases hP₂_eq : P₂ = P.p
    · have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
      rcases hα_cases with hα1 | hα5
      · exact top_two_case3_alpha_one_p_eq_P2_t2p hodd hperf P hα1 hP₁_mem hP₁_pr hP₂_pr
          hP₂_lt_P₁ hP₂_eq.symm
      · exact top_two_case2_alpha_ge_five_t2p hodd hperf P hα5 hP₁_mem hP₁_pr hP₂_mem hP₂_pr
          hP₂_lt_P₁ (Or.inr hP₂_eq.symm)
    · exact top_two_case1_both_non_euler_t2p hodd hperf P hP₁_mem hP₁_pr hP₁_od
        hP₂_mem hP₂_pr hP₂_od hP₂_lt_P₁ hP₁_eq hP₂_eq

/-- **[Corollary 2 — Exponent `15 / 31` bound on `P₁(n) * P₂(n)`]**:
Immediate exponent-lifting corollary `(P₁(n) * P₂(n)) ^ 31 < 2 ^ 31 * n ^ 15`. -/
theorem odd_perfect_top_two_primes_prod_lt_15_31 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2) ^ 31 < 2 ^ 31 * n ^ 15 :=
  pow_lift_two_bound hperf.2 (by decide) (odd_perfect_top_two_primes_prod_lt n hodd hperf)
    (by decide)

/-- **[Main Theorem 3a — Largest prime factor under a squarefree Euler generator (`α = 1`)]**:
If `P.α = 1` and `q ∈ P.m.primeFactors` satisfies `P.m.factorization q = 1` and
`P.p ∣ q ^ 2 + q + 1`, then `P₁(n) ^ 25 < 2 ^ 25 * n ^ 8` (exponent `8 / 25 < 1 / 3`). -/
theorem odd_perfect_alpha_one_sqfree_gen_largest_prime_lt (n : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q : ℕ} (hq : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd : P.p ∣ q ^ 2 + q + 1) :
    nthLargestPrimeFactor n 1 ^ 25 < 2 ^ 25 * n ^ 8 := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  obtain ⟨hP₁_mem, _, _, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  have hle_P₁ : ∀ r ∈ n.primeFactors, r ≤ P₁ := (primeFactors_le_top_two_t2p (by omega)).1
  by_cases hP₁_eq : P₁ = P.p
  · have hq_n : q ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact Finset.mem_insert_of_mem hq
    have hq_nep : q ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq)
    have hqp : q < P.p := lt_of_le_of_ne (hP₁_eq ▸ hle_P₁ q hq_n) hq_nep
    have hbound :=
      (alpha_one_sqfree_gen_bounds hodd hperf P hα1 hq he1 hp_dvd hqp).2.2.2.2
    rwa [← hP₁_eq] at hbound
  · have hP₁_4 : P₁ ^ 4 < 2 ^ 4 * n ^ 1 := by
      have h4 : P₁ ^ 4 < n := non_euler_pow_four_lt_t2p hodd hperf P hP₁_mem hP₁_eq
      rw [pow_one]
      have := hperf.2
      omega
    exact pow_lift_two_bound hperf.2 (by decide) hP₁_4 (by decide)

/-- **[Main Theorem 3b — Pure Mathlib-only signature (no `OddPerfectParams`)]**:
If an odd perfect number satisfies `n = p * m ^ 2` with `p` prime, `Nat.Coprime p m`,
`q ∈ m.primeFactors`, `m.factorization q = 1`, and `p ∣ q ^ 2 + q + 1`, then
`P₁(n) ^ 25 < 2 ^ 25 * n ^ 8`. -/
theorem odd_perfect_sqfree_gen_largest_prime_lt (n p m q : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (hp : p.Prime) (hcop : Nat.Coprime p m)
    (hn_eq : n = p * m ^ 2) (hq : q ∈ m.primeFactors) (he1 : m.factorization q = 1)
    (hp_dvd : p ∣ q ^ 2 + q + 1) :
    nthLargestPrimeFactor n 1 ^ 25 < 2 ^ 25 * n ^ 8 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide), mul_zero] at hn_eq
    exact hperf.2.ne' hn_eq
  have hPm0 : P.m ≠ 0 := (m_pos_t2p P).ne'
  have hfact_p : n.factorization p = 1 := by
    have hm_p : m.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop)
    rw [hn_eq, Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hm0), add_apply,
      hp.factorization_self, Nat.factorization_pow, smul_apply, hm_p, smul_zero, add_zero]
  have hp_eq : p = P.p := by
    by_contra hne
    have hPp_p : P.p.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp P.hp_prime).mp hdvd)
    have heven : n.factorization p = 2 * P.m.factorization p := by
      conv_lhs => rw [P.hn_eq]
      rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hPm0),
        add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
        hPp_p, smul_zero, zero_add, smul_eq_mul]
    omega
  have hα1 : P.α = 1 := by
    have hPm_p : P.m.factorization P.p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop)
    have hfact_Pp : n.factorization P.p = P.α := by
      conv_lhs => arg 1; rw [P.hn_eq]
      rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hPm0),
        add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
        P.hp_prime.factorization_self, smul_eq_mul, mul_one, hPm_p, smul_zero, add_zero]
    rw [← hp_eq] at hfact_Pp
    omega
  have hm_eq : m = P.m := by
    have hsq : P.p * m ^ 2 = P.p * P.m ^ 2 := by
      calc
        P.p * m ^ 2 = p * m ^ 2 := by rw [hp_eq]
        _ = n := hn_eq.symm
        _ = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ = P.p * P.m ^ 2 := by rw [hα1, pow_one]
    have hsq' : m ^ 2 = P.m ^ 2 := Nat.mul_left_cancel P.hp_prime.pos hsq
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq'
  subst hp_eq
  rw [hm_eq] at hq he1
  exact odd_perfect_alpha_one_sqfree_gen_largest_prime_lt n hodd hperf P hα1 hq he1 hp_dvd

/-! ### Block 3 — Anti-spoof filter on Descartes' spoof -/

/-- **[Block 3 — Theorem 4 (Anti-spoof verification on Descartes' spoof)]**:
Descartes' spoof `198585576189 = 3² · 7² · 11² · 13² · 22021` violates `p ^ 25 < 2 ^ 25 * n ^ 8`
at the composite pseudo-Euler factor `22021 = 61 * 19²` (which divides none of `q² + q + 1` for
`q ∈ {3, 7, 11, 13}`), confirming that primality of `p` and divisibility of `q² + q + 1` are
essential in `odd_perfect_sqfree_gen_largest_prime_lt`. -/
theorem descartesSpoof_top_two_primes_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    2 ^ 25 * (spoofValue descartesSpoof).natAbs ^ 8 < 22021 ^ 25 ∧
    ∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ (q ^ 2 + q + 1)) := by
  have hspoof : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold spoofValue descartesSpoof
    norm_num
  have hnp : ¬ Nat.Prime 22021 := by
    intro hp
    have h := hp.eq_one_or_self_of_dvd 61 ⟨361, by norm_num⟩
    omega
  have hlt : 2 ^ 25 * (spoofValue descartesSpoof).natAbs ^ 8 < 22021 ^ 25 := by
    rw [hspoof]
    norm_num
  have hndvd : ∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ (q ^ 2 + q + 1)) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  exact ⟨hspoof, hnp, hlt, hndvd⟩

end Strategy.Proofs
