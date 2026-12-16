module

public import Assumptions.Proofs.Euler
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preuve du théorème d'Acquaah–Konyagin (2012) : `P₁(N) ^ 3 < 3 * N`

Démontre `Assumptions.AcquaahKonyaginUpperBoundStmt` sans `sorry` ni `axiom` custom à partir
uniquement de la forme d'Euler (`Assumptions.Proofs.euler_odd_perfect`), et décharge
automatiquement la typeclass `Assumptions.AssumeAcquaahKonyaginUpperBound`.

En fait, on établit le résultat strictement plus fort que **tout** facteur premier `r ∣ n`
d'un nombre parfait impair `n = p ^ α * m ^ 2` vérifie `r ^ 3 < 3 * n` :
- Étape 1 (`nthLargestPrimeFactor_one_mem_primeFactors`) : `P₁(n) ∈ n.primeFactors` ;
- Étape 2 (`non_euler_prime_pow_four_lt`) : pour tout premier non-Euler `r ≠ p`, `r ^ 4 < n` ;
- Étape 3 (`euler_prime_cube_lt_of_alpha_ge_five`) : si `5 ≤ α`, `p ^ 5 ≤ n` donc `p ^ 3 < 3 * n` ;
- Étape 4 (`sub_one_mul_k_lower_bound`) : lemmes arithmétiques purs sur `σ(q ^ k)` et sur la
  congruence `q ^ c ∣ (q - 1) * k - 1` ;
- Étape 5 (`alpha_one_euler_prime_sq_lt_three_mul_m_sq`) : pour `α = 1` (`n = p * m ^ 2`),
  `p ^ 2 < 3 * m ^ 2` (exploitant de façon essentielle la primalité de `p`) ;
- Étape 6 (`prime_factor_cube_lt_three_mul` & `acquaah_konyagin_upper_bound`) : synthèse et
  `instance : AssumeAcquaahKonyaginUpperBound`.

Cf. `litterature/2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md`.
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

/-- **[Étape 1]** Si `n` possède au moins un facteur premier, alors son plus grand facteur premier
`P₁(n) = nthLargestPrimeFactor n 1` appartient à `n.primeFactors`. -/
theorem nthLargestPrimeFactor_one_mem_primeFactors {n : ℕ} (hne : n.primeFactors.Nonempty) :
    nthLargestPrimeFactor n 1 ∈ n.primeFactors := by
  unfold nthLargestPrimeFactor
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
  cases hL : n.primeFactors.sort (· ≥ ·) with
  | nil =>
    have hlen := Finset.length_sort (s := n.primeFactors) (r := (· ≥ ·))
    rw [hL, List.length_nil] at hlen
    exact absurd hlen.symm hne.card_pos.ne'
  | cons a rest =>
    have ha_mem : a ∈ n.primeFactors.sort (· ≥ ·) := by rw [hL]; simp
    simpa using (Finset.mem_sort (s := n.primeFactors) (r := (· ≥ ·))).mp ha_mem

/-- **[Étape 4a]** Identité géométrique exacte sur `ℕ` : `1 + (q - 1) * σ 1 (q ^ k) = q ^ (k + 1)`
pour tout premier `q` et tout exposant `k`. -/
theorem sigma_one_prime_pow_geom_eq {q : ℕ} (hq : q.Prime) (k : ℕ) :
    1 + (q - 1) * σ 1 (q ^ k) = q ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [zero_add, pow_zero, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      mul_one]
    have := hq.one_lt
    omega
  | succ k ih =>
    rw [sigma_one_prime_pow_succ hq k, mul_add, mul_one]
    have hq1 : 1 + (q - 1) = q := by have := hq.one_lt; omega
    calc
      1 + ((q - 1) * (q * σ 1 (q ^ k)) + (q - 1))
        = (1 + (q - 1)) + q * ((q - 1) * σ 1 (q ^ k)) := by ring
      _ = q + q * ((q - 1) * σ 1 (q ^ k)) := by rw [hq1]
      _ = q * (1 + (q - 1) * σ 1 (q ^ k)) := by ring
      _ = q * q ^ (k + 1) := by rw [ih]
      _ = q ^ (k + 1 + 1) := (pow_succ' q (k + 1)).symm

/-- **[Étape 4b]** Tout nombre premier `q` est premier avec `σ 1 (q ^ k)`. -/
theorem prime_coprime_sigma_one_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) :
    Nat.Coprime q (σ 1 (q ^ k)) := by
  rw [hq.coprime_iff_not_dvd]
  intro hdvd
  have h1 := sigma_one_prime_pow_geom_eq hq k
  have hq_pow : q ∣ q ^ (k + 1) := dvd_pow_self q (Nat.succ_ne_zero k)
  have hq_mul : q ∣ (q - 1) * σ 1 (q ^ k) := dvd_mul_of_dvd_right hdvd (q - 1)
  have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp (h1.symm ▸ hq_pow)
  exact hq.not_dvd_one hq_one

private theorem prime_dvd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, mem_insert_self a s, h⟩
    · obtain ⟨x, hx, hpx⟩ := ih h
      exact ⟨x, mem_insert_of_mem hx, hpx⟩

private theorem odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

/-- **[Étape 2]** Pour tout facteur premier non-Euler `r ≠ p` d'un nombre parfait impair
`n = p ^ α * m ^ 2`, on a la majoration forte `r ^ 4 < n`. -/
theorem non_euler_prime_pow_four_lt {n p α m r : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hα4 : α % 4 = 1)
    (hn_eq : n = p ^ α * m ^ 2) (hr : r ∈ n.primeFactors) (hrp : r ≠ p) :
    r ^ 4 < n := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr
  have hr_odd : Odd r := odd_of_dvd_odd hodd hr_dvd
  have hm0 : m ≠ 0 := by
    intro hm
    rw [hm, zero_pow (by decide), mul_zero] at hn_eq
    exact hn0 hn_eq
  have hr_dvd_m : r ∣ m := by
    rw [hn_eq] at hr_dvd
    rcases hr_prime.dvd_mul.mp hr_dvd with h | h
    · exfalso
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp (hr_prime.dvd_of_dvd_pow h))
    · exact hr_prime.dvd_of_dvd_pow h
  let e : ℕ := m.factorization r
  have he_pos : 1 ≤ e := (hr_prime.dvd_iff_one_le_factorization hm0).mp hr_dvd_m
  have hn_fact : n.factorization r = 2 * e := by
    rw [hn_eq, Nat.factorization_mul (pow_ne_zero α hp.ne_zero) (pow_ne_zero 2 hm0)]
    simp only [FunLike.coe_add, Pi.add_apply, Nat.factorization_pow, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have hpr : p.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hrp ((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp h)
    rw [hpr, mul_zero, zero_add]
  by_cases he2 : 2 ≤ e
  · have hr4_dvd : r ^ 4 ∣ n := by
      have h1 : r ^ 4 ∣ r ^ (2 * e) := Nat.pow_dvd_pow r (by omega)
      have h2 : r ^ (2 * e) ∣ n := by
        rw [← hn_fact]
        exact Nat.ordProj_dvd n r
      exact dvd_trans h1 h2
    have hp_dvd : p ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) (m ^ 2)
    have hcop_pr4 : Nat.Coprime p (r ^ 4) :=
      ((Nat.coprime_primes hp hr_prime).mpr hrp.symm).pow_right 4
    have hpr4_le : p * r ^ 4 ≤ n :=
      Nat.le_of_dvd hpos (hcop_pr4.mul_dvd_of_dvd_of_dvd hp_dvd hr4_dvd)
    have hp_ge5 : 5 ≤ p := by have := hp.two_le; omega
    have hr4_pos : 0 < r ^ 4 := pow_pos hr_prime.pos 4
    nlinarith
  · have he1 : e = 1 := by omega
    have hnr2 : n.factorization r = 2 := by omega
    have hr2_dvd : r ^ 2 ∣ n := by
      rw [← hnr2]
      exact Nat.ordProj_dvd n r
    let A : ℕ := n / r ^ 2
    have hn_A : n = r ^ 2 * A := (Nat.mul_div_cancel' hr2_dvd).symm
    have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with hA0 | hApos
      · rw [hA0, mul_zero] at hn_A
        exact absurd hn_A hn0
      · exact hApos
    have hr_ndvd_A : ¬ (r ∣ A) := by
      intro hdiv
      have hr3 : r ^ 3 ∣ n := by
        rw [hn_A, show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
        exact mul_dvd_mul_left (r ^ 2) hdiv
      have hle3 : 3 ≤ n.factorization r := (hr_prime.pow_dvd_iff_le_factorization hn0).mp hr3
      omega
    have hcop_r2_A : Nat.Coprime (r ^ 2) A :=
      (hr_prime.coprime_iff_not_dvd.mpr hr_ndvd_A).pow_left 2
    have hsigma_n : σ 1 n = 2 * n := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
    have hσ_split : σ 1 (r ^ 2) * σ 1 A = (2 * r ^ 2) * A := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_r2_A, ← hn_A, hsigma_n, hn_A]
      ring
    have hσ_dvd : σ 1 (r ^ 2) ∣ (2 * r ^ 2) * A := ⟨σ 1 A, hσ_split.symm⟩
    have hσ_odd : Odd (σ 1 (r ^ 2)) := by
      have hne_ev : ¬ Even (σ 1 (r ^ 2)) := by
        rw [even_sigma_one_prime_pow_iff hr_prime hr_odd]
        decide
      exact Nat.not_even_iff_odd.mp hne_ev
    have hcop_2r2 : Nat.Coprime (σ 1 (r ^ 2)) (2 * r ^ 2) :=
      hσ_odd.coprime_two_right.mul_right
        ((prime_coprime_sigma_one_prime_pow hr_prime 2).symm.pow_right 2)
    have hσ_dvd_A : σ 1 (r ^ 2) ∣ A := hcop_2r2.dvd_of_dvd_mul_left hσ_dvd
    have hσ_eq : σ 1 (r ^ 2) = 1 + r + r ^ 2 := by
      rw [sigma_one_prime_pow hr_prime]
      simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
    have hle_A : 1 + r + r ^ 2 ≤ A := by
      rw [← hσ_eq]
      exact Nat.le_of_dvd hA_pos hσ_dvd_A
    have hr2_pos : 0 < r ^ 2 := pow_pos hr_prime.pos 2
    have hmul : r ^ 2 * (1 + r + r ^ 2) ≤ n := by
      rw [hn_A]
      exact Nat.mul_le_mul_left (r ^ 2) hle_A
    nlinarith

/-- **[Étape 3]** Si l'exposant d'Euler satisfait `5 ≤ α`, alors `p ^ 3 < 3 * n`
(en fait `p ^ 5 ≤ n`). -/
theorem euler_prime_cube_lt_of_alpha_ge_five {n p α m : ℕ}
    (hperf : Nat.Perfect n) (hp : p.Prime) (hα5 : 5 ≤ α) (hn_eq : n = p ^ α * m ^ 2) :
    p ^ 3 < 3 * n := by
  have hpos : 0 < n := hperf.2
  have hp5_dvd : p ^ 5 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hα5) (m ^ 2)
  have hp5_le : p ^ 5 ≤ n := Nat.le_of_dvd hpos hp5_dvd
  have hp2 : 2 ≤ p := hp.two_le
  have hp3_pos : 0 < p ^ 3 := pow_pos hp.pos 3
  have hp3_lt_p5 : p ^ 3 < p ^ 5 := by
    have hpow : p ^ 5 = p ^ 3 * p ^ 2 := by ring
    have hp2_sq : 4 ≤ p ^ 2 := by nlinarith
    nlinarith
  omega

/-- **[Étape 4c]** Lemme clé de minoration sur la congruence `q ^ c ∣ (q - 1) * k - 1` :
pour `3 ≤ q`, `1 ≤ c` et `1 ≤ k`, on a `(q - 2) * q ^ c + 1 ≤ (q - 1) * k` et
`2 * q * q ^ c ≤ 3 * (q - 1) * k ^ 2`. -/
theorem sub_one_mul_k_lower_bound {q c k : ℕ} (hq : 3 ≤ q) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hdvd : q ^ c ∣ (q - 1) * k - 1) :
    (q - 2) * q ^ c + 1 ≤ (q - 1) * k ∧ 2 * q * q ^ c ≤ 3 * (q - 1) * k ^ 2 := by
  have hq1_lt : 1 < q := by omega
  have h2_le : 2 ≤ (q - 1) * k := by
    have hq_sub : 2 ≤ q - 1 := by omega
    nlinarith
  have hqc_pos : 1 ≤ q ^ c := Nat.one_le_pow c q (by omega)
  obtain ⟨t, ht⟩ := hdvd
  have ht_pos : 1 ≤ t := by
    rcases t with _ | t
    · simp only [mul_zero] at ht
      omega
    · omega
  have heq_k : (q - 1) * k = q ^ c * t + 1 := by omega
  have hsub_dvd : q - 1 ∣ q ^ c - 1 := by
    simpa using (Nat.pow_sub_one_dvd_pow_sub_one_iff hq1_lt (b := 1) (c := c)).mpr (one_dvd c)
  have hsplit : (q - 1) * k = (q ^ c - 1) * t + (t + 1) := by
    have hqc : q ^ c = (q ^ c - 1) + 1 := (Nat.sub_add_cancel hqc_pos).symm
    rw [heq_k]
    conv_lhs => rw [hqc]
    ring
  have hdiv_t1 : q - 1 ∣ t + 1 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left hsub_dvd t)).mp (hsplit ▸ dvd_mul_right (q - 1) k)
  have hq_le_t1 : q - 1 ≤ t + 1 := Nat.le_of_dvd (Nat.succ_pos t) hdiv_t1
  have hbound1 : (q - 2) * q ^ c + 1 ≤ (q - 1) * k := by
    have : q - 2 ≤ t := by omega
    rw [heq_k]
    nlinarith
  have hq_le_qc : q ≤ q ^ c := by
    calc
      q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ c := Nat.pow_le_pow_right (by omega) hc
  have hpoly : 2 * q * (q - 1) * q ^ c ≤ 3 * ((q - 2) * q ^ c + 1) ^ 2 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hq
    have h1 : 3 + a - 1 = a + 2 := by omega
    have h2 : 3 + a - 2 = a + 1 := by omega
    rw [h1, h2]
    rcases a with _ | b
    · nlinarith
    · have hX : b + 4 ≤ (3 + (b + 1)) ^ c := by omega
      have hsq : (b + 4) * (3 + (b + 1)) ^ c ≤ ((3 + (b + 1)) ^ c) ^ 2 := by nlinarith
      have hcoef : 2 * (b + 4) * (b + 3) ≤ 3 * (b + 2) ^ 2 * (b + 4) := by nlinarith
      nlinarith
  have hsq_le : 3 * ((q - 2) * q ^ c + 1) ^ 2 ≤ 3 * ((q - 1) * k) ^ 2 :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hbound1 2)
  have hmul : (q - 1) * (2 * q * q ^ c) ≤ (q - 1) * (3 * (q - 1) * k ^ 2) := by
    calc
      (q - 1) * (2 * q * q ^ c) = 2 * q * (q - 1) * q ^ c := by ring
      _ ≤ 3 * ((q - 2) * q ^ c + 1) ^ 2 := hpoly
      _ ≤ 3 * ((q - 1) * k) ^ 2 := hsq_le
      _ = (q - 1) * (3 * (q - 1) * k ^ 2) := by ring
  exact ⟨hbound1, Nat.le_of_mul_le_mul_left hmul (by omega)⟩

/-- **[Étape 5 — Cœur du théorème d'Acquaah–Konyagin]** Pour tout nombre parfait impair avec
exposant d'Euler `α = 1` (`n = p * m ^ 2`), on a `p ^ 2 < 3 * m ^ 2`. -/
theorem alpha_one_euler_prime_sq_lt_three_mul_m_sq {n p m : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hp4 : p % 4 = 1) (hn_eq : n = p * m ^ 2) :
    p ^ 2 < 3 * m ^ 2 := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hp_pos : 0 < p := hp.pos
  have hm0 : m ≠ 0 := by
    intro hm
    rw [hm, zero_pow (by decide), mul_zero] at hn_eq
    exact hn0 hn_eq
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm2_pos : 0 < m ^ 2 := pow_pos hm_pos 2
  have hsigma_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hσp : σ 1 p = p + 1 := by
    rw [sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm, add_comm]
  have hσ_eq : (p + 1) * σ 1 (m ^ 2) = 2 * p * m ^ 2 := by
    have hmul : σ 1 (p * m ^ 2) = σ 1 p * σ 1 (m ^ 2) :=
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right 2)
    rw [← hn_eq, hsigma_n, hn_eq, hσp] at hmul
    linarith
  let h : ℕ := (p + 1) / 2
  have h2h : 2 * h = p + 1 := by omega
  have hh_pos : 0 < h := by have := hp.two_le; omega
  have hh_σ : h * σ 1 (m ^ 2) = p * m ^ 2 := by
    have : 2 * (h * σ 1 (m ^ 2)) = 2 * (p * m ^ 2) := by
      calc
        2 * (h * σ 1 (m ^ 2)) = (2 * h) * σ 1 (m ^ 2) := by ring
        _ = (p + 1) * σ 1 (m ^ 2) := by rw [h2h]
        _ = 2 * p * m ^ 2 := hσ_eq
        _ = 2 * (p * m ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
  have hcop_p_h : Nat.Coprime p h := by
    rw [hp.coprime_iff_not_dvd]
    intro hp_dvd_h
    have hp_dvd_p1 : p ∣ p + 1 := by
      rw [← h2h]
      exact dvd_mul_of_dvd_right hp_dvd_h 2
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hp_dvd_p1)
  have hh_dvd_m2 : h ∣ m ^ 2 :=
    hcop_p_h.symm.dvd_of_dvd_mul_left ⟨σ 1 (m ^ 2), hh_σ.symm⟩
  let d : ℕ := m ^ 2 / h
  have hm2_hd : m ^ 2 = h * d := (Nat.mul_div_cancel' hh_dvd_m2).symm
  have hσm2_pd : σ 1 (m ^ 2) = p * d := by
    have : h * σ 1 (m ^ 2) = h * (p * d) := by
      rw [hh_σ, hm2_hd]
      ring
    exact Nat.eq_of_mul_eq_mul_left hh_pos this
  have hσm2_prod : σ 1 (m ^ 2) = ∏ q ∈ m.primeFactors, σ 1 (q ^ (2 * m.factorization q)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm0), Nat.primeFactors_pow m (by decide)]
    refine prod_congr rfl fun q _ ↦ ?_
    rw [Nat.factorization_pow]
    simp
  have hp_dvd_prod : p ∣ ∏ q ∈ m.primeFactors, σ 1 (q ^ (2 * m.factorization q)) := by
    rw [← hσm2_prod, hσm2_pd]
    exact dvd_mul_right p d
  obtain ⟨q, hq_mem, hp_dvd_σq⟩ := prime_dvd_finset_prod m.primeFactors _ hp hp_dvd_prod
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hq_dvd_m (by decide)) p
  have hq_odd : Odd q := odd_of_dvd_odd hodd hq_dvd_n
  have hq_ge3 : 3 ≤ q := by
    have := hq_prime.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  let e : ℕ := m.factorization q
  have hqe_dvd_m : q ^ e ∣ m := Nat.ordProj_dvd m q
  let b : ℕ := m / q ^ e
  have hm_eq : m = q ^ e * b := (Nat.mul_div_cancel' hqe_dvd_m).symm
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hbpos
    · rw [hb0, mul_zero] at hm_eq
      exact absurd hm_eq hm0
    · exact hbpos
  have hq_ndvd_b : ¬ (q ∣ b) := by
    intro hdiv
    have hqe1 : q ^ (e + 1) ∣ m := by
      rw [hm_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ e) hdiv
    have hle : e + 1 ≤ m.factorization q := (hq_prime.pow_dvd_iff_le_factorization hm0).mp hqe1
    omega
  have hcop_q_b : Nat.Coprime q b := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_b
  have hm2_qb : m ^ 2 = q ^ (2 * e) * b ^ 2 := by
    rw [hm_eq]
    ring
  have hσm2_qb : σ 1 (m ^ 2) = σ 1 (q ^ (2 * e)) * σ 1 (b ^ 2) := by
    rw [hm2_qb]
    exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_q_b.pow_left (2 * e)).pow_right 2)
  let k : ℕ := σ 1 (q ^ (2 * e)) / p
  have hσq_kp : σ 1 (q ^ (2 * e)) = k * p := (Nat.div_mul_cancel hp_dvd_σq).symm
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have h1 := sigma_one_prime_pow_geom_eq hq_prime (2 * e)
      rw [hσq_kp, hk0, zero_mul, mul_zero, add_zero] at h1
      have h3 : 3 ≤ q ^ (2 * e + 1) := by
        calc
          3 ≤ q := hq_ge3
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (2 * e + 1) := Nat.pow_le_pow_right hq_prime.pos (by omega)
      omega
    · exact hkpos
  have hd_kσb : d = k * σ 1 (b ^ 2) := by
    have : p * d = p * (k * σ 1 (b ^ 2)) := by
      rw [← hσm2_pd, hσm2_qb, hσq_kp]
      ring
    exact Nat.eq_of_mul_eq_mul_left hp_pos this
  have hcop_k_q : Nat.Coprime k q := by
    rw [Nat.coprime_comm, hq_prime.coprime_iff_not_dvd]
    intro hq_dvd_k
    have hq_dvd_σq : q ∣ σ 1 (q ^ (2 * e)) := by
      rw [hσq_kp]
      exact dvd_mul_of_dvd_left hq_dvd_k p
    exact (hq_prime.coprime_iff_not_dvd.mp (prime_coprime_sigma_one_prime_pow hq_prime (2 * e)))
      hq_dvd_σq
  let c : ℕ := h.factorization q
  have hqc_dvd_h : q ^ c ∣ h := Nat.ordProj_dvd h q
  let w : ℕ := h / q ^ c
  have hh_eq : h = q ^ c * w := (Nat.mul_div_cancel' hqc_dvd_h).symm
  have hw_pos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with hw0 | hwpos
    · rw [hw0, mul_zero] at hh_eq
      exact absurd hh_eq hh_pos.ne'
    · exact hwpos
  have hq_ndvd_w : ¬ (q ∣ w) := by
    intro hdiv
    have hqc1 : q ^ (c + 1) ∣ h := by
      rw [hh_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ c) hdiv
    have hle : c + 1 ≤ h.factorization q :=
      (hq_prime.pow_dvd_iff_le_factorization hh_pos.ne').mp hqc1
    omega
  have hcop_q_w : Nat.Coprime q w := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_w
  have hc_le : c ≤ 2 * e := by
    have hqc_dvd_m2 : q ^ c ∣ q ^ (2 * e) * b ^ 2 := by
      rw [← hm2_qb]
      exact dvd_trans hqc_dvd_h hh_dvd_m2
    have hcop_qc_b2 : Nat.Coprime (q ^ c) (b ^ 2) := (hcop_q_b.pow_left c).pow_right 2
    have hqc_dvd_q2e : q ^ c ∣ q ^ (2 * e) := hcop_qc_b2.dvd_of_dvd_mul_right hqc_dvd_m2
    exact (Nat.pow_dvd_pow_iff_le_right hq_prime.one_lt).mp hqc_dvd_q2e
  have hw_dvd_b2 : w ∣ b ^ 2 := by
    have hw_dvd_m2 : w ∣ q ^ (2 * e) * b ^ 2 := by
      rw [← hm2_qb]
      exact dvd_trans ⟨q ^ c, by rw [hh_eq, mul_comm]⟩ hh_dvd_m2
    exact (hcop_q_w.symm.pow_right (2 * e)).dvd_of_dvd_mul_left hw_dvd_m2
  let t : ℕ := b ^ 2 / w
  have hb2_wt : b ^ 2 = w * t := (Nat.mul_div_cancel' hw_dvd_b2).symm
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0, mul_zero] at hb2_wt
      exact absurd hb2_wt (pow_ne_zero 2 hb_pos.ne')
    · exact htpos
  have hkey_eq : k * σ 1 (b ^ 2) = q ^ (2 * e - c) * t := by
    have hmul : (q ^ c * w) * (k * σ 1 (b ^ 2)) = (q ^ c * w) * (q ^ (2 * e - c) * t) := by
      calc
        (q ^ c * w) * (k * σ 1 (b ^ 2)) = h * d := by rw [hh_eq, hd_kσb]
        _ = m ^ 2 := hm2_hd.symm
        _ = q ^ (2 * e) * b ^ 2 := hm2_qb
        _ = (q ^ c * q ^ (2 * e - c)) * (w * t) := by
            rw [← pow_add, Nat.add_sub_of_le hc_le, hb2_wt]
        _ = (q ^ c * w) * (q ^ (2 * e - c) * t) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hq_prime.pos c) hw_pos) hmul
  have hk_dvd_t : k ∣ t :=
    (hcop_k_q.pow_right (2 * e - c)).dvd_of_dvd_mul_left ⟨σ 1 (b ^ 2), hkey_eq.symm⟩
  have hkw_le_b2 : k * w ≤ b ^ 2 := by
    rw [hb2_wt, mul_comm w t]
    exact Nat.mul_le_mul_right w (Nat.le_of_dvd ht_pos hk_dvd_t)
  have hkp_id : 1 + (q - 1) * (k * p) = q ^ (2 * e + 1) := by
    rw [← hσq_kp]
    exact sigma_one_prime_pow_geom_eq hq_prime (2 * e)
  have hkp_lt : (q - 1) * k * p < q * q ^ (2 * e) := by
    have hpow : q ^ (2 * e + 1) = q * q ^ (2 * e) := pow_succ' q (2 * e)
    linarith
  have hk_p1_le : k * (p + 1) ≤ 2 * q ^ c * b ^ 2 := by
    calc
      k * (p + 1) = k * (2 * h) := by rw [h2h]
      _ = 2 * q ^ c * (k * w) := by rw [hh_eq]; ring
      _ ≤ 2 * q ^ c * b ^ 2 := Nat.mul_le_mul_left (2 * q ^ c) hkw_le_b2
  have hmaster : (q - 1) * k ^ 2 * p ^ 2 < 2 * q * q ^ c * m ^ 2 := by
    have hprod_lt :
        ((q - 1) * k * p) * (k * (p + 1)) < (q * q ^ (2 * e)) * (2 * q ^ c * b ^ 2) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hkp_lt (Nat.mul_pos hk_pos (Nat.succ_pos p)))
        (Nat.mul_le_mul_left (q * q ^ (2 * e)) hk_p1_le)
    have hsq_lt : (q - 1) * k ^ 2 * p ^ 2 < ((q - 1) * k * p) * (k * (p + 1)) := by
      have h1 : 0 < (q - 1) * k ^ 2 * p :=
        Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hk_pos 2)) hp_pos
      calc
        (q - 1) * k ^ 2 * p ^ 2 = ((q - 1) * k ^ 2 * p) * p := by ring
        _ < ((q - 1) * k ^ 2 * p) * (p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p) h1
        _ = ((q - 1) * k * p) * (k * (p + 1)) := by ring
    calc
      (q - 1) * k ^ 2 * p ^ 2 < ((q - 1) * k * p) * (k * (p + 1)) := hsq_lt
      _ < (q * q ^ (2 * e)) * (2 * q ^ c * b ^ 2) := hprod_lt
      _ = 2 * q * q ^ c * (q ^ (2 * e) * b ^ 2) := by ring
      _ = 2 * q * q ^ c * m ^ 2 := by rw [hm2_qb]
  have hcoeff : 2 * q * q ^ c ≤ 3 * (q - 1) * k ^ 2 := by
    rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
    · rw [hc0, pow_zero, mul_one]
      have hq3 : 2 * q ≤ 3 * (q - 1) := by omega
      have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ hk_pos
      calc
        2 * q ≤ 3 * (q - 1) := hq3
        _ = 3 * (q - 1) * 1 := (mul_one _).symm
        _ ≤ 3 * (q - 1) * k ^ 2 := Nat.mul_le_mul_left (3 * (q - 1)) hk2
    · have h2_le : 2 ≤ (q - 1) * k :=
        Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos
      have hadd : q ^ (2 * e + 1) + ((q - 1) * k - 1) = (q - 1) * k * (p + 1) := by
        have h1 : (q - 1) * k * (p + 1) = (q - 1) * (k * p) + (q - 1) * k := by ring
        have hsub : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
        rw [h1, ← hkp_id]
        calc
          1 + (q - 1) * (k * p) + ((q - 1) * k - 1)
            = (q - 1) * (k * p) + (1 + ((q - 1) * k - 1)) := by ring
          _ = (q - 1) * (k * p) + (q - 1) * k := by rw [hsub]
      have hqc_dvd_rhs : q ^ c ∣ (q - 1) * k * (p + 1) := by
        refine ⟨2 * (q - 1) * k * w, ?_⟩
        rw [← h2h, hh_eq]
        ring
      have hqc_dvd_pow : q ^ c ∣ q ^ (2 * e + 1) := Nat.pow_dvd_pow q (by omega)
      have hqc_dvd_sub : q ^ c ∣ (q - 1) * k - 1 :=
        (Nat.dvd_add_right hqc_dvd_pow).mp (hadd.symm ▸ hqc_dvd_rhs)
      exact (sub_one_mul_k_lower_bound hq_ge3 hc_pos hk_pos hqc_dvd_sub).2
  have hfinal : ((q - 1) * k ^ 2) * p ^ 2 < ((q - 1) * k ^ 2) * (3 * m ^ 2) := by
    calc
      ((q - 1) * k ^ 2) * p ^ 2 < 2 * q * q ^ c * m ^ 2 := hmaster
      _ ≤ (3 * (q - 1) * k ^ 2) * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hcoeff
      _ = ((q - 1) * k ^ 2) * (3 * m ^ 2) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfinal

/-- **[Étape 6a — Version renforcée]** Tout facteur premier `r ∈ n.primeFactors` d'un nombre
parfait impair `n` vérifie `r ^ 3 < 3 * n`. -/
theorem prime_factor_cube_lt_three_mul (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    {r : ℕ} (hr : r ∈ n.primeFactors) : r ^ 3 < 3 * n := by
  obtain ⟨p, α, m, hp, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  by_cases hrp : r = p
  · subst hrp
    have hcases : α = 1 ∨ 5 ≤ α := by omega
    rcases hcases with rfl | hα5
    · rw [pow_one] at hn_eq
      have hsq : r ^ 2 < 3 * m ^ 2 :=
        alpha_one_euler_prime_sq_lt_three_mul_m_sq hodd hperf hp hcop hp4 hn_eq
      calc
        r ^ 3 = r * r ^ 2 := by ring
        _ < r * (3 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hsq hp.pos
        _ = 3 * (r * m ^ 2) := by ring
        _ = 3 * n := by rw [← hn_eq]
    · exact euler_prime_cube_lt_of_alpha_ge_five hperf hp hα5 hn_eq
  · have hr4_lt : r ^ 4 < n :=
      non_euler_prime_pow_four_lt hodd hperf hp hp4 hα4 hn_eq hr hrp
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr3_lt_r4 : r ^ 3 < r ^ 4 := by
      have : r ^ 4 = r ^ 3 * r := by ring
      have : 0 < r ^ 3 := pow_pos hr_prime.pos 3
      have : 2 ≤ r := hr_prime.two_le
      nlinarith
    omega

/-- **[Étape 6b — Théorème d'Acquaah–Konyagin (2012)]** Le plus grand facteur premier d'un nombre
parfait impair vérifie `P₁(n) ^ 3 < 3 * n`. -/
theorem acquaah_konyagin_upper_bound : AcquaahKonyaginUpperBoundStmt := by
  intro n hodd hperf
  obtain ⟨p, α, m, hp, _, _, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have hp_mem : p ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hperf.2.ne'⟩
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) (m ^ 2)
  have hP1_mem : nthLargestPrimeFactor n 1 ∈ n.primeFactors :=
    nthLargestPrimeFactor_one_mem_primeFactors ⟨p, hp_mem⟩
  exact prime_factor_cube_lt_three_mul n hodd hperf hP1_mem

/-- Décharge automatique de `AssumeAcquaahKonyaginUpperBound`. -/
instance : AssumeAcquaahKonyaginUpperBound := ⟨acquaah_konyagin_upper_bound⟩

end Assumptions.Proofs
