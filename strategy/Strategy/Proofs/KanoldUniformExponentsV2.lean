module

public import Strategy.Proofs.KanoldUniformExponents
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Moteur générique Kanold–Fermat zéro-branchement (`100 % ℕ`) -/

private lemma pr_3_k2 : Nat.Prime 3 := by norm_num
private lemma pr_5_k2 : Nat.Prime 5 := by norm_num
private lemma pr_7_k2 : Nat.Prime 7 := by norm_num
private lemma pr_11_k2 : Nat.Prime 11 := by norm_num
private lemma pr_13_k2 : Nat.Prime 13 := by norm_num
private lemma pr_19_k2 : Nat.Prime 19 := by norm_num
private lemma pr_23_k2 : Nat.Prime 23 := by norm_num
private lemma pr_31_k2 : Nat.Prime 31 := by norm_num
private lemma pr_37_k2 : Nat.Prime 37 := by norm_num
private lemma pr_41_k2 : Nat.Prime 41 := by norm_num
private lemma pr_43_k2 : Nat.Prime 43 := by norm_num
private lemma pr_61_k2 : Nat.Prime 61 := by norm_num
private lemma pr_67_k2 : Nat.Prime 67 := by norm_num
private lemma pr_71_k2 : Nat.Prime 71 := by norm_num
private lemma pr_79_k2 : Nat.Prime 79 := by norm_num
private lemma pr_101_k2 : Nat.Prime 101 := by norm_num
private lemma pr_127_k2 : Nat.Prime 127 := by norm_num
private lemma pr_131_k2 : Nat.Prime 131 := by norm_num
private lemma pr_151_k2 : Nat.Prime 151 := by norm_num
private lemma pr_191_k2 : Nat.Prime 191 := by norm_num
private lemma pr_199_k2 : Nat.Prime 199 := by norm_num
private lemma pr_211_k2 : Nat.Prime 211 := by norm_num
private lemma pr_239_k2 : Nat.Prime 239 := by norm_num
private lemma pr_251_k2 : Nat.Prime 251 := by norm_num
private lemma pr_277_k2 : Nat.Prime 277 := by norm_num
private lemma pr_307_k2 : Nat.Prime 307 := by norm_num
private lemma pr_311_k2 : Nat.Prime 311 := by norm_num
private lemma pr_313_k2 : Nat.Prime 313 := by norm_num
private lemma pr_331_k2 : Nat.Prime 331 := by norm_num
private lemma pr_397_k2 : Nat.Prime 397 := by norm_num
private lemma pr_401_k2 : Nat.Prime 401 := by norm_num
private lemma pr_433_k2 : Nat.Prime 433 := by norm_num
private lemma pr_491_k2 : Nat.Prime 491 := by norm_num
private lemma pr_521_k2 : Nat.Prime 521 := by norm_num
private lemma pr_631_k2 : Nat.Prime 631 := by norm_num
private lemma pr_701_k2 : Nat.Prime 701 := by norm_num
private lemma pr_727_k2 : Nat.Prime 727 := by norm_num
private lemma pr_733_k2 : Nat.Prime 733 := by norm_num
private lemma pr_883_k2 : Nat.Prime 883 := by norm_num
private lemma pr_911_k2 : Nat.Prime 911 := by norm_num
private lemma pr_1009_k2 : Nat.Prime 1009 := by norm_num
private lemma pr_1051_k2 : Nat.Prime 1051 := by norm_num
private lemma pr_1093_k2 : Nat.Prime 1093 := by norm_num
private lemma pr_1123_k2 : Nat.Prime 1123 := by norm_num
private lemma pr_1361_k2 : Nat.Prime 1361 := by norm_num
private lemma pr_1499_k2 : Nat.Prime 1499 := by norm_num
private lemma pr_1511_k2 : Nat.Prime 1511 := by norm_num
private lemma pr_1667_k2 : Nat.Prime 1667 := by norm_num
private lemma pr_1871_k2 : Nat.Prime 1871 := by norm_num
private lemma pr_2221_k2 : Nat.Prime 2221 := by norm_num
private lemma pr_2591_k2 : Nat.Prime 2591 := by norm_num
private lemma pr_2647_k2 : Nat.Prime 2647 := by norm_num
private lemma pr_2803_k2 : Nat.Prime 2803 := by norm_num
private lemma pr_3001_k2 : Nat.Prime 3001 := by norm_num
private lemma pr_3221_k2 : Nat.Prime 3221 := by norm_num
private lemma pr_3313_k2 : Nat.Prime 3313 := by norm_num
private lemma pr_4327_k2 : Nat.Prime 4327 := by norm_num
private lemma pr_5419_k2 : Nat.Prime 5419 := by norm_num
private lemma pr_5479_k2 : Nat.Prime 5479 := by norm_num
private lemma pr_5503_k2 : Nat.Prime 5503 := by norm_num
private lemma pr_5839_k2 : Nat.Prime 5839 := by norm_num
private lemma pr_6337_k2 : Nat.Prime 6337 := by norm_num
private lemma pr_7669_k2 : Nat.Prime 7669 := by norm_num
private lemma pr_7841_k2 : Nat.Prime 7841 := by norm_num
private lemma pr_11299_k2 : Nat.Prime 11299 := by norm_num
private lemma pr_13001_k2 : Nat.Prime 13001 := by norm_num
private lemma pr_13267_k2 : Nat.Prime 13267 := by norm_num
private lemma pr_15401_k2 : Nat.Prime 15401 := by norm_num
private lemma pr_17351_k2 : Nat.Prime 17351 := by norm_num
private lemma pr_18397_k2 : Nat.Prime 18397 := by norm_num
private lemma pr_19531_k2 : Nat.Prime 19531 := by norm_num
private lemma pr_24151_k2 : Nat.Prime 24151 := by norm_num
private lemma pr_26731_k2 : Nat.Prime 26731 := by norm_num
private lemma pr_45319_k2 : Nat.Prime 45319 := by norm_num
private lemma pr_46601_k2 : Nat.Prime 46601 := by norm_num
private lemma pr_86353_k2 : Nat.Prime 86353 := by norm_num
private lemma pr_92401_k2 : Nat.Prime 92401 := by norm_num
private lemma pr_97369_k2 : Nat.Prime 97369 := by norm_num
private lemma pr_101221_k2 : Nat.Prime 101221 := by norm_num
private lemma pr_104281_k2 : Nat.Prime 104281 := by norm_num
private lemma pr_158341_k2 : Nat.Prime 158341 := by norm_num
private lemma pr_162709_k2 : Nat.Prime 162709 := by norm_num
private lemma pr_184511_k2 : Nat.Prime 184511 := by norm_num
private lemma pr_245561_k2 : Nat.Prime 245561 := by norm_num
private lemma pr_265871_k2 : Nat.Prime 265871 := by norm_num
private lemma pr_292661_k2 : Nat.Prime 292661 := by norm_num
private lemma pr_293459_k2 : Nat.Prime 293459 := by norm_num
private lemma pr_299861_k2 : Nat.Prime 299861 := by norm_num
private lemma pr_307189_k2 : Nat.Prime 307189 := by norm_num
private lemma pr_368089_k2 : Nat.Prime 368089 := by norm_num

private lemma m_pos_k2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private lemma sigma_pp_pos_k2 {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private lemma sigma_m_sq_ne_zero_k2 {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ≠ 0 := by
  rw [P.hsigma_m]
  exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)).ne'

private lemma sigma_m_sq_dvd_two_mul_k2 {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ∣ 2 * n := by
  rw [P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  exact ⟨2 * P.s * P.v ^ 2, by ring⟩

private lemma sigma_p_dvd_two_mul_k2 {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.p ^ P.α) ∣ 2 * n := by
  rw [P.hsigma_p]
  conv_rhs => rw [P.hn_eq]
  exact ⟨P.p ^ P.α * P.s * P.u ^ 2, by ring⟩

private lemma sigma_m_sq_eq_prod_k2 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_k2 P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private lemma prime_dvd_two_mul_n_mem_or_eq_p_k2 {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ 2 * n) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hr_dvd_n : r ∣ n := by
    rcases hr.dvd_mul.mp hdvd with hr2 | hrn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
    · exact hrn
  rw [P.hn_eq] at hr_dvd_n
  rcases hr.dvd_mul.mp hr_dvd_n with hrp | hrm2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos_k2 P).ne'⟩)

private lemma factorization_two_mul_n_eq_two_mul_m_k2 {n q : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (hq_ne2 : q ≠ 2) (hq_nep : q ≠ P.p) :
    (2 * n).factorization q = 2 * P.m.factorization q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : P.m ≠ 0 := (m_pos_k2 P).ne'
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have h2_q : (2 : ℕ).factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]; right; left; intro hdvd
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hdvd)
  have hp_q : P.p.factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]; right; left; intro hdvd
    exact hq_nep ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp hdvd)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply, h2_q, zero_add]
  conv_lhs => rw [P.hn_eq]
  rw [Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow, Nat.factorization_pow,
    smul_apply, smul_apply, hp_q, smul_zero, zero_add, smul_eq_mul]

private lemma prime_dvd_sigma_of_powMod_k2 {q e d r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r ∣ σ 1 (q ^ (2 * e)) := by
  have hqd : q ^ d % r = 1 := by
    rw [← powModFuelK6_eq 40 q d r hd_lt]; exact hpow
  obtain ⟨t, ht⟩ := hd_dvd
  have hq2e1 : q ^ (2 * e + 1) % r = 1 := by
    rw [ht, pow_mul, Nat.pow_mod, hqd, one_pow, Nat.mod_eq_of_lt hr.one_lt]
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have hr_dvd_prod : r ∣ (q - 1) * σ 1 (q ^ (2 * e)) := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (1 + (q - 1) * σ 1 (q ^ (2 * e))) % r = 1 := by rwa [hgeom]
    rw [Nat.add_mod, Nat.mod_eq_of_lt hr.one_lt] at h1
    have hlt := Nat.mod_lt ((q - 1) * σ 1 (q ^ (2 * e))) hr.pos
    by_contra hne
    have hpos : 1 ≤ ((q - 1) * σ 1 (q ^ (2 * e))) % r := by omega
    have hr2 : 2 ≤ r := hr.two_le
    by_cases hsum : 1 + ((q - 1) * σ 1 (q ^ (2 * e))) % r < r
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have : 1 + ((q - 1) * σ 1 (q ^ (2 * e))) % r = r := by omega
      rw [this, Nat.mod_self] at h1; omega
  have hr_ndvd_q1 : ¬ r ∣ q - 1 := by
    intro hdiv
    have hq1 : 1 ≤ q := hq.one_le
    have : q % r = 1 := by
      have h1 : ((q - 1) + 1) % r = 1 := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr.one_lt]
      rwa [Nat.sub_add_cancel hq1] at h1
    exact hmod1 this
  exact (hr.dvd_mul.mp hr_dvd_prod).resolve_left hr_ndvd_q1

private lemma prime_dvd_sigma_of_mod_one_k2 {q e ℓ : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime)
    (hℓ_dvd : ℓ ∣ 2 * e + 1) (hq1 : q % ℓ = 1) : ℓ ∣ σ 1 (q ^ (2 * e)) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [sigma_one_prime_pow hq (2 * e), Finset.sum_nat_mod]
  have h1 : ∀ i ∈ Finset.range (2 * e + 1), q ^ i % ℓ = 1 := fun i _ ↦ by
    rw [Nat.pow_mod, hq1, one_pow, Nat.mod_eq_of_lt hℓ.one_lt]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  exact Nat.mod_eq_zero_of_dvd hℓ_dvd

private lemma twentyfive_dvd_sigma_twentyfour_of_mod_five_k2 {q : ℕ} (hq : q.Prime) (hq5 : q % 5 = 1) :
    25 ∣ σ 1 (q ^ 24) := by
  have hfac : σ 1 (q ^ 24) = (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * (1 + q ^ 5 + q ^ 10 + q ^ 15 + q ^ 20) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q - 1 by have := hq.two_le; omega)
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq 24
    have h1q : 1 ≤ q := hq.one_le
    zify [h1q] at hgeom ⊢
    have hid : ((q : ℤ) - 1) * ((1 + q + q ^ 2 + q ^ 3 + q ^ 4) * (1 + q ^ 5 + q ^ 10 + q ^ 15 + q ^ 20)) =
        (q : ℤ) ^ (24 + 1) - 1 := by ring
    linarith
  have h5a : 5 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
    apply Nat.dvd_of_mod_eq_zero
    have h2 : q ^ 2 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    have h3 : q ^ 3 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    have h4 : q ^ 4 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    omega
  have hq5_5 : q ^ 5 % 5 = 1 := by rw [Nat.pow_mod, hq5]
  have h5b : 5 ∣ 1 + q ^ 5 + q ^ 10 + q ^ 15 + q ^ 20 := by
    apply Nat.dvd_of_mod_eq_zero
    have h10 : q ^ 10 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    have h15 : q ^ 15 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    have h20 : q ^ 20 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    omega
  rw [hfac]; exact Nat.mul_dvd_mul h5a h5b

private lemma S_ell_card_le_k2 {n e ℓ : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = e)
    (hℓ_pr : ℓ.Prime) (hℓ_ne2 : ℓ ≠ 2) (hℓ_nep : ℓ ≠ P.p) (hℓ_m : ℓ ∈ P.m.primeFactors)
    (hℓ_dvd : ℓ ∣ 2 * e + 1) :
    (P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)).card ≤ 2 * e := by
  set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * e)) := by
    rw [sigma_m_sq_eq_prod_k2 P]
    exact Finset.prod_congr rfl fun q hq ↦ by rw [hm q hq]
  have hfact_σm : (σ 1 (P.m ^ 2)).factorization ℓ =
      ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * e))).factorization ℓ := by
    rw [hσm_prod, Nat.factorization_prod_apply fun q hq ↦
      (sigma_pp_pos_k2 (Nat.prime_of_mem_primeFactors hq) (2 * e)).ne']
  have hcard_le : S.card ≤ ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * e))).factorization ℓ := by
    have h1 : S.card ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * e))).factorization ℓ := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq.1
      exact (hℓ_pr.dvd_iff_one_le_factorization (sigma_pp_pos_k2 hq_pr (2 * e)).ne').mp
        (prime_dvd_sigma_of_mod_one_k2 hq_pr hℓ_pr hℓ_dvd hq.2)
    exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization ℓ ≤ (2 * n).factorization ℓ :=
    (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_k2 P) (by have := hperf.2; omega)).mpr
      (sigma_m_sq_dvd_two_mul_k2 P) ℓ
  have h2n_ℓ : (2 * n).factorization ℓ = 2 * e := by
    rw [factorization_two_mul_n_eq_two_mul_m_k2 hperf P hℓ_pr hℓ_ne2 hℓ_nep, hm ℓ hℓ_m]
  omega

private lemma S5_card_le_twelve_e12_k2 {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) (h5_m : 5 ∈ P.m.primeFactors) :
    (P.m.primeFactors.filter (fun q ↦ q % 5 = 1)).card ≤ 12 := by
  set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 5 = 1)
  have h5_nep : 5 ≠ P.p := by
    intro heq
    have h5_m' : P.p ∣ P.m := heq ▸ Nat.dvd_of_mem_primeFactors h5_m
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h5_m')
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ 24) := by
    rw [sigma_m_sq_eq_prod_k2 P]
    exact Finset.prod_congr rfl fun q hq ↦ by rw [hm q hq]
  have hfact_σm : (σ 1 (P.m ^ 2)).factorization 5 =
      ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ 24)).factorization 5 := by
    rw [hσm_prod, Nat.factorization_prod_apply fun q hq ↦
      (sigma_pp_pos_k2 (Nat.prime_of_mem_primeFactors hq) 24).ne']
  have hcard_le : 2 * S.card ≤ ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ 24)).factorization 5 := by
    have h1 : 2 * S.card ≤ ∑ q ∈ S, (σ 1 (q ^ 24)).factorization 5 := by
      calc 2 * S.card = ∑ _q ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ q ∈ S, (σ 1 (q ^ 24)).factorization 5 := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              rw [Finset.mem_filter] at hq
              have hq_pr := Nat.prime_of_mem_primeFactors hq.1
              exact (pr_5_k2.pow_dvd_iff_le_factorization (sigma_pp_pos_k2 hq_pr 24).ne').mp
                (twentyfive_dvd_sigma_twentyfour_of_mod_five_k2 hq_pr hq.2)
    exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 5 ≤ (2 * n).factorization 5 :=
    (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_k2 P) (by have := hperf.2; omega)).mpr
      (sigma_m_sq_dvd_two_mul_k2 P) 5
  have h2n_5 : (2 * n).factorization 5 = 24 := by
    rw [factorization_two_mul_n_eq_two_mul_m_k2 hperf P pr_5_k2 (by decide) h5_nep, hm 5 h5_m]
  omega

private lemma step_or_m_k2 {n e q d r : ℕ} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hq_pr := Nat.prime_of_mem_primeFactors hq_m
  have hr_dvd_σq : r ∣ σ 1 (q ^ (2 * e)) := prime_dvd_sigma_of_powMod_k2 hq_pr hr hd_dvd hd_lt hpow hmod1
  have hσq_dvd : σ 1 (q ^ (2 * e)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_prod_k2 P]
    have hexp : 2 * P.m.factorization q = 2 * e := by rw [hm q hq_m]
    rw [← hexp]; exact Finset.dvd_prod_of_mem _ hq_m
  exact prime_dvd_two_mul_n_mem_or_eq_p_k2 P hr hr_ne2
    (dvd_trans (dvd_trans hr_dvd_σq hσq_dvd) (sigma_m_sq_dvd_two_mul_k2 P))

private lemma step_m_of_mod4_k2 {n e q d r : ℕ} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2) (hr4 : r % 4 = 3)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r ∈ P.m.primeFactors := by
  rcases step_or_m_k2 P hm hq_m hr hr_ne2 hd_dvd hd_lt hpow hmod1 with rfl | hmem
  · exfalso; have := P.hp4; omega
  · exact hmem

private lemma step_or_S_ell_k2 {n e ℓ q d r : ℕ} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2) (hrℓ : r % ℓ = 1)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r = P.p ∨ r ∈ P.m.primeFactors.filter (fun x ↦ x % ℓ = 1) := by
  rcases step_or_m_k2 P hm hq_m hr hr_ne2 hd_dvd hd_lt hpow hmod1 with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_filter.mpr ⟨h, hrℓ⟩)

private lemma step_or_m_mod_k2 {n q d r : ℕ} (P : OddPerfectParams n)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2)
    (hd_dvd : d ∣ 2 * P.m.factorization q + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hq_pr := Nat.prime_of_mem_primeFactors hq_m
  have hr_dvd_σq : r ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
    prime_dvd_sigma_of_powMod_k2 hq_pr hr hd_dvd hd_lt hpow hmod1
  have hσq_dvd : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_prod_k2 P]; exact Finset.dvd_prod_of_mem _ hq_m
  exact prime_dvd_two_mul_n_mem_or_eq_p_k2 P hr hr_ne2
    (dvd_trans (dvd_trans hr_dvd_σq hσq_dvd) (sigma_m_sq_dvd_two_mul_k2 P))

/-! ### Bloc 1 — Trois classes infinies de congruences (`mod 21`, `mod 33`, `mod 35`) -/

/-- **Thm 1 (Classe infinie `e_q ≡ 10 [MOD 21]`)** :
Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 21 = 10`, alors `3 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors`. -/
theorem three_and_seven_mem_m_of_all_mod_twentyone_eq_ten
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 21 = 10) :
    3 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors := by
  have h3_m : 3 ∈ P.m.primeFactors :=
    (four_le_m_factorization_three_of_all_mod_three_eq_one n hodd hperf P
      fun q hq ↦ by have := hm q hq; omega).1
  have h7_dvd_3 : 7 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
  have h21_dvd_3 : 21 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
  have h1093_or := step_or_m_mod_k2 P h3_m pr_1093_k2 (by decide) h7_dvd_3 (by decide) (by decide) (by decide)
  have h368089_or := step_or_m_mod_k2 P h3_m pr_368089_k2 (by decide) h21_dvd_3 (by decide) (by decide) (by decide)
  have h7_m : 7 ∈ P.m.primeFactors := by
    have hget : ∀ r : ℕ, r ∈ P.m.primeFactors → r % 7 = 1 → 7 ∈ P.m.primeFactors := by
      intro r hr_m hr7
      have h7_dvd_r : 7 ∣ 2 * P.m.factorization r + 1 := by have := hm r hr_m; omega
      have h7_dvd_σ : 7 ∣ σ 1 (r ^ (2 * P.m.factorization r)) :=
        prime_dvd_sigma_of_mod_one_k2 (Nat.prime_of_mem_primeFactors hr_m) pr_7_k2 h7_dvd_r hr7
      have hσ_dvd : σ 1 (r ^ (2 * P.m.factorization r)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_k2 P]; exact Finset.dvd_prod_of_mem _ hr_m
      have h7_2n := dvd_trans (dvd_trans h7_dvd_σ hσ_dvd) (sigma_m_sq_dvd_two_mul_k2 P)
      rcases prime_dvd_two_mul_n_mem_or_eq_p_k2 P pr_7_k2 (by decide) h7_2n with h | h
      · exfalso; have := P.hp4; omega
      · exact h
    rcases h1093_or with h1 | h1
    · rcases h368089_or with h2 | h2
      · omega
      · exact hget 368089 h2 (by decide)
    · exact hget 1093 h1 (by decide)
  exact ⟨h3_m, h7_m⟩

/-- **Thm 2 (Classe infinie `e_q ≡ 16 [MOD 33]`)** :
Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 33 = 16`, alors `(3, 7, 11, 23) ⊆ P.m.primeFactors`. -/
theorem three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 33 = 16) :
    3 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧ 23 ∈ P.m.primeFactors := by
  have h3_m : 3 ∈ P.m.primeFactors :=
    (four_le_m_factorization_three_of_all_mod_three_eq_one n hodd hperf P
      fun q hq ↦ by have := hm q hq; omega).1
  have h11_dvd_3 : 11 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
  have h23_m : 23 ∈ P.m.primeFactors := by
    rcases step_or_m_mod_k2 P h3_m pr_23_k2 (by decide) h11_dvd_3 (by decide) (by decide) (by decide) with h | h
    · exfalso; have := P.hp4; omega
    · exact h
  have h3_dvd_23 : 3 ∣ 2 * P.m.factorization 23 + 1 := by have := hm 23 h23_m; omega
  have h7_m : 7 ∈ P.m.primeFactors := by
    rcases step_or_m_mod_k2 P h23_m pr_7_k2 (by decide) h3_dvd_23 (by decide) (by decide) (by decide) with h | h
    · exfalso; have := P.hp4; omega
    · exact h
  have h11_dvd_23 : 11 ∣ 2 * P.m.factorization 23 + 1 := by have := hm 23 h23_m; omega
  have h11_m : 11 ∈ P.m.primeFactors := by
    have h11_σ : 11 ∣ σ 1 (23 ^ (2 * P.m.factorization 23)) :=
      prime_dvd_sigma_of_mod_one_k2 pr_23_k2 pr_11_k2 h11_dvd_23 (by decide)
    have hσ_dvd : σ 1 (23 ^ (2 * P.m.factorization 23)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k2 P]; exact Finset.dvd_prod_of_mem _ h23_m
    have h11_2n := dvd_trans (dvd_trans h11_σ hσ_dvd) (sigma_m_sq_dvd_two_mul_k2 P)
    rcases prime_dvd_two_mul_n_mem_or_eq_p_k2 P pr_11_k2 (by decide) h11_2n with h | h
    · exfalso; have := P.hp4; omega
    · exact h
  exact ⟨h3_m, h7_m, h11_m, h23_m⟩

/-- **Thm 3 (Classe infinie `e_q ≡ 17 [MOD 35]` — séparation `P.p ≠ 5` via Sylvester `105 ∤ n`)** :
Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17`, alors `5 ∈ P.m.primeFactors ∧ P.p ≠ 5`. -/
theorem five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17) :
    5 ∈ P.m.primeFactors ∧ P.p ≠ 5 := by
  have h5_n : 5 ∣ n :=
    five_dvd_of_all_m_factorization_mod_five_eq_two n hodd hperf P
      fun q hq ↦ by have := hm q hq; omega
  rcases prime_dvd_two_mul_n_mem_or_eq_p_k2 P pr_5_k2 (by decide) (dvd_mul_of_dvd_right h5_n 2) with h5p | h5m
  · exfalso
    have hp5 : P.p = 5 := h5p.symm
    have h3_m : 3 ∈ P.m.primeFactors := by
      have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
      have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) := one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
      have h3_dvd : 3 ∣ 2 * n :=
        dvd_trans (dvd_trans (by rw [hp5]; decide : 3 ∣ P.p + 1) hp1_dvd) (sigma_p_dvd_two_mul_k2 P)
      exact (prime_dvd_two_mul_n_mem_or_eq_p_k2 P pr_3_k2 (by decide) h3_dvd).resolve_left (by rw [hp5]; decide)
    have h7_dvd_3 : 7 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
    have h1093_m : 1093 ∈ P.m.primeFactors :=
      (step_or_m_mod_k2 P h3_m pr_1093_k2 (by decide) h7_dvd_3 (by decide) (by decide) (by decide)).resolve_left
        (by rw [hp5]; decide)
    have h7_dvd_1093 : 7 ∣ 2 * P.m.factorization 1093 + 1 := by have := hm 1093 h1093_m; omega
    have h7_σ : 7 ∣ σ 1 (1093 ^ (2 * P.m.factorization 1093)) :=
      prime_dvd_sigma_of_mod_one_k2 pr_1093_k2 pr_7_k2 h7_dvd_1093 (by decide)
    have h7_2n : 7 ∣ 2 * n := by
      have hσ_dvd : σ 1 (1093 ^ (2 * P.m.factorization 1093)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_k2 P]; exact Finset.dvd_prod_of_mem _ h1093_m
      exact dvd_trans (dvd_trans h7_σ hσ_dvd) (sigma_m_sq_dvd_two_mul_k2 P)
    have h7_n : 7 ∣ n := (pr_7_k2.dvd_mul.mp h7_2n).resolve_left (by decide)
    have h3_n : 3 ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors h3_m) (by decide)) _
    have h15_n : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_n h5_n
    have h105_n : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_n h7_n
    exact sylvester_not_dvd_105 n hodd hperf h105_n
  · have h5_nep : P.p ≠ 5 := by
      intro hp5
      have h5_m' : P.p ∣ P.m := hp5 ▸ Nat.dvd_of_mem_primeFactors h5m
      exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h5_m')
    exact ⟨h5m, h5_nep⟩

/-! ### Bloc 2 — Quatre contradictions inconditionnelles complètes (`e_q ∈ {10, 12, 16, 17}`, ZERO branchement) -/

/-- **Thm 4 (Contradiction complète `e_q = 10`, `M^{20}`, 0 branchement, `max_p = 307189`)** :
Aucun nombre parfait impair ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = 10`. -/
theorem no_odd_perfect_all_m_factorization_eq_ten
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) : False := by
  obtain ⟨h3_m, h7_m⟩ := three_and_seven_mem_m_of_all_mod_twentyone_eq_ten n hodd hperf P (fun q hq ↦ by rw [hm q hq])
  have hS_card : (P.m.primeFactors.filter (fun x ↦ x % 3 = 1)).card ≤ 20 := S_ell_card_le_k2 hperf P hm pr_3_k2 (by decide) (by have := P.hp4; omega) h3_m (by decide)
  set S : Finset ℕ := P.m.primeFactors.filter (fun x ↦ x % 3 = 1)
  have h7_S : 7 ∈ S := Finset.mem_filter.mpr ⟨h7_m, by decide⟩
  have h13_or : 13 = P.p ∨ 13 ∈ S := step_or_S_ell_k2 P hm h3_m pr_13_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h19_m : 19 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h7_m pr_19_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h19_S : 19 ∈ S := Finset.mem_filter.mpr ⟨h19_m, by decide⟩
  have h127_m : 127 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h19_m pr_127_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h127_S : 127 ∈ S := Finset.mem_filter.mpr ⟨h127_m, by decide⟩
  have h5419_m : 5419 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h127_m pr_5419_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h5419_S : 5419 ∈ S := Finset.mem_filter.mpr ⟨h5419_m, by decide⟩
  have h31_m : 31 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5419_m pr_31_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h31_S : 31 ∈ S := Finset.mem_filter.mpr ⟨h31_m, by decide⟩
  have h211_m : 211 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5419_m pr_211_k2 (by decide) (by decide) (by decide : 7 ∣ 21) (by decide) (by decide) (by decide)
  have h211_S : 211 ∈ S := Finset.mem_filter.mpr ⟨h211_m, by decide⟩
  have h37_or : 37 = P.p ∨ 37 ∈ S := step_or_S_ell_k2 P hm h211_m pr_37_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h43_m : 43 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h127_m pr_43_k2 (by decide) (by decide) (by decide : 7 ∣ 21) (by decide) (by decide) (by decide)
  have h43_S : 43 ∈ S := Finset.mem_filter.mpr ⟨h43_m, by decide⟩
  have h1499_m : 1499 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5419_m pr_1499_k2 (by decide) (by decide) (by decide : 7 ∣ 21) (by decide) (by decide) (by decide)
  have h199_m : 199 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h1499_m pr_199_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h199_S : 199 ∈ S := Finset.mem_filter.mpr ⟨h199_m, by decide⟩
  have h631_m : 631 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h43_m pr_631_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h631_S : 631 ∈ S := Finset.mem_filter.mpr ⟨h631_m, by decide⟩
  have h307_m : 307 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h631_m pr_307_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h307_S : 307 ∈ S := Finset.mem_filter.mpr ⟨h307_m, by decide⟩
  have h313_or : 313 = P.p ∨ 313 ∈ S := step_or_S_ell_k2 P hm h5419_m pr_313_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h331_m : 331 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h31_m pr_331_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h331_S : 331 ∈ S := Finset.mem_filter.mpr ⟨h331_m, by decide⟩
  have h1009_or : 1009 = P.p ∨ 1009 ∈ S := step_or_S_ell_k2 P hm h5419_m pr_1009_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h1093_or : 1093 = P.p ∨ 1093 ∈ S := step_or_S_ell_k2 P hm h3_m pr_1093_k2 (by decide) (by decide) (by decide : 7 ∣ 21) (by decide) (by decide) (by decide)
  have h5839_m : 5839 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h43_m pr_5839_k2 (by decide) (by decide) (by decide : 7 ∣ 21) (by decide) (by decide) (by decide)
  have h5839_S : 5839 ∈ S := Finset.mem_filter.mpr ⟨h5839_m, by decide⟩
  have h11299_m : 11299 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h1499_m pr_11299_k2 (by decide) (by decide) (by decide : 3 ∣ 21) (by decide) (by decide) (by decide)
  have h11299_S : 11299 ∈ S := Finset.mem_filter.mpr ⟨h11299_m, by decide⟩
  have h86353_or : 86353 = P.p ∨ 86353 ∈ S := step_or_S_ell_k2 P hm h127_m pr_86353_k2 (by decide) (by decide) (by decide : 7 ∣ 21) (by decide) (by decide) (by decide)
  have h158341_or : 158341 = P.p ∨ 158341 ∈ S := step_or_S_ell_k2 P hm h43_m pr_158341_k2 (by decide) (by decide) (by decide : 7 ∣ 21) (by decide) (by decide) (by decide)
  have h162709_or : 162709 = P.p ∨ 162709 ∈ S := step_or_S_ell_k2 P hm h127_m pr_162709_k2 (by decide) (by decide) (by decide : 7 ∣ 21) (by decide) (by decide) (by decide)
  have h307189_or : 307189 = P.p ∨ 307189 ∈ S := step_or_S_ell_k2 P hm h211_m pr_307189_k2 (by decide) (by decide) (by decide : 7 ∣ 21) (by decide) (by decide) (by decide)
  let L : List ℕ := [7, 13, 19, 31, 37, 43, 127, 199, 211, 307, 313, 331, 631, 1009, 1093, 5419, 5839, 11299, 86353, 158341, 162709, 307189]
  have hL_sub : L.toFinset.erase P.p ⊆ S := by
    intro x hx; rw [Finset.mem_erase, List.mem_toFinset] at hx
    rcases hx with ⟨hne, hmem⟩
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h7_S
    · exact h13_or.resolve_left hne
    · exact h19_S
    · exact h31_S
    · exact h37_or.resolve_left hne
    · exact h43_S
    · exact h127_S
    · exact h199_S
    · exact h211_S
    · exact h307_S
    · exact h313_or.resolve_left hne
    · exact h331_S
    · exact h631_S
    · exact h1009_or.resolve_left hne
    · exact h1093_or.resolve_left hne
    · exact h5419_S
    · exact h5839_S
    · exact h11299_S
    · exact h86353_or.resolve_left hne
    · exact h158341_or.resolve_left hne
    · exact h162709_or.resolve_left hne
    · exact h307189_or.resolve_left hne
  have hcard_ge : 21 ≤ S.card := by
    have hL_card : L.toFinset.card = 22 := by rw [List.toFinset_card_of_nodup (by decide : L.Nodup)]; rfl
    have her := Finset.pred_card_le_card_erase (s := L.toFinset) (a := P.p)
    exact le_trans (by omega) (Finset.card_le_card hL_sub)
  omega

/-- **Thm 5 (Contradiction complète `e_q = 12`, `M^{24}`, 0 branchement, `max_p = 292661`)** :
Aucun nombre parfait impair ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = 12`. -/
theorem no_odd_perfect_all_m_factorization_eq_twelve
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) : False := by
  have h5_m : 5 ∈ P.m.primeFactors := (five_mem_m_of_all_m_factorization_eq_twelve n hodd hperf P hm).2.1
  have hS_card : (P.m.primeFactors.filter (fun x ↦ x % 5 = 1)).card ≤ 12 := S5_card_le_twelve_e12_k2 hperf P hm h5_m
  set S : Finset ℕ := P.m.primeFactors.filter (fun x ↦ x % 5 = 1)
  have h11_m : 11 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5_m pr_11_k2 (by decide) (by decide) (by decide : 5 ∣ 25) (by decide) (by decide) (by decide)
  have h11_S : 11 ∈ S := Finset.mem_filter.mpr ⟨h11_m, by decide⟩
  have h24151_m : 24151 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h11_m pr_24151_k2 (by decide) (by decide) (by decide : 25 ∣ 25) (by decide) (by decide) (by decide)
  have h24151_S : 24151 ∈ S := Finset.mem_filter.mpr ⟨h24151_m, by decide⟩
  have h31_m : 31 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h24151_m pr_31_k2 (by decide) (by decide) (by decide : 5 ∣ 25) (by decide) (by decide) (by decide)
  have h31_S : 31 ∈ S := Finset.mem_filter.mpr ⟨h31_m, by decide⟩
  have h71_m : 71 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5_m pr_71_k2 (by decide) (by decide) (by decide : 5 ∣ 25) (by decide) (by decide) (by decide)
  have h71_S : 71 ∈ S := Finset.mem_filter.mpr ⟨h71_m, by decide⟩
  have h101_or : 101 = P.p ∨ 101 ∈ S := step_or_S_ell_k2 P hm h5_m pr_101_k2 (by decide) (by decide) (by decide : 25 ∣ 25) (by decide) (by decide) (by decide)
  have h211_m : 211 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h71_m pr_211_k2 (by decide) (by decide) (by decide : 5 ∣ 25) (by decide) (by decide) (by decide)
  have h211_S : 211 ∈ S := Finset.mem_filter.mpr ⟨h211_m, by decide⟩
  have h251_m : 251 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5_m pr_251_k2 (by decide) (by decide) (by decide : 25 ∣ 25) (by decide) (by decide) (by decide)
  have h251_S : 251 ∈ S := Finset.mem_filter.mpr ⟨h251_m, by decide⟩
  have h401_or : 401 = P.p ∨ 401 ∈ S := step_or_S_ell_k2 P hm h5_m pr_401_k2 (by decide) (by decide) (by decide : 25 ∣ 25) (by decide) (by decide) (by decide)
  have h1361_or : 1361 = P.p ∨ 1361 ∈ S := step_or_S_ell_k2 P hm h211_m pr_1361_k2 (by decide) (by decide) (by decide : 5 ∣ 25) (by decide) (by decide) (by decide)
  have h2221_or : 2221 = P.p ∨ 2221 ∈ S := step_or_S_ell_k2 P hm h71_m pr_2221_k2 (by decide) (by decide) (by decide : 5 ∣ 25) (by decide) (by decide) (by decide)
  have h3001_or : 3001 = P.p ∨ 3001 ∈ S := step_or_S_ell_k2 P hm h11_m pr_3001_k2 (by decide) (by decide) (by decide : 25 ∣ 25) (by decide) (by decide) (by decide)
  have h3221_or : 3221 = P.p ∨ 3221 ∈ S := step_or_S_ell_k2 P hm h11_m pr_3221_k2 (by decide) (by decide) (by decide : 5 ∣ 25) (by decide) (by decide) (by decide)
  have h17351_m : 17351 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h31_m pr_17351_k2 (by decide) (by decide) (by decide : 5 ∣ 25) (by decide) (by decide) (by decide)
  have h17351_S : 17351 ∈ S := Finset.mem_filter.mpr ⟨h17351_m, by decide⟩
  have h292661_or : 292661 = P.p ∨ 292661 ∈ S := step_or_S_ell_k2 P hm h211_m pr_292661_k2 (by decide) (by decide) (by decide : 5 ∣ 25) (by decide) (by decide) (by decide)
  let L : List ℕ := [11, 31, 71, 101, 211, 251, 401, 1361, 2221, 3001, 3221, 17351, 24151, 292661]
  have hL_sub : L.toFinset.erase P.p ⊆ S := by
    intro x hx; rw [Finset.mem_erase, List.mem_toFinset] at hx
    rcases hx with ⟨hne, hmem⟩
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h11_S
    · exact h31_S
    · exact h71_S
    · exact h101_or.resolve_left hne
    · exact h211_S
    · exact h251_S
    · exact h401_or.resolve_left hne
    · exact h1361_or.resolve_left hne
    · exact h2221_or.resolve_left hne
    · exact h3001_or.resolve_left hne
    · exact h3221_or.resolve_left hne
    · exact h17351_S
    · exact h24151_S
    · exact h292661_or.resolve_left hne
  have hcard_ge : 13 ≤ S.card := by
    have hL_card : L.toFinset.card = 14 := by rw [List.toFinset_card_of_nodup (by decide : L.Nodup)]; rfl
    have her := Finset.pred_card_le_card_erase (s := L.toFinset) (a := P.p)
    exact le_trans (by omega) (Finset.card_le_card hL_sub)
  omega

/-- **Thm 6 (Contradiction complète `e_q = 16`, `M^{32}`, 0 branchement, `max_p = 293459`)** :
Aucun nombre parfait impair ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = 16`. -/
theorem no_odd_perfect_all_m_factorization_eq_sixteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) : False := by
  have h3_m : 3 ∈ P.m.primeFactors := (three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen n hodd hperf P (fun q hq ↦ by rw [hm q hq])).1
  have hS_card : (P.m.primeFactors.filter (fun x ↦ x % 3 = 1)).card ≤ 32 := S_ell_card_le_k2 hperf P hm pr_3_k2 (by decide) (by have := P.hp4; omega) h3_m (by decide)
  set S : Finset ℕ := P.m.primeFactors.filter (fun x ↦ x % 3 = 1)
  have h23_m : 23 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h3_m pr_23_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h7_m : 7 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h23_m pr_7_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h7_S : 7 ∈ S := Finset.mem_filter.mpr ⟨h7_m, by decide⟩
  have h13_or : 13 = P.p ∨ 13 ∈ S := step_or_S_ell_k2 P hm h3_m pr_13_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h19_m : 19 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h7_m pr_19_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h19_S : 19 ∈ S := Finset.mem_filter.mpr ⟨h19_m, by decide⟩
  have h127_m : 127 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h19_m pr_127_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h127_S : 127 ∈ S := Finset.mem_filter.mpr ⟨h127_m, by decide⟩
  have h5419_m : 5419 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h127_m pr_5419_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h5419_S : 5419 ∈ S := Finset.mem_filter.mpr ⟨h5419_m, by decide⟩
  have h31_m : 31 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5419_m pr_31_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h31_S : 31 ∈ S := Finset.mem_filter.mpr ⟨h31_m, by decide⟩
  have h1123_m : 1123 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h7_m pr_1123_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h1123_S : 1123 ∈ S := Finset.mem_filter.mpr ⟨h1123_m, by decide⟩
  have h265871_m : 265871 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h1123_m pr_265871_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h37_or : 37 = P.p ∨ 37 ∈ S := step_or_S_ell_k2 P hm h265871_m pr_37_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h79_m : 79 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h23_m pr_79_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h79_S : 79 ∈ S := Finset.mem_filter.mpr ⟨h79_m, by decide⟩
  have h43_m : 43 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h79_m pr_43_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h43_S : 43 ∈ S := Finset.mem_filter.mpr ⟨h43_m, by decide⟩
  have h67_m : 67 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h265871_m pr_67_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h67_S : 67 ∈ S := Finset.mem_filter.mpr ⟨h67_m, by decide⟩
  have h5479_m : 5479 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h79_m pr_5479_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h5479_S : 5479 ∈ S := Finset.mem_filter.mpr ⟨h5479_m, by decide⟩
  have h199_m : 199 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5479_m pr_199_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h199_S : 199 ∈ S := Finset.mem_filter.mpr ⟨h199_m, by decide⟩
  have h293459_m : 293459 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h7_m pr_293459_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h277_or : 277 = P.p ∨ 277 ∈ S := step_or_S_ell_k2 P hm h293459_m pr_277_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h631_m : 631 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h43_m pr_631_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h631_S : 631 ∈ S := Finset.mem_filter.mpr ⟨h631_m, by decide⟩
  have h307_m : 307 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h631_m pr_307_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h307_S : 307 ∈ S := Finset.mem_filter.mpr ⟨h307_m, by decide⟩
  have h313_or : 313 = P.p ∨ 313 ∈ S := step_or_S_ell_k2 P hm h5419_m pr_313_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h331_m : 331 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h31_m pr_331_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h331_S : 331 ∈ S := Finset.mem_filter.mpr ⟨h331_m, by decide⟩
  have h397_or : 397 = P.p ∨ 397 ∈ S := step_or_S_ell_k2 P hm h31_m pr_397_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h433_or : 433 = P.p ∨ 433 ∈ S := step_or_S_ell_k2 P hm h631_m pr_433_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h13267_m : 13267 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h199_m pr_13267_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h13267_S : 13267 ∈ S := Finset.mem_filter.mpr ⟨h13267_m, by decide⟩
  have h727_m : 727 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h13267_m pr_727_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h727_S : 727 ∈ S := Finset.mem_filter.mpr ⟨h727_m, by decide⟩
  have h733_or : 733 = P.p ∨ 733 ∈ S := step_or_S_ell_k2 P hm h307_m pr_733_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h1009_or : 1009 = P.p ∨ 1009 ∈ S := step_or_S_ell_k2 P hm h5419_m pr_1009_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h1093_or : 1093 = P.p ∨ 1093 ∈ S := step_or_S_ell_k2 P hm h13267_m pr_1093_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h2647_m : 2647 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5479_m pr_2647_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h2647_S : 2647 ∈ S := Finset.mem_filter.mpr ⟨h2647_m, by decide⟩
  have h2803_m : 2803 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h265871_m pr_2803_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h2803_S : 2803 ∈ S := Finset.mem_filter.mpr ⟨h2803_m, by decide⟩
  have h3313_or : 3313 = P.p ∨ 3313 ∈ S := step_or_S_ell_k2 P hm h1123_m pr_3313_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h6337_or : 6337 = P.p ∨ 6337 ∈ S := step_or_S_ell_k2 P hm h2803_m pr_6337_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h7669_or : 7669 = P.p ∨ 7669 ∈ S := step_or_S_ell_k2 P hm h13267_m pr_7669_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h18397_or : 18397 = P.p ∨ 18397 ∈ S := step_or_S_ell_k2 P hm h2647_m pr_18397_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h26731_m : 26731 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h307_m pr_26731_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  have h26731_S : 26731 ∈ S := Finset.mem_filter.mpr ⟨h26731_m, by decide⟩
  have h97369_or : 97369 = P.p ∨ 97369 ∈ S := step_or_S_ell_k2 P hm h265871_m pr_97369_k2 (by decide) (by decide) (by decide : 3 ∣ 33) (by decide) (by decide) (by decide)
  have h104281_or : 104281 = P.p ∨ 104281 ∈ S := step_or_S_ell_k2 P hm h19_m pr_104281_k2 (by decide) (by decide) (by decide : 11 ∣ 33) (by decide) (by decide) (by decide)
  let L : List ℕ := [7, 13, 19, 31, 37, 43, 67, 79, 127, 199, 277, 307, 313, 331, 397, 433, 631, 727, 733, 1009, 1093, 1123, 2647, 2803, 3313, 5419, 5479, 6337, 7669, 13267, 18397, 26731, 97369, 104281]
  have hL_sub : L.toFinset.erase P.p ⊆ S := by
    intro x hx; rw [Finset.mem_erase, List.mem_toFinset] at hx
    rcases hx with ⟨hne, hmem⟩
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h7_S
    · exact h13_or.resolve_left hne
    · exact h19_S
    · exact h31_S
    · exact h37_or.resolve_left hne
    · exact h43_S
    · exact h67_S
    · exact h79_S
    · exact h127_S
    · exact h199_S
    · exact h277_or.resolve_left hne
    · exact h307_S
    · exact h313_or.resolve_left hne
    · exact h331_S
    · exact h397_or.resolve_left hne
    · exact h433_or.resolve_left hne
    · exact h631_S
    · exact h727_S
    · exact h733_or.resolve_left hne
    · exact h1009_or.resolve_left hne
    · exact h1093_or.resolve_left hne
    · exact h1123_S
    · exact h2647_S
    · exact h2803_S
    · exact h3313_or.resolve_left hne
    · exact h5419_S
    · exact h5479_S
    · exact h6337_or.resolve_left hne
    · exact h7669_or.resolve_left hne
    · exact h13267_S
    · exact h18397_or.resolve_left hne
    · exact h26731_S
    · exact h97369_or.resolve_left hne
    · exact h104281_or.resolve_left hne
  have hcard_ge : 33 ≤ S.card := by
    have hL_card : L.toFinset.card = 34 := by rw [List.toFinset_card_of_nodup (by decide : L.Nodup)]; rfl
    have her := Finset.pred_card_le_card_erase (s := L.toFinset) (a := P.p)
    exact le_trans (by omega) (Finset.card_le_card hL_sub)
  omega

/-- **Thm 7 (Contradiction complète `e_q = 17`, `M^{34}`, 0 branchement, `max_p = 299861`)** :
Aucun nombre parfait impair ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = 17`. -/
theorem no_odd_perfect_all_m_factorization_eq_seventeen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) : False := by
  obtain ⟨h5_m, h5_nep⟩ := five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen n hodd hperf P (fun q hq ↦ by rw [hm q hq])
  have hS_card : (P.m.primeFactors.filter (fun x ↦ x % 5 = 1)).card ≤ 34 := S_ell_card_le_k2 hperf P hm pr_5_k2 (by decide) h5_nep.symm h5_m (by decide)
  set S : Finset ℕ := P.m.primeFactors.filter (fun x ↦ x % 5 = 1)
  have h11_m : 11 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5_m pr_11_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h11_S : 11 ∈ S := Finset.mem_filter.mpr ⟨h11_m, by decide⟩
  have h45319_m : 45319 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h11_m pr_45319_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h4327_m : 4327 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h45319_m pr_4327_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h5503_m : 5503 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h4327_m pr_5503_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h31_m : 31 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5503_m pr_31_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h31_S : 31 ∈ S := Finset.mem_filter.mpr ⟨h31_m, by decide⟩
  have h19531_m : 19531 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5_m pr_19531_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h19531_S : 19531 ∈ S := Finset.mem_filter.mpr ⟨h19531_m, by decide⟩
  have h631_m : 631 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h19531_m pr_631_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h631_S : 631 ∈ S := Finset.mem_filter.mpr ⟨h631_m, by decide⟩
  have h41_or : 41 = P.p ∨ 41 ∈ S := step_or_S_ell_k2 P hm h631_m pr_41_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h151_m : 151 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h45319_m pr_151_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h151_S : 151 ∈ S := Finset.mem_filter.mpr ⟨h151_m, by decide⟩
  have h1499_m : 1499 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h151_m pr_1499_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h131_m : 131 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h1499_m pr_131_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h131_S : 131 ∈ S := Finset.mem_filter.mpr ⟨h131_m, by decide⟩
  have h61_or : 61 = P.p ∨ 61 ∈ S := step_or_S_ell_k2 P hm h131_m pr_61_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h71_m : 71 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5_m pr_71_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h71_S : 71 ∈ S := Finset.mem_filter.mpr ⟨h71_m, by decide⟩
  have h883_m : 883 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h71_m pr_883_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h184511_m : 184511 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h883_m pr_184511_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h184511_S : 184511 ∈ S := Finset.mem_filter.mpr ⟨h184511_m, by decide⟩
  have h491_m : 491 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h184511_m pr_491_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h491_S : 491 ∈ S := Finset.mem_filter.mpr ⟨h491_m, by decide⟩
  have h101_or : 101 = P.p ∨ 101 ∈ S := step_or_S_ell_k2 P hm h491_m pr_101_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h191_m : 191 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h19531_m pr_191_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h191_S : 191 ∈ S := Finset.mem_filter.mpr ⟨h191_m, by decide⟩
  have h211_m : 211 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h71_m pr_211_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h211_S : 211 ∈ S := Finset.mem_filter.mpr ⟨h211_m, by decide⟩
  have h311_m : 311 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5503_m pr_311_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h311_S : 311 ∈ S := Finset.mem_filter.mpr ⟨h311_m, by decide⟩
  have h1667_m : 1667 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5503_m pr_1667_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h521_or : 521 = P.p ∨ 521 ∈ S := step_or_S_ell_k2 P hm h1667_m pr_521_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h1871_m : 1871 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h191_m pr_1871_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h1871_S : 1871 ∈ S := Finset.mem_filter.mpr ⟨h1871_m, by decide⟩
  have h911_m : 911 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h1871_m pr_911_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h911_S : 911 ∈ S := Finset.mem_filter.mpr ⟨h911_m, by decide⟩
  have h701_or : 701 = P.p ∨ 701 ∈ S := step_or_S_ell_k2 P hm h911_m pr_701_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h1051_m : 1051 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h491_m pr_1051_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h1051_S : 1051 ∈ S := Finset.mem_filter.mpr ⟨h1051_m, by decide⟩
  have h1361_or : 1361 = P.p ∨ 1361 ∈ S := step_or_S_ell_k2 P hm h211_m pr_1361_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h1511_m : 1511 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h631_m pr_1511_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h1511_S : 1511 ∈ S := Finset.mem_filter.mpr ⟨h1511_m, by decide⟩
  have h2221_or : 2221 = P.p ∨ 2221 ∈ S := step_or_S_ell_k2 P hm h71_m pr_2221_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h43_m : 43 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h11_m pr_43_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h5839_m : 5839 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h43_m pr_5839_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h2591_m : 2591 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h5839_m pr_2591_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h2591_S : 2591 ∈ S := Finset.mem_filter.mpr ⟨h2591_m, by decide⟩
  have h3221_or : 3221 = P.p ∨ 3221 ∈ S := step_or_S_ell_k2 P hm h11_m pr_3221_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h7841_or : 7841 = P.p ∨ 7841 ∈ S := step_or_S_ell_k2 P hm h45319_m pr_7841_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h13001_or : 13001 = P.p ∨ 13001 ∈ S := step_or_S_ell_k2 P hm h191_m pr_13001_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h15401_or : 15401 = P.p ∨ 15401 ∈ S := step_or_S_ell_k2 P hm h1499_m pr_15401_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h17351_m : 17351 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h31_m pr_17351_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h17351_S : 17351 ∈ S := Finset.mem_filter.mpr ⟨h17351_m, by decide⟩
  have h46601_or : 46601 = P.p ∨ 46601 ∈ S := step_or_S_ell_k2 P hm h631_m pr_46601_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h92401_or : 92401 = P.p ∨ 92401 ∈ S := step_or_S_ell_k2 P hm h4327_m pr_92401_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h101221_or : 101221 = P.p ∨ 101221 ∈ S := step_or_S_ell_k2 P hm h4327_m pr_101221_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h158341_or : 158341 = P.p ∨ 158341 ∈ S := step_or_S_ell_k2 P hm h43_m pr_158341_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h239_m : 239 ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h2591_m pr_239_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h245561_or : 245561 = P.p ∨ 245561 ∈ S := step_or_S_ell_k2 P hm h239_m pr_245561_k2 (by decide) (by decide) (by decide : 7 ∣ 35) (by decide) (by decide) (by decide)
  have h292661_or : 292661 = P.p ∨ 292661 ∈ S := step_or_S_ell_k2 P hm h211_m pr_292661_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  have h299861_or : 299861 = P.p ∨ 299861 ∈ S := step_or_S_ell_k2 P hm h883_m pr_299861_k2 (by decide) (by decide) (by decide : 5 ∣ 35) (by decide) (by decide) (by decide)
  let L : List ℕ := [11, 31, 41, 61, 71, 101, 131, 151, 191, 211, 311, 491, 521, 631, 701, 911, 1051, 1361, 1511, 1871, 2221, 2591, 3221, 7841, 13001, 15401, 17351, 19531, 46601, 92401, 101221, 158341, 184511, 245561, 292661, 299861]
  have hL_sub : L.toFinset.erase P.p ⊆ S := by
    intro x hx; rw [Finset.mem_erase, List.mem_toFinset] at hx
    rcases hx with ⟨hne, hmem⟩
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h11_S
    · exact h31_S
    · exact h41_or.resolve_left hne
    · exact h61_or.resolve_left hne
    · exact h71_S
    · exact h101_or.resolve_left hne
    · exact h131_S
    · exact h151_S
    · exact h191_S
    · exact h211_S
    · exact h311_S
    · exact h491_S
    · exact h521_or.resolve_left hne
    · exact h631_S
    · exact h701_or.resolve_left hne
    · exact h911_S
    · exact h1051_S
    · exact h1361_or.resolve_left hne
    · exact h1511_S
    · exact h1871_S
    · exact h2221_or.resolve_left hne
    · exact h2591_S
    · exact h3221_or.resolve_left hne
    · exact h7841_or.resolve_left hne
    · exact h13001_or.resolve_left hne
    · exact h15401_or.resolve_left hne
    · exact h17351_S
    · exact h19531_S
    · exact h46601_or.resolve_left hne
    · exact h92401_or.resolve_left hne
    · exact h101221_or.resolve_left hne
    · exact h158341_or.resolve_left hne
    · exact h184511_S
    · exact h245561_or.resolve_left hne
    · exact h292661_or.resolve_left hne
    · exact h299861_or.resolve_left hne
  have hcard_ge : 35 ≤ S.card := by
    have hL_card : L.toFinset.card = 36 := by rw [List.toFinset_card_of_nodup (by decide : L.Nodup)]; rfl
    have her := Finset.pred_card_le_card_erase (s := L.toFinset) (a := P.p)
    exact le_trans (by omega) (Finset.card_le_card hL_sub)
  omega

/-! ### Bloc 3 — Filtre anti-*spoof* (`100 % ℕ`) -/

/-- **Thm 8 (Filtre anti-*spoof* `descartesSpoof` & témoins exacts `T23`)** : -/
theorem descartesSpoof_kanold_uniform_exponents_v2_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    ¬ Nat.Prime 22021 ∧
    ¬ (5 ∣ (spoofValue descartesSpoof).natAbs) ∧
    ¬ (23 ∣ (spoofValue descartesSpoof).natAbs) ∧
    (Nat.Prime 1093 ∧ Nat.Prime 368089 ∧ 1093 % 7 = 1 ∧ 368089 % 7 = 1) ∧
    (Nat.Prime 292661 ∧ Nat.Prime 307189 ∧ Nat.Prime 293459 ∧ Nat.Prime 299861) := by
  have h1 := descartesSpoof_kanold_uniform_exponents_filter
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2.1,
    ⟨pr_1093_k2, pr_368089_k2, by decide, by decide⟩,
    ⟨pr_292661_k2, pr_307189_k2, pr_293459_k2, pr_299861_k2⟩⟩

end Strategy.Proofs
