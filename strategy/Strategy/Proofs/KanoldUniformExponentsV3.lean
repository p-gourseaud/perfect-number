module

public import Strategy.Proofs.KanoldUniformExponentsV2
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Certificats de primalité & moteur zéro-branchement (`100 % ℕ`) -/

private lemma pr_3_k3 : Nat.Prime 3 := by norm_num
private lemma pr_5_k3 : Nat.Prime 5 := by norm_num
private lemma pr_7_k3 : Nat.Prime 7 := by norm_num
private lemma pr_11_k3 : Nat.Prime 11 := by norm_num
private lemma pr_13_k3 : Nat.Prime 13 := by norm_num
private lemma pr_17_k3 : Nat.Prime 17 := by norm_num
private lemma pr_19_k3 : Nat.Prime 19 := by norm_num
private lemma pr_23_k3 : Nat.Prime 23 := by norm_num
private lemma pr_31_k3 : Nat.Prime 31 := by norm_num
private lemma pr_37_k3 : Nat.Prime 37 := by norm_num
private lemma pr_41_k3 : Nat.Prime 41 := by norm_num
private lemma pr_43_k3 : Nat.Prime 43 := by norm_num
private lemma pr_47_k3 : Nat.Prime 47 := by norm_num
private lemma pr_61_k3 : Nat.Prime 61 := by norm_num
private lemma pr_67_k3 : Nat.Prime 67 := by norm_num
private lemma pr_71_k3 : Nat.Prime 71 := by norm_num
private lemma pr_73_k3 : Nat.Prime 73 := by norm_num
private lemma pr_79_k3 : Nat.Prime 79 := by norm_num
private lemma pr_97_k3 : Nat.Prime 97 := by norm_num
private lemma pr_101_k3 : Nat.Prime 101 := by norm_num
private lemma pr_103_k3 : Nat.Prime 103 := by norm_num
private lemma pr_109_k3 : Nat.Prime 109 := by norm_num
private lemma pr_127_k3 : Nat.Prime 127 := by norm_num
private lemma pr_131_k3 : Nat.Prime 131 := by norm_num
private lemma pr_139_k3 : Nat.Prime 139 := by norm_num
private lemma pr_151_k3 : Nat.Prime 151 := by norm_num
private lemma pr_157_k3 : Nat.Prime 157 := by norm_num
private lemma pr_163_k3 : Nat.Prime 163 := by norm_num
private lemma pr_181_k3 : Nat.Prime 181 := by norm_num
private lemma pr_199_k3 : Nat.Prime 199 := by norm_num
private lemma pr_211_k3 : Nat.Prime 211 := by norm_num
private lemma pr_229_k3 : Nat.Prime 229 := by norm_num
private lemma pr_251_k3 : Nat.Prime 251 := by norm_num
private lemma pr_271_k3 : Nat.Prime 271 := by norm_num
private lemma pr_277_k3 : Nat.Prime 277 := by norm_num
private lemma pr_307_k3 : Nat.Prime 307 := by norm_num
private lemma pr_313_k3 : Nat.Prime 313 := by norm_num
private lemma pr_331_k3 : Nat.Prime 331 := by norm_num
private lemma pr_337_k3 : Nat.Prime 337 := by norm_num
private lemma pr_379_k3 : Nat.Prime 379 := by norm_num
private lemma pr_397_k3 : Nat.Prime 397 := by norm_num
private lemma pr_401_k3 : Nat.Prime 401 := by norm_num
private lemma pr_409_k3 : Nat.Prime 409 := by norm_num
private lemma pr_433_k3 : Nat.Prime 433 := by norm_num
private lemma pr_463_k3 : Nat.Prime 463 := by norm_num
private lemma pr_499_k3 : Nat.Prime 499 := by norm_num
private lemma pr_523_k3 : Nat.Prime 523 := by norm_num
private lemma pr_577_k3 : Nat.Prime 577 := by norm_num
private lemma pr_599_k3 : Nat.Prime 599 := by norm_num
private lemma pr_601_k3 : Nat.Prime 601 := by norm_num
private lemma pr_607_k3 : Nat.Prime 607 := by norm_num
private lemma pr_613_k3 : Nat.Prime 613 := by norm_num
private lemma pr_631_k3 : Nat.Prime 631 := by norm_num
private lemma pr_647_k3 : Nat.Prime 647 := by norm_num
private lemma pr_661_k3 : Nat.Prime 661 := by norm_num
private lemma pr_691_k3 : Nat.Prime 691 := by norm_num
private lemma pr_733_k3 : Nat.Prime 733 := by norm_num
private lemma pr_751_k3 : Nat.Prime 751 := by norm_num
private lemma pr_757_k3 : Nat.Prime 757 := by norm_num
private lemma pr_787_k3 : Nat.Prime 787 := by norm_num
private lemma pr_829_k3 : Nat.Prime 829 := by norm_num
private lemma pr_919_k3 : Nat.Prime 919 := by norm_num
private lemma pr_967_k3 : Nat.Prime 967 := by norm_num
private lemma pr_991_k3 : Nat.Prime 991 := by norm_num
private lemma pr_1009_k3 : Nat.Prime 1009 := by norm_num
private lemma pr_1063_k3 : Nat.Prime 1063 := by norm_num
private lemma pr_1093_k3 : Nat.Prime 1093 := by norm_num
private lemma pr_1123_k3 : Nat.Prime 1123 := by norm_num
private lemma pr_1151_k3 : Nat.Prime 1151 := by norm_num
private lemma pr_1327_k3 : Nat.Prime 1327 := by norm_num
private lemma pr_1361_k3 : Nat.Prime 1361 := by norm_num
private lemma pr_1453_k3 : Nat.Prime 1453 := by norm_num
private lemma pr_1657_k3 : Nat.Prime 1657 := by norm_num
private lemma pr_1699_k3 : Nat.Prime 1699 := by norm_num
private lemma pr_1783_k3 : Nat.Prime 1783 := by norm_num
private lemma pr_1871_k3 : Nat.Prime 1871 := by norm_num
private lemma pr_1873_k3 : Nat.Prime 1873 := by norm_num
private lemma pr_1933_k3 : Nat.Prime 1933 := by norm_num
private lemma pr_1987_k3 : Nat.Prime 1987 := by norm_num
private lemma pr_2113_k3 : Nat.Prime 2113 := by norm_num
private lemma pr_2143_k3 : Nat.Prime 2143 := by norm_num
private lemma pr_2179_k3 : Nat.Prime 2179 := by norm_num
private lemma pr_2221_k3 : Nat.Prime 2221 := by norm_num
private lemma pr_2251_k3 : Nat.Prime 2251 := by norm_num
private lemma pr_2347_k3 : Nat.Prime 2347 := by norm_num
private lemma pr_2351_k3 : Nat.Prime 2351 := by norm_num
private lemma pr_2377_k3 : Nat.Prime 2377 := by norm_num
private lemma pr_2389_k3 : Nat.Prime 2389 := by norm_num
private lemma pr_2423_k3 : Nat.Prime 2423 := by norm_num
private lemma pr_2551_k3 : Nat.Prime 2551 := by norm_num
private lemma pr_2707_k3 : Nat.Prime 2707 := by norm_num
private lemma pr_2857_k3 : Nat.Prime 2857 := by norm_num
private lemma pr_2971_k3 : Nat.Prime 2971 := by norm_num
private lemma pr_3001_k3 : Nat.Prime 3001 := by norm_num
private lemma pr_3037_k3 : Nat.Prime 3037 := by norm_num
private lemma pr_3083_k3 : Nat.Prime 3083 := by norm_num
private lemma pr_3163_k3 : Nat.Prime 3163 := by norm_num
private lemma pr_3187_k3 : Nat.Prime 3187 := by norm_num
private lemma pr_3221_k3 : Nat.Prime 3221 := by norm_num
private lemma pr_3251_k3 : Nat.Prime 3251 := by norm_num
private lemma pr_3313_k3 : Nat.Prime 3313 := by norm_num
private lemma pr_3571_k3 : Nat.Prime 3571 := by norm_num
private lemma pr_3631_k3 : Nat.Prime 3631 := by norm_num
private lemma pr_3673_k3 : Nat.Prime 3673 := by norm_num
private lemma pr_3851_k3 : Nat.Prime 3851 := by norm_num
private lemma pr_4001_k3 : Nat.Prime 4001 := by norm_num
private lemma pr_4129_k3 : Nat.Prime 4129 := by norm_num
private lemma pr_4201_k3 : Nat.Prime 4201 := by norm_num
private lemma pr_4657_k3 : Nat.Prime 4657 := by norm_num
private lemma pr_4831_k3 : Nat.Prime 4831 := by norm_num
private lemma pr_4951_k3 : Nat.Prime 4951 := by norm_num
private lemma pr_5233_k3 : Nat.Prime 5233 := by norm_num
private lemma pr_5419_k3 : Nat.Prime 5419 := by norm_num
private lemma pr_5479_k3 : Nat.Prime 5479 := by norm_num
private lemma pr_5521_k3 : Nat.Prime 5521 := by norm_num
private lemma pr_5527_k3 : Nat.Prime 5527 := by norm_num
private lemma pr_5659_k3 : Nat.Prime 5659 := by norm_num
private lemma pr_5839_k3 : Nat.Prime 5839 := by norm_num
private lemma pr_6211_k3 : Nat.Prime 6211 := by norm_num
private lemma pr_6529_k3 : Nat.Prime 6529 := by norm_num
private lemma pr_7001_k3 : Nat.Prime 7001 := by norm_num
private lemma pr_7027_k3 : Nat.Prime 7027 := by norm_num
private lemma pr_7591_k3 : Nat.Prime 7591 := by norm_num
private lemma pr_8053_k3 : Nat.Prime 8053 := by norm_num
private lemma pr_8389_k3 : Nat.Prime 8389 := by norm_num
private lemma pr_8863_k3 : Nat.Prime 8863 := by norm_num
private lemma pr_8971_k3 : Nat.Prime 8971 := by norm_num
private lemma pr_9109_k3 : Nat.Prime 9109 := by norm_num
private lemma pr_10429_k3 : Nat.Prime 10429 := by norm_num
private lemma pr_10501_k3 : Nat.Prime 10501 := by norm_num
private lemma pr_10903_k3 : Nat.Prime 10903 := by norm_num
private lemma pr_12043_k3 : Nat.Prime 12043 := by norm_num
private lemma pr_12853_k3 : Nat.Prime 12853 := by norm_num
private lemma pr_12973_k3 : Nat.Prime 12973 := by norm_num
private lemma pr_13267_k3 : Nat.Prime 13267 := by norm_num
private lemma pr_14051_k3 : Nat.Prime 14051 := by norm_num
private lemma pr_14143_k3 : Nat.Prime 14143 := by norm_num
private lemma pr_15607_k3 : Nat.Prime 15607 := by norm_num
private lemma pr_17351_k3 : Nat.Prime 17351 := by norm_num
private lemma pr_17389_k3 : Nat.Prime 17389 := by norm_num
private lemma pr_18217_k3 : Nat.Prime 18217 := by norm_num
private lemma pr_19207_k3 : Nat.Prime 19207 := by norm_num
private lemma pr_19801_k3 : Nat.Prime 19801 := by norm_num
private lemma pr_20149_k3 : Nat.Prime 20149 := by norm_num
private lemma pr_21943_k3 : Nat.Prime 21943 := by norm_num
private lemma pr_23767_k3 : Nat.Prime 23767 := by norm_num
private lemma pr_24151_k3 : Nat.Prime 24151 := by norm_num
private lemma pr_24379_k3 : Nat.Prime 24379 := by norm_num
private lemma pr_25087_k3 : Nat.Prime 25087 := by norm_num
private lemma pr_26497_k3 : Nat.Prime 26497 := by norm_num
private lemma pr_27919_k3 : Nat.Prime 27919 := by norm_num
private lemma pr_29989_k3 : Nat.Prime 29989 := by norm_num
private lemma pr_32401_k3 : Nat.Prime 32401 := by norm_num
private lemma pr_32707_k3 : Nat.Prime 32707 := by norm_num
private lemma pr_32971_k3 : Nat.Prime 32971 := by norm_num
private lemma pr_33013_k3 : Nat.Prime 33013 := by norm_num
private lemma pr_34511_k3 : Nat.Prime 34511 := by norm_num
private lemma pr_35617_k3 : Nat.Prime 35617 := by norm_num
private lemma pr_38557_k3 : Nat.Prime 38557 := by norm_num
private lemma pr_42349_k3 : Nat.Prime 42349 := by norm_num
private lemma pr_45319_k3 : Nat.Prime 45319 := by norm_num
private lemma pr_46061_k3 : Nat.Prime 46061 := by norm_num
private lemma pr_47501_k3 : Nat.Prime 47501 := by norm_num
private lemma pr_47737_k3 : Nat.Prime 47737 := by norm_num
private lemma pr_47951_k3 : Nat.Prime 47951 := by norm_num
private lemma pr_48907_k3 : Nat.Prime 48907 := by norm_num
private lemma pr_51343_k3 : Nat.Prime 51343 := by norm_num
private lemma pr_51613_k3 : Nat.Prime 51613 := by norm_num
private lemma pr_54367_k3 : Nat.Prime 54367 := by norm_num
private lemma pr_62731_k3 : Nat.Prime 62731 := by norm_num
private lemma pr_72727_k3 : Nat.Prime 72727 := by norm_num
private lemma pr_77419_k3 : Nat.Prime 77419 := by norm_num
private lemma pr_82171_k3 : Nat.Prime 82171 := by norm_num
private lemma pr_84559_k3 : Nat.Prime 84559 := by norm_num
private lemma pr_86353_k3 : Nat.Prime 86353 := by norm_num
private lemma pr_89563_k3 : Nat.Prime 89563 := by norm_num
private lemma pr_91771_k3 : Nat.Prime 91771 := by norm_num
private lemma pr_96911_k3 : Nat.Prime 96911 := by norm_num
private lemma pr_104281_k3 : Nat.Prime 104281 := by norm_num
private lemma pr_104743_k3 : Nat.Prime 104743 := by norm_num
private lemma pr_107101_k3 : Nat.Prime 107101 := by norm_num
private lemma pr_120851_k3 : Nat.Prime 120851 := by norm_num
private lemma pr_121309_k3 : Nat.Prime 121309 := by norm_num
private lemma pr_125731_k3 : Nat.Prime 125731 := by norm_num
private lemma pr_129001_k3 : Nat.Prime 129001 := by norm_num
private lemma pr_135559_k3 : Nat.Prime 135559 := by norm_num
private lemma pr_136483_k3 : Nat.Prime 136483 := by norm_num
private lemma pr_146833_k3 : Nat.Prime 146833 := by norm_num
private lemma pr_162709_k3 : Nat.Prime 162709 := by norm_num
private lemma pr_170081_k3 : Nat.Prime 170081 := by norm_num
private lemma pr_173647_k3 : Nat.Prime 173647 := by norm_num
private lemma pr_189463_k3 : Nat.Prime 189463 := by norm_num
private lemma pr_280001_k3 : Nat.Prime 280001 := by norm_num
private lemma pr_292661_k3 : Nat.Prime 292661 := by norm_num
private lemma pr_293459_k3 : Nat.Prime 293459 := by norm_num
private lemma pr_300961_k3 : Nat.Prime 300961 := by norm_num
private lemma pr_305771_k3 : Nat.Prime 305771 := by norm_num

private lemma m_pos_k3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private lemma sigma_pp_pos_k3 {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private lemma sigma_m_sq_ne_zero_k3 {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ≠ 0 := by
  rw [P.hsigma_m]
  exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)).ne'

private lemma sigma_m_sq_dvd_two_mul_k3 {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ∣ 2 * n := by
  rw [P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  exact ⟨2 * P.s * P.v ^ 2, by ring⟩

private lemma sigma_m_sq_eq_prod_k3 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_k3 P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private lemma prime_dvd_two_mul_n_mem_or_eq_p_k3 {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ 2 * n) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hr_dvd_n : r ∣ n := by
    rcases hr.dvd_mul.mp hdvd with hr2 | hrn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
    · exact hrn
  rw [P.hn_eq] at hr_dvd_n
  rcases hr.dvd_mul.mp hr_dvd_n with hrp | hrm2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos_k3 P).ne'⟩)

private lemma mem_m_of_dvd_two_mul_n_mod_four_three_k3 {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hmod : r % 4 = 3) (hdvd : r ∣ 2 * n) : r ∈ P.m.primeFactors := by
  rcases prime_dvd_two_mul_n_mem_or_eq_p_k3 P hr (by omega) hdvd with hEq | hmem
  · exfalso; have := P.hp4; omega
  · exact hmem

private lemma factorization_two_mul_n_eq_two_mul_m_k3 {n q : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (hq_ne2 : q ≠ 2) (hq_nep : q ≠ P.p) :
    (2 * n).factorization q = 2 * P.m.factorization q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : P.m ≠ 0 := (m_pos_k3 P).ne'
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

private lemma prime_dvd_sigma_of_powMod_k3 {q e d r : ℕ} (hq : q.Prime) (hr : r.Prime)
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

private lemma step_n_of_powMod_k3 {n e q d r : ℕ} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hq_p := Nat.prime_of_mem_primeFactors hq_m
  have hr_σ : r ∣ σ 1 (q ^ (2 * e)) := prime_dvd_sigma_of_powMod_k3 hq_p hr hd_dvd hd_lt hpow hmod1
  have hσ_dvd : σ 1 (q ^ (2 * e)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_prod_k3 P, ← hm q hq_m]
    exact Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ (2 * P.m.factorization x))) hq_m
  exact prime_dvd_two_mul_n_mem_or_eq_p_k3 P hr hr_ne2 (dvd_trans hr_σ (dvd_trans hσ_dvd (sigma_m_sq_dvd_two_mul_k3 P)))

private lemma step_m_of_powMod_k3 {n e q d r : ℕ} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr3 : r % 4 = 3)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r ∈ P.m.primeFactors := by
  rcases step_n_of_powMod_k3 P hm hq_m hr (by omega) hd_dvd hd_lt hpow hmod1 with hEq | hmem
  · exfalso; have := P.hp4; omega
  · exact hmem

private lemma prime_pow_dvd_sigma_of_mod_one_k3 {q e ℓ a : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime)
    (hℓa_dvd : ℓ ^ a ∣ 2 * e + 1) (hq1 : q % ℓ = 1) : ℓ ^ a ∣ σ 1 (q ^ (2 * e)) := by
  induction a generalizing e with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    obtain ⟨t, ht⟩ := hℓa_dvd
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · rw [mul_zero] at ht; omega
      · exact hpos
    have hℓ_odd : Odd ℓ := by
      rcases hℓ.eq_two_or_odd with rfl | hodd
      · exfalso
        have h2 : 2 ∣ 2 * e + 1 := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) ⟨t, ht⟩
        omega
      · exact Nat.odd_iff.mpr hodd
    have hℓt_odd : Odd (ℓ ^ k * t) := by
      rcases Nat.even_or_odd (ℓ ^ k * t) with ⟨m, hm⟩ | hodd
      · exfalso
        have h2 : 2 ∣ 2 * e + 1 := by
          rw [ht, pow_succ', mul_assoc, hm]; exact ⟨ℓ * m, by ring⟩
        omega
      · exact hodd
    obtain ⟨e', he'⟩ := hℓt_odd
    have hdiv_step : σ 1 (q ^ (2 * e')) * (∑ j ∈ Finset.range ℓ, (q ^ (2 * e' + 1)) ^ j) = σ 1 (q ^ (2 * e)) := by
      have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
      apply Nat.eq_of_mul_eq_mul_left hq1_pos
      have h1 := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
      have h2 := one_add_pred_mul_sigma_one_prime_pow hq (2 * e')
      have hmul_sum : ((q : ℤ) ^ (2 * e' + 1) - 1) * (∑ j ∈ Finset.range ℓ, ((q : ℤ) ^ (2 * e' + 1)) ^ j) =
          ((q : ℤ) ^ (2 * e' + 1)) ^ ℓ - 1 := by
        simpa only [mul_comm] using geom_sum_mul ((q : ℤ) ^ (2 * e' + 1)) ℓ
      have h2e_eq : (2 * e' + 1) * ℓ = 2 * e + 1 := by
        rw [ht, pow_succ', mul_assoc, he']; ring
      have h1Z : ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ (2 * e)) : ℤ) = (q : ℤ) ^ (2 * e + 1) - 1 := by
        zify [hq.one_le] at h1 ⊢; linarith
      have h2Z : ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ (2 * e')) : ℤ) = (q : ℤ) ^ (2 * e' + 1) - 1 := by
        zify [hq.one_le] at h2 ⊢; linarith
      have hcast : ((q - 1 : ℕ) : ℤ) * ((σ 1 (q ^ (2 * e')) * ∑ j ∈ Finset.range ℓ, (q ^ (2 * e' + 1)) ^ j : ℕ) : ℤ) =
          ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ (2 * e)) : ℤ) := by
        push_cast
        rw [← mul_assoc, h2Z, h1Z, ← h2e_eq, pow_mul]
        exact hmul_sum
      exact_mod_cast hcast
    have hℓ_dvd_sum : ℓ ∣ ∑ j ∈ Finset.range ℓ, (q ^ (2 * e' + 1)) ^ j := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Finset.sum_nat_mod]
      have hterm : ∀ j ∈ Finset.range ℓ, (q ^ (2 * e' + 1)) ^ j % ℓ = 1 := fun j _ ↦ by
        rw [Nat.pow_mod, Nat.pow_mod q, hq1, one_pow, Nat.mod_eq_of_lt hℓ.one_lt, one_pow,
          Nat.mod_eq_of_lt hℓ.one_lt]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.mod_self]
    have hih : ℓ ^ k ∣ σ 1 (q ^ (2 * e')) := ih ⟨t, by omega⟩
    rw [← hdiv_step, pow_succ]
    exact mul_dvd_mul hih hℓ_dvd_sum

private lemma contra_of_S_ell_pow_k3 {n e ℓ a : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = e)
    (hℓ_pr : ℓ.Prime) (hℓ_ne2 : ℓ ≠ 2) (hℓ_m : ℓ ∈ P.m.primeFactors)
    (ha_pos : 1 ≤ a) (hℓa_dvd : ℓ ^ a ∣ 2 * e + 1)
    (L : Finset ℕ) (hL_sub : ∀ r ∈ L, r = P.p ∨ r ∈ P.m.primeFactors)
    (hL_mod : ∀ r ∈ L, r % ℓ = 1) (hL_card : 2 * e / a + 2 ≤ L.card) : False := by
  have hℓ_nep : ℓ ≠ P.p := fun hEq ↦ by
    have h1 : P.p ∣ P.m := hEq ▸ Nat.dvd_of_mem_primeFactors hℓ_m
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h1)
  set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)
  have hS_card_le : a * S.card ≤ 2 * e := by
    have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * e)) := by
      rw [sigma_m_sq_eq_prod_k3 P]
      exact Finset.prod_congr rfl fun q hq ↦ by rw [hm q hq]
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization ℓ =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * e))).factorization ℓ := by
      rw [hσm_prod, Nat.factorization_prod_apply fun q hq ↦
        (sigma_pp_pos_k3 (Nat.prime_of_mem_primeFactors hq) (2 * e)).ne']
    have hcard_le : a * S.card ≤ ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * e))).factorization ℓ := by
      have h1 : a * S.card ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * e))).factorization ℓ := by
        calc a * S.card = ∑ _q ∈ S, a := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * e))).factorization ℓ := by
                refine Finset.sum_le_sum fun q hq ↦ ?_
                rw [Finset.mem_filter] at hq
                have hq_pr := Nat.prime_of_mem_primeFactors hq.1
                exact (hℓ_pr.pow_dvd_iff_le_factorization (sigma_pp_pos_k3 hq_pr (2 * e)).ne').mp
                  (prime_pow_dvd_sigma_of_mod_one_k3 hq_pr hℓ_pr hℓa_dvd hq.2)
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization ℓ ≤ (2 * n).factorization ℓ :=
      (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_k3 P) (by have := hperf.2; omega)).mpr
        (sigma_m_sq_dvd_two_mul_k3 P) ℓ
    have h2n_ℓ : (2 * n).factorization ℓ = 2 * e := by
      rw [factorization_two_mul_n_eq_two_mul_m_k3 hperf P hℓ_pr hℓ_ne2 hℓ_nep, hm ℓ hℓ_m]
    omega
  have hsub : L.erase P.p ⊆ S := by
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hne, hrL⟩
    exact Finset.mem_filter.mpr ⟨(hL_sub r hrL).resolve_left hne, hL_mod r hrL⟩
  have h1 : L.card - 1 ≤ (L.erase P.p).card := Finset.pred_card_le_card_erase
  have h2 : (L.erase P.p).card ≤ S.card := Finset.card_le_card hsub
  have h3 : S.card ≤ 2 * e / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact hS_card_le)
  omega

private lemma contra_of_S_ell_pow_list_k3 {n e ℓ a : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = e)
    (hℓ_pr : ℓ.Prime) (hℓ_ne2 : ℓ ≠ 2) (hℓ_m : ℓ ∈ P.m.primeFactors)
    (ha_pos : 1 ≤ a) (hℓa_dvd : ℓ ^ a ∣ 2 * e + 1)
    (L : List ℕ) (hL_nd : L.Nodup) (hL_sub : ∀ r ∈ L, r = P.p ∨ r ∈ P.m.primeFactors)
    (hL_mod : ∀ r ∈ L, r % ℓ = 1) (hL_len : 2 * e / a + 2 ≤ L.length) : False := by
  refine contra_of_S_ell_pow_k3 hperf P hm hℓ_pr hℓ_ne2 hℓ_m ha_pos hℓa_dvd L.toFinset
    (fun r hr ↦ hL_sub r (List.mem_toFinset.mp hr))
    (fun r hr ↦ hL_mod r (List.mem_toFinset.mp hr)) ?_
  rw [List.toFinset_card_of_nodup hL_nd]; exact hL_len

/-! ### Bloc 1 — Trois nouvelles classes infinies (`mod 35 = 17`, `mod 25 = 12`, `mod 51 = 25`) -/

/-- **[Bloc 1 — Thm 1 (`mod 35 = 17`)]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17`,
alors `5, 7, 11, 43, 71 ∈ P.m.primeFactors` (renforçant `T23` qui ne donnait que `5 ∈ P.m.primeFactors`). -/
theorem five_seven_eleven_fortythree_seventyone_mem_m_of_all_mod_thirtyfive_eq_seventeen
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17) :
    5 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧
    43 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors := by
  have h5_m := (five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen n hodd hperf P hm).1
  have h5_mod : 5 ∣ 2 * P.m.factorization 5 + 1 := by have := hm 5 h5_m; omega
  have h11_m : 11 ∈ P.m.primeFactors := by
    have h1 : 11 ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) :=
      prime_dvd_sigma_of_powMod_k3 pr_5_k3 pr_11_k3 h5_mod (by decide) (by decide) (by decide)
    have h2 : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h5_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_11_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h71_m : 71 ∈ P.m.primeFactors := by
    have h1 : 71 ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) :=
      prime_dvd_sigma_of_powMod_k3 pr_5_k3 pr_71_k3 h5_mod (by decide) (by decide) (by decide)
    have h2 : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h5_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_71_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h11_mod7 : 7 ∣ 2 * P.m.factorization 11 + 1 := by have := hm 11 h11_m; omega
  have h43_m : 43 ∈ P.m.primeFactors := by
    have h1 : 43 ∣ σ 1 (11 ^ (2 * P.m.factorization 11)) :=
      prime_dvd_sigma_of_powMod_k3 pr_11_k3 pr_43_k3 h11_mod7 (by decide) (by decide) (by decide)
    have h2 : σ 1 (11 ^ (2 * P.m.factorization 11)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h11_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_43_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h43_mod7 : 7 ∣ 2 * P.m.factorization 43 + 1 := by have := hm 43 h43_m; omega
  have h7_m : 7 ∈ P.m.primeFactors := by
    have h1 : 7 ∣ σ 1 (43 ^ (2 * P.m.factorization 43)) := by
      have h1p : 7 ^ 1 ∣ σ 1 (43 ^ (2 * P.m.factorization 43)) :=
        prime_pow_dvd_sigma_of_mod_one_k3 pr_43_k3 pr_7_k3 (by rwa [pow_one]) (by decide)
      rwa [pow_one] at h1p
    have h2 : σ 1 (43 ^ (2 * P.m.factorization 43)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h43_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_7_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  exact ⟨h5_m, h7_m, h11_m, h43_m, h71_m⟩

/-- **[Bloc 1 — Thm 2 (`mod 25 = 12` & `2e+1 = 5^w`)]** :
1. Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 25 = 12`, alors `5 ∣ n` et
   `5 ∈ P.m.primeFactors → 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors` ;
2. Si `∀ q ∈ P.m.primeFactors, ∃ w, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 5 ^ w`, alors
   `5 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors ∧ P.p ≠ 5`. -/
theorem five_eleven_seventyone_mem_m_of_all_mod_twentyfive_eq_twelve
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 25 = 12) →
      5 ∣ n ∧ (5 ∈ P.m.primeFactors → 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors)) ∧
    ((∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 5 ^ w) →
      5 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors ∧ P.p ≠ 5) := by
  have hchain : ∀ (h5_m : 5 ∈ P.m.primeFactors), 5 ∣ 2 * P.m.factorization 5 + 1 →
      11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors := by
    intro h5_m h5_mod
    have h11_m : 11 ∈ P.m.primeFactors := by
      have h1 : 11 ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) :=
        prime_dvd_sigma_of_powMod_k3 pr_5_k3 pr_11_k3 h5_mod (by decide) (by decide) (by decide)
      have h2 : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h5_m
      exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_11_k3 (by decide)
        (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
    have h71_m : 71 ∈ P.m.primeFactors := by
      have h1 : 71 ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) :=
        prime_dvd_sigma_of_powMod_k3 pr_5_k3 pr_71_k3 h5_mod (by decide) (by decide) (by decide)
      have h2 : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h5_m
      exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_71_k3 (by decide)
        (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
    exact ⟨h11_m, h71_m⟩
  refine ⟨fun hm ↦ ⟨five_dvd_of_all_m_factorization_mod_five_eq_two n hodd hperf P
      (fun q hq ↦ by have := hm q hq; omega),
      fun h5_m ↦ hchain h5_m (by have := hm 5 h5_m; omega)⟩, fun hpow ↦ ?_⟩
  obtain ⟨_, h5_m, hp5⟩ := mem_m_primeFactors_of_all_two_mul_e_add_one_eq_five_pow n hodd hperf P hpow
  obtain ⟨w, hw1, hw⟩ := hpow 5 h5_m
  have h5_mod : 5 ∣ 2 * P.m.factorization 5 + 1 := by rw [hw]; exact dvd_pow_self 5 (by omega)
  obtain ⟨h11_m, h71_m⟩ := hchain h5_m h5_mod
  exact ⟨h5_m, h11_m, h71_m, hp5⟩

/-- **[Bloc 1 — Thm 3 (`mod 51 = 25`)]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 51 = 25`,
alors `3, 1871, 34511 ∈ P.m.primeFactors ∧ 17 ∣ n`. -/
theorem three_1871_34511_mem_m_and_seventeen_dvd_of_all_mod_fiftyone_eq_twentyfive
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 51 = 25) :
    3 ∈ P.m.primeFactors ∧ 1871 ∈ P.m.primeFactors ∧ 34511 ∈ P.m.primeFactors ∧ 17 ∣ n := by
  have h3_dvd : 3 ∣ n := three_dvd_of_all_m_factorization_mod_three_eq_one n hodd hperf P
    (fun q hq ↦ by have := hm q hq; omega)
  have h3_m : 3 ∈ P.m.primeFactors :=
    mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_3_k3 (by decide) (dvd_mul_of_dvd_right h3_dvd 2)
  have h3_mod17 : 17 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
  have h1871_m : 1871 ∈ P.m.primeFactors := by
    have h1 : 1871 ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) :=
      prime_dvd_sigma_of_powMod_k3 pr_3_k3 pr_1871_k3 h3_mod17 (by decide) (by decide) (by decide)
    have h2 : σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h3_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_1871_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h34511_m : 34511 ∈ P.m.primeFactors := by
    have h1 : 34511 ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) :=
      prime_dvd_sigma_of_powMod_k3 pr_3_k3 pr_34511_k3 h3_mod17 (by decide) (by decide) (by decide)
    have h2 : σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h3_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_34511_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h1871_mod17 : 17 ∣ 2 * P.m.factorization 1871 + 1 := by have := hm 1871 h1871_m; omega
  have h17_n : 17 ∣ n := by
    have h1 : 17 ∣ σ 1 (1871 ^ (2 * P.m.factorization 1871)) := by
      have h1p : 17 ^ 1 ∣ σ 1 (1871 ^ (2 * P.m.factorization 1871)) :=
        prime_pow_dvd_sigma_of_mod_one_k3 pr_1871_k3 pr_17_k3 (by rwa [pow_one]) (by decide)
      rwa [pow_one] at h1p
    have h2 : σ 1 (1871 ^ (2 * P.m.factorization 1871)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h1871_m
    have h17_2n := dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P))
    exact (by decide : Nat.Coprime 17 2).dvd_of_dvd_mul_left h17_2n
  exact ⟨h3_m, h1871_m, h34511_m, h17_n⟩

/-! ### Bloc 2 — Cinq nouvelles contradictions uniformes zéro-branchement (`e_q ∈ {25, 31, 34, 49, 62}`) -/

/-- **[Bloc 2 — Thm 4 (`e_q = 25`, `M ^ 50`)]** : Contradiction uniforme complète zéro-branchement (`55` arêtes, `max_p = 135559`). -/
theorem no_odd_perfect_all_m_factorization_eq_twentyfive
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) : False := by
  have h3_dvd : 3 ∣ n := three_dvd_of_all_m_factorization_mod_three_eq_one n hodd hperf P (fun q hq ↦ by rw [hm q hq])
  have hm_3 : 3 ∈ P.m.primeFactors := mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_3_k3 (by decide) (dvd_mul_of_dvd_right h3_dvd 2)
  have hn_13 : 13 = P.p ∨ 13 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3 pr_13_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_1871 : 1871 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3 pr_1871_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hm_34511 : 34511 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3 pr_34511_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hn_12853 : 12853 = P.p ∨ 12853 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3 pr_12853_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hm_7 : 7 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1871 pr_7_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_157 : 157 = P.p ∨ 157 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_1871 pr_157_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_3187 : 3187 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1871 pr_3187_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_24379 : 24379 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1871 pr_24379_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hm_103 : 103 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1871 pr_103_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hm_19 : 19 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_34511 pr_19_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_31 : 31 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3187 pr_31_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_15607 : 15607 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3187 pr_15607_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_3571 : 3571 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_103 pr_3571_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_307 : 307 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_103 pr_307_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hm_127 : 127 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_19 pr_127_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_613 : 613 = P.p ∨ 613 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_19 pr_613_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hm_331 : 331 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_31 pr_331_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_139 : 139 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3571 pr_139_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_181 : 181 = P.p ∨ 181 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3571 pr_181_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_43 : 43 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_307 pr_43_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_733 : 733 = P.p ∨ 733 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_307 pr_733_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_2857 : 2857 = P.p ∨ 2857 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_307 pr_2857_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hm_23767 : 23767 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_307 pr_23767_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hm_5419 : 5419 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_127 pr_5419_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_5233 : 5233 = P.p ∨ 5233 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_331 pr_5233_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_499 : 499 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_139 pr_499_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_409 : 409 = P.p ∨ 409 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_139 pr_409_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hm_631 : 631 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_43 pr_631_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_647 : 647 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_43 pr_647_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hm_3163 : 3163 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_23767 pr_3163_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hm_62731 : 62731 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_23767 pr_62731_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hn_313 : 313 = P.p ∨ 313 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_5419 pr_313_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_1009 : 1009 = P.p ∨ 1009 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_5419 pr_1009_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_1327 : 1327 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_5419 pr_1327_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hm_2143 : 2143 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_5419 pr_2143_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hm_84559 : 84559 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_5419 pr_84559_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hn_109 : 109 = P.p ∨ 109 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_499 pr_109_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_3673 : 3673 = P.p ∨ 3673 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_499 pr_3673_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hm_54367 : 54367 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_499 pr_54367_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hn_433 : 433 = P.p ∨ 433 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_631 pr_433_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_2347 : 2347 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_631 pr_2347_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hm_211 : 211 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_647 pr_211_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_1987 : 1987 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_647 pr_1987_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_277 : 277 = P.p ∨ 277 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3163 pr_277_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_12043 : 12043 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3163 pr_12043_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_2551 : 2551 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3163 pr_2551_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hm_607 : 607 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_62731 pr_607_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_2221 : 2221 = P.p ∨ 2221 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_62731 pr_2221_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_2707 : 2707 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1327 pr_2707_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_6529 : 6529 = P.p ∨ 6529 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_1327 pr_6529_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hn_35617 : 35617 = P.p ∨ 35617 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_2143 pr_35617_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hm_919 : 919 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_2143 pr_919_k3 (by decide) (by decide : 17 ∣ 51) (by decide) (by decide) (by decide)
  have hm_135559 : 135559 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_2143 pr_135559_k3 (by decide) (by decide : 51 ∣ 51) (by decide) (by decide) (by decide)
  have hn_61 : 61 = P.p ∨ 61 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_84559 pr_61_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  have hn_4129 : 4129 = P.p ∨ 4129 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_84559 pr_4129_k3 (by decide) (by decide : 3 ∣ 51) (by decide) (by decide) (by decide)
  refine contra_of_S_ell_pow_list_k3 hperf P hm pr_3_k3 (by decide) hm_3 (by decide : 1 ≤ 1) (by decide : 3 ^ 1 ∣ 51) [7, 13, 19, 31, 43, 61, 103, 109, 127, 139, 157, 181, 211, 277, 307, 313, 331, 409, 433, 499, 607, 613, 631, 733, 919, 1009, 1327, 1987, 2143, 2221, 2347, 2551, 2707, 2857, 3163, 3187, 3571, 3673, 4129, 5233, 5419, 6529, 12043, 12853, 15607, 23767, 24379, 35617, 54367, 62731, 84559, 135559] (by decide) ?_ (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr hm_7
  · exact hn_13
  · exact Or.inr hm_19
  · exact Or.inr hm_31
  · exact Or.inr hm_43
  · exact hn_61
  · exact Or.inr hm_103
  · exact hn_109
  · exact Or.inr hm_127
  · exact Or.inr hm_139
  · exact hn_157
  · exact hn_181
  · exact Or.inr hm_211
  · exact hn_277
  · exact Or.inr hm_307
  · exact hn_313
  · exact Or.inr hm_331
  · exact hn_409
  · exact hn_433
  · exact Or.inr hm_499
  · exact Or.inr hm_607
  · exact hn_613
  · exact Or.inr hm_631
  · exact hn_733
  · exact Or.inr hm_919
  · exact hn_1009
  · exact Or.inr hm_1327
  · exact Or.inr hm_1987
  · exact Or.inr hm_2143
  · exact hn_2221
  · exact Or.inr hm_2347
  · exact Or.inr hm_2551
  · exact Or.inr hm_2707
  · exact hn_2857
  · exact Or.inr hm_3163
  · exact Or.inr hm_3187
  · exact Or.inr hm_3571
  · exact hn_3673
  · exact hn_4129
  · exact hn_5233
  · exact Or.inr hm_5419
  · exact hn_6529
  · exact Or.inr hm_12043
  · exact hn_12853
  · exact Or.inr hm_15607
  · exact Or.inr hm_23767
  · exact Or.inr hm_24379
  · exact hn_35617
  · exact Or.inr hm_54367
  · exact Or.inr hm_62731
  · exact Or.inr hm_84559
  · exact Or.inr hm_135559

/-- **[Bloc 2 — Thm 5 (`e_q = 31`, `M ^ 62`)]** : Contradiction uniforme complète zéro-branchement (`33` arêtes, `max_p = 189463`). -/
theorem no_odd_perfect_all_m_factorization_eq_thirtyone
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) : False := by
  have h37 := three_and_seven_mem_m_of_all_mod_twentyone_eq_ten n hodd hperf P (fun q hq ↦ by rw [hm q hq])
  have hm_3 : 3 ∈ P.m.primeFactors := h37.1
  have hm_7 : 7 ∈ P.m.primeFactors := h37.2
  have hn_13 : 13 = P.p ∨ 13 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3 pr_13_k3 (by decide) (by decide : 3 ∣ 63) (by decide) (by decide) (by decide)
  have hn_1093 : 1093 = P.p ∨ 1093 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3 pr_1093_k3 (by decide) (by decide : 7 ∣ 63) (by decide) (by decide) (by decide)
  have hn_757 : 757 = P.p ∨ 757 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3 pr_757_k3 (by decide) (by decide : 9 ∣ 63) (by decide) (by decide) (by decide)
  have hm_19 : 19 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_19_k3 (by decide) (by decide : 3 ∣ 63) (by decide) (by decide) (by decide)
  have hn_37 : 37 = P.p ∨ 37 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_7 pr_37_k3 (by decide) (by decide : 9 ∣ 63) (by decide) (by decide) (by decide)
  have hm_1063 : 1063 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_1063_k3 (by decide) (by decide : 9 ∣ 63) (by decide) (by decide) (by decide)
  have hm_127 : 127 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_19 pr_127_k3 (by decide) (by decide : 3 ∣ 63) (by decide) (by decide) (by decide)
  have hm_523 : 523 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_19 pr_523_k3 (by decide) (by decide : 9 ∣ 63) (by decide) (by decide) (by decide)
  have hn_29989 : 29989 = P.p ∨ 29989 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_19 pr_29989_k3 (by decide) (by decide : 9 ∣ 63) (by decide) (by decide) (by decide)
  have hn_337 : 337 = P.p ∨ 337 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_1063 pr_337_k3 (by decide) (by decide : 7 ∣ 63) (by decide) (by decide) (by decide)
  have hm_2423 : 2423 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1063 pr_2423_k3 (by decide) (by decide : 7 ∣ 63) (by decide) (by decide) (by decide)
  have hm_163 : 163 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1063 pr_163_k3 (by decide) (by decide : 9 ∣ 63) (by decide) (by decide) (by decide)
  have hm_43 : 43 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1063 pr_43_k3 (by decide) (by decide : 21 ∣ 63) (by decide) (by decide) (by decide)
  have hn_33013 : 33013 = P.p ∨ 33013 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_1063 pr_33013_k3 (by decide) (by decide : 21 ∣ 63) (by decide) (by decide) (by decide)
  have hm_5419 : 5419 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_127 pr_5419_k3 (by decide) (by decide : 3 ∣ 63) (by decide) (by decide) (by decide)
  have hn_86353 : 86353 = P.p ∨ 86353 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_127 pr_86353_k3 (by decide) (by decide : 7 ∣ 63) (by decide) (by decide) (by decide)
  have hn_162709 : 162709 = P.p ∨ 162709 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_127 pr_162709_k3 (by decide) (by decide : 7 ∣ 63) (by decide) (by decide) (by decide)
  have hm_2179 : 2179 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_127 pr_2179_k3 (by decide) (by decide : 9 ∣ 63) (by decide) (by decide) (by decide)
  have hm_631 : 631 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_127 pr_631_k3 (by decide) (by decide : 63 ∣ 63) (by decide) (by decide) (by decide)
  have hm_2143 : 2143 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_127 pr_2143_k3 (by decide) (by decide : 63 ∣ 63) (by decide) (by decide) (by decide)
  have hn_38557 : 38557 = P.p ∨ 38557 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_127 pr_38557_k3 (by decide) (by decide : 63 ∣ 63) (by decide) (by decide) (by decide)
  have hm_7027 : 7027 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_523 pr_7027_k3 (by decide) (by decide : 3 ∣ 63) (by decide) (by decide) (by decide)
  have hm_211 : 211 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_523 pr_211_k3 (by decide) (by decide : 21 ∣ 63) (by decide) (by decide) (by decide)
  have hn_4201 : 4201 = P.p ∨ 4201 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_523 pr_4201_k3 (by decide) (by decide : 21 ∣ 63) (by decide) (by decide) (by decide)
  have hm_8863 : 8863 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_523 pr_8863_k3 (by decide) (by decide : 21 ∣ 63) (by decide) (by decide) (by decide)
  have hm_31 : 31 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_2423 pr_31_k3 (by decide) (by decide : 3 ∣ 63) (by decide) (by decide) (by decide)
  have hm_189463 : 189463 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_2423 pr_189463_k3 (by decide) (by decide : 3 ∣ 63) (by decide) (by decide) (by decide)
  have hm_307 : 307 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_2423 pr_307_k3 (by decide) (by decide : 9 ∣ 63) (by decide) (by decide) (by decide)
  have hm_67 : 67 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_163 pr_67_k3 (by decide) (by decide : 3 ∣ 63) (by decide) (by decide) (by decide)
  have hm_463 : 463 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_163 pr_463_k3 (by decide) (by decide : 21 ∣ 63) (by decide) (by decide) (by decide)
  have hm_32971 : 32971 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_163 pr_32971_k3 (by decide) (by decide : 21 ∣ 63) (by decide) (by decide) (by decide)
  have hm_91771 : 91771 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_163 pr_91771_k3 (by decide) (by decide : 21 ∣ 63) (by decide) (by decide) (by decide)
  have hm_5839 : 5839 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_43 pr_5839_k3 (by decide) (by decide : 7 ∣ 63) (by decide) (by decide) (by decide)
  refine contra_of_S_ell_pow_list_k3 hperf P hm pr_3_k3 (by decide) hm_3 (by decide : 1 ≤ 2) (by decide : 3 ^ 2 ∣ 63) [7, 13, 19, 31, 37, 43, 67, 127, 163, 211, 307, 337, 463, 523, 631, 757, 1063, 1093, 2143, 2179, 4201, 5419, 5839, 7027, 8863, 29989, 32971, 33013, 38557, 86353, 91771, 162709, 189463] (by decide) ?_ (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr hm_7
  · exact hn_13
  · exact Or.inr hm_19
  · exact Or.inr hm_31
  · exact hn_37
  · exact Or.inr hm_43
  · exact Or.inr hm_67
  · exact Or.inr hm_127
  · exact Or.inr hm_163
  · exact Or.inr hm_211
  · exact Or.inr hm_307
  · exact hn_337
  · exact Or.inr hm_463
  · exact Or.inr hm_523
  · exact Or.inr hm_631
  · exact hn_757
  · exact Or.inr hm_1063
  · exact hn_1093
  · exact Or.inr hm_2143
  · exact Or.inr hm_2179
  · exact hn_4201
  · exact Or.inr hm_5419
  · exact Or.inr hm_5839
  · exact Or.inr hm_7027
  · exact Or.inr hm_8863
  · exact hn_29989
  · exact Or.inr hm_32971
  · exact hn_33013
  · exact hn_38557
  · exact hn_86353
  · exact Or.inr hm_91771
  · exact hn_162709
  · exact Or.inr hm_189463

/-- **[Bloc 2 — Thm 6 (`e_q = 34`, `M ^ 68`)]** : Contradiction uniforme complète zéro-branchement (`73` arêtes, `max_p = 146833`). -/
theorem no_odd_perfect_all_m_factorization_eq_thirtyfour
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) : False := by
  have h3_dvd : 3 ∣ n := three_dvd_of_all_m_factorization_mod_three_eq_one n hodd hperf P (fun q hq ↦ by rw [hm q hq])
  have hm_3 : 3 ∈ P.m.primeFactors := mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_3_k3 (by decide) (dvd_mul_of_dvd_right h3_dvd 2)
  have hn_13 : 13 = P.p ∨ 13 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3 pr_13_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_47 : 47 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3 pr_47_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hn_277 : 277 = P.p ∨ 277 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3 pr_277_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hn_37 : 37 = P.p ∨ 37 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_47 pr_37_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_61 : 61 = P.p ∨ 61 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_47 pr_61_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_139 : 139 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_47 pr_139_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hm_499 : 499 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_139 pr_499_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_7 : 7 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_499 pr_7_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_109 : 109 = P.p ∨ 109 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_499 pr_109_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_146833 : 146833 = P.p ∨ 146833 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_499 pr_146833_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_19 : 19 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_19_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_3083 : 3083 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_3083_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_127 : 127 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_19 pr_127_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_2347 : 2347 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_19 pr_2347_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_379 : 379 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3083 pr_379_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_25087 : 25087 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3083 pr_25087_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_26497 : 26497 = P.p ∨ 26497 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3083 pr_26497_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_77419 : 77419 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3083 pr_77419_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_5419 : 5419 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_127 pr_5419_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_136483 : 136483 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_127 pr_136483_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hn_397 : 397 = P.p ∨ 397 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_2347 pr_397_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_661 : 661 = P.p ∨ 661 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_2347 pr_661_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_691 : 691 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_2347 pr_691_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hm_787 : 787 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_379 pr_787_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_599 : 599 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_379 pr_599_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_67 : 67 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_25087 pr_67_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_97 : 97 = P.p ∨ 97 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_25087 pr_97_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_1699 : 1699 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_25087 pr_1699_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_829 : 829 = P.p ∨ 829 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_25087 pr_829_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hm_967 : 967 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_25087 pr_967_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hn_1657 : 1657 = P.p ∨ 1657 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_25087 pr_1657_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hn_181 : 181 = P.p ∨ 181 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_77419 pr_181_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_17389 : 17389 = P.p ∨ 17389 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_77419 pr_17389_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_7591 : 7591 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_77419 pr_7591_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hm_89563 : 89563 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_77419 pr_89563_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hm_31 : 31 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_5419 pr_31_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_313 : 313 = P.p ∨ 313 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_5419 pr_313_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_1009 : 1009 = P.p ∨ 1009 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_5419 pr_1009_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_5659 : 5659 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_5419 pr_5659_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hn_18217 : 18217 = P.p ∨ 18217 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_136483 pr_18217_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_6211 : 6211 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_136483 pr_6211_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hn_8389 : 8389 = P.p ∨ 8389 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_691 pr_8389_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_3037 : 3037 = P.p ∨ 3037 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_691 pr_3037_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hn_20149 : 20149 = P.p ∨ 20149 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_691 pr_20149_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hm_151 : 151 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_787 pr_151_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_4831 : 4831 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_787 pr_4831_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_51343 : 51343 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_599 pr_51343_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_72727 : 72727 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_67 pr_72727_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hn_2389 : 2389 = P.p ∨ 2389 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_1699 pr_2389_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_4657 : 4657 = P.p ∨ 4657 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_967 pr_4657_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_8971 : 8971 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_967 pr_8971_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hm_103 : 103 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_89563 pr_103_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_613 : 613 = P.p ∨ 613 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_89563 pr_613_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_42349 : 42349 = P.p ∨ 42349 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_89563 pr_42349_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_331 : 331 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_31 pr_331_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_10903 : 10903 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_6211 pr_10903_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hn_1093 : 1093 = P.p ∨ 1093 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_151 pr_1093_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_9109 : 9109 = P.p ∨ 9109 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_151 pr_9109_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hm_163 : 163 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_4831 pr_163_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_47737 : 47737 = P.p ∨ 47737 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_4831 pr_47737_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_199 : 199 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_72727 pr_199_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_229 : 229 = P.p ∨ 229 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_72727 pr_229_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_5527 : 5527 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_72727 pr_5527_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_271 : 271 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_8971 pr_271_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_14143 : 14143 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_8971 pr_14143_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_32707 : 32707 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_8971 pr_32707_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hn_51613 : 51613 = P.p ∨ 51613 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_8971 pr_51613_k3 (by decide) (by decide : 23 ∣ 69) (by decide) (by decide) (by decide)
  have hn_5521 : 5521 = P.p ∨ 5521 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_8971 pr_5521_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hm_3571 : 3571 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_103 pr_3571_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hn_1933 : 1933 = P.p ∨ 1933 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_103 pr_1933_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hn_12973 : 12973 = P.p ∨ 12973 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_103 pr_12973_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  have hn_5233 : 5233 = P.p ∨ 5233 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_331 pr_5233_k3 (by decide) (by decide : 3 ∣ 69) (by decide) (by decide) (by decide)
  have hm_21943 : 21943 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_331 pr_21943_k3 (by decide) (by decide : 69 ∣ 69) (by decide) (by decide) (by decide)
  refine contra_of_S_ell_pow_list_k3 hperf P hm pr_3_k3 (by decide) hm_3 (by decide : 1 ≤ 1) (by decide : 3 ^ 1 ∣ 69) [7, 13, 19, 31, 37, 61, 67, 97, 103, 109, 127, 139, 151, 163, 181, 199, 229, 271, 277, 313, 331, 379, 397, 499, 613, 661, 691, 787, 829, 967, 1009, 1093, 1657, 1699, 1933, 2347, 2389, 3037, 3571, 4657, 4831, 5233, 5419, 5521, 5527, 5659, 6211, 7591, 8389, 8971, 9109, 10903, 12973, 14143, 17389, 18217, 20149, 21943, 25087, 26497, 32707, 42349, 47737, 51343, 51613, 72727, 77419, 89563, 136483, 146833] (by decide) ?_ (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr hm_7
  · exact hn_13
  · exact Or.inr hm_19
  · exact Or.inr hm_31
  · exact hn_37
  · exact hn_61
  · exact Or.inr hm_67
  · exact hn_97
  · exact Or.inr hm_103
  · exact hn_109
  · exact Or.inr hm_127
  · exact Or.inr hm_139
  · exact Or.inr hm_151
  · exact Or.inr hm_163
  · exact hn_181
  · exact Or.inr hm_199
  · exact hn_229
  · exact Or.inr hm_271
  · exact hn_277
  · exact hn_313
  · exact Or.inr hm_331
  · exact Or.inr hm_379
  · exact hn_397
  · exact Or.inr hm_499
  · exact hn_613
  · exact hn_661
  · exact Or.inr hm_691
  · exact Or.inr hm_787
  · exact hn_829
  · exact Or.inr hm_967
  · exact hn_1009
  · exact hn_1093
  · exact hn_1657
  · exact Or.inr hm_1699
  · exact hn_1933
  · exact Or.inr hm_2347
  · exact hn_2389
  · exact hn_3037
  · exact Or.inr hm_3571
  · exact hn_4657
  · exact Or.inr hm_4831
  · exact hn_5233
  · exact Or.inr hm_5419
  · exact hn_5521
  · exact Or.inr hm_5527
  · exact Or.inr hm_5659
  · exact Or.inr hm_6211
  · exact Or.inr hm_7591
  · exact hn_8389
  · exact Or.inr hm_8971
  · exact hn_9109
  · exact Or.inr hm_10903
  · exact hn_12973
  · exact Or.inr hm_14143
  · exact hn_17389
  · exact hn_18217
  · exact hn_20149
  · exact Or.inr hm_21943
  · exact Or.inr hm_25087
  · exact hn_26497
  · exact Or.inr hm_32707
  · exact hn_42349
  · exact hn_47737
  · exact Or.inr hm_51343
  · exact hn_51613
  · exact Or.inr hm_72727
  · exact Or.inr hm_77419
  · exact Or.inr hm_89563
  · exact Or.inr hm_136483
  · exact hn_146833

/-- **[Bloc 2 — Thm 7 (`e_q = 49`, `M ^ 98`)]** : Contradiction uniforme complète zéro-branchement (`52` arêtes, `max_p = 300961`). -/
theorem no_odd_perfect_all_m_factorization_eq_fortynine
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) : False := by
  have h4 := three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen n hodd hperf P (fun q hq ↦ by rw [hm q hq])
  have hm_3 : 3 ∈ P.m.primeFactors := h4.1
  have hm_7 : 7 ∈ P.m.primeFactors := h4.2.1
  have hm_11 : 11 ∈ P.m.primeFactors := h4.2.2.1
  have hm_23 : 23 ∈ P.m.primeFactors := h4.2.2.2
  have hn_13 : 13 = P.p ∨ 13 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3 pr_13_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hn_757 : 757 = P.p ∨ 757 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3 pr_757_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hm_3851 : 3851 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3 pr_3851_k3 (by decide) (by decide : 11 ∣ 99) (by decide) (by decide) (by decide)
  have hm_19 : 19 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_19_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hn_37 : 37 = P.p ∨ 37 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_7 pr_37_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hm_1063 : 1063 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_1063_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hm_1123 : 1123 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_1123_k3 (by decide) (by decide : 11 ∣ 99) (by decide) (by decide) (by decide)
  have hm_293459 : 293459 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_293459_k3 (by decide) (by decide : 11 ∣ 99) (by decide) (by decide) (by decide)
  have hm_3631 : 3631 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_3631_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hm_199 : 199 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_199_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hm_173647 : 173647 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_7 pr_173647_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hn_661 : 661 = P.p ∨ 661 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_11 pr_661_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hn_1453 : 1453 = P.p ∨ 1453 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_11 pr_1453_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hn_397 : 397 = P.p ∨ 397 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_11 pr_397_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hn_2377 : 2377 = P.p ∨ 2377 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_11 pr_2377_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hm_79 : 79 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_23 pr_79_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hm_67 : 67 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_23 pr_67_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hm_27919 : 27919 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_23 pr_27919_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hn_300961 : 300961 = P.p ∨ 300961 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_23 pr_300961_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hn_73 : 73 = P.p ∨ 73 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3851 pr_73_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hm_19207 : 19207 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3851 pr_19207_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hm_127 : 127 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_19 pr_127_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hm_523 : 523 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_19 pr_523_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hn_29989 : 29989 = P.p ∨ 29989 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_19 pr_29989_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hn_104281 : 104281 = P.p ∨ 104281 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_19 pr_104281_k3 (by decide) (by decide : 11 ∣ 99) (by decide) (by decide) (by decide)
  have hn_2113 : 2113 = P.p ∨ 2113 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_19 pr_2113_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hm_104743 : 104743 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_19 pr_104743_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hm_163 : 163 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1063 pr_163_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hn_8053 : 8053 = P.p ∨ 8053 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_1063 pr_8053_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hn_3313 : 3313 = P.p ∨ 3313 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_1123 pr_3313_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hn_577 : 577 = P.p ∨ 577 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_1123 pr_577_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hm_4951 : 4951 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_1123 pr_4951_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hn_277 : 277 = P.p ∨ 277 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_293459 pr_277_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hm_307 : 307 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_293459 pr_307_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hn_121309 : 121309 = P.p ∨ 121309 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_293459 pr_121309_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hm_48907 : 48907 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_293459 pr_48907_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hn_1873 : 1873 = P.p ∨ 1873 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3631 pr_1873_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hm_2347 : 2347 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3631 pr_2347_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hm_2971 : 2971 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_3631 pr_2971_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hm_13267 : 13267 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_199 pr_13267_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hn_829 : 829 = P.p ∨ 829 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_199 pr_829_k3 (by decide) (by decide : 9 ∣ 99) (by decide) (by decide) (by decide)
  have hm_1783 : 1783 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_199 pr_1783_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hm_991 : 991 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_199 pr_991_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hm_82171 : 82171 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_199 pr_82171_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hm_43 : 43 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_79 pr_43_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hm_5479 : 5479 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_79 pr_5479_k3 (by decide) (by decide : 11 ∣ 99) (by decide) (by decide) (by decide)
  have hm_331 : 331 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_79 pr_331_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hn_10429 : 10429 = P.p ∨ 10429 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_79 pr_10429_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hm_31 : 31 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_67 pr_31_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  have hn_19801 : 19801 = P.p ∨ 19801 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_67 pr_19801_k3 (by decide) (by decide : 99 ∣ 99) (by decide) (by decide) (by decide)
  have hm_2179 : 2179 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_27919 pr_2179_k3 (by decide) (by decide : 33 ∣ 99) (by decide) (by decide) (by decide)
  have hn_601 : 601 = P.p ∨ 601 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_19207 pr_601_k3 (by decide) (by decide : 3 ∣ 99) (by decide) (by decide) (by decide)
  refine contra_of_S_ell_pow_list_k3 hperf P hm pr_3_k3 (by decide) hm_3 (by decide : 1 ≤ 2) (by decide : 3 ^ 2 ∣ 99) [7, 13, 19, 31, 37, 43, 67, 73, 79, 127, 163, 199, 277, 307, 331, 397, 523, 577, 601, 661, 757, 829, 991, 1063, 1123, 1453, 1783, 1873, 2113, 2179, 2347, 2377, 2971, 3313, 3631, 4951, 5479, 8053, 10429, 13267, 19207, 19801, 27919, 29989, 48907, 82171, 104281, 104743, 121309, 173647, 300961] (by decide) ?_ (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr hm_7
  · exact hn_13
  · exact Or.inr hm_19
  · exact Or.inr hm_31
  · exact hn_37
  · exact Or.inr hm_43
  · exact Or.inr hm_67
  · exact hn_73
  · exact Or.inr hm_79
  · exact Or.inr hm_127
  · exact Or.inr hm_163
  · exact Or.inr hm_199
  · exact hn_277
  · exact Or.inr hm_307
  · exact Or.inr hm_331
  · exact hn_397
  · exact Or.inr hm_523
  · exact hn_577
  · exact hn_601
  · exact hn_661
  · exact hn_757
  · exact hn_829
  · exact Or.inr hm_991
  · exact Or.inr hm_1063
  · exact Or.inr hm_1123
  · exact hn_1453
  · exact Or.inr hm_1783
  · exact hn_1873
  · exact hn_2113
  · exact Or.inr hm_2179
  · exact Or.inr hm_2347
  · exact hn_2377
  · exact Or.inr hm_2971
  · exact hn_3313
  · exact Or.inr hm_3631
  · exact Or.inr hm_4951
  · exact Or.inr hm_5479
  · exact hn_8053
  · exact hn_10429
  · exact Or.inr hm_13267
  · exact Or.inr hm_19207
  · exact hn_19801
  · exact Or.inr hm_27919
  · exact hn_29989
  · exact Or.inr hm_48907
  · exact Or.inr hm_82171
  · exact hn_104281
  · exact Or.inr hm_104743
  · exact hn_121309
  · exact Or.inr hm_173647
  · exact hn_300961

/-- **[Bloc 2 — Thm 8 (`e_q = 62`, `M ^ 124`)]** : Contradiction uniforme complète zéro-branchement (`41` arêtes, `max_p = 305771`). -/
theorem no_odd_perfect_all_m_factorization_eq_sixtytwo
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) : False := by
  have h3 := (five_eleven_seventyone_mem_m_of_all_mod_twentyfive_eq_twelve hodd hperf P).2 (fun q hq ↦ ⟨3, by decide, by rw [hm q hq]; decide⟩)
  have hm_5 : 5 ∈ P.m.primeFactors := h3.1
  have hm_11 : 11 ∈ P.m.primeFactors := h3.2.1
  have hm_71 : 71 ∈ P.m.primeFactors := h3.2.2.1
  have hn_101 : 101 = P.p ∨ 101 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_5 pr_101_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hm_251 : 251 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_5 pr_251_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hn_401 : 401 = P.p ∨ 401 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_5 pr_401_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hn_3221 : 3221 = P.p ∨ 3221 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_11 pr_3221_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_3001 : 3001 = P.p ∨ 3001 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_11 pr_3001_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hm_24151 : 24151 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_11 pr_24151_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hm_211 : 211 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_71 pr_211_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_2221 : 2221 = P.p ∨ 2221 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_71 pr_2221_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hm_751 : 751 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_71 pr_751_k3 (by decide) (by decide : 125 ∣ 125) (by decide) (by decide) (by decide)
  have hn_4001 : 4001 = P.p ∨ 4001 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_71 pr_4001_k3 (by decide) (by decide : 125 ∣ 125) (by decide) (by decide) (by decide)
  have hm_31 : 31 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_24151 pr_31_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_1361 : 1361 = P.p ∨ 1361 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_211 pr_1361_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_292661 : 292661 = P.p ∨ 292661 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_211 pr_292661_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_46061 : 46061 = P.p ∨ 46061 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_751 pr_46061_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hm_125731 : 125731 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_751 pr_125731_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hm_17351 : 17351 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_31 pr_17351_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hm_4951 : 4951 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_31 pr_4951_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hn_129001 : 129001 = P.p ∨ 129001 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_31 pr_129001_k3 (by decide) (by decide : 125 ∣ 125) (by decide) (by decide) (by decide)
  have hm_96911 : 96911 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_125731 pr_96911_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hm_14051 : 14051 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_125731 pr_14051_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hm_2351 : 2351 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_17351 pr_2351_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hn_10501 : 10501 = P.p ∨ 10501 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_17351 pr_10501_k3 (by decide) (by decide : 125 ∣ 125) (by decide) (by decide) (by decide)
  have hm_305771 : 305771 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_4951 pr_305771_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_7001 : 7001 = P.p ∨ 7001 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_4951 pr_7001_k3 (by decide) (by decide : 125 ∣ 125) (by decide) (by decide) (by decide)
  have hm_2971 : 2971 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_96911 pr_2971_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hm_2551 : 2551 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_96911 pr_2551_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hm_120851 : 120851 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_96911 pr_120851_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hm_2251 : 2251 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_96911 pr_2251_k3 (by decide) (by decide : 125 ∣ 125) (by decide) (by decide) (by decide)
  have hm_3251 : 3251 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_96911 pr_3251_k3 (by decide) (by decide : 125 ∣ 125) (by decide) (by decide) (by decide)
  have hm_151 : 151 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_14051 pr_151_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_170081 : 170081 = P.p ∨ 170081 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_14051 pr_170081_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hm_1151 : 1151 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_14051 pr_1151_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hm_47951 : 47951 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_14051 pr_47951_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hm_1871 : 1871 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_2351 pr_1871_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_47501 : 47501 = P.p ∨ 47501 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_2351 pr_47501_k3 (by decide) (by decide : 125 ∣ 125) (by decide) (by decide) (by decide)
  have hm_131 : 131 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_2971 pr_131_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hm_331 : 331 ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_2971 pr_331_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_280001 : 280001 = P.p ∨ 280001 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_2551 pr_280001_k3 (by decide) (by decide : 125 ∣ 125) (by decide) (by decide) (by decide)
  have hn_41 : 41 = P.p ∨ 41 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_2251 pr_41_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  have hn_32401 : 32401 = P.p ∨ 32401 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_2251 pr_32401_k3 (by decide) (by decide : 25 ∣ 125) (by decide) (by decide) (by decide)
  have hn_107101 : 107101 = P.p ∨ 107101 ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_3251 pr_107101_k3 (by decide) (by decide : 5 ∣ 125) (by decide) (by decide) (by decide)
  refine contra_of_S_ell_pow_list_k3 hperf P hm pr_5_k3 (by decide) hm_5 (by decide : 1 ≤ 3) (by decide : 5 ^ 3 ∣ 125) [11, 31, 41, 71, 101, 131, 151, 211, 251, 331, 401, 751, 1151, 1361, 1871, 2221, 2251, 2351, 2551, 2971, 3001, 3221, 3251, 4001, 4951, 7001, 10501, 14051, 17351, 24151, 32401, 46061, 47501, 47951, 96911, 107101, 120851, 125731, 129001, 170081, 280001, 292661, 305771] (by decide) ?_ (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr hm_11
  · exact Or.inr hm_31
  · exact hn_41
  · exact Or.inr hm_71
  · exact hn_101
  · exact Or.inr hm_131
  · exact Or.inr hm_151
  · exact Or.inr hm_211
  · exact Or.inr hm_251
  · exact Or.inr hm_331
  · exact hn_401
  · exact Or.inr hm_751
  · exact Or.inr hm_1151
  · exact hn_1361
  · exact Or.inr hm_1871
  · exact hn_2221
  · exact Or.inr hm_2251
  · exact Or.inr hm_2351
  · exact Or.inr hm_2551
  · exact Or.inr hm_2971
  · exact hn_3001
  · exact hn_3221
  · exact Or.inr hm_3251
  · exact hn_4001
  · exact Or.inr hm_4951
  · exact hn_7001
  · exact hn_10501
  · exact Or.inr hm_14051
  · exact Or.inr hm_17351
  · exact Or.inr hm_24151
  · exact hn_32401
  · exact hn_46061
  · exact hn_47501
  · exact Or.inr hm_47951
  · exact Or.inr hm_96911
  · exact hn_107101
  · exact Or.inr hm_120851
  · exact Or.inr hm_125731
  · exact hn_129001
  · exact hn_170081
  · exact hn_280001
  · exact hn_292661
  · exact Or.inr hm_305771

/-! ### Bloc 3 — Filtre anti-*spoof* `100 % ℕ` -/

/-- **[Bloc 3 — Thm 9 (Filtre anti-*spoof* `100 % ℕ` & témoins `T25b`)]** :
Certifie symboliquement (`IMP-04`) que `descartesSpoof` échoue sur la primalité de `22021` et la
perfection, et certifie les 3 chaînes infinies et les 5 entiers `2e + 1 ∈ {51, 63, 69, 99, 125}`. -/
theorem descartesSpoof_kanold_uniform_exponents_v3_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (Nat.Prime 11 ∧ Nat.Prime 43 ∧ Nat.Prime 71 ∧ Nat.Prime 1871 ∧ Nat.Prime 34511 ∧
      5 ^ 5 - 1 = 4 * (11 * 71) ∧ 11 ^ 7 - 1 = 10 * (43 * 45319) ∧
      3 ^ 17 - 1 = 2 * (1871 * 34511)) ∧
    (2 * 25 + 1 = 3 * 17 ∧ 2 * 31 + 1 = 3 ^ 2 * 7 ∧ 2 * 34 + 1 = 3 * 23 ∧
      2 * 49 + 1 = 3 ^ 2 * 11 ∧ 2 * 62 + 1 = 5 ^ 3) := by
  have hsp := descartesSpoof_kanold_uniform_exponents_v2_filter
  refine ⟨⟨by rw [hsp.1]; decide, by norm_num, hsp.2.1⟩,
    ⟨pr_11_k3, pr_43_k3, pr_71_k3, pr_1871_k3, pr_34511_k3, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

end Strategy.Proofs
end
