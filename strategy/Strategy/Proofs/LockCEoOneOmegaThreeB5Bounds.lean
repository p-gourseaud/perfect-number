module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.ResidualLocksTight

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.OmegaSixComplete
import Strategy.Proofs.ResidualLocksTight

/-!
# Verrou C (`P.α = 1`, `e₀ = 1`, `ω(d) = 3`) — Fondations `B5` (`100 % ℕ` & bornes uniformes)

Module compagnon de `LockCEoOneOmegaThreeB5Complete.lean` (`T27`, zéro `sorry`, zéro `axiom`,
zéro `native_decide`, zéro `instance`, `0 Poly = 0`).

Contient :
1. Auxiliaires partagés (`_b5`) et moteur *abc* à `N = 480` + algèbre de puissances (`IMP-04`) ;
2. **`sigma_prime_pow_ne_three_pow`** (`100 % ℕ`) : `∀ t.Prime, 1 ≤ e, σ(t^(2e)) ≠ 3^a` ;
3. **`b1_and_b4_impossible_pure_nat`** (`100 % ℕ`) : élimine `B1` et `B4` sans *abc* ;
4. **`b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy`** (`100 % ℕ`) : `g = 3 * q₁^b < 3 * x²`,
   `M₂ < 6 * x⁴` et trichotomie exploitant `r^(2e_r) ∣ (P.p + 1)` ;
5. **`b5_c1_eq_one_extra_pure_v_q1_bound_n480`** & **`b5_q1_and_three_pow_bounds_n480_abc`** :
   bornes uniformes `(q₁ : ℝ) < K(1/480)^11` et `((3^(2e₂) : ℕ) : ℝ) < K(1/480)^11` pour tout `B5`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Auxiliaires partagés (`_b5`) -/

theorem m_pos_b5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

theorem index_pos_b5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

theorem sigma_pp_pos_b5 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

theorem odd_of_dvd_odd_b5 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha | ha
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha) hab))
  · exact ha

theorem sigma_prime_pow_lt_two_pow_b5 {q e : ℕ} (hq : q.Prime) :
    σ 1 (q ^ e) < 2 * q ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq2 : 2 ≤ q := hq.two_le
  have hmul : (q - 1) * σ 1 (q ^ e) < (q - 1) * (2 * q ^ e) := by
    have h1 : (q - 1) * σ 1 (q ^ e) < q ^ (e + 1) := by omega
    rw [pow_succ'] at h1
    have h2 : q * q ^ e ≤ (q - 1) * (2 * q ^ e) := by
      have : q ≤ 2 * (q - 1) := by omega
      calc q * q ^ e ≤ (2 * (q - 1)) * q ^ e := Nat.mul_le_mul_right _ this
        _ = (q - 1) * (2 * q ^ e) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul

theorem prime_pow_lt_sigma_b5 {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

theorem not_dvd_sigma_self_b5 {q e : ℕ} (hq : q.Prime) : ¬ q ∣ σ 1 (q ^ e) := by
  intro hdvd
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq_pow : q ∣ q ^ (e + 1) := dvd_pow_self q (Nat.succ_ne_zero e)
  have hq_mul : q ∣ (q - 1) * σ 1 (q ^ e) := dvd_mul_of_dvd_right hdvd (q - 1)
  have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp (hgeom.symm ▸ hq_pow)
  exact hq.not_dvd_one hq_one

theorem not_nine_dvd_phi3_b5 (x : ℕ) : ¬ 9 ∣ x ^ 2 + x + 1 := by
  intro h
  have hmod : (x ^ 2 + x + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  have hr : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + (x % 9) + 1) % 9 := by
    simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hr] at hmod
  have hx : x % 9 < 9 := Nat.mod_lt x (by decide)
  interval_cases (x % 9) <;> norm_num at hmod

theorem not_three_dvd_phi5_b5 (x : ℕ) (hx : ¬ 3 ∣ x) :
    ¬ 3 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  intro h
  have hmod : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  have hne : x % 3 ≠ 0 := fun hz ↦ hx (Nat.dvd_of_mod_eq_zero hz)
  have hr : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 3 =
      ((x % 3) ^ 4 + (x % 3) ^ 3 + (x % 3) ^ 2 + (x % 3) + 1) % 3 := by
    simp only [pow_succ, pow_zero, one_mul, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hr] at hmod
  have hlt : x % 3 < 3 := Nat.mod_lt x (by decide)
  interval_cases (x % 3) <;> simp_all

theorem radical_dvd_of_prime_dvd_b5 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ∣ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    exact Nat.prod_primeFactors_dvd M
  exact dvd_trans hdvd hself

theorem radical_le_of_prime_dvd_b5 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M :=
  Nat.le_of_dvd hM (radical_dvd_of_prime_dvd_b5 hM h)

theorem ten_lt_K_480_b5 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (10 : ℝ) < K (1 / (480 : ℝ)) :=
  (abc_witness_seven_and_ten_lt_K K hABC).2 480 (by decide)

theorem pow_add_eq_b5 {x : ℝ} {a b c : ℕ} (h : a + b = c) : x ^ a * x ^ b = x ^ c := by
  rw [← pow_add, h]

theorem pow_mul_eq_b5 {x : ℝ} {a b c : ℕ} (h : a * b = c) : (x ^ a) ^ b = x ^ c := by
  rw [← pow_mul, h]

theorem abc_480_b5 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ 480 < K (1 / (480 : ℝ)) ^ 480 * (R : ℝ) ^ 481 := by
  have hε : (0 : ℝ) < 1 / (480 : ℝ) := by norm_num
  have hspec := (hABC (1 / (480 : ℝ)) hε).2 a b c ha hb habc hcop
  have hK_pos : 0 < K (1 / (480 : ℝ)) := (hABC (1 / (480 : ℝ)) hε).1
  have hrad_pos : 0 < radical (a * b * c) :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hrad_R : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (Nat.cast_pos.mpr hrad_pos) hrad_R
  have hbase : (c : ℝ) < K (1 / (480 : ℝ)) * (R : ℝ) ^ (1 + 1 / (480 : ℝ)) :=
    lt_of_lt_of_le hspec
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_R (by positivity)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ hbase (Nat.cast_nonneg c) (by decide : (480 : ℕ) ≠ 0)
  rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ (1 + 1 / (480 : ℝ))) 480,
    ← Real.rpow_mul hR_pos.le] at hpow
  have hexp : (1 + 1 / (480 : ℝ)) * ((480 : ℕ) : ℝ) = ((481 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast] at hpow
  exact hpow

theorem abc_480_gcd_b5 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hrad : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ 480 < (Nat.gcd a b : ℝ) ^ 480 * K (1 / (480 : ℝ)) ^ 480 * (R : ℝ) ^ 481 := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgc : g ∣ c := habc ▸ dvd_add hga hgb
  set a' := a / g
  set b' := b / g
  set c' := c / g
  have ha_eq : g * a' = a := Nat.mul_div_cancel' hga
  have hb_eq : g * b' = b := Nat.mul_div_cancel' hgb
  have hc_eq : g * c' = c := Nat.mul_div_cancel' hgc
  have ha'_pos : 0 < a' := by nlinarith
  have hb'_pos : 0 < b' := by nlinarith
  have habc' : a' + b' = c' := Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
  have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hrad' : radical (a' * b' * c') ≤ R := by
    have hdvd : a' * b' * c' ∣ a * b * c := ⟨g ^ 3, by
      calc a * b * c = (g * a') * (g * b') * (g * c') := by rw [ha_eq, hb_eq, hc_eq]
        _ = a' * b' * c' * g ^ 3 := by ring⟩
    have hr1 : radical (a' * b' * c') ∣ radical (a * b * c) := by
      unfold radical
      refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hr, dvd_trans (Nat.dvd_of_mem_primeFactors hr) hdvd,
          (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'⟩
    have hr_pos : 0 < radical (a * b * c) :=
      Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
    exact le_trans (Nat.le_of_dvd hr_pos hr1) hrad
  have h1 := abc_480_b5 K hABC ha'_pos hb'_pos habc' hcop' hrad'
  have hg_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  calc (c : ℝ) ^ 480 = ((g : ℝ) * (c' : ℝ)) ^ 480 := by rw [← hc_eq]; push_cast; rfl
    _ = (g : ℝ) ^ 480 * (c' : ℝ) ^ 480 := mul_pow _ _ _
    _ < (g : ℝ) ^ 480 * (K (1 / (480 : ℝ)) ^ 480 * (R : ℝ) ^ 481) :=
        mul_lt_mul_of_pos_left h1 (pow_pos hg_r 480)
    _ = (g : ℝ) ^ 480 * K (1 / (480 : ℝ)) ^ 480 * (R : ℝ) ^ 481 := by rw [← mul_assoc]

theorem lt_pow_of_pow_lt_pow_b5 {x K : ℝ} {d A B : ℕ}
    (hK : 1 ≤ K) (hlt : x ^ d < K ^ A) (hAB : A ≤ B * d) : x < K ^ B := by
  have h1 : x ^ d < (K ^ B) ^ d := by
    calc x ^ d < K ^ A := hlt
      _ ≤ K ^ (B * d) := pow_le_pow_right₀ hK hAB
      _ = (K ^ B) ^ d := by rw [pow_mul]
  exact lt_of_pow_lt_pow_left₀ d (pow_nonneg (by linarith) B) h1

theorem sigma_m_sq_prod_b5 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_b5 P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

theorem sigma_prime_pow_dvd_index_of_ne_q0_b5 {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  have hprod := sigma_m_sq_prod_b5 P
  have hpair : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) * σ 1 (q ^ (2 * P.m.factorization q)) ∣
      σ 1 (P.m ^ 2) := by
    rw [hprod]
    have hsub : ({q₀, q} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hdvd :=
      Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ σ 1 (x ^ (2 * P.m.factorization x))) hsub
    rwa [Finset.prod_pair hne.symm] at hdvd
  obtain ⟨k, hk⟩ := hp_dvd
  have hmul : P.p * σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p * P.index := by
    rw [← hσ_eq]
    exact dvd_trans (⟨k, by rw [hk]; ring⟩) hpair
  exact (Nat.mul_dvd_mul_iff_left P.hp_prime.pos).mp hmul

theorem sigma_eq_two_primes_b5 {p₁ p₂ x : ℕ} (hne : p₁ ≠ p₂) (hx_pos : 0 < x)
    (hsub : x.primeFactors ⊆ {p₁, p₂}) :
    x = p₁ ^ x.factorization p₁ * p₂ ^ x.factorization p₂ := by
  have hprod : (∏ p ∈ x.factorization.support, p ^ x.factorization p) = x := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hx_pos.ne'
  have hsupp : x.factorization.support ⊆ {p₁, p₂} := by rwa [Nat.support_factorization]
  have heq : (∏ p ∈ x.factorization.support, p ^ x.factorization p) =
      ∏ p ∈ ({p₁, p₂} : Finset ℕ), p ^ x.factorization p :=
    Finset.prod_subset hsupp fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  conv_lhs => rw [← hprod, heq, Finset.prod_pair hne]

theorem sigma_eq_three_primes_b5 {q₀ q₁ q₂ x : ℕ}
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (hx_pos : 0 < x) (hsub : x.primeFactors ⊆ {q₀, q₁, q₂}) :
    x = q₀ ^ x.factorization q₀ * q₁ ^ x.factorization q₁ * q₂ ^ x.factorization q₂ := by
  have hprod : (∏ p ∈ x.factorization.support, p ^ x.factorization p) = x := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hx_pos.ne'
  have hsupp : x.factorization.support ⊆ {q₀, q₁, q₂} := by rwa [Nat.support_factorization]
  have heq : (∏ p ∈ x.factorization.support, p ^ x.factorization p) =
      ∏ p ∈ ({q₀, q₁, q₂} : Finset ℕ), p ^ x.factorization p :=
    Finset.prod_subset hsupp fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  conv_lhs => rw [← hprod, heq, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]
  ring

/-! ### Théorème 1 — Lemme Nucléaire `100 % ℕ` : `∀ t.Prime, 1 ≤ e, σ(t^(2e)) ≠ 3^a` -/

/-- **Lemme Nucléaire `100 % ℕ`** : pour tout nombre premier `t` et tout `1 ≤ e`,
`σ 1 (t ^ (2 * e))` n'est jamais une puissance de `3`.
Tue instantanément `B1` et `B4` en pur `ℕ` et force `q₁ ∣ σ(t^(2e_t))` en `B5`. -/
theorem sigma_prime_pow_ne_three_pow {t e a : ℕ} (ht : t.Prime) (he : 1 ≤ e) :
    σ 1 (t ^ (2 * e)) ≠ 3 ^ a := by
  intro heq
  have hgt3 : 3 < σ 1 (t ^ (2 * e)) := by
    have h1 := prime_pow_lt_sigma_b5 ht (show 1 ≤ 2 * e by omega)
    have ht2 : 2 ≤ t := ht.two_le
    have h2 : 4 ≤ t ^ (2 * e) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ t ^ 2 := Nat.pow_le_pow_left ht2 2
        _ ≤ t ^ (2 * e) := Nat.pow_le_pow_right ht.pos (by omega)
    omega
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at heq; omega
  have h3_dvd : 3 ∣ σ 1 (t ^ (2 * e)) := by
    rw [heq]; exact dvd_pow_self 3 (by omega)
  have ht_mod3 : t % 3 = 1 := by
    have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
    by_cases h0 : t % 3 = 0
    · exfalso
      have h3t : 3 ∣ t := Nat.dvd_of_mod_eq_zero h0
      have ht3 : t = 3 := ((ht.eq_one_or_self_of_dvd 3 h3t).resolve_left (by decide)).symm
      rw [ht3] at h3_dvd
      exact not_dvd_sigma_self_b5 Nat.prime_three h3_dvd
    · by_cases h2 : t % 3 = 2
      · exfalso
        have hsum_mod : ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k + 1), t ^ j) % 3 = 1 := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
            rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
            have hpow : t ^ (2 * k + 1) % 3 = 2 := by
              have h1 : t ^ (2 * k) % 3 = 1 := by
                rw [pow_mul, Nat.pow_mod]
                have ht2 : t ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, h2]
                rw [ht2, one_pow]; decide
              rw [pow_succ, Nat.mul_mod, h1, h2]
            have hpow2 : t ^ (2 * k + 2) % 3 = 1 := by
              rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, Nat.mul_mod, hpow, h2]
            omega
        have h1 : σ 1 (t ^ (2 * e)) % 3 = 1 := by
          rw [sigma_one_prime_pow ht]; exact hsum_mod e
        have h0' : σ 1 (t ^ (2 * e)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
        omega
      · omega
  have hsum_mod1 : ∀ m : ℕ, (∑ j ∈ Finset.range m, t ^ j) % 3 = m % 3 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have htm : t ^ m % 3 = 1 := by rw [Nat.pow_mod, ht_mod3, one_pow]; decide
      omega
  have h3_dvd_exp : 3 ∣ 2 * e + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : σ 1 (t ^ (2 * e)) % 3 = (2 * e + 1) % 3 := by
      rw [sigma_one_prime_pow ht]; exact hsum_mod1 (2 * e + 1)
    have h0' : σ 1 (t ^ (2 * e)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
    omega
  obtain ⟨m, hm⟩ := h3_dvd_exp
  have hm1 : 1 ≤ m := by omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow ht (2 * e)
  have hgeom_m := one_add_pred_mul_sigma_one_prime_pow ht (m - 1)
  have hm_sub : m - 1 + 1 = m := by omega
  rw [hm_sub] at hgeom_m
  have hfac : σ 1 (t ^ (2 * e)) = σ 1 (t ^ (m - 1)) * ((t ^ m) ^ 2 + t ^ m + 1) := by
    have hmul : (t - 1) * σ 1 (t ^ (2 * e)) =
        (t - 1) * (σ 1 (t ^ (m - 1)) * ((t ^ m) ^ 2 + t ^ m + 1)) := by
      have ht3m : t ^ (2 * e + 1) = (t ^ m) ^ 3 := by rw [hm, mul_comm, pow_mul]
      have h1 : 1 + (t - 1) * σ 1 (t ^ (2 * e)) = (t ^ m) ^ 3 := by rw [← ht3m]; exact hgeom
      have h2 : (t - 1) * σ 1 (t ^ (m - 1)) + 1 = t ^ m := by linarith [hgeom_m]
      set u := (t - 1) * σ 1 (t ^ (m - 1))
      have h3 : (u + 1) ^ 3 = 1 + u * ((u + 1) ^ 2 + (u + 1) + 1) := by ring
      rw [h2] at h3
      have h4 : (t - 1) * σ 1 (t ^ (2 * e)) = u * ((t ^ m) ^ 2 + t ^ m + 1) := by linarith
      dsimp only [u] at h4; linarith
    exact Nat.eq_of_mul_eq_mul_left (by have := ht.two_le; omega) hmul
  have hphi_dvd : (t ^ m) ^ 2 + t ^ m + 1 ∣ 3 ^ a := by
    rw [← heq, hfac]; exact dvd_mul_left _ _
  obtain ⟨b, _, hb_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hphi_dvd
  have hb_le1 : b ≤ 1 := by
    by_contra h2
    have h9 : 9 ∣ (t ^ m) ^ 2 + t ^ m + 1 := by
      rw [hb_eq]
      exact ⟨3 ^ (b - 2), by
        rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, show 2 + (b - 2) = b by omega]⟩
    exact not_nine_dvd_phi3_b5 (t ^ m) h9
  have htm2 : 2 ≤ t ^ m := by
    calc 2 ≤ t := ht.two_le
      _ = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ m := Nat.pow_le_pow_right ht.pos hm1
  have hge7 : 7 ≤ (t ^ m) ^ 2 + t ^ m + 1 := by nlinarith
  have hle3 : (t ^ m) ^ 2 + t ^ m + 1 ≤ 3 := by
    rw [hb_eq]; calc 3 ^ b ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hb_le1
      _ = 3 := pow_one 3
  omega

/-- **Corollaire pur `ℕ`** : élimine instantanément `B1` et `B4` (`d₀ = 0`, zéro *abc*). -/
theorem b1_and_b4_impossible_pure_nat
    {n q₀ q₁ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
    (hd0 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 0) : False := by
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2),
      (m_pos_b5 P).ne'⟩
  have he₁ : 1 ≤ P.m.factorization q₁ :=
    (hq₁_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have hσ_dvd : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ_pos : 0 < σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := sigma_pp_pos_b5 hq₁_p _
  have hsub : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).primeFactors ⊆ {q₀, q₁, 3} := by
    intro w hw; rw [← hpf]
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hσ_dvd,
        (index_pos_b5 P).ne'⟩
  have h3 := sigma_eq_three_primes_b5 hne01 hne03 hne13 hσ_pos hsub
  have hv1 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₁ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_b5 hq₁_p)
  rw [hd0, hv1, pow_zero, pow_zero, one_mul, one_mul] at h3
  exact sigma_prime_pow_ne_three_pow hq₁_p he₁ h3

/-! ### Théorème 2 — Dichotomie `100 % ℕ` de `B5` (`g < 3*x²`, `M₂ < 6*x⁴` & trichotomie `r^(2e_r) ∣ P.p + 1`) -/

private theorem elim_pure_nat_b5
    {x q₀ g L R S_tail C₁ Y f2p : ℕ}
    (hx4 : 4 ≤ x) (_hg3 : 3 ≤ g) (hQ5 : 5 ≤ C₁ * Y)
    (hC1_pos : 0 < C₁) (hY_pos : 0 < Y) (_hR_pos : 0 < R) (hf2_pos : 0 < f2p)
    (hxq0 : x * q₀ + 1 = C₁ * Y)
    (hEqI : x * (R + S_tail) + f2p * Y = f2p * C₁ * Y ^ 2)
    (hgp1 : g * (L * R) = q₀ ^ 2 + q₀ + 1 + g)
    (h2S_lt_R : 2 * S_tail < R) :
    let M₂ := x ^ 2 * (g + 1) - x + 1
    x * R ≤ f2p * (x - 1) * C₁ * Y + C₁ * x * S_tail + f2p * M₂ ∧
    f2p * C₁ * Y ^ 2 < 2 * x * R := by
  intro M₂
  have hx_le_x2 : x ≤ x ^ 2 := by nlinarith
  have hx_le_M : x ≤ x ^ 2 * (g + 1) := by nlinarith
  have hM2_pos : 0 < M₂ := by dsimp only [M₂]; omega
  have hElim : f2p * x ^ 2 * g * L * R =
      C₁ * x * R + f2p * (x - 1) * C₁ * Y + C₁ * x * S_tail + f2p * M₂ := by
    zify [show 1 ≤ x by omega, hx_le_M] at hxq0 hEqI hgp1 ⊢
    have hxq0z : (x : ℤ) * (q₀ : ℤ) = (C₁ : ℤ) * (Y : ℤ) - 1 := by linarith
    have hEqIIz : (x : ℤ) ^ 2 * (g : ℤ) * ((L : ℤ) * (R : ℤ)) =
        ((C₁ : ℤ) * (Y : ℤ)) ^ 2 + ((x : ℤ) - 2) * ((C₁ : ℤ) * (Y : ℤ)) +
          ((x : ℤ) ^ 2 * ((g : ℤ) + 1) - (x : ℤ) + 1) := by
      have h1 : (x : ℤ) ^ 2 * ((g : ℤ) * ((L : ℤ) * (R : ℤ))) =
          ((x : ℤ) * (q₀ : ℤ)) ^ 2 + (x : ℤ) * ((x : ℤ) * (q₀ : ℤ)) + (x : ℤ) ^ 2 * ((g : ℤ) + 1) := by
        rw [hgp1]; ring
      rw [hxq0z] at h1; linarith
    have hM2z : (M₂ : ℤ) = (x : ℤ) ^ 2 * ((g : ℤ) + 1) - (x : ℤ) + 1 := by
      dsimp only [M₂]; zify [hx_le_M]
    rw [hM2z]; nlinarith
  have hDelta : C₁ + 1 ≤ f2p * x * g * L := by
    have hlt : C₁ * (x * R) < (f2p * x * g * L) * (x * R) := by
      have hpos : 0 < f2p * M₂ := Nat.mul_pos hf2_pos hM2_pos
      have h1 : (f2p * x * g * L) * (x * R) = f2p * x ^ 2 * g * L * R := by ring
      have h2 : C₁ * (x * R) = C₁ * x * R := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hMain : x * R ≤ f2p * (x - 1) * C₁ * Y + C₁ * x * S_tail + f2p * M₂ := by
    have h1 : (C₁ + 1) * (x * R) ≤ (f2p * x * g * L) * (x * R) := Nat.mul_le_mul_right _ hDelta
    have h2 : (f2p * x * g * L) * (x * R) = f2p * x ^ 2 * g * L * R := by ring
    have h3 : (C₁ + 1) * (x * R) = C₁ * x * R + x * R := by ring
    omega
  have hCY2 : f2p * C₁ * Y ^ 2 < 2 * x * R := by
    have h1 : 3 * (f2p * C₁ * Y ^ 2) < 4 * (f2p * C₁ * Y ^ 2 - f2p * Y) := by
      have hsub : f2p * Y ≤ f2p * C₁ * Y ^ 2 := by
        calc f2p * Y = f2p * 1 * (Y * 1) := by ring
          _ ≤ f2p * C₁ * (Y * Y) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hC1_pos) (Nat.mul_le_mul_left _ hY_pos)
          _ = f2p * C₁ * Y ^ 2 := by ring
      have h4 : 4 * (f2p * Y) < f2p * C₁ * Y ^ 2 := by
        have : 4 * (f2p * Y) < (C₁ * Y) * (f2p * Y) :=
          Nat.mul_lt_mul_of_pos_right (by omega : 4 < C₁ * Y) (Nat.mul_pos hf2_pos hY_pos)
        linarith
      omega
    have h2 : f2p * C₁ * Y ^ 2 - f2p * Y = x * (R + S_tail) := by omega
    rw [h2] at h1
    have h3 : 2 * (R + S_tail) < 3 * R := by omega
    have h4 : 4 * (x * (R + S_tail)) < 6 * (x * R) := by
      have := Nat.mul_lt_mul_of_pos_left h3 (show 0 < 2 * x by omega)
      linarith
    have h5 : 2 * x * R = 2 * (x * R) := by ring
    omega
  exact ⟨hMain, hCY2⟩

/-- **Dichotomie `100 % ℕ` de `B5`** : prouve `g = 3 * q₁^b < 3 * x²`, `M₂ < 6 * x⁴`
et la trichotomie exploitant `r^(2 * e_r) ∣ (P.p + 1)`. -/
theorem b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy
    {n q₀ q₁ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1)
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne13 : q₁ ≠ 3)
    (hq₀_mod3 : q₀ % 3 = 1)
    (hr_pure : r ∈ P.m.primeFactors \ P.index.primeFactors)
    {d₂ f₁ f₂ : ℕ}
    (hσq1 : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ * 3 ^ d₂)
    (hσr : σ 1 (r ^ (2 * P.m.factorization r)) = q₀ * q₁ ^ f₁ * 3 ^ f₂) :
    let e₁ := P.m.factorization q₁
    let er := P.m.factorization r
    let x := (q₁ - 1) * 3 ^ d₂
    let g := eulerGeneratorCofactor P q₀
    let Q := q₁ ^ (2 * e₁ + 1)
    let M₂ := x ^ 2 * (g + 1) - x + 1
    (4 ≤ x ∧ 3 ≤ g ∧ g < 3 * x ^ 2 ∧ M₂ < 6 * x ^ 4 ∧ f₁ ≤ 2 * e₁ ∧
      (Q < 6 * M₂ ∨ q₁ ^ f₁ < 6 * x ∨
        (q₁ ^ f₁) ^ 2 < 2 * 6 ^ (2 * er) * x * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ (2 * er - 1))) := by
  intro e₁ er x g Q M₂
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2),
      (m_pos_b5 P).ne'⟩
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_m) hm_n)
  have hq₁_ge5 : 5 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  have he₁_ge1 : 1 ≤ e₁ :=
    (hq₁_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
  have hr_not_d : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_odd : Odd r := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
  have hr_ne3 : r ≠ 3 := fun h3 ↦ hr_not_d (by rw [h3, hpf]; simp)
  have hr_ge5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have her_ge1 : 1 ≤ er :=
    (hr_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hx_ge4 : 4 ≤ x := by
    have h1 : 1 ≤ 3 ^ d₂ := Nat.one_le_pow _ _ (by decide)
    have h2 : 4 ≤ q₁ - 1 := by omega
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ (q₁ - 1) * 3 ^ d₂ := Nat.mul_le_mul h2 h1
  have hx_lt_x2 : x < x ^ 2 := by nlinarith
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1
    rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_d (index_pos_b5 P)
  have h3_dvd_g : 3 ∣ g := by
    have h3_phi : 3 ∣ q₀ ^ 2 + q₀ + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      have hm : (q₀ ^ 2 + q₀ + 1) % 3 = ((q₀ % 3) ^ 2 + (q₀ % 3) + 1) % 3 := by
        simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      rw [hm, hq₀_mod3]; decide
    rw [← hpg] at h3_phi
    rcases Nat.prime_three.dvd_mul.mp h3_phi with hg3 | hp3
    · exact hg3
    · exfalso
      have hp3' : P.p = 3 := ((P.hp_prime.eq_one_or_self_of_dvd 3 hp3).resolve_left (by decide)).symm
      have := P.hp4; omega
  have hg_ge3 : 3 ≤ g := Nat.le_of_dvd hg_pos h3_dvd_g
  have h9_ndvd_g : ¬ 9 ∣ g := fun h9 ↦
    not_nine_dvd_phi3_b5 q₀ (hpg ▸ dvd_mul_of_dvd_left h9 P.p)
  have hg_v3 : g.factorization 3 = 1 := by
    have hge1 : 1 ≤ g.factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization hg_pos.ne').mp h3_dvd_g
    have hlt2 : ¬ 2 ≤ g.factorization 3 := fun h2 ↦
      h9_ndvd_g (by
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hg_pos.ne').mpr h2
        simpa using this)
    omega
  have hq0_ndvd_g : ¬ q₀ ∣ g := fun h0 ↦ by
    have h0' : q₀ ∣ σ 1 (q₀ ^ 2) := by
      rw [sigma_one_prime_pow hq₀_p]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      rw [show 1 + q₀ + q₀ ^ 2 = g * P.p by linarith]
      exact dvd_mul_of_dvd_left h0 P.p
    exact not_dvd_sigma_self_b5 hq₀_p h0'
  have hg_sub : g.primeFactors ⊆ {q₁, 3} := by
    intro w hw
    have hwd : w ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hg_dvd_d,
        (index_pos_b5 P).ne'⟩
    rw [hpf] at hwd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwd ⊢
    rcases hwd with rfl | h1 | h3
    · exact absurd (Nat.dvd_of_mem_primeFactors hw) hq0_ndvd_g
    · exact Or.inl h1
    · exact Or.inr h3
  set b := g.factorization q₁
  have hg_eq : g = 3 * q₁ ^ b := by
    have h := sigma_eq_two_primes_b5 hne13 hg_pos hg_sub
    rw [hg_v3, pow_one] at h; linarith
  have hb_le : b ≤ 2 * e₁ := by
    have h1 : b ≤ P.index.factorization q₁ :=
      (Nat.factorization_le_iff_dvd hg_pos.ne' (index_pos_b5 P).ne').mpr hg_dvd_d q₁
    have h2 : P.index.factorization q₁ ≤ (P.m ^ 2).factorization q₁ :=
      (Nat.factorization_le_iff_dvd (index_pos_b5 P).ne' (pow_ne_zero 2 (m_pos_b5 P).ne')).mpr hd_m2 q₁
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    omega
  have hxq0 : x * q₀ + 1 = Q := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσq1] at hgeom; dsimp only [x, Q]; linarith
  have hQ_ge5 : 5 ≤ Q := by
    calc 5 ≤ q₁ := hq₁_ge5
      _ = q₁ ^ 1 := (pow_one q₁).symm
      _ ≤ q₁ ^ (2 * e₁ + 1) := Nat.pow_le_pow_right hq₁_p.pos (by omega)
  have hpoly_g : x ^ 2 * (q₀ ^ 2 + q₀ + 1) = Q * (Q + x - 2) + (x ^ 2 - x + 1) := by
    have hxq0z : (x : ℤ) * (q₀ : ℤ) = (Q : ℤ) - 1 := by
      have h1 : (x : ℤ) * (q₀ : ℤ) + 1 = (Q : ℤ) := by exact_mod_cast hxq0
      linarith
    zify [show 2 ≤ Q + x by omega, show x ≤ x ^ 2 by omega]
    have : (x : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + (q₀ : ℤ) + 1) =
        ((x : ℤ) * (q₀ : ℤ)) ^ 2 + (x : ℤ) * ((x : ℤ) * (q₀ : ℤ)) + (x : ℤ) ^ 2 := by ring
    rw [this, hxq0z]; ring
  have hqb_lt_x2 : q₁ ^ b < x ^ 2 := by
    have hqb_dvd_lhs : q₁ ^ b ∣ x ^ 2 * (q₀ ^ 2 + q₀ + 1) := by
      rw [← hpg, hg_eq]; exact ⟨x ^ 2 * 3 * P.p, by ring⟩
    have hqb_dvd_Q : q₁ ^ b ∣ Q := Nat.pow_dvd_pow q₁ (by omega : b ≤ 2 * e₁ + 1)
    have hqb_dvd_rem : q₁ ^ b ∣ x ^ 2 - x + 1 := by
      rw [hpoly_g] at hqb_dvd_lhs
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hqb_dvd_Q _)).mp hqb_dvd_lhs
    have hle := Nat.le_of_dvd (by omega : 0 < x ^ 2 - x + 1) hqb_dvd_rem
    omega
  have hg_lt : g < 3 * x ^ 2 := by rw [hg_eq]; omega
  have hM2_lt : M₂ < 6 * x ^ 4 := by
    have hx_le_g : x ≤ x ^ 2 * (g + 1) := by nlinarith
    have h1 : x ^ 2 * (g + 1) ≤ x ^ 2 * (3 * x ^ 2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : M₂ ≤ x ^ 2 * (g + 1) := by dsimp only [M₂]; omega
    have h3 : x ^ 2 * (3 * x ^ 2) < 6 * x ^ 4 := by nlinarith
    omega
  have hr_ne_q0 : r ≠ q₀ := fun h ↦ hr_not_d (by rw [h, hpf]; simp)
  have hσr_dvd_d : σ 1 (r ^ (2 * er)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd hr_m hr_ne_q0
  have hf₁_le : f₁ ≤ 2 * e₁ := by
    have h1 : q₁ ^ f₁ ∣ P.index := dvd_trans ⟨q₀ * 3 ^ f₂, by rw [hσr]; ring⟩ hσr_dvd_d
    have h2 : f₁ ≤ P.index.factorization q₁ :=
      (hq₁_p.pow_dvd_iff_le_factorization (index_pos_b5 P).ne').mp h1
    have h3 : P.index.factorization q₁ ≤ (P.m ^ 2).factorization q₁ :=
      (Nat.factorization_le_iff_dvd (index_pos_b5 P).ne' (pow_ne_zero 2 (m_pos_b5 P).ne')).mpr hd_m2 q₁
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h3
    omega
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h1 := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h1
    linarith
  have hr_pow_dvd_p1 : r ^ (2 * er) ∣ P.p + 1 := by
    have hpm : (P.p + 1) * P.index = 2 * P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [hp1_eq]; ring
    have hr_dvd_m2 : r ^ (2 * er) ∣ 2 * P.m ^ 2 := by
      have hrm : r ^ er ∣ P.m := Nat.ordProj_dvd P.m r
      have hrm2 : r ^ (2 * er) ∣ P.m ^ 2 := by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hrm 2
      exact dvd_mul_of_dvd_right hrm2 2
    rw [← hpm] at hr_dvd_m2
    have hcop_r_d : Nat.Coprime (r ^ (2 * er)) P.index :=
      Nat.Coprime.pow_left _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
        hr_not_d (Nat.mem_primeFactors.mpr ⟨hr_p, hd, (index_pos_b5 P).ne'⟩))
    exact hcop_r_d.dvd_mul_right.mp hr_dvd_m2
  obtain ⟨L, hL_eq⟩ := hr_pow_dvd_p1
  set Y := q₁ ^ f₁
  set C₁ := q₁ ^ (2 * e₁ + 1 - f₁)
  set R := r ^ (2 * er)
  set S_tail := σ 1 (r ^ (2 * er - 1))
  have hC1Y : C₁ * Y = Q := by
    dsimp only [C₁, Y, Q]; rw [← pow_add, show 2 * e₁ + 1 - f₁ + f₁ = 2 * e₁ + 1 by omega]
  have hσr_split : σ 1 (r ^ (2 * er)) = R + S_tail := by
    dsimp only [R, S_tail]
    rw [sigma_one_prime_pow hr_p, sigma_one_prime_pow hr_p]
    have hsub : 2 * er - 1 + 1 = 2 * er := by omega
    rw [hsub, Finset.sum_range_succ]; ring
  have hEqI : x * (R + S_tail) + 3 ^ f₂ * Y = 3 ^ f₂ * C₁ * Y ^ 2 := by
    have h1 : x * (R + S_tail) = (x * q₀) * (3 ^ f₂ * Y) := by
      rw [← hσr_split, hσr]; dsimp only [Y]; ring
    have h2 : x * q₀ + 1 = C₁ * Y := by rw [hC1Y]; exact hxq0
    calc x * (R + S_tail) + 3 ^ f₂ * Y = (x * q₀) * (3 ^ f₂ * Y) + 1 * (3 ^ f₂ * Y) := by rw [h1, one_mul]
      _ = (x * q₀ + 1) * (3 ^ f₂ * Y) := by ring
      _ = (C₁ * Y) * (3 ^ f₂ * Y) := by rw [h2]
      _ = 3 ^ f₂ * C₁ * Y ^ 2 := by ring
  have hgp1 : g * (L * R) = q₀ ^ 2 + q₀ + 1 + g := by
    have : L * R = P.p + 1 := by rw [mul_comm, ← hL_eq]
    rw [this]; linarith [hpg]
  have hrS_lt : r * S_tail < 2 * R := by
    have hgeom_r := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er - 1)
    have hsub : 2 * er - 1 + 1 = 2 * er := by omega
    rw [hsub] at hgeom_r
    have hlt1 : (r - 1) * S_tail < R := by dsimp only [R, S_tail]; omega
    calc r * S_tail ≤ 2 * (r - 1) * S_tail := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((r - 1) * S_tail) := by ring
      _ < 2 * R := Nat.mul_lt_mul_of_pos_left hlt1 (by decide)
  have h2S_lt_R : 2 * S_tail < R := by
    have h5 : 5 * S_tail < 2 * R := lt_of_le_of_lt (Nat.mul_le_mul_right _ hr_ge5) hrS_lt
    omega
  have hElim_pair := elim_pure_nat_b5 hx_ge4 hg_ge3 (hC1Y.symm ▸ hQ_ge5)
    (pow_pos hq₁_p.pos _) (pow_pos hq₁_p.pos _) (pow_pos hr_p.pos _) (pow_pos (by decide) f₂)
    (hC1Y.symm ▸ hxq0) hEqI hgp1 h2S_lt_R
  have hMain_le : x * R ≤ 3 ^ f₂ * (x - 1) * C₁ * Y + C₁ * x * S_tail + 3 ^ f₂ * M₂ := hElim_pair.1
  have hCY2_lt_2xR : 3 ^ f₂ * C₁ * Y ^ 2 < 2 * x * R := hElim_pair.2
  refine ⟨hx_ge4, hg_ge3, hg_lt, hM2_lt, hf₁_le, ?_⟩
  set T₁ := 3 ^ f₂ * (x - 1) * C₁ * Y
  set T₂ := C₁ * x * S_tail
  set T₃ := 3 ^ f₂ * M₂
  have h3max : x * R ≤ 3 * T₁ ∨ x * R ≤ 3 * T₂ ∨ x * R ≤ 3 * T₃ := by
    by_contra h
    push Not at h
    exact absurd hMain_le (by linarith [h.1, h.2.1, h.2.2])
  rcases h3max with hT1 | hT2 | hT3
  · right; left
    have h1 : 3 ^ f₂ * C₁ * Y ^ 2 < 6 * x * (3 ^ f₂ * C₁ * Y) := by
      have hle1 : 2 * (3 * T₁) ≤ 6 * x * (3 ^ f₂ * C₁ * Y) := by
        dsimp only [T₁]
        have := Nat.mul_le_mul_right (3 ^ f₂ * C₁ * Y) (Nat.sub_le x 1)
        linarith
      linarith
    have h2 : (3 ^ f₂ * C₁ * Y) * Y < (3 ^ f₂ * C₁ * Y) * (6 * x) := by
      calc (3 ^ f₂ * C₁ * Y) * Y = 3 ^ f₂ * C₁ * Y ^ 2 := by ring
        _ < 6 * x * (3 ^ f₂ * C₁ * Y) := h1
        _ = (3 ^ f₂ * C₁ * Y) * (6 * x) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  · right; right
    have hR_le : R ≤ 3 * C₁ * S_tail := by
      have : x * R ≤ x * (3 * C₁ * S_tail) := by dsimp only [T₂] at hT2; linarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hr_lt : r < 6 * C₁ := by
      have h1 : r * R < (6 * C₁) * R := by
        calc r * R ≤ r * (3 * C₁ * S_tail) := Nat.mul_le_mul_left r hR_le
          _ = 3 * C₁ * (r * S_tail) := by ring
          _ < 3 * C₁ * (2 * R) := Nat.mul_lt_mul_of_pos_left hrS_lt (by positivity)
          _ = (6 * C₁) * R := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hR_lt : R < (6 * C₁) ^ (2 * er) := Nat.pow_lt_pow_left hr_lt (by omega)
    have hCY2_lt : C₁ * Y ^ 2 < 2 * x * (6 * C₁) ^ (2 * er) := by
      have h1 : C₁ * Y ^ 2 ≤ 3 ^ f₂ * C₁ * Y ^ 2 := by
        have := Nat.mul_le_mul_right (C₁ * Y ^ 2) (Nat.one_le_pow f₂ 3 (by decide))
        simpa [mul_assoc] using this
      calc C₁ * Y ^ 2 ≤ 3 ^ f₂ * C₁ * Y ^ 2 := h1
        _ < 2 * x * R := hCY2_lt_2xR
        _ < 2 * x * (6 * C₁) ^ (2 * er) := Nat.mul_lt_mul_of_pos_left hR_lt (by omega)
    have hpow_split : (6 * C₁) ^ (2 * er) = C₁ * (6 ^ (2 * er) * C₁ ^ (2 * er - 1)) := by
      rw [mul_pow]
      have hsub : (2 * er - 1) + 1 = 2 * er := by omega
      have hCpow : C₁ ^ (2 * er) = C₁ ^ (2 * er - 1) * C₁ := by
        conv_lhs => rw [← hsub]
        rw [pow_succ]
      rw [hCpow]; ring
    rw [hpow_split] at hCY2_lt
    have hmul : C₁ * Y ^ 2 < C₁ * (2 * 6 ^ (2 * er) * x * C₁ ^ (2 * er - 1)) := by linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  · left
    have h1 : 3 ^ f₂ * (C₁ * Y ^ 2) < 3 ^ f₂ * (6 * M₂) := by dsimp only [T₃] at hT3; linarith
    have h2 : C₁ * Y ^ 2 < 6 * M₂ := Nat.lt_of_mul_lt_mul_left h1
    have h3 : Q ≤ C₁ * Y ^ 2 := by
      rw [← hC1Y]; calc C₁ * Y = C₁ * Y * 1 := (mul_one _).symm
        _ ≤ C₁ * Y * Y := Nat.mul_le_mul_left _ (pow_pos hq₁_p.pos f₁)
        _ = C₁ * Y ^ 2 := by ring
    exact lt_of_le_of_lt h3 h2

/-! ### Théorème 3 — Borne uniforme `B5` (`c₁ = 1` via `t ≠ r`) : `q₁ < K^11 ∧ 3^(2e₂) < K^11` -/

private theorem b5_c1_eq_one_et1_b5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ e₂ t ut wt : ℕ}
    (hq₁_p : q₁.Prime) (hq₁_ne3 : q₁ ≠ 3) (he₂ : 1 ≤ e₂)
    (ht_p : t.Prime) (hut : 1 ≤ ut)
    (h2q1 : 2 * q₁ + 1 = 3 ^ (2 * e₂ + 1))
    (hwt_le : wt ≤ 2 * e₂)
    (hσt : σ 1 (t ^ 2) = q₁ ^ ut * 3 ^ wt) :
    (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hphi3 : t ^ 2 + t + 1 = q₁ ^ ut * 3 ^ wt := by
    rw [sigma_one_prime_pow ht_p] at hσt
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hσt
    linarith
  have hwt_le1 : wt ≤ 1 := by
    by_contra h2
    have h9 : 9 ∣ t ^ 2 + t + 1 := by
      rw [hphi3]
      have : 9 ∣ 3 ^ wt := ⟨3 ^ (wt - 2), by
        rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, show 2 + (wt - 2) = wt by omega]⟩
      exact dvd_mul_of_dvd_right this _
    exact not_nine_dvd_phi3_b5 t h9
  have hquad : (2 * t + 1) ^ 2 + 3 = 4 * q₁ ^ ut * 3 ^ wt := by nlinarith
  by_cases hut1 : ut = 1
  · rw [hut1, pow_one] at hquad
    rcases (show wt = 0 ∨ wt = 1 by omega) with rfl | rfl
    · have heq : (2 * t + 1) ^ 2 + 5 = 2 * 3 ^ (2 * e₂ + 1) := by
        rw [pow_zero, mul_one] at hquad; omega
      have hcop : Nat.Coprime ((2 * t + 1) ^ 2) 5 := by
        refine Nat.Coprime.pow_left 2 (Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr fun h5 ↦ ?_).symm
        have h5_rhs : 5 ∣ 2 * 3 ^ (2 * e₂ + 1) := by
          rw [← heq]; exact dvd_add (dvd_pow h5 (by decide)) (dvd_refl 5)
        have hcop5 : Nat.Coprime 5 (2 * 3 ^ (2 * e₂ + 1)) :=
          Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right _ (by decide))
        exact absurd (Nat.dvd_gcd (dvd_refl 5) h5_rhs) (by rw [hcop5]; decide)
      have hrad : radical ((2 * t + 1) ^ 2 * 5 * (2 * 3 ^ (2 * e₂ + 1))) ≤ 30 * (2 * t + 1) := by
        apply radical_le_of_prime_dvd_b5 (by positivity)
        intro w hw hd
        rcases hw.dvd_mul.mp hd with h1 | h2
        · rcases hw.dvd_mul.mp h1 with h1a | h1b
          · exact dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h1a) 30
          · exact dvd_mul_of_dvd_left (dvd_trans h1b (by decide : 5 ∣ 30)) _
        · rcases hw.dvd_mul.mp h2 with h2a | h2b
          · exact dvd_mul_of_dvd_left (dvd_trans h2a (by decide : 2 ∣ 30)) _
          · exact dvd_mul_of_dvd_left (dvd_trans (hw.dvd_of_dvd_pow h2b) (by decide : 3 ∣ 30)) _
      have habc := abc_480_b5 K hABC (by positivity) (by decide) heq hcop hrad
      have h30 : (30 : ℝ) < K0 ^ 2 := by nlinarith
      have hsq : ((2 * t + 1 : ℕ) : ℝ) ^ 2 < ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show (2 * t + 1) ^ 2 < 2 * 3 ^ (2 * e₂ + 1) by omega)
      have hpow2 : (((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480) ^ 2 <
          (K0 ^ 480 * (K0 ^ 2 * ((2 * t + 1 : ℕ) : ℝ)) ^ 481) ^ 2 := by
        refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
        calc ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480
            < K0 ^ 480 * ((30 * (2 * t + 1) : ℕ) : ℝ) ^ 481 := habc
          _ = K0 ^ 480 * ((30 : ℝ) * ((2 * t + 1 : ℕ) : ℝ)) ^ 481 := by push_cast; rfl
          _ < K0 ^ 480 * (K0 ^ 2 * ((2 * t + 1 : ℕ) : ℝ)) ^ 481 := by gcongr
      set C := ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ)
      have hC_pos : 0 < C := by positivity
      have h1 : C ^ 960 < K0 ^ 2884 * C ^ 481 := by
        calc C ^ 960 = (C ^ 480) ^ 2 := (pow_mul_eq_b5 (by decide : 480 * 2 = 960)).symm
          _ < (K0 ^ 480 * (K0 ^ 2 * ((2 * t + 1 : ℕ) : ℝ)) ^ 481) ^ 2 := hpow2
          _ = (K0 ^ 480) ^ 2 * (((K0 ^ 2) ^ 481) ^ 2 * (((2 * t + 1 : ℕ) : ℝ) ^ 481) ^ 2) := by
              rw [mul_pow, mul_pow, mul_pow]
          _ = K0 ^ 2884 * (((2 * t + 1 : ℕ) : ℝ) ^ 2) ^ 481 := by
              rw [pow_mul_eq_b5 (by decide : 480 * 2 = 960),
                pow_mul_eq_b5 (by decide : 2 * 481 = 962),
                pow_mul_eq_b5 (by decide : 962 * 2 = 1924),
                ← pow_mul ((2 * t + 1 : ℕ) : ℝ) 481 2, mul_comm 481 2, pow_mul,
                ← mul_assoc, pow_add_eq_b5 (by decide : 960 + 1924 = 2884)]
          _ < K0 ^ 2884 * C ^ 481 := by gcongr
      have hred : C ^ 479 < K0 ^ 2884 := by
        have h2 : C ^ 479 * C ^ 481 < K0 ^ 2884 * C ^ 481 := by
          rw [pow_add_eq_b5 (by decide : 479 + 481 = 960)]; exact h1
        exact lt_of_mul_lt_mul_right h2 (pow_nonneg hC_pos.le 481)
      have hC_lt : C < K0 ^ 7 := lt_pow_of_pow_lt_pow_b5 hK1 hred (by decide)
      calc (q₁ : ℝ) < C := by dsimp only [C]; exact_mod_cast (show q₁ < 2 * 3 ^ (2 * e₂ + 1) by omega)
        _ < K0 ^ 7 := hC_lt
        _ ≤ K0 ^ 11 := pow_le_pow_right₀ hK1 (by decide)
    · have h3_dvd_2t1 : 3 ∣ 2 * t + 1 := by
        have : 3 ∣ (2 * t + 1) ^ 2 := by
          have h3' : (2 * t + 1) ^ 2 + 3 = 12 * q₁ := by omega
          exact (Nat.dvd_add_left (dvd_refl 3)).mp (h3'.symm ▸ ⟨4 * q₁, by ring⟩)
        exact Nat.prime_three.dvd_of_dvd_pow this
      obtain ⟨y, hy⟩ := h3_dvd_2t1
      have heq : y ^ 2 + 1 = 2 * 3 ^ (2 * e₂) := by
        have h1 : 9 * y ^ 2 + 9 = 18 * 3 ^ (2 * e₂) := by
          have hpow3 : 3 ^ (2 * e₂ + 1) = 3 * 3 ^ (2 * e₂) := by rw [pow_succ']
          rw [pow_one, hy] at hquad; nlinarith
        omega
      have hy_pos : 0 < y := by omega
      have hrad : radical (y ^ 2 * 1 * (2 * 3 ^ (2 * e₂))) ≤ 6 * y := by
        apply radical_le_of_prime_dvd_b5 (by positivity)
        intro w hw hd
        rcases hw.dvd_mul.mp hd with h1 | h2
        · rcases hw.dvd_mul.mp h1 with h1a | h1b
          · exact dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h1a) 6
          · exact absurd h1b hw.not_dvd_one
        · rcases hw.dvd_mul.mp h2 with h2a | h2b
          · exact dvd_mul_of_dvd_left (dvd_trans h2a (by decide : 2 ∣ 6)) _
          · exact dvd_mul_of_dvd_left (dvd_trans (hw.dvd_of_dvd_pow h2b) (by decide : 3 ∣ 6)) _
      have habc := abc_480_b5 K hABC (by positivity) (by decide) heq (Nat.coprime_one_right _) hrad
      have h6 : (6 : ℝ) < K0 := by linarith
      set C := ((2 * 3 ^ (2 * e₂) : ℕ) : ℝ)
      have hC_pos : 0 < C := by positivity
      have hy2 : (y : ℝ) ^ 2 < C := by
        dsimp only [C]; exact_mod_cast (show y ^ 2 < 2 * 3 ^ (2 * e₂) by omega)
      have h1 : C ^ 960 < K0 ^ 1922 * C ^ 481 := by
        have hstep : C ^ 480 < K0 ^ 480 * (K0 * (y : ℝ)) ^ 481 :=
          lt_of_lt_of_le habc (by
            have : ((6 * y : ℕ) : ℝ) ≤ K0 * (y : ℝ) := by push_cast; gcongr
            gcongr)
        calc C ^ 960 = (C ^ 480) ^ 2 := (pow_mul_eq_b5 (by decide : 480 * 2 = 960)).symm
          _ < (K0 ^ 480 * (K0 * (y : ℝ)) ^ 481) ^ 2 := pow_lt_pow_left₀ hstep (by positivity) (by decide)
          _ = (K0 ^ 480) ^ 2 * ((K0 ^ 481) ^ 2 * ((y : ℝ) ^ 481) ^ 2) := by rw [mul_pow, mul_pow, mul_pow]
          _ = K0 ^ 1922 * ((y : ℝ) ^ 2) ^ 481 := by
              rw [pow_mul_eq_b5 (by decide : 480 * 2 = 960),
                pow_mul_eq_b5 (by decide : 481 * 2 = 962),
                ← pow_mul (y : ℝ) 481 2, mul_comm 481 2, pow_mul, ← mul_assoc,
                pow_add_eq_b5 (by decide : 960 + 962 = 1922)]
          _ < K0 ^ 1922 * C ^ 481 := by gcongr
      have hred : C ^ 479 < K0 ^ 1922 := by
        have : C ^ 479 * C ^ 481 < K0 ^ 1922 * C ^ 481 := by
          rw [pow_add_eq_b5 (by decide : 479 + 481 = 960)]; exact h1
        exact lt_of_mul_lt_mul_right this (pow_nonneg hC_pos.le 481)
      have hC_lt : C < K0 ^ 5 := lt_pow_of_pow_lt_pow_b5 hK1 hred (by decide)
      have hq1_lt_C : q₁ < 2 * 3 ^ (2 * e₂) := by
        have : 3 ^ (2 * e₂ + 1) = 3 * 3 ^ (2 * e₂) := by rw [pow_succ']
        omega
      calc (q₁ : ℝ) < C := by dsimp only [C]; exact_mod_cast hq1_lt_C
        _ < K0 ^ 5 := hC_lt
        _ ≤ K0 ^ 11 := pow_le_pow_right₀ hK1 (by decide)
  · by_cases hut2 : ut = 2
    · rw [hut2] at hphi3 hquad
      rcases (show wt = 0 ∨ wt = 1 by omega) with rfl | rfl
      · rw [pow_zero, mul_one] at hphi3
        have ht_pos : 0 < t := ht_p.pos
        have hlt : t ^ 2 < q₁ ^ 2 := by omega
        have hgt : q₁ ^ 2 < (t + 1) ^ 2 := by nlinarith
        have h1 : t < q₁ := by nlinarith
        have h2 : q₁ < t + 1 := by nlinarith
        omega
      · have hsq_eq : (2 * t + 1) ^ 2 = 3 ^ (2 * e₂ + 2) * (3 ^ (2 * e₂ + 1) - 2) := by
          have h1 : (2 * t + 1) ^ 2 + 3 = 3 * (2 * q₁) ^ 2 := by rw [pow_one] at hquad; linarith
          have h2 : 2 * q₁ = 3 ^ (2 * e₂ + 1) - 1 := by omega
          have h3ge : 2 ≤ 3 ^ (2 * e₂ + 1) := by
            calc 2 ≤ 3 ^ 1 := by decide
              _ ≤ 3 ^ (2 * e₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h3pow : 3 ^ (2 * e₂ + 2) = 3 * 3 ^ (2 * e₂ + 1) := by rw [pow_succ']
          rw [h3pow]
          zify [show 1 ≤ 3 ^ (2 * e₂ + 1) by omega, h3ge] at h1 h2 ⊢
          rw [h2] at h1
          linarith [show 3 * ((3 : ℤ) ^ (2 * e₂ + 1) - 1) ^ 2 - 3 =
            3 * (3 : ℤ) ^ (2 * e₂ + 1) * ((3 : ℤ) ^ (2 * e₂ + 1) - 2) by ring]
        have h3pow_dvd : 3 ^ (e₂ + 1) ∣ 2 * t + 1 := by
          have hpow2 : (3 ^ (e₂ + 1)) ^ 2 = 3 ^ (2 * e₂ + 2) := by rw [← pow_mul]; ring_nf
          have hd : (3 ^ (e₂ + 1)) ^ 2 ∣ (2 * t + 1) ^ 2 :=
            ⟨3 ^ (2 * e₂ + 1) - 2, by rw [hsq_eq, ← hpow2]⟩
          exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
        obtain ⟨y, hy⟩ := h3pow_dvd
        have hy_eq : y ^ 2 + 2 = 3 ^ (2 * e₂ + 1) := by
          have hpow2 : (3 ^ (e₂ + 1)) ^ 2 = 3 ^ (2 * e₂ + 2) := by rw [← pow_mul]; ring_nf
          have h1 : 3 ^ (2 * e₂ + 2) * y ^ 2 = 3 ^ (2 * e₂ + 2) * (3 ^ (2 * e₂ + 1) - 2) := by
            rw [← hsq_eq, hy, mul_pow, hpow2]
          have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) (2 * e₂ + 2)) h1
          have h3ge : 2 ≤ 3 ^ (2 * e₂ + 1) := by
            calc 2 ≤ 3 ^ 1 := by decide
              _ ≤ 3 ^ (2 * e₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hy_odd : Odd y := by
          have h3odd : Odd (3 ^ (2 * e₂ + 1)) := Odd.pow (by decide)
          have hy2odd : Odd (y ^ 2) := by
            rcases Nat.even_or_odd (y ^ 2) with he | ho
            · exfalso; rcases he with ⟨k, hk⟩
              have : Even (3 ^ (2 * e₂ + 1)) := ⟨k + 1, by omega⟩
              exact (Nat.not_even_iff_odd.mpr h3odd) this
            · exact ho
          rcases Nat.even_or_odd y with ⟨k, rfl⟩ | hy
          · exfalso
            have : Even ((k + k) ^ 2) := ⟨2 * k ^ 2, by ring⟩
            exact (Nat.not_even_iff_odd.mpr hy2odd) this
          · exact hy
        have hy_pos : 0 < y := by rcases hy_odd with ⟨k, rfl⟩; omega
        have hcop : Nat.Coprime (y ^ 2) 2 :=
          Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
            (fun h2 ↦ (Nat.not_even_iff_odd.mpr hy_odd) (even_iff_two_dvd.mpr h2))).symm
        have hrad : radical (y ^ 2 * 2 * 3 ^ (2 * e₂ + 1)) ≤ 6 * y := by
          apply radical_le_of_prime_dvd_b5 (by positivity)
          intro w hw hd
          rcases hw.dvd_mul.mp hd with h1 | h2
          · rcases hw.dvd_mul.mp h1 with h1a | h1b
            · exact dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h1a) 6
            · exact dvd_mul_of_dvd_left (dvd_trans h1b (by decide : 2 ∣ 6)) _
          · exact dvd_mul_of_dvd_left (dvd_trans (hw.dvd_of_dvd_pow h2) (by decide : 3 ∣ 6)) _
        have habc := abc_480_b5 K hABC (by positivity) (by decide) hy_eq hcop hrad
        have h6 : (6 : ℝ) < K0 := by linarith
        set C := ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ)
        have hC_pos : 0 < C := by positivity
        have hy2 : (y : ℝ) ^ 2 < C := by
          dsimp only [C]; exact_mod_cast (show y ^ 2 < 3 ^ (2 * e₂ + 1) by omega)
        have h1 : C ^ 960 < K0 ^ 1922 * C ^ 481 := by
          have hstep : C ^ 480 < K0 ^ 480 * (K0 * (y : ℝ)) ^ 481 :=
            lt_of_lt_of_le habc (by
              have : ((6 * y : ℕ) : ℝ) ≤ K0 * (y : ℝ) := by push_cast; gcongr
              gcongr)
          calc C ^ 960 = (C ^ 480) ^ 2 := (pow_mul_eq_b5 (by decide : 480 * 2 = 960)).symm
            _ < (K0 ^ 480 * (K0 * (y : ℝ)) ^ 481) ^ 2 := pow_lt_pow_left₀ hstep (by positivity) (by decide)
            _ = (K0 ^ 480) ^ 2 * ((K0 ^ 481) ^ 2 * ((y : ℝ) ^ 481) ^ 2) := by rw [mul_pow, mul_pow, mul_pow]
            _ = K0 ^ 1922 * ((y : ℝ) ^ 2) ^ 481 := by
                rw [pow_mul_eq_b5 (by decide : 480 * 2 = 960),
                  pow_mul_eq_b5 (by decide : 481 * 2 = 962),
                  ← pow_mul (y : ℝ) 481 2, mul_comm 481 2, pow_mul, ← mul_assoc,
                  pow_add_eq_b5 (by decide : 960 + 962 = 1922)]
            _ < K0 ^ 1922 * C ^ 481 := by gcongr
        have hred : C ^ 479 < K0 ^ 1922 := by
          have : C ^ 479 * C ^ 481 < K0 ^ 1922 * C ^ 481 := by
            rw [pow_add_eq_b5 (by decide : 479 + 481 = 960)]; exact h1
          exact lt_of_mul_lt_mul_right this (pow_nonneg hC_pos.le 481)
        have hC_lt : C < K0 ^ 5 := lt_pow_of_pow_lt_pow_b5 hK1 hred (by decide)
        calc (q₁ : ℝ) < C := by dsimp only [C]; exact_mod_cast (show q₁ < 3 ^ (2 * e₂ + 1) by omega)
          _ < K0 ^ 5 := hC_lt
          _ ≤ K0 ^ 11 := pow_le_pow_right₀ hK1 (by decide)
    · have hut3 : 3 ≤ ut := by omega
      have hq1_pos : 0 < q₁ := hq₁_p.pos
      have hstep_ut3 : ∀ z : ℕ, 0 < z → ((z : ℝ) ^ 2 < ((4 * q₁ ^ ut : ℕ) : ℝ)) →
          (((4 * q₁ ^ ut : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((6 * q₁ * z : ℕ) : ℝ) ^ 481) →
          (q₁ : ℝ) < K0 ^ 11 := by
        intro z hz_pos hz2 habc
        set C := ((4 * q₁ ^ ut : ℕ) : ℝ)
        have hC_pos : 0 < C := by dsimp only [C]; positivity
        have h6 : (6 : ℝ) < K0 := by linarith
        have h1 : C ^ 960 < K0 ^ 1922 * (q₁ : ℝ) ^ 962 * C ^ 481 := by
          have hst : C ^ 480 < K0 ^ 480 * (K0 * (q₁ : ℝ) * (z : ℝ)) ^ 481 :=
            lt_of_lt_of_le habc (by
              have : ((6 * q₁ * z : ℕ) : ℝ) ≤ K0 * (q₁ : ℝ) * (z : ℝ) := by push_cast; gcongr
              gcongr)
          calc C ^ 960 = (C ^ 480) ^ 2 := (pow_mul_eq_b5 (by decide : 480 * 2 = 960)).symm
            _ < (K0 ^ 480 * (K0 * (q₁ : ℝ) * (z : ℝ)) ^ 481) ^ 2 :=
                pow_lt_pow_left₀ hst (by positivity) (by decide)
            _ = (K0 ^ 480) ^ 2 * ((K0 ^ 481) ^ 2 * ((q₁ : ℝ) ^ 481) ^ 2 * ((z : ℝ) ^ 481) ^ 2) := by
                rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
            _ = K0 ^ 1922 * (q₁ : ℝ) ^ 962 * ((z : ℝ) ^ 2) ^ 481 := by
                rw [pow_mul_eq_b5 (by decide : 480 * 2 = 960),
                  pow_mul_eq_b5 (by decide : 481 * 2 = 962),
                  pow_mul_eq_b5 (by decide : 481 * 2 = 962),
                  ← pow_mul (z : ℝ) 481 2, mul_comm 481 2, pow_mul, ← mul_assoc, ← mul_assoc,
                  pow_add_eq_b5 (by decide : 960 + 962 = 1922)]
            _ < K0 ^ 1922 * (q₁ : ℝ) ^ 962 * C ^ 481 := by gcongr
        have hred : C ^ 479 < K0 ^ 1922 * (q₁ : ℝ) ^ 962 := by
          have : C ^ 479 * C ^ 481 < (K0 ^ 1922 * (q₁ : ℝ) ^ 962) * C ^ 481 := by
            rw [pow_add_eq_b5 (by decide : 479 + 481 = 960)]; exact h1
          exact lt_of_mul_lt_mul_right this (pow_nonneg hC_pos.le 481)
        have hq3_le_C : (q₁ : ℝ) ^ 3 ≤ C := by
          have hnat : q₁ ^ 3 ≤ 4 * q₁ ^ ut := by
            calc q₁ ^ 3 ≤ q₁ ^ ut := Nat.pow_le_pow_right hq₁_p.pos hut3
              _ ≤ 4 * q₁ ^ ut := Nat.le_mul_of_pos_left _ (by decide)
          dsimp only [C]; exact_mod_cast hnat
        have hq_pow : (q₁ : ℝ) ^ 1437 < K0 ^ 1922 * (q₁ : ℝ) ^ 962 := by
          calc (q₁ : ℝ) ^ 1437 = ((q₁ : ℝ) ^ 3) ^ 479 :=
                (pow_mul_eq_b5 (by decide : 3 * 479 = 1437)).symm
            _ ≤ C ^ 479 := pow_le_pow_left₀ (by positivity) hq3_le_C 479
            _ < K0 ^ 1922 * (q₁ : ℝ) ^ 962 := hred
        have hq_red : (q₁ : ℝ) ^ 475 < K0 ^ 1922 := by
          have : (q₁ : ℝ) ^ 475 * (q₁ : ℝ) ^ 962 < K0 ^ 1922 * (q₁ : ℝ) ^ 962 := by
            rw [pow_add_eq_b5 (by decide : 475 + 962 = 1437)]; exact hq_pow
          exact lt_of_mul_lt_mul_right this (by positivity)
        exact lt_trans (lt_pow_of_pow_lt_pow_b5 hK1 hq_red (by decide : 1922 ≤ 5 * 475))
          (pow_lt_pow_right₀ (by linarith) (by decide : 5 < 11))
      rcases (show wt = 0 ∨ wt = 1 by omega) with rfl | rfl
      · rw [pow_zero, mul_one] at hquad
        have hcop : Nat.Coprime ((2 * t + 1) ^ 2) 3 := by
          refine Nat.Coprime.pow_left 2
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun h3 ↦ ?_).symm
          have h3_rhs : 3 ∣ 4 * q₁ ^ ut := by
            rw [← hquad]; exact dvd_add (dvd_pow h3 (by decide)) (dvd_refl 3)
          have h3q : 3 ∣ q₁ := by
            rcases Nat.prime_three.dvd_mul.mp h3_rhs with h4 | hq
            · exact absurd h4 (by decide)
            · exact Nat.prime_three.dvd_of_dvd_pow hq
          exact hq₁_ne3 ((hq₁_p.eq_one_or_self_of_dvd 3 h3q).resolve_left (by decide)).symm
        have hrad : radical ((2 * t + 1) ^ 2 * 3 * (4 * q₁ ^ ut)) ≤ 6 * q₁ * (2 * t + 1) := by
          apply radical_le_of_prime_dvd_b5 (by positivity)
          intro w hw hd
          rcases hw.dvd_mul.mp hd with h1 | h2
          · rcases hw.dvd_mul.mp h1 with h1a | h1b
            · exact dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h1a) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h1b (by decide : 3 ∣ 6)) _) _
          · rcases hw.dvd_mul.mp h2 with h2a | h2b
            · have hw2 : w ∣ 2 := hw.dvd_of_dvd_pow (show w ∣ 2 ^ 2 from h2a)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hw2 (by decide : 2 ∣ 6)) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h2b) 6) _
        have habc := abc_480_b5 K hABC (by positivity) (by decide) hquad hcop hrad
        exact hstep_ut3 (2 * t + 1) (by omega)
          (by exact_mod_cast (show (2 * t + 1) ^ 2 < 4 * q₁ ^ ut by omega)) habc
      · rw [pow_one] at hquad
        have h3_dvd : 3 ∣ 2 * t + 1 := by
          have : 3 ∣ (2 * t + 1) ^ 2 :=
            (Nat.dvd_add_left (dvd_refl 3)).mp (hquad.symm ▸ ⟨4 * q₁ ^ ut, by ring⟩)
          exact Nat.prime_three.dvd_of_dvd_pow this
        obtain ⟨y, hy⟩ := h3_dvd
        have heq : 3 * y ^ 2 + 1 = 4 * q₁ ^ ut := by rw [hy] at hquad; nlinarith
        have hy_pos : 0 < y := by omega
        have hrad : radical (3 * y ^ 2 * 1 * (4 * q₁ ^ ut)) ≤ 6 * q₁ * y := by
          apply radical_le_of_prime_dvd_b5 (by positivity)
          intro w hw hd
          rcases hw.dvd_mul.mp hd with h1 | h2
          · rcases hw.dvd_mul.mp h1 with h1a | h1b
            · rcases hw.dvd_mul.mp h1a with h3 | hy2
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h3 (by decide : 3 ∣ 6)) _) _
              · exact dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hy2) _
            · exact absurd h1b hw.not_dvd_one
          · rcases hw.dvd_mul.mp h2 with h2a | h2b
            · have hw2 : w ∣ 2 := hw.dvd_of_dvd_pow (show w ∣ 2 ^ 2 from h2a)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hw2 (by decide : 2 ∣ 6)) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h2b) 6) _
        have habc := abc_480_b5 K hABC (by positivity) (by decide) heq (Nat.coprime_one_right _) hrad
        exact hstep_ut3 y hy_pos (by exact_mod_cast (show y ^ 2 < 4 * q₁ ^ ut by nlinarith)) habc

private theorem b5_c1_eq_one_et_ge2_b5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ e₂ t et ut wt : ℕ}
    (hq₁_p : q₁.Prime)
    (ht_p : t.Prime) (ht_ge5 : 5 ≤ t) (het2 : 2 ≤ et) (hut : 1 ≤ ut)
    (h2q1 : 2 * q₁ + 1 = 3 ^ (2 * e₂ + 1))
    (h3wt_lt_q1 : 3 ^ wt < q₁)
    (hσt : σ 1 (t ^ (2 * et)) = q₁ ^ ut * 3 ^ wt) :
    (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hq1_pos : 0 < q₁ := hq₁_p.pos
  have ht_pos : 0 < t := ht_p.pos
  by_cases hut2 : 2 ≤ ut
  · have htm1_pos : 0 < t - 1 := by omega
    have hgeom : 1 + (t - 1) * q₁ ^ ut * 3 ^ wt = t ^ (2 * et + 1) := by
      have h := one_add_pred_mul_sigma_one_prime_pow ht_p (2 * et)
      rw [hσt] at h; linarith
    have hrad' : radical (1 * ((t - 1) * q₁ ^ ut * 3 ^ wt) * t ^ (2 * et + 1)) ≤ 3 * (t - 1) * t * q₁ := by
      apply radical_le_of_prime_dvd_b5 (by positivity)
      intro w hw hd
      rcases hw.dvd_mul.mp hd with h1 | h2
      · rcases hw.dvd_mul.mp h1 with h1a | h1b
        · exact absurd h1a hw.not_dvd_one
        · rcases hw.dvd_mul.mp h1b with h1ba | h1bb
          · rcases hw.dvd_mul.mp h1ba with ht1 | hqu
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht1 3) t) q₁
            · exact dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hqu) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hw.dvd_of_dvd_pow h1bb) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h2) _) _
    have hrad_le : radical (1 * ((t - 1) * q₁ ^ ut * 3 ^ wt) * t ^ (2 * et + 1)) ≤ 3 * t ^ 2 * q₁ := by
      refine le_trans hrad' ?_
      have := Nat.sub_le t 1
      have hle1 : 3 * (t - 1) * t ≤ 3 * t ^ 2 := by nlinarith
      exact Nat.mul_le_mul_right q₁ hle1
    have habc := abc_480_b5 K hABC (by decide) (by positivity) hgeom (Nat.coprime_one_left _) hrad_le
    have hq1_sq : q₁ ^ 2 < 2 * t ^ (2 * et) := by
      have h1 : q₁ ^ 2 ≤ q₁ ^ ut := Nat.pow_le_pow_right hq₁_p.pos hut2
      have h2 : q₁ ^ ut ≤ q₁ ^ ut * 3 ^ wt := Nat.le_mul_of_pos_right _ (by positivity)
      have h3 := sigma_prime_pow_lt_two_pow_b5 ht_p (e := 2 * et)
      omega
    have h3K : (3 : ℝ) < K0 := by linarith
    have h2K : (2 : ℝ) < K0 := by linarith
    have hsq : ((t : ℝ) ^ (2 * et + 1)) ^ 960 < K0 ^ 2403 * (t : ℝ) ^ (962 * et + 1924) := by
      have hst : ((t : ℝ) ^ (2 * et + 1)) ^ 480 < K0 ^ 480 * (K0 * (t : ℝ) ^ 2 * (q₁ : ℝ)) ^ 481 := by
        have hle : ((3 * t ^ 2 * q₁ : ℕ) : ℝ) ≤ K0 * (t : ℝ) ^ 2 * (q₁ : ℝ) := by push_cast; gcongr
        simpa [Nat.cast_pow] using lt_of_lt_of_le habc (by gcongr)
      have hq2r : (q₁ : ℝ) ^ 2 < K0 * (t : ℝ) ^ (2 * et) := by
        have hnat : ((q₁ ^ 2 : ℕ) : ℝ) < ((2 * t ^ (2 * et) : ℕ) : ℝ) := by exact_mod_cast hq1_sq
        push_cast at hnat
        calc (q₁ : ℝ) ^ 2 < 2 * (t : ℝ) ^ (2 * et) := hnat
          _ ≤ K0 * (t : ℝ) ^ (2 * et) := by gcongr
      calc ((t : ℝ) ^ (2 * et + 1)) ^ 960
          = (((t : ℝ) ^ (2 * et + 1)) ^ 480) ^ 2 := (pow_mul_eq_b5 (by decide : 480 * 2 = 960)).symm
        _ < (K0 ^ 480 * (K0 * (t : ℝ) ^ 2 * (q₁ : ℝ)) ^ 481) ^ 2 :=
            pow_lt_pow_left₀ hst (by positivity) (by decide)
        _ = (K0 ^ 480) ^ 2 * ((K0 ^ 481) ^ 2 * (((t : ℝ) ^ 2) ^ 481) ^ 2 * ((q₁ : ℝ) ^ 481) ^ 2) := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        _ = K0 ^ 1922 * (t : ℝ) ^ 1924 * ((q₁ : ℝ) ^ 2) ^ 481 := by
            rw [pow_mul_eq_b5 (by decide : 480 * 2 = 960),
              pow_mul_eq_b5 (by decide : 481 * 2 = 962),
              pow_mul_eq_b5 (by decide : 2 * 481 = 962),
              pow_mul_eq_b5 (by decide : 962 * 2 = 1924),
              ← pow_mul (q₁ : ℝ) 481 2, mul_comm 481 2, pow_mul, ← mul_assoc, ← mul_assoc,
              pow_add_eq_b5 (by decide : 960 + 962 = 1922)]
        _ < K0 ^ 1922 * (t : ℝ) ^ 1924 * (K0 * (t : ℝ) ^ (2 * et)) ^ 481 := by gcongr
        _ = K0 ^ 2403 * (t : ℝ) ^ (962 * et + 1924) := by
            rw [mul_pow, ← pow_mul, show 2 * et * 481 = 962 * et by ring]
            have hK : K0 ^ 1922 * K0 ^ 481 = K0 ^ 2403 := pow_add_eq_b5 (by decide : 1922 + 481 = 2403)
            have ht : (t : ℝ) ^ 1924 * (t : ℝ) ^ (962 * et) = (t : ℝ) ^ (962 * et + 1924) := by
              rw [← pow_add, add_comm]
            calc K0 ^ 1922 * (t : ℝ) ^ 1924 * (K0 ^ 481 * (t : ℝ) ^ (962 * et))
                = (K0 ^ 1922 * K0 ^ 481) * ((t : ℝ) ^ 1924 * (t : ℝ) ^ (962 * et)) := by ring
              _ = K0 ^ 2403 * (t : ℝ) ^ (962 * et + 1924) := by rw [hK, ht]
    have ht_pow : (t : ℝ) ^ (476 * et) < K0 ^ 2403 := by
      have hle_exp : 476 * et + (962 * et + 1924) ≤ (2 * et + 1) * 960 := by omega
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_p.pos
      have h1 : (t : ℝ) ^ (476 * et) * (t : ℝ) ^ (962 * et + 1924) <
          K0 ^ 2403 * (t : ℝ) ^ (962 * et + 1924) := by
        calc (t : ℝ) ^ (476 * et) * (t : ℝ) ^ (962 * et + 1924)
            = (t : ℝ) ^ (476 * et + (962 * et + 1924)) := (pow_add _ _ _).symm
          _ ≤ (t : ℝ) ^ ((2 * et + 1) * 960) := pow_le_pow_right₀ ht1 hle_exp
          _ = ((t : ℝ) ^ (2 * et + 1)) ^ 960 := by rw [pow_mul]
          _ < K0 ^ 2403 * (t : ℝ) ^ (962 * et + 1924) := hsq
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have htet_lt : (t : ℝ) ^ et < K0 ^ 6 := by
      have h1 : ((t : ℝ) ^ et) ^ 476 < K0 ^ 2403 := by rwa [← pow_mul, mul_comm]
      exact lt_pow_of_pow_lt_pow_b5 hK1 h1 (by decide)
    have hq1_lt7 : (q₁ : ℝ) < K0 ^ 7 := by
      have hq2 : (q₁ : ℝ) ^ 2 < (2 * (t : ℝ) ^ et) ^ 2 := by
        have hnat : ((q₁ ^ 2 : ℕ) : ℝ) < ((2 * t ^ (2 * et) : ℕ) : ℝ) := by exact_mod_cast hq1_sq
        push_cast at hnat
        calc (q₁ : ℝ) ^ 2 < 2 * (t : ℝ) ^ (2 * et) := hnat
          _ ≤ 4 * (t : ℝ) ^ (2 * et) := by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) t) (2 * et)]
          _ = (2 * (t : ℝ) ^ et) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm et 2]; norm_num
      have hq_le : (q₁ : ℝ) < 2 * (t : ℝ) ^ et := lt_of_pow_lt_pow_left₀ 2 (by positivity) hq2
      calc (q₁ : ℝ) < 2 * (t : ℝ) ^ et := hq_le
        _ < K0 * K0 ^ 6 := by gcongr
        _ = K0 ^ 7 := by ring
    exact lt_of_lt_of_le hq1_lt7 (pow_le_pow_right₀ hK1 (by decide))
  · have hut1 : ut = 1 := by omega
    rw [hut1, pow_one] at hσt
    have ht_odd : Odd t := ht_p.odd_of_ne_two (by omega)
    have h2_dvd_tm1 : 2 ∣ t - 1 := by rcases ht_odd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
    obtain ⟨ht_half, htm1_eq⟩ := h2_dvd_tm1
    have hth_ge2 : 2 ≤ ht_half := by omega
    have hElim_t : t ^ (2 * et + 1) + (ht_half * 3 ^ wt - 1) = ht_half * 3 ^ (2 * e₂ + 1 + wt) := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow ht_p (2 * et)
      rw [hσt, htm1_eq] at hgeom
      have hpow : 3 ^ (2 * e₂ + 1 + wt) = 3 ^ (2 * e₂ + 1) * 3 ^ wt := pow_add 3 _ _
      have hge1 : 1 ≤ ht_half * 3 ^ wt := Nat.mul_pos (by omega) (by positivity)
      rw [hpow]
      zify [hge1] at hgeom h2q1 ⊢; nlinarith
    have hcop_t : Nat.Coprime (t ^ (2 * et + 1)) (ht_half * 3 ^ wt - 1) := by
      apply Nat.Coprime.pow_left
      rw [ht_p.coprime_iff_not_dvd]
      intro htdvd
      have ht_dvd_rhs : t ∣ ht_half * 3 ^ (2 * e₂ + 1 + wt) := by
        rw [← hElim_t]; exact dvd_add (dvd_pow_self t (by omega)) htdvd
      rcases ht_p.dvd_mul.mp ht_dvd_rhs with h1 | h2
      · have : ht_half < t := by omega
        exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
      · have ht3 : t ∣ 3 := ht_p.dvd_of_dvd_pow h2
        exact absurd (Nat.le_of_dvd (by decide) ht3) (by omega)
    have hrad_t : radical (t ^ (2 * et + 1) * (ht_half * 3 ^ wt - 1) * (ht_half * 3 ^ (2 * e₂ + 1 + wt))) ≤
        3 * t * ht_half * (ht_half * 3 ^ wt - 1) := by
      apply radical_le_of_prime_dvd_b5 (by
        have : 1 ≤ ht_half * 3 ^ wt - 1 := by
          have : 2 ≤ ht_half * 3 ^ wt :=
            le_trans hth_ge2 (Nat.le_mul_of_pos_right _ (by positivity))
          omega
        positivity)
      intro w hw hd
      rcases hw.dvd_mul.mp hd with h1 | h2
      · rcases hw.dvd_mul.mp h1 with h1a | h1b
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h1a) 3) _) _
        · exact dvd_mul_of_dvd_right h1b _
      · rcases hw.dvd_mul.mp h2 with h2a | h2b
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2a _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hw.dvd_of_dvd_pow h2b) _) _) _
    have hrad_le_t3 : 3 * t * ht_half * (ht_half * 3 ^ wt - 1) ≤ t ^ 3 * 3 ^ wt := by
      have h2h : 2 * ht_half ≤ t := by omega
      have h1 : 3 * ht_half * ht_half ≤ t ^ 2 := by nlinarith
      have h2 : ht_half * 3 ^ wt - 1 ≤ ht_half * 3 ^ wt := Nat.sub_le _ 1
      calc 3 * t * ht_half * (ht_half * 3 ^ wt - 1)
          ≤ 3 * t * ht_half * (ht_half * 3 ^ wt) := Nat.mul_le_mul_left _ h2
        _ = t * (3 * ht_half * ht_half) * 3 ^ wt := by ring
        _ ≤ t * t ^ 2 * 3 ^ wt := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t h1)
        _ = t ^ 3 * 3 ^ wt := by ring
    have hrad_final : radical (t ^ (2 * et + 1) * (ht_half * 3 ^ wt - 1) * (ht_half * 3 ^ (2 * e₂ + 1 + wt))) ≤
        t ^ 3 * 3 ^ wt := le_trans hrad_t hrad_le_t3
    have hsub_pos : 0 < ht_half * 3 ^ wt - 1 := by
      have : 2 ≤ ht_half * 3 ^ wt :=
        le_trans hth_ge2 (Nat.le_mul_of_pos_right _ (by positivity))
      omega
    have habc := abc_480_b5 K hABC (by positivity) hsub_pos hElim_t hcop_t hrad_final
    have hC_ge : (t : ℝ) ^ (2 * et + 1) ≤ ((ht_half * 3 ^ (2 * e₂ + 1 + wt) : ℕ) : ℝ) := by
      exact_mod_cast (show t ^ (2 * et + 1) ≤ ht_half * 3 ^ (2 * e₂ + 1 + wt) by omega)
    have habc_t : ((t : ℝ) ^ (2 * et + 1)) ^ 480 < K0 ^ 480 * ((t : ℝ) ^ 3 * ((3 ^ wt : ℕ) : ℝ)) ^ 481 := by
      calc ((t : ℝ) ^ (2 * et + 1)) ^ 480
          ≤ ((ht_half * 3 ^ (2 * e₂ + 1 + wt) : ℕ) : ℝ) ^ 480 := pow_le_pow_left₀ (by positivity) hC_ge 480
        _ < K0 ^ 480 * ((t ^ 3 * 3 ^ wt : ℕ) : ℝ) ^ 481 := habc
        _ = K0 ^ 480 * ((t : ℝ) ^ 3 * ((3 ^ wt : ℕ) : ℝ)) ^ 481 := by push_cast; rfl
    by_cases het2_eq : et = 2
    · have hwt0 : wt = 0 := by
        by_contra hne0
        have h3_dvd_phi5 : 3 ∣ t ^ 4 + t ^ 3 + t ^ 2 + t + 1 := by
          have h1 : σ 1 (t ^ 4) = t ^ 4 + t ^ 3 + t ^ 2 + t + 1 := by
            rw [sigma_one_prime_pow ht_p]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
          rw [← h1, show (4 : ℕ) = 2 * et by omega, hσt]
          exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) q₁
        have ht_ndvd3 : ¬ 3 ∣ t := fun h3 ↦ by
          have ht3 := (ht_p.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)
          omega
        exact not_three_dvd_phi5_b5 t ht_ndvd3 h3_dvd_phi5
      rw [het2_eq, hwt0, pow_zero, Nat.cast_one, mul_one] at habc_t
      have ht_red : (t : ℝ) ^ 957 < K0 ^ 480 := by
        have h1 : (t : ℝ) ^ 957 * (t : ℝ) ^ 1443 < K0 ^ 480 * (t : ℝ) ^ 1443 := by
          calc (t : ℝ) ^ 957 * (t : ℝ) ^ 1443
              = (t : ℝ) ^ 2400 := pow_add_eq_b5 (by decide : 957 + 1443 = 2400)
            _ = ((t : ℝ) ^ (2 * 2 + 1)) ^ 480 :=
                (pow_mul_eq_b5 (by decide : (2 * 2 + 1) * 480 = 2400)).symm
            _ < K0 ^ 480 * ((t : ℝ) ^ 3) ^ 481 := habc_t
            _ = K0 ^ 480 * (t : ℝ) ^ 1443 := by rw [pow_mul_eq_b5 (by decide : 3 * 481 = 1443)]
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      have ht_lt1 : (t : ℝ) < K0 ^ 1 := lt_pow_of_pow_lt_pow_b5 hK1 ht_red (by decide)
      rw [pow_one] at ht_lt1
      have hq1_lt : q₁ < 2 * t ^ 4 := by
        have h := sigma_prime_pow_lt_two_pow_b5 ht_p (e := 4)
        rw [show (4 : ℕ) = 2 * et by omega, hσt, hwt0, pow_zero, mul_one] at h
        rw [show 2 * et = 4 by omega] at h; exact h
      have h2K : (2 : ℝ) < K0 := by linarith
      calc (q₁ : ℝ) < 2 * (t : ℝ) ^ 4 := by exact_mod_cast hq1_lt
        _ < K0 * K0 ^ 4 := by gcongr
        _ = K0 ^ 5 := by ring
        _ ≤ K0 ^ 11 := pow_le_pow_right₀ hK1 (by decide)
    · have het3 : 3 ≤ et := by omega
      have h3wt_sq : (3 ^ wt) ^ 2 < 2 * t ^ (2 * et) := by
        have h1 : (3 ^ wt) ^ 2 < q₁ * 3 ^ wt := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_right h3wt_lt_q1 (by positivity)
        have h2 := sigma_prime_pow_lt_two_pow_b5 ht_p (e := 2 * et)
        rw [hσt] at h2; omega
      have h2K : (2 : ℝ) < K0 := by linarith
      have hsq : ((t : ℝ) ^ (2 * et + 1)) ^ 960 < K0 ^ 1441 * (t : ℝ) ^ (962 * et + 2886) := by
        have h3r : ((3 ^ wt : ℕ) : ℝ) ^ 2 < K0 * (t : ℝ) ^ (2 * et) := by
          have hnat : ((3 ^ wt : ℕ) : ℝ) ^ 2 < 2 * (t : ℝ) ^ (2 * et) := by
            calc ((3 ^ wt : ℕ) : ℝ) ^ 2 = (((3 ^ wt) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
              _ < ((2 * t ^ (2 * et) : ℕ) : ℝ) := Nat.cast_lt.mpr h3wt_sq
              _ = 2 * (t : ℝ) ^ (2 * et) := by push_cast; rfl
          calc ((3 ^ wt : ℕ) : ℝ) ^ 2 < 2 * (t : ℝ) ^ (2 * et) := hnat
            _ ≤ K0 * (t : ℝ) ^ (2 * et) := by gcongr
        calc ((t : ℝ) ^ (2 * et + 1)) ^ 960
            = (((t : ℝ) ^ (2 * et + 1)) ^ 480) ^ 2 := (pow_mul_eq_b5 (by decide : 480 * 2 = 960)).symm
          _ < (K0 ^ 480 * ((t : ℝ) ^ 3 * ((3 ^ wt : ℕ) : ℝ)) ^ 481) ^ 2 :=
              pow_lt_pow_left₀ habc_t (by positivity) (by decide)
          _ = (K0 ^ 480) ^ 2 * ((((t : ℝ) ^ 3) ^ 481) ^ 2 * (((3 ^ wt : ℕ) : ℝ) ^ 481) ^ 2) := by
              rw [mul_pow, mul_pow, mul_pow]
          _ = K0 ^ 960 * (t : ℝ) ^ 2886 * (((3 ^ wt : ℕ) : ℝ) ^ 2) ^ 481 := by
              rw [pow_mul_eq_b5 (by decide : 480 * 2 = 960),
                pow_mul_eq_b5 (by decide : 3 * 481 = 1443),
                pow_mul_eq_b5 (by decide : 1443 * 2 = 2886),
                ← pow_mul ((3 ^ wt : ℕ) : ℝ) 481 2, mul_comm 481 2, pow_mul, ← mul_assoc]
          _ < K0 ^ 960 * (t : ℝ) ^ 2886 * (K0 * (t : ℝ) ^ (2 * et)) ^ 481 := by gcongr
          _ = K0 ^ 1441 * (t : ℝ) ^ (962 * et + 2886) := by
              rw [mul_pow, ← pow_mul, show 2 * et * 481 = 962 * et by ring]
              have hK : K0 ^ 960 * K0 ^ 481 = K0 ^ 1441 := pow_add_eq_b5 (by decide : 960 + 481 = 1441)
              have ht : (t : ℝ) ^ 2886 * (t : ℝ) ^ (962 * et) = (t : ℝ) ^ (962 * et + 2886) := by
                rw [← pow_add, add_comm]
              calc K0 ^ 960 * (t : ℝ) ^ 2886 * (K0 ^ 481 * (t : ℝ) ^ (962 * et))
                  = (K0 ^ 960 * K0 ^ 481) * ((t : ℝ) ^ 2886 * (t : ℝ) ^ (962 * et)) := by ring
                _ = K0 ^ 1441 * (t : ℝ) ^ (962 * et + 2886) := by rw [hK, ht]
      have hcube : ((t : ℝ) ^ (2 * et)) ^ 474 < K0 ^ 4323 := by
        have h1 : (((t : ℝ) ^ (2 * et + 1)) ^ 960) ^ 3 < (K0 ^ 1441 * (t : ℝ) ^ (962 * et + 2886)) ^ 3 :=
          pow_lt_pow_left₀ hsq (by positivity) (by decide)
        have hle_exp : 474 * (2 * et) + 3 * (962 * et + 2886) ≤ 3 * ((2 * et + 1) * 960) := by omega
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_p.pos
        have h2 : ((t : ℝ) ^ (2 * et)) ^ 474 * (t : ℝ) ^ (3 * (962 * et + 2886)) <
            K0 ^ 4323 * (t : ℝ) ^ (3 * (962 * et + 2886)) := by
          calc ((t : ℝ) ^ (2 * et)) ^ 474 * (t : ℝ) ^ (3 * (962 * et + 2886))
              = (t : ℝ) ^ (474 * (2 * et) + 3 * (962 * et + 2886)) := by
                  rw [← pow_mul, mul_comm (2 * et) 474, ← pow_add]
            _ ≤ (t : ℝ) ^ (3 * ((2 * et + 1) * 960)) := pow_le_pow_right₀ ht1 hle_exp
            _ = (((t : ℝ) ^ (2 * et + 1)) ^ 960) ^ 3 := by
                rw [← pow_mul ((t : ℝ) ^ (2 * et + 1)) 960 3, ← pow_mul,
                  mul_comm 3 ((2 * et + 1) * 960), mul_assoc (2 * et + 1) 960 3]
            _ < (K0 ^ 1441 * (t : ℝ) ^ (962 * et + 2886)) ^ 3 := h1
            _ = K0 ^ 4323 * (t : ℝ) ^ (3 * (962 * et + 2886)) := by
                rw [mul_pow, pow_mul_eq_b5 (by decide : 1441 * 3 = 4323), ← pow_mul,
                  show (962 * et + 2886) * 3 = 3 * (962 * et + 2886) by ring]
        exact lt_of_mul_lt_mul_right h2 (by positivity)
      have ht2e_lt : (t : ℝ) ^ (2 * et) < K0 ^ 10 := lt_pow_of_pow_lt_pow_b5 hK1 hcube (by decide)
      have hq1_lt : q₁ < 2 * t ^ (2 * et) := by
        have h1 : q₁ ≤ q₁ * 3 ^ wt := Nat.le_mul_of_pos_right q₁ (by positivity)
        have h2 := sigma_prime_pow_lt_two_pow_b5 ht_p (e := 2 * et)
        rw [hσt] at h2; omega
      calc (q₁ : ℝ) < 2 * (t : ℝ) ^ (2 * et) := by exact_mod_cast hq1_lt
        _ < K0 * K0 ^ 10 := by gcongr
        _ = K0 ^ 11 := by ring

/-- **Borne uniforme `B5` (`c₁ = 1` via `t ≠ r`)** : `(q₁ : ℝ) < K(1/480)^11 ∧ 3^(2e₂) < K(1/480)^11`. -/
theorem b5_c1_eq_one_extra_pure_v_q1_bound_n480
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ e₂ t et ut wt : ℕ}
    (hq₁_p : q₁.Prime) (he₂ : 1 ≤ e₂)
    (ht_p : t.Prime) (ht_ge5 : 5 ≤ t) (het : 1 ≤ et) (hut : 1 ≤ ut)
    (h2q1 : 2 * q₁ + 1 = 3 ^ (2 * e₂ + 1))
    (hwt_le : wt ≤ 2 * e₂)
    (hσt : σ 1 (t ^ (2 * et)) = q₁ ^ ut * 3 ^ wt) :
    (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11 ∧ ((3 ^ (2 * e₂) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11 := by
  have h3_ge : 9 ≤ 3 ^ (2 * e₂) := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ (2 * e₂) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3e2_lt_q1 : 3 ^ (2 * e₂) < q₁ := by
    have : 3 ^ (2 * e₂ + 1) = 3 * 3 ^ (2 * e₂) := by rw [pow_succ']
    omega
  have h3wt_lt_q1 : 3 ^ wt < q₁ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hwt_le) h3e2_lt_q1
  have hq₁_ne3 : q₁ ≠ 3 := by omega
  suffices hq₁_lt : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11 by
    refine ⟨hq₁_lt, lt_trans (by exact_mod_cast h3e2_lt_q1) hq₁_lt⟩
  by_cases het1 : et = 1
  · rw [het1, mul_one] at hσt
    exact b5_c1_eq_one_et1_b5 K hABC hq₁_p hq₁_ne3 he₂ ht_p hut h2q1 hwt_le hσt
  · exact b5_c1_eq_one_et_ge2_b5 K hABC hq₁_p ht_p ht_ge5 (by omega) hut h2q1 h3wt_lt_q1 hσt

/-! ### Théorème 4 — Borne uniforme `B5` (TOUT `c₁ ≥ 1` via `kuhnel_omega_ge_six` + Lemme Nucléaire) -/

/-- **Borne uniforme `B5` (tous `c₁ ≥ 1`)** : pour tout cas `B5`,
`(q₁ : ℝ) < K (1 / 480) ^ 11` et `((3 ^ (2 * P.m.factorization 3) : ℕ) : ℝ) < K (1 / 480) ^ 11`. -/
theorem b5_q1_and_three_pow_bounds_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
    (hσ3_no_q0 : (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0)
    (hr_pure : r ∈ P.m.primeFactors \ P.index.primeFactors)
    (hf0_sum : (∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀) = 1)
    (hvr : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1) :
    (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11 ∧
    ((3 ^ (2 * P.m.factorization 3) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have h3_d : 3 ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have h3_m : 3 ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.prime_three.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors h3_d) hd_m2),
      (m_pos_b5 P).ne'⟩
  set e₂ := P.m.factorization 3
  have he₂_ge1 : 1 ≤ e₂ :=
    (Nat.prime_three.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors h3_m)
  have hσ3_dvd : σ 1 (3 ^ (2 * e₂)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd h3_m hne03.symm
  have hσ3_pos : 0 < σ 1 (3 ^ (2 * e₂)) := sigma_pp_pos_b5 Nat.prime_three (2 * e₂)
  have hσ3_eq : σ 1 (3 ^ (2 * e₂)) = q₁ ^ (σ 1 (3 ^ (2 * e₂))).factorization q₁ := by
    have hsub : (σ 1 (3 ^ (2 * e₂))).primeFactors ⊆ {q₀, q₁, 3} := by
      intro w hw
      rw [← hpf]
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hσ3_dvd,
          (index_pos_b5 P).ne'⟩
    have h3eq := sigma_eq_three_primes_b5 hne01 hne03 hne13 hσ3_pos hsub
    have hv3 : (σ 1 (3 ^ (2 * e₂))).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_b5 Nat.prime_three)
    rw [hσ3_no_q0, hv3, pow_zero, pow_zero, one_mul, mul_one] at h3eq
    exact h3eq
  set c₁ := (σ 1 (3 ^ (2 * e₂))).factorization q₁
  have hc₁_ge1 : 1 ≤ c₁ := by
    by_contra h0
    have hc0 : c₁ = 0 := by omega
    rw [hc0, pow_zero] at hσ3_eq
    have := prime_pow_lt_sigma_b5 Nat.prime_three (show 1 ≤ 2 * e₂ by omega)
    have : 1 ≤ 3 ^ (2 * e₂) := Nat.one_le_pow _ _ (by decide)
    omega
  have hgeom3 : 1 + 2 * q₁ ^ c₁ = 3 ^ (2 * e₂ + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
    rw [hσ3_eq] at h; simpa using h
  by_cases hc₁_ge2 : 2 ≤ c₁
  · have hq1_pos : 0 < q₁ := hq₁_p.pos
    have hrad : radical (1 * (2 * q₁ ^ c₁) * 3 ^ (2 * e₂ + 1)) ≤ 6 * q₁ := by
      apply radical_le_of_prime_dvd_b5 (by positivity)
      intro w hw hd
      rcases hw.dvd_mul.mp hd with h1 | h2
      · rcases hw.dvd_mul.mp h1 with h1a | h1b
        · exact absurd h1a hw.not_dvd_one
        · rcases hw.dvd_mul.mp h1b with h2' | hqc
          · exact dvd_mul_of_dvd_left (dvd_trans h2' (by decide : 2 ∣ 6)) q₁
          · exact dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hqc) 6
      · exact dvd_mul_of_dvd_left (dvd_trans (hw.dvd_of_dvd_pow h2) (by decide : 3 ∣ 6)) q₁
    have habc := abc_480_b5 K hABC (by decide) (by positivity) hgeom3 (Nat.coprime_one_left _) hrad
    have h6K : (6 : ℝ) < K0 := by linarith
    have habc_K : ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 961 * (q₁ : ℝ) ^ 481 := by
      have hle : ((6 * q₁ : ℕ) : ℝ) ≤ K0 * (q₁ : ℝ) := by push_cast; gcongr
      calc ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((6 * q₁ : ℕ) : ℝ) ^ 481 := habc
        _ ≤ K0 ^ 480 * (K0 * (q₁ : ℝ)) ^ 481 := by gcongr
        _ = K0 ^ 961 * (q₁ : ℝ) ^ 481 := by
            rw [mul_pow, ← mul_assoc, pow_add_eq_b5 (by decide : 480 + 481 = 961)]
    have hq1_2_le : (q₁ : ℝ) ^ 2 ≤ ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) := by
      have hnat : q₁ ^ 2 ≤ 3 ^ (2 * e₂ + 1) := by
        have : q₁ ^ 2 ≤ q₁ ^ c₁ := Nat.pow_le_pow_right hq₁_p.pos hc₁_ge2
        omega
      exact_mod_cast hnat
    have hq1_red : (q₁ : ℝ) ^ 479 < K0 ^ 961 := by
      have h1 : (q₁ : ℝ) ^ 479 * (q₁ : ℝ) ^ 481 < K0 ^ 961 * (q₁ : ℝ) ^ 481 := by
        calc (q₁ : ℝ) ^ 479 * (q₁ : ℝ) ^ 481
            = (q₁ : ℝ) ^ 960 := pow_add_eq_b5 (by decide : 479 + 481 = 960)
          _ = ((q₁ : ℝ) ^ 2) ^ 480 := (pow_mul_eq_b5 (by decide : 2 * 480 = 960)).symm
          _ ≤ ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 := pow_le_pow_left₀ (by positivity) hq1_2_le 480
          _ < K0 ^ 961 * (q₁ : ℝ) ^ 481 := habc_K
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hq1_lt3 : (q₁ : ℝ) < K0 ^ 3 := lt_pow_of_pow_lt_pow_b5 hK1 hq1_red (by decide)
    have h3_pow : ((3 ^ (2 * e₂) : ℕ) : ℝ) ^ 480 < K0 ^ 2404 := by
      have hle : ((3 ^ (2 * e₂) : ℕ) : ℝ) ≤ ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 * e₂ ≤ 2 * e₂ + 1)
      calc ((3 ^ (2 * e₂) : ℕ) : ℝ) ^ 480 ≤ ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 :=
            pow_le_pow_left₀ (by positivity) hle 480
        _ < K0 ^ 961 * (q₁ : ℝ) ^ 481 := habc_K
        _ < K0 ^ 961 * (K0 ^ 3) ^ 481 := by gcongr
        _ = K0 ^ 2404 := by
            rw [pow_mul_eq_b5 (by decide : 3 * 481 = 1443),
              pow_add_eq_b5 (by decide : 961 + 1443 = 2404)]
    have h3_lt6 : ((3 ^ (2 * e₂) : ℕ) : ℝ) < K0 ^ 6 := lt_pow_of_pow_lt_pow_b5 hK1 h3_pow (by decide)
    exact ⟨lt_of_lt_of_le hq1_lt3 (pow_le_pow_right₀ hK1 (by decide)),
           lt_of_lt_of_le h3_lt6 (pow_le_pow_right₀ hK1 (by decide))⟩
  · have hc₁_eq1 : c₁ = 1 := by omega
    have h2q1 : 2 * q₁ + 1 = 3 ^ (2 * e₂ + 1) := by rw [hc₁_eq1, pow_one] at hgeom3; omega
    have hkuhnel : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
    have hω_m : 5 ≤ P.m.primeFactors.card := by
      have hn_pf : n.primeFactors = insert P.p P.m.primeFactors := by
        conv_lhs => rw [P.hn_eq, hα1, pow_one]
        rw [Nat.primeFactors_mul P.hp_prime.ne_zero (pow_ne_zero 2 (m_pos_b5 P).ne'),
          P.hp_prime.primeFactors, Nat.primeFactors_pow P.m (by decide)]
        ext x; simp
      have hcard : omega n ≤ P.m.primeFactors.card + 1 := by
        unfold omega; rw [hn_pf]; exact Finset.card_insert_le _ _
      omega
    have hsub_dm : P.index.primeFactors ⊆ P.m.primeFactors := fun w hw ↦
      Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hw,
         (Nat.prime_of_mem_primeFactors hw).dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hw) hd_m2),
         (m_pos_b5 P).ne'⟩
    have hcard_d : P.index.primeFactors.card = 3 := by
      rw [hpf, Finset.card_insert_of_notMem (by simp [hne01, hne03]), Finset.card_pair hne13]
    have hcard_sdiff : 2 ≤ (P.m.primeFactors \ P.index.primeFactors).card := by
      rw [Finset.card_sdiff_of_subset hsub_dm]; omega
    have hcard_er : ((P.m.primeFactors \ P.index.primeFactors).erase r).card ≥ 1 := by
      rw [Finset.card_erase_of_mem hr_pure]; omega
    obtain ⟨t, ht_er⟩ :=
      Finset.card_pos.mp (by omega : 0 < ((P.m.primeFactors \ P.index.primeFactors).erase r).card)
    have ht_ne_r : t ≠ r := (Finset.mem_erase.mp ht_er).1
    have ht_pure : t ∈ P.m.primeFactors \ P.index.primeFactors := (Finset.mem_erase.mp ht_er).2
    have ht_m : t ∈ P.m.primeFactors := (Finset.mem_sdiff.mp ht_pure).1
    have ht_not_d : t ∉ P.index.primeFactors := (Finset.mem_sdiff.mp ht_pure).2
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_m
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    have ht_odd : Odd t := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors ht_m) hm_n)
    have ht_ne_q0 : t ≠ q₀ := fun h0 ↦ ht_not_d (by rw [h0, hpf]; simp)
    have ht_ge5 : 5 ≤ t := by
      have hne3 : t ≠ 3 := fun h3 ↦ ht_not_d (by rw [h3, hpf]; simp)
      have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
    set et := P.m.factorization t
    have het_ge1 : 1 ≤ et :=
      (ht_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors ht_m)
    have hvt_q0 : (σ 1 (t ^ (2 * et))).factorization q₀ = 0 := by
      have hpair_le : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ +
          (σ 1 (t ^ (2 * et))).factorization q₀ ≤
          ∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
            (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀ := by
        have hsub : ({r, t} : Finset ℕ) ⊆ P.m.primeFactors \ P.index.primeFactors := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have h1 := Finset.sum_le_sum_of_subset
          (f := fun w ↦ (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀) hsub
        rwa [Finset.sum_pair ht_ne_r.symm] at h1
      omega
    have hσt_dvd : σ 1 (t ^ (2 * et)) ∣ P.index :=
      sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd ht_m ht_ne_q0
    have hσt_pos : 0 < σ 1 (t ^ (2 * et)) := sigma_pp_pos_b5 ht_p (2 * et)
    have hσt_eq : σ 1 (t ^ (2 * et)) =
        q₁ ^ (σ 1 (t ^ (2 * et))).factorization q₁ * 3 ^ (σ 1 (t ^ (2 * et))).factorization 3 := by
      have hsub : (σ 1 (t ^ (2 * et))).primeFactors ⊆ {q₀, q₁, 3} := by
        intro w hw; rw [← hpf]
        exact Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hσt_dvd,
            (index_pos_b5 P).ne'⟩
      have h3 := sigma_eq_three_primes_b5 hne01 hne03 hne13 hσt_pos hsub
      rw [hvt_q0, pow_zero, one_mul] at h3; exact h3
    set ut := (σ 1 (t ^ (2 * et))).factorization q₁
    set wt := (σ 1 (t ^ (2 * et))).factorization 3
    have hut_ge1 : 1 ≤ ut := by
      by_contra h0
      have hu0 : ut = 0 := by omega
      rw [hu0, pow_zero, one_mul] at hσt_eq
      exact sigma_prime_pow_ne_three_pow ht_p het_ge1 hσt_eq
    have hwt_le : wt ≤ 2 * e₂ := by
      have h1 : wt ≤ P.index.factorization 3 :=
        (Nat.factorization_le_iff_dvd hσt_pos.ne' (index_pos_b5 P).ne').mpr hσt_dvd 3
      have h2 : P.index.factorization 3 ≤ (P.m ^ 2).factorization 3 :=
        (Nat.factorization_le_iff_dvd (index_pos_b5 P).ne' (pow_ne_zero 2 (m_pos_b5 P).ne')).mpr hd_m2 3
      rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
      omega
    exact b5_c1_eq_one_extra_pure_v_q1_bound_n480 K hABC hq₁_p he₂_ge1 ht_p ht_ge5 het_ge1 hut_ge1
      h2q1 hwt_le hσt_eq

end Strategy.Proofs

end
