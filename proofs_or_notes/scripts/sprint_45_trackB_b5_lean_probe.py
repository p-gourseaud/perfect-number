#!/usr/bin/env python3
"""
Sprint 45 (Cycle 71) Track B — Read-Only Lean v4.37.0 Probe for the COMPLETE B5 Closure!
Compiles with `-DwarningAsError=true` (`exit 0`, ZERO `sorry`, pure `#print axioms`):
  1. `sigma_prime_pow_ne_three_pow` (100% pure Nat Nuclear Lemma — kills B1, B4 & forces u_t >= 1!)
  2. `b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy` (100% pure Nat g = 3*q1^b & r^(2*er) | p+1!)
  3. `b5_c1_eq_one_extra_pure_v_q1_bound_n480` (all 6 subcases of t != r => q1, 3^(2e2) < K^11)
  4. `b5_q1_and_three_pow_bounds_n480_abc` (ALL of B5 via Kuhnel omega >= 6 => q1, 3^(2e2) < K^11)
  5. `alpha_one_omega_three_e0_one_b5_complete_n480_abc` (100% of B5 closed: rad(d) < K(1/480)^317 <= M480^745!)

READ-ONLY: NEVER modifies any `.lean` file or runs `lake build`.
"""
import subprocess
import sys
import time

LEAN_CODE = r"""module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneDeep
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.OmegaSixComplete
import Strategy.Proofs.ResidualLocksTight

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_b5`) -/

private theorem m_pos_b5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_b5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem sigma_pp_pos_b5 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem odd_of_dvd_odd_b5 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha | ha
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha) hab))
  · exact ha

private theorem sigma_prime_pow_lt_two_pow_b5 {q e : ℕ} (hq : q.Prime) :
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

private theorem prime_pow_lt_sigma_b5 {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem not_dvd_sigma_self_b5 {q e : ℕ} (hq : q.Prime) : ¬ q ∣ σ 1 (q ^ e) := by
  intro hdvd
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq_pow : q ∣ q ^ (e + 1) := dvd_pow_self q (Nat.succ_ne_zero e)
  have hq_mul : q ∣ (q - 1) * σ 1 (q ^ e) := dvd_mul_of_dvd_right hdvd (q - 1)
  have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp (hgeom.symm ▸ hq_pow)
  exact hq.not_dvd_one hq_one

private theorem not_nine_dvd_phi3_b5 (x : ℕ) : ¬ 9 ∣ x ^ 2 + x + 1 := by
  intro h
  have hmod : (x ^ 2 + x + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  have hr : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + (x % 9) + 1) % 9 := by
    simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hr] at hmod
  have hx : x % 9 < 9 := Nat.mod_lt x (by decide)
  interval_cases (x % 9) <;> norm_num at hmod

private theorem not_three_dvd_phi5_b5 (x : ℕ) (hx : ¬ 3 ∣ x) :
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

private theorem radical_dvd_of_prime_dvd_b5 {a M : ℕ} (hM : 0 < M)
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

private theorem radical_le_of_prime_dvd_b5 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M :=
  Nat.le_of_dvd hM (radical_dvd_of_prime_dvd_b5 hM h)

private theorem ten_lt_K_480_b5 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (10 : ℝ) < K (1 / (480 : ℝ)) :=
  (abc_witness_seven_and_ten_lt_K K hABC).2 480 (by decide)

private theorem abc_480_b5 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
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

private theorem abc_480_gcd_b5 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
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
    _ = (g : ℝ) ^ 480 * K (1 / (480 : ℝ)) ^ 480 * (R : ℝ) ^ 481 := by ring

private theorem lt_pow_of_pow_lt_pow_b5 {x K : ℝ} {d A B : ℕ}
    (hK : 1 ≤ K) (hlt : x ^ d < K ^ A) (hAB : A ≤ B * d) : x < K ^ B := by
  have h1 : x ^ d < (K ^ B) ^ d := by
    calc x ^ d < K ^ A := hlt
      _ ≤ K ^ (B * d) := pow_le_pow_right₀ hK hAB
      _ = (K ^ B) ^ d := by rw [pow_mul]
  exact lt_of_pow_lt_pow_left₀ d (pow_nonneg (by linarith) B) h1

private theorem sigma_m_sq_prod_b5 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_b5 P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem sigma_prime_pow_dvd_index_of_ne_q0_b5 {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  have hprod := sigma_m_sq_prod_b5 P
  have hpair : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) * σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
    rw [hprod]
    have hsub : ({q₀, q} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ σ 1 (x ^ (2 * P.m.factorization x))) hsub
    rwa [Finset.prod_pair hne.symm] at hdvd
  obtain ⟨k, hk⟩ := hp_dvd
  have hmul : P.p * σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p * P.index := by
    rw [← hσ_eq]
    exact dvd_trans (⟨k, by rw [hk]; ring⟩) hpair
  exact (Nat.mul_dvd_mul_iff_left P.hp_prime.pos).mp hmul

private theorem sigma_eq_two_primes_b5 {p₁ p₂ x : ℕ} (hne : p₁ ≠ p₂) (hx_pos : 0 < x)
    (hsub : x.primeFactors ⊆ {p₁, p₂}) :
    x = p₁ ^ x.factorization p₁ * p₂ ^ x.factorization p₂ := by
  have hprod : (∏ p ∈ x.factorization.support, p ^ x.factorization p) = x := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hx_pos.ne'
  have hsupp : x.factorization.support ⊆ {p₁, p₂} := by rwa [Nat.support_factorization]
  have heq : (∏ p ∈ x.factorization.support, p ^ x.factorization p) =
      ∏ p ∈ ({p₁, p₂} : Finset ℕ), p ^ x.factorization p :=
    Finset.prod_subset hsupp fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  conv_lhs => rw [← hprod, heq, Finset.prod_pair hne]

private theorem sigma_eq_three_primes_b5 {q₀ q₁ q₂ x : ℕ}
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

/-! ### Théorème 1 — Lemme Nucléaire `100 % ℕ` : `∀ t.Prime, 1 ≤ e, σ(t^(2e)) ≠ 3^a`
Tue instantanément `B1` et `B4` en pur `ℕ` (zéro *abc*) et force `q₁ ∣ σ(t^(2e_t))` en `B5` ! -/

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
                have : t ^ 2 % 3 = 1 := by
                  rw [sq, Nat.mul_mod, h2]; decide
                rw [this, one_pow]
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
      have htm : t ^ m % 3 = 1 := by rw [Nat.pow_mod, ht_mod3, one_pow]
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
      exact ⟨3 ^ (b - 2), by rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, show 2 + (b - 2) = b by omega]⟩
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

/-! ### Théorème 2 — Dichotomie `100 % ℕ` de `B5` (`g = 3 * q₁^b < 3*x²` & `r^(2e_r) ∣ P.p + 1`) -/

theorem b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy
    {n q₀ q₁ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1)
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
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
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_b5 P).ne'⟩
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_m) hm_n)
  have hq₁_ge5 : 5 ≤ q₁ := by
    have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  have he₁_ge1 : 1 ≤ e₁ :=
    (hq₁_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
  have hr_not_d : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_odd : Odd r := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
  have hr_ne3 : r ≠ 3 := fun h3 ↦ hr_not_d (by rw [h3, hpf]; simp)
  have hr_ge5 : 5 ≤ r := by
    have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have her_ge1 : 1 ≤ er :=
    (hr_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hx_ge4 : 4 ≤ x := by
    have h1 : 1 ≤ 3 ^ d₂ := Nat.one_le_pow _ _ (by decide)
    have h2 : 4 ≤ q₁ - 1 := by omega
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ (q₁ - 1) * 3 ^ d₂ := Nat.mul_le_mul h2 h1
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
      have : q₀ ^ 2 + q₀ + 1 = g * P.p := hpg.symm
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
    rw [hσq1] at hgeom
    dsimp only [x, Q]; linarith
  have hQ_ge5 : 5 ≤ Q := by
    calc 5 ≤ q₁ := hq₁_ge5
      _ = q₁ ^ 1 := (pow_one q₁).symm
      _ ≤ q₁ ^ (2 * e₁ + 1) := Nat.pow_le_pow_right hq₁_p.pos (by omega)
  -- Polynomial identity: x^2 * (q0^2 + q0 + 1) = Q * (Q + x - 2) + (x^2 - x + 1)
  have hpoly_g : x ^ 2 * (q₀ ^ 2 + q₀ + 1) = Q * (Q + x - 2) + (x ^ 2 - x + 1) := by
    zify [show 2 ≤ Q + x by omega, show x ≤ x ^ 2 by nlinarith]
    have hxq0z : (x : ℤ) * (q₀ : ℤ) = (Q : ℤ) - 1 := by exact_mod_cast (show x * q₀ + 1 = Q from hxq0) |> fun h ↦ by linarith
    have : (x : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + (q₀ : ℤ) + 1) =
        ((x : ℤ) * (q₀ : ℤ)) ^ 2 + (x : ℤ) * ((x : ℤ) * (q₀ : ℤ)) + (x : ℤ) ^ 2 := by ring
    rw [this, hxq0z]; ring
  have hqb_lt_x2 : q₁ ^ b < x ^ 2 := by
    have hqb_dvd_lhs : q₁ ^ b ∣ x ^ 2 * (q₀ ^ 2 + q₀ + 1) := by
      rw [← hpg, hg_eq]
      exact ⟨x ^ 2 * 3 * P.p, by ring⟩
    have hqb_dvd_Q : q₁ ^ b ∣ Q := Nat.pow_dvd_pow q₁ (by omega : b ≤ 2 * e₁ + 1)
    have hqb_dvd_rem : q₁ ^ b ∣ x ^ 2 - x + 1 := by
      rw [hpoly_g] at hqb_dvd_lhs
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hqb_dvd_Q _)).mp hqb_dvd_lhs
    have hrem_pos : 0 < x ^ 2 - x + 1 := by omega
    have hle := Nat.le_of_dvd hrem_pos hqb_dvd_rem
    have : x ^ 2 - x + 1 < x ^ 2 := by omega
    omega
  have hg_lt : g < 3 * x ^ 2 := by rw [hg_eq]; omega
  have hM2_lt : M₂ < 6 * x ^ 4 := by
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
  -- Now prove r^(2*er) | (P.p + 1) and apply the pure-Nat elimination!
  have hr_pow_dvd_p1 : r ^ (2 * er) ∣ P.p + 1 := by
    have hpm : (P.p + 1) * P.index = 2 * P.m ^ 2 := by
      have h1 := P.hsigma_p
      rw [hα1, pow_one, sigma_one_prime_pow P.hp_prime] at h1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h1
      have h2 : P.p + 1 = 2 * P.s * P.v ^ 2 := by linarith
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      rw [h2]; ring
    have hr_dvd_m2 : r ^ (2 * er) ∣ 2 * P.m ^ 2 := by
      have hrm : r ^ er ∣ P.m := Nat.ordProj_dvd P.m r
      have hrm2 : r ^ (2 * er) ∣ P.m ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hrm 2
      exact dvd_mul_of_dvd_right hrm2 2
    rw [← hpm] at hr_dvd_m2
    have hcop_r_d : Nat.Coprime (r ^ (2 * er)) P.index :=
      Nat.Coprime.pow_left _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
        hr_not_d (Nat.mem_primeFactors.mpr ⟨hr_p, hd, (index_pos_b5 P).ne'⟩))
    exact (hcop_r_d.dvd_mul_right).mp hr_dvd_m2
  obtain ⟨L, hL_eq⟩ := hr_pow_dvd_p1
  set Y := q₁ ^ f₁
  set C₁ := q₁ ^ (2 * e₁ + 1 - f₁)
  set R := r ^ (2 * er)
  set S_tail := σ 1 (r ^ (2 * er - 1))
  have hC1Y : C₁ * Y = Q := by
    dsimp only [C₁, Y, Q]; rw [← pow_add, show 2 * e₁ + 1 - f₁ + f₁ = 2 * e₁ + 1 by omega]
  have hC1_pos : 0 < C₁ := pow_pos hq₁_p.pos _
  have hY_pos : 0 < Y := pow_pos hq₁_p.pos _
  have hR_pos : 0 < R := pow_pos hr_p.pos _
  have hf2p_pos : 0 < 3 ^ f₂ := pow_pos (by decide) f₂
  have hσr_split : σ 1 (r ^ (2 * er)) = R + S_tail := by
    rw [sigma_one_prime_pow hr_p, sigma_one_prime_pow hr_p]
    have hsub : 2 * er - 1 + 1 = 2 * er := by omega
    rw [hsub, Finset.sum_range_succ]; ring
  have hEqI : x * (R + S_tail) + 3 ^ f₂ * Y = 3 ^ f₂ * C₁ * Y ^ 2 := by
    have h1 : x * σ 1 (r ^ (2 * er)) = (x * q₀) * Y * 3 ^ f₂ := by rw [hσr]; dsimp only [Y]; ring
    rw [hσr_split] at h1
    have h2 : x * q₀ + 1 = C₁ * Y := by rw [hC1Y]; exact hxq0
    zify at h1 h2 ⊢; nlinarith
  have hEqII : x ^ 2 * g * (L * R) = C₁ ^ 2 * Y ^ 2 + (x - 2) * C₁ * Y + M₂ := by
    have hgp1 : g * (P.p + 1) = q₀ ^ 2 + q₀ + 1 + g := by linarith [hpg]
    have h1 : x ^ 2 * g * (L * R) = x ^ 2 * (q₀ ^ 2 + q₀ + 1) + x ^ 2 * g := by
      have : L * R = P.p + 1 := by rw [mul_comm, ← hL_eq]
      rw [this]; linarith
    rw [hpoly_g] at h1
    have hM2_def : M₂ = x ^ 2 - x + 1 + x ^ 2 * g := by
      dsimp only [M₂]; zify [show x ≤ x ^ 2 * (g + 1) by nlinarith, show x ≤ x ^ 2 by nlinarith]; ring
    rw [h1, ← hC1Y]
    zify [show 2 ≤ C₁ * Y + x by nlinarith, show 2 ≤ x by omega,
          show x ≤ x ^ 2 by nlinarith, show x ≤ x ^ 2 * (g + 1) by nlinarith]
    rw [show (M₂ : ℤ) = (x : ℤ) ^ 2 * ((g : ℤ) + 1) - (x : ℤ) + 1 by
      dsimp only [M₂]; zify [show x ≤ x ^ 2 * (g + 1) by nlinarith]; ring]
    ring
  have hElim : 3 ^ f₂ * x ^ 2 * g * L * R =
      C₁ * x * R + 3 ^ f₂ * (x - 1) * C₁ * Y + C₁ * x * S_tail + 3 ^ f₂ * M₂ := by
    zify [show 1 ≤ x by omega, show 2 ≤ x by omega] at hEqI hEqII ⊢
    nlinarith
  have hM2_pos : 0 < M₂ := by dsimp only [M₂]; nlinarith
  have hDelta_ge1 : C₁ + 1 ≤ 3 ^ f₂ * x * g * L := by
    have hlt : C₁ * (x * R) < (3 ^ f₂ * x * g * L) * (x * R) := by nlinarith
    have hlt2 := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hMain_le : x * R ≤ 3 ^ f₂ * (x - 1) * C₁ * Y + C₁ * x * S_tail + 3 ^ f₂ * M₂ := by
    have h1 : (C₁ + 1) * (x * R) ≤ (3 ^ f₂ * x * g * L) * (x * R) := Nat.mul_le_mul_right _ hDelta_ge1
    nlinarith
  -- Lower bound: 3^f2 * C1 * Y^2 < 2 * x * R
  have hrS_lt : r * S_tail < 2 * R := by
    have hgeom_r := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er - 1)
    have hsub : 2 * er - 1 + 1 = 2 * er := by omega
    rw [hsub] at hgeom_r
    have hlt1 : (r - 1) * S_tail < R := by dsimp only [R, S_tail]; omega
    have h2r : r < 2 * (r - 1) := by omega
    calc r * S_tail ≤ 2 * (r - 1) * S_tail := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((r - 1) * S_tail) := by ring
      _ < 2 * R := Nat.mul_lt_mul_of_pos_left hlt1 (by decide)
  have h2S_lt_R : 2 * S_tail < R := by
    have h5 : 5 * S_tail < 2 * R := by
      calc 5 * S_tail ≤ r * S_tail := Nat.mul_le_mul_right _ hr_ge5
        _ < 2 * R := hrS_lt
    omega
  have hCY2_lt_2xR : 3 ^ f₂ * C₁ * Y ^ 2 < 2 * x * R := by
    have h1 : 3 * (C₁ * Y) < 4 * (C₁ * Y - 1) := by rw [hC1Y]; omega
    have h2 : 3 * (3 ^ f₂ * C₁ * Y ^ 2) < 4 * (3 ^ f₂ * (C₁ * Y - 1) * Y) := by
      have : 3 ^ f₂ * C₁ * Y ^ 2 = (C₁ * Y) * (3 ^ f₂ * Y) := by ring
      have : 3 ^ f₂ * (C₁ * Y - 1) * Y = (C₁ * Y - 1) * (3 ^ f₂ * Y) := by ring
      nlinarith [Nat.mul_pos hf2p_pos hY_pos]
    have h3 : 3 ^ f₂ * (C₁ * Y - 1) * Y = x * (R + S_tail) := by
      zify [show 1 ≤ C₁ * Y by rw [hC1Y]; omega] at hEqI ⊢; linarith
    have h4 : 2 * (R + S_tail) < 3 * R := by omega
    have h5 : 4 * (x * (R + S_tail)) < 6 * x * R := by nlinarith
    omega
  refine ⟨hx_ge4, hg_ge3, hg_lt, hM2_lt, hf₁_le, ?_⟩
  -- 3-way split on hMain_le
  set T₁ := 3 ^ f₂ * (x - 1) * C₁ * Y
  set T₂ := C₁ * x * S_tail
  set T₃ := 3 ^ f₂ * M₂
  have h3max : x * R ≤ 3 * T₁ ∨ x * R ≤ 3 * T₂ ∨ x * R ≤ 3 * T₃ := by omega
  rcases h3max with hT1 | hT2 | hT3
  · right; left
    have h1 : 3 ^ f₂ * C₁ * Y ^ 2 < 6 * x * (3 ^ f₂ * C₁ * Y) := by
      have : 2 * (3 * T₁) ≤ 6 * x * (3 ^ f₂ * C₁ * Y) := by
        dsimp only [T₁]; nlinarith [Nat.sub_le x 1]
      omega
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
      conv_lhs => rw [← hsub, pow_succ]
      ring
    rw [hpow_split] at hCY2_lt
    have hmul : C₁ * Y ^ 2 < C₁ * (2 * 6 ^ (2 * er) * x * C₁ ^ (2 * er - 1)) := by linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  · left
    have h1 : 3 ^ f₂ * (C₁ * Y ^ 2) < 3 ^ f₂ * (6 * M₂) := by
      dsimp only [T₃] at hT3; linarith
    have h2 : C₁ * Y ^ 2 < 6 * M₂ := Nat.lt_of_mul_lt_mul_left h1
    have h3 : Q ≤ C₁ * Y ^ 2 := by
      rw [← hC1Y]; calc C₁ * Y = C₁ * Y * 1 := (mul_one _).symm
        _ ≤ C₁ * Y * Y := Nat.mul_le_mul_left _ hY_pos
        _ = C₁ * Y ^ 2 := by ring
    omega

/-! ### Théorème 3 — Borne uniforme `B5` (`c₁ = 1` via `t ≠ r`) : `q₁ < K^11 ∧ 3^(2e₂) < K^11` -/

theorem b5_c1_eq_one_extra_pure_v_q1_bound_n480
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ e₂ t et ut wt : ℕ}
    (hq₁_p : q₁.Prime) (he₂ : 1 ≤ e₂)
    (ht_p : t.Prime) (ht_ge5 : 5 ≤ t) (het : 1 ≤ et) (hut : 1 ≤ ut)
    (h2q1 : 2 * q₁ + 1 = 3 ^ (2 * e₂ + 1))
    (hwt_le : wt ≤ 2 * e₂)
    (hσt : σ 1 (t ^ (2 * et)) = q₁ ^ ut * 3 ^ wt) :
    (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11 ∧ ((3 ^ (2 * e₂) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have h3e2_lt_q1 : 3 ^ (2 * e₂) < q₁ := by
    have : 3 ^ (2 * e₂ + 1) = 3 * 3 ^ (2 * e₂) := by rw [pow_succ']
    omega
  have h3wt_lt_q1 : 3 ^ wt < q₁ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hwt_le) h3e2_lt_q1
  have hq₁_ge13 : 13 ≤ q₁ := by
    have : 27 ≤ 3 ^ (2 * e₂ + 1) := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ (2 * e₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hq₁_ne3 : q₁ ≠ 3 := by omega
  suffices hq₁_lt : (q₁ : ℝ) < K0 ^ 11 by
    refine ⟨hq₁_lt, lt_trans (by exact_mod_cast h3e2_lt_q1) hq₁_lt⟩
  -- Split on et = 1 vs et >= 2
  by_cases het1 : et = 1
  · -- et = 1: t^2 + t + 1 = q1^ut * 3^wt, wt <= 1 (by 9 nmid Phi_3)
    have hphi3 : t ^ 2 + t + 1 = q₁ ^ ut * 3 ^ wt := by
      rw [het1, mul_one, sigma_one_prime_pow ht_p] at hσt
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
      · -- (2t+1)^2 + 5 = 2 * 3^(2e2 + 1), gcd = 1
        have heq : (2 * t + 1) ^ 2 + 5 = 2 * 3 ^ (2 * e₂ + 1) := by rw [pow_zero, mul_one] at hquad; omega
        have hcop : Nat.Coprime ((2 * t + 1) ^ 2) 5 := by
          refine Nat.Coprime.pow_left 2 (Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr fun h5 ↦ ?_).symm
          have h5_rhs : 5 ∣ 2 * 3 ^ (2 * e₂ + 1) := by
            rw [← heq]; exact dvd_add (dvd_pow h5 (by decide)) (dvd_refl 5)
          have hcop5 : Nat.Coprime 5 (2 * 3 ^ (2 * e₂ + 1)) :=
            Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right _ (by decide))
          exact absurd (hcop5.dvd_of_dvd_mul_left (by simpa using h5_rhs)) (by decide)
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
        have hsq : ((2 * t + 1 : ℕ) : ℝ) ^ 2 < ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) := by exact_mod_cast (show (2 * t + 1) ^ 2 < 2 * 3 ^ (2 * e₂ + 1) by omega)
        have hpow2 : (((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480) ^ 2 <
            (K0 ^ 480 * (K0 ^ 2 * ((2 * t + 1 : ℕ) : ℝ)) ^ 481) ^ 2 := by
          refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
          calc ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480
              < K0 ^ 480 * ((30 * (2 * t + 1) : ℕ) : ℝ) ^ 481 := habc
            _ = K0 ^ 480 * ((30 : ℝ) * ((2 * t + 1 : ℕ) : ℝ)) ^ 481 := by push_cast; rfl
            _ < K0 ^ 480 * (K0 ^ 2 * ((2 * t + 1 : ℕ) : ℝ)) ^ 481 := by
                gcongr
        have hred : ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 479 < K0 ^ 2884 := by
          set C := ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ)
          have hC_pos : 0 < C := by positivity
          have h1 : C ^ 960 < K0 ^ 2884 * C ^ 481 := by
            calc C ^ 960 = (C ^ 480) ^ 2 := by ring
              _ < (K0 ^ 480 * (K0 ^ 2 * ((2 * t + 1 : ℕ) : ℝ)) ^ 481) ^ 2 := hpow2
              _ = K0 ^ 2884 * (((2 * t + 1 : ℕ) : ℝ) ^ 2) ^ 481 := by ring
              _ < K0 ^ 2884 * C ^ 481 := by gcongr
          have h2 : C ^ 479 * C ^ 481 < K0 ^ 2884 * C ^ 481 := by
            rw [← pow_add]; exact h1
          exact lt_of_mul_lt_mul_right h2 (pow_nonneg hC_pos.le 481)
        have hC_lt : ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) < K0 ^ 7 :=
          lt_pow_of_pow_lt_pow_b5 hK1 hred (by decide)
        calc (q₁ : ℝ) < ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) := by exact_mod_cast (show q₁ < 2 * 3 ^ (2 * e₂ + 1) by omega)
          _ < K0 ^ 7 := hC_lt
          _ ≤ K0 ^ 11 := pow_le_pow_right₀ hK1 (by decide)
      · -- wt = 1: (2t+1)^2 + 9 = 2 * 3^(2e2 + 2) => y^2 + 1 = 2 * 3^(2e2)
        have h3_dvd_2t1 : 3 ∣ 2 * t + 1 := by
          have : 3 ∣ (2 * t + 1) ^ 2 := by
            have : (2 * t + 1) ^ 2 = 12 * q₁ - 3 := by omega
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
        have hy2 : (y : ℝ) ^ 2 < C := by exact_mod_cast (show y ^ 2 < 2 * 3 ^ (2 * e₂) by omega)
        have h1 : C ^ 960 < K0 ^ 1922 * C ^ 481 := by
          have hstep : C ^ 480 < K0 ^ 480 * (K0 * (y : ℝ)) ^ 481 :=
            lt_of_lt_of_le habc (by
              have : ((6 * y : ℕ) : ℝ) ≤ K0 * (y : ℝ) := by push_cast; gcongr
              gcongr)
          calc C ^ 960 = (C ^ 480) ^ 2 := by ring
            _ < (K0 ^ 480 * (K0 * (y : ℝ)) ^ 481) ^ 2 := pow_lt_pow_left₀ hstep (by positivity) (by decide)
            _ = K0 ^ 1922 * ((y : ℝ) ^ 2) ^ 481 := by ring
            _ < K0 ^ 1922 * C ^ 481 := by gcongr
        have hred : C ^ 479 < K0 ^ 1922 := by
          have : C ^ 479 * C ^ 481 < K0 ^ 1922 * C ^ 481 := by rw [← pow_add]; exact h1
          exact lt_of_mul_lt_mul_right this (pow_nonneg hC_pos.le 481)
        have hC_lt : C < K0 ^ 5 := lt_pow_of_pow_lt_pow_b5 hK1 hred (by decide)
        have hq1_lt_C : q₁ < 2 * 3 ^ (2 * e₂) := by
          have : 3 ^ (2 * e₂ + 1) = 3 * 3 ^ (2 * e₂) := by rw [pow_succ']
          omega
        calc (q₁ : ℝ) < C := by exact_mod_cast hq1_lt_C
          _ < K0 ^ 5 := hC_lt
          _ ≤ K0 ^ 11 := pow_le_pow_right₀ hK1 (by decide)
    · -- ut >= 2
      by_cases hut2 : ut = 2
      · rw [hut2] at hphi3 hquad
        rcases (show wt = 0 ∨ wt = 1 by omega) with rfl | rfl
        · -- t^2 + t + 1 = q1^2 impossible
          rw [pow_zero, mul_one] at hphi3
          have hlt : t ^ 2 < q₁ ^ 2 := by omega
          have hgt : q₁ ^ 2 < (t + 1) ^ 2 := by nlinarith
          have h1 : t < q₁ := by nlinarith
          have h2 : q₁ < t + 1 := by nlinarith
          omega
        · -- wt = 1: (2t+1)^2 = 3^(2e2 + 2) * (3^(2e2 + 1) - 2) => y^2 + 2 = 3^(2e2 + 1)
          have hsq_eq : (2 * t + 1) ^ 2 = 3 ^ (2 * e₂ + 2) * (3 ^ (2 * e₂ + 1) - 2) := by
            have h1 : (2 * t + 1) ^ 2 + 3 = 3 * (2 * q₁) ^ 2 := by rw [pow_one] at hquad; linarith
            have h2 : 2 * q₁ = 3 ^ (2 * e₂ + 1) - 1 := by omega
            have h3ge : 2 ≤ 3 ^ (2 * e₂ + 1) := by
              have : 3 ≤ 3 ^ (2 * e₂ + 1) := by
                calc 3 = 3 ^ 1 := (pow_one 3).symm
                  _ ≤ 3 ^ (2 * e₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            zify [show 1 ≤ 3 ^ (2 * e₂ + 1) by omega, h3ge] at h1 h2 ⊢
            have hpow : ((3 ^ (2 * e₂ + 2) : ℕ) : ℤ) = 3 * ((3 ^ (2 * e₂ + 1) : ℕ) : ℤ) := by
              rw [show 2 * e₂ + 2 = (2 * e₂ + 1) + 1 by omega, pow_succ']; push_cast; ring
            rw [hpow, h2] at h1 ⊢; nlinarith
          have h3pow_dvd : 3 ^ (e₂ + 1) ∣ 2 * t + 1 := by
            have hpow2 : (3 ^ (e₂ + 1)) ^ 2 = 3 ^ (2 * e₂ + 2) := by rw [← pow_mul]; ring_nf
            have hd : (3 ^ (e₂ + 1)) ^ 2 ∣ (2 * t + 1) ^ 2 := ⟨3 ^ (2 * e₂ + 1) - 2, by rw [hpow2, hsq_eq]⟩
            exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
          obtain ⟨y, hy⟩ := h3pow_dvd
          have hy_eq : y ^ 2 + 2 = 3 ^ (2 * e₂ + 1) := by
            have hpow2 : (3 ^ (e₂ + 1)) ^ 2 = 3 ^ (2 * e₂ + 2) := by rw [← pow_mul]; ring_nf
            have h1 : 3 ^ (2 * e₂ + 2) * y ^ 2 = 3 ^ (2 * e₂ + 2) * (3 ^ (2 * e₂ + 1) - 2) := by
              rw [← hpow2, ← mul_pow, ← hy, hsq_eq]
            have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) (2 * e₂ + 2)) h1
            have h3ge : 2 ≤ 3 ^ (2 * e₂ + 1) := by
              have : 3 ≤ 3 ^ (2 * e₂ + 1) := by
                calc 3 = 3 ^ 1 := (pow_one 3).symm
                  _ ≤ 3 ^ (2 * e₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            omega
          have hy_odd : Odd y := by
            have h3odd : Odd (3 ^ (2 * e₂ + 1)) := Odd.pow (by decide)
            have hy2odd : Odd (y ^ 2) := by
              rcases Nat.even_or_odd (y ^ 2) with he | ho
              · exfalso; rcases he with ⟨k, hk⟩
                have : Even (3 ^ (2 * e₂ + 1)) := ⟨k + 1, by omega⟩
                exact (Nat.not_even_iff_odd.mpr h3odd) this
              · exact ho
            exact Nat.odd_pow.mp hy2odd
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
          have hy2 : (y : ℝ) ^ 2 < C := by exact_mod_cast (show y ^ 2 < 3 ^ (2 * e₂ + 1) by omega)
          have h1 : C ^ 960 < K0 ^ 1922 * C ^ 481 := by
            have hstep : C ^ 480 < K0 ^ 480 * (K0 * (y : ℝ)) ^ 481 :=
              lt_of_lt_of_le habc (by
                have : ((6 * y : ℕ) : ℝ) ≤ K0 * (y : ℝ) := by push_cast; gcongr
                gcongr)
            calc C ^ 960 = (C ^ 480) ^ 2 := by ring
              _ < (K0 ^ 480 * (K0 * (y : ℝ)) ^ 481) ^ 2 := pow_lt_pow_left₀ hstep (by positivity) (by decide)
              _ = K0 ^ 1922 * ((y : ℝ) ^ 2) ^ 481 := by ring
              _ < K0 ^ 1922 * C ^ 481 := by gcongr
          have hred : C ^ 479 < K0 ^ 1922 := by
            have : C ^ 479 * C ^ 481 < K0 ^ 1922 * C ^ 481 := by rw [← pow_add]; exact h1
            exact lt_of_mul_lt_mul_right this (pow_nonneg hC_pos.le 481)
          have hC_lt : C < K0 ^ 5 := lt_pow_of_pow_lt_pow_b5 hK1 hred (by decide)
          calc (q₁ : ℝ) < C := by exact_mod_cast (show q₁ < 3 ^ (2 * e₂ + 1) by omega)
            _ < K0 ^ 5 := hC_lt
            _ ≤ K0 ^ 11 := pow_le_pow_right₀ hK1 (by decide)
      · -- ut >= 3: (2t+1)^2 + 3 = 4 * q1^ut (wt=0) or 3*y^2 + 1 = 4 * q1^ut (wt=1)
        have hut3 : 3 ≤ ut := by omega
        have hstep_ut3 : ∀ z : ℕ, 0 < z → ((z : ℝ) ^ 2 < ((4 * q₁ ^ ut : ℕ) : ℝ)) →
            (((4 * q₁ ^ ut : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((6 * q₁ * z : ℕ) : ℝ) ^ 481) →
            (q₁ : ℝ) < K0 ^ 11 := by
          intro z _ hz2 habc
          set C := ((4 * q₁ ^ ut : ℕ) : ℝ)
          have hC_pos : 0 < C := by positivity
          have h6 : (6 : ℝ) < K0 := by linarith
          have h1 : C ^ 960 < K0 ^ 1922 * (q₁ : ℝ) ^ 962 * C ^ 481 := by
            have hst : C ^ 480 < K0 ^ 480 * (K0 * (q₁ : ℝ) * (z : ℝ)) ^ 481 :=
              lt_of_lt_of_le habc (by
                have : ((6 * q₁ * z : ℕ) : ℝ) ≤ K0 * (q₁ : ℝ) * (z : ℝ) := by push_cast; gcongr
                gcongr)
            calc C ^ 960 = (C ^ 480) ^ 2 := by ring
              _ < (K0 ^ 480 * (K0 * (q₁ : ℝ) * (z : ℝ)) ^ 481) ^ 2 :=
                  pow_lt_pow_left₀ hst (by positivity) (by decide)
              _ = K0 ^ 1922 * (q₁ : ℝ) ^ 962 * ((z : ℝ) ^ 2) ^ 481 := by ring
              _ < K0 ^ 1922 * (q₁ : ℝ) ^ 962 * C ^ 481 := by gcongr
          have hred : C ^ 479 < K0 ^ 1922 * (q₁ : ℝ) ^ 962 := by
            have : C ^ 479 * C ^ 481 < (K0 ^ 1922 * (q₁ : ℝ) ^ 962) * C ^ 481 := by
              rw [← pow_add]; exact h1
            exact lt_of_mul_lt_mul_right this (pow_nonneg hC_pos.le 481)
          have hq3_le_C : (q₁ : ℝ) ^ 3 ≤ C := by
            have hnat : q₁ ^ 3 ≤ 4 * q₁ ^ ut := by
              calc q₁ ^ 3 ≤ q₁ ^ ut := Nat.pow_le_pow_right hq₁_p.pos hut3
                _ ≤ 4 * q₁ ^ ut := Nat.le_mul_of_pos_left _ (by decide)
            exact_mod_cast hnat
          have hq_pow : (q₁ : ℝ) ^ 1437 < K0 ^ 1922 * (q₁ : ℝ) ^ 962 := by
            calc (q₁ : ℝ) ^ 1437 = ((q₁ : ℝ) ^ 3) ^ 479 := by ring
              _ ≤ C ^ 479 := pow_le_pow_left₀ (by positivity) hq3_le_C 479
              _ < K0 ^ 1922 * (q₁ : ℝ) ^ 962 := hred
          have hq_red : (q₁ : ℝ) ^ 475 < K0 ^ 1922 := by
            have : (q₁ : ℝ) ^ 475 * (q₁ : ℝ) ^ 962 < K0 ^ 1922 * (q₁ : ℝ) ^ 962 := by
              rw [← pow_add]; exact hq_pow
            exact lt_of_mul_lt_mul_right this (by positivity)
          exact lt_trans (lt_pow_of_pow_lt_pow_b5 hK1 hq_red (by decide : 1922 ≤ 5 * 475))
            (pow_lt_pow_right₀ (by linarith) (by decide : 5 < 11))
        rcases (show wt = 0 ∨ wt = 1 by omega) with rfl | rfl
        · rw [pow_zero, mul_one] at hquad
          have hcop : Nat.Coprime ((2 * t + 1) ^ 2) 3 := by
            refine Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun h3 ↦ ?_).symm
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
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h2a (by decide : 4 ∣ 6 * 2) |> fun _ ↦
                  by have := hw.dvd_of_dvd_pow (show w ∣ 2 ^ 2 from h2a); exact dvd_trans this (by decide : 2 ∣ 6)) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h2b) 6) _
          have habc := abc_480_b5 K hABC (by positivity) (by decide) hquad hcop hrad
          exact hstep_ut3 (2 * t + 1) (by omega) (by exact_mod_cast (show (2 * t + 1) ^ 2 < 4 * q₁ ^ ut by omega)) habc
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
  · -- et >= 2!
    have het2 : 2 ≤ et := by omega
    by_cases hut2 : 2 ≤ ut
    · -- Subcase (3d): et >= 2, ut >= 2: 1 + (t - 1) * q1^ut * 3^wt = t^(2*et + 1)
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
        have : 3 * (t - 1) * t ≤ 3 * t ^ 2 := by nlinarith
        exact Nat.mul_le_mul_right q₁ this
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
        calc ((t : ℝ) ^ (2 * et + 1)) ^ 960 = (((t : ℝ) ^ (2 * et + 1)) ^ 480) ^ 2 := by ring
          _ < (K0 ^ 480 * (K0 * (t : ℝ) ^ 2 * (q₁ : ℝ)) ^ 481) ^ 2 :=
              pow_lt_pow_left₀ hst (by positivity) (by decide)
          _ = K0 ^ 1922 * (t : ℝ) ^ 1924 * ((q₁ : ℝ) ^ 2) ^ 481 := by ring
          _ < K0 ^ 1922 * (t : ℝ) ^ 1924 * (K0 * (t : ℝ) ^ (2 * et)) ^ 481 := by gcongr
          _ = K0 ^ 2403 * (t : ℝ) ^ (962 * et + 1924) := by
              rw [mul_pow, ← pow_mul]; ring
      have ht_pow : (t : ℝ) ^ (476 * et) < K0 ^ 2403 := by
        have hle_exp : 476 * et + (962 * et + 1924) ≤ (2 * et + 1) * 960 := by omega
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_p.pos
        have h1 : (t : ℝ) ^ (476 * et) * (t : ℝ) ^ (962 * et + 1924) < K0 ^ 2403 * (t : ℝ) ^ (962 * et + 1924) := by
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
            _ ≤ 4 * (t : ℝ) ^ (2 * et) := by nlinarith [pow_nonneg (Nat.cast_nonneg t) (2 * et)]
            _ = (2 * (t : ℝ) ^ et) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm et 2]; norm_num
        have hq_le : (q₁ : ℝ) < 2 * (t : ℝ) ^ et := lt_of_pow_lt_pow_left₀ 2 (by positivity) hq2
        calc (q₁ : ℝ) < 2 * (t : ℝ) ^ et := hq_le
          _ < K0 * K0 ^ 6 := by gcongr
          _ = K0 ^ 7 := by ring
      exact lt_of_lt_of_le hq1_lt7 (pow_le_pow_right₀ hK1 (by decide))
    · -- ut = 1, et >= 2!
      have hut1 : ut = 1 := by omega
      rw [hut1, pow_one] at hσt
      have ht_odd : Odd t := ht_p.odd_of_ne_two (by omega)
      have h2_dvd_tm1 : 2 ∣ t - 1 := by rcases ht_odd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
      obtain ⟨ht_half, htm1_eq⟩ := h2_dvd_tm1
      have hth_ge2 : 2 ≤ ht_half := by omega
      -- Eliminate q1: t^(2*et+1) + (ht_half * 3^wt - 1) = ht_half * 3^(2*e2 + 1 + wt)
      have hElim_t : t ^ (2 * et + 1) + (ht_half * 3 ^ wt - 1) = ht_half * 3 ^ (2 * e₂ + 1 + wt) := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow ht_p (2 * et)
        rw [hσt, htm1_eq] at hgeom
        have hpow : 3 ^ (2 * e₂ + 1 + wt) = 3 ^ (2 * e₂ + 1) * 3 ^ wt := pow_add 3 _ _
        have hge1 : 1 ≤ ht_half * 3 ^ wt := Nat.mul_pos (by omega) (by positivity)
        rw [hpow]
        zify [hge1] at hgeom h2q1 ⊢; nlinarith
      have hcop_t : Nat.Coprime (t ^ (2 * et + 1)) (ht_half * 3 ^ wt - 1) := by
        rw [Nat.coprime_comm]
        apply Nat.Coprime.pow_right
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
            have : 2 ≤ ht_half * 3 ^ wt := by
              calc 2 ≤ ht_half := hth_ge2
                _ ≤ ht_half * 3 ^ wt := Nat.le_mul_of_pos_right _ (by positivity)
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
      · -- Subcase (3e): et = 2 => wt = 0 (by 3 nmid Phi_5(t))!
        have hwt0 : wt = 0 := by
          by_contra hne0
          have h3_dvd_phi5 : 3 ∣ t ^ 4 + t ^ 3 + t ^ 2 + t + 1 := by
            have h1 : σ 1 (t ^ 4) = t ^ 4 + t ^ 3 + t ^ 2 + t + 1 := by
              rw [sigma_one_prime_pow ht_p]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
              ring
            rw [← h1, show (4 : ℕ) = 2 * et by omega, hσt]
            exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) q₁
          have ht_ndvd3 : ¬ 3 ∣ t := fun h3 ↦ by
            have := Nat.le_of_dvd (by decide) ((ht_p.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide) ▸ dvd_refl t)
            omega
          exact not_three_dvd_phi5_b5 t ht_ndvd3 h3_dvd_phi5
        rw [het2_eq, hwt0, pow_zero, Nat.cast_one, mul_one] at habc_t
        have ht_red : (t : ℝ) ^ 957 < K0 ^ 480 := by
          have h1 : (t : ℝ) ^ 957 * (t : ℝ) ^ 1443 < K0 ^ 480 * (t : ℝ) ^ 1443 := by
            calc (t : ℝ) ^ 957 * (t : ℝ) ^ 1443 = ((t : ℝ) ^ (2 * 2 + 1)) ^ 480 := by ring
              _ < K0 ^ 480 * ((t : ℝ) ^ 3) ^ 481 := habc_t
              _ = K0 ^ 480 * (t : ℝ) ^ 1443 := by ring
          exact lt_of_mul_lt_mul_right h1 (by positivity)
        have ht_lt1 : (t : ℝ) < K0 ^ 1 := lt_pow_of_pow_lt_pow_b5 hK1 ht_red (by decide)
        rw [pow_one] at ht_lt1
        have hq1_lt : q₁ < 2 * t ^ 4 := by
          have h := sigma_prime_pow_lt_two_pow_b5 ht_p (e := 4)
          rw [show (4 : ℕ) = 2 * et by omega, hσt, hwt0, pow_zero, mul_one] at h; exact h
        have h2K : (2 : ℝ) < K0 := by linarith
        calc (q₁ : ℝ) < 2 * (t : ℝ) ^ 4 := by exact_mod_cast hq1_lt
          _ < K0 * K0 ^ 4 := by gcongr
          _ = K0 ^ 5 := by ring
          _ ≤ K0 ^ 11 := pow_le_pow_right₀ hK1 (by decide)
      · -- Subcase (3f): et >= 3!
        have het3 : 3 ≤ et := by omega
        have h3wt_sq : (3 ^ wt) ^ 2 < 2 * t ^ (2 * et) := by
          have h1 : (3 ^ wt) ^ 2 < q₁ * 3 ^ wt := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right h3wt_lt_q1 (by positivity)
          have h2 := sigma_prime_pow_lt_two_pow_b5 ht_p (e := 2 * et)
          rw [hσt] at h2; omega
        have h2K : (2 : ℝ) < K0 := by linarith
        have hsq : ((t : ℝ) ^ (2 * et + 1)) ^ 960 < K0 ^ 1441 * (t : ℝ) ^ (962 * et + 2886) := by
          have h3r : ((3 ^ wt : ℕ) : ℝ) ^ 2 < K0 * (t : ℝ) ^ (2 * et) := by
            have hnat : (((3 ^ wt) ^ 2 : ℕ) : ℝ) < ((2 * t ^ (2 * et) : ℕ) : ℝ) := by exact_mod_cast h3wt_sq
            push_cast at hnat
            calc ((3 ^ wt : ℕ) : ℝ) ^ 2 < 2 * (t : ℝ) ^ (2 * et) := hnat
              _ ≤ K0 * (t : ℝ) ^ (2 * et) := by gcongr
          calc ((t : ℝ) ^ (2 * et + 1)) ^ 960 = (((t : ℝ) ^ (2 * et + 1)) ^ 480) ^ 2 := by ring
            _ < (K0 ^ 480 * ((t : ℝ) ^ 3 * ((3 ^ wt : ℕ) : ℝ)) ^ 481) ^ 2 :=
                pow_lt_pow_left₀ habc_t (by positivity) (by decide)
            _ = K0 ^ 960 * (t : ℝ) ^ 2886 * (((3 ^ wt : ℕ) : ℝ) ^ 2) ^ 481 := by ring
            _ < K0 ^ 960 * (t : ℝ) ^ 2886 * (K0 * (t : ℝ) ^ (2 * et)) ^ 481 := by gcongr
            _ = K0 ^ 1441 * (t : ℝ) ^ (962 * et + 2886) := by rw [mul_pow, ← pow_mul]; ring
        -- Cube hsq so 3*(LHS - RHS) >= 2*et * 474!
        have hcube : ((t : ℝ) ^ (2 * et)) ^ 474 < K0 ^ 4323 := by
          have h1 : (((t : ℝ) ^ (2 * et + 1)) ^ 960) ^ 3 < (K0 ^ 1441 * (t : ℝ) ^ (962 * et + 2886)) ^ 3 :=
            pow_lt_pow_left₀ hsq (by positivity) (by decide)
          have hle_exp : 474 * (2 * et) + 3 * (962 * et + 2886) ≤ 3 * ((2 * et + 1) * 960) := by omega
          have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_p.pos
          have h2 : ((t : ℝ) ^ (2 * et)) ^ 474 * (t : ℝ) ^ (3 * (962 * et + 2886)) <
              K0 ^ 4323 * (t : ℝ) ^ (3 * (962 * et + 2886)) := by
            calc ((t : ℝ) ^ (2 * et)) ^ 474 * (t : ℝ) ^ (3 * (962 * et + 2886))
                = (t : ℝ) ^ (474 * (2 * et) + 3 * (962 * et + 2886)) := by rw [← pow_mul, mul_comm (2 * et) 474, ← pow_add]
              _ ≤ (t : ℝ) ^ (3 * ((2 * et + 1) * 960)) := pow_le_pow_right₀ ht1 hle_exp
              _ = (((t : ℝ) ^ (2 * et + 1)) ^ 960) ^ 3 := by rw [← pow_mul, ← pow_mul]; ring_nf
              _ < (K0 ^ 1441 * (t : ℝ) ^ (962 * et + 2886)) ^ 3 := h1
              _ = K0 ^ 4323 * (t : ℝ) ^ (3 * (962 * et + 2886)) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
          exact lt_of_mul_lt_mul_right h2 (by positivity)
        have ht2e_lt : (t : ℝ) ^ (2 * et) < K0 ^ 10 := lt_pow_of_pow_lt_pow_b5 hK1 hcube (by decide)
        have hq1_lt : q₁ < 2 * t ^ (2 * et) := by
          have h1 : q₁ ≤ q₁ * 3 ^ wt := Nat.le_mul_of_pos_right q₁ (by positivity)
          have h2 := sigma_prime_pow_lt_two_pow_b5 ht_p (e := 2 * et)
          rw [hσt] at h2; omega
        calc (q₁ : ℝ) < 2 * (t : ℝ) ^ (2 * et) := by exact_mod_cast hq1_lt
          _ < K0 * K0 ^ 10 := by gcongr
          _ = K0 ^ 11 := by ring

/-! ### Théorème 4 — Borne uniforme `B5` (TOUT `c₁ ≥ 1` via `kuhnel_omega_ge_six` + Lemme Nucléaire) -/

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
  · -- c1 >= 2: ABC on 1 + 2 * q1^c1 = 3^(2*e2 + 1) => q1 < K^3, 3^(2*e2) < K^6!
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
        _ = K0 ^ 961 * (q₁ : ℝ) ^ 481 := by rw [mul_pow]; ring
    have hq1_2_le : (q₁ : ℝ) ^ 2 ≤ ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) := by
      have hnat : q₁ ^ 2 ≤ 3 ^ (2 * e₂ + 1) := by
        have : q₁ ^ 2 ≤ q₁ ^ c₁ := Nat.pow_le_pow_right hq₁_p.pos hc₁_ge2
        omega
      exact_mod_cast hnat
    have hq1_red : (q₁ : ℝ) ^ 479 < K0 ^ 961 := by
      have h1 : (q₁ : ℝ) ^ 479 * (q₁ : ℝ) ^ 481 < K0 ^ 961 * (q₁ : ℝ) ^ 481 := by
        calc (q₁ : ℝ) ^ 479 * (q₁ : ℝ) ^ 481 = ((q₁ : ℝ) ^ 2) ^ 480 := by ring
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
        _ = K0 ^ 2404 := by ring
    have h3_lt6 : ((3 ^ (2 * e₂) : ℕ) : ℝ) < K0 ^ 6 := lt_pow_of_pow_lt_pow_b5 hK1 h3_pow (by decide)
    exact ⟨lt_of_lt_of_le hq1_lt3 (pow_le_pow_right₀ hK1 (by decide)),
           lt_of_lt_of_le h3_lt6 (pow_le_pow_right₀ hK1 (by decide))⟩
  · -- c1 = 1! Use Kuhnel omega(n) >= 6 to extract a SECOND pure-v prime t != r!
    have hc₁_eq1 : c₁ = 1 := by omega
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
      rw [hpf, Finset.card_insert_of_notMem (by simp [hne01, hne03]),
        Finset.card_pair hne13]
    have hcard_sdiff : 2 ≤ (P.m.primeFactors \ P.index.primeFactors).card := by
      rw [Finset.card_sdiff_of_subset hsub_dm]; omega
    have hcard_er : ((P.m.primeFactors \ P.index.primeFactors).erase r).card ≥ 1 := by
      rw [Finset.card_erase_of_mem hr_pure]; omega
    obtain ⟨t, ht_er⟩ := Finset.card_pos.mp (by omega : 0 < ((P.m.primeFactors \ P.index.primeFactors).erase r).card)
    have ht_ne_r : t ≠ r := (Finset.mem_erase.mp ht_er).1
    have ht_pure : t ∈ P.m.primeFactors \ P.index.primeFactors := (Finset.mem_erase.mp ht_er).2
    have ht_m : t ∈ P.m.primeFactors := (Finset.mem_sdiff.mp ht_pure).1
    have ht_not_d : t ∉ P.index.primeFactors := (Finset.mem_sdiff.mp ht_pure).2
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_m
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    have ht_odd : Odd t := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors ht_m) hm_n)
    have ht_ne3 : t ≠ 3 := fun h3 ↦ ht_not_d (by rw [h3, hpf]; simp)
    have ht_ne_q0 : t ≠ q₀ := fun h0 ↦ ht_not_d (by rw [h0, hpf]; simp)
    have ht_ge5 : 5 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
    set et := P.m.factorization t
    have het_ge1 : 1 ≤ et :=
      (ht_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors ht_m)
    -- Show v_{q0}(sigma(t^(2*et))) = 0 since sum = 1 and r contributes 1!
    have hvt_q0 : (σ 1 (t ^ (2 * et))).factorization q₀ = 0 := by
      have hpair_le : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ +
          (σ 1 (t ^ (2 * et))).factorization q₀ ≤
          ∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
            (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀ := by
        have hsub : ({r, t} : Finset ℕ) ⊆ P.m.primeFactors \ P.index.primeFactors := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have h1 := Finset.sum_le_sum_of_subset (f := fun w ↦ (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀) hsub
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

/-! ### Théorème 5 — Fermeture `100 %` de `B5` à `N = 480` : `(radical P.index : ℝ) < K(1/480)^317` ! -/

private theorem b5_er_eq_one_n480_b5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ r e₁ d₂ f₁ f₂ : ℕ}
    (hq₁_p : q₁.Prime) (hq₁_ge5 : 5 ≤ q₁) (hne13 : q₁ ≠ 3)
    (hr_p : r.Prime) (hr_ge5 : 5 ≤ r)
    (he₁ : 1 ≤ e₁) (hf₁_le : f₁ ≤ 2 * e₁)
    (hσq1 : σ 1 (q₁ ^ (2 * e₁)) = q₀ * 3 ^ d₂)
    (hσr : σ 1 (r ^ 2) = q₀ * q₁ ^ f₁ * 3 ^ f₂)
    (hq₁_lt : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (h3d₂_lt : ((3 ^ d₂ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (htrich : q₁ ^ (2 * e₁ + 1) < 6 * (((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) - (q₁ - 1) * 3 ^ d₂ + 1) ∨
      q₁ ^ f₁ < 6 * ((q₁ - 1) * 3 ^ d₂) ∨
      (q₁ ^ f₁) ^ 2 < 2 * 6 ^ 2 * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 1) :
    ((3 * q₀ * q₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 271 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  set x := (q₁ - 1) * 3 ^ d₂
  set Q := q₁ ^ (2 * e₁ + 1)
  have hx_ge4 : 4 ≤ x := by
    have : 1 ≤ 3 ^ d₂ := Nat.one_le_pow _ _ (by decide)
    have : 4 ≤ q₁ - 1 := by omega
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ (q₁ - 1) * 3 ^ d₂ := Nat.mul_le_mul ‹_› ‹_›
  have hx_lt : (x : ℝ) < K0 ^ 22 := by
    have hnat : x < q₁ * 3 ^ d₂ := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    calc (x : ℝ) < (q₁ : ℝ) * ((3 ^ d₂ : ℕ) : ℝ) := by exact_mod_cast hnat
      _ < K0 ^ 11 * K0 ^ 11 := by gcongr
      _ = K0 ^ 22 := by ring
  have hxq0 : x * q₀ + 1 = Q := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσq1] at h; dsimp only [x, Q]; linarith
  have hq0_lt_Q : q₀ < Q := by nlinarith
  have hf₂_le1 : f₂ ≤ 1 := by
    by_contra h2
    have h9 : 9 ∣ r ^ 2 + r + 1 := by
      have hphi : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
        rw [sigma_one_prime_pow hr_p]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      rw [← hphi, hσr]
      have : 9 ∣ 3 ^ f₂ := ⟨3 ^ (f₂ - 2), by
        rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, show 2 + (f₂ - 2) = f₂ by omega]⟩
      exact dvd_mul_of_dvd_right this _
    exact not_nine_dvd_phi3_b5 r h9
  have h3f₂_le3 : 3 ^ f₂ ≤ 3 := by
    calc 3 ^ f₂ ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hf₂_le1
      _ = 3 := pow_one 3
  -- Quick early exit if Q < 6 * ... < 36 * x^4 < K^90
  rcases htrich with hEarly | hBranch
  · have hQ_lt : (Q : ℝ) < K0 ^ 90 := by
      have h1 : Q < 36 * x ^ 4 := by
        have hM : x ^ 2 * (3 * x ^ 2 + 1) - x + 1 ≤ 6 * x ^ 4 := by nlinarith
        omega
      have h36 : (36 : ℝ) < K0 ^ 2 := by nlinarith
      calc (Q : ℝ) < 36 * (x : ℝ) ^ 4 := by exact_mod_cast h1
        _ < K0 ^ 2 * (K0 ^ 22) ^ 4 := by gcongr
        _ = K0 ^ 90 := by ring
    have h3K : (3 : ℝ) < K0 := by linarith
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 90 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 90 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 102 := by ring
      _ ≤ K0 ^ 271 := pow_le_pow_right₀ hK1 (by decide)
  -- Main ABC equation: x * (2*r + 1)^2 + (3 * x + 4 * 3^f2 * q1^f1) = 4 * 3^f2 * q1^(2*e1 + 1 + f1)
  set A_t := x * (2 * r + 1) ^ 2
  set B_t := 3 * x + 4 * 3 ^ f₂ * q₁ ^ f₁
  set C_t := 4 * 3 ^ f₂ * q₁ ^ (2 * e₁ + 1 + f₁)
  have hABC_eq : A_t + B_t = C_t := by
    have hphi : r ^ 2 + r + 1 = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
      have h1 : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
        rw [sigma_one_prime_pow hr_p]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      rw [← h1, hσr]
    have hqpow : q₁ ^ (2 * e₁ + 1 + f₁) = Q * q₁ ^ f₁ := pow_add q₁ _ _
    dsimp only [A_t, B_t, C_t]; rw [hqpow]
    have h1 : x * ((2 * r + 1) ^ 2 + 3) = 4 * (x * q₀) * q₁ ^ f₁ * 3 ^ f₂ := by nlinarith
    nlinarith [hxq0]
  have hG_le : Nat.gcd A_t B_t ≤ 15 * x := by
    set G := Nat.gcd A_t B_t
    have hGB : G ∣ B_t := Nat.gcd_dvd_right A_t B_t
    have hGC : G ∣ C_t := hABC_eq ▸ dvd_add (Nat.gcd_dvd_left A_t B_t) hGB
    by_cases hf10 : f₁ = 0
    · have hB_le : B_t ≤ 15 * x := by dsimp only [B_t]; rw [hf10, pow_zero, mul_one]; omega
      exact le_trans (Nat.le_of_dvd (by positivity) hGB) hB_le
    · have hcop_q1 : Nat.Coprime G q₁ := by
        rw [Nat.coprime_comm, hq₁_p.coprime_iff_not_dvd]
        intro hq1G
        have hq1B : q₁ ∣ B_t := dvd_trans hq1G hGB
        have hq1_term : q₁ ∣ 4 * 3 ^ f₂ * q₁ ^ f₁ :=
          dvd_mul_of_dvd_right (dvd_pow_self q₁ hf10) _
        have hq1_3x : q₁ ∣ 3 * x := (Nat.dvd_add_left hq1_term).mp hq1B
        rcases hq₁_p.dvd_mul.mp hq1_3x with h3 | hx_d
        · exact hne13 ((Nat.prime_three.eq_one_or_self_of_dvd q₁ h3).resolve_left hq₁_p.ne_one)
        · rcases hq₁_p.dvd_mul.mp hx_d with hm1 | h3d
          · exact absurd (Nat.le_of_dvd (by omega) hm1) (by omega)
          · exact hne13 ((Nat.prime_three.eq_one_or_self_of_dvd q₁ (hq₁_p.dvd_of_dvd_pow h3d)).resolve_left hq₁_p.ne_one)
      have hG_dvd_12 : G ∣ 4 * 3 ^ f₂ := by
        have hcop_pow : Nat.Coprime G (q₁ ^ (2 * e₁ + 1 + f₁)) := Nat.Coprime.pow_right _ hcop_q1
        exact hcop_pow.dvd_of_dvd_mul_right hGC
      have hG_le12 : G ≤ 4 * 3 ^ f₂ := Nat.le_of_dvd (by positivity) hG_dvd_12
      omega
  have hB_le : B_t ≤ 15 * x * q₁ ^ f₁ := by
    have h1 : 1 ≤ q₁ ^ f₁ := Nat.one_le_pow _ _ hq₁_p.pos
    have h2 : 4 * 3 ^ f₂ ≤ 3 * x := by omega
    dsimp only [B_t]; nlinarith
  have hrad : radical (A_t * B_t * C_t) ≤ 90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ := by
    have h1 : radical (A_t * B_t * C_t) ≤ 6 * x * q₁ * (2 * r + 1) * B_t := by
      apply radical_le_of_prime_dvd_b5 (by positivity)
      intro w hw hd
      rcases hw.dvd_mul.mp hd with h12 | h3
      · rcases hw.dvd_mul.mp h12 with hA | hB
        · rcases hw.dvd_mul.mp hA with hxw | hrw
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxw 6) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hrw) _) _
        · exact dvd_mul_of_dvd_right hB _
      · rcases hw.dvd_mul.mp h3 with h3a | h3b
        · rcases hw.dvd_mul.mp h3a with h4 | h3f
          · have hw2 : w ∣ 2 := hw.dvd_of_dvd_pow (show w ∣ 2 ^ 2 from h4)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hw2 (by decide : 2 ∣ 6)) _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (hw.dvd_of_dvd_pow h3f) (by decide : 3 ∣ 6)) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h3b) _) _) _
    calc radical (A_t * B_t * C_t) ≤ 6 * x * q₁ * (2 * r + 1) * B_t := h1
      _ ≤ 6 * x * q₁ * (2 * r + 1) * (15 * x * q₁ ^ f₁) := Nat.mul_le_mul_left _ hB_le
      _ = 90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ := by ring
  have habc := abc_480_gcd_b5 K hABC (by positivity) (by positivity) hABC_eq hrad
  -- Clean squared ABC inequality:
  -- C_t >= 4 * Q * q1^f1, G <= 15*x => 4 / (15*x) >= 1 / (4*x) => (4*x) * C_t >= 16*x * Q * q1^f1 >= G * Q * q1^f1!
  have hQ_f1_le : (Q : ℝ) * (q₁ : ℝ) ^ f₁ * (Nat.gcd A_t B_t : ℝ) ≤ (4 : ℝ) * (x : ℝ) * (C_t : ℝ) := by
    have hnat : Q * q₁ ^ f₁ * Nat.gcd A_t B_t ≤ 4 * x * C_t := by
      have h1 : Q * q₁ ^ f₁ * Nat.gcd A_t B_t ≤ Q * q₁ ^ f₁ * (15 * x) := Nat.mul_le_mul_left _ hG_le
      have h2 : 1 ≤ 3 ^ f₂ := Nat.one_le_pow _ _ (by decide)
      have hC_ge : 4 * Q * q₁ ^ f₁ ≤ C_t := by
        dsimp only [C_t]; rw [pow_add]
        calc 4 * Q * q₁ ^ f₁ = 4 * 1 * (Q * q₁ ^ f₁) := by ring
          _ ≤ 4 * 3 ^ f₂ * (Q * q₁ ^ f₁) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2)
          _ = 4 * 3 ^ f₂ * (Q * q₁ ^ f₁) := rfl
      nlinarith
    exact_mod_cast hnat
  have h2r1_sq : ((2 * r + 1 : ℕ) : ℝ) ^ 2 < 12 * (Q : ℝ) * (q₁ : ℝ) ^ f₁ := by
    have hnat : (2 * r + 1) ^ 2 < 12 * Q * q₁ ^ f₁ := by
      have h1 : x * (2 * r + 1) ^ 2 < 4 * 3 ^ f₂ * (Q * q₁ ^ f₁) := by
        have : A_t < C_t := by omega
        dsimp only [A_t, C_t] at this; rwa [pow_add] at this
      have h2 : 4 * (2 * r + 1) ^ 2 ≤ x * (2 * r + 1) ^ 2 := Nat.mul_le_mul_right _ hx_ge4
      have h3 : 4 * 3 ^ f₂ ≤ 12 := by omega
      nlinarith
    exact_mod_cast hnat
  -- rad^2 < K^115 * Q * (q1^f1)^3  (since 90^2 * 12 = 97200 < K^5, x^4 < K^88, q1^2 < K^22; 5 + 88 + 22 = 115!)
  have hrad_sq : (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 2 <
      K0 ^ 115 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3 := by
    have h97200 : (97200 : ℝ) < K0 ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hK10.le 5]
    push_cast
    calc (90 * (x : ℝ) ^ 2 * (q₁ : ℝ) * (2 * (r : ℝ) + 1) * (q₁ : ℝ) ^ f₁) ^ 2
        = 8100 * (x : ℝ) ^ 4 * (q₁ : ℝ) ^ 2 * ((2 * (r : ℝ) + 1) ^ 2) * ((q₁ : ℝ) ^ f₁) ^ 2 := by ring
      _ < 8100 * (x : ℝ) ^ 4 * (q₁ : ℝ) ^ 2 * (12 * (Q : ℝ) * (q₁ : ℝ) ^ f₁) * ((q₁ : ℝ) ^ f₁) ^ 2 := by
          have : (2 * (r : ℝ) + 1) ^ 2 < 12 * (Q : ℝ) * (q₁ : ℝ) ^ f₁ := by simpa using h2r1_sq
          gcongr
      _ = 97200 * (x : ℝ) ^ 4 * (q₁ : ℝ) ^ 2 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3 := by ring
      _ < K0 ^ 5 * (K0 ^ 22) ^ 4 * (K0 ^ 11) ^ 2 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3 := by gcongr
      _ = K0 ^ 115 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3 := by ring
  -- Now squared ABC: ((Q * q1^f1)^2)^480 < K^23040 * K^960 * (K^115 * Q * (q1^f1)^3)^481
  -- Wait: (4*x) < K^23, so ((4*x)^2)^480 < K^(46*480) = K^22080!
  have h4x_lt : (4 : ℝ) * (x : ℝ) < K0 ^ 23 := by
    calc (4 : ℝ) * (x : ℝ) < K0 * K0 ^ 22 := by gcongr; linarith
      _ = K0 ^ 23 := by ring
  have hABC_sq : ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 960 <
      K0 ^ 78355 * (Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 1443 := by
    have hG_pos : (0 : ℝ) < (Nat.gcd A_t B_t : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (by positivity))
    have hstep1 : ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 <
        ((4 : ℝ) * (x : ℝ)) ^ 480 * K0 ^ 480 * (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := by
      have hmul : ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 * (Nat.gcd A_t B_t : ℝ) ^ 480 <
          (((4 : ℝ) * (x : ℝ)) ^ 480 * K0 ^ 480 * (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481) *
            (Nat.gcd A_t B_t : ℝ) ^ 480 := by
        calc ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 * (Nat.gcd A_t B_t : ℝ) ^ 480
            = ((Q : ℝ) * (q₁ : ℝ) ^ f₁ * (Nat.gcd A_t B_t : ℝ)) ^ 480 := (mul_pow _ _ _).symm
          _ ≤ ((4 : ℝ) * (x : ℝ) * (C_t : ℝ)) ^ 480 := pow_le_pow_left₀ (by positivity) hQ_f1_le 480
          _ = ((4 : ℝ) * (x : ℝ)) ^ 480 * (C_t : ℝ) ^ 480 := mul_pow _ _ _
          _ < ((4 : ℝ) * (x : ℝ)) ^ 480 *
              ((Nat.gcd A_t B_t : ℝ) ^ 480 * K0 ^ 480 * (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481) :=
              mul_lt_mul_of_pos_left habc (by positivity)
          _ = (((4 : ℝ) * (x : ℝ)) ^ 480 * K0 ^ 480 * (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481) *
              (Nat.gcd A_t B_t : ℝ) ^ 480 := by ring
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    calc ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 960
        = (((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480) ^ 2 := by ring
      _ < (((4 : ℝ) * (x : ℝ)) ^ 480 * K0 ^ 480 * (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481) ^ 2 :=
          pow_lt_pow_left₀ hstep1 (by positivity) (by decide)
      _ = ((4 : ℝ) * (x : ℝ)) ^ 960 * K0 ^ 960 *
          ((((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 2) ^ 481 := by ring
      _ < (K0 ^ 23) ^ 960 * K0 ^ 960 * (K0 ^ 115 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3) ^ 481 := by gcongr
      _ = K0 ^ 78355 * (Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 1443 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
  rcases hBranch with hY_small | hY3_bound
  · -- Branch (a): q1^f1 < 6 * x < K^23
    have hYf_lt : (q₁ : ℝ) ^ f₁ < K0 ^ 23 := by
      have h6 : (6 : ℝ) < K0 := by linarith
      calc (q₁ : ℝ) ^ f₁ < (6 : ℝ) * (x : ℝ) := by exact_mod_cast hY_small
        _ < K0 * K0 ^ 22 := by gcongr
        _ = K0 ^ 23 := by ring
    have hQ_red : (Q : ℝ) ^ 479 < K0 ^ 89464 := by
      have h1 : (Q : ℝ) ^ 479 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) <
          K0 ^ 89464 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) := by
        calc (Q : ℝ) ^ 479 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960)
            = ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 960 := by rw [mul_pow]; ring
          _ < K0 ^ 78355 * (Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 1443 := hABC_sq
          _ = K0 ^ 78355 * ((q₁ : ℝ) ^ f₁) ^ 483 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) := by ring
          _ < K0 ^ 78355 * (K0 ^ 23) ^ 483 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) := by gcongr
          _ = K0 ^ 89464 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) := by ring
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hQ_lt : (Q : ℝ) < K0 ^ 187 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
    have h3K : (3 : ℝ) < K0 := by linarith
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 187 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 187 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 199 := by ring
      _ ≤ K0 ^ 271 := pow_le_pow_right₀ hK1 (by decide)
  · -- Branch (b): (q1^f1)^3 < 72 * x * Q < K^24 * Q!
    have hY3_lt : ((q₁ : ℝ) ^ f₁) ^ 3 < K0 ^ 24 * (Q : ℝ) := by
      have hnat : (q₁ ^ f₁) ^ 3 < 72 * x * Q := by
        have h1 : (q₁ ^ f₁) ^ 2 * q₁ ^ f₁ < (72 * x * q₁ ^ (2 * e₁ + 1 - f₁)) * q₁ ^ f₁ :=
          Nat.mul_lt_mul_of_pos_right (by simpa [pow_one] using hY3_bound) (pow_pos hq₁_p.pos f₁)
        have h2 : q₁ ^ (2 * e₁ + 1 - f₁) * q₁ ^ f₁ = Q := by
          dsimp only [Q]; rw [← pow_add, show 2 * e₁ + 1 - f₁ + f₁ = 2 * e₁ + 1 by omega]
        calc (q₁ ^ f₁) ^ 3 = (q₁ ^ f₁) ^ 2 * q₁ ^ f₁ := by ring
          _ < (72 * x * q₁ ^ (2 * e₁ + 1 - f₁)) * q₁ ^ f₁ := h1
          _ = 72 * x * (q₁ ^ (2 * e₁ + 1 - f₁) * q₁ ^ f₁) := by ring
          _ = 72 * x * Q := by rw [h2]
      have h72 : (72 : ℝ) < K0 ^ 2 := by nlinarith
      calc ((q₁ : ℝ) ^ f₁) ^ 3 < (72 : ℝ) * (x : ℝ) * (Q : ℝ) := by exact_mod_cast hnat
        _ < K0 ^ 2 * K0 ^ 22 * (Q : ℝ) := by gcongr
        _ = K0 ^ 24 * (Q : ℝ) := by ring
    -- Cube hABC_sq:
    have hQ_red : (Q : ℝ) ^ 954 < K0 ^ 246657 := by
      have h1 : (Q : ℝ) ^ 954 * ((Q : ℝ) ^ 1926 * ((q₁ : ℝ) ^ f₁) ^ 2880) <
          K0 ^ 246657 * ((Q : ℝ) ^ 1926 * ((q₁ : ℝ) ^ f₁) ^ 2880) := by
        calc (Q : ℝ) ^ 954 * ((Q : ℝ) ^ 1926 * ((q₁ : ℝ) ^ f₁) ^ 2880)
            = (((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 960) ^ 3 := by rw [mul_pow, mul_pow]; ring
          _ < (K0 ^ 78355 * (Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 1443) ^ 3 :=
              pow_lt_pow_left₀ hABC_sq (by positivity) (by decide)
          _ = K0 ^ 235065 * (Q : ℝ) ^ 1443 * (((q₁ : ℝ) ^ f₁) ^ 3) ^ 483 * ((q₁ : ℝ) ^ f₁) ^ 2880 := by ring
          _ < K0 ^ 235065 * (Q : ℝ) ^ 1443 * (K0 ^ 24 * (Q : ℝ)) ^ 483 * ((q₁ : ℝ) ^ f₁) ^ 2880 := by gcongr
          _ = K0 ^ 246657 * ((Q : ℝ) ^ 1926 * ((q₁ : ℝ) ^ f₁) ^ 2880) := by rw [mul_pow]; ring
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hQ_lt : (Q : ℝ) < K0 ^ 259 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
    have h3K : (3 : ℝ) < K0 := by linarith
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 259 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 259 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 271 := by ring

private theorem b5_er_eq_two_n480_b5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ r e₁ d₂ f₁ f₂ : ℕ}
    (hq₁_p : q₁.Prime) (hq₁_ge5 : 5 ≤ q₁) (hr_p : r.Prime) (hr_ge5 : 5 ≤ r) (hr_ne_q1 : r ≠ q₁)
    (he₁ : 1 ≤ e₁) (hf₁_le : f₁ ≤ 2 * e₁)
    (hσq1 : σ 1 (q₁ ^ (2 * e₁)) = q₀ * 3 ^ d₂)
    (hσr : σ 1 (r ^ 4) = q₀ * q₁ ^ f₁ * 3 ^ f₂)
    (hq₁_lt : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (h3d₂_lt : ((3 ^ d₂ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (htrich : q₁ ^ (2 * e₁ + 1) < 6 * (((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) - (q₁ - 1) * 3 ^ d₂ + 1) ∨
      q₁ ^ f₁ < 6 * ((q₁ - 1) * 3 ^ d₂) ∨
      (q₁ ^ f₁) ^ 2 < 2 * 6 ^ 4 * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 3) :
    ((3 * q₀ * q₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 317 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  set x := (q₁ - 1) * 3 ^ d₂
  set Q := q₁ ^ (2 * e₁ + 1)
  have hx_ge4 : 4 ≤ x := by
    have : 1 ≤ 3 ^ d₂ := Nat.one_le_pow _ _ (by decide)
    have : 4 ≤ q₁ - 1 := by omega
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ (q₁ - 1) * 3 ^ d₂ := Nat.mul_le_mul ‹_› ‹_›
  have hx_lt : (x : ℝ) < K0 ^ 22 := by
    have hnat : x < q₁ * 3 ^ d₂ := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    calc (x : ℝ) < (q₁ : ℝ) * ((3 ^ d₂ : ℕ) : ℝ) := by exact_mod_cast hnat
      _ < K0 ^ 11 * K0 ^ 11 := by gcongr
      _ = K0 ^ 22 := by ring
  have hxq0 : x * q₀ + 1 = Q := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσq1] at h; dsimp only [x, Q]; linarith
  have hq0_lt_Q : q₀ < Q := by nlinarith
  have h3K : (3 : ℝ) < K0 := by linarith
  -- f2 = 0 by 3 nmid Phi_5(r)
  have hf₂0 : f₂ = 0 := by
    by_contra hne0
    have hphi5 : σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
      rw [sigma_one_prime_pow hr_p]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have h3_dvd : 3 ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
      rw [← hphi5, hσr]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
    have hr_ndvd3 : ¬ 3 ∣ r := fun h3 ↦ by
      have := Nat.le_of_dvd (by decide) ((hr_p.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide) ▸ dvd_refl r)
      omega
    exact not_three_dvd_phi5_b5 r hr_ndvd3 h3_dvd
  rw [hf₂0, pow_zero, mul_one] at hσr
  -- Early exit from trichotomy
  rcases htrich with hEarly | hBranch
  · have hQ_lt : (Q : ℝ) < K0 ^ 90 := by
      have h1 : Q < 36 * x ^ 4 := by
        have hM : x ^ 2 * (3 * x ^ 2 + 1) - x + 1 ≤ 6 * x ^ 4 := by nlinarith
        omega
      have h36 : (36 : ℝ) < K0 ^ 2 := by nlinarith
      calc (Q : ℝ) < 36 * (x : ℝ) ^ 4 := by exact_mod_cast h1
        _ < K0 ^ 2 * (K0 ^ 22) ^ 4 := by gcongr
        _ = K0 ^ 90 := by ring
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 90 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 90 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 102 := by ring
      _ ≤ K0 ^ 317 := pow_le_pow_right₀ hK1 (by decide)
  -- Check (r - 1) * q1^f1 <= x vs x < (r - 1) * q1^f1
  have hgeom_r : 1 + (r - 1) * q₀ * q₁ ^ f₁ = r ^ 5 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr_p 4
    rw [hσr] at h; linarith
  have hne_W : (r - 1) * q₁ ^ f₁ ≠ x := by
    intro heq
    have h1 : r ^ 5 = Q := by
      have h2 : (r - 1) * q₁ ^ f₁ * q₀ = x * q₀ := congrArg (· * q₀) heq
      omega
    have hr_dvd_Q : r ∣ q₁ ^ (2 * e₁ + 1) := by rw [← h1]; exact dvd_pow_self r (by decide)
    exact hr_ne_q1 ((hq₁_p.eq_one_or_self_of_dvd r (hr_p.dvd_of_dvd_pow hr_dvd_Q)).resolve_left hr_p.ne_one)
  by_cases hsmallW : (r - 1) * q₁ ^ f₁ < x
  · have hr_le : r ≤ x := by
      have : r - 1 < x := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hq₁_p.pos f₁)) hsmallW
      omega
    have hq0_lt : q₀ < 2 * x ^ 4 := by
      have h1 : q₀ ≤ q₀ * q₁ ^ f₁ := Nat.le_mul_of_pos_right _ (pow_pos hq₁_p.pos f₁)
      have h2 := sigma_prime_pow_lt_two_pow_b5 hr_p (e := 4)
      rw [hσr] at h2
      have h3 : r ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hr_le 4
      omega
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * (K0 * (K0 ^ 22) ^ 4) * K0 ^ 11 := by
          have hq0r : (q₀ : ℝ) < K0 * (K0 ^ 22) ^ 4 := by
            have h2K : (2 : ℝ) < K0 := by linarith
            calc (q₀ : ℝ) < 2 * (x : ℝ) ^ 4 := by exact_mod_cast hq0_lt
              _ < K0 * (K0 ^ 22) ^ 4 := by gcongr
          gcongr
      _ = K0 ^ 101 := by ring
      _ ≤ K0 ^ 317 := pow_le_pow_right₀ hK1 (by decide)
  · -- x < (r - 1) * q1^f1! Goormaghtigh equation: B_g + W_g = A_g
    have hW_pos : 0 < (r - 1) * q₁ ^ f₁ - x := by omega
    set A_g := (r - 1) * q₁ ^ (2 * e₁ + 1 + f₁)
    set B_g := x * r ^ 5
    set W_g := (r - 1) * q₁ ^ f₁ - x
    have hABC_eq : B_g + W_g = A_g := by
      have hqpow : q₁ ^ (2 * e₁ + 1 + f₁) = Q * q₁ ^ f₁ := pow_add q₁ _ _
      dsimp only [A_g, B_g, W_g]; rw [hqpow]
      zify [show x ≤ (r - 1) * q₁ ^ f₁ by omega] at hxq0 hgeom_r ⊢
      nlinarith
    have hG_le : Nat.gcd B_g W_g ≤ x := by
      set G := Nat.gcd B_g W_g
      have hGB : G ∣ x * r ^ 5 := Nat.gcd_dvd_left B_g W_g
      have hGA : G ∣ (r - 1) * q₁ ^ (2 * e₁ + 1 + f₁) := hABC_eq ▸ dvd_add hGB (Nat.gcd_dvd_right B_g W_g)
      have hcop_rA : Nat.Coprime r ((r - 1) * q₁ ^ (2 * e₁ + 1 + f₁)) := by
        apply Nat.Coprime.mul_right
        · exact (hr_p.coprime_iff_not_dvd.mpr fun hd ↦ absurd (Nat.le_of_dvd (by omega) hd) (by omega))
        · exact Nat.Coprime.pow_right _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
            hr_ne_q1 ((hq₁_p.eq_one_or_self_of_dvd r hd).resolve_left hr_p.ne_one))
      have hcop_rG : Nat.Coprime (r ^ 5) G :=
        Nat.Coprime.pow_left 5 (Nat.Coprime.coprime_dvd_right hGA hcop_rA)
      exact Nat.le_of_dvd (by omega) (hcop_rG.symm.dvd_of_dvd_mul_right hGB)
    have hrad : radical (B_g * W_g * A_g) ≤ x * q₁ * r ^ 3 * q₁ ^ f₁ := by
      have h1 : radical (B_g * W_g * A_g) ≤ x * q₁ * r * (r - 1) * W_g := by
        apply radical_le_of_prime_dvd_b5 (by positivity)
        intro w hw hd
        rcases hw.dvd_mul.mp hd with h12 | h3
        · rcases hw.dvd_mul.mp h12 with hB | hW
          · rcases hw.dvd_mul.mp hB with hxw | hrw
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hxw q₁) r) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hrw) _) _) _
          · exact dvd_mul_of_dvd_right hW _
        · rcases hw.dvd_mul.mp h3 with hr1 | hq
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr1 _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hq) x) r) _) _
      have hW_le : W_g ≤ r * q₁ ^ f₁ := by
        dsimp only [W_g]
        calc (r - 1) * q₁ ^ f₁ - x ≤ (r - 1) * q₁ ^ f₁ := Nat.sub_le _ _
          _ ≤ r * q₁ ^ f₁ := Nat.mul_le_mul_right _ (Nat.sub_le r 1)
      calc radical (B_g * W_g * A_g) ≤ x * q₁ * r * (r - 1) * W_g := h1
        _ ≤ x * q₁ * r * r * (r * q₁ ^ f₁) := by
            have : r - 1 ≤ r := Nat.sub_le r 1
            nlinarith [Nat.mul_pos (Nat.mul_pos (by omega : 0 < x) hq₁_p.pos) hr_p.pos]
        _ = x * q₁ * r ^ 3 * q₁ ^ f₁ := by ring
    have habc := abc_480_gcd_b5 K hABC (by positivity) hW_pos hABC_eq hrad
    -- Note 2 * (r - 1) >= r (since r >= 5), so 2 * A_g >= r * Q * q1^f1!
    have hrQ_le : (r : ℝ) * (Q : ℝ) * (q₁ : ℝ) ^ f₁ ≤ 2 * (A_g : ℝ) := by
      have hnat : r * Q * q₁ ^ f₁ ≤ 2 * A_g := by
        dsimp only [A_g]; rw [pow_add]
        have : r ≤ 2 * (r - 1) := by omega
        calc r * Q * q₁ ^ f₁ = r * (Q * q₁ ^ f₁) := by ring
          _ ≤ 2 * (r - 1) * (Q * q₁ ^ f₁) := Nat.mul_le_mul_right _ this
          _ = 2 * ((r - 1) * (Q * q₁ ^ f₁)) := by ring
      exact_mod_cast hnat
    have h2x_lt : (2 : ℝ) * (x : ℝ) < K0 ^ 23 := by
      calc (2 : ℝ) * (x : ℝ) < K0 * K0 ^ 22 := by gcongr; linarith
        _ = K0 ^ 23 := by ring
    have hxq1_lt : (x : ℝ) * (q₁ : ℝ) < K0 ^ 33 := by
      calc (x : ℝ) * (q₁ : ℝ) < K0 ^ 22 * K0 ^ 11 := by gcongr
        _ = K0 ^ 33 := by ring
    -- Cancel r^480 and raise to 4th power using r^4 < Q * q1^f1!
    have hr4_lt : (r : ℝ) ^ 4 < (Q : ℝ) * (q₁ : ℝ) ^ f₁ := by
      have hnat : r ^ 4 < Q * q₁ ^ f₁ := by
        have h1 := prime_pow_lt_sigma_b5 hr_p (show 1 ≤ 4 by decide)
        rw [hσr] at h1
        exact lt_trans h1 (Nat.mul_lt_mul_of_pos_right hq0_lt_Q (pow_pos hq₁_p.pos f₁))
      exact_mod_cast hnat
    have hcore : ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 <
        K0 ^ 27393 * (r : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 481 := by
      have hstep : (r : ℝ) ^ 480 * ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 <
          (K0 ^ 27393 * (r : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 481) * (r : ℝ) ^ 480 := by
        calc (r : ℝ) ^ 480 * ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480
            = ((r : ℝ) * (Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 := by rw [mul_pow, mul_pow]; ring
          _ ≤ (2 * (A_g : ℝ)) ^ 480 := pow_le_pow_left₀ (by positivity) hrQ_le 480
          _ = 2 ^ 480 * (A_g : ℝ) ^ 480 := mul_pow _ _ _
          _ < 2 ^ 480 * ((Nat.gcd B_g W_g : ℝ) ^ 480 * K0 ^ 480 * (((x * q₁ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481) :=
              mul_lt_mul_of_pos_left habc (by positivity)
          _ ≤ (2 * (x : ℝ)) ^ 480 * K0 ^ 480 * ((x : ℝ) * (q₁ : ℝ) * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481 := by
              have hGr : (Nat.gcd B_g W_g : ℝ) ≤ (x : ℝ) := by exact_mod_cast hG_le
              push_cast
              calc 2 ^ 480 * ((Nat.gcd B_g W_g : ℝ) ^ 480 * K0 ^ 480 * ((x : ℝ) * (q₁ : ℝ) * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481)
                  ≤ 2 ^ 480 * ((x : ℝ) ^ 480 * K0 ^ 480 * ((x : ℝ) * (q₁ : ℝ) * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481) := by gcongr
                _ = (2 * (x : ℝ)) ^ 480 * K0 ^ 480 * ((x : ℝ) * (q₁ : ℝ) * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481 := by rw [mul_pow]; ring
          _ < (K0 ^ 23) ^ 480 * K0 ^ 480 * (K0 ^ 33 * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481 := by
              have hlt1 : (2 * (x : ℝ)) ^ 480 < (K0 ^ 23) ^ 480 := pow_lt_pow_left₀ h2x_lt (by positivity) (by decide)
              have hlt2 : ((x : ℝ) * (q₁ : ℝ) * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481 ≤
                  (K0 ^ 33 * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481 := by gcongr
              have h1 : (2 * (x : ℝ)) ^ 480 * K0 ^ 480 < (K0 ^ 23) ^ 480 * K0 ^ 480 := by gcongr
              calc (2 * (x : ℝ)) ^ 480 * K0 ^ 480 * ((x : ℝ) * (q₁ : ℝ) * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481
                  ≤ (2 * (x : ℝ)) ^ 480 * K0 ^ 480 * (K0 ^ 33 * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481 := by gcongr
                _ < (K0 ^ 23) ^ 480 * K0 ^ 480 * (K0 ^ 33 * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481 := by gcongr
          _ = (K0 ^ 27393 * (r : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 481) * (r : ℝ) ^ 480 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
      exact lt_of_mul_lt_mul_right (by linarith) (by positivity)
    -- Raise hcore to 4th power and eliminate r^4 < Q * q1^f1:
    -- Q^957 < K^109572 * (q1^f1)^967
    have hQ_vs_Y : (Q : ℝ) ^ 957 < K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967 := by
      have h1 : (Q : ℝ) ^ 957 * ((Q : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1920) <
          (K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967) * ((Q : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1920) := by
        calc (Q : ℝ) ^ 957 * ((Q : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1920)
            = (((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480) ^ 4 := by rw [mul_pow, mul_pow]; ring
          _ < (K0 ^ 27393 * (r : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 481) ^ 4 :=
              pow_lt_pow_left₀ hcore (by positivity) (by decide)
          _ = K0 ^ 109572 * ((r : ℝ) ^ 4) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1924 := by ring
          _ < K0 ^ 109572 * ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1924 := by gcongr
          _ = (K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967) * ((Q : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1920) := by
              rw [mul_pow]; ring
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    rcases hBranch with hY_small | hY5_bound
    · have hYf_lt : (q₁ : ℝ) ^ f₁ < K0 ^ 23 := by
        have h6 : (6 : ℝ) < K0 := by linarith
        calc (q₁ : ℝ) ^ f₁ < (6 : ℝ) * (x : ℝ) := by exact_mod_cast hY_small
          _ < K0 * K0 ^ 22 := by gcongr
          _ = K0 ^ 23 := by ring
      have hQ_red : (Q : ℝ) ^ 957 < K0 ^ 131813 := by
        calc (Q : ℝ) ^ 957 < K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967 := hQ_vs_Y
          _ < K0 ^ 109572 * (K0 ^ 23) ^ 967 := by gcongr
          _ = K0 ^ 131813 := by ring
      have hQ_lt : (Q : ℝ) < K0 ^ 138 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
      calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
        _ < K0 * K0 ^ 138 * K0 ^ 11 := by
            have : (q₀ : ℝ) < K0 ^ 138 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
            gcongr
        _ = K0 ^ 150 := by ring
        _ ≤ K0 ^ 317 := pow_le_pow_right₀ hK1 (by decide)
    · -- Branch (b): (q1^f1)^5 < 2592 * x * Q^3 < K^26 * Q^3!
      have hY5_lt : ((q₁ : ℝ) ^ f₁) ^ 5 < K0 ^ 26 * (Q : ℝ) ^ 3 := by
        have hnat : (q₁ ^ f₁) ^ 5 < 2592 * x * Q ^ 3 := by
          have h1 : (q₁ ^ f₁) ^ 2 * (q₁ ^ f₁) ^ 3 < (2592 * x * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 3) * (q₁ ^ f₁) ^ 3 :=
            Nat.mul_lt_mul_of_pos_right (by simpa using hY5_bound) (pow_pos (pow_pos hq₁_p.pos f₁) 3)
          have h2 : q₁ ^ (2 * e₁ + 1 - f₁) * q₁ ^ f₁ = Q := by
            dsimp only [Q]; rw [← pow_add, show 2 * e₁ + 1 - f₁ + f₁ = 2 * e₁ + 1 by omega]
          calc (q₁ ^ f₁) ^ 5 = (q₁ ^ f₁) ^ 2 * (q₁ ^ f₁) ^ 3 := by ring
            _ < (2592 * x * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 3) * (q₁ ^ f₁) ^ 3 := h1
            _ = 2592 * x * (q₁ ^ (2 * e₁ + 1 - f₁) * q₁ ^ f₁) ^ 3 := by rw [mul_pow]; ring
            _ = 2592 * x * Q ^ 3 := by rw [h2]
        have h2592 : (2592 : ℝ) < K0 ^ 4 := by
          have : (10 : ℝ) ^ 4 < K0 ^ 4 := pow_lt_pow_left₀ hK10 (by norm_num) (by decide)
          linarith
        calc ((q₁ : ℝ) ^ f₁) ^ 5 < (2592 : ℝ) * (x : ℝ) * (Q : ℝ) ^ 3 := by exact_mod_cast hnat
          _ < K0 ^ 4 * K0 ^ 22 * (Q : ℝ) ^ 3 := by gcongr
          _ = K0 ^ 26 * (Q : ℝ) ^ 3 := by ring
      -- Raise hQ_vs_Y to 5th power: Q^4785 < K^547860 * ((q1^f1)^5)^967 < K^573002 * Q^2901 => Q^1884 < K^573002
      have hQ_red : (Q : ℝ) ^ 1884 < K0 ^ 573002 := by
        have h1 : (Q : ℝ) ^ 1884 * (Q : ℝ) ^ 2901 < K0 ^ 573002 * (Q : ℝ) ^ 2901 := by
          calc (Q : ℝ) ^ 1884 * (Q : ℝ) ^ 2901 = ((Q : ℝ) ^ 957) ^ 5 := by ring
            _ < (K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967) ^ 5 :=
                pow_lt_pow_left₀ hQ_vs_Y (by positivity) (by decide)
            _ = K0 ^ 547860 * (((q₁ : ℝ) ^ f₁) ^ 5) ^ 967 := by ring
            _ < K0 ^ 547860 * (K0 ^ 26 * (Q : ℝ) ^ 3) ^ 967 := by gcongr
            _ = K0 ^ 573002 * (Q : ℝ) ^ 2901 := by rw [mul_pow]; ring
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      have hQ_lt : (Q : ℝ) < K0 ^ 305 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
      calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
        _ < K0 * K0 ^ 305 * K0 ^ 11 := by
            have : (q₀ : ℝ) < K0 ^ 305 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
            gcongr
        _ = K0 ^ 317 := by ring

private theorem b5_er_ge_three_n480_b5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ r e₁ er d₂ f₁ f₂ : ℕ}
    (hq₁_p : q₁.Prime) (hq₁_ge5 : 5 ≤ q₁) (hr_p : r.Prime) (hr_ge5 : 5 ≤ r) (hr_ne_q1 : r ≠ q₁)
    (hr_ne3 : r ≠ 3) (he₁ : 1 ≤ e₁) (her3 : 3 ≤ er)
    (hσq1 : σ 1 (q₁ ^ (2 * e₁)) = q₀ * 3 ^ d₂)
    (hσr : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ f₁ * 3 ^ f₂)
    (hσr_lt_q02 : σ 1 (r ^ (2 * er)) < q₀ ^ 2)
    (hq₁_lt : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (h3d₂_lt : ((3 ^ d₂ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (h3f₂_lt : ((3 ^ f₂ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11) :
    ((3 * q₀ * q₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 256 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  set x := (q₁ - 1) * 3 ^ d₂
  set Q := q₁ ^ (2 * e₁ + 1)
  have hx_ge4 : 4 ≤ x := by
    have : 1 ≤ 3 ^ d₂ := Nat.one_le_pow _ _ (by decide)
    have : 4 ≤ q₁ - 1 := by omega
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ (q₁ - 1) * 3 ^ d₂ := Nat.mul_le_mul ‹_› ‹_›
  have hx_lt : (x : ℝ) < K0 ^ 22 := by
    have hnat : x < q₁ * 3 ^ d₂ := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    calc (x : ℝ) < (q₁ : ℝ) * ((3 ^ d₂ : ℕ) : ℝ) := by exact_mod_cast hnat
      _ < K0 ^ 11 * K0 ^ 11 := by gcongr
      _ = K0 ^ 22 := by ring
  have hxq0 : x * q₀ + 1 = Q := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσq1] at h; dsimp only [x, Q]; linarith
  have hq0_lt_Q : q₀ < Q := by nlinarith
  have hgeom_r : 1 + (r - 1) * q₀ * q₁ ^ f₁ * 3 ^ f₂ = r ^ (2 * er + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er)
    rw [hσr] at h; linarith
  have hqf1_lt_Q : q₁ ^ f₁ < Q := by
    have h1 : q₀ * q₁ ^ f₁ < q₀ ^ 2 := by
      calc q₀ * q₁ ^ f₁ ≤ q₀ * q₁ ^ f₁ * 3 ^ f₂ := Nat.le_mul_of_pos_right _ (by positivity)
        _ = σ 1 (r ^ (2 * er)) := hσr.symm
        _ < q₀ ^ 2 := hσr_lt_q02
    have hq0_pos : 0 < q₀ := by
      have := sigma_pp_pos_b5 hq₁_p (2 * e₁); rw [hσq1] at this; exact Nat.pos_of_mul_pos_right this
    have h2 : q₁ ^ f₁ < q₀ := Nat.lt_of_mul_lt_mul_left (by simpa [sq] using h1)
    omega
  have hr3_lt_Q : r ^ 3 < Q := by
    have h1 : (r ^ 3) ^ 2 < q₀ ^ 2 := by
      have h2 : r ^ 6 ≤ r ^ (2 * er) := Nat.pow_le_pow_right hr_p.pos (by omega)
      have h3 := prime_pow_lt_sigma_b5 hr_p (show 1 ≤ 2 * er by omega)
      have : (r ^ 3) ^ 2 = r ^ 6 := by ring
      omega
    have hr3_lt_q0 : r ^ 3 < q₀ := by nlinarith
    omega
  -- Goormaghtigh elimination: A_g - B_g = (r - 1) * 3^f2 * q1^f1 - x != 0
  set A_g := (r - 1) * 3 ^ f₂ * q₁ ^ (2 * e₁ + 1 + f₁)
  set B_g := x * r ^ (2 * er + 1)
  have hne_W : (r - 1) * 3 ^ f₂ * q₁ ^ f₁ ≠ x := by
    intro heq
    have h1 : r ^ (2 * er + 1) = Q := by
      have h2 : (r - 1) * 3 ^ f₂ * q₁ ^ f₁ * q₀ = x * q₀ := congrArg (· * q₀) heq
      omega
    have hr_dvd_Q : r ∣ q₁ ^ (2 * e₁ + 1) := by rw [← h1]; exact dvd_pow_self r (by omega)
    exact hr_ne_q1 ((hq₁_p.eq_one_or_self_of_dvd r (hr_p.dvd_of_dvd_pow hr_dvd_Q)).resolve_left hr_p.ne_one)
  -- Uniform GCD bound: gcd(A_g, B_g) <= x
  have hG_le : Nat.gcd A_g B_g ≤ x := by
    set G := Nat.gcd A_g B_g
    have hGA : G ∣ A_g := Nat.gcd_dvd_left A_g B_g
    have hGB : G ∣ B_g := Nat.gcd_dvd_right A_g B_g
    have hcop_rA : Nat.Coprime r A_g := by
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.mul_right
        · exact hr_p.coprime_iff_not_dvd.mpr fun hd ↦ absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        · exact Nat.Coprime.pow_right _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
            hr_ne3 ((Nat.prime_three.eq_one_or_self_of_dvd r hd).resolve_left hr_p.ne_one))
      · exact Nat.Coprime.pow_right _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
          hr_ne_q1 ((hq₁_p.eq_one_or_self_of_dvd r hd).resolve_left hr_p.ne_one))
    have hcop_rG : Nat.Coprime (r ^ (2 * er + 1)) G :=
      Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right hGA hcop_rA)
    exact Nat.le_of_dvd (by omega) (hcop_rG.symm.dvd_of_dvd_mul_right hGB)
  -- Uniform ABC bound in BOTH orientations!
  have hABC_both : (A_g : ℝ) ^ 480 < (x : ℝ) ^ 480 * K0 ^ 480 *
      (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := by
    have hdiff : (A_g : ℤ) - (B_g : ℤ) = ((r - 1) * 3 ^ f₂ * q₁ ^ f₁ : ℕ) - (x : ℕ) := by
      have hqpow : q₁ ^ (2 * e₁ + 1 + f₁) = Q * q₁ ^ f₁ := pow_add q₁ _ _
      dsimp only [A_g, B_g]; rw [hqpow]
      push_cast; zify at hxq0 hgeom_r; nlinarith
    have hrad_uni : ∀ W : ℕ, 0 < W → W ≤ x * r * 3 ^ f₂ * q₁ ^ f₁ →
        radical (A_g * B_g * W) ≤ 3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ := by
      intro W hW_pos hW_le
      have h1 : radical (A_g * B_g * W) ≤ 3 * x * q₁ * r * (r - 1) * W := by
        apply radical_le_of_prime_dvd_b5 (by positivity)
        intro w hw hd
        rcases hw.dvd_mul.mp hd with h12 | hW
        · rcases hw.dvd_mul.mp h12 with hA | hB
          · rcases hw.dvd_mul.mp hA with hA1 | hq
            · rcases hw.dvd_mul.mp hA1 with hr1 | h3f
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr1 _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hw.dvd_of_dvd_pow h3f) _) _) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hq) _) _) _) _
          · rcases hw.dvd_mul.mp hB with hxw | hrw
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxw 3) _) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hrw) _) _) _
        · exact dvd_mul_of_dvd_right hW _
      calc radical (A_g * B_g * W) ≤ 3 * x * q₁ * r * (r - 1) * W := h1
        _ ≤ 3 * x * q₁ * r * r * (x * r * 3 ^ f₂ * q₁ ^ f₁) := by
            have : r - 1 ≤ r := Nat.sub_le r 1
            nlinarith [Nat.mul_pos (Nat.mul_pos (by omega : 0 < x) hq₁_p.pos) hr_p.pos]
        _ = 3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ := by ring
    rcases lt_or_gt_of_ne hne_W with hlt | hgt
    · -- B_g = A_g + W where W = x - (r-1)*3^f2*q1^f1
      set W := x - (r - 1) * 3 ^ f₂ * q₁ ^ f₁
      have hW_pos : 0 < W := by omega
      have hEq : A_g + W = B_g := by zify [show (r - 1) * 3 ^ f₂ * q₁ ^ f₁ ≤ x by omega] at hdiff ⊢; linarith
      have hW_le : W ≤ x * r * 3 ^ f₂ * q₁ ^ f₁ := by
        calc W ≤ x := Nat.sub_le _ _
          _ ≤ x * (r * 3 ^ f₂ * q₁ ^ f₁) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = x * r * 3 ^ f₂ * q₁ ^ f₁ := by ring
      have hrad : radical (A_g * W * B_g) ≤ 3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ := by
        rw [show A_g * W * B_g = A_g * B_g * W by ring]; exact hrad_uni W hW_pos hW_le
      have habc := abc_480_gcd_b5 K hABC (by positivity) hW_pos hEq hrad
      have hG_eq : Nat.gcd A_g W = Nat.gcd A_g B_g := by rw [← hEq, Nat.gcd_add_self_left]
      rw [hG_eq] at habc
      have hA_le_B : (A_g : ℝ) ≤ (B_g : ℝ) := by exact_mod_cast (show A_g ≤ B_g by omega)
      have hGr : (Nat.gcd A_g B_g : ℝ) ≤ (x : ℝ) := by exact_mod_cast hG_le
      calc (A_g : ℝ) ^ 480 ≤ (B_g : ℝ) ^ 480 := pow_le_pow_left₀ (by positivity) hA_le_B 480
        _ < (Nat.gcd A_g B_g : ℝ) ^ 480 * K0 ^ 480 * (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := habc
        _ ≤ (x : ℝ) ^ 480 * K0 ^ 480 * (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := by gcongr
    · -- A_g = B_g + W where W = (r-1)*3^f2*q1^f1 - x
      set W := (r - 1) * 3 ^ f₂ * q₁ ^ f₁ - x
      have hW_pos : 0 < W := by omega
      have hEq : B_g + W = A_g := by zify [show x ≤ (r - 1) * 3 ^ f₂ * q₁ ^ f₁ by omega] at hdiff ⊢; linarith
      have hW_le : W ≤ x * r * 3 ^ f₂ * q₁ ^ f₁ := by
        calc W ≤ (r - 1) * 3 ^ f₂ * q₁ ^ f₁ := Nat.sub_le _ _
          _ ≤ r * 3 ^ f₂ * q₁ ^ f₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le r 1))
          _ ≤ x * (r * 3 ^ f₂ * q₁ ^ f₁) := Nat.le_mul_of_pos_left _ (by omega)
          _ = x * r * 3 ^ f₂ * q₁ ^ f₁ := by ring
      have hrad : radical (B_g * W * A_g) ≤ 3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ := by
        rw [show B_g * W * A_g = A_g * B_g * W by ring]; exact hrad_uni W hW_pos hW_le
      have habc := abc_480_gcd_b5 K hABC (by positivity) hW_pos hEq hrad
      have hG_eq : Nat.gcd B_g W = Nat.gcd A_g B_g := by rw [← hEq, Nat.gcd_add_self_left, Nat.gcd_comm]
      rw [hG_eq] at habc
      have hGr : (Nat.gcd A_g B_g : ℝ) ≤ (x : ℝ) := by exact_mod_cast hG_le
      calc (A_g : ℝ) ^ 480
          < (Nat.gcd A_g B_g : ℝ) ^ 480 * K0 ^ 480 * (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := habc
        _ ≤ (x : ℝ) ^ 480 * K0 ^ 480 * (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := by gcongr
  -- Now cancel (r * 3^f2 * q1^f1)^480 and cube!
  have hA_ge : (r : ℝ) * ((3 ^ f₂ : ℕ) : ℝ) * (q₁ : ℝ) ^ f₁ * (Q : ℝ) ≤ 2 * (A_g : ℝ) := by
    have hnat : r * 3 ^ f₂ * q₁ ^ f₁ * Q ≤ 2 * A_g := by
      dsimp only [A_g]; rw [pow_add]
      have : r ≤ 2 * (r - 1) := by omega
      calc r * 3 ^ f₂ * q₁ ^ f₁ * Q = r * (3 ^ f₂ * (Q * q₁ ^ f₁)) := by ring
        _ ≤ 2 * (r - 1) * (3 ^ f₂ * (Q * q₁ ^ f₁)) := Nat.mul_le_mul_right _ this
        _ = 2 * ((r - 1) * 3 ^ f₂ * (Q * q₁ ^ f₁)) := by ring
    exact_mod_cast hnat
  have h3K : (3 : ℝ) < K0 := by linarith
  have h2x_lt : (2 : ℝ) * (x : ℝ) < K0 ^ 23 := by
    calc (2 : ℝ) * (x : ℝ) < K0 * K0 ^ 22 := by gcongr; linarith
      _ = K0 ^ 23 := by ring
  have h3x2q1_lt : (3 : ℝ) * (x : ℝ) ^ 2 * (q₁ : ℝ) < K0 ^ 56 := by
    calc (3 : ℝ) * (x : ℝ) ^ 2 * (q₁ : ℝ) < K0 * (K0 ^ 22) ^ 2 * K0 ^ 11 := by gcongr
      _ = K0 ^ 56 := by ring
  have hQ_step : (Q : ℝ) ^ 480 < K0 ^ 38467 * (r : ℝ) ^ 963 * (Q : ℝ) := by
    set S := (r : ℝ) * ((3 ^ f₂ : ℕ) : ℝ) * (q₁ : ℝ) ^ f₁
    have hS_pos : 0 < S := by positivity
    have h1 : (Q : ℝ) ^ 480 * S ^ 480 < (K0 ^ 38467 * (r : ℝ) ^ 963 * (Q : ℝ)) * S ^ 480 := by
      calc (Q : ℝ) ^ 480 * S ^ 480 = (S * (Q : ℝ)) ^ 480 := by rw [mul_pow]; ring
        _ ≤ (2 * (A_g : ℝ)) ^ 480 := pow_le_pow_left₀ (by positivity) hA_ge 480
        _ = 2 ^ 480 * (A_g : ℝ) ^ 480 := mul_pow _ _ _
        _ < 2 ^ 480 * ((x : ℝ) ^ 480 * K0 ^ 480 * (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481) :=
            mul_lt_mul_of_pos_left hABC_both (by positivity)
        _ = (2 * (x : ℝ)) ^ 480 * K0 ^ 480 * ((3 : ℝ) * (x : ℝ) ^ 2 * (q₁ : ℝ)) ^ 481 *
            ((3 ^ f₂ : ℕ) : ℝ) * (q₁ : ℝ) ^ f₁ * (r : ℝ) ^ 963 * S ^ 480 := by
            push_cast; dsimp only [S]
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
        _ < (K0 ^ 23) ^ 480 * K0 ^ 480 * (K0 ^ 56) ^ 481 * K0 ^ 11 * (Q : ℝ) * (r : ℝ) ^ 963 * S ^ 480 := by
            have hqf1r : (q₁ : ℝ) ^ f₁ < (Q : ℝ) := by exact_mod_cast hqf1_lt_Q
            have h1' : (2 * (x : ℝ)) ^ 480 < (K0 ^ 23) ^ 480 := pow_lt_pow_left₀ h2x_lt (by positivity) (by decide)
            have h2' : ((3 : ℝ) * (x : ℝ) ^ 2 * (q₁ : ℝ)) ^ 481 ≤ (K0 ^ 56) ^ 481 :=
              pow_le_pow_left₀ (by positivity) h3x2q1_lt.le 481
            have h3' : ((3 ^ f₂ : ℕ) : ℝ) ≤ K0 ^ 11 := h3f₂_lt.le
            have h4' : (q₁ : ℝ) ^ f₁ ≤ (Q : ℝ) := hqf1r.le
            gcongr
        _ = (K0 ^ 38467 * (r : ℝ) ^ 963 * (Q : ℝ)) * S ^ 480 := by ring
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  -- Cube hQ_step and plug r^3 < Q: Q^1440 < K^115401 * Q^963 * Q^3 = K^115401 * Q^966 => Q^474 < K^115401
  have hQ_red : (Q : ℝ) ^ 474 < K0 ^ 115401 := by
    have hr3r : (r : ℝ) ^ 3 < (Q : ℝ) := by exact_mod_cast hr3_lt_Q
    have h1 : (Q : ℝ) ^ 474 * (Q : ℝ) ^ 966 < K0 ^ 115401 * (Q : ℝ) ^ 966 := by
      calc (Q : ℝ) ^ 474 * (Q : ℝ) ^ 966 = ((Q : ℝ) ^ 480) ^ 3 := by ring
        _ < (K0 ^ 38467 * (r : ℝ) ^ 963 * (Q : ℝ)) ^ 3 := pow_lt_pow_left₀ hQ_step (by positivity) (by decide)
        _ = K0 ^ 115401 * ((r : ℝ) ^ 3) ^ 963 * (Q : ℝ) ^ 3 := by ring
        _ < K0 ^ 115401 * (Q : ℝ) ^ 963 * (Q : ℝ) ^ 3 := by gcongr
        _ = K0 ^ 115401 * (Q : ℝ) ^ 966 := by ring
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hQ_lt : (Q : ℝ) < K0 ^ 244 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
  calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
    _ < K0 * K0 ^ 244 * K0 ^ 11 := by
        have : (q₀ : ℝ) < K0 ^ 244 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
        gcongr
    _ = K0 ^ 256 := by ring

/-- **Théorème Maître B5** : Fermeture `100 %` de la 5e scission résiduelle `B5` (`q₀ % 3 = 1`,
`d.pf = {q₀, q₁, 3}`, `c₀ = 0`, `d₀ = 1`, `f₀ = 1`) sous `EffectiveABC` seul à `N = 480`
(`0 Poly = 0`) : `(radical P.index : ℝ) < K (1 / 480) ^ 317` (marge `428` sous `M₄₈₀^745` !). -/
theorem alpha_one_omega_three_e0_one_b5_complete_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1)
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
    (hq₀_mod3 : q₀ % 3 = 1)
    (hc0 : (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0)
    (hd0 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1)
    (hf0 : (∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀) = 1) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 317 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hrad_eq : radical P.index = 3 * q₀ * q₁ := by
    unfold radical
    rw [hpf, Finset.prod_insert (by simp [hne01, hne03]), Finset.prod_pair hne13]; ring
  rw [hrad_eq]
  -- Extract the unique pure-v prime r with v_{q0}(sigma(r^(2*er))) = 1
  have hr_exists : ∃ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1 := by
    have hne : ∃ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : (∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
          (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀) = 0 :=
        Finset.sum_eq_zero hall
      omega
    obtain ⟨r, hr_mem, hr_ne0⟩ := hne
    have hle : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ ≤ 1 := by
      rw [← hf0]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr_mem
    exact ⟨r, hr_mem, by omega⟩
  obtain ⟨r, hr_pure, hvr⟩ := hr_exists
  -- Step 1: Uniform bounds q1 < K^11 and 3^(2*e2) < K^11!
  have hq1_e2 := b5_q1_and_three_pow_bounds_n480_abc K hABC hodd hperf P hα1 hq₀_m hp_dvd
    hpf hne01 hne03 hne13 hc0 hr_pure hf0 hvr
  have hq₁_lt : (q₁ : ℝ) < K0 ^ 11 := hq1_e2.1
  have h3e₂_lt : ((3 ^ (2 * P.m.factorization 3) : ℕ) : ℝ) < K0 ^ 11 := hq1_e2.2
  -- Extract factorizations of sigma(q1^(2*e1)) and sigma(r^(2*er))
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_b5 P).ne'⟩
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_m) hm_n)
  have hq₁_ge5 : 5 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  set e₁ := P.m.factorization q₁
  have he₁_ge1 : 1 ≤ e₁ :=
    (hq₁_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have hσq1_dvd : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσq1_pos : 0 < σ 1 (q₁ ^ (2 * e₁)) := sigma_pp_pos_b5 hq₁_p (2 * e₁)
  set d₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization 3
  have hσq1 : σ 1 (q₁ ^ (2 * e₁)) = q₀ * 3 ^ d₂ := by
    have hsub : (σ 1 (q₁ ^ (2 * e₁))).primeFactors ⊆ {q₀, q₁, 3} := by
      intro w hw; rw [← hpf]
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hσq1_dvd,
          (index_pos_b5 P).ne'⟩
    have h3 := sigma_eq_three_primes_b5 hne01 hne03 hne13 hσq1_pos hsub
    have hv1 : (σ 1 (q₁ ^ (2 * e₁))).factorization q₁ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_b5 hq₁_p)
    rw [hd0, pow_one, hv1, pow_zero, mul_one] at h3; exact h3
  have hd₂_le : d₂ ≤ 2 * P.m.factorization 3 := by
    have h1 : d₂ ≤ P.index.factorization 3 :=
      (Nat.factorization_le_iff_dvd hσq1_pos.ne' (index_pos_b5 P).ne').mpr hσq1_dvd 3
    have h2 : P.index.factorization 3 ≤ (P.m ^ 2).factorization 3 :=
      (Nat.factorization_le_iff_dvd (index_pos_b5 P).ne' (pow_ne_zero 2 (m_pos_b5 P).ne')).mpr hd_m2 3
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2; omega
  have h3d₂_lt : ((3 ^ d₂ : ℕ) : ℝ) < K0 ^ 11 :=
    lt_of_le_of_lt (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) hd₂_le) h3e₂_lt
  -- Quick kill if e1 = 1!
  by_cases he₁1 : e₁ = 1
  · have hq0_lt : q₀ < 2 * q₁ ^ 2 := by
      have h1 : q₀ ≤ q₀ * 3 ^ d₂ := Nat.le_mul_of_pos_right _ (by positivity)
      have h2 := sigma_prime_pow_lt_two_pow_b5 hq₁_p (e := 2)
      rw [show (2 : ℕ) = 2 * e₁ by omega, hσq1] at h2; omega
    have h3K : (3 : ℝ) < K0 := by linarith
    have h2K : (2 : ℝ) < K0 := by linarith
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * (K0 * (K0 ^ 11) ^ 2) * K0 ^ 11 := by
          have hq0r : (q₀ : ℝ) < K0 * (K0 ^ 11) ^ 2 := by
            calc (q₀ : ℝ) < 2 * (q₁ : ℝ) ^ 2 := by exact_mod_cast hq0_lt
              _ < K0 * (K0 ^ 11) ^ 2 := by gcongr
          gcongr
      _ = K0 ^ 35 := by ring
      _ ≤ K0 ^ 317 := pow_le_pow_right₀ hK1 (by decide)
  -- e1 >= 2! Extract r properties
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
  have hr_not_d : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_odd : Odd r := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
  have hr_ne_q0 : r ≠ q₀ := fun h ↦ hr_not_d (by rw [h, hpf]; simp)
  have hr_ne_q1 : r ≠ q₁ := fun h ↦ hr_not_d (by rw [h, hpf]; simp)
  have hr_ne3 : r ≠ 3 := fun h ↦ hr_not_d (by rw [h, hpf]; simp)
  have hr_ge5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  set er := P.m.factorization r
  have her_ge1 : 1 ≤ er :=
    (hr_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hσr_dvd : σ 1 (r ^ (2 * er)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd hr_m hr_ne_q0
  have hσr_pos : 0 < σ 1 (r ^ (2 * er)) := sigma_pp_pos_b5 hr_p (2 * er)
  set f₁ := (σ 1 (r ^ (2 * er))).factorization q₁
  set f₂ := (σ 1 (r ^ (2 * er))).factorization 3
  have hσr : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
    have hsub : (σ 1 (r ^ (2 * er))).primeFactors ⊆ {q₀, q₁, 3} := by
      intro w hw; rw [← hpf]
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hσr_dvd,
          (index_pos_b5 P).ne'⟩
    have h3 := sigma_eq_three_primes_b5 hne01 hne03 hne13 hσr_pos hsub
    rw [hvr, pow_one] at h3; exact h3
  have hf₂_le : f₂ ≤ 2 * P.m.factorization 3 := by
    have h1 : f₂ ≤ P.index.factorization 3 :=
      (Nat.factorization_le_iff_dvd hσr_pos.ne' (index_pos_b5 P).ne').mpr hσr_dvd 3
    have h2 : P.index.factorization 3 ≤ (P.m ^ 2).factorization 3 :=
      (Nat.factorization_le_iff_dvd (index_pos_b5 P).ne' (pow_ne_zero 2 (m_pos_b5 P).ne')).mpr hd_m2 3
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2; omega
  have h3f₂_lt : ((3 ^ f₂ : ℕ) : ℝ) < K0 ^ 11 :=
    lt_of_le_of_lt (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) hf₂_le) h3e₂_lt
  have htrich_full := b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy hodd hperf P hα1 hq₀_m hp_dvd
    he0 hpf hne01 hne03 hne13 hq₀_mod3 hr_pure hσq1 hσr
  have hg_lt := htrich_full.2.2.1
  have hf₁_le := htrich_full.2.2.2.2.1
  have htrich_raw := htrich_full.2.2.2.2.2
  have hM2_le : ((q₁ - 1) * 3 ^ d₂) ^ 2 * (eulerGeneratorCofactor P q₀ + 1) - (q₁ - 1) * 3 ^ d₂ + 1 ≤
      ((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) - (q₁ - 1) * 3 ^ d₂ + 1 := by
    have : eulerGeneratorCofactor P q₀ + 1 ≤ 3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1 := by omega
    have := Nat.mul_le_mul_left (((q₁ - 1) * 3 ^ d₂) ^ 2) this
    omega
  -- Split on er = 1, er = 2, er >= 3!
  by_cases her1 : er = 1
  · have hσr1 : σ 1 (r ^ 2) = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by rw [show (2 : ℕ) = 2 * er by omega]; exact hσr
    have htr1 : q₁ ^ (2 * e₁ + 1) < 6 * (((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) - (q₁ - 1) * 3 ^ d₂ + 1) ∨
        q₁ ^ f₁ < 6 * ((q₁ - 1) * 3 ^ d₂) ∨
        (q₁ ^ f₁) ^ 2 < 2 * 6 ^ 2 * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 1 := by
      rcases htrich_raw with h1 | h2 | h3
      · exact Or.inl (lt_of_lt_of_le h1 (Nat.mul_le_mul_left 6 hM2_le))
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by rw [her1] at h3; simpa using h3))
    exact lt_of_lt_of_le (b5_er_eq_one_n480_b5 K hABC hq₁_p hq₁_ge5 hne13 hr_p hr_ge5 he₁_ge1 hf₁_le
      hσq1 hσr1 hq₁_lt h3d₂_lt htr1) (pow_le_pow_right₀ hK1 (by decide))
  · by_cases her2 : er = 2
    · have hσr2 : σ 1 (r ^ 4) = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by rw [show (4 : ℕ) = 2 * er by omega]; exact hσr
      have htr2 : q₁ ^ (2 * e₁ + 1) < 6 * (((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) - (q₁ - 1) * 3 ^ d₂ + 1) ∨
          q₁ ^ f₁ < 6 * ((q₁ - 1) * 3 ^ d₂) ∨
          (q₁ ^ f₁) ^ 2 < 2 * 6 ^ 4 * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 3 := by
        rcases htrich_raw with h1 | h2 | h3
        · exact Or.inl (lt_of_lt_of_le h1 (Nat.mul_le_mul_left 6 hM2_le))
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (by rw [her2] at h3; simpa using h3))
      exact b5_er_eq_two_n480_b5 K hABC hq₁_p hq₁_ge5 hr_p hr_ge5 hr_ne_q1 he₁_ge1 hf₁_le
        hσq1 hσr2 hq₁_lt h3d₂_lt htr2
    · have her3 : 3 ≤ er := by omega
      -- Prove sigma(r^(2*er)) < q0^2 directly from r^(2*er) | v^2 and 2*v^2 < q0^2!
      have hσr_lt_q02 : σ 1 (r ^ (2 * er)) < q₀ ^ 2 := by
        have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
        have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
        have hq₀_ge7 : 7 ≤ q₀ := by
          have hodd0 : Odd q₀ := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
          have := hq₀_p.two_le; have := Nat.odd_iff.mp hodd0; omega
        have hpg : eulerGeneratorCofactor P q₀ * P.p = q₀ ^ 2 + q₀ + 1 := by
          have h := hstruct.2.1
          rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
        have hg_ge3 : 3 ≤ eulerGeneratorCofactor P q₀ := htrich_full.2.1
        have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
          have h := P.hsigma_p
          rw [hα1, pow_one, sigma_one_prime_pow P.hp_prime] at h
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
        have h2v2_lt : 2 * P.v ^ 2 < q₀ ^ 2 := by
          have h1 : 3 * (2 * P.v ^ 2) ≤ eulerGeneratorCofactor P q₀ * (P.p + 1) := by
            have hs1 : 1 ≤ P.s := P.hs_pos
            have h2v_le : 2 * P.v ^ 2 ≤ P.p + 1 := by nlinarith
            exact Nat.mul_le_mul hg_ge3 h2v_le
          have h2 : eulerGeneratorCofactor P q₀ * (P.p + 1) = q₀ ^ 2 + q₀ + 1 + eulerGeneratorCofactor P q₀ := by linarith
          have hg_le : eulerGeneratorCofactor P q₀ ≤ q₀ ^ 2 + q₀ + 1 := by
            have := P.hp_prime.pos; nlinarith
          have h3 : 6 * P.v ^ 2 ≤ 2 * (q₀ ^ 2 + q₀ + 1) := by omega
          nlinarith
        have hr_dvd_v : r ^ er ∣ P.v := by
          have hrm : r ^ er ∣ P.m := Nat.ordProj_dvd P.m r
          have hm_eq : P.m = P.s * P.u * P.v := rfl
          have hcop_r_d : Nat.Coprime (r ^ er) P.index :=
            Nat.Coprime.pow_left _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
              hr_not_d (Nat.mem_primeFactors.mpr ⟨hr_p, hd, (index_pos_b5 P).ne'⟩))
          have hcop_r_su : Nat.Coprime (r ^ er) (P.s * P.u) :=
            Nat.Coprime.coprime_dvd_right ⟨P.u, by dsimp only [OddPerfectParams.index]; ring⟩ hcop_r_d
          rw [hm_eq] at hrm
          exact hcop_r_su.dvd_of_dvd_mul_left hrm
        have hr2_le_v2 : r ^ (2 * er) ≤ P.v ^ 2 := by
          have h1 : r ^ (2 * er) ∣ P.v ^ 2 := by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hr_dvd_v 2
          exact Nat.le_of_dvd (pow_pos P.hv_pos 2) h1
        have hlt2 := sigma_prime_pow_lt_two_pow_b5 hr_p (e := 2 * er)
        omega
      exact lt_of_lt_of_le (b5_er_ge_three_n480_b5 K hABC hq₁_p hq₁_ge5 hr_p hr_ge5 hr_ne_q1 hr_ne3
        he₁_ge1 her3 hσq1 hσr hσr_lt_q02 hq₁_lt h3d₂_lt h3f₂_lt) (pow_le_pow_right₀ hK1 (by decide))

#print axioms sigma_prime_pow_ne_three_pow
#print axioms b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy
#print axioms b5_c1_eq_one_extra_pure_v_q1_bound_n480
#print axioms b5_q1_and_three_pow_bounds_n480_abc
#print axioms alpha_one_omega_three_e0_one_b5_complete_n480_abc

end Strategy.Proofs
end
"""

def main():
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=LEAN_CODE,
        text=True,
        capture_output=True,
        cwd="/home/pg/projects/perfect-number",
    )
    dt = time.perf_counter() - t0
    print(f"Exit code: {proc.returncode} ({dt:.2f}s, {len(LEAN_CODE.splitlines())} lines)")
    if proc.stdout:
        print("=== STDOUT ===")
        print(proc.stdout)
    if proc.stderr:
        print("=== STDERR ===")
        print(proc.stderr)
    sys.exit(proc.returncode)

if __name__ == "__main__":
    main()
