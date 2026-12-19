#!/usr/bin/env python3
"""
Sprint 44 (Cycle 70) Track B — Read-Only Lean v4.37.0 Probe A:
  Verifies with `-DwarningAsError=true` (`exit 0`, pure `#print axioms`):
  1. Bloc 0 clean helpers (ZERO exponent-threshold/recursion issues)
  2. Bloc 1 Pure-Nat obstructions:
     - `alpha_one_e0_one_all_g_pure_v_val_sum_le_one` (ALL g >= 1, ALL omega(d) >= 1)
     - `cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat` (incl. NEW `q0 % 3 = 2, c = 1, e1 = 2 => b1 = 0, q0 = Phi_5(q1), q2 = 31`!)
  3. Part B (`q0 % 3 = 1`, `d.pf = {q0, q1, 3}`) — ALL 4 splits B1, B2, B3, B4 closed under EffectiveABC alone at N = 480:
     - `alpha_one_omega_three_e0_one_mod3_eq1_four_splits_n480_abc` (`rad(d) < K(1/480)^107`)
  4. `AssemblyStatusV10` Master Bridge (`ResLockCOmegaGe3G1V10` & `ResLockCOmegaGe3GGt1V10`, ZERO cost on R/B) & Anti-spoof!

READ-ONLY: NEVER modifies any `.lean` file or runs `lake build`.
"""
import subprocess
import sys
import time

LEAN_CODE = r"""module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneDeep
import Strategy.Proofs.LockCEoOneGOneVoletADeep
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.LockCEoTwoComplete
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_t26`) sans évaluation noyau `Nat.pow` (`IMP-04`) -/

private theorem m_pos_t26 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_t26 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem sigma_pp_pos_t26 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem odd_of_dvd_odd_t26 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha | ha
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha) hab))
  · exact ha

private theorem sigma_prime_pow_lt_two_pow_t26 {q e : ℕ} (hq : q.Prime) :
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

private theorem prime_pow_lt_sigma_t26 {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_m_sq_prod_t26 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_t26 P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem factorization_prod_apply_t26 (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ S, f x ≠ 0) (p : ℕ) :
    (∏ x ∈ S, f x).factorization p = ∑ x ∈ S, (f x).factorization p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : (∏ x ∈ s, f x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rw [Nat.factorization_mul hfa hfs, add_apply,
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]

private theorem not_dvd_sigma_self_t26 {q e : ℕ} (hq : q.Prime) : ¬ q ∣ σ 1 (q ^ e) := by
  intro hdvd
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq_pow : q ∣ q ^ (e + 1) := dvd_pow_self q (Nat.succ_ne_zero e)
  have hq_mul : q ∣ (q - 1) * σ 1 (q ^ e) := dvd_mul_of_dvd_right hdvd (q - 1)
  have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp (hgeom.symm ▸ hq_pow)
  exact hq.not_dvd_one hq_one

private theorem radical_dvd_of_prime_dvd_t26 {a M : ℕ} (hM : 0 < M)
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

private theorem ten_lt_K_480_t26 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (10 : ℝ) < K (1 / (480 : ℝ)) :=
  (abc_witness_seven_and_ten_lt_K K hABC).2 480 (by decide)

private theorem abc_nat_pow_t26 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (N : ℕ) (hN : 1 ≤ N) {a b c R : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
  have hspec := (hABC (1 / (N : ℝ)) hε).2 a b c ha hb habc hcop
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε).1
  have hrad_pos : 0 < radical (a * b * c) :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hrad_R : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (Nat.cast_pos.mpr hrad_pos) hrad_R
  have hbase : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le hspec
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_R (by positivity)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ hbase (Nat.cast_nonneg c) (by omega : N ≠ 0)
  rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ (1 + 1 / (N : ℝ))) N,
    ← Real.rpow_mul hR_pos.le] at hpow
  have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    field_simp; push_cast; ring
  rw [hexp, Real.rpow_natCast] at hpow
  exact hpow

private theorem abc_nat_pow_gcd_t26 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (N : ℕ) (hN : 1 ≤ N) {a b c R : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hrad : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ N < (Nat.gcd a b : ℝ) ^ N * K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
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
    have hdvd : a' * b' * c' ∣ a * b * c := by
      refine ⟨g ^ 3, ?_⟩
      calc a * b * c = (g * a') * (g * b') * (g * c') := by rw [ha_eq, hb_eq, hc_eq]
        _ = a' * b' * c' * g ^ 3 := by ring
    have hr1 : radical (a' * b' * c') ∣ radical (a * b * c) := by
      unfold radical
      refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hr, dvd_trans (Nat.dvd_of_mem_primeFactors hr) hdvd,
          (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'⟩
    have hr_pos : 0 < radical (a * b * c) :=
      Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
    exact le_trans (Nat.le_of_dvd hr_pos hr1) hrad
  have h1 := abc_nat_pow_t26 K hABC N hN ha'_pos hb'_pos habc' hcop' hrad'
  have hg_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  calc (c : ℝ) ^ N = ((g : ℝ) * (c' : ℝ)) ^ N := by rw [← hc_eq]; push_cast; rfl
    _ = (g : ℝ) ^ N * (c' : ℝ) ^ N := mul_pow _ _ _
    _ < (g : ℝ) ^ N * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
        mul_lt_mul_of_pos_left h1 (pow_pos hg_r N)
    _ = (g : ℝ) ^ N * K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by ring


private theorem abc_480_t26 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ 480 < K (1 / (480 : ℝ)) ^ 480 * (R : ℝ) ^ 481 := by
  simpa only [Nat.cast_ofNat] using abc_480_t26 K hABC ha hb habc hcop hrad

private theorem abc_480_gcd_t26 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hrad : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ 480 < (Nat.gcd a b : ℝ) ^ 480 * K (1 / (480 : ℝ)) ^ 480 * (R : ℝ) ^ 481 := by
  simpa only [Nat.cast_ofNat] using abc_480_gcd_t26 K hABC ha hb habc hrad

private theorem lt_pow_of_pow_lt_pow_t26 {x K : ℝ} {d A B : ℕ}
    (_hx : 0 ≤ x) (hK : 1 ≤ K) (_hd : 0 < d)
    (hlt : x ^ d < K ^ A) (hAB : A ≤ B * d) : x < K ^ B := by
  have h1 : x ^ d < (K ^ B) ^ d := by
    calc x ^ d < K ^ A := hlt
      _ ≤ K ^ (B * d) := pow_le_pow_right₀ hK hAB
      _ = (K ^ B) ^ d := by rw [pow_mul]
  exact lt_of_pow_lt_pow_left₀ d (pow_nonneg (by linarith) B) h1

private theorem sigma_prime_pow_dvd_index_of_ne_q0_t26 {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  have hprod := sigma_m_sq_prod_t26 P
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

private theorem sigma_prime_pow_eq_three_primes_t26 {q₀ q₁ q₂ x : ℕ}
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

private theorem pow_add_eq_t26 {x : ℝ} {a b c : ℕ} (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by
  rw [← pow_add, h]

private theorem pow_mul_eq_t26 {x : ℝ} {a b c : ℕ} (h : a * b = c) :
    (x ^ a) ^ b = x ^ c := by
  rw [← pow_mul, h]

/-! ### Bloc 1 — Obstructions `100 % ℕ` (TOUT `g ≥ 1`, TOUT `ω(d) ≥ 1`, et déduction `b₁ = 0 ∧ q₂ = 31`) -/

/-- **[Bloc 1 — Thm 1 (`100 % ℕ`, TOUT `g ≥ 1`, TOUT `ω(d) ≥ 1`)]** -/
theorem alpha_one_e0_one_all_g_pure_v_val_sum_le_one
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1) :
    6 * P.v ^ 2 ≤ q₀ ^ 2 + q₀ + 4 ∧
    2 * P.v ^ 2 < q₀ ^ 2 ∧
    (∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      ¬ (q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))) ∧
      σ 1 (r ^ (2 * P.m.factorization r)) < q₀ ^ 2) ∧
    (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1 ∧
    (q₀ = 3 → eulerGeneratorCofactor P q₀ = 1) := by
  set g := eulerGeneratorCofactor P q₀
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_t26 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1
    rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have h2gsv : 2 * g * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 1 + g := hT17.2.2.2.1
  have hq3_imp : q₀ = 3 → g = 1 := by
    intro h3
    rw [h3] at hpg
    have hp_ge5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have hle : g * 5 ≤ 13 := by nlinarith
    have hg_odd : Odd g := odd_of_dvd_odd_t26 (by decide : Odd 13) ⟨P.p, hpg.symm⟩
    have := Nat.odd_iff.mp hg_odd; omega
  have h6v2 : 6 * P.v ^ 2 ≤ q₀ ^ 2 + q₀ + 4 := by
    rcases (by omega : g = 1 ∨ 2 ≤ g) with hg1 | hg2
    · have hT1 := alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀_m hp_dvd he0 hg1
      have hs3 : 3 ≤ P.s := hT1.2.1
      have h1 : 6 * P.v ^ 2 ≤ 2 * g * P.s * P.v ^ 2 := by rw [hg1]; nlinarith
      omega
    · have hg_odd : Odd g := by
        have hodd_phi : Odd (q₀ ^ 2 + q₀ + 1) := by
          obtain ⟨k, rfl⟩ := hq₀_odd; exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
        exact odd_of_dvd_odd_t26 hodd_phi ⟨P.p, hpg.symm⟩
      have hg3 : 3 ≤ g := by have := Nat.odd_iff.mp hg_odd; omega
      have h2sv : 2 * P.s * P.v ^ 2 = P.p + 1 :=
        Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
      have h3p : 3 * P.p ≤ q₀ ^ 2 + q₀ + 1 := by nlinarith
      have hs1 : 1 ≤ P.s := P.hs_pos
      have h2v : 2 * P.v ^ 2 ≤ P.p + 1 := by nlinarith
      omega
  have h2v2_lt : 2 * P.v ^ 2 < q₀ ^ 2 := by nlinarith
  have hpure_pow_dvd_v : ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      r ^ P.m.factorization r ∣ P.v ∧ r.Prime ∧ Odd r ∧ 3 ≤ r := by
    intro r hr
    have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr).1
    have hr_nd : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr).2
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hr_odd : Odd r := odd_of_dvd_odd_t26 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
    have hr_ge3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hr_ndvd_d : ¬ r ∣ P.index := fun hd ↦ hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p, hd, (index_pos_t26 P).ne'⟩)
    have hr_ndvd_su : ¬ r ∣ P.s * P.u := fun hd ↦
      hr_ndvd_d (dvd_trans hd ⟨P.u, by dsimp only [OddPerfectParams.index]; ring⟩)
    have hcop_r : Nat.Coprime (r ^ P.m.factorization r) (P.s * P.u) :=
      (hr_p.coprime_iff_not_dvd.mpr hr_ndvd_su).pow_left _
    have hpow_dvd_m : r ^ P.m.factorization r ∣ P.s * P.u * P.v := by
      have : P.m = P.s * P.u * P.v := rfl
      rw [← this]; exact Nat.ordProj_dvd P.m r
    exact ⟨hcop_r.dvd_of_dvd_mul_left hpow_dvd_m, hr_p, hr_odd, hr_ge3⟩
  have hno_sq : ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      ¬ (q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))) ∧
      σ 1 (r ^ (2 * P.m.factorization r)) < q₀ ^ 2 := by
    intro r hr
    obtain ⟨hv_dvd, hr_p, _, _⟩ := hpure_pow_dvd_v r hr
    have hr2v2 : r ^ (2 * P.m.factorization r) ≤ P.v ^ 2 := by
      have hle := Nat.le_of_dvd (pow_pos P.hv_pos 2) (pow_dvd_pow_of_dvd hv_dvd 2)
      simpa only [← pow_mul, mul_comm _ 2] using hle
    have hlt_q02 : σ 1 (r ^ (2 * P.m.factorization r)) < q₀ ^ 2 := by
      have h1 := sigma_prime_pow_lt_two_pow_t26 (e := 2 * P.m.factorization r) hr_p
      omega
    exact ⟨fun hd ↦ by have := Nat.le_of_dvd (sigma_pp_pos_t26 hr_p _) hd; omega, hlt_q02⟩
  have hsum_le1 : (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1 := by
    classical
    set T := (P.m.primeFactors \ P.index.primeFactors).filter
      (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    have hT_le1 : T.card ≤ 1 := by
      by_contra hgt
      obtain ⟨r₁, hr₁T, r₂, hr₂T, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      obtain ⟨hr₁, hd₁⟩ := Finset.mem_filter.mp hr₁T
      obtain ⟨hr₂, hd₂⟩ := Finset.mem_filter.mp hr₂T
      obtain ⟨hv₁, hr₁_p, hr₁_odd, hr₁3⟩ := hpure_pow_dvd_v r₁ hr₁
      obtain ⟨hv₂, hr₂_p, hr₂_odd, hr₂3⟩ := hpure_pow_dvd_v r₂ hr₂
      have hcop12 : Nat.Coprime (r₁ ^ P.m.factorization r₁) (r₂ ^ P.m.factorization r₂) :=
        ((Nat.coprime_primes hr₁_p hr₂_p).mpr hne12).pow _ _
      have hprod_v2 : r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂) ≤ P.v ^ 2 := by
        have hle := Nat.le_of_dvd (pow_pos P.hv_pos 2)
          (pow_dvd_pow_of_dvd (hcop12.mul_dvd_of_dvd_of_dvd hv₁ hv₂) 2)
        simpa only [mul_pow, ← pow_mul, mul_comm _ 2] using hle
      have hab₁ : (r₁ - 1) * σ 1 (r₁ ^ (2 * P.m.factorization r₁)) < r₁ * r₁ ^ (2 * P.m.factorization r₁) := by
        have h := one_add_pred_mul_sigma_one_prime_pow hr₁_p (2 * P.m.factorization r₁)
        rw [pow_succ'] at h; omega
      have hab₂ : (r₂ - 1) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) < r₂ * r₂ ^ (2 * P.m.factorization r₂) := by
        have h := one_add_pred_mul_sigma_one_prime_pow hr₂_p (2 * P.m.factorization r₂)
        rw [pow_succ'] at h; omega
      have hmul_ab : (r₁ - 1) * (r₂ - 1) *
          (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) <
          r₁ * r₂ * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) := by
        have h := Nat.mul_lt_mul'' hab₁ hab₂; linarith
      have h8_15 : 8 * (r₁ * r₂) ≤ 15 * ((r₁ - 1) * (r₂ - 1)) := by
        have h5 : (3 ≤ r₁ ∧ 5 ≤ r₂) ∨ (5 ≤ r₁ ∧ 3 ≤ r₂) := by
          have := Nat.odd_iff.mp hr₁_odd; have := Nat.odd_iff.mp hr₂_odd; omega
        rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · zify [(by omega : 1 ≤ r₁), (by omega : 1 ≤ r₂)]; nlinarith
      have hq2_le : q₀ ^ 2 ≤ σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) :=
        Nat.le_of_dvd (Nat.mul_pos (sigma_pp_pos_t26 hr₁_p _) (sigma_pp_pos_t26 hr₂_p _))
          (by rw [sq]; exact mul_dvd_mul hd₁ hd₂)
      have h8_lt : 8 * q₀ ^ 2 < 15 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) := by
        have hmul1 : (r₁ - 1) * (r₂ - 1) * (8 * q₀ ^ 2) <
            (r₁ - 1) * (r₂ - 1) * (15 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂))) := by
          calc (r₁ - 1) * (r₂ - 1) * (8 * q₀ ^ 2)
              ≤ 8 * ((r₁ - 1) * (r₂ - 1) * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) *
                  σ 1 (r₂ ^ (2 * P.m.factorization r₂)))) := by
                have := Nat.mul_le_mul_left (8 * ((r₁ - 1) * (r₂ - 1))) hq2_le; linarith
            _ < 8 * (r₁ * r₂ * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂))) :=
                Nat.mul_lt_mul_of_pos_left hmul_ab (by decide)
            _ = (8 * (r₁ * r₂)) * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) := by ring
            _ ≤ (15 * ((r₁ - 1) * (r₂ - 1))) * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) :=
                Nat.mul_le_mul_right _ h8_15
            _ = _ := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul1
      have h16_lt : 16 * q₀ ^ 2 < 5 * (q₀ ^ 2 + q₀ + 4) := by omega
      nlinarith
    have hsum_eq : (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) =
        ∑ r ∈ T, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnotT ↦ ?_
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hnotT (Finset.mem_filter.mpr ⟨hr, hd⟩))
    rw [hsum_eq]
    calc ∑ r ∈ T, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀
        ≤ ∑ _r ∈ T, 1 := by
          refine Finset.sum_le_sum fun r hrT ↦ ?_
          have hr := (Finset.mem_filter.mp hrT).1
          by_contra hgt
          exact (hno_sq r hr).1 ((hq₀_p.pow_dvd_iff_le_factorization
            (sigma_pp_pos_t26 (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1) _).ne').mpr (by omega))
      _ = T.card := by simp
      _ ≤ 1 := hT_le1
  exact ⟨h6v2, h2v2_lt, hno_sq, hsum_le1, hq3_imp⟩

/-- **[Bloc 1 — Thm 2 (`100 % ℕ`)]** : Obstructions cyclotomiques exactes sur `Φ₃`, `Φ₅`, `Φ₇`, `Φ₉`
ET déduction pure `ℕ` `q₀ % 3 = 2, c = 1, e₁ = 2 → b₁ = 0 ∧ q₀ = Φ₅(q₁) ∧ q₂ = 31` (fermant `q₀ % 12 = 5`). -/
theorem cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat :
    (∀ x : ℕ, ¬ (9 ∣ x ^ 2 + x + 1)) ∧
    (∀ x : ℕ, ¬ (3 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1)) ∧
    (∀ x : ℕ, Odd x → (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 4 = 1) ∧
    (∀ q r : ℕ, q.Prime → q ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 → q = 5 ∨ q % 5 = 1) ∧
    (∀ x : ℕ, ¬ (49 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1)) ∧
    (∀ x : ℕ, x % 9 = 4 →
      (x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 27 = 9) ∧
    (∀ e₂ : ℕ, 1 ≤ e₂ → σ 1 (3 ^ (2 * e₂)) % 9 = 4) ∧
    (∀ q₀ q₁ q₂ e₂ b₁ g : ℕ, q₀.Prime → q₁.Prime → q₂.Prime →
      Odd q₁ → Odd q₂ → 1 ≤ e₂ → q₀ % 3 = 2 →
      q₁ = σ 1 (q₂ ^ (2 * e₂)) → σ 1 (q₁ ^ 4) = q₀ * q₂ ^ b₁ →
      1 < g → g ∣ q₀ ^ 2 + q₀ + 1 → g.primeFactors ⊆ {q₁, q₂} →
      b₁ = 0 ∧ q₀ = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 ∧ q₂ = 31) := by
  have h9 : ∀ x : ℕ, ¬ (9 ∣ x ^ 2 + x + 1) := by
    intro x hd
    have h0 : (x ^ 2 + x + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hm : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + (x % 9) + 1) % 9 := by
      simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [hm] at h0
    have hlt : x % 9 < 9 := Nat.mod_lt x (by decide)
    interval_cases (x % 9) <;> norm_num at h0
  have h3_phi5 : ∀ x : ℕ, ¬ (3 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
    intro x hd
    have h0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hm : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 3 =
        ((x % 3) ^ 4 + (x % 3) ^ 3 + (x % 3) ^ 2 + (x % 3) + 1) % 3 := by
      simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    rw [hm] at h0
    have hlt : x % 3 < 3 := Nat.mod_lt x (by decide)
    interval_cases (x % 3) <;> norm_num at h0
  have hmod4 : ∀ x : ℕ, Odd x → (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 4 = 1 := by
    rintro x ⟨k, rfl⟩
    have : (2 * k + 1) ^ 4 + (2 * k + 1) ^ 3 + (2 * k + 1) ^ 2 + (2 * k + 1) + 1 =
        4 * (4 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1) + 1 := by ring
    rw [this]; omega
  have hmod5 : ∀ q r : ℕ, q.Prime → q ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 → q = 5 ∨ q % 5 = 1 := by
    intro q r hq hd
    have : Fact q.Prime := ⟨hq⟩
    have hzero : ((r ^ 4 + r ^ 3 + r ^ 2 + r + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hd
    by_cases hr1 : (r : ZMod q) = 1
    · left
      have h5z : ((5 : ℕ) : ZMod q) = 0 := by
        push_cast at hzero; rw [hr1] at hzero; norm_num at hzero; exact_mod_cast hzero
      have hq5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp h5z
      exact (Nat.prime_five.eq_one_or_self_of_dvd q hq5).resolve_left hq.ne_one
    · right
      have hpow5 : (r : ZMod q) ^ 5 = 1 := by
        have hfac : ((r : ZMod q) - 1) * ((r : ZMod q) ^ 4 + (r : ZMod q) ^ 3 +
            (r : ZMod q) ^ 2 + (r : ZMod q) + 1) = (r : ZMod q) ^ 5 - 1 := by ring
        have h0 : (r : ZMod q) ^ 5 - 1 = 0 := by
          rw [← hfac]; push_cast at hzero; rw [hzero, mul_zero]
        exact sub_eq_zero.mp h0
      have hr_ne0 : (r : ZMod q) ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at hpow5; exact zero_ne_one hpow5
      set u : (ZMod q)ˣ := Units.mk0 (r : ZMod q) hr_ne0
      have hu5 : u ^ 5 = 1 := by ext; simp [u, hpow5]
      have hu_ne1 : u ≠ 1 := fun h ↦ hr1 (by simpa [u] using congrArg Units.val h)
      have hord5 : orderOf u = 5 := by
        have hd5 : orderOf u ∣ 5 := orderOf_dvd_of_pow_eq_one hu5
        rcases Nat.prime_five.eq_one_or_self_of_dvd _ hd5 with h1 | h5
        · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
        · exact h5
      have hd_card : 5 ∣ Fintype.card (ZMod q)ˣ := hord5 ▸ orderOf_dvd_card
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hd_card
      have hq2 := hq.two_le; obtain ⟨k, hk⟩ := hd_card; omega
  have h49 : ∀ x : ℕ, ¬ (49 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
    intro x hd
    have h0 : (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 49 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hm : (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 49 =
        ((x % 49) ^ 6 + (x % 49) ^ 5 + (x % 49) ^ 4 + (x % 49) ^ 3 + (x % 49) ^ 2 + (x % 49) + 1) % 49 := by
      simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    rw [hm] at h0
    have hlt : x % 49 < 49 := Nat.mod_lt x (by decide)
    interval_cases (x % 49) <;> norm_num at h0
  have h27 : ∀ x : ℕ, x % 9 = 4 →
      (x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 27 = 9 := by
    intro x hx
    have hm : (x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 27 =
        ((x % 27) ^ 8 + (x % 27) ^ 7 + (x % 27) ^ 6 + (x % 27) ^ 5 + (x % 27) ^ 4 +
          (x % 27) ^ 3 + (x % 27) ^ 2 + (x % 27) + 1) % 27 := by
      simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    rw [hm]
    have hcases : x % 27 = 4 ∨ x % 27 = 13 ∨ x % 27 = 22 := by omega
    rcases hcases with h | h | h <;> rw [h] <;> decide
  have hsig3 : ∀ e₂ : ℕ, 1 ≤ e₂ → σ 1 (3 ^ (2 * e₂)) % 9 = 4 := by
    intro e₂ he₂
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
    have h9dvd : 9 ∣ 3 ^ (2 * e₂ + 1) := by
      rw [show 2 * e₂ + 1 = 2 + (2 * e₂ - 1) by omega, pow_add]; exact dvd_mul_right 9 _
    have hmod9 : (1 + 2 * σ 1 (3 ^ (2 * e₂))) % 9 = 0 := by
      rw [show (3 - 1 : ℕ) = 2 by decide] at hgeom
      rw [hgeom]; exact Nat.mod_eq_zero_of_dvd h9dvd
    omega
  have hq2_31 : ∀ q₀ q₁ q₂ e₂ b₁ g : ℕ, q₀.Prime → q₁.Prime → q₂.Prime →
      Odd q₁ → Odd q₂ → 1 ≤ e₂ → q₀ % 3 = 2 →
      q₁ = σ 1 (q₂ ^ (2 * e₂)) → σ 1 (q₁ ^ 4) = q₀ * q₂ ^ b₁ →
      1 < g → g ∣ q₀ ^ 2 + q₀ + 1 → g.primeFactors ⊆ {q₁, q₂} →
      b₁ = 0 ∧ q₀ = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 ∧ q₂ = 31 := by
    intro q₀ q₁ q₂ e₂ b₁ g hq₀ hq₁ hq₂ _hq₁o hq₂o he₂ hq₀_m3 hq₁_eq hσ₁_eq hg1 hg_dvd hg_sub
    have hphi5 : σ 1 (q₁ ^ 4) = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
      rw [sigma_one_prime_pow hq₁]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have hq₁_mod_q₂ : q₁ % q₂ = 1 := by
      rw [hq₁_eq, sigma_one_prime_pow hq₂, Finset.sum_range_succ']
      simp only [pow_zero]
      have hd : q₂ ∣ ∑ x ∈ Finset.range (2 * e₂), q₂ ^ (x + 1) :=
        Finset.dvd_sum fun x _ ↦ by rw [pow_succ]; exact dvd_mul_left q₂ _
      obtain ⟨k, hk⟩ := hd
      rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hq₂.one_lt]
    have hphi5_mod_q₂ : (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % q₂ = 5 % q₂ := by
      have hm : (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % q₂ =
          ((q₁ % q₂) ^ 4 + (q₁ % q₂) ^ 3 + (q₁ % q₂) ^ 2 + (q₁ % q₂) + 1) % q₂ := by
        simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
      rw [hm, hq₁_mod_q₂]; norm_num
    have hb₁_zero : b₁ = 0 := by
      by_contra hb_ne
      have hq₂_dvd_phi5 : q₂ ∣ q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
        rw [← hphi5, hσ₁_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self q₂ hb_ne) _
      have h5_mod : 5 % q₂ = 0 := by
        rw [← hphi5_mod_q₂]; exact Nat.mod_eq_zero_of_dvd hq₂_dvd_phi5
      have hq₂_eq5 : q₂ = 5 :=
        (Nat.prime_five.eq_one_or_self_of_dvd q₂ (Nat.dvd_of_mod_eq_zero h5_mod)).resolve_left hq₂.ne_one
      have hb₁_eq1 : b₁ = 1 := by
        by_contra hb_gt
        have h25 : 25 ∣ q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
          rw [← hphi5, hσ₁_eq, hq₂_eq5]
          exact dvd_mul_of_dvd_right (dvd_trans (by decide : 25 ∣ 5 ^ 2) (Nat.pow_dvd_pow 5 (by omega))) _
        exact not_twentyfive_dvd_phi5 q₁ h25
      have hq₁_m3 : q₁ % 3 = 1 := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂ (2 * e₂)
        rw [← hq₁_eq, hq₂_eq5] at hgeom
        have h5pow : 5 ^ (2 * e₂ + 1) % 3 = 2 := by
          have : 5 ^ (2 * e₂ + 1) = 5 * (25 ^ e₂) := by rw [pow_succ', pow_mul]; norm_num
          rw [this, Nat.mul_mod, Nat.pow_mod]; norm_num
        omega
      have hphi5_m3 : (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % 3 = 2 := by
        have hm : (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % 3 =
            ((q₁ % 3) ^ 4 + (q₁ % 3) ^ 3 + (q₁ % 3) ^ 2 + (q₁ % 3) + 1) % 3 := by
          simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
        rw [hm, hq₁_m3]; decide
      rw [hphi5, hq₂_eq5, hb₁_eq1, pow_one] at hσ₁_eq
      omega
    have hq₀_eq : q₀ = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
      rw [hb₁_zero, pow_zero, mul_one, hphi5] at hσ₁_eq; exact hσ₁_eq.symm
    obtain ⟨r, hr_p, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
    have hr_mem : r ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_p, hr_dvd, by omega⟩
    have hr_sub := hg_sub hr_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_sub
    have hq₁_ge13 : 13 ≤ q₁ := by
      have hq₂_ge3 : 3 ≤ q₂ := by have := hq₂.two_le; have := Nat.odd_iff.mp hq₂o; omega
      have h1 : q₂ ^ 2 + q₂ + 1 ≤ σ 1 (q₂ ^ (2 * e₂)) := by
        rw [sigma_one_prime_pow hq₂]
        have hsub3 : Finset.range 3 ⊆ Finset.range (2 * e₂ + 1) := Finset.range_mono (by omega)
        calc q₂ ^ 2 + q₂ + 1 = ∑ i ∈ Finset.range 3, q₂ ^ i := by
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
          _ ≤ ∑ i ∈ Finset.range (2 * e₂ + 1), q₂ ^ i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ Nat.zero_le _
      rw [hq₁_eq]; nlinarith
    have hq₁_ndvd : ¬ (q₁ ∣ q₀ ^ 2 + q₀ + 1) := by
      intro hd
      have hq₀_m_q₁ : q₀ % q₁ = 1 := by
        rw [hq₀_eq]
        have : q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 = q₁ * (q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) + 1 := by ring
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hq₁.one_lt]
      have h3_m : (q₀ ^ 2 + q₀ + 1) % q₁ = 3 % q₁ := by
        have hm : (q₀ ^ 2 + q₀ + 1) % q₁ = ((q₀ % q₁) ^ 2 + (q₀ % q₁) + 1) % q₁ := by
          simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [hm, hq₀_m_q₁]; norm_num
      have h0 : 3 % q₁ = 0 := by rw [← h3_m]; exact Nat.mod_eq_zero_of_dvd hd
      rw [Nat.mod_eq_of_lt (by omega : 3 < q₁)] at h0; omega
    have hr_eq_q₂ : r = q₂ := by
      rcases hr_sub with rfl | rfl
      · exact False.elim (hq₁_ndvd (dvd_trans hr_dvd hg_dvd))
      · rfl
    have hq₂_dvd_phi3 : q₂ ∣ q₀ ^ 2 + q₀ + 1 := hr_eq_q₂ ▸ dvd_trans hr_dvd hg_dvd
    have h31_m : (q₀ ^ 2 + q₀ + 1) % q₂ = 31 % q₂ := by
      have hq₀_me : q₀ ≡ 5 [MOD q₂] := by change q₀ % q₂ = 5 % q₂; rw [hq₀_eq]; exact hphi5_mod_q₂
      exact ((hq₀_me.pow 2).add hq₀_me).add_right 1
    have hq₂_dvd_31 : q₂ ∣ 31 :=
      Nat.dvd_of_mod_eq_zero (by rw [← h31_m]; exact Nat.mod_eq_zero_of_dvd hq₂_dvd_phi3)
    have h31p : Nat.Prime 31 := by norm_num
    have hq₂_eq31 : q₂ = 31 := (h31p.eq_one_or_self_of_dvd q₂ hq₂_dvd_31).resolve_left hq₂.ne_one
    exact ⟨hb₁_zero, hq₀_eq, hq₂_eq31⟩
  exact ⟨h9, h3_phi5, hmod4, hmod5, h49, h27, hsig3, hq2_31⟩

/-! ### Part B — Fermeture 4/5 des scissions de `q₀ % 3 = 1` (`d.primeFactors = {q₀, q₁, 3}`) à `N = 480` -/

private theorem sigma_prime_pow_eq_three_pow_n480_t26
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ e₁ d₂ : ℕ} (hq₁ : q₁.Prime) (he₁ : 1 ≤ e₁)
    (hσ : σ 1 (q₁ ^ (2 * e₁)) = 3 ^ d₂) :
    2 ≤ e₁ ∧ (q₁ : ℝ) < K (1 / (480 : ℝ)) ∧ ((q₁ ^ (2 * e₁) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 5 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_t26 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁.pos
  have he₁_ge2 : 2 ≤ e₁ := by
    by_contra hlt
    have he1 : e₁ = 1 := by omega
    rw [he1, mul_one, sigma_one_prime_pow hq₁] at hσ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hσ
    have hphi3 : q₁ ^ 2 + q₁ + 1 = 3 ^ d₂ := by linarith
    rcases (by omega : d₂ ≤ 1 ∨ 2 ≤ d₂) with hd1 | hd2
    · have h3le : 3 ^ d₂ ≤ 3 := by interval_cases d₂ <;> decide
      have : 2 ≤ q₁ := hq₁.two_le; nlinarith
    · exact cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat.1 q₁
        (by rw [hphi3]; exact dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 hd2))
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e₁)
  rw [hσ] at hgeom
  have hrad : radical (1 * ((q₁ - 1) * 3 ^ d₂) * q₁ ^ (2 * e₁ + 1)) ≤ 3 * q₁ ^ 2 := by
    have hpos : 0 < 3 * (q₁ - 1) * q₁ :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by have := hq₁.two_le; omega)) hq₁.pos
    have hd : radical (1 * ((q₁ - 1) * 3 ^ d₂) * q₁ ^ (2 * e₁ + 1)) ∣ 3 * (q₁ - 1) * q₁ := by
      refine radical_dvd_of_prime_dvd_t26 hpos fun r hr h ↦ ?_
      rw [one_mul] at h
      rcases hr.dvd_mul.mp h with h1 | h2
      · rcases hr.dvd_mul.mp h1 with hsub | h3p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsub 3) q₁
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h3p) _) q₁
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h2) _
    calc radical (1 * ((q₁ - 1) * 3 ^ d₂) * q₁ ^ (2 * e₁ + 1))
        ≤ 3 * (q₁ - 1) * q₁ := Nat.le_of_dvd hpos hd
      _ ≤ 3 * q₁ * q₁ := Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 3 (Nat.sub_le q₁ 1))
      _ = 3 * q₁ ^ 2 := by ring
  have habc := abc_480_t26 K hABC (by decide)
    (Nat.mul_pos (by have := hq₁.two_le; omega) (pow_pos (by decide : 0 < 3) d₂))
    hgeom (Nat.coprime_one_left _) hrad
  have h3K : (3 : ℝ) ^ 481 < K0 ^ 481 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  have hmain : (q₁ : ℝ) ^ (480 * (2 * e₁ - 1) - 2) < K0 ^ 961 := by
    have hsp : (q₁ : ℝ) ^ (480 * (2 * e₁ + 1)) = (q₁ : ℝ) ^ 962 * (q₁ : ℝ) ^ (480 * (2 * e₁ - 1) - 2) := by
      rw [← pow_add]; congr 1; omega
    have hL : ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480 = (q₁ : ℝ) ^ 962 * (q₁ : ℝ) ^ (480 * (2 * e₁ - 1) - 2) := by
      push_cast; rw [← pow_mul, mul_comm, hsp]
    have hR : K0 ^ 480 * ((3 * q₁ ^ 2 : ℕ) : ℝ) ^ 481 < (q₁ : ℝ) ^ 962 * K0 ^ 961 := by
      push_cast
      rw [mul_pow, pow_mul_eq_t26 (by decide : 2 * 481 = 962)]
      calc K0 ^ 480 * ((3 : ℝ) ^ 481 * (q₁ : ℝ) ^ 962)
          < K0 ^ 480 * (K0 ^ 481 * (q₁ : ℝ) ^ 962) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h3K (pow_pos hq₁_r 962)) (pow_pos (by linarith) 480)
        _ = (q₁ : ℝ) ^ 962 * (K0 ^ 480 * K0 ^ 481) := by ring
        _ = (q₁ : ℝ) ^ 962 * K0 ^ 961 := by rw [pow_add_eq_t26 (by decide : 480 + 481 = 961)]
    exact lt_of_mul_lt_mul_left (lt_trans (hL ▸ habc) hR) (pow_pos hq₁_r 962).le
  have hq₁_lt : (q₁ : ℝ) < K0 := by
    have h1 : (q₁ : ℝ) ^ 1438 < K0 ^ 961 :=
      lt_of_le_of_lt (pow_le_pow_right₀ hq₁_ge1 (by omega)) hmain
    have := lt_pow_of_pow_lt_pow_t26 hq₁_r.le hK1 (by decide : 0 < 1438) h1 (by decide : 961 ≤ 1 * 1438)
    simpa only [pow_one] using this
  have hq₁_2e₁_lt : ((q₁ ^ (2 * e₁) : ℕ) : ℝ) < K0 ^ 5 := by
    have h1 : ((q₁ ^ (2 * e₁) : ℕ) : ℝ) ^ 239 < K0 ^ 961 := by
      calc ((q₁ ^ (2 * e₁) : ℕ) : ℝ) ^ 239 = (q₁ : ℝ) ^ (2 * e₁ * 239) := by push_cast; rw [← pow_mul]
        _ ≤ (q₁ : ℝ) ^ (480 * (2 * e₁ - 1) - 2) := pow_le_pow_right₀ hq₁_ge1 (by omega)
        _ < K0 ^ 961 := hmain
    exact lt_pow_of_pow_lt_pow_t26 (by positivity) hK1 (by decide : 0 < 239) h1 (by decide : 961 ≤ 5 * 239)
  exact ⟨he₁_ge2, hq₁_lt, hq₁_2e₁_lt⟩

/-- **[Part B — Théorème maître (`q₀ % 3 = 1`, `d.pf = {q₀, q₁, 3}`, 4/5 scissions B1–B4)]** :
Sous `EffectiveABC` seul à `N = 480`, si `P.α = 1`, `P.index.primeFactors = {q₀, q₁, 3}`, `e₀ = 1`,
et qu'on n'est PAS dans la scission résiduelle unique `(c₀ = 0, d₀ = 1, Vp = 1)`, alors
`(radical P.index : ℝ) < K (1 / 480) ^ 107`. -/
theorem alpha_one_omega_three_e0_one_mod3_eq1_four_splits_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1)
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
    (hnot_B5 : ¬ ((σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0 ∧
      (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 ∧
      (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 1)) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_t26 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := fun x hx ↦ by
    have hx_p := Nat.prime_of_mem_primeFactors hx
    exact Nat.mem_primeFactors.mpr ⟨hx_p, hx_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hx) hd_m2), (m_pos_t26 P).ne'⟩
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have h3_d : 3 ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_m : q₁ ∈ P.m.primeFactors := hd_sub_m hq₁_d
  have h3_m : 3 ∈ P.m.primeFactors := hd_sub_m h3_d
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_m
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_t26 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_m) hm_n)
  have hq₀_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁_p.pos
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization 3
  have he₁ : 1 ≤ e₁ := (hq₁_p.dvd_iff_one_le_factorization (m_pos_t26 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have he₂ : 1 ≤ e₂ := (Nat.prime_three.dvd_iff_one_le_factorization (m_pos_t26 P).ne').mp (Nat.dvd_of_mem_primeFactors h3_m)
  have hrad_eq : radical P.index = 3 * q₀ * q₁ := by
    unfold radical; rw [hpf, Finset.prod_insert (by simp [hne01, hne03]), Finset.prod_pair hne13]; ring
  have hrad_of : ∀ E₀ E₁ : ℕ, (q₀ : ℝ) < K0 ^ E₀ → (q₁ : ℝ) < K0 ^ E₁ →
      E₀ + E₁ + 1 ≤ 107 → (radical P.index : ℝ) < K0 ^ 107 := by
    intro E₀ E₁ h0 h1 hsum
    rw [hrad_eq]; push_cast
    calc (3 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ)
        < K0 * K0 ^ E₀ * K0 ^ E₁ :=
          mul_lt_mul'' (mul_lt_mul'' (by linarith) h0 (by norm_num) hq₀_r.le) h1
            (mul_nonneg (by norm_num) hq₀_r.le) hq₁_r.le
      _ = K0 ^ (1 + E₀ + E₁) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      _ ≤ K0 ^ 107 := pow_le_pow_right₀ hK1 (by omega)
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_t26 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ3_dvd := sigma_prime_pow_dvd_index_of_ne_q0_t26 P hα1 hq₀_m hp_dvd h3_m hne03.symm
  have hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, q₁, 3} := fun x hx r hr ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, dvd_trans (Nat.dvd_of_mem_primeFactors hr) hx, (index_pos_t26 P).ne'⟩
  set c₀ := (σ 1 (3 ^ (2 * e₂))).factorization q₀
  set c₁ := (σ 1 (3 ^ (2 * e₂))).factorization q₁
  set d₀ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
  set d₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization 3
  set Vp := ∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
    (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀
  have hσ3_eq : σ 1 (3 ^ (2 * e₂)) = q₀ ^ c₀ * q₁ ^ c₁ := by
    have h := sigma_prime_pow_eq_three_primes_t26 hne01 hne03 hne13 (sigma_pp_pos_t26 Nat.prime_three _) (hsub_of _ hσ3_dvd)
    rw [Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_t26 Nat.prime_three), pow_zero, mul_one] at h; exact h
  have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₀ ^ d₀ * 3 ^ d₂ := by
    have h := sigma_prime_pow_eq_three_primes_t26 hne01 hne03 hne13 (sigma_pp_pos_t26 hq₁_p _) (hsub_of _ hσ1_dvd)
    rw [Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_t26 hq₁_p), pow_zero, mul_one] at h; exact h
  have hc₁_le : c₁ ≤ 2 * e₁ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_t26 Nat.prime_three _).ne' (index_pos_t26 P).ne').mpr hσ3_dvd q₁
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_t26 P).ne' (pow_ne_zero 2 (m_pos_t26 P).ne')).mpr hd_m2 q₁
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [c₁, e₁, e₂] at *; omega
  have hd₂_le : d₂ ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_t26 hq₁_p _).ne' (index_pos_t26 P).ne').mpr hσ1_dvd 3
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_t26 P).ne' (pow_ne_zero 2 (m_pos_t26 P).ne')).mpr hd_m2 3
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [d₂, e₁, e₂] at *; omega
  have hT1 := alpha_one_e0_one_all_g_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0
  have hVp_le1 : Vp ≤ 1 := hT1.2.2.2.1
  have hsum_tot : Vp + (c₀ + d₀) = 2 := by
    have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hq₀_ne_p : q₀ ≠ P.p := fun h ↦
      P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ Nat.dvd_of_mem_primeFactors hq₀_m))
    have htot : (∑ r ∈ P.m.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 2 := by
      rw [← factorization_prod_apply_t26 P.m.primeFactors _
          (fun r hr ↦ (sigma_pp_pos_t26 (Nat.prime_of_mem_primeFactors hr) _).ne') q₀,
        ← sigma_m_sq_prod_t26 P, hσ_eq,
        Nat.factorization_mul P.hp_prime.ne_zero (index_pos_t26 P).ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hq₀_ne_p ((Nat.prime_dvd_prime_iff_eq hq₀_p P.hp_prime).mp hd)),
        zero_add, hT17.2.2.1]
    have hsplit : Vp + (∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 2 := by
      dsimp only [Vp]; rw [Finset.sum_sdiff hd_sub_m, htot]
    have hidx : (∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = d₀ + c₀ := by
      rw [hpf, Finset.sum_insert (by simp [hne01, hne03]), Finset.sum_pair hne13,
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_t26 hq₀_p), zero_add]
    omega
  rcases (by omega :
      (c₀ = 2 ∧ d₀ = 0) ∨ (c₀ = 0 ∧ d₀ = 2) ∨ (c₀ = 1 ∧ d₀ = 1) ∨ (c₀ = 1 ∧ d₀ = 0 ∧ Vp = 1)) with
      ⟨hc0, hd0⟩ | ⟨hc0, hd0⟩ | ⟨hc0, hd0⟩ | ⟨hc0, hd0, hVp1⟩
  · -- === SPLIT B1: c₀ = 2, d₀ = 0 ===
    rw [hd0, pow_zero, one_mul] at hσ1_eq
    have hq₁_1 : (q₁ : ℝ) < K0 := (sigma_prime_pow_eq_three_pow_n480_t26 K hABC hq₁_p he₁ hσ1_eq).2.1
    rw [hc0] at hσ3_eq
    have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
    rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
    have hrad3 : radical (1 * (2 * (q₀ ^ 2 * q₁ ^ c₁)) * 3 ^ (2 * e₂ + 1)) ≤ 6 * q₀ * q₁ := by
      have hpos : 0 < 6 * q₀ * q₁ := Nat.mul_pos (Nat.mul_pos (by decide) hq₀_p.pos) hq₁_p.pos
      refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_t26 hpos fun r hr hd ↦ ?_)
      rw [one_mul] at hd
      rcases hr.dvd_mul.mp hd with h1 | h3p
      · rcases hr.dvd_mul.mp h1 with h2 | hqq
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h2 (by decide : 2 ∣ 6)) _) _
        · rcases hr.dvd_mul.mp hqq with hq0p | hq1p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _) _
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _) _
    have habc3 := abc_480_t26 K hABC (by decide)
      (Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hq₀_p.pos 2) (pow_pos hq₁_p.pos c₁)))
      hgeom3 (Nat.coprime_one_left _) hrad3
    have hq₀_2_le : q₀ ^ 2 ≤ 3 ^ (2 * e₂ + 1) := by
      have : 1 ≤ q₁ ^ c₁ := pow_pos hq₁_p.pos c₁; nlinarith
    have h6q1 : (6 : ℝ) * (q₁ : ℝ) < K0 ^ 2 := by
      calc (6 : ℝ) * (q₁ : ℝ) < K0 * K0 := mul_lt_mul'' (by linarith) hq₁_1 (by norm_num) hq₁_r.le
        _ = K0 ^ 2 := by ring
    have h479 : (q₀ : ℝ) ^ 479 < K0 ^ 1442 := by
      have h1 : (q₀ : ℝ) ^ 481 * (q₀ : ℝ) ^ 479 < (q₀ : ℝ) ^ 481 * K0 ^ 1442 := by
        calc (q₀ : ℝ) ^ 481 * (q₀ : ℝ) ^ 479 = ((q₀ ^ 2 : ℕ) : ℝ) ^ 480 := by
              push_cast; rw [pow_add_eq_t26 (by decide : 481 + 479 = 960), pow_mul_eq_t26 (by decide : 2 * 480 = 960)]
          _ ≤ ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq₀_2_le) 480
          _ < K0 ^ 480 * ((6 * q₀ * q₁ : ℕ) : ℝ) ^ 481 := habc3
          _ = K0 ^ 480 * (((6 : ℝ) * (q₁ : ℝ)) ^ 481 * (q₀ : ℝ) ^ 481) := by
              push_cast; rw [show (6 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) = (6 * (q₁ : ℝ)) * (q₀ : ℝ) by ring, mul_pow]
          _ < K0 ^ 480 * ((K0 ^ 2) ^ 481 * (q₀ : ℝ) ^ 481) :=
              mul_lt_mul_of_pos_left
                (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h6q1 (by positivity) (by decide)) (pow_pos hq₀_r 481))
                (pow_pos hK_pos 480)
          _ = (q₀ : ℝ) ^ 481 * K0 ^ 1442 := by
              rw [pow_mul_eq_t26 (by decide : 2 * 481 = 962)]
              calc K0 ^ 480 * (K0 ^ 962 * (q₀ : ℝ) ^ 481) = (q₀ : ℝ) ^ 481 * (K0 ^ 480 * K0 ^ 962) := by ring
                _ = (q₀ : ℝ) ^ 481 * K0 ^ 1442 := by rw [pow_add_eq_t26 (by decide : 480 + 962 = 1442)]
      exact lt_of_mul_lt_mul_left h1 (pow_pos hq₀_r 481).le
    have hq₀_4 : (q₀ : ℝ) < K0 ^ 4 :=
      lt_pow_of_pow_lt_pow_t26 hq₀_r.le hK1 (by decide : 0 < 479) h479 (by decide : 1442 ≤ 4 * 479)
    exact hrad_of 4 1 hq₀_4 (by simpa only [pow_one] using hq₁_1) (by decide)
  · -- === SPLIT B2: c₀ = 0, d₀ = 2 ===
    rw [hc0, pow_zero, one_mul] at hσ3_eq
    rw [hd0] at hσ1_eq
    have hc₁_ge1 : 1 ≤ c₁ := by
      by_contra hz
      have h0 : c₁ = 0 := by omega
      rw [h0, pow_zero] at hσ3_eq
      have := prime_pow_lt_sigma_t26 Nat.prime_three (by omega : 1 ≤ 2 * e₂)
      have := pow_pos (by decide : 0 < 3) (2 * e₂); omega
    rcases (by omega : 2 ≤ c₁ ∨ c₁ = 1) with hc₁_ge2 | hc₁_eq1
    · -- B2.a: c₁ ≥ 2
      have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
      rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
      have hrad3 : radical (1 * (2 * q₁ ^ c₁) * 3 ^ (2 * e₂ + 1)) ≤ 6 * q₁ := by
        have hpos : 0 < 6 * q₁ := Nat.mul_pos (by decide) hq₁_p.pos
        refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_t26 hpos fun r hr hd ↦ ?_)
        rw [one_mul] at hd
        rcases hr.dvd_mul.mp hd with h1 | h3p
        · rcases hr.dvd_mul.mp h1 with h2 | hq1p
          · exact dvd_mul_of_dvd_left (dvd_trans h2 (by decide : 2 ∣ 6)) _
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _
        · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _
      have habc3 := abc_480_t26 K hABC (by decide)
        (Nat.mul_pos (by decide) (pow_pos hq₁_p.pos c₁)) hgeom3 (Nat.coprime_one_left _) hrad3
      have hq₁_sq_le : q₁ ^ 2 ≤ 3 ^ (2 * e₂ + 1) := by
        have hpow : q₁ ^ 2 ≤ q₁ ^ c₁ := Nat.pow_le_pow_right hq₁_p.pos hc₁_ge2; omega
      have h479_1 : (q₁ : ℝ) ^ 479 < K0 ^ 961 := by
        have h1 : (q₁ : ℝ) ^ 481 * (q₁ : ℝ) ^ 479 < (q₁ : ℝ) ^ 481 * K0 ^ 961 := by
          calc (q₁ : ℝ) ^ 481 * (q₁ : ℝ) ^ 479 = ((q₁ ^ 2 : ℕ) : ℝ) ^ 480 := by
                push_cast; rw [pow_add_eq_t26 (by decide : 481 + 479 = 960), pow_mul_eq_t26 (by decide : 2 * 480 = 960)]
            _ ≤ ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq₁_sq_le) 480
            _ < K0 ^ 480 * ((6 * q₁ : ℕ) : ℝ) ^ 481 := habc3
            _ = K0 ^ 480 * ((6 : ℝ) ^ 481 * (q₁ : ℝ) ^ 481) := by push_cast; rw [mul_pow]
            _ < K0 ^ 480 * (K0 ^ 481 * (q₁ : ℝ) ^ 481) :=
                mul_lt_mul_of_pos_left
                  (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)) (pow_pos hq₁_r 481))
                  (pow_pos hK_pos 480)
            _ = (q₁ : ℝ) ^ 481 * K0 ^ 961 := by
                calc K0 ^ 480 * (K0 ^ 481 * (q₁ : ℝ) ^ 481) = (q₁ : ℝ) ^ 481 * (K0 ^ 480 * K0 ^ 481) := by ring
                  _ = (q₁ : ℝ) ^ 481 * K0 ^ 961 := by rw [pow_add_eq_t26 (by decide : 480 + 481 = 961)]
        exact lt_of_mul_lt_mul_left h1 (pow_pos hq₁_r 481).le
      have hq₁_3 : (q₁ : ℝ) < K0 ^ 3 :=
        lt_pow_of_pow_lt_pow_t26 hq₁_r.le hK1 (by decide : 0 < 479) h479_1 (by decide : 961 ≤ 3 * 479)
      have hgeom1 := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
      rw [hσ1_eq] at hgeom1
      have hrad1 : radical (1 * ((q₁ - 1) * (q₀ ^ 2 * 3 ^ d₂)) * q₁ ^ (2 * e₁ + 1)) ≤ 3 * q₁ ^ 2 * q₀ := by
        have hpos : 0 < 3 * (q₁ - 1) * q₁ * q₀ :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by have := hq₁_p.two_le; omega)) hq₁_p.pos) hq₀_p.pos
        have hd : radical (1 * ((q₁ - 1) * (q₀ ^ 2 * 3 ^ d₂)) * q₁ ^ (2 * e₁ + 1)) ∣ 3 * (q₁ - 1) * q₁ * q₀ := by
          refine radical_dvd_of_prime_dvd_t26 hpos fun r hr h ↦ ?_
          rw [one_mul] at h
          rcases hr.dvd_mul.mp h with h1 | hq1p
          · rcases hr.dvd_mul.mp h1 with hsub | hqq
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsub 3) q₁) q₀
            · rcases hr.dvd_mul.mp hqq with hq0p | h3p
              · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h3p) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _) _
        calc radical (1 * ((q₁ - 1) * (q₀ ^ 2 * 3 ^ d₂)) * q₁ ^ (2 * e₁ + 1))
            ≤ 3 * (q₁ - 1) * q₁ * q₀ := Nat.le_of_dvd hpos hd
          _ ≤ 3 * q₁ * q₁ * q₀ :=
              Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 3 (Nat.sub_le q₁ 1)))
          _ = 3 * q₁ ^ 2 * q₀ := by ring
      have habc1 := abc_480_t26 K hABC (by decide)
        (Nat.mul_pos (by have := hq₁_p.two_le; omega) (Nat.mul_pos (pow_pos hq₀_p.pos 2) (pow_pos (by decide : 0 < 3) d₂)))
        hgeom1 (Nat.coprime_one_left _) hrad1
      have hq₀_2_le : q₀ ^ 2 ≤ q₁ ^ (2 * e₁ + 1) := by
        have h1 : 1 ≤ q₁ - 1 := by have := hq₁_p.two_le; omega
        have h2 : 1 ≤ 3 ^ d₂ := pow_pos (by decide : 0 < 3) d₂
        nlinarith
      have h3q1sq : (3 : ℝ) * (q₁ : ℝ) ^ 2 < K0 ^ 7 := by
        calc (3 : ℝ) * (q₁ : ℝ) ^ 2 < K0 * (K0 ^ 3) ^ 2 :=
              mul_lt_mul'' (by linarith) (pow_lt_pow_left₀ hq₁_3 hq₁_r.le (by decide)) (by norm_num) (pow_nonneg hq₁_r.le 2)
          _ = K0 ^ 7 := by rw [pow_mul_eq_t26 (by decide : 3 * 2 = 6), ← pow_succ']
      have h479_0 : (q₀ : ℝ) ^ 479 < K0 ^ 3847 := by
        have h1 : (q₀ : ℝ) ^ 481 * (q₀ : ℝ) ^ 479 < (q₀ : ℝ) ^ 481 * K0 ^ 3847 := by
          calc (q₀ : ℝ) ^ 481 * (q₀ : ℝ) ^ 479 = ((q₀ ^ 2 : ℕ) : ℝ) ^ 480 := by
                push_cast; rw [pow_add_eq_t26 (by decide : 481 + 479 = 960), pow_mul_eq_t26 (by decide : 2 * 480 = 960)]
            _ ≤ ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480 :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq₀_2_le) 480
            _ < K0 ^ 480 * ((3 * q₁ ^ 2 * q₀ : ℕ) : ℝ) ^ 481 := habc1
            _ = K0 ^ 480 * (((3 : ℝ) * (q₁ : ℝ) ^ 2) ^ 481 * (q₀ : ℝ) ^ 481) := by push_cast; rw [mul_pow]
            _ < K0 ^ 480 * ((K0 ^ 7) ^ 481 * (q₀ : ℝ) ^ 481) :=
                mul_lt_mul_of_pos_left
                  (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h3q1sq (by positivity) (by decide)) (pow_pos hq₀_r 481))
                  (pow_pos hK_pos 480)
            _ = (q₀ : ℝ) ^ 481 * K0 ^ 3847 := by
                rw [pow_mul_eq_t26 (by decide : 7 * 481 = 3367)]
                calc K0 ^ 480 * (K0 ^ 3367 * (q₀ : ℝ) ^ 481) = (q₀ : ℝ) ^ 481 * (K0 ^ 480 * K0 ^ 3367) := by ring
                  _ = (q₀ : ℝ) ^ 481 * K0 ^ 3847 := by rw [pow_add_eq_t26 (by decide : 480 + 3367 = 3847)]
        exact lt_of_mul_lt_mul_left h1 (pow_pos hq₀_r 481).le
      have hq₀_9 : (q₀ : ℝ) < K0 ^ 9 :=
        lt_pow_of_pow_lt_pow_t26 hq₀_r.le hK1 (by decide : 0 < 479) h479_0 (by decide : 3847 ≤ 9 * 479)
      exact hrad_of 9 3 hq₀_9 hq₁_3 (by decide)
    · -- B2.b: c₁ = 1
      rw [hc₁_eq1, pow_one] at hσ3_eq
      rcases (by omega : e₁ = 1 ∨ 2 ≤ e₁) with he₁_1 | he₁_2
      · have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
        rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
        have hphi3_1 : q₁ ^ 2 + q₁ + 1 = q₀ ^ 2 * 3 ^ d₂ := by
          have h := hσ1_eq
          rw [he₁_1, mul_one, sigma_one_prime_pow hq₁_p] at h
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
        have hsq3 : 3 ^ (4 * e₂ + 2) + 3 = 4 * q₀ ^ 2 * 3 ^ d₂ := by
          have h1 : (2 * q₁ + 1) ^ 2 + 3 = 4 * (q₁ ^ 2 + q₁ + 1) := by ring
          have h2 : 2 * q₁ + 1 = 3 ^ (2 * e₂ + 1) := by omega
          rw [h2, ← pow_mul, show (2 * e₂ + 1) * 2 = 4 * e₂ + 2 by ring, hphi3_1] at h1; linarith
        have hd₂_eq1 : d₂ = 1 := by
          have hd_le1 : d₂ ≤ 1 := by
            by_contra hgt
            exact cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat.1 q₁
              (by rw [hphi3_1]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega))) _)
          have h3dvd : 3 ∣ 4 * q₀ ^ 2 * 3 ^ d₂ := by
            rw [← hsq3]; exact dvd_add (dvd_pow_self 3 (by omega)) dvd_rfl
          by_contra hne1
          have h0 : d₂ = 0 := by omega
          rw [h0, pow_zero, mul_one] at h3dvd
          rcases Nat.prime_three.dvd_mul.mp h3dvd with h4 | hq02
          · exact absurd h4 (by decide)
          · exact hne03 (((hq₀_p.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hq02)).resolve_left (by decide)).symm)
        have habc_eq : 1 + 3 ^ (4 * e₂ + 1) = 4 * q₀ ^ 2 := by
          rw [hd₂_eq1, pow_one] at hsq3
          have : 3 * (1 + 3 ^ (4 * e₂ + 1)) = 3 * (4 * q₀ ^ 2) := by
            calc 3 * (1 + 3 ^ (4 * e₂ + 1)) = 3 ^ (4 * e₂ + 2) + 3 := by rw [pow_succ']; ring
              _ = 4 * q₀ ^ 2 * 3 := hsq3
              _ = 3 * (4 * q₀ ^ 2) := by ring
          omega
        have hrad : radical (1 * 3 ^ (4 * e₂ + 1) * (4 * q₀ ^ 2)) ≤ 6 * q₀ := by
          have hpos : 0 < 6 * q₀ := Nat.mul_pos (by decide) hq₀_p.pos
          refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_t26 hpos fun r hr hd ↦ ?_)
          rw [one_mul] at hd
          rcases hr.dvd_mul.mp hd with h3p | h4q
          · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _
          · rcases hr.dvd_mul.mp h4q with h4 | hq0p
            · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h4)) (by decide : 2 ∣ 6)) _
            · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _
        have habc := abc_480_t26 K hABC (by decide) (pow_pos (by decide) _)
          habc_eq (Nat.coprime_one_left _) hrad
        have h479 : (q₀ : ℝ) ^ 479 < K0 ^ 961 := by
          have h1 : (q₀ : ℝ) ^ 481 * (q₀ : ℝ) ^ 479 < (q₀ : ℝ) ^ 481 * K0 ^ 961 := by
            calc (q₀ : ℝ) ^ 481 * (q₀ : ℝ) ^ 479 = ((q₀ ^ 2 : ℕ) : ℝ) ^ 480 := by
                  push_cast; rw [pow_add_eq_t26 (by decide : 481 + 479 = 960), pow_mul_eq_t26 (by decide : 2 * 480 = 960)]
              _ ≤ ((4 * q₀ ^ 2 : ℕ) : ℝ) ^ 480 :=
                  pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by nlinarith : q₀ ^ 2 ≤ 4 * q₀ ^ 2)) 480
              _ < K0 ^ 480 * ((6 * q₀ : ℕ) : ℝ) ^ 481 := habc
              _ = K0 ^ 480 * ((6 : ℝ) ^ 481 * (q₀ : ℝ) ^ 481) := by push_cast; rw [mul_pow]
              _ < K0 ^ 480 * (K0 ^ 481 * (q₀ : ℝ) ^ 481) :=
                  mul_lt_mul_of_pos_left
                    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)) (pow_pos hq₀_r 481))
                    (pow_pos hK_pos 480)
              _ = (q₀ : ℝ) ^ 481 * K0 ^ 961 := by
                  calc K0 ^ 480 * (K0 ^ 481 * (q₀ : ℝ) ^ 481) = (q₀ : ℝ) ^ 481 * (K0 ^ 480 * K0 ^ 481) := by ring
                    _ = (q₀ : ℝ) ^ 481 * K0 ^ 961 := by rw [pow_add_eq_t26 (by decide : 480 + 481 = 961)]
          exact lt_of_mul_lt_mul_left h1 (pow_pos hq₀_r 481).le
        have hq₀_3 : (q₀ : ℝ) < K0 ^ 3 :=
          lt_pow_of_pow_lt_pow_t26 hq₀_r.le hK1 (by decide : 0 < 479) h479 (by decide : 961 ≤ 3 * 479)
        have hq₁_lt_2q₀ : q₁ < 2 * q₀ := by
          have hsq : q₁ ^ 2 < (2 * q₀) ^ 2 := by rw [hd₂_eq1, pow_one] at hphi3_1; nlinarith
          by_contra hge
          have hle : (2 * q₀) ^ 2 ≤ q₁ ^ 2 := Nat.pow_le_pow_left (by omega) 2
          omega
        have hq₁_4 : (q₁ : ℝ) < K0 ^ 4 := by
          calc (q₁ : ℝ) < 2 * (q₀ : ℝ) := by exact_mod_cast hq₁_lt_2q₀
            _ < K0 * K0 ^ 3 := mul_lt_mul'' (by linarith) hq₀_3 (by norm_num) hq₀_r.le
            _ = K0 ^ 4 := by rw [← pow_succ']
        exact hrad_of 3 4 hq₀_3 hq₁_4 (by decide)
      · have hgeom1 := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
        rw [hσ1_eq] at hgeom1
        have hrad1 : radical (1 * ((q₁ - 1) * (q₀ ^ 2 * 3 ^ d₂)) * q₁ ^ (2 * e₁ + 1)) ≤ 3 * q₁ ^ 2 * q₀ := by
          have hpos : 0 < 3 * (q₁ - 1) * q₁ * q₀ :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by have := hq₁_p.two_le; omega)) hq₁_p.pos) hq₀_p.pos
          have hd : radical (1 * ((q₁ - 1) * (q₀ ^ 2 * 3 ^ d₂)) * q₁ ^ (2 * e₁ + 1)) ∣ 3 * (q₁ - 1) * q₁ * q₀ := by
            refine radical_dvd_of_prime_dvd_t26 hpos fun r hr h ↦ ?_
            rw [one_mul] at h
            rcases hr.dvd_mul.mp h with h1 | hq1p
            · rcases hr.dvd_mul.mp h1 with hsub | hqq
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsub 3) q₁) q₀
              · rcases hr.dvd_mul.mp hqq with hq0p | h3p
                · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h3p) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _) _
          calc radical (1 * ((q₁ - 1) * (q₀ ^ 2 * 3 ^ d₂)) * q₁ ^ (2 * e₁ + 1))
              ≤ 3 * (q₁ - 1) * q₁ * q₀ := Nat.le_of_dvd hpos hd
            _ ≤ 3 * q₁ * q₁ * q₀ :=
                Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 3 (Nat.sub_le q₁ 1)))
            _ = 3 * q₁ ^ 2 * q₀ := by ring
        have habc1 := abc_480_t26 K hABC (by decide)
          (Nat.mul_pos (by have := hq₁_p.two_le; omega) (Nat.mul_pos (pow_pos hq₀_p.pos 2) (pow_pos (by decide : 0 < 3) d₂)))
          hgeom1 (Nat.coprime_one_left _) hrad1
        have hq₀_sq_lt : q₀ ^ 2 < 2 * q₁ ^ (2 * e₁) := by
          have h1 : q₀ ^ 2 ≤ q₀ ^ 2 * 3 ^ d₂ := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 3) d₂)
          exact lt_of_le_of_lt (hσ1_eq ▸ h1) (sigma_prime_pow_lt_two_pow_t26 hq₁_p)
        have hsq := pow_lt_pow_left₀ habc1 (by positivity) (by decide : 2 ≠ 0)
        have hR2 : ((3 * q₁ ^ 2 * q₀ : ℕ) : ℝ) ^ 2 < 18 * (q₁ : ℝ) ^ (2 * e₁ + 4) := by
          push_cast
          have hq0r : (q₀ : ℝ) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁) := by exact_mod_cast hq₀_sq_lt
          calc ((3 : ℝ) * (q₁ : ℝ) ^ 2 * (q₀ : ℝ)) ^ 2 = 9 * (q₁ : ℝ) ^ 4 * (q₀ : ℝ) ^ 2 := by ring
            _ < 9 * (q₁ : ℝ) ^ 4 * (2 * (q₁ : ℝ) ^ (2 * e₁)) :=
                mul_lt_mul_of_pos_left hq0r (mul_pos (by norm_num) (pow_pos hq₁_r 4))
            _ = 18 * (q₁ : ℝ) ^ (2 * e₁ + 4) := by rw [pow_add]; ring
        have h18K : (18 : ℝ) ^ 481 < K0 ^ 962 := by
          calc (18 : ℝ) ^ 481 < (K0 ^ 2) ^ 481 := pow_lt_pow_left₀ (by nlinarith) (by norm_num) (by decide)
            _ = K0 ^ 962 := pow_mul_eq_t26 (by decide : 2 * 481 = 962)
        have hmain : (q₁ : ℝ) ^ (958 * e₁ - 964) < K0 ^ 1922 := by
          have hL : (((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480) ^ 2 =
              (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₁ : ℝ) ^ (958 * e₁ - 964) := by
            push_cast; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
          have hR : (K0 ^ 480 * ((3 * q₁ ^ 2 * q₀ : ℕ) : ℝ) ^ 481) ^ 2 <
              (q₁ : ℝ) ^ (962 * e₁ + 1924) * K0 ^ 1922 := by
            rw [mul_pow, pow_mul_eq_t26 (by decide : 480 * 2 = 960), ← pow_mul, mul_comm 481 2, pow_mul]
            calc K0 ^ 960 * (((3 * q₁ ^ 2 * q₀ : ℕ) : ℝ) ^ 2) ^ 481
                < K0 ^ 960 * (18 * (q₁ : ℝ) ^ (2 * e₁ + 4)) ^ 481 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR2 (by positivity) (by decide)) (pow_pos hK_pos 960)
              _ = K0 ^ 960 * ((18 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924)) := by
                  rw [mul_pow, ← pow_mul, show (2 * e₁ + 4) * 481 = 962 * e₁ + 1924 by ring]
              _ < K0 ^ 960 * (K0 ^ 962 * (q₁ : ℝ) ^ (962 * e₁ + 1924)) :=
                  mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h18K (pow_pos hq₁_r _)) (pow_pos hK_pos 960)
              _ = (q₁ : ℝ) ^ (962 * e₁ + 1924) * K0 ^ 1922 := by
                  calc K0 ^ 960 * (K0 ^ 962 * (q₁ : ℝ) ^ (962 * e₁ + 1924))
                      = (q₁ : ℝ) ^ (962 * e₁ + 1924) * (K0 ^ 960 * K0 ^ 962) := by ring
                    _ = (q₁ : ℝ) ^ (962 * e₁ + 1924) * K0 ^ 1922 := by
                        rw [pow_add_eq_t26 (by decide : 960 + 962 = 1922)]
          exact lt_of_mul_lt_mul_left (lt_trans (hL ▸ hsq) hR) (pow_pos hq₁_r _).le
        have h476 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 < K0 ^ 1922 := by
          calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 = (q₁ : ℝ) ^ (476 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
            _ ≤ (q₁ : ℝ) ^ (958 * e₁ - 964) := pow_le_pow_right₀ hq₁_ge1 (by omega)
            _ < K0 ^ 1922 := hmain
        have hq₁e_5 : ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ 5 :=
          lt_pow_of_pow_lt_pow_t26 (by positivity) hK1 (by decide : 0 < 476) h476 (by decide : 1922 ≤ 5 * 476)
        have hq₁_5 : (q₁ : ℝ) < K0 ^ 5 :=
          lt_of_le_of_lt (by exact_mod_cast Nat.le_self_pow (by omega : e₁ ≠ 0) q₁) hq₁e_5
        have hq₀_6 : (q₀ : ℝ) < K0 ^ 6 := by
          have hsq0 : (q₀ : ℝ) ^ 2 < (K0 ^ 6) ^ 2 := by
            calc (q₀ : ℝ) ^ 2 < 2 * ((q₁ ^ e₁ : ℕ) : ℝ) ^ 2 := by
                  exact_mod_cast (show q₀ ^ 2 < 2 * (q₁ ^ e₁) ^ 2 by rw [← pow_mul, mul_comm e₁ 2]; exact hq₀_sq_lt)
              _ < K0 ^ 2 * (K0 ^ 5) ^ 2 :=
                  mul_lt_mul'' (by nlinarith) (pow_lt_pow_left₀ hq₁e_5 (by positivity) (by decide))
                    (by norm_num) (by positivity)
              _ = (K0 ^ 6) ^ 2 := by rw [← mul_pow, ← pow_succ']
          exact lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hK_pos.le 6) hsq0
        exact hrad_of 6 5 hq₀_6 hq₁_5 (by decide)
  · -- === SPLIT B3: c₀ = 1, d₀ = 1 (exact G = 2!) ===
    rw [hc0, pow_one] at hσ3_eq
    rw [hd0, pow_one] at hσ1_eq
    have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
    rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
    have hgeom1 := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσ1_eq] at hgeom1
    have hrad_of_q1e : ∀ E : ℕ, ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ E → 3 * E + 2 ≤ 107 →
        (radical P.index : ℝ) < K0 ^ 107 := by
      intro E hq1e hsum
      have hq1_E : (q₁ : ℝ) < K0 ^ E :=
        lt_of_le_of_lt (by exact_mod_cast Nat.le_self_pow (by omega : e₁ ≠ 0) q₁) hq1e
      have hq0_lt : (q₀ : ℝ) < K0 ^ (2 * E + 1) := by
        have h0 : q₀ < 2 * (q₁ ^ e₁) ^ 2 := by
          have hle : q₀ ≤ q₀ * 3 ^ d₂ := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 3) d₂)
          have hlt := lt_of_le_of_lt (hσ1_eq ▸ hle) (sigma_prime_pow_lt_two_pow_t26 hq₁_p)
          rwa [← pow_mul, mul_comm e₁ 2]
        calc (q₀ : ℝ) < 2 * ((q₁ ^ e₁ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h0
          _ < K0 * (K0 ^ E) ^ 2 :=
              mul_lt_mul'' (by linarith) (pow_lt_pow_left₀ hq1e (by positivity) (by decide))
                (by norm_num) (by positivity)
          _ = K0 ^ (2 * E + 1) := by rw [← pow_mul, mul_comm E 2, ← pow_succ']
      exact hrad_of (2 * E + 1) E hq0_lt hq1_E (by omega)
    obtain ⟨h1, hh1⟩ : ∃ h1 : ℕ, q₁ - 1 = 2 * h1 := by
      obtain ⟨k, hk⟩ := hq₁_odd; exact ⟨k, by omega⟩
    have hh1_pos : 0 < h1 := by have := hq₁_p.two_le; omega
    set A' := h1 * 3 ^ (2 * e₂ + 1 + d₂)
    set B' := q₁ ^ (2 * e₁ + 1 + c₁)
    set U₁ := q₁ ^ c₁
    set U₂ := h1 * 3 ^ d₂
    have hAB_eq : A' + U₁ = B' + U₂ := by
      have h2eq : 2 * (A' + U₁) = 2 * (B' + U₂) := by
        have hm1 : (q₁ - 1) * 3 ^ d₂ * (1 + 2 * (q₀ * q₁ ^ c₁)) = (q₁ - 1) * 3 ^ d₂ * 3 ^ (2 * e₂ + 1) :=
          congrArg ((q₁ - 1) * 3 ^ d₂ * ·) hgeom3
        have hm2 : 2 * q₁ ^ c₁ * (1 + (q₁ - 1) * (q₀ * 3 ^ d₂)) = 2 * q₁ ^ c₁ * q₁ ^ (2 * e₁ + 1) :=
          congrArg (2 * q₁ ^ c₁ * ·) hgeom1
        dsimp only [A', B', U₁, U₂]
        rw [pow_add 3 (2 * e₂ + 1) d₂, pow_add q₁ (2 * e₁ + 1) c₁]
        rw [hh1] at hm1 hm2
        linarith
      omega
    have hcop_AB : Nat.Coprime A' B' := by
      have hcop_h1 : Nat.Coprime h1 q₁ := by
        have h1' : Nat.Coprime (q₁ - 1) q₁ :=
          (Nat.coprime_self_sub_left (by have := hq₁_p.two_le; omega)).mpr (Nat.coprime_one_left q₁)
        rw [hh1] at h1'; exact (Nat.coprime_mul_iff_left.mp h1').2
      have hcop_3 : Nat.Coprime 3 q₁ := (Nat.coprime_primes Nat.prime_three hq₁_p).mpr hne13.symm
      exact (hcop_h1.mul_left (hcop_3.pow_left _)).pow_right _
    have hU_ne : U₁ ≠ U₂ := by
      intro heq
      rcases (by omega : c₁ = 0 ∨ 1 ≤ c₁) with hc0' | hc1'
      · dsimp only [U₁, U₂] at heq; rw [hc0', pow_zero] at heq
        have hh1_1 : h1 = 1 := by have : 1 ≤ 3 ^ d₂ := pow_pos (by decide : 0 < 3) d₂; nlinarith
        omega
      · have hq1_dvd : q₁ ∣ h1 * 3 ^ d₂ := heq ▸ dvd_pow_self q₁ (by omega)
        rcases hq₁_p.dvd_mul.mp hq1_dvd with hd1 | hd3
        · exact absurd (Nat.le_of_dvd hh1_pos hd1) (by omega)
        · exact hne13 ((Nat.prime_three.eq_one_or_self_of_dvd q₁ (hq₁_p.dvd_of_dvd_pow hd3)).resolve_left hq₁_p.ne_one)
    have hrad_AB_dvd : ∀ W : ℕ, 0 < W → radical (A' * B' * W) ∣ 3 * h1 * q₁ * W := by
      intro W hW
      have hpos : 0 < 3 * h1 * q₁ * W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh1_pos) hq₁_p.pos) hW
      refine radical_dvd_of_prime_dvd_t26 hpos fun r hr hd ↦ ?_
      rcases hr.dvd_mul.mp hd with hAB | hW'
      · rcases hr.dvd_mul.mp hAB with hA | hB
        · rcases hr.dvd_mul.mp hA with hh | h3p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh 3) q₁) W
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h3p) h1) q₁) W
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hB) _) W
      · exact dvd_mul_of_dvd_right hW' _
    rcases lt_or_gt_of_ne hU_ne with hU1_lt | hU2_lt
    · -- B3.2: U₁ < U₂ (A' + W = B', W = U₂ - U₁ < h1 * 3^d₂)
      set W := U₂ - U₁
      have hW_pos : 0 < W := by omega
      have hAWB : A' + W = B' := by omega
      have hcop_AW : Nat.Coprime A' W := Nat.coprime_add_self_left.mp (hAWB ▸ hcop_AB)
      have hW_lt : W < h1 * 3 ^ d₂ := by dsimp only [W, U₁, U₂]; have : 0 < q₁ ^ c₁ := pow_pos hq₁_p.pos c₁; omega
      have hrad_W : radical (A' * W * B') ≤ 3 * q₁ ^ 3 * 3 ^ d₂ := by
        rw [show A' * W * B' = A' * B' * W by ring]
        have hpos : 0 < 3 * h1 * q₁ * W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh1_pos) hq₁_p.pos) hW_pos
        calc radical (A' * B' * W) ≤ 3 * h1 * q₁ * W := Nat.le_of_dvd hpos (hrad_AB_dvd W hW_pos)
          _ ≤ 3 * q₁ * q₁ * (q₁ * 3 ^ d₂) := by
              have hh1_le : h1 ≤ q₁ := by omega
              exact Nat.mul_le_mul (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 3 hh1_le))
                (le_trans hW_lt.le (Nat.mul_le_mul_right _ hh1_le))
          _ = 3 * q₁ ^ 3 * 3 ^ d₂ := by ring
      have habc_B := abc_480_t26 K hABC
        (Nat.mul_pos hh1_pos (pow_pos (by decide) _)) hW_pos hAWB hcop_AW hrad_W
      have h3d2_sq : (3 ^ d₂) ^ 2 < 2 * q₁ ^ (2 * e₁ + c₁) := by
        have h1' : q₀ * 3 ^ d₂ < 2 * q₁ ^ (2 * e₁) := hσ1_eq ▸ sigma_prime_pow_lt_two_pow_t26 hq₁_p
        have h2' : 3 ^ d₂ < q₀ * q₁ ^ c₁ := by
          have h3p : 3 ^ d₂ ≤ 3 ^ (2 * e₂) := Nat.pow_le_pow_right (by decide) hd₂_le
          have h3lt : 3 * 3 ^ (2 * e₂) = 1 + 2 * (q₀ * q₁ ^ c₁) := by rw [← pow_succ', hgeom3]
          have hq0_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; omega
          have : 1 ≤ q₁ ^ c₁ := pow_pos hq₁_p.pos c₁
          nlinarith
        have hmul : q₀ * (3 ^ d₂) ^ 2 < q₀ * (2 * q₁ ^ (2 * e₁ + c₁)) := by
          calc q₀ * (3 ^ d₂) ^ 2 = (q₀ * 3 ^ d₂) * 3 ^ d₂ := by ring
            _ < (2 * q₁ ^ (2 * e₁)) * (q₀ * q₁ ^ c₁) := Nat.mul_lt_mul'' h1' h2'
            _ = q₀ * (2 * q₁ ^ (2 * e₁ + c₁)) := by rw [pow_add]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hsq_bound : 1926 ≤ 958 * e₁ + 479 * c₁ →
          (q₁ : ℝ) ^ (958 * e₁ + 479 * c₁ - 1926) < K0 ^ 1922 := by
        intro hge
        have hsq := pow_lt_pow_left₀ habc_B (by positivity) (by decide : 2 ≠ 0)
        have hR2 : ((3 * q₁ ^ 3 * 3 ^ d₂ : ℕ) : ℝ) ^ 2 < 18 * (q₁ : ℝ) ^ (2 * e₁ + c₁ + 6) := by
          push_cast
          have h3r : ((3 : ℝ) ^ d₂) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁ + c₁) := by exact_mod_cast h3d2_sq
          calc ((3 : ℝ) * (q₁ : ℝ) ^ 3 * (3 : ℝ) ^ d₂) ^ 2 = 9 * (q₁ : ℝ) ^ 6 * ((3 : ℝ) ^ d₂) ^ 2 := by ring
            _ < 9 * (q₁ : ℝ) ^ 6 * (2 * (q₁ : ℝ) ^ (2 * e₁ + c₁)) :=
                mul_lt_mul_of_pos_left h3r (mul_pos (by norm_num) (pow_pos hq₁_r 6))
            _ = 18 * (q₁ : ℝ) ^ (2 * e₁ + c₁ + 6) := by rw [pow_add]; ring
        have h18K : (18 : ℝ) ^ 481 < K0 ^ 962 := by
          calc (18 : ℝ) ^ 481 < (K0 ^ 2) ^ 481 := pow_lt_pow_left₀ (by nlinarith) (by norm_num) (by decide)
            _ = K0 ^ 962 := pow_mul_eq_t26 (by decide : 2 * 481 = 962)
        have hL : ((B' : ℝ) ^ 480) ^ 2 =
            (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * (q₁ : ℝ) ^ (958 * e₁ + 479 * c₁ - 1926) := by
          dsimp only [B']; push_cast; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
        have hR : (K0 ^ 480 * ((3 * q₁ ^ 3 * 3 ^ d₂ : ℕ) : ℝ) ^ 481) ^ 2 <
            (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * K0 ^ 1922 := by
          rw [mul_pow, pow_mul_eq_t26 (by decide : 480 * 2 = 960), ← pow_mul, mul_comm 481 2, pow_mul]
          calc K0 ^ 960 * (((3 * q₁ ^ 3 * 3 ^ d₂ : ℕ) : ℝ) ^ 2) ^ 481
              < K0 ^ 960 * (18 * (q₁ : ℝ) ^ (2 * e₁ + c₁ + 6)) ^ 481 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR2 (by positivity) (by decide)) (pow_pos hK_pos 960)
            _ = K0 ^ 960 * ((18 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886)) := by
                rw [mul_pow, ← pow_mul, show (2 * e₁ + c₁ + 6) * 481 = 962 * e₁ + 481 * c₁ + 2886 by ring]
            _ < K0 ^ 960 * (K0 ^ 962 * (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886)) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h18K (pow_pos hq₁_r _)) (pow_pos hK_pos 960)
            _ = (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * K0 ^ 1922 := by
                calc K0 ^ 960 * (K0 ^ 962 * (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886))
                    = (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * (K0 ^ 960 * K0 ^ 962) := by ring
                  _ = (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * K0 ^ 1922 := by
                      rw [pow_add_eq_t26 (by decide : 960 + 962 = 1922)]
        exact lt_of_mul_lt_mul_left (lt_trans (hL ▸ hsq) hR) (pow_pos hq₁_r _).le
      rcases (by omega : 3 ≤ e₁ ∨ (e₁ = 2 ∧ 1 ≤ c₁) ∨ (e₁ = 2 ∧ c₁ = 0) ∨
          (e₁ = 1 ∧ 1 ≤ c₁) ∨ (e₁ = 1 ∧ c₁ = 0)) with
          he₁_3 | ⟨he₁_2, hc₁_1⟩ | ⟨he₁_2, hc₁_0⟩ | ⟨he₁_1, hc₁_1⟩ | ⟨he₁_1, hc₁_0⟩
      · -- (i) 3 ≤ e₁
        have hb := hsq_bound (by omega)
        have h316 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 316 < K0 ^ 1922 := by
          calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 316 = (q₁ : ℝ) ^ (316 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
            _ ≤ (q₁ : ℝ) ^ (958 * e₁ + 479 * c₁ - 1926) := pow_le_pow_right₀ hq₁_ge1 (by omega)
            _ < K0 ^ 1922 := hb
        exact hrad_of_q1e 7 (lt_pow_of_pow_lt_pow_t26 (by positivity) hK1 (by decide : 0 < 316) h316 (by decide : 1922 ≤ 7 * 316)) (by decide)
      · -- (ii) e₁ = 2, 1 ≤ c₁
        have hb := hsq_bound (by omega)
        have h469 : (q₁ : ℝ) ^ 469 < K0 ^ 1922 :=
          lt_of_le_of_lt (pow_le_pow_right₀ hq₁_ge1 (by omega)) hb
        have hq₁_5 : (q₁ : ℝ) < K0 ^ 5 :=
          lt_pow_of_pow_lt_pow_t26 hq₁_r.le hK1 (by decide : 0 < 469) h469 (by decide : 1922 ≤ 5 * 469)
        have hq₁e_10 : ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ 10 := by
          rw [he₁_2]; push_cast
          calc (q₁ : ℝ) ^ 2 < (K0 ^ 5) ^ 2 := pow_lt_pow_left₀ hq₁_5 hq₁_r.le (by decide)
            _ = K0 ^ 10 := pow_mul_eq_t26 (by decide)
        exact hrad_of_q1e 10 hq₁e_10 (by decide)
      · -- (iii) e₁ = 2, c₁ = 0 => d₂ = 0 (3 ∤ Φ₅)
        have hd₂_0 : d₂ = 0 := by
          by_contra hne0
          have h3dvd : 3 ∣ σ 1 (q₁ ^ 4) := by
            rw [show 4 = 2 * e₁ by omega, hσ1_eq]
            exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
          rw [sigma_one_prime_pow hq₁_p] at h3dvd
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h3dvd
          exact cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat.2.1 q₁ (by convert h3dvd using 1; ring)
        rw [hd₂_0, pow_zero, mul_one] at habc_B
        have h957 : (q₁ : ℝ) ^ 957 < K0 ^ 961 := by
          have h1 : (q₁ : ℝ) ^ 1443 * (q₁ : ℝ) ^ 957 < (q₁ : ℝ) ^ 1443 * K0 ^ 961 := by
            calc (q₁ : ℝ) ^ 1443 * (q₁ : ℝ) ^ 957 = (B' : ℝ) ^ 480 := by
                  dsimp only [B']; rw [he₁_2, hc₁_0]; push_cast
                  rw [pow_add_eq_t26 (by decide : 1443 + 957 = 2400), pow_mul_eq_t26 (by decide : 5 * 480 = 2400)]
              _ < K0 ^ 480 * ((3 * q₁ ^ 3 : ℕ) : ℝ) ^ 481 := habc_B
              _ = K0 ^ 480 * ((3 : ℝ) ^ 481 * (q₁ : ℝ) ^ 1443) := by
                  push_cast; rw [mul_pow, pow_mul_eq_t26 (by decide : 3 * 481 = 1443)]
              _ < K0 ^ 480 * (K0 ^ 481 * (q₁ : ℝ) ^ 1443) :=
                  mul_lt_mul_of_pos_left
                    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)) (pow_pos hq₁_r 1443))
                    (pow_pos hK_pos 480)
              _ = (q₁ : ℝ) ^ 1443 * K0 ^ 961 := by
                  calc K0 ^ 480 * (K0 ^ 481 * (q₁ : ℝ) ^ 1443) = (q₁ : ℝ) ^ 1443 * (K0 ^ 480 * K0 ^ 481) := by ring
                    _ = (q₁ : ℝ) ^ 1443 * K0 ^ 961 := by rw [pow_add_eq_t26 (by decide : 480 + 481 = 961)]
          exact lt_of_mul_lt_mul_left h1 (pow_pos hq₁_r 1443).le
        have hq₁_2 : (q₁ : ℝ) < K0 ^ 2 :=
          lt_pow_of_pow_lt_pow_t26 hq₁_r.le hK1 (by decide : 0 < 957) h957 (by decide : 961 ≤ 2 * 957)
        have hq₁e_4 : ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ 4 := by
          rw [he₁_2]; push_cast
          calc (q₁ : ℝ) ^ 2 < (K0 ^ 2) ^ 2 := pow_lt_pow_left₀ hq₁_2 hq₁_r.le (by decide)
            _ = K0 ^ 4 := pow_mul_eq_t26 (by decide)
        exact hrad_of_q1e 4 hq₁e_4 (by decide)
      · -- (iv) e₁ = 1, 1 ≤ c₁ => d₂ ≤ 1 (9 ∤ Φ₃)
        have hd₂_le1 : d₂ ≤ 1 := by
          by_contra hgt
          have h9dvd : 9 ∣ σ 1 (q₁ ^ 2) := by
            rw [show 2 = 2 * e₁ by omega, hσ1_eq]
            exact dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega))) _
          rw [sigma_one_prime_pow hq₁_p] at h9dvd
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h9dvd
          exact cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat.1 q₁ (by convert h9dvd using 1; ring)
        have h3d2_le3 : 3 ^ d₂ ≤ 3 := by interval_cases d₂ <;> decide
        have h477 : (q₁ : ℝ) ^ 477 < K0 ^ 961 := by
          have h1 : (q₁ : ℝ) ^ 1443 * (q₁ : ℝ) ^ 477 < (q₁ : ℝ) ^ 1443 * K0 ^ 961 := by
            calc (q₁ : ℝ) ^ 1443 * (q₁ : ℝ) ^ 477 = ((q₁ ^ 4 : ℕ) : ℝ) ^ 480 := by
                  push_cast; rw [pow_add_eq_t26 (by decide : 1443 + 477 = 1920), pow_mul_eq_t26 (by decide : 4 * 480 = 1920)]
              _ ≤ (B' : ℝ) ^ 480 := by
                  dsimp only [B']
                  exact pow_le_pow_left₀ (by positivity)
                    (by exact_mod_cast Nat.pow_le_pow_right hq₁_p.pos (by omega : 4 ≤ 2 * e₁ + 1 + c₁)) 480
              _ < K0 ^ 480 * ((3 * q₁ ^ 3 * 3 ^ d₂ : ℕ) : ℝ) ^ 481 := habc_B
              _ ≤ K0 ^ 480 * ((9 * q₁ ^ 3 : ℕ) : ℝ) ^ 481 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 3 * q₁ ^ 3 * 3 ^ d₂ ≤ 9 * q₁ ^ 3 by nlinarith)) 481)
                    (pow_nonneg hK_pos.le 480)
              _ = K0 ^ 480 * ((9 : ℝ) ^ 481 * (q₁ : ℝ) ^ 1443) := by
                  push_cast; rw [mul_pow, pow_mul_eq_t26 (by decide : 3 * 481 = 1443)]
              _ < K0 ^ 480 * (K0 ^ 481 * (q₁ : ℝ) ^ 1443) :=
                  mul_lt_mul_of_pos_left
                    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)) (pow_pos hq₁_r 1443))
                    (pow_pos hK_pos 480)
              _ = (q₁ : ℝ) ^ 1443 * K0 ^ 961 := by
                  calc K0 ^ 480 * (K0 ^ 481 * (q₁ : ℝ) ^ 1443) = (q₁ : ℝ) ^ 1443 * (K0 ^ 480 * K0 ^ 481) := by ring
                    _ = (q₁ : ℝ) ^ 1443 * K0 ^ 961 := by rw [pow_add_eq_t26 (by decide : 480 + 481 = 961)]
          exact lt_of_mul_lt_mul_left h1 (pow_pos hq₁_r 1443).le
        have hq₁_3 : (q₁ : ℝ) < K0 ^ 3 :=
          lt_pow_of_pow_lt_pow_t26 hq₁_r.le hK1 (by decide : 0 < 477) h477 (by decide : 961 ≤ 3 * 477)
        have hq₁e_3 : ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ 3 := by rw [he₁_1, pow_one]; exact hq₁_3
        exact hrad_of_q1e 3 hq₁e_3 (by decide)
      · -- (v) e₁ = 1, c₁ = 0: d₂ ∈ {0, 1}
        have hphi3_1 : q₁ ^ 2 + q₁ + 1 = q₀ * 3 ^ d₂ := by
          have h := hσ1_eq
          rw [he₁_1, mul_one, sigma_one_prime_pow hq₁_p] at h
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
        have hd₂_le1 : d₂ ≤ 1 := by
          by_contra hgt
          exact cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat.1 q₁
            (by rw [hphi3_1]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega))) _)
        rw [hc₁_0, pow_zero, mul_one] at hgeom3
        rcases (by omega : d₂ = 0 ∨ d₂ = 1) with hd0' | hd1'
        · -- (2*q₁ + 1)^2 + 5 = 2 * 3^(2*e₂ + 1)
          rw [hd0', pow_zero, mul_one] at hphi3_1
          have heq5 : 5 + (2 * q₁ + 1) ^ 2 = 2 * 3 ^ (2 * e₂ + 1) := by nlinarith
          have hrad5 : radical (5 * (2 * q₁ + 1) ^ 2 * (2 * 3 ^ (2 * e₂ + 1))) ≤ 30 * (2 * q₁ + 1) := by
            have hpos : 0 < 30 * (2 * q₁ + 1) := Nat.mul_pos (by decide) (by omega)
            refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_t26 hpos fun r hr hd ↦ ?_)
            rcases hr.dvd_mul.mp hd with h1 | h2
            · rcases hr.dvd_mul.mp h1 with h5 | hsq
              · exact dvd_mul_of_dvd_left (dvd_trans h5 (by decide : 5 ∣ 30)) _
              · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hsq) _
            · rcases hr.dvd_mul.mp h2 with h2' | h3p
              · exact dvd_mul_of_dvd_left (dvd_trans h2' (by decide : 2 ∣ 30)) _
              · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 30)) _
          have hcop5 : Nat.Coprime 5 ((2 * q₁ + 1) ^ 2) := by
            refine (Nat.prime_five.coprime_iff_not_dvd.mpr fun h5 ↦ ?_)
            have h5_rhs : 5 ∣ 2 * 3 ^ (2 * e₂ + 1) := heq5 ▸ dvd_add dvd_rfl h5
            rcases Nat.prime_five.dvd_mul.mp h5_rhs with h2 | h3p
            · exact absurd h2 (by decide)
            · exact absurd (Nat.prime_five.dvd_of_dvd_pow h3p) (by decide)
          have habc5 := abc_480_t26 K hABC (by decide) (by positivity) heq5 hcop5 hrad5
          set y := 2 * q₁ + 1
          have hy_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
          have h479 : (y : ℝ) ^ 479 < K0 ^ 1442 := by
            have h30K : (30 : ℝ) ^ 481 < K0 ^ 962 := by
              calc (30 : ℝ) ^ 481 < (K0 ^ 2) ^ 481 := pow_lt_pow_left₀ (by nlinarith) (by norm_num) (by decide)
                _ = K0 ^ 962 := pow_mul_eq_t26 (by decide : 2 * 481 = 962)
            have h1 : (y : ℝ) ^ 481 * (y : ℝ) ^ 479 < (y : ℝ) ^ 481 * K0 ^ 1442 := by
              calc (y : ℝ) ^ 481 * (y : ℝ) ^ 479 = ((y ^ 2 : ℕ) : ℝ) ^ 480 := by
                    push_cast; rw [pow_add_eq_t26 (by decide : 481 + 479 = 960), pow_mul_eq_t26 (by decide : 2 * 480 = 960)]
                _ ≤ ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 :=
                    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : y ^ 2 ≤ 2 * 3 ^ (2 * e₂ + 1))) 480
                _ < K0 ^ 480 * ((30 * y : ℕ) : ℝ) ^ 481 := habc5
                _ = K0 ^ 480 * ((30 : ℝ) ^ 481 * (y : ℝ) ^ 481) := by push_cast; rw [mul_pow]
                _ < K0 ^ 480 * (K0 ^ 962 * (y : ℝ) ^ 481) :=
                    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h30K (pow_pos hy_r 481)) (pow_pos hK_pos 480)
                _ = (y : ℝ) ^ 481 * K0 ^ 1442 := by
                    calc K0 ^ 480 * (K0 ^ 962 * (y : ℝ) ^ 481) = (y : ℝ) ^ 481 * (K0 ^ 480 * K0 ^ 962) := by ring
                      _ = (y : ℝ) ^ 481 * K0 ^ 1442 := by rw [pow_add_eq_t26 (by decide : 480 + 962 = 1442)]
            exact lt_of_mul_lt_mul_left h1 (pow_pos hy_r 481).le
          have hy_4 : (y : ℝ) < K0 ^ 4 :=
            lt_pow_of_pow_lt_pow_t26 hy_r.le hK1 (by decide : 0 < 479) h479 (by decide : 1442 ≤ 4 * 479)
          have hq₁_4 : (q₁ : ℝ) < K0 ^ 4 := lt_of_le_of_lt (by exact_mod_cast (by omega : q₁ ≤ y)) hy_4
          exact hrad_of_q1e 4 (by rw [he₁_1, pow_one]; exact hq₁_4) (by decide)
        · -- d₂ = 1: (2*q₁ + 1)/3 = y, 1 + y^2 = 2 * 3^(2*e₂)
          rw [hd1', pow_one] at hphi3_1
          have h3dvd_y : 3 ∣ 2 * q₁ + 1 := by
            have hsq : (2 * q₁ + 1) ^ 2 + 3 = 12 * q₀ := by linarith
            exact Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ (2 * q₁ + 1) ^ 2 by omega)
          obtain ⟨y, hy⟩ := h3dvd_y
          have hy_pos : 0 < y := by omega
          have heq1 : 1 + y ^ 2 = 2 * 3 ^ (2 * e₂) := by
            have h1 : (2 * q₁ + 1) ^ 2 + 9 = 2 * 3 ^ (2 * e₂ + 2) := by
              have h3 : 3 ^ (2 * e₂ + 2) = 3 * 3 ^ (2 * e₂ + 1) := by rw [pow_succ']
              linarith
            have h2 : 3 ^ (2 * e₂ + 2) = 9 * 3 ^ (2 * e₂) := by rw [pow_add]; ring
            rw [hy, h2] at h1; nlinarith
          have hrad1 : radical (1 * y ^ 2 * (2 * 3 ^ (2 * e₂))) ≤ 6 * y := by
            have hpos : 0 < 6 * y := Nat.mul_pos (by decide) hy_pos
            refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_t26 hpos fun r hr hd ↦ ?_)
            rw [one_mul] at hd
            rcases hr.dvd_mul.mp hd with hsq | h23
            · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hsq) _
            · rcases hr.dvd_mul.mp h23 with h2' | h3p
              · exact dvd_mul_of_dvd_left (dvd_trans h2' (by decide : 2 ∣ 6)) _
              · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _
          have habc1 := abc_480_t26 K hABC (by decide) (pow_pos hy_pos 2)
            heq1 (Nat.coprime_one_left _) hrad1
          have hy_r : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
          have h479 : (y : ℝ) ^ 479 < K0 ^ 961 := by
            have h1 : (y : ℝ) ^ 481 * (y : ℝ) ^ 479 < (y : ℝ) ^ 481 * K0 ^ 961 := by
              calc (y : ℝ) ^ 481 * (y : ℝ) ^ 479 = ((y ^ 2 : ℕ) : ℝ) ^ 480 := by
                    push_cast; rw [pow_add_eq_t26 (by decide : 481 + 479 = 960), pow_mul_eq_t26 (by decide : 2 * 480 = 960)]
                _ ≤ ((2 * 3 ^ (2 * e₂) : ℕ) : ℝ) ^ 480 :=
                    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : y ^ 2 ≤ 2 * 3 ^ (2 * e₂))) 480
                _ < K0 ^ 480 * ((6 * y : ℕ) : ℝ) ^ 481 := habc1
                _ = K0 ^ 480 * ((6 : ℝ) ^ 481 * (y : ℝ) ^ 481) := by push_cast; rw [mul_pow]
                _ < K0 ^ 480 * (K0 ^ 481 * (y : ℝ) ^ 481) :=
                    mul_lt_mul_of_pos_left
                      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)) (pow_pos hy_r 481))
                      (pow_pos hK_pos 480)
                _ = (y : ℝ) ^ 481 * K0 ^ 961 := by
                    calc K0 ^ 480 * (K0 ^ 481 * (y : ℝ) ^ 481) = (y : ℝ) ^ 481 * (K0 ^ 480 * K0 ^ 481) := by ring
                      _ = (y : ℝ) ^ 481 * K0 ^ 961 := by rw [pow_add_eq_t26 (by decide : 480 + 481 = 961)]
            exact lt_of_mul_lt_mul_left h1 (pow_pos hy_r 481).le
          have hy_3 : (y : ℝ) < K0 ^ 3 :=
            lt_pow_of_pow_lt_pow_t26 hy_r.le hK1 (by decide : 0 < 479) h479 (by decide : 961 ≤ 3 * 479)
          have hq₁_4 : (q₁ : ℝ) < K0 ^ 4 := by
            calc (q₁ : ℝ) < 3 * (y : ℝ) := by exact_mod_cast (by omega : q₁ < 3 * y)
              _ < K0 * K0 ^ 3 := mul_lt_mul'' (by linarith) hy_3 (by norm_num) hy_r.le
              _ = K0 ^ 4 := by rw [← pow_succ']
          exact hrad_of_q1e 4 (by rw [he₁_1, pow_one]; exact hq₁_4) (by decide)
    · -- B3.1: U₂ < U₁ (B' + W = A', W = U₁ - U₂ < q₁^c₁)
      set W := U₁ - U₂
      have hW_pos : 0 < W := by omega
      have hBWA : B' + W = A' := by omega
      have hcop_BW : Nat.Coprime B' W := Nat.coprime_add_self_left.mp (hBWA ▸ hcop_AB.symm)
      have hW_lt : W < q₁ ^ c₁ := by dsimp only [W, U₁, U₂]; have : 0 < h1 * 3 ^ d₂ := Nat.mul_pos hh1_pos (pow_pos (by decide : 0 < 3) d₂); omega
      have hrad_W : radical (B' * W * A') ≤ 3 * q₁ ^ (c₁ + 2) := by
        rw [show B' * W * A' = A' * B' * W by ring]
        have hpos : 0 < 3 * h1 * q₁ * W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh1_pos) hq₁_p.pos) hW_pos
        calc radical (A' * B' * W) ≤ 3 * h1 * q₁ * W := Nat.le_of_dvd hpos (hrad_AB_dvd W hW_pos)
          _ ≤ 3 * q₁ * q₁ * q₁ ^ c₁ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 3 (by omega : h1 ≤ q₁))) hW_lt.le
          _ = 3 * q₁ ^ (c₁ + 2) := by rw [pow_add]; ring
      have habc_A := abc_480_t26 K hABC (pow_pos hq₁_p.pos _) hW_pos hBWA hcop_BW hrad_W
      have h476 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 < K0 ^ 961 := by
        have h1 : (q₁ : ℝ) ^ (481 * (c₁ + 2)) * (q₁ : ℝ) ^ (476 * e₁) < (q₁ : ℝ) ^ (481 * (c₁ + 2)) * K0 ^ 961 := by
          calc (q₁ : ℝ) ^ (481 * (c₁ + 2)) * (q₁ : ℝ) ^ (476 * e₁)
              = (q₁ : ℝ) ^ (481 * (c₁ + 2) + 476 * e₁) := by rw [← pow_add]
            _ ≤ (q₁ : ℝ) ^ ((2 * e₁ + 1 + c₁) * 480) := pow_le_pow_right₀ hq₁_ge1 (by omega)
            _ = (B' : ℝ) ^ 480 := by dsimp only [B']; push_cast; rw [← pow_mul]
            _ ≤ (A' : ℝ) ^ 480 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : B' ≤ A')) 480
            _ < K0 ^ 480 * ((3 * q₁ ^ (c₁ + 2) : ℕ) : ℝ) ^ 481 := habc_A
            _ = K0 ^ 480 * ((3 : ℝ) ^ 481 * (q₁ : ℝ) ^ (481 * (c₁ + 2))) := by
                push_cast; rw [mul_pow, ← pow_mul, mul_comm (c₁ + 2) 481]
            _ < K0 ^ 480 * (K0 ^ 481 * (q₁ : ℝ) ^ (481 * (c₁ + 2))) :=
                mul_lt_mul_of_pos_left
                  (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)) (pow_pos hq₁_r _))
                  (pow_pos hK_pos 480)
            _ = (q₁ : ℝ) ^ (481 * (c₁ + 2)) * K0 ^ 961 := by
                calc K0 ^ 480 * (K0 ^ 481 * (q₁ : ℝ) ^ (481 * (c₁ + 2)))
                    = (q₁ : ℝ) ^ (481 * (c₁ + 2)) * (K0 ^ 480 * K0 ^ 481) := by ring
                  _ = (q₁ : ℝ) ^ (481 * (c₁ + 2)) * K0 ^ 961 := by rw [pow_add_eq_t26 (by decide : 480 + 481 = 961)]
        have h2 := lt_of_mul_lt_mul_left h1 (pow_pos hq₁_r _).le
        simpa only [Nat.cast_pow, ← pow_mul, mul_comm e₁ 476] using h2
      exact hrad_of_q1e 3 (lt_pow_of_pow_lt_pow_t26 (by positivity) hK1 (by decide : 0 < 476) h476 (by decide : 961 ≤ 3 * 476)) (by decide)
  · -- === SPLIT B4: c₀ = 1, d₀ = 0, Vp = 1 ===
    rw [hd0, pow_zero, one_mul] at hσ1_eq
    rw [hc0, pow_one] at hσ3_eq
    have hB4_q1 := sigma_prime_pow_eq_three_pow_n480_t26 K hABC hq₁_p he₁ hσ1_eq
    have hq₁_1 : (q₁ : ℝ) < K0 := hB4_q1.2.1
    have hq₁_2e₁_5 : ((q₁ ^ (2 * e₁) : ℕ) : ℝ) < K0 ^ 5 := hB4_q1.2.2
    obtain ⟨r, hr_pure, hr_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : Vp ≠ 0)
    have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
    have hr_nd : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hr_odd : Odd r := odd_of_dvd_odd_t26 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
    have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_p.pos
    have hne0r : q₀ ≠ r := fun h ↦ hr_nd (by rw [← h, hpf]; simp)
    have hne1r : q₁ ≠ r := fun h ↦ hr_nd (by rw [← h]; exact hq₁_d)
    have hne3r : 3 ≠ r := fun h ↦ hr_nd (by rw [← h]; exact h3_d)
    set er := P.m.factorization r
    have her : 1 ≤ er := (hr_p.dvd_iff_one_le_factorization (m_pos_t26 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
    have hvr_ge1 : 1 ≤ (σ 1 (r ^ (2 * er))).factorization q₀ := by omega
    have hvr_le1 : (σ 1 (r ^ (2 * er))).factorization q₀ ≤ 1 := by
      have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr_pure; omega
    have hvr1 : (σ 1 (r ^ (2 * er))).factorization q₀ = 1 := by omega
    have hσr_dvd := sigma_prime_pow_dvd_index_of_ne_q0_t26 P hα1 hq₀_m hp_dvd hr_m hne0r.symm
    set f₁ := (σ 1 (r ^ (2 * er))).factorization q₁
    set f₂ := (σ 1 (r ^ (2 * er))).factorization 3
    have hσr_eq : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
      have h := sigma_prime_pow_eq_three_primes_t26 hne01 hne03 hne13 (sigma_pp_pos_t26 hr_p _) (hsub_of _ hσr_dvd)
      rw [hvr1, pow_one] at h; exact h
    have hf₁_le : f₁ ≤ 2 * e₁ := by
      have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_t26 hr_p _).ne' (index_pos_t26 P).ne').mpr hσr_dvd q₁
      have h2 := (Nat.factorization_le_iff_dvd (index_pos_t26 P).ne' (pow_ne_zero 2 (m_pos_t26 P).ne')).mpr hd_m2 q₁
      rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
      dsimp only [f₁, e₁, er] at *; omega
    have hf₂_le : f₂ ≤ 2 * e₂ := by
      have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_t26 hr_p _).ne' (index_pos_t26 P).ne').mpr hσr_dvd 3
      have h2 := (Nat.factorization_le_iff_dvd (index_pos_t26 P).ne' (pow_ne_zero 2 (m_pos_t26 P).ne')).mpr hd_m2 3
      rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
      dsimp only [f₂, e₂, er] at *; omega
    have hq₁_pow_lt5 : ∀ t : ℕ, t ≤ 2 * e₁ → ((q₁ ^ t : ℕ) : ℝ) < K0 ^ 5 := fun t ht ↦
      lt_of_le_of_lt (by exact_mod_cast Nat.pow_le_pow_right hq₁_p.pos ht) hq₁_2e₁_5
    have hrad_of_r_er : ∀ E : ℕ, ((r ^ er : ℕ) : ℝ) < K0 ^ E → 2 * E + 3 ≤ 107 →
        (radical P.index : ℝ) < K0 ^ 107 := by
      intro E hre hsum
      have hq₀_lt : (q₀ : ℝ) < K0 ^ (2 * E + 1) := by
        have h0 : q₀ < 2 * (r ^ er) ^ 2 := by
          have hle : q₀ ≤ q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
            have : 1 ≤ q₁ ^ f₁ * 3 ^ f₂ := Nat.mul_pos (pow_pos hq₁_p.pos _) (pow_pos (by decide) _)
            nlinarith
          have hlt := lt_of_le_of_lt (hσr_eq ▸ hle) (sigma_prime_pow_lt_two_pow_t26 hr_p)
          rwa [← pow_mul, mul_comm er 2]
        calc (q₀ : ℝ) < 2 * ((r ^ er : ℕ) : ℝ) ^ 2 := by exact_mod_cast h0
          _ < K0 * (K0 ^ E) ^ 2 :=
              mul_lt_mul'' (by linarith) (pow_lt_pow_left₀ hre (by positivity) (by decide))
                (by norm_num) (by positivity)
          _ = K0 ^ (2 * E + 1) := by rw [← pow_mul, mul_comm E 2, ← pow_succ']
      exact hrad_of (2 * E + 1) 1 hq₀_lt (by simpa only [pow_one] using hq₁_1) (by omega)
    have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
    rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
    set m := min c₁ f₁
    set c₁' := c₁ - m
    set f₁' := f₁ - m
    have hc₁'_le : c₁' ≤ 2 * e₁ := by omega
    have hf₁'_le : f₁' ≤ 2 * e₁ := by omega
    have hc₁_eq_m : c₁ = m + c₁' := by omega
    have hf₁_eq_m : f₁ = m + f₁' := by omega
    rcases (by omega : er = 1 ∨ er = 2 ∨ 3 ≤ er) with her_1 | her_2 | her_3
    · -- B4.1: er = 1 => f₂ ≤ 1
      have hphi3_r : r ^ 2 + r + 1 = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
        have h := hσr_eq
        rw [her_1, mul_one, sigma_one_prime_pow hr_p] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
      have hf₂_le1 : f₂ ≤ 1 := by
        by_contra hgt
        exact cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat.1 r
          (by rw [hphi3_r]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega))) _)
      have h3f₂_le3 : 3 ^ f₂ ≤ 3 := by interval_cases f₂ <;> decide
      set X := q₁ ^ c₁' * (2 * r + 1) ^ 2
      set Y := 3 * q₁ ^ c₁' + 2 * q₁ ^ f₁' * 3 ^ f₂
      set Z := 2 * q₁ ^ f₁' * 3 ^ (2 * e₂ + 1 + f₂)
      have hXYZ : X + Y = Z := by
        have hq1m_pos : 0 < q₁ ^ m := pow_pos hq₁_p.pos m
        have hmul_eq : q₁ ^ m * (X + Y) = q₁ ^ m * Z := by
          have h1 : (2 * r + 1) ^ 2 + 3 = 4 * (q₀ * q₁ ^ f₁ * 3 ^ f₂) := by linarith
          have h2 : 2 * (q₀ * q₁ ^ c₁) = 3 ^ (2 * e₂ + 1) - 1 := by omega
          have h3 : q₁ ^ c₁' * (q₁ ^ m * ((2 * r + 1) ^ 2 + 3)) =
              2 * q₁ ^ f₁' * 3 ^ f₂ * (q₁ ^ m * (2 * (q₀ * q₁ ^ c₁))) := by
            rw [h1]
            have hpc : q₁ ^ m * q₁ ^ c₁' = q₁ ^ c₁ := by rw [← pow_add, ← hc₁_eq_m]
            have hpf' : q₁ ^ m * q₁ ^ f₁' = q₁ ^ f₁ := by rw [← pow_add, ← hf₁_eq_m]
            calc q₁ ^ c₁' * (q₁ ^ m * (4 * (q₀ * q₁ ^ f₁ * 3 ^ f₂)))
                = 4 * q₀ * (q₁ ^ m * q₁ ^ c₁') * q₁ ^ f₁ * 3 ^ f₂ := by ring
              _ = 4 * q₀ * q₁ ^ c₁ * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ := by rw [hpc, hpf']
              _ = 2 * q₁ ^ f₁' * 3 ^ f₂ * (q₁ ^ m * (2 * (q₀ * q₁ ^ c₁))) := by ring
          have h4 : 1 + 2 * (q₀ * q₁ ^ c₁) = 3 ^ (2 * e₂ + 1) := hgeom3
          dsimp only [X, Y, Z]
          rw [pow_add 3 (2 * e₂ + 1) f₂]
          nlinarith
        exact Nat.eq_of_mul_eq_mul_left hq1m_pos hmul_eq
      have hY_pos : 0 < Y := by dsimp only [Y]; positivity
      have hX_pos : 0 < X := Nat.mul_pos (pow_pos hq₁_p.pos _) (by positivity)
      have hY_lt6 : (Y : ℝ) < K0 ^ 6 := by
        dsimp only [Y]; push_cast
        have hc' := hq₁_pow_lt5 c₁' hc₁'_le
        have hf' := hq₁_pow_lt5 f₁' hf₁'_le
        have h3f : ((3 ^ f₂ : ℕ) : ℝ) ≤ 3 := by exact_mod_cast h3f₂_le3
        calc 3 * (q₁ : ℝ) ^ c₁' + 2 * (q₁ : ℝ) ^ f₁' * (3 : ℝ) ^ f₂
            ≤ 3 * (q₁ : ℝ) ^ c₁' + 6 * (q₁ : ℝ) ^ f₁' := by
              have : 2 * (q₁ : ℝ) ^ f₁' * (3 : ℝ) ^ f₂ ≤ 2 * (q₁ : ℝ) ^ f₁' * 3 := by
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast h3f₂_le3) (by positivity)
              linarith
          _ < 3 * K0 ^ 5 + 6 * K0 ^ 5 := by
              have h1 : (q₁ : ℝ) ^ c₁' < K0 ^ 5 := by exact_mod_cast hc'
              have h2 : (q₁ : ℝ) ^ f₁' < K0 ^ 5 := by exact_mod_cast hf'
              linarith
          _ = 9 * K0 ^ 5 := by ring
          _ < K0 * K0 ^ 5 := mul_lt_mul_of_pos_right (by linarith) (pow_pos hK_pos 5)
          _ = K0 ^ 6 := by rw [← pow_succ']
      have hrad_XYZ : radical (X * Y * Z) ≤ 6 * q₁ * (2 * r + 1) * Y := by
        have hpos : 0 < 6 * q₁ * (2 * r + 1) * Y :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq₁_p.pos) (by omega)) hY_pos
        refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_t26 hpos fun p hp hd ↦ ?_)
        rcases hp.dvd_mul.mp hd with hXY | hZ
        · rcases hp.dvd_mul.mp hXY with hX | hY'
          · rcases hp.dvd_mul.mp hX with hq1p | hsq
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) 6) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hsq) _) _
          · exact dvd_mul_of_dvd_right hY' _
        · rcases hp.dvd_mul.mp hZ with h2q | h3p
          · rcases hp.dvd_mul.mp h2q with h2 | hq1p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h2 (by decide : 2 ∣ 6)) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) 6) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (hp.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _) _) _
      have habc := abc_480_gcd_t26 K hABC hX_pos hY_pos hXYZ hrad_XYZ
      have hgcd_le_Y : Nat.gcd X Y ≤ Y := Nat.le_of_dvd hY_pos (Nat.gcd_dvd_right X Y)
      set y := 2 * r + 1
      have hy_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      have h6q1Y : ((6 * q₁ * Y : ℕ) : ℝ) < K0 ^ 8 := by
        push_cast
        calc (6 : ℝ) * (q₁ : ℝ) * (Y : ℝ) < K0 * K0 * K0 ^ 6 :=
              mul_lt_mul'' (mul_lt_mul'' (by linarith) hq₁_1 (by norm_num) hq₁_r.le) hY_lt6
                (mul_nonneg (by norm_num) hq₁_r.le) (Nat.cast_nonneg Y)
          _ = K0 ^ 8 := by ring
      have h479 : (y : ℝ) ^ 479 < K0 ^ 7208 := by
        have h1 : (y : ℝ) ^ 481 * (y : ℝ) ^ 479 < (y : ℝ) ^ 481 * K0 ^ 7208 := by
          calc (y : ℝ) ^ 481 * (y : ℝ) ^ 479 = ((y ^ 2 : ℕ) : ℝ) ^ 480 := by
                push_cast; rw [pow_add_eq_t26 (by decide : 481 + 479 = 960), pow_mul_eq_t26 (by decide : 2 * 480 = 960)]
            _ ≤ (Z : ℝ) ^ 480 := by
                have hle : y ^ 2 ≤ Z := by
                  have h1' : y ^ 2 ≤ X := Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos _)
                  omega
                exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) 480
            _ < (Nat.gcd X Y : ℝ) ^ 480 * K0 ^ 480 * ((6 * q₁ * y * Y : ℕ) : ℝ) ^ 481 := habc
            _ ≤ (Y : ℝ) ^ 480 * K0 ^ 480 * (((6 * q₁ * Y : ℕ) : ℝ) * (y : ℝ)) ^ 481 := by
                have hg : (Nat.gcd X Y : ℝ) ^ 480 ≤ (Y : ℝ) ^ 480 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hgcd_le_Y) 480
                have hrew : ((6 * q₁ * y * Y : ℕ) : ℝ) = ((6 * q₁ * Y : ℕ) : ℝ) * (y : ℝ) := by push_cast; ring
                rw [hrew]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (pow_nonneg hK_pos.le 480)) (by positivity)
            _ < (K0 ^ 6) ^ 480 * K0 ^ 480 * ((K0 ^ 8) ^ 481 * (y : ℝ) ^ 481) := by
                rw [mul_pow]
                exact mul_lt_mul''
                  (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hY_lt6 (Nat.cast_nonneg Y) (by decide)) (pow_pos hK_pos 480))
                  (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h6q1Y (by positivity) (by decide)) (pow_pos hy_r 481))
                  (by positivity) (by positivity)
            _ = (y : ℝ) ^ 481 * K0 ^ 7208 := by
                rw [pow_mul_eq_t26 (by decide : 6 * 480 = 2880), pow_mul_eq_t26 (by decide : 8 * 481 = 3848)]
                calc K0 ^ 2880 * K0 ^ 480 * (K0 ^ 3848 * (y : ℝ) ^ 481)
                    = (y : ℝ) ^ 481 * ((K0 ^ 2880 * K0 ^ 480) * K0 ^ 3848) := by ring
                  _ = (y : ℝ) ^ 481 * K0 ^ 7208 := by
                      rw [pow_add_eq_t26 (by decide : 2880 + 480 = 3360), pow_add_eq_t26 (by decide : 3360 + 3848 = 7208)]
        exact lt_of_mul_lt_mul_left h1 (pow_pos hy_r 481).le
      have hy_16 : (y : ℝ) < K0 ^ 16 :=
        lt_pow_of_pow_lt_pow_t26 hy_r.le hK1 (by decide : 0 < 479) h479 (by decide : 7208 ≤ 16 * 479)
      have hr_16 : (r : ℝ) < K0 ^ 16 := lt_of_le_of_lt (by exact_mod_cast (by omega : r ≤ y)) hy_16
      exact hrad_of_r_er 16 (by rw [her_1, pow_one]; exact hr_16) (by decide)
    · -- B4.2 & B4.3 shared elimination for er ≥ 2:
      have hgeomr := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er)
      rw [hσr_eq] at hgeomr
      obtain ⟨hr2, hhr2⟩ : ∃ hr2 : ℕ, r - 1 = 2 * hr2 := by
        obtain ⟨k, hk⟩ := hr_odd; exact ⟨k, by omega⟩
      have hhr2_pos : 0 < hr2 := by have := hr_p.two_le; omega
      set A := hr2 * q₁ ^ f₁' * 3 ^ (2 * e₂ + 1 + f₂)
      set B := q₁ ^ c₁' * r ^ (2 * er + 1)
      set U₁ := q₁ ^ c₁'
      set U₂ := hr2 * q₁ ^ f₁' * 3 ^ f₂
      have hAB_eq : A + U₁ = B + U₂ := by
        have hpos_m : 0 < 2 * q₁ ^ m := Nat.mul_pos (by decide) (pow_pos hq₁_p.pos m)
        have h2m : 2 * q₁ ^ m * (A + U₁) = 2 * q₁ ^ m * (B + U₂) := by
          have hpc : q₁ ^ m * q₁ ^ c₁' = q₁ ^ c₁ := by rw [← pow_add, ← hc₁_eq_m]
          have hpf' : q₁ ^ m * q₁ ^ f₁' = q₁ ^ f₁ := by rw [← pow_add, ← hf₁_eq_m]
          have h1 : (r - 1) * q₁ ^ f₁ * 3 ^ f₂ * (1 + 2 * (q₀ * q₁ ^ c₁)) =
              (r - 1) * q₁ ^ f₁ * 3 ^ f₂ * 3 ^ (2 * e₂ + 1) := congrArg _ hgeom3
          have h2 : 2 * q₁ ^ c₁ * (1 + (r - 1) * (q₀ * q₁ ^ f₁ * 3 ^ f₂)) =
              2 * q₁ ^ c₁ * r ^ (2 * er + 1) := congrArg _ hgeomr
          dsimp only [A, B, U₁, U₂]
          rw [pow_add 3 (2 * e₂ + 1) f₂]
          rw [hhr2] at h1 h2
          have h1' : 2 * hr2 * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ * (1 + 2 * (q₀ * (q₁ ^ m * q₁ ^ c₁'))) =
              2 * hr2 * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ * 3 ^ (2 * e₂ + 1) := by rwa [hpc, hpf']
          have h2' : 2 * (q₁ ^ m * q₁ ^ c₁') * (1 + 2 * hr2 * (q₀ * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂)) =
              2 * (q₁ ^ m * q₁ ^ c₁') * r ^ (2 * er + 1) := by rwa [hpc, hpf']
          have hdiff : q₁ ^ m * (2 * q₁ ^ m * (hr2 * q₁ ^ f₁' * (3 ^ (2 * e₂ + 1) * 3 ^ f₂) + q₁ ^ c₁')) =
              q₁ ^ m * (2 * q₁ ^ m * (q₁ ^ c₁' * r ^ (2 * er + 1) + hr2 * q₁ ^ f₁' * 3 ^ f₂)) := by linarith
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hq₁_p.pos m) hdiff
        exact Nat.eq_of_mul_eq_mul_left hpos_m h2m
      have hU_ne : U₁ ≠ U₂ := by
        intro heq
        have hAB : A = B := by omega
        have hmul : U₂ * 3 ^ (2 * e₂ + 1) = U₁ * r ^ (2 * er + 1) := by
          dsimp only [A, B, U₁, U₂] at hAB ⊢; rw [pow_add] at hAB; linarith
        rw [heq] at hmul
        have hpow_eq : 3 ^ (2 * e₂ + 1) = r ^ (2 * er + 1) :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hhr2_pos (pow_pos hq₁_p.pos _)) (pow_pos (by decide) _)) hmul
        have h3r : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (hpow_eq ▸ dvd_pow_self 3 (by omega))
        exact hne3r ((hr_p.eq_one_or_self_of_dvd 3 h3r).resolve_left (by decide))
      have hgcd_le : Nat.gcd A B ≤ q₁ ^ c₁' := by
        have hcop_r : Nat.Coprime A (r ^ (2 * er + 1)) := by
          have hc1 : Nat.Coprime hr2 r := by
            have h1' : Nat.Coprime (r - 1) r :=
              (Nat.coprime_self_sub_left (by have := hr_p.two_le; omega)).mpr (Nat.coprime_one_left r)
            rw [hhr2] at h1'; exact (Nat.coprime_mul_iff_left.mp h1').2
          have hc2 : Nat.Coprime q₁ r := (Nat.coprime_primes hq₁_p hr_p).mpr hne1r
          have hc3 : Nat.Coprime 3 r := (Nat.coprime_primes Nat.prime_three hr_p).mpr hne3r
          exact ((hc1.mul_left (hc2.pow_left _)).mul_left (hc3.pow_left _)).pow_right _
        have hgd : Nat.gcd A B ∣ q₁ ^ c₁' := by
          have hdB : Nat.gcd A B ∣ q₁ ^ c₁' * r ^ (2 * er + 1) := Nat.gcd_dvd_right A B
          have hcg : Nat.Coprime (Nat.gcd A B) (r ^ (2 * er + 1)) :=
            Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left A B) hcop_r
          exact hcg.dvd_of_dvd_mul_right hdB
        exact Nat.le_of_dvd (pow_pos hq₁_p.pos _) hgd
      -- In er = 2, f₂ = 0 (3 ∤ Φ₅); rad ≤ 3 * r^2 * q₁ * W
      have hf₂_0 : f₂ = 0 := by
        by_contra hne0
        have h3dvd : 3 ∣ σ 1 (r ^ 4) := by
          rw [show 4 = 2 * er by omega, hσr_eq]
          exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
        rw [sigma_one_prime_pow hr_p] at h3dvd
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h3dvd
        exact cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat.2.1 r (by convert h3dvd using 1; ring)
      have hW_bound : ∀ W : ℕ, 0 < W → W ≤ max U₁ U₂ →
          radical (A * B * W) ≤ 3 * r ^ 2 * q₁ * W := by
        intro W hW _
        have hpos : 0 < 3 * hr2 * r * q₁ * W :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hhr2_pos) hr_p.pos) hq₁_p.pos) hW
        have hd : radical (A * B * W) ∣ 3 * hr2 * r * q₁ * W := by
          refine radical_dvd_of_prime_dvd_t26 hpos fun p hp h ↦ ?_
          rcases hp.dvd_mul.mp h with hAB | hW'
          · rcases hp.dvd_mul.mp hAB with hA | hB
            · rcases hp.dvd_mul.mp hA with hhq | h3p
              · rcases hp.dvd_mul.mp hhq with hh | hq1p
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh 3) r) q₁) W
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) _) W
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h3p) _) _) _) _
            · rcases hp.dvd_mul.mp hB with hq1p | hrp
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) _) W
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hrp) _) q₁) W
          · exact dvd_mul_of_dvd_right hW' _
        calc radical (A * B * W) ≤ 3 * hr2 * r * q₁ * W := Nat.le_of_dvd hpos hd
          _ ≤ 3 * r * r * q₁ * W :=
              Nat.mul_le_mul_right W (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 3 (by omega : hr2 ≤ r))))
          _ = 3 * r ^ 2 * q₁ * W := by ring
      have hmax_U : ((max U₁ U₂ : ℕ) : ℝ) < (r : ℝ) * K0 ^ 5 := by
        rw [Nat.cast_max]
        refine max_lt ?_ ?_
        · calc ((U₁ : ℕ) : ℝ) < K0 ^ 5 := hq₁_pow_lt5 c₁' hc₁'_le
            _ ≤ (r : ℝ) * K0 ^ 5 := le_mul_of_one_le_left (by positivity) hr_ge1
        · dsimp only [U₂]; rw [hf₂_0, pow_zero, mul_one]; push_cast
          exact mul_lt_mul'' (by exact_mod_cast (by omega : hr2 < r)) (by exact_mod_cast hq₁_pow_lt5 f₁' hf₁'_le)
            (Nat.cast_nonneg _) (by positivity)
      have habc_r5 : (r : ℝ) ^ 2400 < K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3) ^ 481 := by
        rcases lt_or_gt_of_ne hU_ne with hlt | hgt
        · set W := U₂ - U₁
          have hW_pos : 0 < W := by omega
          have hW_le : W ≤ max U₁ U₂ := le_trans (by omega : W ≤ U₂) (le_max_right _ _)
          have hAWB : A + W = B := by omega
          have hrad := hW_bound W hW_pos hW_le
          rw [show A * B * W = A * W * B by ring] at hrad
          have habc := abc_480_gcd_t26 K hABC
            (Nat.mul_pos (Nat.mul_pos hhr2_pos (pow_pos hq₁_p.pos _)) (pow_pos (by decide) _))
            hW_pos hAWB hrad
          have hg_eq : Nat.gcd A W = Nat.gcd A B := by rw [← hAWB, Nat.gcd_add_self_left]
          have hg_lt : (Nat.gcd A W : ℝ) < K0 ^ 5 :=
            lt_of_le_of_lt (by exact_mod_cast (hg_eq ▸ hgcd_le)) (hq₁_pow_lt5 c₁' hc₁'_le)
          have hB_ge : r ^ 5 ≤ B := by
            dsimp only [B]; rw [her_2]
            exact Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos _)
          have hR_lt : ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) < K0 ^ 7 * (r : ℝ) ^ 3 := by
            have hW_r : (W : ℝ) < (r : ℝ) * K0 ^ 5 := lt_of_le_of_lt (by exact_mod_cast hW_le) hmax_U
            push_cast
            calc (3 : ℝ) * (r : ℝ) ^ 2 * (q₁ : ℝ) * (W : ℝ)
                = ((3 : ℝ) * (q₁ : ℝ) * (W : ℝ)) * (r : ℝ) ^ 2 := by ring
              _ < (K0 * K0 * ((r : ℝ) * K0 ^ 5)) * (r : ℝ) ^ 2 :=
                  mul_lt_mul_of_pos_right
                    (mul_lt_mul'' (mul_lt_mul'' (by linarith) hq₁_1 (by norm_num) hq₁_r.le) hW_r
                      (mul_nonneg (by norm_num) hq₁_r.le) (Nat.cast_nonneg W))
                    (pow_pos hr_r 2)
              _ = K0 ^ 7 * (r : ℝ) ^ 3 := by ring
          calc (r : ℝ) ^ 2400 = ((r ^ 5 : ℕ) : ℝ) ^ 480 := by push_cast; rw [pow_mul_eq_t26 (by decide)]
            _ ≤ (B : ℝ) ^ 480 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB_ge) 480
            _ < (Nat.gcd A W : ℝ) ^ 480 * K0 ^ 480 * ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) ^ 481 := habc
            _ < (K0 ^ 5) ^ 480 * K0 ^ 480 * (K0 ^ 7 * (r : ℝ) ^ 3) ^ 481 :=
                mul_lt_mul''
                  (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hg_lt (Nat.cast_nonneg _) (by decide)) (pow_pos hK_pos 480))
                  (pow_lt_pow_left₀ hR_lt (by positivity) (by decide))
                  (by positivity) (by positivity)
            _ = K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3) ^ 481 := by
                rw [pow_mul_eq_t26 (by decide : 5 * 480 = 2400), pow_add_eq_t26 (by decide : 2400 + 480 = 2880)]
        · set W := U₁ - U₂
          have hW_pos : 0 < W := by omega
          have hW_le : W ≤ max U₁ U₂ := le_trans (by omega : W ≤ U₁) (le_max_left _ _)
          have hBWA : B + W = A := by omega
          have hrad := hW_bound W hW_pos hW_le
          rw [show A * B * W = B * W * A by ring] at hrad
          have habc := abc_480_gcd_t26 K hABC
            (Nat.mul_pos (pow_pos hq₁_p.pos _) (pow_pos hr_p.pos _)) hW_pos hBWA hrad
          have hg_eq : Nat.gcd B W = Nat.gcd A B := by
            rw [Nat.gcd_comm A B, ← hBWA, Nat.gcd_add_self_left]
          have hg_lt : (Nat.gcd B W : ℝ) < K0 ^ 5 :=
            lt_of_le_of_lt (by exact_mod_cast (hg_eq ▸ hgcd_le)) (hq₁_pow_lt5 c₁' hc₁'_le)
          have hA_ge : r ^ 5 ≤ A := by
            have hB_ge : r ^ 5 ≤ B := by
              dsimp only [B]; rw [her_2]; exact Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos _)
            omega
          have hR_lt : ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) < K0 ^ 7 * (r : ℝ) ^ 3 := by
            have hW_r : (W : ℝ) < (r : ℝ) * K0 ^ 5 := lt_of_le_of_lt (by exact_mod_cast hW_le) hmax_U
            push_cast
            calc (3 : ℝ) * (r : ℝ) ^ 2 * (q₁ : ℝ) * (W : ℝ)
                = ((3 : ℝ) * (q₁ : ℝ) * (W : ℝ)) * (r : ℝ) ^ 2 := by ring
              _ < (K0 * K0 * ((r : ℝ) * K0 ^ 5)) * (r : ℝ) ^ 2 :=
                  mul_lt_mul_of_pos_right
                    (mul_lt_mul'' (mul_lt_mul'' (by linarith) hq₁_1 (by norm_num) hq₁_r.le) hW_r
                      (mul_nonneg (by norm_num) hq₁_r.le) (Nat.cast_nonneg W))
                    (pow_pos hr_r 2)
              _ = K0 ^ 7 * (r : ℝ) ^ 3 := by ring
          calc (r : ℝ) ^ 2400 = ((r ^ 5 : ℕ) : ℝ) ^ 480 := by push_cast; rw [pow_mul_eq_t26 (by decide)]
            _ ≤ (A : ℝ) ^ 480 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hA_ge) 480
            _ < (Nat.gcd B W : ℝ) ^ 480 * K0 ^ 480 * ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) ^ 481 := habc
            _ < (K0 ^ 5) ^ 480 * K0 ^ 480 * (K0 ^ 7 * (r : ℝ) ^ 3) ^ 481 :=
                mul_lt_mul''
                  (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hg_lt (Nat.cast_nonneg _) (by decide)) (pow_pos hK_pos 480))
                  (pow_lt_pow_left₀ hR_lt (by positivity) (by decide))
                  (by positivity) (by positivity)
            _ = K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3) ^ 481 := by
                rw [pow_mul_eq_t26 (by decide : 5 * 480 = 2400), pow_add_eq_t26 (by decide : 2400 + 480 = 2880)]
      have h957 : (r : ℝ) ^ 957 < K0 ^ 6247 := by
        have h1 : (r : ℝ) ^ 1443 * (r : ℝ) ^ 957 < (r : ℝ) ^ 1443 * K0 ^ 6247 := by
          calc (r : ℝ) ^ 1443 * (r : ℝ) ^ 957 = (r : ℝ) ^ 2400 := pow_add_eq_t26 (by decide)
            _ < K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3) ^ 481 := habc_r5
            _ = K0 ^ 2880 * (K0 ^ 3367 * (r : ℝ) ^ 1443) := by
                rw [mul_pow, pow_mul_eq_t26 (by decide : 7 * 481 = 3367), pow_mul_eq_t26 (by decide : 3 * 481 = 1443)]
            _ = (r : ℝ) ^ 1443 * K0 ^ 6247 := by
                calc K0 ^ 2880 * (K0 ^ 3367 * (r : ℝ) ^ 1443) = (r : ℝ) ^ 1443 * (K0 ^ 2880 * K0 ^ 3367) := by ring
                  _ = (r : ℝ) ^ 1443 * K0 ^ 6247 := by rw [pow_add_eq_t26 (by decide : 2880 + 3367 = 6247)]
        exact lt_of_mul_lt_mul_left h1 (pow_pos hr_r 1443).le
      have hr_7 : (r : ℝ) < K0 ^ 7 :=
        lt_pow_of_pow_lt_pow_t26 hr_r.le hK1 (by decide : 0 < 957) h957 (by decide : 6247 ≤ 7 * 957)
      have hre_14 : ((r ^ er : ℕ) : ℝ) < K0 ^ 14 := by
        rw [her_2]; push_cast
        calc (r : ℝ) ^ 2 < (K0 ^ 7) ^ 2 := pow_lt_pow_left₀ hr_7 hr_r.le (by decide)
          _ = K0 ^ 14 := pow_mul_eq_t26 (by decide)
      exact hrad_of_r_er 14 hre_14 (by decide)
    · -- B4.3: 3 ≤ er
      have hgeomr := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er)
      rw [hσr_eq] at hgeomr
      obtain ⟨hr2, hhr2⟩ : ∃ hr2 : ℕ, r - 1 = 2 * hr2 := by
        obtain ⟨k, hk⟩ := hr_odd; exact ⟨k, by omega⟩
      have hhr2_pos : 0 < hr2 := by have := hr_p.two_le; omega
      set A := hr2 * q₁ ^ f₁' * 3 ^ (2 * e₂ + 1 + f₂)
      set B := q₁ ^ c₁' * r ^ (2 * er + 1)
      set U₁ := q₁ ^ c₁'
      set U₂ := hr2 * q₁ ^ f₁' * 3 ^ f₂
      have hAB_eq : A + U₁ = B + U₂ := by
        have hpos_m : 0 < 2 * q₁ ^ m := Nat.mul_pos (by decide) (pow_pos hq₁_p.pos m)
        have h2m : 2 * q₁ ^ m * (A + U₁) = 2 * q₁ ^ m * (B + U₂) := by
          have hpc : q₁ ^ m * q₁ ^ c₁' = q₁ ^ c₁ := by rw [← pow_add, ← hc₁_eq_m]
          have hpf' : q₁ ^ m * q₁ ^ f₁' = q₁ ^ f₁ := by rw [← pow_add, ← hf₁_eq_m]
          have h1 : (r - 1) * q₁ ^ f₁ * 3 ^ f₂ * (1 + 2 * (q₀ * q₁ ^ c₁)) =
              (r - 1) * q₁ ^ f₁ * 3 ^ f₂ * 3 ^ (2 * e₂ + 1) := congrArg _ hgeom3
          have h2 : 2 * q₁ ^ c₁ * (1 + (r - 1) * (q₀ * q₁ ^ f₁ * 3 ^ f₂)) =
              2 * q₁ ^ c₁ * r ^ (2 * er + 1) := congrArg _ hgeomr
          dsimp only [A, B, U₁, U₂]
          rw [pow_add 3 (2 * e₂ + 1) f₂]
          rw [hhr2] at h1 h2
          have h1' : 2 * hr2 * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ * (1 + 2 * (q₀ * (q₁ ^ m * q₁ ^ c₁'))) =
              2 * hr2 * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ * 3 ^ (2 * e₂ + 1) := by rwa [hpc, hpf']
          have h2' : 2 * (q₁ ^ m * q₁ ^ c₁') * (1 + 2 * hr2 * (q₀ * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂)) =
              2 * (q₁ ^ m * q₁ ^ c₁') * r ^ (2 * er + 1) := by rwa [hpc, hpf']
          have hdiff : q₁ ^ m * (2 * q₁ ^ m * (hr2 * q₁ ^ f₁' * (3 ^ (2 * e₂ + 1) * 3 ^ f₂) + q₁ ^ c₁')) =
              q₁ ^ m * (2 * q₁ ^ m * (q₁ ^ c₁' * r ^ (2 * er + 1) + hr2 * q₁ ^ f₁' * 3 ^ f₂)) := by linarith
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hq₁_p.pos m) hdiff
        exact Nat.eq_of_mul_eq_mul_left hpos_m h2m
      have hU_ne : U₁ ≠ U₂ := by
        intro heq
        have hAB : A = B := by omega
        have hmul : U₂ * 3 ^ (2 * e₂ + 1) = U₁ * r ^ (2 * er + 1) := by
          dsimp only [A, B, U₁, U₂] at hAB ⊢; rw [pow_add] at hAB; linarith
        rw [heq] at hmul
        have hpow_eq : 3 ^ (2 * e₂ + 1) = r ^ (2 * er + 1) :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hhr2_pos (pow_pos hq₁_p.pos _)) (pow_pos (by decide) _)) hmul
        have h3r : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (hpow_eq ▸ dvd_pow_self 3 (by omega))
        exact hne3r ((hr_p.eq_one_or_self_of_dvd 3 h3r).resolve_left (by decide))
      have hgcd_le : Nat.gcd A B ≤ q₁ ^ c₁' := by
        have hcop_r : Nat.Coprime A (r ^ (2 * er + 1)) := by
          have hc1 : Nat.Coprime hr2 r := by
            have h1' : Nat.Coprime (r - 1) r :=
              (Nat.coprime_self_sub_left (by have := hr_p.two_le; omega)).mpr (Nat.coprime_one_left r)
            rw [hhr2] at h1'; exact (Nat.coprime_mul_iff_left.mp h1').2
          have hc2 : Nat.Coprime q₁ r := (Nat.coprime_primes hq₁_p hr_p).mpr hne1r
          have hc3 : Nat.Coprime 3 r := (Nat.coprime_primes Nat.prime_three hr_p).mpr hne3r
          exact ((hc1.mul_left (hc2.pow_left _)).mul_left (hc3.pow_left _)).pow_right _
        have hgd : Nat.gcd A B ∣ q₁ ^ c₁' :=
          (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left A B) hcop_r).dvd_of_dvd_mul_right (Nat.gcd_dvd_right A B)
        exact Nat.le_of_dvd (pow_pos hq₁_p.pos _) hgd
      have h3f2_sq : (3 ^ f₂) ^ 2 < 2 * r ^ (2 * er) * q₁ ^ c₁ := by
        have h1' : q₀ * 3 ^ f₂ < 2 * r ^ (2 * er) := by
          have hle : q₀ * 3 ^ f₂ ≤ q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
            have : 1 ≤ q₁ ^ f₁ := pow_pos hq₁_p.pos f₁; nlinarith
          exact lt_of_le_of_lt (hσr_eq ▸ hle) (sigma_prime_pow_lt_two_pow_t26 hr_p)
        have h2' : 3 ^ f₂ < q₀ * q₁ ^ c₁ := by
          have h3p : 3 ^ f₂ ≤ 3 ^ (2 * e₂) := Nat.pow_le_pow_right (by decide) hf₂_le
          have h3lt : 3 * 3 ^ (2 * e₂) = 1 + 2 * (q₀ * q₁ ^ c₁) := by rw [← pow_succ', hgeom3]
          have hq0_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; omega
          have : 1 ≤ q₁ ^ c₁ := pow_pos hq₁_p.pos c₁; nlinarith
        have hmul : q₀ * (3 ^ f₂) ^ 2 < q₀ * (2 * r ^ (2 * er) * q₁ ^ c₁) := by
          calc q₀ * (3 ^ f₂) ^ 2 = (q₀ * 3 ^ f₂) * 3 ^ f₂ := by ring
            _ < (2 * r ^ (2 * er)) * (q₀ * q₁ ^ c₁) := Nat.mul_lt_mul'' h1' h2'
            _ = q₀ * (2 * r ^ (2 * er) * q₁ ^ c₁) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmax_U : ((max U₁ U₂ : ℕ) : ℝ) < (r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂ := by
        rw [Nat.cast_max]
        have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ f₂ := one_le_pow₀ (by norm_num)
        refine max_lt ?_ ?_
        · calc ((U₁ : ℕ) : ℝ) < K0 ^ 5 := hq₁_pow_lt5 c₁' hc₁'_le
            _ ≤ (r : ℝ) * K0 ^ 5 := le_mul_of_one_le_left (by positivity) hr_ge1
            _ ≤ (r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂ := le_mul_of_one_le_right (by positivity) h3ge1
        · dsimp only [U₂]; push_cast
          exact mul_lt_mul_of_pos_right
            (mul_lt_mul'' (by exact_mod_cast (by omega : hr2 < r)) (by exact_mod_cast hq₁_pow_lt5 f₁' hf₁'_le)
              (Nat.cast_nonneg _) (by positivity))
            (pow_pos (by norm_num) f₂)
      have hW_bound : ∀ W : ℕ, 0 < W → radical (A * B * W) ≤ 3 * r ^ 2 * q₁ * W := by
        intro W hW
        have hpos : 0 < 3 * hr2 * r * q₁ * W :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hhr2_pos) hr_p.pos) hq₁_p.pos) hW
        have hd : radical (A * B * W) ∣ 3 * hr2 * r * q₁ * W := by
          refine radical_dvd_of_prime_dvd_t26 hpos fun p hp h ↦ ?_
          rcases hp.dvd_mul.mp h with hAB | hW'
          · rcases hp.dvd_mul.mp hAB with hA | hB
            · rcases hp.dvd_mul.mp hA with hhq | h3p
              · rcases hp.dvd_mul.mp hhq with hh | hq1p
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh 3) r) q₁) W
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) _) W
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h3p) _) _) _) _
            · rcases hp.dvd_mul.mp hB with hq1p | hrp
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) _) W
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hrp) _) q₁) W
          · exact dvd_mul_of_dvd_right hW' _
        calc radical (A * B * W) ≤ 3 * hr2 * r * q₁ * W := Nat.le_of_dvd hpos hd
          _ ≤ 3 * r * r * q₁ * W :=
              Nat.mul_le_mul_right W (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 3 (by omega : hr2 ≤ r))))
          _ = 3 * r ^ 2 * q₁ * W := by ring
      have habc_rer : ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481 := by
        rcases lt_or_gt_of_ne hU_ne with hlt | hgt
        · set W := U₂ - U₁
          have hW_pos : 0 < W := by omega
          have hW_le : W ≤ max U₁ U₂ := le_trans (by omega : W ≤ U₂) (le_max_right _ _)
          have hAWB : A + W = B := by omega
          have hrad := hW_bound W hW_pos
          rw [show A * B * W = A * W * B by ring] at hrad
          have habc := abc_480_gcd_t26 K hABC
            (Nat.mul_pos (Nat.mul_pos hhr2_pos (pow_pos hq₁_p.pos _)) (pow_pos (by decide) _))
            hW_pos hAWB hrad
          have hg_lt : (Nat.gcd A W : ℝ) < K0 ^ 5 :=
            lt_of_le_of_lt (by exact_mod_cast ((by rw [← hAWB, Nat.gcd_add_self_left] : Nat.gcd A W = Nat.gcd A B) ▸ hgcd_le))
              (hq₁_pow_lt5 c₁' hc₁'_le)
          have hB_ge : r ^ (2 * er + 1) ≤ B := Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos _)
          have hR_lt : ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) < K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂ := by
            have hW_r : (W : ℝ) < (r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂ := lt_of_le_of_lt (by exact_mod_cast hW_le) hmax_U
            push_cast
            calc (3 : ℝ) * (r : ℝ) ^ 2 * (q₁ : ℝ) * (W : ℝ)
                = ((3 : ℝ) * (q₁ : ℝ) * (W : ℝ)) * (r : ℝ) ^ 2 := by ring
              _ < (K0 * K0 * ((r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂)) * (r : ℝ) ^ 2 :=
                  mul_lt_mul_of_pos_right
                    (mul_lt_mul'' (mul_lt_mul'' (by linarith) hq₁_1 (by norm_num) hq₁_r.le) hW_r
                      (mul_nonneg (by norm_num) hq₁_r.le) (Nat.cast_nonneg W))
                    (pow_pos hr_r 2)
              _ = K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂ := by ring
          calc ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 ≤ (B : ℝ) ^ 480 :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB_ge) 480
            _ < (Nat.gcd A W : ℝ) ^ 480 * K0 ^ 480 * ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) ^ 481 := habc
            _ < (K0 ^ 5) ^ 480 * K0 ^ 480 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481 :=
                mul_lt_mul''
                  (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hg_lt (Nat.cast_nonneg _) (by decide)) (pow_pos hK_pos 480))
                  (pow_lt_pow_left₀ hR_lt (by positivity) (by decide))
                  (by positivity) (by positivity)
            _ = K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481 := by
                rw [pow_mul_eq_t26 (by decide : 5 * 480 = 2400), pow_add_eq_t26 (by decide : 2400 + 480 = 2880)]
        · set W := U₁ - U₂
          have hW_pos : 0 < W := by omega
          have hW_le : W ≤ max U₁ U₂ := le_trans (by omega : W ≤ U₁) (le_max_left _ _)
          have hBWA : B + W = A := by omega
          have hrad := hW_bound W hW_pos
          rw [show A * B * W = B * W * A by ring] at hrad
          have habc := abc_480_gcd_t26 K hABC
            (Nat.mul_pos (pow_pos hq₁_p.pos _) (pow_pos hr_p.pos _)) hW_pos hBWA hrad
          have hg_lt : (Nat.gcd B W : ℝ) < K0 ^ 5 :=
            lt_of_le_of_lt (by exact_mod_cast ((by rw [Nat.gcd_comm A B, ← hBWA, Nat.gcd_add_self_left] : Nat.gcd B W = Nat.gcd A B) ▸ hgcd_le))
              (hq₁_pow_lt5 c₁' hc₁'_le)
          have hA_ge : r ^ (2 * er + 1) ≤ A := by
            have hB_ge : r ^ (2 * er + 1) ≤ B := Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos _)
            omega
          have hR_lt : ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) < K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂ := by
            have hW_r : (W : ℝ) < (r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂ := lt_of_le_of_lt (by exact_mod_cast hW_le) hmax_U
            push_cast
            calc (3 : ℝ) * (r : ℝ) ^ 2 * (q₁ : ℝ) * (W : ℝ)
                = ((3 : ℝ) * (q₁ : ℝ) * (W : ℝ)) * (r : ℝ) ^ 2 := by ring
              _ < (K0 * K0 * ((r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂)) * (r : ℝ) ^ 2 :=
                  mul_lt_mul_of_pos_right
                    (mul_lt_mul'' (mul_lt_mul'' (by linarith) hq₁_1 (by norm_num) hq₁_r.le) hW_r
                      (mul_nonneg (by norm_num) hq₁_r.le) (Nat.cast_nonneg W))
                    (pow_pos hr_r 2)
              _ = K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂ := by ring
          calc ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 ≤ (A : ℝ) ^ 480 :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hA_ge) 480
            _ < (Nat.gcd B W : ℝ) ^ 480 * K0 ^ 480 * ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) ^ 481 := habc
            _ < (K0 ^ 5) ^ 480 * K0 ^ 480 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481 :=
                mul_lt_mul''
                  (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hg_lt (Nat.cast_nonneg _) (by decide)) (pow_pos hK_pos 480))
                  (pow_lt_pow_left₀ hR_lt (by positivity) (by decide))
                  (by positivity) (by positivity)
            _ = K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481 := by
                rw [pow_mul_eq_t26 (by decide : 5 * 480 = 2400), pow_add_eq_t26 (by decide : 2400 + 480 = 2880)]
      have hsq := pow_lt_pow_left₀ habc_rer (by positivity) (by decide : 2 ≠ 0)
      have h3f2_r : ((3 : ℝ) ^ f₂) ^ 2 < K0 ^ 6 * (r : ℝ) ^ (2 * er) := by
        have h1 : ((3 : ℝ) ^ f₂) ^ 2 < 2 * (r : ℝ) ^ (2 * er) * ((q₁ ^ c₁ : ℕ) : ℝ) := by exact_mod_cast h3f2_sq
        have h2 : 2 * ((q₁ ^ c₁ : ℕ) : ℝ) < K0 ^ 6 := by
          calc (2 : ℝ) * ((q₁ ^ c₁ : ℕ) : ℝ) < K0 * K0 ^ 5 :=
                mul_lt_mul'' (by linarith) (hq₁_pow_lt5 c₁ hc₁_le) (by norm_num) (by positivity)
            _ = K0 ^ 6 := by rw [← pow_succ']
        calc ((3 : ℝ) ^ f₂) ^ 2 < (2 * ((q₁ ^ c₁ : ℕ) : ℝ)) * (r : ℝ) ^ (2 * er) := by linarith
          _ < K0 ^ 6 * (r : ℝ) ^ (2 * er) := mul_lt_mul_of_pos_right h2 (pow_pos hr_r _)
      have hR2 : (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 2 < K0 ^ 20 * (r : ℝ) ^ (2 * er + 6) := by
        calc (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 2
            = K0 ^ 14 * (r : ℝ) ^ 6 * ((3 : ℝ) ^ f₂) ^ 2 := by ring
          _ < K0 ^ 14 * (r : ℝ) ^ 6 * (K0 ^ 6 * (r : ℝ) ^ (2 * er)) :=
              mul_lt_mul_of_pos_left h3f2_r (mul_pos (pow_pos hK_pos 14) (pow_pos hr_r 6))
          _ = K0 ^ 20 * (r : ℝ) ^ (2 * er + 6) := by
              rw [pow_add (r : ℝ) (2 * er) 6]; ring
      have hmain : (r : ℝ) ^ (958 * er - 1926) < K0 ^ 15380 := by
        have hL : (((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480) ^ 2 =
            (r : ℝ) ^ (962 * er + 2886) * (r : ℝ) ^ (958 * er - 1926) := by
          push_cast; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
        have hR : (K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481) ^ 2 <
            (r : ℝ) ^ (962 * er + 2886) * K0 ^ 15380 := by
          rw [mul_pow, pow_mul_eq_t26 (by decide : 2880 * 2 = 5760), ← pow_mul, mul_comm 481 2, pow_mul]
          calc K0 ^ 5760 * ((K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 2) ^ 481
              < K0 ^ 5760 * (K0 ^ 20 * (r : ℝ) ^ (2 * er + 6)) ^ 481 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR2 (by positivity) (by decide)) (pow_pos hK_pos 5760)
            _ = K0 ^ 5760 * (K0 ^ 9620 * (r : ℝ) ^ (962 * er + 2886)) := by
                rw [mul_pow, pow_mul_eq_t26 (by decide : 20 * 481 = 9620), ← pow_mul,
                  show (2 * er + 6) * 481 = 962 * er + 2886 by ring]
            _ = (r : ℝ) ^ (962 * er + 2886) * K0 ^ 15380 := by
                calc K0 ^ 5760 * (K0 ^ 9620 * (r : ℝ) ^ (962 * er + 2886))
                    = (r : ℝ) ^ (962 * er + 2886) * (K0 ^ 5760 * K0 ^ 9620) := by ring
                  _ = (r : ℝ) ^ (962 * er + 2886) * K0 ^ 15380 := by
                      rw [pow_add_eq_t26 (by decide : 5760 + 9620 = 15380)]
        exact lt_of_mul_lt_mul_left (lt_trans (hL ▸ hsq) hR) (pow_pos hr_r _).le
      have h316 : ((r ^ er : ℕ) : ℝ) ^ 316 < K0 ^ 15380 := by
        calc ((r ^ er : ℕ) : ℝ) ^ 316 = (r : ℝ) ^ (316 * er) := by push_cast; rw [← pow_mul, mul_comm]
          _ ≤ (r : ℝ) ^ (958 * er - 1926) := pow_le_pow_right₀ hr_ge1 (by omega)
          _ < K0 ^ 15380 := hmain
      exact hrad_of_r_er 49
        (lt_pow_of_pow_lt_pow_t26 (by positivity) hK1 (by decide : 0 < 316) h316 (by decide : 15380 ≤ 49 * 316))
        (by decide)

/-! ### Pont maître `AssemblyStatusV10` (ZERO coût `R`/`B`) & Anti-*spoof* -/

/-- **[V10 Bridge — paramétré par Part A (`g = 1 ∨ q₀ % 3 = 2`)]** :
Démontre la compatibilité exacte avec `AssemblyStatusV10.lean` (`ResLockCOmegaGe3G1V10` &
`ResLockCOmegaGe3GGt1V10`) à coût **NUL** sur `R` et `B` (`M₄₈₀ ^ 745 ≤ R` déjà présent). -/
theorem assembly_v10_e0_one_omega_three_bridge_of_partA
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hPartA : ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      P.α = 1 → omega P.index = 3 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → P.m.factorization q₀ = 1 →
      (eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 3 = 2) →
      (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107)
    (R K_d M M₄₈₀ : ℕ)
    (hM₄₈₀ : max (K (1 / (480 : ℝ))) 1 ≤ (M₄₈₀ : ℝ))
    (hR : M₄₈₀ ^ 745 ≤ R)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockCOmegaGe3G1V10 R K_d M n P q₀ →
      (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
      (omega P.index = 3 → 2 ≤ P.m.factorization q₀)) ∧
    (ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ →
      omega P.index = 3 → P.m.factorization q₀ = 1 →
      q₀ % 3 = 1 ∧ 3 ∣ eulerGeneratorCofactor P q₀ ∧ 3 ∈ P.index.primeFactors ∧
      (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0 ∧
      (∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧ q₁ ≠ 3 ∧
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1) ∧
      (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 1) := by
  have hK10 := ten_lt_K_480_t26 K hABC
  have hM1 : (1 : ℝ) ≤ (M₄₈₀ : ℝ) := le_trans (le_max_right _ _) hM₄₈₀
  have hK107_le_R : K (1 / (480 : ℝ)) ^ 107 ≤ (R : ℝ) := by
    calc K (1 / (480 : ℝ)) ^ 107 ≤ (max (K (1 / (480 : ℝ))) 1) ^ 107 :=
          pow_le_pow_left₀ (by linarith) (le_max_left _ _) 107
      _ ≤ (M₄₈₀ : ℝ) ^ 107 := pow_le_pow_left₀ (by positivity) hM₄₈₀ 107
      _ ≤ (M₄₈₀ : ℝ) ^ 745 := pow_le_pow_right₀ hM1 (by decide)
      _ = ((M₄₈₀ ^ 745 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (R : ℝ) := by exact_mod_cast hR
  refine ⟨fun hG1 ↦ ?_, fun hGt1 hω3 he0 ↦ ?_⟩
  · have hv5 : ResLockCOmegaGe3G1V5 R K_d M n P q₀ := hG1.1.1.1.1.1
    have hα1 : P.α = 1 := hv5.1
    have hRlt : R < radical P.index := hv5.2.2.1
    have hω_ge3 : 3 ≤ omega P.index := hv5.2.2.2.1
    have hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
    have hg1 : eulerGeneratorCofactor P q₀ = 1 := hv5.2.2.2.2.2.2.2.2.2.2.1
    have hcontra : omega P.index = 3 → P.m.factorization q₀ = 1 → False := fun hω3 he0 ↦ by
      have hrad := hPartA hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 (Or.inl hg1)
      have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
      linarith
    refine ⟨fun he0 ↦ by by_contra hlt; exact hcontra (by omega) he0, fun hω3 ↦ ?_⟩
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have he_ge1 : 1 ≤ P.m.factorization q₀ :=
      (hq₀_p.dvd_iff_one_le_factorization (m_pos_t26 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
    by_contra hlt2; exact hcontra hω3 (by omega)
  · have hv5 : ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ := hGt1.1.1.1.1.1
    have hα1 : P.α = 1 := hv5.1
    have hRlt : R < radical P.index := hv5.2.2.1
    have hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
    have hg_gt1 : 1 < eulerGeneratorCofactor P q₀ := hv5.2.2.2.2.2.2.2.2.2.2.1
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hne3 : q₀ ≠ 3 := fun h3 ↦ by
      have hg1 := (alpha_one_e0_one_all_g_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0).2.2.2.2 h3
      omega
    have hmod_ne2 : q₀ % 3 ≠ 2 := fun h2 ↦ by
      have hrad := hPartA hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 (Or.inr h2)
      have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
      linarith
    have hq₀_mod3 : q₀ % 3 = 1 := by
      have h3nd : ¬ 3 ∣ q₀ := fun h3 ↦ hne3 ((hq₀_p.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm
      have : q₀ % 3 ≠ 0 := fun hz ↦ h3nd (Nat.dvd_of_mod_eq_zero hz)
      omega
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
    have hpg : eulerGeneratorCofactor P q₀ * P.p = q₀ ^ 2 + q₀ + 1 := by
      have h := hstruct.2.1
      rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
      linarith
    have h3_dvd_g : 3 ∣ eulerGeneratorCofactor P q₀ := by
      have h3_phi : 3 ∣ q₀ ^ 2 + q₀ + 1 := by
        apply Nat.dvd_of_mod_eq_zero
        have hm : (q₀ ^ 2 + q₀ + 1) % 3 = ((q₀ % 3) ^ 2 + (q₀ % 3) + 1) % 3 := by
          simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [hm, hq₀_mod3]; decide
      rw [← hpg] at h3_phi
      rcases Nat.prime_three.dvd_mul.mp h3_phi with hg3 | hp3
      · exact hg3
      · exfalso
        have hp_eq3 : P.p = 3 := (P.hp_prime.eq_one_or_self_of_dvd 3 hp3).resolve_left (by decide) |>.symm
        have := P.hp4; omega
    have h3_d : 3 ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_trans h3_dvd_g hstruct.2.2.2.2.2.1, (index_pos_t26 P).ne'⟩
    have hq₀_d : q₀ ∈ P.index.primeFactors := by
      have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
      exact Nat.mem_primeFactors.mpr
        ⟨hq₀_p, (hq₀_p.dvd_iff_one_le_factorization (index_pos_t26 P).ne').mpr (by omega), (index_pos_t26 P).ne'⟩
    have hcard_er : ((P.index.primeFactors.erase q₀).erase 3).card = 1 := by
      have h3_er : 3 ∈ P.index.primeFactors.erase q₀ := Finset.mem_erase.mpr ⟨hne3.symm, h3_d⟩
      rw [Finset.card_erase_of_mem h3_er, Finset.card_erase_of_mem hq₀_d]
      unfold omega at hω3; omega
    obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hq₁_mem_er : q₁ ∈ (P.index.primeFactors.erase q₀).erase 3 := by rw [hq₁_eq]; simp
    have hne13 : q₁ ≠ 3 := (Finset.mem_erase.mp hq₁_mem_er).1
    have hq₁_er0 : q₁ ∈ P.index.primeFactors.erase q₀ := (Finset.mem_erase.mp hq₁_mem_er).2
    have hne10 : q₁ ≠ q₀ := (Finset.mem_erase.mp hq₁_er0).1
    have hq₁_d : q₁ ∈ P.index.primeFactors := (Finset.mem_erase.mp hq₁_er0).2
    have hpf : P.index.primeFactors = {q₀, q₁, 3} := by
      have h3_er : 3 ∈ P.index.primeFactors.erase q₀ := Finset.mem_erase.mpr ⟨hne3.symm, h3_d⟩
      have h1 : P.index.primeFactors.erase q₀ = insert 3 {q₁} := by
        rw [← hq₁_eq, Finset.insert_erase h3_er]
      rw [← Finset.insert_erase hq₀_d, h1]
      ext x; simp [or_comm]
    have hB5 : (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0 ∧
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 ∧
        (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
          (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 1 := by
      by_contra hnot_B5
      have hrad := alpha_one_omega_three_e0_one_mod3_eq1_four_splits_n480_abc K hABC hodd hperf P
        hα1 hq₀_m hp_dvd he0 hpf hne10.symm hne3 hne13 hnot_B5
      have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
      linarith
    exact ⟨hq₀_mod3, h3_dvd_g, h3_d, hB5.1, ⟨q₁, hq₁_d, hne10, hne13, hB5.2.1⟩, hB5.2.2⟩

theorem descartesSpoof_t26_v10_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (31 ^ 2 + 31 + 1 = 3 * 331 ∧ ¬ Nat.Prime 993) ∧
    (Nat.Prime 13 ∧ Nat.Prime 61 ∧ 61 % 3 = 1 ∧ 13 ^ 2 + 13 + 1 = 3 * 61 ∧ 2 * 13 + 1 = 3 ^ 3 ∧ 4 * 61 = 3 ^ 5 + 1) ∧
    (Nat.Prime 11 ∧ σ 1 (3 ^ 4) = 11 ^ 2) := by
  have hsp := descartesSpoof_assembly_status_v10_filter.1.1.1.1.1
  refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1⟩,
    ⟨by decide, by norm_num⟩,
    ⟨by norm_num, by norm_num, by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num, by rw [sigma_one_prime_pow Nat.prime_three]; decide⟩⟩

#print axioms alpha_one_e0_one_all_g_pure_v_val_sum_le_one
#print axioms cyclotomic_phi3_phi5_phi7_phi9_and_q2_31_pure_nat
#print axioms alpha_one_omega_three_e0_one_mod3_eq1_four_splits_n480_abc
#print axioms assembly_v10_e0_one_omega_three_bridge_of_partA
#print axioms descartesSpoof_t26_v10_filter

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
