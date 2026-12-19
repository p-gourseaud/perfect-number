#!/usr/bin/env python3
"""
Sprint 39 Track B — Full End-to-End Read-Only Lean v4.37.0 Probe for T24:
  OmegaIndexLeTwoComplete.lean
Runs `lake env lean --stdin -DwarningAsError=true` (strictly read-only, ZERO `lake build`,
ZERO modification to any `.lean` file in the repository).

Verifies:
  - 1 `@[expose] def` (`pureVPreimagesValSum`, `rfl`-tested)
  - 10 public theorems (`Blocs 1 -> 4`, 0 sorry, 0 instance, 0 Poly = 0):
      1. `half_eq_reciprocity_phi3_dvd_pure_nat` (100% Nat, incl. quadratic discriminant `(3*q0-2)^2-16`)
      2. `pure_v_product_miracle_and_verrou_c_dominance` (100% Nat + EffectiveABC, Verrou C >= 92% at N=24)
      3. `alpha_ge_five_omega_index_le_two_sB_one_abc_bound` (sB = 1 at N = 6, covers omega(d) <= 1 & sB=1)
      4. `alpha_ge_five_omega_index_eq_two_k_ge_five_abc_bound` (3 <= sB, 9 <= alpha at N = 96: p^alpha < K(1/96)^166)
      5. `alpha_five_omega_index_eq_two_abc_bound` (3 <= sB, alpha = 5 at N = 96: p < K(1/96)^12, p^5 < K(1/96)^60)
      6. `alpha_ge_five_omega_index_le_two_rad_and_n_bound` (100% of 5 <= alpha, omega(d) <= 2 -> rad(d) & n bounded)
      7. `omega_index_le_two_complete_finite_of_abc` (MASTER: 100% of ALL odd perfect with omega(d) <= 2, ALL alpha >= 1,
          BOTH Verrou B & C, 4 variants EffectiveABC / ABC / NTermABC / BakerExplicitABC, ZERO Poly = 0!)
      8. `lock_b_alpha_five_p_mod_three_eq_two_split_miracle_abc` (Split-Miracle alpha=5, p%3=2: s0 at N=24, S_uv & 4 <= |S_p| at N=96)
      9. `assembly_v8_omega_index_ge_three_and_verrou_c_bridge` (Bridge onto AssemblyStatusV8: 3 <= omega(d) on ALL 6 locks,
          Verrou C >= 92% dominance at zero B cost, e0=1 quadratic discriminant kill on ResLockCOmegaGe3G1V8, 4 <= |S_p| on p%3=2)
     10. `descartesSpoof_and_omega_index_le_two_filter` (100% Nat anti-spoof & exact witnesses)
  - 10/10 `#print axioms` strictly in `{propext, Classical.choice, Quot.sound}`
"""

import subprocess
import sys
import time

LEAN_T24_FULL = r'''module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV8

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.DrisNarrowBandABC
import Strategy.Proofs.LockBAlphaFiveAndPadicTight
import Strategy.Proofs.LockBAlphaFiveJointRadical
import Strategy.Proofs.LockBFactorization
import Strategy.Proofs.LockBGeneralAlphaDeep
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.LockCOmegaTwoComplete
import Strategy.Proofs.MultiComponentABC
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds

public section

namespace T24OmegaIndexLeTwoProbe

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Définition transparente (`@[expose]`) & auxiliaires privés (`_o2c`) -/

/-- Somme des valuations `P.p`-adiques de `σ(r ^ (2 * e_r))` sur les facteurs premiers
`r ∈ P.m.primeFactors \ P.index.primeFactors` (les premiers « pur-`v` », i.e. `r ∤ P.s * P.u`). -/
@[expose] def pureVPreimagesValSum {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
    (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p

private theorem m_pos_o2c {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_o2c {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem sigma_pp_pos_o2c {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem sigma_m_sq_prod_o2c {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_o2c P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem factorization_prod_apply_o2c (S : Finset ℕ) (f : ℕ → ℕ)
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
    rw [Nat.factorization_mul hfa hfs, Finsupp.add_apply,
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]

private theorem sum_val_m_pf_eq_alpha_o2c {n : ℕ} (P : OddPerfectParams n) :
    (∑ r ∈ P.m.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) = P.α := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hcop_pd : Nat.Coprime P.p P.index := (P.hcop.pow_right 2).coprime_dvd_right hd_dvd_m2
  have hfact_lhs : (σ 1 (P.m ^ 2)).factorization P.p = P.α := by
    rw [hσ_eq, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (index_pos_o2c P).ne',
      Finsupp.add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_same]
    have hndvd : ¬ P.p ∣ P.index := P.hp_prime.coprime_iff_not_dvd.mp hcop_pd
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  rw [← hfact_lhs, sigma_m_sq_prod_o2c P]
  exact (factorization_prod_apply_o2c P.m.primeFactors
    (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r)))
    (fun r hr ↦ (sigma_pp_pos_o2c (Nat.prime_of_mem_primeFactors hr) _).ne') P.p).symm

private theorem product_miracle_subset_o2c {n : ℕ} (P : OddPerfectParams n)
    (T : Finset ℕ) (hT : T ⊆ P.m.primeFactors) :
    P.p ^ (∑ q ∈ T, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) <
      2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2 := by
  set R : Finset ℕ := P.m.primeFactors \ T
  have hdisj : Disjoint T R := disjoint_sdiff
  have hunion : T ∪ R = P.m.primeFactors := Finset.union_sdiff_of_subset hT
  have hm_pos : 0 < P.m := m_pos_o2c P
  have hσ_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
    have hσp_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
      rw [sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
      have hpos : 0 < ∑ i ∈ Finset.range P.α, P.p ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i)
          ⟨0, Finset.mem_range.mpr (by have := P.hα4; omega)⟩
      omega
    have hσ_mul : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * P.p ^ P.α * P.m ^ 2 := by
      rw [P.hsigma_p, P.hsigma_m]
      dsimp only [OddPerfectParams.m]
      ring
    have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_prod_o2c P]
      exact Finset.prod_pos fun q hq ↦ sigma_pp_pos_o2c (Nat.prime_of_mem_primeFactors hq) _
    nlinarith
  have hm_prod : ∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q = P.m :=
    Nat.prod_factorization_pow_eq_self hm_pos.ne'
  have hσ_split : σ 1 (P.m ^ 2) =
      (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) *
      (∏ q ∈ R, σ 1 (q ^ (2 * P.m.factorization q))) := by
    rw [sigma_m_sq_prod_o2c P, ← hunion, Finset.prod_union hdisj]
  have hm_split : P.m = (∏ q ∈ T, q ^ P.m.factorization q) * (∏ q ∈ R, q ^ P.m.factorization q) := by
    rw [← hm_prod, ← hunion, Finset.prod_union hdisj]
  have hR_le : (∏ q ∈ R, q ^ P.m.factorization q) ^ 2 ≤
      ∏ q ∈ R, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod' fun q hq ↦ ?_
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq)
    rw [← pow_mul, mul_comm (P.m.factorization q) 2, sigma_one_prime_pow hq_p, Finset.sum_range_succ]
    omega
  have hR_pos : 0 < (∏ q ∈ R, q ^ P.m.factorization q) ^ 2 := by
    refine pow_pos (Finset.prod_pos fun q hq ↦ ?_) 2
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq)).pos _
  have hT_lt : ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) <
      2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2 := by
    have hmul_lt : (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) *
          (∏ q ∈ R, q ^ P.m.factorization q) ^ 2 <
        (2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2) *
          (∏ q ∈ R, q ^ P.m.factorization q) ^ 2 := by
      calc (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) *
              (∏ q ∈ R, q ^ P.m.factorization q) ^ 2
          ≤ (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) *
              (∏ q ∈ R, σ 1 (q ^ (2 * P.m.factorization q))) :=
            Nat.mul_le_mul_left _ hR_le
        _ = σ 1 (P.m ^ 2) := hσ_split.symm
        _ < 2 * P.m ^ 2 := hσ_lt
        _ = (2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2) *
              (∏ q ∈ R, q ^ P.m.factorization q) ^ 2 := by rw [hm_split, mul_pow]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hpdvd : P.p ^ (∑ q ∈ T, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ∣
      ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q _ ↦ Nat.ordProj_dvd _ P.p
  have hT_pos : 0 < ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) :=
    Finset.prod_pos fun q hq ↦ sigma_pp_pos_o2c (Nat.prime_of_mem_primeFactors (hT hq)) _
  exact lt_of_le_of_lt (Nat.le_of_dvd hT_pos hpdvd) hT_lt

private theorem radical_dvd_of_prime_dvd_o2c {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ∣ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
          Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ ?_
          have hne : M.factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
          exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact dvd_trans hdvd hself

private theorem abc_nat_pow_o2c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (N : ℕ) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hcop : Nat.Coprime a b) (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) hε_pos
  have habc_ineq := hbound a b c ha hb habc hcop
  have hrad_rpow : (radical (a * b * c) : ℝ) ^ (1 + 1 / (N : ℝ)) ≤ (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) (by positivity)
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_ineq (mul_le_mul_of_nonneg_left hrad_rpow hK_pos.le)
  have hpow := pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg _) hN.ne'
  have hR_pow : (K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N =
      K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
    rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg R)]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hN_pos.ne']
    rw [hexp, Real.rpow_natCast]
  rwa [hR_pow] at hpow

private theorem lt_pow_of_pow_lt_pow_o2c {x M : ℝ} {a b E : ℕ}
    (hM1 : 1 ≤ M) (ha : 0 < a) (hlt : x ^ a < M ^ b) (hbe : b ≤ E * a) :
    x < M ^ E := by
  have h1 : x ^ a < (M ^ E) ^ a := by
    calc x ^ a < M ^ b := hlt
      _ ≤ M ^ (E * a) := pow_le_pow_right₀ hM1 hbe
      _ = (M ^ E) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (pow_nonneg (by linarith) E) h1

private theorem sigma_prime_pow_dvd_index_mul_o2c {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [← hσ_eq, sigma_m_sq_prod_o2c P]
  exact Finset.dvd_prod_of_mem _ hq

private theorem not_dvd_sigma_self_o2c {q e : ℕ} (hq : q.Prime) : ¬ q ∣ σ 1 (q ^ e) := by
  intro hdvd
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq_pow : q ∣ q ^ (e + 1) := dvd_pow_self q (Nat.succ_ne_zero e)
  have hq_mul : q ∣ (q - 1) * σ 1 (q ^ e) := dvd_mul_of_dvd_right hdvd (q - 1)
  have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp (hgeom.symm ▸ hq_pow)
  exact hq.not_dvd_one hq_one

private theorem sigma_prime_pow_lt_two_pow_o2c {q e : ℕ} (hq : q.Prime) :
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

private theorem pow_lt_sigma_prime_pow_o2c {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hpos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem prime_of_omega_eq_one_squarefree_o2c {s : ℕ} (hs3 : 3 ≤ s) (hs_sf : Squarefree s)
    (hω : omega s = 1) : s.Prime := by
  unfold omega at hω
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hω
  have hq_in : q ∈ s.primeFactors := by rw [hq_eq]; exact Finset.mem_singleton_self q
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_in
  have hfact_le1 : s.factorization q ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ s.factorization q := by omega
    have hq2 : q ^ 2 ∣ s := (hq_p.pow_dvd_iff_le_factorization (by omega)).mpr h2
    rw [sq] at hq2
    exact hq_p.not_isUnit (hs_sf q hq2)
  have hfact_ge1 : 1 ≤ s.factorization q :=
    (hq_p.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hq_in)
  have hs_eq : s = q := by
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : s ≠ 0)
    rw [hq_eq, Finset.prod_singleton, show s.factorization q = 1 by omega, pow_one] at hprod
    exact hprod.symm
  rwa [hs_eq]

private theorem prime_component_abc_two_primes_o2c
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q q' : ℕ} (P : OddPerfectParams n)
    (hpf : P.index.primeFactors = {q, q'}) (hne : q ≠ q')
    (N : ℕ) (hN : 1 ≤ N) :
    let e := P.m.factorization q
    1 ≤ e ∧
    (q : ℝ) ^ ((2 * e + 1) * N) <
      K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (P.p : ℝ) * (q' : ℝ)) ^ (N + 1) ∧
    (¬ q' ∣ σ 1 (q ^ (2 * e)) →
      (q : ℝ) ^ ((2 * e + 1) * N) <
        K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (P.p : ℝ)) ^ (N + 1)) := by
  intro e
  have hq_d : q ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq'_d : q' ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_d
  have hq'_p : q'.Prime := Nat.prime_of_mem_primeFactors hq'_d
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m_dvd : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq_d) hd_dvd_m2)
  have hq_m : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_p, hq_m_dvd, (m_pos_o2c P).ne'⟩
  have he1 : 1 ≤ e := (hq_p.dvd_iff_one_le_factorization (m_pos_o2c P).ne').mp hq_m_dvd
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_pp_pos_o2c hq_p _
  have hσ_dvd : σ 1 (q ^ (2 * e)) ∣ P.p ^ P.α * P.index := sigma_prime_pow_dvd_index_mul_o2c P hq_m
  have hgeom : 1 + (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq_p (2 * e)
  have hq_ge2 : 2 ≤ q := hq_p.two_le
  have hb_pos : 0 < (q - 1) * σ 1 (q ^ (2 * e)) := Nat.mul_pos (by omega) hσ_pos
  have hrad_full : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤
      q ^ 2 * P.p * q' := by
    have hMpos : 0 < q * (q - 1) * P.p * q' :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq_p.pos (by omega)) P.hp_prime.pos) hq'_p.pos
    have hdvd : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ∣
        q * (q - 1) * P.p * q' := by
      refine radical_dvd_of_prime_dvd_o2c hMpos fun r hr hr_d ↦ ?_
      rw [one_mul] at hr_d
      rcases hr.dvd_mul.mp hr_d with hrb | hrq
      · rcases hr.dvd_mul.mp hrb with hrq1 | hrσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq1 q) P.p) q'
        · have hr_pd := dvd_trans hrσ hσ_dvd
          rcases hr.dvd_mul.mp hr_pd with hrp | hrd
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) _) q'
          · have hr_in : r ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr, hrd, (index_pos_o2c P).ne'⟩
            rw [hpf] at hr_in
            rcases Finset.mem_insert.mp hr_in with rfl | hrq'
            · exact absurd hrσ (not_dvd_sigma_self_o2c hq_p)
            · rw [Finset.mem_singleton.mp hrq']
              exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hrq) (q - 1)) P.p) q'
    have hle1 := Nat.le_of_dvd hMpos hdvd
    have hle2 : q * (q - 1) * P.p * q' ≤ q ^ 2 * P.p * q' := by
      have : q * (q - 1) ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
      exact Nat.mul_le_mul_right q' (Nat.mul_le_mul_right P.p this)
    exact le_trans hle1 hle2
  have habc_full := abc_nat_pow_o2c K hABC N Nat.zero_lt_one hb_pos hgeom
    (Nat.coprime_one_left _) hrad_full hN
  refine ⟨he1, ?_, ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_mul, ← pow_mul] using habc_full
  · intro hnq'
    have hrad_noq' : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤
        q ^ 2 * P.p := by
      have hMpos : 0 < q * (q - 1) * P.p :=
        Nat.mul_pos (Nat.mul_pos hq_p.pos (by omega)) P.hp_prime.pos
      have hdvd : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ∣
          q * (q - 1) * P.p := by
        refine radical_dvd_of_prime_dvd_o2c hMpos fun r hr hr_d ↦ ?_
        rw [one_mul] at hr_d
        rcases hr.dvd_mul.mp hr_d with hrb | hrq
        · rcases hr.dvd_mul.mp hrb with hrq1 | hrσ
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq1 q) P.p
          · have hr_pd := dvd_trans hrσ hσ_dvd
            rcases hr.dvd_mul.mp hr_pd with hrp | hrd
            · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) _
            · have hr_in : r ∈ P.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hr, hrd, (index_pos_o2c P).ne'⟩
              rw [hpf] at hr_in
              rcases Finset.mem_insert.mp hr_in with rfl | hrq'
              · exact absurd hrσ (not_dvd_sigma_self_o2c hq_p)
              · rw [Finset.mem_singleton.mp hrq'] at hrσ
                exact absurd hrσ hnq'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hrq) (q - 1)) P.p
      have hle1 := Nat.le_of_dvd hMpos hdvd
      have hle2 : q * (q - 1) * P.p ≤ q ^ 2 * P.p := by
        have : q * (q - 1) ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
        exact Nat.mul_le_mul_right P.p this
      exact le_trans hle1 hle2
    have habc_noq' := abc_nat_pow_o2c K hABC N Nat.zero_lt_one hb_pos hgeom
      (Nat.coprime_one_left _) hrad_noq' hN
    simpa only [Nat.cast_pow, Nat.cast_mul, ← pow_mul] using habc_noq'

/-! ### Bloc 1 — Outils `100 % ℕ` (Réciprocité Demi-Équations, Miracle Produit `S_{pure-v}` & Discriminant Quadratique) -/

/-- **[Bloc 1 — Thm 1 (`100 % ℕ` : Réciprocité Demi-Équations & Discriminant Quadratique)]** :
1. `2 * D * q = p ^ k + 1` et `p ^ a ∣ q ^ 2 + q + 1` (`a ≤ k`, `p` premier impair)
   ⇒ `p ^ a ∣ 4 * D ^ 2 + 2 * D + 1` et `p ^ a ≤ 7 * D ^ 2` ;
2. `(p - 1) * D * q = p ^ k - 1` et `p ^ a ∣ q ^ 2 + q + 1` (`a ≤ k`, `5 ≤ p`, `Nat.Coprime p D`)
   ⇒ `p ^ a ∣ (p - 1) ^ 2 * D ^ 2 - (p - 1) * D + 1` et `p ^ a < p ^ 2 * D ^ 2` ;
3. `D * q = p ^ 2 + p + 1 ∨ D * q = p ^ 2 - p + 1` et `p ∣ q ^ 2 + q + 1` (`Nat.Coprime p D`)
   ⇒ `p ∣ D ^ 2 + D + 1` et `p ≤ 3 * D ^ 2` ;
4. **Discriminant quadratique `(3 * q₀ - 2) ^ 2 - 16`** : pour tout premier impair `q₀` et tout
   impair `q ∣ q₀ ^ 2 + q₀ + 2`, on a **`¬ (q₀ ^ 2 ∣ q ^ 2 + q + 1)`**. -/
theorem half_eq_reciprocity_phi3_dvd_pure_nat :
    (∀ p k a D q : ℕ, p.Prime → 3 ≤ p → 1 ≤ D → a ≤ k →
      2 * D * q = p ^ k + 1 → p ^ a ∣ q ^ 2 + q + 1 →
      p ^ a ∣ 4 * D ^ 2 + 2 * D + 1 ∧ p ^ a ≤ 7 * D ^ 2) ∧
    (∀ p k a D q : ℕ, p.Prime → 5 ≤ p → 1 ≤ D → 1 ≤ k → a ≤ k →
      Nat.Coprime p D → (p - 1) * D * q = p ^ k - 1 → p ^ a ∣ q ^ 2 + q + 1 →
      p ^ a ∣ (p - 1) ^ 2 * D ^ 2 - (p - 1) * D + 1 ∧ p ^ a < p ^ 2 * D ^ 2) ∧
    (∀ p D q : ℕ, p.Prime → 5 ≤ p → 1 ≤ D → Nat.Coprime p D →
      (D * q = p ^ 2 + p + 1 ∨ D * q = p ^ 2 - p + 1) → p ∣ q ^ 2 + q + 1 →
      p ∣ D ^ 2 + D + 1 ∧ p ≤ 3 * D ^ 2) ∧
    (∀ q₀ q : ℕ, q₀.Prime → Odd q₀ → Odd q → q ∣ q₀ ^ 2 + q₀ + 2 →
      ¬ (q₀ ^ 2 ∣ q ^ 2 + q + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p k a D q hp hp3 hD1 hak hEq hdvd
    have hcop_2D : Nat.Coprime (p ^ a) ((2 * D) ^ 2) := by
      have hcop_p2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have := Nat.le_of_dvd (by decide) h; omega
      have hcop_pD : Nat.Coprime p D := hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have hp_pk : p ∣ p ^ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · omega
          · exact dvd_pow_self p hk.ne'
        have hp_lhs : p ∣ 2 * D * q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2) q
        rw [hEq] at hp_lhs
        exact hp.not_dvd_one ((Nat.dvd_add_right hp_pk).mp hp_lhs)
      exact ((hcop_p2.mul_right hcop_pD).pow_left a).pow_right 2
    have hmul_dvd : p ^ a ∣ (2 * D) ^ 2 * (q ^ 2 + q + 1) := dvd_mul_of_dvd_right hdvd _
    have hid : (2 * D) ^ 2 * (q ^ 2 + q + 1) =
        p ^ k * (p ^ k + 2 * D + 2) + (4 * D ^ 2 + 2 * D + 1) := by
      have h1 : (2 * D) ^ 2 * (q ^ 2 + q + 1) =
          (2 * D * q) ^ 2 + 2 * D * (2 * D * q) + 4 * D ^ 2 := by ring
      rw [h1, hEq]; ring
    rw [hid] at hmul_dvd
    have hpa_pk : p ^ a ∣ p ^ k * (p ^ k + 2 * D + 2) :=
      dvd_mul_of_dvd_left (pow_dvd_pow p hak) _
    have hpa_rem : p ^ a ∣ 4 * D ^ 2 + 2 * D + 1 := (Nat.dvd_add_right hpa_pk).mp hmul_dvd
    refine ⟨hpa_rem, ?_⟩
    have hle := Nat.le_of_dvd (by positivity) hpa_rem
    nlinarith
  · intro p k a D q hp hp5 hD1 hk1 hak hcop_pD hEq hdvd
    have hpa_mul : p ^ a ∣ ((p - 1) * D) ^ 2 * (q ^ 2 + q + 1) := dvd_mul_of_dvd_right hdvd _
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have h1le_p : 1 ≤ p := by omega
    have hsub_le : (p - 1) * D ≤ (p - 1) ^ 2 * D ^ 2 := by
      have : 1 ≤ (p - 1) * D := by nlinarith
      nlinarith
    have hidZ : (((p - 1) * D : ℕ) : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
        ((p : ℤ) ^ k) * ((p : ℤ) ^ k + ((p - 1 : ℕ) : ℤ) * (D : ℤ) - 2) +
          ((((p - 1) ^ 2 * D ^ 2 - (p - 1) * D + 1 : ℕ) : ℤ)) := by
      have hEqZ : ((p - 1 : ℕ) : ℤ) * (D : ℤ) * (q : ℤ) = (p : ℤ) ^ k - 1 := by
        zify [hpk1] at hEq; exact hEq
      have h1 : (((p - 1) * D : ℕ) : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
          (((p - 1 : ℕ) : ℤ) * (D : ℤ) * (q : ℤ)) ^ 2 +
            ((p - 1 : ℕ) : ℤ) * (D : ℤ) * (((p - 1 : ℕ) : ℤ) * (D : ℤ) * (q : ℤ)) +
            (((p - 1 : ℕ) : ℤ) * (D : ℤ)) ^ 2 := by push_cast; ring
      rw [h1, hEqZ]
      zify [hsub_le]; ring
    have hpa_remZ : ((p ^ a : ℕ) : ℤ) ∣ (((p - 1) ^ 2 * D ^ 2 - (p - 1) * D + 1 : ℕ) : ℤ) := by
      have hmulZ : ((p ^ a : ℕ) : ℤ) ∣
          (((p - 1) * D : ℕ) : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
        exact_mod_cast hpa_mul
      rw [hidZ] at hmulZ
      have hpk_dvd : ((p ^ a : ℕ) : ℤ) ∣
          ((p : ℤ) ^ k) * ((p : ℤ) ^ k + ((p - 1 : ℕ) : ℤ) * (D : ℤ) - 2) := by
        have : p ^ a ∣ p ^ k := pow_dvd_pow p hak
        exact dvd_mul_of_dvd_left (by exact_mod_cast this) _
      exact (Int.dvd_add_right hpk_dvd).mp hmulZ
    have hpa_rem : p ^ a ∣ (p - 1) ^ 2 * D ^ 2 - (p - 1) * D + 1 := by
      exact_mod_cast hpa_remZ
    refine ⟨hpa_rem, ?_⟩
    have hpos : 0 < (p - 1) ^ 2 * D ^ 2 - (p - 1) * D + 1 := by omega
    have hle := Nat.le_of_dvd hpos hpa_rem
    have hlt : (p - 1) ^ 2 * D ^ 2 - (p - 1) * D + 1 < p ^ 2 * D ^ 2 := by
      zify [hsub_le, h1le_p]; nlinarith
    exact lt_of_le_of_lt hle hlt
  · intro p D q hp hp5 hD1 hcop hEq hdvd
    have hmul : p ∣ D ^ 2 * (q ^ 2 + q + 1) := dvd_mul_of_dvd_right hdvd _
    have hrem : p ∣ D ^ 2 + D + 1 := by
      rcases hEq with hEq1 | hEq2
      · have hid : D ^ 2 * (q ^ 2 + q + 1) =
            p * (p ^ 3 + 2 * p ^ 2 + 3 * p + 2 + D * (p + 1)) + (D ^ 2 + D + 1) := by
          have h1 : D ^ 2 * (q ^ 2 + q + 1) = (D * q) ^ 2 + D * (D * q) + D ^ 2 := by ring
          rw [h1, hEq1]; ring
        rw [hid] at hmul
        exact (Nat.dvd_add_right (dvd_mul_right p _)).mp hmul
      · have hp_le_p2 : p ≤ p ^ 2 := by nlinarith
        have hEqZ : (D : ℤ) * (q : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) + 1 := by
          zify [hp_le_p2] at hEq2; exact hEq2
        have hidZ : (D : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
            (p : ℤ) * ((p : ℤ) ^ 3 - 2 * (p : ℤ) ^ 2 + 3 * (p : ℤ) - 2 + (D : ℤ) * ((p : ℤ) - 1)) +
              ((D : ℤ) ^ 2 + (D : ℤ) + 1) := by
          have h1 : (D : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
              ((D : ℤ) * (q : ℤ)) ^ 2 + (D : ℤ) * ((D : ℤ) * (q : ℤ)) + (D : ℤ) ^ 2 := by ring
          rw [h1, hEqZ]; ring
        have hmulZ : (p : ℤ) ∣ (D : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by exact_mod_cast hmul
        rw [hidZ] at hmulZ
        have hremZ : (p : ℤ) ∣ (D : ℤ) ^ 2 + (D : ℤ) + 1 :=
          (Int.dvd_add_right (dvd_mul_right (p : ℤ) _)).mp hmulZ
        exact_mod_cast hremZ
    refine ⟨hrem, ?_⟩
    have hle := Nat.le_of_dvd (by positivity) hrem
    nlinarith
  · intro q₀ q hq₀ hq₀_odd hq_odd hq_dvd hq₀2_dvd
    have hq₀3 : 3 ≤ q₀ := by have := hq₀.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
    have hq1 : 1 ≤ q := by have := Nat.odd_iff.mp hq_odd; omega
    by_cases hlt : q < q₀
    · have h1 : q ^ 2 + q + 1 < q₀ ^ 2 := by nlinarith
      have h2 : q₀ ^ 2 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hq₀2_dvd
      omega
    · by_cases heq : q = q₀
      · rw [heq] at hq₀2_dvd
        have hq₀_dvd : q₀ ∣ q₀ ^ 2 + q₀ + 1 := dvd_trans (dvd_pow_self q₀ (by decide)) hq₀2_dvd
        have hq₀_1 : q₀ ∣ 1 := (Nat.dvd_add_right (show q₀ ∣ q₀ ^ 2 + q₀ from
          ⟨q₀ + 1, by ring⟩)).mp hq₀_dvd
        exact hq₀.not_dvd_one hq₀_1
      · have hq_gt : q₀ < q := by omega
        have heven : 2 ∣ q₀ ^ 2 + q₀ + 2 := by
          obtain ⟨t, ht⟩ := hq₀_odd
          refine ⟨2 * t ^ 2 + 3 * t + 2, ?_⟩; rw [ht]; ring
        have hcop_2q : Nat.Coprime 2 q := by
          rw [Nat.coprime_two_left]; exact hq_odd
        have h2q_dvd : 2 * q ∣ q₀ ^ 2 + q₀ + 2 := hcop_2q.mul_dvd_of_dvd_of_dvd heven hq_dvd
        obtain ⟨k, hk_eq⟩ := h2q_dvd
        have hk_pos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · rw [mul_zero] at hk_eq; omega
          · exact hpos
        have h2k_le : 2 * k ≤ q₀ - 1 := by
          have h1 : (2 * k) * q = q₀ ^ 2 + q₀ + 2 := by linarith
          have h2 : (2 * k) * (q₀ + 1) ≤ q₀ ^ 2 + q₀ + 2 := by nlinarith
          have h3 : 2 * k ≤ q₀ := by nlinarith
          have hne : 2 * k ≠ q₀ := fun h ↦ by
            have := Nat.odd_iff.mp hq₀_odd; omega
          omega
        have hmul_dvd : q₀ ^ 2 ∣ (2 * k) ^ 2 * (q ^ 2 + q + 1) := dvd_mul_of_dvd_right hq₀2_dvd _
        have hid : (2 * k) ^ 2 * (q ^ 2 + q + 1) =
            q₀ ^ 2 * (q₀ ^ 2 + 2 * q₀ + 2 * k + 5) + ((2 * k + 4) * q₀ + 4 * (k ^ 2 + k + 1)) := by
          have h1 : (2 * k) ^ 2 * (q ^ 2 + q + 1) =
              (2 * q * k) ^ 2 + 2 * k * (2 * q * k) + 4 * k ^ 2 := by ring
          rw [h1, ← hk_eq]; ring
        rw [hid] at hmul_dvd
        have hrem : q₀ ^ 2 ∣ (2 * k + 4) * q₀ + 4 * (k ^ 2 + k + 1) :=
          (Nat.dvd_add_right (dvd_mul_right (q₀ ^ 2) _)).mp hmul_dvd
        have hq₀_4kk : q₀ ∣ 4 * (k ^ 2 + k + 1) := by
          have h1 : q₀ ∣ (2 * k + 4) * q₀ + 4 * (k ^ 2 + k + 1) :=
            dvd_trans (dvd_pow_self q₀ (by decide)) hrem
          exact (Nat.dvd_add_right (dvd_mul_left q₀ _)).mp h1
        have hcop_q0_4 : Nat.Coprime q₀ 4 := by
          have : Nat.Coprime q₀ 2 := by rw [Nat.coprime_two_right]; exact hq₀_odd
          simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using this.pow_right 2
        have hq₀_kk : q₀ ∣ k ^ 2 + k + 1 := hcop_q0_4.dvd_of_dvd_mul_left hq₀_4kk
        obtain ⟨m, hm_eq⟩ := hq₀_kk
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · rw [mul_zero] at hm_eq; omega
          · exact hpos
        have hq₀_lin : q₀ ∣ 2 * k + 4 + 4 * m := by
          have hsub : (2 * k + 4) * q₀ + 4 * (k ^ 2 + k + 1) = q₀ * (2 * k + 4 + 4 * m) := by
            rw [hm_eq]; ring
          rw [hsub] at hrem
          obtain ⟨t, ht⟩ := hrem
          refine ⟨t, ?_⟩
          have hne0 : q₀ ≠ 0 := by omega
          apply mul_left_cancel₀ hne0
          calc q₀ * (2 * k + 4 + 4 * m) = q₀ ^ 2 * t := ht
            _ = q₀ * (q₀ * t) := by ring
        obtain ⟨c, hc_eq⟩ := hq₀_lin
        have hc_even : 2 ∣ c := by
          have h2_lhs : 2 ∣ q₀ * c := by rw [← hc_eq]; exact ⟨k + 2 + 2 * m, by ring⟩
          have hcop2 : Nat.Coprime 2 q₀ := by rw [Nat.coprime_two_left]; exact hq₀_odd
          exact hcop2.dvd_of_dvd_mul_left h2_lhs
        have h4m_lt : 4 * m * q₀ ≤ q₀ ^ 2 + 3 := by
          have h1 : 4 * (k ^ 2 + k + 1) = (2 * k) ^ 2 + 2 * (2 * k) + 4 := by ring
          have h2 : (2 * k) ^ 2 + 2 * (2 * k) + 4 ≤ (q₀ - 1) ^ 2 + 2 * (q₀ - 1) + 4 := by nlinarith
          have h3 : (q₀ - 1) ^ 2 + 2 * (q₀ - 1) + 4 = q₀ ^ 2 + 3 := by
            zify [(by omega : 1 ≤ q₀)]; ring
          linarith
        have hq₀_c_lt : q₀ * c < 3 * q₀ := by
          by_cases hq₀7 : q₀ ≤ 7
          · have : q₀ = 3 ∨ q₀ = 5 ∨ q₀ = 7 := by
              have := Nat.odd_iff.mp hq₀_odd; omega
            rcases this with rfl | rfl | rfl <;> nlinarith
          · have : 4 * m ≤ q₀ := by nlinarith
            nlinarith
        have hc_eq2 : c = 2 := by
          have hc_pos : 1 ≤ c := by
            rcases Nat.eq_zero_or_pos c with rfl | hpos
            · rw [mul_zero] at hc_eq; omega
            · exact hpos
          have hc_lt3 : c < 3 := by nlinarith
          omega
        rw [hc_eq2] at hc_eq
        have hsq_eq : (4 * k + q₀ + 2) ^ 2 + 16 = (3 * q₀ - 2) ^ 2 := by
          have h1 : 4 * (k ^ 2 + k + 1) = (2 * q₀ - (2 * k + 4)) * q₀ := by
            zify [(by omega : 2 * k + 4 ≤ 2 * q₀)]
            have hmZ : (k : ℤ) ^ 2 + (k : ℤ) + 1 = (q₀ : ℤ) * (m : ℤ) := by exact_mod_cast hm_eq
            have hcZ : (2 * (k : ℤ) + 4) + 4 * (m : ℤ) = (q₀ : ℤ) * 2 := by exact_mod_cast hc_eq
            nlinarith
          zify [(by omega : 2 ≤ 3 * q₀), (by omega : 2 * k + 4 ≤ 2 * q₀)] at h1 ⊢
          nlinarith
        have hdiff_16 : (3 * q₀ - 2 - (4 * k + q₀ + 2)) * (3 * q₀ - 2 + (4 * k + q₀ + 2)) = 16 := by
          have hle_ab : 4 * k + q₀ + 2 ≤ 3 * q₀ - 2 := by nlinarith
          zify [hle_ab, (by omega : 2 ≤ 3 * q₀)]
          have hsqZ : ((4 * k + q₀ + 2 : ℕ) : ℤ) ^ 2 + 16 = ((3 * q₀ - 2 : ℕ) : ℤ) ^ 2 := by
            exact_mod_cast hsq_eq
          zify [(by omega : 2 ≤ 3 * q₀)] at hsqZ
          nlinarith
        have hsum_le16 : 3 * q₀ - 2 + (4 * k + q₀ + 2) ≤ 16 := by
          have hpos1 : 0 < 3 * q₀ - 2 - (4 * k + q₀ + 2) := by
            by_contra h0
            have hz : 3 * q₀ - 2 - (4 * k + q₀ + 2) = 0 := by omega
            rw [hz, zero_mul] at hdiff_16; omega
          nlinarith
        have hq₀3_only : q₀ = 3 := by omega
        subst hq₀3_only
        omega

/-- **[Bloc 1 — Thm 2 (`100 % ℕ` + `EffectiveABC` : Miracle Produit `S_{pure-v}` & Dominance Verrou C)]** :
1. **`100 % ℕ` (valable pour TOUT `P`, Verrou B ET Verrou C !)** :
   `P.p ^ pureVPreimagesValSum P < 2 * P.v ^ 2` et
   `pureVPreimagesValSum P + ∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * e_r))).factorization P.p = P.α` ;
2. Sous `5 ≤ P.α` et `EffectiveABCConjectureStmt K` (`1 ≤ N`),
   `(4 : ℝ) ^ (2 * (N + 1)) * (P.p : ℝ) ^ ((N + 1) * pureVPreimagesValSum P) < 2 ^ (N + 1) * K (1 / N) ^ (2 * N) * (P.p : ℝ) ^ (2 * (P.α + N + 2))` ;
3. Spécialisation **`N = 24`** (coût nul sur `B`) : si `K (1 / 24) ^ 48 ≤ (P.p : ℝ)`, alors
   `25 * pureVPreimagesValSum P ≤ 2 * P.α + 52` (`≥ 92 %` de `P.p ^ P.α` provient de `P.index.primeFactors`
   même en Verrou C `P.p ^ P.α < P.m` !), et à `P.α = 5` : `pureVPreimagesValSum P ≤ 2`
   (et si `3 ≤ pureVPreimagesValSum P` à `P.α = 5`, alors `(P.p : ℝ) < K (1 / 24) ^ 4` et `(P.p : ℝ) < K (1 / 96) ^ 3`). -/
theorem pure_v_product_miracle_and_verrou_c_dominance
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) :
    (P.p ^ pureVPreimagesValSum P < 2 * P.v ^ 2 ∧
      pureVPreimagesValSum P +
        (∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) =
        P.α) ∧
    (5 ≤ P.α → ∀ N : ℕ, 1 ≤ N →
      (4 : ℝ) ^ (2 * (N + 1)) * (P.p : ℝ) ^ ((N + 1) * pureVPreimagesValSum P) <
        (2 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * (P.α + N + 2))) ∧
    (5 ≤ P.α → K (1 / 24) ^ 48 ≤ (P.p : ℝ) →
      25 * pureVPreimagesValSum P ≤ 2 * P.α + 52 ∧
      23 * P.α ≤ 25 * (∑ r ∈ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) + 52) ∧
    (P.α = 5 → 3 ≤ pureVPreimagesValSum P →
      (P.p : ℝ) < K (1 / 24) ^ 4 ∧ (P.p : ℝ) < K (1 / 96) ^ 3) := by
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := by
    intro r hr
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hd_m2 : P.index ∣ P.m ^ 2 :=
      ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    exact Nat.mem_primeFactors.mpr
      ⟨hr_p, hr_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hr) hd_m2), (m_pos_o2c P).ne'⟩
  have hsum_eq : pureVPreimagesValSum P +
      (∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) = P.α := by
    unfold pureVPreimagesValSum
    rw [Finset.sum_sdiff hd_sub_m]
    exact sum_val_m_pf_eq_alpha_o2c P
  have hprod_dvd_v : ∏ r ∈ P.m.primeFactors \ P.index.primeFactors, r ^ P.m.factorization r ∣ P.v := by
    have hsub_v : P.m.primeFactors \ P.index.primeFactors ⊆ P.v.primeFactors := by
      intro r hr
      rcases Finset.mem_sdiff.mp hr with ⟨hr_m, hr_nd⟩
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
      have hr_ns : ¬ r ∣ P.s := fun hs ↦ hr_nd (Nat.mem_primeFactors.mpr
        ⟨hr_p, dvd_mul_of_dvd_left hs (P.u ^ 2), (index_pos_o2c P).ne'⟩)
      have hr_nu : ¬ r ∣ P.u := fun hu ↦ hr_nd (Nat.mem_primeFactors.mpr
        ⟨hr_p, dvd_mul_of_dvd_right (dvd_pow hu (by decide)) P.s, (index_pos_o2c P).ne'⟩)
      have hr_v : r ∣ P.v := by
        have hm_dvd : r ∣ P.s * P.u * P.v := Nat.dvd_of_mem_primeFactors hr_m
        exact (hr_p.dvd_mul.mp hm_dvd).resolve_left fun hsu ↦
          (hr_p.dvd_mul.mp hsu).elim hr_ns hr_nu
      exact Nat.mem_primeFactors.mpr ⟨hr_p, hr_v, P.hv_pos.ne'⟩
    have hfeq : ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
        P.m.factorization r = P.v.factorization r := by
      intro r hr
      rcases Finset.mem_sdiff.mp hr with ⟨hr_m, hr_nd⟩
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
      have hr_ns : ¬ r ∣ P.s := fun hs ↦ hr_nd (Nat.mem_primeFactors.mpr
        ⟨hr_p, dvd_mul_of_dvd_left hs (P.u ^ 2), (index_pos_o2c P).ne'⟩)
      have hr_nu : ¬ r ∣ P.u := fun hu ↦ hr_nd (Nat.mem_primeFactors.mpr
        ⟨hr_p, dvd_mul_of_dvd_right (dvd_pow hu (by decide)) P.s, (index_pos_o2c P).ne'⟩)
      have hfm : P.m.factorization r = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
        dsimp only [OddPerfectParams.m]
        rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
          Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', Finsupp.add_apply, Finsupp.add_apply]
      rw [hfm, Nat.factorization_eq_zero_of_not_dvd hr_ns, Nat.factorization_eq_zero_of_not_dvd hr_nu]
      omega
    calc ∏ r ∈ P.m.primeFactors \ P.index.primeFactors, r ^ P.m.factorization r
        = ∏ r ∈ P.m.primeFactors \ P.index.primeFactors, r ^ P.v.factorization r :=
          Finset.prod_congr rfl fun r hr ↦ by rw [hfeq r hr]
      _ ∣ ∏ r ∈ P.v.primeFactors, r ^ P.v.factorization r :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub_v
      _ = P.v := Nat.prod_factorization_pow_eq_self P.hv_pos.ne'
  have hmir_v : P.p ^ pureVPreimagesValSum P < 2 * P.v ^ 2 := by
    have hmir := product_miracle_subset_o2c P (P.m.primeFactors \ P.index.primeFactors)
      Finset.sdiff_subset
    have hle : ∏ r ∈ P.m.primeFactors \ P.index.primeFactors, r ^ P.m.factorization r ≤ P.v :=
      Nat.le_of_dvd P.hv_pos hprod_dvd_v
    exact lt_of_lt_of_le hmir (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2))
  have hparam : 5 ≤ P.α → ∀ N : ℕ, 1 ≤ N →
      (4 : ℝ) ^ (2 * (N + 1)) * (P.p : ℝ) ^ ((N + 1) * pureVPreimagesValSum P) <
        (2 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * (P.α + N + 2)) := by
    intro hα5 N hN
    have heul := (alpha_ge_five_euler_abc_four_v_param K hABC P hα5 N hN).1
    have hmirR : (P.p : ℝ) ^ pureVPreimagesValSum P < 2 * (P.v : ℝ) ^ 2 := by exact_mod_cast hmir_v
    have hpow := pow_lt_pow_left₀ hmirR (by positivity) (Nat.succ_ne_zero N)
    have heul2 := pow_lt_pow_left₀ heul (by positivity) (by decide : 2 ≠ 0)
    have hmul : (4 : ℝ) ^ (2 * (N + 1)) * (P.p : ℝ) ^ ((N + 1) * pureVPreimagesValSum P) <
        (2 : ℝ) ^ (N + 1) * ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 2 := by
      have h1 : (4 : ℝ) ^ (2 * (N + 1)) * (P.p : ℝ) ^ ((N + 1) * pureVPreimagesValSum P) =
          (4 : ℝ) ^ (2 * (N + 1)) * ((P.p : ℝ) ^ pureVPreimagesValSum P) ^ (N + 1) := by
        rw [← pow_mul, mul_comm (pureVPreimagesValSum P) (N + 1)]
      have h2 : (4 : ℝ) ^ (2 * (N + 1)) * (2 * (P.v : ℝ) ^ 2) ^ (N + 1) =
          (2 : ℝ) ^ (N + 1) * ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring
      rw [h1, ← h2]
      exact mul_lt_mul_of_pos_left hpow (by positivity)
    have hstep := lt_trans hmul (mul_lt_mul_of_pos_left heul2 (by positivity))
    have hrhs : (2 : ℝ) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2)) ^ 2 =
        (2 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * (P.α + N + 2)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 2, mul_comm (P.α + N + 2) 2]; ring
    rwa [hrhs] at hstep
  refine ⟨⟨hmir_v, hsum_eq⟩, hparam, ?_, ?_⟩
  · intro hα5 hKp
    have h24 := hparam hα5 24 (by decide)
    have h2lt4 : (2 : ℝ) ^ 25 < (4 : ℝ) ^ 50 := by
      rw [show (4 : ℝ) ^ 50 = ((4 : ℝ) ^ 2) ^ 25 by rw [← pow_mul]]
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
    have hKpos : 0 < K (1 / (24 : ℝ)) := (hABC (1 / 24) (by norm_num)).1
    have hp_gt1 : (1 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_lt
    have hlt_p : (P.p : ℝ) ^ (25 * pureVPreimagesValSum P) < (P.p : ℝ) ^ (2 * P.α + 53) := by
      have h1 : (4 : ℝ) ^ 50 * (P.p : ℝ) ^ (25 * pureVPreimagesValSum P) <
          (4 : ℝ) ^ 50 * (P.p : ℝ) ^ (2 * P.α + 53) := by
        calc (4 : ℝ) ^ 50 * (P.p : ℝ) ^ (25 * pureVPreimagesValSum P)
            < (2 : ℝ) ^ 25 * K (1 / (24 : ℝ)) ^ 48 * (P.p : ℝ) ^ (2 * (P.α + 24 + 2)) := by
              simpa only [show (24 : ℕ) + 1 = 25 by decide, show 2 * 25 = 50 by decide,
                show 2 * 24 = 48 by decide] using h24
          _ ≤ (4 : ℝ) ^ 50 * (P.p : ℝ) * (P.p : ℝ) ^ (2 * (P.α + 24 + 2)) := by
              gcongr
              exact h2lt4.le
          _ = (4 : ℝ) ^ 50 * (P.p : ℝ) ^ (2 * P.α + 53) := by
              rw [mul_assoc, ← pow_succ']; congr 2; ring
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    have hexp : 25 * pureVPreimagesValSum P < 2 * P.α + 53 := by
      by_contra hge
      have hle : (P.p : ℝ) ^ (2 * P.α + 53) ≤ (P.p : ℝ) ^ (25 * pureVPreimagesValSum P) :=
        pow_le_pow_right₀ hp_gt1.le (by omega)
      linarith
    omega
  · intro hα5 hA3
    have hp_gt1 : (1 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_lt
    have hstepN : ∀ (N E : ℕ), 5 ≤ N → 2 * (5 + N + 2) < 3 * (N + 1) →
        2 * N ≤ E * (3 * (N + 1) - 2 * (5 + N + 2)) → (P.p : ℝ) < K (1 / (N : ℝ)) ^ E := by
      intro N E hN5 hdiff hE
      have hK7 := (abc_witness_seven_and_ten_lt_K K hABC).1 N hN5
      have hK1 : (1 : ℝ) ≤ K (1 / (N : ℝ)) := by linarith
      have hN_ineq := hparam (by omega) N (by omega)
      rw [hα5] at hN_ineq
      have hA_le : (P.p : ℝ) ^ (3 * (N + 1)) ≤ (P.p : ℝ) ^ ((N + 1) * pureVPreimagesValSum P) :=
        pow_le_pow_right₀ hp_gt1.le (by nlinarith)
      have h2lt4 : (2 : ℝ) ^ (N + 1) ≤ (4 : ℝ) ^ (2 * (N + 1)) := by
        rw [show (4 : ℝ) ^ (2 * (N + 1)) = ((4 : ℝ) ^ 2) ^ (N + 1) by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) (N + 1)
      have hmul : (4 : ℝ) ^ (2 * (N + 1)) * (P.p : ℝ) ^ (3 * (N + 1)) <
          (4 : ℝ) ^ (2 * (N + 1)) * (K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * (5 + N + 2))) := by
        calc (4 : ℝ) ^ (2 * (N + 1)) * (P.p : ℝ) ^ (3 * (N + 1))
            ≤ (4 : ℝ) ^ (2 * (N + 1)) * (P.p : ℝ) ^ ((N + 1) * pureVPreimagesValSum P) :=
              mul_le_mul_of_nonneg_left hA_le (by positivity)
          _ < (2 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * (5 + N + 2)) := hN_ineq
          _ ≤ (4 : ℝ) ^ (2 * (N + 1)) * (K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * (5 + N + 2))) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h2lt4 (by positivity)) (by positivity)
      have hlt1 := lt_of_mul_lt_mul_left hmul (by positivity)
      have hsplit : (P.p : ℝ) ^ (3 * (N + 1)) =
          (P.p : ℝ) ^ (3 * (N + 1) - 2 * (5 + N + 2)) * (P.p : ℝ) ^ (2 * (5 + N + 2)) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hlt1
      have hlt2 := lt_of_mul_lt_mul_right hlt1 (by positivity)
      exact lt_pow_of_pow_lt_pow_o2c hK1 (by omega) hlt2 hE
    exact ⟨hstepN 24 4 (by decide) (by decide) (by decide),
           hstepN 96 3 (by decide) (by decide) (by decide)⟩

/-! ### Bloc 2 — Fermeture `100 %` de `5 ≤ P.α ∧ omega P.index ≤ 2` sous `EffectiveABC` seul -/

/-- **[Bloc 2 — Thm 3 (Cas `sB = 1` à `N = 6`, couvre `ω(d) ≤ 1` et `ω(d) = 2 ∧ sB = 1`)]** :
Si `5 ≤ P.α`, `omega P.index ≤ 2` et `P.p ^ ((P.α + 1) / 2) + 1 = 2 * y ^ 2` (`sB = 1`),
alors `(P.p ^ P.α : ℝ) < K (1 / 6) ^ 90` et `(radical P.index : ℝ) < K (1 / 6) ^ 204`. -/
theorem alpha_ge_five_omega_index_le_two_sB_one_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hω2 : omega P.index ≤ 2)
    {sA x y : ℕ} (hsA_pos : 0 < sA) (hy_pos : 0 < y)
    (hsA_sf : Squarefree sA) (hsA3 : 3 ≤ sA)
    (hPs : P.s = sA)
    (hA_fac : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2)
    (hB_fac : P.p ^ ((P.α + 1) / 2) + 1 = 2 * y ^ 2) :
    ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 6) ^ 90 ∧
    (radical P.index : ℝ) < K (1 / 6) ^ 204 := by
  set k : ℕ := (P.α + 1) / 2
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk3 : 3 ≤ k := by omega
  have hK7 : (7 : ℝ) < K (1 / 6) := (abc_witness_seven_and_ten_lt_K K hABC).1 6 (by decide)
  have hK1 : (1 : ℝ) ≤ K (1 / 6) := by linarith
  have hrad_le : radical (1 * P.p ^ k * (2 * y ^ 2)) ≤ 2 * P.p * y := by
    have hMpos : 0 < 2 * P.p * y := Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hy_pos
    refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_o2c hMpos fun r hr hr_d ↦ ?_)
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrp | hr2y
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) 2) y
    · rcases hr.dvd_mul.mp hr2y with hr2 | hry
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 P.p) y
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hry) _
  have habc6 := abc_nat_pow_o2c K hABC 6 Nat.zero_lt_one (pow_pos P.hp_prime.pos k)
    (by omega : 1 + P.p ^ k = 2 * y ^ 2) (Nat.coprime_one_left _) hrad_le (by decide)
  have hy5 : (y : ℝ) ^ 5 < 2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ 7 := by
    have h1 : (2 : ℝ) ^ 6 * (y : ℝ) ^ 7 * (y : ℝ) ^ 5 <
        (2 : ℝ) ^ 6 * (y : ℝ) ^ 7 * (2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ 7) := by
      have hL : (2 : ℝ) ^ 6 * (y : ℝ) ^ 7 * (y : ℝ) ^ 5 = ((2 * y ^ 2 : ℕ) : ℝ) ^ 6 := by
        push_cast; ring
      have hR : (2 : ℝ) ^ 6 * (y : ℝ) ^ 7 * (2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ 7) =
          K (1 / 6) ^ 6 * ((2 * P.p * y : ℕ) : ℝ) ^ 7 := by push_cast; ring
      rw [hL, hR]; exact habc6
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have hpk5 : (P.p : ℝ) ^ (5 * k - 14) < 128 * K (1 / 6) ^ 12 := by
    have hy10 := pow_lt_pow_left₀ hy5 (by positivity) (by decide : 2 ≠ 0)
    have hpk_lt : (P.p : ℝ) ^ k < 2 * (y : ℝ) ^ 2 := by
      have : P.p ^ k < 2 * y ^ 2 := by omega
      exact_mod_cast this
    have h5 := pow_lt_pow_left₀ hpk_lt (by positivity) (by decide : 5 ≠ 0)
    have hchain : (P.p : ℝ) ^ (5 * k) < 128 * K (1 / 6) ^ 12 * (P.p : ℝ) ^ 14 := by
      calc (P.p : ℝ) ^ (5 * k) = ((P.p : ℝ) ^ k) ^ 5 := by rw [← pow_mul, mul_comm]
        _ < (2 * (y : ℝ) ^ 2) ^ 5 := h5
        _ = 32 * ((y : ℝ) ^ 5) ^ 2 := by ring
        _ < 32 * (2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ 7) ^ 2 :=
            mul_lt_mul_of_pos_left hy10 (by positivity)
        _ = 128 * K (1 / 6) ^ 12 * (P.p : ℝ) ^ 14 := by ring
    have hsplit : (P.p : ℝ) ^ (5 * k) = (P.p : ℝ) ^ (5 * k - 14) * (P.p : ℝ) ^ 14 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit] at hchain
    exact lt_of_mul_lt_mul_right hchain (by positivity)
  have h128_lt : (128 : ℝ) < K (1 / 6) ^ 3 := by
    calc (128 : ℝ) < 7 ^ 3 := by norm_num
      _ < K (1 / 6) ^ 3 := pow_lt_pow_left₀ hK7 (by norm_num) (by decide)
  have hpk_45 : (P.p : ℝ) ^ k < K (1 / 6) ^ 45 := by
    have h15 : (P.p : ℝ) ^ (5 * k - 14) < K (1 / 6) ^ 15 := by
      calc (P.p : ℝ) ^ (5 * k - 14) < 128 * K (1 / 6) ^ 12 := hpk5
        _ < K (1 / 6) ^ 3 * K (1 / 6) ^ 12 := mul_lt_mul_of_pos_right h128_lt (by positivity)
        _ = K (1 / 6) ^ 15 := by rw [← pow_add]
    have hpow3 := pow_lt_pow_left₀ h15 (by positivity) (by decide : 3 ≠ 0)
    have hle : (P.p : ℝ) ^ k ≤ ((P.p : ℝ) ^ (5 * k - 14)) ^ 3 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_lt.le) (by omega)
    exact lt_of_le_of_lt hle (by simpa only [← pow_mul] using hpow3)
  have hpα_90 : ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 6) ^ 90 := by
    rw [Nat.cast_pow]
    calc (P.p : ℝ) ^ P.α ≤ (P.p : ℝ) ^ (2 * k) :=
          pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_lt.le) (by omega)
      _ = ((P.p : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      _ < (K (1 / 6) ^ 45) ^ 2 := pow_lt_pow_left₀ hpk_45 (by positivity) (by decide)
      _ = K (1 / 6) ^ 90 := by rw [← pow_mul]
  have hsA_lt_pk : sA < P.p ^ k := by
    have hσ_lt := sigma_prime_pow_lt_two_pow_o2c (e := k - 1) P.hp_prime
    have hx1 : 1 ≤ x ^ 2 := by
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · rw [zero_pow (by decide), mul_zero] at hA_fac
        exact absurd hA_fac (sigma_pp_pos_o2c P.hp_prime _).ne'
      · exact Nat.one_le_pow 2 x hx
    have hsA_le : sA ≤ σ 1 (P.p ^ (k - 1)) := by rw [hA_fac]; exact Nat.le_mul_of_pos_right sA hx1
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have h2_le_pk : 2 * P.p ^ (k - 1) ≤ P.p ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hsA_sub_d : sA.primeFactors ⊆ P.index.primeFactors := by
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      dvd_trans (Nat.dvd_of_mem_primeFactors hr) (hPs ▸ dvd_mul_right P.s (P.u ^ 2)),
      (index_pos_o2c P).ne'⟩
  have hrad_204 : (radical P.index : ℝ) < K (1 / 6) ^ 204 := by
    by_cases hEq_pf : P.index.primeFactors = sA.primeFactors
    · have hrad_eq : radical P.index = sA := by
        unfold radical; rw [hEq_pf]
        calc ∏ q ∈ sA.primeFactors, q = ∏ q ∈ sA.primeFactors, q ^ sA.factorization q := by
              refine Finset.prod_congr rfl fun q hq ↦ ?_
              have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
              have hge1 : 1 ≤ sA.factorization q :=
                (hqp.dvd_iff_one_le_factorization hsA_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq)
              have hle1 : sA.factorization q ≤ 1 := by
                by_contra h
                have hq2 : q ^ 2 ∣ sA := (hqp.pow_dvd_iff_le_factorization hsA_pos.ne').mpr (by omega)
                rw [sq] at hq2; exact hqp.not_isUnit (hsA_sf q hq2)
              rw [show sA.factorization q = 1 by omega, pow_one]
          _ = sA := Nat.prod_factorization_pow_eq_self hsA_pos.ne'
      rw [hrad_eq]
      calc (sA : ℝ) < (P.p : ℝ) ^ k := by exact_mod_cast hsA_lt_pk
        _ < K (1 / 6) ^ 45 := hpk_45
        _ ≤ K (1 / 6) ^ 204 := pow_le_pow_right₀ hK1 (by decide)
    · have hcard_sA_ge1 : 1 ≤ omega sA := by
        unfold omega; exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
      have hcard_lt : sA.primeFactors.card < P.index.primeFactors.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsA_sub_d, Ne.symm hEq_pf⟩)
      have hω_sA1 : omega sA = 1 := by unfold omega at hω2 ⊢; omega
      have hω_d2 : omega P.index = 2 := by unfold omega at hω2 ⊢; omega
      have hsA_prime : sA.Prime := prime_of_omega_eq_one_squarefree_o2c hsA3 hsA_sf hω_sA1
      have hsA_in_d : sA ∈ P.index.primeFactors :=
        hsA_sub_d (Nat.mem_primeFactors.mpr ⟨hsA_prime, dvd_refl sA, hsA_pos.ne'⟩)
      have hdiff_card : (P.index.primeFactors.erase sA).card = 1 := by
        rw [Finset.card_erase_of_mem hsA_in_d]; unfold omega at hω_d2; omega
      obtain ⟨q₂, hq₂_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hq₂_in_erase : q₂ ∈ P.index.primeFactors.erase sA := by rw [hq₂_eq]; simp
      have hq₂_ne : q₂ ≠ sA := (Finset.mem_erase.mp hq₂_in_erase).1
      have hpf : P.index.primeFactors = {q₂, sA} := by
        ext r; constructor
        · intro hr
          by_cases h : r = sA
          · simp [h]
          · have : r ∈ P.index.primeFactors.erase sA := Finset.mem_erase.mpr ⟨h, hr⟩
            rw [hq₂_eq, Finset.mem_singleton] at this; simp [this]
        · intro hr
          rcases Finset.mem_insert.mp hr with rfl | hr2
          · exact Finset.mem_of_mem_erase hq₂_in_erase
          · rw [Finset.mem_singleton.mp hr2]; exact hsA_in_d
      have hcomp := prime_component_abc_two_primes_o2c K hABC P hpf hq₂_ne 6 (by decide)
      obtain ⟨he₂, habc_q₂, _⟩ := hcomp
      have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
      have hq₂_gt1 : (1 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂_p.one_lt
      have hq₂_4 : (q₂ : ℝ) ^ 4 < K (1 / 6) ^ 6 * ((P.p : ℝ) * (sA : ℝ)) ^ 7 := by
        have h18 : (q₂ : ℝ) ^ 18 ≤ (q₂ : ℝ) ^ ((2 * P.m.factorization q₂ + 1) * 6) :=
          pow_le_pow_right₀ hq₂_gt1.le (by omega)
        have hlt := lt_of_le_of_lt h18 habc_q₂
        have hL : (q₂ : ℝ) ^ 18 = (q₂ : ℝ) ^ 4 * (q₂ : ℝ) ^ 14 := by ring
        have hR : K (1 / 6) ^ 6 * ((q₂ : ℝ) ^ 2 * (P.p : ℝ) * (sA : ℝ)) ^ 7 =
            (K (1 / 6) ^ 6 * ((P.p : ℝ) * (sA : ℝ)) ^ 7) * (q₂ : ℝ) ^ 14 := by ring
        rw [hL, hR] at hlt
        exact lt_of_mul_lt_mul_right hlt (by positivity)
      have hp_lt_pk : (P.p : ℝ) < (P.p : ℝ) ^ k := by
        have : P.p < P.p ^ k := by
          calc P.p = P.p ^ 1 := (pow_one P.p).symm
            _ < P.p ^ k := Nat.pow_lt_pow_right P.hp_prime.one_lt (by omega)
        exact_mod_cast this
      have hq₂_159 : (q₂ : ℝ) < K (1 / 6) ^ 159 := by
        have h636 : (q₂ : ℝ) ^ 4 < K (1 / 6) ^ 636 := by
          calc (q₂ : ℝ) ^ 4 < K (1 / 6) ^ 6 * ((P.p : ℝ) * (sA : ℝ)) ^ 7 := hq₂_4
            _ < K (1 / 6) ^ 6 * (K (1 / 6) ^ 45 * K (1 / 6) ^ 45) ^ 7 := by
                refine mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ?_ (by positivity) (by decide)) (by positivity)
                exact mul_lt_mul'' (lt_trans hp_lt_pk hpk_45)
                  (lt_trans (by exact_mod_cast hsA_lt_pk) hpk_45) (by positivity) (by positivity)
            _ = K (1 / 6) ^ 636 := by ring
        exact lt_pow_of_pow_lt_pow_o2c hK1 (by decide) h636 (by decide)
      have hrad_eq : radical P.index = q₂ * sA := by
        unfold radical; rw [hpf, Finset.prod_pair hq₂_ne]
      rw [hrad_eq, Nat.cast_mul]
      calc (q₂ : ℝ) * (sA : ℝ) < K (1 / 6) ^ 159 * K (1 / 6) ^ 45 :=
            mul_lt_mul'' hq₂_159 (lt_trans (by exact_mod_cast hsA_lt_pk) hpk_45) (by positivity) (by positivity)
        _ = K (1 / 6) ^ 204 := by rw [← pow_add]
  exact ⟨hpα_90, hrad_204⟩

/-- **[Bloc 2 — Thm 4 (Cas `3 ≤ sB` et `9 ≤ P.α` à `N = 96`)]** :
Pour tout `9 ≤ P.α` (`5 ≤ k`), `omega P.index ≤ 2` et `3 ≤ sB` (`qA = sA, qB = sB` premiers),
on a uniformément **`(P.p ^ P.α : ℝ) < K (1 / 96) ^ 166`** et **`(radical P.index : ℝ) < K (1 / 96) ^ 166`**
(valable en Verrou B ET Verrou C, ZERO `Poly = 0`). -/
theorem alpha_ge_five_omega_index_eq_two_k_ge_five_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα9 : 9 ≤ P.α)
    (hω2 : omega P.index ≤ 2)
    {sA sB x y : ℕ} (hsA_pos : 0 < sA) (hsB_pos : 0 < sB) (hx_pos : 0 < x) (hy_pos : 0 < y)
    (hsA_sf : Squarefree sA) (hsB_sf : Squarefree sB)
    (hcop_sAB : Nat.Coprime sA sB) (hsA3 : 3 ≤ sA) (hsB3 : 3 ≤ sB)
    (hPs : P.s = sA * sB) (hPv : P.v = x * y)
    (hA_fac : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2)
    (hB_fac : P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2) :
    ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 96) ^ 166 ∧
    (radical P.index : ℝ) < K (1 / 96) ^ 166 := by
  set k : ℕ := (P.α + 1) / 2
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk5 : 5 ≤ k := by omega
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hK10 : (10 : ℝ) < K (1 / 96) := (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hK1 : (1 : ℝ) ≤ K (1 / 96) := by linarith
  have hp_gt1 : (1 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_lt
  have hω_sA1 : 1 ≤ omega sA := by
    unfold omega; exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hω_sB1 : 1 ≤ omega sB := by
    unfold omega; exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hdisj_AB : Disjoint sA.primeFactors sB.primeFactors := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hrA
    exact hr_p.not_dvd_one (hcop_sAB.gcd_eq_one ▸
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hrA) (Nat.dvd_of_mem_primeFactors hrB))
  have hs_sub_d : (sA * sB).primeFactors ⊆ P.index.primeFactors := by
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      dvd_trans (Nat.dvd_of_mem_primeFactors hr) (hPs ▸ dvd_mul_right P.s (P.u ^ 2)),
      (index_pos_o2c P).ne'⟩
  have hcard_union : sA.primeFactors.card + sB.primeFactors.card ≤ P.index.primeFactors.card := by
    calc sA.primeFactors.card + sB.primeFactors.card
        = (sA.primeFactors ∪ sB.primeFactors).card := (Finset.card_union_of_disjoint hdisj_AB).symm
      _ = (sA * sB).primeFactors.card := by rw [Nat.primeFactors_mul hsA_pos.ne' hsB_pos.ne']
      _ ≤ P.index.primeFactors.card := Finset.card_le_card hs_sub_d
  have hsA_prime : sA.Prime :=
    prime_of_omega_eq_one_squarefree_o2c hsA3 hsA_sf (by unfold omega at hω2 hω_sA1 hω_sB1 ⊢; omega)
  have hsB_prime : sB.Prime :=
    prime_of_omega_eq_one_squarefree_o2c hsB3 hsB_sf (by unfold omega at hω2 hω_sA1 hω_sB1 ⊢; omega)
  have hne_AB : sA ≠ sB := fun h ↦ by
    rw [h] at hcop_sAB
    exact hsB_prime.not_dvd_one (hcop_sAB.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl sB) (dvd_refl sB))
  have hpf_AB : P.index.primeFactors = {sA, sB} := by
    have hsub : ({sA, sB} : Finset ℕ) ⊆ P.index.primeFactors := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · exact hs_sub_d (Nat.mem_primeFactors.mpr ⟨hsA_prime, dvd_mul_right sA sB, (Nat.mul_pos hsA_pos hsB_pos).ne'⟩)
      · rw [Finset.mem_singleton.mp hr2]
        exact hs_sub_d (Nat.mem_primeFactors.mpr ⟨hsB_prime, dvd_mul_left sB sA, (Nat.mul_pos hsA_pos hsB_pos).ne'⟩)
    have hcard_eq : ({sA, sB} : Finset ℕ).card = P.index.primeFactors.card := by
      rw [Finset.card_pair hne_AB]; unfold omega at hω2 hω_sA1 hω_sB1; omega
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
  have hpf_BA : P.index.primeFactors = {sB, sA} := by rw [hpf_AB, Finset.pair_comm]
  have hrad_eq_s : radical P.index = P.s := by
    unfold radical; rw [hpf_AB, Finset.prod_pair hne_AB, hPs]
  have hs_lt_pα : P.s < P.p ^ P.α := by
    have h1 : 2 * P.s * P.v ^ 2 = σ 1 (P.p ^ P.α) := P.hsigma_p.symm
    have h2 : σ 1 (P.p ^ P.α) < 2 * P.p ^ P.α := sigma_prime_pow_lt_two_pow_o2c P.hp_prime
    have hv1 : 1 ≤ P.v ^ 2 := Nat.one_le_pow 2 P.v P.hv_pos
    nlinarith
  -- It suffices to prove `(P.p ^ P.α : ℝ) < K (1 / 96) ^ 166`, since `radical P.index = P.s < P.p ^ P.α`!
  suffices hpα_lt : ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 96) ^ 166 by
    refine ⟨hpα_lt, lt_trans ?_ hpα_lt⟩
    rw [hrad_eq_s]; exact_mod_cast hs_lt_pα
  -- Common bounds on sA, sB, Euler-abc at N = 96:
  have heul96 : (4 * (P.v : ℝ)) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ (2 * k + 97) := by
    have h := (alpha_ge_five_euler_abc_four_v_param K hABC P (by omega) 96 (by decide)).1
    simpa only [show P.α + 96 + 2 = 2 * k + 97 by omega] using h
  have hqA_lo : (P.p : ℝ) ^ (k - 1) < (sA : ℝ) * (x : ℝ) ^ 2 := by
    have h1 : P.p ^ (k - 1) < sA * x ^ 2 := by
      rw [← hA_fac]; exact pow_lt_sigma_prime_pow_o2c P.hp_prime (by omega)
    exact_mod_cast h1
  have hqA_hi : (sA : ℝ) * (x : ℝ) ^ 2 < 2 * (P.p : ℝ) ^ (k - 1) := by
    have h1 : sA * x ^ 2 < 2 * P.p ^ (k - 1) := by
      rw [← hA_fac]; exact sigma_prime_pow_lt_two_pow_o2c P.hp_prime
    exact_mod_cast h1
  have hqB_lo : (P.p : ℝ) ^ k < 2 * (sB : ℝ) * (y : ℝ) ^ 2 := by
    have h1 : P.p ^ k < 2 * sB * y ^ 2 := by omega
    exact_mod_cast h1
  have hqB_hi : (sB : ℝ) * (y : ℝ) ^ 2 < (P.p : ℝ) ^ k := by
    have hpk2 : 2 ≤ P.p ^ k := le_trans (by omega) (Nat.le_self_pow (by omega) P.p)
    have h1 : sB * y ^ 2 < P.p ^ k := by omega
    exact_mod_cast h1
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_pos
  have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_pos
  have hv_eqR : (P.v : ℝ) = (x : ℝ) * (y : ℝ) := by exact_mod_cast hPv
  set eA : ℕ := P.m.factorization sA
  set eB : ℕ := P.m.factorization sB
  -- Case 1: `2 ≤ eB` (closes ALL `k ≥ 5` with `p^α < K(1/96)^22`)
  by_cases heB2 : 2 ≤ eB
  · have habcB := (prime_component_abc_two_primes_o2c K hABC P hpf_BA hne_AB.symm 96 (by decide)).2.1
    have hqB286 : (sB : ℝ) ^ 286 < K (1 / 96) ^ 96 * ((P.p : ℝ) * (sA : ℝ)) ^ 97 := by
      have h480 : (sB : ℝ) ^ 480 ≤ (sB : ℝ) ^ ((2 * eB + 1) * 96) :=
        pow_le_pow_right₀ (by exact_mod_cast hsB_prime.one_lt.le) (by omega)
      have hlt := lt_of_le_of_lt h480 habcB
      have hL : (sB : ℝ) ^ 480 = (sB : ℝ) ^ 286 * (sB : ℝ) ^ 194 := by ring
      have hR : K (1 / 96) ^ 96 * ((sB : ℝ) ^ 2 * (P.p : ℝ) * (sA : ℝ)) ^ 97 =
          (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sA : ℝ)) ^ 97) * (sB : ℝ) ^ 194 := by ring
      rw [hL, hR] at hlt
      exact lt_of_mul_lt_mul_right hlt (by positivity)
    have hstep1 : (P.p : ℝ) ^ (189 * k) < 2 ^ 383 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by
      have h1 := pow_lt_pow_left₀ hqB_lo (by positivity) (by decide : 286 ≠ 0)
      have h2 := pow_lt_pow_left₀ hqA_hi (by positivity) (by decide : 97 ≠ 0)
      have hy_le_v : (y : ℝ) ≤ (P.v : ℝ) := by rw [hv_eqR]; nlinarith
      have hprod : (P.p : ℝ) ^ (286 * k) * (x : ℝ) ^ 194 <
          (2 : ℝ) ^ 286 * (y : ℝ) ^ 572 * K (1 / 96) ^ 96 * (2 : ℝ) ^ 97 * (P.p : ℝ) ^ (97 * k) := by
        have hpk_sub : (P.p : ℝ) * (P.p : ℝ) ^ (k - 1) = (P.p : ℝ) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        calc (P.p : ℝ) ^ (286 * k) * (x : ℝ) ^ 194
            = ((P.p : ℝ) ^ k) ^ 286 * (x : ℝ) ^ 194 := by rw [← pow_mul, mul_comm]
          _ < (2 * (sB : ℝ) * (y : ℝ) ^ 2) ^ 286 * (x : ℝ) ^ 194 :=
              mul_lt_mul_of_pos_right h1 (by positivity)
          _ = (2 : ℝ) ^ 286 * (y : ℝ) ^ 572 * (sB : ℝ) ^ 286 * (x : ℝ) ^ 194 := by ring
          _ < (2 : ℝ) ^ 286 * (y : ℝ) ^ 572 * (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sA : ℝ)) ^ 97) *
                (x : ℝ) ^ 194 := by gcongr
          _ = (2 : ℝ) ^ 286 * (y : ℝ) ^ 572 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 *
                ((sA : ℝ) * (x : ℝ) ^ 2) ^ 97 := by ring
          _ < (2 : ℝ) ^ 286 * (y : ℝ) ^ 572 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 *
                (2 * (P.p : ℝ) ^ (k - 1)) ^ 97 := by gcongr
          _ = (2 : ℝ) ^ 286 * (y : ℝ) ^ 572 * K (1 / 96) ^ 96 * (2 : ℝ) ^ 97 *
                ((P.p : ℝ) * (P.p : ℝ) ^ (k - 1)) ^ 97 := by ring
          _ = (2 : ℝ) ^ 286 * (y : ℝ) ^ 572 * K (1 / 96) ^ 96 * (2 : ℝ) ^ 97 *
                (P.p : ℝ) ^ (97 * k) := by rw [hpk_sub, ← pow_mul, mul_comm]
      have hx_194 : (1 : ℝ) ≤ (x : ℝ) ^ 194 := one_le_pow₀ hx_ge1
      have hlt2 : (P.p : ℝ) ^ (189 * k) * (P.p : ℝ) ^ (97 * k) <
          (2 ^ 383 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) * (P.p : ℝ) ^ (97 * k) := by
        calc (P.p : ℝ) ^ (189 * k) * (P.p : ℝ) ^ (97 * k)
            = (P.p : ℝ) ^ (286 * k) * 1 := by rw [← pow_add, mul_one]; congr 1; ring
          _ ≤ (P.p : ℝ) ^ (286 * k) * (x : ℝ) ^ 194 := mul_le_mul_of_nonneg_left hx_194 (by positivity)
          _ < (2 : ℝ) ^ 286 * (y : ℝ) ^ 572 * K (1 / 96) ^ 96 * (2 : ℝ) ^ 97 * (P.p : ℝ) ^ (97 * k) := hprod
          _ ≤ (2 ^ 383 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) * (P.p : ℝ) ^ (97 * k) := by
              have : (y : ℝ) ^ 572 ≤ (P.v : ℝ) ^ 572 := pow_le_pow_left₀ (by positivity) hy_le_v 572
              have h383 : (2 : ℝ) ^ 286 * (2 : ℝ) ^ 97 = (2 : ℝ) ^ 383 := by rw [← pow_add]
              nlinarith [pow_pos (by linarith : (0 : ℝ) < K (1 / 96)) 96,
                pow_pos (by positivity : (0 : ℝ) < (P.p : ℝ)) (97 * k)]
      exact lt_of_mul_lt_mul_right hlt2 (by positivity)
    have hpow97 := pow_lt_pow_left₀ hstep1 (by positivity) (by decide : 97 ≠ 0)
    have heul572 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 572 ≠ 0)
    have hconst : (2 : ℝ) ^ 383 ≤ (4 : ℝ) ^ 572 := by
      rw [show (4 : ℝ) ^ 572 = (2 : ℝ) ^ 1144 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    have hcomb : (4 : ℝ) ^ (572 * 97) * (P.p : ℝ) ^ (18333 * k) <
        (4 : ℝ) ^ (572 * 97) * (K (1 / 96) ^ 64224 * (P.p : ℝ) ^ (1144 * k + 55484)) := by
      calc (4 : ℝ) ^ (572 * 97) * (P.p : ℝ) ^ (18333 * k)
          = (4 : ℝ) ^ (572 * 97) * ((P.p : ℝ) ^ (189 * k)) ^ 97 := by
            rw [← pow_mul]; congr 2; ring
        _ < (4 : ℝ) ^ (572 * 97) * (2 ^ 383 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = ((2 : ℝ) ^ 383) ^ 97 * K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 572 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < ((2 : ℝ) ^ 383) ^ 97 * K (1 / 96) ^ (96 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (2 * k + 97)) ^ 572 := by gcongr
        _ ≤ ((4 : ℝ) ^ 572) ^ 97 * K (1 / 96) ^ (96 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (2 * k + 97)) ^ 572 := by
            gcongr
        _ = (4 : ℝ) ^ (572 * 97) * (K (1 / 96) ^ 64224 * (P.p : ℝ) ^ (1144 * k + 55484)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            have hK : K (1 / 96) ^ (96 * 97) * K (1 / 96) ^ (96 * 572) = K (1 / 96) ^ 64224 := by
              rw [← pow_add]
            have hp : (P.p : ℝ) ^ ((2 * k + 97) * 572) = (P.p : ℝ) ^ (1144 * k + 55484) := by
              congr 1; ring
            rw [hp]; linarith [hK]
    have hlt3 := lt_of_mul_lt_mul_left hcomb (by positivity)
    have hsplit : (P.p : ℝ) ^ (18333 * k) =
        (P.p : ℝ) ^ (17189 * k - 55484) * (P.p : ℝ) ^ (1144 * k + 55484) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at hlt3
    have hlt4 := lt_of_mul_lt_mul_right hlt3 (by positivity)
    have hle6000 : (P.p : ℝ) ^ (6000 * k) ≤ (P.p : ℝ) ^ (17189 * k - 55484) :=
      pow_le_pow_right₀ hp_gt1.le (by omega)
    have hpk11 : (P.p : ℝ) ^ k < K (1 / 96) ^ 11 :=
      lt_pow_of_pow_lt_pow_o2c hK1 (by decide : 0 < 6000)
        (by rw [← pow_mul, mul_comm k 6000]; exact lt_of_le_of_lt hle6000 hlt4) (by decide)
    rw [Nat.cast_pow]
    calc (P.p : ℝ) ^ P.α ≤ ((P.p : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ hp_gt1.le (by omega)
      _ < (K (1 / 96) ^ 11) ^ 2 := pow_lt_pow_left₀ hpk11 (by positivity) (by decide)
      _ ≤ K (1 / 96) ^ 166 := by rw [← pow_mul]; exact pow_le_pow_right₀ hK1 (by decide)
  -- Now `eB = 1`!
  have heB1 : eB = 1 := by
    have h1 := (prime_component_abc_two_primes_o2c K hABC P hpf_BA hne_AB.symm 96 (by decide)).1
    omega
  -- Case 2: `eA = 1` (and `eB = 1`) — Pure-Nat Half-Eq Reciprocity + Product Miracle!
  by_cases heA1 : eA = 1
  · set aA : ℕ := (σ 1 (sA ^ (2 * eA))).factorization P.p
    set aB : ℕ := (σ 1 (sB ^ (2 * eB))).factorization P.p
    have hsum_all := (pure_v_product_miracle_and_verrou_c_dominance K hABC P).1.2
    have hsum_AB : pureVPreimagesValSum P + aA + aB = P.α := by
      rw [hpf_AB, Finset.sum_pair hne_AB] at hsum_all
      dsimp only [aA, aB]; omega
    have hmir_v := (pure_v_product_miracle_and_verrou_c_dominance K hABC P).1.1
    have hrec_A : P.p ^ aA < P.p ^ 2 * x ^ 4 := by
      have hσ2 : σ 1 (sA ^ (2 * eA)) = sA ^ 2 + sA + 1 := by
        rw [heA1, mul_one, sigma_one_prime_pow hsA_prime]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hdvd_A : P.p ^ aA ∣ sA ^ 2 + sA + 1 := by
        rw [← hσ2]; exact Nat.ordProj_dvd _ P.p
      have hqA_sv : sA ∣ P.s * P.v := dvd_mul_of_dvd_left (hPs ▸ dvd_mul_right sA sB) P.v
      have haA_le_k : aA ≤ k := by
        by_contra hgt
        have hk1 : P.p ^ (k + 1) ∣ sA ^ 2 + sA + 1 :=
          dvd_trans (pow_dvd_pow P.p (by omega)) hdvd_A
        exact (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P (by omega) hsA_prime hqA_sv).2.2.2 hk1
      have hEqA : (P.p - 1) * x ^ 2 * sA = P.p ^ k - 1 := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
        rw [Nat.sub_add_cancel (by omega), hA_fac] at hgeom
        have : (P.p - 1) * (sA * x ^ 2) = P.p ^ k - 1 := by omega
        linarith
      have hcop_px2 : Nat.Coprime P.p (x ^ 2) := by
        have hx_m : x ∣ P.m := dvd_trans (hPv ▸ dvd_mul_right x y)
          (by dsimp only [OddPerfectParams.m]; exact dvd_mul_left P.v _)
        exact (P.hcop.coprime_dvd_right hx_m).pow_right 2
      have hrec := half_eq_reciprocity_phi3_dvd_pure_nat.2.1 P.p k aA (x ^ 2) sA P.hp_prime hp5
        (pow_pos hx_pos 2) (by omega) haA_le_k hcop_px2 hEqA hdvd_A
      simpa only [← pow_mul] using hrec.2
    have hrec_B : P.p ^ aB ≤ 7 * y ^ 4 := by
      have hσ2 : σ 1 (sB ^ (2 * eB)) = sB ^ 2 + sB + 1 := by
        rw [heB1, mul_one, sigma_one_prime_pow hsB_prime]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hdvd_B : P.p ^ aB ∣ sB ^ 2 + sB + 1 := by
        rw [← hσ2]; exact Nat.ordProj_dvd _ P.p
      have hqB_sv : sB ∣ P.s * P.v := dvd_mul_of_dvd_left (hPs ▸ dvd_mul_left sB sA) P.v
      have haB_le_k : aB ≤ k := by
        by_contra hgt
        have hk1 : P.p ^ (k + 1) ∣ sB ^ 2 + sB + 1 :=
          dvd_trans (pow_dvd_pow P.p (by omega)) hdvd_B
        exact (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P (by omega) hsB_prime hqB_sv).2.2.2 hk1
      have hrec := half_eq_reciprocity_phi3_dvd_pure_nat.1 P.p k aB (y ^ 2) sB P.hp_prime (by omega)
        (pow_pos hy_pos 2) haB_le_k (by linarith : 2 * y ^ 2 * sB = P.p ^ k + 1) hdvd_B
      simpa only [← pow_mul] using hrec.2
    have hprod_nat : P.p ^ (2 * k - 3) < 14 * P.v ^ 6 := by
      have hmul : P.p ^ pureVPreimagesValSum P * P.p ^ aA * P.p ^ aB <
          (2 * P.v ^ 2) * (P.p ^ 2 * x ^ 4) * (7 * y ^ 4) := by
        have h1 : P.p ^ pureVPreimagesValSum P * P.p ^ aA < (2 * P.v ^ 2) * (P.p ^ 2 * x ^ 4) :=
          Nat.mul_lt_mul'' hmir_v hrec_A
        exact Nat.mul_lt_mul_of_lt_of_le' h1 hrec_B (by positivity)
      have hL : P.p ^ pureVPreimagesValSum P * P.p ^ aA * P.p ^ aB = P.p ^ (2 * k - 3) * P.p ^ 2 := by
        rw [← pow_add, ← pow_add, ← pow_add, hsum_AB]; congr 1; omega
      have hR : (2 * P.v ^ 2) * (P.p ^ 2 * x ^ 4) * (7 * y ^ 4) = (14 * P.v ^ 6) * P.p ^ 2 := by
        rw [hPv]; ring
      rw [hL, hR] at hmul
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hpow97 := pow_lt_pow_left₀ (by exact_mod_cast hprod_nat : (P.p : ℝ) ^ (2 * k - 3) < 14 * (P.v : ℝ) ^ 6)
      (by positivity) (by decide : 97 ≠ 0)
    have heul6 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 6 ≠ 0)
    have h14_lt : (14 : ℝ) ≤ (4 : ℝ) ^ 6 := by norm_num
    have hcomb : (4 : ℝ) ^ (6 * 97) * (P.p : ℝ) ^ ((2 * k - 3) * 97) <
        (4 : ℝ) ^ (6 * 97) * (K (1 / 96) ^ 576 * (P.p : ℝ) ^ (12 * k + 582)) := by
      calc (4 : ℝ) ^ (6 * 97) * (P.p : ℝ) ^ ((2 * k - 3) * 97)
          = (4 : ℝ) ^ (6 * 97) * ((P.p : ℝ) ^ (2 * k - 3)) ^ 97 := by rw [← pow_mul]
        _ < (4 : ℝ) ^ (6 * 97) * (14 * (P.v : ℝ) ^ 6) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = (14 : ℝ) ^ 97 * ((4 * (P.v : ℝ)) ^ 97) ^ 6 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
        _ < (14 : ℝ) ^ 97 * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (2 * k + 97)) ^ 6 := by gcongr
        _ ≤ ((4 : ℝ) ^ 6) ^ 97 * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (2 * k + 97)) ^ 6 := by gcongr
        _ = (4 : ℝ) ^ (6 * 97) * (K (1 / 96) ^ 576 * (P.p : ℝ) ^ (12 * k + 582)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 2; congr 1; ring
    have hlt3 := lt_of_mul_lt_mul_left hcomb (by positivity)
    have hsplit : (P.p : ℝ) ^ ((2 * k - 3) * 97) =
        (P.p : ℝ) ^ (182 * k - 873) * (P.p : ℝ) ^ (12 * k + 582) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at hlt3
    have hlt4 := lt_of_mul_lt_mul_right hlt3 (by positivity)
    have hle7k : (P.p : ℝ) ^ (7 * k) ≤ (P.p : ℝ) ^ (182 * k - 873) :=
      pow_le_pow_right₀ hp_gt1.le (by omega)
    have hpk83 : (P.p : ℝ) ^ k < K (1 / 96) ^ 83 :=
      lt_pow_of_pow_lt_pow_o2c hK1 (by decide : 0 < 7)
        (by rw [← pow_mul, mul_comm k 7]; exact lt_of_le_of_lt hle7k hlt4) (by decide)
    rw [Nat.cast_pow]
    calc (P.p : ℝ) ^ P.α ≤ ((P.p : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ hp_gt1.le (by omega)
      _ < (K (1 / 96) ^ 83) ^ 2 := pow_lt_pow_left₀ hpk83 (by positivity) (by decide)
      _ = K (1 / 96) ^ 166 := by rw [← pow_mul]
  -- Now `2 ≤ eA` and `eB = 1`!
  have heA2 : 2 ≤ eA := by
    have h1 := (prime_component_abc_two_primes_o2c K hABC P hpf_AB hne_AB 96 (by decide)).1
    omega
  have habcA_all := prime_component_abc_two_primes_o2c K hABC P hpf_AB hne_AB 96 (by decide)
  have hqA286 : (sA : ℝ) ^ 286 < K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97 := by
    have h480 : (sA : ℝ) ^ 480 ≤ (sA : ℝ) ^ ((2 * eA + 1) * 96) :=
      pow_le_pow_right₀ (by exact_mod_cast hsA_prime.one_lt.le) (by omega)
    have hlt := lt_of_le_of_lt h480 habcA_all.2.1
    have hL : (sA : ℝ) ^ 480 = (sA : ℝ) ^ 286 * (sA : ℝ) ^ 194 := by ring
    have hR : K (1 / 96) ^ 96 * ((sA : ℝ) ^ 2 * (P.p : ℝ) * (sB : ℝ)) ^ 97 =
        (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97) * (sA : ℝ) ^ 194 := by ring
    rw [hL, hR] at hlt
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  have hxy_A : (P.p : ℝ) ^ (189 * k - 383) * (y : ℝ) ^ 194 < K (1 / 96) ^ 96 * (x : ℝ) ^ 572 := by
    have h1 := pow_lt_pow_left₀ hqA_lo (by positivity) (by decide : 286 ≠ 0)
    have h2 := pow_lt_pow_left₀ hqB_hi (by positivity) (by decide : 97 ≠ 0)
    have hprod : (P.p : ℝ) ^ (286 * (k - 1)) * (y : ℝ) ^ 194 <
        K (1 / 96) ^ 96 * (x : ℝ) ^ 572 * (P.p : ℝ) ^ (97 * (k + 1)) := by
      calc (P.p : ℝ) ^ (286 * (k - 1)) * (y : ℝ) ^ 194
          = ((P.p : ℝ) ^ (k - 1)) ^ 286 * (y : ℝ) ^ 194 := by rw [← pow_mul, mul_comm]
        _ < ((sA : ℝ) * (x : ℝ) ^ 2) ^ 286 * (y : ℝ) ^ 194 :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (sA : ℝ) ^ 286 * (x : ℝ) ^ 572 * (y : ℝ) ^ 194 := by ring
        _ < (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97) * (x : ℝ) ^ 572 * (y : ℝ) ^ 194 := by gcongr
        _ = K (1 / 96) ^ 96 * (x : ℝ) ^ 572 * (P.p : ℝ) ^ 97 * ((sB : ℝ) * (y : ℝ) ^ 2) ^ 97 := by ring
        _ < K (1 / 96) ^ 96 * (x : ℝ) ^ 572 * (P.p : ℝ) ^ 97 * ((P.p : ℝ) ^ k) ^ 97 := by gcongr
        _ = K (1 / 96) ^ 96 * (x : ℝ) ^ 572 * (P.p : ℝ) ^ (97 * (k + 1)) := by
            rw [← pow_mul, mul_assoc (K (1 / 96) ^ 96 * (x : ℝ) ^ 572), ← pow_add]; congr 2; ring
    have hsplit : (P.p : ℝ) ^ (286 * (k - 1)) =
        (P.p : ℝ) ^ (189 * k - 383) * (P.p : ℝ) ^ (97 * (k + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at hprod
    have hprod' : ((P.p : ℝ) ^ (189 * k - 383) * (y : ℝ) ^ 194) * (P.p : ℝ) ^ (97 * (k + 1)) <
        (K (1 / 96) ^ 96 * (x : ℝ) ^ 572) * (P.p : ℝ) ^ (97 * (k + 1)) := by linarith
    exact lt_of_mul_lt_mul_right hprod' (by positivity)
  -- Case 3: `7 ≤ k` (`13 ≤ P.α`) — closes uniformly!
  by_cases hk7 : 7 ≤ k
  · have hx_le_v : (x : ℝ) ≤ (P.v : ℝ) := by rw [hv_eqR]; nlinarith
    have hstep1 : (P.p : ℝ) ^ (189 * k - 383) < K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by
      have hy_194 : (1 : ℝ) ≤ (y : ℝ) ^ 194 := one_le_pow₀ hy_ge1
      calc (P.p : ℝ) ^ (189 * k - 383) = (P.p : ℝ) ^ (189 * k - 383) * 1 := (mul_one _).symm
        _ ≤ (P.p : ℝ) ^ (189 * k - 383) * (y : ℝ) ^ 194 := mul_le_mul_of_nonneg_left hy_194 (by positivity)
        _ < K (1 / 96) ^ 96 * (x : ℝ) ^ 572 := hxy_A
        _ ≤ K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by gcongr
    have hpow97 := pow_lt_pow_left₀ hstep1 (by positivity) (by decide : 97 ≠ 0)
    have heul572 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 572 ≠ 0)
    have hcomb : (4 : ℝ) ^ (572 * 97) * (P.p : ℝ) ^ ((189 * k - 383) * 97) <
        K (1 / 96) ^ 64224 * (P.p : ℝ) ^ (1144 * k + 55484) := by
      calc (4 : ℝ) ^ (572 * 97) * (P.p : ℝ) ^ ((189 * k - 383) * 97)
          = (4 : ℝ) ^ (572 * 97) * ((P.p : ℝ) ^ (189 * k - 383)) ^ 97 := by rw [← pow_mul]
        _ < (4 : ℝ) ^ (572 * 97) * (K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 572 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < K (1 / 96) ^ (96 * 97) * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (2 * k + 97)) ^ 572 := by gcongr
        _ = K (1 / 96) ^ 64224 * (P.p : ℝ) ^ (1144 * k + 55484) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]; congr 2; ring
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (572 * 97) := one_le_pow₀ (by norm_num)
    have hlt3 : (P.p : ℝ) ^ ((189 * k - 383) * 97) <
        K (1 / 96) ^ 64224 * (P.p : ℝ) ^ (1144 * k + 55484) :=
      lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) h4ge1) hcomb
    have hsplit : (P.p : ℝ) ^ ((189 * k - 383) * 97) =
        (P.p : ℝ) ^ (17189 * k - 92635) * (P.p : ℝ) ^ (1144 * k + 55484) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at hlt3
    have hlt4 := lt_of_mul_lt_mul_right hlt3 (by positivity)
    have hle3900 : (P.p : ℝ) ^ (3900 * k) ≤ (P.p : ℝ) ^ (17189 * k - 92635) :=
      pow_le_pow_right₀ hp_gt1.le (by omega)
    have hpk17 : (P.p : ℝ) ^ k < K (1 / 96) ^ 17 :=
      lt_pow_of_pow_lt_pow_o2c hK1 (by decide : 0 < 3900)
        (by rw [← pow_mul, mul_comm k 3900]; exact lt_of_le_of_lt hle3900 hlt4) (by decide)
    rw [Nat.cast_pow]
    calc (P.p : ℝ) ^ P.α ≤ ((P.p : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ hp_gt1.le (by omega)
      _ < (K (1 / 96) ^ 17) ^ 2 := pow_lt_pow_left₀ hpk17 (by positivity) (by decide)
      _ ≤ K (1 / 96) ^ 166 := by rw [← pow_mul]; exact pow_le_pow_right₀ hK1 (by decide)
  -- Case 4: `k = 5` (`P.α = 9`), `eB = 1`, `2 ≤ eA`!
  have hk_5 : k = 5 := by have := P.hα4; omega
  have hα_9 : P.α = 9 := by omega
  -- Rewrite bounds for `k = 5`:
  have hxy_5 : (P.p : ℝ) ^ 562 * (y : ℝ) ^ 194 < K (1 / 96) ^ 96 * (x : ℝ) ^ 572 := by
    simpa only [hk_5] using hxy_A
  have heul_5 : (4 * (P.v : ℝ)) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 107 := by
    simpa only [hk_5] using heul96
  suffices hp_lt6 : (P.p : ℝ) < K (1 / 96) ^ 6 by
    rw [Nat.cast_pow, hα_9]
    calc (P.p : ℝ) ^ 9 < (K (1 / 96) ^ 6) ^ 9 := pow_lt_pow_left₀ hp_lt6 (by positivity) (by decide)
      _ ≤ K (1 / 96) ^ 166 := by rw [← pow_mul]; exact pow_le_pow_right₀ hK1 (by decide)
  -- Subcase 4a: `3 ≤ eA`
  by_cases heA3 : 3 ≤ eA
  · have hqA478 : (sA : ℝ) ^ 478 < K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97 := by
      have h672 : (sA : ℝ) ^ 672 ≤ (sA : ℝ) ^ ((2 * eA + 1) * 96) :=
        pow_le_pow_right₀ (by exact_mod_cast hsA_prime.one_lt.le) (by omega)
      have hlt := lt_of_le_of_lt h672 habcA_all.2.1
      have hL : (sA : ℝ) ^ 672 = (sA : ℝ) ^ 478 * (sA : ℝ) ^ 194 := by ring
      have hR : K (1 / 96) ^ 96 * ((sA : ℝ) ^ 2 * (P.p : ℝ) * (sB : ℝ)) ^ 97 =
          (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97) * (sA : ℝ) ^ 194 := by ring
      rw [hL, hR] at hlt
      exact lt_of_mul_lt_mul_right hlt (by positivity)
    have hstep : (P.p : ℝ) ^ 1330 < K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956 := by
      have hqA4 : (P.p : ℝ) ^ 4 < (sA : ℝ) * (x : ℝ) ^ 2 := by simpa only [hk_5] using hqA_lo
      have hqB5 : (sB : ℝ) * (y : ℝ) ^ 2 < (P.p : ℝ) ^ 5 := by simpa only [hk_5] using hqB_hi
      have h1 := pow_lt_pow_left₀ hqA4 (by positivity) (by decide : 478 ≠ 0)
      have h2 := pow_lt_pow_left₀ hqB5 (by positivity) (by decide : 97 ≠ 0)
      have hx_le_v : (x : ℝ) ≤ (P.v : ℝ) := by rw [hv_eqR]; nlinarith
      have hy194 : (1 : ℝ) ≤ (y : ℝ) ^ 194 := one_le_pow₀ hy_ge1
      have hprod : (P.p : ℝ) ^ 1330 * (P.p : ℝ) ^ 582 <
          (K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956) * (P.p : ℝ) ^ 582 := by
        calc (P.p : ℝ) ^ 1330 * (P.p : ℝ) ^ 582
            = ((P.p : ℝ) ^ 4) ^ 478 * 1 := by rw [← pow_mul, ← pow_add, mul_one]
          _ ≤ ((P.p : ℝ) ^ 4) ^ 478 * (y : ℝ) ^ 194 := mul_le_mul_of_nonneg_left hy194 (by positivity)
          _ < ((sA : ℝ) * (x : ℝ) ^ 2) ^ 478 * (y : ℝ) ^ 194 :=
              mul_lt_mul_of_pos_right h1 (by positivity)
          _ = (sA : ℝ) ^ 478 * (x : ℝ) ^ 956 * (y : ℝ) ^ 194 := by ring
          _ < (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97) * (x : ℝ) ^ 956 * (y : ℝ) ^ 194 := by gcongr
          _ = K (1 / 96) ^ 96 * (x : ℝ) ^ 956 * (P.p : ℝ) ^ 97 * ((sB : ℝ) * (y : ℝ) ^ 2) ^ 97 := by ring
          _ < K (1 / 96) ^ 96 * (x : ℝ) ^ 956 * (P.p : ℝ) ^ 97 * ((P.p : ℝ) ^ 5) ^ 97 := by gcongr
          _ ≤ (K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956) * (P.p : ℝ) ^ 582 := by
              have hx956 : (x : ℝ) ^ 956 ≤ (P.v : ℝ) ^ 956 := pow_le_pow_left₀ (by positivity) hx_le_v 956
              have hp582 : (P.p : ℝ) ^ 97 * ((P.p : ℝ) ^ 5) ^ 97 = (P.p : ℝ) ^ 582 := by
                rw [← pow_mul, ← pow_add]
              rw [mul_assoc (K (1 / 96) ^ 96 * (x : ℝ) ^ 956), hp582]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx956 (by positivity)) (by positivity)
      exact lt_of_mul_lt_mul_right hprod (by positivity)
    have hpow97 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 97 ≠ 0)
    have heul956 := pow_lt_pow_left₀ heul_5 (by positivity) (by decide : 956 ≠ 0)
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (956 * 97) := one_le_pow₀ (by norm_num)
    have hcomb : (P.p : ℝ) ^ 26718 * (P.p : ℝ) ^ 102292 < K (1 / 96) ^ 101088 * (P.p : ℝ) ^ 102292 := by
      calc (P.p : ℝ) ^ 26718 * (P.p : ℝ) ^ 102292
          = 1 * ((P.p : ℝ) ^ 1330) ^ 97 := by rw [one_mul, ← pow_mul, ← pow_add]
        _ ≤ (4 : ℝ) ^ (956 * 97) * ((P.p : ℝ) ^ 1330) ^ 97 := mul_le_mul_of_nonneg_right h4ge1 (by positivity)
        _ < (4 : ℝ) ^ (956 * 97) * (K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 956 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < K (1 / 96) ^ (96 * 97) * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 107) ^ 956 := by gcongr
        _ = K (1 / 96) ^ 101088 * (P.p : ℝ) ^ 102292 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
    have hlt := lt_of_mul_lt_mul_right hcomb (by positivity)
    exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt (by decide : 101088 ≤ 4 * 26718))
      (pow_le_pow_right₀ hK1 (by decide))
  -- Now `eA = 2`!
  have heA_2 : eA = 2 := by omega
  set aA : ℕ := (σ 1 (sA ^ (2 * eA))).factorization P.p
  set aB : ℕ := (σ 1 (sB ^ (2 * eB))).factorization P.p
  -- Subcase 4b: `1 ≤ aB`
  by_cases haB1 : 1 ≤ aB
  · have hp_le_7y4 : P.p ≤ 7 * y ^ 4 := by
      have hσ2 : σ 1 (sB ^ (2 * eB)) = sB ^ 2 + sB + 1 := by
        rw [heB1, mul_one, sigma_one_prime_pow hsB_prime]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hdvd_B : P.p ^ 1 ∣ sB ^ 2 + sB + 1 := by
        rw [← hσ2]; exact dvd_trans (pow_dvd_pow P.p haB1) (Nat.ordProj_dvd _ P.p)
      have hrec := half_eq_reciprocity_phi3_dvd_pure_nat.1 P.p 5 1 (y ^ 2) sB P.hp_prime (by omega)
        (pow_pos hy_pos 2) (by decide) (by rw [hk_5] at hB_fac; linarith) hdvd_B
      simpa only [pow_one, ← pow_mul] using hrec.2
    have hy766 : (P.p : ℝ) ^ 562 * (y : ℝ) ^ 766 < K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by
      calc (P.p : ℝ) ^ 562 * (y : ℝ) ^ 766
          = ((P.p : ℝ) ^ 562 * (y : ℝ) ^ 194) * (y : ℝ) ^ 572 := by ring
        _ < (K (1 / 96) ^ 96 * (x : ℝ) ^ 572) * (y : ℝ) ^ 572 :=
            mul_lt_mul_of_pos_right hxy_5 (by positivity)
        _ = K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by rw [hv_eqR, mul_pow]; ring
    have hpow97 := pow_lt_pow_left₀ hy766 (by positivity) (by decide : 97 ≠ 0)
    have heul572 := pow_lt_pow_left₀ heul_5 (by positivity) (by decide : 572 ≠ 0)
    have hy_step : (4 : ℝ) ^ (572 * 97) * (y : ℝ) ^ (766 * 97) <
        K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 6690 := by
      have hcomb : ((4 : ℝ) ^ (572 * 97) * (y : ℝ) ^ (766 * 97)) * (P.p : ℝ) ^ (562 * 97) <
          (K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 6690) * (P.p : ℝ) ^ (562 * 97) := by
        calc ((4 : ℝ) ^ (572 * 97) * (y : ℝ) ^ (766 * 97)) * (P.p : ℝ) ^ (562 * 97)
            = (4 : ℝ) ^ (572 * 97) * ((P.p : ℝ) ^ 562 * (y : ℝ) ^ 766) ^ 97 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; ring
          _ < (4 : ℝ) ^ (572 * 97) * (K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) ^ 97 :=
              mul_lt_mul_of_pos_left hpow97 (by positivity)
          _ = K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 572 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
          _ < K (1 / 96) ^ (96 * 97) * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 107) ^ 572 := by gcongr
          _ = (K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 6690) * (P.p : ℝ) ^ (562 * 97) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc (K (1 / 96) ^ 64224), ← pow_add,
                ← mul_assoc, ← pow_add]
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hy_step4 := pow_lt_pow_left₀ hy_step (by positivity) (by decide : 4 ≠ 0)
    have h7_le_4 : (7 : ℝ) ^ 766 ≤ (4 : ℝ) ^ 2288 := by
      have h7_lt16 : (7 : ℝ) ≤ (4 : ℝ) ^ 2 := by norm_num
      calc (7 : ℝ) ^ 766 ≤ ((4 : ℝ) ^ 2) ^ 766 := pow_le_pow_left₀ (by norm_num) h7_lt16 766
        _ = (4 : ℝ) ^ 1532 := by rw [← pow_mul]
        _ ≤ (4 : ℝ) ^ 2288 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hp_pow := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hp_le_7y4 : (P.p : ℝ) ≤ 7 * (y : ℝ) ^ 4) (766 * 97)
    have hfinal : (P.p : ℝ) ^ 47542 * (P.p : ℝ) ^ 26760 < K (1 / 96) ^ 256896 * (P.p : ℝ) ^ 26760 := by
      calc (P.p : ℝ) ^ 47542 * (P.p : ℝ) ^ 26760 = (P.p : ℝ) ^ (766 * 97) := by rw [← pow_add]
        _ ≤ (7 * (y : ℝ) ^ 4) ^ (766 * 97) := hp_pow
        _ = ((7 : ℝ) ^ 766) ^ 97 * ((y : ℝ) ^ (766 * 97)) ^ 4 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 2; ring
        _ ≤ ((4 : ℝ) ^ 2288) ^ 97 * ((y : ℝ) ^ (766 * 97)) ^ 4 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h7_le_4 97) (by positivity)
        _ = ((4 : ℝ) ^ (572 * 97) * (y : ℝ) ^ (766 * 97)) ^ 4 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; congr 1
        _ < (K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 6690) ^ 4 := hy_step4
        _ = K (1 / 96) ^ 256896 * (P.p : ℝ) ^ 26760 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have hlt := lt_of_mul_lt_mul_right hfinal (by positivity)
    exact lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt (by decide)
  -- Now `aB = 0`!
  have haB0 : aB = 0 := by omega
  -- Subcase 4c: `3 ≤ pureVPreimagesValSum P`
  by_cases hAp3 : 3 ≤ pureVPreimagesValSum P
  · have h96 := (pure_v_product_miracle_and_verrou_c_dominance K hABC P).2.1 (by omega) 96 (by decide)
    rw [hα_9] at h96
    have h2lt4 : (2 : ℝ) ^ 97 ≤ (4 : ℝ) ^ 194 := by
      rw [show (4 : ℝ) ^ 194 = ((4 : ℝ) ^ 2) ^ 97 by rw [← pow_mul]]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) 97
    have hA_le : (P.p : ℝ) ^ 291 ≤ (P.p : ℝ) ^ (97 * pureVPreimagesValSum P) :=
      pow_le_pow_right₀ hp_gt1.le (by omega)
    have h1 : (4 : ℝ) ^ 194 * (P.p : ℝ) ^ 291 <
        (4 : ℝ) ^ 194 * (K (1 / 96) ^ 192 * (P.p : ℝ) ^ 214) := by
      calc (4 : ℝ) ^ 194 * (P.p : ℝ) ^ 291
          ≤ (4 : ℝ) ^ 194 * (P.p : ℝ) ^ (97 * pureVPreimagesValSum P) :=
            mul_le_mul_of_nonneg_left hA_le (by positivity)
        _ < (2 : ℝ) ^ 97 * K (1 / 96) ^ 192 * (P.p : ℝ) ^ 214 := by
            simpa only [show 96 + 1 = 97 by decide, show 2 * 97 = 194 by decide,
              show 2 * 96 = 192 by decide, show 2 * (9 + 96 + 2) = 214 by decide] using h96
        _ ≤ (4 : ℝ) ^ 194 * (K (1 / 96) ^ 192 * (P.p : ℝ) ^ 214) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2lt4 (by positivity)) (by positivity)
    have h2 := lt_of_mul_lt_mul_left h1 (by positivity)
    have h3 : (P.p : ℝ) ^ 77 * (P.p : ℝ) ^ 214 < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 214 := by
      rwa [← pow_add]
    have h4 := lt_of_mul_lt_mul_right h3 (by positivity)
    exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) h4 (by decide : 192 ≤ 3 * 77))
      (pow_le_pow_right₀ hK1 (by decide))
  -- Now `pureVPreimagesValSum P ≤ 2`, so `7 ≤ aA`!
  have haA7 : 7 ≤ aA := by
    have hsum_all := (pure_v_product_miracle_and_verrou_c_dominance K hABC P).1.2
    rw [hpf_AB, Finset.sum_pair hne_AB, hα_9] at hsum_all
    dsimp only [aA, aB] at haB0 ⊢; omega
  -- Subcase 4d: `¬ sB ∣ σ 1 (sA ^ 4)` (`cA = 0`)
  by_cases hcA0 : ¬ sB ∣ σ 1 (sA ^ (2 * eA))
  · have habc_noB := habcA_all.2.2 hcA0
    have hqA286_noB : (sA : ℝ) ^ 286 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 := by
      have h480 : (sA : ℝ) ^ 480 = (sA : ℝ) ^ ((2 * eA + 1) * 96) := by rw [heA_2]
      rw [← h480] at habc_noB
      have hL : (sA : ℝ) ^ 480 = (sA : ℝ) ^ 286 * (sA : ℝ) ^ 194 := by ring
      have hR : K (1 / 96) ^ 96 * ((sA : ℝ) ^ 2 * (P.p : ℝ)) ^ 97 =
          (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (sA : ℝ) ^ 194 := by ring
      rw [hL, hR] at habc_noB
      exact lt_of_mul_lt_mul_right habc_noB (by positivity)
    have hstep : (P.p : ℝ) ^ 1047 < K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by
      have hqA4 : (P.p : ℝ) ^ 4 < (sA : ℝ) * (x : ℝ) ^ 2 := by simpa only [hk_5] using hqA_lo
      have h1 := pow_lt_pow_left₀ hqA4 (by positivity) (by decide : 286 ≠ 0)
      have hx_le_v : (x : ℝ) ≤ (P.v : ℝ) := by rw [hv_eqR]; nlinarith
      have hmul : (P.p : ℝ) ^ 1047 * (P.p : ℝ) ^ 97 < (K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) * (P.p : ℝ) ^ 97 := by
        calc (P.p : ℝ) ^ 1047 * (P.p : ℝ) ^ 97 = ((P.p : ℝ) ^ 4) ^ 286 := by rw [← pow_add, ← pow_mul]
          _ < ((sA : ℝ) * (x : ℝ) ^ 2) ^ 286 := h1
          _ = (sA : ℝ) ^ 286 * (x : ℝ) ^ 572 := by ring
          _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (x : ℝ) ^ 572 := by gcongr
          _ ≤ (K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) * (P.p : ℝ) ^ 97 := by
              have hx572 : (x : ℝ) ^ 572 ≤ (P.v : ℝ) ^ 572 := pow_le_pow_left₀ (by positivity) hx_le_v 572
              nlinarith [pow_pos (by linarith : (0 : ℝ) < K (1 / 96)) 96,
                pow_pos (by positivity : (0 : ℝ) < (P.p : ℝ)) 97]
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have hpow97 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 97 ≠ 0)
    have heul572 := pow_lt_pow_left₀ heul_5 (by positivity) (by decide : 572 ≠ 0)
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (572 * 97) := one_le_pow₀ (by norm_num)
    have hcomb : (P.p : ℝ) ^ 40355 * (P.p : ℝ) ^ 61204 < K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 61204 := by
      calc (P.p : ℝ) ^ 40355 * (P.p : ℝ) ^ 61204 = 1 * ((P.p : ℝ) ^ 1047) ^ 97 := by
            rw [one_mul, ← pow_mul, ← pow_add]
        _ ≤ (4 : ℝ) ^ (572 * 97) * ((P.p : ℝ) ^ 1047) ^ 97 := mul_le_mul_of_nonneg_right h4ge1 (by positivity)
        _ < (4 : ℝ) ^ (572 * 97) * (K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 572 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < K (1 / 96) ^ (96 * 97) * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 107) ^ 572 := by gcongr
        _ = K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 61204 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
    have hlt := lt_of_mul_lt_mul_right hcomb (by positivity)
    exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt (by decide : 64224 ≤ 2 * 40355))
      (pow_le_pow_right₀ hK1 (by decide))
  -- Subcase 4e: `sB ∣ σ 1 (sA ^ 4)` (`1 ≤ cA`) — `x` and `y` BOTH CANCEL OUT!
  push_neg at hcA0
  have hcop_p7_sB : Nat.Coprime (P.p ^ 7) sB := by
    have hcop_psB : Nat.Coprime P.p sB :=
      P.hcop.coprime_dvd_right (dvd_trans (hPs ▸ dvd_mul_left sB sA)
        (by dsimp only [OddPerfectParams.m]; exact dvd_mul_of_dvd_left (dvd_mul_right P.s P.u) P.v))
    exact hcop_psB.pow_left 7
  have hmul_dvd : P.p ^ 7 * sB ∣ σ 1 (sA ^ 4) := by
    have hp7 : P.p ^ 7 ∣ σ 1 (sA ^ 4) := by
      have : P.p ^ aA ∣ σ 1 (sA ^ 4) := by
        have := Nat.ordProj_dvd (σ 1 (sA ^ (2 * eA))) P.p; rwa [heA_2] at this
      exact dvd_trans (pow_dvd_pow P.p haA7) this
    rw [heA_2] at hcA0
    exact hcop_p7_sB.mul_dvd_of_dvd_of_dvd hp7 hcA0
  have hx8 : (x : ℝ) ^ 8 < 64 * (P.p : ℝ) ^ 4 * (y : ℝ) ^ 2 := by
    have hle_σ : P.p ^ 7 * sB < 2 * sA ^ 4 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_o2c hsA_prime 4) hmul_dvd)
        (sigma_prime_pow_lt_two_pow_o2c hsA_prime)
    have hle_σR : (P.p : ℝ) ^ 7 * (sB : ℝ) < 2 * (sA : ℝ) ^ 4 := by exact_mod_cast hle_σ
    have hqA4 : (sA : ℝ) * (x : ℝ) ^ 2 < 2 * (P.p : ℝ) ^ 4 := by simpa only [hk_5] using hqA_hi
    have hqB5 : (P.p : ℝ) ^ 5 < 2 * (sB : ℝ) * (y : ℝ) ^ 2 := by simpa only [hk_5] using hqB_lo
    have hqA4_p := pow_lt_pow_left₀ hqA4 (by positivity) (by decide : 4 ≠ 0)
    have hmul : (P.p : ℝ) ^ 12 * (x : ℝ) ^ 8 < (64 * (P.p : ℝ) ^ 4 * (y : ℝ) ^ 2) * (P.p : ℝ) ^ 12 := by
      calc (P.p : ℝ) ^ 12 * (x : ℝ) ^ 8 = (P.p : ℝ) ^ 7 * (P.p : ℝ) ^ 5 * (x : ℝ) ^ 8 := by ring
        _ < (P.p : ℝ) ^ 7 * (2 * (sB : ℝ) * (y : ℝ) ^ 2) * (x : ℝ) ^ 8 := by gcongr
        _ = 2 * (y : ℝ) ^ 2 * ((P.p : ℝ) ^ 7 * (sB : ℝ)) * (x : ℝ) ^ 8 := by ring
        _ < 2 * (y : ℝ) ^ 2 * (2 * (sA : ℝ) ^ 4) * (x : ℝ) ^ 8 := by gcongr
        _ = 4 * (y : ℝ) ^ 2 * ((sA : ℝ) * (x : ℝ) ^ 2) ^ 4 := by ring
        _ < 4 * (y : ℝ) ^ 2 * (2 * (P.p : ℝ) ^ 4) ^ 4 := by gcongr
        _ = (64 * (P.p : ℝ) ^ 4 * (y : ℝ) ^ 2) * (P.p : ℝ) ^ 12 := by ring
    exact lt_of_mul_lt_mul_right (by linarith : (x : ℝ) ^ 8 * (P.p : ℝ) ^ 12 < _) (by positivity)
  have hxy_5_4 := pow_lt_pow_left₀ hxy_5 (by positivity) (by decide : 4 ≠ 0)
  have hx8_286 := pow_lt_pow_left₀ hx8 (by positivity) (by decide : 286 ≠ 0)
  have h64_lt : (64 : ℝ) < K (1 / 96) ^ 2 := by
    calc (64 : ℝ) < 10 ^ 2 := by norm_num
      _ < K (1 / 96) ^ 2 := pow_lt_pow_left₀ hK10 (by norm_num) (by decide)
  have hy204 : (1 : ℝ) ≤ (y : ℝ) ^ 204 := one_le_pow₀ hy_ge1
  have hfinal : (P.p : ℝ) ^ 1104 * ((P.p : ℝ) ^ 1144 * (y : ℝ) ^ 572) <
      K (1 / 96) ^ 956 * ((P.p : ℝ) ^ 1144 * (y : ℝ) ^ 572) := by
    calc (P.p : ℝ) ^ 1104 * ((P.p : ℝ) ^ 1144 * (y : ℝ) ^ 572)
        = (P.p : ℝ) ^ 2248 * (y : ℝ) ^ 572 * 1 := by ring
      _ ≤ (P.p : ℝ) ^ 2248 * (y : ℝ) ^ 572 * (y : ℝ) ^ 204 :=
          mul_le_mul_of_nonneg_left hy204 (by positivity)
      _ = ((P.p : ℝ) ^ 562 * (y : ℝ) ^ 194) ^ 4 := by ring
      _ < (K (1 / 96) ^ 96 * (x : ℝ) ^ 572) ^ 4 := hxy_5_4
      _ = K (1 / 96) ^ 384 * ((x : ℝ) ^ 8) ^ 286 := by ring
      _ < K (1 / 96) ^ 384 * (64 * (P.p : ℝ) ^ 4 * (y : ℝ) ^ 2) ^ 286 :=
          mul_lt_mul_of_pos_left hx8_286 (by positivity)
      _ = K (1 / 96) ^ 384 * (64 : ℝ) ^ 286 * ((P.p : ℝ) ^ 1144 * (y : ℝ) ^ 572) := by ring
      _ < K (1 / 96) ^ 384 * (K (1 / 96) ^ 2) ^ 286 * ((P.p : ℝ) ^ 1144 * (y : ℝ) ^ 572) := by
          gcongr
      _ = K (1 / 96) ^ 956 * ((P.p : ℝ) ^ 1144 * (y : ℝ) ^ 572) := by
          rw [← pow_mul, ← pow_add]
  have hlt := lt_of_mul_lt_mul_right hfinal (by positivity)
  exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt (by decide : 956 ≤ 1 * 1104))
    (pow_le_pow_right₀ hK1 (by decide))

/-- **[Bloc 2 — Thm 5 (Cas `3 ≤ sB` et `P.α = 5` à `N = 96`)]** :
Pour `P.α = 5` (`k = 3`, `13 ≤ s₁` force automatiquement `s₀ ∣ 3` et `s₁ = g * sB`),
si `omega P.index ≤ 2`, alors **`(P.p : ℝ) < K (1 / 96) ^ 12`**,
**`((P.p ^ 5 : ℕ) : ℝ) < K (1 / 96) ^ 60`** et **`(radical P.index : ℝ) < K (1 / 96) ^ 60`**
(valable en Verrou B ET Verrou C, ZERO `Poly = 0`). -/
theorem alpha_five_omega_index_eq_two_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hω2 : omega P.index ≤ 2) :
    (P.p : ℝ) < K (1 / 96) ^ 12 ∧
    ((P.p ^ 5 : ℕ) : ℝ) < K (1 / 96) ^ 60 ∧
    (radical P.index : ℝ) < K (1 / 96) ^ 60 := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hK10 : (10 : ℝ) < K (1 / 96) := (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hK1 : (1 : ℝ) ≤ K (1 / 96) := by linarith
  have hp_gt1 : (1 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_lt
  obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
      hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
      hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, _, hF0, hF1, hF2, hB_fac, hsBy2, hPs, hPv,
      hs₁_ge13, hs₂_ge3, _, _, _, _, hsB_ge7, _, _, _, _, _⟩ :=
    alpha_five_exact_three_factorization n P hα5
  obtain ⟨hg_dvd3, hsB_g2, _, _, _⟩ :=
    alpha_five_pairwise_product_and_eisenstein_tight P hα5
      hs₀_pos hs₁_pos hs₂_pos hsB_pos hy₀_pos hz₁_pos hz₂_pos hy_pos
      hs₀_sf hs₁_sf hs₂_sf hsB_sf hF0 hF1 hF2 hsBy2 hPs
  -- `s₂` and `sB` are coprime (`s₂ | P.p^2+P.p+1`, `sB | P.p^3+1`, both odd):
  have hcop_s2B : Nat.Coprime s₂ sB := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set r := (Nat.gcd s₂ sB).minFac
    have hr_p : r.Prime := Nat.minFac_prime hne1
    have hr_s2 : r ∣ s₂ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hr_sB : r ∣ sB := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hr_p3_sub : r ∣ P.p ^ 3 - 1 := by
      have h1 : P.p ^ 3 - 1 = (P.p - 1) * (P.p ^ 2 + P.p + 1) := by
        zify [(by omega : 1 ≤ P.p), (by nlinarith : 1 ≤ P.p ^ 3)]; ring
      rw [h1]; exact dvd_mul_of_dvd_right (dvd_trans hr_s2 ⟨z₂ ^ 2, hF2⟩) _
    have hr_p3_add : r ∣ P.p ^ 3 + 1 := dvd_trans hr_sB ⟨2 * y ^ 2, by linarith⟩
    have hr_2 : r ∣ 2 := by
      have : (P.p ^ 3 - 1) + 2 = P.p ^ 3 + 1 := by have : 1 ≤ P.p ^ 3 := by positivity; omega
      exact (Nat.dvd_add_right hr_p3_sub).mp (this.symm ▸ hr_p3_add)
    have hr_eq2 : r = 2 := (Nat.dvd_prime Nat.prime_two).mp hr_2 |>.resolve_left hr_p.ne_one
    have h2_n : 2 ∣ n := by
      have h2_s : 2 ∣ P.s := hr_eq2 ▸ hPs ▸ dvd_mul_of_dvd_left hr_s2 sB
      have h2_m : 2 ∣ P.m := dvd_trans h2_s (by dsimp only [OddPerfectParams.m]; exact dvd_mul_of_dvd_left (dvd_mul_right P.s P.u) P.v)
      rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow h2_m (by decide)) _
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2_n)
  -- As in Thm 4, `s₂` and `sB` are distinct odd primes with `P.index.primeFactors = {s₂, sB}`!
  have hdisj_2B : Disjoint s₂.primeFactors sB.primeFactors := by
    rw [Finset.disjoint_left]
    intro r hr2 hrB
    exact (Nat.prime_of_mem_primeFactors hr2).not_dvd_one (hcop_s2B.gcd_eq_one ▸
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr2) (Nat.dvd_of_mem_primeFactors hrB))
  have hs_sub_d : (s₂ * sB).primeFactors ⊆ P.index.primeFactors := by
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      dvd_trans (Nat.dvd_of_mem_primeFactors hr) (hPs ▸ dvd_mul_right P.s (P.u ^ 2)),
      (index_pos_o2c P).ne'⟩
  have hω_s2_ge1 : 1 ≤ omega s₂ := by
    unfold omega; exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hω_sB_ge1 : 1 ≤ omega sB := by
    unfold omega; exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hcard_sum : s₂.primeFactors.card + sB.primeFactors.card ≤ P.index.primeFactors.card := by
    calc s₂.primeFactors.card + sB.primeFactors.card
        = (s₂.primeFactors ∪ sB.primeFactors).card := (Finset.card_union_of_disjoint hdisj_2B).symm
      _ = (s₂ * sB).primeFactors.card := by rw [Nat.primeFactors_mul hs₂_pos.ne' hsB_pos.ne']
      _ ≤ P.index.primeFactors.card := Finset.card_le_card hs_sub_d
  have hs₂_prime : s₂.Prime :=
    prime_of_omega_eq_one_squarefree_o2c hs₂_ge3 hs₂_sf (by unfold omega at hω2 hω_s2_ge1 hω_sB_ge1 ⊢; omega)
  have hsB_prime : sB.Prime :=
    prime_of_omega_eq_one_squarefree_o2c (by omega) hsB_sf (by unfold omega at hω2 hω_s2_ge1 hω_sB_ge1 ⊢; omega)
  have hne_2B : s₂ ≠ sB := fun h ↦ by
    rw [h] at hcop_s2B
    exact hsB_prime.not_dvd_one (hcop_s2B.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl sB) (dvd_refl sB))
  have hpf_2B : P.index.primeFactors = {s₂, sB} := by
    have hsub : ({s₂, sB} : Finset ℕ) ⊆ P.index.primeFactors := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · exact hs_sub_d (Nat.mem_primeFactors.mpr ⟨hs₂_prime, dvd_mul_right s₂ sB, (Nat.mul_pos hs₂_pos hsB_pos).ne'⟩)
      · rw [Finset.mem_singleton.mp hr2]
        exact hs_sub_d (Nat.mem_primeFactors.mpr ⟨hsB_prime, dvd_mul_left sB s₂, (Nat.mul_pos hs₂_pos hsB_pos).ne'⟩)
    have hcard_eq : ({s₂, sB} : Finset ℕ).card = P.index.primeFactors.card := by
      rw [Finset.card_pair hne_2B]; unfold omega at hω2 hω_s2_ge1 hω_sB_ge1; omega
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
  have hpf_B2 : P.index.primeFactors = {sB, s₂} := by rw [hpf_2B, Finset.pair_comm]
  have hrad_lt_p5 : radical P.index < P.p ^ 5 := by
    have hrad_eq : radical P.index = P.s := by
      unfold radical; rw [hpf_2B, Finset.prod_pair hne_2B, hPs]
    rw [hrad_eq]
    have h1 : 2 * P.s * P.v ^ 2 = σ 1 (P.p ^ 5) := by rw [← hα5]; exact P.hsigma_p.symm
    have h2 : σ 1 (P.p ^ 5) < 2 * P.p ^ 5 := sigma_prime_pow_lt_two_pow_o2c P.hp_prime
    have hv1 : 1 ≤ P.v ^ 2 := Nat.one_le_pow 2 P.v P.hv_pos
    nlinarith
  -- Key miracle from `13 ≤ s₁`: `s₀ = g ∣ 3` and `s₁ = g * sB` (`g ∈ {1, 3}`)!
  set g : ℕ := Nat.gcd s₀ s₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s₁ hs₀_pos
  have hg_le3 : g ≤ 3 := Nat.le_of_dvd (by decide) hg_dvd3
  have hs0_eq_g : s₀ = g ∧ s₁ = g * sB := by
    obtain ⟨u₀, hu₀⟩ := Nat.gcd_dvd_left s₀ s₁
    obtain ⟨u₁, hu₁⟩ := Nat.gcd_dvd_right s₀ s₁
    have hprod : sB = u₀ * u₁ := by
      have h1 : sB * g ^ 2 = (u₀ * u₁) * g ^ 2 := by
        calc sB * g ^ 2 = s₀ * s₁ := hsB_g2
          _ = (g * u₀) * (g * u₁) := by rw [hu₀, hu₁]
          _ = (u₀ * u₁) * g ^ 2 := by ring
      exact Nat.mul_right_cancel (pow_pos hg_pos 2) h1
    have hu₁_gt1 : 1 < u₁ := by nlinarith
    rcases (Nat.dvd_prime hsB_prime).mp ⟨u₁, hprod⟩ with hu₀1 | hu₀_eq
    · rw [hu₀1, one_mul] at hprod
      rw [hu₀, hu₀1, mul_one, hu₁, ← hprod]; exact ⟨rfl, rfl⟩
    · rw [hu₀_eq] at hprod
      have : u₁ = 1 := Nat.mul_left_cancel hsB_pos (by linarith)
      omega
  have hy_eq : y = g * y₀ * z₁ := by
    have hsq : y ^ 2 = (g * y₀ * z₁) ^ 2 := by
      have h1 : sB * y ^ 2 = sB * (g * y₀ * z₁) ^ 2 := by
        calc sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 := hsBy2
          _ = (sB * g ^ 2) * (y₀ * z₁) ^ 2 := by rw [hsB_g2]
          _ = sB * (g * y₀ * z₁) ^ 2 := by ring
      exact Nat.mul_left_cancel hsB_pos h1
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  -- Crucial inequality: `P.p * (z₁ * z₂) ^ 2 < 6 * P.v ^ 2`!
  have hp_z1z2_lt : (P.p : ℝ) * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 2 < 6 * (P.v : ℝ) ^ 2 := by
    have h2_p1 : 2 ∣ P.p + 1 := by have := P.hp4; omega
    have hp1_eq : P.p + 1 = 2 * g * y₀ ^ 2 := by
      have h := Nat.mul_div_cancel' h2_p1; rw [hF0, hs0_eq_g.1] at h; linarith
    have hp_lt_6y0 : P.p < 6 * y₀ ^ 2 := by nlinarith
    have hnat : P.p * (z₁ * z₂) ^ 2 < 6 * P.v ^ 2 := by
      calc P.p * (z₁ * z₂) ^ 2 < (6 * y₀ ^ 2) * (z₁ * z₂) ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hp_lt_6y0 (pow_pos (Nat.mul_pos hz₁_pos hz₂_pos) 2)
        _ = 6 * (z₂ * (1 * y₀ * z₁)) ^ 2 := by ring
        _ ≤ 6 * (z₂ * (g * y₀ * z₁)) ^ 2 := by
            refine Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left ?_ 2)
            exact Nat.mul_le_mul_left z₂ (Nat.mul_le_mul_right z₁ (Nat.mul_le_mul_right y₀ hg_pos))
        _ = 6 * P.v ^ 2 := by rw [hPv, hy_eq]
    exact_mod_cast hnat
  -- Suffices to prove `(P.p : ℝ) < K (1 / 96) ^ 12`!
  suffices hp_12 : (P.p : ℝ) < K (1 / 96) ^ 12 by
    have hp5_60 : ((P.p ^ 5 : ℕ) : ℝ) < K (1 / 96) ^ 60 := by
      rw [Nat.cast_pow]
      calc (P.p : ℝ) ^ 5 < (K (1 / 96) ^ 12) ^ 5 := pow_lt_pow_left₀ hp_12 (by positivity) (by decide)
        _ = K (1 / 96) ^ 60 := by rw [← pow_mul]
    exact ⟨hp_12, hp5_60, lt_trans (by exact_mod_cast hrad_lt_p5) hp5_60⟩
  -- Common bounds at N = 96:
  have heul96 : (4 * (P.v : ℝ)) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
    have h := (alpha_ge_five_euler_abc_four_v_param K hABC P (by omega) 96 (by decide)).1
    simpa only [hα5] using h
  have hqA_lo : (P.p : ℝ) ^ 2 < (s₂ : ℝ) * (z₂ : ℝ) ^ 2 := by
    have : P.p ^ 2 < s₂ * z₂ ^ 2 := by rw [← hF2]; omega
    exact_mod_cast this
  have hqA_hi : (s₂ : ℝ) * (z₂ : ℝ) ^ 2 < 2 * (P.p : ℝ) ^ 2 := by
    have : s₂ * z₂ ^ 2 < 2 * P.p ^ 2 := by rw [← hF2]; nlinarith
    exact_mod_cast this
  have hqB_lo : (P.p : ℝ) ^ 2 < 6 * (sB : ℝ) * (z₁ : ℝ) ^ 2 := by
    have : P.p ^ 2 < 6 * sB * z₁ ^ 2 := by
      have h1 : P.p ^ 2 < 2 * (P.p ^ 2 - P.p + 1) := by
        zify [(by nlinarith : P.p ≤ P.p ^ 2)]; nlinarith
      rw [hF1, hs0_eq_g.2] at h1; nlinarith
    exact_mod_cast this
  have hqB_hi : (sB : ℝ) * (z₁ : ℝ) ^ 2 < (P.p : ℝ) ^ 2 := by
    have : sB * z₁ ^ 2 < P.p ^ 2 := by
      have h1 : P.p ^ 2 - P.p + 1 < P.p ^ 2 := by
        zify [(by nlinarith : P.p ≤ P.p ^ 2)]; nlinarith
      rw [hF1, hs0_eq_g.2] at h1; nlinarith
    exact_mod_cast this
  have h3sq_lt : (3 : ℝ) ^ 2 < K (1 / 96) := by linarith
  have hz1_ge1 : (1 : ℝ) ≤ (z₁ : ℝ) := by exact_mod_cast hz₁_pos
  have hz2_ge1 : (1 : ℝ) ≤ (z₂ : ℝ) := by exact_mod_cast hz₂_pos
  -- If `3 ≤ pureVPreimagesValSum P`, done immediately by Thm 2 (`p < K(1/96)^3 < K^12`)!
  by_cases hAp3 : 3 ≤ pureVPreimagesValSum P
  · exact lt_of_lt_of_le ((pure_v_product_miracle_and_verrou_c_dominance K hABC P).2.2.2 hα5 hAp3).2
      (pow_le_pow_right₀ hK1 (by decide))
  set eA : ℕ := P.m.factorization s₂
  set eB : ℕ := P.m.factorization sB
  set aA : ℕ := (σ 1 (s₂ ^ (2 * eA))).factorization P.p
  set aB : ℕ := (σ 1 (sB ^ (2 * eB))).factorization P.p
  have hsum_all := (pure_v_product_miracle_and_verrou_c_dominance K hABC P).1.2
  have hsum_5 : pureVPreimagesValSum P + aA + aB = 5 := by
    rw [hpf_2B, Finset.sum_pair hne_2B, hα5] at hsum_all
    dsimp only [aA, aB]; omega
  have habcA_all := prime_component_abc_two_primes_o2c K hABC P hpf_2B hne_2B 96 (by decide)
  have habcB_all := prime_component_abc_two_primes_o2c K hABC P hpf_B2 hne_2B.symm 96 (by decide)
  -- Case 1: `eA = 1 ∧ eB = 1` — impossible because T19 forces `aA ≤ 1` and `aB ≤ 1`, contradicting `pureV ≤ 2`!
  by_cases h11 : eA = 1 ∧ eB = 1
  · exfalso
    have hqA_sv : s₂ ∣ P.s * P.v := dvd_mul_of_dvd_left (hPs ▸ dvd_mul_right s₂ sB) P.v
    have hqB_sv : sB ∣ P.s * P.v := dvd_mul_of_dvd_left (hPs ▸ dvd_mul_left sB s₂) P.v
    have hno2_A : ¬ (P.p ^ 2 ∣ s₂ ^ 2 + s₂ + 1) := by
      have h := (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P (by omega) hs₂_prime hqA_sv).1
        (by rw [hα5])
      rw [hα5] at h; exact h
    have hno2_B : ¬ (P.p ^ 2 ∣ sB ^ 2 + sB + 1) := by
      have h := (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P (by omega) hsB_prime hqB_sv).1
        (by rw [hα5])
      rw [hα5] at h; exact h
    have haA1 : aA ≤ 1 := by
      by_contra h2
      have hσ2 : σ 1 (s₂ ^ (2 * eA)) = s₂ ^ 2 + s₂ + 1 := by
        rw [h11.1, mul_one, sigma_one_prime_pow hs₂_prime]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      exact hno2_A (hσ2 ▸ dvd_trans (pow_dvd_pow P.p (by omega)) (Nat.ordProj_dvd _ P.p))
    have haB1 : aB ≤ 1 := by
      by_contra h2
      have hσ2 : σ 1 (sB ^ (2 * eB)) = sB ^ 2 + sB + 1 := by
        rw [h11.2, mul_one, sigma_one_prime_pow hsB_prime]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      exact hno2_B (hσ2 ▸ dvd_trans (pow_dvd_pow P.p (by omega)) (Nat.ordProj_dvd _ P.p))
    omega
  -- Helper inequalities when `2 ≤ eA` or `2 ≤ eB`:
  have hxy_A_of_eA2 : 2 ≤ eA →
      (P.p : ℝ) ^ 281 * (z₁ : ℝ) ^ 194 < K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 572 := by
    intro heA2
    have hqA286 : (s₂ : ℝ) ^ 286 < K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97 := by
      have h480 : (s₂ : ℝ) ^ 480 ≤ (s₂ : ℝ) ^ ((2 * eA + 1) * 96) :=
        pow_le_pow_right₀ (by exact_mod_cast hs₂_prime.one_lt.le) (by omega)
      have hlt := lt_of_le_of_lt h480 habcA_all.2.1
      have hL : (s₂ : ℝ) ^ 480 = (s₂ : ℝ) ^ 286 * (s₂ : ℝ) ^ 194 := by ring
      have hR : K (1 / 96) ^ 96 * ((s₂ : ℝ) ^ 2 * (P.p : ℝ) * (sB : ℝ)) ^ 97 =
          (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97) * (s₂ : ℝ) ^ 194 := by ring
      rw [hL, hR] at hlt; exact lt_of_mul_lt_mul_right hlt (by positivity)
    have h1 := pow_lt_pow_left₀ hqA_lo (by positivity) (by decide : 286 ≠ 0)
    have h2 := pow_lt_pow_left₀ hqB_hi (by positivity) (by decide : 97 ≠ 0)
    have hmul : ((P.p : ℝ) ^ 281 * (z₁ : ℝ) ^ 194) * (P.p : ℝ) ^ 291 <
        (K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 572) * (P.p : ℝ) ^ 291 := by
      calc ((P.p : ℝ) ^ 281 * (z₁ : ℝ) ^ 194) * (P.p : ℝ) ^ 291
          = ((P.p : ℝ) ^ 2) ^ 286 * (z₁ : ℝ) ^ 194 := by ring
        _ < ((s₂ : ℝ) * (z₂ : ℝ) ^ 2) ^ 286 * (z₁ : ℝ) ^ 194 := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (s₂ : ℝ) ^ 286 * (z₂ : ℝ) ^ 572 * (z₁ : ℝ) ^ 194 := by ring
        _ < (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97) * (z₂ : ℝ) ^ 572 * (z₁ : ℝ) ^ 194 := by gcongr
        _ = K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 572 * (P.p : ℝ) ^ 97 * ((sB : ℝ) * (z₁ : ℝ) ^ 2) ^ 97 := by ring
        _ < K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 572 * (P.p : ℝ) ^ 97 * ((P.p : ℝ) ^ 2) ^ 97 := by gcongr
        _ = (K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 572) * (P.p : ℝ) ^ 291 := by ring
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  have hxy_B_of_eB2 : 2 ≤ eB →
      (P.p : ℝ) ^ 281 * (z₂ : ℝ) ^ 194 < 6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 96 * (z₁ : ℝ) ^ 572 := by
    intro heB2
    have hqB286 : (sB : ℝ) ^ 286 < K (1 / 96) ^ 96 * ((P.p : ℝ) * (s₂ : ℝ)) ^ 97 := by
      have h480 : (sB : ℝ) ^ 480 ≤ (sB : ℝ) ^ ((2 * eB + 1) * 96) :=
        pow_le_pow_right₀ (by exact_mod_cast hsB_prime.one_lt.le) (by omega)
      have hlt := lt_of_le_of_lt h480 habcB_all.2.1
      have hL : (sB : ℝ) ^ 480 = (sB : ℝ) ^ 286 * (sB : ℝ) ^ 194 := by ring
      have hR : K (1 / 96) ^ 96 * ((sB : ℝ) ^ 2 * (P.p : ℝ) * (s₂ : ℝ)) ^ 97 =
          (K (1 / 96) ^ 96 * ((P.p : ℝ) * (s₂ : ℝ)) ^ 97) * (sB : ℝ) ^ 194 := by ring
      rw [hL, hR] at hlt; exact lt_of_mul_lt_mul_right hlt (by positivity)
    have h1 := pow_lt_pow_left₀ hqB_lo (by positivity) (by decide : 286 ≠ 0)
    have h2 := pow_lt_pow_left₀ hqA_hi (by positivity) (by decide : 97 ≠ 0)
    have hmul : ((P.p : ℝ) ^ 281 * (z₂ : ℝ) ^ 194) * (P.p : ℝ) ^ 291 <
        (6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 96 * (z₁ : ℝ) ^ 572) * (P.p : ℝ) ^ 291 := by
      calc ((P.p : ℝ) ^ 281 * (z₂ : ℝ) ^ 194) * (P.p : ℝ) ^ 291
          = ((P.p : ℝ) ^ 2) ^ 286 * (z₂ : ℝ) ^ 194 := by ring
        _ < (6 * (sB : ℝ) * (z₁ : ℝ) ^ 2) ^ 286 * (z₂ : ℝ) ^ 194 := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 6 ^ 286 * (z₁ : ℝ) ^ 572 * (sB : ℝ) ^ 286 * (z₂ : ℝ) ^ 194 := by ring
        _ < 6 ^ 286 * (z₁ : ℝ) ^ 572 * (K (1 / 96) ^ 96 * ((P.p : ℝ) * (s₂ : ℝ)) ^ 97) *
              (z₂ : ℝ) ^ 194 := by gcongr
        _ = 6 ^ 286 * (z₁ : ℝ) ^ 572 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 *
              ((s₂ : ℝ) * (z₂ : ℝ) ^ 2) ^ 97 := by ring
        _ < 6 ^ 286 * (z₁ : ℝ) ^ 572 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 *
              (2 * (P.p : ℝ) ^ 2) ^ 97 := by gcongr
        _ = (6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 96 * (z₁ : ℝ) ^ 572) * (P.p : ℝ) ^ 291 := by ring
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  -- Case 2: `2 ≤ eA ∧ 2 ≤ eB`
  by_cases h22 : 2 ≤ eA ∧ 2 ≤ eB
  · have hA := hxy_A_of_eA2 h22.1
    have hB := hxy_B_of_eB2 h22.2
    have hprod : (P.p : ℝ) ^ 562 < 6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 192 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 378 := by
      have hm := mul_lt_mul'' hA hB (by positivity) (by positivity)
      have hL : (P.p : ℝ) ^ 281 * (z₁ : ℝ) ^ 194 * ((P.p : ℝ) ^ 281 * (z₂ : ℝ) ^ 194) =
          (P.p : ℝ) ^ 562 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 194 := by ring
      have hR : K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 572 *
            (6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 96 * (z₁ : ℝ) ^ 572) =
          (6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 192 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 378) *
            ((z₁ : ℝ) * (z₂ : ℝ)) ^ 194 := by ring
      rw [hL, hR] at hm
      exact lt_of_mul_lt_mul_right hm (by positivity)
    have hz189 := pow_lt_pow_left₀ hp_z1z2_lt (by positivity) (by decide : 189 ≠ 0)
    have hstep : (P.p : ℝ) ^ 751 < 6 ^ 475 * 2 ^ 97 * K (1 / 96) ^ 192 * (P.v : ℝ) ^ 378 := by
      calc (P.p : ℝ) ^ 751 = (P.p : ℝ) ^ 562 * (P.p : ℝ) ^ 189 := by ring
        _ < (6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 192 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 378) * (P.p : ℝ) ^ 189 :=
            mul_lt_mul_of_pos_right hprod (by positivity)
        _ = 6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 192 * ((P.p : ℝ) * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 2) ^ 189 := by ring
        _ < 6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 192 * (6 * (P.v : ℝ) ^ 2) ^ 189 := by gcongr
        _ = 6 ^ 475 * 2 ^ 97 * K (1 / 96) ^ 192 * (P.v : ℝ) ^ 378 := by ring
    have hpow97 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 97 ≠ 0)
    have heul378 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 378 ≠ 0)
    have hconst : (6 : ℝ) ^ 475 * (2 : ℝ) ^ 97 ≤ (4 : ℝ) ^ 378 * K (1 / 96) ^ 238 := by
      have h2le : (2 : ℝ) ^ 572 ≤ (4 : ℝ) ^ 378 := by
        rw [show (4 : ℝ) ^ 378 = (2 : ℝ) ^ 756 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
        exact pow_le_pow_right₀ (by norm_num) (by decide)
      have h3le : (3 : ℝ) ^ 475 ≤ K (1 / 96) ^ 238 := by
        calc (3 : ℝ) ^ 475 ≤ (3 : ℝ) ^ 476 := pow_le_pow_right₀ (by norm_num) (by decide)
          _ = ((3 : ℝ) ^ 2) ^ 238 := by rw [← pow_mul]
          _ ≤ K (1 / 96) ^ 238 := pow_le_pow_left₀ (by positivity) h3sq_lt.le 238
      calc (6 : ℝ) ^ 475 * (2 : ℝ) ^ 97 = (2 : ℝ) ^ 572 * (3 : ℝ) ^ 475 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]; ring
        _ ≤ (4 : ℝ) ^ 378 * K (1 / 96) ^ 238 := mul_le_mul h2le h3le (by positivity) (by positivity)
    have hcomb : (4 : ℝ) ^ (378 * 97) * (P.p : ℝ) ^ 72847 <
        (4 : ℝ) ^ (378 * 97) * (K (1 / 96) ^ 77998 * (P.p : ℝ) ^ 38934) := by
      calc (4 : ℝ) ^ (378 * 97) * (P.p : ℝ) ^ 72847
          = (4 : ℝ) ^ (378 * 97) * ((P.p : ℝ) ^ 751) ^ 97 := by rw [← pow_mul]
        _ < (4 : ℝ) ^ (378 * 97) * (6 ^ 475 * 2 ^ 97 * K (1 / 96) ^ 192 * (P.v : ℝ) ^ 378) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = (6 ^ 475 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ (192 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 378 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < (6 ^ 475 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ (192 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 378 := by gcongr
        _ ≤ ((4 : ℝ) ^ 378 * K (1 / 96) ^ 238) ^ 97 * K (1 / 96) ^ (192 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 378 := by gcongr
        _ = (4 : ℝ) ^ (378 * 97) * (K (1 / 96) ^ 77998 * (P.p : ℝ) ^ 38934) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
            ring_nf
    have hlt := lt_of_mul_lt_mul_left hcomb (by positivity)
    have hlt2 : (P.p : ℝ) ^ 33913 * (P.p : ℝ) ^ 38934 < K (1 / 96) ^ 77998 * (P.p : ℝ) ^ 38934 := by
      rwa [← pow_add]
    have hlt3 := lt_of_mul_lt_mul_right hlt2 (by positivity)
    exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt3 (by decide : 77998 ≤ 3 * 33913))
      (pow_le_pow_right₀ hK1 (by decide))
  -- Case 3: `2 ≤ eA ∧ eB = 1`
  by_cases hA2B1 : 2 ≤ eA
  · have heB1 : eB = 1 := by have := habcB_all.1; omega
    -- Subcase 3a: `3 ≤ eA`
    by_cases heA3 : 3 ≤ eA
    · have hqA478 : (s₂ : ℝ) ^ 478 < K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97 := by
        have h672 : (s₂ : ℝ) ^ 672 ≤ (s₂ : ℝ) ^ ((2 * eA + 1) * 96) :=
          pow_le_pow_right₀ (by exact_mod_cast hs₂_prime.one_lt.le) (by omega)
        have hlt := lt_of_le_of_lt h672 habcA_all.2.1
        have hL : (s₂ : ℝ) ^ 672 = (s₂ : ℝ) ^ 478 * (s₂ : ℝ) ^ 194 := by ring
        have hR : K (1 / 96) ^ 96 * ((s₂ : ℝ) ^ 2 * (P.p : ℝ) * (sB : ℝ)) ^ 97 =
            (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97) * (s₂ : ℝ) ^ 194 := by ring
        rw [hL, hR] at hlt; exact lt_of_mul_lt_mul_right hlt (by positivity)
      have hz478 := pow_lt_pow_left₀ hp_z1z2_lt (by positivity) (by decide : 478 ≠ 0)
      have hstep : (P.p : ℝ) ^ 1143 < 6 ^ 478 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956 := by
        have h1 := pow_lt_pow_left₀ hqA_lo (by positivity) (by decide : 478 ≠ 0)
        have h2 := pow_lt_pow_left₀ hqB_hi (by positivity) (by decide : 97 ≠ 0)
        have hz2_le : (z₂ : ℝ) ≤ (z₁ : ℝ) * (z₂ : ℝ) := by nlinarith
        have hmul : (P.p : ℝ) ^ 665 * (P.p : ℝ) ^ 291 <
            (K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 956) * (P.p : ℝ) ^ 291 := by
          have hz1_194 : (1 : ℝ) ≤ (z₁ : ℝ) ^ 194 := one_le_pow₀ hz1_ge1
          calc (P.p : ℝ) ^ 665 * (P.p : ℝ) ^ 291 = ((P.p : ℝ) ^ 2) ^ 478 * 1 := by ring
            _ ≤ ((P.p : ℝ) ^ 2) ^ 478 * (z₁ : ℝ) ^ 194 := mul_le_mul_of_nonneg_left hz1_194 (by positivity)
            _ < ((s₂ : ℝ) * (z₂ : ℝ) ^ 2) ^ 478 * (z₁ : ℝ) ^ 194 := mul_lt_mul_of_pos_right h1 (by positivity)
            _ = (s₂ : ℝ) ^ 478 * (z₂ : ℝ) ^ 956 * (z₁ : ℝ) ^ 194 := by ring
            _ < (K (1 / 96) ^ 96 * ((P.p : ℝ) * (sB : ℝ)) ^ 97) * (z₂ : ℝ) ^ 956 * (z₁ : ℝ) ^ 194 := by gcongr
            _ = K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 956 * (P.p : ℝ) ^ 97 * ((sB : ℝ) * (z₁ : ℝ) ^ 2) ^ 97 := by ring
            _ < K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 956 * (P.p : ℝ) ^ 97 * ((P.p : ℝ) ^ 2) ^ 97 := by gcongr
            _ ≤ (K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 956) * (P.p : ℝ) ^ 291 := by
                have hz956 := pow_le_pow_left₀ (by positivity) hz2_le 956
                have hp291 : (P.p : ℝ) ^ 97 * ((P.p : ℝ) ^ 2) ^ 97 = (P.p : ℝ) ^ 291 := by ring
                rw [mul_assoc (K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 956), hp291]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz956 (by positivity)) (by positivity)
        have h665 := lt_of_mul_lt_mul_right hmul (by positivity)
        calc (P.p : ℝ) ^ 1143 = (P.p : ℝ) ^ 665 * (P.p : ℝ) ^ 478 := by ring
          _ < (K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 956) * (P.p : ℝ) ^ 478 :=
              mul_lt_mul_of_pos_right h665 (by positivity)
          _ = K (1 / 96) ^ 96 * ((P.p : ℝ) * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 2) ^ 478 := by ring
          _ < K (1 / 96) ^ 96 * (6 * (P.v : ℝ) ^ 2) ^ 478 := by gcongr
          _ = 6 ^ 478 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956 := by ring
      have hpow97 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 97 ≠ 0)
      have heul956 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 956 ≠ 0)
      have h6le4 : (6 : ℝ) ^ 478 ≤ (4 : ℝ) ^ 956 := by
        rw [show (4 : ℝ) ^ 956 = ((4 : ℝ) ^ 2) ^ 478 by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) 478
      have hcomb : (4 : ℝ) ^ (956 * 97) * (P.p : ℝ) ^ 110871 <
          (4 : ℝ) ^ (956 * 97) * (K (1 / 96) ^ 101088 * (P.p : ℝ) ^ 98468) := by
        calc (4 : ℝ) ^ (956 * 97) * (P.p : ℝ) ^ 110871
            = (4 : ℝ) ^ (956 * 97) * ((P.p : ℝ) ^ 1143) ^ 97 := by rw [← pow_mul]
          _ < (4 : ℝ) ^ (956 * 97) * (6 ^ 478 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956) ^ 97 :=
              mul_lt_mul_of_pos_left hpow97 (by positivity)
          _ = ((6 : ℝ) ^ 478) ^ 97 * K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 956 := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
          _ < ((6 : ℝ) ^ 478) ^ 97 * K (1 / 96) ^ (96 * 97) *
                (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 956 := by gcongr
          _ ≤ ((4 : ℝ) ^ 956) ^ 97 * K (1 / 96) ^ (96 * 97) *
                (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 956 := by gcongr
          _ = (4 : ℝ) ^ (956 * 97) * (K (1 / 96) ^ 101088 * (P.p : ℝ) ^ 98468) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      have hlt := lt_of_mul_lt_mul_left hcomb (by positivity)
      have hlt2 : (P.p : ℝ) ^ 12403 * (P.p : ℝ) ^ 98468 < K (1 / 96) ^ 101088 * (P.p : ℝ) ^ 98468 := by
        rwa [← pow_add]
      have hlt3 := lt_of_mul_lt_mul_right hlt2 (by positivity)
      exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt3 (by decide : 101088 ≤ 9 * 12403))
        (pow_le_pow_right₀ hK1 (by decide))
    -- Now `eA = 2, eB = 1`!
    have heA2 : eA = 2 := by omega
    have hxy := hxy_A_of_eA2 (by omega)
    -- Subcase 3b: `1 ≤ aB`
    by_cases haB1 : 1 ≤ aB
    · have hp_le_13 : P.p ≤ 13 * z₁ ^ 4 := by
        have hσ2 : σ 1 (sB ^ (2 * eB)) = sB ^ 2 + sB + 1 := by
          rw [heB1, mul_one, sigma_one_prime_pow hsB_prime]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
        have hp_dvd : P.p ∣ sB ^ 2 + sB + 1 := by
          rw [← hσ2]; exact dvd_trans (pow_dvd_pow P.p haB1) (Nat.ordProj_dvd _ P.p) |> fun h ↦
            by simpa only [pow_one] using h
        have hcop_g : Nat.Coprime P.p (g * z₁ ^ 2) := by
          have hg_cop : Nat.Coprime P.p g := P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦ by
            have := Nat.le_of_dvd (by decide) (dvd_trans h hg_dvd3); omega
          have hz_m : z₁ ∣ P.m := dvd_trans (hPv ▸ hy_eq ▸ dvd_mul_left z₁ _)
            (by dsimp only [OddPerfectParams.m]; exact dvd_mul_left P.v _)
          exact hg_cop.mul_right ((P.hcop.coprime_dvd_right hz_m).pow_right 2)
        have hEq : (g * z₁ ^ 2) * sB = P.p ^ 2 - P.p + 1 := by rw [hF1, hs0_eq_g.2]; ring
        have hrec := half_eq_reciprocity_phi3_dvd_pure_nat.2.2.1 P.p (g * z₁ ^ 2) sB
          P.hp_prime hp5 (Nat.mul_pos hg_pos (pow_pos hz₁_pos 2)) hcop_g (Or.inr hEq) hp_dvd
        have hle := hrec.1
        have hle2 := Nat.le_of_dvd (by positivity) hle
        have hg2 : g ^ 2 ≤ 9 := by nlinarith
        nlinarith [pow_pos hz₁_pos 2]
      have hz286 := pow_lt_pow_left₀ hp_z1z2_lt (by positivity) (by decide : 286 ≠ 0)
      have hz_step : (P.p : ℝ) ^ 567 * (z₁ : ℝ) ^ 766 < 6 ^ 286 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by
        calc (P.p : ℝ) ^ 567 * (z₁ : ℝ) ^ 766
            = ((P.p : ℝ) ^ 281 * (z₁ : ℝ) ^ 194) * (z₁ : ℝ) ^ 572 * (P.p : ℝ) ^ 286 := by ring
          _ < (K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 572) * (z₁ : ℝ) ^ 572 * (P.p : ℝ) ^ 286 := by gcongr
          _ = K (1 / 96) ^ 96 * ((P.p : ℝ) * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 2) ^ 286 := by ring
          _ < K (1 / 96) ^ 96 * (6 * (P.v : ℝ) ^ 2) ^ 286 := by gcongr
          _ = 6 ^ 286 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by ring
      have hpow97 := pow_lt_pow_left₀ hz_step (by positivity) (by decide : 97 ≠ 0)
      have heul572 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 572 ≠ 0)
      have hz_97 : (4 : ℝ) ^ (572 * 97) * (z₁ : ℝ) ^ (766 * 97) <
          (6 ^ 286 : ℝ) ^ 97 * K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 3917 := by
        have hcomb : ((4 : ℝ) ^ (572 * 97) * (z₁ : ℝ) ^ (766 * 97)) * (P.p : ℝ) ^ (567 * 97) <
            ((6 ^ 286 : ℝ) ^ 97 * K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 3917) * (P.p : ℝ) ^ (567 * 97) := by
          calc ((4 : ℝ) ^ (572 * 97) * (z₁ : ℝ) ^ (766 * 97)) * (P.p : ℝ) ^ (567 * 97)
              = (4 : ℝ) ^ (572 * 97) * ((P.p : ℝ) ^ 567 * (z₁ : ℝ) ^ 766) ^ 97 := by
                rw [mul_pow, ← pow_mul, ← pow_mul]; ring
            _ < (4 : ℝ) ^ (572 * 97) * (6 ^ 286 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) ^ 97 :=
                mul_lt_mul_of_pos_left hpow97 (by positivity)
            _ = (6 ^ 286 : ℝ) ^ 97 * K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 572 := by
                rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
            _ < (6 ^ 286 : ℝ) ^ 97 * K (1 / 96) ^ (96 * 97) *
                  (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 572 := by gcongr
            _ = ((6 ^ 286 : ℝ) ^ 97 * K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 3917) *
                  (P.p : ℝ) ^ (567 * 97) := by
                rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hz_97_4 := pow_lt_pow_left₀ hz_97 (by positivity) (by decide : 4 ≠ 0)
      have hconst : (13 : ℝ) ^ 766 * (6 : ℝ) ^ 1144 ≤ (4 : ℝ) ^ 2288 * K (1 / 96) ^ 572 := by
        have h13_le : (13 : ℝ) ^ 766 ≤ (2 : ℝ) ^ 3064 := by
          rw [show (2 : ℝ) ^ 3064 = ((2 : ℝ) ^ 4) ^ 766 by rw [← pow_mul]]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) 766
        have h2_le : (2 : ℝ) ^ 4208 ≤ (4 : ℝ) ^ 2288 := by
          rw [show (4 : ℝ) ^ 2288 = (2 : ℝ) ^ 4576 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
          exact pow_le_pow_right₀ (by norm_num) (by decide)
        have h3_le : (3 : ℝ) ^ 1144 ≤ K (1 / 96) ^ 572 := by
          rw [show (3 : ℝ) ^ 1144 = ((3 : ℝ) ^ 2) ^ 572 by rw [← pow_mul]]
          exact pow_le_pow_left₀ (by positivity) h3sq_lt.le 572
        calc (13 : ℝ) ^ 766 * (6 : ℝ) ^ 1144
            = (13 : ℝ) ^ 766 * (2 : ℝ) ^ 1144 * (3 : ℝ) ^ 1144 := by
              rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]; ring
          _ ≤ (2 : ℝ) ^ 3064 * (2 : ℝ) ^ 1144 * (3 : ℝ) ^ 1144 := by gcongr
          _ = (2 : ℝ) ^ 4208 * (3 : ℝ) ^ 1144 := by rw [← pow_add]
          _ ≤ (4 : ℝ) ^ 2288 * K (1 / 96) ^ 572 := mul_le_mul h2_le h3_le (by positivity) (by positivity)
      have hp_pow := pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hp_le_13 : (P.p : ℝ) ≤ 13 * (z₁ : ℝ) ^ 4) (766 * 97)
      have hfinal : (4 : ℝ) ^ (2288 * 97) * (P.p : ℝ) ^ (766 * 97) <
          (4 : ℝ) ^ (2288 * 97) * (K (1 / 96) ^ 312380 * (P.p : ℝ) ^ 15668) := by
        calc (4 : ℝ) ^ (2288 * 97) * (P.p : ℝ) ^ (766 * 97)
            ≤ (4 : ℝ) ^ (2288 * 97) * (13 * (z₁ : ℝ) ^ 4) ^ (766 * 97) :=
              mul_le_mul_of_nonneg_left hp_pow (by positivity)
          _ = ((13 : ℝ) ^ 766) ^ 97 * ((4 : ℝ) ^ (572 * 97) * (z₁ : ℝ) ^ (766 * 97)) ^ 4 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
          _ < ((13 : ℝ) ^ 766) ^ 97 * ((6 ^ 286 : ℝ) ^ 97 * K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 3917) ^ 4 :=
              mul_lt_mul_of_pos_left hz_97_4 (by positivity)
          _ = ((13 : ℝ) ^ 766 * (6 : ℝ) ^ 1144) ^ 97 * K (1 / 96) ^ 256896 * (P.p : ℝ) ^ 15668 := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
          _ ≤ ((4 : ℝ) ^ 2288 * K (1 / 96) ^ 572) ^ 97 * K (1 / 96) ^ 256896 * (P.p : ℝ) ^ 15668 := by
              gcongr
          _ = (4 : ℝ) ^ (2288 * 97) * (K (1 / 96) ^ 312380 * (P.p : ℝ) ^ 15668) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
      have hlt := lt_of_mul_lt_mul_left hfinal (by positivity)
      have hlt2 : (P.p : ℝ) ^ 58634 * (P.p : ℝ) ^ 15668 < K (1 / 96) ^ 312380 * (P.p : ℝ) ^ 15668 := by
        rwa [← pow_add]
      have hlt3 := lt_of_mul_lt_mul_right hlt2 (by positivity)
      exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt3 (by decide : 312380 ≤ 6 * 58634))
        (pow_le_pow_right₀ hK1 (by decide))
    -- Now `aB = 0`, so `3 ≤ aA`!
    have haA3 : 3 ≤ aA := by omega
    -- Subcase 3c: `¬ sB ∣ σ 1 (s₂ ^ 4)` (`cA = 0`)
    by_cases hcA0 : ¬ sB ∣ σ 1 (s₂ ^ (2 * eA))
    · have habc_noB := habcA_all.2.2 hcA0
      have hqA286_noB : (s₂ : ℝ) ^ 286 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 := by
        have h480 : (s₂ : ℝ) ^ 480 = (s₂ : ℝ) ^ ((2 * eA + 1) * 96) := by rw [heA2]
        rw [← h480] at habc_noB
        have hL : (s₂ : ℝ) ^ 480 = (s₂ : ℝ) ^ 286 * (s₂ : ℝ) ^ 194 := by ring
        have hR : K (1 / 96) ^ 96 * ((s₂ : ℝ) ^ 2 * (P.p : ℝ)) ^ 97 =
            (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (s₂ : ℝ) ^ 194 := by ring
        rw [hL, hR] at habc_noB; exact lt_of_mul_lt_mul_right habc_noB (by positivity)
      have hz286 := pow_lt_pow_left₀ hp_z1z2_lt (by positivity) (by decide : 286 ≠ 0)
      have hstep : (P.p : ℝ) ^ 761 < 6 ^ 286 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by
        have h1 := pow_lt_pow_left₀ hqA_lo (by positivity) (by decide : 286 ≠ 0)
        have hz2_le : (z₂ : ℝ) ≤ (z₁ : ℝ) * (z₂ : ℝ) := by nlinarith
        have h475 : (P.p : ℝ) ^ 475 < K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 572 := by
          have hm : (P.p : ℝ) ^ 475 * (P.p : ℝ) ^ 97 <
              (K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 572) * (P.p : ℝ) ^ 97 := by
            calc (P.p : ℝ) ^ 475 * (P.p : ℝ) ^ 97 = ((P.p : ℝ) ^ 2) ^ 286 := by ring
              _ < ((s₂ : ℝ) * (z₂ : ℝ) ^ 2) ^ 286 := h1
              _ = (s₂ : ℝ) ^ 286 * (z₂ : ℝ) ^ 572 := by ring
              _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (z₂ : ℝ) ^ 572 := by gcongr
              _ ≤ (K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 572) * (P.p : ℝ) ^ 97 := by
                  have := pow_le_pow_left₀ (by positivity) hz2_le 572
                  nlinarith [pow_pos (by linarith : (0 : ℝ) < K (1 / 96)) 96,
                    pow_pos (by positivity : (0 : ℝ) < (P.p : ℝ)) 97]
          exact lt_of_mul_lt_mul_right hm (by positivity)
        calc (P.p : ℝ) ^ 761 = (P.p : ℝ) ^ 475 * (P.p : ℝ) ^ 286 := by ring
          _ < (K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 572) * (P.p : ℝ) ^ 286 :=
              mul_lt_mul_of_pos_right h475 (by positivity)
          _ = K (1 / 96) ^ 96 * ((P.p : ℝ) * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 2) ^ 286 := by ring
          _ < K (1 / 96) ^ 96 * (6 * (P.v : ℝ) ^ 2) ^ 286 := by gcongr
          _ = 6 ^ 286 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by ring
      have hpow97 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 97 ≠ 0)
      have heul572 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 572 ≠ 0)
      have h6le4 : (6 : ℝ) ^ 286 ≤ (4 : ℝ) ^ 572 := by
        rw [show (4 : ℝ) ^ 572 = ((4 : ℝ) ^ 2) ^ 286 by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) 286
      have hcomb : (4 : ℝ) ^ (572 * 97) * (P.p : ℝ) ^ 73817 <
          (4 : ℝ) ^ (572 * 97) * (K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 58916) := by
        calc (4 : ℝ) ^ (572 * 97) * (P.p : ℝ) ^ 73817
            = (4 : ℝ) ^ (572 * 97) * ((P.p : ℝ) ^ 761) ^ 97 := by rw [← pow_mul]
          _ < (4 : ℝ) ^ (572 * 97) * (6 ^ 286 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) ^ 97 :=
              mul_lt_mul_of_pos_left hpow97 (by positivity)
          _ = ((6 : ℝ) ^ 286) ^ 97 * K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 572 := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
          _ < ((6 : ℝ) ^ 286) ^ 97 * K (1 / 96) ^ (96 * 97) *
                (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 572 := by gcongr
          _ ≤ ((4 : ℝ) ^ 572) ^ 97 * K (1 / 96) ^ (96 * 97) *
                (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 572 := by gcongr
          _ = (4 : ℝ) ^ (572 * 97) * (K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 58916) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      have hlt := lt_of_mul_lt_mul_left hcomb (by positivity)
      have hlt2 : (P.p : ℝ) ^ 14901 * (P.p : ℝ) ^ 58916 < K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 58916 := by
        rwa [← pow_add]
      have hlt3 := lt_of_mul_lt_mul_right hlt2 (by positivity)
      exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt3 (by decide : 64224 ≤ 5 * 14901))
        (pow_le_pow_right₀ hK1 (by decide))
    -- Subcase 3d: `sB ∣ σ 1 (s₂ ^ 4)` (`1 ≤ cA`) — `z₁, z₂` BOTH CANCEL OUT!
    push_neg at hcA0
    have hcop_p3_sB : Nat.Coprime (P.p ^ 3) sB := by
      have hcop_psB : Nat.Coprime P.p sB :=
        P.hcop.coprime_dvd_right (dvd_trans (hPs ▸ dvd_mul_left sB s₂)
          (by dsimp only [OddPerfectParams.m]; exact dvd_mul_of_dvd_left (dvd_mul_right P.s P.u) P.v))
      exact hcop_psB.pow_left 3
    have hmul_dvd : P.p ^ 3 * sB ∣ σ 1 (s₂ ^ 4) := by
      have hp3 : P.p ^ 3 ∣ σ 1 (s₂ ^ 4) := by
        have : P.p ^ aA ∣ σ 1 (s₂ ^ 4) := by
          have := Nat.ordProj_dvd (σ 1 (s₂ ^ (2 * eA))) P.p; rwa [heA2] at this
        exact dvd_trans (pow_dvd_pow P.p haA3) this
      rw [heA2] at hcA0
      exact hcop_p3_sB.mul_dvd_of_dvd_of_dvd hp3 hcA0
    have hz2_8 : (z₂ : ℝ) ^ 8 < 192 * (P.p : ℝ) ^ 3 * (z₁ : ℝ) ^ 2 := by
      have hle_σ : P.p ^ 3 * sB < 2 * s₂ ^ 4 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_o2c hs₂_prime 4) hmul_dvd)
          (sigma_prime_pow_lt_two_pow_o2c hs₂_prime)
      have hle_σR : (P.p : ℝ) ^ 3 * (sB : ℝ) < 2 * (s₂ : ℝ) ^ 4 := by exact_mod_cast hle_σ
      have hqA_p4 := pow_lt_pow_left₀ hqA_hi (by positivity) (by decide : 4 ≠ 0)
      have hmul : (P.p : ℝ) ^ 5 * (z₂ : ℝ) ^ 8 < (192 * (P.p : ℝ) ^ 3 * (z₁ : ℝ) ^ 2) * (P.p : ℝ) ^ 5 := by
        calc (P.p : ℝ) ^ 5 * (z₂ : ℝ) ^ 8 = (P.p : ℝ) ^ 3 * (P.p : ℝ) ^ 2 * (z₂ : ℝ) ^ 8 := by ring
          _ < (P.p : ℝ) ^ 3 * (6 * (sB : ℝ) * (z₁ : ℝ) ^ 2) * (z₂ : ℝ) ^ 8 := by gcongr
          _ = 6 * (z₁ : ℝ) ^ 2 * ((P.p : ℝ) ^ 3 * (sB : ℝ)) * (z₂ : ℝ) ^ 8 := by ring
          _ < 6 * (z₁ : ℝ) ^ 2 * (2 * (s₂ : ℝ) ^ 4) * (z₂ : ℝ) ^ 8 := by gcongr
          _ = 12 * (z₁ : ℝ) ^ 2 * ((s₂ : ℝ) * (z₂ : ℝ) ^ 2) ^ 4 := by ring
          _ < 12 * (z₁ : ℝ) ^ 2 * (2 * (P.p : ℝ) ^ 2) ^ 4 := by gcongr
          _ = (192 * (P.p : ℝ) ^ 3 * (z₁ : ℝ) ^ 2) * (P.p : ℝ) ^ 5 := by ring
      exact lt_of_mul_lt_mul_right (by linarith : (z₂ : ℝ) ^ 8 * (P.p : ℝ) ^ 5 < _) (by positivity)
    have hxy4 := pow_lt_pow_left₀ hxy (by positivity) (by decide : 4 ≠ 0)
    have hz286 := pow_lt_pow_left₀ hz2_8 (by positivity) (by decide : 286 ≠ 0)
    have h192_lt : (192 : ℝ) < K (1 / 96) ^ 3 := by
      calc (192 : ℝ) < 10 ^ 3 := by norm_num
        _ < K (1 / 96) ^ 3 := pow_lt_pow_left₀ hK10 (by norm_num) (by decide)
    have hz1_204 : (1 : ℝ) ≤ (z₁ : ℝ) ^ 204 := one_le_pow₀ hz1_ge1
    have hfinal : (P.p : ℝ) ^ 266 * ((P.p : ℝ) ^ 858 * (z₁ : ℝ) ^ 572) <
        K (1 / 96) ^ 1242 * ((P.p : ℝ) ^ 858 * (z₁ : ℝ) ^ 572) := by
      calc (P.p : ℝ) ^ 266 * ((P.p : ℝ) ^ 858 * (z₁ : ℝ) ^ 572)
          = (P.p : ℝ) ^ 1124 * (z₁ : ℝ) ^ 572 * 1 := by ring
        _ ≤ (P.p : ℝ) ^ 1124 * (z₁ : ℝ) ^ 572 * (z₁ : ℝ) ^ 204 :=
            mul_le_mul_of_nonneg_left hz1_204 (by positivity)
        _ = ((P.p : ℝ) ^ 281 * (z₁ : ℝ) ^ 194) ^ 4 := by ring
        _ < (K (1 / 96) ^ 96 * (z₂ : ℝ) ^ 572) ^ 4 := hxy4
        _ = K (1 / 96) ^ 384 * ((z₂ : ℝ) ^ 8) ^ 286 := by ring
        _ < K (1 / 96) ^ 384 * (192 * (P.p : ℝ) ^ 3 * (z₁ : ℝ) ^ 2) ^ 286 :=
            mul_lt_mul_of_pos_left hz286 (by positivity)
        _ = K (1 / 96) ^ 384 * (192 : ℝ) ^ 286 * ((P.p : ℝ) ^ 858 * (z₁ : ℝ) ^ 572) := by ring
        _ < K (1 / 96) ^ 384 * (K (1 / 96) ^ 3) ^ 286 * ((P.p : ℝ) ^ 858 * (z₁ : ℝ) ^ 572) := by gcongr
        _ = K (1 / 96) ^ 1242 * ((P.p : ℝ) ^ 858 * (z₁ : ℝ) ^ 572) := by rw [← pow_mul, ← pow_add]
    have hlt := lt_of_mul_lt_mul_right hfinal (by positivity)
    exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt (by decide : 1242 ≤ 5 * 266))
      (pow_le_pow_right₀ hK1 (by decide))
  -- Case 4: `eA = 1 ∧ 2 ≤ eB` (exact symmetric mirror of Case 3!)
  have heA1 : eA = 1 := by have := habcA_all.1; omega
  have heB2 : 2 ≤ eB := by have := habcB_all.1; omega
  -- Subcase 4a: `3 ≤ eB`
  by_cases heB3 : 3 ≤ eB
  · have hqB478 : (sB : ℝ) ^ 478 < K (1 / 96) ^ 96 * ((P.p : ℝ) * (s₂ : ℝ)) ^ 97 := by
      have h672 : (sB : ℝ) ^ 672 ≤ (sB : ℝ) ^ ((2 * eB + 1) * 96) :=
        pow_le_pow_right₀ (by exact_mod_cast hsB_prime.one_lt.le) (by omega)
      have hlt := lt_of_le_of_lt h672 habcB_all.2.1
      have hL : (sB : ℝ) ^ 672 = (sB : ℝ) ^ 478 * (sB : ℝ) ^ 194 := by ring
      have hR : K (1 / 96) ^ 96 * ((sB : ℝ) ^ 2 * (P.p : ℝ) * (s₂ : ℝ)) ^ 97 =
          (K (1 / 96) ^ 96 * ((P.p : ℝ) * (s₂ : ℝ)) ^ 97) * (sB : ℝ) ^ 194 := by ring
      rw [hL, hR] at hlt; exact lt_of_mul_lt_mul_right hlt (by positivity)
    have hz478 := pow_lt_pow_left₀ hp_z1z2_lt (by positivity) (by decide : 478 ≠ 0)
    have hstep : (P.p : ℝ) ^ 1143 < 6 ^ 956 * 2 ^ 97 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956 := by
      have h1 := pow_lt_pow_left₀ hqB_lo (by positivity) (by decide : 478 ≠ 0)
      have h2 := pow_lt_pow_left₀ hqA_hi (by positivity) (by decide : 97 ≠ 0)
      have hz1_le : (z₁ : ℝ) ≤ (z₁ : ℝ) * (z₂ : ℝ) := by nlinarith
      have hz2_194 : (1 : ℝ) ≤ (z₂ : ℝ) ^ 194 := one_le_pow₀ hz2_ge1
      have hmul : (P.p : ℝ) ^ 665 * (P.p : ℝ) ^ 291 <
          (6 ^ 478 * 2 ^ 97 * K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 956) * (P.p : ℝ) ^ 291 := by
        calc (P.p : ℝ) ^ 665 * (P.p : ℝ) ^ 291 = ((P.p : ℝ) ^ 2) ^ 478 * 1 := by ring
          _ ≤ ((P.p : ℝ) ^ 2) ^ 478 * (z₂ : ℝ) ^ 194 := mul_le_mul_of_nonneg_left hz2_194 (by positivity)
          _ < (6 * (sB : ℝ) * (z₁ : ℝ) ^ 2) ^ 478 * (z₂ : ℝ) ^ 194 := mul_lt_mul_of_pos_right h1 (by positivity)
          _ = 6 ^ 478 * (z₁ : ℝ) ^ 956 * (sB : ℝ) ^ 478 * (z₂ : ℝ) ^ 194 := by ring
          _ < 6 ^ 478 * (z₁ : ℝ) ^ 956 * (K (1 / 96) ^ 96 * ((P.p : ℝ) * (s₂ : ℝ)) ^ 97) *
                (z₂ : ℝ) ^ 194 := by gcongr
          _ = 6 ^ 478 * (z₁ : ℝ) ^ 956 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 *
                ((s₂ : ℝ) * (z₂ : ℝ) ^ 2) ^ 97 := by ring
          _ < 6 ^ 478 * (z₁ : ℝ) ^ 956 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 *
                (2 * (P.p : ℝ) ^ 2) ^ 97 := by gcongr
          _ ≤ (6 ^ 478 * 2 ^ 97 * K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 956) * (P.p : ℝ) ^ 291 := by
              have hz956 := pow_le_pow_left₀ (by positivity) hz1_le 956
              have heq : 6 ^ 478 * (z₁ : ℝ) ^ 956 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 *
                    (2 * (P.p : ℝ) ^ 2) ^ 97 =
                  (6 ^ 478 * 2 ^ 97 * K (1 / 96) ^ 96 * (z₁ : ℝ) ^ 956) * (P.p : ℝ) ^ 291 := by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz956 (by positivity)) (by positivity)
      have h665 := lt_of_mul_lt_mul_right hmul (by positivity)
      calc (P.p : ℝ) ^ 1143 = (P.p : ℝ) ^ 665 * (P.p : ℝ) ^ 478 := by ring
        _ < (6 ^ 478 * 2 ^ 97 * K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 956) * (P.p : ℝ) ^ 478 :=
            mul_lt_mul_of_pos_right h665 (by positivity)
        _ = 6 ^ 478 * 2 ^ 97 * K (1 / 96) ^ 96 * ((P.p : ℝ) * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 2) ^ 478 := by ring
        _ < 6 ^ 478 * 2 ^ 97 * K (1 / 96) ^ 96 * (6 * (P.v : ℝ) ^ 2) ^ 478 := by gcongr
        _ = 6 ^ 956 * 2 ^ 97 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956 := by ring
    have hpow97 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 97 ≠ 0)
    have heul956 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 956 ≠ 0)
    have hconst : (6 : ℝ) ^ 956 * (2 : ℝ) ^ 97 ≤ (4 : ℝ) ^ 956 * K (1 / 96) ^ 478 := by
      have h2le : (2 : ℝ) ^ 1053 ≤ (4 : ℝ) ^ 956 := by
        rw [show (4 : ℝ) ^ 956 = (2 : ℝ) ^ 1912 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
        exact pow_le_pow_right₀ (by norm_num) (by decide)
      have h3le : (3 : ℝ) ^ 956 ≤ K (1 / 96) ^ 478 := by
        rw [show (3 : ℝ) ^ 956 = ((3 : ℝ) ^ 2) ^ 478 by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by positivity) h3sq_lt.le 478
      calc (6 : ℝ) ^ 956 * (2 : ℝ) ^ 97 = (2 : ℝ) ^ 1053 * (3 : ℝ) ^ 956 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]; ring
        _ ≤ (4 : ℝ) ^ 956 * K (1 / 96) ^ 478 := mul_le_mul h2le h3le (by positivity) (by positivity)
    have hcomb : (4 : ℝ) ^ (956 * 97) * (P.p : ℝ) ^ 110871 <
        (4 : ℝ) ^ (956 * 97) * (K (1 / 96) ^ 147454 * (P.p : ℝ) ^ 98468) := by
      calc (4 : ℝ) ^ (956 * 97) * (P.p : ℝ) ^ 110871
          = (4 : ℝ) ^ (956 * 97) * ((P.p : ℝ) ^ 1143) ^ 97 := by rw [← pow_mul]
        _ < (4 : ℝ) ^ (956 * 97) * (6 ^ 956 * 2 ^ 97 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 956) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = (6 ^ 956 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 956 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < (6 ^ 956 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ (96 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 956 := by gcongr
        _ ≤ ((4 : ℝ) ^ 956 * K (1 / 96) ^ 478) ^ 97 * K (1 / 96) ^ (96 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 956 := by gcongr
        _ = (4 : ℝ) ^ (956 * 97) * (K (1 / 96) ^ 147454 * (P.p : ℝ) ^ 98468) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    have hlt := lt_of_mul_lt_mul_left hcomb (by positivity)
    have hlt2 : (P.p : ℝ) ^ 12403 * (P.p : ℝ) ^ 98468 < K (1 / 96) ^ 147454 * (P.p : ℝ) ^ 98468 := by
      rwa [← pow_add]
    have hlt3 := lt_of_mul_lt_mul_right hlt2 (by positivity)
    exact lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt3 (by decide : 147454 ≤ 12 * 12403)
  -- Now `eB = 2, eA = 1`!
  have heB_2 : eB = 2 := by omega
  have hxyB := hxy_B_of_eB2 (by omega)
  -- Subcase 4b: `1 ≤ aA`
  by_cases haA1 : 1 ≤ aA
  · have hp_le_3 : P.p ≤ 3 * z₂ ^ 4 := by
      have hσ2 : σ 1 (s₂ ^ (2 * eA)) = s₂ ^ 2 + s₂ + 1 := by
        rw [heA1, mul_one, sigma_one_prime_pow hs₂_prime]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hp_dvd : P.p ∣ s₂ ^ 2 + s₂ + 1 := by
        rw [← hσ2]; exact dvd_trans (pow_dvd_pow P.p haA1) (Nat.ordProj_dvd _ P.p) |> fun h ↦
          by simpa only [pow_one] using h
      have hcop_z2 : Nat.Coprime P.p (z₂ ^ 2) := by
        have hz_m : z₂ ∣ P.m := dvd_trans (hPv ▸ dvd_mul_right z₂ y)
          (by dsimp only [OddPerfectParams.m]; exact dvd_mul_left P.v _)
        exact (P.hcop.coprime_dvd_right hz_m).pow_right 2
      have hrec := half_eq_reciprocity_phi3_dvd_pure_nat.2.2.1 P.p (z₂ ^ 2) s₂
        P.hp_prime hp5 (pow_pos hz₂_pos 2) hcop_z2 (Or.inl (by linarith)) hp_dvd
      simpa only [← pow_mul] using hrec.2
    have hz286 := pow_lt_pow_left₀ hp_z1z2_lt (by positivity) (by decide : 286 ≠ 0)
    have hz_step : (P.p : ℝ) ^ 567 * (z₂ : ℝ) ^ 766 < 6 ^ 572 * 2 ^ 97 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by
      calc (P.p : ℝ) ^ 567 * (z₂ : ℝ) ^ 766
          = ((P.p : ℝ) ^ 281 * (z₂ : ℝ) ^ 194) * (z₂ : ℝ) ^ 572 * (P.p : ℝ) ^ 286 := by ring
        _ < (6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 96 * (z₁ : ℝ) ^ 572) * (z₂ : ℝ) ^ 572 * (P.p : ℝ) ^ 286 := by gcongr
        _ = 6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 96 * ((P.p : ℝ) * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 2) ^ 286 := by ring
        _ < 6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 96 * (6 * (P.v : ℝ) ^ 2) ^ 286 := by gcongr
        _ = 6 ^ 572 * 2 ^ 97 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by ring
    have hpow97 := pow_lt_pow_left₀ hz_step (by positivity) (by decide : 97 ≠ 0)
    have heul572 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 572 ≠ 0)
    have hz_97 : (4 : ℝ) ^ (572 * 97) * (z₂ : ℝ) ^ (766 * 97) <
        (6 ^ 572 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 3917 := by
      have hcomb : ((4 : ℝ) ^ (572 * 97) * (z₂ : ℝ) ^ (766 * 97)) * (P.p : ℝ) ^ (567 * 97) <
          ((6 ^ 572 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 3917) * (P.p : ℝ) ^ (567 * 97) := by
        calc ((4 : ℝ) ^ (572 * 97) * (z₂ : ℝ) ^ (766 * 97)) * (P.p : ℝ) ^ (567 * 97)
            = (4 : ℝ) ^ (572 * 97) * ((P.p : ℝ) ^ 567 * (z₂ : ℝ) ^ 766) ^ 97 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; ring
          _ < (4 : ℝ) ^ (572 * 97) * (6 ^ 572 * 2 ^ 97 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) ^ 97 :=
              mul_lt_mul_of_pos_left hpow97 (by positivity)
          _ = (6 ^ 572 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 572 := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
          _ < (6 ^ 572 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ (96 * 97) *
                (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 572 := by gcongr
          _ = ((6 ^ 572 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 3917) *
                (P.p : ℝ) ^ (567 * 97) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hz_97_4 := pow_lt_pow_left₀ hz_97 (by positivity) (by decide : 4 ≠ 0)
    have hconst : (3 : ℝ) ^ 766 * ((6 : ℝ) ^ 572 * (2 : ℝ) ^ 97) ^ 4 ≤ (4 : ℝ) ^ 2288 * K (1 / 96) ^ 1527 := by
      have h2le : (2 : ℝ) ^ 2676 ≤ (4 : ℝ) ^ 2288 := by
        rw [show (4 : ℝ) ^ 2288 = (2 : ℝ) ^ 4576 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
        exact pow_le_pow_right₀ (by norm_num) (by decide)
      have h3le : (3 : ℝ) ^ 3054 ≤ K (1 / 96) ^ 1527 := by
        rw [show (3 : ℝ) ^ 3054 = ((3 : ℝ) ^ 2) ^ 1527 by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by positivity) h3sq_lt.le 1527
      calc (3 : ℝ) ^ 766 * ((6 : ℝ) ^ 572 * (2 : ℝ) ^ 97) ^ 4
          = (2 : ℝ) ^ 2676 * (3 : ℝ) ^ 3054 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ ≤ (4 : ℝ) ^ 2288 * K (1 / 96) ^ 1527 := mul_le_mul h2le h3le (by positivity) (by positivity)
    have hp_pow := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hp_le_3 : (P.p : ℝ) ≤ 3 * (z₂ : ℝ) ^ 4) (766 * 97)
    have hfinal : (4 : ℝ) ^ (2288 * 97) * (P.p : ℝ) ^ (766 * 97) <
        (4 : ℝ) ^ (2288 * 97) * (K (1 / 96) ^ 405015 * (P.p : ℝ) ^ 15668) := by
      calc (4 : ℝ) ^ (2288 * 97) * (P.p : ℝ) ^ (766 * 97)
          ≤ (4 : ℝ) ^ (2288 * 97) * (3 * (z₂ : ℝ) ^ 4) ^ (766 * 97) :=
            mul_le_mul_of_nonneg_left hp_pow (by positivity)
        _ = ((3 : ℝ) ^ 766) ^ 97 * ((4 : ℝ) ^ (572 * 97) * (z₂ : ℝ) ^ (766 * 97)) ^ 4 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
        _ < ((3 : ℝ) ^ 766) ^ 97 *
              ((6 ^ 572 * 2 ^ 97 : ℝ) ^ 97 * K (1 / 96) ^ 64224 * (P.p : ℝ) ^ 3917) ^ 4 :=
            mul_lt_mul_of_pos_left hz_97_4 (by positivity)
        _ = ((3 : ℝ) ^ 766 * ((6 : ℝ) ^ 572 * (2 : ℝ) ^ 97) ^ 4) ^ 97 *
              K (1 / 96) ^ 256896 * (P.p : ℝ) ^ 15668 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
        _ ≤ ((4 : ℝ) ^ 2288 * K (1 / 96) ^ 1527) ^ 97 * K (1 / 96) ^ 256896 * (P.p : ℝ) ^ 15668 := by
            gcongr
        _ = (4 : ℝ) ^ (2288 * 97) * (K (1 / 96) ^ 405015 * (P.p : ℝ) ^ 15668) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    have hlt := lt_of_mul_lt_mul_left hfinal (by positivity)
    have hlt2 : (P.p : ℝ) ^ 58634 * (P.p : ℝ) ^ 15668 < K (1 / 96) ^ 405015 * (P.p : ℝ) ^ 15668 := by
      rwa [← pow_add]
    have hlt3 := lt_of_mul_lt_mul_right hlt2 (by positivity)
    exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt3 (by decide : 405015 ≤ 7 * 58634))
      (pow_le_pow_right₀ hK1 (by decide))
  -- Now `aA = 0`, so `3 ≤ aB`!
  have haB3 : 3 ≤ aB := by omega
  -- Subcase 4c: `¬ s₂ ∣ σ 1 (sB ^ 4)` (`cB = 0`)
  by_cases hcB0 : ¬ s₂ ∣ σ 1 (sB ^ (2 * eB))
  · have habc_noA := habcB_all.2.2 hcB0
    have hqB286_noA : (sB : ℝ) ^ 286 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97 := by
      have h480 : (sB : ℝ) ^ 480 = (sB : ℝ) ^ ((2 * eB + 1) * 96) := by rw [heB_2]
      rw [← h480] at habc_noA
      have hL : (sB : ℝ) ^ 480 = (sB : ℝ) ^ 286 * (sB : ℝ) ^ 194 := by ring
      have hR : K (1 / 96) ^ 96 * ((sB : ℝ) ^ 2 * (P.p : ℝ)) ^ 97 =
          (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) * (sB : ℝ) ^ 194 := by ring
      rw [hL, hR] at habc_noA; exact lt_of_mul_lt_mul_right habc_noA (by positivity)
    have hz286 := pow_lt_pow_left₀ hp_z1z2_lt (by positivity) (by decide : 286 ≠ 0)
    have hstep : (P.p : ℝ) ^ 761 < 6 ^ 572 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by
      have h1 := pow_lt_pow_left₀ hqB_lo (by positivity) (by decide : 286 ≠ 0)
      have hz1_le : (z₁ : ℝ) ≤ (z₁ : ℝ) * (z₂ : ℝ) := by nlinarith
      have h475 : (P.p : ℝ) ^ 475 < 6 ^ 286 * K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 572 := by
        have hm : (P.p : ℝ) ^ 475 * (P.p : ℝ) ^ 97 <
            (6 ^ 286 * K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 572) * (P.p : ℝ) ^ 97 := by
          calc (P.p : ℝ) ^ 475 * (P.p : ℝ) ^ 97 = ((P.p : ℝ) ^ 2) ^ 286 := by ring
            _ < (6 * (sB : ℝ) * (z₁ : ℝ) ^ 2) ^ 286 := h1
            _ = 6 ^ 286 * (z₁ : ℝ) ^ 572 * (sB : ℝ) ^ 286 := by ring
            _ < 6 ^ 286 * (z₁ : ℝ) ^ 572 * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 97) := by gcongr
            _ ≤ (6 ^ 286 * K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 572) * (P.p : ℝ) ^ 97 := by
                have := pow_le_pow_left₀ (by positivity) hz1_le 572
                nlinarith [pow_pos (by linarith : (0 : ℝ) < K (1 / 96)) 96,
                  pow_pos (by positivity : (0 : ℝ) < (P.p : ℝ)) 97,
                  pow_pos (by norm_num : (0 : ℝ) < 6) 286]
        exact lt_of_mul_lt_mul_right hm (by positivity)
      calc (P.p : ℝ) ^ 761 = (P.p : ℝ) ^ 475 * (P.p : ℝ) ^ 286 := by ring
        _ < (6 ^ 286 * K (1 / 96) ^ 96 * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 572) * (P.p : ℝ) ^ 286 :=
            mul_lt_mul_of_pos_right h475 (by positivity)
        _ = 6 ^ 286 * K (1 / 96) ^ 96 * ((P.p : ℝ) * ((z₁ : ℝ) * (z₂ : ℝ)) ^ 2) ^ 286 := by ring
        _ < 6 ^ 286 * K (1 / 96) ^ 96 * (6 * (P.v : ℝ) ^ 2) ^ 286 := by gcongr
        _ = 6 ^ 572 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572 := by ring
    have hpow97 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 97 ≠ 0)
    have heul572 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 572 ≠ 0)
    have hconst : (6 : ℝ) ^ 572 ≤ (4 : ℝ) ^ 572 * K (1 / 96) ^ 286 := by
      have h2le : (2 : ℝ) ^ 572 ≤ (4 : ℝ) ^ 572 := pow_le_pow_left₀ (by norm_num) (by norm_num) 572
      have h3le : (3 : ℝ) ^ 572 ≤ K (1 / 96) ^ 286 := by
        rw [show (3 : ℝ) ^ 572 = ((3 : ℝ) ^ 2) ^ 286 by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by positivity) h3sq_lt.le 286
      calc (6 : ℝ) ^ 572 = (2 : ℝ) ^ 572 * (3 : ℝ) ^ 572 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
        _ ≤ (4 : ℝ) ^ 572 * K (1 / 96) ^ 286 := mul_le_mul h2le h3le (by positivity) (by positivity)
    have hcomb : (4 : ℝ) ^ (572 * 97) * (P.p : ℝ) ^ 73817 <
        (4 : ℝ) ^ (572 * 97) * (K (1 / 96) ^ 91966 * (P.p : ℝ) ^ 58916) := by
      calc (4 : ℝ) ^ (572 * 97) * (P.p : ℝ) ^ 73817
          = (4 : ℝ) ^ (572 * 97) * ((P.p : ℝ) ^ 761) ^ 97 := by rw [← pow_mul]
        _ < (4 : ℝ) ^ (572 * 97) * (6 ^ 572 * K (1 / 96) ^ 96 * (P.v : ℝ) ^ 572) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = ((6 : ℝ) ^ 572) ^ 97 * K (1 / 96) ^ (96 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 572 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < ((6 : ℝ) ^ 572) ^ 97 * K (1 / 96) ^ (96 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 572 := by gcongr
        _ ≤ ((4 : ℝ) ^ 572 * K (1 / 96) ^ 286) ^ 97 * K (1 / 96) ^ (96 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 572 := by gcongr
        _ = (4 : ℝ) ^ (572 * 97) * (K (1 / 96) ^ 91966 * (P.p : ℝ) ^ 58916) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    have hlt := lt_of_mul_lt_mul_left hcomb (by positivity)
    have hlt2 : (P.p : ℝ) ^ 14901 * (P.p : ℝ) ^ 58916 < K (1 / 96) ^ 91966 * (P.p : ℝ) ^ 58916 := by
      rwa [← pow_add]
    have hlt3 := lt_of_mul_lt_mul_right hlt2 (by positivity)
    exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt3 (by decide : 91966 ≤ 7 * 14901))
      (pow_le_pow_right₀ hK1 (by decide))
  -- Subcase 4d: `s₂ ∣ σ 1 (sB ^ 4)` (`1 ≤ cB`) — `z₁, z₂` BOTH CANCEL OUT!
  push_neg at hcB0
  have hcop_p3_s2 : Nat.Coprime (P.p ^ 3) s₂ := by
    have hcop_ps2 : Nat.Coprime P.p s₂ :=
      P.hcop.coprime_dvd_right (dvd_trans (hPs ▸ dvd_mul_right s₂ sB)
        (by dsimp only [OddPerfectParams.m]; exact dvd_mul_of_dvd_left (dvd_mul_right P.s P.u) P.v))
    exact hcop_ps2.pow_left 3
  have hmul_dvd : P.p ^ 3 * s₂ ∣ σ 1 (sB ^ 4) := by
    have hp3 : P.p ^ 3 ∣ σ 1 (sB ^ 4) := by
      have : P.p ^ aB ∣ σ 1 (sB ^ 4) := by
        have := Nat.ordProj_dvd (σ 1 (sB ^ (2 * eB))) P.p; rwa [heB_2] at this
      exact dvd_trans (pow_dvd_pow P.p haB3) this
    rw [heB_2] at hcB0
    exact hcop_p3_s2.mul_dvd_of_dvd_of_dvd hp3 hcB0
  have hz1_8 : (z₁ : ℝ) ^ 8 < 2 * (P.p : ℝ) ^ 3 * (z₂ : ℝ) ^ 2 := by
    have hle_σ : P.p ^ 3 * s₂ < 2 * sB ^ 4 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_o2c hsB_prime 4) hmul_dvd)
        (sigma_prime_pow_lt_two_pow_o2c hsB_prime)
    have hle_σR : (P.p : ℝ) ^ 3 * (s₂ : ℝ) < 2 * (sB : ℝ) ^ 4 := by exact_mod_cast hle_σ
    have hqB_p4 := pow_lt_pow_left₀ hqB_hi (by positivity) (by decide : 4 ≠ 0)
    have hmul : (P.p : ℝ) ^ 5 * (z₁ : ℝ) ^ 8 < (2 * (P.p : ℝ) ^ 3 * (z₂ : ℝ) ^ 2) * (P.p : ℝ) ^ 5 := by
      calc (P.p : ℝ) ^ 5 * (z₁ : ℝ) ^ 8 = (P.p : ℝ) ^ 3 * (P.p : ℝ) ^ 2 * (z₁ : ℝ) ^ 8 := by ring
        _ < (P.p : ℝ) ^ 3 * ((s₂ : ℝ) * (z₂ : ℝ) ^ 2) * (z₁ : ℝ) ^ 8 := by gcongr
        _ = (z₂ : ℝ) ^ 2 * ((P.p : ℝ) ^ 3 * (s₂ : ℝ)) * (z₁ : ℝ) ^ 8 := by ring
        _ < (z₂ : ℝ) ^ 2 * (2 * (sB : ℝ) ^ 4) * (z₁ : ℝ) ^ 8 := by gcongr
        _ = 2 * (z₂ : ℝ) ^ 2 * ((sB : ℝ) * (z₁ : ℝ) ^ 2) ^ 4 := by ring
        _ < 2 * (z₂ : ℝ) ^ 2 * ((P.p : ℝ) ^ 2) ^ 4 := by gcongr
        _ = (2 * (P.p : ℝ) ^ 3 * (z₂ : ℝ) ^ 2) * (P.p : ℝ) ^ 5 := by ring
    exact lt_of_mul_lt_mul_right (by linarith : (z₁ : ℝ) ^ 8 * (P.p : ℝ) ^ 5 < _) (by positivity)
  have hxyB4 := pow_lt_pow_left₀ hxyB (by positivity) (by decide : 4 ≠ 0)
  have hz286 := pow_lt_pow_left₀ hz1_8 (by positivity) (by decide : 286 ≠ 0)
  have hconst_4d : (6 : ℝ) ^ 1144 * (2 : ℝ) ^ 674 ≤ K (1 / 96) ^ 1178 := by
    have h2cube : (2 : ℝ) ^ 3 < K (1 / 96) := by linarith
    have h2le : (2 : ℝ) ^ 1818 ≤ K (1 / 96) ^ 606 := by
      rw [show (2 : ℝ) ^ 1818 = ((2 : ℝ) ^ 3) ^ 606 by rw [← pow_mul]]
      exact pow_le_pow_left₀ (by positivity) h2cube.le 606
    have h3le : (3 : ℝ) ^ 1144 ≤ K (1 / 96) ^ 572 := by
      rw [show (3 : ℝ) ^ 1144 = ((3 : ℝ) ^ 2) ^ 572 by rw [← pow_mul]]
      exact pow_le_pow_left₀ (by positivity) h3sq_lt.le 572
    calc (6 : ℝ) ^ 1144 * (2 : ℝ) ^ 674 = (2 : ℝ) ^ 1818 * (3 : ℝ) ^ 1144 := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]; ring
      _ ≤ K (1 / 96) ^ 606 * K (1 / 96) ^ 572 := mul_le_mul h2le h3le (by positivity) (by positivity)
      _ = K (1 / 96) ^ 1178 := by rw [← pow_add]
  have hz2_204 : (1 : ℝ) ≤ (z₂ : ℝ) ^ 204 := one_le_pow₀ hz2_ge1
  have hfinal : (P.p : ℝ) ^ 266 * ((P.p : ℝ) ^ 858 * (z₂ : ℝ) ^ 572) <
      K (1 / 96) ^ 1562 * ((P.p : ℝ) ^ 858 * (z₂ : ℝ) ^ 572) := by
    calc (P.p : ℝ) ^ 266 * ((P.p : ℝ) ^ 858 * (z₂ : ℝ) ^ 572)
        = (P.p : ℝ) ^ 1124 * (z₂ : ℝ) ^ 572 * 1 := by ring
      _ ≤ (P.p : ℝ) ^ 1124 * (z₂ : ℝ) ^ 572 * (z₂ : ℝ) ^ 204 :=
          mul_le_mul_of_nonneg_left hz2_204 (by positivity)
      _ = ((P.p : ℝ) ^ 281 * (z₂ : ℝ) ^ 194) ^ 4 := by ring
      _ < (6 ^ 286 * 2 ^ 97 * K (1 / 96) ^ 96 * (z₁ : ℝ) ^ 572) ^ 4 := hxyB4
      _ = (6 ^ 1144 * 2 ^ 388 : ℝ) * K (1 / 96) ^ 384 * ((z₁ : ℝ) ^ 8) ^ 286 := by ring
      _ < (6 ^ 1144 * 2 ^ 388 : ℝ) * K (1 / 96) ^ 384 * (2 * (P.p : ℝ) ^ 3 * (z₂ : ℝ) ^ 2) ^ 286 :=
          mul_lt_mul_of_pos_left hz286 (by positivity)
      _ = ((6 : ℝ) ^ 1144 * (2 : ℝ) ^ 674) * K (1 / 96) ^ 384 * ((P.p : ℝ) ^ 858 * (z₂ : ℝ) ^ 572) := by ring
      _ ≤ K (1 / 96) ^ 1178 * K (1 / 96) ^ 384 * ((P.p : ℝ) ^ 858 * (z₂ : ℝ) ^ 572) := by gcongr
      _ = K (1 / 96) ^ 1562 * ((P.p : ℝ) ^ 858 * (z₂ : ℝ) ^ 572) := by rw [← pow_add]
  have hlt := lt_of_mul_lt_mul_right hfinal (by positivity)
  exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_o2c hK1 (by decide) hlt (by decide : 1562 ≤ 6 * 266))
    (pow_le_pow_right₀ hK1 (by decide))

/-- **[Bloc 2 — Thm 6 (Synthèse `5 ≤ P.α ∧ omega P.index ≤ 2` : bornes sur `rad(d)` et `n`)]** :
Sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), pour **tout** nombre parfait impair
vérifiant `5 ≤ P.α` et `omega P.index ≤ 2` (Verrou B ET Verrou C confondus !), on a :
1. `(radical P.index : ℝ) < max (K (1 / 6) ^ 204) (K (1 / 96) ^ 166)` ;
2. `∃ B : ℕ`, tel que tout tel nombre parfait impair vérifie `n < B`. -/
theorem alpha_ge_five_omega_index_le_two_rad_and_n_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → omega P.index ≤ 2 →
      (radical P.index : ℝ) < max (K (1 / 6) ^ 204) (K (1 / 96) ^ 166)) ∧
    (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → omega P.index ≤ 2 → n < B) := by
  have hrad : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → omega P.index ≤ 2 →
      (radical P.index : ℝ) < max (K (1 / 6) ^ 204) (K (1 / 96) ^ 166) := by
    intro n hodd _ P hα5 hω2
    by_cases hα_eq5 : P.α = 5
    · have h5 := (alpha_five_omega_index_eq_two_abc_bound K hABC hodd P hα_eq5 hω2).2.2
      have hK1 : (1 : ℝ) ≤ K (1 / 96) := by
        have := (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide); linarith
      exact lt_of_lt_of_le (lt_of_lt_of_le h5 (pow_le_pow_right₀ hK1 (by decide))) (le_max_right _ _)
    · have hα9 : 9 ≤ P.α := by have := P.hα4; omega
      obtain ⟨_, _, _, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
          hsA_sf, hsB_sf, _, hsB_odd, hcop_sAB, _, hPs, hPv, hA_fac, hB_fac, hsA3, _⟩ :=
        alpha_ge_five_s_half_factorization n P hα5
      by_cases hsB1 : sB = 1
      · rw [hsB1, mul_one] at hPs
        rw [hsB1, mul_one] at hB_fac
        have h6 := (alpha_ge_five_omega_index_le_two_sB_one_abc_bound K hABC P hα5 hω2
          hsA_pos hy_pos hsA_sf hsA3 hPs hA_fac hB_fac).2
        exact lt_of_lt_of_le h6 (le_max_left _ _)
      · have hsB3 : 3 ≤ sB := by have := Nat.odd_iff.mp hsB_odd; omega
        have h96 := (alpha_ge_five_omega_index_eq_two_k_ge_five_abc_bound K hABC hodd P hα9 hω2
          hsA_pos hsB_pos hx_pos hy_pos hsA_sf hsB_sf hcop_sAB hsA3 hsB3 hPs hPv hA_fac hB_fac).2
        exact lt_of_lt_of_le h96 (le_max_right _ _)
  obtain ⟨R, hR⟩ := exists_nat_gt (max (K (1 / 6) ^ 204) (K (1 / 96) ^ 166))
  obtain ⟨B, hB⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  refine ⟨hrad, ⟨B, fun n hodd hperf P hα5 hω2 ↦ hB n hodd hperf P ?_⟩⟩
  have hlt : (radical P.index : ℝ) < (R : ℝ) := lt_trans (hrad n hodd hperf P hα5 hω2) hR
  exact le_of_lt (Nat.cast_lt.mp hlt)

/-! ### Bloc 3 — THÉORÈME MAÎTRE GLOBAL : Fermeture `100 %` de `omega P.index ≤ 2` (TOUS `P.α ≥ 1`) -/

/-- **[Bloc 3 — Thm 7 (THÉORÈME MAÎTRE GLOBAL : `100 %` de `omega P.index ≤ 2` sous les 4 variantes *abc*, ZERO `Poly = 0` !)]** :
Combine `DrisNarrowBandABC` (`P.α = 1 ∧ ω(d) = 1`), `LockCOmegaTwoComplete` (`T10`, `P.α = 1 ∧ ω(d) = 2`)
et `Thm 6` (`5 ≤ P.α ∧ ω(d) ≤ 2`, Verrou B ET Verrou C !) pour prouver la borne effective et la
**finitude complète** de `{n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, omega P.index ≤ 2}`
(TOUS `P.α ≥ 1`, Verrous A, B et C confondus) sous les **4 variantes *abc***
(`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC` — **ZERO `JointRadicalBoundStmt`, ZERO `Poly = 0`**). -/
theorem omega_index_le_two_complete_finite_of_abc :
    let S_le2 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, omega P.index ≤ 2}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ 2 → n < B) ∧ S_le2.Finite) ∧
    (ABCConjectureStmt → S_le2.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ 2 → n < B) ∧ S_le2.Finite) ∧
    (BakerExplicitABCStmt →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ 2 → n < B) ∧ S_le2.Finite) := by
  intro S_le2
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ 2 → n < B) ∧ S_le2.Finite := by
    intro K hABC
    obtain ⟨B₁, hB₁⟩ := exists_nat_gt (K (1 / 12) ^ 36)
    obtain ⟨⟨B₂, hB₂⟩, _⟩ := alpha_one_omega_two_complete_finite_of_abc.1 K hABC
    obtain ⟨B₅, hB₅⟩ := (alpha_ge_five_omega_index_le_two_rad_and_n_bound K hABC).2
    set B : ℕ := max (max B₁ B₂) B₅
    have hbound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ 2 → n < B := by
      intro n hodd hperf P hω2
      by_cases hα1 : P.α = 1
      · have hd15 : 15 ≤ P.index := fifteen_le_index n hodd hperf P
        have hω_pos : 1 ≤ omega P.index := by
          unfold omega; exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
        rcases (by omega : omega P.index = 1 ∨ omega P.index = 2) with hω1 | hω_eq2
        · have hm_lt : P.m < P.p :=
            (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.1.mpr hω1
          have hn_lt := (dris_narrow_band_effective_abc_bound K hABC n hodd hperf P hα1 hm_lt).2.2.2.2.2.1
          have hn_B1 : n < B₁ := Nat.cast_lt.mp (lt_trans hn_lt hB₁)
          exact lt_of_lt_of_le hn_B1 (le_trans (le_max_left B₁ B₂) (le_max_left _ _))
        · exact lt_of_lt_of_le (hB₂ n hodd hperf P hα1 hω_eq2)
            (le_trans (le_max_right B₁ B₂) (le_max_left _ _))
      · have hα5 : 5 ≤ P.α := by have := P.hα4; omega
        exact lt_of_lt_of_le (hB₅ n hodd hperf P hα5 hω2) (le_max_right _ _)
    have hfin : S_le2.Finite := by
      refine (Set.finite_lt_nat B).subset ?_
      rintro n ⟨hodd, hperf, P, hω2⟩
      exact hbound n hodd hperf P hω2
    exact ⟨⟨B, hbound⟩, hfin⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · have hEff_ex : ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
      classical
      refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
      simp only [dite_eq_left, hε]
      exact (hABC ε hε).choose_spec
    obtain ⟨K, hEff⟩ := hEff_ex
    exact (heff K hEff).2
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-! ### Bloc 4 — Split-Miracle `P.α = 5 ∧ P.p % 3 = 2`, Pont `AssemblyStatusV8` & Filtre anti-*spoof* -/

private theorem component_abc_a2_e2_lower_q_o2c
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q : ℕ} (P : OddPerfectParams n) (hq_m : q ∈ P.m.primeFactors)
    (he2 : P.m.factorization q = 2)
    (ha2 : 2 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)
    (N : ℕ) (hN : 1 ≤ N) :
    (P.p : ℝ) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ (N + 6) := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
  have hσ_pos : 0 < σ 1 (q ^ 4) := sigma_pp_pos_o2c hq_p 4
  have hp2_dvd : P.p ^ 2 ∣ σ 1 (q ^ 4) := by
    have := Nat.ordProj_dvd (σ 1 (q ^ (2 * P.m.factorization q))) P.p
    rw [he2] at this ha2
    exact dvd_trans (pow_dvd_pow P.p ha2) this
  obtain ⟨L, hL⟩ := hp2_dvd
  have hL_pos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | hpos
    · rw [mul_zero] at hL; omega
    · exact hpos
  have hgeom : 1 + (q - 1) * σ 1 (q ^ 4) = q ^ 5 := one_add_pred_mul_sigma_one_prime_pow hq_p 4
  have hq2 : 2 ≤ q := hq_p.two_le
  have hrad_le : radical (1 * ((q - 1) * σ 1 (q ^ 4)) * q ^ 5) ≤ q * (q - 1) * P.p * L := by
    have hMpos : 0 < q * (q - 1) * P.p * L :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq_p.pos (by omega)) P.hp_prime.pos) hL_pos
    refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_o2c hMpos fun r hr hr_d ↦ ?_)
    rw [one_mul, hL] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hrq1 | hrpL
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq1 q) P.p) L
      · rcases hr.dvd_mul.mp hrpL with hrp2 | hrL
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp2) _) L
        · exact dvd_mul_of_dvd_right hrL _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hrq) (q - 1)) P.p) L
  have habc := abc_nat_pow_o2c K hABC N Nat.zero_lt_one (Nat.mul_pos (by omega) hσ_pos) hgeom
    (Nat.coprime_one_left _) hrad_le hN
  have hprod_lt : (q * (q - 1) * P.p * L) * P.p < q ^ 6 := by
    have h1 : (q - 1) * (P.p ^ 2 * L) < q ^ 5 := by rw [← hL]; omega
    calc (q * (q - 1) * P.p * L) * P.p = q * ((q - 1) * (P.p ^ 2 * L)) := by ring
      _ < q * q ^ 5 := Nat.mul_lt_mul_of_pos_left h1 hq_p.pos
      _ = q ^ 6 := by ring
  have hprod_ltR : ((q * (q - 1) * P.p * L : ℕ) : ℝ) * (P.p : ℝ) < (q : ℝ) ^ 6 := by
    exact_mod_cast hprod_lt
  have hpow := pow_lt_pow_left₀ hprod_ltR (by positivity) (Nat.succ_ne_zero N)
  have hmul : (q : ℝ) ^ (5 * N) * (P.p : ℝ) ^ (N + 1) <
      (K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ (N + 6)) * (q : ℝ) ^ (5 * N) := by
    calc (q : ℝ) ^ (5 * N) * (P.p : ℝ) ^ (N + 1)
        = ((q ^ 5 : ℕ) : ℝ) ^ N * (P.p : ℝ) ^ (N + 1) := by rw [Nat.cast_pow, ← pow_mul]
      _ < (K (1 / (N : ℝ)) ^ N * ((q * (q - 1) * P.p * L : ℕ) : ℝ) ^ (N + 1)) * (P.p : ℝ) ^ (N + 1) :=
          mul_lt_mul_of_pos_right habc (by positivity)
      _ = K (1 / (N : ℝ)) ^ N * (((q * (q - 1) * P.p * L : ℕ) : ℝ) * (P.p : ℝ)) ^ (N + 1) := by
          rw [mul_pow]; ring
      _ < K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 6) ^ (N + 1) :=
          mul_lt_mul_of_pos_left hpow (by positivity)
      _ = (K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ (N + 6)) * (q : ℝ) ^ (5 * N) := by
          rw [← pow_mul, mul_assoc (K (1 / (N : ℝ)) ^ N), ← pow_add]; congr 2; ring
  exact lt_of_mul_lt_mul_left (by linarith : (q : ℝ) ^ (5 * N) * (P.p : ℝ) ^ (N + 1) <
    (q : ℝ) ^ (5 * N) * (K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ (N + 6))) (by positivity)

/-- **[Bloc 4 — Thm 8 (Split-Miracle `P.α = 5 ∧ P.p % 3 = 2`, ZERO `Poly = 0`)]** :
Sous `EffectiveABCConjectureStmt K`, pour tout nombre parfait impair avec `P.α = 5`, `P.m < P.p ^ 5`
et `P.p % 3 = 2` :
1. **`q ∣ (P.p + 1) / 2` à `a_q = 2, e_q = 2`** (coût `B` nul à `N = 24` !) ⇒ `(n : ℝ) < K (1 / 24) ^ 195` ;
2. **`q ∈ S_p` avec `q ∤ P.s` (`S_{uv}`) et `a_q = 2`** (à `N = 96`) ⇒ `(n : ℝ) < max (K (1 / 24) ^ 3240) (K (1 / 96) ^ 120)` ;
3. **Relèvement `3 ≤ |S_p|` → `4 ≤ |S_p|`** (`N = 96`) : soit `(n : ℝ) < max (K (1 / 24) ^ 3240) (K (1 / 96) ^ 2055)`,
   soit **`4 ≤ (eulerPreimages P).card`** et tout `q ∈ eulerPreimages P` avec `v_p = 2` vérifie
   `q ∣ P.s ∧ ¬ (q ∣ (P.p + 1) / 2)` (et il en existe au plus un) ! -/
theorem lock_b_alpha_five_p_mod_three_eq_two_split_miracle_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) (hp32 : P.p % 3 = 2) :
    (∀ q ∈ eulerPreimages P, P.m.factorization q = 2 →
      (σ 1 (q ^ 4)).factorization P.p = 2 → q ∣ (P.p + 1) / 2 →
      (n : ℝ) < K (1 / 24) ^ 195) ∧
    ((n : ℝ) < max (K (1 / 24) ^ 3240) (K (1 / 96) ^ 2055) ∨
      (4 ≤ (eulerPreimages P).card ∧
        (∀ q ∈ eulerPreimages P,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 →
          q ∣ P.s ∧ ¬ (q ∣ (P.p + 1) / 2)) ∧
        (∀ q₁ ∈ eulerPreimages P, ∀ q₂ ∈ eulerPreimages P,
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 →
          (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization P.p = 2 → q₁ = q₂))) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hK24_7 : (7 : ℝ) < K (1 / 24) := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
  have hK24_1 : (1 : ℝ) ≤ K (1 / 24) := by linarith
  have hK96_10 : (10 : ℝ) < K (1 / 96) := (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hK96_1 : (1 : ℝ) ≤ K (1 / 96) := by linarith
  have hn_lt_p15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have hnat : n < P.p ^ 15 := by
      have hm2 : P.m ^ 2 < (P.p ^ 5) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      calc n = P.p ^ 5 * P.m ^ 2 := by rw [← hα5]; exact P.hn_eq
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos 5)
        _ = P.p ^ 15 := by ring
    exact_mod_cast hnat
  -- Part 1: `q | (P.p + 1) / 2` with `e_q = 2, a_q = 2` at `N = 24`!
  have hs0_kill : ∀ q ∈ eulerPreimages P, P.m.factorization q = 2 →
      (σ 1 (q ^ 4)).factorization P.p = 2 → q ∣ (P.p + 1) / 2 →
      (n : ℝ) < K (1 / 24) ^ 195 := by
    intro q hq_S he2 ha2 hq_half
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    have h2_p1 : 2 ∣ P.p + 1 := by have := P.hp4; omega
    obtain ⟨k, hk_eq⟩ := hq_half
    have h2kq : 2 * k * q = P.p + 1 := by
      have := Nat.mul_div_cancel' h2_p1; rw [hk_eq] at this; linarith
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [mul_zero, zero_mul] at h2kq; omega
      · exact hpos
    have hp_dvd_poly : P.p ∣ 16 * k ^ 4 + 8 * k ^ 3 + 4 * k ^ 2 + 2 * k + 1 := by
      have hσ4 : σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
        rw [sigma_one_prime_pow hq_p]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hp_dvd_σ : P.p ∣ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
        rw [← hσ4]
        have := Nat.ordProj_dvd (σ 1 (q ^ 4)) P.p; rw [ha2] at this
        exact dvd_trans (dvd_pow_self P.p (by decide)) this
      have hmul : P.p ∣ (2 * k) ^ 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := dvd_mul_of_dvd_right hp_dvd_σ _
      have hid : (2 * k) ^ 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) =
          P.p * (P.p ^ 3 + (2 * k + 4) * P.p ^ 2 + (4 * k ^ 2 + 6 * k + 6) * P.p +
            (8 * k ^ 3 + 8 * k ^ 2 + 6 * k + 4)) +
          (16 * k ^ 4 + 8 * k ^ 3 + 4 * k ^ 2 + 2 * k + 1) := by
        have h1 : (2 * k) ^ 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) =
            (2 * k * q) ^ 4 + 2 * k * (2 * k * q) ^ 3 + 4 * k ^ 2 * (2 * k * q) ^ 2 +
            8 * k ^ 3 * (2 * k * q) + 16 * k ^ 4 := by ring
        rw [h1, h2kq]; ring
      rw [hid] at hmul
      exact (Nat.dvd_add_right (dvd_mul_right P.p _)).mp hmul
    have hq4_lt : (q : ℝ) ^ 4 < 5 * (P.p : ℝ) ^ 3 := by
      have hp_le31 : P.p ≤ 31 * k ^ 4 := by
        have hle := Nat.le_of_dvd (by positivity) hp_dvd_poly
        nlinarith [pow_pos hk_pos 2]
      have h16q4 : 16 * q ^ 4 * P.p < 80 * P.p ^ 4 := by
        have h1 : 16 * q ^ 4 * P.p ≤ 31 * (P.p + 1) ^ 4 := by
          calc 16 * q ^ 4 * P.p ≤ 16 * q ^ 4 * (31 * k ^ 4) := Nat.mul_le_mul_left _ hp_le31
            _ = 31 * (2 * k * q) ^ 4 := by ring
            _ = 31 * (P.p + 1) ^ 4 := by rw [h2kq]
        have h2 : 31 * (P.p + 1) ^ 4 < 80 * P.p ^ 4 := by
          have h5 : 5 ≤ P.p := hp5
          nlinarith [sq_nonneg P.p, sq_nonneg (P.p - 5)]
        exact lt_of_le_of_lt h1 h2
      have hnat : q ^ 4 < 5 * P.p ^ 3 := by nlinarith
      exact_mod_cast hnat
    have hcomp := component_abc_a2_e2_lower_q_o2c K hABC P hq_m he2 (by rw [he2, ha2]) 24 (by decide)
    have hcomp4 := pow_lt_pow_left₀ hcomp (by positivity) (by decide : 4 ≠ 0)
    have hq4_30 := pow_lt_pow_left₀ hq4_lt (by positivity) (by decide : 30 ≠ 0)
    have h5_lt : (5 : ℝ) < K (1 / 24) := by linarith
    have hp10 : (P.p : ℝ) ^ 10 < K (1 / 24) ^ 126 := by
      have hm : (P.p : ℝ) ^ 10 * (P.p : ℝ) ^ 90 < K (1 / 24) ^ 126 * (P.p : ℝ) ^ 90 := by
        calc (P.p : ℝ) ^ 10 * (P.p : ℝ) ^ 90 = ((P.p : ℝ) ^ 25) ^ 4 := by ring
          _ < (K (1 / 24) ^ 24 * (q : ℝ) ^ 30) ^ 4 := hcomp4
          _ = K (1 / 24) ^ 96 * ((q : ℝ) ^ 4) ^ 30 := by ring
          _ < K (1 / 24) ^ 96 * (5 * (P.p : ℝ) ^ 3) ^ 30 := mul_lt_mul_of_pos_left hq4_30 (by positivity)
          _ = K (1 / 24) ^ 96 * (5 : ℝ) ^ 30 * (P.p : ℝ) ^ 90 := by ring
          _ < K (1 / 24) ^ 96 * K (1 / 24) ^ 30 * (P.p : ℝ) ^ 90 := by gcongr
          _ = K (1 / 24) ^ 126 * (P.p : ℝ) ^ 90 := by rw [← pow_add]
      exact lt_of_mul_lt_mul_right hm (by positivity)
    have hp13 : (P.p : ℝ) < K (1 / 24) ^ 13 :=
      lt_pow_of_pow_lt_pow_o2c hK24_1 (by decide) hp10 (by decide)
    calc (n : ℝ) < (P.p : ℝ) ^ 15 := hn_lt_p15
      _ < (K (1 / 24) ^ 13) ^ 15 := pow_lt_pow_left₀ hp13 (by positivity) (by decide)
      _ = K (1 / 24) ^ 195 := by rw [← pow_mul]
  refine ⟨hs0_kill, ?_⟩
  by_cases hn_small : (n : ℝ) < max (K (1 / 24) ^ 3240) (K (1 / 96) ^ 2055)
  · exact Or.inl hn_small
  push_neg at hn_small
  have hn_ge24 : K (1 / 24) ^ 3240 ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_small
  have hn_ge96 : K (1 / 96) ^ 2055 ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_small
  -- Extract T14a + T19 facts for `n ≥ K(1/24)^3240`:
  have hT14 := (alpha_five_lock_b_preimages_volet_a_tight K hABC P hα5 hm_lt).resolve_left (by
    have h72 : K (1 / 24) ^ 72 ≤ K (1 / 24) ^ 3240 := pow_le_pow_right₀ hK24_1 (by decide)
    linarith)
  have hT19 := (alpha_five_preimages_sharp_volet_a_upgrade K hABC hodd P hα5 hm_lt).2.2.resolve_left (by
    intro h; linarith [h.1])
  have hall_ge2 : ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q := hT14.2.2.2 hp32
  have hall_a_le2 : ∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 2 :=
    hT14.1
  have ha2_eq2 : ∀ q ∈ eulerPreimages P,
      (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 → P.m.factorization q = 2 := by
    intro q hq ha2
    have hge := hall_ge2 q hq
    have hle := hT19 q hq ha2
    omega
  -- Pure-Nat `P.u < 2 * P.v` (from `P.m < P.p ^ 5`):
  have huv_lt : P.u * P.v < 2 * P.v ^ 2 := by
    have h1 : 2 * P.s * P.v ^ 2 = σ 1 (P.p ^ 5) := by rw [← hα5]; exact P.hsigma_p.symm
    have h2 : P.p ^ 5 < σ 1 (P.p ^ 5) := pow_lt_sigma_prime_pow_o2c P.hp_prime (by decide)
    have h3 : P.s * P.u * P.v < 2 * P.s * P.v ^ 2 := by
      have : P.m < 2 * P.s * P.v ^ 2 := lt_trans hm_lt (by omega)
      simpa only [OddPerfectParams.m] using this
    nlinarith [P.hs_pos]
  -- Helper: for ANY subset `R ⊆ eulerPreimages P`, `M_uv(R) := ∏ r ∈ R, r ^ (e_r - if r ∣ P.s then 1 else 0)`
  -- satisfies `M_uv(R) ∣ P.u * P.v` AND `P.p ^ A(R) < 2 * M_uv(R) ^ 4`!
  have hMuv_subset : ∀ R : Finset ℕ, R ⊆ eulerPreimages P →
      let M : ℕ := ∏ r ∈ R, r ^ (if r ∣ P.s then P.m.factorization r - 1 else P.m.factorization r)
      (∀ r ∈ R, (if r ∣ P.s then P.m.factorization r - 1 else P.m.factorization r) =
        (P.u * P.v).factorization r) ∧
      P.p ^ (∑ r ∈ R, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) < 2 * M ^ 4 := by
    intro R hR
    dsimp only
    have hR_m : R ⊆ P.m.primeFactors := fun r hr ↦ (Finset.mem_filter.mp (hR hr)).1
    have hfeq : ∀ r ∈ R, (if r ∣ P.s then P.m.factorization r - 1 else P.m.factorization r) =
        (P.u * P.v).factorization r := by
      intro r hr
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (hR_m hr)
      have hfm : P.m.factorization r = P.s.factorization r + (P.u * P.v).factorization r := by
        have hm_eq : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
        rw [hm_eq, Nat.factorization_mul P.hs_pos.ne' (Nat.mul_pos P.hu_pos P.hv_pos).ne', Finsupp.add_apply]
      split_ifs with hrs
      · have hs1 : P.s.factorization r = 1 := by
          have hge1 : 1 ≤ P.s.factorization r := (hr_p.dvd_iff_one_le_factorization P.hs_pos.ne').mp hrs
          have hle1 : P.s.factorization r ≤ 1 := by
            by_contra h
            have hr2 : r ^ 2 ∣ P.s := (hr_p.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
            rw [sq] at hr2; exact hr_p.not_isUnit (P.hs_sqfree r hr2)
          omega
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hrs, zero_add] at hfm; exact hfm
    have hmir := product_miracle_subset_o2c P R hR_m
    have hpow_le : (∏ r ∈ R, r ^ P.m.factorization r) ≤
        (∏ r ∈ R, r ^ (if r ∣ P.s then P.m.factorization r - 1 else P.m.factorization r)) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod' fun r hr ↦ ?_
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (hR_m hr)
      have he_ge2 : 2 ≤ P.m.factorization r := hall_ge2 r (hR hr)
      rw [← pow_mul]
      refine Nat.pow_le_pow_right hr_p.pos ?_
      split_ifs <;> omega
    refine ⟨hfeq, lt_of_lt_of_le hmir ?_⟩
    have hsq := Nat.pow_le_pow_left hpow_le 2
    rw [← pow_mul] at hsq
    exact Nat.mul_le_mul_left 2 hsq
  have heul96 : (4 * (P.v : ℝ)) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
    have h := (alpha_ge_five_euler_abc_four_v_param K hABC P (by omega) 96 (by decide)).1
    simpa only [hα5] using h
  -- Prove: NO `q ∈ S_p` with `a_q = 2` can satisfy `¬ q ∣ P.s`!
  have hall_a2_dvd_s : ∀ q ∈ eulerPreimages P,
      (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 → q ∣ P.s := by
    intro q hq ha2
    by_contra hns
    have he2 : P.m.factorization q = 2 := ha2_eq2 q hq ha2
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    set R : Finset ℕ := (eulerPreimages P).erase q
    have hAR : (∑ r ∈ R, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) = 3 := by
      have htot := (eulerPreimages_sum_factorization_and_card_bounds P).1
      rw [hα5, ← Finset.add_sum_erase _ _ hq, ha2] at htot
      omega
    have hMuv := hMuv_subset R (Finset.erase_subset q _)
    set M : ℕ := ∏ r ∈ R, r ^ (if r ∣ P.s then P.m.factorization r - 1 else P.m.factorization r)
    have hq2M_dvd : q ^ 2 * M ∣ P.u * P.v := by
      have hprod_eq : q ^ 2 * M = ∏ r ∈ insert q R, r ^ (P.u * P.v).factorization r := by
        rw [Finset.prod_insert (Finset.not_mem_erase q _)]
        congr 1
        · have hfm : P.m.factorization q = P.s.factorization q + (P.u * P.v).factorization q := by
            have hm_eq : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
            rw [hm_eq, Nat.factorization_mul P.hs_pos.ne' (Nat.mul_pos P.hu_pos P.hv_pos).ne', Finsupp.add_apply]
          rw [Nat.factorization_eq_zero_of_not_dvd hns, zero_add] at hfm
          rw [← hfm, he2]
        · exact Finset.prod_congr rfl fun r hr ↦ by rw [hMuv.1 r hr]
      rw [hprod_eq]
      have hsub_uv : insert q R ⊆ (P.u * P.v).primeFactors := by
        intro r hr
        have hr_S : r ∈ eulerPreimages P := by
          rcases Finset.mem_insert.mp hr with rfl | hrR
          · exact hq
          · exact Finset.mem_of_mem_erase hrR
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr_S).1
        have he_ge2 := hall_ge2 r hr_S
        have huv_pos_f : 1 ≤ (P.u * P.v).factorization r := by
          have hfm : P.m.factorization r = P.s.factorization r + (P.u * P.v).factorization r := by
            have hm_eq : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
            rw [hm_eq, Nat.factorization_mul P.hs_pos.ne' (Nat.mul_pos P.hu_pos P.hv_pos).ne', Finsupp.add_apply]
          have hs_le1 : P.s.factorization r ≤ 1 := by
            by_contra h
            have hr2 : r ^ 2 ∣ P.s := (hr_p.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
            rw [sq] at hr2; exact hr_p.not_isUnit (P.hs_sqfree r hr2)
          omega
        exact Nat.mem_primeFactors.mpr ⟨hr_p,
          (hr_p.dvd_iff_one_le_factorization (Nat.mul_pos P.hu_pos P.hv_pos).ne').mpr huv_pos_f,
          (Nat.mul_pos P.hu_pos P.hv_pos).ne'⟩
      calc ∏ r ∈ insert q R, r ^ (P.u * P.v).factorization r
          ∣ ∏ r ∈ (P.u * P.v).primeFactors, r ^ (P.u * P.v).factorization r :=
            Finset.prod_dvd_prod_of_subset _ _ _ hsub_uv
        _ = P.u * P.v := Nat.prod_factorization_pow_eq_self (Nat.mul_pos P.hu_pos P.hv_pos).ne'
    have hq8p3 : (q : ℝ) ^ 8 * (P.p : ℝ) ^ 3 < 32 * (P.v : ℝ) ^ 8 := by
      have h1 : q ^ 2 * M < 2 * P.v ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos P.hu_pos P.hv_pos) hq2M_dvd) huv_lt
      have h2 : P.p ^ 3 < 2 * M ^ 4 := by rw [← hAR]; exact hMuv.2
      have hnat : q ^ 8 * P.p ^ 3 < 32 * P.v ^ 8 := by
        calc q ^ 8 * P.p ^ 3 < q ^ 8 * (2 * M ^ 4) := Nat.mul_lt_mul_of_pos_left h2 (pow_pos (Nat.prime_of_mem_primeFactors hq_m).pos 8)
          _ = 2 * (q ^ 2 * M) ^ 4 := by ring
          _ < 2 * (2 * P.v ^ 2) ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h1 (by decide)) (by decide)
          _ = 32 * P.v ^ 8 := by ring
      exact_mod_cast hnat
    have hcomp := component_abc_a2_e2_lower_q_o2c K hABC P hq_m he2 (by omega) 96 (by decide)
    have hcomp8 := pow_lt_pow_left₀ hcomp (by positivity) (by decide : 8 ≠ 0)
    have hq8_102 := pow_lt_pow_left₀ hq8p3 (by positivity) (by decide : 102 ≠ 0)
    have hp1082 : (P.p : ℝ) ^ 1082 < 32 ^ 102 * K (1 / 96) ^ 768 * (P.v : ℝ) ^ 816 := by
      have hm : (P.p : ℝ) ^ 1082 * (q : ℝ) ^ 816 <
          (32 ^ 102 * K (1 / 96) ^ 768 * (P.v : ℝ) ^ 816) * (q : ℝ) ^ 816 := by
        calc (P.p : ℝ) ^ 1082 * (q : ℝ) ^ 816
            = ((P.p : ℝ) ^ 97) ^ 8 * ((q : ℝ) ^ 8 * (P.p : ℝ) ^ 3) ^ 102 := by ring
          _ < (K (1 / 96) ^ 96 * (q : ℝ) ^ 102) ^ 8 * (32 * (P.v : ℝ) ^ 8) ^ 102 :=
              mul_lt_mul'' hcomp8 hq8_102 (by positivity) (by positivity)
          _ = (32 ^ 102 * K (1 / 96) ^ 768 * (P.v : ℝ) ^ 816) * (q : ℝ) ^ 816 := by ring
      exact lt_of_mul_lt_mul_right hm (by positivity)
    have hpow97 := pow_lt_pow_left₀ hp1082 (by positivity) (by decide : 97 ≠ 0)
    have heul816 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 816 ≠ 0)
    have h32_le : (32 : ℝ) ^ 102 ≤ (4 : ℝ) ^ 816 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        ← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    have hcomb : (4 : ℝ) ^ (816 * 97) * (P.p : ℝ) ^ 104954 <
        (4 : ℝ) ^ (816 * 97) * (K (1 / 96) ^ 152832 * (P.p : ℝ) ^ 84048) := by
      calc (4 : ℝ) ^ (816 * 97) * (P.p : ℝ) ^ 104954
          = (4 : ℝ) ^ (816 * 97) * ((P.p : ℝ) ^ 1082) ^ 97 := by rw [← pow_mul]
        _ < (4 : ℝ) ^ (816 * 97) * (32 ^ 102 * K (1 / 96) ^ 768 * (P.v : ℝ) ^ 816) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = ((32 : ℝ) ^ 102) ^ 97 * K (1 / 96) ^ (768 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 816 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < ((32 : ℝ) ^ 102) ^ 97 * K (1 / 96) ^ (768 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 816 := by gcongr
        _ ≤ ((4 : ℝ) ^ 816) ^ 97 * K (1 / 96) ^ (768 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 816 := by gcongr
        _ = (4 : ℝ) ^ (816 * 97) * (K (1 / 96) ^ 152832 * (P.p : ℝ) ^ 84048) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    have hlt := lt_of_mul_lt_mul_left hcomb (by positivity)
    have hlt2 : (P.p : ℝ) ^ 20906 * (P.p : ℝ) ^ 84048 < K (1 / 96) ^ 152832 * (P.p : ℝ) ^ 84048 := by
      rwa [← pow_add]
    have hlt3 := lt_of_mul_lt_mul_right hlt2 (by positivity)
    have hp8 : (P.p : ℝ) < K (1 / 96) ^ 8 :=
      lt_pow_of_pow_lt_pow_o2c hK96_1 (by decide) hlt3 (by decide)
    have hn120 : (n : ℝ) < K (1 / 96) ^ 120 := by
      calc (n : ℝ) < (P.p : ℝ) ^ 15 := hn_lt_p15
        _ < (K (1 / 96) ^ 8) ^ 15 := pow_lt_pow_left₀ hp8 (by positivity) (by decide)
        _ = K (1 / 96) ^ 120 := by rw [← pow_mul]
    have h120_le : K (1 / 96) ^ 120 ≤ K (1 / 96) ^ 2055 := pow_le_pow_right₀ hK96_1 (by decide)
    linarith
  -- Prove: AT MOST ONE prime `q ∈ S_p` can have `a_q = 2`!
  have huniq_a2 : ∀ q₁ ∈ eulerPreimages P, ∀ q₂ ∈ eulerPreimages P,
      (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 →
      (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization P.p = 2 → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ ha₁ ha₂
    by_contra hne
    have he₁ : P.m.factorization q₁ = 2 := ha2_eq2 q₁ hq₁ ha₁
    have he₂ : P.m.factorization q₂ = 2 := ha2_eq2 q₂ hq₂ ha₂
    have hq₁_m : q₁ ∈ P.m.primeFactors := (Finset.mem_filter.mp hq₁).1
    have hq₂_m : q₂ ∈ P.m.primeFactors := (Finset.mem_filter.mp hq₂).1
    set R : Finset ℕ := ((eulerPreimages P).erase q₁).erase q₂
    have hq₂_in_er1 : q₂ ∈ (eulerPreimages P).erase q₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hq₂⟩
    have hAR : (∑ r ∈ R, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) = 1 := by
      have htot := (eulerPreimages_sum_factorization_and_card_bounds P).1
      rw [hα5, ← Finset.add_sum_erase _ _ hq₁, ha₁, ← Finset.add_sum_erase _ _ hq₂_in_er1, ha₂] at htot
      omega
    have hR_sub : R ⊆ eulerPreimages P :=
      Finset.Subset.trans (Finset.erase_subset q₂ _) (Finset.erase_subset q₁ _)
    have hMuv := hMuv_subset R hR_sub
    set M : ℕ := ∏ r ∈ R, r ^ (if r ∣ P.s then P.m.factorization r - 1 else P.m.factorization r)
    have hq1q2M_dvd : q₁ * q₂ * M ∣ P.u * P.v := by
      have hnot1 : q₁ ∉ insert q₂ R := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | hR1
        · exact hne rfl
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hR1)).1 rfl
      have hnot2 : q₂ ∉ R := Finset.not_mem_erase q₂ _
      have hprod_dvd : q₁ * q₂ * M ∣ ∏ r ∈ insert q₁ (insert q₂ R), r ^ (P.u * P.v).factorization r := by
        rw [Finset.prod_insert hnot1, Finset.prod_insert hnot2, mul_assoc]
        have hf_ge1 : ∀ r ∈ eulerPreimages P, 1 ≤ (P.u * P.v).factorization r := by
          intro r hr
          have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
          have he_ge2 := hall_ge2 r hr
          have hfm : P.m.factorization r = P.s.factorization r + (P.u * P.v).factorization r := by
            have hm_eq : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
            rw [hm_eq, Nat.factorization_mul P.hs_pos.ne' (Nat.mul_pos P.hu_pos P.hv_pos).ne', Finsupp.add_apply]
          have hs_le1 : P.s.factorization r ≤ 1 := by
            by_contra h
            have hr2 : r ^ 2 ∣ P.s := (hr_p.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
            rw [sq] at hr2; exact hr_p.not_isUnit (P.hs_sqfree r hr2)
          omega
        refine mul_dvd_mul (by simpa only [pow_one] using pow_dvd_pow q₁ (hf_ge1 q₁ hq₁)) ?_
        refine mul_dvd_mul (by simpa only [pow_one] using pow_dvd_pow q₂ (hf_ge1 q₂ hq₂)) ?_
        exact dvd_of_eq (Finset.prod_congr rfl fun r hr ↦ by rw [hMuv.1 r hr])
      have hsub_uv : insert q₁ (insert q₂ R) ⊆ (P.u * P.v).primeFactors := by
        intro r hr
        have hr_S : r ∈ eulerPreimages P := by
          rcases Finset.mem_insert.mp hr with rfl | hr2
          · exact hq₁
          · rcases Finset.mem_insert.mp hr2 with rfl | hrR
            · exact hq₂
            · exact hR_sub hrR
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr_S).1
        have he_ge2 := hall_ge2 r hr_S
        have huv_pos_f : 1 ≤ (P.u * P.v).factorization r := by
          have hfm : P.m.factorization r = P.s.factorization r + (P.u * P.v).factorization r := by
            have hm_eq : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
            rw [hm_eq, Nat.factorization_mul P.hs_pos.ne' (Nat.mul_pos P.hu_pos P.hv_pos).ne', Finsupp.add_apply]
          have hs_le1 : P.s.factorization r ≤ 1 := by
            by_contra h
            have hr2 : r ^ 2 ∣ P.s := (hr_p.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
            rw [sq] at hr2; exact hr_p.not_isUnit (P.hs_sqfree r hr2)
          omega
        exact Nat.mem_primeFactors.mpr ⟨hr_p,
          (hr_p.dvd_iff_one_le_factorization (Nat.mul_pos P.hu_pos P.hv_pos).ne').mpr huv_pos_f,
          (Nat.mul_pos P.hu_pos P.hv_pos).ne'⟩
      exact dvd_trans hprod_dvd (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub_uv)
        (dvd_of_eq (Nat.prod_factorization_pow_eq_self (Nat.mul_pos P.hu_pos P.hv_pos).ne')))
    have hq4p1 : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 4 * (P.p : ℝ) < 32 * (P.v : ℝ) ^ 8 := by
      have h1 : q₁ * q₂ * M < 2 * P.v ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos P.hu_pos P.hv_pos) hq1q2M_dvd) huv_lt
      have h2 : P.p < 2 * M ^ 4 := by
        have := hMuv.2; rw [hAR, pow_one] at this; exact this
      have hnat : (q₁ * q₂) ^ 4 * P.p < 32 * P.v ^ 8 := by
        calc (q₁ * q₂) ^ 4 * P.p < (q₁ * q₂) ^ 4 * (2 * M ^ 4) :=
              Nat.mul_lt_mul_of_pos_left h2 (pow_pos (Nat.mul_pos
                (Nat.prime_of_mem_primeFactors hq₁_m).pos (Nat.prime_of_mem_primeFactors hq₂_m).pos) 4)
          _ = 2 * (q₁ * q₂ * M) ^ 4 := by ring
          _ < 2 * (2 * P.v ^ 2) ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h1 (by decide)) (by decide)
          _ = 32 * P.v ^ 8 := by ring
      exact_mod_cast hnat
    have hc1 := component_abc_a2_e2_lower_q_o2c K hABC P hq₁_m he₁ (by omega) 96 (by decide)
    have hc2 := component_abc_a2_e2_lower_q_o2c K hABC P hq₂_m he₂ (by omega) 96 (by decide)
    have hc12 : (P.p : ℝ) ^ 194 < K (1 / 96) ^ 192 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 102 := by
      have hm := mul_lt_mul'' hc1 hc2 (by positivity) (by positivity)
      have hL : (P.p : ℝ) ^ 97 * (P.p : ℝ) ^ 97 = (P.p : ℝ) ^ 194 := by ring
      have hR : K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 * (K (1 / 96) ^ 96 * (q₂ : ℝ) ^ 102) =
          K (1 / 96) ^ 192 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 102 := by ring
      rwa [hL, hR] at hm
    have hc12_4 := pow_lt_pow_left₀ hc12 (by positivity) (by decide : 4 ≠ 0)
    have hq4_102 := pow_lt_pow_left₀ hq4p1 (by positivity) (by decide : 102 ≠ 0)
    have hp878 : (P.p : ℝ) ^ 878 < 32 ^ 102 * K (1 / 96) ^ 768 * (P.v : ℝ) ^ 816 := by
      have hm : (P.p : ℝ) ^ 878 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 408 <
          (32 ^ 102 * K (1 / 96) ^ 768 * (P.v : ℝ) ^ 816) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 408 := by
        calc (P.p : ℝ) ^ 878 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 408
            = ((P.p : ℝ) ^ 194) ^ 4 * (((q₁ : ℝ) * (q₂ : ℝ)) ^ 4 * (P.p : ℝ)) ^ 102 := by ring
          _ < (K (1 / 96) ^ 192 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 102) ^ 4 * (32 * (P.v : ℝ) ^ 8) ^ 102 :=
              mul_lt_mul'' hc12_4 hq4_102 (by positivity) (by positivity)
          _ = (32 ^ 102 * K (1 / 96) ^ 768 * (P.v : ℝ) ^ 816) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 408 := by ring
      exact lt_of_mul_lt_mul_right hm (by positivity)
    have hpow97 := pow_lt_pow_left₀ hp878 (by positivity) (by decide : 97 ≠ 0)
    have heul816 := pow_lt_pow_left₀ heul96 (by positivity) (by decide : 816 ≠ 0)
    have h32_le : (32 : ℝ) ^ 102 ≤ (4 : ℝ) ^ 816 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        ← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    have hcomb : (4 : ℝ) ^ (816 * 97) * (P.p : ℝ) ^ 85166 <
        (4 : ℝ) ^ (816 * 97) * (K (1 / 96) ^ 152832 * (P.p : ℝ) ^ 84048) := by
      calc (4 : ℝ) ^ (816 * 97) * (P.p : ℝ) ^ 85166
          = (4 : ℝ) ^ (816 * 97) * ((P.p : ℝ) ^ 878) ^ 97 := by rw [← pow_mul]
        _ < (4 : ℝ) ^ (816 * 97) * (32 ^ 102 * K (1 / 96) ^ 768 * (P.v : ℝ) ^ 816) ^ 97 :=
            mul_lt_mul_of_pos_left hpow97 (by positivity)
        _ = ((32 : ℝ) ^ 102) ^ 97 * K (1 / 96) ^ (768 * 97) * ((4 * (P.v : ℝ)) ^ 97) ^ 816 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < ((32 : ℝ) ^ 102) ^ 97 * K (1 / 96) ^ (768 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 816 := by gcongr
        _ ≤ ((4 : ℝ) ^ 816) ^ 97 * K (1 / 96) ^ (768 * 97) *
              (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 816 := by gcongr
        _ = (4 : ℝ) ^ (816 * 97) * (K (1 / 96) ^ 152832 * (P.p : ℝ) ^ 84048) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    have hlt := lt_of_mul_lt_mul_left hcomb (by positivity)
    have hlt2 : (P.p : ℝ) ^ 1118 * (P.p : ℝ) ^ 84048 < K (1 / 96) ^ 152832 * (P.p : ℝ) ^ 84048 := by
      rwa [← pow_add]
    have hlt3 := lt_of_mul_lt_mul_right hlt2 (by positivity)
    have hp137 : (P.p : ℝ) < K (1 / 96) ^ 137 :=
      lt_pow_of_pow_lt_pow_o2c hK96_1 (by decide) hlt3 (by decide)
    have hn2055 : (n : ℝ) < K (1 / 96) ^ 2055 := by
      calc (n : ℝ) < (P.p : ℝ) ^ 15 := hn_lt_p15
        _ < (K (1 / 96) ^ 137) ^ 15 := pow_lt_pow_left₀ hp137 (by positivity) (by decide)
        _ = K (1 / 96) ^ 2055 := by rw [← pow_mul]
    linarith
  -- Deduce `4 ≤ (eulerPreimages P).card`!
  have hcard4 : 4 ≤ (eulerPreimages P).card := by
    have hsum5 : (∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) = 5 := by
      rw [(eulerPreimages_sum_factorization_and_card_bounds P).1, hα5]
    by_cases hex2 : ∃ q₀ ∈ eulerPreimages P,
        (σ 1 (q₀ ^ (2 * P.m.factorization q₀))).factorization P.p = 2
    · obtain ⟨q₀, hq₀, ha₀⟩ := hex2
      have hrest : (∑ q ∈ (eulerPreimages P).erase q₀,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) = 3 := by
        rw [← Finset.add_sum_erase _ _ hq₀, ha₀] at hsum5; omega
      have hle_card : (∑ q ∈ (eulerPreimages P).erase q₀,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ≤
          ((eulerPreimages P).erase q₀).card := by
        calc ∑ q ∈ (eulerPreimages P).erase q₀,
              (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            ≤ ∑ _q ∈ (eulerPreimages P).erase q₀, 1 := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hqS := Finset.mem_of_mem_erase hq
              have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
              have hle2 := hall_a_le2 q hqS
              have hne2 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≠ 2 :=
                fun h2 ↦ hne (huniq_a2 q hqS q₀ hq₀ h2 ha₀)
              omega
          _ = ((eulerPreimages P).erase q₀).card := by simp
      have her := Finset.card_erase_of_mem hq₀
      omega
    · push_neg at hex2
      have hle_card : (∑ q ∈ eulerPreimages P,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ≤ (eulerPreimages P).card := by
        calc ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            ≤ ∑ _q ∈ eulerPreimages P, 1 := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hle2 := hall_a_le2 q hq
              have hne2 := hex2 q hq
              omega
          _ = (eulerPreimages P).card := by simp
      omega
  refine Or.inr ⟨hcard4, fun q hq ha2 ↦ ⟨hall_a2_dvd_s q hq ha2, fun hhalf ↦ ?_⟩, huniq_a2⟩
  have he2 := ha2_eq2 q hq ha2
  have ha2' : (σ 1 (q ^ 4)).factorization P.p = 2 := by rwa [he2] at ha2
  have hn195 := hs0_kill q hq he2 ha2' hhalf
  have h195_le : K (1 / 24) ^ 195 ≤ K (1 / 24) ^ 3240 := pow_le_pow_right₀ hK24_1 (by decide)
  linarith

/-- **[Bloc 4 — Thm 9 (Pont direct sur `AssemblyStatusV8.lean`)]** :
Montre comment `T24` resserre immédiatement les 6 verrous Volet A d'`AssemblyStatusV8` :
1. **`3 ≤ omega P.index`** sur `ResLockBNot3V8`, `ResLockBAlpha5V8`, `ResLockBAlphaGe17V8` et
   `ResLockCAlphaGe5V8` dès `max (K (1 / 6) ^ 204) (K (1 / 96) ^ 166) ≤ R` (rejoignant
   `ResLockCOmegaGe3G1V8` et `ResLockCOmegaGe3GGt1V8` qui ont déjà `3 ≤ omega P.index`) ;
2. **Dominance Verrou C (`ResLockCAlphaGe5V8`)** : dès `K (1 / 24) ^ 48 ≤ P.p`,
   `25 * pureVPreimagesValSum P ≤ 2 * P.α + 52` (`≥ 92 %` de `P.p ^ P.α` vient de `P.index.primeFactors`) ;
3. **Obstruction pure `ℕ` sur `ResLockCOmegaGe3G1V8`** : si `P.m.factorization q₀ = 1`, alors pour tout
   diviseur impair `q ∣ P.s * P.v ^ 2`, on a `¬ (q₀ ^ 2 ∣ q ^ 2 + q + 1)` ;
4. **Upgrade Split-Miracle sur `ResLockBAlpha5V8`** : pour `P.p % 3 = 2` et `n ≥ max (K(1/24)^3240) (K(1/96)^2055)`,
   `4 ≤ (eulerPreimages P).card` et tout `q ∈ S_p` à `v_p = 2` vérifie `q ∣ P.s ∧ ¬ (q ∣ (P.p + 1) / 2)`. -/
theorem assembly_v8_omega_index_ge_three_and_verrou_c_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b R K_d S M : ℕ)
    (hR : max (K (1 / 6) ^ 204) (K (1 / 96) ^ 166) ≤ (R : ℝ))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockBNot3V8 a b R S n P → 3 ≤ omega P.index) ∧
    (ResLockBAlpha5V8 a b R S n P →
      3 ≤ omega P.index ∧
      (P.p % 3 = 2 → max (K (1 / 24) ^ 3240) (K (1 / 96) ^ 2055) ≤ (n : ℝ) →
        4 ≤ (eulerPreimages P).card ∧
        ∀ q ∈ eulerPreimages P,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 →
          q ∣ P.s ∧ ¬ (q ∣ (P.p + 1) / 2))) ∧
    (ResLockBAlphaGe17V8 a b R S n P → 3 ≤ omega P.index) ∧
    (ResLockCAlphaGe5V8 a b R K_d S n P →
      3 ≤ omega P.index ∧
      (K (1 / 24) ^ 48 ≤ (P.p : ℝ) →
        25 * pureVPreimagesValSum P ≤ 2 * P.α + 52 ∧
        23 * P.α ≤ 25 * (∑ r ∈ P.index.primeFactors,
          (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) + 52)) ∧
    (∀ q₀ : ℕ, ResLockCOmegaGe3G1V8 R K_d M n P q₀ → P.m.factorization q₀ = 1 →
      ∀ q : ℕ, Odd q → q ∣ P.s * P.v ^ 2 → ¬ (q₀ ^ 2 ∣ q ^ 2 + q + 1)) := by
  have hge3_of : 5 ≤ P.α → R < radical P.index → 3 ≤ omega P.index := by
    intro hα5 hRlt
    by_contra hlt3
    have hrad := (alpha_ge_five_omega_index_le_two_rad_and_n_bound K hABC).1 n hodd hperf P hα5 (by omega)
    have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
    linarith
  refine ⟨fun h ↦ hge3_of (by have := h.1.1.1.1.1; omega) h.1.1.1.1.2.2.2.2.1,
    fun h ↦ ⟨hge3_of (by have := h.1.1.1.1.1; omega) h.1.1.1.1.2.2.2.2.2.2.2.1, fun hp32 hn_ge ↦ ?_⟩,
    fun h ↦ hge3_of (by have := h.1.1.1.1.1; omega) h.1.1.1.1.2.2.2.2.2.2.2.2.1,
    fun h ↦ ⟨hge3_of h.1.1.1.1.1 h.1.1.1.1.2.2.1, fun hKp ↦
      (pure_v_product_miracle_and_verrou_c_dominance K hABC P).2.2.1 h.1.1.1.1.1 hKp⟩,
    fun q₀ h he₀1 q hq_odd hq_sv2 ↦ ?_⟩
  · have hα5 : P.α = 5 := h.1.1.1.1.1
    have hm_lt : P.m < P.p ^ 5 := h.1.1.1.1.2.2.2.2.2.1
    have hsp := (lock_b_alpha_five_p_mod_three_eq_two_split_miracle_abc K hABC hodd P hα5 hm_lt hp32).2
    rcases hsp with hlt | ⟨hcard4, hall, _⟩
    · linarith
    · exact ⟨hcard4, hall⟩
  · have hα1 : P.α = 1 := h.1.1.1.1.1
    have hq₀_m : q₀ ∈ P.m.primeFactors := h.1.1.1.1.2.2.2.2.2.2.2.2.1
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := h.1.1.1.1.2.2.2.2.2.2.2.2.2.1
    have hg1 : eulerGeneratorCofactor P q₀ = 1 := h.1.1.1.1.2.2.2.2.2.2.2.2.2.2.1
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hq₀_odd : Odd q₀ := by
      have hq₀_n : q₀ ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _
      exact hq₀_p.odd_of_ne_two fun h2 ↦
        (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hq₀_n))
    have hσ2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 2 + q₀ + 1 := by
      rw [he₀1, mul_one, sigma_one_prime_pow hq₀_p]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have hp_eq : P.p = q₀ ^ 2 + q₀ + 1 := by
      have hmul : P.p * eulerGeneratorCofactor P q₀ = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
        Nat.mul_div_cancel' hp_dvd
      rw [hg1, mul_one, hσ2] at hmul; exact hmul
    have hp1_eq : q₀ ^ 2 + q₀ + 2 = 2 * (P.s * P.v ^ 2) := by
      have hσp := P.hsigma_p
      rw [hα1, sigma_one_prime_pow P.hp_prime] at hσp
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hσp
      linarith
    have hq_dvd_q0 : q ∣ q₀ ^ 2 + q₀ + 2 := by
      rw [hp1_eq]; exact dvd_mul_of_dvd_right hq_sv2 2
    exact half_eq_reciprocity_phi3_dvd_pure_nat.2.2.2 q₀ q hq₀_p hq₀_odd hq_odd hq_dvd_q0

/-- **[Bloc 4 — Thm 10 (Filtre anti-*spoof* `100 % ℕ` & témoins exacts `T24`)]** :
Vérifie symboliquement (`IMP-04`) que `descartesSpoof` (`198585576189 = 22021 * 3003 ^ 2`,
indice formel `819 = 3 ^ 2 * 7 * 13`, `omega 819 = 3`) échoue sur la primalité de `22021` et la
perfection tout en ayant `omega 819 = 3`, et certifie les témoins exacts des identités de `Thm 1`
(`(313, 3, 49, 312901)` et `(13, 61, 3)`). -/
theorem descartesSpoof_and_omega_index_le_two_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
      819 = 3 ^ 2 * 7 * 13 ∧
      omega 819 = 3) ∧
    (Nat.Prime 313 ∧ 2 * 49 * 312901 = 313 ^ 3 + 1 ∧
      313 ∣ 312901 ^ 2 + 312901 + 1 ∧ 313 ∣ 4 * 49 ^ 2 + 2 * 49 + 1) ∧
    (Nat.Prime 13 ∧ 61 * 3 = 13 ^ 2 + 13 + 1 ∧
      13 ∣ 3 ^ 2 + 3 + 1 ∧ 13 ∣ 61 ^ 2 + 61 + 1) ∧
    (Nat.Prime 17 ∧ Odd 17 ∧ Odd 19 ∧ 19 ∣ 17 ^ 2 + 17 + 2 ∧
      ¬ (17 ^ 2 ∣ 19 ^ 2 + 19 + 1)) := by
  have hsp := descartesSpoof_assembly_status_v8_filter
  have hω819 : omega 819 = 3 := by
    unfold omega
    have hpf : (819 : ℕ).primeFactors = {3, 7, 13} := by
      have h819 : (819 : ℕ) = 3 ^ 2 * 7 * 13 := by decide
      rw [h819, Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_pow 3 (by decide),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 7),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 13)]
      ext x; simp; tauto
    rw [hpf]; decide
  refine ⟨⟨hsp.2.2.2.2.1.1.1, hsp.1.1.1.1.2.1, hsp.1.1.1.1.2.2.1, by decide, hω819⟩,
    ⟨by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide, by decide,
      half_eq_reciprocity_phi3_dvd_pure_nat.2.2.2 17 19 (by norm_num) (by decide) (by decide)
        (by decide)⟩⟩

end T24OmegaIndexLeTwoProbe

-- Contrôle `rfl` sur la définition `@[expose]` + `#print axioms` sur les 10 théorèmes publics
section ProbeChecks

example {n : ℕ} (P : Strategy.OddPerfectParams n) :
    T24OmegaIndexLeTwoProbe.pureVPreimagesValSum P =
      ∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (ArithmeticFunction.sigma 1 (r ^ (2 * P.m.factorization r))).factorization P.p := rfl

#print axioms T24OmegaIndexLeTwoProbe.half_eq_reciprocity_phi3_dvd_pure_nat
#print axioms T24OmegaIndexLeTwoProbe.pure_v_product_miracle_and_verrou_c_dominance
#print axioms T24OmegaIndexLeTwoProbe.alpha_ge_five_omega_index_le_two_sB_one_abc_bound
#print axioms T24OmegaIndexLeTwoProbe.alpha_ge_five_omega_index_eq_two_k_ge_five_abc_bound
#print axioms T24OmegaIndexLeTwoProbe.alpha_five_omega_index_eq_two_abc_bound
#print axioms T24OmegaIndexLeTwoProbe.alpha_ge_five_omega_index_le_two_rad_and_n_bound
#print axioms T24OmegaIndexLeTwoProbe.omega_index_le_two_complete_finite_of_abc
#print axioms T24OmegaIndexLeTwoProbe.lock_b_alpha_five_p_mod_three_eq_two_split_miracle_abc
#print axioms T24OmegaIndexLeTwoProbe.assembly_v8_omega_index_ge_three_and_verrou_c_bridge
#print axioms T24OmegaIndexLeTwoProbe.descartesSpoof_and_omega_index_le_two_filter

end ProbeChecks
'''

def main():
    t0 = time.perf_counter()
    lines = LEAN_T24_FULL.splitlines()
    print(f"Running read-only Lean v4.37.0 probe for T24 ({len(lines)} lines)...")
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=LEAN_T24_FULL,
        text=True,
        capture_output=True,
    )
    dt = time.perf_counter() - t0
    if proc.stdout:
        print("=== STDOUT ===")
        print(proc.stdout)
    if proc.stderr:
        print("=== STDERR ===")
        print(proc.stderr)
    print(f"Exit code: {proc.returncode} | Elapsed: {dt:.2f} s")
    sys.exit(proc.returncode)

if __name__ == "__main__":
    main()
