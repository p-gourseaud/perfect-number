#!/usr/bin/env python3
"""
Sprint 43 (Cycle 69) Track B — Read-only Lean v4.37.0 Probe (Part 1: Blocs 0, 1, 2)
for T26 (`strategy/Strategy/Proofs/LockCEoOneOmegaThreeVoletAComplete.lean`).
Pipes Lean code directly to `lake env lean --stdin -DwarningAsError=true`.
NEVER modifies any `.lean` file or runs `lake build`.
"""
import subprocess
import sys
import time

LEAN_CODE = r"""module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV9

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneDeep
import Strategy.Proofs.LockCEoOneGOneVoletADeep
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_e1o3`) et élimination exacte de Goormaghtigh -/

private theorem m_pos_e1o3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_e1o3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem sigma_pp_pos_e1o3 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem odd_of_dvd_odd_e1o3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha | ha
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha) hab))
  · exact ha

private theorem sigma_prime_pow_lt_two_pow_e1o3 {q e : ℕ} (hq : q.Prime) :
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

private theorem prime_pow_lt_sigma_e1o3 {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_m_sq_prod_e1o3 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_e1o3 P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem factorization_prod_apply_e1o3 (S : Finset ℕ) (f : ℕ → ℕ)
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

private theorem not_dvd_sigma_self_e1o3 {q e : ℕ} (hq : q.Prime) : ¬ q ∣ σ 1 (q ^ e) := by
  intro hdvd
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq_pow : q ∣ q ^ (e + 1) := dvd_pow_self q (Nat.succ_ne_zero e)
  have hq_mul : q ∣ (q - 1) * σ 1 (q ^ e) := dvd_mul_of_dvd_right hdvd (q - 1)
  have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp (hgeom.symm ▸ hq_pow)
  exact hq.not_dvd_one hq_one

private theorem radical_dvd_of_prime_dvd_e1o3 {a M : ℕ} (hM : 0 < M)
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

private theorem abc_nat_pow_e1o3 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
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

private theorem lt_pow_of_pow_lt_pow_e1o3 {x M : ℝ} {a b E : ℕ}
    (hM1 : 1 ≤ M) (_ha : 0 < a) (hlt : x ^ a < M ^ b) (hbe : b ≤ E * a) :
    x < M ^ E := by
  have h1 : x ^ a < (M ^ E) ^ a := by
    calc x ^ a < M ^ b := hlt
      _ ≤ M ^ (E * a) := pow_le_pow_right₀ hM1 hbe
      _ = (M ^ E) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (pow_nonneg (by linarith) E) h1

private theorem ten_lt_K_480_e1o3 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (10 : ℝ) < K (1 / (480 : ℝ)) := by
  simpa using (abc_witness_seven_and_ten_lt_K K hABC).2 480 (by decide)

private theorem sigma_prime_pow_dvd_index_of_ne_q0_e1o3 {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
  have hpair_dvd : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) * σ 1 (q ^ (2 * P.m.factorization q)) ∣
      σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_prod_e1o3 P]
    have hsub : ({q₀, q} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hq₀_m
      · rw [Finset.mem_singleton.mp hx']; exact hq_m
    have hprod := Finset.prod_dvd_prod_of_subset _ _
      (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hsub
    rwa [Finset.prod_pair hne.symm] at hprod
  have hpmul : P.p * σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p * P.index := by
    rw [← hσ_eq]; exact dvd_trans (mul_dvd_mul_right hp_dvd _) hpair_dvd
  exact (mul_dvd_mul_iff_left P.hp_prime.ne_zero).mp hpmul

private theorem sigma_prime_pow_eq_three_primes_e1o3 {q₀ q₁ q₂ x : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (hx_pos : 0 < x)
    (hsub : x.primeFactors ⊆ {q₀, q₁, q₂}) :
    x = q₀ ^ x.factorization q₀ * q₁ ^ x.factorization q₁ * q₂ ^ x.factorization q₂ := by
  have hprod := Nat.prod_factorization_pow_eq_self hx_pos.ne'
  rw [← hprod]
  have hsupp : x.factorization.support ⊆ {q₀, q₁, q₂} := by
    rwa [Nat.support_factorization]
  have heq : (∏ p ∈ x.factorization.support, p ^ x.factorization p) =
      ∏ p ∈ ({q₀, q₁, q₂} : Finset ℕ), p ^ x.factorization p := by
    refine Finset.prod_subset hsupp fun p _ hp ↦ ?_
    have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hz, pow_zero]
  rw [heq, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]
  have _ := (hq₀, hq₁, hq₂)
  ring

private theorem prime_pow_abc_two_factors_e1o3 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q e A B : ℕ} (N : ℕ) (hN : 0 < N) (hq : q.Prime) (hA : 0 < A) (hB : 0 < B)
    (heq : σ 1 (q ^ (2 * e)) = A * B)
    {R : ℕ} (hR : 0 < R) (hR_dvd : ∀ r : ℕ, r.Prime → r ∣ (q - 1) * (A * B) * q → r ∣ R) :
    ((q : ℝ) ^ (2 * e + 1)) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hgeom : 1 + (q - 1) * (A * B) = q ^ (2 * e + 1) := by
    rw [← heq]; exact one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have hq2 : 2 ≤ q := hq.two_le
  have hb_pos : 0 < (q - 1) * (A * B) := Nat.mul_pos (by omega) (Nat.mul_pos hA hB)
  have hrad : radical (1 * ((q - 1) * (A * B)) * q ^ (2 * e + 1)) ≤ R := by
    refine Nat.le_of_dvd hR (radical_dvd_of_prime_dvd_e1o3 hR fun r hr hd ↦ ?_)
    rw [one_mul] at hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact hR_dvd r hr (dvd_mul_of_dvd_left h1 q)
    · exact hR_dvd r hr (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h2) _)
  have h := abc_nat_pow_e1o3 K hABC N (by decide : 0 < 1) hb_pos hgeom
    (Nat.coprime_one_left _) hrad hN
  simpa only [Nat.cast_pow] using h

/-- Élimination de Goormaghtigh à 2 premiers distincts (`q₁ ≠ q₂`) :
si `σ(q₁^(2e₁)) = q₀ * q₂^b₁`, `σ(q₂^(2e₂)) = q₀ * q₁^b₂`, `b₂ ≤ 2*e₁`, et
`(q₂ - 1) * q₁^b₂ ≥ (q₁ - 1) * q₂^b₁`, alors pour tout `2 ≤ N`,
`((q₀ * q₂^b₁ : ℕ) : ℝ) ^ (N - 1) < K (1 / N) ^ N * q₁^(N + 2) * q₂^(2*N + 3)`. -/
private theorem goormaghtigh_two_prime_elim_e1o3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN2 : 2 ≤ N)
    {q₀ q₁ q₂ e₁ e₂ b₁ b₂ : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne12 : q₁ ≠ q₂)
    (he₁ : 1 ≤ e₁) (hb₂ : b₂ ≤ 2 * e₁)
    (hσ₁ : σ 1 (q₁ ^ (2 * e₁)) = q₀ * q₂ ^ b₁)
    (hσ₂ : σ 1 (q₂ ^ (2 * e₂)) = q₀ * q₁ ^ b₂)
    (hord : (q₁ - 1) * q₂ ^ b₁ ≤ (q₂ - 1) * q₁ ^ b₂) :
    ((q₀ * q₂ ^ b₁ : ℕ) : ℝ) ^ (N - 1) <
      K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) := by
  have hq₁2 : 2 ≤ q₁ := hq₁.two_le
  have hq₂2 : 2 ≤ q₂ := hq₂.two_le
  have hg₁ : 1 + (q₁ - 1) * (q₀ * q₂ ^ b₁) = q₁ ^ (2 * e₁ + 1) := by
    rw [← hσ₁]; exact one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e₁)
  have hg₂ : 1 + (q₂ - 1) * (q₀ * q₁ ^ b₂) = q₂ ^ (2 * e₂ + 1) := by
    rw [← hσ₂]; exact one_add_pred_mul_sigma_one_prime_pow hq₂ (2 * e₂)
  set T₁ := (q₂ - 1) * q₁ ^ (2 * e₁ + 1 + b₂)
  set T₂ := (q₁ - 1) * q₂ ^ (2 * e₂ + 1 + b₁)
  set Mbig := (q₁ - 1) * (q₂ - 1) * q₀ * q₁ ^ b₂ * q₂ ^ b₁
  set U₁ := (q₂ - 1) * q₁ ^ b₂
  set U₂ := (q₁ - 1) * q₂ ^ b₁
  have hT₁_eq : T₁ = Mbig + U₁ := by
    have h1 : q₁ ^ (2 * e₁ + 1 + b₂) = q₁ ^ b₂ * q₁ ^ (2 * e₁ + 1) := by rw [pow_add, mul_comm]
    dsimp only [T₁, Mbig, U₁]; rw [h1, ← hg₁]; ring
  have hT₂_eq : T₂ = Mbig + U₂ := by
    have h2 : q₂ ^ (2 * e₂ + 1 + b₁) = q₂ ^ b₁ * q₂ ^ (2 * e₂ + 1) := by rw [pow_add, mul_comm]
    dsimp only [T₂, Mbig, U₂]; rw [h2, ← hg₂]; ring
  have hT₁_ne_T₂ : T₁ ≠ T₂ := by
    intro heq
    have hq1_T1 : q₁ ∣ T₁ := dvd_mul_of_dvd_right (dvd_pow_self q₁ (by omega)) _
    have hq1_T2 : q₁ ∣ T₂ := heq ▸ hq1_T1
    rcases hq₁.dvd_mul.mp hq1_T2 with h1 | h2
    · have : q₁ ∣ 1 := by
        have hsum : (q₁ - 1) + 1 = q₁ := by omega
        exact (Nat.dvd_add_right h1).mp (hsum.symm ▸ dvd_rfl)
      exact hq₁.not_dvd_one this
    · exact hne12 ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp (hq₁.dvd_of_dvd_pow h2))
  have hU2_lt_U1 : U₂ < U₁ := by omega
  set D := Nat.gcd (q₁ - 1) (q₂ - 1)
  have hD_pos : 0 < D := Nat.gcd_pos_of_pos_left _ (by omega)
  have hD1 : D ∣ q₁ - 1 := Nat.gcd_dvd_left _ _
  have hD2 : D ∣ q₂ - 1 := Nat.gcd_dvd_right _ _
  set u₁ := (q₁ - 1) / D
  set u₂ := (q₂ - 1) / D
  have hu₁_eq : D * u₁ = q₁ - 1 := Nat.mul_div_cancel' hD1
  have hu₂_eq : D * u₂ = q₂ - 1 := Nat.mul_div_cancel' hD2
  have hu₁_pos : 0 < u₁ := by nlinarith
  have hu₂_pos : 0 < u₂ := by nlinarith
  have hcop_u : Nat.Coprime u₁ u₂ := by
    have h := Nat.gcd_div hD1 hD2
    rw [show Nat.gcd (q₁ - 1) (q₂ - 1) = D from rfl, Nat.div_self hD_pos] at h
    exact h
  set a := u₁ * q₂ ^ (2 * e₂ + 1 + b₁)
  set b := u₂ * q₁ ^ b₂ - u₁ * q₂ ^ b₁
  set c := u₂ * q₁ ^ (2 * e₁ + 1 + b₂)
  have ha_pos : 0 < a := Nat.mul_pos hu₁_pos (pow_pos hq₂.pos _)
  have hb_pos : 0 < b := by
    have h1 : D * (u₁ * q₂ ^ b₁) < D * (u₂ * q₁ ^ b₂) := by
      have : D * (u₁ * q₂ ^ b₁) = U₂ := by dsimp only [U₂]; rw [← mul_assoc, hu₁_eq]
      have : D * (u₂ * q₁ ^ b₂) = U₁ := by dsimp only [U₁]; rw [← mul_assoc, hu₂_eq]
      omega
    have h2 : u₁ * q₂ ^ b₁ < u₂ * q₁ ^ b₂ := Nat.lt_of_mul_lt_mul_left h1
    omega
  have habc : a + b = c := by
    have hDmul : D * (a + b) = D * c := by
      have hDa : D * a = T₂ := by dsimp only [a, T₂]; rw [← mul_assoc, hu₁_eq]
      have hDc : D * c = T₁ := by dsimp only [c, T₁]; rw [← mul_assoc, hu₂_eq]
      have hDb : D * b = U₁ - U₂ := by
        have hle : u₁ * q₂ ^ b₁ ≤ u₂ * q₁ ^ b₂ := by
          have : D * (u₁ * q₂ ^ b₁) ≤ D * (u₂ * q₁ ^ b₂) := by
            have : D * (u₁ * q₂ ^ b₁) = U₂ := by dsimp only [U₂]; rw [← mul_assoc, hu₁_eq]
            have : D * (u₂ * q₁ ^ b₂) = U₁ := by dsimp only [U₁]; rw [← mul_assoc, hu₂_eq]
            omega
          exact Nat.le_of_mul_le_mul_left this hD_pos
        dsimp only [b, U₁, U₂]
        rw [Nat.mul_sub_left_distrib, ← mul_assoc, hu₂_eq, ← mul_assoc, hu₁_eq]
      rw [mul_add, hDa, hDb, hDc, hT₁_eq, hT₂_eq]; omega
    exact Nat.eq_of_mul_eq_mul_left hD_pos hDmul
  have hcop_ac : Nat.Coprime a c := by
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.Coprime.mul_right hcop_u ?_
      refine (Nat.Coprime.pow_right _ ?_)
      have hcop1 : Nat.Coprime (q₁ - 1) q₁ := by
        rw [Nat.coprime_comm]
        exact (Nat.coprime_sub_self_right (by omega : 1 ≤ q₁)).mpr (Nat.coprime_one_right q₁)
      exact Nat.Coprime.coprime_dvd_left ⟨D, by rw [mul_comm]; exact hu₁_eq.symm⟩ hcop1
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine (Nat.Coprime.pow_left _ ?_)
        have hcop2 : Nat.Coprime q₂ (q₂ - 1) :=
          (Nat.coprime_sub_self_right (by omega : 1 ≤ q₂)).mpr (Nat.coprime_one_right q₂)
        exact Nat.Coprime.coprime_dvd_right ⟨D, by rw [mul_comm]; exact hu₂_eq.symm⟩ hcop2
      · exact ((Nat.coprime_primes hq₂ hq₁).mpr hne12.symm).pow _ _
  have hcop_ab : Nat.Coprime a b := by
    have : Nat.Coprime a (a + b) := habc.symm ▸ hcop_ac
    rwa [Nat.coprime_self_add_right] at this
  have hrad_le : radical (a * b * c) ≤ u₁ * u₂ ^ 2 * q₁ * q₂ * q₁ ^ b₂ := by
    set R0 := u₁ * u₂ * q₁ * q₂ * b
    have hR0_pos : 0 < R0 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu₁_pos hu₂_pos) hq₁.pos) hq₂.pos) hb_pos
    have hdvd_R0 : radical (a * b * c) ∣ R0 := by
      refine radical_dvd_of_prime_dvd_e1o3 hR0_pos fun r hr hd ↦ ?_
      rcases hr.dvd_mul.mp hd with hab | hc
      · rcases hr.dvd_mul.mp hab with ha' | hb'
        · rcases hr.dvd_mul.mp ha' with hu1 | hq2p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu1 _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq2p) _) _
        · exact dvd_mul_of_dvd_right hb' _
      · rcases hr.dvd_mul.mp hc with hu2 | hq1p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu2 _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _) _) _
    have hb_le : b ≤ u₂ * q₁ ^ b₂ := Nat.sub_le _ _
    calc radical (a * b * c) ≤ R0 := Nat.le_of_dvd hR0_pos hdvd_R0
      _ ≤ u₁ * u₂ * q₁ * q₂ * (u₂ * q₁ ^ b₂) := Nat.mul_le_mul_left _ hb_le
      _ = u₁ * u₂ ^ 2 * q₁ * q₂ * q₁ ^ b₂ := by ring
  have habc_N := abc_nat_pow_e1o3 K hABC N ha_pos hb_pos habc hcop_ab hrad_le (by omega)
  have hc_gt : D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁ < c := by
    have hDc : D * c = Mbig + U₁ := by
      have : D * c = T₁ := by dsimp only [c, T₁]; rw [← mul_assoc, hu₂_eq]
      rw [this, hT₁_eq]
    have hMbig : Mbig = D * (D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁) := by
      dsimp only [Mbig]; rw [← hu₁_eq, ← hu₂_eq]; ring
    have hU1_pos : 0 < U₁ := Nat.mul_pos (by omega) (pow_pos hq₁.pos _)
    have : D * (D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁) < D * c := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have h1 : ((D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁ : ℕ) : ℝ) ^ N <
      K (1 / (N : ℝ)) ^ N * ((u₁ * u₂ ^ 2 * q₁ * q₂ * q₁ ^ b₂ : ℕ) : ℝ) ^ (N + 1) := by
    calc ((D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁ : ℕ) : ℝ) ^ N
        < (c : ℝ) ^ N := pow_lt_pow_left₀ (by exact_mod_cast hc_gt) (by positivity) (by omega)
      _ < K (1 / (N : ℝ)) ^ N * ((u₁ * u₂ ^ 2 * q₁ * q₂ * q₁ ^ b₂ : ℕ) : ℝ) ^ (N + 1) := habc_N
  -- Cancel `(u₁ * u₂ * q₁^b₂)^N` and use `D*u₁ < q₁`, `D*u₂ < q₂`, `q₁^b₂ < q₀*q₂^b₁`
  have hq1_b2_lt : q₁ ^ b₂ < q₀ * q₂ ^ b₁ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hq₁.pos hb₂) (hσ₁ ▸ prime_pow_lt_sigma_e1o3 hq₁ (by omega))
  have hDu1_lt : (D : ℝ) * (u₁ : ℝ) < (q₁ : ℝ) := by
    have : D * u₁ < q₁ := by omega
    exact_mod_cast this
  have hDu2_lt : (D : ℝ) * (u₂ : ℝ) < (q₂ : ℝ) := by
    have : D * u₂ < q₂ := by omega
    exact_mod_cast this
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (by positivity))).1
  have hpos_cancel : (0 : ℝ) < ((u₁ : ℝ) * (u₂ : ℝ) * (q₁ : ℝ) ^ b₂) ^ N := by positivity
  have h2 : ((D : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N <
      K (1 / (N : ℝ)) ^ N * ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) *
        (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂) := by
    have hL : ((D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁ : ℕ) : ℝ) ^ N =
        ((u₁ : ℝ) * (u₂ : ℝ) * (q₁ : ℝ) ^ b₂) ^ N * ((D : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := by
      push_cast; ring
    have hR : ((u₁ * u₂ ^ 2 * q₁ * q₂ * q₁ ^ b₂ : ℕ) : ℝ) ^ (N + 1) =
        ((u₁ : ℝ) * (u₂ : ℝ) * (q₁ : ℝ) ^ b₂) ^ N *
        ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂) := by
      push_cast; ring
    rw [hL, hR, ← mul_assoc, mul_comm (K (1 / (N : ℝ)) ^ N), mul_assoc] at h1
    exact lt_of_mul_lt_mul_left h1 hpos_cancel.le
  have hD_pow_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ (2 * N + 3) := one_le_pow₀ hD_ge1
  have h3 : ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N <
      K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ b₂) := by
    have hu_bound : (D : ℝ) ^ (N + 3) * ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2)) < (q₁ : ℝ) * (q₂ : ℝ) ^ (N + 2) := by
      have hrew : (D : ℝ) ^ (N + 3) * ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2)) =
          ((D : ℝ) * (u₁ : ℝ)) * ((D : ℝ) * (u₂ : ℝ)) ^ (N + 2) := by ring
      rw [hrew]
      exact mul_lt_mul'' hDu1_lt (pow_lt_pow_left₀ hDu2_lt (by positivity) (by omega))
        (by positivity) (by positivity)
    have hmulD := mul_lt_mul_of_pos_left h2 (pow_pos (by positivity : (0 : ℝ) < (D : ℝ)) (N + 3))
    have hL3 : ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N ≤
        (D : ℝ) ^ (N + 3) * ((D : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := by
      have : (D : ℝ) ^ (N + 3) * ((D : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N =
          (D : ℝ) ^ (2 * N + 3) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := by ring
      rw [this]; exact le_mul_of_one_le_left (by positivity) hD_pow_ge1
    have hR3 : (D : ℝ) ^ (N + 3) * (K (1 / (N : ℝ)) ^ N *
        ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂)) <
        K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ b₂) := by
      have hrew1 : (D : ℝ) ^ (N + 3) * (K (1 / (N : ℝ)) ^ N *
          ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂)) =
          (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂) *
          ((D : ℝ) ^ (N + 3) * ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2))) := by ring
      have hrew2 : K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ b₂) =
          (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂) *
          ((q₁ : ℝ) * (q₂ : ℝ) ^ (N + 2)) := by ring
      rw [hrew1, hrew2]
      exact mul_lt_mul_of_pos_left hu_bound (by positivity)
    exact lt_trans (lt_of_le_of_lt hL3 hmulD) hR3
  have h4 : ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ (N - 1) <
      ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3)) := by
    have hpow_split : ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ (N - 1) =
        ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := by
      rw [← pow_succ', show (N - 1) + 1 = N by omega]
    have hq1_r : (q₁ : ℝ) ^ b₂ < (q₀ : ℝ) * (q₂ : ℝ) ^ b₁ := by exact_mod_cast hq1_b2_lt
    calc ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ (N - 1)
        = ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := hpow_split
      _ < K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ b₂) := h3
      _ < K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁)) := by
          gcongr
      _ = ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3)) := by ring
  have hres := lt_of_mul_lt_mul_left h4 (by positivity : (0 : ℝ) ≤ (q₀ : ℝ) * (q₂ : ℝ) ^ b₁)
  simpa only [Nat.cast_mul, Nat.cast_pow] using hres

/-- Élimination exacte de Goormaghtigh à 3 premiers distincts (`q₁, q₂, r`, avec gestion exacte
de `G = gcd(T₁', T₂') = D₀ * q₂^{g₂}` même lorsque `q₂ ∣ q₁ - 1` !). -/
private theorem goormaghtigh_three_prime_elim_e1o3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN2 : 2 ≤ N)
    {q₀ q₁ q₂ r e₁ er ar b₁ br : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr : r.Prime)
    (hne1r : q₁ ≠ r) (hne12 : q₁ ≠ q₂) (hne2r : q₂ ≠ r)
    (hσ₁ : σ 1 (q₁ ^ (2 * e₁)) = q₀ * q₂ ^ b₁)
    (hσr : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ ar * q₂ ^ br) :
    let mb := min b₁ br
    let b1p := b₁ - mb
    let brp := br - mb
    ((q₀ : ℝ) ^ (N + 1) <
        2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
          (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ (N + 1)) ∧
      (q₁ ^ ar * q₂ ^ br < q₀ →
        (q₀ : ℝ) ^ (N - 1) <
          K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (N + 1))) ∨
    (r - 1 < (q₁ - 1) * q₂ ^ b1p ∧
      (q₀ : ℝ) ^ N <
        K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) *
          (q₂ : ℝ) ^ (b1p + (N + 1))) := by
  intro mb b1p brp
  have hq₁2 : 2 ≤ q₁ := hq₁.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hmb1 : mb ≤ b₁ := Nat.min_le_left b₁ br
  have hmbr : mb ≤ br := Nat.min_le_right b₁ br
  have hb1_add : mb + b1p = b₁ := Nat.add_sub_of_le hmb1
  have hbr_add : mb + brp = br := Nat.add_sub_of_le hmbr
  have hb1_brp : b₁ + brp = br + b1p := by omega
  have hg₁ : 1 + (q₁ - 1) * (q₀ * q₂ ^ b₁) = q₁ ^ (2 * e₁ + 1) := by
    rw [← hσ₁]; exact one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e₁)
  have hgr : 1 + (r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br) = r ^ (2 * er + 1) := by
    rw [← hσr]; exact one_add_pred_mul_sigma_one_prime_pow hr (2 * er)
  set T₁ := (r - 1) * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ brp
  set T₂ := (q₁ - 1) * q₂ ^ b1p * r ^ (2 * er + 1)
  set U₁ := (r - 1) * q₁ ^ ar * q₂ ^ brp
  set U₂ := (q₁ - 1) * q₂ ^ b1p
  set Mbig := (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp)
  have hT₁_eq : T₁ = Mbig + U₁ := by
    have h1 : q₁ ^ (2 * e₁ + 1 + ar) = q₁ ^ ar * q₁ ^ (2 * e₁ + 1) := by rw [pow_add, mul_comm]
    have h2 : q₂ ^ (b₁ + brp) = q₂ ^ b₁ * q₂ ^ brp := pow_add _ _ _
    dsimp only [T₁, Mbig, U₁]; rw [h1, ← hg₁, h2]; ring
  have hT₂_eq : T₂ = Mbig + U₂ := by
    have h2 : q₂ ^ (b₁ + brp) = q₂ ^ br * q₂ ^ b1p := by rw [hb1_brp, pow_add]
    dsimp only [T₂, Mbig, U₂]; rw [← hgr, h2]; ring
  have hT₁_ne_T₂ : T₁ ≠ T₂ := by
    intro heq
    have hr_T2 : r ∣ T₂ := dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _
    have hr_T1 : r ∣ T₁ := heq.symm ▸ hr_T2
    rcases hr.dvd_mul.mp hr_T1 with h1 | hq2p
    · rcases hr.dvd_mul.mp h1 with hrsub | hq1p
      · have : r ∣ 1 := by
          have hsum : (r - 1) + 1 = r := by omega
          exact (Nat.dvd_add_right hrsub).mp (hsum.symm ▸ dvd_rfl)
        exact hr.not_dvd_one this
      · exact hne1r ((Nat.prime_dvd_prime_iff_eq hr hq₁).mp (hr.dvd_of_dvd_pow hq1p)).symm
    · exact hne2r ((Nat.prime_dvd_prime_iff_eq hr hq₂).mp (hr.dvd_of_dvd_pow hq2p)).symm
  have hU₁_ne_U₂ : U₁ ≠ U₂ := fun h ↦ hT₁_ne_T₂ (by rw [hT₁_eq, hT₂_eq, h])
  -- Factor `r - 1 = q₂^vr * mr` and `q₁ - 1 = q₂^v1 * m1` with `q₂ ∤ mr, q₂ ∤ m1`
  set vr := (r - 1).factorization q₂
  set v1 := (q₁ - 1).factorization q₂
  have hq2_vr : q₂ ^ vr ∣ r - 1 := Nat.ordProj_dvd (r - 1) q₂
  have hq2_v1 : q₂ ^ v1 ∣ q₁ - 1 := Nat.ordProj_dvd (q₁ - 1) q₂
  set mr := (r - 1) / q₂ ^ vr
  set m1 := (q₁ - 1) / q₂ ^ v1
  have hmr_eq : q₂ ^ vr * mr = r - 1 := Nat.mul_div_cancel' hq2_vr
  have hm1_eq : q₂ ^ v1 * m1 = q₁ - 1 := Nat.mul_div_cancel' hq2_v1
  have hmr_pos : 0 < mr := by have := pow_pos hq₂.pos vr; nlinarith
  have hm1_pos : 0 < m1 := by have := pow_pos hq₂.pos v1; nlinarith
  have hq2_nd_mr : ¬ q₂ ∣ mr := by
    intro hd
    have hpow : q₂ ^ (vr + 1) ∣ r - 1 := by
      rw [pow_succ, ← hmr_eq]; exact mul_dvd_mul_left _ hd
    have hle := (hq₂.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mp hpow
    omega
  have hq2_nd_m1 : ¬ q₂ ∣ m1 := by
    intro hd
    have hpow : q₂ ^ (v1 + 1) ∣ q₁ - 1 := by
      rw [pow_succ, ← hm1_eq]; exact mul_dvd_mul_left _ hd
    have hle := (hq₂.pow_dvd_iff_le_factorization (by omega : q₁ - 1 ≠ 0)).mp hpow
    omega
  set D0 := Nat.gcd mr m1
  have hD0_pos : 0 < D0 := Nat.gcd_pos_of_pos_left _ hmr_pos
  have hD0_mr : D0 ∣ mr := Nat.gcd_dvd_left _ _
  have hD0_m1 : D0 ∣ m1 := Nat.gcd_dvd_right _ _
  set wr := mr / D0
  set w1 := m1 / D0
  have hwr_eq : D0 * wr = mr := Nat.mul_div_cancel' hD0_mr
  have hw1_eq : D0 * w1 = m1 := Nat.mul_div_cancel' hD0_m1
  have hwr_pos : 0 < wr := by nlinarith
  have hw1_pos : 0 < w1 := by nlinarith
  have hcop_w : Nat.Coprime wr w1 := by
    have h := Nat.gcd_div hD0_mr hD0_m1
    rw [show Nat.gcd mr m1 = D0 from rfl, Nat.div_self hD0_pos] at h
    exact h
  have hcop_q2_wr : Nat.Coprime q₂ wr :=
    hq₂.coprime_iff_not_dvd.mpr fun hd ↦ hq2_nd_mr (hwr_eq ▸ dvd_mul_of_dvd_right hd D0)
  have hcop_q2_w1 : Nat.Coprime q₂ w1 :=
    hq₂.coprime_iff_not_dvd.mpr fun hd ↦ hq2_nd_m1 (hw1_eq ▸ dvd_mul_of_dvd_right hd D0)
  have hr_sub_eq : r - 1 = D0 * q₂ ^ vr * wr := by rw [← hmr_eq, ← hwr_eq]; ring
  have hq1_sub_eq : q₁ - 1 = D0 * q₂ ^ v1 * w1 := by rw [← hm1_eq, ← hw1_eq]; ring
  set g2 := min (vr + brp) (v1 + b1p)
  set G := D0 * q₂ ^ g2
  have hG_pos : 0 < G := Nat.mul_pos hD0_pos (pow_pos hq₂.pos g2)
  have hg2_r : g2 ≤ vr + brp := Nat.min_le_left _ _
  have hg2_1 : g2 ≤ v1 + b1p := Nat.min_le_right _ _
  set dr := vr + brp - g2
  set d1 := v1 + b1p - g2
  have hdr_add : g2 + dr = vr + brp := Nat.add_sub_of_le hg2_r
  have hd1_add : g2 + d1 = v1 + b1p := Nat.add_sub_of_le hg2_1
  set t1 := wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr
  set t2 := w1 * q₂ ^ d1 * r ^ (2 * er + 1)
  have hGt1 : G * t1 = T₁ := by
    dsimp only [G, t1, T₁]
    rw [hr_sub_eq]
    have hpow : q₂ ^ g2 * q₂ ^ dr = q₂ ^ vr * q₂ ^ brp := by rw [← pow_add, hdr_add, pow_add]
    calc (D0 * q₂ ^ g2) * (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr)
        = D0 * (q₂ ^ g2 * q₂ ^ dr) * wr * q₁ ^ (2 * e₁ + 1 + ar) := by ring
      _ = D0 * (q₂ ^ vr * q₂ ^ brp) * wr * q₁ ^ (2 * e₁ + 1 + ar) := by rw [hpow]
      _ = D0 * q₂ ^ vr * wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ brp := by ring
  have hGt2 : G * t2 = T₂ := by
    dsimp only [G, t2, T₂]
    rw [hq1_sub_eq]
    have hpow : q₂ ^ g2 * q₂ ^ d1 = q₂ ^ v1 * q₂ ^ b1p := by rw [← pow_add, hd1_add, pow_add]
    calc (D0 * q₂ ^ g2) * (w1 * q₂ ^ d1 * r ^ (2 * er + 1))
        = D0 * (q₂ ^ g2 * q₂ ^ d1) * w1 * r ^ (2 * er + 1) := by ring
      _ = D0 * (q₂ ^ v1 * q₂ ^ b1p) * w1 * r ^ (2 * er + 1) := by rw [hpow]
      _ = D0 * q₂ ^ v1 * w1 * q₂ ^ b1p * r ^ (2 * er + 1) := by ring
  have hcop_t1_t2 : Nat.Coprime t1 t2 := by
    have hcop_wr_r : Nat.Coprime wr r := by
      have h1 : Nat.Coprime (r - 1) r := by
        rw [Nat.coprime_comm]
        exact (Nat.coprime_sub_self_right (by omega : 1 ≤ r)).mpr (Nat.coprime_one_right r)
      exact Nat.Coprime.coprime_dvd_left ⟨D0 * q₂ ^ vr, by rw [hr_sub_eq]; ring⟩ h1
    have hcop_q1_w1 : Nat.Coprime q₁ w1 := by
      have h1 : Nat.Coprime q₁ (q₁ - 1) :=
        (Nat.coprime_sub_self_right (by omega : 1 ≤ q₁)).mpr (Nat.coprime_one_right q₁)
      exact Nat.Coprime.coprime_dvd_right ⟨D0 * q₂ ^ v1, by rw [hq1_sub_eq]; ring⟩ h1
    have hcop_dr_d1 : Nat.Coprime (q₂ ^ dr) (q₂ ^ d1) := by
      rcases (by omega : dr = 0 ∨ d1 = 0) with h | h
      · rw [h, pow_zero]; exact Nat.coprime_one_left _
      · rw [h, pow_zero]; exact Nat.coprime_one_right _
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
    · refine Nat.Coprime.mul_right (Nat.Coprime.mul_right hcop_w ?_) (hcop_wr_r.pow_right _)
      exact (hcop_q2_wr.symm).pow_right _
    · refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop_q1_w1.pow_left _) ?_) ?_
      · exact ((Nat.coprime_primes hq₁ hq₂).mpr hne12).pow _ _
      · exact ((Nat.coprime_primes hq₁ hr).mpr hne1r).pow _ _
    · refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop_q2_w1.pow_left _) hcop_dr_d1) ?_
      exact ((Nat.coprime_primes hq₂ hr).mpr hne2r).pow _ _
  -- Radical of `t1 * t2` bounded by `wr * w1 * q₁ * r * q₂ ^ δ` where `δ = 0` iff `dr = 0 ∧ d1 = 0`
  set δ : ℕ := if vr + brp = v1 + b1p then 0 else 1
  have hrad_t12_dvd : ∀ p : ℕ, p.Prime → p ∣ t1 * t2 → p ∣ wr * w1 * q₁ * r * q₂ ^ δ := by
    intro p hp hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · rcases hp.dvd_mul.mp h1 with h1a | h1b
      · rcases hp.dvd_mul.mp h1a with hwr_d | hq1_d
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hwr_d _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1_d) _) _) _
      · have hdr_pos : 0 < dr := by
          by_contra hz
          have : dr = 0 := by omega
          rw [this, pow_zero] at h1b; exact hp.not_dvd_one h1b
        have hδ1 : δ = 1 := by
          dsimp only [δ]; rw [if_neg (by omega)]
        rw [hδ1, pow_one]
        exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h1b) _
    · rcases hp.dvd_mul.mp h2 with h2a | hr_d
      · rcases hp.dvd_mul.mp h2a with hw1_d | hd1_d
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw1_d _) _) _) _
        · have hd1_pos : 0 < d1 := by
            by_contra hz
            have : d1 = 0 := by omega
            rw [this, pow_zero] at hd1_d; exact hp.not_dvd_one hd1_d
          have hδ1 : δ = 1 := by
            dsimp only [δ]; rw [if_neg (by omega)]
          rw [hδ1, pow_one]
          exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hd1_d) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hr_d) _) _
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (by positivity))).1
  have hD0_ge1 : (1 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0_pos
  have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  have hwr_lt : (D0 : ℝ) * (q₂ : ℝ) ^ vr * (wr : ℝ) < (r : ℝ) := by
    have : D0 * q₂ ^ vr * wr < r := by rw [← hr_sub_eq]; omega
    exact_mod_cast this
  have hw1_lt : (D0 : ℝ) * (q₂ : ℝ) ^ v1 * (w1 : ℝ) < (q₁ : ℝ) := by
    have : D0 * q₂ ^ v1 * w1 < q₁ := by rw [← hq1_sub_eq]; omega
    exact_mod_cast this
  -- Split into Case E-A (`U₂ < U₁`) vs Case E-B (`U₁ < U₂`)
  rcases lt_or_gt_of_ne hU₁_ne_U₂ with hU1_lt | hU2_lt
  · -- Case E-B: `U₁ < U₂` ⇒ `r - 1 < (q₁ - 1) * q₂ ^ b1p` and `t1 < t2`
    right
    have hr_sub_lt : r - 1 < (q₁ - 1) * q₂ ^ b1p := by
      have h1 : r - 1 ≤ U₁ := by
        dsimp only [U₁]
        exact Nat.le_mul_of_pos_right _ (pow_pos hq₂.pos _) |>.trans'
          (Nat.le_mul_of_pos_right _ (pow_pos hq₁.pos _))
      exact lt_of_le_of_lt h1 hU1_lt
    have ht1_lt_t2 : t1 < t2 := by
      have : G * t1 < G * t2 := by rw [hGt1, hGt2, hT₁_eq, hT₂_eq]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := t2 - t1
    have ht1_pos : 0 < t1 := Nat.mul_pos (Nat.mul_pos hwr_pos (pow_pos hq₁.pos _)) (pow_pos hq₂.pos _)
    have hb_pos : 0 < b := by omega
    have habc : t1 + b = t2 := Nat.add_sub_of_le ht1_lt_t2.le
    have hcop_t1b : Nat.Coprime t1 b := by
      have : Nat.Coprime t1 (t1 + b) := habc.symm ▸ hcop_t1_t2
      rwa [Nat.coprime_self_add_right] at this
    have hb_lt_u2 : b < w1 * q₂ ^ d1 := by
      have hGb : G * b = U₂ - U₁ := by
        rw [Nat.mul_sub_left_distrib, hGt2, hGt1, hT₁_eq, hT₂_eq]; omega
      have hGU2 : G * (w1 * q₂ ^ d1) = U₂ := by
        dsimp only [G, U₂]; rw [hq1_sub_eq]
        have hpow : q₂ ^ g2 * q₂ ^ d1 = q₂ ^ v1 * q₂ ^ b1p := by rw [← pow_add, hd1_add, pow_add]
        calc (D0 * q₂ ^ g2) * (w1 * q₂ ^ d1) = D0 * (q₂ ^ g2 * q₂ ^ d1) * w1 := by ring
          _ = D0 * (q₂ ^ v1 * q₂ ^ b1p) * w1 := by rw [hpow]
          _ = D0 * q₂ ^ v1 * w1 * q₂ ^ b1p := by ring
      have hU1_pos : 0 < U₁ := Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hq₁.pos _)) (pow_pos hq₂.pos _)
      have : G * b < G * (w1 * q₂ ^ d1) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hrad_le : radical (t1 * b * t2) ≤ wr * w1 ^ 2 * q₁ * r * q₂ ^ (d1 + δ) := by
      set R0 := wr * w1 * q₁ * r * q₂ ^ δ * b
      have hR0_pos : 0 < R0 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwr_pos hw1_pos) hq₁.pos) hr.pos)
          (pow_pos hq₂.pos _)) hb_pos
      have hdvd_R0 : radical (t1 * b * t2) ∣ R0 := by
        refine radical_dvd_of_prime_dvd_e1o3 hR0_pos fun p hp hd ↦ ?_
        have hrew : t1 * b * t2 = (t1 * t2) * b := by ring
        rw [hrew] at hd
        rcases hp.dvd_mul.mp hd with h12 | hb'
        · exact dvd_mul_of_dvd_left (hrad_t12_dvd p hp h12) _
        · exact dvd_mul_of_dvd_right hb' _
      calc radical (t1 * b * t2) ≤ R0 := Nat.le_of_dvd hR0_pos hdvd_R0
        _ ≤ wr * w1 * q₁ * r * q₂ ^ δ * (w1 * q₂ ^ d1) := Nat.mul_le_mul_left _ hb_lt_u2.le
        _ = wr * w1 ^ 2 * q₁ * r * q₂ ^ (d1 + δ) := by rw [pow_add]; ring
    have habc_N := abc_nat_pow_e1o3 K hABC N ht1_pos hb_pos habc hcop_t1b hrad_le (by omega)
    -- Lower bound on `t2`: `G * t2 = Mbig + U₂ > Mbig`, and `Mbig = G * (D0 * wr * w1 * q₀ * q₁^ar * q₂^(vr + br + d1))`
    have ht2_gt : D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1) < t2 := by
      have hM : Mbig = G * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1)) := by
        dsimp only [Mbig, G]; rw [hr_sub_eq, hq1_sub_eq]
        have hpow : q₂ ^ g2 * q₂ ^ (vr + br + d1) = q₂ ^ vr * q₂ ^ v1 * q₂ ^ (b₁ + brp) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
        calc D0 * q₂ ^ vr * wr * (D0 * q₂ ^ v1 * w1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp)
            = D0 * D0 * wr * w1 * q₀ * q₁ ^ ar * (q₂ ^ vr * q₂ ^ v1 * q₂ ^ (b₁ + brp)) := by ring
          _ = D0 * D0 * wr * w1 * q₀ * q₁ ^ ar * (q₂ ^ g2 * q₂ ^ (vr + br + d1)) := by rw [← hpow]
          _ = D0 * q₂ ^ g2 * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1)) := by ring
      have hU2_pos : 0 < U₂ := Nat.mul_pos (by omega) (pow_pos hq₂.pos _)
      have : G * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1)) < G * t2 := by
        rw [← hM, hGt2, hT₂_eq]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have h1 : ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1) : ℕ) : ℝ) ^ N <
        K (1 / (N : ℝ)) ^ N * ((wr * w1 ^ 2 * q₁ * r * q₂ ^ (d1 + δ) : ℕ) : ℝ) ^ (N + 1) := by
      calc ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1) : ℕ) : ℝ) ^ N
          < (t2 : ℝ) ^ N := pow_lt_pow_left₀ (by exact_mod_cast ht2_gt) (by positivity) (by omega)
        _ < K (1 / (N : ℝ)) ^ N * ((wr * w1 ^ 2 * q₁ * r * q₂ ^ (d1 + δ) : ℕ) : ℝ) ^ (N + 1) := habc_N
    -- Cancel `(wr * w1 * q₂^d1)^N`
    have hpos_c : (0 : ℝ) < ((wr : ℝ) * (w1 : ℝ) * (q₂ : ℝ) ^ d1) ^ N := by positivity
    have h2 : ((D0 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (vr + br)) ^ N <
        K (1 / (N : ℝ)) ^ N * ((wr : ℝ) * (w1 : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
          (q₂ : ℝ) ^ (d1 + (N + 1) * δ)) := by
      have hL : ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1) : ℕ) : ℝ) ^ N =
          ((wr : ℝ) * (w1 : ℝ) * (q₂ : ℝ) ^ d1) ^ N *
          ((D0 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (vr + br)) ^ N := by
        push_cast; rw [pow_add]; ring
      have hR : ((wr * w1 ^ 2 * q₁ * r * q₂ ^ (d1 + δ) : ℕ) : ℝ) ^ (N + 1) =
          ((wr : ℝ) * (w1 : ℝ) * (q₂ : ℝ) ^ d1) ^ N *
          ((wr : ℝ) * (w1 : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
            (q₂ : ℝ) ^ (d1 + (N + 1) * δ)) := by
        push_cast
        have hq2p : ((q₂ : ℝ) ^ (d1 + δ)) ^ (N + 1) = ((q₂ : ℝ) ^ d1) ^ N * (q₂ : ℝ) ^ (d1 + (N + 1) * δ) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hq2p]; ring
      rw [hL, hR, ← mul_assoc, mul_comm (K (1 / (N : ℝ)) ^ N), mul_assoc] at h1
      exact lt_of_mul_lt_mul_left h1 hpos_c.le
    -- Multiply by `D0^(N+3) * q₂^(vr + (N+2)*v1)` to replace `wr, w1` by `r, q₁`
    have hfac_pos : (0 : ℝ) < (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1) := by positivity
    have hmul := mul_lt_mul_of_pos_left h2 hfac_pos
    have hL_ge : (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * v1) ≤
        (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1) *
          ((D0 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (vr + br)) ^ N := by
      have hrew : (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1) *
          ((D0 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (vr + br)) ^ N =
          ((D0 : ℝ) ^ (2 * N + 3) * ((q₁ : ℝ) ^ ar) ^ N * (q₂ : ℝ) ^ (vr + N * (vr + br))) *
          ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * v1)) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
        have hq2e : (q₂ : ℝ) ^ (vr + (N + 2) * v1) * (q₂ : ℝ) ^ ((vr + br) * N) =
            (q₂ : ℝ) ^ (vr + N * (vr + br)) * (q₂ : ℝ) ^ ((N + 2) * v1) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        calc (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1) *
              ((D0 : ℝ) ^ N * (q₀ : ℝ) ^ N * ((q₁ : ℝ) ^ ar) ^ N * (q₂ : ℝ) ^ ((vr + br) * N))
            = (D0 : ℝ) ^ (N + 3) * (D0 : ℝ) ^ N * ((q₁ : ℝ) ^ ar) ^ N *
              ((q₂ : ℝ) ^ (vr + (N + 2) * v1) * (q₂ : ℝ) ^ ((vr + br) * N)) * (q₀ : ℝ) ^ N := by ring
          _ = (D0 : ℝ) ^ (2 * N + 3) * ((q₁ : ℝ) ^ ar) ^ N *
              ((q₂ : ℝ) ^ (vr + N * (vr + br)) * (q₂ : ℝ) ^ ((N + 2) * v1)) * (q₀ : ℝ) ^ N := by
              rw [hq2e, ← pow_add, show N + 3 + N = 2 * N + 3 by omega]
          _ = ((D0 : ℝ) ^ (2 * N + 3) * ((q₁ : ℝ) ^ ar) ^ N * (q₂ : ℝ) ^ (vr + N * (vr + br))) *
              ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * v1)) := by ring
      rw [hrew]
      have hge1 : (1 : ℝ) ≤ (D0 : ℝ) ^ (2 * N + 3) * ((q₁ : ℝ) ^ ar) ^ N * (q₂ : ℝ) ^ (vr + N * (vr + br)) := by
        have h1 : (1 : ℝ) ≤ (D0 : ℝ) ^ (2 * N + 3) := one_le_pow₀ hD0_ge1
        have h2 : (1 : ℝ) ≤ ((q₁ : ℝ) ^ ar) ^ N := one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hq₁.pos))
        have h3 : (1 : ℝ) ≤ (q₂ : ℝ) ^ (vr + N * (vr + br)) := one_le_pow₀ hq2_ge1
        nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
      exact le_mul_of_one_le_left (by positivity) hge1
    have hR_lt : (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1) *
        (K (1 / (N : ℝ)) ^ N * ((wr : ℝ) * (w1 : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
          (q₂ : ℝ) ^ (d1 + (N + 1) * δ))) <
        K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ) := by
      have hprod_lt : ((D0 : ℝ) * (q₂ : ℝ) ^ vr * (wr : ℝ)) * ((D0 : ℝ) * (q₂ : ℝ) ^ v1 * (w1 : ℝ)) ^ (N + 2) <
          (r : ℝ) * (q₁ : ℝ) ^ (N + 2) :=
        mul_lt_mul'' hwr_lt (pow_lt_pow_left₀ hw1_lt (by positivity) (by omega))
          (by positivity) (by positivity)
      have hrewL : (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1) *
          (K (1 / (N : ℝ)) ^ N * ((wr : ℝ) * (w1 : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
            (q₂ : ℝ) ^ (d1 + (N + 1) * δ))) =
          (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ)) *
          (((D0 : ℝ) * (q₂ : ℝ) ^ vr * (wr : ℝ)) * ((D0 : ℝ) * (q₂ : ℝ) ^ v1 * (w1 : ℝ)) ^ (N + 2)) := by
        rw [mul_pow, mul_pow, ← pow_mul, pow_add, show v1 * (N + 2) = (N + 2) * v1 by ring]
        ring
      have hrewR : K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ) =
          (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ)) *
          ((r : ℝ) * (q₁ : ℝ) ^ (N + 2)) := by ring
      rw [hrewL, hrewR]
      exact mul_lt_mul_of_pos_left hprod_lt (by positivity)
    have hlt_comb := lt_trans (lt_of_le_of_lt hL_ge hmul) hR_lt
    -- Cancel `q₂ ^ ((N+2)*v1)` using `d1 ≤ v1 + b1p` and `δ ≤ 1`
    have hq2_exp : d1 + (N + 1) * δ ≤ (N + 2) * v1 + (b1p + (N + 1)) := by
      have hδle : δ ≤ 1 := by dsimp only [δ]; split_ifs <;> omega
      have hd1le : d1 ≤ v1 + b1p := by omega
      nlinarith
    have hR_final : K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ) ≤
        (q₂ : ℝ) ^ ((N + 2) * v1) * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) *
          (q₂ : ℝ) ^ (b1p + (N + 1))) := by
      have hle := pow_le_pow_right₀ hq2_ge1 hq2_exp
      rw [pow_add] at hle
      calc K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ)
          ≤ K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) *
              ((q₂ : ℝ) ^ ((N + 2) * v1) * (q₂ : ℝ) ^ (b1p + (N + 1))) := by gcongr
        _ = (q₂ : ℝ) ^ ((N + 2) * v1) * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) *
              (q₂ : ℝ) ^ (b1p + (N + 1))) := by ring
    have hlt2 := lt_of_lt_of_le hlt_comb hR_final
    rw [mul_comm ((q₀ : ℝ) ^ N)] at hlt2
    exact ⟨hr_sub_lt, lt_of_mul_lt_mul_left hlt2 (by positivity)⟩
  · -- Case E-A: `U₂ < U₁` ⇒ `t2 < t1`
    left
    have ht2_lt_t1 : t2 < t1 := by
      have : G * t2 < G * t1 := by rw [hGt1, hGt2, hT₁_eq, hT₂_eq]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := t1 - t2
    have ht2_pos : 0 < t2 := Nat.mul_pos (Nat.mul_pos hw1_pos (pow_pos hq₂.pos _)) (pow_pos hr.pos _)
    have hb_pos : 0 < b := by omega
    have habc : t2 + b = t1 := Nat.add_sub_of_le ht2_lt_t1.le
    have hcop_t2b : Nat.Coprime t2 b := by
      have : Nat.Coprime t2 (t2 + b) := habc.symm ▸ hcop_t1_t2.symm
      rwa [Nat.coprime_self_add_right] at this
    have hb_lt_u1 : b < wr * q₁ ^ ar * q₂ ^ dr := by
      have hGb : G * b = U₁ - U₂ := by
        rw [Nat.mul_sub_left_distrib, hGt1, hGt2, hT₁_eq, hT₂_eq]; omega
      have hGU1 : G * (wr * q₁ ^ ar * q₂ ^ dr) = U₁ := by
        dsimp only [G, U₁]; rw [hr_sub_eq]
        have hpow : q₂ ^ g2 * q₂ ^ dr = q₂ ^ vr * q₂ ^ brp := by rw [← pow_add, hdr_add, pow_add]
        calc (D0 * q₂ ^ g2) * (wr * q₁ ^ ar * q₂ ^ dr) = D0 * (q₂ ^ g2 * q₂ ^ dr) * wr * q₁ ^ ar := by ring
          _ = D0 * (q₂ ^ vr * q₂ ^ brp) * wr * q₁ ^ ar := by rw [hpow]
          _ = D0 * q₂ ^ vr * wr * q₁ ^ ar * q₂ ^ brp := by ring
      have hU2_pos : 0 < U₂ := Nat.mul_pos (by omega) (pow_pos hq₂.pos _)
      have : G * b < G * (wr * q₁ ^ ar * q₂ ^ dr) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hrad_le : radical (t2 * b * t1) ≤ wr ^ 2 * w1 * q₁ * r * q₁ ^ ar * q₂ ^ (dr + δ) := by
      set R0 := wr * w1 * q₁ * r * q₂ ^ δ * b
      have hR0_pos : 0 < R0 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwr_pos hw1_pos) hq₁.pos) hr.pos)
          (pow_pos hq₂.pos _)) hb_pos
      have hdvd_R0 : radical (t2 * b * t1) ∣ R0 := by
        refine radical_dvd_of_prime_dvd_e1o3 hR0_pos fun p hp hd ↦ ?_
        have hrew : t2 * b * t1 = (t1 * t2) * b := by ring
        rw [hrew] at hd
        rcases hp.dvd_mul.mp hd with h12 | hb'
        · exact dvd_mul_of_dvd_left (hrad_t12_dvd p hp h12) _
        · exact dvd_mul_of_dvd_right hb' _
      calc radical (t2 * b * t1) ≤ R0 := Nat.le_of_dvd hR0_pos hdvd_R0
        _ ≤ wr * w1 * q₁ * r * q₂ ^ δ * (wr * q₁ ^ ar * q₂ ^ dr) := Nat.mul_le_mul_left _ hb_lt_u1.le
        _ = wr ^ 2 * w1 * q₁ * r * q₁ ^ ar * q₂ ^ (dr + δ) := by rw [pow_add]; ring
    have habc_N := abc_nat_pow_e1o3 K hABC N ht2_pos hb_pos habc hcop_t2b hrad_le (by omega)
    -- Lower bound on `t1`: `Mbig = G * (D0 * wr * w1 * q₀ * q₁^ar * q₂^(v1 + b1 + dr))`
    have ht1_gt : D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr) < t1 := by
      have hM : Mbig = G * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr)) := by
        dsimp only [Mbig, G]; rw [hr_sub_eq, hq1_sub_eq]
        have hpow : q₂ ^ g2 * q₂ ^ (v1 + b₁ + dr) = q₂ ^ vr * q₂ ^ v1 * q₂ ^ (b₁ + brp) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
        calc D0 * q₂ ^ vr * wr * (D0 * q₂ ^ v1 * w1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp)
            = D0 * D0 * wr * w1 * q₀ * q₁ ^ ar * (q₂ ^ vr * q₂ ^ v1 * q₂ ^ (b₁ + brp)) := by ring
          _ = D0 * D0 * wr * w1 * q₀ * q₁ ^ ar * (q₂ ^ g2 * q₂ ^ (v1 + b₁ + dr)) := by rw [← hpow]
          _ = D0 * q₂ ^ g2 * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr)) := by ring
      have hU1_pos : 0 < U₁ := Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hq₁.pos _)) (pow_pos hq₂.pos _)
      have : G * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr)) < G * t1 := by
        rw [← hM, hGt1, hT₁_eq]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have h1 : ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr) : ℕ) : ℝ) ^ N <
        K (1 / (N : ℝ)) ^ N * ((wr ^ 2 * w1 * q₁ * r * q₁ ^ ar * q₂ ^ (dr + δ) : ℕ) : ℝ) ^ (N + 1) := by
      calc ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr) : ℕ) : ℝ) ^ N
          < (t1 : ℝ) ^ N := pow_lt_pow_left₀ (by exact_mod_cast ht1_gt) (by positivity) (by omega)
        _ < K (1 / (N : ℝ)) ^ N * ((wr ^ 2 * w1 * q₁ * r * q₁ ^ ar * q₂ ^ (dr + δ) : ℕ) : ℝ) ^ (N + 1) := habc_N
    -- Cancel `(wr * w1 * q₁^ar * q₂^dr)^N`
    have hpos_c : (0 : ℝ) < ((wr : ℝ) * (w1 : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) ^ N := by positivity
    have h2 : ((D0 : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ (v1 + b₁)) ^ N <
        K (1 / (N : ℝ)) ^ N * ((wr : ℝ) ^ (N + 2) * (w1 : ℝ) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
          (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (dr + (N + 1) * δ)) := by
      have hL : ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr) : ℕ) : ℝ) ^ N =
          ((wr : ℝ) * (w1 : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) ^ N *
          ((D0 : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ (v1 + b₁)) ^ N := by
        push_cast; rw [pow_add]; ring
      have hR : ((wr ^ 2 * w1 * q₁ * r * q₁ ^ ar * q₂ ^ (dr + δ) : ℕ) : ℝ) ^ (N + 1) =
          ((wr : ℝ) * (w1 : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) ^ N *
          ((wr : ℝ) ^ (N + 2) * (w1 : ℝ) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
            (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (dr + (N + 1) * δ)) := by
        push_cast
        have hq2p : ((q₂ : ℝ) ^ (dr + δ)) ^ (N + 1) = ((q₂ : ℝ) ^ dr) ^ N * (q₂ : ℝ) ^ (dr + (N + 1) * δ) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hq2p]; ring
      rw [hL, hR, ← mul_assoc, mul_comm (K (1 / (N : ℝ)) ^ N), mul_assoc] at h1
      exact lt_of_mul_lt_mul_left h1 hpos_c.le
    -- Multiply by `D0^(N+3) * q₂^((N+2)*vr + v1)` to turn `wr^(N+2) * w1` into `r^(N+2) * q₁`!
    have hfac_pos : (0 : ℝ) < (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1) := by positivity
    have hmul := mul_lt_mul_of_pos_left h2 hfac_pos
    have hcore : (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2) <
        K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
          ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ) := by
      -- Notice `((N+2)*vr + v1) + N*(v1 + b₁) = ((N+1)*(vr + v1) + N*b₁ + g2) + (vr - g2)`, wait:
      -- Better: `dr + g2 = vr + brp`, so multiply `dr` by `q₂^g2` on BOTH sides!
      have hL_ge : (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁) ≤
          (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1) *
            ((D0 : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ (v1 + b₁)) ^ N := by
        have hrew : (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1) *
            ((D0 : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ (v1 + b₁)) ^ N =
            (D0 : ℝ) ^ (2 * N + 3) * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁)) := by
          rw [mul_pow, mul_pow, ← pow_mul]
          have hq2e : (q₂ : ℝ) ^ ((N + 2) * vr + v1) * (q₂ : ℝ) ^ ((v1 + b₁) * N) =
              (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁) := by
            rw [← pow_add]; congr 1; ring
          calc (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1) *
                ((D0 : ℝ) ^ N * (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((v1 + b₁) * N))
              = (D0 : ℝ) ^ (N + 3) * (D0 : ℝ) ^ N * (q₀ : ℝ) ^ N *
                ((q₂ : ℝ) ^ ((N + 2) * vr + v1) * (q₂ : ℝ) ^ ((v1 + b₁) * N)) := by ring
            _ = (D0 : ℝ) ^ (2 * N + 3) * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁)) := by
                rw [hq2e, ← pow_add, show N + 3 + N = 2 * N + 3 by omega]; ring
        rw [hrew]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD0_ge1)
      have hR_lt : (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1) *
          (K (1 / (N : ℝ)) ^ N * ((wr : ℝ) ^ (N + 2) * (w1 : ℝ) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
            (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (dr + (N + 1) * δ))) <
          K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
            ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) * (q₂ : ℝ) ^ ((N + 1) * δ) := by
        have hprod_lt : ((D0 : ℝ) * (q₂ : ℝ) ^ vr * (wr : ℝ)) ^ (N + 2) * ((D0 : ℝ) * (q₂ : ℝ) ^ v1 * (w1 : ℝ)) <
            (r : ℝ) ^ (N + 2) * (q₁ : ℝ) :=
          mul_lt_mul'' (pow_lt_pow_left₀ hwr_lt (by positivity) (by omega)) hw1_lt
            (by positivity) (by positivity)
        have hrewL : (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1) *
            (K (1 / (N : ℝ)) ^ N * ((wr : ℝ) ^ (N + 2) * (w1 : ℝ) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
              (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (dr + (N + 1) * δ))) =
            (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ ar *
              (q₂ : ℝ) ^ (dr + (N + 1) * δ)) *
            (((D0 : ℝ) * (q₂ : ℝ) ^ vr * (wr : ℝ)) ^ (N + 2) * ((D0 : ℝ) * (q₂ : ℝ) ^ v1 * (w1 : ℝ))) := by
          rw [mul_pow, mul_pow, ← pow_mul, pow_add, show vr * (N + 2) = (N + 2) * vr by ring]; ring
        have hrewR : K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
            ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) * (q₂ : ℝ) ^ ((N + 1) * δ) =
            (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ ar *
              (q₂ : ℝ) ^ (dr + (N + 1) * δ)) *
            ((r : ℝ) ^ (N + 2) * (q₁ : ℝ)) := by rw [pow_add]; ring
        rw [hrewL, hrewR]
        exact mul_lt_mul_of_pos_left hprod_lt (by positivity)
      have hcomb := lt_trans (lt_of_le_of_lt hL_ge hmul) hR_lt
      -- Multiply both sides by `q₂ ^ g2` and cancel `q₂ ^ vr`! (`g2 + dr = vr + brp`)
      have hmulg := mul_lt_mul_of_pos_left hcomb (pow_pos (by positivity : (0 : ℝ) < (q₂ : ℝ)) g2)
      have hL_rew : (q₂ : ℝ) ^ g2 * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁)) =
          (q₂ : ℝ) ^ vr * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2)) := by
        have h1 : (q₂ : ℝ) ^ g2 * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁) =
            (q₂ : ℝ) ^ vr * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        calc (q₂ : ℝ) ^ g2 * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁))
            = (q₀ : ℝ) ^ N * ((q₂ : ℝ) ^ g2 * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁)) := by ring
          _ = (q₀ : ℝ) ^ N * ((q₂ : ℝ) ^ vr * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2)) := by rw [h1]
          _ = (q₂ : ℝ) ^ vr * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2)) := by ring
      have hR_rew : (q₂ : ℝ) ^ g2 * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
            ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) * (q₂ : ℝ) ^ ((N + 1) * δ)) =
          (q₂ : ℝ) ^ vr * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
            ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ)) := by
        have h1 : (q₂ : ℝ) ^ g2 * (q₂ : ℝ) ^ dr = (q₂ : ℝ) ^ vr * (q₂ : ℝ) ^ brp := by
          rw [← pow_add, hdr_add, pow_add]
        calc (q₂ : ℝ) ^ g2 * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
              ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) * (q₂ : ℝ) ^ ((N + 1) * δ))
            = K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ ar *
              (q₂ : ℝ) ^ ((N + 1) * δ) * ((q₂ : ℝ) ^ g2 * (q₂ : ℝ) ^ dr) := by ring
          _ = K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ ar *
              (q₂ : ℝ) ^ ((N + 1) * δ) * ((q₂ : ℝ) ^ vr * (q₂ : ℝ) ^ brp) := by rw [h1]
          _ = (q₂ : ℝ) ^ vr * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
              ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ)) := by ring
      rw [hL_rew, hR_rew] at hmulg
      exact lt_of_mul_lt_mul_left hmulg (by positivity)
    constructor
    · -- First conclusion (`E_sh`): multiply `hcore` by `q₀ * q₂ ^ mb` and use `q₀*q₁^ar*q₂^br < 2*r^(2*er)`
      have hσr_lt : (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ br < 2 * (r : ℝ) ^ (2 * er) := by
        have h := hσr ▸ sigma_prime_pow_lt_two_pow_e1o3 (e := 2 * er) hr
        exact_mod_cast h
      have hmul_qm := mul_lt_mul_of_pos_left hcore (by positivity : (0 : ℝ) < (q₀ : ℝ) * (q₂ : ℝ) ^ mb)
      have hL_qm : ((q₀ : ℝ) * (q₂ : ℝ) ^ mb) *
            ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2)) =
          (q₀ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) := by
        rw [pow_succ']
        have hq2e : (q₂ : ℝ) ^ mb * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2) =
            (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) := by rw [← pow_add]; congr 1; ring
        calc (q₀ : ℝ) * (q₂ : ℝ) ^ mb * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2))
            = (q₀ : ℝ) * (q₀ : ℝ) ^ N * ((q₂ : ℝ) ^ mb * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2)) := by ring
          _ = (q₀ : ℝ) * (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) := by rw [hq2e]
      have hR_qm : ((q₀ : ℝ) * (q₂ : ℝ) ^ mb) * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
            ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ)) <
          2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
            (q₂ : ℝ) ^ ((N + 1) * δ) := by
        have hrew : ((q₀ : ℝ) * (q₂ : ℝ) ^ mb) * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
              ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ)) =
            (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ ((N + 1) * δ)) *
            ((q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ br) := by
          have hq2b : (q₂ : ℝ) ^ mb * (q₂ : ℝ) ^ brp = (q₂ : ℝ) ^ br := by rw [← pow_add, hbr_add]
          calc (q₀ : ℝ) * (q₂ : ℝ) ^ mb * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
                ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ))
              = K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ ((N + 1) * δ) *
                ((q₀ : ℝ) * (q₁ : ℝ) ^ ar * ((q₂ : ℝ) ^ mb * (q₂ : ℝ) ^ brp)) := by ring
            _ = _ := by rw [hq2b]
        rw [hrew]
        calc (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ ((N + 1) * δ)) *
              ((q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ br)
            < (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ ((N + 1) * δ)) *
              (2 * (r : ℝ) ^ (2 * er)) := mul_lt_mul_of_pos_left hσr_lt (by positivity)
          _ = 2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
              (q₂ : ℝ) ^ ((N + 1) * δ) := by rw [pow_add]; ring
      have hqm := lt_trans (hL_qm ▸ hmul_qm) hR_qm
      by_cases hbeq : b₁ = br
      · rw [if_pos hbeq, mul_one]
        have hcancel : (N + 1) * δ ≤ (N + 1) * (vr + v1) + N * b₁ + mb + g2 := by
          have hb0 : b1p = 0 ∧ brp = 0 := by omega
          by_cases hv : vr = v1
          · have hδ0 : δ = 0 := by dsimp only [δ]; rw [if_pos (by omega)]
            rw [hδ0]; omega
          · have hδ1 : δ ≤ 1 := by dsimp only [δ]; split_ifs <;> omega
            have hvv : 1 ≤ vr + v1 := by omega
            nlinarith
        have hq2_le : (q₂ : ℝ) ^ ((N + 1) * δ) ≤ (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) :=
          pow_le_pow_right₀ hq2_ge1 hcancel
        have hL_le : (q₂ : ℝ) ^ ((N + 1) * δ) * (q₀ : ℝ) ^ (N + 1) ≤
            (q₀ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hq2_le (by positivity)
        have hlt3 := lt_of_le_of_lt hL_le hqm
        rw [mul_comm (2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2))] at hlt3
        exact lt_of_mul_lt_mul_left hlt3 (by positivity)
      · rw [if_neg hbeq]
        have hδle : (N + 1) * δ ≤ N + 1 := by
          have : δ ≤ 1 := by dsimp only [δ]; split_ifs <;> omega
          nlinarith
        calc (q₀ : ℝ) ^ (N + 1)
            ≤ (q₀ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq2_ge1)
          _ < 2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
              (q₂ : ℝ) ^ ((N + 1) * δ) := hqm
          _ ≤ 2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
              (q₂ : ℝ) ^ (N + 1) := by gcongr; exact pow_le_pow_right₀ hq2_ge1 hδle
    · -- Second conclusion (`E_old`, Case III-A): given `q₁ ^ ar * q₂ ^ br < q₀`
      intro hlt_q0
      have hbrp_le : q₁ ^ ar * q₂ ^ brp ≤ q₁ ^ ar * q₂ ^ br :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq₂.pos (by omega))
      have hlt_r : (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp < (q₀ : ℝ) := by
        exact_mod_cast (lt_of_le_of_lt hbrp_le hlt_q0)
      have hδle : (N + 1) * δ ≤ N + 1 := by
        have : δ ≤ 1 := by dsimp only [δ]; split_ifs <;> omega
        nlinarith
      have hq0_N : (q₀ : ℝ) * (q₀ : ℝ) ^ (N - 1) <
          (q₀ : ℝ) * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (N + 1)) := by
        have hpow_s : (q₀ : ℝ) * (q₀ : ℝ) ^ (N - 1) = (q₀ : ℝ) ^ N := by
          rw [← pow_succ', show (N - 1) + 1 = N by omega]
        calc (q₀ : ℝ) * (q₀ : ℝ) ^ (N - 1) = (q₀ : ℝ) ^ N := hpow_s
          _ ≤ (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2) :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq2_ge1)
          _ < K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
              ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ) := hcore
          _ < K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
              (q₀ : ℝ) * (q₂ : ℝ) ^ ((N + 1) * δ) := by gcongr
          _ ≤ K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
              (q₀ : ℝ) * (q₂ : ℝ) ^ (N + 1) := by gcongr; exact pow_le_pow_right₀ hq2_ge1 hδle
          _ = (q₀ : ℝ) * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
              (q₂ : ℝ) ^ (N + 1)) := by ring
      exact lt_of_mul_lt_mul_left hq0_N (by positivity)

/-! ### Bloc 1 — Obstructions `100 % ℕ` (valables pour TOUT `g ≥ 1` et TOUT `ω(d) ≥ 1`) -/

/-- **[Bloc 1 — Thm 1 (`100 % ℕ`, TOUT `g ≥ 1`, TOUT `ω(d) ≥ 1`)]** :
Pour tout nombre parfait impair avec `P.α = 1`, `P.m.factorization q₀ = 1` et tout cofacteur `g ≥ 1` :
`6 * P.v ^ 2 ≤ q₀ ^ 2 + q₀ + 4`, `2 * P.v ^ 2 < q₀ ^ 2`, aucun premier pur-`v` n'a `q₀ ^ 2 ∣ σ(r^(2e_r))`,
la somme pur-`v` des valuations `q₀`-adiques vaut `≤ 1`, et `q₀ = 3 → g = 1`. -/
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
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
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
    have hg_odd : Odd g := odd_of_dvd_odd_e1o3 (by decide : Odd 13) ⟨P.p, hpg.symm⟩
    have := Nat.odd_iff.mp hg_odd
    omega
  have h6v2 : 6 * P.v ^ 2 ≤ q₀ ^ 2 + q₀ + 4 := by
    rcases (by omega : g = 1 ∨ 2 ≤ g) with hg1 | hg2
    · have hT1 := alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀_m hp_dvd he0 hg1
      have hs3 : 3 ≤ P.s := hT1.2.1
      have h1 : 6 * P.v ^ 2 ≤ 2 * g * P.s * P.v ^ 2 := by rw [hg1]; nlinarith
      omega
    · have hg_odd : Odd g := by
        have hodd_phi : Odd (q₀ ^ 2 + q₀ + 1) := by
          obtain ⟨k, rfl⟩ := hq₀_odd
          refine ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
        exact odd_of_dvd_odd_e1o3 hodd_phi ⟨P.p, hpg.symm⟩
      have hg3 : 3 ≤ g := by have := Nat.odd_iff.mp hg_odd; omega
      have h2sv : 2 * P.s * P.v ^ 2 = P.p + 1 := by
        have : g * (2 * P.s * P.v ^ 2) = g * (P.p + 1) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hg_pos this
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
    have hr_odd : Odd r := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
    have hr_ge3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hr_ndvd_d : ¬ r ∣ P.index := fun hd ↦ hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p, hd, (index_pos_e1o3 P).ne'⟩)
    have hr_ndvd_su : ¬ r ∣ P.s * P.u := by
      intro hd
      exact hr_ndvd_d (dvd_trans hd ⟨P.u, by dsimp only [OddPerfectParams.index]; ring⟩)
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
      have hd : (r ^ P.m.factorization r) ^ 2 ∣ P.v ^ 2 := pow_dvd_pow_of_dvd hv_dvd 2
      have hle := Nat.le_of_dvd (pow_pos P.hv_pos 2) hd
      simpa only [← pow_mul, mul_comm _ 2] using hle
    have hlt_q02 : σ 1 (r ^ (2 * P.m.factorization r)) < q₀ ^ 2 := by
      have h1 := sigma_prime_pow_lt_two_pow_e1o3 (e := 2 * P.m.factorization r) hr_p
      omega
    exact ⟨fun hd ↦ by have := Nat.le_of_dvd (sigma_pp_pos_e1o3 hr_p _) hd; omega, hlt_q02⟩
  have hsum_le1 : (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1 := by
    classical
    set T := (P.m.primeFactors \ P.index.primeFactors).filter
      (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    have hT_le1 : T.card ≤ 1 := by
      by_contra hgt
      have hge2 : 1 < T.card := by omega
      obtain ⟨r₁, hr₁T, r₂, hr₂T, hne12⟩ := Finset.one_lt_card.mp hge2
      have hr₁ := (Finset.mem_filter.mp hr₁T).1
      have hd₁ := (Finset.mem_filter.mp hr₁T).2
      have hr₂ := (Finset.mem_filter.mp hr₂T).1
      have hd₂ := (Finset.mem_filter.mp hr₂T).2
      obtain ⟨hv₁, hr₁_p, hr₁_odd, hr₁3⟩ := hpure_pow_dvd_v r₁ hr₁
      obtain ⟨hv₂, hr₂_p, hr₂_odd, hr₂3⟩ := hpure_pow_dvd_v r₂ hr₂
      have hcop12 : Nat.Coprime (r₁ ^ P.m.factorization r₁) (r₂ ^ P.m.factorization r₂) :=
        ((Nat.coprime_primes hr₁_p hr₂_p).mpr hne12).pow _ _
      have hprod_v2 : r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂) ≤ P.v ^ 2 := by
        have hd : (r₁ ^ P.m.factorization r₁ * r₂ ^ P.m.factorization r₂) ^ 2 ∣ P.v ^ 2 :=
          pow_dvd_pow_of_dvd (hcop12.mul_dvd_of_dvd_of_dvd hv₁ hv₂) 2
        have hle := Nat.le_of_dvd (pow_pos P.hv_pos 2) hd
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
          have ho1 := Nat.odd_iff.mp hr₁_odd
          have ho2 := Nat.odd_iff.mp hr₂_odd
          omega
        rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · zify [(by omega : 1 ≤ r₁), (by omega : 1 ≤ r₂)]; nlinarith
      have hq2_le : q₀ ^ 2 ≤ σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) := by
        have hd : q₀ ^ 2 ∣ σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) := by
          rw [sq]; exact mul_dvd_mul hd₁ hd₂
        exact Nat.le_of_dvd (Nat.mul_pos (sigma_pp_pos_e1o3 hr₁_p _) (sigma_pp_pos_e1o3 hr₂_p _)) hd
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
            _ = (r₁ - 1) * (r₂ - 1) * (15 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂))) := by ring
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
          have h2 : 2 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by omega
          exact (hno_sq r hr).1 ((hq₀_p.pow_dvd_iff_le_factorization
            (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1) _).ne').mpr h2)
      _ = T.card := by simp
      _ ≤ 1 := hT_le1
  exact ⟨h6v2, h2v2_lt, hno_sq, hsum_le1, hq3_imp⟩

/-- **[Bloc 1 — Thm 2 (`100 % ℕ`)]** : Obstructions cyclotomiques exactes sur `Φ₅`, `Φ₇`, `Φ₉`
(y compris l'élimination pure `ℕ` de `e₁ = 2` lorsque `q₁ = σ(q₂^(2e₂))` et `q₀ % 4 = 3`). -/
theorem cyclotomic_phi5_phi7_phi9_pure_nat_obstructions :
    (∀ x : ℕ, Odd x → (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 4 = 1) ∧
    (∀ q r : ℕ, q.Prime → q ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 → q = 5 ∨ q % 5 = 1) ∧
    (∀ x : ℕ, ¬ (49 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1)) ∧
    (∀ x : ℕ, x % 9 = 4 →
      (x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 27 = 9) ∧
    (∀ e₂ : ℕ, 1 ≤ e₂ → σ 1 (3 ^ (2 * e₂)) % 9 = 4) ∧
    (∀ q₁ q₂ e₂ b₁ q₀ : ℕ, q₁.Prime → q₂.Prime → Odd q₁ → Odd q₂ → 1 ≤ e₂ →
      q₁ = σ 1 (q₂ ^ (2 * e₂)) → q₀.Prime → q₀ % 4 = 3 → σ 1 (q₁ ^ 4) ≠ q₀ * q₂ ^ b₁) := by
  have h1 : ∀ x : ℕ, Odd x → (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 4 = 1 := by
    rintro x ⟨k, rfl⟩
    have : (2 * k + 1) ^ 4 + (2 * k + 1) ^ 3 + (2 * k + 1) ^ 2 + (2 * k + 1) + 1 =
        4 * (4 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1) + 1 := by ring
    rw [this]; omega
  have h2 : ∀ q r : ℕ, q.Prime → q ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 → q = 5 ∨ q % 5 = 1 := by
    intro q r hq hd
    by_cases hr1 : q ∣ r - 1
    · left
      have hmod1 : r % q = 1 % q := by
        have h1 : r = (r - 1) + 1 := by
          rcases (by omega : r = 0 ∨ 1 ≤ r) with rfl | hrpos
          · exfalso; simp at hd; exact hq.not_dvd_one hd
          · omega
        rcases hr1 with ⟨t, ht⟩
        have : r = q * t + 1 := by omega
        rw [this, Nat.mul_add_mod]
      have h5 : (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % q = 5 % q := by
        have hm : ∀ k : ℕ, r ^ k % q = 1 % q := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hmod1, ← Nat.mul_mod, one_mul]
        calc (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % q
            = (r ^ 4 % q + r ^ 3 % q + r ^ 2 % q + r % q + 1) % q := by
              simp only [Nat.add_mod, Nat.mod_mod]
          _ = (1 % q + 1 % q + 1 % q + 1 % q + 1) % q := by rw [hm 4, hm 3, hm 2, hm 1]
          _ = 5 % q := by simp only [Nat.add_mod, Nat.mod_mod]
      have hq5 : q ∣ 5 := Nat.dvd_of_mod_eq_zero (by rw [← h5]; exact Nat.mod_eq_zero_of_dvd hd)
      exact (Nat.prime_five.eq_one_or_self_of_dvd q hq5).resolve_left hq.ne_one
    · right
      haveI : Fact q.Prime := ⟨hq⟩
      have hpow5 : (r : ZMod q) ^ 5 = 1 := by
        have hzero : ((r ^ 4 + r ^ 3 + r ^ 2 + r + 1 : ℕ) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff _ q).mpr hd
        have hfac : ((r : ZMod q) - 1) * ((r : ZMod q) ^ 4 + (r : ZMod q) ^ 3 +
            (r : ZMod q) ^ 2 + (r : ZMod q) + 1) = (r : ZMod q) ^ 5 - 1 := by ring
        have h0 : (r : ZMod q) ^ 5 - 1 = 0 := by
          rw [← hfac]; push_cast at hzero; rw [hzero, mul_zero]
        exact sub_eq_zero.mp h0
      have hr_ne1 : (r : ZMod q) ≠ 1 := by
        intro heq
        rcases (by omega : r = 0 ∨ 1 ≤ r) with rfl | hrpos
        · simp at hd; exact hq.not_dvd_one hd
        · have hsub : ((r - 1 : ℕ) : ZMod q) = 0 := by
            rw [Nat.cast_sub hrpos, Nat.cast_one, heq, sub_self]
          exact hr1 ((ZMod.natCast_eq_zero_iff _ q).mp hsub)
      have hr_ne0 : (r : ZMod q) ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide)] at hpow5; exact zero_ne_one hpow5
      set u : (ZMod q)ˣ := Units.mk0 (r : ZMod q) hr_ne0
      have hu5 : u ^ 5 = 1 := by ext; simp [u, hpow5]
      have hu_ne1 : u ≠ 1 := fun h ↦ hr_ne1 (by simpa [u] using congrArg Units.val h)
      have hord_dvd : orderOf u ∣ 5 := orderOf_dvd_of_pow_eq_one hu5
      have hord5 : orderOf u = 5 :=
        (Nat.prime_five.eq_one_or_self_of_dvd _ hord_dvd).resolve_left
          (fun h1 ↦ hu_ne1 (orderOf_eq_one_iff.mp h1))
      have hdvd_card : 5 ∣ q - 1 := by
        rw [← hord5, ← ZMod.card_units_eq_totient, Nat.totient_prime hq]
        exact orderOf_dvd_card
      rcases hdvd_card with ⟨t, ht⟩
      have hq2 : 2 ≤ q := hq.two_le
      omega
  have h3 : ∀ x : ℕ, ¬ (49 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
    intro x hd
    have hmod : (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 49 = 0 :=
      Nat.mod_eq_zero_of_dvd hd
    have hred : ((x % 49) ^ 6 + (x % 49) ^ 5 + (x % 49) ^ 4 + (x % 49) ^ 3 +
        (x % 49) ^ 2 + (x % 49) + 1) % 49 = 0 := by
      have h1 : ∀ k : ℕ, (x % 49) ^ k % 49 = x ^ k % 49 := fun k ↦ by
        rw [Nat.pow_mod]
      rw [← hmod]
      simp only [Nat.add_mod, h1, Nat.mod_mod]
    have hlt : x % 49 < 49 := Nat.mod_lt x (by decide)
    have hall : ∀ y : Fin 49, (y.1 ^ 6 + y.1 ^ 5 + y.1 ^ 4 + y.1 ^ 3 + y.1 ^ 2 + y.1 + 1) % 49 ≠ 0 := by
      decide
    exact hall ⟨x % 49, hlt⟩ hred
  have h4 : ∀ x : ℕ, x % 9 = 4 →
      (x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 27 = 9 := by
    intro x hx
    have hred : ((x % 27) ^ 8 + (x % 27) ^ 7 + (x % 27) ^ 6 + (x % 27) ^ 5 + (x % 27) ^ 4 +
        (x % 27) ^ 3 + (x % 27) ^ 2 + (x % 27) + 1) % 27 =
        (x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 27 := by
      have hp : ∀ k : ℕ, (x % 27) ^ k % 27 = x ^ k % 27 := fun k ↦ Nat.pow_mod x k 27
      simp only [Nat.add_mod, hp, Nat.mod_mod]
    rw [← hred]
    have hcases : x % 27 = 4 ∨ x % 27 = 13 ∨ x % 27 = 22 := by omega
    rcases hcases with h | h | h <;> rw [h] <;> decide
  have h5 : ∀ e₂ : ℕ, 1 ≤ e₂ → σ 1 (3 ^ (2 * e₂)) % 9 = 4 := by
    intro e₂ he₂
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
    have h9dvd : 9 ∣ 3 ^ (2 * e₂ + 1) := by
      rw [show 9 = 3 ^ 2 by decide]; exact pow_dvd_pow 3 (by omega)
    have h27dvd : 27 ∣ 3 ^ (2 * e₂ + 1) := by
      rw [show 27 = 3 ^ 3 by decide]; exact pow_dvd_pow 3 (by omega)
    rcases h27dvd with ⟨k, hk⟩
    omega
  have h6 : ∀ q₁ q₂ e₂ b₁ q₀ : ℕ, q₁.Prime → q₂.Prime → Odd q₁ → Odd q₂ → 1 ≤ e₂ →
      q₁ = σ 1 (q₂ ^ (2 * e₂)) → q₀.Prime → q₀ % 4 = 3 → σ 1 (q₁ ^ 4) ≠ q₀ * q₂ ^ b₁ := by
    intro q₁ q₂ e₂ b₁ q₀ hq₁ hq₂ hq₁_odd _ he₂ hq₁_eq _ hq₀4 heq
    have hphi5 : σ 1 (q₁ ^ 4) = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
      rw [sigma_one_prime_pow hq₁]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have hmod4 : σ 1 (q₁ ^ 4) % 4 = 1 := hphi5 ▸ h1 q₁ hq₁_odd
    rcases (by omega : b₁ = 0 ∨ 1 ≤ b₁) with rfl | hb1
    · rw [pow_zero, mul_one] at heq; omega
    · have hq2_dvd : q₂ ∣ σ 1 (q₁ ^ 4) := by
        rw [heq]; exact dvd_mul_of_dvd_right (dvd_pow_self q₂ (by omega)) _
      have hq1_mod : q₁ % q₂ = 1 % q₂ := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂ (2 * e₂)
        have hq2_pow : q₂ ∣ q₂ ^ (2 * e₂ + 1) := dvd_pow_self q₂ (by omega)
        have hq2_sub : q₂ ∣ q₁ - 1 := by
          have : q₁ = 1 + q₂ * (∑ j ∈ Finset.range (2 * e₂), q₂ ^ j) := by
            rw [hq₁_eq, sigma_one_prime_pow hq₂, Finset.sum_range_succ']
            rw [pow_zero, add_comm, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
          exact ⟨∑ j ∈ Finset.range (2 * e₂), q₂ ^ j, by omega⟩
        rcases hq2_sub with ⟨t, ht⟩
        have hq1_pos : 1 ≤ q₁ := hq₁.pos
        have : q₁ = q₂ * t + 1 := by omega
        rw [this, Nat.mul_add_mod]
      have h5mod : σ 1 (q₁ ^ 4) % q₂ = 5 % q₂ := by
        rw [hphi5]
        have hm : ∀ k : ℕ, q₁ ^ k % q₂ = 1 % q₂ := by
          intro k; induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hq1_mod, ← Nat.mul_mod, one_mul]
        calc (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % q₂
            = (q₁ ^ 4 % q₂ + q₁ ^ 3 % q₂ + q₁ ^ 2 % q₂ + q₁ % q₂ + 1) % q₂ := by
              simp only [Nat.add_mod, Nat.mod_mod]
          _ = (1 % q₂ + 1 % q₂ + 1 % q₂ + 1 % q₂ + 1) % q₂ := by rw [hm 4, hm 3, hm 2, hm 1]
          _ = 5 % q₂ := by simp only [Nat.add_mod, Nat.mod_mod]
      have hq2_5 : q₂ = 5 :=
        (Nat.prime_five.eq_one_or_self_of_dvd q₂
          (Nat.dvd_of_mod_eq_zero (by rw [← h5mod]; exact Nat.mod_eq_zero_of_dvd hq2_dvd))).resolve_left hq₂.ne_one
      rw [hq2_5] at heq
      have h5p : 5 ^ b₁ % 4 = 1 := by
        induction b₁ with
        | zero => decide
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; decide
      have hprod4 : (q₀ * 5 ^ b₁) % 4 = 3 := by
        rw [Nat.mul_mod, hq₀4, h5p]
      omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Bloc 2 — Fermetures `Case I`, `Case II` & `Case III-A` à `N = 480` (`EffectiveABC` seul) -/

/-- Auxiliaire `N = 480` pour `q₂ ^ 2 + q₂ + 1 = q₁ ^ c` (`3 ≤ c`) :
`((q₁ ^ c : ℕ) : ℝ) < K (1 / 480) ^ 10` et `(q₂ : ℝ) < K (1 / 480) ^ 5`. -/
private theorem phi3_odd_prime_pow_ge_three_n480_e1o3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₂ q₁ c : ℕ} (hq₂ : q₂.Prime) (hq₁ : q₁.Prime) (hq₂_odd : Odd q₂)
    (hc3 : 3 ≤ c) (heq : q₂ ^ 2 + q₂ + 1 = q₁ ^ c) :
    ((q₁ ^ c : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 10 ∧ (q₂ : ℝ) < K (1 / (480 : ℝ)) ^ 5 := by
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K (1 / (480 : ℝ)) := by linarith
  have hq₂3 : 3 ≤ q₂ := by have := hq₂.two_le; have := Nat.odd_iff.mp hq₂_odd; omega
  have habc_eq : 3 + (2 * q₂ + 1) ^ 2 = 4 * q₁ ^ c := by linarith
  have hcop : Nat.Coprime 3 ((2 * q₂ + 1) ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    refine Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 ↦ ?_
    have h3q1 : 3 ∣ q₁ ^ c := by
      have : 3 ∣ 4 * q₁ ^ c := by
        rw [← habc_eq]; exact dvd_add dvd_rfl (dvd_pow h3 (by decide))
      exact (Nat.prime_three.dvd_mul.mp this).resolve_left (by decide)
    have hq1_3 : q₁ = 3 :=
      (Nat.prime_three.eq_one_or_self_of_dvd q₁ (Nat.prime_three.dvd_of_dvd_pow h3q1)).resolve_left hq₁.ne_one
    have hT3 := (phi3_odd_prime_pow_ge_three_effective_abc K hABC hq₂ hq₁ hq₂_odd (by omega) heq).1.2
    exact hT3 hq1_3
  have hrad_le : radical (3 * (2 * q₂ + 1) ^ 2 * (4 * q₁ ^ c)) ≤ 6 * (2 * q₂ + 1) * q₁ := by
    set R0 := 6 * (2 * q₂ + 1) * q₁
    have hR0_pos : 0 < R0 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hq₁.pos
    refine Nat.le_of_dvd hR0_pos (radical_dvd_of_prime_dvd_e1o3 hR0_pos fun r hr hd ↦ ?_)
    rcases hr.dvd_mul.mp hd with h1 | h2
    · rcases hr.dvd_mul.mp h1 with h3 | hsq
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h3 (by decide)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hsq) _) _
    · rcases hr.dvd_mul.mp h2 with h4 | hq1c
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h4)) (by decide)) _) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1c) _
  have habc_N := abc_nat_pow_e1o3 K hABC 480 (by decide : 0 < 3) (by positivity) habc_eq hcop hrad_le (by decide)
  have hsq := pow_lt_pow_left₀ habc_N (by positivity) (by decide : 2 ≠ 0)
  have hrad2_lt : ((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 2 < 144 * ((q₁ : ℝ) ^ (c + 2)) := by
    have h2q2 : (2 * q₂ + 1) ^ 2 < 4 * q₁ ^ c := by omega
    have h1 : (6 * (2 * q₂ + 1) * q₁) ^ 2 < 144 * q₁ ^ (c + 2) := by
      have : (6 * (2 * q₂ + 1) * q₁) ^ 2 = 36 * (2 * q₂ + 1) ^ 2 * q₁ ^ 2 := by ring
      rw [this, pow_add]
      nlinarith [pow_pos hq₁.pos 2]
    exact_mod_cast h1
  have hK := K (1 / (480 : ℝ))
  have hstep : (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (960 * c) <
      K (1 / (480 : ℝ)) ^ 960 * (144 : ℝ) ^ 481 * (q₁ : ℝ) ^ (481 * c + 962) := by
    have hL : (((4 * q₁ ^ c : ℕ) : ℝ) ^ 480) ^ 2 = (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (960 * c) := by
      push_cast; rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul]; ring
    have hR : (K (1 / (480 : ℝ)) ^ 480 * ((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 481) ^ 2 <
        K (1 / (480 : ℝ)) ^ 960 * (144 : ℝ) ^ 481 * (q₁ : ℝ) ^ (481 * c + 962) := by
      have hR1 : (K (1 / (480 : ℝ)) ^ 480 * ((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 481) ^ 2 =
          K (1 / (480 : ℝ)) ^ 960 * (((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 2) ^ 481 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 481 2]
      rw [hR1]
      calc K (1 / (480 : ℝ)) ^ 960 * (((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 2) ^ 481
          < K (1 / (480 : ℝ)) ^ 960 * (144 * (q₁ : ℝ) ^ (c + 2)) ^ 481 := by
            gcongr
        _ = K (1 / (480 : ℝ)) ^ 960 * (144 : ℝ) ^ 481 * (q₁ : ℝ) ^ (481 * c + 962) := by
            rw [mul_pow, ← pow_mul, mul_assoc]; congr 2; congr 1; ring
    exact lt_trans (hL ▸ hsq) hR
  -- `144^481 / 4^960 = 144 * 9^480 < K^3 * K^480 = K^483`
  have h144 : (144 : ℝ) ^ 481 < (4 : ℝ) ^ 960 * K (1 / (480 : ℝ)) ^ 483 := by
    have h1 : (144 : ℝ) ^ 481 = (4 : ℝ) ^ 960 * (144 * (9 : ℝ) ^ 480) := by
      have : (144 : ℝ) ^ 481 = 144 * ((4 : ℝ) ^ 2 * 9) ^ 480 := by norm_num; rw [pow_succ']
      rw [this, mul_pow, ← pow_mul]; ring
    have h2 : (144 : ℝ) * (9 : ℝ) ^ 480 < K (1 / (480 : ℝ)) ^ 483 := by
      have ha : (144 : ℝ) < K (1 / (480 : ℝ)) ^ 3 := by
        have : (144 : ℝ) < (10 : ℝ) ^ 3 := by norm_num
        exact lt_trans this (pow_lt_pow_left₀ hK10 (by norm_num) (by decide))
      have hb : (9 : ℝ) ^ 480 < K (1 / (480 : ℝ)) ^ 480 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
      calc (144 : ℝ) * (9 : ℝ) ^ 480 < K (1 / (480 : ℝ)) ^ 3 * K (1 / (480 : ℝ)) ^ 480 :=
            mul_lt_mul'' ha hb (by positivity) (by positivity)
        _ = K (1 / (480 : ℝ)) ^ 483 := by rw [← pow_add]
    rw [h1]; exact mul_lt_mul_of_pos_left h2 (by positivity)
  have hcancel : (q₁ : ℝ) ^ (479 * c - 962) < K (1 / (480 : ℝ)) ^ 1443 := by
    have hq1_split : (q₁ : ℝ) ^ (960 * c) = (q₁ : ℝ) ^ (481 * c + 962) * (q₁ : ℝ) ^ (479 * c - 962) := by
      rw [← pow_add]; congr 1; omega
    have hstep2 : (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (481 * c + 962) * (q₁ : ℝ) ^ (479 * c - 962) <
        (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (481 * c + 962) * K (1 / (480 : ℝ)) ^ 1443 := by
      calc (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (481 * c + 962) * (q₁ : ℝ) ^ (479 * c - 962)
          = (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (960 * c) := by rw [hq1_split]; ring
        _ < K (1 / (480 : ℝ)) ^ 960 * (144 : ℝ) ^ 481 * (q₁ : ℝ) ^ (481 * c + 962) := hstep
        _ < K (1 / (480 : ℝ)) ^ 960 * ((4 : ℝ) ^ 960 * K (1 / (480 : ℝ)) ^ 483) *
            (q₁ : ℝ) ^ (481 * c + 962) := by gcongr
        _ = (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (481 * c + 962) * K (1 / (480 : ℝ)) ^ 1443 := by
            rw [show (1443 : ℕ) = 960 + 483 by decide, pow_add]; ring
    exact lt_of_mul_lt_mul_left hstep2 (by positivity)
  have h158c : 158 * c ≤ 479 * c - 962 := by omega
  have hq1c_158 : ((q₁ ^ c : ℕ) : ℝ) ^ 158 < K (1 / (480 : ℝ)) ^ 1443 := by
    have hq1_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁.pos
    calc ((q₁ ^ c : ℕ) : ℝ) ^ 158 = (q₁ : ℝ) ^ (158 * c) := by push_cast; rw [← pow_mul, mul_comm]
      _ ≤ (q₁ : ℝ) ^ (479 * c - 962) := pow_le_pow_right₀ hq1_ge1 h158c
      _ < K (1 / (480 : ℝ)) ^ 1443 := hcancel
  have hq1c_10 : ((q₁ ^ c : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 10 :=
    lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 158) hq1c_158 (by decide)
  have hq2_5 : (q₂ : ℝ) < K (1 / (480 : ℝ)) ^ 5 := by
    have hsq2 : (q₂ : ℝ) ^ 2 < ((q₁ ^ c : ℕ) : ℝ) := by
      have : q₂ ^ 2 < q₁ ^ c := by omega
      exact_mod_cast this
    exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 2) (lt_trans hsq2 hq1c_10) (by decide)
  exact ⟨hq1c_10, hq2_5⟩

/-- **[Bloc 2 — Thm 3 (`Case I` à `N = 480`, `EffectiveABC` seul)]** :
Fermeture complète à `N = 480` de `q₀ ^ 2 ∣ σ(q₁ ^ (2 * e₁))`, `¬ q₀ ∣ σ(q₂ ^ (2 * e₂))`, `2 ≤ e₁` :
`(radical P.index : ℝ) < K (1 / 480) ^ 34`. -/
theorem alpha_one_omega_three_case_I_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ q₂ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, q₂})
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (he1 : 2 ≤ P.m.factorization q₁)
    (hq0_sq : q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))
    (hno_q0_q2 : ¬ (q₀ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)))) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 34 := by
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K (1 / (480 : ℝ)) := by linarith
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hq₂_m : q₂ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₂_p, hq₂_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hq₂_odd : Odd q₂ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_m) hm_n)
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  have he2 : 1 ≤ e₂ := (hq₂_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₂_m)
  -- `σ(q₁^(2e₁)) ∣ P.index` and `q₁ ∤ σ(q₁^(2e₁))`, so its prime factors are ⊆ {q₀, q₂}
  have hσ1_dvd : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ2_dvd : σ 1 (q₂ ^ (2 * e₂)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₂_m hne02.symm
  -- Core abc on `1 + (q₁ - 1) * σ(q₁^(2e₁)) = q₁^(2e₁ + 1)` at N = 480:
  have hq0_sq_lt : q₀ ^ 2 < 2 * q₁ ^ (2 * e₁) :=
    lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_e1o3 hq₁_p _) hq0_sq) (sigma_prime_pow_lt_two_pow_e1o3 hq₁_p)
  have hcore_q1 : (q₁ : ℝ) ^ (958 * e₁ - 964) < K (1 / (480 : ℝ)) ^ 1441 * (q₂ : ℝ) ^ 962 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    have hrad_le : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ≤ q₁ ^ 2 * q₀ * q₂ := by
      set R0 := q₁ ^ 2 * q₀ * q₂
      have hR0_pos : 0 < R0 := Nat.mul_pos (Nat.mul_pos (pow_pos hq₁_p.pos 2) hq₀_p.pos) hq₂_p.pos
      have hR1 : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ∣ (q₁ - 1) * q₁ * q₀ * q₂ := by
        refine radical_dvd_of_prime_dvd_e1o3
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hq₁_p.two_le; omega) hq₁_p.pos) hq₀_p.pos) hq₂_p.pos)
          fun r hr hd ↦ ?_
        rw [one_mul] at hd
        rcases hr.dvd_mul.mp hd with h1 | hq1p
        · rcases hr.dvd_mul.mp h1 with hsub | hσ1
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _
          · have hr_d : r ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hσ1 hσ1_dvd, (index_pos_e1o3 P).ne'⟩
            rw [hpf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
            rcases hr_d with rfl | rfl | rfl
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _
            · exact dvd_mul_of_dvd_right dvd_rfl _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _) _) _
      calc radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1))
          ≤ (q₁ - 1) * q₁ * q₀ * q₂ :=
            Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hq₁_p.two_le; omega) hq₁_p.pos) hq₀_p.pos) hq₂_p.pos) hR1
        _ ≤ q₁ * q₁ * q₀ * q₂ := by
            have : q₁ - 1 ≤ q₁ := Nat.sub_le q₁ 1
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
        _ = q₁ ^ 2 * q₀ * q₂ := by ring
    have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
      (Nat.mul_pos (by have := hq₁_p.two_le; omega) (sigma_pp_pos_e1o3 hq₁_p _)) hgeom
      (Nat.coprime_one_left _) hrad_le (by decide)
    have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
    have hq0_r : (q₀ : ℝ) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁) := by exact_mod_cast hq0_sq_lt
    have hR2 : ((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁ + 4) * (q₂ : ℝ) ^ 2 := by
      push_cast
      calc ((q₁ : ℝ) ^ 2 * (q₀ : ℝ) * (q₂ : ℝ)) ^ 2
          = (q₁ : ℝ) ^ 4 * (q₀ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 := by ring
        _ < (q₁ : ℝ) ^ 4 * (2 * (q₁ : ℝ) ^ (2 * e₁)) * (q₂ : ℝ) ^ 2 := by gcongr
        _ = 2 * (q₁ : ℝ) ^ (2 * e₁ + 4) * (q₂ : ℝ) ^ 2 := by rw [pow_add]; ring
    have hstep : (q₁ : ℝ) ^ (1920 * e₁ + 960) <
        K (1 / (480 : ℝ)) ^ 960 * (2 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₂ : ℝ) ^ 962 := by
      have hL : (((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480) ^ 2 = (q₁ : ℝ) ^ (1920 * e₁ + 960) := by
        push_cast; rw [← pow_mul, ← pow_mul]; congr 1; ring
      have hR : (K (1 / (480 : ℝ)) ^ 480 * ((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 481) ^ 2 <
          K (1 / (480 : ℝ)) ^ 960 * (2 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₂ : ℝ) ^ 962 := by
        have hR0 : (K (1 / (480 : ℝ)) ^ 480 * ((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 481) ^ 2 =
            K (1 / (480 : ℝ)) ^ 960 * (((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 2) ^ 481 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 481 2]
        rw [hR0]
        calc K (1 / (480 : ℝ)) ^ 960 * (((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 2) ^ 481
            < K (1 / (480 : ℝ)) ^ 960 * (2 * (q₁ : ℝ) ^ (2 * e₁ + 4) * (q₂ : ℝ) ^ 2) ^ 481 := by gcongr
          _ = K (1 / (480 : ℝ)) ^ 960 * (2 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₂ : ℝ) ^ 962 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
      exact lt_trans (hL ▸ hsq) hR
    have h2K : (2 : ℝ) ^ 481 < K (1 / (480 : ℝ)) ^ 481 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    have hsplit : (q₁ : ℝ) ^ (1920 * e₁ + 960) = (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₁ : ℝ) ^ (958 * e₁ - 964) := by
      rw [← pow_add]; congr 1; omega
    have hstep2 : (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₁ : ℝ) ^ (958 * e₁ - 964) <
        (q₁ : ℝ) ^ (962 * e₁ + 1924) * (K (1 / (480 : ℝ)) ^ 1441 * (q₂ : ℝ) ^ 962) := by
      calc (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₁ : ℝ) ^ (958 * e₁ - 964)
          = (q₁ : ℝ) ^ (1920 * e₁ + 960) := hsplit.symm
        _ < K (1 / (480 : ℝ)) ^ 960 * (2 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₂ : ℝ) ^ 962 := hstep
        _ < K (1 / (480 : ℝ)) ^ 960 * K (1 / (480 : ℝ)) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₂ : ℝ) ^ 962 := by
            gcongr
        _ = (q₁ : ℝ) ^ (962 * e₁ + 1924) * (K (1 / (480 : ℝ)) ^ 1441 * (q₂ : ℝ) ^ 962) := by
            rw [show (1441 : ℕ) = 960 + 481 by decide, pow_add]; ring
    exact lt_of_mul_lt_mul_left hstep2 (by positivity)
  -- Express `σ(q₂^(2e₂)) = q₁^c` with `1 ≤ c`
  have hσ2_eq : ∃ c : ℕ, 1 ≤ c ∧ σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ c := by
    have hsub : (σ 1 (q₂ ^ (2 * e₂))).primeFactors ⊆ {q₁} := by
      intro r hr
      have hr_p := Nat.prime_of_mem_primeFactors hr
      have hr_dvd := Nat.dvd_of_mem_primeFactors hr
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd hσ2_dvd, (index_pos_e1o3 P).ne'⟩
      rw [hpf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
      rcases hr_d with rfl | rfl | rfl
      · exact False.elim (hno_q0_q2 hr_dvd)
      · exact Finset.mem_singleton_self _
      · exact False.elim (not_dvd_sigma_self_e1o3 hq₂_p hr_dvd)
    have hprod := Nat.prod_factorization_pow_eq_self (sigma_pp_pos_e1o3 hq₂_p (2 * e₂)).ne'
    have heq_p : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ (σ 1 (q₂ ^ (2 * e₂))).factorization q₁ := by
      rw [← hprod]
      have hsupp : (σ 1 (q₂ ^ (2 * e₂))).factorization.support ⊆ {q₁} := by
        rwa [Nat.support_factorization]
      have := Finset.prod_subset hsupp fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
      rw [this, Finset.prod_singleton]
    have hc1 : 1 ≤ (σ 1 (q₂ ^ (2 * e₂))).factorization q₁ := by
      by_contra hz
      have h0 : (σ 1 (q₂ ^ (2 * e₂))).factorization q₁ = 0 := by omega
      rw [h0, pow_zero] at heq_p
      have := prime_pow_lt_sigma_e1o3 hq₂_p (by omega : 1 ≤ 2 * e₂)
      have := pow_pos hq₂_p.pos (2 * e₂)
      omega
    exact ⟨_, hc1, heq_p⟩
  obtain ⟨c, hc1, hσ2_c⟩ := hσ2_eq
  have hrad_eq : radical P.index = q₀ * q₁ * q₂ := by
    unfold radical
    rw [hpf, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring
  have hq0_of_q1e : ∀ E₁ E₂ : ℕ, ((q₁ ^ e₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ E₁ →
      (q₂ : ℝ) < K (1 / (480 : ℝ)) ^ E₂ → 2 * E₁ + E₂ + 1 ≤ 34 →
      (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 34 := by
    intro E₁ E₂ hq1e hq2 hsum
    have hq0_lt : (q₀ : ℝ) < K (1 / (480 : ℝ)) ^ (E₁ + 1) := by
      have hsq : (q₀ : ℝ) ^ 2 < (K (1 / (480 : ℝ)) ^ (E₁ + 1)) ^ 2 := by
        have h1 : (q₀ : ℝ) ^ 2 < 2 * ((q₁ ^ e₁ : ℕ) : ℝ) ^ 2 := by
          have : q₀ ^ 2 < 2 * (q₁ ^ e₁) ^ 2 := by rw [← pow_mul, mul_comm e₁ 2]; exact hq0_sq_lt
          exact_mod_cast this
        calc (q₀ : ℝ) ^ 2 < 2 * ((q₁ ^ e₁ : ℕ) : ℝ) ^ 2 := h1
          _ < K (1 / (480 : ℝ)) ^ 2 * (K (1 / (480 : ℝ)) ^ E₁) ^ 2 := by
              have h2K2 : (2 : ℝ) < K (1 / (480 : ℝ)) ^ 2 := by nlinarith
              exact mul_lt_mul'' h2K2 (pow_lt_pow_left₀ hq1e (by positivity) (by decide))
                (by positivity) (by positivity)
          _ = (K (1 / (480 : ℝ)) ^ (E₁ + 1)) ^ 2 := by rw [← mul_pow, ← pow_succ']
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hq1_lt : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ E₁ := by
      have hle : (q₁ : ℝ) ≤ ((q₁ ^ e₁ : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_self_pow (by omega : e₁ ≠ 0) q₁)
      exact lt_of_le_of_lt hle hq1e
    rw [hrad_eq]; push_cast
    calc (q₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)
        < K (1 / (480 : ℝ)) ^ (E₁ + 1) * K (1 / (480 : ℝ)) ^ E₁ * K (1 / (480 : ℝ)) ^ E₂ := by
          exact mul_lt_mul'' (mul_lt_mul'' hq0_lt hq1_lt (by positivity) (by positivity)) hq2
            (by positivity) (by positivity)
      _ = K (1 / (480 : ℝ)) ^ (2 * E₁ + E₂ + 1) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ K (1 / (480 : ℝ)) ^ 34 := pow_le_pow_right₀ hK1 hsum
  have hq1_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁_p.pos
  -- Three subcases on `(e₂, c)`
  rcases (by omega : e₂ = 1 ∨ 2 ≤ e₂) with he2_1 | he2_2
  · have hphi3_eq : q₂ ^ 2 + q₂ + 1 = q₁ ^ c := by
      have h := hσ2_c
      rw [he2_1, mul_one, sigma_one_prime_pow hq₂_p] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
      linarith
    have hc_odd := (phi3_odd_prime_pow_ge_three_effective_abc K hABC hq₂_p hq₁_p hq₂_odd hc1 hphi3_eq).1.1
    rcases (by have := Nat.odd_iff.mp hc_odd; omega : c = 1 ∨ 3 ≤ c) with rfl | hc3
    · -- I.1: `e₂ = 1, c = 1` ⇒ `q₂ ^ 2 < q₁`
      have hq2_sq : (q₂ : ℝ) ^ 2 < (q₁ : ℝ) := by
        have : q₂ ^ 2 < q₁ := by rw [pow_one] at hphi3_eq; omega
        exact_mod_cast this
      have hq2_962 : (q₂ : ℝ) ^ 962 < (q₁ : ℝ) ^ 481 := by
        have : (q₂ : ℝ) ^ 962 = ((q₂ : ℝ) ^ 2) ^ 481 := by rw [← pow_mul]
        rw [this]; exact pow_lt_pow_left₀ hq2_sq (by positivity) (by decide)
      have hcancel : (q₁ : ℝ) ^ (958 * e₁ - 1445) < K (1 / (480 : ℝ)) ^ 1441 := by
        have hsp : (q₁ : ℝ) ^ (958 * e₁ - 964) = (q₁ : ℝ) ^ 481 * (q₁ : ℝ) ^ (958 * e₁ - 1445) := by
          rw [← pow_add]; congr 1; omega
        have h1 : (q₁ : ℝ) ^ 481 * (q₁ : ℝ) ^ (958 * e₁ - 1445) <
            (q₁ : ℝ) ^ 481 * K (1 / (480 : ℝ)) ^ 1441 := by
          calc (q₁ : ℝ) ^ 481 * (q₁ : ℝ) ^ (958 * e₁ - 1445)
              = (q₁ : ℝ) ^ (958 * e₁ - 964) := hsp.symm
            _ < K (1 / (480 : ℝ)) ^ 1441 * (q₂ : ℝ) ^ 962 := hcore_q1
            _ < K (1 / (480 : ℝ)) ^ 1441 * (q₁ : ℝ) ^ 481 := by gcongr
            _ = (q₁ : ℝ) ^ 481 * K (1 / (480 : ℝ)) ^ 1441 := by ring
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      have h235 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 235 < K (1 / (480 : ℝ)) ^ 1441 := by
        calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 235 = (q₁ : ℝ) ^ (235 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
          _ ≤ (q₁ : ℝ) ^ (958 * e₁ - 1445) := pow_le_pow_right₀ hq1_ge1 (by omega)
          _ < K (1 / (480 : ℝ)) ^ 1441 := hcancel
      have hq1e7 : ((q₁ ^ e₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 7 :=
        lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 235) h235 (by decide)
      have hq2_7 : (q₂ : ℝ) < K (1 / (480 : ℝ)) ^ 7 := by
        have h1 : (q₂ : ℝ) < (q₁ : ℝ) := by
          have : q₂ < q₁ := by rw [pow_one] at hphi3_eq; omega
          exact_mod_cast this
        have h2 : (q₁ : ℝ) ≤ ((q₁ ^ e₁ : ℕ) : ℝ) := by exact_mod_cast (Nat.le_self_pow (by omega : e₁ ≠ 0) q₁)
        exact lt_trans (lt_of_lt_of_le h1 h2) hq1e7
      exact hq0_of_q1e 7 7 hq1e7 hq2_7 (by decide)
    · -- I.2: `e₂ = 1, 3 ≤ c`
      have hq2_5 := (phi3_odd_prime_pow_ge_three_n480_e1o3 K hABC hq₂_p hq₁_p hq₂_odd hc3 hphi3_eq).2
      have h476 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 < K (1 / (480 : ℝ)) ^ 6251 := by
        calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 = (q₁ : ℝ) ^ (476 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
          _ ≤ (q₁ : ℝ) ^ (958 * e₁ - 964) := pow_le_pow_right₀ hq1_ge1 (by omega)
          _ < K (1 / (480 : ℝ)) ^ 1441 * (q₂ : ℝ) ^ 962 := hcore_q1
          _ < K (1 / (480 : ℝ)) ^ 1441 * (K (1 / (480 : ℝ)) ^ 5) ^ 962 := by gcongr
          _ = K (1 / (480 : ℝ)) ^ 6251 := by rw [← pow_mul, ← pow_add]
      have hq1e14 : ((q₁ ^ e₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 14 :=
        lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 476) h476 (by decide)
      exact hq0_of_q1e 14 5 hq1e14 hq2_5 (by decide)
  · -- I.3: `2 ≤ e₂` ⇒ `q₂ ^ 1438 < K ^ 480 * q₁ ^ 481`
    have hq2_abc : (q₂ : ℝ) ^ 1438 < K (1 / (480 : ℝ)) ^ 480 * (q₁ : ℝ) ^ 481 := by
      have hrad : ∀ r : ℕ, r.Prime → r ∣ (q₂ - 1) * (1 * q₁ ^ c) * q₂ → r ∣ q₂ ^ 2 * q₁ := by
        intro r hr hd
        rw [one_mul] at hd
        rcases hr.dvd_mul.mp hd with h1 | hq2_d
        · rcases hr.dvd_mul.mp h1 with hsub | hq1c
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub q₂) q₁ |> fun _ ↦
              -- Use `R = (q₂ - 1) * q₂ * q₁ ≤ q₂^2 * q₁` below directly!
              False.elim (by exact trivial)
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1c) _
        · exact dvd_mul_of_dvd_left (dvd_pow_self q₂ (by decide)) _ |> fun hd2 ↦ dvd_trans hq2_d hd2
      -- Directly apply `abc_nat_pow_e1o3` with `R = q₂ ^ 2 * q₁`:
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂)
      rw [hσ2_c] at hgeom
      have hrad_le : radical (1 * ((q₂ - 1) * q₁ ^ c) * q₂ ^ (2 * e₂ + 1)) ≤ q₂ ^ 2 * q₁ := by
        have hpos : 0 < (q₂ - 1) * q₂ * q₁ := Nat.mul_pos (Nat.mul_pos (by have := hq₂_p.two_le; omega) hq₂_p.pos) hq₁_p.pos
        have hd1 : radical (1 * ((q₂ - 1) * q₁ ^ c) * q₂ ^ (2 * e₂ + 1)) ∣ (q₂ - 1) * q₂ * q₁ := by
          refine radical_dvd_of_prime_dvd_e1o3 hpos fun r hr hd ↦ ?_
          rw [one_mul] at hd
          rcases hr.dvd_mul.mp hd with h1 | hq2p
          · rcases hr.dvd_mul.mp h1 with hsub | hq1c
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _
            · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1c) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq2p) _) _
        calc radical (1 * ((q₂ - 1) * q₁ ^ c) * q₂ ^ (2 * e₂ + 1))
            ≤ (q₂ - 1) * q₂ * q₁ := Nat.le_of_dvd hpos hd1
          _ ≤ q₂ * q₂ * q₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
          _ = q₂ ^ 2 * q₁ := by ring
      have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
        (Nat.mul_pos (by have := hq₂_p.two_le; omega) (pow_pos hq₁_p.pos c)) hgeom
        (Nat.coprime_one_left _) hrad_le (by decide)
      have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_p.pos
      have h2400 : (q₂ : ℝ) ^ 962 * (q₂ : ℝ) ^ 1438 <
          (q₂ : ℝ) ^ 962 * (K (1 / (480 : ℝ)) ^ 480 * (q₁ : ℝ) ^ 481) := by
        calc (q₂ : ℝ) ^ 962 * (q₂ : ℝ) ^ 1438 = (q₂ : ℝ) ^ 2400 := by rw [← pow_add]
          _ ≤ (q₂ : ℝ) ^ (480 * (2 * e₂ + 1)) := pow_le_pow_right₀ hq2_ge1 (by omega)
          _ = ((q₂ ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 := by push_cast; rw [← pow_mul, mul_comm]
          _ < K (1 / (480 : ℝ)) ^ 480 * ((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 481 := habc
          _ = (q₂ : ℝ) ^ 962 * (K (1 / (480 : ℝ)) ^ 480 * (q₁ : ℝ) ^ 481) := by
              push_cast; rw [mul_pow, ← pow_mul]; ring
      exact lt_of_mul_lt_mul_left h2400 (by positivity)
    -- Combine `hcore_q1 ^ 1438` and `hq2_abc ^ 962`
    have hcomb : (q₁ : ℝ) ^ (1377604 * e₁ - 1848954) < K (1 / (480 : ℝ)) ^ 2533918 := by
      have h1 := pow_lt_pow_left₀ hcore_q1 (by positivity) (by decide : 1438 ≠ 0)
      have h2 := pow_lt_pow_left₀ hq2_abc (by positivity) (by decide : 962 ≠ 0)
      have h3 : (q₁ : ℝ) ^ (1438 * (958 * e₁ - 964)) <
          K (1 / (480 : ℝ)) ^ 2533918 * (q₁ : ℝ) ^ 462722 := by
        calc (q₁ : ℝ) ^ (1438 * (958 * e₁ - 964))
            = ((q₁ : ℝ) ^ (958 * e₁ - 964)) ^ 1438 := by rw [← pow_mul, mul_comm]
          _ < (K (1 / (480 : ℝ)) ^ 1441 * (q₂ : ℝ) ^ 962) ^ 1438 := h1
          _ = K (1 / (480 : ℝ)) ^ 2072158 * ((q₂ : ℝ) ^ 1438) ^ 962 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 962 1438]
          _ < K (1 / (480 : ℝ)) ^ 2072158 * (K (1 / (480 : ℝ)) ^ 480 * (q₁ : ℝ) ^ 481) ^ 962 := by gcongr
          _ = K (1 / (480 : ℝ)) ^ 2533918 * (q₁ : ℝ) ^ 462722 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
      have hsp : (q₁ : ℝ) ^ (1438 * (958 * e₁ - 964)) =
          (q₁ : ℝ) ^ 462722 * (q₁ : ℝ) ^ (1377604 * e₁ - 1848954) := by
        rw [← pow_add]; congr 1; omega
      rw [hsp, mul_comm (K (1 / (480 : ℝ)) ^ 2533918)] at h3
      exact lt_of_mul_lt_mul_left h3 (by positivity)
    have hcoeff : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 453127 < K (1 / (480 : ℝ)) ^ 2533918 := by
      calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 453127 = (q₁ : ℝ) ^ (453127 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
        _ ≤ (q₁ : ℝ) ^ (1377604 * e₁ - 1848954) := pow_le_pow_right₀ hq1_ge1 (by omega)
        _ < K (1 / (480 : ℝ)) ^ 2533918 := hcomb
    have hq1e6 : ((q₁ ^ e₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 6 :=
      lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 453127) hcoeff (by decide)
    have hq1_6 : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 6 :=
      lt_of_le_of_lt (by exact_mod_cast (Nat.le_self_pow (by omega : e₁ ≠ 0) q₁)) hq1e6
    have hq2_3 : (q₂ : ℝ) < K (1 / (480 : ℝ)) ^ 3 := by
      have h1438 : (q₂ : ℝ) ^ 1438 < K (1 / (480 : ℝ)) ^ 3366 := by
        calc (q₂ : ℝ) ^ 1438 < K (1 / (480 : ℝ)) ^ 480 * (q₁ : ℝ) ^ 481 := hq2_abc
          _ < K (1 / (480 : ℝ)) ^ 480 * (K (1 / (480 : ℝ)) ^ 6) ^ 481 := by gcongr
          _ = K (1 / (480 : ℝ)) ^ 3366 := by rw [← pow_mul, ← pow_add]
      exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 1438) h1438 (by decide)
    exact hq0_of_q1e 6 3 hq1e6 hq2_3 (by decide)

/-- **[Bloc 2 — Thm 4 (`Case II` — scission `1 + 1` sur `{q₁, q₂}` à `N = 480`, `EffectiveABC` seul)]** :
Valable pour **TOUT `g ≥ 1`** dès `2 ≤ e₁` et `2 ≤ e₂` :
`(radical P.index : ℝ) < K (1 / 480) ^ 61`. -/
theorem alpha_one_omega_three_split_on_index_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ q₂ : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, q₂})
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (he1 : 2 ≤ P.m.factorization q₁) (he2 : 2 ≤ P.m.factorization q₂)
    (hv1 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1)
    (hv2 : (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀ = 1) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 61 := by
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K (1 / (480 : ℝ)) := by linarith
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hq₂_m : q₂ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₂_p, hq₂_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hrad_eq : radical P.index = q₀ * q₁ * q₂ := by
    unfold radical; rw [hpf, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring
  -- Helper proving the symmetric ordered case `(q₁ - 1) * q₂^b₁ ≤ (q₂ - 1) * q₁^b₂`
  have hordered : ∀ (a₁ a₂ ea eb ba bb : ℕ),
      a₁.Prime → a₂.Prime → a₁ ≠ a₂ → q₀ ≠ a₁ → q₀ ≠ a₂ →
      2 ≤ ea → 2 ≤ eb → ba ≤ 2 * eb → bb ≤ 2 * ea →
      σ 1 (a₁ ^ (2 * ea)) = q₀ * a₂ ^ ba →
      σ 1 (a₂ ^ (2 * eb)) = q₀ * a₁ ^ bb →
      (a₁ - 1) * a₂ ^ ba ≤ (a₂ - 1) * a₁ ^ bb →
      (q₀ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ) < K (1 / (480 : ℝ)) ^ 61 := by
    intro a₁ a₂ ea eb ba bb ha₁ ha₂ hne12' _ _ hea heb _ hbb hσ₁ hσ₂ hord
    -- Step 1: `(ELIM-A)` at N = 480
    have helim := goormaghtigh_two_prime_elim_e1o3 K hABC 480 (by decide)
      hq₀_p ha₁ ha₂ hne12' (by omega) hbb hσ₁ hσ₂ hord
    -- Step 2: `(ABC2)` on `1 + (a₂ - 1)*(q₀ * a₁^bb) = a₂^(2*eb + 1)` at N = 480
    have habc2 : (a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2) <
        K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (a₁ : ℝ) ^ 481 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow ha₂ (2 * eb)
      rw [hσ₂] at hgeom
      have hrad_le : radical (1 * ((a₂ - 1) * (q₀ * a₁ ^ bb)) * a₂ ^ (2 * eb + 1)) ≤ a₂ ^ 2 * q₀ * a₁ := by
        have hpos : 0 < (a₂ - 1) * a₂ * q₀ * a₁ :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := ha₂.two_le; omega) ha₂.pos) hq₀_p.pos) ha₁.pos
        have hd1 : radical (1 * ((a₂ - 1) * (q₀ * a₁ ^ bb)) * a₂ ^ (2 * eb + 1)) ∣ (a₂ - 1) * a₂ * q₀ * a₁ := by
          refine radical_dvd_of_prime_dvd_e1o3 hpos fun r hr hd ↦ ?_
          rw [one_mul] at hd
          rcases hr.dvd_mul.mp hd with h1 | ha2p
          · rcases hr.dvd_mul.mp h1 with hsub | hq0a1
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _
            · rcases hr.dvd_mul.mp hq0a1 with hq0d | ha1p
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq0d _) _
              · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow ha1p) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow ha2p) _) _) _
        calc radical (1 * ((a₂ - 1) * (q₀ * a₁ ^ bb)) * a₂ ^ (2 * eb + 1))
            ≤ (a₂ - 1) * a₂ * q₀ * a₁ := Nat.le_of_dvd hpos hd1
          _ ≤ a₂ * a₂ * q₀ * a₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)))
          _ = a₂ ^ 2 * q₀ * a₁ := by ring
      have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
        (Nat.mul_pos (by have := ha₂.two_le; omega) (Nat.mul_pos hq₀_p.pos (pow_pos ha₁.pos bb)))
        hgeom (Nat.coprime_one_left _) hrad_le (by decide)
      have hsp : (a₂ : ℝ) ^ (480 * (2 * eb + 1)) = (a₂ : ℝ) ^ 962 * (a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2) := by
        rw [← pow_add]; congr 1; omega
      have h1 : (a₂ : ℝ) ^ 962 * (a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2) <
          (a₂ : ℝ) ^ 962 * (K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (a₁ : ℝ) ^ 481) := by
        calc (a₂ : ℝ) ^ 962 * (a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2)
            = ((a₂ ^ (2 * eb + 1) : ℕ) : ℝ) ^ 480 := by rw [← hsp]; push_cast; rw [← pow_mul, mul_comm]
          _ < K (1 / (480 : ℝ)) ^ 480 * ((a₂ ^ 2 * q₀ * a₁ : ℕ) : ℝ) ^ 481 := habc
          _ = (a₂ : ℝ) ^ 962 * (K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (a₁ : ℝ) ^ 481) := by
              push_cast; rw [mul_pow, mul_pow, ← pow_mul]; ring
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    -- Step 3: Core solver given `(ea_m, eb_m, ba_m)` with explicit ceilings `(c2, c1, c0)`
    have hsolve : ∀ (ea_m eb_m ba_m c2 c1 c0 : ℕ),
        ea_m ≤ ea → eb_m ≤ eb → ba_m ≤ ba →
        let A2 := 479 * (480 * (2 * eb_m - 1) - 2 + 481 * ba_m) - 481 * 963
        let B1 := 481 * 961
        let D1 := 2 * ea_m * 479 - 482
        let C2 := 963
        0 < D1 → B1 * C2 < A2 * D1 →
        460800 * D1 + 480 * B1 ≤ c2 * (A2 * D1 - B1 * C2) →
        480 + C2 * c2 ≤ c1 * D1 →
        480 + 482 * c1 + 963 * c2 ≤ c0 * 479 →
        c0 + c1 + c2 ≤ 61 →
        (q₀ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ) < K (1 / (480 : ℝ)) ^ 61 := by
      intro ea_m eb_m ba_m c2 c1 c0 hea_m heb_m hba_m A2 B1 D1 C2 hD1_pos hdet hc2 hc1 hc0 hsum
      have ha1_ge1 : (1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁.pos
      have ha2_ge1 : (1 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha₂.pos
      -- Bound `a₁^D1 < K^480 * a₂^963` from `helim` and `a₁^(2*ea_m) ≤ a₁^(2*ea) < q₀ * a₂^ba`
      have ha1_D1 : (a₁ : ℝ) ^ D1 < K (1 / (480 : ℝ)) ^ 480 * (a₂ : ℝ) ^ 963 := by
        have hlt_s : (a₁ : ℝ) ^ (2 * ea_m) < ((q₀ * a₂ ^ ba : ℕ) : ℝ) := by
          have : a₁ ^ (2 * ea_m) < q₀ * a₂ ^ ba :=
            lt_of_le_of_lt (Nat.pow_le_pow_right ha₁.pos (by omega)) (hσ₁ ▸ prime_pow_lt_sigma_e1o3 ha₁ (by omega))
          exact_mod_cast this
        have hp := lt_trans (pow_lt_pow_left₀ hlt_s (by positivity) (by decide : 479 ≠ 0)) helim
        have hsp : ((a₁ : ℝ) ^ (2 * ea_m)) ^ 479 = (a₁ : ℝ) ^ 482 * (a₁ : ℝ) ^ D1 := by
          rw [← pow_mul, ← pow_add]; congr 1; dsimp only [D1]; omega
        rw [hsp] at hp
        have hR : K (1 / (480 : ℝ)) ^ 480 * (a₁ : ℝ) ^ 482 * (a₂ : ℝ) ^ 963 =
            (a₁ : ℝ) ^ 482 * (K (1 / (480 : ℝ)) ^ 480 * (a₂ : ℝ) ^ 963) := by ring
        rw [hR] at hp
        exact lt_of_mul_lt_mul_left hp (by positivity)
      -- Eliminate `q₀` between `habc2 ^ 479` and `helim ^ 481`: `a₂^A2 < K^460800 * a₁^B1`
      have ha2_A2 : (a₂ : ℝ) ^ A2 < K (1 / (480 : ℝ)) ^ 460800 * (a₁ : ℝ) ^ B1 := by
        have h1 := pow_lt_pow_left₀ habc2 (by positivity) (by decide : 479 ≠ 0)
        have h2 := pow_lt_pow_left₀ helim (by positivity) (by decide : 481 ≠ 0)
        have hmul := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
        have hA2_le : 481 * 963 + A2 ≤ 479 * (480 * (2 * eb - 1) - 2) + 481 * 479 * ba := by
          have hba1 : 481 * 479 * ba_m ≤ 481 * 479 * ba := Nat.mul_le_mul_left _ hba_m
          have heb1 : 480 * (2 * eb_m - 1) - 2 ≤ 480 * (2 * eb - 1) - 2 := by omega
          have hA2_def : 481 * 963 + A2 = 479 * (480 * (2 * eb_m - 1) - 2 + 481 * ba_m) := by
            dsimp only [A2]; omega
          nlinarith
        have hL_le : ((q₀ : ℝ) ^ (481 * 479) * (a₂ : ℝ) ^ (481 * 963)) * (a₂ : ℝ) ^ A2 ≤
            ((a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2)) ^ 479 * (((q₀ * a₂ ^ ba : ℕ) : ℝ) ^ 479) ^ 481 := by
          push_cast
          have hrew : ((a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2)) ^ 479 * (((q₀ : ℝ) * (a₂ : ℝ) ^ ba) ^ 479) ^ 481 =
              (q₀ : ℝ) ^ (481 * 479) * (a₂ : ℝ) ^ (479 * (480 * (2 * eb - 1) - 2) + 481 * 479 * ba) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
            have : (a₂ : ℝ) ^ ((480 * (2 * eb - 1) - 2) * 479) * (a₂ : ℝ) ^ (ba * 479 * 481) =
                (a₂ : ℝ) ^ (479 * (480 * (2 * eb - 1) - 2) + 481 * 479 * ba) := by
              rw [← pow_add]; congr 1; ring
            calc (a₂ : ℝ) ^ ((480 * (2 * eb - 1) - 2) * 479) * ((q₀ : ℝ) ^ (479 * 481) * (a₂ : ℝ) ^ (ba * 479 * 481))
                = (q₀ : ℝ) ^ (479 * 481) * ((a₂ : ℝ) ^ ((480 * (2 * eb - 1) - 2) * 479) * (a₂ : ℝ) ^ (ba * 479 * 481)) := by ring
              _ = (q₀ : ℝ) ^ (481 * 479) * (a₂ : ℝ) ^ (479 * (480 * (2 * eb - 1) - 2) + 481 * 479 * ba) := by
                  rw [this, mul_comm 479 481]
          rw [hrew, mul_assoc, ← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha2_ge1 hA2_le) (by positivity)
        have hR_eq : (K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (a₁ : ℝ) ^ 481) ^ 479 *
              (K (1 / (480 : ℝ)) ^ 480 * (a₁ : ℝ) ^ 482 * (a₂ : ℝ) ^ 963) ^ 481 =
            ((q₀ : ℝ) ^ (481 * 479) * (a₂ : ℝ) ^ (481 * 963)) *
              (K (1 / (480 : ℝ)) ^ 460800 * (a₁ : ℝ) ^ B1) := by
          dsimp only [B1]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            ← pow_mul, ← pow_mul, ← pow_mul]
          have hK : K (1 / (480 : ℝ)) ^ (480 * 479) * K (1 / (480 : ℝ)) ^ (480 * 481) =
              K (1 / (480 : ℝ)) ^ 460800 := by rw [← pow_add]
          have ha1 : (a₁ : ℝ) ^ (481 * 479) * (a₁ : ℝ) ^ (482 * 481) = (a₁ : ℝ) ^ (481 * 961) := by
            rw [← pow_add]
          calc K (1 / (480 : ℝ)) ^ (480 * 479) * (q₀ : ℝ) ^ (481 * 479) * (a₁ : ℝ) ^ (481 * 479) *
                (K (1 / (480 : ℝ)) ^ (480 * 481) * (a₁ : ℝ) ^ (482 * 481) * (a₂ : ℝ) ^ (963 * 481))
              = (q₀ : ℝ) ^ (481 * 479) * (a₂ : ℝ) ^ (963 * 481) *
                ((K (1 / (480 : ℝ)) ^ (480 * 479) * K (1 / (480 : ℝ)) ^ (480 * 481)) *
                ((a₁ : ℝ) ^ (481 * 479) * (a₁ : ℝ) ^ (482 * 481))) := by ring
            _ = ((q₀ : ℝ) ^ (481 * 479) * (a₂ : ℝ) ^ (481 * 963)) *
                (K (1 / (480 : ℝ)) ^ 460800 * (a₁ : ℝ) ^ (481 * 961)) := by
                rw [hK, ha1, mul_comm 963 481]
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hL_le (hR_eq ▸ hmul)) (by positivity)
      -- Eliminate `a₁` between `ha2_A2 ^ D1` and `ha1_D1 ^ B1`:
      have ha2_c2 : (a₂ : ℝ) < K (1 / (480 : ℝ)) ^ c2 := by
        have h1 := pow_lt_pow_left₀ ha2_A2 (by positivity) hD1_pos.ne'
        have h2 := pow_lt_pow_left₀ ha1_D1 (by positivity) (by decide : B1 ≠ 0)
        have h3 : (a₂ : ℝ) ^ (A2 * D1) < K (1 / (480 : ℝ)) ^ (460800 * D1 + 480 * B1) * (a₂ : ℝ) ^ (B1 * C2) := by
          calc (a₂ : ℝ) ^ (A2 * D1) = ((a₂ : ℝ) ^ A2) ^ D1 := by rw [← pow_mul]
            _ < (K (1 / (480 : ℝ)) ^ 460800 * (a₁ : ℝ) ^ B1) ^ D1 := h1
            _ = K (1 / (480 : ℝ)) ^ (460800 * D1) * ((a₁ : ℝ) ^ D1) ^ B1 := by
                rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm B1 D1]
            _ < K (1 / (480 : ℝ)) ^ (460800 * D1) * (K (1 / (480 : ℝ)) ^ 480 * (a₂ : ℝ) ^ 963) ^ B1 := by gcongr
            _ = K (1 / (480 : ℝ)) ^ (460800 * D1 + 480 * B1) * (a₂ : ℝ) ^ (B1 * C2) := by
                dsimp only [C2]; rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add, mul_comm 963 B1]
        have hsp : (a₂ : ℝ) ^ (A2 * D1) = (a₂ : ℝ) ^ (B1 * C2) * (a₂ : ℝ) ^ (A2 * D1 - B1 * C2) := by
          rw [← pow_add]; congr 1; omega
        rw [hsp, mul_comm (K (1 / (480 : ℝ)) ^ (460800 * D1 + 480 * B1))] at h3
        have hlt := lt_of_mul_lt_mul_left h3 (by positivity)
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by omega) hlt hc2
      have ha1_c1 : (a₁ : ℝ) < K (1 / (480 : ℝ)) ^ c1 := by
        have h1 : (a₁ : ℝ) ^ D1 < K (1 / (480 : ℝ)) ^ (480 + C2 * c2) := by
          calc (a₁ : ℝ) ^ D1 < K (1 / (480 : ℝ)) ^ 480 * (a₂ : ℝ) ^ 963 := ha1_D1
            _ < K (1 / (480 : ℝ)) ^ 480 * (K (1 / (480 : ℝ)) ^ c2) ^ 963 := by gcongr
            _ = K (1 / (480 : ℝ)) ^ (480 + C2 * c2) := by dsimp only [C2]; rw [← pow_mul, ← pow_add, mul_comm c2 963]
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 hD1_pos h1 hc1
      have hq0_c0 : (q₀ : ℝ) < K (1 / (480 : ℝ)) ^ c0 := by
        have h1 : (q₀ : ℝ) ^ 479 < K (1 / (480 : ℝ)) ^ (480 + 482 * c1 + 963 * c2) := by
          calc (q₀ : ℝ) ^ 479 ≤ ((q₀ : ℝ) * (a₂ : ℝ) ^ ba) ^ 479 := by
                rw [mul_pow]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ ha2_ge1))
            _ = ((q₀ * a₂ ^ ba : ℕ) : ℝ) ^ 479 := by push_cast; rfl
            _ < K (1 / (480 : ℝ)) ^ 480 * (a₁ : ℝ) ^ 482 * (a₂ : ℝ) ^ 963 := helim
            _ < K (1 / (480 : ℝ)) ^ 480 * (K (1 / (480 : ℝ)) ^ c1) ^ 482 * (K (1 / (480 : ℝ)) ^ c2) ^ 963 := by
                gcongr
            _ = K (1 / (480 : ℝ)) ^ (480 + 482 * c1 + 963 * c2) := by
                rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_comm c1 482, mul_comm c2 963]
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 479) h1 hc0
      calc (q₀ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ)
          < K (1 / (480 : ℝ)) ^ c0 * K (1 / (480 : ℝ)) ^ c1 * K (1 / (480 : ℝ)) ^ c2 := by
            exact mul_lt_mul'' (mul_lt_mul'' hq0_c0 ha1_c1 (by positivity) (by positivity)) ha2_c2
              (by positivity) (by positivity)
        _ = K (1 / (480 : ℝ)) ^ (c0 + c1 + c2) := by rw [← pow_add, ← pow_add]
        _ ≤ K (1 / (480 : ℝ)) ^ 61 := pow_le_pow_right₀ hK1 hsum
    -- 4 exhaustive subcases on `(ea, eb, ba)`
    rcases (by omega : 3 ≤ eb ∨ (eb = 2 ∧ 1 ≤ ba) ∨ (eb = 2 ∧ ba = 0 ∧ 3 ≤ ea) ∨ (eb = 2 ∧ ba = 0 ∧ ea = 2)) with
        heb3 | ⟨_, hba1⟩ | ⟨_, _, hea3⟩ | ⟨rfl, rfl, rfl⟩
    · exact hsolve 2 3 0 2 2 8 hea heb3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hsolve 2 2 1 5 4 16 hea heb hba1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hsolve 3 2 0 15 7 39 hea3 heb (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- Pure-Nat kill of `ea = 2, eb = 2, ba = 0`!
      exfalso
      rw [pow_zero, mul_one] at hσ₁
      have hphi5_1 : σ 1 (a₁ ^ 4) = a₁ ^ 4 + a₁ ^ 3 + a₁ ^ 2 + a₁ + 1 := by
        rw [sigma_one_prime_pow ha₁]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hphi5_2 : σ 1 (a₂ ^ 4) = a₂ ^ 4 + a₂ ^ 3 + a₂ ^ 2 + a₂ + 1 := by
        rw [sigma_one_prime_pow ha₂]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      rcases (by omega : bb = 0 ∨ 1 ≤ bb) with rfl | hbb1
      · rw [pow_zero, mul_one] at hσ₂
        have heq_f : a₁ ^ 4 + a₁ ^ 3 + a₁ ^ 2 + a₁ + 1 = a₂ ^ 4 + a₂ ^ 3 + a₂ ^ 2 + a₂ + 1 := by
          rw [← hphi5_1, ← hphi5_2, hσ₁, hσ₂]
        rcases lt_or_gt_of_ne hne12' with hlt | hgt
        · have h1 : a₁ ^ 4 < a₂ ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
          have h2 : a₁ ^ 3 < a₂ ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
          have h3 : a₁ ^ 2 < a₂ ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
          omega
        · have h1 : a₂ ^ 4 < a₁ ^ 4 := Nat.pow_lt_pow_left hgt (by decide)
          have h2 : a₂ ^ 3 < a₁ ^ 3 := Nat.pow_lt_pow_left hgt (by decide)
          have h3 : a₂ ^ 2 < a₁ ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
          omega
      · have ha1_dvd : a₁ ∣ a₂ ^ 4 + a₂ ^ 3 + a₂ ^ 2 + a₂ + 1 := by
          rw [← hphi5_2, hσ₂]; exact dvd_mul_of_dvd_right (dvd_pow_self a₁ (by omega)) _
        rcases cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.1 a₁ a₂ ha₁ ha1_dvd with rfl | hmod5
        · rw [hphi5_1] at hσ₁
          have h781 : q₀ = 781 := by omega
          rw [h781] at hq₀_p
          exact absurd hq₀_p (by norm_num)
        · have h5dvd : 5 ∣ q₀ := by
            rw [← hσ₁, hphi5_1]
            have hm : ∀ k : ℕ, a₁ ^ k % 5 = 1 := by
              intro k; induction k with
              | zero => decide
              | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hmod5]
            apply Nat.dvd_of_mod_eq_zero
            calc (a₁ ^ 4 + a₁ ^ 3 + a₁ ^ 2 + a₁ + 1) % 5
                = (a₁ ^ 4 % 5 + a₁ ^ 3 % 5 + a₁ ^ 2 % 5 + a₁ % 5 + 1) % 5 := by
                  simp only [Nat.add_mod, Nat.mod_mod]
              _ = 0 := by rw [hm 4, hm 3, hm 2, hm 1]
          have hq0_5 : q₀ = 5 := (hq₀_p.eq_one_or_self_of_dvd 5 h5dvd).resolve_left (by decide) |>.symm
          have hge16 : 16 < q₀ := by
            rw [← hσ₁, hphi5_1]
            have : 2 ≤ a₁ := ha₁.two_le
            have : 16 ≤ a₁ ^ 4 := by
              calc 16 = 2 ^ 4 := by decide
                _ ≤ a₁ ^ 4 := Nat.pow_le_pow_left this 4
            omega
          omega
  -- Express `σ(q₁^(2e₁)) = q₀ * q₂^b₁` and `σ(q₂^(2e₂)) = q₀ * q₁^b₂`
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₂_m hne02.symm
  have hsub1 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).primeFactors ⊆ {q₀, q₁, q₂} := fun r hr ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, dvd_trans (Nat.dvd_of_mem_primeFactors hr) hσ1_dvd, (index_pos_e1o3 P).ne'⟩
  have hsub2 : (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).primeFactors ⊆ {q₀, q₁, q₂} := fun r hr ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, dvd_trans (Nat.dvd_of_mem_primeFactors hr) hσ2_dvd, (index_pos_e1o3 P).ne'⟩
  have hσ1_eq := sigma_prime_pow_eq_three_primes_e1o3 hq₀_p hq₁_p hq₂_p hne01 hne02 hne12
    (sigma_pp_pos_e1o3 hq₁_p _) hsub1
  have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hq₀_p hq₁_p hq₂_p hne01 hne02 hne12
    (sigma_pp_pos_e1o3 hq₂_p _) hsub2
  have hq1_0 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₁ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₁_p)
  have hq2_0 : (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₂ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₂_p)
  rw [hv1, pow_one, hq1_0, pow_zero, mul_one] at hσ1_eq
  rw [hv2, pow_one, hq2_0, pow_zero, mul_one] at hσ2_eq
  set b₁ := (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂
  set b₂ := (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁
  have hb1_le : b₁ ≤ 2 * P.m.factorization q₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hq₁_p _).ne' (index_pos_e1o3 P).ne').mpr hσ1_dvd q₂
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₂
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    omega
  have hb2_le : b₂ ≤ 2 * P.m.factorization q₁ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hq₂_p _).ne' (index_pos_e1o3 P).ne').mpr hσ2_dvd q₁
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₁
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    omega
  rw [hrad_eq]; push_cast
  rcases le_total ((q₁ - 1) * q₂ ^ b₁) ((q₂ - 1) * q₁ ^ b₂) with hle | hge
  · exact hordered q₁ q₂ _ _ b₁ b₂ hq₁_p hq₂_p hne12 hne01 hne02 he1 he2 hb1_le hb2_le hσ1_eq hσ2_eq hle
  · have h := hordered q₂ q₁ _ _ b₂ b₁ hq₂_p hq₁_p hne12.symm hne02 hne01 he2 he1 hb2_le hb1_le hσ2_eq hσ1_eq hge
    linarith

/-- **[Bloc 2 — Thm 5 (`Case III-A` — scission `1 + 1` sur `{q₁, r}` avec `2 ≤ c` à `N = 480`)]** :
Valable pour **TOUT `g ≥ 1`** dès `2 ≤ c`, `2 ≤ e₁`, `2 ≤ er` et `σ(r^(2*er)) < q₀^2` :
`(radical P.index : ℝ) < K (1 / 480) ^ 61`. -/
theorem alpha_one_omega_three_split_pure_v_ge_two_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ q₂ r : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, q₂})
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (hr_pure : r ∈ P.m.primeFactors \ P.index.primeFactors)
    (he1 : 2 ≤ P.m.factorization q₁) (her : 2 ≤ P.m.factorization r)
    (hv1 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1)
    (hv2 : (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀ = 0)
    (hvr : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1)
    (hσr_lt_q02 : σ 1 (r ^ (2 * P.m.factorization r)) < q₀ ^ 2)
    (hc2 : 2 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 61 := by
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K (1 / (480 : ℝ)) := by linarith
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
  have hr_nd : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hne0r : q₀ ≠ r := fun h ↦ hr_nd (by rw [← h, hpf]; simp)
  have hne1r : q₁ ≠ r := fun h ↦ hr_nd (by rw [← h]; exact hq₁_d)
  have hne2r : q₂ ≠ r := fun h ↦ hr_nd (by rw [← h]; exact hq₂_d)
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hq₂_m : q₂ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₂_p, hq₂_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hq₂_odd : Odd q₂ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_m) hm_n)
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set er := P.m.factorization r
  have he2 : 1 ≤ e₂ := (hq₂_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₂_m)
  -- Express `σ(q₁^(2e₁)) = q₀ * q₂^b₁`, `σ(q₂^(2e₂)) = q₁^c`, `σ(r^(2er)) = q₀ * q₁^ar * q₂^br`
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₂_m hne02.symm
  have hσr_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hr_m hne0r.symm
  have hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, q₁, q₂} := fun x hx p hp ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hx, (index_pos_e1o3 P).ne'⟩
  have hσ1_eq := sigma_prime_pow_eq_three_primes_e1o3 hq₀_p hq₁_p hq₂_p hne01 hne02 hne12
    (sigma_pp_pos_e1o3 hq₁_p _) (hsub_of _ hσ1_dvd)
  have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hq₀_p hq₁_p hq₂_p hne01 hne02 hne12
    (sigma_pp_pos_e1o3 hq₂_p _) (hsub_of _ hσ2_dvd)
  have hσr_eq := sigma_prime_pow_eq_three_primes_e1o3 hq₀_p hq₁_p hq₂_p hne01 hne02 hne12
    (sigma_pp_pos_e1o3 hr_p _) (hsub_of _ hσr_dvd)
  have hq1_0 : (σ 1 (q₁ ^ (2 * e₁))).factorization q₁ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₁_p)
  have hq2_0 : (σ 1 (q₂ ^ (2 * e₂))).factorization q₂ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₂_p)
  rw [hv1, pow_one, hq1_0, pow_zero, mul_one] at hσ1_eq
  rw [hv2, pow_zero, one_mul, hq2_0, pow_zero, mul_one] at hσ2_eq
  rw [hvr, pow_one] at hσr_eq
  set b₁ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
  set c := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
  set ar := (σ 1 (r ^ (2 * er))).factorization q₁
  set br := (σ 1 (r ^ (2 * er))).factorization q₂
  have hb1_le : b₁ ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hq₁_p _).ne' (index_pos_e1o3 P).ne').mpr hσ1_dvd q₂
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₂
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    omega
  -- Step 1: Uniform bounds `q₁ < K^4`, `q₂ < K^5`, `q₂^(2*e₂) < K^10` from `σ(q₂^(2e₂)) = q₁^c (2 ≤ c)`
  have hq12_bds : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 4 ∧ (q₂ : ℝ) < K (1 / (480 : ℝ)) ^ 5 ∧
      ((q₂ ^ (2 * e₂) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 10 := by
    rcases (by omega : e₂ = 1 ∨ 2 ≤ e₂) with he2_1 | he2_2
    · have hphi3 : q₂ ^ 2 + q₂ + 1 = q₁ ^ c := by
        have h := hσ2_eq
        rw [he2_1, mul_one, sigma_one_prime_pow hq₂_p] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
        linarith
      have hc_odd := (phi3_odd_prime_pow_ge_three_effective_abc K hABC hq₂_p hq₁_p hq₂_odd (by omega) hphi3).1.1
      have hc3 : 3 ≤ c := by have := Nat.odd_iff.mp hc_odd; omega
      obtain ⟨hq1c, hq2_5⟩ := phi3_odd_prime_pow_ge_three_n480_e1o3 K hABC hq₂_p hq₁_p hq₂_odd hc3 hphi3
      have hq1_4 : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 4 := by
        have h3 : (q₁ : ℝ) ^ 3 < K (1 / (480 : ℝ)) ^ 10 := by
          have hle : (q₁ : ℝ) ^ 3 ≤ ((q₁ ^ c : ℕ) : ℝ) := by
            exact_mod_cast (Nat.pow_le_pow_right hq₁_p.pos hc3)
          exact lt_of_le_of_lt hle hq1c
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 3) h3 (by decide)
      have hq2_2e : ((q₂ ^ (2 * e₂) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 10 := by
        rw [he2_1, mul_one]; push_cast
        calc (q₂ : ℝ) ^ 2 < (K (1 / (480 : ℝ)) ^ 5) ^ 2 := pow_lt_pow_left₀ hq2_5 (by positivity) (by decide)
          _ = K (1 / (480 : ℝ)) ^ 10 := by rw [← pow_mul]
      exact ⟨hq1_4, hq2_5, hq2_2e⟩
    · -- `2 ≤ e₂, 2 ≤ c`: square abc on `1 + (q₂ - 1)*q₁^c = q₂^(2*e₂ + 1)` using `q₁^2 ≤ q₁^c < 2*q₂^(2*e₂)`
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂)
      rw [hσ2_eq] at hgeom
      have hrad_le : radical (1 * ((q₂ - 1) * q₁ ^ c) * q₂ ^ (2 * e₂ + 1)) ≤ q₂ ^ 2 * q₁ := by
        have hpos : 0 < (q₂ - 1) * q₂ * q₁ := Nat.mul_pos (Nat.mul_pos (by have := hq₂_p.two_le; omega) hq₂_p.pos) hq₁_p.pos
        have hd1 : radical (1 * ((q₂ - 1) * q₁ ^ c) * q₂ ^ (2 * e₂ + 1)) ∣ (q₂ - 1) * q₂ * q₁ := by
          refine radical_dvd_of_prime_dvd_e1o3 hpos fun p hp hd ↦ ?_
          rw [one_mul] at hd
          rcases hp.dvd_mul.mp hd with h1 | hq2p
          · rcases hp.dvd_mul.mp h1 with hsub | hq1c
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _
            · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1c) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq2p) _) _
        calc radical (1 * ((q₂ - 1) * q₁ ^ c) * q₂ ^ (2 * e₂ + 1))
            ≤ (q₂ - 1) * q₂ * q₁ := Nat.le_of_dvd hpos hd1
          _ ≤ q₂ * q₂ * q₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
          _ = q₂ ^ 2 * q₁ := by ring
      have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
        (Nat.mul_pos (by have := hq₂_p.two_le; omega) (pow_pos hq₁_p.pos c)) hgeom
        (Nat.coprime_one_left _) hrad_le (by decide)
      have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
      have hq1_sq : (q₁ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ (2 * e₂) := by
        have h1 : q₁ ^ 2 < 2 * q₂ ^ (2 * e₂) :=
          lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos hc2) (hσ2_eq ▸ sigma_prime_pow_lt_two_pow_e1o3 hq₂_p)
        exact_mod_cast h1
      have hR2 : ((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ (2 * e₂ + 4) := by
        push_cast
        calc ((q₂ : ℝ) ^ 2 * (q₁ : ℝ)) ^ 2 = (q₂ : ℝ) ^ 4 * (q₁ : ℝ) ^ 2 := by ring
          _ < (q₂ : ℝ) ^ 4 * (2 * (q₂ : ℝ) ^ (2 * e₂)) := by gcongr
          _ = 2 * (q₂ : ℝ) ^ (2 * e₂ + 4) := by rw [pow_add]; ring
      have hstep : (q₂ : ℝ) ^ (962 * e₂ + 1924) * (q₂ : ℝ) ^ (958 * e₂ - 964) <
          (q₂ : ℝ) ^ (962 * e₂ + 1924) * K (1 / (480 : ℝ)) ^ 1441 := by
        have hL : (q₂ : ℝ) ^ (962 * e₂ + 1924) * (q₂ : ℝ) ^ (958 * e₂ - 964) =
            (((q₂ ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480) ^ 2 := by
          push_cast; rw [← pow_add, ← pow_mul, ← pow_mul]; congr 1; omega
        have h2K : (2 : ℝ) ^ 481 < K (1 / (480 : ℝ)) ^ 481 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
        rw [hL]
        calc (((q₂ ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480) ^ 2
            < (K (1 / (480 : ℝ)) ^ 480 * ((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 481) ^ 2 := hsq
          _ = K (1 / (480 : ℝ)) ^ 960 * (((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 2) ^ 481 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 481 2]
          _ < K (1 / (480 : ℝ)) ^ 960 * (2 * (q₂ : ℝ) ^ (2 * e₂ + 4)) ^ 481 := by gcongr
          _ = K (1 / (480 : ℝ)) ^ 960 * (2 : ℝ) ^ 481 * (q₂ : ℝ) ^ (962 * e₂ + 1924) := by
              rw [mul_pow, ← pow_mul, mul_assoc]; congr 2; congr 1; ring
          _ < K (1 / (480 : ℝ)) ^ 960 * K (1 / (480 : ℝ)) ^ 481 * (q₂ : ℝ) ^ (962 * e₂ + 1924) := by gcongr
          _ = (q₂ : ℝ) ^ (962 * e₂ + 1924) * K (1 / (480 : ℝ)) ^ 1441 := by
              rw [show (1441 : ℕ) = 960 + 481 by decide, pow_add]; ring
      have hq2_red := lt_of_mul_lt_mul_left hstep (by positivity)
      have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_p.pos
      have h238 : ((q₂ ^ (2 * e₂) : ℕ) : ℝ) ^ 238 < K (1 / (480 : ℝ)) ^ 1441 := by
        calc ((q₂ ^ (2 * e₂) : ℕ) : ℝ) ^ 238 = (q₂ : ℝ) ^ (476 * e₂) := by push_cast; rw [← pow_mul]; congr 1; ring
          _ ≤ (q₂ : ℝ) ^ (958 * e₂ - 964) := pow_le_pow_right₀ hq2_ge1 (by omega)
          _ < K (1 / (480 : ℝ)) ^ 1441 := hq2_red
      have hq2_2e7 : ((q₂ ^ (2 * e₂) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 7 :=
        lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 238) h238 (by decide)
      have hq1_4 : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 4 := by
        have hsq1 : (q₁ : ℝ) ^ 2 < K (1 / (480 : ℝ)) ^ 8 := by
          calc (q₁ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ (2 * e₂) := hq1_sq
            _ < K (1 / (480 : ℝ)) * K (1 / (480 : ℝ)) ^ 7 := by
                have h2K : (2 : ℝ) < K (1 / (480 : ℝ)) := by linarith
                have : (q₂ : ℝ) ^ (2 * e₂) < K (1 / (480 : ℝ)) ^ 7 := by simpa only [Nat.cast_pow] using hq2_2e7
                exact mul_lt_mul'' h2K this (by positivity) (by positivity)
            _ = K (1 / (480 : ℝ)) ^ 8 := by rw [← pow_succ']
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 2) hsq1 (by decide)
      have hq2_5 : (q₂ : ℝ) < K (1 / (480 : ℝ)) ^ 5 := by
        have hle : (q₂ : ℝ) ^ 4 ≤ ((q₂ ^ (2 * e₂) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pow_le_pow_right hq₂_p.pos (by omega : 4 ≤ 2 * e₂))
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 4) (lt_of_le_of_lt hle hq2_2e7) (by decide)
      exact ⟨hq1_4, hq2_5, lt_of_lt_of_le hq2_2e7 (pow_le_pow_right₀ hK1 (by decide))⟩
  obtain ⟨hq1_4, hq2_5, hq2_2e10⟩ := hq12_bds
  -- Step 2: Apply exact 3-prime Goormaghtigh elimination at N = 480!
  have helim := goormaghtigh_three_prime_elim_e1o3 K hABC 480 (by decide)
    hq₀_p hq₁_p hq₂_p hr_p hne1r hne12 hne2r hσ1_eq hσr_eq
  dsimp only at helim
  have hq0_52 : (q₀ : ℝ) < K (1 / (480 : ℝ)) ^ 52 := by
    rcases helim with ⟨_, hEA_old⟩ | ⟨hr_sub, hEB⟩
    · -- Case E-A: combine `(E_old)` and `(R)` at N = 480!
      have hlt_q0 : q₁ ^ ar * q₂ ^ br < q₀ := by
        have hmul : q₀ * (q₁ ^ ar * q₂ ^ br) < q₀ * q₀ := by
          calc q₀ * (q₁ ^ ar * q₂ ^ br) = σ 1 (r ^ (2 * er)) := by rw [hσr_eq]; ring
            _ < q₀ ^ 2 := hσr_lt_q02
            _ = q₀ * q₀ := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hE := hEA_old hlt_q0
      have hE_K : (q₀ : ℝ) ^ 479 < K (1 / (480 : ℝ)) ^ 4813 * (r : ℝ) ^ 963 := by
        calc (q₀ : ℝ) ^ 479
            < K (1 / (480 : ℝ)) ^ 480 * (r : ℝ) ^ 963 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481 := hE
          _ < K (1 / (480 : ℝ)) ^ 480 * (r : ℝ) ^ 963 * (K (1 / (480 : ℝ)) ^ 4) ^ 482 *
              (K (1 / (480 : ℝ)) ^ 5) ^ 481 := by gcongr
          _ = K (1 / (480 : ℝ)) ^ 4813 * (r : ℝ) ^ 963 := by
              rw [← pow_mul, ← pow_mul]; ring
      -- `(R)`: `r^1438 < K^4809 * q₀^481`
      have hR_K : (r : ℝ) ^ 1438 < K (1 / (480 : ℝ)) ^ 4809 * (q₀ : ℝ) ^ 481 := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er)
        rw [hσr_eq] at hgeom
        have hrad_le : radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1)) ≤
            r ^ 2 * q₀ * q₁ * q₂ := by
          have hpos : 0 < (r - 1) * r * q₀ * q₁ * q₂ :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hr_p.two_le; omega) hr_p.pos) hq₀_p.pos) hq₁_p.pos) hq₂_p.pos
          have hd1 : radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1)) ∣
              (r - 1) * r * q₀ * q₁ * q₂ := by
            refine radical_dvd_of_prime_dvd_e1o3 hpos fun p hp hd ↦ ?_
            rw [one_mul] at hd
            rcases hp.dvd_mul.mp hd with h1 | hrp
            · rcases hp.dvd_mul.mp h1 with hsub | hfac
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _) _
              · rcases hp.dvd_mul.mp hfac with h01 | h2p
                · rcases hp.dvd_mul.mp h01 with h0d | h1p
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h0d _) _) _
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h1p) _) _
                · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h2p) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hrp) _) _) _) _
          calc radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1))
              ≤ (r - 1) * r * q₀ * q₁ * q₂ := Nat.le_of_dvd hpos hd1
            _ ≤ r * r * q₀ * q₁ * q₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))))
            _ = r ^ 2 * q₀ * q₁ * q₂ := by ring
        have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
          (Nat.mul_pos (by have := hr_p.two_le; omega) (Nat.mul_pos (Nat.mul_pos hq₀_p.pos (pow_pos hq₁_p.pos ar)) (pow_pos hq₂_p.pos br)))
          hgeom (Nat.coprime_one_left _) hrad_le (by decide)
        have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_p.pos
        have h1 : (r : ℝ) ^ 962 * (r : ℝ) ^ 1438 <
            (r : ℝ) ^ 962 * (K (1 / (480 : ℝ)) ^ 4809 * (q₀ : ℝ) ^ 481) := by
          calc (r : ℝ) ^ 962 * (r : ℝ) ^ 1438 = (r : ℝ) ^ 2400 := by rw [← pow_add]
            _ ≤ (r : ℝ) ^ (480 * (2 * er + 1)) := pow_le_pow_right₀ hr_ge1 (by omega)
            _ = ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 := by push_cast; rw [← pow_mul, mul_comm]
            _ < K (1 / (480 : ℝ)) ^ 480 * ((r ^ 2 * q₀ * q₁ * q₂ : ℕ) : ℝ) ^ 481 := habc
            _ = (r : ℝ) ^ 962 * (K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * (q₂ : ℝ) ^ 481) := by
                push_cast; rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
            _ < (r : ℝ) ^ 962 * (K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 *
                (K (1 / (480 : ℝ)) ^ 4) ^ 481 * (K (1 / (480 : ℝ)) ^ 5) ^ 481) := by gcongr
            _ = (r : ℝ) ^ 962 * (K (1 / (480 : ℝ)) ^ 4809 * (q₀ : ℝ) ^ 481) := by
                rw [← pow_mul, ← pow_mul]; ring
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      -- Eliminate `r`: `q₀ ^ 225599 < K ^ 11552161`
      have hcomb : (q₀ : ℝ) ^ 225599 < K (1 / (480 : ℝ)) ^ 11552161 := by
        have h1 := pow_lt_pow_left₀ hE_K (by positivity) (by decide : 1438 ≠ 0)
        have h2 := pow_lt_pow_left₀ hR_K (by positivity) (by decide : 963 ≠ 0)
        have h3 : (q₀ : ℝ) ^ 463203 * (q₀ : ℝ) ^ 225599 <
            (q₀ : ℝ) ^ 463203 * K (1 / (480 : ℝ)) ^ 11552161 := by
          calc (q₀ : ℝ) ^ 463203 * (q₀ : ℝ) ^ 225599 = ((q₀ : ℝ) ^ 479) ^ 1438 := by rw [← pow_add, ← pow_mul]
            _ < (K (1 / (480 : ℝ)) ^ 4813 * (r : ℝ) ^ 963) ^ 1438 := h1
            _ = K (1 / (480 : ℝ)) ^ 6921094 * ((r : ℝ) ^ 1438) ^ 963 := by
                rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 963 1438]
            _ < K (1 / (480 : ℝ)) ^ 6921094 * (K (1 / (480 : ℝ)) ^ 4809 * (q₀ : ℝ) ^ 481) ^ 963 := by gcongr
            _ = (q₀ : ℝ) ^ 463203 * K (1 / (480 : ℝ)) ^ 11552161 := by
                rw [mul_pow, ← pow_mul, ← pow_mul]; ring
        exact lt_of_mul_lt_mul_left h3 (by positivity)
      exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 225599) hcomb (by decide)
    · -- Case E-B: `r - 1 < (q₁ - 1) * q₂^(b₁ - min b₁ br) ≤ (q₁ - 1) * q₂^(2*e₂) < K^14`
      have hb1p_le : b₁ - min b₁ br ≤ 2 * e₂ := by omega
      have hq2_b1p : ((q₂ ^ (b₁ - min b₁ br) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 10 := by
        have hle : ((q₂ ^ (b₁ - min b₁ br) : ℕ) : ℝ) ≤ ((q₂ ^ (2 * e₂) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pow_le_pow_right hq₂_p.pos hb1p_le)
        exact lt_of_le_of_lt hle hq2_2e10
      have hr_14 : (r : ℝ) < K (1 / (480 : ℝ)) ^ 14 := by
        have hr_le : r ≤ q₁ * q₂ ^ (b₁ - min b₁ br) := by
          have : 1 ≤ q₂ ^ (b₁ - min b₁ br) := pow_pos hq₂_p.pos _
          have : (q₁ - 1) * q₂ ^ (b₁ - min b₁ br) + 1 ≤ q₁ * q₂ ^ (b₁ - min b₁ br) := by
            have hq1_1 : 1 ≤ q₁ := hq₁_p.pos
            zify [hq1_1]; nlinarith
          omega
        calc (r : ℝ) ≤ (q₁ : ℝ) * ((q₂ ^ (b₁ - min b₁ br) : ℕ) : ℝ) := by exact_mod_cast hr_le
          _ < K (1 / (480 : ℝ)) ^ 4 * K (1 / (480 : ℝ)) ^ 10 :=
              mul_lt_mul'' hq1_4 hq2_b1p (by positivity) (by positivity)
          _ = K (1 / (480 : ℝ)) ^ 14 := by rw [← pow_add]
      have hq0_480 : (q₀ : ℝ) ^ 480 < K (1 / (480 : ℝ)) ^ 13495 := by
        have hq2_sp : (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) =
            ((q₂ ^ (b₁ - min b₁ br) : ℕ) : ℝ) * (q₂ : ℝ) ^ 481 := by
          push_cast; rw [pow_add]
        calc (q₀ : ℝ) ^ 480
            < K (1 / (480 : ℝ)) ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 *
              (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) := hEB
          _ = K (1 / (480 : ℝ)) ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 *
              ((q₂ ^ (b₁ - min b₁ br) : ℕ) : ℝ) * (q₂ : ℝ) ^ 481 := by rw [hq2_sp]; ring
          _ < K (1 / (480 : ℝ)) ^ 480 * (K (1 / (480 : ℝ)) ^ 14) ^ 482 *
              (K (1 / (480 : ℝ)) ^ 4) ^ 963 * K (1 / (480 : ℝ)) ^ 10 *
              (K (1 / (480 : ℝ)) ^ 5) ^ 481 := by gcongr
          _ = K (1 / (480 : ℝ)) ^ 13495 := by rw [← pow_mul, ← pow_mul, ← pow_mul]; ring
      have h29 : (q₀ : ℝ) < K (1 / (480 : ℝ)) ^ 29 :=
        lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 480) hq0_480 (by decide)
      exact lt_of_lt_of_le h29 (pow_le_pow_right₀ hK1 (by decide))
  have hrad_eq : radical P.index = q₀ * q₁ * q₂ := by
    unfold radical; rw [hpf, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring
  rw [hrad_eq]; push_cast
  calc (q₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)
      < K (1 / (480 : ℝ)) ^ 52 * K (1 / (480 : ℝ)) ^ 4 * K (1 / (480 : ℝ)) ^ 5 :=
        mul_lt_mul'' (mul_lt_mul'' hq0_52 hq1_4 (by positivity) (by positivity)) hq2_5
          (by positivity) (by positivity)
    _ = K (1 / (480 : ℝ)) ^ 61 := by rw [← pow_add, ← pow_add]

#print axioms alpha_one_e0_one_all_g_pure_v_val_sum_le_one
#print axioms cyclotomic_phi5_phi7_phi9_pure_nat_obstructions
#print axioms alpha_one_omega_three_case_I_n480_abc
#print axioms alpha_one_omega_three_split_on_index_n480_abc
#print axioms alpha_one_omega_three_split_pure_v_ge_two_n480_abc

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
