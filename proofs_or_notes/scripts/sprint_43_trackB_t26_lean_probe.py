#!/usr/bin/env python3
"""
Sprint 43 (Cycle 69) Track B — Full End-to-End Read-Only Lean v4.37.0 Probe for T26:
  `strategy/Strategy/Proofs/LockCEoOneOmegaThreeVoletAComplete.lean`
  (Blocs 0-4, ALL 9 public theorems + 9/9 `#print axioms` + `inferInstance` check!)

Pipes the complete candidate Lean module directly to:
  `lake env lean --stdin -DwarningAsError=true`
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

/-! ### Bloc 0 — Auxiliaires privés (`_e1o3`), algèbre de puissances symbolique (`IMP-04`)
et élimination exacte de Goormaghtigh (`G = D₀ * q₂^{g₂}`) -/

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

/-- Élimination symbolique sans évaluation de grands exposants (`IMP-04`) :
de `x ^ a < C₁ * y ^ b` et `y ^ d < C₂ * x ^ e` (`e * b ≤ a * d`), déduit
`x ^ (a * d - e * b) < C₁ ^ d * C₂ ^ b`. -/
private theorem real_pow_elim_two_e1o3 {x y C₁ C₂ : ℝ} {a b d e : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hd : 0 < d) (hb : 0 < b) (h1 : x ^ a < C₁ * y ^ b) (h2 : y ^ d < C₂ * x ^ e)
    (hle : e * b ≤ a * d) :
    x ^ (a * d - e * b) < C₁ ^ d * C₂ ^ b := by
  have h1d := pow_lt_pow_left₀ h1 (by positivity) hd.ne'
  have h2b := pow_lt_pow_left₀ h2 (by positivity) hb.ne'
  have h3 : x ^ (a * d) < C₁ ^ d * C₂ ^ b * x ^ (e * b) := by
    calc x ^ (a * d) = (x ^ a) ^ d := by rw [← pow_mul]
      _ < (C₁ * y ^ b) ^ d := h1d
      _ = C₁ ^ d * (y ^ d) ^ b := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b d]
      _ < C₁ ^ d * (C₂ * x ^ e) ^ b := mul_lt_mul_of_pos_left h2b (by positivity)
      _ = C₁ ^ d * C₂ ^ b * x ^ (e * b) := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hsp : x ^ (a * d) = x ^ (e * b) * x ^ (a * d - e * b) := by
    rw [← pow_add]; congr 1; omega
  rw [hsp, mul_comm (C₁ ^ d * C₂ ^ b)] at h3
  exact lt_of_mul_lt_mul_left h3 (by positivity)

/-- Substitution symbolique sans grands littéraux (`IMP-04`) :
de `x ^ E0 < K ^ EK * y ^ E1 * z ^ E2`, `y ^ a < x`, `z ^ b < y`, déduit
`x ^ (a * b * E0 - (b * E1 + E2)) < K ^ (a * b * EK)`. -/
private theorem real_pow_subst_three_e1o3 {x y z K : ℝ} {E0 EK E1 E2 a b : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hK : 0 < K)
    (ha : 0 < a) (hb : 0 < b)
    (hmain : x ^ E0 < K ^ EK * y ^ E1 * z ^ E2)
    (hyx : y ^ a < x) (hzy : z ^ b < y)
    (hle : b * E1 + E2 ≤ a * b * E0) :
    x ^ (a * b * E0 - (b * E1 + E2)) < K ^ (a * b * EK) := by
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  have hz_ab : z ^ (a * b) < x := by
    calc z ^ (a * b) = (z ^ b) ^ a := by rw [← pow_mul, mul_comm]
      _ < y ^ a := pow_lt_pow_left₀ hzy (by positivity) ha.ne'
      _ < x := hyx
  have h1 : x ^ (a * b * E0) < K ^ (a * b * EK) * x ^ (b * E1 + E2) := by
    have hp := pow_lt_pow_left₀ hmain (by positivity) hab_pos.ne'
    have hy_pow : (y ^ E1) ^ (a * b) ≤ x ^ (b * E1) := by
      have h : (y ^ a) ^ (b * E1) ≤ x ^ (b * E1) := pow_le_pow_left₀ (by positivity) hyx.le _
      simpa only [← pow_mul, show a * (b * E1) = E1 * (a * b) by ring] using h
    have hz_pow : (z ^ E2) ^ (a * b) ≤ x ^ E2 := by
      have h : (z ^ (a * b)) ^ E2 ≤ x ^ E2 := pow_le_pow_left₀ (by positivity) hz_ab.le _
      simpa only [← pow_mul, mul_comm (a * b) E2] using h
    calc x ^ (a * b * E0) = (x ^ E0) ^ (a * b) := by rw [← pow_mul, mul_comm]
      _ < (K ^ EK * y ^ E1 * z ^ E2) ^ (a * b) := hp
      _ = K ^ (a * b * EK) * ((y ^ E1) ^ (a * b) * (z ^ E2) ^ (a * b)) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm EK (a * b), mul_assoc]
      _ ≤ K ^ (a * b * EK) * (x ^ (b * E1) * x ^ E2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hy_pow hz_pow (by positivity) (by positivity)) (by positivity)
      _ = K ^ (a * b * EK) * x ^ (b * E1 + E2) := by rw [← pow_add]
  have hsp : x ^ (a * b * E0) = x ^ (b * E1 + E2) * x ^ (a * b * E0 - (b * E1 + E2)) := by
    rw [← pow_add]; congr 1; omega
  rw [hsp, mul_comm (K ^ (a * b * EK))] at h1
  exact lt_of_mul_lt_mul_left h1 (by positivity)

private theorem ten_lt_K_480_e1o3 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (10 : ℝ) < K (1 / (480 : ℝ)) := by
  simpa using (abc_witness_seven_and_ten_lt_K K hABC).2 480 (by decide)

private theorem exists_effective_abc_of_abc_e1o3 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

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
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (hx_pos : 0 < x) (hsub : x.primeFactors ⊆ {q₀, q₁, q₂}) :
    x = q₀ ^ x.factorization q₀ * q₁ ^ x.factorization q₁ * q₂ ^ x.factorization q₂ := by
  have hprod : (∏ p ∈ x.factorization.support, p ^ x.factorization p) = x := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hx_pos.ne'
  have hsupp : x.factorization.support ⊆ {q₀, q₁, q₂} := by rwa [Nat.support_factorization]
  have heq : (∏ p ∈ x.factorization.support, p ^ x.factorization p) =
      ∏ p ∈ ({q₀, q₁, q₂} : Finset ℕ), p ^ x.factorization p := by
    refine Finset.prod_subset hsupp fun p _ hp ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  rw [← hprod, heq, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring

/-- Élimination de Goormaghtigh à 2 premiers distincts (`q₁ ≠ q₂`). -/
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
    have hq1_T2 : q₁ ∣ T₂ := heq ▸ dvd_mul_of_dvd_right (dvd_pow_self q₁ (by omega)) _
    rcases hq₁.dvd_mul.mp hq1_T2 with h1 | h2
    · exact hq₁.not_dvd_one ((Nat.dvd_add_right h1).mp ((show (q₁ - 1) + 1 = q₁ by omega).symm ▸ dvd_rfl))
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
  have hu₁_pos : 0 < u₁ := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hu₁_eq; omega
  have hu₂_pos : 0 < u₂ := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hu₂_eq; omega
  have hcop_u : Nat.Coprime u₁ u₂ := by
    have h := Nat.gcd_div hD1 hD2
    rw [show Nat.gcd (q₁ - 1) (q₂ - 1) = D from rfl, Nat.div_self hD_pos] at h
    exact h
  set a := u₁ * q₂ ^ (2 * e₂ + 1 + b₁)
  set b := u₂ * q₁ ^ b₂ - u₁ * q₂ ^ b₁
  set c := u₂ * q₁ ^ (2 * e₁ + 1 + b₂)
  have ha_pos : 0 < a := Nat.mul_pos hu₁_pos (pow_pos hq₂.pos _)
  have hu1_lt_u2 : u₁ * q₂ ^ b₁ < u₂ * q₁ ^ b₂ := by
    have h1 : D * (u₁ * q₂ ^ b₁) < D * (u₂ * q₁ ^ b₂) := by
      have : D * (u₁ * q₂ ^ b₁) = U₂ := by dsimp only [U₂]; rw [← mul_assoc, hu₁_eq]
      have : D * (u₂ * q₁ ^ b₂) = U₁ := by dsimp only [U₁]; rw [← mul_assoc, hu₂_eq]
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hb_pos : 0 < b := by omega
  have habc : a + b = c := by
    have hDmul : D * (a + b) = D * c := by
      have hDa : D * a = T₂ := by dsimp only [a, T₂]; rw [← mul_assoc, hu₁_eq]
      have hDc : D * c = T₁ := by dsimp only [c, T₁]; rw [← mul_assoc, hu₂_eq]
      have hDb : D * b = U₁ - U₂ := by
        dsimp only [b, U₁, U₂]
        rw [Nat.mul_sub_left_distrib, ← mul_assoc, hu₂_eq, ← mul_assoc, hu₁_eq]
      rw [mul_add, hDa, hDb, hDc, hT₁_eq, hT₂_eq]; omega
    exact Nat.eq_of_mul_eq_mul_left hD_pos hDmul
  have hcop_ac : Nat.Coprime a c := by
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.Coprime.mul_right hcop_u (Nat.Coprime.pow_right _ ?_)
      have hcop1 : Nat.Coprime (q₁ - 1) q₁ := by
        rw [Nat.coprime_comm]
        exact (Nat.coprime_sub_self_right (by omega : 1 ≤ q₁)).mpr (Nat.coprime_one_left q₁)
      exact Nat.Coprime.coprime_dvd_left ⟨D, by rw [mul_comm]; exact hu₁_eq.symm⟩ hcop1
    · refine Nat.Coprime.mul_right (Nat.Coprime.pow_left _ ?_)
        (((Nat.coprime_primes hq₂ hq₁).mpr hne12.symm).pow _ _)
      have hcop2 : Nat.Coprime q₂ (q₂ - 1) :=
        (Nat.coprime_sub_self_right (by omega : 1 ≤ q₂)).mpr (Nat.coprime_one_left q₂)
      exact Nat.Coprime.coprime_dvd_right ⟨D, by rw [mul_comm]; exact hu₂_eq.symm⟩ hcop2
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
    calc radical (a * b * c) ≤ R0 := Nat.le_of_dvd hR0_pos hdvd_R0
      _ ≤ u₁ * u₂ * q₁ * q₂ * (u₂ * q₁ ^ b₂) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = u₁ * u₂ ^ 2 * q₁ * q₂ * q₁ ^ b₂ := by ring
  have habc_N := abc_nat_pow_e1o3 K hABC N ha_pos hb_pos habc hcop_ab hrad_le (by omega)
  have hc_gt : D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁ < c := by
    have hDc : D * c = Mbig + U₁ := by
      have : D * c = T₁ := by dsimp only [c, T₁]; rw [← mul_assoc, hu₂_eq]
      rw [this, hT₁_eq]
    have hMbig : Mbig = D * (D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁) := by
      dsimp only [Mbig]; rw [← hu₁_eq, ← hu₂_eq]; ring
    have hU1_pos : 0 < U₁ := Nat.mul_pos (by omega) (pow_pos hq₁.pos _)
    exact Nat.lt_of_mul_lt_mul_left (by omega : D * (D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁) < D * c)
  have h1 : ((D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁ : ℕ) : ℝ) ^ N <
      K (1 / (N : ℝ)) ^ N * ((u₁ * u₂ ^ 2 * q₁ * q₂ * q₁ ^ b₂ : ℕ) : ℝ) ^ (N + 1) :=
    lt_trans (pow_lt_pow_left₀ (by exact_mod_cast hc_gt) (by positivity) (by omega)) habc_N
  have hq1_b2_lt : q₁ ^ b₂ < q₀ * q₂ ^ b₁ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hq₁.pos hb₂) (hσ₁ ▸ prime_pow_lt_sigma_e1o3 hq₁ (by omega))
  have hDu1_lt : (D : ℝ) * (u₁ : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : D * u₁ < q₁)
  have hDu2_lt : (D : ℝ) * (u₂ : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : D * u₂ < q₂)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (by positivity))).1
  have h2 : ((D : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N <
      K (1 / (N : ℝ)) ^ N * ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) *
        (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂) := by
    set C : ℝ := ((u₁ : ℝ) * (u₂ : ℝ) * (q₁ : ℝ) ^ b₂) ^ N
    have hL : ((D * u₁ * u₂ * q₀ * q₁ ^ b₂ * q₂ ^ b₁ : ℕ) : ℝ) ^ N =
        C * ((D : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := by
      dsimp only [C]; push_cast; rw [← mul_pow]; congr 1; ring
    have hR : K (1 / (N : ℝ)) ^ N * ((u₁ * u₂ ^ 2 * q₁ * q₂ * q₁ ^ b₂ : ℕ) : ℝ) ^ (N + 1) =
        C * (K (1 / (N : ℝ)) ^ N * ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) *
          (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂)) := by
      dsimp only [C]; push_cast
      have hpow : ((u₁ : ℝ) * (u₂ : ℝ) ^ 2 * (q₁ : ℝ) * (q₂ : ℝ) * (q₁ : ℝ) ^ b₂) ^ (N + 1) =
          ((u₁ : ℝ) * (u₂ : ℝ) * (q₁ : ℝ) ^ b₂) ^ N *
          ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂) := by
        rw [pow_succ, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
        have hu2 : (u₂ : ℝ) ^ (2 * N) * (u₂ : ℝ) ^ 2 = (u₂ : ℝ) ^ N * (u₂ : ℝ) ^ (N + 2) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hq1 : (q₁ : ℝ) ^ N * (q₁ : ℝ) = (q₁ : ℝ) ^ (N + 1) := by rw [pow_succ]
        have hq2 : (q₂ : ℝ) ^ N * (q₂ : ℝ) = (q₂ : ℝ) ^ (N + 1) := by rw [pow_succ]
        calc (u₁ : ℝ) ^ N * (u₂ : ℝ) ^ (2 * N) * (q₁ : ℝ) ^ N * (q₂ : ℝ) ^ N * ((q₁ : ℝ) ^ b₂) ^ N *
              ((u₁ : ℝ) * (u₂ : ℝ) ^ 2 * (q₁ : ℝ) * (q₂ : ℝ) * (q₁ : ℝ) ^ b₂)
            = (u₁ : ℝ) ^ N * ((u₂ : ℝ) ^ (2 * N) * (u₂ : ℝ) ^ 2) * ((q₁ : ℝ) ^ N * (q₁ : ℝ)) *
              ((q₂ : ℝ) ^ N * (q₂ : ℝ)) * ((q₁ : ℝ) ^ b₂) ^ N * (u₁ : ℝ) * (q₁ : ℝ) ^ b₂ := by ring
          _ = (u₁ : ℝ) ^ N * ((u₂ : ℝ) ^ N * (u₂ : ℝ) ^ (N + 2)) * (q₁ : ℝ) ^ (N + 1) *
              (q₂ : ℝ) ^ (N + 1) * ((q₁ : ℝ) ^ b₂) ^ N * (u₁ : ℝ) * (q₁ : ℝ) ^ b₂ := by
              rw [hu2, hq1, hq2]
          _ = _ := by ring
      rw [hpow]; ring
    rw [hL, hR] at h1
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have h3 : ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N <
      K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ b₂) := by
    have hu_bound : (D : ℝ) ^ (N + 3) * ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2)) < (q₁ : ℝ) * (q₂ : ℝ) ^ (N + 2) := by
      have hrew : (D : ℝ) ^ (N + 3) * ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2)) =
          ((D : ℝ) * (u₁ : ℝ)) * ((D : ℝ) * (u₂ : ℝ)) ^ (N + 2) := by
        rw [mul_pow, show N + 3 = 1 + (N + 2) by omega, pow_add, pow_one]; ring
      rw [hrew]
      exact mul_lt_mul'' hDu1_lt (pow_lt_pow_left₀ hDu2_lt (by positivity) (by omega))
        (by positivity) (by positivity)
    have hmulD := mul_lt_mul_of_pos_left h2 (pow_pos (by positivity : (0 : ℝ) < (D : ℝ)) (N + 3))
    have hL3 : ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N ≤
        (D : ℝ) ^ (N + 3) * ((D : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := by
      have hrew : (D : ℝ) ^ (N + 3) * ((D : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N =
          (D : ℝ) ^ (2 * N + 3) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := by
        rw [mul_assoc (D : ℝ), mul_pow, ← mul_assoc, ← pow_add, show N + 3 + N = 2 * N + 3 by omega]
      rw [hrew]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD_ge1)
    have hR3 : (D : ℝ) ^ (N + 3) * (K (1 / (N : ℝ)) ^ N *
        ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂)) <
        K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ b₂) := by
      have hrew1 : (D : ℝ) ^ (N + 3) * (K (1 / (N : ℝ)) ^ N *
          ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂)) =
          (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂) *
          ((D : ℝ) ^ (N + 3) * ((u₁ : ℝ) * (u₂ : ℝ) ^ (N + 2))) := by ring
      have hrew2 : K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ b₂) =
          (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ b₂) *
          ((q₁ : ℝ) * (q₂ : ℝ) ^ (N + 2)) := by
        rw [show (N + 2 : ℕ) = (N + 1) + 1 by omega, pow_succ,
          show (2 * N + 3 : ℕ) = (N + 1) + (N + 2) by omega, pow_add]; ring
      rw [hrew1, hrew2]; exact mul_lt_mul_of_pos_left hu_bound (by positivity)
    exact lt_trans (lt_of_le_of_lt hL3 hmulD) hR3
  have h4 : ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ (N - 1) <
      ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3)) := by
    have hpow_split : ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ (N - 1) =
        ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := by rw [← pow_succ', show (N - 1) + 1 = N by omega]
    have hq1_r : (q₁ : ℝ) ^ b₂ < (q₀ : ℝ) * (q₂ : ℝ) ^ b₁ := by exact_mod_cast hq1_b2_lt
    calc ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ (N - 1)
        = ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) ^ N := hpow_split
      _ < K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ b₂) := h3
      _ < K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3) * ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁)) := by gcongr
      _ = ((q₀ : ℝ) * (q₂ : ℝ) ^ b₁) * (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (2 * N + 3)) := by ring
  simpa only [Nat.cast_mul, Nat.cast_pow] using lt_of_mul_lt_mul_left h4 (by positivity)

/-- Auxiliaire Cas E-B (`U₁ < U₂`) de l'élimination de Goormaghtigh à 3 premiers (`G = D₀ * q₂^{g₂}`). -/
private theorem goormaghtigh_three_prime_case_EB_e1o3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN2 : 2 ≤ N)
    {q₀ q₁ q₂ r e₁ er ar b₁ br vr v1 D0 wr w1 g2 dr d1 δ : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr : r.Prime)
    (hD0_pos : 0 < D0) (hwr_pos : 0 < wr) (hw1_pos : 0 < w1)
    (hr_sub_eq : r - 1 = D0 * q₂ ^ vr * wr) (hq1_sub_eq : q₁ - 1 = D0 * q₂ ^ v1 * w1)
    (hδle : δ ≤ 1)
    (hdr_add : g2 + dr = vr + (br - min b₁ br)) (hd1_add : g2 + d1 = v1 + (b₁ - min b₁ br))
    (hGt1 : (D0 * q₂ ^ g2) * (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr) =
      (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + (br - min b₁ br)) +
        (r - 1) * q₁ ^ ar * q₂ ^ (br - min b₁ br))
    (hGt2 : (D0 * q₂ ^ g2) * (w1 * q₂ ^ d1 * r ^ (2 * er + 1)) =
      (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + (br - min b₁ br)) +
        (q₁ - 1) * q₂ ^ (b₁ - min b₁ br))
    (hcop : Nat.Coprime (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr) (w1 * q₂ ^ d1 * r ^ (2 * er + 1)))
    (hrad_dvd : ∀ p : ℕ, p.Prime →
      p ∣ (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr) * (w1 * q₂ ^ d1 * r ^ (2 * er + 1)) →
      p ∣ wr * w1 * q₁ * r * q₂ ^ δ)
    (hU1_lt : (r - 1) * q₁ ^ ar * q₂ ^ (br - min b₁ br) < (q₁ - 1) * q₂ ^ (b₁ - min b₁ br)) :
    r - 1 < (q₁ - 1) * q₂ ^ (b₁ - min b₁ br) ∧
    (q₀ : ℝ) ^ N <
      K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) *
        (q₂ : ℝ) ^ ((b₁ - min b₁ br) + (N + 1)) := by
  set b1p := b₁ - min b₁ br
  set brp := br - min b₁ br
  set G := D0 * q₂ ^ g2
  set t1 := wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr
  set t2 := w1 * q₂ ^ d1 * r ^ (2 * er + 1)
  have hG_pos : 0 < G := Nat.mul_pos hD0_pos (pow_pos hq₂.pos g2)
  have hr_sub_lt : r - 1 < (q₁ - 1) * q₂ ^ b1p :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hq₂.pos _) |>.trans'
      (Nat.le_mul_of_pos_right _ (pow_pos hq₁.pos _))) hU1_lt
  have ht1_lt_t2 : t1 < t2 := Nat.lt_of_mul_lt_mul_left (by omega : G * t1 < G * t2)
  set b := t2 - t1
  have ht1_pos : 0 < t1 := Nat.mul_pos (Nat.mul_pos hwr_pos (pow_pos hq₁.pos _)) (pow_pos hq₂.pos _)
  have hb_pos : 0 < b := by omega
  have habc : t1 + b = t2 := Nat.add_sub_of_le ht1_lt_t2.le
  have hcop_t1b : Nat.Coprime t1 b := by
    have : Nat.Coprime t1 (t1 + b) := habc.symm ▸ hcop
    rwa [Nat.coprime_self_add_right] at this
  have hb_lt_u2 : b < w1 * q₂ ^ d1 := by
    have hGb : G * b = (q₁ - 1) * q₂ ^ b1p - (r - 1) * q₁ ^ ar * q₂ ^ brp := by
      rw [Nat.mul_sub_left_distrib, hGt2, hGt1]; omega
    have hGU2 : G * (w1 * q₂ ^ d1) = (q₁ - 1) * q₂ ^ b1p := by
      dsimp only [G]; rw [hq1_sub_eq]
      have hpow : q₂ ^ g2 * q₂ ^ d1 = q₂ ^ v1 * q₂ ^ b1p := by rw [← pow_add, hd1_add, pow_add]
      calc (D0 * q₂ ^ g2) * (w1 * q₂ ^ d1) = D0 * (q₂ ^ g2 * q₂ ^ d1) * w1 := by ring
        _ = D0 * (q₂ ^ v1 * q₂ ^ b1p) * w1 := by rw [hpow]
        _ = D0 * q₂ ^ v1 * w1 * q₂ ^ b1p := by ring
    have hU1_pos : 0 < (r - 1) * q₁ ^ ar * q₂ ^ brp :=
      Nat.mul_pos (Nat.mul_pos (by have := hr.two_le; omega) (pow_pos hq₁.pos _)) (pow_pos hq₂.pos _)
    exact Nat.lt_of_mul_lt_mul_left (by omega : G * b < G * (w1 * q₂ ^ d1))
  have hrad_le : radical (t1 * b * t2) ≤ wr * w1 ^ 2 * q₁ * r * q₂ ^ (d1 + δ) := by
    set R0 := wr * w1 * q₁ * r * q₂ ^ δ * b
    have hR0_pos : 0 < R0 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwr_pos hw1_pos) hq₁.pos) hr.pos)
        (pow_pos hq₂.pos _)) hb_pos
    have hdvd_R0 : radical (t1 * b * t2) ∣ R0 := by
      refine radical_dvd_of_prime_dvd_e1o3 hR0_pos fun p hp hd ↦ ?_
      rw [show t1 * b * t2 = (t1 * t2) * b by ring] at hd
      rcases hp.dvd_mul.mp hd with h12 | hb'
      · exact dvd_mul_of_dvd_left (hrad_dvd p hp h12) _
      · exact dvd_mul_of_dvd_right hb' _
    calc radical (t1 * b * t2) ≤ R0 := Nat.le_of_dvd hR0_pos hdvd_R0
      _ ≤ wr * w1 * q₁ * r * q₂ ^ δ * (w1 * q₂ ^ d1) := Nat.mul_le_mul_left _ hb_lt_u2.le
      _ = wr * w1 ^ 2 * q₁ * r * q₂ ^ (d1 + δ) := by rw [pow_add]; ring
  have habc_N := abc_nat_pow_e1o3 K hABC N ht1_pos hb_pos habc hcop_t1b hrad_le (by omega)
  have ht2_gt : D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1) < t2 := by
    have hM : (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp) =
        G * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1)) := by
      dsimp only [G]; rw [hr_sub_eq, hq1_sub_eq]
      have hpow : q₂ ^ g2 * q₂ ^ (vr + br + d1) = q₂ ^ vr * q₂ ^ v1 * q₂ ^ (b₁ + brp) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      calc D0 * q₂ ^ vr * wr * (D0 * q₂ ^ v1 * w1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp)
          = D0 * D0 * wr * w1 * q₀ * q₁ ^ ar * (q₂ ^ vr * q₂ ^ v1 * q₂ ^ (b₁ + brp)) := by ring
        _ = D0 * D0 * wr * w1 * q₀ * q₁ ^ ar * (q₂ ^ g2 * q₂ ^ (vr + br + d1)) := by rw [← hpow]
        _ = D0 * q₂ ^ g2 * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1)) := by ring
    have hU2_pos : 0 < (q₁ - 1) * q₂ ^ b1p := Nat.mul_pos (by have := hq₁.two_le; omega) (pow_pos hq₂.pos _)
    exact Nat.lt_of_mul_lt_mul_left (by rw [← hM, hGt2]; omega)
  have h1 : ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1) : ℕ) : ℝ) ^ N <
      K (1 / (N : ℝ)) ^ N * ((wr * w1 ^ 2 * q₁ * r * q₂ ^ (d1 + δ) : ℕ) : ℝ) ^ (N + 1) :=
    lt_trans (pow_lt_pow_left₀ (by exact_mod_cast ht2_gt) (by positivity) (by omega)) habc_N
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (by positivity))).1
  have hD0_ge1 : (1 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0_pos
  have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  have hwr_lt : (D0 : ℝ) * (q₂ : ℝ) ^ vr * (wr : ℝ) < (r : ℝ) := by
    have : D0 * q₂ ^ vr * wr < r := by rw [← hr_sub_eq]; have := hr.two_le; omega
    exact_mod_cast this
  have hw1_lt : (D0 : ℝ) * (q₂ : ℝ) ^ v1 * (w1 : ℝ) < (q₁ : ℝ) := by
    have : D0 * q₂ ^ v1 * w1 < q₁ := by rw [← hq1_sub_eq]; have := hq₁.two_le; omega
    exact_mod_cast this
  have h2 : ((D0 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (vr + br)) ^ N <
      K (1 / (N : ℝ)) ^ N * ((wr : ℝ) * (w1 : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
        (q₂ : ℝ) ^ (d1 + (N + 1) * δ)) := by
    set C : ℝ := ((wr : ℝ) * (w1 : ℝ) * (q₂ : ℝ) ^ d1) ^ N
    have hL : ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (vr + br + d1) : ℕ) : ℝ) ^ N =
        C * ((D0 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (vr + br)) ^ N := by
      dsimp only [C]; push_cast; rw [← mul_pow, pow_add]; congr 1; ring
    have hR : K (1 / (N : ℝ)) ^ N * ((wr * w1 ^ 2 * q₁ * r * q₂ ^ (d1 + δ) : ℕ) : ℝ) ^ (N + 1) =
        C * (K (1 / (N : ℝ)) ^ N * ((wr : ℝ) * (w1 : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
          (q₂ : ℝ) ^ (d1 + (N + 1) * δ))) := by
      dsimp only [C]; push_cast
      have hpow : ((wr : ℝ) * (w1 : ℝ) ^ 2 * (q₁ : ℝ) * (r : ℝ) * (q₂ : ℝ) ^ (d1 + δ)) ^ (N + 1) =
          ((wr : ℝ) * (w1 : ℝ) * (q₂ : ℝ) ^ d1) ^ N *
          ((wr : ℝ) * (w1 : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have hwrp : (wr : ℝ) ^ (N + 1) = (wr : ℝ) ^ N * (wr : ℝ) := pow_succ _ _
        have hw1p : (w1 : ℝ) ^ (2 * (N + 1)) = (w1 : ℝ) ^ N * (w1 : ℝ) ^ (N + 2) := by
          rw [← pow_add]; congr 1; omega
        have hq2p : (q₂ : ℝ) ^ ((d1 + δ) * (N + 1)) = (q₂ : ℝ) ^ (d1 * N) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ) := by
          rw [← pow_add]; congr 1; ring
        rw [hwrp, hw1p, hq2p]; ring
      rw [hpow]; ring
    rw [hL, hR] at h1
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have hmul := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1))
  have hL_ge : (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * v1) ≤
      (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1) *
        ((D0 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (vr + br)) ^ N := by
    have hrew : (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1) *
        ((D0 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (vr + br)) ^ N =
        ((D0 : ℝ) ^ (2 * N + 3) * ((q₁ : ℝ) ^ ar) ^ N * (q₂ : ℝ) ^ (vr + N * (vr + br))) *
        ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * v1)) := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
      have hD : (D0 : ℝ) ^ (N + 3) * (D0 : ℝ) ^ N = (D0 : ℝ) ^ (2 * N + 3) := by
        rw [← pow_add]; congr 1; omega
      have hq2e : (q₂ : ℝ) ^ (vr + (N + 2) * v1) * (q₂ : ℝ) ^ ((vr + br) * N) =
          (q₂ : ℝ) ^ (vr + N * (vr + br)) * (q₂ : ℝ) ^ ((N + 2) * v1) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      calc (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ (vr + (N + 2) * v1) *
            ((D0 : ℝ) ^ N * (q₀ : ℝ) ^ N * ((q₁ : ℝ) ^ ar) ^ N * (q₂ : ℝ) ^ ((vr + br) * N))
          = ((D0 : ℝ) ^ (N + 3) * (D0 : ℝ) ^ N) * ((q₁ : ℝ) ^ ar) ^ N *
            ((q₂ : ℝ) ^ (vr + (N + 2) * v1) * (q₂ : ℝ) ^ ((vr + br) * N)) * (q₀ : ℝ) ^ N := by ring
        _ = (D0 : ℝ) ^ (2 * N + 3) * ((q₁ : ℝ) ^ ar) ^ N *
            ((q₂ : ℝ) ^ (vr + N * (vr + br)) * (q₂ : ℝ) ^ ((N + 2) * v1)) * (q₀ : ℝ) ^ N := by rw [hD, hq2e]
        _ = _ := by ring
    rw [hrew]
    have hge1 : (1 : ℝ) ≤ (D0 : ℝ) ^ (2 * N + 3) * ((q₁ : ℝ) ^ ar) ^ N * (q₂ : ℝ) ^ (vr + N * (vr + br)) := by
      have h1 : (1 : ℝ) ≤ (D0 : ℝ) ^ (2 * N + 3) := one_le_pow₀ hD0_ge1
      have h2 : (1 : ℝ) ≤ ((q₁ : ℝ) ^ ar) ^ N := one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hq₁.pos))
      have h3 : (1 : ℝ) ≤ (q₂ : ℝ) ^ (vr + N * (vr + br)) := one_le_pow₀ hq2_ge1
      have h12 : (1 : ℝ) ≤ (D0 : ℝ) ^ (2 * N + 3) * ((q₁ : ℝ) ^ ar) ^ N := by nlinarith
      nlinarith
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
      rw [mul_pow, mul_pow, ← pow_mul, pow_add, show v1 * (N + 2) = (N + 2) * v1 by ring,
        show (N + 3 : ℕ) = 1 + (N + 2) by omega, pow_add, pow_one]; ring
    have hrewR : K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ) =
        (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ)) *
        ((r : ℝ) * (q₁ : ℝ) ^ (N + 2)) := by
      rw [show (N + 2 : ℕ) = (N + 1) + 1 by omega, pow_succ,
        show (2 * N + 3 : ℕ) = (N + 1) + (N + 2) by omega, pow_add]; ring
    rw [hrewL, hrewR]; exact mul_lt_mul_of_pos_left hprod_lt (by positivity)
  have hlt_comb := lt_trans (lt_of_le_of_lt hL_ge hmul) hR_lt
  have hq2_exp : d1 + (N + 1) * δ ≤ (N + 2) * v1 + (b1p + (N + 1)) := by
    have hd1le : d1 ≤ v1 + b1p := by omega
    nlinarith
  have hR_final : K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ) ≤
      (q₂ : ℝ) ^ ((N + 2) * v1) * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) *
        (q₂ : ℝ) ^ (b1p + (N + 1))) := by
    have hle := pow_le_pow_right₀ hq2_ge1 hq2_exp; rw [pow_add] at hle
    calc K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) * (q₂ : ℝ) ^ (d1 + (N + 1) * δ)
        ≤ K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) *
            ((q₂ : ℝ) ^ ((N + 2) * v1) * (q₂ : ℝ) ^ (b1p + (N + 1))) := by gcongr
      _ = _ := by ring
  have hlt2 := lt_of_lt_of_le hlt_comb hR_final
  rw [mul_comm ((q₀ : ℝ) ^ N)] at hlt2
  exact ⟨hr_sub_lt, lt_of_mul_lt_mul_left hlt2 (by positivity)⟩

/-- Auxiliaire Cas E-A (`U₂ < U₁`) de l'élimination de Goormaghtigh à 3 premiers (`G = D₀ * q₂^{g₂}`). -/
private theorem goormaghtigh_three_prime_case_EA_e1o3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN2 : 2 ≤ N)
    {q₀ q₁ q₂ r e₁ er ar b₁ br vr v1 D0 wr w1 g2 dr d1 δ : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr : r.Prime)
    (hD0_pos : 0 < D0) (hwr_pos : 0 < wr) (hw1_pos : 0 < w1)
    (hr_sub_eq : r - 1 = D0 * q₂ ^ vr * wr) (hq1_sub_eq : q₁ - 1 = D0 * q₂ ^ v1 * w1)
    (hδ_def : δ = if vr + (br - min b₁ br) = v1 + (b₁ - min b₁ br) then 0 else 1)
    (hdr_add : g2 + dr = vr + (br - min b₁ br)) (hd1_add : g2 + d1 = v1 + (b₁ - min b₁ br))
    (hσr : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ ar * q₂ ^ br)
    (hGt1 : (D0 * q₂ ^ g2) * (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr) =
      (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + (br - min b₁ br)) +
        (r - 1) * q₁ ^ ar * q₂ ^ (br - min b₁ br))
    (hGt2 : (D0 * q₂ ^ g2) * (w1 * q₂ ^ d1 * r ^ (2 * er + 1)) =
      (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + (br - min b₁ br)) +
        (q₁ - 1) * q₂ ^ (b₁ - min b₁ br))
    (hcop : Nat.Coprime (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr) (w1 * q₂ ^ d1 * r ^ (2 * er + 1)))
    (hrad_dvd : ∀ p : ℕ, p.Prime →
      p ∣ (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr) * (w1 * q₂ ^ d1 * r ^ (2 * er + 1)) →
      p ∣ wr * w1 * q₁ * r * q₂ ^ δ)
    (hU2_lt : (q₁ - 1) * q₂ ^ (b₁ - min b₁ br) < (r - 1) * q₁ ^ ar * q₂ ^ (br - min b₁ br)) :
    (q₀ : ℝ) ^ (N + 1) <
      2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
        (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ (N + 1)) ∧
    (q₁ ^ ar * q₂ ^ br < q₀ →
      (q₀ : ℝ) ^ (N - 1) <
        K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (N + 1)) := by
  set mb := min b₁ br
  set b1p := b₁ - mb
  set brp := br - mb
  set G := D0 * q₂ ^ g2
  set t1 := wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr
  set t2 := w1 * q₂ ^ d1 * r ^ (2 * er + 1)
  have hG_pos : 0 < G := Nat.mul_pos hD0_pos (pow_pos hq₂.pos g2)
  have hδle : δ ≤ 1 := by rw [hδ_def]; split_ifs <;> omega
  have ht2_lt_t1 : t2 < t1 := Nat.lt_of_mul_lt_mul_left (by omega : G * t2 < G * t1)
  set b := t1 - t2
  have ht2_pos : 0 < t2 := Nat.mul_pos (Nat.mul_pos hw1_pos (pow_pos hq₂.pos _)) (pow_pos hr.pos _)
  have hb_pos : 0 < b := by omega
  have habc : t2 + b = t1 := Nat.add_sub_of_le ht2_lt_t1.le
  have hcop_t2b : Nat.Coprime t2 b := by
    have : Nat.Coprime t2 (t2 + b) := habc.symm ▸ hcop.symm
    rwa [Nat.coprime_self_add_right] at this
  have hb_lt_u1 : b < wr * q₁ ^ ar * q₂ ^ dr := by
    have hGb : G * b = (r - 1) * q₁ ^ ar * q₂ ^ brp - (q₁ - 1) * q₂ ^ b1p := by
      rw [Nat.mul_sub_left_distrib, hGt1, hGt2]; omega
    have hGU1 : G * (wr * q₁ ^ ar * q₂ ^ dr) = (r - 1) * q₁ ^ ar * q₂ ^ brp := by
      dsimp only [G]; rw [hr_sub_eq]
      have hpow : q₂ ^ g2 * q₂ ^ dr = q₂ ^ vr * q₂ ^ brp := by rw [← pow_add, hdr_add, pow_add]
      calc (D0 * q₂ ^ g2) * (wr * q₁ ^ ar * q₂ ^ dr) = D0 * (q₂ ^ g2 * q₂ ^ dr) * wr * q₁ ^ ar := by ring
        _ = D0 * (q₂ ^ vr * q₂ ^ brp) * wr * q₁ ^ ar := by rw [hpow]
        _ = D0 * q₂ ^ vr * wr * q₁ ^ ar * q₂ ^ brp := by ring
    have hU2_pos : 0 < (q₁ - 1) * q₂ ^ b1p := Nat.mul_pos (by have := hq₁.two_le; omega) (pow_pos hq₂.pos _)
    exact Nat.lt_of_mul_lt_mul_left (by omega : G * b < G * (wr * q₁ ^ ar * q₂ ^ dr))
  have hrad_le : radical (t2 * b * t1) ≤ wr ^ 2 * w1 * q₁ * r * q₁ ^ ar * q₂ ^ (dr + δ) := by
    set R0 := wr * w1 * q₁ * r * q₂ ^ δ * b
    have hR0_pos : 0 < R0 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwr_pos hw1_pos) hq₁.pos) hr.pos)
        (pow_pos hq₂.pos _)) hb_pos
    have hdvd_R0 : radical (t2 * b * t1) ∣ R0 := by
      refine radical_dvd_of_prime_dvd_e1o3 hR0_pos fun p hp hd ↦ ?_
      rw [show t2 * b * t1 = (t1 * t2) * b by ring] at hd
      rcases hp.dvd_mul.mp hd with h12 | hb'
      · exact dvd_mul_of_dvd_left (hrad_dvd p hp h12) _
      · exact dvd_mul_of_dvd_right hb' _
    calc radical (t2 * b * t1) ≤ R0 := Nat.le_of_dvd hR0_pos hdvd_R0
      _ ≤ wr * w1 * q₁ * r * q₂ ^ δ * (wr * q₁ ^ ar * q₂ ^ dr) := Nat.mul_le_mul_left _ hb_lt_u1.le
      _ = wr ^ 2 * w1 * q₁ * r * q₁ ^ ar * q₂ ^ (dr + δ) := by rw [pow_add]; ring
  have habc_N := abc_nat_pow_e1o3 K hABC N ht2_pos hb_pos habc hcop_t2b hrad_le (by omega)
  have ht1_gt : D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr) < t1 := by
    have hM : (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp) =
        G * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr)) := by
      dsimp only [G]; rw [hr_sub_eq, hq1_sub_eq]
      have hpow : q₂ ^ g2 * q₂ ^ (v1 + b₁ + dr) = q₂ ^ vr * q₂ ^ v1 * q₂ ^ (b₁ + brp) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      calc D0 * q₂ ^ vr * wr * (D0 * q₂ ^ v1 * w1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp)
          = D0 * D0 * wr * w1 * q₀ * q₁ ^ ar * (q₂ ^ vr * q₂ ^ v1 * q₂ ^ (b₁ + brp)) := by ring
        _ = D0 * D0 * wr * w1 * q₀ * q₁ ^ ar * (q₂ ^ g2 * q₂ ^ (v1 + b₁ + dr)) := by rw [← hpow]
        _ = D0 * q₂ ^ g2 * (D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr)) := by ring
    have hU1_pos : 0 < (r - 1) * q₁ ^ ar * q₂ ^ brp :=
      Nat.mul_pos (Nat.mul_pos (by have := hr.two_le; omega) (pow_pos hq₁.pos _)) (pow_pos hq₂.pos _)
    exact Nat.lt_of_mul_lt_mul_left (by rw [← hM, hGt1]; omega)
  have h1 : ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr) : ℕ) : ℝ) ^ N <
      K (1 / (N : ℝ)) ^ N * ((wr ^ 2 * w1 * q₁ * r * q₁ ^ ar * q₂ ^ (dr + δ) : ℕ) : ℝ) ^ (N + 1) :=
    lt_trans (pow_lt_pow_left₀ (by exact_mod_cast ht1_gt) (by positivity) (by omega)) habc_N
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (by positivity))).1
  have hD0_ge1 : (1 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0_pos
  have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  have hwr_lt : (D0 : ℝ) * (q₂ : ℝ) ^ vr * (wr : ℝ) < (r : ℝ) := by
    have : D0 * q₂ ^ vr * wr < r := by rw [← hr_sub_eq]; have := hr.two_le; omega
    exact_mod_cast this
  have hw1_lt : (D0 : ℝ) * (q₂ : ℝ) ^ v1 * (w1 : ℝ) < (q₁ : ℝ) := by
    have : D0 * q₂ ^ v1 * w1 < q₁ := by rw [← hq1_sub_eq]; have := hq₁.two_le; omega
    exact_mod_cast this
  have h2 : ((D0 : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ (v1 + b₁)) ^ N <
      K (1 / (N : ℝ)) ^ N * ((wr : ℝ) ^ (N + 2) * (w1 : ℝ) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
        (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (dr + (N + 1) * δ)) := by
    set C : ℝ := ((wr : ℝ) * (w1 : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) ^ N
    have hL : ((D0 * wr * w1 * q₀ * q₁ ^ ar * q₂ ^ (v1 + b₁ + dr) : ℕ) : ℝ) ^ N =
        C * ((D0 : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ (v1 + b₁)) ^ N := by
      dsimp only [C]; push_cast; rw [← mul_pow, pow_add]; congr 1; ring
    have hR : K (1 / (N : ℝ)) ^ N * ((wr ^ 2 * w1 * q₁ * r * q₁ ^ ar * q₂ ^ (dr + δ) : ℕ) : ℝ) ^ (N + 1) =
        C * (K (1 / (N : ℝ)) ^ N * ((wr : ℝ) ^ (N + 2) * (w1 : ℝ) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) *
          (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (dr + (N + 1) * δ))) := by
      dsimp only [C]; push_cast
      have hpow : ((wr : ℝ) ^ 2 * (w1 : ℝ) * (q₁ : ℝ) * (r : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ (dr + δ)) ^ (N + 1) =
          ((wr : ℝ) * (w1 : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) ^ N *
          ((wr : ℝ) ^ (N + 2) * (w1 : ℝ) * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ ar *
            (q₂ : ℝ) ^ (dr + (N + 1) * δ)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          ← pow_mul, ← pow_mul, ← pow_mul]
        have hwrp : (wr : ℝ) ^ (2 * (N + 1)) = (wr : ℝ) ^ N * (wr : ℝ) ^ (N + 2) := by
          rw [← pow_add]; congr 1; omega
        have hw1p : (w1 : ℝ) ^ (N + 1) = (w1 : ℝ) ^ N * (w1 : ℝ) := pow_succ _ _
        have hq1a : ((q₁ : ℝ) ^ ar) ^ (N + 1) = ((q₁ : ℝ) ^ ar) ^ N * (q₁ : ℝ) ^ ar := pow_succ _ _
        have hq2p : (q₂ : ℝ) ^ ((dr + δ) * (N + 1)) = (q₂ : ℝ) ^ (dr * N) * (q₂ : ℝ) ^ (dr + (N + 1) * δ) := by
          rw [← pow_add]; congr 1; ring
        rw [hwrp, hw1p, hq1a, hq2p]; ring
      rw [hpow]; ring
    rw [hL, hR] at h1
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have hmul := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1))
  have hL_ge : (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁) ≤
      (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1) *
        ((D0 : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ (v1 + b₁)) ^ N := by
    have hrew : (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1) *
        ((D0 : ℝ) * (q₀ : ℝ) * (q₂ : ℝ) ^ (v1 + b₁)) ^ N =
        (D0 : ℝ) ^ (2 * N + 3) * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁)) := by
      rw [mul_pow, mul_pow, ← pow_mul]
      have hD : (D0 : ℝ) ^ (N + 3) * (D0 : ℝ) ^ N = (D0 : ℝ) ^ (2 * N + 3) := by
        rw [← pow_add]; congr 1; omega
      have hq2e : (q₂ : ℝ) ^ ((N + 2) * vr + v1) * (q₂ : ℝ) ^ ((v1 + b₁) * N) =
          (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁) := by rw [← pow_add]; congr 1; ring
      calc (D0 : ℝ) ^ (N + 3) * (q₂ : ℝ) ^ ((N + 2) * vr + v1) *
            ((D0 : ℝ) ^ N * (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((v1 + b₁) * N))
          = ((D0 : ℝ) ^ (N + 3) * (D0 : ℝ) ^ N) * (q₀ : ℝ) ^ N *
            ((q₂ : ℝ) ^ ((N + 2) * vr + v1) * (q₂ : ℝ) ^ ((v1 + b₁) * N)) := by ring
        _ = (D0 : ℝ) ^ (2 * N + 3) * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁)) := by
            rw [hD, hq2e]; ring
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
      rw [mul_pow, mul_pow, ← pow_mul, pow_add, show vr * (N + 2) = (N + 2) * vr by ring,
        show (N + 3 : ℕ) = (N + 2) + 1 by omega, pow_succ]; ring
    have hrewR : K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
        ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ dr) * (q₂ : ℝ) ^ ((N + 1) * δ) =
        (K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (r : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ ar *
          (q₂ : ℝ) ^ (dr + (N + 1) * δ)) *
        ((r : ℝ) ^ (N + 2) * (q₁ : ℝ)) := by
      rw [show (2 * N + 3 : ℕ) = (N + 1) + (N + 2) by omega, pow_add,
        show (N + 2 : ℕ) = (N + 1) + 1 by omega, pow_succ, pow_add]; ring
    rw [hrewL, hrewR]; exact mul_lt_mul_of_pos_left hprod_lt (by positivity)
  have hcomb := lt_trans (lt_of_le_of_lt hL_ge hmul) hR_lt
  have hcore : (q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2) <
      K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
        ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ) := by
    have hmulg := mul_lt_mul_of_pos_left hcomb (pow_pos (by positivity : (0 : ℝ) < (q₂ : ℝ)) g2)
    have hL_rew : (q₂ : ℝ) ^ g2 * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁)) =
        (q₂ : ℝ) ^ vr * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2)) := by
      have h1 : (q₂ : ℝ) ^ g2 * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁) =
          (q₂ : ℝ) ^ vr * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      calc (q₂ : ℝ) ^ g2 * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁))
          = (q₀ : ℝ) ^ N * ((q₂ : ℝ) ^ g2 * (q₂ : ℝ) ^ ((N + 2) * vr + (N + 1) * v1 + N * b₁)) := by ring
        _ = (q₀ : ℝ) ^ N * ((q₂ : ℝ) ^ vr * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2)) := by rw [h1]
        _ = _ := by ring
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
        _ = _ := by ring
    rw [hL_rew, hR_rew] at hmulg
    exact lt_of_mul_lt_mul_left hmulg (by positivity)
  constructor
  · have hσr_lt : (q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ br < 2 * (r : ℝ) ^ (2 * er) := by
      exact_mod_cast (hσr ▸ sigma_prime_pow_lt_two_pow_e1o3 (e := 2 * er) hr)
    have hmul_qm := mul_lt_mul_of_pos_left hcore (by positivity : (0 : ℝ) < (q₀ : ℝ) * (q₂ : ℝ) ^ mb)
    have hL_qm : ((q₀ : ℝ) * (q₂ : ℝ) ^ mb) * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2)) =
        (q₀ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) := by
      rw [pow_succ']
      have hq2e : (q₂ : ℝ) ^ mb * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2) =
          (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) := by rw [← pow_add]; congr 1; ring
      calc (q₀ : ℝ) * (q₂ : ℝ) ^ mb * ((q₀ : ℝ) ^ N * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2))
          = (q₀ : ℝ) * (q₀ : ℝ) ^ N * ((q₂ : ℝ) ^ mb * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + g2)) := by ring
        _ = _ := by rw [hq2e]
    have hR_qm : ((q₀ : ℝ) * (q₂ : ℝ) ^ mb) * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
          ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ)) <
        2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
          (q₂ : ℝ) ^ ((N + 1) * δ) := by
      have hq2b : (q₂ : ℝ) ^ mb * (q₂ : ℝ) ^ brp = (q₂ : ℝ) ^ br := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.min_le_right b₁ br)]
      have hrew : ((q₀ : ℝ) * (q₂ : ℝ) ^ mb) * (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) *
            ((q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp) * (q₂ : ℝ) ^ ((N + 1) * δ)) =
          (K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ ((N + 1) * δ)) *
          ((q₀ : ℝ) * (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ br) := by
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
    split_ifs with hbeq
    · rw [mul_one]
      have hcancel : (N + 1) * δ ≤ (N + 1) * (vr + v1) + N * b₁ + mb + g2 := by
        have hb0 : b1p = 0 ∧ brp = 0 := by omega
        by_cases hv : vr = v1
        · have hδ0 : δ = 0 := by rw [hδ_def]; split_ifs <;> omega
          rw [hδ0]; omega
        · have hvv : 1 ≤ vr + v1 := by omega
          nlinarith
      have hq2_le : (q₂ : ℝ) ^ ((N + 1) * δ) ≤ (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) :=
        pow_le_pow_right₀ hq2_ge1 hcancel
      have hlt3 : (q₂ : ℝ) ^ ((N + 1) * δ) * (q₀ : ℝ) ^ (N + 1) <
          (q₂ : ℝ) ^ ((N + 1) * δ) * (2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2)) := by
        calc (q₂ : ℝ) ^ ((N + 1) * δ) * (q₀ : ℝ) ^ (N + 1)
            ≤ (q₀ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hq2_le (by positivity)
          _ < 2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
              (q₂ : ℝ) ^ ((N + 1) * δ) := hqm
          _ = _ := by ring
      exact lt_of_mul_lt_mul_left hlt3 (by positivity)
    · have hδleN : (N + 1) * δ ≤ N + 1 := by nlinarith
      calc (q₀ : ℝ) ^ (N + 1)
          ≤ (q₀ : ℝ) ^ (N + 1) * (q₂ : ℝ) ^ ((N + 1) * (vr + v1) + N * b₁ + mb + g2) :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq2_ge1)
        _ < 2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
            (q₂ : ℝ) ^ ((N + 1) * δ) := hqm
        _ ≤ 2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
            (q₂ : ℝ) ^ (N + 1) := by gcongr; exact pow_le_pow_right₀ hq2_ge1 hδleN
  · intro hlt_q0
    have hlt_r : (q₁ : ℝ) ^ ar * (q₂ : ℝ) ^ brp < (q₀ : ℝ) := by
      exact_mod_cast (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq₂.pos (by omega))) hlt_q0)
    have hδleN : (N + 1) * δ ≤ N + 1 := by nlinarith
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
            (q₀ : ℝ) * (q₂ : ℝ) ^ (N + 1) := by gcongr; exact pow_le_pow_right₀ hq2_ge1 hδleN
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left hq0_N (by positivity)

/-- Élimination exacte de Goormaghtigh à 3 premiers distincts (`q₁, q₂, r`, avec `G = D₀ * q₂^{g₂}`). -/
private theorem goormaghtigh_three_prime_elim_e1o3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN2 : 2 ≤ N)
    {q₀ q₁ q₂ r e₁ er ar b₁ br : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr : r.Prime)
    (hne1r : q₁ ≠ r) (hne12 : q₁ ≠ q₂) (hne2r : q₂ ≠ r)
    (hσ₁ : σ 1 (q₁ ^ (2 * e₁)) = q₀ * q₂ ^ b₁)
    (hσr : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ ar * q₂ ^ br) :
    ((q₀ : ℝ) ^ (N + 1) <
        2 * K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3 + 2 * er) * (q₁ : ℝ) ^ (N + 2) *
          (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ (N + 1)) ∧
      (q₁ ^ ar * q₂ ^ br < q₀ →
        (q₀ : ℝ) ^ (N - 1) <
          K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (2 * N + 3) * (q₁ : ℝ) ^ (N + 2) * (q₂ : ℝ) ^ (N + 1))) ∨
    (r - 1 < (q₁ - 1) * q₂ ^ (b₁ - min b₁ br) ∧
      (q₀ : ℝ) ^ N <
        K (1 / (N : ℝ)) ^ N * (r : ℝ) ^ (N + 2) * (q₁ : ℝ) ^ (2 * N + 3) *
          (q₂ : ℝ) ^ ((b₁ - min b₁ br) + (N + 1))) := by
  have hq₁2 : 2 ≤ q₁ := hq₁.two_le
  have hr2 : 2 ≤ r := hr.two_le
  set mb := min b₁ br
  set b1p := b₁ - mb
  set brp := br - mb
  have hb1_brp : b₁ + brp = br + b1p := by omega
  have hg₁ : 1 + (q₁ - 1) * (q₀ * q₂ ^ b₁) = q₁ ^ (2 * e₁ + 1) := by
    rw [← hσ₁]; exact one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e₁)
  have hgr : 1 + (r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br) = r ^ (2 * er + 1) := by
    rw [← hσr]; exact one_add_pred_mul_sigma_one_prime_pow hr (2 * er)
  set T₁ := (r - 1) * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ brp
  set T₂ := (q₁ - 1) * q₂ ^ b1p * r ^ (2 * er + 1)
  have hT₁_eq : T₁ = (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp) + (r - 1) * q₁ ^ ar * q₂ ^ brp := by
    have h1 : q₁ ^ (2 * e₁ + 1 + ar) = q₁ ^ ar * q₁ ^ (2 * e₁ + 1) := by rw [pow_add, mul_comm]
    dsimp only [T₁]; rw [h1, ← hg₁, pow_add]; ring
  have hT₂_eq : T₂ = (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp) + (q₁ - 1) * q₂ ^ b1p := by
    have h2 : q₂ ^ (b₁ + brp) = q₂ ^ br * q₂ ^ b1p := by rw [hb1_brp, pow_add]
    dsimp only [T₂]; rw [← hgr, h2]; ring
  have hT₁_ne_T₂ : T₁ ≠ T₂ := by
    intro heq
    have hr_T1 : r ∣ T₁ := heq.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _
    rcases hr.dvd_mul.mp hr_T1 with h1 | hq2p
    · rcases hr.dvd_mul.mp h1 with hrsub | hq1p
      · exact hr.not_dvd_one ((Nat.dvd_add_right hrsub).mp ((show (r - 1) + 1 = r by omega).symm ▸ dvd_rfl))
      · exact hne1r ((Nat.prime_dvd_prime_iff_eq hr hq₁).mp (hr.dvd_of_dvd_pow hq1p)).symm
    · exact hne2r ((Nat.prime_dvd_prime_iff_eq hr hq₂).mp (hr.dvd_of_dvd_pow hq2p)).symm
  have hU_ne : (r - 1) * q₁ ^ ar * q₂ ^ brp ≠ (q₁ - 1) * q₂ ^ b1p := fun h ↦
    hT₁_ne_T₂ (by rw [hT₁_eq, hT₂_eq, h])
  set vr := (r - 1).factorization q₂
  set v1 := (q₁ - 1).factorization q₂
  set mr := (r - 1) / q₂ ^ vr
  set m1 := (q₁ - 1) / q₂ ^ v1
  have hmr_eq : q₂ ^ vr * mr = r - 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd (r - 1) q₂)
  have hm1_eq : q₂ ^ v1 * m1 = q₁ - 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd (q₁ - 1) q₂)
  have hmr_pos : 0 < mr := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hmr_eq; omega
  have hm1_pos : 0 < m1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hm1_eq; omega
  have hq2_nd_mr : ¬ q₂ ∣ mr := fun hd ↦ by
    have hpow : q₂ ^ (vr + 1) ∣ r - 1 := by rw [pow_succ, ← hmr_eq]; exact mul_dvd_mul_left _ hd
    have := (hq₂.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mp hpow; omega
  have hq2_nd_m1 : ¬ q₂ ∣ m1 := fun hd ↦ by
    have hpow : q₂ ^ (v1 + 1) ∣ q₁ - 1 := by rw [pow_succ, ← hm1_eq]; exact mul_dvd_mul_left _ hd
    have := (hq₂.pow_dvd_iff_le_factorization (by omega : q₁ - 1 ≠ 0)).mp hpow; omega
  set D0 := Nat.gcd mr m1
  have hD0_pos : 0 < D0 := Nat.gcd_pos_of_pos_left _ hmr_pos
  have hD0_mr : D0 ∣ mr := Nat.gcd_dvd_left _ _
  have hD0_m1 : D0 ∣ m1 := Nat.gcd_dvd_right _ _
  set wr := mr / D0
  set w1 := m1 / D0
  have hwr_eq : D0 * wr = mr := Nat.mul_div_cancel' hD0_mr
  have hw1_eq : D0 * w1 = m1 := Nat.mul_div_cancel' hD0_m1
  have hwr_pos : 0 < wr := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hwr_eq; omega
  have hw1_pos : 0 < w1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hw1_eq; omega
  have hcop_w : Nat.Coprime wr w1 := by
    have h := Nat.gcd_div hD0_mr hD0_m1
    rw [show Nat.gcd mr m1 = D0 from rfl, Nat.div_self hD0_pos] at h; exact h
  have hcop_q2_wr : Nat.Coprime q₂ wr :=
    hq₂.coprime_iff_not_dvd.mpr fun hd ↦ hq2_nd_mr (hwr_eq ▸ dvd_mul_of_dvd_right hd D0)
  have hcop_q2_w1 : Nat.Coprime q₂ w1 :=
    hq₂.coprime_iff_not_dvd.mpr fun hd ↦ hq2_nd_m1 (hw1_eq ▸ dvd_mul_of_dvd_right hd D0)
  have hr_sub_eq : r - 1 = D0 * q₂ ^ vr * wr := by rw [← hmr_eq, ← hwr_eq]; ring
  have hq1_sub_eq : q₁ - 1 = D0 * q₂ ^ v1 * w1 := by rw [← hm1_eq, ← hw1_eq]; ring
  set g2 := min (vr + brp) (v1 + b1p)
  set dr := vr + brp - g2
  set d1 := v1 + b1p - g2
  have hdr_add : g2 + dr = vr + brp := Nat.add_sub_of_le (Nat.min_le_left _ _)
  have hd1_add : g2 + d1 = v1 + b1p := Nat.add_sub_of_le (Nat.min_le_right _ _)
  have hGt1 : (D0 * q₂ ^ g2) * (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr) =
      (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp) + (r - 1) * q₁ ^ ar * q₂ ^ brp := by
    rw [← hT₁_eq]; dsimp only [T₁]; rw [hr_sub_eq]
    have hpow : q₂ ^ g2 * q₂ ^ dr = q₂ ^ vr * q₂ ^ brp := by rw [← pow_add, hdr_add, pow_add]
    calc (D0 * q₂ ^ g2) * (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr)
        = D0 * (q₂ ^ g2 * q₂ ^ dr) * wr * q₁ ^ (2 * e₁ + 1 + ar) := by ring
      _ = D0 * (q₂ ^ vr * q₂ ^ brp) * wr * q₁ ^ (2 * e₁ + 1 + ar) := by rw [hpow]
      _ = _ := by ring
  have hGt2 : (D0 * q₂ ^ g2) * (w1 * q₂ ^ d1 * r ^ (2 * er + 1)) =
      (r - 1) * (q₁ - 1) * q₀ * q₁ ^ ar * q₂ ^ (b₁ + brp) + (q₁ - 1) * q₂ ^ b1p := by
    rw [← hT₂_eq]; dsimp only [T₂]; rw [hq1_sub_eq]
    have hpow : q₂ ^ g2 * q₂ ^ d1 = q₂ ^ v1 * q₂ ^ b1p := by rw [← pow_add, hd1_add, pow_add]
    calc (D0 * q₂ ^ g2) * (w1 * q₂ ^ d1 * r ^ (2 * er + 1))
        = D0 * (q₂ ^ g2 * q₂ ^ d1) * w1 * r ^ (2 * er + 1) := by ring
      _ = D0 * (q₂ ^ v1 * q₂ ^ b1p) * w1 * r ^ (2 * er + 1) := by rw [hpow]
      _ = _ := by ring
  have hcop : Nat.Coprime (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr) (w1 * q₂ ^ d1 * r ^ (2 * er + 1)) := by
    have hcop_wr_r : Nat.Coprime wr r := by
      have h1 : Nat.Coprime (r - 1) r := by
        rw [Nat.coprime_comm]
        exact (Nat.coprime_sub_self_right (by omega : 1 ≤ r)).mpr (Nat.coprime_one_left r)
      exact Nat.Coprime.coprime_dvd_left ⟨D0 * q₂ ^ vr, by rw [hr_sub_eq]; ring⟩ h1
    have hcop_q1_w1 : Nat.Coprime q₁ w1 := by
      have h1 : Nat.Coprime q₁ (q₁ - 1) :=
        (Nat.coprime_sub_self_right (by omega : 1 ≤ q₁)).mpr (Nat.coprime_one_left q₁)
      exact Nat.Coprime.coprime_dvd_right ⟨D0 * q₂ ^ v1, by rw [hq1_sub_eq]; ring⟩ h1
    have hcop_dr_d1 : Nat.Coprime (q₂ ^ dr) (q₂ ^ d1) := by
      rcases (by omega : dr = 0 ∨ d1 = 0) with h | h
      · rw [h, pow_zero]; exact Nat.coprime_one_left _
      · rw [h, pow_zero]; exact Nat.coprime_one_right _
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
    · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hcop_w ((hcop_q2_wr.symm).pow_right _)) (hcop_wr_r.pow_right _)
    · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop_q1_w1.pow_left _)
        (((Nat.coprime_primes hq₁ hq₂).mpr hne12).pow _ _))
        (((Nat.coprime_primes hq₁ hr).mpr hne1r).pow _ _)
    · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop_q2_w1.pow_left _) hcop_dr_d1)
        (((Nat.coprime_primes hq₂ hr).mpr hne2r).pow _ _)
  set δ : ℕ := if vr + brp = v1 + b1p then 0 else 1
  have hrad_dvd : ∀ p : ℕ, p.Prime →
      p ∣ (wr * q₁ ^ (2 * e₁ + 1 + ar) * q₂ ^ dr) * (w1 * q₂ ^ d1 * r ^ (2 * er + 1)) →
      p ∣ wr * w1 * q₁ * r * q₂ ^ δ := by
    intro p hp hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · rcases hp.dvd_mul.mp h1 with h1a | h1b
      · rcases hp.dvd_mul.mp h1a with hwr_d | hq1_d
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hwr_d _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1_d) _) _) _
      · have hdr_pos : 0 < dr := Nat.pos_of_ne_zero fun hz ↦ by rw [hz, pow_zero] at h1b; exact hp.not_dvd_one h1b
        have hδ1 : δ = 1 := by dsimp only [δ]; split_ifs <;> omega
        rw [hδ1, pow_one]; exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h1b) _
    · rcases hp.dvd_mul.mp h2 with h2a | hr_d
      · rcases hp.dvd_mul.mp h2a with hw1_d | hd1_d
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw1_d _) _) _) _
        · have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero fun hz ↦ by rw [hz, pow_zero] at hd1_d; exact hp.not_dvd_one hd1_d
          have hδ1 : δ = 1 := by dsimp only [δ]; split_ifs <;> omega
          rw [hδ1, pow_one]; exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hd1_d) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hr_d) _) _
  rcases lt_or_gt_of_ne hU_ne with hU1_lt | hU2_lt
  · exact Or.inr (goormaghtigh_three_prime_case_EB_e1o3 K hABC N hN2 hq₀ hq₁ hq₂ hr
      hD0_pos hwr_pos hw1_pos hr_sub_eq hq1_sub_eq (by dsimp only [δ]; split_ifs <;> omega)
      hdr_add hd1_add hGt1 hGt2 hcop hrad_dvd hU1_lt)
  · exact Or.inl (goormaghtigh_three_prime_case_EA_e1o3 K hABC N hN2 hq₀ hq₁ hq₂ hr
      hD0_pos hwr_pos hw1_pos hr_sub_eq hq1_sub_eq rfl
      hdr_add hd1_add hσr hGt1 hGt2 hcop hrad_dvd hU2_lt)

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
        exact odd_of_dvd_odd_e1o3 hodd_phi ⟨P.p, hpg.symm⟩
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
    have hr_odd : Odd r := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
    have hr_ge3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hr_ndvd_d : ¬ r ∣ P.index := fun hd ↦ hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p, hd, (index_pos_e1o3 P).ne'⟩)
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
        Nat.le_of_dvd (Nat.mul_pos (sigma_pp_pos_e1o3 hr₁_p _) (sigma_pp_pos_e1o3 hr₂_p _))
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
            (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1) _).ne').mpr (by omega))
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
      have hord5 : orderOf u = 5 :=
        (Nat.prime_five.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hu5)).resolve_left
          (fun h1 ↦ hu_ne1 (orderOf_eq_one_iff.mp h1))
      have hdvd_card : 5 ∣ q - 1 := by
        have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
          rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
        rw [← hord5, ← hcard]; exact orderOf_dvd_card
      rcases hdvd_card with ⟨t, ht⟩
      have hq2 : 2 ≤ q := hq.two_le; omega
  have h3 : ∀ x : ℕ, ¬ (49 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
    intro x hd
    have h0 : ((x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 : ℕ) : ZMod 49) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 49).mpr hd
    have hall : ∀ y : ZMod 49, y ^ 6 + y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1 ≠ 0 := by decide
    push_cast at h0
    exact hall (x : ZMod 49) h0
  have h4 : ∀ x : ℕ, x % 9 = 4 →
      (x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 27 = 9 := by
    intro x hx
    have hred : (x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 27 =
        ((x % 27) ^ 8 + (x % 27) ^ 7 + (x % 27) ^ 6 + (x % 27) ^ 5 + (x % 27) ^ 4 +
          (x % 27) ^ 3 + (x % 27) ^ 2 + (x % 27) + 1) % 27 := by
      have hp : ∀ k : ℕ, x ^ k % 27 = (x % 27) ^ k % 27 := fun k ↦ Nat.pow_mod x k 27
      simp only [Nat.add_mod, hp, Nat.mod_mod]
    rw [hred]
    have hcases : x % 27 = 4 ∨ x % 27 = 13 ∨ x % 27 = 22 := by omega
    rcases hcases with h | h | h <;> rw [h] <;> decide
  have h5 : ∀ e₂ : ℕ, 1 ≤ e₂ → σ 1 (3 ^ (2 * e₂)) % 9 = 4 := by
    intro e₂ he₂
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
    have h27dvd : 27 ∣ 3 ^ (2 * e₂ + 1) := by
      rw [show 27 = 3 ^ 3 by decide]; exact pow_dvd_pow 3 (by omega)
    rcases h27dvd with ⟨k, hk⟩; omega
  have h6 : ∀ q₁ q₂ e₂ b₁ q₀ : ℕ, q₁.Prime → q₂.Prime → Odd q₁ → Odd q₂ → 1 ≤ e₂ →
      q₁ = σ 1 (q₂ ^ (2 * e₂)) → q₀.Prime → q₀ % 4 = 3 → σ 1 (q₁ ^ 4) ≠ q₀ * q₂ ^ b₁ := by
    intro q₁ q₂ e₂ b₁ q₀ hq₁ hq₂ hq₁_odd _ he₂ hq₁_eq _ hq₀4 heq
    have hphi5 : σ 1 (q₁ ^ 4) = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
      rw [sigma_one_prime_pow hq₁]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have hmod4 : σ 1 (q₁ ^ 4) % 4 = 1 := hphi5 ▸ h1 q₁ hq₁_odd
    rcases (by omega : b₁ = 0 ∨ 1 ≤ b₁) with rfl | hb1
    · rw [pow_zero, mul_one] at heq; omega
    · have hq2_dvd : q₂ ∣ q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
        rw [← hphi5, heq]; exact dvd_mul_of_dvd_right (dvd_pow_self q₂ (by omega)) _
      have : Fact q₂.Prime := ⟨hq₂⟩
      have hq1_1z : (q₁ : ZMod q₂) = 1 := by
        have hq1_s : q₁ = 1 + q₂ * (∑ j ∈ Finset.range (2 * e₂), q₂ ^ j) := by
          rw [hq₁_eq, sigma_one_prime_pow hq₂, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
        have hcast : ((q₁ : ℕ) : ZMod q₂) = ((1 + q₂ * ∑ j ∈ Finset.range (2 * e₂), q₂ ^ j : ℕ) : ZMod q₂) := by
          rw [← hq1_s]
        rw [hcast]; push_cast; simp
      have h5z : ((5 : ℕ) : ZMod q₂) = 0 := by
        have h0 : ((q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 : ℕ) : ZMod q₂) = 0 :=
          (ZMod.natCast_eq_zero_iff _ q₂).mpr hq2_dvd
        push_cast at h0; rw [hq1_1z] at h0; norm_num at h0; exact_mod_cast h0
      have hq2_5 : q₂ = 5 :=
        (Nat.prime_five.eq_one_or_self_of_dvd q₂ ((ZMod.natCast_eq_zero_iff 5 q₂).mp h5z)).resolve_left hq₂.ne_one
      rw [hq2_5] at heq
      have h5p : ∀ k : ℕ, 5 ^ k % 4 = 1 := fun k ↦ by
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; decide
      have hprod4 : (q₀ * 5 ^ b₁) % 4 = 3 := by rw [Nat.mul_mod, hq₀4, h5p b₁]
      omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Bloc 2 — Fermetures `Case I`, `Case II` & `Case III-A` à `N = 480` (`EffectiveABC` seul) -/

/-- Auxiliaire `N = 480` pour `q₂ ^ 2 + q₂ + 1 = q₁ ^ c` (`3 ≤ c`). -/
private theorem phi3_odd_prime_pow_ge_three_n480_e1o3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₂ q₁ c : ℕ} (hq₂ : q₂.Prime) (hq₁ : q₁.Prime) (hq₂_odd : Odd q₂)
    (hc3 : 3 ≤ c) (heq : q₂ ^ 2 + q₂ + 1 = q₁ ^ c) :
    ((q₁ ^ c : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 10 ∧ (q₂ : ℝ) < K (1 / (480 : ℝ)) ^ 5 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have habc_eq : 3 + (2 * q₂ + 1) ^ 2 = 4 * q₁ ^ c := by linarith
  have hcop : Nat.Coprime 3 ((2 * q₂ + 1) ^ 2) := by
    refine Nat.Coprime.pow_right 2 (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 ↦ ?_)
    have h3q1 : 3 ∣ q₁ ^ c := (Nat.prime_three.dvd_mul.mp (by rw [← habc_eq]; exact dvd_add dvd_rfl (dvd_pow h3 (by decide)))).resolve_left (by decide)
    have hq1_3 : q₁ = 3 :=
      (Nat.prime_three.eq_one_or_self_of_dvd q₁ (Nat.prime_three.dvd_of_dvd_pow h3q1)).resolve_left hq₁.ne_one
    exact (phi3_odd_prime_pow_ge_three_effective_abc K hABC hq₂ hq₁ hq₂_odd (by omega) heq).1.2 hq1_3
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
  change ((4 * q₁ ^ c : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 481 at habc_N
  have hsq := pow_lt_pow_left₀ habc_N (by positivity) (by decide : 2 ≠ 0)
  have hrad2_lt : ((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 2 < 144 * ((q₁ : ℝ) ^ (c + 2)) := by
    have h2q2 : (2 * q₂ + 1) ^ 2 < 4 * q₁ ^ c := by omega
    have h1 : (6 * (2 * q₂ + 1) * q₁) ^ 2 < 144 * q₁ ^ (c + 2) := by
      rw [show (6 * (2 * q₂ + 1) * q₁) ^ 2 = 36 * (2 * q₂ + 1) ^ 2 * q₁ ^ 2 by ring, pow_add]
      nlinarith [pow_pos hq₁.pos 2]
    exact_mod_cast h1
  have hstep : (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (960 * c) < K0 ^ 960 * (144 : ℝ) ^ 481 * (q₁ : ℝ) ^ (481 * c + 962) := by
    have hL : (((4 * q₁ ^ c : ℕ) : ℝ) ^ 480) ^ 2 = (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (960 * c) := by
      push_cast; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm c 960]
    have hR0 : (K0 ^ 480 * ((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 481) ^ 2 =
        K0 ^ 960 * (((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 2) ^ 481 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 481 2]
    have hR : K0 ^ 960 * (((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 2) ^ 481 <
        K0 ^ 960 * (144 : ℝ) ^ 481 * (q₁ : ℝ) ^ (481 * c + 962) := by
      calc K0 ^ 960 * (((6 * (2 * q₂ + 1) * q₁ : ℕ) : ℝ) ^ 2) ^ 481
          < K0 ^ 960 * (144 * (q₁ : ℝ) ^ (c + 2)) ^ 481 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrad2_lt (by positivity) (by decide)) (by positivity)
        _ = K0 ^ 960 * (144 : ℝ) ^ 481 * (q₁ : ℝ) ^ (481 * c + 962) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc]; congr 2; congr 1; omega
    exact lt_trans (hL ▸ hsq) (hR0 ▸ hR)
  have h144 : (144 : ℝ) ^ 481 < (4 : ℝ) ^ 960 * K0 ^ 483 := by
    have h144_fac : (144 : ℝ) = (4 : ℝ) ^ 2 * 9 := by norm_num
    have h1 : (144 : ℝ) ^ 481 = (4 : ℝ) ^ 960 * (144 * (9 : ℝ) ^ 480) := by
      rw [pow_succ', h144_fac, mul_pow, ← pow_mul]; rw [← h144_fac]; ring
    have ha : (144 : ℝ) < K0 ^ 3 :=
      lt_trans (by norm_num : (144 : ℝ) < (10 : ℝ) ^ 3) (pow_lt_pow_left₀ hK10 (by norm_num) (by decide))
    have hb : (9 : ℝ) ^ 480 < K0 ^ 480 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    have h2 : (144 : ℝ) * (9 : ℝ) ^ 480 < K0 ^ 483 := by
      rw [show (483 : ℕ) = 3 + 480 by decide, pow_add]
      exact mul_lt_mul'' ha hb (by positivity) (by positivity)
    rw [h1]; exact mul_lt_mul_of_pos_left h2 (by positivity)
  have hcancel : (q₁ : ℝ) ^ (479 * c - 962) < K0 ^ 1443 := by
    have hq1_split : (q₁ : ℝ) ^ (960 * c) = (q₁ : ℝ) ^ (481 * c + 962) * (q₁ : ℝ) ^ (479 * c - 962) := by
      rw [← pow_add]; congr 1; omega
    have hstep2 : ((4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (481 * c + 962)) * (q₁ : ℝ) ^ (479 * c - 962) <
        ((4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (481 * c + 962)) * K0 ^ 1443 := by
      have hA : ((4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (481 * c + 962)) * (q₁ : ℝ) ^ (479 * c - 962) =
          (4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (960 * c) := by rw [mul_assoc, ← hq1_split]
      have hB : K0 ^ 960 * ((4 : ℝ) ^ 960 * K0 ^ 483) * (q₁ : ℝ) ^ (481 * c + 962) =
          ((4 : ℝ) ^ 960 * (q₁ : ℝ) ^ (481 * c + 962)) * K0 ^ 1443 := by
        rw [show (1443 : ℕ) = 960 + 483 by decide, pow_add]; ac_rfl
      rw [hA, ← hB]
      exact lt_trans hstep (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h144 (by positivity)) (by positivity))
    exact lt_of_mul_lt_mul_left hstep2 (by positivity)
  have hq1c_158 : ((q₁ ^ c : ℕ) : ℝ) ^ 158 < K0 ^ 1443 := by
    have hq1_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁.pos
    calc ((q₁ ^ c : ℕ) : ℝ) ^ 158 = (q₁ : ℝ) ^ (158 * c) := by push_cast; rw [← pow_mul, mul_comm]
      _ ≤ (q₁ : ℝ) ^ (479 * c - 962) := pow_le_pow_right₀ hq1_ge1 (by omega)
      _ < K0 ^ 1443 := hcancel
  have hq1c_10 : ((q₁ ^ c : ℕ) : ℝ) < K0 ^ 10 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 158) hq1c_158 (by decide)
  have hq2_5 : (q₂ : ℝ) < K0 ^ 5 :=
    lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 2)
      (lt_trans (by exact_mod_cast (by omega : q₂ ^ 2 < q₁ ^ c)) hq1c_10) (by decide)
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
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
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
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₂_m hne02.symm
  have hq0_sq_lt : q₀ ^ 2 < 2 * q₁ ^ (2 * e₁) :=
    lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_e1o3 hq₁_p _) hq0_sq) (sigma_prime_pow_lt_two_pow_e1o3 hq₁_p)
  have hcore_q1 : (q₁ : ℝ) ^ (958 * e₁ - 964) < K0 ^ 1441 * (q₂ : ℝ) ^ 962 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    have hrad_le : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ≤ q₁ ^ 2 * q₀ * q₂ := by
      have hpos : 0 < (q₁ - 1) * q₁ * q₀ * q₂ :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hq₁_p.two_le; omega) hq₁_p.pos) hq₀_p.pos) hq₂_p.pos
      have hd1 : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ∣ (q₁ - 1) * q₁ * q₀ * q₂ := by
        refine radical_dvd_of_prime_dvd_e1o3 hpos fun r hr hd ↦ ?_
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
          ≤ (q₁ - 1) * q₁ * q₀ * q₂ := Nat.le_of_dvd hpos hd1
        _ ≤ q₁ * q₁ * q₀ * q₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)))
        _ = q₁ ^ 2 * q₀ * q₂ := by ring
    have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
      (Nat.mul_pos (by have := hq₁_p.two_le; omega) (sigma_pp_pos_e1o3 hq₁_p _)) hgeom
      (Nat.coprime_one_left _) hrad_le (by decide)
    change ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 481 at habc
    have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
    have hq0_r : (q₀ : ℝ) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁) := by exact_mod_cast hq0_sq_lt
    have hR2 : ((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁ + 4) * (q₂ : ℝ) ^ 2 := by
      push_cast
      calc ((q₁ : ℝ) ^ 2 * (q₀ : ℝ) * (q₂ : ℝ)) ^ 2
          = (q₁ : ℝ) ^ 4 * (q₀ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 := by ring
        _ < (q₁ : ℝ) ^ 4 * (2 * (q₁ : ℝ) ^ (2 * e₁)) * (q₂ : ℝ) ^ 2 := by gcongr
        _ = 2 * (q₁ : ℝ) ^ (2 * e₁ + 4) * (q₂ : ℝ) ^ 2 := by rw [pow_add]; ring
    have hstep : (q₁ : ℝ) ^ (1920 * e₁ + 960) <
        K0 ^ 960 * (2 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₂ : ℝ) ^ 962 := by
      have hL : (((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480) ^ 2 = (q₁ : ℝ) ^ (1920 * e₁ + 960) := by
        push_cast; rw [← pow_mul, ← pow_mul]; congr 1; omega
      have hR0 : (K0 ^ 480 * ((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 481) ^ 2 =
          K0 ^ 960 * (((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 2) ^ 481 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 481 2]
      have hR : K0 ^ 960 * (((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 2) ^ 481 <
          K0 ^ 960 * (2 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₂ : ℝ) ^ 962 := by
        calc K0 ^ 960 * (((q₁ ^ 2 * q₀ * q₂ : ℕ) : ℝ) ^ 2) ^ 481
            < K0 ^ 960 * (2 * (q₁ : ℝ) ^ (2 * e₁ + 4) * (q₂ : ℝ) ^ 2) ^ 481 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR2 (by positivity) (by decide)) (by positivity)
          _ = K0 ^ 960 * (2 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₂ : ℝ) ^ 962 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc]
              congr 2; congr 1; omega
      exact lt_trans (hL ▸ hsq) (hR0 ▸ hR)
    have h2K : (2 : ℝ) ^ 481 < K0 ^ 481 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    have hsplit : (q₁ : ℝ) ^ (1920 * e₁ + 960) = (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₁ : ℝ) ^ (958 * e₁ - 964) := by
      rw [← pow_add]; congr 1; omega
    have hstep2 : (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₁ : ℝ) ^ (958 * e₁ - 964) <
        (q₁ : ℝ) ^ (962 * e₁ + 1924) * (K0 ^ 1441 * (q₂ : ℝ) ^ 962) := by
      have hB : K0 ^ 960 * K0 ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₂ : ℝ) ^ 962 =
          (q₁ : ℝ) ^ (962 * e₁ + 1924) * (K0 ^ 1441 * (q₂ : ℝ) ^ 962) := by
        rw [← pow_add, show 960 + 481 = 1441 by decide]; ac_rfl
      rw [← hsplit, ← hB]
      exact lt_trans hstep (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2K (by positivity)) (by positivity)) (by positivity))
    exact lt_of_mul_lt_mul_left hstep2 (by positivity)
  have hσ2_eq : ∃ c : ℕ, 1 ≤ c ∧ σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ c := by
    have hsub : (σ 1 (q₂ ^ (2 * e₂))).primeFactors ⊆ {q₁} := fun r hr ↦ by
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, dvd_trans (Nat.dvd_of_mem_primeFactors hr) hσ2_dvd, (index_pos_e1o3 P).ne'⟩
      rw [hpf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
      rcases hr_d with rfl | rfl | rfl
      · exact False.elim (hno_q0_q2 (Nat.dvd_of_mem_primeFactors hr))
      · exact Finset.mem_singleton_self _
      · exact False.elim (not_dvd_sigma_self_e1o3 hq₂_p (Nat.dvd_of_mem_primeFactors hr))
    have hprod : (∏ p ∈ (σ 1 (q₂ ^ (2 * e₂))).factorization.support, p ^ (σ 1 (q₂ ^ (2 * e₂))).factorization p) =
        σ 1 (q₂ ^ (2 * e₂)) := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (sigma_pp_pos_e1o3 hq₂_p (2 * e₂)).ne'
    have heq_p : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ (σ 1 (q₂ ^ (2 * e₂))).factorization q₁ := by
      have hsupp : (σ 1 (q₂ ^ (2 * e₂))).factorization.support ⊆ {q₁} := by rwa [Nat.support_factorization]
      have := Finset.prod_subset hsupp fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
      rw [← hprod, this, Finset.prod_singleton]
    have hc1 : 1 ≤ (σ 1 (q₂ ^ (2 * e₂))).factorization q₁ := by
      by_contra hz
      have h0 : (σ 1 (q₂ ^ (2 * e₂))).factorization q₁ = 0 := by omega
      rw [h0, pow_zero] at heq_p
      have := prime_pow_lt_sigma_e1o3 hq₂_p (by omega : 1 ≤ 2 * e₂)
      have := pow_pos hq₂_p.pos (2 * e₂); omega
    exact ⟨_, hc1, heq_p⟩
  obtain ⟨c, hc1, hσ2_c⟩ := hσ2_eq
  have hrad_eq : radical P.index = q₀ * q₁ * q₂ := by
    unfold radical; rw [hpf, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring
  have hq0_of_q1e : ∀ E₁ E₂ : ℕ, ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ E₁ → (q₂ : ℝ) < K0 ^ E₂ →
      2 * E₁ + E₂ + 1 ≤ 34 → (radical P.index : ℝ) < K0 ^ 34 := by
    intro E₁ E₂ hq1e hq2 hsum
    have hq0_lt : (q₀ : ℝ) < K0 ^ (E₁ + 1) := by
      have hsq : (q₀ : ℝ) ^ 2 < (K0 ^ (E₁ + 1)) ^ 2 := by
        have h1 : (q₀ : ℝ) ^ 2 < 2 * ((q₁ ^ e₁ : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast (show q₀ ^ 2 < 2 * (q₁ ^ e₁) ^ 2 by rw [← pow_mul, mul_comm e₁ 2]; exact hq0_sq_lt)
        calc (q₀ : ℝ) ^ 2 < 2 * ((q₁ ^ e₁ : ℕ) : ℝ) ^ 2 := h1
          _ < K0 ^ 2 * (K0 ^ E₁) ^ 2 :=
              mul_lt_mul'' (by nlinarith) (pow_lt_pow_left₀ hq1e (by positivity) (by decide))
                (by positivity) (by positivity)
          _ = (K0 ^ (E₁ + 1)) ^ 2 := by rw [← mul_pow, ← pow_succ']
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hq1_lt : (q₁ : ℝ) < K0 ^ E₁ :=
      lt_of_le_of_lt (by exact_mod_cast (Nat.le_self_pow (by omega : e₁ ≠ 0) q₁)) hq1e
    rw [hrad_eq]; push_cast
    calc (q₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)
        < K0 ^ (E₁ + 1) * K0 ^ E₁ * K0 ^ E₂ :=
          mul_lt_mul'' (mul_lt_mul'' hq0_lt hq1_lt (by positivity) (by positivity)) hq2
            (by positivity) (by positivity)
      _ = K0 ^ (2 * E₁ + E₂ + 1) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ K0 ^ 34 := pow_le_pow_right₀ hK1 hsum
  have hq1_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁_p.pos
  rcases (by omega : e₂ = 1 ∨ 2 ≤ e₂) with he2_1 | he2_2
  · have hphi3_eq : q₂ ^ 2 + q₂ + 1 = q₁ ^ c := by
      have h := hσ2_c
      rw [he2_1, mul_one, sigma_one_prime_pow hq₂_p] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
    have hc_odd := (phi3_odd_prime_pow_ge_three_effective_abc K hABC hq₂_p hq₁_p hq₂_odd hc1 hphi3_eq).1.1
    rcases (by have := Nat.odd_iff.mp hc_odd; omega : c = 1 ∨ 3 ≤ c) with rfl | hc3
    · have hq2_sq : (q₂ : ℝ) ^ 2 < (q₁ : ℝ) := by exact_mod_cast (by rw [pow_one] at hphi3_eq; omega : q₂ ^ 2 < q₁)
      have hq2_962 : (q₂ : ℝ) ^ 962 < (q₁ : ℝ) ^ 481 := by
        rw [show (962 : ℕ) = 2 * 481 by decide, pow_mul]
        exact pow_lt_pow_left₀ hq2_sq (by positivity) (by decide)
      have hcancel : (q₁ : ℝ) ^ (958 * e₁ - 1445) < K0 ^ 1441 := by
        have hsp : (q₁ : ℝ) ^ (958 * e₁ - 964) = (q₁ : ℝ) ^ 481 * (q₁ : ℝ) ^ (958 * e₁ - 1445) := by
          rw [← pow_add]; congr 1; omega
        have h1 : (q₁ : ℝ) ^ 481 * (q₁ : ℝ) ^ (958 * e₁ - 1445) < (q₁ : ℝ) ^ 481 * K0 ^ 1441 := by
          rw [← hsp, mul_comm ((q₁ : ℝ) ^ 481)]
          exact lt_trans hcore_q1 (mul_lt_mul_of_pos_left hq2_962 (by positivity))
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      have h235 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 235 < K0 ^ 1441 := by
        calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 235 = (q₁ : ℝ) ^ (235 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
          _ ≤ (q₁ : ℝ) ^ (958 * e₁ - 1445) := pow_le_pow_right₀ hq1_ge1 (by omega)
          _ < K0 ^ 1441 := hcancel
      have hq1e7 : ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ 7 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 235) h235 (by decide)
      have hq2_7 : (q₂ : ℝ) < K0 ^ 7 :=
        lt_trans (lt_of_lt_of_le (by exact_mod_cast (by rw [pow_one] at hphi3_eq; omega : q₂ < q₁))
          (by exact_mod_cast (Nat.le_self_pow (by omega : e₁ ≠ 0) q₁))) hq1e7
      exact hq0_of_q1e 7 7 hq1e7 hq2_7 (by decide)
    · have hq2_5 : (q₂ : ℝ) < K0 ^ 5 := (phi3_odd_prime_pow_ge_three_n480_e1o3 K hABC hq₂_p hq₁_p hq₂_odd hc3 hphi3_eq).2
      have h476 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 < K0 ^ 6251 := by
        calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 = (q₁ : ℝ) ^ (476 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
          _ ≤ (q₁ : ℝ) ^ (958 * e₁ - 964) := pow_le_pow_right₀ hq1_ge1 (by omega)
          _ < K0 ^ 1441 * (q₂ : ℝ) ^ 962 := hcore_q1
          _ < K0 ^ 1441 * (K0 ^ 5) ^ 962 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_5 (by positivity) (by decide)) (by positivity)
          _ = K0 ^ 6251 := by rw [← pow_mul, ← pow_add]
      exact hq0_of_q1e 14 5 (lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 476) h476 (by decide)) hq2_5 (by decide)
  · have hq2_abc : (q₂ : ℝ) ^ 1438 < K0 ^ 480 * (q₁ : ℝ) ^ 481 := by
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
      change ((q₂ ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 481 at habc
      have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_p.pos
      have h2400 : (q₂ : ℝ) ^ 962 * (q₂ : ℝ) ^ 1438 < (q₂ : ℝ) ^ 962 * (K0 ^ 480 * (q₁ : ℝ) ^ 481) := by
        calc (q₂ : ℝ) ^ 962 * (q₂ : ℝ) ^ 1438 = (q₂ : ℝ) ^ 2400 := by rw [← pow_add]
          _ ≤ (q₂ : ℝ) ^ (480 * (2 * e₂ + 1)) := pow_le_pow_right₀ hq2_ge1 (by omega)
          _ = ((q₂ ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 := by push_cast; rw [← pow_mul, mul_comm]
          _ < K0 ^ 480 * ((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 481 := habc
          _ = (q₂ : ℝ) ^ 962 * (K0 ^ 480 * (q₁ : ℝ) ^ 481) := by
              push_cast; rw [mul_pow, ← pow_mul]; ac_rfl
      exact lt_of_mul_lt_mul_left h2400 (by positivity)
    have hcomb := real_pow_elim_two_e1o3 (by positivity : (0 : ℝ) < (q₁ : ℝ))
      (by positivity : (0 : ℝ) < (q₂ : ℝ)) (by positivity) (by positivity)
      (by decide : 0 < 1438) (by decide : 0 < 962) hcore_q1 hq2_abc (by omega)
    have hcoeff : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 453127 < K0 ^ 2533918 := by
      have hR : (K0 ^ 1441) ^ 1438 * (K0 ^ 480) ^ 962 = K0 ^ 2533918 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 453127 = (q₁ : ℝ) ^ (453127 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
        _ ≤ (q₁ : ℝ) ^ ((958 * e₁ - 964) * 1438 - 481 * 962) := pow_le_pow_right₀ hq1_ge1 (by omega)
        _ < (K0 ^ 1441) ^ 1438 * (K0 ^ 480) ^ 962 := hcomb
        _ = K0 ^ 2533918 := hR
    have hq1e6 : ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ 6 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 453127) hcoeff (by decide)
    have hq1_6 : (q₁ : ℝ) < K0 ^ 6 :=
      lt_of_le_of_lt (by exact_mod_cast (Nat.le_self_pow (by omega : e₁ ≠ 0) q₁)) hq1e6
    have hq2_3 : (q₂ : ℝ) < K0 ^ 3 := by
      have h1438 : (q₂ : ℝ) ^ 1438 < K0 ^ 3366 := by
        calc (q₂ : ℝ) ^ 1438 < K0 ^ 480 * (q₁ : ℝ) ^ 481 := hq2_abc
          _ < K0 ^ 480 * (K0 ^ 6) ^ 481 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_6 (by positivity) (by decide)) (by positivity)
          _ = K0 ^ 3366 := by rw [← pow_mul, ← pow_add]
      exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 1438) h1438 (by decide)
    exact hq0_of_q1e 6 3 hq1e6 hq2_3 (by decide)

/-- **[Bloc 2 — Thm 4 (`Case II` — scission `1 + 1` sur `{q₁, q₂}` à `N = 480`, `EffectiveABC` seul)]** :
Valable pour **TOUT `g ≥ 1`** dès `2 ≤ e₁` et `2 ≤ e₂` : `(radical P.index : ℝ) < K (1 / 480) ^ 61`. -/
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
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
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
  have hordered : ∀ (a₁ a₂ ea eb ba bb : ℕ),
      a₁.Prime → a₂.Prime → a₁ ≠ a₂ →
      2 ≤ ea → 2 ≤ eb → bb ≤ 2 * ea →
      σ 1 (a₁ ^ (2 * ea)) = q₀ * a₂ ^ ba →
      σ 1 (a₂ ^ (2 * eb)) = q₀ * a₁ ^ bb →
      (a₁ - 1) * a₂ ^ ba ≤ (a₂ - 1) * a₁ ^ bb →
      (q₀ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ) < K0 ^ 61 := by
    intro a₁ a₂ ea eb ba bb ha₁ ha₂ hne12' hea heb hbb hσ₁ hσ₂ hord
    have helim := goormaghtigh_two_prime_elim_e1o3 K hABC 480 (by decide)
      hq₀_p ha₁ ha₂ hne12' (by omega) hbb hσ₁ hσ₂ hord
    change ((q₀ * a₂ ^ ba : ℕ) : ℝ) ^ 479 < K0 ^ 480 * (a₁ : ℝ) ^ 482 * (a₂ : ℝ) ^ 963 at helim
    have habc2 : (a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2) < K0 ^ 480 * (q₀ : ℝ) ^ 481 * (a₁ : ℝ) ^ 481 := by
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
      change ((a₂ ^ (2 * eb + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((a₂ ^ 2 * q₀ * a₁ : ℕ) : ℝ) ^ 481 at habc
      have hsp : (a₂ : ℝ) ^ (480 * (2 * eb + 1)) = (a₂ : ℝ) ^ 962 * (a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2) := by
        rw [← pow_add]; congr 1; omega
      have h1 : (a₂ : ℝ) ^ 962 * (a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2) <
          (a₂ : ℝ) ^ 962 * (K0 ^ 480 * (q₀ : ℝ) ^ 481 * (a₁ : ℝ) ^ 481) := by
        calc (a₂ : ℝ) ^ 962 * (a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2)
            = ((a₂ ^ (2 * eb + 1) : ℕ) : ℝ) ^ 480 := by rw [← hsp]; push_cast; rw [← pow_mul, mul_comm]
          _ < K0 ^ 480 * ((a₂ ^ 2 * q₀ * a₁ : ℕ) : ℝ) ^ 481 := habc
          _ = (a₂ : ℝ) ^ 962 * (K0 ^ 480 * (q₀ : ℝ) ^ 481 * (a₁ : ℝ) ^ 481) := by
              push_cast; rw [mul_pow, mul_pow, ← pow_mul]; ac_rfl
      exact lt_of_mul_lt_mul_left h1 (by positivity)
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
        (q₀ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ) < K0 ^ 61 := by
      intro ea_m eb_m ba_m c2 c1 c0 hea_m heb_m hba_m A2 B1 D1 C2 hD1_pos hdet hc2 hc1 hc0 hsum
      have ha2_ge1 : (1 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha₂.pos
      have ha1_D1 : (a₁ : ℝ) ^ D1 < K0 ^ 480 * (a₂ : ℝ) ^ 963 := by
        have hlt_s : (a₁ : ℝ) ^ (2 * ea_m) < ((q₀ * a₂ ^ ba : ℕ) : ℝ) := by
          exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right ha₁.pos (by omega))
            (hσ₁ ▸ prime_pow_lt_sigma_e1o3 ha₁ (by omega)))
        have hp := lt_trans (pow_lt_pow_left₀ hlt_s (by positivity) (by decide : 479 ≠ 0)) helim
        have hsp : ((a₁ : ℝ) ^ (2 * ea_m)) ^ 479 = (a₁ : ℝ) ^ 482 * (a₁ : ℝ) ^ D1 := by
          rw [← pow_mul, ← pow_add]; congr 1; dsimp only [D1]; omega
        have hR : K0 ^ 480 * (a₁ : ℝ) ^ 482 * (a₂ : ℝ) ^ 963 =
            (a₁ : ℝ) ^ 482 * (K0 ^ 480 * (a₂ : ℝ) ^ 963) := by ac_rfl
        rw [hsp, hR] at hp
        exact lt_of_mul_lt_mul_left hp (by positivity)
      have ha2_A2 : (a₂ : ℝ) ^ A2 < K0 ^ 460800 * (a₁ : ℝ) ^ B1 := by
        have h1 := pow_lt_pow_left₀ habc2 (by positivity) (by decide : 479 ≠ 0)
        have h2 := pow_lt_pow_left₀ helim (by positivity) (by decide : 481 ≠ 0)
        have hmul := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
        have hA2_le : 481 * 963 + A2 ≤ 479 * (480 * (2 * eb - 1) - 2) + 481 * 479 * ba := by
          have hba1 : 481 * 479 * ba_m ≤ 481 * 479 * ba := Nat.mul_le_mul_left _ hba_m
          have hA2_def : 481 * 963 + A2 = 479 * (480 * (2 * eb_m - 1) - 2 + 481 * ba_m) := by
            dsimp only [A2]; omega
          nlinarith
        have hL_le : ((q₀ : ℝ) ^ (481 * 479) * (a₂ : ℝ) ^ (481 * 963)) * (a₂ : ℝ) ^ A2 ≤
            ((a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2)) ^ 479 * (((q₀ * a₂ ^ ba : ℕ) : ℝ) ^ 479) ^ 481 := by
          push_cast
          have hrew : ((a₂ : ℝ) ^ (480 * (2 * eb - 1) - 2)) ^ 479 * (((q₀ : ℝ) * (a₂ : ℝ) ^ ba) ^ 479) ^ 481 =
              (q₀ : ℝ) ^ (481 * 479) * (a₂ : ℝ) ^ (479 * (480 * (2 * eb - 1) - 2) + 481 * 479 * ba) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
            have hq2e : (a₂ : ℝ) ^ ((480 * (2 * eb - 1) - 2) * 479) * (a₂ : ℝ) ^ (ba * 479 * 481) =
                (a₂ : ℝ) ^ (479 * (480 * (2 * eb - 1) - 2) + 481 * 479 * ba) := by
              rw [← pow_add]; congr 1; ring
            rw [← mul_assoc, mul_comm ((a₂ : ℝ) ^ _), mul_assoc, hq2e, mul_comm 479 481]
          rw [hrew, mul_assoc, ← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha2_ge1 hA2_le) (by positivity)
        have hR_eq : (K0 ^ 480 * (q₀ : ℝ) ^ 481 * (a₁ : ℝ) ^ 481) ^ 479 *
              (K0 ^ 480 * (a₁ : ℝ) ^ 482 * (a₂ : ℝ) ^ 963) ^ 481 =
            ((q₀ : ℝ) ^ (481 * 479) * (a₂ : ℝ) ^ (481 * 963)) * (K0 ^ 460800 * (a₁ : ℝ) ^ B1) := by
          dsimp only [B1]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            ← pow_mul, ← pow_mul, ← pow_mul]
          have hK : K0 ^ (480 * 479) * K0 ^ (480 * 481) = K0 ^ 460800 := by rw [← pow_add]
          have ha1 : (a₁ : ℝ) ^ (481 * 479) * (a₁ : ℝ) ^ (482 * 481) = (a₁ : ℝ) ^ (481 * 961) := by rw [← pow_add]
          rw [← hK, ← ha1, mul_comm 963 481]; ac_rfl
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hL_le (hR_eq ▸ hmul)) (by positivity)
      have ha2_c2 : (a₂ : ℝ) < K0 ^ c2 := by
        have hcomb := real_pow_elim_two_e1o3 (by positivity : (0 : ℝ) < (a₂ : ℝ))
          (by positivity : (0 : ℝ) < (a₁ : ℝ)) (by positivity) (by positivity)
          hD1_pos (by decide : 0 < B1) ha2_A2 ha1_D1 hdet.le
        have hR : (K0 ^ 460800) ^ D1 * (K0 ^ 480) ^ B1 = K0 ^ (460800 * D1 + 480 * B1) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by omega) (hR ▸ hcomb) hc2
      have ha1_c1 : (a₁ : ℝ) < K0 ^ c1 := by
        have h1 : (a₁ : ℝ) ^ D1 < K0 ^ (480 + C2 * c2) := by
          calc (a₁ : ℝ) ^ D1 < K0 ^ 480 * (a₂ : ℝ) ^ 963 := ha1_D1
            _ < K0 ^ 480 * (K0 ^ c2) ^ 963 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha2_c2 (by positivity) (by decide)) (by positivity)
            _ = K0 ^ (480 + C2 * c2) := by dsimp only [C2]; rw [← pow_mul, ← pow_add, mul_comm c2 963]
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 hD1_pos h1 hc1
      have hq0_c0 : (q₀ : ℝ) < K0 ^ c0 := by
        have h1 : (q₀ : ℝ) ^ 479 < K0 ^ (480 + 482 * c1 + 963 * c2) := by
          calc (q₀ : ℝ) ^ 479 ≤ ((q₀ : ℝ) * (a₂ : ℝ) ^ ba) ^ 479 := by
                rw [mul_pow]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ ha2_ge1))
            _ = ((q₀ * a₂ ^ ba : ℕ) : ℝ) ^ 479 := by push_cast; rfl
            _ < K0 ^ 480 * (a₁ : ℝ) ^ 482 * (a₂ : ℝ) ^ 963 := helim
            _ < K0 ^ 480 * (K0 ^ c1) ^ 482 * (K0 ^ c2) ^ 963 :=
                mul_lt_mul'' (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha1_c1 (by positivity) (by decide)) (by positivity))
                  (pow_lt_pow_left₀ ha2_c2 (by positivity) (by decide)) (by positivity) (by positivity)
            _ = K0 ^ (480 + 482 * c1 + 963 * c2) := by
                rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_comm c1 482, mul_comm c2 963]
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 479) h1 hc0
      calc (q₀ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ)
          < K0 ^ c0 * K0 ^ c1 * K0 ^ c2 :=
            mul_lt_mul'' (mul_lt_mul'' hq0_c0 ha1_c1 (by positivity) (by positivity)) ha2_c2
              (by positivity) (by positivity)
        _ = K0 ^ (c0 + c1 + c2) := by rw [← pow_add, ← pow_add]
        _ ≤ K0 ^ 61 := pow_le_pow_right₀ hK1 hsum
    rcases (by omega : 3 ≤ eb ∨ (eb = 2 ∧ 1 ≤ ba) ∨ (eb = 2 ∧ ba = 0 ∧ 3 ≤ ea) ∨ (eb = 2 ∧ ba = 0 ∧ ea = 2)) with
        heb3 | ⟨_, hba1⟩ | ⟨_, _, hea3⟩ | ⟨rfl, rfl, rfl⟩
    · exact hsolve 2 3 0 2 2 8 hea heb3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hsolve 2 2 1 5 4 16 hea heb hba1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hsolve 3 2 0 15 7 39 hea3 heb (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exfalso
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
        · have := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
          have := Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)
          have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0); omega
        · have := Nat.pow_lt_pow_left hgt (by decide : 4 ≠ 0)
          have := Nat.pow_lt_pow_left hgt (by decide : 3 ≠ 0)
          have := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0); omega
      · have ha1_dvd : a₁ ∣ a₂ ^ 4 + a₂ ^ 3 + a₂ ^ 2 + a₂ + 1 := by
          rw [← hphi5_2, hσ₂]; exact dvd_mul_of_dvd_right (dvd_pow_self a₁ (by omega)) _
        rcases cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.1 a₁ a₂ ha₁ ha1_dvd with rfl | hmod5
        · rw [hphi5_1] at hσ₁
          have h781 : q₀ = 781 := by omega
          rw [h781] at hq₀_p; exact absurd hq₀_p (by norm_num)
        · have h5dvd : 5 ∣ q₀ := by
            rw [← hσ₁, hphi5_1]
            have hm : ∀ k : ℕ, a₁ ^ k % 5 = 1 := fun k ↦ by
              induction k with
              | zero => decide
              | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hmod5]
            apply Nat.dvd_of_mod_eq_zero
            calc (a₁ ^ 4 + a₁ ^ 3 + a₁ ^ 2 + a₁ + 1) % 5
                = (a₁ ^ 4 % 5 + a₁ ^ 3 % 5 + a₁ ^ 2 % 5 + a₁ % 5 + 1) % 5 := by simp only [Nat.add_mod, Nat.mod_mod]
              _ = 0 := by rw [hm 4, hm 3, hm 2, hm 1]
          have hq0_5 : q₀ = 5 := (hq₀_p.eq_one_or_self_of_dvd 5 h5dvd).resolve_left (by decide) |>.symm
          have hge16 : 16 < q₀ := by
            rw [← hσ₁, hphi5_1]
            have : 16 ≤ a₁ ^ 4 := calc 16 = 2 ^ 4 := by decide
              _ ≤ a₁ ^ 4 := Nat.pow_le_pow_left ha₁.two_le 4
            omega
          omega
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₂_m hne02.symm
  have hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, q₁, q₂} := fun x hx p hp ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hx, (index_pos_e1o3 P).ne'⟩
  have hσ1_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hq₁_p _) (hsub_of _ hσ1_dvd)
  have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hq₂_p _) (hsub_of _ hσ2_dvd)
  rw [hv1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₁_p), pow_zero, mul_one] at hσ1_eq
  rw [hv2, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₂_p), pow_zero, mul_one] at hσ2_eq
  set b₁ := (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂
  set b₂ := (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁
  have hb1_le : b₁ ≤ 2 * P.m.factorization q₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hq₁_p _).ne' (index_pos_e1o3 P).ne').mpr hσ1_dvd q₂
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₂
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2; omega
  have hb2_le : b₂ ≤ 2 * P.m.factorization q₁ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hq₂_p _).ne' (index_pos_e1o3 P).ne').mpr hσ2_dvd q₁
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₁
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2; omega
  rw [hrad_eq]; push_cast
  rcases le_total ((q₁ - 1) * q₂ ^ b₁) ((q₂ - 1) * q₁ ^ b₂) with hle | hge
  · exact hordered q₁ q₂ _ _ b₁ b₂ hq₁_p hq₂_p hne12 he1 he2 hb2_le hσ1_eq hσ2_eq hle
  · have h := hordered q₂ q₁ _ _ b₂ b₁ hq₂_p hq₁_p hne12.symm he2 he1 hb1_le hσ2_eq hσ1_eq hge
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
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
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
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₂_m hne02.symm
  have hσr_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hr_m hne0r.symm
  have hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, q₁, q₂} := fun x hx p hp ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hx, (index_pos_e1o3 P).ne'⟩
  have hσ1_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hq₁_p _) (hsub_of _ hσ1_dvd)
  have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hq₂_p _) (hsub_of _ hσ2_dvd)
  have hσr_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hr_p _) (hsub_of _ hσr_dvd)
  rw [hv1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₁_p), pow_zero, mul_one] at hσ1_eq
  rw [hv2, pow_zero, one_mul, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₂_p), pow_zero, mul_one] at hσ2_eq
  rw [hvr, pow_one] at hσr_eq
  set b₁ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
  set c := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
  set ar := (σ 1 (r ^ (2 * er))).factorization q₁
  set br := (σ 1 (r ^ (2 * er))).factorization q₂
  have hb1_le : b₁ ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hq₁_p _).ne' (index_pos_e1o3 P).ne').mpr hσ1_dvd q₂
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₂
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2; omega
  have hq12_bds : (q₁ : ℝ) < K0 ^ 4 ∧ (q₂ : ℝ) < K0 ^ 5 ∧ ((q₂ ^ (2 * e₂) : ℕ) : ℝ) < K0 ^ 10 := by
    rcases (by omega : e₂ = 1 ∨ 2 ≤ e₂) with he2_1 | he2_2
    · have hphi3 : q₂ ^ 2 + q₂ + 1 = q₁ ^ c := by
        have h := hσ2_eq
        rw [he2_1, mul_one, sigma_one_prime_pow hq₂_p] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
      have hc_odd := (phi3_odd_prime_pow_ge_three_effective_abc K hABC hq₂_p hq₁_p hq₂_odd (by omega) hphi3).1.1
      have hc3 : 3 ≤ c := by have := Nat.odd_iff.mp hc_odd; omega
      obtain ⟨hq1c, hq2_5⟩ := phi3_odd_prime_pow_ge_three_n480_e1o3 K hABC hq₂_p hq₁_p hq₂_odd hc3 hphi3
      change ((q₁ ^ c : ℕ) : ℝ) < K0 ^ 10 at hq1c
      change (q₂ : ℝ) < K0 ^ 5 at hq2_5
      have hq1_4 : (q₁ : ℝ) < K0 ^ 4 :=
        lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 3)
          (lt_of_le_of_lt (by exact_mod_cast (Nat.pow_le_pow_right hq₁_p.pos hc3)) hq1c) (by decide)
      have hq2_2e : ((q₂ ^ (2 * e₂) : ℕ) : ℝ) < K0 ^ 10 := by
        rw [he2_1, mul_one]; push_cast
        calc (q₂ : ℝ) ^ 2 < (K0 ^ 5) ^ 2 := pow_lt_pow_left₀ hq2_5 (by positivity) (by decide)
          _ = K0 ^ 10 := by rw [← pow_mul]
      exact ⟨hq1_4, hq2_5, hq2_2e⟩
    · have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂)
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
      change ((q₂ ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 481 at habc
      have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
      have hq1_sq : (q₁ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ (2 * e₂) := by
        exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos hc2)
          (hσ2_eq ▸ sigma_prime_pow_lt_two_pow_e1o3 hq₂_p))
      have hR2 : ((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ (2 * e₂ + 4) := by
        push_cast
        calc ((q₂ : ℝ) ^ 2 * (q₁ : ℝ)) ^ 2 = (q₂ : ℝ) ^ 4 * (q₁ : ℝ) ^ 2 := by ring
          _ < (q₂ : ℝ) ^ 4 * (2 * (q₂ : ℝ) ^ (2 * e₂)) := by gcongr
          _ = 2 * (q₂ : ℝ) ^ (2 * e₂ + 4) := by rw [pow_add]; ring
      have hstep : (q₂ : ℝ) ^ (962 * e₂ + 1924) * (q₂ : ℝ) ^ (958 * e₂ - 964) <
          (q₂ : ℝ) ^ (962 * e₂ + 1924) * K0 ^ 1441 := by
        have hL : (q₂ : ℝ) ^ (962 * e₂ + 1924) * (q₂ : ℝ) ^ (958 * e₂ - 964) =
            (((q₂ ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480) ^ 2 := by
          push_cast; rw [← pow_add, ← pow_mul, ← pow_mul]; congr 1; omega
        have h2K : (2 : ℝ) ^ 481 < K0 ^ 481 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
        have hR0 : (K0 ^ 480 * ((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 481) ^ 2 =
            K0 ^ 960 * (((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 2) ^ 481 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 481 2]
        have hB : K0 ^ 960 * K0 ^ 481 * (q₂ : ℝ) ^ (962 * e₂ + 1924) =
            (q₂ : ℝ) ^ (962 * e₂ + 1924) * K0 ^ 1441 := by
          rw [← pow_add, show 960 + 481 = 1441 by decide]; ac_rfl
        rw [hL, ← hB]
        calc (((q₂ ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480) ^ 2
            < K0 ^ 960 * (((q₂ ^ 2 * q₁ : ℕ) : ℝ) ^ 2) ^ 481 := hR0 ▸ hsq
          _ < K0 ^ 960 * (2 * (q₂ : ℝ) ^ (2 * e₂ + 4)) ^ 481 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR2 (by positivity) (by decide)) (by positivity)
          _ = K0 ^ 960 * (2 : ℝ) ^ 481 * (q₂ : ℝ) ^ (962 * e₂ + 1924) := by
              rw [mul_pow, ← pow_mul, ← mul_assoc]; congr 2; congr 1; omega
          _ < K0 ^ 960 * K0 ^ 481 * (q₂ : ℝ) ^ (962 * e₂ + 1924) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2K (by positivity)) (by positivity)
      have hq2_red := lt_of_mul_lt_mul_left hstep (by positivity)
      have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_p.pos
      have h238 : ((q₂ ^ (2 * e₂) : ℕ) : ℝ) ^ 238 < K0 ^ 1441 := by
        calc ((q₂ ^ (2 * e₂) : ℕ) : ℝ) ^ 238 = (q₂ : ℝ) ^ (476 * e₂) := by push_cast; rw [← pow_mul]; congr 1; ring
          _ ≤ (q₂ : ℝ) ^ (958 * e₂ - 964) := pow_le_pow_right₀ hq2_ge1 (by omega)
          _ < K0 ^ 1441 := hq2_red
      have hq2_2e7 : ((q₂ ^ (2 * e₂) : ℕ) : ℝ) < K0 ^ 7 :=
        lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 238) h238 (by decide)
      have hq1_4 : (q₁ : ℝ) < K0 ^ 4 := by
        have hsq1 : (q₁ : ℝ) ^ 2 < K0 ^ 8 := by
          calc (q₁ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ (2 * e₂) := hq1_sq
            _ < K0 * K0 ^ 7 := mul_lt_mul'' (by linarith) (by simpa only [Nat.cast_pow] using hq2_2e7)
                (by positivity) (by positivity)
            _ = K0 ^ 8 := by rw [← pow_succ']
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 2) hsq1 (by decide)
      have hq2_5 : (q₂ : ℝ) < K0 ^ 5 :=
        lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 4)
          (lt_of_le_of_lt (by exact_mod_cast (Nat.pow_le_pow_right hq₂_p.pos (by omega : 4 ≤ 2 * e₂))) hq2_2e7)
          (by decide)
      exact ⟨hq1_4, hq2_5, lt_of_lt_of_le hq2_2e7 (pow_le_pow_right₀ hK1 (by decide))⟩
  obtain ⟨hq1_4, hq2_5, hq2_2e10⟩ := hq12_bds
  have helim := goormaghtigh_three_prime_elim_e1o3 K hABC 480 (by decide)
    hq₀_p hq₁_p hq₂_p hr_p hne1r hne12 hne2r hσ1_eq hσr_eq
  have hq0_52 : (q₀ : ℝ) < K0 ^ 52 := by
    rcases helim with ⟨_, hEA_old⟩ | ⟨hr_sub, hEB⟩
    · have hlt_q0 : q₁ ^ ar * q₂ ^ br < q₀ := by
        have hmul : q₀ * (q₁ ^ ar * q₂ ^ br) < q₀ * q₀ := by
          calc q₀ * (q₁ ^ ar * q₂ ^ br) = σ 1 (r ^ (2 * er)) := by rw [hσr_eq]; ring
            _ < q₀ ^ 2 := hσr_lt_q02
            _ = q₀ * q₀ := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hE : (q₀ : ℝ) ^ 479 < K0 ^ 480 * (r : ℝ) ^ 963 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481 := by
        simpa [K0] using hEA_old hlt_q0
      have hE_K : (q₀ : ℝ) ^ 479 < K0 ^ 4813 * (r : ℝ) ^ 963 := by
        calc (q₀ : ℝ) ^ 479 < K0 ^ 480 * (r : ℝ) ^ 963 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481 := hE
          _ < K0 ^ 480 * (r : ℝ) ^ 963 * (K0 ^ 4) ^ 482 * (K0 ^ 5) ^ 481 := by gcongr
          _ = K0 ^ 4813 * (r : ℝ) ^ 963 := by
              rw [← pow_mul, ← pow_mul]
              have hK : K0 ^ 480 * K0 ^ (4 * 482) * K0 ^ (5 * 481) = K0 ^ 4813 := by rw [← pow_add, ← pow_add]
              rw [← hK]; ac_rfl
      have hR_K : (r : ℝ) ^ 1438 < K0 ^ 4809 * (q₀ : ℝ) ^ 481 := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er)
        rw [hσr_eq] at hgeom
        have hrad_le : radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1)) ≤ r ^ 2 * q₀ * q₁ * q₂ := by
          have hpos : 0 < (r - 1) * r * q₀ * q₁ * q₂ :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hr_p.two_le; omega) hr_p.pos) hq₀_p.pos) hq₁_p.pos) hq₂_p.pos
          have hd1 : radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1)) ∣ (r - 1) * r * q₀ * q₁ * q₂ := by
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
        change ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((r ^ 2 * q₀ * q₁ * q₂ : ℕ) : ℝ) ^ 481 at habc
        have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_p.pos
        have h1 : (r : ℝ) ^ 962 * (r : ℝ) ^ 1438 < (r : ℝ) ^ 962 * (K0 ^ 4809 * (q₀ : ℝ) ^ 481) := by
          calc (r : ℝ) ^ 962 * (r : ℝ) ^ 1438 = (r : ℝ) ^ 2400 := by rw [← pow_add]
            _ ≤ (r : ℝ) ^ (480 * (2 * er + 1)) := pow_le_pow_right₀ hr_ge1 (by omega)
            _ = ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 := by push_cast; rw [← pow_mul, mul_comm]
            _ < K0 ^ 480 * ((r ^ 2 * q₀ * q₁ * q₂ : ℕ) : ℝ) ^ 481 := habc
            _ = (r : ℝ) ^ 962 * (K0 ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * (q₂ : ℝ) ^ 481) := by
                push_cast; rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ac_rfl
            _ < (r : ℝ) ^ 962 * (K0 ^ 480 * (q₀ : ℝ) ^ 481 * (K0 ^ 4) ^ 481 * (K0 ^ 5) ^ 481) := by gcongr
            _ = (r : ℝ) ^ 962 * (K0 ^ 4809 * (q₀ : ℝ) ^ 481) := by
                rw [← pow_mul, ← pow_mul]
                have hK : K0 ^ 480 * K0 ^ (4 * 481) * K0 ^ (5 * 481) = K0 ^ 4809 := by rw [← pow_add, ← pow_add]
                congr 1; rw [← hK]; ac_rfl
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      have hcomb := real_pow_elim_two_e1o3 (by positivity : (0 : ℝ) < (q₀ : ℝ))
        (by positivity : (0 : ℝ) < (r : ℝ)) (by positivity) (by positivity)
        (by decide : 0 < 1438) (by decide : 0 < 963) hE_K hR_K (by decide)
      have hR : (K0 ^ 4813) ^ 1438 * (K0 ^ 4809) ^ 963 = K0 ^ 11552161 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 225599) (hR ▸ hcomb) (by decide)
    · have hb1p_le : b₁ - min b₁ br ≤ 2 * e₂ := by omega
      have hq2_b1p : ((q₂ ^ (b₁ - min b₁ br) : ℕ) : ℝ) < K0 ^ 10 :=
        lt_of_le_of_lt (by exact_mod_cast (Nat.pow_le_pow_right hq₂_p.pos hb1p_le)) hq2_2e10
      have hr_14 : (r : ℝ) < K0 ^ 14 := by
        have hr_le : r ≤ q₁ * q₂ ^ (b₁ - min b₁ br) := by
          have h1 : 1 ≤ q₂ ^ (b₁ - min b₁ br) := pow_pos hq₂_p.pos _
          have h2 : (q₁ - 1) * q₂ ^ (b₁ - min b₁ br) + 1 ≤ q₁ * q₂ ^ (b₁ - min b₁ br) := by
            zify [hq₁_p.pos]; nlinarith
          omega
        calc (r : ℝ) ≤ (q₁ : ℝ) * ((q₂ ^ (b₁ - min b₁ br) : ℕ) : ℝ) := by exact_mod_cast hr_le
          _ < K0 ^ 4 * K0 ^ 10 := mul_lt_mul'' hq1_4 hq2_b1p (by positivity) (by positivity)
          _ = K0 ^ 14 := by rw [← pow_add]
      have hEB' : (q₀ : ℝ) ^ 480 < K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) := by
        simpa [K0] using hEB
      have hq0_480 : (q₀ : ℝ) ^ 480 < K0 ^ 13495 := by
        have hq2_sp : (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) = ((q₂ ^ (b₁ - min b₁ br) : ℕ) : ℝ) * (q₂ : ℝ) ^ 481 := by
          push_cast; rw [pow_add]
        have hK : K0 ^ 480 * K0 ^ (14 * 482) * K0 ^ (4 * 963) * K0 ^ 10 * K0 ^ (5 * 481) = K0 ^ 13495 := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        calc (q₀ : ℝ) ^ 480 < K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) := hEB'
          _ = K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * ((q₂ ^ (b₁ - min b₁ br) : ℕ) : ℝ) * (q₂ : ℝ) ^ 481 := by
              rw [hq2_sp]; ac_rfl
          _ < K0 ^ 480 * (K0 ^ 14) ^ 482 * (K0 ^ 4) ^ 963 * K0 ^ 10 * (K0 ^ 5) ^ 481 := by gcongr
          _ = K0 ^ 13495 := by rw [← pow_mul, ← pow_mul, ← pow_mul, hK]
      exact lt_of_lt_of_le (lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 480) hq0_480 (by decide))
        (pow_le_pow_right₀ hK1 (by decide))
  have hrad_eq : radical P.index = q₀ * q₁ * q₂ := by
    unfold radical; rw [hpf, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring
  rw [hrad_eq]; push_cast
  calc (q₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)
      < K0 ^ 52 * K0 ^ 4 * K0 ^ 5 :=
        mul_lt_mul'' (mul_lt_mul'' hq0_52 hq1_4 (by positivity) (by positivity)) hq2_5
          (by positivity) (by positivity)
    _ = K0 ^ 61 := by rw [← pow_add, ← pow_add]

/-! ### Bloc 3 — Fermeture `Case III-B` (`c = 1`) & Théorème Maître `100 %` `ω(d) = 3, e₀ = 1` (`N = 480`) -/

/-- Auxiliaire `Case III-B` (`c = 1`, `q₁ = σ(q₂^(2e₂))`, `3 ≤ e₁`, `2 ≤ er`) à `N = 480` :
`(radical P.index : ℝ) < K (1 / 480) ^ 107`. -/
private theorem alpha_one_omega_three_split_pure_v_c_one_n480_e1o3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ q₂ r : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, q₂})
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (hr_pure : r ∈ P.m.primeFactors \ P.index.primeFactors)
    (he1_3 : 3 ≤ P.m.factorization q₁) (her_2 : 2 ≤ P.m.factorization r)
    (hv1 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1)
    (hv2 : (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀ = 0)
    (hvr : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1)
    (hc1 : (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ = 1) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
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
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set er := P.m.factorization r
  have he2_1 : 1 ≤ e₂ := (hq₂_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₂_m)
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₂_m hne02.symm
  have hσr_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hr_m hne0r.symm
  have hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, q₁, q₂} := fun x hx p hp ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hx, (index_pos_e1o3 P).ne'⟩
  have hσ1_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hq₁_p _) (hsub_of _ hσ1_dvd)
  have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hq₂_p _) (hsub_of _ hσ2_dvd)
  have hσr_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hr_p _) (hsub_of _ hσr_dvd)
  rw [hv1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₁_p), pow_zero, mul_one] at hσ1_eq
  rw [hv2, pow_zero, one_mul, hc1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₂_p),
    pow_zero, mul_one] at hσ2_eq
  rw [hvr, pow_one] at hσr_eq
  set b₁ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
  set ar := (σ 1 (r ^ (2 * er))).factorization q₁
  set br := (σ 1 (r ^ (2 * er))).factorization q₂
  have hb1_le : b₁ ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hq₁_p _).ne' (index_pos_e1o3 P).ne').mpr hσ1_dvd q₂
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₂
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2; omega
  have hbr_le : br ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hr_p _).ne' (index_pos_e1o3 P).ne').mpr hσr_dvd q₂
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₂
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2; omega
  have hq2_2e2_lt_q1 : q₂ ^ (2 * e₂) < q₁ := hσ2_eq ▸ prime_pow_lt_sigma_e1o3 hq₂_p (by omega)
  have hq2_sq_lt_q1 : (q₂ : ℝ) ^ 2 < (q₁ : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right hq₂_p.pos (by omega : 2 ≤ 2 * e₂)) hq2_2e2_lt_q1)
  have hq1_2e1_sub1_lt_q0 : q₁ ^ (2 * e₁ - 1) < q₀ := by
    have hmul : q₁ * q₁ ^ (2 * e₁ - 1) < q₁ * q₀ := by
      have h1 : q₁ ^ (2 * e₁) < q₀ * q₂ ^ b₁ := hσ1_eq ▸ prime_pow_lt_sigma_e1o3 hq₁_p (by omega)
      have h2 : q₂ ^ b₁ < q₁ := lt_of_le_of_lt (Nat.pow_le_pow_right hq₂_p.pos hb1_le) hq2_2e2_lt_q1
      have h3 : q₀ * q₂ ^ b₁ < q₀ * q₁ := Nat.mul_lt_mul_of_pos_left h2 hq₀_p.pos
      rw [← pow_succ', show (2 * e₁ - 1) + 1 = 2 * e₁ by omega]; linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq1_5_lt_q0 : (q₁ : ℝ) ^ 5 < (q₀ : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega : 5 ≤ 2 * e₁ - 1)) hq1_2e1_sub1_lt_q0)
  have helim := goormaghtigh_three_prime_elim_e1o3 K hABC 480 (by decide)
    hq₀_p hq₁_p hq₂_p hr_p hne1r hne12 hne2r hσ1_eq hσr_eq
  -- Prove `(q₀ : ℝ) < K0 ^ 82` across Case E-B and Branches [1], [2], [3], [4a], [4b], [4c]!
  have hq0_82 : (q₀ : ℝ) < K0 ^ 82 := by
    rcases helim with ⟨hEsh, _⟩ | ⟨hr_sub, hEB⟩
    · -- Case E-A: first prove `(R)`: `r^(960*er - 482) < K0^480 * q₀^481 * q₁^481 * (if br = 0 then 1 else q₂^481)`
      have hR_gen : (r : ℝ) ^ (960 * er - 482) <
          K0 ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481) := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er)
        rw [hσr_eq] at hgeom
        set f2 : ℕ := if br = 0 then 1 else q₂
        have hf2_pos : 0 < f2 := by dsimp only [f2]; split_ifs; · exact Nat.one_pos; · exact hq₂_p.pos
        have hrad_le : radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1)) ≤
            r ^ 2 * q₀ * q₁ * f2 := by
          have hpos : 0 < (r - 1) * r * q₀ * q₁ * f2 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hr_p.two_le; omega) hr_p.pos) hq₀_p.pos) hq₁_p.pos) hf2_pos
          have hd1 : radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1)) ∣ (r - 1) * r * q₀ * q₁ * f2 := by
            refine radical_dvd_of_prime_dvd_e1o3 hpos fun p hp hd ↦ ?_
            rw [one_mul] at hd
            rcases hp.dvd_mul.mp hd with h1 | hrp
            · rcases hp.dvd_mul.mp h1 with hsub | hfac
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _) _
              · rcases hp.dvd_mul.mp hfac with h01 | h2p
                · rcases hp.dvd_mul.mp h01 with h0d | h1p
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h0d _) _) _
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h1p) _) _
                · have hbr_ne : br ≠ 0 := fun hz ↦ by rw [hz, pow_zero] at h2p; exact hp.not_dvd_one h2p
                  have hf2_eq : f2 = q₂ := by dsimp only [f2]; split_ifs; · contradiction; · rfl
                  rw [hf2_eq]; exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h2p) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hrp) _) _) _) _
          calc radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1))
              ≤ (r - 1) * r * q₀ * q₁ * f2 := Nat.le_of_dvd hpos hd1
            _ ≤ r * r * q₀ * q₁ * f2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))))
            _ = r ^ 2 * q₀ * q₁ * f2 := by ring
        have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
          (Nat.mul_pos (by have := hr_p.two_le; omega) (Nat.mul_pos (Nat.mul_pos hq₀_p.pos (pow_pos hq₁_p.pos ar)) (pow_pos hq₂_p.pos br)))
          hgeom (Nat.coprime_one_left _) hrad_le (by decide)
        change ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((r ^ 2 * q₀ * q₁ * f2 : ℕ) : ℝ) ^ 481 at habc
        have hsp : (r : ℝ) ^ (480 * (2 * er + 1)) = (r : ℝ) ^ 962 * (r : ℝ) ^ (960 * er - 482) := by
          rw [← pow_add]; congr 1; omega
        have hf2_cast : ((f2 : ℕ) : ℝ) ^ 481 = if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481 := by
          dsimp only [f2]; split_ifs <;> simp
        have h1 : (r : ℝ) ^ 962 * (r : ℝ) ^ (960 * er - 482) <
            (r : ℝ) ^ 962 * (K0 ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481)) := by
          calc (r : ℝ) ^ 962 * (r : ℝ) ^ (960 * er - 482)
              = ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 := by rw [← hsp]; push_cast; rw [← pow_mul, mul_comm]
            _ < K0 ^ 480 * ((r ^ 2 * q₀ * q₁ * f2 : ℕ) : ℝ) ^ 481 := habc
            _ = (r : ℝ) ^ 962 * (K0 ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * ((f2 : ℕ) : ℝ) ^ 481) := by
                push_cast; rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ac_rfl
            _ = _ := by rw [hf2_cast]
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      -- Eliminate `r` between `(E_sh)` and `(R)` cleanly!
      have hEsh' : (q₀ : ℝ) ^ 481 <
          K0 ^ 481 * (q₁ : ℝ) ^ 482 * (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) * (r : ℝ) ^ (963 + 2 * er) := by
        have h2K : (2 : ℝ) * K0 ^ 480 < K0 ^ 481 := by
          rw [show (481 : ℕ) = 1 + 480 by decide, pow_add, pow_one]
          exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
        have h1 : (q₀ : ℝ) ^ 481 <
            2 * K0 ^ 480 * (r : ℝ) ^ (963 + 2 * er) * (q₁ : ℝ) ^ 482 * (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) := by
          simpa [K0, show 2 * 480 + 3 + 2 * er = 963 + 2 * er by omega] using hEsh
        have hpos_if : (0 : ℝ) < if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481 := by split_ifs <;> positivity
        calc (q₀ : ℝ) ^ 481 < 2 * K0 ^ 480 * (r : ℝ) ^ (963 + 2 * er) * (q₁ : ℝ) ^ 482 *
              (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) := h1
          _ < K0 ^ 481 * (r : ℝ) ^ (963 + 2 * er) * (q₁ : ℝ) ^ 482 *
              (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2K (by positivity)) (by positivity)) hpos_if
          _ = _ := by ac_rfl
      -- General `(E_sh) + (R)` elimination helper:
      have helim_r : ∀ (A_q2 B_q2 : ℝ), 0 < A_q2 → 0 < B_q2 →
          (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ A_q2 →
          (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ B_q2 →
          (q₀ : ℝ) ^ (481 * ((960 * er - 482) - (963 + 2 * er))) <
            K0 ^ (481 * (960 * er - 482) + 480 * (963 + 2 * er)) *
            (q₁ : ℝ) ^ (482 * (960 * er - 482) + 481 * (963 + 2 * er)) *
            (A_q2 ^ (960 * er - 482) * B_q2 ^ (963 + 2 * er)) := by
        intro A_q2 B_q2 hAp hBp hAle hBle
        have hE1 : (q₀ : ℝ) ^ 481 < (K0 ^ 481 * (q₁ : ℝ) ^ 482 * A_q2) * (r : ℝ) ^ (963 + 2 * er) :=
          lt_of_lt_of_le hEsh' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAle (by positivity)) (by positivity))
        have hR1 : (r : ℝ) ^ (960 * er - 482) < (K0 ^ 480 * (q₁ : ℝ) ^ 481 * B_q2) * (q₀ : ℝ) ^ 481 := by
          have h := lt_of_lt_of_le hR_gen (mul_le_mul_of_nonneg_left hBle (by positivity))
          simpa only [mul_assoc, mul_left_comm, mul_comm] using h
        have hcomb := real_pow_elim_two_e1o3 (by positivity : (0 : ℝ) < (q₀ : ℝ))
          (by positivity : (0 : ℝ) < (r : ℝ)) (by positivity) (by positivity)
          (by omega : 0 < 960 * er - 482) (by omega : 0 < 963 + 2 * er) hE1 hR1 (by omega)
        have hL : (q₀ : ℝ) ^ (481 * (960 * er - 482) - 481 * (963 + 2 * er)) =
            (q₀ : ℝ) ^ (481 * ((960 * er - 482) - (963 + 2 * er))) := by congr 1; rw [Nat.mul_sub_left_distrib]
        have hR : (K0 ^ 481 * (q₁ : ℝ) ^ 482 * A_q2) ^ (960 * er - 482) *
              (K0 ^ 480 * (q₁ : ℝ) ^ 481 * B_q2) ^ (963 + 2 * er) =
            K0 ^ (481 * (960 * er - 482) + 480 * (963 + 2 * er)) *
            (q₁ : ℝ) ^ (482 * (960 * er - 482) + 481 * (963 + 2 * er)) *
            (A_q2 ^ (960 * er - 482) * B_q2 ^ (963 + 2 * er)) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          rw [pow_add, pow_add]; ac_rfl
        rwa [hL, hR] at hcomb
      have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_p.pos
      have hif_le_q2 : ∀ P_dec : Prop, [Decidable P_dec] → (if P_dec then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ (q₂ : ℝ) ^ 481 := by
        intro P_dec _; split_ifs; · exact one_le_pow₀ hq2_ge1; · exact le_rfl
      -- Split on `3 ≤ er` (Branch [1]) vs `er = 2` (Branches [2], [3], [4a], [4b], [4c])!
      rcases (by omega : 3 ≤ er ∨ er = 2) with her3 | her2
      · -- Branch [1]: `3 ≤ er` (uniform for ALL `er ≥ 3`!)
        have hmain := helim_r ((q₂ : ℝ) ^ 481) ((q₂ : ℝ) ^ 481) (by positivity) (by positivity)
          (hif_le_q2 _) (hif_le_q2 _)
        have hq2_comb : ((q₂ : ℝ) ^ 481) ^ (960 * er - 482) * ((q₂ : ℝ) ^ 481) ^ (963 + 2 * er) =
            (q₂ : ℝ) ^ (481 * ((960 * er - 482) + (963 + 2 * er))) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_add]
        rw [hq2_comb] at hmain
        have hsub := real_pow_subst_three_e1o3 (by positivity : (0 : ℝ) < (q₀ : ℝ))
          (by positivity : (0 : ℝ) < (q₁ : ℝ)) (by positivity : (0 : ℝ) < (q₂ : ℝ)) hK_pos
          (by decide : 0 < 5) (by decide : 0 < 2) hmain hq1_5_lt_q0 hq2_sq_lt_q1 (by omega)
        have h9 : (q₀ : ℝ) < K0 ^ 9 :=
          lt_pow_of_pow_lt_pow_e1o3 hK1 (by omega) hsub (by omega)
        exact lt_of_lt_of_le h9 (pow_le_pow_right₀ hK1 (by decide))
      · -- `er = 2`!
        have hmain_er2 : ∀ (A_q2 B_q2 : ℝ), 0 < A_q2 → 0 < B_q2 →
            (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ A_q2 →
            (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ B_q2 →
            (q₀ : ℝ) ^ 226551 < K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243 * (A_q2 ^ 1438 * B_q2 ^ 967) := by
          intro A B hA hB hAle hBle
          simpa only [her2] using helim_r A B hA hB hAle hBle
        have hmain_full : (q₀ : ℝ) ^ 226551 < K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243 * (q₂ : ℝ) ^ 1156805 := by
          have h := hmain_er2 ((q₂ : ℝ) ^ 481) ((q₂ : ℝ) ^ 481) (by positivity) (by positivity)
            (hif_le_q2 _) (hif_le_q2 _)
          have hq2c : ((q₂ : ℝ) ^ 481) ^ 1438 * ((q₂ : ℝ) ^ 481) ^ 967 = (q₂ : ℝ) ^ 1156805 := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
          rwa [hq2c] at h
        -- Branch [2]: `5 ≤ e₁`
        by_cases he1_5 : 5 ≤ e₁
        · have hq1_9 : (q₁ : ℝ) ^ 9 < (q₀ : ℝ) := by
            exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega : 9 ≤ 2 * e₁ - 1)) hq1_2e1_sub1_lt_q0)
          have hsub := real_pow_subst_three_e1o3 (by positivity : (0 : ℝ) < (q₀ : ℝ))
            (by positivity : (0 : ℝ) < (q₁ : ℝ)) (by positivity : (0 : ℝ) < (q₂ : ℝ)) hK_pos
            (by decide : 0 < 9) (by decide : 0 < 2) hmain_full hq1_9 hq2_sq_lt_q1 (by decide)
          have h35 : (q₀ : ℝ) < K0 ^ 35 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 604627) hsub (by decide)
          exact lt_of_lt_of_le h35 (pow_le_pow_right₀ hK1 (by decide))
        · -- Branch [3]: `ar = 0` (direct `r ^ 4 < q₀ * q₁`!)
          by_cases har0 : ar = 0
          · have hr4_lt : (r : ℝ) ^ 4 < (q₀ : ℝ) * (q₁ : ℝ) := by
              have h1 : r ^ 4 < q₀ * q₂ ^ br := by
                have := prime_pow_lt_sigma_e1o3 hr_p (by omega : 1 ≤ 2 * er)
                rw [her2, hσr_eq, har0, pow_zero, mul_one] at this; exact this
              have h2 : q₂ ^ br < q₁ := lt_of_le_of_lt (Nat.pow_le_pow_right hq₂_p.pos hbr_le) hq2_2e2_lt_q1
              have h3 : r ^ 4 < q₀ * q₁ := lt_trans h1 (Nat.mul_lt_mul_of_pos_left h2 hq₀_p.pos)
              exact_mod_cast h3
            have hE4 : (q₀ : ℝ) ^ 481 < (K0 ^ 480 * (2 : ℝ) * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481) * (r : ℝ) ^ 967 := by
              have h1 : (q₀ : ℝ) ^ 481 < 2 * K0 ^ 480 * (r : ℝ) ^ 967 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481 := by
                have h := hEsh
                rw [her2] at h
                have hif := hif_le_q2 (b₁ = br)
                calc (q₀ : ℝ) ^ 481 < 2 * K0 ^ 480 * (r : ℝ) ^ 967 * (q₁ : ℝ) ^ 482 *
                      (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) := by simpa [K0] using h
                  _ ≤ 2 * K0 ^ 480 * (r : ℝ) ^ 967 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481 :=
                      mul_le_mul_of_nonneg_left hif (by positivity)
              simpa only [mul_assoc, mul_left_comm, mul_comm] using h1
            have hR4 : (r : ℝ) ^ 4 < (q₁ : ℝ) * (q₀ : ℝ) ^ 1 := by rw [pow_one, mul_comm]; exact hr4_lt
            have hcomb := real_pow_elim_two_e1o3 (by positivity : (0 : ℝ) < (q₀ : ℝ))
              (by positivity : (0 : ℝ) < (r : ℝ)) (by positivity) (by positivity)
              (by decide : 0 < 4) (by decide : 0 < 967) hE4 hR4 (by decide)
            have h16K2 : (2 : ℝ) ^ 4 < K0 ^ 2 := by nlinarith
            have hmain3 : (q₀ : ℝ) ^ 957 < K0 ^ 1922 * (q₁ : ℝ) ^ 2895 * (q₂ : ℝ) ^ 1924 := by
              calc (q₀ : ℝ) ^ 957 < (K0 ^ 480 * 2 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481) ^ 4 * (q₁ : ℝ) ^ 967 := hcomb
                _ = K0 ^ 1920 * (2 : ℝ) ^ 4 * (q₁ : ℝ) ^ 2895 * (q₂ : ℝ) ^ 1924 := by
                    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
                    have hq1 : (q₁ : ℝ) ^ 1928 * (q₁ : ℝ) ^ 967 = (q₁ : ℝ) ^ 2895 := by rw [← pow_add]
                    rw [← hq1]; ac_rfl
                _ < K0 ^ 1920 * K0 ^ 2 * (q₁ : ℝ) ^ 2895 * (q₂ : ℝ) ^ 1924 :=
                    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h16K2 (by positivity)) (by positivity)) (by positivity)
                _ = K0 ^ 1922 * (q₁ : ℝ) ^ 2895 * (q₂ : ℝ) ^ 1924 := by rw [← pow_add]
            have hsub := real_pow_subst_three_e1o3 (by positivity : (0 : ℝ) < (q₀ : ℝ))
              (by positivity : (0 : ℝ) < (q₁ : ℝ)) (by positivity : (0 : ℝ) < (q₂ : ℝ)) hK_pos
              (by decide : 0 < 5) (by decide : 0 < 2) hmain3 hq1_5_lt_q0 hq2_sq_lt_q1 (by decide)
            have h11 : (q₀ : ℝ) < K0 ^ 11 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 1856) hsub (by decide)
            exact lt_of_lt_of_le h11 (pow_le_pow_right₀ hK1 (by decide))
          · -- Remaining: `er = 2`, `e₁ ∈ {3, 4}`, `1 ≤ ar`!
            have he1_34 : e₁ = 3 ∨ e₁ = 4 := by omega
            -- Helper for Branch `[4a]`: `q₂ ≤ 7 ∧ q₂ ^ b₁ ≤ 9` ⇒ `q₀ < K0 ^ 75`
            have hbranch4a : q₂ ≤ 7 → q₂ ^ b₁ ≤ 9 → (q₀ : ℝ) < K0 ^ 82 := by
              intro hq2_le7 hq2b1_le9
              have hq2_K : (q₂ : ℝ) < K0 := by
                have : (q₂ : ℝ) ≤ 7 := by exact_mod_cast hq2_le7
                linarith
              have hq1_6 : (q₁ : ℝ) ^ 6 < K0 * (q₀ : ℝ) := by
                have h1 : q₁ ^ 6 < q₀ * q₂ ^ b₁ :=
                  lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega : 6 ≤ 2 * e₁))
                    (hσ1_eq ▸ prime_pow_lt_sigma_e1o3 hq₁_p (by omega))
                have h2 : q₀ * q₂ ^ b₁ ≤ 9 * q₀ := by nlinarith
                have h3 : (q₁ : ℝ) ^ 6 < 9 * (q₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le h1 h2)
                exact lt_trans h3 (mul_lt_mul_of_pos_right (by linarith) (by positivity))
              have hp6 := pow_lt_pow_left₀ hmain_full (by positivity) (by decide : 6 ≠ 0)
              have hq1_pow : ((q₁ : ℝ) ^ 1158243) ^ 6 < K0 ^ 1158243 * (q₀ : ℝ) ^ 1158243 := by
                have hrew : ((q₁ : ℝ) ^ 1158243) ^ 6 = ((q₁ : ℝ) ^ 6) ^ 1158243 := by
                  rw [← pow_mul, ← pow_mul, mul_comm]
                rw [hrew, ← mul_pow]
                exact pow_lt_pow_left₀ hq1_6 (by positivity) (by decide)
              have hq2_pow : ((q₂ : ℝ) ^ 1156805) ^ 6 < K0 ^ 6940830 := by
                rw [← pow_mul]; exact pow_lt_pow_left₀ hq2_K (by positivity) (by decide)
              have h1 : (q₀ : ℝ) ^ 1158243 * (q₀ : ℝ) ^ 201063 < (q₀ : ℝ) ^ 1158243 * K0 ^ 15034101 := by
                have hKsum : K0 ^ 6935028 * K0 ^ 1158243 * K0 ^ 6940830 = K0 ^ 15034101 := by
                  rw [← pow_add, ← pow_add]
                calc (q₀ : ℝ) ^ 1158243 * (q₀ : ℝ) ^ 201063 = ((q₀ : ℝ) ^ 226551) ^ 6 := by rw [← pow_add, ← pow_mul]
                  _ < (K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243 * (q₂ : ℝ) ^ 1156805) ^ 6 := hp6
                  _ = K0 ^ 6935028 * (((q₁ : ℝ) ^ 1158243) ^ 6 * ((q₂ : ℝ) ^ 1156805) ^ 6) := by
                      rw [mul_pow, mul_pow, ← pow_mul, mul_assoc]
                  _ < K0 ^ 6935028 * ((K0 ^ 1158243 * (q₀ : ℝ) ^ 1158243) * K0 ^ 6940830) :=
                      mul_lt_mul_of_pos_left (mul_lt_mul'' hq1_pow hq2_pow (by positivity) (by positivity)) (by positivity)
                  _ = (q₀ : ℝ) ^ 1158243 * K0 ^ 15034101 := by rw [← hKsum]; ac_rfl
              have h75 : (q₀ : ℝ) < K0 ^ 75 :=
                lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 201063) (lt_of_mul_lt_mul_left h1 (by positivity)) (by decide)
              exact lt_of_lt_of_le h75 (pow_le_pow_right₀ hK1 (by decide))
            -- Split on `1 ≤ b₁` vs `b₁ = 0`!
            by_cases hb1_pos : 1 ≤ b₁
            · -- `1 ≤ b₁`: `q₁ ≡ 1 (mod q₂)` forces `q₂ = 7, b₁ = 1` (if `e₁ = 3`) or `q₂ = 3, b₁ ≤ 2` (if `e₁ = 4`)!
              have : Fact q₂.Prime := ⟨hq₂_p⟩
              have hq1_1z : (q₁ : ZMod q₂) = 1 := by
                have hq1_s : q₁ = 1 + q₂ * (∑ j ∈ Finset.range (2 * e₂), q₂ ^ j) := by
                  rw [← hσ2_eq, sigma_one_prime_pow hq₂_p, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
                  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
                have hcast : ((q₁ : ℕ) : ZMod q₂) = ((1 + q₂ * ∑ j ∈ Finset.range (2 * e₂), q₂ ^ j : ℕ) : ZMod q₂) := by
                  rw [← hq1_s]
                rw [hcast]; push_cast; simp
              have hq2_dvd_σ1 : q₂ ∣ σ 1 (q₁ ^ (2 * e₁)) := by
                rw [hσ1_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self q₂ (by omega)) _
              rcases he1_34 with he1_3' | he1_4'
              · -- `e₁ = 3`: `q₂ ∣ 7 ⇒ q₂ = 7`, `49 ∤ Φ₇(q₁) ⇒ b₁ = 1`!
                have hphi7 : σ 1 (q₁ ^ 6) = q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
                  rw [sigma_one_prime_pow hq₁_p]
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
                have h7z : ((7 : ℕ) : ZMod q₂) = 0 := by
                  have h0 : ((q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 : ℕ) : ZMod q₂) = 0 :=
                    (ZMod.natCast_eq_zero_iff _ q₂).mpr (by rw [← hphi7]; simpa only [he1_3'] using hq2_dvd_σ1)
                  push_cast at h0; rw [hq1_1z] at h0; norm_num at h0; exact_mod_cast h0
                have hq2_7 : q₂ = 7 :=
                  (Nat.prime_seven.eq_one_or_self_of_dvd q₂ ((ZMod.natCast_eq_zero_iff 7 q₂).mp h7z)).resolve_left hq₂_p.ne_one
                have hb1_le1 : b₁ ≤ 1 := by
                  by_contra h2
                  have h49 : 49 ∣ q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
                    rw [← hphi7, show (6 : ℕ) = 2 * e₁ by omega, hσ1_eq, hq2_7]
                    exact dvd_mul_of_dvd_right (by rw [show 49 = 7 ^ 2 by decide]; exact pow_dvd_pow 7 (by omega)) _
                  exact cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.2.1 q₁ h49
                exact hbranch4a (by omega) (by rw [hq2_7, show b₁ = 1 by omega]; decide)
              · -- `e₁ = 4`: `q₂ ∣ 9 ⇒ q₂ = 3`, `q₁ = σ(3^(2e₂)) % 9 = 4 ⇒ σ(q₁^8) % 27 = 9 ⇒ b₁ ≤ 2`!
                have hphi9 : σ 1 (q₁ ^ 8) = q₁ ^ 8 + q₁ ^ 7 + q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
                  rw [sigma_one_prime_pow hq₁_p]
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
                have h9z : ((9 : ℕ) : ZMod q₂) = 0 := by
                  have h0 : ((q₁ ^ 8 + q₁ ^ 7 + q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 : ℕ) : ZMod q₂) = 0 :=
                    (ZMod.natCast_eq_zero_iff _ q₂).mpr (by rw [← hphi9]; simpa only [he1_4'] using hq2_dvd_σ1)
                  push_cast at h0; rw [hq1_1z] at h0; norm_num at h0; exact_mod_cast h0
                have hq2_3 : q₂ = 3 :=
                  (Nat.prime_three.eq_one_or_self_of_dvd q₂
                    (hq₂_p.dvd_of_dvd_pow (show q₂ ∣ 3 ^ 2 from (ZMod.natCast_eq_zero_iff 9 q₂).mp h9z))).resolve_left hq₂_p.ne_one
                have hq1_mod9 : q₁ % 9 = 4 := by
                  rw [← hσ2_eq, hq2_3]; exact cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.2.2.2.1 e₂ he2_1
                have hmod27 : σ 1 (q₁ ^ 8) % 27 = 9 := by
                  rw [hphi9]; exact cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.2.2.1 q₁ hq1_mod9
                have hb1_le2 : b₁ ≤ 2 := by
                  by_contra h3
                  have h27 : 27 ∣ σ 1 (q₁ ^ 8) := by
                    rw [show (8 : ℕ) = 2 * e₁ by omega, hσ1_eq, hq2_3]
                    exact dvd_mul_of_dvd_right (by rw [show 27 = 3 ^ 3 by decide]; exact pow_dvd_pow 3 (by omega)) _
                  have := Nat.mod_eq_zero_of_dvd h27; omega
                have hpow9 : q₂ ^ b₁ ≤ 9 := by
                  rw [hq2_3]; calc 3 ^ b₁ ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) hb1_le2
                    _ = 9 := by decide
                exact hbranch4a (by omega) hpow9
            · -- `b₁ = 0`: `q₁^6 < q₀`! Split on `br = 0` (`[4b]`) vs `1 ≤ br` (`[4a]`/`[4c]`)!
              have hb1_0 : b₁ = 0 := by omega
              have hq1_6_lt_q0 : (q₁ : ℝ) ^ 6 < (q₀ : ℝ) := by
                have h1 : q₁ ^ 6 < q₀ := by
                  have h := hσ1_eq ▸ prime_pow_lt_sigma_e1o3 hq₁_p (by omega : 1 ≤ 2 * e₁)
                  rw [hb1_0, pow_zero, mul_one] at h
                  exact lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega : 6 ≤ 2 * e₁)) h
                exact_mod_cast h1
              by_cases hbr0 : br = 0
              · -- Branch `[4b]`: `b₁ = 0 ∧ br = 0` ⇒ `E2 = 0`!
                have hmain4b : (q₀ : ℝ) ^ 226551 < K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243 := by
                  have h := hmain_er2 1 1 (by norm_num) (by norm_num)
                    (by rw [hb1_0, hbr0]; simp) (by rw [hbr0]; simp)
                  simpa only [one_pow, mul_one] using h
                have hp6 := pow_lt_pow_left₀ hmain4b (by positivity) (by decide : 6 ≠ 0)
                have hq1_pow : ((q₁ : ℝ) ^ 1158243) ^ 6 < (q₀ : ℝ) ^ 1158243 := by
                  rw [← pow_mul, mul_comm, pow_mul]; exact pow_lt_pow_left₀ hq1_6_lt_q0 (by positivity) (by decide)
                have h1 : (q₀ : ℝ) ^ 1158243 * (q₀ : ℝ) ^ 201063 < (q₀ : ℝ) ^ 1158243 * K0 ^ 6935028 := by
                  calc (q₀ : ℝ) ^ 1158243 * (q₀ : ℝ) ^ 201063 = ((q₀ : ℝ) ^ 226551) ^ 6 := by rw [← pow_add, ← pow_mul]
                    _ < (K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243) ^ 6 := hp6
                    _ = K0 ^ 6935028 * ((q₁ : ℝ) ^ 1158243) ^ 6 := by rw [mul_pow, ← pow_mul]
                    _ < K0 ^ 6935028 * (q₀ : ℝ) ^ 1158243 := mul_lt_mul_of_pos_left hq1_pow (by positivity)
                    _ = _ := by ring
                have h35 : (q₀ : ℝ) < K0 ^ 35 :=
                  lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 201063) (lt_of_mul_lt_mul_left h1 (by positivity)) (by decide)
                exact lt_of_lt_of_le h35 (pow_le_pow_right₀ hK1 (by decide))
              · -- `b₁ = 0 ∧ 1 ≤ br ∧ 1 ≤ ar ∧ er = 2`: BOTH `q₁ ∣ Φ₅(r)` and `q₂ ∣ Φ₅(r)`!
                have hphi5_r : σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
                  rw [sigma_one_prime_pow hr_p]
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
                have hq1_dvd_r : q₁ ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
                  rw [← hphi5_r, show (4 : ℕ) = 2 * er by omega, hσr_eq]
                  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q₁ har0) _) _
                have hq2_dvd_r : q₂ ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
                  rw [← hphi5_r, show (4 : ℕ) = 2 * er by omega, hσr_eq]
                  exact dvd_mul_of_dvd_right (dvd_pow_self q₂ hbr0) _
                have hq1_gt5 : 5 < q₁ := by
                  have h1 : 2 ^ 2 < q₁ := lt_of_le_of_lt (Nat.pow_le_pow_left hq₂_p.two_le 2)
                    (lt_of_le_of_lt (Nat.pow_le_pow_right hq₂_p.pos (by omega : 2 ≤ 2 * e₂)) hq2_2e2_lt_q1)
                  have h2 : q₁ ≠ 5 := by
                    intro h5; rw [h5] at hσ2_eq
                    have hq2_3 : 3 ≤ q₂ := by
                      have h2p : q₂ ^ 2 < 5 := by
                        have := lt_of_le_of_lt (Nat.pow_le_pow_right hq₂_p.pos (by omega : 2 ≤ 2 * e₂)) (hσ2_eq ▸ prime_pow_lt_sigma_e1o3 hq₂_p (by omega))
                        omega
                      by_contra hlt; have h22 : q₂ = 2 := by have := hq₂_p.two_le; omega
                      rw [h22] at hσ2_eq
                      have : 7 ≤ σ 1 (2 ^ (2 * e₂)) := by
                        have h7 : σ 1 (2 ^ 2) = 7 := by decide
                        have hle : 2 ^ 2 < σ 1 (2 ^ (2 * e₂)) := by
                          calc 2 ^ 2 ≤ 2 ^ (2 * e₂) := Nat.pow_le_pow_right (by decide) (by omega)
                            _ < σ 1 (2 ^ (2 * e₂)) := prime_pow_lt_sigma_e1o3 Nat.prime_two (by omega)
                        have : 1 + (2 - 1) * σ 1 (2 ^ (2 * e₂)) = 2 ^ (2 * e₂ + 1) :=
                          one_add_pred_mul_sigma_one_prime_pow Nat.prime_two (2 * e₂)
                        have : 8 ≤ 2 ^ (2 * e₂ + 1) := calc 8 = 2 ^ 3 := by decide
                          _ ≤ 2 ^ (2 * e₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                        omega
                      omega
                    have h9 : 9 < 5 := calc 9 = 3 ^ 2 := by decide
                      _ ≤ q₂ ^ (2 * e₂) := le_trans (Nat.pow_le_pow_left hq2_3 2) (Nat.pow_le_pow_right (by omega) (by omega))
                      _ < σ 1 (q₂ ^ (2 * e₂)) := prime_pow_lt_sigma_e1o3 hq₂_p (by omega)
                      _ = 5 := hσ2_eq
                    omega
                  omega
                have hq1_mod5 : q₁ % 5 = 1 :=
                  (cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.1 q₁ r hq₁_p hq1_dvd_r).resolve_left (by omega)
                rcases cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.1 q₂ r hq₂_p hq2_dvd_r with hq2_5 | hq2_mod5
                · -- `q₂ = 5` and `b₁ = 0` ⇒ absorbed into `[4a]` (`q₂ = 5 ≤ 7, q₂^0 = 1 ≤ 9`)!
                  exact hbranch4a (by omega) (by rw [hb1_0, pow_zero]; decide)
                · -- `q₂ % 5 = 1 ∧ q₁ = σ(q₂^(2e₂)) % 5 = 1 ⇒ 5 ∣ e₂ ⇒ 5 ≤ e₂ ⇒ q₂ ^ 10 < q₁`!
                  have he2_5 : 5 ≤ e₂ := by
                    have hsum5 : q₁ % 5 = (2 * e₂ + 1) % 5 := by
                      rw [← hσ2_eq, sigma_one_prime_pow hq₂_p]
                      have hcast : ((∑ i ∈ Finset.range (2 * e₂ + 1), q₂ ^ i : ℕ) : ZMod 5) = ((2 * e₂ + 1 : ℕ) : ZMod 5) := by
                        have hq2z : (q₂ : ZMod 5) = 1 := by
                          rw [← Nat.mod_add_div q₂ 5, hq2_mod5]; push_cast; simp
                        push_cast; simp [hq2z]
                      have h1 := congrArg ZMod.val hcast
                      simpa [ZMod.val_natCast] using h1
                    omega
                  have hq2_10_lt_q1 : (q₂ : ℝ) ^ 10 < (q₁ : ℝ) := by
                    exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right hq₂_p.pos (by omega : 10 ≤ 2 * e₂)) hq2_2e2_lt_q1)
                  have hsub := real_pow_subst_three_e1o3 (by positivity : (0 : ℝ) < (q₀ : ℝ))
                    (by positivity : (0 : ℝ) < (q₁ : ℝ)) (by positivity : (0 : ℝ) < (q₂ : ℝ)) hK_pos
                    (by decide : 0 < 6) (by decide : 0 < 10) hmain_full hq1_6_lt_q0 hq2_10_lt_q1 (by decide)
                  exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 853825) hsub (by decide)
    · -- Case E-B: `r - 1 < (q₁ - 1) * q₂^(b₁ - min b₁ br) < q₁^2` ⇒ `r < q₁^2` ⇒ `q₀ < K0 ^ 11`!
      have hq2_b1p : q₂ ^ (b₁ - min b₁ br) < q₁ :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hq₂_p.pos (by omega : b₁ - min b₁ br ≤ 2 * e₂)) hq2_2e2_lt_q1
      have hr_lt_q12 : (r : ℝ) < (q₁ : ℝ) ^ 2 := by
        have h1 : (q₁ - 1) * q₂ ^ (b₁ - min b₁ br) + 1 ≤ q₁ ^ 2 := by
          have hle : q₂ ^ (b₁ - min b₁ br) ≤ q₁ - 1 := by omega
          have hmul : (q₁ - 1) * q₂ ^ (b₁ - min b₁ br) ≤ (q₁ - 1) * (q₁ - 1) := Nat.mul_le_mul_left _ hle
          have hq1_2 : 2 ≤ q₁ := hq₁_p.two_le
          zify [hq1_2]; nlinarith
        have h2 : r ≤ q₁ ^ 2 := by omega
        have hne : r ≠ q₁ ^ 2 := fun heq ↦ by
          have := (Nat.prime_dvd_prime_iff_eq hr_p hq₁_p).mp (hr_p.dvd_of_dvd_pow (heq ▸ dvd_rfl))
          exact hne1r this.symm
        exact_mod_cast (show r < q₁ ^ 2 by omega)
      have hEB' : (q₀ : ℝ) ^ 480 < K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) := by
        simpa [K0] using hEB
      have hmainEB : (q₀ : ℝ) ^ 480 < K0 ^ 480 * (q₁ : ℝ) ^ 1928 * (q₂ : ℝ) ^ 481 := by
        have hq2_sp : (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) = (q₂ : ℝ) ^ (b₁ - min b₁ br) * (q₂ : ℝ) ^ 481 := pow_add _ _ _
        have hq2_lt : (q₂ : ℝ) ^ (b₁ - min b₁ br) < (q₁ : ℝ) := by exact_mod_cast hq2_b1p
        calc (q₀ : ℝ) ^ 480 < K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) := hEB'
          _ = K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * (q₂ : ℝ) ^ (b₁ - min b₁ br) * (q₂ : ℝ) ^ 481 := by
              rw [hq2_sp]; ac_rfl
          _ < K0 ^ 480 * ((q₁ : ℝ) ^ 2) ^ 482 * (q₁ : ℝ) ^ 963 * (q₁ : ℝ) * (q₂ : ℝ) ^ 481 := by gcongr
          _ = K0 ^ 480 * (q₁ : ℝ) ^ 1928 * (q₂ : ℝ) ^ 481 := by
              rw [← pow_mul]
              have hq1e : (q₁ : ℝ) ^ (2 * 482) * (q₁ : ℝ) ^ 963 * (q₁ : ℝ) = (q₁ : ℝ) ^ 1928 := by
                rw [← pow_add, ← pow_succ]
              rw [← hq1e]; ac_rfl
      have hsub := real_pow_subst_three_e1o3 (by positivity : (0 : ℝ) < (q₀ : ℝ))
        (by positivity : (0 : ℝ) < (q₁ : ℝ)) (by positivity : (0 : ℝ) < (q₂ : ℝ)) hK_pos
        (by decide : 0 < 5) (by decide : 0 < 2) hmainEB hq1_5_lt_q0 hq2_sq_lt_q1 (by decide)
      have h11 : (q₀ : ℝ) < K0 ^ 11 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 463) hsub (by decide)
      exact lt_of_lt_of_le h11 (pow_le_pow_right₀ hK1 (by decide))
  -- Deduce `rad(d) = q₀ * q₁ * q₂ < K0 ^ 107` from `q₀ < K0 ^ 82`, `q₁^5 < q₀`, `q₂^2 < q₁`!
  have hrad_eq : radical P.index = q₀ * q₁ * q₂ := by
    unfold radical; rw [hpf, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring
  have h10 : ((q₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ^ 10 < K0 ^ 1066 := by
    have hq12_10 : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 10 < (q₀ : ℝ) ^ 3 := by
      have hq2_10 : (q₂ : ℝ) ^ 10 < (q₁ : ℝ) ^ 5 := by
        rw [show (10 : ℕ) = 2 * 5 by decide, pow_mul]; exact pow_lt_pow_left₀ hq2_sq_lt_q1 (by positivity) (by decide)
      calc ((q₁ : ℝ) * (q₂ : ℝ)) ^ 10 = (q₁ : ℝ) ^ 10 * (q₂ : ℝ) ^ 10 := mul_pow _ _ _
        _ < (q₁ : ℝ) ^ 10 * (q₁ : ℝ) ^ 5 := mul_lt_mul_of_pos_left hq2_10 (by positivity)
        _ = ((q₁ : ℝ) ^ 5) ^ 3 := by rw [← pow_add, ← pow_mul]
        _ < (q₀ : ℝ) ^ 3 := pow_lt_pow_left₀ hq1_5_lt_q0 (by positivity) (by decide)
    calc ((q₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ^ 10
        = (q₀ : ℝ) ^ 10 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 10 := by rw [mul_assoc, mul_pow]
      _ < (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 3 := mul_lt_mul_of_pos_left hq12_10 (by positivity)
      _ = (q₀ : ℝ) ^ 13 := by rw [← pow_add]
      _ < (K0 ^ 82) ^ 13 := pow_lt_pow_left₀ hq0_82 (by positivity) (by decide)
      _ = K0 ^ 1066 := by rw [← pow_mul]
  rw [hrad_eq]; push_cast
  exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 10) h10 (by decide)

/-- **[Bloc 3 — Thm 6 (THÉORÈME MAÎTRE `T26` : fermeture `100 %` `ω(d) = 3, e₀ = 1` pour `g = 1` et
TOUT `g ≥ 1` avec `q₀ % 12 = 11` sous `EffectiveABC` SEUL à `N = 480`, ZERO `Poly = 0`)]** :
`(radical P.index : ℝ) < K (1 / 480) ^ 107`. -/
theorem alpha_one_omega_three_e0_one_complete_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω3 : omega P.index = 3)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1)
    (hcond : eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 12 = 11) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
  have hq₀_d : q₀ ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₀_p, (hq₀_p.dvd_iff_one_le_factorization (index_pos_e1o3 P).ne').mpr (by omega), (index_pos_e1o3 P).ne'⟩
  -- Deduce `q₀ % 12 = 11` unconditionally from `hcond` (via `T25a` Thm 1 when `g = 1`)!
  have hq0_11 : q₀ % 12 = 11 := by
    rcases hcond with hg1 | h11
    · exact (alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀_m hp_dvd he0 hg1).2.2.2.2 (by omega) |>.1
    · exact h11
  have hno_phi3 : ∀ x : ℕ, ¬ (q₀ ∣ x ^ 2 + x + 1) :=
    not_dvd_phi3_of_prime_mod_three_eq_two hq₀_p (by omega)
  have he_ge2_of_dvd : ∀ q ∈ P.m.primeFactors, q₀ ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      2 ≤ P.m.factorization q := by
    intro q hq_m hdvd
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    have hge1 : 1 ≤ P.m.factorization q :=
      (hq_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
    by_contra hlt2
    have he1 : P.m.factorization q = 1 := by omega
    rw [he1, mul_one, sigma_one_prime_pow hq_p] at hdvd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hdvd
    exact hno_phi3 q (by convert hdvd using 1; ring)
  -- Enumerate `P.index.primeFactors = {q₀, q₁, q₂}`
  have hcard_er : (P.index.primeFactors.erase q₀).card = 2 := by
    rw [Finset.card_erase_of_mem hq₀_d]; unfold omega at hω3; omega
  obtain ⟨q₁, q₂, hne12, her_eq⟩ := Finset.card_eq_two.mp hcard_er
  have hq₁_er : q₁ ∈ P.index.primeFactors.erase q₀ := by rw [her_eq]; simp
  have hq₂_er : q₂ ∈ P.index.primeFactors.erase q₀ := by rw [her_eq]; simp
  have hne01 : q₀ ≠ q₁ := (Finset.mem_erase.mp hq₁_er).1.symm
  have hne02 : q₀ ≠ q₂ := (Finset.mem_erase.mp hq₂_er).1.symm
  have hq₁_d : q₁ ∈ P.index.primeFactors := (Finset.mem_erase.mp hq₁_er).2
  have hq₂_d : q₂ ∈ P.index.primeFactors := (Finset.mem_erase.mp hq₂_er).2
  have hpf : P.index.primeFactors = {q₀, q₁, q₂} := by
    rw [← Finset.insert_erase hq₀_d, her_eq]
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := fun x hx ↦ by
    have hx_p := Nat.prime_of_mem_primeFactors hx
    exact Nat.mem_primeFactors.mpr ⟨hx_p, hx_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hx) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hq₁_m : q₁ ∈ P.m.primeFactors := hd_sub_m hq₁_d
  have hq₂_m : q₂ ∈ P.m.primeFactors := hd_sub_m hq₂_d
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_m
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_m
  -- Total valuation balance: `v₁ + v₂ + V_pure = 2` with `V_pure ≤ 1`!
  have hT1 := alpha_one_e0_one_all_g_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0
  set v₁ := (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀
  set v₂ := (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀
  set Vp := ∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
    (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀
  have hVp_le1 : Vp ≤ 1 := hT1.2.2.2.1
  have hsum_tot : Vp + (v₁ + v₂) = 2 := by
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hq₀_ne_p : q₀ ≠ P.p := fun h ↦
      P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ Nat.dvd_of_mem_primeFactors hq₀_m))
    have htot : (∑ r ∈ P.m.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 2 := by
      rw [← factorization_prod_apply_e1o3 P.m.primeFactors _
          (fun r hr ↦ (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors hr) _).ne') q₀,
        ← sigma_m_sq_prod_e1o3 P, hσ_eq,
        Nat.factorization_mul P.hp_prime.ne_zero (index_pos_e1o3 P).ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hq₀_ne_p ((Nat.prime_dvd_prime_iff_eq hq₀_p P.hp_prime).mp hd)),
        zero_add, hT17.2.2.1]
    have hsplit : Vp + (∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 2 := by
      dsimp only [Vp]; rw [Finset.sum_sdiff hd_sub_m, htot]
    have hidx : (∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = v₁ + v₂ := by
      rw [hpf, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12,
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₀_p), zero_add]
    omega
  -- Helper for Case III (ordered on `a₁, a₂` with `v(a₁) = 1, v(a₂) = 0, Vp = 1`)
  have hcaseIII : ∀ (a₁ a₂ : ℕ),
      P.index.primeFactors = {q₀, a₁, a₂} → q₀ ≠ a₁ → q₀ ≠ a₂ → a₁ ≠ a₂ →
      (σ 1 (a₁ ^ (2 * P.m.factorization a₁))).factorization q₀ = 1 →
      (σ 1 (a₂ ^ (2 * P.m.factorization a₂))).factorization q₀ = 0 →
      Vp = 1 → (radical P.index : ℝ) < K0 ^ 107 := by
    intro a₁ a₂ hpf' hne01' hne02' hne12' hva1 hva2 hVp1
    have ha₁_d : a₁ ∈ P.index.primeFactors := by rw [hpf']; simp
    have ha₂_d : a₂ ∈ P.index.primeFactors := by rw [hpf']; simp
    have ha₁_m : a₁ ∈ P.m.primeFactors := hd_sub_m ha₁_d
    have ha₂_m : a₂ ∈ P.m.primeFactors := hd_sub_m ha₂_d
    have ha₁_p : a₁.Prime := Nat.prime_of_mem_primeFactors ha₁_m
    have ha₂_p : a₂.Prime := Nat.prime_of_mem_primeFactors ha₂_m
    have hea1 : 2 ≤ P.m.factorization a₁ :=
      he_ge2_of_dvd a₁ ha₁_m ((hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 ha₁_p _).ne').mpr (by omega))
    obtain ⟨r, hr_pure, hr_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : Vp ≠ 0)
    have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hvr_ge1 : 1 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by omega
    have hvr_le1 : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ ≤ 1 := by
      have hle : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ ≤ Vp :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr_pure
      omega
    have hvr1 : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1 := by omega
    have her2 : 2 ≤ P.m.factorization r :=
      he_ge2_of_dvd r hr_m ((hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 hr_p _).ne').mpr (by omega))
    set c := (σ 1 (a₂ ^ (2 * P.m.factorization a₂))).factorization a₁
    have hc_ge1 : 1 ≤ c := by
      have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd ha₂_m hne02'.symm
      have hsub2 : (σ 1 (a₂ ^ (2 * P.m.factorization a₂))).primeFactors ⊆ {q₀, a₁, a₂} := fun x hx ↦ by
        rw [← hpf']
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hx, dvd_trans (Nat.dvd_of_mem_primeFactors hx) hσ2_dvd, (index_pos_e1o3 P).ne'⟩
      have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01' hne02' hne12' (sigma_pp_pos_e1o3 ha₂_p _) hsub2
      rw [hva2, pow_zero, one_mul, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 ha₂_p),
        pow_zero, mul_one] at hσ2_eq
      by_contra hz
      have h0 : c = 0 := by omega
      rw [show (σ 1 (a₂ ^ (2 * P.m.factorization a₂))).factorization a₁ = 0 from h0, pow_zero] at hσ2_eq
      have he2_pos : 1 ≤ P.m.factorization a₂ :=
        (ha₂_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors ha₂_m)
      have := prime_pow_lt_sigma_e1o3 ha₂_p (by omega : 1 ≤ 2 * P.m.factorization a₂)
      have := pow_pos ha₂_p.pos (2 * P.m.factorization a₂); omega
    rcases (by omega : 2 ≤ c ∨ c = 1) with hc2 | hc1
    · -- Case III-A (`2 ≤ c`)
      exact lt_of_lt_of_le
        (alpha_one_omega_three_split_pure_v_ge_two_n480_abc K hABC hodd P hα1 hq₀_m hp_dvd
          hpf' hne01' hne02' hne12' hr_pure hea1 her2 hva1 hva2 hvr1 (hT1.2.2.1 r hr_pure).2 hc2)
        (pow_le_pow_right₀ hK1 (by decide))
    · -- Case III-B (`c = 1`): first kill `e₁ = 2` in pure `ℕ` using `q₀ % 4 = 3`!
      have hea1_3 : 3 ≤ P.m.factorization a₁ := by
        by_contra hlt3
        have hea1_2 : P.m.factorization a₁ = 2 := by omega
        have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd ha₁_m hne01'.symm
        have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd ha₂_m hne02'.symm
        have hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, a₁, a₂} := fun x hx p hp ↦ by
          rw [← hpf']
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hx, (index_pos_e1o3 P).ne'⟩
        have hσ1_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01' hne02' hne12' (sigma_pp_pos_e1o3 ha₁_p _) (hsub_of _ hσ1_dvd)
        have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01' hne02' hne12' (sigma_pp_pos_e1o3 ha₂_p _) (hsub_of _ hσ2_dvd)
        rw [hva1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 ha₁_p), pow_zero, mul_one] at hσ1_eq
        rw [hva2, pow_zero, one_mul, hc1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 ha₂_p), pow_zero, mul_one] at hσ2_eq
        have hm_n : P.m ∣ n := by
          conv_rhs => rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
        have ha₁_odd : Odd a₁ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors ha₁_m) hm_n)
        have ha₂_odd : Odd a₂ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors ha₂_m) hm_n)
        have he2_pos : 1 ≤ P.m.factorization a₂ :=
          (ha₂_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors ha₂_m)
        have hkill := cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.2.2.2.2
          a₁ a₂ (P.m.factorization a₂) ((σ 1 (a₁ ^ (2 * P.m.factorization a₁))).factorization a₂) q₀
          ha₁_p ha₂_p ha₁_odd ha₂_odd he2_pos hσ2_eq.symm hq₀_p (by omega)
        exact hkill (by simpa only [hea1_2] using hσ1_eq)
      exact alpha_one_omega_three_split_pure_v_c_one_n480_e1o3 K hABC P hα1 hq₀_m hp_dvd
        hpf' hne01' hne02' hne12' hr_pure hea1_3 her2 hva1 hva2 hvr1 hc1
  -- Exhaustive 5-way dispatch on `(v₁, v₂, Vp)` with `Vp + (v₁ + v₂) = 2` and `Vp ≤ 1`!
  rcases (by omega :
      (v₁ = 2 ∧ v₂ = 0) ∨ (v₁ = 0 ∧ v₂ = 2) ∨ (v₁ = 1 ∧ v₂ = 1) ∨
      (v₁ = 1 ∧ v₂ = 0 ∧ Vp = 1) ∨ (v₁ = 0 ∧ v₂ = 1 ∧ Vp = 1)) with
      ⟨hv1_2, hv2_0⟩ | ⟨hv1_0, hv2_2⟩ | ⟨hv1_1, hv2_1⟩ | ⟨hv1_1, hv2_0, hVp1⟩ | ⟨hv1_0, hv2_1, hVp1⟩
  · -- Case I on `(q₁, q₂)`
    have hq0_sq : q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) :=
      (hq₀_p.pow_dvd_iff_le_factorization (sigma_pp_pos_e1o3 hq₁_p _).ne').mpr (by omega)
    have hno_q2 : ¬ q₀ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := fun hd ↦ by
      have := (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 hq₂_p _).ne').mp hd; omega
    have he1 : 2 ≤ P.m.factorization q₁ := he_ge2_of_dvd q₁ hq₁_m (dvd_trans (dvd_pow_self q₀ (by decide)) hq0_sq)
    exact lt_of_lt_of_le
      (alpha_one_omega_three_case_I_n480_abc K hABC hodd P hα1 hq₀_m hp_dvd hpf hne01 hne02 hne12 he1 hq0_sq hno_q2)
      (pow_le_pow_right₀ hK1 (by decide))
  · -- Case I on `(q₂, q₁)`
    have hpf' : P.index.primeFactors = {q₀, q₂, q₁} := by rw [hpf]; ext x; simp [or_comm, or_left_comm]
    have hq0_sq : q₀ ^ 2 ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) :=
      (hq₀_p.pow_dvd_iff_le_factorization (sigma_pp_pos_e1o3 hq₂_p _).ne').mpr (by omega)
    have hno_q1 : ¬ q₀ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := fun hd ↦ by
      have := (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 hq₁_p _).ne').mp hd; omega
    have he2 : 2 ≤ P.m.factorization q₂ := he_ge2_of_dvd q₂ hq₂_m (dvd_trans (dvd_pow_self q₀ (by decide)) hq0_sq)
    exact lt_of_lt_of_le
      (alpha_one_omega_three_case_I_n480_abc K hABC hodd P hα1 hq₀_m hp_dvd hpf' hne02 hne01 hne12.symm he2 hq0_sq hno_q1)
      (pow_le_pow_right₀ hK1 (by decide))
  · -- Case II on `(q₁, q₂)`
    have he1 : 2 ≤ P.m.factorization q₁ :=
      he_ge2_of_dvd q₁ hq₁_m ((hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 hq₁_p _).ne').mpr (by omega))
    have he2 : 2 ≤ P.m.factorization q₂ :=
      he_ge2_of_dvd q₂ hq₂_m ((hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 hq₂_p _).ne').mpr (by omega))
    exact lt_of_lt_of_le
      (alpha_one_omega_three_split_on_index_n480_abc K hABC P hα1 hq₀_m hp_dvd hpf hne01 hne02 hne12 he1 he2 hv1_1 hv2_1)
      (pow_le_pow_right₀ hK1 (by decide))
  · -- Case III on `(q₁, q₂)`
    exact hcaseIII q₁ q₂ hpf hne01 hne02 hne12 hv1_1 hv2_0 hVp1
  · -- Case III on `(q₂, q₁)`
    have hpf' : P.index.primeFactors = {q₀, q₂, q₁} := by rw [hpf]; ext x; simp [or_comm, or_left_comm]
    exact hcaseIII q₂ q₁ hpf' hne02 hne01 hne12.symm hv2_1 hv1_0 hVp1

/-! ### Bloc 4 — Finitude 4-variantes *abc*, Pont `AssemblyStatusV9` (coût nul `R`/`B`) & Anti-*spoof* -/

/-- **[Bloc 4 — Thm 7 (Finitude 4 variantes *abc*, ZERO `Poly = 0`, anti-`IMP-12`)]** :
Fermeture complète sous `EffectiveABC`, `ABC`, `NTermABC` et `BakerExplicitABC` de la strate
`P.α = 1 ∧ omega P.index = 3 ∧ P.m.factorization q₀ = 1 ∧ (eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 12 = 11)`. -/
theorem alpha_one_omega_three_e0_one_complete_finite_of_abc :
    let S_cap : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧
        omega P.index = 3 ∧
        ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 1 ∧
          (eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 12 = 11)}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∀ n ∈ S_cap, ∀ (P : OddPerfectParams n), P.α = 1 → omega P.index = 3 →
        (∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 1 ∧ (eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 12 = 11)) →
        (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107) ∧
      (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) ∧
    (ABCConjectureStmt → S_cap.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) ∧
    (BakerExplicitABCStmt → (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) := by
  intro S_cap
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite := by
    intro K hABC
    obtain ⟨R, hR⟩ := exists_nat_gt (K (1 / (480 : ℝ)) ^ 107)
    obtain ⟨B, hB⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
    have hlt : ∀ n ∈ S_cap, n < B := by
      rintro n ⟨hodd, hperf, P, hα1, hω3, q₀, hq₀_m, hp_dvd, he0, hcond⟩
      have hrad := alpha_one_omega_three_e0_one_complete_n480_abc K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 hcond
      have hrad_le : radical P.index ≤ R := Nat.le_of_lt (by exact_mod_cast (lt_trans hrad hR))
      exact hB n hodd hperf P hrad_le
    exact ⟨⟨B, hlt⟩, (Set.finite_Iio_nat B).subset fun n hn ↦ hlt n hn⟩
  refine ⟨fun K hABC ↦ ⟨fun n hn P hα1 hω3 ⟨q₀, hq₀_m, hp_dvd, he0, hcond⟩ ↦
      alpha_one_omega_three_e0_one_complete_n480_abc K hABC hn.1 hn.2.1 P hα1 hω3 hq₀_m hp_dvd he0 hcond,
      heff K hABC⟩,
    fun hABC ↦ by obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_e1o3 hABC; exact (heff K hEff).2,
    fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ by obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker; exact heff K hEff⟩

/-- **[Bloc 4 — Thm 8 (Pont direct sur `AssemblyStatusV9` — ZERO coût sur `R` et ZERO coût sur `B` !)]** :
Sous l'hypothèse déjà présente `M₄₈₀ ^ 745 ≤ R` (`max (K (1 / 480)) 1 ≤ M₄₈₀`) :
1. Sur `ResLockCOmegaGe3G1V9` : **fermeture `100 %` de `omega P.index = 3 ∧ P.m.factorization q₀ = 1`**
   (`e₀ = 1 → 4 ≤ omega P.index`, et `omega P.index = 3 → 2 ≤ P.m.factorization q₀`) !
2. Sur `ResLockCOmegaGe3GGt1V9` : dès `omega P.index = 3 ∧ e₀ = 1`, **`q₀ % 12 ≠ 11 ∧ q₀ ≠ 3`**
   (soit `q₀ % 12 = 1 ∨ q₀ % 12 = 5 ∨ q₀ % 12 = 7`) ! -/
theorem assembly_v9_e0_one_omega_three_complete_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (R K_d M M₄₈₀ : ℕ)
    (hM₄₈₀ : max (K (1 / (480 : ℝ))) 1 ≤ (M₄₈₀ : ℝ))
    (hR : M₄₈₀ ^ 745 ≤ R)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockCOmegaGe3G1V9 R K_d M n P q₀ →
      (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
      (omega P.index = 3 → 2 ≤ P.m.factorization q₀)) ∧
    (ResLockCOmegaGe3GGt1V9 R K_d M n P q₀ →
      omega P.index = 3 → P.m.factorization q₀ = 1 →
      q₀ % 12 ≠ 11 ∧ q₀ ≠ 3 ∧ (q₀ % 12 = 1 ∨ q₀ % 12 = 5 ∨ q₀ % 12 = 7)) := by
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K (1 / (480 : ℝ)) := by linarith
  have hM1 : (1 : ℝ) ≤ (M₄₈₀ : ℝ) := le_trans (le_max_right _ _) hM₄₈₀
  have hK107_le_R : K (1 / (480 : ℝ)) ^ 107 ≤ (R : ℝ) := by
    calc K (1 / (480 : ℝ)) ^ 107 ≤ (max (K (1 / (480 : ℝ))) 1) ^ 107 :=
          pow_le_pow_left₀ (by linarith) (le_max_left _ _) 107
      _ ≤ (M₄₈₀ : ℝ) ^ 107 := pow_le_pow_left₀ (by positivity) hM₄₈₀ 107
      _ ≤ (M₄₈₀ : ℝ) ^ 745 := pow_le_pow_right₀ hM1 (by decide)
      _ = ((M₄₈₀ ^ 745 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (R : ℝ) := by exact_mod_cast hR
  refine ⟨fun hG1 ↦ ?_, fun hGt1 hω3 he0 ↦ ?_⟩
  · have hv5 : ResLockCOmegaGe3G1V5 R K_d M n P q₀ := hG1.1.1.1.1
    have hα1 : P.α = 1 := hv5.1
    have hRlt : R < radical P.index := hv5.2.2.1
    have hω_ge3 : 3 ≤ omega P.index := hv5.2.2.2.1
    have hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
    have hg1 : eulerGeneratorCofactor P q₀ = 1 := hv5.2.2.2.2.2.2.2.2.2.2.1
    have hcontra : omega P.index = 3 → P.m.factorization q₀ = 1 → False := by
      intro hω3 he0
      have hrad := alpha_one_omega_three_e0_one_complete_n480_abc K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 (Or.inl hg1)
      have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
      linarith
    refine ⟨fun he0 ↦ by by_contra hlt; exact hcontra (by omega) he0, fun hω3 ↦ ?_⟩
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have he_ge1 : 1 ≤ P.m.factorization q₀ :=
      (hq₀_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
    by_contra hlt2; exact hcontra hω3 (by omega)
  · have hv5 : ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ := hGt1.1.1.1.1
    have hα1 : P.α = 1 := hv5.1
    have hRlt : R < radical P.index := hv5.2.2.1
    have hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
    have hg_gt1 : 1 < eulerGeneratorCofactor P q₀ := hv5.2.2.2.2.2.2.2.2.2.2.1
    have hne11 : q₀ % 12 ≠ 11 := by
      intro h11
      have hrad := alpha_one_omega_three_e0_one_complete_n480_abc K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 (Or.inr h11)
      have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
      linarith
    have hne3 : q₀ ≠ 3 := fun h3 ↦ by
      have hg1 := (alpha_one_e0_one_all_g_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0).2.2.2.2 h3
      omega
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
    have hq₀_n3 : ¬ 3 ∣ q₀ := fun h3 ↦ hne3 ((Nat.prime_three.eq_one_or_self_of_dvd q₀ h3).resolve_left hq₀_p.ne_one)
    have hmod : q₀ % 12 = 1 ∨ q₀ % 12 = 5 ∨ q₀ % 12 = 7 := by
      have := Nat.odd_iff.mp hq₀_odd
      have : q₀ % 3 ≠ 0 := fun hz ↦ hq₀_n3 (Nat.dvd_of_mod_eq_zero hz)
      omega
    exact ⟨hne11, hne3, hmod⟩

/-- **[Bloc 4 — Thm 9 (Filtre anti-*spoof* `100 % ℕ` & témoins `T26`)]** :
Certifie symboliquement (`IMP-04`) le filtre `descartesSpoof` et les témoins modulaires de `T26`. -/
theorem descartesSpoof_and_eo_one_omega_three_complete_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1 = 11 * 71 ∧ ¬ Nat.Prime 781) ∧
    (3 ^ 2 + 3 + 1 = 13 ∧ 13 % 9 = 4 ∧ (13 ^ 8 + 13 ^ 7 + 13 ^ 6 + 13 ^ 5 + 13 ^ 4 + 13 ^ 3 + 13 ^ 2 + 13 + 1) % 27 = 9) ∧
    (Nat.Prime 59 ∧ 59 % 12 = 11 ∧ Nat.Prime 3541 ∧ 59 ^ 2 + 59 + 1 = 3541) := by
  have hsp := descartesSpoof_assembly_status_v9_filter.1.2.2.2.2.1.1
  refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1⟩,
    ⟨by decide, by norm_num⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by norm_num, by decide⟩⟩

#print axioms alpha_one_e0_one_all_g_pure_v_val_sum_le_one
#print axioms cyclotomic_phi5_phi7_phi9_pure_nat_obstructions
#print axioms alpha_one_omega_three_case_I_n480_abc
#print axioms alpha_one_omega_three_split_on_index_n480_abc
#print axioms alpha_one_omega_three_split_pure_v_ge_two_n480_abc
#print axioms alpha_one_omega_three_e0_one_complete_n480_abc
#print axioms alpha_one_omega_three_e0_one_complete_finite_of_abc
#print axioms assembly_v9_e0_one_omega_three_complete_bridge
#print axioms descartesSpoof_and_eo_one_omega_three_complete_filter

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
