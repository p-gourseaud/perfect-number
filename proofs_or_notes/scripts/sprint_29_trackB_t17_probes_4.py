#!/usr/bin/env python3
"""
Sprint 29 (Cycle 55) — Track B (`T17` — `LockCEoOneDeep.lean`) :
SONDE 4 (`lake env lean --stdin -DwarningAsError=true`, 100 % lecture seule, 0 sorry, 0 warning) :
  Bloc 4 — Percées `T17-C` (exposants élevés dans `J`, TOUT `k, g`) & `T17-A2` (`g ≤ G₀`, incl. `g = 3`) :
    11. `alpha_one_per_component_abc_bound` (`Eq_j`)
    12. `lock_c_any_k_e0_one_single_high_exp_of_joint_radical` (`|J| = 1, 3 ≤ e₁`, `N = 120`, `rad < 2^19 * M^36`)
    13. `lock_c_any_k_e0_one_pair_high_exp_of_joint_radical` (`|J| = 2, 3(e₁+e₂) < 2 e₁ e₂`, `N = 896`, `rad < 2^359 * M^269`)
    14. `lock_c_omega_three_e0_one_e2_two_a2_two_of_joint_radical` (`k = 3, 2 ≤ e₁, e₂ = 2, a₂ = 2`, `N = 32`, `rad < 2^8 * M^14`)
    15. `lock_c_any_k_e0_one_bounded_cofactor_of_joint_radical` (`g ≤ G₀`, ALL `k ≥ 1`, `N = 60`, Cas B `B0..B4c`,
         `rad < 2^69 * (max G₀ 1)^33 * M^40`)
"""

from __future__ import annotations

import subprocess
import sys
import time


PROBE_4 = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoTwoComplete

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace ProbeT17S29_4

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem m_pos_c {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_c {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_c {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_c {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prime_mem_m_of_mem_index_c {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_c P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_c P).ne').mp hq_m⟩

private theorem bound_n_of_rad_bound_c
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R : ℕ) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B_fin := by
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  refine ⟨max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1, fun n hodd hperf P hrad ↦ ?_⟩
  have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
    (le_max_right _ _)
    (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _)
    (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    n hodd hperf P hrad
  exact lt_of_le_of_lt hle (Nat.lt_succ_self _)

private theorem dvd_sigma_lt_two_mul_pow_c {a qj ej : ℕ} (hqj : qj.Prime)
    (hdvd : a ∣ σ 1 (qj ^ (2 * ej))) : a < 2 * qj ^ (2 * ej) := by
  have hσ_lt : σ 1 (qj ^ (2 * ej)) < 2 * qj ^ (2 * ej) := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hqj (2 * ej)
    have hqj2 := hqj.two_le
    have hmul : (qj - 1) * σ 1 (qj ^ (2 * ej)) < (qj - 1) * (2 * qj ^ (2 * ej)) := by
      have hL : (qj - 1) * σ 1 (qj ^ (2 * ej)) = qj ^ (2 * ej + 1) - 1 := by omega
      rw [hL, pow_succ]
      have hqle : qj ≤ 2 * (qj - 1) := by omega
      calc
        qj ^ (2 * ej) * qj - 1 < qj ^ (2 * ej) * qj :=
            Nat.sub_lt (Nat.mul_pos (pow_pos hqj.pos _) hqj.pos) Nat.zero_lt_one
        _ ≤ qj ^ (2 * ej) * (2 * (qj - 1)) := Nat.mul_le_mul_left _ hqle
        _ = (qj - 1) * (2 * qj ^ (2 * ej)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_c hqj (2 * ej)) hdvd) hσ_lt

private theorem radical_le_of_prime_dvd_c {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
        Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem sigma_prod_prime_pows_c (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    σ 1 (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, σ 1 (p ^ e p) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact ArithmeticFunction.isMultiplicative_sigma.1
  | @insert a s ha ih =>
    have hap := hs a (Finset.mem_insert_self a s)
    have hsp : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) :=
      Nat.Coprime.prod_right fun p hp ↦
        ((Nat.coprime_primes hap (hsp p hp)).mpr (fun heq ↦ ha (heq ▸ hp))).pow _ _
    rw [Finset.prod_insert ha, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      Finset.prod_insert ha, ih hsp]

private theorem factorization_prod_apply_c {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Nat.factorization_mul hfa (Finset.prod_ne_zero_iff.mpr hfs),
      add_apply, Finset.sum_insert ha, ih hfs]

private theorem sigma_prime_dvd_index_c {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q₀ qj : ℕ} (hq₀_m : q₀ ∈ P.m.primeFactors) (hqj_m : qj ∈ P.m.primeFactors) (hne : qj ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (qj ^ (2 * P.m.factorization qj)) ∣ P.index := by
  have hσ_m2 : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
    have hm2 : P.m ^ 2 = ∏ t ∈ P.m.primeFactors, t ^ (2 * P.m.factorization t) := by
      have hm_eq : ∏ t ∈ P.m.primeFactors, t ^ P.m.factorization t = P.m := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (m_pos_c P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [← pow_mul, mul_comm]
    rw [hm2]; exact sigma_prod_prime_pows_c _ _ (fun t ht ↦ Nat.prime_of_mem_primeFactors ht)
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
  obtain ⟨g0, hg0⟩ := hp_dvd
  have hd_eq : P.index = g0 * ∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t)) :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
      rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ hq₀_m, hg0]; ring)
  rw [hd_eq]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne, hqj_m⟩)) _

/-- 11. Borne par-composante `Eq_j` (`(q j)^((2 e_j - 1)*N - 2) < K(1/N)^N * q₀^(N+1) * (R' / q_j)^(N+1)`). -/
theorem alpha_one_per_component_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 1 ≤ N)
    {n q₀ qj ej R' : ℕ} (P : OddPerfectParams n)
    (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hej : 1 ≤ ej) (hR'_pos : 0 < R')
    (hσ_dvd : σ 1 (qj ^ (2 * ej)) ∣ P.index)
    (hrad_d : radical P.index = q₀ * R') (hqj_dvd_R' : qj ∣ R') :
    (qj : ℝ) ^ ((2 * ej - 1) * N - 2) <
      K (1 / (N : ℝ)) ^ N * (q₀ : ℝ) ^ (N + 1) * ((R' / qj : ℕ) : ℝ) ^ (N + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC (1 / (N : ℝ)) (by positivity)
  set R_o : ℕ := R' / qj
  have hRo_mul : qj * R_o = R' := Nat.mul_div_cancel' hqj_dvd_R'
  have hRo_pos : 0 < R_o := Nat.div_pos (Nat.le_of_dvd hR'_pos hqj_dvd_R') hqj_p.pos
  have heq : 1 + (qj - 1) * σ 1 (qj ^ (2 * ej)) = qj ^ (2 * ej + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hqj_p (2 * ej)
  have hqj2 : 2 ≤ qj := hqj_p.two_le
  have habc := hABC_ineq 1 ((qj - 1) * σ 1 (qj ^ (2 * ej))) (qj ^ (2 * ej + 1))
    Nat.zero_lt_one (Nat.mul_pos (by omega) (sigma_pp_pos_c hqj_p _)) heq (Nat.coprime_one_left _)
  set Rb : ℕ := (qj - 1) * qj * q₀ * R_o
  have hRb_pos : 0 < Rb := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hqj_p.pos) hq₀_p.pos) hRo_pos
  have hrad_le : radical (1 * ((qj - 1) * σ 1 (qj ^ (2 * ej))) * qj ^ (2 * ej + 1)) ≤ Rb := by
    refine radical_le_of_prime_dvd_c hRb_pos fun r hr hrd ↦ ?_
    rw [one_mul] at hrd
    rcases hr.dvd_mul.mp hrd with hrb | hrc
    · rcases hr.dvd_mul.mp hrb with hr1 | hrσ
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 qj) q₀) R_o
      · have hrd_d : r ∣ P.index := dvd_trans hrσ hσ_dvd
        have hrrad : r ∣ q₀ * R' := hrad_d ▸ Finset.dvd_prod_of_mem (fun x ↦ x)
          (Nat.mem_primeFactors.mpr ⟨hr, hrd_d, (index_pos_c P).ne'⟩)
        rw [← hRo_mul] at hrrad
        rcases hr.dvd_mul.mp hrrad with hrq0 | hrjRo
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq0 _) R_o
        · rcases hr.dvd_mul.mp hrjRo with hrj | hrRo
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrj _) q₀) R_o
          · exact dvd_mul_of_dvd_right hrRo _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrc) _) q₀) R_o
  have hRb_lt : Rb < qj ^ 2 * q₀ * R_o := by
    dsimp only [Rb]
    have h1 : (qj - 1) * qj < qj ^ 2 := by
      have ha : qj - 1 < qj := by omega
      calc (qj - 1) * qj < qj * qj := Nat.mul_lt_mul_of_pos_right ha hqj_p.pos
        _ = qj ^ 2 := by ring
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 hq₀_p.pos) hRo_pos
  have hc_lt : (qj : ℝ) ^ (2 * ej + 1) < K (1 / (N : ℝ)) * ((qj : ℝ) ^ 2 * (q₀ : ℝ) * (R_o : ℝ)) ^ (1 + 1 / (N : ℝ)) := by
    have h1 : (radical (1 * ((qj - 1) * σ 1 (qj ^ (2 * ej))) * qj ^ (2 * ej + 1)) : ℝ) ≤
        ((qj : ℝ) ^ 2 * (q₀ : ℝ) * (R_o : ℝ)) := by
      have : radical (1 * ((qj - 1) * σ 1 (qj ^ (2 * ej))) * qj ^ (2 * ej + 1)) ≤ qj ^ 2 * q₀ * R_o :=
        le_trans hrad_le hRb_lt.le
      exact_mod_cast this
    have h2 := lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)) hK_pos.le)
    simpa only [Nat.cast_pow] using h2
  have hN_pow := pow_lt_pow_left₀ hc_lt (by positivity) (by omega : N ≠ 0)
  rw [← pow_mul, mul_pow, ← Real.rpow_natCast (_ ^ _) N, ← Real.rpow_mul (by positivity)] at hN_pow
  have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hN_pos.ne']
  rw [hexp, Real.rpow_natCast, mul_pow, mul_pow, ← pow_mul] at hN_pow
  have hpos : (0 : ℝ) < (qj : ℝ) ^ (2 * (N + 1)) := pow_pos (Nat.cast_pos.mpr hqj_p.pos) _
  have hexp_le : ((2 * ej - 1) * N - 2) + 2 * (N + 1) ≤ (2 * ej + 1) * N := by
    have h1 : (2 * ej - 1) * N + 2 * N = (2 * ej + 1) * N := by
      zify [show 1 ≤ 2 * ej by omega]; ring
    have h2 : 2 * (N + 1) = 2 * N + 2 := by ring
    have h3 : 2 ≤ (2 * ej - 1) * N ∨ (2 * ej - 1) * N < 2 := le_or_gt 2 _
    omega
  have hle_lhs : (qj : ℝ) ^ ((2 * ej - 1) * N - 2) * (qj : ℝ) ^ (2 * (N + 1)) ≤
      (qj : ℝ) ^ ((2 * ej + 1) * N) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hqj_p.one_le) hexp_le
  have hcomb := lt_of_le_of_lt hle_lhs hN_pow
  have hrew : K (1 / (N : ℝ)) ^ N * ((qj : ℝ) ^ (2 * (N + 1)) * (q₀ : ℝ) ^ (N + 1) * (R_o : ℝ) ^ (N + 1)) =
      (K (1 / (N : ℝ)) ^ N * (q₀ : ℝ) ^ (N + 1) * (R_o : ℝ) ^ (N + 1)) * (qj : ℝ) ^ (2 * (N + 1)) := by
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hrew] at hcomb
  exact lt_of_mul_lt_mul_right hcomb hpos.le

/-- Helper combiné `★_comb(N)` (`e₀ = 1`) :
`P_rest ^ (2 * N - 2) < M ^ (3 * N) * R' ^ (5 * N + 1) * q₀ ^ (3 * N + 10)`. -/
private theorem star_comb_e0_one_c
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 1 ≤ N)
    {n k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (q : Fin k → ℕ) (i₀ : Fin k)
    (hα1 : P.α = 1) (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))))
    (he0 : P.m.factorization (q i₀) = 1)
    {C M : ℝ} (hC_pos : 0 < C) (hM1 : 1 ≤ M) (hCM : C ≤ M) (hKM : K (1 / (N : ℝ)) ≤ M)
    (hEq2_raw : (q i₀ : ℝ) ^ ((2 * N - 2) * (2 * 1 + 1)) *
        (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)) ^ (2 * N - 2) <
      C ^ (2 * N) * (eulerGeneratorCofactor P (q i₀) : ℝ) ^ N *
        ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ (4 * N) * (q i₀ : ℝ) ^ (N * (2 * 1 + 6))) :
    (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)) ^ (2 * N - 2) <
      M ^ (3 * N) * ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ (5 * N + 1) * (q i₀ : ℝ) ^ (3 * N + 10) := by
  set q₀ := q i₀
  set g := eulerGeneratorCofactor P q₀
  set R' := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_ge3 : 3 ≤ q₀ := by
    have hm_n : P.m ∣ n := by conv_rhs => rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_c hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_m i₀)) hm_n)
    have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hrad_g_dvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ ∣ R' := fun ℓ hℓ hℓg ↦ by
    have hℓ_d : ℓ ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓg hg_dvd_d, (index_pos_c P).ne'⟩
    have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
    have hℓ_ne : ℓ ≠ q₀ := fun heq ↦ hℓ.not_dvd_one (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hℓg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hℓ hq₀_p).mpr hℓ_ne).dvd_of_dvd_mul_left hℓ_rad
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
  have hEq2 : P_rest ^ (2 * N - 2) < C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (2 * N + 6) := by
    have hq_exp : (2 * N - 2) * (2 * 1 + 1) + (2 * N + 6) = N * (2 * 1 + 6) := by omega
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) ^ ((2 * N - 2) * (2 * 1 + 1)) := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) _
    have hrew : C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * 1 + 6)) =
        (q₀ : ℝ) ^ ((2 * N - 2) * (2 * 1 + 1)) * (C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (2 * N + 6)) := by
      rw [← hq_exp, pow_add]; simp only [mul_assoc, mul_left_comm, mul_comm]
    exact lt_of_mul_lt_mul_left (hrew ▸ hEq2_raw) hq_pos.le
  have hEq1 : (g : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R' : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 4) := by
    have h := alpha_one_eq1_cofactor_abc_bound K hABC N hN P hq₀_p hq₀_ge3 hg_pos hR'_pos hσ_eq_gp hrad_g_dvd
    rw [he0] at h
    have ha : (2 * 1 - 1) * N + 4 = N + 4 := by omega
    rwa [ha] at h
  have hCMK : C ^ (2 * N) * K (1 / (N : ℝ)) ^ N ≤ M ^ (3 * N) := by
    calc
      C ^ (2 * N) * K (1 / (N : ℝ)) ^ N ≤ M ^ (2 * N) * M ^ N :=
        mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM _) (pow_le_pow_left₀ hK_pos.le hKM _) (by positivity) (by positivity)
      _ = M ^ (3 * N) := by rw [← pow_add]; congr 1; omega
  have h1 := lt_trans hEq2 (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hEq1 (by positivity)) (pow_pos (Nat.cast_pos.mpr hR'_pos) _))
    (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) _))
  have hrew : C ^ (2 * N) * (K (1 / (N : ℝ)) ^ N * (R' : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 4)) *
      (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (2 * N + 6) =
      (C ^ (2 * N) * K (1 / (N : ℝ)) ^ N) * (R' : ℝ) ^ (5 * N + 1) * (q₀ : ℝ) ^ (3 * N + 10) := by
    have hR : (R' : ℝ) ^ (N + 1) * (R' : ℝ) ^ (4 * N) = (R' : ℝ) ^ (5 * N + 1) := by rw [← pow_add]; congr 1; omega
    have hq : (q₀ : ℝ) ^ (N + 4) * (q₀ : ℝ) ^ (2 * N + 6) = (q₀ : ℝ) ^ (3 * N + 10) := by rw [← pow_add]; congr 1; omega
    rw [← hR, ← hq]; simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hrew] at h1
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCMK (by positivity)) (by positivity))

/-- 12. **Percée `T17-C` (Partie 1) — `|J| = 1, a₁ = 2, 3 ≤ e₁` (TOUT `k ≥ 2, g ≥ 1`, `N = 120`)** :
`e₁ ≥ 4` via `★_comb(120)` (`rad < 2^19 * M^36`) et `e₁ = 3` via `★_comb(120)^2 · Eq₁(120)` (`rad < 2^17 * M^30`) ! -/
theorem lock_c_any_k_e0_one_single_high_exp_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ j₁ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ →
        3 ≤ P.m.factorization (q j₁) →
        (q i₀) ^ 2 ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 19 * M ^ 36 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 120 (by decide)
  set M : ℝ := max (max C (K (1 / 120))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 120) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_c K hABC (Nat.ceil ((2 : ℝ) ^ 19 * M ^ 36))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ j₁ hα1 hq_inj hq_img hp_dvd he0 hj1_ne he1_ge3 hq02_dvd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set e1 : ℕ := e j₁
  have he1_ge3' : 3 ≤ e1 := he1_ge3
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
  have hraw := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hraw
  have hcomb : P_rest ^ 238 < M ^ 360 * (R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0
    rw [he0'] at hraw
    have h := star_comb_e0_one_c K hABC 120 (by decide) hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0
      hC_pos hM1 hCM (by simpa using hKM) hraw
    simpa only [show 2 * 120 - 2 = 238 by decide, show 3 * 120 = 360 by decide,
      show 5 * 120 + 1 = 601 by decide, show 3 * 120 + 10 = 370 by decide] using h
  have hq02_lt : (q₀ : ℝ) ^ 2 < 2 * (q j₁ : ℝ) ^ (2 * e1) := by
    exact_mod_cast dvd_sigma_lt_two_mul_pow_c (hq_p j₁) hq02_dvd
  have hj1_mem : j₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j₁⟩
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 19 * M ^ 36 := by
    by_cases he1_4 : 4 ≤ e1
    · -- `4 ≤ e₁` : `q₀^380 < 2^190 * q₁^(380 e1)`, `D = 10`, `rad < 2^19 * M^36`
      have hq0_380 : (q₀ : ℝ) ^ 380 < (2 : ℝ) ^ 190 * (q j₁ : ℝ) ^ (380 * e1) := by
        have hp := pow_lt_pow_left₀ hq02_lt (by positivity) (by decide : 190 ≠ 0)
        simpa only [mul_pow, ← pow_mul, show 2 * e1 * 190 = 380 * e1 by ring] using hp
      have hP_low : (q j₁ : ℝ) ^ (380 * e1) * (R' : ℝ) ^ 611 ≤ P_rest ^ 238 := by
        dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 611) hj1_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 238) hj1_mem,
          ← mul_assoc]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · rw [← pow_add, ← pow_mul]
          exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₁).one_le) (by change 380 * e1 + 611 ≤ (2 * e1 + 1) * 238; omega)
        · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
          rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
      have h10 : (radical P.index : ℝ) ^ 10 < ((2 : ℝ) ^ 19 * M ^ 36) ^ 10 := by
        have hpos : (0 : ℝ) < (R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370 :=
          mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 601) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 370)
        have hmul : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) <
            ((2 : ℝ) ^ 19 * M ^ 36) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) := by
          have hs1 : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) = (q₀ : ℝ) ^ 380 * (R' : ℝ) ^ 611 := by
            rw [hrad_r, mul_pow]
            have hq : (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 370 = (q₀ : ℝ) ^ 380 := by rw [← pow_add]
            have hR : (R' : ℝ) ^ 10 * (R' : ℝ) ^ 601 = (R' : ℝ) ^ 611 := by rw [← pow_add]
            rw [← hq, ← hR]; simp only [mul_assoc, mul_left_comm, mul_comm]
          have hs2 : (q₀ : ℝ) ^ 380 * (R' : ℝ) ^ 611 < (2 : ℝ) ^ 190 * P_rest ^ 238 :=
            lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_380 (pow_pos (Nat.cast_pos.mpr hR'_pos) 611))
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity))
          have hs3 := mul_lt_mul_of_pos_left hcomb (by positivity : (0 : ℝ) < (2 : ℝ) ^ 190)
          have hs4 : (2 : ℝ) ^ 190 * (M ^ 360 * (R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) =
              ((2 : ℝ) ^ 19 * M ^ 36) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; simp only [mul_assoc]
          exact hs4 ▸ lt_trans (hs1 ▸ hs2) hs3
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 10 (by positivity) h10
    · -- `e₁ = 3` : `★_comb(120)^2 · Eq₁(120)` ⇒ `(q₀ * R')^28 < 2^450 * M^840 ⇒ rad < 2^17 * M^30 < 2^19 * M^36` !
      have he1_3 : e1 = 3 := by omega
      have hqj_dvd_R' : q j₁ ∣ R' := Finset.dvd_prod_of_mem q hj1_mem
      have hσ_dvd : σ 1 ((q j₁) ^ (2 * e1)) ∣ P.index :=
        sigma_prime_dvd_index_c P hα1 (hq_m i₀) (hq_m j₁) (fun h ↦ hj1_ne (hq_inj h)) hp_dvd
      have hEq1_raw := alpha_one_per_component_abc_bound K hABC 120 (by decide) P hq₀_p (hq_p j₁) (by omega)
        hR'_pos hσ_dvd hrad_eq.symm hqj_dvd_R'
      have hEq1 : (q j₁ : ℝ) ^ 719 < M ^ 120 * (q₀ : ℝ) ^ 121 * (R' : ℝ) ^ 121 := by
        have hRo_mul : ((q j₁ : ℕ) : ℝ) * ((R' / q j₁ : ℕ) : ℝ) = (R' : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hqj_dvd_R'
        have h1 : (q j₁ : ℝ) ^ 598 < M ^ 120 * (q₀ : ℝ) ^ 121 * ((R' / q j₁ : ℕ) : ℝ) ^ 121 := by
          have he1' : (2 * e1 - 1) * 120 - 2 = 598 := by omega
          rw [he1'] at hEq1_raw
          have hK120 : K (1 / (120 : ℕ)) ^ 120 ≤ M ^ 120 := by
            have hKp : 0 < K (1 / 120) := (hABC (1 / 120) (by norm_num)).1
            exact pow_le_pow_left₀ (by simpa using hKp.le) (by simpa using hKM) 120
          exact lt_of_lt_of_le hEq1_raw (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK120 (by positivity)) (by positivity))
        have hmul := mul_lt_mul_of_pos_left h1 (pow_pos (Nat.cast_pos.mpr (hq_p j₁).pos) 121)
        have hL : (q j₁ : ℝ) ^ 121 * (q j₁ : ℝ) ^ 598 = (q j₁ : ℝ) ^ 719 := by rw [← pow_add]
        have hR : (q j₁ : ℝ) ^ 121 * (M ^ 120 * (q₀ : ℝ) ^ 121 * ((R' / q j₁ : ℕ) : ℝ) ^ 121) =
            M ^ 120 * (q₀ : ℝ) ^ 121 * (R' : ℝ) ^ 121 := by
          rw [← hRo_mul, mul_pow]; simp only [mul_assoc, mul_left_comm, mul_comm]
        rwa [hL, hR] at hmul
      have hcomb2 : P_rest ^ 476 < M ^ 720 * (R' : ℝ) ^ 1202 * (q₀ : ℝ) ^ 740 := by
        have hp := pow_lt_pow_left₀ hcomb (by positivity) (by decide : 2 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using hp
      have hProd : P_rest ^ 476 * (q j₁ : ℝ) ^ 719 < M ^ 840 * (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861 := by
        have hp := mul_lt_mul'' hcomb2 hEq1 (by positivity) (by positivity)
        have hM : M ^ 720 * M ^ 120 = M ^ 840 := by rw [← pow_add]
        have hR : (R' : ℝ) ^ 1202 * (R' : ℝ) ^ 121 = (R' : ℝ) ^ 1323 := by rw [← pow_add]
        have hq : (q₀ : ℝ) ^ 740 * (q₀ : ℝ) ^ 121 = (q₀ : ℝ) ^ 861 := by rw [← pow_add]
        have hrew : M ^ 720 * (R' : ℝ) ^ 1202 * (q₀ : ℝ) ^ 740 * (M ^ 120 * (q₀ : ℝ) ^ 121 * (R' : ℝ) ^ 121) =
            M ^ 840 * (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861 := by
          rw [← hM, ← hR, ← hq]; simp only [mul_assoc, mul_left_comm, mul_comm]
        rwa [hrew] at hp
      have hq0_900 : (q₀ : ℝ) ^ 900 < (2 : ℝ) ^ 450 * (q j₁ : ℝ) ^ 2700 := by
        have hc : (q₀ : ℝ) ^ 2 < 2 * (q j₁ : ℝ) ^ 6 := by simpa only [he1_3] using hq02_lt
        have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 450 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using hp
      have hP_low : (q j₁ : ℝ) ^ 2700 * (R' : ℝ) ^ 1351 ≤ P_rest ^ 476 * (q j₁ : ℝ) ^ 719 := by
        have hP1 : (q j₁ : ℝ) ^ 1981 * (R' : ℝ) ^ 1351 ≤ P_rest ^ 476 := by
          dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
          rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 1351) hj1_mem,
            ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 476) hj1_mem,
            ← mul_assoc]
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · rw [← pow_add, ← pow_mul]
            exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₁).one_le) (by change 1981 + 1351 ≤ (2 * e1 + 1) * 476; omega)
          · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
            rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
        have h2700 : (q j₁ : ℝ) ^ 2700 = (q j₁ : ℝ) ^ 1981 * (q j₁ : ℝ) ^ 719 := by rw [← pow_add]
        rw [h2700]
        have hsw : (q j₁ : ℝ) ^ 1981 * (q j₁ : ℝ) ^ 719 * (R' : ℝ) ^ 1351 =
            ((q j₁ : ℝ) ^ 1981 * (R' : ℝ) ^ 1351) * (q j₁ : ℝ) ^ 719 := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
        rw [hsw]; exact mul_le_mul_of_nonneg_right hP1 (by positivity)
      have h28 : (radical P.index : ℝ) ^ 28 < ((2 : ℝ) ^ 19 * M ^ 36) ^ 28 := by
        have hpos : (0 : ℝ) < (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861 :=
          mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 1323) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 861)
        have hq_le : (q₀ : ℝ) ^ 889 ≤ (q₀ : ℝ) ^ 900 :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
        have h2le : (2 : ℝ) ^ 450 ≤ ((2 : ℝ) ^ 19) ^ 28 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hMle : M ^ 840 ≤ (M ^ 36) ^ 28 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
        have hmul : (radical P.index : ℝ) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) <
            ((2 : ℝ) ^ 19 * M ^ 36) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) := by
          have hs1 : (radical P.index : ℝ) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) = (q₀ : ℝ) ^ 889 * (R' : ℝ) ^ 1351 := by
            rw [hrad_r, mul_pow]
            have hq : (q₀ : ℝ) ^ 28 * (q₀ : ℝ) ^ 861 = (q₀ : ℝ) ^ 889 := by rw [← pow_add]
            have hR : (R' : ℝ) ^ 28 * (R' : ℝ) ^ 1323 = (R' : ℝ) ^ 1351 := by rw [← pow_add]
            rw [← hq, ← hR]; simp only [mul_assoc, mul_left_comm, mul_comm]
          have hs2 : (q₀ : ℝ) ^ 889 * (R' : ℝ) ^ 1351 < (2 : ℝ) ^ 450 * (P_rest ^ 476 * (q j₁ : ℝ) ^ 719) :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
              (lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_900 (pow_pos (Nat.cast_pos.mpr hR'_pos) 1351))
                (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity)))
          have hs3 := mul_lt_mul_of_pos_left hProd (by positivity : (0 : ℝ) < (2 : ℝ) ^ 450)
          have hs4 : (2 : ℝ) ^ 450 * (M ^ 840 * (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) ≤
              ((2 : ℝ) ^ 19 * M ^ 36) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) := by
            rw [mul_pow]
            have hsw : (2 : ℝ) ^ 450 * (M ^ 840 * (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) =
                ((2 : ℝ) ^ 450 * M ^ 840) * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) := by simp only [mul_assoc]
            rw [hsw]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hMle (by positivity) (by positivity)) (by positivity)
          exact lt_of_lt_of_le (lt_trans (hs1 ▸ hs2) hs3) hs4
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 28 (by positivity) h28
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

/-- 13. **Percée `T17-C` (Partie 2) — `|J| = 2, a₁ = a₂ = 1, 3 * (e₁ + e₂) < 2 * e₁ * e₂` (TOUT `k ≥ 3, g ≥ 1`, `N = 896`)**. -/
theorem lock_c_any_k_e0_one_pair_high_exp_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ j₁ j₂ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ → j₂ ≠ i₀ → j₁ ≠ j₂ →
        q i₀ ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) →
        q i₀ ∣ σ 1 ((q j₂) ^ (2 * P.m.factorization (q j₂))) →
        3 * (P.m.factorization (q j₁) + P.m.factorization (q j₂)) <
          2 * P.m.factorization (q j₁) * P.m.factorization (q j₂) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 359 * M ^ 269 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 896 (by decide)
  set M : ℝ := max (max C (K (1 / 896))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 896) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_c K hABC (Nat.ceil ((2 : ℝ) ^ 359 * M ^ 269))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12 hd1 hd2 hpair hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set e1 : ℕ := e j₁
  set e2 : ℕ := e j₂
  have hpair' : 3 * (e1 + e2) < 2 * e1 * e2 := hpair
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hraw := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hraw
  have hcomb : P_rest ^ 1790 < M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0
    rw [he0'] at hraw
    have h := star_comb_e0_one_c K hABC 896 (by decide) hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0
      hC_pos hM1 hCM (by simpa using hKM) hraw
    simpa only [show 2 * 896 - 2 = 1790 by decide, show 3 * 896 = 2688 by decide,
      show 5 * 896 + 1 = 4481 by decide, show 3 * 896 + 10 = 2698 by decide] using h
  have he1_pos : 1 ≤ e1 := he_pos j₁
  have he2_pos : 1 ≤ e2 := he_pos j₂
  have he1_ge2 : 2 ≤ e1 := by nlinarith
  have he2_ge2 : 2 ≤ e2 := by nlinarith
  have h14_pair : 14 * (e1 + e2) ≤ 9 * e1 * e2 := by
    have hcases : (e1 = 2 ∧ 7 ≤ e2) ∨ (e2 = 2 ∧ 7 ≤ e1) ∨ (e1 = 3 ∧ 4 ≤ e2) ∨ (e2 = 3 ∧ 4 ≤ e1) ∨ (4 ≤ e1 ∧ 4 ≤ e2) := by
      by_cases h1 : e1 = 2
      · left; exact ⟨h1, by nlinarith⟩
      · by_cases h2 : e2 = 2
        · right; left; exact ⟨h2, by nlinarith⟩
        · by_cases h3 : e1 = 3
          · right; right; left; exact ⟨h3, by nlinarith⟩
          · by_cases h4 : e2 = 3
            · right; right; right; left; exact ⟨h4, by nlinarith⟩
            · right; right; right; right; omega
    rcases hcases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, h2⟩ <;> nlinarith
  set A1 : ℕ := (3580 * e1 - 2701) / (2 * e1)
  set A2 : ℕ := (3580 * e2 - 2701) / (2 * e2)
  have hA1_le : 2 * e1 * A1 + 4491 ≤ (2 * e1 + 1) * 1790 := by
    have hdiv : 2 * e1 * A1 ≤ 3580 * e1 - 2701 := Nat.mul_div_le _ _
    omega
  have hA2_le : 2 * e2 * A2 + 4491 ≤ (2 * e2 + 1) * 1790 := by
    have hdiv : 2 * e2 * A2 ≤ 3580 * e2 - 2701 := Nat.mul_div_le _ _
    omega
  have hA1_ge : 3578 * e1 - 2700 ≤ 2 * e1 * A1 := by
    have hmod := Nat.div_add_mod (3580 * e1 - 2701) (2 * e1)
    have hlt := Nat.mod_lt (3580 * e1 - 2701) (by omega : 0 < 2 * e1)
    omega
  have hA2_ge : 3578 * e2 - 2700 ≤ 2 * e2 * A2 := by
    have hmod := Nat.div_add_mod (3580 * e2 - 2701) (2 * e2)
    have hlt := Nat.mod_lt (3580 * e2 - 2701) (by omega : 0 < 2 * e2)
    omega
  have hA_sum_ge : 2708 ≤ A1 + A2 := by
    have hmul : 2 * e1 * e2 * 2708 ≤ 2 * e1 * e2 * (A1 + A2) := by
      have h1 : 3578 * e1 * e2 - 2700 * e2 ≤ 2 * e1 * e2 * A1 := by
        have := Nat.mul_le_mul_right e2 hA1_ge
        zify [show 2700 ≤ 3578 * e1 by omega] at this ⊢; linarith
      have h2 : 3578 * e1 * e2 - 2700 * e1 ≤ 2 * e1 * e2 * A2 := by
        have := Nat.mul_le_mul_right e1 hA2_ge
        zify [show 2700 ≤ 3578 * e2 by omega] at this ⊢; linarith
      have h3 : 14 * (2700 * (e1 + e2)) ≤ 2700 * (9 * e1 * e2) := by nlinarith
      zify [show 2700 * e2 ≤ 3578 * e1 * e2 by nlinarith, show 2700 * e1 ≤ 3578 * e1 * e2 by nlinarith] at h1 h2 ⊢
      linarith
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hA_sum_le : A1 + A2 ≤ 3584 := by
    have h1 : A1 ≤ 1790 := Nat.div_le_of_le_mul (by omega)
    have h2 : A2 ≤ 1790 := Nat.div_le_of_le_mul (by omega)
    omega
  have hA1_pos : 0 < A1 := by have : 0 < 3578 * e1 - 2700 := by omega; nlinarith
  have hA2_pos : 0 < A2 := by have : 0 < 3578 * e2 - 2700 := by omega; nlinarith
  have hq0_1 : (q₀ : ℝ) < 2 * (q j₁ : ℝ) ^ (2 * e1) := by exact_mod_cast dvd_sigma_lt_two_mul_pow_c (hq_p j₁) hd1
  have hq0_2 : (q₀ : ℝ) < 2 * (q j₂ : ℝ) ^ (2 * e2) := by exact_mod_cast dvd_sigma_lt_two_mul_pow_c (hq_p j₂) hd2
  have hq0_prod : (q₀ : ℝ) ^ (A1 + A2) < (2 : ℝ) ^ (A1 + A2) * ((q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₂ : ℝ) ^ (2 * e2 * A2)) := by
    have h1 : (q₀ : ℝ) ^ A1 < (2 : ℝ) ^ A1 * (q j₁ : ℝ) ^ (2 * e1 * A1) := by
      have hp := pow_lt_pow_left₀ hq0_1 (Nat.cast_nonneg _) hA1_pos.ne'
      simpa only [mul_pow, ← pow_mul] using hp
    have h2 : (q₀ : ℝ) ^ A2 < (2 : ℝ) ^ A2 * (q j₂ : ℝ) ^ (2 * e2 * A2) := by
      have hp := pow_lt_pow_left₀ hq0_2 (Nat.cast_nonneg _) hA2_pos.ne'
      simpa only [mul_pow, ← pow_mul] using hp
    rw [pow_add, pow_add]
    have hp := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hp
  have hP_low : (q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₂ : ℝ) ^ (2 * e2 * A2) * (R' : ℝ) ^ 4491 ≤ P_rest ^ 1790 := by
    have hj1_mem : j₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j₁⟩
    have hj2_mem : j₂ ∈ (Finset.univ.erase i₀).erase j₁ := Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_erase.mpr ⟨hj2_ne, Finset.mem_univ j₂⟩⟩
    dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 4491) hj1_mem,
      ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j₁) (fun j ↦ (q j : ℝ) ^ 4491) hj2_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790) hj1_mem,
      ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j₁) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790) hj2_mem]
    have h1 : (q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₁ : ℝ) ^ 4491 ≤ ((q j₁ : ℝ) ^ (2 * e1 + 1)) ^ 1790 := by
      rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₁).one_le) hA1_le
    have h2 : (q j₂ : ℝ) ^ (2 * e2 * A2) * (q j₂ : ℝ) ^ 4491 ≤ ((q j₂ : ℝ) ^ (2 * e2 + 1)) ^ 1790 := by
      rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₂).one_le) hA2_le
    have hrest : ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, (q j : ℝ) ^ 4491 ≤
        ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790 := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
    calc
      (q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₂ : ℝ) ^ (2 * e2 * A2) *
          ((q j₁ : ℝ) ^ 4491 * ((q j₂ : ℝ) ^ 4491 * ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, (q j : ℝ) ^ 4491))
          = ((q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₁ : ℝ) ^ 4491) *
              (((q j₂ : ℝ) ^ (2 * e2 * A2) * (q j₂ : ℝ) ^ 4491) *
                ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, (q j : ℝ) ^ 4491) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ ≤ ((q j₁ : ℝ) ^ (2 * e1 + 1)) ^ 1790 *
            (((q j₂ : ℝ) ^ (2 * e2 + 1)) ^ 1790 *
              ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790) :=
          mul_le_mul h1 (mul_le_mul h2 hrest (by positivity) (by positivity)) (by positivity) (by positivity)
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 359 * M ^ 269 := by
    have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
    have h10 : (radical P.index : ℝ) ^ 10 < ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 := by
      have hpos : (0 : ℝ) < (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698 :=
        mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 4481) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 2698)
      have hq_le : (q₀ : ℝ) ^ 2708 ≤ (q₀ : ℝ) ^ (A1 + A2) :=
        pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) hA_sum_ge
      have h2_le : (2 : ℝ) ^ (A1 + A2) ≤ ((2 : ℝ) ^ 359) ^ 10 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hM_le : M ^ 2688 ≤ (M ^ 269) ^ 10 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
      have hmul : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) <
          ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := by
        have hs1 : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) = (q₀ : ℝ) ^ 2708 * (R' : ℝ) ^ 4491 := by
          rw [hrad_r, mul_pow]
          have hq : (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 2698 = (q₀ : ℝ) ^ 2708 := by rw [← pow_add]
          have hR : (R' : ℝ) ^ 10 * (R' : ℝ) ^ 4481 = (R' : ℝ) ^ 4491 := by rw [← pow_add]
          rw [← hq, ← hR]; simp only [mul_assoc, mul_left_comm, mul_comm]
        have hs2 : (q₀ : ℝ) ^ 2708 * (R' : ℝ) ^ 4491 < (2 : ℝ) ^ (A1 + A2) * P_rest ^ 1790 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
            (lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 4491))
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity)))
        have hs3 := mul_lt_mul_of_pos_left hcomb (by positivity : (0 : ℝ) < (2 : ℝ) ^ (A1 + A2))
        have hs4 : (2 : ℝ) ^ (A1 + A2) * (M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) ≤
            ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := by
          rw [mul_pow]
          have hrew : (2 : ℝ) ^ (A1 + A2) * (M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) =
              ((2 : ℝ) ^ (A1 + A2) * M ^ 2688) * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := by simp only [mul_assoc]
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2_le hM_le (by positivity) (by positivity)) (by positivity)
        exact lt_of_lt_of_le (lt_trans (hs1 ▸ hs2) hs3) hs4
      exact lt_of_mul_lt_mul_right hmul hpos.le
    exact lt_of_pow_lt_pow_left₀ 10 (by positivity) h10
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

/-- 14. **Percée `T17-C` (Partie 3) — `ω(d) = 3, 2 ≤ e₁, e₂ = 2, a₂ = 2` (`N = 32`, `★_comb · Eq₂⁴`)** :
`(radical P.index : ℝ) < 2 ^ 8 * M ^ 14 ∧ n < B_fin` ! -/
theorem lock_c_omega_three_e0_one_e2_two_a2_two_of_joint_radical
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : MvPolynomial (Fin 3) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ)
        (i₀ j₁ j₂ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ → j₂ ≠ i₀ → j₁ ≠ j₂ →
        2 ≤ P.m.factorization (q j₁) → P.m.factorization (q j₂) = 2 →
        (q i₀) ^ 2 ∣ σ 1 ((q j₂) ^ 4) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 8 * M ^ 14 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ 3 32 (by decide)
  set M : ℝ := max (max C (K (1 / 32))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 32) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_c K hABC (Nat.ceil ((2 : ℝ) ^ 8 * M ^ 14))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12 he1_ge2 he2_eq2 hq02_dvd hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ := q i₀; set q₁ := q j₁; set q₂ := q j₂; set e1 := e j₁
  have he1_ge2' : 2 ≤ e1 := he1_ge2
  set R' := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀; have hq₁_p : q₁.Prime := hq_p j₁; have hq₂_p : q₂.Prime := hq_p j₂
  have herase : Finset.univ.erase i₀ = ({j₁, j₂} : Finset (Fin 3)) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]; omega
  have hR'_eq : R' = q₁ * q₂ := by dsimp only [R']; rw [herase, Finset.prod_pair hj12]
  have hPrest_eq : P_rest = (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ 5 := by
    dsimp only [P_rest]; rw [herase, Finset.prod_pair hj12]
    change (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ (2 * e j₂ + 1) = _
    have : e j₂ = 2 := he2_eq2; rw [this]
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by
    rw [hR'_eq] at hrad_eq; exact_mod_cast hrad_eq.symm
  have hraw := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hraw
  have hcomb : P_rest ^ 62 < M ^ 96 * (R' : ℝ) ^ 161 * (q₀ : ℝ) ^ 106 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0; rw [he0'] at hraw
    have h := star_comb_e0_one_c K hABC 32 (by decide) hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0
      hC_pos hM1 hCM (by simpa using hKM) hraw
    simpa only [show 2 * 32 - 2 = 62 by decide, show 3 * 32 = 96 by decide,
      show 5 * 32 + 1 = 161 by decide, show 3 * 32 + 10 = 106 by decide] using h
  have hσ2_dvd : σ 1 (q₂ ^ (2 * 2)) ∣ P.index := by
    have h := sigma_prime_dvd_index_c P hα1 (hq_m i₀) (hq_m j₂) (fun h ↦ hj2_ne (hq_inj h)) hp_dvd
    simpa only [he2_eq2] using h
  have hEq2_raw := alpha_one_per_component_abc_bound K hABC 32 (by decide) P hq₀_p hq₂_p (by decide)
    hR'_pos hσ2_dvd hrad_eq.symm (by rw [hR'_eq]; exact dvd_mul_left q₂ q₁)
  have hEq2 : (q₂ : ℝ) ^ 94 < M ^ 32 * (q₀ : ℝ) ^ 33 * (q₁ : ℝ) ^ 33 := by
    have hdiv : R' / q₂ = q₁ := by rw [hR'_eq]; exact Nat.mul_div_cancel q₁ hq₂_p.pos
    rw [hdiv] at hEq2_raw
    have hK32 : K (1 / (32 : ℕ)) ^ 32 ≤ M ^ 32 := by
      have hKp : 0 < K (1 / 32) := (hABC (1 / 32) (by norm_num)).1
      exact pow_le_pow_left₀ (by simpa using hKp.le) (by simpa using hKM) 32
    exact lt_of_lt_of_le (by simpa only [show (2 * 2 - 1) * 32 - 2 = 94 by decide] using hEq2_raw)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK32 (by positivity)) (by positivity))
  have hEq2_4 : (q₂ : ℝ) ^ 376 < M ^ 128 * (q₀ : ℝ) ^ 132 * (q₁ : ℝ) ^ 132 := by
    have hp := pow_lt_pow_left₀ hEq2 (by positivity) (by decide : 4 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have hcomb_exp : (q₁ : ℝ) ^ (124 * e1 - 99) * (q₂ : ℝ) ^ 149 < M ^ 96 * (q₀ : ℝ) ^ 106 := by
    have hRcast : (R' : ℝ) ^ 161 = (q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161 := by rw [hR'_eq]; push_cast; rw [mul_pow]
    rw [hPrest_eq, mul_pow, ← pow_mul, ← pow_mul, hRcast] at hcomb
    have hpos : (0 : ℝ) < (q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161 :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 161) (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 161)
    have hL : (q₁ : ℝ) ^ ((2 * e1 + 1) * 62) * (q₂ : ℝ) ^ (5 * 62) =
        ((q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161) * ((q₁ : ℝ) ^ (124 * e1 - 99) * (q₂ : ℝ) ^ 149) := by
      have ha : (q₁ : ℝ) ^ 161 * (q₁ : ℝ) ^ (124 * e1 - 99) = (q₁ : ℝ) ^ ((2 * e1 + 1) * 62) := by
        rw [← pow_add]; congr 1; omega
      have hb : (q₂ : ℝ) ^ 161 * (q₂ : ℝ) ^ 149 = (q₂ : ℝ) ^ (5 * 62) := by rw [← pow_add]
      rw [← ha, ← hb]; simp only [mul_assoc, mul_left_comm, mul_comm]
    have hR : M ^ 96 * ((q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161) * (q₀ : ℝ) ^ 106 =
        ((q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161) * (M ^ 96 * (q₀ : ℝ) ^ 106) := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    exact lt_of_mul_lt_mul_left (by rwa [hL, hR] at hcomb) hpos.le
  have hProd : (q₁ : ℝ) ^ 17 * (q₂ : ℝ) ^ 525 < M ^ 224 * (q₀ : ℝ) ^ 238 := by
    have hq1_le : (q₁ : ℝ) ^ 149 ≤ (q₁ : ℝ) ^ (124 * e1 - 99) :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
    have hc1 : (q₁ : ℝ) ^ 149 * (q₂ : ℝ) ^ 149 < M ^ 96 * (q₀ : ℝ) ^ 106 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq1_le (by positivity)) hcomb_exp
    have hp := mul_lt_mul'' hc1 hEq2_4 (by positivity) (by positivity)
    have hpos : (0 : ℝ) < (q₁ : ℝ) ^ 132 := pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 132
    have hL : (q₁ : ℝ) ^ 149 * (q₂ : ℝ) ^ 149 * (q₂ : ℝ) ^ 376 = (q₁ : ℝ) ^ 132 * ((q₁ : ℝ) ^ 17 * (q₂ : ℝ) ^ 525) := by
      have ha : (q₁ : ℝ) ^ 132 * (q₁ : ℝ) ^ 17 = (q₁ : ℝ) ^ 149 := by rw [← pow_add]
      have hb : (q₂ : ℝ) ^ 149 * (q₂ : ℝ) ^ 376 = (q₂ : ℝ) ^ 525 := by rw [← pow_add]
      rw [← ha, ← hb]; simp only [mul_assoc, mul_left_comm, mul_comm]
    have hR : M ^ 96 * (q₀ : ℝ) ^ 106 * (M ^ 128 * (q₀ : ℝ) ^ 132 * (q₁ : ℝ) ^ 132) =
        (q₁ : ℝ) ^ 132 * (M ^ 224 * (q₀ : ℝ) ^ 238) := by
      have hM : M ^ 96 * M ^ 128 = M ^ 224 := by rw [← pow_add]
      have hq : (q₀ : ℝ) ^ 106 * (q₀ : ℝ) ^ 132 = (q₀ : ℝ) ^ 238 := by rw [← pow_add]
      rw [← hM, ← hq]; simp only [mul_assoc, mul_left_comm, mul_comm]
    exact lt_of_mul_lt_mul_left (by rwa [hL, hR] at hp) hpos.le
  have hq0_254 : (q₀ : ℝ) ^ 254 < (2 : ℝ) ^ 127 * (q₂ : ℝ) ^ 508 := by
    have h1 : (q₀ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ 4 := by
      exact_mod_cast dvd_sigma_lt_two_mul_pow_c hq₂_p (show q₀ ^ 2 ∣ σ 1 (q₂ ^ (2 * 2)) from hq02_dvd)
    have hp := pow_lt_pow_left₀ h1 (by positivity) (by decide : 127 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 8 * M ^ 14 := by
    have h16 : (radical P.index : ℝ) ^ 16 < ((2 : ℝ) ^ 8 * M ^ 14) ^ 16 := by
      have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 238 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 238
      have hmul : (radical P.index : ℝ) ^ 16 * (q₀ : ℝ) ^ 238 < ((2 : ℝ) ^ 8 * M ^ 14) ^ 16 * (q₀ : ℝ) ^ 238 := by
        have hs1 : (radical P.index : ℝ) ^ 16 * (q₀ : ℝ) ^ 238 = (q₀ : ℝ) ^ 254 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 16) := by
          rw [hrad_r, mul_pow, mul_pow]
          have hq : (q₀ : ℝ) ^ 16 * (q₀ : ℝ) ^ 238 = (q₀ : ℝ) ^ 254 := by rw [← pow_add]
          rw [← hq]; simp only [mul_assoc, mul_left_comm, mul_comm]
        have hs2 : (q₀ : ℝ) ^ 254 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 16) < (2 : ℝ) ^ 127 * ((q₁ : ℝ) ^ 17 * (q₂ : ℝ) ^ 525) := by
          have h1 := mul_lt_mul_of_pos_right hq0_254
            (mul_pos (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 16) (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 16))
          have hq1 : (q₁ : ℝ) ^ 16 ≤ (q₁ : ℝ) ^ 17 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
          have hq2 : (q₂ : ℝ) ^ 524 ≤ (q₂ : ℝ) ^ 525 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by decide)
          have hrew : (2 : ℝ) ^ 127 * (q₂ : ℝ) ^ 508 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 16) =
              (2 : ℝ) ^ 127 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 524) := by
            have hb : (q₂ : ℝ) ^ 508 * (q₂ : ℝ) ^ 16 = (q₂ : ℝ) ^ 524 := by rw [← pow_add]
            rw [← hb]; simp only [mul_assoc, mul_left_comm, mul_comm]
          exact lt_of_lt_of_le (hrew ▸ h1) (mul_le_mul_of_nonneg_left
            (mul_le_mul hq1 hq2 (by positivity) (by positivity)) (by positivity))
        have hs3 := mul_lt_mul_of_pos_left hProd (by positivity : (0 : ℝ) < (2 : ℝ) ^ 127)
        have h2le : (2 : ℝ) ^ 127 ≤ ((2 : ℝ) ^ 8) ^ 16 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hMeq : M ^ 224 = (M ^ 14) ^ 16 := by rw [← pow_mul]
        have hs4 : (2 : ℝ) ^ 127 * (M ^ 224 * (q₀ : ℝ) ^ 238) ≤ ((2 : ℝ) ^ 8 * M ^ 14) ^ 16 * (q₀ : ℝ) ^ 238 := by
          rw [mul_pow, ← hMeq]
          have hrew : (2 : ℝ) ^ 127 * (M ^ 224 * (q₀ : ℝ) ^ 238) = ((2 : ℝ) ^ 127 * M ^ 224) * (q₀ : ℝ) ^ 238 := by
            simp only [mul_assoc]
          rw [hrew]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
        exact lt_of_lt_of_le (lt_trans (hs1 ▸ hs2) hs3) hs4
      exact lt_of_mul_lt_mul_right hmul hpos.le
    exact lt_of_pow_lt_pow_left₀ 16 (by positivity) h16
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

/-- Helper modulaire `a = 1` pour `T17-A2`. -/
private theorem mod_a1_c {q₀ r t g : ℕ} (hr2 : 2 ≤ r) (hg1 : 1 ≤ g)
    (hdvd : r ∣ q₀ ^ 2 + q₀ + 1 + g) (hphi3 : r ^ 2 + r + 1 = t * q₀) :
    q₀ ^ 2 < 4 * (g + 3) * r ^ 3 := by
  have ht_pos : 0 < t := by rcases Nat.eq_zero_or_pos t with rfl | h; · simp at hphi3; nlinarith; · exact h
  have hid : ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) =
      (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) - (((g : ℤ) + 1) * t ^ 2 + t + 1) := by ring
  have hr_dvd_tq : (r : ℤ) ∣ (t * q₀ : ℤ) - 1 := ⟨(r : ℤ) + 1, by
    have h : ((r ^ 2 + r + 1 : ℕ) : ℤ) = ((t * q₀ : ℕ) : ℤ) := by exact_mod_cast hphi3
    push_cast at h; linarith⟩
  have hr_dvd_q : (r : ℤ) ∣ (q₀ : ℤ) ^ 2 + q₀ + 1 + g := by exact_mod_cast hdvd
  have hr_dvd_poly : r ∣ (g + 1) * t ^ 2 + t + 1 := by
    have hz : (r : ℤ) ∣ ((g : ℤ) + 1) * t ^ 2 + t + 1 := by
      have h1 := dvd_sub (dvd_mul_of_dvd_right hr_dvd_q ((t : ℤ) ^ 2))
        (dvd_mul_of_dvd_left hr_dvd_tq ((t * q₀ : ℤ) + t + 1))
      have h2 : (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) -
          ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) = ((g : ℤ) + 1) * t ^ 2 + t + 1 := by linarith
      rwa [h2] at h1
    exact_mod_cast hz
  have hr_le : r ≤ (g + 3) * t ^ 2 := by
    have h1 : r ≤ (g + 1) * t ^ 2 + t + 1 := Nat.le_of_dvd (by positivity) hr_dvd_poly
    have h2 : t + 1 ≤ 2 * t ^ 2 := by nlinarith
    nlinarith
  have htq_lt : t * q₀ < 2 * r ^ 2 := by nlinarith
  have hmul : r * q₀ ^ 2 < r * (4 * (g + 3) * r ^ 3) := by
    calc
      r * q₀ ^ 2 ≤ ((g + 3) * t ^ 2) * q₀ ^ 2 := Nat.mul_le_mul_right _ hr_le
      _ = (g + 3) * (t * q₀) ^ 2 := by ring
      _ < (g + 3) * (2 * r ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left htq_lt (by decide)) (by omega)
      _ = r * (4 * (g + 3) * r ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Helper modulaire `a = 2` pour `T17-A2`. -/
private theorem mod_a2_c {q₀ r t g : ℕ} (hr2 : 2 ≤ r) (hg1 : 1 ≤ g)
    (hdvd : r ∣ q₀ ^ 2 + q₀ + 1 + g) (hphi3 : r ^ 2 + r + 1 = t * q₀ ^ 2) :
    q₀ ^ 4 < 4 * (g + 3) ^ 2 * r ^ 3 := by
  have ht_pos : 0 < t := by rcases Nat.eq_zero_or_pos t with rfl | h; · simp at hphi3; nlinarith; · exact h
  have hid : (((g : ℤ) + 1) * t + 1 - t * q₀) *
        ((t : ℤ) * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) - (t * (q₀ : ℤ) ^ 2 - 1)) +
      (t : ℤ) * (t * (q₀ : ℤ) ^ 2 - 1) =
      ((g : ℤ) + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := by ring
  have hr_dvd_tq2 : (r : ℤ) ∣ (t : ℤ) * (q₀ : ℤ) ^ 2 - 1 := ⟨(r : ℤ) + 1, by
    have h : ((r ^ 2 + r + 1 : ℕ) : ℤ) = ((t * q₀ ^ 2 : ℕ) : ℤ) := by exact_mod_cast hphi3
    push_cast at h; linarith⟩
  have hr_dvd_q : (r : ℤ) ∣ (q₀ : ℤ) ^ 2 + q₀ + 1 + g := by exact_mod_cast hdvd
  have hr_dvd_poly : r ∣ (g + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := by
    have hz : (r : ℤ) ∣ ((g : ℤ) + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := by
      rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hr_dvd_q _) hr_dvd_tq2) _)
        (dvd_mul_of_dvd_right hr_dvd_tq2 _)
    exact_mod_cast hz
  have hr_le : r ≤ (g + 3) ^ 2 * t ^ 2 := by
    have h1 : r ≤ (g + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := Nat.le_of_dvd (by positivity) hr_dvd_poly
    have ht1 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
    have h1t : 1 ≤ t ^ 2 := pow_pos ht_pos 2
    have h2 : (2 * g + 1) * t + 1 ≤ (4 * g + 8) * t ^ 2 := by nlinarith
    nlinarith
  have htq2_lt : t * q₀ ^ 2 < 2 * r ^ 2 := by nlinarith
  have hmul : r * q₀ ^ 4 < r * (4 * (g + 3) ^ 2 * r ^ 3) := by
    calc
      r * q₀ ^ 4 ≤ ((g + 3) ^ 2 * t ^ 2) * q₀ ^ 4 := Nat.mul_le_mul_right _ hr_le
      _ = (g + 3) ^ 2 * (t * q₀ ^ 2) ^ 2 := by ring
      _ < (g + 3) ^ 2 * (2 * r ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left htq2_lt (by decide)) (by positivity)
      _ = r * (4 * (g + 3) ^ 2 * r ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Helper d'extraction pour `T17-A2` (`rad < 2^69 * G₁^33 * M^40`). -/
private theorem rad_lt_G_bound_c {q₀ R' D e2 eG : ℕ} {G₁ M : ℝ}
    (hD : 1 ≤ D) (hG1 : 1 ≤ G₁) (hM1 : 1 ≤ M)
    (he2 : e2 ≤ 69 * D) (heG : eG ≤ 33 * D) (h120 : 120 ≤ 40 * D)
    (hpow : ((q₀ : ℝ) * (R' : ℝ)) ^ D < (2 : ℝ) ^ e2 * G₁ ^ eG * M ^ 120) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * G₁ ^ 33 * M ^ 40 := by
  have h2le : (2 : ℝ) ^ e2 ≤ ((2 : ℝ) ^ 69) ^ D := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) he2
  have hGle : G₁ ^ eG ≤ (G₁ ^ 33) ^ D := by rw [← pow_mul]; exact pow_le_pow_right₀ hG1 heG
  have hMle : M ^ 120 ≤ (M ^ 40) ^ D := by rw [← pow_mul]; exact pow_le_pow_right₀ hM1 h120
  have hltD : ((q₀ : ℝ) * (R' : ℝ)) ^ D < ((2 : ℝ) ^ 69 * G₁ ^ 33 * M ^ 40) ^ D := by
    calc
      ((q₀ : ℝ) * (R' : ℝ)) ^ D < (2 : ℝ) ^ e2 * G₁ ^ eG * M ^ 120 := hpow
      _ ≤ ((2 : ℝ) ^ 69) ^ D * (G₁ ^ 33) ^ D * (M ^ 40) ^ D :=
          mul_le_mul (mul_le_mul h2le hGle (by positivity) (by positivity)) hMle (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ 69 * G₁ ^ 33 * M ^ 40) ^ D := by rw [mul_pow, mul_pow]
  exact lt_of_pow_lt_pow_left₀ D (by positivity) hltD

/-- 15. **Percée `T17-A2` — Fermeture 100 % de `e₀ = 1 ∧ g ≤ G₀` (Cas B `B0..B4c`, incluant `g = 3`, TOUT `k ≥ 1`, `N = 60`)** :
Combiné avec `T17-D` (Cas A), couvre 100 % de `g ≤ G₀` pour tout `k ≥ 1, G₀ ≥ 1` ! -/
theorem lock_c_any_k_e0_one_bounded_cofactor_casB_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k G₀ : ℕ) :
    ∃ (Poly_B : MvPolynomial (Fin k) ℚ) (Poly_A : MvPolynomial (Fin (k + 1)) ℚ) (M : ℝ) (B_fin : ℕ),
      Poly_B ≠ 0 ∧ Poly_A ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        eulerGeneratorCofactor P (q i₀) ≤ G₀ →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly_B ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A ≠ 0) →
        (radical P.index : ℝ) < (2 : ℝ) ^ 69 * (max G₀ 1 : ℝ) ^ 33 * M ^ 40 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly_B, C_B, hPB_ne, hCB_pos, hmasterB⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 60 (by decide)
  obtain ⟨Poly_A, C_A, hPA_ne, hCA_pos, hmasterA⟩ := lock_c_mixed_eq2_extra_jrb_pow2N_master hJ k 60 (by decide)
  set M : ℝ := max (max C_B C_A) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCBM : C_B ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCAM : C_A ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  set G₁ : ℕ := max G₀ 1
  have hG1_ge1 : 1 ≤ G₁ := le_max_right _ _
  have hG1_r : (1 : ℝ) ≤ (G₁ : ℝ) := Nat.one_le_cast.mpr hG1_ge1
  have hG1_eq : (max G₀ 1 : ℝ) = (G₁ : ℝ) := by dsimp only [G₁]; push_cast; rfl
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_c K hABC (Nat.ceil ((2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40))
  refine ⟨Poly_B, Poly_A, M, B_fin, hPB_ne, hPA_ne, hM1,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hg_le hno_ex hneB hneA ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ := q i₀
  set g := eulerGeneratorCofactor P q₀
  set R' := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
  have hg_le_G1 : g ≤ G₁ := le_trans hg_le (le_max_left _ _)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1; rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
  have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm] using h
  have h2gsv2 : 2 * g * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 1 + g := by
    have : g * (P.p + 1) = g * P.p + g := by ring
    rw [hp1, hpg] at this; linarith
  have hq₀_ge3 : 3 ≤ q₀ := by
    have hm_n : P.m ∣ n := by conv_rhs => rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    have := odd_of_dvd_odd_c hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_m i₀)) hm_n)
    have := hq₀_p.two_le; have := Nat.odd_iff.mp this; omega
  have h3g_lt : 3 * g < q₀ ^ 2 := by have h := hstruct.2.2.2.2.2.2.2.1; rw [he0, mul_one] at h; exact h
  have hq_ns : ¬ (q₀ ∣ P.s) := by
    intro hds
    have h2q := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hds)
    have hge_g : 2 * q₀ ≤ g + 1 := Nat.le_of_dvd (by omega) h2q
    have hp_ge : 2 * q₀ ≤ P.p + 1 := by rw [hp1]; have := Nat.le_of_dvd P.hs_pos hds; have := pow_pos P.hv_pos 2; nlinarith
    have hgp_ge : (2 * q₀ - 1) * (2 * q₀ - 1) ≤ g * P.p := Nat.mul_le_mul (by omega) (by omega)
    have hsq : q₀ ^ 2 + q₀ + 1 < (2 * q₀ - 1) * (2 * q₀ - 1) := by zify [show 1 ≤ 2 * q₀ by omega]; nlinarith
    omega
  have hq_nv : ¬ (q₀ ∣ P.v) := by
    intro hdv
    have hq2_v2 : q₀ ^ 2 ≤ P.v ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd P.hv_pos hdv) 2
    have hp1_ge : 2 * q₀ ^ 2 ≤ P.p + 1 := by rw [hp1]; have := P.hs_pos; nlinarith
    have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by nlinarith
    nlinarith
  have hvd2 : P.index.factorization q₀ = 2 := by
    have hvs0 : P.s.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq_ns
    have hvv0 : P.v.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq_nv
    have hvm : P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ = 1 := by
      have h := he0; dsimp only [OddPerfectParams.m] at h
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at h; exact h
    dsimp only [OddPerfectParams.index]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]; omega
  -- `hd_prod` & ensemble `J`
  have hd_prod : P.index = g * ∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t)) := by
    have hm2 : P.m ^ 2 = ∏ t ∈ P.m.primeFactors, t ^ (2 * P.m.factorization t) := by
      have hm_eq : ∏ t ∈ P.m.primeFactors, t ^ P.m.factorization t = P.m := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (m_pos_c P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [← pow_mul, mul_comm]
    have hσ_m2 : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
      rw [hm2]; exact sigma_prod_prime_pows_c _ _ (fun t ht ↦ Nat.prime_of_mem_primeFactors ht)
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hσ0_eq : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = g * P.p := by
      have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
      rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀), hσ0_eq]; ring)
  let J : Finset (Fin k) := (Finset.univ.erase i₀).filter (fun j ↦ q₀ ∣ σ 1 ((q j) ^ (2 * e j)))
  have hvd_sum : 2 = ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
    have hcop_g_q0 : Nat.Coprime g q₀ := hstruct.2.2.2.1
    have hvg0 : g.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd (hq₀_p.coprime_iff_not_dvd.mp hcop_g_q0.symm)
    have hne_prod : (∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t ht ↦
        (sigma_pp_pos_c (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne'
    have h1 : P.index.factorization q₀ =
        ∑ t ∈ P.m.primeFactors.erase q₀, (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ := by
      rw [hd_prod, Nat.factorization_mul hg_pos.ne' hne_prod, add_apply, hvg0, zero_add,
        factorization_prod_apply_c _ _ (fun t ht ↦
          (sigma_pp_pos_c (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne') q₀]
    have hsub : P.index.primeFactors.erase q₀ ⊆ P.m.primeFactors.erase q₀ := fun t ht ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, (prime_mem_m_of_mem_index_c P (Finset.mem_of_mem_erase ht)).1⟩
    have h2 : ∑ t ∈ P.m.primeFactors.erase q₀, (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ =
        ∑ t ∈ P.index.primeFactors.erase q₀, (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ := by
      symm; refine Finset.sum_subset hsub fun t ht ht_nd ↦ Nat.factorization_eq_zero_of_not_dvd
        (hno_ex t (Finset.mem_of_mem_erase ht) fun hd ↦ ht_nd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, hd⟩))
    have himg_er : Finset.image q (Finset.univ.erase i₀) = P.index.primeFactors.erase q₀ := by
      rw [← hq_img]; ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨j, hj, rfl⟩ ↦ ⟨fun h ↦ hj (hq_inj h), ⟨j, rfl⟩⟩,
        fun ⟨hne_x, j, rfl⟩ ↦ ⟨j, fun h ↦ hne_x (by rw [h]), rfl⟩⟩
    have h3 : ∑ t ∈ P.index.primeFactors.erase q₀, (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ =
        ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      rw [← himg_er, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    have h4 : ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ =
        ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_nJ ↦
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hj_nJ (Finset.mem_filter.mpr ⟨hj, hd⟩)
    rw [← hvd2, h1, h2, h3, h4]
  have hJ_card_le2 : J.card ≤ 2 := by
    have hle : J.card ≤ ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      calc J.card = ∑ _j ∈ J, 1 := by simp
        _ ≤ ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := Finset.sum_le_sum fun j hj ↦
            (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_c (hq_p j) _).ne').mp (Finset.mem_filter.mp hj).2
    omega
  have hJ_nonempty : J.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hvd_sum; omega
  -- Équation maître `★_B(60)` : `P_rest^118 < M^120 * G₁^60 * R'^240 * q₀^126`
  have hStarB : P_rest ^ 118 < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
    have hraw := hmasterB n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hneB
    dsimp only at hraw
    have he0' : P.m.factorization (q i₀) = 1 := he0; rw [he0'] at hraw
    have hC120 : C_B ^ 120 ≤ M ^ 120 := pow_le_pow_left₀ hCB_pos.le hCBM 120
    have hg60 : (g : ℝ) ^ 60 ≤ (G₁ : ℝ) ^ 60 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hg_le_G1) 60
    have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 354 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 354
    have hR : C_B ^ (2 * 60) * (g : ℝ) ^ 60 * (R' : ℝ) ^ (4 * 60) * (q₀ : ℝ) ^ (60 * (2 * 1 + 6)) ≤
        (q₀ : ℝ) ^ 354 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := by
      have hq : (q₀ : ℝ) ^ 354 * (q₀ : ℝ) ^ 126 = (q₀ : ℝ) ^ 480 := by rw [← pow_add]
      have hrew : (q₀ : ℝ) ^ 354 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
          M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 480 := by
        rw [← hq]; simp only [mul_assoc, mul_left_comm, mul_comm]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hC120 hg60 (by positivity) (by positivity)) (by positivity)) (by positivity)
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hraw hR) hpos.le
  -- Helpers d'extraction
  have hCancel : ∀ (D e2 eG : ℕ),
      (q₀ : ℝ) ^ (126 + D) * (R' : ℝ) ^ (240 + D) <
        (2 : ℝ) ^ e2 * (G₁ : ℝ) ^ eG * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 →
      ((q₀ : ℝ) * (R' : ℝ)) ^ D < (2 : ℝ) ^ e2 * (G₁ : ℝ) ^ eG * M ^ 120 := fun D e2 eG hlt ↦ by
    have hpos : (0 : ℝ) < (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 240) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 126)
    have hL : ((q₀ : ℝ) * (R' : ℝ)) ^ D * ((R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
        (q₀ : ℝ) ^ (126 + D) * (R' : ℝ) ^ (240 + D) := by
      rw [mul_pow, pow_add, pow_add]; simp only [mul_assoc, mul_left_comm, mul_comm]
    have hR : ((2 : ℝ) ^ e2 * (G₁ : ℝ) ^ eG * M ^ 120) * ((R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
        (2 : ℝ) ^ e2 * (G₁ : ℝ) ^ eG * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by simp only [mul_assoc]
    exact lt_of_mul_lt_mul_right (by rwa [hL, hR]) hpos.le
  have hR_split1 : ∀ (j : Fin k) (a D : ℕ), j ≠ i₀ → D ≤ 114 → a + 240 + D ≤ 118 * (2 * e j + 1) →
      (q j : ℝ) ^ a * (R' : ℝ) ^ (240 + D) ≤ P_rest ^ 118 := fun j a D hj hD ha ↦ by
    have hjm : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ (q x : ℝ) ^ (240 + D)) hjm,
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) hjm, ← mul_assoc]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by omega)
    · refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
      rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
  have hR_split2 : ∀ (j l : Fin k) (aj al D : ℕ), j ≠ i₀ → l ≠ i₀ → j ≠ l → D ≤ 114 →
      aj + 240 + D ≤ 118 * (2 * e j + 1) → al + 240 + D ≤ 118 * (2 * e l + 1) →
      (q j : ℝ) ^ aj * (q l : ℝ) ^ al * (R' : ℝ) ^ (240 + D) ≤ P_rest ^ 118 :=
    fun j l aj al D hj hl hjl hD haj hal ↦ by
      have hjm : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hlm : l ∈ (Finset.univ.erase i₀).erase j :=
        Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩⟩
      dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ (q x : ℝ) ^ (240 + D)) hjm,
        ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j) (fun x ↦ (q x : ℝ) ^ (240 + D)) hlm,
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) hjm,
        ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j) (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) hlm]
      have hj_le : (q j : ℝ) ^ aj * (q j : ℝ) ^ (240 + D) ≤ ((q j : ℝ) ^ (2 * e j + 1)) ^ 118 := by
        rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by omega)
      have hl_le : (q l : ℝ) ^ al * (q l : ℝ) ^ (240 + D) ≤ ((q l : ℝ) ^ (2 * e l + 1)) ^ 118 := by
        rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p l).one_le) (by omega)
      have hrest : ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, (q x : ℝ) ^ (240 + D) ≤
          ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118 := by
        refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
        rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
      calc
        (q j : ℝ) ^ aj * (q l : ℝ) ^ al *
            ((q j : ℝ) ^ (240 + D) * ((q l : ℝ) ^ (240 + D) *
              ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, (q x : ℝ) ^ (240 + D)))
            = ((q j : ℝ) ^ aj * (q j : ℝ) ^ (240 + D)) *
                (((q l : ℝ) ^ al * (q l : ℝ) ^ (240 + D)) *
                  ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, (q x : ℝ) ^ (240 + D)) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
        _ ≤ ((q j : ℝ) ^ (2 * e j + 1)) ^ 118 *
              (((q l : ℝ) ^ (2 * e l + 1)) ^ 118 *
                ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) :=
            mul_le_mul hj_le (mul_le_mul hl_le hrest (by positivity) (by positivity)) (by positivity) (by positivity)
  have hq0_sq_prod : q₀ ^ 2 < 4 * ∏ j ∈ J, (q j) ^ (2 * e j) := by
    have hdvd_prod : q₀ ^ 2 ∣ ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) := by
      have hne : (∏ j ∈ J, σ 1 ((q j) ^ (2 * e j))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ (sigma_pp_pos_c (hq_p j) _).ne'
      refine (hq₀_p.pow_dvd_iff_le_factorization hne).mpr ?_
      rw [factorization_prod_apply_c _ _ (fun j _ ↦ (sigma_pp_pos_c (hq_p j) _).ne')]; exact hvd_sum.le
    have hle_prod := Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ sigma_pp_pos_c (hq_p j) _) hdvd_prod
    have hσ_lt : ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) < ∏ j ∈ J, (2 * (q j) ^ (2 * e j)) :=
      Finset.prod_lt_prod_of_nonempty (fun j _ ↦ dvd_sigma_lt_two_mul_pow_c (hq_p j) dvd_rfl) hJ_nonempty
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hσ_lt
    exact lt_of_le_of_lt hle_prod (lt_of_lt_of_le hσ_lt
      (Nat.mul_le_mul_right _ (le_trans (Nat.pow_le_pow_right (by decide) hJ_card_le2) (by decide))))
  -- Borne principale par disjonction `B0, B1, B2, B3a, B3b, B4a, B4b, B4c` !
  have hrad_lt : (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
    by_cases hB0 : ∃ j ∈ J, e j = 1 ∧ q j ∣ g
    · -- **B0** : `q₀ < 2 * G₁^2 ⇒ R' < 2^2 * G₁^3 * M^2 ⇒ q₀ * R' < 2^3 * G₁^5 * M^2`
      obtain ⟨j, hjJ, hej1, hqjg⟩ := hB0
      have hq0_lt_G : q₀ < 2 * G₁ ^ 2 := by
        have h1 : q₀ < 2 * (q j) ^ 2 := dvd_sigma_lt_two_mul_pow_c (hq_p j) (by simpa only [hej1] using (Finset.mem_filter.mp hjJ).2)
        have h2 : q j ≤ G₁ := le_trans (Nat.le_of_dvd hg_pos hqjg) hg_le_G1
        calc q₀ < 2 * (q j) ^ 2 := h1
          _ ≤ 2 * G₁ ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 2)
      have hR_le : (R' : ℝ) ^ 354 ≤ P_rest ^ 118 := by
        dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
        refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
        rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
      have hR114 : (R' : ℝ) ^ 114 < (2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 312 * M ^ 120 := by
        have h1 : (R' : ℝ) ^ 114 * (R' : ℝ) ^ 240 < (M ^ 120 * (G₁ : ℝ) ^ 60 * (q₀ : ℝ) ^ 126) * (R' : ℝ) ^ 240 := by
          rw [← pow_add]
          have ht := lt_of_le_of_lt hR_le hStarB
          simpa only [mul_assoc, mul_left_comm, mul_comm] using ht
        have h2 := lt_of_mul_lt_mul_right h1 (pow_pos (Nat.cast_pos.mpr hR'_pos) 240).le
        have hq126 : (q₀ : ℝ) ^ 126 < (2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 252 := by
          have hc : (q₀ : ℝ) < 2 * (G₁ : ℝ) ^ 2 := by exact_mod_cast hq0_lt_G
          have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 126 ≠ 0)
          simpa only [mul_pow, ← pow_mul] using hp
        have h3 := lt_trans h2 (mul_lt_mul_of_pos_left hq126 (by positivity))
        have hG : (G₁ : ℝ) ^ 60 * (G₁ : ℝ) ^ 252 = (G₁ : ℝ) ^ 312 := by rw [← pow_add]
        have hrew : M ^ 120 * (G₁ : ℝ) ^ 60 * ((2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 252) =
            (2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 312 * M ^ 120 := by rw [← hG]; simp only [mul_assoc, mul_left_comm, mul_comm]
        rwa [hrew] at h3
      have hR_lt : (R' : ℝ) < (2 : ℝ) ^ 2 * (G₁ : ℝ) ^ 3 * M ^ 2 := by
        have h114 : (R' : ℝ) ^ 114 < ((2 : ℝ) ^ 2 * (G₁ : ℝ) ^ 3 * M ^ 2) ^ 114 := by
          have h2le : (2 : ℝ) ^ 126 ≤ ((2 : ℝ) ^ 2) ^ 114 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
          have hGle : (G₁ : ℝ) ^ 312 ≤ ((G₁ : ℝ) ^ 3) ^ 114 := by rw [← pow_mul]; exact pow_le_pow_right₀ hG1_r (by decide)
          have hMle : M ^ 120 ≤ (M ^ 2) ^ 114 := by rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
          calc (R' : ℝ) ^ 114 < (2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 312 * M ^ 120 := hR114
            _ ≤ ((2 : ℝ) ^ 2) ^ 114 * ((G₁ : ℝ) ^ 3) ^ 114 * (M ^ 2) ^ 114 :=
                mul_le_mul (mul_le_mul h2le hGle (by positivity) (by positivity)) hMle (by positivity) (by positivity)
            _ = ((2 : ℝ) ^ 2 * (G₁ : ℝ) ^ 3 * M ^ 2) ^ 114 := by rw [mul_pow, mul_pow]
        exact lt_of_pow_lt_pow_left₀ 114 (by positivity) h114
      have hq0_r : (q₀ : ℝ) < 2 * (G₁ : ℝ) ^ 2 := by exact_mod_cast hq0_lt_G
      have hprod := mul_lt_mul'' hq0_r hR_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h2le : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 69 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hGle : (G₁ : ℝ) ^ 5 ≤ (G₁ : ℝ) ^ 33 := pow_le_pow_right₀ hG1_r (by decide)
      have hMle : M ^ 2 ≤ M ^ 40 := pow_le_pow_right₀ hM1 (by decide)
      have hrew : 2 * (G₁ : ℝ) ^ 2 * ((2 : ℝ) ^ 2 * (G₁ : ℝ) ^ 3 * M ^ 2) = (2 : ℝ) ^ 3 * (G₁ : ℝ) ^ 5 * M ^ 2 := by ring
      rw [hrew] at hprod
      exact lt_of_lt_of_le hprod (mul_le_mul (mul_le_mul h2le hGle (by positivity) (by positivity)) hMle (by positivity) (by positivity))
    · push_neg at hB0
      by_cases hB1 : ∀ j ∈ J, 2 ≤ e j
      · -- **B1** : `D = 10, e2 = 136, eG = 60`
        have hq0_136 : (q₀ : ℝ) ^ 136 < (2 : ℝ) ^ 136 * ∏ j ∈ J, (q j : ℝ) ^ (136 * e j) := by
          have hc : (q₀ : ℝ) ^ 2 < (2 : ℝ) ^ 2 * ∏ j ∈ J, (q j : ℝ) ^ (2 * e j) := by
            have h : ((q₀ ^ 2 : ℕ) : ℝ) < ((4 * ∏ j ∈ J, (q j) ^ (2 * e j) : ℕ) : ℝ) := by exact_mod_cast hq0_sq_prod
            push_cast at h; rwa [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num] at h
          have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 68 ≠ 0)
          rw [← pow_mul, mul_pow, ← pow_mul, ← Finset.prod_pow] at hp
          have hpeq : (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j)) ^ 68) = ∏ j ∈ J, (q j : ℝ) ^ (136 * e j) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]; congr 1; ring
          rwa [hpeq] at hp
        have hP_low : (∏ j ∈ J, (q j : ℝ) ^ (136 * e j)) * (R' : ℝ) ^ 250 ≤ P_rest ^ 118 := by
          have hJ_sub : J ⊆ Finset.univ.erase i₀ := Finset.filter_subset _ _
          have hR_s : (R' : ℝ) ^ 250 = (∏ j ∈ J, (q j : ℝ) ^ 250) * (∏ j ∈ (Finset.univ.erase i₀) \ J, (q j : ℝ) ^ 250) := by
            dsimp only [R']; push_cast; rw [← Finset.prod_pow]; exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
          have hP_s : P_rest ^ 118 = (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118) *
              (∏ j ∈ (Finset.univ.erase i₀) \ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118) := by
            dsimp only [P_rest]; rw [← Finset.prod_pow]; exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
          rw [hR_s, hP_s, ← mul_assoc, ← Finset.prod_mul_distrib]
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
            rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := hB1 j hj; omega)
          · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
            rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
        refine rad_lt_G_bound_c (D := 10) (e2 := 136) (eG := 60) (by decide) hG1_r hM1 (by decide) (by decide) (by decide) ?_
        refine hCancel 10 136 60 ?_
        have h1 := lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_136 (pow_pos (Nat.cast_pos.mpr hR'_pos) 250))
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity))
        have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 136)
        have hrew : (2 : ℝ) ^ 136 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
            (2 : ℝ) ^ 136 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
        exact hrew ▸ lt_trans h1 h2
      · push_neg at hB1
        obtain ⟨j₁, hj₁J, he1_lt2⟩ := hB1
        have he1_eq1 : e j₁ = 1 := by have := he_pos j₁; omega
        have hj₁_ne : j₁ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₁J).1).1
        have hq1_dvd : q₀ ∣ σ 1 ((q j₁) ^ 2) := by simpa only [he1_eq1] using (Finset.mem_filter.mp hj₁J).2
        have hq1_ng : ¬ (q j₁ ∣ g) := hB0 j₁ hj₁J he1_eq1
        by_cases hB2 : ∃ j₂ ∈ J, 2 ≤ e j₂
        · -- **B2** : `J = {j₁, j₂}`, `e₁ = 1, 2 ≤ e₂`, `D = 4, e2 = 130, eG = 60`
          obtain ⟨j₂, hj₂J, he2_ge2⟩ := hB2
          have hj₂_ne : j₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂J).1).1
          have hj12 : j₁ ≠ j₂ := fun h ↦ by subst h; omega
          have hq0_1 : (q₀ : ℝ) ^ 55 < (2 : ℝ) ^ 55 * (q j₁ : ℝ) ^ 110 := by
            have hc : (q₀ : ℝ) < 2 * (q j₁ : ℝ) ^ 2 := by exact_mod_cast dvd_sigma_lt_two_mul_pow_c (hq_p j₁) (by simpa only [mul_one] using hq1_dvd)
            have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 55 ≠ 0)
            simpa only [mul_pow, ← pow_mul] using hp
          have hq0_2 : (q₀ : ℝ) ^ 75 < (2 : ℝ) ^ 75 * (q j₂ : ℝ) ^ (150 * e j₂) := by
            have hc : (q₀ : ℝ) < 2 * (q j₂ : ℝ) ^ (2 * e j₂) := by
              exact_mod_cast dvd_sigma_lt_two_mul_pow_c (hq_p j₂) (Finset.mem_filter.mp hj₂J).2
            have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 75 ≠ 0)
            simpa only [mul_pow, ← pow_mul, show 2 * e j₂ * 75 = 150 * e j₂ by ring] using hp
          refine rad_lt_G_bound_c (D := 4) (e2 := 130) (eG := 60) (by decide) hG1_r hM1 (by decide) (by decide) (by decide) ?_
          refine hCancel 4 130 60 ?_
          have hq_prod : (q₀ : ℝ) ^ 130 < (2 : ℝ) ^ 130 * ((q j₁ : ℝ) ^ 110 * (q j₂ : ℝ) ^ (150 * e j₂)) := by
            have hp := mul_lt_mul'' hq0_1 hq0_2 (by positivity) (by positivity)
            have hq : (q₀ : ℝ) ^ 55 * (q₀ : ℝ) ^ 75 = (q₀ : ℝ) ^ 130 := by rw [← pow_add]
            have h2p : (2 : ℝ) ^ 55 * (2 : ℝ) ^ 75 = (2 : ℝ) ^ 130 := by rw [← pow_add]
            rw [hq] at hp; rw [← h2p]; simpa only [mul_assoc, mul_left_comm, mul_comm] using hp
          have hP := hR_split2 j₁ j₂ 110 (150 * e j₂) 4 hj₁_ne hj₂_ne hj12 (by decide)
            (by rw [he1_eq1]; omega) (by omega)
          have h1 := lt_of_lt_of_le (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 244))
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP (by positivity))
          have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 130)
          have hrew : (2 : ℝ) ^ 130 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
              (2 : ℝ) ^ 130 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
          exact hrew ▸ lt_trans h1 h2
        · -- Maintenant `∀ j ∈ J, e j = 1 ∧ q j ∤ g` !
          push_neg at hB2
          have hJ_all1 : ∀ j ∈ J, e j = 1 := fun j hj ↦ by have := he_pos j; have := hB2 j hj; omega
          by_cases hB3 : ∃ j ∈ J, q j ∣ P.s
          · obtain ⟨j, hjJ, hqjs⟩ := hB3
            have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hjJ).1).1
            have hej1 : e j = 1 := hJ_all1 j hjJ
            have hqj_sum : q j ∣ q₀ ^ 2 + q₀ + 1 + g := by rw [← h2gsv2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqjs _) _
            have hphi3_j : σ 1 ((q j) ^ 2) = (q j) ^ 2 + q j + 1 := by
              rw [sigma_one_prime_pow (hq_p j)]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
            by_cases hJ1 : J.card = 1
            · -- **B3a (`|J| = 1, a₁ = 2, q_j ∣ P.s`)** : `D = 6, e2 = 216, eG = 132`
              have hJ_eq : J = {j} := Finset.card_eq_one.mp hJ1 |> fun ⟨x, hx⟩ ↦ by
                have : j = x := Finset.mem_singleton.mp (hx ▸ hjJ); subst this; exact hx
              have ha2 : 2 = (σ 1 ((q j) ^ 2)).factorization q₀ := by
                rw [hJ_eq, Finset.sum_singleton, hej1] at hvd_sum; exact hvd_sum
              have hq02_dvd : q₀ ^ 2 ∣ (q j) ^ 2 + q j + 1 := by
                rw [← hphi3_j]; exact (hq₀_p.pow_dvd_iff_le_factorization (sigma_pp_pos_c (hq_p j) 2).ne').mpr ha2.le
              obtain ⟨tj, htj⟩ := hq02_dvd
              have hq04_lt : q₀ ^ 4 < 64 * G₁ ^ 2 * (q j) ^ 3 := by
                have h1 := mod_a2_c (hq_p j).two_le hg_pos hqj_sum (by linarith)
                have h2 : g + 3 ≤ 4 * G₁ := by omega
                calc q₀ ^ 4 < 4 * (g + 3) ^ 2 * (q j) ^ 3 := h1
                  _ ≤ 4 * (4 * G₁) ^ 2 * (q j) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2 2))
                  _ = 64 * G₁ ^ 2 * (q j) ^ 3 := by ring
              have hq0_144 : (q₀ : ℝ) ^ 144 < (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72 * (q j : ℝ) ^ 108 := by
                have hc : (q₀ : ℝ) ^ 4 < (2 : ℝ) ^ 6 * (G₁ : ℝ) ^ 2 * (q j : ℝ) ^ 3 := by
                  have h : ((q₀ ^ 4 : ℕ) : ℝ) < ((64 * G₁ ^ 2 * (q j) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hq04_lt
                  push_cast at h; rwa [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num] at h
                have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 36 ≠ 0)
                simpa only [mul_pow, ← pow_mul] using hp
              refine rad_lt_G_bound_c (D := 6) (e2 := 216) (eG := 132) (by decide) hG1_r hM1 (by decide) (by decide) (by decide) ?_
              refine hCancel 6 216 132 ?_
              have hq_le : (q₀ : ℝ) ^ 132 ≤ (q₀ : ℝ) ^ 144 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
              have hP := hR_split1 j 108 6 hj_ne (by decide) (by rw [hej1]; omega)
              have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
                (lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_144 (pow_pos (Nat.cast_pos.mpr hR'_pos) 246))
                  (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP (by positivity)))
              have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72)
              have hrew : (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
                  (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 132 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
                have hG : (G₁ : ℝ) ^ 72 * (G₁ : ℝ) ^ 60 = (G₁ : ℝ) ^ 132 := by rw [← pow_add]
                rw [← hG]; simp only [mul_assoc, mul_left_comm, mul_comm]
              exact hrew ▸ lt_trans h1 h2
            · -- **B3b (`|J| = 2, a₁ = a₂ = 1, q_j ∣ P.s`)** : `D = 3, e2 = 203, eG = 97`
              have hJ2 : 1 < J.card := by have := hJ_nonempty.card_pos; omega
              obtain ⟨x, hxJ, y, hyJ, hxy⟩ := Finset.one_lt_card.mp hJ2
              obtain ⟨j₂, hj₂J, hjj2⟩ : ∃ j₂ ∈ J, j ≠ j₂ := by
                by_cases hjx : j = x
                · exact ⟨y, hyJ, hjx ▸ hxy⟩
                · exact ⟨x, hxJ, hjx⟩
              have hj₂_ne : j₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂J).1).1
              have hej2 : e j₂ = 1 := hJ_all1 j₂ hj₂J
              have hq0_dvd_phi3 : q₀ ∣ (q j) ^ 2 + q j + 1 := by
                have h := (Finset.mem_filter.mp hjJ).2; rw [hej1, mul_one, hphi3_j] at h; exact h
              obtain ⟨tj, htj⟩ := hq0_dvd_phi3
              have hq02_lt : q₀ ^ 2 < 16 * G₁ * (q j) ^ 3 := by
                have h1 := mod_a1_c (hq_p j).two_le hg_pos hqj_sum (by linarith)
                have h2 : g + 3 ≤ 4 * G₁ := by omega
                calc q₀ ^ 2 < 4 * (g + 3) * (q j) ^ 3 := h1
                  _ ≤ 4 * (4 * G₁) * (q j) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2)
                  _ = 16 * G₁ * (q j) ^ 3 := by ring
              have hq0_74 : (q₀ : ℝ) ^ 74 < (2 : ℝ) ^ 148 * (G₁ : ℝ) ^ 37 * (q j : ℝ) ^ 111 := by
                have hc : (q₀ : ℝ) ^ 2 < (2 : ℝ) ^ 4 * (G₁ : ℝ) * (q j : ℝ) ^ 3 := by
                  have h : ((q₀ ^ 2 : ℕ) : ℝ) < ((16 * G₁ * (q j) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hq02_lt
                  push_cast at h; rwa [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num] at h
                have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 37 ≠ 0)
                simpa only [mul_pow, ← pow_mul] using hp
              have hq0_55 : (q₀ : ℝ) ^ 55 < (2 : ℝ) ^ 55 * (q j₂ : ℝ) ^ 110 := by
                have hc : (q₀ : ℝ) < 2 * (q j₂ : ℝ) ^ 2 := by
                  exact_mod_cast dvd_sigma_lt_two_mul_pow_c (hq_p j₂) (by simpa only [hej2] using (Finset.mem_filter.mp hj₂J).2)
                have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 55 ≠ 0)
                simpa only [mul_pow, ← pow_mul] using hp
              refine rad_lt_G_bound_c (D := 3) (e2 := 203) (eG := 97) (by decide) hG1_r hM1 (by decide) (by decide) (by decide) ?_
              refine hCancel 3 203 97 ?_
              have hq_prod : (q₀ : ℝ) ^ 129 < (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37 * ((q j : ℝ) ^ 111 * (q j₂ : ℝ) ^ 110) := by
                have hp := mul_lt_mul'' hq0_74 hq0_55 (by positivity) (by positivity)
                have hq : (q₀ : ℝ) ^ 74 * (q₀ : ℝ) ^ 55 = (q₀ : ℝ) ^ 129 := by rw [← pow_add]
                have h2p : (2 : ℝ) ^ 148 * (2 : ℝ) ^ 55 = (2 : ℝ) ^ 203 := by rw [← pow_add]
                rw [hq] at hp; rw [← h2p]; simpa only [mul_assoc, mul_left_comm, mul_comm] using hp
              have hP := hR_split2 j j₂ 111 110 3 hj_ne hj₂_ne hjj2 (by decide) (by rw [hej1]; omega) (by rw [hej2]; omega)
              have h1 := lt_of_lt_of_le (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 243))
                (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP (by positivity))
              have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37)
              have hrew : (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
                  (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 97 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
                have hG : (G₁ : ℝ) ^ 37 * (G₁ : ℝ) ^ 60 = (G₁ : ℝ) ^ 97 := by rw [← pow_add]
                rw [← hG]; simp only [mul_assoc, mul_left_comm, mul_comm]
              exact hrew ▸ lt_trans h1 h2
          · -- **B4 (`∀ j ∈ J, e j = 1 ∧ q j ∤ g ∧ q j ∤ P.s`)** : `∃ t ∈ m.pf \ {q₀}, q j₁ ∣ σ(t^(2 e_t))` !
            have hq1_prod : q j₁ ∣ ∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t)) := by
              have hdvd := Nat.dvd_of_mem_primeFactors (hq_d j₁)
              rw [hd_prod] at hdvd; exact (hq_p j₁).dvd_mul.mp hdvd |>.resolve_left hq1_ng
            obtain ⟨t, ht_er, hq1_dvd_t⟩ := (hq_p j₁).prime.dvd_finset_prod_iff _ |>.mp hq1_prod
            have ht_ne_q0 : t ≠ q₀ := (Finset.mem_erase.mp ht_er).1
            have ht_m : t ∈ P.m.primeFactors := Finset.mem_of_mem_erase ht_er
            have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_m
            have ht_ne_q1 : t ≠ q j₁ := by
              intro heq; subst heq
              have h1 := one_add_pred_mul_sigma_one_prime_pow (hq_p j₁) (2 * P.m.factorization (q j₁))
              have hd1 : q j₁ ∣ (q j₁) ^ (2 * P.m.factorization (q j₁) + 1) := dvd_pow_self _ (by omega)
              exact (hq_p j₁).not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hq1_dvd_t _)).mp (h1.symm ▸ hd1))
            have hq0_110_J : (q₀ : ℝ) ^ 110 < (2 : ℝ) ^ 110 * ∏ j ∈ J, (q j : ℝ) ^ 110 := by
              have hc : (q₀ : ℝ) ^ 2 < (2 : ℝ) ^ 2 * ∏ j ∈ J, (q j : ℝ) ^ 2 := by
                have h : ((q₀ ^ 2 : ℕ) : ℝ) < ((4 * ∏ j ∈ J, (q j) ^ (2 * e j) : ℕ) : ℝ) := by exact_mod_cast hq0_sq_prod
                push_cast at h
                have hpeq : (∏ j ∈ J, (q j : ℝ) ^ (2 * e j)) = ∏ j ∈ J, (q j : ℝ) ^ 2 :=
                  Finset.prod_congr rfl fun j hj ↦ by rw [hJ_all1 j hj]
                rw [hpeq, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num] at h; exact h
              have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 55 ≠ 0)
              rw [← pow_mul, mul_pow, ← pow_mul, ← Finset.prod_pow] at hp
              have hpeq : (∏ j ∈ J, ((q j : ℝ) ^ 2) ^ 55) = ∏ j ∈ J, (q j : ℝ) ^ 110 :=
                Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]
              rwa [hpeq] at hp
            have hq0_lt_8t : q₀ < 8 * t ^ (4 * P.m.factorization t) := by
              have h1 : q₀ < 2 * (q j₁) ^ 2 := dvd_sigma_lt_two_mul_pow_c (hq_p j₁) (by simpa only [mul_one] using hq1_dvd)
              have h2 : q j₁ < 2 * t ^ (2 * P.m.factorization t) := dvd_sigma_lt_two_mul_pow_c ht_p hq1_dvd_t
              calc q₀ < 2 * (q j₁) ^ 2 := h1
                _ < 2 * (2 * t ^ (2 * P.m.factorization t)) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2 (by decide)) (by decide)
                _ = 8 * t ^ (4 * P.m.factorization t) := by rw [mul_pow, ← pow_mul]; ring
            by_cases ht_d : t ∈ P.index.primeFactors
            · rw [← hq_img, Finset.mem_image] at ht_d
              obtain ⟨l, _, rfl⟩ := ht_d
              have hl_ne : l ≠ i₀ := fun h ↦ ht_ne_q0 (congrArg q h)
              have hj1l : j₁ ≠ l := fun h ↦ ht_ne_q1 (congrArg q h).symm
              by_cases hlJ : l ∈ J
              · -- **B4c (`l ∈ J`, donc `J = {j₁, l}`)** : `q₀^5 < 32 * (q₁ * q_l)^4`, `D = 6, e2 = 135, eG = 60`
                have hel1 : e l = 1 := hJ_all1 l hlJ
                have hcop_q0_q1 : Nat.Coprime q₀ (q j₁) := (Nat.coprime_primes hq₀_p (hq_p j₁)).mpr (fun h ↦ hj₁_ne (hq_inj h).symm)
                have hq0q1_dvd : q₀ * q j₁ ∣ σ 1 ((q l) ^ 2) :=
                  hcop_q0_q1.mul_dvd_of_dvd_of_dvd (by simpa only [hel1] using (Finset.mem_filter.mp hlJ).2)
                    (by simpa only [hel1] using hq1_dvd_t)
                have hq0q1_lt : q₀ * q j₁ < 2 * (q l) ^ 2 := dvd_sigma_lt_two_mul_pow_c (hq_p l) (by simpa only [mul_one] using hq0q1_dvd)
                have hq0_lt_1 : q₀ < 2 * (q j₁) ^ 2 := dvd_sigma_lt_two_mul_pow_c (hq_p j₁) (by simpa only [mul_one] using hq1_dvd)
                have hq05_lt : q₀ ^ 5 < 32 * ((q j₁) * (q l)) ^ 4 := by
                  have hmul : q₀ ^ 5 * (q j₁) ^ 2 < (32 * ((q j₁) * (q l)) ^ 4) * (q j₁) ^ 2 := by
                    calc
                      q₀ ^ 5 * (q j₁) ^ 2 = (q₀ * q j₁) ^ 2 * q₀ ^ 3 := by ring
                      _ < (2 * (q l) ^ 2) ^ 2 * (2 * (q j₁) ^ 2) ^ 3 :=
                          Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hq0q1_lt (by decide)) (Nat.pow_lt_pow_left hq0_lt_1 (by decide))
                      _ = (32 * ((q j₁) * (q l)) ^ 4) * (q j₁) ^ 2 := by ring
                  exact Nat.lt_of_mul_lt_mul_right hmul
                have hq0_135 : (q₀ : ℝ) ^ 135 < (2 : ℝ) ^ 135 * ((q j₁ : ℝ) ^ 108 * (q l : ℝ) ^ 108) := by
                  have hc : (q₀ : ℝ) ^ 5 < (2 : ℝ) ^ 5 * ((q j₁ : ℝ) * (q l : ℝ)) ^ 4 := by
                    have h : ((q₀ ^ 5 : ℕ) : ℝ) < ((32 * ((q j₁) * (q l)) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hq05_lt
                    push_cast at h; rwa [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num] at h
                  have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 27 ≠ 0)
                  simpa only [mul_pow, ← pow_mul] using hp
                refine rad_lt_G_bound_c (D := 6) (e2 := 135) (eG := 60) (by decide) hG1_r hM1 (by decide) (by decide) (by decide) ?_
                refine hCancel 6 135 60 ?_
                have hq_le : (q₀ : ℝ) ^ 132 ≤ (q₀ : ℝ) ^ 135 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
                have hP := hR_split2 j₁ l 108 108 6 hj₁_ne hl_ne hj1l (by decide) (by rw [he1_eq1]; omega) (by rw [hel1]; omega)
                have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
                  (lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_135 (pow_pos (Nat.cast_pos.mpr hR'_pos) 246))
                    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP (by positivity)))
                have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 135)
                have hrew : (2 : ℝ) ^ 135 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
                    (2 : ℝ) ^ 135 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
                exact hrew ▸ lt_trans h1 h2
              · -- **B4b (`l ∉ J`, `l ≠ i₀`)** : `D = 4, e2 = 191, eG = 60`
                have hq0_27 : (q₀ : ℝ) ^ 27 < (2 : ℝ) ^ 81 * (q l : ℝ) ^ (108 * e l) := by
                  have hc : (q₀ : ℝ) < (2 : ℝ) ^ 3 * (q l : ℝ) ^ (4 * e l) := by
                    have h : ((q₀ : ℕ) : ℝ) < ((8 * (q l) ^ (4 * e l) : ℕ) : ℝ) := by exact_mod_cast hq0_lt_8t
                    push_cast at h; rwa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
                  have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 27 ≠ 0)
                  simpa only [mul_pow, ← pow_mul, show 4 * e l * 27 = 108 * e l by ring] using hp
                have hP_low : (q l : ℝ) ^ (108 * e l) * (∏ j ∈ J, (q j : ℝ) ^ 110) * (R' : ℝ) ^ 244 ≤ P_rest ^ 118 := by
                  have hJ_sub : J ⊆ (Finset.univ.erase i₀).erase l := fun j hj ↦
                    Finset.mem_erase.mpr ⟨fun h ↦ hlJ (h ▸ hj), (Finset.mem_filter.mp hj).1⟩
                  have hl_mem : l ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hl_ne, Finset.mem_univ l⟩
                  dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
                  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ (q x : ℝ) ^ 244) hl_mem,
                    ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) hl_mem]
                  have hR_s : ∏ x ∈ (Finset.univ.erase i₀).erase l, (q x : ℝ) ^ 244 =
                      (∏ x ∈ J, (q x : ℝ) ^ 244) * ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, (q x : ℝ) ^ 244 :=
                    (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
                  have hP_s : ∏ x ∈ (Finset.univ.erase i₀).erase l, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118 =
                      (∏ x ∈ J, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) *
                        ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118 :=
                    (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
                  rw [hR_s, hP_s]
                  have hl_le : (q l : ℝ) ^ (108 * e l) * (q l : ℝ) ^ 244 ≤ ((q l : ℝ) ^ (2 * e l + 1)) ^ 118 := by
                    rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p l).one_le) (by have := he_pos l; omega)
                  have hJ_le : (∏ j ∈ J, (q j : ℝ) ^ 110) * (∏ j ∈ J, (q j : ℝ) ^ 244) ≤
                      ∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118 := by
                    rw [← Finset.prod_mul_distrib]
                    refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
                    rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
                  have hrest : ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, (q x : ℝ) ^ 244 ≤
                      ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118 := by
                    refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
                    rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
                  calc
                    (q l : ℝ) ^ (108 * e l) * (∏ j ∈ J, (q j : ℝ) ^ 110) *
                        ((q l : ℝ) ^ 244 * ((∏ x ∈ J, (q x : ℝ) ^ 244) * ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, (q x : ℝ) ^ 244))
                        = ((q l : ℝ) ^ (108 * e l) * (q l : ℝ) ^ 244) *
                            (((∏ j ∈ J, (q j : ℝ) ^ 110) * (∏ x ∈ J, (q x : ℝ) ^ 244)) *
                              ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, (q x : ℝ) ^ 244) := by
                          simp only [mul_assoc, mul_left_comm, mul_comm]
                    _ ≤ ((q l : ℝ) ^ (2 * e l + 1)) ^ 118 *
                          ((∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118) *
                            ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) :=
                        mul_le_mul hl_le (mul_le_mul hJ_le hrest (by positivity) (by positivity)) (by positivity) (by positivity)
                refine rad_lt_G_bound_c (D := 4) (e2 := 191) (eG := 60) (by decide) hG1_r hM1 (by decide) (by decide) (by decide) ?_
                refine hCancel 4 191 60 ?_
                have hq_le : (q₀ : ℝ) ^ 130 ≤ (q₀ : ℝ) ^ 137 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
                have hq_prod : (q₀ : ℝ) ^ 137 < (2 : ℝ) ^ 191 * ((q l : ℝ) ^ (108 * e l) * ∏ j ∈ J, (q j : ℝ) ^ 110) := by
                  have hp := mul_lt_mul'' hq0_27 hq0_110_J (by positivity) (by positivity)
                  have hq : (q₀ : ℝ) ^ 27 * (q₀ : ℝ) ^ 110 = (q₀ : ℝ) ^ 137 := by rw [← pow_add]
                  have h2p : (2 : ℝ) ^ 81 * (2 : ℝ) ^ 110 = (2 : ℝ) ^ 191 := by rw [← pow_add]
                  rw [hq] at hp; rw [← h2p]; simpa only [mul_assoc, mul_left_comm, mul_comm] using hp
                have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
                  (lt_of_lt_of_le (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 244))
                    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity)))
                have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 191)
                have hrew : (2 : ℝ) ^ 191 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
                    (2 : ℝ) ^ 191 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
                exact hrew ▸ lt_trans h1 h2
            · -- **B4a (`t ∉ d.pf`, extra prime `r₁ = t` dans `★_3F(60)`)** : `D = 4, e2 = 275, eG = 60`
              set et := P.m.factorization t
              have het_ge1 : 1 ≤ et := (ht_p.dvd_iff_one_le_factorization (m_pos_c P).ne').mp (Nat.dvd_of_mem_primeFactors ht_m)
              have hStarA60 : P_rest ^ 118 * (t : ℝ) ^ (356 * et - 122) < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
                have hraw := hmasterA n hodd hperf P q i₀ t hα1 hq_inj hq_img hp_dvd ht_m ht_d (hneA t ht_m ht_d)
                dsimp only at hraw
                have he0' : P.m.factorization (q i₀) = 1 := he0; rw [he0'] at hraw
                have hC120 : C_A ^ 120 ≤ M ^ 120 := pow_le_pow_left₀ hCA_pos.le hCAM 120
                have hg60 : (g : ℝ) ^ 60 ≤ (G₁ : ℝ) ^ 60 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hg_le_G1) 60
                have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240 :=
                  mul_pos (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 354) (pow_pos (Nat.cast_pos.mpr ht_p.pos) 240)
                have hL : (q₀ : ℝ) ^ ((2 * 60 - 2) * (2 * 1 + 1)) * P_rest ^ (2 * 60 - 2) *
                      (t : ℝ) ^ ((2 * 60 - 2) * (2 * et + 1) + 2 * 60 * et) =
                    ((q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240) * (P_rest ^ 118 * (t : ℝ) ^ (356 * et - 122)) := by
                  have hte : (t : ℝ) ^ 240 * (t : ℝ) ^ (356 * et - 122) =
                      (t : ℝ) ^ ((2 * 60 - 2) * (2 * et + 1) + 2 * 60 * et) := by rw [← pow_add]; congr 1; omega
                  rw [← hte]; simp only [mul_assoc, mul_left_comm, mul_comm]
                have hR : C_A ^ (2 * 60) * (g : ℝ) ^ 60 * (R' : ℝ) ^ (4 * 60) * (q₀ : ℝ) ^ (60 * (2 * 1 + 6)) * (t : ℝ) ^ (4 * 60) ≤
                    ((q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240) * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := by
                  have hq : (q₀ : ℝ) ^ 354 * (q₀ : ℝ) ^ 126 = (q₀ : ℝ) ^ 480 := by rw [← pow_add]
                  have hrew : ((q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240) * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
                      M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 480 * (t : ℝ) ^ 240 := by
                    rw [← hq]; simp only [mul_assoc, mul_left_comm, mul_comm]
                  rw [hrew]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul hC120 hg60 (by positivity) (by positivity)) (by positivity)) (by positivity)) (by positivity)
                exact lt_of_mul_lt_mul_left (lt_of_lt_of_le (hL ▸ hraw) hR) hpos.le
              have hq0_55 : (q₀ : ℝ) ^ 55 < (2 : ℝ) ^ 165 * (t : ℝ) ^ (356 * et - 122) := by
                have hc : (q₀ : ℝ) < (2 : ℝ) ^ 3 * (t : ℝ) ^ (4 * et) := by
                  have h : ((q₀ : ℕ) : ℝ) < ((8 * t ^ (4 * et) : ℕ) : ℝ) := by exact_mod_cast hq0_lt_8t
                  push_cast at h; rwa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
                have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 55 ≠ 0)
                rw [mul_pow, ← pow_mul, ← pow_mul] at hp
                exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ (Nat.one_le_cast.mpr ht_p.one_le) (by omega)) (by positivity))
              have hP_low : (∏ j ∈ J, (q j : ℝ) ^ 110) * (R' : ℝ) ^ 244 ≤ P_rest ^ 118 := by
                have hJ_sub : J ⊆ Finset.univ.erase i₀ := Finset.filter_subset _ _
                have hR_s : (R' : ℝ) ^ 244 = (∏ j ∈ J, (q j : ℝ) ^ 244) * ∏ j ∈ (Finset.univ.erase i₀) \ J, (q j : ℝ) ^ 244 := by
                  dsimp only [R']; push_cast; rw [← Finset.prod_pow]; exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
                have hP_s : P_rest ^ 118 = (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118) *
                    ∏ j ∈ (Finset.univ.erase i₀) \ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118 := by
                  dsimp only [P_rest]; rw [← Finset.prod_pow]; exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
                rw [hR_s, hP_s, ← mul_assoc, ← Finset.prod_mul_distrib]
                refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
                · refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
                  rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
                · refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
                  rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
              refine rad_lt_G_bound_c (D := 4) (e2 := 275) (eG := 60) (by decide) hG1_r hM1 (by decide) (by decide) (by decide) ?_
              refine hCancel 4 275 60 ?_
              have hq_le : (q₀ : ℝ) ^ 130 ≤ (q₀ : ℝ) ^ 165 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
              have hq_prod : (q₀ : ℝ) ^ 165 < (2 : ℝ) ^ 275 * ((∏ j ∈ J, (q j : ℝ) ^ 110) * (t : ℝ) ^ (356 * et - 122)) := by
                have hp := mul_lt_mul'' hq0_55 hq0_110_J (by positivity) (by positivity)
                have hq : (q₀ : ℝ) ^ 55 * (q₀ : ℝ) ^ 110 = (q₀ : ℝ) ^ 165 := by rw [← pow_add]
                have h2p : (2 : ℝ) ^ 165 * (2 : ℝ) ^ 110 = (2 : ℝ) ^ 275 := by rw [← pow_add]
                rw [hq] at hp; rw [← h2p]; simpa only [mul_assoc, mul_left_comm, mul_comm] using hp
              have hstep1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
                (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 244))
              have hstep2 : (2 : ℝ) ^ 275 * ((∏ j ∈ J, (q j : ℝ) ^ 110) * (t : ℝ) ^ (356 * et - 122)) * (R' : ℝ) ^ 244 ≤
                  (2 : ℝ) ^ 275 * (P_rest ^ 118 * (t : ℝ) ^ (356 * et - 122)) := by
                have hsw : (2 : ℝ) ^ 275 * ((∏ j ∈ J, (q j : ℝ) ^ 110) * (t : ℝ) ^ (356 * et - 122)) * (R' : ℝ) ^ 244 =
                    (2 : ℝ) ^ 275 * (((∏ j ∈ J, (q j : ℝ) ^ 110) * (R' : ℝ) ^ 244) * (t : ℝ) ^ (356 * et - 122)) := by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
                rw [hsw]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_low (by positivity)) (by positivity)
              have hstep3 := mul_lt_mul_of_pos_left hStarA60 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 275)
              have hrew : (2 : ℝ) ^ 275 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
                  (2 : ℝ) ^ 275 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
                simp only [mul_assoc, mul_left_comm, mul_comm]
              exact hrew ▸ lt_trans (lt_of_lt_of_le hstep1 hstep2) hstep3
  have hrad_lt' : (radical P.index : ℝ) < (2 : ℝ) ^ 69 * (max G₀ 1 : ℝ) ^ 33 * M ^ 40 := by
    rw [hrad_r, hG1_eq]; exact hrad_lt
  exact ⟨hrad_lt', hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans (hrad_r ▸ hrad_lt).le (Nat.le_ceil _)))⟩

end ProbeT17S29_4
"""


def run_probe(name: str, code: str) -> None:
    print(f"=== Lancement {name} (`lake env lean --stdin -DwarningAsError=true`) ===")
    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=code,
        text=True,
        capture_output=True,
        check=False,
    )
    dt = time.monotonic() - t0
    if res.returncode != 0:
        print(f"[{name} FAIL] exit={res.returncode} en {dt:.2f}s")
        print("--- STDOUT ---")
        print(res.stdout)
        print("--- STDERR ---")
        print(res.stderr)
        sys.exit(res.returncode)
    print(f"[{name} PASS] exit=0 (0 sorry, 0 warning) en {dt:.2f}s")


def main() -> None:
    run_probe("SONDE 4 (Bloc 4: Eq_j + T17-C 3/3 + T17-A2 g≤G₀ 8/8 N=60)", PROBE_4)


if __name__ == "__main__":
    main()
