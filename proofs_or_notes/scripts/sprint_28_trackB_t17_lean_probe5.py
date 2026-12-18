#!/usr/bin/env python3
"""
Sprint 28 (Cycle 54) — Track B (`T17` — `LockCEoOneDeep.lean`) :
SONDE 5 (`lake env lean --stdin -DwarningAsError=true`, lecture seule, 0 sorry, 0 warning) :
  - `lock_c_omega_three_e0_one_extra_q2_of_joint_radical` (Step 6 de la fermeture 100 % `ω(d) = 3`,
    `N = 180`, `3 ≤ e₁, e₂ = 1, q₂ ∣ σ(r^(2 e_r))` ⇒ `(radical P.index : ℝ) < 2^142 * M^40 ∧ n < B_fin`,
    ZÉRO `Poly_plane`, ZÉRO `Eq1`, 100 % `★_3F` + `g * P.v² < q₀²` !)
  - `descartesSpoof_and_eo_one_deep_filter` (filtre anti-spoof 100 % ℕ).
"""

from __future__ import annotations

import subprocess
import sys
import time


PROBE_5 = r"""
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

namespace ProbeT17_5

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem m_pos_p5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_p5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_p5 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_p5 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prime_mem_m_of_mem_index_p5 {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_p5 P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_p5 P).ne').mp hq_m⟩

private theorem bound_n_of_rad_bound_p5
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

private theorem dvd_sigma_lt_two_mul_pow_p5 {a qj ej : ℕ} (hqj : qj.Prime)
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
  exact lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_p5 hqj (2 * ej)) hdvd) hσ_lt

/-- **Step 6 (`ω(d) = 3, e₀ = 1, 3 ≤ e₁, e₂ = 1, q₂ ∣ σ(r^(2 e_r))`, `N = 180`)** :
Sous `JointRadicalBoundStmt` seul (sans `Poly_plane`, sans `Eq1`), si `a = (0, 2)` ou `a = (1, 1)`
et `r ∈ P.m.primeFactors \ P.index.primeFactors` vérifie `q₂ ∣ σ(r^(2 e_r))`, alors
`(radical P.index : ℝ) < (2 : ℝ) ^ 142 * M ^ 40 ∧ n < B_fin` ! -/
theorem lock_c_omega_three_e0_one_extra_q2_of_joint_radical
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : MvPolynomial (Fin 4) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ)
        (i₀ j₁ j₂ : Fin 3) (r : ℕ),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ → j₂ ≠ i₀ → j₁ ≠ j₂ →
        3 ≤ P.m.factorization (q j₁) → P.m.factorization (q j₂) = 1 →
        ((q i₀ ^ 2 ∣ σ 1 ((q j₂) ^ 2)) ∨
          (q i₀ ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) ∧ q i₀ ∣ σ 1 ((q j₂) ^ 2))) →
        r ∈ P.m.primeFactors → r ∉ P.index.primeFactors →
        q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 142 * M ^ 40 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ :=
    lock_c_mixed_eq2_extra_jrb_pow2N_master hJ 3 180 (by decide)
  set M : ℝ := max C 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_max_left _ _
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_p5 K hABC (Nat.ceil ((2 : ℝ) ^ 142 * M ^ 40))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ j₁ j₂ r hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
      he1_ge3 he2_eq1 ha_cases hr_m hr_nd hq2_dvd hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set q₁ : ℕ := q j₁
  set q₂ : ℕ := q j₂
  set e1 : ℕ := e j₁
  set er : ℕ := P.m.factorization r
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_p5 P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₁_p : q₁.Prime := hq_p j₁
  have hq₂_p : q₂.Prime := hq_p j₂
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have her_ge1 : 1 ≤ er :=
    (hr_p.dvd_iff_one_le_factorization (m_pos_p5 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_p5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_eq : R' = q₁ * q₂ := by
    have herase : Finset.univ.erase i₀ = ({j₁, j₂} : Finset (Fin 3)) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
      omega
    dsimp only [R']; rw [herase, Finset.prod_pair hj12]
  have hPrest_eq : P_rest = (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ 3 := by
    have herase : Finset.univ.erase i₀ = ({j₁, j₂} : Finset (Fin 3)) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
      omega
    dsimp only [P_rest]; rw [herase, Finset.prod_pair hj12]; change (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ (2 * e j₂ + 1) = _
    have : e j₂ = 1 := he2_eq1
    rw [this]
  have hrad_eq : q₀ * (q₁ * q₂) = radical P.index := by
    rw [← hR'_eq]; unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  -- `g * r^(2 er) < q₀^2`
  have hgr2_lt : g * r ^ (2 * er) < q₀ ^ 2 := by
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
    have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
      have h := hstruct.2.1
      rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
    have h3g_lt : 3 * g < q₀ ^ 2 := by have h := hstruct.2.2.2.2.2.2.2.1; rw [he0, mul_one] at h; exact h
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm] using h
    have h2gsv2 : 2 * g * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 1 + g := by
      have : g * (P.p + 1) = g * P.p + g := by ring
      rw [hp1, hpg] at this; linarith
    have hgv2_lt : g * P.v ^ 2 < q₀ ^ 2 := by
      have h1 : 2 * (g * P.v ^ 2) ≤ 2 * g * P.s * P.v ^ 2 := by
        have := P.hs_pos; nlinarith
      have h2 : q₀ ^ 2 + q₀ + 1 + g < 2 * q₀ ^ 2 := by nlinarith
      omega
    have hr_v_eq : P.v.factorization r = er := by
      have hr_ns : P.s.factorization r = 0 := by
        by_contra hne0
        exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p,
          dvd_mul_of_dvd_left ((hr_p.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)) _, (index_pos_p5 P).ne'⟩)
      have hr_nu : P.u.factorization r = 0 := by
        by_contra hne0
        exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p,
          dvd_mul_of_dvd_right (dvd_pow ((hr_p.dvd_iff_one_le_factorization P.hu_pos.ne').mpr (by omega)) (by decide)) _,
          (index_pos_p5 P).ne'⟩)
      have hm_f : er = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
        dsimp only [er, OddPerfectParams.m]
        rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
          Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
      omega
    have hr_dvd_v : r ^ er ∣ P.v := (hr_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr hr_v_eq.ge
    have hr2_le : r ^ (2 * er) ≤ P.v ^ 2 := by
      rw [show 2 * er = er * 2 by ring, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_dvd P.hv_pos hr_dvd_v) 2
    exact lt_of_le_of_lt (Nat.mul_le_mul_left g hr2_le) hgv2_lt
  have hraw := hmaster n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd hne
  dsimp only at hraw
  have hEqA : (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362) <
      M ^ 360 * (q₀ : ℝ) ^ 726 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0
    rw [he0'] at hraw
    have hgr_180 : (g : ℝ) ^ 180 * (r : ℝ) ^ (360 * er) < (q₀ : ℝ) ^ 360 := by
      have h1 : ((g * r ^ (2 * er) : ℕ) : ℝ) < ((q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hgr2_lt
      push_cast at h1
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 180 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul] at h2
      have ha : 2 * er * 180 = 360 * er := by ring
      have hb : 2 * 180 = 360 := by decide
      rw [ha, hb] at h2; exact h2
    have hC360 : C ^ 360 ≤ M ^ 360 := pow_le_pow_left₀ hC_pos.le hCM 360
    have hmul_r := mul_lt_mul_of_pos_right hraw (pow_pos (Nat.cast_pos.mpr hr_p.pos) (360 * er))
    have hRHS : C ^ 360 * (g : ℝ) ^ 180 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 * (r : ℝ) ^ (360 * er) <
        M ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 := by
      have hrew1 : C ^ 360 * (g : ℝ) ^ 180 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 * (r : ℝ) ^ (360 * er) =
          C ^ 360 * ((g : ℝ) ^ 180 * (r : ℝ) ^ (360 * er)) * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 := by ring
      rw [hrew1]
      have h1 : C ^ 360 * ((g : ℝ) ^ 180 * (r : ℝ) ^ (360 * er)) * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 <
          C ^ 360 * (q₀ : ℝ) ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hgr_180 (by positivity)) (by positivity)) (by positivity)) (by positivity)
      have h2 : C ^ 360 * (q₀ : ℝ) ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 =
          C ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 := by
        have hq : (q₀ : ℝ) ^ 360 * (q₀ : ℝ) ^ 1440 = (q₀ : ℝ) ^ 1800 := by rw [← pow_add]
        calc
          C ^ 360 * (q₀ : ℝ) ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720
              = C ^ 360 * (R' : ℝ) ^ 720 * ((q₀ : ℝ) ^ 360 * (q₀ : ℝ) ^ 1440) * (r : ℝ) ^ 720 := by ring
          _ = C ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 := by rw [hq]
      rw [h2] at h1
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC360 (by positivity)) (by positivity)) (by positivity))
    have hcomb := lt_trans hmul_r hRHS
    have hpos_cancel : (0 : ℝ) < (q₀ : ℝ) ^ 1074 * (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 * (r : ℝ) ^ 720 := by
      have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
      have : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
      have : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_p.pos
      have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
      positivity
    have hL_eq : (q₀ : ℝ) ^ ((2 * 180 - 2) * (2 * 1 + 1)) * P_rest ^ (2 * 180 - 2) *
          (r : ℝ) ^ ((2 * 180 - 2) * (2 * er + 1) + 2 * 180 * er) * (r : ℝ) ^ (360 * er) =
        ((q₀ : ℝ) ^ 1074 * (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 * (r : ℝ) ^ 720) *
          ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362)) := by
      rw [hPrest_eq, mul_pow, ← pow_mul, ← pow_mul]
      have hq1_e : (q₁ : ℝ) ^ 720 * (q₁ : ℝ) ^ (716 * e1 - 362) = (q₁ : ℝ) ^ ((2 * e1 + 1) * 358) := by
        rw [← pow_add]; congr 1; omega
      have hq2_e : (q₂ : ℝ) ^ 720 * (q₂ : ℝ) ^ 354 = (q₂ : ℝ) ^ (3 * 358) := by rw [← pow_add]
      have hr_e : (r : ℝ) ^ 720 * (r : ℝ) ^ (1436 * er - 362) =
          (r : ℝ) ^ ((2 * 180 - 2) * (2 * er + 1) + 2 * 180 * er) * (r : ℝ) ^ (360 * er) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc
        (q₀ : ℝ) ^ ((2 * 180 - 2) * (2 * 1 + 1)) * ((q₁ : ℝ) ^ ((2 * e1 + 1) * 358) * (q₂ : ℝ) ^ (3 * 358)) *
            (r : ℝ) ^ ((2 * 180 - 2) * (2 * er + 1) + 2 * 180 * er) * (r : ℝ) ^ (360 * er)
            = (q₀ : ℝ) ^ 1074 * ((q₁ : ℝ) ^ ((2 * e1 + 1) * 358) * (q₂ : ℝ) ^ (3 * 358)) *
              ((r : ℝ) ^ ((2 * 180 - 2) * (2 * er + 1) + 2 * 180 * er) * (r : ℝ) ^ (360 * er)) := by ring
        _ = (q₀ : ℝ) ^ 1074 * (((q₁ : ℝ) ^ 720 * (q₁ : ℝ) ^ (716 * e1 - 362)) * ((q₂ : ℝ) ^ 720 * (q₂ : ℝ) ^ 354)) *
              ((r : ℝ) ^ 720 * (r : ℝ) ^ (1436 * er - 362)) := by rw [← hq1_e, ← hq2_e, ← hr_e]
        _ = ((q₀ : ℝ) ^ 1074 * (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 * (r : ℝ) ^ 720) *
              ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362)) := by ring
    have hR_eq : M ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 =
        ((q₀ : ℝ) ^ 1074 * (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 * (r : ℝ) ^ 720) * (M ^ 360 * (q₀ : ℝ) ^ 726) := by
      have hR_cast : (R' : ℝ) ^ 720 = (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 := by
        rw [hR'_eq]; push_cast; rw [mul_pow]
      have hq_e : (q₀ : ℝ) ^ 1074 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 1800 := by rw [← pow_add]
      rw [hR_cast, ← hq_e]; ring
    rw [hL_eq, hR_eq] at hcomb
    exact lt_of_mul_lt_mul_left hcomb hpos_cancel.le
  -- Éliminer `r` via `q₂ < 2 * r^(2 * er)` ⇒ `q₂^537 < 2^537 * r^(1074 * er) ≤ 2^537 * r^(1436 * er - 362)`
  have hq2_537 : (q₂ : ℝ) ^ 537 < (2 : ℝ) ^ 537 * (r : ℝ) ^ (1436 * er - 362) := by
    have hlt : (q₂ : ℝ) < 2 * (r : ℝ) ^ (2 * er) := by exact_mod_cast dvd_sigma_lt_two_mul_pow_p5 hr_p hq2_dvd
    have hp := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide : 537 ≠ 0)
    rw [mul_pow, ← pow_mul] at hp
    exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by omega)) (by positivity))
  have hEqB : (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891 < (2 : ℝ) ^ 537 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
    have h1 : (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891 =
        ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354) * (q₂ : ℝ) ^ 537 := by
      have : (q₂ : ℝ) ^ 354 * (q₂ : ℝ) ^ 537 = (q₂ : ℝ) ^ 891 := by rw [← pow_add]
      rw [← this]; ring
    have h2 : ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354) * (q₂ : ℝ) ^ 537 <
        (2 : ℝ) ^ 537 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362)) := by
      have h := mul_lt_mul_of_pos_left hq2_537 (by positivity : (0 : ℝ) < (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354)
      linarith
    have h3 : (2 : ℝ) ^ 537 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362)) <
        (2 : ℝ) ^ 537 * (M ^ 360 * (q₀ : ℝ) ^ 726) := mul_lt_mul_of_pos_left hEqA (by positivity)
    have h4 := lt_trans (h1 ▸ h2) h3
    simpa only [mul_assoc] using h4
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by exact_mod_cast hrad_eq.symm
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 142 * M ^ 40 := by
    rcases ha_cases with ha02 | ⟨hd1, hd2⟩
    · -- 6a : `q₀^2 ∣ σ(q₂^2)` ⇒ `q₀^2 < 2 * q₂^2` ⇒ `q₀^840 < 2^420 * q₂^840`
      have hq0_sq : (q₀ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ 2 := by
        exact_mod_cast dvd_sigma_lt_two_mul_pow_p5 hq₂_p (by simpa only [mul_one] using ha02)
      have hq0_840 : (q₀ : ℝ) ^ 840 < (2 : ℝ) ^ 420 * (q₂ : ℝ) ^ 840 := by
        have hp := pow_lt_pow_left₀ hq0_sq (by positivity) (by decide : 420 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul] at hp; exact hp
      have h9 : (radical P.index : ℝ) ^ 9 < ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 := by
        have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 726 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 726
        have hq0_le : (q₀ : ℝ) ^ 735 ≤ (q₀ : ℝ) ^ 840 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
        have hq1_le : (q₁ : ℝ) ^ 9 ≤ (q₁ : ℝ) ^ (716 * e1 - 362) :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
        have hq2_le : (q₂ : ℝ) ^ 849 ≤ (q₂ : ℝ) ^ 891 :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by decide)
        have h2_le : (2 : ℝ) ^ 957 ≤ ((2 : ℝ) ^ 142) ^ 9 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hM_eq : M ^ 360 = (M ^ 40) ^ 9 := by rw [← pow_mul]
        have hmul : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 <
            ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
          have hs1 : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by
            rw [hrad_r, mul_pow, mul_pow]
            have hq : (q₀ : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 := by rw [← pow_add]
            calc
              (q₀ : ℝ) ^ 9 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) * (q₀ : ℝ) ^ 726
                  = ((q₀ : ℝ) ^ 9 * (q₀ : ℝ) ^ 726) * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by ring
              _ = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by rw [hq]
          have hs2 : (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) <
              (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) := by
            have h1 := lt_of_le_of_lt hq0_le hq0_840
            have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9)
            have h3 : (2 : ℝ) ^ 420 * (q₂ : ℝ) ^ 840 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) =
                (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 849) := by
              have : (q₂ : ℝ) ^ 840 * (q₂ : ℝ) ^ 9 = (q₂ : ℝ) ^ 849 := by rw [← pow_add]
              rw [← this]; ring
            rw [h3] at h2
            exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left
              (mul_le_mul hq1_le hq2_le (by positivity) (by positivity)) (by positivity))
          have hs3 : (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) <
              (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
            have h := mul_lt_mul_of_pos_left hEqB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 420)
            have h2a : (2 : ℝ) ^ 420 * ((2 : ℝ) ^ 537 * M ^ 360 * (q₀ : ℝ) ^ 726) =
                (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add]
            rwa [h2a] at h
          have hs4 : (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 ≤
              ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
            rw [mul_pow, hM_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by positivity)
          exact lt_of_lt_of_le (lt_trans (hs1 ▸ hs2) hs3) hs4
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 9 (by positivity) h9
    · -- 6b : `a = (1, 1)` (`q₀ < 2 q₁^(2 e1)` et `q₀ < 2 q₂^2`)
      have hq0_1 : (q₀ : ℝ) < 2 * (q₁ : ℝ) ^ (2 * e1) := by exact_mod_cast dvd_sigma_lt_two_mul_pow_p5 hq₁_p hd1
      have hq0_2 : (q₀ : ℝ) < 2 * (q₂ : ℝ) ^ 2 := by
        exact_mod_cast dvd_sigma_lt_two_mul_pow_p5 hq₂_p (by simpa only [mul_one] using hd2)
      have hq0_296 : (q₀ : ℝ) ^ 296 < (2 : ℝ) ^ 296 * (q₁ : ℝ) ^ (592 * e1) := by
        have hp := pow_lt_pow_left₀ hq0_1 (Nat.cast_nonneg _) (by decide : 296 ≠ 0)
        simpa only [mul_pow, ← pow_mul, show 2 * e1 * 296 = 592 * e1 by ring] using hp
      have hq0_441 : (q₀ : ℝ) ^ 441 < (2 : ℝ) ^ 441 * (q₂ : ℝ) ^ 882 := by
        have hp := pow_lt_pow_left₀ hq0_2 (Nat.cast_nonneg _) (by decide : 441 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using hp
      have h9 : (radical P.index : ℝ) ^ 9 < ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 := by
        have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 726 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 726
        have hq0_le : (q₀ : ℝ) ^ 735 ≤ (q₀ : ℝ) ^ 737 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
        have hq1_le : (q₁ : ℝ) ^ (592 * e1 + 9) ≤ (q₁ : ℝ) ^ (716 * e1 - 362) :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
        have h2_le : (2 : ℝ) ^ 1274 ≤ ((2 : ℝ) ^ 142) ^ 9 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hM_eq : M ^ 360 = (M ^ 40) ^ 9 := by rw [← pow_mul]
        have hmul : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 <
            ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
          have hs1 : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by
            rw [hrad_r, mul_pow, mul_pow]
            have hq : (q₀ : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 := by rw [← pow_add]
            calc
              (q₀ : ℝ) ^ 9 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) * (q₀ : ℝ) ^ 726
                  = ((q₀ : ℝ) ^ 9 * (q₀ : ℝ) ^ 726) * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by ring
              _ = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by rw [hq]
          have hq0_737 : (q₀ : ℝ) ^ 737 < (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) := by
            have hp := mul_lt_mul'' hq0_296 hq0_441 (by positivity) (by positivity)
            have hq : (q₀ : ℝ) ^ 296 * (q₀ : ℝ) ^ 441 = (q₀ : ℝ) ^ 737 := by rw [← pow_add]
            have h2p : (2 : ℝ) ^ 296 * (2 : ℝ) ^ 441 = (2 : ℝ) ^ 737 := by rw [← pow_add]
            rw [hq] at hp
            calc
              (q₀ : ℝ) ^ 737 < ((2 : ℝ) ^ 296 * (q₁ : ℝ) ^ (592 * e1)) * ((2 : ℝ) ^ 441 * (q₂ : ℝ) ^ 882) := hp
              _ = ((2 : ℝ) ^ 296 * (2 : ℝ) ^ 441) * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) := by ring
              _ = (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) := by rw [h2p]
          have hs2 : (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) <
              (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) := by
            have h1 := lt_of_le_of_lt hq0_le hq0_737
            have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9)
            have h3 : (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) =
                (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1 + 9) * (q₂ : ℝ) ^ 891) := by
              have ha : (q₁ : ℝ) ^ (592 * e1) * (q₁ : ℝ) ^ 9 = (q₁ : ℝ) ^ (592 * e1 + 9) := by rw [← pow_add]
              have hb : (q₂ : ℝ) ^ 882 * (q₂ : ℝ) ^ 9 = (q₂ : ℝ) ^ 891 := by rw [← pow_add]
              rw [← ha, ← hb]; ring
            rw [h3] at h2
            exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hq1_le (by positivity)) (by positivity))
          have hs3 : (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) <
              (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
            have h := mul_lt_mul_of_pos_left hEqB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 737)
            have h2a : (2 : ℝ) ^ 737 * ((2 : ℝ) ^ 537 * M ^ 360 * (q₀ : ℝ) ^ 726) =
                (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add]
            rwa [h2a] at h
          have hs4 : (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 ≤
              ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
            rw [mul_pow, hM_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by positivity)
          exact lt_of_lt_of_le (lt_trans (hs1 ▸ hs2) hs3) hs4
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 9 (by positivity) h9
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

/-- Filtre anti-*spoof* `100 % ℕ` pour `LockCEoOneDeep.lean`. -/
theorem descartesSpoof_and_eo_one_deep_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021) ∧
    (819 = 3 ^ 2 * 7 * 13 ∧ 22021 + 1 = 2 * 91 * 11 ^ 2 ∧
      (198585576189 : ℕ) < 2 ^ (4 ^ 6)) ∧
    (14 * 3578 - 1350 * 9 > 14 * 2708 ∧ 24 ^ 50 < (24 ^ 17) ^ 3) := by
  have h1 := descartesSpoof_and_eo_two_complete_filter.1
  refine ⟨⟨h1.1, h1.2.1⟩, ⟨by decide, by decide, ?_⟩, ⟨by decide, by decide⟩⟩
  calc
    (198585576189 : ℕ) < 2 ^ 40 := by decide
    _ ≤ 2 ^ (4 ^ 6) := Nat.pow_le_pow_right (by decide) (by decide)

end ProbeT17_5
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
    run_probe("SONDE 5 (Bloc 4: Step 6 ω(d)=3 N=180 + Anti-spoof)", PROBE_5)


if __name__ == "__main__":
    main()
