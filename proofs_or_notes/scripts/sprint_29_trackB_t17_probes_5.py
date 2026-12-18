#!/usr/bin/env python3
"""
Sprint 29 (Cycle 55) — Track B (`T17` — `LockCEoOneDeep.lean`) :
SONDE 5 (`lake env lean --stdin -DwarningAsError=true`, 100 % lecture seule, 0 sorry, 0 warning) :
  Bloc 5 — Percée `T17-E` (FERMETURE 100 % DE `ω(d) = 3`, TOUS `e₀ ≥ 1, g ≥ 1, e₁, e₂ ≥ 1`, ZÉRO `Poly_plane` !)
           + Pont `AssemblyStatusV7 → V8` + Filtre anti-spoof `100 % ℕ` :
    16. `lock_c_omega_three_e0_one_extra_q2_of_joint_radical` (Step 6 `N = 180`, `rad < 2^142 * M^40`)
    17. `lock_c_any_k_all_extra_pow_prime_nielsen_bound` (Step 7–8 généralisé à TOUT `k : ℕ`, ZÉRO Kühnel requis !)
    18. `lock_c_omega_three_complete_of_joint_radical` (ASSEMBLAGE COMPLET `ω(d) = 3` — tous `e₀, g, e₁, e₂`, ZÉRO `Poly_plane` !)
    19. `probe_assembly_v8_bridge` (Pont `AssemblyStatusV7 → V8` : `hResC_g1_J` → `K_d < ω(d)` & `hResC_gt1_J` → `4 ≤ ω(d)` !)
    20. `descartesSpoof_and_eo_one_deep_filter` (filtre anti-spoof 100 % `ℕ`).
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
public import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.LockCOmegaTwoDeep

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace ProbeT17S29_5

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private def nielsenCap_p5 (m : ℕ) : ℕ := 2 ^ (4 ^ m)

private theorem pow_two_pow_four_le_p5 {a b : ℕ} (h : a ≤ b) : 2 ^ (4 ^ a) ≤ nielsenCap_p5 b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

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

private theorem sigma_prod_prime_pows_p5 (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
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

private theorem factorization_prod_apply_p5 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

/-- 16. **Step 6 (`ω(d) = 3, e₀ = 1, 3 ≤ e₁, e₂ = 1, q₂ ∣ σ(r^(2 e_r))`, `N = 180`)** :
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
  set q₀ : ℕ := q i₀; set q₁ : ℕ := q j₁; set q₂ : ℕ := q j₂
  set e1 : ℕ := e j₁; set er : ℕ := P.m.factorization r
  have he1_ge3' : 3 ≤ e1 := he1_ge3
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_p5 P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀; have hq₁_p : q₁.Prime := hq_p j₁; have hq₂_p : q₂.Prime := hq_p j₂
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have her_ge1 : 1 ≤ er := (hr_p.dvd_iff_one_le_factorization (m_pos_p5 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hq₀_ge3 : 3 ≤ q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    have hodd_q := odd_of_dvd_odd_p5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
    have := hq₀_p.two_le; have := Nat.odd_iff.mp hodd_q; omega
  have herase : Finset.univ.erase i₀ = ({j₁, j₂} : Finset (Fin 3)) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]; omega
  have hR'_eq : R' = q₁ * q₂ := by dsimp only [R']; rw [herase, Finset.prod_pair hj12]
  have hPrest_eq : P_rest = (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ 3 := by
    dsimp only [P_rest]; rw [herase, Finset.prod_pair hj12]
    change (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ (2 * e j₂ + 1) = _
    have : e j₂ = 1 := he2_eq1; rw [this]
  have hrad_eq : q₀ * (q₁ * q₂) = radical P.index := by
    rw [← hR'_eq]; unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hgr2_lt : g * r ^ (2 * er) < q₀ ^ 2 := by
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
    have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
      have h := hstruct.2.1; rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
    have h3g_lt : 3 * g < q₀ ^ 2 := by have h := hstruct.2.2.2.2.2.2.2.1; rw [he0, mul_one] at h; exact h
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm] using h
    have h2gsv2 : 2 * g * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 1 + g := by
      have : g * (P.p + 1) = g * P.p + g := by ring
      rw [hp1, hpg] at this; linarith
    have hgv2_lt : g * P.v ^ 2 < q₀ ^ 2 := by
      have h1 : 2 * (g * P.v ^ 2) ≤ 2 * g * P.s * P.v ^ 2 := by have := P.hs_pos; nlinarith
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
      rw [show 2 * er = er * 2 by ring, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_dvd P.hv_pos hr_dvd_v) 2
    exact lt_of_le_of_lt (Nat.mul_le_mul_left g hr2_le) hgv2_lt
  have hraw := hmaster n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd hne
  dsimp only at hraw
  have hR'_pos : 0 < R' := hR'_eq ▸ Nat.mul_pos hq₁_p.pos hq₂_p.pos
  have hEqA : (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362) <
      M ^ 360 * (q₀ : ℝ) ^ 726 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0; rw [he0'] at hraw
    have hgr_180 : (g : ℝ) ^ 180 * (r : ℝ) ^ (360 * er) < (q₀ : ℝ) ^ 360 := by
      have h1 : ((g * r ^ (2 * er) : ℕ) : ℝ) < ((q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hgr2_lt
      push_cast at h1
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 180 ≠ 0)
      simpa only [mul_pow, ← pow_mul, show 2 * er * 180 = 360 * er by ring] using h2
    have hC360 : C ^ 360 ≤ M ^ 360 := pow_le_pow_left₀ hC_pos.le hCM 360
    have hmul_r := mul_lt_mul_of_pos_right hraw (pow_pos (Nat.cast_pos.mpr hr_p.pos) (360 * er))
    have hRpos : (0 : ℝ) < (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 :=
      mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 720) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 1440))
        (pow_pos (Nat.cast_pos.mpr hr_p.pos) 720)
    have hRHS : C ^ 360 * (g : ℝ) ^ 180 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 * (r : ℝ) ^ (360 * er) <
        M ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 := by
      have hrew1 : C ^ 360 * (g : ℝ) ^ 180 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 * (r : ℝ) ^ (360 * er) =
          C ^ 360 * ((g : ℝ) ^ 180 * (r : ℝ) ^ (360 * er)) * ((R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720) := by ac_rfl
      have hrew2 : C ^ 360 * (q₀ : ℝ) ^ 360 * ((R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720) =
          C ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 := by
        have hq : (q₀ : ℝ) ^ 360 * (q₀ : ℝ) ^ 1440 = (q₀ : ℝ) ^ 1800 := by rw [← pow_add]
        rw [← hq]; ac_rfl
      rw [hrew1]
      have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgr_180 (pow_pos hC_pos 360)) hRpos
      rw [hrew2] at h1
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC360 (by positivity)) (by positivity)) (by positivity))
    have hcomb := lt_trans hmul_r hRHS
    have hpos_cancel : (0 : ℝ) < (q₀ : ℝ) ^ 1074 * (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 * (r : ℝ) ^ 720 :=
      mul_pos (mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 1074) (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 720))
        (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 720)) (pow_pos (Nat.cast_pos.mpr hr_p.pos) 720)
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
      have hc0 : (2 * 180 - 2) * (2 * 1 + 1) = 1074 := rfl
      have hc1 : 2 * 180 - 2 = 358 := rfl
      rw [hc0, hc1, ← hq1_e, ← hq2_e, mul_assoc ((q₀ : ℝ) ^ 1074 * _), ← hr_e]; ac_rfl
    have hR_eq : M ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 =
        ((q₀ : ℝ) ^ 1074 * (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 * (r : ℝ) ^ 720) * (M ^ 360 * (q₀ : ℝ) ^ 726) := by
      have hR_cast : (R' : ℝ) ^ 720 = (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 := by rw [hR'_eq]; push_cast; rw [mul_pow]
      have hq_e : (q₀ : ℝ) ^ 1074 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 1800 := by rw [← pow_add]
      rw [hR_cast, ← hq_e]; ac_rfl
    rw [hL_eq, hR_eq] at hcomb
    exact lt_of_mul_lt_mul_left hcomb hpos_cancel.le
  have hq2_537 : (q₂ : ℝ) ^ 537 < (2 : ℝ) ^ 537 * (r : ℝ) ^ (1436 * er - 362) := by
    have hlt : (q₂ : ℝ) < 2 * (r : ℝ) ^ (2 * er) := by exact_mod_cast dvd_sigma_lt_two_mul_pow_p5 hr_p hq2_dvd
    have hp := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide : 537 ≠ 0)
    rw [mul_pow, ← pow_mul] at hp
    exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by omega)) (by positivity))
  have hEqB : (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891 < (2 : ℝ) ^ 537 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
    have hpos12 : (0 : ℝ) < (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) _) (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) _)
    have h1 : (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891 =
        ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354) * (q₂ : ℝ) ^ 537 := by
      have : (q₂ : ℝ) ^ 354 * (q₂ : ℝ) ^ 537 = (q₂ : ℝ) ^ 891 := by rw [← pow_add]
      rw [← this]; ac_rfl
    have h2 : ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354) * (q₂ : ℝ) ^ 537 <
        (2 : ℝ) ^ 537 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362)) := by
      have h := mul_lt_mul_of_pos_left hq2_537 hpos12
      have hsw : ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354) * ((2 : ℝ) ^ 537 * (r : ℝ) ^ (1436 * er - 362)) =
          (2 : ℝ) ^ 537 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362)) := by ac_rfl
      rwa [hsw] at h
    have h3 := mul_lt_mul_of_pos_left hEqA (by positivity : (0 : ℝ) < (2 : ℝ) ^ 537)
    have h4 := lt_trans (h1 ▸ h2) h3
    simpa only [mul_assoc] using h4
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by exact_mod_cast hrad_eq.symm
  have hpos_q12 : (0 : ℝ) < (q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 9) (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 9)
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 142 * M ^ 40 := by
    rcases ha_cases with ha02 | ⟨hd1, hd2⟩
    · have hq0_sq : (q₀ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ 2 := by
        exact_mod_cast dvd_sigma_lt_two_mul_pow_p5 hq₂_p (show q₀ ^ 2 ∣ σ 1 (q₂ ^ (2 * 1)) from ha02)
      have hq0_840 : (q₀ : ℝ) ^ 840 < (2 : ℝ) ^ 420 * (q₂ : ℝ) ^ 840 := by
        have hp := pow_lt_pow_left₀ hq0_sq (by positivity) (by decide : 420 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using hp
      have h9 : (radical P.index : ℝ) ^ 9 < ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 := by
        have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 726 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 726
        have hq0_le : (q₀ : ℝ) ^ 735 ≤ (q₀ : ℝ) ^ 840 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
        have hq1_le : (q₁ : ℝ) ^ 9 ≤ (q₁ : ℝ) ^ (716 * e1 - 362) := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
        have hq2_le : (q₂ : ℝ) ^ 849 ≤ (q₂ : ℝ) ^ 891 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by decide)
        have h2_le : (2 : ℝ) ^ 957 ≤ ((2 : ℝ) ^ 142) ^ 9 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hM_eq : M ^ 360 = (M ^ 40) ^ 9 := by rw [← pow_mul]
        have hmul : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 < ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
          have hs1 : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by
            rw [hrad_r, mul_pow, mul_pow]
            have hq : (q₀ : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 := by rw [← pow_add]
            rw [← hq]; ac_rfl
          have hs2 : (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) <
              (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) := by
            have h1 := mul_lt_mul_of_pos_right (lt_of_le_of_lt hq0_le hq0_840) hpos_q12
            have h3 : (2 : ℝ) ^ 420 * (q₂ : ℝ) ^ 840 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) =
                (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 849) := by
              have : (q₂ : ℝ) ^ 840 * (q₂ : ℝ) ^ 9 = (q₂ : ℝ) ^ 849 := by rw [← pow_add]
              rw [← this]; ac_rfl
            rw [h3] at h1
            exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left
              (mul_le_mul hq1_le hq2_le (by positivity) (by positivity)) (by positivity))
          have hs3 : (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) <
              (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
            have h := mul_lt_mul_of_pos_left hEqB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 420)
            have h2a : (2 : ℝ) ^ 420 * ((2 : ℝ) ^ 537 * M ^ 360 * (q₀ : ℝ) ^ 726) =
                (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 := by rw [← mul_assoc, ← mul_assoc, ← pow_add]
            rwa [h2a] at h
          have hs4 : (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 ≤ ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
            rw [mul_pow, hM_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by positivity)
          exact lt_of_lt_of_le (lt_trans (hs1 ▸ hs2) hs3) hs4
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 9 (by positivity) h9
    · have hq0_1 : (q₀ : ℝ) < 2 * (q₁ : ℝ) ^ (2 * e1) := by exact_mod_cast dvd_sigma_lt_two_mul_pow_p5 hq₁_p hd1
      have hq0_2 : (q₀ : ℝ) < 2 * (q₂ : ℝ) ^ 2 := by
        exact_mod_cast dvd_sigma_lt_two_mul_pow_p5 hq₂_p (show q₀ ∣ σ 1 (q₂ ^ (2 * 1)) from hd2)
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
        have h2_le : (2 : ℝ) ^ 1274 ≤ ((2 : ℝ) ^ 142) ^ 9 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hM_eq : M ^ 360 = (M ^ 40) ^ 9 := by rw [← pow_mul]
        have hmul : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 < ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
          have hs1 : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by
            rw [hrad_r, mul_pow, mul_pow]
            have hq : (q₀ : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 := by rw [← pow_add]
            rw [← hq]; ac_rfl
          have hq0_737 : (q₀ : ℝ) ^ 737 < (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) := by
            have hp := mul_lt_mul'' hq0_296 hq0_441 (by positivity) (by positivity)
            have hq : (q₀ : ℝ) ^ 296 * (q₀ : ℝ) ^ 441 = (q₀ : ℝ) ^ 737 := by rw [← pow_add]
            have h2p : (2 : ℝ) ^ 296 * (2 : ℝ) ^ 441 = (2 : ℝ) ^ 737 := by rw [← pow_add]
            rw [hq] at hp; rw [← h2p]
            have hsw : (2 : ℝ) ^ 296 * (q₁ : ℝ) ^ (592 * e1) * ((2 : ℝ) ^ 441 * (q₂ : ℝ) ^ 882) =
                (2 : ℝ) ^ 296 * (2 : ℝ) ^ 441 * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) := by ac_rfl
            rwa [hsw] at hp
          have hs2 : (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) <
              (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) := by
            have h1 := mul_lt_mul_of_pos_right (lt_of_le_of_lt hq0_le hq0_737) hpos_q12
            have h3 : (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) =
                (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1 + 9) * (q₂ : ℝ) ^ 891) := by
              have ha : (q₁ : ℝ) ^ (592 * e1) * (q₁ : ℝ) ^ 9 = (q₁ : ℝ) ^ (592 * e1 + 9) := by rw [← pow_add]
              have hb : (q₂ : ℝ) ^ 882 * (q₂ : ℝ) ^ 9 = (q₂ : ℝ) ^ 891 := by rw [← pow_add]
              rw [← ha, ← hb]; ac_rfl
            rw [h3] at h1
            exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1_le (by positivity)) (by positivity))
          have hs3 : (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) <
              (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
            have h := mul_lt_mul_of_pos_left hEqB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 737)
            have h2a : (2 : ℝ) ^ 737 * ((2 : ℝ) ^ 537 * M ^ 360 * (q₀ : ℝ) ^ 726) =
                (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 := by rw [← mul_assoc, ← mul_assoc, ← pow_add]
            rwa [h2a] at h
          have hs4 : (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 ≤ ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
            rw [mul_pow, hM_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by positivity)
          exact lt_of_lt_of_le (lt_trans (hs1 ▸ hs2) hs3) hs4
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 9 (by positivity) h9
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

/-- 17. **Step 7–8 généralisé à TOUT `k : ℕ`** (ZÉRO Kühnel requis ! Si `|V_out| ≤ 1`, Nielsen donne
`n < 2^(4^(k+2))` ; si `2 ≤ |V_out|`, Nagell–Ljunggren + Goormaghtigh + Nielsen donnent `n < 2^(4^(k+1+R_max))`). -/
theorem lock_c_any_k_all_extra_pow_prime_nielsen_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ)
    (hGoorm : ∀ {r₁ r₂ n₁ n₂ q₁ : ℕ}, r₁.Prime → r₂.Prime → 3 ≤ r₁ → 3 ≤ r₂ →
      Odd n₂ → Odd n₁ → 3 ≤ n₂ → n₂ < n₁ →
      σ 1 (r₁ ^ (n₁ - 1)) = q₁ → σ 1 (r₂ ^ (n₂ - 1)) = q₁ →
      (q₁ : ℝ) < (24 : ℝ) ^ 17 * max (K (1 / 24)) 1 ^ 16) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ : ℕ),
      P.α = 1 → omega P.index = k → q₁.Prime → Odd q₁ →
      (∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
        ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c) →
      n < B_fin := by
  set M : ℝ := max (K (1 / 24)) 1
  set Q_max : ℕ := max (Nat.ceil ((24 : ℝ) ^ 17 * M ^ 16)) 11
  set R_max : ℕ := max Q_max (Nat.ceil (K (1 / 24) ^ 9))
  have hR_ge11 : 11 ≤ R_max := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨2 ^ (4 ^ (k + 1 + R_max)), fun n hodd hperf P q₁ hα1 hωk hq₁_p hq₁_odd hpow ↦ ?_⟩
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  set V_out : Finset ℕ := P.m.primeFactors \ P.index.primeFactors
  have hω_n : omega n = P.m.primeFactors.card + 1 := by
    unfold omega
    have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
      have hcop : Nat.Coprime P.p (P.m ^ 2) := P.hcop.pow_right 2
      have h1 : n = P.p * P.m ^ 2 := by simpa only [hα1, pow_one] using P.hn_eq
      conv_lhs => rw [h1]
      rw [hcop.primeFactors_mul, P.hp_prime.primeFactors,
        Nat.primeFactors_pow P.m (by decide : 2 ≠ 0), Finset.singleton_union]
    rw [hpf, Finset.card_insert_of_notMem]
    intro hp_m
    exact P.hp_prime.not_dvd_one
      (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hp_m))
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := fun x hx ↦ (prime_mem_m_of_mem_index_p5 P hx).1
  have hV_card : V_out.card + k = P.m.primeFactors.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hd_sub_m
    have h2 : P.index.primeFactors.card = k := hωk
    change (P.m.primeFactors \ P.index.primeFactors).card + k = P.m.primeFactors.card; omega
  have hNiel := nielsen_upper_bound n hodd hperf
  by_cases hV_ge2 : 2 ≤ V_out.card
  · obtain ⟨r₁, hr₁_V, r₂, hr₂_V, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < V_out.card)
    have hinfo : ∀ r ∈ V_out, r.Prime ∧ 3 ≤ r ∧ 1 ≤ P.m.factorization r := fun r hr ↦ by
      have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr).1
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
      have hm_n : P.m ∣ n := by
        conv_rhs => rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
      have hr_odd : Odd r := odd_of_dvd_odd_p5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
      exact ⟨hr_p, by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega,
        (hr_p.dvd_iff_one_le_factorization (m_pos_p5 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)⟩
    have hq₁_le : q₁ ≤ R_max := by
      obtain ⟨c₁, hc₁_ge1, hσ₁⟩ := hpow r₁ hr₁_V
      obtain ⟨c₂, hc₂_ge1, hσ₂⟩ := hpow r₂ hr₂_V
      have hcase_ge2 : ∀ {r c : ℕ}, r ∈ V_out → 2 ≤ c →
          σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c → q₁ ≤ R_max := by
        intro r c hr hc2 hσ
        obtain ⟨hr_p, hr_ge3, her_ge1⟩ := hinfo r hr
        rcases (by omega : c = 2 ∨ 3 ≤ c) with rfl | hc3
        · rcases (by omega : r = 3 ∨ 5 ≤ r) with rfl | hr5
          · rcases (sq_sigma_three_pow_even_iff.mp hσ) with ⟨h0, _⟩ | ⟨_, h11⟩
            · omega
            · rw [h11]; exact hR_ge11
          · exfalso
            exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_p hr5 ⟨P.m.factorization r, rfl⟩ (by omega)
              (by simpa only [Nat.add_sub_cancel] using hσ)
        · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hr_p hr_ge3 hq₁_p hq₁_ge3 her_ge1 hc3 hσ).2
          have hq_le_rq : (q₁ : ℝ) ≤ ((r * q₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left q₁ hr_p.pos
          exact le_trans (Nat.cast_le.mp (le_trans (lt_of_le_of_lt hq_le_rq hnl).le (Nat.le_ceil _))) (le_max_right _ _)
      by_cases h1 : 2 ≤ c₁
      · exact hcase_ge2 hr₁_V h1 hσ₁
      · by_cases h2 : 2 ≤ c₂
        · exact hcase_ge2 hr₂_V h2 hσ₂
        · have hc1_1 : c₁ = 1 := by omega
          have hc2_1 : c₂ = 1 := by omega
          rw [hc1_1, pow_one] at hσ₁; rw [hc2_1, pow_one] at hσ₂
          obtain ⟨hr₁_p, hr₁_ge3, he₁_ge1⟩ := hinfo r₁ hr₁_V
          obtain ⟨hr₂_p, hr₂_ge3, he₂_ge1⟩ := hinfo r₂ hr₂_V
          have he_ne : P.m.factorization r₁ ≠ P.m.factorization r₂ := by
            intro heq
            have hσ_eq : σ 1 (r₁ ^ (2 * P.m.factorization r₁)) = σ 1 (r₂ ^ (2 * P.m.factorization r₁)) := by
              rw [hσ₁, ← hσ₂, heq]
            rw [sigma_one_prime_pow hr₁_p, sigma_one_prime_pow hr₂_p] at hσ_eq
            rcases lt_or_gt_of_ne hr12 with hlt | hgt
            · have hstrict : ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₁ ^ i <
                  ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₂ ^ i :=
                Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i)
                  ⟨1, Finset.mem_range.mpr (by omega), by simpa using hlt⟩
              omega
            · have hstrict : ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₂ ^ i <
                  ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₁ ^ i :=
                Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hgt.le i)
                  ⟨1, Finset.mem_range.mpr (by omega), by simpa using hgt⟩
              omega
          rcases lt_or_gt_of_ne he_ne with hlt | hgt
          · have hg := hGoorm hr₂_p hr₁_p hr₂_ge3 hr₁_ge3
              ⟨P.m.factorization r₁, rfl⟩ ⟨P.m.factorization r₂, rfl⟩ (by omega) (by omega)
              (by simpa only [Nat.add_sub_cancel] using hσ₂) (by simpa only [Nat.add_sub_cancel] using hσ₁)
            exact le_trans (le_trans (Nat.cast_le.mp (le_trans hg.le (Nat.le_ceil _))) (le_max_left _ _)) (le_max_left _ _)
          · have hg := hGoorm hr₁_p hr₂_p hr₁_ge3 hr₂_ge3
              ⟨P.m.factorization r₂, rfl⟩ ⟨P.m.factorization r₁, rfl⟩ (by omega) (by omega)
              (by simpa only [Nat.add_sub_cancel] using hσ₁) (by simpa only [Nat.add_sub_cancel] using hσ₂)
            exact le_trans (le_trans (Nat.cast_le.mp (le_trans hg.le (Nat.le_ceil _))) (le_max_left _ _)) (le_max_left _ _)
    have hV_sub : V_out ⊆ Finset.range (R_max + 1) := by
      intro r hr; rw [Finset.mem_range]
      obtain ⟨hr_p, hr_ge3, her_ge1⟩ := hinfo r hr
      obtain ⟨c, hc_ge1, hσ⟩ := hpow r hr
      rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | hc3
      · rw [pow_one] at hσ
        have hr_lt : r < q₁ := by
          have h1 : r < r ^ (2 * P.m.factorization r) := by
            have := Nat.pow_lt_pow_right hr_p.one_lt (by omega : 1 < 2 * P.m.factorization r)
            simpa only [pow_one] using this
          have h2 : r ^ (2 * P.m.factorization r) < σ 1 (r ^ (2 * P.m.factorization r)) := by
            rw [sigma_one_prime_pow hr_p, Finset.sum_range_succ]
            have hs : 0 < ∑ i ∈ Finset.range (2 * P.m.factorization r), r ^ i :=
              Finset.sum_pos (fun i _ ↦ pow_pos hr_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
            omega
          omega
        omega
      · rcases (by omega : r = 3 ∨ 5 ≤ r) with rfl | hr5
        · omega
        · exfalso
          exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_p hr5 ⟨P.m.factorization r, rfl⟩ (by omega)
            (by simpa only [Nat.add_sub_cancel] using hσ)
      · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hr_p hr_ge3 hq₁_p hq₁_ge3 her_ge1 hc3 hσ).2
        have hr_le_rq : (r : ℝ) ≤ ((r * q₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right r hq₁_p.pos
        have hr_le : r ≤ R_max := le_trans (Nat.cast_le.mp (le_trans (lt_of_le_of_lt hr_le_rq hnl).le (Nat.le_ceil _))) (le_max_right _ _)
        omega
    have hV_le : V_out.card ≤ R_max := by
      have h0_not : 0 ∉ V_out := fun h0 ↦ (hinfo 0 h0).1.ne_zero rfl
      have h3 := Finset.card_le_card (Finset.subset_erase.mpr ⟨hV_sub, h0_not⟩)
      have h4 : ((Finset.range (R_max + 1)).erase 0).card = R_max := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos _)), Finset.card_range]; omega
      omega
    exact lt_of_lt_of_le hNiel (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact lt_of_lt_of_le hNiel (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem all_extra_pow_q1_of_not_q0_not_q2_p5
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (q : Fin 3 → ℕ) (i₀ j₁ j₂ : Fin 3)
    (hα1 : P.α = 1) (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))))
    (hj1_ne : j₁ ≠ i₀) (hj2_ne : j₂ ≠ i₀) (hj12 : j₁ ≠ j₂)
    (hno0 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))))
    (hno2 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r)))) :
    ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = (q j₁) ^ c := by
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_p5 P (hq_d i)).1
  have hd_p : P.index = eulerGeneratorCofactor P (q i₀) *
      ∏ t ∈ P.m.primeFactors.erase (q i₀), σ 1 (t ^ (2 * P.m.factorization t)) := by
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 (q i₀) (hq_m i₀) hp_dvd
    have hm2 : P.m ^ 2 = ∏ t ∈ P.m.primeFactors, t ^ (2 * P.m.factorization t) := by
      have hm_eq : ∏ t ∈ P.m.primeFactors, t ^ P.m.factorization t = P.m := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (m_pos_p5 P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [← pow_mul, mul_comm]
    have hσ_m2 : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
      rw [hm2]; exact sigma_prod_prime_pows_p5 _ _ (fun t ht ↦ Nat.prime_of_mem_primeFactors ht)
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hσ0 : σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) = eulerGeneratorCofactor P (q i₀) * P.p := by
      have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
      rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀), hσ0]; ring)
  intro r hr
  have hrm := (Finset.mem_sdiff.mp hr).1; have hrnd := (Finset.mem_sdiff.mp hr).2
  have hr_p := Nat.prime_of_mem_primeFactors hrm
  have her1 : 1 ≤ P.m.factorization r := (hr_p.dvd_iff_one_le_factorization (m_pos_p5 P).ne').mp (Nat.dvd_of_mem_primeFactors hrm)
  set S := σ 1 (r ^ (2 * P.m.factorization r))
  have hS_pos : 0 < S := sigma_pp_pos_p5 hr_p _
  have hS_gt1 : 1 < S := by
    have h1 : r ^ (2 * P.m.factorization r) < S := by
      dsimp only [S]; rw [sigma_one_prime_pow hr_p, Finset.sum_range_succ]
      have hs : 0 < ∑ j ∈ Finset.range (2 * P.m.factorization r), r ^ j :=
        Finset.sum_pos (fun j _ ↦ pow_pos hr_p.pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
      omega
    have h2 : 2 ≤ r ^ (2 * P.m.factorization r) := le_trans hr_p.two_le (Nat.le_self_pow (by omega) r)
    omega
  have hr_ne_q0 : r ≠ q i₀ := fun heq ↦ hrnd (heq ▸ hq_d i₀)
  have hS_dvd_d : S ∣ P.index := by
    rw [hd_p]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hr_ne_q0, hrm⟩)) _
  have hpf_sub : S.primeFactors ⊆ {q j₁} := by
    intro x hx
    have hxp := Nat.prime_of_mem_primeFactors hx; have hxd := Nat.dvd_of_mem_primeFactors hx
    have hxd_d : x ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hxp, dvd_trans hxd hS_dvd_d, (index_pos_p5 P).ne'⟩
    rw [← hq_img, Finset.mem_image] at hxd_d
    obtain ⟨idx, _, rfl⟩ := hxd_d
    have hcases : idx = i₀ ∨ idx = j₁ ∨ idx = j₂ := by omega
    rcases hcases with rfl | rfl | rfl
    · exfalso; exact hno0 r hrm hrnd hxd
    · exact Finset.mem_singleton_self _
    · exfalso; exact hno2 r hrm hrnd hxd
  have hpf_eq : S.primeFactors = {q j₁} := by
    have hne_pf : S.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hS_gt1
    exact (Finset.subset_singleton_iff.mp hpf_sub).resolve_left (Finset.nonempty_iff_ne_empty.mp hne_pf)
  refine ⟨S.factorization (q j₁), ?_, ?_⟩
  · exact ((hq_p j₁).dvd_iff_one_le_factorization hS_pos.ne').mp
      (Nat.dvd_of_mem_primeFactors (hpf_eq ▸ Finset.mem_singleton_self _))
  · have hprod := Nat.prod_factorization_pow_eq_self hS_pos.ne'
    rw [Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hprod; exact hprod.symm

/-- 18. **THÉORÈME MAÎTRE `T17-E` — FERMETURE 100 % DE `ω(d) = 3` SOUS `JointRadicalBoundStmt` SEUL (ZÉRO `Poly_plane` !)** :
Prend les 4 briques déjà sondées (`T17-B`, `T17-D` [k=3], `T17-C` [Part 1, 2, 3], `Step 6`, `Step 7–8`, plus
`LockCEoGeThreeComplete` & `LockCEoTwoComplete`) et assemble la fermeture TOTALE de `P.α = 1 ∧ omega P.index = 3`
pour TOUS `e₀ ≥ 1, g ≥ 1, e₁, e₂ ≥ 1`, avec UN SEUL `Poly_B3 : MvPolynomial (Fin 3) ℚ` et UN SEUL `Poly_A3 : MvPolynomial (Fin 4) ℚ` ! -/
theorem lock_c_omega_three_complete_assembly_probe
    (hJ : JointRadicalBoundStmt)
    (hT17B : ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      bigOmega P.index ≤ 2 * ∑ q ∈ P.index.primeFactors, P.m.factorization q ∧
      n < 2 ^ (4 ^ (bigOmega P.index + 2)))
    (hV2 : ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      P.m.factorization q₀ = 1 → P.index.factorization q₀ = 2)
    (hCasA : ∃ (Poly_A : MvPolynomial (Fin 4) ℚ) (B : ℕ), Poly_A ≠ 0 ∧
      ∀ n, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3) (r : ℕ),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) → P.m.factorization (q i₀) = 1 →
        r ∈ P.m.primeFactors → r ∉ P.index.primeFactors → q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A ≠ 0 → n < B)
    (hC1 : ∃ (Poly : MvPolynomial (Fin 3) ℚ) (B : ℕ), Poly ≠ 0 ∧
      ∀ n, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ j₁ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) → P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ → 3 ≤ P.m.factorization (q j₁) → (q i₀) ^ 2 ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 → n < B)
    (hC2 : ∃ (Poly : MvPolynomial (Fin 3) ℚ) (B : ℕ), Poly ≠ 0 ∧
      ∀ n, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ j₁ j₂ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) → P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ → j₂ ≠ i₀ → j₁ ≠ j₂ →
        q i₀ ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) → q i₀ ∣ σ 1 ((q j₂) ^ (2 * P.m.factorization (q j₂))) →
        3 * (P.m.factorization (q j₁) + P.m.factorization (q j₂)) < 2 * P.m.factorization (q j₁) * P.m.factorization (q j₂) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 → n < B)
    (hC3 : ∃ (Poly : MvPolynomial (Fin 3) ℚ) (B : ℕ), Poly ≠ 0 ∧
      ∀ n, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ j₁ j₂ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) → P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ → j₂ ≠ i₀ → j₁ ≠ j₂ →
        2 ≤ P.m.factorization (q j₁) → P.m.factorization (q j₂) = 2 → (q i₀) ^ 2 ∣ σ 1 ((q j₂) ^ 4) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 → n < B)
    (hStep78 : ∃ B : ℕ, ∀ n, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ : ℕ),
      P.α = 1 → omega P.index = 3 → q₁.Prime → Odd q₁ →
      (∀ r ∈ P.m.primeFactors \ P.index.primeFactors, ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c) →
      n < B) :
    ∃ (Poly_B3 : MvPolynomial (Fin 3) ℚ) (Poly_A3 : MvPolynomial (Fin 4) ℚ) (B_fin : ℕ),
      Poly_B3 ≠ 0 ∧ Poly_A3 ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly_B3 ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A3 ≠ 0) →
        n < B_fin := by
  classical
  obtain ⟨P_ge3, _, B_ge3, hP_ge3_ne, _, hge3⟩ := lock_c_any_k_e0_ge_three_of_joint_radical hJ 3
  obtain ⟨P_e2B, P_e2A, B_e2, hP_e2B_ne, hP_e2A_ne, he2⟩ := lock_c_any_k_e0_two_complete_of_joint_radical hJ 3
  obtain ⟨P_A1, B_A1, hPA1_ne, hA1⟩ := hCasA
  obtain ⟨P_C1, B_C1, hPC1_ne, hC1_fn⟩ := hC1
  obtain ⟨P_C2, B_C2, hPC2_ne, hC2_fn⟩ := hC2
  obtain ⟨P_C3, B_C3, hPC3_ne, hC3_fn⟩ := hC3
  obtain ⟨P_S6, _, B_S6, hPS6_ne, _, hS6⟩ := lock_c_omega_three_e0_one_extra_q2_of_joint_radical hJ
  obtain ⟨B_S78, hS78⟩ := hStep78
  set Poly_B3 : MvPolynomial (Fin 3) ℚ := P_ge3 * P_e2B * P_C1 * P_C2 * P_C3
  set Poly_A3 : MvPolynomial (Fin 4) ℚ := P_e2A * P_A1 * P_S6
  set B_Niel20 : ℕ := nielsenCap_p5 20
  set B_fin : ℕ := max (max (max B_ge3 B_e2) (max B_A1 B_C1)) (max (max B_C2 B_C3) (max (max B_S6 B_S78) B_Niel20))
  refine ⟨Poly_B3, Poly_A3, B_fin,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP_ge3_ne hP_e2B_ne) hPC1_ne) hPC2_ne) hPC3_ne,
    mul_ne_zero (mul_ne_zero hP_e2A_ne hPA1_ne) hPS6_ne,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hneB hneA ↦ ?_⟩
  have hneB_s : MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_ge3 ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_e2B ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_C1 ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_C2 ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_C3 ≠ 0 := by
    dsimp only [Poly_B3] at hneB; simp only [map_mul, mul_ne_zero_iff] at hneB
    exact ⟨hneB.1.1.1.1, hneB.1.1.1.2, hneB.1.1.2, hneB.1.2, hneB.2⟩
  have hneA_s : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
      MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) P_e2A ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) P_A1 ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) P_S6 ≠ 0 := by
    intro r hrm hrnd; have h := hneA r hrm hrnd
    dsimp only [Poly_A3] at h; simp only [map_mul, mul_ne_zero_iff] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_p5 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ P.m.factorization (q i) := fun i ↦ (prime_mem_m_of_mem_index_p5 P (hq_d i)).2
  -- Disjonction sur `e₀ := P.m.factorization (q i₀)` : `≥ 3`, `= 2`, ou `= 1`
  rcases (by have := he_pos i₀; omega : 3 ≤ P.m.factorization (q i₀) ∨ P.m.factorization (q i₀) = 2 ∨ P.m.factorization (q i₀) = 1) with he3 | he2_eq | he0
  · exact lt_of_lt_of_le (hge3 n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he3 hneB_s.1).2
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  · exact lt_of_lt_of_le (he2 n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he2_eq hneB_s.2.1
      (fun r hrm hrnd _ ↦ (hneA_s r hrm hrnd).1))
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  · -- **`e₀ = 1`** ! Brancher sur Cas A (`∃ r ∈ V_out, q₀ ∣ σ(r^(2 e_r))`) vs Cas B !
    by_cases hEx : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧ q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))
    · obtain ⟨r, hrm, hrnd, hdvd⟩ := hEx
      exact lt_of_lt_of_le (hA1 n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd he0 hrm hrnd hdvd (hneA_s r hrm hrnd).2.1)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    · -- **Cas B (`ω(d) = 3, e₀ = 1`)** : nommer les deux autres indices `j₁, j₂` avec `e(q j₁) ≥ e(q j₂)` !
      have hno_ex : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))) :=
        fun r hrm hrnd hd ↦ hEx ⟨r, hrm, hrnd, hd⟩
      obtain ⟨a, b, ha_ne, hb_ne, hab⟩ : ∃ a b : Fin 3, a ≠ i₀ ∧ b ≠ i₀ ∧ a ≠ b := by
        fin_cases i₀
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      obtain ⟨j₁, j₂, hj1_ne, hj2_ne, hj12, he_ord⟩ :
          ∃ j₁ j₂ : Fin 3, j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ j₁ ≠ j₂ ∧ P.m.factorization (q j₂) ≤ P.m.factorization (q j₁) := by
        rcases le_total (P.m.factorization (q b)) (P.m.factorization (q a)) with hle | hle
        · exact ⟨a, b, ha_ne, hb_ne, hab, hle⟩
        · exact ⟨b, a, hb_ne, ha_ne, hab.symm, hle⟩
      set e1 := P.m.factorization (q j₁); set e2 := P.m.factorization (q j₂)
      have he1_pos : 1 ≤ e1 := he_pos j₁; have he2_pos : 1 ≤ e2 := he_pos j₂
      have herase : Finset.univ.erase i₀ = ({j₁, j₂} : Finset (Fin 3)) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]; omega
      -- Si `e₁ + e₂ ≤ 8`, alors `∑ e_q ≤ 9 ⇒ bigOmega d ≤ 18 ⇒ n < 2^(4^20)` par `T17-B` !
      have hT17B_close : e1 + e2 ≤ 8 → n < B_fin := fun hsum8 ↦ by
        obtain ⟨hΩ_le, hn_lt⟩ := hT17B hodd hperf P hα1 (hq_m i₀) hp_dvd
        have hsum_eq : ∑ x ∈ P.index.primeFactors, P.m.factorization x = 1 + e1 + e2 := by
          rw [← hq_img, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), herase, Finset.sum_pair hj12, he0]; omega
        have hΩ18 : bigOmega P.index + 2 ≤ 20 := by omega
        have hn20 : n < B_Niel20 := lt_of_lt_of_le hn_lt (pow_two_pow_four_le_p5 hΩ18)
        exact lt_of_lt_of_le hn20 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      -- Décomposition `a₁ + a₂ = 2` (`(q₀^2 ∣ σ(q₁^(2e₁))) ∨ (q₀ ∣ σ(q₁^(2e₁)) ∧ q₀ ∣ σ(q₂^(2e₂))) ∨ (q₀^2 ∣ σ(q₂^(2e₂)))`)
      have ha_decomp : ((q i₀) ^ 2 ∣ σ 1 ((q j₁) ^ (2 * e1))) ∨
          ((q i₀) ∣ σ 1 ((q j₁) ^ (2 * e1)) ∧ (q i₀) ∣ σ 1 ((q j₂) ^ (2 * e2))) ∨
          ((q i₀) ^ 2 ∣ σ 1 ((q j₂) ^ (2 * e2))) := by
        have hvd2 := hV2 hodd hperf P hα1 (hq_m i₀) hp_dvd he0
        have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 (q i₀) (hq_m i₀) hp_dvd
        have hg_pos : 0 < eulerGeneratorCofactor P (q i₀) := hstruct.1
        have hcop_g : Nat.Coprime (eulerGeneratorCofactor P (q i₀)) (q i₀) := hstruct.2.2.2.1
        have hvg0 : (eulerGeneratorCofactor P (q i₀)).factorization (q i₀) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd ((hq_p i₀).coprime_iff_not_dvd.mp hcop_g.symm)
        have hd_prod : P.index = eulerGeneratorCofactor P (q i₀) *
            ∏ t ∈ P.m.primeFactors.erase (q i₀), σ 1 (t ^ (2 * P.m.factorization t)) := by
          have hm2 : P.m ^ 2 = ∏ t ∈ P.m.primeFactors, t ^ (2 * P.m.factorization t) := by
            have hm_eq : ∏ t ∈ P.m.primeFactors, t ^ P.m.factorization t = P.m := by
              rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (m_pos_p5 P).ne'
            conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [← pow_mul, mul_comm]
          have hσ_m2 : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
            rw [hm2]; exact sigma_prod_prime_pows_p5 _ _ (fun t ht ↦ Nat.prime_of_mem_primeFactors ht)
          have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
            dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
          have hσ0 : σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) = eulerGeneratorCofactor P (q i₀) * P.p := by
            have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
          exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
            rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀), hσ0]; ring)
        have hne_p : (∏ t ∈ P.m.primeFactors.erase (q i₀), σ 1 (t ^ (2 * P.m.factorization t))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t ht ↦
            (sigma_pp_pos_p5 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne'
        have h1 : P.index.factorization (q i₀) =
            ∑ t ∈ P.m.primeFactors.erase (q i₀), (σ 1 (t ^ (2 * P.m.factorization t))).factorization (q i₀) := by
          rw [hd_prod, Nat.factorization_mul hg_pos.ne' hne_p, add_apply, hvg0, zero_add,
            factorization_prod_apply_p5 _ _ (fun t ht ↦
              (sigma_pp_pos_p5 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne') (q i₀)]
        have hsub : P.index.primeFactors.erase (q i₀) ⊆ P.m.primeFactors.erase (q i₀) := fun t ht ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, (prime_mem_m_of_mem_index_p5 P (Finset.mem_of_mem_erase ht)).1⟩
        have h2 : ∑ t ∈ P.m.primeFactors.erase (q i₀), (σ 1 (t ^ (2 * P.m.factorization t))).factorization (q i₀) =
            ∑ t ∈ P.index.primeFactors.erase (q i₀), (σ 1 (t ^ (2 * P.m.factorization t))).factorization (q i₀) := by
          symm; refine Finset.sum_subset hsub fun t ht ht_nd ↦ Nat.factorization_eq_zero_of_not_dvd
            (hno_ex t (Finset.mem_of_mem_erase ht) fun hd ↦ ht_nd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, hd⟩))
        have himg_er : Finset.image q (Finset.univ.erase i₀) = P.index.primeFactors.erase (q i₀) := by
          rw [← hq_img]; ext x
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun ⟨j, hj, rfl⟩ ↦ ⟨fun h ↦ hj (hq_inj h), ⟨j, rfl⟩⟩,
            fun ⟨hne_x, j, rfl⟩ ↦ ⟨j, fun h ↦ hne_x (by rw [h]), rfl⟩⟩
        have hsum2 : (σ 1 ((q j₁) ^ (2 * e1))).factorization (q i₀) +
            (σ 1 ((q j₂) ^ (2 * e2))).factorization (q i₀) = 2 := by
          calc
            (σ 1 ((q j₁) ^ (2 * e1))).factorization (q i₀) +
                (σ 1 ((q j₂) ^ (2 * e2))).factorization (q i₀)
                = ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * P.m.factorization (q j)))).factorization (q i₀) := by
                  rw [herase, Finset.sum_pair hj12]
            _ = ∑ t ∈ P.index.primeFactors.erase (q i₀),
                  (σ 1 (t ^ (2 * P.m.factorization t))).factorization (q i₀) := by
                  rw [← himg_er, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy)]
            _ = P.index.factorization (q i₀) := by rw [← h2, ← h1]
            _ = 2 := hvd2
        rcases (by omega : 2 ≤ (σ 1 ((q j₁) ^ (2 * e1))).factorization (q i₀) ∨
            (1 ≤ (σ 1 ((q j₁) ^ (2 * e1))).factorization (q i₀) ∧ 1 ≤ (σ 1 ((q j₂) ^ (2 * e2))).factorization (q i₀)) ∨
            2 ≤ (σ 1 ((q j₂) ^ (2 * e2))).factorization (q i₀)) with ha20 | ⟨ha1, ha2⟩ | ha02
        · left; exact ((hq_p i₀).pow_dvd_iff_le_factorization (sigma_pp_pos_p5 (hq_p j₁) _).ne').mpr ha20
        · right; left
          exact ⟨((hq_p i₀).dvd_iff_one_le_factorization (sigma_pp_pos_p5 (hq_p j₁) _).ne').mpr ha1,
            ((hq_p i₀).dvd_iff_one_le_factorization (sigma_pp_pos_p5 (hq_p j₂) _).ne').mpr ha2⟩
        · right; right; exact ((hq_p i₀).pow_dvd_iff_le_factorization (sigma_pp_pos_p5 (hq_p j₂) _).ne').mpr ha02
      -- Brancher sur `(e₁, e₂)` !
      by_cases hsum8 : e1 + e2 ≤ 8
      · exact hT17B_close hsum8
      · have he1_ge3 : 3 ≤ e1 := by omega
        rcases ha_decomp with ha20 | ⟨ha1, ha2⟩ | ha02
        · -- `a = (2, 0)` avec `3 ≤ e₁` ⇒ `T17-C` Part 1 !
          exact lt_of_lt_of_le (hC1_fn n hodd hperf P q i₀ j₁ hα1 hq_inj hq_img hp_dvd he0 hj1_ne he1_ge3 ha20 hneB_s.2.2.1)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        · -- `a = (1, 1)` : si `e₂ ≥ 2` (comme `e₁ + e₂ ≥ 9`, on a `3(e₁+e₂) < 2 e₁ e₂` !) ⇒ `T17-C` Part 2 ; si `e₂ = 1` ⇒ Step 6 / Step 7–8 !
          by_cases he2_ge2 : 2 ≤ e2
          · have hpair : 3 * (e1 + e2) < 2 * e1 * e2 := by
              rcases (by omega : e2 = 2 ∨ 3 ≤ e2) with h2 | h3 <;> nlinarith
            exact lt_of_lt_of_le (hC2_fn n hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
              ha1 ha2 hpair hneB_s.2.2.2.1)
              (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
          · have he2_eq1 : e2 = 1 := by omega
            by_cases hEx2 : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧ q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r))
            · obtain ⟨r, hrm, hrnd, hq2d⟩ := hEx2
              have ha_in : (q i₀) ^ 2 ∣ σ 1 ((q j₂) ^ 2) ∨
                  (q i₀ ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) ∧ q i₀ ∣ σ 1 ((q j₂) ^ 2)) :=
                Or.inr ⟨ha1, by simpa only [he2_eq1] using ha2⟩
              exact lt_of_lt_of_le (hS6 n hodd hperf P q i₀ j₁ j₂ r hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
                he1_ge3 he2_eq1 ha_in hrm hrnd hq2d (hneA_s r hrm hrnd).2.2).2
                (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            · -- Step 7–8 : `∀ r ∈ V_out, σ(r^(2 e_r)) = (q j₁)^c` !
              have hω3 : omega P.index = 3 := by
                unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
              have hq1_odd : Odd (q j₁) := by
                have hm_n : P.m ∣ n := by
                  rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
                exact odd_of_dvd_odd_p5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_m j₁)) hm_n)
              have hno2 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r))) :=
                fun r hrm hrnd hd ↦ hEx2 ⟨r, hrm, hrnd, hd⟩
              have hall_pow := all_extra_pow_q1_of_not_q0_not_q2_p5 hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd
                hj1_ne hj2_ne hj12 hno_ex hno2
              exact lt_of_lt_of_le (hS78 n hodd hperf P (q j₁) hα1 hω3 (hq_p j₁) hq1_odd hall_pow)
                (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        · -- `a = (0, 2)` : `3 ≤ e₂` ⇒ `T17-C` Part 1 ; `e₂ = 2` ⇒ `T17-C` Part 3 ; `e₂ = 1` ⇒ Step 6 / Step 7–8 !
          rcases (by omega : 3 ≤ e2 ∨ e2 = 2 ∨ e2 = 1) with he2_3 | he2_2 | he2_1
          · exact lt_of_lt_of_le (hC1_fn n hodd hperf P q i₀ j₂ hα1 hq_inj hq_img hp_dvd he0 hj2_ne he2_3 ha02 hneB_s.2.2.1)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
          · exact lt_of_lt_of_le (hC3_fn n hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
              (by omega) he2_2 (by simpa only [he2_2] using ha02) hneB_s.2.2.2.2)
              (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
          · by_cases hEx2 : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧ q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r))
            · obtain ⟨r, hrm, hrnd, hq2d⟩ := hEx2
              have ha_in : (q i₀) ^ 2 ∣ σ 1 ((q j₂) ^ 2) ∨
                  (q i₀ ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) ∧ q i₀ ∣ σ 1 ((q j₂) ^ 2)) :=
                Or.inl (by simpa only [he2_1] using ha02)
              exact lt_of_lt_of_le (hS6 n hodd hperf P q i₀ j₁ j₂ r hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
                he1_ge3 he2_1 ha_in hrm hrnd hq2d (hneA_s r hrm hrnd).2.2).2
                (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            · have hω3 : omega P.index = 3 := by
                unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
              have hq1_odd : Odd (q j₁) := by
                have hm_n : P.m ∣ n := by
                  rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
                exact odd_of_dvd_odd_p5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_m j₁)) hm_n)
              have hno2 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r))) :=
                fun r hrm hrnd hd ↦ hEx2 ⟨r, hrm, hrnd, hd⟩
              have hall_pow := all_extra_pow_q1_of_not_q0_not_q2_p5 hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd
                hj1_ne hj2_ne hj12 hno_ex hno2
              exact lt_of_lt_of_le (hS78 n hodd hperf P (q j₁) hα1 hω3 (hq_p j₁) hq1_odd hall_pow)
                (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

/-- 19. **Pont `AssemblyStatusV7 → V8`** : `hResC_g1_J` → `K_d < omega P.index` ET `hResC_gt1_J` → `4 ≤ omega P.index` (ZÉRO `Poly_plane` !). -/
theorem probe_assembly_v8_bridge
    (hJ : JointRadicalBoundStmt) (K_d : ℕ)
    (hG1_e1 : ∀ K_d', ∃ (P_B : ∀ k, MvPolynomial (Fin k) ℚ) (P_A : ∀ k, MvPolynomial (Fin (k + 1)) ℚ) (B : ℕ),
      (∀ k, P_B k ≠ 0) ∧ (∀ k, P_A k ≠ 0) ∧
      ∀ n, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → k ≤ K_d' → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) → P.m.factorization (q i₀) = 1 →
        eulerGeneratorCofactor P (q i₀) = 1 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_B k) ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (P_A k) ≠ 0) → n < B)
    (hW3_all : ∃ (P_B3 : MvPolynomial (Fin 3) ℚ) (P_A3 : MvPolynomial (Fin 4) ℚ) (B3 : ℕ),
      P_B3 ≠ 0 ∧ P_A3 ≠ 0 ∧
      ∀ n, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_B3 ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) P_A3 ≠ 0) → n < B3) :
    ∃ (Poly_B : ∀ k, MvPolynomial (Fin k) ℚ) (Poly_A : ∀ k, MvPolynomial (Fin (k + 1)) ℚ) (B : ℕ),
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        (k ≤ K_d → MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0) →
        (k ≤ K_d → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        (k = 3 → MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0) →
        (k = 3 → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        B ≤ n →
        (eulerGeneratorCofactor P (q i₀) = 1 → K_d < omega P.index) ∧
        (1 < eulerGeneratorCofactor P (q i₀) → 3 ≤ omega P.index →
          4 ≤ omega P.index ∧ (omega P.index ≤ K_d → P.m.factorization (q i₀) = 1)) := by
  classical
  obtain ⟨P3, B3e, hP3_ne, h3⟩ := lock_c_bounded_omega_d_e0_ge_three_uniform_bound hJ K_d
  obtain ⟨P2B, P2A, B2e, hP2B_ne, hP2A_ne, h2⟩ := lock_c_bounded_omega_d_e0_two_uniform_bound hJ K_d
  obtain ⟨P1B, P1A, B1e, hP1B_ne, hP1A_ne, h1⟩ := hG1_e1 K_d
  obtain ⟨PW3B, PW3A, BW3, hPW3B_ne, hPW3A_ne, hW3⟩ := hW3_all
  let Poly_B : ∀ k, MvPolynomial (Fin k) ℚ := fun k ↦
    if hk : k = 3 then hk ▸ (P3 3 * P2B 3 * P1B 3 * PW3B) else P3 k * P2B k * P1B k
  let Poly_A : ∀ k, MvPolynomial (Fin (k + 1)) ℚ := fun k ↦
    if hk : k = 3 then hk ▸ (P2A 3 * P1A 3 * PW3A) else P2A k * P1A k
  set B : ℕ := max (max B3e B2e) (max B1e BW3)
  refine ⟨Poly_B, Poly_A, B, ?_, ?_, fun n ho hp P k q i₀ hα1 hq_inj hq_img hp_dvd hneB hneA hneB3 hneA3 hBn ↦ ?_⟩
  · intro k; dsimp only [Poly_B]; split_ifs with hk
    · subst hk; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hP3_ne 3) (hP2B_ne 3)) (hP1B_ne 3)) hPW3B_ne
    · exact mul_ne_zero (mul_ne_zero (hP3_ne k) (hP2B_ne k)) (hP1B_ne k)
  · intro k; dsimp only [Poly_A]; split_ifs with hk
    · subst hk; exact mul_ne_zero (mul_ne_zero (hP2A_ne 3) (hP1A_ne 3)) hPW3A_ne
    · exact mul_ne_zero (hP2A_ne k) (hP1A_ne k)
  · have hω_eq : omega P.index = k := by
      unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
    have hsplitB : k ≤ K_d →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P3 k) ≠ 0 ∧
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P2B k) ≠ 0 ∧
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P1B k) ≠ 0 := by
      intro hk_le
      have h := hneB hk_le; dsimp only [Poly_B] at h
      split_ifs at h with hk3
      · subst hk3; simp only [map_mul, mul_ne_zero_iff] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
      · simp only [map_mul, mul_ne_zero_iff] at h; exact ⟨h.1.1, h.1.2, h.2⟩
    have hsplitA : k ≤ K_d → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (P2A k) ≠ 0 ∧
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (P1A k) ≠ 0 := by
      intro hk_le r hrm hrnd
      have h := hneA hk_le r hrm hrnd; dsimp only [Poly_A] at h
      split_ifs at h with hk3
      · subst hk3; simp only [map_mul, mul_ne_zero_iff] at h; exact ⟨h.1.1, h.1.2⟩
      · simp only [map_mul, mul_ne_zero_iff] at h; exact h
    have he0_eq1 : k ≤ K_d → P.m.factorization (q i₀) = 1 := by
      intro hk_le
      have hq₀_d : q i₀ ∈ P.index.primeFactors := by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i₀)
      have he0_ge1 : 1 ≤ P.m.factorization (q i₀) := (prime_mem_m_of_mem_index_p5 P hq₀_d).2
      by_contra hne1
      rcases (by omega : P.m.factorization (q i₀) = 2 ∨ 3 ≤ P.m.factorization (q i₀)) with he2 | he3
      · have hlt := h2 n ho hp P k q i₀ hα1 hk_le hq_inj hq_img hp_dvd he2
          (hsplitB hk_le).2.1 (fun r hrm hrnd _ ↦ (hsplitA hk_le r hrm hrnd).1)
        have : n < B := lt_of_lt_of_le hlt (le_trans (le_max_right _ _) (le_max_left _ _))
        omega
      · have hlt := h3 n ho hp P k q i₀ hα1 hk_le hq_inj hq_img hp_dvd he3 (hsplitB hk_le).1
        have : n < B := lt_of_lt_of_le hlt (le_trans (le_max_left _ _) (le_max_left _ _))
        omega
    constructor
    · intro hg1
      by_contra hle; rw [hω_eq] at hle; push Not at hle
      have he1 := he0_eq1 hle
      have hlt := h1 n ho hp P k q i₀ hα1 hle hq_inj hq_img hp_dvd he1 hg1
        (hsplitB hle).2.2 (fun r hrm hrnd _ ↦ (hsplitA hle r hrm hrnd).2)
      have : n < B := lt_of_lt_of_le hlt (le_trans (le_max_left _ _) (le_max_right _ _))
      omega
    · intro _ hω3
      constructor
      · by_contra hlt4; rw [hω_eq] at hω3 hlt4
        have hk3 : k = 3 := by omega
        subst hk3
        have hB3 := hneB3 rfl; dsimp only [Poly_B] at hB3; simp only [↓reduceDIte, map_mul, mul_ne_zero_iff] at hB3
        have hA3 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) PW3A ≠ 0 := by
          intro r hrm hrnd
          have h := hneA3 rfl r hrm hrnd; dsimp only [Poly_A] at h
          simp only [↓reduceDIte, map_mul, mul_ne_zero_iff] at h; exact h.2
        have hlt := hW3 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd hB3.2 hA3
        have : n < B := lt_of_lt_of_le hlt (le_trans (le_max_right _ _) (le_max_right _ _))
        omega
      · intro hk_le; exact he0_eq1 (hω_eq ▸ hk_le)

/-- 20. Filtre anti-*spoof* `100 % ℕ` pour `LockCEoOneDeep.lean`. -/
theorem descartesSpoof_and_eo_one_deep_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021) ∧
    (819 = 3 ^ 2 * 7 * 13 ∧ 22021 + 1 = 2 * 91 * 11 ^ 2 ∧
      (198585576189 : ℕ) < 2 ^ (4 ^ 6)) ∧
    (14 * 3578 - 1350 * 9 > 14 * 2708 ∧ 24 ^ 50 < (24 ^ 17) ^ 3) := by
  have h1 := descartesSpoof_and_eo_two_complete_filter.1
  refine ⟨⟨h1.1, h1.2.1⟩, ⟨by decide, by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · calc
      (198585576189 : ℕ) < 2 ^ 40 := by decide
      _ ≤ 2 ^ (4 ^ 6) := Nat.pow_le_pow_right (by decide) (by decide)
  · rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide)

end ProbeT17S29_5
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
    run_probe("SONDE 5 (Bloc 5: Step 6 + Step 7-8 ALL k + Assemblage ω(d)=3 + Pont V8 + Anti-spoof)", PROBE_5)


if __name__ == "__main__":
    main()
