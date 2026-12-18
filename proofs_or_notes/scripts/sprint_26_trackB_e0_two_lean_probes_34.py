#!/usr/bin/env python3
"""
Sprint 26 (Cycle 52) — Track B (`T15a` — `LockCEoTwoComplete.lean`) :
Sondes Lean `v4.37.0` LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`) :
  - SONDE 3 (Bloc 3) : Cas B unifié `Fin k` à `N = 336` (B.0 + B.1 + B.2 + B.3.b [astuce g³] + B.3.c [3F-Mod]),
                       réutilisant `lock_c_mixed_eq2_jrb_pow2N_master` et `alpha_one_eq1_cofactor_abc_bound`
                       de `Strategy.Proofs.LockCEoGeThreeComplete`.
  - SONDE 4 (Bloc 4) : Assemblage complet `lock_c_any_k_e0_two_complete_of_joint_radical`,
                       enveloppe uniforme `lock_c_bounded_omega_d_e0_two_uniform_bound` (`k ≤ K_d`),
                       et compatibilité de signature `AssemblyStatusV6` → `V7` (plafond abaissé à `e₀ = 1` !).
"""

from __future__ import annotations

import subprocess
import sys
import time


PROBE_3 = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoGeThreeComplete

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Probe3

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem m_pos_p3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_p3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_p3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_p3 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prime_mem_m_of_mem_index_p3 {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_p3 P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_p3 P).ne').mp hq_m⟩

private theorem bound_n_of_rad_bound_p3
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

private theorem q0_lt_two_mul_qj_pow_p3 {q₀ qj ej : ℕ} (hqj : qj.Prime)
    (hdvd : q₀ ∣ σ 1 (qj ^ (2 * ej))) : q₀ < 2 * qj ^ (2 * ej) := by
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
  exact lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_p3 hqj (2 * ej)) hdvd) hσ_lt

private theorem factorization_prod_apply_p3 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply,
      Finset.sum_empty]
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Nat.factorization_mul hfa hprod_ne, add_apply,
      Finset.sum_insert ha, ih hfs]

private theorem sigma_prod_prime_pows_p3 (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    σ 1 (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, σ 1 (p ^ e p) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact ArithmeticFunction.isMultiplicative_sigma.1
  | @insert a s ha ih =>
    have hap : a.Prime := hs a (Finset.mem_insert_self a s)
    have hsp : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact ((Nat.coprime_primes hap (hsp p hp)).mpr (fun heq ↦ ha (heq ▸ hp))).pow _ _
    rw [Finset.prod_insert ha, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      Finset.prod_insert ha, ih hsp]

private theorem not_twentyfive_dvd_phi5_p3 (x : ℕ) : ¬ (25 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  intro hdvd
  have hmod : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 25 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hr : x % 25 < 25 := Nat.mod_lt x (by decide)
  have hcong : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ≡
      (x % 25) ^ 4 + (x % 25) ^ 3 + (x % 25) ^ 2 + (x % 25) + 1 [MOD 25] := by
    have hx : x ≡ x % 25 [MOD 25] := (Nat.mod_modEq x 25).symm
    exact ((((hx.pow 4).add (hx.pow 3)).add (hx.pow 2)).add hx).add_right 1
  have h0 : ((x % 25) ^ 4 + (x % 25) ^ 3 + (x % 25) ^ 2 + (x % 25) + 1) % 25 = 0 := by
    rw [← hcong]; exact hmod
  have hne : ∀ r : Fin 25, (r.1 ^ 4 + r.1 ^ 3 + r.1 ^ 2 + r.1 + 1) % 25 ≠ 0 := by decide
  exact hne ⟨x % 25, hr⟩ h0

private theorem phi5_lt_two_pow4_p3 {t : ℕ} (ht : 2 ≤ t) :
    t ^ 4 + t ^ 3 + t ^ 2 + t + 1 < 2 * t ^ 4 := by
  have h1 : t ^ 2 ≥ 2 * t := by nlinarith
  have h2 : t ^ 3 ≥ 2 * t ^ 2 := by nlinarith
  have h3 : t ^ 4 ≥ 2 * t ^ 3 := by nlinarith
  omega

private theorem prime_mod_bound_p3
    {q₀ qj t a : ℕ} (hqj : qj.Prime) (hqj_ne5 : qj ≠ 5)
    (hqj_phi5 : qj ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
    (hphi3 : qj ^ 2 + qj + 1 = t * q₀ ^ a) (ha : a = 1 ∨ a = 2) :
    q₀ ^ (4 * a) < 32 * qj ^ 7 := by
  have hqj2 : 2 ≤ qj := hqj.two_le
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [zero_mul] at hphi3; nlinarith
    · exact hpos
  have hq0_pos : 0 < q₀ := by
    rcases Nat.eq_zero_or_pos q₀ with rfl | hpos
    · rcases ha with rfl | rfl <;> norm_num at hphi3
    · exact hpos
  have hq0_ne1 : ¬ (q₀ ≡ 1 [MOD qj]) := by
    intro h1
    have h5 : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ≡ 5 [MOD qj] := by
      have hsum := ((((h1.pow 4).add (h1.pow 3)).add (h1.pow 2)).add h1).add_right 1
      simpa only [show 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 = 5 by decide] using hsum
    have hqj_dvd5 : qj ∣ 5 :=
      Nat.dvd_iff_mod_eq_zero.mpr (by rw [← h5]; exact Nat.dvd_iff_mod_eq_zero.mp hqj_phi5)
    have h5p : Nat.Prime 5 := by decide
    exact hqj_ne5 ((h5p.eq_one_or_self_of_dvd qj hqj_dvd5).resolve_left hqj.ne_one)
  have hq0_pow5 : q₀ ^ 5 ≡ 1 [MOD qj] := by
    have hmul : qj ∣ (q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) := dvd_mul_of_dvd_right hqj_phi5 _
    have hid : (q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) + 1 = q₀ ^ 5 := by
      zify [show 1 ≤ q₀ by omega]; ring
    exact Nat.modEq_iff_dvd.mpr (by
      rcases hmul with ⟨k, hk⟩
      exact ⟨-(k : ℤ), by zify [← hid, hk]; ring⟩)
  have hq0_powa_ne1 : ¬ (q₀ ^ a ≡ 1 [MOD qj]) := by
    rcases ha with rfl | rfl
    · simpa only [pow_one] using hq0_ne1
    · intro h2
      have h4 : q₀ ^ 4 ≡ 1 [MOD qj] := by
        simpa only [← pow_mul, show 2 * 2 = 4 by decide, one_pow] using h2.pow 2
      have h5 : q₀ ^ 5 ≡ q₀ [MOD qj] := by
        simpa only [show q₀ ^ 5 = q₀ ^ 4 * q₀ by ring, one_mul] using h4.mul_right q₀
      exact hq0_ne1 (h5.symm.trans hq0_pow5)
  have htq_mod : t * q₀ ^ a ≡ 1 [MOD qj] := by
    rw [← hphi3]
    exact Nat.modEq_iff_dvd.mpr ⟨-((qj + 1 : ℕ) : ℤ), by push_cast; ring⟩
  have ht_ne1 : ¬ (t ≡ 1 [MOD qj]) := by
    intro ht1
    have h1 : q₀ ^ a ≡ t * q₀ ^ a [MOD qj] := by
      simpa only [one_mul] using ht1.symm.mul_right (q₀ ^ a)
    exact hq0_powa_ne1 (h1.trans htq_mod)
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    exact ht_ne1 (ht1 ▸ Nat.ModEq.rfl)
  have ht_pow5 : t ^ 5 ≡ 1 [MOD qj] := by
    have hpow5 : (t * q₀ ^ a) ^ 5 ≡ 1 [MOD qj] := by simpa only [one_pow] using htq_mod.pow 5
    have hq5a : (q₀ ^ a) ^ 5 ≡ 1 [MOD qj] := by
      rw [← pow_mul, mul_comm, pow_mul]; simpa only [one_pow] using hq0_pow5.pow a
    have h1 : t ^ 5 ≡ t ^ 5 * (q₀ ^ a) ^ 5 [MOD qj] := by
      simpa only [mul_one] using hq5a.symm.mul_left (t ^ 5)
    rw [← mul_pow] at h1; exact h1.trans hpow5
  have hqj_dvd_t5 : qj ∣ (t - 1) * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) := by
    have hid : (t - 1) * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) + 1 = t ^ 5 := by
      zify [show 1 ≤ t by omega]; ring
    have hsub : qj ∣ t ^ 5 - 1 := by
      have h1le : 1 ≤ t ^ 5 := one_le_pow₀ (by omega)
      exact Nat.dvd_iff_mod_eq_zero.mpr (by
        rcases Nat.modEq_iff_dvd.mp ht_pow5.symm with ⟨k, hk⟩
        have h1z : (1 : ℤ) ≤ ((t ^ 5 : ℕ) : ℤ) := by exact_mod_cast h1le
        have hqj_zpos : (0 : ℤ) < (qj : ℤ) := by omega
        have hsub_nn : (0 : ℤ) ≤ ((t ^ 5 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by push_cast at h1z ⊢; linarith
        have hk_nn : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ hsub_nn) hqj_zpos
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nn
        have hnat : t ^ 5 - 1 = qj * m := by omega
        rw [hnat, Nat.mul_mod_right])
    rwa [show t ^ 5 - 1 = (t - 1) * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) by omega] at hsub
  have hqj_ndvd_t1 : ¬ (qj ∣ t - 1) := fun hd ↦ ht_ne1 (by
    rcases hd with ⟨m, hm⟩
    exact Nat.modEq_iff_dvd.mpr ⟨-(m : ℤ), by zify [show 1 ≤ t by omega] at hm ⊢; linarith⟩)
  have hqj_dvd_phi5t : qj ∣ t ^ 4 + t ^ 3 + t ^ 2 + t + 1 :=
    (hqj.dvd_mul.mp hqj_dvd_t5).resolve_left hqj_ndvd_t1
  have hqj_lt_2t4 : qj < 2 * t ^ 4 :=
    lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hqj_dvd_phi5t) (phi5_lt_two_pow4_p3 ht_ge2)
  have htq_lt : t * q₀ ^ a < 2 * qj ^ 2 := by nlinarith
  have hpow4 : (t * q₀ ^ a) ^ 4 < (2 * qj ^ 2) ^ 4 := Nat.pow_lt_pow_left htq_lt (by decide)
  have hineq_mul : qj * q₀ ^ (4 * a) < qj * (32 * qj ^ 7) := by
    have h1 : qj * q₀ ^ (4 * a) < (2 * t ^ 4) * q₀ ^ (4 * a) :=
      Nat.mul_lt_mul_of_pos_right hqj_lt_2t4 (pow_pos hq0_pos _)
    have h2 : (2 * t ^ 4) * q₀ ^ (4 * a) = 2 * (t * q₀ ^ a) ^ 4 := by
      rw [mul_pow, ← pow_mul, mul_comm a 4]; ring
    have h3 : 2 * (t * q₀ ^ a) ^ 4 < 2 * (2 * qj ^ 2) ^ 4 :=
      Nat.mul_lt_mul_of_pos_left hpow4 (by decide)
    have h4 : 2 * (2 * qj ^ 2) ^ 4 = qj * (32 * qj ^ 7) := by ring
    exact lt_trans (h2 ▸ h1) (h4 ▸ h3)
  exact Nat.lt_of_mul_lt_mul_left hineq_mul

private theorem q0_cube_lt_two_mul_g_p3
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 2) (hvd : P.index.factorization q₀ = 1) :
    q₀ ^ 3 < 2 * eulerGeneratorCofactor P q₀ := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := by
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    exact odd_of_dvd_odd_p3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hvd_sum : P.s.factorization q₀ + 2 * P.u.factorization q₀ = 1 := by
    have h := hvd; dsimp only [OddPerfectParams.index] at h
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul] at h
    exact h
  have hvm_sum : P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ = 2 := by
    have h := he0; dsimp only [OddPerfectParams.m] at h
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at h
    exact h
  have hq_dvd_s : q₀ ∣ P.s := (hq₀_p.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)
  have hq_dvd_v : q₀ ∣ P.v := (hq₀_p.dvd_iff_one_le_factorization P.hv_pos.ne').mpr (by omega)
  have hq3_dvd_p1 : q₀ ^ 3 ∣ P.p + 1 := by
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        add_comm] using h
    rw [hp1, show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring,
      show q₀ ^ 3 = q₀ * q₀ ^ 2 by ring]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hq_dvd_s (pow_dvd_pow_of_dvd hq_dvd_v 2)) 2
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  set g := eulerGeneratorCofactor P q₀
  have hσ_eq : σ 1 (q₀ ^ 4) = g * P.p := by
    have h := hstruct.2.1; rw [he0] at h; rw [mul_comm] at h; exact h.symm
  have hσ_val : σ 1 (q₀ ^ 4) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    rw [sigma_one_prime_pow hq₀_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  have hq3_dvd_sum : q₀ ^ 3 ∣ q₀ ^ 2 + q₀ + 1 + g := by
    have h1 : q₀ ^ 3 ∣ g * (P.p + 1) := dvd_mul_of_dvd_right hq3_dvd_p1 g
    have h2 : g * (P.p + 1) = q₀ ^ 3 * (q₀ + 1) + (q₀ ^ 2 + q₀ + 1 + g) := by
      have : g * (P.p + 1) = g * P.p + g := by ring
      rw [this, ← hσ_eq, hσ_val]; ring
    rw [h2] at h1
    exact (Nat.dvd_add_right (dvd_mul_right (q₀ ^ 3) (q₀ + 1))).mp h1
  have hle : q₀ ^ 3 ≤ q₀ ^ 2 + q₀ + 1 + g := Nat.le_of_dvd (by positivity) hq3_dvd_sum
  have hcub : 2 * (q₀ ^ 2 + q₀ + 1) < q₀ ^ 3 := by
    have hsq : 3 * q₀ ^ 2 ≤ q₀ ^ 3 := by nlinarith
    nlinarith
  omega

/-- Cas B COMPLET (`N = 336`, B.0 + B.1 + B.2 + B.3.b [astuce `g³`] + B.3.c [3F-Mod]) sous `hJ` SEUL :
un unique `Poly : MvPolynomial (Fin k) ℚ` évalué en `mixedEq2EvalPoint P q i₀` ! -/
theorem lock_c_any_k_e0_two_no_extra_v_prime_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 2 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        ((q i₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 42 ∧
          ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * P.m.factorization (q j) - 1) : ℕ) : ℝ) <
            (2 : ℝ) ^ 22 * M ^ 48 ∧
          (radical P.index : ℝ) < (2 : ℝ) ^ 42 * M ^ 90 ∧
          n < B_fin) := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 336 (by decide)
  set M : ℝ := max (max C (K (1 / 336))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 336) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_pos : 0 < K (1 / 336) := (hABC (1 / 336) (by norm_num)).1
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_p3 K hABC (Nat.ceil ((2 : ℝ) ^ 42 * M ^ 90))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hno_extra hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_p3 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_p3 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_p3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hB_pos : 0 < B := Finset.prod_pos fun j _ ↦ pow_pos (hq_p j).pos _
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hR'_le_B : R' ≤ B := by
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have := he_pos j
    exact Nat.le_self_pow (by omega) (q j)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * e i₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ 4 := by
    have := hstruct.2.2.2.2.2.2.2.1
    rwa [show 2 * P.m.factorization q₀ = 4 by omega] at this
  have hrad_g_dvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ ∣ R' := by
    intro ℓ hℓ hℓg
    have hℓ_d : ℓ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓg hg_dvd_d, (index_pos_p3 P).ne'⟩
    have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
    have hℓ_ne : ℓ ≠ q₀ := fun heq ↦ hℓ.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hℓg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hℓ hq₀_p).mpr hℓ_ne).dvd_of_dvd_mul_left hℓ_rad
  -- 1. Inégalités maîtresses `★_JRB(336)`, `Eq1(336)`, `★_comb(336)` et `(A1)`
  have hEq2_raw := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hEq2_raw
  have hEq2 : P_rest ^ 670 < C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := by
    have he0' : P.m.factorization (q i₀) = 2 := he0
    rw [he0'] at hEq2_raw
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) ^ 3350 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 3350
    have hrew : C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 3360 =
        (q₀ : ℝ) ^ 3350 * (C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) := by ring
    rw [hrew] at hEq2_raw
    exact lt_of_mul_lt_mul_left hEq2_raw hq0_pos.le
  have hEq1 : (g : ℝ) ^ 336 < K (1 / 336) ^ 336 * (R' : ℝ) ^ 337 * (q₀ : ℝ) ^ 342 := by
    have h := alpha_one_eq1_cofactor_abc_bound K hABC 336 (by decide) P hq₀_p hq₀_ge3 hg_pos hR'_pos
      hσ_eq_gp hrad_g_dvd
    have he0' : e i₀ = 2 := he0
    rw [he0'] at h; norm_num only at h; exact h
  have hC672K336 : C ^ 672 * K (1 / 336) ^ 336 ≤ M ^ 1008 := by
    calc
      C ^ 672 * K (1 / 336) ^ 336 ≤ M ^ 672 * M ^ 336 :=
        mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM 672) (pow_le_pow_left₀ hK_pos.le hKM 336)
          (by positivity) (by positivity)
      _ = M ^ 1008 := by rw [← pow_add]
  have hcomb : P_rest ^ 670 < M ^ 1008 * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 := by
    calc
      P_rest ^ 670 < C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := hEq2
      _ < C ^ 672 * (K (1 / 336) ^ 336 * (R' : ℝ) ^ 337 * (q₀ : ℝ) ^ 342) *
            (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left hEq1 (by positivity)) (by positivity)) (by positivity)
      _ = (C ^ 672 * K (1 / 336) ^ 336) * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 := by ring
      _ ≤ M ^ 1008 * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC672K336 (by positivity)) (by positivity)
  have hA1 : (B : ℝ) ^ 329 < M ^ 1008 * (q₀ : ℝ) ^ 352 := by
    have hlow : (R' : ℝ) ^ 1681 * (B : ℝ) ^ 329 ≤ P_rest ^ 670 := by
      dsimp only [R', B, P_rest]; push_cast
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
    have hpos : (0 : ℝ) < (R' : ℝ) ^ 1681 := pow_pos (Nat.cast_pos.mpr hR'_pos) 1681
    have hlt := lt_of_le_of_lt hlow hcomb
    rw [show M ^ 1008 * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 =
      (R' : ℝ) ^ 1681 * (M ^ 1008 * (q₀ : ℝ) ^ 352) by ring] at hlt
    exact lt_of_mul_lt_mul_left hlt hpos.le
  have hA1_R' : (R' : ℝ) ^ 329 < M ^ 1008 * (q₀ : ℝ) ^ 352 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hR'_le_B) 329) hA1
  -- 2. Décomposition exacte de `v_{q₀}(P.index)` sur `J`
  let J : Finset (Fin k) := (Finset.univ.erase i₀).filter (fun j ↦ q₀ ∣ σ 1 ((q j) ^ (2 * e j)))
  have hvd_eq_sum : P.index.factorization q₀ = ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
    have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
      have hm_eq : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self (m_pos_p3 P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← pow_mul, mul_comm]
    have hσ_m2 : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
      rw [hm2_prod]
      exact sigma_prod_prime_pows_p3 P.m.primeFactors (fun r ↦ 2 * P.m.factorization r)
        (fun r hr ↦ Nat.prime_of_mem_primeFactors hr)
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hd_prod : P.index = g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) := by
      have hmul : P.p * P.index =
          P.p * (g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r))) := by
        rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀)]
        change σ 1 (q₀ ^ (2 * e i₀)) * _ = _
        rw [hσ_eq_gp]; ring
      exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
    have hne_prod : (∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦
        (sigma_pp_pos_p3 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne'
    have hg_fq0 : g.factorization q₀ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hq₀_p.not_dvd_one
        (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hd dvd_rfl)
    have hstep1 : P.index.factorization q₀ =
        ∑ r ∈ P.m.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
      rw [hd_prod, Nat.factorization_mul hg_pos.ne' hne_prod, add_apply, hg_fq0, zero_add]
      exact factorization_prod_apply_p3 _ _ (fun r hr ↦
        (sigma_pp_pos_p3 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne') q₀
    have hsub : P.index.primeFactors.erase q₀ ⊆ P.m.primeFactors.erase q₀ := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
        (prime_mem_m_of_mem_index_p3 P (Finset.mem_of_mem_erase hr)).1⟩
    have hstep2 : ∑ r ∈ P.m.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ =
        ∑ r ∈ P.index.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
      symm
      refine Finset.sum_subset hsub fun r hr hr_nd ↦ ?_
      have hr_not_d : r ∉ P.index.primeFactors := fun hd ↦
        hr_nd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1, hd⟩)
      exact Nat.factorization_eq_zero_of_not_dvd (hno_extra r (Finset.mem_of_mem_erase hr) hr_not_d)
    have himg_erase : Finset.image q (Finset.univ.erase i₀) = P.index.primeFactors.erase q₀ := by
      rw [← hq_img]; ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨fun h ↦ hj (hq_inj h), ⟨j, rfl⟩⟩
      · rintro ⟨hne_x, j, rfl⟩; exact ⟨j, fun h ↦ hne_x (by rw [h]), rfl⟩
    have hstep3 : ∑ r ∈ P.index.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ =
        ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      rw [← himg_erase, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    have hstep4 : ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ =
        ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_notJ ↦ ?_
      have hnd : ¬ (q₀ ∣ σ 1 ((q j) ^ (2 * e j))) := fun hd ↦
        hj_notJ (Finset.mem_filter.mpr ⟨hj, hd⟩)
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    rw [hstep1, hstep2, hstep3, hstep4]
  have hvd_pos : 1 ≤ P.index.factorization q₀ :=
    (hq₀_p.dvd_iff_one_le_factorization (index_pos_p3 P).ne').mp (Nat.dvd_of_mem_primeFactors (hq_d i₀))
  have hJ_nonempty : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hvd_eq_sum
    omega
  -- 3. Borne unifiée `(q₀ : ℝ) < 2 ^ 20 * M ^ 42` dans TOUS les 5 sous-cas B.0, B.1, B.2, B.3.b, B.3.c
  have hq0_lt : (q₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 42 := by
    have h4M5 : (4 : ℝ) * M ^ 5 ≤ (2 : ℝ) ^ 20 * M ^ 42 := by
      have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
      have hM : M ^ 5 ≤ M ^ 42 := pow_le_pow_right₀ hM1 (by decide)
      exact mul_le_mul h2 hM (by positivity) (by positivity)
    -- Sous-cas B.0 (`g = 1`)
    by_cases hg1 : g = 1
    · obtain ⟨j₀, hj₀_J⟩ := hJ_nonempty
      have hj₀_er : j₀ ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp hj₀_J).1
      have hj₀_dvd : q₀ ∣ σ 1 ((q j₀) ^ (2 * e j₀)) := (Finset.mem_filter.mp hj₀_J).2
      have hq0_2qj : (q₀ : ℝ) < 2 * (q j₀ : ℝ) ^ (2 * e j₀) := by
        exact_mod_cast q0_lt_two_mul_qj_pow_p3 (hq_p j₀) hj₀_dvd
      have hq0_154 : (q₀ : ℝ) ^ 154 < (2 : ℝ) ^ 154 * (q j₀ : ℝ) ^ (308 * e j₀) := by
        have h := pow_lt_pow_left₀ hq0_2qj (Nat.cast_nonneg _) (by decide : 154 ≠ 0)
        simpa only [mul_pow, ← pow_mul, show 2 * e j₀ * 154 = 308 * e j₀ by ring] using h
      have hP_low : (q j₀ : ℝ) ^ (308 * e j₀) * (R' : ℝ) ^ 1344 ≤ P_rest ^ 670 := by
        dsimp only [R', P_rest]; push_cast
        rw [← Finset.prod_pow, ← Finset.prod_pow]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 1344) hj₀_er]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) hj₀_er]
        have hj₀_le : (q j₀ : ℝ) ^ (308 * e j₀) * (q j₀ : ℝ) ^ 1344 ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 := by
          rw [← pow_add, ← pow_mul]
          exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le) (by have := he_pos j₀; omega)
        have hrest_le : ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1344 ≤
            ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 670 := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
          rw [← pow_mul]
          exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
        calc
          (q j₀ : ℝ) ^ (308 * e j₀) * ((q j₀ : ℝ) ^ 1344 * ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1344)
              = ((q j₀ : ℝ) ^ (308 * e j₀) * (q j₀ : ℝ) ^ 1344) *
                  ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1344 := by ring
          _ ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 *
                ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 670 :=
              mul_le_mul hj₀_le hrest_le (by positivity) (by positivity)
      have hEq2_g1 : P_rest ^ 670 < M ^ 672 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := by
        rw [hg1, Nat.cast_one, one_pow, mul_one] at hEq2
        exact lt_of_lt_of_le hEq2 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC_pos.le hCM 672) (by positivity)) (by positivity))
      have hpos : (0 : ℝ) < (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := by
        have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
        have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
        positivity
      have hlt : (q₀ : ℝ) ^ 144 * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) <
          (4 * M ^ 5) ^ 144 * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) := by
        have h2le : (2 : ℝ) ^ 154 ≤ (4 : ℝ) ^ 144 := by norm_num
        have hMle : M ^ 672 ≤ (M ^ 5) ^ 144 := by rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
        calc
          (q₀ : ℝ) ^ 144 * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10)
              = (q₀ : ℝ) ^ 154 * (R' : ℝ) ^ 1344 := by ring
          _ < ((2 : ℝ) ^ 154 * (q j₀ : ℝ) ^ (308 * e j₀)) * (R' : ℝ) ^ 1344 :=
              mul_lt_mul_of_pos_right hq0_154 (pow_pos (Nat.cast_pos.mpr hR'_pos) 1344)
          _ = (2 : ℝ) ^ 154 * ((q j₀ : ℝ) ^ (308 * e j₀) * (R' : ℝ) ^ 1344) := by ring
          _ ≤ (2 : ℝ) ^ 154 * P_rest ^ 670 := mul_le_mul_of_nonneg_left hP_low (by positivity)
          _ < (2 : ℝ) ^ 154 * (M ^ 672 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) :=
              mul_lt_mul_of_pos_left hEq2_g1 (by positivity)
          _ = ((2 : ℝ) ^ 154 * M ^ 672) * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) := by ring
          _ ≤ (4 * M ^ 5) ^ 144 * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hMle (by positivity) (by positivity)) (by positivity)
      exact lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 144 (by positivity) (lt_of_mul_lt_mul_right hlt hpos.le)) h4M5
    -- Sous-cas B.1 (`1 < g`, `v_{q₀}(d) = 1`)
    · by_cases hvd1 : P.index.factorization q₀ = 1
      · have hq3_2g : (q₀ : ℝ) ^ 3 < 2 * (g : ℝ) := by
          exact_mod_cast q0_cube_lt_two_mul_g_p3 hodd hperf P hα1 (hq_m i₀) hp_dvd he0 hvd1
        have hA2 : (q₀ : ℝ) ^ 666 < (2 : ℝ) ^ 336 * M ^ 336 * (R' : ℝ) ^ 337 := by
          have hpow := pow_lt_pow_left₀ hq3_2g (by positivity) (by decide : 336 ≠ 0)
          rw [← pow_mul, mul_pow] at hpow
          have hq0_pos : (0 : ℝ) < (q₀ : ℝ) ^ 342 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 342
          have hlt : (q₀ : ℝ) ^ 666 * (q₀ : ℝ) ^ 342 <
              ((2 : ℝ) ^ 336 * M ^ 336 * (R' : ℝ) ^ 337) * (q₀ : ℝ) ^ 342 := by
            calc
              (q₀ : ℝ) ^ 666 * (q₀ : ℝ) ^ 342 = (q₀ : ℝ) ^ (3 * 336) := by rw [← pow_add]
              _ < (2 : ℝ) ^ 336 * (g : ℝ) ^ 336 := hpow
              _ < (2 : ℝ) ^ 336 * (K (1 / 336) ^ 336 * (R' : ℝ) ^ 337 * (q₀ : ℝ) ^ 342) :=
                  mul_lt_mul_of_pos_left hEq1 (by positivity)
              _ ≤ (2 : ℝ) ^ 336 * (M ^ 336 * (R' : ℝ) ^ 337 * (q₀ : ℝ) ^ 342) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hKM 336) (by positivity))
                    (by positivity)) (by positivity)
              _ = ((2 : ℝ) ^ 336 * M ^ 336 * (R' : ℝ) ^ 337) * (q₀ : ℝ) ^ 342 := by
                  simp only [mul_assoc]
          exact lt_of_mul_lt_mul_right hlt hq0_pos.le
        have hA2_329 := pow_lt_pow_left₀ hA2 (by positivity) (by decide : 329 ≠ 0)
        have hA1_337 := pow_lt_pow_left₀ hA1_R' (by positivity) (by decide : 337 ≠ 0)
        have hpos_q : (0 : ℝ) < (q₀ : ℝ) ^ (352 * 337) := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) _
        have hlt : (q₀ : ℝ) ^ 100490 * (q₀ : ℝ) ^ (352 * 337) <
            (4 * M ^ 5) ^ 100490 * (q₀ : ℝ) ^ (352 * 337) := by
          have h2le : (2 : ℝ) ^ (336 * 329) ≤ (4 : ℝ) ^ 100490 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
            exact pow_le_pow_right₀ (by norm_num) (by decide)
          have hMle : M ^ (336 * 329 + 1008 * 337) ≤ (M ^ 5) ^ 100490 := by
            rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
          calc
            (q₀ : ℝ) ^ 100490 * (q₀ : ℝ) ^ (352 * 337) = ((q₀ : ℝ) ^ 666) ^ 329 := by
              rw [← pow_add, ← pow_mul]
            _ < ((2 : ℝ) ^ 336 * M ^ 336 * (R' : ℝ) ^ 337) ^ 329 := hA2_329
            _ = (2 : ℝ) ^ (336 * 329) * M ^ (336 * 329) * ((R' : ℝ) ^ 329) ^ 337 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 337 329]
            _ < (2 : ℝ) ^ (336 * 329) * M ^ (336 * 329) * (M ^ 1008 * (q₀ : ℝ) ^ 352) ^ 337 :=
              mul_lt_mul_of_pos_left hA1_337 (by positivity)
            _ = ((2 : ℝ) ^ (336 * 329) * M ^ (336 * 329 + 1008 * 337)) * (q₀ : ℝ) ^ (352 * 337) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; simp only [mul_assoc]
            _ ≤ (4 * M ^ 5) ^ 100490 * (q₀ : ℝ) ^ (352 * 337) := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hMle (by positivity) (by positivity)) (by positivity)
        exact lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 100490 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_q.le)) h4M5
      -- Maintenant `2 ≤ v_{q₀}(d)` :
      · have hvd_ge2 : 2 ≤ P.index.factorization q₀ := by omega
        -- Sous-cas B.2 (`∃ j₀ ∈ J, 2 ≤ e j₀`)
        by_cases hB2 : ∃ j₀ ∈ J, 2 ≤ e j₀
        · obtain ⟨j₀, hj₀_J, hej₀_ge2⟩ := hB2
          have hj₀_er : j₀ ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp hj₀_J).1
          have hj₀_dvd : q₀ ∣ σ 1 ((q j₀) ^ (2 * e j₀)) := (Finset.mem_filter.mp hj₀_J).2
          have hq0_2qj : (q₀ : ℝ) < 2 * (q j₀ : ℝ) ^ (2 * e j₀) := by
            exact_mod_cast q0_lt_two_mul_qj_pow_p3 (hq_p j₀) hj₀_dvd
          have hq0_416 : (q₀ : ℝ) ^ 416 < (2 : ℝ) ^ 416 * (q j₀ : ℝ) ^ (832 * e j₀) := by
            have h := pow_lt_pow_left₀ hq0_2qj (Nat.cast_nonneg _) (by decide : 416 ≠ 0)
            simpa only [mul_pow, ← pow_mul, show 2 * e j₀ * 416 = 832 * e j₀ by ring] using h
          have hP_low : (q j₀ : ℝ) ^ (832 * e j₀) * (R' : ℝ) ^ 1681 ≤ P_rest ^ 670 := by
            dsimp only [R', P_rest]; push_cast
            rw [← Finset.prod_pow, ← Finset.prod_pow]
            rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 1681) hj₀_er]
            rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) hj₀_er]
            have hj₀_le : (q j₀ : ℝ) ^ (832 * e j₀) * (q j₀ : ℝ) ^ 1681 ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 := by
              rw [← pow_add, ← pow_mul]
              exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le) (by omega)
            have hrest_le : ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1681 ≤
                ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 670 := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
              rw [← pow_mul]
              exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
            calc
              (q j₀ : ℝ) ^ (832 * e j₀) * ((q j₀ : ℝ) ^ 1681 * ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1681)
                  = ((q j₀ : ℝ) ^ (832 * e j₀) * (q j₀ : ℝ) ^ 1681) *
                      ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1681 := by ring
              _ ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 *
                    ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 670 :=
                  mul_le_mul hj₀_le hrest_le (by positivity) (by positivity)
          have hpos : (0 : ℝ) < (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 := by
            have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
            have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
            positivity
          have hlt : (q₀ : ℝ) ^ 64 * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) <
              ((2 : ℝ) ^ 7 * M ^ 16) ^ 64 * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) := by
            have h2le : (2 : ℝ) ^ 416 ≤ ((2 : ℝ) ^ 7) ^ 64 := by
              rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
            have hMle : M ^ 1008 ≤ (M ^ 16) ^ 64 := by
              rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
            calc
              (q₀ : ℝ) ^ 64 * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352)
                  = (q₀ : ℝ) ^ 416 * (R' : ℝ) ^ 1681 := by ring
              _ < ((2 : ℝ) ^ 416 * (q j₀ : ℝ) ^ (832 * e j₀)) * (R' : ℝ) ^ 1681 :=
                  mul_lt_mul_of_pos_right hq0_416 (pow_pos (Nat.cast_pos.mpr hR'_pos) 1681)
              _ = (2 : ℝ) ^ 416 * ((q j₀ : ℝ) ^ (832 * e j₀) * (R' : ℝ) ^ 1681) := by simp only [mul_assoc]
              _ ≤ (2 : ℝ) ^ 416 * P_rest ^ 670 := mul_le_mul_of_nonneg_left hP_low (by positivity)
              _ < (2 : ℝ) ^ 416 * (M ^ 1008 * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) :=
                  mul_lt_mul_of_pos_left hcomb (by positivity)
              _ = ((2 : ℝ) ^ 416 * M ^ 1008) * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) := by simp only [mul_assoc]
              _ ≤ ((2 : ℝ) ^ 7 * M ^ 16) ^ 64 * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) := by
                  rw [mul_pow]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hMle (by positivity) (by positivity)) (by positivity)
          have hq7 : (q₀ : ℝ) < (2 : ℝ) ^ 7 * M ^ 16 :=
            lt_of_pow_lt_pow_left₀ 64 (by positivity) (lt_of_mul_lt_mul_right hlt hpos.le)
          have h720 : (2 : ℝ) ^ 7 * M ^ 16 ≤ (2 : ℝ) ^ 20 * M ^ 42 :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide))
              (pow_le_pow_right₀ hM1 (by decide)) (by positivity) (by positivity)
          exact lt_of_lt_of_le hq7 h720
        -- Sous-cas B.3 (`∀ j ∈ J, e j = 1`)
        · have hall_e1 : ∀ j ∈ J, e j = 1 := fun j hj ↦ by
            have h1 := he_pos j
            by_contra hne1
            exact hB2 ⟨j, hj, by omega⟩
          -- Sous-cas B.3.b : `∃ j* ∈ J, g.factorization (q j*) ≤ 1` — ASTUCE `g³` (ZÉRO FINSET S₂ !)
          by_cases hB3b : ∃ j ∈ J, g.factorization (q j) ≤ 1
          · obtain ⟨j₀, hj₀_J, hvj₀_le1⟩ := hB3b
            have hj₀_er : j₀ ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp hj₀_J).1
            have hj₀_dvd : q₀ ∣ σ 1 ((q j₀) ^ (2 * e j₀)) := (Finset.mem_filter.mp hj₀_J).2
            have hej₀_eq1 : e j₀ = 1 := hall_e1 j₀ hj₀_J
            have hg_prod : g = ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (g.factorization (q j)) := by
              have hsub_g : g.primeFactors ⊆ Finset.image q (Finset.univ.erase i₀) := by
                intro r hr
                have hr_p := Nat.prime_of_mem_primeFactors hr
                have hr_g := Nat.dvd_of_mem_primeFactors hr
                have hr_d : r ∈ P.index.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hg_dvd_d, (index_pos_p3 P).ne'⟩
                obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hq_img.symm ▸ hr_d)
                have hj_ne : j ≠ i₀ := fun heq ↦ hr_p.not_dvd_one (by
                  rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hr_g (heq ▸ dvd_rfl))
                exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩, rfl⟩
              have hg_self : ∏ r ∈ g.primeFactors, r ^ g.factorization r = g := by
                rw [← Nat.support_factorization]
                exact Nat.prod_factorization_pow_eq_self hg_pos.ne'
              calc
                g = ∏ r ∈ g.primeFactors, r ^ g.factorization r := hg_self.symm
                _ = ∏ r ∈ Finset.image q (Finset.univ.erase i₀), r ^ g.factorization r :=
                    Finset.prod_subset hsub_g fun r _ hr_ng ↦ by
                      have h0 : g.factorization r = 0 :=
                        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
                      rw [h0, pow_zero]
                _ = ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (g.factorization (q j)) :=
                    Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)
            have hv_le_2e : ∀ j : Fin k, g.factorization (q j) ≤ 2 * e j := fun j ↦ by
              have hd_m2 : g ∣ P.m ^ 2 :=
                dvd_trans hg_dvd_d ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
              have hle := (Nat.factorization_le_iff_dvd hg_pos.ne' (pow_ne_zero 2 (m_pos_p3 P).ne')).mpr hd_m2 (q j)
              simpa only [Nat.factorization_pow, smul_apply, smul_eq_mul] using hle
            have hg3_low : (q j₀ : ℝ) ^ 333 * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) ≤ (g : ℝ) ^ 3 * P_rest ^ 670 := by
              have hgr : (g : ℝ) = ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (g.factorization (q j)) := by
                exact_mod_cast hg_prod
              rw [hgr]; dsimp only [R', P_rest]; push_cast
              rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow,
                ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              rw [← Finset.mul_prod_erase (Finset.univ.erase i₀)
                (fun j ↦ ((q j : ℝ) ^ g.factorization (q j)) ^ 336 * (q j : ℝ) ^ 1344) hj₀_er]
              rw [← Finset.mul_prod_erase (Finset.univ.erase i₀)
                (fun j ↦ ((q j : ℝ) ^ g.factorization (q j)) ^ 3 * ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) hj₀_er]
              have hj₀_le : (q j₀ : ℝ) ^ 333 *
                  (((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 336 * (q j₀ : ℝ) ^ 1344) ≤
                  ((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 3 * ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 := by
                rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
                exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le) (by omega)
              have hrest_le : ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
                  (((q j : ℝ) ^ g.factorization (q j)) ^ 336 * (q j : ℝ) ^ 1344) ≤
                  ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
                    (((q j : ℝ) ^ g.factorization (q j)) ^ 3 * ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) := by
                refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
                rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
                exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le)
                  (by have := he_pos j; have := hv_le_2e j; omega)
              calc
                (q j₀ : ℝ) ^ 333 * ((((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 336 * (q j₀ : ℝ) ^ 1344) *
                    ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
                      (((q j : ℝ) ^ g.factorization (q j)) ^ 336 * (q j : ℝ) ^ 1344))
                    = ((q j₀ : ℝ) ^ 333 * (((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 336 * (q j₀ : ℝ) ^ 1344)) *
                        ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
                          (((q j : ℝ) ^ g.factorization (q j)) ^ 336 * (q j : ℝ) ^ 1344) := by ring
                _ ≤ (((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 3 * ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670) *
                      ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
                        (((q j : ℝ) ^ g.factorization (q j)) ^ 3 * ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) :=
                    mul_le_mul hj₀_le hrest_le (by positivity) (by positivity)
            have hqj_333 : (q j₀ : ℝ) ^ 333 < C ^ 672 * (q₀ : ℝ) ^ 22 := by
              have hg3_lt : (g : ℝ) ^ 3 < (q₀ : ℝ) ^ 12 := by
                have hg_lt : (g : ℝ) < (q₀ : ℝ) ^ 4 := by exact_mod_cast (by omega : g < q₀ ^ 4)
                have h := pow_lt_pow_left₀ hg_lt (by positivity) (by decide : 3 ≠ 0)
                simpa only [← pow_mul] using h
              have hpos_f : (0 : ℝ) < (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 := by
                have : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
                have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
                positivity
              have hlt : (q j₀ : ℝ) ^ 333 * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) <
                  (C ^ 672 * (q₀ : ℝ) ^ 22) * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) := by
                calc
                  (q j₀ : ℝ) ^ 333 * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344)
                      ≤ (g : ℝ) ^ 3 * P_rest ^ 670 := hg3_low
                  _ < (g : ℝ) ^ 3 * (C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) :=
                      mul_lt_mul_of_pos_left hEq2 (pow_pos (Nat.cast_pos.mpr hg_pos) 3)
                  _ = (C ^ 672 * ((g : ℝ) ^ 3 * (q₀ : ℝ) ^ 10)) * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) := by ring
                  _ < (C ^ 672 * ((q₀ : ℝ) ^ 12 * (q₀ : ℝ) ^ 10)) * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) :=
                      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
                        (mul_lt_mul_of_pos_right hg3_lt (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 10))
                        (by positivity)) hpos_f
                  _ = (C ^ 672 * (q₀ : ℝ) ^ 22) * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) := by ring
              exact lt_of_mul_lt_mul_right hlt hpos_f.le
            have hq0_2qj : (q₀ : ℝ) < 2 * (q j₀ : ℝ) ^ 2 := by
              have := q0_lt_two_mul_qj_pow_p3 (hq_p j₀) hj₀_dvd
              rw [hej₀_eq1] at this; exact_mod_cast this
            have hq0_166 : (q₀ : ℝ) ^ 166 < (2 : ℝ) ^ 166 * (q j₀ : ℝ) ^ 333 := by
              have h := pow_lt_pow_left₀ hq0_2qj (Nat.cast_nonneg _) (by decide : 166 ≠ 0)
              rw [mul_pow, ← pow_mul] at h
              have hle : (q j₀ : ℝ) ^ 332 ≤ (q j₀ : ℝ) ^ 333 :=
                pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le) (by decide)
              exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hle (by positivity))
            have hpos_q22 : (0 : ℝ) < (q₀ : ℝ) ^ 22 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 22
            have hlt : (q₀ : ℝ) ^ 144 * (q₀ : ℝ) ^ 22 < (4 * M ^ 5) ^ 144 * (q₀ : ℝ) ^ 22 := by
              have h2le : (2 : ℝ) ^ 166 ≤ (4 : ℝ) ^ 144 := by norm_num
              have hCle : C ^ 672 ≤ (M ^ 5) ^ 144 :=
                le_trans (pow_le_pow_left₀ hC_pos.le hCM 672)
                  (by rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide))
              calc
                (q₀ : ℝ) ^ 144 * (q₀ : ℝ) ^ 22 = (q₀ : ℝ) ^ 166 := by ring
                _ < (2 : ℝ) ^ 166 * (q j₀ : ℝ) ^ 333 := hq0_166
                _ < (2 : ℝ) ^ 166 * (C ^ 672 * (q₀ : ℝ) ^ 22) := mul_lt_mul_of_pos_left hqj_333 (by positivity)
                _ = ((2 : ℝ) ^ 166 * C ^ 672) * (q₀ : ℝ) ^ 22 := by ring
                _ ≤ (4 * M ^ 5) ^ 144 * (q₀ : ℝ) ^ 22 := by
                    rw [mul_pow]
                    exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hCle (by positivity) (by positivity)) (by positivity)
            exact lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 144 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_q22.le)) h4M5
          -- Sous-cas B.3.c (PERCÉE 3F-MOD : `∀ j ∈ J, 2 ≤ g.factorization (q j)`)
          · have hall_g2 : ∀ j ∈ J, (q j) ^ 2 ∣ g := fun j hj ↦ by
              have hge2 : 2 ≤ g.factorization (q j) := by
                by_contra hlt; exact hB3b ⟨j, hj, by omega⟩
              exact ((hq_p j).pow_dvd_iff_le_factorization hg_pos.ne').mpr hge2
            have hσ0_val : σ 1 (q₀ ^ (2 * e i₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
              have he0' : e i₀ = 2 := he0
              rw [he0', sigma_one_prime_pow hq₀_p]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
            have hj_bound : ∀ j ∈ J,
                let aj := (σ 1 ((q j) ^ (2 * e j))).factorization q₀
                (aj = 1 → q₀ ^ 4 < 32 * (q j) ^ 7) ∧ (2 ≤ aj → q₀ ^ 8 < 32 * (q j) ^ 7) := by
              intro j hj
              set aj := (σ 1 ((q j) ^ (2 * e j))).factorization q₀
              have hej1 : e j = 1 := hall_e1 j hj
              have hσj_val : σ 1 ((q j) ^ (2 * e j)) = (q j) ^ 2 + q j + 1 := by
                rw [hej1, sigma_one_prime_pow (hq_p j)]
                simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
              have hq0a_dvd : q₀ ^ aj ∣ (q j) ^ 2 + q j + 1 := by
                rw [← hσj_val]; exact Nat.ordProj_dvd _ _
              set tj := ((q j) ^ 2 + q j + 1) / q₀ ^ aj
              have hphi3_eq : (q j) ^ 2 + q j + 1 = tj * q₀ ^ aj := by
                rw [mul_comm]; exact (Nat.mul_div_cancel' hq0a_dvd).symm
              have hqj2_phi5 : (q j) ^ 2 ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
                rw [← hσ0_val, hσ_eq_gp]; exact dvd_mul_of_dvd_left (hall_g2 j hj) P.p
              have hqj_ne5 : q j ≠ 5 := fun h5 ↦ by
                rw [h5] at hqj2_phi5; exact not_twentyfive_dvd_phi5_p3 q₀ hqj2_phi5
              have hqj_phi5 : q j ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 :=
                dvd_trans (dvd_pow_self (q j) (by decide : 2 ≠ 0)) hqj2_phi5
              refine ⟨fun ha1 ↦ ?_, fun ha2 ↦ ?_⟩
              · simpa only [ha1, mul_one] using
                  prime_mod_bound_p3 (hq_p j) hqj_ne5 hqj_phi5 hphi3_eq (Or.inl ha1)
              · by_cases ha_eq2 : aj = 2
                · simpa only [ha_eq2] using
                    prime_mod_bound_p3 (hq_p j) hqj_ne5 hqj_phi5 hphi3_eq (Or.inr ha_eq2)
                · have ha_ge3 : 3 ≤ aj := by omega
                  have htj_pos : 0 < tj := Nat.div_pos (Nat.le_of_dvd (by positivity) hq0a_dvd) (pow_pos hq₀_p.pos _)
                  have hq3_lt : q₀ ^ 3 < 2 * (q j) ^ 2 := by
                    have h1 : q₀ ^ 3 ≤ q₀ ^ aj := Nat.pow_le_pow_right hq₀_p.one_le ha_ge3
                    have h2 : q₀ ^ aj ≤ tj * q₀ ^ aj := Nat.le_mul_of_pos_left _ htj_pos
                    have h3 : (q j) ^ 2 + q j + 1 < 2 * (q j) ^ 2 := by have := (hq_p j).two_le; nlinarith
                    exact lt_of_le_of_lt (le_trans h1 h2) (hphi3_eq ▸ h3)
                  have hq9 : q₀ ^ 9 < 8 * (q j) ^ 6 := by
                    have h := Nat.pow_lt_pow_left hq3_lt (by decide : 3 ≠ 0)
                    simpa only [← pow_mul, mul_pow, show 3 * 3 = 9 by decide, show 2 ^ 3 = 8 by decide,
                      show 2 * 3 = 6 by decide] using h
                  have h8le9 : q₀ ^ 8 ≤ q₀ ^ 9 := Nat.pow_le_pow_right hq₀_p.one_le (by decide)
                  have h6le7 : 8 * (q j) ^ 6 ≤ 32 * (q j) ^ 7 := by
                    have : (q j) ^ 6 ≤ (q j) ^ 7 := Nat.pow_le_pow_right (hq_p j).one_le (by decide)
                    omega
                  exact lt_of_le_of_lt h8le9 (lt_of_lt_of_le hq9 h6le7)
            -- Borne combinée pur `ℕ` : `q₀ ^ 8 < 1024 * R' ^ 7`
            have hq0_8_R' : q₀ ^ 8 < 1024 * R' ^ 7 := by
              by_cases hex2 : ∃ j₁ ∈ J, 2 ≤ (σ 1 ((q j₁) ^ (2 * e j₁))).factorization q₀
              · obtain ⟨j₁, hj₁_J, ha_ge2⟩ := hex2
                have h1 := (hj_bound j₁ hj₁_J).2 ha_ge2
                have hqj₁_le : q j₁ ≤ R' :=
                  Nat.le_of_dvd hR'_pos (Finset.dvd_prod_of_mem q (Finset.mem_filter.mp hj₁_J).1)
                have hpow : (q j₁) ^ 7 ≤ R' ^ 7 := Nat.pow_le_pow_left hqj₁_le 7
                omega
              · have hall_a1 : ∀ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ = 1 := fun j hj ↦ by
                  have hge1 : 1 ≤ (σ 1 ((q j) ^ (2 * e j))).factorization q₀ :=
                    (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_p3 (hq_p j) _).ne').mp
                      (Finset.mem_filter.mp hj).2
                  have hle1 : ¬ (2 ≤ (σ 1 ((q j) ^ (2 * e j))).factorization q₀) := fun h2 ↦ hex2 ⟨j, hj, h2⟩
                  omega
                have hcard_ge2 : 2 ≤ J.card := by
                  have hsum_card : ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ = J.card := by
                    rw [Finset.sum_congr rfl hall_a1, Finset.sum_const, smul_eq_mul, mul_one]
                  omega
                obtain ⟨j₁, hj₁_J, j₂, hj₂_J, hj_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
                have h1 := (hj_bound j₁ hj₁_J).1 (hall_a1 j₁ hj₁_J)
                have h2 := (hj_bound j₂ hj₂_J).1 (hall_a1 j₂ hj₂_J)
                have hmul := Nat.mul_lt_mul'' h1 h2
                have hprod_le : q j₁ * q j₂ ≤ R' := by
                  have hj₁_er : j₁ ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp hj₁_J).1
                  have hj₂_er : j₂ ∈ (Finset.univ.erase i₀).erase j₁ :=
                    Finset.mem_erase.mpr ⟨hj_ne.symm, (Finset.mem_filter.mp hj₂_J).1⟩
                  have hdvd : q j₁ * q j₂ ∣ R' := by
                    dsimp only [R']
                    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) q hj₁_er]
                    exact mul_dvd_mul_left (q j₁) (Finset.dvd_prod_of_mem q hj₂_er)
                  exact Nat.le_of_dvd hR'_pos hdvd
                have hpow : (q j₁ * q j₂) ^ 7 ≤ R' ^ 7 := Nat.pow_le_pow_left hprod_le 7
                calc
                  q₀ ^ 8 = q₀ ^ 4 * q₀ ^ 4 := by ring
                  _ < (32 * (q j₁) ^ 7) * (32 * (q j₂) ^ 7) := hmul
                  _ = 1024 * (q j₁ * q j₂) ^ 7 := by rw [mul_pow]; ring
                  _ ≤ 1024 * R' ^ 7 := Nat.mul_le_mul_left 1024 hpow
            -- Combinaison finale `N = 336` : `q₀^168 < 2^3290 * M^7056 ≤ (2^20 * M^42)^168` !
            have hq0_8r : (q₀ : ℝ) ^ 8 < (2 : ℝ) ^ 10 * (R' : ℝ) ^ 7 := by
              exact_mod_cast hq0_8_R'
            have hpow329 := pow_lt_pow_left₀ hq0_8r (by positivity) (by decide : 329 ≠ 0)
            have hA1_7 := pow_lt_pow_left₀ hA1_R' (by positivity) (by decide : 7 ≠ 0)
            have hpos_q : (0 : ℝ) < (q₀ : ℝ) ^ 2464 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 2464
            have hlt : (q₀ : ℝ) ^ 168 * (q₀ : ℝ) ^ 2464 <
                ((2 : ℝ) ^ 20 * M ^ 42) ^ 168 * (q₀ : ℝ) ^ 2464 := by
              have h2le : (2 : ℝ) ^ 3290 ≤ ((2 : ℝ) ^ 20) ^ 168 := by
                rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
              have hMeq : M ^ 7056 = (M ^ 42) ^ 168 := by rw [← pow_mul]
              calc
                (q₀ : ℝ) ^ 168 * (q₀ : ℝ) ^ 2464 = ((q₀ : ℝ) ^ 8) ^ 329 := by rw [← pow_add, ← pow_mul]
                _ < ((2 : ℝ) ^ 10 * (R' : ℝ) ^ 7) ^ 329 := hpow329
                _ = (2 : ℝ) ^ 3290 * ((R' : ℝ) ^ 329) ^ 7 := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 7 329]
                _ < (2 : ℝ) ^ 3290 * (M ^ 1008 * (q₀ : ℝ) ^ 352) ^ 7 :=
                  mul_lt_mul_of_pos_left hA1_7 (by positivity)
                _ = ((2 : ℝ) ^ 3290 * M ^ 7056) * (q₀ : ℝ) ^ 2464 := by
                  rw [mul_pow, ← pow_mul, ← pow_mul]; simp only [mul_assoc]
                _ ≤ ((2 : ℝ) ^ 20 * M ^ 42) ^ 168 * (q₀ : ℝ) ^ 2464 := by
                  rw [mul_pow, hMeq]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
            exact lt_of_pow_lt_pow_left₀ 168 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_q.le)
  -- 4. Déduction uniforme de `B < 2 ^ 22 * M ^ 48`, `rad(d) < 2 ^ 42 * M ^ 90`, `n < B_fin`
  have hB_lt : (B : ℝ) < (2 : ℝ) ^ 22 * M ^ 48 := by
    have hq_352 := pow_lt_pow_left₀ hq0_lt (Nat.cast_nonneg _) (by decide : 352 ≠ 0)
    have hlt : (B : ℝ) ^ 329 < ((2 : ℝ) ^ 22 * M ^ 48) ^ 329 := by
      have h2le : (2 : ℝ) ^ 7040 ≤ ((2 : ℝ) ^ 22) ^ 329 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have hMeq : M ^ 15792 = (M ^ 48) ^ 329 := by rw [← pow_mul]
      calc
        (B : ℝ) ^ 329 < M ^ 1008 * (q₀ : ℝ) ^ 352 := hA1
        _ < M ^ 1008 * ((2 : ℝ) ^ 20 * M ^ 42) ^ 352 := mul_lt_mul_of_pos_left hq_352 (by positivity)
        _ = (2 : ℝ) ^ 7040 * M ^ 15792 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm (M ^ 1008), mul_assoc, ← pow_add]
        _ ≤ ((2 : ℝ) ^ 22 * M ^ 48) ^ 329 := by
          rw [mul_pow, hMeq]
          exact mul_le_mul_of_nonneg_right h2le (by positivity)
    exact lt_of_pow_lt_pow_left₀ 329 (by positivity) hlt
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 42 * M ^ 90 := by
    have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
    have hR'_lt : (R' : ℝ) < (2 : ℝ) ^ 22 * M ^ 48 :=
      lt_of_le_of_lt (by exact_mod_cast hR'_le_B) hB_lt
    rw [hrad_r]
    calc
      (q₀ : ℝ) * (R' : ℝ) < ((2 : ℝ) ^ 20 * M ^ 42) * ((2 : ℝ) ^ 22 * M ^ 48) :=
        mul_lt_mul'' hq0_lt hR'_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ 42 * M ^ 90 := by ring
  have hrad_ceil : radical P.index ≤ Nat.ceil ((2 : ℝ) ^ 42 * M ^ 90) :=
    Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _))
  exact ⟨hq0_lt, hB_lt, hrad_lt, hB_fin n hodd hperf P hrad_ceil⟩

end Probe3
"""


PROBE_4 = r"""
module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV6

public section

namespace Probe4

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

/-- Sonde 4 : vérifie la compatibilité exacte de signature de l'enveloppe uniforme `k ≤ K_d`
(`e₀ = 2` COMPLET) avec `ResLockCOmegaGe3G1V6` / `ResLockCOmegaGe3GGt1V6` d'`AssemblyStatusV6`
pour la future consolidation `AssemblyStatusV7` (abaissement du plafond Volet B à `e₀ = 1` !). -/
theorem probe_assembly_v7_e0_eq_one_drop
    {R₀ K_d M B_e2 : ℕ}
    {n : ℕ} (_hodd : Odd n) (_hperf : Nat.Perfect n) (P : OddPerfectParams n) (q₀ : ℕ)
    (hres : ResLockCOmegaGe3G1V6 R₀ K_d M n P q₀ ∨ ResLockCOmegaGe3GGt1V6 R₀ K_d M n P q₀)
    (hgeB : ¬ (n < B_e2))
    (he0_le2 : omega P.index ≤ K_d → P.m.factorization q₀ ≤ 2)
    (hkill_e2 : omega P.index ≤ K_d → P.m.factorization q₀ = 2 → n < B_e2) :
    omega P.index ≤ K_d → P.m.factorization q₀ = 1 := by
  intro hKd
  have hle2 := he0_le2 hKd
  have hq0_m : q₀ ∈ P.m.primeFactors := by
    rcases hres with h1 | h2
    · exact h1.1.2.2.2.2.2.2.2.2.1
    · exact h2.1.2.2.2.2.2.2.2.2.1
  have hm_ne : P.m ≠ 0 := (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne'
  have hge1 : 1 ≤ P.m.factorization q₀ :=
    ((Nat.prime_of_mem_primeFactors hq0_m).dvd_iff_one_le_factorization hm_ne).mp
      (Nat.dvd_of_mem_primeFactors hq0_m)
  have hne2 : P.m.factorization q₀ ≠ 2 := fun he2 ↦ hgeB (hkill_e2 hKd he2)
  omega

end Probe4
"""


def run_probe(name: str, code: str) -> bool:
    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=code,
        text=True,
        capture_output=True,
        cwd="/home/pg/projects/perfect-number",
    )
    dt = time.monotonic() - t0
    if res.returncode == 0:
        print(f"[PASS] {name} ({dt:.2f}s, exit 0, 0 warning, 0 sorry)")
        return True
    print(f"[FAIL] {name} ({dt:.2f}s, exit {res.returncode})")
    if res.stdout:
        print("STDOUT:\n" + res.stdout[:12000])
    if res.stderr:
        print("STDERR:\n" + res.stderr[:12000])
    return False


def main() -> None:
    ok = True
    for name, code in [
        ("SONDE 3 (Bloc 3 — Cas B unifié Fin k, N = 336 : B.0..B.3.c)", PROBE_3),
        ("SONDE 4 (Bloc 4 — Compatibilité AssemblyStatusV6 → V7, plafond e₀ = 1)", PROBE_4),
    ]:
        ok = run_probe(name, code) and ok
    if not ok:
        sys.exit(1)
    print("Sondes 3–4 : 100 % PASS !")


if __name__ == "__main__":
    main()
