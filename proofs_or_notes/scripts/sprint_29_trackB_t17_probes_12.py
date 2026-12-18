#!/usr/bin/env python3
"""
Sprint 29 (Cycle 55) — Track B (`T17` — `LockCEoOneDeep.lean`) :
Sondes Lean `v4.37.0` 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`),
zéro `sorry`, zéro `lake build`, zéro modification de `.lean`.

  - SONDE 1 (Bloc 1 — Socle pur ℕ, `T17-B`, Modulaire, Goormaghtigh complet) :
      1. `not_dvd_phi3_of_prime_mod_three_eq_two`
      2. `alpha_one_e0_one_v_index_eq_two`
      3. `alpha_one_omega_le_bigOmega_index_add_two` (Percée `T17-B`)
      4. `modular_bound_of_dvd_phi3_add_cofactor_a1`
      5. `modular_bound_of_dvd_phi3_add_cofactor_a2`
      6. `modular_bound_of_dvd_phi3_and_phi3_eq_mul`
      7. `goormaghtigh_complete_abc_bound` (`3 ≤ n₂ < n₁` impairs)
  - SONDE 2 (Bloc 2 — Percée `T17-A1`, 100 % `e₀ = 1, g = 1`, TOUT `k ≥ 1`) :
      8. `lock_c_any_k_e0_one_g1_complete_of_joint_radical` (`N = 32` + Nielsen `q₀ = 3`)
      9. `lock_c_bounded_omega_d_e0_one_g1_uniform_bound` (`k ≤ K_d`)
"""

from __future__ import annotations

import subprocess
import sys
import time


PROBE_1 = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoTwoComplete
public import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.LockCOmegaTwoDeep

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace ProbeT17S29_1

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem m_pos_e1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_e1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_e1 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_e1 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem sigma_prod_prime_pows_e1 (s : Finset ℕ) (e : ℕ → ℕ)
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

private theorem radical_le_of_prime_dvd_e1 {a M : ℕ} (hM : 0 < M)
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

private theorem bigOmega_mul_e1 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prod_e1 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    bigOmega (∏ i ∈ s, f i) = ∑ i ∈ s, bigOmega (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    unfold bigOmega; rw [Nat.primeFactorsList_one]; rfl
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, bigOmega_mul_e1 hfa (Finset.prod_ne_zero_iff.mpr hfs),
      Finset.sum_insert ha, ih hfs]

private theorem bigOmega_prime_pow_e1 {p : ℕ} (hp : p.Prime) (k : ℕ) : bigOmega (p ^ k) = k := by
  induction k with
  | zero => simp only [pow_zero]; unfold bigOmega; rw [Nat.primeFactorsList_one]; rfl
  | succ k ih =>
    rw [pow_succ, bigOmega_mul_e1 (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih]
    unfold bigOmega; rw [Nat.primeFactorsList_prime hp]; rfl

private theorem bigOmega_eq_sum_factorization_e1 {a : ℕ} (ha : a ≠ 0) :
    bigOmega a = ∑ p ∈ a.primeFactors, a.factorization p := by
  have hprod : ∏ p ∈ a.primeFactors, p ^ a.factorization p = a := by
    rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self ha
  conv_lhs => rw [← hprod]
  rw [bigOmega_prod_e1 _ _ (fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  exact Finset.sum_congr rfl fun p hp ↦ bigOmega_prime_pow_e1 (Nat.prime_of_mem_primeFactors hp) _

private theorem one_le_bigOmega_of_two_le_e1 {a : ℕ} (ha : 2 ≤ a) : 1 ≤ bigOmega a := by
  unfold bigOmega
  have hne : a.primeFactorsList ≠ [] := by
    intro h0
    have h1 := Nat.prod_primeFactorsList (by omega : a ≠ 0)
    rw [h0, List.prod_nil] at h1; omega
  exact List.length_pos_of_ne_nil hne

/-- 1. Vacuité pure `ℕ` : `q₀` premier, `q₀ % 3 = 2` ⇒ `∀ r, ¬ (q₀ ∣ r^2 + r + 1)`. -/
theorem not_dvd_phi3_of_prime_mod_three_eq_two {q₀ : ℕ} (hq₀ : q₀.Prime) (hmod : q₀ % 3 = 2)
    (r : ℕ) : ¬ (q₀ ∣ r ^ 2 + r + 1) := by
  intro hdvd
  have : Fact q₀.Prime := ⟨hq₀⟩
  have hr3 : (r : ZMod q₀) ^ 3 = 1 := by
    have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    have hmul : ((r : ZMod q₀) - 1) * ((r : ZMod q₀) ^ 2 + (r : ZMod q₀) + 1) = 0 := by
      rw [h0, mul_zero]
    exact sub_eq_zero.mp (by linear_combination hmul)
  have hr_ne0 : (r : ZMod q₀) ≠ 0 := by
    intro hr0; rw [hr0, zero_pow (by decide : 3 ≠ 0)] at hr3; exact zero_ne_one hr3
  have hflt : (r : ZMod q₀) ^ (q₀ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
  have hq_div : q₀ - 1 = 3 * ((q₀ - 1) / 3) + 1 := by omega
  have hr_eq1 : (r : ZMod q₀) = 1 := by
    rw [hq_div, pow_add, pow_mul, hr3, one_pow, one_mul, pow_one] at hflt; exact hflt
  have h3_zero : (3 : ZMod q₀) = 0 := by
    have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0; rw [hr_eq1] at h0; linear_combination h0
  have hq_dvd3 : q₀ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q₀).mp (by simpa using h3_zero)
  have hq_eq3 : q₀ = 3 := (Nat.prime_three.eq_one_or_self_of_dvd q₀ hq_dvd3).resolve_left hq₀.ne_one
  omega

/-- 2. Structure exacte `e₀ = 1` (tout `g ≥ 1`) : `q₀ ∤ P.s`, `q₀ ∤ P.v`, `v_{q₀}(P.index) = 2`,
`2 * g * P.s * P.v^2 = q₀^2 + q₀ + 1 + g < 2 * q₀^2`. -/
theorem alpha_one_e0_one_v_index_eq_two
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1) :
    ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ P.index.factorization q₀ = 2 ∧
      2 * eulerGeneratorCofactor P q₀ * P.s * P.v ^ 2 =
        q₀ ^ 2 + q₀ + 1 + eulerGeneratorCofactor P q₀ ∧
      eulerGeneratorCofactor P q₀ * P.s * P.v ^ 2 < q₀ ^ 2 := by
  set g := eulerGeneratorCofactor P q₀
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := by
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    exact odd_of_dvd_odd_e1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1
    rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith [h]
  have h3g_lt : 3 * g < q₀ ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.1; rw [he0, mul_one] at h; exact h
  have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm] using h
  have h2gsv2 : 2 * g * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 1 + g := by
    have : g * (P.p + 1) = g * P.p + g := by ring
    rw [hp1, hpg] at this; linarith
  have hlt_2q2 : q₀ ^ 2 + q₀ + 1 + g < 2 * q₀ ^ 2 := by nlinarith
  have hgsv2_lt : g * P.s * P.v ^ 2 < q₀ ^ 2 := by
    have : 2 * (g * P.s * P.v ^ 2) < 2 * q₀ ^ 2 := by linarith
    omega
  have hq_ns : ¬ (q₀ ∣ P.s) := by
    intro hds
    have h2q := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hds)
    have hge_g : 2 * q₀ ≤ g + 1 := Nat.le_of_dvd (by omega) h2q
    have hp_ge : 2 * q₀ ≤ P.p + 1 := by
      rw [hp1]
      have h1 : q₀ ≤ P.s := Nat.le_of_dvd P.hs_pos hds
      have h2 : 1 ≤ P.v ^ 2 := pow_pos P.hv_pos 2
      nlinarith
    have hgp_ge : (2 * q₀ - 1) * (2 * q₀ - 1) ≤ g * P.p :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : q₀ ^ 2 + q₀ + 1 < (2 * q₀ - 1) * (2 * q₀ - 1) := by
      zify [show 1 ≤ 2 * q₀ by omega]; nlinarith
    omega
  have hq_nv : ¬ (q₀ ∣ P.v) := by
    intro hdv
    have hq2_v2 : q₀ ^ 2 ≤ P.v ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd P.hv_pos hdv) 2
    have hp1_ge : 2 * q₀ ^ 2 ≤ P.p + 1 := by
      rw [hp1]; have := P.hs_pos; nlinarith
    have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by nlinarith
    nlinarith
  have hvs0 : P.s.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq_ns
  have hvv0 : P.v.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq_nv
  have hvm : P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ = 1 := by
    have h := he0; dsimp only [OddPerfectParams.m] at h
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at h; exact h
  have hvd : P.index.factorization q₀ = 2 := by
    dsimp only [OddPerfectParams.index]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
    omega
  exact ⟨hq_ns, hq_nv, hvd, h2gsv2, hgsv2_lt⟩

/-- 3. **Percée `T17-B` (`100 % ℕ` — ZÉRO `abc`, ZÉRO `JRB`, ZÉRO `Poly = 0`)** :
Pour tout nombre parfait impair avec `P.α = 1`, `omega n + bigOmega g ≤ bigOmega P.index + 2`,
`bigOmega P.index ≤ 2 * ∑_{q ∈ d.pf} e_q`, et par Nielsen `n < 2 ^ (4 ^ (bigOmega P.index + 2))` ! -/
theorem alpha_one_omega_le_bigOmega_index_add_two
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    omega n + bigOmega (eulerGeneratorCofactor P q₀) ≤ bigOmega P.index + 2 ∧
      bigOmega P.index ≤ 2 * ∑ q ∈ P.index.primeFactors, P.m.factorization q ∧
      n < 2 ^ (4 ^ (bigOmega P.index + 2)) := by
  set g := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
    have hm_eq : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self (m_pos_e1 P).ne'
    conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← pow_mul, mul_comm]
  have hσ_m2 : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [hm2_prod]
    exact sigma_prod_prime_pows_e1 P.m.primeFactors (fun r ↦ 2 * P.m.factorization r)
      (fun r hr ↦ Nat.prime_of_mem_primeFactors hr)
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
  have hd_prod : P.index = g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have hmul : P.p * P.index =
        P.p * (g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r))) := by
      rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ hq₀_m, hσ_eq_gp]; ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hne_prod : (∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦
      (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne'
  have hΩ_eq : bigOmega P.index =
      bigOmega g + ∑ r ∈ P.m.primeFactors.erase q₀, bigOmega (σ 1 (r ^ (2 * P.m.factorization r))) := by
    rw [hd_prod, bigOmega_mul_e1 hg_pos.ne' hne_prod,
      bigOmega_prod_e1 _ _ (fun r hr ↦
        (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne')]
  have hsum_ge : (P.m.primeFactors.erase q₀).card ≤
      ∑ r ∈ P.m.primeFactors.erase q₀, bigOmega (σ 1 (r ^ (2 * P.m.factorization r))) := by
    calc
      (P.m.primeFactors.erase q₀).card = ∑ _r ∈ P.m.primeFactors.erase q₀, 1 := by simp
      _ ≤ ∑ r ∈ P.m.primeFactors.erase q₀, bigOmega (σ 1 (r ^ (2 * P.m.factorization r))) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_m := Finset.mem_of_mem_erase hr
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
        have her : 1 ≤ P.m.factorization r :=
          (hr_p.dvd_iff_one_le_factorization (m_pos_e1 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
        refine one_le_bigOmega_of_two_le_e1 ?_
        have h1 : r ^ (2 * P.m.factorization r) < σ 1 (r ^ (2 * P.m.factorization r)) := by
          rw [sigma_one_prime_pow hr_p, Finset.sum_range_succ]
          have hs : 0 < ∑ j ∈ Finset.range (2 * P.m.factorization r), r ^ j :=
            Finset.sum_pos (fun j _ ↦ pow_pos hr_p.pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
          omega
        have h2 : 2 ≤ r ^ (2 * P.m.factorization r) :=
          le_trans hr_p.two_le (Nat.le_self_pow (by omega) r)
        omega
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
  have hcard_erase : (P.m.primeFactors.erase q₀).card + 1 = P.m.primeFactors.card :=
    Finset.card_erase_add_one hq₀_m
  have hbound1 : omega n + bigOmega g ≤ bigOmega P.index + 2 := by omega
  have hbound2 : bigOmega P.index ≤ 2 * ∑ q ∈ P.index.primeFactors, P.m.factorization q := by
    rw [bigOmega_eq_sum_factorization_e1 (index_pos_e1 P).ne', Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hd_f : P.index.factorization q = P.s.factorization q + 2 * P.u.factorization q := by
      dsimp only [OddPerfectParams.index]
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hm_f : P.m.factorization q = P.s.factorization q + P.u.factorization q + P.v.factorization q := by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    omega
  have hn_lt : n < 2 ^ (4 ^ (bigOmega P.index + 2)) := by
    have hNiel := nielsen_upper_bound n hodd hperf
    have hω_le : omega n ≤ bigOmega P.index + 2 := by omega
    exact lt_of_lt_of_le hNiel
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hω_le))
  exact ⟨hbound1, hbound2, hn_lt⟩

/-- 4a. Nouvelle borne modulaire `a = 1` : `r ∣ q₀^2 + q₀ + 1 + g ∧ r^2 + r + 1 = t * q₀`
⇒ `r ∣ (g + 1) * t^2 + t + 1` et `q₀ ^ 2 < 4 * (g + 3) * r ^ 3`. -/
theorem modular_bound_of_dvd_phi3_add_cofactor_a1
    {q₀ r t g : ℕ} (hr2 : 2 ≤ r) (hg1 : 1 ≤ g)
    (hdvd : r ∣ q₀ ^ 2 + q₀ + 1 + g) (hphi3 : r ^ 2 + r + 1 = t * q₀) :
    r ∣ (g + 1) * t ^ 2 + t + 1 ∧ q₀ ^ 2 < 4 * (g + 3) * r ^ 3 := by
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [zero_mul] at hphi3; nlinarith
    · exact hpos
  have hid : ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) =
      (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) - (((g : ℤ) + 1) * t ^ 2 + t + 1) := by ring
  have hr_dvd_tq : (r : ℤ) ∣ (t * q₀ : ℤ) - 1 := ⟨(r : ℤ) + 1, by
    have h : ((r ^ 2 + r + 1 : ℕ) : ℤ) = ((t * q₀ : ℕ) : ℤ) := by exact_mod_cast hphi3
    push_cast at h; linarith⟩
  have hr_dvd_q : (r : ℤ) ∣ (q₀ : ℤ) ^ 2 + q₀ + 1 + g := by exact_mod_cast hdvd
  have hr_dvd_poly_z : (r : ℤ) ∣ ((g : ℤ) + 1) * t ^ 2 + t + 1 := by
    have h1 : (r : ℤ) ∣ (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) -
        ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) :=
      dvd_sub (dvd_mul_of_dvd_right hr_dvd_q _) (dvd_mul_of_dvd_left hr_dvd_tq _)
    have h2 : (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) -
        ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) = ((g : ℤ) + 1) * t ^ 2 + t + 1 := by linarith
    rwa [h2] at h1
  have hr_dvd_poly : r ∣ (g + 1) * t ^ 2 + t + 1 := by exact_mod_cast hr_dvd_poly_z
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
  exact ⟨hr_dvd_poly, Nat.lt_of_mul_lt_mul_left hmul⟩

/-- 4b. Nouvelle borne modulaire `a = 2` : `r ∣ q₀^2 + q₀ + 1 + g ∧ r^2 + r + 1 = t * q₀^2`
⇒ `r ∣ (g + 1)^2 * t^2 + (2 * g + 1) * t + 1` et `q₀ ^ 4 < 4 * (g + 3) ^ 2 * r ^ 3`. -/
theorem modular_bound_of_dvd_phi3_add_cofactor_a2
    {q₀ r t g : ℕ} (hr2 : 2 ≤ r) (hg1 : 1 ≤ g)
    (hdvd : r ∣ q₀ ^ 2 + q₀ + 1 + g) (hphi3 : r ^ 2 + r + 1 = t * q₀ ^ 2) :
    r ∣ (g + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 ∧ q₀ ^ 4 < 4 * (g + 3) ^ 2 * r ^ 3 := by
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [zero_mul] at hphi3; nlinarith
    · exact hpos
  have hid : (((g : ℤ) + 1) * t + 1 - t * q₀) *
        ((t : ℤ) * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) - (t * (q₀ : ℤ) ^ 2 - 1)) +
      (t : ℤ) * (t * (q₀ : ℤ) ^ 2 - 1) =
      ((g : ℤ) + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := by ring
  have hr_dvd_tq2 : (r : ℤ) ∣ (t : ℤ) * (q₀ : ℤ) ^ 2 - 1 := ⟨(r : ℤ) + 1, by
    have h : ((r ^ 2 + r + 1 : ℕ) : ℤ) = ((t * q₀ ^ 2 : ℕ) : ℤ) := by exact_mod_cast hphi3
    push_cast at h; linarith⟩
  have hr_dvd_q : (r : ℤ) ∣ (q₀ : ℤ) ^ 2 + q₀ + 1 + g := by exact_mod_cast hdvd
  have hr_dvd_poly_z : (r : ℤ) ∣ ((g : ℤ) + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := by
    rw [← hid]
    exact dvd_add
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hr_dvd_q _) hr_dvd_tq2) _)
      (dvd_mul_of_dvd_right hr_dvd_tq2 _)
  have hr_dvd_poly : r ∣ (g + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := by exact_mod_cast hr_dvd_poly_z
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
      _ < (g + 3) ^ 2 * (2 * r ^ 2) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left htq2_lt (by decide)) (by positivity)
      _ = r * (4 * (g + 3) ^ 2 * r ^ 3) := by ring
  exact ⟨hr_dvd_poly, Nat.lt_of_mul_lt_mul_left hmul⟩

/-- 5. Borne modulaire `q_j ∣ Φ₃(q₀) ∧ q_j² + q_j + 1 = t * q₀` :
soit `(q_j = 3 ∧ q₀ = 13 ∧ t = 1)`, soit `(2 ≤ t ∧ q₀ ^ 2 < 8 * q_j ^ 3)`. -/
theorem modular_bound_of_dvd_phi3_and_phi3_eq_mul
    {q₀ qj t : ℕ} (hqj : qj.Prime) (hqj_odd : Odd qj)
    (hqj_phi3 : qj ∣ q₀ ^ 2 + q₀ + 1) (hphi3 : qj ^ 2 + qj + 1 = t * q₀) :
    (qj = 3 ∧ q₀ = 13 ∧ t = 1) ∨ (2 ≤ t ∧ q₀ ^ 2 < 8 * qj ^ 3) := by
  have hqj_ge3 : 3 ≤ qj := by have := hqj.two_le; have := Nat.odd_iff.mp hqj_odd; omega
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [zero_mul] at hphi3; nlinarith
    · exact hpos
  have hid : (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1) - ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) =
      (t : ℤ) ^ 2 + t + 1 := by ring
  have hqj_dvd_tq : (qj : ℤ) ∣ (t * q₀ : ℤ) - 1 := ⟨(qj : ℤ) + 1, by
    have h : ((qj ^ 2 + qj + 1 : ℕ) : ℤ) = ((t * q₀ : ℕ) : ℤ) := by exact_mod_cast hphi3
    push_cast at h; linarith⟩
  have hqj_dvd_q : (qj : ℤ) ∣ (q₀ : ℤ) ^ 2 + q₀ + 1 := by exact_mod_cast hqj_phi3
  have hqj_dvd_t3_z : (qj : ℤ) ∣ (t : ℤ) ^ 2 + t + 1 := by
    rw [← hid]
    exact dvd_sub (dvd_mul_of_dvd_right hqj_dvd_q _) (dvd_mul_of_dvd_left hqj_dvd_tq _)
  have hqj_dvd_t3 : qj ∣ t ^ 2 + t + 1 := by exact_mod_cast hqj_dvd_t3_z
  rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
  · left
    have hqj_dvd3 : qj ∣ 3 := by simpa using hqj_dvd_t3
    have hqj3 : qj = 3 := (Nat.prime_three.eq_one_or_self_of_dvd qj hqj_dvd3).resolve_left hqj.ne_one
    subst hqj3
    exact ⟨rfl, by omega, rfl⟩
  · right
    have hqj_lt : qj < 2 * t ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hqj_dvd_t3) (by nlinarith)
    have htq_lt : t * q₀ < 2 * qj ^ 2 := by nlinarith
    have hmul : qj * q₀ ^ 2 < qj * (8 * qj ^ 3) := by
      calc
        qj * q₀ ^ 2 < (2 * t ^ 2) * q₀ ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hqj_lt (by
            rcases Nat.eq_zero_or_pos q₀ with rfl | hpos
            · simp only [mul_zero] at hphi3; nlinarith
            · exact pow_pos hpos 2)
        _ = 2 * (t * q₀) ^ 2 := by ring
        _ < 2 * (2 * qj ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left htq_lt (by decide)) (by decide)
        _ = qj * (8 * qj ^ 3) := by ring
    exact ⟨ht2, Nat.lt_of_mul_lt_mul_left hmul⟩

/-- 6. **Goormaghtigh complet (`3 ≤ n₂ < n₁` impairs)** sous `EffectiveABC` seul :
si `r₁, r₂` sont premiers `≥ 3`, `3 ≤ n₂ < n₁` impairs et `σ(r₁^(n₁-1)) = σ(r₂^(n₂-1)) = q₁`,
alors `(q₁ : ℝ) < 24 ^ 17 * max (K (1 / 24)) 1 ^ 16`. -/
theorem goormaghtigh_complete_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {r₁ r₂ n₁ n₂ q₁ : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hr₁_ge3 : 3 ≤ r₁) (hr₂_ge3 : 3 ≤ r₂)
    (hn₂_odd : Odd n₂) (hn₁_odd : Odd n₁) (hn₂_ge3 : 3 ≤ n₂) (hn_lt : n₂ < n₁)
    (hσ₁ : σ 1 (r₁ ^ (n₁ - 1)) = q₁) (hσ₂ : σ 1 (r₂ ^ (n₂ - 1)) = q₁) :
    (q₁ : ℝ) < (24 : ℝ) ^ 17 * max (K (1 / 24)) 1 ^ 16 := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  set M : ℝ := max (K (1 / 24)) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hKM : K (1 / 24) ≤ M := le_max_left _ _
  have hpow_lt_sigma : ∀ {r k : ℕ}, r.Prime → 1 ≤ k → r ^ k < σ 1 (r ^ k) := by
    intro r k hr hk
    rw [sigma_one_prime_pow hr, Finset.sum_range_succ]
    have hs : 0 < ∑ i ∈ Finset.range k, r ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr hk⟩
    omega
  have hr_lt : r₁ < r₂ := by
    by_contra hlt
    have hge : r₂ ≤ r₁ := Nat.le_of_not_lt hlt
    have hle_sum : ∑ i ∈ Finset.range n₂, r₂ ^ i ≤ ∑ i ∈ Finset.range n₂, r₁ ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hge i
    have hlt_sum : ∑ i ∈ Finset.range n₂, r₁ ^ i < ∑ i ∈ Finset.range n₁, r₁ ^ i :=
      Finset.sum_lt_sum_of_subset (Finset.range_mono hn_lt.le)
        (Finset.mem_range.mpr (by omega : n₂ < n₁))
        (Finset.mem_range.not.mpr (by omega : ¬ (n₂ < n₂)))
        (pow_pos hr₁.pos n₂) (fun _ _ _ ↦ Nat.zero_le _)
    have h1 : σ 1 (r₁ ^ (n₁ - 1)) = ∑ i ∈ Finset.range n₁, r₁ ^ i := by
      rw [sigma_one_prime_pow hr₁, Nat.sub_add_cancel (by omega : 1 ≤ n₁)]
    have h2 : σ 1 (r₂ ^ (n₂ - 1)) = ∑ i ∈ Finset.range n₂, r₂ ^ i := by
      rw [sigma_one_prime_pow hr₂, Nat.sub_add_cancel (by omega : 1 ≤ n₂)]
    omega
  have hgeom₁ : 1 + (r₁ - 1) * q₁ = r₁ ^ n₁ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr₁ (n₁ - 1)
    rwa [hσ₁, Nat.sub_add_cancel (by omega : 1 ≤ n₁)] at h
  have hgeom₂ : 1 + (r₂ - 1) * q₁ = r₂ ^ n₂ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr₂ (n₂ - 1)
    rwa [hσ₂, Nat.sub_add_cancel (by omega : 1 ≤ n₂)] at h
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (pow_pos hr₁.pos _) (hσ₁ ▸ (hpow_lt_sigma hr₁ (by omega)).le)
  rcases (by rcases hn₂_odd with ⟨a, ha⟩; omega : n₂ = 3 ∨ 5 ≤ n₂) with rfl | hn₂_ge5
  · -- `n₂ = 3`
    have hq₁_eq2 : q₁ = r₂ ^ 2 + r₂ + 1 := by
      rw [← hσ₂, show (3 : ℕ) - 1 = 2 by decide, sigma_one_prime_pow hr₂]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    rcases (by rcases hn₁_odd with ⟨b, hb⟩; omega : n₁ = 5 ∨ 7 ≤ n₁) with rfl | hn₁_ge7
    · -- `(n₂ = 3, n₁ = 5)` : impossible en pur `ℕ` pour `3 ≤ r₁`
      exfalso
      have hq₁_eq4 : q₁ = r₁ ^ 4 + r₁ ^ 3 + r₁ ^ 2 + r₁ + 1 := by
        rw [← hσ₁, show (5 : ℕ) - 1 = 4 by decide, sigma_one_prime_pow hr₁]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hsq : (2 * r₂ + 1) ^ 2 = 4 * (r₁ ^ 4 + r₁ ^ 3 + r₁ ^ 2 + r₁ + 1) - 3 := by
        have h4 : (2 * r₂ + 1) ^ 2 + 3 = 4 * (r₂ ^ 2 + r₂ + 1) := by ring
        rw [← hq₁_eq2, hq₁_eq4] at h4; omega
      have hlo : (2 * r₁ ^ 2 + r₁) ^ 2 < (2 * r₂ + 1) ^ 2 := by
        have : (2 * r₁ ^ 2 + r₁) ^ 2 + 3 < 4 * (r₁ ^ 4 + r₁ ^ 3 + r₁ ^ 2 + r₁ + 1) := by nlinarith
        omega
      have hhi : (2 * r₂ + 1) ^ 2 < (2 * r₁ ^ 2 + r₁ + 1) ^ 2 := by
        have : 4 * (r₁ ^ 4 + r₁ ^ 3 + r₁ ^ 2 + r₁ + 1) < (2 * r₁ ^ 2 + r₁ + 1) ^ 2 + 3 := by nlinarith
        omega
      have h1 : 2 * r₁ ^ 2 + r₁ < 2 * r₂ + 1 := by nlinarith
      have h2 : 2 * r₂ + 1 < 2 * r₁ ^ 2 + r₁ + 1 := by nlinarith
      omega
    · -- `(n₂ = 3, 7 ≤ n₁)` : `(r₁ - 1) * (2 * r₂ + 1)^2 + (3 * r₁ + 1) = 4 * r₁^n₁`, `G ∣ 4`
      set A : ℕ := (r₁ - 1) * (2 * r₂ + 1) ^ 2
      set B : ℕ := 3 * r₁ + 1
      set C : ℕ := 4 * r₁ ^ n₁
      have hABC_eq : A + B = C := by
        have h4 : 4 * (r₁ - 1) * q₁ + 4 = 4 * r₁ ^ n₁ := by linarith
        have hsq : 4 * (r₁ - 1) * (r₂ ^ 2 + r₂ + 1) + 4 =
            (r₁ - 1) * (2 * r₂ + 1) ^ 2 + (3 * r₁ + 1) := by zify [show 1 ≤ r₁ by omega]; ring
        rw [← hq₁_eq2] at hsq
        dsimp only [A, B, C]; linarith
      have hA_pos : 0 < A := Nat.mul_pos (by omega) (by positivity)
      have hB_pos : 0 < B := by omega
      set G : ℕ := Nat.gcd A B
      have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
      have hG_dvd_A : G ∣ A := Nat.gcd_dvd_left A B
      have hG_dvd_B : G ∣ B := Nat.gcd_dvd_right A B
      have hG_dvd_C : G ∣ C := hABC_eq ▸ dvd_add hG_dvd_A hG_dvd_B
      have hcop_G_r1 : Nat.Coprime G r₁ := by
        refine hr₁.coprime_iff_not_dvd.mpr (fun hd ↦ ?_) |>.symm
        have hr1_dvd_B : r₁ ∣ 3 * r₁ + 1 := dvd_trans hd hG_dvd_B
        have hr1_dvd_1 : r₁ ∣ 1 := (Nat.dvd_add_right (dvd_mul_left r₁ 3)).mp hr1_dvd_B
        exact hr₁.not_dvd_one hr1_dvd_1
      have hG_dvd_4 : G ∣ 4 := (hcop_G_r1.pow_right n₁).dvd_of_dvd_mul_right hG_dvd_C
      have hG_le4 : G ≤ 4 := Nat.le_of_dvd (by decide) hG_dvd_4
      set a := A / G; set b := B / G; set c := C / G
      have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hA_pos hG_dvd_A) hG_pos
      have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hB_pos hG_dvd_B) hG_pos
      have hab_eq : a + b = c := Nat.mul_left_cancel hG_pos (by
        rw [mul_add, Nat.mul_div_cancel' hG_dvd_A, Nat.mul_div_cancel' hG_dvd_B,
          Nat.mul_div_cancel' hG_dvd_C, hABC_eq])
      have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hG_pos
      have hc_ge : r₁ ^ n₁ ≤ c := by
        have h1 : G * r₁ ^ n₁ ≤ C := by dsimp only [C]; exact Nat.mul_le_mul_right _ hG_le4
        rw [← Nat.mul_div_cancel' hG_dvd_C] at h1
        exact Nat.le_of_mul_le_mul_left h1 hG_pos
      set R_bnd : ℕ := 2 * r₁ * (r₁ - 1) * (3 * r₁ + 1) * (2 * r₂ + 1)
      have hRbnd_pos : 0 < R_bnd :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hr₁.pos) (by omega)) (by omega)) (by omega)
      have hrad_le : radical (a * b * c) ≤ R_bnd := by
        have habc_dvd : a * b * c ∣ A * B * C :=
          mul_dvd_mul (mul_dvd_mul ⟨G, (Nat.mul_div_cancel' hG_dvd_A).symm.trans (mul_comm _ _)⟩
            ⟨G, (Nat.mul_div_cancel' hG_dvd_B).symm.trans (mul_comm _ _)⟩)
            ⟨G, (Nat.mul_div_cancel' hG_dvd_C).symm.trans (mul_comm _ _)⟩
        refine radical_le_of_prime_dvd_e1 hRbnd_pos fun p hp hpd ↦ ?_
        have hpABC := dvd_trans hpd habc_dvd
        dsimp only [A, B, C, R_bnd] at hpABC ⊢
        rcases hp.dvd_mul.mp hpABC with hpAB | hpC
        · rcases hp.dvd_mul.mp hpAB with hpA | hpB
          · rcases hp.dvd_mul.mp hpA with hpr1 | hpr2
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpr1 _) _) _
            · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpr2) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpB _) _
        · rcases hp.dvd_mul.mp hpC with hp4 | hpr1p
          · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left hp2 _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpr1p) _) _) _) _
      have h2r2_sq : (2 * r₂ + 1) ^ 2 < 9 * r₁ ^ (n₁ - 1) := by
        have h1 : (2 * r₂ + 1) ^ 2 < 4 * q₁ := by
          have : (2 * r₂ + 1) ^ 2 + 3 = 4 * (r₂ ^ 2 + r₂ + 1) := by ring
          rw [← hq₁_eq2] at this; omega
        have h2 : q₁ < 2 * r₁ ^ (n₁ - 1) := by
          have : (r₁ - 1) * q₁ < r₁ ^ n₁ := by omega
          have hle : r₁ ≤ 2 * (r₁ - 1) := by omega
          have : r₁ ^ n₁ = r₁ ^ (n₁ - 1) * r₁ := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n₁)]
          nlinarith
        omega
      have hRbnd_sq : R_bnd ^ 2 < 576 * r₁ ^ (n₁ + 5) := by
        have h1 : 2 * r₁ * (r₁ - 1) * (3 * r₁ + 1) < 8 * r₁ ^ 3 := by
          have ha : r₁ - 1 < r₁ := by omega
          have hb : 3 * r₁ + 1 < 4 * r₁ := by omega
          have hc : (r₁ - 1) * (3 * r₁ + 1) < r₁ * (4 * r₁) := Nat.mul_lt_mul'' ha hb
          calc
            2 * r₁ * (r₁ - 1) * (3 * r₁ + 1) = (2 * r₁) * ((r₁ - 1) * (3 * r₁ + 1)) := by ring
            _ < (2 * r₁) * (r₁ * (4 * r₁)) := Nat.mul_lt_mul_of_pos_left hc (by omega)
            _ = 8 * r₁ ^ 3 := by ring
        have hsq1 : (2 * r₁ * (r₁ - 1) * (3 * r₁ + 1)) ^ 2 < (8 * r₁ ^ 3) ^ 2 :=
          Nat.pow_lt_pow_left h1 (by decide)
        calc
          R_bnd ^ 2 = (2 * r₁ * (r₁ - 1) * (3 * r₁ + 1)) ^ 2 * (2 * r₂ + 1) ^ 2 := by
            dsimp only [R_bnd]; ring
          _ < (8 * r₁ ^ 3) ^ 2 * (9 * r₁ ^ (n₁ - 1)) :=
              Nat.mul_lt_mul'' hsq1 h2r2_sq
          _ = 576 * (r₁ ^ 6 * r₁ ^ (n₁ - 1)) := by ring
          _ = 576 * r₁ ^ (n₁ + 5) := by rw [← pow_add, show 6 + (n₁ - 1) = n₁ + 5 by omega]
      have habc := (hABC (1 / 24) (by norm_num)).2 a b c ha_pos hb_pos hab_eq hcop
      have hc_lt : (r₁ : ℝ) ^ n₁ < M * (R_bnd : ℝ) ^ (25 / 24 : ℝ) := by
        have h1 : (r₁ : ℝ) ^ n₁ ≤ (c : ℝ) := by exact_mod_cast hc_ge
        have h2 : (radical (a * b * c) : ℝ) ^ (1 + 1 / 24 : ℝ) ≤ (R_bnd : ℝ) ^ (25 / 24 : ℝ) := by
          rw [show (1 : ℝ) + 1 / 24 = 25 / 24 by norm_num]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le habc (mul_le_mul hKM h2 (by positivity) (by positivity)))
      have hpow48 := pow_lt_pow_left₀ hc_lt (by positivity) (by decide : 48 ≠ 0)
      have h48_rhs : (M * (R_bnd : ℝ) ^ (25 / 24 : ℝ)) ^ 48 = M ^ 48 * ((R_bnd : ℝ) ^ 2) ^ 25 := by
        rw [mul_pow, ← Real.rpow_natCast ((R_bnd : ℝ) ^ _) 48, ← Real.rpow_mul (Nat.cast_nonneg _),
          show (25 / 24 : ℝ) * (48 : ℕ) = (50 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul]
      rw [← pow_mul, h48_rhs] at hpow48
      have hR_pow : ((R_bnd : ℝ) ^ 2) ^ 25 < ((24 : ℝ) ^ 2 * (r₁ : ℝ) ^ (n₁ + 5)) ^ 25 := by
        refine pow_lt_pow_left₀ ?_ (by positivity) (by decide : 25 ≠ 0)
        have hcast : ((R_bnd ^ 2 : ℕ) : ℝ) < ((576 * r₁ ^ (n₁ + 5) : ℕ) : ℝ) := by exact_mod_cast hRbnd_sq
        push_cast at hcast
        rwa [show (576 : ℝ) = (24 : ℝ) ^ 2 by norm_num] at hcast
      have h48_bound : (r₁ : ℝ) ^ (48 * n₁) < (24 : ℝ) ^ 50 * M ^ 48 * (r₁ : ℝ) ^ (25 * n₁ + 125) := by
        have h1 := lt_trans hpow48 (mul_lt_mul_of_pos_left hR_pow (by positivity))
        rw [mul_pow, ← pow_mul, ← pow_mul] at h1
        have he1 : n₁ * 48 = 48 * n₁ := Nat.mul_comm n₁ 48
        have he2 : 2 * 25 = 50 := rfl
        have he3 : (n₁ + 5) * 25 = 25 * n₁ + 125 := by ring
        rw [he1, he2, he3] at h1
        have hrew : M ^ 48 * ((24 : ℝ) ^ 50 * (r₁ : ℝ) ^ (25 * n₁ + 125)) =
            (24 : ℝ) ^ 50 * M ^ 48 * (r₁ : ℝ) ^ (25 * n₁ + 125) := by
          rw [← mul_assoc, mul_comm (M ^ 48) ((24 : ℝ) ^ 50)]
        rwa [hrew] at h1
      have hq1_lt_rn : q₁ < r₁ ^ n₁ := by
        have : (r₁ - 1) * q₁ < r₁ ^ n₁ := by omega
        have : 1 ≤ r₁ - 1 := by omega
        nlinarith
      have h3n_le : 3 * n₁ + (25 * n₁ + 125) ≤ 48 * n₁ := by omega
      have hq1_3 : (q₁ : ℝ) ^ 3 < ((24 : ℝ) ^ 17 * M ^ 16) ^ 3 := by
        have hr_pos : (0 : ℝ) < (r₁ : ℝ) ^ (25 * n₁ + 125) := pow_pos (Nat.cast_pos.mpr hr₁.pos) _
        have hle_r : (r₁ : ℝ) ^ (3 * n₁) * (r₁ : ℝ) ^ (25 * n₁ + 125) ≤ (r₁ : ℝ) ^ (48 * n₁) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hr₁.one_le) h3n_le
        have hlt_r3 : (r₁ : ℝ) ^ (3 * n₁) < (24 : ℝ) ^ 50 * M ^ 48 :=
          lt_of_mul_lt_mul_right (lt_of_le_of_lt hle_r h48_bound) hr_pos.le
        have hq3_r : (q₁ : ℝ) ^ 3 < (r₁ : ℝ) ^ (3 * n₁) := by
          rw [show 3 * n₁ = n₁ * 3 by ring, pow_mul]
          exact pow_lt_pow_left₀ (by exact_mod_cast hq1_lt_rn) (Nat.cast_nonneg _) (by decide)
        have h24le : (24 : ℝ) ^ 50 ≤ ((24 : ℝ) ^ 17) ^ 3 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hMeq : M ^ 48 = (M ^ 16) ^ 3 := by rw [← pow_mul]
        calc
          (q₁ : ℝ) ^ 3 < (r₁ : ℝ) ^ (3 * n₁) := hq3_r
          _ < (24 : ℝ) ^ 50 * M ^ 48 := hlt_r3
          _ ≤ ((24 : ℝ) ^ 17) ^ 3 * (M ^ 16) ^ 3 := by
              rw [hMeq]; exact mul_le_mul_of_nonneg_right h24le (by positivity)
          _ = ((24 : ℝ) ^ 17 * M ^ 16) ^ 3 := by rw [← mul_pow]
      exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hq1_3
  · -- `5 ≤ n₂ < n₁` (donc `7 ≤ n₁`) : `A + B = C`, division par `G = gcd(r₁ - 1, r₂ - r₁)`
    have hn₁_ge7 : 7 ≤ n₁ := by rcases hn₁_odd with ⟨b, hb⟩; omega
    set A : ℕ := r₂ ^ n₂ * (r₁ - 1)
    set B : ℕ := r₂ - r₁
    set C : ℕ := r₁ ^ n₁ * (r₂ - 1)
    have hABC_eq : A + B = C := by
      dsimp only [A, B, C]; rw [← hgeom₁, ← hgeom₂]
      zify [show 1 ≤ r₁ by omega, show r₁ ≤ r₂ by omega, show 1 ≤ r₂ by omega]; ring
    have hA_pos : 0 < A := Nat.mul_pos (pow_pos hr₂.pos n₂) (by omega)
    have hB_pos : 0 < B := by dsimp only [B]; omega
    set G : ℕ := Nat.gcd A B
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
    have hG_dvd_A : G ∣ A := Nat.gcd_dvd_left A B
    have hG_dvd_B : G ∣ B := Nat.gcd_dvd_right A B
    have hG_dvd_C : G ∣ C := hABC_eq ▸ dvd_add hG_dvd_A hG_dvd_B
    have hcop_r2_B : Nat.Coprime r₂ B := by
      refine hr₂.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have hr2_dvd_r1 : r₂ ∣ r₁ := by
        have : r₁ + B = r₂ := by dsimp only [B]; omega
        exact (Nat.dvd_add_left hd).mp (this.symm ▸ dvd_rfl)
      have := Nat.le_of_dvd hr₁.pos hr2_dvd_r1; omega
    have hG_dvd_r1m : G ∣ r₁ - 1 := by
      have hcop_G_r2 : Nat.Coprime G r₂ := (hcop_r2_B.coprime_dvd_right hG_dvd_B).symm
      exact (hcop_G_r2.pow_right n₂).dvd_of_dvd_mul_left hG_dvd_A
    have hG_dvd_r2m : G ∣ r₂ - 1 := by
      have : (r₁ - 1) + B = r₂ - 1 := by dsimp only [B]; omega
      rw [← this]; exact dvd_add hG_dvd_r1m hG_dvd_B
    set a := A / G; set b := B / G; set c := C / G
    have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hA_pos hG_dvd_A) hG_pos
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hB_pos hG_dvd_B) hG_pos
    have hab_eq : a + b = c := Nat.mul_left_cancel hG_pos (by
      rw [mul_add, Nat.mul_div_cancel' hG_dvd_A, Nat.mul_div_cancel' hG_dvd_B,
        Nat.mul_div_cancel' hG_dvd_C, hABC_eq])
    have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hG_pos
    have ha_eq : a = r₂ ^ n₂ * ((r₁ - 1) / G) := Nat.mul_div_assoc (r₂ ^ n₂) hG_dvd_r1m
    have hc_eq : c = r₁ ^ n₁ * ((r₂ - 1) / G) := Nat.mul_div_assoc (r₁ ^ n₁) hG_dvd_r2m
    set R_bnd : ℕ := r₁ * r₂ * ((r₁ - 1) / G) * (B / G) * ((r₂ - 1) / G)
    have hRbnd_pos : 0 < R_bnd :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr₁.pos hr₂.pos)
        (Nat.div_pos (Nat.le_of_dvd (by omega) hG_dvd_r1m) hG_pos)) hb_pos)
        (Nat.div_pos (Nat.le_of_dvd (by omega) hG_dvd_r2m) hG_pos)
    have hrad_le : radical (a * b * c) ≤ R_bnd := by
      refine radical_le_of_prime_dvd_e1 hRbnd_pos fun p hp hpd ↦ ?_
      rw [ha_eq, hc_eq] at hpd
      dsimp only [R_bnd]
      rcases hp.dvd_mul.mp hpd with hpab | hpc
      · rcases hp.dvd_mul.mp hpab with hpa | hpb
        · rcases hp.dvd_mul.mp hpa with hpr2 | hpr1m
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpr2) _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpr1m _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb _) _
      · rcases hp.dvd_mul.mp hpc with hpr1 | hpr2m
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpr1) _) _) _) _
        · exact dvd_mul_of_dvd_right hpr2m _
    have hG3R_lt : G ^ 3 * R_bnd < r₁ ^ 2 * r₂ ^ 3 := by
      have h1 : G ^ 3 * R_bnd = r₁ * r₂ * (r₁ - 1) * B * (r₂ - 1) := by
        dsimp only [R_bnd]
        calc
          G ^ 3 * (r₁ * r₂ * ((r₁ - 1) / G) * (B / G) * ((r₂ - 1) / G))
              = r₁ * r₂ * (G * ((r₁ - 1) / G)) * (G * (B / G)) * (G * ((r₂ - 1) / G)) := by ring
          _ = r₁ * r₂ * (r₁ - 1) * B * (r₂ - 1) := by
              rw [Nat.mul_div_cancel' hG_dvd_r1m, Nat.mul_div_cancel' hG_dvd_B,
                Nat.mul_div_cancel' hG_dvd_r2m]
      rw [h1]
      have hlt1 : (r₁ - 1) * B < r₁ * r₂ := Nat.mul_lt_mul'' (by omega) (by dsimp only [B]; omega)
      have hlt2 : (r₁ - 1) * B * (r₂ - 1) < r₁ * r₂ * r₂ :=
        Nat.mul_lt_mul'' hlt1 (by omega)
      calc
        r₁ * r₂ * (r₁ - 1) * B * (r₂ - 1) = (r₁ * r₂) * ((r₁ - 1) * B * (r₂ - 1)) := by ring
        _ < (r₁ * r₂) * (r₁ * r₂ * r₂) := Nat.mul_lt_mul_of_pos_left hlt2 (Nat.mul_pos hr₁.pos hr₂.pos)
        _ = r₁ ^ 2 * r₂ ^ 3 := by ring
    have h4Gc : r₁ * r₂ * q₁ < 4 * G * c := by
      have hGc : G * c = r₁ ^ n₁ * (r₂ - 1) := Nat.mul_div_cancel' hG_dvd_C
      rw [mul_assoc 4 G c, hGc, ← hgeom₁]
      have h1 : r₁ ≤ 2 * (r₁ - 1) := by omega
      have h2 : r₂ ≤ 2 * (r₂ - 1) := by omega
      have h3 : r₁ * r₂ * q₁ ≤ 4 * ((r₁ - 1) * q₁ * (r₂ - 1)) := by
        calc
          r₁ * r₂ * q₁ ≤ (2 * (r₁ - 1)) * (2 * (r₂ - 1)) * q₁ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
          _ = 4 * ((r₁ - 1) * q₁ * (r₂ - 1)) := by ring
      have h4 : (r₁ - 1) * q₁ * (r₂ - 1) < (1 + (r₁ - 1) * q₁) * (r₂ - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    have habc := (hABC (1 / 24) (by norm_num)).2 a b c ha_pos hb_pos hab_eq hcop
    have hc24 : (c : ℝ) ^ 24 < M ^ 24 * (R_bnd : ℝ) ^ 25 := by
      have h1 : (c : ℝ) < M * (R_bnd : ℝ) ^ (25 / 24 : ℝ) := by
        have hr2 : (radical (a * b * c) : ℝ) ^ (1 + 1 / 24 : ℝ) ≤ (R_bnd : ℝ) ^ (25 / 24 : ℝ) := by
          rw [show (1 : ℝ) + 1 / 24 = 25 / 24 by norm_num]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)
        exact lt_of_lt_of_le habc (mul_le_mul hKM hr2 (by positivity) (by positivity))
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 24 ≠ 0)
      rw [mul_pow, ← Real.rpow_natCast ((R_bnd : ℝ) ^ _) 24, ← Real.rpow_mul (Nat.cast_nonneg _),
        show (25 / 24 : ℝ) * (24 : ℕ) = (25 : ℕ) by norm_num, Real.rpow_natCast] at h2
      exact h2
    have hq24 : (q₁ : ℝ) ^ 24 < (4 : ℝ) ^ 24 * M ^ 24 * (r₁ : ℝ) ^ 26 * (r₂ : ℝ) ^ 51 := by
      have hG1 : (1 : ℝ) ≤ (G : ℝ) := Nat.one_le_cast.mpr hG_pos
      have hG_pow : (G : ℝ) ^ 24 ≤ (G : ℝ) ^ 75 := pow_le_pow_right₀ hG1 (by decide)
      have h1 : ((r₁ : ℝ) * (r₂ : ℝ) * (q₁ : ℝ)) ^ 24 < (4 : ℝ) ^ 24 * (G : ℝ) ^ 24 * (c : ℝ) ^ 24 := by
        have hlt : (r₁ : ℝ) * (r₂ : ℝ) * (q₁ : ℝ) < 4 * (G : ℝ) * (c : ℝ) := by exact_mod_cast h4Gc
        have hp := pow_lt_pow_left₀ hlt (by positivity) (by decide : 24 ≠ 0)
        simpa only [mul_pow] using hp
      have h2 : (4 : ℝ) ^ 24 * (G : ℝ) ^ 24 * (c : ℝ) ^ 24 <
          (4 : ℝ) ^ 24 * M ^ 24 * ((G : ℝ) ^ 3 * (R_bnd : ℝ)) ^ 25 := by
        calc
          (4 : ℝ) ^ 24 * (G : ℝ) ^ 24 * (c : ℝ) ^ 24
              ≤ (4 : ℝ) ^ 24 * (G : ℝ) ^ 75 * (c : ℝ) ^ 24 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_pow (by positivity)) (by positivity)
          _ < (4 : ℝ) ^ 24 * (G : ℝ) ^ 75 * (M ^ 24 * (R_bnd : ℝ) ^ 25) :=
                mul_lt_mul_of_pos_left hc24 (by positivity)
          _ = (4 : ℝ) ^ 24 * M ^ 24 * ((G : ℝ) ^ 3 * (R_bnd : ℝ)) ^ 25 := by
                rw [mul_pow, ← pow_mul]; ring
      have h3 : ((G : ℝ) ^ 3 * (R_bnd : ℝ)) ^ 25 < ((r₁ : ℝ) ^ 2 * (r₂ : ℝ) ^ 3) ^ 25 := by
        refine pow_lt_pow_left₀ ?_ (by positivity) (by decide : 25 ≠ 0)
        exact_mod_cast hG3R_lt
      have h4 : ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 * (q₁ : ℝ) ^ 24 <
          ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 * ((4 : ℝ) ^ 24 * M ^ 24 * (r₁ : ℝ) ^ 26 * (r₂ : ℝ) ^ 51) := by
        have ht := lt_trans (lt_trans h1 h2) (mul_lt_mul_of_pos_left h3 (by positivity))
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at ht
        have hL : (r₁ : ℝ) ^ 24 * (r₂ : ℝ) ^ 24 * (q₁ : ℝ) ^ 24 = ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 * (q₁ : ℝ) ^ 24 := by
          rw [mul_pow]
        have hR : (4 : ℝ) ^ 24 * M ^ 24 * ((r₁ : ℝ) ^ (2 * 25) * (r₂ : ℝ) ^ (3 * 25)) =
            ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 * ((4 : ℝ) ^ 24 * M ^ 24 * (r₁ : ℝ) ^ 26 * (r₂ : ℝ) ^ 51) := by
          have hr1e : (r₁ : ℝ) ^ (2 * 25) = (r₁ : ℝ) ^ 24 * (r₁ : ℝ) ^ 26 := by rw [← pow_add]
          have hr2e : (r₂ : ℝ) ^ (3 * 25) = (r₂ : ℝ) ^ 24 * (r₂ : ℝ) ^ 51 := by rw [← pow_add]
          rw [hr1e, hr2e, mul_pow]; ring
        rw [hL, hR] at ht; exact ht
      have hr12_pos : (0 : ℝ) < ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 :=
        pow_pos (mul_pos (Nat.cast_pos.mpr hr₁.pos) (Nat.cast_pos.mpr hr₂.pos)) 24
      exact lt_of_mul_lt_mul_left h4 hr12_pos.le
    have hr1_6 : (r₁ : ℝ) ^ 6 < (q₁ : ℝ) := by
      have h1 : r₁ ^ 6 ≤ r₁ ^ (n₁ - 1) := Nat.pow_le_pow_right hr₁.pos (by omega)
      have h2 : r₁ ^ (n₁ - 1) < q₁ := hσ₁ ▸ hpow_lt_sigma hr₁ (by omega)
      exact_mod_cast lt_of_le_of_lt h1 h2
    have hr2_4 : (r₂ : ℝ) ^ 4 < (q₁ : ℝ) := by
      have h1 : r₂ ^ 4 ≤ r₂ ^ (n₂ - 1) := Nat.pow_le_pow_right hr₂.pos (by omega)
      have h2 : r₂ ^ (n₂ - 1) < q₁ := hσ₂ ▸ hpow_lt_sigma hr₂ (by omega)
      exact_mod_cast lt_of_le_of_lt h1 h2
    have hq83 : (q₁ : ℝ) ^ 83 < (128 * M ^ 4) ^ 83 := by
      have hp12 := pow_lt_pow_left₀ hq24 (by positivity) (by decide : 12 ≠ 0)
      have hr1_312 : (r₁ : ℝ) ^ 312 < (q₁ : ℝ) ^ 52 := by
        rw [show (312 : ℕ) = 6 * 52 by decide, pow_mul]
        exact pow_lt_pow_left₀ hr1_6 (by positivity) (by decide)
      have hr2_612 : (r₂ : ℝ) ^ 612 < (q₁ : ℝ) ^ 153 := by
        rw [show (612 : ℕ) = 4 * 153 by decide, pow_mul]
        exact pow_lt_pow_left₀ hr2_4 (by positivity) (by decide)
      have hprod_lt : (r₁ : ℝ) ^ 312 * (r₂ : ℝ) ^ 612 < (q₁ : ℝ) ^ 205 := by
        have h := mul_lt_mul'' hr1_312 hr2_612 (by positivity) (by positivity)
        rwa [← pow_add] at h
      have hq288 : (q₁ : ℝ) ^ 205 * (q₁ : ℝ) ^ 83 < (q₁ : ℝ) ^ 205 * ((4 : ℝ) ^ 288 * M ^ 288) := by
        rw [← pow_add]
        have hrew : ((4 : ℝ) ^ 24 * M ^ 24 * (r₁ : ℝ) ^ 26 * (r₂ : ℝ) ^ 51) ^ 12 =
            ((4 : ℝ) ^ 288 * M ^ 288) * ((r₁ : ℝ) ^ 312 * (r₂ : ℝ) ^ 612) := by
          simp only [mul_pow, ← pow_mul]
          rw [mul_assoc ((4 : ℝ) ^ 288 * M ^ 288)]
        rw [← pow_mul, hrew] at hp12
        have hstep := lt_trans hp12 (mul_lt_mul_of_pos_left hprod_lt (by positivity))
        rwa [mul_comm ((4 : ℝ) ^ 288 * M ^ 288) ((q₁ : ℝ) ^ 205)] at hstep
      have hq205_pos : (0 : ℝ) < (q₁ : ℝ) ^ 205 := pow_pos (Nat.cast_pos.mpr hq₁_pos) 205
      have hq83_raw : (q₁ : ℝ) ^ 83 < (4 : ℝ) ^ 288 * M ^ 288 :=
        lt_of_mul_lt_mul_left hq288 hq205_pos.le
      have h4le : (4 : ℝ) ^ 288 ≤ (128 : ℝ) ^ 83 := by
        have h1 : (4 : ℝ) ^ 288 = (2 : ℝ) ^ 576 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        have h128 : (128 : ℝ) ^ 83 = (2 : ℝ) ^ 581 := by
          rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← pow_mul]
        rw [h1, h128]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have hMle : M ^ 288 ≤ (M ^ 4) ^ 83 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
      calc
        (q₁ : ℝ) ^ 83 < (4 : ℝ) ^ 288 * M ^ 288 := hq83_raw
        _ ≤ (128 : ℝ) ^ 83 * (M ^ 4) ^ 83 := mul_le_mul h4le hMle (by positivity) (by positivity)
        _ = (128 * M ^ 4) ^ 83 := by rw [← mul_pow]
    have hq_lt1 : (q₁ : ℝ) < 128 * M ^ 4 := lt_of_pow_lt_pow_left₀ 83 (by positivity) hq83
    have hc_le : (128 : ℝ) ≤ (24 : ℝ) ^ 17 := by
      have h1 : (128 : ℝ) ≤ (24 : ℝ) ^ 2 := by norm_num
      exact le_trans h1 (pow_le_pow_right₀ (by norm_num) (by decide))
    have hm_le : M ^ 4 ≤ M ^ 16 := pow_le_pow_right₀ hM1 (by decide)
    exact lt_of_lt_of_le hq_lt1 (mul_le_mul hc_le hm_le (by positivity) (by positivity))

end ProbeT17S29_1
"""


PROBE_2 = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoTwoComplete

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace ProbeT17S29_2

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem m_pos_g1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_g1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_g1 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_g1 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prime_mem_m_of_mem_index_g1 {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_g1 P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_g1 P).ne').mp hq_m⟩

private theorem bound_n_of_rad_bound_g1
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

private theorem q0_lt_two_mul_pow_g1 {q₀ qj ej : ℕ} (hqj : qj.Prime)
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
  exact lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_g1 hqj (2 * ej)) hdvd) hσ_lt

private theorem not_dvd_phi3_g1 {q₀ : ℕ} (hq₀ : q₀.Prime) (hmod : q₀ % 3 = 2)
    (r : ℕ) : ¬ (q₀ ∣ r ^ 2 + r + 1) := by
  intro hdvd
  have : Fact q₀.Prime := ⟨hq₀⟩
  have hr3 : (r : ZMod q₀) ^ 3 = 1 := by
    have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp (by linear_combination ((r : ZMod q₀) - 1) * h0)
  have hr_ne0 : (r : ZMod q₀) ≠ 0 := by
    intro hr0; rw [hr0, zero_pow (by decide : 3 ≠ 0)] at hr3; exact zero_ne_one hr3
  have hflt : (r : ZMod q₀) ^ (q₀ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
  have hq_div : q₀ - 1 = 3 * ((q₀ - 1) / 3) + 1 := by omega
  have hr_eq1 : (r : ZMod q₀) = 1 := by
    rw [hq_div, pow_add, pow_mul, hr3, one_pow, one_mul, pow_one] at hflt; exact hflt
  have h3_zero : (3 : ZMod q₀) = 0 := by
    have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0; rw [hr_eq1] at h0; linear_combination h0
  have hq_eq3 : q₀ = 3 := (Nat.prime_three.eq_one_or_self_of_dvd q₀
    ((ZMod.natCast_eq_zero_iff 3 q₀).mp (by simpa using h3_zero))).resolve_left hq₀.ne_one
  omega

private theorem factorization_prod_apply_g1 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem prod_lt_prod_nat_of_nonempty_g1 {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hs : s.Nonempty) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.prod_singleton] using hfg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact Nat.mul_lt_mul'' (hfg a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))

private theorem sigma_prod_prime_pows_g1 (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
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

/-- **Percée `T17-A1` — Fermeture 100 % de `P.α = 1 ∧ e₀ = 1 ∧ g = 1` (TOUT `k ≥ 1`, `N = 32`)**
sous `JointRadicalBoundStmt` seul, réutilisant `mixedEq2EvalPoint` & `mixedEq2ExtraEvalPoint` ! -/
theorem lock_c_any_k_e0_one_g1_complete_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly_B : MvPolynomial (Fin k) ℚ) (Poly_A : MvPolynomial (Fin (k + 1)) ℚ) (B_fin : ℕ),
      Poly_B ≠ 0 ∧ Poly_A ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        eulerGeneratorCofactor P (q i₀) = 1 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly_B ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A ≠ 0) →
        n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly_A, C_A, hPA_ne, hCA_pos, hmasterA⟩ :=
    lock_c_mixed_eq2_extra_jrb_pow2N_master hJ k 32 (by decide)
  obtain ⟨Poly_B, C_B, hPB_ne, hCB_pos, hmasterB⟩ :=
    lock_c_mixed_eq2_jrb_pow2N_master hJ k 32 (by decide)
  set M_A : ℝ := max C_A 1
  set M_B : ℝ := max C_B 1
  have hMA1 : (1 : ℝ) ≤ M_A := le_max_right _ _
  have hMB1 : (1 : ℝ) ≤ M_B := le_max_right _ _
  obtain ⟨B_A, hBA⟩ := bound_n_of_rad_bound_g1 K hABC (Nat.ceil ((2 : ℝ) ^ 11 * M_A ^ 10))
  obtain ⟨B_B, hBB⟩ := bound_n_of_rad_bound_g1 K hABC (Nat.ceil ((2 : ℝ) ^ 8 * M_B ^ 7))
  set B_Niel : ℕ := 2 ^ (4 ^ (k + 1))
  set B_fin : ℕ := max (max B_A B_B) B_Niel
  refine ⟨Poly_B, Poly_A, B_fin, hPB_ne, hPA_ne,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hg1 hneB hneA ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_g1 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_g1 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_g1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hp_eq : P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1
    rw [hg1, mul_one, he0, mul_one, sigma_one_prime_pow hq₀_p] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith [h]
  have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm] using h
  -- Cas `q₀ = 3` (100 % pur `ℕ` via Nielsen !)
  by_cases hq0_3 : q₀ = 3
  · have hp13 : P.p = 13 := by rw [hp_eq, hq0_3]; decide
    have hv1 : P.v = 1 := by
      have h14 : 2 * P.s * P.v ^ 2 = 14 := by rw [hp13] at hp1; exact hp1.symm
      have h7 : P.s * P.v ^ 2 = 7 := by
        have : 2 * (P.s * P.v ^ 2) = 2 * 7 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
      have hv_le : P.v ^ 2 ≤ 7 := by have := P.hs_pos; nlinarith
      have := P.hv_pos
      rcases (by omega : P.v = 1 ∨ 2 ≤ P.v) with h1 | h2
      · exact h1
      · have h4 : 4 ≤ P.v ^ 2 := by nlinarith
        have hvdvd : P.v ^ 2 ∣ 7 := ⟨P.s, by linarith⟩
        have h7eq : P.v ^ 2 = 7 := (Nat.prime_seven.eq_one_or_self_of_dvd _ hvdvd).resolve_left (by omega)
        nlinarith
    have hm_pf_eq : P.m.primeFactors = P.index.primeFactors := by
      have hm_su : P.m = P.s * P.u := by dsimp only [OddPerfectParams.m]; rw [hv1, mul_one]
      ext x; simp only [Nat.mem_primeFactors, ne_eq, (m_pos_g1 P).ne', (index_pos_g1 P).ne',
        not_false_eq_true, and_true]
      refine ⟨fun ⟨hx, hxm⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxd⟩ ↦ ⟨hx, ?_⟩⟩
      · rw [hm_su] at hxm; dsimp only [OddPerfectParams.index]
        rcases hx.dvd_mul.mp hxm with hxs | hxu
        · exact dvd_mul_of_dvd_left hxs _
        · exact dvd_mul_of_dvd_right (dvd_pow hxu (by decide)) _
      · dsimp only [OddPerfectParams.index] at hxd; rw [hm_su]
        rcases hx.dvd_mul.mp hxd with hxs | hxu
        · exact dvd_mul_of_dvd_left hxs _
        · exact dvd_mul_of_dvd_right (hx.dvd_of_dvd_pow hxu) _
    have hω_n : omega n = k + 1 := by
      unfold omega
      have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
        have hcop : Nat.Coprime P.p (P.m ^ 2) := P.hcop.pow_right 2
        have h1 : n = P.p * P.m ^ 2 := by simpa only [hα1, pow_one] using P.hn_eq
        conv_lhs => rw [h1]
        rw [hcop.primeFactors_mul, P.hp_prime.primeFactors,
          Nat.primeFactors_pow P.m (by decide : 2 ≠ 0), Finset.singleton_union]
      rw [hpf, Finset.card_insert_of_notMem, hm_pf_eq, ← hq_img,
        Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
      intro hp_m
      exact P.hp_prime.not_dvd_one
        (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hp_m))
    have hNiel := nielsen_upper_bound n hodd hperf
    rw [hω_n] at hNiel
    exact lt_of_lt_of_le hNiel (le_max_right _ _)
  · -- `q₀ > 3` ⇒ `q₀ % 3 = 2` ⇒ `∀ r, ¬ (q₀ ∣ r^2 + r + 1)` !
    have hq0_mod3 : q₀ % 3 = 2 := by
      have hne0 : q₀ % 3 ≠ 0 := by
        intro h0
        have h3d : 3 ∣ q₀ := Nat.dvd_iff_mod_eq_zero.mpr h0
        exact hq0_3 ((hq₀_p.eq_one_or_self_of_dvd 3 h3d).resolve_left (by decide)).symm
      have hne1 : q₀ % 3 ≠ 1 := by
        intro h1
        have h3p : 3 ∣ P.p := by rw [hp_eq]; omega
        have hp3 := (P.hp_prime.eq_one_or_self_of_dvd 3 h3p).resolve_left (by decide)
        have hgt : 3 < P.p := by rw [hp_eq]; nlinarith
        omega
      omega
    have hge2_of_dvd : ∀ {r er : ℕ}, r.Prime → 1 ≤ er → q₀ ∣ σ 1 (r ^ (2 * er)) → 2 ≤ er := by
      intro r er hr her hdvd
      by_contra hlt
      have her1 : er = 1 := by omega
      rw [her1, mul_one, sigma_one_prime_pow hr] at hdvd
      have hphi3 : q₀ ∣ r ^ 2 + r + 1 := by
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          add_assoc, add_comm, add_left_comm] using hdvd
      exact not_dvd_phi3_g1 hq₀_p hq0_mod3 r hphi3
    by_cases hEx : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧
        q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))
    · -- Cas A (`N = 32`, `e_r ≥ 2` automatique ⇒ `rad(d) < 2^11 * M_A^10`)
      obtain ⟨r, hr_m, hr_nd, hq0_dvd⟩ := hEx
      set er := P.m.factorization r
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
      have her_ge1 : 1 ≤ er :=
        (hr_p.dvd_iff_one_le_factorization (m_pos_g1 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
      have her_ge2 : 2 ≤ er := hge2_of_dvd hr_p her_ge1 hq0_dvd
      have hraw := hmasterA n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd
        (hneA r hr_m hr_nd hq0_dvd)
      dsimp only at hraw
      have hEqA : P_rest ^ 62 * (r : ℝ) ^ (188 * er - 66) <
          M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70 := by
        have he0' : P.m.factorization (q i₀) = 1 := he0
        have hg1' : eulerGeneratorCofactor P (q i₀) = 1 := hg1
        rw [he0', hg1', Nat.cast_one, one_pow, mul_one] at hraw
        have hC64 : C_A ^ 64 ≤ M_A ^ 64 := pow_le_pow_left₀ hCA_pos.le (le_max_left _ _) 64
        have hpos_qr : (0 : ℝ) < (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 :=
          mul_pos (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 186) (pow_pos (Nat.cast_pos.mpr hr_p.pos) 128)
        have h1 : (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (P_rest ^ 62 * (r : ℝ) ^ (188 * er - 66)) <
            (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
          have hL : (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (P_rest ^ 62 * (r : ℝ) ^ (188 * er - 66)) =
              (q₀ : ℝ) ^ ((2 * 32 - 2) * (2 * 1 + 1)) * P_rest ^ (2 * 32 - 2) *
                (r : ℝ) ^ ((2 * 32 - 2) * (2 * er + 1) + 2 * 32 * er) := by
            have hr_exp : (r : ℝ) ^ 128 * (r : ℝ) ^ (188 * er - 66) =
                (r : ℝ) ^ ((2 * 32 - 2) * (2 * er + 1) + 2 * 32 * er) := by
              rw [← pow_add]; congr 1; omega
            rw [← hr_exp]; ring
          have hR : C_A ^ (2 * 32) * (R' : ℝ) ^ (4 * 32) * (q₀ : ℝ) ^ (32 * (2 * 1 + 6)) *
                (r : ℝ) ^ (4 * 32) ≤
              (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
            have hq256 : (q₀ : ℝ) ^ 186 * (q₀ : ℝ) ^ 70 = (q₀ : ℝ) ^ 256 := by rw [← pow_add]
            have heq : (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) =
                M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 256 * (r : ℝ) ^ 128 := by
              rw [← hq256]; ring
            rw [heq]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC64 (by positivity)) (by positivity)) (by positivity)
          exact lt_of_lt_of_le (hL ▸ hraw) hR
        exact lt_of_mul_lt_mul_left h1 hpos_qr.le
      have hq0_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ (2 * er) := by
        exact_mod_cast q0_lt_two_mul_pow_g1 hr_p hq0_dvd
      have hq0_77 : (q₀ : ℝ) ^ 77 < (2 : ℝ) ^ 77 * (r : ℝ) ^ (154 * er) := by
        have h := pow_lt_pow_left₀ hq0_lt (Nat.cast_nonneg _) (by decide : 77 ≠ 0)
        simpa only [mul_pow, ← pow_mul, show 2 * er * 77 = 154 * er by ring] using h
      have hr_le : (r : ℝ) ^ (154 * er) ≤ (r : ℝ) ^ (188 * er - 66) :=
        pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by omega)
      have hR_le : (R' : ℝ) ^ 7 * (R' : ℝ) ^ 128 ≤ P_rest ^ 62 := by
        rw [← pow_add]; dsimp only [R', P_rest]; push_cast
        rw [← Finset.prod_pow, ← Finset.prod_pow]
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
      have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 11 * M_A ^ 10 := by
        have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
        have h7 : (radical P.index : ℝ) ^ 7 < ((2 : ℝ) ^ 11 * M_A ^ 10) ^ 7 := by
          have hpos : (0 : ℝ) < (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70 :=
            mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 128) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 70)
          have hmul : (radical P.index : ℝ) ^ 7 * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) <
              ((2 : ℝ) ^ 11 * M_A ^ 10) ^ 7 * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
            have hstep1 : (radical P.index : ℝ) ^ 7 * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) =
                (q₀ : ℝ) ^ 77 * ((R' : ℝ) ^ 7 * (R' : ℝ) ^ 128) := by
              rw [hrad_r, mul_pow]
              have hq : (q₀ : ℝ) ^ 7 * (q₀ : ℝ) ^ 70 = (q₀ : ℝ) ^ 77 := by rw [← pow_add]
              rw [← hq]; ring
            have hR_pos : (0 : ℝ) < (R' : ℝ) ^ 7 * (R' : ℝ) ^ 128 :=
              mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 7) (pow_pos (Nat.cast_pos.mpr hR'_pos) 128)
            have hstep2 : (q₀ : ℝ) ^ 77 * ((R' : ℝ) ^ 7 * (R' : ℝ) ^ 128) <
                ((2 : ℝ) ^ 77 * (r : ℝ) ^ (188 * er - 66)) * P_rest ^ 62 :=
              lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_of_lt_of_le hq0_77
                (mul_le_mul_of_nonneg_left hr_le (by positivity))) hR_pos)
                (mul_le_mul_of_nonneg_left hR_le (by positivity))
            have hstep3 : ((2 : ℝ) ^ 77 * (r : ℝ) ^ (188 * er - 66)) * P_rest ^ 62 <
                (2 : ℝ) ^ 77 * (M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
              have hsw : ((2 : ℝ) ^ 77 * (r : ℝ) ^ (188 * er - 66)) * P_rest ^ 62 =
                  (2 : ℝ) ^ 77 * (P_rest ^ 62 * (r : ℝ) ^ (188 * er - 66)) := by
                rw [mul_assoc, mul_comm ((r : ℝ) ^ (188 * er - 66))]
              rw [hsw]
              exact mul_lt_mul_of_pos_left hEqA (by positivity)
            have hMle : M_A ^ 64 ≤ (M_A ^ 10) ^ 7 := by
              rw [← pow_mul]; exact pow_le_pow_right₀ hMA1 (by decide)
            have hstep4 : (2 : ℝ) ^ 77 * (M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) ≤
                ((2 : ℝ) ^ 11 * M_A ^ 10) ^ 7 * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
              rw [mul_pow, ← pow_mul, show (11 : ℕ) * 7 = 77 by decide]
              have hsw : (2 : ℝ) ^ 77 * (M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) =
                  ((2 : ℝ) ^ 77 * M_A ^ 64) * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
                simp only [mul_assoc]
              rw [hsw]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity)) (by positivity)
            exact lt_of_lt_of_le (lt_trans (hstep1 ▸ hstep2) hstep3) hstep4
          exact lt_of_mul_lt_mul_right hmul hpos.le
        exact lt_of_pow_lt_pow_left₀ 7 (by positivity) h7
      have hnA := hBA n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))
      exact lt_of_lt_of_le hnA (le_trans (le_max_left _ _) (le_max_left _ _))
    · -- Cas B (`N = 32`, `∀ j ∈ J, e_j ≥ 2` automatique ⇒ `rad(d) < 2^8 * M_B^7`)
      have hno_extra : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          ¬ (q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))) := fun r hrm hrnd hd ↦ hEx ⟨r, hrm, hrnd, hd⟩
      have hq_ns : ¬ (q₀ ∣ P.s) := by
        intro hds
        have hq_p1 : q₀ ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hds 2) _
        have hq_2 : q₀ ∣ 2 := by
          have : P.p + 1 = q₀ * (q₀ + 1) + 2 := by rw [hp_eq]; ring
          rw [this] at hq_p1; exact (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp hq_p1
        have := Nat.le_of_dvd (by decide) hq_2; omega
      have hq_nv : ¬ (q₀ ∣ P.v) := by
        intro hdv
        have hq_p1 : q₀ ∣ P.p + 1 := by
          rw [hp1]; exact dvd_mul_of_dvd_right (dvd_pow hdv (by decide)) _
        have hq_2 : q₀ ∣ 2 := by
          have : P.p + 1 = q₀ * (q₀ + 1) + 2 := by rw [hp_eq]; ring
          rw [this] at hq_p1; exact (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp hq_p1
        have := Nat.le_of_dvd (by decide) hq_2; omega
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
      let J : Finset (Fin k) := (Finset.univ.erase i₀).filter (fun j ↦ q₀ ∣ σ 1 ((q j) ^ (2 * e j)))
      have hvd_sum : 2 = ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
        rw [← hvd2]
        have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
          have hm_eq : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
            rw [← Nat.support_factorization]
            exact Nat.prod_factorization_pow_eq_self (m_pos_g1 P).ne'
          conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← pow_mul, mul_comm]
        have hσ_m2 : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
          rw [hm2_prod]
          exact sigma_prod_prime_pows_g1 P.m.primeFactors _ (fun r hr ↦ Nat.prime_of_mem_primeFactors hr)
        have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
        have hσ0_eq : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = P.p := by
          have := hstruct.2.1; rw [hg1, mul_one] at this; exact this.symm
        have hd_prod : P.index = ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) :=
          Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
            rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀), hσ0_eq])
        have h1 : P.index.factorization q₀ =
            ∑ r ∈ P.m.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
          rw [hd_prod]
          exact factorization_prod_apply_g1 _ _ (fun r hr ↦
            (sigma_pp_pos_g1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne') q₀
        have hsub : P.index.primeFactors.erase q₀ ⊆ P.m.primeFactors.erase q₀ := fun r hr ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
            (prime_mem_m_of_mem_index_g1 P (Finset.mem_of_mem_erase hr)).1⟩
        have h2 : ∑ r ∈ P.m.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ =
            ∑ r ∈ P.index.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
          symm
          refine Finset.sum_subset hsub fun r hr hr_nd ↦ Nat.factorization_eq_zero_of_not_dvd
            (hno_extra r (Finset.mem_of_mem_erase hr) fun hd ↦
              hr_nd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1, hd⟩))
        have himg_erase : Finset.image q (Finset.univ.erase i₀) = P.index.primeFactors.erase q₀ := by
          rw [← hq_img]; ext x
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun ⟨j, hj, rfl⟩ ↦ ⟨fun h ↦ hj (hq_inj h), ⟨j, rfl⟩⟩,
            fun ⟨hne_x, j, rfl⟩ ↦ ⟨j, fun h ↦ hne_x (by rw [h]), rfl⟩⟩
        have h3 : ∑ r ∈ P.index.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ =
            ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
          rw [← himg_erase, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy)]
        have h4 : ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ =
            ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_notJ ↦
            Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hj_notJ (Finset.mem_filter.mpr ⟨hj, hd⟩)
        rw [h1, h2, h3, h4]
      have hJ_card_le2 : J.card ≤ 2 := by
        have hle : J.card ≤ ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
          calc
            J.card = ∑ _j ∈ J, 1 := by simp
            _ ≤ ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hd := (Finset.mem_filter.mp hj).2
              exact (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_g1 (hq_p j) _).ne').mp hd
        omega
      have hJ_e_ge2 : ∀ j ∈ J, 2 ≤ e j := fun j hj ↦
        hge2_of_dvd (hq_p j) (he_pos j) (Finset.mem_filter.mp hj).2
      have hq0_sq_lt : q₀ ^ 2 < 4 * ∏ j ∈ J, (q j) ^ (2 * e j) := by
        have hdvd_prod : q₀ ^ 2 ∣ ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) := by
          have hne : (∏ j ∈ J, σ 1 ((q j) ^ (2 * e j))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ ↦ (sigma_pp_pos_g1 (hq_p j) _).ne'
          refine (hq₀_p.pow_dvd_iff_le_factorization hne).mpr ?_
          rw [factorization_prod_apply_g1 _ _ (fun j _ ↦ (sigma_pp_pos_g1 (hq_p j) _).ne')]
          exact hvd_sum.le
        have hle_prod : q₀ ^ 2 ≤ ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) :=
          Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ sigma_pp_pos_g1 (hq_p j) _) hdvd_prod
        have hJ_nonempty : J.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hvd_sum; omega
        have hσ_lt : ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) < ∏ j ∈ J, (2 * (q j) ^ (2 * e j)) :=
          prod_lt_prod_nat_of_nonempty_g1 hJ_nonempty fun j _ ↦
            q0_lt_two_mul_pow_g1 (hq_p j) dvd_rfl
        rw [Finset.prod_mul_distrib, Finset.prod_const] at hσ_lt
        have h2le4 : 2 ^ J.card ≤ 4 := le_trans (Nat.pow_le_pow_right (by decide) hJ_card_le2) (by decide)
        exact lt_of_le_of_lt hle_prod (lt_of_lt_of_le hσ_lt (Nat.mul_le_mul_right _ h2le4))
      have hraw := hmasterB n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hneB
      dsimp only at hraw
      have hEqB : P_rest ^ 62 < M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70 := by
        have he0' : P.m.factorization (q i₀) = 1 := he0
        have hg1' : eulerGeneratorCofactor P (q i₀) = 1 := hg1
        rw [he0', hg1', Nat.cast_one, one_pow, mul_one] at hraw
        have hC64 : C_B ^ 64 ≤ M_B ^ 64 := pow_le_pow_left₀ hCB_pos.le (le_max_left _ _) 64
        have hpos_q : (0 : ℝ) < (q₀ : ℝ) ^ 186 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 186
        have h1 : (q₀ : ℝ) ^ 186 * P_rest ^ 62 < (q₀ : ℝ) ^ 186 * (M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
          have hR : C_B ^ (2 * 32) * (R' : ℝ) ^ (4 * 32) * (q₀ : ℝ) ^ (32 * (2 * 1 + 6)) ≤
              (q₀ : ℝ) ^ 186 * (M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
            have hq256 : (q₀ : ℝ) ^ 186 * (q₀ : ℝ) ^ 70 = (q₀ : ℝ) ^ 256 := by rw [← pow_add]
            have heq : (q₀ : ℝ) ^ 186 * (M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) =
                M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 256 := by
              rw [← hq256]; ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC64 (by positivity)) (by positivity)
          exact lt_of_lt_of_le hraw hR
        exact lt_of_mul_lt_mul_left h1 hpos_q.le
      have hq0_80 : (q₀ : ℝ) ^ 80 < (4 : ℝ) ^ 40 * (∏ j ∈ J, (q j : ℝ) ^ (80 * e j)) := by
        have hcast : ((q₀ ^ 2 : ℕ) : ℝ) < ((4 * ∏ j ∈ J, (q j) ^ (2 * e j) : ℕ) : ℝ) := by
          exact_mod_cast hq0_sq_lt
        push_cast at hcast
        have h40 := pow_lt_pow_left₀ hcast (by positivity) (by decide : 40 ≠ 0)
        rw [← pow_mul, mul_pow, ← Finset.prod_pow] at h40
        have hprod_eq : (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j)) ^ 40) = ∏ j ∈ J, (q j : ℝ) ^ (80 * e j) :=
          Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]; congr 1; ring
        rwa [hprod_eq] at h40
      have hP_low : (∏ j ∈ J, (q j : ℝ) ^ (80 * e j)) * (R' : ℝ) ^ 138 ≤ P_rest ^ 62 := by
        have hJ_sub : J ⊆ Finset.univ.erase i₀ := Finset.filter_subset _ _
        have hR_split : (R' : ℝ) ^ 138 =
            (∏ j ∈ J, (q j : ℝ) ^ 138) * (∏ j ∈ (Finset.univ.erase i₀) \ J, (q j : ℝ) ^ 138) := by
          dsimp only [R']; push_cast; rw [← Finset.prod_pow]
          exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
        have hP_split : P_rest ^ 62 =
            (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 62) *
              (∏ j ∈ (Finset.univ.erase i₀) \ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 62) := by
          dsimp only [P_rest]; rw [← Finset.prod_pow]
          exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
        rw [hR_split, hP_split, ← mul_assoc, ← Finset.prod_mul_distrib]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
          rw [← pow_add, ← pow_mul]
          exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := hJ_e_ge2 j hj; omega)
        · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
          rw [← pow_mul]
          exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
      have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 8 * M_B ^ 7 := by
        have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
        have h10 : (radical P.index : ℝ) ^ 10 < ((2 : ℝ) ^ 8 * M_B ^ 7) ^ 10 := by
          have hpos : (0 : ℝ) < (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70 :=
            mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 128) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 70)
          have hR138_pos : (0 : ℝ) < (R' : ℝ) ^ 138 := pow_pos (Nat.cast_pos.mpr hR'_pos) 138
          have hmul : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) <
              ((2 : ℝ) ^ 8 * M_B ^ 7) ^ 10 * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
            have hstep1 : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) =
                (q₀ : ℝ) ^ 80 * (R' : ℝ) ^ 138 := by
              rw [hrad_r, mul_pow]
              have hq : (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 70 = (q₀ : ℝ) ^ 80 := by rw [← pow_add]
              have hR : (R' : ℝ) ^ 10 * (R' : ℝ) ^ 128 = (R' : ℝ) ^ 138 := by rw [← pow_add]
              rw [← hq, ← hR]; ring
            have hstep2 : (q₀ : ℝ) ^ 80 * (R' : ℝ) ^ 138 < (4 : ℝ) ^ 40 * P_rest ^ 62 :=
              lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_80 hR138_pos)
                (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity))
            have hstep3 : (4 : ℝ) ^ 40 * P_rest ^ 62 <
                (4 : ℝ) ^ 40 * (M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) :=
              mul_lt_mul_of_pos_left hEqB (by positivity)
            have h4eq : (4 : ℝ) ^ 40 = ((2 : ℝ) ^ 8) ^ 10 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
            have hMle : M_B ^ 64 ≤ (M_B ^ 7) ^ 10 := by
              rw [← pow_mul]; exact pow_le_pow_right₀ hMB1 (by decide)
            have hstep4 : (4 : ℝ) ^ 40 * (M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) ≤
                ((2 : ℝ) ^ 8 * M_B ^ 7) ^ 10 * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
              rw [mul_pow, ← h4eq]
              have hsw : (4 : ℝ) ^ 40 * (M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) =
                  ((4 : ℝ) ^ 40 * M_B ^ 64) * ((R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
                simp only [mul_assoc]
              rw [hsw]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity)) (by positivity)
            exact lt_of_lt_of_le (lt_trans (hstep1 ▸ hstep2) hstep3) hstep4
          exact lt_of_mul_lt_mul_right hmul hpos.le
        exact lt_of_pow_lt_pow_left₀ 10 (by positivity) h10
      have hnB := hBB n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))
      exact lt_of_lt_of_le hnB (le_trans (le_max_right _ _) (le_max_left _ _))

/-- Enveloppe uniforme `ω(d) ≤ K_d ∧ e₀ = 1 ∧ g = 1` sous `JointRadicalBoundStmt` seul. -/
theorem lock_c_bounded_omega_d_e0_one_g1_uniform_bound
    (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ) (B_J : ℕ),
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ)
        (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → k ≤ K_d →
        Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        eulerGeneratorCofactor P (q i₀) = 1 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        n < B_J := by
  classical
  let Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ :=
    fun k ↦ (lock_c_any_k_e0_one_g1_complete_of_joint_radical hJ k).choose
  let Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ :=
    fun k ↦ (lock_c_any_k_e0_one_g1_complete_of_joint_radical hJ k).choose_spec.choose
  let B_fn : ℕ → ℕ :=
    fun k ↦ (lock_c_any_k_e0_one_g1_complete_of_joint_radical hJ k).choose_spec.choose_spec.choose
  have hspec : ∀ k, Poly_B k ≠ 0 ∧ Poly_A k ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        eulerGeneratorCofactor P (q i₀) = 1 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        n < B_fn k := fun k ↦
    (lock_c_any_k_e0_one_g1_complete_of_joint_radical hJ k).choose_spec.choose_spec.choose_spec
  set B_J : ℕ := (Finset.range (K_d + 1)).sup B_fn
  refine ⟨Poly_B, Poly_A, B_J, fun k ↦ (hspec k).1, fun k ↦ (hspec k).2.1,
    fun n ho hp P k q i₀ hα1 hk hq_inj hq_img hp_dvd he0 hg1 hneB hneA ↦ ?_⟩
  have hlt := (hspec k).2.2 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he0 hg1 hneB hneA
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := B_fn) (Finset.mem_range.mpr (by omega)))

end ProbeT17S29_2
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
    run_probe("SONDE 1 (Bloc 1: T17-B + Mod + Goormaghtigh complet)", PROBE_1)
    run_probe("SONDE 2 (Bloc 2: T17-A1 e₀=1 g=1 complet N=32 + uniforme)", PROBE_2)


if __name__ == "__main__":
    main()
