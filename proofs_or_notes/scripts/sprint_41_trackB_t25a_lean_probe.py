#!/usr/bin/env python3
"""
Sprint 41 Track B — Full End-to-End Read-Only Lean v4.37.0 Probe for T25a:
  LockCEoOneGOneVoletADeep.lean
Runs `lake env lean --stdin -DwarningAsError=true` (strictly read-only, ZERO `lake build`,
ZERO modification to any `.lean` file in the repository).

Verifies 7 public theorems (`Blocs 1 -> 4`, 0 sorry, 0 instance, 0 Poly = 0, ZERO B cost):
  1. `alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve` (100% Nat, ALL omega(d) >= 1:
      P.s != 1, q0 = 3 or q0 % 12 = 11, q0 = 3 => 5 <= omega(d), omega(d) <= 4 => q0 % 12 = 11)
  2. `alpha_one_e0_one_g_one_pure_v_val_sum_le_one` (100% Nat, ALL omega(d) >= 1 via Nagell-Ljunggren:
      pure-v q0-valuation sum <= 1, = 0 at q0 in {3, 11}, forced q1 in d.pf with q0 | sigma(q1^(2*e1)) and e1 >= 2)
  3. `phi3_odd_prime_pow_ge_three_effective_abc` (100% Nat Odd c & q1 != 3 + EffectiveABC N=24: q1^c < K(1/24)^13)
  4. `alpha_one_omega_three_sq_preimage_disjoint_complete_abc` (EffectiveABC N=24, ANY e0 >= 1, ANY g >= 1,
      2 <= e1, q0^2 | sigma(q1^(2*e1)), not(q0 | sigma(q2^(2*e2))) => rad(d) < K(1/24)^33 for ALL e2 >= 1!)
  5. `alpha_one_omega_three_e0_one_sq_preimage_finite_of_abc` (4 variants EffectiveABC/ABC/NTermABC/BakerExplicitABC,
      closing 100% of (e0=1, omega(d)=3, q0^2 | sigma(q1^(2*e1))) for g=1 [all e1,e2] & g>=1 [2<=e1], ZERO Poly = 0!)
  6. `assembly_v9_e0_one_g_one_tight_bridge` (Bridge onto AssemblyStatusV9 ResLockCOmegaGe3G1V9 & ResLockCOmegaGe3GGt1V9:
      forces P.s != 1, q0 % 12 = 11, pure-v sum <= 1, no q0^2 | sigma(q^(2*e_q)) => forced 1+1 split of q0!)
  7. `descartesSpoof_and_eo_one_g_one_volet_a_filter` (100% Nat anti-spoof & concrete exact witnesses)
"""
import subprocess
import sys
import time

LEAN_T25A = r'''module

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
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.NagellLjunggren
import Strategy.Proofs.OmegaSixComplete
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds

public section

namespace T25aLockCEoOneGOneVoletAProbe

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_e1g1`) -/

private theorem m_pos_e1g1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_e1g1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem sigma_pp_pos_e1g1 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem odd_of_dvd_odd_e1g1 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha | ha
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha) hab))
  · exact ha

private theorem sigma_prime_pow_lt_two_pow_e1g1 {q e : ℕ} (hq : q.Prime) :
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

private theorem sigma_m_sq_prod_e1g1 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_e1g1 P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem factorization_prod_apply_e1g1 (S : Finset ℕ) (f : ℕ → ℕ)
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

private theorem not_dvd_sigma_self_e1g1 {q e : ℕ} (hq : q.Prime) : ¬ q ∣ σ 1 (q ^ e) := by
  intro hdvd
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq_pow : q ∣ q ^ (e + 1) := dvd_pow_self q (Nat.succ_ne_zero e)
  have hq_mul : q ∣ (q - 1) * σ 1 (q ^ e) := dvd_mul_of_dvd_right hdvd (q - 1)
  have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp (hgeom.symm ▸ hq_pow)
  exact hq.not_dvd_one hq_one

private theorem radical_dvd_of_prime_dvd_e1g1 {a M : ℕ} (hM : 0 < M)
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

private theorem abc_nat_pow_e1g1 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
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

private theorem lt_pow_of_pow_lt_pow_e1g1 {x M : ℝ} {a b E : ℕ}
    (hM1 : 1 ≤ M) (_ha : 0 < a) (hlt : x ^ a < M ^ b) (hbe : b ≤ E * a) :
    x < M ^ E := by
  have h1 : x ^ a < (M ^ E) ^ a := by
    calc x ^ a < M ^ b := hlt
      _ ≤ M ^ (E * a) := pow_le_pow_right₀ hM1 hbe
      _ = (M ^ E) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (pow_nonneg (by linarith) E) h1

private theorem sigma_prime_pow_dvd_index_of_ne_q0_e1g1 {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ 1 * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1]; ring
  have hpair_dvd : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) * σ 1 (q ^ (2 * P.m.factorization q)) ∣
      σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_prod_e1g1 P]
    have hsub : ({q₀, q} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hq₀_m
      · rw [Finset.mem_singleton.mp hx']; exact hq_m
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hsub
    rwa [Finset.prod_pair hne.symm] at hprod
  have hpmul : P.p * σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p * P.index := by
    rw [pow_one] at hσ_eq
    rw [← hσ_eq]
    exact dvd_trans (mul_dvd_mul_right hp_dvd _) hpair_dvd
  exact (mul_dvd_mul_iff_left P.hp_prime.ne_zero).mp hpmul

private theorem exists_effective_abc_of_abc_e1g1 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

/-! ### Bloc 1 — Obstructions `100 % ℕ` (`P.s ≠ 1`, `q₀ = 3 ∨ q₀ % 12 = 11`, somme pur-`v` `≤ 1`) -/

/-- **[Bloc 1 — Thm 1 (`100 % ℕ`, TOUT `ω(d) ≥ 1`)]** :
Pour tout nombre parfait impair avec `P.α = 1`, `P.m.factorization q₀ = 1` et `g = 1`
(i.e. `P.p = q₀ ^ 2 + q₀ + 1`) :
1. **`P.s ≠ 1`** (donc `3 ≤ P.s`) via `q₀ * (q₀ + 1) = 2 * (P.v - 1) * (P.v + 1)` ;
2. **`q₀ = 3 ∨ q₀ % 12 = 11`** ;
3. Si `q₀ = 3`, alors `P.p = 13 ∧ P.s = 7 ∧ P.v = 1 ∧ ¬ (5 ∣ n) ∧ 5 ≤ omega P.index` ;
4. Dès que **`omega P.index ≤ 4`** (donc pour `ω(d) ∈ {3, 4}`), **`q₀ % 12 = 11 ∧ 11 ≤ q₀ ∧ ∀ r, ¬ (q₀ ∣ r ^ 2 + r + 1)`**. -/
theorem alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1) (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    P.s ≠ 1 ∧ 3 ≤ P.s ∧
    (q₀ = 3 ∨ q₀ % 12 = 11) ∧
    (q₀ = 3 → P.p = 13 ∧ P.s = 7 ∧ P.v = 1 ∧ ¬ (5 ∣ n) ∧ 5 ≤ omega P.index) ∧
    (omega P.index ≤ 4 → q₀ % 12 = 11 ∧ 11 ≤ q₀ ∧ ∀ r : ℕ, ¬ (q₀ ∣ r ^ 2 + r + 1)) := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_e1g1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hs_odd : Odd P.s := odd_of_dvd_odd_e1g1 hodd (dvd_trans
    (by dsimp only [OddPerfectParams.m]; exact dvd_mul_of_dvd_left (dvd_mul_right P.s P.u) P.v) hm_n)
  have hv_odd : Odd P.v := odd_of_dvd_odd_e1g1 hodd (dvd_trans
    (by dsimp only [OddPerfectParams.m]; exact dvd_mul_left P.v _) hm_n)
  have hσ2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 2 + q₀ + 1 := by
    rw [he0, mul_one, sigma_one_prime_pow hq₀_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  have hp_eq : P.p = q₀ ^ 2 + q₀ + 1 := by
    have hmul : P.p * eulerGeneratorCofactor P q₀ = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
      Nat.mul_div_cancel' hp_dvd
    rw [hg1, mul_one, hσ2] at hmul; exact hmul
  have hp1_eq : 2 * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 2 := by
    have hσp := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at hσp
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hσp
    linarith
  -- 1. `P.s ≠ 1` (4-line pure-Nat proof!)
  have hs_ne1 : P.s ≠ 1 := by
    intro hs1
    rw [hs1, mul_one] at hp1_eq
    have hv_ge1 : 1 ≤ P.v := P.hv_pos
    have hfact : q₀ * (q₀ + 1) = 2 * ((P.v - 1) * (P.v + 1)) := by
      zify [hv_ge1] at hp1_eq ⊢; linarith
    have hq₀_dvd_prod : q₀ ∣ (P.v - 1) * (P.v + 1) := by
      have h1 : q₀ ∣ 2 * ((P.v - 1) * (P.v + 1)) := ⟨q₀ + 1, by linarith⟩
      have hcop : Nat.Coprime q₀ 2 := by rw [Nat.coprime_two_right]; exact hq₀_odd
      exact hcop.dvd_of_dvd_mul_left h1
    have hv_ne1 : P.v ≠ 1 := by
      intro hv1; rw [hv1] at hp1_eq; nlinarith
    have hv_ge_q0 : q₀ - 1 ≤ P.v := by
      rcases hq₀_p.dvd_mul.mp hq₀_dvd_prod with h1 | h2
      · have hpos : 0 < P.v - 1 := by omega
        have := Nat.le_of_dvd hpos h1; omega
      · have := Nat.le_of_dvd (by omega) h2; omega
    have h2sq : 2 * (q₀ - 1) ^ 2 ≤ q₀ ^ 2 + q₀ + 2 := by
      calc 2 * (q₀ - 1) ^ 2 ≤ 2 * P.v ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hv_ge_q0 2)
        _ = q₀ ^ 2 + q₀ + 2 := hp1_eq
    have hq0_le5 : q₀ ≤ 5 := by
      zify [(by omega : 1 ≤ q₀)] at h2sq; nlinarith
    have hq0_35 : q₀ = 3 ∨ q₀ = 5 := by have := Nat.odd_iff.mp hq₀_odd; omega
    rcases hq0_35 with rfl | rfl
    · have hv2 : P.v ^ 2 = 7 := by omega
      have hv_lt3 : P.v < 3 := by
        by_contra h3
        have hv3 : 3 ≤ P.v := by omega
        have : 9 ≤ P.v ^ 2 := by rw [sq]; exact Nat.mul_le_mul hv3 hv3
        omega
      have hv_ge2 : 2 ≤ P.v := by
        by_contra h2
        have hv1 : P.v ≤ 1 := by omega
        have : P.v ^ 2 ≤ 1 := by rw [sq]; exact Nat.mul_le_mul hv1 hv1
        omega
      have hv_eq2 : P.v = 2 := by omega
      rw [hv_eq2] at hv2; omega
    · have hv2 : P.v ^ 2 = 16 := by omega
      have hv4 : P.v = 4 := by nlinarith
      have := Nat.odd_iff.mp hv_odd; omega
  have hs_ge3 : 3 ≤ P.s := by have := Nat.odd_iff.mp hs_odd; omega
  -- 2. `q₀ = 3 ∨ q₀ % 12 = 11`
  have hq0_mod4 : q₀ % 4 = 3 := by
    have hp4 := P.hp4
    have hq4 : q₀ % 4 = 1 ∨ q₀ % 4 = 3 := by have := Nat.odd_iff.mp hq₀_odd; omega
    rcases hq4 with h1 | h3
    · exfalso
      have hsq : q₀ ^ 2 % 4 = 1 := by rw [Nat.pow_mod, h1]
      omega
    · exact h3
  have hq0_3or11 : q₀ = 3 ∨ q₀ % 12 = 11 := by
    have hmod3 : q₀ % 3 = 0 ∨ q₀ % 3 = 1 ∨ q₀ % 3 = 2 := by omega
    rcases hmod3 with h0 | h1 | h2
    · left
      have h3_dvd : 3 ∣ q₀ := Nat.dvd_of_mod_eq_zero h0
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_p).mp h3_dvd).symm
    · exfalso
      have h3_dvd_p : 3 ∣ P.p := by
        rw [hp_eq]
        apply Nat.dvd_of_mod_eq_zero
        have hsq : q₀ ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h1]
        omega
      have hp_eq3 : P.p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3_dvd_p).symm
      have := P.hp4; omega
    · right; omega
  -- 3. `q₀ = 3` consequences
  have hq0_3_imp : q₀ = 3 → P.p = 13 ∧ P.s = 7 ∧ P.v = 1 ∧ ¬ (5 ∣ n) ∧ 5 ≤ omega P.index := by
    intro hq3
    subst hq3
    have hp13 : P.p = 13 := by omega
    have hsv7 : P.s * P.v ^ 2 = 7 := by linarith
    have hv1 : P.v = 1 := by
      by_contra hne
      have hv3 : 3 ≤ P.v := by have := Nat.odd_iff.mp hv_odd; omega
      have : 9 ≤ P.v ^ 2 := by nlinarith
      nlinarith
    have hs7 : P.s = 7 := by rw [hv1, one_pow, mul_one] at hsv7; exact hsv7
    have hnot5 : ¬ (5 ∣ n) := by
      intro h5
      have h3_n : 3 ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n
      have h7_n : 7 ∣ n := dvd_trans (by dsimp only [OddPerfectParams.m]; rw [hs7]; exact dvd_mul_of_dvd_left (dvd_mul_right 7 P.u) P.v) hm_n
      have h105 : 105 ∣ n := by
        have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_n h5
        exact (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7_n
      exact sylvester_not_dvd_105 n hodd hperf h105
    have hω5 : 5 ≤ omega P.index := by
      have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
      have hmpf : P.m.primeFactors = P.index.primeFactors := by
        dsimp only [OddPerfectParams.m, OddPerfectParams.index]
        rw [hv1, mul_one, Nat.primeFactors_mul P.hs_pos.ne' P.hu_pos.ne',
          Nat.primeFactors_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'),
          Nat.primeFactors_pow P.u (by decide)]
      have hnpf : n.primeFactors = insert P.p P.m.primeFactors := by
        conv_lhs => rw [P.hn_eq]
        rw [Nat.primeFactors_mul (pow_ne_zero P.α P.hp_prime.ne_zero)
            (pow_ne_zero 2 (m_pos_e1g1 P).ne'),
          Nat.primeFactors_pow P.p (by omega), Nat.primeFactors_pow P.m (by decide),
          P.hp_prime.primeFactors]
        ext x; simp
      unfold omega at hω6 ⊢
      rw [hnpf, hmpf] at hω6
      have hcard := Finset.card_insert_le P.p P.index.primeFactors
      omega
    exact ⟨hp13, hs7, hv1, hnot5, hω5⟩
  refine ⟨hs_ne1, hs_ge3, hq0_3or11, hq0_3_imp, fun hω4 ↦ ?_⟩
  have hq0_11 : q₀ % 12 = 11 := hq0_3or11.resolve_left fun h3 ↦ by
    have := (hq0_3_imp h3).2.2.2.2; omega
  exact ⟨hq0_11, by omega, not_dvd_phi3_of_prime_mod_three_eq_two hq₀_p (by omega)⟩

/-- **[Bloc 1 — Thm 2 (`100 % ℕ`, TOUT `ω(d) ≥ 1`, via `NagellLjunggren`)]** :
Pour tout nombre parfait impair avec `P.α = 1`, `P.m.factorization q₀ = 1` et `g = 1` :
1. Aucun premier pur-`v` `r ∈ P.m.primeFactors \ P.index.primeFactors` ne vérifie `q₀ ^ 2 ∣ σ 1 (r ^ (2 * e_r))` ;
2. La somme des valuations `q₀`-adiques sur les premiers pur-`v` vaut **au plus `1`** (et `0` pour `q₀ ∈ {3, 11}`) ;
3. Il existe nécessairement **`q₁ ∈ P.index.primeFactors`** avec `q₁ ≠ q₀`, `q₀ ∣ σ 1 (q₁ ^ (2 * e₁))`, et
   `(q₀ ≠ 3 → 2 ≤ P.m.factorization q₁)`. -/
theorem alpha_one_e0_one_g_one_pure_v_val_sum_le_one
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1) (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    (∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      ¬ (q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r)))) ∧
    (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1 ∧
    ((q₀ = 3 ∨ q₀ = 11) →
      (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 0) ∧
    (∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧
      q₀ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧
      (q₀ ≠ 3 → 2 ≤ P.m.factorization q₁)) := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hT1 := alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀_m hp_dvd he0 hg1
  have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
  have hq₀_ge3 : 3 ≤ q₀ := by rcases hT1.2.2.1 with rfl | h11 <;> omega
  have hp1_eq : 2 * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 2 := by
    have h := hT17.2.2.2.1; rw [hg1, mul_one] at h; omega
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  -- Pure-v factorization equality: `r ∈ P.m.pf \ P.index.pf → r ^ e_r ∣ P.v`
  have hpure_pow_dvd_v : ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      r ^ P.m.factorization r ∣ P.v ∧ 1 ≤ P.m.factorization r ∧ Odd r ∧ 3 ≤ r := by
    intro r hr
    rcases Finset.mem_sdiff.mp hr with ⟨hr_m, hr_nd⟩
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hr_odd : Odd r := odd_of_dvd_odd_e1g1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
    have hr_ns : ¬ r ∣ P.s := fun hs ↦ hr_nd (Nat.mem_primeFactors.mpr
      ⟨hr_p, dvd_mul_of_dvd_left hs (P.u ^ 2), (index_pos_e1g1 P).ne'⟩)
    have hr_nu : ¬ r ∣ P.u := fun hu ↦ hr_nd (Nat.mem_primeFactors.mpr
      ⟨hr_p, dvd_mul_of_dvd_right (dvd_pow hu (by decide)) P.s, (index_pos_e1g1 P).ne'⟩)
    have hfm : P.m.factorization r = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply]
    have hfv : P.m.factorization r = P.v.factorization r := by
      rw [hfm, Nat.factorization_eq_zero_of_not_dvd hr_ns, Nat.factorization_eq_zero_of_not_dvd hr_nu]
      omega
    have he1 : 1 ≤ P.m.factorization r :=
      (hr_p.dvd_iff_one_le_factorization (m_pos_e1g1 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
    refine ⟨(hr_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr (le_of_eq hfv), he1, hr_odd, ?_⟩
    have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  -- 1. No pure-v prime has `q₀ ^ 2 ∣ σ 1 (r ^ (2 * e_r))`
  have hno_sq : ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      ¬ (q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))) := by
    intro r hr hdvd
    have hr_m := (Finset.mem_sdiff.mp hr).1
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    obtain ⟨hpow_v, he1, hr_odd, hr3⟩ := hpure_pow_dvd_v r hr
    have h2r_le : 2 * r ^ (2 * P.m.factorization r) ≤ q₀ ^ 2 + q₀ + 2 := by
      have hsq : r ^ (2 * P.m.factorization r) ∣ P.v ^ 2 := by
        rw [mul_comm 2, pow_mul]; exact pow_dvd_pow_of_dvd hpow_v 2
      have hle_v2 : r ^ (2 * P.m.factorization r) ≤ P.v ^ 2 := Nat.le_of_dvd (pow_pos P.hv_pos 2) hsq
      have hle_s : 1 ≤ P.s := P.hs_pos
      calc 2 * r ^ (2 * P.m.factorization r) ≤ 2 * P.v ^ 2 := Nat.mul_le_mul_left 2 hle_v2
        _ = 2 * 1 * P.v ^ 2 := by ring
        _ ≤ 2 * P.s * P.v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hle_s)
        _ = q₀ ^ 2 + q₀ + 2 := hp1_eq
    have hσ_lt : σ 1 (r ^ (2 * P.m.factorization r)) < 2 * r ^ (2 * P.m.factorization r) :=
      sigma_prime_pow_lt_two_pow_e1g1 hr_p
    have hσ_lt_2q2 : σ 1 (r ^ (2 * P.m.factorization r)) < 2 * q₀ ^ 2 := by
      have hq3sq : q₀ + 2 < q₀ ^ 2 := by
        have : 3 * q₀ ≤ q₀ * q₀ := Nat.mul_le_mul_right q₀ hq₀_ge3
        rw [sq]; omega
      omega
    obtain ⟨t, ht⟩ := hdvd
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · rw [mul_zero] at ht; exact absurd ht (sigma_pp_pos_e1g1 hr_p _).ne'
      · exact hpos
    have ht_eq1 : t = 1 := by
      by_contra hne
      have ht2 : 2 ≤ t := by omega
      have : 2 * q₀ ^ 2 ≤ q₀ ^ 2 * t := by rw [mul_comm 2]; exact Nat.mul_le_mul_left (q₀ ^ 2) ht2
      omega
    rw [ht_eq1, mul_one] at ht
    by_cases hr5 : 5 ≤ r
    · exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_p hr5
        ⟨P.m.factorization r, by ring⟩ (by omega : 3 ≤ 2 * P.m.factorization r + 1)
        (by simpa only [Nat.add_sub_cancel] using ht)
    · have hr_eq3 : r = 3 := by have := Nat.odd_iff.mp hr_odd; omega
      subst hr_eq3
      have hiff := sq_sigma_three_pow_even_iff.mp ht
      rcases hiff with ⟨he0', _⟩ | ⟨he2, hq11⟩
      · omega
      · rw [he2, hq11] at h2r_le; norm_num at h2r_le
  -- 2. Sum over pure-v primes `≤ 1` (and `= 0` at `q₀ ∈ {3, 11}`)
  have hsum_zero_3_11 : (q₀ = 3 ∨ q₀ = 11) →
      (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 0 := by
    intro h311
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨hpow_v, he1, _, hr3⟩ := hpure_pow_dvd_v r hr
    rcases h311 with rfl | rfl
    · have hv1 := (hT1.2.2.2.1 rfl).2.2.1
      rw [hv1] at hpow_v
      have : r ^ P.m.factorization r ≤ 1 := Nat.le_of_dvd (by decide) hpow_v
      have : 3 ≤ r ^ P.m.factorization r := le_trans hr3 (Nat.le_self_pow (by omega) r)
      omega
    · have hndvd : ¬ 11 ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
        intro h11
        have he2 : 2 ≤ P.m.factorization r := by
          by_contra hlt
          have he1' : P.m.factorization r = 1 := by omega
          rw [he1', mul_one, sigma_one_prime_pow (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)] at h11
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h11
          exact not_dvd_phi3_of_prime_mod_three_eq_two (by norm_num : Nat.Prime 11) (by decide) r
            (by convert h11 using 1; ring)
        have hsq : r ^ (2 * P.m.factorization r) ∣ P.v ^ 2 := by
          rw [mul_comm 2, pow_mul]; exact pow_dvd_pow_of_dvd hpow_v 2
        have hr4_le : r ^ 4 ≤ P.v ^ 2 :=
          le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_of_dvd (pow_pos P.hv_pos 2) hsq)
        have h81 : 81 ≤ r ^ 4 := by
          calc 81 = 3 ^ 4 := by decide
            _ ≤ r ^ 4 := Nat.pow_le_pow_left hr3 4
        have : 2 * P.v ^ 2 ≤ 134 := by
          have : 1 ≤ P.s := P.hs_pos
          nlinarith
        omega
      exact Nat.factorization_eq_zero_of_not_dvd hndvd
  have hsum_le1 : (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1 := by
    by_cases hsmall : q₀ = 3 ∨ q₀ = 11
    · rw [hsum_zero_3_11 hsmall]; exact Nat.zero_le 1
    · have hq0_ge17 : 17 ≤ q₀ := by
        rcases hT1.2.2.1 with h3 | h11
        · exact absurd (Or.inl h3) hsmall
        · have : q₀ ≠ 11 := fun h ↦ hsmall (Or.inr h)
          omega
      set T := (P.m.primeFactors \ P.index.primeFactors).filter
        (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
      have hcard_le1 : T.card ≤ 1 := by
        by_contra hgt1
        obtain ⟨r₁, hr₁T, r₂, hr₂T, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        have hr₁ := (Finset.mem_filter.mp hr₁T).1
        have hr₂ := (Finset.mem_filter.mp hr₂T).1
        have hd₁ := (Finset.mem_filter.mp hr₁T).2
        have hd₂ := (Finset.mem_filter.mp hr₂T).2
        have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr₁).1
        have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr₂).1
        obtain ⟨hv₁, _, _, hr₁3⟩ := hpure_pow_dvd_v r₁ hr₁
        obtain ⟨hv₂, _, _, hr₂3⟩ := hpure_pow_dvd_v r₂ hr₂
        have hcop12 : Nat.Coprime (r₁ ^ P.m.factorization r₁) (r₂ ^ P.m.factorization r₂) :=
          ((Nat.coprime_primes hr₁_p hr₂_p).mpr hne12).pow _ _
        have hprod_v : r₁ ^ P.m.factorization r₁ * r₂ ^ P.m.factorization r₂ ∣ P.v :=
          hcop12.mul_dvd_of_dvd_of_dvd hv₁ hv₂
        have hprod_v2 : r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂) ≤ P.v ^ 2 := by
          have hd : (r₁ ^ P.m.factorization r₁ * r₂ ^ P.m.factorization r₂) ^ 2 ∣ P.v ^ 2 :=
            pow_dvd_pow_of_dvd hprod_v 2
          have hle := Nat.le_of_dvd (pow_pos P.hv_pos 2) hd
          simpa only [mul_pow, ← pow_mul, mul_comm _ 2] using hle
        -- Abundancy bound: `(r₁-1)*σ(r₁^a) < r₁^(a+1)` and `(r₂-1)*σ(r₂^b) < r₂^(b+1)`
        -- With distinct odd primes `{r₁, r₂}`, `min ≥ 3` and `max ≥ 5`, so `8 * σ₁ * σ₂ < 15 * r₁^(2e₁) * r₂^(2e₂)`!
        have hab₁ : (r₁ - 1) * σ 1 (r₁ ^ (2 * P.m.factorization r₁)) < r₁ * r₁ ^ (2 * P.m.factorization r₁) := by
          have h := one_add_pred_mul_sigma_one_prime_pow hr₁_p (2 * P.m.factorization r₁)
          rw [pow_succ'] at h; omega
        have hab₂ : (r₂ - 1) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) < r₂ * r₂ ^ (2 * P.m.factorization r₂) := by
          have h := one_add_pred_mul_sigma_one_prime_pow hr₂_p (2 * P.m.factorization r₂)
          rw [pow_succ'] at h; omega
        have hmul_ab : (r₁ - 1) * (r₂ - 1) * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) <
            r₁ * r₂ * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) := by
          have h := Nat.mul_lt_mul'' hab₁ hab₂
          linarith
        have h8_15 : 8 * (r₁ * r₂) ≤ 15 * ((r₁ - 1) * (r₂ - 1)) := by
          have h5 : (3 ≤ r₁ ∧ 5 ≤ r₂) ∨ (5 ≤ r₁ ∧ 3 ≤ r₂) := by
            have ho1 := Nat.odd_iff.mp (hpure_pow_dvd_v r₁ hr₁).2.2.1
            have ho2 := Nat.odd_iff.mp (hpure_pow_dvd_v r₂ hr₂).2.2.1
            omega
          rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          · zify [(by omega : 1 ≤ r₁), (by omega : 1 ≤ r₂)]; nlinarith
        have hq2_le : q₀ ^ 2 ≤ σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) := by
          have hd : q₀ ^ 2 ∣ σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) := by
            rw [sq]; exact mul_dvd_mul hd₁ hd₂
          exact Nat.le_of_dvd (Nat.mul_pos (sigma_pp_pos_e1g1 hr₁_p _) (sigma_pp_pos_e1g1 hr₂_p _)) hd
        have h8_lt : 8 * q₀ ^ 2 < 15 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) := by
          have hpos_r : 0 < (r₁ - 1) * (r₂ - 1) := Nat.mul_pos (by omega) (by omega)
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
        have h16_lt : 16 * q₀ ^ 2 < 15 * (q₀ ^ 2 + q₀ + 2) := by
          have h2v : 2 * P.v ^ 2 ≤ q₀ ^ 2 + q₀ + 2 := by
            have h1 : 1 ≤ P.s := P.hs_pos
            calc 2 * P.v ^ 2 = 2 * 1 * P.v ^ 2 := by ring
              _ ≤ 2 * P.s * P.v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
              _ = q₀ ^ 2 + q₀ + 2 := hp1_eq
          omega
        have h17_sq : 17 * q₀ ≤ q₀ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q₀ hq0_ge17
        omega
      have hsum_eq : (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
          (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) =
          ∑ r ∈ T, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnotT ↦ ?_
        have hnd : ¬ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := fun hd ↦
          hnotT (Finset.mem_filter.mpr ⟨hr, hd⟩)
        exact Nat.factorization_eq_zero_of_not_dvd hnd
      rw [hsum_eq]
      have hle_card : (∑ r ∈ T, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ T.card := by
        calc ∑ r ∈ T, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀
            ≤ ∑ _r ∈ T, 1 := by
              refine Finset.sum_le_sum fun r hrT ↦ ?_
              have hr := (Finset.mem_filter.mp hrT).1
              have hns := hno_sq r hr
              by_contra hgt
              have h2 : 2 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by omega
              exact hns ((hq₀_p.pow_dvd_iff_le_factorization
                (sigma_pp_pos_e1g1 (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1) _).ne').mpr h2)
          _ = T.card := by simp
      omega
  -- 3. Forced index preimage `q₁ ∈ P.index.primeFactors`
  have hq₁_ex : ∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧
      q₀ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧ (q₀ ≠ 3 → 2 ≤ P.m.factorization q₁) := by
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hq₀_ne_p : q₀ ≠ P.p := by
      intro heq
      have hd : P.p ∣ P.m := heq ▸ Nat.dvd_of_mem_primeFactors hq₀_m
      exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
    have hfact_tot : (∑ r ∈ P.m.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 2 := by
      rw [← factorization_prod_apply_e1g1 P.m.primeFactors
          (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r)))
          (fun r hr ↦ (sigma_pp_pos_e1g1 (Nat.prime_of_mem_primeFactors hr) _).ne') q₀,
        ← sigma_m_sq_prod_e1g1 P, hσ_eq,
        Nat.factorization_mul P.hp_prime.ne_zero (index_pos_e1g1 P).ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hq₀_ne_p
          ((Nat.prime_dvd_prime_iff_eq hq₀_p P.hp_prime).mp hd)), zero_add, hT17.2.2.1]
    have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := by
      intro r hr
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hd_m2 : P.index ∣ P.m ^ 2 :=
        ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
      exact Nat.mem_primeFactors.mpr
        ⟨hr_p, hr_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hr) hd_m2), (m_pos_e1g1 P).ne'⟩
    have hsplit : (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
          (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) +
        (∑ r ∈ P.index.primeFactors,
          (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 2 := by
      rw [Finset.sum_sdiff hd_sub_m, hfact_tot]
    have hsum_d_pos : 0 < ∑ r ∈ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by omega
    obtain ⟨q₁, hq₁_d, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_d_pos.ne'
    have hq₁_m := hd_sub_m hq₁_d
    have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_m
    have hdvd_q0 : q₀ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) :=
      (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1g1 hq₁_p _).ne').mpr (by omega)
    have hne : q₁ ≠ q₀ := fun h ↦ not_dvd_sigma_self_e1g1 hq₀_p (h ▸ hdvd_q0)
    refine ⟨q₁, hq₁_d, hne, hdvd_q0, fun hq3 ↦ ?_⟩
    have he1_ge1 : 1 ≤ P.m.factorization q₁ :=
      (hq₁_p.dvd_iff_one_le_factorization (m_pos_e1g1 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
    by_contra hlt2
    have he1_eq1 : P.m.factorization q₁ = 1 := by omega
    rw [he1_eq1, mul_one, sigma_one_prime_pow hq₁_p] at hdvd_q0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hdvd_q0
    have hmod11 : q₀ % 12 = 11 := hT1.2.2.1.resolve_left hq3
    exact not_dvd_phi3_of_prime_mod_three_eq_two hq₀_p (by omega) q₁ (by convert hdvd_q0 using 1; ring)
  exact ⟨hno_sq, hsum_le1, hsum_zero_3_11, hq₁_ex⟩

/-! ### Bloc 2 — `q₂ ^ 2 + q₂ + 1 = q₁ ^ c` & Fermeture `100 %` `q₀ ^ 2 ∣ σ(q₁ ^ (2 e₁))` (`N = 24`) -/

/-- **[Bloc 2 — Thm 3 (`100 % ℕ` + `EffectiveABC` à `N = 24`, ZERO `Poly = 0`)]** :
Pour tous premiers impairs `q₂, q₁` et tout `c ≥ 1` avec `q₂ ^ 2 + q₂ + 1 = q₁ ^ c` :
1. **`100 % ℕ`** : `Odd c ∧ q₁ ≠ 3` ;
2. Sous `EffectiveABCConjectureStmt K`, dès `3 ≤ c`, **`((q₁ ^ c : ℕ) : ℝ) < K (1 / 24) ^ 13`**
   et `(q₂ : ℝ) < K (1 / 24) ^ 7`. -/
theorem phi3_odd_prime_pow_ge_three_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₂ q₁ c : ℕ} (hq₂ : q₂.Prime) (hq₁ : q₁.Prime) (hq₂_odd : Odd q₂)
    (hc1 : 1 ≤ c) (heq : q₂ ^ 2 + q₂ + 1 = q₁ ^ c) :
    (Odd c ∧ q₁ ≠ 3) ∧
    (3 ≤ c → ((q₁ ^ c : ℕ) : ℝ) < K (1 / 24) ^ 13 ∧ (q₂ : ℝ) < K (1 / 24) ^ 7) := by
  have hodd_c : Odd c := by
    rcases Nat.even_or_odd c with ⟨t, ht⟩ | hodd
    · exfalso
      have hsq : q₂ ^ 2 + q₂ + 1 = (q₁ ^ t) ^ 2 := by
        rw [heq, ht, ← two_mul, mul_comm 2 t, pow_mul]
      have h1 : q₂ < q₁ ^ t := by
        by_contra hle
        have : (q₁ ^ t) ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have h2 : q₁ ^ t < q₂ + 1 := by
        by_contra hge
        have hle : (q₂ + 1) ^ 2 ≤ (q₁ ^ t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hsq1 : (q₂ + 1) ^ 2 = q₂ ^ 2 + 2 * q₂ + 1 := by ring
        have hq2_pos : 1 ≤ q₂ := hq₂.one_le
        omega
      omega
    · exact hodd
  have hq₁_ne3 : q₁ ≠ 3 := by
    intro h3
    subst h3
    by_cases hc1' : c = 1
    · rw [hc1', pow_one] at heq
      have := hq₂.two_le; nlinarith
    · have hc2 : 2 ≤ c := by omega
      have h9 : 9 ∣ q₂ ^ 2 + q₂ + 1 := by
        rw [heq]; exact dvd_trans (by decide : 9 ∣ 3 ^ 2) (pow_dvd_pow 3 hc2)
      have hmod9 : ((q₂ % 9) ^ 2 + (q₂ % 9) + 1) % 9 = 0 := by
        have hme : q₂ ^ 2 + q₂ + 1 ≡ (q₂ % 9) ^ 2 + (q₂ % 9) + 1 [MOD 9] :=
          (((Nat.mod_modEq q₂ 9).symm.pow 2).add (Nat.mod_modEq q₂ 9).symm).add_right 1
        rw [Nat.ModEq] at hme
        rw [← hme]; exact Nat.mod_eq_zero_of_dvd h9
      have hlt9 : q₂ % 9 < 9 := Nat.mod_lt q₂ (by decide)
      interval_cases (q₂ % 9) <;> norm_num at hmod9
  refine ⟨⟨hodd_c, hq₁_ne3⟩, fun hc3 ↦ ?_⟩
  have hK10 : 10 < K (1 / 24) := (abc_witness_seven_and_ten_lt_K K hABC).2 24 (by decide)
  have hK1 : 1 ≤ K (1 / 24) := by linarith
  have hKpos : 0 < K (1 / 24) := by linarith
  have hq₁_ge5 : 5 ≤ q₁ := by
    have h2 := hq₁.two_le
    have hq₁_odd : Odd q₁ := by
      have hodd_lhs : Odd (q₂ ^ 2 + q₂ + 1) := by
        obtain ⟨k, hk⟩ := hq₂_odd; refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩; rw [hk]; ring
      rw [heq] at hodd_lhs
      exact odd_of_dvd_odd_e1g1 hodd_lhs (dvd_pow_self q₁ (by omega))
    have := Nat.odd_iff.mp hq₁_odd; omega
  have habc_eq : 3 + (2 * q₂ + 1) ^ 2 = 4 * q₁ ^ c := by linarith
  have hcop : Nat.Coprime 3 ((2 * q₂ + 1) ^ 2) := by
    refine (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 ↦ ?_).pow_right 2
    have h3_rhs : 3 ∣ 4 * q₁ ^ c := by
      rw [← habc_eq]; exact dvd_add dvd_rfl (dvd_trans h3 (dvd_pow_self _ (by decide)))
    have h3_q1c : 3 ∣ q₁ ^ c := (by decide : Nat.Coprime 3 4).dvd_of_dvd_mul_left h3_rhs
    exact hq₁_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₁).mp (Nat.prime_three.dvd_of_dvd_pow h3_q1c)).symm
  have hrad : radical (3 * (2 * q₂ + 1) ^ 2 * (4 * q₁ ^ c)) ≤ 6 * (2 * q₂ + 1) * q₁ := by
    have hMpos : 0 < 6 * (2 * q₂ + 1) * q₁ := by positivity
    have hdvd : radical (3 * (2 * q₂ + 1) ^ 2 * (4 * q₁ ^ c)) ∣ 6 * (2 * q₂ + 1) * q₁ := by
      refine radical_dvd_of_prime_dvd_e1g1 hMpos fun r hr hd ↦ ?_
      rcases hr.dvd_mul.mp hd with h1 | h2
      · rcases hr.dvd_mul.mp h1 with h3 | h2q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h3 (by decide : 3 ∣ 6)) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h2q) 6) _
      · rcases hr.dvd_mul.mp h2 with h4 | hq1c
        · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (by simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using h4)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hr2 (by decide : 2 ∣ 6)) _) _
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1c) _
    exact Nat.le_of_dvd hMpos hdvd
  have habc := abc_nat_pow_e1g1 K hABC 24 (by decide) (by positivity) habc_eq hcop hrad (by decide)
  simp only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow] at habc
  have habc2 := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
  have h2q_lt : ((2 * q₂ + 1 : ℕ) : ℝ) ^ 2 < 4 * (q₁ : ℝ) ^ c := by
    have : (2 * q₂ + 1) ^ 2 < 4 * q₁ ^ c := by omega
    exact_mod_cast this
  have h36_bound : (36 : ℝ) ^ 25 ≤ (4 : ℝ) ^ 23 * K (1 / 24) ^ 26 := by
    have hnat : 36 ^ 25 ≤ 4 ^ 23 * 10 ^ 26 := by decide
    have hR : (36 : ℝ) ^ 25 ≤ (4 : ℝ) ^ 23 * (10 : ℝ) ^ 26 := by exact_mod_cast hnat
    exact le_trans hR (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hK10.le 26) (by positivity))
  have hq1_pow : (q₁ : ℝ) ^ (23 * c - 50) < K (1 / 24) ^ 74 := by
    have hmul : (4 : ℝ) ^ 23 * (q₁ : ℝ) ^ (23 * c - 50) * ((4 : ℝ) ^ 25 * (q₁ : ℝ) ^ (25 * c + 50)) <
        ((4 : ℝ) ^ 23 * K (1 / 24) ^ 74) * ((4 : ℝ) ^ 25 * (q₁ : ℝ) ^ (25 * c + 50)) := by
      have h48 : 23 * c - 50 + (25 * c + 50) = 48 * c := by omega
      have hL : (4 : ℝ) ^ 23 * (q₁ : ℝ) ^ (23 * c - 50) * ((4 : ℝ) ^ 25 * (q₁ : ℝ) ^ (25 * c + 50)) =
          ((4 * (q₁ : ℝ) ^ c) ^ 24) ^ 2 := by
        have h4 : (4 : ℝ) ^ 23 * (4 : ℝ) ^ 25 = (4 : ℝ) ^ 48 := by rw [← pow_add]
        have hq : (q₁ : ℝ) ^ (23 * c - 50) * (q₁ : ℝ) ^ (25 * c + 50) = (q₁ : ℝ) ^ (48 * c) := by
          rw [← pow_add, h48]
        rw [← pow_mul, mul_pow, ← pow_mul, show 24 * 2 = 48 by decide, mul_comm c 48, ← h4, ← hq]
        ring
      rw [hL]
      calc ((4 * (q₁ : ℝ) ^ c) ^ 24) ^ 2
          < (K (1 / 24) ^ 24 * (6 * ((2 * q₂ + 1 : ℕ) : ℝ) * (q₁ : ℝ)) ^ 25) ^ 2 := habc2
        _ = K (1 / 24) ^ 48 * (36 : ℝ) ^ 25 * ((((2 * q₂ + 1 : ℕ) : ℝ) ^ 2) ^ 25) * (q₁ : ℝ) ^ 50 := by
            have h36 : ((6 : ℝ) ^ 25) ^ 2 = (36 : ℝ) ^ 25 := by
              rw [← pow_mul, show 25 * 2 = 2 * 25 by decide, pow_mul]; norm_num
            have hK48 : (K (1 / 24) ^ 24) ^ 2 = K (1 / 24) ^ 48 := by rw [← pow_mul]
            have hq50 : ((q₁ : ℝ) ^ 25) ^ 2 = (q₁ : ℝ) ^ 50 := by rw [← pow_mul]
            have h2q50 : (((2 * q₂ + 1 : ℕ) : ℝ) ^ 25) ^ 2 = (((2 * q₂ + 1 : ℕ) : ℝ) ^ 2) ^ 25 := by
              rw [← pow_mul, ← pow_mul, mul_comm 25 2]
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hK48, h36, hq50, h2q50]; ring
        _ < K (1 / 24) ^ 48 * (36 : ℝ) ^ 25 * ((4 * (q₁ : ℝ) ^ c) ^ 25) * (q₁ : ℝ) ^ 50 := by
            gcongr
        _ ≤ K (1 / 24) ^ 48 * ((4 : ℝ) ^ 23 * K (1 / 24) ^ 26) * ((4 * (q₁ : ℝ) ^ c) ^ 25) * (q₁ : ℝ) ^ 50 := by
            gcongr
        _ = ((4 : ℝ) ^ 23 * K (1 / 24) ^ 74) * ((4 : ℝ) ^ 25 * (q₁ : ℝ) ^ (25 * c + 50)) := by
            have hK74 : K (1 / 24) ^ 48 * K (1 / 24) ^ 26 = K (1 / 24) ^ 74 := by rw [← pow_add]
            rw [mul_pow, ← pow_mul, mul_comm c 25, pow_add, ← hK74]; ring
    have h1 := lt_of_mul_lt_mul_right hmul (by positivity)
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have h6c : (q₁ : ℝ) ^ (6 * c) < K (1 / 24) ^ 74 :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq₁.one_lt.le) (by omega)) hq1_pow
  have hqc13 : (q₁ : ℝ) ^ c < K (1 / 24) ^ 13 :=
    lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 6)
      (by rw [← pow_mul, mul_comm c 6]; exact h6c) (by decide)
  have hq2_7 : (q₂ : ℝ) < K (1 / 24) ^ 7 := by
    have hq2_sq : (q₂ : ℝ) ^ 2 < K (1 / 24) ^ 13 := by
      have : (q₂ : ℝ) ^ 2 < (q₁ : ℝ) ^ c := by
        have : q₂ ^ 2 < q₁ ^ c := by omega
        exact_mod_cast this
      exact lt_trans this hqc13
    exact lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 2) hq2_sq (by decide)
  exact ⟨by simpa only [Nat.cast_pow] using hqc13, hq2_7⟩

/-- **[Bloc 2 — Thm 4 (MAÎTRE `EffectiveABC` à `N = 24`, TOUT `e₀ ≥ 1`, TOUT `g ≥ 1`, ZERO `Poly = 0`)]** :
Pour tout nombre parfait impair avec `P.α = 1`, `P.index.primeFactors = {q₀, q₁, q₂}` (`q₀, q₁, q₂`
distincts, `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`), dès que **`2 ≤ P.m.factorization q₁`**,
**`q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * e₁))`** et **`¬ (q₀ ∣ σ 1 (q₂ ^ (2 * e₂)))`** :
pour **TOUT `e₂ ≥ 1`** (tant `e₂ = 1` [`c = 1` & `c ≥ 3`] que `2 ≤ e₂`),
**`((q₁ ^ e₁ : ℕ) : ℝ) < K (1 / 24) ^ 20`**, **`(q₀ : ℝ) < K (1 / 24) ^ 21`**,
**`(q₁ : ℝ) < K (1 / 24) ^ 5`**, **`(q₂ : ℝ) < K (1 / 24) ^ 7`** et
**`(radical P.index : ℝ) < K (1 / 24) ^ 33`**. -/
theorem alpha_one_omega_three_sq_preimage_disjoint_complete_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ q₂ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, q₂})
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (he1 : 2 ≤ P.m.factorization q₁)
    (hq0_sq : q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))
    (hno_q0_q2 : ¬ (q₀ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)))) :
    ((q₁ ^ P.m.factorization q₁ : ℕ) : ℝ) < K (1 / 24) ^ 20 ∧
    (q₀ : ℝ) < K (1 / 24) ^ 21 ∧
    (q₁ : ℝ) < K (1 / 24) ^ 5 ∧
    (q₂ : ℝ) < K (1 / 24) ^ 7 ∧
    (radical P.index : ℝ) < K (1 / 24) ^ 33 := by
  have hK10 : 10 < K (1 / 24) := (abc_witness_seven_and_ten_lt_K K hABC).2 24 (by decide)
  have hK1 : 1 ≤ K (1 / 24) := by linarith
  have hKpos : 0 < K (1 / 24) := by linarith
  have hq₀_d : q₀ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀R_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hq₁R_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hq₂R_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_p.pos
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_e1g1 P).ne'⟩
  have hq₂_m : q₂ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₂_p, hq₂_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_d) hd_m2), (m_pos_e1g1 P).ne'⟩
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₂_odd : Odd q₂ := odd_of_dvd_odd_e1g1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_m) hm_n)
  set e₁ : ℕ := P.m.factorization q₁
  set e₂ : ℕ := P.m.factorization q₂
  have he2_ge1 : 1 ≤ e₂ :=
    (hq₂_p.dvd_iff_one_le_factorization (m_pos_e1g1 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₂_m)
  have hrad_eq : radical P.index = q₀ * q₁ * q₂ := by
    unfold radical
    rw [hpf, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring
  have hσ₁_dvd : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_e1g1 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ₂_dvd : σ 1 (q₂ ^ (2 * e₂)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_e1g1 P hα1 hq₀_m hp_dvd hq₂_m hne02.symm
  have hq0_sq_lt : (q₀ : ℝ) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁) := by
    have h1 : q₀ ^ 2 < 2 * q₁ ^ (2 * e₁) :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_e1g1 hq₁_p _) hq0_sq)
        (sigma_prime_pow_lt_two_pow_e1g1 hq₁_p)
    exact_mod_cast h1
  -- Core component abc inequality for `q₁`: `q₁ ^ (46 * e₁ - 52) < 2 ^ 25 * K ^ 48 * q₂ ^ 50`
  have hcore_q1 : (q₁ : ℝ) ^ (46 * e₁ - 52) < (2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 50 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    have hq₁2 : 2 ≤ q₁ := hq₁_p.two_le
    have hb_pos : 0 < (q₁ - 1) * σ 1 (q₁ ^ (2 * e₁)) := Nat.mul_pos (by omega) (sigma_pp_pos_e1g1 hq₁_p _)
    have hrad1 : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ≤
        q₁ ^ 2 * q₀ * q₂ := by
      have hMpos : 0 < q₁ * (q₁ - 1) * q₀ * q₂ :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₁_p.pos (by omega)) hq₀_p.pos) hq₂_p.pos
      have hdvd : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ∣
          q₁ * (q₁ - 1) * q₀ * q₂ := by
        refine radical_dvd_of_prime_dvd_e1g1 hMpos fun r hr hd ↦ ?_
        rw [one_mul] at hd
        rcases hr.dvd_mul.mp hd with h1 | h2
        · rcases hr.dvd_mul.mp h1 with hq1 | hσ
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1 q₁) q₀) q₂
          · have hr_d : r ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hσ hσ₁_dvd, (index_pos_e1g1 P).ne'⟩
            rw [hpf] at hr_d
            rcases Finset.mem_insert.mp hr_d with hr0 | hr12
            · rw [hr0]; exact dvd_mul_of_dvd_left (dvd_mul_left q₀ _) q₂
            · rcases Finset.mem_insert.mp hr12 with hr1 | hr2
              · rw [hr1] at hσ; exact absurd hσ (not_dvd_sigma_self_e1g1 hq₁_p)
              · rw [Finset.mem_singleton.mp hr2]; exact dvd_mul_left q₂ _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h2) (q₁ - 1)) q₀) q₂
      have hle1 := Nat.le_of_dvd hMpos hdvd
      have hle2 : q₁ * (q₁ - 1) ≤ q₁ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left q₁ (Nat.sub_le q₁ 1)
      exact le_trans hle1 (Nat.mul_le_mul_right q₂ (Nat.mul_le_mul_right q₀ hle2))
    have habc := abc_nat_pow_e1g1 K hABC 24 Nat.zero_lt_one hb_pos hgeom
      (Nat.coprime_one_left _) hrad1 (by decide)
    simp only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, ← pow_mul] at habc
    have habc2 := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
    have hmul : (q₁ : ℝ) ^ (46 * e₁ - 52) * (q₁ : ℝ) ^ (50 * e₁ + 100) <
        ((2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 50) * (q₁ : ℝ) ^ (50 * e₁ + 100) := by
      have hexp : 46 * e₁ - 52 + (50 * e₁ + 100) = (2 * e₁ + 1) * 24 * 2 := by omega
      have hL : (q₁ : ℝ) ^ (46 * e₁ - 52) * (q₁ : ℝ) ^ (50 * e₁ + 100) =
          ((q₁ : ℝ) ^ ((2 * e₁ + 1) * 24)) ^ 2 := by
        rw [← pow_add, hexp, ← pow_mul]
      rw [hL]
      calc ((q₁ : ℝ) ^ ((2 * e₁ + 1) * 24)) ^ 2
          < (K (1 / 24) ^ 24 * ((q₁ : ℝ) ^ 2 * (q₀ : ℝ) * (q₂ : ℝ)) ^ 25) ^ 2 := habc2
        _ = K (1 / 24) ^ 48 * (q₁ : ℝ) ^ 100 * (q₂ : ℝ) ^ 50 * ((q₀ : ℝ) ^ 2) ^ 25 := by
            have hK48 : (K (1 / 24) ^ 24) ^ 2 = K (1 / 24) ^ 48 := by rw [← pow_mul]
            have hq100 : (((q₁ : ℝ) ^ 2) ^ 25) ^ 2 = (q₁ : ℝ) ^ 100 := by rw [← pow_mul, ← pow_mul]
            have hq250 : ((q₂ : ℝ) ^ 25) ^ 2 = (q₂ : ℝ) ^ 50 := by rw [← pow_mul]
            have hq050 : ((q₀ : ℝ) ^ 25) ^ 2 = ((q₀ : ℝ) ^ 2) ^ 25 := by
              rw [← pow_mul, ← pow_mul, mul_comm 25 2]
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hK48, hq100, hq250, hq050]; ring
        _ < K (1 / 24) ^ 48 * (q₁ : ℝ) ^ 100 * (q₂ : ℝ) ^ 50 * (2 * (q₁ : ℝ) ^ (2 * e₁)) ^ 25 := by
            gcongr
        _ = ((2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 50) * (q₁ : ℝ) ^ (50 * e₁ + 100) := by
            have h50 : ((q₁ : ℝ) ^ (2 * e₁)) ^ 25 = (q₁ : ℝ) ^ (50 * e₁) := by
              rw [← pow_mul]; congr 1; ring
            rw [mul_pow, h50, pow_add]; ring
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  have h2_25_lt : (2 : ℝ) ^ 25 < K (1 / 24) ^ 8 := by
    calc (2 : ℝ) ^ 25 < (10 : ℝ) ^ 8 := by norm_num
      _ < K (1 / 24) ^ 8 := pow_lt_pow_left₀ hK10 (by norm_num) (by decide)
  -- Helper: from `q₁ ^ e₁ < K ^ 20`, `q₁ < K ^ 5`, `q₂ < K ^ 7`, conclude all 5 bounds!
  suffices hmain : (q₁ : ℝ) ^ e₁ < K (1 / 24) ^ 20 ∧ (q₁ : ℝ) < K (1 / 24) ^ 5 ∧ (q₂ : ℝ) < K (1 / 24) ^ 7 by
    have hq0_21 : (q₀ : ℝ) < K (1 / 24) ^ 21 := by
      have hsq : (q₀ : ℝ) ^ 2 < K (1 / 24) ^ 42 := by
        calc (q₀ : ℝ) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁) := hq0_sq_lt
          _ = 2 * ((q₁ : ℝ) ^ e₁) ^ 2 := by rw [mul_comm 2 e₁, pow_mul]
          _ < 2 * (K (1 / 24) ^ 20) ^ 2 := by gcongr; exact hmain.1
          _ ≤ K (1 / 24) ^ 2 * K (1 / 24) ^ 40 := by
              rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ = K (1 / 24) ^ 42 := by rw [← pow_add]
      exact lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 2) hsq (by decide)
    have hrad_33 : (radical P.index : ℝ) < K (1 / 24) ^ 33 := by
      rw [hrad_eq, Nat.cast_mul, Nat.cast_mul]
      calc (q₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)
          < K (1 / 24) ^ 21 * K (1 / 24) ^ 5 * K (1 / 24) ^ 7 := by
            have h1 := mul_lt_mul'' hq0_21 hmain.2.1 (by positivity) (by positivity)
            exact mul_lt_mul'' h1 hmain.2.2 (by positivity) (by positivity)
        _ = K (1 / 24) ^ 33 := by rw [← pow_add, ← pow_add]
    exact ⟨by simpa only [Nat.cast_pow] using hmain.1, hq0_21, hmain.2.1, hmain.2.2, hrad_33⟩
  -- Split on `e₂ = 1` vs `2 ≤ e₂`!
  by_cases he2_1 : e₂ = 1
  · -- `e₂ = 1`: `σ 1 (q₂ ^ 2) = q₂ ^ 2 + q₂ + 1` divides `P.index` and is coprime to `q₀` and `q₂`, so `= q₁ ^ c`!
    have hσ2_eq : σ 1 (q₂ ^ (2 * e₂)) = q₂ ^ 2 + q₂ + 1 := by
      rw [he2_1, mul_one, sigma_one_prime_pow hq₂_p]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have hpow_q1 : ∃ c : ℕ, 1 ≤ c ∧ q₂ ^ 2 + q₂ + 1 = q₁ ^ c := by
      have hpf_sub : (q₂ ^ 2 + q₂ + 1).primeFactors ⊆ {q₁} := by
        intro r hr
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_σ : r ∣ σ 1 (q₂ ^ (2 * e₂)) := hσ2_eq ▸ Nat.dvd_of_mem_primeFactors hr
        have hr_d : r ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₂_dvd, (index_pos_e1g1 P).ne'⟩
        rw [hpf] at hr_d
        rcases Finset.mem_insert.mp hr_d with hr0 | hr12
        · rw [hr0] at hr_σ; exact absurd hr_σ hno_q0_q2
        · rcases Finset.mem_insert.mp hr12 with hr1 | hr2
          · rw [hr1]; exact Finset.mem_singleton_self q₁
          · rw [Finset.mem_singleton.mp hr2] at hr_σ
            exact absurd hr_σ (not_dvd_sigma_self_e1g1 hq₂_p)
      have hne1 : q₂ ^ 2 + q₂ + 1 ≠ 1 := by have := hq₂_p.two_le; nlinarith
      obtain ⟨r, hr_in⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < q₂ ^ 2 + q₂ + 1)
      have hr_eq : r = q₁ := Finset.mem_singleton.mp (hpf_sub hr_in)
      have hpf_eq : (q₂ ^ 2 + q₂ + 1).primeFactors = {q₁} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hr_eq ▸ hr_in, fun x hx ↦ Finset.mem_singleton.mp (hpf_sub hx)⟩
      refine ⟨(q₂ ^ 2 + q₂ + 1).factorization q₁, ?_, ?_⟩
      · exact (hq₁_p.dvd_iff_one_le_factorization (by positivity)).mp
          (Nat.dvd_of_mem_primeFactors (hr_eq ▸ hr_in))
      · have hprod := Nat.prod_factorization_pow_eq_self (by positivity : q₂ ^ 2 + q₂ + 1 ≠ 0)
        rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hprod; exact hprod.symm
    obtain ⟨c, hc1, hq2_pow⟩ := hpow_q1
    have hT3 := phi3_odd_prime_pow_ge_three_effective_abc K hABC hq₂_p hq₁_p hq₂_odd hc1 hq2_pow
    by_cases hc_eq1 : c = 1
    · -- Case 4.1 (`e₂ = 1, c = 1`): `q₂ ^ 2 < q₁`!
      have hq2_lt_q1 : (q₂ : ℝ) ^ 2 < (q₁ : ℝ) := by
        rw [hc_eq1, pow_one] at hq2_pow
        have : q₂ ^ 2 < q₁ := by omega
        exact_mod_cast this
      have hq1_7e : (q₁ : ℝ) ^ (7 * e₁) < K (1 / 24) ^ 56 := by
        have hq2_50 : (q₂ : ℝ) ^ 50 < (q₁ : ℝ) ^ 25 := by
          have := pow_lt_pow_left₀ hq2_lt_q1 (by positivity) (by decide : 25 ≠ 0)
          rwa [← pow_mul] at this
        have h1 : (q₁ : ℝ) ^ (46 * e₁ - 77) * (q₁ : ℝ) ^ 25 < K (1 / 24) ^ 56 * (q₁ : ℝ) ^ 25 := by
          have hexp : 46 * e₁ - 77 + 25 = 46 * e₁ - 52 := by omega
          calc (q₁ : ℝ) ^ (46 * e₁ - 77) * (q₁ : ℝ) ^ 25
              = (q₁ : ℝ) ^ (46 * e₁ - 52) := by rw [← pow_add, hexp]
            _ < (2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 50 := hcore_q1
            _ < K (1 / 24) ^ 8 * K (1 / 24) ^ 48 * (q₁ : ℝ) ^ 25 := by
                have ha : (2 : ℝ) ^ 25 * K (1 / 24) ^ 48 < K (1 / 24) ^ 8 * K (1 / 24) ^ 48 :=
                  mul_lt_mul_of_pos_right h2_25_lt (by positivity)
                exact mul_lt_mul'' ha hq2_50 (by positivity) (by positivity)
            _ = K (1 / 24) ^ 56 * (q₁ : ℝ) ^ 25 := by rw [← pow_add]
        have h2 := lt_of_mul_lt_mul_right h1 (by positivity)
        exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq₁_p.one_lt.le) (by omega)) h2
      have hq1_e8 : (q₁ : ℝ) ^ e₁ < K (1 / 24) ^ 8 :=
        lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 7)
          (by rw [← pow_mul, mul_comm e₁ 7]; exact hq1_7e) (by decide)
      have hq1_4 : (q₁ : ℝ) < K (1 / 24) ^ 4 := by
        have hsq : (q₁ : ℝ) ^ 2 < K (1 / 24) ^ 8 :=
          lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq₁_p.one_lt.le) he1) hq1_e8
        exact lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 2) hsq (by decide)
      have hq2_2 : (q₂ : ℝ) < K (1 / 24) ^ 2 :=
        lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 2) (lt_trans hq2_lt_q1 hq1_4) (by decide)
      exact ⟨lt_of_lt_of_le hq1_e8 (pow_le_pow_right₀ hK1 (by decide)),
        lt_of_lt_of_le hq1_4 (pow_le_pow_right₀ hK1 (by decide)),
        lt_of_lt_of_le hq2_2 (pow_le_pow_right₀ hK1 (by decide))⟩
    · -- Case 4.2 (`e₂ = 1, 3 ≤ c`): `q₁ ^ c < K ^ 13`, `q₂ < K ^ 7`!
      have hc3 : 3 ≤ c := by obtain ⟨t, ht⟩ := hT3.1.1; omega
      obtain ⟨hqc13, hq2_7⟩ := hT3.2 hc3
      have hq2_50 : (q₂ : ℝ) ^ 50 < K (1 / 24) ^ 325 := by
        have hsq : (q₂ : ℝ) ^ 2 < K (1 / 24) ^ 13 := by
          have : (q₂ : ℝ) ^ 2 < ((q₁ ^ c : ℕ) : ℝ) := by
            have : q₂ ^ 2 < q₁ ^ c := by omega
            exact_mod_cast this
          exact lt_trans this hqc13
        have h25 := pow_lt_pow_left₀ hsq (by positivity) (by decide : 25 ≠ 0)
        simpa only [← pow_mul] using h25
      have hq1_20e : (q₁ : ℝ) ^ (20 * e₁) < K (1 / 24) ^ 381 := by
        have h1 : (q₁ : ℝ) ^ (46 * e₁ - 52) < K (1 / 24) ^ 381 := by
          calc (q₁ : ℝ) ^ (46 * e₁ - 52)
              < (2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 50 := hcore_q1
            _ < K (1 / 24) ^ 8 * K (1 / 24) ^ 48 * K (1 / 24) ^ 325 := by
                have ha : (2 : ℝ) ^ 25 * K (1 / 24) ^ 48 < K (1 / 24) ^ 8 * K (1 / 24) ^ 48 :=
                  mul_lt_mul_of_pos_right h2_25_lt (by positivity)
                exact mul_lt_mul'' ha hq2_50 (by positivity) (by positivity)
            _ = K (1 / 24) ^ 381 := by rw [← pow_add, ← pow_add]
        exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq₁_p.one_lt.le) (by omega)) h1
      have hq1_e20 : (q₁ : ℝ) ^ e₁ < K (1 / 24) ^ 20 :=
        lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 20)
          (by rw [← pow_mul, mul_comm e₁ 20]; exact hq1_20e) (by decide)
      have hq1_5 : (q₁ : ℝ) < K (1 / 24) ^ 5 := by
        have h3 : (q₁ : ℝ) ^ 3 < K (1 / 24) ^ 13 := by
          rw [Nat.cast_pow] at hqc13
          exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq₁_p.one_lt.le) hc3) hqc13
        exact lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 3) h3 (by decide)
      exact ⟨hq1_e20, hq1_5, hq2_7⟩
  · -- Case 4.3 (`2 ≤ e₂`): Component abc on `q₂` (NO `q₀` in radical!) gives `q₂ ^ 70 < K ^ 24 * q₁ ^ 25`!
    have he2_ge2 : 2 ≤ e₂ := by omega
    have hq2_70 : (q₂ : ℝ) ^ 70 < K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂)
      have hq₂2 : 2 ≤ q₂ := hq₂_p.two_le
      have hb_pos : 0 < (q₂ - 1) * σ 1 (q₂ ^ (2 * e₂)) := Nat.mul_pos (by omega) (sigma_pp_pos_e1g1 hq₂_p _)
      have hrad2 : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ (2 * e₂))) * q₂ ^ (2 * e₂ + 1)) ≤ q₂ ^ 2 * q₁ := by
        have hMpos : 0 < q₂ * (q₂ - 1) * q₁ := Nat.mul_pos (Nat.mul_pos hq₂_p.pos (by omega)) hq₁_p.pos
        have hdvd : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ (2 * e₂))) * q₂ ^ (2 * e₂ + 1)) ∣
            q₂ * (q₂ - 1) * q₁ := by
          refine radical_dvd_of_prime_dvd_e1g1 hMpos fun r hr hd ↦ ?_
          rw [one_mul] at hd
          rcases hr.dvd_mul.mp hd with h1 | h2
          · rcases hr.dvd_mul.mp h1 with hq2 | hσ
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq2 q₂) q₁
            · have hr_d : r ∈ P.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hσ hσ₂_dvd, (index_pos_e1g1 P).ne'⟩
              rw [hpf] at hr_d
              rcases Finset.mem_insert.mp hr_d with hr0 | hr12
              · rw [hr0] at hσ; exact absurd hσ hno_q0_q2
              · rcases Finset.mem_insert.mp hr12 with hr1 | hr2
                · rw [hr1]; exact dvd_mul_left q₁ _
                · rw [Finset.mem_singleton.mp hr2] at hσ
                  exact absurd hσ (not_dvd_sigma_self_e1g1 hq₂_p)
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h2) (q₂ - 1)) q₁
        have hle1 := Nat.le_of_dvd hMpos hdvd
        have hle2 : q₂ * (q₂ - 1) ≤ q₂ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left q₂ (Nat.sub_le q₂ 1)
        exact le_trans hle1 (Nat.mul_le_mul_right q₁ hle2)
      have habc := abc_nat_pow_e1g1 K hABC 24 Nat.zero_lt_one hb_pos hgeom
        (Nat.coprime_one_left _) hrad2 (by decide)
      simp only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, ← pow_mul] at habc
      have h120 : (q₂ : ℝ) ^ 120 ≤ (q₂ : ℝ) ^ ((2 * e₂ + 1) * 24) :=
        pow_le_pow_right₀ (by exact_mod_cast hq₂_p.one_lt.le) (by omega)
      have h1 : (q₂ : ℝ) ^ 70 * (q₂ : ℝ) ^ 50 < (K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25) * (q₂ : ℝ) ^ 50 := by
        calc (q₂ : ℝ) ^ 70 * (q₂ : ℝ) ^ 50 = (q₂ : ℝ) ^ 120 := by rw [← pow_add]
          _ ≤ (q₂ : ℝ) ^ ((2 * e₂ + 1) * 24) := h120
          _ < K (1 / 24) ^ 24 * ((q₂ : ℝ) ^ 2 * (q₁ : ℝ)) ^ 25 := habc
          _ = (K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25) * (q₂ : ℝ) ^ 50 := by
              rw [mul_pow, ← pow_mul]; ring
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hcore7 := pow_lt_pow_left₀ hcore_q1 (by positivity) (by decide : 7 ≠ 0)
    have hq2_5 := pow_lt_pow_left₀ hq2_70 (by positivity) (by decide : 5 ≠ 0)
    have h2_175_lt : (2 : ℝ) ^ 175 < K (1 / 24) ^ 53 := by
      have hnat : 2 ^ 175 < 10 ^ 53 := by decide
      have hR : (2 : ℝ) ^ 175 < (10 : ℝ) ^ 53 := by exact_mod_cast hnat
      exact lt_trans hR (pow_lt_pow_left₀ hK10 (by norm_num) (by decide))
    have hq1_77e : (q₁ : ℝ) ^ (77 * e₁) < K (1 / 24) ^ 509 := by
      have hmul : (q₁ : ℝ) ^ (322 * e₁ - 489) * (q₁ : ℝ) ^ 125 < K (1 / 24) ^ 509 * (q₁ : ℝ) ^ 125 := by
        have hexp : 322 * e₁ - 489 + 125 = (46 * e₁ - 52) * 7 := by omega
        calc (q₁ : ℝ) ^ (322 * e₁ - 489) * (q₁ : ℝ) ^ 125
            = ((q₁ : ℝ) ^ (46 * e₁ - 52)) ^ 7 := by rw [← pow_add, hexp, ← pow_mul]
          _ < ((2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 50) ^ 7 := hcore7
          _ = (2 : ℝ) ^ 175 * K (1 / 24) ^ 336 * ((q₂ : ℝ) ^ 70) ^ 5 := by
              have h2 : ((2 : ℝ) ^ 25) ^ 7 = (2 : ℝ) ^ 175 := by rw [← pow_mul]
              have hK : (K (1 / 24) ^ 48) ^ 7 = K (1 / 24) ^ 336 := by rw [← pow_mul]
              have hq : ((q₂ : ℝ) ^ 50) ^ 7 = ((q₂ : ℝ) ^ 70) ^ 5 := by rw [← pow_mul, ← pow_mul]
              rw [mul_pow, mul_pow, h2, hK, hq]
          _ < (2 : ℝ) ^ 175 * K (1 / 24) ^ 336 * (K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25) ^ 5 := by gcongr
          _ < K (1 / 24) ^ 53 * K (1 / 24) ^ 336 * (K (1 / 24) ^ 120 * (q₁ : ℝ) ^ 125) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2_175_lt (by positivity)) (by positivity)
          _ = K (1 / 24) ^ 509 * (q₁ : ℝ) ^ 125 := by
              have h509 : K (1 / 24) ^ 53 * K (1 / 24) ^ 336 * K (1 / 24) ^ 120 = K (1 / 24) ^ 509 := by
                rw [← pow_add, ← pow_add]
              rw [← h509]; ring
      have h1 := lt_of_mul_lt_mul_right hmul (by positivity)
      exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq₁_p.one_lt.le) (by omega)) h1
    have hq1_e7 : (q₁ : ℝ) ^ e₁ < K (1 / 24) ^ 7 :=
      lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 77)
        (by rw [← pow_mul, mul_comm e₁ 77]; exact hq1_77e) (by decide)
    have hq1_4 : (q₁ : ℝ) < K (1 / 24) ^ 4 := by
      have hsq : (q₁ : ℝ) ^ 2 < K (1 / 24) ^ 7 :=
        lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq₁_p.one_lt.le) he1) hq1_e7
      exact lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 2) hsq (by decide)
    have hq2_2 : (q₂ : ℝ) < K (1 / 24) ^ 2 := by
      have h70 : (q₂ : ℝ) ^ 70 < K (1 / 24) ^ 124 := by
        calc (q₂ : ℝ) ^ 70 < K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 := hq2_70
          _ < K (1 / 24) ^ 24 * (K (1 / 24) ^ 4) ^ 25 := by gcongr
          _ = K (1 / 24) ^ 124 := by rw [← pow_mul, ← pow_add]
      exact lt_pow_of_pow_lt_pow_e1g1 hK1 (by decide : 0 < 70) h70 (by decide)
    exact ⟨lt_of_lt_of_le hq1_e7 (pow_le_pow_right₀ hK1 (by decide)),
      lt_of_lt_of_le hq1_4 (pow_le_pow_right₀ hK1 (by decide)),
      lt_of_lt_of_le hq2_2 (pow_le_pow_right₀ hK1 (by decide))⟩

/-! ### Bloc 3 — Fermeture `100 %` `e₀ = 1, ω(d) = 3, q₀ ^ 2 ∣ σ(q₁ ^ (2 e₁))` (4 variantes *abc*) -/

/-- **[Bloc 3 — Thm 5 (Finitude 4 variantes *abc*, ZERO `Poly = 0`)]** :
Fermeture complète sous `EffectiveABC`, `ABC`, `NTermABC` et `BakerExplicitABC` (ZERO `Poly = 0`!)
de l'ensemble des nombres parfaits impairs avec `P.α = 1`, `omega P.index = 3`, `P.m.factorization q₀ = 1`,
et un premier `q₁ ∈ P.index.primeFactors` tel que `q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * e₁))` avec
(`eulerGeneratorCofactor P q₀ = 1` [tout `e₁, e₂ ≥ 1`] ou `2 ≤ P.m.factorization q₁` [tout `g ≥ 1`]). -/
theorem alpha_one_omega_three_e0_one_sq_preimage_finite_of_abc :
    let S_cap : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧
        omega P.index = 3 ∧
        ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 1 ∧
          ∃ q₁ ∈ P.index.primeFactors,
            q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧
            (eulerGeneratorCofactor P q₀ = 1 ∨ 2 ≤ P.m.factorization q₁)}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∀ n ∈ S_cap, ∀ (P : OddPerfectParams n), P.α = 1 → omega P.index = 3 →
        (∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 1 ∧
          ∃ q₁ ∈ P.index.primeFactors, q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧
            (eulerGeneratorCofactor P q₀ = 1 ∨ 2 ≤ P.m.factorization q₁)) →
        (radical P.index : ℝ) < K (1 / 24) ^ 33) ∧
      (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) ∧
    (ABCConjectureStmt → S_cap.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) ∧
    (BakerExplicitABCStmt → (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) := by
  intro S_cap
  have hrad_core : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      ∀ n, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 → omega P.index = 3 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      P.m.factorization q₀ = 1 →
      ∀ q₁ ∈ P.index.primeFactors, q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) →
      (eulerGeneratorCofactor P q₀ = 1 ∨ 2 ≤ P.m.factorization q₁) →
      (radical P.index : ℝ) < K (1 / 24) ^ 33 := by
    intro K hABC n hodd hperf P hα1 hω3 q₀ hq₀_m hp_dvd he0 q₁ hq₁_d hq0_sq hcond
    have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hq₀_d : q₀ ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hq₀_p, (hq₀_p.dvd_iff_one_le_factorization (index_pos_e1g1 P).ne').mpr (by omega),
        (index_pos_e1g1 P).ne'⟩
    have hne01 : q₀ ≠ q₁ := fun h ↦ by
      rw [← h] at hq0_sq
      exact not_dvd_sigma_self_e1g1 hq₀_p (dvd_trans (dvd_pow_self q₀ (by decide)) hq0_sq)
    have hcard_er : ((P.index.primeFactors.erase q₀).erase q₁).card = 1 := by
      have h1 : (P.index.primeFactors.erase q₀).card = 2 := by
        rw [Finset.card_erase_of_mem hq₀_d]; unfold omega at hω3; omega
      have hq₁_in : q₁ ∈ P.index.primeFactors.erase q₀ := Finset.mem_erase.mpr ⟨hne01.symm, hq₁_d⟩
      rw [Finset.card_erase_of_mem hq₁_in, h1]
    obtain ⟨q₂, hq₂_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hq₂_in : q₂ ∈ (P.index.primeFactors.erase q₀).erase q₁ := by rw [hq₂_eq]; simp
    have hne12 : q₁ ≠ q₂ := (Finset.mem_erase.mp hq₂_in).1.symm
    have hq₂_in0 : q₂ ∈ P.index.primeFactors.erase q₀ := (Finset.mem_erase.mp hq₂_in).2
    have hne02 : q₀ ≠ q₂ := (Finset.mem_erase.mp hq₂_in0).1.symm
    have hq₂_d : q₂ ∈ P.index.primeFactors := (Finset.mem_erase.mp hq₂_in0).2
    have hpf : P.index.primeFactors = {q₀, q₁, q₂} := by
      have hsub : ({q₀, q₁, q₂} : Finset ℕ) ⊆ P.index.primeFactors := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hq₀_d
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hq₁_d
          · rw [Finset.mem_singleton.mp hx2]; exact hq₂_d
      have hcard : ({q₀, q₁, q₂} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
      exact (Finset.eq_of_subset_of_card_le hsub (by unfold omega at hω3; omega)).symm
    have he1 : 2 ≤ P.m.factorization q₁ := by
      rcases hcond with hg1 | he1'
      · have hT1 := (alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀_m hp_dvd he0 hg1).2.2.2.2 (by omega)
        have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
        have hd_m2 : P.index ∣ P.m ^ 2 :=
          ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
        have hq₁_m : q₁ ∣ P.m := hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2)
        have he1_pos : 1 ≤ P.m.factorization q₁ := (hq₁_p.dvd_iff_one_le_factorization (m_pos_e1g1 P).ne').mp hq₁_m
        by_contra hlt2
        have he1_1 : P.m.factorization q₁ = 1 := by omega
        have hq0_dvd : q₀ ∣ q₁ ^ 2 + q₁ + 1 := by
          have h1 : q₀ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := dvd_trans (dvd_pow_self q₀ (by decide)) hq0_sq
          rw [he1_1, mul_one, sigma_one_prime_pow hq₁_p] at h1
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h1
          convert h1 using 1; ring
        exact hT1.2.2 q₁ hq0_dvd
      · exact he1'
    -- Since `v_d(q₀) = 2` and `q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * e₁))`, `¬ (q₀ ∣ σ 1 (q₂ ^ (2 * e₂)))`!
    have hno_q0_q2 : ¬ (q₀ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))) := by
      intro hd2
      have hd_m2 : P.index ∣ P.m ^ 2 :=
        ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
      have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
      have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
      have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_e1g1 P).ne'⟩
      have hq₂_m : q₂ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hq₂_p, hq₂_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_d) hd_m2), (m_pos_e1g1 P).ne'⟩
      have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
        dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
      have htrip_dvd : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) *
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁)) * σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ∣
          σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_prod_e1g1 P]
        have hsub : ({q₀, q₁, q₂} : Finset ℕ) ⊆ P.m.primeFactors := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hq₀_m
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hq₁_m
            · rw [Finset.mem_singleton.mp hx2]; exact hq₂_m
        have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hsub
        rwa [Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12] at hprod
      have hpmul : P.p * (q₀ ^ 3) ∣ P.p * P.index := by
        rw [← hσ_eq]
        have hq3 : q₀ ^ 3 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) * σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := by
          rw [show q₀ ^ 3 = q₀ ^ 2 * q₀ by ring]; exact mul_dvd_mul hq0_sq hd2
        exact dvd_trans (mul_dvd_mul hp_dvd hq3) htrip_dvd
      have hq03_d : q₀ ^ 3 ∣ P.index := (mul_dvd_mul_iff_left P.hp_prime.ne_zero).mp hpmul
      have h3le : 3 ≤ P.index.factorization q₀ :=
        (hq₀_p.pow_dvd_iff_le_factorization (index_pos_e1g1 P).ne').mp hq03_d
      omega
    exact (alpha_one_omega_three_sq_preimage_disjoint_complete_abc K hABC hodd P hα1 hq₀_m hp_dvd
      hpf hne01 hne02 hne12 he1 hq0_sq hno_q0_q2).2.2.2.2
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite := by
    intro K hABC
    obtain ⟨R, hR⟩ := exists_nat_gt (K (1 / 24) ^ 33)
    obtain ⟨B, hB⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
    have hlt : ∀ n ∈ S_cap, n < B := by
      rintro n ⟨hodd, hperf, P, hα1, hω3, q₀, hq₀_m, hp_dvd, he0, q₁, hq₁_d, hq0_sq, hcond⟩
      have hradR := hrad_core K hABC n hodd hperf P hα1 hω3 q₀ hq₀_m hp_dvd he0 q₁ hq₁_d hq0_sq hcond
      have hrad_le : radical P.index ≤ R := by
        have : (radical P.index : ℝ) < (R : ℝ) := lt_trans hradR hR
        exact Nat.le_of_lt (by exact_mod_cast this)
      exact hB n hodd hperf P hrad_le
    exact ⟨⟨B, hlt⟩, (Set.finite_Iio_nat B).subset fun n hn ↦ hlt n hn⟩
  refine ⟨fun K hABC ↦ ⟨fun n hn P hα1 hω3 ⟨q₀, hq₀_m, hp_dvd, he0, q₁, hq₁_d, hq0_sq, hcond⟩ ↦
      hrad_core K hABC n hn.1 hn.2.1 P hα1 hω3 q₀ hq₀_m hp_dvd he0 q₁ hq₁_d hq0_sq hcond,
      heff K hABC⟩,
    fun hABC ↦ by obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_e1g1 hABC; exact (heff K hEff).2,
    fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ by obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker; exact heff K hEff⟩

/-! ### Bloc 4 — Pont `AssemblyStatusV9` (coût nul sur `B`) & Filtre anti-*spoof* `100 % ℕ` -/

/-- **[Bloc 4 — Thm 6 (Pont direct sur `AssemblyStatusV9.lean` — ZERO coût sur `B`)]** :
Resserre immédiatement `ResLockCOmegaGe3G1V9` et `ResLockCOmegaGe3GGt1V9` dès `K (1 / 24) ^ 33 ≤ R` :
1. Sur `ResLockCOmegaGe3G1V9` avec `e₀ = 1` :
   - **`P.s ≠ 1`** (`3 ≤ P.s`), `q₀ = 3 ∨ q₀ % 12 = 11`, et somme pur-`v` `≤ 1` (tout `ω(d) ≥ 3`) ;
   - Si `omega P.index = 3`, alors **`q₀ % 12 = 11`**, **AUCUN `q ∈ P.index.primeFactors` ne vérifie `q₀ ^ 2 ∣ σ(q ^ (2 * e_q))`**,
     donc **`q₀` DOIT se scinder `1 + 1`** sur deux premiers distincts (au moins un dans `P.index.primeFactors` avec `2 ≤ e`) !
2. Sur `ResLockCOmegaGe3GGt1V9` avec `omega P.index = 3 ∧ e₀ = 1` :
   - Aucun `q ∈ P.index.primeFactors` avec `2 ≤ P.m.factorization q` ne vérifie `q₀ ^ 2 ∣ σ(q ^ (2 * e_q))`. -/
theorem assembly_v9_e0_one_g_one_tight_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (R K_d M : ℕ) (hR : K (1 / 24) ^ 33 ≤ (R : ℝ))
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockCOmegaGe3G1V9 R K_d M n P q₀ → P.m.factorization q₀ = 1 →
      P.s ≠ 1 ∧ 3 ≤ P.s ∧ (q₀ = 3 ∨ q₀ % 12 = 11) ∧
      (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1 ∧
      (omega P.index = 3 →
        q₀ % 12 = 11 ∧
        (∀ q ∈ P.index.primeFactors, ¬ (q₀ ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)))) ∧
        ∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 ∧
          2 ≤ P.m.factorization q₁)) ∧
    (ResLockCOmegaGe3GGt1V9 R K_d M n P q₀ → omega P.index = 3 → P.m.factorization q₀ = 1 →
      ∀ q ∈ P.index.primeFactors, 2 ≤ P.m.factorization q →
        ¬ (q₀ ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)))) := by
  have hM := alpha_one_omega_three_e0_one_sq_preimage_finite_of_abc.1 K hABC
  refine ⟨fun hG1 he0 ↦ ?_, fun hGt1 hω3 he0 q hq_d heq2 hsq ↦ ?_⟩
  · have hv5 : ResLockCOmegaGe3G1V5 R K_d M n P q₀ := hG1.1.1.1.1
    have hα1 : P.α = 1 := hv5.1
    have hRlt : R < radical P.index := hv5.2.2.1
    have hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
    have hg1 : eulerGeneratorCofactor P q₀ = 1 := hv5.2.2.2.2.2.2.2.2.2.2.1
    have hT1 := alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀_m hp_dvd he0 hg1
    have hT2 := alpha_one_e0_one_g_one_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0 hg1
    refine ⟨hT1.1, hT1.2.1, hT1.2.2.1, hT2.2.1, fun hω3 ↦ ?_⟩
    have h11 : q₀ % 12 = 11 := (hT1.2.2.2.2 (by omega)).1
    have hno_sq : ∀ q ∈ P.index.primeFactors, ¬ (q₀ ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q))) := by
      intro q hq_d hsq
      have hn_in : n ∈ {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧
          omega P.index = 3 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧ P.m.factorization q₀ = 1 ∧
          ∃ q₁ ∈ P.index.primeFactors, q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧
          (eulerGeneratorCofactor P q₀ = 1 ∨ 2 ≤ P.m.factorization q₁)} :=
        ⟨hodd, hperf, P, hα1, hω3, q₀, hq₀_m, hp_dvd, he0, q, hq_d, hsq, Or.inl hg1⟩
      have hrad := hM.1 n hn_in P hα1 hω3 ⟨q₀, hq₀_m, hp_dvd, he0, q, hq_d, hsq, Or.inl hg1⟩
      have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
      linarith
    obtain ⟨q₁, hq₁_d, hne, hdvd, he1_imp⟩ := hT2.2.2.2
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
    have hge1 : 1 ≤ (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ :=
      (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1g1 hq₁_p _).ne').mp hdvd
    have hle1 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ ≤ 1 := by
      by_contra h2
      exact hno_sq q₁ hq₁_d ((hq₀_p.pow_dvd_iff_le_factorization
        (sigma_pp_pos_e1g1 hq₁_p _).ne').mpr (by omega))
    exact ⟨h11, hno_sq, q₁, hq₁_d, hne, by omega, he1_imp (by omega)⟩
  · have hv5 : ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ := hGt1.1.1.1.1
    have hα1 : P.α = 1 := hv5.1
    have hRlt : R < radical P.index := hv5.2.2.1
    have hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
    have hn_in : n ∈ {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧
        omega P.index = 3 ∧ ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧ P.m.factorization q₀ = 1 ∧
        ∃ q₁ ∈ P.index.primeFactors, q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧
        (eulerGeneratorCofactor P q₀ = 1 ∨ 2 ≤ P.m.factorization q₁)} :=
      ⟨hodd, hperf, P, hα1, hω3, q₀, hq₀_m, hp_dvd, he0, q, hq_d, hsq, Or.inr heq2⟩
    have hrad := hM.1 n hn_in P hα1 hω3 ⟨q₀, hq₀_m, hp_dvd, he0, q, hq_d, hsq, Or.inr heq2⟩
    have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
    linarith

/-- **[Bloc 4 — Thm 7 (Filtre anti-*spoof* `100 % ℕ` & témoins exacts `T25a`)]** :
Certifie symboliquement (`IMP-04`) que `descartesSpoof` échoue sur la primalité de `22021` et la
perfection, et valide les témoins concrets `q₀ = 59` (`59 % 12 = 11`, `p = 3541` premier,
`3542 = 2 * 1771`, `s = 1771 ≠ 1`) et `3 ^ 2 + 3 + 1 = 13` / `18 ^ 2 + 18 + 1 = 7 ^ 3`. -/
theorem descartesSpoof_and_eo_one_g_one_volet_a_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (Nat.Prime 59 ∧ 59 % 12 = 11 ∧ Nat.Prime 3541 ∧
      59 ^ 2 + 59 + 1 = 3541 ∧ 59 ^ 2 + 59 + 2 = 2 * 1771 ∧ 1771 ≠ 1) ∧
    (3 ^ 2 + 3 + 1 = 13 ∧ 18 ^ 2 + 18 + 1 = 7 ^ 3) := by
  have hsp := descartesSpoof_assembly_status_v9_filter.1.2.2.2.2.1.1
  refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1⟩,
    ⟨by norm_num, by decide, by norm_num, by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩⟩

end T25aLockCEoOneGOneVoletAProbe

section ProbeChecks
#print axioms T25aLockCEoOneGOneVoletAProbe.alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve
#print axioms T25aLockCEoOneGOneVoletAProbe.alpha_one_e0_one_g_one_pure_v_val_sum_le_one
#print axioms T25aLockCEoOneGOneVoletAProbe.phi3_odd_prime_pow_ge_three_effective_abc
#print axioms T25aLockCEoOneGOneVoletAProbe.alpha_one_omega_three_sq_preimage_disjoint_complete_abc
#print axioms T25aLockCEoOneGOneVoletAProbe.alpha_one_omega_three_e0_one_sq_preimage_finite_of_abc
#print axioms T25aLockCEoOneGOneVoletAProbe.assembly_v9_e0_one_g_one_tight_bridge
#print axioms T25aLockCEoOneGOneVoletAProbe.descartesSpoof_and_eo_one_g_one_volet_a_filter
end ProbeChecks
'''

def main():
    t0 = time.perf_counter()
    print(f"Running read-only Lean v4.37.0 probe for T25a ({len(LEAN_T25A.splitlines())} lines)...")
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=LEAN_T25A,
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
