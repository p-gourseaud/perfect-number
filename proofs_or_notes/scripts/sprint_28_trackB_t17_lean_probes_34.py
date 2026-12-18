#!/usr/bin/env python3
"""
Sprint 28 (Cycle 54) — Track B (`T17` — `LockCEoOneDeep.lean`) :
Sondes Lean `v4.37.0` 3 & 4 — 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`),
zéro `sorry`, zéro `lake build`, zéro modification de `.lean`.

  - SONDE 3 (Bloc 3) : Percées `T17-D` (Cas A COMPLET `e₀ = 1`, TOUT `k, g`, `N = 96`, 10/10 sous-cas)
                       & `T17-C` (exposants élevés dans `J` : `|J|=1, 3 ≤ e₁` à `N=120`,
                       `|J|=2, 3(e₁+e₂) < 2 e₁ e₂` à `N=896`, `k=3, 2 ≤ e₁, e₂=2, a₂=2` à `N=32`)
                       & `T17-A2` (`e₀ = 1, g ≤ G₀` incl. `g = 3` à `N = 60`).
  - SONDE 4 (Bloc 4) : Percée `T17-E` (FERMETURE 100 % DE `ω(d) = 3`, ZÉRO `Poly_plane` :
                       Step 6 `q₂ ∣ σ(r^(2e_r))` à `N = 180` + Step 7–8 Kühnel + NL + Goorm. + Nielsen +
                       assemblage complet `lock_c_omega_three_complete_of_joint_radical`)
                       & pont `AssemblyStatusV7 → V8` (`hResC_g1_J` gagne `K_d < omega P.index` et
                       `hResC_gt1_J` gagne `4 ≤ omega P.index`, ZÉRO `Poly_plane` !).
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
public import Strategy.Proofs.LockCEoTwoComplete

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace ProbeT17_3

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

private theorem q0_lt_two_mul_pow_p3 {a qj ej : ℕ} (hqj : qj.Prime)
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
  exact lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_p3 hqj (2 * ej)) hdvd) hσ_lt

private theorem radical_le_of_prime_dvd_p3 {a M : ℕ} (hM : 0 < M)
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

/-- Borne par-composante `Eq_j` (`(q j)^((2 e_j - 1)*N - 2) < K(1/N)^N * q₀^(N+1) * (R' / q_j)^(N+1)`). -/
theorem alpha_one_per_component_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 1 ≤ N)
    {n q₀ qj ej R' : ℕ} (P : OddPerfectParams n)
    (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hR'_pos : 0 < R')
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
    Nat.zero_lt_one (Nat.mul_pos (by omega) (sigma_pp_pos_p3 hqj_p _)) heq (Nat.coprime_one_left _)
  set Rb : ℕ := (qj - 1) * qj * q₀ * R_o
  have hRb_pos : 0 < Rb := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hqj_p.pos) hq₀_p.pos) hRo_pos
  have hrad_le : radical (1 * ((qj - 1) * σ 1 (qj ^ (2 * ej))) * qj ^ (2 * ej + 1)) ≤ Rb := by
    refine radical_le_of_prime_dvd_p3 hRb_pos fun r hr hrd ↦ ?_
    rw [one_mul] at hrd
    rcases hr.dvd_mul.mp hrd with hrb | hrc
    · rcases hr.dvd_mul.mp hrb with hr1 | hrσ
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 qj) q₀) R_o
      · have hrd_d : r ∣ P.index := dvd_trans hrσ hσ_dvd
        have hrrad : r ∣ q₀ * R' := hrad_d ▸ Finset.dvd_prod_of_mem (fun x ↦ x)
          (Nat.mem_primeFactors.mpr ⟨hr, hrd_d, (index_pos_p3 P).ne'⟩)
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
    have h1 : (qj - 1) * qj < qj ^ 2 := by nlinarith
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
  have hle_lhs : (qj : ℝ) ^ ((2 * ej - 1) * N - 2) * (qj : ℝ) ^ (2 * (N + 1)) ≤
      (qj : ℝ) ^ ((2 * ej + 1) * N) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hqj_p.one_le) (by
      rcases Nat.eq_zero_or_pos ej with rfl | he1
      · simp; omega
      · have h1 : (2 * ej - 1) * N + 2 * N = (2 * ej + 1) * N := by
          zify [show 1 ≤ 2 * ej by omega]; ring
        omega)
  have hcomb := lt_of_le_of_lt hle_lhs hN_pow
  have hrew : K (1 / (N : ℝ)) ^ N * ((qj : ℝ) ^ (2 * (N + 1)) * (q₀ : ℝ) ^ (N + 1) * (R_o : ℝ) ^ (N + 1)) =
      (K (1 / (N : ℝ)) ^ N * (q₀ : ℝ) ^ (N + 1) * (R_o : ℝ) ^ (N + 1)) * (qj : ℝ) ^ (2 * (N + 1)) := by ring
  rw [hrew] at hcomb
  exact lt_of_mul_lt_mul_right hcomb hpos.le

/-- **Percée `T17-C` (Partie 2) — `|J| = 2, a₁ = a₂ = 1, 3 * (e₁ + e₂) < 2 * e₁ * e₂` (TOUT `k ≥ 3, g ≥ 1`, `N = 896`)** :
Vérification en exposants 100 % entiers (sans `ring` sur `2 ^ k` pour `k > 256` [`IMP-04`]) ! -/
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
  have hK_pos : 0 < K (1 / 896) := (hABC (1 / 896) (by norm_num)).1
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_p3 K hABC (Nat.ceil ((2 : ℝ) ^ 359 * M ^ 269))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12 hd1 hd2 hpair hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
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
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * e i₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hrad_g_dvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ ∣ R' := fun ℓ hℓ hℓg ↦ by
    have hℓ_d : ℓ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓg hg_dvd_d, (index_pos_p3 P).ne'⟩
    have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
    have hℓ_ne : ℓ ≠ q₀ := fun heq ↦ hℓ.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hℓg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hℓ hq₀_p).mpr hℓ_ne).dvd_of_dvd_mul_left hℓ_rad
  have hEq2_raw := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hEq2_raw
  have hEq2 : P_rest ^ 1790 < C ^ 1792 * (g : ℝ) ^ 896 * (R' : ℝ) ^ 3584 * (q₀ : ℝ) ^ 1798 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0
    rw [he0'] at hEq2_raw
    have hrew : C ^ 1792 * (g : ℝ) ^ 896 * (R' : ℝ) ^ 3584 * (q₀ : ℝ) ^ 7168 =
        (q₀ : ℝ) ^ 5370 * (C ^ 1792 * (g : ℝ) ^ 896 * (R' : ℝ) ^ 3584 * (q₀ : ℝ) ^ 1798) := by
      have hq : (q₀ : ℝ) ^ 7168 = (q₀ : ℝ) ^ 5370 * (q₀ : ℝ) ^ 1798 := by rw [← pow_add]
      rw [hq]; ring
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) ^ 5370 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 5370
    exact lt_of_mul_lt_mul_left (by simpa only [hrew] using hEq2_raw) hq_pos.le
  have hEq1 : (g : ℝ) ^ 896 < K (1 / 896) ^ 896 * (R' : ℝ) ^ 897 * (q₀ : ℝ) ^ 900 := by
    have h := alpha_one_eq1_cofactor_abc_bound K hABC 896 (by decide) P hq₀_p hq₀_ge3 hg_pos hR'_pos
      hσ_eq_gp hrad_g_dvd
    have he0' : e i₀ = 1 := he0
    rw [he0'] at h; norm_num only at h; exact h
  have hcomb : P_rest ^ 1790 < M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698 := by
    have hCMK : C ^ 1792 * K (1 / 896) ^ 896 ≤ M ^ 2688 := by
      calc
        C ^ 1792 * K (1 / 896) ^ 896 ≤ M ^ 1792 * M ^ 896 :=
          mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM _) (pow_le_pow_left₀ hK_pos.le hKM _)
            (by positivity) (by positivity)
        _ = M ^ 2688 := by rw [← pow_add]
    have h1 := lt_trans hEq2 (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hEq1 (by positivity)) (by positivity)) (by positivity))
    have hrew : C ^ 1792 * (K (1 / 896) ^ 896 * (R' : ℝ) ^ 897 * (q₀ : ℝ) ^ 900) *
        (R' : ℝ) ^ 3584 * (q₀ : ℝ) ^ 1798 =
        (C ^ 1792 * K (1 / 896) ^ 896) * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698 := by
      have hR : (R' : ℝ) ^ 897 * (R' : ℝ) ^ 3584 = (R' : ℝ) ^ 4481 := by rw [← pow_add]
      have hq : (q₀ : ℝ) ^ 900 * (q₀ : ℝ) ^ 1798 = (q₀ : ℝ) ^ 2698 := by rw [← pow_add]
      calc
        C ^ 1792 * (K (1 / 896) ^ 896 * (R' : ℝ) ^ 897 * (q₀ : ℝ) ^ 900) * (R' : ℝ) ^ 3584 * (q₀ : ℝ) ^ 1798
            = (C ^ 1792 * K (1 / 896) ^ 896) * ((R' : ℝ) ^ 897 * (R' : ℝ) ^ 3584) *
                ((q₀ : ℝ) ^ 900 * (q₀ : ℝ) ^ 1798) := by ring
        _ = (C ^ 1792 * K (1 / 896) ^ 896) * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698 := by rw [hR, hq]
    rw [hrew] at h1
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCMK (by positivity)) (by positivity))
  -- Exposants entiers `A₁, A₂` avec preuve universelle `2708 ≤ A₁ + A₂ ≤ 3584`
  set e1 : ℕ := e j₁
  set e2 : ℕ := e j₂
  have he1_ge2 : 2 ≤ e1 := by have := he_pos j₁; have := he_pos j₂; nlinarith
  have he2_ge2 : 2 ≤ e2 := by have := he_pos j₁; have := he_pos j₂; nlinarith
  have h14_pair : 14 * (e1 + e2) ≤ 9 * e1 * e2 := by
    have hcases : (e1 = 2 ∧ 7 ≤ e2) ∨ (e2 = 2 ∧ 7 ≤ e1) ∨ (e1 = 3 ∧ 4 ≤ e2) ∨ (e2 = 3 ∧ 4 ≤ e1) ∨ (4 ≤ e1 ∧ 4 ≤ e2) := by
      by_cases h1 : e1 = 2
      · left; exact ⟨h1, by omega⟩
      · by_cases h2 : e2 = 2
        · right; left; exact ⟨h2, by omega⟩
        · by_cases h3 : e1 = 3
          · right; right; left; exact ⟨h3, by omega⟩
          · by_cases h4 : e2 = 3
            · right; right; right; left; exact ⟨h4, by omega⟩
            · right; right; right; right; omega
    rcases hcases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, h2⟩ <;> nlinarith
  set A1 : ℕ := (3580 * e1 - 2701) / (2 * e1)
  set A2 : ℕ := (3580 * e2 - 2701) / (2 * e2)
  have hA1_le : 2 * e1 * A1 + 4491 ≤ 1790 * (2 * e1 + 1) := by
    have hdiv : 2 * e1 * A1 ≤ 3580 * e1 - 2701 := Nat.mul_div_le _ _
    omega
  have hA2_le : 2 * e2 * A2 + 4491 ≤ 1790 * (2 * e2 + 1) := by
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
  have hq0_1 : (q₀ : ℝ) < 2 * (q j₁ : ℝ) ^ (2 * e1) := by exact_mod_cast q0_lt_two_mul_pow_p3 (hq_p j₁) hd1
  have hq0_2 : (q₀ : ℝ) < 2 * (q j₂ : ℝ) ^ (2 * e2) := by exact_mod_cast q0_lt_two_mul_pow_p3 (hq_p j₂) hd2
  have hq0_prod : (q₀ : ℝ) ^ (A1 + A2) < (2 : ℝ) ^ (A1 + A2) * ((q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₂ : ℝ) ^ (2 * e2 * A2)) := by
    have h1 : (q₀ : ℝ) ^ A1 ≤ (2 : ℝ) ^ A1 * (q j₁ : ℝ) ^ (2 * e1 * A1) := by
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hq0_1.le A1
      simpa only [mul_pow, ← pow_mul] using hp
    have h2 : (q₀ : ℝ) ^ A2 < (2 : ℝ) ^ A2 * (q j₂ : ℝ) ^ (2 * e2 * A2) := by
      have hp := pow_lt_pow_left₀ hq0_2 (Nat.cast_nonneg _) (by omega : A2 ≠ 0)
      simpa only [mul_pow, ← pow_mul] using hp
    rw [pow_add, pow_add]
    calc
      (q₀ : ℝ) ^ A1 * (q₀ : ℝ) ^ A2 < ((2 : ℝ) ^ A1 * (q j₁ : ℝ) ^ (2 * e1 * A1)) *
          ((2 : ℝ) ^ A2 * (q j₂ : ℝ) ^ (2 * e2 * A2)) :=
        mul_lt_mul_of_le_of_lt' h1 h2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ A1 * (2 : ℝ) ^ A2 * ((q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₂ : ℝ) ^ (2 * e2 * A2)) := by ring
  have hP_low : (q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₂ : ℝ) ^ (2 * e2 * A2) * (R' : ℝ) ^ 4491 ≤ P_rest ^ 1790 := by
    have hj1_mem : j₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j₁⟩
    have hj2_mem : j₂ ∈ (Finset.univ.erase i₀).erase j₁ := Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_erase.mpr ⟨hj2_ne, Finset.mem_univ j₂⟩⟩
    dsimp only [R', P_rest]; push_cast
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 4491) hj1_mem]
    rw [← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j₁) (fun j ↦ (q j : ℝ) ^ 4491) hj2_mem]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790) hj1_mem]
    rw [← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j₁) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790) hj2_mem]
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
                ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, (q j : ℝ) ^ 4491) := by ring
      _ ≤ ((q j₁ : ℝ) ^ (2 * e1 + 1)) ^ 1790 *
            (((q j₂ : ℝ) ^ (2 * e2 + 1)) ^ 1790 *
              ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790) :=
          mul_le_mul h1 (mul_le_mul h2 hrest (by positivity) (by positivity)) (by positivity) (by positivity)
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 359 * M ^ 269 := by
    have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
    have h10 : (radical P.index : ℝ) ^ 10 < ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 := by
      have hpos : (0 : ℝ) < (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698 := by
        have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
        have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
        positivity
      have hq_le : (q₀ : ℝ) ^ 2708 ≤ (q₀ : ℝ) ^ (A1 + A2) :=
        pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) hA_sum_ge
      have h2_le : (2 : ℝ) ^ (A1 + A2) ≤ (2 : ℝ) ^ 3590 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hM_le : M ^ 2688 ≤ (M ^ 269) ^ 10 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
      have hmul : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) <
          ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := by
        have hstep1 : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) =
            (q₀ : ℝ) ^ 2708 * (R' : ℝ) ^ 4491 := by
          rw [hrad_r, mul_pow]
          have hq : (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 2698 = (q₀ : ℝ) ^ 2708 := by rw [← pow_add]
          have hR : (R' : ℝ) ^ 10 * (R' : ℝ) ^ 4481 = (R' : ℝ) ^ 4491 := by rw [← pow_add]
          calc
            (q₀ : ℝ) ^ 10 * (R' : ℝ) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698)
                = ((q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 2698) * ((R' : ℝ) ^ 10 * (R' : ℝ) ^ 4481) := by ring
            _ = (q₀ : ℝ) ^ 2708 * (R' : ℝ) ^ 4491 := by rw [hq, hR]
        have hstep2 : (q₀ : ℝ) ^ 2708 * (R' : ℝ) ^ 4491 < (2 : ℝ) ^ (A1 + A2) * P_rest ^ 1790 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
            (lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_prod (by positivity))
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity)))
        have hstep3 : (2 : ℝ) ^ (A1 + A2) * P_rest ^ 1790 <
            (2 : ℝ) ^ (A1 + A2) * (M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) :=
          mul_lt_mul_of_pos_left hcomb (by positivity)
        have hstep4 : (2 : ℝ) ^ (A1 + A2) * (M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) ≤
            ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := by
          rw [mul_pow, ← pow_mul, show (359 : ℕ) * 10 = 3590 by decide]
          have hrew : (2 : ℝ) ^ (A1 + A2) * (M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) =
              ((2 : ℝ) ^ (A1 + A2) * M ^ 2688) * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2_le hM_le (by positivity) (by positivity)) (by positivity)
        exact lt_of_lt_of_le (lt_trans (hstep1 ▸ hstep2) hstep3) hstep4
      exact lt_of_mul_lt_mul_right hmul hpos.le
    exact lt_of_pow_lt_pow_left₀ 10 (by positivity) h10
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

end ProbeT17_3
"""


PROBE_4 = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoTwoComplete
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.LockCOmegaTwoDeep
public import Strategy.Proofs.AssemblyStatusV6

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace ProbeT17_4

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem m_pos_p4 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_p4 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_p4 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_p4 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

/-- **Step 7–8 (`ω(d) = 3`)** : si `∀ r ∈ P.m.primeFactors \ P.index.primeFactors, ∃ c ≥ 1, σ(r^(2 e_r)) = q₁^c`,
alors par Kühnel (`6 ≤ omega n` ⇒ `2 ≤ |V_out|`) + `NagellLjunggren` + `nagell_ljunggren_sigma_abc_bound`
+ `goormaghtigh_complete_abc_bound` + `nielsen_upper_bound`, on obtient `n < B_fin` ! -/
theorem lock_c_omega_three_all_extra_pow_q1_nielsen_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hGoorm : ∀ {r₁ r₂ n₁ n₂ q₁ : ℕ}, r₁.Prime → r₂.Prime → 3 ≤ r₁ → 3 ≤ r₂ →
      Odd n₂ → Odd n₁ → 3 ≤ n₂ → n₂ < n₁ →
      σ 1 (r₁ ^ (n₁ - 1)) = q₁ → σ 1 (r₂ ^ (n₂ - 1)) = q₁ →
      (q₁ : ℝ) < (24 : ℝ) ^ 17 * max (K (1 / 24)) 1 ^ 16) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ : ℕ),
      P.α = 1 → omega P.index = 3 → q₁.Prime → Odd q₁ →
      (∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
        ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c) →
      n < B_fin := by
  set M : ℝ := max (K (1 / 24)) 1
  set Q_max : ℕ := max (Nat.ceil ((24 : ℝ) ^ 17 * M ^ 16)) 11
  set R_max : ℕ := max Q_max (Nat.ceil (K (1 / 24) ^ 9))
  refine ⟨2 ^ (4 ^ (4 + R_max)), fun n hodd hperf P q₁ hα1 hω3 hq₁_p hq₁_odd hpow ↦ ?_⟩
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
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := fun x hx ↦ by
    have hxp := Nat.prime_of_mem_primeFactors hx
    have hd_m2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    exact Nat.mem_primeFactors.mpr ⟨hxp, hxp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hx) hd_m2),
      (m_pos_p4 P).ne'⟩
  have hV_card : V_out.card + 3 = P.m.primeFactors.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hd_sub_m
    have h2 : P.index.primeFactors.card = 3 := hω3
    omega
  have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have hV_ge2 : 2 ≤ V_out.card := by omega
  obtain ⟨r₁, hr₁_V, r₂, hr₂_V, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < V_out.card)
  have hinfo : ∀ r ∈ V_out, r.Prime ∧ 3 ≤ r ∧ 1 ≤ P.m.factorization r := fun r hr ↦ by
    have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr).1
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    have hr_odd : Odd r := odd_of_dvd_odd_p4 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
    exact ⟨hr_p, by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega,
      (hr_p.dvd_iff_one_le_factorization (m_pos_p4 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)⟩
  -- Borner `q₁ ≤ Q_max` via Nagell–Ljunggren (`c ≥ 2`) ou Goormaghtigh (`c₁ = c₂ = 1`)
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
          · rw [h11]; exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exfalso
          have hodd_k : Odd (2 * P.m.factorization r + 1) := ⟨P.m.factorization r, rfl⟩
          exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_p hr5 hodd_k (by omega)
            (by simpa only [Nat.add_sub_cancel] using hσ)
      · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hr_p hr_ge3 hq₁_p hq₁_ge3 her_ge1 hc3 hσ).2
        have hq_le_rq : (q₁ : ℝ) ≤ ((r * q₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left q₁ hr_p.pos
        have hq_lt : (q₁ : ℝ) < K (1 / 24) ^ 9 := lt_of_le_of_lt hq_le_rq hnl
        exact le_trans (Nat.cast_le.mp (le_trans hq_lt.le (Nat.le_ceil _))) (le_max_right _ _)
    by_cases h1 : 2 ≤ c₁
    · exact hcase_ge2 hr₁_V h1 hσ₁
    · by_cases h2 : 2 ≤ c₂
      · exact hcase_ge2 hr₂_V h2 hσ₂
      · have hc1_1 : c₁ = 1 := by omega
        have hc2_1 : c₂ = 1 := by omega
        rw [hc1_1, pow_one] at hσ₁
        rw [hc2_1, pow_one] at hσ₂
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
          exact le_trans (le_trans (Nat.cast_le.mp (le_trans hg.le (Nat.le_ceil _))) (le_max_left _ _))
            (le_max_left _ _)
        · have hg := hGoorm hr₁_p hr₂_p hr₁_ge3 hr₂_ge3
            ⟨P.m.factorization r₂, rfl⟩ ⟨P.m.factorization r₁, rfl⟩ (by omega) (by omega)
            (by simpa only [Nat.add_sub_cancel] using hσ₁) (by simpa only [Nat.add_sub_cancel] using hσ₂)
          exact le_trans (le_trans (Nat.cast_le.mp (le_trans hg.le (Nat.le_ceil _))) (le_max_left _ _))
            (le_max_left _ _)
  -- Maintenant borner CHAQUE `r ∈ V_out` par `R_max` (donc `V_out ⊆ Finset.range (R_max + 1)` ⇒ `|V_out| ≤ R_max`) !
  have hV_sub : V_out ⊆ Finset.range (R_max + 1) := by
    intro r hr
    rw [Finset.mem_range]
    obtain ⟨hr_p, hr_ge3, her_ge1⟩ := hinfo r hr
    obtain ⟨c, hc_ge1, hσ⟩ := hpow r hr
    rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | hc3
    · rw [pow_one] at hσ
      have hr_lt : r < q₁ := by
        have h1 : r < r ^ (2 * P.m.factorization r) := by
          have : r ^ 1 < r ^ (2 * P.m.factorization r) := Nat.pow_lt_pow_right hr_p.one_lt (by omega)
          simpa only [pow_one] using this
        have h2 : r ^ (2 * P.m.factorization r) < σ 1 (r ^ (2 * P.m.factorization r)) := by
          rw [sigma_one_prime_pow hr_p, Finset.sum_range_succ]
          have hs : 0 < ∑ i ∈ Finset.range (2 * P.m.factorization r), r ^ i :=
            Finset.sum_pos (fun i _ ↦ pow_pos hr_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
          omega
        omega
      omega
    · rcases (by omega : r = 3 ∨ 5 ≤ r) with rfl | hr5
      · have h11 : 11 ≤ R_max := le_trans (le_max_right _ _) (le_max_left _ _)
        omega
      · exfalso
        exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_p hr5 ⟨P.m.factorization r, rfl⟩
          (by omega) (by simpa only [Nat.add_sub_cancel] using hσ)
    · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hr_p hr_ge3 hq₁_p hq₁_ge3 her_ge1 hc3 hσ).2
      have hr_le_rq : (r : ℝ) ≤ ((r * q₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right r hq₁_p.pos
      have hr_lt : (r : ℝ) < K (1 / 24) ^ 9 := lt_of_le_of_lt hr_le_rq hnl
      have hr_le : r ≤ R_max := le_trans (Nat.cast_le.mp (le_trans hr_lt.le (Nat.le_ceil _))) (le_max_right _ _)
      omega
  have hV_le : V_out.card ≤ R_max := by
    have h1 := Finset.card_le_card hV_sub
    have h2 : (Finset.range (R_max + 1)).card = R_max + 1 := Finset.card_range _
    have h0_not : 0 ∉ V_out := fun h0 ↦ (hinfo 0 h0).1.ne_zero rfl
    have hsub_erase : V_out ⊆ (Finset.range (R_max + 1)).erase 0 :=
      Finset.subset_erase.mpr ⟨hV_sub, h0_not⟩
    have h3 := Finset.card_le_card hsub_erase
    have h4 : ((Finset.range (R_max + 1)).erase 0).card = R_max := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos _)), h2]; omega
    omega
  have hNiel := nielsen_upper_bound n hodd hperf
  exact lt_of_lt_of_le hNiel (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **Pont `AssemblyStatusV7 → V8`** : vérifie que l'ajout de `LockCEoOneDeep` renforce
`hResC_g1_J` en `K_d < omega P.index` ET `hResC_gt1_J` en `4 ≤ omega P.index` (ZÉRO `Poly_plane` !). -/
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
        (k = 3 → MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B 3) ≠ 0) →
        (k = 3 → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A 3) ≠ 0) →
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
      have hq₀_p : (q i₀).Prime := Nat.prime_of_mem_primeFactors hq₀_d
      have hd_m2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
      have he0_ge1 : 1 ≤ P.m.factorization (q i₀) :=
        (hq₀_p.dvd_iff_one_le_factorization (m_pos_p4 P).ne').mp
          (hq₀_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_d) hd_m2))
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
      by_contra hle; rw [hω_eq] at hle; push_neg at hle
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

end ProbeT17_4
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
    run_probe("SONDE 3 (Bloc 3: Eq_j + T17-C |J|=2 N=896)", PROBE_3)
    run_probe("SONDE 4 (Bloc 4: Step 7–8 ω(d)=3 + Pont AssemblyStatusV8)", PROBE_4)


if __name__ == "__main__":
    main()
