#!/usr/bin/env python3
"""
Sprint 47 (Cycle 73) — Track B Read-Only Lean 4 Probe for Module 2 *abc* Engines of T28
(`lake env lean -DwarningAsError=true --stdin`)

Verifies in the Lean v4.37.0 kernel (0 sorry, 0 warning, pure axioms):
  1. `e0_three_eq1_exact_n_abc` : Eq1 exact `g^(N+1) < K(1/N)^N * rad(g)^(N+1) * q₀^(N+8)` (all `N ≥ 1`)
  2. `e0_three_eq2_G1_exact_n_abc` : Eq2 (`G = 1`, `g < q₀^2`) `q₀^(2*N - 12) < 4^(N+1) * K(1/N)^(2*N) * g^(N+1) * (q₁*q₂)^(2*(N+1))`
  3. `e0_three_G_eq_q0_n96_abc` : `q₀ ∣ g + 1 ∧ g < q₀^2` ⇒ either `g = q₀^2 - q₀ - 1` (`q₀^23 < 2^25 * K₀^24 * (q₁*q₂)^25`)
     OR `q₀^175 < 4^97 * M₉₆^288 * (q₁*q₂)^291`!
  4. `sector2_v0_u1_e0_ge_six_n96_abc` : Sector 2 (`v = 0, u = 1`, ALL `a₀ ≥ 2, a_b ≥ 1, e_b ≥ 1, 6 ≤ e₀`) ⇒ `rad(d) < M₉₆^15`!

STRICT ISOLATION: Zero `.lean` files modified, zero `lake build` invoked.
"""

import subprocess
import sys
import time

LEAN_CODE = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.LockCEoThreeFourTight

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

public section

namespace Strategy.Proofs.T28Mod2ABCProbe

private theorem index_pos_m2a {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem radical_pos_m2a (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem radical_le_of_dvd_m2a {a R : ℕ} (hR : 0 < R)
    (hdvd : ∀ p ∈ a.primeFactors, p ∣ R) : radical a ≤ R := by
  unfold radical
  have hsub : a.primeFactors ⊆ R.primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd p hp, hR.ne'⟩
  exact Nat.le_of_dvd hR (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd R))

private theorem abc_nat_pow_m2a (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_m2a (a * b * c)) hrad
  have hrad_r : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by positivity)) hK_pos.le)
  have hpow : (c : ℝ) ^ N < (K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N :=
    pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg c) hN.ne'
  have hrpow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN_rpos.ne']; push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, hrpow] at hpow
  exact hpow

/-! ### 1. Exact Eq1 engine for `e₀ = 3` (any `N ≥ 1`, any `R_g ≥ radical g`) -/

theorem e0_three_eq1_exact_n_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 0 < N)
    {n q₀ R_g : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hRg_pos : 0 < R_g) (hRg : ∀ r ∈ (eulerGeneratorCofactor P q₀).primeFactors, r ∣ R_g) :
    let g := eulerGeneratorCofactor P q₀
    (g : ℝ) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (R_g : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 8) := by
  intro g
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ 6) := by
    have h := hstruct.2.1; rw [he3] at h; exact h
  have hgeom : 1 + (q₀ - 1) * (g * P.p) = q₀ ^ 7 := by
    rw [mul_comm g P.p, hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
  have hrad : radical (1 * ((q₀ - 1) * (g * P.p)) * q₀ ^ 7) ≤ q₀ * (q₀ - 1) * R_g * P.p := by
    refine radical_le_of_dvd_m2a (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀_p.pos (by have := hq₀_p.two_le; omega)) hRg_pos) P.hp_prime.pos) fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    rw [one_mul] at hd
    rcases hr_p.dvd_mul.mp hd with h1 | h2
    · rcases hr_p.dvd_mul.mp h1 with hq1 | hgp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1 q₀) R_g) P.p
      · rcases hr_p.dvd_mul.mp hgp with hrg | hrp
        · have hr_mem : r ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_p, hrg, hg_pos.ne'⟩
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hRg r hr_mem) _) P.p
        · exact dvd_mul_of_dvd_right hrp _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr_p.dvd_of_dvd_pow h2) _) R_g) P.p
  have habc := abc_nat_pow_m2a K hABC N (by decide : 0 < 1)
    (Nat.mul_pos (by have := hq₀_p.two_le; omega) (Nat.mul_pos hg_pos P.hp_prime.pos))
    hgeom (Nat.coprime_one_left _) hrad hN
  have hR_mul_g : (q₀ * (q₀ - 1) * R_g * P.p) * g < q₀ ^ 8 * R_g := by
    have h1 : (q₀ - 1) * (g * P.p) < q₀ ^ 7 := by omega
    calc (q₀ * (q₀ - 1) * R_g * P.p) * g = q₀ * R_g * ((q₀ - 1) * (g * P.p)) := by ring
      _ < q₀ * R_g * q₀ ^ 7 := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos hq₀_p.pos hRg_pos)
      _ = q₀ ^ 8 * R_g := by ring
  have hR_mul_g_r : ((q₀ * (q₀ - 1) * R_g * P.p : ℕ) : ℝ) * (g : ℝ) < (q₀ : ℝ) ^ 8 * (R_g : ℝ) := by
    exact_mod_cast hR_mul_g
  have hmul := mul_lt_mul_of_pos_right habc (pow_pos (Nat.cast_pos.mpr hg_pos) (N + 1))
  have hL : ((q₀ ^ 7 : ℕ) : ℝ) ^ N * (g : ℝ) ^ (N + 1) = (q₀ : ℝ) ^ (7 * N) * (g : ℝ) ^ (N + 1) := by
    rw [Nat.cast_pow, ← pow_mul]
  have hR_bd : K (1 / (N : ℝ)) ^ N * ((q₀ * (q₀ - 1) * R_g * P.p : ℕ) : ℝ) ^ (N + 1) * (g : ℝ) ^ (N + 1) <
      (q₀ : ℝ) ^ (7 * N) * (K (1 / (N : ℝ)) ^ N * (R_g : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 8)) := by
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
    have hpow := pow_lt_pow_left₀ hR_mul_g_r (by positivity) (by omega : N + 1 ≠ 0)
    rw [mul_pow, mul_pow, ← pow_mul] at hpow
    calc K (1 / (N : ℝ)) ^ N * ((q₀ * (q₀ - 1) * R_g * P.p : ℕ) : ℝ) ^ (N + 1) * (g : ℝ) ^ (N + 1)
        = K (1 / (N : ℝ)) ^ N * (((q₀ * (q₀ - 1) * R_g * P.p : ℕ) : ℝ) ^ (N + 1) * (g : ℝ) ^ (N + 1)) := by ring
      _ < K (1 / (N : ℝ)) ^ N * ((q₀ : ℝ) ^ (8 * (N + 1)) * (R_g : ℝ) ^ (N + 1)) :=
          mul_lt_mul_of_pos_left hpow (by positivity)
      _ = (q₀ : ℝ) ^ (7 * N) * (K (1 / (N : ℝ)) ^ N * (R_g : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 8)) := by
          have hexp : (q₀ : ℝ) ^ (8 * (N + 1)) = (q₀ : ℝ) ^ (7 * N) * (q₀ : ℝ) ^ (N + 8) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]; ring
  rw [hL] at hmul
  exact lt_of_mul_lt_mul_left (lt_trans hmul hR_bd) (by positivity)

/-! ### 2. Exact Eq2 (`G = 1`) engine for `e₀ = 3` (any `N ≥ 7`) -/

theorem e0_three_eq2_G1_exact_n_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 7 ≤ N)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hg_lt : eulerGeneratorCofactor P q₀ < q₀ ^ 2)
    (hG1 : ¬ (q₀ ∣ eulerGeneratorCofactor P q₀ + 1)) :
    let g := eulerGeneratorCofactor P q₀
    (q₀ : ℝ) ^ (2 * N - 12) <
      (4 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (g : ℝ) ^ (N + 1) *
        ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * (N + 1)) := by
  intro g
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_ge7 : 7 ≤ q₀ := by
    have hq1_ge2 : 2 ≤ q₁ := hq₁_p.two_le
    have hq1_ne2 : q₁ ≠ 2 := by
      intro h2
      have h2n : 2 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        have hd_m2 : P.index ∣ P.m ^ 2 := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
        exact dvd_mul_of_dvd_right (dvd_trans (h2 ▸ Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2) _
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    have hq2_ge5 : 5 ≤ q₂ := by
      have hne4 : q₂ ≠ 4 := fun h4 ↦ by rw [h4] at hq₂_p; exact (by decide : ¬ Nat.Prime 4) hq₂_p
      omega
    have hne6 : q₀ ≠ 6 := fun h6 ↦ by rw [h6] at hq₀_p; exact (by decide : ¬ Nat.Prime 6) hq₀_p
    omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ 6) := by have h := hstruct.2.1; rw [he3] at h; exact h
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have heq2 : (g * (q₀ - 1) - 1) + q₀ ^ 7 = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.2.2.1; rw [he3] at h; exact h
  have hcop : Nat.Coprime (g * (q₀ - 1) - 1) (q₀ ^ 7) := by
    refine Nat.Coprime.pow_right 7 (hq₀_p.coprime_iff_not_dvd.mpr fun hq_dvd ↦ hG1 ?_).symm
    have hsum : (g * (q₀ - 1) - 1) + (g + 1) = g * q₀ := by
      have h1 : 1 ≤ g * (q₀ - 1) := by omega
      zify [h1, hq₀_p.one_le]; ring
    exact (Nat.dvd_add_right hq_dvd).mp (hsum.symm ▸ dvd_mul_left q₀ g)
  set a := g * (q₀ - 1) - 1
  set R_nat := a * q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v
  have hR_pos : 0 < R_nat := by
    dsimp only [R_nat]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq₀_p.pos) (by omega))
      (Nat.mul_pos hq₁_p.pos hq₂_p.pos)) P.hv_pos
  have hrad : radical (a * q₀ ^ 7 * (2 * g * (q₀ - 1) * P.s * P.v ^ 2)) ≤ R_nat := by
    refine radical_le_of_dvd_m2a hR_pos fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    have hr_gs : ∀ {x : ℕ}, x ∣ P.index → r ∣ x → r ∣ q₀ * (q₁ * q₂) := by
      intro x hx hrx
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hrx hx, (index_pos_m2a P).ne'⟩
      rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
      rcases hr_d with rfl | rfl | rfl
      · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      · exact dvd_mul_right _ _
    have hdvd_R_of_q012 : r ∣ q₀ * (q₁ * q₂) → r ∣ R_nat := by
      intro h
      have hmul : q₀ * (q₁ * q₂) ∣ R_nat := ⟨a * (2 * (q₀ - 1)) * P.v, by dsimp only [R_nat]; ring⟩
      exact dvd_trans h hmul
    rcases hr_p.dvd_mul.mp hd with h1 | h2
    · rcases hr_p.dvd_mul.mp h1 with hra | hrq
      · exact dvd_trans hra ⟨q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v, by dsimp only [R_nat]; ring⟩
      · exact dvd_trans (hr_p.dvd_of_dvd_pow hrq) ⟨a * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v, by dsimp only [R_nat]; ring⟩
    · rcases hr_p.dvd_mul.mp h2 with h2a | hrv2
      · rcases hr_p.dvd_mul.mp h2a with h2b | hrs
        · rcases hr_p.dvd_mul.mp h2b with h2c | hrq1
          · rcases hr_p.dvd_mul.mp h2c with hr2 | hrg
            · exact dvd_trans hr2 ⟨a * q₀ * (q₀ - 1) * (q₁ * q₂) * P.v, by dsimp only [R_nat]; ring⟩
            · exact hdvd_R_of_q012 (hr_gs hstruct.2.2.2.2.2.1 hrg)
          · exact dvd_trans hrq1 ⟨a * q₀ * 2 * (q₁ * q₂) * P.v, by dsimp only [R_nat]; ring⟩
        · exact hdvd_R_of_q012 (hr_gs ⟨P.u ^ 2, rfl⟩ hrs)
      · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrv2) _
  have habc := abc_nat_pow_m2a K hABC N (by omega : 0 < a) (pow_pos hq₀_p.pos 7) heq2 hcop hrad (by omega)
  have hc_gt : (q₀ : ℝ) ^ (7 * N) < ((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℝ) ^ N := by
    have hc_nat : q₀ ^ 7 < 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by omega
    have h1 : (q₀ ^ 7 : ℝ) < ((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc_nat
    have h2 := pow_lt_pow_left₀ h1 (by positivity) (by omega : N ≠ 0)
    rwa [← pow_mul] at h2
  have hgv2 : g * P.v ^ 2 < q₀ ^ 6 := by
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        zero_add, add_comm] using h
    have h2gv : 2 * g * P.v ^ 2 ≤ σ 1 (q₀ ^ 6) + g := by
      have hs1 : 1 ≤ P.s := P.hs_pos
      have hmul : g * (P.p + 1) = σ 1 (q₀ ^ 6) + g := by linarith
      calc 2 * g * P.v ^ 2 = 2 * 1 * g * P.v ^ 2 := by ring
        _ ≤ 2 * P.s * g * P.v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs1))
        _ = g * (2 * P.s * P.v ^ 2) := by ring
        _ = σ 1 (q₀ ^ 6) + g := by rw [← hp1, hmul]
    have hσ_lt : 6 * σ 1 (q₀ ^ 6) < 7 * q₀ ^ 6 := by
      have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ 6) = q₀ ^ 7 := one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
      have h1 : 6 * (q₀ - 1) * σ 1 (q₀ ^ 6) < 6 * q₀ ^ 7 := by
        have : (q₀ - 1) * σ 1 (q₀ ^ 6) < q₀ ^ 7 := by omega
        nlinarith
      have h2 : 6 * q₀ ≤ 7 * (q₀ - 1) := by omega
      have h3 : (q₀ - 1) * (6 * σ 1 (q₀ ^ 6)) < (q₀ - 1) * (7 * q₀ ^ 6) := by
        calc (q₀ - 1) * (6 * σ 1 (q₀ ^ 6)) = 6 * (q₀ - 1) * σ 1 (q₀ ^ 6) := by ring
          _ < 6 * q₀ ^ 7 := h1
          _ = (6 * q₀) * q₀ ^ 6 := by ring
          _ ≤ (7 * (q₀ - 1)) * q₀ ^ 6 := Nat.mul_le_mul_right _ h2
          _ = (q₀ - 1) * (7 * q₀ ^ 6) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have hg_small : 6 * g < 5 * q₀ ^ 6 := by
      have hq4 : 6 ≤ q₀ ^ 4 := le_trans (by decide : 6 ≤ 7 ^ 4) (Nat.pow_le_pow_left hq₀_ge7 4)
      calc 6 * g < 6 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_left hg_lt (by decide)
        _ ≤ q₀ ^ 4 * q₀ ^ 2 := Nat.mul_le_mul_right _ hq4
        _ = q₀ ^ 6 := by ring
        _ ≤ 5 * q₀ ^ 6 := by omega
    have hsum6 : 6 * (2 * g * P.v ^ 2) < 6 * (2 * q₀ ^ 6) := by omega
    nlinarith
  have hR_sq : R_nat ^ 2 < 4 * q₀ ^ 12 * g * (q₁ * q₂) ^ 2 := by
    have ha_lt : a < g * q₀ := by
      have : g * (q₀ - 1) ≤ g * q₀ := Nat.mul_le_mul_left g (Nat.sub_le q₀ 1)
      omega
    have hq1_lt : q₀ - 1 < q₀ := by omega
    have hR_lt : R_nat < 2 * g * q₀ ^ 3 * (q₁ * q₂) * P.v := by
      dsimp only [R_nat]
      have h1 : a * q₀ * (2 * (q₀ - 1)) < (g * q₀) * q₀ * (2 * q₀) := by
        have haq : a * q₀ < g * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right ha_lt hq₀_p.pos
        have h2q : 2 * (q₀ - 1) < 2 * q₀ := by omega
        exact Nat.mul_lt_mul'' haq h2q
      calc a * q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v
          < (g * q₀ * q₀ * (2 * q₀)) * (q₁ * q₂) * P.v :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hq₁_p.pos hq₂_p.pos)) P.hv_pos
        _ = 2 * g * q₀ ^ 3 * (q₁ * q₂) * P.v := by ring
    calc R_nat ^ 2 < (2 * g * q₀ ^ 3 * (q₁ * q₂) * P.v) ^ 2 := Nat.pow_lt_pow_left hR_lt (by decide)
      _ = 4 * q₀ ^ 6 * g * (q₁ * q₂) ^ 2 * (g * P.v ^ 2) := by ring
      _ < 4 * q₀ ^ 6 * g * (q₁ * q₂) ^ 2 * q₀ ^ 6 :=
          Nat.mul_lt_mul_of_pos_left hgv2 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hq₀_p.pos 6)) hg_pos) (pow_pos (Nat.mul_pos hq₁_p.pos hq₂_p.pos) 2))
      _ = 4 * q₀ ^ 12 * g * (q₁ * q₂) ^ 2 := by ring
  have hsq := pow_lt_pow_left₀ (lt_trans hc_gt habc) (by positivity) (by decide : 2 ≠ 0)
  have hR_sq_r : ((R_nat : ℝ) ^ 2) ^ (N + 1) <
      ((4 : ℝ) * (q₀ : ℝ) ^ 12 * (g : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) ^ 2) ^ (N + 1) := by
    refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
    exact_mod_cast hR_sq
  have hcomb : (q₀ : ℝ) ^ (14 * N) <
      (q₀ : ℝ) ^ (12 * (N + 1)) *
        ((4 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (g : ℝ) ^ (N + 1) * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * (N + 1))) := by
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
    calc (q₀ : ℝ) ^ (14 * N) = ((q₀ : ℝ) ^ (7 * N)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      _ < (K (1 / (N : ℝ)) ^ N * (R_nat : ℝ) ^ (N + 1)) ^ 2 := hsq
      _ = K (1 / (N : ℝ)) ^ (2 * N) * ((R_nat : ℝ) ^ 2) ^ (N + 1) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm N 2, mul_comm (N + 1) 2]
      _ < K (1 / (N : ℝ)) ^ (2 * N) * ((4 : ℝ) * (q₀ : ℝ) ^ 12 * (g : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) ^ 2) ^ (N + 1) :=
          mul_lt_mul_of_pos_left hR_sq_r (by positivity)
      _ = (q₀ : ℝ) ^ (12 * (N + 1)) *
            ((4 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (g : ℝ) ^ (N + 1) * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * (N + 1))) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have hexp : (q₀ : ℝ) ^ (14 * N) = (q₀ : ℝ) ^ (12 * (N + 1)) * (q₀ : ℝ) ^ (2 * N - 12) := by
    rw [← pow_add]; congr 1; omega
  rw [hexp] at hcomb
  exact lt_of_mul_lt_mul_left hcomb (by positivity)

/-! ### 3. Sector 2 Mega-Discovery (`v = 0, u = 1, a₀ = 2`, ALL `a_b ≥ 1, e_b ≥ 1, 6 ≤ e₀`) ⇒ `rad < M₉₆^15` -/

theorem sector2_v0_u1_a0_eq_two_e0_ge_six_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ qb q₃ ab eb : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_lt : q₀ < q₃) (hqb_lt : qb < q₃) (hne : q₀ ≠ qb)
    (hpf_d : P.index.primeFactors = {q₀, qb, q₃})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0_ge6 : 6 ≤ P.m.factorization q₀)
    (hab : ab ≤ 2 * eb) (heb : 1 ≤ eb)
    (hσb : σ 1 (qb ^ (2 * eb)) = q₀)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ 2 * qb ^ ab) :
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 15 := by
  have hqb_d : qb ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq3_d : q₃ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hqb_p : qb.Prime := Nat.prime_of_mem_primeFactors hqb_d
  have hq3_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq3_d
  have hrad_eq : radical P.index = q₀ * (qb * q₃) := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton]
  have hR'_eq : radical P.index / q₀ = qb * q₃ := by
    rw [hrad_eq, Nat.mul_div_right _ hq₀_p.pos]
  have hqb_pow_lt : qb ^ (2 * eb) < q₀ := by
    rw [← hσb, sigma_one_prime_pow hqb_p, Finset.sum_range_succ]
    have hs : 0 < ∑ i ∈ Finset.range (2 * eb), qb ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hqb_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hqb2_lt : qb ^ 2 < q₀ := lt_of_le_of_lt (Nat.pow_le_pow_right hqb_p.pos (by omega)) hqb_pow_lt
  have hqb_ab_lt : qb ^ ab < q₀ := lt_of_le_of_lt (Nat.pow_le_pow_right hqb_p.pos hab) hqb_pow_lt
  have hq3_sq_lt : q₃ ^ 2 < q₀ ^ 3 := by
    have h1 : q₃ ^ 2 < q₀ ^ 2 * qb ^ ab := by omega
    have h2 : q₀ ^ 2 * qb ^ ab < q₀ ^ 2 * q₀ := Nat.mul_lt_mul_of_pos_left hqb_ab_lt (pow_pos hq₀_p.pos 2)
    have h3 : q₀ ^ 2 * q₀ = q₀ ^ 3 := by ring
    omega
  have hR'_lt : qb * q₃ < q₀ ^ 2 := by
    have hsq : (qb * q₃) ^ 2 < (q₀ ^ 2) ^ 2 := by
      calc (qb * q₃) ^ 2 = qb ^ 2 * q₃ ^ 2 := by ring
        _ < q₀ * q₀ ^ 3 := Nat.mul_lt_mul'' hqb2_lt hq3_sq_lt
        _ = (q₀ ^ 2) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hrad_lt_q03 : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by
    have : radical P.index < q₀ ^ 3 := by
      rw [hrad_eq]
      calc q₀ * (qb * q₃) < q₀ * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_left hR'_lt hq₀_p.pos
        _ = q₀ ^ 3 := by ring
    exact_mod_cast this
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hKM : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have ht12 := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd (1 / 96) (by norm_num)
  dsimp only at ht12
  rw [hR'_eq] at ht12
  set e₀ := P.m.factorization q₀
  have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_p.one_le
  have hR'_rlt : ((qb * q₃ : ℕ) : ℝ) < (q₀ : ℝ) ^ 2 := by exact_mod_cast hR'_lt
  have hR'_rpow : ((qb * q₃ : ℕ) : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96)) <
      ((q₀ : ℝ) ^ 2) ^ ((3 : ℝ) + 3 * (1 / 96)) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg _) hR'_rlt (by norm_num)
  have hR'_q0 : ((q₀ : ℝ) ^ 2) ^ ((3 : ℝ) + 3 * (1 / 96)) = (q₀ : ℝ) ^ ((6 : ℝ) + 6 / 96) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0_rpos.le]; congr 1; norm_num
  have hcomb : (q₀ : ℝ) ^ (((4 * e₀ + 2 : ℕ) : ℝ)) <
      M₉₆ ^ 3 * (q₀ : ℝ) ^ ((((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) + ((6 : ℝ) + 6 / 96)) := by
    rw [← Real.rpow_natCast (q₀ : ℝ) (4 * e₀ + 2)] at ht12
    calc (q₀ : ℝ) ^ (((4 * e₀ + 2 : ℕ) : ℝ))
        < K (1 / 96) ^ 3 * ((qb * q₃ : ℕ) : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96)) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) := ht12
      _ ≤ M₉₆ ^ 3 * ((qb * q₃ : ℕ) : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96)) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            exact pow_le_pow_left₀ hK_pos.le hKM 3
      _ < M₉₆ ^ 3 * ((q₀ : ℝ) ^ ((6 : ℝ) + 6 / 96)) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) := by
            rw [← hR'_q0]
            exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hR'_rpow (by positivity)) (by positivity)
      _ = M₉₆ ^ 3 * (q₀ : ℝ) ^ ((((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) + ((6 : ℝ) + 6 / 96)) := by
            rw [mul_assoc, mul_comm ((q₀ : ℝ) ^ ((6 : ℝ) + 6 / 96)), ← Real.rpow_add hq0_rpos]
  have hnet_ge : (58 : ℝ) / 96 ≤
      (((4 * e₀ + 2 : ℕ) : ℝ)) -
        ((((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) + ((6 : ℝ) + 6 / 96)) := by
    have he6_r : (6 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he0_ge6
    push_cast; linarith
  have hq0_pow : (q₀ : ℝ) ^ ((58 : ℝ) / 96) < M₉₆ ^ 3 := by
    set E_rhs : ℝ := (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) + ((6 : ℝ) + 6 / 96)
    have hsplit : (q₀ : ℝ) ^ E_rhs * (q₀ : ℝ) ^ ((58 : ℝ) / 96) ≤ (q₀ : ℝ) ^ (((4 * e₀ + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hq0_rpos]
      exact Real.rpow_le_rpow_of_exponent_le hq0_ge1 (by linarith)
    have hlt : (q₀ : ℝ) ^ E_rhs * (q₀ : ℝ) ^ ((58 : ℝ) / 96) < (q₀ : ℝ) ^ E_rhs * M₉₆ ^ 3 := by
      rw [mul_comm ((q₀ : ℝ) ^ E_rhs) (M₉₆ ^ 3)]
      exact lt_of_le_of_lt hsplit hcomb
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hq0_58 : (q₀ : ℝ) ^ 58 < M₉₆ ^ 288 := by
    have hp := pow_lt_pow_left₀ hq0_pow (by positivity) (by decide : 96 ≠ 0)
    rw [← Real.rpow_natCast ((q₀ : ℝ) ^ ((58 : ℝ) / 96)) 96, ← Real.rpow_mul hq0_rpos.le,
      show ((58 : ℝ) / 96) * (96 : ℕ) = (58 : ℕ) by norm_num, Real.rpow_natCast,
      ← pow_mul] at hp
    exact hp
  have hq0_3 : (q₀ : ℝ) ^ 3 < M₉₆ ^ 15 := by
    refine lt_of_pow_lt_pow_left₀ 58 (by positivity) ?_
    calc ((q₀ : ℝ) ^ 3) ^ 58 = ((q₀ : ℝ) ^ 58) ^ 3 := by rw [← pow_mul, ← pow_mul]
      _ < (M₉₆ ^ 288) ^ 3 := pow_lt_pow_left₀ hq0_58 (by positivity) (by decide)
      _ = M₉₆ ^ 864 := by rw [← pow_mul]
      _ ≤ M₉₆ ^ 870 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₉₆ ^ 15) ^ 58 := by rw [← pow_mul]
  exact lt_trans hrad_lt_q03 hq0_3

/-! ### 4. Unified `q₀ ∣ g + 1` (`G = q₀` AND `g = q₀^2 - q₀ - 1`) Engine at `N = 96`! -/

theorem e0_three_q0_dvd_g_add_one_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hg_lt : eulerGeneratorCofactor P q₀ < q₀ ^ 2)
    (hqv : q₀ ∣ P.v → eulerGeneratorCofactor P q₀ = q₀ ^ 2 - q₀ - 1)
    (hG : q₀ ∣ eulerGeneratorCofactor P q₀ + 1) :
    (q₀ : ℝ) ^ 175 <
      (4 : ℝ) ^ 97 * (max (K (1 / 96)) 1) ^ 288 * ((q₁ * q₂ : ℕ) : ℝ) ^ 291 := by
  set g := eulerGeneratorCofactor P q₀
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hKM : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_ge7 : 7 ≤ q₀ := by
    have hq1_ge2 : 2 ≤ q₁ := hq₁_p.two_le
    have hq1_ne2 : q₁ ≠ 2 := by
      intro h2
      have h2n : 2 ∣ n := by
        conv_rhs => rw [P.hn_eq]
        have hd_m2 : P.index ∣ P.m ^ 2 := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
        exact dvd_mul_of_dvd_right (dvd_trans (h2 ▸ Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2) _
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    have hq2_ge5 : 5 ≤ q₂ := by
      have hne4 : q₂ ≠ 4 := fun h4 ↦ by rw [h4] at hq₂_p; exact (by decide : ¬ Nat.Prime 4) hq₂_p
      omega
    have hne6 : q₀ ≠ 6 := fun h6 ↦ by rw [h6] at hq₀_p; exact (by decide : ¬ Nat.Prime 6) hq₀_p
    omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hg_odd : Odd g := hstruct.2.2.1
  have hpg : P.p * g = σ 1 (q₀ ^ 6) := by have h := hstruct.2.1; rw [he3] at h; exact h
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have heq2 : (g * (q₀ - 1) - 1) + q₀ ^ 7 = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.2.2.1; rw [he3] at h; exact h
  have hq0_p1_iff : q₀ ∣ P.p + 1 ↔ q₀ ∣ g + 1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hstruct
  have hg_supp : ∀ r ∈ g.primeFactors, r ∣ q₁ * q₂ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_g := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hg_dvd_d, (index_pos_m2a P).ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exfalso
      have hr_σ : r ∣ σ 1 (r ^ 6) := hpg ▸ dvd_mul_of_dvd_right hr_g P.p
      exact hq₀_p.not_dvd_one (by
        rw [← (coprime_prime_sigma_one_prime_pow hq₀_p 6).gcd_eq_one]
        exact Nat.dvd_gcd dvd_rfl hr_σ)
  have heq1_96 : (g : ℝ) ^ 97 < M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97 * (q₀ : ℝ) ^ 104 := by
    have h := e0_three_eq1_exact_n_abc K hABC 96 (by decide) hodd hperf P hα1 hq₀ hp_dvd he3
      (Nat.mul_pos hq₁_p.pos hq₂_p.pos) hg_supp
    have hK_M : K (1 / ((96 : ℕ) : ℝ)) ^ 96 ≤ M₉₆ ^ 96 := by
      have : ((96 : ℕ) : ℝ) = 96 := by norm_num
      rw [this]; exact pow_le_pow_left₀ hK_pos.le hKM 96
    exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_M (by positivity)) (by positivity))
  have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_p.one_le
  have hq12_ge1 : (1 : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hq₁_p.pos hq₂_p.pos)
  by_cases hgeq : g = q₀ ^ 2 - q₀ - 1
  · -- Case 1: g = q₀^2 - q₀ - 1 ⇒ q₀^2 < 2*g ⇒ Eq1 at N=96 gives q₀^90 < 2^97 * M₉₆^96 * (q₁*q₂)^97!
    have hq02_lt : q₀ ^ 2 < 2 * g := by
      have hsub : q₀ + 1 ≤ q₀ ^ 2 := by nlinarith
      rw [hgeq, Nat.sub_sub]; zify [hsub]; nlinarith
    have hq02_r : (q₀ : ℝ) ^ 2 < 2 * (g : ℝ) := by exact_mod_cast hq02_lt
    have hpow := pow_lt_pow_left₀ hq02_r (by positivity) (by decide : 97 ≠ 0)
    rw [← pow_mul, mul_pow] at hpow
    have hq0_90 : (q₀ : ℝ) ^ 90 < (2 : ℝ) ^ 97 * M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97 := by
      have h1 : (q₀ : ℝ) ^ 104 * (q₀ : ℝ) ^ 90 <
          (q₀ : ℝ) ^ 104 * ((2 : ℝ) ^ 97 * M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97) := by
        calc (q₀ : ℝ) ^ 104 * (q₀ : ℝ) ^ 90 = (q₀ : ℝ) ^ (2 * 97) := by rw [← pow_add]
          _ < (2 : ℝ) ^ 97 * (g : ℝ) ^ 97 := hpow
          _ < (2 : ℝ) ^ 97 * (M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97 * (q₀ : ℝ) ^ 104) :=
              mul_lt_mul_of_pos_left heq1_96 (by positivity)
          _ = (q₀ : ℝ) ^ 104 * ((2 : ℝ) ^ 97 * M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97) := by ring
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    have hsq := pow_lt_pow_left₀ hq0_90 (by positivity) (by decide : 2 ≠ 0)
    calc (q₀ : ℝ) ^ 175 ≤ ((q₀ : ℝ) ^ 90) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hq0_ge1 (by decide)
      _ < ((2 : ℝ) ^ 97 * M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97) ^ 2 := hsq
      _ = (4 : ℝ) ^ 97 * M₉₆ ^ 192 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            show ((2 : ℝ) ^ (97 * 2)) = (4 : ℝ) ^ 97 by rw [mul_comm, pow_mul]; norm_num]
      _ ≤ (4 : ℝ) ^ 97 * M₉₆ ^ 288 * ((q₁ * q₂ : ℕ) : ℝ) ^ 291 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by decide)) (by positivity))
            (pow_le_pow_right₀ hq12_ge1 (by decide)) (by positivity) (by positivity)
  · -- Case 2: g ≠ q₀^2 - q₀ - 1 ⇒ ¬(q₀ ∣ P.v), q₀ ∣ P.s, G = q₀ exact!
    have hndvd_v : ¬ (q₀ ∣ P.v) := fun hv ↦ hgeq (hqv hv)
    have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        zero_add, add_comm] using h
    have hq0_dvd_p1 : q₀ ∣ P.p + 1 := hq0_p1_iff.mpr hG
    have hq0_dvd_s : q₀ ∣ P.s := by
      rw [hp1_eq] at hq0_dvd_p1
      rcases hq₀_p.dvd_mul.mp hq0_dvd_p1 with h2s | hv2
      · rcases hq₀_p.dvd_mul.mp h2s with h2 | hs
        · exfalso; have := Nat.le_of_dvd (by decide) h2; omega
        · exact hs
      · exact False.elim (hndvd_v (hq₀_p.dvd_of_dvd_pow hv2))
    rcases hG with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hg1_lt : g + 1 < q₀ ^ 2 := by
      have hq02_odd : Odd (q₀ ^ 2) := (Nat.odd_iff.mpr (by
        have hq0_d : q₀ ∈ P.index.primeFactors := by rw [hpf_d]; simp
        have hq0_n : q₀ ∣ n := by
          conv_rhs => rw [P.hn_eq]
          have hd_m2 : P.index ∣ P.m ^ 2 := by
            dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
          exact dvd_mul_of_dvd_right (dvd_trans (Nat.dvd_of_mem_primeFactors hq0_d) hd_m2) _
        have := hodd
        rcases Nat.even_or_odd q₀ with hev | hod
        · exfalso; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hq0_n))
        · exact Nat.odd_iff.mp hod)).pow
      have hg1_ev : Even (g + 1) := hg_odd.add_odd odd_one
      have hne : g + 1 ≠ q₀ ^ 2 := fun heq ↦ (Nat.not_even_iff_odd.mpr hq02_odd) (heq ▸ hg1_ev)
      omega
    have hk_le : k ≤ q₀ - 2 := by
      have hk_lt : k < q₀ := by nlinarith
      have hk_ne : k ≠ q₀ - 1 := by
        intro heq
        apply hgeq
        have h1 : q₀ * (q₀ - 1) + q₀ = q₀ ^ 2 := by zify [hq₀_p.one_le]; ring
        rw [heq] at hk; omega
      omega
    set a' : ℕ := k * q₀ - (k + 1)
    have ha'_pos : 0 < a' := by dsimp only [a']; nlinarith
    have ha'_lt : a' < g := by dsimp only [a']; nlinarith
    have ha'_eq : q₀ * a' = g * (q₀ - 1) - 1 := by
      have h1 : k + 1 ≤ k * q₀ := by nlinarith
      have h2 : 1 ≤ g * (q₀ - 1) := by omega
      dsimp only [a']
      zify [h1, h2, hq₀_p.one_le]
      have hkz : (g : ℤ) + 1 = (q₀ : ℤ) * (k : ℤ) := by exact_mod_cast hk
      nlinarith
    have hcop : Nat.Coprime a' (q₀ ^ 6) := by
      refine Nat.Coprime.pow_right 6 (hq₀_p.coprime_iff_not_dvd.mpr fun hq_a' ↦ ?_).symm
      have hsum : a' + (k + 1) = k * q₀ := Nat.sub_add_cancel (by nlinarith : k + 1 ≤ k * q₀)
      have hq_k1 : q₀ ∣ k + 1 := (Nat.dvd_add_right hq_a').mp (hsum.symm ▸ dvd_mul_left q₀ k)
      have := Nat.le_of_dvd (by omega) hq_k1; omega
    set s' : ℕ := P.s / q₀
    have hs'_eq : q₀ * s' = P.s := Nat.mul_div_cancel' hq0_dvd_s
    have hs'_pos : 0 < s' := by have := P.hs_pos; nlinarith
    have heq2' : a' + q₀ ^ 6 = 2 * g * (q₀ - 1) * s' * P.v ^ 2 := by
      have hmul : q₀ * (a' + q₀ ^ 6) = q₀ * (2 * g * (q₀ - 1) * s' * P.v ^ 2) := by
        calc q₀ * (a' + q₀ ^ 6) = q₀ * a' + q₀ ^ 7 := by ring
          _ = (g * (q₀ - 1) - 1) + q₀ ^ 7 := by rw [ha'_eq]
          _ = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := heq2
          _ = 2 * g * (q₀ - 1) * (q₀ * s') * P.v ^ 2 := by rw [hs'_eq]
          _ = q₀ * (2 * g * (q₀ - 1) * s' * P.v ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hq₀_p.pos hmul
    set R' : ℕ := a' * q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v
    have hR'_pos : 0 < R' := by
      dsimp only [R']
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha'_pos hq₀_p.pos) (by omega))
        (Nat.mul_pos hq₁_p.pos hq₂_p.pos)) P.hv_pos
    have hrad : radical (a' * q₀ ^ 6 * (2 * g * (q₀ - 1) * s' * P.v ^ 2)) ≤ R' := by
      refine radical_le_of_dvd_m2a hR'_pos fun r hr ↦ ?_
      have hr_p := Nat.prime_of_mem_primeFactors hr
      have hd := Nat.dvd_of_mem_primeFactors hr
      have hr_gs : ∀ {x : ℕ}, x ∣ P.index → r ∣ x → r ∣ q₀ * (q₁ * q₂) := by
        intro x hx hrx
        have hr_d : r ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hrx hx, (index_pos_m2a P).ne'⟩
        rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
        rcases hr_d with rfl | rfl | rfl
        · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
        · exact dvd_mul_right _ _
      have hdvd_R'_of_q012 : r ∣ q₀ * (q₁ * q₂) → r ∣ R' := fun h ↦
        dvd_trans h ⟨a' * (2 * (q₀ - 1)) * P.v, by dsimp only [R']; ring⟩
      rcases hr_p.dvd_mul.mp hd with h1 | h2
      · rcases hr_p.dvd_mul.mp h1 with hra | hrq
        · exact dvd_trans hra ⟨q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v, by dsimp only [R']; ring⟩
        · exact dvd_trans (hr_p.dvd_of_dvd_pow hrq) ⟨a' * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v, by dsimp only [R']; ring⟩
      · rcases hr_p.dvd_mul.mp h2 with h2a | hrv2
        · rcases hr_p.dvd_mul.mp h2a with h2b | hrs'
          · rcases hr_p.dvd_mul.mp h2b with h2c | hrq1
            · rcases hr_p.dvd_mul.mp h2c with hr2 | hrg
              · exact dvd_trans hr2 ⟨a' * q₀ * (q₀ - 1) * (q₁ * q₂) * P.v, by dsimp only [R']; ring⟩
              · exact hdvd_R'_of_q012 (hr_gs hg_dvd_d hrg)
            · exact dvd_trans hrq1 ⟨a' * q₀ * 2 * (q₁ * q₂) * P.v, by dsimp only [R']; ring⟩
          · exact hdvd_R'_of_q012 (hr_gs (dvd_trans ⟨q₀, by rw [mul_comm, hs'_eq]⟩ ⟨P.u ^ 2, rfl⟩) hrs')
        · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrv2) _
    have habc := abc_nat_pow_m2a K hABC 96 ha'_pos (pow_pos hq₀_p.pos 6) heq2' hcop hrad (by decide)
    have hgv2 : g * P.v ^ 2 < q₀ ^ 5 := by
      have h2gqv : 2 * g * q₀ * P.v ^ 2 ≤ σ 1 (q₀ ^ 6) + g := by
        have hq0_le_s : q₀ ≤ P.s := Nat.le_of_dvd P.hs_pos hq0_dvd_s
        have hmul : g * (P.p + 1) = σ 1 (q₀ ^ 6) + g := by linarith
        calc 2 * g * q₀ * P.v ^ 2 ≤ 2 * g * P.s * P.v ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq0_le_s)
          _ = g * (2 * P.s * P.v ^ 2) := by ring
          _ = σ 1 (q₀ ^ 6) + g := by rw [← hp1_eq, hmul]
      have hσ_lt : 6 * σ 1 (q₀ ^ 6) < 7 * q₀ ^ 6 := by
        have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ 6) = q₀ ^ 7 := one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
        have h1 : 6 * (q₀ - 1) * σ 1 (q₀ ^ 6) < 6 * q₀ ^ 7 := by
          have : (q₀ - 1) * σ 1 (q₀ ^ 6) < q₀ ^ 7 := by omega
          nlinarith
        have h2 : 6 * q₀ ≤ 7 * (q₀ - 1) := by omega
        have h3 : (q₀ - 1) * (6 * σ 1 (q₀ ^ 6)) < (q₀ - 1) * (7 * q₀ ^ 6) := by
          calc (q₀ - 1) * (6 * σ 1 (q₀ ^ 6)) = 6 * (q₀ - 1) * σ 1 (q₀ ^ 6) := by ring
            _ < 6 * q₀ ^ 7 := h1
            _ = (6 * q₀) * q₀ ^ 6 := by ring
            _ ≤ (7 * (q₀ - 1)) * q₀ ^ 6 := Nat.mul_le_mul_right _ h2
            _ = (q₀ - 1) * (7 * q₀ ^ 6) := by ring
        exact Nat.lt_of_mul_lt_mul_left h3
      have hg_small : 6 * g < 5 * q₀ ^ 6 := by
        have hq4 : 6 ≤ q₀ ^ 4 := le_trans (by decide : 6 ≤ 7 ^ 4) (Nat.pow_le_pow_left hq₀_ge7 4)
        calc 6 * g < 6 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_left hg_lt (by decide)
          _ ≤ q₀ ^ 4 * q₀ ^ 2 := Nat.mul_le_mul_right _ hq4
          _ = q₀ ^ 6 := by ring
          _ ≤ 5 * q₀ ^ 6 := by omega
      have hmul_q : q₀ * (g * P.v ^ 2) < q₀ * q₀ ^ 5 := by
        have : 6 * (2 * g * q₀ * P.v ^ 2) < 6 * (2 * q₀ ^ 6) := by omega
        have : q₀ * (g * P.v ^ 2) < q₀ ^ 6 := by nlinarith
        simpa only [show q₀ * q₀ ^ 5 = q₀ ^ 6 by ring] using this
      exact Nat.lt_of_mul_lt_mul_left hmul_q
    have hR'_sq : R' ^ 2 < 4 * q₀ ^ 9 * g * (q₁ * q₂) ^ 2 := by
      have hR'_lt : R' < 2 * g * q₀ ^ 2 * (q₁ * q₂) * P.v := by
        dsimp only [R']
        have h1 : a' * q₀ * (2 * (q₀ - 1)) < g * q₀ * (2 * q₀) := by
          have haq : a' * q₀ < g * q₀ := Nat.mul_lt_mul_of_pos_right ha'_lt hq₀_p.pos
          have h2q : 2 * (q₀ - 1) < 2 * q₀ := by omega
          exact Nat.mul_lt_mul'' haq h2q
        calc a' * q₀ * (2 * (q₀ - 1)) * (q₁ * q₂) * P.v
            < (g * q₀ * (2 * q₀)) * (q₁ * q₂) * P.v :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hq₁_p.pos hq₂_p.pos)) P.hv_pos
          _ = 2 * g * q₀ ^ 2 * (q₁ * q₂) * P.v := by ring
      calc R' ^ 2 < (2 * g * q₀ ^ 2 * (q₁ * q₂) * P.v) ^ 2 := Nat.pow_lt_pow_left hR'_lt (by decide)
        _ = 4 * q₀ ^ 4 * g * (q₁ * q₂) ^ 2 * (g * P.v ^ 2) := by ring
        _ < 4 * q₀ ^ 4 * g * (q₁ * q₂) ^ 2 * q₀ ^ 5 :=
            Nat.mul_lt_mul_of_pos_left hgv2 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hq₀_p.pos 4)) hg_pos) (pow_pos (Nat.mul_pos hq₁_p.pos hq₂_p.pos) 2))
        _ = 4 * q₀ ^ 9 * g * (q₁ * q₂) ^ 2 := by ring
    have hc_gt : (q₀ : ℝ) ^ 576 < ((2 * g * (q₀ - 1) * s' * P.v ^ 2 : ℕ) : ℝ) ^ 96 := by
      have hc_nat : q₀ ^ 6 < 2 * g * (q₀ - 1) * s' * P.v ^ 2 := by omega
      have h1 : (q₀ ^ 6 : ℝ) < ((2 * g * (q₀ - 1) * s' * P.v ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc_nat
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 96 ≠ 0)
      rwa [← pow_mul] at h2
    have hsq := pow_lt_pow_left₀ (lt_trans hc_gt habc) (by positivity) (by decide : 2 ≠ 0)
    have hR'_sq_r : ((R' : ℝ) ^ 2) ^ 97 <
        ((4 : ℝ) * (q₀ : ℝ) ^ 9 * (g : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) ^ 2) ^ 97 := by
      refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
      exact_mod_cast hR'_sq
    have hK_M : K (1 / ((96 : ℕ) : ℝ)) ^ 192 ≤ M₉₆ ^ 192 := by
      have : ((96 : ℕ) : ℝ) = 96 := by norm_num
      rw [this]; exact pow_le_pow_left₀ hK_pos.le hKM 192
    have hq0_279 : (q₀ : ℝ) ^ 279 < (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194 := by
      have hcomb : (q₀ : ℝ) ^ 873 * (q₀ : ℝ) ^ 279 <
          (q₀ : ℝ) ^ 873 * ((4 : ℝ) ^ 97 * M₉₆ ^ 192 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194) := by
        calc (q₀ : ℝ) ^ 873 * (q₀ : ℝ) ^ 279 = ((q₀ : ℝ) ^ 576) ^ 2 := by rw [← pow_add, ← pow_mul]
          _ < (K (1 / ((96 : ℕ) : ℝ)) ^ 96 * (R' : ℝ) ^ 97) ^ 2 := hsq
          _ = K (1 / ((96 : ℕ) : ℝ)) ^ 192 * ((R' : ℝ) ^ 2) ^ 97 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          _ ≤ M₉₆ ^ 192 * ((R' : ℝ) ^ 2) ^ 97 := mul_le_mul_of_nonneg_right hK_M (by positivity)
          _ < M₉₆ ^ 192 * ((4 : ℝ) * (q₀ : ℝ) ^ 9 * (g : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) ^ 2) ^ 97 :=
              mul_lt_mul_of_pos_left hR'_sq_r (by positivity)
          _ = M₉₆ ^ 192 * ((4 : ℝ) ^ 97 * (q₀ : ℝ) ^ 873 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          _ = (q₀ : ℝ) ^ 873 * ((4 : ℝ) ^ 97 * M₉₆ ^ 192 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194) := by ring
      exact lt_of_mul_lt_mul_left hcomb (by positivity)
    have hfinal : (q₀ : ℝ) ^ 104 * (q₀ : ℝ) ^ 175 <
        (q₀ : ℝ) ^ 104 * ((4 : ℝ) ^ 97 * M₉₆ ^ 288 * ((q₁ * q₂ : ℕ) : ℝ) ^ 291) := by
      calc (q₀ : ℝ) ^ 104 * (q₀ : ℝ) ^ 175 = (q₀ : ℝ) ^ 279 := by rw [← pow_add]
        _ < (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (g : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194 := hq0_279
        _ < (4 : ℝ) ^ 97 * M₉₆ ^ 192 * (M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97 * (q₀ : ℝ) ^ 104) *
              ((q₁ * q₂ : ℕ) : ℝ) ^ 194 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left heq1_96 (by positivity)) (by positivity)
        _ = (q₀ : ℝ) ^ 104 * ((4 : ℝ) ^ 97 * (M₉₆ ^ 192 * M₉₆ ^ 96) *
              (((q₁ * q₂ : ℕ) : ℝ) ^ 97 * ((q₁ * q₂ : ℕ) : ℝ) ^ 194)) := by ring
        _ = (q₀ : ℝ) ^ 104 * ((4 : ℝ) ^ 97 * M₉₆ ^ 288 * ((q₁ * q₂ : ℕ) : ℝ) ^ 291) := by
            rw [← pow_add, ← pow_add]
    exact lt_of_mul_lt_mul_left hfinal (by positivity)

end Strategy.Proofs.T28Mod2ABCProbe

end

#print axioms Strategy.Proofs.T28Mod2ABCProbe.e0_three_eq1_exact_n_abc
#print axioms Strategy.Proofs.T28Mod2ABCProbe.e0_three_eq2_G1_exact_n_abc
#print axioms Strategy.Proofs.T28Mod2ABCProbe.sector2_v0_u1_a0_eq_two_e0_ge_six_n96_abc
#print axioms Strategy.Proofs.T28Mod2ABCProbe.e0_three_q0_dvd_g_add_one_n96_abc
"""

t0 = time.perf_counter()
proc = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=LEAN_CODE,
    text=True,
    capture_output=True,
)
elapsed = time.perf_counter() - t0
print(f"Exit code: {proc.returncode} (elapsed: {elapsed:.2f}s)")
if proc.stdout:
    print("STDOUT:\n" + proc.stdout)
if proc.stderr:
    print("STDERR:\n" + proc.stderr)
sys.exit(proc.returncode)
