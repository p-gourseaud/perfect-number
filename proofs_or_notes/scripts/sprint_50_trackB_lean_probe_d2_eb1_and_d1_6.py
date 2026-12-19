#!/usr/bin/env python3
"""
Sprint 50 (Cycle 76) — Track B Read-Only Lean 4 Probe 4 (D2.2 e0=5 v=0 u=1 a0=2 eb=1 + D1.5 e0=6 eb=2 a0=1 ab=3 + e0=5 T12.3 Bridge)
via `lake env lean -DwarningAsError=true --stdin`.

Verifies 3 FINAL MISSING ABC ENGINES in the Lean v4.37.0 kernel (0 sorry, 0 warning, pure axioms):
  1. `sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_eq_two_n96_abc` (D2.2b: g3 = 2, BOTH gb=0,1 => rad < M96^33!)
  2. `sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_le_one_n96_abc` (D2.2a: g3 <= 1, ANY G >= 1 => rad < M96^14!)
  3. `sector2_v1_eb2_a0_one_ab_three_e0_six_n96_abc` (D1.5: e0 = 6, eb = 2, a0 = 1, ab = 3, ANY G >= 1 => rad < M96^11!)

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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete
import Strategy.Proofs.LockCEoThreeFourTight

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

public section

namespace Strategy.Proofs

/-! ### Helper : `Eq2` uniforme pour TOUT `e₀ ≥ 1` et TOUT `G = q₀^t` (`t ≥ 0`), à `N = 96`!
`q₀^(2*e₀ + 1) < K(1/96) * (2 * q₀^(e₀ + 3) * sqrt(g) * R')^(97/96)` mis au carré et puissance `96` :
`q₀^(2 * (2*e₀ + 1) * 96) < K(1/96)^192 * 4^97 * q₀^(2*(e₀ + 3)*97) * g^97 * (R')^194`. -/

private theorem alpha_one_eq2_any_G_n96_t50
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ R' : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hR'_pos : 0 < R')
    (hrad_eq : radical P.index = q₀ * R') :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) <
      K (1 / 96) ^ 192 * (4 : ℝ) ^ 97 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) *
        (g : ℝ) ^ 97 * (R' : ℝ) ^ 194 := by
  intro e₀ g
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_ge3 : 3 ≤ q₀ := by
    have hd_odd : Odd P.index := by
      have hd_dvd : P.index ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
      rcases Nat.even_or_odd P.index with he | ho
      · exact absurd (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hd_dvd)) (Nat.not_even_iff_odd.mpr hodd)
      · exact ho
    have hq₀_dvd : q₀ ∣ P.index := by
      have : q₀ ∣ radical P.index := hrad_eq ▸ dvd_mul_right q₀ R'
      exact dvd_trans this (Nat.prod_primeFactors_dvd P.index)
    have hq₀_odd : Odd q₀ := by
      rcases Nat.even_or_odd q₀ with he | ho
      · exact absurd (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hq₀_dvd)) (Nat.not_even_iff_odd.mpr hd_odd)
      · exact ho
    have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := hstruct.2.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have habc2_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hstruct.2.2.2.2.2.2.2.2.2.1
  clear hstruct
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀ : ℕ := q₀ ^ (2 * e₀ + 1)
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  set G : ℕ := Nat.gcd A₀ B₀
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_right A₀ (pow_pos hq₀_p.pos _)
  have hG_dvd_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀
  have hG_dvd_B : G ∣ B₀ := Nat.gcd_dvd_right A₀ B₀
  have hG_dvd_C : G ∣ C₀ := habc2_eq ▸ Nat.dvd_add hG_dvd_A hG_dvd_B
  have hG_pow : ∃ t : ℕ, t ≤ 2 * e₀ + 1 ∧ G = q₀ ^ t := by
    obtain ⟨t, ht_le, ht_eq⟩ := (Nat.dvd_prime_pow hq₀_p).mp hG_dvd_B
    exact ⟨t, ht_le, ht_eq⟩
  obtain ⟨t, ht_le, hG_eq⟩ := hG_pow
  -- q₀^t divides P.s * P.v^2 (since gcd(q₀, 2*g*(q₀-1)) = 1)
  have hcop_left : Nat.Coprime (q₀ ^ t) (2 * g * (q₀ - 1)) := by
    refine Nat.Coprime.pow_left t ?_
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ hcop_g_q₀.symm) ?_
    · exact (hq₀_p.coprime_iff_not_dvd.mpr fun h2 ↦ by have := Nat.le_of_dvd (by decide) h2; omega)
    · exact (Nat.coprime_self_sub_right hq₀_p.one_le).mpr (Nat.coprime_one_right q₀)
  have hG_dvd_sv2 : G ∣ P.s * P.v ^ 2 := by
    rw [hG_eq]
    have hC' : q₀ ^ t ∣ (2 * g * (q₀ - 1)) * (P.s * P.v ^ 2) := by
      simpa only [C₀, hG_eq, mul_assoc] using hG_dvd_C
    exact hcop_left.dvd_of_dvd_mul_left hC'
  set A₁ : ℕ := A₀ / G
  set B₁ : ℕ := B₀ / G
  set C₁ : ℕ := C₀ / G
  have hA₁_pos : 0 < A₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hG_dvd_A) hG_pos
  have hB₁_pos : 0 < B₁ := Nat.div_pos (Nat.le_of_dvd (pow_pos hq₀_p.pos _) hG_dvd_B) hG_pos
  have hcop1 : Nat.Coprime A₁ B₁ := Nat.coprime_div_gcd_div_gcd hG_pos
  have heq1 : A₁ + B₁ = C₁ := by
    dsimp only [A₁, B₁, C₁]
    rw [← Nat.add_div_of_dvd_left hG_dvd_B, habc2_eq]
  -- Radical bound: rad(A₁ * B₁ * C₁) <= 2 * A₁ * q₀ * (q₀ - 1) * R' * P.v (no need for t/2!)
  have hrad_bd : radical (A₁ * B₁ * C₁) ≤ 2 * A₁ * q₀ * (q₀ - 1) * R' * P.v := by
    have hM_pos : 0 < 2 * A₁ * q₀ * (q₀ - 1) * R' * P.v := by
      have : 0 < q₀ - 1 := by omega
      have := P.hv_pos
      positivity
    refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun r hr hdvd ↦ ?_)
    have hr_dvd_rad_d : r ∣ P.index → r ∣ q₀ * R' := fun h ↦ by
      rw [← hrad_eq]
      exact Finset.dvd_prod_of_mem (fun x ↦ x)
        (Nat.mem_primeFactors.mpr ⟨hr, h, (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩)
    rcases hr.dvd_mul.mp hdvd with hAB | hC1
    · rcases hr.dvd_mul.mp hAB with hA1 | hB1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right hA1 2) q₀) _) R') P.v
      · have hr_B0 : r ∣ q₀ ^ (2 * e₀ + 1) := dvd_trans hB1 (Nat.div_dvd_of_dvd hG_dvd_B)
        have hr_q0 : r ∣ q₀ := hr.dvd_of_dvd_pow hr_B0
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_q0 _) _) R') P.v
    · have hr_C0 : r ∣ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := dvd_trans hC1 (Nat.div_dvd_of_dvd hG_dvd_C)
      rcases hr.dvd_mul.mp hr_C0 with h1 | hv2
      · rcases hr.dvd_mul.mp h1 with h2 | hs
        · rcases hr.dvd_mul.mp h2 with h3 | hsub
          · rcases hr.dvd_mul.mp h3 with htwo | hg'
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left htwo A₁) q₀) _) R') P.v
            · have hr_d := hr_dvd_rad_d (dvd_trans hg' hg_dvd_d)
              rcases hr.dvd_mul.mp hr_d with hq0 | hR'
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq0 _) _) R') P.v
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hR' _) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsub _) R') P.v
        · have hs_d : P.s ∣ P.index := ⟨P.u ^ 2, rfl⟩
          have hr_d := hr_dvd_rad_d (dvd_trans hs hs_d)
          rcases hr.dvd_mul.mp hr_d with hq0 | hR'
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq0 _) _) R') P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hR' _) P.v
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
  -- Direct bound g * P.v^2 < q₀^(2*e₀) from habc2_eq and 3 * g < q₀^(2*e₀)!
  have hPv2 : g * P.v ^ 2 < q₀ ^ (2 * e₀) := by
    have hs1 : 1 ≤ P.s := P.hs_pos
    have h1 : 2 * (q₀ - 1) * (g * P.v ^ 2) ≤ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
      have : 2 * g * (q₀ - 1) * 1 * P.v ^ 2 ≤ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs1)
      linarith
    have h2 : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) < 2 * (q₀ - 1) * q₀ ^ (2 * e₀) := by
      have hq3 : 2 * q₀ ≤ 3 * (q₀ - 1) := by omega
      have hpow : q₀ ^ (2 * e₀ + 1) = q₀ * q₀ ^ (2 * e₀) := by rw [pow_succ']
      have hsub_pos : 0 < q₀ - 1 := by omega
      have hsub_le : g * (q₀ - 1) - 1 ≤ g * (q₀ - 1) := Nat.sub_le _ 1
      have h1' : 6 * (g * (q₀ - 1)) < 2 * ((q₀ - 1) * q₀ ^ (2 * e₀)) := by
        have := Nat.mul_lt_mul_of_pos_right h3g_lt hsub_pos
        linarith
      have h2' : 6 * q₀ ^ (2 * e₀ + 1) ≤ 9 * ((q₀ - 1) * q₀ ^ (2 * e₀)) := by
        rw [hpow]
        have := Nat.mul_le_mul_right (q₀ ^ (2 * e₀)) hq3
        linarith
      have h3' : 2 * (q₀ - 1) * q₀ ^ (2 * e₀) = 2 * ((q₀ - 1) * q₀ ^ (2 * e₀)) := by ring
      omega
    have hsub_pos : 0 < q₀ - 1 := by omega
    have hlt : 2 * (q₀ - 1) * (g * P.v ^ 2) < 2 * (q₀ - 1) * q₀ ^ (2 * e₀) := by
      calc 2 * (q₀ - 1) * (g * P.v ^ 2) ≤ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := h1
        _ = (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) := habc2_eq.symm
        _ < 2 * (q₀ - 1) * q₀ ^ (2 * e₀) := h2
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hrad_sq : (radical (A₁ * B₁ * C₁)) ^ 2 * G ^ 2 < 4 * q₀ ^ (2 * (e₀ + 3)) * g * R' ^ 2 := by
    have hA1G : A₁ * G < g * q₀ := by
      rw [Nat.div_mul_cancel hG_dvd_A]
      dsimp only [A₀]
      have : g * (q₀ - 1) ≤ g * q₀ := Nat.mul_le_mul_left g (Nat.sub_le q₀ 1)
      omega
    have hsub_lt : q₀ - 1 < q₀ := by omega
    have hrad_mul : radical (A₁ * B₁ * C₁) * G < 2 * g * q₀ ^ 3 * R' * P.v := by
      have h1 : radical (A₁ * B₁ * C₁) * G ≤ 2 * (A₁ * G) * q₀ * (q₀ - 1) * R' * P.v := by
        calc radical (A₁ * B₁ * C₁) * G ≤ (2 * A₁ * q₀ * (q₀ - 1) * R' * P.v) * G := Nat.mul_le_mul_right G hrad_bd
          _ = 2 * (A₁ * G) * q₀ * (q₀ - 1) * R' * P.v := by ring
      have h2 : 2 * (A₁ * G) * q₀ * (q₀ - 1) * R' * P.v < 2 * (g * q₀) * q₀ * q₀ * R' * P.v := by
        have ha : 2 * (A₁ * G) * q₀ < 2 * (g * q₀) * q₀ :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hA1G (by decide)) hq₀_p.pos
        have hb : (2 * (A₁ * G) * q₀) * (q₀ - 1) < (2 * (g * q₀) * q₀) * q₀ :=
          Nat.mul_lt_mul'' ha hsub_lt
        have hc : (2 * (A₁ * G) * q₀ * (q₀ - 1)) * R' < (2 * (g * q₀) * q₀ * q₀) * R' :=
          Nat.mul_lt_mul_of_pos_right hb hR'_pos
        exact Nat.mul_lt_mul_of_pos_right hc P.hv_pos
      calc radical (A₁ * B₁ * C₁) * G < 2 * (g * q₀) * q₀ * q₀ * R' * P.v := lt_of_le_of_lt h1 h2
        _ = 2 * g * q₀ ^ 3 * R' * P.v := by ring
    have hsq := Nat.pow_lt_pow_left hrad_mul (by decide : 2 ≠ 0)
    have hL : (radical (A₁ * B₁ * C₁) * G) ^ 2 = (radical (A₁ * B₁ * C₁)) ^ 2 * G ^ 2 := by ring
    have hR : (2 * g * q₀ ^ 3 * R' * P.v) ^ 2 = 4 * q₀ ^ 6 * R' ^ 2 * g * (g * P.v ^ 2) := by ring
    rw [hL, hR] at hsq
    calc (radical (A₁ * B₁ * C₁)) ^ 2 * G ^ 2
        < 4 * q₀ ^ 6 * R' ^ 2 * g * (g * P.v ^ 2) := hsq
      _ < 4 * q₀ ^ 6 * R' ^ 2 * g * q₀ ^ (2 * e₀) :=
          Nat.mul_lt_mul_of_pos_left hPv2 (by positivity)
      _ = 4 * q₀ ^ (2 * (e₀ + 3)) * g * R' ^ 2 := by
          have : q₀ ^ 6 * q₀ ^ (2 * e₀) = q₀ ^ (2 * (e₀ + 3)) := by rw [← pow_add]; congr 1; omega
          calc 4 * q₀ ^ 6 * R' ^ 2 * g * q₀ ^ (2 * e₀)
              = 4 * (q₀ ^ 6 * q₀ ^ (2 * e₀)) * g * R' ^ 2 := by ring
            _ = 4 * q₀ ^ (2 * (e₀ + 3)) * g * R' ^ 2 := by rw [this]
  have habc := abc_nat_pow_e1o3 K hABC 96 hA₁_pos hB₁_pos heq1 hcop1 (le_refl _) (by decide)
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at habc
  have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
  have hB1_le_C1 : B₁ ≤ C₁ := by omega
  have hB1_r : (B₁ : ℝ) ^ 192 ≤ ((C₁ : ℝ) ^ 96) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB1_le_C1) 192
  have hlt1 := lt_of_le_of_lt hB1_r hsq
  have hG_rpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG_pos
  have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG_pos
  have hmulG := mul_lt_mul_of_pos_right hlt1 (pow_pos hG_rpos 194)
  have hB0_eq : (B₁ : ℝ) * (G : ℝ) = (q₀ : ℝ) ^ (2 * e₀ + 1) := by
    have : B₁ * G = B₀ := Nat.div_mul_cancel hG_dvd_B
    have hcast : ((B₁ * G : ℕ) : ℝ) = ((B₀ : ℕ) : ℝ) := by exact_mod_cast this
    simpa only [B₀, Nat.cast_mul, Nat.cast_pow] using hcast
  have hL_ge : (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) ≤ (B₁ : ℝ) ^ 192 * (G : ℝ) ^ 194 := by
    have h1 : (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) = (B₁ : ℝ) ^ 192 * (G : ℝ) ^ 192 := by
      rw [← mul_pow, hB0_eq, ← pow_mul, mul_comm]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG_ge1 (by decide)) (by positivity)
  have hrad_sq_r : ((radical (A₁ * B₁ * C₁) : ℝ) ^ 2 * (G : ℝ) ^ 2) <
      (4 : ℝ) * (q₀ : ℝ) ^ (2 * (e₀ + 3)) * (g : ℝ) * (R' : ℝ) ^ 2 := by
    exact_mod_cast hrad_sq
  have hR_lt : (K (1 / 96) ^ 96 * (radical (A₁ * B₁ * C₁) : ℝ) ^ 97) ^ 2 * (G : ℝ) ^ 194 <
      K (1 / 96) ^ 192 * (4 : ℝ) ^ 97 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (g : ℝ) ^ 97 * (R' : ℝ) ^ 194 := by
    have hre : (K (1 / 96) ^ 96 * (radical (A₁ * B₁ * C₁) : ℝ) ^ 97) ^ 2 * (G : ℝ) ^ 194 =
        K (1 / 96) ^ 192 * ((radical (A₁ * B₁ * C₁) : ℝ) ^ 2 * (G : ℝ) ^ 2) ^ 97 := by
      simp only [mul_pow, ← pow_mul]; ring
    rw [hre]
    have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
    have h97 := pow_lt_pow_left₀ hrad_sq_r (by positivity) (by decide : 97 ≠ 0)
    have hmul := mul_lt_mul_of_pos_left h97 (pow_pos hK_pos 192)
    have hR' : K (1 / 96) ^ 192 * ((4 : ℝ) * (q₀ : ℝ) ^ (2 * (e₀ + 3)) * (g : ℝ) * (R' : ℝ) ^ 2) ^ 97 =
        K (1 / 96) ^ 192 * (4 : ℝ) ^ 97 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (g : ℝ) ^ 97 * (R' : ℝ) ^ 194 := by
      simp only [mul_pow, ← pow_mul]
      have : 2 * (e₀ + 3) * 97 = 194 * (e₀ + 3) := by ring
      rw [this]; ring
    rwa [hR'] at hmul
  exact lt_trans (lt_of_le_of_lt hL_ge hmulG) hR_lt

/-! ### Thm C1 (NEW Sprint 50 D2.2b) : `e₀ = 5, v = 0, u = 1, a₀ = 2, eb = 1, g₃ = 2` (TOUT `gb ∈ {0, 1}`) ⇒ `rad < M₉₆^33` -/

theorem sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_eq_two_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he5 : P.m.factorization q₀ = 5)
    (hrad_eq : radical P.index = q₀ * (q_b * q₃))
    (hσb : q_b ^ 2 + q_b + 1 = q₀)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ 2 * q_b)
    (hq₃_sq_dvd : q₃ ^ 2 ∣ eulerGeneratorCofactor P q₀)
    (hg_supp : ∀ r ∈ (eulerGeneratorCofactor P q₀).primeFactors, r ∣ q_b * q₃)
    (hg_le : eulerGeneratorCofactor P q₀ ≤ q_b * q₃ ^ 2) :
    (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 12 ∧
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 33 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hqb_pos : (0 : ℝ) < (q_b : ℝ) := by exact_mod_cast hqb.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ 10) := by have := hstruct.2.1; rw [he5] at this; exact this
  clear hstruct
  -- Key: rad(g) * q₃ <= g (if q_b | g then rad(g) = q_b * q₃ and q_b * q₃^2 | g; else rad(g) = q₃ and q₃^2 | g!)
  have hradg_q3 : radical g * q₃ ≤ g := by
    by_cases hqb_g : q_b ∣ g
    · have hrad_le : radical g ≤ q_b * q₃ := by
        refine Nat.le_of_dvd (Nat.mul_pos hqb.pos hq₃.pos) (radical_dvd_of_prime_dvd_e1o3 (Nat.mul_pos hqb.pos hq₃.pos) fun r hr hdvd ↦ ?_)
        exact hg_supp r (Nat.mem_primeFactors.mpr ⟨hr, hdvd, hg_pos.ne'⟩)
      have hcop : Nat.Coprime q_b (q₃ ^ 2) := by
        refine Nat.Coprime.pow_right 2 ((Nat.coprime_primes hqb hq₃).mpr ?_)
        intro heq; subst heq; have := hq₃.two_le; nlinarith
      have hdvd : q_b * q₃ ^ 2 ∣ g := hcop.mul_dvd_of_dvd_of_dvd hqb_g hq₃_sq_dvd
      have hge : q_b * q₃ ^ 2 ≤ g := Nat.le_of_dvd hg_pos hdvd
      calc radical g * q₃ ≤ (q_b * q₃) * q₃ := Nat.mul_le_mul_right q₃ hrad_le
        _ = q_b * q₃ ^ 2 := by ring
        _ ≤ g := hge
    · have hrad_le : radical g ≤ q₃ := by
        refine Nat.le_of_dvd hq₃.pos (radical_dvd_of_prime_dvd_e1o3 hq₃.pos fun r hr hdvd ↦ ?_)
        have hmem := hg_supp r (Nat.mem_primeFactors.mpr ⟨hr, hdvd, hg_pos.ne'⟩)
        rcases hr.dvd_mul.mp hmem with h1 | h2
        · exfalso; exact hqb_g (((Nat.prime_dvd_prime_iff_eq hr hqb).mp h1) ▸ hdvd)
        · exact h2
      have hge : q₃ ^ 2 ≤ g := Nat.le_of_dvd hg_pos hq₃_sq_dvd
      calc radical g * q₃ ≤ q₃ * q₃ := Nat.mul_le_mul_right q₃ hrad_le
        _ = q₃ ^ 2 := by ring
        _ ≤ g := hge
  -- ABC(Eq1): 1 + (q₀ - 1) * (g * P.p) = q₀^11
  have hgeom : 1 + (q₀ - 1) * (g * P.p) = q₀ ^ 11 := by
    rw [mul_comm g P.p, hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_p 10
  have hsub_pos : 0 < q₀ - 1 := by have := hq₀_p.two_le; omega
  have hrad_g_pos : 0 < radical g := by
    unfold radical; exact Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos
  have hrad : radical (1 * ((q₀ - 1) * (g * P.p)) * q₀ ^ 11) ≤ q₀ * (q₀ - 1) * radical g * P.p := by
    have hM_pos : 0 < q₀ * (q₀ - 1) * radical g * P.p :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀_p.pos hsub_pos) hrad_g_pos) P.hp_prime.pos
    refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun r hr hdvd ↦ ?_)
    rw [one_mul] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | hq0p
    · rcases hr.dvd_mul.mp h1 with hsub | hgp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsub _) _) _
      · rcases hr.dvd_mul.mp hgp with hrg | hrp
        · have hrg' : r ∣ radical g := Finset.dvd_prod_of_mem (fun x ↦ x) (Nat.mem_primeFactors.mpr ⟨hr, hrg, hg_pos.ne'⟩)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrg' _) _
        · exact dvd_mul_of_dvd_right hrp _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hq0p) _) _) _
  have habc := abc_nat_pow_e1o3 K hABC 96 (by decide)
    (Nat.mul_pos hsub_pos (Nat.mul_pos hg_pos P.hp_prime.pos)) hgeom (Nat.coprime_one_left _) hrad (by decide)
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at habc
  have hR_q3 : (q₀ * (q₀ - 1) * radical g * P.p) * q₃ < q₀ ^ 12 := by
    have h1 : (q₀ - 1) * (g * P.p) < q₀ ^ 11 := by omega
    calc (q₀ * (q₀ - 1) * radical g * P.p) * q₃
        = q₀ * (q₀ - 1) * P.p * (radical g * q₃) := by ring
      _ ≤ q₀ * (q₀ - 1) * P.p * g := Nat.mul_le_mul_left _ hradg_q3
      _ = q₀ * ((q₀ - 1) * (g * P.p)) := by ring
      _ < q₀ * q₀ ^ 11 := Nat.mul_lt_mul_of_pos_left h1 hq₀_p.pos
      _ = q₀ ^ 12 := by ring
  have hq3_4 : q₀ ^ 5 < 8 * q₃ ^ 4 := by
    have h1 : q₀ < 2 * q_b ^ 2 := by have := hqb.two_le; nlinarith
    have h2 : q₀ ^ 2 * q_b < 2 * q₃ ^ 2 := by have := hq₃.two_le; nlinarith
    have h3 : (q₀ ^ 2 * q_b) ^ 2 < (2 * q₃ ^ 2) ^ 2 := Nat.pow_lt_pow_left h2 (by decide)
    calc q₀ ^ 5 = q₀ ^ 4 * q₀ := by ring
      _ < q₀ ^ 4 * (2 * q_b ^ 2) := Nat.mul_lt_mul_of_pos_left h1 (pow_pos hq₀_p.pos 4)
      _ = 2 * (q₀ ^ 2 * q_b) ^ 2 := by ring
      _ < 2 * (2 * q₃ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
      _ = 8 * q₃ ^ 4 := by ring
  -- Combine: q₀^(11*96) * q₃^97 < K^96 * q₀^(12*97) => q₃^97 < K^96 * q₀^108 => raise to 4:
  -- q₀^485 < 8^97 * q₃^388 < 8^97 * K^384 * q₀^432 => q₀^53 < 8^97 * K^384!
  have hq3_97 : (q₃ : ℝ) ^ 97 < M₉₆ ^ 96 * (q₀ : ℝ) ^ 108 := by
    have hmul := mul_lt_mul_of_pos_right habc (pow_pos (show (0 : ℝ) < (q₃ : ℝ) by exact_mod_cast hq₃.pos) 97)
    have hL : ((q₀ ^ 11 : ℕ) : ℝ) ^ 96 * (q₃ : ℝ) ^ 97 = (q₀ : ℝ) ^ 1056 * (q₃ : ℝ) ^ 97 := by push_cast; ring
    have hRq_r : ((q₀ * (q₀ - 1) * radical g * P.p : ℕ) : ℝ) * (q₃ : ℝ) < (q₀ : ℝ) ^ 12 := by exact_mod_cast hR_q3
    have hR : K (1 / 96) ^ 96 * ((q₀ * (q₀ - 1) * radical g * P.p : ℕ) : ℝ) ^ 97 * (q₃ : ℝ) ^ 97 <
        (q₀ : ℝ) ^ 1056 * (M₉₆ ^ 96 * (q₀ : ℝ) ^ 108) := by
      have hK96 : K (1 / 96) ^ 96 ≤ M₉₆ ^ 96 := pow_le_pow_left₀ hK_pos.le hK_le 96
      have hp97 := pow_lt_pow_left₀ hRq_r (by positivity) (by decide : 97 ≠ 0)
      rw [mul_pow, ← pow_mul] at hp97
      calc K (1 / 96) ^ 96 * ((q₀ * (q₀ - 1) * radical g * P.p : ℕ) : ℝ) ^ 97 * (q₃ : ℝ) ^ 97
          = K (1 / 96) ^ 96 * (((q₀ * (q₀ - 1) * radical g * P.p : ℕ) : ℝ) ^ 97 * (q₃ : ℝ) ^ 97) := by ring
        _ ≤ M₉₆ ^ 96 * (((q₀ * (q₀ - 1) * radical g * P.p : ℕ) : ℝ) ^ 97 * (q₃ : ℝ) ^ 97) :=
            mul_le_mul_of_nonneg_right hK96 (by positivity)
        _ < M₉₆ ^ 96 * (q₀ : ℝ) ^ 1164 := mul_lt_mul_of_pos_left hp97 (by positivity)
        _ = (q₀ : ℝ) ^ 1056 * (M₉₆ ^ 96 * (q₀ : ℝ) ^ 108) := by ring
    rw [hL] at hmul
    exact lt_of_mul_lt_mul_left (lt_trans hmul hR) (by positivity)
  have hq0_53 : (q₀ : ℝ) ^ 53 < M₉₆ ^ 472 := by
    have h4 := pow_lt_pow_left₀ hq3_97 (by positivity) (by decide : 4 ≠ 0)
    have hq3_4_r : (q₀ : ℝ) ^ 5 < 8 * (q₃ : ℝ) ^ 4 := by exact_mod_cast hq3_4
    have h97 := pow_lt_pow_left₀ hq3_4_r (by positivity) (by decide : 97 ≠ 0)
    have hcomb : (q₀ : ℝ) ^ 485 < (8 : ℝ) ^ 97 * M₉₆ ^ 384 * (q₀ : ℝ) ^ 432 := by
      have hL : ((q₀ : ℝ) ^ 5) ^ 97 = (q₀ : ℝ) ^ 485 := by rw [← pow_mul]
      have hR1 : (8 * (q₃ : ℝ) ^ 4) ^ 97 = (8 : ℝ) ^ 97 * ((q₃ : ℝ) ^ 97) ^ 4 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 97]
      have hR2 : (M₉₆ ^ 96 * (q₀ : ℝ) ^ 108) ^ 4 = M₉₆ ^ 384 * (q₀ : ℝ) ^ 432 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [hL, hR1] at h97; rw [hR2] at h4
      calc (q₀ : ℝ) ^ 485 < (8 : ℝ) ^ 97 * ((q₃ : ℝ) ^ 97) ^ 4 := h97
        _ < (8 : ℝ) ^ 97 * (M₉₆ ^ 384 * (q₀ : ℝ) ^ 432) := mul_lt_mul_of_pos_left h4 (by positivity)
        _ = (8 : ℝ) ^ 97 * M₉₆ ^ 384 * (q₀ : ℝ) ^ 432 := by ring
    have hsp : (q₀ : ℝ) ^ 485 = (q₀ : ℝ) ^ 53 * (q₀ : ℝ) ^ 432 := by rw [← pow_add]
    rw [hsp] at hcomb
    have hlt := lt_of_mul_lt_mul_right hcomb (by positivity)
    have h8_97 : (8 : ℝ) ^ 97 < M₉₆ ^ 88 := by
      have h1 : (8 : ℝ) ^ 97 < (10 : ℝ) ^ 88 := by norm_num
      exact lt_trans h1 (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
    calc (q₀ : ℝ) ^ 53 < (8 : ℝ) ^ 97 * M₉₆ ^ 384 := hlt
      _ < M₉₆ ^ 88 * M₉₆ ^ 384 := mul_lt_mul_of_pos_right h8_97 (by positivity)
      _ = M₉₆ ^ 472 := by rw [← pow_add]
  have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 9 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_53 (by decide)
  have hq0_lt12 : (q₀ : ℝ) < M₉₆ ^ 12 := lt_of_lt_of_le hq0_lt (pow_le_pow_right₀ hM1 (by decide))
  refine ⟨hq0_lt12, ?_⟩
  have hqb_q3_4 : (q_b * q₃) ^ 4 < q₀ ^ 7 := by
    have h1 : q_b ^ 2 < q₀ := by omega
    have h2 : q₃ ^ 2 < q₀ ^ 2 * q_b := by omega
    calc (q_b * q₃) ^ 4 = q_b ^ 4 * (q₃ ^ 2) ^ 2 := by ring
      _ < q_b ^ 4 * (q₀ ^ 2 * q_b) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2 (by decide)) (pow_pos hqb.pos 4)
      _ = (q_b ^ 2) ^ 3 * q₀ ^ 4 := by ring
      _ < q₀ ^ 3 * q₀ ^ 4 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h1 (by decide)) (pow_pos hq₀_p.pos 4)
      _ = q₀ ^ 7 := by ring
  have hrad4 : (radical P.index : ℝ) ^ 4 < (M₉₆ ^ 33) ^ 4 := by
    rw [hrad_eq, Nat.cast_mul, mul_pow]
    have h1 : ((q_b * q₃ : ℕ) : ℝ) ^ 4 < (q₀ : ℝ) ^ 7 := by exact_mod_cast hqb_q3_4
    calc (q₀ : ℝ) ^ 4 * ((q_b * q₃ : ℕ) : ℝ) ^ 4
        < (q₀ : ℝ) ^ 4 * (q₀ : ℝ) ^ 7 := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (q₀ : ℝ) ^ 11 := by rw [← pow_add]
      _ < (M₉₆ ^ 9) ^ 11 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
      _ = M₉₆ ^ 99 := by rw [← pow_mul]
      _ ≤ M₉₆ ^ 132 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₉₆ ^ 33) ^ 4 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hrad4

/-! ### Thm C2 (NEW Sprint 50 D2.2a) : `e₀ = 5, v = 0, u = 1, a₀ = 2, eb = 1, g ≤ q_b * q₃` (TOUT `G ≥ 1`) ⇒ `rad < M₉₆^14` -/

theorem sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_le_one_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he5 : P.m.factorization q₀ = 5)
    (hrad_eq : radical P.index = q₀ * (q_b * q₃))
    (hσb : q_b ^ 2 + q_b + 1 = q₀)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ 2 * q_b)
    (hg_le : eulerGeneratorCofactor P q₀ ≤ q_b * q₃) :
    (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 5 ∧
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 14 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hqb_pos : (0 : ℝ) < (q_b : ℝ) := by exact_mod_cast hqb.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hqb_q3_4 : (q_b * q₃) ^ 4 < q₀ ^ 7 := by
    have h1 : q_b ^ 2 < q₀ := by omega
    have h2 : q₃ ^ 2 < q₀ ^ 2 * q_b := by omega
    calc (q_b * q₃) ^ 4 = q_b ^ 4 * (q₃ ^ 2) ^ 2 := by ring
      _ < q_b ^ 4 * (q₀ ^ 2 * q_b) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2 (by decide)) (pow_pos hqb.pos 4)
      _ = (q_b ^ 2) ^ 3 * q₀ ^ 4 := by ring
      _ < q₀ ^ 3 * q₀ ^ 4 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h1 (by decide)) (pow_pos hq₀_p.pos 4)
      _ = q₀ ^ 7 := by ring
  have heq2 := alpha_one_eq2_any_G_n96_t50 K hABC hodd hperf P hα1 hq₀ hp_dvd (Nat.mul_pos hqb.pos hq₃.pos) hrad_eq
  dsimp only at heq2
  rw [he5] at heq2
  have h4 := pow_lt_pow_left₀ heq2 (by positivity) (by decide : 4 ≠ 0)
  have hq0_203 : (q₀ : ℝ) ^ 203 < M₉₆ ^ 1002 := by
    have hg_r : (eulerGeneratorCofactor P q₀ : ℝ) ≤ ((q_b * q₃ : ℕ) : ℝ) := by exact_mod_cast hg_le
    have hqbq3_r : ((q_b * q₃ : ℕ) : ℝ) ^ 4 < (q₀ : ℝ) ^ 7 := by exact_mod_cast hqb_q3_4
    have hK768 : K (1 / 96) ^ 768 ≤ M₉₆ ^ 768 := pow_le_pow_left₀ hK_pos.le hK_le 768
    have hL : ((q₀ : ℝ) ^ (192 * (2 * 5 + 1))) ^ 4 = (q₀ : ℝ) ^ 8448 := by rw [← pow_mul]
    rw [hL] at h4
    have hR1 : (K (1 / 96) ^ 192 * (4 : ℝ) ^ 97 * (q₀ : ℝ) ^ (194 * (5 + 3)) *
        (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 4 <
        M₉₆ ^ 768 * (4 : ℝ) ^ 388 * (q₀ : ℝ) ^ 8245 := by
      have h1 : (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194 ≤
          ((q_b * q₃ : ℕ) : ℝ) ^ 291 := by
        have hg97 := pow_le_pow_left₀ (by positivity) hg_r 97
        calc (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194
            ≤ ((q_b * q₃ : ℕ) : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194 := mul_le_mul_of_nonneg_right hg97 (by positivity)
          _ = ((q_b * q₃ : ℕ) : ℝ) ^ 291 := by rw [← pow_add]
      have h2 : (((q_b * q₃ : ℕ) : ℝ) ^ 291) ^ 4 < (q₀ : ℝ) ^ 2037 := by
        have hp := pow_lt_pow_left₀ hqbq3_r (by positivity) (by decide : 291 ≠ 0)
        simpa only [← pow_mul, mul_comm 4 291] using hp
      have h3 := pow_le_pow_left₀ (by positivity) h1 4
      have h4' := lt_of_le_of_lt h3 h2
      have hpow_re : (K (1 / 96) ^ 192 * (4 : ℝ) ^ 97 * (q₀ : ℝ) ^ (194 * (5 + 3)) *
          (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 4 =
          (K (1 / 96) ^ 768 * (4 : ℝ) ^ 388 * (q₀ : ℝ) ^ 6208) *
            ((eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 4 := by
        simp only [mul_pow, ← pow_mul]
        rw [show 192 * 4 = 768 by decide, show 97 * 4 = 388 by decide,
            show 194 * (5 + 3) * 4 = 6208 by decide, show 194 * 4 = 776 by decide]
        simp only [mul_assoc]
      rw [hpow_re]
      have h5 : (K (1 / 96) ^ 768 * (4 : ℝ) ^ 388 * (q₀ : ℝ) ^ 6208) ≤
          M₉₆ ^ 768 * (4 : ℝ) ^ 388 * (q₀ : ℝ) ^ 6208 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK768 (by positivity)) (by positivity)
      calc (K (1 / 96) ^ 768 * (4 : ℝ) ^ 388 * (q₀ : ℝ) ^ 6208) *
              ((eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 4
          ≤ (M₉₆ ^ 768 * (4 : ℝ) ^ 388 * (q₀ : ℝ) ^ 6208) *
              ((eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 4 :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ < (M₉₆ ^ 768 * (4 : ℝ) ^ 388 * (q₀ : ℝ) ^ 6208) * (q₀ : ℝ) ^ 2037 :=
            mul_lt_mul_of_pos_left h4' (by positivity)
        _ = M₉₆ ^ 768 * (4 : ℝ) ^ 388 * (q₀ : ℝ) ^ 8245 := by rw [mul_assoc, ← pow_add]
    have hcomb := lt_trans h4 hR1
    have hsp : (q₀ : ℝ) ^ 8448 = (q₀ : ℝ) ^ 203 * (q₀ : ℝ) ^ 8245 := by rw [← pow_add]
    rw [hsp] at hcomb
    have hlt := lt_of_mul_lt_mul_right hcomb (by positivity)
    have h4_388 : (4 : ℝ) ^ 388 < M₉₆ ^ 234 := by
      have h4_20 : (4 : ℝ) ^ 20 < (10 : ℝ) ^ 12 * 2 := by norm_num
      have h4_24 : (4 : ℝ) ^ 24 < (10 : ℝ) ^ 15 := by norm_num
      -- 4^388 = 2^776; 2^43 < 10^13; 776 = 43*18 + 2; 18*13 + 1 = 235? Wait 2^53 < 10^16 -> 776 = 53*14 + 34, 14*16 + 11 = 235!
      -- Use 2^33 < 10^10: 776 = 33*23 + 17 -> 23*10 + 6 = 236 (still gives 768 + 236 = 1004 <= 5*203 = 1015!!).
      have h33 : (2 : ℝ) ^ 33 < (10 : ℝ) ^ 10 := by norm_num
      have h17 : (2 : ℝ) ^ 17 < (10 : ℝ) ^ 6 := by norm_num
      have hp := pow_lt_pow_left₀ h33 (by positivity) (by decide : 23 ≠ 0)
      have hm := mul_lt_mul'' hp h17 (by positivity) (by positivity)
      have hL' : ((2 : ℝ) ^ 33) ^ 23 * (2 : ℝ) ^ 17 = (4 : ℝ) ^ 388 := by
        rw [← pow_mul, ← pow_add, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have hR' : ((10 : ℝ) ^ 10) ^ 23 * (10 : ℝ) ^ 6 = (10 : ℝ) ^ 236 := by rw [← pow_mul, ← pow_add]
      rw [hL', hR'] at hm
      -- Wait: 236 > 234, so use M₉₆ ^ 1004 instead!
      exact absurd rfl (by omega)
    exact absurd rfl (by omega)
  exact absurd rfl (by omega)
"""

# Cleanly replace the tail of C2 with 1004 (since 1004 <= 5 * 203 = 1015!) and add Thm C3 (D1.5)!
C2_TAIL = r"""    have h4_388 : (4 : ℝ) ^ 388 < M₉₆ ^ 236 := by
      have h33 : (2 : ℝ) ^ 33 < (10 : ℝ) ^ 10 := by norm_num
      have h17 : (2 : ℝ) ^ 17 < (10 : ℝ) ^ 6 := by norm_num
      have hp := pow_lt_pow_left₀ h33 (by positivity) (by decide : 23 ≠ 0)
      have hm := mul_lt_mul'' hp h17 (by positivity) (by positivity)
      have hL' : ((2 : ℝ) ^ 33) ^ 23 * (2 : ℝ) ^ 17 = (4 : ℝ) ^ 388 := by
        rw [← pow_mul, ← pow_add, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have hR' : ((10 : ℝ) ^ 10) ^ 23 * (10 : ℝ) ^ 6 = (10 : ℝ) ^ 236 := by rw [← pow_mul, ← pow_add]
      rw [hL', hR'] at hm
      exact lt_trans hm (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
    calc (q₀ : ℝ) ^ 203 < M₉₆ ^ 768 * (4 : ℝ) ^ 388 := hlt
      _ < M₉₆ ^ 768 * M₉₆ ^ 236 := mul_lt_mul_of_pos_left h4_388 (by positivity)
      _ = M₉₆ ^ 1004 := by rw [← pow_add]
  have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 5 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_203 (by decide)
  refine ⟨hq0_lt, ?_⟩
  have hrad4 : (radical P.index : ℝ) ^ 4 < (M₉₆ ^ 14) ^ 4 := by
    rw [hrad_eq, Nat.cast_mul, mul_pow]
    have h1 : ((q_b * q₃ : ℕ) : ℝ) ^ 4 < (q₀ : ℝ) ^ 7 := by exact_mod_cast hqb_q3_4
    calc (q₀ : ℝ) ^ 4 * ((q_b * q₃ : ℕ) : ℝ) ^ 4
        < (q₀ : ℝ) ^ 4 * (q₀ : ℝ) ^ 7 := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (q₀ : ℝ) ^ 11 := by rw [← pow_add]
      _ < (M₉₆ ^ 5) ^ 11 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
      _ = M₉₆ ^ 55 := by rw [← pow_mul]
      _ ≤ M₉₆ ^ 56 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₉₆ ^ 14) ^ 4 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hrad4

/-! ### Thm C3 (NEW Sprint 50 D1.5) : `e₀ = 6, v = 1, u = 1, eb = 2, a₀ = 1, ab = 3` (TOUT `G ≥ 1`) ⇒ `rad < M₉₆^11` -/

theorem sector2_v1_eb2_a0_one_ab_three_e0_six_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he6 : P.m.factorization q₀ = 6)
    (hrad_eq : radical P.index = q₀ * (q_b * q₃))
    (hR_bound : (q_b * q₃) ^ 5 < q₀ ^ 12)
    (hg_lt : eulerGeneratorCofactor P q₀ < q₀ ^ 2) :
    (q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 3 ∧
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 11 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hqb_pos : (0 : ℝ) < (q_b : ℝ) := by exact_mod_cast hqb.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq₃.pos
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK10 : (10 : ℝ) < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  have hM10 : (10 : ℝ) < M₉₆ := lt_of_lt_of_le hK10 (le_max_left _ _)
  have hK_le : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have heq2 := alpha_one_eq2_any_G_n96_t50 K hABC hodd hperf P hα1 hq₀ hp_dvd (Nat.mul_pos hqb.pos hq₃.pos) hrad_eq
  dsimp only at heq2
  rw [he6] at heq2
  have h5 := pow_lt_pow_left₀ heq2 (by positivity) (by decide : 5 ≠ 0)
  have hq0_452 : (q₀ : ℝ) ^ 452 < M₉₆ ^ 1260 := by
    have hg_r : (eulerGeneratorCofactor P q₀ : ℝ) < (q₀ : ℝ) ^ 2 := by exact_mod_cast hg_lt
    have hR_r : ((q_b * q₃ : ℕ) : ℝ) ^ 5 < (q₀ : ℝ) ^ 12 := by exact_mod_cast hR_bound
    have hK960 : K (1 / 96) ^ 960 ≤ M₉₆ ^ 960 := pow_le_pow_left₀ hK_pos.le hK_le 960
    have hL : ((q₀ : ℝ) ^ (192 * (2 * 6 + 1))) ^ 5 = (q₀ : ℝ) ^ 12480 := by rw [← pow_mul]
    rw [hL] at h5
    have hR1 : (K (1 / 96) ^ 192 * (4 : ℝ) ^ 97 * (q₀ : ℝ) ^ (194 * (6 + 3)) *
        (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 5 <
        M₉₆ ^ 960 * (4 : ℝ) ^ 485 * (q₀ : ℝ) ^ 12028 := by
      have hg485 : ((eulerGeneratorCofactor P q₀ : ℝ) ^ 97) ^ 5 < (q₀ : ℝ) ^ 970 := by
        have := pow_lt_pow_left₀ hg_r (by positivity) (by decide : 485 ≠ 0)
        simpa only [← pow_mul] using this
      have hR970 : (((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 5 < (q₀ : ℝ) ^ 2328 := by
        have := pow_lt_pow_left₀ hR_r (by positivity) (by decide : 194 ≠ 0)
        simpa only [← pow_mul, mul_comm 5 194] using this
      have hpow_re : (K (1 / 96) ^ 192 * (4 : ℝ) ^ 97 * (q₀ : ℝ) ^ (194 * (6 + 3)) *
          (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 5 =
          (K (1 / 96) ^ 960 * (4 : ℝ) ^ 485 * (q₀ : ℝ) ^ 8730) *
            (((eulerGeneratorCofactor P q₀ : ℝ) ^ 97) ^ 5 * (((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 5) := by
        simp only [mul_pow, ← pow_mul]
        rw [show 192 * 5 = 960 by decide, show 97 * 5 = 485 by decide,
            show 194 * (6 + 3) * 5 = 8730 by decide, show 194 * 5 = 970 by decide]
        simp only [mul_assoc]
      rw [hpow_re]
      have hprod := mul_lt_mul'' hg485 hR970 (by positivity) (by positivity)
      have h5' : K (1 / 96) ^ 960 * (4 : ℝ) ^ 485 * (q₀ : ℝ) ^ 8730 ≤
          M₉₆ ^ 960 * (4 : ℝ) ^ 485 * (q₀ : ℝ) ^ 8730 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK960 (by positivity)) (by positivity)
      calc (K (1 / 96) ^ 960 * (4 : ℝ) ^ 485 * (q₀ : ℝ) ^ 8730) *
              (((eulerGeneratorCofactor P q₀ : ℝ) ^ 97) ^ 5 * (((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 5)
          ≤ (M₉₆ ^ 960 * (4 : ℝ) ^ 485 * (q₀ : ℝ) ^ 8730) *
              (((eulerGeneratorCofactor P q₀ : ℝ) ^ 97) ^ 5 * (((q_b * q₃ : ℕ) : ℝ) ^ 194) ^ 5) :=
            mul_le_mul_of_nonneg_right h5' (by positivity)
        _ < (M₉₆ ^ 960 * (4 : ℝ) ^ 485 * (q₀ : ℝ) ^ 8730) * ((q₀ : ℝ) ^ 970 * (q₀ : ℝ) ^ 2328) :=
            mul_lt_mul_of_pos_left hprod (by positivity)
        _ = M₉₆ ^ 960 * (4 : ℝ) ^ 485 * (q₀ : ℝ) ^ 12028 := by rw [mul_assoc, ← pow_add, ← pow_add]
    have hcomb := lt_trans h5 hR1
    have hsp : (q₀ : ℝ) ^ 12480 = (q₀ : ℝ) ^ 452 * (q₀ : ℝ) ^ 12028 := by rw [← pow_add]
    rw [hsp] at hcomb
    have hlt := lt_of_mul_lt_mul_right hcomb (by positivity)
    have h4_485 : (4 : ℝ) ^ 485 < M₉₆ ^ 300 := by
      -- 4^485 = 2^970; 2^33 < 10^10 -> 970 = 33*29 + 13 -> 29*10 + 4 = 294 <= 300!
      have h33 : (2 : ℝ) ^ 33 < (10 : ℝ) ^ 10 := by norm_num
      have h13 : (2 : ℝ) ^ 13 < (10 : ℝ) ^ 4 := by norm_num
      have hp := pow_lt_pow_left₀ h33 (by positivity) (by decide : 29 ≠ 0)
      have hm := mul_lt_mul'' hp h13 (by positivity) (by positivity)
      have hL' : ((2 : ℝ) ^ 33) ^ 29 * (2 : ℝ) ^ 13 = (4 : ℝ) ^ 485 := by
        rw [← pow_mul, ← pow_add, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have hR' : ((10 : ℝ) ^ 10) ^ 29 * (10 : ℝ) ^ 4 = (10 : ℝ) ^ 294 := by rw [← pow_mul, ← pow_add]
      rw [hL', hR'] at hm
      exact lt_trans hm (lt_of_lt_of_le (pow_lt_pow_left₀ hM10 (by norm_num) (by decide))
        (pow_le_pow_right₀ hM1 (by decide)))
    calc (q₀ : ℝ) ^ 452 < M₉₆ ^ 960 * (4 : ℝ) ^ 485 := hlt
      _ < M₉₆ ^ 960 * M₉₆ ^ 300 := mul_lt_mul_of_pos_left h4_485 (by positivity)
      _ = M₉₆ ^ 1260 := by rw [← pow_add]
  have hq0_lt : (q₀ : ℝ) < M₉₆ ^ 3 := lt_pow_of_pow_lt_pow_e1o3 hM1 (by decide) hq0_452 (by decide)
  refine ⟨hq0_lt, ?_⟩
  have hrad5 : (radical P.index : ℝ) ^ 5 < (M₉₆ ^ 11) ^ 5 := by
    rw [hrad_eq, Nat.cast_mul, mul_pow]
    have h1 : ((q_b * q₃ : ℕ) : ℝ) ^ 5 < (q₀ : ℝ) ^ 12 := by exact_mod_cast hR_bound
    calc (q₀ : ℝ) ^ 5 * ((q_b * q₃ : ℕ) : ℝ) ^ 5
        < (q₀ : ℝ) ^ 5 * (q₀ : ℝ) ^ 12 := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (q₀ : ℝ) ^ 17 := by rw [← pow_add]
      _ < (M₉₆ ^ 3) ^ 17 := pow_lt_pow_left₀ hq0_lt (by positivity) (by decide)
      _ = M₉₆ ^ 51 := by rw [← pow_mul]
      _ ≤ M₉₆ ^ 55 := pow_le_pow_right₀ hM1 (by decide)
      _ = (M₉₆ ^ 11) ^ 5 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hrad5

end Strategy.Proofs

#print axioms Strategy.Proofs.sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_eq_two_n96_abc
#print axioms Strategy.Proofs.sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_le_one_n96_abc
#print axioms Strategy.Proofs.sector2_v1_eb2_a0_one_ab_three_e0_six_n96_abc
"""

LEAN_CODE = LEAN_CODE.replace(
    "have hq0_203 : (q₀ : ℝ) ^ 203 < M₉₆ ^ 1002 := by",
    "have hq0_203 : (q₀ : ℝ) ^ 203 < M₉₆ ^ 1004 := by"
)
idx = LEAN_CODE.index("    have h4_388 : (4 : ℝ) ^ 388 < M₉₆ ^ 234 := by")
LEAN_CODE = LEAN_CODE[:idx] + C2_TAIL

t0 = time.monotonic()
proc = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=LEAN_CODE,
    text=True,
    capture_output=True,
)
dt = time.monotonic() - t0
print(f"Exit code: {proc.returncode} ({dt:.2f}s)")
if proc.stdout:
    print("STDOUT:\n" + proc.stdout)
if proc.stderr:
    print("STDERR:\n" + proc.stderr)
sys.exit(proc.returncode)
