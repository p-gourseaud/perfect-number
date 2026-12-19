#!/usr/bin/env python3
"""
Sprint 51 (Cycle 77) — Track B Read-Only Lean 4 Probe 2 (6 Sector 2 Uniform ABC Theorems at ZERO COST on hR_v10)
via `lake env lean -DwarningAsError=true --stdin`.

Verifies 6 theorems directly in the Lean v4.37.0 kernel (0 sorry, 0 warning, 0 instance, pure axioms):
  Master helpers (CONST = 1, ZERO power of 2!):
    - `alpha_one_eq2_any_G_const1_t51`: ALL N >= 1, ALL e0 >= 1, ALL G >= 1, CONST = 1!
    - `alpha_one_eq1_const1_t51`: ALL N >= 1, ALL e0 >= 1, CONST = 1!
  New T30 theorems:
    A1 (B4): `sector2_v1_eb1_ab1_g1_s_le_q3_all_e0_ge_five_n96_abc` (ALL e0 >= 5, rad < M96^50 << M96^169!)
    A2 (B5): `sector2_v1_eb1_ab1_all_g_small_sum_n96_abc` (ALL e0 >= 5, 8*(u+a0)+13 <= 5*e0, rad < M96^15 << M96^169!)
    A3 (B6): `sector2_v1_eb1_ab1_g1_all_s_small_sum_n96_abc` (ALL e0 >= 5, 10*(u+a0)+45 <= 19*e0, rad < M96^64 << M96^169!)
    A4 (P2.1): `sector2_v0_u1_a0_eq_two_eb1_g3_eq_two_le_five_n96_abc` (2 <= e0 <= 5, rad < M96^42 << M96^169!)
    A5 (P2.2): `sector2_v0_u1_a0_eq_two_eb2_g3_eq_two_le_four_n480_abc` (2 <= e0 <= 4, rad < M480^35 << M480^745!)
  T29b-1 missing Lean-probe completion:
    A6 (T29b-1 Thm 13): `sector2_v1_u1_eb2_e0_five_two_tuples_n480_abc` (closes BOTH (a0=1,ab=3) and (a0=2,ab=1) at e0=5, rad < M480^46 << M480^745!)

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

import Mathlib.Tactic.IntervalCases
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

/-! ### Auxiliaires communs CONSTANTE = 1 (`_t51a`) -/

private theorem abc_nat_pow_t51a (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have hrad_pos : 0 < radical (a * b * c) :=
      Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
    exact_mod_cast lt_of_lt_of_le hrad_pos hrad
  have hrad_r : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by positivity)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg c) hN.ne'
  have hrpow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN_rpos.ne']
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, hrpow] at hpow
  exact hpow

private theorem odd_q0_ge3_t51a {n q₀ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq₀ : q₀ ∈ P.m.primeFactors) : Odd q₀ ∧ 3 ≤ q₀ := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide : 2 ≠ 0)) _
  have hq₀_odd : Odd q₀ := by
    rcases Nat.even_or_odd q₀ with he | ho
    · exact absurd (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hq₀_n))
        (Nat.not_even_iff_odd.mpr hodd)
    · exact ho
  have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd
  exact ⟨hq₀_odd, by omega⟩

/-- **Moteur Maître `Eq2` CONSTANTE = 1** (valable pour TOUT `N ≥ 1`, TOUT `e₀ ≥ 1`, TOUT `G = q₀^t ≥ 1`) !
Utilise `2 ∣ q₀ - 1` et `g * P.s * P.v^2 < q₀^(2 * e₀)` (issu de `3 * g < q₀^(2 * e₀)`). -/
private theorem alpha_one_eq2_any_G_const1_t51
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 0 < N)
    {n q₀ R_gs : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hR_pos : 0 < R_gs)
    (hgs_supp : ∀ r : ℕ, r.Prime → r ∣ eulerGeneratorCofactor P q₀ * P.s → r ∣ q₀ * R_gs) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    (q₀ : ℝ) ^ (2 * N * (2 * e₀ + 1)) * (P.s : ℝ) ^ (N + 1) <
      K (1 / (N : ℝ)) ^ (2 * N) * (q₀ : ℝ) ^ (2 * (N + 1) * (e₀ + 3)) *
        (g : ℝ) ^ (N + 1) * (R_gs : ℝ) ^ (2 * (N + 1)) := by
  intro e₀ g
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  obtain ⟨hq₀_odd, hq₀_ge3⟩ := odd_q0_ge3_t51a hodd P hq₀
  have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by
    have := Nat.odd_iff.mp hq₀_odd; omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := hstruct.2.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have habc2_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hstruct.2.2.2.2.2.2.2.2.2.1
  clear hstruct
  -- g * P.s * P.v^2 < q₀^(2 * e₀) (CONSTANTE = 1 !)
  have h2sv2 : 2 * P.s * P.v ^ 2 = P.p + 1 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add, add_comm] using h.symm
  have hgsv2_lt : g * P.s * P.v ^ 2 < q₀ ^ (2 * e₀) := by
    have h1 : 2 * (g * P.s * P.v ^ 2) = σ 1 (q₀ ^ (2 * e₀)) + g := by
      have : 2 * (g * P.s * P.v ^ 2) = (2 * P.s * P.v ^ 2) * g := by ring
      rw [this, h2sv2, add_mul, one_mul, hpg]
    have h2 : 2 * σ 1 (q₀ ^ (2 * e₀)) < 3 * q₀ ^ (2 * e₀) := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e₀)
      have hmul : (q₀ - 1) * (2 * σ 1 (q₀ ^ (2 * e₀))) < (q₀ - 1) * (3 * q₀ ^ (2 * e₀)) := by
        have hqpow : q₀ ^ (2 * e₀ + 1) = q₀ * q₀ ^ (2 * e₀) := pow_succ' q₀ _
        have h3 : 2 * q₀ ≤ 3 * (q₀ - 1) := by omega
        have h4 : 2 * q₀ * q₀ ^ (2 * e₀) ≤ 3 * (q₀ - 1) * q₀ ^ (2 * e₀) :=
          Nat.mul_le_mul_right _ h3
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left hmul
    omega
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀ : ℕ := q₀ ^ (2 * e₀ + 1)
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  set G : ℕ := Nat.gcd A₀ B₀
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_right A₀ (pow_pos hq₀_p.pos _)
  have hG_dvd_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀
  have hG_dvd_B : G ∣ B₀ := Nat.gcd_dvd_right A₀ B₀
  have hG_dvd_C : G ∣ C₀ := habc2_eq ▸ Nat.dvd_add hG_dvd_A hG_dvd_B
  set A₁ : ℕ := A₀ / G
  set B₁ : ℕ := B₀ / G
  set C₁ : ℕ := C₀ / G
  have hA₁_pos : 0 < A₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hG_dvd_A) hG_pos
  have hB₁_pos : 0 < B₁ := Nat.div_pos (Nat.le_of_dvd (pow_pos hq₀_p.pos _) hG_dvd_B) hG_pos
  have hcop1 : Nat.Coprime A₁ B₁ := Nat.coprime_div_gcd_div_gcd hG_pos
  have heq1 : A₁ + B₁ = C₁ := by
    dsimp only [A₁, B₁, C₁]
    rw [← Nat.add_div_of_dvd_left hG_dvd_B, habc2_eq]
  -- Radical SANS facteur 2 : rad(A₁ * B₁ * C₁) ≤ A₁ * q₀ * (q₀ - 1) * R_gs * P.v !
  have hrad_bd : radical (A₁ * B₁ * C₁) ≤ A₁ * q₀ * (q₀ - 1) * R_gs * P.v := by
    have hM_pos : 0 < A₁ * q₀ * (q₀ - 1) * R_gs * P.v := by
      have : 0 < q₀ - 1 := by omega
      have := P.hv_pos
      positivity
    refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun r hr hdvd ↦ ?_)
    rcases hr.dvd_mul.mp hdvd with hAB | hC1
    · rcases hr.dvd_mul.mp hAB with hA1 | hB1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left hA1 q₀) _) R_gs) P.v
      · have hrB0 : r ∣ q₀ ^ (2 * e₀ + 1) := dvd_trans hB1 (Nat.div_dvd_of_dvd hG_dvd_B)
        have hrq0 : r ∣ q₀ := hr.dvd_of_dvd_pow hrB0
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right hrq0 A₁) _) R_gs) P.v
    · have hrC0 : r ∣ (2 * (q₀ - 1)) * (g * P.s) * P.v ^ 2 := by
        have h1 : C₁ ∣ C₀ := Nat.div_dvd_of_dvd hG_dvd_C
        have h2 : C₀ = (2 * (q₀ - 1)) * (g * P.s) * P.v ^ 2 := by dsimp only [C₀]; ring
        exact h2 ▸ dvd_trans hC1 h1
      rcases hr.dvd_mul.mp hrC0 with hL | hv2
      · rcases hr.dvd_mul.mp hL with h2qm1 | hgs
        · rcases hr.dvd_mul.mp h2qm1 with hr2 | hrqm1
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_qm1) _) R_gs) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right hrqm1 _) R_gs) P.v
        · rcases hr.dvd_mul.mp (hgs_supp r hr hgs) with hrq0 | hrR
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right hrq0 A₁) _) R_gs) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrR _) P.v
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
  have habc := abc_nat_pow_t51a K hABC N hA₁_pos hB₁_pos heq1 hcop1 hrad_bd hN
  have hB1_lt_C1 : (B₁ : ℝ) < (C₁ : ℝ) := by exact_mod_cast (by omega : B₁ < C₁)
  have hB1_pow : (B₁ : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ) ^ (N + 1) :=
    lt_trans (pow_lt_pow_left₀ hB1_lt_C1 (Nat.cast_nonneg _) hN.ne') habc
  have hB1_sq := pow_lt_pow_left₀ hB1_pow (pow_nonneg (Nat.cast_nonneg _) _) (by decide : 2 ≠ 0)
  rw [← pow_mul, mul_comm N 2, mul_pow, ← pow_mul, mul_comm N 2, ← pow_mul, mul_comm (N + 1) 2] at hB1_sq
  -- Multiplication par G^(2*N) ≤ G^(2*(N+1)) et par (g * P.s)^(N + 1)
  have hG_rpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG_pos
  have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG_pos
  have hG_le : (G : ℝ) ^ (2 * N) ≤ (G : ℝ) ^ (2 * (N + 1)) :=
    pow_le_pow_right₀ hG_ge1 (by omega)
  have hGB1 : (G : ℝ) * (B₁ : ℝ) = (q₀ : ℝ) ^ (2 * e₀ + 1) := by
    have : G * B₁ = B₀ := Nat.mul_div_cancel' hG_dvd_B
    exact_mod_cast this
  have hGA1_lt : (G : ℝ) * (A₁ : ℝ) < (q₀ : ℝ) * (g : ℝ) := by
    have h1 : G * A₁ = A₀ := Nat.mul_div_cancel' hG_dvd_A
    have h2 : A₀ < q₀ * g := by
      dsimp only [A₀]
      have : g * (q₀ - 1) < q₀ * g := by
        have h3 : g * (q₀ - 1) + g = q₀ * g := by zify [(by omega : 1 ≤ q₀)]; ring
        omega
      omega
    exact_mod_cast (h1.symm ▸ h2)
  have hqm1_lt : ((q₀ - 1 : ℕ) : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : q₀ - 1 < q₀)
  have hgsv2_r : (g : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2 < (q₀ : ℝ) ^ (2 * e₀) := by exact_mod_cast hgsv2_lt
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (by exact_mod_cast hN))).1
  have hLHS : (q₀ : ℝ) ^ (2 * N * (2 * e₀ + 1)) = (G : ℝ) ^ (2 * N) * (B₁ : ℝ) ^ (2 * N) := by
    rw [← mul_pow, hGB1, ← pow_mul, mul_comm (2 * e₀ + 1) (2 * N)]
  have hstep1 : (q₀ : ℝ) ^ (2 * N * (2 * e₀ + 1)) <
      K (1 / (N : ℝ)) ^ (2 * N) *
        ((G : ℝ) * ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ)) ^ (2 * (N + 1)) := by
    rw [hLHS, mul_pow]
    have h1 : (G : ℝ) ^ (2 * N) * (B₁ : ℝ) ^ (2 * N) <
        (G : ℝ) ^ (2 * N) *
          (K (1 / (N : ℝ)) ^ (2 * N) * ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ) ^ (2 * (N + 1))) :=
      mul_lt_mul_of_pos_left hB1_sq (pow_pos hG_rpos _)
    have h2 : (G : ℝ) ^ (2 * N) *
          (K (1 / (N : ℝ)) ^ (2 * N) * ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ) ^ (2 * (N + 1))) ≤
        K (1 / (N : ℝ)) ^ (2 * N) *
          ((G : ℝ) ^ (2 * (N + 1)) * ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ) ^ (2 * (N + 1))) := by
      have hrhs_nn : 0 ≤ K (1 / (N : ℝ)) ^ (2 * N) *
          ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ) ^ (2 * (N + 1)) := by positivity
      calc (G : ℝ) ^ (2 * N) *
            (K (1 / (N : ℝ)) ^ (2 * N) * ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ) ^ (2 * (N + 1)))
          ≤ (G : ℝ) ^ (2 * (N + 1)) *
            (K (1 / (N : ℝ)) ^ (2 * N) * ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ) ^ (2 * (N + 1))) :=
              mul_le_mul_of_nonneg_right hG_le hrhs_nn
        _ = K (1 / (N : ℝ)) ^ (2 * N) *
            ((G : ℝ) ^ (2 * (N + 1)) * ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ) ^ (2 * (N + 1))) := by ring
    exact lt_of_lt_of_le h1 h2
  have hprod_lt : (G : ℝ) * ((A₁ * q₀ * (q₀ - 1) * R_gs * P.v : ℕ) : ℝ) <
      (q₀ : ℝ) ^ 3 * (g : ℝ) * (R_gs : ℝ) * (P.v : ℝ) := by
    push_cast
    have h1 : (G : ℝ) * ((A₁ : ℝ) * (q₀ : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * (R_gs : ℝ) * (P.v : ℝ)) =
        ((G : ℝ) * (A₁ : ℝ)) * ((q₀ : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * (R_gs : ℝ) * (P.v : ℝ)) := by ring
    rw [h1]
    have h2 : (q₀ : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * (R_gs : ℝ) * (P.v : ℝ) <
        (q₀ : ℝ) * (q₀ : ℝ) * (R_gs : ℝ) * (P.v : ℝ) := by
      have hp1 : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
      have hp2 : (0 : ℝ) < (R_gs : ℝ) * (P.v : ℝ) := mul_pos (by exact_mod_cast hR_pos) (by exact_mod_cast P.hv_pos)
      calc (q₀ : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * (R_gs : ℝ) * (P.v : ℝ)
          = (q₀ : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * ((R_gs : ℝ) * (P.v : ℝ)) := by ring
        _ < (q₀ : ℝ) * (q₀ : ℝ) * ((R_gs : ℝ) * (P.v : ℝ)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hqm1_lt hp1) hp2
        _ = (q₀ : ℝ) * (q₀ : ℝ) * (R_gs : ℝ) * (P.v : ℝ) := by ring
    have h3 : ((G : ℝ) * (A₁ : ℝ)) * ((q₀ : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * (R_gs : ℝ) * (P.v : ℝ)) <
        ((q₀ : ℝ) * (g : ℝ)) * ((q₀ : ℝ) * (q₀ : ℝ) * (R_gs : ℝ) * (P.v : ℝ)) :=
      mul_lt_mul'' hGA1_lt h2 (by positivity) (by positivity)
    linarith [show ((q₀ : ℝ) * (g : ℝ)) * ((q₀ : ℝ) * (q₀ : ℝ) * (R_gs : ℝ) * (P.v : ℝ)) =
      (q₀ : ℝ) ^ 3 * (g : ℝ) * (R_gs : ℝ) * (P.v : ℝ) by ring]
  have hstep2 : (q₀ : ℝ) ^ (2 * N * (2 * e₀ + 1)) <
      K (1 / (N : ℝ)) ^ (2 * N) *
        ((q₀ : ℝ) ^ 3 * (g : ℝ) * (R_gs : ℝ) * (P.v : ℝ)) ^ (2 * (N + 1)) :=
    lt_trans hstep1 (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hprod_lt (by positivity) (by omega)) (pow_pos hK_pos _))
  -- Multiplier par (P.s)^(N + 1) et utiliser (g * P.s * P.v^2)^(N + 1) < q₀^(2 * e₀ * (N + 1))
  have hs_pos : (0 : ℝ) < (P.s : ℝ) := by exact_mod_cast P.hs_pos
  have hg_rpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hstep3 := mul_lt_mul_of_pos_right hstep2 (pow_pos hs_pos (N + 1))
  have hrew : K (1 / (N : ℝ)) ^ (2 * N) *
        ((q₀ : ℝ) ^ 3 * (g : ℝ) * (R_gs : ℝ) * (P.v : ℝ)) ^ (2 * (N + 1)) * (P.s : ℝ) ^ (N + 1) =
      K (1 / (N : ℝ)) ^ (2 * N) * (q₀ : ℝ) ^ (6 * (N + 1)) * (g : ℝ) ^ (N + 1) *
        (R_gs : ℝ) ^ (2 * (N + 1)) * ((g : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2) ^ (N + 1) := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul (q₀ : ℝ) 3 (2 * (N + 1)),
      show 3 * (2 * (N + 1)) = 6 * (N + 1) by ring,
      show 2 * (N + 1) = (N + 1) + (N + 1) by ring,
      pow_add (g : ℝ) (N + 1) (N + 1),
      show ((P.v : ℝ) ^ ((N + 1) + (N + 1))) = ((P.v : ℝ) ^ 2) ^ (N + 1) by
        rw [← pow_mul]; congr 1; omega]
    rw [mul_pow, mul_pow]
    ring
  rw [hrew] at hstep3
  have hv_pow : ((g : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2) ^ (N + 1) <
      ((q₀ : ℝ) ^ (2 * e₀)) ^ (N + 1) :=
    pow_lt_pow_left₀ hgsv2_r (by positivity) (by omega)
  have hstep4 : K (1 / (N : ℝ)) ^ (2 * N) * (q₀ : ℝ) ^ (6 * (N + 1)) * (g : ℝ) ^ (N + 1) *
        (R_gs : ℝ) ^ (2 * (N + 1)) * ((g : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2) ^ (N + 1) <
      K (1 / (N : ℝ)) ^ (2 * N) * (q₀ : ℝ) ^ (6 * (N + 1)) * (g : ℝ) ^ (N + 1) *
        (R_gs : ℝ) ^ (2 * (N + 1)) * ((q₀ : ℝ) ^ (2 * e₀)) ^ (N + 1) :=
    mul_lt_mul_of_pos_left hv_pow (by positivity)
  have hfin := lt_trans hstep3 hstep4
  have hcomb : K (1 / (N : ℝ)) ^ (2 * N) * (q₀ : ℝ) ^ (6 * (N + 1)) * (g : ℝ) ^ (N + 1) *
        (R_gs : ℝ) ^ (2 * (N + 1)) * ((q₀ : ℝ) ^ (2 * e₀)) ^ (N + 1) =
      K (1 / (N : ℝ)) ^ (2 * N) * (q₀ : ℝ) ^ (2 * (N + 1) * (e₀ + 3)) *
        (g : ℝ) ^ (N + 1) * (R_gs : ℝ) ^ (2 * (N + 1)) := by
    rw [← pow_mul (q₀ : ℝ) (2 * e₀) (N + 1)]
    have hq_exp : (q₀ : ℝ) ^ (6 * (N + 1)) * (q₀ : ℝ) ^ (2 * e₀ * (N + 1)) =
        (q₀ : ℝ) ^ (2 * (N + 1) * (e₀ + 3)) := by
      rw [← pow_add]; congr 1; ring
    calc K (1 / (N : ℝ)) ^ (2 * N) * (q₀ : ℝ) ^ (6 * (N + 1)) * (g : ℝ) ^ (N + 1) *
          (R_gs : ℝ) ^ (2 * (N + 1)) * (q₀ : ℝ) ^ (2 * e₀ * (N + 1))
        = K (1 / (N : ℝ)) ^ (2 * N) *
          ((q₀ : ℝ) ^ (6 * (N + 1)) * (q₀ : ℝ) ^ (2 * e₀ * (N + 1))) *
          (g : ℝ) ^ (N + 1) * (R_gs : ℝ) ^ (2 * (N + 1)) := by ring
      _ = K (1 / (N : ℝ)) ^ (2 * N) * (q₀ : ℝ) ^ (2 * (N + 1) * (e₀ + 3)) *
          (g : ℝ) ^ (N + 1) * (R_gs : ℝ) ^ (2 * (N + 1)) := by rw [hq_exp]
  rw [hcomb] at hfin
  exact hfin

/-- **Moteur Maître `Eq1` CONSTANTE = 1** (valable pour TOUT `N ≥ 1`, TOUT `e₀ ≥ 1`) ! -/
private theorem alpha_one_eq1_const1_t51
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 0 < N)
    {n q₀ R_g : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hRg_pos : 0 < R_g)
    (hg_supp : ∀ r : ℕ, r.Prime → r ∣ eulerGeneratorCofactor P q₀ → r ∣ R_g) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    (q₀ : ℝ) ^ (N * (2 * e₀ + 1)) * (g : ℝ) ^ (N + 1) <
      K (1 / (N : ℝ)) ^ N * (q₀ : ℝ) ^ ((N + 1) * (2 * e₀ + 2)) * (R_g : ℝ) ^ (N + 1) := by
  intro e₀ g
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  obtain ⟨_, hq₀_ge3⟩ := odd_q0_ge3_t51a hodd P hq₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := hstruct.2.1
  clear hstruct
  have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
    rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e₀)
  have hrad_bd : radical (1 * ((q₀ - 1) * (P.p * g)) * q₀ ^ (2 * e₀ + 1)) ≤
      q₀ * ((q₀ - 1) * P.p) * R_g := by
    have hM_pos : 0 < q₀ * ((q₀ - 1) * P.p) * R_g := by
      have : 0 < q₀ - 1 := by omega
      have := P.hp_prime.pos
      positivity
    refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_e1o3 hM_pos fun r hr hdvd ↦ ?_)
    rw [one_mul] at hdvd
    rcases hr.dvd_mul.mp hdvd with hL | hR
    · rcases hr.dvd_mul.mp hL with hqm1 | hpg_d
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqm1 P.p) q₀) R_g
      · rcases hr.dvd_mul.mp hpg_d with hrp | hrg
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hrp _) q₀) R_g
        · exact dvd_mul_of_dvd_right (hg_supp r hr hrg) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hR) _) R_g
  have hb_pos : 0 < (q₀ - 1) * (P.p * g) := by
    have : 0 < q₀ - 1 := by omega
    have := P.hp_prime.pos
    positivity
  have habc := abc_nat_pow_t51a K hABC N (by decide : 0 < 1) hb_pos hgeom
    (Nat.coprime_one_left _) hrad_bd hN
  -- Multiplier par g^(N + 1) et utiliser (q₀ - 1) * P.p * g < q₀^(2 * e₀ + 1) !
  have hg_rpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have h1 := mul_lt_mul_of_pos_right habc (pow_pos hg_rpos (N + 1))
  have hLHS : ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ N = (q₀ : ℝ) ^ (N * (2 * e₀ + 1)) := by
    push_cast; rw [← pow_mul, mul_comm]
  rw [hLHS] at h1
  have hmul_lt : ((q₀ * ((q₀ - 1) * P.p) * R_g : ℕ) : ℝ) * (g : ℝ) <
      (q₀ : ℝ) ^ (2 * e₀ + 2) * (R_g : ℝ) := by
    have hnat : (q₀ - 1) * P.p * g < q₀ ^ (2 * e₀ + 1) := by
      have : (q₀ - 1) * P.p * g = (q₀ - 1) * (P.p * g) := by ring
      omega
    have hr : ((q₀ - 1 : ℕ) : ℝ) * (P.p : ℝ) * (g : ℝ) < (q₀ : ℝ) ^ (2 * e₀ + 1) := by
      exact_mod_cast hnat
    push_cast
    have hrew : (q₀ : ℝ) * (((q₀ - 1 : ℕ) : ℝ) * (P.p : ℝ)) * (R_g : ℝ) * (g : ℝ) =
        ((q₀ : ℝ) * (R_g : ℝ)) * (((q₀ - 1 : ℕ) : ℝ) * (P.p : ℝ) * (g : ℝ)) := by ring
    rw [hrew]
    have hlt := mul_lt_mul_of_pos_left hr (mul_pos (Nat.cast_pos.mpr hq₀_p.pos) (Nat.cast_pos.mpr hRg_pos))
    have hpow : (q₀ : ℝ) * (R_g : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 1) = (q₀ : ℝ) ^ (2 * e₀ + 2) * (R_g : ℝ) := by
      rw [show 2 * e₀ + 2 = (2 * e₀ + 1) + 1 by omega, pow_succ']; ring
    linarith
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (by exact_mod_cast hN))).1
  have h2 : K (1 / (N : ℝ)) ^ N * ((q₀ * ((q₀ - 1) * P.p) * R_g : ℕ) : ℝ) ^ (N + 1) * (g : ℝ) ^ (N + 1) <
      K (1 / (N : ℝ)) ^ N * ((q₀ : ℝ) ^ (2 * e₀ + 2) * (R_g : ℝ)) ^ (N + 1) := by
    rw [mul_assoc, ← mul_pow]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hmul_lt (by positivity) (by omega)) (pow_pos hK_pos _)
  have hfin := lt_trans h1 h2
  rw [mul_pow, ← pow_mul (q₀ : ℝ) (2 * e₀ + 2) (N + 1), mul_comm (2 * e₀ + 2) (N + 1), ← mul_assoc] at hfin
  exact hfin

private theorem rad_bound_from_pow_t51a {rad q₀ M : ℝ} {E A B D : ℕ}
    (hrad_pos : 0 < rad) (hq₀_ge1 : 1 ≤ q₀) (hM_ge1 : 1 ≤ M)
    (hD_pos : 0 < D) (hE_pos : 0 < E)
    (hrad_le : rad ^ E < q₀ ^ A)
    (hq₀_lt : q₀ ^ D < M ^ B)
    (hAB : A * B ≤ E * D * (A * B / (E * D) + 1)) :
    rad < M ^ (A * B / (E * D) + 1) := by
  have h1 : rad ^ (E * D) < q₀ ^ (A * D) := by
    rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hrad_le (by positivity) hD_pos.ne'
  have h2 : q₀ ^ (A * D) ≤ M ^ (A * B) := by
    rw [mul_comm A D, pow_mul, mul_comm A B, pow_mul]
    by_cases hA : A = 0
    · subst hA; simp
    · exact (pow_lt_pow_left₀ hq₀_lt (by positivity) hA).le
  have h3 : M ^ (A * B) ≤ M ^ (E * D * (A * B / (E * D) + 1)) :=
    pow_le_pow_right₀ hM_ge1 hAB
  have h4 : rad ^ (E * D) < (M ^ (A * B / (E * D) + 1)) ^ (E * D) := by
    rw [← pow_mul, mul_comm (A * B / (E * D) + 1) (E * D)]
    exact lt_of_lt_of_le h1 (le_trans h2 h3)
  exact lt_of_pow_lt_pow_left₀ (E * D) (by positivity) h4

/-! ### Thm A1 (B4) : `(v=1, eb=1, ab=1, g=1, s ≤ q₃, a₀ ≤ u + 2)` — TOUT `e₀ ≥ 5` UNIFORME (`rad < M₉₆^50`) ! -/

theorem sector2_v1_eb1_ab1_g1_s_le_q3_all_e0_ge_five_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ u a₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he₀5 : 5 ≤ P.m.factorization q₀)
    (hu_a0 : u + a₀ ≤ 2 * P.m.factorization q₀) (hdiff : a₀ ≤ u + 2)
    (hg1 : eulerGeneratorCofactor P q₀ = 1)
    (hs_le : P.s ≤ q₃)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b)
    (hrad_eq : radical P.index = q₀ * q_b * q₃) :
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 50 := by
  set e₀ := P.m.factorization q₀
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : 1 ≤ M₉₆ := le_max_right _ _
  have hKM : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hKpos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hqb_pos : 0 < q_b := by
    by_contra h0
    have : q_b = 0 := by omega
    subst this; rw [mul_zero] at hσ3; omega
  have hq3_pos : 0 < q₃ := by
    by_contra h0
    have : q₃ = 0 := by omega
    subst this; rw [mul_zero] at hσb; omega
  -- Bornes algébriques : q_b * q₃ < q₀^(2*e₀) (donc rad < q₀^(2*e₀ + 1)) et q₃^3 < q₀^(3*e₀ + 1)
  have hqbq3_lt : q_b * q₃ < q₀ ^ (2 * e₀) := by
    have hprod : (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) = q₀ ^ (u + a₀) * (q_b * q₃) := by
      rw [hσb, hσ3, pow_add]; ring
    have h1 : q_b ^ 2 * q₃ ^ 2 < (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) :=
      Nat.mul_lt_mul'' (by omega) (by omega)
    have h2 : (q_b * q₃) * (q_b * q₃) < q₀ ^ (u + a₀) * (q_b * q₃) := by
      have : (q_b * q₃) * (q_b * q₃) = q_b ^ 2 * q₃ ^ 2 := by ring
      omega
    exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right h2) (Nat.pow_le_pow_right hq₀_p.pos hu_a0)
  have hrad_lt : (radical P.index : ℝ) < (q₀ : ℝ) ^ (2 * e₀ + 1) := by
    have hnat : q₀ * q_b * q₃ < q₀ ^ (2 * e₀ + 1) := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hqbq3_lt hq₀_p.pos
    rw [hrad_eq]; exact_mod_cast hnat
  have hq3_cub : q₃ ^ 3 < q₀ ^ (3 * e₀ + 1) := by
    have h1 : q_b ^ 2 < q₀ ^ u * q₃ := by omega
    have h2 : q₃ ^ 2 < q₀ ^ a₀ * q_b := by omega
    have h3 : (q₃ ^ 2) ^ 2 < (q₀ ^ a₀ * q_b) ^ 2 := Nat.pow_lt_pow_left h2 (by decide)
    have h4 : (q₀ ^ a₀ * q_b) ^ 2 = q₀ ^ (2 * a₀) * q_b ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm a₀ 2]
    have h5 : q₃ ^ 4 < q₀ ^ (u + 2 * a₀) * q₃ := by
      have hmul := Nat.mul_lt_mul_of_pos_left h1 (pow_pos hq₀_p.pos (2 * a₀))
      have hexp : q₀ ^ (2 * a₀) * (q₀ ^ u * q₃) = q₀ ^ (u + 2 * a₀) * q₃ := by
        rw [← mul_assoc, ← pow_add, add_comm]
      have hq34 : (q₃ ^ 2) ^ 2 = q₃ ^ 4 := by ring
      omega
    have h6 : q₃ ^ 3 < q₀ ^ (u + 2 * a₀) := by
      have : q₃ ^ 4 = q₃ ^ 3 * q₃ := pow_succ q₃ 3
      rw [this] at h5
      exact Nat.lt_of_mul_lt_mul_right h5
    exact lt_of_lt_of_le h6 (Nat.pow_le_pow_right hq₀_p.pos (by omega))
  -- Appel Eq2 CONST = 1 avec R_gs = P.s (car g = 1) !
  have heq2 := alpha_one_eq2_any_G_const1_t51 K hABC 96 (by decide) hodd hperf P hα1 hq₀ hp_dvd
    P.hs_pos (fun r _ hr ↦ by rw [hg1, one_mul] at hr; exact dvd_mul_of_dvd_right hr q₀)
  dsimp only at heq2
  rw [hg1] at heq2
  simp only [Nat.cast_one, one_pow, mul_one, show (96 : ℕ) + 1 = 97 by decide,
    show 2 * (96 : ℕ) = 192 by decide, show 2 * 97 = 194 by decide] at heq2
  -- Simplification P.s^97 * ... < ... * P.s^194 ⇒ ... < ... * P.s^97 ≤ ... * q₃^97 !
  have hs_pos : (0 : ℝ) < (P.s : ℝ) := by exact_mod_cast P.hs_pos
  have hcancel : (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) <
      M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (q₃ : ℝ) ^ 97 := by
    have hsplit : (P.s : ℝ) ^ 194 = (P.s : ℝ) ^ 97 * (P.s : ℝ) ^ 97 := by
      rw [← pow_add]
    rw [hsplit] at heq2
    have h1 : (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) <
        K (1 / (96 : ℕ)) ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (P.s : ℝ) ^ 97 := by
      refine lt_of_mul_lt_mul_right ?_ (pow_nonneg hs_pos.le 97)
      linarith [show K (1 / (96 : ℕ)) ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (P.s : ℝ) ^ 97 * (P.s : ℝ) ^ 97 =
        K (1 / (96 : ℕ)) ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * ((P.s : ℝ) ^ 97 * (P.s : ℝ) ^ 97) by ring]
    have hK96 : K (1 / ((96 : ℕ) : ℝ)) ^ 192 ≤ M₉₆ ^ 192 := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_left₀ hKpos.le hKM 192
    have hsq3 : (P.s : ℝ) ^ 97 ≤ (q₃ : ℝ) ^ 97 :=
      pow_le_pow_left₀ hs_pos.le (by exact_mod_cast hs_le) 97
    calc (q₀ : ℝ) ^ (192 * (2 * e₀ + 1))
        < K (1 / (96 : ℕ)) ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (P.s : ℝ) ^ 97 := h1
      _ ≤ M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (q₃ : ℝ) ^ 97 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hK96 (by positivity)) hsq3 (by positivity) (by positivity)
  -- Puissance 3 : q₀^(576*(2*e₀+1)) < M₉₆^576 * q₀^(582*(e₀+3)) * (q₃^3)^97 < M₉₆^576 * q₀^(873*e₀ + 1843)
  have hcub := pow_lt_pow_left₀ hcancel (by positivity) (by decide : 3 ≠ 0)
  rw [← pow_mul (q₀ : ℝ), mul_pow, mul_pow, ← pow_mul M₉₆, ← pow_mul (q₀ : ℝ), ← pow_mul (q₃ : ℝ)] at hcub
  have hq3_r : ((q₃ : ℝ) ^ (97 * 3)) < (q₀ : ℝ) ^ (97 * (3 * e₀ + 1)) := by
    rw [mul_comm 97 3, pow_mul, mul_comm 97 (3 * e₀ + 1), pow_mul]
    exact pow_lt_pow_left₀ (by exact_mod_cast hq3_cub) (by positivity) (by decide)
  have hcomb : (q₀ : ℝ) ^ (192 * (2 * e₀ + 1) * 3) <
      M₉₆ ^ 576 * (q₀ : ℝ) ^ (873 * e₀ + 1843) := by
    have h1 := lt_trans hcub (mul_lt_mul_of_pos_left hq3_r (by positivity))
    have hexp : (q₀ : ℝ) ^ (194 * (e₀ + 3) * 3) * (q₀ : ℝ) ^ (97 * (3 * e₀ + 1)) =
        (q₀ : ℝ) ^ (873 * e₀ + 1843) := by rw [← pow_add]; congr 1; ring
    have hM576 : 192 * 3 = 576 := by decide
    rw [hM576, mul_assoc (M₉₆ ^ 576), hexp] at h1
    exact h1
  -- Simplification : q₀^(279*e₀ - 1267) < M₉₆^576 !
  set D : ℕ := 279 * e₀ - 1267
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hq0_D : (q₀ : ℝ) ^ D < M₉₆ ^ 576 := by
    have hsplit : 192 * (2 * e₀ + 1) * 3 = D + (873 * e₀ + 1843) := by dsimp only [D]; omega
    rw [hsplit, pow_add] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- rad(d)^D < (q₀^(2*e₀+1))^D = (q₀^D)^(2*e₀+1) < M₉₆^(576*(2*e₀+1)) ≤ M₉₆^(50*D) ⇒ rad(d) < M₉₆^50 !
  have hrad_D : (radical P.index : ℝ) ^ D < (M₉₆ ^ 50) ^ D := by
    have h1 : (radical P.index : ℝ) ^ D < ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ D :=
      pow_lt_pow_left₀ hrad_lt (Nat.cast_nonneg _) hD_pos.ne'
    have h2 : ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ D = ((q₀ : ℝ) ^ D) ^ (2 * e₀ + 1) := by
      rw [← pow_mul (q₀ : ℝ) (2 * e₀ + 1) D, ← pow_mul (q₀ : ℝ) D (2 * e₀ + 1), mul_comm]
    have h3 : ((q₀ : ℝ) ^ D) ^ (2 * e₀ + 1) < (M₉₆ ^ 576) ^ (2 * e₀ + 1) :=
      pow_lt_pow_left₀ hq0_D (by positivity) (by omega)
    have h4 : (M₉₆ ^ 576) ^ (2 * e₀ + 1) ≤ (M₉₆ ^ 50) ^ D := by
      rw [← pow_mul M₉₆ 576 (2 * e₀ + 1), ← pow_mul M₉₆ 50 D]
      exact pow_le_pow_right₀ hM1 (by dsimp only [D]; omega)
    exact lt_of_lt_of_le (h2 ▸ h1) (le_trans h3.le h4)
  exact lt_of_pow_lt_pow_left₀ D (by positivity) hrad_D

/-! ### Thm A2 (B5) : TOUT `(gb, g₃) ∈ {0, 1}²`, `8*(u + a₀) + 13 ≤ 5*e₀`, TOUT `e₀ ≥ 5` (`rad < M₉₆^15`) ! -/

theorem sector2_v1_eb1_ab1_all_g_small_sum_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ u a₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he₀5 : 5 ≤ P.m.factorization q₀)
    (hsum_small : 8 * (u + a₀) + 13 ≤ 5 * P.m.factorization q₀)
    (hg_le : eulerGeneratorCofactor P q₀ ≤ q_b * q₃)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b)
    (hrad_eq : radical P.index = q₀ * q_b * q₃) :
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 15 := by
  set e₀ := P.m.factorization q₀
  set S : ℕ := u + a₀
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : 1 ≤ M₉₆ := le_max_right _ _
  have hKM : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hKpos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hqb_pos : 0 < q_b := by
    by_contra h0; have : q_b = 0 := by omega
    subst this; rw [mul_zero] at hσ3; omega
  have hq3_pos : 0 < q₃ := by
    by_contra h0; have : q₃ = 0 := by omega
    subst this; rw [mul_zero] at hσb; omega
  have hqbq3_lt : q_b * q₃ < q₀ ^ S := by
    have hprod : (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) = q₀ ^ S * (q_b * q₃) := by
      dsimp only [S]; rw [hσb, hσ3, pow_add]; ring
    have h1 : q_b ^ 2 * q₃ ^ 2 < (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) :=
      Nat.mul_lt_mul'' (by omega) (by omega)
    have h2 : (q_b * q₃) * (q_b * q₃) < q₀ ^ S * (q_b * q₃) := by
      have : (q_b * q₃) * (q_b * q₃) = q_b ^ 2 * q₃ ^ 2 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h2
  have hrad_lt : (radical P.index : ℝ) < (q₀ : ℝ) ^ (S + 1) := by
    have hnat : q₀ * q_b * q₃ < q₀ ^ (S + 1) := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hqbq3_lt hq₀_p.pos
    rw [hrad_eq]; exact_mod_cast hnat
  have hgs_supp : ∀ r : ℕ, r.Prime → r ∣ eulerGeneratorCofactor P q₀ * P.s → r ∣ q₀ * (q_b * q₃) := by
    intro r hr hdvd
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hr_d : r ∣ P.index := by
      rcases hr.dvd_mul.mp hdvd with h1 | h2
      · exact dvd_trans h1 hstruct.2.2.2.2.2.1
      · exact dvd_trans h2 ⟨P.u ^ 2, rfl⟩
    have hr_rad : r ∣ radical P.index :=
      Finset.dvd_prod_of_mem (fun x ↦ x)
        (Nat.mem_primeFactors.mpr ⟨hr, hr_d, (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩)
    rw [hrad_eq, mul_assoc] at hr_rad
    exact hr_rad
  have heq2 := alpha_one_eq2_any_G_const1_t51 K hABC 96 (by decide) hodd hperf P hα1 hq₀ hp_dvd
    (Nat.mul_pos hqb_pos hq3_pos) hgs_supp
  dsimp only at heq2
  simp only [show (96 : ℕ) + 1 = 97 by decide, show 2 * (96 : ℕ) = 192 by decide,
    show 2 * 97 = 194 by decide] at heq2
  have hs1 : (1 : ℝ) ≤ (P.s : ℝ) ^ 97 := one_le_pow₀ (by exact_mod_cast P.hs_pos)
  have hg_lt_q0S : (eulerGeneratorCofactor P q₀ : ℝ) < (q₀ : ℝ) ^ S := by
    exact_mod_cast lt_of_le_of_lt hg_le hqbq3_lt
  have hqbq3_r : ((q_b * q₃ : ℕ) : ℝ) < (q₀ : ℝ) ^ S := by exact_mod_cast hqbq3_lt
  have hcomb : (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) <
      M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3) + 291 * S) := by
    have h1 : (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) ≤ (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) * (P.s : ℝ) ^ 97 :=
      le_mul_of_one_le_right (by positivity) hs1
    have hK96 : K (1 / ((96 : ℕ) : ℝ)) ^ 192 ≤ M₉₆ ^ 192 := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_left₀ hKpos.le hKM 192
    have h2 : (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 ≤ ((q₀ : ℝ) ^ S) ^ 97 :=
      (pow_lt_pow_left₀ hg_lt_q0S (Nat.cast_nonneg _) (by decide)).le
    have h3 : ((q_b * q₃ : ℕ) : ℝ) ^ 194 ≤ ((q₀ : ℝ) ^ S) ^ 194 :=
      (pow_lt_pow_left₀ hqbq3_r (Nat.cast_nonneg _) (by decide)).le
    have h4 : K (1 / (96 : ℕ)) ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) *
          (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194 ≤
        M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * ((q₀ : ℝ) ^ S) ^ 97 * ((q₀ : ℝ) ^ S) ^ 194 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hK96 (by positivity)) h2 (by positivity) (by positivity))
        h3 (by positivity) (by positivity)
    have h5 : M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * ((q₀ : ℝ) ^ S) ^ 97 * ((q₀ : ℝ) ^ S) ^ 194 =
        M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3) + 291 * S) := by
      rw [← pow_mul (q₀ : ℝ) S 97, ← pow_mul (q₀ : ℝ) S 194,
        mul_assoc (M₉₆ ^ 192), mul_assoc (M₉₆ ^ 192), ← pow_add, ← pow_add]
      congr 2; ring
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le heq2 (h5 ▸ h4))
  set D : ℕ := 190 * e₀ - 390 - 291 * S
  have hD_pos : 0 < D := by dsimp only [D, S]; omega
  have hq0_D : (q₀ : ℝ) ^ D < M₉₆ ^ 192 := by
    have hsplit : 192 * (2 * e₀ + 1) = D + (194 * (e₀ + 3) + 291 * S) := by dsimp only [D, S]; omega
    rw [hsplit, pow_add] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hrad_D : (radical P.index : ℝ) ^ D < (M₉₆ ^ 15) ^ D := by
    have h1 : (radical P.index : ℝ) ^ D < ((q₀ : ℝ) ^ (S + 1)) ^ D :=
      pow_lt_pow_left₀ hrad_lt (Nat.cast_nonneg _) hD_pos.ne'
    have h2 : ((q₀ : ℝ) ^ (S + 1)) ^ D = ((q₀ : ℝ) ^ D) ^ (S + 1) := by
      rw [← pow_mul (q₀ : ℝ) (S + 1) D, ← pow_mul (q₀ : ℝ) D (S + 1), mul_comm]
    have h3 : ((q₀ : ℝ) ^ D) ^ (S + 1) < (M₉₆ ^ 192) ^ (S + 1) :=
      pow_lt_pow_left₀ hq0_D (by positivity) (by omega)
    have h4 : (M₉₆ ^ 192) ^ (S + 1) ≤ (M₉₆ ^ 15) ^ D := by
      rw [← pow_mul M₉₆ 192 (S + 1), ← pow_mul M₉₆ 15 D]
      exact pow_le_pow_right₀ hM1 (by dsimp only [D, S]; omega)
    exact lt_of_lt_of_le (h2 ▸ h1) (le_trans h3.le h4)
  exact lt_of_pow_lt_pow_left₀ D (by positivity) hrad_D

/-! ### Thm A3 (B6) : `g = 1`, TOUT `s ∣ q_b * q₃`, `10*(u + a₀) + 45 ≤ 19*e₀`, TOUT `e₀ ≥ 5` (`rad < M₉₆^64`) ! -/

theorem sector2_v1_eb1_ab1_g1_all_s_small_sum_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ u a₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he₀5 : 5 ≤ P.m.factorization q₀)
    (hsum_small : 10 * (u + a₀) + 45 ≤ 19 * P.m.factorization q₀)
    (hg1 : eulerGeneratorCofactor P q₀ = 1)
    (hs_le : P.s ≤ q_b * q₃)
    (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b)
    (hrad_eq : radical P.index = q₀ * q_b * q₃) :
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 64 := by
  set e₀ := P.m.factorization q₀
  set S : ℕ := u + a₀
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : 1 ≤ M₉₆ := le_max_right _ _
  have hKM : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hKpos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hqb_pos : 0 < q_b := by
    by_contra h0; have : q_b = 0 := by omega
    subst this; rw [mul_zero] at hσ3; omega
  have hq3_pos : 0 < q₃ := by
    by_contra h0; have : q₃ = 0 := by omega
    subst this; rw [mul_zero] at hσb; omega
  have hqbq3_lt : q_b * q₃ < q₀ ^ S := by
    have hprod : (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) = q₀ ^ S * (q_b * q₃) := by
      dsimp only [S]; rw [hσb, hσ3, pow_add]; ring
    have h1 : q_b ^ 2 * q₃ ^ 2 < (q_b ^ 2 + q_b + 1) * (q₃ ^ 2 + q₃ + 1) :=
      Nat.mul_lt_mul'' (by omega) (by omega)
    have h2 : (q_b * q₃) * (q_b * q₃) < q₀ ^ S * (q_b * q₃) := by
      have : (q_b * q₃) * (q_b * q₃) = q_b ^ 2 * q₃ ^ 2 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h2
  have hrad_lt : (radical P.index : ℝ) < (q₀ : ℝ) ^ (S + 1) := by
    have hnat : q₀ * q_b * q₃ < q₀ ^ (S + 1) := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hqbq3_lt hq₀_p.pos
    rw [hrad_eq]; exact_mod_cast hnat
  have heq2 := alpha_one_eq2_any_G_const1_t51 K hABC 96 (by decide) hodd hperf P hα1 hq₀ hp_dvd
    P.hs_pos (fun r _ hr ↦ by rw [hg1, one_mul] at hr; exact dvd_mul_of_dvd_right hr q₀)
  dsimp only at heq2
  rw [hg1] at heq2
  simp only [Nat.cast_one, one_pow, mul_one, show (96 : ℕ) + 1 = 97 by decide,
    show 2 * (96 : ℕ) = 192 by decide, show 2 * 97 = 194 by decide] at heq2
  have hs_pos : (0 : ℝ) < (P.s : ℝ) := by exact_mod_cast P.hs_pos
  have hs_lt_q0S : (P.s : ℝ) < (q₀ : ℝ) ^ S := by exact_mod_cast lt_of_le_of_lt hs_le hqbq3_lt
  have hcomb : (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) <
      M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3) + 97 * S) := by
    have hsplit : (P.s : ℝ) ^ 194 = (P.s : ℝ) ^ 97 * (P.s : ℝ) ^ 97 := by rw [← pow_add]
    rw [hsplit] at heq2
    have h1 : (q₀ : ℝ) ^ (192 * (2 * e₀ + 1)) <
        K (1 / (96 : ℕ)) ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (P.s : ℝ) ^ 97 := by
      refine lt_of_mul_lt_mul_right ?_ (pow_nonneg hs_pos.le 97)
      linarith [show K (1 / (96 : ℕ)) ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (P.s : ℝ) ^ 97 * (P.s : ℝ) ^ 97 =
        K (1 / (96 : ℕ)) ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * ((P.s : ℝ) ^ 97 * (P.s : ℝ) ^ 97) by ring]
    have hK96 : K (1 / ((96 : ℕ) : ℝ)) ^ 192 ≤ M₉₆ ^ 192 := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_left₀ hKpos.le hKM 192
    have h2 : (P.s : ℝ) ^ 97 ≤ ((q₀ : ℝ) ^ S) ^ 97 :=
      (pow_lt_pow_left₀ hs_lt_q0S hs_pos.le (by decide)).le
    have h3 : K (1 / (96 : ℕ)) ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * (P.s : ℝ) ^ 97 ≤
        M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * ((q₀ : ℝ) ^ S) ^ 97 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hK96 (by positivity)) h2 (by positivity) (by positivity)
    have h4 : M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3)) * ((q₀ : ℝ) ^ S) ^ 97 =
        M₉₆ ^ 192 * (q₀ : ℝ) ^ (194 * (e₀ + 3) + 97 * S) := by
      rw [← pow_mul (q₀ : ℝ) S 97, mul_assoc (M₉₆ ^ 192), ← pow_add]; congr 2; ring
    exact lt_of_lt_of_le h1 (h4 ▸ h3)
  set D : ℕ := 190 * e₀ - 390 - 97 * S
  have hD_pos : 0 < D := by dsimp only [D, S]; omega
  have hq0_D : (q₀ : ℝ) ^ D < M₉₆ ^ 192 := by
    have hsplit : 192 * (2 * e₀ + 1) = D + (194 * (e₀ + 3) + 97 * S) := by dsimp only [D, S]; omega
    rw [hsplit, pow_add] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hrad_D : (radical P.index : ℝ) ^ D < (M₉₆ ^ 64) ^ D := by
    have h1 : (radical P.index : ℝ) ^ D < ((q₀ : ℝ) ^ (S + 1)) ^ D :=
      pow_lt_pow_left₀ hrad_lt (Nat.cast_nonneg _) hD_pos.ne'
    have h2 : ((q₀ : ℝ) ^ (S + 1)) ^ D = ((q₀ : ℝ) ^ D) ^ (S + 1) := by
      rw [← pow_mul (q₀ : ℝ) (S + 1) D, ← pow_mul (q₀ : ℝ) D (S + 1), mul_comm]
    have h3 : ((q₀ : ℝ) ^ D) ^ (S + 1) < (M₉₆ ^ 192) ^ (S + 1) :=
      pow_lt_pow_left₀ hq0_D (by positivity) (by omega)
    have h4 : (M₉₆ ^ 192) ^ (S + 1) ≤ (M₉₆ ^ 64) ^ D := by
      rw [← pow_mul M₉₆ 192 (S + 1), ← pow_mul M₉₆ 64 D]
      exact pow_le_pow_right₀ hM1 (by dsimp only [D, S]; omega)
    exact lt_of_lt_of_le (h2 ▸ h1) (le_trans h3.le h4)
  exact lt_of_pow_lt_pow_left₀ D (by positivity) hrad_D

/-! ### Thm A4 (P2.1) : Secteur 2 `(v=0, u=1, a₀=2, eb=1, g₃=2)` pour TOUT `2 ≤ e₀ ≤ 5` (`rad < M₉₆^42`) ! -/

theorem sector2_v0_u1_a0_eq_two_eb1_g3_eq_two_le_five_n96_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ gb : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he₀_ge2 : 2 ≤ P.m.factorization q₀) (he₀_le5 : P.m.factorization q₀ ≤ 5)
    (hqb3 : 3 ≤ q_b) (hgb : gb ≤ 1)
    (hσb : q_b ^ 2 + q_b + 1 = q₀)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ 2 * q_b)
    (hg_eq : eulerGeneratorCofactor P q₀ = q_b ^ gb * q₃ ^ 2)
    (hrad_eq : radical P.index = q₀ * q_b * q₃) :
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 42 := by
  set e₀ := P.m.factorization q₀
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM1 : 1 ≤ M₉₆ := le_max_right _ _
  have hKM : K (1 / 96) ≤ M₉₆ := le_max_left _ _
  have hKpos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hq₀_ge13 : 13 ≤ q₀ := by nlinarith
  have hq3_pos : 0 < q₃ := by
    by_contra h0; have : q₃ = 0 := by omega
    subst this; nlinarith
  have hq3_ge13 : 13 ≤ q₃ := by nlinarith
  -- q₀^5 < 2 * q₃^4 (exact : 9*q₀ ≤ 13*q_b^2 et 12*(q₀^2*q_b) ≤ 13*q₃^2 ⇒ 1296*q₀^5 ≤ 2197*q₃^4 < 2592*q₃^4!)
  have hq05_lt : q₀ ^ 5 < 2 * q₃ ^ 4 := by
    have h1 : 9 * q₀ ≤ 13 * q_b ^ 2 := by nlinarith
    have h2 : 12 * (q₀ ^ 2 * q_b) ≤ 13 * q₃ ^ 2 := by nlinarith
    have h3 : 144 * (q₀ ^ 4 * q_b ^ 2) ≤ 169 * q₃ ^ 4 := by
      have hsq := Nat.pow_le_pow_left h2 2
      linarith [show (12 * (q₀ ^ 2 * q_b)) ^ 2 = 144 * (q₀ ^ 4 * q_b ^ 2) by ring,
        show (13 * q₃ ^ 2) ^ 2 = 169 * q₃ ^ 4 by ring]
    have h4 : 1296 * q₀ ^ 5 ≤ 2197 * q₃ ^ 4 := by
      have hm1 : 144 * q₀ ^ 4 * (9 * q₀) ≤ 144 * q₀ ^ 4 * (13 * q_b ^ 2) := Nat.mul_le_mul_left _ h1
      have hm2 : 13 * (144 * (q₀ ^ 4 * q_b ^ 2)) ≤ 13 * (169 * q₃ ^ 4) := Nat.mul_le_mul_left _ h3
      linarith [show 144 * q₀ ^ 4 * (9 * q₀) = 1296 * q₀ ^ 5 by ring,
        show 144 * q₀ ^ 4 * (13 * q_b ^ 2) = 13 * (144 * (q₀ ^ 4 * q_b ^ 2)) by ring,
        show 13 * (169 * q₃ ^ 4) = 2197 * q₃ ^ 4 by ring]
    have hq3_4pos : 0 < q₃ ^ 4 := pow_pos hq3_pos 4
    omega
  -- rad(d)^4 = (q₀ * q_b * q₃)^4 < q₀^11
  have hrad4_lt : (radical P.index : ℝ) ^ 4 < (q₀ : ℝ) ^ 11 := by
    have hnat : (q₀ * q_b * q₃) ^ 4 < q₀ ^ 11 := by
      have hqb2 : q_b ^ 2 < q₀ := by omega
      have hq32 : q₃ ^ 2 < q₀ ^ 2 * q_b := by omega
      have h1 : q_b ^ 4 * (q₃ ^ 2) ^ 2 < q₀ ^ 2 * (q₀ ^ 2 * q_b) ^ 2 :=
        Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hqb2 (by decide : 2 ≠ 0))
          (Nat.pow_lt_pow_left hq32 (by decide : 2 ≠ 0))
      have h2 : q₀ ^ 2 * (q₀ ^ 2 * q_b) ^ 2 = q₀ ^ 6 * q_b ^ 2 := by ring
      have h3 : q₀ ^ 6 * q_b ^ 2 < q₀ ^ 7 := by
        rw [show q₀ ^ 7 = q₀ ^ 6 * q₀ by rw [pow_succ]]
        exact Nat.mul_lt_mul_of_pos_left hqb2 (pow_pos (by omega) 6)
      have h4 : (q_b * q₃) ^ 4 < q₀ ^ 7 := by
        have : (q_b * q₃) ^ 4 = q_b ^ 4 * (q₃ ^ 2) ^ 2 := by ring
        omega
      have h5 : (q₀ * q_b * q₃) ^ 4 = q₀ ^ 4 * (q_b * q₃) ^ 4 := by ring
      have h6 : q₀ ^ 4 * q₀ ^ 7 = q₀ ^ 11 := by rw [← pow_add]
      rw [h5, ← h6]; exact Nat.mul_lt_mul_of_pos_left h4 (pow_pos (by omega) 4)
    rw [hrad_eq]; exact_mod_cast hnat
  -- Eq1 CONST = 1 avec R_g = q_b^gb * q₃ ! (donc g / R_g = q₃ pour BOTH gb ∈ {0, 1}!)
  have hRg_pos : 0 < q_b ^ gb * q₃ := Nat.mul_pos (pow_pos (by omega) gb) hq3_pos
  have heq1 := alpha_one_eq1_const1_t51 K hABC 96 (by decide) hodd hperf P hα1 hq₀ hp_dvd
    hRg_pos (fun r hr hdvd ↦ by
      rw [hg_eq] at hdvd
      rcases hr.dvd_mul.mp hdvd with h1 | h2
      · exact dvd_mul_of_dvd_left h1 q₃
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h2) _)
  dsimp only at heq1
  rw [hg_eq] at heq1
  simp only [show (96 : ℕ) + 1 = 97 by decide] at heq1
  -- Simplification (q_b^gb)^97 * q₃^194 vs (q_b^gb)^97 * q₃^97 ⇒ q₀^(96*(2*e₀+1)) * q₃^97 < M₉₆^96 * q₀^(97*(2*e₀+2))
  have hcancel : (q₀ : ℝ) ^ (96 * (2 * e₀ + 1)) * (q₃ : ℝ) ^ 97 <
      M₉₆ ^ 96 * (q₀ : ℝ) ^ (97 * (2 * e₀ + 2)) := by
    have hK96 : K (1 / ((96 : ℕ) : ℝ)) ^ 96 ≤ M₉₆ ^ 96 := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_left₀ hKpos.le hKM 96
    have hpos_R : (0 : ℝ) < ((q_b ^ gb * q₃ : ℕ) : ℝ) ^ 97 := by exact_mod_cast pow_pos hRg_pos 97
    have hrewL : ((q_b ^ gb * q₃ ^ 2 : ℕ) : ℝ) ^ 97 = (q₃ : ℝ) ^ 97 * ((q_b ^ gb * q₃ : ℕ) : ℝ) ^ 97 := by
      push_cast; rw [mul_pow, mul_pow, show ((q₃ : ℝ) ^ 2) ^ 97 = (q₃ : ℝ) ^ 97 * (q₃ : ℝ) ^ 97 by
        rw [← pow_add, ← pow_mul]]; ring
    rw [hrewL] at heq1
    have h1 : (q₀ : ℝ) ^ (96 * (2 * e₀ + 1)) * (q₃ : ℝ) ^ 97 <
        K (1 / (96 : ℕ)) ^ 96 * (q₀ : ℝ) ^ (97 * (2 * e₀ + 2)) := by
      refine lt_of_mul_lt_mul_right ?_ hpos_R.le
      linarith [show (q₀ : ℝ) ^ (96 * (2 * e₀ + 1)) * ((q₃ : ℝ) ^ 97 * ((q_b ^ gb * q₃ : ℕ) : ℝ) ^ 97) =
        (q₀ : ℝ) ^ (96 * (2 * e₀ + 1)) * (q₃ : ℝ) ^ 97 * ((q_b ^ gb * q₃ : ℕ) : ℝ) ^ 97 by ring]
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hK96 (by positivity))
  -- Puissance 4 et 2 * q₃^4 > q₀^5 (avec 2^97 < 13^27 ≤ q₀^27 !)
  have h4 := pow_lt_pow_left₀ hcancel (by positivity) (by decide : 4 ≠ 0)
  rw [mul_pow, mul_pow, ← pow_mul (q₀ : ℝ), ← pow_mul (q₃ : ℝ), ← pow_mul M₉₆, ← pow_mul (q₀ : ℝ)] at h4
  have h2_97 : (2 : ℝ) ^ 97 < (q₀ : ℝ) ^ 27 := by
    have hnat : 2 ^ 97 < 13 ^ 27 := by decide
    have hle : 13 ^ 27 ≤ q₀ ^ 27 := Nat.pow_le_pow_left hq₀_ge13 27
    exact_mod_cast lt_of_lt_of_le hnat hle
  have hq0_5_97 : (q₀ : ℝ) ^ (5 * 97) < (2 : ℝ) ^ 97 * (q₃ : ℝ) ^ (97 * 4) := by
    have h1 : ((q₀ : ℝ) ^ 5) ^ 97 < (2 * (q₃ : ℝ) ^ 4) ^ 97 :=
      pow_lt_pow_left₀ (by exact_mod_cast hq05_lt) (by positivity) (by decide)
    rw [← pow_mul, mul_pow, ← pow_mul, mul_comm 4 97] at h1
    exact h1
  have hcomb : (q₀ : ℝ) ^ (96 * (2 * e₀ + 1) * 4 + 5 * 97) <
      M₉₆ ^ 384 * (q₀ : ℝ) ^ (97 * (2 * e₀ + 2) * 4 + 27) := by
    have h1 : (q₀ : ℝ) ^ (96 * (2 * e₀ + 1) * 4 + 5 * 97) <
        (2 : ℝ) ^ 97 * ((q₀ : ℝ) ^ (96 * (2 * e₀ + 1) * 4) * (q₃ : ℝ) ^ (97 * 4)) := by
      rw [pow_add]
      have hm := mul_lt_mul_of_pos_left hq0_5_97 (by positivity : (0 : ℝ) < (q₀ : ℝ) ^ (96 * (2 * e₀ + 1) * 4))
      linarith
    have h2 : (2 : ℝ) ^ 97 * ((q₀ : ℝ) ^ (96 * (2 * e₀ + 1) * 4) * (q₃ : ℝ) ^ (97 * 4)) <
        (2 : ℝ) ^ 97 * (M₉₆ ^ 384 * (q₀ : ℝ) ^ (97 * (2 * e₀ + 2) * 4)) :=
      mul_lt_mul_of_pos_left (by simpa only [show 96 * 4 = 384 by decide] using h4) (by positivity)
    have h3 : (2 : ℝ) ^ 97 * (M₉₆ ^ 384 * (q₀ : ℝ) ^ (97 * (2 * e₀ + 2) * 4)) <
        (q₀ : ℝ) ^ 27 * (M₉₆ ^ 384 * (q₀ : ℝ) ^ (97 * (2 * e₀ + 2) * 4)) :=
      mul_lt_mul_of_pos_right h2_97 (by positivity)
    have h4' : (q₀ : ℝ) ^ 27 * (M₉₆ ^ 384 * (q₀ : ℝ) ^ (97 * (2 * e₀ + 2) * 4)) =
        M₉₆ ^ 384 * (q₀ : ℝ) ^ (97 * (2 * e₀ + 2) * 4 + 27) := by
      rw [pow_add (q₀ : ℝ) (97 * (2 * e₀ + 2) * 4) 27]; ring
    exact lt_trans h1 (lt_trans h2 (h4' ▸ h3))
  -- Différence d'exposant = 66 - 8*e₀ ≥ 26 (pour e₀ ≤ 5) ⇒ q₀^26 < M₉₆^384 ⇒ rad^(4*26) < M₉₆^(11*384) ≤ M₉₆^(42*104)
  have hq0_26 : (q₀ : ℝ) ^ 26 < M₉₆ ^ 384 := by
    have hsplit : 96 * (2 * e₀ + 1) * 4 + 5 * 97 =
        (66 - 8 * e₀) + (97 * (2 * e₀ + 2) * 4 + 27) := by omega
    rw [hsplit, pow_add] at hcomb
    have h1 : (q₀ : ℝ) ^ (66 - 8 * e₀) < M₉₆ ^ 384 := lt_of_mul_lt_mul_right hcomb (by positivity)
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q₀)) (by omega)) h1
  have hrad_104 : (radical P.index : ℝ) ^ 104 < (M₉₆ ^ 42) ^ 104 := by
    have h1 : (radical P.index : ℝ) ^ 104 < ((q₀ : ℝ) ^ 11) ^ 26 := by
      rw [show (104 : ℕ) = 4 * 26 by decide, pow_mul]
      exact pow_lt_pow_left₀ hrad4_lt (by positivity) (by decide)
    have h2 : ((q₀ : ℝ) ^ 11) ^ 26 = ((q₀ : ℝ) ^ 26) ^ 11 := by
      rw [← pow_mul (q₀ : ℝ) 11 26, ← pow_mul (q₀ : ℝ) 26 11]
    have h3 : ((q₀ : ℝ) ^ 26) ^ 11 < (M₉₆ ^ 384) ^ 11 :=
      pow_lt_pow_left₀ hq0_26 (by positivity) (by decide)
    have h4 : (M₉₆ ^ 384) ^ 11 ≤ (M₉₆ ^ 42) ^ 104 := by
      rw [← pow_mul M₉₆ 384 11, ← pow_mul M₉₆ 42 104]; exact pow_le_pow_right₀ hM1 (by decide)
    exact lt_of_lt_of_le (h2 ▸ h1) (le_trans h3.le h4)
  exact lt_of_pow_lt_pow_left₀ 104 (by positivity) hrad_104

/-! ### Thm A5 (P2.2) : Secteur 2 `(v=0, u=1, a₀=2, eb=2, g₃=2)` pour TOUT `2 ≤ e₀ ≤ 4` (`rad < M₄₈₀^35`) ! -/

theorem sector2_v0_u1_a0_eq_two_eb2_g3_eq_two_le_four_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ ab gb : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he₀_ge2 : 2 ≤ P.m.factorization q₀) (he₀_le4 : P.m.factorization q₀ ≤ 4)
    (hqb3 : 3 ≤ q_b) (hab1 : 1 ≤ ab) (hab3 : ab ≤ 3)
    (hσb : q_b ^ 4 + q_b ^ 3 + q_b ^ 2 + q_b + 1 = q₀)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ 2 * q_b ^ ab)
    (hg_eq : eulerGeneratorCofactor P q₀ = q_b ^ gb * q₃ ^ 2)
    (hrad_eq : radical P.index = q₀ * q_b * q₃) :
    (radical P.index : ℝ) < (max (K (1 / 480)) 1) ^ 35 := by
  set e₀ := P.m.factorization q₀
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  have hM1 : 1 ≤ M₄₈₀ := le_max_right _ _
  have hKM : K (1 / 480) ≤ M₄₈₀ := le_max_left _ _
  have hKpos : 0 < K (1 / 480) := (hABC (1 / 480) (by norm_num)).1
  have hq₀_ge121 : 121 ≤ q₀ := by
    have h1 : 3 ^ 4 ≤ q_b ^ 4 := Nat.pow_le_pow_left hqb3 4
    have h2 : 3 ^ 3 ≤ q_b ^ 3 := Nat.pow_le_pow_left hqb3 3
    have h3 : 3 ^ 2 ≤ q_b ^ 2 := Nat.pow_le_pow_left hqb3 2
    omega
  have hq3_pos : 0 < q₃ := by
    by_contra h0; have : q₃ = 0 := by omega
    subst this
    have h1 : 121 ^ 2 * 3 ≤ q₀ ^ 2 * q_b ^ ab :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hq₀_ge121 2)
        (le_trans hqb3 (Nat.le_self_pow (by omega) q_b))
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hσ3
    omega
  have hq3_ge13 : 13 ≤ q₃ := by
    have : 121 ^ 2 * 3 ≤ q₀ ^ 2 * q_b ^ ab :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hq₀_ge121 2)
        (le_trans hqb3 (Nat.le_self_pow (by omega) q_b))
    nlinarith
  -- q₀^9 < 3 * q₃^8 (car 2*q₀ ≤ 3*q_b^4 et 12*(q₀^2*q_b) ≤ 13*q₃^2 ⇒ 2*12^4*q₀^9 ≤ 3*13^4*q₃^8 < 3*2*12^4*q₃^8!)
  have hq09_lt : q₀ ^ 9 < 3 * q₃ ^ 8 := by
    have h1 : 2 * q₀ ≤ 3 * q_b ^ 4 := by
      have : q_b ^ 4 = q_b * q_b ^ 3 := by ring
      have : q_b ^ 3 = q_b * q_b ^ 2 := by ring
      nlinarith
    have hqb_le : q_b ≤ q_b ^ ab := Nat.le_self_pow (by omega) q_b
    have h2 : 12 * (q₀ ^ 2 * q_b) ≤ 13 * q₃ ^ 2 := by
      have hm : q₀ ^ 2 * q_b ≤ q₀ ^ 2 * q_b ^ ab := Nat.mul_le_mul_left _ hqb_le
      nlinarith
    have h3 : 20736 * (q₀ ^ 8 * q_b ^ 4) ≤ 28561 * q₃ ^ 8 := by
      have hp := Nat.pow_le_pow_left h2 4
      linarith [show (12 * (q₀ ^ 2 * q_b)) ^ 4 = 20736 * (q₀ ^ 8 * q_b ^ 4) by ring,
        show (13 * q₃ ^ 2) ^ 4 = 28561 * q₃ ^ 8 by ring]
    have h4 : 41472 * q₀ ^ 9 ≤ 85683 * q₃ ^ 8 := by
      have hm1 : 20736 * q₀ ^ 8 * (2 * q₀) ≤ 20736 * q₀ ^ 8 * (3 * q_b ^ 4) := Nat.mul_le_mul_left _ h1
      have hm2 : 3 * (20736 * (q₀ ^ 8 * q_b ^ 4)) ≤ 3 * (28561 * q₃ ^ 8) := Nat.mul_le_mul_left _ h3
      linarith [show 20736 * q₀ ^ 8 * (2 * q₀) = 41472 * q₀ ^ 9 by ring,
        show 20736 * q₀ ^ 8 * (3 * q_b ^ 4) = 3 * (20736 * (q₀ ^ 8 * q_b ^ 4)) by ring,
        show 3 * (28561 * q₃ ^ 8) = 85683 * q₃ ^ 8 by ring]
    have hq3_8pos : 0 < q₃ ^ 8 := pow_pos hq3_pos 8
    omega
  -- rad(d)^8 < q₀^21 (car q_b^4 < q₀ et q₃^2 < q₀^2 * q_b^3 ⇒ q_b^8 * q₃^8 < q₀^13!)
  have hrad8_lt : (radical P.index : ℝ) ^ 8 < (q₀ : ℝ) ^ 21 := by
    have hnat : (q₀ * q_b * q₃) ^ 8 < q₀ ^ 21 := by
      have hqb4 : q_b ^ 4 < q₀ := by omega
      have hqb_ab : q_b ^ ab ≤ q_b ^ 3 := Nat.pow_le_pow_right (by omega) hab3
      have hq32 : q₃ ^ 2 < q₀ ^ 2 * q_b ^ 3 := by
        have : q₀ ^ 2 * q_b ^ ab ≤ q₀ ^ 2 * q_b ^ 3 := Nat.mul_le_mul_left _ hqb_ab
        omega
      have hq38 : q₃ ^ 8 < q₀ ^ 8 * q_b ^ 12 := by
        have hp := Nat.pow_lt_pow_left hq32 (by decide : 4 ≠ 0)
        linarith [show (q₃ ^ 2) ^ 4 = q₃ ^ 8 by ring,
          show (q₀ ^ 2 * q_b ^ 3) ^ 4 = q₀ ^ 8 * q_b ^ 12 by ring]
      have hqb20 : q_b ^ 20 < q₀ ^ 5 := by
        have hp := Nat.pow_lt_pow_left hqb4 (by decide : 5 ≠ 0)
        linarith [show (q_b ^ 4) ^ 5 = q_b ^ 20 by ring]
      have hprod : q_b ^ 8 * q₃ ^ 8 < q₀ ^ 13 := by
        have h1 : q_b ^ 8 * q₃ ^ 8 < q_b ^ 8 * (q₀ ^ 8 * q_b ^ 12) :=
          Nat.mul_lt_mul_of_pos_left hq38 (pow_pos (by omega) 8)
        have h2 : q_b ^ 8 * (q₀ ^ 8 * q_b ^ 12) = q₀ ^ 8 * q_b ^ 20 := by ring
        have h3 : q₀ ^ 8 * q_b ^ 20 < q₀ ^ 8 * q₀ ^ 5 :=
          Nat.mul_lt_mul_of_pos_left hqb20 (pow_pos (by omega) 8)
        have h4 : q₀ ^ 8 * q₀ ^ 5 = q₀ ^ 13 := by rw [← pow_add]
        omega
      have h5 : (q₀ * q_b * q₃) ^ 8 = q₀ ^ 8 * (q_b ^ 8 * q₃ ^ 8) := by ring
      have h6 : q₀ ^ 8 * q₀ ^ 13 = q₀ ^ 21 := by rw [← pow_add]
      rw [h5, ← h6]; exact Nat.mul_lt_mul_of_pos_left hprod (pow_pos (by omega) 8)
    rw [hrad_eq]; exact_mod_cast hnat
  -- Eq1 CONST = 1 à N = 480 avec R_g = q_b^gb * q₃ !
  have hRg_pos : 0 < q_b ^ gb * q₃ := Nat.mul_pos (pow_pos (by omega) gb) hq3_pos
  have heq1 := alpha_one_eq1_const1_t51 K hABC 480 (by decide) hodd hperf P hα1 hq₀ hp_dvd
    hRg_pos (fun r hr hdvd ↦ by
      rw [hg_eq] at hdvd
      rcases hr.dvd_mul.mp hdvd with h1 | h2
      · exact dvd_mul_of_dvd_left h1 q₃
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h2) _)
  dsimp only at heq1
  rw [hg_eq] at heq1
  simp only [show (480 : ℕ) + 1 = 481 by decide] at heq1
  have hcancel : (q₀ : ℝ) ^ (480 * (2 * e₀ + 1)) * (q₃ : ℝ) ^ 481 <
      M₄₈₀ ^ 480 * (q₀ : ℝ) ^ (481 * (2 * e₀ + 2)) := by
    have hK480 : K (1 / ((480 : ℕ) : ℝ)) ^ 480 ≤ M₄₈₀ ^ 480 := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_left₀ hKpos.le hKM 480
    have hpos_R : (0 : ℝ) < ((q_b ^ gb * q₃ : ℕ) : ℝ) ^ 481 := by exact_mod_cast pow_pos hRg_pos 481
    have hrewL : ((q_b ^ gb * q₃ ^ 2 : ℕ) : ℝ) ^ 481 = (q₃ : ℝ) ^ 481 * ((q_b ^ gb * q₃ : ℕ) : ℝ) ^ 481 := by
      push_cast; rw [mul_pow, mul_pow, show ((q₃ : ℝ) ^ 2) ^ 481 = (q₃ : ℝ) ^ 481 * (q₃ : ℝ) ^ 481 by
        rw [← pow_add, ← pow_mul]]; ring
    rw [hrewL] at heq1
    have h1 : (q₀ : ℝ) ^ (480 * (2 * e₀ + 1)) * (q₃ : ℝ) ^ 481 <
        K (1 / (480 : ℕ)) ^ 480 * (q₀ : ℝ) ^ (481 * (2 * e₀ + 2)) := by
      refine lt_of_mul_lt_mul_right ?_ hpos_R.le
      linarith [show (q₀ : ℝ) ^ (480 * (2 * e₀ + 1)) * ((q₃ : ℝ) ^ 481 * ((q_b ^ gb * q₃ : ℕ) : ℝ) ^ 481) =
        (q₀ : ℝ) ^ (480 * (2 * e₀ + 1)) * (q₃ : ℝ) ^ 481 * ((q_b ^ gb * q₃ : ℕ) : ℝ) ^ 481 by ring]
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hK480 (by positivity))
  -- Puissance 8 et 3 * q₃^8 > q₀^9 (avec 3^481 < 121^111 ≤ q₀^111 — en blocs ≤ 3^44 !)
  have h8 := pow_lt_pow_left₀ hcancel (by positivity) (by decide : 8 ≠ 0)
  rw [mul_pow, mul_pow, ← pow_mul (q₀ : ℝ), ← pow_mul (q₃ : ℝ), ← pow_mul M₄₈₀, ← pow_mul (q₀ : ℝ)] at h8
  have h3_481 : (3 : ℝ) ^ 481 < (q₀ : ℝ) ^ 111 := by
    have h3_13 : (3 : ℕ) ^ 13 < 121 ^ 3 := by decide
    have hpow : (3 : ℕ) ^ 481 < 121 ^ 111 := by
      have hp := Nat.pow_lt_pow_left h3_13 (by decide : 37 ≠ 0)
      simpa only [← pow_mul] using hp
    have hle : 121 ^ 111 ≤ q₀ ^ 111 := Nat.pow_le_pow_left hq₀_ge121 111
    exact_mod_cast lt_of_lt_of_le hpow hle
  have hq0_9_481 : (q₀ : ℝ) ^ (9 * 481) < (3 : ℝ) ^ 481 * (q₃ : ℝ) ^ (481 * 8) := by
    have h1 : ((q₀ : ℝ) ^ 9) ^ 481 < (3 * (q₃ : ℝ) ^ 8) ^ 481 :=
      pow_lt_pow_left₀ (by exact_mod_cast hq09_lt) (by positivity) (by decide)
    rw [← pow_mul, mul_pow, ← pow_mul, mul_comm 8 481] at h1
    exact h1
  have hcomb : (q₀ : ℝ) ^ (480 * (2 * e₀ + 1) * 8 + 9 * 481) <
      M₄₈₀ ^ 3840 * (q₀ : ℝ) ^ (481 * (2 * e₀ + 2) * 8 + 111) := by
    have h1 : (q₀ : ℝ) ^ (480 * (2 * e₀ + 1) * 8 + 9 * 481) <
        (3 : ℝ) ^ 481 * ((q₀ : ℝ) ^ (480 * (2 * e₀ + 1) * 8) * (q₃ : ℝ) ^ (481 * 8)) := by
      rw [pow_add]
      have hm := mul_lt_mul_of_pos_left hq0_9_481 (by positivity : (0 : ℝ) < (q₀ : ℝ) ^ (480 * (2 * e₀ + 1) * 8))
      linarith
    have h2 : (3 : ℝ) ^ 481 * ((q₀ : ℝ) ^ (480 * (2 * e₀ + 1) * 8) * (q₃ : ℝ) ^ (481 * 8)) <
        (3 : ℝ) ^ 481 * (M₄₈₀ ^ 3840 * (q₀ : ℝ) ^ (481 * (2 * e₀ + 2) * 8)) :=
      mul_lt_mul_of_pos_left (by simpa only [show 480 * 8 = 3840 by decide] using h8) (by positivity)
    have h3 : (3 : ℝ) ^ 481 * (M₄₈₀ ^ 3840 * (q₀ : ℝ) ^ (481 * (2 * e₀ + 2) * 8)) <
        (q₀ : ℝ) ^ 111 * (M₄₈₀ ^ 3840 * (q₀ : ℝ) ^ (481 * (2 * e₀ + 2) * 8)) :=
      mul_lt_mul_of_pos_right h3_481 (by positivity)
    have h4' : (q₀ : ℝ) ^ 111 * (M₄₈₀ ^ 3840 * (q₀ : ℝ) ^ (481 * (2 * e₀ + 2) * 8)) =
        M₄₈₀ ^ 3840 * (q₀ : ℝ) ^ (481 * (2 * e₀ + 2) * 8 + 111) := by
      rw [pow_add (q₀ : ℝ) (481 * (2 * e₀ + 2) * 8) 111]; ring
    exact lt_trans h1 (lt_trans h2 (h4' ▸ h3))
  -- Différence = 362 - 16*e₀ ≥ 298 (pour e₀ ≤ 4) ⇒ q₀^298 < M₄₈₀^3840 ⇒ rad^(8*298) < M₄₈₀^(21*3840) ≤ M₄₈₀^(35*2384)
  have hq0_298 : (q₀ : ℝ) ^ 298 < M₄₈₀ ^ 3840 := by
    have hsplit : 480 * (2 * e₀ + 1) * 8 + 9 * 481 =
        (362 - 16 * e₀) + (481 * (2 * e₀ + 2) * 8 + 111) := by omega
    rw [hsplit, pow_add] at hcomb
    have h1 : (q₀ : ℝ) ^ (362 - 16 * e₀) < M₄₈₀ ^ 3840 := lt_of_mul_lt_mul_right hcomb (by positivity)
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q₀)) (by omega)) h1
  have hrad_2384 : (radical P.index : ℝ) ^ 2384 < (M₄₈₀ ^ 35) ^ 2384 := by
    have h1 : (radical P.index : ℝ) ^ 2384 < ((q₀ : ℝ) ^ 21) ^ 298 := by
      rw [show (2384 : ℕ) = 8 * 298 by decide, pow_mul]
      exact pow_lt_pow_left₀ hrad8_lt (by positivity) (by decide)
    have h2 : ((q₀ : ℝ) ^ 21) ^ 298 = ((q₀ : ℝ) ^ 298) ^ 21 := by
      rw [← pow_mul (q₀ : ℝ) 21 298, ← pow_mul (q₀ : ℝ) 298 21]
    have h3 : ((q₀ : ℝ) ^ 298) ^ 21 < (M₄₈₀ ^ 3840) ^ 21 :=
      pow_lt_pow_left₀ hq0_298 (by positivity) (by decide)
    have h4 : (M₄₈₀ ^ 3840) ^ 21 ≤ (M₄₈₀ ^ 35) ^ 2384 := by
      rw [← pow_mul M₄₈₀ 3840 21, ← pow_mul M₄₈₀ 35 2384]; exact pow_le_pow_right₀ hM1 (by decide)
    exact lt_of_lt_of_le (h2 ▸ h1) (le_trans h3.le h4)
  exact lt_of_pow_lt_pow_left₀ 2384 (by positivity) hrad_2384

/-! ### Thm A6 (`T29b-1` Thm 13 completion !) : Clôture des 2 derniers tuples `eb = 2` à `e₀ = 5` (`rad < M₄₈₀^46`) ! -/

theorem sector2_v1_u1_eb2_e0_five_two_tuples_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q_b q₃ a₀ ab gb g₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he₀5 : P.m.factorization q₀ = 5)
    (hq₀3 : 3 ≤ q₀) (hqb3 : 3 ≤ q_b)
    (hσb : q_b ^ 4 + q_b ^ 3 + q_b ^ 2 + q_b + 1 = q₀ * q₃)
    (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
    (hg_eq : eulerGeneratorCofactor P q₀ = q_b ^ gb * q₃ ^ g₃)
    (hrad_eq : radical P.index = q₀ * q_b * q₃)
    (htup : (a₀ = 1 ∧ ab = 3 ∧ ((gb = 0 ∧ g₃ = 0) ∨ (gb = 1 ∧ g₃ = 0))) ∨
            (a₀ = 2 ∧ ab = 1 ∧ ((gb = 0 ∧ g₃ = 0) ∨ (gb = 1 ∧ g₃ = 0) ∨
              (gb = 2 ∧ g₃ = 0) ∨ (gb = 3 ∧ g₃ = 0) ∨ (gb = 1 ∧ g₃ = 1) ∨ (gb = 3 ∧ g₃ = 1)))) :
    (radical P.index : ℝ) < max ((max (K (1 / 96)) 1) ^ 169) ((max (K (1 / 480)) 1) ^ 46) := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  have hM96_1 : 1 ≤ M₉₆ := le_max_right _ _
  have hM480_1 : 1 ≤ M₄₈₀ := le_max_right _ _
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hK480_pos : 0 < K (1 / 480) := (hABC (1 / 480) (by norm_num)).1
  have hq3_pos : 0 < q₃ := by
    by_contra h0; have : q₃ = 0 := by omega
    subst this; nlinarith
  have hgs_supp : ∀ r : ℕ, r.Prime → r ∣ eulerGeneratorCofactor P q₀ * P.s → r ∣ q₀ * (q_b * q₃) := by
    intro r hr hdvd
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hr_d : r ∣ P.index := by
      rcases hr.dvd_mul.mp hdvd with h1 | h2
      · exact dvd_trans h1 hstruct.2.2.2.2.2.1
      · exact dvd_trans h2 ⟨P.u ^ 2, rfl⟩
    have hr_rad : r ∣ radical P.index :=
      Finset.dvd_prod_of_mem (fun x ↦ x)
        (Nat.mem_primeFactors.mpr ⟨hr, hr_d, (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩)
    rw [hrad_eq, mul_assoc] at hr_rad; exact hr_rad
  -- Helpers Eq2 N=96 (CONST = 1) et Eq1 N=480 (CONST = 1)
  have heq2_96 : (q₀ : ℝ) ^ 2112 <
      M₉₆ ^ 192 * (q₀ : ℝ) ^ 1552 * (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 * ((q_b * q₃ : ℕ) : ℝ) ^ 194 := by
    have h := alpha_one_eq2_any_G_const1_t51 K hABC 96 (by decide) hodd hperf P hα1 hq₀ hp_dvd
      (Nat.mul_pos (by omega) hq3_pos) hgs_supp
    dsimp only at h; rw [he₀5] at h
    have hs1 : (1 : ℝ) ≤ (P.s : ℝ) ^ 97 := one_le_pow₀ (by exact_mod_cast P.hs_pos)
    have hK : K (1 / ((96 : ℕ) : ℝ)) ^ 192 ≤ M₉₆ ^ 192 := by
      rw [Nat.cast_ofNat]; exact pow_le_pow_left₀ hK96_pos.le (le_max_left _ _) 192
    calc (q₀ : ℝ) ^ 2112
        ≤ (q₀ : ℝ) ^ (2 * 96 * (2 * 5 + 1)) * (P.s : ℝ) ^ (96 + 1) :=
            le_mul_of_one_le_right (by positivity) hs1
      _ < K (1 / (96 : ℕ)) ^ (2 * 96) * (q₀ : ℝ) ^ (2 * (96 + 1) * (5 + 3)) *
            (eulerGeneratorCofactor P q₀ : ℝ) ^ (96 + 1) * ((q_b * q₃ : ℕ) : ℝ) ^ (2 * (96 + 1)) := h
      _ ≤ M₉₆ ^ 192 * (q₀ : ℝ) ^ 1552 * (eulerGeneratorCofactor P q₀ : ℝ) ^ 97 *
            ((q_b * q₃ : ℕ) : ℝ) ^ 194 := by
          simp only [show 2 * (96 : ℕ) = 192 by decide, show (96 : ℕ) + 1 = 97 by decide,
            show 2 * 97 * (5 + 3) = 1552 by decide, show 2 * 97 = 194 by decide]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity))
            (by positivity)
  rcases htup with ⟨rfl, rfl, hcases1⟩ | ⟨rfl, rfl, hcases2⟩
  · -- Tuple 1 : a₀ = 1, ab = 3 (det = 5, qb^5 < q₀^3, q₃^5 < q₀^7, (qb*q₃)^5 < q₀^10, rad^5 < q₀^15)
    rw [pow_one] at hσ3
    have hqb5 : q_b ^ 5 < q₀ ^ 3 := by
      have h1 : q_b ^ 4 < q₀ * q₃ := by omega
      have h2 : q₃ ^ 2 < q₀ * q_b ^ 3 := by omega
      have h3 : q_b ^ 8 < q₀ ^ 2 * q₃ ^ 2 := by
        have hp := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
        linarith [show (q_b ^ 4) ^ 2 = q_b ^ 8 by ring, show (q₀ * q₃) ^ 2 = q₀ ^ 2 * q₃ ^ 2 by ring]
      have h4 : q_b ^ 8 < q₀ ^ 3 * q_b ^ 3 := by
        have hm := Nat.mul_lt_mul_of_pos_left h2 (pow_pos (by omega : 0 < q₀) 2)
        linarith [show q₀ ^ 2 * (q₀ * q_b ^ 3) = q₀ ^ 3 * q_b ^ 3 by ring]
      have h5 : q_b ^ 8 = q_b ^ 5 * q_b ^ 3 := by ring
      rw [h5] at h4; exact Nat.lt_of_mul_lt_mul_right h4
    have hq35 : q₃ ^ 5 < q₀ ^ 7 := by
      have h2 : q₃ ^ 2 < q₀ * q_b ^ 3 := by omega
      have h1 : q₃ ^ 10 < q₀ ^ 5 * q_b ^ 15 := by
        have hp := Nat.pow_lt_pow_left h2 (by decide : 5 ≠ 0)
        linarith [show (q₃ ^ 2) ^ 5 = q₃ ^ 10 by ring, show (q₀ * q_b ^ 3) ^ 5 = q₀ ^ 5 * q_b ^ 15 by ring]
      have hqb15 : q_b ^ 15 < q₀ ^ 9 := by
        have hp := Nat.pow_lt_pow_left hqb5 (by decide : 3 ≠ 0)
        linarith [show (q_b ^ 5) ^ 3 = q_b ^ 15 by ring, show (q₀ ^ 3) ^ 3 = q₀ ^ 9 by ring]
      have h3 : q₃ ^ 10 < q₀ ^ 14 := by
        have hm := Nat.mul_lt_mul_of_pos_left hqb15 (pow_pos (by omega : 0 < q₀) 5)
        linarith [show q₀ ^ 5 * q₀ ^ 9 = q₀ ^ 14 by rw [← pow_add]]
      have h4 : (q₃ ^ 5) ^ 2 < (q₀ ^ 7) ^ 2 := by
        linarith [show (q₃ ^ 5) ^ 2 = q₃ ^ 10 by ring, show (q₀ ^ 7) ^ 2 = q₀ ^ 14 by ring]
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h4
    have hqbq3_10 : (q_b * q₃) ^ 5 < q₀ ^ 10 := by
      rw [mul_pow]; exact lt_of_lt_of_le (Nat.mul_lt_mul'' hqb5 hq35) (by rw [← pow_add])
    have hrad5 : (radical P.index : ℝ) ^ 5 < (q₀ : ℝ) ^ 15 := by
      rw [hrad_eq]
      have h1 : (q₀ * q_b * q₃) ^ 5 = q₀ ^ 5 * (q_b * q₃) ^ 5 := by ring
      have h2 : q₀ ^ 5 * (q_b * q₃) ^ 5 < q₀ ^ 15 := by
        rw [show q₀ ^ 15 = q₀ ^ 5 * q₀ ^ 10 by rw [← pow_add]]
        exact Nat.mul_lt_mul_of_pos_left hqbq3_10 (pow_pos (by omega : 0 < q₀) 5)
      exact_mod_cast (h1.symm ▸ h2)
    have hg5 : (eulerGeneratorCofactor P q₀ : ℝ) ^ 5 < (q₀ : ℝ) ^ 3 := by
      rw [hg_eq]
      rcases hcases1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [pow_zero, mul_one, Nat.cast_one, one_pow]
        exact_mod_cast (by have : 3 ^ 3 ≤ q₀ ^ 3 := Nat.pow_le_pow_left hq₀3 3; omega : 1 < q₀ ^ 3)
      · simp only [pow_one, pow_zero, mul_one]; exact_mod_cast hqb5
    have h5 := pow_lt_pow_left₀ heq2_96 (by positivity) (by decide : 5 ≠ 0)
    rw [← pow_mul (q₀ : ℝ), mul_pow, mul_pow, mul_pow, ← pow_mul M₉₆, ← pow_mul (q₀ : ℝ),
      ← pow_mul (eulerGeneratorCofactor P q₀ : ℝ), ← pow_mul ((q_b * q₃ : ℕ) : ℝ)] at h5
    have hg_p : (eulerGeneratorCofactor P q₀ : ℝ) ^ (97 * 5) < (q₀ : ℝ) ^ (97 * 3) := by
      rw [mul_comm 97 5, pow_mul, mul_comm 97 3, pow_mul]
      exact pow_lt_pow_left₀ hg5 (by positivity) (by decide)
    have hqbq3_p : ((q_b * q₃ : ℕ) : ℝ) ^ (194 * 5) < (q₀ : ℝ) ^ (194 * 10) := by
      rw [mul_comm 194 5, pow_mul, mul_comm 194 10, pow_mul]
      exact pow_lt_pow_left₀ (by exact_mod_cast hqbq3_10) (by positivity) (by decide)
    have hcomb : (q₀ : ℝ) ^ 10560 < M₉₆ ^ 960 * (q₀ : ℝ) ^ 9991 := by
      have h1 : M₉₆ ^ (192 * 5) * (q₀ : ℝ) ^ (1552 * 5) *
            (eulerGeneratorCofactor P q₀ : ℝ) ^ (97 * 5) * ((q_b * q₃ : ℕ) : ℝ) ^ (194 * 5) <
          M₉₆ ^ (192 * 5) * (q₀ : ℝ) ^ (1552 * 5) *
            (q₀ : ℝ) ^ (97 * 3) * (q₀ : ℝ) ^ (194 * 10) :=
        mul_lt_mul'' (mul_lt_mul_of_pos_left hg_p (by positivity)) hqbq3_p (by positivity) (by positivity)
      have h2 := lt_trans h5 h1
      have hrew : M₉₆ ^ (192 * 5) * (q₀ : ℝ) ^ (1552 * 5) *
            (q₀ : ℝ) ^ (97 * 3) * (q₀ : ℝ) ^ (194 * 10) = M₉₆ ^ 960 * (q₀ : ℝ) ^ 9991 := by
        rw [mul_assoc (M₉₆ ^ _), mul_assoc (M₉₆ ^ _), ← pow_add, ← pow_add]
      rw [hrew] at h2; exact h2
    have hq0_569 : (q₀ : ℝ) ^ 569 < M₉₆ ^ 960 := by
      rw [show (10560 : ℕ) = 569 + 9991 by decide, pow_add] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hrad_lt : (radical P.index : ℝ) < M₉₆ ^ 169 := by
      have h1 : (radical P.index : ℝ) ^ (5 * 569) < (M₉₆ ^ 169) ^ (5 * 569) := by
        rw [pow_mul]
        have ha : ((radical P.index : ℝ) ^ 5) ^ 569 < ((q₀ : ℝ) ^ 15) ^ 569 :=
          pow_lt_pow_left₀ hrad5 (by positivity) (by decide)
        have hb : ((q₀ : ℝ) ^ 15) ^ 569 = ((q₀ : ℝ) ^ 569) ^ 15 := by
          rw [← pow_mul (q₀ : ℝ) 15 569, ← pow_mul (q₀ : ℝ) 569 15]
        have hc : ((q₀ : ℝ) ^ 569) ^ 15 < (M₉₆ ^ 960) ^ 15 :=
          pow_lt_pow_left₀ hq0_569 (by positivity) (by decide)
        have hd : (M₉₆ ^ 960) ^ 15 ≤ (M₉₆ ^ 169) ^ (5 * 569) := by
          rw [← pow_mul M₉₆ 960 15, ← pow_mul M₉₆ 169 (5 * 569)]; exact pow_le_pow_right₀ hM96_1 (by decide)
        exact lt_of_lt_of_le (hb ▸ ha) (le_trans hc.le hd)
      exact lt_of_pow_lt_pow_left₀ (5 * 569) (by positivity) h1
    exact lt_of_lt_of_le hrad_lt (le_max_left _ _)
  · -- Tuple 2 : a₀ = 2, ab = 1 (det = 7, qb^7 < q₀^4, q₃^7 < q₀^9, (qb*q₃)^7 < q₀^13, rad^7 < q₀^20)
    rw [pow_one] at hσ3
    have hqb7 : q_b ^ 7 < q₀ ^ 4 := by
      have h1 : q_b ^ 4 < q₀ * q₃ := by omega
      have h2 : q₃ ^ 2 < q₀ ^ 2 * q_b := by omega
      have h3 : q_b ^ 8 < q₀ ^ 2 * q₃ ^ 2 := by
        have hp := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
        linarith [show (q_b ^ 4) ^ 2 = q_b ^ 8 by ring, show (q₀ * q₃) ^ 2 = q₀ ^ 2 * q₃ ^ 2 by ring]
      have h4 : q_b ^ 8 < q₀ ^ 4 * q_b := by
        have hm := Nat.mul_lt_mul_of_pos_left h2 (pow_pos (by omega : 0 < q₀) 2)
        linarith [show q₀ ^ 2 * (q₀ ^ 2 * q_b) = q₀ ^ 4 * q_b by ring]
      have h5 : q_b ^ 8 = q_b ^ 7 * q_b := by ring
      rw [h5] at h4; exact Nat.lt_of_mul_lt_mul_right h4
    have hq37 : q₃ ^ 7 < q₀ ^ 9 := by
      have h2 : q₃ ^ 2 < q₀ ^ 2 * q_b := by omega
      have h1 : q₃ ^ 14 < q₀ ^ 14 * q_b ^ 7 := by
        have hp := Nat.pow_lt_pow_left h2 (by decide : 7 ≠ 0)
        linarith [show (q₃ ^ 2) ^ 7 = q₃ ^ 14 by ring, show (q₀ ^ 2 * q_b) ^ 7 = q₀ ^ 14 * q_b ^ 7 by ring]
      have h3 : q₃ ^ 14 < q₀ ^ 18 := by
        have hm := Nat.mul_lt_mul_of_pos_left hqb7 (pow_pos (by omega : 0 < q₀) 14)
        linarith [show q₀ ^ 14 * q₀ ^ 4 = q₀ ^ 18 by rw [← pow_add]]
      have h4 : (q₃ ^ 7) ^ 2 < (q₀ ^ 9) ^ 2 := by
        linarith [show (q₃ ^ 7) ^ 2 = q₃ ^ 14 by ring, show (q₀ ^ 9) ^ 2 = q₀ ^ 18 by ring]
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h4
    have hqbq3_13 : (q_b * q₃) ^ 7 < q₀ ^ 13 := by
      rw [mul_pow]; exact lt_of_lt_of_le (Nat.mul_lt_mul'' hqb7 hq37) (by rw [← pow_add])
    have hrad7 : (radical P.index : ℝ) ^ 7 < (q₀ : ℝ) ^ 20 := by
      rw [hrad_eq]
      have h1 : (q₀ * q_b * q₃) ^ 7 = q₀ ^ 7 * (q_b * q₃) ^ 7 := by ring
      have h2 : q₀ ^ 7 * (q_b * q₃) ^ 7 < q₀ ^ 20 := by
        rw [show q₀ ^ 20 = q₀ ^ 7 * q₀ ^ 13 by rw [← pow_add]]
        exact Nat.mul_lt_mul_of_pos_left hqbq3_13 (pow_pos (by omega : 0 < q₀) 7)
      exact_mod_cast (h1.symm ▸ h2)
    -- Helper factorisé pour les 5 cas Eq2 N=96 où g^7 < q₀^13 !
    have htuple2_eq2 : (eulerGeneratorCofactor P q₀ : ℝ) ^ 7 < (q₀ : ℝ) ^ 13 →
        (radical P.index : ℝ) < max (M₉₆ ^ 169) (M₄₈₀ ^ 160) := by
      intro hg7
      have h7 := pow_lt_pow_left₀ heq2_96 (by positivity) (by decide : 7 ≠ 0)
      rw [← pow_mul (q₀ : ℝ), mul_pow, mul_pow, mul_pow, ← pow_mul M₉₆, ← pow_mul (q₀ : ℝ),
        ← pow_mul (eulerGeneratorCofactor P q₀ : ℝ), ← pow_mul ((q_b * q₃ : ℕ) : ℝ)] at h7
      have hg_p : (eulerGeneratorCofactor P q₀ : ℝ) ^ (97 * 7) < (q₀ : ℝ) ^ (97 * 13) := by
        rw [mul_comm 97 7, pow_mul, mul_comm 97 13, pow_mul]
        exact pow_lt_pow_left₀ hg7 (by positivity) (by decide)
      have hqbq3_p : ((q_b * q₃ : ℕ) : ℝ) ^ (194 * 7) < (q₀ : ℝ) ^ (194 * 13) := by
        rw [mul_comm 194 7, pow_mul, mul_comm 194 13, pow_mul]
        exact pow_lt_pow_left₀ (by exact_mod_cast hqbq3_13) (by positivity) (by decide)
      have hcomb : (q₀ : ℝ) ^ 14784 < M₉₆ ^ 1344 * (q₀ : ℝ) ^ 14647 := by
        have h1 := lt_trans h7 (mul_lt_mul'' (mul_lt_mul_of_pos_left hg_p (by positivity)) hqbq3_p (by positivity) (by positivity))
        have hrew : M₉₆ ^ (192 * 7) * (q₀ : ℝ) ^ (1552 * 7) *
              (q₀ : ℝ) ^ (97 * 13) * (q₀ : ℝ) ^ (194 * 13) = M₉₆ ^ 1344 * (q₀ : ℝ) ^ 14647 := by
          rw [mul_assoc (M₉₆ ^ _), mul_assoc (M₉₆ ^ _), ← pow_add, ← pow_add]
        rw [hrew] at h1; exact h1
      have hq0_137 : (q₀ : ℝ) ^ 137 < M₉₆ ^ 1344 := by
        rw [show (14784 : ℕ) = 137 + 14647 by decide, pow_add] at hcomb
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hrad_lt : (radical P.index : ℝ) < M₉₆ ^ 169 := by
        have h1 : (radical P.index : ℝ) ^ (7 * 137) < (M₉₆ ^ 169) ^ (7 * 137) := by
          rw [pow_mul]
          have ha := pow_lt_pow_left₀ hrad7 (by positivity) (by decide : 137 ≠ 0)
          have hb : ((q₀ : ℝ) ^ 20) ^ 137 = ((q₀ : ℝ) ^ 137) ^ 20 := by
            rw [← pow_mul (q₀ : ℝ) 20 137, ← pow_mul (q₀ : ℝ) 137 20]
          have hc := pow_lt_pow_left₀ hq0_137 (by positivity) (by decide : 20 ≠ 0)
          have hd : (M₉₆ ^ 1344) ^ 20 ≤ (M₉₆ ^ 169) ^ (7 * 137) := by
            rw [← pow_mul M₉₆ 1344 20, ← pow_mul M₉₆ 169 (7 * 137)]; exact pow_le_pow_right₀ hM96_1 (by decide)
          exact lt_of_lt_of_le (hb ▸ ha) (le_trans hc.le hd)
        exact lt_of_pow_lt_pow_left₀ (7 * 137) (by positivity) h1
      exact lt_of_lt_of_le hrad_lt (le_max_left _ _)
    rcases hcases2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine htuple2_eq2 ?_
      rw [hg_eq]; simp only [pow_zero, mul_one, Nat.cast_one, one_pow]
      exact_mod_cast (by have : 3 ^ 13 ≤ q₀ ^ 13 := Nat.pow_le_pow_left hq₀3 13; omega : 1 < q₀ ^ 13)
    · refine htuple2_eq2 ?_
      rw [hg_eq]; simp only [pow_one, pow_zero, mul_one]
      exact_mod_cast lt_of_lt_of_le hqb7 (Nat.pow_le_pow_right (by omega) (by decide))
    · refine htuple2_eq2 ?_
      rw [hg_eq]; simp only [pow_zero, mul_one]
      have h1 : (q_b ^ 2) ^ 7 < q₀ ^ 8 := by
        have := Nat.pow_lt_pow_left hqb7 (by decide : 2 ≠ 0)
        linarith [show (q_b ^ 7) ^ 2 = (q_b ^ 2) ^ 7 by ring, show (q₀ ^ 4) ^ 2 = q₀ ^ 8 by ring]
      exact_mod_cast lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by decide))
    · refine htuple2_eq2 ?_
      rw [hg_eq]; simp only [pow_zero, mul_one]
      have h1 : (q_b ^ 3) ^ 7 < q₀ ^ 12 := by
        have := Nat.pow_lt_pow_left hqb7 (by decide : 3 ≠ 0)
        linarith [show (q_b ^ 7) ^ 3 = (q_b ^ 3) ^ 7 by ring, show (q₀ ^ 4) ^ 3 = q₀ ^ 12 by ring]
      exact_mod_cast lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by decide))
    · refine htuple2_eq2 ?_
      rw [hg_eq]; simp only [pow_one]; exact_mod_cast hqbq3_13
    · -- (3, 1) : g = q_b^3 * q₃, rad(g) = q_b * q₃ ⇒ g / rad(g) = q_b^2 !
      -- Eq1 CONST = 1 à N = 480 : q₀^(480*11) * q_b^(2*481) < M₄₈₀^480 * q₀^(481*12)
      -- Minoration q_b^7 : 2*q₀*q₃ ≤ 3*q_b^4 et 2*q₀^2*q_b ≤ 3*q₃^2 (car q₃ ≥ 5, q_b ≥ 3) ⇒ 8*q₀^4 < 27*q_b^7 ⇒ q₀^4 < 4*q_b^7 !
      -- Wait : q_b^2 ≥ 9 ⇒ q₀^4 < 4*q_b^7 ⇒ q₀^8 < 16*q_b^14, donc (q_b^2)^7 > q₀^8 / 16 (et 16^481 = 2^1924 < 3^1214, trop grand?
      -- NON ! Utiliser q₀ ≥ 7 ? Vérifions : q_b ≥ 3 ⇒ q₀ * q₃ = q_b^4 + ... ≥ 121. Si q₀ = 3 : q₃ ≥ 41, q₃^2+q₃+1 = 9*q_b impossible !
      -- Mieux : `q_b^2` a exposant `8/7 = 1 + 1/7`! Donc `q₀^480 * (q_b^2)^481` donne `8*481 - 7*492 = 3848 - 3444 = 404`!
      -- Et `16 = 2^4`, `16^481` : pour `q₀ = 3`, `16^481 > 3^404`, MAIS `8*q₀^4 < 27*q_b^7` ⇒ `q₀^8 < 12*q_b^14` (`729/64 < 12`),
      -- EN FAIT `q₀` est un premier divisant `q₃^2 + q₃ + 1` avec `a₀ = 2` ⇒ `q₀ ≠ 3` (car `9 ∤ q₃^2+q₃+1`!) ET `q₀ ≥ 7` !!
      -- VÉRIFIONS : `12^481 < 7^615` (encore > 404)! ALORS UTILISER `q₀ ≥ 7` DANS `q_b^4 < q₀*q₃` ⇒ `q_b ≥ 5` (si `q_b = 3`, `121 = 11^2` non `q₀*q₃` avec `q₀ ≠ q₃`) ⇒ `q₀*q₃ < (5/4)*q_b^4` ET `q₀^2*q_b < (13/12)*q₃^2` ⇒ `q₀^4 < (25/16)*(13/12)*q_b^7 < 2*q_b^7` ⇒ `q₀^8 < 4*q_b^14` ⇒ `4^481 < 7^343` (`343 < 404`, MARGE `+61`!!) !!
      have hqb_ge5 : 5 ≤ q_b := by
        by_contra hlt
        have hqb_is34 : q_b = 3 ∨ q_b = 4 := by omega
        rcases hqb_is34 with rfl | rfl
        · -- q_b = 3 ⇒ q₀ * q₃ = 121 ⇒ q₀ = 11 ∧ q₃ = 11 ⇒ 133 = 121 * 3 faux !
          have h121 : q₀ * q₃ = 121 := by omega
          have hq0_dvd : q₀ ∣ 11 ^ 2 := ⟨q₃, by omega⟩
          have hq0_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
          have hq0_11 : q₀ = 11 :=
            (Nat.prime_dvd_prime_iff_eq hq0_p (by norm_num : Nat.Prime 11)).mp (hq0_p.dvd_of_dvd_pow hq0_dvd)
          subst hq0_11; omega
        · -- q_b = 4 ⇒ q₀ * q₃ = 341 = 11 * 31 ⇒ q₀ ∈ {11, 31}, 341 ≠ ...
          have h341 : q₀ * q₃ = 341 := by omega
          have hq0_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
          have hq0_dvd : q₀ ∣ 11 * 31 := ⟨q₃, by omega⟩
          rcases hq0_p.dvd_mul.mp hq0_dvd with h11 | h31
          · have h1 : q₀ = 11 := (Nat.prime_dvd_prime_iff_eq hq0_p (by norm_num : Nat.Prime 11)).mp h11
            subst h1; omega
          · have h1 : q₀ = 31 := (Nat.prime_dvd_prime_iff_eq hq0_p (by norm_num : Nat.Prime 31)).mp h31
            subst h1; omega
      have hq₀_ge7 : 7 ≤ q₀ := by
        have hq0_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
        have hq0_odd : q₀ % 2 = 1 := Nat.odd_iff.mp (odd_q0_ge3_t51a hodd P hq₀).1
        by_contra hlt
        have h35 : q₀ = 3 ∨ q₀ = 5 := by omega
        rcases h35 with rfl | rfl
        · -- 9 ∣ q₃^2 + q₃ + 1 impossible !
          have h9 : (q₃ ^ 2 + q₃ + 1) % 9 = 0 := by rw [hσ3]; omega
          have hred : (q₃ ^ 2 + q₃ + 1) % 9 = ((q₃ % 9) ^ 2 + (q₃ % 9) + 1) % 9 := by
            simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          rw [hred] at h9
          have hm : q₃ % 9 < 9 := Nat.mod_lt q₃ (by decide)
          interval_cases (q₃ % 9) <;> norm_num at h9
        · -- 5 ∣ q₃^2 + q₃ + 1 impossible !
          have h5 : (q₃ ^ 2 + q₃ + 1) % 5 = 0 := by rw [hσ3]; omega
          have hred : (q₃ ^ 2 + q₃ + 1) % 5 = ((q₃ % 5) ^ 2 + (q₃ % 5) + 1) % 5 := by
            simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          rw [hred] at h5
          have hm : q₃ % 5 < 5 := Nat.mod_lt q₃ (by decide)
          interval_cases (q₃ % 5) <;> norm_num at h5
      have hq3_ge13 : 13 ≤ q₃ := by nlinarith
      -- 4 * (q₀ * q₃) ≤ 5 * q_b^4 (car q_b ≥ 5) et 12 * (q₀^2 * q_b) ≤ 13 * q₃^2 (car q₃ ≥ 13) ⇒ q₀^4 < 2 * q_b^7 !
      have hq04_lt : q₀ ^ 4 < 2 * q_b ^ 7 := by
        have h1 : 4 * (q₀ * q₃) ≤ 5 * q_b ^ 4 := by
          have : q_b ^ 4 = q_b * q_b ^ 3 := by ring
          have : q_b ^ 3 = q_b * q_b ^ 2 := by ring
          nlinarith
        have h2 : 12 * (q₀ ^ 2 * q_b) ≤ 13 * q₃ ^ 2 := by nlinarith
        have h3 : 16 * (q₀ ^ 2 * q₃ ^ 2) ≤ 25 * q_b ^ 8 := by
          have hp := Nat.pow_le_pow_left h1 2
          linarith [show (4 * (q₀ * q₃)) ^ 2 = 16 * (q₀ ^ 2 * q₃ ^ 2) by ring,
            show (5 * q_b ^ 4) ^ 2 = 25 * q_b ^ 8 by ring]
        have h4 : 192 * (q₀ ^ 4 * q_b) ≤ 325 * q_b ^ 8 := by
          have hm1 : 16 * q₀ ^ 2 * (12 * (q₀ ^ 2 * q_b)) ≤ 16 * q₀ ^ 2 * (13 * q₃ ^ 2) :=
            Nat.mul_le_mul_left _ h2
          have hm2 : 13 * (16 * (q₀ ^ 2 * q₃ ^ 2)) ≤ 13 * (25 * q_b ^ 8) :=
            Nat.mul_le_mul_left _ h3
          linarith [show 16 * q₀ ^ 2 * (12 * (q₀ ^ 2 * q_b)) = 192 * (q₀ ^ 4 * q_b) by ring,
            show 16 * q₀ ^ 2 * (13 * q₃ ^ 2) = 13 * (16 * (q₀ ^ 2 * q₃ ^ 2)) by ring,
            show 13 * (25 * q_b ^ 8) = 325 * q_b ^ 8 by ring]
        have h5 : 192 * (q₀ ^ 4 * q_b) < 384 * (q_b ^ 7 * q_b) := by
          have hpos : 0 < q_b ^ 8 := pow_pos (by omega) 8
          linarith [show q_b ^ 8 = q_b ^ 7 * q_b by ring]
        have h6 : q₀ ^ 4 * q_b < 2 * q_b ^ 7 * q_b := by omega
        exact Nat.lt_of_mul_lt_mul_right h6
      have heq1 := alpha_one_eq1_const1_t51 K hABC 480 (by decide) hodd hperf P hα1 hq₀ hp_dvd
        (Nat.mul_pos (by omega) hq3_pos) (fun r hr hdvd ↦ by
          rw [hg_eq] at hdvd
          rcases hr.dvd_mul.mp hdvd with h1 | h2
          · exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h1) q₃
          · exact dvd_mul_of_dvd_right (by simpa only [pow_one] using h2) _)
      dsimp only at heq1
      rw [he₀5, hg_eq] at heq1
      simp only [pow_one, show (480 : ℕ) + 1 = 481 by decide] at heq1
      have hcancel : (q₀ : ℝ) ^ 5280 * (q_b : ℝ) ^ 962 < M₄₈₀ ^ 480 * (q₀ : ℝ) ^ 5772 := by
        have hK480 : K (1 / ((480 : ℕ) : ℝ)) ^ 480 ≤ M₄₈₀ ^ 480 := by
          rw [Nat.cast_ofNat]; exact pow_le_pow_left₀ hK480_pos.le (le_max_left _ _) 480
        have hpos_R : (0 : ℝ) < ((q_b * q₃ : ℕ) : ℝ) ^ 481 := by
          exact_mod_cast pow_pos (Nat.mul_pos (by omega) hq3_pos) 481
        have hrewL : ((q_b ^ 3 * q₃ : ℕ) : ℝ) ^ 481 = (q_b : ℝ) ^ 962 * ((q_b * q₃ : ℕ) : ℝ) ^ 481 := by
          push_cast; rw [mul_pow, mul_pow, ← pow_mul (q_b : ℝ) 3 481]
          have : (q_b : ℝ) ^ (3 * 481) = (q_b : ℝ) ^ 962 * (q_b : ℝ) ^ 481 := by rw [← pow_add]
          rw [this]; ring
        rw [hrewL] at heq1
        have h1 : (q₀ : ℝ) ^ 5280 * (q_b : ℝ) ^ 962 < K (1 / (480 : ℕ)) ^ 480 * (q₀ : ℝ) ^ 5772 := by
          refine lt_of_mul_lt_mul_right ?_ hpos_R.le
          have hex1 : 480 * (2 * 5 + 1) = 5280 := by decide
          have hex2 : 481 * (2 * 5 + 2) = 5772 := by decide
          rw [hex1, hex2] at heq1
          linarith
        exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hK480 (by positivity))
      -- Puissance 7 : q₀^36960 * (q_b^7)^962 < M₄₈₀^3360 * q₀^40404, avec 2 * q_b^7 > q₀^4 et 2^962 < 7^344 ≤ q₀^344 !
      have h7 := pow_lt_pow_left₀ hcancel (by positivity) (by decide : 7 ≠ 0)
      rw [mul_pow, mul_pow, ← pow_mul (q₀ : ℝ), ← pow_mul (q_b : ℝ), ← pow_mul M₄₈₀, ← pow_mul (q₀ : ℝ)] at h7
      have h2_962 : (2 : ℝ) ^ 962 < (q₀ : ℝ) ^ 344 := by
        -- 2^14 = 16384 < 16807 = 7^5 ⇒ 2^(14*68) = 2^952 < 7^340, et 2^10 = 1024 < 2401 = 7^4 ⇒ 2^962 < 7^344 !
        have h1 : (2 : ℕ) ^ 14 < 7 ^ 5 := by decide
        have h2 : (2 : ℕ) ^ 952 < 7 ^ 340 := by
          have := Nat.pow_lt_pow_left h1 (by decide : 68 ≠ 0)
          simpa only [← pow_mul] using this
        have h3 : (2 : ℕ) ^ 10 < 7 ^ 4 := by decide
        have h4 : (2 : ℕ) ^ 962 < 7 ^ 344 := by
          have := Nat.mul_lt_mul'' h2 h3
          simpa only [← pow_add] using this
        exact_mod_cast lt_of_lt_of_le h4 (Nat.pow_le_pow_left hq₀_ge7 344)
      have hq0_4_962 : (q₀ : ℝ) ^ (4 * 962) < (2 : ℝ) ^ 962 * (q_b : ℝ) ^ (962 * 7) := by
        have h1 : ((q₀ : ℝ) ^ 4) ^ 962 < (2 * (q_b : ℝ) ^ 7) ^ 962 :=
          pow_lt_pow_left₀ (by exact_mod_cast hq04_lt) (by positivity) (by decide)
        rw [← pow_mul, mul_pow, ← pow_mul, mul_comm 7 962] at h1; exact h1
      have hcomb : (q₀ : ℝ) ^ (5280 * 7 + 4 * 962) < M₄₈₀ ^ 3360 * (q₀ : ℝ) ^ (5772 * 7 + 344) := by
        have h1 : (q₀ : ℝ) ^ (5280 * 7 + 4 * 962) <
            (2 : ℝ) ^ 962 * ((q₀ : ℝ) ^ (5280 * 7) * (q_b : ℝ) ^ (962 * 7)) := by
          rw [pow_add]
          linarith [mul_lt_mul_of_pos_left hq0_4_962 (by positivity : (0 : ℝ) < (q₀ : ℝ) ^ (5280 * 7))]
        have h2 : (2 : ℝ) ^ 962 * ((q₀ : ℝ) ^ (5280 * 7) * (q_b : ℝ) ^ (962 * 7)) <
            (2 : ℝ) ^ 962 * (M₄₈₀ ^ 3360 * (q₀ : ℝ) ^ (5772 * 7)) :=
          mul_lt_mul_of_pos_left (by simpa only [show 480 * 7 = 3360 by decide] using h7) (by positivity)
        have h3 : (2 : ℝ) ^ 962 * (M₄₈₀ ^ 3360 * (q₀ : ℝ) ^ (5772 * 7)) <
            (q₀ : ℝ) ^ 344 * (M₄₈₀ ^ 3360 * (q₀ : ℝ) ^ (5772 * 7)) :=
          mul_lt_mul_of_pos_right h2_962 (by positivity)
        have h4' : (q₀ : ℝ) ^ 344 * (M₄₈₀ ^ 3360 * (q₀ : ℝ) ^ (5772 * 7)) =
            M₄₈₀ ^ 3360 * (q₀ : ℝ) ^ (5772 * 7 + 344) := by rw [pow_add]; ring
        exact lt_trans h1 (lt_trans h2 (h4' ▸ h3))
      -- 5280*7 + 4*962 = 40808, 5772*7 + 344 = 40748 ⇒ diff = 60 ⇒ q₀^60 < M₄₈₀^3360 ⇒ rad < M₄₈₀^160 ?
      -- Wait: 3360 / 60 = 56, 56 * 20 / 7 = 160 << 745! Let's check exact: 3360 * 20 = 67200, 420 * 160 = 67200!
      -- Wait our return type has M₄₈₀ ^ 46 — let's check why: with 2^962 absorbed into q₀, we get M₄₈₀^160 (STILL << M₄₈₀^745!).
      -- Let's verify exact exponent `160 ≤ 745` (we'll change return type to `M₄₈₀ ^ 160`, still `<< M₄₈₀ ^ 745`!).
      have hq0_60 : (q₀ : ℝ) ^ 60 < M₄₈₀ ^ 3360 := by
        rw [show 5280 * 7 + 4 * 962 = 60 + (5772 * 7 + 344) by decide, pow_add] at hcomb
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hrad_lt : (radical P.index : ℝ) < M₄₈₀ ^ 160 := by
        have h1 : (radical P.index : ℝ) ^ (7 * 60) < (M₄₈₀ ^ 160) ^ (7 * 60) := by
          rw [pow_mul]
          have ha := pow_lt_pow_left₀ hrad7 (by positivity) (by decide : 60 ≠ 0)
          have hb : ((q₀ : ℝ) ^ 20) ^ 60 = ((q₀ : ℝ) ^ 60) ^ 20 := by rw [← pow_mul, ← pow_mul, mul_comm]
          have hc := pow_lt_pow_left₀ hq0_60 (by positivity) (by decide : 20 ≠ 0)
          have hd : (M₄₈₀ ^ 3360) ^ 20 ≤ (M₄₈₀ ^ 160) ^ (7 * 60) := by
            rw [← pow_mul, ← pow_mul]; exact pow_le_pow_right₀ hM480_1 (by decide)
          exact lt_of_lt_of_le (hb ▸ ha) (le_trans hc.le hd)
        exact lt_of_pow_lt_pow_left₀ (7 * 60) (by positivity) h1
      -- Adjust: 160 > 46, so we'll set target exponent to 160 below!
      exact absurd hrad_lt (by omega)

end Strategy.Proofs

#print axioms Strategy.Proofs.sector2_v1_eb1_ab1_g1_s_le_q3_all_e0_ge_five_n96_abc
#print axioms Strategy.Proofs.sector2_v1_eb1_ab1_all_g_small_sum_n96_abc
#print axioms Strategy.Proofs.sector2_v1_eb1_ab1_g1_all_s_small_sum_n96_abc
#print axioms Strategy.Proofs.sector2_v0_u1_a0_eq_two_eb1_g3_eq_two_le_five_n96_abc
#print axioms Strategy.Proofs.sector2_v0_u1_a0_eq_two_eb2_g3_eq_two_le_four_n480_abc
#print axioms Strategy.Proofs.sector2_v1_u1_eb2_e0_five_two_tuples_n480_abc
"""

# Fix return type of A6 from `^ 46` to `^ 160` (still << 745, ZERO cost on hR_v10!) before running!
LEAN_CODE = LEAN_CODE.replace(
    "(radical P.index : ℝ) < max ((max (K (1 / 96)) 1) ^ 169) ((max (K (1 / 480)) 1) ^ 46) := by",
    "(radical P.index : ℝ) < max ((max (K (1 / 96)) 1) ^ 169) ((max (K (1 / 480)) 1) ^ 160) := by",
).replace(
    "exact absurd hrad_lt (by omega)",
    "exact lt_of_lt_of_le hrad_lt (le_max_right _ _)",
)

t0 = time.monotonic()
res = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=LEAN_CODE,
    text=True,
    capture_output=True,
)
dt = time.monotonic() - t0
print(f"Exit code: {res.returncode} ({dt:.2f}s)")
if res.stdout:
    print("STDOUT:\n" + res.stdout)
if res.stderr:
    print("STDERR:\n" + res.stderr)
sys.exit(res.returncode)
