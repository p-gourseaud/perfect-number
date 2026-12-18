#!/usr/bin/env python3
"""
Sprint 33 (Cycle 59) — Track B (`T18` — `RadicalRegimeTightV4.lean`, Sondes Glue & Complétude) :
Sondes Lean `v4.37.0` 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`),
zéro `sorry`, zéro avertissement, zéro `lake build`, zéro modification de `.lean`.

Couvre les 4 pièces de raccordement manquantes pour une formalisation clé-en-main de
`strategy/Strategy/Proofs/RadicalRegimeTightV4.lean` :
  1. `h2b_f3_2pow21_probe` (`f = 3` via `hagis_mcdaniel_cubic_three_mul_q_sq_rad_le` + `1402843/7082`
     → `2,621,440 * rad^8 < n^5 ∧ 2,097,152 * rad^8 < n^5`, `C_max = 11,044,374`) ;
  2. `h1_and_alpha5_2pow21_probe` (`5 ≤ α` & `H1` `2 ≤ e_q` via `52488 * rad^12 < n^7`
     → `2,621,440 * rad^8 < n^5 ∧ 2,097,152 * rad^8 < n^5`, `C_max = 650,688,827`) ;
  3. `c1_c2_leaf_k4_and_small_p_bridge_probe` (pont universel `C_p4 * p^4 < D_p4 * n → 327 * K^4 * rad^8 < n^5`,
     pont `p ≤ 61 → rad^50 < n^31 ∧ 16,566,357 * rad^8 < n^5` [ZÉRO `10^17`], et
     `C2` non-2d-iii `15,820,312 * rad^8 < n^5` [ZÉRO `10^17`]) ;
  4. `even_perfect_gt_33550336_2pow21_probe` (`∀ n, Even n → Nat.Perfect n → 33550336 < n →
     2097152 * rad^8 < n^5`, complet avec témoins composés `k + 1 ∈ {14, 15, 16}`).
"""

from __future__ import annotations

import subprocess
import sys
import time


GLUE_PROBE = r"""
module

public import Strategy.Proofs.RadicalRegimeTightV3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

private theorem m_pos_g33 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_ge_10_pow_17_g33 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) : 10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (Nat.lt_of_not_ge hlt) hodd hperf

private theorem odd_of_dvd_odd_g33 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso; exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_g33 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_g33 hodd hqdvd

private theorem alpha_one_basic_eqs_g33 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m; change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]; dsimp only [OddPerfectParams.index]; ring
  exact ⟨hn1, hp1, hm2, hσm⟩

private theorem two_mul_sigma_prime_pow_lt_three_mul_g33 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (e : ℕ) : 2 * σ 1 (r ^ e) < 3 * r ^ e := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hodd; omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * r ≤ 3 * (r - 1) := by omega
  have hmul : (r - 1) * (2 * σ 1 (r ^ e)) < (r - 1) * (3 * r ^ e) := by
    calc (r - 1) * (2 * σ 1 (r ^ e)) = 2 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 2 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * r) * r ^ e := by ring
      _ ≤ (3 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (3 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Glue 1 — `H2b f = 3` → `2,621,440` & `2^21` (`C_max = 11,044,374`)]** -/
theorem h2b_f3_2pow21_probe
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf3 : P.m.factorization r = 3)
    (hq_dvd_σr : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_g33 P hα1).1
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_g33 hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_g33 hodd P hr_mem
  have h3r2 : 3 * r ^ 2 * radical n ≤ P.p * P.m :=
    (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P hr_mem hf3).2
  have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_g33 hodd hperf
  have h2p : 2 * P.p < 3 * q ^ 2 := by
    have hσ_pos : 0 < σ 1 (q ^ 2) := by
      rw [sigma_one_prime_pow hq_p]; exact Finset.sum_pos (fun i _ ↦ pow_pos hq_p.pos i) ⟨0, Finset.mem_range.mpr (by decide)⟩
    have hp_le : P.p ≤ σ 1 (q ^ 2) := Nat.le_of_dvd hσ_pos (by simpa only [he1, mul_one] using hp_dvd_σq)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_sigma_prime_pow_lt_three_mul_g33 hq_p hq_odd 2)
  have h2q : 2 * q < 3 * r ^ 6 := by
    have hσ_pos : 0 < σ 1 (r ^ 6) := by
      rw [sigma_one_prime_pow hr_p]; exact Finset.sum_pos (fun i _ ↦ pow_pos hr_p.pos i) ⟨0, Finset.mem_range.mpr (by decide)⟩
    have hq_le : q ≤ σ 1 (r ^ 6) := Nat.le_of_dvd hσ_pos (by simpa only [hf3] using hq_dvd_σr)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq_le) (two_mul_sigma_prime_pow_lt_three_mul_g33 hr_p hr_odd 6)
  have h8p : 8 * P.p < 27 * (r ^ 2) ^ 6 := by
    have hsq : 4 * q ^ 2 < 9 * r ^ 12 := by
      calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
        _ < (3 * r ^ 6) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
        _ = 9 * r ^ 12 := by ring
    calc 8 * P.p = 4 * (2 * P.p) := by ring
      _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
      _ = 3 * (4 * q ^ 2) := by ring
      _ < 3 * (9 * r ^ 12) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 27 * (r ^ 2) ^ 6 := by ring
  have h216 : 216 * (radical n) ^ 6 < P.p ^ 2 * n ^ 3 := by
    refine Nat.lt_of_mul_lt_mul_left (a := 27 * P.p) ?_
    calc 27 * P.p * (216 * (radical n) ^ 6) = (8 * P.p) * (3 ^ 6 * (radical n) ^ 6) := by ring
      _ < (27 * (r ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
          Nat.mul_lt_mul_of_pos_right h8p (Nat.mul_pos (by positivity) (pow_pos hrad_pos 6))
      _ = 27 * (3 * r ^ 2 * radical n) ^ 6 := by ring
      _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3r2 6)
      _ = 27 * P.p * (P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
      _ = 27 * P.p * (P.p ^ 2 * n ^ 3) := by rw [← hn1]
  have h18 : 216 ^ 3 * 1402843 ^ 2 * (radical n) ^ 18 < 7082 ^ 2 * n ^ 11 := by
    have h3 := Nat.pow_lt_pow_left h216 (by decide : 3 ≠ 0)
    have hAp2 := Nat.pow_lt_pow_left hAp (by decide : 2 ≠ 0)
    calc 216 ^ 3 * 1402843 ^ 2 * (radical n) ^ 18 = 1402843 ^ 2 * (216 * (radical n) ^ 6) ^ 3 := by ring
      _ < 1402843 ^ 2 * (P.p ^ 2 * n ^ 3) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
      _ = (1402843 * P.p ^ 3) ^ 2 * n ^ 9 := by ring
      _ < (7082 * n) ^ 2 * n ^ 9 := Nat.mul_lt_mul_of_pos_right hAp2 (pow_pos hperf.2 9)
      _ = 7082 ^ 2 * n ^ 11 := by ring
  have h72 := Nat.pow_lt_pow_left h18 (by decide : 4 ≠ 0)
  have hc : 2621440 ^ 9 * (7082 ^ 2) ^ 4 ≤ (216 ^ 3 * 1402843 ^ 2) ^ 4 * 10 ^ 17 := by norm_num
  have h9 : (2621440 * (radical n) ^ 8) ^ 9 < (n ^ 5) ^ 9 := by
    refine Nat.lt_of_mul_lt_mul_left (a := (7082 ^ 2) ^ 4) ?_
    calc (7082 ^ 2) ^ 4 * (2621440 * (radical n) ^ 8) ^ 9
        = (2621440 ^ 9 * (7082 ^ 2) ^ 4) * (radical n) ^ 72 := by ring
      _ ≤ ((216 ^ 3 * 1402843 ^ 2) ^ 4 * 10 ^ 17) * (radical n) ^ 72 := Nat.mul_le_mul_right _ hc
      _ ≤ ((216 ^ 3 * 1402843 ^ 2) ^ 4 * n) * (radical n) ^ 72 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
      _ = n * (216 ^ 3 * 1402843 ^ 2 * (radical n) ^ 18) ^ 4 := by ring
      _ < n * (7082 ^ 2 * n ^ 11) ^ 4 := Nat.mul_lt_mul_of_pos_left h72 hperf.2
      _ = (7082 ^ 2) ^ 4 * (n ^ 5) ^ 9 := by ring
  have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 := lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) h9
  exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩

/-- **[Glue 2 — `5 ≤ α` & `H1` (`2 ≤ e_q`) → `2,621,440` & `2^21` (`C_max = 650,688,827`)]** -/
theorem h1_and_alpha5_2pow21_probe
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hcase : 5 ≤ P.α ∨
      (P.α = 1 ∧ ∃ q ∈ P.m.primeFactors,
        2 * P.p < 3 * q ^ (2 * P.m.factorization q) ∧ 2 ≤ P.m.factorization q)) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_g33 hodd hperf
  have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 := by
    rcases hcase with hα5 | ⟨hα1, q, hq_mem, h2p_lt, he2⟩
    · have h968 : 968877 * (radical n) ^ 2 ≤ n :=
        ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
      have h4 := Nat.pow_le_pow_left h968 4
      calc 2621440 * (radical n) ^ 8 ≤ 968877 ^ 4 * (radical n) ^ 8 :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = (968877 * (radical n) ^ 2) ^ 4 := by ring
        _ ≤ n ^ 4 := h4
        _ < n ^ 5 := by
            have hn2 : 1 < n := by omega
            calc n ^ 4 = n ^ 4 * 1 := by ring
              _ < n ^ 4 * n := Nat.mul_lt_mul_of_pos_left hn2 (pow_pos hperf.2 4)
              _ = n ^ 5 := by ring
    · have h12 : 52488 * (radical n) ^ 12 < n ^ 7 :=
        (odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two n hodd hperf P hα1 hq_mem h2p_lt he2).1
      have h24 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
      have hc : 2621440 ^ 3 ≤ 52488 ^ 2 * 10 ^ 17 := by norm_num
      have h3 : (2621440 * (radical n) ^ 8) ^ 3 < (n ^ 5) ^ 3 := by
        calc (2621440 * (radical n) ^ 8) ^ 3 = 2621440 ^ 3 * (radical n) ^ 24 := by ring
          _ ≤ (52488 ^ 2 * 10 ^ 17) * (radical n) ^ 24 := Nat.mul_le_mul_right _ hc
          _ ≤ (52488 ^ 2 * n) * (radical n) ^ 24 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
          _ = n * (52488 * (radical n) ^ 12) ^ 2 := by ring
          _ < n * (n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left h24 hperf.2
          _ = (n ^ 5) ^ 3 := by ring
      exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3
  exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩

/-- **[Glue 3 — Ponts `C_p4 * p^4 < D_p4 * n → 327 * K^4 * rad^8 < n^5` & `p ≤ 61 → rad^50 < n^31` (ZÉRO `10^17`)]** -/
theorem c1_c2_leaf_k4_and_small_p_bridge_probe
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    (∀ C_p4 D_p4 : ℕ, 0 < C_p4 → 327 * D_p4 ≤ 15 ^ 4 * C_p4 → C_p4 * P.p ^ 4 < D_p4 * n →
      327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) ∧
    (P.p ≤ 61 → (radical n) ^ 50 < n ^ 31 ∧ 16566357 * (radical n) ^ 8 < n ^ 5) := by
  have hm_pos : 0 < P.m := m_pos_g33 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_g33 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have h15_K : 15 ≤ K := by
    have h15m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    conv_rhs at h15m => rw [← hK_eq]
    exact Nat.le_of_mul_le_mul_right h15m hrad_m_pos
  have hK8 : K ^ 8 * (radical n) ^ 8 = P.p ^ 4 * n ^ 4 := by
    have hK_rad : K * radical n = P.p * P.m := by
      calc K * radical n = P.p * (K * radical P.m) := by rw [hrad_eq]; ring
        _ = P.p * P.m := by rw [hK_eq]
    refine Nat.eq_of_mul_eq_mul_left (pow_pos P.hp_prime.pos 4) ?_
    calc P.p ^ 4 * (K ^ 8 * (radical n) ^ 8) = P.p ^ 4 * (K * radical n) ^ 8 := by ring
      _ = P.p ^ 4 * (P.p * P.m) ^ 8 := by rw [hK_rad]
      _ = P.p ^ 4 * (P.p ^ 4 * (P.p * P.m ^ 2) ^ 4) := by ring
      _ = P.p ^ 4 * (P.p ^ 4 * n ^ 4) := by rw [← hn1]
  refine ⟨fun C_p4 D_p4 hCpos hCD hp4 ↦ ?_, fun hp61 ↦ ?_⟩
  · have hK4_ge : 15 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left h15_K 4
    have hmul : (D_p4 * C_p4) * (327 * K ^ 4 * (radical n) ^ 8) < (D_p4 * C_p4) * n ^ 5 := by
      calc (D_p4 * C_p4) * (327 * K ^ 4 * (radical n) ^ 8)
          = C_p4 * (327 * D_p4) * K ^ 4 * (radical n) ^ 8 := by ring
        _ ≤ C_p4 * (15 ^ 4 * C_p4) * K ^ 4 * (radical n) ^ 8 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCD))
        _ ≤ C_p4 * (K ^ 4 * C_p4) * K ^ 4 * (radical n) ^ 8 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK4_ge)))
        _ = C_p4 * (C_p4 * (K ^ 8 * (radical n) ^ 8)) := by ring
        _ = C_p4 * ((C_p4 * P.p ^ 4) * n ^ 4) := by rw [hK8]; ring
        _ < C_p4 * ((D_p4 * n) * n ^ 4) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hp4 (pow_pos hperf.2 4)) hCpos
        _ = (D_p4 * C_p4) * n ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  · have hn_ge : 6435 ^ 2 ≤ n := by
      have hm := m_ge_6435 n hodd hperf P
      calc 6435 ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left hm 2
        _ ≤ P.p * P.m ^ 2 := Nat.le_mul_of_pos_left _ P.hp_prime.pos
        _ = n := hn1.symm
    have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := by
      have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
      calc 225 * (radical n) ^ 2 = P.p ^ 2 * (15 * radical P.m) ^ 2 := by rw [hrad_eq]; ring
        _ ≤ P.p ^ 2 * P.m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15 2)
        _ = P.p * (P.p * P.m ^ 2) := by ring
        _ = P.p * n := by rw [← hn1]
    have hrad2 : (radical n) ^ 2 < n := by
      have hc : 61 < 225 := by norm_num
      have hmul : 225 * (radical n) ^ 2 < 225 * n := by
        calc 225 * (radical n) ^ 2 ≤ P.p * n := h225
          _ ≤ 61 * n := Nat.mul_le_mul_right n hp61
          _ < 225 * n := Nat.mul_lt_mul_of_pos_right hc hperf.2
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h50 : (radical n) ^ 50 < n ^ 31 := by
      have h25 := Nat.pow_lt_pow_left hrad2 (by decide : 25 ≠ 0)
      calc (radical n) ^ 50 = ((radical n) ^ 2) ^ 25 := by ring
        _ < n ^ 25 := h25
        _ ≤ n ^ 31 := Nat.pow_le_pow_right hperf.2 (by decide)
    have h16M : 16566357 * (radical n) ^ 8 < n ^ 5 := by
      have h4 := Nat.pow_le_pow_left h225 4
      have hp4 : P.p ^ 4 ≤ 61 ^ 4 := Nat.pow_le_pow_left hp61 4
      have hc : 16566357 * 61 ^ 4 < 225 ^ 4 * 6435 ^ 2 := by norm_num
      refine Nat.lt_of_mul_lt_mul_left (a := 225 ^ 4) ?_
      calc 225 ^ 4 * (16566357 * (radical n) ^ 8) = 16566357 * (225 * (radical n) ^ 2) ^ 4 := by ring
        _ ≤ 16566357 * (P.p * n) ^ 4 := Nat.mul_le_mul_left _ h4
        _ = (16566357 * P.p ^ 4) * n ^ 4 := by ring
        _ ≤ (16566357 * 61 ^ 4) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp4)
        _ < (225 ^ 4 * 6435 ^ 2) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hc (pow_pos hperf.2 4)
        _ ≤ (225 ^ 4 * n) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn_ge)
        _ = 225 ^ 4 * n ^ 5 := by ring
    exact ⟨h50, h16M⟩

private theorem even_perfect_decomp_g33 (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
    ∃ k M : ℕ, 1 ≤ k ∧ M = 2 ^ (k + 1) - 1 ∧ n = 2 ^ k * M ∧
      σ 1 M = M + 1 ∧ radical n ≤ 2 * M := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h2_dvd_n : 2 ∣ n := even_iff_two_dvd.mp heven
  set k : ℕ := n.factorization 2
  have hk_ge1 : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2_dvd_n
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  set m : ℕ := n / 2 ^ k
  have hn_eq : n = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · rw [h0, mul_zero] at hn_eq; omega
    · exact hp
  have h2_ndvd_m : ¬ (2 ∣ m) := by
    intro hdiv
    have h2k1 : 2 ^ (k + 1) ∣ n := by rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ k) hdiv
    have hle : k + 1 ≤ n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2k1
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m).pow_left k
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_mul : σ 1 (2 ^ k) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, ← hn_eq, hσn, hn_eq, pow_succ']; ring
  have h2k1_ge4 : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set M : ℕ := 2 ^ (k + 1) - 1
  have hσ2k : σ 1 (2 ^ k) = M := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at hgeom; omega
  have hM_ge3 : 3 ≤ M := by omega
  have hM1 : M + 1 = 2 ^ (k + 1) := by omega
  have hMσ : M * σ 1 m = 2 ^ (k + 1) * m := by rwa [hσ2k] at hσ_mul
  have hM_odd : Odd M := by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨2 ^ k - 1, ?_⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega
  have hcop_M : Nat.Coprime M (2 ^ (k + 1)) := hM_odd.coprime_two_right.pow_right (k + 1)
  have hM_dvd_m : M ∣ m := hcop_M.dvd_of_dvd_mul_left ⟨σ 1 m, hMσ.symm⟩
  set t : ℕ := m / M
  have hm_Mt : m = M * t := (Nat.mul_div_cancel' hM_dvd_m).symm
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0, mul_zero] at hm_Mt; omega
    · exact hp
  have hσm : σ 1 m = m + t := by
    have hmul : M * σ 1 m = M * (m + t) := by
      calc M * σ 1 m = 2 ^ (k + 1) * m := hMσ
        _ = (M + 1) * (M * t) := by rw [← hM1, ← hm_Mt]
        _ = M * (M * t + t) := by ring
        _ = M * (m + t) := by rw [← hm_Mt]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have ht1 : t = 1 := by
    by_contra hne1
    have ht_ge2 : 2 ≤ t := by omega
    have ht_lt_m : t < m := by have : 3 * t ≤ M * t := Nat.mul_le_mul_right t hM_ge3; omega
    have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨⟨M, by rw [hm_Mt, mul_comm]⟩, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩
    have hsum_le : ∑ x ∈ ({1, t, m} : Finset ℕ), x ≤ σ 1 m := by
      rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
    have hsum_eq : ∑ x ∈ ({1, t, m} : Finset ℕ), x = 1 + t + m := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]; ring
    omega
  have hm_eq_M : m = M := by rw [hm_Mt, ht1, mul_one]
  have hrad_le : radical n ≤ 2 * M := by
    have h1 := radical_mul_le (pow_ne_zero k (by decide : 2 ≠ 0)) hm_pos.ne'
    have h2 : radical (2 ^ k) ≤ 2 :=
      le_trans (radical_pow_le k) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
    have h3 : radical m ≤ m := Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1
    have h4 : radical n ≤ 2 * m := by rw [hn_eq]; exact le_trans h1 (Nat.mul_le_mul h2 h3)
    rwa [hm_eq_M] at h4
  exact ⟨k, M, hk_ge1, rfl, hm_eq_M ▸ hn_eq, by rw [hm_eq_M, ht1] at hσm; exact hσm, hrad_le⟩

private theorem sigma_gt_succ_of_proper_dvd_g33 {M d : ℕ} (hd1 : 1 < d) (hdM : d < M) (hdvd : d ∣ M) :
    M + 1 < σ 1 M := by
  have hM0 : M ≠ 0 := by omega
  have hsub : ({1, d, M} : Finset ℕ) ⊆ M.divisors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd M, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hM0⟩
  have hsum_le : ∑ x ∈ ({1, d, M} : Finset ℕ), x ≤ σ 1 M := by
    rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
  have hsum_eq : ∑ x ∈ ({1, d, M} : Finset ℕ), x = 1 + d + M := by
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]; ring
  omega

/-- **[Glue 4 — Parfaits pairs `33,550,336 < n` → `2^21 = 2,097,152 * rad^8 < n^5` (complet avec `k ∈ {13, 14, 15}`)]** -/
theorem even_perfect_gt_33550336_2pow21_probe
    (n : ℕ) (hev : Even n) (hperf : Nat.Perfect n) (h33 : 33550336 < n) :
    2097152 * (radical n) ^ 8 < n ^ 5 := by
  obtain ⟨k, M, hk1, hM_eq, hn_eq, hσM, hrad_le⟩ := even_perfect_decomp_g33 n hev hperf
  have hk_ge16 : 16 ≤ k := by
    by_contra hlt16
    by_cases hk12 : k ≤ 12
    · have h2k : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hk12
      have h2k1 : 2 ^ (k + 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
      have hn_le : n ≤ 33550336 := by
        calc n = 2 ^ k * M := hn_eq
          _ ≤ 2 ^ 12 * (2 ^ 13 - 1) := Nat.mul_le_mul h2k (by omega)
          _ = 33550336 := by norm_num
      omega
    · have hk_cases : k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · have hM : M = 16383 := by rw [hM_eq]; norm_num
        rw [hM] at hσM
        have := sigma_gt_succ_of_proper_dvd_g33 (M := 16383) (d := 3) (by decide) (by norm_num) ⟨5461, by norm_num⟩
        omega
      · have hM : M = 32767 := by rw [hM_eq]; norm_num
        rw [hM] at hσM
        have := sigma_gt_succ_of_proper_dvd_g33 (M := 32767) (d := 7) (by decide) (by norm_num) ⟨4681, by norm_num⟩
        omega
      · have hM : M = 65535 := by rw [hM_eq]; norm_num
        rw [hM] at hσM
        have := sigma_gt_succ_of_proper_dvd_g33 (M := 65535) (d := 3) (by decide) (by norm_num) ⟨21845, by norm_num⟩
        omega
  have hM_pos : 0 < M := by
    have : 2 ^ 17 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hM_lt : M < 2 ^ (k + 1) := by omega
  have hM3 : M ^ 3 < 2 ^ (3 * (k + 1)) := by
    have h := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
    rwa [← pow_mul, mul_comm (k + 1) 3] at h
  have hexp_le : 29 + 3 * (k + 1) ≤ 5 * k := by omega
  have h221 : (2097152 : ℕ) = 2 ^ 21 := by norm_num
  calc 2097152 * (radical n) ^ 8 = 2 ^ 21 * (radical n) ^ 8 := by rw [h221]
    _ ≤ 2 ^ 21 * (2 * M) ^ 8 := Nat.mul_le_mul_left (2 ^ 21) (Nat.pow_le_pow_left hrad_le 8)
    _ = (2 ^ 29 * M ^ 3) * M ^ 5 := by ring
    _ < (2 ^ 29 * 2 ^ (3 * (k + 1))) * M ^ 5 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
    _ = 2 ^ (29 + 3 * (k + 1)) * M ^ 5 := by rw [← pow_add]
    _ ≤ 2 ^ (5 * k) * M ^ 5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
    _ = (2 ^ k * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm k 5]
    _ = n ^ 5 := by rw [← hn_eq]

end Strategy.Proofs
end
"""


def main() -> None:
    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=GLUE_PROBE,
        text=True,
        capture_output=True,
    )
    dt = time.monotonic() - t0
    if res.returncode != 0:
        print(f"[FAIL] GLUE_PROBE ({dt:.2f}s, rc={res.returncode})")
        print(res.stdout)
        print(res.stderr)
        sys.exit(1)
    print(f"[PASS] GLUE_PROBE (H2b f=3 + H1/α≥5 + C1/C2 K^4 & p≤61 + Even > 33550336) ({dt:.2f}s, 0 sorry, 0 warning, exit 0)")


if __name__ == "__main__":
    main()
