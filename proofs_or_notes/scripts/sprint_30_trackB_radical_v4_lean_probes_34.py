#!/usr/bin/env python3
"""
Sprint 30 (Cycle 56) — Track B (`T18` — `RadicalRegimeTightV4.lean`) :
Sondes Lean `v4.37.0` 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`),
zéro `sorry`, zéro `lake build`, zéro modification de `.lean`.

  - SONDE 3 (Blocs 2b, 3, 4a) :
      1. `c2_fresh_t_et_ge_two_rad_pow32_probe` (`e_t = 2, 3, 4 [σ(t^8)=Φ3·Φ9], ≥ 5` => `rad^32 < n^19` & `rad^50 < n^31`)
      2. `c1_branch_a_18_k_pow4_and_single_lever_probe` (`18 * K^4 * rad^8 < n^5`, `911250 * rad^8 < n^5`,
         et théorème global à levier unique `n ≤ K^100 → rad^50 < n^31`!)
      3. `h2b_65536_probe` (`f = 3`, `f = 4 [σ(r^8)=Φ3·Φ9]`, `f = 5 [r=3 & r>=5]`, `f >= 6` => `65536 * rad^8 < n^5`!)
  - SONDE 4 (Blocs 4b, 5) :
      4. `even_perfect_2pow21_and_33550336_optimal_probe` (`2^21 * rad^8 < n^5` pour `k ≥ 17`, `33550336` optimal)
      5. `klurman_h2a_broken_and_c1_single_wall_certificates` (`100 % ℚ`)
      6. `descartesSpoof_radical_regime_tight_v4_filter` (`100 % ℕ O(1)`, même le VRAI `rad(N)` viole `16384` et `65536` !)
"""

from __future__ import annotations

import subprocess
import sys
import time


PROBE_3 = r"""
module

public import Strategy.Proofs.RadicalRegimeTightV3
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

private theorem m_pos_p3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_ge_10_pow_17_p3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) : 10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (Nat.lt_of_not_ge hlt) hodd hperf

private theorem odd_of_dvd_odd_p3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso; exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_p3 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_p3 hodd hqdvd

private theorem alpha_one_hn_p3 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h

private theorem sigma_one_prime_eight_fac_p3 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 8) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem two_mul_sigma_prime_pow_lt_three_mul_p3 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem four_mul_sigma_prime_pow_lt_five_mul_p3 {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (e : ℕ) : 4 * σ 1 (r ^ e) < 5 * r ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 4 * r ≤ 5 * (r - 1) := by omega
  have hmul : (r - 1) * (4 * σ 1 (r ^ e)) < (r - 1) * (5 * r ^ e) := by
    calc (r - 1) * (4 * σ 1 (r ^ e)) = 4 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 4 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (4 * r) * r ^ e := by ring
      _ ≤ (5 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (5 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem pow_pred_mul_radical_le_p3 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
    q ^ (m.factorization q - 1) * radical m ≤ m := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_ge1 : 1 ≤ m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hq)
  have hdvd : q ^ (m.factorization q - 1) * radical m ∣ m := by
    unfold radical
    rw [← Finset.mul_prod_erase m.primeFactors (fun p ↦ p) hq]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.mul_prod_erase m.primeFactors (fun p ↦ p ^ m.factorization p) hq, ← mul_assoc]
    refine mul_dvd_mul ?_ ?_
    · rw [← pow_succ, Nat.sub_add_cancel hq_ge1]
    · refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
      have hr_in : r ∈ m.primeFactors := Finset.mem_of_mem_erase hr
      have hne : m.factorization r ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hr_in
      exact dvd_pow_self r hne
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

/-- **[Sonde 3 — Lemme 1 (`C1` Branch a relevé 81× → `18 * K^4 * rad^8 < n^5` & `911250 * rad^8 < n^5`)]** -/
theorem c1_branch_a_18_k_pow4_probe
    {n t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (ht_mem : t ∈ P.m.primeFactors) (he2 : 2 ≤ P.m.factorization t)
    (hbrauer : P.m.factorization t = 2 → 3 * t * radical n ≤ P.p * P.m)
    (hcubic : P.m.factorization t = 3 → 3 * t ^ 2 * radical n ≤ P.p * P.m)
    (hcore : 2 * P.p ^ 3 < 9 * P.m ^ 2 * t ^ (2 * P.m.factorization t)) :
    18 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5 ∧
    911250 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_p3 P
  have hn1 : n = P.p * P.m ^ 2 := alpha_one_hn_p3 P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_p3 hodd P ht_mem
  have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
  set e : ℕ := P.m.factorization t
  set T : ℕ := t ^ (e - 1)
  have h18_p2 : 18 * P.p ^ 2 * (radical n) ^ 4 < n ^ 3 := by
    by_cases he_eq2 : e = 2
    · have h3t : 3 * T * radical n ≤ P.p * P.m := by
        simpa only [T, he_eq2, Nat.reduceSub, pow_one] using hbrauer he_eq2
      have hcore2 : 2 * P.p ^ 3 < 9 * P.m ^ 2 * T ^ 4 := by
        simpa only [T, he_eq2, Nat.reduceSub, pow_one] using hcore
      have hmul : (9 * P.p) * (18 * P.p ^ 2 * (radical n) ^ 4) < (9 * P.p) * n ^ 3 := by
        calc
          (9 * P.p) * (18 * P.p ^ 2 * (radical n) ^ 4) = (2 * P.p ^ 3) * (3 ^ 4 * (radical n) ^ 4) := by ring
          _ < (9 * P.m ^ 2 * T ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right hcore2 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 9 * P.m ^ 2 * (3 * T * radical n) ^ 4 := by ring
          _ ≤ 9 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t 4)
          _ = (9 * P.p) * (P.p * P.m ^ 2) ^ 3 := by ring
          _ = (9 * P.p) * n ^ 3 := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    · by_cases he_eq3 : e = 3
      · have h3t2 : 3 * T * radical n ≤ P.p * P.m := by
          simpa only [T, he_eq3, Nat.reduceSub] using hcubic he_eq3
        have hcore3 : 2 * P.p ^ 3 < 9 * P.m ^ 2 * T ^ 4 := by
          have hle : t ^ 6 ≤ (t ^ 2) ^ 4 := by
            rw [← pow_mul]; exact Nat.pow_le_pow_right ht_prime.pos (by decide)
          have hc3 : 2 * P.p ^ 3 < 9 * P.m ^ 2 * t ^ 6 := by simpa only [he_eq3] using hcore
          calc 2 * P.p ^ 3 < 9 * P.m ^ 2 * t ^ 6 := hc3
            _ ≤ 9 * P.m ^ 2 * (t ^ 2) ^ 4 := Nat.mul_le_mul_left _ hle
            _ = 9 * P.m ^ 2 * T ^ 4 := by simp only [T, he_eq3, Nat.reduceSub]
        have hmul : (9 * P.p) * (18 * P.p ^ 2 * (radical n) ^ 4) < (9 * P.p) * n ^ 3 := by
          calc
            (9 * P.p) * (18 * P.p ^ 2 * (radical n) ^ 4) = (2 * P.p ^ 3) * (3 ^ 4 * (radical n) ^ 4) := by ring
            _ < (9 * P.m ^ 2 * T ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
                Nat.mul_lt_mul_of_pos_right hcore3 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
            _ = 9 * P.m ^ 2 * (3 * T * radical n) ^ 4 := by ring
            _ ≤ 9 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t2 4)
            _ = (9 * P.p) * (P.p * P.m ^ 2) ^ 3 := by ring
            _ = (9 * P.p) * n ^ 3 := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      · have he4 : 4 ≤ e := by omega
        have hT_rad : T * radical n ≤ P.p * P.m := by
          have h1 := pow_pred_mul_radical_le_p3 hm_pos.ne' ht_mem
          calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
        have h81_le : 81 * t ^ (2 * e) ≤ T ^ 4 := by
          have h1 : 81 ≤ t ^ 4 := by
            calc 81 = 3 ^ 4 := by decide
              _ ≤ t ^ 4 := Nat.pow_le_pow_left ht3 4
          have h2 : t ^ (4 + 2 * e) ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_prime.pos (by omega)
          calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h1
            _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
            _ ≤ t ^ (4 * (e - 1)) := h2
            _ = T ^ 4 := by dsimp only [T]; rw [mul_comm 4 (e - 1), pow_mul]
        have hmul : (9 * P.p) * (18 * P.p ^ 2 * (radical n) ^ 4) < (9 * P.p) * n ^ 3 := by
          calc
            (9 * P.p) * (18 * P.p ^ 2 * (radical n) ^ 4) = 81 * (2 * P.p ^ 3) * (radical n) ^ 4 := by ring
            _ < 81 * (9 * P.m ^ 2 * t ^ (2 * e)) * (radical n) ^ 4 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hcore (by decide)) (pow_pos hrad_pos 4)
            _ = 9 * P.m ^ 2 * (81 * t ^ (2 * e)) * (radical n) ^ 4 := by ring
            _ ≤ 9 * P.m ^ 2 * T ^ 4 * (radical n) ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h81_le)
            _ = 9 * P.m ^ 2 * (T * radical n) ^ 4 := by ring
            _ ≤ 9 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
            _ = (9 * P.p) * (P.p * P.m ^ 2) ^ 3 := by ring
            _ = (9 * P.p) * n ^ 3 := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
  -- Multiply by K^4 * rad^4 = P.p^2 * n^2!
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by
    rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have hK_rad : K * radical n = P.p * P.m := by
    calc K * radical n = P.p * (K * radical P.m) := by rw [hrad_eq]; ring
      _ = P.p * P.m := by rw [hK_eq]
  have hK2 : K ^ 2 * (radical n) ^ 2 = P.p * n := by
    have hmul : P.p * (K ^ 2 * (radical n) ^ 2) = P.p * (P.p * n) := by
      calc P.p * (K ^ 2 * (radical n) ^ 2) = P.p * (K * radical n) ^ 2 := by ring
        _ = P.p * (P.p * P.m) ^ 2 := by rw [hK_rad]
        _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
        _ = P.p * (P.p * n) := by rw [← hn1]
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hK4 : K ^ 4 * (radical n) ^ 4 = P.p ^ 2 * n ^ 2 := by
    calc K ^ 4 * (radical n) ^ 4 = (K ^ 2 * (radical n) ^ 2) ^ 2 := by ring
      _ = (P.p * n) ^ 2 := by rw [hK2]
      _ = P.p ^ 2 * n ^ 2 := by ring
  have h18_K4 : 18 * K ^ 4 * (radical n) ^ 8 < n ^ 5 := by
    have hmul : P.p ^ 2 * (18 * K ^ 4 * (radical n) ^ 8) < P.p ^ 2 * n ^ 5 := by
      calc
        P.p ^ 2 * (18 * K ^ 4 * (radical n) ^ 8)
          = (18 * P.p ^ 2 * (radical n) ^ 4) * (K ^ 4 * (radical n) ^ 4) := by ring
        _ = (18 * P.p ^ 2 * (radical n) ^ 4) * (P.p ^ 2 * n ^ 2) := by rw [hK4]
        _ < n ^ 3 * (P.p ^ 2 * n ^ 2) := Nat.mul_lt_mul_of_pos_right h18_p2
            (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hperf.2 2))
        _ = P.p ^ 2 * n ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h15_K : 15 ≤ K := by
    have h15m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    conv_rhs at h15m => rw [← hK_eq]
    exact Nat.le_of_mul_le_mul_right h15m hrad_m_pos
  have h911 : 911250 * (radical n) ^ 8 < n ^ 5 := by
    have h1 : 911250 ≤ 18 * K ^ 4 := by
      calc 911250 = 18 * 15 ^ 4 := by norm_num
        _ ≤ 18 * K ^ 4 := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left h15_K 4)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) h18_K4
  exact ⟨h18_K4, h911⟩

/-- **[Sonde 3 — Lemme 2 (Théorème Global à Levier Unique — Brise le Double Mur de V3 !)]** -/
theorem odd_perfect_radical_thirtyone_fiftieths_of_single_lever_probe
    {n : ℕ} (P : OddPerfectParams n)
    (hdich : (radical n) ^ 50 < n ^ 31 ∨ 18 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5)
    (hK : n ≤ (P.m / radical P.m) ^ 100) :
    (radical n) ^ 50 < n ^ 31 := by
  rcases hdich with h50 | hK4
  · exact h50
  · have h25 := Nat.pow_lt_pow_left hK4 (by decide : 25 ≠ 0)
    have h4 : n * ((radical n) ^ 50) ^ 4 < n * (n ^ 31) ^ 4 := by
      calc
        n * ((radical n) ^ 50) ^ 4 ≤ (P.m / radical P.m) ^ 100 * ((radical n) ^ 50) ^ 4 :=
            Nat.mul_le_mul_right _ hK
        _ ≤ 18 ^ 25 * (P.m / radical P.m) ^ 100 * ((radical n) ^ 50) ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
        _ = (18 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8) ^ 25 := by ring
        _ < (n ^ 5) ^ 25 := h25
        _ = n * (n ^ 31) ^ 4 := by ring
    exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h4)

/-- **[Sonde 3 — Lemme 3 (`H2b` `f ≥ 4` → `65536 * rad^8 < n^5` via `σ(r^8) = Φ_3·Φ_9` & `f=5, r=3`)]** -/
theorem h2b_f_ge_four_65536_probe
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h3481 : 3481 * P.p ≤ 3541 * q ^ 2)
    (h140 : 1402843 * P.p ^ 3 < 7082 * n)
    (hr_mem : r ∈ P.m.primeFactors) (hf4 : 4 ≤ P.m.factorization r)
    (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    65536 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_p3 P
  have hn1 : n = P.p * P.m ^ 2 := alpha_one_hn_p3 P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_p3 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_p3 hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  set f : ℕ := P.m.factorization r
  set T : ℕ := r ^ (f - 1)
  have hT_rad : T * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le_p3 hm_pos.ne' hr_mem
    calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  by_cases hf_eq4 : f = 4
  · -- f = 4: σ(r^8) = (r^2+r+1)*(r^6+r^3+1) => q <= r^6+r^3+1 < (3/2)*(r^3)^2 = (3/2)*T^2 => 7/12!
    have hq_dvd_8 : q ∣ (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
      have h1 : σ 1 (r ^ (2 * f)) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
        rw [hf_eq4]; exact sigma_one_prime_eight_fac_p3 hr_prime
      rwa [h1] at hq_dvd_r
    have hq_le_phi9 : q ≤ r ^ 6 + r ^ 3 + 1 := by
      rcases hq_prime.dvd_mul.mp hq_dvd_8 with h1 | h2
      · have hle := Nat.le_of_dvd (by positivity) h1
        have hr_pow : r ^ 2 ≤ r ^ 6 := Nat.pow_le_pow_right hr_prime.pos (by decide)
        have hr_pow2 : r ≤ r ^ 3 := le_self_pow₀ hr_prime.pos (by decide)
        omega
      · exact Nat.le_of_dvd (by positivity) h2
    have h2q_3T2 : 2 * q < 3 * T ^ 2 := by
      have hT_eq : T ^ 2 = r ^ 6 := by dsimp only [T]; rw [hf_eq4]; ring
      have hr3_le : 3 * r ^ 3 ≤ r ^ 6 := by
        have h1 : 3 ≤ r ^ 3 := le_trans hr3 (le_self_pow₀ hr_prime.pos (by decide))
        calc 3 * r ^ 3 ≤ r ^ 3 * r ^ 3 := Nat.mul_le_mul_right _ h1
          _ = r ^ 6 := by ring
      have hr3_ge : 27 ≤ r ^ 3 := by calc 27 = 3 ^ 3 := by decide
                                      _ ≤ r ^ 3 := Nat.pow_le_pow_left hr3 3
      rw [hT_eq]; omega
    have h4p_T4 : 4 * 3481 * P.p < 9 * 3541 * T ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2q_3T2 (by decide : 2 ≠ 0)
      calc 4 * 3481 * P.p = 4 * (3481 * P.p) := by ring
        _ ≤ 4 * (3541 * q ^ 2) := Nat.mul_le_mul_left 4 h3481
        _ = 3541 * (2 * q) ^ 2 := by ring
        _ < 3541 * (3 * T ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
        _ = 9 * 3541 * T ^ 4 := by ring
    have hrad4 : 4 * 3481 * (radical n) ^ 4 < 9 * 3541 * P.p * n ^ 2 := by
      have hmul : P.p * (4 * 3481 * (radical n) ^ 4) < P.p * (9 * 3541 * P.p * n ^ 2) := by
        calc
          P.p * (4 * 3481 * (radical n) ^ 4) = (4 * 3481 * P.p) * (radical n) ^ 4 := by ring
          _ < (9 * 3541 * T ^ 4) * (radical n) ^ 4 := Nat.mul_lt_mul_of_pos_right h4p_T4 (pow_pos hrad_pos 4)
          _ = 9 * 3541 * (T * radical n) ^ 4 := by ring
          _ ≤ 9 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
          _ = P.p * (9 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = P.p * (9 * 3541 * P.p * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    set L : ℕ := (4 * 3481) ^ 3 * 1402843
    set R : ℕ := (9 * 3541) ^ 3 * 7082
    have h12 : L * (radical n) ^ 12 < R * n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left hrad4 (by decide : 3 ≠ 0)
      dsimp only [L, R]
      calc
        (4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 = 1402843 * (4 * 3481 * (radical n) ^ 4) ^ 3 := by ring
        _ < 1402843 * (9 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by norm_num)
        _ = (9 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
        _ < (9 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by positivity)) (pow_pos hperf.2 6)
        _ = (9 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
    have hsq := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
    have hc : 65536 ^ 3 * R ^ 2 ≤ L ^ 2 * n :=
      le_trans (by dsimp only [L, R]; norm_num : 65536 ^ 3 * R ^ 2 ≤ L ^ 2 * 10 ^ 17)
        (Nat.mul_le_mul_left (L ^ 2) hn17)
    have h3 : L ^ 2 * (65536 * (radical n) ^ 8) ^ 3 < L ^ 2 * (n ^ 5) ^ 3 := by
      calc L ^ 2 * (65536 * (radical n) ^ 8) ^ 3 = 65536 ^ 3 * (L * (radical n) ^ 12) ^ 2 := by ring
        _ < 65536 ^ 3 * (R * n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
        _ = (65536 ^ 3 * R ^ 2) * n ^ 14 := by ring
        _ ≤ (L ^ 2 * n) * n ^ 14 := Nat.mul_le_mul_right _ hc
        _ = L ^ 2 * (n ^ 5) ^ 3 := by ring
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h3)
  · by_cases hf_eq5 : f = 5
    · by_cases hr_eq3 : r = 3
      · -- f = 5, r = 3: σ(3^10) = 23*3851, q=3851 => p <= 1141081, and 81*rad <= p*m!
        have hq_dvd_10 : q ∣ 23 * 3851 := by
          have hσ : σ 1 (3 ^ (2 * 5)) = 23 * 3851 := by
            rw [sigma_one_prime_pow (by norm_num)]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          rw [hr_eq3, hf_eq5, hσ] at hq_dvd_r; exact hq_dvd_r
        have hq_eq : q = 3851 := by
          rcases hq_prime.dvd_mul.mp hq_dvd_10 with h23 | h3851
          · exfalso
            have hq23 : q = 23 := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp h23
            have hp_dvd_q : P.p ∣ 7 * 79 := by
              rw [he1, mul_one, hq23, sigma_one_prime_pow (by norm_num)] at hp_dvd_σq
              norm_num at hp_dvd_σq
              simpa only [show (553 : ℕ) = 7 * 79 by norm_num] using hp_dvd_σq
            rcases P.hp_prime.dvd_mul.mp hp_dvd_q with h7 | h79
            · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h7; have := P.hp4; omega
            · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h79; have := P.hp4; omega
          · exact (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp h3851
        have hp_le : P.p ≤ 1141081 := by
          have hp_dvd_q : P.p ∣ 13 * 1141081 := by
            rw [he1, mul_one, hq_eq, sigma_one_prime_pow (by norm_num)] at hp_dvd_σq
            norm_num at hp_dvd_σq
            simpa only [show (14834053 : ℕ) = 13 * 1141081 by norm_num] using hp_dvd_σq
          rcases P.hp_prime.dvd_mul.mp hp_dvd_q with h13 | hbig
          · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h13; omega
          · have := Nat.le_of_dvd (by norm_num) hbig; omega
        have h81_rad : 81 * radical n ≤ P.p * P.m := by
          simpa only [T, hr_eq3, hf_eq5, Nat.reduceSub, show 3 ^ 4 = 81 by decide] using hT_rad
        have h81sq : 81 ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
          have hsq := Nat.pow_le_pow_left h81_rad 2
          have hmul : P.p * (81 ^ 2 * (radical n) ^ 2) ≤ P.p * (P.p * n) := by
            calc P.p * (81 ^ 2 * (radical n) ^ 2) = P.p * (81 * radical n) ^ 2 := by ring
              _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
              _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
              _ = P.p * (P.p * n) := by rw [← hn1]
          exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos
        have h4 := Nat.pow_le_pow_left h81sq 4
        have hp4 : P.p ^ 4 ≤ 1141081 ^ 4 := Nat.pow_le_pow_left hp_le 4
        have hc : 65536 * 1141081 ^ 4 < 81 ^ 8 * n :=
          lt_of_lt_of_le (by norm_num : 65536 * 1141081 ^ 4 < 81 ^ 8 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
        have hmul : 81 ^ 8 * (65536 * (radical n) ^ 8) < 81 ^ 8 * n ^ 5 := by
          calc 81 ^ 8 * (65536 * (radical n) ^ 8) = 65536 * (81 ^ 2 * (radical n) ^ 2) ^ 4 := by ring
            _ ≤ 65536 * (P.p * n) ^ 4 := Nat.mul_le_mul_left 65536 h4
            _ = (65536 * P.p ^ 4) * n ^ 4 := by ring
            _ ≤ (65536 * 1141081 ^ 4) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 65536 hp4)
            _ < (81 ^ 8 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hc (pow_pos hperf.2 4)
            _ = 81 ^ 8 * n ^ 5 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      · -- f = 5, r >= 5 => 4*q < 5*r^10 => 16*3481*p < 25*3541*T^5 => 3/5!
        have hr5 : 5 ≤ r := by have := Nat.odd_iff.mp hr_odd; omega
        have h4q_lt : 4 * q < 5 * r ^ 10 := by
          have hσ_pos : 0 < σ 1 (r ^ 10) := by
            rw [sigma_one_prime_pow hr_prime]
            exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
          have hq10 : q ∣ σ 1 (r ^ 10) := by simpa only [hf_eq5] using hq_dvd_r
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_dvd hσ_pos hq10))
            (four_mul_sigma_prime_pow_lt_five_mul_p3 hr_prime hr5 10)
        have h16p : 16 * 3481 * P.p < 25 * 3541 * T ^ 5 := by
          have hsq := Nat.pow_lt_pow_left h4q_lt (by decide : 2 ≠ 0)
          have hT5 : (r ^ 10) ^ 2 = T ^ 5 := by dsimp only [T]; rw [hf_eq5]; ring
          calc 16 * 3481 * P.p = 16 * (3481 * P.p) := by ring
            _ ≤ 16 * (3541 * q ^ 2) := Nat.mul_le_mul_left 16 h3481
            _ = 3541 * (4 * q) ^ 2 := by ring
            _ < 3541 * (5 * r ^ 10) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
            _ = 25 * 3541 * (r ^ 10) ^ 2 := by ring
            _ = 25 * 3541 * T ^ 5 := by rw [hT5]
        have hrad10 : (16 * 3481) ^ 2 * (radical n) ^ 10 < (25 * 3541) ^ 2 * P.p ^ 3 * n ^ 5 := by
          have hsq := Nat.pow_lt_pow_left h16p (by decide : 2 ≠ 0)
          have hmul : P.p ^ 2 * ((16 * 3481) ^ 2 * (radical n) ^ 10) <
              P.p ^ 2 * ((25 * 3541) ^ 2 * P.p ^ 3 * n ^ 5) := by
            calc
              P.p ^ 2 * ((16 * 3481) ^ 2 * (radical n) ^ 10) = (16 * 3481 * P.p) ^ 2 * (radical n) ^ 10 := by ring
              _ < (25 * 3541 * T ^ 5) ^ 2 * (radical n) ^ 10 := Nat.mul_lt_mul_of_pos_right hsq (pow_pos hrad_pos 10)
              _ = (25 * 3541) ^ 2 * (T * radical n) ^ 10 := by ring
              _ ≤ (25 * 3541) ^ 2 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 10)
              _ = P.p ^ 2 * ((25 * 3541) ^ 2 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
              _ = P.p ^ 2 * ((25 * 3541) ^ 2 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        set L : ℕ := (16 * 3481) ^ 2 * 1402843
        set R : ℕ := (25 * 3541) ^ 2 * 7082
        have h10 : L * (radical n) ^ 10 < R * n ^ 6 := by
          dsimp only [L, R]
          calc
            (16 * 3481) ^ 2 * 1402843 * (radical n) ^ 10 = 1402843 * ((16 * 3481) ^ 2 * (radical n) ^ 10) := by ring
            _ < 1402843 * ((25 * 3541) ^ 2 * P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left hrad10 (by norm_num)
            _ = (25 * 3541) ^ 2 * (1402843 * P.p ^ 3) * n ^ 5 := by ring
            _ < (25 * 3541) ^ 2 * (7082 * n) * n ^ 5 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by positivity)) (pow_pos hperf.2 5)
            _ = (25 * 3541) ^ 2 * 7082 * n ^ 6 := by ring
        have h4 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
        have hc : 65536 ^ 5 * R ^ 4 ≤ L ^ 4 * n :=
          le_trans (by dsimp only [L, R]; norm_num : 65536 ^ 5 * R ^ 4 ≤ L ^ 4 * 10 ^ 17)
            (Nat.mul_le_mul_left (L ^ 4) hn17)
        have h5 : L ^ 4 * (65536 * (radical n) ^ 8) ^ 5 < L ^ 4 * (n ^ 5) ^ 5 := by
          calc L ^ 4 * (65536 * (radical n) ^ 8) ^ 5 = 65536 ^ 5 * (L * (radical n) ^ 10) ^ 4 := by ring
            _ < 65536 ^ 5 * (R * n ^ 6) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
            _ = (65536 ^ 5 * R ^ 4) * n ^ 24 := by ring
            _ ≤ (L ^ 4 * n) * n ^ 24 := Nat.mul_le_mul_right _ hc
            _ = L ^ 4 * (n ^ 5) ^ 5 := by ring
        exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h5)
    · -- f >= 6 (ALL r >= 3): 10*f <= 12*(f-1) => 43/72 => C_max = 92,231 > 65536!
      have hf6 : 6 ≤ f := by omega
      have h2q : 2 * q < 3 * r ^ (2 * f) := by
        have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
          rw [sigma_one_prime_pow hr_prime]
          exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hq_dvd_r))
          (two_mul_sigma_prime_pow_lt_three_mul_p3 hr_prime hr_odd (2 * f))
      have hp5 : 32 ^ 2 * 3481 ^ 5 * P.p ^ 5 < 243 ^ 2 * 3541 ^ 5 * T ^ 24 := by
        have h10 := Nat.pow_lt_pow_left h2q (by decide : 10 ≠ 0)
        have hle : r ^ (20 * f) ≤ T ^ 24 := by
          dsimp only [T]; rw [← pow_mul]
          exact Nat.pow_le_pow_right hr_prime.pos (by omega)
        have h5p := Nat.pow_le_pow_left h3481 5
        calc
          32 ^ 2 * 3481 ^ 5 * P.p ^ 5 = 2 ^ 10 * (3481 * P.p) ^ 5 := by ring
          _ ≤ 2 ^ 10 * (3541 * q ^ 2) ^ 5 := Nat.mul_le_mul_left _ h5p
          _ = 3541 ^ 5 * (2 * q) ^ 10 := by ring
          _ < 3541 ^ 5 * (3 * r ^ (2 * f)) ^ 10 := Nat.mul_lt_mul_of_pos_left h10 (by positivity)
          _ = 243 ^ 2 * 3541 ^ 5 * r ^ (20 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 10 = 20 * f by ring]; ring
          _ ≤ 243 ^ 2 * 3541 ^ 5 * T ^ 24 := Nat.mul_le_mul_left _ hle
      have hrad24 : 32 ^ 2 * 3481 ^ 5 * (radical n) ^ 24 < 243 ^ 2 * 3541 ^ 5 * P.p ^ 7 * n ^ 12 := by
        have hmul : P.p ^ 5 * (32 ^ 2 * 3481 ^ 5 * (radical n) ^ 24) <
            P.p ^ 5 * (243 ^ 2 * 3541 ^ 5 * P.p ^ 7 * n ^ 12) := by
          calc
            P.p ^ 5 * (32 ^ 2 * 3481 ^ 5 * (radical n) ^ 24)
              = (32 ^ 2 * 3481 ^ 5 * P.p ^ 5) * (radical n) ^ 24 := by ring
            _ < (243 ^ 2 * 3541 ^ 5 * T ^ 24) * (radical n) ^ 24 :=
                Nat.mul_lt_mul_of_pos_right hp5 (pow_pos hrad_pos 24)
            _ = 243 ^ 2 * 3541 ^ 5 * (T * radical n) ^ 24 := by ring
            _ ≤ 243 ^ 2 * 3541 ^ 5 * (P.p * P.m) ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 24)
            _ = P.p ^ 5 * (243 ^ 2 * 3541 ^ 5 * P.p ^ 7 * (P.p * P.m ^ 2) ^ 12) := by ring
            _ = P.p ^ 5 * (243 ^ 2 * 3541 ^ 5 * P.p ^ 7 * n ^ 12) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      set L : ℕ := (32 ^ 2 * 3481 ^ 5) ^ 3 * 1402843 ^ 7
      set R : ℕ := (243 ^ 2 * 3541 ^ 5) ^ 3 * 7082 ^ 7
      have h72 : L * ((radical n) ^ 8) ^ 9 < R * n ^ 43 := by
        have hcube := Nat.pow_lt_pow_left hrad24 (by decide : 3 ≠ 0)
        have hp21 := Nat.pow_lt_pow_left h140 (by decide : 7 ≠ 0)
        dsimp only [L, R]
        calc
          (32 ^ 2 * 3481 ^ 5) ^ 3 * 1402843 ^ 7 * ((radical n) ^ 8) ^ 9
            = 1402843 ^ 7 * (32 ^ 2 * 3481 ^ 5 * (radical n) ^ 24) ^ 3 := by ring
          _ < 1402843 ^ 7 * (243 ^ 2 * 3541 ^ 5 * P.p ^ 7 * n ^ 12) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left hcube (by positivity)
          _ = (243 ^ 2 * 3541 ^ 5) ^ 3 * (1402843 * P.p ^ 3) ^ 7 * n ^ 36 := by ring
          _ < (243 ^ 2 * 3541 ^ 5) ^ 3 * (7082 * n) ^ 7 * n ^ 36 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp21 (by positivity)) (pow_pos hperf.2 36)
          _ = (243 ^ 2 * 3541 ^ 5) ^ 3 * 7082 ^ 7 * n ^ 43 := by ring
      have hc : 65536 ^ 9 * R ≤ L * n ^ 2 := by
        have hn2 : (10 ^ 17) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn17 2
        exact le_trans (by dsimp only [L, R]; norm_num : 65536 ^ 9 * R ≤ L * (10 ^ 17) ^ 2)
          (Nat.mul_le_mul_left L hn2)
      have h9 : L * (65536 * (radical n) ^ 8) ^ 9 < L * (n ^ 5) ^ 9 := by
        calc L * (65536 * (radical n) ^ 8) ^ 9 = 65536 ^ 9 * (L * ((radical n) ^ 8) ^ 9) := by ring
          _ < 65536 ^ 9 * (R * n ^ 43) := Nat.mul_lt_mul_of_pos_left h72 (by positivity)
          _ = (65536 ^ 9 * R) * n ^ 43 := by ring
          _ ≤ (L * n ^ 2) * n ^ 43 := Nat.mul_le_mul_right _ hc
          _ = L * (n ^ 5) ^ 9 := by ring
      exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h9)

end Strategy.Proofs
end
"""


PROBE_4 = r"""
module

public import Strategy.Proofs.RadicalRegimeTightV3
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-- **[Sonde 4 — Lemme 1 (Parfaits pairs `33550336 < n` → `2^21 * rad^8 < n^5` & optimalité exacte `33550336`)]** -/
theorem even_perfect_2pow21_and_33550336_optimal_probe :
    (∀ k : ℕ, 17 ≤ k → Nat.Prime (2 ^ k - 1) →
      2097152 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
    (Nat.Perfect 33550336 ∧ radical 33550336 = 16382 ∧
      8195 * (radical 33550336) ^ 8 < 33550336 ^ 5 ∧ 33550336 ^ 5 < 8196 * (radical 33550336) ^ 8) := by
  refine ⟨?_, ?_⟩
  · intro k hk hM_prime
    set M : ℕ := 2 ^ k - 1
    have hM_pos : 0 < M := hM_prime.pos
    have hM_lt : M < 2 ^ k := Nat.sub_lt (pow_pos (by decide) k) (by decide)
    have hrad_le : radical (2 ^ (k - 1) * M) ≤ 2 * M := by
      have h1 := radical_mul_le (pow_ne_zero (k - 1) (by decide : 2 ≠ 0)) hM_pos.ne'
      have h2 : radical (2 ^ (k - 1)) ≤ 2 :=
        le_trans (radical_pow_le (k - 1)) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
      have h3 : radical M ≤ M := Nat.le_of_dvd hM_pos (radical_dvd_self hM_pos.ne').1
      exact le_trans h1 (Nat.mul_le_mul h2 h3)
    have hrad8 : (radical (2 ^ (k - 1) * M)) ^ 8 ≤ 2 ^ 8 * M ^ 8 := by
      calc (radical (2 ^ (k - 1) * M)) ^ 8 ≤ (2 * M) ^ 8 := Nat.pow_le_pow_left hrad_le 8
        _ = 2 ^ 8 * M ^ 8 := by ring
    have hM3 : M ^ 3 < 2 ^ (3 * k) := by
      calc M ^ 3 < (2 ^ k) ^ 3 := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
        _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
    have hexp : 2 ^ (29 + 3 * k) ≤ 2 ^ (5 * (k - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      2097152 * (radical (2 ^ (k - 1) * M)) ^ 8 ≤ 2 ^ 21 * (2 ^ 8 * M ^ 8) :=
          Nat.mul_le_mul_left 2097152 hrad8
      _ = (2 ^ 29 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 29 * 2 ^ (3 * k)) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
      _ = 2 ^ (29 + 3 * k) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * (k - 1)) * M ^ 5 := Nat.mul_le_mul_right _ hexp
      _ = (2 ^ (k - 1) * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm 5 (k - 1)]
  · have h8191 : Nat.Prime 8191 := by norm_num
    have h33_eq : (33550336 : ℕ) = 2 ^ 12 * 8191 := by norm_num
    have hperf33 : Nat.Perfect 33550336 := by
      rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num), ← sigma_one_apply, h33_eq]
      have hcop : Nat.Coprime (2 ^ 12) 8191 := by norm_num
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_prime_pow Nat.prime_two, show (8191 : ℕ) = 8191 ^ 1 by norm_num,
        sigma_one_prime_pow h8191]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hrad33 : radical 33550336 = 16382 := by
      unfold radical
      have hpf : (33550336 : ℕ).primeFactors = {2, 8191} := by
        rw [h33_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h8191.primeFactors]
        decide
      rw [hpf]; norm_num
    refine ⟨hperf33, hrad33, ?_, ?_⟩
    · rw [hrad33]; norm_num
    · rw [hrad33]; norm_num

/-- **[Sonde 4 — Lemme 2 (Certificats LP exacts dans `ℚ` : Mur H2a brisé à `31/50`, Mur Simple C1 + levier `1/100` → `123/200`)]** -/
theorem klurman_h2a_broken_and_c1_single_wall_certificates :
    -- (1) All 6 H2a divisibility subcases strictly <= 31/50 < 5/8 (ZERO W5 needed!):
    (∀ xp xq xr xt xrad : ℚ,
      xp + 2 * xq + 4 * xr + 2 * xt ≤ 1 →
      2 * xrad + 2 * xr - xp ≤ 1 →
      xp ≤ 2 * xq → xq ≤ 4 * xr → xq ≤ 2 * xt →
      ((xp + xr ≤ 2 * xq → xrad ≤ 14 / 23) ∧
       (xq + xr ≤ 2 * xt → xrad ≤ 31 / 50) ∧
       (xp + 2 * xq + 5 * xr + 2 * xt ≤ 1 → xrad ≤ 31 / 50) ∧
       (xp + xt ≤ 2 * xq → xrad ≤ 13 / 22) ∧
       (xq + xt ≤ 4 * xr → xrad ≤ 31 / 52) ∧
       (xp + 2 * xq + 4 * xr + 3 * xt ≤ 1 → xrad ≤ 8 / 13))) ∧
    -- (2) Single lever K >= n^(1/100) collapses C1/C2 LP to 123/200 < 31/50 < 5/8:
    (∀ xp xq xr xrad : ℚ,
      2 * xrad - xp ≤ 49 / 50 → xp ≤ 2 * xq → xq ≤ xr → 2 * xq + 2 * xr + 2 * xp ≤ 1 →
      xrad ≤ 123 / 200) ∧
    -- (3) Telescoping C1 primal witness of arbitrary depth L >= 1 saturating 5/8:
    (∀ L : ℕ, 1 ≤ L →
      let xp : ℚ := 1 / 4
      let xq : ℚ := 1 / 8
      let sum_xr : ℚ := 1 / 4 - 1 / (4 * (2 : ℚ) ^ L)
      let xc : ℚ := 1 / (4 * (2 : ℚ) ^ L)
      let xm : ℚ := xq + sum_xr + xc
      let xrad : ℚ := xp + xm
      xm = 3 / 8 ∧ xp + 2 * xm = 1 ∧ xp ≤ sum_xr + 2 * xc ∧ xrad = 5 / 8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro xp xq xr xt xrad hM0 hW2 hW3 hW4 hW4t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEx <;> linarith
  · intro xp xq xr xrad hW1 hC1a hC1b hC1c; linarith
  · intro L _hL
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ L := by positivity
    have hxc : (0 : ℚ) < 1 / (4 * (2 : ℚ) ^ L) := by positivity
    refine ⟨by ring, by ring, by linarith, by ring⟩

/-- **[Sonde 4 — Lemme 3 (Filtre anti-*spoof* HISTORIQUE `O(1)` : même le VRAI `rad(descartesSpoof)` viole `16384` et `65536` !)]** -/
theorem descartesSpoof_radical_regime_tight_v4_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (65536 * N ^ 5 < F ^ 8 ∧ N ^ 31 < F ^ 50) ∧
    (radical N = 3480477 ∧ N ^ 5 < 16384 * (radical N) ^ 8 ∧ N ^ 5 < 65536 * (radical N) ^ 8) ∧
    ((radical N) ^ 50 < N ^ 31) := by
  intro N F
  set a : ℕ := 3003
  set b : ℕ := 22021
  have hN : N = a * (a * b) := by dsimp only [N, a, b]; unfold descartesSpoof spoofValue; norm_num
  have hF : F = a * b := by dsimp only [F, a, b]; unfold descartesSpoof spoofFormalBaseProduct; norm_num
  have hradN : radical N = 3480477 := descartesSpoof_radical_regime_tight_v2_filter.2.1
  have hN_val : N = 198585576189 := by rw [hN]; dsimp only [a, b]
  have h65536_F : 65536 * N ^ 5 < F ^ 8 := by
    have hcore : 65536 * a ^ 2 < b ^ 3 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 8 * b ^ 5 := by dsimp only [a, b]; positivity
    calc 65536 * N ^ 5 = (a ^ 8 * b ^ 5) * (65536 * a ^ 2) := by rw [hN]; ring
      _ < (a ^ 8 * b ^ 5) * b ^ 3 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 8 := by rw [hF]; ring
  have h50_F : N ^ 31 < F ^ 50 := by
    have hcore : a ^ 12 < b ^ 19 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 50 * b ^ 31 := by dsimp only [a, b]; positivity
    calc N ^ 31 = (a ^ 50 * b ^ 31) * a ^ 12 := by rw [hN]; ring
      _ < (a ^ 50 * b ^ 31) * b ^ 19 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 50 := by rw [hF]; ring
  have h16384_N_viol : N ^ 5 < 16384 * (radical N) ^ 8 := by
    rw [hradN, hN_val]
    have h1 : 198585576189 ^ 5 < (199 * 10 ^ 9) ^ 5 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (199 * 10 ^ 9) ^ 5 < 16384 * (348 * 10 ^ 4) ^ 8 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 199 ^ 5 * 10 ^ 13 < 16384 * 348 ^ 8 := by norm_num
      calc 199 ^ 5 * 10 ^ (9 * 5) = (199 ^ 5 * 10 ^ 13) * 10 ^ 32 := by ring
        _ < (16384 * 348 ^ 8) * 10 ^ 32 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 16384 * (348 ^ 8 * 10 ^ (4 * 8)) := by ring
    have h3 : 16384 * (348 * 10 ^ 4) ^ 8 < 16384 * 3480477 ^ 8 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    exact lt_trans (lt_trans h1 h2) h3
  have h65536_N_viol : N ^ 5 < 65536 * (radical N) ^ 8 :=
    lt_of_lt_of_le h16384_N_viol (Nat.mul_le_mul_right _ (by decide))
  have h50_N_pass : (radical N) ^ 50 < N ^ 31 := by
    rw [hradN, hN_val]
    have h1 : 3480477 ^ 50 < (35 * 10 ^ 5) ^ 50 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (35 * 10 ^ 5) ^ 50 < (198 * 10 ^ 9) ^ 31 := by
      rw [mul_pow, mul_pow]
      have hc : 35 ^ 50 < 198 ^ 31 * 10 ^ 29 := by norm_num
      have h10 : 10 ^ 29 * (10 ^ 5) ^ 50 = (10 ^ 9) ^ 31 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      calc 35 ^ 50 * (10 ^ 5) ^ 50 < (198 ^ 31 * 10 ^ 29) * (10 ^ 5) ^ 50 :=
            Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 198 ^ 31 * (10 ^ 29 * (10 ^ 5) ^ 50) := by rw [mul_assoc]
        _ = 198 ^ 31 * (10 ^ 9) ^ 31 := by rw [h10]
    have h3 : (198 * 10 ^ 9) ^ 31 < 198585576189 ^ 31 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    exact lt_trans (lt_trans h1 h2) h3
  exact ⟨⟨h65536_F, h50_F⟩, ⟨hradN, h16384_N_viol, h65536_N_viol⟩, h50_N_pass⟩

end Strategy.Proofs
end
"""


def run_probe(name: str, code: str) -> None:
    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=code,
        text=True,
        capture_output=True,
    )
    dt = time.monotonic() - t0
    if res.returncode != 0:
        print(f"[FAIL] {name} ({dt:.2f}s, rc={res.returncode})")
        print("--- STDOUT ---")
        print(res.stdout)
        print("--- STDERR ---")
        print(res.stderr)
        sys.exit(1)
    print(f"[PASS] {name} ({dt:.2f}s, 0 sorry, 0 warning, exit 0)")


def main() -> None:
    run_probe("SONDE 3 (Blocs 3-4a: C1 81x/18*K^4 + Single-Lever + H2b f>=4 65536)", PROBE_3)
    run_probe("SONDE 4 (Blocs 4b-5: 33550336 optimal + Single-Wall LP Q + HISTORIC anti-spoof)", PROBE_4)


if __name__ == "__main__":
    main()
