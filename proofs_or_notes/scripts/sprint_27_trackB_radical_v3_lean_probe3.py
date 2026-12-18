#!/usr/bin/env python3
"""
Sprint 27 (Cycle 53) — Track B : Sonde Lean v4.37.0 lecture seule #3
(`lake env lean --stdin -DwarningAsError=true`, ZERO lake build, ZERO modification .lean)
pour T15b : RadicalRegimeTightV3.lean (Bloc 3 complet : H serre + C2 serre + global 3072*rad^8 < n^5).
"""

import subprocess
import sys
import time


SONDE_3 = r"""module

public import Strategy.Proofs.RadicalRegimeTightV2
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.EvenExponentsTight
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

public section

namespace ProbeRRT3S3

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem m_pos_s3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_ge_10_pow_17_s3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf

private theorem odd_of_dvd_odd_s3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_s3 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_s3 hodd hqdvd

private theorem alpha_one_basic_eqs_s3 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m; change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]; dsimp only [OddPerfectParams.index]; ring
  exact ⟨hn1, hp1, hm2, hσm⟩

private theorem sigma_one_prime_sq_s3 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem radical_sq_le_225_s3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 225 * (radical n) ^ 2 ≤ P.p * n := by
  have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
  have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
  calc
    225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
    _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
    _ ≤ P.p * n := h1

private theorem euler_prime_cube_lt_three_mul_s3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : P.p ^ 3 < 3 * n := by
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self P.p P.m.primeFactors
  exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem

private theorem pow_pred_mul_radical_le_s3 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem two_mul_sigma_prime_pow_lt_three_mul_s3 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (e : ℕ) : 2 * σ 1 (r ^ e) < 3 * r ^ e := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hodd; omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * r ≤ 3 * (r - 1) := by omega
  have hmul : (r - 1) * (2 * σ 1 (r ^ e)) < (r - 1) * (3 * r ^ e) := by
    calc
      (r - 1) * (2 * σ 1 (r ^ e)) = 2 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 2 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * r) * r ^ e := by ring
      _ ≤ (3 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (3 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem four_mul_sigma_prime_pow_lt_five_mul_s3 {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (e : ℕ) : 4 * σ 1 (r ^ e) < 5 * r ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 4 * r ≤ 5 * (r - 1) := by omega
  have hmul : (r - 1) * (4 * σ 1 (r ^ e)) < (r - 1) * (5 * r ^ e) := by
    calc
      (r - 1) * (4 * σ 1 (r ^ e)) = 4 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 4 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (4 * r) * r ^ e := by ring
      _ ≤ (5 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (5 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem brauer_or_cubic_mul_rad_le_s3 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) :
    (P.m.factorization q = 2 → 3 * q * radical n ≤ P.p * P.m) ∧
    (P.m.factorization q = 3 → 3 * q ^ 2 * radical n ≤ P.p * P.m) := by
  have hm_pos : 0 < P.m := m_pos_s3 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set k : ℕ := P.m / radical P.m
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hm_eq; omega
    · exact hp
  have hrad_fact : ∀ r : ℕ, (radical P.m).factorization r = if r ∈ P.m.primeFactors then 1 else 0 := by
    intro r
    unfold radical
    rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsum : ∑ p ∈ P.m.primeFactors, p.factorization r =
        ∑ p ∈ P.m.primeFactors, if r = p then 1 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hfact : ∀ r ∈ P.m.primeFactors, P.m.factorization r = k.factorization r + 1 := by
    intro r hr
    rw [← hm_eq, Nat.factorization_mul hk_pos.ne' hrad_pos.ne', add_apply, hrad_fact r]
    simp only [hr, ↓reduceIte]
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  constructor
  · intro he2
    have hq_dvd_k : q ∣ k := by
      have : q ^ 1 ∣ k := (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by have := hfact q hq_mem; omega)
      simpa only [pow_one] using this
    obtain ⟨t, ht⟩ := hq_dvd_k
    have ht_odd : Odd t := odd_of_dvd_odd_s3 hodd (dvd_trans ⟨q, by rw [ht, mul_comm]⟩ hk_dvd_n)
    have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
    have ht_ne1 : t ≠ 1 := fun h1 ↦ by
      have hk_eq_q : k = q := by rw [ht, h1, mul_one]
      have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := fun r hr hrq ↦ by
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hkr : k.factorization r = 0 := by
          rw [hk_eq_q, Nat.factorization_eq_zero_iff]
          right; left; intro hdvd; exact hrq ((Nat.prime_dvd_prime_iff_eq hr_p hq_prime).mp hdvd)
        rw [hfact r hr, hkr, zero_add]
      exact no_odd_perfect_brauer n hodd hperf P hq_mem he2 hrest
    have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
    have h3q : 3 * q ≤ k := by rw [ht, mul_comm q t]; exact Nat.mul_le_mul_right q ht_ge3
    calc
      3 * q * radical n = P.p * ((3 * q) * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q)
      _ = P.p * P.m := by rw [hm_eq]
  · intro he3
    have hq2_dvd_k : q ^ 2 ∣ k :=
      (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by have := hfact q hq_mem; omega)
    obtain ⟨t, ht⟩ := hq2_dvd_k
    have ht_odd : Odd t := odd_of_dvd_odd_s3 hodd (dvd_trans ⟨q ^ 2, by rw [ht, mul_comm]⟩ hk_dvd_n)
    have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
    have ht_ne1 : t ≠ 1 := fun h1 ↦ by
      have hk_eq_q2 : k = q ^ 2 := by rw [ht, h1, mul_one]
      have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := fun r hr hrq ↦ by
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hkr : k.factorization r = 0 := by
          rw [hk_eq_q2, Nat.factorization_eq_zero_iff]
          right; left; intro hdvd
          exact hrq ((Nat.prime_dvd_prime_iff_eq hr_p hq_prime).mp (hr_p.dvd_of_dvd_pow hdvd))
        rw [hfact r hr, hkr, zero_add]
      exact no_odd_perfect_hagis_mcdaniel_cubic n hodd hperf P q hq_mem he3 hrest
    have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
    have h3q2 : 3 * q ^ 2 ≤ k := by rw [ht, mul_comm (q ^ 2) t]; exact Nat.mul_le_mul_right (q ^ 2) ht_ge3
    calc
      3 * q ^ 2 * radical n = P.p * ((3 * q ^ 2) * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q2)
      _ = P.p * P.m := by rw [hm_eq]

private theorem c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_s3 (C : ℕ) {n p A B : ℕ}
    (hn : 0 < n) (h225 : 225 * (radical n) ^ 2 ≤ p * n)
    (hCAB : C * B ≤ A * 225 ^ 4) (h : A * p ^ 4 < B * n) :
    C * (radical n) ^ 8 < n ^ 5 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa only [zero_mul] using pow_pos hn 5
  · have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · have hCB0 : C * B = 0 := by omega
        rcases Nat.mul_eq_zero.mp hCB0 with hC0 | rfl
        · omega
        · simp only [zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
      · exact hA
    have h4 := Nat.pow_le_pow_left h225 4
    have hmul : (A * 225 ^ 4) * (C * (radical n) ^ 8) < (A * 225 ^ 4) * n ^ 5 := by
      calc
        (A * 225 ^ 4) * (C * (radical n) ^ 8) = C * (A * (225 * (radical n) ^ 2) ^ 4) := by ring
        _ ≤ C * (A * (p * n) ^ 4) := Nat.mul_le_mul_left C (Nat.mul_le_mul_left A h4)
        _ = C * ((A * p ^ 4) * n ^ 4) := by ring
        _ < C * ((B * n) * n ^ 4) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h (pow_pos hn 4)) hC
        _ = (C * B) * n ^ 5 := by ring
        _ ≤ (A * 225 ^ 4) * n ^ 5 := Nat.mul_le_mul_right _ hCAB
    exact Nat.lt_of_mul_lt_mul_left hmul

private theorem c_mul_rad_pow8_lt_n_pow5_of_p_pow8_lt_s3 (C : ℕ) {n p A B : ℕ}
    (hn : 0 < n) (h225 : 225 * (radical n) ^ 2 ≤ p * n)
    (hCAB : C ^ 2 * B ≤ A * 225 ^ 8) (h : A * p ^ 8 < B * n ^ 2) :
    C * (radical n) ^ 8 < n ^ 5 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa only [zero_mul] using pow_pos hn 5
  · have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · have hCB0 : C ^ 2 * B = 0 := by omega
        rcases Nat.mul_eq_zero.mp hCB0 with hC0 | rfl
        · exact absurd hC0 (pow_ne_zero 2 hC.ne')
        · simp only [zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
      · exact hA
    have h8 := Nat.pow_le_pow_left h225 8
    have hmul : (A * 225 ^ 8) * (C * (radical n) ^ 8) ^ 2 < (A * 225 ^ 8) * (n ^ 5) ^ 2 := by
      calc
        (A * 225 ^ 8) * (C * (radical n) ^ 8) ^ 2 = C ^ 2 * (A * (225 * (radical n) ^ 2) ^ 8) := by ring
        _ ≤ C ^ 2 * (A * (p * n) ^ 8) := Nat.mul_le_mul_left (C ^ 2) (Nat.mul_le_mul_left A h8)
        _ = C ^ 2 * ((A * p ^ 8) * n ^ 8) := by ring
        _ < C ^ 2 * ((B * n ^ 2) * n ^ 8) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h (pow_pos hn 8)) (pow_pos hC 2)
        _ = (C ^ 2 * B) * (n ^ 5) ^ 2 := by ring
        _ ≤ (A * 225 ^ 8) * (n ^ 5) ^ 2 := Nat.mul_le_mul_right _ hCAB
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hmul)

/-- Cœur critique 1 : Branche H (`2 ≤ v_q(m)` ou `v_q(m) = 1 ∧ 2 ≤ v_r(m)`) ⇒ `3072 * rad^8 < n^5`. -/
theorem branch_H_3072_probe
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hH : 2 ≤ P.m.factorization q ∨
      (P.m.factorization q = 1 ∧ 1402843 * P.p ^ 3 < 7082 * n ∧
        ∃ r ∈ P.m.primeFactors, r ≠ q ∧ 2 ≤ P.m.factorization r ∧
          q ∣ σ 1 (r ^ (2 * P.m.factorization r)))) :
    3072 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_s3 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_s3 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_s3 hodd hperf P
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_s3 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  rcases hH with he2 | ⟨he1, h140, r, hr_mem, _, hf2, hq_dvd_r⟩
  · -- H1: 8 * rad^12 < 81 * n^7 => 3072 * rad^8 < n^5 (C_max = 99,175)
    set e : ℕ := P.m.factorization q
    have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
      have h1 := pow_pred_mul_radical_le_s3 hm_pos.ne' hq_mem
      calc q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
    have h2p_pow4 : 2 * P.p < 3 * (q ^ (e - 1)) ^ 4 := by
      have hle : q ^ (2 * e) ≤ q ^ (4 * (e - 1)) := Nat.pow_le_pow_right hq_prime.pos (by omega)
      calc 2 * P.p < 3 * q ^ (2 * e) := h2p_lt
        _ ≤ 3 * q ^ (4 * (e - 1)) := Nat.mul_le_mul_left 3 hle
        _ = 3 * (q ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
    have hrad4_lt : 2 * (radical n) ^ 4 < 3 * P.p * n ^ 2 := by
      have hmul : P.p * (2 * (radical n) ^ 4) < P.p * (3 * P.p * n ^ 2) := by
        calc
          P.p * (2 * (radical n) ^ 4) = (2 * P.p) * (radical n) ^ 4 := by ring
          _ < (3 * (q ^ (e - 1)) ^ 4) * (radical n) ^ 4 :=
              Nat.mul_lt_mul_of_pos_right h2p_pow4 (pow_pos hrad_pos 4)
          _ = 3 * (q ^ (e - 1) * radical n) ^ 4 := by ring
          _ ≤ 3 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hq_rad 4)
          _ = P.p * (3 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = P.p * (3 * P.p * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h12 : 8 * (radical n) ^ 12 < 81 * n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left hrad4_lt (by decide : 3 ≠ 0)
      calc
        8 * (radical n) ^ 12 = (2 * (radical n) ^ 4) ^ 3 := by ring
        _ < (3 * P.p * n ^ 2) ^ 3 := hcube
        _ = 27 * P.p ^ 3 * n ^ 6 := by ring
        _ < 27 * (3 * n) * n ^ 6 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hperf.2 6)
        _ = 81 * n ^ 7 := by ring
    have hsq := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
    have hc : 3072 ^ 3 * 6561 ≤ 64 * n :=
      le_trans (by norm_num : 3072 ^ 3 * 6561 ≤ 64 * 10 ^ 17) (Nat.mul_le_mul_left 64 hn17)
    have hcube : 64 * (3072 * (radical n) ^ 8) ^ 3 < 64 * (n ^ 5) ^ 3 := by
      calc
        64 * (3072 * (radical n) ^ 8) ^ 3 = 3072 ^ 3 * (8 * (radical n) ^ 12) ^ 2 := by ring
        _ < 3072 ^ 3 * (81 * n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
        _ = (3072 ^ 3 * 6561) * n ^ 14 := by ring
        _ ≤ (64 * n) * n ^ 14 := Nat.mul_le_mul_right _ hc
        _ = 64 * (n ^ 5) ^ 3 := by ring
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hcube)
  · -- H2: e = 1, 2 ≤ f
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_odd : Odd r := odd_of_mem_m_primeFactors_s3 hodd P hr_mem
    set f : ℕ := P.m.factorization r
    have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
    have h2q_lt : 2 * q < 3 * r ^ (2 * f) := by
      have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
        rw [sigma_one_prime_pow hr_prime]
        exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hq_dvd_r))
        (two_mul_sigma_prime_pow_lt_three_mul_s3 hr_prime hr_odd (2 * f))
    have h8p_lt : 8 * P.p < 27 * r ^ (4 * f) := by
      have hsq := Nat.pow_lt_pow_left h2q_lt (by decide : 2 ≠ 0)
      calc
        8 * P.p = 4 * (2 * P.p) := by ring
        _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
        _ = 3 * (2 * q) ^ 2 := by ring
        _ < 3 * (3 * r ^ (2 * f)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
    by_cases hf_eq2 : f = 2
    · -- H2a: f = 2 + Brauer + 1402843 => 385078 * rad^8 < n^5 (0 N_MIN!)
      have h3r := (brauer_or_cubic_mul_rad_le_s3 hodd hperf P hr_mem).1 hf_eq2
      have h8p_r8 : 8 * P.p < 27 * r ^ 8 := by simpa only [hf_eq2] using h8p_lt
      have h1944 : 1944 * (radical n) ^ 8 < P.p ^ 3 * n ^ 4 := by
        have hmul : (27 * P.p) * (1944 * (radical n) ^ 8) < (27 * P.p) * (P.p ^ 3 * n ^ 4) := by
          calc
            (27 * P.p) * (1944 * (radical n) ^ 8) = (8 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
            _ < (27 * r ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
                Nat.mul_lt_mul_of_pos_right h8p_r8 (Nat.mul_pos (by decide) (pow_pos hrad_pos 8))
            _ = 27 * (3 * r * radical n) ^ 8 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3r 8)
            _ = (27 * P.p) * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = (27 * P.p) * (P.p ^ 3 * n ^ 4) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmul : 7082 * (3072 * (radical n) ^ 8) < 7082 * n ^ 5 := by
        calc
          7082 * (3072 * (radical n) ^ 8) ≤ 1402843 * (1944 * (radical n) ^ 8) := by
              have : 7082 * 3072 ≤ 1402843 * 1944 := by norm_num
              nlinarith [pow_pos hrad_pos 8]
          _ < 1402843 * (P.p ^ 3 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h1944 (by norm_num)
          _ = (1402843 * P.p ^ 3) * n ^ 4 := by ring
          _ < (7082 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right h140 (pow_pos hperf.2 4)
          _ = 7082 * n ^ 5 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    · by_cases hf_eq3 : f = 3
      · -- H2b-i: f = 3 + H-M cubic => 1119744 * rad^18 < n^11 => 3072 * rad^8 < n^5 (C_max = 37,790)
        have h3r2 := (brauer_or_cubic_mul_rad_le_s3 hodd hperf P hr_mem).2 hf_eq3
        have h8p_r12 : 8 * P.p < 27 * (r ^ 2) ^ 6 := by
          have : 8 * P.p < 27 * r ^ 12 := by simpa only [hf_eq3] using h8p_lt
          calc 8 * P.p < 27 * r ^ 12 := this
            _ = 27 * (r ^ 2) ^ 6 := by ring
        have h216 : 216 * (radical n) ^ 6 < P.p ^ 2 * n ^ 3 := by
          have hmul : (27 * P.p) * (216 * (radical n) ^ 6) < (27 * P.p) * (P.p ^ 2 * n ^ 3) := by
            calc
              (27 * P.p) * (216 * (radical n) ^ 6) = (8 * P.p) * (3 ^ 6 * (radical n) ^ 6) := by ring
              _ < (27 * (r ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
                  Nat.mul_lt_mul_of_pos_right h8p_r12 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
              _ = 27 * (3 * r ^ 2 * radical n) ^ 6 := by ring
              _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3r2 6)
              _ = (27 * P.p) * (P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
              _ = (27 * P.p) * (P.p ^ 2 * n ^ 3) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h18 : 1119744 * (radical n) ^ 18 < n ^ 11 := by
          have hcube := Nat.pow_lt_pow_left h216 (by decide : 3 ≠ 0)
          have hp6 := Nat.pow_lt_pow_left hp3 (by decide : 2 ≠ 0)
          have hmul : 9 * (1119744 * (radical n) ^ 18) < 9 * n ^ 11 := by
            calc
              9 * (1119744 * (radical n) ^ 18) = (216 * (radical n) ^ 6) ^ 3 := by ring
              _ < (P.p ^ 2 * n ^ 3) ^ 3 := hcube
              _ = (P.p ^ 3) ^ 2 * n ^ 9 := by ring
              _ < (3 * n) ^ 2 * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp6 (pow_pos hperf.2 9)
              _ = 9 * n ^ 11 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h4 := Nat.pow_lt_pow_left h18 (by decide : 4 ≠ 0)
        have hc : 3072 ^ 9 ≤ 1119744 ^ 4 * n :=
          le_trans (by norm_num : 3072 ^ 9 ≤ 1119744 ^ 4 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
        have h9 : 1119744 ^ 4 * (3072 * (radical n) ^ 8) ^ 9 < 1119744 ^ 4 * (n ^ 5) ^ 9 := by
          calc
            1119744 ^ 4 * (3072 * (radical n) ^ 8) ^ 9 = 3072 ^ 9 * (1119744 * (radical n) ^ 18) ^ 4 := by ring
            _ < 3072 ^ 9 * (n ^ 11) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
            _ = 3072 ^ 9 * n ^ 44 := by ring
            _ ≤ (1119744 ^ 4 * n) * n ^ 44 := Nat.mul_le_mul_right _ hc
            _ = 1119744 ^ 4 * (n ^ 5) ^ 9 := by ring
        exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h9)
      · -- H2b-ii: 4 ≤ f => 512 * rad^16 < 19683 * p^5 * n^8 => 3072 * rad^8 < n^5 (C_max = 9,015)
        have hf4 : 4 ≤ f := by omega
        have hr_rad : r ^ (f - 1) * radical n ≤ P.p * P.m := by
          have h1 := pow_pred_mul_radical_le_s3 hm_pos.ne' hr_mem
          calc r ^ (f - 1) * radical n = P.p * (r ^ (f - 1) * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
        have h512p3 : 512 * P.p ^ 3 < 19683 * (r ^ (f - 1)) ^ 16 := by
          have hcube := Nat.pow_lt_pow_left h8p_lt (by decide : 3 ≠ 0)
          have hle : r ^ (12 * f) ≤ r ^ (16 * (f - 1)) := Nat.pow_le_pow_right hr_prime.pos (by omega)
          calc
            512 * P.p ^ 3 = (8 * P.p) ^ 3 := by ring
            _ < (27 * r ^ (4 * f)) ^ 3 := hcube
            _ = 19683 * r ^ (12 * f) := by rw [mul_pow, ← pow_mul, show 4 * f * 3 = 12 * f by ring]; ring
            _ ≤ 19683 * r ^ (16 * (f - 1)) := Nat.mul_le_mul_left 19683 hle
            _ = 19683 * (r ^ (f - 1)) ^ 16 := by rw [mul_comm 16 (f - 1), pow_mul]
        have hrad16 : 512 * (radical n) ^ 16 < 19683 * P.p ^ 5 * n ^ 8 := by
          have hmul : P.p ^ 3 * (512 * (radical n) ^ 16) < P.p ^ 3 * (19683 * P.p ^ 5 * n ^ 8) := by
            calc
              P.p ^ 3 * (512 * (radical n) ^ 16) = (512 * P.p ^ 3) * (radical n) ^ 16 := by ring
              _ < (19683 * (r ^ (f - 1)) ^ 16) * (radical n) ^ 16 :=
                  Nat.mul_lt_mul_of_pos_right h512p3 (pow_pos hrad_pos 16)
              _ = 19683 * (r ^ (f - 1) * radical n) ^ 16 := by ring
              _ ≤ 19683 * (P.p * P.m) ^ 16 := Nat.mul_le_mul_left 19683 (Nat.pow_le_pow_left hr_rad 16)
              _ = P.p ^ 3 * (19683 * P.p ^ 5 * (P.p * P.m ^ 2) ^ 8) := by ring
              _ = P.p ^ 3 * (19683 * P.p ^ 5 * n ^ 8) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hcube := Nat.pow_lt_pow_left hrad16 (by decide : 3 ≠ 0)
        have hp15 := Nat.pow_lt_pow_left h140 (by decide : 5 ≠ 0)
        have h48 : 1402843 ^ 5 * 512 ^ 3 * ((radical n) ^ 8) ^ 6 < 19683 ^ 3 * 7082 ^ 5 * n ^ 29 := by
          calc
            1402843 ^ 5 * 512 ^ 3 * ((radical n) ^ 8) ^ 6
              = 1402843 ^ 5 * (512 * (radical n) ^ 16) ^ 3 := by ring
            _ < 1402843 ^ 5 * (19683 * P.p ^ 5 * n ^ 8) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by positivity)
            _ = 19683 ^ 3 * (1402843 * P.p ^ 3) ^ 5 * n ^ 24 := by ring
            _ < 19683 ^ 3 * (7082 * n) ^ 5 * n ^ 24 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp15 (by positivity)) (pow_pos hperf.2 24)
            _ = 19683 ^ 3 * 7082 ^ 5 * n ^ 29 := by ring
        have hc : 3072 ^ 6 * (19683 ^ 3 * 7082 ^ 5) ≤ (1402843 ^ 5 * 512 ^ 3) * n :=
          le_trans (by norm_num : 3072 ^ 6 * (19683 ^ 3 * 7082 ^ 5) ≤ (1402843 ^ 5 * 512 ^ 3) * 10 ^ 17)
            (Nat.mul_le_mul_left _ hn17)
        have h6 : (1402843 ^ 5 * 512 ^ 3) * (3072 * (radical n) ^ 8) ^ 6 <
            (1402843 ^ 5 * 512 ^ 3) * (n ^ 5) ^ 6 := by
          calc
            (1402843 ^ 5 * 512 ^ 3) * (3072 * (radical n) ^ 8) ^ 6
              = 3072 ^ 6 * (1402843 ^ 5 * 512 ^ 3 * ((radical n) ^ 8) ^ 6) := by ring
            _ < 3072 ^ 6 * (19683 ^ 3 * 7082 ^ 5 * n ^ 29) := Nat.mul_lt_mul_of_pos_left h48 (by positivity)
            _ = (3072 ^ 6 * (19683 ^ 3 * 7082 ^ 5)) * n ^ 29 := by ring
            _ ≤ ((1402843 ^ 5 * 512 ^ 3) * n) * n ^ 29 := Nat.mul_le_mul_right _ hc
            _ = (1402843 ^ 5 * 512 ^ 3) * (n ^ 5) ^ 6 := by ring
        exact lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h6)

/-- Cœur critique 2 : `C2(2d-iii, 2 ≤ e_t)` (incluant kill `t = 3, e_t = 4`, `t ≥ 5` & `5 ≤ e_t`) ⇒ `3072 * rad^8 < n^5`. -/
theorem c2_2diii_et_ge_two_3072_probe
    {n q r₂ t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors) (ht_mem : t ∈ P.m.primeFactors)
    (hq17 : 17 ≤ q) (h2p_q2 : 2 * P.p < 3 * q ^ 2) (hp_le_quad : P.p ≤ q ^ 2 + q + 1)
    (h140 : 1402843 * P.p ^ 3 < 7082 * n)
    (hq_lt_2r₂ : q < 2 * r₂) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (he2 : 2 ≤ P.m.factorization t) (hr₂_dvd_σt : r₂ ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    3072 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_s3 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_s3 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_s3 hodd hperf P
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_s3 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_s3 hodd P ht_mem
  set e : ℕ := P.m.factorization t
  have h289 : 289 * P.p ≤ 307 * q ^ 2 := by nlinarith
  have h2r₂_lt : 2 * r₂ < 3 * t ^ (2 * e) := by
    have hσ_pos : 0 < σ 1 (t ^ (2 * e)) := by
      rw [sigma_one_prime_pow ht_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hr₂_dvd_σt))
      (two_mul_sigma_prime_pow_lt_three_mul_s3 ht_prime ht_odd (2 * e))
  have hq_lt_3t : q < 3 * t ^ (2 * e) := lt_trans hq_lt_2r₂ h2r₂_lt
  by_cases he_eq2 : e = 2
  · -- e = 2 + Brauer + 1402843 => 96269 * rad^8 < n^5 (0 N_MIN!)
    have h3t := (brauer_or_cubic_mul_rad_le_s3 hodd hperf P ht_mem).1 he_eq2
    have hq_t4 : q < 3 * t ^ 4 := by simpa only [he_eq2] using hq_lt_3t
    have h2p_t8 : 2 * P.p < 27 * t ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hq_t4 (by decide : 2 ≠ 0)
      calc 2 * P.p < 3 * q ^ 2 := h2p_q2
        _ < 3 * (3 * t ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * t ^ 8 := by ring
    have h486 : 486 * (radical n) ^ 8 < P.p ^ 3 * n ^ 4 := by
      have hmul : (27 * P.p) * (486 * (radical n) ^ 8) < (27 * P.p) * (P.p ^ 3 * n ^ 4) := by
        calc
          (27 * P.p) * (486 * (radical n) ^ 8) = (2 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
          _ < (27 * t ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
              Nat.mul_lt_mul_of_pos_right h2p_t8 (Nat.mul_pos (by decide) (pow_pos hrad_pos 8))
          _ = 27 * (3 * t * radical n) ^ 8 := by ring
          _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3t 8)
          _ = (27 * P.p) * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
          _ = (27 * P.p) * (P.p ^ 3 * n ^ 4) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hmul : 7082 * (3072 * (radical n) ^ 8) < 7082 * n ^ 5 := by
      calc
        7082 * (3072 * (radical n) ^ 8) ≤ 1402843 * (486 * (radical n) ^ 8) := by
            have : 7082 * 3072 ≤ 1402843 * 486 := by norm_num
            nlinarith [pow_pos hrad_pos 8]
        _ < 1402843 * (P.p ^ 3 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h486 (by norm_num)
        _ = (1402843 * P.p ^ 3) * n ^ 4 := by ring
        _ < (7082 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right h140 (pow_pos hperf.2 4)
        _ = 7082 * n ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  · by_cases he_eq3 : e = 3
    · -- e = 3 + H-M cubic => 17496 * rad^18 < n^11 => 3072 * rad^8 < n^5 (C_max = 5,951)
      have h3t2 := (brauer_or_cubic_mul_rad_le_s3 hodd hperf P ht_mem).2 he_eq3
      have hq_t6 : q < 3 * t ^ 6 := by simpa only [he_eq3] using hq_lt_3t
      have h2p_t12 : 2 * P.p < 27 * (t ^ 2) ^ 6 := by
        have hsq := Nat.pow_lt_pow_left hq_t6 (by decide : 2 ≠ 0)
        calc 2 * P.p < 3 * q ^ 2 := h2p_q2
          _ < 3 * (3 * t ^ 6) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 27 * (t ^ 2) ^ 6 := by ring
      have h54 : 54 * (radical n) ^ 6 < P.p ^ 2 * n ^ 3 := by
        have hmul : (27 * P.p) * (54 * (radical n) ^ 6) < (27 * P.p) * (P.p ^ 2 * n ^ 3) := by
          calc
            (27 * P.p) * (54 * (radical n) ^ 6) = (2 * P.p) * (3 ^ 6 * (radical n) ^ 6) := by ring
            _ < (27 * (t ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
                Nat.mul_lt_mul_of_pos_right h2p_t12 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
            _ = 27 * (3 * t ^ 2 * radical n) ^ 6 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3t2 6)
            _ = (27 * P.p) * (P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = (27 * P.p) * (P.p ^ 2 * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h18 : 17496 * (radical n) ^ 18 < n ^ 11 := by
        have hcube := Nat.pow_lt_pow_left h54 (by decide : 3 ≠ 0)
        have hp6 := Nat.pow_lt_pow_left hp3 (by decide : 2 ≠ 0)
        have hmul : 9 * (17496 * (radical n) ^ 18) < 9 * n ^ 11 := by
          calc
            9 * (17496 * (radical n) ^ 18) = (54 * (radical n) ^ 6) ^ 3 := by ring
            _ < (P.p ^ 2 * n ^ 3) ^ 3 := hcube
            _ = (P.p ^ 3) ^ 2 * n ^ 9 := by ring
            _ < (3 * n) ^ 2 * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp6 (pow_pos hperf.2 9)
            _ = 9 * n ^ 11 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h4 := Nat.pow_lt_pow_left h18 (by decide : 4 ≠ 0)
      have hc : 3072 ^ 9 ≤ 17496 ^ 4 * n :=
        le_trans (by norm_num : 3072 ^ 9 ≤ 17496 ^ 4 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
      have h9 : 17496 ^ 4 * (3072 * (radical n) ^ 8) ^ 9 < 17496 ^ 4 * (n ^ 5) ^ 9 := by
        calc
          17496 ^ 4 * (3072 * (radical n) ^ 8) ^ 9 = 3072 ^ 9 * (17496 * (radical n) ^ 18) ^ 4 := by ring
          _ < 3072 ^ 9 * (n ^ 11) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = 3072 ^ 9 * n ^ 44 := by ring
          _ ≤ (17496 ^ 4 * n) * n ^ 44 := Nat.mul_le_mul_right _ hc
          _ = 17496 ^ 4 * (n ^ 5) ^ 9 := by ring
      exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h9)
    · by_cases he_eq4 : e = 4
      · -- e = 4: t = 3 IMPOSSIBLE (sigma(3^8) = 13 * 757); t >= 5 => C_max = 3,267!
        by_cases ht3 : t = 3
        · exfalso
          have hr₂_9841 : r₂ ∣ 13 * 757 := by
            have hσ38 : σ 1 (3 ^ 8) = 13 * 757 := by
              rw [sigma_one_prime_pow Nat.prime_three 8]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
              norm_num
            have h1 : r₂ ∣ σ 1 (3 ^ 8) := by simpa only [ht3, he_eq4] using hr₂_dvd_σt
            rwa [hσ38] at h1
          rcases hr₂_prime.dvd_mul.mp hr₂_9841 with hr13 | hr757
          · have hr2_eq : r₂ = 13 := (Nat.prime_dvd_prime_iff_eq hr₂_prime (by norm_num)).mp hr13
            rw [hr2_eq] at hd2 hq_lt_2r₂
            have hq_183 : q ∣ 3 * 61 := by simpa only [show 13 ^ 2 + 13 + 1 = 3 * 61 by norm_num] using hd2
            rcases hq_prime.dvd_mul.mp hq_183 with hq3 | hq61
            · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq3; omega
            · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq61; omega
          · have hr2_eq : r₂ = 757 := (Nat.prime_dvd_prime_iff_eq hr₂_prime (by norm_num)).mp hr757
            rw [hr2_eq] at hd2 hq_lt_2r₂
            have hq_573 : q ∣ 3 * (13 * 14713) := by
              simpa only [show 757 ^ 2 + 757 + 1 = 3 * (13 * 14713) by norm_num] using hd2
            rcases hq_prime.dvd_mul.mp hq_573 with hq3 | hq_rest
            · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq3; omega
            · rcases hq_prime.dvd_mul.mp hq_rest with hq13 | hq14713
              · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq13; omega
              · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq14713; omega
        · have ht5 : 5 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
          have h4r₂ : 4 * r₂ < 5 * t ^ 8 := by
            have hσ_pos : 0 < σ 1 (t ^ 8) := by
              rw [sigma_one_prime_pow ht_prime]
              exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            have hd : r₂ ∣ σ 1 (t ^ 8) := by simpa only [he_eq4] using hr₂_dvd_σt
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_dvd hσ_pos hd))
              (four_mul_sigma_prime_pow_lt_five_mul_s3 ht_prime ht5 8)
          have h2q : 2 * q < 5 * t ^ 8 := by omega
          have ht3_rad : t ^ 3 * radical n ≤ P.p * P.m := by
            have h1 := pow_pred_mul_radical_le_s3 hm_pos.ne' ht_mem
            have h1' : t ^ 3 * radical P.m ≤ P.m := by
              have hft : P.m.factorization t = 4 := he_eq4
              rwa [hft] at h1
            calc t ^ 3 * radical n = P.p * (t ^ 3 * radical P.m) := by rw [hrad_eq]; ring
              _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1'
          have h64q6 : 64 * q ^ 6 < 15625 * (t ^ 3) ^ 16 := by
            have h6 := Nat.pow_lt_pow_left h2q (by decide : 6 ≠ 0)
            calc
              64 * q ^ 6 = (2 * q) ^ 6 := by ring
              _ < (5 * t ^ 8) ^ 6 := h6
              _ = 15625 * (t ^ 3) ^ 16 := by ring
          have hp3_t : 289 ^ 3 * 64 * P.p ^ 3 < 307 ^ 3 * 15625 * (t ^ 3) ^ 16 := by
            have h3 := Nat.pow_le_pow_left h289 3
            calc
              289 ^ 3 * 64 * P.p ^ 3 = 64 * (289 * P.p) ^ 3 := by ring
              _ ≤ 64 * (307 * q ^ 2) ^ 3 := Nat.mul_le_mul_left 64 h3
              _ = 307 ^ 3 * (64 * q ^ 6) := by ring
              _ < 307 ^ 3 * (15625 * (t ^ 3) ^ 16) := Nat.mul_lt_mul_of_pos_left h64q6 (by positivity)
              _ = 307 ^ 3 * 15625 * (t ^ 3) ^ 16 := by ring
          have hrad16 : 289 ^ 3 * 64 * (radical n) ^ 16 < 307 ^ 3 * 15625 * P.p ^ 5 * n ^ 8 := by
            have hmul : P.p ^ 3 * (289 ^ 3 * 64 * (radical n) ^ 16) <
                P.p ^ 3 * (307 ^ 3 * 15625 * P.p ^ 5 * n ^ 8) := by
              calc
                P.p ^ 3 * (289 ^ 3 * 64 * (radical n) ^ 16)
                  = (289 ^ 3 * 64 * P.p ^ 3) * (radical n) ^ 16 := by ring
                _ < (307 ^ 3 * 15625 * (t ^ 3) ^ 16) * (radical n) ^ 16 :=
                    Nat.mul_lt_mul_of_pos_right hp3_t (pow_pos hrad_pos 16)
                _ = 307 ^ 3 * 15625 * (t ^ 3 * radical n) ^ 16 := by ring
                _ ≤ 307 ^ 3 * 15625 * (P.p * P.m) ^ 16 :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht3_rad 16)
                _ = P.p ^ 3 * (307 ^ 3 * 15625 * P.p ^ 5 * (P.p * P.m ^ 2) ^ 8) := by ring
                _ = P.p ^ 3 * (307 ^ 3 * 15625 * P.p ^ 5 * n ^ 8) := by rw [← hn1]
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hcube := Nat.pow_lt_pow_left hrad16 (by decide : 3 ≠ 0)
          have hp15 := Nat.pow_lt_pow_left h140 (by decide : 5 ≠ 0)
          set Lc : ℕ := 1402843 ^ 5 * (289 ^ 3 * 64) ^ 3
          set Rc : ℕ := (307 ^ 3 * 15625) ^ 3 * 7082 ^ 5
          have h48 : Lc * ((radical n) ^ 8) ^ 6 < Rc * n ^ 29 := by
            dsimp only [Lc, Rc]
            calc
              1402843 ^ 5 * (289 ^ 3 * 64) ^ 3 * ((radical n) ^ 8) ^ 6
                = 1402843 ^ 5 * (289 ^ 3 * 64 * (radical n) ^ 16) ^ 3 := by ring
              _ < 1402843 ^ 5 * (307 ^ 3 * 15625 * P.p ^ 5 * n ^ 8) ^ 3 :=
                  Nat.mul_lt_mul_of_pos_left hcube (by positivity)
              _ = (307 ^ 3 * 15625) ^ 3 * (1402843 * P.p ^ 3) ^ 5 * n ^ 24 := by ring
              _ < (307 ^ 3 * 15625) ^ 3 * (7082 * n) ^ 5 * n ^ 24 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp15 (by positivity))
                    (pow_pos hperf.2 24)
              _ = (307 ^ 3 * 15625) ^ 3 * 7082 ^ 5 * n ^ 29 := by ring
          have hc : 3072 ^ 6 * Rc ≤ Lc * n :=
            le_trans (by dsimp only [Lc, Rc]; norm_num : 3072 ^ 6 * Rc ≤ Lc * 10 ^ 17)
              (Nat.mul_le_mul_left Lc hn17)
          have h6 : Lc * (3072 * (radical n) ^ 8) ^ 6 < Lc * (n ^ 5) ^ 6 := by
            calc
              Lc * (3072 * (radical n) ^ 8) ^ 6 = 3072 ^ 6 * (Lc * ((radical n) ^ 8) ^ 6) := by ring
              _ < 3072 ^ 6 * (Rc * n ^ 29) := Nat.mul_lt_mul_of_pos_left h48 (by positivity)
              _ = (3072 ^ 6 * Rc) * n ^ 29 := by ring
              _ ≤ (Lc * n) * n ^ 29 := Nat.mul_le_mul_right _ hc
              _ = Lc * (n ^ 5) ^ 6 := by ring
          exact lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h6)
      · -- 5 ≤ e: 4*e ≤ 5*(e-1) => 289^2 * 1402843 * rad^10 < 307^2 * 81 * 7082 * n^6 => C_max = 4,663!
        have he5 : 5 ≤ e := by omega
        have ht_rad : t ^ (e - 1) * radical n ≤ P.p * P.m := by
          have h1 := pow_pred_mul_radical_le_s3 hm_pos.ne' ht_mem
          calc t ^ (e - 1) * radical n = P.p * (t ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
        have hq4_lt : q ^ 4 < 81 * (t ^ (e - 1)) ^ 10 := by
          have hsq := Nat.pow_lt_pow_left hq_lt_3t (by decide : 2 ≠ 0)
          have hle : t ^ (4 * e) ≤ t ^ (5 * (e - 1)) := Nat.pow_le_pow_right ht_prime.pos (by omega)
          have hq2 : q ^ 2 < 9 * (t ^ (e - 1)) ^ 5 := by
            calc q ^ 2 < (3 * t ^ (2 * e)) ^ 2 := hsq
              _ = 9 * t ^ (4 * e) := by rw [mul_pow, ← pow_mul, show 2 * e * 2 = 4 * e by ring]; ring
              _ ≤ 9 * t ^ (5 * (e - 1)) := Nat.mul_le_mul_left 9 hle
              _ = 9 * (t ^ (e - 1)) ^ 5 := by rw [mul_comm 5 (e - 1), pow_mul]
          have h4 := Nat.pow_lt_pow_left hq2 (by decide : 2 ≠ 0)
          calc q ^ 4 = (q ^ 2) ^ 2 := by ring
            _ < (9 * (t ^ (e - 1)) ^ 5) ^ 2 := h4
            _ = 81 * (t ^ (e - 1)) ^ 10 := by ring
        have hp2_t : 289 ^ 2 * P.p ^ 2 < 307 ^ 2 * 81 * (t ^ (e - 1)) ^ 10 := by
          have h2 := Nat.pow_le_pow_left h289 2
          calc
            289 ^ 2 * P.p ^ 2 = (289 * P.p) ^ 2 := by ring
            _ ≤ (307 * q ^ 2) ^ 2 := h2
            _ = 307 ^ 2 * q ^ 4 := by ring
            _ < 307 ^ 2 * (81 * (t ^ (e - 1)) ^ 10) := Nat.mul_lt_mul_of_pos_left hq4_lt (by positivity)
            _ = 307 ^ 2 * 81 * (t ^ (e - 1)) ^ 10 := by ring
        have hrad10 : 289 ^ 2 * (radical n) ^ 10 < 307 ^ 2 * 81 * P.p ^ 3 * n ^ 5 := by
          have hmul : P.p ^ 2 * (289 ^ 2 * (radical n) ^ 10) <
              P.p ^ 2 * (307 ^ 2 * 81 * P.p ^ 3 * n ^ 5) := by
            calc
              P.p ^ 2 * (289 ^ 2 * (radical n) ^ 10) = (289 ^ 2 * P.p ^ 2) * (radical n) ^ 10 := by ring
              _ < (307 ^ 2 * 81 * (t ^ (e - 1)) ^ 10) * (radical n) ^ 10 :=
                  Nat.mul_lt_mul_of_pos_right hp2_t (pow_pos hrad_pos 10)
              _ = 307 ^ 2 * 81 * (t ^ (e - 1) * radical n) ^ 10 := by ring
              _ ≤ 307 ^ 2 * 81 * (P.p * P.m) ^ 10 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht_rad 10)
              _ = P.p ^ 2 * (307 ^ 2 * 81 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
              _ = P.p ^ 2 * (307 ^ 2 * 81 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        set L1 : ℕ := 289 ^ 2 * 1402843
        set R1 : ℕ := 307 ^ 2 * 81 * 7082
        have h10 : L1 * (radical n) ^ 10 < R1 * n ^ 6 := by
          dsimp only [L1, R1]
          calc
            289 ^ 2 * 1402843 * (radical n) ^ 10 = 1402843 * (289 ^ 2 * (radical n) ^ 10) := by ring
            _ < 1402843 * (307 ^ 2 * 81 * P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left hrad10 (by norm_num)
            _ = 307 ^ 2 * 81 * (1402843 * P.p ^ 3) * n ^ 5 := by ring
            _ < 307 ^ 2 * 81 * (7082 * n) * n ^ 5 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by positivity))
                  (pow_pos hperf.2 5)
            _ = 307 ^ 2 * 81 * 7082 * n ^ 6 := by ring
        have h4 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
        have hc : 3072 ^ 5 * R1 ^ 4 ≤ L1 ^ 4 * n :=
          le_trans (by dsimp only [L1, R1]; norm_num : 3072 ^ 5 * R1 ^ 4 ≤ L1 ^ 4 * 10 ^ 17)
            (Nat.mul_le_mul_left (L1 ^ 4) hn17)
        have h5 : L1 ^ 4 * (3072 * (radical n) ^ 8) ^ 5 < L1 ^ 4 * (n ^ 5) ^ 5 := by
          calc
            L1 ^ 4 * (3072 * (radical n) ^ 8) ^ 5 = 3072 ^ 5 * (L1 * (radical n) ^ 10) ^ 4 := by ring
            _ < 3072 ^ 5 * (R1 * n ^ 6) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
            _ = (3072 ^ 5 * R1 ^ 4) * n ^ 24 := by ring
            _ ≤ (L1 ^ 4 * n) * n ^ 24 := Nat.mul_le_mul_right _ hc
            _ = L1 ^ 4 * (n ^ 5) ^ 5 := by ring
        exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h5)

/-- Cœur critique 3 : Vérification `5 ≤ P.α ⇒ 3072 * rad^8 < n^5` + `C1 ⇒ 3072 * rad^8 < n^5`. -/
theorem alpha_ge_five_and_c1_3072_probe
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (5 ≤ P.α → 3072 * (radical n) ^ 8 < n ^ 5) ∧
    (11250 * (radical n) ^ 8 < n ^ 5 → 3072 * (radical n) ^ 8 < n ^ 5) := by
  constructor
  · intro hα5
    have h968 : 968877 * (radical n) ^ 2 ≤ n :=
      ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have h4 := Nat.pow_le_pow_left h968 4
    have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_s3 hodd hperf
    calc
      3072 * (radical n) ^ 8 ≤ (968877 * (radical n) ^ 2) ^ 4 := by
          have : 3072 ≤ 968877 ^ 4 := by norm_num
          have hr : (968877 * (radical n) ^ 2) ^ 4 = 968877 ^ 4 * (radical n) ^ 8 := by ring
          rw [hr]; exact Nat.mul_le_mul_right _ this
      _ ≤ n ^ 4 := h4
      _ < n ^ 5 := by
          have : 1 < n := by omega
          calc n ^ 4 = n ^ 4 * 1 := by ring
            _ < n ^ 4 * n := Nat.mul_lt_mul_of_pos_left this (pow_pos hperf.2 4)
            _ = n ^ 5 := by ring
  · intro hC1
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 3072 ≤ 11250)) hC1

end ProbeRRT3S3
end
"""


def main() -> None:
    print(f"\n{'=' * 80}\nRunning SONDE_3 (Bloc 3: Branch H 3072, C2(2d-iii) e_t>=2 incl. t=3 kill, alpha>=5 & C1)...\n{'=' * 80}")
    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=SONDE_3,
        text=True,
        capture_output=True,
    )
    dt = time.monotonic() - t0
    if res.stdout:
        print("STDOUT:\n" + res.stdout)
    if res.stderr:
        print("STDERR:\n" + res.stderr)
    print(f"[SONDE_3] exit={res.returncode} in {dt:.2f}s")
    if res.returncode != 0:
        sys.exit(res.returncode)
    print("\nSONDE 3 PASSED WITH 0 WARNINGS & 0 SORRY!")


if __name__ == "__main__":
    main()
