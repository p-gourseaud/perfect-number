#!/usr/bin/env python3
"""
Sprint 31 (Cycle 57) — Track B (`T18` — `RadicalRegimeTightV4.lean`) :
Sondes Lean `v4.37.0` 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`),
zéro `sorry`, zéro avertissement, zéro `lake build`, zéro modification de `.lean`.

  - SONDE 3 (Blocs 3–4a) :
      1. `c1_branch_a_269_k_pow4_probe` (`269 * K^4 * rad^8 < n^5` & `13,636,565 * rad^8 < n^5`, ZÉRO `10^17` !)
      2. `odd_perfect_radical_single_lever_v4_probe` (`n ≤ K^100 → 269^6 * rad^50 < n^31`, + paramétrique `n^B ≤ K^A`)
      3. `prime_12207031_pocklington_probe` (`Nat.Prime 12207031` via `powModFuelK6 40`, `a = 2, L = [11, 521]`)
      4. `not_dvd_phi3_of_prime_mod_three_eq_two_probe` (autonome 15 lignes via `ZMod q`)
      5. `h2b_f_ge_four_524288_probe` (`f = 4`, `f = 5` [split `q % 3` + `r = 3` impossible + `r = 5` Pocklington + `7 ≤ r`],
         `f ≥ 6` [split `q % 3` + ALL `r ≥ 3`] → `524,288 * (radical n)^8 < n^5` !)
  - SONDE 4 (Blocs 4b–5) :
      6. `even_perfect_2pow21_and_33550336_optimal_probe` (`2^21` & `524,288` pour `k ≥ 17`, `33,550,336` optimal)
      7. `klurman_h2a_broken_and_c1_single_wall_certificates_v4` (`100 % ℚ`, incluant H2a, C2, C1+levier, témoins C1 & C2)
      8. `descartesSpoof_radical_regime_tight_v4_filter` (`100 % ℕ O(1)`, même le VRAI `rad(N)` viole `16384` et `524288` !)
"""

from __future__ import annotations

import subprocess
import sys
import time


PROBE_3 = r"""
module

public import Strategy.Proofs.RadicalRegimeTightV3
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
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

private theorem alpha_one_basic_eqs_p3 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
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

private theorem sigma_one_prime_sq_p3 {r : ℕ} (hr : r.Prime) : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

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

private theorem six_mul_sigma_prime_pow_lt_seven_mul_p3 {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (e : ℕ) : 6 * σ 1 (r ^ e) < 7 * r ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 6 * r ≤ 7 * (r - 1) := by omega
  have hmul : (r - 1) * (6 * σ 1 (r ^ e)) < (r - 1) * (7 * r ^ e) := by
    calc (r - 1) * (6 * σ 1 (r ^ e)) = 6 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 6 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (6 * r) * r ^ e := by ring
      _ ≤ (7 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (7 * r ^ e) := by ring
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

private theorem mul_pow_pred_mul_radical_le_p3 {m r t : ℕ} (hm0 : m ≠ 0)
    (hr : r ∈ m.primeFactors) (ht : t ∈ m.primeFactors) (htr : t ≠ r) (het : 2 ≤ m.factorization t) :
    t * r ^ (m.factorization r - 1) * radical m ≤ m := by
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_ge1 : 1 ≤ m.factorization r :=
    (hr_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hr)
  have ht_er : t ∈ m.primeFactors.erase r := Finset.mem_erase.mpr ⟨htr, ht⟩
  have hdvd : t * r ^ (m.factorization r - 1) * radical m ∣ m := by
    unfold radical
    rw [← Finset.mul_prod_erase m.primeFactors (fun p ↦ p) hr,
        ← Finset.mul_prod_erase (m.primeFactors.erase r) (fun p ↦ p) ht_er]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
        ← Finset.mul_prod_erase m.primeFactors (fun p ↦ p ^ m.factorization p) hr,
        ← Finset.mul_prod_erase (m.primeFactors.erase r) (fun p ↦ p ^ m.factorization p) ht_er]
    have hL : t * r ^ (m.factorization r - 1) * (r * (t * ∏ x ∈ (m.primeFactors.erase r).erase t, x)) =
        (r ^ (m.factorization r - 1) * r) * (t ^ 2 * ∏ x ∈ (m.primeFactors.erase r).erase t, x) := by ring
    rw [hL, ← pow_succ, Nat.sub_add_cancel hr_ge1]
    refine mul_dvd_mul_left _ (mul_dvd_mul (pow_dvd_pow t het) ?_)
    refine Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_
    have hs_in : s ∈ m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
    have hne : m.factorization s ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hs_in
    exact dvd_pow_self s hne
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

private theorem sigma_m_prod_p3 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_p3 P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem prime_dvd_finset_prod_p3 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

/-- **[Sonde 3 — Lemme 0 (Autonome `q % 3 = 2 → ∀ t, ¬ (q ∣ t^2 + t + 1)`)]** -/
theorem not_dvd_phi3_of_prime_mod_three_eq_two_probe
    {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2) (t : ℕ) : ¬ (q ∣ t ^ 2 + t + 1) := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((t : ZMod q) ^ 2 + (t : ZMod q) + 1) = 0 := by
    have h1 : ((t ^ 2 + t + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h1; exact h1
  have ht_ne0 : (t : ZMod q) ≠ 0 := by
    intro h0; rw [h0] at hzero; norm_num at hzero
  have ht_ne1 : (t : ZMod q) ≠ 1 := by
    intro h1; rw [h1] at hzero
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) ^ 2 + 1 + 1 = ((3 : ℕ) : ZMod q) := by norm_num
      rw [← this]; exact hzero
    have h3q : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3
    have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3q
    omega
  set u : (ZMod q)ˣ := Units.mk0 (t : ZMod q) ht_ne0
  have hu3 : u ^ 3 = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    have hfac : (t : ZMod q) ^ 3 - 1 = ((t : ZMod q) - 1) * ((t : ZMod q) ^ 2 + (t : ZMod q) + 1) := by ring
    rw [hzero, mul_zero] at hfac
    exact sub_eq_zero.mp hfac
  have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    have hu1 : u = 1 := orderOf_eq_one_iff.mp h1
    exact ht_ne1 (congrArg Units.val hu1)
  have hord3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime (by norm_num)).mp hord_dvd3 with h1 | h3
    · exact absurd h1 hord_ne1
    · exact h3
  have h3_dvd : 3 ∣ q - 1 := by
    have h1 := orderOf_dvd_card (x := u)
    rw [hord3, ZMod.card_units_eq_totient, Nat.totient_prime hq] at h1
    exact h1
  omega

/-- **[Sonde 3 — Lemme 1 (`C1` Branch a relevé 14.9× via `49*p ≤ 19*q^2` → `269 * K^4 * rad^8 < n^5` & `13.6M`)]** -/
theorem c1_branch_a_269_k_pow4_probe
    {n t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (ht_mem : t ∈ P.m.primeFactors) (he2 : 2 ≤ P.m.factorization t)
    (hbrauer : P.m.factorization t = 2 → 3 * t * radical n ≤ P.p * P.m)
    (hcubic : P.m.factorization t = 3 → 3 * t ^ 2 * radical n ≤ P.p * P.m)
    (hcore : 2401 * P.p ^ 3 < 722 * P.m ^ 2 * t ^ (2 * P.m.factorization t)) :
    269 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5 ∧
    13636565 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_p3 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_p3 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_p3 hodd P ht_mem
  have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
  set e : ℕ := P.m.factorization t
  set T : ℕ := t ^ (e - 1)
  have h194 : 194481 * P.p ^ 2 * (radical n) ^ 4 < 722 * n ^ 3 := by
    by_cases he_eq2 : e = 2
    · have h3t : 3 * T * radical n ≤ P.p * P.m := by
        simpa only [T, he_eq2, Nat.reduceSub, pow_one] using hbrauer he_eq2
      have hcore2 : 2401 * P.p ^ 3 < 722 * P.m ^ 2 * T ^ 4 := by
        simpa only [T, he_eq2, Nat.reduceSub, pow_one] using hcore
      have hmul : P.p * (194481 * P.p ^ 2 * (radical n) ^ 4) < P.p * (722 * n ^ 3) := by
        calc P.p * (194481 * P.p ^ 2 * (radical n) ^ 4) = (2401 * P.p ^ 3) * (3 ^ 4 * (radical n) ^ 4) := by ring
          _ < (722 * P.m ^ 2 * T ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right hcore2 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 722 * P.m ^ 2 * (3 * T * radical n) ^ 4 := by ring
          _ ≤ 722 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t 4)
          _ = P.p * (722 * (P.p * P.m ^ 2) ^ 3) := by ring
          _ = P.p * (722 * n ^ 3) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    · by_cases he_eq3 : e = 3
      · have h3t2 : 3 * T * radical n ≤ P.p * P.m := by
          simpa only [T, he_eq3, Nat.reduceSub] using hcubic he_eq3
        have hcore3 : 2401 * P.p ^ 3 < 722 * P.m ^ 2 * T ^ 4 := by
          have hle : t ^ 6 ≤ (t ^ 2) ^ 4 := by rw [← pow_mul]; exact Nat.pow_le_pow_right ht_prime.pos (by decide)
          have hc3 : 2401 * P.p ^ 3 < 722 * P.m ^ 2 * t ^ 6 := by simpa only [he_eq3] using hcore
          calc 2401 * P.p ^ 3 < 722 * P.m ^ 2 * t ^ 6 := hc3
            _ ≤ 722 * P.m ^ 2 * (t ^ 2) ^ 4 := Nat.mul_le_mul_left _ hle
            _ = 722 * P.m ^ 2 * T ^ 4 := by simp only [T, he_eq3, Nat.reduceSub]
        have hmul : P.p * (194481 * P.p ^ 2 * (radical n) ^ 4) < P.p * (722 * n ^ 3) := by
          calc P.p * (194481 * P.p ^ 2 * (radical n) ^ 4) = (2401 * P.p ^ 3) * (3 ^ 4 * (radical n) ^ 4) := by ring
            _ < (722 * P.m ^ 2 * T ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
                Nat.mul_lt_mul_of_pos_right hcore3 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
            _ = 722 * P.m ^ 2 * (3 * T * radical n) ^ 4 := by ring
            _ ≤ 722 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t2 4)
            _ = P.p * (722 * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = P.p * (722 * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      · have he4 : 4 ≤ e := by omega
        have hT_rad : T * radical n ≤ P.p * P.m := by
          have h1 := pow_pred_mul_radical_le_p3 hm_pos.ne' ht_mem
          calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
        have h81_le : 81 * t ^ (2 * e) ≤ T ^ 4 := by
          have h1 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
          have h2 : t ^ (4 + 2 * e) ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_prime.pos (by omega)
          calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h1
            _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
            _ ≤ t ^ (4 * (e - 1)) := h2
            _ = T ^ 4 := by dsimp only [T]; rw [mul_comm 4 (e - 1), pow_mul]
        have hmul : P.p * (194481 * P.p ^ 2 * (radical n) ^ 4) < P.p * (722 * n ^ 3) := by
          calc P.p * (194481 * P.p ^ 2 * (radical n) ^ 4) = 81 * (2401 * P.p ^ 3) * (radical n) ^ 4 := by ring
            _ < 81 * (722 * P.m ^ 2 * t ^ (2 * e)) * (radical n) ^ 4 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hcore (by decide)) (pow_pos hrad_pos 4)
            _ = 722 * P.m ^ 2 * (81 * t ^ (2 * e)) * (radical n) ^ 4 := by ring
            _ ≤ 722 * P.m ^ 2 * T ^ 4 * (radical n) ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h81_le)
            _ = 722 * P.m ^ 2 * (T * radical n) ^ 4 := by ring
            _ ≤ 722 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
            _ = P.p * (722 * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = P.p * (722 * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have hK_rad : K * radical n = P.p * P.m := by
    calc K * radical n = P.p * (K * radical P.m) := by rw [hrad_eq]; ring
      _ = P.p * P.m := by rw [hK_eq]
  have hK2 : K ^ 2 * (radical n) ^ 2 = P.p * n := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    calc P.p * (K ^ 2 * (radical n) ^ 2) = P.p * (K * radical n) ^ 2 := by ring
      _ = P.p * (P.p * P.m) ^ 2 := by rw [hK_rad]
      _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
      _ = P.p * (P.p * n) := by rw [← hn1]
  have hK4 : K ^ 4 * (radical n) ^ 4 = P.p ^ 2 * n ^ 2 := by
    calc K ^ 4 * (radical n) ^ 4 = (K ^ 2 * (radical n) ^ 2) ^ 2 := by ring
      _ = (P.p * n) ^ 2 := by rw [hK2]
      _ = P.p ^ 2 * n ^ 2 := by ring
  have h194_K4 : 194481 * K ^ 4 * (radical n) ^ 8 < 722 * n ^ 5 := by
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2) ?_
    calc P.p ^ 2 * (194481 * K ^ 4 * (radical n) ^ 8)
        = (194481 * P.p ^ 2 * (radical n) ^ 4) * (K ^ 4 * (radical n) ^ 4) := by ring
      _ = (194481 * P.p ^ 2 * (radical n) ^ 4) * (P.p ^ 2 * n ^ 2) := by rw [hK4]
      _ < (722 * n ^ 3) * (P.p ^ 2 * n ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h194 (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hperf.2 2))
      _ = P.p ^ 2 * (722 * n ^ 5) := by ring
  have h269 : 269 * K ^ 4 * (radical n) ^ 8 < n ^ 5 := by
    have hc : 722 * 269 ≤ 194481 := by norm_num
    refine Nat.lt_of_mul_lt_mul_left (a := 722) ?_
    calc 722 * (269 * K ^ 4 * (radical n) ^ 8) = (722 * 269) * (K ^ 4 * (radical n) ^ 8) := by ring
      _ ≤ 194481 * (K ^ 4 * (radical n) ^ 8) := Nat.mul_le_mul_right _ hc
      _ = 194481 * K ^ 4 * (radical n) ^ 8 := by ring
      _ < 722 * n ^ 5 := h194_K4
  have h15_K : 15 ≤ K := by
    have h15m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    conv_rhs at h15m => rw [← hK_eq]
    exact Nat.le_of_mul_le_mul_right h15m hrad_m_pos
  have h13M : 13636565 * (radical n) ^ 8 < n ^ 5 := by
    have hc : 722 * 13636565 ≤ 194481 * 15 ^ 4 := by norm_num
    have hK4_ge : 15 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left h15_K 4
    refine Nat.lt_of_mul_lt_mul_left (a := 722) ?_
    calc 722 * (13636565 * (radical n) ^ 8) = (722 * 13636565) * (radical n) ^ 8 := by ring
      _ ≤ (194481 * 15 ^ 4) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
      _ ≤ (194481 * K ^ 4) * (radical n) ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK4_ge)
      _ < 722 * n ^ 5 := h194_K4
  exact ⟨h269, h13M⟩

/-- **[Sonde 3 — Lemme 2 (Théorème Global à Levier Unique + forme paramétrique `n^B ≤ K^A`, ZÉRO `10^17`)]** -/
theorem odd_perfect_radical_single_lever_v4_probe
    {n : ℕ} (P : OddPerfectParams n)
    (hdich : (radical n) ^ 50 < n ^ 31 ∨ 269 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) :
    (n ≤ (P.m / radical P.m) ^ 100 → (radical n) ^ 50 < n ^ 31) ∧
    (∀ A B : ℕ, 1 ≤ A → 4 * B < 5 * A → n ^ B ≤ (P.m / radical P.m) ^ A →
      (radical n) ^ 50 < n ^ 31 ∨ 269 ^ A * (radical n) ^ (8 * A) < n ^ (5 * A - 4 * B)) := by
  refine ⟨fun hK ↦ ?_, fun A B hA hAB hKB ↦ ?_⟩
  · rcases hdich with h50 | hK4
    · exact h50
    · have h25 := Nat.pow_lt_pow_left hK4 (by decide : 25 ≠ 0)
      have h4 : n * ((radical n) ^ 50) ^ 4 < n * (n ^ 31) ^ 4 := by
        calc n * ((radical n) ^ 50) ^ 4 ≤ (P.m / radical P.m) ^ 100 * ((radical n) ^ 50) ^ 4 :=
              Nat.mul_le_mul_right _ hK
          _ ≤ 269 ^ 25 * (P.m / radical P.m) ^ 100 * ((radical n) ^ 50) ^ 4 :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
          _ = (269 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8) ^ 25 := by ring
          _ < (n ^ 5) ^ 25 := h25
          _ = n * (n ^ 31) ^ 4 := by ring
      exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h4)
  · rcases hdich with h50 | hK4
    · exact Or.inl h50
    · right
      have hpowA := Nat.pow_lt_pow_left hK4 (by omega : A ≠ 0)
      have h4B : n ^ (4 * B) ≤ (P.m / radical P.m) ^ (4 * A) := by
        have h := Nat.pow_le_pow_left hKB 4
        rwa [← pow_mul, ← pow_mul, mul_comm B 4, mul_comm A 4] at h
      have hmul : n ^ (4 * B) * (269 ^ A * (radical n) ^ (8 * A)) < n ^ (4 * B) * n ^ (5 * A - 4 * B) := by
        calc n ^ (4 * B) * (269 ^ A * (radical n) ^ (8 * A))
            ≤ (P.m / radical P.m) ^ (4 * A) * (269 ^ A * (radical n) ^ (8 * A)) := Nat.mul_le_mul_right _ h4B
          _ = (269 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8) ^ A := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
          _ < (n ^ 5) ^ A := hpowA
          _ = n ^ (4 * B + (5 * A - 4 * B)) := by rw [← pow_mul, Nat.add_sub_of_le (by omega)]
          _ = n ^ (4 * B) * n ^ (5 * A - 4 * B) := pow_add n _ _
      exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Sonde 3 — Lemme 3 (Certificat Pocklington `Nat.Prime 12207031` via `powModFuelK6 40`, `L = [11, 521], a = 2`)]** -/
private lemma coprime_list_prod_p3 {q : ℕ} :
    ∀ {L : List ℕ}, (∀ r ∈ L, Nat.Coprime q r) → Nat.Coprime q L.prod
  | [], _ => Nat.coprime_one_right q
  | r :: t, h => by
    rw [List.prod_cons]
    exact (h r (by simp)).mul_right (coprime_list_prod_p3 fun x hx ↦ h x (by simp [hx]))

private lemma dvd_prod_of_nodup_primes_p3 {d : ℕ} :
    ∀ {L : List ℕ}, L.Nodup → (∀ q ∈ L, q.Prime) → (∀ q ∈ L, q ∣ d) → L.prod ∣ d
  | [], _, _, _ => one_dvd d
  | q :: t, hnd, hpr, hdvd => by
    rw [List.nodup_cons] at hnd
    have hq_pr : q.Prime := hpr q (by simp)
    have hq_dvd : q ∣ d := hdvd q (by simp)
    have ht_dvd : t.prod ∣ d :=
      dvd_prod_of_nodup_primes_p3 hnd.2 (fun r hr ↦ hpr r (by simp [hr])) (fun r hr ↦ hdvd r (by simp [hr]))
    have hcop : Nat.Coprime q t.prod := coprime_list_prod_p3 fun r hr ↦
      (Nat.coprime_primes hq_pr (hpr r (by simp [hr]))).mpr fun h ↦ hnd.1 (h ▸ hr)
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd ht_dvd

private lemma prime_of_pocklington_sqfree_p3 {N a : ℕ} {L : List ℕ}
    (hN2 : 2 ≤ N) (hN_lt : N - 1 < 2 ^ 40)
    (hL_nd : L.Nodup) (hL_pr : ∀ q ∈ L, q.Prime)
    (hF_dvd : L.prod ∣ N - 1) (hF_sq : N < L.prod * L.prod)
    (ha_pow : powModFuelK6 40 a (N - 1) N = 1)
    (ha_wit : ∀ q ∈ L,
      let v := powModFuelK6 40 a ((N - 1) / q) N
      0 < v ∧ Nat.gcd (v - 1) N = 1) : N.Prime := by
  have hpow_full : a ^ (N - 1) % N = 1 := by
    rw [← powModFuelK6_eq 40 a (N - 1) N hN_lt]; exact ha_pow
  have hF_dvd_p_sub_one : ∀ p : ℕ, p.Prime → p ∣ N → L.prod ∣ p - 1 := by
    intro p hp hpN
    have : Fact p.Prime := ⟨hp⟩
    have hp_mod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = 1 % p := congrArg (· % p) hpow_full
      rw [Nat.mod_mod_of_dvd _ hpN, Nat.mod_eq_of_lt hp.one_lt] at h1; exact h1
    have ha_ne0 : (a : ZMod p) ≠ 0 := by
      intro h0
      have hpow0 : ((a : ZMod p) ^ (N - 1)) = 0 := by rw [h0, zero_pow (by omega : N - 1 ≠ 0)]
      have hpow1 : ((a : ZMod p) ^ (N - 1)) = 1 := by rw [← Nat.cast_pow, ← ZMod.natCast_mod, hp_mod, Nat.cast_one]
      exact zero_ne_one (hpow0.symm.trans hpow1)
    set u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne0
    have hu_pow : u ^ (N - 1) = 1 := by
      ext; simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, hp_mod, Nat.cast_one]
    have hord_dvd_N1 : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_dvd_p1 : orderOf u ∣ p - 1 := by
      have h1 := orderOf_dvd_card (x := u)
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h1
    refine dvd_prod_of_nodup_primes_p3 hL_nd hL_pr fun q hqL ↦ ?_
    have hq_pr : q.Prime := hL_pr q hqL
    have hq_dvd_N1 : q ∣ N - 1 := dvd_trans (List.dvd_prod hqL) hF_dvd
    have hq_dvd_ord : q ∣ orderOf u := by
      by_contra hq_ndvd
      have hdiv_dvd : orderOf u ∣ (N - 1) / q := by
        have h1 : orderOf u ∣ q * ((N - 1) / q) := by rwa [Nat.mul_div_cancel' hq_dvd_N1]
        exact (hq_pr.coprime_iff_not_dvd.mpr hq_ndvd).symm.dvd_of_dvd_mul_left h1
      have hu_sub : u ^ ((N - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv_dvd
      have hsub_mod : a ^ ((N - 1) / q) % p = 1 := by
        have hv : ((a : ZMod p) ^ ((N - 1) / q)) = 1 := congrArg Units.val hu_sub
        rw [← Nat.cast_pow, ← ZMod.natCast_mod] at hv
        have hlt : a ^ ((N - 1) / q) % p < p := Nat.mod_lt _ hp.pos
        have := congrArg ZMod.val hv
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_one] at this; exact this
      set v := powModFuelK6 40 a ((N - 1) / q) N
      have hv_eq : v = a ^ ((N - 1) / q) % N :=
        powModFuelK6_eq 40 a ((N - 1) / q) N (lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt)
      obtain ⟨hv_pos, hgcd1⟩ := ha_wit q hqL
      have hp_dvd_v1 : p ∣ v - 1 := by
        have hv_mod : v % p = 1 := by rw [hv_eq, Nat.mod_mod_of_dvd _ hpN]; exact hsub_mod
        have hdm : p * (v / p) + v % p = v := Nat.div_add_mod v p
        exact ⟨v / p, by omega⟩
      have hp_dvd_gcd : p ∣ Nat.gcd (v - 1) N := Nat.dvd_gcd hp_dvd_v1 hpN
      rw [hgcd1] at hp_dvd_gcd
      exact absurd hp_dvd_gcd hp.not_dvd_one
    exact dvd_trans hq_dvd_ord hord_dvd_p1
  by_contra hnot_pr
  set p := N.minFac
  have hp_pr : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_sq : p * p ≤ N := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnot_pr
  have hF_le : L.prod ≤ p - 1 := Nat.le_of_dvd (by have := hp_pr.two_le; omega) (hF_dvd_p_sub_one p hp_pr hp_dvd)
  have hF_lt_p : L.prod < p := by have := hp_pr.two_le; omega
  have : L.prod * L.prod < p * p := Nat.mul_lt_mul_of_lt_of_lt hF_lt_p hF_lt_p
  omega

theorem prime_12207031_pocklington_probe : Nat.Prime 12207031 := by
  refine prime_of_pocklington_sqfree_p3 (a := 2) (L := [11, 521])
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide) (by decide) ?_
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide

/-- **[Sonde 3 — Lemme 4 (`H2b` `f ≥ 4` → `524,288 * rad^8 < n^5` via split `q % 3` + Pocklington `12207031`)]** -/
theorem h2b_f_ge_four_524288_probe
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : ¬ (q ∣ P.s * P.v ^ 2))
    (h3481 : 3 < q → 3481 * P.p ≤ 3541 * q ^ 2)
    (hmod1 : q % 3 = 1 → (q = 13 ∧ P.p = 61) ∨ (19 ≤ q ∧ 361 * P.p ≤ 127 * q ^ 2))
    (h140 : 1402843 * P.p ^ 3 < 7082 * n)
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf4 : 4 ≤ P.m.factorization r)
    (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    524288 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_p3 P
  obtain ⟨hn1, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_p3 P hα1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_p3 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_p3 hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_p3 hodd P hr_mem
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := by
    have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
    have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
    calc 225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
      _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
      _ ≤ P.p * n := h1
  have hsmall_p : P.p ≤ 61 → 524288 * (radical n) ^ 8 < n ^ 5 := fun hp61 ↦ by
    have h4 := Nat.pow_le_pow_left h225 4
    have hp4 : P.p ^ 4 ≤ 61 ^ 4 := Nat.pow_le_pow_left hp61 4
    have hc : 524288 * 61 ^ 4 < 225 ^ 4 * n :=
      lt_of_lt_of_le (by norm_num : 524288 * 61 ^ 4 < 225 ^ 4 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
    have hmul : 225 ^ 4 * (524288 * (radical n) ^ 8) < 225 ^ 4 * n ^ 5 := by
      calc 225 ^ 4 * (524288 * (radical n) ^ 8) = 524288 * (225 * (radical n) ^ 2) ^ 4 := by ring
        _ ≤ 524288 * (P.p * n) ^ 4 := Nat.mul_le_mul_left _ h4
        _ = (524288 * P.p ^ 4) * n ^ 4 := by ring
        _ ≤ (524288 * 61 ^ 4) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp4)
        _ < (225 ^ 4 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hc (pow_pos hperf.2 4)
        _ = 225 ^ 4 * n ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  by_cases hq_eq3 : q = 3
  · have hp13 : P.p = 13 := by
      rw [he1, mul_one, hq_eq3, sigma_one_prime_sq_p3 (by norm_num)] at hp_dvd_σq
      exact (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_σq
    exact hsmall_p (by omega)
  have hq3_lt : 3 < q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have h1 : P.p ≤ σ 1 (q ^ 2) := by
      rw [he1, mul_one] at hp_dvd_σq
      exact Nat.le_of_dvd (by rw [sigma_one_prime_sq_p3 hq_prime]; omega) hp_dvd_σq
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_p3 hq_prime hq_odd 2)
  set f : ℕ := P.m.factorization r
  set T : ℕ := r ^ (f - 1)
  have hT_rad : T * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le_p3 hm_pos.ne' hr_mem
    calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  by_cases hf_eq4 : f = 4
  · -- f = 4: σ(r^8) = Φ_3·Φ_9 + 3481/3541 => C_max = 3,010,878 > 524,288!
    have hq_dvd_8 : q ∣ (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
      have h1 : σ 1 (r ^ (2 * f)) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
        rw [hf_eq4]; exact sigma_one_prime_eight_fac_p3 hr_prime
      rwa [h1] at hq_dvd_r
    have hq_le_phi9 : q ≤ r ^ 6 + r ^ 3 + 1 := by
      rcases hq_prime.dvd_mul.mp hq_dvd_8 with h1 | h2
      · have := Nat.le_of_dvd (by positivity) h1
        have : r ^ 2 ≤ r ^ 6 := Nat.pow_le_pow_right hr_prime.pos (by decide)
        have : r ≤ r ^ 3 := le_self_pow₀ hr_prime.pos (by decide)
        omega
      · exact Nat.le_of_dvd (by positivity) h2
    have h2q_3T2 : 2 * q < 3 * T ^ 2 := by
      have hT_eq : T ^ 2 = r ^ 6 := by dsimp only [T]; rw [hf_eq4]; ring
      have hr3_le : 3 * r ^ 3 ≤ r ^ 6 := by
        have h1 : 3 ≤ r ^ 3 := le_trans hr3 (le_self_pow₀ hr_prime.pos (by decide))
        calc 3 * r ^ 3 ≤ r ^ 3 * r ^ 3 := Nat.mul_le_mul_right _ h1
          _ = r ^ 6 := by ring
      have hr3_ge : 27 ≤ r ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left hr3 3)
      rw [hT_eq]; omega
    have h4p_T4 : 4 * 3481 * P.p < 9 * 3541 * T ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2q_3T2 (by decide : 2 ≠ 0)
      calc 4 * 3481 * P.p = 4 * (3481 * P.p) := by ring
        _ ≤ 4 * (3541 * q ^ 2) := Nat.mul_le_mul_left 4 (h3481 hq3_lt)
        _ = 3541 * (2 * q) ^ 2 := by ring
        _ < 3541 * (3 * T ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
        _ = 9 * 3541 * T ^ 4 := by ring
    have hrad4 : 4 * 3481 * (radical n) ^ 4 < 9 * 3541 * P.p * n ^ 2 := by
      refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
      calc P.p * (4 * 3481 * (radical n) ^ 4) = (4 * 3481 * P.p) * (radical n) ^ 4 := by ring
        _ < (9 * 3541 * T ^ 4) * (radical n) ^ 4 := Nat.mul_lt_mul_of_pos_right h4p_T4 (pow_pos hrad_pos 4)
        _ = 9 * 3541 * (T * radical n) ^ 4 := by ring
        _ ≤ 9 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
        _ = P.p * (9 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
        _ = P.p * (9 * 3541 * P.p * n ^ 2) := by rw [← hn1]
    set L : ℕ := (4 * 3481) ^ 3 * 1402843
    set R : ℕ := (9 * 3541) ^ 3 * 7082
    have h12 : L * (radical n) ^ 12 < R * n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left hrad4 (by decide : 3 ≠ 0)
      dsimp only [L, R]
      calc (4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 = 1402843 * (4 * 3481 * (radical n) ^ 4) ^ 3 := by ring
        _ < 1402843 * (9 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by norm_num)
        _ = (9 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
        _ < (9 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by positivity)) (pow_pos hperf.2 6)
        _ = (9 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
    have hsq := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
    have hc : 524288 ^ 3 * R ^ 2 ≤ L ^ 2 * n :=
      le_trans (by dsimp only [L, R]; norm_num : 524288 ^ 3 * R ^ 2 ≤ L ^ 2 * 10 ^ 17)
        (Nat.mul_le_mul_left (L ^ 2) hn17)
    have h3 : L ^ 2 * (524288 * (radical n) ^ 8) ^ 3 < L ^ 2 * (n ^ 5) ^ 3 := by
      calc L ^ 2 * (524288 * (radical n) ^ 8) ^ 3 = 524288 ^ 3 * (L * (radical n) ^ 12) ^ 2 := by ring
        _ < 524288 ^ 3 * (R * n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
        _ = (524288 ^ 3 * R ^ 2) * n ^ 14 := by ring
        _ ≤ (L ^ 2 * n) * n ^ 14 := Nat.mul_le_mul_right _ hc
        _ = L ^ 2 * (n ^ 5) ^ 3 := by ring
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h3)
  -- Now 5 ≤ f! Split on q % 3 = 1 vs q % 3 = 2!
  have hf5 : 5 ≤ f := by omega
  have hq_m3_cases : q % 3 = 1 ∨ q % 3 = 2 := by
    have hne0 : q % 3 ≠ 0 := fun h0 ↦ hq_eq3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq_prime).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  rcases hq_m3_cases with hq_m1 | hq_m2
  · -- q % 3 = 1: either p = 61 or 19 ≤ q ∧ 361*P.p ≤ 127*q^2!
    rcases hmod1 hq_m1 with ⟨_, hp61⟩ | ⟨_, h361⟩
    · exact hsmall_p (by omega)
    · by_cases hf_eq5 : f = 5
      · by_cases hr_eq3 : r = 3
        · exfalso
          have hq_dvd_10 : q ∣ 23 * 3851 := by
            have hσ : σ 1 (3 ^ (2 * 5)) = 23 * 3851 := by
              rw [sigma_one_prime_pow (by norm_num)]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
            rw [hr_eq3, hf_eq5, hσ] at hq_dvd_r; exact hq_dvd_r
          rcases hq_prime.dvd_mul.mp hq_dvd_10 with h23 | h3851
          · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp h23; omega
          · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp h3851; omega
        · by_cases hr_eq5 : r = 5
          · -- r = 5, f = 5: σ(5^10) = 12207031 (Pocklington!) => p ≤ 6811369 => C_max > 10^12!
            have hq_eq : q = 12207031 := by
              have hσ : σ 1 (5 ^ (2 * 5)) = 12207031 := by
                rw [sigma_one_prime_pow (by norm_num)]
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
              rw [hr_eq5, hf_eq5, hσ] at hq_dvd_r
              exact (Nat.prime_dvd_prime_iff_eq hq_prime prime_12207031_pocklington_probe).mp hq_dvd_r
            have hp_le : P.p ≤ 6811369 := by
              have hp_dvd : P.p ∣ 3 * 7 * 1041757 * 6811369 := by
                rw [he1, mul_one, hq_eq, sigma_one_prime_sq_p3 prime_12207031_pocklington_probe] at hp_dvd_σq
                simpa only [show 12207031 ^ 2 + 12207031 + 1 = 3 * 7 * 1041757 * 6811369 by norm_num] using hp_dvd_σq
              rcases P.hp_prime.dvd_mul.mp hp_dvd with h123 | h4
              · rcases P.hp_prime.dvd_mul.mp h123 with h12 | h3
                · rcases P.hp_prime.dvd_mul.mp h12 with h1 | h2
                  · have := Nat.le_of_dvd (by decide) h1; omega
                  · have := Nat.le_of_dvd (by decide) h2; omega
                · have := Nat.le_of_dvd (by norm_num) h3; omega
              · exact Nat.le_of_dvd (by norm_num) h4
            have h625_rad : 625 * radical n ≤ P.p * P.m := by
              simpa only [T, hr_eq5, hf_eq5, Nat.reduceSub, show 5 ^ 4 = 625 by decide] using hT_rad
            have h625sq : 625 ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
              have hsq := Nat.pow_le_pow_left h625_rad 2
              have hmul : P.p * (625 ^ 2 * (radical n) ^ 2) ≤ P.p * (P.p * n) := by
                calc P.p * (625 ^ 2 * (radical n) ^ 2) = P.p * (625 * radical n) ^ 2 := by ring
                  _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
                  _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
                  _ = P.p * (P.p * n) := by rw [← hn1]
              exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos
            have h4 := Nat.pow_le_pow_left h625sq 4
            have hp4 : P.p ^ 4 ≤ 6811369 ^ 4 := Nat.pow_le_pow_left hp_le 4
            have hc : 524288 * 6811369 ^ 4 < 625 ^ 8 * n :=
              lt_of_lt_of_le (by norm_num : 524288 * 6811369 ^ 4 < 625 ^ 8 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
            have hmul : 625 ^ 8 * (524288 * (radical n) ^ 8) < 625 ^ 8 * n ^ 5 := by
              calc 625 ^ 8 * (524288 * (radical n) ^ 8) = 524288 * (625 ^ 2 * (radical n) ^ 2) ^ 4 := by ring
                _ ≤ 524288 * (P.p * n) ^ 4 := Nat.mul_le_mul_left _ h4
                _ = (524288 * P.p ^ 4) * n ^ 4 := by ring
                _ ≤ (524288 * 6811369 ^ 4) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp4)
                _ < (625 ^ 8 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hc (pow_pos hperf.2 4)
                _ = 625 ^ 8 * n ^ 5 := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          · -- f = 5, 7 ≤ r: 6*q < 7*r^10 & 361*p ≤ 127*q^2 => C_max = 561,278 > 524,288!
            have hr7 : 7 ≤ r := by have := Nat.odd_iff.mp hr_odd; omega
            have h6q : 6 * q < 7 * r ^ 10 := by
              have hσ_pos : 0 < σ 1 (r ^ 10) := by
                rw [sigma_one_prime_pow hr_prime]
                exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
              have hq10 : q ∣ σ 1 (r ^ 10) := by simpa only [hf_eq5] using hq_dvd_r
              exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 (Nat.le_of_dvd hσ_pos hq10))
                (six_mul_sigma_prime_pow_lt_seven_mul_p3 hr_prime hr7 10)
            have h36p : 36 * 361 * P.p < 49 * 127 * T ^ 5 := by
              have hsq := Nat.pow_lt_pow_left h6q (by decide : 2 ≠ 0)
              have hT5 : (r ^ 10) ^ 2 = T ^ 5 := by dsimp only [T]; rw [hf_eq5]; ring
              calc 36 * 361 * P.p = 36 * (361 * P.p) := by ring
                _ ≤ 36 * (127 * q ^ 2) := Nat.mul_le_mul_left 36 h361
                _ = 127 * (6 * q) ^ 2 := by ring
                _ < 127 * (7 * r ^ 10) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
                _ = 49 * 127 * (r ^ 10) ^ 2 := by ring
                _ = 49 * 127 * T ^ 5 := by rw [hT5]
            have hrad10 : (36 * 361) ^ 2 * (radical n) ^ 10 < (49 * 127) ^ 2 * P.p ^ 3 * n ^ 5 := by
              have hsq := Nat.pow_lt_pow_left h36p (by decide : 2 ≠ 0)
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2) ?_
              calc P.p ^ 2 * ((36 * 361) ^ 2 * (radical n) ^ 10) = (36 * 361 * P.p) ^ 2 * (radical n) ^ 10 := by ring
                _ < (49 * 127 * T ^ 5) ^ 2 * (radical n) ^ 10 := Nat.mul_lt_mul_of_pos_right hsq (pow_pos hrad_pos 10)
                _ = (49 * 127) ^ 2 * (T * radical n) ^ 10 := by ring
                _ ≤ (49 * 127) ^ 2 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 10)
                _ = P.p ^ 2 * ((49 * 127) ^ 2 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = P.p ^ 2 * ((49 * 127) ^ 2 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
            set L : ℕ := (36 * 361) ^ 2 * 1402843
            set R : ℕ := (49 * 127) ^ 2 * 7082
            have h10 : L * (radical n) ^ 10 < R * n ^ 6 := by
              dsimp only [L, R]
              calc (36 * 361) ^ 2 * 1402843 * (radical n) ^ 10 = 1402843 * ((36 * 361) ^ 2 * (radical n) ^ 10) := by ring
                _ < 1402843 * ((49 * 127) ^ 2 * P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left hrad10 (by norm_num)
                _ = (49 * 127) ^ 2 * (1402843 * P.p ^ 3) * n ^ 5 := by ring
                _ < (49 * 127) ^ 2 * (7082 * n) * n ^ 5 :=
                    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by positivity)) (pow_pos hperf.2 5)
                _ = (49 * 127) ^ 2 * 7082 * n ^ 6 := by ring
            have h4 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
            have hc : 524288 ^ 5 * R ^ 4 ≤ L ^ 4 * n :=
              le_trans (by dsimp only [L, R]; norm_num : 524288 ^ 5 * R ^ 4 ≤ L ^ 4 * 10 ^ 17)
                (Nat.mul_le_mul_left (L ^ 4) hn17)
            have h5 : L ^ 4 * (524288 * (radical n) ^ 8) ^ 5 < L ^ 4 * (n ^ 5) ^ 5 := by
              calc L ^ 4 * (524288 * (radical n) ^ 8) ^ 5 = 524288 ^ 5 * (L * (radical n) ^ 10) ^ 4 := by ring
                _ < 524288 ^ 5 * (R * n ^ 6) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
                _ = (524288 ^ 5 * R ^ 4) * n ^ 24 := by ring
                _ ≤ (L ^ 4 * n) * n ^ 24 := Nat.mul_le_mul_right _ hc
                _ = L ^ 4 * (n ^ 5) ^ 5 := by ring
            exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h5)
      · -- f >= 6, q % 3 = 1, 19 ≤ q, ALL r >= 3: C_max = 541,278 > 524,288!
        have hf6 : 6 ≤ f := by omega
        have h2q : 2 * q < 3 * r ^ (2 * f) := by
          have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
            rw [sigma_one_prime_pow hr_prime]
            exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hq_dvd_r))
            (two_mul_sigma_prime_pow_lt_three_mul_p3 hr_prime hr_odd (2 * f))
        have hp5 : (4 * 361) ^ 5 * P.p ^ 5 < (9 * 127) ^ 5 * T ^ 24 := by
          have h10 := Nat.pow_lt_pow_left h2q (by decide : 10 ≠ 0)
          have hle : r ^ (20 * f) ≤ T ^ 24 := by
            dsimp only [T]; rw [← pow_mul]; exact Nat.pow_le_pow_right hr_prime.pos (by omega)
          have h5p := Nat.pow_le_pow_left h361 5
          calc (4 * 361) ^ 5 * P.p ^ 5 = 2 ^ 10 * (361 * P.p) ^ 5 := by ring
            _ ≤ 2 ^ 10 * (127 * q ^ 2) ^ 5 := Nat.mul_le_mul_left _ h5p
            _ = 127 ^ 5 * (2 * q) ^ 10 := by ring
            _ < 127 ^ 5 * (3 * r ^ (2 * f)) ^ 10 := Nat.mul_lt_mul_of_pos_left h10 (by positivity)
            _ = (9 * 127) ^ 5 * r ^ (20 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 10 = 20 * f by ring]; ring
            _ ≤ (9 * 127) ^ 5 * T ^ 24 := Nat.mul_le_mul_left _ hle
        have hrad24 : (4 * 361) ^ 5 * (radical n) ^ 24 < (9 * 127) ^ 5 * P.p ^ 7 * n ^ 12 := by
          refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 5) ?_
          calc P.p ^ 5 * ((4 * 361) ^ 5 * (radical n) ^ 24) = ((4 * 361) ^ 5 * P.p ^ 5) * (radical n) ^ 24 := by ring
            _ < ((9 * 127) ^ 5 * T ^ 24) * (radical n) ^ 24 := Nat.mul_lt_mul_of_pos_right hp5 (pow_pos hrad_pos 24)
            _ = (9 * 127) ^ 5 * (T * radical n) ^ 24 := by ring
            _ ≤ (9 * 127) ^ 5 * (P.p * P.m) ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 24)
            _ = P.p ^ 5 * ((9 * 127) ^ 5 * P.p ^ 7 * (P.p * P.m ^ 2) ^ 12) := by ring
            _ = P.p ^ 5 * ((9 * 127) ^ 5 * P.p ^ 7 * n ^ 12) := by rw [← hn1]
        set L : ℕ := ((4 * 361) ^ 5) ^ 3 * 1402843 ^ 7
        set R : ℕ := ((9 * 127) ^ 5) ^ 3 * 7082 ^ 7
        have h72 : L * ((radical n) ^ 8) ^ 9 < R * n ^ 43 := by
          have hcube := Nat.pow_lt_pow_left hrad24 (by decide : 3 ≠ 0)
          have hp21 := Nat.pow_lt_pow_left h140 (by decide : 7 ≠ 0)
          dsimp only [L, R]
          calc ((4 * 361) ^ 5) ^ 3 * 1402843 ^ 7 * ((radical n) ^ 8) ^ 9
              = 1402843 ^ 7 * ((4 * 361) ^ 5 * (radical n) ^ 24) ^ 3 := by ring
            _ < 1402843 ^ 7 * ((9 * 127) ^ 5 * P.p ^ 7 * n ^ 12) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by positivity)
            _ = ((9 * 127) ^ 5) ^ 3 * (1402843 * P.p ^ 3) ^ 7 * n ^ 36 := by ring
            _ < ((9 * 127) ^ 5) ^ 3 * (7082 * n) ^ 7 * n ^ 36 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp21 (by positivity)) (pow_pos hperf.2 36)
            _ = ((9 * 127) ^ 5) ^ 3 * 7082 ^ 7 * n ^ 43 := by ring
        have hc : 524288 ^ 9 * R ≤ L * n ^ 2 := by
          have hn2 : (10 ^ 17) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn17 2
          exact le_trans (by dsimp only [L, R]; norm_num : 524288 ^ 9 * R ≤ L * (10 ^ 17) ^ 2)
            (Nat.mul_le_mul_left L hn2)
        have h9 : L * (524288 * (radical n) ^ 8) ^ 9 < L * (n ^ 5) ^ 9 := by
          calc L * (524288 * (radical n) ^ 8) ^ 9 = 524288 ^ 9 * (L * ((radical n) ^ 8) ^ 9) := by ring
            _ < 524288 ^ 9 * (R * n ^ 43) := Nat.mul_lt_mul_of_pos_left h72 (by positivity)
            _ = (524288 ^ 9 * R) * n ^ 43 := by ring
            _ ≤ (L * n ^ 2) * n ^ 43 := Nat.mul_le_mul_right _ hc
            _ = L * (n ^ 5) ^ 9 := by ring
        exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h9)
  · -- q % 3 = 2: EITHER q^2 ∣ σ(r^(2f)) (C_max > 8e11) OR ∃ t ≠ q, r with 2 ≤ e_t => 3*T*rad ≤ P.p*P.m (C_max > 161M)!
    have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
      have hq2_m2 : q ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
      have hq2_d : q ^ 2 ∣ P.index := ((hq_prime.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hq2_m2)
      rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_d P.p
    have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
        ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) := by
      rw [sigma_m_prod_p3 P, ← Finset.mul_prod_erase P.m.primeFactors (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hq_mem]
    have hq2_rest : q ^ 2 ∣ ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) :=
      ((coprime_prime_sigma_one_prime_pow hq_prime _).pow_left 2).dvd_of_dvd_mul_left (hσm_split ▸ hq2_dvd_σm)
    by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ (2 * f))
    · -- Subcase q^2 ∣ σ(r^(2f)): 4*P.p < 9*r^(2f) => 16*P.p^2 < 81*T^5 (since 5 ≤ f => 4*f ≤ 5*(f-1)) => C_max > 8e11!
      have h2q2 : 2 * q ^ 2 < 3 * r ^ (2 * f) := by
        have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
          rw [sigma_one_prime_pow hr_prime]
          exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hq2_r))
          (two_mul_sigma_prime_pow_lt_three_mul_p3 hr_prime hr_odd (2 * f))
      have h16p2 : 16 * P.p ^ 2 < 81 * T ^ 5 := by
        have h4p : 4 * P.p < 9 * r ^ (2 * f) := by
          calc 4 * P.p = 2 * (2 * P.p) := by ring
            _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
            _ = 3 * (2 * q ^ 2) := by ring
            _ < 3 * (3 * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left h2q2 (by decide)
            _ = 9 * r ^ (2 * f) := by ring
        have hsq := Nat.pow_lt_pow_left h4p (by decide : 2 ≠ 0)
        have hle : r ^ (4 * f) ≤ T ^ 5 := by dsimp only [T]; rw [← pow_mul]; exact Nat.pow_le_pow_right hr_prime.pos (by omega)
        calc 16 * P.p ^ 2 = (4 * P.p) ^ 2 := by ring
          _ < (9 * r ^ (2 * f)) ^ 2 := hsq
          _ = 81 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
          _ ≤ 81 * T ^ 5 := Nat.mul_le_mul_left 81 hle
      have hrad10 : 256 * (radical n) ^ 10 < 6561 * P.p * n ^ 5 := by
        have hsq := Nat.pow_lt_pow_left h16p2 (by decide : 2 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 4) ?_
        calc P.p ^ 4 * (256 * (radical n) ^ 10) = (16 * P.p ^ 2) ^ 2 * (radical n) ^ 10 := by ring
          _ < (81 * T ^ 5) ^ 2 * (radical n) ^ 10 := Nat.mul_lt_mul_of_pos_right hsq (pow_pos hrad_pos 10)
          _ = 6561 * (T * radical n) ^ 10 := by ring
          _ ≤ 6561 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left 6561 (Nat.pow_le_pow_left hT_rad 10)
          _ = P.p ^ 4 * (6561 * P.p * (P.p * P.m ^ 2) ^ 5) := by ring
          _ = P.p ^ 4 * (6561 * P.p * n ^ 5) := by rw [← hn1]
      set L : ℕ := 256 ^ 3 * 1402843
      set R : ℕ := 6561 ^ 3 * 7082
      have h30 : L * (radical n) ^ 30 < R * n ^ 16 := by
        have h3 := Nat.pow_lt_pow_left hrad10 (by decide : 3 ≠ 0)
        dsimp only [L, R]
        calc 256 ^ 3 * 1402843 * (radical n) ^ 30 = 1402843 * (256 * (radical n) ^ 10) ^ 3 := by ring
          _ < 1402843 * (6561 * P.p * n ^ 5) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by norm_num)
          _ = 6561 ^ 3 * (1402843 * P.p ^ 3) * n ^ 15 := by ring
          _ < 6561 ^ 3 * (7082 * n) * n ^ 15 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by positivity)) (pow_pos hperf.2 15)
          _ = 6561 ^ 3 * 7082 * n ^ 16 := by ring
      have h4 := Nat.pow_lt_pow_left h30 (by decide : 4 ≠ 0)
      have hn11 : (10 ^ 17) ^ 11 ≤ n ^ 11 := Nat.pow_le_pow_left hn17 11
      have hc : 524288 ^ 15 * R ^ 4 ≤ L ^ 4 * n ^ 11 :=
        le_trans (by dsimp only [L, R]; norm_num : 524288 ^ 15 * R ^ 4 ≤ L ^ 4 * (10 ^ 17) ^ 11)
          (Nat.mul_le_mul_left (L ^ 4) hn11)
      have h15 : L ^ 4 * (524288 * (radical n) ^ 8) ^ 15 < L ^ 4 * (n ^ 5) ^ 15 := by
        calc L ^ 4 * (524288 * (radical n) ^ 8) ^ 15 = 524288 ^ 15 * (L * (radical n) ^ 30) ^ 4 := by ring
          _ < 524288 ^ 15 * (R * n ^ 16) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = (524288 ^ 15 * R ^ 4) * n ^ 64 := by ring
          _ ≤ (L ^ 4 * n ^ 11) * n ^ 64 := Nat.mul_le_mul_right _ hc
          _ = L ^ 4 * (n ^ 5) ^ 15 := by ring
      exact lt_of_pow_lt_pow_left₀ 15 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h15)
    · -- Subcase ¬(q^2 ∣ σ(r^(2f))): ∃ t ≠ q, r, q ∣ σ(t^(2e_t)); since q % 3 = 2, e_t ≥ 2 => 3*T*rad ≤ P.p*P.m!
      have hr_er : r ∈ P.m.primeFactors.erase q := Finset.mem_erase.mpr ⟨hr_neq, hr_mem⟩
      have hrest_split : ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) =
          σ 1 (r ^ (2 * f)) * ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s)) := by
        rw [← Finset.mul_prod_erase (P.m.primeFactors.erase q) (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hr_er]
      obtain ⟨A, hA⟩ := hq_dvd_r
      have hq_nA : ¬ (q ∣ A) := fun h ↦ hq2_r (by rw [sq, hA]; exact mul_dvd_mul_left q h)
      have hq_other : q ∣ ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s)) := by
        have h1 : q * q ∣ q * (A * ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s))) := by
          rw [← sq, ← mul_assoc, ← hA, ← hrest_split]; exact hq2_rest
        exact (hq_prime.coprime_iff_not_dvd.mpr hq_nA).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hq_prime.pos).mp h1)
      obtain ⟨t, ht_er, hq_dvd_t⟩ := prime_dvd_finset_prod_p3 _ _ hq_prime hq_other
      have ht_ner : t ≠ r := (Finset.mem_erase.mp ht_er).1
      have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_er).2).2
      have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
      have ht_odd : Odd t := odd_of_mem_m_primeFactors_p3 hodd P ht_mem
      have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
      have het_ge1 : 1 ≤ P.m.factorization t :=
        (ht_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
      have het_ge2 : 2 ≤ P.m.factorization t := by
        by_contra hlt2
        have het1 : P.m.factorization t = 1 := by omega
        rw [het1, mul_one, sigma_one_prime_sq_p3 ht_prime] at hq_dvd_t
        exact not_dvd_phi3_of_prime_mod_three_eq_two_probe hq_prime hq_m2 t hq_dvd_t
      have h3T_rad : 3 * T * radical n ≤ P.p * P.m := by
        have h1 := mul_pow_pred_mul_radical_le_p3 hm_pos.ne' hr_mem ht_mem ht_ner het_ge2
        calc 3 * T * radical n ≤ t * T * radical n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right T ht3)
          _ = P.p * (t * T * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      -- Unified for ALL 5 ≤ f (since 4*f ≤ 5*(f-1)): 64*p^2 < 729*T^10 => 5184*Ap*rad^10 < Bp*n^6 => C_max = 161M!
      have h2q : 2 * q < 3 * r ^ (2 * f) := by
        have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
          rw [sigma_one_prime_pow hr_prime]
          exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos ⟨A, hA⟩))
          (two_mul_sigma_prime_pow_lt_three_mul_p3 hr_prime hr_odd (2 * f))
      have h64p2 : 64 * P.p ^ 2 < 729 * T ^ 10 := by
        have h8p : 8 * P.p < 27 * r ^ (4 * f) := by
          have hsq := Nat.pow_lt_pow_left h2q (by decide : 2 ≠ 0)
          calc 8 * P.p = 4 * (2 * P.p) := by ring
            _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
            _ = 3 * (2 * q) ^ 2 := by ring
            _ < 3 * (3 * r ^ (2 * f)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 27 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
        have hsq := Nat.pow_lt_pow_left h8p (by decide : 2 ≠ 0)
        have hle : r ^ (8 * f) ≤ T ^ 10 := by dsimp only [T]; rw [← pow_mul]; exact Nat.pow_le_pow_right hr_prime.pos (by omega)
        calc 64 * P.p ^ 2 = (8 * P.p) ^ 2 := by ring
          _ < (27 * r ^ (4 * f)) ^ 2 := hsq
          _ = 729 * r ^ (8 * f) := by rw [mul_pow, ← pow_mul, show 4 * f * 2 = 8 * f by ring]; ring
          _ ≤ 729 * T ^ 10 := Nat.mul_le_mul_left 729 hle
      have hrad10 : 5184 * (radical n) ^ 10 < P.p ^ 3 * n ^ 5 := by
        refine Nat.lt_of_mul_lt_mul_left (a := 729 * P.p ^ 2) ?_
        calc (729 * P.p ^ 2) * (5184 * (radical n) ^ 10) = (64 * P.p ^ 2) * (3 ^ 10 * (radical n) ^ 10) := by ring
          _ < (729 * T ^ 10) * (3 ^ 10 * (radical n) ^ 10) := Nat.mul_lt_mul_of_pos_right h64p2 (by positivity)
          _ = 729 * (3 * T * radical n) ^ 10 := by ring
          _ ≤ 729 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_left h3T_rad 10)
          _ = (729 * P.p ^ 2) * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
          _ = (729 * P.p ^ 2) * (P.p ^ 3 * n ^ 5) := by rw [← hn1]
      set L : ℕ := 5184 * 1402843
      set R : ℕ := 7082
      have h10 : L * (radical n) ^ 10 < R * n ^ 6 := by
        dsimp only [L, R]
        calc 5184 * 1402843 * (radical n) ^ 10 = 1402843 * (5184 * (radical n) ^ 10) := by ring
          _ < 1402843 * (P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left hrad10 (by norm_num)
          _ = (1402843 * P.p ^ 3) * n ^ 5 := by ring
          _ < (7082 * n) * n ^ 5 := Nat.mul_lt_mul_of_pos_right h140 (pow_pos hperf.2 5)
          _ = 7082 * n ^ 6 := by ring
      have h4 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
      have hc : 524288 ^ 5 * R ^ 4 ≤ L ^ 4 * n :=
        le_trans (by dsimp only [L, R]; norm_num : 524288 ^ 5 * R ^ 4 ≤ L ^ 4 * 10 ^ 17)
          (Nat.mul_le_mul_left (L ^ 4) hn17)
      have h5 : L ^ 4 * (524288 * (radical n) ^ 8) ^ 5 < L ^ 4 * (n ^ 5) ^ 5 := by
        calc L ^ 4 * (524288 * (radical n) ^ 8) ^ 5 = 524288 ^ 5 * (L * (radical n) ^ 10) ^ 4 := by ring
          _ < 524288 ^ 5 * (R * n ^ 6) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = (524288 ^ 5 * R ^ 4) * n ^ 24 := by ring
          _ ≤ (L ^ 4 * n) * n ^ 24 := Nat.mul_le_mul_right _ hc
          _ = L ^ 4 * (n ^ 5) ^ 5 := by ring
      exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h5)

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

/-- **[Sonde 4 — Lemme 1 (Parfaits pairs `33550336 < n` → `2^21` & `524288 * rad^8 < n^5`, optimalité `33550336`)]** -/
theorem even_perfect_2pow21_and_33550336_optimal_probe :
    (∀ k : ℕ, 17 ≤ k → Nat.Prime (2 ^ k - 1) →
      2097152 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5 ∧
      524288 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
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
    have h21 : 2097152 * (radical (2 ^ (k - 1) * M)) ^ 8 < (2 ^ (k - 1) * M) ^ 5 := by
      calc 2097152 * (radical (2 ^ (k - 1) * M)) ^ 8 ≤ 2 ^ 21 * (2 ^ 8 * M ^ 8) := Nat.mul_le_mul_left 2097152 hrad8
        _ = (2 ^ 29 * M ^ 3) * M ^ 5 := by ring
        _ < (2 ^ 29 * 2 ^ (3 * k)) * M ^ 5 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
        _ = 2 ^ (29 + 3 * k) * M ^ 5 := by rw [← pow_add]
        _ ≤ 2 ^ (5 * (k - 1)) * M ^ 5 := Nat.mul_le_mul_right _ hexp
        _ = (2 ^ (k - 1) * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm 5 (k - 1)]
    exact ⟨h21, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 524288 ≤ 2097152)) h21⟩
  · have h8191 : Nat.Prime 8191 := by norm_num
    have h33_eq : (33550336 : ℕ) = 2 ^ 12 * 8191 := by norm_num
    have hperf33 : Nat.Perfect 33550336 := by
      rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num), ← sigma_one_apply, h33_eq]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (2 ^ 12) 8191),
        sigma_one_prime_pow Nat.prime_two, show (8191 : ℕ) = 8191 ^ 1 by norm_num, sigma_one_prime_pow h8191]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    have hrad33 : radical 33550336 = 16382 := by
      unfold radical
      have hpf : (33550336 : ℕ).primeFactors = {2, 8191} := by
        rw [h33_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h8191.primeFactors]; decide
      rw [hpf]; norm_num
    refine ⟨hperf33, hrad33, ?_, ?_⟩ <;> (rw [hrad33]; norm_num)

/-- **[Sonde 4 — Lemme 2 (Certificats LP exacts dans `ℚ` : H2a brisé, C2 `r_2^2∣h`, Mur Simple C1+levier, témoins C1 & C2)]** -/
theorem klurman_h2a_broken_and_c1_single_wall_certificates_v4 :
    -- (1) All 6 H2a divisibility subcases strictly <= 31/50 < 5/8:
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
      xm = 3 / 8 ∧ xp + 2 * xm = 1 ∧ xp ≤ sum_xr + 2 * xc ∧ xrad = 5 / 8) ∧
    -- (4) Residual C2(2d-iii, e_t=1) primal witness saturating 5/8:
    (let xp : ℚ := 1 / 4; let xq : ℚ := 1 / 8; let xr1 : ℚ := 1 / 16
     let xr2 : ℚ := 1 / 8; let xt : ℚ := 1 / 16; let xrad : ℚ := 5 / 8
     xp + 2 * xq + 2 * xr1 + 2 * xr2 + 2 * xt = 1 ∧
     2 * xp + 2 * xr1 + 2 * xr2 + 2 * xt = 1 ∧
     xq + xr1 + xt = 2 * xr2 ∧ xr1 + xr2 + xt = xp ∧ 2 * xrad - xp = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro xp xq xr xt xrad hM0 hW2 hW3 hW4 hW4t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEx <;> linarith
  · intro xp xq xr xrad hW1 hC1a hC1b hC1c; linarith
  · intro L _hL
    have hxc : (0 : ℚ) < 1 / (4 * (2 : ℚ) ^ L) := by positivity
    refine ⟨by ring, by ring, by linarith, by ring⟩
  · norm_num

/-- **[Sonde 4 — Lemme 3 (Filtre anti-*spoof* HISTORIQUE `O(1)` : même le VRAI `rad(N)` viole `16384` et `524288` !)]** -/
theorem descartesSpoof_radical_regime_tight_v4_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (524288 * N ^ 5 < F ^ 8 ∧ N ^ 31 < F ^ 50) ∧
    (radical N = 3480477 ∧ N ^ 5 < 16384 * (radical N) ^ 8 ∧ N ^ 5 < 524288 * (radical N) ^ 8) ∧
    ((radical N) ^ 50 < N ^ 31) := by
  intro N F
  set a : ℕ := 3003
  set b : ℕ := 22021
  have hN : N = a * (a * b) := by dsimp only [N, a, b]; unfold descartesSpoof spoofValue; norm_num
  have hF : F = a * b := by dsimp only [F, a, b]; unfold descartesSpoof spoofFormalBaseProduct; norm_num
  have hradN : radical N = 3480477 := descartesSpoof_radical_regime_tight_v2_filter.2.1
  have hN_val : N = 198585576189 := by rw [hN]; dsimp only [a, b]
  have h524_F : 524288 * N ^ 5 < F ^ 8 := by
    have hcore : 524288 * a ^ 2 < b ^ 3 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 8 * b ^ 5 := by dsimp only [a, b]; positivity
    calc 524288 * N ^ 5 = (a ^ 8 * b ^ 5) * (524288 * a ^ 2) := by rw [hN]; ring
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
  have h524_N_viol : N ^ 5 < 524288 * (radical N) ^ 8 :=
    lt_of_lt_of_le h16384_N_viol (Nat.mul_le_mul_right _ (by decide))
  have h50_N_pass : (radical N) ^ 50 < N ^ 31 := by
    rw [hradN, hN_val]
    have h1 : 3480477 ^ 50 < (35 * 10 ^ 5) ^ 50 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (35 * 10 ^ 5) ^ 50 < (198 * 10 ^ 9) ^ 31 := by
      rw [mul_pow, mul_pow]
      have hc : 35 ^ 50 < 198 ^ 31 * 10 ^ 29 := by norm_num
      have h10 : 10 ^ 29 * (10 ^ 5) ^ 50 = (10 ^ 9) ^ 31 := by rw [← pow_mul, ← pow_mul, ← pow_add]
      calc 35 ^ 50 * (10 ^ 5) ^ 50 < (198 ^ 31 * 10 ^ 29) * (10 ^ 5) ^ 50 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 198 ^ 31 * (10 ^ 29 * (10 ^ 5) ^ 50) := by rw [mul_assoc]
        _ = 198 ^ 31 * (10 ^ 9) ^ 31 := by rw [h10]
    have h3 : (198 * 10 ^ 9) ^ 31 < 198585576189 ^ 31 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    exact lt_trans (lt_trans h1 h2) h3
  exact ⟨⟨h524_F, h50_F⟩, ⟨hradN, h16384_N_viol, h524_N_viol⟩, h50_N_pass⟩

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
    run_probe("SONDE 3 (Blocs 3-4a: C1 269*K^4 + Single-Lever + Pocklington 12207031 + H2b f>=4 -> 524,288)", PROBE_3)
    run_probe("SONDE 4 (Blocs 4b-5: 33550336 optimal + Single-Wall LP Q + HISTORIC anti-spoof 524,288)", PROBE_4)


if __name__ == "__main__":
    main()
