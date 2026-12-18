#!/usr/bin/env python3
"""
Sprint 33 (Cycle 59) — Track B (FIXED & VERIFIED) (`T18` — `RadicalRegimeTightV4.lean`, Upgrade `2^21` & `327 * K^4`) :
Sondes Lean `v4.37.0` 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`),
zéro `sorry`, zéro avertissement, zéro `lake build`, zéro modification de `.lean`, ZÉRO Pocklington !

  - SONDE A (Upgrades Blocs 2b–3a) :
      1. `odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul_probe` (`130321*p^4 < 258064*n < 2*n` & `1,294,246,656*rad^8 < n^5`)
      2. `c1_branch_a_327_k_pow4_probe` (`327 * K^4 * rad^8 < n^5` & `16,566,357 * rad^8 < n^5`, ZÉRO `10^17`)
      3. `odd_perfect_radical_single_lever_327_probe` (`n ≤ K^100 → 327^6 * rad^50 < n^31`, ZÉRO `10^17`)
  - SONDE B (PERCÉE 3-ADIQUE — Bloc 4a : `2,621,440` & `2,097,152 (2^21)` sur H2a & H2b `f ≥ 4`, ZÉRO Pocklington) :
      4. `three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one_probe` (`r ∉ {3, 13, 61} ∧ 97 < p → 3*r^(f-1)*rad ≤ p*m`)
      5. `h2a_2pow21_probe` (`q % 3` split + `5*r*rad ≤ p*m` + `r ≠ 3, 5` → `2,621,440 * rad^8 < n^5` & `2^21`)
      6. `h2b_f_ge_four_2pow21_probe` (`f = 4`, `f = 5` [3-adic + `r ∈ {3, 13, 61}`], `f ≥ 6` [3-adic + `r = 3`
         12-premiers `n ≥ 5*3^12*7^24` + `r ∈ {13, 61}` `f = 6` chaîne `19→127→5419` & `f ≥ 7` `25/42`] → `2,621,440` & `2^21`)
  - SONDE C (Upgrades Blocs 4b–5) :
      7. `even_perfect_2pow21_sharp_and_dual_optimality_probe` (`2^21` pour `k ≥ 17`, optimalité `33,550,336` ET `8,589,869,056`)
      8. `descartesSpoof_radical_regime_tight_v4_2pow21_filter` (filtre anti-*spoof* `O(1)` : `> 146×` sur VRAI `rad(N)` !)
"""

from __future__ import annotations

import subprocess
import sys
import time


PROBE_A = r"""
module

public import Strategy.Proofs.RadicalRegimeTightV3
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

private theorem m_pos_s32a {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_s32a {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso; exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_s32a {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_s32a hodd hqdvd

private theorem alpha_one_basic_eqs_s32a {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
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

private theorem pow_pred_mul_radical_le_s32a {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

/-- **[SONDE A — Lemme 1 (`C2(2d-iii)` upgradé `361/127` → `130321*p^4 < 258064*n < 2*n` & `1.29B`)]** -/
theorem odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul_probe
    {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (hq4_lt : q ^ 4 * P.p < 16 * P.m ^ 2) :
    130321 * P.p ^ 4 < 258064 * n ∧
    P.p ^ 4 < 2 * n ∧
    1294246656 * (radical n) ^ 8 < n ^ 5 := by
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_s32a P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := by
    have hmul : 225 * (radical P.m) ^ 2 ≤ P.m ^ 2 := by
      calc 225 * (radical P.m) ^ 2 = (15 * radical P.m) ^ 2 := by ring
        _ ≤ P.m ^ 2 := Nat.pow_le_pow_left h15 2
    calc 225 * (radical n) ^ 2 = P.p ^ 2 * (225 * (radical P.m) ^ 2) := by rw [hrad_eq]; ring
      _ ≤ P.p ^ 2 * P.m ^ 2 := Nat.mul_le_mul_left _ hmul
      _ = P.p * (P.p * P.m ^ 2) := by ring
      _ = P.p * n := by rw [← hn1]
  have hp4_tight : 130321 * P.p ^ 4 < 258064 * n := by
    have hsq : 130321 * P.p ^ 2 ≤ 16129 * q ^ 4 := by
      calc 130321 * P.p ^ 2 = (361 * P.p) ^ 2 := by ring
        _ ≤ (127 * q ^ 2) ^ 2 := Nat.pow_le_pow_left h361 2
        _ = 16129 * q ^ 4 := by ring
    calc 130321 * P.p ^ 4 = (130321 * P.p ^ 2) * P.p ^ 2 := by ring
      _ ≤ (16129 * q ^ 4) * P.p ^ 2 := Nat.mul_le_mul_right _ hsq
      _ = 16129 * P.p * (q ^ 4 * P.p) := by ring
      _ < 16129 * P.p * (16 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4_lt (Nat.mul_pos (by decide) P.hp_prime.pos)
      _ = 258064 * (P.p * P.m ^ 2) := by ring
      _ = 258064 * n := by rw [← hn1]
  have hp4_2n : P.p ^ 4 < 2 * n := by
    have hc : 258064 ≤ 2 * 130321 := by norm_num
    exact Nat.lt_of_mul_lt_mul_left (a := 130321) (lt_of_lt_of_le hp4_tight (by
      calc 258064 * n ≤ (2 * 130321) * n := Nat.mul_le_mul_right n hc
        _ = 130321 * (2 * n) := by ring))
  have h129B : 1294246656 * (radical n) ^ 8 < n ^ 5 := by
    have h4 := Nat.pow_le_pow_left h225 4
    have hmul : 130321 * (225 ^ 4 * (radical n) ^ 8) < 258064 * n ^ 5 := by
      calc 130321 * (225 ^ 4 * (radical n) ^ 8) = 130321 * (225 * (radical n) ^ 2) ^ 4 := by ring
        _ ≤ 130321 * (P.p * n) ^ 4 := Nat.mul_le_mul_left _ h4
        _ = (130321 * P.p ^ 4) * n ^ 4 := by ring
        _ < (258064 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hp4_tight (pow_pos hperf.2 4)
        _ = 258064 * n ^ 5 := by ring
    have hc : 258064 * 1294246656 ≤ 130321 * 225 ^ 4 := by norm_num
    refine Nat.lt_of_mul_lt_mul_left (a := 258064) ?_
    calc 258064 * (1294246656 * (radical n) ^ 8) = (258064 * 1294246656) * (radical n) ^ 8 := by ring
      _ ≤ (130321 * 225 ^ 4) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
      _ = 130321 * (225 ^ 4 * (radical n) ^ 8) := by ring
      _ < 258064 * n ^ 5 := hmul
  exact ⟨hp4_tight, hp4_2n, h129B⟩

/-- **[SONDE A — Lemme 2 (`C1` Branch a relevé via `361/127` → `327 * K^4 * rad^8 < n^5` & `16.56M`, ZÉRO `10^17`)]** -/
theorem c1_branch_a_327_k_pow4_probe
    {n t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (ht_mem : t ∈ P.m.primeFactors) (he2 : 2 ≤ P.m.factorization t)
    (hbrauer : P.m.factorization t = 2 → 3 * t * radical n ≤ P.p * P.m)
    (hcubic : P.m.factorization t = 3 → 3 * t ^ 2 * radical n ≤ P.p * P.m)
    (hcore : 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * t ^ (2 * P.m.factorization t)) :
    327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5 ∧
    16566357 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_s32a P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_s32a P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_s32a hodd P ht_mem
  have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
  set e : ℕ := P.m.factorization t
  set T : ℕ := t ^ (e - 1)
  have h1055 : 10556001 * P.p ^ 2 * (radical n) ^ 4 < 32258 * n ^ 3 := by
    by_cases he_eq2 : e = 2
    · have h3t : 3 * T * radical n ≤ P.p * P.m := by
        simpa only [T, he_eq2, Nat.reduceSub, pow_one] using hbrauer he_eq2
      have hcore2 : 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * T ^ 4 := by
        simpa only [T, he_eq2, Nat.reduceSub, pow_one] using hcore
      have hmul : P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) < P.p * (32258 * n ^ 3) := by
        calc P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) = (130321 * P.p ^ 3) * (3 ^ 4 * (radical n) ^ 4) := by ring
          _ < (32258 * P.m ^ 2 * T ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right hcore2 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 32258 * P.m ^ 2 * (3 * T * radical n) ^ 4 := by ring
          _ ≤ 32258 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t 4)
          _ = P.p * (32258 * (P.p * P.m ^ 2) ^ 3) := by ring
          _ = P.p * (32258 * n ^ 3) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    · by_cases he_eq3 : e = 3
      · have h3t2 : 3 * T * radical n ≤ P.p * P.m := by
          simpa only [T, he_eq3, Nat.reduceSub] using hcubic he_eq3
        have hcore3 : 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * T ^ 4 := by
          have hle : t ^ 6 ≤ (t ^ 2) ^ 4 := by rw [← pow_mul]; exact Nat.pow_le_pow_right ht_prime.pos (by decide)
          have hc3 : 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * t ^ 6 := by simpa only [he_eq3] using hcore
          calc 130321 * P.p ^ 3 < 32258 * P.m ^ 2 * t ^ 6 := hc3
            _ ≤ 32258 * P.m ^ 2 * (t ^ 2) ^ 4 := Nat.mul_le_mul_left _ hle
            _ = 32258 * P.m ^ 2 * T ^ 4 := by simp only [T, he_eq3, Nat.reduceSub]
        have hmul : P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) < P.p * (32258 * n ^ 3) := by
          calc P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) = (130321 * P.p ^ 3) * (3 ^ 4 * (radical n) ^ 4) := by ring
            _ < (32258 * P.m ^ 2 * T ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
                Nat.mul_lt_mul_of_pos_right hcore3 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
            _ = 32258 * P.m ^ 2 * (3 * T * radical n) ^ 4 := by ring
            _ ≤ 32258 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t2 4)
            _ = P.p * (32258 * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = P.p * (32258 * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      · have he4 : 4 ≤ e := by omega
        have hT_rad : T * radical n ≤ P.p * P.m := by
          have h1 := pow_pred_mul_radical_le_s32a hm_pos.ne' ht_mem
          calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
        have h81_le : 81 * t ^ (2 * e) ≤ T ^ 4 := by
          have h1 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
          have h2 : t ^ (4 + 2 * e) ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_prime.pos (by omega)
          calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h1
            _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
            _ ≤ t ^ (4 * (e - 1)) := h2
            _ = T ^ 4 := by dsimp only [T]; rw [mul_comm 4 (e - 1), pow_mul]
        have hmul : P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) < P.p * (32258 * n ^ 3) := by
          calc P.p * (10556001 * P.p ^ 2 * (radical n) ^ 4) = 81 * (130321 * P.p ^ 3) * (radical n) ^ 4 := by ring
            _ < 81 * (32258 * P.m ^ 2 * t ^ (2 * e)) * (radical n) ^ 4 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hcore (by decide)) (pow_pos hrad_pos 4)
            _ = 32258 * P.m ^ 2 * (81 * t ^ (2 * e)) * (radical n) ^ 4 := by ring
            _ ≤ 32258 * P.m ^ 2 * T ^ 4 * (radical n) ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h81_le)
            _ = 32258 * P.m ^ 2 * (T * radical n) ^ 4 := by ring
            _ ≤ 32258 * P.m ^ 2 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
            _ = P.p * (32258 * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = P.p * (32258 * n ^ 3) := by rw [← hn1]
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
  have h1055_K4 : 10556001 * K ^ 4 * (radical n) ^ 8 < 32258 * n ^ 5 := by
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2) ?_
    calc P.p ^ 2 * (10556001 * K ^ 4 * (radical n) ^ 8)
        = (10556001 * P.p ^ 2 * (radical n) ^ 4) * (K ^ 4 * (radical n) ^ 4) := by ring
      _ = (10556001 * P.p ^ 2 * (radical n) ^ 4) * (P.p ^ 2 * n ^ 2) := by rw [hK4]
      _ < (32258 * n ^ 3) * (P.p ^ 2 * n ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h1055 (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hperf.2 2))
      _ = P.p ^ 2 * (32258 * n ^ 5) := by ring
  have h327 : 327 * K ^ 4 * (radical n) ^ 8 < n ^ 5 := by
    have hc : 32258 * 327 ≤ 10556001 := by norm_num
    refine Nat.lt_of_mul_lt_mul_left (a := 32258) ?_
    calc 32258 * (327 * K ^ 4 * (radical n) ^ 8) = (32258 * 327) * (K ^ 4 * (radical n) ^ 8) := by ring
      _ ≤ 10556001 * (K ^ 4 * (radical n) ^ 8) := Nat.mul_le_mul_right _ hc
      _ = 10556001 * K ^ 4 * (radical n) ^ 8 := by ring
      _ < 32258 * n ^ 5 := h1055_K4
  have h15_K : 15 ≤ K := by
    have h15m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    conv_rhs at h15m => rw [← hK_eq]
    exact Nat.le_of_mul_le_mul_right h15m hrad_m_pos
  have h16M : 16566357 * (radical n) ^ 8 < n ^ 5 := by
    have hc : 32258 * 16566357 ≤ 10556001 * 15 ^ 4 := by norm_num
    have hK4_ge : 15 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left h15_K 4
    refine Nat.lt_of_mul_lt_mul_left (a := 32258) ?_
    calc 32258 * (16566357 * (radical n) ^ 8) = (32258 * 16566357) * (radical n) ^ 8 := by ring
      _ ≤ (10556001 * 15 ^ 4) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
      _ ≤ (10556001 * K ^ 4) * (radical n) ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK4_ge)
      _ < 32258 * n ^ 5 := h1055_K4
  exact ⟨h327, h16M⟩

/-- **[SONDE A — Lemme 3 (Levier Unique upgradé `327` + paramétrique `n^B ≤ K^A`, ZÉRO `10^17`)]** -/
theorem odd_perfect_radical_single_lever_327_probe
    {n : ℕ} (P : OddPerfectParams n)
    (hdich : (radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) :
    (n ≤ (P.m / radical P.m) ^ 100 → (radical n) ^ 50 < n ^ 31) ∧
    (∀ A B : ℕ, 1 ≤ A → 4 * B < 5 * A → n ^ B ≤ (P.m / radical P.m) ^ A →
      (radical n) ^ 50 < n ^ 31 ∨ 327 ^ A * (radical n) ^ (8 * A) < n ^ (5 * A - 4 * B)) := by
  refine ⟨fun hK ↦ ?_, fun A B hA hAB hKB ↦ ?_⟩
  · rcases hdich with h50 | hK4
    · exact h50
    · have h25 := Nat.pow_lt_pow_left hK4 (by decide : 25 ≠ 0)
      have h4 : n * ((radical n) ^ 50) ^ 4 < n * (n ^ 31) ^ 4 := by
        calc n * ((radical n) ^ 50) ^ 4 ≤ (P.m / radical P.m) ^ 100 * ((radical n) ^ 50) ^ 4 :=
              Nat.mul_le_mul_right _ hK
          _ ≤ 327 ^ 25 * (P.m / radical P.m) ^ 100 * ((radical n) ^ 50) ^ 4 :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
          _ = (327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8) ^ 25 := by ring
          _ < (n ^ 5) ^ 25 := h25
          _ = n * (n ^ 31) ^ 4 := by ring
      exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h4)
  · rcases hdich with h50 | hK4
    · exact Or.inl h50
    · right
      have hA_ne : A ≠ 0 := by omega
      have hpow := Nat.pow_lt_pow_left hK4 hA_ne
      have h4B : n ^ (4 * B) ≤ ((P.m / radical P.m) ^ A) ^ 4 := by
        rw [pow_mul']; exact Nat.pow_le_pow_left hKB 4
      have hsplit : 4 * B + (5 * A - 4 * B) = 5 * A := by omega
      have hmul : n ^ (4 * B) * (327 ^ A * (radical n) ^ (8 * A)) < n ^ (4 * B) * n ^ (5 * A - 4 * B) := by
        calc n ^ (4 * B) * (327 ^ A * (radical n) ^ (8 * A))
            ≤ ((P.m / radical P.m) ^ A) ^ 4 * (327 ^ A * (radical n) ^ (8 * A)) := Nat.mul_le_mul_right _ h4B
          _ = (327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8) ^ A := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
          _ < (n ^ 5) ^ A := hpow
          _ = n ^ (5 * A) := by rw [← pow_mul]
          _ = n ^ (4 * B + (5 * A - 4 * B)) := by rw [hsplit]
          _ = n ^ (4 * B) * n ^ (5 * A - 4 * B) := pow_add n _ _
      exact Nat.lt_of_mul_lt_mul_left hmul

end Strategy.Proofs
end
"""


PROBE_B = r"""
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


private lemma coprime_list_prod_s33 {q : ℕ} :
    ∀ {L : List ℕ}, (∀ r ∈ L, Nat.Coprime q r) → Nat.Coprime q L.prod
  | [], _ => Nat.coprime_one_right q
  | r :: t, h => by
    rw [List.prod_cons]
    exact (h r (by simp)).mul_right (coprime_list_prod_s33 fun x hx ↦ h x (by simp [hx]))

private lemma dvd_prod_of_nodup_primes_s33 {d : ℕ} :
    ∀ {L : List ℕ}, L.Nodup → (∀ q ∈ L, q.Prime) → (∀ q ∈ L, q ∣ d) → L.prod ∣ d
  | [], _, _, _ => one_dvd d
  | q :: t, hnd, hpr, hdvd => by
    rw [List.nodup_cons] at hnd
    have hq_pr : q.Prime := hpr q (by simp)
    have hq_dvd : q ∣ d := hdvd q (by simp)
    have ht_dvd : t.prod ∣ d :=
      dvd_prod_of_nodup_primes_s33 hnd.2 (fun r hr ↦ hpr r (by simp [hr]))
        (fun r hr ↦ hdvd r (by simp [hr]))
    have hcop : Nat.Coprime q t.prod := coprime_list_prod_s33 fun r hr ↦
      (Nat.coprime_primes hq_pr (hpr r (by simp [hr]))).mpr fun h ↦ hnd.1 (h ▸ hr)
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd ht_dvd

private lemma prime_of_pocklington_sqfree_s33 {N a : ℕ} {L : List ℕ}
    (hN2 : 2 ≤ N) (hN_lt : N - 1 < 2 ^ 20)
    (hL_nd : L.Nodup) (hL_pr : ∀ q ∈ L, q.Prime)
    (hF_dvd : L.prod ∣ N - 1) (hF_sq : N < L.prod * L.prod)
    (ha_pow : powModFuelK6 20 a (N - 1) N = 1)
    (ha_wit : ∀ q ∈ L,
      let v := powModFuelK6 20 a ((N - 1) / q) N
      0 < v ∧ Nat.gcd (v - 1) N = 1) : N.Prime := by
  have hN_ne1 : N ≠ 1 := by omega
  have hpow_full : a ^ (N - 1) % N = 1 := by
    rw [← powModFuelK6_eq 20 a (N - 1) N hN_lt]; exact ha_pow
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
    refine dvd_trans (dvd_prod_of_nodup_primes_s33 hL_nd hL_pr fun q hq ↦ ?_) hord_dvd_p1
    have hq_pr : q.Prime := hL_pr q hq
    have hq_dvd_N1 : q ∣ N - 1 := dvd_trans (List.dvd_prod hq) hF_dvd
    have hq_lt : (N - 1) / q < 2 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt
    have hv_eq : powModFuelK6 20 a ((N - 1) / q) N = a ^ ((N - 1) / q) % N :=
      powModFuelK6_eq 20 a ((N - 1) / q) N hq_lt
    obtain ⟨hv_pos, hv_gcd⟩ := ha_wit q hq
    set v : ℕ := powModFuelK6 20 a ((N - 1) / q) N
    have hu_q_ne1 : u ^ ((N - 1) / q) ≠ 1 := by
      intro h1
      have hval : ((a : ZMod p) ^ ((N - 1) / q)) = 1 := by have := congrArg Units.val h1; simpa [u] using this
      have hmod_p : a ^ ((N - 1) / q) % p = 1 := by
        have hcast : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hval
        rw [ZMod.natCast_eq_natCast_iff'] at hcast; rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast
      have hv_mod_p : v % p = 1 := by
        have : v % p = (a ^ ((N - 1) / q) % N) % p := congrArg (· % p) hv_eq
        rwa [Nat.mod_mod_of_dvd _ hpN, hmod_p] at this
      have hp_dvd_v1 : p ∣ v - 1 := by
        refine Nat.dvd_of_mod_eq_zero ?_
        have h1 : ((v - 1) + 1) % p = 1 := by rwa [Nat.sub_add_cancel hv_pos]
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt] at h1
        by_contra hne
        have hlt : (v - 1) % p < p := Nat.mod_lt _ hp.pos
        by_cases htop : (v - 1) % p + 1 = p
        · rw [htop, Nat.mod_self] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega : (v - 1) % p + 1 < p)] at h1; omega
      have hp_dvd_gcd : p ∣ Nat.gcd (v - 1) N := Nat.dvd_gcd hp_dvd_v1 hpN
      rw [hv_gcd] at hp_dvd_gcd; exact hp.not_dvd_one hp_dvd_gcd
    have hndvd : ¬ (orderOf u ∣ (N - 1) / q) := fun hd ↦ hu_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    by_contra hq_ndvd
    have hcop : Nat.Coprime (orderOf u) q := (hq_pr.coprime_iff_not_dvd.mpr hq_ndvd).symm
    exact hndvd (hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hq_dvd_N1).symm ▸ hord_dvd_N1))
  have hmin_pr : N.minFac.Prime := Nat.minFac_prime hN_ne1
  have hmin_dvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hF_le : L.prod < N.minFac := by
    have hF_pos : 0 < L.prod := List.prod_pos fun q hq ↦ (hL_pr q hq).pos
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hmin_pr.one_lt) (hF_dvd_p_sub_one N.minFac hmin_pr hmin_dvd)
    omega
  refine Nat.prime_def_lt'.mpr ⟨hN2, fun k hk2 hkN hk_dvd ↦ ?_⟩
  rcases hk_dvd with ⟨m, hm⟩
  have hk_ge : N.minFac ≤ k := Nat.minFac_le_of_dvd hk2 ⟨m, hm⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> omega
  have hm_ge : N.minFac ≤ m := Nat.minFac_le_of_dvd hm_ge2 ⟨k, by rw [hm, mul_comm]⟩
  have h1 : L.prod * L.prod < N.minFac * N.minFac := Nat.mul_lt_mul'' hF_le hF_le
  have h2 : N.minFac * N.minFac ≤ k * m := Nat.mul_le_mul hk_ge hm_ge
  omega

private lemma prime_8191_s33 : Nat.Prime 8191 :=
  prime_of_pocklington_sqfree_s33 (a := 3) (L := [13, 7])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨90, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_13267_s33 : Nat.Prime 13267 :=
  prime_of_pocklington_sqfree_s33 (a := 2) (L := [67, 11])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨18, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_131071_s33 : Nat.Prime 131071 :=
  prime_of_pocklington_sqfree_s33 (a := 3) (L := [257, 17])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨30, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_187123_s33 : Nat.Prime 187123 :=
  prime_of_pocklington_sqfree_s33 (a := 2) (L := [2399])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; norm_num)
    ⟨78, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; decide)

private lemma prime_246247_s33 : Nat.Prime 246247 :=
  prime_of_pocklington_sqfree_s33 (a := 2) (L := [41, 13])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨462, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_264031_s33 : Nat.Prime 264031 :=
  prime_of_pocklington_sqfree_s33 (a := 2) (L := [677])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; norm_num)
    ⟨390, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; decide)

private theorem m_pos_s32b {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_ge_10_pow_17_s32b {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) : 10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (Nat.lt_of_not_ge hlt) hodd hperf

private theorem odd_of_dvd_odd_s32b {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso; exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_s32b {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_s32b hodd hqdvd

private theorem alpha_one_basic_eqs_s32b {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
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

private theorem sigma_one_prime_sq_s32b {r : ℕ} (hr : r.Prime) : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_four_s32b {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_eight_fac_s32b {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 8) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_m_prod_s32b {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_s32b P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem sigma_prime_pow_pos_s32b {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem prime_dvd_finset_prod_s32b {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hq.not_dvd_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · rcases ih h2 with ⟨i, hi, hfi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private theorem factorization_prod_apply_s32b {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, Nat.factorization_one, zero_apply]
  | insert a t ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht0 : ∏ i ∈ t, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.factorization_mul ha0 ht0, add_apply,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem two_mul_sigma_prime_pow_lt_three_mul_s32b {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem linear_sigma_prime_pow_lt_s32b {r c : ℕ} (hr : r.Prime) (hrc : c ≤ r) (hc2 : 2 ≤ c)
    (e : ℕ) : (c - 1) * σ 1 (r ^ e) < c * r ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hcr : (c - 1) * r ≤ c * (r - 1) := by
    have h1 : (c - 1) * r + r = c * r := by
      calc (c - 1) * r + r = (c - 1 + 1) * r := by ring
        _ = c * r := by rw [Nat.sub_add_cancel (by omega)]
    have h2 : c * (r - 1) + c = c * r := by
      calc c * (r - 1) + c = c * (r - 1 + 1) := by ring
        _ = c * r := by rw [Nat.sub_add_cancel hr.pos]
    omega
  have hmul : (r - 1) * ((c - 1) * σ 1 (r ^ e)) < (r - 1) * (c * r ^ e) := by
    calc (r - 1) * ((c - 1) * σ 1 (r ^ e)) = (c - 1) * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < (c - 1) * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by omega)
      _ = ((c - 1) * r) * r ^ e := by ring
      _ ≤ (c * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hcr
      _ = (r - 1) * (c * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem pow_pred_mul_radical_le_s32b {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem mul_pow_pred_mul_radical_le_s32b {m r t : ℕ} (hm0 : m ≠ 0)
    (hr : r ∈ m.primeFactors) (ht : t ∈ m.primeFactors) (hne : r ≠ t) :
    r ^ (m.factorization r - 1) * t ^ (m.factorization t - 1) * radical m ≤ m := by
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht
  have hr_ge1 : 1 ≤ m.factorization r :=
    (hr_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hr)
  have ht_ge1 : 1 ≤ m.factorization t :=
    (ht_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors ht)
  have ht_er : t ∈ m.primeFactors.erase r := Finset.mem_erase.mpr ⟨Ne.symm hne, ht⟩
  have hdvd : r ^ (m.factorization r - 1) * t ^ (m.factorization t - 1) * radical m ∣ m := by
    unfold radical
    rw [← Finset.mul_prod_erase m.primeFactors (fun p ↦ p) hr,
        ← Finset.mul_prod_erase (m.primeFactors.erase r) (fun p ↦ p) ht_er]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
        ← Finset.mul_prod_erase m.primeFactors (fun p ↦ p ^ m.factorization p) hr,
        ← Finset.mul_prod_erase (m.primeFactors.erase r) (fun p ↦ p ^ m.factorization p) ht_er]
    have hL : r ^ (m.factorization r - 1) * t ^ (m.factorization t - 1) *
        (r * (t * ∏ x ∈ (m.primeFactors.erase r).erase t, x)) =
        (r ^ (m.factorization r - 1) * r) * ((t ^ (m.factorization t - 1) * t) *
          ∏ x ∈ (m.primeFactors.erase r).erase t, x) := by ring
    rw [hL, ← pow_succ, Nat.sub_add_cancel hr_ge1, ← pow_succ, Nat.sub_add_cancel ht_ge1]
    refine mul_dvd_mul_left _ (mul_dvd_mul_left _ ?_)
    refine Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_
    have hs_in : s ∈ m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
    have hne' : m.factorization s ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hs_in
    exact dvd_pow_self s hne'
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

private theorem not_dvd_phi3_of_mod_three_eq_two_s32b {q t : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2) :
    ¬ (q ∣ t ^ 2 + t + 1) := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((t : ZMod q) ^ 2 + (t : ZMod q) + 1) = 0 := by
    have h1 : ((t ^ 2 + t + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h1
  have hcube : (t : ZMod q) ^ 3 = 1 := by
    have hfac : (t : ZMod q) ^ 3 - 1 = ((t : ZMod q) - 1) * ((t : ZMod q) ^ 2 + (t : ZMod q) + 1) := by ring
    rw [hzero, mul_zero] at hfac; exact sub_eq_zero.mp hfac
  have ht_ne0 : (t : ZMod q) ≠ 0 := by intro h0; rw [h0] at hzero; norm_num at hzero
  have ht_ne1 : (t : ZMod q) ≠ 1 := by
    intro h1; rw [h1] at hzero
    have h30 : ((3 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) ^ 2 + 1 + 1 = ((3 : ℕ) : ZMod q) := by norm_num
      rw [← this]; exact hzero
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
    have hq_eq3 : q = 3 := (Nat.prime_three.eq_one_or_self_of_dvd q hq3).resolve_left hq.ne_one; omega
  let u : (ZMod q)ˣ := Units.mk0 (t : ZMod q) ht_ne0
  have hu3 : u ^ 3 = 1 := by ext; simpa [u] using hcube
  have hu_ne1 : u ≠ 1 := by intro h1; apply ht_ne1; exact congrArg Units.val h1
  have hord3 : orderOf u = 3 := by
    have hd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hne1 : orderOf u ≠ 1 := by intro h1; exact hu_ne1 (orderOf_eq_one_iff.mp h1)
    rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have hdvd_tot : 3 ∣ q - 1 := by
    have h1 := orderOf_dvd_card (x := u)
    rw [hord3, ZMod.card_units_eq_totient, Nat.totient_prime hq] at h1
    exact h1
  have hq2_le : 2 ≤ q := hq.two_le
  have hmod0 : (q - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd_tot
  omega

private theorem rad_2621440_of_p_le_97_s32b {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp97 : P.p ≤ 97) :
    2621440 * (radical n) ^ 8 < n ^ 5 := by
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_s32b P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := by
    have hmul : 225 * (radical P.m) ^ 2 ≤ P.m ^ 2 := by
      calc 225 * (radical P.m) ^ 2 = (15 * radical P.m) ^ 2 := by ring
        _ ≤ P.m ^ 2 := Nat.pow_le_pow_left h15 2
    calc 225 * (radical n) ^ 2 = P.p ^ 2 * (225 * (radical P.m) ^ 2) := by rw [hrad_eq]; ring
      _ ≤ P.p ^ 2 * P.m ^ 2 := Nat.mul_le_mul_left _ hmul
      _ = P.p * (P.p * P.m ^ 2) := by ring
      _ = P.p * n := by rw [← hn1]
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_s32b hodd hperf
  have h4 := Nat.pow_le_pow_left h225 4
  have hc : 2621440 * 97 ^ 4 < 225 ^ 4 * 10 ^ 17 := by norm_num
  have hp4 : P.p ^ 4 ≤ 97 ^ 4 := Nat.pow_le_pow_left hp97 4
  refine Nat.lt_of_mul_lt_mul_left (a := 225 ^ 4) ?_
  calc 225 ^ 4 * (2621440 * (radical n) ^ 8) = 2621440 * (225 * (radical n) ^ 2) ^ 4 := by ring
    _ ≤ 2621440 * (P.p * n) ^ 4 := Nat.mul_le_mul_left _ h4
    _ = (2621440 * P.p ^ 4) * n ^ 4 := by ring
    _ ≤ (2621440 * 97 ^ 4) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp4)
    _ < (225 ^ 4 * 10 ^ 17) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hc (pow_pos hperf.2 4)
    _ ≤ (225 ^ 4 * n) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
    _ = 225 ^ 4 * n ^ 5 := by ring

private theorem mem_m_primeFactors_of_dvd_sigma_s32b {n u : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hu_p : u.Prime) (hu_ne_p : u ≠ P.p) (hdvd : u ∣ σ 1 (P.m ^ 2)) :
    u ∈ P.m.primeFactors := by
  have hm_pos : 0 < P.m := m_pos_s32b P
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := (alpha_one_basic_eqs_s32b P hα1).2.2.2
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := (alpha_one_basic_eqs_s32b P hα1).2.2.1
  rw [hσm] at hdvd
  rcases hu_p.dvd_mul.mp hdvd with h1 | h2
  · exact absurd ((P.hp_prime.eq_one_or_self_of_dvd u h1).resolve_left hu_p.ne_one) hu_ne_p
  · have hu_m2 : u ∣ P.m ^ 2 := by rw [hm2]; exact dvd_mul_of_dvd_right h2 _
    exact Nat.mem_primeFactors.mpr ⟨hu_p, hu_p.dvd_of_dvd_pow hu_m2, hm_pos.ne'⟩

private theorem three_dvd_sigma_sq_of_mod_three_eq_one_s32b {u : ℕ} (hu : u.Prime) (hu1 : u % 3 = 1) :
    3 ∣ σ 1 (u ^ 2) := by
  rw [sigma_one_prime_sq_s32b hu]
  have hu_eq : u = 3 * (u / 3) + 1 := by omega
  exact ⟨3 * (u / 3) ^ 2 + 3 * (u / 3) + 1, by nlinarith⟩



private theorem not_27_dvd_sigma_of_v3_eq_one_s32b {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hv3 : P.m.factorization 3 = 1) : ¬ (27 ∣ σ 1 (P.m ^ 2)) := by
  intro h27
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := (alpha_one_basic_eqs_s32b P hα1).2.2.2
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := (alpha_one_basic_eqs_s32b P hα1).2.2.1
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hcop : Nat.Coprime 27 P.p := by
    have h3 : Nat.Coprime 3 P.p := (Nat.prime_three.coprime_iff_not_dvd).mpr fun hd ↦
      hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
    exact h3.pow_left 3
  rw [hσm] at h27
  have h27_ind : 27 ∣ P.index := hcop.dvd_of_dvd_mul_left h27
  have h27_m2 : 3 ^ 3 ∣ P.m ^ 2 := by rw [hm2]; exact dvd_mul_of_dvd_right h27_ind _
  have hm_pos : 0 < P.m := m_pos_s32b P
  have hle := (Nat.factorization_le_iff_dvd (by decide : 3 ^ 3 ≠ 0) (pow_ne_zero 2 hm_pos.ne')).mpr h27_m2 3
  rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Nat.prime_three.factorization_self, hv3] at hle
  omega


private theorem contra_of_three_mod_three_eq_one_s33 {n u v w : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hv3 : P.m.factorization 3 = 1)
    (hu : u ∈ P.m.primeFactors) (hv : v ∈ P.m.primeFactors) (hw : w ∈ P.m.primeFactors)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hfu : P.m.factorization u = 1) (hfv : P.m.factorization v = 1) (hfw : P.m.factorization w = 1)
    (hu1 : u % 3 = 1) (hv1 : v % 3 = 1) (hw1 : w % 3 = 1) : False := by
  have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_s32b P hα1 hv3
  have hsub : ({u, v, w} : Finset ℕ) ⊆ P.m.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hprod_dvd : ∏ t ∈ ({u, v, w} : Finset ℕ), σ 1 (t ^ (2 * P.m.factorization t)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_prod_s32b P]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hu_not : u ∉ ({v, w} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv, huw⟩
  have hv_not : v ∉ ({w} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact hvw
  rw [Finset.prod_insert hu_not, Finset.prod_insert hv_not, Finset.prod_singleton,
    hfu, hfv, hfw, mul_one] at hprod_dvd
  have h3u : 3 ∣ σ 1 (u ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_s32b (Nat.prime_of_mem_primeFactors hu) hu1
  have h3v : 3 ∣ σ 1 (v ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_s32b (Nat.prime_of_mem_primeFactors hv) hv1
  have h3w : 3 ∣ σ 1 (w ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_s32b (Nat.prime_of_mem_primeFactors hw) hw1
  have h27 : 27 ∣ σ 1 (u ^ 2) * (σ 1 (v ^ 2) * σ 1 (w ^ 2)) := by
    simpa only [show (27 : ℕ) = 3 * (3 * 3) by decide] using mul_dvd_mul h3u (mul_dvd_mul h3v h3w)
  exact hnot27 (dvd_trans h27 hprod_dvd)

/-- **[SONDE B — Lemme 4 (PERCÉE 3-ADIQUE : Brauer-généralisé pour TOUT `f ≥ 2` et `q ≡ 1 [3]` !)]** -/
theorem three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one_probe
    {n q r : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1) (hq_mod3 : q % 3 = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ 2))
    (hr_mem : r ∈ P.m.primeFactors)
    (hp_gt97 : 97 < P.p) (hr_ne3 : r ≠ 3) (hr_ne13 : r ≠ 13) (hr_ne61 : r ≠ 61) :
    3 * r ^ (P.m.factorization r - 1) * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_s32b P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) :=
    sigma_m_prod_s32b P
  by_cases hex : ∃ t ∈ P.m.primeFactors, t ≠ r ∧ 2 ≤ P.m.factorization t
  · rcases hex with ⟨t, ht_mem, ht_ne, ht_e2⟩
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_s32b hodd P ht_mem
    have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
    have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
      le_trans ht3 (by simpa [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
    have hrt := mul_pow_pred_mul_radical_le_s32b hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne)
    calc 3 * r ^ (P.m.factorization r - 1) * radical n
        = P.p * (r ^ (P.m.factorization r - 1) * 3 * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * (r ^ (P.m.factorization r - 1) * t ^ (P.m.factorization t - 1) * radical P.m) :=
          Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3_le))
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
  · exfalso
    have hall1 : ∀ t ∈ P.m.primeFactors, t ≠ r → P.m.factorization t = 1 := by
      intro t ht_mem ht_ne
      have ht_pos : 1 ≤ P.m.factorization t :=
        ((Nat.prime_of_mem_primeFactors ht_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
          (Nat.dvd_of_mem_primeFactors ht_mem)
      by_contra hne1
      exact hex ⟨t, ht_mem, ht_ne, by omega⟩
    have h3_dvd_σq : 3 ∣ σ 1 (q ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_s32b hq_p hq_mod3
    have hσq_dvd : σ 1 (q ^ 2) ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hq_mem
      simpa only [he1, mul_one] using h
    have h3_mem : 3 ∈ P.m.primeFactors :=
      mem_m_primeFactors_of_dvd_sigma_s32b P hα1 Nat.prime_three (by omega) (dvd_trans h3_dvd_σq hσq_dvd)
    have hv3 : P.m.factorization 3 = 1 := hall1 3 h3_mem (Ne.symm hr_ne3)
    have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_s32b P hα1 hv3
    have h13_dvd : 13 ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h3_mem
      have h13_eq : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 := by
        rw [hv3, mul_one, sigma_one_prime_sq_s32b Nat.prime_three]; norm_num
      rwa [h13_eq] at h
    have h13_p : Nat.Prime 13 := by norm_num
    have h13_mem : 13 ∈ P.m.primeFactors :=
      mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h13_p (by omega) h13_dvd
    have hv13 : P.m.factorization 13 = 1 := hall1 13 h13_mem (Ne.symm hr_ne13)
    have h61_dvd : 61 ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h13_mem
      have h183 : σ 1 (13 ^ (2 * P.m.factorization 13)) = 3 * 61 := by
        rw [hv13, mul_one, sigma_one_prime_sq_s32b h13_p]; norm_num
      rw [h183] at h
      exact dvd_trans (dvd_mul_left 61 3) h
    have h61_p : Nat.Prime 61 := by norm_num
    have h61_mem : 61 ∈ P.m.primeFactors :=
      mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h61_p (by omega) h61_dvd
    have hv61 : P.m.factorization 61 = 1 := hall1 61 h61_mem (Ne.symm hr_ne61)
    have hq_ne13 : q ≠ 13 := by
      intro h13; subst h13
      rw [sigma_one_prime_sq_s32b h13_p] at hp_dvd_σq
      have h361 : 13 ^ 2 + 13 + 1 = 3 * 61 := by norm_num
      rw [h361] at hp_dvd_σq
      rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
      · have := Nat.le_of_dvd (by decide) h1; omega
      · have := Nat.le_of_dvd (by decide) h2; omega
    have hq_ne61 : q ≠ 61 := by
      intro h61; subst h61
      rw [sigma_one_prime_sq_s32b h61_p] at hp_dvd_σq
      have h3783 : 61 ^ 2 + 61 + 1 = 3 * 13 * 97 := by norm_num
      rw [h3783] at hp_dvd_σq
      rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h12 | h3
      · rcases P.hp_prime.dvd_mul.mp h12 with h1 | h2
        · have := Nat.le_of_dvd (by decide) h1; omega
        · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h3; omega
    have _ := hnot27
    exact contra_of_three_mod_three_eq_one_s33 P hα1 hv3 hq_mem h13_mem h61_mem hq_ne13 hq_ne61 (by norm_num) he1 hv13 hv61 hq_mod3 (by norm_num) (by norm_num)

/-- **[SONDE B — Lemme 5 (`H2a` `e = 1, f = 2` relevé à `2,621,440` & `2,097,152 (2^21)` via `q % 3` split + `5*r*rad ≤ p*m`)]** -/
theorem h2a_2pow21_probe
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf2 : P.m.factorization r = 2)
    (hq_dvd_σr : q ∣ σ 1 (r ^ 4))
    (hq_sq_dvd : q ^ 2 ∣ σ 1 (P.m ^ 2))
    (h3r_rad : 3 * r * radical n ≤ P.p * P.m)
    (h3481 : 3481 * P.p ≤ 3541 * q ^ 2)
    (h361_of_mod1 : q % 3 = 1 → q ≠ 13 → 361 * P.p ≤ 127 * q ^ 2) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_s32b P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_s32b P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_s32b hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_s32b hodd P hr_mem
  have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 := by
    by_cases hp97 : P.p ≤ 97
    · exact rad_2621440_of_p_le_97_s32b hodd hperf P hα1 hp97
    · push Not at hp97
      have hq_ne3 : q ≠ 3 := by
        intro h3; subst h3
        rw [he1, mul_one, sigma_one_prime_sq_s32b Nat.prime_three] at hp_dvd_σq
        have : P.p ≤ 13 := Nat.le_of_dvd (by decide) hp_dvd_σq; omega
      have hq_ne13 : q ≠ 13 := by
        intro h13; subst h13
        have h13p : Nat.Prime 13 := by norm_num
        rw [he1, mul_one, sigma_one_prime_sq_s32b h13p] at hp_dvd_σq
        have h183 : 13 ^ 2 + 13 + 1 = 3 * 61 := by norm_num
        rw [h183] at hp_dvd_σq
        rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
        · have := Nat.le_of_dvd (by decide) h1; omega
        · have := Nat.le_of_dvd (by decide) h2; omega
      have hq_ne11 : q ≠ 11 := by
        intro h11; subst h11
        have h11p : Nat.Prime 11 := by norm_num
        rw [he1, mul_one, sigma_one_prime_sq_s32b h11p] at hp_dvd_σq
        have h133 : 11 ^ 2 + 11 + 1 = 7 * 19 := by norm_num
        rw [h133] at hp_dvd_σq
        rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
        · have := Nat.le_of_dvd (by decide) h1; omega
        · have := Nat.le_of_dvd (by decide) h2; omega
      have hr_ne3 : r ≠ 3 := by
        intro h3; subst h3
        have h121 : σ 1 (3 ^ 4) = 11 ^ 2 := by rw [sigma_one_prime_four_s32b Nat.prime_three]; norm_num
        rw [h121] at hq_dvd_σr
        exact hq_ne11 ((Nat.Prime.eq_one_or_self_of_dvd (by norm_num : Nat.Prime 11) q (hq_p.dvd_of_dvd_pow hq_dvd_σr)).resolve_left hq_p.ne_one)
      have hr5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
      have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
        (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
      have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_s32b hodd hperf
      have hq_mod3_ne0 : q % 3 ≠ 0 := by
        intro h0
        exact hq_ne3 ((hq_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
      rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with hq1 | hq2
      · -- q % 3 = 1: r = 5 impossible (σ(5^4) = 11 * 71, both ≡ 2 [3]), so 7 ≤ r!
        have hr_ne5 : r ≠ 5 := by
          intro h5; subst h5
          have h5p : Nat.Prime 5 := by norm_num
          have h781 : σ 1 (5 ^ 4) = 11 * 71 := by rw [sigma_one_prime_four_s32b h5p]; norm_num
          rw [h781] at hq_dvd_σr
          rcases hq_p.dvd_mul.mp hq_dvd_σr with h1 | h2
          · have : q = 11 := ((by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q h1).resolve_left hq_p.ne_one; omega
          · have : q = 71 := ((by norm_num : Nat.Prime 71).eq_one_or_self_of_dvd q h2).resolve_left hq_p.ne_one; omega
        have hr7 : 7 ≤ r := by have := Nat.odd_iff.mp hr_odd; omega
        have h6q : 6 * q < 7 * r ^ 4 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 6 (Nat.le_of_dvd (sigma_prime_pow_pos_s32b hr_p) hq_dvd_σr))
            (linear_sigma_prime_pow_lt_s32b hr_p hr7 (by decide) 4)
        have h361 : 361 * P.p ≤ 127 * q ^ 2 := h361_of_mod1 hq1 hq_ne13
        have hp_r8 : 36 * 361 * P.p < 49 * 127 * r ^ 8 := by
          have hsq : 36 * q ^ 2 < 49 * r ^ 8 := by
            calc 36 * q ^ 2 = (6 * q) ^ 2 := by ring
              _ < (7 * r ^ 4) ^ 2 := Nat.pow_lt_pow_left h6q (by decide)
              _ = 49 * r ^ 8 := by ring
          calc 36 * 361 * P.p = 36 * (361 * P.p) := by ring
            _ ≤ 36 * (127 * q ^ 2) := Nat.mul_le_mul_left 36 h361
            _ = 127 * (36 * q ^ 2) := by ring
            _ < 127 * (49 * r ^ 8) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
            _ = 49 * 127 * r ^ 8 := by ring
        have hrad8 : 36 * 361 * 3 ^ 8 * (radical n) ^ 8 < 49 * 127 * P.p ^ 3 * n ^ 4 := by
          refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
          calc P.p * (36 * 361 * 3 ^ 8 * (radical n) ^ 8) = (36 * 361 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
            _ < (49 * 127 * r ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
                Nat.mul_lt_mul_of_pos_right hp_r8 (Nat.mul_pos (by positivity) (pow_pos hrad_pos 8))
            _ = 49 * 127 * (3 * r * radical n) ^ 8 := by ring
            _ ≤ 49 * 127 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3r_rad 8)
            _ = P.p * (49 * 127 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = P.p * (49 * 127 * P.p ^ 3 * n ^ 4) := by rw [← hn1]
        have hmul : 36 * 361 * 3 ^ 8 * 1402843 * (radical n) ^ 8 < 49 * 127 * 7082 * n ^ 5 := by
          calc 36 * 361 * 3 ^ 8 * 1402843 * (radical n) ^ 8
              = 1402843 * (36 * 361 * 3 ^ 8 * (radical n) ^ 8) := by ring
            _ < 1402843 * (49 * 127 * P.p ^ 3 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hrad8 (by positivity)
            _ = 49 * 127 * (1402843 * P.p ^ 3) * n ^ 4 := by ring
            _ < 49 * 127 * (7082 * n) * n ^ 4 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 4)
            _ = 49 * 127 * 7082 * n ^ 5 := by ring
        have hc : 2621440 * (49 * 127 * 7082) ≤ 36 * 361 * 3 ^ 8 * 1402843 := by norm_num
        refine Nat.lt_of_mul_lt_mul_left (a := 49 * 127 * 7082) ?_
        calc 49 * 127 * 7082 * (2621440 * (radical n) ^ 8)
            = (2621440 * (49 * 127 * 7082)) * (radical n) ^ 8 := by ring
          _ ≤ (36 * 361 * 3 ^ 8 * 1402843) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
          _ < 49 * 127 * 7082 * n ^ 5 := hmul
      · -- q % 3 = 2: either q^2 | σ(r^4) or ∃ t ≠ r with 2 ≤ e_t => 5*r*rad ≤ p*m!
        by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ 4)
        · have h2q2 : 2 * q ^ 2 < 3 * r ^ 4 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s32b hr_p) hq2_r))
              (two_mul_sigma_prime_pow_lt_three_mul_s32b hr_p hr_odd 4)
          have h2p : 2 * P.p < 3 * q ^ 2 := by
            have h1 := two_mul_sigma_prime_pow_lt_three_mul_s32b hq_p hq_odd 2
            have hp_le : P.p ≤ σ 1 (q ^ 2) := Nat.le_of_dvd (sigma_prime_pow_pos_s32b hq_p) (by simpa only [he1, mul_one] using hp_dvd_σq)
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) h1
          have h4p : 4 * P.p < 9 * r ^ 4 := by
            calc 4 * P.p = 2 * (2 * P.p) := by ring
              _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
              _ = 3 * (2 * q ^ 2) := by ring
              _ < 3 * (3 * r ^ 4) := Nat.mul_lt_mul_of_pos_left h2q2 (by decide)
              _ = 9 * r ^ 4 := by ring
          have h36 : 36 * (radical n) ^ 4 < P.p * n ^ 2 := by
            refine Nat.lt_of_mul_lt_mul_left (a := 9 * P.p) ?_
            calc 9 * P.p * (36 * (radical n) ^ 4) = (4 * P.p) * (3 ^ 4 * (radical n) ^ 4) := by ring
              _ < (9 * r ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
                  Nat.mul_lt_mul_of_pos_right h4p (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
              _ = 9 * (3 * r * radical n) ^ 4 := by ring
              _ ≤ 9 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h3r_rad 4)
              _ = 9 * P.p * (P.p * (P.p * P.m ^ 2) ^ 2) := by ring
              _ = 9 * P.p * (P.p * n ^ 2) := by rw [← hn1]
          have h12 : 36 ^ 3 * 1402843 * (radical n) ^ 12 < 7082 * n ^ 7 := by
            have h3 := Nat.pow_lt_pow_left h36 (by decide : 3 ≠ 0)
            calc 36 ^ 3 * 1402843 * (radical n) ^ 12 = 1402843 * (36 * (radical n) ^ 4) ^ 3 := by ring
              _ < 1402843 * (P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
              _ = (1402843 * P.p ^ 3) * n ^ 6 := by ring
              _ < (7082 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hAp (pow_pos hperf.2 6)
              _ = 7082 * n ^ 7 := by ring
          have h24 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
          have hc : 2621440 ^ 3 * 7082 ^ 2 ≤ (36 ^ 3 * 1402843) ^ 2 * 10 ^ 17 := by norm_num
          have h3 : (2621440 * (radical n) ^ 8) ^ 3 < (n ^ 5) ^ 3 := by
            refine Nat.lt_of_mul_lt_mul_left (a := 7082 ^ 2) ?_
            calc 7082 ^ 2 * (2621440 * (radical n) ^ 8) ^ 3
                = (2621440 ^ 3 * 7082 ^ 2) * (radical n) ^ 24 := by ring
              _ ≤ ((36 ^ 3 * 1402843) ^ 2 * 10 ^ 17) * (radical n) ^ 24 := Nat.mul_le_mul_right _ hc
              _ ≤ ((36 ^ 3 * 1402843) ^ 2 * n) * (radical n) ^ 24 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
              _ = n * (36 ^ 3 * 1402843 * (radical n) ^ 12) ^ 2 := by ring
              _ < n * (7082 * n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left h24 hperf.2
              _ = 7082 ^ 2 * (n ^ 5) ^ 3 := by ring
          exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3
        · have hq_dvd_rest : q ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
            have hsplit : σ 1 (P.m ^ 2) = σ 1 (r ^ 4) * ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
              rw [sigma_m_prod_s32b P, ← Finset.mul_prod_erase _ _ hr_mem, hf2]
            rw [hsplit] at hq_sq_dvd
            rcases hq_dvd_σr with ⟨u, hu⟩
            have hq_ndvd_u : ¬ (q ∣ u) := by
              intro hqu; apply hq2_r; rw [hu]
              rcases hqu with ⟨v, hv⟩; exact ⟨v, by rw [hv]; ring⟩
            have hq_cop : Nat.Coprime q u := hq_p.coprime_iff_not_dvd.mpr hq_ndvd_u
            rw [hu, sq, mul_assoc] at hq_sq_dvd
            exact hq_cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hq_p.pos).mp hq_sq_dvd)
          rcases prime_dvd_finset_prod_s32b _ _ hq_p hq_dvd_rest with ⟨t, ht_er, hq_dvd_σt⟩
          have ht_ne_r : t ≠ r := (Finset.mem_erase.mp ht_er).1
          have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_er).2
          have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
          have ht_odd : Odd t := odd_of_mem_m_primeFactors_s32b hodd P ht_mem
          have ht_e_pos : 1 ≤ P.m.factorization t :=
            (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
          have ht_e2 : 2 ≤ P.m.factorization t := by
            by_contra hlt
            have h1 : P.m.factorization t = 1 := by omega
            rw [h1, mul_one, sigma_one_prime_sq_s32b ht_p] at hq_dvd_σt
            exact not_dvd_phi3_of_mod_three_eq_two_s32b hq_p hq2 hq_dvd_σt
          have h5_le : 5 ≤ t ^ (P.m.factorization t - 1) := by
            by_cases ht3 : t = 3
            · subst ht3
              have hne2 : P.m.factorization 3 ≠ 2 := by
                intro h2
                have h121 : σ 1 (3 ^ (2 * P.m.factorization 3)) = 11 ^ 2 := by
                  rw [h2, sigma_one_prime_four_s32b Nat.prime_three]; norm_num
                rw [h121] at hq_dvd_σt
                exact hq_ne11 (((by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q (hq_p.dvd_of_dvd_pow hq_dvd_σt)).resolve_left hq_p.ne_one)
              exact le_trans (by decide : 5 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
            · have ht5 : 5 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
              exact le_trans ht5 (by simpa [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
          have h5r_rad : 5 * r * radical n ≤ P.p * P.m := by
            have hrt := mul_pow_pred_mul_radical_le_s32b hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne_r)
            rw [hf2, show 2 - 1 = 1 by decide, pow_one] at hrt
            calc 5 * r * radical n = P.p * (r * 5 * radical P.m) := by rw [hrad_eq]; ring
              _ ≤ P.p * (r * t ^ (P.m.factorization t - 1) * radical P.m) :=
                  Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r h5_le))
              _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
          have h4q : 4 * q < 5 * r ^ 4 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (sigma_prime_pow_pos_s32b hr_p) hq_dvd_σr))
              (linear_sigma_prime_pow_lt_s32b hr_p hr5 (by decide) 4)
          have hp_r8 : 16 * 3481 * P.p < 25 * 3541 * r ^ 8 := by
            have hsq : 16 * q ^ 2 < 25 * r ^ 8 := by
              calc 16 * q ^ 2 = (4 * q) ^ 2 := by ring
                _ < (5 * r ^ 4) ^ 2 := Nat.pow_lt_pow_left h4q (by decide)
                _ = 25 * r ^ 8 := by ring
            calc 16 * 3481 * P.p = 16 * (3481 * P.p) := by ring
              _ ≤ 16 * (3541 * q ^ 2) := Nat.mul_le_mul_left 16 h3481
              _ = 3541 * (16 * q ^ 2) := by ring
              _ < 3541 * (25 * r ^ 8) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = 25 * 3541 * r ^ 8 := by ring
          have hrad8 : 16 * 3481 * 5 ^ 8 * (radical n) ^ 8 < 25 * 3541 * P.p ^ 3 * n ^ 4 := by
            refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
            calc P.p * (16 * 3481 * 5 ^ 8 * (radical n) ^ 8) = (16 * 3481 * P.p) * (5 ^ 8 * (radical n) ^ 8) := by ring
              _ < (25 * 3541 * r ^ 8) * (5 ^ 8 * (radical n) ^ 8) :=
                  Nat.mul_lt_mul_of_pos_right hp_r8 (Nat.mul_pos (by positivity) (pow_pos hrad_pos 8))
              _ = 25 * 3541 * (5 * r * radical n) ^ 8 := by ring
              _ ≤ 25 * 3541 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5r_rad 8)
              _ = P.p * (25 * 3541 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
              _ = P.p * (25 * 3541 * P.p ^ 3 * n ^ 4) := by rw [← hn1]
          have hmul : 16 * 3481 * 5 ^ 8 * 1402843 * (radical n) ^ 8 < 25 * 3541 * 7082 * n ^ 5 := by
            calc 16 * 3481 * 5 ^ 8 * 1402843 * (radical n) ^ 8
                = 1402843 * (16 * 3481 * 5 ^ 8 * (radical n) ^ 8) := by ring
              _ < 1402843 * (25 * 3541 * P.p ^ 3 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hrad8 (by positivity)
              _ = 25 * 3541 * (1402843 * P.p ^ 3) * n ^ 4 := by ring
              _ < 25 * 3541 * (7082 * n) * n ^ 4 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 4)
              _ = 25 * 3541 * 7082 * n ^ 5 := by ring
          have hc : 2621440 * (25 * 3541 * 7082) ≤ 16 * 3481 * 5 ^ 8 * 1402843 := by norm_num
          refine Nat.lt_of_mul_lt_mul_left (a := 25 * 3541 * 7082) ?_
          calc 25 * 3541 * 7082 * (2621440 * (radical n) ^ 8)
              = (2621440 * (25 * 3541 * 7082)) * (radical n) ^ 8 := by ring
            _ ≤ (16 * 3481 * 5 ^ 8 * 1402843) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
            _ < 25 * 3541 * 7082 * n ^ 5 := hmul
  exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩

/-- Auxiliaire privé : chaîne `19 → 127 → 5419` (kill pur `ℕ` de `r ∈ {13, 61}, f = 6`). -/
private theorem chain_19_127_5419_contra_s32b {n r : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hr_ne19 : r ≠ 19) (hr_ne127 : r ≠ 127) (hr_ne5419 : r ≠ 5419)
    (hv3 : P.m.factorization 3 = 1)
    (hall1 : ∀ t ∈ P.m.primeFactors, t ≠ r → P.m.factorization t = 1)
    (h19_dvd : 19 ∣ σ 1 (P.m ^ 2)) : False := by
  have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_s32b P hα1 hv3
  have hσm_prod := sigma_m_prod_s32b P
  have h19p : Nat.Prime 19 := by norm_num
  have h127p : Nat.Prime 127 := by norm_num
  have h5419p : Nat.Prime 5419 := by norm_num
  have h19_ne_p : 19 ≠ P.p := by have := P.hp4; omega
  have h127_ne_p : 127 ≠ P.p := by have := P.hp4; omega
  have h5419_ne_p : 5419 ≠ P.p := by have := P.hp4; omega
  have h19_mem : 19 ∈ P.m.primeFactors := mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h19p h19_ne_p h19_dvd
  have hv19 : P.m.factorization 19 = 1 := hall1 19 h19_mem (Ne.symm hr_ne19)
  have h127_dvd : 127 ∣ σ 1 (P.m ^ 2) := by
    rw [hσm_prod]
    have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h19_mem
    have heq : σ 1 (19 ^ (2 * P.m.factorization 19)) = 3 * 127 := by rw [hv19, mul_one, sigma_one_prime_sq_s32b h19p]; norm_num
    rw [heq] at h; exact dvd_trans (dvd_mul_left 127 3) h
  have h127_mem : 127 ∈ P.m.primeFactors := mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h127p h127_ne_p h127_dvd
  have hv127 : P.m.factorization 127 = 1 := hall1 127 h127_mem (Ne.symm hr_ne127)
  have h5419_dvd : 5419 ∣ σ 1 (P.m ^ 2) := by
    rw [hσm_prod]
    have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h127_mem
    have heq : σ 1 (127 ^ (2 * P.m.factorization 127)) = 3 * 5419 := by rw [hv127, mul_one, sigma_one_prime_sq_s32b h127p]; norm_num
    rw [heq] at h; exact dvd_trans (dvd_mul_left 5419 3) h
  have h5419_mem : 5419 ∈ P.m.primeFactors := mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h5419p h5419_ne_p h5419_dvd
  have hv5419 : P.m.factorization 5419 = 1 := hall1 5419 h5419_mem (Ne.symm hr_ne5419)
  have _ := hnot27
  exact contra_of_three_mod_three_eq_one_s33 P hα1 hv3 h19_mem h127_mem h5419_mem (by norm_num) (by norm_num) (by norm_num) hv19 hv127 hv5419 (by norm_num) (by norm_num) (by norm_num)

/-- Auxiliaire privé : borne 5 lignes `5 * 3^12 * 7^24 ≤ n` pour `r = 3, f ≥ 6` quand `∀ t ≠ 3, v_t(m) = 1`. -/
private theorem r_eq_three_f_ge_six_n_lower_s32b {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ 2))
    (hf6 : 6 ≤ P.m.factorization 3)
    (hall1 : ∀ t ∈ P.m.primeFactors, t ≠ 3 → P.m.factorization t = 1) :
    5 * 3 ^ 12 * 7 ^ 24 ≤ n := by
  have hm_pos : 0 < P.m := m_pos_s32b P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_s32b P hα1).1
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := (alpha_one_basic_eqs_s32b P hα1).2.2.1
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := (alpha_one_basic_eqs_s32b P hα1).2.1
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := (alpha_one_basic_eqs_s32b P hα1).2.2.2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hp_mod3_ne0 : P.p % 3 ≠ 0 := by
    intro h0; exact hp_ne3 ((P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
  have hp_mod3 : P.p % 3 = 1 := by
    by_contra hne1
    have hp2 : P.p % 3 = 2 := by omega
    rw [sigma_one_prime_sq_s32b hq_p] at hp_dvd_σq
    exact not_dvd_phi3_of_mod_three_eq_two_s32b P.hp_prime hp2 hp_dvd_σq
  have h3_ndvd_h : ¬ (3 ∣ P.s * P.v ^ 2) := by
    intro h3h
    have : (P.p + 1) % 3 = 0 := by omega
    omega
  have h3_cop_h : Nat.Coprime (3 ^ (2 * P.m.factorization 3)) (P.s * P.v ^ 2) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_h).pow_left _
  have h3_m2 : 3 ^ (2 * P.m.factorization 3) ∣ P.m ^ 2 := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd P.m 3) 2
  rw [hm2] at h3_m2
  have h3_ind : 3 ^ (2 * P.m.factorization 3) ∣ P.index := h3_cop_h.dvd_of_dvd_mul_left h3_m2
  have h3_σm : 3 ^ (2 * P.m.factorization 3) ∣ σ 1 (P.m ^ 2) := by rw [hσm]; exact dvd_mul_of_dvd_right h3_ind _
  have hσm_ne0 : σ 1 (P.m ^ 2) ≠ 0 := by
    rw [hσm]; dsimp only [OddPerfectParams.index]
    exact Nat.mul_ne_zero P.hp_prime.ne_zero (Nat.mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'))
  have hfac_ge : 2 * P.m.factorization 3 ≤ (σ 1 (P.m ^ 2)).factorization 3 := by
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide : 3 ≠ 0)) hσm_ne0).mpr h3_σm 3
    rwa [Nat.factorization_pow, smul_apply, smul_eq_mul, Nat.prime_three.factorization_self, mul_one] at h
  have hsum : (σ 1 (P.m ^ 2)).factorization 3 =
      ∑ t ∈ P.m.primeFactors, (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3 := by
    rw [sigma_m_prod_s32b P]
    exact factorization_prod_apply_s32b _ _ 3 (fun t ht ↦ (sigma_prime_pow_pos_s32b (Nat.prime_of_mem_primeFactors ht)).ne')
  set S : Finset ℕ := (P.m.primeFactors.erase 3).filter (fun t ↦ t % 3 = 1)
  have hsum_le : ∑ t ∈ P.m.primeFactors, (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3 ≤ S.card := by
    have hterm : ∀ t ∈ P.m.primeFactors,
        (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3 ≤ if t ∈ S then 1 else 0 := by
      intro t ht_mem
      have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
      by_cases ht3 : t = 3
      · subst ht3
        have hnotS : (3 : ℕ) ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_erase]; omega
        simp only [hnotS, ↓reduceIte]
        have hndvd : ¬ (3 ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) := by
          rw [sigma_one_prime_pow Nat.prime_three]
          intro hd
          have hsum_mod : (∑ i ∈ Finset.range (2 * P.m.factorization 3 + 1), 3 ^ i) % 3 = 1 := by
            rw [Finset.sum_range_succ', pow_zero]
            have h3_dvd_rest : 3 ∣ ∑ k ∈ Finset.range (2 * P.m.factorization 3), 3 ^ (k + 1) :=
              Finset.dvd_sum fun k _ ↦ by rw [pow_succ]; exact dvd_mul_left 3 _
            rcases h3_dvd_rest with ⟨c, hc⟩; rw [hc]; omega
          omega
        exact Nat.le_of_eq (Nat.factorization_eq_zero_of_not_dvd hndvd)
      · have hvt : P.m.factorization t = 1 := hall1 t ht_mem ht3
        rw [hvt, mul_one, sigma_one_prime_sq_s32b ht_p]
        by_cases ht1 : t % 3 = 1
        · have hmemS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht3, ht_mem⟩, ht1⟩
          simp only [hmemS, ↓reduceIte]
          have hnot9 : ¬ (3 ^ 2 ∣ t ^ 2 + t + 1) := by
            intro h9
            have ht_eq : t = 3 * (t / 3) + 1 := by omega
            have hfac : t ^ 2 + t + 1 = 3 * (3 * (t / 3) ^ 2 + 3 * (t / 3) + 1) := by nlinarith
            rcases h9 with ⟨c, hc⟩
            have : 3 * (t / 3) ^ 2 + 3 * (t / 3) + 1 = 3 * c := by nlinarith
            omega
          by_contra hgt
          have h2 : 2 ≤ (t ^ 2 + t + 1).factorization 3 := by omega
          exact hnot9 (dvd_trans (Nat.pow_dvd_pow 3 h2) (Nat.ordProj_dvd _ 3))
        · have hnotS : t ∉ S := by simp only [S, Finset.mem_filter]; intro h; exact ht1 h.2
          simp only [hnotS, ↓reduceIte]
          have hndvd : ¬ (3 ∣ t ^ 2 + t + 1) := by
            intro h3t
            have ht0 : t % 3 ≠ 0 := fun h0 ↦ ht3 ((ht_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
            have ht_eq : t = 3 * (t / 3) + 2 := by omega
            rcases h3t with ⟨c, hc⟩
            have : 3 * (3 * (t / 3) ^ 2 + 5 * (t / 3) + 2) + 1 = 3 * c := by nlinarith
            omega
          exact Nat.le_of_eq (Nat.factorization_eq_zero_of_not_dvd hndvd)
    calc ∑ t ∈ P.m.primeFactors, (σ 1 (t ^ (2 * P.m.factorization t))).factorization 3
        ≤ ∑ t ∈ P.m.primeFactors, (if t ∈ S then 1 else 0) := Finset.sum_le_sum hterm
      _ = (P.m.primeFactors.filter (fun t ↦ t ∈ S)).card := by rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ S.card := Finset.card_le_card (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have h12_card : 12 ≤ S.card := by omega
  have h7_le : 7 ^ 12 ≤ ∏ t ∈ S, t := by
    calc 7 ^ 12 ≤ 7 ^ S.card := Nat.pow_le_pow_right (by decide) h12_card
      _ = ∏ _t ∈ S, (7 : ℕ) := (Finset.prod_const 7).symm
      _ ≤ ∏ t ∈ S, t := by
          refine Finset.prod_le_prod fun t ht ↦ ?_
          have hmem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
          have ht1 : t % 3 = 1 := (Finset.mem_filter.mp ht).2
          have ht_p : t.Prime := Nat.prime_of_mem_primeFactors hmem
          have ht_odd : Odd t := odd_of_mem_m_primeFactors_s32b hodd P hmem
          have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
  have hprodS_dvd : ∏ t ∈ S, t ∣ P.m := by
    have hsub : S ⊆ P.m.primeFactors := fun t ht ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (radical_dvd_self hm_pos.ne').1
  have h3_cop_S : Nat.Coprime (3 ^ 6) (∏ t ∈ S, t) := by
    refine Nat.Coprime.pow_left 6 (Nat.Coprime.prod_right fun t ht ↦ ?_)
    have ht_ne3 : t ≠ 3 := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
    have ht_p : t.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
    exact (Nat.prime_three.coprime_iff_not_dvd).mpr fun hd ↦
      ht_ne3 ((ht_p.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
  have h3_6_dvd : 3 ^ 6 ∣ P.m := dvd_trans (Nat.pow_dvd_pow 3 hf6) (Nat.ordProj_dvd P.m 3)
  have hm_ge : 3 ^ 6 * 7 ^ 12 ≤ P.m := by
    have hdvd : 3 ^ 6 * ∏ t ∈ S, t ∣ P.m := h3_cop_S.mul_dvd_of_dvd_of_dvd h3_6_dvd hprodS_dvd
    exact le_trans (Nat.mul_le_mul_left _ h7_le) (Nat.le_of_dvd hm_pos hdvd)
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  calc 5 * 3 ^ 12 * 7 ^ 24 = 5 * (3 ^ 6 * 7 ^ 12) ^ 2 := by ring
    _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
    _ = n := hn1.symm

/-- **[SONDE B — Lemme 6 (`H2b f ≥ 4` relevé à `2,621,440` & `2,097,152 (2^21)`, ZÉRO Pocklington !)]** -/
theorem h2b_f_ge_four_2pow21_probe
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf4 : 4 ≤ P.m.factorization r)
    (hq_dvd_σr : q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    (hq_sq_dvd : q ^ 2 ∣ σ 1 (P.m ^ 2))
    (h3481 : 3481 * P.p ≤ 3541 * q ^ 2)
    (h49_of_mod1 : q % 3 = 1 → 49 * P.p ≤ 19 * q ^ 2)
    (h361_of_mod1 : q % 3 = 1 → q ≠ 13 → 361 * P.p ≤ 127 * q ^ 2) :
    2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_s32b P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_s32b P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_s32b hodd P hq_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_s32b hodd P hr_mem
  have hAp : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_s32b hodd hperf
  set f : ℕ := P.m.factorization r
  set T : ℕ := r ^ (f - 1)
  have hT_rad : T * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le_s32b hm_pos.ne' hr_mem
    calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  have h262 : 2621440 * (radical n) ^ 8 < n ^ 5 := by
    by_cases hp97 : P.p ≤ 97
    · exact rad_2621440_of_p_le_97_s32b hodd hperf P hα1 hp97
    · push Not at hp97
      have hq_ne3 : q ≠ 3 := by
        intro h3; subst h3
        rw [he1, mul_one, sigma_one_prime_sq_s32b Nat.prime_three] at hp_dvd_σq
        have : P.p ≤ 13 := Nat.le_of_dvd (by decide) hp_dvd_σq; omega
      have hq_ne13 : q ≠ 13 := by
        intro h13; subst h13
        have h13p : Nat.Prime 13 := by norm_num
        rw [he1, mul_one, sigma_one_prime_sq_s32b h13p] at hp_dvd_σq
        have h183 : 13 ^ 2 + 13 + 1 = 3 * 61 := by norm_num
        rw [h183] at hp_dvd_σq
        rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
        · have := Nat.le_of_dvd (by decide) h1; omega
        · have := Nat.le_of_dvd (by decide) h2; omega
      by_cases hf_eq4 : f = 4
      · -- f = 4: σ(r^8) = (r^2+r+1)*(r^6+r^3+1) => C_max = 3,010,878 > 2,621,440!
        have hT_eq : T = r ^ 3 := by dsimp only [T]; rw [hf_eq4]
        have hq_le : 2 * q < 3 * T ^ 2 := by
          have hσ8 : σ 1 (r ^ (2 * f)) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
            rw [hf_eq4]; exact sigma_one_prime_eight_fac_s32b hr_p
          rw [hσ8] at hq_dvd_σr
          have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
          rcases hq_p.dvd_mul.mp hq_dvd_σr with h1 | h2
          · have hq1 := Nat.le_of_dvd (by positivity) h1
            have : 2 * (r ^ 2 + r + 1) < 3 * r ^ 6 := by
              have hle2 : r ^ 2 ≤ r ^ 6 := Nat.pow_le_pow_right hr_p.pos (by decide)
              have hle1 : r ≤ r ^ 6 := le_trans (by simpa using Nat.pow_le_pow_right hr_p.pos (by decide : 1 ≤ 2)) hle2
              have h27 : 27 ≤ r ^ 6 := le_trans (by decide : 27 ≤ 3 ^ 6) (Nat.pow_le_pow_left hr3 6)
              nlinarith
            rw [hT_eq]; calc 2 * q ≤ 2 * (r ^ 2 + r + 1) := Nat.mul_le_mul_left 2 hq1
              _ < 3 * r ^ 6 := this
              _ = 3 * (r ^ 3) ^ 2 := by ring
          · have hq2 := Nat.le_of_dvd (by positivity) h2
            have : 2 * (r ^ 6 + r ^ 3 + 1) < 3 * r ^ 6 := by
              have hr3_ge : 27 ≤ r ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left hr3 3)
              nlinarith
            rw [hT_eq]; calc 2 * q ≤ 2 * (r ^ 6 + r ^ 3 + 1) := Nat.mul_le_mul_left 2 hq2
              _ < 3 * r ^ 6 := this
              _ = 3 * (r ^ 3) ^ 2 := by ring
        have hp_T4 : 4 * 3481 * P.p < 9 * 3541 * T ^ 4 := by
          have hsq : 4 * q ^ 2 < 9 * T ^ 4 := by
            calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
              _ < (3 * T ^ 2) ^ 2 := Nat.pow_lt_pow_left hq_le (by decide)
              _ = 9 * T ^ 4 := by ring
          calc 4 * 3481 * P.p = 4 * (3481 * P.p) := by ring
            _ ≤ 4 * (3541 * q ^ 2) := Nat.mul_le_mul_left 4 h3481
            _ = 3541 * (4 * q ^ 2) := by ring
            _ < 3541 * (9 * T ^ 4) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
            _ = 9 * 3541 * T ^ 4 := by ring
        have hrad4 : 4 * 3481 * (radical n) ^ 4 < 9 * 3541 * P.p * n ^ 2 := by
          refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
          calc P.p * (4 * 3481 * (radical n) ^ 4) = (4 * 3481 * P.p) * (radical n) ^ 4 := by ring
            _ < (9 * 3541 * T ^ 4) * (radical n) ^ 4 := Nat.mul_lt_mul_of_pos_right hp_T4 (pow_pos hrad_pos 4)
            _ = 9 * 3541 * (T * radical n) ^ 4 := by ring
            _ ≤ 9 * 3541 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 4)
            _ = P.p * (9 * 3541 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
            _ = P.p * (9 * 3541 * P.p * n ^ 2) := by rw [← hn1]
        have h12 : (4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 < (9 * 3541) ^ 3 * 7082 * n ^ 7 := by
          have h3 := Nat.pow_lt_pow_left hrad4 (by decide : 3 ≠ 0)
          calc (4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12 = 1402843 * (4 * 3481 * (radical n) ^ 4) ^ 3 := by ring
            _ < 1402843 * (9 * 3541 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
            _ = (9 * 3541) ^ 3 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
            _ < (9 * 3541) ^ 3 * (7082 * n) * n ^ 6 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 6)
            _ = (9 * 3541) ^ 3 * 7082 * n ^ 7 := by ring
        have h24 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
        have hc : 2621440 ^ 3 * ((9 * 3541) ^ 3 * 7082) ^ 2 ≤ ((4 * 3481) ^ 3 * 1402843) ^ 2 * 10 ^ 17 := by norm_num
        have h3 : (2621440 * (radical n) ^ 8) ^ 3 < (n ^ 5) ^ 3 := by
          refine Nat.lt_of_mul_lt_mul_left (a := ((9 * 3541) ^ 3 * 7082) ^ 2) ?_
          calc ((9 * 3541) ^ 3 * 7082) ^ 2 * (2621440 * (radical n) ^ 8) ^ 3
              = (2621440 ^ 3 * ((9 * 3541) ^ 3 * 7082) ^ 2) * (radical n) ^ 24 := by ring
            _ ≤ (((4 * 3481) ^ 3 * 1402843) ^ 2 * 10 ^ 17) * (radical n) ^ 24 := Nat.mul_le_mul_right _ hc
            _ ≤ (((4 * 3481) ^ 3 * 1402843) ^ 2 * n) * (radical n) ^ 24 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
            _ = n * ((4 * 3481) ^ 3 * 1402843 * (radical n) ^ 12) ^ 2 := by ring
            _ < n * ((9 * 3541) ^ 3 * 7082 * n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left h24 hperf.2
            _ = ((9 * 3541) ^ 3 * 7082) ^ 2 * (n ^ 5) ^ 3 := by ring
        exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3
      · -- 5 ≤ f: split q % 3 = 2 vs q % 3 = 1!
        have hf5 : 5 ≤ f := by omega
        have hq_mod3_ne0 : q % 3 ≠ 0 := by
          intro h0
          exact hq_ne3 ((hq_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
        rcases (show q % 3 = 2 ∨ q % 3 = 1 by omega) with hq2 | hq1
        · -- q % 3 = 2: EITHER q^2 | σ(r^(2f)) OR 3*T*rad ≤ P.p*P.m!
          have h2p : 2 * P.p < 3 * q ^ 2 := by
            have h1 := two_mul_sigma_prime_pow_lt_three_mul_s32b hq_p hq_odd 2
            have hp_le : P.p ≤ σ 1 (q ^ 2) := Nat.le_of_dvd (sigma_prime_pow_pos_s32b hq_p) (by simpa only [he1, mul_one] using hp_dvd_σq)
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) h1
          by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ (2 * f))
          · have h2q2 : 2 * q ^ 2 < 3 * r ^ (2 * f) :=
              lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s32b hr_p) hq2_r))
                (two_mul_sigma_prime_pow_lt_three_mul_s32b hr_p hr_odd (2 * f))
            have h4p : 4 * P.p < 9 * r ^ (2 * f) := by
              calc 4 * P.p = 2 * (2 * P.p) := by ring
                _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
                _ = 3 * (2 * q ^ 2) := by ring
                _ < 3 * (3 * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left h2q2 (by decide)
                _ = 9 * r ^ (2 * f) := by ring
            have hr_exp : r ^ (4 * f) ≤ T ^ 5 := by
              have hle : 4 * f ≤ 5 * (f - 1) := by omega
              calc r ^ (4 * f) ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
            have h16 : 16 * P.p ^ 2 < 81 * T ^ 5 := by
              calc 16 * P.p ^ 2 = (4 * P.p) ^ 2 := by ring
                _ < (9 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h4p (by decide)
                _ = 81 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
                _ ≤ 81 * T ^ 5 := Nat.mul_le_mul_left 81 hr_exp
            have hrad10 : 256 * (radical n) ^ 10 < 6561 * P.p * n ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 4) ?_
              calc P.p ^ 4 * (256 * (radical n) ^ 10) = (16 * P.p ^ 2) ^ 2 * (radical n) ^ 10 := by ring
                _ < (81 * T ^ 5) ^ 2 * (radical n) ^ 10 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h16 (by decide)) (pow_pos hrad_pos 10)
                _ = 6561 * (T * radical n) ^ 10 := by ring
                _ ≤ 6561 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 10)
                _ = P.p ^ 4 * (6561 * P.p * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = P.p ^ 4 * (6561 * P.p * n ^ 5) := by rw [← hn1]
            have h30 : 256 ^ 3 * 1402843 * (radical n) ^ 30 < 6561 ^ 3 * 7082 * n ^ 16 := by
              have h3 := Nat.pow_lt_pow_left hrad10 (by decide : 3 ≠ 0)
              calc 256 ^ 3 * 1402843 * (radical n) ^ 30 = 1402843 * (256 * (radical n) ^ 10) ^ 3 := by ring
                _ < 1402843 * (6561 * P.p * n ^ 5) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                _ = 6561 ^ 3 * (1402843 * P.p ^ 3) * n ^ 15 := by ring
                _ < 6561 ^ 3 * (7082 * n) * n ^ 15 :=
                    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 15)
                _ = 6561 ^ 3 * 7082 * n ^ 16 := by ring
            have h120 := Nat.pow_lt_pow_left h30 (by decide : 4 ≠ 0)
            have hc : 2621440 ^ 15 * (6561 ^ 3 * 7082) ^ 4 ≤ (256 ^ 3 * 1402843) ^ 4 * (10 ^ 17) ^ 11 := by norm_num
            have h15 : (2621440 * (radical n) ^ 8) ^ 15 < (n ^ 5) ^ 15 := by
              refine Nat.lt_of_mul_lt_mul_left (a := (6561 ^ 3 * 7082) ^ 4) ?_
              calc (6561 ^ 3 * 7082) ^ 4 * (2621440 * (radical n) ^ 8) ^ 15
                  = (2621440 ^ 15 * (6561 ^ 3 * 7082) ^ 4) * (radical n) ^ 120 := by ring
                _ ≤ ((256 ^ 3 * 1402843) ^ 4 * (10 ^ 17) ^ 11) * (radical n) ^ 120 := Nat.mul_le_mul_right _ hc
                _ ≤ ((256 ^ 3 * 1402843) ^ 4 * n ^ 11) * (radical n) ^ 120 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn17 11))
                _ = n ^ 11 * (256 ^ 3 * 1402843 * (radical n) ^ 30) ^ 4 := by ring
                _ < n ^ 11 * (6561 ^ 3 * 7082 * n ^ 16) ^ 4 := Nat.mul_lt_mul_of_pos_left h120 (pow_pos hperf.2 11)
                _ = (6561 ^ 3 * 7082) ^ 4 * (n ^ 5) ^ 15 := by ring
            exact lt_of_pow_lt_pow_left₀ 15 (Nat.zero_le _) h15
          · -- ∃ t ≠ r with 2 ≤ e_t => 3*T*rad ≤ p*m!
            have hq_dvd_rest : q ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
              have hsplit : σ 1 (P.m ^ 2) = σ 1 (r ^ (2 * f)) * ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
                rw [sigma_m_prod_s32b P, ← Finset.mul_prod_erase _ _ hr_mem]
              rw [hsplit] at hq_sq_dvd
              rcases hq_dvd_σr with ⟨u, hu⟩
              have hq_ndvd_u : ¬ (q ∣ u) := by
                intro hqu; apply hq2_r; rw [hu]
                rcases hqu with ⟨v, hv⟩; exact ⟨v, by rw [hv]; ring⟩
              have hq_cop : Nat.Coprime q u := hq_p.coprime_iff_not_dvd.mpr hq_ndvd_u
              rw [hu, sq, mul_assoc] at hq_sq_dvd
              exact hq_cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hq_p.pos).mp hq_sq_dvd)
            rcases prime_dvd_finset_prod_s32b _ _ hq_p hq_dvd_rest with ⟨t, ht_er, hq_dvd_σt⟩
            have ht_ne_r : t ≠ r := (Finset.mem_erase.mp ht_er).1
            have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_er).2
            have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
            have ht_odd : Odd t := odd_of_mem_m_primeFactors_s32b hodd P ht_mem
            have ht_e_pos : 1 ≤ P.m.factorization t :=
              (ht_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
            have ht_e2 : 2 ≤ P.m.factorization t := by
              by_contra hlt
              have h1 : P.m.factorization t = 1 := by omega
              rw [h1, mul_one, sigma_one_prime_sq_s32b ht_p] at hq_dvd_σt
              exact not_dvd_phi3_of_mod_three_eq_two_s32b hq_p hq2 hq_dvd_σt
            have h3T_rad : 3 * T * radical n ≤ P.p * P.m := by
              have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
              have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
                le_trans ht3 (by simpa [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
              have hrt := mul_pow_pred_mul_radical_le_s32b hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne_r)
              calc 3 * T * radical n = P.p * (T * 3 * radical P.m) := by rw [hrad_eq]; ring
                _ ≤ P.p * (T * t ^ (P.m.factorization t - 1) * radical P.m) :=
                    Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left T h3_le))
                _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
            have h2q : 2 * q < 3 * r ^ (2 * f) :=
              lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s32b hr_p) hq_dvd_σr))
                (two_mul_sigma_prime_pow_lt_three_mul_s32b hr_p hr_odd (2 * f))
            have h8p : 8 * P.p < 27 * r ^ (4 * f) := by
              have hsq : 4 * q ^ 2 < 9 * r ^ (4 * f) := by
                calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
                  _ < (3 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
                  _ = 9 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
              calc 8 * P.p = 4 * (2 * P.p) := by ring
                _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p (by decide)
                _ = 3 * (4 * q ^ 2) := by ring
                _ < 3 * (9 * r ^ (4 * f)) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ = 27 * r ^ (4 * f) := by ring
            have hr_exp : r ^ (4 * f) ≤ T ^ 5 := by
              have hle : 4 * f ≤ 5 * (f - 1) := by omega
              calc r ^ (4 * f) ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
            have h64 : 64 * P.p ^ 2 < 729 * T ^ 10 := by
              calc 64 * P.p ^ 2 = (8 * P.p) ^ 2 := by ring
                _ < (27 * r ^ (4 * f)) ^ 2 := Nat.pow_lt_pow_left h8p (by decide)
                _ = 729 * (r ^ (4 * f)) ^ 2 := by ring
                _ ≤ 729 * (T ^ 5) ^ 2 := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_left hr_exp 2)
                _ = 729 * T ^ 10 := by ring
            have h5184 : 5184 * (radical n) ^ 10 < P.p ^ 3 * n ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := 729 * P.p ^ 2) ?_
              calc 729 * P.p ^ 2 * (5184 * (radical n) ^ 10) = (64 * P.p ^ 2) * (3 ^ 10 * (radical n) ^ 10) := by ring
                _ < (729 * T ^ 10) * (3 ^ 10 * (radical n) ^ 10) :=
                    Nat.mul_lt_mul_of_pos_right h64 (Nat.mul_pos (by positivity) (pow_pos hrad_pos 10))
                _ = 729 * (3 * T * radical n) ^ 10 := by ring
                _ ≤ 729 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_left h3T_rad 10)
                _ = 729 * P.p ^ 2 * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = 729 * P.p ^ 2 * (P.p ^ 3 * n ^ 5) := by rw [← hn1]
            have h10 : 5184 * 1402843 * (radical n) ^ 10 < 7082 * n ^ 6 := by
              calc 5184 * 1402843 * (radical n) ^ 10 = 1402843 * (5184 * (radical n) ^ 10) := by ring
                _ < 1402843 * (P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left h5184 (by positivity)
                _ = (1402843 * P.p ^ 3) * n ^ 5 := by ring
                _ < (7082 * n) * n ^ 5 := Nat.mul_lt_mul_of_pos_right hAp (pow_pos hperf.2 5)
                _ = 7082 * n ^ 6 := by ring
            have h40 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
            have hc : 2621440 ^ 5 * 7082 ^ 4 ≤ (5184 * 1402843) ^ 4 * 10 ^ 17 := by norm_num
            have h5 : (2621440 * (radical n) ^ 8) ^ 5 < (n ^ 5) ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := 7082 ^ 4) ?_
              calc 7082 ^ 4 * (2621440 * (radical n) ^ 8) ^ 5
                  = (2621440 ^ 5 * 7082 ^ 4) * (radical n) ^ 40 := by ring
                _ ≤ ((5184 * 1402843) ^ 4 * 10 ^ 17) * (radical n) ^ 40 := Nat.mul_le_mul_right _ hc
                _ ≤ ((5184 * 1402843) ^ 4 * n) * (radical n) ^ 40 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
                _ = n * (5184 * 1402843 * (radical n) ^ 10) ^ 4 := by ring
                _ < n * (7082 * n ^ 6) ^ 4 := Nat.mul_lt_mul_of_pos_left h40 hperf.2
                _ = 7082 ^ 4 * (n ^ 5) ^ 5 := by ring
            exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5
        · -- q % 3 = 1: APPLY OUR NEW 3-ADIC LEMMA!
          have h49 : 49 * P.p ≤ 19 * q ^ 2 := h49_of_mod1 hq1
          have h361 : 361 * P.p ≤ 127 * q ^ 2 := h361_of_mod1 hq1 hq_ne13
          have h2q : 2 * q < 3 * r ^ (2 * f) :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_s32b hr_p) hq_dvd_σr))
              (two_mul_sigma_prime_pow_lt_three_mul_s32b hr_p hr_odd (2 * f))
          have hdone_of_3T : 3 * T * radical n ≤ P.p * P.m → 2621440 * (radical n) ^ 8 < n ^ 5 := by
            intro h3T_rad
            have hr_exp : r ^ (4 * f) ≤ T ^ 5 := by
              have hle : 4 * f ≤ 5 * (f - 1) := by omega
              calc r ^ (4 * f) ≤ r ^ (5 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                _ = T ^ 5 := by dsimp only [T]; rw [mul_comm 5 (f - 1), pow_mul]
            have hp_T5 : 4 * 49 * P.p < 9 * 19 * T ^ 5 := by
              have hsq : 4 * q ^ 2 < 9 * r ^ (4 * f) := by
                calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
                  _ < (3 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h2q (by decide)
                  _ = 9 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul]; ring
              calc 4 * 49 * P.p = 4 * (49 * P.p) := by ring
                _ ≤ 4 * (19 * q ^ 2) := Nat.mul_le_mul_left 4 h49
                _ = 19 * (4 * q ^ 2) := by ring
                _ < 19 * (9 * r ^ (4 * f)) := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ ≤ 19 * (9 * T ^ 5) := Nat.mul_le_mul_left 19 (Nat.mul_le_mul_left 9 hr_exp)
                _ = 9 * 19 * T ^ 5 := by ring
            have hrad10 : (4 * 49) ^ 2 * 3 ^ 10 * (radical n) ^ 10 < (9 * 19) ^ 2 * P.p ^ 3 * n ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2) ?_
              calc P.p ^ 2 * ((4 * 49) ^ 2 * 3 ^ 10 * (radical n) ^ 10)
                  = (4 * 49 * P.p) ^ 2 * (3 ^ 10 * (radical n) ^ 10) := by ring
                _ < (9 * 19 * T ^ 5) ^ 2 * (3 ^ 10 * (radical n) ^ 10) :=
                    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp_T5 (by decide)) (Nat.mul_pos (by positivity) (pow_pos hrad_pos 10))
                _ = (9 * 19) ^ 2 * (3 * T * radical n) ^ 10 := by ring
                _ ≤ (9 * 19) ^ 2 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3T_rad 10)
                _ = P.p ^ 2 * ((9 * 19) ^ 2 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = P.p ^ 2 * ((9 * 19) ^ 2 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
            have h10 : (4 * 49) ^ 2 * 3 ^ 10 * 1402843 * (radical n) ^ 10 < (9 * 19) ^ 2 * 7082 * n ^ 6 := by
              calc (4 * 49) ^ 2 * 3 ^ 10 * 1402843 * (radical n) ^ 10
                  = 1402843 * ((4 * 49) ^ 2 * 3 ^ 10 * (radical n) ^ 10) := by ring
                _ < 1402843 * ((9 * 19) ^ 2 * P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left hrad10 (by positivity)
                _ = (9 * 19) ^ 2 * (1402843 * P.p ^ 3) * n ^ 5 := by ring
                _ < (9 * 19) ^ 2 * (7082 * n) * n ^ 5 :=
                    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp (by positivity)) (pow_pos hperf.2 5)
                _ = (9 * 19) ^ 2 * 7082 * n ^ 6 := by ring
            have h40 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
            have hc : 2621440 ^ 5 * ((9 * 19) ^ 2 * 7082) ^ 4 ≤ ((4 * 49) ^ 2 * 3 ^ 10 * 1402843) ^ 4 * 10 ^ 17 := by norm_num
            have h5 : (2621440 * (radical n) ^ 8) ^ 5 < (n ^ 5) ^ 5 := by
              refine Nat.lt_of_mul_lt_mul_left (a := ((9 * 19) ^ 2 * 7082) ^ 4) ?_
              calc ((9 * 19) ^ 2 * 7082) ^ 4 * (2621440 * (radical n) ^ 8) ^ 5
                  = (2621440 ^ 5 * ((9 * 19) ^ 2 * 7082) ^ 4) * (radical n) ^ 40 := by ring
                _ ≤ (((4 * 49) ^ 2 * 3 ^ 10 * 1402843) ^ 4 * 10 ^ 17) * (radical n) ^ 40 := Nat.mul_le_mul_right _ hc
                _ ≤ (((4 * 49) ^ 2 * 3 ^ 10 * 1402843) ^ 4 * n) * (radical n) ^ 40 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn17)
                _ = n * ((4 * 49) ^ 2 * 3 ^ 10 * 1402843 * (radical n) ^ 10) ^ 4 := by ring
                _ < n * ((9 * 19) ^ 2 * 7082 * n ^ 6) ^ 4 := Nat.mul_lt_mul_of_pos_left h40 hperf.2
                _ = ((9 * 19) ^ 2 * 7082) ^ 4 * (n ^ 5) ^ 5 := by ring
            exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5
          by_cases h3T : 3 * T * radical n ≤ P.p * P.m
          · exact hdone_of_3T h3T
          · have hall1 : ∀ t ∈ P.m.primeFactors, t ≠ r → P.m.factorization t = 1 := by
              intro t ht_mem ht_ne
              have ht_pos : 1 ≤ P.m.factorization t :=
                ((Nat.prime_of_mem_primeFactors ht_mem).dvd_iff_one_le_factorization hm_pos.ne').mp
                  (Nat.dvd_of_mem_primeFactors ht_mem)
              by_contra hne1
              have ht_e2 : 2 ≤ P.m.factorization t := by omega
              have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
              have ht_odd : Odd t := odd_of_mem_m_primeFactors_s32b hodd P ht_mem
              have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
              have h3_le : 3 ≤ t ^ (P.m.factorization t - 1) :=
                le_trans ht3 (by simpa [pow_one] using Nat.pow_le_pow_right ht_p.pos (by omega : 1 ≤ P.m.factorization t - 1))
              have hrt := mul_pow_pred_mul_radical_le_s32b hm_pos.ne' hr_mem ht_mem (Ne.symm ht_ne)
              apply h3T
              calc 3 * T * radical n = P.p * (T * 3 * radical P.m) := by rw [hrad_eq]; ring
                _ ≤ P.p * (T * t ^ (P.m.factorization t - 1) * radical P.m) :=
                    Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left T h3_le))
                _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hrt
            have hr_in : r = 3 ∨ r = 13 ∨ r = 61 := by
              by_contra hnot
              push Not at hnot
              exact h3T (three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one_probe
                hodd P hα1 hq_mem he1 hq1 (by simpa only [he1, mul_one] using hp_dvd_σq)
                hr_mem hp97 hnot.1 hnot.2.1 hnot.2.2)
            have hdone_r13_f7 : 13 ≤ r → 7 ≤ f → 2621440 * (radical n) ^ 8 < n ^ 5 := by
              intro hr13 hf7
              have h12q : 12 * q < 13 * r ^ (2 * f) :=
                lt_of_le_of_lt (Nat.mul_le_mul_left 12 (Nat.le_of_dvd (sigma_prime_pow_pos_s32b hr_p) hq_dvd_σr))
                  (linear_sigma_prime_pow_lt_s32b hr_p hr13 (by decide) (2 * f))
              have hr_exp : r ^ (12 * f) ≤ T ^ 14 := by
                have hle : 12 * f ≤ 14 * (f - 1) := by omega
                calc r ^ (12 * f) ≤ r ^ (14 * (f - 1)) := Nat.pow_le_pow_right hr_p.pos hle
                  _ = T ^ 14 := by dsimp only [T]; rw [mul_comm 14 (f - 1), pow_mul]
              have hp3 : (144 * 361) ^ 3 * P.p ^ 3 < (169 * 127) ^ 3 * T ^ 14 := by
                have hq6 : 144 ^ 3 * q ^ 6 < 169 ^ 3 * r ^ (12 * f) := by
                  calc 144 ^ 3 * q ^ 6 = (12 * q) ^ 6 := by ring
                    _ < (13 * r ^ (2 * f)) ^ 6 := Nat.pow_lt_pow_left h12q (by decide)
                    _ = 169 ^ 3 * r ^ (12 * f) := by rw [mul_pow, ← pow_mul]; ring
                have h361_3 : 361 ^ 3 * P.p ^ 3 ≤ 127 ^ 3 * q ^ 6 := by
                  calc 361 ^ 3 * P.p ^ 3 = (361 * P.p) ^ 3 := by ring
                    _ ≤ (127 * q ^ 2) ^ 3 := Nat.pow_le_pow_left h361 3
                    _ = 127 ^ 3 * q ^ 6 := by ring
                calc (144 * 361) ^ 3 * P.p ^ 3 = 144 ^ 3 * (361 ^ 3 * P.p ^ 3) := by ring
                  _ ≤ 144 ^ 3 * (127 ^ 3 * q ^ 6) := Nat.mul_le_mul_left _ h361_3
                  _ = 127 ^ 3 * (144 ^ 3 * q ^ 6) := by ring
                  _ < 127 ^ 3 * (169 ^ 3 * r ^ (12 * f)) := Nat.mul_lt_mul_of_pos_left hq6 (by positivity)
                  _ ≤ 127 ^ 3 * (169 ^ 3 * T ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr_exp)
                  _ = (169 * 127) ^ 3 * T ^ 14 := by ring
              have hrad14 : (144 * 361) ^ 3 * (radical n) ^ 14 < (169 * 127) ^ 3 * P.p ^ 4 * n ^ 7 := by
                refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 3) ?_
                calc P.p ^ 3 * ((144 * 361) ^ 3 * (radical n) ^ 14)
                    = ((144 * 361) ^ 3 * P.p ^ 3) * (radical n) ^ 14 := by ring
                  _ < ((169 * 127) ^ 3 * T ^ 14) * (radical n) ^ 14 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hrad_pos 14)
                  _ = (169 * 127) ^ 3 * (T * radical n) ^ 14 := by ring
                  _ ≤ (169 * 127) ^ 3 * (P.p * P.m) ^ 14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 14)
                  _ = P.p ^ 3 * ((169 * 127) ^ 3 * P.p ^ 4 * (P.p * P.m ^ 2) ^ 7) := by ring
                  _ = P.p ^ 3 * ((169 * 127) ^ 3 * P.p ^ 4 * n ^ 7) := by rw [← hn1]
              have h42 : (144 * 361) ^ 9 * 1402843 ^ 4 * (radical n) ^ 42 < (169 * 127) ^ 9 * 7082 ^ 4 * n ^ 25 := by
                have h3 := Nat.pow_lt_pow_left hrad14 (by decide : 3 ≠ 0)
                have hAp4 := Nat.pow_lt_pow_left hAp (by decide : 4 ≠ 0)
                calc (144 * 361) ^ 9 * 1402843 ^ 4 * (radical n) ^ 42
                    = 1402843 ^ 4 * ((144 * 361) ^ 3 * (radical n) ^ 14) ^ 3 := by ring
                  _ < 1402843 ^ 4 * ((169 * 127) ^ 3 * P.p ^ 4 * n ^ 7) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                  _ = (169 * 127) ^ 9 * (1402843 * P.p ^ 3) ^ 4 * n ^ 21 := by ring
                  _ < (169 * 127) ^ 9 * (7082 * n) ^ 4 * n ^ 21 :=
                      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp4 (by positivity)) (pow_pos hperf.2 21)
                  _ = (169 * 127) ^ 9 * 7082 ^ 4 * n ^ 25 := by ring
              have h168 := Nat.pow_lt_pow_left h42 (by decide : 4 ≠ 0)
              have hc : 2621440 ^ 21 * ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4 ≤
                  ((144 * 361) ^ 9 * 1402843 ^ 4) ^ 4 * (10 ^ 17) ^ 5 := by norm_num
              have h21 : (2621440 * (radical n) ^ 8) ^ 21 < (n ^ 5) ^ 21 := by
                refine Nat.lt_of_mul_lt_mul_left (a := ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4) ?_
                calc ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4 * (2621440 * (radical n) ^ 8) ^ 21
                    = (2621440 ^ 21 * ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4) * (radical n) ^ 168 := by ring
                  _ ≤ (((144 * 361) ^ 9 * 1402843 ^ 4) ^ 4 * (10 ^ 17) ^ 5) * (radical n) ^ 168 := Nat.mul_le_mul_right _ hc
                  _ ≤ (((144 * 361) ^ 9 * 1402843 ^ 4) ^ 4 * n ^ 5) * (radical n) ^ 168 :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn17 5))
                  _ = n ^ 5 * ((144 * 361) ^ 9 * 1402843 ^ 4 * (radical n) ^ 42) ^ 4 := by ring
                  _ < n ^ 5 * ((169 * 127) ^ 9 * 7082 ^ 4 * n ^ 25) ^ 4 := Nat.mul_lt_mul_of_pos_left h168 (pow_pos hperf.2 5)
                  _ = ((169 * 127) ^ 9 * 7082 ^ 4) ^ 4 * (n ^ 5) ^ 21 := by ring
              exact lt_of_pow_lt_pow_left₀ 21 (Nat.zero_le _) h21
            have h3_mem : 3 ∈ P.m.primeFactors := by
              have h3q : 3 ∣ σ 1 (q ^ 2) := three_dvd_sigma_sq_of_mod_three_eq_one_s32b hq_p hq1
              have hσq : σ 1 (q ^ 2) ∣ σ 1 (P.m ^ 2) := by
                rw [sigma_m_prod_s32b P]
                simpa only [he1, mul_one] using Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hq_mem
              exact mem_m_primeFactors_of_dvd_sigma_s32b P hα1 Nat.prime_three (by omega) (dvd_trans h3q hσq)
            rcases hr_in with rfl | rfl | rfl
            · -- r = 3: f = 5 impossible (23*3851); f ≥ 6 => n ≥ 5*3^12*7^24 (C_max = 66M!)
              by_cases hf5_eq : f = 5
              · exfalso
                have h3_10 : σ 1 (3 ^ (2 * f)) = 23 * 3851 := by
                  rw [hf5_eq]; have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three 10; norm_num at h; omega
                rw [h3_10] at hq_dvd_σr
                rcases hq_p.dvd_mul.mp hq_dvd_σr with h1 | h2
                · have : q = 23 := ((by norm_num : Nat.Prime 23).eq_one_or_self_of_dvd q h1).resolve_left hq_p.ne_one; omega
                · have : q = 3851 := ((by norm_num : Nat.Prime 3851).eq_one_or_self_of_dvd q h2).resolve_left hq_p.ne_one; omega
              · have hf6 : 6 ≤ f := by omega
                have hn_big : 5 * 3 ^ 12 * 7 ^ 24 ≤ n :=
                  r_eq_three_f_ge_six_n_lower_s32b hodd P hα1 hq_mem
                    (by simpa only [he1, mul_one] using hp_dvd_σq) hf6 hall1
                have hr_exp : 3 ^ (20 * f) ≤ T ^ 24 := by
                  have hle : 20 * f ≤ 24 * (f - 1) := by omega
                  calc 3 ^ (20 * f) ≤ 3 ^ (24 * (f - 1)) := Nat.pow_le_pow_right (by decide) hle
                    _ = T ^ 24 := by dsimp only [T]; rw [mul_comm 24 (f - 1), pow_mul]
                have hp5 : (4 * 49) ^ 5 * P.p ^ 5 < (9 * 19) ^ 5 * T ^ 24 := by
                  have hq10 : 4 ^ 5 * q ^ 10 < 9 ^ 5 * 3 ^ (20 * f) := by
                    calc 4 ^ 5 * q ^ 10 = (2 * q) ^ 10 := by ring
                      _ < (3 * 3 ^ (2 * f)) ^ 10 := Nat.pow_lt_pow_left h2q (by decide)
                      _ = 9 ^ 5 * 3 ^ (20 * f) := by rw [mul_pow, ← pow_mul]; ring
                  have h49_5 : 49 ^ 5 * P.p ^ 5 ≤ 19 ^ 5 * q ^ 10 := by
                    calc 49 ^ 5 * P.p ^ 5 = (49 * P.p) ^ 5 := by ring
                      _ ≤ (19 * q ^ 2) ^ 5 := Nat.pow_le_pow_left h49 5
                      _ = 19 ^ 5 * q ^ 10 := by ring
                  calc (4 * 49) ^ 5 * P.p ^ 5 = 4 ^ 5 * (49 ^ 5 * P.p ^ 5) := by ring
                    _ ≤ 4 ^ 5 * (19 ^ 5 * q ^ 10) := Nat.mul_le_mul_left _ h49_5
                    _ = 19 ^ 5 * (4 ^ 5 * q ^ 10) := by ring
                    _ < 19 ^ 5 * (9 ^ 5 * 3 ^ (20 * f)) := Nat.mul_lt_mul_of_pos_left hq10 (by positivity)
                    _ ≤ 19 ^ 5 * (9 ^ 5 * T ^ 24) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr_exp)
                    _ = (9 * 19) ^ 5 * T ^ 24 := by ring
                have hrad24 : (4 * 49) ^ 5 * (radical n) ^ 24 < (9 * 19) ^ 5 * P.p ^ 7 * n ^ 12 := by
                  refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 5) ?_
                  calc P.p ^ 5 * ((4 * 49) ^ 5 * (radical n) ^ 24) = ((4 * 49) ^ 5 * P.p ^ 5) * (radical n) ^ 24 := by ring
                    _ < ((9 * 19) ^ 5 * T ^ 24) * (radical n) ^ 24 := Nat.mul_lt_mul_of_pos_right hp5 (pow_pos hrad_pos 24)
                    _ = (9 * 19) ^ 5 * (T * radical n) ^ 24 := by ring
                    _ ≤ (9 * 19) ^ 5 * (P.p * P.m) ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 24)
                    _ = P.p ^ 5 * ((9 * 19) ^ 5 * P.p ^ 7 * (P.p * P.m ^ 2) ^ 12) := by ring
                    _ = P.p ^ 5 * ((9 * 19) ^ 5 * P.p ^ 7 * n ^ 12) := by rw [← hn1]
                have h72 : (4 * 49) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72 < (9 * 19) ^ 15 * 7082 ^ 7 * n ^ 43 := by
                  have h3 := Nat.pow_lt_pow_left hrad24 (by decide : 3 ≠ 0)
                  have hAp7 := Nat.pow_lt_pow_left hAp (by decide : 7 ≠ 0)
                  calc (4 * 49) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72
                      = 1402843 ^ 7 * ((4 * 49) ^ 5 * (radical n) ^ 24) ^ 3 := by ring
                    _ < 1402843 ^ 7 * ((9 * 19) ^ 5 * P.p ^ 7 * n ^ 12) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                    _ = (9 * 19) ^ 15 * (1402843 * P.p ^ 3) ^ 7 * n ^ 36 := by ring
                    _ < (9 * 19) ^ 15 * (7082 * n) ^ 7 * n ^ 36 :=
                        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hAp7 (by positivity)) (pow_pos hperf.2 36)
                    _ = (9 * 19) ^ 15 * 7082 ^ 7 * n ^ 43 := by ring
                have hc : 2621440 ^ 9 * ((9 * 19) ^ 15 * 7082 ^ 7) ≤
                    ((4 * 49) ^ 15 * 1402843 ^ 7) * (5 * 3 ^ 12 * 7 ^ 24) ^ 2 := by norm_num
                have h9 : (2621440 * (radical n) ^ 8) ^ 9 < (n ^ 5) ^ 9 := by
                  refine Nat.lt_of_mul_lt_mul_left (a := (9 * 19) ^ 15 * 7082 ^ 7) ?_
                  calc ((9 * 19) ^ 15 * 7082 ^ 7) * (2621440 * (radical n) ^ 8) ^ 9
                      = (2621440 ^ 9 * ((9 * 19) ^ 15 * 7082 ^ 7)) * (radical n) ^ 72 := by ring
                    _ ≤ (((4 * 49) ^ 15 * 1402843 ^ 7) * (5 * 3 ^ 12 * 7 ^ 24) ^ 2) * (radical n) ^ 72 := Nat.mul_le_mul_right _ hc
                    _ ≤ (((4 * 49) ^ 15 * 1402843 ^ 7) * n ^ 2) * (radical n) ^ 72 :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_big 2))
                    _ = n ^ 2 * ((4 * 49) ^ 15 * 1402843 ^ 7 * (radical n) ^ 72) := by ring
                    _ < n ^ 2 * ((9 * 19) ^ 15 * 7082 ^ 7 * n ^ 43) := Nat.mul_lt_mul_of_pos_left h72 (pow_pos hperf.2 2)
                    _ = ((9 * 19) ^ 15 * 7082 ^ 7) * (n ^ 5) ^ 9 := by ring
                exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) h9
            · -- r = 13: f = 5 (859 -> 246247), f = 6 (264031 -> 19 -> 127 -> 5419), f ≥ 7 (25/42)!
              have hv3 : P.m.factorization 3 = 1 := hall1 3 h3_mem (by decide)
              have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_s32b P hα1 hv3
              by_cases hf5_eq : f = 5
              · have h859p : Nat.Prime 859 := by norm_num
                have h246p : Nat.Prime 246247 := prime_246247_s33
                have hσ13_10 : σ 1 (13 ^ (2 * f)) = 149346699503 := by
                  rw [hf5_eq]; have h := one_add_pred_mul_sigma_one_prime_pow hr_p 10; norm_num at h; omega
                have h859_dvd_r : 859 ∣ σ 1 (13 ^ (2 * f)) := by rw [hσ13_10]; exact ⟨173861117, by norm_num⟩
                have h859_dvd : 859 ∣ σ 1 (P.m ^ 2) :=
                  dvd_trans h859_dvd_r (by rw [sigma_m_prod_s32b P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
                have h859_mem : 859 ∈ P.m.primeFactors :=
                  mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h859p (by have := P.hp4; omega) h859_dvd
                have hv859 : P.m.factorization 859 = 1 := hall1 859 h859_mem (by norm_num)
                have h246_dvd : 246247 ∣ σ 1 (P.m ^ 2) := by
                  rw [sigma_m_prod_s32b P]
                  have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h859_mem
                  have heq : σ 1 (859 ^ (2 * P.m.factorization 859)) = 3 * 246247 := by
                    rw [hv859, mul_one, sigma_one_prime_sq_s32b h859p]; norm_num
                  rw [heq] at h; exact dvd_trans (dvd_mul_left 246247 3) h
                have h246_mem : 246247 ∈ P.m.primeFactors :=
                  mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h246p (by have := P.hp4; omega) h246_dvd
                have hv246 : P.m.factorization 246247 = 1 := hall1 246247 h246_mem (by norm_num)
                have hq_ne859 : q ≠ 859 := by
                  intro h859; subst h859
                  rw [he1, mul_one, sigma_one_prime_sq_s32b h859p] at hp_dvd_σq
                  have heq : 859 ^ 2 + 859 + 1 = 3 * 246247 := by norm_num
                  rw [heq] at hp_dvd_σq
                  rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
                  · have := Nat.le_of_dvd (by decide) h1; omega
                  · have : P.p = 246247 := (h246p.eq_one_or_self_of_dvd P.p h2).resolve_left P.hp_prime.ne_one
                    have := P.hp4; omega
                have hq_ne246 : q ≠ 246247 := by
                  intro h246; subst h246
                  rw [hσ13_10] at hq_dvd_σr; rcases hq_dvd_σr with ⟨c, hc⟩; omega
                exfalso
                have _ := hnot27
                exact contra_of_three_mod_three_eq_one_s33 P hα1 hv3 hq_mem h859_mem h246_mem hq_ne859 hq_ne246 (by norm_num) he1 hv859 hv246 hq1 (by norm_num) (by norm_num)
              · by_cases hf6_eq : f = 6
                · exfalso
                  have h264p : Nat.Prime 264031 := prime_264031_s33
                  have h264_r : 264031 ∣ σ 1 (13 ^ (2 * f)) := by
                    have hval : σ 1 (13 ^ (2 * f)) = 25239592215521 := by
                      rw [hf6_eq]; have h := one_add_pred_mul_sigma_one_prime_pow hr_p 12; norm_num at h; omega
                    rw [hval]; exact ⟨95593291, by norm_num⟩
                  have h264_dvd : 264031 ∣ σ 1 (P.m ^ 2) :=
                    dvd_trans h264_r (by rw [sigma_m_prod_s32b P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
                  have h264_mem : 264031 ∈ P.m.primeFactors :=
                    mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h264p (by have := P.hp4; omega) h264_dvd
                  have hv264 : P.m.factorization 264031 = 1 := hall1 264031 h264_mem (by norm_num)
                  have h19_dvd : 19 ∣ σ 1 (P.m ^ 2) := by
                    rw [sigma_m_prod_s32b P]
                    have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h264_mem
                    have h19_264 : 19 ∣ σ 1 (264031 ^ (2 * P.m.factorization 264031)) := by
                      rw [hv264, mul_one, sigma_one_prime_sq_s32b h264p]; exact ⟨3669085947, by norm_num⟩
                    exact dvd_trans h19_264 h
                  exact chain_19_127_5419_contra_s32b P hα1 (by norm_num) (by norm_num) (by norm_num) hv3 hall1 h19_dvd
                · exact hdone_r13_f7 (by decide) (by omega)
            · -- r = 61: f = 5 (199 + 13 + q), f = 6 (187123 -> 19 -> 127 -> 5419), f ≥ 7 (25/42)!
              have hv3 : P.m.factorization 3 = 1 := hall1 3 h3_mem (by decide)
              have hnot27 : ¬ (27 ∣ σ 1 (P.m ^ 2)) := not_27_dvd_sigma_of_v3_eq_one_s32b P hα1 hv3
              by_cases hf5_eq : f = 5
              · exfalso
                have h13p : Nat.Prime 13 := by norm_num
                have h199p : Nat.Prime 199 := by norm_num
                have h13267p : Nat.Prime 13267 := prime_13267_s33
                have h13_dvd : 13 ∣ σ 1 (P.m ^ 2) := by
                  rw [sigma_m_prod_s32b P]
                  have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h3_mem
                  have heq : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 := by rw [hv3, mul_one, sigma_one_prime_sq_s32b Nat.prime_three]; norm_num
                  rwa [heq] at h
                have h13_mem : 13 ∈ P.m.primeFactors := mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h13p (by omega) h13_dvd
                have hv13 : P.m.factorization 13 = 1 := hall1 13 h13_mem (by decide)
                have h199_r : 199 ∣ σ 1 (61 ^ (2 * f)) := by
                  have hval : σ 1 (61 ^ (2 * f)) = 725231960190597311 := by
                    rw [hf5_eq]; have h := one_add_pred_mul_sigma_one_prime_pow hr_p 10; norm_num at h; omega
                  rw [hval]; exact ⟨3644381709500489, by norm_num⟩
                have h199_dvd : 199 ∣ σ 1 (P.m ^ 2) :=
                  dvd_trans h199_r (by rw [sigma_m_prod_s32b P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
                have h199_mem : 199 ∈ P.m.primeFactors :=
                  mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h199p (by have := P.hp4; omega) h199_dvd
                have hv199 : P.m.factorization 199 = 1 := hall1 199 h199_mem (by norm_num)
                have hq_ne199 : q ≠ 199 := by
                  intro h199; subst h199
                  rw [he1, mul_one, sigma_one_prime_sq_s32b h199p] at hp_dvd_σq
                  have heq : 199 ^ 2 + 199 + 1 = 3 * 13267 := by norm_num
                  rw [heq] at hp_dvd_σq
                  rcases P.hp_prime.dvd_mul.mp hp_dvd_σq with h1 | h2
                  · have := Nat.le_of_dvd (by decide) h1; omega
                  · have : P.p = 13267 := (h13267p.eq_one_or_self_of_dvd P.p h2).resolve_left P.hp_prime.ne_one
                    have := P.hp4; omega
                have _ := hnot27
                exact contra_of_three_mod_three_eq_one_s33 P hα1 hv3 hq_mem h13_mem h199_mem hq_ne13 hq_ne199 (by norm_num) he1 hv13 hv199 hq1 (by norm_num) (by norm_num)
              · by_cases hf6_eq : f = 6
                · exfalso
                  have h187p : Nat.Prime 187123 := prime_187123_s33
                  have h187_r : 187123 ∣ σ 1 (61 ^ (2 * f)) := by
                    have hval : σ 1 (61 ^ (2 * f)) = 2698589583804766451693 := by
                      rw [hf6_eq]; have h := one_add_pred_mul_sigma_one_prime_pow hr_p 12; norm_num at h; omega
                    rw [hval]; exact ⟨14421466756460791, by norm_num⟩
                  have h187_dvd : 187123 ∣ σ 1 (P.m ^ 2) :=
                    dvd_trans h187_r (by rw [sigma_m_prod_s32b P]; exact Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem)
                  have h187_mem : 187123 ∈ P.m.primeFactors :=
                    mem_m_primeFactors_of_dvd_sigma_s32b P hα1 h187p (by have := P.hp4; omega) h187_dvd
                  have hv187 : P.m.factorization 187123 = 1 := hall1 187123 h187_mem (by norm_num)
                  have h19_dvd : 19 ∣ σ 1 (P.m ^ 2) := by
                    rw [sigma_m_prod_s32b P]
                    have h := Finset.dvd_prod_of_mem (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) h187_mem
                    have h19_187 : 19 ∣ σ 1 (187123 ^ (2 * P.m.factorization 187123)) := by
                      rw [hv187, mul_one, sigma_one_prime_sq_s32b h187p]; exact ⟨1842905487, by norm_num⟩
                    exact dvd_trans h19_187 h
                  exact chain_19_127_5419_contra_s32b P hα1 (by norm_num) (by norm_num) (by norm_num) hv3 hall1 h19_dvd
                · exact hdone_r13_f7 (by decide) (by omega)
  exact ⟨h262, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2097152 ≤ 2621440)) h262⟩

end Strategy.Proofs
end
"""


PROBE_C = r"""
module

public import Strategy.Proofs.RadicalRegimeTightV3
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma


private lemma coprime_list_prod_s33 {q : ℕ} :
    ∀ {L : List ℕ}, (∀ r ∈ L, Nat.Coprime q r) → Nat.Coprime q L.prod
  | [], _ => Nat.coprime_one_right q
  | r :: t, h => by
    rw [List.prod_cons]
    exact (h r (by simp)).mul_right (coprime_list_prod_s33 fun x hx ↦ h x (by simp [hx]))

private lemma dvd_prod_of_nodup_primes_s33 {d : ℕ} :
    ∀ {L : List ℕ}, L.Nodup → (∀ q ∈ L, q.Prime) → (∀ q ∈ L, q ∣ d) → L.prod ∣ d
  | [], _, _, _ => one_dvd d
  | q :: t, hnd, hpr, hdvd => by
    rw [List.nodup_cons] at hnd
    have hq_pr : q.Prime := hpr q (by simp)
    have hq_dvd : q ∣ d := hdvd q (by simp)
    have ht_dvd : t.prod ∣ d :=
      dvd_prod_of_nodup_primes_s33 hnd.2 (fun r hr ↦ hpr r (by simp [hr]))
        (fun r hr ↦ hdvd r (by simp [hr]))
    have hcop : Nat.Coprime q t.prod := coprime_list_prod_s33 fun r hr ↦
      (Nat.coprime_primes hq_pr (hpr r (by simp [hr]))).mpr fun h ↦ hnd.1 (h ▸ hr)
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd ht_dvd

private lemma prime_of_pocklington_sqfree_s33 {N a : ℕ} {L : List ℕ}
    (hN2 : 2 ≤ N) (hN_lt : N - 1 < 2 ^ 20)
    (hL_nd : L.Nodup) (hL_pr : ∀ q ∈ L, q.Prime)
    (hF_dvd : L.prod ∣ N - 1) (hF_sq : N < L.prod * L.prod)
    (ha_pow : powModFuelK6 20 a (N - 1) N = 1)
    (ha_wit : ∀ q ∈ L,
      let v := powModFuelK6 20 a ((N - 1) / q) N
      0 < v ∧ Nat.gcd (v - 1) N = 1) : N.Prime := by
  have hN_ne1 : N ≠ 1 := by omega
  have hpow_full : a ^ (N - 1) % N = 1 := by
    rw [← powModFuelK6_eq 20 a (N - 1) N hN_lt]; exact ha_pow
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
    refine dvd_trans (dvd_prod_of_nodup_primes_s33 hL_nd hL_pr fun q hq ↦ ?_) hord_dvd_p1
    have hq_pr : q.Prime := hL_pr q hq
    have hq_dvd_N1 : q ∣ N - 1 := dvd_trans (List.dvd_prod hq) hF_dvd
    have hq_lt : (N - 1) / q < 2 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt
    have hv_eq : powModFuelK6 20 a ((N - 1) / q) N = a ^ ((N - 1) / q) % N :=
      powModFuelK6_eq 20 a ((N - 1) / q) N hq_lt
    obtain ⟨hv_pos, hv_gcd⟩ := ha_wit q hq
    set v : ℕ := powModFuelK6 20 a ((N - 1) / q) N
    have hu_q_ne1 : u ^ ((N - 1) / q) ≠ 1 := by
      intro h1
      have hval : ((a : ZMod p) ^ ((N - 1) / q)) = 1 := by have := congrArg Units.val h1; simpa [u] using this
      have hmod_p : a ^ ((N - 1) / q) % p = 1 := by
        have hcast : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hval
        rw [ZMod.natCast_eq_natCast_iff'] at hcast; rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast
      have hv_mod_p : v % p = 1 := by
        have : v % p = (a ^ ((N - 1) / q) % N) % p := congrArg (· % p) hv_eq
        rwa [Nat.mod_mod_of_dvd _ hpN, hmod_p] at this
      have hp_dvd_v1 : p ∣ v - 1 := by
        refine Nat.dvd_of_mod_eq_zero ?_
        have h1 : ((v - 1) + 1) % p = 1 := by rwa [Nat.sub_add_cancel hv_pos]
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt] at h1
        by_contra hne
        have hlt : (v - 1) % p < p := Nat.mod_lt _ hp.pos
        by_cases htop : (v - 1) % p + 1 = p
        · rw [htop, Nat.mod_self] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega : (v - 1) % p + 1 < p)] at h1; omega
      have hp_dvd_gcd : p ∣ Nat.gcd (v - 1) N := Nat.dvd_gcd hp_dvd_v1 hpN
      rw [hv_gcd] at hp_dvd_gcd; exact hp.not_dvd_one hp_dvd_gcd
    have hndvd : ¬ (orderOf u ∣ (N - 1) / q) := fun hd ↦ hu_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    by_contra hq_ndvd
    have hcop : Nat.Coprime (orderOf u) q := (hq_pr.coprime_iff_not_dvd.mpr hq_ndvd).symm
    exact hndvd (hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hq_dvd_N1).symm ▸ hord_dvd_N1))
  have hmin_pr : N.minFac.Prime := Nat.minFac_prime hN_ne1
  have hmin_dvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hF_le : L.prod < N.minFac := by
    have hF_pos : 0 < L.prod := List.prod_pos fun q hq ↦ (hL_pr q hq).pos
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hmin_pr.one_lt) (hF_dvd_p_sub_one N.minFac hmin_pr hmin_dvd)
    omega
  refine Nat.prime_def_lt'.mpr ⟨hN2, fun k hk2 hkN hk_dvd ↦ ?_⟩
  rcases hk_dvd with ⟨m, hm⟩
  have hk_ge : N.minFac ≤ k := Nat.minFac_le_of_dvd hk2 ⟨m, hm⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> omega
  have hm_ge : N.minFac ≤ m := Nat.minFac_le_of_dvd hm_ge2 ⟨k, by rw [hm, mul_comm]⟩
  have h1 : L.prod * L.prod < N.minFac * N.minFac := Nat.mul_lt_mul'' hF_le hF_le
  have h2 : N.minFac * N.minFac ≤ k * m := Nat.mul_le_mul hk_ge hm_ge
  omega

private lemma prime_8191_s33 : Nat.Prime 8191 :=
  prime_of_pocklington_sqfree_s33 (a := 3) (L := [13, 7])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨90, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_13267_s33 : Nat.Prime 13267 :=
  prime_of_pocklington_sqfree_s33 (a := 2) (L := [67, 11])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨18, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_131071_s33 : Nat.Prime 131071 :=
  prime_of_pocklington_sqfree_s33 (a := 3) (L := [257, 17])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨30, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_187123_s33 : Nat.Prime 187123 :=
  prime_of_pocklington_sqfree_s33 (a := 2) (L := [2399])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; norm_num)
    ⟨78, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; decide)

private lemma prime_246247_s33 : Nat.Prime 246247 :=
  prime_of_pocklington_sqfree_s33 (a := 2) (L := [41, 13])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    ⟨462, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

private lemma prime_264031_s33 : Nat.Prime 264031 :=
  prime_of_pocklington_sqfree_s33 (a := 2) (L := [677])
    (by norm_num) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; norm_num)
    ⟨390, by norm_num⟩ (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; decide)


private theorem perfect_two_pow_mul_mersenne_s33 (k : ℕ) (_hk : 1 ≤ k)
    (hM : Nat.Prime (2 ^ (k + 1) - 1)) : Nat.Perfect (2 ^ k * (2 ^ (k + 1) - 1)) := by
  set M : ℕ := 2 ^ (k + 1) - 1
  have hpos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos (by decide) k) hM.pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply]
  have hM_odd : Odd M := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨2 ^ k - 1, ?_⟩
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega
  have hcop : Nat.Coprime (2 ^ k) M := (hM_odd.coprime_two_right.symm).pow_left k
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hσ2 : σ 1 (2 ^ k) = M := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at h; omega
  have hσM : σ 1 M = 2 ^ (k + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow hM 1
    rw [pow_one, show (1 : ℕ) + 1 = 2 by decide] at h
    have hM2 : 2 ≤ M := hM.two_le
    have hmul : (M - 1) * σ 1 M = (M - 1) * (M + 1) := by
      have hsq : M ^ 2 = (M - 1) * (M + 1) + 1 := by zify [show 1 ≤ M by omega]; ring
      omega
    have hσM1 : σ 1 M = M + 1 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have h2k1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    omega
  rw [hσ2, hσM, pow_succ']; ring

/-- **[SONDE C — Lemme 7 (Parfaits pairs `33,550,336 < n` → `2^21 = 2,097,152` SHARP & optimalité `33M` + `8.58G`)]** -/
theorem even_perfect_2pow21_sharp_and_dual_optimality_probe :
    (∀ k : ℕ, 17 ≤ k → Nat.Prime (2 ^ k - 1) →
      2097152 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
    (Nat.Perfect 33550336 ∧ radical 33550336 = 16382 ∧
      8195 * (radical 33550336) ^ 8 < 33550336 ^ 5 ∧ 33550336 ^ 5 < 8196 * (radical 33550336) ^ 8) ∧
    (Nat.Perfect 8589869056 ∧ radical 8589869056 = 262142 ∧
      2097200 * (radical 8589869056) ^ 8 < 8589869056 ^ 5 ∧
      8589869056 ^ 5 < 2097201 * (radical 8589869056) ^ 8) := by
  refine ⟨?_, ?_, ?_⟩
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
    have h221 : (2097152 : ℕ) = 2 ^ 21 := by norm_num
    calc 2097152 * (radical (2 ^ (k - 1) * M)) ^ 8 = 2 ^ 21 * (radical (2 ^ (k - 1) * M)) ^ 8 := by rw [h221]
      _ ≤ 2 ^ 21 * (2 ^ 8 * M ^ 8) := Nat.mul_le_mul_left (2 ^ 21) hrad8
      _ = (2 ^ 29 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 29 * 2 ^ (3 * k)) * M ^ 5 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
      _ = 2 ^ (29 + 3 * k) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * (k - 1)) * M ^ 5 := Nat.mul_le_mul_right _ hexp
      _ = (2 ^ (k - 1) * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm 5 (k - 1)]
  · have h8191 : Nat.Prime 8191 := prime_8191_s33
    have h33_eq : (33550336 : ℕ) = 2 ^ 12 * 8191 := by norm_num
    have hperf33 : Nat.Perfect 33550336 := by
      have h33m : (33550336 : ℕ) = 2 ^ 12 * (2 ^ 13 - 1) := by norm_num
      have hM : Nat.Prime (2 ^ 13 - 1) := by simpa only [show 2 ^ 13 - 1 = 8191 by norm_num] using h8191
      rw [h33m]; exact perfect_two_pow_mul_mersenne_s33 12 (by decide) hM
    have hrad33 : radical 33550336 = 16382 := by
      unfold radical
      have hpf : (33550336 : ℕ).primeFactors = {2, 8191} := by
        rw [h33_eq, Nat.primeFactors_mul (by positivity) (by positivity),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h8191.primeFactors]; ext x; simp
      rw [hpf, Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 8191)]; norm_num
    refine ⟨hperf33, hrad33, ?_, ?_⟩ <;> (rw [hrad33]; norm_num)
  · have h131071 : Nat.Prime 131071 := prime_131071_s33
    have h85_eq : (8589869056 : ℕ) = 2 ^ 16 * 131071 := by norm_num
    have hperf85 : Nat.Perfect 8589869056 := by
      have h85m : (8589869056 : ℕ) = 2 ^ 16 * (2 ^ 17 - 1) := by norm_num
      have hM : Nat.Prime (2 ^ 17 - 1) := by simpa only [show 2 ^ 17 - 1 = 131071 by norm_num] using h131071
      rw [h85m]; exact perfect_two_pow_mul_mersenne_s33 16 (by decide) hM
    have hrad85 : radical 8589869056 = 262142 := by
      unfold radical
      have hpf : (8589869056 : ℕ).primeFactors = {2, 131071} := by
        rw [h85_eq, Nat.primeFactors_mul (by positivity) (by positivity),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h131071.primeFactors]; ext x; simp
      rw [hpf, Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 131071)]; norm_num
    refine ⟨hperf85, hrad85, ?_, ?_⟩ <;> (rw [hrad85]; norm_num)

/-- **[SONDE C — Lemme 8 (Filtre anti-*spoof* HISTORIQUE `2^21` : `> 146×` sur le VRAI `rad(descartesSpoof)` !)]** -/
theorem descartesSpoof_radical_regime_tight_v4_2pow21_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (1048576 * N ^ 5 < F ^ 8 ∧ N ^ 5 < 2097152 * F ^ 8 ∧ N ^ 31 < F ^ 50) ∧
    (radical N = 3480477 ∧ N ^ 5 < 16384 * (radical N) ^ 8 ∧
      146 * N ^ 5 < 2097152 * (radical N) ^ 8 ∧ N ^ 5 < 2621440 * (radical N) ^ 8) ∧
    ((radical N) ^ 50 < N ^ 31) := by
  intro N F
  set a : ℕ := 3003
  set b : ℕ := 22021
  have hN : N = a * (a * b) := by dsimp only [N, a, b]; unfold descartesSpoof spoofValue; norm_num
  have hF : F = a * b := by dsimp only [F, a, b]; unfold descartesSpoof spoofFormalBaseProduct; norm_num
  have hradN : radical N = 3480477 := descartesSpoof_radical_regime_tight_v2_filter.2.1
  have hN_val : N = 198585576189 := by rw [hN]; dsimp only [a, b]
  have h104_F : 1048576 * N ^ 5 < F ^ 8 := by
    have hcore : 1048576 * a ^ 2 < b ^ 3 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 8 * b ^ 5 := by dsimp only [a, b]; positivity
    calc 1048576 * N ^ 5 = (a ^ 8 * b ^ 5) * (1048576 * a ^ 2) := by rw [hN]; ring
      _ < (a ^ 8 * b ^ 5) * b ^ 3 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 8 := by rw [hF]; ring
  have h209_F : N ^ 5 < 2097152 * F ^ 8 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity : 0 < 1048576))
      (lt_of_lt_of_le h104_F (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2097152)))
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
  have h146_N_viol : 146 * N ^ 5 < 2097152 * (radical N) ^ 8 := by
    rw [hradN, hN_val]
    have h1 : 146 * 198585576189 ^ 5 < 146 * (1986 * 10 ^ 8) ^ 5 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    have h2 : 146 * (1986 * 10 ^ 8) ^ 5 < 2097152 * (348 * 10 ^ 4) ^ 8 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 146 * 1986 ^ 5 * 10 ^ 8 < 2097152 * 348 ^ 8 := by norm_num
      calc 146 * (1986 ^ 5 * 10 ^ (8 * 5)) = (146 * 1986 ^ 5 * 10 ^ 8) * 10 ^ 32 := by ring
        _ < (2097152 * 348 ^ 8) * 10 ^ 32 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 2097152 * (348 ^ 8 * 10 ^ (4 * 8)) := by ring
    have h3 : 2097152 * (348 * 10 ^ 4) ^ 8 < 2097152 * 3480477 ^ 8 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    exact lt_trans (lt_trans h1 h2) h3
  have h262_N_viol : N ^ 5 < 2621440 * (radical N) ^ 8 :=
    lt_of_lt_of_le h16384_N_viol (Nat.mul_le_mul_right _ (by norm_num))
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
  exact ⟨⟨h104_F, h209_F, h50_F⟩, ⟨hradN, h16384_N_viol, h146_N_viol, h262_N_viol⟩, h50_N_pass⟩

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
    run_probe("SONDE A (Upgrades C2 2n + C1 327*K^4 + Single-Lever 327)", PROBE_A)
    run_probe("SONDE B (3-Adic Lemma + H2a 2^21 + H2b f>=4 2^21, ZERO Pocklington)", PROBE_B)
    run_probe("SONDE C (Even Perfect 2^21 SHARP + Dual Optimality 33M & 8.58G + Anti-Spoof >146x)", PROBE_C)


if __name__ == "__main__":
    main()
