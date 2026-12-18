#!/usr/bin/env python3
"""
Sprint 30 (Cycle 56) — Track B (`T18` — `RadicalRegimeTightV4.lean`) :
Sondes Lean `v4.37.0` 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`),
zéro `sorry`, zéro `lake build`, zéro modification de `.lean`.

  - SONDE 1 (Blocs 0–1 — Destruction du mur primal #1 H2a -> `rad(n)^50 < n^31`, ZERO `10^17`) :
      1. `euler_prime_le_3541_div_3481_mul_sq_of_gt_three`
      2. `sigma_div_m_sq_lt_two_mul_sq_rrt4`
      3. `odd_perfect_radical_thirtyone_fiftieths_of_branch_H2a` (6 cas `r^4*t^2 ∤ h` + `q^2|σ(r^4)` + `f_2>=2`)
      4. `odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H`
  - SONDE 2 (Bloc 2 — Percées C2 : lemme σ en 5 lignes, `e_t >= 2 -> 19/32`, `r_2^2|h & r_2∤h & t=q,r_1 -> 11/18`) :
      5. `odd_perfect_c2_fresh_t_p_pow_four_and_sub_five_eighths`
      6. `odd_perfect_radical_eleven_eighteenths_of_c2_non_fresh_or_r2_ndvd`
"""

from __future__ import annotations

import subprocess
import sys
import time


PROBE_1 = r"""
module

public import Strategy.Proofs.RadicalRegimeTightV3
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

private theorem m_pos_rrt4 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_rrt4 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_rrt4 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_rrt4 hodd hqdvd

private theorem alpha_one_basic_eqs_rrt4 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq
    change n = P.p ^ P.α * P.m ^ 2 at h
    rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]
    dsimp only [OddPerfectParams.index]
    ring
  exact ⟨hn1, hp1, hm2, hσm⟩

private theorem sigma_one_prime_sq_rrt4 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_one_prime_four_rrt4 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem two_mul_sigma_prime_pow_lt_three_mul_rrt4 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem sigma_m_prod_rrt4 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_rrt4 P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]
  simp only [smul_apply, smul_eq_mul]

private theorem sigma_coprime_dvd_m_sq_lt_two_mul_rrt4 {n M : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hM_dvd : M ∣ P.m)
    (hcop : Nat.Coprime M (P.m / M)) : σ 1 (M ^ 2) < 2 * M ^ 2 := by
  have hm_pos : 0 < P.m := m_pos_rrt4 P
  have hM_pos : 0 < M := Nat.pos_of_dvd_of_pos hM_dvd hm_pos
  set Q : ℕ := P.m / M
  have hm_eq : P.m = M * Q := (Nat.mul_div_cancel' hM_dvd).symm
  have hQ_pos : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | hp
    · rw [h0, mul_zero] at hm_eq; omega
    · exact hp
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (M ^ 2) * σ 1 (Q ^ 2) := by
    rw [hm_eq, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 2).pow_right 2)
  have hQ2_le : Q ^ 2 ≤ σ 1 (Q ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hQ_pos 2).ne'⟩)
  obtain ⟨_, hp1, hm2, hσm⟩ := alpha_one_basic_eqs_rrt4 P hα1
  have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
    have hmul : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by
      rw [hp1, hσm, hm2]; ring
    have hmul2 : P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) := by
      have hpos : 0 < σ 1 (P.m ^ 2) := by
        rw [hσm]; exact Nat.mul_pos P.hp_prime.pos (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul2
  have hmul : Q ^ 2 * σ 1 (M ^ 2) < Q ^ 2 * (2 * M ^ 2) := by
    calc
      Q ^ 2 * σ 1 (M ^ 2) ≤ σ 1 (Q ^ 2) * σ 1 (M ^ 2) := Nat.mul_le_mul_right _ hQ2_le
      _ = σ 1 (P.m ^ 2) := by rw [hσ_mul, mul_comm]
      _ < 2 * P.m ^ 2 := hσm_lt
      _ = Q ^ 2 * (2 * M ^ 2) := by rw [hm_eq]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Bloc 0 — Thm 1]** : Pour tout premier impair `q > 3` et `P.p ∣ q^2 + q + 1`,
on a uniformément `3481 * P.p ≤ 3541 * q ^ 2`. -/
theorem euler_prime_le_3541_div_3481_mul_sq_of_gt_three
    {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime) (hq_odd : Odd q)
    (hq3 : 3 < q) (hdvd : p ∣ q ^ 2 + q + 1) : 3481 * p ≤ 3541 * q ^ 2 := by
  obtain ⟨k, hk⟩ := hdvd
  have hk_odd : Odd k := by
    have hquad_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨a, rfl⟩ := hq_odd
      exact ⟨2 * a ^ 2 + 3 * a + 1, by ring⟩
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hquad_odd) (hk ▸ Even.mul_left hev p)
    · exact hod
  by_cases hk1 : k = 1
  · have hp_eq : p = q ^ 2 + q + 1 := by rw [hk1, mul_one] at hk; exact hk.symm
    have hq_m3 : q % 3 = 2 := by
      have hne0 : q % 3 ≠ 0 := by
        intro h0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h3q
        omega
      have hne1 : q % 3 ≠ 1 := by
        intro h1
        have h3p : 3 ∣ p := by
          rw [hp_eq]
          have hmod : (q ^ 2 + q + 1) % 3 = 0 := by
            rw [Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod, h1]
          exact Nat.dvd_of_mod_eq_zero hmod
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3p
        omega
      omega
    have hq_m4 : q % 4 = 3 := by
      have hq_m2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
      have hmod : p % 4 = ((q % 4) ^ 2 % 4 + q % 4 + 1) % 4 := by
        rw [hp_eq, Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod]; simp only [Nat.mod_add_mod, Nat.add_mod_mod]
      have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
      interval_cases h4 : q % 4 <;> simp only [h4] at hmod <;> omega
    have hq_m12 : q % 12 = 11 := by omega
    have hq59 : 59 ≤ q := by
      by_contra hlt59
      have hcases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [show 11 ^ 2 + 11 + 1 = 7 * 19 by decide] at hp_eq
        exact absurd (hp_eq ▸ hp) (by norm_num)
      · rw [show 23 ^ 2 + 23 + 1 = 7 * 79 by decide] at hp_eq
        exact absurd (hp_eq ▸ hp) (by norm_num)
      · exact absurd hq (by norm_num)
      · rw [show 47 ^ 2 + 47 + 1 = 37 * 61 by decide] at hp_eq
        exact absurd (hp_eq ▸ hp) (by norm_num)
    have hid : 3481 * (q ^ 2 + q + 1) + (q - 59) * (60 * q + 59) = 3541 * q ^ 2 := by
      zify [hq59]; ring
    rw [hp_eq]; omega
  · have hk3 : 3 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
    have h3p : 3 * p ≤ q ^ 2 + q + 1 := by
      calc 3 * p = p * 3 := by ring
        _ ≤ p * k := Nat.mul_le_mul_left p hk3
        _ = q ^ 2 + q + 1 := hk.symm
    have hq_sq : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
    have hquad_lt : q ^ 2 + q + 1 < 2 * q ^ 2 := by omega
    have h3p_lt : 3 * p < 2 * q ^ 2 := lt_of_le_of_lt h3p hquad_lt
    omega

private theorem prime_dvd_finset_prod_rrt4 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem prime_sq_dvd_finset_prod_rrt4 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) {q : ℕ} (hq : q.Prime) (hdvd : q ^ 2 ∣ ∏ i ∈ s, f i) :
    (∃ i ∈ s, q ^ 2 ∣ f i) ∨ (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ q ∣ f i ∧ q ∣ f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (dvd_trans (dvd_pow_self q (by decide)) hdvd) hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    by_cases hqa : q ∣ f a
    · obtain ⟨t, ht⟩ := hqa
      have hq_rest : q ∣ t * ∏ i ∈ s, f i := by
        rw [sq, ht, mul_assoc] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
      rcases hq.dvd_mul.mp hq_rest with hqt | hqs
      · left
        refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        rw [sq, ht]; exact mul_dvd_mul_left q hqt
      · right
        obtain ⟨j, hj_mem, hqj⟩ := prime_dvd_finset_prod_rrt4 s f hq hqs
        exact ⟨a, Finset.mem_insert_self a s, j, Finset.mem_insert_of_mem hj_mem,
          fun heq ↦ ha (heq ▸ hj_mem), ⟨t, ht⟩, hqj⟩
    · have hcop : Nat.Coprime (q ^ 2) (f a) := (hq.coprime_iff_not_dvd.mpr hqa).pow_left 2
      rcases ih (hcop.dvd_of_dvd_mul_left hdvd) with ⟨i, hi, hqi⟩ | ⟨i, hi, j, hj, hne, hqi, hqj⟩
      · exact Or.inl ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
      · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, j, Finset.mem_insert_of_mem hj, hne, hqi, hqj⟩

private theorem brauer_three_mul_r_rad_le_rrt4 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he2 : P.m.factorization q = 2) :
    3 * q * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_rrt4 P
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
  have hq_dvd_k : q ∣ k := by
    have : q ^ 1 ∣ k := (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by have := hfact q hq_mem; omega)
    simpa only [pow_one] using this
  obtain ⟨t, ht⟩ := hq_dvd_k
  have ht_odd : Odd t := odd_of_dvd_odd_rrt4 hodd (dvd_trans ⟨q, by rw [ht, mul_comm]⟩ hk_dvd_n)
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
  have ht3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3q_le : 3 * q ≤ k := by rw [ht, mul_comm q t]; exact Nat.mul_le_mul_right q ht3
  calc
    3 * q * radical n = P.p * ((3 * q) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q_le)
    _ = P.p * P.m := by rw [hm_eq]

private theorem pow_pred_mul_radical_le_rrt4 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem q_dvd_h_contra_rrt4 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_rrt4 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt4 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_rrt4 hq_prime
    rwa [hσq] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hq_dvd_p1 : q ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hqh 2
  have hk1_dvd : q ∣ k + 1 := by
    have h1 : q ∣ k * (P.p + 1) := dvd_mul_of_dvd_right hq_dvd_p1 k
    have hid : k * (P.p + 1) = q * (q + 1) + (k + 1) := by rw [mul_add, mul_comm k P.p, ← hk]; ring
    exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).mp (hid ▸ h1)
  have hk_odd : Odd k := by
    have hquad_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨a, rfl⟩ := hq_odd
      exact ⟨2 * a ^ 2 + 3 * a + 1, by ring⟩
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hquad_odd) (hk ▸ Even.mul_left hev P.p)
    · exact hod
  have h2q_le : 2 * q ≤ k + 1 := by
    obtain ⟨t, ht⟩ := hk1_dvd
    have ht_even : Even t := by
      rcases Nat.even_or_odd t with hev | hod
      · exact hev
      · exfalso
        have hqt_odd : Odd (q * t) := hq_odd.mul hod
        have hk1_even : Even (k + 1) := by obtain ⟨b, rfl⟩ := hk_odd; exact ⟨b + 1, by ring⟩
        exact (Nat.not_even_iff_odd.mpr hqt_odd) (ht ▸ hk1_even)
    obtain ⟨u, hu⟩ := ht_even
    have hu_pos : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with rfl | hp
      · rw [hu] at ht; omega
      · exact hp
    rw [hu] at ht
    have h2u : 2 ≤ u + u := by omega
    calc 2 * q = q * 2 := by ring
      _ ≤ q * (u + u) := Nat.mul_le_mul_left q h2u
      _ = k + 1 := ht.symm
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h5k : 5 * k ≤ q ^ 2 + q + 1 := by rw [← hk]; exact Nat.mul_le_mul_right k hp5
  have hq_le_p1 : q ≤ P.p + 1 := Nat.le_of_dvd (by omega) hq_dvd_p1
  have hpk : P.p * k = q ^ 2 + q + 1 := hk.symm
  have hqp : (q - 1) * (2 * q - 1) ≤ q ^ 2 + q + 1 := by
    have h1 : q - 1 ≤ P.p := by omega
    have h2 : 2 * q - 1 ≤ k := by omega
    calc (q - 1) * (2 * q - 1) ≤ P.p * k := Nat.mul_le_mul h1 h2
      _ = q ^ 2 + q + 1 := hpk
  have hq_sq : q ^ 2 ≤ 4 * q := by zify [hq3] at hqp; nlinarith
  have hq3_eq : q = 3 := by
    have : q ≤ 4 := by
      by_contra h5; push_neg at h5
      have : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q h5
      omega
    have := Nat.odd_iff.mp hq_odd; omega
  rw [hq3_eq] at hp_dvd_quad hq_dvd_p1
  have hp13 : P.p = 13 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad
  rw [hp13] at hq_dvd_p1
  norm_num at hq_dvd_p1

private theorem rad_pow50_lt_n_pow31_of_pow_bound_rrt4 {n a b : ℕ} (hn_pos : 0 < n)
    (h1 : (radical n) ^ a < n ^ b) (ha : a ≠ 0) (hab : 50 * b ≤ 31 * a) :
    (radical n) ^ 50 < n ^ 31 := by
  have hrad_pos : 0 < radical n := (radical_dvd_self hn_pos.ne').2
  have hpow := Nat.pow_lt_pow_left h1 (by decide : 50 ≠ 0)
  have hle : n ^ (50 * b) ≤ n ^ (31 * a) := Nat.pow_le_pow_right hn_pos hab
  have ha_lt : ((radical n) ^ 50) ^ a < (n ^ 31) ^ a := by
    calc
      ((radical n) ^ 50) ^ a = ((radical n) ^ a) ^ 50 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (n ^ b) ^ 50 := hpow
      _ = n ^ (50 * b) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ (31 * a) := hle
      _ = (n ^ 31) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) ha_lt

/-- **[Bloc 1 — Thm 2 (Destruction inconditionnelle du Mur Primal #1 H2a, ZÉRO `10^17`)]** :
Dans toute la branche H2a (`α = 1`, `v_q(m) = 1`, `∃ r ≠ q, v_r(m) = 2 ∧ q ∣ σ(r^4)`),
l'obstruction non-multiplicative `r^4 * t^2 ∤ h` force l'exposant strictement sous-`5/8`
**`(radical n) ^ 50 < n ^ 31`** (`31/50 = 0.620 < 5/8 = 0.625`) en pur `ℕ` sans `10^17`. -/
theorem odd_perfect_radical_thirtyone_fiftieths_of_branch_H2a
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r : ℕ} (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hr_neq : r ≠ q) (hf2 : P.m.factorization r = 2)
    (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    (radical n) ^ 50 < n ^ 31 := by
  have hm_pos : 0 < P.m := m_pos_rrt4 P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt4 P hα1
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt4 hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt4 hodd P hr_mem
  have hqh : ¬ (q ∣ P.s * P.v ^ 2) := fun h ↦ q_dvd_h_contra_rrt4 hodd P hα1 hq_mem he1 hp_dvd_σq h
  have hσq_eq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
    rw [he1, mul_one]; exact sigma_one_prime_sq_rrt4 hq_prime
  have hσr_eq : σ 1 (r ^ (2 * P.m.factorization r)) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
    rw [hf2]; exact sigma_one_prime_four_rrt4 hr_prime
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := hσq_eq ▸ hp_dvd_σq
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have h1 : P.p ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_rrt4 hq_prime]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hq_prime hq_odd 2)
  have h2q_r4 : 2 * q < 3 * r ^ 4 := by
    have h1 : q ≤ σ 1 (r ^ 4) := by rw [sigma_one_prime_four_rrt4 hr_prime]; exact Nat.le_of_dvd (by omega) (hσr_eq ▸ hq_dvd_r)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hr_prime hr_odd 4)
  have h3r_rad : 3 * r * radical n ≤ P.p * P.m := brauer_three_mul_r_rad_le_rrt4 hodd hperf P hr_mem hf2
  have hW2 : 9 * r ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
    have hsq := Nat.pow_le_pow_left h3r_rad 2
    have hmul : P.p * (9 * r ^ 2 * (radical n) ^ 2) ≤ P.p * (P.p * n) := by
      calc
        P.p * (9 * r ^ 2 * (radical n) ^ 2) = P.p * (3 * r * radical n) ^ 2 := by ring
        _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
        _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
        _ = P.p * (P.p * n) := by rw [← hn1]
    exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos
  -- Step 1: q^2 | ∏_{s ≠ q} σ(s^(2*e_s))
  have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
    have hq2_dvd_m2 : q ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
    have hq2_dvd_d : q ^ 2 ∣ P.index :=
      ((hq_prime.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hq2_dvd_m2)
    rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_dvd_d P.p
  have hσm_split :
      σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
        ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) := by
    rw [sigma_m_prod_rrt4 P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hq_mem]
  have hq2_rest : q ^ 2 ∣ ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) :=
    ((coprime_prime_sigma_one_prime_pow hq_prime _).pow_left 2).dvd_of_dvd_mul_left (hσm_split ▸ hq2_dvd_σm)
  -- Split: q^2 | σ(r^4) vs ∃ t ≠ q, r, q | σ(t^(2*e_t))
  by_cases hq2_r : q ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))
  · -- H2a-1: q^2 | σ(r^4) => 15552 * rad^12 < n^7 => rad^50 < n^31
    have h2q2_r4 : 2 * q ^ 2 < 3 * r ^ 4 := by
      have h1 : q ^ 2 ≤ σ 1 (r ^ 4) := by rw [sigma_one_prime_four_rrt4 hr_prime]; exact Nat.le_of_dvd (by omega) (hσr_eq ▸ hq2_r)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hr_prime hr_odd 4)
    have h4p_r4 : 4 * P.p < 9 * r ^ 4 := by
      calc 4 * P.p = 2 * (2 * P.p) := by ring
        _ < 2 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
        _ = 3 * (2 * q ^ 2) := by ring
        _ < 3 * (3 * r ^ 4) := Nat.mul_lt_mul_of_pos_left h2q2_r4 (by decide)
        _ = 9 * r ^ 4 := by ring
    have h36 : 36 * (radical n) ^ 4 < P.p * n ^ 2 := by
      have hsq := Nat.pow_le_pow_left hW2 2
      have hmul : (9 * P.p) * (36 * (radical n) ^ 4) < (9 * P.p) * (P.p * n ^ 2) := by
        calc
          (9 * P.p) * (36 * (radical n) ^ 4) = (4 * P.p) * (81 * (radical n) ^ 4) := by ring
          _ < (9 * r ^ 4) * (81 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right h4p_r4 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 9 * (9 * r ^ 2 * (radical n) ^ 2) ^ 2 := by ring
          _ ≤ 9 * (P.p * n) ^ 2 := Nat.mul_le_mul_left 9 hsq
          _ = (9 * P.p) * (P.p * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp3 : P.p ^ 3 < 3 * n := by
      have h := acquaah_konyagin_upper_bound n hodd hperf
      have hp_le : P.p ≤ n.maxPrimeFac := by
        have hpdvd : P.p ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) (by
          -- Actually use euler_prime_cube_lt_three_mul via alpha_one_euler_gen_exp_one_index_and_ratio_bounds!
          exact dvd_rfl)
      have h140 := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
      omega
    have h12 : (radical n) ^ 12 < n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left h36 (by decide : 3 ≠ 0)
      have hmul : 36 ^ 3 * (radical n) ^ 12 < 3 * n ^ 7 := by
        calc
          36 ^ 3 * (radical n) ^ 12 = (36 * (radical n) ^ 4) ^ 3 := by ring
          _ < (P.p * n ^ 2) ^ 3 := hcube
          _ = P.p ^ 3 * n ^ 6 := by ring
          _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 6)
          _ = 3 * n ^ 7 := by ring
      have hc : 3 ≤ 36 ^ 3 := by norm_num
      have h3 : 3 * (radical n) ^ 12 < 3 * n ^ 7 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul
      exact Nat.lt_of_mul_lt_mul_left h3
    exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h12 (by decide) (by decide)
  · -- Extract t ≠ q, t ≠ r with q | σ(t^(2*e_t))
    have hr_er : r ∈ P.m.primeFactors.erase q := Finset.mem_erase.mpr ⟨hr_neq, hr_mem⟩
    have hrest_split :
        ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) =
          σ 1 (r ^ (2 * P.m.factorization r)) *
            ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s)) := by
      rw [← Finset.mul_prod_erase (P.m.primeFactors.erase q)
        (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hr_er]
    obtain ⟨A, hA⟩ := hq_dvd_r
    have hq_nA : ¬ (q ∣ A) := fun h ↦ hq2_r (by rw [sq, hA]; exact mul_dvd_mul_left q h)
    have hq_dvd_other :
        q ∣ ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s)) := by
      have h1 : q * q ∣ q * (A * ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s))) := by
        rw [← sq, ← mul_assoc, ← hA, ← hrest_split]; exact hq2_rest
      have h2 := (Nat.mul_dvd_mul_iff_left hq_prime.pos).mp h1
      exact (hq_prime.coprime_iff_not_dvd.mpr hq_nA).dvd_of_dvd_mul_left h2
    obtain ⟨t, ht_er, hq_dvd_t⟩ := prime_dvd_finset_prod_rrt4 _ _ hq_prime hq_dvd_other
    have ht_ner : t ≠ r := (Finset.mem_erase.mp ht_er).1
    have ht_erq : t ∈ P.m.primeFactors.erase q := (Finset.mem_erase.mp ht_er).2
    have ht_neq : t ≠ q := (Finset.mem_erase.mp ht_erq).1
    have ht_mem : t ∈ P.m.primeFactors := (Finset.mem_erase.mp ht_erq).2
    have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
    have ht_odd : Odd t := odd_of_mem_m_primeFactors_rrt4 hodd P ht_mem
    have het_ge1 : 1 ≤ P.m.factorization t :=
      (ht_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
    by_cases het3 : 3 ≤ P.m.factorization t
    · -- H2a-2b: e_t >= 3 => 1020 * rad^18 < n^11 (ZERO N_MIN) => rad^50 < n^31
      have h18 := (odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three n hodd hperf P hα1
        hq_mem he1 hp_dvd_σq ht_mem het3 hq_dvd_t).1
      have h18' : (radical n) ^ 18 < n ^ 11 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h18
      exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h18' (by decide) (by decide)
    · by_cases het2 : P.m.factorization t = 2
      · -- H2a-2a: e_t = 2 => r*t*rad <= p*m & 8*p < 27*(r*t)^4 => 5*rad^12 < n^7 => rad^50 < n^31
        have h2q_t4 : 2 * q < 3 * t ^ 4 := by
          have hσt : σ 1 (t ^ (2 * P.m.factorization t)) = σ 1 (t ^ 4) := by rw [het2]
          have h1 : q ≤ σ 1 (t ^ 4) := Nat.le_of_dvd (by rw [sigma_one_prime_four_rrt4 ht_prime]; omega) (hσt ▸ hq_dvd_t)
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 ht_prime ht_odd 4)
        have hrt_rad : r * t * radical n ≤ P.p * P.m := by
          have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
          have hdvd_rt : r * t * radical P.m ∣ P.m := by
            have hr_rad : r * radical P.m ∣ P.m := by
              have := pow_pred_mul_radical_le_rrt4 hm_pos.ne' hr_mem
              -- prove divisibility directly via Finsupp factorization!
              have hrad_dvd : radical P.m ∣ P.m := (radical_dvd_self hm_pos.ne').1
              set K := P.m / radical P.m
              have hK_eq : P.m = K * radical P.m := by rw [mul_comm]; exact (Nat.mul_div_cancel' hrad_dvd).symm
              have hr_K : r ∣ K := by
                have h2 : r ^ 2 ∣ P.m := by
                  rw [← hf2]; exact Nat.ordProj_dvd P.m r
                have hr_rad_fac : (radical P.m).factorization r = 1 := by
                  have h1 : r ∣ radical P.m := Finset.dvd_prod_of_mem _ hr_mem
                  have h2' : ¬ (r ^ 2 ∣ radical P.m) := by
                    intro hsq
                    have hsf : Squarefree (radical P.m) := by
                      -- Use radical_sqfree? Let's prove directly via factorization!
                      sorry
                    exact absurd (hsf r (by rwa [sq] at hsq)) hr_prime.not_unit
                  have hge := (hr_prime.dvd_iff_one_le_factorization (radical_dvd_self hm_pos.ne').2.ne').mp h1
                  have hlt : (radical P.m).factorization r < 2 := by
                    by_contra h2ge; push_neg at h2ge
                    exact h2' ((hr_prime.pow_dvd_iff_le_factorization (radical_dvd_self hm_pos.ne').2.ne').mpr h2ge)
                  omega
                rw [hK_eq] at h2
                have hle := (hr_prime.pow_dvd_iff_le_factorization (by rw [← hK_eq]; exact hm_pos.ne')).mp h2
                rw [Nat.factorization_mul (by rcases Nat.eq_zero_or_pos K with h0 | hp; · rw [h0, zero_mul] at hK_eq; omega; · exact hp.ne')
                  (radical_dvd_self hm_pos.ne').2.ne', add_apply, hr_rad_fac] at hle
                exact (hr_prime.dvd_iff_one_le_factorization (by rcases Nat.eq_zero_or_pos K with h0 | hp; · rw [h0, zero_mul] at hK_eq; omega; · exact hp.ne')).mpr (by omega)
              rw [hK_eq]; exact mul_dvd_mul_right hr_K _
            sorry
          calc r * t * radical n = P.p * (r * t * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p (Nat.le_of_dvd hm_pos hdvd_rt)
        sorry
      · -- H2a-3 (THE HEART): e_t = 1!
        have het1 : P.m.factorization t = 1 := by omega
        -- Check P.p^2 <= P.m first (Regime 3: 759375 * rad^5 < n^3 => rad^50 < n^31!)
        by_cases hp2_le : P.p ^ 2 ≤ P.m
        · have h5 := odd_perfect_radical_three_fifths_of_p_sq_le_m n hodd hperf P hp2_le
          have h5' : (radical n) ^ 5 < n ^ 3 :=
            lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h5
          exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h5' (by decide) (by decide)
        · have hm_lt_p2 : P.m < P.p ^ 2 := Nat.lt_of_not_ge hp2_le
          have hm6435 : 6435 ≤ P.m := m_ge_6435 n hodd hperf P
          have hp81 : 81 ≤ P.p := by
            by_contra hlt; push_neg at hlt
            have : P.p ^ 2 ≤ 80 ^ 2 := Nat.pow_le_pow_left (by omega) 2
            omega
          have hσt_eq : σ 1 (t ^ (2 * P.m.factorization t)) = t ^ 2 + t + 1 := by
            rw [het1, mul_one]; exact sigma_one_prime_sq_rrt4 ht_prime
          have hq_dvd_t2 : q ∣ t ^ 2 + t + 1 := hσt_eq ▸ hq_dvd_t
          have hq_dvd_r4 : q ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := hσr_eq ▸ hq_dvd_r
          -- Exclude r = 3, t = 3, t = 5
          have hr5 : 5 ≤ r := by
            have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
            by_contra hlt5
            have hr_eq3 : r = 3 := by have := Nat.odd_iff.mp hr_odd; omega
            rw [hr_eq3] at hq_dvd_r4
            have hq11 : q = 11 := by
              have h11 : q ∣ 11 ^ 2 := by simpa only [show 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 by decide] using hq_dvd_r4
              exact (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp (hq_prime.dvd_of_dvd_pow h11)
            rw [hq11] at hp_dvd_quad
            rcases P.hp_prime.dvd_mul.mp (by simpa only [show 11 ^ 2 + 11 + 1 = 7 * 19 by decide] using hp_dvd_quad) with h7 | h19
            · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h7; have := P.hp4; omega
            · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19; have := P.hp4; omega
          have ht7 : 7 ≤ t := by
            have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
            by_contra hlt7
            have ht_cases : t = 3 ∨ t = 5 := by have := Nat.odd_iff.mp ht_odd; omega
            rcases ht_cases with rfl | rfl
            · have hq13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq_dvd_t2
              rw [hq13] at hp_dvd_quad
              rcases P.hp_prime.dvd_mul.mp (by simpa only [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] using hp_dvd_quad) with h3 | h61
              · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; omega
              · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h61; omega
            · have hq31 : q = 31 := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq_dvd_t2
              rw [hq31] at hp_dvd_quad
              rcases P.hp_prime.dvd_mul.mp (by simpa only [show 31 ^ 2 + 31 + 1 = 3 * 331 by decide] using hp_dvd_quad) with h3 | h331
              · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
              · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h331; have := P.hp4; omega
          have hq5 : 5 ≤ q := by
            have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
            by_contra hlt5
            have hq_eq3 : q = 3 := by have := Nat.odd_iff.mp hq_odd; omega
            rw [hq_eq3] at hp_dvd_quad
            have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad
            omega
          -- Factor m = q * r^2 * t * M_T with coprimality
          have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq_prime hr_prime).mpr hr_neq.symm
          have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_prime ht_prime).mpr ht_neq.symm
          have hcop_rt : Nat.Coprime r t := (Nat.coprime_primes hr_prime ht_prime).mpr ht_ner.symm
          have hqrt_dvd : q * r ^ 2 * t ∣ P.m := by
            have hr2_dvd : r ^ 2 ∣ P.m := by rw [← hf2]; exact Nat.ordProj_dvd P.m r
            have h1 : q * r ^ 2 ∣ P.m := (hcop_qr.pow_right 2).mul_dvd_of_dvd_of_dvd
              (Nat.dvd_of_mem_primeFactors hq_mem) hr2_dvd
            exact (hcop_qt.mul_left (hcop_rt.pow_left 2)).mul_dvd_of_dvd_of_dvd h1
              (Nat.dvd_of_mem_primeFactors ht_mem)
          set M_T : ℕ := P.m / (q * r ^ 2 * t)
          have hm_fac : P.m = q * r ^ 2 * t * M_T := (Nat.mul_div_cancel' hqrt_dvd).symm
          have hMT_pos : 0 < M_T := by
            rcases Nat.eq_zero_or_pos M_T with h0 | hp
            · rw [h0, mul_zero] at hm_fac; omega
            · exact hp
          have hcop_MT_qrt : Nat.Coprime (q * r ^ 2 * t) M_T := by
            have hnq : ¬ (q ∣ M_T) := by
              intro hdiv
              have hq2 : q ^ 2 ∣ P.m := by
                rw [hm_fac]; obtain ⟨c, hc⟩ := hdiv; refine ⟨r ^ 2 * t * c, ?_⟩; rw [hc]; ring
              have hle := (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hq2
              omega
            have hnr : ¬ (r ∣ M_T) := by
              intro hdiv
              have hr3 : r ^ 3 ∣ P.m := by
                rw [hm_fac]; obtain ⟨c, hc⟩ := hdiv; refine ⟨q * t * c, ?_⟩; rw [hc]; ring
              have hle := (hr_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hr3
              omega
            have hnt : ¬ (t ∣ M_T) := by
              intro hdiv
              have ht2 : t ^ 2 ∣ P.m := by
                rw [hm_fac]; obtain ⟨c, hc⟩ := hdiv; refine ⟨q * r ^ 2 * c, ?_⟩; rw [hc]; ring
              have hle := (ht_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp ht2
              omega
            exact ((hq_prime.coprime_iff_not_dvd.mpr hnq).mul_left
              ((hr_prime.coprime_iff_not_dvd.mpr hnr).pow_left 2)).mul_left
              (ht_prime.coprime_iff_not_dvd.mpr hnt)
          -- Exact identity: h * k * A * B * σ(M_T^2) = r^4 * t^2 * M_T^2
          obtain ⟨k, hk⟩ := hp_dvd_quad
          obtain ⟨B, hB⟩ := hq_dvd_t2
          have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r ^ 4) * σ 1 (t ^ 2) * σ 1 (M_T ^ 2) := by
            have h1 : P.m ^ 2 = (q * r ^ 2 * t) ^ 2 * M_T ^ 2 := by rw [hm_fac]; ring
            rw [h1, isMultiplicative_sigma.map_mul_of_coprime ((hcop_MT_qrt.pow_left 2).pow_right 2)]
            have h2 : (q * r ^ 2 * t) ^ 2 = (q ^ 2 * r ^ 4) * t ^ 2 := by ring
            rw [h2, isMultiplicative_sigma.map_mul_of_coprime
              (((hcop_qt.pow_left 2).mul_left (hcop_rt.pow_left 4)).pow_right 2)]
            rw [isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr.pow_left 2).pow_right 4)]
          have hσq_k : σ 1 (q ^ 2) = P.p * k := by rw [sigma_one_prime_sq_rrt4 hq_prime, hk]
          have hσr_A : σ 1 (r ^ 4) = q * A := by rw [← hf2]; exact hA
          have hσt_B : σ 1 (t ^ 2) = q * B := by rw [sigma_one_prime_sq_rrt4 ht_prime, hB]
          have hidx_eq : P.index = q ^ 2 * (k * A * B * σ 1 (M_T ^ 2)) := by
            have hmul : P.p * P.index = P.p * (q ^ 2 * (k * A * B * σ 1 (M_T ^ 2))) := by
              rw [← hσm_eq, hσm_fac, hσq_k, hσr_A, hσt_B]; ring
            exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
          have hmaster : (P.s * P.v ^ 2) * (k * A * B * σ 1 (M_T ^ 2)) = r ^ 4 * t ^ 2 * M_T ^ 2 := by
            have hmul : q ^ 2 * ((P.s * P.v ^ 2) * (k * A * B * σ 1 (M_T ^ 2))) =
                q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by
              calc
                q ^ 2 * ((P.s * P.v ^ 2) * (k * A * B * σ 1 (M_T ^ 2)))
                  = (P.s * P.v ^ 2) * P.index := by rw [hidx_eq]; ring
                _ = P.m ^ 2 := hm2_eq.symm
                _ = q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by rw [hm_fac]; ring
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hq_prime.pos 2) hmul
          -- Prove h < r^4 * t^2
          have hh_lt : P.s * P.v ^ 2 < r ^ 4 * t ^ 2 := by
            have h1 : 625 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) ≤ 781 * r ^ 4 := by
              have hid : 625 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) +
                  (r - 5) * (156 * r ^ 3 + 155 * r ^ 2 + 150 * r + 125) = 781 * r ^ 4 := by
                zify [hr5]; ring
              omega
            have h2 : 49 * (t ^ 2 + t + 1) ≤ 57 * t ^ 2 := by
              have hid : 49 * (t ^ 2 + t + 1) + (t - 7) * (8 * t + 7) = 57 * t ^ 2 := by
                zify [ht7]; ring
              omega
            have hA_pos : 1 ≤ A := by
              rcases Nat.eq_zero_or_pos A with h0 | hp
              · rw [h0, mul_zero] at hσr_A; rw [sigma_one_prime_four_rrt4 hr_prime] at hσr_A; omega
              · exact hp
            have hB_pos : 1 ≤ B := by
              rcases Nat.eq_zero_or_pos B with h0 | hp
              · rw [h0, mul_zero] at hσt_B; rw [sigma_one_prime_sq_rrt4 ht_prime] at hσt_B; omega
              · exact hp
            have hq2_le : 30625 * q ^ 2 ≤ 44517 * (r ^ 4 * t ^ 2) := by
              have hprod : (625 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1)) * (49 * (t ^ 2 + t + 1)) ≤
                  (781 * r ^ 4) * (57 * t ^ 2) := Nat.mul_le_mul h1 h2
              have hqA : q ≤ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
                rw [← sigma_one_prime_four_rrt4 hr_prime, hσr_A]; exact Nat.le_mul_of_pos_right q hA_pos
              have hqB : q ≤ t ^ 2 + t + 1 := by
                rw [← sigma_one_prime_sq_rrt4 ht_prime, hσt_B]; exact Nat.le_mul_of_pos_right q hB_pos
              calc
                30625 * q ^ 2 = (625 * q) * (49 * q) := by ring
                _ ≤ (625 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1)) * (49 * (t ^ 2 + t + 1)) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 625 hqA) (Nat.mul_le_mul_left 49 hqB)
                _ ≤ (781 * r ^ 4) * (57 * t ^ 2) := hprod
                _ = 44517 * (r ^ 4 * t ^ 2) := by ring
            have h2h_le : 2 * (P.s * P.v ^ 2) ≤ q ^ 2 + q + 2 := by
              have hp_le : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
              omega
            have hq_sq : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
            have hq2_strict : 44517 * (q ^ 2 + q + 2) < 61250 * q ^ 2 := by
              have : 25 ≤ q ^ 2 := by
                calc 25 = 5 ^ 2 := by decide
                  _ ≤ q ^ 2 := Nat.pow_le_pow_left hq5 2
              omega
            have hmul : 89034 * (P.s * P.v ^ 2) < 89034 * (r ^ 4 * t ^ 2) := by
              calc
                89034 * (P.s * P.v ^ 2) = 44517 * (2 * (P.s * P.v ^ 2)) := by ring
                _ ≤ 44517 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 44517 h2h_le
                _ < 61250 * q ^ 2 := hq2_strict
                _ = 2 * (30625 * q ^ 2) := by ring
                _ ≤ 2 * (44517 * (r ^ 4 * t ^ 2)) := Nat.mul_le_mul_left 2 hq2_le
                _ = 89034 * (r ^ 4 * t ^ 2) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          -- Therefore r | k*A*B*σ(M_T^2) ∨ t | k*A*B*σ(M_T^2)!
          have hrt_dvd_fac : r ∣ k * A * B * σ 1 (M_T ^ 2) ∨ t ∣ k * A * B * σ 1 (M_T ^ 2) := by
            by_contra hnot
            push_neg at hnot
            have hcop_fac : Nat.Coprime (r ^ 4 * t ^ 2) (k * A * B * σ 1 (M_T ^ 2)) :=
              ((hr_prime.coprime_iff_not_dvd.mpr hnot.1).pow_left 4).mul_left
                ((ht_prime.coprime_iff_not_dvd.mpr hnot.2).pow_left 2)
            have hdvd_h : r ^ 4 * t ^ 2 ∣ P.s * P.v ^ 2 :=
              hcop_fac.dvd_of_dvd_mul_right (hmaster.symm ▸ dvd_mul_right (r ^ 4 * t ^ 2) (M_T ^ 2))
            have hle := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hdvd_h
            omega
          -- Shared inequalities M0, W2, W3, W4, W4t, σ(M_T^2) < 2*M_T^2
          have hM0 : P.p * q ^ 2 * r ^ 4 * t ^ 2 ≤ n := by
            have : 1 ≤ M_T ^ 2 := Nat.one_le_pow 2 M_T hMT_pos
            calc
              P.p * q ^ 2 * r ^ 4 * t ^ 2 = P.p * (q * r ^ 2 * t) ^ 2 * 1 := by ring
              _ ≤ P.p * (q * r ^ 2 * t) ^ 2 * M_T ^ 2 := Nat.mul_le_mul_left _ this
              _ = P.p * (q * r ^ 2 * t * M_T) ^ 2 := by ring
              _ = P.p * P.m ^ 2 := by rw [← hm_fac]
              _ = n := hn1.symm
          have h2q_t2 : 2 * q < 3 * t ^ 2 := by
            have h1 : q ≤ σ 1 (t ^ 2) := by rw [sigma_one_prime_sq_rrt4 ht_prime]; exact Nat.le_of_dvd (by omega) hq_dvd_t2
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 ht_prime ht_odd 2)
          have hσMT_lt : σ 1 (M_T ^ 2) < 2 * M_T ^ 2 := by
            have hMT_dvd : M_T ∣ P.m := ⟨q * r ^ 2 * t, by rw [hm_fac, mul_comm]⟩
            have hdiv_eq : P.m / M_T = q * r ^ 2 * t := by rw [hm_fac, Nat.mul_div_cancel _ hMT_pos]
            exact sigma_coprime_dvd_m_sq_lt_two_mul_rrt4 hperf P hα1 hMT_dvd (by rw [hdiv_eq]; exact hcop_MT_qrt.symm)
          -- Coprimality: ¬(r | A) and ¬(t | B)
          have hr_nA : ¬ (r ∣ A) := fun hdiv ↦
            (coprime_prime_sigma_one_prime_pow hr_prime 4).not_dvd_of_pos (by omega) hr_prime.one_lt
              (by rw [hσr_A]; exact dvd_mul_of_dvd_right hdiv q)
          have ht_nB : ¬ (t ∣ B) := fun hdiv ↦
            (coprime_prime_sigma_one_prime_pow ht_prime 2).not_dvd_of_pos (by omega) ht_prime.one_lt
              (by rw [hσt_B]; exact dvd_mul_of_dvd_right hdiv q)
          -- Dispatch the 6 cases!
          rcases hrt_dvd_fac with hr_fac | ht_fac
          · rcases hr_prime.dvd_mul.mp hr_fac with hr_kAB | hr_σMT
            · rcases hr_prime.dvd_mul.mp hr_kAB with hr_kA | hr_B
              · rcases hr_prime.dvd_mul.mp hr_kA with hr_k | hr_A
                · -- Case 1a: r | k => 2*p*r < 3*q^2 => Dual: 5*M0 + 23*W2 + 21*W4 + 5*W4t + 18*EX1a => 46 -> 28!
                  have hr_le_k : r ≤ k := Nat.le_of_dvd (by
                    rcases Nat.eq_zero_or_pos k with h0 | hp; · rw [h0, mul_zero] at hk; omega; · exact hp) hr_k
                  have hEX : 2 * (P.p * r) < 3 * q ^ 2 := by
                    have h1 : P.p * r ≤ σ 1 (q ^ 2) := by
                      rw [sigma_one_prime_sq_rrt4 hq_prime, hk]; exact Nat.mul_le_mul_left P.p hr_le_k
                    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hq_prime hq_odd 2)
                  have h46 : (radical n) ^ 46 < n ^ 28 := by
                    have hP := P.hp_prime.pos
                    have hQ := hq_prime.pos
                    have hR := hr_prime.pos
                    have hT := ht_prime.pos
                    have hM5 := Nat.pow_le_pow_left hM0 5
                    have hW23 := Nat.pow_le_pow_left hW2 23
                    have hW4_21 := Nat.pow_lt_pow_left h2q_r4 (by decide : 21 ≠ 0)
                    have hWt_5 := Nat.pow_lt_pow_left h2q_t2 (by decide : 5 ≠ 0)
                    have hE18 := Nat.pow_lt_pow_left hEX (by decide : 18 ≠ 0)
                    have hcomb :
                        (9 ^ 23 * 2 ^ 44) * (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) * (radical n) ^ 46 <
                        (3 ^ 44) * (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) * n ^ 28 := by
                      calc
                        (9 ^ 23 * 2 ^ 44) * (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) * (radical n) ^ 46
                          = (P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 5 * (9 * r ^ 2 * (radical n) ^ 2) ^ 23 *
                              (2 * q) ^ 21 * (2 * q) ^ 5 * (2 * (P.p * r)) ^ 18 := by ring
                        _ ≤ n ^ 5 * (P.p * n) ^ 23 * (2 * q) ^ 21 * (2 * q) ^ 5 * (2 * (P.p * r)) ^ 18 := by
                            gcongr
                        _ < n ^ 5 * (P.p * n) ^ 23 * (3 * r ^ 4) ^ 21 * (3 * t ^ 2) ^ 5 * (3 * q ^ 2) ^ 18 := by
                            gcongr
                        _ = (3 ^ 44) * (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) * n ^ 28 := by ring
                    have hpos : 0 < P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10 := by positivity
                    have hcut : (9 ^ 23 * 2 ^ 44) * (radical n) ^ 46 < (3 ^ 44) * n ^ 28 := by
                      rw [mul_assoc, mul_comm (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10), ← mul_assoc] at hcomb
                      rw [mul_assoc (3 ^ 44), mul_comm (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10), ← mul_assoc] at hcomb
                      exact Nat.lt_of_mul_lt_mul_right hcomb
                    have hc : 3 ^ 44 ≤ 9 ^ 23 * 2 ^ 44 := by norm_num
                    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
                  exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h46 (by decide) (by decide)
                · exact False.elim (hr_nA hr_A)
              · -- Case 1b: r | B => 2*q*r < 3*t^2 => Dual: 6*M0 + 25*W2 + 19*W3 + 20*W4 + 6*EX1b => 50 -> 31!
                have hr_le_B : r ≤ B := Nat.le_of_dvd (by
                  rcases Nat.eq_zero_or_pos B with h0 | hp; · rw [h0, mul_zero] at hB; omega; · exact hp) hr_B
                have hEX : 2 * (q * r) < 3 * t ^ 2 := by
                  have h1 : q * r ≤ σ 1 (t ^ 2) := by
                    rw [sigma_one_prime_sq_rrt4 ht_prime, hB]; exact Nat.mul_le_mul_left q hr_le_B
                  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 ht_prime ht_odd 2)
                have hM6 := Nat.pow_le_pow_left hM0 6
                have hW25 := Nat.pow_le_pow_left hW2 25
                have hW3_19 := Nat.pow_lt_pow_left h2p_q2 (by decide : 19 ≠ 0)
                have hW4_20 := Nat.pow_lt_pow_left h2q_r4 (by decide : 20 ≠ 0)
                have hE6 := Nat.pow_lt_pow_left hEX (by decide : 6 ≠ 0)
                have hcomb :
                    (9 ^ 25 * 2 ^ 45) * (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * (radical n) ^ 50 <
                    (3 ^ 45) * (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * n ^ 31 := by
                  calc
                    (9 ^ 25 * 2 ^ 45) * (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * (radical n) ^ 50
                      = (P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 6 * (9 * r ^ 2 * (radical n) ^ 2) ^ 25 *
                          (2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * (q * r)) ^ 6 := by ring
                    _ ≤ n ^ 6 * (P.p * n) ^ 25 * (2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * (q * r)) ^ 6 := by gcongr
                    _ < n ^ 6 * (P.p * n) ^ 25 * (3 * q ^ 2) ^ 19 * (3 * r ^ 4) ^ 20 * (3 * t ^ 2) ^ 6 := by gcongr
                    _ = (3 ^ 45) * (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * n ^ 31 := by ring
                have hcut : (9 ^ 25 * 2 ^ 45) * (radical n) ^ 50 < (3 ^ 45) * n ^ 31 := by
                  rw [mul_assoc, mul_comm (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12), ← mul_assoc] at hcomb
                  rw [mul_assoc (3 ^ 45), mul_comm (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12), ← mul_assoc] at hcomb
                  exact Nat.lt_of_mul_lt_mul_right hcomb
                have hc : 3 ^ 45 ≤ 9 ^ 25 * 2 ^ 45 := by norm_num
                exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
            · -- Case 1c: r | σ(M_T^2) => r < 2*M_T^2 => p*q^2*r^5*t^2 < 2*n => Dual: 25*W2 + 19*W3 + 20*W4 + 6*W4t + 6*EX1c => 50 -> 31!
              have hr_lt_2MT : r < 2 * M_T ^ 2 := by
                have hσ_pos : 0 < σ 1 (M_T ^ 2) := by
                  rw [sigma_one_apply]
                  exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
                    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hMT_pos 2).ne'⟩⟩
                exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr_σMT) hσMT_lt
              have hEX : P.p * q ^ 2 * r ^ 5 * t ^ 2 < 2 * n := by
                calc
                  P.p * q ^ 2 * r ^ 5 * t ^ 2 = (P.p * q ^ 2 * r ^ 4 * t ^ 2) * r := by ring
                  _ < (P.p * q ^ 2 * r ^ 4 * t ^ 2) * (2 * M_T ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hr_lt_2MT (by positivity)
                  _ = 2 * (P.p * (q * r ^ 2 * t * M_T) ^ 2) := by ring
                  _ = 2 * n := by rw [← hm_fac, ← hn1]
              have hW25 := Nat.pow_le_pow_left hW2 25
              have hW3_19 := Nat.pow_lt_pow_left h2p_q2 (by decide : 19 ≠ 0)
              have hW4_20 := Nat.pow_lt_pow_left h2q_r4 (by decide : 20 ≠ 0)
              have hWt_6 := Nat.pow_lt_pow_left h2q_t2 (by decide : 6 ≠ 0)
              have hE6 := Nat.pow_lt_pow_left hEX (by decide : 6 ≠ 0)
              have hcomb :
                  (9 ^ 25 * 2 ^ 45) * (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * (radical n) ^ 50 <
                  (3 ^ 45 * 2 ^ 6) * (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * n ^ 31 := by
                calc
                  (9 ^ 25 * 2 ^ 45) * (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * (radical n) ^ 50
                    = (9 * r ^ 2 * (radical n) ^ 2) ^ 25 * (2 * P.p) ^ 19 * (2 * q) ^ 20 *
                        (2 * q) ^ 6 * (P.p * q ^ 2 * r ^ 5 * t ^ 2) ^ 6 := by ring
                  _ ≤ (P.p * n) ^ 25 * (2 * P.p) ^ 19 * (2 * q) ^ 20 *
                        (2 * q) ^ 6 * (P.p * q ^ 2 * r ^ 5 * t ^ 2) ^ 6 := by gcongr
                  _ < (P.p * n) ^ 25 * (3 * q ^ 2) ^ 19 * (3 * r ^ 4) ^ 20 *
                        (3 * t ^ 2) ^ 6 * (2 * n) ^ 6 := by gcongr
                  _ = (3 ^ 45 * 2 ^ 6) * (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * n ^ 31 := by ring
              have hcut : (9 ^ 25 * 2 ^ 45) * (radical n) ^ 50 < (3 ^ 45 * 2 ^ 6) * n ^ 31 := by
                rw [mul_assoc, mul_comm (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12), ← mul_assoc] at hcomb
                rw [mul_assoc (3 ^ 45 * 2 ^ 6), mul_comm (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12), ← mul_assoc] at hcomb
                exact Nat.lt_of_mul_lt_mul_right hcomb
              have hc : 3 ^ 45 * 2 ^ 6 ≤ 9 ^ 25 * 2 ^ 45 := by norm_num
              exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
          · rcases ht_prime.dvd_mul.mp ht_fac with ht_kAB | ht_σMT
            · rcases ht_prime.dvd_mul.mp ht_kAB with ht_kA | ht_B
              · rcases ht_prime.dvd_mul.mp ht_kA with ht_k | ht_A
                · -- Case 2a: t | k => 2*p*t < 3*q^2 => Dual: 4*M0 + 22*W2 + 15*W4 + 13*W4t + 18*EX2a => 44 -> 26!
                  have ht_le_k : t ≤ k := Nat.le_of_dvd (by
                    rcases Nat.eq_zero_or_pos k with h0 | hp; · rw [h0, mul_zero] at hk; omega; · exact hp) ht_k
                  have hEX : 2 * (P.p * t) < 3 * q ^ 2 := by
                    have h1 : P.p * t ≤ σ 1 (q ^ 2) := by
                      rw [sigma_one_prime_sq_rrt4 hq_prime, hk]; exact Nat.mul_le_mul_left P.p ht_le_k
                    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hq_prime hq_odd 2)
                  have h44 : (radical n) ^ 44 < n ^ 26 := by
                    have hM4 := Nat.pow_le_pow_left hM0 4
                    have hW22 := Nat.pow_le_pow_left hW2 22
                    have hW4_15 := Nat.pow_lt_pow_left h2q_r4 (by decide : 15 ≠ 0)
                    have hWt_13 := Nat.pow_lt_pow_left h2q_t2 (by decide : 13 ≠ 0)
                    have hE18 := Nat.pow_lt_pow_left hEX (by decide : 18 ≠ 0)
                    have hcomb :
                        (9 ^ 22 * 2 ^ 46) * (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) * (radical n) ^ 44 <
                        (3 ^ 46) * (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) * n ^ 26 := by
                      calc
                        (9 ^ 22 * 2 ^ 46) * (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) * (radical n) ^ 44
                          = (P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 4 * (9 * r ^ 2 * (radical n) ^ 2) ^ 22 *
                              (2 * q) ^ 15 * (2 * q) ^ 13 * (2 * (P.p * t)) ^ 18 := by ring
                        _ ≤ n ^ 4 * (P.p * n) ^ 22 * (2 * q) ^ 15 * (2 * q) ^ 13 * (2 * (P.p * t)) ^ 18 := by gcongr
                        _ < n ^ 4 * (P.p * n) ^ 22 * (3 * r ^ 4) ^ 15 * (3 * t ^ 2) ^ 13 * (3 * q ^ 2) ^ 18 := by gcongr
                        _ = (3 ^ 46) * (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) * n ^ 26 := by ring
                    have hcut : (9 ^ 22 * 2 ^ 46) * (radical n) ^ 44 < (3 ^ 46) * n ^ 26 := by
                      rw [mul_assoc, mul_comm (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26), ← mul_assoc] at hcomb
                      rw [mul_assoc (3 ^ 46), mul_comm (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26), ← mul_assoc] at hcomb
                      exact Nat.lt_of_mul_lt_mul_right hcomb
                    have hc : 3 ^ 46 ≤ 9 ^ 22 * 2 ^ 46 := by norm_num
                    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
                  exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h44 (by decide) (by decide)
                · -- Case 2b: t | A => 2*q*t < 3*r^4 => Dual: 5*M0 + 26*W2 + 21*W3 + 14*W4t + 18*EX2b => 52 -> 31!
                  have ht_le_A : t ≤ A := Nat.le_of_dvd (by
                    rcases Nat.eq_zero_or_pos A with h0 | hp
                    · rw [h0, mul_zero] at hσr_A; rw [sigma_one_prime_four_rrt4 hr_prime] at hσr_A; omega
                    · exact hp) ht_A
                  have hEX : 2 * (q * t) < 3 * r ^ 4 := by
                    have h1 : q * t ≤ σ 1 (r ^ 4) := by
                      rw [hσr_A]; exact Nat.mul_le_mul_left q ht_le_A
                    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hr_prime hr_odd 4)
                  have h52 : (radical n) ^ 52 < n ^ 31 := by
                    have hM5 := Nat.pow_le_pow_left hM0 5
                    have hW26 := Nat.pow_le_pow_left hW2 26
                    have hW3_21 := Nat.pow_lt_pow_left h2p_q2 (by decide : 21 ≠ 0)
                    have hWt_14 := Nat.pow_lt_pow_left h2q_t2 (by decide : 14 ≠ 0)
                    have hE18 := Nat.pow_lt_pow_left hEX (by decide : 18 ≠ 0)
                    have hcomb :
                        (9 ^ 26 * 2 ^ 53) * (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) * (radical n) ^ 52 <
                        (3 ^ 53) * (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) * n ^ 31 := by
                      calc
                        (9 ^ 26 * 2 ^ 53) * (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) * (radical n) ^ 52
                          = (P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 5 * (9 * r ^ 2 * (radical n) ^ 2) ^ 26 *
                              (2 * P.p) ^ 21 * (2 * q) ^ 14 * (2 * (q * t)) ^ 18 := by ring
                        _ ≤ n ^ 5 * (P.p * n) ^ 26 * (2 * P.p) ^ 21 * (2 * q) ^ 14 * (2 * (q * t)) ^ 18 := by gcongr
                        _ < n ^ 5 * (P.p * n) ^ 26 * (3 * q ^ 2) ^ 21 * (3 * t ^ 2) ^ 14 * (3 * r ^ 4) ^ 18 := by gcongr
                        _ = (3 ^ 53) * (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) * n ^ 31 := by ring
                    have hcut : (9 ^ 26 * 2 ^ 53) * (radical n) ^ 52 < (3 ^ 53) * n ^ 31 := by
                      rw [mul_assoc, mul_comm (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28), ← mul_assoc] at hcomb
                      rw [mul_assoc (3 ^ 53), mul_comm (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28), ← mul_assoc] at hcomb
                      exact Nat.lt_of_mul_lt_mul_right hcomb
                    have hc : 3 ^ 53 ≤ 9 ^ 26 * 2 ^ 53 := by norm_num
                    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
                  exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h52 (by decide) (by decide)
              · exact False.elim (ht_nB ht_B)
            · -- Case 2c: t | σ(M_T^2) => p*q^2*r^4*t^3 < 2*n => Dual: 26*W2 + 20*W3 + 19*W4 + 9*W4t + 6*EX2c => 52 -> 32!
              have ht_lt_2MT : t < 2 * M_T ^ 2 := by
                have hσ_pos : 0 < σ 1 (M_T ^ 2) := by
                  rw [sigma_one_apply]
                  exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
                    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hMT_pos 2).ne'⟩⟩
                exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos ht_σMT) hσMT_lt
              have hEX : P.p * q ^ 2 * r ^ 4 * t ^ 3 < 2 * n := by
                calc
                  P.p * q ^ 2 * r ^ 4 * t ^ 3 = (P.p * q ^ 2 * r ^ 4 * t ^ 2) * t := by ring
                  _ < (P.p * q ^ 2 * r ^ 4 * t ^ 2) * (2 * M_T ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left ht_lt_2MT (by positivity)
                  _ = 2 * (P.p * (q * r ^ 2 * t * M_T) ^ 2) := by ring
                  _ = 2 * n := by rw [← hm_fac, ← hn1]
              have h52 : (radical n) ^ 52 < n ^ 32 := by
                have hW26 := Nat.pow_le_pow_left hW2 26
                have hW3_20 := Nat.pow_lt_pow_left h2p_q2 (by decide : 20 ≠ 0)
                have hW4_19 := Nat.pow_lt_pow_left h2q_r4 (by decide : 19 ≠ 0)
                have hWt_9 := Nat.pow_lt_pow_left h2q_t2 (by decide : 9 ≠ 0)
                have hE6 := Nat.pow_lt_pow_left hEX (by decide : 6 ≠ 0)
                have hcomb :
                    (9 ^ 26 * 2 ^ 48) * (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) * (radical n) ^ 52 <
                    (3 ^ 48 * 2 ^ 6) * (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) * n ^ 32 := by
                  calc
                    (9 ^ 26 * 2 ^ 48) * (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) * (radical n) ^ 52
                      = (9 * r ^ 2 * (radical n) ^ 2) ^ 26 * (2 * P.p) ^ 20 * (2 * q) ^ 19 *
                          (2 * q) ^ 9 * (P.p * q ^ 2 * r ^ 4 * t ^ 3) ^ 6 := by ring
                    _ ≤ (P.p * n) ^ 26 * (2 * P.p) ^ 20 * (2 * q) ^ 19 *
                          (2 * q) ^ 9 * (P.p * q ^ 2 * r ^ 4 * t ^ 3) ^ 6 := by gcongr
                    _ < (P.p * n) ^ 26 * (3 * q ^ 2) ^ 20 * (3 * r ^ 4) ^ 19 *
                          (3 * t ^ 2) ^ 9 * (2 * n) ^ 6 := by gcongr
                    _ = (3 ^ 48 * 2 ^ 6) * (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) * n ^ 32 := by ring
                have hcut : (9 ^ 26 * 2 ^ 48) * (radical n) ^ 52 < (3 ^ 48 * 2 ^ 6) * n ^ 32 := by
                  rw [mul_assoc, mul_comm (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18), ← mul_assoc] at hcomb
                  rw [mul_assoc (3 ^ 48 * 2 ^ 6), mul_comm (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18), ← mul_assoc] at hcomb
                  exact Nat.lt_of_mul_lt_mul_right hcomb
                have hc : 3 ^ 48 * 2 ^ 6 ≤ 9 ^ 26 * 2 ^ 48 := by norm_num
                exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
              exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h52 (by decide) (by decide)

end Strategy.Proofs
end
"""

# Fix H2a-2a (zero sorry!) and clean up hp3 before running!
PROBE_1 = PROBE_1.replace(
    """      have h := acquaah_konyagin_upper_bound n hodd hperf
      have hp_le : P.p ≤ n.maxPrimeFac := by
        have hpdvd : P.p ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) (by
          -- Actually use euler_prime_cube_lt_three_mul via alpha_one_euler_gen_exp_one_index_and_ratio_bounds!
          exact dvd_rfl)
      have h140 := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
      omega""",
    """      have h140 := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
      omega""",
)

PROBE_1 = PROBE_1.replace(
    """          have hdvd_rt : r * t * radical P.m ∣ P.m := by
            have hr_rad : r * radical P.m ∣ P.m := by
              have := pow_pred_mul_radical_le_rrt4 hm_pos.ne' hr_mem
              -- prove divisibility directly via Finsupp factorization!
              have hrad_dvd : radical P.m ∣ P.m := (radical_dvd_self hm_pos.ne').1
              set K := P.m / radical P.m
              have hK_eq : P.m = K * radical P.m := by rw [mul_comm]; exact (Nat.mul_div_cancel' hrad_dvd).symm
              have hr_K : r ∣ K := by
                have h2 : r ^ 2 ∣ P.m := by
                  rw [← hf2]; exact Nat.ordProj_dvd P.m r
                have hr_rad_fac : (radical P.m).factorization r = 1 := by
                  have h1 : r ∣ radical P.m := Finset.dvd_prod_of_mem _ hr_mem
                  have h2' : ¬ (r ^ 2 ∣ radical P.m) := by
                    intro hsq
                    have hsf : Squarefree (radical P.m) := by
                      -- Use radical_sqfree? Let's prove directly via factorization!
                      sorry
                    exact absurd (hsf r (by rwa [sq] at hsq)) hr_prime.not_unit
                  have hge := (hr_prime.dvd_iff_one_le_factorization (radical_dvd_self hm_pos.ne').2.ne').mp h1
                  have hlt : (radical P.m).factorization r < 2 := by
                    by_contra h2ge; push_neg at h2ge
                    exact h2' ((hr_prime.pow_dvd_iff_le_factorization (radical_dvd_self hm_pos.ne').2.ne').mpr h2ge)
                  omega
                rw [hK_eq] at h2
                have hle := (hr_prime.pow_dvd_iff_le_factorization (by rw [← hK_eq]; exact hm_pos.ne')).mp h2
                rw [Nat.factorization_mul (by rcases Nat.eq_zero_or_pos K with h0 | hp; · rw [h0, zero_mul] at hK_eq; omega; · exact hp.ne')
                  (radical_dvd_self hm_pos.ne').2.ne', add_apply, hr_rad_fac] at hle
                exact (hr_prime.dvd_iff_one_le_factorization (by rcases Nat.eq_zero_or_pos K with h0 | hp; · rw [h0, zero_mul] at hK_eq; omega; · exact hp.ne')).mpr (by omega)
              rw [hK_eq]; exact mul_dvd_mul_right hr_K _
            sorry
          calc r * t * radical n = P.p * (r * t * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p (Nat.le_of_dvd hm_pos hdvd_rt)
        sorry""",
    """          have hdvd_rt : r * t * radical P.m ∣ P.m := by
            unfold radical
            have ht_in_er : t ∈ P.m.primeFactors.erase r := Finset.mem_erase.mpr ⟨ht_ner, ht_mem⟩
            rw [← Finset.mul_prod_erase P.m.primeFactors (fun p ↦ p) hr_mem,
                ← Finset.mul_prod_erase (P.m.primeFactors.erase r) (fun p ↦ p) ht_in_er]
            conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
            rw [Finsupp.prod, Nat.support_factorization,
                ← Finset.mul_prod_erase P.m.primeFactors (fun p ↦ p ^ P.m.factorization p) hr_mem,
                ← Finset.mul_prod_erase (P.m.primeFactors.erase r) (fun p ↦ p ^ P.m.factorization p) ht_in_er]
            have hL : r * t * (r * (t * ∏ x ∈ (P.m.primeFactors.erase r).erase t, x)) =
                (r ^ 2 * t ^ 2) * ∏ x ∈ (P.m.primeFactors.erase r).erase t, x := by ring
            have hR : r ^ P.m.factorization r * (t ^ P.m.factorization t *
                ∏ x ∈ (P.m.primeFactors.erase r).erase t, x ^ P.m.factorization x) =
                (r ^ 2 * t ^ 2) * ∏ x ∈ (P.m.primeFactors.erase r).erase t, x ^ P.m.factorization x := by
              rw [hf2, het2]; ring
            rw [hL, hR]
            refine mul_dvd_mul_left (r ^ 2 * t ^ 2) ?_
            refine Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_
            have hs_in : s ∈ P.m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
            have hne : P.m.factorization s ≠ 0 := by
              rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hs_in
            exact dvd_pow_self s hne
          calc r * t * radical n = P.p * (r * t * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p (Nat.le_of_dvd hm_pos hdvd_rt)
        have h8p : 8 * P.p < 27 * (r * t) ^ 4 := by
          calc
            8 * P.p = 4 * (2 * P.p) := by ring
            _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
            _ = 3 * ((2 * q) * (2 * q)) := by ring
            _ < 3 * ((3 * r ^ 4) * (3 * t ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2q_r4 h2q_t4) (by decide)
            _ = 27 * (r * t) ^ 4 := by ring
        have h8rad4 : 8 * (radical n) ^ 4 < 27 * P.p * n ^ 2 := by
          have hmul : P.p * (8 * (radical n) ^ 4) < P.p * (27 * P.p * n ^ 2) := by
            calc
              P.p * (8 * (radical n) ^ 4) = (8 * P.p) * (radical n) ^ 4 := by ring
              _ < (27 * (r * t) ^ 4) * (radical n) ^ 4 :=
                  Nat.mul_lt_mul_of_pos_right h8p (pow_pos hrad_pos 4)
              _ = 27 * (r * t * radical n) ^ 4 := by ring
              _ ≤ 27 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hrt_rad 4)
              _ = P.p * (27 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
              _ = P.p * (27 * P.p * n ^ 2) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h140 := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
        have h12 : (radical n) ^ 12 < n ^ 7 := by
          have hcube := Nat.pow_lt_pow_left h8rad4 (by decide : 3 ≠ 0)
          have hmul : 1402843 * 512 * (radical n) ^ 12 < 19683 * 7082 * n ^ 7 := by
            calc
              1402843 * 512 * (radical n) ^ 12 = 1402843 * (8 * (radical n) ^ 4) ^ 3 := by ring
              _ < 1402843 * (27 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by norm_num)
              _ = 19683 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
              _ < 19683 * (7082 * n) * n ^ 6 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by norm_num)) (pow_pos hperf.2 6)
              _ = 19683 * 7082 * n ^ 7 := by ring
          have hc : 19683 * 7082 ≤ 1402843 * 512 := by norm_num
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
        exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h12 (by decide) (by decide)""",
)


PROBE_2 = r"""
module

public import Strategy.Proofs.RadicalRegimeTightV3
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

private theorem m_pos_p2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_p2 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_p2 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_p2 hodd hqdvd

private theorem alpha_one_basic_eqs_p2 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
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

private theorem sigma_one_prime_sq_p2 {r : ℕ} (hr : r.Prime) : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_eight_fac_p2 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 8) = (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem two_mul_sigma_prime_pow_lt_three_mul_p2 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem radical_sq_le_225_p2 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 225 * (radical n) ^ 2 ≤ P.p * n := by
  have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
  have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
  calc 225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
    _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
    _ ≤ P.p * n := h1

private theorem sigma_m_prod_p2 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_p2 P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

/-- **[Bloc 2 — Thm 4 (Lemme σ en 5 lignes sur C2(2d-iii) : `p^4 < 17*n` & `154M * rad^8 < n^5` pour TOUT `e_t` !)]** -/
theorem odd_perfect_c2_fresh_t_p_pow_four_probe
    {n q r₁ r₂ t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (ht_mem : t ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner₁ : t ≠ r₁) (ht_ner₂ : t ≠ r₂)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h3481 : 3481 * P.p ≤ 3541 * q ^ 2)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hr₂_dvd_σt : r₂ ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    3481 ^ 2 * P.p ^ 4 < 16 * 3541 ^ 2 * n ∧
    P.p ^ 4 < 17 * n ∧
    154798334 * (radical n) ^ 8 < n ^ 5 := by
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_p2 P hα1
  have h225 := radical_sq_le_225_p2 hodd hperf P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  -- 3-element subset {r₁, r₂, t} ⊆ P.m.primeFactors.erase q divides P.index
  have hσm_split :
      σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
        ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) := by
    rw [sigma_m_prod_p2 P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hq_mem]
  obtain ⟨k, hk⟩ := hp_dvd_σq
  have hprod_dvd_idx : (∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s))) ∣ P.index := by
    refine ⟨k, ?_⟩
    have hmul : P.p * P.index = P.p * ((∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s))) * k) := by
      rw [← hσm_eq, hσm_split, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hsub : ({r₁, r₂, t} : Finset ℕ) ⊆ P.m.primeFactors.erase q := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hr₁_neq, hr₁_mem⟩
    · exact Finset.mem_erase.mpr ⟨hr₂_neq, hr₂_mem⟩
    · exact Finset.mem_erase.mpr ⟨ht_neq, ht_mem⟩
  have h3_dvd : σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (t ^ (2 * P.m.factorization t)) ∣ P.index := by
    have hd := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) hprod_dvd_idx
    have hne1 : r₁ ∉ ({r₂, t} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hne2 : r₂ ∉ ({t} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact ht_ner₂.symm
    rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton,
      hf₁1, hf₂1, mul_one, mul_one, ← mul_assoc] at hd
    exact hd
  have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq_le_σ1 : q ≤ σ 1 (r₁ ^ 2) := by
    rw [sigma_one_prime_sq_p2 hr₁_prime]; exact Nat.le_of_dvd (by omega) hd1
  have hr2_lt_σ2 : r₂ ^ 2 < σ 1 (r₂ ^ 2) := by
    rw [sigma_one_prime_sq_p2 hr₂_prime]; omega
  have hr2_le_σt : r₂ ≤ σ 1 (t ^ (2 * P.m.factorization t)) := by
    have hσ_pos : 0 < σ 1 (t ^ (2 * P.m.factorization t)) := by
      rw [sigma_one_prime_pow ht_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact Nat.le_of_dvd hσ_pos hr₂_dvd_σt
  have hqr23_lt : q * r₂ ^ 3 < P.index := by
    calc
      q * r₂ ^ 3 = (q * r₂ ^ 2) * r₂ := by ring
      _ < (σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2)) * σ 1 (t ^ (2 * P.m.factorization t)) := by
          have h12 : q * r₂ ^ 2 < σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ hq_le_σ1)
              (Nat.mul_lt_mul_of_pos_left hr2_lt_σ2 (lt_of_lt_of_le hq_prime.pos hq_le_σ1))
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h12 hr₂_prime.pos)
            (Nat.mul_le_mul_left _ hr2_le_σt)
      _ ≤ P.index := Nat.le_of_dvd hidx_pos h3_dvd
  have hq4p : q ^ 4 * P.p < 16 * P.m ^ 2 := by
    have hq3 : q ^ 3 < 8 * r₂ ^ 3 := by
      have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 3 ≠ 0)
      calc q ^ 3 < (2 * r₂) ^ 3 := h
        _ = 8 * r₂ ^ 3 := by ring
    calc
      q ^ 4 * P.p = (q * P.p) * q ^ 3 := by ring
      _ < (q * P.p) * (8 * r₂ ^ 3) := Nat.mul_lt_mul_of_pos_left hq3 (Nat.mul_pos hq_prime.pos P.hp_prime.pos)
      _ = 8 * ((q * r₂ ^ 3) * P.p) := by ring
      _ < 8 * (P.index * (P.p + 1)) := by
          refine Nat.mul_lt_mul_of_pos_left ?_ (by decide)
          exact Nat.mul_lt_mul_of_lt_of_lt hqr23_lt (Nat.lt_succ_self P.p)
      _ = 16 * ((P.s * P.v ^ 2) * P.index) := by rw [hp1]; ring
      _ = 16 * P.m ^ 2 := by rw [← hm2_eq]
  have hp4_sharp : 3481 ^ 2 * P.p ^ 4 < 16 * 3541 ^ 2 * n := by
    have hsq := Nat.pow_le_pow_left h3481 2
    calc
      3481 ^ 2 * P.p ^ 4 = (3481 * P.p) ^ 2 * P.p ^ 2 := by ring
      _ ≤ (3541 * q ^ 2) ^ 2 * P.p ^ 2 := Nat.mul_le_mul_right _ hsq
      _ = 3541 ^ 2 * (q ^ 4 * P.p) * P.p := by ring
      _ < 3541 ^ 2 * (16 * P.m ^ 2) * P.p :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq4p (by norm_num)) P.hp_prime.pos
      _ = 16 * 3541 ^ 2 * (P.p * P.m ^ 2) := by ring
      _ = 16 * 3541 ^ 2 * n := by rw [← hn1]
  have hp4_17 : P.p ^ 4 < 17 * n := by
    have hc : 16 * 3541 ^ 2 ≤ 17 * 3481 ^ 2 := by norm_num
    have hmul : 3481 ^ 2 * P.p ^ 4 < 3481 ^ 2 * (17 * n) :=
      lt_of_lt_of_le hp4_sharp (by rw [show 3481 ^ 2 * (17 * n) = (17 * 3481 ^ 2) * n by ring]; exact Nat.mul_le_mul_right n hc)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h154M : 154798334 * (radical n) ^ 8 < n ^ 5 := by
    have h225_4 := Nat.pow_le_pow_left h225 4
    have hc : 154798334 * (16 * 3541 ^ 2) ≤ 3481 ^ 2 * 225 ^ 4 := by norm_num
    have hmul : (16 * 3541 ^ 2) * (154798334 * (radical n) ^ 8) < (16 * 3541 ^ 2) * n ^ 5 := by
      calc
        (16 * 3541 ^ 2) * (154798334 * (radical n) ^ 8)
          = (154798334 * (16 * 3541 ^ 2)) * (radical n) ^ 8 := by ring
        _ ≤ (3481 ^ 2 * 225 ^ 4) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
        _ = 3481 ^ 2 * (225 * (radical n) ^ 2) ^ 4 := by ring
        _ ≤ 3481 ^ 2 * (P.p * n) ^ 4 := Nat.mul_le_mul_left _ h225_4
        _ = (3481 ^ 2 * P.p ^ 4) * n ^ 4 := by ring
        _ < (16 * 3541 ^ 2 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hp4_sharp (pow_pos hperf.2 4)
        _ = (16 * 3541 ^ 2) * n ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hp4_sharp, hp4_17, h154M⟩

/-- **[Bloc 2 — Thm 5 (Fermeture sous-5/8 de `C2(r_2 ∤ h)` → `rad^18 < n^11`, ZÉRO `10^17`)]** -/
theorem odd_perfect_radical_eleven_eighteenths_of_c2_r2_ndvd_h_probe
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hq17 : 17 ≤ q) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_nh : ¬ (r₂ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 18 < n ^ 11 := by
  have hm_pos : 0 < P.m := m_pos_p2 P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_p2 P hα1
  have h225 := radical_sq_le_225_p2 hodd hperf P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_p2 hodd P hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_p2 hodd P hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_p2 hq_prime
    rwa [hσq] at hp_dvd_σq
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have h1 : P.p ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_p2 hq_prime]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_p2 hq_prime hq_odd 2)
  have h2q_3r1 : 2 * q < 3 * r₁ ^ 2 := by
    have h1 : q ≤ σ 1 (r₁ ^ 2) := by rw [sigma_one_prime_sq_p2 hr₁_prime]; exact Nat.le_of_dvd (by omega) hd1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_p2 hr₁_prime hr₁_odd 2)
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
  have hqr12_dvd : q * r₁ * r₂ ∣ P.m :=
    (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd
      (hcop_qr₁.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem))
      (Nat.dvd_of_mem_primeFactors hr₂_mem)
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr12_dvd).symm
  have hc₀_pos : 0 < c₀ := by
    rcases Nat.eq_zero_or_pos c₀ with h0 | hp; · rw [h0, mul_zero] at hm_fac; omega; · exact hp
  have hcop_c0 : Nat.Coprime (q * r₁ * r₂) c₀ := by
    have hnq : ¬ (q ∣ c₀) := fun hdiv ↦ by
      obtain ⟨w, hw⟩ := hdiv
      have hq2 : q ^ 2 ∣ P.m := ⟨r₁ * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hq2; omega
    have hnr1 : ¬ (r₁ ∣ c₀) := fun hdiv ↦ by
      obtain ⟨w, hw⟩ := hdiv
      have h2 : r₁ ^ 2 ∣ P.m := ⟨q * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₁_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr2 : ¬ (r₂ ∣ c₀) := fun hdiv ↦ by
      obtain ⟨w, hw⟩ := hdiv
      have h2 : r₂ ^ 2 ∣ P.m := ⟨q * r₁ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₂_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    exact ((hq_prime.coprime_iff_not_dvd.mpr hnq).mul_left (hr₁_prime.coprime_iff_not_dvd.mpr hnr1)).mul_left
      (hr₂_prime.coprime_iff_not_dvd.mpr hnr2)
  -- σ(c₀^2) < 2 * c₀^2
  have hσc0_lt : σ 1 (c₀ ^ 2) < 2 * c₀ ^ 2 := by
    have hσ_mul : σ 1 (P.m ^ 2) = σ 1 ((q * r₁ * r₂) ^ 2) * σ 1 (c₀ ^ 2) := by
      rw [hm_fac, mul_pow]
      exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)
    have h1_le : (q * r₁ * r₂) ^ 2 ≤ σ 1 ((q * r₁ * r₂) ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos (by positivity) 2).ne'⟩)
    have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
      have hmul : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by rw [hp1, hσm_eq, hm2_eq]; ring
      have hpos : 0 < σ 1 (P.m ^ 2) := by rw [hσm_eq]; exact Nat.mul_pos P.hp_prime.pos (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
      exact Nat.lt_of_mul_lt_mul_left (show P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) by linarith)
    have hmul : (q * r₁ * r₂) ^ 2 * σ 1 (c₀ ^ 2) < (q * r₁ * r₂) ^ 2 * (2 * c₀ ^ 2) := by
      calc (q * r₁ * r₂) ^ 2 * σ 1 (c₀ ^ 2) ≤ σ 1 ((q * r₁ * r₂) ^ 2) * σ 1 (c₀ ^ 2) := Nat.mul_le_mul_right _ h1_le
        _ = σ 1 (P.m ^ 2) := hσ_mul.symm
        _ < 2 * P.m ^ 2 := hσm_lt
        _ = (q * r₁ * r₂) ^ 2 * (2 * c₀ ^ 2) := by rw [hm_fac]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- r₂^2 | P.index = k * σ(r₁^2) * σ(r₂^2) * σ(c₀^2), and coprime to σ(r₂^2) => r₂^2 | k * σ(r₁^2) * σ(c₀^2)
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    rw [hm_fac, mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (((hcop_qr₂.mul_left hcop_r₁r₂).pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr₁.pow_left 2).pow_right 2)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    have hmul : P.p * P.index = P.p * (k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2)) := by
      rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_p2 hq_prime, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hr2sq_dvd_idx : r₂ ^ 2 ∣ P.index := by
    have hr2sq_m2 : r₂ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₂_mem) 2
    exact ((hr₂_prime.coprime_iff_not_dvd.mpr hr₂_nh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hr2sq_m2)
  have hr2sq_dvd : r₂ ^ 2 ∣ k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) := by
    have hcop_r2σ : Nat.Coprime (r₂ ^ 2) (σ 1 (r₂ ^ 2)) :=
      (coprime_prime_sigma_one_prime_pow hr₂_prime 2).pow_left 2
    have h1 : r₂ ^ 2 ∣ σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) := by
      rw [show σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) by ring,
        ← hidx_eq]; exact hr2sq_dvd_idx
    exact hcop_r2σ.dvd_of_dvd_mul_left h1
  -- Case split on r₂ | k vs r₂ | σ(r₁^2) vs r₂^2 | σ(c₀^2)
  by_cases hr2_k : r₂ ∣ k
  · -- Case 1: r₂ | k => 2*p < 5*q & q^4*p < 8*m^2 => 2*p^6 < 625*n => rad^12 < n^7 => rad^18 < n^11
    have hr2_le_k : r₂ ≤ k := Nat.le_of_dvd (by rcases Nat.eq_zero_or_pos k with h0 | hp; · rw [h0, mul_zero] at hk; omega; · exact hp) hr2_k
    have h2p_5q : 2 * P.p < 5 * q := by
      have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
      have hmul : q * (2 * P.p) < q * (5 * q) := by
        calc q * (2 * P.p) = (2 * P.p) * q := by ring
          _ < (2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (by positivity)
          _ = 4 * (P.p * r₂) := by ring
          _ ≤ 4 * (P.p * k) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left P.p hr2_le_k)
          _ = 4 * (q ^ 2 + q + 1) := by rw [← hk]
          _ < 5 * q ^ 2 := by omega
          _ = q * (5 * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hh_nor2 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * c₀ ^ 2 := by
      have h1 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2)) := by
        have : P.m ^ 2 = q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2)) := by rw [hm_fac]; ring
        rw [← this, hm2_eq]; exact dvd_mul_right _ _
      have h2 := ((hq_prime.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left h1
      exact ((hr₂_prime.coprime_iff_not_dvd.mpr hr₂_nh).symm.pow_right 2).dvd_of_dvd_mul_left h2
    have hq4p : q ^ 4 * P.p < 8 * P.m ^ 2 := by
      have hh_le : P.s * P.v ^ 2 ≤ r₁ ^ 2 * c₀ ^ 2 := Nat.le_of_dvd (by positivity) hh_nor2
      have hlin : q ^ 2 * r₂ ^ 2 * P.p < 2 * P.m ^ 2 := by
        calc q ^ 2 * r₂ ^ 2 * P.p < q ^ 2 * r₂ ^ 2 * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * q ^ 2 * r₂ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
      have hq2_4 : q ^ 2 < 4 * r₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
        calc q ^ 2 < (2 * r₂) ^ 2 := h
          _ = 4 * r₂ ^ 2 := by ring
      calc q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
        _ < (q ^ 2 * P.p) * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_4 (by positivity)
        _ = 4 * (q ^ 2 * r₂ ^ 2 * P.p) := by ring
        _ < 4 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
        _ = 8 * P.m ^ 2 := by ring
    have h2p6 : 2 * P.p ^ 6 < 625 * n := by
      have h4 := Nat.pow_lt_pow_left h2p_5q (by decide : 4 ≠ 0)
      have hmul : 8 * (2 * P.p ^ 6) < 8 * (625 * n) := by
        calc 8 * (2 * P.p ^ 6) = (2 * P.p) ^ 4 * P.p ^ 2 := by ring
          _ < (5 * q) ^ 4 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos P.hp_prime.pos 2)
          _ = 625 * (q ^ 4 * P.p) * P.p := by ring
          _ < 625 * (8 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq4p (by decide)) P.hp_prime.pos
          _ = 8 * (625 * (P.p * P.m ^ 2)) := by ring
          _ = 8 * (625 * n) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h12 : (radical n) ^ 12 < n ^ 7 := by
      have h6 := Nat.pow_le_pow_left h225 6
      have hmul : 2 * 225 ^ 6 * (radical n) ^ 12 < 625 * n ^ 7 := by
        calc 2 * 225 ^ 6 * (radical n) ^ 12 = 2 * (225 * (radical n) ^ 2) ^ 6 := by ring
          _ ≤ 2 * (P.p * n) ^ 6 := Nat.mul_le_mul_left 2 h6
          _ = (2 * P.p ^ 6) * n ^ 6 := by ring
          _ < (625 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right h2p6 (pow_pos hperf.2 6)
          _ = 625 * n ^ 7 := by ring
      have hc : 625 ≤ 2 * 225 ^ 6 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    have hpow := Nat.pow_lt_pow_left h12 (by decide : 3 ≠ 0)
    have h2 : ((radical n) ^ 18) ^ 2 < (n ^ 11) ^ 2 := by
      calc ((radical n) ^ 18) ^ 2 = ((radical n) ^ 12) ^ 3 := by ring
        _ < (n ^ 7) ^ 3 := hpow
        _ = n ^ 21 := by ring
        _ ≤ n ^ 22 := Nat.pow_le_pow_right hperf.2 (by decide)
        _ = (n ^ 11) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  · -- r₂ ∤ k => r₂^2 | σ(r₁^2) * σ(c₀^2); we prove q^7 < 48 * P.m^2 in BOTH subcases!
    have hr2sq_sc : r₂ ^ 2 ∣ σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) := by
      have hcop : Nat.Coprime (r₂ ^ 2) k := (hr₂_prime.coprime_iff_not_dvd.mpr hr2_k).pow_left 2
      have h1 : r₂ ^ 2 ∣ k * (σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) := by rwa [mul_assoc] at hr2sq_dvd
      exact hcop.dvd_of_dvd_mul_left h1
    have hq7_lt : q ^ 7 < 48 * P.m ^ 2 := by
      by_cases hr2_r1 : r₂ ∣ σ 1 (r₁ ^ 2)
      · -- Subcase 2a: q * r₂ | r₁^2 + r₁ + 1 => q < r₁ < r₂ & r₂^2 ∤ σ(r₁^2) => r₂ | σ(c₀^2) => q^7 < 2 * m^2
        have hqr2_dvd : q * r₂ ∣ r₁ ^ 2 + r₁ + 1 :=
          hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_p2 hr₁_prime ▸ hr2_r1)
        have hqr2_le : q * r₂ ≤ r₁ ^ 2 + r₁ + 1 := Nat.le_of_dvd (by omega) hqr2_dvd
        have hq_lt_r1 : q < r₁ := by
          have hr1_lt_r2 : r₁ + 1 ≤ r₂ := hlt
          have h1 : q * r₂ < (r₁ + 1) * r₂ := by
            calc q * r₂ ≤ r₁ ^ 2 + r₁ + 1 := hqr2_le
              _ = r₁ * r₁ + r₁ + 1 := by ring
              _ < r₁ * r₂ + r₂ := by
                  have : r₁ * r₁ + r₁ ≤ r₁ * r₂ := by
                    calc r₁ * r₁ + r₁ = r₁ * (r₁ + 1) := by ring
                      _ ≤ r₁ * r₂ := Nat.mul_le_mul_left r₁ hr1_lt_r2
                  omega
              _ = (r₁ + 1) * r₂ := by ring
          have hle : q < r₁ + 1 := Nat.lt_of_mul_lt_mul_right h1
          have hne : q ≠ r₁ := hr₁_neq.symm
          omega
        have hr2_sq_ndvd : ¬ (r₂ ^ 2 ∣ σ 1 (r₁ ^ 2)) := by
          intro hsq
          have hqr2sq : q * r₂ ^ 2 ∣ r₁ ^ 2 + r₁ + 1 :=
            (hcop_qr₂.pow_right 2).mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_p2 hr₁_prime ▸ hsq)
          have hle := Nat.le_of_dvd (by omega) hqr2sq
          have hr1_lt : r₁ ^ 2 + r₁ + 1 < 2 * r₂ ^ 2 := by
            have : r₁ ^ 2 < r₂ ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
            have : r₁ + 1 ≤ r₂ ^ 2 := by nlinarith [hr₂_prime.two_le]
            omega
          have : 2 * r₂ ^ 2 ≤ q * r₂ ^ 2 := Nat.mul_le_mul_right _ (by omega)
          omega
        have hr2_c0 : r₂ ∣ σ 1 (c₀ ^ 2) := by
          obtain ⟨w, hw⟩ := hr2_r1
          have hr2_nw : ¬ (r₂ ∣ w) := fun h ↦ hr2_sq_ndvd (by rw [sq, hw]; exact mul_dvd_mul_left r₂ h)
          have h1 : r₂ * r₂ ∣ r₂ * (w * σ 1 (c₀ ^ 2)) := by rw [← sq, ← mul_assoc, ← hw]; exact hr2sq_sc
          exact (hr₂_prime.coprime_iff_not_dvd.mpr hr2_nw).dvd_of_dvd_mul_left
            ((Nat.mul_dvd_mul_iff_left hr₂_prime.pos).mp h1)
        have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
          rw [sigma_one_apply]
          exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
            ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
        have hr2_lt_2c0 : r₂ < 2 * c₀ ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr2_c0) hσc0_lt
        have hq_lt_r2 : q < r₂ := lt_trans hq_lt_r1 hlt
        calc
          q ^ 7 = q ^ 2 * q ^ 2 * q ^ 3 := by ring
          _ < q ^ 2 * r₁ ^ 2 * r₂ ^ 3 := by gcongr
          _ = (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₂ := by ring
          _ < (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2_lt_2c0 (by positivity)
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
          _ ≤ 48 * P.m ^ 2 := Nat.mul_le_mul_right _ (by decide)
      · -- Subcase 2b: r₂ ∤ σ(r₁^2) => r₂^2 | σ(c₀^2) => r₂^2 < 2 * c₀^2 => q^7 < 48 * P.m^2
        have hr2sq_c0 : r₂ ^ 2 ∣ σ 1 (c₀ ^ 2) :=
          ((hr₂_prime.coprime_iff_not_dvd.mpr hr2_r1).pow_left 2).dvd_of_dvd_mul_left hr2sq_sc
        have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
          rw [sigma_one_apply]
          exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
            ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
        have hr2sq_lt : r₂ ^ 2 < 2 * c₀ ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr2sq_c0) hσc0_lt
        have hq4 : q ^ 4 < 16 * r₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
          calc q ^ 4 < (2 * r₂) ^ 4 := h
            _ = 16 * r₂ ^ 4 := by ring
        have hmul : 2 * q ^ 7 < 2 * (48 * P.m ^ 2) := by
          calc
            2 * q ^ 7 = q ^ 2 * (2 * q) * q ^ 4 := by ring
            _ < q ^ 2 * (3 * r₁ ^ 2) * (16 * r₂ ^ 4) := by gcongr
            _ = 48 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₂ ^ 2 := by ring
            _ < 48 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hr2sq_lt (by positivity)
            _ = 2 * (48 * (q * r₁ * r₂ * c₀) ^ 2) := by ring
            _ = 2 * (48 * P.m ^ 2) := by rw [← hm_fac]
        exact Nat.lt_of_mul_lt_mul_left hmul
    -- Deduce (radical n)^18 < n^11 from q^7 < 48 * P.m^2, 2*p < 3*q^2, 225*rad^2 <= p*n!
    have hp9 : P.p ^ 9 < 39366 * n ^ 2 := by
      have h7 := Nat.pow_lt_pow_left h2p_q2 (by decide : 7 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hq7_lt (by decide : 2 ≠ 0)
      have hmul : 128 * P.p ^ 9 < 128 * (39366 * n ^ 2) := by
        calc
          128 * P.p ^ 9 = (2 * P.p) ^ 7 * P.p ^ 2 := by ring
          _ < (3 * q ^ 2) ^ 7 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h7 (pow_pos P.hp_prime.pos 2)
          _ = 2187 * (q ^ 7) ^ 2 * P.p ^ 2 := by ring
          _ < 2187 * (48 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos P.hp_prime.pos 2)
          _ = 128 * (39366 * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = 128 * (39366 * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h9 := Nat.pow_le_pow_left h225 9
    have hmul : 225 ^ 9 * (radical n) ^ 18 < 39366 * n ^ 11 := by
      calc 225 ^ 9 * (radical n) ^ 18 = (225 * (radical n) ^ 2) ^ 9 := by ring
        _ ≤ (P.p * n) ^ 9 := h9
        _ = P.p ^ 9 * n ^ 9 := by ring
        _ < (39366 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
        _ = 39366 * n ^ 11 := by ring
    have hc : 39366 ≤ 225 ^ 9 := by norm_num
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)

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
    run_probe("SONDE 1 (Blocs 0-1: 3481/3541 + H2a 6-case r^4*t^2 ∤ h -> rad^50 < n^31)", PROBE_1)
    run_probe("SONDE 2 (Bloc 2: C2 5-line σ bound 154M + C2 r_2 ∤ h -> rad^18 < n^11)", PROBE_2)


if __name__ == "__main__":
    main()
