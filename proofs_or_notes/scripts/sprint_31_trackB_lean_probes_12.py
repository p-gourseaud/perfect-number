#!/usr/bin/env python3
"""
Sprint 31 (Cycle 57) — Track B (`T18` — `RadicalRegimeTightV4.lean`) :
Sondes Lean `v4.37.0` 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`),
zéro `sorry`, zéro avertissement, zéro `lake build`, zéro modification de `.lean`.

  - SONDE 1 (Blocs 0–1 — Bornes Euler-Prime `3481/3541`, `49/19`, `361/127` & Destruction H2a -> `rad^50 < n^31`, ZÉRO `10^17`) :
      1. `euler_prime_le_3541_div_3481_mul_sq_of_gt_three`
      2. `euler_prime_mod_three_eq_one_bounds` (`49*p ≤ 19*q^2`, `q ≠ 13 → 19 ≤ q ∧ 361*p ≤ 127*q^2`, `q = 13 → p = 61`)
      3. `odd_perfect_radical_thirtyone_fiftieths_of_branch_H2a` (H2a-1, H2a-2a, H2a-2b + 6 cas `r^4*t^2 ∤ h`)
      4. `odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H`
  - SONDE 2 (Bloc 2 — Fermeture sous-`5/8` de 6/7 sous-branches `C2` [ZÉRO `10^17`] + `1.06B` sur `C2(2d-iii)`) :
      5. `odd_perfect_c2_fresh_t_p_pow_four_and_sub_five_eighths` (`2401*p^4 < 5776*n`, `1,065,356,715*rad^8 < n^5`,
         et `2 ≤ e_t → rad^32 < n^19 ∧ rad^50 < n^31` ZÉRO `10^17` !)
      6. `odd_perfect_radical_sub_five_eighths_of_c2_r2_sq_dvd_h` (`r_2^2 ∣ h → rad^18 < n^11`, ZÉRO `10^17`)
      7. `odd_perfect_radical_sub_five_eighths_of_c2_r2_ndvd_h` (`¬(r_2 ∣ h) → rad^18 < n^11`, ZÉRO `10^17`)
      8. `odd_perfect_radical_sub_five_eighths_of_c2_t_eq_q_or_r1` (`t = q → rad^5 < n^3`, `t = r_1 → rad^18 < n^11`, ZÉRO `10^17`)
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
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m; change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]; dsimp only [OddPerfectParams.index]; ring
  exact ⟨hn1, hp1, hm2, hσm⟩

private theorem sigma_one_prime_sq_rrt4 {r : ℕ} (hr : r.Prime) : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_prime_four_rrt4 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem two_mul_sigma_prime_pow_lt_three_mul_rrt4 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem sigma_m_prod_rrt4 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_rrt4 P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

private theorem sigma_coprime_dvd_m_sq_lt_two_mul_rrt4 {n M : ℕ}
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
    have hmul : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by rw [hp1, hσm, hm2]; ring
    have hpos : 0 < σ 1 (P.m ^ 2) := by
      rw [hσm]; exact Nat.mul_pos P.hp_prime.pos (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
    exact Nat.lt_of_mul_lt_mul_left (show P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) by linarith)
  have hmul : Q ^ 2 * σ 1 (M ^ 2) < Q ^ 2 * (2 * M ^ 2) := by
    calc Q ^ 2 * σ 1 (M ^ 2) ≤ σ 1 (Q ^ 2) * σ 1 (M ^ 2) := Nat.mul_le_mul_right _ hQ2_le
      _ = σ 1 (P.m ^ 2) := by rw [hσ_mul, mul_comm]
      _ < 2 * P.m ^ 2 := hσm_lt
      _ = Q ^ 2 * (2 * M ^ 2) := by rw [hm_eq]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Bloc 0 — Thm 1]** : Pour tout premier impair `q > 3` et premier `p ≡ 1 [4]`
avec `p ∣ q ^ 2 + q + 1`, on a uniformément `3481 * p ≤ 3541 * q ^ 2` (égalité en `q = 59, p = 3541`). -/
theorem euler_prime_le_3541_div_3481_mul_sq_of_gt_three
    {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime) (hq_odd : Odd q)
    (hq3 : 3 < q) (hdvd : p ∣ q ^ 2 + q + 1) : 3481 * p ≤ 3541 * q ^ 2 := by
  obtain ⟨k, hk⟩ := hdvd
  have hk_odd : Odd k := by
    have hquad_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨a, rfl⟩ := hq_odd; exact ⟨2 * a ^ 2 + 3 * a + 1, by ring⟩
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hquad_odd) (hk ▸ Even.mul_left hev p)
    · exact hod
  by_cases hk1 : k = 1
  · have hp_eq : p = q ^ 2 + q + 1 := by rw [hk1, mul_one] at hk; exact hk.symm
    have hq_m3 : q % 3 = 2 := by
      have hne0 : q % 3 ≠ 0 := by
        intro h0
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.dvd_of_mod_eq_zero h0)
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
      have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
      interval_cases h4 : q % 4
      · omega
      · exfalso
        have hmod : (q ^ 2 + q + 1) % 4 = 3 := by
          rw [Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod, h4]
        omega
      · omega
      · rfl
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
    have hq5 : 5 ≤ q := by have := Nat.odd_iff.mp hq_odd; omega
    have hq_sq : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
    have hquad_lt : q ^ 2 + q + 1 < 2 * q ^ 2 := by omega
    have h3p_lt : 3 * p < 2 * q ^ 2 := lt_of_le_of_lt h3p hquad_lt
    linarith

/-- **[Bloc 0 — Thm 2 (Nouveau levier Sprint 31 `q % 3 = 1`)]** : Pour tout premier `q ≡ 1 [3]`
et premier `p ≡ 1 [4]` avec `p ∣ q ^ 2 + q + 1` :
  (1) `3 * p ≤ q ^ 2 + q + 1 ∧ 49 * p ≤ 19 * q ^ 2` ;
  (2) `(q = 13 ∧ p = 61) ∨ (19 ≤ q ∧ 361 * p ≤ 127 * q ^ 2)`. -/
theorem euler_prime_mod_three_eq_one_bounds
    {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime) (hq_m3 : q % 3 = 1)
    (hdvd : p ∣ q ^ 2 + q + 1) :
    (3 * p ≤ q ^ 2 + q + 1 ∧ 49 * p ≤ 19 * q ^ 2) ∧
    ((q = 13 ∧ p = 61) ∨ (19 ≤ q ∧ 361 * p ≤ 127 * q ^ 2)) := by
  have h3_dvd : 3 ∣ q ^ 2 + q + 1 := by
    have hmod : (q ^ 2 + q + 1) % 3 = 0 := by
      rw [Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod, hq_m3]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hp_ne3 : p ≠ 3 := by omega
  have h3p_dvd : 3 * p ∣ q ^ 2 + q + 1 :=
    ((Nat.coprime_primes (by norm_num) hp).mpr hp_ne3.symm).mul_dvd_of_dvd_of_dvd h3_dvd hdvd
  have h3p_le : 3 * p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) h3p_dvd
  have hq7 : 7 ≤ q := by
    have := hq.two_le
    by_contra hlt
    have h4 : q = 4 := by omega
    rw [h4] at hq; exact absurd hq (by norm_num)
  have h49 : 49 * p ≤ 19 * q ^ 2 := by
    have hid : 49 * (q ^ 2 + q + 1) + (q - 7) * (8 * q + 7) = 3 * (19 * q ^ 2) := by
      zify [hq7]; ring
    have hmul : 3 * (49 * p) ≤ 3 * (19 * q ^ 2) := by
      calc 3 * (49 * p) = 49 * (3 * p) := by ring
        _ ≤ 49 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 49 h3p_le
        _ ≤ 3 * (19 * q ^ 2) := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  refine ⟨⟨h3p_le, h49⟩, ?_⟩
  by_cases hq19 : 19 ≤ q
  · right
    have hid : 361 * (q ^ 2 + q + 1) + (q - 19) * (20 * q + 19) = 3 * (127 * q ^ 2) := by
      zify [hq19]; ring
    have hmul : 3 * (361 * p) ≤ 3 * (127 * q ^ 2) := by
      calc 3 * (361 * p) = 361 * (3 * p) := by ring
        _ ≤ 361 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 361 h3p_le
        _ ≤ 3 * (127 * q ^ 2) := by omega
    exact ⟨hq19, Nat.le_of_mul_le_mul_left hmul (by decide)⟩
  · left
    have hq_cases : q = 7 ∨ q = 10 ∨ q = 13 ∨ q = 16 := by omega
    rcases hq_cases with rfl | rfl | rfl | rfl
    · exfalso
      rcases hp.dvd_mul.mp (by simpa only [show 7 ^ 2 + 7 + 1 = 3 * 19 by decide] using hdvd) with h3 | h19
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h19; omega
    · exact False.elim (absurd hq (by norm_num))
    · rcases hp.dvd_mul.mp (by simpa only [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] using hdvd) with h3 | h61
      · exfalso; have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3; omega
      · exact ⟨rfl, (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h61⟩
    · exact False.elim (absurd hq (by norm_num))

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

private theorem brauer_three_mul_r_rad_le_rrt4 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he2 : P.m.factorization q = 2) :
    3 * q * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_rrt4 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set k : ℕ := P.m / radical P.m
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hm_eq; omega
  have hrad_fact : ∀ r : ℕ, (radical P.m).factorization r = if r ∈ P.m.primeFactors then 1 else 0 := by
    intro r; unfold radical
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
  calc 3 * q * radical n = P.p * ((3 * q) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q_le)
    _ = P.p * P.m := by rw [hm_eq]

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
      obtain ⟨a, rfl⟩ := hq_odd; exact ⟨2 * a ^ 2 + 3 * a + 1, by ring⟩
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
    have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hu; rw [hu] at ht; omega
    rw [hu] at ht
    calc 2 * q = q * 2 := by ring
      _ ≤ q * (u + u) := Nat.mul_le_mul_left q (by omega)
      _ = k + 1 := ht.symm
  have hq_le_p1 : q ≤ P.p + 1 := Nat.le_of_dvd (by omega) hq_dvd_p1
  have hqp : (q - 1) * (2 * q - 1) ≤ q ^ 2 + q + 1 := by
    calc (q - 1) * (2 * q - 1) ≤ P.p * k := Nat.mul_le_mul (by omega) (by omega)
      _ = q ^ 2 + q + 1 := hk.symm
  have hq_sq : q ^ 2 ≤ 4 * q := by zify [hq3] at hqp; nlinarith
  have hq3_eq : q = 3 := by
    have : q ≤ 4 := by
      by_contra h5; push Not at h5
      have : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q h5
      omega
    have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_13 : P.p ∣ 13 := by
    have : q ^ 2 + q + 1 = 13 := by rw [hq3_eq]; decide
    rw [← this]; exact ⟨k, hk⟩
  have hp13 : P.p = 13 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_13
  rw [hq3_eq, hp13] at hq_dvd_p1
  norm_num at hq_dvd_p1

private theorem rad_pow50_lt_n_pow31_of_pow_bound_rrt4 {n a b : ℕ} (hn_pos : 0 < n)
    (h1 : (radical n) ^ a < n ^ b) (hab : 50 * b ≤ 31 * a) :
    (radical n) ^ 50 < n ^ 31 := by
  have hpow := Nat.pow_lt_pow_left h1 (by decide : 50 ≠ 0)
  have hle : n ^ (50 * b) ≤ n ^ (31 * a) := Nat.pow_le_pow_right hn_pos hab
  have ha_lt : ((radical n) ^ 50) ^ a < (n ^ 31) ^ a := by
    calc ((radical n) ^ 50) ^ a = ((radical n) ^ a) ^ 50 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (n ^ b) ^ 50 := hpow
      _ = n ^ (50 * b) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ (31 * a) := hle
      _ = (n ^ 31) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) ha_lt

/-- **[Bloc 1 — Thm 3 (Destruction inconditionnelle du Mur Primal #1 H2a, ZÉRO `10^17`)]** :
Dans toute la branche H2a (`α = 1`, `v_q(m) = 1`, `∃ r ≠ q, v_r(m) = 2 ∧ q ∣ σ(r^4)`),
on a `(radical n) ^ 50 < n ^ 31` (`31/50 = 0.620 < 5/8`) sans `10^17`. -/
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
      calc P.p * (9 * r ^ 2 * (radical n) ^ 2) = P.p * (3 * r * radical n) ^ 2 := by ring
        _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
        _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
        _ = P.p * (P.p * n) := by rw [← hn1]
    exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos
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
        calc (9 * P.p) * (36 * (radical n) ^ 4) = (4 * P.p) * (81 * (radical n) ^ 4) := by ring
          _ < (9 * r ^ 4) * (81 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right h4p_r4 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 9 * (9 * r ^ 2 * (radical n) ^ 2) ^ 2 := by ring
          _ ≤ 9 * (P.p * n) ^ 2 := Nat.mul_le_mul_left 9 hsq
          _ = (9 * P.p) * (P.p * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h140 := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
    have hp3 : P.p ^ 3 < 3 * n := by omega
    have h12 : (radical n) ^ 12 < n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left h36 (by decide : 3 ≠ 0)
      have hmul : 36 ^ 3 * (radical n) ^ 12 < 3 * n ^ 7 := by
        calc 36 ^ 3 * (radical n) ^ 12 = (36 * (radical n) ^ 4) ^ 3 := by ring
          _ < (P.p * n ^ 2) ^ 3 := hcube
          _ = P.p ^ 3 * n ^ 6 := by ring
          _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 6)
          _ = 3 * n ^ 7 := by ring
      have hc : 3 ≤ 36 ^ 3 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h12 (by decide)
  · have hr_er : r ∈ P.m.primeFactors.erase q := Finset.mem_erase.mpr ⟨hr_neq, hr_mem⟩
    have hrest_split :
        ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) =
          σ 1 (r ^ (2 * P.m.factorization r)) *
            ∏ s ∈ (P.m.primeFactors.erase q).erase r, σ 1 (s ^ (2 * P.m.factorization s)) := by
      rw [← Finset.mul_prod_erase (P.m.primeFactors.erase q)
        (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hr_er]
    have hq_dvd_r_save : q ∣ σ 1 (r ^ (2 * P.m.factorization r)) := hq_dvd_r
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
    · -- H2a-2b: e_t >= 3 => 1020 * rad^18 < n^11 => rad^50 < n^31
      have h18 := (odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three n hodd hperf P hα1
        hq_mem he1 hp_dvd_σq ht_mem het3 hq_dvd_t).1
      have h18' : (radical n) ^ 18 < n ^ 11 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h18
      exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h18' (by decide)
    · by_cases het2 : P.m.factorization t = 2
      · -- H2a-2a: e_t = 2 => r*t*rad <= p*m & 8*p < 27*(r*t)^4 => rad^12 < n^7 => rad^50 < n^31
        have h2q_t4 : 2 * q < 3 * t ^ 4 := by
          have hσt : σ 1 (t ^ (2 * P.m.factorization t)) = σ 1 (t ^ 4) := by rw [het2]
          have h1 : q ≤ σ 1 (t ^ 4) := Nat.le_of_dvd (by rw [sigma_one_prime_four_rrt4 ht_prime]; omega) (hσt ▸ hq_dvd_t)
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 ht_prime ht_odd 4)
        have hrt_rad : r * t * radical n ≤ P.p * P.m := by
          have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
          have hdvd_rt : r * t * radical P.m ∣ P.m := by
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
            refine mul_dvd_mul_left (r ^ 2 * t ^ 2) (Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_)
            have hs_in : s ∈ P.m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
            have hne : P.m.factorization s ≠ 0 := by
              rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hs_in
            exact dvd_pow_self s hne
          calc r * t * radical n = P.p * (r * t * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p (Nat.le_of_dvd hm_pos hdvd_rt)
        have h8p : 8 * P.p < 27 * (r * t) ^ 4 := by
          calc 8 * P.p = 4 * (2 * P.p) := by ring
            _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
            _ = 3 * ((2 * q) * (2 * q)) := by ring
            _ < 3 * ((3 * r ^ 4) * (3 * t ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2q_r4 h2q_t4) (by decide)
            _ = 27 * (r * t) ^ 4 := by ring
        have h8rad4 : 8 * (radical n) ^ 4 < 27 * P.p * n ^ 2 := by
          have hmul : P.p * (8 * (radical n) ^ 4) < P.p * (27 * P.p * n ^ 2) := by
            calc P.p * (8 * (radical n) ^ 4) = (8 * P.p) * (radical n) ^ 4 := by ring
              _ < (27 * (r * t) ^ 4) * (radical n) ^ 4 := Nat.mul_lt_mul_of_pos_right h8p (pow_pos hrad_pos 4)
              _ = 27 * (r * t * radical n) ^ 4 := by ring
              _ ≤ 27 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hrt_rad 4)
              _ = P.p * (27 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
              _ = P.p * (27 * P.p * n ^ 2) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h140 := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
        have h12 : (radical n) ^ 12 < n ^ 7 := by
          have hcube := Nat.pow_lt_pow_left h8rad4 (by decide : 3 ≠ 0)
          have hmul : 1402843 * 512 * (radical n) ^ 12 < 19683 * 7082 * n ^ 7 := by
            calc 1402843 * 512 * (radical n) ^ 12 = 1402843 * (8 * (radical n) ^ 4) ^ 3 := by ring
              _ < 1402843 * (27 * P.p * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by norm_num)
              _ = 19683 * (1402843 * P.p ^ 3) * n ^ 6 := by ring
              _ < 19683 * (7082 * n) * n ^ 6 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by norm_num)) (pow_pos hperf.2 6)
              _ = 19683 * 7082 * n ^ 7 := by ring
          have hc : 19683 * 7082 ≤ 1402843 * 512 := by norm_num
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
        exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h12 (by decide)
      · -- H2a-3 (THE HEART): e_t = 1!
        have het1 : P.m.factorization t = 1 := by omega
        by_cases hp2_le : P.p ^ 2 ≤ P.m
        · have h5 := odd_perfect_radical_three_fifths_of_p_sq_le_m n hodd hperf P hp2_le
          have h5' : (radical n) ^ 5 < n ^ 3 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h5
          exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h5' (by decide)
        · have hm_lt_p2 : P.m < P.p ^ 2 := Nat.lt_of_not_ge hp2_le
          have hm6435 : 6435 ≤ P.m := m_ge_6435 n hodd hperf P
          have hp81 : 81 ≤ P.p := by
            by_contra hlt; push Not at hlt
            have : P.p ^ 2 ≤ 80 ^ 2 := Nat.pow_le_pow_left (by omega) 2
            omega
          have hσt_eq : σ 1 (t ^ (2 * P.m.factorization t)) = t ^ 2 + t + 1 := by
            rw [het1, mul_one]; exact sigma_one_prime_sq_rrt4 ht_prime
          have hq_dvd_t2 : q ∣ t ^ 2 + t + 1 := hσt_eq ▸ hq_dvd_t
          have hq_dvd_r4 : q ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := hσr_eq ▸ hq_dvd_r_save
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
            have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad; omega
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
          have hMT_pos : 0 < M_T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
          have hcop_MT_qrt : Nat.Coprime (q * r ^ 2 * t) M_T := by
            have hnq : ¬ (q ∣ M_T) := fun ⟨c, hc⟩ ↦ by
              have hq2 : q ^ 2 ∣ P.m := ⟨r ^ 2 * t * c, by rw [hm_fac, hc]; ring⟩
              have := (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hq2; omega
            have hnr : ¬ (r ∣ M_T) := fun ⟨c, hc⟩ ↦ by
              have hr3 : r ^ 3 ∣ P.m := ⟨q * t * c, by rw [hm_fac, hc]; ring⟩
              have := (hr_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hr3; omega
            have hnt : ¬ (t ∣ M_T) := fun ⟨c, hc⟩ ↦ by
              have ht2 : t ^ 2 ∣ P.m := ⟨q * r ^ 2 * c, by rw [hm_fac, hc]; ring⟩
              have := (ht_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp ht2; omega
            exact ((hq_prime.coprime_iff_not_dvd.mpr hnq).mul_left
              ((hr_prime.coprime_iff_not_dvd.mpr hnr).pow_left 2)).mul_left
              (ht_prime.coprime_iff_not_dvd.mpr hnt)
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
          have hσr_A : σ 1 (r ^ 4) = q * A := by rw [← hA, hf2]
          have hσt_B : σ 1 (t ^ 2) = q * B := by rw [sigma_one_prime_sq_rrt4 ht_prime, hB]
          have hidx_eq : P.index = q ^ 2 * (k * A * B * σ 1 (M_T ^ 2)) := by
            have hmul : P.p * P.index = P.p * (q ^ 2 * (k * A * B * σ 1 (M_T ^ 2))) := by
              rw [← hσm_eq, hσm_fac, hσq_k, hσr_A, hσt_B]; ring
            exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
          have hmaster : (P.s * P.v ^ 2) * (k * A * B * σ 1 (M_T ^ 2)) = r ^ 4 * t ^ 2 * M_T ^ 2 := by
            have hmul : q ^ 2 * ((P.s * P.v ^ 2) * (k * A * B * σ 1 (M_T ^ 2))) =
                q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by
              calc q ^ 2 * ((P.s * P.v ^ 2) * (k * A * B * σ 1 (M_T ^ 2)))
                  = (P.s * P.v ^ 2) * P.index := by rw [hidx_eq]; ring
                _ = P.m ^ 2 := hm2_eq.symm
                _ = q ^ 2 * (r ^ 4 * t ^ 2 * M_T ^ 2) := by rw [hm_fac]; ring
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hq_prime.pos 2) hmul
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
              · rw [h0, mul_zero, sigma_one_prime_four_rrt4 hr_prime] at hσr_A; omega
              · exact hp
            have hB_pos : 1 ≤ B := by
              rcases Nat.eq_zero_or_pos B with h0 | hp
              · rw [h0, mul_zero, sigma_one_prime_sq_rrt4 ht_prime] at hσt_B; omega
              · exact hp
            have hq2_le : 30625 * q ^ 2 ≤ 44517 * (r ^ 4 * t ^ 2) := by
              have hqA : q ≤ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
                rw [← sigma_one_prime_four_rrt4 hr_prime, hσr_A]; exact Nat.le_mul_of_pos_right q hA_pos
              have hqB : q ≤ t ^ 2 + t + 1 := by
                rw [← sigma_one_prime_sq_rrt4 ht_prime, hσt_B]; exact Nat.le_mul_of_pos_right q hB_pos
              calc 30625 * q ^ 2 = (625 * q) * (49 * q) := by ring
                _ ≤ (625 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1)) * (49 * (t ^ 2 + t + 1)) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 625 hqA) (Nat.mul_le_mul_left 49 hqB)
                _ ≤ (781 * r ^ 4) * (57 * t ^ 2) := Nat.mul_le_mul h1 h2
                _ = 44517 * (r ^ 4 * t ^ 2) := by ring
            have h2h_le : 2 * (P.s * P.v ^ 2) ≤ q ^ 2 + q + 2 := by
              have hp_le : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) ⟨k, hk⟩
              omega
            have hq_sq : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq5
            have hq2_strict : 44517 * (q ^ 2 + q + 2) < 61250 * q ^ 2 := by
              have : 25 ≤ q ^ 2 := le_trans (by decide) (Nat.pow_le_pow_left hq5 2)
              omega
            have hmul : 89034 * (P.s * P.v ^ 2) < 89034 * (r ^ 4 * t ^ 2) := by
              calc 89034 * (P.s * P.v ^ 2) = 44517 * (2 * (P.s * P.v ^ 2)) := by ring
                _ ≤ 44517 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 44517 h2h_le
                _ < 61250 * q ^ 2 := hq2_strict
                _ = 2 * (30625 * q ^ 2) := by ring
                _ ≤ 2 * (44517 * (r ^ 4 * t ^ 2)) := Nat.mul_le_mul_left 2 hq2_le
                _ = 89034 * (r ^ 4 * t ^ 2) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hrt_dvd_fac : r ∣ k * A * B * σ 1 (M_T ^ 2) ∨ t ∣ k * A * B * σ 1 (M_T ^ 2) := by
            by_contra hnot
            push Not at hnot
            have hcop_fac : Nat.Coprime (r ^ 4 * t ^ 2) (k * A * B * σ 1 (M_T ^ 2)) :=
              ((hr_prime.coprime_iff_not_dvd.mpr hnot.1).pow_left 4).mul_left
                ((ht_prime.coprime_iff_not_dvd.mpr hnot.2).pow_left 2)
            have hdvd_h : r ^ 4 * t ^ 2 ∣ P.s * P.v ^ 2 :=
              hcop_fac.dvd_of_dvd_mul_right (hmaster.symm ▸ dvd_mul_right (r ^ 4 * t ^ 2) (M_T ^ 2))
            have hle := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hdvd_h
            omega
          have hM0 : P.p * q ^ 2 * r ^ 4 * t ^ 2 ≤ n := by
            calc P.p * q ^ 2 * r ^ 4 * t ^ 2 = P.p * (q * r ^ 2 * t) ^ 2 * 1 := by ring
              _ ≤ P.p * (q * r ^ 2 * t) ^ 2 * M_T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 M_T hMT_pos)
              _ = P.p * (q * r ^ 2 * t * M_T) ^ 2 := by ring
              _ = n := by rw [← hm_fac, ← hn1]
          have h2q_t2 : 2 * q < 3 * t ^ 2 := by
            have h1 : q ≤ σ 1 (t ^ 2) := by rw [sigma_one_prime_sq_rrt4 ht_prime]; exact Nat.le_of_dvd (by omega) ⟨B, hB⟩
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 ht_prime ht_odd 2)
          have hσMT_lt : σ 1 (M_T ^ 2) < 2 * M_T ^ 2 := by
            have hMT_dvd : M_T ∣ P.m := ⟨q * r ^ 2 * t, by rw [hm_fac, mul_comm]⟩
            have hdiv_eq : P.m / M_T = q * r ^ 2 * t := by rw [hm_fac, Nat.mul_div_cancel _ hMT_pos]
            exact sigma_coprime_dvd_m_sq_lt_two_mul_rrt4 P hα1 hMT_dvd (by rw [hdiv_eq]; exact hcop_MT_qrt.symm)
          have hr_nA : ¬ (r ∣ A) := fun hdiv ↦
            (hr_prime.coprime_iff_not_dvd.mp (coprime_prime_sigma_one_prime_pow hr_prime 4))
              (by rw [hσr_A]; exact dvd_mul_of_dvd_right hdiv q)
          have ht_nB : ¬ (t ∣ B) := fun hdiv ↦
            (ht_prime.coprime_iff_not_dvd.mp (coprime_prime_sigma_one_prime_pow ht_prime 2))
              (by rw [hσt_B]; exact dvd_mul_of_dvd_right hdiv q)
          have hPpos := P.hp_prime.pos
          have hQpos := hq_prime.pos
          have hRpos := hr_prime.pos
          have hTpos := ht_prime.pos
          have hNpos := hperf.2
          rcases hrt_dvd_fac with hr_fac | ht_fac
          · rcases hr_prime.dvd_mul.mp hr_fac with hr_kAB | hr_σMT
            · rcases hr_prime.dvd_mul.mp hr_kAB with hr_kA | hr_B
              · rcases hr_prime.dvd_mul.mp hr_kA with hr_k | hr_A
                · -- Case 1a: r | k => 28/46
                  have hr_le_k : r ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) hr_k
                  have hEX : 2 * (P.p * r) < 3 * q ^ 2 := by
                    have h1 : P.p * r ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_rrt4 hq_prime, hk]; exact Nat.mul_le_mul_left P.p hr_le_k
                    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hq_prime hq_odd 2)
                  have h46 : (radical n) ^ 46 < n ^ 28 := by
                    have hM5 := Nat.pow_le_pow_left hM0 5
                    have hW23 := Nat.pow_le_pow_left hW2 23
                    have hW4_21 := Nat.pow_lt_pow_left h2q_r4 (by decide : 21 ≠ 0)
                    have hWt_5 := Nat.pow_lt_pow_left h2q_t2 (by decide : 5 ≠ 0)
                    have hE18 := Nat.pow_lt_pow_left hEX (by decide : 18 ≠ 0)
                    have hcut : (9 ^ 23 * 2 ^ 44) * (radical n) ^ 46 < (3 ^ 44) * n ^ 28 := by
                      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) ?_
                      calc (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) * ((9 ^ 23 * 2 ^ 44) * (radical n) ^ 46)
                          = ((P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 5 * (9 * r ^ 2 * (radical n) ^ 2) ^ 23) *
                              ((2 * q) ^ 21 * (2 * q) ^ 5 * (2 * (P.p * r)) ^ 18) := by ring
                        _ ≤ (n ^ 5 * (P.p * n) ^ 23) * ((2 * q) ^ 21 * (2 * q) ^ 5 * (2 * (P.p * r)) ^ 18) :=
                              Nat.mul_le_mul_right _ (Nat.mul_le_mul hM5 hW23)
                        _ < (n ^ 5 * (P.p * n) ^ 23) * ((3 * r ^ 4) ^ 21 * (3 * t ^ 2) ^ 5 * (3 * q ^ 2) ^ 18) :=
                              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                                (Nat.mul_lt_mul_of_lt_of_lt hW4_21 hWt_5) hE18) (by positivity)
                        _ = (P.p ^ 23 * q ^ 36 * r ^ 84 * t ^ 10) * ((3 ^ 44) * n ^ 28) := by ring
                    have hc : 3 ^ 44 ≤ 9 ^ 23 * 2 ^ 44 := by norm_num
                    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
                  exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hNpos h46 (by decide)
                · exact False.elim (hr_nA hr_A)
              · -- Case 1b: r | B => 31/50
                have hr_le_B : r ≤ B := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hB; omega) hr_B
                have hEX : 2 * (q * r) < 3 * t ^ 2 := by
                  have h1 : q * r ≤ σ 1 (t ^ 2) := by rw [sigma_one_prime_sq_rrt4 ht_prime, hB]; exact Nat.mul_le_mul_left q hr_le_B
                  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 ht_prime ht_odd 2)
                have hM6 := Nat.pow_le_pow_left hM0 6
                have hW25 := Nat.pow_le_pow_left hW2 25
                have hW3_19 := Nat.pow_lt_pow_left h2p_q2 (by decide : 19 ≠ 0)
                have hW4_20 := Nat.pow_lt_pow_left h2q_r4 (by decide : 20 ≠ 0)
                have hE6 := Nat.pow_lt_pow_left hEX (by decide : 6 ≠ 0)
                have hcut : (9 ^ 25 * 2 ^ 45) * (radical n) ^ 50 < (3 ^ 45) * n ^ 31 := by
                  refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) ?_
                  calc (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * ((9 ^ 25 * 2 ^ 45) * (radical n) ^ 50)
                      = ((P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 6 * (9 * r ^ 2 * (radical n) ^ 2) ^ 25) *
                          ((2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * (q * r)) ^ 6) := by ring
                    _ ≤ (n ^ 6 * (P.p * n) ^ 25) * ((2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * (q * r)) ^ 6) :=
                          Nat.mul_le_mul_right _ (Nat.mul_le_mul hM6 hW25)
                    _ < (n ^ 6 * (P.p * n) ^ 25) * ((3 * q ^ 2) ^ 19 * (3 * r ^ 4) ^ 20 * (3 * t ^ 2) ^ 6) :=
                          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                            (Nat.mul_lt_mul_of_lt_of_lt hW3_19 hW4_20) hE6) (by positivity)
                    _ = (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * ((3 ^ 45) * n ^ 31) := by ring
                have hc : 3 ^ 45 ≤ 9 ^ 25 * 2 ^ 45 := by norm_num
                exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
            · -- Case 1c: r | σ(M_T^2) => 31/50
              have hr_lt_2MT : r < 2 * M_T ^ 2 := by
                have hσ_pos : 0 < σ 1 (M_T ^ 2) := by
                  rw [sigma_one_apply]
                  exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
                    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hMT_pos 2).ne'⟩⟩
                exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr_σMT) hσMT_lt
              have hEX : P.p * q ^ 2 * r ^ 5 * t ^ 2 < 2 * n := by
                calc P.p * q ^ 2 * r ^ 5 * t ^ 2 = (P.p * q ^ 2 * r ^ 4 * t ^ 2) * r := by ring
                  _ < (P.p * q ^ 2 * r ^ 4 * t ^ 2) * (2 * M_T ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hr_lt_2MT (by positivity)
                  _ = 2 * (P.p * (q * r ^ 2 * t * M_T) ^ 2) := by ring
                  _ = 2 * n := by rw [← hm_fac, ← hn1]
              have hW25 := Nat.pow_le_pow_left hW2 25
              have hW3_19 := Nat.pow_lt_pow_left h2p_q2 (by decide : 19 ≠ 0)
              have hW4_20 := Nat.pow_lt_pow_left h2q_r4 (by decide : 20 ≠ 0)
              have hWt_6 := Nat.pow_lt_pow_left h2q_t2 (by decide : 6 ≠ 0)
              have hE6 := Nat.pow_lt_pow_left hEX (by decide : 6 ≠ 0)
              have hcut : (9 ^ 25 * 2 ^ 45) * (radical n) ^ 50 < (3 ^ 45 * 2 ^ 6) * n ^ 31 := by
                refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) ?_
                calc (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * ((9 ^ 25 * 2 ^ 45) * (radical n) ^ 50)
                    = (9 * r ^ 2 * (radical n) ^ 2) ^ 25 *
                        ((2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * q) ^ 6 * (P.p * q ^ 2 * r ^ 5 * t ^ 2) ^ 6) := by ring
                  _ ≤ (P.p * n) ^ 25 *
                        ((2 * P.p) ^ 19 * (2 * q) ^ 20 * (2 * q) ^ 6 * (P.p * q ^ 2 * r ^ 5 * t ^ 2) ^ 6) :=
                        Nat.mul_le_mul_right _ hW25
                  _ < (P.p * n) ^ 25 *
                        ((3 * q ^ 2) ^ 19 * (3 * r ^ 4) ^ 20 * (3 * t ^ 2) ^ 6 * (2 * n) ^ 6) :=
                        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                          (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hW3_19 hW4_20) hWt_6) hE6) (by positivity)
                  _ = (P.p ^ 25 * q ^ 38 * r ^ 80 * t ^ 12) * ((3 ^ 45 * 2 ^ 6) * n ^ 31) := by ring
              have hc : 3 ^ 45 * 2 ^ 6 ≤ 9 ^ 25 * 2 ^ 45 := by norm_num
              exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
          · rcases ht_prime.dvd_mul.mp ht_fac with ht_kAB | ht_σMT
            · rcases ht_prime.dvd_mul.mp ht_kAB with ht_kA | ht_B
              · rcases ht_prime.dvd_mul.mp ht_kA with ht_k | ht_A
                · -- Case 2a: t | k => 26/44
                  have ht_le_k : t ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) ht_k
                  have hEX : 2 * (P.p * t) < 3 * q ^ 2 := by
                    have h1 : P.p * t ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_rrt4 hq_prime, hk]; exact Nat.mul_le_mul_left P.p ht_le_k
                    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hq_prime hq_odd 2)
                  have h44 : (radical n) ^ 44 < n ^ 26 := by
                    have hM4 := Nat.pow_le_pow_left hM0 4
                    have hW22 := Nat.pow_le_pow_left hW2 22
                    have hW4_15 := Nat.pow_lt_pow_left h2q_r4 (by decide : 15 ≠ 0)
                    have hWt_13 := Nat.pow_lt_pow_left h2q_t2 (by decide : 13 ≠ 0)
                    have hE18 := Nat.pow_lt_pow_left hEX (by decide : 18 ≠ 0)
                    have hcut : (9 ^ 22 * 2 ^ 46) * (radical n) ^ 44 < (3 ^ 46) * n ^ 26 := by
                      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) ?_
                      calc (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) * ((9 ^ 22 * 2 ^ 46) * (radical n) ^ 44)
                          = ((P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 4 * (9 * r ^ 2 * (radical n) ^ 2) ^ 22) *
                              ((2 * q) ^ 15 * (2 * q) ^ 13 * (2 * (P.p * t)) ^ 18) := by ring
                        _ ≤ (n ^ 4 * (P.p * n) ^ 22) * ((2 * q) ^ 15 * (2 * q) ^ 13 * (2 * (P.p * t)) ^ 18) :=
                              Nat.mul_le_mul_right _ (Nat.mul_le_mul hM4 hW22)
                        _ < (n ^ 4 * (P.p * n) ^ 22) * ((3 * r ^ 4) ^ 15 * (3 * t ^ 2) ^ 13 * (3 * q ^ 2) ^ 18) :=
                              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                                (Nat.mul_lt_mul_of_lt_of_lt hW4_15 hWt_13) hE18) (by positivity)
                        _ = (P.p ^ 22 * q ^ 36 * r ^ 60 * t ^ 26) * ((3 ^ 46) * n ^ 26) := by ring
                    have hc : 3 ^ 46 ≤ 9 ^ 22 * 2 ^ 46 := by norm_num
                    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
                  exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hNpos h44 (by decide)
                · -- Case 2b: t | A => 31/52
                  have ht_le_A : t ≤ A := Nat.le_of_dvd (by
                    rcases Nat.eq_zero_or_pos A with h0 | hp
                    · rw [h0, mul_zero, sigma_one_prime_four_rrt4 hr_prime] at hσr_A; omega
                    · exact hp) ht_A
                  have hEX : 2 * (q * t) < 3 * r ^ 4 := by
                    have h1 : q * t ≤ σ 1 (r ^ 4) := by rw [hσr_A]; exact Nat.mul_le_mul_left q ht_le_A
                    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hr_prime hr_odd 4)
                  have h52 : (radical n) ^ 52 < n ^ 31 := by
                    have hM5 := Nat.pow_le_pow_left hM0 5
                    have hW26 := Nat.pow_le_pow_left hW2 26
                    have hW3_21 := Nat.pow_lt_pow_left h2p_q2 (by decide : 21 ≠ 0)
                    have hWt_14 := Nat.pow_lt_pow_left h2q_t2 (by decide : 14 ≠ 0)
                    have hE18 := Nat.pow_lt_pow_left hEX (by decide : 18 ≠ 0)
                    have hcut : (9 ^ 26 * 2 ^ 53) * (radical n) ^ 52 < (3 ^ 53) * n ^ 31 := by
                      refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) ?_
                      calc (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) * ((9 ^ 26 * 2 ^ 53) * (radical n) ^ 52)
                          = ((P.p * q ^ 2 * r ^ 4 * t ^ 2) ^ 5 * (9 * r ^ 2 * (radical n) ^ 2) ^ 26) *
                              ((2 * P.p) ^ 21 * (2 * q) ^ 14 * (2 * (q * t)) ^ 18) := by ring
                        _ ≤ (n ^ 5 * (P.p * n) ^ 26) * ((2 * P.p) ^ 21 * (2 * q) ^ 14 * (2 * (q * t)) ^ 18) :=
                              Nat.mul_le_mul_right _ (Nat.mul_le_mul hM5 hW26)
                        _ < (n ^ 5 * (P.p * n) ^ 26) * ((3 * q ^ 2) ^ 21 * (3 * t ^ 2) ^ 14 * (3 * r ^ 4) ^ 18) :=
                              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                                (Nat.mul_lt_mul_of_lt_of_lt hW3_21 hWt_14) hE18) (by positivity)
                        _ = (P.p ^ 26 * q ^ 42 * r ^ 72 * t ^ 28) * ((3 ^ 53) * n ^ 31) := by ring
                    have hc : 3 ^ 53 ≤ 9 ^ 26 * 2 ^ 53 := by norm_num
                    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
                  exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hNpos h52 (by decide)
              · exact False.elim (ht_nB ht_B)
            · -- Case 2c: t | σ(M_T^2) => 32/52
              have ht_lt_2MT : t < 2 * M_T ^ 2 := by
                have hσ_pos : 0 < σ 1 (M_T ^ 2) := by
                  rw [sigma_one_apply]
                  exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
                    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hMT_pos 2).ne'⟩⟩
                exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos ht_σMT) hσMT_lt
              have hEX : P.p * q ^ 2 * r ^ 4 * t ^ 3 < 2 * n := by
                calc P.p * q ^ 2 * r ^ 4 * t ^ 3 = (P.p * q ^ 2 * r ^ 4 * t ^ 2) * t := by ring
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
                have hcut : (9 ^ 26 * 2 ^ 48) * (radical n) ^ 52 < (3 ^ 48 * 2 ^ 6) * n ^ 32 := by
                  refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) ?_
                  calc (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) * ((9 ^ 26 * 2 ^ 48) * (radical n) ^ 52)
                      = (9 * r ^ 2 * (radical n) ^ 2) ^ 26 *
                          ((2 * P.p) ^ 20 * (2 * q) ^ 19 * (2 * q) ^ 9 * (P.p * q ^ 2 * r ^ 4 * t ^ 3) ^ 6) := by ring
                    _ ≤ (P.p * n) ^ 26 *
                          ((2 * P.p) ^ 20 * (2 * q) ^ 19 * (2 * q) ^ 9 * (P.p * q ^ 2 * r ^ 4 * t ^ 3) ^ 6) :=
                          Nat.mul_le_mul_right _ hW26
                    _ < (P.p * n) ^ 26 *
                          ((3 * q ^ 2) ^ 20 * (3 * r ^ 4) ^ 19 * (3 * t ^ 2) ^ 9 * (2 * n) ^ 6) :=
                          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                            (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hW3_20 hW4_19) hWt_9) hE6) (by positivity)
                    _ = (P.p ^ 26 * q ^ 40 * r ^ 76 * t ^ 18) * ((3 ^ 48 * 2 ^ 6) * n ^ 32) := by ring
                have hc : 3 ^ 48 * 2 ^ 6 ≤ 9 ^ 26 * 2 ^ 48 := by norm_num
                exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hcut)
              exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hNpos h52 (by decide)

/-- **[Bloc 1 — Thm 4 (100 % de `5 ≤ α ∨ Branch H` → `rad^50 < n^31`, ZÉRO `10^17`)]** -/
theorem odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hcase : 5 ≤ P.α ∨
      (P.α = 1 ∧ ∃ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) ∧
        (2 ≤ P.m.factorization q ∨
          (P.m.factorization q = 1 ∧ ∃ r ∈ P.m.primeFactors, r ≠ q ∧
            2 ≤ P.m.factorization r ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))))) :
    (radical n) ^ 50 < n ^ 31 := by
  rcases hcase with hα5 | ⟨hα1, q, hq_mem, hp_dvd_σq, hH⟩
  · have h968 := ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
    have hrad2 : (radical n) ^ 2 < n ^ 1 := by
      rw [pow_one]
      have : 0 < (radical n) ^ 2 := pow_pos (radical_dvd_self hperf.2.ne').2 2
      omega
    exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 hrad2 (by decide)
  · rcases hH with he2 | ⟨he1, r, hr_mem, hr_neq, hf2, hq_dvd_r⟩
    · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt4 hodd P hq_mem
      have h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q) := by
        have hσ_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) := by
          rw [sigma_one_prime_pow hq_prime]
          exact Finset.sum_pos (fun i _ ↦ pow_pos hq_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hp_dvd_σq))
          (two_mul_sigma_prime_pow_lt_three_mul_rrt4 hq_prime hq_odd (2 * P.m.factorization q))
      have h12 := (odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two n hodd hperf P hα1 hq_mem h2p_lt he2).1
      have h12' : (radical n) ^ 12 < n ^ 7 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h12
      exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h12' (by decide)
    · by_cases hf_eq2 : P.m.factorization r = 2
      · exact odd_perfect_radical_thirtyone_fiftieths_of_branch_H2a n hodd hperf P hα1
          hq_mem he1 hp_dvd_σq hr_mem hr_neq hf_eq2 hq_dvd_r
      · have hf3 : 3 ≤ P.m.factorization r := by omega
        have h18 := (odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three n hodd hperf P hα1
          hq_mem he1 hp_dvd_σq hr_mem hf3 hq_dvd_r).1
        have h18' : (radical n) ^ 18 < n ^ 11 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h18
        exact rad_pow50_lt_n_pow31_of_pow_bound_rrt4 hperf.2 h18' (by decide)

end Strategy.Proofs
end
"""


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

private theorem pow_pred_mul_radical_le_p2 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem rad_pow32_lt_n_pow19_of_pow_p2 {n a b : ℕ} (hn_pos : 0 < n)
    (h1 : (radical n) ^ a < n ^ b) (hab : 32 * b ≤ 19 * a) :
    (radical n) ^ 32 < n ^ 19 := by
  have hpow := Nat.pow_lt_pow_left h1 (by decide : 32 ≠ 0)
  have hle : n ^ (32 * b) ≤ n ^ (19 * a) := Nat.pow_le_pow_right hn_pos hab
  have ha_lt : ((radical n) ^ 32) ^ a < (n ^ 19) ^ a := by
    calc ((radical n) ^ 32) ^ a = ((radical n) ^ a) ^ 32 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (n ^ b) ^ 32 := hpow
      _ = n ^ (32 * b) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ (19 * a) := hle
      _ = (n ^ 19) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) ha_lt

private theorem rad_pow50_lt_n_pow31_of_pow_p2 {n a b : ℕ} (hn_pos : 0 < n)
    (h1 : (radical n) ^ a < n ^ b) (hab : 50 * b ≤ 31 * a) :
    (radical n) ^ 50 < n ^ 31 := by
  have hpow := Nat.pow_lt_pow_left h1 (by decide : 50 ≠ 0)
  have hle : n ^ (50 * b) ≤ n ^ (31 * a) := Nat.pow_le_pow_right hn_pos hab
  have ha_lt : ((radical n) ^ 50) ^ a < (n ^ 31) ^ a := by
    calc ((radical n) ^ 50) ^ a = ((radical n) ^ a) ^ 50 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (n ^ b) ^ 50 := hpow
      _ = n ^ (50 * b) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ (31 * a) := hle
      _ = (n ^ 31) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) ha_lt

/-- **[Bloc 2 — Thm 5 (`C2(2d-iii)` : `2401*p^4 < 5776*n` [1.06B], et `2 ≤ e_t → rad^32 < n^19` ZÉRO `10^17` !)]** -/
theorem odd_perfect_c2_fresh_t_p_pow_four_and_sub_five_eighths_probe
    {n q r₁ r₂ t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (ht_mem : t ∈ P.m.primeFactors)
    (_he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner₁ : t ≠ r₁) (ht_ner₂ : t ≠ r₂)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h49 : 49 * P.p ≤ 19 * q ^ 2) (h361 : 361 * P.p ≤ 127 * q ^ 2)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hr₂_dvd_σt : r₂ ∣ σ 1 (t ^ (2 * P.m.factorization t)))
    (hbrauer : P.m.factorization t = 2 → 3 * t * radical n ≤ P.p * P.m) :
    (2401 * P.p ^ 4 < 5776 * n ∧ P.p ^ 4 < 3 * n ∧ 1065356715 * (radical n) ^ 8 < n ^ 5) ∧
    (2 ≤ P.m.factorization t → (radical n) ^ 32 < n ^ 19 ∧ (radical n) ^ 50 < n ^ 31) := by
  have hm_pos : 0 < P.m := m_pos_p2 P
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_p2 P hα1
  have h225 := radical_sq_le_225_p2 hodd hperf P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_p2 hodd P hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hPpos := P.hp_prime.pos; have hQpos := hq_prime.pos; have hR1pos := hr₁_prime.pos; have hR2pos := hr₂_prime.pos
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_p2 hodd P ht_mem
  have hσm_split :
      σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
        ∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s)) := by
    rw [sigma_m_prod_p2 P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hq_mem]
  obtain ⟨k, hk⟩ := hp_dvd_σq
  have hprod_dvd_idx : (∏ s ∈ P.m.primeFactors.erase q, σ 1 (s ^ (2 * P.m.factorization s))) ∣ P.index := by
    refine ⟨k, Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_⟩
    rw [← hσm_eq, hσm_split, hk]; ring
  have hsub : ({r₁, r₂, t} : Finset ℕ) ⊆ P.m.primeFactors.erase q := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hr₁_neq, hr₁_mem⟩
    · exact Finset.mem_erase.mpr ⟨hr₂_neq, hr₂_mem⟩
    · exact Finset.mem_erase.mpr ⟨ht_neq, ht_mem⟩
  have h3_dvd : σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (t ^ (2 * P.m.factorization t)) ∣ P.index := by
    have hd := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) hprod_dvd_idx
    have hne1 : r₁ ∉ ({r₂, t} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hne2 : r₂ ∉ ({t} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact ht_ner₂.symm
    rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton,
      hf₁1, hf₂1, mul_one, ← mul_assoc] at hd
    exact hd
  have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq_le_σ1 : q ≤ σ 1 (r₁ ^ 2) := by rw [sigma_one_prime_sq_p2 hr₁_prime]; exact Nat.le_of_dvd (by omega) hd1
  have hr2_lt_σ2 : r₂ ^ 2 < σ 1 (r₂ ^ 2) := by rw [sigma_one_prime_sq_p2 hr₂_prime]; omega
  have hr2_le_σt : r₂ ≤ σ 1 (t ^ (2 * P.m.factorization t)) := by
    have hσ_pos : 0 < σ 1 (t ^ (2 * P.m.factorization t)) := by
      rw [sigma_one_prime_pow ht_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact Nat.le_of_dvd hσ_pos hr₂_dvd_σt
  have hqr23_lt : q * r₂ ^ 3 < P.index := by
    calc q * r₂ ^ 3 = (q * r₂ ^ 2) * r₂ := by ring
      _ < (σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2)) * σ 1 (t ^ (2 * P.m.factorization t)) := by
          have h12 : q * r₂ ^ 2 < σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ hq_le_σ1)
              (Nat.mul_lt_mul_of_pos_left hr2_lt_σ2 (lt_of_lt_of_le hq_prime.pos hq_le_σ1))
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h12 hr₂_prime.pos) (Nat.mul_le_mul_left _ hr2_le_σt)
      _ ≤ P.index := Nat.le_of_dvd hidx_pos h3_dvd
  have hq4p : q ^ 4 * P.p < 16 * P.m ^ 2 := by
    have hq3 : q ^ 3 < 8 * r₂ ^ 3 := by
      have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 3 ≠ 0)
      calc q ^ 3 < (2 * r₂) ^ 3 := h
        _ = 8 * r₂ ^ 3 := by ring
    calc q ^ 4 * P.p = (q * P.p) * q ^ 3 := by ring
      _ < (q * P.p) * (8 * r₂ ^ 3) := Nat.mul_lt_mul_of_pos_left hq3 (Nat.mul_pos hq_prime.pos P.hp_prime.pos)
      _ = 8 * ((q * r₂ ^ 3) * P.p) := by ring
      _ < 8 * (P.index * (P.p + 1)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hqr23_lt (Nat.lt_succ_self P.p)) (by decide)
      _ = 16 * ((P.s * P.v ^ 2) * P.index) := by rw [hp1]; ring
      _ = 16 * P.m ^ 2 := by rw [← hm2_eq]
  have hp4_sharp : 2401 * P.p ^ 4 < 5776 * n := by
    have hsq := Nat.pow_le_pow_left h49 2
    calc 2401 * P.p ^ 4 = (49 * P.p) ^ 2 * P.p ^ 2 := by ring
      _ ≤ (19 * q ^ 2) ^ 2 * P.p ^ 2 := Nat.mul_le_mul_right _ hsq
      _ = 361 * (q ^ 4 * P.p) * P.p := by ring
      _ < 361 * (16 * P.m ^ 2) * P.p :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq4p (by norm_num)) P.hp_prime.pos
      _ = 5776 * (P.p * P.m ^ 2) := by ring
      _ = 5776 * n := by rw [← hn1]
  have hp4_3 : P.p ^ 4 < 3 * n := by
    have hc : 5776 ≤ 3 * 2401 := by norm_num
    have hmul : 2401 * P.p ^ 4 < 2401 * (3 * n) :=
      lt_of_lt_of_le hp4_sharp (by rw [show 2401 * (3 * n) = (3 * 2401) * n by ring]; exact Nat.mul_le_mul_right n hc)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h1B : 1065356715 * (radical n) ^ 8 < n ^ 5 := by
    have h225_4 := Nat.pow_le_pow_left h225 4
    have hc : 1065356715 * 5776 ≤ 2401 * 225 ^ 4 := by norm_num
    have hmul : 5776 * (1065356715 * (radical n) ^ 8) < 5776 * n ^ 5 := by
      calc 5776 * (1065356715 * (radical n) ^ 8) = (1065356715 * 5776) * (radical n) ^ 8 := by ring
        _ ≤ (2401 * 225 ^ 4) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
        _ = 2401 * (225 * (radical n) ^ 2) ^ 4 := by ring
        _ ≤ 2401 * (P.p * n) ^ 4 := Nat.mul_le_mul_left _ h225_4
        _ = (2401 * P.p ^ 4) * n ^ 4 := by ring
        _ < (5776 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right hp4_sharp (pow_pos hperf.2 4)
        _ = 5776 * n ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨⟨hp4_sharp, hp4_3, h1B⟩, fun he_t2 ↦ ?_⟩
  have h32 : (radical n) ^ 32 < n ^ 19 := by
    set e_t : ℕ := P.m.factorization t
    set T : ℕ := t ^ (e_t - 1)
    have hq_lt_3t : q < 3 * t ^ (2 * e_t) := by
      have h2r2 : 2 * r₂ < 3 * t ^ (2 * e_t) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 hr2_le_σt) (two_mul_sigma_prime_pow_lt_three_mul_p2 ht_prime ht_odd (2 * e_t))
      exact lt_trans hq_lt_2r₂ h2r2
    have h2p_3q2 : 2 * P.p < 3 * q ^ 2 := by
      have : 49 * (2 * P.p) ≤ 38 * q ^ 2 := by omega
      omega
    have hT_rad : T * radical n ≤ P.p * P.m := by
      have h1 := pow_pred_mul_radical_le_p2 hm_pos.ne' ht_mem
      calc T * radical n = P.p * (T * radical P.m) := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
    have hn_ge_6435 : 6435 ^ 2 ≤ n := by
      have hm := m_ge_6435 n hodd hperf P
      calc 6435 ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left hm 2
        _ ≤ P.p * P.m ^ 2 := Nat.le_mul_of_pos_left _ P.hp_prime.pos
        _ = n := hn1.symm
    by_cases het_eq2 : e_t = 2
    · have h3t := hbrauer het_eq2
      have h2p_27 : 2 * P.p < 27 * t ^ 8 := by
        have hq4 : q < 3 * t ^ 4 := by simpa only [het_eq2] using hq_lt_3t
        have hsq := Nat.pow_lt_pow_left hq4 (by decide : 2 ≠ 0)
        calc 2 * P.p < 3 * q ^ 2 := h2p_3q2
          _ < 3 * (3 * t ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 27 * t ^ 8 := by ring
      have h486 : 486 * (radical n) ^ 8 < P.p ^ 3 * n ^ 4 := by
        have hmul : (27 * P.p) * (486 * (radical n) ^ 8) < (27 * P.p) * (P.p ^ 3 * n ^ 4) := by
          calc (27 * P.p) * (486 * (radical n) ^ 8) = (2 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
            _ < (27 * t ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
                Nat.mul_lt_mul_of_pos_right h2p_27 (Nat.mul_pos (by decide) (pow_pos hrad_pos 8))
            _ = 27 * (3 * t * radical n) ^ 8 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3t 8)
            _ = (27 * P.p) * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = (27 * P.p) * (P.p ^ 3 * n ^ 4) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h4 := Nat.pow_lt_pow_left h486 (by decide : 4 ≠ 0)
      have hp12 := Nat.pow_lt_pow_left hp4_3 (by decide : 3 ≠ 0)
      have hmul : 486 ^ 4 * (radical n) ^ 32 < 3 ^ 3 * n ^ 19 := by
        calc 486 ^ 4 * (radical n) ^ 32 = (486 * (radical n) ^ 8) ^ 4 := by ring
          _ < (P.p ^ 3 * n ^ 4) ^ 4 := h4
          _ = (P.p ^ 4) ^ 3 * n ^ 16 := by ring
          _ < (3 * n) ^ 3 * n ^ 16 := Nat.mul_lt_mul_of_pos_right hp12 (pow_pos hperf.2 16)
          _ = 3 ^ 3 * n ^ 19 := by ring
      have hc : 3 ^ 3 ≤ 486 ^ 4 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    · by_cases het_eq3 : e_t = 3
      · have h3t2 : 3 * t ^ 2 * radical n ≤ P.p * P.m :=
          (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P ht_mem het_eq3).2
        have h2p_27 : 2 * P.p < 27 * (t ^ 2) ^ 6 := by
          have hq6 : q < 3 * t ^ 6 := by simpa only [het_eq3] using hq_lt_3t
          have hsq := Nat.pow_lt_pow_left hq6 (by decide : 2 ≠ 0)
          calc 2 * P.p < 3 * q ^ 2 := h2p_3q2
            _ < 3 * (3 * t ^ 6) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 27 * (t ^ 2) ^ 6 := by ring
        have h54 : 54 * (radical n) ^ 6 < P.p ^ 2 * n ^ 3 := by
          have hmul : (27 * P.p) * (54 * (radical n) ^ 6) < (27 * P.p) * (P.p ^ 2 * n ^ 3) := by
            calc (27 * P.p) * (54 * (radical n) ^ 6) = (2 * P.p) * (3 ^ 6 * (radical n) ^ 6) := by ring
              _ < (27 * (t ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
                  Nat.mul_lt_mul_of_pos_right h2p_27 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
              _ = 27 * (3 * t ^ 2 * radical n) ^ 6 := by ring
              _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3t2 6)
              _ = (27 * P.p) * (P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
              _ = (27 * P.p) * (P.p ^ 2 * n ^ 3) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h12 : (radical n) ^ 12 < n ^ 7 := by
          have hsq := Nat.pow_lt_pow_left h54 (by decide : 2 ≠ 0)
          have hmul : 54 ^ 2 * (radical n) ^ 12 < 3 * n ^ 7 := by
            calc 54 ^ 2 * (radical n) ^ 12 = (54 * (radical n) ^ 6) ^ 2 := by ring
              _ < (P.p ^ 2 * n ^ 3) ^ 2 := hsq
              _ = P.p ^ 4 * n ^ 6 := by ring
              _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp4_3 (pow_pos hperf.2 6)
              _ = 3 * n ^ 7 := by ring
          have hc : 3 ≤ 54 ^ 2 := by norm_num
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
        exact rad_pow32_lt_n_pow19_of_pow_p2 hperf.2 h12 (by decide)
      · by_cases het_eq4 : e_t = 4
        · -- e_t = 4: σ(t^8) = (t^2+t+1)*(t^6+t^3+1) => q < 3*T^2 => 49*p < 171*T^4 => rad^32 < n^19 (ZERO 10^17!)
          have hr2_dvd8 : r₂ ∣ (t ^ 2 + t + 1) * (t ^ 6 + t ^ 3 + 1) := by
            have h1 : σ 1 (t ^ (2 * e_t)) = (t ^ 2 + t + 1) * (t ^ 6 + t ^ 3 + 1) := by
              rw [het_eq4]; exact sigma_one_prime_eight_fac_p2 ht_prime
            rwa [h1] at hr₂_dvd_σt
          have hr2_le : r₂ ≤ t ^ 6 + t ^ 3 + 1 := by
            rcases hr₂_prime.dvd_mul.mp hr2_dvd8 with h1 | h2
            · have := Nat.le_of_dvd (by positivity) h1
              have : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right ht_prime.pos (by decide)
              have : t ≤ t ^ 3 := le_self_pow₀ ht_prime.pos (by decide)
              omega
            · exact Nat.le_of_dvd (by positivity) h2
          have ht3 : 3 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
          have hq_3T2 : q < 3 * T ^ 2 := by
            have hT2 : T ^ 2 = t ^ 6 := by dsimp only [T]; rw [het_eq4]; ring
            have ht3_le : 3 * t ^ 3 ≤ t ^ 6 := by
              have h1 : 3 ≤ t ^ 3 := le_trans ht3 (le_self_pow₀ ht_prime.pos (by decide))
              calc 3 * t ^ 3 ≤ t ^ 3 * t ^ 3 := Nat.mul_le_mul_right _ h1
                _ = t ^ 6 := by ring
            have ht3_27 : 27 ≤ t ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left ht3 3)
            rw [hT2]; omega
          have h49p : 49 * P.p < 171 * T ^ 4 := by
            have hsq := Nat.pow_lt_pow_left hq_3T2 (by decide : 2 ≠ 0)
            calc 49 * P.p ≤ 19 * q ^ 2 := h49
              _ < 19 * (3 * T ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 171 * T ^ 4 := by ring
          have hrad4 : 49 * (radical n) ^ 4 < 171 * P.p * n ^ 2 := by
            have hmul : P.p * (49 * (radical n) ^ 4) < P.p * (171 * P.p * n ^ 2) := by
              calc P.p * (49 * (radical n) ^ 4) = (49 * P.p) * (radical n) ^ 4 := by ring
                _ < (171 * T ^ 4) * (radical n) ^ 4 := Nat.mul_lt_mul_of_pos_right h49p (pow_pos hrad_pos 4)
                _ = 171 * (T * radical n) ^ 4 := by ring
                _ ≤ 171 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 171 (Nat.pow_le_pow_left hT_rad 4)
                _ = P.p * (171 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
                _ = P.p * (171 * P.p * n ^ 2) := by rw [← hn1]
            exact Nat.lt_of_mul_lt_mul_left hmul
          have h16 : 49 ^ 4 * (radical n) ^ 16 < 171 ^ 4 * 3 * n ^ 9 := by
            have h4 := Nat.pow_lt_pow_left hrad4 (by decide : 4 ≠ 0)
            calc 49 ^ 4 * (radical n) ^ 16 = (49 * (radical n) ^ 4) ^ 4 := by ring
              _ < (171 * P.p * n ^ 2) ^ 4 := h4
              _ = 171 ^ 4 * P.p ^ 4 * n ^ 8 := by ring
              _ < 171 ^ 4 * (3 * n) * n ^ 8 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp4_3 (by positivity)) (pow_pos hperf.2 8)
              _ = 171 ^ 4 * 3 * n ^ 9 := by ring
          have hsq := Nat.pow_lt_pow_left h16 (by decide : 2 ≠ 0)
          have hc : (171 ^ 4 * 3) ^ 2 ≤ (49 ^ 4) ^ 2 * n :=
            le_trans (by norm_num : (171 ^ 4 * 3) ^ 2 ≤ (49 ^ 4) ^ 2 * 6435 ^ 2) (Nat.mul_le_mul_left _ hn_ge_6435)
          have hmul : (49 ^ 4) ^ 2 * (radical n) ^ 32 < (49 ^ 4) ^ 2 * n ^ 19 := by
            calc (49 ^ 4) ^ 2 * (radical n) ^ 32 = (49 ^ 4 * (radical n) ^ 16) ^ 2 := by ring
              _ < (171 ^ 4 * 3 * n ^ 9) ^ 2 := hsq
              _ = (171 ^ 4 * 3) ^ 2 * n ^ 18 := by ring
              _ ≤ ((49 ^ 4) ^ 2 * n) * n ^ 18 := Nat.mul_le_mul_right _ hc
              _ = (49 ^ 4) ^ 2 * n ^ 19 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        · -- e_t >= 5: q^2 < 9*T^5 & 361*p <= 127*q^2 => rad^32 < n^19 (ZERO 10^17!)
          have het5 : 5 ≤ e_t := by omega
          have h361p : 361 * P.p < 1143 * T ^ 5 := by
            have hsq := Nat.pow_lt_pow_left hq_lt_3t (by decide : 2 ≠ 0)
            have hle : t ^ (4 * e_t) ≤ T ^ 5 := by
              dsimp only [T]; rw [← pow_mul]
              exact Nat.pow_le_pow_right ht_prime.pos (by omega)
            calc 361 * P.p ≤ 127 * q ^ 2 := h361
              _ < 127 * (3 * t ^ (2 * e_t)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
              _ = 1143 * t ^ (4 * e_t) := by rw [mul_pow, ← pow_mul, show 2 * e_t * 2 = 4 * e_t by ring]; ring
              _ ≤ 1143 * T ^ 5 := Nat.mul_le_mul_left 1143 hle
          have hrad10 : 361 ^ 2 * (radical n) ^ 10 < 1143 ^ 2 * P.p ^ 3 * n ^ 5 := by
            have hsq := Nat.pow_lt_pow_left h361p (by decide : 2 ≠ 0)
            have hmul : P.p ^ 2 * (361 ^ 2 * (radical n) ^ 10) < P.p ^ 2 * (1143 ^ 2 * P.p ^ 3 * n ^ 5) := by
              calc P.p ^ 2 * (361 ^ 2 * (radical n) ^ 10) = (361 * P.p) ^ 2 * (radical n) ^ 10 := by ring
                _ < (1143 * T ^ 5) ^ 2 * (radical n) ^ 10 := Nat.mul_lt_mul_of_pos_right hsq (pow_pos hrad_pos 10)
                _ = 1143 ^ 2 * (T * radical n) ^ 10 := by ring
                _ ≤ 1143 ^ 2 * (P.p * P.m) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT_rad 10)
                _ = P.p ^ 2 * (1143 ^ 2 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
                _ = P.p ^ 2 * (1143 ^ 2 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
            exact Nat.lt_of_mul_lt_mul_left hmul
          have h40 : 361 ^ 8 * (radical n) ^ 40 < 1143 ^ 8 * 3 ^ 3 * n ^ 23 := by
            have h4 := Nat.pow_lt_pow_left hrad10 (by decide : 4 ≠ 0)
            have hp12 := Nat.pow_lt_pow_left hp4_3 (by decide : 3 ≠ 0)
            calc 361 ^ 8 * (radical n) ^ 40 = (361 ^ 2 * (radical n) ^ 10) ^ 4 := by ring
              _ < (1143 ^ 2 * P.p ^ 3 * n ^ 5) ^ 4 := h4
              _ = 1143 ^ 8 * (P.p ^ 4) ^ 3 * n ^ 20 := by ring
              _ < 1143 ^ 8 * (3 * n) ^ 3 * n ^ 20 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp12 (by positivity)) (pow_pos hperf.2 20)
              _ = 1143 ^ 8 * 3 ^ 3 * n ^ 23 := by ring
          have h4 := Nat.pow_lt_pow_left h40 (by decide : 4 ≠ 0)
          have hn3 : (6435 ^ 2) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn_ge_6435 3
          have hc : (1143 ^ 8 * 3 ^ 3) ^ 4 ≤ (361 ^ 8) ^ 4 * n ^ 3 :=
            le_trans (by norm_num : (1143 ^ 8 * 3 ^ 3) ^ 4 ≤ (361 ^ 8) ^ 4 * (6435 ^ 2) ^ 3)
              (Nat.mul_le_mul_left _ hn3)
          have h5 : (361 ^ 8) ^ 4 * ((radical n) ^ 32) ^ 5 < (361 ^ 8) ^ 4 * (n ^ 19) ^ 5 := by
            calc (361 ^ 8) ^ 4 * ((radical n) ^ 32) ^ 5 = (361 ^ 8 * (radical n) ^ 40) ^ 4 := by ring
              _ < (1143 ^ 8 * 3 ^ 3 * n ^ 23) ^ 4 := h4
              _ = (1143 ^ 8 * 3 ^ 3) ^ 4 * n ^ 92 := by ring
              _ ≤ ((361 ^ 8) ^ 4 * n ^ 3) * n ^ 92 := Nat.mul_le_mul_right _ hc
              _ = (361 ^ 8) ^ 4 * (n ^ 19) ^ 5 := by ring
          exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h5)
  exact ⟨h32, rad_pow50_lt_n_pow31_of_pow_p2 hperf.2 h32 (by decide)⟩

/-- **[Bloc 2 — Thm 6 (`C2(r_2^2 ∣ h)` → `rad^18 < n^11`, ZÉRO `10^17`)]** -/
theorem odd_perfect_radical_sub_five_eighths_of_c2_r2_sq_dvd_h_probe
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂) (hq17 : 17 ≤ q)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hq_lt_2r₂ : q < 2 * r₂) (hq_lt_6r₁ : q < 6 * r₁) (h4r₂_lt : 4 * r₂ < 3 * q)
    (_hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hq4p_72 : q ^ 4 * P.p < 72 * P.m ^ 2) :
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
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
  have hqr12_dvd : q * r₁ * r₂ ∣ P.m :=
    (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd
      (hcop_qr₁.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem))
      (Nat.dvd_of_mem_primeFactors hr₂_mem)
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr12_dvd).symm
  have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
  have hcop_c0 : Nat.Coprime (q * r₁ * r₂) c₀ := by
    have hnq : ¬ (q ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : q ^ 2 ∣ P.m := ⟨r₁ * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr1 : ¬ (r₁ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₁ ^ 2 ∣ P.m := ⟨q * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₁_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr2 : ¬ (r₂ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₂ ^ 2 ∣ P.m := ⟨q * r₁ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₂_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    exact ((hq_prime.coprime_iff_not_dvd.mpr hnq).mul_left (hr₁_prime.coprime_iff_not_dvd.mpr hnr1)).mul_left
      (hr₂_prime.coprime_iff_not_dvd.mpr hnr2)
  have hσc0_lt : σ 1 (c₀ ^ 2) < 2 * c₀ ^ 2 := by
    have hq_pos := hq_prime.pos; have hr1_pos := hr₁_prime.pos; have hr2_pos := hr₂_prime.pos
    have hσ_mul : σ 1 (P.m ^ 2) = σ 1 ((q * r₁ * r₂) ^ 2) * σ 1 (c₀ ^ 2) := by
      rw [hm_fac, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)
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
  have hp_dvd_quad_save : P.p ∣ q ^ 2 + q + 1 := hp_dvd_quad
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    rw [hm_fac, mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (((hcop_qr₂.mul_left hcop_r₁r₂).pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr₁.pow_left 2).pow_right 2)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_p2 hq_prime, hk]; ring
  have hr1sq_dvd_idx : r₁ ^ 2 ∣ P.index := by
    have hr1sq_m2 : r₁ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₁_mem) 2
    exact ((hr₁_prime.coprime_iff_not_dvd.mpr hr₁_nh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hr1sq_m2)
  have hr1sq_dvd : r₁ ^ 2 ∣ k * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    have hcop : Nat.Coprime (r₁ ^ 2) (σ 1 (r₁ ^ 2)) := (coprime_prime_sigma_one_prime_pow hr₁_prime 2).pow_left 2
    have h1 : r₁ ^ 2 ∣ σ 1 (r₁ ^ 2) * (k * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2)) := by
      rw [show σ 1 (r₁ ^ 2) * (k * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2)) = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) by ring,
        ← hidx_eq]; exact hr1sq_dvd_idx
    exact hcop.dvd_of_dvd_mul_left h1
  by_cases hr1_k : r₁ ∣ k
  · -- Subcase A: r₁ | k => p < 9*q => p^6 < 472392*n => rad^12 < n^7 => rad^18 < n^11
    have hr1_le_k : r₁ ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) hr1_k
    have hp_9q : P.p < 9 * q := by
      have h2pr1 : 2 * (P.p * r₁) < 3 * q ^ 2 := by
        have h1 : P.p * r₁ ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_p2 hq_prime, hk]; exact Nat.mul_le_mul_left P.p hr1_le_k
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_p2 hq_prime hq_odd 2)
      have hmul : q * P.p < q * (9 * q) := by
        calc q * P.p = P.p * q := by ring
          _ < P.p * (6 * r₁) := Nat.mul_lt_mul_of_pos_left hq_lt_6r₁ P.hp_prime.pos
          _ = 3 * (2 * (P.p * r₁)) := by ring
          _ < 3 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2pr1 (by decide)
          _ = q * (9 * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp6 : P.p ^ 6 < 472392 * n := by
      have h4 := Nat.pow_lt_pow_left hp_9q (by decide : 4 ≠ 0)
      calc P.p ^ 6 = P.p ^ 4 * P.p ^ 2 := by ring
        _ < (9 * q) ^ 4 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos P.hp_prime.pos 2)
        _ = 6561 * (q ^ 4 * P.p) * P.p := by ring
        _ < 6561 * (72 * P.m ^ 2) * P.p :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq4p_72 (by norm_num)) P.hp_prime.pos
        _ = 472392 * (P.p * P.m ^ 2) := by ring
        _ = 472392 * n := by rw [← hn1]
    have h12 : (radical n) ^ 12 < n ^ 7 := by
      have h6 := Nat.pow_le_pow_left h225 6
      have hmul : 225 ^ 6 * (radical n) ^ 12 < 472392 * n ^ 7 := by
        calc 225 ^ 6 * (radical n) ^ 12 = (225 * (radical n) ^ 2) ^ 6 := by ring
          _ ≤ (P.p * n) ^ 6 := h6
          _ = P.p ^ 6 * n ^ 6 := by ring
          _ < (472392 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp6 (pow_pos hperf.2 6)
          _ = 472392 * n ^ 7 := by ring
      have hc : 472392 ≤ 225 ^ 6 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    have hpow := Nat.pow_lt_pow_left h12 (by decide : 3 ≠ 0)
    have h2 : ((radical n) ^ 18) ^ 2 < (n ^ 11) ^ 2 := by
      calc ((radical n) ^ 18) ^ 2 = ((radical n) ^ 12) ^ 3 := by ring
        _ < (n ^ 7) ^ 3 := hpow
        _ = n ^ 21 := by ring
        _ ≤ n ^ 22 := Nat.pow_le_pow_right hperf.2 (by decide)
        _ = (n ^ 11) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  · have hr1sq_sc : r₁ ^ 2 ∣ σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
      have hcop : Nat.Coprime (r₁ ^ 2) k := (hr₁_prime.coprime_iff_not_dvd.mpr hr1_k).pow_left 2
      have h1 : r₁ ^ 2 ∣ k * (σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2)) := by rwa [mul_assoc] at hr1sq_dvd
      exact hcop.dvd_of_dvd_mul_left h1
    have hr1sq_nr2 : ¬ (r₁ ^ 2 ∣ σ 1 (r₂ ^ 2)) := by
      intro hsq
      have hqr12 : q * r₁ ^ 2 ∣ r₂ ^ 2 + r₂ + 1 :=
        (hcop_qr₁.pow_right 2).mul_dvd_of_dvd_of_dvd hd2 (sigma_one_prime_sq_p2 hr₂_prime ▸ hsq)
      have hle := Nat.le_of_dvd (by omega) hqr12
      have hr2_gt : r₂ ^ 2 + r₂ + 1 < 2 * r₂ ^ 2 := by
        have hr2_3 : 3 ≤ r₂ := by have := hr₁_prime.two_le; omega
        have : 3 * r₂ ≤ r₂ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r₂ hr2_3
        omega
      have h16r2 : 16 * r₂ ^ 2 < 9 * q ^ 2 := by
        have h := Nat.pow_lt_pow_left h4r₂_lt (by decide : 2 ≠ 0)
        calc 16 * r₂ ^ 2 = (4 * r₂) ^ 2 := by ring
          _ < (3 * q) ^ 2 := h
          _ = 9 * q ^ 2 := by ring
      have h8r12 : 8 * r₁ ^ 2 < 9 * q := by
        have hmul : q * (8 * r₁ ^ 2) < q * (9 * q) := by
          calc q * (8 * r₁ ^ 2) = 8 * (q * r₁ ^ 2) := by ring
            _ ≤ 8 * (r₂ ^ 2 + r₂ + 1) := Nat.mul_le_mul_left 8 hle
            _ < 8 * (2 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2_gt (by decide)
            _ = 16 * r₂ ^ 2 := by ring
            _ < 9 * q ^ 2 := h16r2
            _ = q * (9 * q) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hr1_le6 : r₁ ≤ 6 := by
        have h1 : 8 * r₁ ^ 2 < 54 * r₁ := by omega
        by_contra hgt; push Not at hgt
        have h2 : 7 * r₁ ≤ r₁ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r₁ (by omega)
        omega
      have hr1_cases : r₁ = 3 ∨ r₁ = 5 := by have := hr₁_prime.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
      rcases hr1_cases with rfl | rfl
      · have hq13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hd1; omega
      · have hq31 : q = 31 := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hd1
        rw [hq31] at hp_dvd_quad_save
        rcases P.hp_prime.dvd_mul.mp (by simpa only [show 31 ^ 2 + 31 + 1 = 3 * 331 by decide] using hp_dvd_quad_save) with h3 | h331
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h331; have := P.hp4; omega
    have hr1_c0 : r₁ ∣ σ 1 (c₀ ^ 2) := by
      by_cases hr1_r2 : r₁ ∣ σ 1 (r₂ ^ 2)
      · obtain ⟨w, hw⟩ := hr1_r2
        have hnw : ¬ (r₁ ∣ w) := fun h ↦ hr1sq_nr2 (by rw [sq, hw]; exact mul_dvd_mul_left r₁ h)
        have h1 : r₁ * r₁ ∣ r₁ * (w * σ 1 (c₀ ^ 2)) := by rw [← sq, ← mul_assoc, ← hw]; exact hr1sq_sc
        exact (hr₁_prime.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hr₁_prime.pos).mp h1)
      · exact dvd_trans (dvd_pow_self r₁ (by decide))
          (((hr₁_prime.coprime_iff_not_dvd.mpr hr1_r2).pow_left 2).dvd_of_dvd_mul_left hr1sq_sc)
    have hr1_lt_2c0 : r₁ < 2 * c₀ ^ 2 := by
      have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
          ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr1_c0) hσc0_lt
    have hq7 : q ^ 7 < 1728 * P.m ^ 2 := by
      have hq_pos := hq_prime.pos; have hr1_pos := hr₁_prime.pos; have hr2_pos := hr₂_prime.pos
      have hq3 := Nat.pow_lt_pow_left hq_lt_6r₁ (by decide : 3 ≠ 0)
      have hq2 := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
      have h1 : q ^ 3 < 216 * r₁ ^ 3 := by calc q ^ 3 < (6 * r₁) ^ 3 := hq3
                                              _ = 216 * r₁ ^ 3 := by ring
      have h2 : q ^ 2 < 4 * r₂ ^ 2 := by calc q ^ 2 < (2 * r₂) ^ 2 := hq2
                                            _ = 4 * r₂ ^ 2 := by ring
      calc q ^ 7 = q ^ 2 * q ^ 3 * q ^ 2 := by ring
        _ < q ^ 2 * (216 * r₁ ^ 3) * (4 * r₂ ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h1 (pow_pos hq_prime.pos 2)) h2
        _ = 864 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₁ := by ring
        _ < 864 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr1_lt_2c0 (by positivity)
        _ = 1728 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
        _ = 1728 * P.m ^ 2 := by rw [← hm_fac]
    have hp9 : P.p ^ 9 < 51018336 * n ^ 2 := by
      have h7 := Nat.pow_lt_pow_left h2p_q2 (by decide : 7 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hq7 (by decide : 2 ≠ 0)
      have hmul : 128 * P.p ^ 9 < 128 * (51018336 * n ^ 2) := by
        calc 128 * P.p ^ 9 = (2 * P.p) ^ 7 * P.p ^ 2 := by ring
          _ < (3 * q ^ 2) ^ 7 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h7 (pow_pos P.hp_prime.pos 2)
          _ = 2187 * (q ^ 7) ^ 2 * P.p ^ 2 := by ring
          _ < 2187 * (1728 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos P.hp_prime.pos 2)
          _ = 128 * (51018336 * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = 128 * (51018336 * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h9 := Nat.pow_le_pow_left h225 9
    have hmul : 225 ^ 9 * (radical n) ^ 18 < 51018336 * n ^ 11 := by
      calc 225 ^ 9 * (radical n) ^ 18 = (225 * (radical n) ^ 2) ^ 9 := by ring
        _ ≤ (P.p * n) ^ 9 := h9
        _ = P.p ^ 9 * n ^ 9 := by ring
        _ < (51018336 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp9 (pow_pos hperf.2 9)
        _ = 51018336 * n ^ 11 := by ring
    have hc : 51018336 ≤ 225 ^ 9 := by norm_num
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)

/-- **[Bloc 2 — Thm 7 (`C2(t = q)` → `rad^5 < n^3` & `C2(t = r_1)` → `rad^18 < n^11`, ZÉRO `10^17`)]** -/
theorem odd_perfect_radical_sub_five_eighths_of_c2_t_eq_q_or_r1_probe
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (_hf₁1 : P.m.factorization r₁ = 1) (_hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂) (hq17 : 17 ≤ q)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_lt_2r₂ : q < 2 * r₂)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hq3p : q ^ 3 * P.p < 4 * P.m ^ 2) :
    (r₂ ∣ q ^ 2 + q + 1 → (radical n) ^ 5 < n ^ 3) ∧
    (r₂ ∣ r₁ ^ 2 + r₁ + 1 → (radical n) ^ 18 < n ^ 11) := by
  have hm_pos : 0 < P.m := m_pos_p2 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_p2 P hα1
  have h225 := radical_sq_le_225_p2 hodd hperf P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_p2 hodd P hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hPpos := P.hp_prime.pos; have hQpos := hq_prime.pos; have hR1pos := hr₁_prime.pos; have hR2pos := hr₂_prime.pos
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_p2 hq_prime
    rwa [hσq] at hp_dvd_σq
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have h1 : P.p ≤ σ 1 (q ^ 2) := by rw [sigma_one_prime_sq_p2 hq_prime]; exact Nat.le_of_dvd (by omega) hp_dvd_quad
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_p2 hq_prime hq_odd 2)
  refine ⟨fun hr₂_q ↦ ?_, fun hr₂_r₁ ↦ ?_⟩
  · -- t = q: 2*p < 5*q & q^3*p < 4*m^2 => 2*p^5 < 125*n => rad^5 < n^3!
    have hr₂_nep : r₂ ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr₂_mem)
    have hpr₂_le : P.p * r₂ ≤ q ^ 2 + q + 1 :=
      Nat.le_of_dvd (by omega) (((Nat.coprime_primes P.hp_prime hr₂_prime).mpr hr₂_nep.symm).mul_dvd_of_dvd_of_dvd hp_dvd_quad hr₂_q)
    have h2p_5q : 2 * P.p < 5 * q := by
      have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
      have hmul : q * (2 * P.p) < q * (5 * q) := by
        calc q * (2 * P.p) = (2 * P.p) * q := by ring
          _ < (2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (by positivity)
          _ = 4 * (P.p * r₂) := by ring
          _ ≤ 4 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 4 hpr₂_le
          _ < 5 * q ^ 2 := by omega
          _ = q * (5 * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2p5 : 2 * P.p ^ 5 < 125 * n := by
      have h3 := Nat.pow_lt_pow_left h2p_5q (by decide : 3 ≠ 0)
      have hmul : 4 * (2 * P.p ^ 5) < 4 * (125 * n) := by
        calc 4 * (2 * P.p ^ 5) = (2 * P.p) ^ 3 * P.p ^ 2 := by ring
          _ < (5 * q) ^ 3 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos P.hp_prime.pos 2)
          _ = 125 * (q ^ 3 * P.p) * P.p := by ring
          _ < 125 * (4 * P.m ^ 2) * P.p :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq3p (by decide)) P.hp_prime.pos
          _ = 4 * (125 * (P.p * P.m ^ 2)) := by ring
          _ = 4 * (125 * n) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h5 := Nat.pow_le_pow_left h225 5
    have hmul : 2 * 225 ^ 5 * (radical n) ^ 10 < 125 * n ^ 6 := by
      calc 2 * 225 ^ 5 * (radical n) ^ 10 = 2 * (225 * (radical n) ^ 2) ^ 5 := by ring
        _ ≤ 2 * (P.p * n) ^ 5 := Nat.mul_le_mul_left 2 h5
        _ = (2 * P.p ^ 5) * n ^ 5 := by ring
        _ < (125 * n) * n ^ 5 := Nat.mul_lt_mul_of_pos_right h2p5 (pow_pos hperf.2 5)
        _ = 125 * n ^ 6 := by ring
    have hc : 125 ≤ 2 * 225 ^ 5 := by norm_num
    have h10 : ((radical n) ^ 5) ^ 2 < (n ^ 3) ^ 2 := by
      simpa only [show ((radical n) ^ 5) ^ 2 = (radical n) ^ 10 by ring, show (n ^ 3) ^ 2 = n ^ 6 by ring] using
        Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h10
  · -- t = r₁: q < r₁ < r₂ => r₁*r₂ > q^2 > h => ¬(r₁ ∣ h) => q^5*p < 2*m^2 => rad^18 < n^11!
    have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
    have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
    have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
    have hqr₂_le : q * r₂ ≤ r₁ ^ 2 + r₁ + 1 :=
      Nat.le_of_dvd (by omega) (hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 hr₂_r₁)
    have hq_lt_r₁ : q < r₁ := by
      have h1 : q * r₂ < (r₁ + 1) * r₂ := by
        have : r₁ * r₁ + r₁ ≤ r₁ * r₂ := by
          calc r₁ * r₁ + r₁ = r₁ * (r₁ + 1) := by ring
            _ ≤ r₁ * r₂ := Nat.mul_le_mul_left r₁ hlt
        calc q * r₂ ≤ r₁ ^ 2 + r₁ + 1 := hqr₂_le
          _ = r₁ * r₁ + r₁ + 1 := by ring
          _ < r₁ * r₂ + r₂ := by omega
          _ = (r₁ + 1) * r₂ := by ring
      have := Nat.lt_of_mul_lt_mul_right h1
      omega
    have hq_lt_r₂ : q < r₂ := lt_trans hq_lt_r₁ hlt
    have hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2) := by
      intro hr₁_h
      have hr₁r₂_h : r₁ * r₂ ∣ P.s * P.v ^ 2 := hcop_r₁r₂.mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h
      have hle : 2 * (r₁ * r₂) ≤ q ^ 2 + q + 2 := by
        have h1 := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hr₁r₂_h
        have hp_le : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
        omega
      have hq2_lt : q ^ 2 < r₁ * r₂ := by
        rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hq_lt_r₁ hq_lt_r₂
      have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
      omega
    have hqr12_dvd : q * r₁ * r₂ ∣ P.m :=
      (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd
        (hcop_qr₁.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem))
        (Nat.dvd_of_mem_primeFactors hr₂_mem)
    set c₀ : ℕ := P.m / (q * r₁ * r₂)
    have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr12_dvd).symm
    have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
    have hh_dvd : P.s * P.v ^ 2 ∣ r₂ * c₀ ^ 2 := by
      have hm2_fac : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2)) := by
        have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2)) := by rw [hm_fac]; ring
        rw [← this, hm2_eq]; exact dvd_mul_right _ _
      have hnoq := ((hq_prime.coprime_iff_not_dvd.mpr hq_nh).symm.pow_right 2).dvd_of_dvd_mul_left hm2_fac
      have hnor1 := ((hr₁_prime.coprime_iff_not_dvd.mpr hr₁_nh).symm.pow_right 2).dvd_of_dvd_mul_left hnoq
      obtain ⟨u, hu⟩ := hr₂_h
      have hnr2_u : ¬ (r₂ ∣ u) := fun h ↦ hr₂_sq_nh (by rw [sq, hu]; exact mul_dvd_mul_left r₂ h)
      have h1 : r₂ * u ∣ r₂ * (r₂ * c₀ ^ 2) := by rw [← mul_assoc, ← sq, ← hu]; exact hnor1
      have h2 : u ∣ r₂ * c₀ ^ 2 := (Nat.mul_dvd_mul_iff_left hr₂_prime.pos).mp h1
      have h3 : u ∣ c₀ ^ 2 := (hr₂_prime.coprime_iff_not_dvd.mpr hnr2_u).symm.dvd_of_dvd_mul_left h2
      rw [hu]; exact mul_dvd_mul_left r₂ h3
    have hh_le : P.s * P.v ^ 2 ≤ r₂ * c₀ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd
    have hq5p : q ^ 5 * P.p < 2 * P.m ^ 2 := by
      have hq3_lt : q ^ 3 < r₁ ^ 2 * r₂ := by
        calc q ^ 3 = q ^ 2 * q := by ring
          _ < r₁ ^ 2 * r₂ := Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hq_lt_r₁ (by decide : 2 ≠ 0)) hq_lt_r₂
      calc q ^ 5 * P.p = (q ^ 2 * P.p) * q ^ 3 := by ring
        _ < (q ^ 2 * P.p) * (r₁ ^ 2 * r₂) := Nat.mul_lt_mul_of_pos_left hq3_lt (by positivity)
        _ = (q ^ 2 * r₁ ^ 2 * r₂) * P.p := by ring
        _ < (q ^ 2 * r₁ ^ 2 * r₂) * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
        _ = 2 * q ^ 2 * r₁ ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
        _ ≤ 2 * q ^ 2 * r₁ ^ 2 * r₂ * (r₂ * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
        _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
        _ = 2 * P.m ^ 2 := by rw [← hm_fac]
    have h8p9 : 8 * P.p ^ 9 < 243 * n ^ 2 := by
      have h5 := Nat.pow_lt_pow_left h2p_q2 (by decide : 5 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hq5p (by decide : 2 ≠ 0)
      have hmul : 4 * (8 * P.p ^ 9) < 4 * (243 * n ^ 2) := by
        calc 4 * (8 * P.p ^ 9) = (2 * P.p) ^ 5 * P.p ^ 4 := by ring
          _ < (3 * q ^ 2) ^ 5 * P.p ^ 4 := Nat.mul_lt_mul_of_pos_right h5 (pow_pos P.hp_prime.pos 4)
          _ = 243 * (q ^ 5 * P.p) ^ 2 * P.p ^ 2 := by ring
          _ < 243 * (2 * P.m ^ 2) ^ 2 * P.p ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos P.hp_prime.pos 2)
          _ = 4 * (243 * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = 4 * (243 * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h9 := Nat.pow_le_pow_left h225 9
    have hmul : 8 * 225 ^ 9 * (radical n) ^ 18 < 243 * n ^ 11 := by
      calc 8 * 225 ^ 9 * (radical n) ^ 18 = 8 * (225 * (radical n) ^ 2) ^ 9 := by ring
        _ ≤ 8 * (P.p * n) ^ 9 := Nat.mul_le_mul_left 8 h9
        _ = (8 * P.p ^ 9) * n ^ 9 := by ring
        _ < (243 * n ^ 2) * n ^ 9 := Nat.mul_lt_mul_of_pos_right h8p9 (pow_pos hperf.2 9)
        _ = 243 * n ^ 11 := by ring
    have hc : 243 ≤ 8 * 225 ^ 9 := by norm_num
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hmul)

/-- **[Bloc 2 — Thm 8 (`C2(r_2 ∤ h)` → `rad^18 < n^11`, ZÉRO `10^17`)]** -/
theorem odd_perfect_radical_sub_five_eighths_of_c2_r2_ndvd_h_probe
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂) (hq17 : 17 ≤ q)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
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
  have hPpos := P.hp_prime.pos; have hQpos := hq_prime.pos; have hR1pos := hr₁_prime.pos; have hR2pos := hr₂_prime.pos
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
  have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_fac; omega
  have hcop_c0 : Nat.Coprime (q * r₁ * r₂) c₀ := by
    have hnq : ¬ (q ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : q ^ 2 ∣ P.m := ⟨r₁ * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hq_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr1 : ¬ (r₁ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₁ ^ 2 ∣ P.m := ⟨q * r₂ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₁_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    have hnr2 : ¬ (r₂ ∣ c₀) := fun ⟨w, hw⟩ ↦ by
      have h2 : r₂ ^ 2 ∣ P.m := ⟨q * r₁ * w, by rw [hm_fac, hw]; ring⟩
      have := (hr₂_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp h2; omega
    exact ((hq_prime.coprime_iff_not_dvd.mpr hnq).mul_left (hr₁_prime.coprime_iff_not_dvd.mpr hnr1)).mul_left
      (hr₂_prime.coprime_iff_not_dvd.mpr hnr2)
  have hσc0_lt : σ 1 (c₀ ^ 2) < 2 * c₀ ^ 2 := by
    have hσ_mul : σ 1 (P.m ^ 2) = σ 1 ((q * r₁ * r₂) ^ 2) * σ 1 (c₀ ^ 2) := by
      rw [hm_fac, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)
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
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    rw [hm_fac, mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_c0.pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (((hcop_qr₂.mul_left hcop_r₁r₂).pow_left 2).pow_right 2)]
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop_qr₁.pow_left 2).pow_right 2)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_p2 hq_prime, hk]; ring
  have hr2sq_dvd_idx : r₂ ^ 2 ∣ P.index := by
    have hr2sq_m2 : r₂ ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₂_mem) 2
    exact ((hr₂_prime.coprime_iff_not_dvd.mpr hr₂_nh).pow_left 2).dvd_of_dvd_mul_left (hm2_eq ▸ hr2sq_m2)
  have hr2sq_dvd : r₂ ^ 2 ∣ k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) := by
    have hcop_r2σ : Nat.Coprime (r₂ ^ 2) (σ 1 (r₂ ^ 2)) := (coprime_prime_sigma_one_prime_pow hr₂_prime 2).pow_left 2
    have h1 : r₂ ^ 2 ∣ σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) := by
      rw [show σ 1 (r₂ ^ 2) * (k * σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) = k * σ 1 (r₁ ^ 2) * σ 1 (r₂ ^ 2) * σ 1 (c₀ ^ 2) by ring,
        ← hidx_eq]; exact hr2sq_dvd_idx
    exact hcop_r2σ.dvd_of_dvd_mul_left h1
  by_cases hr2_k : r₂ ∣ k
  · have hr2_le_k : r₂ ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega) hr2_k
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
  · have hr2sq_sc : r₂ ^ 2 ∣ σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2) := by
      have hcop : Nat.Coprime (r₂ ^ 2) k := (hr₂_prime.coprime_iff_not_dvd.mpr hr2_k).pow_left 2
      have h1 : r₂ ^ 2 ∣ k * (σ 1 (r₁ ^ 2) * σ 1 (c₀ ^ 2)) := by rwa [mul_assoc] at hr2sq_dvd
      exact hcop.dvd_of_dvd_mul_left h1
    have hq7_lt : q ^ 7 < 48 * P.m ^ 2 := by
      by_cases hr2_r1 : r₂ ∣ σ 1 (r₁ ^ 2)
      · have hqr2_le : q * r₂ ≤ r₁ ^ 2 + r₁ + 1 :=
          Nat.le_of_dvd (by omega) (hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_p2 hr₁_prime ▸ hr2_r1))
        have hq_lt_r1 : q < r₁ := by
          have h1 : q * r₂ < (r₁ + 1) * r₂ := by
            have : r₁ * r₁ + r₁ ≤ r₁ * r₂ := by
              calc r₁ * r₁ + r₁ = r₁ * (r₁ + 1) := by ring
                _ ≤ r₁ * r₂ := Nat.mul_le_mul_left r₁ hlt
            calc q * r₂ ≤ r₁ ^ 2 + r₁ + 1 := hqr2_le
              _ = r₁ * r₁ + r₁ + 1 := by ring
              _ < r₁ * r₂ + r₂ := by omega
              _ = (r₁ + 1) * r₂ := by ring
          have := Nat.lt_of_mul_lt_mul_right h1; omega
        have hr2_sq_ndvd : ¬ (r₂ ^ 2 ∣ σ 1 (r₁ ^ 2)) := by
          intro hsq
          have hle := Nat.le_of_dvd (by omega) ((hcop_qr₂.pow_right 2).mul_dvd_of_dvd_of_dvd hd1 (sigma_one_prime_sq_p2 hr₁_prime ▸ hsq))
          have hr1_lt : r₁ ^ 2 + r₁ + 1 < 2 * r₂ ^ 2 := by
            have : r₁ ^ 2 < r₂ ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
            have : r₂ ≤ r₂ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left r₂ hr₂_prime.pos
            omega
          have : 2 * r₂ ^ 2 ≤ q * r₂ ^ 2 := Nat.mul_le_mul_right _ (by omega)
          omega
        have hr2_c0 : r₂ ∣ σ 1 (c₀ ^ 2) := by
          obtain ⟨w, hw⟩ := hr2_r1
          have hnw : ¬ (r₂ ∣ w) := fun h ↦ hr2_sq_ndvd (by rw [sq, hw]; exact mul_dvd_mul_left r₂ h)
          have h1 : r₂ * r₂ ∣ r₂ * (w * σ 1 (c₀ ^ 2)) := by rw [← sq, ← mul_assoc, ← hw]; exact hr2sq_sc
          exact (hr₂_prime.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hr₂_prime.pos).mp h1)
        have hr2_lt_2c0 : r₂ < 2 * c₀ ^ 2 := by
          have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
              ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
          exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr2_c0) hσc0_lt
        have hq_lt_r2 : q < r₂ := lt_trans hq_lt_r1 hlt
        calc q ^ 7 = q ^ 2 * q ^ 2 * q ^ 3 := by ring
          _ < q ^ 2 * r₁ ^ 2 * r₂ ^ 3 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq_lt_r1 (by decide : 2 ≠ 0)) (pow_pos hq_prime.pos 2))
                (Nat.pow_lt_pow_left hq_lt_r2 (by decide : 3 ≠ 0))
          _ = (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₂ := by ring
          _ < (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2_lt_2c0 (by positivity)
          _ = 2 * P.m ^ 2 := by rw [hm_fac]; ring
          _ ≤ 48 * P.m ^ 2 := Nat.mul_le_mul_right _ (by decide)
      · have hr2sq_c0 : r₂ ^ 2 ∣ σ 1 (c₀ ^ 2) :=
          ((hr₂_prime.coprime_iff_not_dvd.mpr hr2_r1).pow_left 2).dvd_of_dvd_mul_left hr2sq_sc
        have hr2sq_lt : r₂ ^ 2 < 2 * c₀ ^ 2 := by
          have hσ_pos : 0 < σ 1 (c₀ ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun _ hx ↦ Nat.pos_of_mem_divisors hx)
              ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hc₀_pos 2).ne'⟩⟩
          exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hr2sq_c0) hσc0_lt
        have hq4 : q ^ 4 < 16 * r₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
          calc q ^ 4 < (2 * r₂) ^ 4 := h
            _ = 16 * r₂ ^ 4 := by ring
        have hmul : 2 * q ^ 7 < 2 * (48 * P.m ^ 2) := by
          calc 2 * q ^ 7 = q ^ 2 * (2 * q) * q ^ 4 := by ring
            _ < q ^ 2 * (3 * r₁ ^ 2) * (16 * r₂ ^ 4) :=
                Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h2q_3r1 (pow_pos hq_prime.pos 2)) hq4
            _ = 48 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * r₂ ^ 2 := by ring
            _ < 48 * (q ^ 2 * r₁ ^ 2 * r₂ ^ 2) * (2 * c₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hr2sq_lt (by positivity)
            _ = 2 * (48 * P.m ^ 2) := by rw [hm_fac]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
    have hp9 : P.p ^ 9 < 39366 * n ^ 2 := by
      have h7 := Nat.pow_lt_pow_left h2p_q2 (by decide : 7 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hq7_lt (by decide : 2 ≠ 0)
      have hmul : 128 * P.p ^ 9 < 128 * (39366 * n ^ 2) := by
        calc 128 * P.p ^ 9 = (2 * P.p) ^ 7 * P.p ^ 2 := by ring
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
    run_probe("SONDE 1 (Blocs 0-1: 3481/3541 + 49/19 & 361/127 + H2a 6-case -> rad^50 < n^31)", PROBE_1)
    run_probe("SONDE 2 (Bloc 2: C2 6/7 sub-5/8 ZERO 10^17 + C2(2d-iii) 1.06B & e_t>=2 -> rad^32 < n^19)", PROBE_2)


if __name__ == "__main__":
    main()
