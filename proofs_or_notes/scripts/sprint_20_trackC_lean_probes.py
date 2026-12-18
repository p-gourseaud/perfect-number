#!/usr/bin/env python3
"""
Sprint 20 — Track C Lean v4.37.0 Isolated Probes (lake env lean --stdin)
STRICTLY READ-ONLY on the repo; NEVER runs `lake build`.
Every probe runs in Lean v4.37.0 `module` mode with `-DwarningAsError=true`.

  Sonde 1 : Imports & exact signatures (#check) across Strategy.Proofs.* + PerfectNumber.Basic.
  Sonde 2 : Full zero-sorry prototypes of:
            (i)  generalized telescoping abundance lemma for Case C1
                 `∏ r ∈ S, σ 1 (r ^ (2 * e r)) < 2 * (∏ r ∈ S, r ^ e r) ^ 2`;
            (ii) `k ≠ q^2` & `v_q(m) = 3 → 3 * q^2 * radical n ≤ P.p * P.m` via
                 `EvenExponentsTight.no_odd_perfect_hagis_mcdaniel_cubic`;
            (iii) T4 threshold `P.α = 1 ∧ P.m ≤ 11 * P.p → 2 ≤ P.m.factorization q`
                  via `d' ≥ 403` (`kuhnel_omega_ge_six`).
  Sonde 3 : `euclid_euler` availability in `PerfectNumber.Basic` vs Mathlib v4.37.0,
            plus self-contained zero-sorry proofs of `rad(n)^8 ≤ 216 * n^5` (n ≥ 19 shortcut)
            and `Even n → Nat.Perfect n → 496 < n → (radical n)^8 < n^5` (4096 shortcut,
            both with and without `PerfectNumber.Basic`).
"""

from __future__ import annotations

import subprocess
import sys
import time


def run_lean_probe(name: str, code: str, timeout: int = 120) -> Tuple_res:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        input=code,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    dt = time.perf_counter() - t0
    status = "OK" if proc.returncode == 0 else f"KO (exit {proc.returncode})"
    print("=" * 92)
    print(f"[{name}] -> {status} in {dt:.3f}s")
    print("=" * 92)
    if proc.stdout.strip():
        print("--- STDOUT ---")
        print(proc.stdout.rstrip())
    if proc.stderr.strip():
        print("--- STDERR ---")
        print(proc.stderr.rstrip())
    return (proc.returncode, dt, proc.stdout, proc.stderr)


Tuple_res = tuple


SONDE_1 = r"""module

public import Strategy.Proofs.RadicalRegimeTight
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.EvenExponentsTight
public import Strategy.Proofs.OmegaSixComplete
public import PerfectNumber.Basic

public section

open Strategy.Proofs Assumptions Assumptions.Proofs PerfectNumber

#check @odd_perfect_radical_five_eighths_of_branch_H
#check @odd_perfect_radical_five_eighths_of_case_C2
#check @radical_m_quotient_and_alpha_ge_five_tight
#check @no_odd_perfect_below_10_pow_17
#check @m_ge_984555
#check @alpha_one_index_ge_1136867
#check @kuhnel_omega_ge_six
#check @no_odd_perfect_hagis_mcdaniel_cubic
#check @alpha_one_unique_euler_generator
#check @fifteen_mul_radical_m_le
#check @even_perfect_radical_sq_lt_eight_mul
#check @abundancy_radical_totient_bound
#check @omega_and_radical_eq_of_params
#check @radical_dvd_self
#check @sigma_one_eq_prod_primeFactors
#check @prime_factor_cube_lt_three_mul
#check @one_add_pred_mul_sigma_one_prime_pow
#check @sigma_one_prime_pow
#check @coprime_prime_sigma_one_prime_pow
#check @eq_two_pow_mul_prime_mersenne_of_even_perfect
#check @euclid_euler

end
"""


SONDE_2 = r"""module

public import Strategy.Proofs.RadicalRegimeTight
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.EvenExponentsTight
public import Strategy.Proofs.OmegaSixComplete
import Mathlib.Tactic.NormNum.Prime

public section

namespace ProbeSprint20

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

/-- Auxiliaire : `σ 1 (P.m ^ 2) < 2 * P.m ^ 2` pour tout nombre parfait impair. -/
theorem sigma_m_sq_lt_two_mul_m_sq_probe {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpα_pos : 0 < P.p ^ P.α := pow_pos P.hp_prime.pos P.α
  have hα_ne0 : P.α ≠ 0 := by have := P.hα4; omega
  have hcop : Nat.Coprime (P.p ^ P.α) (P.m ^ 2) := (P.hcop.pow_left P.α).pow_right 2
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσ_mul : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * P.p ^ P.α * P.m ^ 2 := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, ← P.hn_eq, hσn]
    conv_lhs => rw [P.hn_eq]
    ring
  have hσp_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
    rw [sigma_one_prime_pow P.hp_prime]
    have h0 : 0 ∈ Finset.range (P.α + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hα_mem : P.α ∈ Finset.range (P.α + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hsub : ({0, P.α} : Finset ℕ) ⊆ Finset.range (P.α + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact hα_mem
    have hsum_le : ∑ i ∈ ({0, P.α} : Finset ℕ), P.p ^ i ≤ ∑ i ∈ Finset.range (P.α + 1), P.p ^ i :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (Ne.symm hα_ne0), pow_zero] at hsum_le
    omega
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hm_pos 2).ne'⟩⟩
  have hlt : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
    calc
      P.p ^ P.α * σ 1 (P.m ^ 2) < σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) :=
          Nat.mul_lt_mul_of_pos_right hσp_gt hσm_pos
      _ = 2 * P.p ^ P.α * P.m ^ 2 := hσ_mul
      _ = P.p ^ P.α * (2 * P.m ^ 2) := by ring
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Monotonie de l'abondance sur les puissances d'un premier :
`σ 1 (r ^ a) * r ^ (b - a) ≤ σ 1 (r ^ b)` pour `a ≤ b`. -/
theorem sigma_prime_pow_mul_le_of_le_probe {r a b : ℕ} (hr : r.Prime) (hab : a ≤ b) :
    σ 1 (r ^ a) * r ^ (b - a) ≤ σ 1 (r ^ b) := by
  rw [sigma_one_prime_pow hr, sigma_one_prime_pow hr, Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range (a + 1), r ^ i * r ^ (b - a) = r ^ (i + (b - a)) :=
    fun i _ ↦ (pow_add r i (b - a)).symm
  rw [Finset.sum_congr rfl hterm]
  have h1 : ∑ i ∈ Finset.range (a + 1), r ^ (i + (b - a)) =
      ∑ j ∈ (Finset.range (a + 1)).image (· + (b - a)), r ^ j := by
    symm
    exact Finset.sum_image fun x _ y _ hxy ↦ Nat.add_right_cancel hxy
  rw [h1]
  refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi ⊢
  omega

/-- **Lemme clé d'abondance télescopique généralisée (Cas C1)** :
Pour tout sous-ensemble `S ⊆ P.m.primeFactors` et toute fonction d'exposants `e` avec
`∀ r ∈ S, e r ≤ P.m.factorization r`, on a
`∏ r ∈ S, σ 1 (r ^ (2 * e r)) < 2 * (∏ r ∈ S, r ^ e r) ^ 2`.
(Couvre à la fois `S = L.toFinset` avec `e r = 1` et `S = insert t L.toFinset` avec `e t = v_t(m)` !) -/
theorem subset_prod_sigma_lt_two_mul_sq_probe {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (S : Finset ℕ) (hS : S ⊆ P.m.primeFactors)
    (e : ℕ → ℕ) (he : ∀ r ∈ S, e r ≤ P.m.factorization r) :
    ∏ r ∈ S, σ 1 (r ^ (2 * e r)) < 2 * (∏ r ∈ S, r ^ e r) ^ 2 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  have hσ_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := sigma_m_sq_lt_two_mul_m_sq_probe hperf P
  have hσm_prod :
      σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm0), Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
  have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 hm0)]
    rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
  set T : Finset ℕ := P.m.primeFactors \ S
  set C₁ : ℕ := ∏ r ∈ S, r ^ (2 * (P.m.factorization r - e r))
  set C₂ : ℕ := ∏ r ∈ T, r ^ (2 * P.m.factorization r)
  have hC₁_pos : 0 < C₁ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (hS hr)).pos _
  have hC₂_pos : 0 < C₂ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).pos _
  have hS_le : (∏ r ∈ S, σ 1 (r ^ (2 * e r))) * C₁ ≤
      ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by
    dsimp only [C₁]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun r hr ↦ ?_
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (hS hr)
    have hle : 2 * e r ≤ 2 * P.m.factorization r := Nat.mul_le_mul_left 2 (he r hr)
    have hsub : 2 * P.m.factorization r - 2 * e r = 2 * (P.m.factorization r - e r) := by omega
    rw [← hsub]
    exact sigma_prime_pow_mul_le_of_le_probe hr_p hle
  have hT_le : C₂ ≤ ∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r)) := by
    dsimp only [C₂]
    refine Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun r hr ↦ ?_
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hr_p.pos _).ne'⟩)
  have hS_eq : (∏ r ∈ S, r ^ e r) ^ 2 * C₁ = ∏ r ∈ S, r ^ (2 * P.m.factorization r) := by
    dsimp only [C₁]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    have := he r hr
    omega
  have hm2_split : (∏ r ∈ S, r ^ e r) ^ 2 * (C₁ * C₂) = P.m ^ 2 := by
    rw [← mul_assoc, hS_eq, hm2_prod, ← Finset.prod_sdiff hS]
    dsimp only [C₂, T]
    ring
  have hσ_split : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) *
      (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) = σ 1 (P.m ^ 2) := by
    rw [hσm_prod, ← Finset.prod_sdiff hS, mul_comm]
  have hmul : (∏ r ∈ S, σ 1 (r ^ (2 * e r))) * (C₁ * C₂) <
      (2 * (∏ r ∈ S, r ^ e r) ^ 2) * (C₁ * C₂) := by
    calc
      (∏ r ∈ S, σ 1 (r ^ (2 * e r))) * (C₁ * C₂)
        = ((∏ r ∈ S, σ 1 (r ^ (2 * e r))) * C₁) * C₂ := by ring
      _ ≤ (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) *
          (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) := Nat.mul_le_mul hS_le hT_le
      _ = σ 1 (P.m ^ 2) := hσ_split
      _ < 2 * P.m ^ 2 := hσ_lt
      _ = 2 * ((∏ r ∈ S, r ^ e r) ^ 2 * (C₁ * C₂)) := by rw [hm2_split]
      _ = (2 * (∏ r ∈ S, r ^ e r) ^ 2) * (C₁ * C₂) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Corollaire direct pour `L : List ℕ` (`L.Nodup`)** :
`∏ r ∈ L.toFinset, σ 1 (r ^ 2) < 2 * (∏ r ∈ L.toFinset, r) ^ 2`. -/
theorem list_prod_sigma_sq_lt_two_mul_sq_probe {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (L : List ℕ) (hL_sub : ∀ r ∈ L, r ∈ P.m.primeFactors) :
    ∏ r ∈ L.toFinset, σ 1 (r ^ 2) < 2 * (∏ r ∈ L.toFinset, r) ^ 2 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hsub : L.toFinset ⊆ P.m.primeFactors := fun r hr ↦ hL_sub r (List.mem_toFinset.mp hr)
  have he : ∀ r ∈ L.toFinset, (1 : ℕ) ≤ P.m.factorization r := fun r hr ↦ by
    have hrm := hsub hr
    exact ((Nat.prime_of_mem_primeFactors hrm).dvd_iff_one_le_factorization hm_pos.ne').mp
      (Nat.dvd_of_mem_primeFactors hrm)
  simpa only [mul_one, pow_one] using
    subset_prod_sigma_lt_two_mul_sq_probe hperf P L.toFinset hsub (fun _ ↦ 1) he

/-- **Lemme `k ≠ q ^ 2` & `3 * q ^ 2 * rad(n) ≤ P.p * P.m` pour `v_q(m) = 3`** via
`EvenExponentsTight.no_odd_perfect_hagis_mcdaniel_cubic` (Sprint 19). -/
theorem cubic_three_mul_q_sq_mul_rad_le_probe {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he3 : P.m.factorization q = 3) :
    (P.m / radical P.m ≠ q ^ 2) ∧ 3 * q ^ 2 * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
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
  have hk_ne_q2 : k ≠ q ^ 2 := by
    intro heq
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := by
      intro r hr hrq
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hkr : k.factorization r = 0 := by
        rw [heq, Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hr_p hq_prime).mp (hr_p.dvd_of_dvd_pow hdvd))
      rw [hfact r hr, hkr, zero_add]
    exact no_odd_perfect_hagis_mcdaniel_cubic n hodd hperf P q hq_mem he3 hrest
  have hq2_dvd_k : q ^ 2 ∣ k := by
    have hkq : k.factorization q = 2 := by have := hfact q hq_mem; omega
    exact (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
  obtain ⟨t, ht⟩ := hq2_dvd_k
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have ht_odd : Odd t := by
    rcases Nat.even_or_odd t with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev)
          (dvd_trans ⟨q ^ 2, by rw [ht, mul_comm]⟩ hk_dvd_n)))
    · exact hod
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
  have ht_ne1 : t ≠ 1 := fun h1 ↦ hk_ne_q2 (by rw [ht, h1, mul_one])
  have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3q2_le : 3 * q ^ 2 ≤ k := by
    rw [ht, mul_comm (q ^ 2) t]
    exact Nat.mul_le_mul_right (q ^ 2) ht_ge3
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  refine ⟨hk_ne_q2, ?_⟩
  calc
    3 * q ^ 2 * radical n = P.p * ((3 * q ^ 2) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q2_le)
    _ = P.p * P.m := by rw [hm_eq]

/-- **Prototype T4 (`d' ≥ 403` via `kuhnel_omega_ge_six`)** :
Si `P.α = 1`, `v_q(m) = 1`, `P.p ∣ σ 1 (q ^ 2)` et `q ∤ P.s * P.v ^ 2`, alors
`403 * q ^ 2 ≤ P.index`, d'où `403 * P.p ^ 2 < 3 * P.m ^ 2` (donc `P.m ≤ 11 * P.p` — et en
particulier `2 * P.m < 5 * P.p` — force `2 ≤ P.m.factorization q` !). -/
theorem alpha_one_index_div_q_sq_ge_403_probe {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2)) :
    403 * q ^ 2 ≤ P.index ∧ 403 * P.p ^ 2 < 3 * P.m ^ 2 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2_eq : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  have hσm_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]
    dsimp only [OddPerfectParams.index]; ring
  have hq2_dvd_idx : q ^ 2 ∣ P.index :=
    ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).pow_left 2).dvd_of_dvd_mul_left
      (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2)
  set d' : ℕ := P.index / q ^ 2
  have hidx_eq : P.index = q ^ 2 * d' := (Nat.mul_div_cancel' hq2_dvd_idx).symm
  have hd'_pos : 0 < d' := by
    have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
    rcases Nat.eq_zero_or_pos d' with h0 | hp
    · rw [h0, mul_zero] at hidx_eq; omega
    · exact hp
  have hq_ndvd_d' : ¬ (q ∣ d') := by
    intro hqd'
    have hq3_m2 : q ^ 3 ∣ P.m ^ 2 := by
      rw [hm2_eq, hidx_eq]
      exact dvd_mul_of_dvd_right (by rw [pow_succ]; exact mul_dvd_mul_left (q ^ 2) hqd') _
    have hle := (hq_prime.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm0)).mp hq3_m2
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he1] at hle
    omega
  set S : Finset ℕ := P.m.primeFactors.erase q
  have hσm_prod :
      σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
        ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm0), Nat.primeFactors_pow P.m (by decide)]
    have hcongr : ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (P.m ^ 2).factorization r) =
        ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_congr rfl fun r _ ↦ by rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
    rw [hcongr, ← Finset.mul_prod_erase P.m.primeFactors
      (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_mem]
  obtain ⟨k, hk⟩ := hp_dvd_σq
  have hprod_dvd : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) ∣ q ^ 2 * d' := by
    refine ⟨k, ?_⟩
    have hmul : P.p * (q ^ 2 * d') = P.p * ((∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) * k) := by
      calc
        P.p * (q ^ 2 * d') = P.p * P.index := by rw [← hidx_eq]
        _ = σ 1 (P.m ^ 2) := hσm_eq.symm
        _ = (P.p * k) * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by rw [hσm_prod, hk]
        _ = P.p * ((∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) * k) := by ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hσ_pos : ∀ r ∈ S, 0 < σ 1 (r ^ (2 * P.m.factorization r)) := fun r hr ↦ by
    have hr_p := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
    rw [sigma_one_prime_pow hr_p]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hr_p.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  set Sq : Finset ℕ := S.filter (fun r ↦ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
  set T : Finset ℕ := S.filter (fun r ↦ ¬ (q ∣ σ 1 (r ^ (2 * P.m.factorization r))))
  have hSq_card : Sq.card ≤ 2 := by
    have hsum_le : Sq.card ≤ ∑ r ∈ S, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
      have h1 : Sq.card ≤ ∑ r ∈ Sq, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrm := (Finset.mem_filter.mp hr).1
        have hqdiv := (Finset.mem_filter.mp hr).2
        exact (hq_prime.dvd_iff_one_le_factorization (hσ_pos r hrm).ne').mp hqdiv
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ S))
    have hprod_fact : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))).factorization q =
        ∑ r ∈ S, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q :=
      Nat.factorization_prod_apply fun r hr ↦ (hσ_pos r hr).ne'
    have hle_rhs : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))).factorization q ≤
        (q ^ 2 * d').factorization q :=
      (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr fun r hr ↦ (hσ_pos r hr).ne')
        (Nat.mul_pos (pow_pos hq_prime.pos 2) hd'_pos).ne').mpr hprod_dvd q
    have hrhs_eq : (q ^ 2 * d').factorization q = 2 := by
      rw [Nat.factorization_mul (pow_pos hq_prime.pos 2).ne' hd'_pos.ne', add_apply,
        hq_prime.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hq_ndvd_d', add_zero]
    omega
  have hS_card : 4 ≤ S.card := by
    have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hS_eq : S.card = P.m.primeFactors.card - 1 := Finset.card_erase_of_mem hq_mem
    unfold omega at hω6 hω_eq
    omega
  have hT_card : 2 ≤ T.card := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := S) (p := fun r ↦ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    dsimp only [Sq, T] at hSq_card ⊢
    omega
  have hT_dvd_d' : (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣ d' := by
    have hT_dvd_S : (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣
        ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_dvd_prod_of_subset T S _ (Finset.filter_subset _ S)
    have hcop_T : Nat.Coprime (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) (q ^ 2) := by
      refine Nat.Coprime.pow_right 2 (Nat.Coprime.prod_left fun r hr ↦ ?_)
      exact (hq_prime.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).2).symm
    exact hcop_T.dvd_of_dvd_mul_left (dvd_trans hT_dvd_S hprod_dvd)
  obtain ⟨r₁, hr₁, r₂, hr₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hpair_sub : ({r₁, r₂} : Finset ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair_dvd : σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)) ∣ d' := by
    have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hpair_sub
    rw [Finset.prod_pair hne12] at h1
    exact dvd_trans h1 hT_dvd_d'
  have hodd_ge3 : ∀ r ∈ T, 3 ≤ r ∧ Odd r := fun r hr ↦ by
    have hrm : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hr_dvd_n : r ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hrm) (by decide)) _
    have hr_odd : Odd r := by
      rcases Nat.even_or_odd r with hev | hod
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hr_dvd_n))
      · exact hod
    exact ⟨by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega, hr_odd⟩
  have hσ_ge_quad : ∀ r ∈ T, r ^ 2 + r + 1 ≤ σ 1 (r ^ (2 * P.m.factorization r)) := fun r hr ↦ by
    have hrm : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hf1 : 1 ≤ P.m.factorization r :=
      (hr_p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hrm)
    have h1 := sigma_prime_pow_mul_le_of_le_probe hr_p (by omega : 2 ≤ 2 * P.m.factorization r)
    have hpow_pos : 1 ≤ r ^ (2 * P.m.factorization r - 2) := Nat.one_le_pow _ _ hr_p.pos
    have hσ2 : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
      rw [sigma_one_prime_pow hr_p]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have h2 : σ 1 (r ^ 2) * 1 ≤ σ 1 (r ^ 2) * r ^ (2 * P.m.factorization r - 2) :=
      Nat.mul_le_mul_left _ hpow_pos
    omega
  obtain ⟨hr₁3, hr₁_odd⟩ := hodd_ge3 r₁ hr₁
  obtain ⟨hr₂3, hr₂_odd⟩ := hodd_ge3 r₂ hr₂
  have h403_le_pair : 403 ≤ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
    have h1 : (r₁ ≥ 3 ∧ r₂ ≥ 5) ∨ (r₁ ≥ 5 ∧ r₂ ≥ 3) := by
      have := Nat.odd_iff.mp hr₁_odd; have := Nat.odd_iff.mp hr₂_odd; omega
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hqa : 13 ≤ r₁ ^ 2 + r₁ + 1 := by nlinarith
      have hqb : 31 ≤ r₂ ^ 2 + r₂ + 1 := by nlinarith
      nlinarith
    · have hqa : 31 ≤ r₁ ^ 2 + r₁ + 1 := by nlinarith
      have hqb : 13 ≤ r₂ ^ 2 + r₂ + 1 := by nlinarith
      nlinarith
  have hd'_ge403 : 403 ≤ d' :=
    le_trans h403_le_pair (le_trans (Nat.mul_le_mul (hσ_ge_quad r₁ hr₁) (hσ_ge_quad r₂ hr₂))
      (Nat.le_of_dvd hd'_pos hpair_dvd))
  have hidx_ge : 403 * q ^ 2 ≤ P.index := by
    rw [hidx_eq, mul_comm (q ^ 2) d']
    exact Nat.mul_le_mul_right (q ^ 2) hd'_ge403
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have hmain : 403 * P.p ^ 2 < 3 * P.m ^ 2 := by
    have hmul : 2 * (403 * P.p ^ 2) < 2 * (3 * P.m ^ 2) := by
      calc
        2 * (403 * P.p ^ 2) = 403 * P.p * (2 * P.p) := by ring
        _ < 403 * P.p * (3 * q ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2p_q2 (Nat.mul_pos (by decide) P.hp_prime.pos)
        _ = 3 * P.p * (403 * q ^ 2) := by ring
        _ ≤ 3 * (P.p + 1) * P.index :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_succ P.p)) hidx_ge
        _ = 3 * (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1]
        _ = 2 * (3 * ((P.s * P.v ^ 2) * P.index)) := by ring
        _ = 2 * (3 * P.m ^ 2) := by rw [← hm2_eq]
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hidx_ge, hmain⟩

end ProbeSprint20

end
"""


SONDE_3 = r"""module

public import Strategy.Proofs.LucaPomeranceUpper
public import PerfectNumber.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

public section

namespace ProbeSprint20Even

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs PerfectNumber
open scoped sigma

/-- Preuve de `(radical n) ^ 8 ≤ 216 * n ^ 5` pour tout parfait pair,
via le raccourci `19 ≤ n` (`8 ^ 4 = 4096 < 4104 = 216 * 19`) SANS `euclid_euler` ! -/
theorem even_perfect_rad8_le_216_probe (n : ℕ) (hev : Even n) (hperf : Nat.Perfect n) :
    (radical n) ^ 8 ≤ 216 * n ^ 5 := by
  by_cases h19 : 19 ≤ n
  · have hrad2 : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
    have h4 : ((radical n) ^ 2) ^ 4 < (8 * n) ^ 4 := Nat.pow_lt_pow_left hrad2 (by decide)
    have h4096 : 4096 ≤ 216 * n := by omega
    have hlt : (radical n) ^ 8 < 216 * n ^ 5 := by
      calc
        (radical n) ^ 8 = ((radical n) ^ 2) ^ 4 := by ring
        _ < (8 * n) ^ 4 := h4
        _ = 4096 * n ^ 4 := by ring
        _ ≤ (216 * n) * n ^ 4 := Nat.mul_le_mul_right _ h4096
        _ = 216 * n ^ 5 := by ring
    exact hlt.le
  · have hpos : 0 < n := hperf.2
    have hσ : ∑ i ∈ n.divisors, i = 2 * n :=
      (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
    have hlt19 : n < 19 := by omega
    have hev2 : n % 2 = 0 := by obtain ⟨t, rfl⟩ := hev; omega
    have hn6 : n = 6 := by
      interval_cases n <;> first
        | rfl
        | omega
        | (exfalso; revert hσ; decide)
    subst hn6
    have hrad6 : radical 6 ≤ 6 := Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1
    calc
      (radical 6) ^ 8 ≤ 6 ^ 8 := Nat.pow_le_pow_left hrad6 8
      _ = 216 * 6 ^ 5 := by decide

/-- Option A : `496 < n → (radical n) ^ 8 < n ^ 5` pour tout parfait pair en utilisant
`PerfectNumber.eq_two_pow_mul_prime_mersenne_of_even_perfect` + raccourci `4096 ≤ n`. -/
theorem even_perfect_rad8_lt_of_gt_496_optA (n : ℕ) (hev : Even n) (hperf : Nat.Perfect n)
    (hgt : 496 < n) : (radical n) ^ 8 < n ^ 5 := by
  have hn_ge4096 : 4096 ≤ n := by
    obtain ⟨k, hM_prime, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect hev hperf
    by_cases hk6 : 6 ≤ k
    · have h2k : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk6
      have hM : 127 ≤ mersenne (k + 1) := by
        unfold mersenne
        have : 2 ^ 7 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      calc
        4096 ≤ 2 ^ 6 * 127 := by decide
        _ ≤ 2 ^ k * mersenne (k + 1) := Nat.mul_le_mul h2k hM
    · exfalso
      have hk_lt : k < 6 := by omega
      interval_cases k
      · simp [mersenne] at hgt
      · simp [mersenne] at hgt
      · simp [mersenne] at hgt
      · exact absurd hM_prime (by unfold mersenne; norm_num)
      · simp [mersenne] at hgt
      · exact absurd hM_prime (by unfold mersenne; norm_num)
  have hrad2 : (radical n) ^ 2 < 8 * n := even_perfect_radical_sq_lt_eight_mul n hev hperf
  have h4 : ((radical n) ^ 2) ^ 4 < (8 * n) ^ 4 := Nat.pow_lt_pow_left hrad2 (by decide)
  calc
    (radical n) ^ 8 = ((radical n) ^ 2) ^ 4 := by ring
    _ < (8 * n) ^ 4 := h4
    _ = 4096 * n ^ 4 := by ring
    _ ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hn_ge4096
    _ = n ^ 5 := by ring

/-- Option B (ZERO import `PerfectNumber.Basic`, 100 % autonome dans `Strategy`) :
extrait `n = 2 ^ k * (2 ^ (k + 1) - 1)` avec `(2 ^ (k + 1) - 1).Prime` directement,
donc `496 < n → 4096 ≤ n → (radical n) ^ 8 < n ^ 5`. -/
theorem even_perfect_eq_euler_self_contained {n : ℕ} (hev : Even n) (hperf : Nat.Perfect n) :
    ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (2 ^ (k + 1) - 1) ∧ n = 2 ^ k * (2 ^ (k + 1) - 1) := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h2_dvd_n : 2 ∣ n := even_iff_two_dvd.mp hev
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
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2k1
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m).pow_left k
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_mul : σ 1 (2 ^ k) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, ← hn_eq, hσn, hn_eq, pow_succ']
    ring
  have h2k1_ge4 : 4 ≤ 2 ^ (k + 1) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  set M : ℕ := 2 ^ (k + 1) - 1
  have hσ2k : σ 1 (2 ^ k) = M := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at hgeom
    omega
  have hM_ge3 : 3 ≤ M := by omega
  have hM1 : M + 1 = 2 ^ (k + 1) := by omega
  have hMσ : M * σ 1 m = 2 ^ (k + 1) * m := by rwa [hσ2k] at hσ_mul
  have hM_odd : Odd M := by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    exact ⟨2 ^ k - 1, by omega⟩
  have hM_dvd_m : M ∣ m :=
    (hM_odd.coprime_two_right.pow_right (k + 1)).dvd_of_dvd_mul_left ⟨σ 1 m, hMσ.symm⟩
  set t : ℕ := m / M
  have hm_Mt : m = M * t := (Nat.mul_div_cancel' hM_dvd_m).symm
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0, mul_zero] at hm_Mt; omega
    · exact hp
  have hσm : σ 1 m = m + t := by
    have hmul : M * σ 1 m = M * (m + t) := by
      calc
        M * σ 1 m = 2 ^ (k + 1) * m := hMσ
        _ = (M + 1) * (M * t) := by rw [← hM1, ← hm_Mt]
        _ = M * (M * t + t) := by ring
        _ = M * (m + t) := by rw [← hm_Mt]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have ht1 : t = 1 := by
    by_contra hne1
    have ht_lt_m : t < m := by have : 3 * t ≤ M * t := Nat.mul_le_mul_right t hM_ge3; omega
    have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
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
  have hM_prime : M.Prime := by
    rw [← Nat.sum_properDivisors_eq_one_iff_prime]
    have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M)
    rw [← hm_eq_M, ← sigma_one_apply, hσm, ht1, hm_eq_M] at hsum
    omega
  exact ⟨k, hk_ge1, hM_prime, by rw [hn_eq, hm_eq_M]⟩

end ProbeSprint20Even

end
"""


def main() -> None:
    t_all = time.perf_counter()
    results = []
    for name, code in [
        ("SONDE 1 — Imports & #check signatures", SONDE_1),
        ("SONDE 2 — Prototypes Case C1 + k≠q^2 + T4 (d'≥403)", SONDE_2),
        ("SONDE 3 — Parfaits pairs (216*n^5, 496<n, Euclid-Euler)", SONDE_3),
    ]:
        rc, dt, out, err = run_lean_probe(name, code)
        results.append((name, rc, dt))
    print("\n" + "=" * 92)
    print("SUMMARY OF LEAN --stdin PROBES (-DwarningAsError=true):")
    for name, rc, dt in results:
        print(f"  {name:<60} : {'PASS' if rc == 0 else f'FAIL ({rc})'} ({dt:.3f}s)")
    print(f"Total Lean probe wall time: {time.perf_counter() - t_all:.3f}s")
    print("=" * 92)
    if any(rc != 0 for _, rc, _ in results):
        sys.exit(1)


if __name__ == "__main__":
    main()
