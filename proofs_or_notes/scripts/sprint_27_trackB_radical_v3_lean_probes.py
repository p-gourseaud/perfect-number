#!/usr/bin/env python3
"""
Sprint 27 (Cycle 53) — Track B : Sondes Lean v4.37.0 lecture seule
(`lake env lean --stdin -DwarningAsError=true`, ZERO lake build, ZERO modification .lean)
pour T15b : RadicalRegimeTightV3.lean (Sondes 1, 2 et 4).
"""

import subprocess
import sys
import time


def run_probe(name: str, code: str) -> None:
    print(f"\n{'=' * 80}\nRunning {name}...\n{'=' * 80}")
    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=code,
        text=True,
        capture_output=True,
    )
    dt = time.monotonic() - t0
    if res.stdout:
        print("STDOUT:\n" + res.stdout)
    if res.stderr:
        print("STDERR:\n" + res.stderr)
    print(f"[{name}] exit={res.returncode} in {dt:.2f}s")
    if res.returncode != 0:
        sys.exit(res.returncode)


SONDE_1 = r"""module

public import Strategy.Proofs.RadicalRegimeTightV2
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.EvenExponentsTight
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

public section

namespace ProbeRRT3S1

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem m_pos_rrt3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_rrt3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_rrt3 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_rrt3 hodd hqdvd

private theorem alpha_one_basic_eqs_rrt3 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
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

private theorem sigma_one_prime_sq_rrt3 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_prime_pow_ge_quad_rrt3 {r e : ℕ} (hr : r.Prime) (he : 1 ≤ e) :
    r ^ 2 + r + 1 ≤ σ 1 (r ^ (2 * e)) := by
  have h2e : 2 ≤ 2 * e := by omega
  have hsub : Finset.range 3 ⊆ Finset.range (2 * e + 1) :=
    Finset.range_mono (by omega)
  rw [sigma_one_prime_pow hr]
  have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ r ^ i) hsub
  have h3 : ∑ i ∈ Finset.range 3, r ^ i = r ^ 2 + r + 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  omega

private theorem q_dvd_h_contra_rrt3 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_rrt3 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt3 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime] at hp_dvd_σq
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  have hk_eq : k * P.p = q ^ 2 + q + 1 := Nat.div_mul_cancel hp_dvd_quad
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, zero_mul] at hk_eq; omega
    · exact hkp
  have hquad_odd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd_rrt3 hquad_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ 3 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_prime 2
    rwa [sigma_one_prime_sq_rrt3 hq_prime, ← hk_eq] at h
  have hqk_ge1 : 1 ≤ (q - 1) * k :=
    le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos)
  have hadd : q ^ 3 + ((q - 1) * k - 1) = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by
    have h1 : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
    calc
      q ^ 3 + ((q - 1) * k - 1) = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
      _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
      _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [h1]
      _ = (q - 1) * k * (P.p + 1) := by ring
      _ = (q - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by ring
  have hq_dvd_sub : q ∣ (q - 1) * k - 1 :=
    (Nat.dvd_add_right (dvd_pow_self q (by decide))).mp (hadd.symm ▸ dvd_mul_of_dvd_right hqh _)
  have hq_dvd_k1 : q ∣ k + 1 := by
    have hsum : ((q - 1) * k - 1) + (k + 1) = q * k := by
      have hsub1 : (q - 1) * k - 1 + 1 = (q - 1) * k := Nat.sub_add_cancel hqk_ge1
      have hq1 : q - 1 + 1 = q := by omega
      calc
        ((q - 1) * k - 1) + (k + 1) = ((q - 1) * k - 1 + 1) + k := by ring
        _ = (q - 1) * k + k := by rw [hsub1]
        _ = (q - 1 + 1) * k := by ring
        _ = q * k := by rw [hq1]
    exact (Nat.dvd_add_right hq_dvd_sub).mp (hsum.symm ▸ dvd_mul_right q k)
  have h2_dvd_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le_k1 : 2 * q ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k) (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1)
  have hp_lt_q : P.p < q := by
    have hquad_lt : q ^ 2 + q + 1 < (2 * q - 1) * q := by
      have h1 : (2 * q - 1) * q + q = 2 * q ^ 2 := by
        calc (2 * q - 1) * q + q = (2 * q - 1 + 1) * q := by ring
          _ = 2 * q * q := by rw [show 2 * q - 1 + 1 = 2 * q by omega]
          _ = 2 * q ^ 2 := by ring
      have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
      omega
    by_contra hle
    have h1 : (2 * q - 1) * q ≤ k * P.p := Nat.mul_le_mul (by omega) (Nat.le_of_not_lt hle)
    omega
  have h2q_le : 2 * q ≤ P.p + 1 := by
    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hqh
    omega
  omega

/-- Bloc 0 : `3 * q ^ 2 * radical n ≤ P.p * P.m` pour `v_q(m) = 3` via `no_odd_perfect_hagis_mcdaniel_cubic`. -/
theorem hagis_mcdaniel_cubic_three_mul_q_sq_rad_le {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he3 : P.m.factorization q = 3) :
    P.m / radical P.m ≠ q ^ 2 ∧ 3 * q ^ 2 * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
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
  have ht_odd : Odd t := odd_of_dvd_odd_rrt3 hodd (dvd_trans ⟨q ^ 2, by rw [ht, mul_comm]⟩ hk_dvd_n)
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

/-- Bloc 1 — Thm 1 : Lemme Maître `403 / 116467 / 1402843` pour `v_q(m) = 1` via `kuhnel_omega_ge_six`. -/
theorem alpha_one_euler_gen_exp_one_index_and_ratio_bounds
    {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    403 * q ^ 2 ≤ P.index ∧
    403 * P.p ^ 2 < 3 * P.m ^ 2 ∧
    403 * P.p ^ 3 < 3 * n ∧
    116467 * P.p ^ 2 < 614 * P.m ^ 2 ∧
    116467 * P.p ^ 3 < 614 * n ∧
    1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧
    1402843 * P.p ^ 3 < 7082 * n := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt3 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt3 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2) :=
    fun hqh ↦ q_dvd_h_contra_rrt3 hodd P hα1 hq_mem he1 hp_dvd_σq hqh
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
      Finset.prod_congr rfl fun r _ ↦ by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [hcongr, ← Finset.mul_prod_erase P.m.primeFactors
      (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_mem]
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hk_σq : σ 1 (q ^ (2 * P.m.factorization q)) = P.p * k := by
    rw [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime]; exact hk
  have hk_odd : Odd k := by
    have hquad_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_rrt3 hquad_odd ⟨P.p, by rw [hk, mul_comm]⟩
  have hprod_eq : q ^ 2 * d' = k * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have hmul : P.p * (q ^ 2 * d') = P.p * (k * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) := by
      calc
        P.p * (q ^ 2 * d') = P.p * P.index := by rw [← hidx_eq]
        _ = σ 1 (P.m ^ 2) := hσm_eq.symm
        _ = (P.p * k) * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by rw [hσm_prod, hk_σq]
        _ = P.p * (k * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) := by ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hσ_pos : ∀ r ∈ S, 0 < σ 1 (r ^ (2 * P.m.factorization r)) := fun r hr ↦ by
    have hr_p := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
    rw [sigma_one_prime_pow hr_p]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hr_p.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  set Sq : Finset ℕ := S.filter (fun r ↦ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
  set T : Finset ℕ := S.filter (fun r ↦ ¬ (q ∣ σ 1 (r ^ (2 * P.m.factorization r))))
  have hSq_card : Sq.card ≤ 2 := by
    have hprod_dvd : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) ∣ q ^ 2 * d' :=
      ⟨k, by rw [hprod_eq, mul_comm]⟩
    have hsum_le : Sq.card ≤ ∑ r ∈ S, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
      have h1 : Sq.card ≤ ∑ r ∈ Sq, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        exact (hq_prime.dvd_iff_one_le_factorization (hσ_pos r (Finset.mem_filter.mp hr).1).ne').mp
          (Finset.mem_filter.mp hr).2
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
  have hcop_k_q : Nat.Coprime k q := by
    have hcop_quad : Nat.Coprime (q ^ 2 + q + 1) q := by
      rw [← sigma_one_prime_sq_rrt3 hq_prime]
      exact (coprime_prime_sigma_one_prime_pow hq_prime 2).symm
    exact hcop_quad.coprime_dvd_left ⟨P.p, by rw [hk, mul_comm]⟩
  have hkT_dvd_d' : k * (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣ d' := by
    have hT_dvd_S : (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣
        ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_dvd_prod_of_subset T S _ (Finset.filter_subset _ S)
    have hkT_dvd_q2d' : k * (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣ q ^ 2 * d' := by
      rw [hprod_eq]; exact mul_dvd_mul_left k hT_dvd_S
    have hcop_T : Nat.Coprime (k * ∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) (q ^ 2) := by
      refine Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left hcop_k_q (Nat.Coprime.prod_left fun r hr ↦ ?_))
      exact (hq_prime.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).2).symm
    exact hcop_T.dvd_of_dvd_mul_left hkT_dvd_q2d'
  obtain ⟨r₁, hr₁, r₂, hr₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hpair_sub : ({r₁, r₂} : Finset ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hkpair_dvd : k * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) ∣ d' := by
    have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hpair_sub
    rw [Finset.prod_pair hne12] at h1
    exact dvd_trans (mul_dvd_mul_left k h1) hkT_dvd_d'
  have hodd_ge3 : ∀ r ∈ T, 3 ≤ r ∧ Odd r ∧ r ≠ q := fun r hr ↦ by
    have hrm : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    have hr_neq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt3 hodd P hrm
    exact ⟨by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega, hr_odd, hr_neq⟩
  have hσ_ge_quad : ∀ r ∈ T, r ^ 2 + r + 1 ≤ σ 1 (r ^ (2 * P.m.factorization r)) := fun r hr ↦ by
    have hrm : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hf1 : 1 ≤ P.m.factorization r :=
      (hr_p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hrm)
    exact sigma_prime_pow_ge_quad_rrt3 hr_p hf1
  obtain ⟨hr₁3, hr₁_odd, hr₁_neq⟩ := hodd_ge3 r₁ hr₁
  obtain ⟨hr₂3, hr₂_odd, hr₂_neq⟩ := hodd_ge3 r₂ hr₂
  have h403_le_pair : 403 ≤ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
    have h1 : (3 ≤ r₁ ∧ 5 ≤ r₂) ∨ (5 ≤ r₁ ∧ 3 ≤ r₂) := by
      have := Nat.odd_iff.mp hr₁_odd; have := Nat.odd_iff.mp hr₂_odd; omega
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hqa : 13 ≤ r₁ ^ 2 + r₁ + 1 := by
        have := Nat.pow_le_pow_left ha 2; omega
      have hqb : 31 ≤ r₂ ^ 2 + r₂ + 1 := by
        have := Nat.pow_le_pow_left hb 2; omega
      exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
    · have hqa : 31 ≤ r₁ ^ 2 + r₁ + 1 := by
        have := Nat.pow_le_pow_left ha 2; omega
      have hqb : 13 ≤ r₂ ^ 2 + r₂ + 1 := by
        have := Nat.pow_le_pow_left hb 2; omega
      exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
  have hd'_ge_403k : 403 * k ≤ d' := by
    have hle := Nat.le_of_dvd hd'_pos hkpair_dvd
    have hmul := Nat.mul_le_mul (hσ_ge_quad r₁ hr₁) (hσ_ge_quad r₂ hr₂)
    calc
      403 * k = k * 403 := by ring
      _ ≤ k * ((r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1)) := Nat.mul_le_mul_left k h403_le_pair
      _ ≤ k * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) :=
          Nat.mul_le_mul_left k hmul
      _ ≤ d' := hle
  have hk_ge1 : 1 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
  have hd'_ge403 : 403 ≤ d' := le_trans (by omega : 403 ≤ 403 * k) hd'_ge_403k
  have hidx_ge : 403 * q ^ 2 ≤ P.index := by
    rw [hidx_eq, mul_comm (q ^ 2) d']
    exact Nat.mul_le_mul_right (q ^ 2) hd'_ge403
  -- Sharpest ratio: 1402843 * P.p ^ 2 < 7082 * P.m ^ 2
  have h1402843 : 1402843 * P.p ^ 2 < 7082 * P.m ^ 2 := by
    by_cases hk1 : k = 1
    · have hp_eq_quad : P.p = q ^ 2 + q + 1 := by rw [hk, hk1, mul_one]
      by_cases hq_eq3 : q = 3
      · -- q = 3: P.p = 13, r₁, r₂ ≥ 5 => d' ≥ 1767 => P.m^2 ≥ 111321
        have hp13 : P.p = 13 := by rw [hp_eq_quad, hq_eq3]; decide
        have hr₁5 : 5 ≤ r₁ := by have := Nat.odd_iff.mp hr₁_odd; omega
        have hr₂5 : 5 ≤ r₂ := by have := Nat.odd_iff.mp hr₂_odd; omega
        have h1767_le : 1767 ≤ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
          have h1 : (5 ≤ r₁ ∧ 7 ≤ r₂) ∨ (7 ≤ r₁ ∧ 5 ≤ r₂) := by
            have := Nat.odd_iff.mp hr₁_odd; have := Nat.odd_iff.mp hr₂_odd; omega
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hqa : 31 ≤ r₁ ^ 2 + r₁ + 1 := by
              have := Nat.pow_le_pow_left ha 2; omega
            have hqb : 57 ≤ r₂ ^ 2 + r₂ + 1 := by
              have := Nat.pow_le_pow_left hb 2; omega
            exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
          · have hqa : 57 ≤ r₁ ^ 2 + r₁ + 1 := by
              have := Nat.pow_le_pow_left ha 2; omega
            have hqb : 31 ≤ r₂ ^ 2 + r₂ + 1 := by
              have := Nat.pow_le_pow_left hb 2; omega
            exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
        have hd'_1767 : 1767 ≤ d' := by
          have hle := Nat.le_of_dvd hd'_pos hkpair_dvd
          rw [hk1, one_mul] at hle
          exact le_trans h1767_le (le_trans (Nat.mul_le_mul (hσ_ge_quad r₁ hr₁) (hσ_ge_quad r₂ hr₂)) hle)
        have hm2_ge : 111321 ≤ P.m ^ 2 := by
          have h1 : 2 * 111321 ≤ 2 * P.m ^ 2 := by
            calc
              2 * 111321 = (13 + 1) * (3 ^ 2 * 1767) := by norm_num
              _ ≤ (P.p + 1) * (q ^ 2 * d') := by rw [hp13, hq_eq3]; exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul_left 9 hd'_1767)
              _ = (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1, ← hidx_eq]
              _ = 2 * P.m ^ 2 := by rw [hm2_eq]; ring
          omega
        rw [hp13]
        omega
      · -- q ≠ 3, k = 1 => q % 12 = 11 => 59 ≤ q => 3481 * P.p ≤ 3541 * q ^ 2
        have hq_mod4 : q % 4 = 3 := by
          have h1 := P.hp4
          rw [hp_eq_quad] at h1
          have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
          have hmod : (q ^ 2 + q + 1) % 4 = ((q % 4) ^ 2 + q % 4 + 1) % 4 := by
            have hsq : q ^ 2 % 4 = (q % 4) ^ 2 % 4 := Nat.pow_mod q 2 4
            calc
              (q ^ 2 + q + 1) % 4 = ((q ^ 2 + q) % 4 + 1 % 4) % 4 := Nat.add_mod _ _ _
              _ = ((q ^ 2 % 4 + q % 4) % 4 + 1 % 4) % 4 := by rw [Nat.add_mod (q ^ 2)]
              _ = (((q % 4) ^ 2 % 4 + (q % 4) % 4) % 4 + 1 % 4) % 4 := by rw [hsq, Nat.mod_eq_of_lt hlt]
              _ = (((q % 4) ^ 2 + q % 4) % 4 + 1 % 4) % 4 := by rw [← Nat.add_mod ((q % 4) ^ 2)]
              _ = ((q % 4) ^ 2 + q % 4 + 1) % 4 := (Nat.add_mod _ _ _).symm
          rw [hmod] at h1
          have hq_m2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
          interval_cases h : q % 4 <;> omega
        have hq_mod3 : q % 3 = 2 := by
          have hq_nd3 : ¬ (3 ∣ q) := fun h3 ↦
            hq_eq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_prime).mp h3).symm
          have hq_m3_ne0 : q % 3 ≠ 0 := fun h0 ↦ hq_nd3 (Nat.dvd_of_mod_eq_zero h0)
          by_contra hne2
          have hq_m3 : q % 3 = 1 := by omega
          have h3_dvd_p : 3 ∣ P.p := by
            rw [hp_eq_quad]
            exact Nat.dvd_of_mod_eq_zero (by
              have hsq : q ^ 2 % 3 = (q % 3) ^ 2 % 3 := Nat.pow_mod q 2 3
              calc
                (q ^ 2 + q + 1) % 3 = ((q ^ 2 + q) % 3 + 1 % 3) % 3 := Nat.add_mod _ _ _
                _ = ((q ^ 2 % 3 + q % 3) % 3 + 1 % 3) % 3 := by rw [Nat.add_mod (q ^ 2)]
                _ = ((1 + 1) % 3 + 1 % 3) % 3 := by rw [hsq, hq_m3]; decide
                _ = 0 := by decide)
          have hp3 : P.p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3_dvd_p).symm
          have := P.hp4; omega
        have hq_ge59 : 59 ≤ q := by
          by_contra hlt59
          have hq_cases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 := by omega
          rcases hq_cases with rfl | rfl | rfl | rfl
          · have hp_pr := P.hp_prime; rw [hp_eq_quad] at hp_pr; norm_num at hp_pr
          · have hp_pr := P.hp_prime; rw [hp_eq_quad] at hp_pr; norm_num at hp_pr
          · norm_num at hq_prime
          · have hp_pr := P.hp_prime; rw [hp_eq_quad] at hp_pr; norm_num at hp_pr
        have h3481 : 3481 * P.p ≤ 3541 * q ^ 2 := by
          rw [hp_eq_quad]
          have hq_sq : 59 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge59
          omega
        have hmul : 2 * (1402843 * P.p ^ 2) < 2 * (7082 * P.m ^ 2) := by
          calc
            2 * (1402843 * P.p ^ 2) = 403 * P.p * (2 * (3481 * P.p)) := by ring
            _ ≤ 403 * P.p * (2 * (3541 * q ^ 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h3481)
            _ = 7082 * P.p * (403 * q ^ 2) := by ring
            _ < 7082 * (P.p + 1) * P.index := by
                calc
                  7082 * P.p * (403 * q ^ 2) < 7082 * (P.p + 1) * (403 * q ^ 2) :=
                      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by decide) (pow_pos hq_prime.pos 2))
                  _ ≤ 7082 * (P.p + 1) * P.index := Nat.mul_le_mul_left _ hidx_ge
            _ = 7082 * (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1]
            _ = 2 * (7082 * ((P.s * P.v ^ 2) * P.index)) := by ring
            _ = 2 * (7082 * P.m ^ 2) := by rw [← hm2_eq]
        exact Nat.lt_of_mul_lt_mul_left hmul
    · -- 3 ≤ k: d' ≥ 1209, 3*P.p < 2*q^2 => 3627 * P.p ^ 2 < 4 * P.m ^ 2
      have hk3 : 3 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
      have hd'_1209 : 1209 ≤ d' := le_trans (by omega : 1209 ≤ 403 * k) hd'_ge_403k
      have hidx_1209 : 1209 * q ^ 2 ≤ P.index := by
        rw [hidx_eq, mul_comm (q ^ 2) d']
        exact Nat.mul_le_mul_right (q ^ 2) hd'_1209
      have h3p_lt : 3 * P.p < 2 * q ^ 2 := by
        have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
        have h3p_le : 3 * P.p ≤ k * P.p := Nat.mul_le_mul_right P.p hk3
        have : k * P.p = q ^ 2 + q + 1 := by rw [mul_comm, ← hk]
        omega
      have h3627 : 3627 * P.p ^ 2 < 4 * P.m ^ 2 := by
        have hmul : 2 * (3627 * P.p ^ 2) < 2 * (4 * P.m ^ 2) := by
          calc
            2 * (3627 * P.p ^ 2) = 2 * 1209 * P.p * (3 * P.p) := by ring
            _ < 2 * 1209 * P.p * (2 * q ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h3p_lt (Nat.mul_pos (by decide) P.hp_prime.pos)
            _ = 4 * P.p * (1209 * q ^ 2) := by ring
            _ ≤ 4 * (P.p + 1) * P.index :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_succ P.p)) hidx_1209
            _ = 4 * (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1]
            _ = 2 * (4 * ((P.s * P.v ^ 2) * P.index)) := by ring
            _ = 2 * (4 * P.m ^ 2) := by rw [← hm2_eq]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmul : 4 * (1402843 * P.p ^ 2) < 4 * (7082 * P.m ^ 2) := by
        calc
          4 * (1402843 * P.p ^ 2) = (4 * 1402843) * P.p ^ 2 := by ring
          _ < (7082 * 3627) * P.p ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos P.hp_prime.pos 2)
          _ = 7082 * (3627 * P.p ^ 2) := by ring
          _ < 7082 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h3627 (by norm_num)
          _ = 4 * (7082 * P.m ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
  have h116467 : 116467 * P.p ^ 2 < 614 * P.m ^ 2 := by
    have hmul : 7082 * (116467 * P.p ^ 2) < 7082 * (614 * P.m ^ 2) := by
      calc
        7082 * (116467 * P.p ^ 2) = (7082 * 116467) * P.p ^ 2 := by ring
        _ < (614 * 1402843) * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos P.hp_prime.pos 2)
        _ = 614 * (1402843 * P.p ^ 2) := by ring
        _ < 614 * (7082 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h1402843 (by norm_num)
        _ = 7082 * (614 * P.m ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h403 : 403 * P.p ^ 2 < 3 * P.m ^ 2 := by
    have hmul : 614 * (403 * P.p ^ 2) < 614 * (3 * P.m ^ 2) := by
      calc
        614 * (403 * P.p ^ 2) = (614 * 403) * P.p ^ 2 := by ring
        _ < (3 * 116467) * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos P.hp_prime.pos 2)
        _ = 3 * (116467 * P.p ^ 2) := by ring
        _ < 3 * (614 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h116467 (by decide)
        _ = 614 * (3 * P.m ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hmul_p : ∀ A B : ℕ, A * P.p ^ 2 < B * P.m ^ 2 → A * P.p ^ 3 < B * n := fun A B h ↦ by
    calc
      A * P.p ^ 3 = (A * P.p ^ 2) * P.p := by ring
      _ < (B * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h P.hp_prime.pos
      _ = B * (P.p * P.m ^ 2) := by ring
      _ = B * n := by rw [← hn1]
  exact ⟨hidx_ge, h403, hmul_p _ _ h403, h116467, hmul_p _ _ h116467, h1402843, hmul_p _ _ h1402843⟩

/-- Bloc 1 — Thm 2 : `P.m ≤ 14 * P.p` (et `2 * P.m ≤ 27 * P.p`) force `2 ≤ P.m.factorization q`. -/
theorem alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p
    {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    (P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q) ∧
    (2 * P.m ≤ 27 * P.p → 2 ≤ P.m.factorization q) := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have he_ge1 : 1 ≤ P.m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have h14 : P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q := by
    intro hle
    by_contra hlt
    have he1 : P.m.factorization q = 1 := by omega
    have hrat := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.1
    have hsq : P.m ^ 2 ≤ (14 * P.p) ^ 2 := Nat.pow_le_pow_left hle 2
    have hle2 : 7082 * P.m ^ 2 ≤ 7082 * (14 * P.p) ^ 2 := Nat.mul_le_mul_left 7082 hsq
    have hlt2 : 7082 * (14 * P.p) ^ 2 < 1402843 * P.p ^ 2 := by
      have : 7082 * 196 < 1402843 := by norm_num
      calc
        7082 * (14 * P.p) ^ 2 = (7082 * 196) * P.p ^ 2 := by ring
        _ < 1402843 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right this (pow_pos P.hp_prime.pos 2)
    omega
  exact ⟨h14, fun h27 ↦ h14 (by omega)⟩

end ProbeRRT3S1
end
"""

SONDE_2 = r"""module

public import Strategy.Proofs.RadicalRegimeTightV2
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.EvenExponentsTight
import Mathlib.Tactic.NormNum.Prime

public section

namespace ProbeRRT3S2

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem m_pos_s2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_ge_10_pow_17_s2 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf

private theorem odd_of_dvd_odd_s2 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_s2 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_s2 hodd hqdvd

private theorem pow_pred_mul_radical_le_s2 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem euler_prime_cube_lt_three_mul_s2 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : P.p ^ 3 < 3 * n := by
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self P.p P.m.primeFactors
  exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem

private theorem two_mul_sigma_prime_pow_lt_three_mul_s2 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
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

private theorem brauer_or_cubic_mul_rad_le_s2 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) :
    (P.m.factorization q = 2 → 3 * q * radical n ≤ P.p * P.m) ∧
    (P.m.factorization q = 3 → 3 * q ^ 2 * radical n ≤ P.p * P.m) := by
  have hm_pos : 0 < P.m := m_pos_s2 P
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
    have ht_odd : Odd t := odd_of_dvd_odd_s2 hodd (dvd_trans ⟨q, by rw [ht, mul_comm]⟩ hk_dvd_n)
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
    have ht_odd : Odd t := odd_of_dvd_odd_s2 hodd (dvd_trans ⟨q ^ 2, by rw [ht, mul_comm]⟩ hk_dvd_n)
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

/-- Bloc 2 — Thm 3 : Régime 1 (`2 ≤ v_q(m)`) : `52488 * rad^12 < n^7` et `3 ≤ v_q(m) → rad^9 < n^5`. -/
theorem odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (he2 : 2 ≤ P.m.factorization q) :
    52488 * (radical n) ^ 12 < n ^ 7 ∧
    (3 ≤ P.m.factorization q → (radical n) ^ 9 < n ^ 5) := by
  have hm_pos : 0 < P.m := m_pos_s2 P
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_s2 hodd hperf P
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_s2 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  set e : ℕ := P.m.factorization q
  by_cases he_eq2 : e = 2
  · have h3q := (brauer_or_cubic_mul_rad_le_s2 hodd hperf P hq_mem).1 he_eq2
    have h2p_q4 : 2 * P.p < 3 * q ^ 4 := by simpa only [he_eq2] using h2p_lt
    have h54 : 54 * (radical n) ^ 4 < P.p * n ^ 2 := by
      have hmul : (3 * P.p) * (54 * (radical n) ^ 4) < (3 * P.p) * (P.p * n ^ 2) := by
        calc
          (3 * P.p) * (54 * (radical n) ^ 4) = (2 * P.p) * (3 ^ 4 * (radical n) ^ 4) := by ring
          _ < (3 * q ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right h2p_q4 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 3 * (3 * q * radical n) ^ 4 := by ring
          _ ≤ 3 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h3q 4)
          _ = (3 * P.p) * (P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = (3 * P.p) * (P.p * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left h54 (by decide : 3 ≠ 0)
      have hmul : 3 * (52488 * (radical n) ^ 12) < 3 * n ^ 7 := by
        calc
          3 * (52488 * (radical n) ^ 12) = (54 * (radical n) ^ 4) ^ 3 := by ring
          _ < (P.p * n ^ 2) ^ 3 := hcube
          _ = P.p ^ 3 * n ^ 6 := by ring
          _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 6)
          _ = 3 * n ^ 7 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact ⟨h52488, fun h3 ↦ absurd h3 (by omega)⟩
  · by_cases he_eq3 : e = 3
    · have h3q2 := (brauer_or_cubic_mul_rad_le_s2 hodd hperf P hq_mem).2 he_eq3
      have h2p_q6 : 2 * P.p < 3 * q ^ 6 := by simpa only [he_eq3] using h2p_lt
      have h4p2 : 4 * P.p ^ 2 < 9 * (q ^ 2) ^ 6 := by
        have hsq := Nat.pow_lt_pow_left h2p_q6 (by decide : 2 ≠ 0)
        calc
          4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
          _ < (3 * q ^ 6) ^ 2 := hsq
          _ = 9 * (q ^ 2) ^ 6 := by ring
      have h324 : 324 * (radical n) ^ 6 < P.p * n ^ 3 := by
        have hmul : (9 * P.p ^ 2) * (324 * (radical n) ^ 6) < (9 * P.p ^ 2) * (P.p * n ^ 3) := by
          calc
            (9 * P.p ^ 2) * (324 * (radical n) ^ 6) = (4 * P.p ^ 2) * (3 ^ 6 * (radical n) ^ 6) := by ring
            _ < (9 * (q ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
                Nat.mul_lt_mul_of_pos_right h4p2 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
            _ = 9 * (3 * q ^ 2 * radical n) ^ 6 := by ring
            _ ≤ 9 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h3q2 6)
            _ = (9 * P.p ^ 2) * (P.p * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = (9 * P.p ^ 2) * (P.p * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h18 : 11337408 * (radical n) ^ 18 < n ^ 10 := by
        have hcube := Nat.pow_lt_pow_left h324 (by decide : 3 ≠ 0)
        have hmul : 3 * (11337408 * (radical n) ^ 18) < 3 * n ^ 10 := by
          calc
            3 * (11337408 * (radical n) ^ 18) = (324 * (radical n) ^ 6) ^ 3 := by ring
            _ < (P.p * n ^ 3) ^ 3 := hcube
            _ = P.p ^ 3 * n ^ 9 := by ring
            _ < (3 * n) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 9)
            _ = 3 * n ^ 10 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h59 : (radical n) ^ 9 < n ^ 5 := by
        have hsq : ((radical n) ^ 9) ^ 2 < (n ^ 5) ^ 2 := by
          calc
            ((radical n) ^ 9) ^ 2 = (radical n) ^ 18 := by ring
            _ ≤ 11337408 * (radical n) ^ 18 := Nat.le_mul_of_pos_left _ (by decide)
            _ < n ^ 10 := h18
            _ = (n ^ 5) ^ 2 := by ring
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
        have hsq := Nat.pow_lt_pow_left h18 (by decide : 2 ≠ 0)
        have hc : 52488 ^ 3 ≤ 11337408 ^ 2 * n := by
          have : 52488 ^ 3 ≤ 11337408 ^ 2 * 2 := by norm_num
          exact le_trans this (Nat.mul_le_mul_left _ (by omega : 2 ≤ n))
        have hcube : (52488 * (radical n) ^ 12) ^ 3 < (n ^ 7) ^ 3 := by
          have hmul : 11337408 ^ 2 * (52488 * (radical n) ^ 12) ^ 3 < 11337408 ^ 2 * (n ^ 7) ^ 3 := by
            calc
              11337408 ^ 2 * (52488 * (radical n) ^ 12) ^ 3
                = 52488 ^ 3 * (11337408 * (radical n) ^ 18) ^ 2 := by ring
              _ < 52488 ^ 3 * (n ^ 10) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = 52488 ^ 3 * n ^ 20 := by ring
              _ ≤ (11337408 ^ 2 * n) * n ^ 20 := Nat.mul_le_mul_right _ hc
              _ = 11337408 ^ 2 * (n ^ 7) ^ 3 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) hcube
      exact ⟨h52488, fun _ ↦ h59⟩
    · -- 4 ≤ e: 6*e ≤ 8*(e-1) => 512 * rad^24 < 59049 * n^13
      have he4 : 4 ≤ e := by omega
      have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
        have h1 := pow_pred_mul_radical_le_s2 hm_pos.ne' hq_mem
        calc
          q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      have h8p3 : 8 * P.p ^ 3 < 27 * (q ^ (e - 1)) ^ 8 := by
        have hcube := Nat.pow_lt_pow_left h2p_lt (by decide : 3 ≠ 0)
        have hle : q ^ (6 * e) ≤ q ^ (8 * (e - 1)) := Nat.pow_le_pow_right hq_prime.pos (by omega)
        calc
          8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
          _ < (3 * q ^ (2 * e)) ^ 3 := hcube
          _ = 27 * q ^ (6 * e) := by rw [mul_pow, ← pow_mul, show 2 * e * 3 = 6 * e by ring]; ring
          _ ≤ 27 * q ^ (8 * (e - 1)) := Nat.mul_le_mul_left 27 hle
          _ = 27 * (q ^ (e - 1)) ^ 8 := by rw [mul_comm 8 (e - 1), pow_mul]
      have hrad8 : 8 * (radical n) ^ 8 < 27 * P.p * n ^ 4 := by
        have hmul : P.p ^ 3 * (8 * (radical n) ^ 8) < P.p ^ 3 * (27 * P.p * n ^ 4) := by
          calc
            P.p ^ 3 * (8 * (radical n) ^ 8) = (8 * P.p ^ 3) * (radical n) ^ 8 := by ring
            _ < (27 * (q ^ (e - 1)) ^ 8) * (radical n) ^ 8 :=
                Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos hrad_pos 8)
            _ = 27 * (q ^ (e - 1) * radical n) ^ 8 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hq_rad 8)
            _ = P.p ^ 3 * (27 * P.p * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = P.p ^ 3 * (27 * P.p * n ^ 4) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h24 : 512 * (radical n) ^ 24 < 59049 * n ^ 13 := by
        have hcube := Nat.pow_lt_pow_left hrad8 (by decide : 3 ≠ 0)
        calc
          512 * (radical n) ^ 24 = (8 * (radical n) ^ 8) ^ 3 := by ring
          _ < (27 * P.p * n ^ 4) ^ 3 := hcube
          _ = 19683 * P.p ^ 3 * n ^ 12 := by ring
          _ < 19683 * (3 * n) * n ^ 12 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hperf.2 12)
          _ = 59049 * n ^ 13 := by ring
      have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
        have hc : 52488 ^ 2 * 59049 ≤ 512 * n :=
          le_trans (by norm_num : 52488 ^ 2 * 59049 ≤ 512 * 10 ^ 17) (Nat.mul_le_mul_left 512 hn17)
        have hsq : (52488 * (radical n) ^ 12) ^ 2 < (n ^ 7) ^ 2 := by
          have hmul : 512 * (52488 * (radical n) ^ 12) ^ 2 < 512 * (n ^ 7) ^ 2 := by
            calc
              512 * (52488 * (radical n) ^ 12) ^ 2 = 52488 ^ 2 * (512 * (radical n) ^ 24) := by ring
              _ < 52488 ^ 2 * (59049 * n ^ 13) := Nat.mul_lt_mul_of_pos_left h24 (by positivity)
              _ = (52488 ^ 2 * 59049) * n ^ 13 := by ring
              _ ≤ (512 * n) * n ^ 13 := Nat.mul_le_mul_right _ hc
              _ = 512 * (n ^ 7) ^ 2 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      have h59 : (radical n) ^ 9 < n ^ 5 := by
        have h3 := Nat.pow_lt_pow_left h24 (by decide : 3 ≠ 0)
        have hc : 59049 ^ 3 ≤ 512 ^ 3 * n :=
          le_trans (by norm_num : 59049 ^ 3 ≤ 512 ^ 3 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
        have h8 : ((radical n) ^ 9) ^ 8 < (n ^ 5) ^ 8 := by
          have hmul : 512 ^ 3 * ((radical n) ^ 9) ^ 8 < 512 ^ 3 * (n ^ 5) ^ 8 := by
            calc
              512 ^ 3 * ((radical n) ^ 9) ^ 8 = (512 * (radical n) ^ 24) ^ 3 := by ring
              _ < (59049 * n ^ 13) ^ 3 := h3
              _ = 59049 ^ 3 * n ^ 39 := by ring
              _ ≤ (512 ^ 3 * n) * n ^ 39 := Nat.mul_le_mul_right _ hc
              _ = 512 ^ 3 * (n ^ 5) ^ 8 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _) h8
      exact ⟨h52488, fun _ ↦ h59⟩

/-- Bloc 2 — Thm 4 : Régime 2 (H2 `3 ≤ f`, ZÉRO `N_MIN`) : `1020 * rad^18 < n^11`. -/
theorem odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r : ℕ} (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h1402843_p3 : 1402843 * P.p ^ 3 < 7082 * n)
    (hr_mem : r ∈ P.m.primeFactors) (hf3 : 3 ≤ P.m.factorization r)
    (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    1020 * (radical n) ^ 18 < n ^ 11 ∧ 161 * (radical n) ^ 18 < n ^ 11 := by
  have hm_pos : 0 < P.m := m_pos_s2 P
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_s2 hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_s2 hodd P hr_mem
  set f : ℕ := P.m.factorization r
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have hσ_pos : 0 < σ 1 (q ^ 2) := by
      rw [sigma_one_prime_pow hq_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hq_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hle : P.p ≤ σ 1 (q ^ 2) := Nat.le_of_dvd hσ_pos (by simpa only [he1, mul_one] using hp_dvd_σq)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (two_mul_sigma_prime_pow_lt_three_mul_s2 hq_prime hq_odd 2)
  have h2q_lt : 2 * q < 3 * r ^ (2 * f) := by
    have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
      rw [sigma_one_prime_pow hr_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hq_dvd_r))
      (two_mul_sigma_prime_pow_lt_three_mul_s2 hr_prime hr_odd (2 * f))
  have h8p_pow6 : 8 * P.p < 27 * (r ^ (f - 1)) ^ 6 := by
    have hsq := Nat.pow_lt_pow_left h2q_lt (by decide : 2 ≠ 0)
    have hle : r ^ (4 * f) ≤ r ^ (6 * (f - 1)) := Nat.pow_le_pow_right hr_prime.pos (by omega)
    calc
      8 * P.p = 4 * (2 * P.p) := by ring
      _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
      _ = 3 * (2 * q) ^ 2 := by ring
      _ < 3 * (3 * r ^ (2 * f)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 27 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
      _ ≤ 27 * r ^ (6 * (f - 1)) := Nat.mul_le_mul_left 27 hle
      _ = 27 * (r ^ (f - 1)) ^ 6 := by rw [mul_comm 6 (f - 1), pow_mul]
  have hr_rad : r ^ (f - 1) * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le_s2 hm_pos.ne' hr_mem
    calc
      r ^ (f - 1) * radical n = P.p * (r ^ (f - 1) * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  have hrad6 : 8 * (radical n) ^ 6 < 27 * P.p ^ 2 * n ^ 3 := by
    have hmul : P.p * (8 * (radical n) ^ 6) < P.p * (27 * P.p ^ 2 * n ^ 3) := by
      calc
        P.p * (8 * (radical n) ^ 6) = (8 * P.p) * (radical n) ^ 6 := by ring
        _ < (27 * (r ^ (f - 1)) ^ 6) * (radical n) ^ 6 :=
            Nat.mul_lt_mul_of_pos_right h8p_pow6 (pow_pos hrad_pos 6)
        _ = 27 * (r ^ (f - 1) * radical n) ^ 6 := by ring
        _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hr_rad 6)
        _ = P.p * (27 * P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
        _ = P.p * (27 * P.p ^ 2 * n ^ 3) := by rw [← hn1]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h1020 : 1020 * (radical n) ^ 18 < n ^ 11 := by
    have hcube := Nat.pow_lt_pow_left hrad6 (by decide : 3 ≠ 0)
    have hp6 := Nat.pow_lt_pow_left h1402843_p3 (by decide : 2 ≠ 0)
    have hc : 1020 * (19683 * 7082 ^ 2) ≤ 512 * 1402843 ^ 2 := by norm_num
    have hmul : (19683 * 7082 ^ 2) * (1020 * (radical n) ^ 18) < (19683 * 7082 ^ 2) * n ^ 11 := by
      calc
        (19683 * 7082 ^ 2) * (1020 * (radical n) ^ 18)
          = (1020 * (19683 * 7082 ^ 2)) * (radical n) ^ 18 := by ring
        _ ≤ (512 * 1402843 ^ 2) * (radical n) ^ 18 := Nat.mul_le_mul_right _ hc
        _ = 1402843 ^ 2 * (8 * (radical n) ^ 6) ^ 3 := by ring
        _ < 1402843 ^ 2 * (27 * P.p ^ 2 * n ^ 3) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by positivity)
        _ = 19683 * (1402843 * P.p ^ 3) ^ 2 * n ^ 9 := by ring
        _ < 19683 * (7082 * n) ^ 2 * n ^ 9 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp6 (by decide)) (pow_pos hperf.2 9)
        _ = (19683 * 7082 ^ 2) * n ^ 11 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨h1020, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 161 ≤ 1020)) h1020⟩

/-- Bloc 2 — Thm 5 : Régime 3 (`P.p ^ 2 ≤ P.m`, tous `α`, ZÉRO `N_MIN`) : `759375 * rad^5 < n^3`. -/
theorem odd_perfect_radical_three_fifths_of_p_sq_le_m
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hp2_le : P.p ^ 2 ≤ P.m) :
    759375 * (radical n) ^ 5 < n ^ 3 := by
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := by
    have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
    have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
    calc
      225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
      _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
      _ ≤ P.p * n := h1
  have hp2_lt : P.p ^ 2 < P.m := by
    refine lt_of_le_of_ne hp2_le fun heq ↦ ?_
    have hp_dvd_m : P.p ∣ P.m := heq ▸ dvd_pow_self P.p (by decide)
    have h1 : P.p ∣ Nat.gcd P.p P.m := Nat.dvd_gcd dvd_rfl hp_dvd_m
    rw [P.hcop.gcd_eq_one] at h1
    exact P.hp_prime.not_dvd_one h1
  have hp5_lt_n : P.p ^ 5 < n := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hpow : P.p ≤ P.p ^ P.α := by
      simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos hα1
    have h4 : (P.p ^ 2) ^ 2 < P.m ^ 2 := Nat.pow_lt_pow_left hp2_lt (by decide : 2 ≠ 0)
    calc
      P.p ^ 5 = P.p * (P.p ^ 2) ^ 2 := by ring
      _ < P.p * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left h4 P.hp_prime.pos
      _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_right _ hpow
      _ = n := P.hn_eq.symm
  have h5 := Nat.pow_le_pow_left h225 5
  have hsq : (759375 * (radical n) ^ 5) ^ 2 < (n ^ 3) ^ 2 := by
    calc
      (759375 * (radical n) ^ 5) ^ 2 = (225 * (radical n) ^ 2) ^ 5 := by ring
      _ ≤ (P.p * n) ^ 5 := h5
      _ = P.p ^ 5 * n ^ 5 := by ring
      _ < n * n ^ 5 := Nat.mul_lt_mul_of_pos_right hp5_lt_n (pow_pos hperf.2 5)
      _ = (n ^ 3) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq

end ProbeRRT3S2
end
"""

SONDE_4 = r"""module

public import Strategy.Proofs.RadicalRegimeTightV2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

public section

namespace ProbeRRT3S4

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

private theorem even_perfect_decomp_s4 (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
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

private theorem sigma_gt_succ_of_proper_dvd_s4 {M d : ℕ} (hd1 : 1 < d) (hdM : d < M) (hdvd : d ∣ M) :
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

/-- Bloc 3b : Parfaits pairs `8128 < n → 8192 * rad^8 < n^5` & optimalité exacte en `8128`. -/
theorem even_perfect_8192_and_8128_optimal :
    (∀ k : ℕ, 13 ≤ k → Nat.Prime (2 ^ k - 1) →
      8192 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
    (∀ n : ℕ, Even n → Nat.Perfect n → 8128 < n → 8192 * (radical n) ^ 8 < n ^ 5) ∧
    (Nat.Perfect 8128 ∧ radical 8128 = 254 ∧
      2 * (radical 8128) ^ 8 < 8128 ^ 5 ∧ 8128 ^ 5 < 3 * (radical 8128) ^ 8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hM_prime
    set M : ℕ := 2 ^ k - 1
    have hM_gt2 : 2 < M := by
      have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      dsimp only [M]; omega
    have hM_ne2 : M ≠ 2 := by omega
    have hrad_eq : radical (2 ^ (k - 1) * M) = 2 * M := by
      unfold radical
      rw [Nat.primeFactors_mul (pow_ne_zero _ (by decide)) hM_prime.ne_zero,
        Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, hM_prime.primeFactors,
        Finset.prod_union (by simp only [Finset.disjoint_singleton]; exact hM_ne2.symm),
        Finset.prod_singleton, Finset.prod_singleton]
    rw [hrad_eq]
    have hM_lt : M < 2 ^ k := by dsimp only [M]; omega
    have hM3 : M ^ 3 < 2 ^ (3 * k) := by
      have h := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
      rwa [← pow_mul, mul_comm k 3] at h
    have hexp_le : 21 + 3 * k ≤ 5 * (k - 1) := by omega
    calc
      8192 * (2 * M) ^ 8 = (2 ^ 21 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 21 * 2 ^ (3 * k)) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity))
            (pow_pos hM_prime.pos 5)
      _ = 2 ^ (21 + 3 * k) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * (k - 1)) * M ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
      _ = (2 ^ (k - 1) * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm (k - 1) 5]
  · intro n hev hperf h8128
    obtain ⟨k, M, hk1, hM_eq, hn_eq, hσM, hrad_le⟩ := even_perfect_decomp_s4 n hev hperf
    have hk_ge12 : 12 ≤ k := by
      by_contra hlt12
      by_cases hk6 : k ≤ 6
      · have h2k : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hk6
        have h2k1 : 2 ^ (k + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        have hn_le : n ≤ 8128 := by
          calc n = 2 ^ k * M := hn_eq
            _ ≤ 2 ^ 6 * (2 ^ 7 - 1) := Nat.mul_le_mul h2k (by omega)
            _ = 8128 := by decide
        omega
      · have hk_cases : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl
        · have hM : M = 255 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_s4 (M := 255) (d := 3) (by decide) (by norm_num) (by norm_num)
          omega
        · have hM : M = 511 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_s4 (M := 511) (d := 7) (by decide) (by norm_num) (by norm_num)
          omega
        · have hM : M = 1023 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_s4 (M := 1023) (d := 3) (by decide) (by norm_num) (by norm_num)
          omega
        · have hM : M = 2047 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_s4 (M := 2047) (d := 23) (by decide) (by norm_num) (by norm_num)
          omega
        · have hM : M = 4095 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_s4 (M := 4095) (d := 3) (by decide) (by norm_num) (by norm_num)
          omega
    have hM_pos : 0 < M := by
      have : 2 ^ 13 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hM_lt : M < 2 ^ (k + 1) := by omega
    have hM3 : M ^ 3 < 2 ^ (3 * (k + 1)) := by
      have h := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
      rwa [← pow_mul, mul_comm (k + 1) 3] at h
    have hexp_le : 21 + 3 * (k + 1) ≤ 5 * k := by omega
    calc
      8192 * (radical n) ^ 8 ≤ 8192 * (2 * M) ^ 8 := Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left hrad_le 8)
      _ = (2 ^ 21 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 21 * 2 ^ (3 * (k + 1))) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
      _ = 2 ^ (21 + 3 * (k + 1)) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * k) * M ^ 5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
      _ = (2 ^ k * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm k 5]
      _ = n ^ 5 := by rw [← hn_eq]
  · have h127 : Nat.Prime 127 := by norm_num
    have h8128_eq : (8128 : ℕ) = 2 ^ 6 * 127 := by norm_num
    have hσ8128 : σ 1 8128 = 2 * 8128 := by
      have hcop : Nat.Coprime (2 ^ 6) 127 := by norm_num
      rw [h8128_eq, isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_prime_pow Nat.prime_two 6,
        show σ 1 127 = σ 1 (127 ^ 1) by norm_num, sigma_one_prime_pow h127 1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num
    have hperf8128 : Nat.Perfect 8128 :=
      (Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num : 0 < 8128)).mpr (by rwa [← sigma_one_apply])
    have hrad8128 : radical 8128 = 254 := by
      unfold radical
      have hpf : (8128 : ℕ).primeFactors = {2, 127} := by
        rw [h8128_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h127.primeFactors]
        decide
      rw [hpf]; decide
    refine ⟨hperf8128, hrad8128, ?_, ?_⟩
    · rw [hrad8128]; norm_num
    · rw [hrad8128]; norm_num

/-- Bloc 4 — Thm 8 : Certificats primaux & duaux exacts dans `ℚ` du Mur LP à `5 / 8` (H2a & C1/C2). -/
theorem klurman_five_eighths_lp_wall_exact_certificates :
    -- (a) Branche H2a (e = 1, f = 2) : Dual + Primal
    ((∀ xp xq xr xrad : ℚ,
        2 * xrad + 2 * xr - xp ≤ 1 → xp ≤ 2 * xq → xq ≤ 4 * xr → 3 * xp ≤ 1 →
        xrad ≤ 5 / 8) ∧
     (∃ xp xm xq xr xrad : ℚ,
        0 ≤ xp ∧ 0 ≤ xm ∧ 0 ≤ xq ∧ 0 ≤ xr ∧ 0 ≤ xrad ∧ xp + 2 * xm = 1 ∧
        2 * xrad - xp ≤ 1 ∧ 2 * xrad + 2 * xr - xp ≤ 1 ∧ xp ≤ 2 * xq ∧ xq ≤ 4 * xr ∧
        3 * xp ≤ 1 ∧ xq + 2 * xr ≤ xm ∧ xp + xq + xr ≤ xrad ∧
        2 * (xp + xq) ≤ 1 ∧ 5 * xq ≤ 1 ∧ xrad = 5 / 8)) ∧
    -- (b) Branche C1/C2 (e = 1, f = 1) : Dual + Primal
    ((∀ xp xq xr xrad : ℚ,
        2 * xrad - xp ≤ 1 → xp ≤ 2 * xq → xq ≤ xr → 2 * xq + 2 * xr + 2 * xp ≤ 1 →
        xrad ≤ 5 / 8) ∧
     (∃ xp xm xq xr xrad : ℚ,
        0 ≤ xp ∧ 0 ≤ xm ∧ 0 ≤ xq ∧ 0 ≤ xr ∧ 0 ≤ xrad ∧ xp + 2 * xm = 1 ∧
        2 * xrad - xp ≤ 1 ∧ xp ≤ 2 * xq ∧ xq ≤ xr ∧ 2 * xq + 2 * xr + 2 * xp ≤ 1 ∧
        3 * xp ≤ 1 ∧ xq + xr ≤ xm ∧ xp + xq + xr ≤ xrad ∧
        2 * (xp + xq) ≤ 1 ∧ 5 * xq ≤ 1 ∧ xrad = 5 / 8)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro xp xq xr xrad hW2 hW3 hW4 hW5; linarith
  · exact ⟨1 / 3, 1 / 3, 1 / 6, 1 / 24, 5 / 8, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  · intro xp xq xr xrad hW1 hC1a hC1b hC1c; linarith
  · exact ⟨1 / 4, 3 / 8, 1 / 8, 1 / 8, 5 / 8, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Bloc 4 — Thm 9 : Filtre anti-*spoof* `O(1)` complet sur `descartesSpoof`. -/
theorem descartesSpoof_radical_regime_tight_v3_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (3 * 3003 ^ 2 < 403 * 22021 ^ 2 ∧
     614 * 3003 ^ 2 < 116467 * 22021 ^ 2 ∧
     7082 * 3003 ^ 2 < 1402843 * 22021 ^ 2) ∧
    (3072 * N ^ 5 < F ^ 8) ∧
    (N ^ 3 < 759375 * (radical N) ^ 5) ∧
    (radical N = 3480477 ∧ 3072 * (radical N) ^ 8 < N ^ 5 ∧ 1020 * (radical N) ^ 18 < N ^ 11) := by
  intro N F
  set a : ℕ := 3003
  set b : ℕ := 22021
  have hN : N = a * (a * b) := by
    dsimp only [N, a, b]; unfold descartesSpoof spoofValue; norm_num
  have hF : F = a * b := by
    dsimp only [F, a, b]; unfold descartesSpoof spoofFormalBaseProduct; norm_num
  have hradN : radical N = 3480477 := descartesSpoof_radical_regime_tight_v2_filter.2.1
  have hN_val : N = 198585576189 := by rw [hN]; dsimp only [a, b]
  have h3072_F : 3072 * N ^ 5 < F ^ 8 := by
    have hcore : 3072 * a ^ 2 < b ^ 3 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 8 * b ^ 5 := by dsimp only [a, b]; positivity
    calc
      3072 * N ^ 5 = (a ^ 8 * b ^ 5) * (3072 * a ^ 2) := by rw [hN]; ring
      _ < (a ^ 8 * b ^ 5) * b ^ 3 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 8 := by rw [hF]; ring
  have hreg3_viol : N ^ 3 < 759375 * (radical N) ^ 5 := by
    rw [hradN, hN_val]
    have h1 : 198585576189 ^ 3 < (2 * 10 ^ 11) ^ 3 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (2 * 10 ^ 11) ^ 3 < 759375 * (34 * 10 ^ 5) ^ 5 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 2 ^ 3 * 10 ^ 8 < 759375 * 34 ^ 5 := by norm_num
      calc
        2 ^ 3 * 10 ^ (11 * 3) = (2 ^ 3 * 10 ^ 8) * 10 ^ 25 := by ring
        _ < (759375 * 34 ^ 5) * 10 ^ 25 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 759375 * (34 ^ 5 * 10 ^ (5 * 5)) := by ring
    have h3 : 759375 * (34 * 10 ^ 5) ^ 5 < 759375 * 3480477 ^ 5 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    exact lt_trans (lt_trans h1 h2) h3
  have h3072_N : 3072 * (radical N) ^ 8 < N ^ 5 := by
    rw [hradN, hN_val]
    have h1 : 3072 * 3480477 ^ 8 < 3072 * (35 * 10 ^ 5) ^ 8 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    have h2 : 3072 * (35 * 10 ^ 5) ^ 8 < (198 * 10 ^ 9) ^ 5 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 3072 * 35 ^ 8 < 198 ^ 5 * 10 ^ 5 := by norm_num
      calc
        3072 * (35 ^ 8 * 10 ^ (5 * 8)) = (3072 * 35 ^ 8) * 10 ^ 40 := by ring
        _ < (198 ^ 5 * 10 ^ 5) * 10 ^ 40 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 198 ^ 5 * 10 ^ (9 * 5) := by ring
    have h3 : (198 * 10 ^ 9) ^ 5 < 198585576189 ^ 5 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    exact lt_trans (lt_trans h1 h2) h3
  have h1020_N : 1020 * (radical N) ^ 18 < N ^ 11 := by
    rw [hradN, hN_val]
    have h1 : 1020 * 3480477 ^ 18 < 1020 * (35 * 10 ^ 5) ^ 18 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    have h2 : 1020 * (35 * 10 ^ 5) ^ 18 < (198 * 10 ^ 9) ^ 11 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 1020 * 35 ^ 18 < 198 ^ 11 * 10 ^ 9 := by norm_num
      calc
        1020 * (35 ^ 18 * 10 ^ (5 * 18)) = (1020 * 35 ^ 18) * 10 ^ 90 := by ring
        _ < (198 ^ 11 * 10 ^ 9) * 10 ^ 90 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 198 ^ 11 * 10 ^ (9 * 11) := by ring
    have h3 : (198 * 10 ^ 9) ^ 11 < 198585576189 ^ 11 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    exact lt_trans (lt_trans h1 h2) h3
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, h3072_F, hreg3_viol, ⟨hradN, h3072_N, h1020_N⟩⟩

end ProbeRRT3S4
end
"""


def main() -> None:
    run_probe("SONDE_1 (Bloc 0 + Bloc 1: H-M cubic & 403/116467/1402843)", SONDE_1)
    run_probe("SONDE_2 (Bloc 2: 3 regimes sous-5/8 7/12, 11/18, 3/5)", SONDE_2)
    run_probe("SONDE_4 (Bloc 3b even 8192/8128 + Bloc 4 LP wall Q & anti-spoof)", SONDE_4)
    print("\nALL 3 PROBES (SONDE 1, SONDE 2, SONDE 4) PASSED WITH 0 WARNINGS & 0 SORRY!")


if __name__ == "__main__":
    main()
