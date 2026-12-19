#!/usr/bin/env python3
"""
Sprint 45 (Cycle 71) Track B — Read-Only Lean v4.37.0 Probe 1 (100% PURE NAT, 0 Real, 0 ABC):
Verifies with `-DwarningAsError=true` (`exit 0`, ZERO `sorry`, pure `#print axioms`):
  1. `sigma_prime_pow_ne_three_pow`: forall t.Prime, 1 <= e, a : Nat, sigma(t^(2*e)) != 3^a
  2. `b1_and_b4_impossible_pure_nat`: kills B1 (c0=2, d0=0) AND B4 (c0=1, d0=0) in 100% pure Nat!
  3. `b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy`: exact pure-Nat g = 3*q1^b < 3*x^2,
     M2 < 6*x^4, AND the r^(2*er) | (P.p + 1) trichotomy (er = 1: q1^(3*f1) < 72*x*Q;
     er = 2: q1^(5*f1) < 2592*x*Q^3)!

READ-ONLY: NEVER modifies any `.lean` file or runs `lake build`.
"""
import subprocess
import sys
import time

LEAN_CODE = r"""module

public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Strategy.Proofs.ResidualLocksTight

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

private theorem m_pos_b5p {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_b5p {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem sigma_pp_pos_b5p {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem odd_of_dvd_odd_b5p {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha | ha
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha) hab))
  · exact ha

private theorem prime_pow_lt_sigma_b5p {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem not_dvd_sigma_self_b5p {q e : ℕ} (hq : q.Prime) : ¬ q ∣ σ 1 (q ^ e) := by
  intro hdvd
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq_pow : q ∣ q ^ (e + 1) := dvd_pow_self q (Nat.succ_ne_zero e)
  have hq_mul : q ∣ (q - 1) * σ 1 (q ^ e) := dvd_mul_of_dvd_right hdvd (q - 1)
  have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp (hgeom.symm ▸ hq_pow)
  exact hq.not_dvd_one hq_one

private theorem not_nine_dvd_phi3_b5p (x : ℕ) : ¬ 9 ∣ x ^ 2 + x + 1 := by
  intro h
  have hmod : (x ^ 2 + x + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  have hr : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + (x % 9) + 1) % 9 := by
    simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hr] at hmod
  have hx : x % 9 < 9 := Nat.mod_lt x (by decide)
  interval_cases (x % 9) <;> norm_num at hmod

private theorem sigma_m_sq_prod_b5p {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_b5p P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem sigma_prime_pow_dvd_index_of_ne_q0_b5p {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  have hprod := sigma_m_sq_prod_b5p P
  have hpair : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) * σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
    rw [hprod]
    have hsub : ({q₀, q} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ σ 1 (x ^ (2 * P.m.factorization x))) hsub
    rwa [Finset.prod_pair hne.symm] at hdvd
  obtain ⟨k, hk⟩ := hp_dvd
  have hmul : P.p * σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p * P.index := by
    rw [← hσ_eq]
    exact dvd_trans (⟨k, by rw [hk]; ring⟩) hpair
  exact (Nat.mul_dvd_mul_iff_left P.hp_prime.pos).mp hmul

private theorem sigma_eq_two_primes_b5p {p₁ p₂ x : ℕ} (hne : p₁ ≠ p₂) (hx_pos : 0 < x)
    (hsub : x.primeFactors ⊆ {p₁, p₂}) :
    x = p₁ ^ x.factorization p₁ * p₂ ^ x.factorization p₂ := by
  have hprod : (∏ p ∈ x.factorization.support, p ^ x.factorization p) = x := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hx_pos.ne'
  have hsupp : x.factorization.support ⊆ {p₁, p₂} := by rwa [Nat.support_factorization]
  have heq : (∏ p ∈ x.factorization.support, p ^ x.factorization p) =
      ∏ p ∈ ({p₁, p₂} : Finset ℕ), p ^ x.factorization p :=
    Finset.prod_subset hsupp fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  conv_lhs => rw [← hprod, heq, Finset.prod_pair hne]

private theorem sigma_eq_three_primes_b5p {q₀ q₁ q₂ x : ℕ}
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (hx_pos : 0 < x) (hsub : x.primeFactors ⊆ {q₀, q₁, q₂}) :
    x = q₀ ^ x.factorization q₀ * q₁ ^ x.factorization q₁ * q₂ ^ x.factorization q₂ := by
  have hprod : (∏ p ∈ x.factorization.support, p ^ x.factorization p) = x := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hx_pos.ne'
  have hsupp : x.factorization.support ⊆ {q₀, q₁, q₂} := by rwa [Nat.support_factorization]
  have heq : (∏ p ∈ x.factorization.support, p ^ x.factorization p) =
      ∏ p ∈ ({q₀, q₁, q₂} : Finset ℕ), p ^ x.factorization p :=
    Finset.prod_subset hsupp fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  conv_lhs => rw [← hprod, heq, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]
  ring

/-! ### Théorème 1 — Lemme Nucléaire `100 % ℕ` : `σ(t^(2e)) ≠ 3^a` -/

theorem sigma_prime_pow_ne_three_pow {t e a : ℕ} (ht : t.Prime) (he : 1 ≤ e) :
    σ 1 (t ^ (2 * e)) ≠ 3 ^ a := by
  intro heq
  have hgt3 : 3 < σ 1 (t ^ (2 * e)) := by
    have h1 := prime_pow_lt_sigma_b5p ht (show 1 ≤ 2 * e by omega)
    have h2 : 4 ≤ t ^ (2 * e) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ t ^ 2 := Nat.pow_le_pow_left ht.two_le 2
        _ ≤ t ^ (2 * e) := Nat.pow_le_pow_right ht.pos (by omega)
    omega
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at heq; omega
  have h3_dvd : 3 ∣ σ 1 (t ^ (2 * e)) := by
    rw [heq]; exact dvd_pow_self 3 (by omega)
  have ht_mod3 : t % 3 = 1 := by
    have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
    by_cases h0 : t % 3 = 0
    · exfalso
      have h3t : 3 ∣ t := Nat.dvd_of_mod_eq_zero h0
      have ht3 : t = 3 := ((ht.eq_one_or_self_of_dvd 3 h3t).resolve_left (by decide)).symm
      rw [ht3] at h3_dvd
      exact not_dvd_sigma_self_b5p Nat.prime_three h3_dvd
    · by_cases h2 : t % 3 = 2
      · exfalso
        have hsum_mod : ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k + 1), t ^ j) % 3 = 1 := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
            rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
            have hpow : t ^ (2 * k + 1) % 3 = 2 := by
              have h1 : t ^ (2 * k) % 3 = 1 := by
                rw [pow_mul, Nat.pow_mod]
                have ht2 : t ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, h2]
                rw [ht2, one_pow]; decide
              rw [pow_succ, Nat.mul_mod, h1, h2]
            have hpow2 : t ^ (2 * k + 2) % 3 = 1 := by
              rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, Nat.mul_mod, hpow, h2]
            omega
        have h1 : σ 1 (t ^ (2 * e)) % 3 = 1 := by
          rw [sigma_one_prime_pow ht]; exact hsum_mod e
        have h0' : σ 1 (t ^ (2 * e)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
        omega
      · omega
  have hsum_mod1 : ∀ m : ℕ, (∑ j ∈ Finset.range m, t ^ j) % 3 = m % 3 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have htm : t ^ m % 3 = 1 := by rw [Nat.pow_mod, ht_mod3, one_pow]; decide
      omega
  have h3_dvd_exp : 3 ∣ 2 * e + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : σ 1 (t ^ (2 * e)) % 3 = (2 * e + 1) % 3 := by
      rw [sigma_one_prime_pow ht]; exact hsum_mod1 (2 * e + 1)
    have h0' : σ 1 (t ^ (2 * e)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
    omega
  obtain ⟨m, hm⟩ := h3_dvd_exp
  have hm1 : 1 ≤ m := by omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow ht (2 * e)
  have hgeom_m := one_add_pred_mul_sigma_one_prime_pow ht (m - 1)
  have hm_sub : m - 1 + 1 = m := by omega
  rw [hm_sub] at hgeom_m
  have hfac : σ 1 (t ^ (2 * e)) = σ 1 (t ^ (m - 1)) * ((t ^ m) ^ 2 + t ^ m + 1) := by
    have hmul : (t - 1) * σ 1 (t ^ (2 * e)) =
        (t - 1) * (σ 1 (t ^ (m - 1)) * ((t ^ m) ^ 2 + t ^ m + 1)) := by
      have ht3m : t ^ (2 * e + 1) = (t ^ m) ^ 3 := by rw [hm, mul_comm, pow_mul]
      have h1 : 1 + (t - 1) * σ 1 (t ^ (2 * e)) = (t ^ m) ^ 3 := by rw [← ht3m]; exact hgeom
      have h2 : (t - 1) * σ 1 (t ^ (m - 1)) + 1 = t ^ m := by linarith [hgeom_m]
      set u := (t - 1) * σ 1 (t ^ (m - 1))
      have h3 : (u + 1) ^ 3 = 1 + u * ((u + 1) ^ 2 + (u + 1) + 1) := by ring
      rw [h2] at h3
      have h4 : (t - 1) * σ 1 (t ^ (2 * e)) = u * ((t ^ m) ^ 2 + t ^ m + 1) := by linarith
      dsimp only [u] at h4; linarith
    exact Nat.eq_of_mul_eq_mul_left (by have := ht.two_le; omega) hmul
  have hphi_dvd : (t ^ m) ^ 2 + t ^ m + 1 ∣ 3 ^ a := by
    rw [← heq, hfac]; exact dvd_mul_left _ _
  obtain ⟨b, _, hb_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hphi_dvd
  have hb_le1 : b ≤ 1 := by
    by_contra h2
    have h9 : 9 ∣ (t ^ m) ^ 2 + t ^ m + 1 := by
      rw [hb_eq]
      exact ⟨3 ^ (b - 2), by rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, show 2 + (b - 2) = b by omega]⟩
    exact not_nine_dvd_phi3_b5p (t ^ m) h9
  have htm2 : 2 ≤ t ^ m := by
    calc 2 ≤ t := ht.two_le
      _ = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ m := Nat.pow_le_pow_right ht.pos hm1
  have hge7 : 7 ≤ (t ^ m) ^ 2 + t ^ m + 1 := by nlinarith
  have hle3 : (t ^ m) ^ 2 + t ^ m + 1 ≤ 3 := by
    rw [hb_eq]; calc 3 ^ b ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hb_le1
      _ = 3 := pow_one 3
  omega

/-- **Corollaire pur `ℕ`** : élimine instantanément `B1` et `B4` (`d₀ = 0`, zéro *abc*) ! -/
theorem b1_and_b4_impossible_pure_nat
    {n q₀ q₁ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
    (hd0 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 0) : False := by
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_b5p P).ne'⟩
  have he₁ : 1 ≤ P.m.factorization q₁ :=
    (hq₁_p.dvd_iff_one_le_factorization (m_pos_b5p P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have hσ_dvd : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_b5p P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ_pos : 0 < σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := sigma_pp_pos_b5p hq₁_p _
  have hsub : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).primeFactors ⊆ {q₀, q₁, 3} := by
    intro w hw; rw [← hpf]
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hσ_dvd,
        (index_pos_b5p P).ne'⟩
  have h3 := sigma_eq_three_primes_b5p hne01 hne03 hne13 hσ_pos hsub
  have hv1 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₁ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_b5p hq₁_p)
  rw [hd0, hv1, pow_zero, pow_zero, one_mul, one_mul] at h3
  exact sigma_prime_pow_ne_three_pow hq₁_p he₁ h3

/-! ### Auxiliaire purement algébrique (`IMP-03` : contexte minimal, `0.01 s`) -/

private theorem elim_pure_nat_b5p
    {x q₀ g L R S_tail C₁ Y f2p : ℕ}
    (hx4 : 4 ≤ x) (_hg3 : 3 ≤ g) (hQ5 : 5 ≤ C₁ * Y)
    (hC1_pos : 0 < C₁) (hY_pos : 0 < Y) (_hR_pos : 0 < R) (hf2_pos : 0 < f2p)
    (hxq0 : x * q₀ + 1 = C₁ * Y)
    (hEqI : x * (R + S_tail) + f2p * Y = f2p * C₁ * Y ^ 2)
    (hgp1 : g * (L * R) = q₀ ^ 2 + q₀ + 1 + g)
    (h2S_lt_R : 2 * S_tail < R) :
    let M₂ := x ^ 2 * (g + 1) - x + 1
    x * R ≤ f2p * (x - 1) * C₁ * Y + C₁ * x * S_tail + f2p * M₂ ∧
    f2p * C₁ * Y ^ 2 < 2 * x * R := by
  intro M₂
  have hx_le_x2 : x ≤ x ^ 2 := by nlinarith
  have hx_le_M : x ≤ x ^ 2 * (g + 1) := by nlinarith
  have hM2_pos : 0 < M₂ := by dsimp only [M₂]; omega
  have hElim : f2p * x ^ 2 * g * L * R =
      C₁ * x * R + f2p * (x - 1) * C₁ * Y + C₁ * x * S_tail + f2p * M₂ := by
    zify [show 1 ≤ x by omega, hx_le_M] at hxq0 hEqI hgp1 ⊢
    have hxq0z : (x : ℤ) * (q₀ : ℤ) = (C₁ : ℤ) * (Y : ℤ) - 1 := by linarith
    have hEqIIz : (x : ℤ) ^ 2 * (g : ℤ) * ((L : ℤ) * (R : ℤ)) =
        ((C₁ : ℤ) * (Y : ℤ)) ^ 2 + ((x : ℤ) - 2) * ((C₁ : ℤ) * (Y : ℤ)) +
          ((x : ℤ) ^ 2 * ((g : ℤ) + 1) - (x : ℤ) + 1) := by
      have h1 : (x : ℤ) ^ 2 * ((g : ℤ) * ((L : ℤ) * (R : ℤ))) =
          ((x : ℤ) * (q₀ : ℤ)) ^ 2 + (x : ℤ) * ((x : ℤ) * (q₀ : ℤ)) + (x : ℤ) ^ 2 * ((g : ℤ) + 1) := by
        rw [hgp1]; ring
      rw [hxq0z] at h1; linarith
    have hM2z : (M₂ : ℤ) = (x : ℤ) ^ 2 * ((g : ℤ) + 1) - (x : ℤ) + 1 := by
      dsimp only [M₂]; zify [hx_le_M]
    rw [hM2z]; nlinarith
  have hDelta : C₁ + 1 ≤ f2p * x * g * L := by
    have hlt : C₁ * (x * R) < (f2p * x * g * L) * (x * R) := by
      have hpos : 0 < f2p * M₂ := Nat.mul_pos hf2_pos hM2_pos
      have h1 : (f2p * x * g * L) * (x * R) = f2p * x ^ 2 * g * L * R := by ring
      have h2 : C₁ * (x * R) = C₁ * x * R := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hMain : x * R ≤ f2p * (x - 1) * C₁ * Y + C₁ * x * S_tail + f2p * M₂ := by
    have h1 : (C₁ + 1) * (x * R) ≤ (f2p * x * g * L) * (x * R) := Nat.mul_le_mul_right _ hDelta
    have h2 : (f2p * x * g * L) * (x * R) = f2p * x ^ 2 * g * L * R := by ring
    have h3 : (C₁ + 1) * (x * R) = C₁ * x * R + x * R := by ring
    omega
  have hCY2 : f2p * C₁ * Y ^ 2 < 2 * x * R := by
    have h1 : 3 * (f2p * C₁ * Y ^ 2) < 4 * (f2p * C₁ * Y ^ 2 - f2p * Y) := by
      have hsub : f2p * Y ≤ f2p * C₁ * Y ^ 2 := by
        calc f2p * Y = f2p * 1 * (Y * 1) := by ring
          _ ≤ f2p * C₁ * (Y * Y) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hC1_pos) (Nat.mul_le_mul_left _ hY_pos)
          _ = f2p * C₁ * Y ^ 2 := by ring
      have h4 : 4 * (f2p * Y) < f2p * C₁ * Y ^ 2 := by
        have : 4 * (f2p * Y) < (C₁ * Y) * (f2p * Y) :=
          Nat.mul_lt_mul_of_pos_right (by omega : 4 < C₁ * Y) (Nat.mul_pos hf2_pos hY_pos)
        linarith
      omega
    have h2 : f2p * C₁ * Y ^ 2 - f2p * Y = x * (R + S_tail) := by omega
    rw [h2] at h1
    have h3 : 2 * (R + S_tail) < 3 * R := by omega
    have h4 : 4 * (x * (R + S_tail)) < 6 * (x * R) := by
      have := Nat.mul_lt_mul_of_pos_left h3 (show 0 < 2 * x by omega)
      linarith
    have h5 : 2 * x * R = 2 * (x * R) := by ring
    omega
  exact ⟨hMain, hCY2⟩

/-! ### Théorème 2 — Dichotomie `100 % ℕ` de `B5` (`g < 3*x²`, `M₂ < 6*x⁴` & trichotomie `r^(2e_r) ∣ P.p + 1`) -/

theorem b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy
    {n q₀ q₁ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1)
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne13 : q₁ ≠ 3)
    (hq₀_mod3 : q₀ % 3 = 1)
    (hr_pure : r ∈ P.m.primeFactors \ P.index.primeFactors)
    {d₂ f₁ f₂ : ℕ}
    (hσq1 : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ * 3 ^ d₂)
    (hσr : σ 1 (r ^ (2 * P.m.factorization r)) = q₀ * q₁ ^ f₁ * 3 ^ f₂) :
    let e₁ := P.m.factorization q₁
    let er := P.m.factorization r
    let x := (q₁ - 1) * 3 ^ d₂
    let g := eulerGeneratorCofactor P q₀
    let Q := q₁ ^ (2 * e₁ + 1)
    let M₂ := x ^ 2 * (g + 1) - x + 1
    (4 ≤ x ∧ 3 ≤ g ∧ g < 3 * x ^ 2 ∧ M₂ < 6 * x ^ 4 ∧ f₁ ≤ 2 * e₁ ∧
      (Q < 6 * M₂ ∨ q₁ ^ f₁ < 6 * x ∨
        (q₁ ^ f₁) ^ 2 < 2 * 6 ^ (2 * er) * x * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ (2 * er - 1))) := by
  intro e₁ er x g Q M₂
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_b5p P).ne'⟩
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_b5p hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_m) hm_n)
  have hq₁_ge5 : 5 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  have he₁_ge1 : 1 ≤ e₁ :=
    (hq₁_p.dvd_iff_one_le_factorization (m_pos_b5p P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
  have hr_not_d : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_odd : Odd r := odd_of_dvd_odd_b5p hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
  have hr_ne3 : r ≠ 3 := fun h3 ↦ hr_not_d (by rw [h3, hpf]; simp)
  have hr_ge5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have her_ge1 : 1 ≤ er :=
    (hr_p.dvd_iff_one_le_factorization (m_pos_b5p P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hx_ge4 : 4 ≤ x := by
    have h1 : 1 ≤ 3 ^ d₂ := Nat.one_le_pow _ _ (by decide)
    have h2 : 4 ≤ q₁ - 1 := by omega
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ (q₁ - 1) * 3 ^ d₂ := Nat.mul_le_mul h2 h1
  have hx_lt_x2 : x < x ^ 2 := by nlinarith
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1
    rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_d (index_pos_b5p P)
  have h3_dvd_g : 3 ∣ g := by
    have h3_phi : 3 ∣ q₀ ^ 2 + q₀ + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      have hm : (q₀ ^ 2 + q₀ + 1) % 3 = ((q₀ % 3) ^ 2 + (q₀ % 3) + 1) % 3 := by
        simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      rw [hm, hq₀_mod3]; decide
    rw [← hpg] at h3_phi
    rcases Nat.prime_three.dvd_mul.mp h3_phi with hg3 | hp3
    · exact hg3
    · exfalso
      have hp3' : P.p = 3 := ((P.hp_prime.eq_one_or_self_of_dvd 3 hp3).resolve_left (by decide)).symm
      have := P.hp4; omega
  have hg_ge3 : 3 ≤ g := Nat.le_of_dvd hg_pos h3_dvd_g
  have h9_ndvd_g : ¬ 9 ∣ g := fun h9 ↦
    not_nine_dvd_phi3_b5p q₀ (hpg ▸ dvd_mul_of_dvd_left h9 P.p)
  have hg_v3 : g.factorization 3 = 1 := by
    have hge1 : 1 ≤ g.factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization hg_pos.ne').mp h3_dvd_g
    have hlt2 : ¬ 2 ≤ g.factorization 3 := fun h2 ↦
      h9_ndvd_g (by
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hg_pos.ne').mpr h2
        simpa using this)
    omega
  have hq0_ndvd_g : ¬ q₀ ∣ g := fun h0 ↦ by
    have h0' : q₀ ∣ σ 1 (q₀ ^ 2) := by
      rw [sigma_one_prime_pow hq₀_p]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      rw [show 1 + q₀ + q₀ ^ 2 = g * P.p by linarith]
      exact dvd_mul_of_dvd_left h0 P.p
    exact not_dvd_sigma_self_b5p hq₀_p h0'
  have hg_sub : g.primeFactors ⊆ {q₁, 3} := by
    intro w hw
    have hwd : w ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hg_dvd_d,
        (index_pos_b5p P).ne'⟩
    rw [hpf] at hwd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwd ⊢
    rcases hwd with rfl | h1 | h3
    · exact absurd (Nat.dvd_of_mem_primeFactors hw) hq0_ndvd_g
    · exact Or.inl h1
    · exact Or.inr h3
  set b := g.factorization q₁
  have hg_eq : g = 3 * q₁ ^ b := by
    have h := sigma_eq_two_primes_b5p hne13 hg_pos hg_sub
    rw [hg_v3, pow_one] at h; linarith
  have hb_le : b ≤ 2 * e₁ := by
    have h1 : b ≤ P.index.factorization q₁ :=
      (Nat.factorization_le_iff_dvd hg_pos.ne' (index_pos_b5p P).ne').mpr hg_dvd_d q₁
    have h2 : P.index.factorization q₁ ≤ (P.m ^ 2).factorization q₁ :=
      (Nat.factorization_le_iff_dvd (index_pos_b5p P).ne' (pow_ne_zero 2 (m_pos_b5p P).ne')).mpr hd_m2 q₁
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    omega
  have hxq0 : x * q₀ + 1 = Q := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσq1] at hgeom; dsimp only [x, Q]; linarith
  have hQ_ge5 : 5 ≤ Q := by
    calc 5 ≤ q₁ := hq₁_ge5
      _ = q₁ ^ 1 := (pow_one q₁).symm
      _ ≤ q₁ ^ (2 * e₁ + 1) := Nat.pow_le_pow_right hq₁_p.pos (by omega)
  have hpoly_g : x ^ 2 * (q₀ ^ 2 + q₀ + 1) = Q * (Q + x - 2) + (x ^ 2 - x + 1) := by
    have hxq0z : (x : ℤ) * (q₀ : ℤ) = (Q : ℤ) - 1 := by
      have h1 : (x : ℤ) * (q₀ : ℤ) + 1 = (Q : ℤ) := by exact_mod_cast hxq0
      linarith
    zify [show 2 ≤ Q + x by omega, show x ≤ x ^ 2 by omega]
    have : (x : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + (q₀ : ℤ) + 1) =
        ((x : ℤ) * (q₀ : ℤ)) ^ 2 + (x : ℤ) * ((x : ℤ) * (q₀ : ℤ)) + (x : ℤ) ^ 2 := by ring
    rw [this, hxq0z]; ring
  have hqb_lt_x2 : q₁ ^ b < x ^ 2 := by
    have hqb_dvd_lhs : q₁ ^ b ∣ x ^ 2 * (q₀ ^ 2 + q₀ + 1) := by
      rw [← hpg, hg_eq]; exact ⟨x ^ 2 * 3 * P.p, by ring⟩
    have hqb_dvd_Q : q₁ ^ b ∣ Q := Nat.pow_dvd_pow q₁ (by omega : b ≤ 2 * e₁ + 1)
    have hqb_dvd_rem : q₁ ^ b ∣ x ^ 2 - x + 1 := by
      rw [hpoly_g] at hqb_dvd_lhs
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hqb_dvd_Q _)).mp hqb_dvd_lhs
    have hle := Nat.le_of_dvd (by omega : 0 < x ^ 2 - x + 1) hqb_dvd_rem
    omega
  have hg_lt : g < 3 * x ^ 2 := by rw [hg_eq]; omega
  have hM2_lt : M₂ < 6 * x ^ 4 := by
    have hx_le_g : x ≤ x ^ 2 * (g + 1) := by nlinarith
    have h1 : x ^ 2 * (g + 1) ≤ x ^ 2 * (3 * x ^ 2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : M₂ ≤ x ^ 2 * (g + 1) := by dsimp only [M₂]; omega
    have h3 : x ^ 2 * (3 * x ^ 2) < 6 * x ^ 4 := by nlinarith
    omega
  have hr_ne_q0 : r ≠ q₀ := fun h ↦ hr_not_d (by rw [h, hpf]; simp)
  have hσr_dvd_d : σ 1 (r ^ (2 * er)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_b5p P hα1 hq₀_m hp_dvd hr_m hr_ne_q0
  have hf₁_le : f₁ ≤ 2 * e₁ := by
    have h1 : q₁ ^ f₁ ∣ P.index := dvd_trans ⟨q₀ * 3 ^ f₂, by rw [hσr]; ring⟩ hσr_dvd_d
    have h2 : f₁ ≤ P.index.factorization q₁ :=
      (hq₁_p.pow_dvd_iff_le_factorization (index_pos_b5p P).ne').mp h1
    have h3 : P.index.factorization q₁ ≤ (P.m ^ 2).factorization q₁ :=
      (Nat.factorization_le_iff_dvd (index_pos_b5p P).ne' (pow_ne_zero 2 (m_pos_b5p P).ne')).mpr hd_m2 q₁
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h3
    omega
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h1 := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h1
    linarith
  have hr_pow_dvd_p1 : r ^ (2 * er) ∣ P.p + 1 := by
    have hpm : (P.p + 1) * P.index = 2 * P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [hp1_eq]; ring
    have hr_dvd_m2 : r ^ (2 * er) ∣ 2 * P.m ^ 2 := by
      have hrm : r ^ er ∣ P.m := Nat.ordProj_dvd P.m r
      have hrm2 : r ^ (2 * er) ∣ P.m ^ 2 := by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hrm 2
      exact dvd_mul_of_dvd_right hrm2 2
    rw [← hpm] at hr_dvd_m2
    have hcop_r_d : Nat.Coprime (r ^ (2 * er)) P.index :=
      Nat.Coprime.pow_left _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
        hr_not_d (Nat.mem_primeFactors.mpr ⟨hr_p, hd, (index_pos_b5p P).ne'⟩))
    exact hcop_r_d.dvd_mul_right.mp hr_dvd_m2
  obtain ⟨L, hL_eq⟩ := hr_pow_dvd_p1
  set Y := q₁ ^ f₁
  set C₁ := q₁ ^ (2 * e₁ + 1 - f₁)
  set R := r ^ (2 * er)
  set S_tail := σ 1 (r ^ (2 * er - 1))
  have hC1Y : C₁ * Y = Q := by
    dsimp only [C₁, Y, Q]; rw [← pow_add, show 2 * e₁ + 1 - f₁ + f₁ = 2 * e₁ + 1 by omega]
  have hσr_split : σ 1 (r ^ (2 * er)) = R + S_tail := by
    dsimp only [R, S_tail]
    rw [sigma_one_prime_pow hr_p, sigma_one_prime_pow hr_p]
    have hsub : 2 * er - 1 + 1 = 2 * er := by omega
    rw [hsub, Finset.sum_range_succ]; ring
  have hEqI : x * (R + S_tail) + 3 ^ f₂ * Y = 3 ^ f₂ * C₁ * Y ^ 2 := by
    have h1 : x * (R + S_tail) = (x * q₀) * (3 ^ f₂ * Y) := by
      rw [← hσr_split, hσr]; dsimp only [Y]; ring
    have h2 : x * q₀ + 1 = C₁ * Y := by rw [hC1Y]; exact hxq0
    calc x * (R + S_tail) + 3 ^ f₂ * Y = (x * q₀) * (3 ^ f₂ * Y) + 1 * (3 ^ f₂ * Y) := by rw [h1, one_mul]
      _ = (x * q₀ + 1) * (3 ^ f₂ * Y) := by ring
      _ = (C₁ * Y) * (3 ^ f₂ * Y) := by rw [h2]
      _ = 3 ^ f₂ * C₁ * Y ^ 2 := by ring
  have hgp1 : g * (L * R) = q₀ ^ 2 + q₀ + 1 + g := by
    have : L * R = P.p + 1 := by rw [mul_comm, ← hL_eq]
    rw [this]; linarith [hpg]
  have hrS_lt : r * S_tail < 2 * R := by
    have hgeom_r := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er - 1)
    have hsub : 2 * er - 1 + 1 = 2 * er := by omega
    rw [hsub] at hgeom_r
    have hlt1 : (r - 1) * S_tail < R := by dsimp only [R, S_tail]; omega
    calc r * S_tail ≤ 2 * (r - 1) * S_tail := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((r - 1) * S_tail) := by ring
      _ < 2 * R := Nat.mul_lt_mul_of_pos_left hlt1 (by decide)
  have h2S_lt_R : 2 * S_tail < R := by
    have h5 : 5 * S_tail < 2 * R := lt_of_le_of_lt (Nat.mul_le_mul_right _ hr_ge5) hrS_lt
    omega
  have hElim_pair := elim_pure_nat_b5p hx_ge4 hg_ge3 (hC1Y.symm ▸ hQ_ge5)
    (pow_pos hq₁_p.pos _) (pow_pos hq₁_p.pos _) (pow_pos hr_p.pos _) (pow_pos (by decide) f₂)
    (hC1Y.symm ▸ hxq0) hEqI hgp1 h2S_lt_R
  have hMain_le : x * R ≤ 3 ^ f₂ * (x - 1) * C₁ * Y + C₁ * x * S_tail + 3 ^ f₂ * M₂ := hElim_pair.1
  have hCY2_lt_2xR : 3 ^ f₂ * C₁ * Y ^ 2 < 2 * x * R := hElim_pair.2
  refine ⟨hx_ge4, hg_ge3, hg_lt, hM2_lt, hf₁_le, ?_⟩
  set T₁ := 3 ^ f₂ * (x - 1) * C₁ * Y
  set T₂ := C₁ * x * S_tail
  set T₃ := 3 ^ f₂ * M₂
  have h3max : x * R ≤ 3 * T₁ ∨ x * R ≤ 3 * T₂ ∨ x * R ≤ 3 * T₃ := by
    by_contra h
    push Not at h
    exact absurd hMain_le (by linarith [h.1, h.2.1, h.2.2])
  rcases h3max with hT1 | hT2 | hT3
  · right; left
    have h1 : 3 ^ f₂ * C₁ * Y ^ 2 < 6 * x * (3 ^ f₂ * C₁ * Y) := by
      have hle1 : 2 * (3 * T₁) ≤ 6 * x * (3 ^ f₂ * C₁ * Y) := by
        dsimp only [T₁]
        have := Nat.mul_le_mul_right (3 ^ f₂ * C₁ * Y) (Nat.sub_le x 1)
        linarith
      linarith
    have h2 : (3 ^ f₂ * C₁ * Y) * Y < (3 ^ f₂ * C₁ * Y) * (6 * x) := by
      calc (3 ^ f₂ * C₁ * Y) * Y = 3 ^ f₂ * C₁ * Y ^ 2 := by ring
        _ < 6 * x * (3 ^ f₂ * C₁ * Y) := h1
        _ = (3 ^ f₂ * C₁ * Y) * (6 * x) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  · right; right
    have hR_le : R ≤ 3 * C₁ * S_tail := by
      have : x * R ≤ x * (3 * C₁ * S_tail) := by dsimp only [T₂] at hT2; linarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hr_lt : r < 6 * C₁ := by
      have h1 : r * R < (6 * C₁) * R := by
        calc r * R ≤ r * (3 * C₁ * S_tail) := Nat.mul_le_mul_left r hR_le
          _ = 3 * C₁ * (r * S_tail) := by ring
          _ < 3 * C₁ * (2 * R) := Nat.mul_lt_mul_of_pos_left hrS_lt (by positivity)
          _ = (6 * C₁) * R := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hR_lt : R < (6 * C₁) ^ (2 * er) := Nat.pow_lt_pow_left hr_lt (by omega)
    have hCY2_lt : C₁ * Y ^ 2 < 2 * x * (6 * C₁) ^ (2 * er) := by
      have h1 : C₁ * Y ^ 2 ≤ 3 ^ f₂ * C₁ * Y ^ 2 := by
        have := Nat.mul_le_mul_right (C₁ * Y ^ 2) (Nat.one_le_pow f₂ 3 (by decide))
        simpa [mul_assoc] using this
      calc C₁ * Y ^ 2 ≤ 3 ^ f₂ * C₁ * Y ^ 2 := h1
        _ < 2 * x * R := hCY2_lt_2xR
        _ < 2 * x * (6 * C₁) ^ (2 * er) := Nat.mul_lt_mul_of_pos_left hR_lt (by omega)
    have hpow_split : (6 * C₁) ^ (2 * er) = C₁ * (6 ^ (2 * er) * C₁ ^ (2 * er - 1)) := by
      rw [mul_pow]
      have hsub : (2 * er - 1) + 1 = 2 * er := by omega
      have hCpow : C₁ ^ (2 * er) = C₁ ^ (2 * er - 1) * C₁ := by
        conv_lhs => rw [← hsub]
        rw [pow_succ]
      rw [hCpow]; ring
    rw [hpow_split] at hCY2_lt
    have hmul : C₁ * Y ^ 2 < C₁ * (2 * 6 ^ (2 * er) * x * C₁ ^ (2 * er - 1)) := by linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  · left
    have h1 : 3 ^ f₂ * (C₁ * Y ^ 2) < 3 ^ f₂ * (6 * M₂) := by dsimp only [T₃] at hT3; linarith
    have h2 : C₁ * Y ^ 2 < 6 * M₂ := Nat.lt_of_mul_lt_mul_left h1
    have h3 : Q ≤ C₁ * Y ^ 2 := by
      rw [← hC1Y]; calc C₁ * Y = C₁ * Y * 1 := (mul_one _).symm
        _ ≤ C₁ * Y * Y := Nat.mul_le_mul_left _ (pow_pos hq₁_p.pos f₁)
        _ = C₁ * Y ^ 2 := by ring
    exact lt_of_le_of_lt h3 h2

#print axioms sigma_prime_pow_ne_three_pow
#print axioms b1_and_b4_impossible_pure_nat
#print axioms b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy

end Strategy.Proofs
end
"""

def main():
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=LEAN_CODE,
        text=True,
        capture_output=True,
        cwd="/home/pg/projects/perfect-number",
    )
    dt = time.perf_counter() - t0
    print(f"Exit code: {proc.returncode} ({dt:.2f}s, {len(LEAN_CODE.splitlines())} lines)")
    if proc.stdout:
        print("=== STDOUT ===")
        print(proc.stdout)
    if proc.stderr:
        print("=== STDERR ===")
        print(proc.stderr)
    sys.exit(proc.returncode)

if __name__ == "__main__":
    main()
