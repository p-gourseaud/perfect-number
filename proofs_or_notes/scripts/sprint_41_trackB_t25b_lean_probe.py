#!/usr/bin/env python3
"""
Sprint 41 Track B — Full End-to-End Read-Only Lean v4.37.0 Probe for T25b:
  KanoldUniformExponentsV3.lean
Dynamically generates the 100% Nat / ZMod Lean module (ZERO sorry, ZERO instance, ZERO Real,
ZERO Pocklington, max_p <= 305_771) covering:
  - 3 NEW infinite congruence classes (`mod 35 = 17`, `mod 25 = 12`, `mod 51 = 25`),
  - 5 BRAND-NEW zero-branching composite uniform contradictions:
      e_q in {25, 31, 34, 49, 62} (M^50, M^62, M^68, M^98, M^124),
  - Anti-spoof theorem (`descartesSpoof_kanold_uniform_exponents_v3_filter`),
and verifies ALL 9 public theorems via `lake env lean --stdin -DwarningAsError=true` + `#print axioms`.
"""
import subprocess
import sys
import time
import sympy as sp

BOUND = 310000
PRIMES = list(sp.primerange(3, BOUND + 1))
PM1 = {}
def get_pm1(d):
    if d not in PM1:
        PM1[d] = [r for r in PRIMES if (r - 1) % d == 0]
    return PM1[d]

def build_pruned_edges(e, ell, a_val, seeds_m):
    m = 2 * e + 1
    cap = (2 * e) // a_val
    target = cap + 2
    divs = [d for d in sp.divisors(m) if d > 1]
    pds_map = {d: list(sp.factorint(d).keys()) for d in divs}
    queue = list(seeds_m)
    seen = set(seeds_m)
    found_S = {s for s in seeds_m if s % ell == 1}
    edges = []
    idx = 0
    while idx < len(queue) and len(found_S) < target:
        q = queue[idx]
        idx += 1
        for d in divs:
            pds = pds_map[d]
            for r in get_pm1(d):
                if r in seen:
                    continue
                if pow(q, d, r) == 1 and all(pow(q, d // pd, r) != 1 for pd in pds):
                    seen.add(r)
                    edges.append((q, d, r))
                    if r % ell == 1:
                        found_S.add(r)
                    if r % 4 == 3:
                        queue.append(r)
                    if len(found_S) >= target:
                        break
            if len(found_S) >= target:
                break
    parent = {r: (q, d) for (q, d, r) in edges}
    anc = set(found_S)
    stack = list(found_S)
    while stack:
        cur = stack.pop()
        if cur in parent:
            q, _ = parent[cur]
            if q not in anc:
                anc.add(q)
                stack.append(q)
    pruned = [(q, d, r) for (q, d, r) in edges if r in anc]
    S_list = sorted(found_S)[:target]
    return pruned, S_list, target

def generate_lean():
    configs = [
        ("twentyfive", 25, 3, 1, [3], "h3_m"),
        ("thirtyone", 31, 3, 2, [3, 7], "h37_m"),
        ("thirtyfour", 34, 3, 1, [3], "h3_m"),
        ("fortynine", 49, 3, 2, [3, 7, 11, 23], "h371123_m"),
        ("sixtytwo", 62, 5, 3, [5, 11, 71], "h51171_m"),
    ]
    all_primes = {3, 5, 7, 11, 13, 17, 23, 43, 71, 1871, 34511, 45319}
    built = []
    for name, e, ell, a_val, seeds, seed_tag in configs:
        pruned, S_list, target = build_pruned_edges(e, ell, a_val, seeds)
        for q, _, r in pruned:
            all_primes.add(q)
            all_primes.add(r)
        for s in S_list:
            all_primes.add(s)
        built.append((name, e, ell, a_val, seeds, seed_tag, pruned, S_list, target))

    lines = []
    lines.append(r'''module

public import Strategy.Proofs.KanoldUniformExponentsV2
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

public section

namespace T25bKanoldUniformV3Probe

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Certificats de primalité & moteur zéro-branchement (`100 % ℕ`) -/
''')
    for p in sorted(all_primes):
        lines.append(f"private lemma pr_{p}_k3 : Nat.Prime {p} := by norm_num")

    lines.append(r'''
private lemma m_pos_k3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private lemma sigma_pp_pos_k3 {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private lemma sigma_m_sq_ne_zero_k3 {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ≠ 0 := by
  rw [P.hsigma_m]
  exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)).ne'

private lemma sigma_m_sq_dvd_two_mul_k3 {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ∣ 2 * n := by
  rw [P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  exact ⟨2 * P.s * P.v ^ 2, by ring⟩

private lemma sigma_m_sq_eq_prod_k3 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_k3 P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private lemma prime_dvd_two_mul_n_mem_or_eq_p_k3 {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ 2 * n) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hr_dvd_n : r ∣ n := by
    rcases hr.dvd_mul.mp hdvd with hr2 | hrn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
    · exact hrn
  rw [P.hn_eq] at hr_dvd_n
  rcases hr.dvd_mul.mp hr_dvd_n with hrp | hrm2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos_k3 P).ne'⟩)

private lemma mem_m_of_dvd_two_mul_n_mod_four_three_k3 {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hmod : r % 4 = 3) (hdvd : r ∣ 2 * n) : r ∈ P.m.primeFactors := by
  rcases prime_dvd_two_mul_n_mem_or_eq_p_k3 P hr (by omega) hdvd with hEq | hmem
  · exfalso; have := P.hp4; omega
  · exact hmem

private lemma factorization_two_mul_n_eq_two_mul_m_k3 {n q : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (hq_ne2 : q ≠ 2) (hq_nep : q ≠ P.p) :
    (2 * n).factorization q = 2 * P.m.factorization q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : P.m ≠ 0 := (m_pos_k3 P).ne'
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have h2_q : (2 : ℕ).factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]; right; left; intro hdvd
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hdvd)
  have hp_q : P.p.factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]; right; left; intro hdvd
    exact hq_nep ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp hdvd)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply, h2_q, zero_add]
  conv_lhs => rw [P.hn_eq]
  rw [Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow, Nat.factorization_pow,
    smul_apply, smul_apply, hp_q, smul_zero, zero_add, smul_eq_mul]

private lemma prime_dvd_sigma_of_powMod_k3 {q e d r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r ∣ σ 1 (q ^ (2 * e)) := by
  have hqd : q ^ d % r = 1 := by
    rw [← powModFuelK6_eq 40 q d r hd_lt]; exact hpow
  obtain ⟨t, ht⟩ := hd_dvd
  have hq2e1 : q ^ (2 * e + 1) % r = 1 := by
    rw [ht, pow_mul, Nat.pow_mod, hqd, one_pow, Nat.mod_eq_of_lt hr.one_lt]
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have hr_dvd_prod : r ∣ (q - 1) * σ 1 (q ^ (2 * e)) := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (1 + (q - 1) * σ 1 (q ^ (2 * e))) % r = 1 := by rwa [hgeom]
    rw [Nat.add_mod, Nat.mod_eq_of_lt hr.one_lt] at h1
    have hlt := Nat.mod_lt ((q - 1) * σ 1 (q ^ (2 * e))) hr.pos
    by_contra hne
    have hpos : 1 ≤ ((q - 1) * σ 1 (q ^ (2 * e))) % r := by omega
    have hr2 : 2 ≤ r := hr.two_le
    by_cases hsum : 1 + ((q - 1) * σ 1 (q ^ (2 * e))) % r < r
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have : 1 + ((q - 1) * σ 1 (q ^ (2 * e))) % r = r := by omega
      rw [this, Nat.mod_self] at h1; omega
  have hr_ndvd_q1 : ¬ r ∣ q - 1 := by
    intro hdiv
    have hq1 : 1 ≤ q := hq.one_le
    have : q % r = 1 := by
      have h1 : ((q - 1) + 1) % r = 1 := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr.one_lt]
      rwa [Nat.sub_add_cancel hq1] at h1
    exact hmod1 this
  exact (hr.dvd_mul.mp hr_dvd_prod).resolve_left hr_ndvd_q1

private lemma step_n_of_powMod_k3 {n e q d r : ℕ} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hq_p := Nat.prime_of_mem_primeFactors hq_m
  have hr_σ : r ∣ σ 1 (q ^ (2 * e)) := prime_dvd_sigma_of_powMod_k3 hq_p hr hd_dvd hd_lt hpow hmod1
  have hσ_dvd : σ 1 (q ^ (2 * e)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_prod_k3 P, ← hm q hq_m]
    exact Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ (2 * P.m.factorization x))) hq_m
  exact prime_dvd_two_mul_n_mem_or_eq_p_k3 P hr hr_ne2 (dvd_trans hr_σ (dvd_trans hσ_dvd (sigma_m_sq_dvd_two_mul_k3 P)))

private lemma step_m_of_powMod_k3 {n e q d r : ℕ} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr3 : r % 4 = 3)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r ∈ P.m.primeFactors := by
  rcases step_n_of_powMod_k3 P hm hq_m hr (by omega) hd_dvd hd_lt hpow hmod1 with hEq | hmem
  · exfalso; have := P.hp4; omega
  · exact hmem

private lemma prime_pow_dvd_sigma_of_mod_one_k3 {q e ℓ a : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime)
    (hℓa_dvd : ℓ ^ a ∣ 2 * e + 1) (hq1 : q % ℓ = 1) : ℓ ^ a ∣ σ 1 (q ^ (2 * e)) := by
  induction a generalizing e with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    obtain ⟨t, ht⟩ := hℓa_dvd
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · rw [mul_zero] at ht; omega
      · exact hpos
    have hℓ_odd : Odd ℓ := by
      rcases hℓ.eq_two_or_odd with rfl | hodd
      · exfalso
        have h2 : 2 ∣ 2 * e + 1 := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) ⟨t, ht⟩
        omega
      · exact Nat.odd_iff.mpr hodd
    have hℓt_odd : Odd (ℓ ^ k * t) := by
      rcases Nat.even_or_odd (ℓ ^ k * t) with ⟨m, hm⟩ | hodd
      · exfalso
        have h2 : 2 ∣ 2 * e + 1 := by
          rw [ht, pow_succ', mul_assoc, hm]; exact ⟨ℓ * m, by ring⟩
        omega
      · exact hodd
    obtain ⟨e', he'⟩ := hℓt_odd
    have hdiv_step : σ 1 (q ^ (2 * e')) * (∑ j ∈ Finset.range ℓ, (q ^ (2 * e' + 1)) ^ j) = σ 1 (q ^ (2 * e)) := by
      have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
      apply Nat.eq_of_mul_eq_mul_left hq1_pos
      have h1 := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
      have h2 := one_add_pred_mul_sigma_one_prime_pow hq (2 * e')
      have hmul_sum : ((q : ℤ) ^ (2 * e' + 1) - 1) * (∑ j ∈ Finset.range ℓ, ((q : ℤ) ^ (2 * e' + 1)) ^ j) =
          ((q : ℤ) ^ (2 * e' + 1)) ^ ℓ - 1 := by
        simpa only [mul_comm] using geom_sum_mul ((q : ℤ) ^ (2 * e' + 1)) ℓ
      have h2e_eq : (2 * e' + 1) * ℓ = 2 * e + 1 := by
        rw [ht, pow_succ', mul_assoc, he']; ring
      have h1Z : ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ (2 * e)) : ℤ) = (q : ℤ) ^ (2 * e + 1) - 1 := by
        zify [hq.one_le] at h1 ⊢; linarith
      have h2Z : ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ (2 * e')) : ℤ) = (q : ℤ) ^ (2 * e' + 1) - 1 := by
        zify [hq.one_le] at h2 ⊢; linarith
      have hcast : ((q - 1 : ℕ) : ℤ) * ((σ 1 (q ^ (2 * e')) * ∑ j ∈ Finset.range ℓ, (q ^ (2 * e' + 1)) ^ j : ℕ) : ℤ) =
          ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ (2 * e)) : ℤ) := by
        push_cast
        rw [← mul_assoc, h2Z, h1Z, ← h2e_eq, pow_mul]
        exact hmul_sum
      exact_mod_cast hcast
    have hℓ_dvd_sum : ℓ ∣ ∑ j ∈ Finset.range ℓ, (q ^ (2 * e' + 1)) ^ j := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Finset.sum_nat_mod]
      have hterm : ∀ j ∈ Finset.range ℓ, (q ^ (2 * e' + 1)) ^ j % ℓ = 1 := fun j _ ↦ by
        rw [Nat.pow_mod, Nat.pow_mod q, hq1, one_pow, Nat.mod_eq_of_lt hℓ.one_lt, one_pow,
          Nat.mod_eq_of_lt hℓ.one_lt]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.mod_self]
    have hih : ℓ ^ k ∣ σ 1 (q ^ (2 * e')) := ih ⟨t, by omega⟩
    rw [← hdiv_step, pow_succ]
    exact mul_dvd_mul hih hℓ_dvd_sum

private lemma contra_of_S_ell_pow_k3 {n e ℓ a : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = e)
    (hℓ_pr : ℓ.Prime) (hℓ_ne2 : ℓ ≠ 2) (hℓ_m : ℓ ∈ P.m.primeFactors)
    (ha_pos : 1 ≤ a) (hℓa_dvd : ℓ ^ a ∣ 2 * e + 1)
    (L : Finset ℕ) (hL_sub : ∀ r ∈ L, r = P.p ∨ r ∈ P.m.primeFactors)
    (hL_mod : ∀ r ∈ L, r % ℓ = 1) (hL_card : 2 * e / a + 2 ≤ L.card) : False := by
  have hℓ_nep : ℓ ≠ P.p := fun hEq ↦ by
    have h1 : P.p ∣ P.m := hEq ▸ Nat.dvd_of_mem_primeFactors hℓ_m
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h1)
  set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)
  have hS_card_le : a * S.card ≤ 2 * e := by
    have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * e)) := by
      rw [sigma_m_sq_eq_prod_k3 P]
      exact Finset.prod_congr rfl fun q hq ↦ by rw [hm q hq]
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization ℓ =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * e))).factorization ℓ := by
      rw [hσm_prod, Nat.factorization_prod_apply fun q hq ↦
        (sigma_pp_pos_k3 (Nat.prime_of_mem_primeFactors hq) (2 * e)).ne']
    have hcard_le : a * S.card ≤ ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * e))).factorization ℓ := by
      have h1 : a * S.card ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * e))).factorization ℓ := by
        calc a * S.card = ∑ _q ∈ S, a := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * e))).factorization ℓ := by
                refine Finset.sum_le_sum fun q hq ↦ ?_
                rw [Finset.mem_filter] at hq
                have hq_pr := Nat.prime_of_mem_primeFactors hq.1
                exact (hℓ_pr.pow_dvd_iff_le_factorization (sigma_pp_pos_k3 hq_pr (2 * e)).ne').mp
                  (prime_pow_dvd_sigma_of_mod_one_k3 hq_pr hℓ_pr hℓa_dvd hq.2)
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization ℓ ≤ (2 * n).factorization ℓ :=
      (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_k3 P) (by have := hperf.2; omega)).mpr
        (sigma_m_sq_dvd_two_mul_k3 P) ℓ
    have h2n_ℓ : (2 * n).factorization ℓ = 2 * e := by
      rw [factorization_two_mul_n_eq_two_mul_m_k3 hperf P hℓ_pr hℓ_ne2 hℓ_nep, hm ℓ hℓ_m]
    omega
  have hsub : L.erase P.p ⊆ S := by
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hne, hrL⟩
    exact Finset.mem_filter.mpr ⟨(hL_sub r hrL).resolve_left hne, hL_mod r hrL⟩
  have h1 : L.card - 1 ≤ (L.erase P.p).card := Finset.pred_card_le_card_erase
  have h2 : (L.erase P.p).card ≤ S.card := Finset.card_le_card hsub
  have h3 : S.card ≤ 2 * e / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact hS_card_le)
  omega

private lemma contra_of_S_ell_pow_list_k3 {n e ℓ a : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = e)
    (hℓ_pr : ℓ.Prime) (hℓ_ne2 : ℓ ≠ 2) (hℓ_m : ℓ ∈ P.m.primeFactors)
    (ha_pos : 1 ≤ a) (hℓa_dvd : ℓ ^ a ∣ 2 * e + 1)
    (L : List ℕ) (hL_nd : L.Nodup) (hL_sub : ∀ r ∈ L, r = P.p ∨ r ∈ P.m.primeFactors)
    (hL_mod : ∀ r ∈ L, r % ℓ = 1) (hL_len : 2 * e / a + 2 ≤ L.length) : False := by
  refine contra_of_S_ell_pow_k3 hperf P hm hℓ_pr hℓ_ne2 hℓ_m ha_pos hℓa_dvd L.toFinset
    (fun r hr ↦ hL_sub r (List.mem_toFinset.mp hr))
    (fun r hr ↦ hL_mod r (List.mem_toFinset.mp hr)) ?_
  rw [List.toFinset_card_of_nodup hL_nd]; exact hL_len

/-! ### Bloc 1 — Trois nouvelles classes infinies (`mod 35 = 17`, `mod 25 = 12`, `mod 51 = 25`) -/

/-- **[Bloc 1 — Thm 1 (`mod 35 = 17`)]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17`,
alors `5, 7, 11, 43, 71 ∈ P.m.primeFactors` (renforçant `T23` qui ne donnait que `5 ∈ P.m.primeFactors`). -/
theorem five_seven_eleven_fortythree_seventyone_mem_m_of_all_mod_thirtyfive_eq_seventeen
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17) :
    5 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧
    43 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors := by
  have h5_m := (five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen n hodd hperf P hm).1
  have h5_mod : 5 ∣ 2 * P.m.factorization 5 + 1 := by have := hm 5 h5_m; omega
  have h11_m : 11 ∈ P.m.primeFactors := by
    have h1 : 11 ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) :=
      prime_dvd_sigma_of_powMod_k3 pr_5_k3 pr_11_k3 h5_mod (by decide) (by decide) (by decide)
    have h2 : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h5_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_11_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h71_m : 71 ∈ P.m.primeFactors := by
    have h1 : 71 ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) :=
      prime_dvd_sigma_of_powMod_k3 pr_5_k3 pr_71_k3 h5_mod (by decide) (by decide) (by decide)
    have h2 : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h5_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_71_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h11_mod7 : 7 ∣ 2 * P.m.factorization 11 + 1 := by have := hm 11 h11_m; omega
  have h43_m : 43 ∈ P.m.primeFactors := by
    have h1 : 43 ∣ σ 1 (11 ^ (2 * P.m.factorization 11)) :=
      prime_dvd_sigma_of_powMod_k3 pr_11_k3 pr_43_k3 h11_mod7 (by decide) (by decide) (by decide)
    have h2 : σ 1 (11 ^ (2 * P.m.factorization 11)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h11_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_43_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h43_mod7 : 7 ∣ 2 * P.m.factorization 43 + 1 := by have := hm 43 h43_m; omega
  have h7_m : 7 ∈ P.m.primeFactors := by
    have h1 : 7 ∣ σ 1 (43 ^ (2 * P.m.factorization 43)) := by
      have h1p : 7 ^ 1 ∣ σ 1 (43 ^ (2 * P.m.factorization 43)) :=
        prime_pow_dvd_sigma_of_mod_one_k3 pr_43_k3 pr_7_k3 (by rwa [pow_one]) (by decide)
      rwa [pow_one] at h1p
    have h2 : σ 1 (43 ^ (2 * P.m.factorization 43)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h43_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_7_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  exact ⟨h5_m, h7_m, h11_m, h43_m, h71_m⟩

/-- **[Bloc 1 — Thm 2 (`mod 25 = 12` & `2e+1 = 5^w`)]** :
1. Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 25 = 12`, alors `5 ∣ n` et
   `5 ∈ P.m.primeFactors → 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors` ;
2. Si `∀ q ∈ P.m.primeFactors, ∃ w, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 5 ^ w`, alors
   `5 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors ∧ P.p ≠ 5`. -/
theorem five_eleven_seventyone_mem_m_of_all_mod_twentyfive_eq_twelve
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 25 = 12) →
      5 ∣ n ∧ (5 ∈ P.m.primeFactors → 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors)) ∧
    ((∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 5 ^ w) →
      5 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors ∧ P.p ≠ 5) := by
  have hchain : ∀ (h5_m : 5 ∈ P.m.primeFactors), 5 ∣ 2 * P.m.factorization 5 + 1 →
      11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors := by
    intro h5_m h5_mod
    have h11_m : 11 ∈ P.m.primeFactors := by
      have h1 : 11 ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) :=
        prime_dvd_sigma_of_powMod_k3 pr_5_k3 pr_11_k3 h5_mod (by decide) (by decide) (by decide)
      have h2 : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h5_m
      exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_11_k3 (by decide)
        (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
    have h71_m : 71 ∈ P.m.primeFactors := by
      have h1 : 71 ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) :=
        prime_dvd_sigma_of_powMod_k3 pr_5_k3 pr_71_k3 h5_mod (by decide) (by decide) (by decide)
      have h2 : σ 1 (5 ^ (2 * P.m.factorization 5)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h5_m
      exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_71_k3 (by decide)
        (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
    exact ⟨h11_m, h71_m⟩
  refine ⟨fun hm ↦ ⟨five_dvd_of_all_m_factorization_mod_five_eq_two n hodd hperf P
      (fun q hq ↦ by have := hm q hq; omega),
      fun h5_m ↦ hchain h5_m (by have := hm 5 h5_m; omega)⟩, fun hpow ↦ ?_⟩
  obtain ⟨_, h5_m, hp5⟩ := mem_m_primeFactors_of_all_two_mul_e_add_one_eq_five_pow n hodd hperf P hpow
  obtain ⟨w, hw1, hw⟩ := hpow 5 h5_m
  have h5_mod : 5 ∣ 2 * P.m.factorization 5 + 1 := by rw [hw]; exact dvd_pow_self 5 (by omega)
  obtain ⟨h11_m, h71_m⟩ := hchain h5_m h5_mod
  exact ⟨h5_m, h11_m, h71_m, hp5⟩

/-- **[Bloc 1 — Thm 3 (`mod 51 = 25`)]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 51 = 25`,
alors `3, 1871, 34511 ∈ P.m.primeFactors ∧ 17 ∣ n`. -/
theorem three_1871_34511_mem_m_and_seventeen_dvd_of_all_mod_fiftyone_eq_twentyfive
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 51 = 25) :
    3 ∈ P.m.primeFactors ∧ 1871 ∈ P.m.primeFactors ∧ 34511 ∈ P.m.primeFactors ∧ 17 ∣ n := by
  have h3_dvd : 3 ∣ n := three_dvd_of_all_m_factorization_mod_three_eq_one n hodd hperf P
    (fun q hq ↦ by have := hm q hq; omega)
  have h3_m : 3 ∈ P.m.primeFactors :=
    mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_3_k3 (by decide) (dvd_mul_of_dvd_right h3_dvd 2)
  have h3_mod17 : 17 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
  have h1871_m : 1871 ∈ P.m.primeFactors := by
    have h1 : 1871 ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) :=
      prime_dvd_sigma_of_powMod_k3 pr_3_k3 pr_1871_k3 h3_mod17 (by decide) (by decide) (by decide)
    have h2 : σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h3_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_1871_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h34511_m : 34511 ∈ P.m.primeFactors := by
    have h1 : 34511 ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) :=
      prime_dvd_sigma_of_powMod_k3 pr_3_k3 pr_34511_k3 h3_mod17 (by decide) (by decide) (by decide)
    have h2 : σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h3_m
    exact mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_34511_k3 (by decide)
      (dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P)))
  have h1871_mod17 : 17 ∣ 2 * P.m.factorization 1871 + 1 := by have := hm 1871 h1871_m; omega
  have h17_n : 17 ∣ n := by
    have h1 : 17 ∣ σ 1 (1871 ^ (2 * P.m.factorization 1871)) := by
      have h1p : 17 ^ 1 ∣ σ 1 (1871 ^ (2 * P.m.factorization 1871)) :=
        prime_pow_dvd_sigma_of_mod_one_k3 pr_1871_k3 pr_17_k3 (by rwa [pow_one]) (by decide)
      rwa [pow_one] at h1p
    have h2 : σ 1 (1871 ^ (2 * P.m.factorization 1871)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k3 P]; exact Finset.dvd_prod_of_mem _ h1871_m
    have h17_2n := dvd_trans h1 (dvd_trans h2 (sigma_m_sq_dvd_two_mul_k3 P))
    exact (by decide : Nat.Coprime 17 2).dvd_of_dvd_mul_left h17_2n
  exact ⟨h3_m, h1871_m, h34511_m, h17_n⟩

/-! ### Bloc 2 — Cinq nouvelles contradictions uniformes zéro-branchement (`e_q ∈ {25, 31, 34, 49, 62}`) -/
''')

    for idx_c, (name, e, ell, a_val, seeds, seed_tag, pruned, S_list, target) in enumerate(built, start=4):
        lines.append(f"/-- **[Bloc 2 — Thm {idx_c} (`e_q = {e}`, `M ^ {2*e}`)]** : Contradiction uniforme complète zéro-branchement (`{len(pruned)}` arêtes, `max_p = {max(r for _,_,r in pruned)}`). -/")
        lines.append(f"theorem no_odd_perfect_all_m_factorization_eq_{name}")
        lines.append(f"    {{n : ℕ}} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)")
        lines.append(f"    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = {e}) : False := by")
        if seed_tag == "h3_m":
            lines.append(f"  have h3_dvd : 3 ∣ n := three_dvd_of_all_m_factorization_mod_three_eq_one n hodd hperf P (fun q hq ↦ by rw [hm q hq])")
            lines.append(f"  have hm_3 : 3 ∈ P.m.primeFactors := mem_m_of_dvd_two_mul_n_mod_four_three_k3 P pr_3_k3 (by decide) (dvd_mul_of_dvd_right h3_dvd 2)")
        elif seed_tag == "h37_m":
            lines.append(f"  have h37 := three_and_seven_mem_m_of_all_mod_twentyone_eq_ten n hodd hperf P (fun q hq ↦ by rw [hm q hq])")
            lines.append(f"  have hm_3 : 3 ∈ P.m.primeFactors := h37.1")
            lines.append(f"  have hm_7 : 7 ∈ P.m.primeFactors := h37.2")
        elif seed_tag == "h371123_m":
            lines.append(f"  have h4 := three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen n hodd hperf P (fun q hq ↦ by rw [hm q hq])")
            lines.append(f"  have hm_3 : 3 ∈ P.m.primeFactors := h4.1")
            lines.append(f"  have hm_7 : 7 ∈ P.m.primeFactors := h4.2.1")
            lines.append(f"  have hm_11 : 11 ∈ P.m.primeFactors := h4.2.2.1")
            lines.append(f"  have hm_23 : 23 ∈ P.m.primeFactors := h4.2.2.2")
        elif seed_tag == "h51171_m":
            lines.append(f"  have h3 := (five_eleven_seventyone_mem_m_of_all_mod_twentyfive_eq_twelve hodd hperf P).2 (fun q hq ↦ ⟨3, by decide, by rw [hm q hq]; decide⟩)")
            lines.append(f"  have hm_5 : 5 ∈ P.m.primeFactors := h3.1")
            lines.append(f"  have hm_11 : 11 ∈ P.m.primeFactors := h3.2.1")
            lines.append(f"  have hm_71 : 71 ∈ P.m.primeFactors := h3.2.2.1")
        m_have = set(seeds)
        n_have = set(seeds)
        for q, d, r in pruned:
            if r % 4 == 3:
                lines.append(f"  have hm_{r} : {r} ∈ P.m.primeFactors := step_m_of_powMod_k3 P hm hm_{q} pr_{r}_k3 (by decide) (by decide : {d} ∣ {2*e+1}) (by decide) (by decide) (by decide)")
                m_have.add(r)
            else:
                lines.append(f"  have hn_{r} : {r} = P.p ∨ {r} ∈ P.m.primeFactors := step_n_of_powMod_k3 P hm hm_{q} pr_{r}_k3 (by decide) (by decide : {d} ∣ {2*e+1}) (by decide) (by decide) (by decide)")
            n_have.add(r)
        s_lit = ", ".join(str(x) for x in S_list)
        lines.append(f"  refine contra_of_S_ell_pow_list_k3 hperf P hm pr_{ell}_k3 (by decide) hm_{ell} (by decide : 1 ≤ {a_val}) (by decide : {ell} ^ {a_val} ∣ {2*e+1}) [{s_lit}] (by decide) ?_ (by decide) (by decide)")
        lines.append(f"  intro r hr")
        lines.append(f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr")
        # Build clean nested rcases
        or_chain = " | ".join(["rfl"] * len(S_list))
        lines.append(f"  rcases hr with {or_chain}")
        for x in S_list:
            if x in m_have:
                lines.append(f"  · exact Or.inr hm_{x}")
            else:
                lines.append(f"  · exact hn_{x}")
        lines.append("")

    lines.append(r'''/-! ### Bloc 3 — Filtre anti-*spoof* `100 % ℕ` -/

/-- **[Bloc 3 — Thm 9 (Filtre anti-*spoof* `100 % ℕ` & témoins `T25b`)]** :
Certifie symboliquement (`IMP-04`) que `descartesSpoof` échoue sur la primalité de `22021` et la
perfection, et certifie les 3 chaînes infinies et les 5 entiers `2e + 1 ∈ {51, 63, 69, 99, 125}`. -/
theorem descartesSpoof_kanold_uniform_exponents_v3_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (Nat.Prime 11 ∧ Nat.Prime 43 ∧ Nat.Prime 71 ∧ Nat.Prime 1871 ∧ Nat.Prime 34511 ∧
      5 ^ 5 - 1 = 4 * (11 * 71) ∧ 11 ^ 7 - 1 = 10 * (43 * 45319) ∧
      3 ^ 17 - 1 = 2 * (1871 * 34511)) ∧
    (2 * 25 + 1 = 3 * 17 ∧ 2 * 31 + 1 = 3 ^ 2 * 7 ∧ 2 * 34 + 1 = 3 * 23 ∧
      2 * 49 + 1 = 3 ^ 2 * 11 ∧ 2 * 62 + 1 = 5 ^ 3) := by
  have hsp := descartesSpoof_kanold_uniform_exponents_v2_filter
  refine ⟨⟨by rw [hsp.1]; decide, by norm_num, hsp.2.1⟩,
    ⟨pr_11_k3, pr_43_k3, pr_71_k3, pr_1871_k3, pr_34511_k3, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

end T25bKanoldUniformV3Probe

section ProbeChecks
#print axioms T25bKanoldUniformV3Probe.five_seven_eleven_fortythree_seventyone_mem_m_of_all_mod_thirtyfive_eq_seventeen
#print axioms T25bKanoldUniformV3Probe.five_eleven_seventyone_mem_m_of_all_mod_twentyfive_eq_twelve
#print axioms T25bKanoldUniformV3Probe.three_1871_34511_mem_m_and_seventeen_dvd_of_all_mod_fiftyone_eq_twentyfive
#print axioms T25bKanoldUniformV3Probe.no_odd_perfect_all_m_factorization_eq_twentyfive
#print axioms T25bKanoldUniformV3Probe.no_odd_perfect_all_m_factorization_eq_thirtyone
#print axioms T25bKanoldUniformV3Probe.no_odd_perfect_all_m_factorization_eq_thirtyfour
#print axioms T25bKanoldUniformV3Probe.no_odd_perfect_all_m_factorization_eq_fortynine
#print axioms T25bKanoldUniformV3Probe.no_odd_perfect_all_m_factorization_eq_sixtytwo
#print axioms T25bKanoldUniformV3Probe.descartesSpoof_kanold_uniform_exponents_v3_filter
end ProbeChecks
''')
    return "\n".join(lines)

def main():
    t0 = time.perf_counter()
    lean_code = generate_lean()
    nlines = len(lean_code.splitlines())
    print(f"Generated T25b Lean probe ({nlines} lines); running lake env lean --stdin -DwarningAsError=true...")
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=lean_code,
        text=True,
        capture_output=True,
    )
    dt = time.perf_counter() - t0
    if proc.stdout:
        print("=== STDOUT ===")
        print(proc.stdout)
    if proc.stderr:
        print("=== STDERR ===")
        print(proc.stderr)
    print(f"Exit code: {proc.returncode} | Elapsed: {dt:.2f} s")
    sys.exit(proc.returncode)

if __name__ == "__main__":
    main()
