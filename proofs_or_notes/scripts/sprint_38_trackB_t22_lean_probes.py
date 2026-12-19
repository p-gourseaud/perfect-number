#!/usr/bin/env python3
"""
Sprint 38 Track B — Full End-to-End Read-Only Lean v4.37.0 Probe for T22 (Upgraded + T19-Integrated):
  LockBProductMiracleAndVoletA.lean
Runs `lake env lean --stdin -DwarningAsError=true` (strictly read-only, ZERO `lake build`,
ZERO modification to any `.lean` file in the repository).
Verifies:
  - 5 `@[expose] def` (all `rfl`-tested)
  - 10 public theorems (`Blocs 1 -> 4`, 0 sorry, 0 instance, 0 Poly = 0)
  - Direct integration with `Strategy.Proofs.LockBGeneralAlphaDeep` (T19, [PROUVÉ LEAN])
  - Sprint 38 upgrades:
      * Pure-N alpha=5, p%3=2 bounds: `P.p^5 < 32 * P.v^8 ∧ P.s^4 < 32 * P.p^15`
      * Sharp alpha=5 `W <= 24` at N=192 (`A(S_uv) <= 3, A(S_s) >= 2`, and `A(S_uv)=3 -> A(S_{s,>=3})=0 ∧ A(S_{s,2})=2`)
      * T19+T22 cardinality bounds on `S_1^s`: `ResLockBAlphaGe17 => 2 <= |S_1^s|` (`17 <= alpha`) & `3 <= |S_1^s|` (`29 <= alpha`),
        and `ResLockBNot3 => 1 <= |S_1^s|` (`9 <= alpha`) & `2 <= |S_1^s|` (`21 <= alpha`)
  - 10/10 `#print axioms` strictly in `{propext, Classical.choice, Quot.sound}`
"""

import subprocess
import sys
import time

LEAN_T22_FULL = r'''module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockBGeneralAlphaDeep
public import Strategy.Proofs.LockCEoThreeFourTight
public import Strategy.Proofs.AssemblyStatusV7

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace T22ProductMiracleProbe

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — 5 Définitions transparentes (`@[expose]`) & auxiliaires privés (`_pm`) -/

/-- Somme des valuations `P.p`-adiques de `σ(q ^ (2 * e_q))` sur un sous-ensemble `T ⊆ P.m.primeFactors`. -/
@[expose] def eulerPreimagesValSum {n : ℕ} (P : OddPerfectParams n) (T : Finset ℕ) : ℕ :=
  ∑ q ∈ T, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p

/-- Préimages pures dans `P.u` : `S_u := {q ∈ S_p | ¬ (q ∣ P.s * P.v)}`. -/
@[expose] def eulerPreimagesPureU {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  (eulerPreimages P).filter (fun q ↦ ¬ (q ∣ P.s * P.v))

/-- Préimages hors de `P.s` : `S_{uv} := {q ∈ S_p | ¬ (q ∣ P.s)}`. -/
@[expose] def eulerPreimagesNotS {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  (eulerPreimages P).filter (fun q ↦ ¬ (q ∣ P.s))

/-- Préimages sans carré dans `P.s` : `S_1^s := {q ∈ S_p | q ∣ P.s ∧ e_q = 1}`. -/
@[expose] def eulerPreimagesSqfreeS {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  (eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 1)

/-- Score pondéré maître `W = 6 * A(S_{uv}) + 4 * A(S_{s,≥3}) + 3 * A(S_{s,2})`. -/
@[expose] def eulerPreimagesWeightedScore {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  6 * eulerPreimagesValSum P (eulerPreimagesNotS P) +
  4 * eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
  3 * eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2))

private theorem m_pos_pm {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_pp_pos_pm {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem pow_lt_sigma_pp_pm {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_prod_prime_pows_pm (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime) :
    σ 1 (∏ q ∈ S, q ^ f q) = ∏ q ∈ S, σ 1 (q ^ f q) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ArithmeticFunction.isMultiplicative_sigma.map_one
  | @insert q s hqs ih =>
    have hq_pr : q.Prime := hS q (Finset.mem_insert_self q s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (q ^ f q) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact ((Nat.coprime_primes hq_pr (hs_pr r hr)).mpr fun h ↦ hqs (h ▸ hr)).pow _ _
    rw [Finset.prod_insert hqs, Finset.prod_insert hqs,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem prod_pow_dvd_of_prime_pow_dvd_pm {M : ℕ} (T : Finset ℕ) (f : ℕ → ℕ)
    (hT_pr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ^ f q ∣ M) :
    (∏ q ∈ T, q ^ f q) ∣ M := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | @insert q s hqs ih =>
    have hq_pr : q.Prime := hT_pr q (Finset.mem_insert_self q s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hT_pr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (q ^ f q) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact ((Nat.coprime_primes hq_pr (hs_pr r hr)).mpr fun h ↦ hqs (h ▸ hr)).pow _ _
    rw [Finset.prod_insert hqs]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q s))
      (ih hs_pr fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr))

private theorem prod_pow_eq_pow_sum_pm (T : Finset ℕ) (p : ℕ) (f : ℕ → ℕ) :
    (∏ q ∈ T, p ^ f q) = p ^ (∑ q ∈ T, f q) := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs, Finset.sum_insert hqs, pow_add, ih]

private theorem sqfree_factorization_le_one_pm {s : ℕ} (hs : Squarefree s) (q : ℕ) :
    s.factorization q ≤ 1 := by
  by_cases hq : q.Prime
  · by_contra hgt
    have h2 : 2 ≤ s.factorization q := by omega
    have hs0 : s ≠ 0 := hs.ne_zero
    have hdvd2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs0).mpr h2
    have hunit : IsUnit q := hs q (by simpa only [sq] using hdvd2)
    have hq1 : q = 1 := Nat.isUnit_iff.mp hunit
    exact hq.ne_one hq1
  · rw [Nat.factorization_eq_zero_of_not_prime s hq]; exact Nat.zero_le 1

private theorem eulerPreimages_subset_m_pf_pm {n : ℕ} (P : OddPerfectParams n) :
    eulerPreimages P ⊆ P.m.primeFactors :=
  Finset.filter_subset _ _

private theorem p_ge_five_pm {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have := P.hp_prime.two_le; have := P.hp4; omega

private theorem p_mod_three_ne_zero_pm {n : ℕ} (P : OddPerfectParams n) : P.p % 3 ≠ 0 := by
  intro h0
  have h3p : 3 ∣ P.p := Nat.dvd_of_mod_eq_zero h0
  have h3eq : 3 = P.p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p
  have := p_ge_five_pm P; omega

private theorem not_dvd_phi3_of_mod_three_eq_two_pm {p q : ℕ} (hp : p.Prime) (hp32 : p % 3 = 2) :
    ¬ (p ∣ q ^ 2 + q + 1) := by
  intro hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hp.two_le; omega)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  have hq3_ge : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq1
  have h3q : p ∣ q ^ 3 - 1 := by
    have hid : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by zify [hq3_ge, hq1]; ring
    rw [hid]; exact dvd_mul_of_dvd_right hdvd _
  have hp_ndvd_q : ¬ (p ∣ q) := by
    intro hq_div
    have h1 : p ∣ q * (q + 1) := dvd_mul_of_dvd_left hq_div _
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp (by simpa only [sq, mul_add, mul_one] using hdvd)
    exact absurd (Nat.le_of_dvd (by decide) h2) (by have := hp.two_le; omega)
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_q).symm
  have hflt : q ^ (p - 1) ≡ 1 [MOD p] := by
    simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hcop
  have hq3 : q ^ 3 ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hq3_ge).mpr h3q).symm
  have hp_split : p - 1 = 3 * ((p - 1) / 3) + 1 := by have := hp.two_le; omega
  have hq_mod1 : q ≡ 1 [MOD p] := by
    have hpow : q ^ (p - 1) ≡ q [MOD p] := by
      rw [hp_split, pow_add, pow_mul, pow_one]
      have h1 : (q ^ 3) ^ ((p - 1) / 3) ≡ 1 [MOD p] := by
        simpa only [one_pow] using hq3.pow ((p - 1) / 3)
      simpa only [one_mul] using h1.mul_right q
    exact hpow.symm.trans hflt
  have hphi : q ^ 2 + q + 1 ≡ 3 [MOD p] := by
    have hsq : q ^ 2 ≡ 1 [MOD p] := by simpa only [one_pow] using hq_mod1.pow 2
    exact (hsq.add hq_mod1).add_right 1
  have h3_mod : 3 % p = 0 := by
    have h0 : (q ^ 2 + q + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.ModEq] at hphi; omega
  have hp_dvd3 : p ∣ 3 := Nat.dvd_of_mod_eq_zero h3_mod
  have hp_eq3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp_dvd3
  omega

private theorem one_lt_K_ge5_pm (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 5 ≤ N) :
    1 < K (1 / (N : ℝ)) := by
  have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨_, hK⟩ := hABC (1 / (N : ℝ)) hε
  have h210 := hK 1 (2 * 3 ^ 7) (5 ^ 4 * 7) (by decide) (by decide) (by decide) (by decide)
  have hrad : radical (1 * (2 * 3 ^ 7) * (5 ^ 4 * 7)) = 210 := by
    have heq : 1 * (2 * 3 ^ 7) * (5 ^ 4 * 7) = 2 * 3 ^ 7 * 5 ^ 4 * 7 := by decide
    rw [heq]
    have hpf : (2 * 3 ^ 7 * 5 ^ 4 * 7).primeFactors = {2, 3, 5, 7} := by
      ext r; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hdvd, _⟩
        rcases hr.dvd_mul.mp hdvd with h1 | h7
        · rcases hr.dvd_mul.mp h1 with h2 | h5
          · rcases hr.dvd_mul.mp h2 with h2' | h3
            · left; exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2'
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h3)
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h5)
        · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h7
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨Nat.prime_two, by decide, by decide⟩
        · exact ⟨Nat.prime_three, by decide, by decide⟩
        · exact ⟨by norm_num, by decide, by decide⟩
        · exact ⟨by norm_num, by decide, by decide⟩
    unfold radical; rw [hpf]; decide
  rw [hrad] at h210
  have hpow_le : (210 : ℝ) ^ (1 + 1 / (N : ℝ)) ≤ (210 : ℝ) ^ ((6 : ℝ) / 5) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : 1 / (N : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hN5
    linarith
  have h4375 : (210 : ℝ) ^ ((6 : ℝ) / 5) ≤ (4375 : ℝ) := by
    have hnat : (210 : ℝ) ^ 6 ≤ (4375 : ℝ) ^ 5 := by norm_num
    have h5 : ((210 : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) ≤ (4375 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((210 : ℝ) ^ ((6 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge h5 (pow_lt_pow_left₀ hlt (by positivity) (by decide))
  have hc_eq : ((5 ^ 4 * 7 : ℕ) : ℝ) = 4375 := by norm_num
  rw [hc_eq] at h210
  by_contra hle; push Not at hle
  have hmul : K (1 / (N : ℝ)) * (210 : ℝ) ^ (1 + 1 / (N : ℝ)) ≤ 4375 := by
    calc K (1 / (N : ℝ)) * (210 : ℝ) ^ (1 + 1 / (N : ℝ))
        ≤ 1 * (210 : ℝ) ^ (1 + 1 / (N : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (210 : ℝ) ^ (1 + 1 / (N : ℝ)) := one_mul _
      _ ≤ (210 : ℝ) ^ ((6 : ℝ) / 5) := hpow_le
      _ ≤ 4375 := h4375
  linarith

private theorem exists_effective_abc_of_abc_pm (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem rpow_lt_of_pow_lt_pm {a b : ℝ} {m : ℕ} (hb : 0 ≤ b) (_hm : 0 < m)
    (h : a ^ m < b ^ m) : a < b := by
  by_contra hge; push Not at hge
  exact not_lt_of_ge (pow_le_pow_left₀ hb hge m) h

/-! ### Bloc 1 — Miracle Produit en `100 % ℕ` & bornes structurelles Verrou B (`0` *abc*, `0` `ℝ`) -/

/-- **Thm 1 (Miracle Produit universel, `100 % ℕ`)** :
Pour tout sous-ensemble `T ⊆ P.m.primeFactors` (même vide !), la constante est **`2`**
(et non `2 ^ T.card` !) :
`∏ q ∈ T, σ(q^(2e_q)) < 2 * (∏ q ∈ T, q^e_q)^2` et `P.p ^ A(T) < 2 * (∏ q ∈ T, q^e_q)^2`. -/
theorem eulerPreimages_product_miracle_pure_nat
    {n : ℕ} (P : OddPerfectParams n) (T : Finset ℕ) (hT : T ⊆ P.m.primeFactors) :
    (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) <
      2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2 ∧
    P.p ^ eulerPreimagesValSum P T <
      2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2 := by
  have hm_pos : 0 < P.m := m_pos_pm P
  have hm_eq : ∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q = P.m := by
    rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hm_pos.ne'
  have hm2 : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := by
    conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ ↦ ?_; rw [← pow_mul, mul_comm]
  have hσm2 : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [hm2]; exact sigma_prod_prime_pows_pm _ _ (fun q hq ↦ Nat.prime_of_mem_primeFactors hq)
  have hσm2_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hpα_lt : P.p ^ P.α < σ 1 (P.p ^ P.α) := pow_lt_sigma_pp_pm P.hp_prime hα1
    have hσm2_pos : 0 < σ 1 (P.m ^ 2) := by
      rw [hσm2]; exact Finset.prod_pos fun q hq ↦ sigma_pp_pos_pm (Nat.prime_of_mem_primeFactors hq) _
    have hmul : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
      calc P.p ^ P.α * σ 1 (P.m ^ 2)
          < σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := Nat.mul_lt_mul_of_pos_right hpα_lt hσm2_pos
        _ = (2 * P.s * P.v ^ 2) * (P.p ^ P.α * P.s * P.u ^ 2) := by rw [P.hsigma_p, P.hsigma_m]
        _ = P.p ^ P.α * (2 * (P.s * P.u * P.v) ^ 2) := by ring
        _ = P.p ^ P.α * (2 * P.m ^ 2) := rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  set R : Finset ℕ := P.m.primeFactors \ T
  have hdisj : Disjoint T R := Finset.disjoint_sdiff
  have hunion : T ∪ R = P.m.primeFactors := Finset.union_sdiff_of_subset hT
  have hR_le : (∏ q ∈ R, q ^ (2 * P.m.factorization q)) ≤
      ∏ q ∈ R, σ 1 (q ^ (2 * P.m.factorization q)) := by
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    exact (pow_lt_sigma_pp_pm hq_pr (by omega)).le
  have hT_sq : (∏ q ∈ T, q ^ P.m.factorization q) ^ 2 = ∏ q ∈ T, q ^ (2 * P.m.factorization q) := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun q _ ↦ ?_; rw [← pow_mul, mul_comm]
  have hprod_lt : (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) <
      2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2 := by
    have hmul : (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) *
          (∏ q ∈ R, q ^ (2 * P.m.factorization q)) <
        (2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2) *
          (∏ q ∈ R, q ^ (2 * P.m.factorization q)) := by
      calc (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) *
              (∏ q ∈ R, q ^ (2 * P.m.factorization q))
          ≤ (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) *
              (∏ q ∈ R, σ 1 (q ^ (2 * P.m.factorization q))) := Nat.mul_le_mul_left _ hR_le
        _ = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
              rw [← Finset.prod_union hdisj, hunion]
        _ = σ 1 (P.m ^ 2) := hσm2.symm
        _ < 2 * P.m ^ 2 := hσm2_lt
        _ = 2 * ((∏ q ∈ T, q ^ (2 * P.m.factorization q)) *
              (∏ q ∈ R, q ^ (2 * P.m.factorization q))) := by
              rw [hm2, ← hunion, Finset.prod_union hdisj]
        _ = (2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2) *
              (∏ q ∈ R, q ^ (2 * P.m.factorization q)) := by rw [hT_sq]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hval_dvd : P.p ^ eulerPreimagesValSum P T ∣ ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) := by
    unfold eulerPreimagesValSum
    rw [← prod_pow_eq_pow_sum_pm]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q _ ↦ Nat.ordProj_dvd _ P.p
  have hσT_pos : 0 < ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) :=
    Finset.prod_pos fun q hq ↦ sigma_pp_pos_pm (Nat.prime_of_mem_primeFactors (hT hq)) _
  exact ⟨hprod_lt, lt_of_le_of_lt (Nat.le_of_dvd hσT_pos hval_dvd) hprod_lt⟩

/-- **Thm 2 (Bornes structurelles pures `ℕ` en Verrou B `P.m < P.p ^ P.α`)** :
Regroupe `P.u < 2 * P.v`, `15 < 2 * P.v ^ 2` (`3 ≤ P.v`), les bornes sur `S_u`, `S_{uv}`, `S_{≥E}`
(`E ≥ 2`), l'inégalité pondérée maître `2 ^ 23 * P.p ^ W < (4 * P.v) ^ 24`, la partition exacte
à 4 composantes de `eulerPreimages P`, et les bornes pures `ℕ` sur `P.p % 3 = 2` (`P.p^P.α < 32 * P.v^8`
et `P.s^4 < 32 * P.p^(3 * P.α)`). -/
theorem lock_b_product_miracle_v_bounds_pure_nat
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) :
    P.u < 2 * P.v ∧
    15 < 2 * P.v ^ 2 ∧
    3 ≤ P.v ∧
    P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 ∧
    P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < 8 * P.v ^ 4 ∧
    (∀ E : ℕ, 2 ≤ E →
      P.p ^ ((E - 1) * eulerPreimagesValSum P
        ((eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q))) <
        2 ^ (3 * E - 1) * P.v ^ (4 * E)) ∧
    2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P < (4 * P.v) ^ 24 ∧
    (eulerPreimagesValSum P (eulerPreimagesSqfreeS P) +
      eulerPreimagesValSum P (eulerPreimagesNotS P) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = P.α ∧
      3 * (P.α - eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) ≤ eulerPreimagesWeightedScore P) ∧
    (P.p % 3 = 2 → P.p ^ P.α < 32 * P.v ^ 8 ∧ P.s ^ 4 < 32 * P.p ^ (3 * P.α)) := by
  have hm_pos : 0 < P.m := m_pos_pm P
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hu_lt_2v : P.u < 2 * P.v := by
    have hpα_lt : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
      rw [← P.hsigma_p]; exact pow_lt_sigma_pp_pm P.hp_prime hα1
    have hmul : (P.s * P.v) * P.u < (P.s * P.v) * (2 * P.v) := by
      have hm_eq : (P.s * P.v) * P.u = P.m := by dsimp only [OddPerfectParams.m]; ring
      rw [hm_eq]; calc P.m < P.p ^ P.α := hm_lt
        _ < 2 * P.s * P.v ^ 2 := hpα_lt
        _ = (P.s * P.v) * (2 * P.v) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have huv_lt : P.u * P.v < 2 * P.v ^ 2 := by
    calc P.u * P.v < (2 * P.v) * P.v := Nat.mul_lt_mul_of_pos_right hu_lt_2v P.hv_pos
      _ = 2 * P.v ^ 2 := by ring
  have h15_rad : 15 * radical P.m ≤ P.m := (fifteen_mul_radical_m_le n hodd hperf P).1
  have hrad_dvd : P.m ∣ radical P.m * (P.u * P.v) := by
    have hms : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
    have hs_dvd_rad : P.s ∣ radical P.m := by
      have hs_eq : ∏ q ∈ P.s.primeFactors, q ^ P.s.factorization q = P.s := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self P.hs_pos.ne'
      have hs_rad : radical P.s = P.s := by
        unfold radical
        conv_rhs => rw [← hs_eq]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hge1 : 1 ≤ P.s.factorization q :=
          (hq_pr.dvd_iff_one_le_factorization P.hs_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq)
        have hle1 : P.s.factorization q ≤ 1 := sqfree_factorization_le_one_pm P.hs_squarefree q
        rw [show P.s.factorization q = 1 by omega, pow_one]
      rw [← hs_rad]
      unfold radical
      exact Finset.prod_dvd_prod_of_subset _ _ _
        (Nat.primeFactors_mono (by rw [hms]; exact dvd_mul_right _ _) hm_pos.ne')
    calc P.m = P.s * (P.u * P.v) := hms
      _ ∣ radical P.m * (P.u * P.v) := Nat.mul_dvd_mul_right hs_dvd_rad (P.u * P.v)
  have h15_lt_2v2 : 15 < 2 * P.v ^ 2 := by
    have hrad_pos : 0 < radical P.m := by
      unfold radical; exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
    have hm_le : P.m ≤ radical P.m * (P.u * P.v) :=
      Nat.le_of_dvd (Nat.mul_pos hrad_pos (Nat.mul_pos P.hu_pos P.hv_pos)) hrad_dvd
    have hmul_le : radical P.m * 15 ≤ radical P.m * (P.u * P.v) := by
      calc radical P.m * 15 = 15 * radical P.m := mul_comm _ _
        _ ≤ P.m := h15_rad
        _ ≤ radical P.m * (P.u * P.v) := hm_le
    have h15_le_uv : 15 ≤ P.u * P.v := Nat.le_of_mul_le_mul_left hmul_le hrad_pos
    exact lt_of_le_of_lt h15_le_uv huv_lt
  have hv_ge3 : 3 ≤ P.v := by nlinarith
  have hfac_m : ∀ q, P.m.factorization q = P.s.factorization q + (P.u * P.v).factorization q := by
    intro q
    have hms : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
    rw [hms, Nat.factorization_mul P.hs_pos.ne' (Nat.mul_pos P.hu_pos P.hv_pos).ne']
    simp only [FunLike.coe_add, Pi.add_apply]
  have hfac_m_sub1 : ∀ q, P.m.factorization q - 1 ≤ (P.u * P.v).factorization q := by
    intro q; have h := hfac_m q; have h1 := sqfree_factorization_le_one_pm P.hs_squarefree q; omega
  -- S_u bound:
  have hSu_sub : eulerPreimagesPureU P ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (eulerPreimages_subset_m_pf_pm P)
  have hSu_bound : P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 := by
    have hmir := (eulerPreimages_product_miracle_pure_nat P (eulerPreimagesPureU P) hSu_sub).2
    have hprod_dvd_u : (∏ q ∈ eulerPreimagesPureU P, q ^ P.m.factorization q) ∣ P.u := by
      refine prod_pow_dvd_of_prime_pow_dvd_pm _ _
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (hSu_sub hq)) fun q hq ↦ ?_
      have hndvd : ¬ (q ∣ P.s * P.v) := (Finset.mem_filter.mp hq).2
      have hmsv : P.m = (P.s * P.v) * P.u := by dsimp only [OddPerfectParams.m]; ring
      have hfac_u : P.m.factorization q = P.u.factorization q := by
        rw [hmsv, Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hv_pos).ne' P.hu_pos.ne']
        simp only [FunLike.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
      rw [hfac_u]; exact Nat.ordProj_dvd P.u q
    have hprod_le_u : (∏ q ∈ eulerPreimagesPureU P, q ^ P.m.factorization q) ≤ P.u :=
      Nat.le_of_dvd P.hu_pos hprod_dvd_u
    have hsq_lt : (∏ q ∈ eulerPreimagesPureU P, q ^ P.m.factorization q) ^ 2 < (2 * P.v) ^ 2 :=
      Nat.pow_lt_pow_left (lt_of_le_of_lt hprod_le_u hu_lt_2v) (by decide)
    calc P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P)
        < 2 * (∏ q ∈ eulerPreimagesPureU P, q ^ P.m.factorization q) ^ 2 := hmir
      _ < 2 * (2 * P.v) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq_lt (by decide)
      _ = 8 * P.v ^ 2 := by ring
  -- S_{uv} bound:
  have hSuv_sub : eulerPreimagesNotS P ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (eulerPreimages_subset_m_pf_pm P)
  have hSuv_dvd_uv : (∏ q ∈ eulerPreimagesNotS P, q ^ P.m.factorization q) ∣ P.u * P.v := by
    refine prod_pow_dvd_of_prime_pow_dvd_pm _ _
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (hSuv_sub hq)) fun q hq ↦ ?_
    have hndvd : ¬ (q ∣ P.s) := (Finset.mem_filter.mp hq).2
    have hfac_uv : P.m.factorization q = (P.u * P.v).factorization q := by
      rw [hfac_m q, Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
    rw [hfac_uv]; exact Nat.ordProj_dvd (P.u * P.v) q
  have hSuv_bound : P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < 8 * P.v ^ 4 := by
    have hmir := (eulerPreimages_product_miracle_pure_nat P (eulerPreimagesNotS P) hSuv_sub).2
    have hle : (∏ q ∈ eulerPreimagesNotS P, q ^ P.m.factorization q) ≤ P.u * P.v :=
      Nat.le_of_dvd (Nat.mul_pos P.hu_pos P.hv_pos) hSuv_dvd_uv
    have hsq_lt : (∏ q ∈ eulerPreimagesNotS P, q ^ P.m.factorization q) ^ 2 < (2 * P.v ^ 2) ^ 2 :=
      Nat.pow_lt_pow_left (lt_of_le_of_lt hle huv_lt) (by decide)
    calc P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P)
        < 2 * (∏ q ∈ eulerPreimagesNotS P, q ^ P.m.factorization q) ^ 2 := hmir
      _ < 2 * (2 * P.v ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq_lt (by decide)
      _ = 8 * P.v ^ 4 := by ring
  -- S_{>=E} bound for all E >= 2:
  have hSgeE_bound : ∀ E : ℕ, 2 ≤ E →
      P.p ^ ((E - 1) * eulerPreimagesValSum P
        ((eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q))) <
        2 ^ (3 * E - 1) * P.v ^ (4 * E) := by
    intro E hE2
    set SE : Finset ℕ := (eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q)
    have hSE_sub : SE ⊆ P.m.primeFactors :=
      Finset.Subset.trans (Finset.filter_subset _ _) (eulerPreimages_subset_m_pf_pm P)
    have hmir := (eulerPreimages_product_miracle_pure_nat P SE hSE_sub).2
    have hpow_lt : (P.p ^ eulerPreimagesValSum P SE) ^ (E - 1) <
        (2 * (∏ q ∈ SE, q ^ P.m.factorization q) ^ 2) ^ (E - 1) :=
      Nat.pow_lt_pow_left hmir (by omega)
    have hprod_le : ((∏ q ∈ SE, q ^ P.m.factorization q) ^ 2) ^ (E - 1) ≤
        (∏ q ∈ SE, q ^ (P.m.factorization q - 1)) ^ (2 * E) := by
      rw [← pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSE_sub hq)
      have heE : E ≤ P.m.factorization q := (Finset.mem_filter.mp hq).2
      rw [← pow_mul, ← pow_mul]
      refine Nat.pow_le_pow_right hq_pr.pos ?_
      zify [(show 1 ≤ E by omega), (show 1 ≤ P.m.factorization q by omega)]
      nlinarith
    have hSE_dvd_uv : (∏ q ∈ SE, q ^ (P.m.factorization q - 1)) ∣ P.u * P.v := by
      refine prod_pow_dvd_of_prime_pow_dvd_pm _ _
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (hSE_sub hq)) fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSE_sub hq)
      exact (hq_pr.pow_dvd_iff_le_factorization (Nat.mul_pos P.hu_pos P.hv_pos).ne').mpr (hfac_m_sub1 q)
    have hSE_le_uv : (∏ q ∈ SE, q ^ (P.m.factorization q - 1)) ≤ P.u * P.v :=
      Nat.le_of_dvd (Nat.mul_pos P.hu_pos P.hv_pos) hSE_dvd_uv
    have huv_pow : (∏ q ∈ SE, q ^ (P.m.factorization q - 1)) ^ (2 * E) < (2 * P.v ^ 2) ^ (2 * E) :=
      Nat.pow_lt_pow_left (lt_of_le_of_lt hSE_le_uv huv_lt) (by omega)
    rw [← pow_mul, mul_comm (eulerPreimagesValSum P SE) (E - 1)] at hpow_lt
    calc P.p ^ ((E - 1) * eulerPreimagesValSum P SE)
        < (2 * (∏ q ∈ SE, q ^ P.m.factorization q) ^ 2) ^ (E - 1) := hpow_lt
      _ = 2 ^ (E - 1) * ((∏ q ∈ SE, q ^ P.m.factorization q) ^ 2) ^ (E - 1) := mul_pow _ _ _
      _ ≤ 2 ^ (E - 1) * (∏ q ∈ SE, q ^ (P.m.factorization q - 1)) ^ (2 * E) :=
            Nat.mul_le_mul_left _ hprod_le
      _ < 2 ^ (E - 1) * (2 * P.v ^ 2) ^ (2 * E) :=
            Nat.mul_lt_mul_of_pos_left huv_pow (by positivity)
      _ = (2 ^ (E - 1) * 2 ^ (2 * E)) * (P.v ^ 2) ^ (2 * E) := by rw [mul_pow]; ring
      _ = 2 ^ (3 * E - 1) * P.v ^ (4 * E) := by
            rw [← pow_add, show E - 1 + 2 * E = 3 * E - 1 by omega, ← pow_mul, show 2 * (2 * E) = 4 * E by ring]
  -- Weighted Master Bound:
  set S_uv : Finset ℕ := eulerPreimagesNotS P
  set S_s3 : Finset ℕ := (eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)
  set S_s2 : Finset ℕ := (eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)
  set S_1s : Finset ℕ := eulerPreimagesSqfreeS P
  have hSs3_sub : S_s3 ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (eulerPreimages_subset_m_pf_pm P)
  have hSs2_sub : S_s2 ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (eulerPreimages_subset_m_pf_pm P)
  set M1 : ℕ := ∏ q ∈ S_uv, q ^ P.m.factorization q
  set M2 : ℕ := ∏ q ∈ S_s3, q ^ (P.m.factorization q - 1)
  set M3 : ℕ := ∏ q ∈ S_s2, q ^ (P.m.factorization q - 1)
  have hM123_dvd : M1 * M2 * M3 ∣ P.u * P.v := by
    have hM2_dvd : M2 ∣ P.u * P.v :=
      prod_pow_dvd_of_prime_pow_dvd_pm _ _ (fun q hq ↦ Nat.prime_of_mem_primeFactors (hSs3_sub hq))
        fun q hq ↦ ((Nat.prime_of_mem_primeFactors (hSs3_sub hq)).pow_dvd_iff_le_factorization
          (Nat.mul_pos P.hu_pos P.hv_pos).ne').mpr (hfac_m_sub1 q)
    have hM3_dvd : M3 ∣ P.u * P.v :=
      prod_pow_dvd_of_prime_pow_dvd_pm _ _ (fun q hq ↦ Nat.prime_of_mem_primeFactors (hSs2_sub hq))
        fun q hq ↦ ((Nat.prime_of_mem_primeFactors (hSs2_sub hq)).pow_dvd_iff_le_factorization
          (Nat.mul_pos P.hu_pos P.hv_pos).ne').mpr (hfac_m_sub1 q)
    have hcop12 : Nat.Coprime M1 M2 := by
      refine Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : q ≠ r := fun h ↦ (Finset.mem_filter.mp hq).2 (h ▸ (Finset.mem_filter.mp hr).2.1)
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hSuv_sub hq))
        (Nat.prime_of_mem_primeFactors (hSs3_sub hr))).mpr hne).pow _ _
    have hcop13 : Nat.Coprime M1 M3 := by
      refine Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : q ≠ r := fun h ↦ (Finset.mem_filter.mp hq).2 (h ▸ (Finset.mem_filter.mp hr).2.1)
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hSuv_sub hq))
        (Nat.prime_of_mem_primeFactors (hSs2_sub hr))).mpr hne).pow _ _
    have hcop23 : Nat.Coprime M2 M3 := by
      refine Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : q ≠ r := by
        intro h; subst h
        have h3 := (Finset.mem_filter.mp hq).2.2; have h2 := (Finset.mem_filter.mp hr).2.2; omega
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hSs3_sub hq))
        (Nat.prime_of_mem_primeFactors (hSs2_sub hr))).mpr hne).pow _ _
    exact (hcop13.mul_left hcop23).mul_dvd_of_dvd_of_dvd
      (hcop12.mul_dvd_of_dvd_of_dvd hSuv_dvd_uv hM2_dvd) hM3_dvd
  have hM123_lt : M1 * M2 * M3 < 2 * P.v ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos P.hu_pos P.hv_pos) hM123_dvd) huv_lt
  have hW_bound : 2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P < (4 * P.v) ^ 24 := by
    have h1 := Nat.pow_lt_pow_left (eulerPreimages_product_miracle_pure_nat P S_uv hSuv_sub).2 (by decide : 6 ≠ 0)
    have h2 := Nat.pow_lt_pow_left (eulerPreimages_product_miracle_pure_nat P S_s3 hSs3_sub).2 (by decide : 4 ≠ 0)
    have h3 := Nat.pow_lt_pow_left (eulerPreimages_product_miracle_pure_nat P S_s2 hSs2_sub).2 (by decide : 3 ≠ 0)
    have hM2_le : ((∏ q ∈ S_s3, q ^ P.m.factorization q) ^ 2) ^ 4 ≤ M2 ^ 12 := by
      rw [← pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSs3_sub hq)
      have he3 : 3 ≤ P.m.factorization q := (Finset.mem_filter.mp hq).2.2
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hq_pr.pos (by omega)
    have hM3_le : ((∏ q ∈ S_s2, q ^ P.m.factorization q) ^ 2) ^ 3 ≤ M3 ^ 12 := by
      rw [← pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSs2_sub hq)
      have he2 : P.m.factorization q = 2 := (Finset.mem_filter.mp hq).2.2
      rw [← pow_mul, ← pow_mul, he2]
    have hp1 : P.p ^ (6 * eulerPreimagesValSum P S_uv) < 2 ^ 6 * M1 ^ 12 := by
      rw [mul_comm 6, pow_mul]; calc (P.p ^ eulerPreimagesValSum P S_uv) ^ 6
          < (2 * M1 ^ 2) ^ 6 := h1
        _ = 2 ^ 6 * M1 ^ 12 := by ring
    have hp2 : P.p ^ (4 * eulerPreimagesValSum P S_s3) < 2 ^ 4 * M2 ^ 12 := by
      rw [mul_comm 4, pow_mul]; calc (P.p ^ eulerPreimagesValSum P S_s3) ^ 4
          < (2 * (∏ q ∈ S_s3, q ^ P.m.factorization q) ^ 2) ^ 4 := h2
        _ = 2 ^ 4 * ((∏ q ∈ S_s3, q ^ P.m.factorization q) ^ 2) ^ 4 := mul_pow _ _ _
        _ ≤ 2 ^ 4 * M2 ^ 12 := Nat.mul_le_mul_left _ hM2_le
    have hp3 : P.p ^ (3 * eulerPreimagesValSum P S_s2) < 2 ^ 3 * M3 ^ 12 := by
      rw [mul_comm 3, pow_mul]; calc (P.p ^ eulerPreimagesValSum P S_s2) ^ 3
          < (2 * (∏ q ∈ S_s2, q ^ P.m.factorization q) ^ 2) ^ 3 := h3
        _ = 2 ^ 3 * ((∏ q ∈ S_s2, q ^ P.m.factorization q) ^ 2) ^ 3 := mul_pow _ _ _
        _ ≤ 2 ^ 3 * M3 ^ 12 := Nat.mul_le_mul_left _ hM3_le
    have hprod_W : P.p ^ eulerPreimagesWeightedScore P < 2 ^ 13 * (M1 * M2 * M3) ^ 12 := by
      unfold eulerPreimagesWeightedScore
      rw [pow_add, pow_add]
      have h12 : P.p ^ (6 * eulerPreimagesValSum P S_uv) * P.p ^ (4 * eulerPreimagesValSum P S_s3) <
          (2 ^ 6 * M1 ^ 12) * (2 ^ 4 * M2 ^ 12) :=
        Nat.mul_lt_mul'' hp1 hp2
      have h123 : P.p ^ (6 * eulerPreimagesValSum P S_uv) * P.p ^ (4 * eulerPreimagesValSum P S_s3) *
          P.p ^ (3 * eulerPreimagesValSum P S_s2) <
          ((2 ^ 6 * M1 ^ 12) * (2 ^ 4 * M2 ^ 12)) * (2 ^ 3 * M3 ^ 12) :=
        Nat.mul_lt_mul'' h12 hp3
      exact lt_of_lt_of_eq h123 (by ring)
    have hM12 : (M1 * M2 * M3) ^ 12 < (2 * P.v ^ 2) ^ 12 := Nat.pow_lt_pow_left hM123_lt (by decide)
    calc 2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P
        < 2 ^ 23 * (2 ^ 13 * (M1 * M2 * M3) ^ 12) := Nat.mul_lt_mul_of_pos_left hprod_W (by positivity)
      _ < 2 ^ 23 * (2 ^ 13 * (2 * P.v ^ 2) ^ 12) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hM12 (by positivity)) (by positivity)
      _ = (4 * P.v) ^ 24 := by ring
  -- 4-way partition sum identity:
  have hpart : eulerPreimagesValSum P S_1s + eulerPreimagesValSum P S_uv +
      eulerPreimagesValSum P S_s3 + eulerPreimagesValSum P S_s2 = P.α := by
    have htot := (eulerPreimages_sum_factorization_and_card_bounds P).1
    have hsplit_s : eulerPreimagesValSum P (eulerPreimages P) =
        eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) +
        eulerPreimagesValSum P S_uv := by
      unfold eulerPreimagesValSum S_uv eulerPreimagesNotS
      exact (Finset.sum_filter_add_sum_filter_not (eulerPreimages P) (fun q ↦ q ∣ P.s) _).symm
    set S_s : Finset ℕ := (eulerPreimages P).filter (fun q ↦ q ∣ P.s)
    have hsplit_e1 : eulerPreimagesValSum P S_s =
        eulerPreimagesValSum P S_1s +
        eulerPreimagesValSum P (S_s.filter (fun q ↦ ¬ (P.m.factorization q = 1))) := by
      have hS1s_eq : S_1s = S_s.filter (fun q ↦ P.m.factorization q = 1) := by
        ext q; simp only [S_1s, eulerPreimagesSqfreeS, S_s, Finset.mem_filter, and_assoc]
      rw [hS1s_eq]; unfold eulerPreimagesValSum
      exact (Finset.sum_filter_add_sum_filter_not S_s (fun q ↦ P.m.factorization q = 1) _).symm
    set S_sge2 : Finset ℕ := S_s.filter (fun q ↦ ¬ (P.m.factorization q = 1))
    have hsplit_e2 : eulerPreimagesValSum P S_sge2 =
        eulerPreimagesValSum P S_s2 + eulerPreimagesValSum P S_s3 := by
      have hSs2_eq : S_s2 = S_sge2.filter (fun q ↦ P.m.factorization q = 2) := by
        ext q; simp only [S_s2, S_sge2, S_s, Finset.mem_filter, and_assoc]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega, h3⟩, fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
      have hSs3_eq : S_s3 = S_sge2.filter (fun q ↦ ¬ (P.m.factorization q = 2)) := by
        ext q; simp only [S_s3, S_sge2, S_s, Finset.mem_filter, and_assoc]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega, by omega⟩
        · rintro ⟨h1, h2, hne1, hne2⟩
          have hqm : q ∈ P.m.primeFactors := eulerPreimages_subset_m_pf_pm P h1
          have he1 : 1 ≤ P.m.factorization q :=
            ((Nat.prime_of_mem_primeFactors hqm).dvd_iff_one_le_factorization hm_pos.ne').mp
              (Nat.dvd_of_mem_primeFactors hqm)
          exact ⟨h1, h2, by omega⟩
      rw [hSs2_eq, hSs3_eq]; unfold eulerPreimagesValSum
      exact (Finset.sum_filter_add_sum_filter_not S_sge2 (fun q ↦ P.m.factorization q = 2) _).symm
    have htot' : eulerPreimagesValSum P (eulerPreimages P) = P.α := htot
    omega
  have h3leW : 3 * (P.α - eulerPreimagesValSum P S_1s) ≤ eulerPreimagesWeightedScore P := by
    have hW_eq : eulerPreimagesWeightedScore P =
        6 * eulerPreimagesValSum P S_uv + 4 * eulerPreimagesValSum P S_s3 +
        3 * eulerPreimagesValSum P S_s2 := rfl
    omega
  have hp32_pure : P.p % 3 = 2 → P.p ^ P.α < 32 * P.v ^ 8 ∧ P.s ^ 4 < 32 * P.p ^ (3 * P.α) := by
    intro hp32
    have hSge2_eq : (eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q) = eulerPreimages P := by
      refine Finset.filter_true_of_mem fun q hq ↦ ?_
      have hqm : q ∈ P.m.primeFactors := eulerPreimages_subset_m_pf_pm P hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
      have he1 : 1 ≤ P.m.factorization q :=
        (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
      by_contra hlt2
      have heq1 : P.m.factorization q = 1 := by omega
      have hdiv := (Finset.mem_filter.mp hq).2
      rw [heq1, mul_one, sigma_one_prime_pow hq_pr 2] at hdiv
      have hphi : P.p ∣ q ^ 2 + q + 1 := by
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          add_comm, add_left_comm, add_assoc] using hdiv
      exact not_dvd_phi3_of_mod_three_eq_two_pm P.hp_prime hp32 hphi
    have hA2 : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) = P.α := by
      rw [hSge2_eq]; exact (eulerPreimages_sum_factorization_and_card_bounds P).1
    have hv8 : P.p ^ P.α < 32 * P.v ^ 8 := by
      have h2 := hSgeE_bound 2 (le_refl 2)
      rw [hA2] at h2
      simpa only [show 2 - 1 = 1 by decide, one_mul, show 3 * 2 - 1 = 5 by decide,
        show 2 ^ 5 = 32 by decide, show 4 * 2 = 8 by decide] using h2
    have hsv2_lt : P.s * P.v ^ 2 < P.p ^ P.α := by
      have hp5 : 5 ≤ P.p := p_ge_five_pm P
      have hgeo := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      rw [P.hsigma_p] at hgeo
      have h1 : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by omega
      have h3 : (P.p - 1) * (2 * P.s * P.v ^ 2) < (P.p - 1) * (2 * P.p ^ P.α) := by
        have hp_lt_2 : P.p < 2 * (P.p - 1) := by omega
        calc (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := h1
          _ = P.p * P.p ^ P.α := by rw [pow_succ, mul_comm]
          _ < (2 * (P.p - 1)) * P.p ^ P.α := Nat.mul_lt_mul_of_pos_right hp_lt_2 (pow_pos P.hp_prime.pos _)
          _ = (P.p - 1) * (2 * P.p ^ P.α) := by ring
      have h4 : 2 * (P.s * P.v ^ 2) < 2 * P.p ^ P.α := by
        have := Nat.lt_of_mul_lt_mul_left h3; linarith
      exact Nat.lt_of_mul_lt_mul_left h4
    have hs4_lt : P.s ^ 4 < 32 * P.p ^ (3 * P.α) := by
      have hmul : P.s ^ 4 * P.p ^ P.α < (32 * P.p ^ (3 * P.α)) * P.p ^ P.α := by
        calc P.s ^ 4 * P.p ^ P.α
            < P.s ^ 4 * (32 * P.v ^ 8) := Nat.mul_lt_mul_of_pos_left hv8 (pow_pos P.hs_pos 4)
          _ = 32 * (P.s * P.v ^ 2) ^ 4 := by ring
          _ < 32 * (P.p ^ P.α) ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hsv2_lt (by decide)) (by decide)
          _ = (32 * P.p ^ (3 * P.α)) * P.p ^ P.α := by
                rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    exact ⟨hv8, hs4_lt⟩
  exact ⟨hu_lt_2v, h15_lt_2v2, hv_ge3, hSu_bound, hSuv_bound, hSgeE_bound, hW_bound, ⟨hpart, h3leW⟩, hp32_pure⟩

/-- **Thm 3 (Bornes pures `ℕ` sur `s₀, s₁, s₂` pour `3 ∣ (P.α + 1) / 2` et `P.α = 5`)** :
1. Pour tout `5 ≤ P.α` avec `3 ∣ (P.α + 1) / 2` (`r = (P.α + 1) / 6`, `Q = P.p ^ r`) :
   `A({q ∈ S_p | e_q = 1 ∧ q ∣ (Q + 1) / 2}) ≤ (P.α - 2) / 3`.
2. Pour `P.α = 5` :
   - aucun `q ∈ S_p` avec `e_q = 1` ne divise `(P.p + 1) / 2`,
   - au plus `3` premiers `q ∈ S_p` avec `e_q = 1` divisent `P.p ^ 2 - P.p + 1`,
   - au plus `3` premiers `q ∈ S_p` avec `e_q = 1` divisent `P.p ^ 2 + P.p + 1`. -/
theorem lock_b_mod_six_eq_five_s0_s1_s2_pure_nat
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hk3 : 3 ∣ (P.α + 1) / 2) :
    let r := (P.α + 1) / 2 / 3
    let Q := P.p ^ r
    eulerPreimagesValSum P
      ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (Q + 1) / 2)) ≤
      (P.α - 2) / 3 ∧
    (P.α = 5 →
      (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3) := by
  intro r Q
  have hp5 : 5 ≤ P.p := p_ge_five_pm P
  have hr_pos : 1 ≤ r := by
    have hα_mod := P.hα4
    rcases hk3 with ⟨t, ht⟩
    have : t = r := by omega
    omega
  have hQ_ge5 : 5 ≤ Q := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
  have hQ_odd : Odd Q := (Nat.odd_iff.mpr (by have := P.hp4; omega)).pow
  have hhalf_pos : 0 < (Q + 1) / 2 := by omega
  have hhalf_eq : 2 * ((Q + 1) / 2) = Q + 1 := by obtain ⟨t, ht⟩ := hQ_odd; omega
  set S0 : Finset ℕ := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (Q + 1) / 2)
  have hS0_sub : S0 ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (eulerPreimages_subset_m_pf_pm P)
  have hS0_dvd : (∏ q ∈ S0, q ^ P.m.factorization q) ∣ (Q + 1) / 2 := by
    refine prod_pow_dvd_of_prime_pow_dvd_pm _ _
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (hS0_sub hq)) fun q hq ↦ ?_
    obtain ⟨he1, hdvd⟩ := (Finset.mem_filter.mp hq).2
    rw [he1, pow_one]; exact hdvd
  have hS0_le : (∏ q ∈ S0, q ^ P.m.factorization q) ≤ (Q + 1) / 2 := Nat.le_of_dvd hhalf_pos hS0_dvd
  have hS0_lt : P.p ^ eulerPreimagesValSum P S0 < P.p ^ (2 * r) := by
    have hmir := (eulerPreimages_product_miracle_pure_nat P S0 hS0_sub).2
    have hsq : 2 * ((Q + 1) / 2) ^ 2 < Q ^ 2 := by
      have h4 : 4 * (2 * ((Q + 1) / 2) ^ 2) = 2 * (Q + 1) ^ 2 := by
        have := congrArg (· ^ 2) hhalf_eq; nlinarith
      nlinarith
    calc P.p ^ eulerPreimagesValSum P S0
        < 2 * (∏ q ∈ S0, q ^ P.m.factorization q) ^ 2 := hmir
      _ ≤ 2 * ((Q + 1) / 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hS0_le 2)
      _ < Q ^ 2 := hsq
      _ = P.p ^ (2 * r) := by dsimp only [Q]; rw [← pow_mul, mul_comm]
  have hA0_lt : eulerPreimagesValSum P S0 < 2 * r :=
    (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp hS0_lt
  have h2r_eq : 2 * r - 1 = (P.α - 2) / 3 := by
    have hα_mod := P.hα4
    rcases hk3 with ⟨t, ht⟩
    have : t = r := by omega
    omega
  refine ⟨by omega, fun _hα5_eq ↦ ?_⟩
  have hS0_empty : ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2) := by
    intro q hq he1 hqdvd
    have hq_m : q ∈ P.m.primeFactors := eulerPreimages_subset_m_pf_pm P hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    have hq_odd : Odd q := by
      have hq_n : q ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_m) (by decide)) _
      rcases Nat.even_or_odd q with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hq_n))
      · exact hod
    have hq_ge3 : 3 ≤ q := by have := hq_pr.two_le; obtain ⟨t, ht⟩ := hq_odd; omega
    have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by
      have h := (Finset.mem_filter.mp hq).2
      rw [he1, mul_one, sigma_one_prime_pow hq_pr 2] at h
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm,
        add_left_comm, add_assoc] using h
    obtain ⟨L, hL⟩ := hp_dvd
    have hL_pos : 0 < L := by
      by_contra h0; push Not at h0
      have hLz : L = 0 := by omega
      rw [hLz, mul_zero] at hL; omega
    by_cases hq3 : q = 3
    · subst hq3
      have hp_dvd13 : P.p ∣ 13 := ⟨L, by linarith⟩
      have hp13 : P.p = 13 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd13
      rw [hp13] at hqdvd; norm_num at hqdvd
    · have hq5 : 5 ≤ q := by obtain ⟨t, ht⟩ := hq_odd; omega
      have h2q_le : 2 * q ≤ P.p + 1 := by
        have h2p : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
        have hle := Nat.le_of_dvd (by omega) hqdvd
        omega
      have hqp1 : q ∣ P.p + 1 := by
        have h2p : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
        rw [← h2p]; exact dvd_mul_of_dvd_right hqdvd 2
      have hqL1 : q ∣ L + 1 := by
        have h1 : q ∣ (P.p + 1) * L := dvd_mul_of_dvd_left hqp1 L
        have h2 : q ∣ q * (q + 1) := dvd_mul_right q (q + 1)
        have heq : (P.p + 1) * L = q * (q + 1) + (L + 1) := by linarith
        rw [heq] at h1; exact (Nat.dvd_add_right h2).mp h1
      have hL_ge : q - 1 ≤ L := by have := Nat.le_of_dvd (by omega) hqL1; omega
      have hbig : q ^ 2 + q + 1 < P.p * L := by
        zify [(show 1 ≤ q by omega)] at hL_ge ⊢
        nlinarith
      omega
  have hcard_le3 : ∀ (T : Finset ℕ) (M : ℕ), T ⊆ eulerPreimages P →
      (∀ q ∈ T, P.m.factorization q = 1) →
      (∏ q ∈ T, q) ≤ M → 2 * M ^ 2 < 105 * P.p ^ 4 → T.card ≤ 3 := by
    intro T M hT_sub hT_e1 hT_le hM_lt
    by_contra hgt3
    have h4 : 4 ≤ T.card := by omega
    have hT_m : T ⊆ P.m.primeFactors := Finset.Subset.trans hT_sub (eulerPreimages_subset_m_pf_pm P)
    have hmir := (eulerPreimages_product_miracle_pure_nat P T hT_m).1
    have hT_prod_eq : (∏ q ∈ T, q ^ P.m.factorization q) = ∏ q ∈ T, q :=
      Finset.prod_congr rfl fun q hq ↦ by rw [hT_e1 q hq, pow_one]
    have hσ_eq : ∀ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      intro q hq
      rw [hT_e1 q hq, mul_one, sigma_one_prime_pow (Nat.prime_of_mem_primeFactors (hT_m hq)) 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    let Lf : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1) / P.p
    have hLf_eq : ∀ q ∈ T, q ^ 2 + q + 1 = P.p * Lf q := by
      intro q hq
      have h := (Finset.mem_filter.mp (hT_sub hq)).2
      rw [hσ_eq q hq] at h
      exact (Nat.mul_div_cancel' h).symm
    have hLf_inj : Set.InjOn Lf (T : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := hLf_eq q₁ hq₁; have h2 := hLf_eq q₂ hq₂
      have hsq : q₁ ^ 2 + q₁ + 1 = q₂ ^ 2 + q₂ + 1 := by rw [h1, h2, heq]
      nlinarith
    have hLf_odd : ∀ q ∈ T, Odd (Lf q) := by
      intro q hq
      have h1 := hLf_eq q hq
      have hq2_odd : Odd (q ^ 2 + q + 1) := by
        rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨2 * k ^ 2 + k, by ring⟩
        · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
      rw [h1] at hq2_odd
      exact (Nat.odd_mul.mp hq2_odd).2
    set I : Finset ℕ := T.image Lf
    have hI_card : 4 ≤ I.card := by rw [Finset.card_image_of_injOn hLf_inj]; exact h4
    have hI_odd : ∀ x ∈ I, Odd x := by
      intro x hx; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx; exact hLf_odd q hq
    -- Extract 4 strictly increasing odd elements from `I` via `min'`
    have hI_prod_ge : 105 ≤ ∏ x ∈ I, x := by
      have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
      set a := I.min' hI_ne
      have ha_mem : a ∈ I := Finset.min'_mem I hI_ne
      set I1 := I.erase a
      have hI1_card : 3 ≤ I1.card := by rw [Finset.card_erase_of_mem ha_mem]; omega
      have hI1_ne : I1.Nonempty := Finset.card_pos.mp (by omega)
      set b := I1.min' hI1_ne
      have hb_mem1 : b ∈ I1 := Finset.min'_mem I1 hI1_ne
      have hb_mem : b ∈ I := Finset.mem_of_mem_erase hb_mem1
      have hab : a < b := lt_of_le_of_ne (Finset.min'_le I b hb_mem) (Finset.ne_of_mem_erase hb_mem1).symm
      set I2 := I1.erase b
      have hI2_card : 2 ≤ I2.card := by rw [Finset.card_erase_of_mem hb_mem1]; omega
      have hI2_ne : I2.Nonempty := Finset.card_pos.mp (by omega)
      set c := I2.min' hI2_ne
      have hc_mem2 : c ∈ I2 := Finset.min'_mem I2 hI2_ne
      have hc_mem1 : c ∈ I1 := Finset.mem_of_mem_erase hc_mem2
      have hc_mem : c ∈ I := Finset.mem_of_mem_erase hc_mem1
      have hbc : b < c := lt_of_le_of_ne (Finset.min'_le I1 c hc_mem1) (Finset.ne_of_mem_erase hc_mem2).symm
      set I3 := I2.erase c
      have hI3_card : 1 ≤ I3.card := by rw [Finset.card_erase_of_mem hc_mem2]; omega
      have hI3_ne : I3.Nonempty := Finset.card_pos.mp (by omega)
      set d := I3.min' hI3_ne
      have hd_mem3 : d ∈ I3 := Finset.min'_mem I3 hI3_ne
      have hd_mem2 : d ∈ I2 := Finset.mem_of_mem_erase hd_mem3
      have hd_mem : d ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem2)
      have hcd : c < d := lt_of_le_of_ne (Finset.min'_le I2 d hd_mem2) (Finset.ne_of_mem_erase hd_mem3).symm
      have ha1 : 1 ≤ a := by obtain ⟨k, hk⟩ := hI_odd a ha_mem; omega
      have hb3 : 3 ≤ b := by obtain ⟨k, hk⟩ := hI_odd b hb_mem; omega
      have hc5 : 5 ≤ c := by obtain ⟨k, hk⟩ := hI_odd c hc_mem; omega
      have hd7 : 7 ≤ d := by obtain ⟨k, hk⟩ := hI_odd d hd_mem; omega
      have hsub4 : ({a, b, c, d} : Finset ℕ) ⊆ I := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hprod4 : (∏ x ∈ ({a, b, c, d} : Finset ℕ), x) = a * (b * (c * d)) := by
        rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton]
      have hle_prod : (∏ x ∈ ({a, b, c, d} : Finset ℕ), x) ≤ ∏ x ∈ I, x :=
        Finset.prod_le_prod_of_subset_of_one_le hsub4 fun x hx _ ↦ by
          obtain ⟨k, hk⟩ := hI_odd x hx; omega
      rw [hprod4] at hle_prod
      have h105 : 105 ≤ a * (b * (c * d)) :=
        Nat.mul_le_mul ha1 (Nat.mul_le_mul hb3 (Nat.mul_le_mul hc5 hd7))
      exact le_trans h105 hle_prod
    have hprod_σ : ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) = P.p ^ T.card * ∏ x ∈ I, x := by
      calc ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))
          = ∏ q ∈ T, (P.p * Lf q) := Finset.prod_congr rfl fun q hq ↦ by rw [hσ_eq q hq, hLf_eq q hq]
        _ = (∏ _q ∈ T, P.p) * ∏ q ∈ T, Lf q := Finset.prod_mul_distrib
        _ = P.p ^ T.card * ∏ x ∈ I, x := by
              rw [Finset.prod_const, Finset.prod_image (fun x hx y hy h ↦ hLf_inj hx hy h)]
    have h105_le : 105 * P.p ^ 4 ≤ ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [hprod_σ, mul_comm (P.p ^ T.card)]
      exact Nat.mul_le_mul hI_prod_ge (Nat.pow_le_pow_right P.hp_prime.pos h4)
    have hlt_2M2 : ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) < 2 * M ^ 2 := by
      rw [hT_prod_eq] at hmir
      exact lt_of_lt_of_le hmir (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hT_le 2))
    omega
  refine ⟨hS0_empty, ?_, ?_⟩
  · set T1 : Finset ℕ := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)
    have hT1_dvd : (∏ q ∈ T1, q) ∣ P.p ^ 2 - P.p + 1 := by
      have h := prod_pow_dvd_of_prime_pow_dvd_pm T1 (fun _ ↦ 1)
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (eulerPreimages_subset_m_pf_pm P (Finset.mem_filter.mp hq).1))
        (fun q hq ↦ by rw [pow_one]; exact (Finset.mem_filter.mp hq).2.2)
      simpa only [pow_one] using h
    refine hcard_le3 T1 (P.p ^ 2 - P.p + 1) (Finset.filter_subset _ _)
      (fun q hq ↦ (Finset.mem_filter.mp hq).2.1) (Nat.le_of_dvd (by nlinarith) hT1_dvd) ?_
    have hp_le_sq : P.p ≤ P.p ^ 2 := by nlinarith
    have hle : P.p ^ 2 - P.p + 1 ≤ P.p ^ 2 := by omega
    have hsq : (P.p ^ 2 - P.p + 1) ^ 2 ≤ (P.p ^ 2) ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith
  · set T2 : Finset ℕ := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)
    have hT2_dvd : (∏ q ∈ T2, q) ∣ P.p ^ 2 + P.p + 1 := by
      have h := prod_pow_dvd_of_prime_pow_dvd_pm T2 (fun _ ↦ 1)
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (eulerPreimages_subset_m_pf_pm P (Finset.mem_filter.mp hq).1))
        (fun q hq ↦ by rw [pow_one]; exact (Finset.mem_filter.mp hq).2.2)
      simpa only [pow_one] using h
    refine hcard_le3 T2 (P.p ^ 2 + P.p + 1) (Finset.filter_subset _ _)
      (fun q hq ↦ (Finset.mem_filter.mp hq).2.1) (Nat.le_of_dvd (by positivity) hT2_dvd) ?_
    have hle : P.p ^ 2 + P.p + 1 ≤ 2 * P.p ^ 2 := by nlinarith
    have hsq : (P.p ^ 2 + P.p + 1) ^ 2 ≤ (2 * P.p ^ 2) ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith

/-! ### Bloc 2 — Moteur *abc* paramétrique du score pondéré (`0 Poly = 0`, réutilise `T19`) -/

/-- **Thm 4 (Moteur *abc* paramétrique des sous-familles & du score pondéré `W`, `0 Poly = 0`)** :
Couple le Miracle Produit (`Thm 2`) à `alpha_ge_five_euler_abc_four_v_param` (`LockBGeneralAlphaDeep`)
pour tout `5 ≤ P.α` et tout `N ≥ 1`. -/
theorem lock_b_weighted_score_and_subfamilies_abc_param
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) (N : ℕ) (hN : 1 ≤ N) :
    (2 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesPureU P)) <
      K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * (P.α + N + 2)) ∧
    (32 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesNotS P)) <
      K (1 / (N : ℝ)) ^ (4 * N) * (P.p : ℝ) ^ (4 * (P.α + N + 2)) ∧
    (∀ E : ℕ, 2 ≤ E →
      (2 : ℝ) ^ ((5 * E + 1) * (N + 1)) *
        (P.p : ℝ) ^ ((E - 1) * (N + 1) * eulerPreimagesValSum P
          ((eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q))) <
        K (1 / (N : ℝ)) ^ (4 * E * N) * (P.p : ℝ) ^ (4 * E * (P.α + N + 2))) ∧
    (2 : ℝ) ^ (23 * (N + 1)) * (P.p : ℝ) ^ ((N + 1) * eulerPreimagesWeightedScore P) <
      K (1 / (N : ℝ)) ^ (24 * N) * (P.p : ℝ) ^ (24 * (P.α + N + 2)) := by
  have h4v := (alpha_ge_five_euler_abc_four_v_param K hABC P hα5 N hN).1
  obtain ⟨_, _, _, hSu, hSuv, hSgeE, hW, _, _⟩ := lock_b_product_miracle_v_bounds_pure_nat hodd hperf P hm_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- S_u
    have h1 : 2 * (P.p : ℝ) ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < (4 * (P.v : ℝ)) ^ 2 := by
      have : 2 * P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < (4 * P.v) ^ 2 := by
        calc 2 * P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P)
            < 2 * (8 * P.v ^ 2) := Nat.mul_lt_mul_of_pos_left hSu (by decide)
          _ = (4 * P.v) ^ 2 := by ring
      exact_mod_cast this
    have hp := pow_lt_pow_left₀ h1 (by positivity) (by omega : N + 1 ≠ 0)
    rw [mul_pow, ← pow_mul, mul_comm (eulerPreimagesValSum P _) (N + 1)] at hp
    have hr := pow_lt_pow_left₀ h4v (by positivity) (by decide : 2 ≠ 0)
    conv_rhs at hr => rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 2, mul_comm (P.α + N + 2) 2]
    calc (2 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesPureU P))
        < ((4 * (P.v : ℝ)) ^ 2) ^ (N + 1) := hp
      _ = ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 (N + 1)]
      _ < K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * (P.α + N + 2)) := hr
  · -- S_{uv}
    have h1 : 32 * (P.p : ℝ) ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < (4 * (P.v : ℝ)) ^ 4 := by
      have : 32 * P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < (4 * P.v) ^ 4 := by
        calc 32 * P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P)
            < 32 * (8 * P.v ^ 4) := Nat.mul_lt_mul_of_pos_left hSuv (by decide)
          _ = (4 * P.v) ^ 4 := by ring
      exact_mod_cast this
    have hp := pow_lt_pow_left₀ h1 (by positivity) (by omega : N + 1 ≠ 0)
    rw [mul_pow, ← pow_mul, mul_comm (eulerPreimagesValSum P _) (N + 1)] at hp
    have hr := pow_lt_pow_left₀ h4v (by positivity) (by decide : 4 ≠ 0)
    conv_rhs at hr => rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 4, mul_comm (P.α + N + 2) 4]
    calc (32 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesNotS P))
        < ((4 * (P.v : ℝ)) ^ 4) ^ (N + 1) := hp
      _ = ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm 4 (N + 1)]
      _ < K (1 / (N : ℝ)) ^ (4 * N) * (P.p : ℝ) ^ (4 * (P.α + N + 2)) := hr
  · -- S_{>=E}
    intro E hE2
    have hE := hSgeE E hE2
    set AE := eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q))
    have h1 : (2 : ℝ) ^ (5 * E + 1) * (P.p : ℝ) ^ ((E - 1) * AE) < (4 * (P.v : ℝ)) ^ (4 * E) := by
      have hnat : 2 ^ (5 * E + 1) * P.p ^ ((E - 1) * AE) < (4 * P.v) ^ (4 * E) := by
        calc 2 ^ (5 * E + 1) * P.p ^ ((E - 1) * AE)
            < 2 ^ (5 * E + 1) * (2 ^ (3 * E - 1) * P.v ^ (4 * E)) := Nat.mul_lt_mul_of_pos_left hE (by positivity)
          _ = (2 ^ (5 * E + 1) * 2 ^ (3 * E - 1)) * P.v ^ (4 * E) := by ring
          _ = 2 ^ (8 * E) * P.v ^ (4 * E) := by rw [← pow_add, show 5 * E + 1 + (3 * E - 1) = 8 * E by omega]
          _ = (2 ^ 2) ^ (4 * E) * P.v ^ (4 * E) := by rw [← pow_mul, show 2 * (4 * E) = 8 * E by ring]
          _ = (4 * P.v) ^ (4 * E) := by rw [← mul_pow]; norm_num
      exact_mod_cast hnat
    have hp := pow_lt_pow_left₀ h1 (by positivity) (by omega : N + 1 ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, show (E - 1) * AE * (N + 1) = (E - 1) * (N + 1) * AE by ring] at hp
    have hr := pow_lt_pow_left₀ h4v (by positivity) (by omega : 4 * E ≠ 0)
    conv_rhs at hr => rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N (4 * E), mul_comm (P.α + N + 2) (4 * E)]
    calc (2 : ℝ) ^ ((5 * E + 1) * (N + 1)) * (P.p : ℝ) ^ ((E - 1) * (N + 1) * AE)
        < ((4 * (P.v : ℝ)) ^ (4 * E)) ^ (N + 1) := hp
      _ = ((4 * (P.v : ℝ)) ^ (N + 1)) ^ (4 * E) := by rw [← pow_mul, ← pow_mul, mul_comm (4 * E) (N + 1)]
      _ < K (1 / (N : ℝ)) ^ (4 * E * N) * (P.p : ℝ) ^ (4 * E * (P.α + N + 2)) := hr
  · -- Weighted score W
    have h1 : (2 : ℝ) ^ 23 * (P.p : ℝ) ^ eulerPreimagesWeightedScore P < (4 * (P.v : ℝ)) ^ 24 := by
      exact_mod_cast hW
    have hp := pow_lt_pow_left₀ h1 (by positivity) (by omega : N + 1 ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (eulerPreimagesWeightedScore P) (N + 1)] at hp
    have hr := pow_lt_pow_left₀ h4v (by positivity) (by decide : 24 ≠ 0)
    conv_rhs at hr => rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 24, mul_comm (P.α + N + 2) 24]
    calc (2 : ℝ) ^ (23 * (N + 1)) * (P.p : ℝ) ^ ((N + 1) * eulerPreimagesWeightedScore P)
        < ((4 * (P.v : ℝ)) ^ 24) ^ (N + 1) := hp
      _ = ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 24 := by rw [← pow_mul, ← pow_mul, mul_comm 24 (N + 1)]
      _ < K (1 / (N : ℝ)) ^ (24 * N) * (P.p : ℝ) ^ (24 * (P.α + N + 2)) := hr

/-! ### Bloc 3 — Percées Volet A (`EffectiveABC` seul, ZERO `Poly = 0`!) -/

/-- **Thm 5 (PERCÉE MAJEURE — Élimination `100 %` de `P.p % 3 = 2` pour TOUT `9 ≤ P.α` en Verrou B)** :
Sous `EffectiveABC` seul (**ZERO `Poly = 0`**, **ZERO `JointRadicalBoundStmt`**, **ZERO borne sur
`|S_p|` ou `ω(d)`**), si `P.m < P.p ^ P.α` et `P.p % 3 = 2` (`P.p % 12 = 5`) :
- `17 ≤ P.α → (n : ℝ) < K (1 / 24) ^ 121` (**absorbé dans `hB_S` à ZERO hausse de `B` !**) ;
- `13 ≤ P.α → (n : ℝ) < K (1 / 48) ^ 113 ∧ (n : ℝ) < K (1 / 24) ^ 576` ;
- **`9 ≤ P.α → (n : ℝ) < K (1 / 96) ^ 1220`** (uniforme en tout `9 ≤ P.α` !). -/
theorem lock_b_p_mod_three_eq_two_complete_elimination_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) (hp32 : P.p % 3 = 2) :
    (17 ≤ P.α → (n : ℝ) < K (1 / 24) ^ 121) ∧
    (13 ≤ P.α → (n : ℝ) < K (1 / 48) ^ 113 ∧ (n : ℝ) < K (1 / 24) ^ 576) ∧
    (9 ≤ P.α → (n : ℝ) < K (1 / 96) ^ 1220) := by
  have hm_pos : 0 < P.m := m_pos_pm P
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hn_lt_p3α : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    have hnat : n < P.p ^ (3 * P.α) := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hnat
  have hSge2_eq : (eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q) = eulerPreimages P := by
    refine Finset.filter_true_of_mem fun q hq ↦ ?_
    have hqm : q ∈ P.m.primeFactors := eulerPreimages_subset_m_pf_pm P hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    by_contra hlt2
    have heq1 : P.m.factorization q = 1 := by omega
    have hdiv := (Finset.mem_filter.mp hq).2
    rw [heq1, mul_one, sigma_one_prime_pow hq_pr 2] at hdiv
    have hphi : P.p ∣ q ^ 2 + q + 1 := by
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        add_comm, add_left_comm, add_assoc] using hdiv
    exact not_dvd_phi3_of_mod_three_eq_two_pm P.hp_prime hp32 hphi
  have hA2_eq : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) = P.α := by
    rw [hSge2_eq]; exact (eulerPreimages_sum_factorization_and_card_bounds P).1
  have hcore : ∀ (N : ℕ), 8 ≤ N → 5 ≤ P.α → 8 * P.α + 8 * N + 16 ≤ (N + 1) * P.α →
      (P.p : ℝ) ^ ((N + 1) * P.α - (8 * P.α + 8 * N + 16)) < K (1 / (N : ℝ)) ^ (8 * N) := by
    intro N hN8 hα5 hle
    have hE2 := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hα5 hm_lt N (by omega)).2.2.1 2 (le_refl 2)
    rw [hA2_eq] at hE2
    have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 * 2 + 1) * (N + 1)) := one_le_pow₀ (by norm_num)
    have hlt_mul : (P.p : ℝ) ^ ((N + 1) * P.α) < K (1 / (N : ℝ)) ^ (8 * N) * (P.p : ℝ) ^ (8 * P.α + 8 * N + 16) := by
      have hsub : (P.p : ℝ) ^ ((N + 1) * P.α) ≤
          (2 : ℝ) ^ ((5 * 2 + 1) * (N + 1)) * (P.p : ℝ) ^ ((2 - 1) * (N + 1) * P.α) := by
        rw [show (2 - 1) * (N + 1) * P.α = (N + 1) * P.α by simp only [show 2 - 1 = 1 by decide, one_mul]]
        exact le_mul_of_one_le_left (by positivity) h1le2
      have hrew1 : 4 * 2 * N = 8 * N := by ring
      have hrew2 : 4 * 2 * (P.α + N + 2) = 8 * P.α + 8 * N + 16 := by ring
      rw [hrew1, hrew2] at hE2
      exact lt_of_le_of_lt hsub hE2
    have hsplit : (P.p : ℝ) ^ ((N + 1) * P.α) =
        (P.p : ℝ) ^ ((N + 1) * P.α - (8 * P.α + 8 * N + 16)) * (P.p : ℝ) ^ (8 * P.α + 8 * N + 16) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit] at hlt_mul
    exact lt_of_mul_lt_mul_right hlt_mul (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · -- 17 ≤ α, N = 24 → n < K(1/24)^121
    intro hα17
    have hK1 : 1 < K (1 / 24) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 24 (by decide)
    have hp_lt := hcore 24 (by decide) (by omega) (by omega)
    have hdiff : (24 + 1) * P.α - (8 * P.α + 8 * 24 + 16) = 17 * P.α - 208 := by omega
    rw [hdiff, show ((24 : ℕ) : ℝ) = 24 by norm_num, show 8 * 24 = 192 by decide] at hp_lt
    have hexp_le : 81 * P.α ≤ 17 * (17 * P.α - 208) := by omega
    have hn27 : (n : ℝ) ^ 27 < (K (1 / 24) ^ 121) ^ 27 := by
      calc (n : ℝ) ^ 27 < ((P.p : ℝ) ^ (3 * P.α)) ^ 27 := pow_lt_pow_left₀ hn_lt_p3α (by positivity) (by decide)
        _ = (P.p : ℝ) ^ (81 * P.α) := by rw [← pow_mul, show 3 * P.α * 27 = 81 * P.α by ring]
        _ ≤ (P.p : ℝ) ^ (17 * (17 * P.α - 208)) := pow_le_pow_right₀ hp_ge1 hexp_le
        _ = ((P.p : ℝ) ^ (17 * P.α - 208)) ^ 17 := by rw [← pow_mul, mul_comm]
        _ < (K (1 / 24) ^ 192) ^ 17 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
        _ = K (1 / 24) ^ 3264 := by rw [← pow_mul]
        _ ≤ K (1 / 24) ^ (121 * 27) := pow_le_pow_right₀ hK1.le (by decide)
        _ = (K (1 / 24) ^ 121) ^ 27 := by rw [← pow_mul]
    exact rpow_lt_of_pow_lt_pm (by positivity) (by decide) hn27
  · -- 13 ≤ α, N = 48 (113) & N = 24 (576)
    intro hα13
    constructor
    · have hK1 : 1 < K (1 / 48) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 48 (by decide)
      have hp_lt := hcore 48 (by decide) (by omega) (by omega)
      have hdiff : (48 + 1) * P.α - (8 * P.α + 8 * 48 + 16) = 41 * P.α - 400 := by omega
      rw [hdiff, show ((48 : ℕ) : ℝ) = 48 by norm_num, show 8 * 48 = 384 by decide] at hp_lt
      have hexp_le : 399 * P.α ≤ 39 * (41 * P.α - 400) := by omega
      have hn133 : (n : ℝ) ^ 133 < (K (1 / 48) ^ 113) ^ 133 := by
        calc (n : ℝ) ^ 133 < ((P.p : ℝ) ^ (3 * P.α)) ^ 133 := pow_lt_pow_left₀ hn_lt_p3α (by positivity) (by decide)
          _ = (P.p : ℝ) ^ (399 * P.α) := by rw [← pow_mul, show 3 * P.α * 133 = 399 * P.α by ring]
          _ ≤ (P.p : ℝ) ^ (39 * (41 * P.α - 400)) := pow_le_pow_right₀ hp_ge1 hexp_le
          _ = ((P.p : ℝ) ^ (41 * P.α - 400)) ^ 39 := by rw [← pow_mul, mul_comm]
          _ < (K (1 / 48) ^ 384) ^ 39 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
          _ = K (1 / 48) ^ 14976 := by rw [← pow_mul]
          _ ≤ K (1 / 48) ^ (113 * 133) := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 48) ^ 113) ^ 133 := by rw [← pow_mul]
      exact rpow_lt_of_pow_lt_pm (by positivity) (by decide) hn133
    · have hp_lt := hcore 24 (by decide) (by omega) (by omega)
      have hdiff : (24 + 1) * P.α - (8 * P.α + 8 * 24 + 16) = 17 * P.α - 208 := by omega
      rw [hdiff, show ((24 : ℕ) : ℝ) = 24 by norm_num, show 8 * 24 = 192 by decide] at hp_lt
      have hexp_le : P.α ≤ 17 * P.α - 208 := by omega
      calc (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := hn_lt_p3α
        _ = ((P.p : ℝ) ^ P.α) ^ 3 := by rw [← pow_mul, mul_comm]
        _ ≤ ((P.p : ℝ) ^ (17 * P.α - 208)) ^ 3 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp_ge1 hexp_le) 3
        _ < (K (1 / 24) ^ 192) ^ 3 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
        _ = K (1 / 24) ^ 576 := by rw [← pow_mul]
  · -- 9 ≤ α, N = 96 → n < K(1/96)^1220
    intro hα9
    have hK1 : 1 < K (1 / 96) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 96 (by decide)
    have hp_lt := hcore 96 (by decide) (by omega) (by omega)
    have hdiff : (96 + 1) * P.α - (8 * P.α + 8 * 96 + 16) = 89 * P.α - 784 := by omega
    rw [hdiff, show ((96 : ℕ) : ℝ) = 96 by norm_num, show 8 * 96 = 768 by decide] at hp_lt
    have hexp_le : 51 * P.α ≤ 27 * (89 * P.α - 784) := by omega
    have hn17 : (n : ℝ) ^ 17 < (K (1 / 96) ^ 1220) ^ 17 := by
      calc (n : ℝ) ^ 17 < ((P.p : ℝ) ^ (3 * P.α)) ^ 17 := pow_lt_pow_left₀ hn_lt_p3α (by positivity) (by decide)
        _ = (P.p : ℝ) ^ (51 * P.α) := by rw [← pow_mul, show 3 * P.α * 17 = 51 * P.α by ring]
        _ ≤ (P.p : ℝ) ^ (27 * (89 * P.α - 784)) := pow_le_pow_right₀ hp_ge1 hexp_le
        _ = ((P.p : ℝ) ^ (89 * P.α - 784)) ^ 27 := by rw [← pow_mul, mul_comm]
        _ < (K (1 / 96) ^ 768) ^ 27 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
        _ = K (1 / 96) ^ 20736 := by rw [← pow_mul]
        _ ≤ K (1 / 96) ^ (1220 * 17) := pow_le_pow_right₀ hK1.le (by decide)
        _ = (K (1 / 96) ^ 1220) ^ 17 := by rw [← pow_mul]
    exact rpow_lt_of_pow_lt_pm (by positivity) (by decide) hn17

/-- **Thm 6 (Dominance universelle des préimages sans carré `S_1^s` + couplage `T19` `|S_1^s|`, `0 Poly = 0`)** :
Pour **tout `5 ≤ P.α`** avec `P.m < P.p ^ P.α` :
1. À `N = 24` (**ZERO hausse de `B`**) : soit `n < K (1 / 24) ^ 144`, soit `25 * W < 36 * P.α + 624`,
   `39 * P.α < 75 * A(S_1^s) + 624`, et dès `17 ≤ P.α` : **`1 ≤ A(S_1^s) ∧ 1 ≤ |S_1^s| ∧ P.p % 12 = 1`**.
2. À `N = 96` (uniforme en tout `5 ≤ P.α`) : soit `n < K (1 / 96) ^ 6912`, soit `97 * W < 25 * P.α + 2352`,
   `266 * P.α < 291 * A(S_1^s) + 2352`, et :
   - dès `9 ≤ P.α` : **`1 ≤ A(S_1^s) ∧ 1 ≤ |S_1^s| ∧ P.p % 12 = 1`** ;
   - si `3 ∣ (P.α + 1) / 2` (couplage pur `ℕ` avec `T19`) : **`17 ≤ P.α → 2 ≤ |S_1^s|`** et **`29 ≤ P.α → 3 ≤ |S_1^s|`** !
   - si `21 ≤ P.α` et `3^75 * K(1/24)^144 ≤ n` (couplage avec `T19` `lock_b_not3`) : **`2 ≤ |S_1^s|`** ! -/
theorem lock_b_sqfree_s_preimage_dominance_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) :
    ((n : ℝ) < K (1 / 24) ^ 144 ∨
      (25 * eulerPreimagesWeightedScore P < 36 * P.α + 624 ∧
       39 * P.α < 75 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 624 ∧
       (17 ≤ P.α → 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧
         1 ≤ (eulerPreimagesSqfreeS P).card ∧ P.p % 12 = 1))) ∧
    ((n : ℝ) < K (1 / 96) ^ 6912 ∨
      (97 * eulerPreimagesWeightedScore P < 25 * P.α + 2352 ∧
       266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 ∧
       (9 ≤ P.α → 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧
         1 ≤ (eulerPreimagesSqfreeS P).card ∧ P.p % 12 = 1) ∧
       (3 ∣ (P.α + 1) / 2 →
         (17 ≤ P.α → 2 ≤ (eulerPreimagesSqfreeS P).card) ∧
         (29 ≤ P.α → 3 ≤ (eulerPreimagesSqfreeS P).card)) ∧
       (21 ≤ P.α → (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 ≤ (n : ℝ) →
         2 ≤ (eulerPreimagesSqfreeS P).card))) := by
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hn_lt_p3α : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    have hnat : n < P.p ^ (3 * P.α) := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hnat
  have h3leW := (lock_b_product_miracle_v_bounds_pure_nat hodd hperf P hm_lt).2.2.2.2.2.2.2.1.2
  have hA1s_imp_card_mod12 :
      1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) →
      1 ≤ (eulerPreimagesSqfreeS P).card ∧ P.p % 12 = 1 := by
    intro h1
    have hne : (eulerPreimagesSqfreeS P).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      unfold eulerPreimagesValSum at h1; rw [hempty, Finset.sum_empty] at h1; omega
    obtain ⟨q, hq⟩ := hne
    obtain ⟨hq_sp, _, he1⟩ := Finset.mem_filter.mp hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (eulerPreimages_subset_m_pf_pm P hq_sp)
    have hdiv := (Finset.mem_filter.mp hq_sp).2
    rw [he1, mul_one, sigma_one_prime_pow hq_pr 2] at hdiv
    have hphi : P.p ∣ q ^ 2 + q + 1 := by
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        add_comm, add_left_comm, add_assoc] using hdiv
    have hp3_ne0 : P.p % 3 ≠ 0 := p_mod_three_ne_zero_pm P
    have hp3_ne2 : P.p % 3 ≠ 2 := fun h32 ↦ not_dvd_phi3_of_mod_three_eq_two_pm P.hp_prime h32 hphi
    have hp4 := P.hp4
    exact ⟨Finset.card_pos.mpr ⟨q, hq⟩, by omega⟩
  constructor
  · -- N = 24
    by_cases hW : 36 * P.α + 624 ≤ 25 * eulerPreimagesWeightedScore P
    · left
      have hW_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hα5 hm_lt 24 (by decide)).2.2.2
      rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at hW_abc
      have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (23 * (24 + 1)) := one_le_pow₀ (by norm_num)
      have hlt : (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P) <
          K (1 / 24) ^ 576 * (P.p : ℝ) ^ (24 * P.α + 624) := by
        have hsub : (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P) ≤
            (2 : ℝ) ^ (23 * (24 + 1)) * (P.p : ℝ) ^ ((24 + 1) * eulerPreimagesWeightedScore P) :=
          le_mul_of_one_le_left (by positivity) h1le2
        have hrew1 : 24 * 24 = 576 := by decide
        have hrew2 : 24 * (P.α + 24 + 2) = 24 * P.α + 624 := by ring
        rw [hrew1, hrew2] at hW_abc
        exact lt_of_le_of_lt hsub hW_abc
      have hsplit : (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P) =
          (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P - (24 * P.α + 624)) *
            (P.p : ℝ) ^ (24 * P.α + 624) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hlt
      have hp_lt := lt_of_mul_lt_mul_right hlt (by positivity)
      have hn4 : (n : ℝ) ^ 4 < (K (1 / 24) ^ 144) ^ 4 := by
        calc (n : ℝ) ^ 4 < ((P.p : ℝ) ^ (3 * P.α)) ^ 4 := pow_lt_pow_left₀ hn_lt_p3α (by positivity) (by decide)
          _ = (P.p : ℝ) ^ (12 * P.α) := by rw [← pow_mul, show 3 * P.α * 4 = 12 * P.α by ring]
          _ ≤ (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P - (24 * P.α + 624)) :=
                pow_le_pow_right₀ hp_ge1 (by omega)
          _ < K (1 / 24) ^ 576 := hp_lt
          _ = (K (1 / 24) ^ 144) ^ 4 := by rw [← pow_mul]
      exact rpow_lt_of_pow_lt_pm (by positivity) (by decide) hn4
    · right
      have hW_lt : 25 * eulerPreimagesWeightedScore P < 36 * P.α + 624 := by omega
      have hA_gt : 39 * P.α < 75 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 624 := by omega
      refine ⟨hW_lt, hA_gt, fun h17 ↦ ?_⟩
      have h1 : 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) := by omega
      obtain ⟨hc1, h12⟩ := hA1s_imp_card_mod12 h1
      exact ⟨h1, hc1, h12⟩
  · -- N = 96
    by_cases hW : 25 * P.α + 2352 ≤ 97 * eulerPreimagesWeightedScore P
    · left
      have hW_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hα5 hm_lt 96 (by decide)).2.2.2
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at hW_abc
      have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (23 * (96 + 1)) := one_le_pow₀ (by norm_num)
      have hlt : (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P) <
          K (1 / 96) ^ 2304 * (P.p : ℝ) ^ (24 * P.α + 2352) := by
        have hsub : (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P) ≤
            (2 : ℝ) ^ (23 * (96 + 1)) * (P.p : ℝ) ^ ((96 + 1) * eulerPreimagesWeightedScore P) :=
          le_mul_of_one_le_left (by positivity) h1le2
        have hrew1 : 24 * 96 = 2304 := by decide
        have hrew2 : 24 * (P.α + 96 + 2) = 24 * P.α + 2352 := by ring
        rw [hrew1, hrew2] at hW_abc
        exact lt_of_le_of_lt hsub hW_abc
      have hsplit : (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P) =
          (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P - (24 * P.α + 2352)) *
            (P.p : ℝ) ^ (24 * P.α + 2352) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hlt
      have hp_lt := lt_of_mul_lt_mul_right hlt (by positivity)
      calc (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := hn_lt_p3α
        _ = ((P.p : ℝ) ^ P.α) ^ 3 := by rw [← pow_mul, mul_comm]
        _ ≤ ((P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P - (24 * P.α + 2352))) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp_ge1 (by omega)) 3
        _ < (K (1 / 96) ^ 2304) ^ 3 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
        _ = K (1 / 96) ^ 6912 := by rw [← pow_mul]
    · right
      have hW_lt : 97 * eulerPreimagesWeightedScore P < 25 * P.α + 2352 := by omega
      have hA_gt : 266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 := by omega
      refine ⟨hW_lt, hA_gt, fun h9 ↦ ?_, fun hk3 ↦ ?_, fun h21 hn_ge ↦ ?_⟩
      · have h1 : 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) := by omega
        obtain ⟨hc1, h12⟩ := hA1s_imp_card_mod12 h1
        exact ⟨h1, hc1, h12⟩
      · -- `3 ∣ (P.α + 1) / 2`: every `q ∈ S_1^s` has `3 * v_p(σ(q^2)) ≤ P.α - 2` (100 % pure ℕ from T19!)
        have h3_dvd_a1 : 3 ∣ P.α + 1 := by
          have : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
          rcases hk3 with ⟨r, hr⟩; exact ⟨2 * r, by omega⟩
        have hterm_le : ∀ q ∈ eulerPreimagesSqfreeS P,
            3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α - 2 := by
          intro q hq
          obtain ⟨hq_sp, hqs, he1⟩ := Finset.mem_filter.mp hq
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (eulerPreimages_subset_m_pf_pm P hq_sp)
          have hq_sv : q ∣ P.s * P.v := dvd_mul_of_dvd_left hqs P.v
          have hnot := (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P hα5 hq_pr hq_sv).1 hk3
          have hσ2 : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
            rw [he1, mul_one, sigma_one_prime_pow hq_pr 2]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
          have hdvd : P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∣ q ^ 2 + q + 1 :=
            hσ2 ▸ Nat.ordProj_dvd _ P.p
          have hlt : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p < (P.α + 1) / 3 := by
            by_contra hge
            exact hnot (dvd_trans (pow_dvd_pow P.p (by omega)) hdvd)
          rcases h3_dvd_a1 with ⟨r, hr⟩; omega
        have h3sum : 3 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ≤
            (eulerPreimagesSqfreeS P).card * (P.α - 2) := by
          unfold eulerPreimagesValSum; rw [Finset.mul_sum]
          calc ∑ q ∈ eulerPreimagesSqfreeS P, 3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
              ≤ ∑ _q ∈ eulerPreimagesSqfreeS P, (P.α - 2) := Finset.sum_le_sum hterm_le
            _ = (eulerPreimagesSqfreeS P).card * (P.α - 2) := by simp only [Finset.sum_const, smul_eq_mul]
        constructor
        · intro h17
          by_contra hlt2
          have hle1 : (eulerPreimagesSqfreeS P).card ≤ 1 := by omega
          have h1 : (eulerPreimagesSqfreeS P).card * (P.α - 2) ≤ 1 * (P.α - 2) := Nat.mul_le_mul_right _ hle1
          omega
        · intro h29
          by_contra hlt3
          have hle2 : (eulerPreimagesSqfreeS P).card ≤ 2 := by omega
          have h1 : (eulerPreimagesSqfreeS P).card * (P.α - 2) ≤ 2 * (P.α - 2) := Nat.mul_le_mul_right _ hle2
          omega
      · -- `21 ≤ P.α` and `3^75 * K(1/24)^144 ≤ n`: via T19 `lock_b_not3_preimages_volet_a_tight`!
        rcases lock_b_not3_preimages_volet_a_tight K hABC hodd P (by omega) hm_lt with hn_lt | ⟨h77, _⟩
        · linarith
        · have h77sum : 77 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ≤
              (eulerPreimagesSqfreeS P).card * (29 * P.α + 76) := by
            unfold eulerPreimagesValSum; rw [Finset.mul_sum]
            calc ∑ q ∈ eulerPreimagesSqfreeS P, 77 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
                ≤ ∑ _q ∈ eulerPreimagesSqfreeS P, (29 * P.α + 76) := by
                    refine Finset.sum_le_sum fun q hq ↦ ?_
                    have := h77 q (Finset.mem_filter.mp hq).1; omega
              _ = (eulerPreimagesSqfreeS P).card * (29 * P.α + 76) := by
                    simp only [Finset.sum_const, smul_eq_mul]
          by_contra hlt2
          have hle1 : (eulerPreimagesSqfreeS P).card ≤ 1 := by omega
          have h1 : (eulerPreimagesSqfreeS P).card * (29 * P.α + 76) ≤ 1 * (29 * P.α + 76) :=
            Nat.mul_le_mul_right _ hle1
          omega

/-- **Thm 7 (Resserrage serré de `ResLockBAlpha5V7`, `P.α = 5 ∧ P.m < P.p ^ 5`, `0 Poly = 0`)** :
1. À `N = 24` (**ZERO hausse de `B`**) : soit `n < K (1 / 24) ^ 56`, soit `A(S_u) ≤ 2`, `|S_u| ≤ 2`,
   `3 ≤ A(S_{sv})` et au plus **1** premier de `S_p` vérifie `(e_q = 1 ∧ v_p = 2)` ;
   en combinant avec `v_p ≤ 2` (`n < K (1 / 24) ^ 72`), si tous `q ∈ S_p` ont `e_q = 1`, alors **`4 ≤ |S_p|`** !
2. À `N = 48` : soit `n < K (1 / 48) ^ 116`, soit `A(S_{uv}) ≤ 4` et **`∃ q ∈ S_p, q ∣ P.s`**.
3. À `N = 96` : soit `n < K (1 / 96) ^ 692`, soit `W ≤ 25`, et si `P.p % 3 = 2`, **`A(S_{uv}) ≤ 3 ∧ 2 ≤ A(S_s)`**.
4. À `N = 192` (**UPGRADE SPRINT 38**) : soit `n < K (1 / 192) ^ 1411`, soit **`W ≤ 24`** (seuil asymptotique exact !)
   **ET** `∃ q ∈ S_p, P.m.factorization q ≤ 5`, ce qui force en `P.p % 3 = 2` :
   `A(S_{uv}) = 3 → A(S_{s,≥3}) = 0 ∧ A(S_{s,2}) = 2` ! -/
theorem lock_b_alpha_five_product_miracle_tight_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) :
    ((n : ℝ) < K (1 / 24) ^ 56 ∨
      (eulerPreimagesValSum P (eulerPreimagesPureU P) ≤ 2 ∧
       (eulerPreimagesPureU P).card ≤ 2 ∧
       3 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s * P.v)) ∧
       ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧
          (σ 1 (q ^ 2)).factorization P.p = 2)).card ≤ 1)) ∧
    ((n : ℝ) < K (1 / 24) ^ 72 ∨
      ((∀ q ∈ eulerPreimages P, P.m.factorization q = 1) → 4 ≤ (eulerPreimages P).card)) ∧
    ((n : ℝ) < K (1 / 48) ^ 116 ∨
      (eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 4 ∧
       ∃ q ∈ eulerPreimages P, q ∣ P.s)) ∧
    ((n : ℝ) < K (1 / 96) ^ 692 ∨
      (eulerPreimagesWeightedScore P ≤ 25 ∧
       (P.p % 3 = 2 →
          eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 3 ∧
          2 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s))))) ∧
    ((n : ℝ) < K (1 / 192) ^ 1411 ∨
      (eulerPreimagesWeightedScore P ≤ 24 ∧
       (∃ q ∈ eulerPreimages P, P.m.factorization q ≤ 5) ∧
       (P.p % 3 = 2 → eulerPreimagesValSum P (eulerPreimagesNotS P) = 3 →
          eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) = 0 ∧
          eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = 2))) := by
  have hm_lt' : P.m < P.p ^ P.α := hα5.symm ▸ hm_lt
  have hα5_le : 5 ≤ P.α := by omega
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hn_lt_p15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have hnat : n < P.p ^ 15 := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ = P.p ^ 5 * P.m ^ 2 := by rw [hα5]
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos 5)
        _ = P.p ^ 15 := by ring
    exact_mod_cast hnat
  have htot5 : eulerPreimagesValSum P (eulerPreimages P) = 5 := by
    rw [← hα5]; exact (eulerPreimages_sum_factorization_and_card_bounds P).1
  have hval_ge1 : ∀ q ∈ eulerPreimages P, 1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (eulerPreimages_subset_m_pf_pm P hq)
    exact (P.hp_prime.dvd_iff_one_le_factorization (sigma_pp_pos_pm hq_pr _).ne').mp (Finset.mem_filter.mp hq).2
  -- Helper: when `P.p % 3 = 2`, `A(S_1^s) = 0` and `A(S_uv) + A(S_{s,≥3}) + A(S_{s,2}) = 5`
  have hp32_part5 : P.p % 3 = 2 →
      eulerPreimagesValSum P (eulerPreimagesNotS P) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = 5 := by
    intro hp32
    have hS1s_empty : eulerPreimagesSqfreeS P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hq_sp, _, he1⟩ := Finset.mem_filter.mp hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (eulerPreimages_subset_m_pf_pm P hq_sp)
      have hdiv := (Finset.mem_filter.mp hq_sp).2
      rw [he1, mul_one, sigma_one_prime_pow hq_pr 2] at hdiv
      have hphi : P.p ∣ q ^ 2 + q + 1 := by
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          add_comm, add_left_comm, add_assoc] using hdiv
      exact not_dvd_phi3_of_mod_three_eq_two_pm P.hp_prime hp32 hphi
    have hA1s0 : eulerPreimagesValSum P (eulerPreimagesSqfreeS P) = 0 := by
      unfold eulerPreimagesValSum; rw [hS1s_empty, Finset.sum_empty]
    have hpart := (lock_b_product_miracle_v_bounds_pure_nat hodd hperf P hm_lt').2.2.2.2.2.2.2.1.1
    rw [hα5, hA1s0, zero_add] at hpart
    exact hpart
  -- Clause 1: A(S_u) ≤ 2 at N = 24
  have hC1 : (n : ℝ) < K (1 / 24) ^ 56 ∨
      (eulerPreimagesValSum P (eulerPreimagesPureU P) ≤ 2 ∧
       (eulerPreimagesPureU P).card ≤ 2 ∧
       3 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s * P.v)) ∧
       ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧
          (σ 1 (q ^ 2)).factorization P.p = 2)).card ≤ 1) := by
    by_cases hAu : 3 ≤ eulerPreimagesValSum P (eulerPreimagesPureU P)
    · left
      have hK1 : 1 < K (1 / 24) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 24 (by decide)
      have hSu_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hα5_le hm_lt' 24 (by decide)).1
      rw [hα5, show ((24 : ℕ) : ℝ) = 24 by norm_num] at hSu_abc
      have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (24 + 1) := one_le_pow₀ (by norm_num)
      have hlt : (P.p : ℝ) ^ (25 * eulerPreimagesValSum P (eulerPreimagesPureU P)) <
          K (1 / 24) ^ 48 * (P.p : ℝ) ^ 62 := by
        have hsub : (P.p : ℝ) ^ (25 * eulerPreimagesValSum P (eulerPreimagesPureU P)) ≤
            (2 : ℝ) ^ (24 + 1) * (P.p : ℝ) ^ ((24 + 1) * eulerPreimagesValSum P (eulerPreimagesPureU P)) :=
          le_mul_of_one_le_left (by positivity) h1le2
        exact lt_of_le_of_lt hsub hSu_abc
      have hsplit : (P.p : ℝ) ^ (25 * eulerPreimagesValSum P (eulerPreimagesPureU P)) =
          (P.p : ℝ) ^ (25 * eulerPreimagesValSum P (eulerPreimagesPureU P) - 62) * (P.p : ℝ) ^ 62 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hlt
      have hp_lt := lt_of_mul_lt_mul_right hlt (by positivity)
      have hn13 : (n : ℝ) ^ 13 < (K (1 / 24) ^ 56) ^ 13 := by
        calc (n : ℝ) ^ 13 < ((P.p : ℝ) ^ 15) ^ 13 := pow_lt_pow_left₀ hn_lt_p15 (by positivity) (by decide)
          _ = ((P.p : ℝ) ^ 13) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((P.p : ℝ) ^ (25 * eulerPreimagesValSum P (eulerPreimagesPureU P) - 62)) ^ 15 :=
                pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp_ge1 (by omega)) 15
          _ < (K (1 / 24) ^ 48) ^ 15 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
          _ = K (1 / 24) ^ 720 := by rw [← pow_mul]
          _ ≤ K (1 / 24) ^ (56 * 13) := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 24) ^ 56) ^ 13 := by rw [← pow_mul]
      exact rpow_lt_of_pow_lt_pm (by positivity) (by decide) hn13
    · right
      have hAu_le2 : eulerPreimagesValSum P (eulerPreimagesPureU P) ≤ 2 := by omega
      have hcard_le : (eulerPreimagesPureU P).card ≤ eulerPreimagesValSum P (eulerPreimagesPureU P) := by
        unfold eulerPreimagesValSum
        calc (eulerPreimagesPureU P).card = ∑ _q ∈ eulerPreimagesPureU P, 1 := by simp
          _ ≤ ∑ q ∈ eulerPreimagesPureU P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p :=
                Finset.sum_le_sum fun q hq ↦ hval_ge1 q (Finset.mem_filter.mp hq).1
      have hsplit_sv : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s * P.v)) +
          eulerPreimagesValSum P (eulerPreimagesPureU P) = 5 := by
        unfold eulerPreimagesValSum eulerPreimagesPureU
        rw [Finset.sum_filter_add_sum_filter_not (eulerPreimages P) (fun q ↦ q ∣ P.s * P.v)]
        exact htot5
      set E12 : Finset ℕ := (eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ (σ 1 (q ^ 2)).factorization P.p = 2)
      have hE12_sub_Su : E12 ⊆ eulerPreimagesPureU P := by
        intro q hq
        obtain ⟨hq_sp, he1, hv2⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hq_sp, fun hq_sv ↦ ?_⟩
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (eulerPreimages_subset_m_pf_pm P hq_sp)
        have hdvd2 : P.p ^ 2 ∣ σ 1 (q ^ 2) :=
          (P.hp_prime.pow_dvd_iff_le_factorization (sigma_pp_pos_pm hq_pr 2).ne').mpr (by omega)
        rw [sigma_one_prime_pow hq_pr 2] at hdvd2
        have hphi : P.p ^ 2 ∣ q ^ 2 + q + 1 := by
          simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            add_comm, add_left_comm, add_assoc] using hdvd2
        have hnot := (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P hα5_le hq_pr hq_sv).1 (by rw [hα5])
        rw [hα5] at hnot
        exact hnot hphi
      have hE12_card : 2 * E12.card ≤ eulerPreimagesValSum P (eulerPreimagesPureU P) := by
        calc 2 * E12.card = ∑ _q ∈ E12, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = eulerPreimagesValSum P E12 := by
                unfold eulerPreimagesValSum
                refine Finset.sum_congr rfl fun q hq ↦ ?_
                obtain ⟨_, he1, hv2⟩ := Finset.mem_filter.mp hq
                rw [he1, mul_one, hv2]
          _ ≤ eulerPreimagesValSum P (eulerPreimagesPureU P) :=
                Finset.sum_le_sum_of_subset_of_nonneg hE12_sub_Su (fun _ _ _ ↦ Nat.zero_le _)
      exact ⟨hAu_le2, le_trans hcard_le hAu_le2, by omega, by omega⟩
  -- Clause 2: all e_q = 1 → 4 ≤ |S_p| (under n ≥ K(1/24)^72)
  have hC2 : (n : ℝ) < K (1 / 24) ^ 72 ∨
      ((∀ q ∈ eulerPreimages P, P.m.factorization q = 1) → 4 ≤ (eulerPreimages P).card) := by
    have hK1 : 1 < K (1 / 24) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 24 (by decide)
    rcases hC1 with hn56 | ⟨_, _, _, hE12_le1⟩
    · left; exact lt_of_lt_of_le hn56 (pow_le_pow_right₀ hK1.le (by decide))
    · rcases alpha_five_lock_b_preimages_volet_a_tight K hABC P hα5 hm_lt with hn72 | ⟨hv_le2, _, _, _⟩
      · exact Or.inl hn72
      · right; intro hall_e1
        set E12 : Finset ℕ := (eulerPreimages P).filter
          (fun q ↦ P.m.factorization q = 1 ∧ (σ 1 (q ^ 2)).factorization P.p = 2)
        have hsum_le : eulerPreimagesValSum P (eulerPreimages P) ≤
            (eulerPreimages P).card + E12.card := by
          unfold eulerPreimagesValSum
          have h1 : ∀ q ∈ eulerPreimages P,
              (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤
                1 + (if q ∈ E12 then 1 else 0) := by
            intro q hq
            have hle2 := hv_le2 q hq
            have he1 := hall_e1 q hq
            split_ifs with hmem
            · omega
            · have hne2 : (σ 1 (q ^ 2)).factorization P.p ≠ 2 := fun h2 ↦
                hmem (Finset.mem_filter.mpr ⟨hq, he1, h2⟩)
              rw [he1, mul_one] at hle2 ⊢; omega
          calc ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
              ≤ ∑ q ∈ eulerPreimages P, (1 + if q ∈ E12 then 1 else 0) := Finset.sum_le_sum h1
            _ = (eulerPreimages P).card + ((eulerPreimages P).filter (fun q ↦ q ∈ E12)).card := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                    Finset.sum_boole, Nat.cast_id]
            _ = (eulerPreimages P).card + E12.card := by
                  congr 1; congr 1; ext q; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                  exact fun h ↦ (Finset.mem_filter.mp h).1
        omega
  -- Clause 3: A(S_{uv}) ≤ 4 at N = 48
  have hC3 : (n : ℝ) < K (1 / 48) ^ 116 ∨
      (eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 4 ∧ ∃ q ∈ eulerPreimages P, q ∣ P.s) := by
    by_cases hAuv : 5 ≤ eulerPreimagesValSum P (eulerPreimagesNotS P)
    · left
      have hK1 : 1 < K (1 / 48) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 48 (by decide)
      have hSuv_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hα5_le hm_lt' 48 (by decide)).2.1
      rw [hα5, show ((48 : ℕ) : ℝ) = 48 by norm_num] at hSuv_abc
      have h1le32 : (1 : ℝ) ≤ (32 : ℝ) ^ (48 + 1) := one_le_pow₀ (by norm_num)
      have hlt : (P.p : ℝ) ^ (49 * eulerPreimagesValSum P (eulerPreimagesNotS P)) <
          K (1 / 48) ^ 192 * (P.p : ℝ) ^ 220 := by
        have hsub : (P.p : ℝ) ^ (49 * eulerPreimagesValSum P (eulerPreimagesNotS P)) ≤
            (32 : ℝ) ^ (48 + 1) * (P.p : ℝ) ^ ((48 + 1) * eulerPreimagesValSum P (eulerPreimagesNotS P)) :=
          le_mul_of_one_le_left (by positivity) h1le32
        exact lt_of_le_of_lt hsub hSuv_abc
      have hsplit : (P.p : ℝ) ^ (49 * eulerPreimagesValSum P (eulerPreimagesNotS P)) =
          (P.p : ℝ) ^ (49 * eulerPreimagesValSum P (eulerPreimagesNotS P) - 220) * (P.p : ℝ) ^ 220 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hlt
      have hp_lt := lt_of_mul_lt_mul_right hlt (by positivity)
      have hn5 : (n : ℝ) ^ 5 < (K (1 / 48) ^ 116) ^ 5 := by
        calc (n : ℝ) ^ 5 < ((P.p : ℝ) ^ 15) ^ 5 := pow_lt_pow_left₀ hn_lt_p15 (by positivity) (by decide)
          _ = ((P.p : ℝ) ^ 25) ^ 3 := by rw [← pow_mul, ← pow_mul]
          _ ≤ ((P.p : ℝ) ^ (49 * eulerPreimagesValSum P (eulerPreimagesNotS P) - 220)) ^ 3 :=
                pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp_ge1 (by omega)) 3
          _ < (K (1 / 48) ^ 192) ^ 3 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
          _ = K (1 / 48) ^ 576 := by rw [← pow_mul]
          _ ≤ K (1 / 48) ^ (116 * 5) := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 48) ^ 116) ^ 5 := by rw [← pow_mul]
      exact rpow_lt_of_pow_lt_pm (by positivity) (by decide) hn5
    · right
      have hle4 : eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 4 := by omega
      have hsplit_s : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) +
          eulerPreimagesValSum P (eulerPreimagesNotS P) = 5 := by
        unfold eulerPreimagesValSum eulerPreimagesNotS
        rw [Finset.sum_filter_add_sum_filter_not (eulerPreimages P) (fun q ↦ q ∣ P.s)]
        exact htot5
      have hne : ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) = 0 := by
          unfold eulerPreimagesValSum; rw [hempty, Finset.sum_empty]
        omega
      obtain ⟨q, hq⟩ := hne
      exact ⟨hle4, q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  -- Clause 4: W ≤ 25 at N = 96
  have hC4 : (n : ℝ) < K (1 / 96) ^ 692 ∨
      (eulerPreimagesWeightedScore P ≤ 25 ∧
       (P.p % 3 = 2 →
          eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 3 ∧
          2 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)))) := by
    by_cases hW : 26 ≤ eulerPreimagesWeightedScore P
    · left
      have hK1 : 1 < K (1 / 96) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 96 (by decide)
      have hW_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hα5_le hm_lt' 96 (by decide)).2.2.2
      rw [hα5, show ((96 : ℕ) : ℝ) = 96 by norm_num] at hW_abc
      have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (23 * (96 + 1)) := one_le_pow₀ (by norm_num)
      have hlt : (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P) <
          K (1 / 96) ^ 2304 * (P.p : ℝ) ^ 2472 := by
        have hsub : (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P) ≤
            (2 : ℝ) ^ (23 * (96 + 1)) * (P.p : ℝ) ^ ((96 + 1) * eulerPreimagesWeightedScore P) :=
          le_mul_of_one_le_left (by positivity) h1le2
        exact lt_of_le_of_lt hsub hW_abc
      have hsplit : (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P) =
          (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P - 2472) * (P.p : ℝ) ^ 2472 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hlt
      have hp_lt := lt_of_mul_lt_mul_right hlt (by positivity)
      have hn10 : (n : ℝ) ^ 10 < (K (1 / 96) ^ 692) ^ 10 := by
        calc (n : ℝ) ^ 10 < ((P.p : ℝ) ^ 15) ^ 10 := pow_lt_pow_left₀ hn_lt_p15 (by positivity) (by decide)
          _ = ((P.p : ℝ) ^ 50) ^ 3 := by rw [← pow_mul, ← pow_mul]
          _ ≤ ((P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P - 2472)) ^ 3 :=
                pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp_ge1 (by omega)) 3
          _ < (K (1 / 96) ^ 2304) ^ 3 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
          _ = K (1 / 96) ^ 6912 := by rw [← pow_mul]
          _ ≤ K (1 / 96) ^ (692 * 10) := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 96) ^ 692) ^ 10 := by rw [← pow_mul]
      exact rpow_lt_of_pow_lt_pm (by positivity) (by decide) hn10
    · right
      have hW_le25 : eulerPreimagesWeightedScore P ≤ 25 := by omega
      refine ⟨hW_le25, fun hp32 ↦ ?_⟩
      have hpart := hp32_part5 hp32
      have hW_def : eulerPreimagesWeightedScore P =
          6 * eulerPreimagesValSum P (eulerPreimagesNotS P) +
          4 * eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
          3 * eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) := rfl
      have hsplit_s : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) +
          eulerPreimagesValSum P (eulerPreimagesNotS P) = 5 := by
        unfold eulerPreimagesValSum eulerPreimagesNotS
        rw [Finset.sum_filter_add_sum_filter_not (eulerPreimages P) (fun q ↦ q ∣ P.s)]
        exact htot5
      omega
  -- Clause 5 (UPGRADE SPRINT 38): BOTH `W ≤ 24` AND `∃ q ∈ S_p, e_q ≤ 5` at `N = 192` (`K(1/192)^1411`)!
  have hC5 : (n : ℝ) < K (1 / 192) ^ 1411 ∨
      (eulerPreimagesWeightedScore P ≤ 24 ∧
       (∃ q ∈ eulerPreimages P, P.m.factorization q ≤ 5) ∧
       (P.p % 3 = 2 → eulerPreimagesValSum P (eulerPreimagesNotS P) = 3 →
          eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) = 0 ∧
          eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = 2)) := by
    have hK1 : 1 < K (1 / 192) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 192 (by decide)
    by_cases hW25 : 25 ≤ eulerPreimagesWeightedScore P
    · left
      have hW_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hα5_le hm_lt' 192 (by decide)).2.2.2
      rw [hα5, show ((192 : ℕ) : ℝ) = 192 by norm_num] at hW_abc
      have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (23 * (192 + 1)) := one_le_pow₀ (by norm_num)
      have hlt : (P.p : ℝ) ^ (193 * eulerPreimagesWeightedScore P) <
          K (1 / 192) ^ 4608 * (P.p : ℝ) ^ 4776 := by
        have hsub : (P.p : ℝ) ^ (193 * eulerPreimagesWeightedScore P) ≤
            (2 : ℝ) ^ (23 * (192 + 1)) * (P.p : ℝ) ^ ((192 + 1) * eulerPreimagesWeightedScore P) :=
          le_mul_of_one_le_left (by positivity) h1le2
        exact lt_of_le_of_lt hsub hW_abc
      have hsplit : (P.p : ℝ) ^ (193 * eulerPreimagesWeightedScore P) =
          (P.p : ℝ) ^ (193 * eulerPreimagesWeightedScore P - 4776) * (P.p : ℝ) ^ 4776 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hlt
      have hp_lt := lt_of_mul_lt_mul_right hlt (by positivity)
      have hn49 : (n : ℝ) ^ 49 < (K (1 / 192) ^ 1411) ^ 49 := by
        calc (n : ℝ) ^ 49 < ((P.p : ℝ) ^ 15) ^ 49 := pow_lt_pow_left₀ hn_lt_p15 (by positivity) (by decide)
          _ = ((P.p : ℝ) ^ 49) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((P.p : ℝ) ^ (193 * eulerPreimagesWeightedScore P - 4776)) ^ 15 :=
                pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp_ge1 (by omega)) 15
          _ < (K (1 / 192) ^ 4608) ^ 15 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
          _ = K (1 / 192) ^ 69120 := by rw [← pow_mul]
          _ ≤ K (1 / 192) ^ (1411 * 49) := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 192) ^ 1411) ^ 49 := by rw [← pow_mul]
      exact rpow_lt_of_pow_lt_pm (by positivity) (by decide) hn49
    · by_cases hex : ∃ q ∈ eulerPreimages P, P.m.factorization q ≤ 5
      · right
        have hW24 : eulerPreimagesWeightedScore P ≤ 24 := by omega
        refine ⟨hW24, hex, fun hp32 hAuv3 ↦ ?_⟩
        have hpart := hp32_part5 hp32
        have hW_def : eulerPreimagesWeightedScore P =
            6 * eulerPreimagesValSum P (eulerPreimagesNotS P) +
            4 * eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
            3 * eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) := rfl
        omega
      · left
        push Not at hex
        have hS6_eq : (eulerPreimages P).filter (fun q ↦ 6 ≤ P.m.factorization q) = eulerPreimages P :=
          Finset.filter_true_of_mem fun q hq ↦ by have := hex q hq; omega
        have hE6 := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hα5_le hm_lt' 192 (by decide)).2.2.1 6 (by decide)
        rw [hS6_eq, htot5, hα5, show ((192 : ℕ) : ℝ) = 192 by norm_num] at hE6
        have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 * 6 + 1) * (192 + 1)) := one_le_pow₀ (by norm_num)
        have hlt : (P.p : ℝ) ^ 4825 < K (1 / 192) ^ 4608 * (P.p : ℝ) ^ 4776 := by
          have hsub : (P.p : ℝ) ^ 4825 ≤
              (2 : ℝ) ^ ((5 * 6 + 1) * (192 + 1)) * (P.p : ℝ) ^ ((6 - 1) * (192 + 1) * 5) :=
            le_mul_of_one_le_left (by positivity) h1le2
          exact lt_of_le_of_lt hsub hE6
        have hsplit : (P.p : ℝ) ^ 4825 = (P.p : ℝ) ^ 49 * (P.p : ℝ) ^ 4776 := by rw [← pow_add]
        rw [hsplit] at hlt
        have hp_lt := lt_of_mul_lt_mul_right hlt (by positivity)
        have hn49 : (n : ℝ) ^ 49 < (K (1 / 192) ^ 1411) ^ 49 := by
          calc (n : ℝ) ^ 49 < ((P.p : ℝ) ^ 15) ^ 49 := pow_lt_pow_left₀ hn_lt_p15 (by positivity) (by decide)
            _ = ((P.p : ℝ) ^ 49) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ < (K (1 / 192) ^ 4608) ^ 15 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
            _ = K (1 / 192) ^ 69120 := by rw [← pow_mul]
            _ ≤ K (1 / 192) ^ (1411 * 49) := pow_le_pow_right₀ hK1.le (by decide)
            _ = (K (1 / 192) ^ 1411) ^ 49 := by rw [← pow_mul]
        exact rpow_lt_of_pow_lt_pm (by positivity) (by decide) hn49
  exact ⟨hC1, hC2, hC3, hC4, hC5⟩

/-! ### Bloc 4 — Finitude 4-variantes (`0 Poly = 0`), Pont `V7 → V8/V9` & Filtre anti-*spoof* -/

/-- **Thm 8 (Finitude 4-variantes *abc*, ZERO `Poly = 0`)** :
Sous `EffectiveABC`, `ABC`, `NTermABC` ou `BakerExplicitABC` (sans `JointRadicalBoundStmt`,
sans borne sur `|S_p|` ni `ω(d)`), l'ensemble de tous les nombres parfaits impairs en Verrou B
(`P.m < P.p ^ P.α`) vérifiant l'une des conditions nouvellement capturées (notamment **`9 ≤ P.α ∧ P.p % 3 = 2`**
et `P.α = 5 ∧ 25 ≤ W`) est fini ! -/
theorem lock_b_product_miracle_captured_finite_of_abc :
    let CapturedPM : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.m < P.p ^ P.α ∧
        ((9 ≤ P.α ∧ P.p % 3 = 2) ∨
         (5 ≤ P.α ∧ 25 * P.α + 2352 ≤ 97 * eulerPreimagesWeightedScore P) ∨
         (P.α = 5 ∧ (3 ≤ eulerPreimagesValSum P (eulerPreimagesPureU P) ∨
                     5 ≤ eulerPreimagesValSum P (eulerPreimagesNotS P) ∨
                     25 ≤ eulerPreimagesWeightedScore P ∨
                     (∀ q ∈ eulerPreimages P, 6 ≤ P.m.factorization q))))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedPM.Finite) ∧
    (ABCConjectureStmt → CapturedPM.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedPM.Finite) ∧
    (BakerExplicitABCStmt → CapturedPM.Finite) := by
  intro CapturedPM
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedPM.Finite := by
    intro K hABC
    obtain ⟨B₁, hB₁⟩ := exists_nat_gt (K (1 / 24) ^ 56)
    obtain ⟨B₂, hB₂⟩ := exists_nat_gt (K (1 / 48) ^ 116)
    obtain ⟨B₃, hB₃⟩ := exists_nat_gt (K (1 / 96) ^ 6912)
    obtain ⟨B₄, hB₄⟩ := exists_nat_gt (K (1 / 192) ^ 1411)
    set B : ℕ := max (max B₁ B₂) (max B₃ B₄)
    refine (Set.finite_lt_nat B).subset ?_
    rintro n ⟨hodd, hperf, P, hm_lt, hcap⟩
    have hK96_gt1 : 1 < K (1 / 96) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 96 (by decide)
    rcases hcap with ⟨hα9, hp32⟩ | ⟨hα5, hW⟩ | ⟨hα5, h5⟩
    · have hlt := (lock_b_p_mod_three_eq_two_complete_elimination_abc K hABC hodd hperf P hm_lt hp32).2.2 hα9
      have hlt2 : (n : ℝ) < K (1 / 96) ^ 6912 := lt_of_lt_of_le hlt (pow_le_pow_right₀ hK96_gt1.le (by decide))
      have hltB : n < B₃ := Nat.cast_lt.mp (lt_trans hlt2 hB₃)
      exact lt_of_lt_of_le hltB (le_trans (le_max_left _ _) (le_max_right _ _))
    · rcases (lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P hα5 hm_lt).2 with hlt | hcontra
      · have hltB : n < B₃ := Nat.cast_lt.mp (lt_trans hlt hB₃)
        exact lt_of_lt_of_le hltB (le_trans (le_max_left _ _) (le_max_right _ _))
      · omega
    · have hm_lt5 : P.m < P.p ^ 5 := hα5 ▸ hm_lt
      have hT7 := lock_b_alpha_five_product_miracle_tight_abc K hABC hodd hperf P hα5 hm_lt5
      rcases h5 with hAu3 | hAuv5 | hW25 | hall6
      · rcases hT7.1 with hlt | hc
        · exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hlt hB₁)) (le_trans (le_max_left _ _) (le_max_left _ _))
        · omega
      · rcases hT7.2.2.1 with hlt | hc
        · exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hlt hB₂)) (le_trans (le_max_right _ _) (le_max_left _ _))
        · omega
      · rcases hT7.2.2.2.2 with hlt | hc
        · exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hlt hB₄)) (le_trans (le_max_right _ _) (le_max_right _ _))
        · omega
      · rcases hT7.2.2.2.2 with hlt | ⟨_, ⟨q, hq, hle5⟩, _⟩
        · exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hlt hB₄)) (le_trans (le_max_right _ _) (le_max_right _ _))
        · have := hall6 q hq; omega
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT), fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_pm hABC; exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker; exact heff K hEff

/-- **Thm 9 (Pont `AssemblyStatusV7/V8 → V9` à ZERO hausse de `B` pour `N = 24`)** :
Sous l'enveloppe existante `hB_S` (`B ≤ n`), resserre directement :
- `ResLockBAlphaGe17V7` (`P.p % 12 = 1`, `1 ≤ A(S_1^s)`, `1 ≤ |S_1^s|`, `Nat.Coprime s₀ s₁`, `sB = s₀ * s₁`,
  `3 ∣ s₂`, `¬(3 ∣ s₀)`, `¬(3 ∣ s₁)`, `¬(3 ∣ sB)` ; et sous `K(1/96)^6912 ≤ B` : `2 ≤ |S_1^s|`, `29 ≤ α → 3 ≤ |S_1^s|`) ;
- `ResLockBNot3V7` (`17 ≤ P.α → P.p % 12 = 1 ∧ ¬(3 ∣ P.s * P.v)`, et sous `K(1/96)^6912 ≤ B` :
  tout `9 ≤ P.α → P.p % 12 = 1 ∧ 1 ≤ |S_1^s| ∧ ¬(3 ∣ P.s * P.v)` et `21 ≤ P.α → 2 ≤ |S_1^s|`) ;
- `ResLockBAlpha5V7` (`A(S_u) ≤ 2`, `3 ≤ A(S_{sv})`, au plus 1 `(e_q = 1, v_p = 2)`, `(∀ e_q = 1) → 4 ≤ |S_p|`,
  `S_1^(0) = ∅`, `|S_1^(1)| ≤ 3`, `|S_1^(2)| ≤ 3`). -/
theorem assembly_v7_lock_b_product_miracle_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b R S B : ℕ)
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hBn : B ≤ n) :
    (ResLockBAlphaGe17V7 a b R S n P →
      P.p % 12 = 1 ∧
      1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧
      1 ≤ (eulerPreimagesSqfreeS P).card ∧
      25 * eulerPreimagesWeightedScore P < 36 * P.α + 624 ∧
      (K (1 / 96) ^ 6912 ≤ (B : ℝ) →
        2 ≤ (eulerPreimagesSqfreeS P).card ∧ (29 ≤ P.α → 3 ≤ (eulerPreimagesSqfreeS P).card)) ∧
      (∀ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ → 0 < s₁ → 0 < s₂ → 0 < y₀ → 0 < z₁ → 0 < z₂ →
        0 < sA → 0 < sB → 0 < x → 0 < y →
        Squarefree s₀ → Squarefree s₁ → Squarefree s₂ → Squarefree sA → Squarefree sB →
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 →
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 →
        P.s = sA * sB → P.v = x * y →
        Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ y = y₀ * z₁ ∧
        ¬ (3 ∣ s₀) ∧ ¬ (3 ∣ s₁) ∧ 3 ∣ s₂ ∧ ¬ (3 ∣ sB))) ∧
    (ResLockBNot3V7 a b R S n P →
      25 * eulerPreimagesWeightedScore P < 36 * P.α + 624 ∧
      (17 ≤ P.α → P.p % 12 = 1 ∧ 1 ≤ (eulerPreimagesSqfreeS P).card ∧ ¬ (3 ∣ P.s * P.v)) ∧
      (K (1 / 96) ^ 6912 ≤ (B : ℝ) →
        P.p % 12 = 1 ∧ 1 ≤ (eulerPreimagesSqfreeS P).card ∧ ¬ (3 ∣ P.s * P.v) ∧
        (21 ≤ P.α → 2 ≤ (eulerPreimagesSqfreeS P).card))) ∧
    (ResLockBAlpha5V7 a b R S n P →
      eulerPreimagesValSum P (eulerPreimagesPureU P) ≤ 2 ∧
      (eulerPreimagesPureU P).card ≤ 2 ∧
      3 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s * P.v)) ∧
      ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧
        (σ 1 (q ^ 2)).factorization P.p = 2)).card ≤ 1 ∧
      ((∀ q ∈ eulerPreimages P, P.m.factorization q = 1) → 4 ≤ (eulerPreimages P).card) ∧
      (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
      ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
      ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3) := by
  have hK1 : 1 < K (1 / 24) := by simpa only [Nat.cast_ofNat] using one_lt_K_ge5_pm K hABC 24 (by decide)
  have h375K144_le_n : (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 ≤ (n : ℝ) := by
    have hS1 : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right S 1)
    have hinner : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS1)
    calc (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 = ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) ^ 3 := by ring
      _ ≤ ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hinner 3
      _ ≤ (B : ℝ) := hB_S
      _ ≤ (n : ℝ) := by exact_mod_cast hBn
  have hK144_le_n : K (1 / 24) ^ 144 ≤ (n : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (3 : ℝ) ^ 75)) h375K144_le_n
  have hnot3_sv : ¬ (3 ∣ (P.α + 1) / 2) → P.p % 12 = 1 → ¬ (3 ∣ P.s * P.v) := by
    intro hnk3 hp12 h3sv
    have h3σ : 3 ∣ σ 1 (P.p ^ P.α) := by
      rw [P.hsigma_p]; exact dvd_trans h3sv ⟨2 * P.v, by ring⟩
    rw [sigma_one_prime_pow P.hp_prime P.α] at h3σ
    have hmod_sum : (∑ i ∈ Finset.range (P.α + 1), P.p ^ i) % 3 = (P.α + 1) % 3 := by
      have hp31 : P.p ≡ 1 [MOD 3] := by rw [Nat.ModEq]; omega
      have hcong : ∑ i ∈ Finset.range (P.α + 1), P.p ^ i ≡ ∑ _i ∈ Finset.range (P.α + 1), 1 [MOD 3] := by
        clear h3σ h3sv hnk3 hp12
        induction (P.α + 1) with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact Nat.ModEq.refl 0
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          exact ih.add (by simpa only [one_pow] using hp31.pow m)
      have hceq : (∑ i ∈ Finset.range (P.α + 1), P.p ^ i) % 3 =
          (∑ _i ∈ Finset.range (P.α + 1), 1) % 3 := hcong
      simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] using hceq
    have h3α1 : 3 ∣ P.α + 1 := Nat.dvd_of_mod_eq_zero (by rw [← hmod_sum]; exact Nat.mod_eq_zero_of_dvd h3σ)
    have hα4 := P.hα4
    exact hnk3 (by rcases h3α1 with ⟨t, ht⟩; exact ⟨t / 2, by omega⟩)
  refine ⟨?_, ?_, ?_⟩
  · -- ResLockBAlphaGe17V7
    intro h17
    have hα17 : 17 ≤ P.α := h17.1.1.1
    have hk3 : 3 ∣ (P.α + 1) / 2 := h17.1.1.2.1
    have hm_lt : P.m < P.p ^ P.α := h17.1.1.2.2.2.2.2.2.1
    have hdom := lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P (by omega) hm_lt
    rcases hdom.1 with hn144 | ⟨hW_lt, _, h17c⟩
    · linarith
    · obtain ⟨hA1, hc1, hp12⟩ := h17c hα17
      refine ⟨hp12, hA1, hc1, hW_lt, fun hB96 ↦ ?_, ?_⟩
      · rcases hdom.2 with hn96 | ⟨_, _, _, hk3c, _⟩
        · have : K (1 / 96) ^ 6912 ≤ (n : ℝ) := le_trans hB96 (by exact_mod_cast hBn)
          linarith
        · exact ⟨(hk3c hk3).1 hα17, (hk3c hk3).2⟩
      · intro s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y hs₀ hs₁ hs₂ hy₀ hz₁ hz₂ hsA hsB hx hy
          hs₀f hs₁f hs₂f hsAf hsBf hF0 hF1 hF2 hσk hpk hPs hPv
        have hT1 := alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
          n hodd hperf P (by omega) hk3
        dsimp only at hT1
        have hT1_all := hT1.2.2 s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y hs₀ hs₁ hs₂ hy₀ hz₁ hz₂ hsA hsB hx hy
          hs₀f hs₁f hs₂f hsAf hsBf hF0 hF1 hF2 hσk hpk hPs hPv
        have hp31 : P.p % 3 = 1 := by omega
        have h31 := hT1_all.2.2.2.2.2.2.1 hp31
        have h24_1_13 : P.p % 24 = 1 ∨ P.p % 24 = 13 := by omega
        have hmods : ¬ (3 ∣ s₀) ∧ ¬ (3 ∣ s₁) ∧ 3 ∣ s₂ := by
          rcases h24_1_13 with h1 | h13
          · have hc := hT1_all.2.2.1 h1
            exact ⟨fun h ↦ by omega, fun h ↦ by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
          · have hc := hT1_all.2.2.2.2.1 h13
            exact ⟨fun h ↦ by omega, fun h ↦ by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
        have h3nsB : ¬ (3 ∣ sB) := by
          rw [h31.2.1]; intro h3mul
          rcases Nat.prime_three.dvd_mul.mp h3mul with h | h
          · exact hmods.1 h
          · exact hmods.2.1 h
        exact ⟨h31.1, h31.2.1, h31.2.2.1, hmods.1, hmods.2.1, hmods.2.2, h3nsB⟩
  · -- ResLockBNot3V7
    intro hn3
    have hα9 : 9 ≤ P.α := hn3.1.1.1
    have hnk3 : ¬ (3 ∣ (P.α + 1) / 2) := hn3.1.1.2.1
    have hm_lt : P.m < P.p ^ P.α := hn3.1.1.2.2.1
    have hdom := lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P (by omega) hm_lt
    rcases hdom.1 with hn144 | ⟨hW_lt, _, h17c⟩
    · linarith
    · refine ⟨hW_lt, fun h17 ↦ ?_, fun hB96 ↦ ?_⟩
      · obtain ⟨_, hc1, hp12⟩ := h17c h17
        exact ⟨hp12, hc1, hnot3_sv hnk3 hp12⟩
      · rcases hdom.2 with hn96 | ⟨_, _, h9c, _, h21c⟩
        · have : K (1 / 96) ^ 6912 ≤ (n : ℝ) := le_trans hB96 (by exact_mod_cast hBn)
          linarith
        · obtain ⟨_, hc1, hp12⟩ := h9c hα9
          exact ⟨hp12, hc1, hnot3_sv hnk3 hp12, fun h21 ↦ h21c h21 h375K144_le_n⟩
  · -- ResLockBAlpha5V7
    intro h5
    have hα5 : P.α = 5 := h5.1.1.1
    have hm_lt5 : P.m < P.p ^ 5 := h5.1.1.2.2.2.2.2.1
    have hT7 := lock_b_alpha_five_product_miracle_tight_abc K hABC hodd hperf P hα5 hm_lt5
    have hK56_le : K (1 / 24) ^ 56 ≤ (n : ℝ) := le_trans (pow_le_pow_right₀ hK1.le (by decide)) hK144_le_n
    have hK72_le : K (1 / 24) ^ 72 ≤ (n : ℝ) := le_trans (pow_le_pow_right₀ hK1.le (by decide)) hK144_le_n
    rcases hT7.1 with hn56 | ⟨hAu2, hcard2, hAsv3, hE12_1⟩
    · linarith
    · rcases hT7.2.1 with hn72 | h4card
      · linarith
      · have hT3 := (lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P (by omega) (by rw [hα5])).2 hα5
        exact ⟨hAu2, hcard2, hAsv3, hE12_1, h4card, hT3.1, hT3.2.1, hT3.2.2⟩

/-- **Thm 10 (Filtre anti-*spoof* `100 % ℕ` & témoins exacts d'optimalité)** :
Vérifie `descartesSpoof`, le témoin `1 + 2 * 3^7 = 5^4 * 7`, le témoin de Pell `313^2 + 313 + 1 = 3 * 181^2`
(optimalité de `A(S_u) = 2` à `α = 5`), l'identité exacte `σ(3003^2) = 18035199 < 2 * 3003^2`, et `15 < 2 * 3^2`. -/
theorem descartesSpoof_and_lock_b_product_miracle_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    (1 + 2 * 3 ^ 7 = 5 ^ 4 * 7 ∧ 7 ^ 5 * 210 ^ 6 ≤ 4375 ^ 5) ∧
    (Nat.Prime 181 ∧ Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) ∧
    (13 * 57 * 133 * 183 = 18035199 ∧ 18035199 < 2 * 3003 ^ 2) ∧
    (15 < 2 * 3 ^ 2 ∧ 2 * 1 ^ 2 ≤ 15 ∧ 1 * 3 * 5 * 7 = 105) := by
  have h1 := descartesSpoof_assembly_status_v7_filter.1
  exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, ⟨by decide, by norm_num⟩, h1.2.1,
    ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-! ### Contrôles `rfl` et `#print axioms` (10/10 théorèmes publics) -/

example {n : ℕ} (P : OddPerfectParams n) (T : Finset ℕ) :
    eulerPreimagesValSum P T = ∑ q ∈ T, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := rfl
example {n : ℕ} (P : OddPerfectParams n) :
    eulerPreimagesPureU P = (eulerPreimages P).filter (fun q ↦ ¬ (q ∣ P.s * P.v)) := rfl
example {n : ℕ} (P : OddPerfectParams n) :
    eulerPreimagesNotS P = (eulerPreimages P).filter (fun q ↦ ¬ (q ∣ P.s)) := rfl
example {n : ℕ} (P : OddPerfectParams n) :
    eulerPreimagesSqfreeS P = (eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 1) := rfl
example {n : ℕ} (P : OddPerfectParams n) :
    eulerPreimagesWeightedScore P =
      6 * eulerPreimagesValSum P (eulerPreimagesNotS P) +
      4 * eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
      3 * eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) := rfl

#print axioms eulerPreimages_product_miracle_pure_nat
#print axioms lock_b_product_miracle_v_bounds_pure_nat
#print axioms lock_b_mod_six_eq_five_s0_s1_s2_pure_nat
#print axioms lock_b_weighted_score_and_subfamilies_abc_param
#print axioms lock_b_p_mod_three_eq_two_complete_elimination_abc
#print axioms lock_b_sqfree_s_preimage_dominance_abc
#print axioms lock_b_alpha_five_product_miracle_tight_abc
#print axioms lock_b_product_miracle_captured_finite_of_abc
#print axioms assembly_v7_lock_b_product_miracle_bridge
#print axioms descartesSpoof_and_lock_b_product_miracle_filter

end T22ProductMiracleProbe
'''

def main() -> int:
    t0 = time.perf_counter()
    print(f"Running Sprint 38 upgraded T22 Lean v4.37.0 read-only probe ({len(LEAN_T22_FULL.splitlines())} lines)...")
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=LEAN_T22_FULL,
        text=True,
        capture_output=True,
        timeout=240,
    )
    dt = time.perf_counter() - t0
    print(f"Exit code: {res.returncode} in {dt:.2f} s")
    if res.stdout:
        print("STDOUT:\n" + res.stdout)
    if res.stderr:
        print("STDERR:\n" + res.stderr)
    return res.returncode

if __name__ == "__main__":
    sys.exit(main())
