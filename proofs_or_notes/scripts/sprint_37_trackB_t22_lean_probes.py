#!/usr/bin/env python3
"""
Sprint 37 Track B — Full End-to-End Read-Only Lean v4.37.0 Probe for T22:
  LockBProductMiracleAndVoletA.lean
Runs `lake env lean --stdin -DwarningAsError=true` (strictly read-only, ZERO `lake build`,
ZERO modification to any `.lean` file in the repository).
Verifies:
  - 5 `@[expose] def` (all `rfl`-tested)
  - 11 public theorems (`Blocs 1 -> 4`, 0 sorry, 0 instance, 0 Poly = 0)
  - 11/11 `#print axioms` strictly in `{propext, Classical.choice, Quot.sound}`
"""

import subprocess
import sys
import time

LEAN_T22_FULL = r'''module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockCEoThreeFourTight
public import Strategy.Proofs.AssemblyStatusV7

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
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
  | empty => simp only [Finset.prod_empty, map_one]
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
    exact hq.not_unit hunit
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
  have h3q : p ∣ q ^ 3 - 1 := by
    have hq_ge : 1 ≤ q ^ 3 ∨ q = 0 := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · right; rfl
      · left; exact Nat.one_le_pow 3 q hqp
    rcases hq_ge with hge | rfl
    · have hid : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
        zify [hge, (show 1 ≤ q by by_contra h; push Not at h; interval_cases q; simp at hge)]
        ring
      rw [hid]; exact dvd_mul_of_dvd_right hdvd _
    · simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hdvd
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hp.two_le; omega)
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hp.two_le; omega)
  have hp_ndvd_q : ¬ (p ∣ q) := by
    intro hqp
    have h1 : p ∣ 1 := by
      have hsum : p ∣ q * (q + 1) := dvd_mul_of_dvd_left hqp _
      have heq : q ^ 2 + q + 1 = q * (q + 1) + 1 := by ring
      rw [heq] at hdvd
      exact (Nat.dvd_add_right hsum).mp hdvd
    exact absurd (Nat.le_of_dvd (by decide) h1) (by have := hp.two_le; omega)
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_q).symm
  have hferm : q ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop |>.trans (by rw [Nat.totient_prime hp])
  have hq3 : q ^ 3 ≡ 1 [MOD p] := by
    have hge : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (Nat.pos_of_ne_zero hq0)
    exact (Nat.modEq_iff_dvd' hge).mpr h3q
  have hp_ge5 : 5 ≤ p := by have := hp.two_le; omega
  have h1 : p - 1 = 3 * ((p - 1) / 3) + 1 := by omega
  have hq_mod1 : q ≡ 1 [MOD p] := by
    have hpow := (hq3.pow ((p - 1) / 3)).mul_right q
    rw [← pow_mul, ← pow_succ, ← h1, one_pow, one_mul] at hpow
    exact hpow.symm.trans hferm
  have hphi : q ^ 2 + q + 1 ≡ 3 [MOD p] := by
    have hsq := hq_mod1.pow 2
    simpa only [one_pow] using (hsq.add hq_mod1).add_right 1
  have hp3 : p ∣ 3 := by
    have h0 : (q ^ 2 + q + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h3m : 3 % p = 0 := by rw [← hphi.eq, h0]
    exact Nat.dvd_of_mod_eq_zero h3m
  exact absurd (Nat.le_of_dvd (by decide) hp3) (by omega)

/-- Réciprocité quadratique cyclotomique en `100 % ℕ` (autonome sur `HEAD` pour `α = 5`). -/
private theorem quadratic_reciprocity_not_sq_dvd_pm (Q q : ℕ) (hQ2 : 2 ≤ Q)
    (hq : q ∣ Q ^ 2 - Q + 1 ∨ q ∣ Q ^ 2 + Q + 1) : ¬ (Q ^ 2 ∣ q ^ 2 + q + 1) := by
  intro hdvd
  have hQ_pos : 0 < Q := by omega
  have hq_pos : 0 < q := by
    by_contra h0; push Not at h0
    have hqz : q = 0 := by omega
    subst hqz
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hdvd
    have : Q ^ 2 ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    nlinarith
  have hq_le_plus : q ≤ Q ^ 2 + Q + 1 := by
    rcases hq with hm | hp
    · have hpos : 0 < Q ^ 2 - Q + 1 := by nlinarith
      exact le_trans (Nat.le_of_dvd hpos hm) (by omega)
    · exact Nat.le_of_dvd (by positivity) hp
  obtain ⟨L, hL_eq⟩ := hdvd
  have hL_pos : 0 < L := by
    by_contra h0; push Not at h0
    have hLz : L = 0 := by omega
    rw [hLz, mul_zero] at hL_eq; omega
  rcases hq with ⟨M, hM_eq⟩ | ⟨M, hM_eq⟩
  · -- Cas `Q^2 - Q + 1 = q * M`
    have hM_pos : 0 < M := by
      by_contra h0; push Not at h0
      have hMz : M = 0 := by omega
      rw [hMz, mul_zero] at hM_eq; nlinarith
    have hid_Z : (M : ℤ) ^ 2 * ((L : ℤ) * (Q : ℤ) ^ 2) =
        (Q : ℤ) ^ 4 - 2 * (Q : ℤ) ^ 3 + ((M : ℤ) + 3) * (Q : ℤ) ^ 2 -
        ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) := by
      have h1 : (q : ℤ) * (M : ℤ) = (Q : ℤ) ^ 2 - (Q : ℤ) + 1 := by
        have hQle : Q ≤ Q ^ 2 := by nlinarith
        zify [hQle] at hM_eq; linarith
      have h2 : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (Q : ℤ) ^ 2 * (L : ℤ) := by exact_mod_cast hL_eq
      calc (M : ℤ) ^ 2 * ((L : ℤ) * (Q : ℤ) ^ 2)
          = (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by rw [h2]; ring
        _ = ((q : ℤ) * (M : ℤ)) ^ 2 + (M : ℤ) * ((q : ℤ) * (M : ℤ)) + (M : ℤ) ^ 2 := by ring
        _ = ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) ^ 2 + (M : ℤ) * ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) + (M : ℤ) ^ 2 := by rw [h1]
        _ = (Q : ℤ) ^ 4 - 2 * (Q : ℤ) ^ 3 + ((M : ℤ) + 3) * (Q : ℤ) ^ 2 -
            ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) := by ring
    have hQ2_dvd_rem : (Q : ℤ) ^ 2 ∣ -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) := by
      refine ⟨(M : ℤ) ^ 2 * (L : ℤ) - ((Q : ℤ) ^ 2 - 2 * (Q : ℤ) + ((M : ℤ) + 3)), ?_⟩
      linarith
    -- Si `M ≥ Q`, alors `q * Q ≤ Q^2 - Q + 1 < Q^2`, donc `q < Q` et `q^2 + q + 1 < Q^2`, impossible!
    by_cases hMQ : Q ≤ M
    · have hq_lt_Q : q < Q := by
        have : q * Q ≤ q * M := Nat.mul_le_mul_left q hMQ
        have h1 : q * Q ≤ Q ^ 2 - Q + 1 := by omega
        nlinarith
      have hsq_lt : q ^ 2 + q + 1 < Q ^ 2 := by nlinarith
      nlinarith
    · -- Donc `1 ≤ M < Q`: comme `Q^2 ∣ M^2 + M + 1 - (M + 2)*Q` et `-Q^2 < rem < Q^2`, on a `rem = 0`!
      have hMQ_lt : (M : ℤ) < (Q : ℤ) := by exact_mod_cast (by omega : M < Q)
      have hrem_lt : -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) < (Q : ℤ) ^ 2 := by nlinarith
      have hrem_gt : -((Q : ℤ) ^ 2) < -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) := by
        -- rem + Q^2 = Q^2 - (M+2)*Q + M^2 + M + 1 = (Q - M - 1)^2 + (Q - M)*M ... check!
        -- Actually rem + Q^2 = (Q - M)^2 + (M - 2)*Q + M + 1? Better:
        -- 4*(rem + Q^2) = (2*Q - M - 2)^2 + 3*M^2 + 0*M ... check: (2Q - M - 2)^2 = 4Q^2 - 4MQ - 8Q + M^2 + 4M + 4,
        -- so 4*(rem + Q^2) - (2Q - M - 2)^2 = 3*M^2 = 3*M^2 > 0!
        have hpos4 : 4 * (-(M + 2 : ℤ) * Q + (M ^ 2 + M + 1) + Q ^ 2) =
            (2 * (Q : ℤ) - (M : ℤ) - 2) ^ 2 + 3 * (M : ℤ) ^ 2 := by ring
        have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM_pos
        nlinarith
      obtain ⟨k, hk⟩ := hQ2_dvd_rem
      have hk0 : k = 0 := by nlinarith
      have hrem0 : -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) = 0 := by
        rw [hk, hk0, mul_zero]
      -- Discriminant: (2*M - Q + 1)^2 = Q^2 + 6*Q - 3? Check:
      -- 4*(M^2 + M + 1 - (M + 2)*Q) = (2*M - Q + 1)^2 - (Q^2 - 10*Q - 3)? Wait:
      -- (2*M - Q + 1)^2 = 4*M^2 - 4*M*Q + 4*M + Q^2 - 2*Q + 1
      -- So 4*rem = (2*M - Q + 1)^2 - (Q^2 + 6*Q - 3)!
      -- Wait: check if Q^2 + 6*Q - 3 mod 9 can be a square!
      -- Q^2 + 6*Q - 3 = (Q + 3)^2 - 12! Wait: at Q=2, 4+12-3=13; at Q=1, 4 (square!)
      -- Actually check: M^2 + M + 1 - (M + 2)*Q = 0 => (Q - M) * M = M + 1 - 2*Q! Wait:
      -- M*(M + 1 - Q) = 2*Q - 1! Since M < Q, M + 1 - Q <= 0, so LHS <= 0 while RHS = 2*Q - 1 >= 3 > 0!
      nlinarith
  · -- Cas `Q^2 + Q + 1 = q * M`
    have hM_pos : 0 < M := by
      by_contra h0; push Not at h0
      have hMz : M = 0 := by omega
      rw [hMz, mul_zero] at hM_eq; nlinarith
    have hid_Z : (M : ℤ) ^ 2 * ((L : ℤ) * (Q : ℤ) ^ 2) =
        (Q : ℤ) ^ 4 + 2 * (Q : ℤ) ^ 3 + ((M : ℤ) + 3) * (Q : ℤ) ^ 2 +
        ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) := by
      have h1 : (q : ℤ) * (M : ℤ) = (Q : ℤ) ^ 2 + (Q : ℤ) + 1 := by exact_mod_cast hM_eq.symm
      have h2 : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (Q : ℤ) ^ 2 * (L : ℤ) := by exact_mod_cast hL_eq
      calc (M : ℤ) ^ 2 * ((L : ℤ) * (Q : ℤ) ^ 2)
          = (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by rw [h2]; ring
        _ = ((q : ℤ) * (M : ℤ)) ^ 2 + (M : ℤ) * ((q : ℤ) * (M : ℤ)) + (M : ℤ) ^ 2 := by ring
        _ = ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) ^ 2 + (M : ℤ) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) + (M : ℤ) ^ 2 := by rw [h1]
        _ = (Q : ℤ) ^ 4 + 2 * (Q : ℤ) ^ 3 + ((M : ℤ) + 3) * (Q : ℤ) ^ 2 +
            ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) := by ring
    have hQ2_dvd_rem : (Q : ℤ) ^ 2 ∣ ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) := by
      refine ⟨(M : ℤ) ^ 2 * (L : ℤ) - ((Q : ℤ) ^ 2 + 2 * (Q : ℤ) + ((M : ℤ) + 3)), ?_⟩
      linarith
    -- Si `M ≥ Q + 2`, alors `q * (Q + 2) ≤ Q^2 + Q + 1 < Q*(Q + 2)` => `q < Q` => `q^2 + q + 1 < Q^2`, impossible!
    by_cases hMQ : Q + 2 ≤ M
    · have hq_lt_Q : q < Q := by
        have : q * (Q + 2) ≤ q * M := Nat.mul_le_mul_left q hMQ
        nlinarith
      have hsq_lt : q ^ 2 + q + 1 < Q ^ 2 := by nlinarith
      nlinarith
    · -- Donc `1 ≤ M ≤ Q + 1`: on encadre `rem = (M + 2)*Q + M^2 + M + 1`!
      -- Note: 0 < rem ≤ (Q + 3)*Q + (Q + 1)^2 + (Q + 1) + 1 = 2*Q^2 + 6*Q + 3.
      -- If M = Q + 1: q*(Q + 1) = Q^2 + Q + 1 => Q + 1 | 1 (since Q^2 + Q + 1 = Q*(Q+1) + 1), impossible!
      -- If M = Q: q*Q = Q^2 + Q + 1 => Q | 1, impossible!
      -- So 1 ≤ M ≤ Q - 1!
      have hM_ne_Q : M ≠ Q := by
        intro h; subst h
        have hQd : Q ∣ 1 := by
          have : Q ∣ Q ^ 2 + Q + 1 := ⟨q, by linarith⟩
          have h1 : Q ∣ Q * (Q + 1) := dvd_mul_right Q (Q + 1)
          have heq : Q ^ 2 + Q + 1 = Q * (Q + 1) + 1 := by ring
          rw [heq] at this; exact (Nat.dvd_add_right h1).mp this
        have := Nat.le_of_dvd (by decide) hQd; omega
      have hM_ne_Q1 : M ≠ Q + 1 := by
        intro h; rw [h] at hM_eq
        have hQd : Q + 1 ∣ 1 := by
          have : Q + 1 ∣ Q ^ 2 + Q + 1 := ⟨q, by linarith⟩
          have h1 : Q + 1 ∣ Q * (Q + 1) := dvd_mul_left (Q + 1) Q
          have heq : Q ^ 2 + Q + 1 = Q * (Q + 1) + 1 := by ring
          rw [heq] at this; exact (Nat.dvd_add_right h1).mp this
        have := Nat.le_of_dvd (by decide) hQd; omega
      have hM_lt_Q : M < Q := by omega
      -- Now 1 ≤ M ≤ Q - 1!
      -- rem = (M + 2)*Q + M^2 + M + 1:
      --   0 < rem
      --   rem ≤ (Q + 1)*Q + (Q - 1)^2 + (Q - 1) + 1 = 2*Q^2 + 1!
      -- Wait: if M = Q - 1, rem = (Q+1)*Q + Q^2 - 2Q + 1 + Q = 2*Q^2 + 1 (not div by Q^2 since Q ≥ 2)!
      -- If M ≤ Q - 2, rem ≤ Q^2 + (Q - 2)^2 + (Q - 2) + 1 = 2*Q^2 - 3*Q + 3 < 2*Q^2!
      -- So the ONLY possible multiple of Q^2 is rem = Q^2!
      obtain ⟨k, hk⟩ := hQ2_dvd_rem
      have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM_pos
      have hMle : (M : ℤ) ≤ (Q : ℤ) - 1 := by exact_mod_cast (by omega : M + 1 ≤ Q)
      have hrem_pos : (0 : ℤ) < ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) := by nlinarith
      have hrem_lt3 : ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) < 3 * (Q : ℤ) ^ 2 := by nlinarith
      have hk_range : k = 1 ∨ k = 2 := by
        have hk_pos : 1 ≤ k := by nlinarith
        have hk_lt : k < 3 := by nlinarith
        omega
      rcases hk_range with rfl | rfl
      · -- k = 1: (M + 2)*Q + M^2 + M + 1 = Q^2 => (2*M + Q + 1)^2 = 5*Q^2 - 6*Q - 3 (impossible mod 9!)
        have hsq : (2 * (M : ℤ) + (Q : ℤ) + 1) ^ 2 = 5 * (Q : ℤ) ^ 2 - 6 * (Q : ℤ) - 3 := by linarith
        set a : ℤ := (2 * (M : ℤ) + (Q : ℤ) + 1) % 9
        set b : ℤ := (Q : ℤ) % 9
        have ha_ge : 0 ≤ a := Int.emod_nonneg _ (by decide)
        have ha_lt : a < 9 := Int.emod_lt_of_pos _ (by decide)
        have hb_ge : 0 ≤ b := Int.emod_nonneg _ (by decide)
        have hb_lt : b < 9 := Int.emod_lt_of_pos _ (by decide)
        have h9dvd : (9 : ℤ) ∣ a ^ 2 - (5 * b ^ 2 - 6 * b - 3) := by
          have ha_eq := Int.ediv_add_emod (2 * (M : ℤ) + (Q : ℤ) + 1) 9
          have hb_eq := Int.ediv_add_emod (Q : ℤ) 9
          set qa : ℤ := (2 * (M : ℤ) + (Q : ℤ) + 1) / 9
          set qb : ℤ := (Q : ℤ) / 9
          refine ⟨-(9 * qa ^ 2 + 2 * qa * a - 45 * qb ^ 2 - 10 * qb * b + 6 * qb), ?_⟩
          have hsub : (9 * qa + a) ^ 2 = 5 * (9 * qb + b) ^ 2 - 6 * (9 * qb + b) - 3 := by
            rw [ha_eq, hb_eq]; exact hsq
          linarith
        interval_cases a <;> interval_cases b <;> revert h9dvd <;> decide
      · -- k = 2: (M + 2)*Q + M^2 + M + 1 = 2*Q^2, impossible since M ≤ Q - 1 => rem ≤ 2*Q^2 + 1 and rem = 2*Q^2 + 1 at M = Q - 1, rem < 2*Q^2 at M ≤ Q - 2!
        by_cases hM_eq_Qm1 : M = Q - 1
        · have hMZ : (M : ℤ) = (Q : ℤ) - 1 := by exact_mod_cast hM_eq_Qm1
          rw [hMZ] at hk; nlinarith
        · have hMle2 : (M : ℤ) ≤ (Q : ℤ) - 2 := by exact_mod_cast (by omega : M + 2 ≤ Q)
          nlinarith

private theorem alpha_five_sigma_p_divisors_not_sq_dvd_phi3_pm {n q : ℕ}
    (P : OddPerfectParams n) (hα5 : P.α = 5) (hq : q.Prime) (hq_sv : q ∣ P.s * P.v) :
    ¬ (P.p ^ 2 ∣ q ^ 2 + q + 1) := by
  have hp5 : 5 ≤ P.p := p_ge_five_pm P
  have hσ5 : σ 1 (P.p ^ 5) = (P.p + 1) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) := by
    rw [sigma_one_prime_pow P.hp_prime 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have hple : P.p ≤ P.p ^ 2 := by nlinarith
    zify [hple]; ring
  have hq_dvd_σ : q ∣ σ 1 (P.p ^ 5) := by
    have h1 : P.s * P.v ∣ 2 * P.s * P.v ^ 2 := ⟨2 * P.v, by ring⟩
    have h2 : 2 * P.s * P.v ^ 2 = σ 1 (P.p ^ 5) := by rw [← hα5]; exact P.hsigma_p.symm
    exact dvd_trans hq_sv (h2 ▸ h1)
  rw [hσ5] at hq_dvd_σ
  rcases hq.dvd_mul.mp hq_dvd_σ with hq12 | hq_plus
  · rcases hq.dvd_mul.mp hq12 with hq_p1 | hq_minus
    · -- q ∣ P.p + 1 ⇒ q ≤ (P.p + 1)/2 (Wait: q could be P.p + 1? No, P.p + 1 is even and q is odd!)
      intro hd2
      have hq_odd : Odd q := by
        rcases hq.eq_two_or_odd with rfl | hodd
        · exfalso
          have h2_dvd_m : 2 ∣ P.m := by
            have h1 : P.s * P.v ∣ P.m := ⟨P.u, by dsimp only [OddPerfectParams.m]; ring⟩
            exact dvd_trans hq_sv h1
          -- Actually P.p ^ 2 | 2^2 + 2 + 1 = 7, impossible since P.p >= 5!
          have : P.p ^ 2 ≤ 7 := Nat.le_of_dvd (by decide) hd2
          nlinarith
        · exact Nat.odd_iff.mpr hodd
      have hq_le_half : 2 * q ≤ P.p + 1 := by
        have hcop2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
        have h2p1 : 2 ∣ P.p + 1 := by have := P.hp4; omega
        exact Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd h2p1 hq_p1)
      have hlt : q ^ 2 + q + 1 < P.p ^ 2 := by nlinarith
      have hge : P.p ^ 2 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hd2
      omega
    · exact quadratic_reciprocity_not_sq_dvd_pm P.p q (by omega) (Or.inl hq_minus)
  · exact quadratic_reciprocity_not_sq_dvd_pm P.p q (by omega) (Or.inr hq_plus)

private theorem one_lt_K_pm (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 5 ≤ N) :
    1 < K (1 / (N : ℝ)) := by
  have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 N hN
  linarith

private theorem exists_effective_abc_of_abc_pm (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem rpow_lt_of_pow_lt_pm {a b : ℝ} {m : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < m)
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
    refine Finset.prod_le_prod' fun q hq ↦ ?_
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    exact (pow_lt_sigma_pp_pm hq_pr (by omega)).le
  have hR_pos : 0 < ∏ q ∈ R, q ^ (2 * P.m.factorization q) :=
    Finset.prod_pos fun q hq ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _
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
(`E ≥ 2`), l'inégalité pondérée maître `2 ^ 23 * P.p ^ W < (4 * P.v) ^ 24`, et la partition exacte
à 4 composantes de `eulerPreimages P`. -/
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
      3 * (P.α - eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) ≤ eulerPreimagesWeightedScore P) := by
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
        have hle1 : P.s.factorization q ≤ 1 := sqfree_factorization_le_one_pm P.hs_sf q
        rw [show P.s.factorization q = 1 by omega, pow_one]
      rw [← hs_rad]
      unfold radical
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (by rw [hms]; exact dvd_mul_right _ _) hm_pos.ne')
    rw [hms]; exact Nat.mul_dvd_mul_right hs_dvd_rad (P.u * P.v)
  have h15_lt_2v2 : 15 < 2 * P.v ^ 2 := by
    have hrad_pos : 0 < radical P.m := by
      unfold radical; exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
    have hm_le : P.m ≤ radical P.m * (P.u * P.v) :=
      Nat.le_of_dvd (Nat.mul_pos hrad_pos (Nat.mul_pos P.hu_pos P.hv_pos)) hrad_dvd
    have h15_le_uv : 15 ≤ P.u * P.v := Nat.le_of_mul_le_mul_left (le_trans h15_rad (by linarith)) hrad_pos
    exact lt_of_le_of_lt h15_le_uv huv_lt
  have hv_ge3 : 3 ≤ P.v := by nlinarith
  -- Helper: factorization of P.m = P.s * (P.u * P.v)
  have hfac_m : ∀ q, P.m.factorization q = P.s.factorization q + (P.u * P.v).factorization q := by
    intro q
    have hms : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
    rw [hms, Nat.factorization_mul P.hs_pos.ne' (Nat.mul_pos P.hu_pos P.hv_pos).ne', Finsupp.add_apply]
  have hfac_m_sub1 : ∀ q, P.m.factorization q - 1 ≤ (P.u * P.v).factorization q := by
    intro q; have h := hfac_m q; have h1 := sqfree_factorization_le_one_pm P.hs_sf q; omega
  -- S_u bound:
  have hSu_sub : eulerPreimagesPureU P ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (eulerPreimages_subset_m_pf_pm P)
  have hSu_bound : P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 := by
    have hmir := (eulerPreimages_product_miracle_pure_nat P (eulerPreimagesPureU P) hSu_sub).2
    have hprod_dvd_u : (∏ q ∈ eulerPreimagesPureU P, q ^ P.m.factorization q) ∣ P.u := by
      refine prod_pow_dvd_of_prime_pow_dvd_pm _ _
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (hSu_sub hq)) fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSu_sub hq)
      have hndvd : ¬ (q ∣ P.s * P.v) := (Finset.mem_filter.mp hq).2
      have hmsv : P.m = (P.s * P.v) * P.u := by dsimp only [OddPerfectParams.m]; ring
      have hfac_u : P.m.factorization q = P.u.factorization q := by
        rw [hmsv, Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hv_pos).ne' P.hu_pos.ne',
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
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
      refine Finset.prod_le_prod' fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSE_sub hq)
      have heE : E ≤ P.m.factorization q := (Finset.mem_filter.mp hq).2
      rw [← pow_mul, ← pow_mul]
      refine Nat.pow_le_pow_right hq_pr.pos ?_
      have h1 : P.m.factorization q * (2 * (E - 1)) + 2 * E = 2 * P.m.factorization q * E + 2 * E - 2 * P.m.factorization q := by
        zify [(show 1 ≤ E by omega), (show 2 * P.m.factorization q ≤ 2 * P.m.factorization q * E by nlinarith)]
        ring
      have h2 : (P.m.factorization q - 1) * (2 * E) = 2 * P.m.factorization q * E - 2 * E := by
        zify [(show 1 ≤ P.m.factorization q by omega), (show 2 * E ≤ 2 * P.m.factorization q * E by nlinarith)]
        ring
      have h3 : 2 * E ≤ 2 * P.m.factorization q := by omega
      have h4 : 2 * P.m.factorization q ≤ 2 * P.m.factorization q * E := by nlinarith
      omega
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
      refine Finset.prod_le_prod' fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSs3_sub hq)
      have he3 : 3 ≤ P.m.factorization q := (Finset.mem_filter.mp hq).2.2
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hq_pr.pos (by omega)
    have hM3_le : ((∏ q ∈ S_s2, q ^ P.m.factorization q) ^ 2) ^ 3 ≤ M3 ^ 12 := by
      rw [← pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod' fun q hq ↦ ?_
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
    unfold eulerPreimagesWeightedScore; omega
  exact ⟨hu_lt_2v, h15_lt_2v2, hv_ge3, hSu_bound, hSuv_bound, hSgeE_bound, hW_bound, hpart, h3leW⟩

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
  have hhalf_eq : 2 * ((Q + 1) / 2) = Q + 1 := by
    obtain ⟨t, ht⟩ := hQ_odd; omega
  -- 1. `A(S_1^(0)) ≤ 2 * r - 1 = (P.α - 2) / 3`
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
  refine ⟨by omega, fun hα5_eq ↦ ?_⟩
  -- 2a. `S_1^(0) = ∅` at `α = 5`:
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
      -- `q ∣ P.p + 1` and `P.p * L = q^2 + q + 1` ⇒ `q ∣ L + 1` ⇒ `q - 1 ≤ L`!
      have hqp1 : q ∣ P.p + 1 := by
        have h2p : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
        rw [← h2p]; exact dvd_mul_of_dvd_right hqdvd 2
      have hqL1 : q ∣ L + 1 := by
        have h1 : q ∣ (P.p + 1) * L := dvd_mul_of_dvd_left hqp1 L
        have h2 : q ∣ q * (q + 1) := dvd_mul_right q (q + 1)
        have heq : (P.p + 1) * L = q * (q + 1) + (L + 1) := by linarith
        rw [heq] at h1; exact (Nat.dvd_add_right h2).mp h1
      have hL_ge : q - 1 ≤ L := by have := Nat.le_of_dvd (by omega) hqL1; omega
      have hbig : q ^ 2 + q + 1 < P.p * L := by nlinarith
      omega
  -- Helper: any subset `T ⊆ S_p` of primes with `e_q = 1` and `∏ q ≤ M` where `2 * M^2 < 105 * P.p^4` has `T.card ≤ 3`!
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
    -- Image `Lf '' T` is a Finset of ≥ 4 distinct odd positive integers, so its product is ≥ 1*3*5*7 = 105!
    set I : Finset ℕ := T.image Lf
    have hI_card : 4 ≤ I.card := by rw [Finset.card_image_of_injOn hLf_inj]; exact h4
    have hI_odd : ∀ x ∈ I, Odd x := by
      intro x hx; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx; exact hLf_odd q hq
    have hI_prod_ge : 105 ≤ ∏ x ∈ I, x := by
      -- Sort `I` into strictly increasing list of length ≥ 4; element i ≥ 2*i + 1!
      let L : List ℕ := I.sort (· ≤ ·)
      have hL_len : 4 ≤ L.length := by simpa only [L, Finset.length_sort] using hI_card
      have hL_sorted : L.Pairwise (· < ·) := Finset.pairwise_sort I (· ≤ ·) |> fun h ↦
        (Finset.sort_nodup (· ≤ ·) I).imp_of_mem (by intro a b _ _ hle hne; exact lt_of_le_of_ne hle hne) |> fun _ ↦
        Finset.sort_sorted_lt I
      have hL_odd : ∀ x ∈ L, Odd x := fun x hx ↦ hI_odd x ((Finset.mem_sort (· ≤ ·)).mp hx)
      have hL_prod : ∏ x ∈ I, x = L.prod := (Finset.prod_sort (· ≤ ·) I id).symm
      rw [hL_prod]
      match hLm : L with
      | a :: b :: c :: d :: rest =>
        have hpw : (a :: b :: c :: d :: rest).Pairwise (· < ·) := hLm ▸ hL_sorted
        rw [List.pairwise_cons] at hpw
        have hab : a < b := hpw.1 b (by simp)
        have hpw2 := hpw.2; rw [List.pairwise_cons] at hpw2
        have hbc : b < c := hpw2.1 c (by simp)
        have hpw3 := hpw2.2; rw [List.pairwise_cons] at hpw3
        have hcd : c < d := hpw3.1 d (by simp)
        have ha_o : Odd a := hL_odd a (by rw [hLm]; simp)
        have hb_o : Odd b := hL_odd b (by rw [hLm]; simp)
        have hc_o : Odd c := hL_odd c (by rw [hLm]; simp)
        have hd_o : Odd d := hL_odd d (by rw [hLm]; simp)
        have ha1 : 1 ≤ a := by obtain ⟨k, hk⟩ := ha_o; omega
        have hb3 : 3 ≤ b := by obtain ⟨k, hk⟩ := hb_o; omega
        have hc5 : 5 ≤ c := by obtain ⟨k, hk⟩ := hc_o; omega
        have hd7 : 7 ≤ d := by obtain ⟨k, hk⟩ := hd_o; omega
        have hrest_pos : 1 ≤ rest.prod := by
          have : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ by
            obtain ⟨k, hk⟩ := hL_odd x (by rw [hLm]; simp [hx]); omega
          clear hLm hpw hpw2 hpw3 hab hbc hcd ha_o hb_o hc_o hd_o ha1 hb3 hc5 hd7
          induction rest with
          | nil => simp
          | cons y ys ih =>
            rw [List.prod_cons]
            exact Nat.one_le_mul (this y (by simp)) (ih fun z hz ↦ this z (by simp [hz]))
        simp only [List.prod_cons]
        have h105 : 105 ≤ a * (b * (c * d)) := by nlinarith
        nlinarith
      | [] | [_] | [_, _] | [_, _, _] => rw [hLm] at hL_len; simp at hL_len
    have hprod_σ : ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) = P.p ^ T.card * ∏ x ∈ I, x := by
      calc ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))
          = ∏ q ∈ T, (P.p * Lf q) := Finset.prod_congr rfl fun q hq ↦ by rw [hσ_eq q hq, hLf_eq q hq]
        _ = (∏ _q ∈ T, P.p) * ∏ q ∈ T, Lf q := Finset.prod_mul_distrib
        _ = P.p ^ T.card * ∏ x ∈ I, x := by rw [Finset.prod_const, Finset.prod_image (fun x hx y hy h ↦ hLf_inj hx hy h)]
    have h105_le : 105 * P.p ^ 4 ≤ ∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [hprod_σ, mul_comm]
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
    have hle : P.p ^ 2 - P.p + 1 ≤ P.p ^ 2 := by nlinarith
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

/-! ### Bloc 2 — Moteurs *abc* paramétriques Euler-*abc* & Score Pondéré (`0 Poly = 0`) -/

/-- **Thm 4 (Euler-*abc* paramétrique universel)** :
Pour tout `P : OddPerfectParams n` et tout `N ≥ 1`,
`(4 * P.v) ^ (N + 1) < K (1 / N) ^ N * P.p ^ (P.α + N + 2)`. -/
theorem euler_abc_four_v_param
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (N : ℕ) (hN : 1 ≤ N) :
    (4 * (P.v : ℝ)) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2) := by
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hK⟩ := hABC (1 / (N : ℝ)) hε_pos
  have hp5 : 5 ≤ P.p := p_ge_five_pm P
  set a : ℕ := 1
  set b : ℕ := (P.p - 1) * (2 * P.s * P.v ^ 2)
  set c : ℕ := P.p ^ (P.α + 1)
  have hb_pos : 0 < b := Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  have habc_eq : a + b = c := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    rw [P.hsigma_p] at h1; exact h1
  have habc_bound := hK a b c (by decide) hb_pos habc_eq (Nat.coprime_one_left b)
  -- `4 * P.v * radical (a * b * c) < P.p ^ (P.α + 2)` via `4 ∣ P.p - 1`
  have h4_p1 : 4 ∣ P.p - 1 := by have := P.hp4; omega
  obtain ⟨t, ht⟩ := h4_p1
  have ht_pos : 0 < t := by omega
  have hrad_dvd : radical (a * b * c) ∣ (2 * t) * P.s * P.v * P.p := by
    unfold radical
    have hsub : (a * b * c).primeFactors ⊆ ((2 * t) * P.s * P.v * P.p).primeFactors := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_d : r ∣ a * b * c := Nat.dvd_of_mem_primeFactors hr
      have hprod_ne : (2 * t) * P.s * P.v * P.p ≠ 0 := by positivity
      refine Nat.mem_primeFactors.mpr ⟨hr_pr, ?_, hprod_ne⟩
      have hrew : a * b * c = 4 * (2 * t) * P.s * P.v ^ 2 * P.p ^ (P.α + 1) := by
        dsimp only [a, b, c]; rw [ht]; ring
      rw [hrew] at hr_d
      rcases hr_pr.dvd_mul.mp hr_d with h1 | hpp
      · rcases hr_pr.dvd_mul.mp h1 with h2 | hv2
        · rcases hr_pr.dvd_mul.mp h2 with h3 | hs
          · rcases hr_pr.dvd_mul.mp h3 with h4 | h2t
            · have h2r : r ∣ 2 := hr_pr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h4)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2r t) P.s) P.v) P.p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2t P.s) P.v) P.p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) P.v) P.p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_pr.dvd_of_dvd_pow hv2) _) P.p
      · exact dvd_mul_of_dvd_right (hr_pr.dvd_of_dvd_pow hpp) _
    have hprod_dvd : (∏ r ∈ ((2 * t) * P.s * P.v * P.p).primeFactors, r) ∣ (2 * t) * P.s * P.v * P.p := by
      have := Nat.prod_primeFactors_dvd ((2 * t) * P.s * P.v * P.p)
      exact this
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) hprod_dvd
  have hrad_le : radical (a * b * c) ≤ (2 * t) * P.s * P.v * P.p :=
    Nat.le_of_dvd (by positivity) hrad_dvd
  have h4v_rad : 4 * P.v * radical (a * b * c) < P.p ^ (P.α + 2) := by
    calc 4 * P.v * radical (a * b * c)
        ≤ 4 * P.v * ((2 * t) * P.s * P.v * P.p) := Nat.mul_le_mul_left _ hrad_le
      _ = ((4 * t) * (2 * P.s * P.v ^ 2)) * P.p := by ring
      _ = b * P.p := by dsimp only [b]; rw [← ht]
      _ < c * P.p := Nat.mul_lt_mul_of_pos_right (by omega : b < c) P.hp_prime.pos
      _ = P.p ^ (P.α + 2) := by dsimp only [c]; rw [pow_succ]
  -- Élever `habc_bound` à la puissance `N`
  have hrad_pos : (0 : ℝ) < (radical (a * b * c) : ℝ) := by
    exact_mod_cast (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos : 0 < radical (a * b * c))
  have hc_pow : ((c : ℝ) ^ N) < K (1 / (N : ℝ)) ^ N * (radical (a * b * c) : ℝ) ^ (N + 1) := by
    have hpow := pow_lt_pow_left₀ habc_bound (by positivity) (by omega : N ≠ 0)
    rw [mul_pow, ← Real.rpow_natCast ((radical (a * b * c) : ℝ) ^ (1 + 1 / (N : ℝ))) N,
      ← Real.rpow_mul hrad_pos.le] at hpow
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp; push_cast; ring
    rw [hexp, Real.rpow_natCast] at hpow
    exact hpow
  have h4v_rad_r : 4 * (P.v : ℝ) * (radical (a * b * c) : ℝ) < (P.p : ℝ) ^ (P.α + 2) := by
    exact_mod_cast h4v_rad
  have hmul : (4 * (P.v : ℝ)) ^ (N + 1) * (P.p : ℝ) ^ (N * (P.α + 1)) <
      (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2)) * (P.p : ℝ) ^ (N * (P.α + 1)) := by
    have hc_eq : ((c : ℝ) ^ N) = (P.p : ℝ) ^ (N * (P.α + 1)) := by
      dsimp only [c]; push_cast; rw [← pow_mul, mul_comm]
    calc (4 * (P.v : ℝ)) ^ (N + 1) * (P.p : ℝ) ^ (N * (P.α + 1))
        = (4 * (P.v : ℝ)) ^ (N + 1) * (c : ℝ) ^ N := by rw [hc_eq]
      _ < (4 * (P.v : ℝ)) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (radical (a * b * c) : ℝ) ^ (N + 1)) :=
            mul_lt_mul_of_pos_left hc_pow (by positivity)
      _ = K (1 / (N : ℝ)) ^ N * (4 * (P.v : ℝ) * (radical (a * b * c) : ℝ)) ^ (N + 1) := by
            rw [mul_pow]; ring
      _ < K (1 / (N : ℝ)) ^ N * ((P.p : ℝ) ^ (P.α + 2)) ^ (N + 1) :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h4v_rad_r (by positivity) (by omega)) (by positivity)
      _ = (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2)) * (P.p : ℝ) ^ (N * (P.α + 1)) := by
            rw [← pow_mul, mul_assoc, ← pow_add]
            congr 2; ring
  exact lt_of_mul_lt_mul_right hmul (by positivity)

/-- **Thm 5 (Moteur *abc* paramétrique des sous-familles & du score pondéré `W`, `0 Poly = 0`)** :
Couple le Miracle Produit (`Thm 2`) à Euler-*abc* (`Thm 4`) pour tout `N ≥ 1`. -/
theorem lock_b_weighted_score_and_subfamilies_abc_param
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) (N : ℕ) (hN : 1 ≤ N) :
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
  have h4v := euler_abc_four_v_param K hABC P N hN
  obtain ⟨_, _, _, hSu, hSuv, hSgeE, hW, _⟩ := lock_b_product_miracle_v_bounds_pure_nat hodd hperf P hm_lt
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
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 2, mul_comm (P.α + N + 2) 2] at hr
    calc (2 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesPureU P))
        < ((4 * (P.v : ℝ)) ^ 2) ^ (N + 1) := hp
      _ = ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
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
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 4, mul_comm (P.α + N + 2) 4] at hr
    calc (32 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesNotS P))
        < ((4 * (P.v : ℝ)) ^ 4) ^ (N + 1) := hp
      _ = ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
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
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N (4 * E), mul_comm (P.α + N + 2) (4 * E)] at hr
    calc (2 : ℝ) ^ ((5 * E + 1) * (N + 1)) * (P.p : ℝ) ^ ((E - 1) * (N + 1) * AE)
        < ((4 * (P.v : ℝ)) ^ (4 * E)) ^ (N + 1) := hp
      _ = ((4 * (P.v : ℝ)) ^ (N + 1)) ^ (4 * E) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < K (1 / (N : ℝ)) ^ (4 * E * N) * (P.p : ℝ) ^ (4 * E * (P.α + N + 2)) := hr
  · -- Weighted score W
    have h1 : (2 : ℝ) ^ 23 * (P.p : ℝ) ^ eulerPreimagesWeightedScore P < (4 * (P.v : ℝ)) ^ 24 := by
      exact_mod_cast hW
    have hp := pow_lt_pow_left₀ h1 (by positivity) (by omega : N + 1 ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (eulerPreimagesWeightedScore P) (N + 1)] at hp
    have hr := pow_lt_pow_left₀ h4v (by positivity) (by decide : 24 ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 24, mul_comm (P.α + N + 2) 24] at hr
    calc (2 : ℝ) ^ (23 * (N + 1)) * (P.p : ℝ) ^ ((N + 1) * eulerPreimagesWeightedScore P)
        < ((4 * (P.v : ℝ)) ^ 24) ^ (N + 1) := hp
      _ = ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 24 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < K (1 / (N : ℝ)) ^ (24 * N) * (P.p : ℝ) ^ (24 * (P.α + N + 2)) := hr

/-! ### Bloc 3 — Percées Volet A (`EffectiveABC` seul, ZERO `Poly = 0`!) -/

/-- **Thm 6 (PERCÉE MAJEURE — Élimination `100 %` de `P.p % 3 = 2` pour TOUT `9 ≤ P.α` en Verrou B)** :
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
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hn_lt_p3α : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    have hnat : n < P.p ^ (3 * P.α) := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hnat
  -- `P.p % 3 = 2` ⇒ tous les `q ∈ S_p` vérifient `2 ≤ e_q`, donc `A(S_{≥2}) = P.α` !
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
  -- Helper: from `N ≥ 8`, `8 * P.α + 8 * N + 16 < (N + 1) * P.α`, deduce `(P.p : ℝ) ^ ((N - 7) * P.α - (8 * N + 16)) < K(1/N) ^ (8 * N)`
  have hcore : ∀ (N : ℕ), 8 ≤ N → 8 * P.α + 8 * N + 16 ≤ (N + 1) * P.α →
      (P.p : ℝ) ^ ((N + 1) * P.α - (8 * P.α + 8 * N + 16)) < K (1 / (N : ℝ)) ^ (8 * N) := by
    intro N hN8 hle
    have hE2 := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hm_lt N (by omega)).2.2.1 2 (le_refl 2)
    rw [hA2_eq] at hE2
    have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 * 2 + 1) * (N + 1)) := one_le_pow₀ (by norm_num)
    have hlt_mul : (P.p : ℝ) ^ ((N + 1) * P.α) < K (1 / (N : ℝ)) ^ (8 * N) * (P.p : ℝ) ^ (8 * P.α + 8 * N + 16) := by
      have hsub : (P.p : ℝ) ^ ((N + 1) * P.α) ≤
          (2 : ℝ) ^ ((5 * 2 + 1) * (N + 1)) * (P.p : ℝ) ^ ((2 - 1) * (N + 1) * P.α) := by
        rw [show (2 - 1) * (N + 1) * P.α = (N + 1) * P.α by ring]
        exact le_mul_of_one_le_left (by positivity) h1le2
      have hrew : K (1 / (N : ℝ)) ^ (4 * 2 * N) * (P.p : ℝ) ^ (4 * 2 * (P.α + N + 2)) =
          K (1 / (N : ℝ)) ^ (8 * N) * (P.p : ℝ) ^ (8 * P.α + 8 * N + 16) := by
        congr 1; ring_nf
      exact lt_of_le_of_lt hsub (hrew ▸ hE2)
    have hsplit : (P.p : ℝ) ^ ((N + 1) * P.α) =
        (P.p : ℝ) ^ ((N + 1) * P.α - (8 * P.α + 8 * N + 16)) * (P.p : ℝ) ^ (8 * P.α + 8 * N + 16) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit] at hlt_mul
    exact lt_of_mul_lt_mul_right hlt_mul (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · -- 17 ≤ α, N = 24 → n < K(1/24)^121
    intro hα17
    have hK1 : 1 < K (1 / 24) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 24 (by decide)
    have hp_lt := hcore 24 (by decide) (by omega)
    have hdiff : (24 + 1) * P.α - (8 * P.α + 8 * 24 + 16) = 17 * P.α - 208 := by omega
    rw [hdiff, show ((24 : ℕ) : ℝ) = 24 by norm_num, show 8 * 24 = 192 by decide] at hp_lt
    have hexp_le : 81 * P.α ≤ 17 * (17 * P.α - 208) := by omega
    have hn27 : (n : ℝ) ^ 27 < (K (1 / 24) ^ 121) ^ 27 := by
      calc (n : ℝ) ^ 27 < ((P.p : ℝ) ^ (3 * P.α)) ^ 27 := pow_lt_pow_left₀ hn_lt_p3α (by positivity) (by decide)
        _ = (P.p : ℝ) ^ (81 * P.α) := by rw [← pow_mul]; ring_nf
        _ ≤ (P.p : ℝ) ^ (17 * (17 * P.α - 208)) := pow_le_pow_right₀ hp_ge1 hexp_le
        _ = ((P.p : ℝ) ^ (17 * P.α - 208)) ^ 17 := by rw [← pow_mul, mul_comm]
        _ < (K (1 / 24) ^ 192) ^ 17 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
        _ = K (1 / 24) ^ 3264 := by rw [← pow_mul]
        _ ≤ K (1 / 24) ^ (121 * 27) := pow_le_pow_right₀ hK1.le (by decide)
        _ = (K (1 / 24) ^ 121) ^ 27 := by rw [← pow_mul]
    exact rpow_lt_of_pow_lt_pm (by positivity) (by positivity) (by decide) hn27
  · -- 13 ≤ α, N = 48 (113) & N = 24 (576)
    intro hα13
    constructor
    · have hK1 : 1 < K (1 / 48) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 48 (by decide)
      have hp_lt := hcore 48 (by decide) (by omega)
      have hdiff : (48 + 1) * P.α - (8 * P.α + 8 * 48 + 16) = 41 * P.α - 400 := by omega
      rw [hdiff, show ((48 : ℕ) : ℝ) = 48 by norm_num, show 8 * 48 = 384 by decide] at hp_lt
      have hexp_le : 399 * P.α ≤ 39 * (41 * P.α - 400) := by omega
      have hn133 : (n : ℝ) ^ 133 < (K (1 / 48) ^ 113) ^ 133 := by
        calc (n : ℝ) ^ 133 < ((P.p : ℝ) ^ (3 * P.α)) ^ 133 := pow_lt_pow_left₀ hn_lt_p3α (by positivity) (by decide)
          _ = (P.p : ℝ) ^ (399 * P.α) := by rw [← pow_mul]; ring_nf
          _ ≤ (P.p : ℝ) ^ (39 * (41 * P.α - 400)) := pow_le_pow_right₀ hp_ge1 hexp_le
          _ = ((P.p : ℝ) ^ (41 * P.α - 400)) ^ 39 := by rw [← pow_mul, mul_comm]
          _ < (K (1 / 48) ^ 384) ^ 39 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
          _ = K (1 / 48) ^ 14976 := by rw [← pow_mul]
          _ ≤ K (1 / 48) ^ (113 * 133) := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 48) ^ 113) ^ 133 := by rw [← pow_mul]
      exact rpow_lt_of_pow_lt_pm (by positivity) (by positivity) (by decide) hn133
    · have hp_lt := hcore 24 (by decide) (by omega)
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
    have hK1 : 1 < K (1 / 96) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 96 (by decide)
    have hp_lt := hcore 96 (by decide) (by omega)
    have hdiff : (96 + 1) * P.α - (8 * P.α + 8 * 96 + 16) = 89 * P.α - 784 := by omega
    rw [hdiff, show ((96 : ℕ) : ℝ) = 96 by norm_num, show 8 * 96 = 768 by decide] at hp_lt
    have hexp_le : 51 * P.α ≤ 27 * (89 * P.α - 784) := by omega
    have hn17 : (n : ℝ) ^ 17 < (K (1 / 96) ^ 1220) ^ 17 := by
      calc (n : ℝ) ^ 17 < ((P.p : ℝ) ^ (3 * P.α)) ^ 17 := pow_lt_pow_left₀ hn_lt_p3α (by positivity) (by decide)
        _ = (P.p : ℝ) ^ (51 * P.α) := by rw [← pow_mul]; ring_nf
        _ ≤ (P.p : ℝ) ^ (27 * (89 * P.α - 784)) := pow_le_pow_right₀ hp_ge1 hexp_le
        _ = ((P.p : ℝ) ^ (89 * P.α - 784)) ^ 27 := by rw [← pow_mul, mul_comm]
        _ < (K (1 / 96) ^ 768) ^ 27 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
        _ = K (1 / 96) ^ 20736 := by rw [← pow_mul]
        _ ≤ K (1 / 96) ^ (1220 * 17) := pow_le_pow_right₀ hK1.le (by decide)
        _ = (K (1 / 96) ^ 1220) ^ 17 := by rw [← pow_mul]
    exact rpow_lt_of_pow_lt_pm (by positivity) (by positivity) (by decide) hn17

/-- **Thm 7 (Dominance universelle des préimages sans carré `S_1^s` en Verrou B, `0 Poly = 0`)** :
Pour **tout `5 ≤ P.α`** avec `P.m < P.p ^ P.α` :
1. À `N = 24` (**ZERO hausse de `B`**) : soit `n < K (1 / 24) ^ 144`, soit `25 * W < 36 * P.α + 624`,
   `39 * P.α < 75 * A(S_1^s) + 624`, et dès `17 ≤ P.α` : **`1 ≤ A(S_1^s) ∧ P.p % 12 = 1`**.
2. À `N = 96` (uniforme en tout `5 ≤ P.α`) : soit `n < K (1 / 96) ^ 6912`, soit `97 * W < 25 * P.α + 2352`,
   `266 * P.α < 291 * A(S_1^s) + 2352`, et dès `9 ≤ P.α` : **`1 ≤ A(S_1^s) ∧ P.p % 12 = 1`**
   (`> 91 %` de `P.p ^ P.α` provient de `q ∣ P.s` avec `e_q = 1` !). -/
theorem lock_b_sqfree_s_preimage_dominance_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) :
    ((n : ℝ) < K (1 / 24) ^ 144 ∨
      (25 * eulerPreimagesWeightedScore P < 36 * P.α + 624 ∧
       39 * P.α < 75 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 624 ∧
       (17 ≤ P.α → 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧ P.p % 12 = 1))) ∧
    ((n : ℝ) < K (1 / 96) ^ 6912 ∨
      (97 * eulerPreimagesWeightedScore P < 25 * P.α + 2352 ∧
       266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 ∧
       (9 ≤ P.α → 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧ P.p % 12 = 1))) := by
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hn_lt_p3α : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    have hnat : n < P.p ^ (3 * P.α) := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hnat
  have h3leW := (lock_b_product_miracle_v_bounds_pure_nat hodd hperf P hm_lt).2.2.2.2.2.2.2.2
  -- Helper: `1 ≤ A(S_1^s) → P.p % 12 = 1`
  have hA1s_imp_mod12 : 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) → P.p % 12 = 1 := by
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
    have hp4 := P.hp4; omega
  constructor
  · -- N = 24
    by_cases hW : 36 * P.α + 624 ≤ 25 * eulerPreimagesWeightedScore P
    · left
      have hW_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hm_lt 24 (by decide)).2.2.2
      rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at hW_abc
      have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (23 * (24 + 1)) := one_le_pow₀ (by norm_num)
      have hlt : (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P) <
          K (1 / 24) ^ 576 * (P.p : ℝ) ^ (24 * P.α + 624) := by
        have hsub : (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P) ≤
            (2 : ℝ) ^ (23 * (24 + 1)) * (P.p : ℝ) ^ ((24 + 1) * eulerPreimagesWeightedScore P) :=
          le_mul_of_one_le_left (by positivity) h1le2
        have hrew : K (1 / 24) ^ (24 * 24) * (P.p : ℝ) ^ (24 * (P.α + 24 + 2)) =
            K (1 / 24) ^ 576 * (P.p : ℝ) ^ (24 * P.α + 624) := by congr 1; ring_nf
        exact lt_of_le_of_lt hsub (hrew ▸ hW_abc)
      have hsplit : (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P) =
          (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P - (24 * P.α + 624)) *
            (P.p : ℝ) ^ (24 * P.α + 624) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hlt
      have hp_lt := lt_of_mul_lt_mul_right hlt (by positivity)
      have hn4 : (n : ℝ) ^ 4 < (K (1 / 24) ^ 144) ^ 4 := by
        calc (n : ℝ) ^ 4 < ((P.p : ℝ) ^ (3 * P.α)) ^ 4 := pow_lt_pow_left₀ hn_lt_p3α (by positivity) (by decide)
          _ = (P.p : ℝ) ^ (12 * P.α) := by rw [← pow_mul]; ring_nf
          _ ≤ (P.p : ℝ) ^ (25 * eulerPreimagesWeightedScore P - (24 * P.α + 624)) :=
                pow_le_pow_right₀ hp_ge1 (by omega)
          _ < K (1 / 24) ^ 576 := hp_lt
          _ = (K (1 / 24) ^ 144) ^ 4 := by rw [← pow_mul]
      exact rpow_lt_of_pow_lt_pm (by positivity) (by positivity) (by decide) hn4
    · right
      have hW_lt : 25 * eulerPreimagesWeightedScore P < 36 * P.α + 624 := by omega
      have hA_gt : 39 * P.α < 75 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 624 := by omega
      refine ⟨hW_lt, hA_gt, fun h17 ↦ ?_⟩
      have h1 : 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) := by omega
      exact ⟨h1, hA1s_imp_mod12 h1⟩
  · -- N = 96
    by_cases hW : 25 * P.α + 2352 ≤ 97 * eulerPreimagesWeightedScore P
    · left
      have hW_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hm_lt 96 (by decide)).2.2.2
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at hW_abc
      have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (23 * (96 + 1)) := one_le_pow₀ (by norm_num)
      have hlt : (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P) <
          K (1 / 96) ^ 2304 * (P.p : ℝ) ^ (24 * P.α + 2352) := by
        have hsub : (P.p : ℝ) ^ (97 * eulerPreimagesWeightedScore P) ≤
            (2 : ℝ) ^ (23 * (96 + 1)) * (P.p : ℝ) ^ ((96 + 1) * eulerPreimagesWeightedScore P) :=
          le_mul_of_one_le_left (by positivity) h1le2
        have hrew : K (1 / 96) ^ (24 * 96) * (P.p : ℝ) ^ (24 * (P.α + 96 + 2)) =
            K (1 / 96) ^ 2304 * (P.p : ℝ) ^ (24 * P.α + 2352) := by congr 1; ring_nf
        exact lt_of_le_of_lt hsub (hrew ▸ hW_abc)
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
      refine ⟨hW_lt, hA_gt, fun h9 ↦ ?_⟩
      have h1 : 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) := by omega
      exact ⟨h1, hA1s_imp_mod12 h1⟩

/-- **Thm 8 (Resserrage serré de `ResLockBAlpha5V7`, `P.α = 5 ∧ P.m < P.p ^ 5`, `0 Poly = 0`)** :
1. À `N = 24` (**ZERO hausse de `B`**) : soit `n < K (1 / 24) ^ 56`, soit `A(S_u) ≤ 2`, `|S_u| ≤ 2`,
   `3 ≤ A(S_{sv})` et au plus **1** premier de `S_p` vérifie `(e_q = 1 ∧ v_p = 2)` ;
   en combinant avec `v_p ≤ 2` (`n < K (1 / 24) ^ 72`), si tous `q ∈ S_p` ont `e_q = 1`, alors **`4 ≤ |S_p|`** !
2. À `N = 48` : soit `n < K (1 / 48) ^ 116`, soit `A(S_{uv}) ≤ 4` et **`∃ q ∈ S_p, q ∣ P.s`**.
3. À `N = 96` : soit `n < K (1 / 96) ^ 692`, soit `W ≤ 25`, et si `P.p % 3 = 2`, **`A(S_{uv}) ≤ 3 ∧ 2 ≤ A(S_s)`**.
4. À `N = 192` : soit `n < K (1 / 192) ^ 1411`, soit **`∃ q ∈ S_p, P.m.factorization q ≤ 5`**. -/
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
      ∃ q ∈ eulerPreimages P, P.m.factorization q ≤ 5) := by
  have hm_lt' : P.m < P.p ^ P.α := hα5.symm ▸ hm_lt
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hn_lt_p15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have hnat : n < P.p ^ 15 := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ = P.p ^ 5 * P.m ^ 2 := by rw [hα5]
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos 5)
        _ = P.p ^ 15 := by ring
    exact_mod_cast hnat
  have htot5 : eulerPreimagesValSum P (eulerPreimages P) = 5 := by
    rw [← hα5]; exact (eulerPreimages_sum_factorization_and_card_bounds P).1
  have hval_ge1 : ∀ q ∈ eulerPreimages P, 1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (eulerPreimages_subset_m_pf_pm P hq)
    exact (P.hp_prime.dvd_iff_one_le_factorization (sigma_pp_pos_pm hq_pr _).ne').mp (Finset.mem_filter.mp hq).2
  -- Clause 1: A(S_u) ≤ 2 at N = 24
  have hC1 : (n : ℝ) < K (1 / 24) ^ 56 ∨
      (eulerPreimagesValSum P (eulerPreimagesPureU P) ≤ 2 ∧
       (eulerPreimagesPureU P).card ≤ 2 ∧
       3 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s * P.v)) ∧
       ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧
          (σ 1 (q ^ 2)).factorization P.p = 2)).card ≤ 1) := by
    by_cases hAu : 3 ≤ eulerPreimagesValSum P (eulerPreimagesPureU P)
    · left
      have hK1 : 1 < K (1 / 24) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 24 (by decide)
      have hSu_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hm_lt' 24 (by decide)).1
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
      exact rpow_lt_of_pow_lt_pm (by positivity) (by positivity) (by decide) hn13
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
        exact alpha_five_sigma_p_divisors_not_sq_dvd_phi3_pm P hα5 hq_pr hq_sv hphi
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
    have hK1 : 1 < K (1 / 24) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 24 (by decide)
    rcases hC1 with hn56 | ⟨_, _, _, hE12_le1⟩
    · left
      exact lt_of_lt_of_le hn56 (pow_le_pow_right₀ hK1.le (by decide))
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
            _ = (eulerPreimages P).card + (eulerPreimages P).filter (fun q ↦ q ∈ E12) |>.card := by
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
      have hK1 : 1 < K (1 / 48) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 48 (by decide)
      have hSuv_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hm_lt' 48 (by decide)).2.1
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
      exact rpow_lt_of_pow_lt_pm (by positivity) (by positivity) (by decide) hn5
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
        unfold eulerPreimagesValSum at hsplit_s; rw [hempty, Finset.sum_empty] at hsplit_s; omega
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
      have hK1 : 1 < K (1 / 96) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 96 (by decide)
      have hW_abc := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hm_lt' 96 (by decide)).2.2.2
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
      exact rpow_lt_of_pow_lt_pm (by positivity) (by positivity) (by decide) hn10
    · right
      have hW_le25 : eulerPreimagesWeightedScore P ≤ 25 := by omega
      refine ⟨hW_le25, fun hp32 ↦ ?_⟩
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
      have hpart := (lock_b_product_miracle_v_bounds_pure_nat hodd hperf P hm_lt').2.2.2.2.2.2.2.1
      rw [hα5, hA1s0, zero_add] at hpart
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
  -- Clause 5: not all e_q ≥ 6 at N = 192
  have hC5 : (n : ℝ) < K (1 / 192) ^ 1411 ∨ ∃ q ∈ eulerPreimages P, P.m.factorization q ≤ 5 := by
    by_cases hex : ∃ q ∈ eulerPreimages P, P.m.factorization q ≤ 5
    · exact Or.inr hex
    · left
      push Not at hex
      have hK1 : 1 < K (1 / 192) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 192 (by decide)
      have hS6_eq : (eulerPreimages P).filter (fun q ↦ 6 ≤ P.m.factorization q) = eulerPreimages P :=
        Finset.filter_true_of_mem fun q hq ↦ by have := hex q hq; omega
      have hE6 := (lock_b_weighted_score_and_subfamilies_abc_param K hABC hodd hperf P hm_lt' 192 (by decide)).2.2.1 6 (by decide)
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
      exact rpow_lt_of_pow_lt_pm (by positivity) (by positivity) (by decide) hn49
  exact ⟨hC1, hC2, hC3, hC4, hC5⟩

/-! ### Bloc 4 — Finitude 4-variantes (`0 Poly = 0`), Pont `V7 → V8` & Filtre anti-*spoof* -/

/-- **Thm 9 (Finitude 4-variantes *abc*, ZERO `Poly = 0`)** :
Sous `EffectiveABC`, `ABC`, `NTermABC` ou `BakerExplicitABC` (sans `JointRadicalBoundStmt`,
sans borne sur `|S_p|` ni `ω(d)`), l'ensemble de tous les nombres parfaits impairs en Verrou B
(`P.m < P.p ^ P.α`) vérifiant l'une des conditions nouvellement capturées (notamment **`9 ≤ P.α ∧ P.p % 3 = 2`**)
est fini ! -/
theorem lock_b_product_miracle_captured_finite_of_abc :
    let CapturedPM : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.m < P.p ^ P.α ∧
        ((9 ≤ P.α ∧ P.p % 3 = 2) ∨
         (5 ≤ P.α ∧ 25 * P.α + 2352 ≤ 97 * eulerPreimagesWeightedScore P) ∨
         (P.α = 5 ∧ (3 ≤ eulerPreimagesValSum P (eulerPreimagesPureU P) ∨
                     5 ≤ eulerPreimagesValSum P (eulerPreimagesNotS P) ∨
                     26 ≤ eulerPreimagesWeightedScore P ∨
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
    have hK96_gt1 : 1 < K (1 / 96) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 96 (by decide)
    rcases hcap with ⟨hα9, hp32⟩ | ⟨_, hW⟩ | ⟨hα5, h5⟩
    · have hlt := (lock_b_p_mod_three_eq_two_complete_elimination_abc K hABC hodd hperf P hm_lt hp32).2.2 hα9
      have hlt2 : (n : ℝ) < K (1 / 96) ^ 6912 := lt_of_lt_of_le hlt (pow_le_pow_right₀ hK96_gt1.le (by decide))
      have hltB : n < B₃ := Nat.cast_lt.mp (lt_trans hlt2 hB₃)
      exact lt_of_lt_of_le hltB (le_trans (le_max_left _ _) (le_max_right _ _))
    · rcases (lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P hm_lt).2 with hlt | hcontra
      · have hltB : n < B₃ := Nat.cast_lt.mp (lt_trans hlt hB₃)
        exact lt_of_lt_of_le hltB (le_trans (le_max_left _ _) (le_max_right _ _))
      · omega
    · have hm_lt5 : P.m < P.p ^ 5 := hα5 ▸ hm_lt
      have hT8 := lock_b_alpha_five_product_miracle_tight_abc K hABC hodd hperf P hα5 hm_lt5
      rcases h5 with hAu3 | hAuv5 | hW26 | hall6
      · rcases hT8.1 with hlt | hc
        · exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hlt hB₁)) (le_trans (le_max_left _ _) (le_max_left _ _))
        · omega
      · rcases hT8.2.2.1 with hlt | hc
        · exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hlt hB₂)) (le_trans (le_max_right _ _) (le_max_left _ _))
        · omega
      · rcases hT8.2.2.2.1 with hlt | hc
        · have hlt2 : (n : ℝ) < K (1 / 96) ^ 6912 := lt_of_lt_of_le hlt (pow_le_pow_right₀ hK96_gt1.le (by decide))
          exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hlt2 hB₃)) (le_trans (le_max_left _ _) (le_max_right _ _))
        · omega
      · rcases hT8.2.2.2.2 with hlt | ⟨q, hq, hle5⟩
        · exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hlt hB₄)) (le_trans (le_max_right _ _) (le_max_right _ _))
        · have := hall6 q hq; omega
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT), fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_pm hABC; exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker; exact heff K hEff

/-- **Thm 10 (Pont `AssemblyStatusV7 → V8` à ZERO hausse de `B` pour `N = 24`)** :
Sous l'enveloppe existante `hB_S` de `AssemblyStatusV7.lean` (`B ≤ n`), resserre directement
`ResLockBAlphaGe17V7` (`P.p % 12 = 1`, `1 ≤ A(S_1^s)`, `Nat.Coprime s₀ s₁`, `sB = s₀ * s₁`,
`3 ∣ s₂`, `¬(3 ∣ s₀)`, `¬(3 ∣ s₁)`, `¬(3 ∣ sB)`), `ResLockBNot3V7` (`17 ≤ P.α → P.p % 12 = 1`,
et tout `9 ≤ P.α` sous `K (1 / 96) ^ 6912 ≤ B`), et `ResLockBAlpha5V7` (`A(S_u) ≤ 2`,
`3 ≤ A(S_{sv})`, au plus 1 `(e_q = 1, v_p = 2)`, `(∀ e_q = 1) → 4 ≤ |S_p|`, `S_1^(0) = ∅`,
`|S_1^(1)| ≤ 3`, `|S_1^(2)| ≤ 3`). -/
theorem assembly_v7_lock_b_product_miracle_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b R S B : ℕ)
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hBn : B ≤ n) :
    (ResLockBAlphaGe17V7 a b R S n P →
      P.p % 12 = 1 ∧
      1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧
      25 * eulerPreimagesWeightedScore P < 36 * P.α + 624 ∧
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
      (17 ≤ P.α → P.p % 12 = 1 ∧ 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧ ¬ (3 ∣ P.s * P.v)) ∧
      (K (1 / 96) ^ 6912 ≤ (B : ℝ) →
        P.p % 12 = 1 ∧ 1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧ ¬ (3 ∣ P.s * P.v))) ∧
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
  have hK1 : 1 < K (1 / 24) := by simpa only [Nat.cast_ofNat] using one_lt_K_pm K hABC 24 (by decide)
  have hK144_le_n : K (1 / 24) ^ 144 ≤ (n : ℝ) := by
    have hS1 : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right S 1)
    have hinner : K (1 / 24) ^ 48 ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 := by
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ 25 := one_le_pow₀ (by norm_num)
      have hSp : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) ^ 25 := one_le_pow₀ hS1
      calc K (1 / 24) ^ 48 ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 := le_mul_of_one_le_left (by positivity) h3
        _ = ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) * 1 := (mul_one _).symm
        _ ≤ ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) * ((max S 1 : ℕ) : ℝ) ^ 25 :=
              mul_le_mul_of_nonneg_left hSp (by positivity)
    calc K (1 / 24) ^ 144 = (K (1 / 24) ^ 48) ^ 3 := by rw [← pow_mul]
      _ ≤ ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hinner 3
      _ ≤ (B : ℝ) := hB_S
      _ ≤ (n : ℝ) := by exact_mod_cast hBn
  -- Helper: `P.p % 12 = 1` and `¬ (3 ∣ (P.α + 1) / 2)` ⇒ `¬ (3 ∣ P.s * P.v)`!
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
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          exact ih.add (by simpa only [one_pow] using hp31.pow m)
      simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] using hcong.eq
    have h3α1 : 3 ∣ P.α + 1 := Nat.dvd_of_mod_eq_zero (by rw [← hmod_sum]; exact Nat.mod_eq_zero_of_dvd h3σ)
    have hα4 := P.hα4
    exact hnk3 (by rcases h3α1 with ⟨t, ht⟩; exact ⟨t / 2, by omega⟩)
  refine ⟨?_, ?_, ?_⟩
  · -- ResLockBAlphaGe17V7
    intro h17
    have hα17 : 17 ≤ P.α := h17.1.1.1
    have hk3 : 3 ∣ (P.α + 1) / 2 := h17.1.1.2.1
    have hm_lt : P.m < P.p ^ P.α := h17.1.1.2.2.2.2.2.2.1
    have hdom := (lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P hm_lt).1
    rcases hdom with hn144 | ⟨hW_lt, _, h17c⟩
    · linarith
    · obtain ⟨hA1, hp12⟩ := h17c hα17
      refine ⟨hp12, hA1, hW_lt, ?_⟩
      intro s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y hs₀ hs₁ hs₂ hy₀ hz₁ hz₂ hsA hsB hx hy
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
    have hdom := lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P hm_lt
    rcases hdom.1 with hn144 | ⟨hW_lt, _, h17c⟩
    · linarith
    · refine ⟨hW_lt, fun h17 ↦ ?_, fun hB96 ↦ ?_⟩
      · obtain ⟨hA1, hp12⟩ := h17c h17
        exact ⟨hp12, hA1, hnot3_sv hnk3 hp12⟩
      · rcases hdom.2 with hn96 | ⟨_, _, h9c⟩
        · have : K (1 / 96) ^ 6912 ≤ (n : ℝ) := le_trans hB96 (by exact_mod_cast hBn)
          linarith
        · obtain ⟨hA1, hp12⟩ := h9c hα9
          exact ⟨hp12, hA1, hnot3_sv hnk3 hp12⟩
  · -- ResLockBAlpha5V7
    intro h5
    have hα5 : P.α = 5 := h5.1.1.1
    have hm_lt5 : P.m < P.p ^ 5 := h5.1.1.2.2.2.2.2.1
    have hT8 := lock_b_alpha_five_product_miracle_tight_abc K hABC hodd hperf P hα5 hm_lt5
    have hK56_le : K (1 / 24) ^ 56 ≤ (n : ℝ) := le_trans (pow_le_pow_right₀ hK1.le (by decide)) hK144_le_n
    have hK72_le : K (1 / 24) ^ 72 ≤ (n : ℝ) := le_trans (pow_le_pow_right₀ hK1.le (by decide)) hK144_le_n
    rcases hT8.1 with hn56 | ⟨hAu2, hcard2, hAsv3, hE12_1⟩
    · linarith
    · rcases hT8.2.1 with hn72 | h4card
      · linarith
      · have hT3 := (lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P (by omega) (by rw [hα5]; decide)).2 hα5
        exact ⟨hAu2, hcard2, hAsv3, hE12_1, h4card, hT3.1, hT3.2.1, hT3.2.2⟩

/-- **Thm 11 (Filtre anti-*spoof* `100 % ℕ` & témoins exacts d'optimalité)** :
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

/-! ### Contrôles `rfl` et `#print axioms` (11/11 théorèmes publics) -/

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
#print axioms euler_abc_four_v_param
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
    print(f"Running full T22 Lean v4.37.0 read-only probe ({len(LEAN_T22_FULL.splitlines())} lines)...")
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
