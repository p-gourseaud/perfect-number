#!/usr/bin/env python3
"""
Sprint 36 (Cycle 62) — Track B (`T21` — `LockCEoOneAllKComplete.lean`) :
Sonde Lean `v4.37.0` 100 % LECTURE SEULE (`lake env lean --stdin -DwarningAsError=true`)
compilant de bout en bout (ZÉRO `sorry`, ZÉRO `axiom`, ZÉRO avertissement, `#print axioms` vérifiés !)
TOUTE LA PREUVE de la percée `T21` :
  1. `@[expose] def stdDPoint` & `@[expose] def stdDExtraPoint`
  2. `lock_c_d_joint_radical_keeping_g` (`(g : ℝ) * (B : ℝ) ^ (1 - 3 * η) ≤ 2 * C * q₀ ^ (1 + (2 * e₀ + 1) * η)`)
  3. `lock_c_d_extra_joint_radical_keeping_g` (version `Fin (k + 1)` avec `r ∈ V_out`)
  4. `lock_c_any_k_e0_one_casB_complete_of_joint_radical` (**100 % Cas B pour TOUT `k : ℕ`, TOUT `g ≥ 1`, TOUS `e_j ≥ 1` !**)
  5. `lock_c_any_k_e0_one_complete_of_joint_radical` (**100 % `e₀ = 1` = Cas A (`T17-D`) + Cas B (`T21`), TOUT `k : ℕ` !**)
  6. `lock_c_bounded_omega_d_e0_one_uniform_bound` (enveloppe uniforme `k ≤ K_d`)
  7. `odd_perfect_bounded_omega_d_complete_of_joint_radical` (**FERMETURE 100 % DE `OddPerfect` POUR TOUT `ω(P.index) ≤ K_d` — TOUS `P.α ≥ 1`, TOUS `e₀ ≥ 1`, TOUS `g ≥ 1`, ZÉRO `Poly_plane`, ZÉRO verrou résiduel !**)
  8. `assembly_v7_volet_b_all_k_bridge` (relève `ResLockCOmegaGe3GGt1V7` de `4 ≤ ω(d)` à **`K_d < ω(d)`** pour TOUT `K_d` !)
  9. `descartesSpoof_and_all_k_e0_one_filter` (`100 % ℕ` symbolique anti-`IMP-04`)
Zéro modification de `.lean`, zéro `lake build`.
"""
from __future__ import annotations
import subprocess
import sys
import time

PROBE_T21_FULL = r"""
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoOneDeep
public import Strategy.Proofs.LockCOmegaTwoComplete

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

namespace T21AllKProbe

/-! ### Bloc 0 : Points d'évaluation canoniques `@[expose]` et auxiliaires privés (`_ak`) -/

/-- Point d'évaluation canonique standard `Fin k → ℚ` sur `P.index.primeFactors` (`1 / q_i ^ (2 e_i + 1)`).
Indépendant de `i₀`, `g`, `P.s` et `P.v`. -/
@[expose] def stdDPoint {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ) : Fin k → ℚ :=
  fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))

/-- Point d'évaluation canonique étendu `Fin (k + 1) → ℚ` ajoutant un premier externe
`r ∈ P.m.primeFactors \ P.index.primeFactors` (`1 / r ^ (2 e_r + 1)` en tête). -/
@[expose] def stdDExtraPoint {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ) (r : ℕ) :
    Fin (k + 1) → ℚ :=
  Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * P.m.factorization r + 1))) (stdDPoint P q)

private theorem m_pos_ak {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_ak {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem index_dvd_m_sq_ak {n : ℕ} (P : OddPerfectParams n) : P.index ∣ P.m ^ 2 := by
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  exact ⟨P.s * P.v ^ 2, by ring⟩

private theorem prime_mem_m_of_mem_index_ak {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) (index_dvd_m_sq_ak P))
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_ak P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_ak P).ne').mp hqm⟩

private theorem radical_pos_ak (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_ak {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
        Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem sigma_pp_pos_ak {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem sigma_pp_lt_two_mul_pow_ak {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) < 2 * q ^ a := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq a
  have hq2 := hq.two_le
  have hmul : (q - 1) * σ 1 (q ^ a) < (q - 1) * (2 * q ^ a) := by
    have hL : (q - 1) * σ 1 (q ^ a) = q ^ (a + 1) - 1 := by omega
    rw [hL, pow_succ]
    have hqle : q ≤ 2 * (q - 1) := by omega
    calc
      q ^ a * q - 1 < q ^ a * q := Nat.sub_lt (Nat.mul_pos (pow_pos hq.pos a) hq.pos) Nat.zero_lt_one
      _ ≤ q ^ a * (2 * (q - 1)) := Nat.mul_le_mul_left _ hqle
      _ = (q - 1) * (2 * q ^ a) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem dvd_sigma_lt_two_mul_pow_ak {a qj ej : ℕ} (hqj : qj.Prime)
    (hdvd : a ∣ σ 1 (qj ^ (2 * ej))) : a < 2 * qj ^ (2 * ej) :=
  lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_ak hqj (2 * ej)) hdvd) (sigma_pp_lt_two_mul_pow_ak hqj (2 * ej))

private theorem sigma_pp_dvd_sigma_m_sq_ak {n : ℕ} (P : OddPerfectParams n) {r : ℕ}
    (hr : r ∈ P.m.primeFactors) :
    σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.p ^ P.α * P.index := by
  have hm_ne : P.m ≠ 0 := (m_pos_ak P).ne'
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  set a := 2 * P.m.factorization r
  have hfact : (P.m ^ 2).factorization r = a := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hdvd : r ^ a ∣ P.m ^ 2 := by rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) r
  set rest := P.m ^ 2 / r ^ a
  have hsplit : P.m ^ 2 = r ^ a * rest := (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime (r ^ a) rest := by
    refine Nat.Coprime.pow_left a ?_
    rw [hrp.coprime_iff_not_dvd]
    intro hr_rest
    have hpow1 : r ^ (a + 1) ∣ P.m ^ 2 := by
      rw [hsplit, pow_succ]; exact Nat.mul_dvd_mul_left (r ^ a) hr_rest
    have hle := (hrp.pow_dvd_iff_le_factorization hm2_ne).mp hpow1
    omega
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (r ^ a) * σ 1 rest := by
    rw [hsplit]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  exact ⟨σ 1 rest, by rw [← hσ_eq, hσ_mul]⟩

private theorem finset_prod_rpow_ak {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, Real.one_rpow]
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    rw [Finset.prod_insert ha, Real.mul_rpow hfa hprod_nn, Finset.prod_insert ha, ih hfs]

private theorem prime_dvd_prod_iff_ak {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, hr.not_dvd_one, Finset.notMem_empty, false_and, exists_false]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem sigma_prod_prime_pows_ak (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    σ 1 (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, σ 1 (p ^ e p) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact ArithmeticFunction.isMultiplicative_sigma.1
  | @insert a s ha ih =>
    have hap : a.Prime := hs a (Finset.mem_insert_self a s)
    have hsp : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact ((Nat.coprime_primes hap (hsp p hp)).mpr (fun heq ↦ ha (heq ▸ hp))).pow _ _
    rw [Finset.prod_insert ha, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      Finset.prod_insert ha, ih hsp]

private theorem bound_n_of_rad_bound_ak
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R : ℕ) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B_fin := by
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  refine ⟨max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1, fun n hodd hperf P hrad ↦ ?_⟩
  have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
    (le_max_right _ _)
    (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _)
    (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    n hodd hperf P hrad
  exact lt_of_le_of_lt hle (Nat.lt_succ_self _)

/-! ### Bloc 1 : Inégalités maîtresses `Fin k` & `Fin (k + 1)` GARDANT `g` (`stdDPoint` / `stdDExtraPoint`) -/

/-- **Thm 1 (`Fin k` gardant `g`)** : en gardant le cofacteur `g = eulerGeneratorCofactor P (q i₀)`
dans `g * P.p = σ 1 (q₀ ^ (2 e₀)) < 2 * q₀ ^ (2 e₀)`, on renforce `lock_c_d_joint_radical_eliminating_p` en :
`(g : ℝ) * (B : ℝ) ^ (1 - 3 * η) ≤ 2 * C * (q i₀ : ℝ) ^ (1 + (2 * e₀ + 1) * η)`. -/
theorem lock_c_d_joint_radical_keeping_g
    (hJ : JointRadicalBoundStmt) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        MvPolynomial.aeval (stdDPoint P q) Poly ≠ 0 →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        (eulerGeneratorCofactor P (q i₀) : ℝ) * (B : ℝ) ^ (1 - 3 * η) ≤
          2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) := by
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := lock_c_d_joint_radical_exponent_bound hJ k hη
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne ↦ ?_⟩
  intro e B
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_ak P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_ak P (hq_d i)).2
  have hq_pos : ∀ i, (0 : ℝ) < (q i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hq_p i).pos
  have hq_ge1 : ∀ i, (1 : ℝ) ≤ (q i : ℝ) := fun i ↦ by exact_mod_cast (hq_p i).one_le
  set g : ℕ := eulerGeneratorCofactor P (q i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 (q i₀) (hq_m i₀) hp_dvd
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hstruct.1
  have hgp_le : (g : ℝ) * (P.p : ℝ) ≤ 2 * (q i₀ : ℝ) ^ (2 * e i₀) := by
    have h1 : g * P.p = σ 1 ((q i₀) ^ (2 * e i₀)) := by linarith [hstruct.2.1]
    have h2 : g * P.p < 2 * (q i₀) ^ (2 * e i₀) := by
      rw [h1]; exact sigma_pp_lt_two_mul_pow_ak (hq_p i₀) (2 * e i₀)
    exact_mod_cast h2.le
  have hineq := hbound n P q hq_inj hq_img hne
  have hprod_lhs : ∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1)) =
      (q i₀ : ℝ) ^ (2 * e i₀ + 1) * ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1)) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (q i : ℝ) ^ (2 * e i + 1)) (Finset.mem_univ i₀)).symm
  have hprod_q : ∏ i : Fin k, (q i : ℝ) = (q i₀ : ℝ) * ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (q i : ℝ)) (Finset.mem_univ i₀)).symm
  have hprod_rest_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1)) :=
    Finset.prod_pos fun j _ ↦ pow_pos (hq_pos j) _
  have hprod_q_rest_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) :=
    Finset.prod_pos fun j _ ↦ hq_pos j
  have hstep1 :
      (g : ℝ) * ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
        (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η)) ≤
      2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
        (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
    have hlhs_eq : (∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1))) ^ (1 - η) =
        (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
          (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η) := by
      rw [hprod_lhs, Real.mul_rpow (pow_nonneg (hq_pos i₀).le _) hprod_rest_pos.le,
        ← Real.rpow_natCast (q i₀ : ℝ) (2 * e i₀ + 1), ← Real.rpow_mul (hq_pos i₀).le]
    have hmul_g := mul_le_mul_of_nonneg_left hineq hg_pos.le
    rw [hlhs_eq] at hmul_g
    calc
      (g : ℝ) * ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
          (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η))
          ≤ (g : ℝ) * (C * (P.p : ℝ) * (∏ i : Fin k, (q i : ℝ)) ^ 2) := hmul_g
      _ = C * ((g : ℝ) * (P.p : ℝ)) * (∏ i : Fin k, (q i : ℝ)) ^ 2 := by ring
      _ ≤ C * (2 * (q i₀ : ℝ) ^ (2 * e i₀)) * (∏ i : Fin k, (q i : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgp_le hC_pos.le) (sq_nonneg _)
      _ = 2 * C * ((q i₀ : ℝ) ^ (2 * e i₀) * (q i₀ : ℝ) ^ 2) *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by rw [hprod_q, mul_pow]; ring
      _ = 2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by rw [← pow_add, ← Real.rpow_natCast]
  have hB_mul_sq :
      (B : ℝ) ^ (1 - 3 * η) * (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 ≤
        (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η) := by
    have hB_cast : (B : ℝ) = ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j - 1)) := by
      dsimp only [B]; simp only [Nat.cast_prod, Nat.cast_pow]
    rw [hB_cast, finset_prod_rpow_ak _ _ _ (fun j _ ↦ pow_nonneg (hq_pos j).le _),
      finset_prod_rpow_ak _ _ _ (fun j _ ↦ pow_nonneg (hq_pos j).le _),
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (Real.rpow_nonneg (pow_nonneg (hq_pos j).le _) _) (sq_nonneg _))
      (fun j _ ↦ ?_)
    rw [← Real.rpow_natCast (q j : ℝ) (2 * e j - 1), ← Real.rpow_mul (hq_pos j).le,
      ← Real.rpow_natCast (q j : ℝ) 2, ← Real.rpow_add (hq_pos j),
      ← Real.rpow_natCast (q j : ℝ) (2 * e j + 1), ← Real.rpow_mul (hq_pos j).le]
    refine Real.rpow_le_rpow_of_exponent_le (hq_ge1 j) ?_
    have hej := he_pos j
    have h3 : ((2 * e j + 1 : ℕ) : ℝ) ≤ 3 * ((2 * e j - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * e j + 1 ≤ 3 * (2 * e j - 1))
    have hdiff : ((2 * e j + 1 : ℕ) : ℝ) = ((2 * e j - 1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : 2 * e j + 1 = (2 * e j - 1) + 2)
    rw [Nat.cast_ofNat]; nlinarith
  have hfactor_pos :
      0 < (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
        (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos (hq_pos i₀) _) (pow_pos hprod_q_rest_pos 2)
  have hcombined :
      ((g : ℝ) * (B : ℝ) ^ (1 - 3 * η)) *
        ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) ≤
      (2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η)) *
        ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) := by
    have hexp_sum :
        (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) + (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) =
          ((2 * e i₀ + 2 : ℕ) : ℝ) := by
      have hcast2 : ((2 * e i₀ + 2 : ℕ) : ℝ) = ((2 * e i₀ + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast2]; ring
    have hrhs_eq :
        (2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η)) *
          ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) =
        2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
      calc
        _ = 2 * C * ((q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) *
              (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η))) *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by ring
        _ = 2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by rw [← Real.rpow_add (hq_pos i₀), hexp_sum]
    rw [hrhs_eq]
    calc
      ((g : ℝ) * (B : ℝ) ^ (1 - 3 * η)) *
          ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2)
          = (g : ℝ) * ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
              ((B : ℝ) ^ (1 - 3 * η) * (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2)) := by ring
      _ ≤ (g : ℝ) * ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
            (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hB_mul_sq (Real.rpow_nonneg (hq_pos i₀).le _)) hg_pos.le
      _ ≤ 2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := hstep1
  exact le_of_mul_le_mul_right hcombined hfactor_pos

/-- **Thm 2 (`Fin (k + 1)` gardant `g` avec premier externe `r ∈ V_out`)** :
`(g : ℝ) * ((B : ℝ) * (r : ℝ) ^ (2 * e_r - 1)) ^ (1 - 3 * η) ≤ 2 * C * (q i₀ : ℝ) ^ (1 + (2 * e₀ + 1) * η)`. -/
theorem lock_c_d_extra_joint_radical_keeping_g
    (hJ : JointRadicalBoundStmt) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin (k + 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ : Fin k) (r : ℕ),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        r ∈ P.m.primeFactors → r ∉ P.index.primeFactors →
        MvPolynomial.aeval (stdDExtraPoint P q r) Poly ≠ 0 →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        let er : ℕ := P.m.factorization r
        (eulerGeneratorCofactor P (q i₀) : ℝ) * ((B : ℝ) * (r : ℝ) ^ (2 * er - 1)) ^ (1 - 3 * η) ≤
          2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) := by
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ (k + 1) η hη
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m _hr_nd hne ↦ ?_⟩
  intro e B er
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_ak P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_ak P (hq_d i)).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have her_pos : 1 ≤ er := (hr_p.dvd_iff_one_le_factorization (m_pos_ak P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hq_pos : ∀ i, (0 : ℝ) < (q i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hq_p i).pos
  have hq_ge1 : ∀ i, (1 : ℝ) ≤ (q i : ℝ) := fun i ↦ by exact_mod_cast (hq_p i).one_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_p.one_le
  let a : Fin (k + 1) → ℕ := fun _ ↦ 1
  let b : Fin (k + 1) → ℕ := Fin.cases ((r - 1) * σ 1 (r ^ (2 * er))) (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
  let c : Fin (k + 1) → ℕ := Fin.cases (r ^ (2 * er + 1)) (fun i ↦ (q i) ^ (2 * e i + 1))
  have ha_pos : ∀ j, 0 < a j := fun _ ↦ Nat.zero_lt_one
  have hb_pos : ∀ j, 0 < b j := fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · dsimp only [b, Fin.cases_zero]
      exact Nat.mul_pos (by have := hr_p.two_le; omega) (sigma_pp_pos_ak hr_p _)
    · dsimp only [b, Fin.cases_succ]
      exact Nat.mul_pos (by have := (hq_p i).two_le; omega) (sigma_pp_pos_ak (hq_p i) _)
  have hab : ∀ j, a j + b j = c j := fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · dsimp only [a, b, c, Fin.cases_zero]
      exact one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er)
    · dsimp only [a, b, c, Fin.cases_succ]
      exact one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i)
  have hcop : ∀ j, Nat.Coprime (a j) (b j) := fun _ ↦ Nat.coprime_one_left _
  have hne' : MvPolynomial.aeval (fun j ↦ (a j : ℚ) / (c j : ℚ)) Poly ≠ 0 := by
    have heq : (fun j : Fin (k + 1) ↦ (a j : ℚ) / (c j : ℚ)) = stdDExtraPoint P q r := by
      funext j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · dsimp only [a, c, stdDExtraPoint, Fin.cases_zero, er]; push_cast; rfl
      · dsimp only [a, c, stdDExtraPoint, stdDPoint, Fin.cases_succ, e]; push_cast; rfl
    rwa [heq]
  have hjrb := hbound a b c ha_pos hb_pos hab hcop hne'
  -- Borne du radical joint : `rad(∏ a_j b_j c_j) ≤ P.p * r ^ 2 * (∏ q_i) ^ 2`
  have hprod_eq : ∏ i : Fin k, q i = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  have hrad_le : radical (∏ j : Fin (k + 1), a j * b j * c j) ≤ P.p * r ^ 2 * (∏ i : Fin k, q i) ^ 2 := by
    set M_rad : ℕ := P.p * radical P.index * (r * (r - 1)) * ∏ i : Fin k, (q i - 1)
    have hM_pos : 0 < M_rad := by
      refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (radical_pos_ak P.index))
        (Nat.mul_pos hr_p.pos (by have := hr_p.two_le; omega))) ?_
      exact Finset.prod_pos fun i _ ↦ by have := (hq_p i).two_le; omega
    have hrad_M : radical (∏ j : Fin (k + 1), a j * b j * c j) ≤ M_rad := by
      refine radical_le_of_prime_dvd_ak hM_pos fun ℓ hℓ hℓ_dvd ↦ ?_
      obtain ⟨j, -, hℓj⟩ := (prime_dvd_prod_iff_ak Finset.univ _ hℓ).mp hℓ_dvd
      have hdvd_p_or_d : ∀ {x : ℕ}, x ∈ P.m.primeFactors → ℓ ∣ σ 1 (x ^ (2 * P.m.factorization x)) →
          ℓ ∣ P.p * radical P.index := fun hx hℓσ ↦ by
        have h1 : ℓ ∣ P.p ^ P.α * P.index := dvd_trans hℓσ (sigma_pp_dvd_sigma_m_sq_ak P hx)
        rcases hℓ.dvd_mul.mp h1 with hℓp | hℓd
        · exact dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow hℓp) _
        · have hℓrad : ℓ ∣ radical P.index := by
            unfold radical
            exact Finset.dvd_prod_of_mem (fun t ↦ t)
              (Nat.mem_primeFactors.mpr ⟨hℓ, hℓd, (index_pos_ak P).ne'⟩)
          exact dvd_mul_of_dvd_right hℓrad _
      refine Fin.cases ?_ (fun i ↦ ?_) j hℓj
      · dsimp only [a, b, c, Fin.cases_zero]; rw [one_mul]; intro h0
        rcases hℓ.dvd_mul.mp h0 with h0b | h0c
        · rcases hℓ.dvd_mul.mp h0b with hpred | hσ
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpred _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hdvd_p_or_d hr_m hσ) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow h0c) _) _) _
      · dsimp only [a, b, c, Fin.cases_succ]; rw [one_mul]; intro hi
        rcases hℓ.dvd_mul.mp hi with hib | hic
        · rcases hℓ.dvd_mul.mp hib with hpred | hσ
          · exact dvd_mul_of_dvd_right (dvd_trans hpred (Finset.dvd_prod_of_mem (fun t ↦ q t - 1) (Finset.mem_univ i))) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hdvd_p_or_d (hq_m i) hσ) _) _
        · have hℓqi : ℓ ∣ q i := hℓ.dvd_of_dvd_pow hic
          have hℓrad : ℓ ∣ radical P.index := by
            rw [← hprod_eq]; exact dvd_trans hℓqi (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓrad _) _) _
    have hM_le : M_rad ≤ P.p * r ^ 2 * (∏ i : Fin k, q i) ^ 2 := by
      have hr1 : r * (r - 1) ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left r (Nat.sub_le r 1)
      have hpr1 : ∏ i : Fin k, (q i - 1) ≤ ∏ i : Fin k, q i :=
        Finset.prod_le_prod fun i _ ↦ Nat.sub_le (q i) 1
      calc
        M_rad = P.p * (r * (r - 1)) * (radical P.index * ∏ i : Fin k, (q i - 1)) := by dsimp only [M_rad]; ring
        _ ≤ P.p * r ^ 2 * (radical P.index * ∏ i : Fin k, q i) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) (Nat.mul_le_mul_left _ hpr1)
        _ = P.p * r ^ 2 * (∏ i : Fin k, q i) ^ 2 := by rw [← hprod_eq]; ring
    exact le_trans hrad_M hM_le
  have hineq : ((r : ℝ) ^ (2 * er + 1) * ∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1))) ^ (1 - η) ≤
      C * (P.p : ℝ) * (r : ℝ) ^ 2 * (∏ i : Fin k, (q i : ℝ)) ^ 2 := by
    have hc_prod : ∏ j : Fin (k + 1), (c j : ℝ) =
        (r : ℝ) ^ (2 * er + 1) * ∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1)) := by
      rw [Fin.prod_univ_succ]; simp only [c, Fin.cases_zero, Fin.cases_succ, Nat.cast_pow]
    have hrad_real : (radical (∏ j : Fin (k + 1), a j * b j * c j) : ℝ) ≤
        (P.p : ℝ) * (r : ℝ) ^ 2 * (∏ i : Fin k, (q i : ℝ)) ^ 2 := by
      have hcast : ((radical (∏ j : Fin (k + 1), a j * b j * c j) : ℕ) : ℝ) ≤
          ((P.p * r ^ 2 * (∏ i : Fin k, q i) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hrad_le
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using hcast
    rw [← hc_prod]
    calc
      (∏ j : Fin (k + 1), (c j : ℝ)) ^ (1 - η)
          ≤ C * (radical (∏ j : Fin (k + 1), a j * b j * c j) : ℝ) := hjrb
      _ ≤ C * ((P.p : ℝ) * (r : ℝ) ^ 2 * (∏ i : Fin k, (q i : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hrad_real hC_pos.le
      _ = C * (P.p : ℝ) * (r : ℝ) ^ 2 * (∏ i : Fin k, (q i : ℝ)) ^ 2 := by ring
  set g : ℕ := eulerGeneratorCofactor P (q i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 (q i₀) (hq_m i₀) hp_dvd
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hstruct.1
  have hgp_le : (g : ℝ) * (P.p : ℝ) ≤ 2 * (q i₀ : ℝ) ^ (2 * e i₀) := by
    have h1 : g * P.p = σ 1 ((q i₀) ^ (2 * e i₀)) := by linarith [hstruct.2.1]
    have h2 : g * P.p < 2 * (q i₀) ^ (2 * e i₀) := by
      rw [h1]; exact sigma_pp_lt_two_mul_pow_ak (hq_p i₀) (2 * e i₀)
    exact_mod_cast h2.le
  have hprod_lhs : ∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1)) =
      (q i₀ : ℝ) ^ (2 * e i₀ + 1) * ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1)) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (q i : ℝ) ^ (2 * e i + 1)) (Finset.mem_univ i₀)).symm
  have hprod_q : ∏ i : Fin k, (q i : ℝ) = (q i₀ : ℝ) * ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (q i : ℝ)) (Finset.mem_univ i₀)).symm
  have hprod_rest_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1)) :=
    Finset.prod_pos fun j _ ↦ pow_pos (hq_pos j) _
  have hprod_q_rest_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) :=
    Finset.prod_pos fun j _ ↦ hq_pos j
  have hB_mul_sq :
      (B : ℝ) ^ (1 - 3 * η) * (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 ≤
        (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η) := by
    have hB_cast : (B : ℝ) = ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j - 1)) := by
      dsimp only [B]; simp only [Nat.cast_prod, Nat.cast_pow]
    rw [hB_cast, finset_prod_rpow_ak _ _ _ (fun j _ ↦ pow_nonneg (hq_pos j).le _),
      finset_prod_rpow_ak _ _ _ (fun j _ ↦ pow_nonneg (hq_pos j).le _),
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (Real.rpow_nonneg (pow_nonneg (hq_pos j).le _) _) (sq_nonneg _))
      (fun j _ ↦ ?_)
    rw [← Real.rpow_natCast (q j : ℝ) (2 * e j - 1), ← Real.rpow_mul (hq_pos j).le,
      ← Real.rpow_natCast (q j : ℝ) 2, ← Real.rpow_add (hq_pos j),
      ← Real.rpow_natCast (q j : ℝ) (2 * e j + 1), ← Real.rpow_mul (hq_pos j).le]
    refine Real.rpow_le_rpow_of_exponent_le (hq_ge1 j) ?_
    have hej := he_pos j
    have h3 : ((2 * e j + 1 : ℕ) : ℝ) ≤ 3 * ((2 * e j - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * e j + 1 ≤ 3 * (2 * e j - 1))
    have hdiff : ((2 * e j + 1 : ℕ) : ℝ) = ((2 * e j - 1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : 2 * e j + 1 = (2 * e j - 1) + 2)
    rw [Nat.cast_ofNat]; nlinarith
  have hr_mul_sq :
      ((r : ℝ) ^ (2 * er - 1)) ^ (1 - 3 * η) * (r : ℝ) ^ 2 ≤ ((r : ℝ) ^ (2 * er + 1)) ^ (1 - η) := by
    rw [← Real.rpow_natCast (r : ℝ) (2 * er - 1), ← Real.rpow_mul hr_pos.le,
      ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_add hr_pos,
      ← Real.rpow_natCast (r : ℝ) (2 * er + 1), ← Real.rpow_mul hr_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hr_ge1 ?_
    have h3 : ((2 * er + 1 : ℕ) : ℝ) ≤ 3 * ((2 * er - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * er + 1 ≤ 3 * (2 * er - 1))
    have hdiff : ((2 * er + 1 : ℕ) : ℝ) = ((2 * er - 1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : 2 * er + 1 = (2 * er - 1) + 2)
    rw [Nat.cast_ofNat]; nlinarith
  have hfactor_pos :
      0 < (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) * (r : ℝ) ^ 2 *
        (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (hq_pos i₀) _) (pow_pos hr_pos 2)) (pow_pos hprod_q_rest_pos 2)
  have hcombined :
      ((g : ℝ) * ((B : ℝ) * (r : ℝ) ^ (2 * er - 1)) ^ (1 - 3 * η)) *
        ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) * (r : ℝ) ^ 2 *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) ≤
      (2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η)) *
        ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) * (r : ℝ) ^ 2 *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) := by
    have hexp_sum :
        (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) + (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) =
          ((2 * e i₀ + 2 : ℕ) : ℝ) := by
      have hcast2 : ((2 * e i₀ + 2 : ℕ) : ℝ) = ((2 * e i₀ + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast2]; ring
    have hrhs_eq :
        (2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η)) *
          ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) * (r : ℝ) ^ 2 *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) =
        2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
      calc
        _ = 2 * C * ((q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) *
              (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η))) * (r : ℝ) ^ 2 *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by ring
        _ = 2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by rw [← Real.rpow_add (hq_pos i₀), hexp_sum]
    rw [hrhs_eq]
    have hsplit_lhs : ((r : ℝ) ^ (2 * er + 1) * ∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1))) ^ (1 - η) =
        (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
          (((r : ℝ) ^ (2 * er + 1)) ^ (1 - η) *
            (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η)) := by
      rw [hprod_lhs,
        show (r : ℝ) ^ (2 * er + 1) * ((q i₀ : ℝ) ^ (2 * e i₀ + 1) *
              ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) =
            (q i₀ : ℝ) ^ (2 * e i₀ + 1) * ((r : ℝ) ^ (2 * er + 1) *
              ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) by ring,
        Real.mul_rpow (pow_nonneg (hq_pos i₀).le _) (mul_nonneg (pow_nonneg hr_pos.le _) hprod_rest_pos.le),
        Real.mul_rpow (pow_nonneg hr_pos.le _) hprod_rest_pos.le,
        ← Real.rpow_natCast (q i₀ : ℝ) (2 * e i₀ + 1), ← Real.rpow_mul (hq_pos i₀).le]
    have hstep1 :
        (g : ℝ) * ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
          (((r : ℝ) ^ (2 * er + 1)) ^ (1 - η) *
            (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η))) ≤
        2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
      have hmul_g := mul_le_mul_of_nonneg_left hineq hg_pos.le
      rw [hsplit_lhs] at hmul_g
      calc
        _ ≤ (g : ℝ) * (C * (P.p : ℝ) * (r : ℝ) ^ 2 * (∏ i : Fin k, (q i : ℝ)) ^ 2) := hmul_g
        _ = C * ((g : ℝ) * (P.p : ℝ)) * (r : ℝ) ^ 2 * (∏ i : Fin k, (q i : ℝ)) ^ 2 := by ring
        _ ≤ C * (2 * (q i₀ : ℝ) ^ (2 * e i₀)) * (r : ℝ) ^ 2 * (∏ i : Fin k, (q i : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgp_le hC_pos.le) (sq_nonneg _))
              (sq_nonneg _)
        _ = 2 * C * ((q i₀ : ℝ) ^ (2 * e i₀) * (q i₀ : ℝ) ^ 2) * (r : ℝ) ^ 2 *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by rw [hprod_q, mul_pow]; ring
        _ = 2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by rw [← pow_add, ← Real.rpow_natCast]
    have hprod_Br :
        (((r : ℝ) ^ (2 * er - 1)) ^ (1 - 3 * η) * (r : ℝ) ^ 2) *
          ((B : ℝ) ^ (1 - 3 * η) * (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) ≤
        ((r : ℝ) ^ (2 * er + 1)) ^ (1 - η) *
          (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η) :=
      mul_le_mul hr_mul_sq hB_mul_sq
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
        (Real.rpow_nonneg (pow_nonneg hr_pos.le _) _)
    calc
      ((g : ℝ) * ((B : ℝ) * (r : ℝ) ^ (2 * er - 1)) ^ (1 - 3 * η)) *
          ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) * (r : ℝ) ^ 2 *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2)
          = (g : ℝ) * ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
              ((((r : ℝ) ^ (2 * er - 1)) ^ (1 - 3 * η) * (r : ℝ) ^ 2) *
                ((B : ℝ) ^ (1 - 3 * η) * (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2))) := by
            rw [Real.mul_rpow (Nat.cast_nonneg B) (pow_nonneg hr_pos.le _)]; ring
      _ ≤ (g : ℝ) * ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
            (((r : ℝ) ^ (2 * er + 1)) ^ (1 - η) *
              (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hprod_Br (Real.rpow_nonneg (hq_pos i₀).le _)) hg_pos.le
      _ ≤ 2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := hstep1
  exact le_of_mul_le_mul_right hcombined hfactor_pos

/-! ### Bloc 2 : Fermeture 100 % COMPLÈTE de `e₀ = 1` pour TOUT `k : ℕ` (`Cas B` + `Cas A`) ! -/

/-- Auxiliaire privé : décomposition `P.v = v_in * v_out`, `P.s ≤ B`, `v_in ^ 2 ≤ B_rest`
et `v_out ^ 2 ≤ ∏_{r ∈ V_out} σ(r ^ (2 e_r))` (en 100 % `ℕ`). -/
private theorem casB_v_split_and_bounds_ak
    {n k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (q : Fin k → ℕ) (i₀ : Fin k) (hα1 : P.α = 1)
    (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))))
    (he0 : P.m.factorization (q i₀) = 1)
    (S_act : Finset (Fin k))
    (hS_sub : S_act ⊆ Finset.univ.erase i₀)
    (hS_e1 : ∀ j ∈ S_act, P.m.factorization (q j) = 1) :
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
    let rest : Finset (Fin k) := (Finset.univ.erase i₀) \ S_act
    let B_rest : ℕ := ∏ j ∈ rest, (q j) ^ (2 * e j - 1)
    let V_out : Finset ℕ := P.m.primeFactors \ P.index.primeFactors
    let v_in : ℕ := ∏ p ∈ P.index.primeFactors, p ^ P.v.factorization p
    let v_out : ℕ := ∏ r ∈ V_out, r ^ P.m.factorization r
    P.v = v_in * v_out ∧
    P.s ≤ B ∧
    v_in ^ 2 ≤ B_rest ∧
    (∏ j ∈ rest, (q j) ^ (2 * e j)) ≤ B_rest ^ 2 ∧
    v_out ^ 2 ≤ ∏ r ∈ V_out, σ 1 (r ^ (2 * P.m.factorization r)) ∧
    (∏ r ∈ V_out, σ 1 (r ^ (2 * P.m.factorization r))) ∣ P.index ∧
    (∀ r ∈ V_out, r ∉ P.index.primeFactors) ∧
    (¬ (∃ r ∈ V_out, q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))) →
      (∀ j ∈ S_act, ¬ (q j ∣ ∏ r ∈ V_out, σ 1 (r ^ (2 * P.m.factorization r)))) →
      v_out ^ 2 ≤ B_rest ^ 2) := by
  classical
  intro e B rest B_rest V_out v_in v_out
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_ak P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_ak P (hq_d i)).2
  have hv_e0 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 (hq_m i₀) hp_dvd he0
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := fun p hp ↦ (prime_mem_m_of_mem_index_ak P hp).1
  have hm_ne : P.m ≠ 0 := (m_pos_ak P).ne'
  have hv_ne : P.v ≠ 0 := P.hv_pos.ne'
  have hd_ne : P.index ≠ 0 := (index_pos_ak P).ne'
  -- 1. P.v = v_in * v_out
  have hv_split : P.v = v_in * v_out := by
    have hv_pf_sub : P.v.primeFactors ⊆ P.m.primeFactors := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpv := Nat.dvd_of_mem_primeFactors hp
      have hpm : p ∣ P.m := dvd_trans hpv ⟨P.s * P.u, by dsimp only [OddPerfectParams.m]; ring⟩
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpm, hm_ne⟩
    have hv_eq_m : P.v = ∏ p ∈ P.m.primeFactors, p ^ P.v.factorization p := by
      have h1 : P.v = ∏ p ∈ P.v.primeFactors, p ^ P.v.factorization p := by
        rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self hv_ne).symm
      conv_lhs => rw [h1]
      refine Finset.prod_subset hv_pf_sub fun p _ hp_not ↦ ?_
      have h0 : P.v.factorization p = 0 := by
        by_contra hne
        exact hp_not (Nat.support_factorization P.v ▸ Finsupp.mem_support_iff.mpr hne)
      rw [h0, pow_zero]
    have hdisj : Disjoint P.index.primeFactors V_out := Finset.disjoint_sdiff
    have hunion : P.index.primeFactors ∪ V_out = P.m.primeFactors := Finset.union_sdiff_of_subset hd_sub_m
    have hv_out_eq : ∏ r ∈ V_out, r ^ P.v.factorization r = v_out := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrm : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr).1
      have hrnd : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr).2
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
      have hr_nd_d : ¬ (r ∣ P.index) := fun hdvd ↦ hrnd (Nat.mem_primeFactors.mpr ⟨hrp, hdvd, hd_ne⟩)
      have hr_ns : ¬ (r ∣ P.s) := fun hs ↦ hr_nd_d (dvd_trans hs ⟨P.u ^ 2, rfl⟩)
      have hr_nu : ¬ (r ∣ P.u) := fun hu ↦ hr_nd_d (dvd_trans hu ⟨P.s * P.u, by dsimp only [OddPerfectParams.index]; ring⟩)
      have hvs0 : P.s.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hr_ns
      have hvu0 : P.u.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hr_nu
      have hfact_m : P.m.factorization r = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
        dsimp only [OddPerfectParams.m]
        rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' hv_ne, add_apply,
          Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
      rw [show P.v.factorization r = P.m.factorization r by omega]
    rw [hv_eq_m, ← hunion, Finset.prod_union hdisj, hv_out_eq]
  -- 2. P.s ≤ B
  have hs_le_B : P.s ≤ B := by
    have hs_dvd : P.s ∣ ∏ j ∈ Finset.univ.erase i₀, q j := by
      have hs_rad : P.s ∣ radical P.index := by
        have hrad_s : radical P.s = P.s := by
          unfold radical
          have h1 : P.s = ∏ p ∈ P.s.primeFactors, p ^ P.s.factorization p := by
            rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self P.hs_pos.ne').symm
          conv_rhs => rw [h1]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hps := Nat.dvd_of_mem_primeFactors hp
          have hle1 : P.s.factorization p ≤ 1 := by
            by_contra h2
            have hp2 : p ^ 2 ∣ P.s := (hpp.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
            have hunit : IsUnit p := P.hs_squarefree p (by simpa only [sq] using hp2)
            exact hpp.ne_one (Nat.isUnit_iff.mp hunit)
          have hge1 : 1 ≤ P.s.factorization p := (hpp.dvd_iff_one_le_factorization P.hs_pos.ne').mp hps
          rw [show P.s.factorization p = 1 by omega, pow_one]
        rw [← hrad_s]
        unfold radical
        refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ P.index := dvd_trans (Nat.dvd_of_mem_primeFactors hp) ⟨P.u ^ 2, rfl⟩
        exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, hd_ne⟩
      have hrad_eq : radical P.index = q i₀ * ∏ j ∈ Finset.univ.erase i₀, q j := by
        unfold radical
        rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy),
          ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)]
      rw [hrad_eq] at hs_rad
      have hcop_q0_s : Nat.Coprime P.s (q i₀) :=
        ((hq_p i₀).coprime_iff_not_dvd.mpr hv_e0.1).symm
      exact hcop_q0_s.dvd_of_dvd_mul_left hs_rad
    have hprod_le_B : ∏ j ∈ Finset.univ.erase i₀, q j ≤ B := by
      refine Finset.prod_le_prod fun j _ ↦ ?_
      have hej := he_pos j
      simpa only [pow_one] using Nat.pow_le_pow_right (hq_p j).pos (by omega : 1 ≤ 2 * e j - 1)
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, q j := Finset.prod_pos fun j _ ↦ (hq_p j).pos
    exact le_trans (Nat.le_of_dvd hprod_pos hs_dvd) hprod_le_B
  -- 3. v_in ^ 2 ≤ B_rest
  have hvin_le : v_in ^ 2 ≤ B_rest := by
    have hvin_img : v_in = ∏ j : Fin k, (q j) ^ P.v.factorization (q j) := by
      dsimp only [v_in]; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    have hvin_rest : v_in = ∏ j ∈ rest, (q j) ^ P.v.factorization (q j) := by
      rw [hvin_img]
      refine (Finset.prod_subset (Finset.subset_univ rest) fun j _ hj_not ↦ ?_).symm
      have hj_cases : j = i₀ ∨ j ∈ S_act := by
        dsimp only [rest] at hj_not
        rw [Finset.mem_sdiff, Finset.mem_erase] at hj_not
        tauto
      rcases hj_cases with rfl | hj_act
      · rw [Nat.factorization_eq_zero_of_not_dvd hv_e0.2.1, pow_zero]
      · have he1 : e j = 1 := hS_e1 j hj_act
        have hjd := Nat.dvd_of_mem_primeFactors (hq_d j)
        have hsu : 1 ≤ P.s.factorization (q j) + P.u.factorization (q j) := by
          dsimp only [OddPerfectParams.index] at hjd
          rcases (hq_p j).dvd_mul.mp hjd with hs | hu2
          · have := ((hq_p j).dvd_iff_one_le_factorization P.hs_pos.ne').mp hs; omega
          · have hu := (hq_p j).dvd_of_dvd_pow hu2
            have := ((hq_p j).dvd_iff_one_le_factorization P.hu_pos.ne').mp hu; omega
        have hfact_m : e j = P.s.factorization (q j) + P.u.factorization (q j) + P.v.factorization (q j) := by
          dsimp only [e, OddPerfectParams.m]
          rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' hv_ne, add_apply,
            Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
        rw [show P.v.factorization (q j) = 0 by omega, pow_zero]
    rw [hvin_rest, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    rw [← pow_mul]
    have hjd := Nat.dvd_of_mem_primeFactors (hq_d j)
    have hsu : 1 ≤ P.s.factorization (q j) + P.u.factorization (q j) := by
      dsimp only [OddPerfectParams.index] at hjd
      rcases (hq_p j).dvd_mul.mp hjd with hs | hu2
      · have := ((hq_p j).dvd_iff_one_le_factorization P.hs_pos.ne').mp hs; omega
      · have hu := (hq_p j).dvd_of_dvd_pow hu2
        have := ((hq_p j).dvd_iff_one_le_factorization P.hu_pos.ne').mp hu; omega
    have hfact_m : e j = P.s.factorization (q j) + P.u.factorization (q j) + P.v.factorization (q j) := by
      dsimp only [e, OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' hv_ne, add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    have hej := he_pos j
    exact Nat.pow_le_pow_right (hq_p j).pos (by omega : P.v.factorization (q j) * 2 ≤ 2 * e j - 1)
  -- 4. ∏_{j ∈ rest} q_j ^ (2 e_j) ≤ B_rest ^ 2
  have hrest_sq : (∏ j ∈ rest, (q j) ^ (2 * e j)) ≤ B_rest ^ 2 := by
    dsimp only [B_rest]
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    rw [← pow_mul]
    have hej := he_pos j
    exact Nat.pow_le_pow_right (hq_p j).pos (by omega : 2 * e j ≤ (2 * e j - 1) * 2)
  -- 5. v_out ^ 2 ≤ ∏_{r ∈ V_out} σ 1 (r ^ (2 * e_r))
  have hvout_le : v_out ^ 2 ≤ ∏ r ∈ V_out, σ 1 (r ^ (2 * P.m.factorization r)) := by
    dsimp only [v_out]
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun r hr ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
    rw [← pow_mul, mul_comm, sigma_one_prime_pow hrp, Finset.sum_range_succ]
    omega
  -- 6. W := ∏_{r ∈ V_out} σ(r^(2e_r)) ∣ P.index
  have hW_dvd : (∏ r ∈ V_out, σ 1 (r ^ (2 * P.m.factorization r))) ∣ P.index := by
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 (q i₀) (hq_m i₀) hp_dvd
    have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
      have hm_eq : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hm_ne
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← pow_mul, mul_comm]
    have hσ_m2 : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
      rw [hm2_prod]
      exact sigma_prod_prime_pows_ak P.m.primeFactors (fun r ↦ 2 * P.m.factorization r)
        (fun r hr ↦ Nat.prime_of_mem_primeFactors hr)
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hd_prod : P.index = eulerGeneratorCofactor P (q i₀) *
        ∏ r ∈ P.m.primeFactors.erase (q i₀), σ 1 (r ^ (2 * P.m.factorization r)) := by
      have hmul : P.p * P.index = P.p * (eulerGeneratorCofactor P (q i₀) *
          ∏ r ∈ P.m.primeFactors.erase (q i₀), σ 1 (r ^ (2 * P.m.factorization r))) := by
        rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀)]
        have hgp : σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) =
            P.p * eulerGeneratorCofactor P (q i₀) := hstruct.2.1.symm
        rw [hgp]; ring
      exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
    have hV_sub_er : V_out ⊆ P.m.primeFactors.erase (q i₀) := by
      intro r hr
      have hrm := (Finset.mem_sdiff.mp hr).1
      have hrnd := (Finset.mem_sdiff.mp hr).2
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hrnd (heq ▸ hq_d i₀), hrm⟩
    have hprod_dvd : (∏ r ∈ V_out, σ 1 (r ^ (2 * P.m.factorization r))) ∣
        ∏ r ∈ P.m.primeFactors.erase (q i₀), σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hV_sub_er
    rw [hd_prod]
    exact dvd_mul_of_dvd_right hprod_dvd _
  -- 7. Si ni q i₀ ni aucun q j (j ∈ S_act) ne divise W, alors W ∣ ∏_{j ∈ rest} q_j^(2 e_j), donc v_out^2 ≤ B_rest^2
  refine ⟨hv_split, hs_le_B, hvin_le, hrest_sq, hvout_le, hW_dvd, fun r hr ↦ (Finset.mem_sdiff.mp hr).2, ?_⟩
  intro hno_q0 hno_act
  set W : ℕ := ∏ r ∈ V_out, σ 1 (r ^ (2 * P.m.factorization r))
  have hW_pos : 0 < W := Finset.prod_pos fun r hr ↦
    sigma_pp_pos_ak (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1) _
  have hW_dvd_rest : W ∣ ∏ j ∈ rest, (q j) ^ (2 * e j) := by
    have hW_eq : W = ∏ p ∈ W.primeFactors, p ^ W.factorization p := by
      rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self hW_pos.ne').symm
    have hW_pf_sub : W.primeFactors ⊆ Finset.image q rest := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpW := Nat.dvd_of_mem_primeFactors hp
      have hpd : p ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpW hW_dvd, hd_ne⟩
      obtain ⟨j, -, hj_eq⟩ := Finset.mem_image.mp (hq_img.symm ▸ hpd)
      refine Finset.mem_image.mpr ⟨j, ?_, hj_eq⟩
      dsimp only [rest]
      rw [Finset.mem_sdiff, Finset.mem_erase]
      refine ⟨⟨?_, Finset.mem_univ j⟩, ?_⟩
      · intro hji0; subst hji0; rw [← hj_eq] at hpW
        obtain ⟨r, hrV, hrp⟩ := (prime_dvd_prod_iff_ak V_out _ (hq_p j)).mp hpW
        exact hno_q0 ⟨r, hrV, hrp⟩
      · intro hj_act; rw [← hj_eq] at hpW; exact hno_act j hj_act hpW
    have hrest_img : ∏ j ∈ rest, (q j) ^ (2 * e j) = ∏ p ∈ Finset.image q rest, p ^ (2 * P.m.factorization p) := by
      rw [Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    rw [hW_eq, hrest_img]
    have hdvd1 : (∏ p ∈ W.primeFactors, p ^ W.factorization p) ∣
        ∏ p ∈ W.primeFactors, p ^ (2 * P.m.factorization p) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
      have hW_le_d : W.factorization p ≤ P.index.factorization p :=
        (Nat.factorization_le_iff_dvd hW_pos.ne' hd_ne).mpr hW_dvd p
      have hd_le_m2 : P.index.factorization p ≤ (P.m ^ 2).factorization p :=
        (Nat.factorization_le_iff_dvd hd_ne (pow_ne_zero 2 hm_ne)).mpr (index_dvd_m_sq_ak P) p
      have hm2_fact : (P.m ^ 2).factorization p = 2 * P.m.factorization p := by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      exact pow_dvd_pow p (by omega)
    exact dvd_trans hdvd1 (Finset.prod_dvd_prod_of_subset _ _ _ hW_pf_sub)
  have hrest_pos : 0 < ∏ j ∈ rest, (q j) ^ (2 * e j) := Finset.prod_pos fun j _ ↦ pow_pos (hq_p j).pos _
  exact le_trans hvout_le (le_trans (Nat.le_of_dvd hrest_pos hW_dvd_rest) hrest_sq)

/-- **Thm 3 (PERCÉE MAJEURE — Cas B `e₀ = 1` COMPLET pour TOUT `k : ℕ`, TOUT `g ≥ 1`, TOUS `e_j ≥ 1`)** :
Sous `JointRadicalBoundStmt` SEUL (utilisant `stdDPoint` sur `Fin k` et `stdDExtraPoint` sur `Fin (k + 1)`),
tout nombre parfait impair avec `P.α = 1`, `omega P.index = k`, `e₀ = 1` et `∀ r ∈ V_out, ¬(q₀ ∣ σ(r^(2e_r)))`
vérifie **`(radical P.index : ℝ) < 2 ^ 44 * M ^ 18 ∧ n < B_fin`** ! -/
theorem lock_c_any_k_e0_one_casB_complete_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly_std : MvPolynomial (Fin k) ℚ) (Poly_ext : MvPolynomial (Fin (k + 1)) ℚ)
      (M : ℝ) (B_fin : ℕ),
      Poly_std ≠ 0 ∧ Poly_ext ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))) →
        MvPolynomial.aeval (stdDPoint P q) Poly_std ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (stdDExtraPoint P q r) Poly_ext ≠ 0) →
        (radical P.index : ℝ) < (2 : ℝ) ^ 44 * M ^ 18 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly_std, C₁, hP1_ne, hC1_pos, hJ1⟩ :=
    lock_c_d_joint_radical_keeping_g hJ k (η := 1 / 60) (by norm_num)
  obtain ⟨Poly_ext, C₂, hP2_ne, hC2_pos, hJ2⟩ :=
    lock_c_d_extra_joint_radical_keeping_g hJ k (η := 1 / 60) (by norm_num)
  set M : ℝ := max (max C₁ C₂) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hC1M : C₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2M : C₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_ak K hABC (Nat.ceil ((2 : ℝ) ^ 44 * M ^ 18))
  refine ⟨Poly_std, Poly_ext, M, B_fin, hP1_ne, hP2_ne, hM1,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hcasB hne1 hne2 ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_ak P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_ak P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hB_pos_nat : 0 < B := Finset.prod_pos fun j _ ↦ pow_pos (hq_p j).pos _
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos_nat
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hg_ge1_nat : 1 ≤ g := hstruct.1
  have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge1_nat
  have hv_e0 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 (hq_m i₀) hp_dvd he0
  -- 1. Forme entière pure de (★_k) à η = 1/60 : g^20 * B^19 ≤ 2^20 * M^20 * q₀^21
  have hStar1 : (g : ℝ) ^ 20 * (B : ℝ) ^ 19 ≤ (2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21 := by
    have hraw := hJ1 n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne1
    dsimp only at hraw
    have he0_cast : (2 * P.m.factorization q₀ + 1 : ℕ) = 3 := by rw [he0]
    rw [he0_cast] at hraw
    have h19 : (1 : ℝ) - 3 * (1 / 60 : ℝ) = 19 / 20 := by norm_num
    have h21 : (1 : ℝ) + ((3 : ℕ) : ℝ) * (1 / 60 : ℝ) = 21 / 20 := by norm_num
    rw [h19, h21] at hraw
    have hrawM : (g : ℝ) * (B : ℝ) ^ (19 / 20 : ℝ) ≤ 2 * M * (q₀ : ℝ) ^ (21 / 20 : ℝ) :=
      le_trans hraw (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1M (by norm_num)) (by positivity))
    have hpow := pow_le_pow_left₀ (by positivity) hrawM 20
    have hlhs : ((g : ℝ) * (B : ℝ) ^ (19 / 20 : ℝ)) ^ 20 = (g : ℝ) ^ 20 * (B : ℝ) ^ 19 := by
      rw [mul_pow, ← Real.rpow_natCast ((B : ℝ) ^ _) 20, ← Real.rpow_mul hB_pos.le,
        show (19 / 20 : ℝ) * (20 : ℕ) = (19 : ℕ) by norm_num, Real.rpow_natCast]
    have hrhs : (2 * M * (q₀ : ℝ) ^ (21 / 20 : ℝ)) ^ 20 = (2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 20, ← Real.rpow_mul hq₀_pos.le,
        show (21 / 20 : ℝ) * (20 : ℕ) = (21 : ℕ) by norm_num, Real.rpow_natCast]
    rwa [hlhs, hrhs] at hpow
  have hB19_le : (B : ℝ) ^ 19 ≤ (2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21 := by
    have h1 : (1 : ℝ) ≤ (g : ℝ) ^ 20 := one_le_pow₀ hg_ge1
    calc (B : ℝ) ^ 19 = 1 * (B : ℝ) ^ 19 := (one_mul _).symm
      _ ≤ (g : ℝ) ^ 20 * (B : ℝ) ^ 19 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21 := hStar1
  -- 2. Forme entière pure de (★_{k+1}) pour tout r ∈ V_out
  have hStar2 : ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (B : ℝ) ^ 19 * (r : ℝ) ^ (19 * (2 * P.m.factorization r - 1)) ≤
        (2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21 := by
    intro r hrV
    have hrm := (Finset.mem_sdiff.mp hrV).1
    have hrnd := (Finset.mem_sdiff.mp hrV).2
    have hraw := hJ2 n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hrm hrnd (hne2 r hrm hrnd)
    dsimp only at hraw
    have he0_cast : (2 * P.m.factorization q₀ + 1 : ℕ) = 3 := by rw [he0]
    rw [he0_cast] at hraw
    have h19 : (1 : ℝ) - 3 * (1 / 60 : ℝ) = 19 / 20 := by norm_num
    have h21 : (1 : ℝ) + ((3 : ℕ) : ℝ) * (1 / 60 : ℝ) = 21 / 20 := by norm_num
    rw [h19, h21] at hraw
    have hrawM : (g : ℝ) * ((B : ℝ) * (r : ℝ) ^ (2 * P.m.factorization r - 1)) ^ (19 / 20 : ℝ) ≤
        2 * M * (q₀ : ℝ) ^ (21 / 20 : ℝ) :=
      le_trans hraw (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2M (by norm_num)) (by positivity))
    have hpow := pow_le_pow_left₀ (by positivity) hrawM 20
    have hlhs : ((g : ℝ) * ((B : ℝ) * (r : ℝ) ^ (2 * P.m.factorization r - 1)) ^ (19 / 20 : ℝ)) ^ 20 =
        (g : ℝ) ^ 20 * ((B : ℝ) ^ 19 * (r : ℝ) ^ (19 * (2 * P.m.factorization r - 1))) := by
      rw [mul_pow, ← Real.rpow_natCast (((B : ℝ) * _) ^ _) 20, ← Real.rpow_mul (by positivity),
        show (19 / 20 : ℝ) * (20 : ℕ) = (19 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm _ 19]
    have hrhs : (2 * M * (q₀ : ℝ) ^ (21 / 20 : ℝ)) ^ 20 = (2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 20, ← Real.rpow_mul hq₀_pos.le,
        show (21 / 20 : ℝ) * (20 : ℕ) = (21 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hlhs, hrhs] at hpow
    have h1 : (1 : ℝ) ≤ (g : ℝ) ^ 20 := one_le_pow₀ hg_ge1
    calc (B : ℝ) ^ 19 * (r : ℝ) ^ (19 * (2 * P.m.factorization r - 1))
        = 1 * ((B : ℝ) ^ 19 * (r : ℝ) ^ (19 * (2 * P.m.factorization r - 1))) := (one_mul _).symm
      _ ≤ (g : ℝ) ^ 20 * ((B : ℝ) ^ 19 * (r : ℝ) ^ (19 * (2 * P.m.factorization r - 1))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21 := hpow
  -- 3. Prouver `q₀ < 2^20 * M^8` dans TOUS les sous-cas de Cas B !
  have hq0_lt : (q₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 8 := by
    -- D'abord `q₀ ^ 2 ∣ ∏_{j ∈ univ.erase i₀} σ(q_j ^ (2 e_j))`
    have hq02_dvd_prod : q₀ ^ 2 ∣ ∏ j ∈ Finset.univ.erase i₀, σ 1 ((q j) ^ (2 * e j)) := by
      have hm_ne : P.m ≠ 0 := (m_pos_ak P).ne'
      have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
        have hm_eq : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
          rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hm_ne
        conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← pow_mul, mul_comm]
      have hσ_m2 : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
        rw [hm2_prod]
        exact sigma_prod_prime_pows_ak P.m.primeFactors (fun r ↦ 2 * P.m.factorization r)
          (fun r hr ↦ Nat.prime_of_mem_primeFactors hr)
      have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
        dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
      have hd_prod : P.index = g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) := by
        have hmul : P.p * P.index = P.p * (g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r))) := by
          rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀)]
          have hgp : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = P.p * g := hstruct.2.1.symm
          rw [hgp]; ring
        exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
      have hq02_d : q₀ ^ 2 ∣ P.index :=
        (hq₀_p.pow_dvd_iff_le_factorization (index_pos_ak P).ne').mpr (by rw [hv_e0.2.2.1])
      have hcop_g : Nat.Coprime (q₀ ^ 2) g := by
        refine Nat.Coprime.pow_left 2 ((hq₀_p.coprime_iff_not_dvd).mpr fun hd ↦ ?_)
        have h1 : q₀ ∣ q₀ ^ 2 + q₀ + 1 := by
          have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
            have h := hstruct.2.1; rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
          exact dvd_trans hd ⟨P.p, by linarith⟩
        have h2 : q₀ ∣ q₀ ^ 2 + q₀ := ⟨q₀ + 1, by ring⟩
        have h3 : q₀ ∣ 1 := (Nat.dvd_add_right h2).mp h1
        exact hq₀_p.not_dvd_one h3
      rw [hd_prod] at hq02_d
      have hq02_er := hcop_g.dvd_of_dvd_mul_left hq02_d
      have hsplit_er : P.m.primeFactors.erase q₀ =
          (P.index.primeFactors.erase q₀) ∪ (P.m.primeFactors \ P.index.primeFactors) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hne, hrm⟩
          by_cases hrd : r ∈ P.index.primeFactors
          · exact Or.inl ⟨hne, hrd⟩
          · exact Or.inr ⟨hrm, hrd⟩
        · rintro (⟨hne, hrd⟩ | ⟨hrm, hrnd⟩)
          · exact ⟨hne, (prime_mem_m_of_mem_index_ak P hrd).1⟩
          · exact ⟨fun h ↦ hrnd (h ▸ hq_d i₀), hrm⟩
      have hdisj_er : Disjoint (P.index.primeFactors.erase q₀) (P.m.primeFactors \ P.index.primeFactors) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        exact (Finset.mem_sdiff.mp hr2).2 (Finset.mem_of_mem_erase hr1)
      rw [hsplit_er, Finset.prod_union hdisj_er] at hq02_er
      have hcop_V : Nat.Coprime (q₀ ^ 2) (∏ r ∈ P.m.primeFactors \ P.index.primeFactors, σ 1 (r ^ (2 * P.m.factorization r))) := by
        refine Nat.Coprime.pow_left 2 ((hq₀_p.coprime_iff_not_dvd).mpr fun hd ↦ ?_)
        obtain ⟨r, hrV, hr_dvd⟩ := (prime_dvd_prod_iff_ak _ _ hq₀_p).mp hd
        exact hcasB r (Finset.mem_sdiff.mp hrV).1 (Finset.mem_sdiff.mp hrV).2 hr_dvd
      have hq02_d_er := hcop_V.dvd_of_dvd_mul_right hq02_er
      have himg_er : Finset.image q (Finset.univ.erase i₀) = P.index.primeFactors.erase q₀ := by
        rw [Finset.image_erase hq_inj, hq_img]
      rw [← himg_er, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)] at hq02_d_er
      exact hq02_d_er
    -- Split `q₀ ^ 2 ∣ ∏_{j ∈ univ.erase i₀} σ(q_j ^ (2 e_j))` en B1 (`a₁ = 2`) ou B2 (`a₁ = a₂ = 1`)
    have hB1_or_B2 :
        (∃ j₁ ∈ Finset.univ.erase i₀, q₀ ^ 2 ∣ σ 1 ((q j₁) ^ (2 * e j₁))) ∨
        (∃ j₁ ∈ Finset.univ.erase i₀, ∃ j₂ ∈ Finset.univ.erase i₀,
          j₁ ≠ j₂ ∧ q₀ ∣ σ 1 ((q j₁) ^ (2 * e j₁)) ∧ q₀ ∣ σ 1 ((q j₂) ^ (2 * e j₂))) := by
      have hq0_dvd_prod : q₀ ∣ ∏ j ∈ Finset.univ.erase i₀, σ 1 ((q j) ^ (2 * e j)) :=
        dvd_trans (dvd_pow_self q₀ (by decide : 2 ≠ 0)) hq02_dvd_prod
      obtain ⟨j₁, hj₁, hq0_j1⟩ := (prime_dvd_prod_iff_ak _ _ hq₀_p).mp hq0_dvd_prod
      by_cases hsq : q₀ ^ 2 ∣ σ 1 ((q j₁) ^ (2 * e j₁))
      · exact Or.inl ⟨j₁, hj₁, hsq⟩
      · right
        obtain ⟨D₁, hD1⟩ := hq0_j1
        have hq0_nd_D1 : ¬ (q₀ ∣ D₁) := fun ⟨t, ht⟩ ↦ hsq ⟨t, by rw [hD1, ht]; ring⟩
        have hsplit := (Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ σ 1 ((q j) ^ (2 * e j))) hj₁).symm
        rw [hsplit, hD1, sq] at hq02_dvd_prod
        have hq0_dvd_mul : q₀ ∣ D₁ * ∏ j ∈ (Finset.univ.erase i₀).erase j₁, σ 1 ((q j) ^ (2 * e j)) := by
          obtain ⟨t, ht⟩ := hq02_dvd_prod
          exact ⟨t, Nat.eq_of_mul_eq_mul_left hq₀_p.pos (by linarith)⟩
        have hq0_dvd_rest : q₀ ∣ ∏ j ∈ (Finset.univ.erase i₀).erase j₁, σ 1 ((q j) ^ (2 * e j)) :=
          (hq₀_p.dvd_mul.mp hq0_dvd_mul).resolve_left hq0_nd_D1
        obtain ⟨j₂, hj₂, hq0_j2⟩ := (prime_dvd_prod_iff_ak _ _ hq₀_p).mp hq0_dvd_rest
        exact ⟨j₁, hj₁, j₂, Finset.mem_of_mem_erase hj₂, (Finset.mem_erase.mp hj₂).1.symm, ⟨D₁, hD1⟩, hq0_j2⟩
    -- Auxiliaire unifié pour la fermeture B1b / B2b (tout S_act ⊆ univ.erase i₀ avec e_j = 1 et q₀ < 2 * A_prod)
    have hUnified_e1 : ∀ (S_act : Finset (Fin k)),
        S_act ⊆ Finset.univ.erase i₀ →
        (∀ j ∈ S_act, e j = 1) →
        (∀ j ∈ S_act, q₀ < 2 * (q j) ^ 2) →
        q₀ < 2 * (∏ j ∈ S_act, q j) →
        (q₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 8 := by
      intro S_act hS_sub hS_e1 hS_qt hq0_lt_2A
      set A_prod : ℕ := ∏ j ∈ S_act, q j
      set rest : Finset (Fin k) := (Finset.univ.erase i₀) \ S_act
      set B_rest : ℕ := ∏ j ∈ rest, (q j) ^ (2 * e j - 1)
      set V_out : Finset ℕ := P.m.primeFactors \ P.index.primeFactors
      set v_in : ℕ := ∏ p ∈ P.index.primeFactors, p ^ P.v.factorization p
      set v_out : ℕ := ∏ r ∈ V_out, r ^ P.m.factorization r
      have hB_eq : B = A_prod * B_rest := by
        have hdisj : Disjoint S_act rest := Finset.disjoint_sdiff
        have hunion : S_act ∪ rest = Finset.univ.erase i₀ := Finset.union_sdiff_of_subset hS_sub
        dsimp only [B, A_prod, B_rest]
        rw [← hunion, Finset.prod_union hdisj]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [hS_e1 j hj]; norm_num
      have hB_rest_pos : (0 : ℝ) < (B_rest : ℝ) :=
        Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ pow_pos (hq_p j).pos _)
      have hA_pos : (0 : ℝ) < (A_prod : ℝ) :=
        Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ (hq_p j).pos)
      have hvs := casB_v_split_and_bounds_ak hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 S_act hS_sub hS_e1
      dsimp only at hvs
      -- (Heart): g^20 * B_rest^19 < 2^39 * M^20 * q₀^2
      have hHeart : (B_rest : ℝ) ^ 19 < (2 : ℝ) ^ 39 * M ^ 20 * (q₀ : ℝ) ^ 2 := by
        have hq0_19 : (q₀ : ℝ) ^ 19 < (2 : ℝ) ^ 19 * (A_prod : ℝ) ^ 19 := by
          have h1 : (q₀ : ℝ) < 2 * (A_prod : ℝ) := by exact_mod_cast hq0_lt_2A
          have h2 := pow_lt_pow_left₀ h1 hq₀_pos.le (by decide : 19 ≠ 0)
          rwa [mul_pow] at h2
        have hB19_split : (A_prod : ℝ) ^ 19 * (B_rest : ℝ) ^ 19 ≤ (2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21 := by
          have hcast : (B : ℝ) = (A_prod : ℝ) * (B_rest : ℝ) := by exact_mod_cast hB_eq
          rw [hcast, mul_pow] at hB19_le; exact hB19_le
        have hmul : (q₀ : ℝ) ^ 19 * (B_rest : ℝ) ^ 19 < (2 : ℝ) ^ 39 * M ^ 20 * (q₀ : ℝ) ^ 21 := by
          calc (q₀ : ℝ) ^ 19 * (B_rest : ℝ) ^ 19
              < ((2 : ℝ) ^ 19 * (A_prod : ℝ) ^ 19) * (B_rest : ℝ) ^ 19 :=
                mul_lt_mul_of_pos_right hq0_19 (pow_pos hB_rest_pos 19)
            _ = (2 : ℝ) ^ 19 * ((A_prod : ℝ) ^ 19 * (B_rest : ℝ) ^ 19) := by ring
            _ ≤ (2 : ℝ) ^ 19 * ((2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21) :=
                mul_le_mul_of_nonneg_left hB19_split (by positivity)
            _ = (2 : ℝ) ^ 39 * M ^ 20 * (q₀ : ℝ) ^ 21 := by ring
        have hrew : (2 : ℝ) ^ 39 * M ^ 20 * (q₀ : ℝ) ^ 21 =
            ((2 : ℝ) ^ 39 * M ^ 20 * (q₀ : ℝ) ^ 2) * (q₀ : ℝ) ^ 19 := by ring
        rw [hrew, mul_comm ((q₀ : ℝ) ^ 19)] at hmul
        exact lt_of_mul_lt_mul_right hmul (pow_nonneg hq₀_pos.le 19)
      -- Split: ∃ j ∈ S_act, q j ∣ ∏_{r ∈ V_out} σ(r^(2 e_r)) ou non
      by_cases hhit : ∃ j ∈ S_act, q j ∣ ∏ r ∈ V_out, σ 1 (r ^ (2 * P.m.factorization r))
      · -- Branche (ii) : ∃ r ∈ V_out, q_t ∣ σ(r^(2 e_r)) ⇒ Fin (k + 1) ferme avec q₀^11 < 2^213 * M^80 !
        obtain ⟨j_t, hj_t, hqt_dvd_W⟩ := hhit
        obtain ⟨r, hrV, hqt_dvd_r⟩ := (prime_dvd_prod_iff_ak V_out _ (hq_p j_t)).mp hqt_dvd_W
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hrV).1
        have her_pos : 1 ≤ P.m.factorization r :=
          (hr_p.dvd_iff_one_le_factorization (m_pos_ak P).ne').mp
            (Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hrV).1)
        have hqt_lt_2r : q j_t < 2 * r ^ (2 * P.m.factorization r) :=
          dvd_sigma_lt_two_mul_pow_ak hr_p hqt_dvd_r
        have hq0_lt_8r4 : (q₀ : ℝ) < 8 * ((r : ℝ) ^ (2 * P.m.factorization r - 1)) ^ 4 := by
          have hnat : q₀ < 8 * (r ^ (2 * P.m.factorization r - 1)) ^ 4 := by
            have h1 := hS_qt j_t hj_t
            have h2 : (q j_t) ^ 2 < (2 * r ^ (2 * P.m.factorization r)) ^ 2 := Nat.pow_lt_pow_left hqt_lt_2r (by decide)
            have h3 : r ^ (2 * P.m.factorization r) ≤ (r ^ (2 * P.m.factorization r - 1)) ^ 2 := by
              rw [← pow_mul]; exact Nat.pow_le_pow_right hr_p.pos (by omega)
            have h4 : (r ^ (2 * P.m.factorization r)) ^ 2 ≤ ((r ^ (2 * P.m.factorization r - 1)) ^ 2) ^ 2 :=
              Nat.pow_le_pow_left h3 2
            calc q₀ < 2 * (q j_t) ^ 2 := h1
              _ < 2 * (2 * r ^ (2 * P.m.factorization r)) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by decide)
              _ = 8 * (r ^ (2 * P.m.factorization r)) ^ 2 := by ring
              _ ≤ 8 * ((r ^ (2 * P.m.factorization r - 1)) ^ 2) ^ 2 := Nat.mul_le_mul_left 8 h4
              _ = 8 * (r ^ (2 * P.m.factorization r - 1)) ^ 4 := by ring
          exact_mod_cast hnat
        have hq0_5 : (q₀ : ℝ) ^ 5 < (2 : ℝ) ^ 7 * ((B : ℝ) * (r : ℝ) ^ (2 * P.m.factorization r - 1)) ^ 4 := by
          have hA_le_B : (A_prod : ℝ) ≤ (B : ℝ) := by
            have h1 : A_prod ≤ B := by
              rw [hB_eq]; exact Nat.le_mul_of_pos_right A_prod (Finset.prod_pos fun j _ ↦ pow_pos (hq_p j).pos _)
            exact_mod_cast h1
          have hq0_4 : (q₀ : ℝ) ^ 4 < 16 * (B : ℝ) ^ 4 := by
            have hA_lt : (q₀ : ℝ) < 2 * (A_prod : ℝ) := by exact_mod_cast hq0_lt_2A
            have h1 : (q₀ : ℝ) < 2 * (B : ℝ) := by linarith
            have h2 := pow_lt_pow_left₀ h1 hq₀_pos.le (by decide : 4 ≠ 0)
            simpa only [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] using h2
          calc (q₀ : ℝ) ^ 5 = (q₀ : ℝ) ^ 4 * (q₀ : ℝ) := by ring
            _ < (16 * (B : ℝ) ^ 4) * (8 * ((r : ℝ) ^ (2 * P.m.factorization r - 1)) ^ 4) :=
                mul_lt_mul'' hq0_4 hq0_lt_8r4 (by positivity) (by positivity)
            _ = (2 : ℝ) ^ 7 * ((B : ℝ) * (r : ℝ) ^ (2 * P.m.factorization r - 1)) ^ 4 := by ring
        have hq0_95 : (q₀ : ℝ) ^ 95 < (2 : ℝ) ^ 213 * M ^ 80 * (q₀ : ℝ) ^ 84 := by
          have hp19 := pow_lt_pow_left₀ hq0_5 (by positivity) (by decide : 19 ≠ 0)
          have hS2 := hStar2 r hrV
          have hS2_4 := pow_le_pow_left₀ (by positivity) hS2 4
          have hpow_r : ((r : ℝ) ^ (2 * P.m.factorization r - 1)) ^ 19 =
              (r : ℝ) ^ (19 * (2 * P.m.factorization r - 1)) := by rw [← pow_mul, mul_comm]
          calc (q₀ : ℝ) ^ 95 = ((q₀ : ℝ) ^ 5) ^ 19 := by ring
            _ < ((2 : ℝ) ^ 7 * ((B : ℝ) * (r : ℝ) ^ (2 * P.m.factorization r - 1)) ^ 4) ^ 19 := hp19
            _ = (2 : ℝ) ^ 133 * ((B : ℝ) ^ 19 * (r : ℝ) ^ (19 * (2 * P.m.factorization r - 1))) ^ 4 := by
                rw [← hpow_r]; generalize (r : ℝ) ^ (2 * P.m.factorization r - 1) = Rr; generalize (2 : ℝ) = two; ring
            _ ≤ (2 : ℝ) ^ 133 * ((2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21) ^ 4 :=
                mul_le_mul_of_nonneg_left hS2_4 (by positivity)
            _ = (2 : ℝ) ^ 213 * M ^ 80 * (q₀ : ℝ) ^ 84 := by generalize (2 : ℝ) = two; ring
        have hq0_11 : (q₀ : ℝ) ^ 11 < ((2 : ℝ) ^ 20 * M ^ 8) ^ 11 := by
          have hcancel : (q₀ : ℝ) ^ 11 < (2 : ℝ) ^ 213 * M ^ 80 := by
            have hrew1 : (q₀ : ℝ) ^ 95 = (q₀ : ℝ) ^ 11 * (q₀ : ℝ) ^ 84 := by ring
            rw [hrew1] at hq0_95
            exact lt_of_mul_lt_mul_right hq0_95 (pow_nonneg hq₀_pos.le 84)
          have hle : (2 : ℝ) ^ 213 * M ^ 80 ≤ ((2 : ℝ) ^ 20 * M ^ 8) ^ 11 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide : 213 ≤ 20 * 11))
              (pow_le_pow_right₀ hM1 (by decide : 80 ≤ 8 * 11)) (by positivity) (by positivity)
          exact lt_of_lt_of_le hcancel hle
        exact lt_of_pow_lt_pow_left₀ 11 (by positivity) hq0_11
      · -- Branche (i) : aucun q_j (j ∈ S_act) ne divise W ⇒ v_out^2 ≤ B_rest^2 ⇒ q₀^11 < 2^156 * M^80 !
        push Not at hhit
        have hvout_le_Brest2 : v_out ^ 2 ≤ B_rest ^ 2 := by
          refine hvs.2.2.2.2.2.2.2 ?_ hhit
          rintro ⟨r, hrV, hr_dvd⟩
          exact hcasB r (Finset.mem_sdiff.mp hrV).1 (Finset.mem_sdiff.mp hrV).2 hr_dvd
        have hq02_lt : (q₀ : ℝ) ^ 2 < 2 * (g : ℝ) * (B : ℝ) * (B_rest : ℝ) ^ 3 := by
          have hnat : q₀ ^ 2 < 2 * g * B * B_rest ^ 3 := by
            have h2g : q₀ ^ 2 < 2 * g * P.s * P.v ^ 2 := by linarith [hv_e0.2.2.2.1]
            have hv2_le : P.v ^ 2 ≤ B_rest ^ 3 := by
              rw [hvs.1, mul_pow]
              calc v_in ^ 2 * v_out ^ 2 ≤ B_rest * B_rest ^ 2 := Nat.mul_le_mul hvs.2.2.1 hvout_le_Brest2
                _ = B_rest ^ 3 := by ring
            calc q₀ ^ 2 < 2 * g * P.s * P.v ^ 2 := h2g
              _ ≤ 2 * g * B * B_rest ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 * g) hvs.2.1) hv2_le
          exact_mod_cast hnat
        have hq0_38 : (q₀ : ℝ) ^ 38 < (2 : ℝ) ^ 156 * M ^ 80 * (q₀ : ℝ) ^ 27 := by
          have hp19 := pow_lt_pow_left₀ hq02_lt (by positivity) (by decide : 19 ≠ 0)
          have hg19_le : (g : ℝ) ^ 19 ≤ (g : ℝ) ^ 20 := pow_le_pow_right₀ hg_ge1 (by decide)
          have hHeart3 := pow_lt_pow_left₀ hHeart (by positivity) (by decide : 3 ≠ 0)
          calc (q₀ : ℝ) ^ 38 = ((q₀ : ℝ) ^ 2) ^ 19 := by ring
            _ < (2 * (g : ℝ) * (B : ℝ) * (B_rest : ℝ) ^ 3) ^ 19 := hp19
            _ = (2 : ℝ) ^ 19 * ((g : ℝ) ^ 19 * (B : ℝ) ^ 19) * ((B_rest : ℝ) ^ 19) ^ 3 := by ring
            _ ≤ (2 : ℝ) ^ 19 * ((g : ℝ) ^ 20 * (B : ℝ) ^ 19) * ((B_rest : ℝ) ^ 19) ^ 3 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg19_le (by positivity)) (by positivity))
                  (by positivity)
            _ ≤ (2 : ℝ) ^ 19 * ((2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21) * ((B_rest : ℝ) ^ 19) ^ 3 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStar1 (by positivity)) (by positivity)
            _ < (2 : ℝ) ^ 19 * ((2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21) * ((2 : ℝ) ^ 39 * M ^ 20 * (q₀ : ℝ) ^ 2) ^ 3 :=
                mul_lt_mul_of_pos_left hHeart3 (by positivity)
            _ = (2 : ℝ) ^ 156 * M ^ 80 * (q₀ : ℝ) ^ 27 := by generalize (2 : ℝ) = two; ring
        have hq0_11 : (q₀ : ℝ) ^ 11 < ((2 : ℝ) ^ 20 * M ^ 8) ^ 11 := by
          have hcancel : (q₀ : ℝ) ^ 11 < (2 : ℝ) ^ 156 * M ^ 80 := by
            have hrew : (q₀ : ℝ) ^ 38 = (q₀ : ℝ) ^ 11 * (q₀ : ℝ) ^ 27 := by ring
            rw [hrew] at hq0_38
            exact lt_of_mul_lt_mul_right hq0_38 (pow_nonneg hq₀_pos.le 27)
          have hle : (2 : ℝ) ^ 156 * M ^ 80 ≤ ((2 : ℝ) ^ 20 * M ^ 8) ^ 11 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide : 156 ≤ 20 * 11))
              (pow_le_pow_right₀ hM1 (by decide : 80 ≤ 8 * 11)) (by positivity) (by positivity)
          exact lt_of_lt_of_le hcancel hle
        exact lt_of_pow_lt_pow_left₀ 11 (by positivity) hq0_11
    -- Maintenant on dispatche sur B1 (`a₁ = 2`) vs B2 (`a₁ = a₂ = 1`) !
    rcases hB1_or_B2 with ⟨j₁, hj₁, hq02_j1⟩ | ⟨j₁, hj₁, j₂, hj₂, hj12, hq0_j1, hq0_j2⟩
    · -- Subcase B1 : q₀ ^ 2 ∣ σ(q₁ ^ (2 e₁))
      rcases (by have := he_pos j₁; omega : e j₁ = 1 ∨ 2 ≤ e j₁) with he1 | he1_ge2
      · -- B1b (`e₁ = 1`) : appliquer `hUnified_e1 {j₁}` !
        have hq02_lt : q₀ ^ 2 < 2 * (q j₁) ^ 2 := by
          have h := dvd_sigma_lt_two_mul_pow_ak (hq_p j₁) hq02_j1
          rwa [he1, mul_one] at h
        refine hUnified_e1 {j₁} (Finset.singleton_subset_iff.mpr hj₁)
          (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact he1)
          (fun j hj ↦ by
            rw [Finset.mem_singleton.mp hj]
            have hq0_1 : 1 ≤ q₀ := hq₀_p.one_le
            have : q₀ ≤ q₀ ^ 2 := Nat.le_self_pow (by decide) q₀
            omega)
          ?_
        rw [Finset.prod_singleton]
        by_contra h; push Not at h
        have hsq : (2 * q j₁) ^ 2 ≤ q₀ ^ 2 := Nat.pow_le_pow_left h 2
        have : 2 * (q j₁) ^ 2 ≤ (2 * q j₁) ^ 2 := by nlinarith
        omega
      · -- B1a (`2 ≤ e₁`) : q₀^6 < 8 * B^4 ⇒ q₀^30 < 2^137 * M^80 ⇒ q₀ < 2^20 * M^8 !
        have hq06_lt : (q₀ : ℝ) ^ 6 < 8 * (B : ℝ) ^ 4 := by
          have hnat : q₀ ^ 6 < 8 * B ^ 4 := by
            have h1 : q₀ ^ 2 < 2 * (q j₁) ^ (2 * e j₁) := dvd_sigma_lt_two_mul_pow_ak (hq_p j₁) hq02_j1
            have h2 : (q₀ ^ 2) ^ 3 < (2 * (q j₁) ^ (2 * e j₁)) ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
            have h3 : ((q j₁) ^ (2 * e j₁)) ^ 3 ≤ ((q j₁) ^ (2 * e j₁ - 1)) ^ 4 := by
              rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (hq_p j₁).pos (by omega)
            have h4 : (q j₁) ^ (2 * e j₁ - 1) ≤ B :=
              Nat.le_of_dvd hB_pos_nat (Finset.dvd_prod_of_mem (fun j ↦ (q j) ^ (2 * e j - 1)) hj₁)
            calc q₀ ^ 6 = (q₀ ^ 2) ^ 3 := by ring
              _ < (2 * (q j₁) ^ (2 * e j₁)) ^ 3 := h2
              _ = 8 * ((q j₁) ^ (2 * e j₁)) ^ 3 := by ring
              _ ≤ 8 * ((q j₁) ^ (2 * e j₁ - 1)) ^ 4 := Nat.mul_le_mul_left 8 h3
              _ ≤ 8 * B ^ 4 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h4 4)
          exact_mod_cast hnat
        have hq0_114 : (q₀ : ℝ) ^ 114 < (2 : ℝ) ^ 137 * M ^ 80 * (q₀ : ℝ) ^ 84 := by
          have hp19 := pow_lt_pow_left₀ hq06_lt (by positivity) (by decide : 19 ≠ 0)
          have hB4 := pow_le_pow_left₀ (by positivity) hB19_le 4
          calc (q₀ : ℝ) ^ 114 = ((q₀ : ℝ) ^ 6) ^ 19 := by ring
            _ < (8 * (B : ℝ) ^ 4) ^ 19 := hp19
            _ = (2 : ℝ) ^ 57 * ((B : ℝ) ^ 19) ^ 4 := by
                rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]; generalize (2 : ℝ) = two; ring
            _ ≤ (2 : ℝ) ^ 57 * ((2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21) ^ 4 :=
                mul_le_mul_of_nonneg_left hB4 (by positivity)
            _ = (2 : ℝ) ^ 137 * M ^ 80 * (q₀ : ℝ) ^ 84 := by generalize (2 : ℝ) = two; ring
        have hq0_30 : (q₀ : ℝ) ^ 30 < ((2 : ℝ) ^ 20 * M ^ 8) ^ 30 := by
          have hcancel : (q₀ : ℝ) ^ 30 < (2 : ℝ) ^ 137 * M ^ 80 := by
            have hrew : (q₀ : ℝ) ^ 114 = (q₀ : ℝ) ^ 30 * (q₀ : ℝ) ^ 84 := by ring
            rw [hrew] at hq0_114
            exact lt_of_mul_lt_mul_right hq0_114 (pow_nonneg hq₀_pos.le 84)
          have hle : (2 : ℝ) ^ 137 * M ^ 80 ≤ ((2 : ℝ) ^ 20 * M ^ 8) ^ 30 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide : 137 ≤ 20 * 30))
              (pow_le_pow_right₀ hM1 (by decide : 80 ≤ 8 * 30)) (by positivity) (by positivity)
          exact lt_of_lt_of_le hcancel hle
        exact lt_of_pow_lt_pow_left₀ 30 (by positivity) hq0_30
    · -- Subcase B2 : q₀ ∣ σ(q₁ ^ (2 e₁)) ∧ q₀ ∣ σ(q₂ ^ (2 e₂))
      by_cases he12 : e j₁ = 1 ∧ e j₂ = 1
      · -- B2b (`e₁ = 1 ∧ e₂ = 1`) : appliquer `hUnified_e1 {j₁, j₂}` !
        have hq0_lt1 : q₀ < 2 * (q j₁) ^ 2 := by
          have h := dvd_sigma_lt_two_mul_pow_ak (hq_p j₁) hq0_j1; rwa [he12.1, mul_one] at h
        have hq0_lt2 : q₀ < 2 * (q j₂) ^ 2 := by
          have h := dvd_sigma_lt_two_mul_pow_ak (hq_p j₂) hq0_j2; rwa [he12.2, mul_one] at h
        refine hUnified_e1 {j₁, j₂} (by intro j hj; rcases Finset.mem_insert.mp hj with rfl | h2; exact hj₁; rw [Finset.mem_singleton.mp h2]; exact hj₂)
          (fun j hj ↦ by rcases Finset.mem_insert.mp hj with rfl | h2; exact he12.1; rw [Finset.mem_singleton.mp h2]; exact he12.2)
          (fun j hj ↦ by rcases Finset.mem_insert.mp hj with rfl | h2; exact hq0_lt1; rw [Finset.mem_singleton.mp h2]; exact hq0_lt2)
          ?_
        rw [Finset.prod_pair hj12]
        have hmul : q₀ ^ 2 < (2 * (q j₁ * q j₂)) ^ 2 := by
          have h1 := Nat.mul_lt_mul'' hq0_lt1 hq0_lt2
          calc q₀ ^ 2 = q₀ * q₀ := sq q₀
            _ < 2 * (q j₁) ^ 2 * (2 * (q j₂) ^ 2) := h1
            _ = (2 * (q j₁ * q j₂)) ^ 2 := by ring
        by_contra h; push Not at h; have := Nat.pow_le_pow_left h 2; omega
      · -- B2a (`2 ≤ e₁ ∨ 2 ≤ e₂`) : q₀^5 < 32 * B^4 ⇒ q₀^11 < 2^175 * M^80 ⇒ q₀ < 2^20 * M^8 !
        have hB2a_core : ∀ {i₁ i₂ : Fin k}, i₁ ∈ Finset.univ.erase i₀ → i₂ ∈ Finset.univ.erase i₀ →
            i₁ ≠ i₂ → 2 ≤ e i₁ → q₀ ∣ σ 1 ((q i₁) ^ (2 * e i₁)) → q₀ ∣ σ 1 ((q i₂) ^ (2 * e i₂)) →
            (q₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 8 := by
          intro i₁ i₂ hi₁ hi₂ hi12 hei1 h1 h2
          have hq05_lt : (q₀ : ℝ) ^ 5 < 32 * (B : ℝ) ^ 4 := by
            have hnat : q₀ ^ 5 < 32 * B ^ 4 := by
              have hlt1 : q₀ < 2 * (q i₁) ^ (2 * e i₁) := dvd_sigma_lt_two_mul_pow_ak (hq_p i₁) h1
              have hlt2 : q₀ < 2 * (q i₂) ^ (2 * e i₂) := dvd_sigma_lt_two_mul_pow_ak (hq_p i₂) h2
              have hp1 : q₀ ^ 3 < 8 * ((q i₁) ^ (2 * e i₁ - 1)) ^ 4 := by
                have hc := Nat.pow_lt_pow_left hlt1 (by decide : 3 ≠ 0)
                have hle : ((q i₁) ^ (2 * e i₁)) ^ 3 ≤ ((q i₁) ^ (2 * e i₁ - 1)) ^ 4 := by
                  rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (hq_p i₁).pos (by omega)
                calc q₀ ^ 3 < (2 * (q i₁) ^ (2 * e i₁)) ^ 3 := hc
                  _ = 8 * ((q i₁) ^ (2 * e i₁)) ^ 3 := by ring
                  _ ≤ 8 * ((q i₁) ^ (2 * e i₁ - 1)) ^ 4 := Nat.mul_le_mul_left 8 hle
              have hp2 : q₀ ^ 2 < 4 * ((q i₂) ^ (2 * e i₂ - 1)) ^ 4 := by
                have hc := Nat.pow_lt_pow_left hlt2 (by decide : 2 ≠ 0)
                have hei2 := he_pos i₂
                have hle : ((q i₂) ^ (2 * e i₂)) ^ 2 ≤ ((q i₂) ^ (2 * e i₂ - 1)) ^ 4 := by
                  rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (hq_p i₂).pos (by omega)
                calc q₀ ^ 2 < (2 * (q i₂) ^ (2 * e i₂)) ^ 2 := hc
                  _ = 4 * ((q i₂) ^ (2 * e i₂)) ^ 2 := by ring
                  _ ≤ 4 * ((q i₂) ^ (2 * e i₂ - 1)) ^ 4 := Nat.mul_le_mul_left 4 hle
              have hprod_le_B : (q i₁) ^ (2 * e i₁ - 1) * (q i₂) ^ (2 * e i₂ - 1) ≤ B := by
                have hsub : ({i₁, i₂} : Finset (Fin k)) ⊆ Finset.univ.erase i₀ := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | h'; exact hi₁; rw [Finset.mem_singleton.mp h']; exact hi₂
                have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun j ↦ (q j) ^ (2 * e j - 1)) hsub
                rw [Finset.prod_pair hi12] at hdvd
                exact Nat.le_of_dvd hB_pos_nat hdvd
              calc q₀ ^ 5 = q₀ ^ 3 * q₀ ^ 2 := by ring
                _ < (8 * ((q i₁) ^ (2 * e i₁ - 1)) ^ 4) * (4 * ((q i₂) ^ (2 * e i₂ - 1)) ^ 4) :=
                    Nat.mul_lt_mul'' hp1 hp2
                _ = 32 * ((q i₁) ^ (2 * e i₁ - 1) * (q i₂) ^ (2 * e i₂ - 1)) ^ 4 := by ring
                _ ≤ 32 * B ^ 4 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hprod_le_B 4)
            exact_mod_cast hnat
          have hq0_95 : (q₀ : ℝ) ^ 95 < (2 : ℝ) ^ 175 * M ^ 80 * (q₀ : ℝ) ^ 84 := by
            have hp19 := pow_lt_pow_left₀ hq05_lt (by positivity) (by decide : 19 ≠ 0)
            have hB4 := pow_le_pow_left₀ (by positivity) hB19_le 4
            calc (q₀ : ℝ) ^ 95 = ((q₀ : ℝ) ^ 5) ^ 19 := by ring
              _ < (32 * (B : ℝ) ^ 4) ^ 19 := hp19
              _ = (2 : ℝ) ^ 95 * ((B : ℝ) ^ 19) ^ 4 := by
                  rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]; generalize (2 : ℝ) = two; ring
              _ ≤ (2 : ℝ) ^ 95 * ((2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21) ^ 4 :=
                  mul_le_mul_of_nonneg_left hB4 (by positivity)
              _ = (2 : ℝ) ^ 175 * M ^ 80 * (q₀ : ℝ) ^ 84 := by generalize (2 : ℝ) = two; ring
          have hq0_11 : (q₀ : ℝ) ^ 11 < ((2 : ℝ) ^ 20 * M ^ 8) ^ 11 := by
            have hcancel : (q₀ : ℝ) ^ 11 < (2 : ℝ) ^ 175 * M ^ 80 := by
              have hrew : (q₀ : ℝ) ^ 95 = (q₀ : ℝ) ^ 11 * (q₀ : ℝ) ^ 84 := by ring
              rw [hrew] at hq0_95
              exact lt_of_mul_lt_mul_right hq0_95 (pow_nonneg hq₀_pos.le 84)
            have hle : (2 : ℝ) ^ 175 * M ^ 80 ≤ ((2 : ℝ) ^ 20 * M ^ 8) ^ 11 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide : 175 ≤ 20 * 11))
                (pow_le_pow_right₀ hM1 (by decide : 80 ≤ 8 * 11)) (by positivity) (by positivity)
            exact lt_of_lt_of_le hcancel hle
          exact lt_of_pow_lt_pow_left₀ 11 (by positivity) hq0_11
        rcases (by have := he_pos j₁; have := he_pos j₂; omega : 2 ≤ e j₁ ∨ 2 ≤ e j₂) with hge1 | hge2
        · exact hB2a_core hj₁ hj₂ hj12 hge1 hq0_j1 hq0_j2
        · exact hB2a_core hj₂ hj₁ hj12.symm hge2 hq0_j2 hq0_j1
  -- 4. Conclusion unifiée : B < 2^24 * M^10, rad(d) ≤ q₀ * B < 2^44 * M^18, n < B_fin !
  have hB_lt : (B : ℝ) < (2 : ℝ) ^ 24 * M ^ 10 := by
    have hB19 : (B : ℝ) ^ 19 < ((2 : ℝ) ^ 24 * M ^ 10) ^ 19 := by
      have hq21 := pow_lt_pow_left₀ hq0_lt hq₀_pos.le (by decide : 21 ≠ 0)
      have h1 : (B : ℝ) ^ 19 < (2 : ℝ) ^ 440 * M ^ 188 := by
        calc (B : ℝ) ^ 19 ≤ (2 : ℝ) ^ 20 * M ^ 20 * (q₀ : ℝ) ^ 21 := hB19_le
          _ < (2 : ℝ) ^ 20 * M ^ 20 * ((2 : ℝ) ^ 20 * M ^ 8) ^ 21 :=
              mul_lt_mul_of_pos_left hq21 (by positivity)
          _ = (2 : ℝ) ^ 440 * M ^ 188 := by generalize (2 : ℝ) = two; ring
      have h2 : (2 : ℝ) ^ 440 * M ^ 188 ≤ ((2 : ℝ) ^ 24 * M ^ 10) ^ 19 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide : 440 ≤ 24 * 19))
          (pow_le_pow_right₀ hM1 (by decide : 188 ≤ 10 * 19)) (by positivity) (by positivity)
      exact lt_of_lt_of_le h1 h2
    exact lt_of_pow_lt_pow_left₀ 19 (by positivity) hB19
  have hrad_le_qB : radical P.index ≤ q₀ * B := by
    have hrad_eq : radical P.index = q₀ * ∏ j ∈ Finset.univ.erase i₀, q j := by
      unfold radical
      rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy),
        ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)]
    rw [hrad_eq]
    refine Nat.mul_le_mul_left q₀ (Finset.prod_le_prod fun j _ ↦ ?_)
    have hej := he_pos j
    simpa only [pow_one] using Nat.pow_le_pow_right (hq_p j).pos (by omega : 1 ≤ 2 * e j - 1)
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 44 * M ^ 18 := by
    calc (radical P.index : ℝ) ≤ (q₀ : ℝ) * (B : ℝ) := by exact_mod_cast hrad_le_qB
      _ < ((2 : ℝ) ^ 20 * M ^ 8) * ((2 : ℝ) ^ 24 * M ^ 10) := mul_lt_mul'' hq0_lt hB_lt hq₀_pos.le hB_pos.le
      _ = (2 : ℝ) ^ 44 * M ^ 18 := by ring
  have hrad_nat : radical P.index ≤ Nat.ceil ((2 : ℝ) ^ 44 * M ^ 18) :=
    Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _))
  exact ⟨hrad_lt, hB_fin n hodd hperf P hrad_nat⟩

/-- **Thm 4 (FERMETURE 100 % DE `e₀ = 1` TOUT `k : ℕ`, TOUT `g ≥ 1`)** :
Combine `T17-D` (`lock_c_any_k_e0_one_extra_v_prime_of_joint_radical`, Cas A) + `Thm 3` (`Cas B`). -/
theorem lock_c_any_k_e0_one_complete_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly_std : MvPolynomial (Fin k) ℚ) (Poly_ext : MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_A : MvPolynomial (Fin (k + 1)) ℚ) (B_fin : ℕ),
      Poly_std ≠ 0 ∧ Poly_ext ≠ 0 ∧ Poly_A ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        MvPolynomial.aeval (stdDPoint P q) Poly_std ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (stdDExtraPoint P q r) Poly_ext ≠ 0) →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A ≠ 0) →
        n < B_fin := by
  classical
  obtain ⟨Poly_A, _, B_A, hPA_ne, _, hA⟩ := lock_c_any_k_e0_one_extra_v_prime_of_joint_radical hJ k
  obtain ⟨Poly_std, Poly_ext, _, B_B, hPs_ne, hPe_ne, _, hB⟩ := lock_c_any_k_e0_one_casB_complete_of_joint_radical hJ k
  refine ⟨Poly_std, Poly_ext, Poly_A, max B_A B_B, hPs_ne, hPe_ne, hPA_ne,
    fun n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he0 hne_std hne_ext hne_A ↦ ?_⟩
  by_cases hcasA : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧ q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))
  · obtain ⟨r, hrm, hrnd, hq0_dvd⟩ := hcasA
    exact lt_of_lt_of_le (hA n ho hp P q i₀ r hα1 hq_inj hq_img hp_dvd he0 hrm hrnd hq0_dvd
      (hne_A r hrm hrnd hq0_dvd)).2 (le_max_left _ _)
  · push Not at hcasA
    exact lt_of_lt_of_le (hB n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he0 hcasA hne_std hne_ext).2 (le_max_right _ _)

/-- **Thm 5 (Enveloppe uniforme `k ≤ K_d` pour `e₀ = 1`)**. -/
theorem lock_c_bounded_omega_d_e0_one_uniform_bound
    (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly_std : ∀ k, MvPolynomial (Fin k) ℚ) (Poly_ext : ∀ k, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_A : ∀ k, MvPolynomial (Fin (k + 1)) ℚ) (B_fin : ℕ),
      (∀ k, Poly_std k ≠ 0) ∧ (∀ k, Poly_ext k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → k ≤ K_d → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        MvPolynomial.aeval (stdDPoint P q) (Poly_std k) ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (stdDExtraPoint P q r) (Poly_ext k) ≠ 0) →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        n < B_fin := by
  classical
  let h := fun k ↦ lock_c_any_k_e0_one_complete_of_joint_radical hJ k
  let Poly_std : ∀ k, MvPolynomial (Fin k) ℚ := fun k ↦ (h k).choose
  let Poly_ext : ∀ k, MvPolynomial (Fin (k + 1)) ℚ := fun k ↦ (h k).choose_spec.choose
  let Poly_A : ∀ k, MvPolynomial (Fin (k + 1)) ℚ := fun k ↦ (h k).choose_spec.choose_spec.choose
  let B_fn : ℕ → ℕ := fun k ↦ (h k).choose_spec.choose_spec.choose_spec.choose
  set B_fin : ℕ := (Finset.range (K_d + 1)).sup B_fn
  refine ⟨Poly_std, Poly_ext, Poly_A, B_fin,
    fun k ↦ (h k).choose_spec.choose_spec.choose_spec.choose_spec.1,
    fun k ↦ (h k).choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    fun k ↦ (h k).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1,
    fun n ho hp P k q i₀ hα1 hk_le hq_inj hq_img hp_dvd he0 hne1 hne2 hne3 ↦ ?_⟩
  have hlt := (h k).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he0 hne1 hne2 hne3
  have hle : B_fn k ≤ B_fin := Finset.le_sup (f := B_fn) (Finset.mem_range.mpr (by omega))
  exact lt_of_lt_of_le hlt hle

/-! ### Bloc 3 : THÉORÈME GLOBAL `ω(P.index) ≤ K_d` — ZÉRO VERROU RÉSIDUEL, ZÉRO `Poly_plane` ! -/

/-- **Thm 6 (CLÔTURE TOTALE DE `ω(P.index) ≤ K_d` SOUS `JointRadicalBoundStmt` SEUL — ZÉRO VERROU RÉSIDUEL !)** :
Pour TOUT `K_d : ℕ`, sous `JointRadicalBoundStmt` SEUL (sans `(K, hABC)` séparé, sans `Poly_plane` !),
TOUT nombre parfait impair vérifiant **`omega P.index ≤ K_d`** (TOUS `P.α ≥ 1`, TOUS `e₀ ≥ 1`, TOUS `g ≥ 1`,
TOUS `ω(m), ω(v)`, bande Dris incluse !) échappant aux hypersurfaces propres vérifie **`n < B`** ! -/
theorem odd_perfect_bounded_omega_d_complete_of_joint_radical
    (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly_3A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_std : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_ext : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (B : ℕ),
      (∀ k, Poly_3A k ≠ 0) ∧ (∀ k, Poly_std k ≠ 0) ∧ (∀ k, Poly_ext k ≠ 0) ∧
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ),
          k ≤ K_d →
          Function.Injective q →
          Finset.image q Finset.univ = P.index.primeFactors →
          (5 ≤ P.α →
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1))) (stdDPoint P q))
              (Poly_3A k) ≠ 0) →
          (P.α = 1 → MvPolynomial.aeval (stdDPoint P q) (Poly_std k) ≠ 0) →
          (P.α = 1 → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            MvPolynomial.aeval (stdDExtraPoint P q r) (Poly_ext k) ≠ 0) →
          (P.α = 1 → ∀ i₀ : Fin k, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
            MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0) →
          (P.α = 1 → ∀ i₀ : Fin k, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
            ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
            MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
          n < B := by
  classical
  obtain ⟨Poly_3A, B_3A, hP3A_ne, h3A⟩ := lock_c_alpha_ge_five_bounded_omega_d_bound hJ K_d
  obtain ⟨P_3E, B_3E, hP3E_ne, h3E⟩ := lock_c_bounded_omega_d_e0_ge_three_uniform_bound hJ K_d
  obtain ⟨P_2B, P_2A, B_2, hP2B_ne, hP2A_ne, h2⟩ := lock_c_bounded_omega_d_e0_two_uniform_bound hJ K_d
  obtain ⟨Poly_std, Poly_ext, P_1A, B_1, hPs_ne, hPe_ne, hP1A_ne, h1⟩ :=
    lock_c_bounded_omega_d_e0_one_uniform_bound hJ K_d
  let Poly_B : ∀ k, MvPolynomial (Fin k) ℚ := fun k ↦ P_3E k * P_2B k
  let Poly_A : ∀ k, MvPolynomial (Fin (k + 1)) ℚ := fun k ↦ P_2A k * P_1A k
  set B : ℕ := max (max B_3A B_3E) (max B_2 B_1)
  refine ⟨Poly_3A, Poly_std, Poly_ext, Poly_B, Poly_A, B,
    hP3A_ne, hPs_ne, hPe_ne,
    fun k ↦ mul_ne_zero (hP3E_ne k) (hP2B_ne k),
    fun k ↦ mul_ne_zero (hP2A_ne k) (hP1A_ne k),
    fun n ho hp P k q hk_le hq_inj hq_img hne_3A hne_std hne_ext hne_B hne_A ↦ ?_⟩
  rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
  · obtain ⟨q₀, hq₀_m, hp_dvd, _⟩ := alpha_one_unique_euler_generator n ho hp P hα1
    have hq₀_d : q₀ ∈ P.index.primeFactors := by
      have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n ho hp P hα1 q₀ hq₀_m hp_dvd).2.2.1
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd, (index_pos_ak P).ne'⟩
    obtain ⟨i₀, -, hi₀_eq⟩ := Finset.mem_image.mp (hq_img.symm ▸ hq₀_d)
    have hp_dvd' : P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) := by rwa [hi₀_eq]
    have he0_ge1 : 1 ≤ P.m.factorization (q i₀) := (prime_mem_m_of_mem_index_ak P (hi₀_eq.symm ▸ hq₀_d)).2
    have hB_split : MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_3E k) ≠ 0 ∧
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_2B k) ≠ 0 := by
      have h := hne_B hα1 i₀ hp_dvd'
      dsimp only [Poly_B] at h; rw [map_mul] at h; exact mul_ne_zero_iff.mp h
    have hA_split : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
        q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (P_2A k) ≠ 0 ∧
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (P_1A k) ≠ 0 := by
      intro r hrm hrnd hdvd
      have h := hne_A hα1 i₀ hp_dvd' r hrm hrnd hdvd
      dsimp only [Poly_A] at h; rw [map_mul] at h; exact mul_ne_zero_iff.mp h
    rcases (by omega : P.m.factorization (q i₀) = 1 ∨ P.m.factorization (q i₀) = 2 ∨ 3 ≤ P.m.factorization (q i₀)) with
        he1 | he2 | he3
    · have hlt := h1 n ho hp P k q i₀ hα1 hk_le hq_inj hq_img hp_dvd' he1
        (hne_std hα1) (hne_ext hα1) (fun r hrm hrnd hd ↦ (hA_split r hrm hrnd hd).2)
      exact lt_of_lt_of_le hlt (le_trans (le_max_right _ _) (le_max_right _ _))
    · have hlt := h2 n ho hp P k q i₀ hα1 hk_le hq_inj hq_img hp_dvd' he2
        hB_split.2 (fun r hrm hrnd hd ↦ (hA_split r hrm hrnd hd).1)
      exact lt_of_lt_of_le hlt (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hlt := h3E n ho hp P k q i₀ hα1 hk_le hq_inj hq_img hp_dvd' he3 hB_split.1
      exact lt_of_lt_of_le hlt (le_trans (le_max_right _ _) (le_max_left _ _))
  · have hlt := h3A n ho hp P k q hα5 hk_le hq_inj hq_img (hne_3A hα5)
    exact lt_of_lt_of_le hlt (le_trans (le_max_left _ _) (le_max_left _ _))

/-- **Thm 7 (Pont direct `AssemblyStatusV7 / V8 → V9`)** :
Relève SIMULTANÉMENT `hResC_g1_J` ET `hResC_gt1_J` à **`K_d < omega P.index`** (pour TOUT `K_d : ℕ`,
TOUS `e₀ ≥ 1`, TOUS `g ≥ 1`, ZÉRO `Poly_plane` !) et vérifie l'alignement définitionnel (`rfl`)
des points canoniques `stdDPoint` et `stdDExtraPoint`. -/
theorem assembly_v7_volet_b_all_k_bridge
    (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly_3A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_std : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_ext : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (B : ℕ),
      (∀ k, Poly_3A k ≠ 0) ∧ (∀ k, Poly_std k ≠ 0) ∧ (∀ k, Poly_ext k ≠ 0) ∧
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ),
          Function.Injective q →
          Finset.image q Finset.univ = P.index.primeFactors →
          (5 ≤ P.α → k ≤ K_d →
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1))) (stdDPoint P q))
              (Poly_3A k) ≠ 0) →
          (P.α = 1 → k ≤ K_d → MvPolynomial.aeval (stdDPoint P q) (Poly_std k) ≠ 0) →
          (P.α = 1 → k ≤ K_d → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            MvPolynomial.aeval (stdDExtraPoint P q r) (Poly_ext k) ≠ 0) →
          (P.α = 1 → k ≤ K_d → ∀ i₀ : Fin k, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
            MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0) →
          (P.α = 1 → k ≤ K_d → ∀ i₀ : Fin k, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
            ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
            MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
          B ≤ n →
          K_d < omega P.index := by
  obtain ⟨P3A, Pstd, Pext, PB, PA, B, h1, h2, h3, h4, h5, hmain⟩ :=
    odd_perfect_bounded_omega_d_complete_of_joint_radical hJ K_d
  refine ⟨P3A, Pstd, Pext, PB, PA, B, h1, h2, h3, h4, h5,
    fun n ho hp P k q hq_inj hq_img hne3A hneS hneE hneB hneA hBn ↦ ?_⟩
  have hω_eq : omega P.index = k := by
    unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  by_contra hle; rw [hω_eq] at hle; push Not at hle
  have hlt := hmain n ho hp P k q hle hq_inj hq_img
    (fun hα5 ↦ hne3A hα5 hle) (fun hα1 ↦ hneS hα1 hle)
    (fun hα1 ↦ hneE hα1 hle) (fun hα1 ↦ hneB hα1 hle) (fun hα1 ↦ hneA hα1 hle)
  omega

/-- **Thm 8 (Filtre anti-*spoof* `100 % ℕ`)**. -/
theorem descartesSpoof_and_all_k_e0_one_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021) ∧
    (¬ (22021 ∣ 3 ^ 2 + 3 + 1) ∧ ¬ (22021 ∣ 7 ^ 2 + 7 + 1) ∧
      ¬ (22021 ∣ 11 ^ 2 + 11 + 1) ∧ ¬ (22021 ∣ 13 ^ 2 + 13 + 1)) ∧
    (13 ^ 2 + 13 + 1 = 3 * 61 ∧ 61 % 4 = 1 ∧ 61 + 1 = 2 * 31 * 1 ^ 2) := by
  have h1 := descartesSpoof_and_eo_one_deep_filter.1
  exact ⟨h1, ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

-- Contrôle `rfl` des points `@[expose]` & instanciations limites `K_d = 0, 1, 3, 5`
example {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ) (i : Fin k) :
    stdDPoint P q i = (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)) := rfl

example {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ) (r : ℕ) :
    stdDExtraPoint P q r 0 = (1 : ℚ) / ((r : ℚ) ^ (2 * P.m.factorization r + 1)) := rfl

#print axioms lock_c_d_joint_radical_keeping_g
#print axioms lock_c_d_extra_joint_radical_keeping_g
#print axioms lock_c_any_k_e0_one_casB_complete_of_joint_radical
#print axioms lock_c_any_k_e0_one_complete_of_joint_radical
#print axioms lock_c_bounded_omega_d_e0_one_uniform_bound
#print axioms odd_perfect_bounded_omega_d_complete_of_joint_radical
#print axioms assembly_v7_volet_b_all_k_bridge
#print axioms descartesSpoof_and_all_k_e0_one_filter

end T21AllKProbe
"""

t0 = time.time()
proc = subprocess.run(
    ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
    input=PROBE_T21_FULL,
    text=True,
    capture_output=True,
    timeout=240,
)
dt = time.time() - t0
ok = proc.returncode == 0
print(f"[T21_FULL_END_TO_END_PROBE] exit={proc.returncode} ({dt:.2f}s) {'PASS' if ok else 'FAIL'}")
print(proc.stdout)
if proc.stderr:
    print("--- STDERR ---")
    print(proc.stderr[-2000:])
sys.exit(0 if ok else 1)
