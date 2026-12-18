import OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc
import OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Classification
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.VectorField
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.RegularDerivation
import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Places
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties

/-!
# Pont de vérification : `SharpHigherABC`, `MinimalFourTermException` & `NTermABC` (`k = 4`)

Ce fichier vérifie dans le noyau Lean `v4.34.1` (harnais `external/verify-abc/`,
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) :

1. La pureté axiomatique (`#print axioms`) de `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`
   et de `OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception`.
2. Le **théorème de Brownawell–Masser** sur les courbes planes irréductibles de genre `g ≤ 1` :
   pour toute courbe `s : Curve` non linéaire (`2 ≤ s.m`), `s.m ≤ 3 * (2 * s.g - 2 + s.r)`.
   En particulier, pour tout `c > 3`, `exceptional c` ne contient **que les 3 droites de
   sous-sommes nulles** (`1 + x₀ = 0`, `1 + x₁ = 0`, `x₀ + x₁ = 0`).
3. Le pont complet vers le cas **`k = 4`** (exposant `2 * 4 - 5 + ε = 3 + ε`) de
   `Assumptions.NTermABCConjectureStmt` (`PerfectNumber_FourTermABCStmt`), qui couvre
   **100 % des usages effectifs** de `NTermABCConjectureStmt` dans `strategy/`.
-/

namespace ExternalBridge.HigherABC

open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
open OAI.RingTheory.Derivation
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical

noncomputable section

attribute [local instance] functionFieldTheory

/-! ## Bloc 1 : Moteur wronskien et borne de Brownawell–Masser (`g ≤ 1`) -/

section WronskianEngine

variable {F : Type} [Field F] [Algebra K F]

local notation "C" => algebraMap K F

private lemma live_log_id (δ : Derivation K F F) {t u : F}
    (ht : t ≠ 0) (hu : u ≠ 0) (n : ℤ) :
    t * δ (t ^ n * u) / (t ^ n * u) = C n * δ t + (δ u * u⁻¹) * t := by
  rw [δ.leibniz, δ.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, zpow_sub₀ ht, zpow_one, map_intCast]
  have := zpow_ne_zero n ht
  field_simp
  ring

private lemma live_log_res [IsCurve F] {δ : Derivation K F F} {P : Place F}
    (h : Live δ P) {t z : F} (ht : P.ord t = 1) (hz : z ≠ 0) :
    P.Reg (t * δ z / z) ∧ P.res (t * δ z / z) = (P.ord z : K) * P.res (δ t) := by
  have vt : P.Van t := .inr (by omega)
  have t0 := P.ne_zero_of_ord_ne (by omega : P.ord t ≠ 0)
  generalize hn : P.ord z = n
  let u := z / t ^ n
  have tn := zpow_ne_zero n t0
  have u0 := div_ne_zero hz tn
  have ou : P.ord u = 0 := by
    rw [show u = _ / _ from rfl, P.ord_div hz tn, P.ord_zpow, hn, ht, mul_one, sub_self]
  have vu := P.van_mul (P.reg_mul (h.reg ou.ge) (P.reg_inv_iff.mpr ou.le)) vt
  have rt := h.reg (P.reg_of_van vt)
  have rc := P.reg_algebraMap n
  rw [show z = t ^ n * u by exact (mul_div_cancel₀ z tn).symm, live_log_id δ t0 u0]
  refine ⟨P.reg_add (P.reg_mul rc rt) (P.reg_of_van vu), ?_⟩
  rw [P.res_add (P.reg_mul rc rt) (P.reg_of_van vu),
    (P.res_eq_zero_iff (P.reg_of_van vu)).mpr vu, add_zero,
    P.res_mul rc rt, P.res_algebraMap]

private lemma live_speed [IsCurve F] {δ : Derivation K F F} {P : Place F}
    (h : Live δ P) {t : F} (ht : P.ord t = 1) : P.res (δ t) ≠ 0 := by
  have t0 := P.ne_zero_of_ord_ne (by omega : P.ord t ≠ 0)
  obtain ⟨z, ne, lt⟩ := h.drop
  have z0 : z ≠ 0 := by rintro rfl; simp at ne
  obtain ⟨reg, eq⟩ := live_log_res h ht z0
  intro zero
  rw [zero, mul_zero, P.res_eq_zero_iff reg, P.van_iff (div_ne_zero (mul_ne_zero t0 ne) z0),
    P.ord_div (mul_ne_zero t0 ne) z0, P.ord_mul t0 ne] at eq
  omega

private lemma live_order [IsCurve F] {δ : Derivation K F F} {P : Place F}
    (h : Live δ P) {z : F} (hz : P.ord z ≠ 0) :
    δ z ≠ 0 ∧ P.ord (δ z) = P.ord z - 1 := by
  have z0 := P.ne_zero_of_ord_ne hz
  obtain ⟨t, t0, ht⟩ := P.exists_ord_eq 1
  have ne : P.res (t * δ z / z) ≠ 0 := by
    rw [(live_log_res h ht z0).2]
    exact mul_ne_zero (by exact_mod_cast hz) (live_speed h ht)
  have d : δ z ≠ 0 := by intro e; simp [e] at ne
  have eq := (P.res_ne_zero_iff.mp ne).2
  rw [P.ord_div (mul_ne_zero t0 d) z0, P.ord_mul t0 d] at eq
  exact ⟨d, by omega⟩

/-- Si `δ` est non nulle (`Live`) en au moins une place `P`, son noyau est réduit aux constantes `K`. -/
private lemma ker_eq_const_of_live [IsCurve F] {δ : Derivation K F F} {P : Place F}
    (h : Live δ P) {z : F} (hz : δ z = 0) : ∃ c : K, z = C c := by
  by_cases hreg : P.Reg z
  · rcases P.van_sub_res hreg with hsub | hpos
    · exact ⟨P.res z, sub_eq_zero.mp hsub⟩
    · have hdw : δ (z - C (P.res z)) = 0 := by rw [map_sub, hz, δ.map_algebraMap, sub_zero]
      exact absurd hdw (live_order h hpos.ne').1
  · have hord : P.ord z ≠ 0 := by intro heq; exact hreg heq.ge
    exact absurd hz (live_order h hord).1

/-- Pour `Live δ P` et `z` régulier en `P`, la dérivée `i`-ème baisse l'ordre d'au plus `i`. -/
private lemma ord_iteratedDerivation_ge_of_live [IsCurve F] {δ : Derivation K F F} {P : Place F}
    (h : Live δ P) {z : F} (hz : P.Reg z) (i : ℕ) :
    P.ord z - (i : ℤ) ≤ P.ord (iteratedDerivation δ i z) := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    rw [iteratedDerivation_succ]
    by_cases h0 : P.ord z = 0
    · have hreg' : P.Reg (iteratedDerivation δ i (δ z)) := h.reg_iteratedDerivation (h.reg hz) i
      change 0 ≤ P.ord (iteratedDerivation δ i (δ z)) at hreg'
      omega
    · have hord := (live_order h h0).2
      have hreg1 : P.Reg (δ z) := h.reg hz
      have hi := ih hreg1
      omega

/-- Si `z ≠ 0` et `iteratedDerivation δ i z = 0` n'arrive pas, borner l'ordre d'une somme finie. -/
private lemma ord_sum_ge {ι : Type*} (P : Place F) (s : Finset ι) (g : ι → F) (b : ℤ)
    (h : ∀ i ∈ s, g i ≠ 0 → b ≤ P.ord (g i)) (hs : ∑ i ∈ s, g i ≠ 0) :
    b ≤ P.ord (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    by_cases hga : g a = 0
    · rw [hga, zero_add] at hs ⊢
      exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hs
    · by_cases hsum : ∑ i ∈ s, g i = 0
      · rw [hsum, add_zero]
        exact h a (Finset.mem_insert_self a s) hga
      · have h1 := h a (Finset.mem_insert_self a s) hga
        have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hsum
        exact le_trans (le_min h1 h2) (P.min_ord_le hs)

/-- Borne inférieure de l'ordre d'un déterminant `3 × 3` lorsque chaque entrée `(i, j)` vérifie
une borne `P.ord (A i j) ≥ col j + row i`. -/
private lemma ord_det_fin3_ge (P : Place F) (A : Matrix (Fin 3) (Fin 3) F)
    (col row : Fin 3 → ℤ)
    (hA : ∀ i j, A i j ≠ 0 → col j + row i ≤ P.ord (A i j))
    (hdet : A.det ≠ 0) :
    (∑ j : Fin 3, col j) + (∑ i : Fin 3, row i) ≤ P.ord A.det := by
  rw [Matrix.det_apply] at hdet ⊢
  refine ord_sum_ge P Finset.univ _ _ ?_ hdet
  intro σ _ hterm
  have hprod_ne : (∏ i : Fin 3, A (σ i) i) ≠ 0 := by
    intro hp
    apply hterm
    simp [hp]
  have hord_smul : P.ord (Equiv.Perm.sign σ • ∏ i : Fin 3, A (σ i) i) =
      P.ord (∏ i : Fin 3, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  rw [hord_smul]
  have hord_prod : ∀ (s : Finset (Fin 3)), (∏ i ∈ s, A (σ i) i) ≠ 0 →
      (∑ i ∈ s, (col i + row (σ i))) ≤ P.ord (∏ i ∈ s, A (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hne
      rw [Finset.prod_insert ha] at hne ⊢
      obtain ⟨ha0, hs0⟩ := mul_ne_zero_iff.mp hne
      rw [P.ord_mul ha0 hs0, Finset.sum_insert ha]
      exact add_le_add (hA (σ a) a ha0) (ih hs0)
  have hle := hord_prod Finset.univ hprod_ne
  rw [Finset.sum_add_distrib] at hle
  have hperm : ∑ i : Fin 3, row (σ i) = ∑ i : Fin 3, row i :=
    Equiv.sum_comp σ row
  rwa [hperm] at hle

/-- Non-annulation du wronskien `3 × 3` de 3 fonctions `K`-linéairement indépendantes lorsque
`ker δ = K`. -/
private lemma wr3_ne_zero (δ : Derivation K F F)
    (hker : ∀ z : F, δ z = 0 → ∃ c : K, z = C c)
    {f : Fin 3 → F} (hli : LinearIndependent K f) :
    wr δ f ≠ 0 := by
  have hf0 : f 0 ≠ 0 := hli.ne_zero 0
  -- Diviser par `f 0` pour normaliser la première colonne à `1`.
  let g : Fin 3 → F := fun j => (f 0)⁻¹ * f j
  have hscale : wr δ g = (f 0)⁻¹ ^ 3 * wr δ f := wr_scale δ f (f 0)⁻¹
  suffices hg : wr δ g ≠ 0 by
    intro h0
    rw [h0, mul_zero] at hscale
    exact hg hscale
  have hg0 : g 0 = 1 := inv_mul_cancel₀ hf0
  have hdg0 : δ (g 0) = 0 := by rw [hg0, δ.map_one_eq_zero]
  have hddg0 : δ (δ (g 0)) = 0 := by rw [hdg0, map_zero]
  -- Calcul explicite du déterminant `3 × 3` dont la première colonne est `(1, 0, 0)`.
  have iter0 : ∀ x : F, iteratedDerivation δ 0 x = x := fun _ => iteratedDerivation_zero _ _
  have iter1 : ∀ x : F, iteratedDerivation δ 1 x = δ x := fun x => by
    rw [iteratedDerivation_succ, iteratedDerivation_zero]
  have iter2 : ∀ x : F, iteratedDerivation δ 2 x = δ (δ x) := fun x => by
    rw [iteratedDerivation_succ, iteratedDerivation_succ, iteratedDerivation_zero]
  have hdet_eq : wr δ g = δ (g 1) * δ (δ (g 2)) - δ (g 2) * δ (δ (g 1)) := by
    unfold wr
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, iter0, iter1, iter2,
      hg0, δ.map_one_eq_zero, map_zero]
    ring
  rw [hdet_eq]
  -- `δ (g 1) ≠ 0`, sinon `g 1` est constante donc `f 1 = c * f 0`.
  have hdg1 : δ (g 1) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := hker (g 1) h0
    have hrel : f 1 = c • f 0 := by
      have : f 1 = f 0 * g 1 := by simp [g, mul_inv_cancel_left₀ hf0]
      rw [this, hc, Algebra.smul_def, mul_comm]
    have hdep := Fintype.linearIndependent_iff.mp hli ![(-c), 1, 0] (by
      simp [Fin.sum_univ_three, hrel]) 1
    exact one_ne_zero hdep
  -- Si `δ (g 1) * δ (δ (g 2)) - δ (g 2) * δ (δ (g 1)) = 0`, alors `δ (δ (g 2) / δ (g 1)) = 0`.
  intro hzero
  have hquot : δ (δ (g 2) / δ (g 1)) = 0 := by
    have hmul : (δ (g 2) / δ (g 1)) * δ (g 1) = δ (g 2) := div_mul_cancel₀ _ hdg1
    have hd := congrArg δ hmul
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul] at hd
    have h1 : δ (g 1) * (δ (δ (g 2) / δ (g 1)) * δ (g 1)) = 0 := by
      have h2 : δ (g 1) * ((δ (g 2) / δ (g 1)) * δ (δ (g 1)) + δ (g 1) * δ (δ (g 2) / δ (g 1))) =
          δ (g 1) * δ (δ (g 2)) := congrArg (δ (g 1) * ·) hd
      rw [mul_add, ← mul_assoc, mul_comm (δ (g 1)) (δ (g 2) / δ (g 1)), hmul] at h2
      linear_combination h2 + hzero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdg1)).resolve_right hdg1
  obtain ⟨a, ha⟩ := hker _ hquot
  have ha' : δ (g 2) = C a * δ (g 1) := by
    have := congrArg (· * δ (g 1)) ha
    simpa [div_mul_cancel₀ _ hdg1] using this
  have hlin : δ (g 2 - a • g 1) = 0 := by
    rw [map_sub, δ.map_smul, Algebra.smul_def, ha', sub_self]
  obtain ⟨b, hb⟩ := hker _ hlin
  have hrel : f 2 = b • f 0 + a • f 1 := by
    have h1 : g 2 = C b + C a * g 1 := by
      have := eq_add_of_sub_eq hb
      simpa [Algebra.smul_def] using this
    have h2 := congrArg (f 0 * ·) h1
    simp only [g, mul_inv_cancel_left₀ hf0, mul_add, mul_left_comm (f 0) (C a)] at h2
    rw [h2, Algebra.smul_def, Algebra.smul_def, mul_comm (C b), mul_comm (C a)]
  have hdep := Fintype.linearIndependent_iff.mp hli ![(-b), (-a), 1] (by
    simp [Fin.sum_univ_three, hrel]
    abel) 2
  exact one_ne_zero hdep

/-- Pour une somme de 4 fonctions `f₀ + f₁ + f₂ + f₃ = 0`, le wronskien de 3 quelconques
d'entre elles a le même ordre en toute place `P` (au signe près, elles sont égales). -/
private lemma wr3_omit_eq_pm (δ : Derivation K F F) {f : Fin 4 → F}
    (hsum : ∑ j : Fin 4, f j = 0) (i₀ : Fin 4) :
    ∃ σ : Fin 3 → Fin 4,
      Function.Injective σ ∧ (∀ k, σ k ≠ i₀) ∧
      (wr δ (f ∘ σ) = wr δ ![f 0, f 1, f 2] ∨ wr δ (f ∘ σ) = -wr δ ![f 0, f 1, f 2]) := by
  have hf3 : f 3 = -(f 0 + f 1 + f 2) := by
    rw [Fin.sum_univ_four] at hsum
    linear_combination hsum
  have hdet_calc : ∀ a b c : F,
      wr δ ![a, b, c] =
        a * (δ b * δ (δ c) - δ c * δ (δ b)) -
        b * (δ a * δ (δ c) - δ c * δ (δ a)) +
        c * (δ a * δ (δ b) - δ b * δ (δ a)) := by
    intro a b c
    have iter0 : ∀ x : F, iteratedDerivation δ 0 x = x := fun _ => iteratedDerivation_zero _ _
    have iter1 : ∀ x : F, iteratedDerivation δ 1 x = δ x := fun x => by
      rw [iteratedDerivation_succ, iteratedDerivation_zero]
    have iter2 : ∀ x : F, iteratedDerivation δ 2 x = δ (δ x) := fun x => by
      rw [iteratedDerivation_succ, iteratedDerivation_succ, iteratedDerivation_zero]
    have h2 : ![a, b, c] 2 = c := rfl
    unfold wr
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, iter0, iter1, iter2,
      Matrix.cons_val_zero, Matrix.cons_val_one, h2]
    ring
  have hd3 : δ (f 3) = -(δ (f 0) + δ (f 1) + δ (f 2)) := by
    rw [hf3, map_neg, map_add, map_add]
  have hdd3 : δ (δ (f 3)) = -(δ (δ (f 0)) + δ (δ (f 1)) + δ (δ (f 2))) := by
    rw [hd3, map_neg, map_add, map_add]
  fin_cases i₀
  · refine ⟨![1, 2, 3], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all,
      fun k => by fin_cases k <;> decide, Or.inr ?_⟩
    have hcomp : f ∘ ![1, 2, 3] = ![f 1, f 2, f 3] := by ext i; fin_cases i <;> rfl
    rw [hcomp, hdet_calc, hdet_calc, hdd3, hd3, hf3]; ring
  · refine ⟨![0, 2, 3], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all,
      fun k => by fin_cases k <;> decide, Or.inl ?_⟩
    have hcomp : f ∘ ![0, 2, 3] = ![f 0, f 2, f 3] := by ext i; fin_cases i <;> rfl
    rw [hcomp, hdet_calc, hdet_calc, hdd3, hd3, hf3]; ring
  · refine ⟨![0, 1, 3], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all,
      fun k => by fin_cases k <;> decide, Or.inr ?_⟩
    have hcomp : f ∘ ![0, 1, 3] = ![f 0, f 1, f 3] := by ext i; fin_cases i <;> rfl
    rw [hcomp, hdet_calc, hdet_calc, hdd3, hd3, hf3]; ring
  · refine ⟨![0, 1, 2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all,
      fun k => by fin_cases k <;> decide, Or.inl ?_⟩
    have hcomp : f ∘ ![0, 1, 2] = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
    rw [hcomp]

/-- Borne locale du wronskien en une place `P` où `Live δ P`. -/
private lemma ord_wr3_ge_of_live [IsCurve F] {δ : Derivation K F F} {P : Place F}
    (h : Live δ P) {f : Fin 4 → F} (hf_ne : ∀ j : Fin 4, f j ≠ 0) (hsum : ∑ j : Fin 4, f j = 0)
    (hw : wr δ ![f 0, f 1, f 2] ≠ 0) :
    (∑ j : Fin 4, P.ord (f j)) + lineDiv f P - (if P ∈ marks f then 3 else 0) ≤
      P.ord (wr δ ![f 0, f 1, f 2]) := by
  obtain ⟨i₀, hi₀⟩ := exists_neg_ord_eq_lineDiv f P
  obtain ⟨σ, hσ_inj, hσ_ne, hpm⟩ := wr3_omit_eq_pm δ hsum i₀
  have hord_eq : P.ord (wr δ (f ∘ σ)) = P.ord (wr δ ![f 0, f 1, f 2]) := by
    rcases hpm with h1 | h1 <;> simp [h1]
  have hw' : wr δ (f ∘ σ) ≠ 0 := by
    rcases hpm with h1 | h1 <;> simp [h1, hw]
  rw [← hord_eq]
  obtain ⟨u, hu0, hu_ord⟩ := P.exists_ord_eq (lineDiv f P)
  have hreg_uf : ∀ j : Fin 4, P.Reg (u * f j) := by
    intro j
    by_cases hfj : f j = 0
    · simp [hfj]
    · change 0 ≤ P.ord (u * f j)
      rw [P.ord_mul hu0 hfj, hu_ord]
      have := neg_ord_le_lineDiv f P j
      omega
  have hscale : wr δ (fun k => u * (f ∘ σ) k) = u ^ 3 * wr δ (f ∘ σ) := wr_scale δ (f ∘ σ) u
  have hwu : wr δ (fun k => u * (f ∘ σ) k) ≠ 0 := by
    rw [hscale]; exact mul_ne_zero (pow_ne_zero 3 hu0) hw'
  have hord_scale : P.ord (wr δ (fun k => u * (f ∘ σ) k)) =
      3 * lineDiv f P + P.ord (wr δ (f ∘ σ)) := by
    rw [hscale, P.ord_mul (pow_ne_zero 3 hu0) hw', P.ord_pow, hu_ord]
    ring
  -- Somme des ordres de `u * f (σ k)` sur les 3 indices ≠ i₀
  have hsum_compl : ∑ k : Fin 3, P.ord (u * f (σ k)) =
      (∑ j : Fin 4, P.ord (f j)) + 4 * lineDiv f P := by
    have hbij : ∑ k : Fin 3, P.ord (u * f (σ k)) =
        ∑ j ∈ Finset.univ.erase i₀, P.ord (u * f j) := by
      refine Finset.sum_bij (fun k _ => σ k) (fun k _ => Finset.mem_erase.mpr ⟨hσ_ne k, Finset.mem_univ _⟩)
        (fun _ _ _ _ heq => hσ_inj heq) ?_ (fun _ _ => rfl)
      intro j hj
      have hcard : (Finset.univ.image σ).card = 3 := by
        rw [Finset.card_image_of_injective _ hσ_inj]; decide
      have hsub : Finset.univ.image σ ⊆ Finset.univ.erase i₀ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hσ_ne k, Finset.mem_univ _⟩
      have heq_s : Finset.univ.image σ = Finset.univ.erase i₀ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide)
      rw [← heq_s] at hj
      rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    have h0 : P.ord (u * f i₀) = 0 := by
      rw [P.ord_mul hu0 (hf_ne i₀), hu_ord]; omega
    have herase := Finset.add_sum_erase Finset.univ (fun j : Fin 4 => P.ord (u * f j)) (Finset.mem_univ i₀)
    have hterm : ∀ j : Fin 4, P.ord (u * f j) = lineDiv f P + P.ord (f j) := fun j => by
      rw [P.ord_mul hu0 (hf_ne j), hu_ord]
    have htot : ∑ j : Fin 4, P.ord (u * f j) = (∑ j : Fin 4, P.ord (f j)) + 4 * lineDiv f P := by
      simp_rw [hterm, Finset.sum_add_distrib]
      simp; ring
    omega
  by_cases hmark : P ∈ marks f
  · rw [ite_eq_left hmark]
    have hdet_ge := ord_det_fin3_ge P
      (Matrix.of fun i k : Fin 3 => iteratedDerivation δ i (u * (f ∘ σ) k))
      (fun k => P.ord (u * f (σ k))) (fun i => -(i : ℤ))
      (fun i k _ => by
        have := ord_iteratedDerivation_ge_of_live h (hreg_uf (σ k)) i
        simpa [sub_eq_add_neg] using this) hwu
    have hrow : ∑ i : Fin 3, (-(i : ℤ)) = -3 := by decide
    change _ ≤ P.ord (wr δ (fun k => u * (f ∘ σ) k)) at hdet_ge
    rw [hrow, hsum_compl, hord_scale] at hdet_ge
    omega
  · rw [ite_eq_right hmark, sub_zero]
    -- Hors de `marks f`, tous les `u * f j` sont d'ordre 0, donc chaque entrée est régulière (`ord ≥ 0`).
    have hdet_ge := ord_det_fin3_ge P
      (Matrix.of fun i k : Fin 3 => iteratedDerivation δ i (u * (f ∘ σ) k))
      (fun _ => 0) (fun _ => 0)
      (fun i k _ => by
        have hreg := h.reg_iteratedDerivation (hreg_uf (σ k)) i
        simpa using hreg) hwu
    have hall_eq : ∀ j : Fin 4, -P.ord (f j) = lineDiv f P := by
      intro j
      have hle := neg_ord_le_lineDiv f P j
      by_contra hne
      exact hmark (mem_marks_iff.mpr ⟨j, lt_of_le_of_ne hle hne⟩)
    have hsum_all : ∑ j : Fin 4, P.ord (f j) = -4 * lineDiv f P := by
      have : ∀ j : Fin 4, P.ord (f j) = -lineDiv f P := fun j => by linarith [hall_eq j]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    change _ ≤ P.ord (wr δ (fun k => u * (f ∘ σ) k)) at hdet_ge
    rw [hord_scale] at hdet_ge
    simp at hdet_ge
    omega

/-- Borne locale du wronskien en une place `O` où `δ = (-y²) • δ'` avec `Live δ' O` et
`O.ord y = 1` (cas genre 0 au pôle `O` du paramètre `x = y⁻¹`). -/
private lemma ord_wr3_ge_at_infty_genus_zero [IsCurve F]
    {δ δ' : Derivation K F F} {O : Place F} {y : F}
    (h' : Live δ' O) (hy : O.ord y = 1) (hrel : ∀ z : F, δ z = -(y ^ 2) * δ' z)
    {f : Fin 4 → F} (hf_ne : ∀ j : Fin 4, f j ≠ 0) (hsum : ∑ j : Fin 4, f j = 0)
    (hw : wr δ ![f 0, f 1, f 2] ≠ 0) :
    (∑ j : Fin 4, O.ord (f j)) + lineDiv f O + 3 ≤ O.ord (wr δ ![f 0, f 1, f 2]) := by
  have hy0 : y ≠ 0 := O.ne_zero_of_ord_ne (by omega)
  have hstep : ∀ z : F, O.Reg z → δ z ≠ 0 → O.ord z + 1 ≤ O.ord (δ z) := by
    intro z hz hdz
    rw [hrel z] at hdz ⊢
    have hdz' : δ' z ≠ 0 := by intro h0; apply hdz; simp [h0]
    rw [O.ord_mul (neg_ne_zero.mpr (pow_ne_zero 2 hy0)) hdz', O.ord_neg, O.ord_pow, hy]
    have h1 := ord_iteratedDerivation_ge_of_live h' hz 1
    rw [iteratedDerivation_succ, iteratedDerivation_zero] at h1
    omega
  have hiter : ∀ (z : F) (i : ℕ), O.Reg z → iteratedDerivation δ i z ≠ 0 →
      O.ord z + (i : ℤ) ≤ O.ord (iteratedDerivation δ i z) := by
    intro z i hz
    induction i generalizing z with
    | zero => intro _; simp
    | succ i ih =>
      intro hne
      rw [iteratedDerivation_succ] at hne ⊢
      have hdz : δ z ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hne
        exact hne rfl
      have h1 := hstep z hz hdz
      have hreg1 : O.Reg (δ z) := by change 0 ≤ O.ord (δ z); change 0 ≤ O.ord z at hz; omega
      have h2 := ih (δ z) hreg1 hne
      omega
  obtain ⟨i₀, hi₀⟩ := exists_neg_ord_eq_lineDiv f O
  obtain ⟨σ, hσ_inj, hσ_ne, hpm⟩ := wr3_omit_eq_pm δ hsum i₀
  have hord_eq : O.ord (wr δ (f ∘ σ)) = O.ord (wr δ ![f 0, f 1, f 2]) := by
    rcases hpm with h1 | h1 <;> simp [h1]
  have hw' : wr δ (f ∘ σ) ≠ 0 := by
    rcases hpm with h1 | h1 <;> simp [h1, hw]
  rw [← hord_eq]
  obtain ⟨u, hu0, hu_ord⟩ := O.exists_ord_eq (lineDiv f O)
  have hreg_uf : ∀ j : Fin 4, O.Reg (u * f j) := fun j => by
    change 0 ≤ O.ord (u * f j)
    rw [O.ord_mul hu0 (hf_ne j), hu_ord]
    have := neg_ord_le_lineDiv f O j
    omega
  have hscale : wr δ (fun k => u * (f ∘ σ) k) = u ^ 3 * wr δ (f ∘ σ) := wr_scale δ (f ∘ σ) u
  have hwu : wr δ (fun k => u * (f ∘ σ) k) ≠ 0 := by
    rw [hscale]; exact mul_ne_zero (pow_ne_zero 3 hu0) hw'
  have hord_scale : O.ord (wr δ (fun k => u * (f ∘ σ) k)) =
      3 * lineDiv f O + O.ord (wr δ (f ∘ σ)) := by
    rw [hscale, O.ord_mul (pow_ne_zero 3 hu0) hw', O.ord_pow, hu_ord]
    ring
  have hsum_compl : ∑ k : Fin 3, O.ord (u * f (σ k)) =
      (∑ j : Fin 4, O.ord (f j)) + 4 * lineDiv f O := by
    have hbij : ∑ k : Fin 3, O.ord (u * f (σ k)) =
        ∑ j ∈ Finset.univ.erase i₀, O.ord (u * f j) := by
      refine Finset.sum_bij (fun k _ => σ k) (fun k _ => Finset.mem_erase.mpr ⟨hσ_ne k, Finset.mem_univ _⟩)
        (fun _ _ _ _ heq => hσ_inj heq) ?_ (fun _ _ => rfl)
      intro j hj
      have hcard : (Finset.univ.image σ).card = 3 := by
        rw [Finset.card_image_of_injective _ hσ_inj]; decide
      have hsub : Finset.univ.image σ ⊆ Finset.univ.erase i₀ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hσ_ne k, Finset.mem_univ _⟩
      have heq_s : Finset.univ.image σ = Finset.univ.erase i₀ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide)
      rw [← heq_s] at hj
      rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    have h0 : O.ord (u * f i₀) = 0 := by rw [O.ord_mul hu0 (hf_ne i₀), hu_ord]; omega
    have herase := Finset.add_sum_erase Finset.univ (fun j : Fin 4 => O.ord (u * f j)) (Finset.mem_univ i₀)
    have hterm : ∀ j : Fin 4, O.ord (u * f j) = lineDiv f O + O.ord (f j) := fun j => by
      rw [O.ord_mul hu0 (hf_ne j), hu_ord]
    have htot : ∑ j : Fin 4, O.ord (u * f j) = (∑ j : Fin 4, O.ord (f j)) + 4 * lineDiv f O := by
      simp_rw [hterm, Finset.sum_add_distrib]
      simp; ring
    omega
  have hdet_ge := ord_det_fin3_ge O
    (Matrix.of fun i k : Fin 3 => iteratedDerivation δ i (u * (f ∘ σ) k))
    (fun k => O.ord (u * f (σ k))) (fun i => (i : ℤ))
    (fun i k hne => hiter (u * f (σ k)) i (hreg_uf (σ k)) hne) hwu
  have hrow : ∑ i : Fin 3, (i : ℤ) = 3 := by decide
  change _ ≤ O.ord (wr δ (fun k => u * (f ∘ σ) k)) at hdet_ge
  rw [hrow, hsum_compl, hord_scale] at hdet_ge
  omega

/-- Construction de la dérivation standard `δ x = 1` pour un paramètre `Leading O 1 x`,
qui est `Live` en toute place `P ≠ O`. -/
private lemma exists_derivation_of_leading_one [IsCurve F] {O : Place F} {x : F}
    (hx : Leading O 1 x) :
    ∃ δ : Derivation K F F, δ x = 1 ∧ ∀ P : Place F, P ≠ O → Live δ P := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ai : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr (hx.nonconstant (by decide)).transcendental
  obtain ⟨δ, hδ⟩ := derivation_of_independent ai (fun _ => (1 : F))
  have dx : δ x = 1 := hδ ()
  -- Tout élément de `Below O n` est un polynôme en `x` de degré `≤ n`, donc `δ` préserve `Below O n`.
  have hfilt : ∀ (n : ℕ) (z : F), Below O n z → Below O (n + 1) (δ z) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      obtain ⟨c, rfl⟩ := constant_of_reg hz.reg_all
      rw [δ.map_algebraMap]
      exact .zero
    | succ n ih =>
      intro z hz
      have hpow : Leading O (n + 1) (x ^ (n + 1)) := by simpa using hx.pow (n + 1)
      obtain ⟨c, hc⟩ := hz.cancel hpow
      have hz_eq : z = (z - C c * x ^ (n + 1)) + C c * x ^ (n + 1) := by ring
      rw [hz_eq, map_add, ← Algebra.smul_def, δ.map_smul, δ.leibniz_pow, dx,
        smul_eq_mul, nsmul_eq_mul, mul_one, Algebra.smul_def, Nat.add_sub_cancel]
      refine (ih _ hc).mono (by omega) |>.add ?_
      have hxn : Below O n (x ^ n) := by simpa using (hx.pow n).toBelow
      have h1 : Below O (n + 2) (C c * (C ((n + 1 : ℕ) : K) * x ^ n)) :=
        ((hxn.mono (by omega)).cmul ((n + 1 : ℕ) : K)).cmul c
      simpa [map_natCast, Algebra.smul_def, add_assoc] using h1
  refine ⟨δ, dx, fun P hPO => ?_⟩
  refine Live.of_unit (z := x) (fun {z} hz => regular_of_filtered (fun {n f} hf => hfilt n f hf) hz)
    (hx.reg hPO) ?_
  rw [dx, P.res_one]
  exact one_ne_zero

/-- Sur un corps de fonctions engendré par un seul élément `Leading O 1 x`, deux dérivations
qui coïncident sur `x` sont égales partout. -/
private lemma derivation_eq_of_leading_one [IsCurve F] {O : Place F} {x : F}
    (hx : Leading O 1 x) {δ₁ δ₂ : Derivation K F F} (heq : δ₁ x = δ₂ x) (z : F) :
    δ₁ z = δ₂ z := by
  have htop : IntermediateField.adjoin K ({x} : Set F) = ⊤ :=
    IntermediateField.finrank_eq_one_iff_eq_top.mp (hx.rank (by decide))
  let D : Derivation K F F := δ₁ - δ₂
  have hDx : D x = 0 := sub_eq_zero.mpr heq
  let S : IntermediateField K F := Subfield.toIntermediateField {
    carrier := {z | D z = 0}
    mul_mem' := fun {a b} ha hb => by
      change D (a * b) = 0
      rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    one_mem' := by change D 1 = 0; exact D.map_one_eq_zero
    add_mem' := fun {a b} ha hb => by change D (a + b) = 0; rw [map_add, ha, hb, add_zero]
    zero_mem' := by change D 0 = 0; exact map_zero D
    neg_mem' := fun {a} ha => by change D (-a) = 0; rw [map_neg, ha, neg_zero]
    inv_mem' := fun {a} ha => by
      change D a⁻¹ = 0
      by_cases ha0 : a = 0
      · simp [ha0]
      · have h1 := congrArg D (mul_inv_cancel₀ ha0)
        rw [D.map_one_eq_zero, D.leibniz, ha, smul_zero, add_zero, smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left ha0
  } (fun c => by change D (C c) = 0; exact D.map_algebraMap c)
  have hle : IntermediateField.adjoin K ({x} : Set F) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y rfl
    exact hDx
  rw [htop] at hle
  exact sub_eq_zero.mp (hle trivial)

/-- **Théorème de Brownawell–Masser (genre `0` et `1`)** pour toute courbe plane irréductible
non linéaire (`2 ≤ s.m`) dans `ℙ²` :
- si `s.g = 0`, alors `s.m ≤ 3 * (s.r - 2)` ;
- si `s.g = 1`, alors `s.m ≤ 3 * s.r`. -/
private lemma brownawell_masser_low_genus (s : Curve) (hm : 2 ≤ s.m) :
    (s.g = 0 → (s.m : ℤ) ≤ 3 * ((s.r : ℤ) - 2)) ∧
    (s.g = 1 → (s.m : ℤ) ≤ 3 * (s.r : ℤ)) := by
  have hsum : ∑ j : Fin 4, s.f j = 0 := by
    simp [Fin.sum_univ_four, Curve.f, coords]
  -- Indépendance linéaire sur `K` des 3 coordonnées `![1, s.χ 0, s.χ 1]`.
  have hli : LinearIndependent K ![s.f 0, s.f 1, s.f 2] := by
    rw [LinearIndependent]
    intro l₁ l₂ h
    let c : Fin 3 → K := fun i => l₁ i - l₂ i
    have hc_sum : ∑ i : Fin 3, c i • (![s.f 0, s.f 1, s.f 2] i) = 0 := by
      have hsub := sub_eq_zero.mpr h
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype l₁ (fun i a => a • ![s.f 0, s.f 1, s.f 2] i) (fun _ => zero_smul K _),
        Finsupp.sum_fintype l₂ (fun i a => a • ![s.f 0, s.f 1, s.f 2] i) (fun _ => zero_smul K _)] at hsub
      simp only [Algebra.smul_def] at hsub
      simp only [c, Algebra.smul_def, map_sub, sub_mul]
      simp only [Fin.sum_univ_three] at hsub ⊢
      linear_combination hsub
    let q : Poly := MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * MvPolynomial.X 0 +
      MvPolynomial.C (c 2) * MvPolynomial.X 1
    have hq_eval : MvPolynomial.aeval s.χ q = 0 := by
      simp only [q, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      simpa [Fin.sum_univ_three, Curve.f, coords, Algebra.smul_def] using hc_sum
    have hdiv : s.poly ∣ q := (s.aeval_ker q).mp hq_eval
    have hq0 : q = 0 := by
      by_contra hq_ne
      obtain ⟨r, hr⟩ := hdiv
      have hdeg_le : s.poly.totalDegree ≤ q.totalDegree := by
        rw [hr]
        have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; exact hq_ne hr
        rw [MvPolynomial.totalDegree_mul_of_isDomain s.valid.irr.ne_zero hr0]
        omega
      have hq_deg : q.totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · simp
          · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have : s.m ≤ 1 := hdeg_le.trans hq_deg
      omega
    have hc0 : c 0 = 0 := by
      have := congrArg (MvPolynomial.eval ![0, 0]) hq0
      simpa [q] using this
    have hc1 : c 1 = 0 := by
      have := congrArg (MvPolynomial.eval ![1, 0]) hq0
      simpa [q, hc0] using this
    have hc2 : c 2 = 0 := by
      have := congrArg (MvPolynomial.eval ![0, 1]) hq0
      simpa [q, hc0] using this
    ext i
    apply sub_eq_zero.mp
    change c i = 0
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  -- Somme globale des bornes locales via `deg_divs` et `deg_lineDiv`.
  let M : Finset (Place s.Fn) := (marks_finite s.f).toFinset
  have hM_card : (M.card : ℤ) = (s.r : ℤ) := by
    unfold Curve.r
    rw [Set.ncard_eq_toFinset_card _ (marks_finite s.f)]
  constructor
  · -- Cas genre 0
    intro hg0
    -- Choisir `O ∈ marks s.f` (existe car `deg (lineDiv s.f) = s.m ≥ 2 > 0`).
    have hO_ex : ∃ O : Place s.Fn, O ∈ marks s.f := by
      by_contra hno
      push Not at hno
      have hl0 : lineDiv s.f = 0 := by
        ext P
        have hP := hno P
        rw [mem_marks_iff] at hP
        push Not at hP
        have h1 := hP 0
        have h2 := neg_ord_le_lineDiv s.f P 0
        simp only [Curve.f, coords, Matrix.cons_val_zero, Place.ord_one, neg_zero,
          Finsupp.zero_apply] at h1 h2 ⊢
        omega
      have hdeg := s.deg_lineDiv
      rw [hl0, map_zero] at hdeg
      omega
    obtain ⟨O, hO_mark⟩ := hO_ex
    obtain ⟨x, hx⟩ := exists_line hg0 O
    obtain ⟨δ, hdx, hlive⟩ := exists_derivation_of_leading_one hx
    -- Construire une place `O' ≠ O` où `x` s'annule pour obtenir `δ'` `Live` en `O`.
    obtain ⟨O', hO'ne, hO'res⟩ := hx.exists_res (by decide) 0
    have hO'ord : 1 ≤ O'.ord x := by
      have hpos := hx.pos_of_res (by decide) hO'ne hO'res
      simp only [map_zero, sub_zero] at hpos
      omega
    have hy_lead : Leading O' 1 x⁻¹ := hx.exhaust (by decide) hO'ord
    obtain ⟨δ', hdy', hlive'⟩ := exists_derivation_of_leading_one hy_lead
    have hliveO' : Live δ' O := hlive' O hO'ne.symm
    have hrel : ∀ z : s.Fn, δ z = -(x⁻¹ ^ 2) * δ' z := by
      let δ_rhs : Derivation K s.Fn s.Fn := (-(x⁻¹ ^ 2)) • δ'
      have hδx : δ x = δ_rhs x := by
        have hx0 : x ≠ 0 := hx.ne
        have hdinv : δ' x = -(x ^ 2) := by
          have h1 := congrArg δ' (mul_inv_cancel₀ hx0)
          rw [δ'.map_one_eq_zero, δ'.leibniz, hdy', smul_eq_mul, smul_eq_mul, mul_one] at h1
          have h2 : x⁻¹ * δ' x = -x := by linear_combination h1
          have h3 := congrArg (x * ·) h2
          rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at h3
          linear_combination h3
        rw [hdx]
        change (1 : s.Fn) = (-(x⁻¹ ^ 2)) * δ' x
        rw [hdinv]
        field_simp [hx0]
      exact fun z => derivation_eq_of_leading_one hx hδx z
    have hker : ∀ z : s.Fn, δ z = 0 → ∃ c : K, z = algebraMap K s.Fn c :=
      fun z hz => ker_eq_const_of_live (hlive O' hO'ne) hz
    have hw : wr δ ![s.f 0, s.f 1, s.f 2] ≠ 0 := wr3_ne_zero δ hker hli
    have hy_ord : O.ord x⁻¹ = 1 := by rw [O.ord_inv, hx.ord]; norm_num
    have hlocO := ord_wr3_ge_at_infty_genus_zero hliveO' hy_ord hrel s.f_ne_zero hsum hw
    -- Construire le diviseur `B = ∑ divs (s.f j) + lineDiv s.f - 3 • M + 6 • O ≤ divs W`.
    let B : Divisor s.Fn :=
      (∑ j : Fin 4, divs (s.f j)) + lineDiv s.f -
        (∑ P ∈ M, Finsupp.single P (3 : ℤ)) + Finsupp.single O (6 : ℤ)
    have hle : B ≤ divs (wr δ ![s.f 0, s.f 1, s.f 2]) := by
      intro P
      have hM_eval : (∑ Q ∈ M, Finsupp.single Q (3 : ℤ)) P = if P ∈ marks s.f then 3 else 0 := by
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply, Finset.sum_ite_eq', M, Set.Finite.mem_toFinset]
      simp only [B, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply, divs_apply]
      rw [← Finsupp.finsetSum_apply, hM_eval]
      by_cases hPO : P = O
      · rw [hPO, ite_eq_left hO_mark, Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hPO, add_zero]
        exact ord_wr3_ge_of_live (hlive P hPO) s.f_ne_zero hsum hw
    have hdeg := deg_mono hle
    simp only [B, map_add, map_sub, map_sum, deg_divs, Finset.sum_const_zero, zero_add,
      s.deg_lineDiv, deg_single, Finset.sum_const, nsmul_eq_mul, hM_card] at hdeg
    omega
  · -- Cas genre 1
    intro hg1
    obtain ⟨δ, hlive⟩ := exists_velocity (F := s.Fn) hg1
    obtain ⟨O⟩ := nonempty_place s.Fn
    have hker : ∀ z : s.Fn, δ z = 0 → ∃ c : K, z = algebraMap K s.Fn c :=
      fun z hz => ker_eq_const_of_live (hlive O) hz
    have hw : wr δ ![s.f 0, s.f 1, s.f 2] ≠ 0 := wr3_ne_zero δ hker hli
    let B : Divisor s.Fn :=
      (∑ j : Fin 4, divs (s.f j)) + lineDiv s.f - (∑ P ∈ M, Finsupp.single P (3 : ℤ))
    have hle : B ≤ divs (wr δ ![s.f 0, s.f 1, s.f 2]) := by
      intro P
      have hM_eval : (∑ Q ∈ M, Finsupp.single Q (3 : ℤ)) P = if P ∈ marks s.f then 3 else 0 := by
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply, Finset.sum_ite_eq', M, Set.Finite.mem_toFinset]
      simp only [B, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply, divs_apply]
      rw [← Finsupp.finsetSum_apply, hM_eval]
      exact ord_wr3_ge_of_live (hlive P) s.f_ne_zero hsum hw
    have hdeg := deg_mono hle
    simp only [B, map_add, map_sub, map_sum, deg_divs, Finset.sum_const_zero, zero_add,
      s.deg_lineDiv, deg_single, Finset.sum_const, nsmul_eq_mul, hM_card] at hdeg
    omega

/-! ## Bloc 2 : Classification des droites exceptionnelles (`c > 3` ⇒ sous-somme nulle) -/

/-- Pour tout `c > 3`, toute courbe `s` vérifiant `Box c s` est une droite (`s.m = 1`) avec
`s.r ≤ 2` places marquées. -/
private lemma box_gt_three_imp_line {c : ℝ} (hc : 3 < c) {s : Curve} (hs : Box c s) :
    s.m = 1 ∧ s.r ≤ 2 := by
  have hm_pos := s.m_pos
  have hm1 : s.m = 1 := by
    by_contra hne
    have hm2 : 2 ≤ s.m := by omega
    obtain ⟨h0, h1⟩ := brownawell_masser_low_genus s hm2
    rcases hs with ⟨hg0, hineq⟩ | ⟨hg1, hineq⟩
    · have hbm : (s.m : ℝ) ≤ 3 * ((s.r : ℝ) - 2) := by exact_mod_cast h0 hg0
      have hr_gt2 : (0 : ℝ) < (s.r : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ s.m by exact_mod_cast hm2]
      nlinarith
    · have hbm : (s.m : ℝ) ≤ 3 * (s.r : ℝ) := by exact_mod_cast h1 hg1
      have hr_pos : (0 : ℝ) < (s.r : ℝ) := by linarith [show (2 : ℝ) ≤ s.m by exact_mod_cast hm2]
      nlinarith
  refine ⟨hm1, ?_⟩
  rcases hs with ⟨_, hineq⟩ | ⟨_, hineq⟩
  · rw [hm1, Nat.cast_one] at hineq
    have : (s.r : ℝ) - 2 < 1 := by nlinarith
    have : (s.r : ℤ) < 3 := by exact_mod_cast (by linarith : (s.r : ℝ) < 3)
    omega
  · rw [hm1, Nat.cast_one] at hineq
    have : (s.r : ℝ) < 1 := by nlinarith
    have : (s.r : ℤ) < 1 := by exact_mod_cast this
    omega

/-- Pour tout `c > 3`, tout point `x ∈ exceptional c` possède une sous-somme nulle de deux
coordonnées (`1 + x 0 = 0 ∨ 1 + x 1 = 0 ∨ x 0 + x 1 = 0`). -/
private lemma exceptional_gt_three_imp_subsum {c : ℝ} (hc : 3 < c) {x : Fin 2 → K}
    (hx : x ∈ exceptional c) :
    1 + x 0 = 0 ∨ 1 + x 1 = 0 ∨ x 0 + x 1 = 0 := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hx_locus⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hm1, hr2⟩ := box_gt_three_imp_line hc hs
  -- `lineDiv s.f` est effectif de degré `1`, donc égal à `Finsupp.single O 1`.
  have hnonneg : 0 ≤ lineDiv s.f := by
    intro P
    have := neg_ord_le_lineDiv s.f P 0
    simpa [Curve.f, coords] using this
  have hdeg1 : deg (lineDiv s.f) = 1 := by rw [s.deg_lineDiv, hm1]; norm_num
  have hO_ex : ∃ O : Place s.Fn, lineDiv s.f = Finsupp.single O 1 := by
    have hne : lineDiv s.f ≠ 0 := by intro h; rw [h, map_zero] at hdeg1; norm_num at hdeg1
    obtain ⟨O, hO⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hO_pos : 1 ≤ lineDiv s.f O := by
      have h0 : (0 : ℤ) ≤ lineDiv s.f O := hnonneg O
      have hne0 := Finsupp.mem_support_iff.mp hO
      omega
    have hle : Finsupp.single O (1 : ℤ) ≤ lineDiv s.f :=
      (single_le_divisor hnonneg).mpr hO_pos
    exact ⟨O, (eq_of_le_of_deg_eq hle (by rw [deg_single, hdeg1])).symm⟩
  obtain ⟨O, hlineO⟩ := hO_ex
  have hO_mark : O ∈ marks s.f := by
    rw [mem_marks_iff]
    refine ⟨0, ?_⟩
    rw [hlineO, Finsupp.single_eq_same]
    simp [Curve.f, coords]
  -- Chaque `s.f j` (`j ∈ {1, 2, 3}`) vérifie `Below O 1 (s.f j)`.
  have hbelow : ∀ j : Fin 4, Below O 1 (s.f j) := fun j => by
    refine ⟨?_, fun {P} hPO => ?_⟩
    · have := neg_ord_le_lineDiv s.f O j; rw [hlineO, Finsupp.single_eq_same] at this; omega
    · have := neg_ord_le_lineDiv s.f P j; rw [hlineO, Finsupp.single_eq_of_ne hPO] at this; omega
  -- Toute fonction `s.f j` non constante a un zéro `Z ≠ O`, qui appartient à `marks s.f`.
  have hzero_mark : ∀ j : Fin 4, Nonconstant (s.f j) →
      ∃ Z : Place s.Fn, Z ≠ O ∧ Z ∈ marks s.f ∧ Z.res (s.f j) = 0 := by
    intro j hnc
    have hlead : Leading O 1 (s.f j) := by
      by_contra hnot
      have hb0 := (hbelow j).drop hnot
      obtain ⟨a, ha⟩ := constant_of_reg hb0.reg_all
      exact hnc ⟨a, ha⟩
    obtain ⟨Z, hZne, hZres⟩ := hlead.exists_res (by decide) 0
    have hZpos : 0 < Z.ord (s.f j) := by
      have := hlead.pos_of_res (by decide) hZne hZres
      simpa only [map_zero, sub_zero] using this
    refine ⟨Z, hZne, ?_, hZres⟩
    refine ⟨0, j, ?_⟩
    have h0 : Z.ord (s.f 0) = 0 := by simp [Curve.f, coords]
    omega
  -- Puisque `s.r = (marks s.f).ncard ≤ 2` et `O ∈ marks s.f`, deux zéros distincts de `O` coïncident.
  have huniq : ∀ Z₁ Z₂ : Place s.Fn,
      Z₁ ≠ O → Z₁ ∈ marks s.f → Z₂ ≠ O → Z₂ ∈ marks s.f → Z₁ = Z₂ := by
    intro Z₁ Z₂ h1ne h1m h2ne h2m
    by_contra h12
    have hsub : ({O, Z₁, Z₂} : Set (Place s.Fn)) ⊆ marks s.f := by
      intro P hP
      rcases hP with rfl | rfl | rfl <;> assumption
    have hcard : ({O, Z₁, Z₂} : Set (Place s.Fn)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h1ne.symm, h2ne.symm]),
        Set.ncard_insert_of_notMem (by simp [h12]), Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub (marks_finite s.f)
    unfold Curve.r at hr2
    omega
  -- Relever le point `x ∈ locus s.poly` en une place `Px` de `s.Fn`.
  obtain ⟨Px, hPx_eq⟩ := Curve.exists_lift s hx_locus
  have hPx_f : ∀ j : Fin 4, Px.res (s.f j) = coords x j := fun j => congrFun hPx_eq j
  have hres3 : ∀ Z : Place s.Fn, Z ≠ O → Z.res (s.f 3) = -1 - Z.res (s.f 1) - Z.res (s.f 2) := by
    intro Z hZne
    have hr1 := (hbelow 1).reg hZne
    have hr2' := (hbelow 2).reg hZne
    change Z.res (-1 - s.f 1 - s.f 2) = _
    rw [Z.res_sub (Z.reg_sub ((Z.reg_neg).mpr Z.reg_one) hr1) hr2',
      Z.res_sub ((Z.reg_neg).mpr Z.reg_one) hr1, Z.res_neg 1, Z.res_one]
  -- Analyse par cas selon quelles coordonnées parmi `s.f 1, s.f 2, s.f 3` sont constantes.
  by_cases h1 : Nonconstant (s.f 1)
  · by_cases h2 : Nonconstant (s.f 2)
    · by_cases h3 : Nonconstant (s.f 3)
      · -- Les 3 sont non constantes ⇒ même zéro `Z ≠ O` ⇒ `1 = 0`, contradiction !
        obtain ⟨Z₁, hZ1ne, hZ1m, hZ1r⟩ := hzero_mark 1 h1
        obtain ⟨Z₂, hZ2ne, hZ2m, hZ2r⟩ := hzero_mark 2 h2
        obtain ⟨Z₃, hZ3ne, hZ3m, hZ3r⟩ := hzero_mark 3 h3
        have e12 := huniq Z₁ Z₂ hZ1ne hZ1m hZ2ne hZ2m
        have e13 := huniq Z₁ Z₃ hZ1ne hZ1m hZ3ne hZ3m
        subst e12; subst e13
        have hsumZ := hres3 Z₁ hZ1ne
        rw [hZ1r, hZ2r, hZ3r] at hsumZ
        norm_num at hsumZ
      · -- `s.f 3` constante, `s.f 1` et `s.f 2` non constantes ⇒ `x 0 + x 1 = 0`.
        rw [Nonconstant, not_not] at h3
        obtain ⟨c, hc⟩ := h3
        obtain ⟨Z₁, hZ1ne, hZ1m, hZ1r⟩ := hzero_mark 1 h1
        obtain ⟨Z₂, hZ2ne, hZ2m, hZ2r⟩ := hzero_mark 2 h2
        have e12 := huniq Z₁ Z₂ hZ1ne hZ1m hZ2ne hZ2m
        subst e12
        have hc_eq : c = -1 := by
          have hZ3 : Z₁.res (s.f 3) = c := by rw [← hc, Z₁.res_algebraMap]
          have hsumZ := hres3 Z₁ hZ1ne
          rw [hZ3, hZ1r, hZ2r] at hsumZ
          linear_combination hsumZ
        have hx3 : -1 - x 0 - x 1 = c := by
          have := hPx_f 3
          rw [← hc, Px.res_algebraMap] at this
          simpa [coords] using this.symm
        right; right; linear_combination -hx3 - hc_eq
    · -- `s.f 2` constante (`s.χ 1 = C b`), `s.f 1` non constante ⇒ `1 + x 1 = 0`.
      rw [Nonconstant, not_not] at h2
      obtain ⟨b, hb⟩ := h2
      have h3 : Nonconstant (s.f 3) := by
        rintro ⟨c, hc⟩
        apply h1
        refine ⟨-1 - b - c, ?_⟩
        have hsum_eq : s.f 1 = -1 - s.f 2 - s.f 3 := by
          change s.χ 0 = -1 - s.χ 1 - (-1 - s.χ 0 - s.χ 1); ring
        rw [hsum_eq, ← hb, ← hc]; simp
      obtain ⟨Z₁, hZ1ne, hZ1m, hZ1r⟩ := hzero_mark 1 h1
      obtain ⟨Z₃, hZ3ne, hZ3m, hZ3r⟩ := hzero_mark 3 h3
      have e13 := huniq Z₁ Z₃ hZ1ne hZ1m hZ3ne hZ3m
      subst e13
      have hb_eq : b = -1 := by
        have hZ2 : Z₁.res (s.f 2) = b := by rw [← hb, Z₁.res_algebraMap]
        have hsumZ := hres3 Z₁ hZ1ne
        rw [hZ3r, hZ1r, hZ2] at hsumZ
        linear_combination hsumZ
      have hx2 : x 1 = b := by
        have := hPx_f 2
        rw [← hb, Px.res_algebraMap] at this
        simpa [coords] using this.symm
      right; left; linear_combination hx2 + hb_eq
  · -- `s.f 1` constante (`s.χ 0 = C a`). Alors `s.f 2` ne peut pas être constante non plus.
    rw [Nonconstant, not_not] at h1
    obtain ⟨a, ha⟩ := h1
    have h2 : Nonconstant (s.f 2) := by
      rintro ⟨b, hb⟩
      have htop := s.f_generate
      have hbot : IntermediateField.adjoin K (Set.range s.f) = ⊥ := by
        rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact IntermediateField.one_mem _
        · change s.f 1 ∈ (⊥ : IntermediateField K s.Fn)
          rw [← ha]; exact IntermediateField.algebraMap_mem _ a
        · change s.f 2 ∈ (⊥ : IntermediateField K s.Fn)
          rw [← hb]; exact IntermediateField.algebraMap_mem _ b
        · change -1 - s.χ 0 - s.χ 1 ∈ (⊥ : IntermediateField K s.Fn)
          have h1' : s.χ 0 = algebraMap K s.Fn a := ha.symm
          have h2' : s.χ 1 = algebraMap K s.Fn b := hb.symm
          rw [h1', h2']
          exact sub_mem (sub_mem (neg_mem (IntermediateField.one_mem _))
            (IntermediateField.algebraMap_mem _ a)) (IntermediateField.algebraMap_mem _ b)
      have hdeg0 : deg (lineDiv s.f) = 0 := by
        rw [hlineO, deg_single]
        -- Contradiction : `s.Fn` contient un élément transcendantal (`IsCurve`).
        exfalso
        obtain ⟨t, ht_nc, _⟩ := IsCurve.exists_nonconstant_finite (F := s.Fn)
        have ht_mem : t ∈ (⊥ : IntermediateField K s.Fn) := by rw [← hbot, htop]; trivial
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp ht_mem
        exact ht_nc ⟨c, hc⟩
      omega
    have h3 : Nonconstant (s.f 3) := by
      rintro ⟨c, hc⟩
      apply h2
      refine ⟨-1 - a - c, ?_⟩
      have hsum_eq : s.f 2 = -1 - s.f 1 - s.f 3 := by
        change s.χ 1 = -1 - s.χ 0 - (-1 - s.χ 0 - s.χ 1); ring
      rw [hsum_eq, ← ha, ← hc]; simp
    obtain ⟨Z₂, hZ2ne, hZ2m, hZ2r⟩ := hzero_mark 2 h2
    obtain ⟨Z₃, hZ3ne, hZ3m, hZ3r⟩ := hzero_mark 3 h3
    have e23 := huniq Z₂ Z₃ hZ2ne hZ2m hZ3ne hZ3m
    subst e23
    have ha_eq : a = -1 := by
      have hZ1 : Z₂.res (s.f 1) = a := by rw [← ha, Z₂.res_algebraMap]
      have hsumZ := hres3 Z₂ hZ2ne
      rw [hZ3r, hZ2r, hZ1] at hsumZ
      linear_combination hsumZ
    have hx1 : x 0 = a := by
      have := hPx_f 1
      rw [← ha, Px.res_algebraMap] at this
      simpa [coords] using this.symm
    left; linear_combination hx1 + ha_eq

end WronskianEngine

/-! ## Bloc 3 : Pont arithmétique vers `NTermABCConjectureStmt` pour `k = 4` -/

section FourTermBridge

open NumberField IsDedekindDomain OAI.NumberTheory.Transcendence.Arith

/-- Copie textuelle exacte de `Assumptions.radical` (`assumptions/Assumptions/Helpers.lean`). -/
def perfectNumberRadical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Spécialisation exacte au cas `k = 4` (`2 * 4 - 5 + ε = 3 + ε`) de
`Assumptions.NTermABCConjectureStmt` (`assumptions/Assumptions/ExternalConjectures.lean`). -/
abbrev PerfectNumber_FourTermABCStmt (K4 : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < K4 ε ∧
    ∀ L : List ℤ, L.length = 4 → (∀ x ∈ L, x ≠ 0) →
      L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 →
      L.sum = 0 →
      (∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0) →
      ∀ x ∈ L, (x.natAbs : ℝ) <
        K4 ε * (perfectNumberRadical (L.map Int.natAbs).prod : ℝ) ^ (3 + ε)

private lemma bezout_four (a : Fin 4 → ℤ)
    (hgcd : Nat.gcd (a 0).natAbs (Nat.gcd (a 1).natAbs (Nat.gcd (a 2).natAbs (a 3).natAbs)) = 1) :
    ∃ c : Fin 4 → ℤ, ∑ i : Fin 4, c i * a i = 1 := by
  let g23 : ℤ := Int.gcd (a 2) (a 3)
  let g123 : ℤ := Int.gcd (a 1) g23
  let g0123 : ℤ := Int.gcd (a 0) g123
  have h23 : g23 = a 2 * Int.gcdA (a 2) (a 3) + a 3 * Int.gcdB (a 2) (a 3) :=
    Int.gcd_eq_gcd_ab (a 2) (a 3)
  have h123 : g123 = a 1 * Int.gcdA (a 1) g23 + g23 * Int.gcdB (a 1) g23 :=
    Int.gcd_eq_gcd_ab (a 1) g23
  have h0123 : g0123 = a 0 * Int.gcdA (a 0) g123 + g123 * Int.gcdB (a 0) g123 :=
    Int.gcd_eq_gcd_ab (a 0) g123
  have hg1 : g0123 = 1 := by
    dsimp only [g0123, g123, g23]
    rw [Int.gcd, Int.gcd, Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]
    exact_mod_cast hgcd
  let c : Fin 4 → ℤ :=
    ![Int.gcdA (a 0) g123,
      Int.gcdB (a 0) g123 * Int.gcdA (a 1) g23,
      Int.gcdB (a 0) g123 * Int.gcdB (a 1) g23 * Int.gcdA (a 2) (a 3),
      Int.gcdB (a 0) g123 * Int.gcdB (a 1) g23 * Int.gcdB (a 2) (a 3)]
  refine ⟨c, ?_⟩
  rw [Fin.sum_univ_four]
  have hc0 : c 0 = Int.gcdA (a 0) g123 := rfl
  have hc1 : c 1 = Int.gcdB (a 0) g123 * Int.gcdA (a 1) g23 := rfl
  have hc2 : c 2 = Int.gcdB (a 0) g123 * Int.gcdB (a 1) g23 * Int.gcdA (a 2) (a 3) := rfl
  have hc3 : c 3 = Int.gcdB (a 0) g123 * Int.gcdB (a 1) g23 * Int.gcdB (a 2) (a 3) := rfl
  rw [hc0, hc1, hc2, hc3]
  linear_combination hg1 - h0123 - Int.gcdB (a 0) g123 * h123 -
    Int.gcdB (a 0) g123 * Int.gcdB (a 1) g23 * h23

/-- Pour un quadruplet d'entiers globalement premiers entre eux, la hauteur projective logarithmique
`hgt (fun i => (a i : K))` vaut `log (max_i |a i|)`. -/
private lemma hgt_int_coprime_ge (a : Fin 4 → ℤ) (ha : ∀ i, a i ≠ 0)
    (hbez : ∃ c : Fin 4 → ℤ, ∑ i : Fin 4, c i * a i = 1) (j : Fin 4) :
    Real.log ((a j).natAbs : ℝ) ≤ hgt (fun i : Fin 4 => (a i : K)) := by
  obtain ⟨c, hc⟩ := hbez
  -- Descente dans `ℚ` par invariance de `projectiveHeight` par plongement.
  have hmap : hgt (fun i : Fin 4 => (a i : K)) = projectiveHeight (fun i : Fin 4 => (a i : ℚ)) := by
    have heq : (fun i : Fin 4 => (a i : K)) = (fun i => algebraMap ℚ K (a i : ℚ)) := by
      ext i; simp
    rw [heq]
    exact projectiveHeight_map (algebraMap ℚ K) (fun i => (a i : ℚ))
  rw [hmap, projectiveHeight_eq (Set.finite_range _), Module.finrank_self, Nat.cast_one, div_one]
  have hne : (fun i : Fin 4 => (a i : ℚ)) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    exact ha 0 (by simpa using this)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hne]
  -- À toute place finie `v` de `ℚ`, `⨆ i, v (a i) = 1` grâce à l'identité de Bézout.
  have hna : ∀ v : FinitePlace ℚ, (⨆ i : Fin 4, v (a i : ℚ)) = 1 := by
    intro v
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb : ∀ z : ℤ, v (z : ℚ) ≤ 1 := fun z =>
      hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
    refine le_antisymm (ciSup_le fun i => hb (a i)) ?_
    have hbdd : BddAbove (Set.range fun i : Fin 4 => v (a i : ℚ)) :=
      (Set.finite_range _).bddAbove
    have hterm : ∀ i : Fin 4, v ((c i : ℚ) * (a i : ℚ)) ≤ ⨆ k : Fin 4, v (a k : ℚ) := fun i => by
      rw [map_mul]
      calc
        v (c i : ℚ) * v (a i : ℚ) ≤ 1 * v (a i : ℚ) :=
          mul_le_mul_of_nonneg_right (hb (c i)) (apply_nonneg v _)
        _ = v (a i : ℚ) := one_mul _
        _ ≤ ⨆ k : Fin 4, v (a k : ℚ) := le_ciSup hbdd i
    have hsum1 : (1 : ℚ) = ∑ i : Fin 4, (c i : ℚ) * (a i : ℚ) := by
      exact_mod_cast hc.symm
    have h1 : (1 : ℝ) = v (∑ i : Fin 4, (c i : ℚ) * (a i : ℚ)) := by
      rw [← hsum1, map_one]
    rw [h1, Fin.sum_univ_four]
    exact (hv _ _).trans (max_le ((hv _ _).trans (max_le ((hv _ _).trans (max_le (hterm 0) (hterm 1)))
      (hterm 2))) (hterm 3))
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Module.finrank_self, pow_one]
  have hpos : (0 : ℝ) < ((a j).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (ha j)
  refine Real.log_le_log hpos ?_
  have hnorm : ((a j).natAbs : ℝ) = ‖a j‖ := by
    rw [Int.norm_eq_abs]
    rcases Int.natAbs_eq (a j) with h | h
    · have hR : ((a j : ℤ) : ℝ) = ((a j).natAbs : ℝ) := by
        rw [← Int.cast_natCast, ← h]
      rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
    · have hR : ((a j : ℤ) : ℝ) = -((a j).natAbs : ℝ) := by
        rw [← Int.cast_natCast, ← Int.cast_neg, ← h]
      rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hnorm]
  exact le_ciSup (f := fun i : Fin 4 => ‖a i‖) (Set.finite_range _).bddAbove j

private local instance instFiniteDimensionalBot : FiniteDimensional ℚ (⊥ : Num) :=
  Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_bot]; exact zero_lt_one)

private local instance instNumberFieldBot : NumberField (⊥ : Num) := NumberField.mk

/-- L'anneau des entiers du sous-corps minimal `(⊥ : Num)` (isomorphe à `ℚ`) est isomorphe à `ℤ`. -/
private def ringOfIntegersBotEquivInt : ℤ ≃+* 𝓞 (⊥ : Num) := by
  refine RingEquiv.ofBijective (Int.castRingHom (𝓞 (⊥ : Num))) ⟨Int.cast_injective, ?_⟩
  intro z
  let e := IntermediateField.botEquiv ℚ K
  have hint : IsIntegral ℤ (e z.1) := z.2.map e.toRingHom.toIntAlgHom
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨n, Subtype.ext ?_⟩
  apply e.injective
  change e (n : (⊥ : Num)) = e z.1
  rw [map_intCast]
  exact hn

/-- Borne supérieure du radical logarithmique sur `(⊥ : Num)` par `log (rad(∏ |a i|))`. -/
private lemma radical_bot_int_le (a : Fin 4 → ℤ) (ha : ∀ i, a i ≠ 0) :
    radical (fun i : Fin 4 => (a i : (⊥ : Num))) ≤
      Real.log (perfectNumberRadical ((a 0).natAbs * (a 1).natAbs * (a 2).natAbs * (a 3).natAbs) : ℝ) := by
  let E := (⊥ : Num)
  let N : ℕ := (a 0).natAbs * (a 1).natAbs * (a 2).natAbs * (a 3).natAbs
  have hN0 : N ≠ 0 := by
    simp only [N, mul_ne_zero_iff, Int.natAbs_ne_zero]
    exact ⟨⟨⟨ha 0, ha 1⟩, ha 2⟩, ha 3⟩
  have hfinrankQ : Module.finrank ℚ E = 1 := IntermediateField.finrank_bot
  -- `eZ : ℤ ≃+* 𝓞 E` et `Module.finrank ℤ (𝓞 E) = 1`.
  let eZ : ℤ ≃+* 𝓞 E := ringOfIntegersBotEquivInt
  have hfinrankZ : Module.finrank ℤ (𝓞 E) = 1 := by
    have hlin : ℤ ≃ₗ[ℤ] 𝓞 E :=
      { toFun := eZ
        invFun := eZ.symm
        left_inv := eZ.left_inv
        right_inv := eZ.right_inv
        map_add' := eZ.map_add
        map_smul' := fun r x => by
          change eZ (r * x) = r • eZ x
          rw [map_mul, zsmul_eq_mul]
          rfl }
    rw [← hlin.finrank_eq, Module.finrank_self]
  -- Support fini des places contribuant au radical.
  let S : Set (HeightOneSpectrum (𝓞 E)) :=
    {v | ¬ ∀ i j : Fin 4, v.valuation E (a i : E) = v.valuation E (a j : E)}
  have hS_fin : S.Finite := finite_radical_places (fun i => by exact_mod_cast ha i)
  let T : Finset (HeightOneSpectrum (𝓞 E)) := hS_fin.toFinset
  have hrad_sum : radical (fun i : Fin 4 => (a i : E)) =
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    unfold radical
    rw [finsum_eq_sum_of_support_subset _ (s := T) (fun v hv => by
      rw [Function.mem_support] at hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro hall
      exact hv (ite_eq_left hall))]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : ¬ ∀ i j : Fin 4, v.valuation E (a i : E) = v.valuation E (a j : E) :=
      (Set.Finite.mem_toFinset hS_fin).mp hv
    rw [ite_eq_right hv', hfinrankQ, Nat.cast_one, div_one]
  -- Pour chaque `v ∈ T`, `Ideal.absNorm v.asIdeal` est un nombre premier divisant `N`
  -- et caractérise entièrement `v.asIdeal`.
  have hv_prop : ∀ v ∈ T,
      v.asIdeal = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 E)} ∧
      (Ideal.absNorm v.asIdeal).Prime ∧
      Ideal.absNorm v.asIdeal ∈ N.primeFactors := by
    intro v hv
    have hv' : ¬ ∀ i j : Fin 4, v.valuation E (a i : E) = v.valuation E (a j : E) :=
      (Set.Finite.mem_toFinset hS_fin).mp hv
    -- Il existe `i₁` tel que `v.valuation E (a i₁) < 1`, donc `(a i₁ : 𝓞 E) ∈ v.asIdeal`.
    have hex_mem : ∃ i₁ : Fin 4, (a i₁ : 𝓞 E) ∈ v.asIdeal := by
      have hle : ∀ i : Fin 4, v.valuation E (a i : E) ≤ 1 := fun i => by
        have : (a i : E) = algebraMap (𝓞 E) E (a i : 𝓞 E) := by simp
        rw [this]
        exact v.valuation_le_one (a i : 𝓞 E)
      by_contra hno
      push Not at hno
      have hall1 : ∀ i : Fin 4, v.valuation E (a i : E) = 1 := fun i => by
        refine le_antisymm (hle i) (le_of_not_gt fun hlt => ?_)
        have : (a i : E) = algebraMap (𝓞 E) E (a i : 𝓞 E) := by simp
        rw [this] at hlt
        exact hno i ((v.valuation_lt_one_iff_mem (a i : 𝓞 E)).mp hlt)
      exact hv' (fun i j => (hall1 i).trans (hall1 j).symm)
    obtain ⟨i₁, hi₁⟩ := hex_mem
    -- Idéal premier non nul `I = v.asIdeal.comap eZ` de `ℤ` → engendré par un nombre premier `p`.
    let I : Ideal ℤ := v.asIdeal.comap eZ.toRingHom
    have hI_prime : I.IsPrime := v.isPrime.comap eZ.toRingHom
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      have : a i₁ ∈ I := by
        change eZ (a i₁) ∈ v.asIdeal
        simpa [eZ, ringOfIntegersBotEquivInt] using hi₁
      rw [hbot, Ideal.mem_bot] at this
      exact ha i₁ this
    let g : ℤ := Submodule.IsPrincipal.generator I
    have hI_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hI_ne
      rw [hI_span, hg0, Ideal.span_singleton_zero]
    have hg_prime : Prime g :=
      (Ideal.span_singleton_prime hg_ne).mp (hI_span ▸ hI_prime)
    let p : ℕ := g.natAbs
    have hp_prime : p.Prime := Int.prime_iff_natAbs_prime.mp hg_prime
    have hI_p : I = Ideal.span {(p : ℤ)} := by
      rw [hI_span]
      rcases Int.natAbs_eq g with hpos | hneg
      · rw [← hpos]
      · have : g = -(p : ℤ) := by omega
        rw [this, Ideal.span_singleton_neg]
    have hv_span : v.asIdeal = Ideal.span {(p : 𝓞 E)} := by
      have hmap_I : I.map eZ.toRingHom = v.asIdeal := by
        ext x
        constructor
        · intro hx
          refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
            (fun r _ _ hx => Ideal.mul_mem_left _ r hx) hx
          rintro _ ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          have hy : eZ.symm x ∈ I := by
            change eZ (eZ.symm x) ∈ v.asIdeal
            rwa [eZ.apply_symm_apply]
          have : x = eZ (eZ.symm x) := (eZ.apply_symm_apply x).symm
          rw [this]
          exact Ideal.mem_map_of_mem eZ.toRingHom hy
      rw [← hmap_I, hI_p, Ideal.map_span, Set.image_singleton]
      have : eZ.toRingHom (p : ℤ) = (p : 𝓞 E) := by simp [eZ, ringOfIntegersBotEquivInt]
      rw [this]
    have habs : Ideal.absNorm v.asIdeal = p := by
      rw [hv_span, Ideal.absNorm_span_natCast, hfinrankZ, pow_one]
    have hp_dvd_i1 : p ∣ (a i₁).natAbs := by
      have hmemI : a i₁ ∈ I := by
        change eZ (a i₁) ∈ v.asIdeal
        simpa [eZ, ringOfIntegersBotEquivInt] using hi₁
      rw [hI_p, Ideal.mem_span_singleton] at hmemI
      exact Int.natCast_dvd.mp hmemI
    have hp_dvd_N : p ∣ N := by
      fin_cases i₁
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_i1 _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_dvd_i1 _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_dvd_i1 _) _
      · exact dvd_mul_of_dvd_right hp_dvd_i1 _
    rw [habs]
    exact ⟨hv_span, hp_prime, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, hN0⟩⟩
  -- Injectivité de `v ↦ Ideal.absNorm v.asIdeal` sur `T` et majoration par la somme sur `N.primeFactors`.
  let f : HeightOneSpectrum (𝓞 E) → ℕ := fun v => Ideal.absNorm v.asIdeal
  have hinj : Set.InjOn f ↑T := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 := (hv_prop v₁ hv₁).1
    have h2 := (hv_prop v₂ hv₂).1
    apply HeightOneSpectrum.ext
    rw [h1, h2]
    change Ideal.span {((f v₁ : ℕ) : 𝓞 E)} = Ideal.span {((f v₂ : ℕ) : 𝓞 E)}
    rw [heq]
  have hsub : T.image f ⊆ N.primeFactors := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    exact (hv_prop v hv).2.2
  rw [hrad_sum]
  calc
    ∑ v ∈ T, Real.log (f v : ℝ)
        = ∑ p ∈ T.image f, Real.log (p : ℝ) :=
          (Finset.sum_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) :=
      (Real.log_prod fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero).symm
    _ = Real.log (perfectNumberRadical N : ℝ) := by
      unfold perfectNumberRadical
      rw [Nat.cast_prod]

/-- Constante positive pour le cas `k = 4` de `NTermABC` déduite de `minimal_four_term_exception`. -/
def fourTermK (ε : ℝ) : ℝ :=
  if hε : 0 < ε then
    let C := Classical.choose ((minimal_four_term_exception.1 (3 + ε) (by linarith)).upper 1 one_pos)
    Real.exp (C * cost 1 (⊥ : Num)) + 1
  else 1

/-- **Pont complet vers `NTermABC` (`k = 4`, exposant `3 + ε`)** :
`OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception` + théorème de Brownawell–Masser
(`exceptional_gt_three_imp_subsum`) impliquent la spécialisation exacte `k = 4` de
`Assumptions.NTermABCConjectureStmt`. -/
theorem bridge_fourTermABC : PerfectNumber_FourTermABCStmt fourTermK := by
  intro ε hε
  have hc1 : (1 : ℝ) < 3 + ε := by linarith
  have hc3 : (3 : ℝ) < 3 + ε := by linarith
  have hspec := Classical.choose_spec
    ((minimal_four_term_exception.1 (3 + ε) hc1).upper 1 one_pos)
  set C := Classical.choose ((minimal_four_term_exception.1 (3 + ε) hc1).upper 1 one_pos)
  have hK_eq : fourTermK ε = Real.exp (C * cost 1 (⊥ : Num)) + 1 := by
    unfold fourTermK
    rw [dite_eq_left hε]
  refine ⟨by rw [hK_eq]; positivity, ?_⟩
  intro L hlen hne hgcd hsum hsub x hxL
  -- Décomposer la liste `L` de longueur 4 en `[a₀, a₁, a₂, a₃]`.
  rcases L with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  let a : Fin 4 → ℤ := ![a₀, a₁, a₂, a₃]
  have ha_ne : ∀ i : Fin 4, a i ≠ 0 := by
    intro i; fin_cases i <;> exact hne _ (by simp [a])
  have ha_sum : a 0 + a 1 + a 2 + a 3 = 0 := by
    simpa [a, add_assoc] using hsum
  have ha_gcd : Nat.gcd (a 0).natAbs (Nat.gcd (a 1).natAbs (Nat.gcd (a 2).natAbs (a 3).natAbs)) = 1 := by
    simpa [a, List.foldr, Nat.gcd_zero_right] using hgcd
  have hbez := bezout_four a ha_gcd
  -- Construire le point projectif `pt = ![a₁/a₀, a₂/a₀] : Fin 2 → K`.
  have ha0K : (a 0 : K) ≠ 0 := by exact_mod_cast ha_ne 0
  let pt : Fin 2 → K := ![(a 1 : K) / (a 0 : K), (a 2 : K) / (a 0 : K)]
  have hcoords : ∀ i : Fin 4, coords pt i = (a i : K) / (a 0 : K) := by
    intro i
    fin_cases i
    · change (1 : K) = (a 0 : K) / (a 0 : K)
      exact (div_self ha0K).symm
    · rfl
    · rfl
    · change -1 - (a 1 : K) / (a 0 : K) - (a 2 : K) / (a 0 : K) = (a 3 : K) / (a 0 : K)
      have ha_sumK : (a 0 : K) + (a 1 : K) + (a 2 : K) + (a 3 : K) = 0 := by
        exact_mod_cast ha_sum
      field_simp [ha0K]
      linear_combination -ha_sumK
  have hU : U pt := by
    intro i
    rw [hcoords i]
    exact div_ne_zero (by exact_mod_cast ha_ne i) ha0K
  have hmem_bot : ∀ i : Fin 4, coords pt i ∈ (⊥ : Num) := by
    intro i
    rw [hcoords i]
    exact div_mem (IntermediateField.intCast_mem _ (a i)) (IntermediateField.intCast_mem _ (a 0))
  -- Vérifier que `pt ∉ exceptional (3 + ε)` via l'absence de sous-somme nulle.
  have hnot_exc : pt ∉ exceptional (3 + ε) := by
    intro hexc
    rcases exceptional_gt_three_imp_subsum hc3 hexc with h01 | h02 | h12
    · have h01' : (a 0 : K) + (a 1 : K) = 0 := by
        have h1 : 1 + (a 1 : K) / (a 0 : K) = 0 := h01
        have h2 := congrArg (· * (a 0 : K)) h1
        simp only [add_mul, one_mul, div_mul_cancel₀ _ ha0K, zero_mul] at h2
        exact h2
      have h01Z : a₀ + a₁ = 0 := by exact_mod_cast h01'
      exact hsub [a₀, a₁] (.cons_cons a₀ (.cons_cons a₁ (.cons a₂ (.cons a₃ .slnil))))
        (List.cons_ne_nil _ _) (by simp) (by simpa using h01Z)
    · have h02' : (a 0 : K) + (a 2 : K) = 0 := by
        have h1 : 1 + (a 2 : K) / (a 0 : K) = 0 := h02
        have h2 := congrArg (· * (a 0 : K)) h1
        simp only [add_mul, one_mul, div_mul_cancel₀ _ ha0K, zero_mul] at h2
        exact h2
      have h02Z : a₀ + a₂ = 0 := by exact_mod_cast h02'
      exact hsub [a₀, a₂] (.cons_cons a₀ (.cons a₁ (.cons_cons a₂ (.cons a₃ .slnil))))
        (List.cons_ne_nil _ _) (by simp) (by simpa using h02Z)
    · have h12' : (a 1 : K) + (a 2 : K) = 0 := by
        have h1 : (a 1 : K) / (a 0 : K) + (a 2 : K) / (a 0 : K) = 0 := h12
        have h2 := congrArg (· * (a 0 : K)) h1
        simp only [add_mul, div_mul_cancel₀ _ ha0K, zero_mul] at h2
        exact h2
      have h12Z : a₁ + a₂ = 0 := by exact_mod_cast h12'
      exact hsub [a₁, a₂] (.cons a₀ (.cons_cons a₁ (.cons_cons a₂ (.cons a₃ .slnil))))
        (List.cons_ne_nil _ _) (by simp) (by simpa using h12Z)
  -- Appliquer la borne supérieure de `minimal_four_term_exception`.
  have hmain := hspec (⊥ : Num) pt hU hnot_exc hmem_bot
  -- Invariance de `hgt` et `rad` par multiplication par `a 0`.
  have hhgt_eq : hgt (coords pt) = hgt (fun i : Fin 4 => (a i : K)) := by
    let v : Fin 4 → (⊥ : Num) := fun i => ⟨coords pt i, hmem_bot i⟩
    have hv_eq : coords pt = fun i => algebraMap (⊥ : Num) K (v i) := rfl
    have ha_eq : (fun i : Fin 4 => (a i : K)) = fun i => algebraMap (⊥ : Num) K (a i : (⊥ : Num)) := by
      ext i; simp
    unfold hgt
    rw [hv_eq, ha_eq, projectiveHeight_map (algebraMap (⊥ : Num) K) v,
      projectiveHeight_map (algebraMap (⊥ : Num) K) (fun i => (a i : (⊥ : Num))),
      ← tupleHeight_eq, ← tupleHeight_eq]
    have hsmul : (a 0 : (⊥ : Num)) • v = fun i : Fin 4 => (a i : (⊥ : Num)) := by
      ext i
      change (a 0 : K) * coords pt i = (a i : K)
      rw [hcoords i, mul_div_cancel₀ _ ha0K]
    rw [← hsmul, tupleHeight_smul _ (by exact_mod_cast ha_ne 0)]
  have hrad_eq : rad (⊥ : Num) (coords pt) = radical (fun i : Fin 4 => (a i : (⊥ : Num))) := by
    rw [rad_eq hmem_bot]
    have hsmul : (a 0 : (⊥ : Num)) • (fun i => (⟨coords pt i, hmem_bot i⟩ : (⊥ : Num))) =
        fun i : Fin 4 => (a i : (⊥ : Num)) := by
      ext i
      change (a 0 : K) * coords pt i = (a i : K)
      rw [hcoords i, mul_div_cancel₀ _ ha0K]
    rw [← hsmul, radical_smul _ (by exact_mod_cast ha_ne 0)]
  -- Trouver l'indice `j : Fin 4` correspondant à `x ∈ [a₀, a₁, a₂, a₃]`.
  have hx_idx : ∃ j : Fin 4, a j = x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
    rcases hxL with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  obtain ⟨j, rfl⟩ := hx_idx
  have hprod_eq : ([a₀, a₁, a₂, a₃].map Int.natAbs).prod =
      (a 0).natAbs * (a 1).natAbs * (a 2).natAbs * (a 3).natAbs := by
    simp [a, mul_assoc]
  rw [hprod_eq]
  set N := (a 0).natAbs * (a 1).natAbs * (a 2).natAbs * (a 3).natAbs
  have hR_pos : (0 : ℝ) < (perfectNumberRadical N : ℝ) := by
    unfold perfectNumberRadical
    exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hlog_le : Real.log ((a j).natAbs : ℝ) ≤
      (3 + ε) * Real.log (perfectNumberRadical N : ℝ) + C * cost 1 (⊥ : Num) := by
    calc
      Real.log ((a j).natAbs : ℝ)
          ≤ hgt (fun i : Fin 4 => (a i : K)) := hgt_int_coprime_ge a ha_ne hbez j
      _ = hgt (coords pt) := hhgt_eq.symm
      _ ≤ (3 + ε) * rad (⊥ : Num) (coords pt) + C * cost 1 (⊥ : Num) := hmain
      _ = (3 + ε) * radical (fun i : Fin 4 => (a i : (⊥ : Num))) + C * cost 1 (⊥ : Num) := by
        rw [hrad_eq]
      _ ≤ (3 + ε) * Real.log (perfectNumberRadical N : ℝ) + C * cost 1 (⊥ : Num) := by
        gcongr
        exact radical_bot_int_le a ha_ne
  have hexp := Real.exp_le_exp.mpr hlog_le
  have haj_pos : (0 : ℝ) < ((a j).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (ha_ne j)
  rw [Real.exp_log haj_pos, Real.exp_add, mul_comm (3 + ε), ← Real.rpow_def_of_pos hR_pos,
    mul_comm ((perfectNumberRadical N : ℝ) ^ (3 + ε))] at hexp
  have hpow_pos : (0 : ℝ) < (perfectNumberRadical N : ℝ) ^ (3 + ε) :=
    Real.rpow_pos_of_pos hR_pos (3 + ε)
  rw [hK_eq]
  calc
    ((a j).natAbs : ℝ)
        ≤ Real.exp (C * cost 1 (⊥ : Num)) * (perfectNumberRadical N : ℝ) ^ (3 + ε) := hexp
    _ < (Real.exp (C * cost 1 (⊥ : Num)) + 1) * (perfectNumberRadical N : ℝ) ^ (3 + ε) :=
      mul_lt_mul_of_pos_right (by linarith) hpow_pos

end FourTermBridge

/-! ## Bloc 4 : Pont complet `LinearForms.jointRadicalBound` → `JointRadicalBoundStmt` -/

section JointRadicalBridge

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open NumberField IsDedekindDomain

/-- Copie textuelle exacte de `Assumptions.JointRadicalBoundStmt`
(`assumptions/Assumptions/ExternalConjectures.lean`). -/
abbrev PerfectNumber_JointRadicalBoundStmt : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η →
    ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ (a b c : Fin k → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
        (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
          C * (perfectNumberRadical (∏ i : Fin k, a i * b i * c i) : ℝ)

/-- L'anneau des entiers de `ℚ` est isomorphe à `ℤ`. -/
private def ringOfIntegersRatEquivInt : ℤ ≃+* 𝓞 ℚ := by
  refine RingEquiv.ofBijective (Int.castRingHom (𝓞 ℚ)) ⟨Int.cast_injective, ?_⟩
  intro z
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp z.2
  exact ⟨n, Subtype.ext hn⟩

/-- Pour `0 < c` et `a` premier avec `c`, `log c ≤ height (a / c)` dans `ℚ`. -/
private lemma log_le_height_rat_coprime {a c : ℕ} (hc : 0 < c)
    (hcop : Nat.Coprime a c) : Real.log (c : ℝ) ≤ height ((a : ℚ) / (c : ℚ)) := by
  let v : Option Unit → ℚ := fun i => Option.elim i 1 (fun _ => (a : ℚ) / (c : ℚ))
  let w : Option Unit → ℤ := fun i => Option.elim i (c : ℤ) (fun _ => (a : ℤ))
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hsmul : (c : ℚ) • v = fun i => (w i : ℚ) := by
    ext (_ | _)
    · change (c : ℚ) * 1 = (c : ℚ); ring
    · change (c : ℚ) * ((a : ℚ) / (c : ℚ)) = (a : ℚ)
      exact mul_div_cancel₀ _ hcQ
  have hh_eq : height ((a : ℚ) / (c : ℚ)) = projectiveHeight (fun i => (w i : ℚ)) := by
    change projectiveHeight v = projectiveHeight (fun i => (w i : ℚ))
    rw [← tupleHeight_eq, ← tupleHeight_eq, ← hsmul, tupleHeight_smul v hcQ]
  rw [hh_eq, projectiveHeight_eq (Set.finite_range _), Module.finrank_self, Nat.cast_one, div_one]
  have hne : (fun i => (w i : ℚ)) ≠ 0 := by
    intro h0
    have := congrFun h0 none
    exact hcQ (by simpa [w] using this)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hne]
  -- Identité de Bézout : `u * c + t * a = 1`.
  have hbez : (a : ℤ) * Int.gcdA (a : ℤ) (c : ℤ) + (c : ℤ) * Int.gcdB (a : ℤ) (c : ℤ) = 1 := by
    have h1 := (Int.gcd_eq_gcd_ab (a : ℤ) (c : ℤ)).symm
    have hg : a.gcd c = 1 := hcop
    simpa [Int.gcd, hg] using h1
  have hna : ∀ vp : FinitePlace ℚ, (⨆ i : Option Unit, vp (w i : ℚ)) = 1 := by
    intro vp
    have hvp : IsNonarchimedean (vp ·) := FinitePlace.add_le vp
    have hb : ∀ z : ℤ, vp (z : ℚ) ≤ 1 := fun z =>
      hvp.apply_intCast_le_one (map_zero_le vp 1) (map_one vp) (map_neg_eq_map vp)
    refine le_antisymm (ciSup_le fun i => hb (w i)) ?_
    have hbdd : BddAbove (Set.range fun i : Option Unit => vp (w i : ℚ)) :=
      (Set.finite_range _).bddAbove
    have hsum1 : (1 : ℚ) = (a : ℚ) * (Int.gcdA (a : ℤ) (c : ℤ) : ℚ) +
        (c : ℚ) * (Int.gcdB (a : ℤ) (c : ℤ) : ℚ) := by
      exact_mod_cast hbez.symm
    have h1 : (1 : ℝ) = vp ((a : ℚ) * (Int.gcdA (a : ℤ) (c : ℤ) : ℚ) +
        (c : ℚ) * (Int.gcdB (a : ℤ) (c : ℤ) : ℚ)) := by
      rw [← hsum1, map_one]
    rw [h1]
    refine (hvp _ _).trans (max_le ?_ ?_)
    · dsimp only
      rw [map_mul]
      calc vp (a : ℚ) * vp (Int.gcdA (a : ℤ) (c : ℤ) : ℚ)
          ≤ vp (a : ℚ) * 1 := mul_le_mul_of_nonneg_left (hb _) (apply_nonneg vp _)
        _ = vp (w (some ()) : ℚ) := by simp [w]
        _ ≤ ⨆ i : Option Unit, vp (w i : ℚ) := le_ciSup hbdd (some ())
    · dsimp only
      rw [map_mul]
      calc vp (c : ℚ) * vp (Int.gcdB (a : ℤ) (c : ℤ) : ℚ)
          ≤ vp (c : ℚ) * 1 := mul_le_mul_of_nonneg_left (hb _) (apply_nonneg vp _)
        _ = vp (w none : ℚ) := by simp [w]
        _ ≤ ⨆ i : Option Unit, vp (w i : ℚ) := le_ciSup hbdd none
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Module.finrank_self, pow_one]
  refine Real.log_le_log (Nat.cast_pos.mpr hc) ?_
  have hnorm : (c : ℝ) = ‖w none‖ := by
    simp [w]
  rw [hnorm]
  exact le_ciSup (f := fun i : Option Unit => ‖w i‖) (Set.finite_range _).bddAbove none

/-- Borne supérieure du radical logarithmique sur `ℚ` pour toute famille finie d'entiers non nuls
divisant un même `N > 0`. -/
private lemma radical_rat_int_le {ι : Type} [Fintype ι] (w : ι → ℤ) (hw : ∀ x, w x ≠ 0)
    {N : ℕ} (hN0 : N ≠ 0) (hdvd : ∀ x, (w x).natAbs ∣ N) :
    radical (fun x : ι => (w x : ℚ)) ≤ Real.log (perfectNumberRadical N : ℝ) := by
  let eZ : ℤ ≃+* 𝓞 ℚ := ringOfIntegersRatEquivInt
  have hfinrankZ : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    have hlin : ℤ ≃ₗ[ℤ] 𝓞 ℚ :=
      { toFun := eZ
        invFun := eZ.symm
        left_inv := eZ.left_inv
        right_inv := eZ.right_inv
        map_add' := eZ.map_add
        map_smul' := fun r x => by
          change eZ (r * x) = r • eZ x
          rw [map_mul, zsmul_eq_mul]
          rfl }
    rw [← hlin.finrank_eq, Module.finrank_self]
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ¬ ∀ i j : ι, v.valuation ℚ (w i : ℚ) = v.valuation ℚ (w j : ℚ)}
  have hS_fin : S.Finite := finite_radical_places (fun i => by exact_mod_cast hw i)
  let T : Finset (HeightOneSpectrum (𝓞 ℚ)) := hS_fin.toFinset
  have hrad_sum : radical (fun x : ι => (w x : ℚ)) =
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    unfold radical
    rw [finsum_eq_sum_of_support_subset _ (s := T) (fun v hv => by
      rw [Function.mem_support] at hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro hall
      exact hv (ite_eq_left hall))]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : ¬ ∀ i j : ι, v.valuation ℚ (w i : ℚ) = v.valuation ℚ (w j : ℚ) :=
      (Set.Finite.mem_toFinset hS_fin).mp hv
    rw [ite_eq_right hv', Module.finrank_self, Nat.cast_one, div_one]
  have hv_prop : ∀ v ∈ T,
      v.asIdeal = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ)} ∧
      (Ideal.absNorm v.asIdeal).Prime ∧
      Ideal.absNorm v.asIdeal ∈ N.primeFactors := by
    intro v hv
    have hv' : ¬ ∀ i j : ι, v.valuation ℚ (w i : ℚ) = v.valuation ℚ (w j : ℚ) :=
      (Set.Finite.mem_toFinset hS_fin).mp hv
    have hex_mem : ∃ i₁ : ι, (w i₁ : 𝓞 ℚ) ∈ v.asIdeal := by
      have hle : ∀ i : ι, v.valuation ℚ (w i : ℚ) ≤ 1 := fun i => by
        have : (w i : ℚ) = algebraMap (𝓞 ℚ) ℚ (w i : 𝓞 ℚ) := by simp
        rw [this]
        exact v.valuation_le_one (w i : 𝓞 ℚ)
      by_contra hno
      push Not at hno
      have hall1 : ∀ i : ι, v.valuation ℚ (w i : ℚ) = 1 := fun i => by
        refine le_antisymm (hle i) (le_of_not_gt fun hlt => ?_)
        have : (w i : ℚ) = algebraMap (𝓞 ℚ) ℚ (w i : 𝓞 ℚ) := by simp
        rw [this] at hlt
        exact hno i ((v.valuation_lt_one_iff_mem (w i : 𝓞 ℚ)).mp hlt)
      exact hv' (fun i j => (hall1 i).trans (hall1 j).symm)
    obtain ⟨i₁, hi₁⟩ := hex_mem
    let I : Ideal ℤ := v.asIdeal.comap eZ.toRingHom
    have hI_prime : I.IsPrime := v.isPrime.comap eZ.toRingHom
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      have : w i₁ ∈ I := by
        change eZ (w i₁) ∈ v.asIdeal
        simpa [eZ, ringOfIntegersRatEquivInt] using hi₁
      rw [hbot, Ideal.mem_bot] at this
      exact hw i₁ this
    let g : ℤ := Submodule.IsPrincipal.generator I
    have hI_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hI_ne
      rw [hI_span, hg0, Ideal.span_singleton_zero]
    have hg_prime : Prime g :=
      (Ideal.span_singleton_prime hg_ne).mp (hI_span ▸ hI_prime)
    let p : ℕ := g.natAbs
    have hp_prime : p.Prime := Int.prime_iff_natAbs_prime.mp hg_prime
    have hI_p : I = Ideal.span {(p : ℤ)} := by
      rw [hI_span]
      rcases Int.natAbs_eq g with hpos | hneg
      · rw [← hpos]
      · have : g = -(p : ℤ) := by omega
        rw [this, Ideal.span_singleton_neg]
    have hv_span : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
      have hmap_I : I.map eZ.toRingHom = v.asIdeal := by
        ext x
        constructor
        · intro hx
          refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
            (fun r _ _ hx => Ideal.mul_mem_left _ r hx) hx
          rintro _ ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          have hy : eZ.symm x ∈ I := by
            change eZ (eZ.symm x) ∈ v.asIdeal
            rwa [eZ.apply_symm_apply]
          have : x = eZ (eZ.symm x) := (eZ.apply_symm_apply x).symm
          rw [this]
          exact Ideal.mem_map_of_mem eZ.toRingHom hy
      rw [← hmap_I, hI_p, Ideal.map_span, Set.image_singleton]
      have : eZ.toRingHom (p : ℤ) = (p : 𝓞 ℚ) := by simp [eZ, ringOfIntegersRatEquivInt]
      rw [this]
    have habs : Ideal.absNorm v.asIdeal = p := by
      rw [hv_span, Ideal.absNorm_span_natCast, hfinrankZ, pow_one]
    have hp_dvd_i1 : p ∣ (w i₁).natAbs := by
      have hmemI : w i₁ ∈ I := by
        change eZ (w i₁) ∈ v.asIdeal
        simpa [eZ, ringOfIntegersRatEquivInt] using hi₁
      rw [hI_p, Ideal.mem_span_singleton] at hmemI
      exact Int.natCast_dvd.mp hmemI
    have hp_dvd_N : p ∣ N := dvd_trans hp_dvd_i1 (hdvd i₁)
    rw [habs]
    exact ⟨hv_span, hp_prime, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, hN0⟩⟩
  let f : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => Ideal.absNorm v.asIdeal
  have hinj : Set.InjOn f ↑T := by
    intro v₁ hv₁ v₂ hv₂ heq
    apply HeightOneSpectrum.ext
    rw [(hv_prop v₁ hv₁).1, (hv_prop v₂ hv₂).1]
    change Ideal.span {((f v₁ : ℕ) : 𝓞 ℚ)} = Ideal.span {((f v₂ : ℕ) : 𝓞 ℚ)}
    rw [heq]
  have hsub : T.image f ⊆ N.primeFactors := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    exact (hv_prop v hv).2.2
  rw [hrad_sum]
  calc
    ∑ v ∈ T, Real.log (f v : ℝ)
        = ∑ p ∈ T.image f, Real.log (p : ℝ) :=
          (Finset.sum_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) :=
      (Real.log_prod fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero).symm
    _ = Real.log (perfectNumberRadical N : ℝ) := by
      unfold perfectNumberRadical
      rw [Nat.cast_prod]

/-- **Pont complet vers `Assumptions.JointRadicalBoundStmt`** :
`OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound` spécialisé à `ι = Fin k`,
`K = ℚ`, `u = 1` implique exactement `PerfectNumber_JointRadicalBoundStmt`. -/
theorem bridge_jointRadicalBound : PerfectNumber_JointRadicalBoundStmt := by
  intro k η hη
  by_cases hη1 : η < 1
  · obtain ⟨P, hP_ne, hbound⟩ := jointRadicalBound (Fin k) η hη
    obtain ⟨C, hC⟩ := hbound 1 one_pos
    refine ⟨P, Real.exp (C * cost 1 ℚ), hP_ne, Real.exp_pos _, ?_⟩
    intro a b c ha hb hadd hcop hP
    have hc : ∀ i, 0 < c i := fun i => by have := ha i; have := hb i; have := hadd i; omega
    have hcop_ac : ∀ i, Nat.Coprime (a i) (c i) := fun i => by
      rw [← hadd i]
      exact Nat.coprime_self_add_right.mpr (hcop i)
    let z : Fin k → ℚ := fun i => (a i : ℚ) / (c i : ℚ)
    have hz0 : ∀ i, z i ≠ 0 := fun i =>
      div_ne_zero (Nat.cast_ne_zero.mpr (ha i).ne') (Nat.cast_ne_zero.mpr (hc i).ne')
    have h1sub : ∀ i, 1 - z i = (b i : ℚ) / (c i : ℚ) := fun i => by
      dsimp only [z]
      have hcQ : (c i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hc i).ne'
      have haddQ : (a i : ℚ) + (b i : ℚ) = (c i : ℚ) := by exact_mod_cast hadd i
      field_simp [hcQ]
      linarith
    have hz1 : ∀ i, z i ≠ 1 := fun i h1 => by
      have h0 : 1 - z i = 0 := by rw [h1, sub_self]
      rw [h1sub i] at h0
      exact div_ne_zero (Nat.cast_ne_zero.mpr (hb i).ne') (Nat.cast_ne_zero.mpr (hc i).ne') h0
    have hmain := hC ℚ z hP hz0 hz1
    -- Étape 1 : minoration de `∑ height (z i)` par `Real.log (∏ (c i : ℝ))`.
    have hsum_h : Real.log (∏ i : Fin k, (c i : ℝ)) ≤ ∑ i : Fin k, height (z i) := by
      rw [Real.log_prod fun i _ => Nat.cast_ne_zero.mpr (hc i).ne']
      exact Finset.sum_le_sum fun i _ => log_le_height_rat_coprime (hc i) (hcop_ac i)
    -- Étape 2 : majoration de `Gauge.mean (jointRad z)` par `Real.log (rad (∏ a i * b i * c i))`.
    let vec : Option (Fin k × Bool) → ℚ
      | none => 1
      | some (i, false) => z i
      | some (i, true) => 1 - z i
    have hrad_eq_mean : radical vec = Gauge.mean (jointRad z) := by
      classical
      rw [radical_eq_mean]
      congr 1
      funext v
      unfold localRad jointRad
      have hiff : (∀ x y, v.abv (vec x) = v.abv (vec y)) ↔
          (∀ i, v.abv (z i) = 1 ∧ v.abv (1 - z i) = 1) := by
        constructor
        · intro h i
          have ht := h (some (i, true)) none
          have hf := h (some (i, false)) none
          simp only [vec, map_one] at ht hf
          exact ⟨hf, ht⟩
        · intro h
          have hall : ∀ x, v.abv (vec x) = 1 := by
            rintro (_ | ⟨i, _ | _⟩)
            · exact map_one _
            · exact (h i).1
            · exact (h i).2
          exact fun x y => (hall x).trans (hall y).symm
      by_cases h : ∀ i, v.abv (z i) = 1 ∧ v.abv (1 - z i) = 1
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    let D : ℚ := ∏ j : Fin k, (c j : ℚ)
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (hc j).ne'
    let w : Option (Fin k × Bool) → ℤ
      | none => ∏ j : Fin k, (c j : ℤ)
      | some (i, false) => (a i : ℤ) * ∏ j ∈ Finset.univ.erase i, (c j : ℤ)
      | some (i, true) => (b i : ℤ) * ∏ j ∈ Finset.univ.erase i, (c j : ℤ)
    have hsmul : D • vec = fun x => (w x : ℚ) := by
      funext x
      rcases x with _ | ⟨i, _ | _⟩
      · change D * 1 = ((∏ j : Fin k, (c j : ℤ) : ℤ) : ℚ)
        simp [D]
      · change D * ((a i : ℚ) / (c i : ℚ)) =
            (((a i : ℤ) * ∏ j ∈ Finset.univ.erase i, (c j : ℤ) : ℤ) : ℚ)
        have hD_split : D = (c i : ℚ) * ∏ j ∈ Finset.univ.erase i, (c j : ℚ) :=
          (Finset.mul_prod_erase Finset.univ (fun j => (c j : ℚ)) (Finset.mem_univ i)).symm
        rw [hD_split, mul_comm (c i : ℚ), mul_assoc,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hc i).ne')]
        push_cast
        ring
      · change D * (1 - z i) =
            (((b i : ℤ) * ∏ j ∈ Finset.univ.erase i, (c j : ℤ) : ℤ) : ℚ)
        rw [h1sub i]
        have hD_split : D = (c i : ℚ) * ∏ j ∈ Finset.univ.erase i, (c j : ℚ) :=
          (Finset.mul_prod_erase Finset.univ (fun j => (c j : ℚ)) (Finset.mem_univ i)).symm
        rw [hD_split, mul_comm (c i : ℚ), mul_assoc,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hc i).ne')]
        push_cast
        ring
    have hw_ne : ∀ x, w x ≠ 0 := by
      rintro (_ | ⟨i, _ | _⟩)
      · exact Finset.prod_ne_zero_iff.mpr fun j _ => Int.ofNat_ne_zero.mpr (hc j).ne'
      · exact mul_ne_zero (Int.ofNat_ne_zero.mpr (ha i).ne')
          (Finset.prod_ne_zero_iff.mpr fun j _ => Int.ofNat_ne_zero.mpr (hc j).ne')
      · exact mul_ne_zero (Int.ofNat_ne_zero.mpr (hb i).ne')
          (Finset.prod_ne_zero_iff.mpr fun j _ => Int.ofNat_ne_zero.mpr (hc j).ne')
    set N : ℕ := ∏ j : Fin k, a j * b j * c j
    have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
      mul_ne_zero (mul_ne_zero (ha j).ne' (hb j).ne') (hc j).ne'
    have hw_dvd : ∀ x, (w x).natAbs ∣ N := by
      rintro (_ | ⟨i, _ | _⟩)
      · have hnat : (w none).natAbs = ∏ j : Fin k, c j := by
          change (∏ j : Fin k, (c j : ℤ)).natAbs = ∏ j : Fin k, c j
          rw [← Nat.cast_prod, Int.natAbs_natCast]
        rw [hnat]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => dvd_mul_left (c j) (a j * b j)
      · have hnat : (w (some (i, false))).natAbs = a i * ∏ j ∈ Finset.univ.erase i, c j := by
          change ((a i : ℤ) * ∏ j ∈ Finset.univ.erase i, (c j : ℤ)).natAbs = _
          rw [← Nat.cast_prod, ← Nat.cast_mul, Int.natAbs_natCast]
        rw [hnat]
        have hN_split : N = (a i * b i * c i) * ∏ j ∈ Finset.univ.erase i, a j * b j * c j :=
          (Finset.mul_prod_erase Finset.univ (fun j => a j * b j * c j) (Finset.mem_univ i)).symm
        rw [hN_split]
        exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_right (a i) (b i)) (c i))
          (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => dvd_mul_left (c j) (a j * b j))
      · have hnat : (w (some (i, true))).natAbs = b i * ∏ j ∈ Finset.univ.erase i, c j := by
          change ((b i : ℤ) * ∏ j ∈ Finset.univ.erase i, (c j : ℤ)).natAbs = _
          rw [← Nat.cast_prod, ← Nat.cast_mul, Int.natAbs_natCast]
        rw [hnat]
        have hN_split : N = (a i * b i * c i) * ∏ j ∈ Finset.univ.erase i, a j * b j * c j :=
          (Finset.mul_prod_erase Finset.univ (fun j => a j * b j * c j) (Finset.mem_univ i)).symm
        rw [hN_split]
        exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_left (b i) (a i)) (c i))
          (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => dvd_mul_left (c j) (a j * b j))
    have hmean_le : Gauge.mean (jointRad z) ≤ Real.log (perfectNumberRadical N : ℝ) := by
      rw [← hrad_eq_mean, ← radical_smul vec hD_ne, hsmul]
      exact radical_rat_int_le w hw_ne hN0 hw_dvd
    -- Étape 3 : exponentiation.
    have hlog_ineq :
        (1 - η) * Real.log (∏ i : Fin k, (c i : ℝ)) ≤
          Real.log (perfectNumberRadical N : ℝ) + C * cost 1 ℚ := by
      calc
        (1 - η) * Real.log (∏ i : Fin k, (c i : ℝ))
            ≤ (1 - η) * ∑ i : Fin k, height (z i) :=
              mul_le_mul_of_nonneg_left hsum_h (by linarith)
        _ ≤ Gauge.mean (jointRad z) + C * cost 1 ℚ := hmain
        _ ≤ Real.log (perfectNumberRadical N : ℝ) + C * cost 1 ℚ := by linarith
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    have hprod_pos : (0 : ℝ) < ∏ i : Fin k, (c i : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hc i)
    have hR_pos : (0 : ℝ) < (perfectNumberRadical N : ℝ) := by
      unfold perfectNumberRadical
      exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    rw [Real.exp_add, Real.exp_log hR_pos, mul_comm (1 - η), ← Real.rpow_def_of_pos hprod_pos,
      mul_comm (perfectNumberRadical N : ℝ)] at hexp
    exact hexp
  · -- Cas trivial `1 ≤ η` (`1 - η ≤ 0`) : `(∏ c_i)^(1 - η) ≤ 1 ≤ rad(...)`.
    refine ⟨1, 1, one_ne_zero, one_pos, fun a b c ha hb hadd _ _ => ?_⟩
    have hc : ∀ i, 1 ≤ c i := fun i => by have := ha i; have := hb i; have := hadd i; omega
    have hprod_ge1 : (1 : ℝ) ≤ ∏ i : Fin k, (c i : ℝ) := by
      have hpos : 0 < ∏ i : Fin k, c i :=
        Finset.prod_pos (f := c) fun i _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hc i)
      have hcast : ((1 : ℕ) : ℝ) ≤ ((∏ i : Fin k, c i : ℕ) : ℝ) := Nat.cast_le.mpr hpos
      simpa only [Nat.cast_one, Nat.cast_prod] using hcast
    have hR_ge1 : (1 : ℝ) ≤ (perfectNumberRadical (∏ i : Fin k, a i * b i * c i) : ℝ) := by
      unfold perfectNumberRadical
      exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hpow_le1 : (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤ 1 := by
      calc
        (∏ i : Fin k, (c i : ℝ)) ^ (1 - η)
            ≤ (∏ i : Fin k, (c i : ℝ)) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hprod_ge1 (by linarith)
        _ = 1 := Real.rpow_zero _
    linarith

end JointRadicalBridge

end

-- Vérification de pureté axiomatique dans le noyau Lean `v4.34.1`.
#print axioms OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc
#print axioms OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception
#print axioms OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound
#print axioms bridge_fourTermABC
#print axioms bridge_jointRadicalBound

end ExternalBridge.HigherABC

