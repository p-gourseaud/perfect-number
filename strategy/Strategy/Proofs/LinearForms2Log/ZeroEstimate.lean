module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Zero Estimate for `𝔾_a × 𝔾_m` (Laurent 1994 / Bugeaud–Laurent 1996)

Self-contained, purely algebraic proof of Laurent's zero estimate on the grid
`{(r + s * β, α₁ ^ r * α₂ ^ s) : 0 ≤ r < R, 0 ≤ s < S}` in `ℚ × ℚˣ` using
bivariate polynomials `Polynomial (Polynomial ℚ)` (inner variable `Y`, outer variable `X`),
unique factorization, the translation-dilation automorphism `(X, Y) ↦ (X + t, μ Y)`,
and a Sylvester–Cramer resultant elimination.

## Main Results
- `laurent_zero_estimate`: if `α₁, α₂ ∈ ℚ_{>0}` are multiplicatively independent, `β = b₁ / b₂`
  with `b₁, b₂ > 0` coprime, `R = 2 * R₀`, `S = 2 * S₀`, `R₀ * S₀ ≥ 2 * K * L`,
  `R₀ * S₀ > (L - 1) ^ 2`, and `R₀ ≤ b₁ ∨ S₀ ≤ b₂`, then no nonzero polynomial
  `P(X, Y)` with `deg_X P < K` and `deg_Y P < L` vanishes on `[0, R) × [0, S)`.
- `exists_submatrix_det_ne_zero_of_full_row_rank`: extraction of an `N × N` nonsingular
  submatrix from an `N × M` matrix over a field whose left kernel is `{0}`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance` (`IMP-06`).
-/

public section

namespace Strategy.Proofs.LinearForms2Log

open Finset BigOperators Polynomial
open scoped nonZeroDivisors

/-! ### Part 0 — Small Polynomial Helpers -/

private theorem natDegree_sum_le_of_forall {R ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) {d : ℕ} (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private theorem coeff_finset_sum_poly {R ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

/-! ### Part 1 — Bivariate Polynomials `Polynomial (Polynomial ℚ)` -/

/-- Evaluation of `P(X, Y) ∈ (ℚ[Y])[X]` at `(x, y) ∈ ℚ × ℚ` as a ring homomorphism. -/
@[expose] noncomputable def evalXYHom (x y : ℚ) : Polynomial (Polynomial ℚ) →+* ℚ :=
  (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (Polynomial.evalRingHom y))

theorem evalXYHom_C (x y : ℚ) (g : Polynomial ℚ) :
    evalXYHom x y (Polynomial.C g) = g.eval y := by
  simp [evalXYHom]

theorem evalXYHom_X (x y : ℚ) :
    evalXYHom x y Polynomial.X = x := by
  simp [evalXYHom]

theorem evalXYHom_map_C (x y : ℚ) (f : Polynomial ℚ) :
    evalXYHom x y (f.map Polynomial.C) = f.eval x := by
  change (Polynomial.evalRingHom x) ((f.map Polynomial.C).map (Polynomial.evalRingHom y)) = f.eval x
  rw [Polynomial.map_map]
  have hcomp : (Polynomial.evalRingHom y).comp Polynomial.C = RingHom.id ℚ := by
    ext; simp
  rw [hcomp, Polynomial.map_id]
  rfl

/-- Degree in `Y` of `P(X, Y) ∈ (ℚ[Y])[X]`: supremum of `natDegree` of coefficients. -/
@[expose] noncomputable def degY (P : Polynomial (Polynomial ℚ)) : ℕ :=
  P.support.sup fun i ↦ (P.coeff i).natDegree

theorem coeff_natDegree_le_degY (P : Polynomial (Polynomial ℚ)) (i : ℕ) :
    (P.coeff i).natDegree ≤ degY P := by
  by_cases hi : i ∈ P.support
  · exact Finset.le_sup (f := fun j ↦ (P.coeff j).natDegree) hi
  · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem degY_le_iff (P : Polynomial (Polynomial ℚ)) (d : ℕ) :
    degY P ≤ d ↔ ∀ i, (P.coeff i).natDegree ≤ d := by
  constructor
  · intro h i
    exact (coeff_natDegree_le_degY P i).trans h
  · intro h
    exact Finset.sup_le fun i _ ↦ h i

@[simp]
theorem degY_zero : degY 0 = 0 := by
  simp [degY]

@[simp]
theorem degY_C (g : Polynomial ℚ) : degY (Polynomial.C g) = g.natDegree := by
  apply le_antisymm
  · rw [degY_le_iff]
    intro i
    by_cases hi : i = 0
    · subst hi; simp
    · rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · simpa using coeff_natDegree_le_degY (Polynomial.C g) 0

@[simp]
theorem degY_one : degY 1 = 0 := by
  rw [← Polynomial.C_1, degY_C, Polynomial.natDegree_one]

theorem degY_add_le (P Q : Polynomial (Polynomial ℚ)) :
    degY (P + Q) ≤ max (degY P) (degY Q) := by
  rw [degY_le_iff]
  intro i
  rw [Polynomial.coeff_add]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le_max (coeff_natDegree_le_degY P i) (coeff_natDegree_le_degY Q i))

theorem degY_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℚ))
    {d : ℕ} (h : ∀ i ∈ s, degY (f i) ≤ d) :
    degY (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degY_add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

theorem degY_mul_le (P Q : Polynomial (Polynomial ℚ)) :
    degY (P * Q) ≤ degY P + degY Q := by
  rw [degY_le_iff]
  intro n
  rw [Polynomial.coeff_mul]
  refine natDegree_sum_le_of_forall _ _ fun x _ ↦ ?_
  exact (Polynomial.natDegree_mul_le).trans
    (add_le_add (coeff_natDegree_le_degY P x.1) (coeff_natDegree_le_degY Q x.2))

theorem degY_pow_le (P : Polynomial (Polynomial ℚ)) (n : ℕ) :
    degY (P ^ n) ≤ n * degY P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (degY_mul_le _ _).trans (Nat.add_le_add_right ih _)

private theorem exists_min_index_attaining_degY {P : Polynomial (Polynomial ℚ)} (hP : P ≠ 0) :
    ∃ i₀ : ℕ, P.coeff i₀ ≠ 0 ∧ (P.coeff i₀).natDegree = degY P ∧
      ∀ i < i₀, P.coeff i = 0 ∨ (P.coeff i).natDegree < degY P := by
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup P.support hne fun i ↦ (P.coeff i).natDegree
  have hex : ∃ i : ℕ, P.coeff i ≠ 0 ∧ (P.coeff i).natDegree = degY P :=
    ⟨j, Polynomial.mem_support_iff.mp hj_mem, hj_eq.symm⟩
  classical
  let i₀ := Nat.find hex
  obtain ⟨hi₀_ne, hi₀_deg⟩ := Nat.find_spec hex
  refine ⟨i₀, hi₀_ne, hi₀_deg, fun i hi ↦ ?_⟩
  have hnot := Nat.find_min hex hi
  by_cases hc : P.coeff i = 0
  · exact Or.inl hc
  · right
    have hneq : (P.coeff i).natDegree ≠ degY P := fun h ↦ hnot ⟨hc, h⟩
    exact lt_of_le_of_ne (coeff_natDegree_le_degY P i) hneq

/-- Exact additivity of `degY` on nonzero bivariate polynomials over `ℚ`. -/
theorem degY_mul {P Q : Polynomial (Polynomial ℚ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degY (P * Q) = degY P + degY Q := by
  apply le_antisymm (degY_mul_le P Q)
  obtain ⟨i₀, hi₀_ne, hi₀_deg, hi₀_min⟩ := exists_min_index_attaining_degY hP
  obtain ⟨j₀, hj₀_ne, hj₀_deg, hj₀_min⟩ := exists_min_index_attaining_degY hQ
  have hmain_deg : (P.coeff i₀ * Q.coeff j₀).natDegree = degY P + degY Q := by
    rw [Polynomial.natDegree_mul hi₀_ne hj₀_ne, hi₀_deg, hj₀_deg]
  have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
  have hsplit : (P * Q).coeff (i₀ + j₀) =
      P.coeff i₀ * Q.coeff j₀ +
        ∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), P.coeff x.1 * Q.coeff x.2 := by
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  set rest := ∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), P.coeff x.1 * Q.coeff x.2
  have hrest_lt : rest = 0 ∨ rest.natDegree < degY P + degY Q := by
    by_cases h0 : rest = 0
    · exact Or.inl h0
    · right
      have hterm : ∀ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
          P.coeff x.1 * Q.coeff x.2 = 0 ∨
            (P.coeff x.1 * Q.coeff x.2).natDegree < degY P + degY Q := by
        intro x hx
        obtain ⟨hne_pair, hsum⟩ := Finset.mem_erase.mp hx
        have hadd : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hsum
        by_cases hlt1 : x.1 < i₀
        · rcases hi₀_min x.1 hlt1 with hc1 | hd1
          · exact Or.inl (by simp [hc1])
          · right
            exact (Polynomial.natDegree_mul_le).trans_lt
              (add_lt_add_of_lt_of_le hd1 (coeff_natDegree_le_degY Q x.2))
        · have hlt2 : x.2 < j₀ := by
            rcases x with ⟨a, b⟩
            have hab : ¬ (a = i₀ ∧ b = j₀) := by simpa using hne_pair
            omega
          rcases hj₀_min x.2 hlt2 with hc2 | hd2
          · exact Or.inl (by simp [hc2])
          · right
            exact (Polynomial.natDegree_mul_le).trans_lt
              (add_lt_add_of_le_of_lt (coeff_natDegree_le_degY P x.1) hd2)
      have hle_lt : ∀ s : Finset (ℕ × ℕ),
          (∀ x ∈ s, P.coeff x.1 * Q.coeff x.2 = 0 ∨
            (P.coeff x.1 * Q.coeff x.2).natDegree < degY P + degY Q) →
          (∑ x ∈ s, P.coeff x.1 * Q.coeff x.2) = 0 ∨
            (∑ x ∈ s, P.coeff x.1 * Q.coeff x.2).natDegree < degY P + degY Q := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => exact Or.inl (by simp)
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have ha' := hs a (Finset.mem_insert_self a s)
          have ih' := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
          rcases ha' with ha0 | had
          · rw [ha0, zero_add]; exact ih'
          · rcases ih' with hs0 | hsd
            · rw [hs0, add_zero]; exact Or.inr had
            · right
              exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt had hsd)
      rcases hle_lt _ hterm with hzero | hlt
      · exact absurd hzero h0
      · exact hlt
  have hdeg_eq : ((P * Q).coeff (i₀ + j₀)).natDegree = degY P + degY Q := by
    rw [hsplit]
    rcases hrest_lt with h0 | hlt
    · rw [h0, add_zero, hmain_deg]
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [hmain_deg]), hmain_deg]
  rw [← hdeg_eq]
  exact coeff_natDegree_le_degY (P * Q) (i₀ + j₀)

theorem degY_multiset_prod (s : Multiset (Polynomial (Polynomial ℚ)))
    (hs : ∀ q ∈ s, q ≠ 0) :
    degY s.prod = (s.map degY).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ q ∈ s, q ≠ 0 := fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    have hprod_ne : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ hs' 0 h0 rfl
    rw [Multiset.prod_cons, degY_mul ha hprod_ne, Multiset.map_cons, Multiset.sum_cons, ih hs']

theorem natDegree_multiset_prod (s : Multiset (Polynomial (Polynomial ℚ)))
    (hs : ∀ q ∈ s, q ≠ 0) :
    s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ q ∈ s, q ≠ 0 := fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    have hprod_ne : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ hs' 0 h0 rfl
    rw [Multiset.prod_cons, Polynomial.natDegree_mul ha hprod_ne, Multiset.map_cons,
      Multiset.sum_cons, ih hs']

theorem degY_eq_zero_iff_exists_map_C (P : Polynomial (Polynomial ℚ)) :
    degY P = 0 ↔ ∃ f : Polynomial ℚ, P = f.map Polynomial.C := by
  constructor
  · intro h
    refine ⟨P.map (Polynomial.evalRingHom 0), ?_⟩
    ext i j
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have hd : (P.coeff i).natDegree = 0 := Nat.le_zero.mp (h ▸ coeff_natDegree_le_degY P i)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp
  · rintro ⟨f, rfl⟩
    apply Nat.le_zero.mp
    rw [degY_le_iff]
    intro i
    rw [Polynomial.coeff_map, Polynomial.natDegree_C]

theorem degX_eq_zero_iff_exists_C (P : Polynomial (Polynomial ℚ)) :
    P.natDegree = 0 ↔ ∃ g : Polynomial ℚ, P = Polynomial.C g := by
  constructor
  · intro h
    exact ⟨P.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero h⟩
  · rintro ⟨g, rfl⟩
    exact Polynomial.natDegree_C g

theorem isUnit_bivariate_iff (P : Polynomial (Polynomial ℚ)) :
    IsUnit P ↔ ∃ c : ℚ, c ≠ 0 ∧ P = Polynomial.C (Polynomial.C c) := by
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hg
    exact ⟨c, isUnit_iff_ne_zero.mp hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨Polynomial.C c, Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc), rfl⟩

/-! ### Part 2 — Translation-Dilation Automorphism `(X, Y) ↦ (X + t, μ Y)` -/

/-- Inner scaling ring homomorphism `g(Y) ↦ g(μ Y)` on `Polynomial ℚ`. -/
@[expose] noncomputable def scaleYHom (μ : ℚ) : Polynomial ℚ →+* Polynomial ℚ :=
  (Polynomial.aeval (Polynomial.C μ * Polynomial.X)).toRingHom

theorem scaleYHom_eval (μ y : ℚ) (g : Polynomial ℚ) :
    (scaleYHom μ g).eval y = g.eval (μ * y) := by
  change (Polynomial.aeval (Polynomial.C μ * Polynomial.X) g).eval y = g.eval (μ * y)
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [mul_pow]

theorem scaleYHom_coeff (μ : ℚ) (g : Polynomial ℚ) (j : ℕ) :
    (scaleYHom μ g).coeff j = g.coeff j * μ ^ j := by
  change (Polynomial.aeval (Polynomial.C μ * Polynomial.X) g).coeff j = g.coeff j * μ ^ j
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_pow, ← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.smul_monomial, smul_eq_mul, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n = j
    · subst h; simp
    · simp [h]

theorem scaleYHom_comp (μ₁ μ₂ : ℚ) (g : Polynomial ℚ) :
    scaleYHom μ₁ (scaleYHom μ₂ g) = scaleYHom (μ₁ * μ₂) g := by
  ext j
  rw [scaleYHom_coeff, scaleYHom_coeff, scaleYHom_coeff, mul_pow]
  ring

theorem scaleYHom_one (g : Polynomial ℚ) : scaleYHom 1 g = g := by
  ext j
  simp [scaleYHom_coeff]

theorem scaleYHom_natDegree_le (μ : ℚ) (g : Polynomial ℚ) :
    (scaleYHom μ g).natDegree ≤ g.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [scaleYHom_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- Translation-dilation ring homomorphism `P(X, Y) ↦ P(X + t, μ Y)` on `(ℚ[Y])[X]`. -/
@[expose] noncomputable def shiftScaleHom (t μ : ℚ) :
    Polynomial (Polynomial ℚ) →+* Polynomial (Polynomial ℚ) :=
  (Polynomial.aeval (Polynomial.X + Polynomial.C (Polynomial.C t))).toRingHom.comp
    (Polynomial.mapRingHom (scaleYHom μ))

private theorem shiftScaleHom_C (t μ : ℚ) (g : Polynomial ℚ) :
    shiftScaleHom t μ (Polynomial.C g) = Polynomial.C (scaleYHom μ g) := by
  change Polynomial.aeval (Polynomial.X + Polynomial.C (Polynomial.C t))
    ((Polynomial.C g).map (scaleYHom μ)) = _
  rw [Polynomial.map_C, Polynomial.aeval_C, Polynomial.algebraMap_eq]

private theorem shiftScaleHom_X (t μ : ℚ) :
    shiftScaleHom t μ Polynomial.X = Polynomial.X + Polynomial.C (Polynomial.C t) := by
  change Polynomial.aeval (Polynomial.X + Polynomial.C (Polynomial.C t))
    (Polynomial.X.map (scaleYHom μ)) = _
  rw [Polynomial.map_X, Polynomial.aeval_X]

theorem evalXYHom_shiftScaleHom (t μ x y : ℚ) (P : Polynomial (Polynomial ℚ)) :
    evalXYHom x y (shiftScaleHom t μ P) = evalXYHom (x + t) (μ * y) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n g =>
    have hmon : Polynomial.monomial n g = Polynomial.C g * Polynomial.X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [hmon, map_mul, map_pow, shiftScaleHom_C, shiftScaleHom_X, map_mul, map_pow,
      map_add, evalXYHom_C, evalXYHom_X, evalXYHom_C, Polynomial.eval_C, scaleYHom_eval,
      map_mul, map_pow, evalXYHom_C, evalXYHom_X]

theorem shiftScaleHom_comp (t₁ μ₁ t₂ μ₂ : ℚ) (P : Polynomial (Polynomial ℚ)) :
    shiftScaleHom t₁ μ₁ (shiftScaleHom t₂ μ₂ P) = shiftScaleHom (t₁ + t₂) (μ₁ * μ₂) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n g =>
    have hmon : Polynomial.monomial n g = Polynomial.C g * Polynomial.X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      shiftScaleHom_C, shiftScaleHom_C, shiftScaleHom_C, scaleYHom_comp,
      shiftScaleHom_X, map_add, shiftScaleHom_X, shiftScaleHom_C, shiftScaleHom_X]
    have hCconst : scaleYHom μ₁ (Polynomial.C t₂) = Polynomial.C t₂ := by
      ext j
      rw [scaleYHom_coeff]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [Polynomial.coeff_C, hj]
    rw [hCconst, map_add, map_add]
    ring

theorem shiftScaleHom_zero_one (P : Polynomial (Polynomial ℚ)) :
    shiftScaleHom 0 1 P = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n g =>
    have hmon : Polynomial.monomial n g = Polynomial.C g * Polynomial.X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [hmon, map_mul, map_pow, shiftScaleHom_C, scaleYHom_one, shiftScaleHom_X,
      map_zero, map_zero, add_zero]

/-- `shiftScaleHom t μ` as a ring equivalence when `μ ≠ 0`. -/
@[expose] noncomputable def shiftScaleEquiv (t : ℚ) {μ : ℚ} (hμ : μ ≠ 0) :
    Polynomial (Polynomial ℚ) ≃+* Polynomial (Polynomial ℚ) where
  toFun := shiftScaleHom t μ
  invFun := shiftScaleHom (-t) μ⁻¹
  left_inv P := by
    rw [shiftScaleHom_comp, neg_add_cancel, inv_mul_cancel₀ hμ, shiftScaleHom_zero_one]
  right_inv P := by
    rw [shiftScaleHom_comp, add_neg_cancel, mul_inv_cancel₀ hμ, shiftScaleHom_zero_one]
  map_mul' := (shiftScaleHom t μ).map_mul
  map_add' := (shiftScaleHom t μ).map_add

theorem shiftScaleHom_natDegree (t : ℚ) {μ : ℚ} (hμ : μ ≠ 0) (P : Polynomial (Polynomial ℚ)) :
    (shiftScaleHom t μ P).natDegree = P.natDegree := by
  have hle : ∀ (a b : ℚ) (Q : Polynomial (Polynomial ℚ)),
      (shiftScaleHom a b Q).natDegree ≤ Q.natDegree := by
    intro a b Q
    change (Polynomial.aeval (Polynomial.X + Polynomial.C (Polynomial.C a))
      (Q.map (scaleYHom b))).natDegree ≤ Q.natDegree
    rw [Polynomial.aeval_eq_sum_range]
    have hdeg_map : (Q.map (scaleYHom b)).natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    refine natDegree_sum_le_of_forall _ _ fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    have h1 : (Polynomial.X + Polynomial.C (Polynomial.C a) :
        Polynomial (Polynomial ℚ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    calc
      (Polynomial.C ((Q.map (scaleYHom b)).coeff i) *
          (Polynomial.X + Polynomial.C (Polynomial.C a)) ^ i).natDegree
        ≤ (Polynomial.C ((Q.map (scaleYHom b)).coeff i)).natDegree +
            ((Polynomial.X + Polynomial.C (Polynomial.C a)) ^ i).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + i * 1 := by
          rw [Polynomial.natDegree_C, zero_add, zero_add]
          exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left i h1)
      _ = i := by ring
      _ ≤ (Q.map (scaleYHom b)).natDegree := Nat.lt_succ_iff.mp hi
      _ ≤ Q.natDegree := hdeg_map
  apply le_antisymm (hle t μ P)
  have hinv : shiftScaleHom (-t) μ⁻¹ (shiftScaleHom t μ P) = P := by
    rw [shiftScaleHom_comp, neg_add_cancel, inv_mul_cancel₀ hμ, shiftScaleHom_zero_one]
  calc
    P.natDegree = (shiftScaleHom (-t) μ⁻¹ (shiftScaleHom t μ P)).natDegree := by rw [hinv]
    _ ≤ (shiftScaleHom t μ P).natDegree := hle (-t) μ⁻¹ (shiftScaleHom t μ P)

theorem shiftScaleHom_degY (t : ℚ) {μ : ℚ} (hμ : μ ≠ 0) (P : Polynomial (Polynomial ℚ)) :
    degY (shiftScaleHom t μ P) = degY P := by
  have hle : ∀ (a b : ℚ) (Q : Polynomial (Polynomial ℚ)),
      degY (shiftScaleHom a b Q) ≤ degY Q := by
    intro a b Q
    change degY (Polynomial.aeval (Polynomial.X + Polynomial.C (Polynomial.C a))
      (Q.map (scaleYHom b))) ≤ degY Q
    rw [Polynomial.aeval_eq_sum_range]
    refine degY_sum_le _ _ fun i _ ↦ ?_
    rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    have hdegX : degY (Polynomial.X + Polynomial.C (Polynomial.C a)) = 0 := by
      apply Nat.le_zero.mp
      refine (degY_add_le _ _).trans (max_le ?_ (by simp))
      rw [degY_le_iff]
      intro k
      by_cases hk : k = 1 <;> simp [Polynomial.coeff_X, hk]
    have hpow0 : degY ((Polynomial.X + Polynomial.C (Polynomial.C a)) ^ i) ≤ 0 :=
      (degY_pow_le _ i).trans (by rw [hdegX, mul_zero])
    calc
      degY (Polynomial.C ((Q.map (scaleYHom b)).coeff i) *
          (Polynomial.X + Polynomial.C (Polynomial.C a)) ^ i)
        ≤ degY (Polynomial.C ((Q.map (scaleYHom b)).coeff i)) +
            degY ((Polynomial.X + Polynomial.C (Polynomial.C a)) ^ i) := degY_mul_le _ _
      _ ≤ ((Q.map (scaleYHom b)).coeff i).natDegree + 0 := by
          rw [degY_C]
          exact Nat.add_le_add_left hpow0 _
      _ = (scaleYHom b (Q.coeff i)).natDegree := by rw [add_zero, Polynomial.coeff_map]
      _ ≤ (Q.coeff i).natDegree := scaleYHom_natDegree_le b (Q.coeff i)
      _ ≤ degY Q := coeff_natDegree_le_degY Q i
  apply le_antisymm (hle t μ P)
  have hinv : shiftScaleHom (-t) μ⁻¹ (shiftScaleHom t μ P) = P := by
    rw [shiftScaleHom_comp, neg_add_cancel, inv_mul_cancel₀ hμ, shiftScaleHom_zero_one]
  calc
    degY P = degY (shiftScaleHom (-t) μ⁻¹ (shiftScaleHom t μ P)) := by rw [hinv]
    _ ≤ degY (shiftScaleHom t μ P) := hle (-t) μ⁻¹ (shiftScaleHom t μ P)

/-! ### Part 3 — Non-Self-Associates of Mixed Irreducibles -/

/-- Extract the coefficient of `Y ^ j` in `P(X, Y)` as a polynomial in `X`. -/
@[expose] noncomputable def coeffY (P : Polynomial (Polynomial ℚ)) (j : ℕ) : Polynomial ℚ :=
  ∑ i ∈ P.support, Polynomial.C ((P.coeff i).coeff j) * Polynomial.X ^ i

theorem coeffY_coeff (P : Polynomial (Polynomial ℚ)) (j i : ℕ) :
    (coeffY P j).coeff i = (P.coeff i).coeff j := by
  unfold coeffY
  rw [coeff_finset_sum_poly]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero]

theorem coeffY_add (P Q : Polynomial (Polynomial ℚ)) (j : ℕ) :
    coeffY (P + Q) j = coeffY P j + coeffY Q j := by
  ext i
  simp [coeffY_coeff]

theorem coeffY_C_C_mul (c : ℚ) (P : Polynomial (Polynomial ℚ)) (j : ℕ) :
    coeffY (Polynomial.C (Polynomial.C c) * P) j = Polynomial.C c * coeffY P j := by
  ext i
  simp [coeffY_coeff, Polynomial.coeff_C_mul]

theorem coeffY_shiftScaleHom (t μ : ℚ) (P : Polynomial (Polynomial ℚ)) (j : ℕ) :
    coeffY (shiftScaleHom t μ P) j =
      Polynomial.C (μ ^ j) * (coeffY P j).comp (Polynomial.X + Polynomial.C t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeffY_add, coeffY_add, Polynomial.add_comp, mul_add, hp, hq]
  | monomial n g =>
    have hmon : Polynomial.monomial n g = Polynomial.C g * Polynomial.X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    have hlhs_eq : shiftScaleHom t μ (Polynomial.monomial n g) =
        Polynomial.C (scaleYHom μ g) * ((Polynomial.X + Polynomial.C t) ^ n).map Polynomial.C := by
      rw [hmon, map_mul, map_pow, shiftScaleHom_C, shiftScaleHom_X,
        Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    have hcoeffY_mon : coeffY (Polynomial.monomial n g) j =
        Polynomial.C (g.coeff j) * Polynomial.X ^ n := by
      ext i
      rw [coeffY_coeff, Polynomial.coeff_monomial, Polynomial.coeff_C_mul_X_pow]
      by_cases h : n = i
      · subst h; simp
      · have h' : ¬ i = n := Ne.symm h
        simp [h']
    rw [hlhs_eq, hcoeffY_mon, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
    ext i
    rw [coeffY_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_mul_C,
      scaleYHom_coeff, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul]
    ring

private theorem leadingCoeff_comp_X_add_C (f : Polynomial ℚ) (t : ℚ) :
    (f.comp (Polynomial.X + Polynomial.C t)).leadingCoeff = f.leadingCoeff := by
  have hmonic : (Polynomial.X + Polynomial.C t : Polynomial ℚ).Monic :=
    Polynomial.monic_X_add_C t
  have hnd : (Polynomial.X + Polynomial.C t : Polynomial ℚ).natDegree = 1 :=
    Polynomial.natDegree_X_add_C t
  rw [Polynomial.leadingCoeff_comp (by rw [hnd]; exact Nat.one_ne_zero),
    hmonic.leadingCoeff, one_pow, mul_one]

private theorem leadingCoeff_C_mul_rat (c : ℚ) (f : Polynomial ℚ) :
    (Polynomial.C c * f).leadingCoeff = c * f.leadingCoeff := by
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]

/-- **Non-Self-Associate Lemma**:
if `Q ∈ (ℚ[Y])[X]` is irreducible with `1 ≤ deg_X Q` and `1 ≤ deg_Y Q`, and `μ > 0, μ ≠ 1`,
then `Q(X + t, μ Y)` is NEVER associated to `Q(X, Y)`. -/
theorem not_associated_shiftScale_of_irreducible {Q : Polynomial (Polynomial ℚ)}
    (hQ : Irreducible Q) (hX : 1 ≤ Q.natDegree) (hY : 1 ≤ degY Q)
    (t : ℚ) {μ : ℚ} (hμ_pos : 0 < μ) (hμ_ne1 : μ ≠ 1) :
    ¬ Associated (shiftScaleHom t μ Q) Q := by
  rintro ⟨u, hu⟩
  obtain ⟨c, hc_ne, huc⟩ := (isUnit_bivariate_iff (u : Polynomial (Polynomial ℚ))).mp u.isUnit
  have heq : shiftScaleHom t μ Q = Polynomial.C (Polynomial.C c⁻¹) * Q := by
    have hmul : shiftScaleHom t μ Q * (u : Polynomial (Polynomial ℚ)) = Q := hu
    rw [huc] at hmul
    have h1 : Polynomial.C (Polynomial.C c⁻¹) *
        (shiftScaleHom t μ Q * Polynomial.C (Polynomial.C c)) =
        Polynomial.C (Polynomial.C c⁻¹) * Q := congrArg (Polynomial.C (Polynomial.C c⁻¹) * ·) hmul
    rw [← mul_assoc, mul_comm (Polynomial.C (Polynomial.C c⁻¹)), mul_assoc,
      ← Polynomial.C_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, map_one, map_one,
      mul_one] at h1
    exact h1
  set lam : ℚ := c⁻¹
  have hpow_eq : ∀ j : ℕ, coeffY Q j ≠ 0 → μ ^ j = lam := by
    intro j hj
    have hcj := congrArg (fun P ↦ coeffY P j) heq
    rw [coeffY_shiftScaleHom, coeffY_C_C_mul] at hcj
    have hlc := congrArg Polynomial.leadingCoeff hcj
    rw [leadingCoeff_C_mul_rat, leadingCoeff_C_mul_rat, leadingCoeff_comp_X_add_C] at hlc
    exact mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hj) hlc
  have hQne : Q ≠ 0 := hQ.ne_zero
  obtain ⟨i₀, hi₀_ne, hi₀_deg, _⟩ := exists_min_index_attaining_degY hQne
  set j₀ : ℕ := degY Q
  have hj₀_ne : coeffY Q j₀ ≠ 0 := by
    intro h0
    have hci : (coeffY Q j₀).coeff i₀ = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [coeffY_coeff, ← hi₀_deg] at hci
    exact Polynomial.leadingCoeff_ne_zero.mpr hi₀_ne hci
  have hlam : μ ^ j₀ = lam := hpow_eq j₀ hj₀_ne
  have hzero_other : ∀ j : ℕ, j ≠ j₀ → coeffY Q j = 0 := by
    intro j hj
    by_contra hne
    have hμeq : μ ^ j = μ ^ j₀ := (hpow_eq j hne).trans hlam.symm
    have hlt_or_gt : j < j₀ ∨ j₀ < j := lt_or_gt_of_ne hj
    rcases lt_or_gt_of_ne hμ_ne1 with hμlt | hμgt
    · rcases hlt_or_gt with h1 | h1
      · exact ne_of_gt (pow_lt_pow_right_of_lt_one₀ hμ_pos hμlt h1) hμeq
      · exact ne_of_lt (pow_lt_pow_right_of_lt_one₀ hμ_pos hμlt h1) hμeq
    · rcases hlt_or_gt with h1 | h1
      · exact ne_of_lt (pow_lt_pow_right₀ hμgt h1) hμeq
      · exact ne_of_gt (pow_lt_pow_right₀ hμgt h1) hμeq
  have hQ_factor : Q = Polynomial.C (Polynomial.X ^ j₀) * (coeffY Q j₀).map Polynomial.C := by
    ext i j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_mul_C]
    by_cases hj : j = j₀
    · subst hj
      rw [Polynomial.coeff_X_pow_self, one_mul, coeffY_coeff]
    · have h0 : (Q.coeff i).coeff j = 0 := by
        rw [← coeffY_coeff, hzero_other j hj, Polynomial.coeff_zero]
      rw [h0, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun heq_j ↦ absurd heq_j hj), zero_mul]
  rcases hQ.isUnit_or_isUnit hQ_factor with hu1 | hu2
  · obtain ⟨a, _, ha⟩ := (isUnit_bivariate_iff _).mp hu1
    have hdeg := congrArg degY ha
    simp only [degY_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hdeg
    omega
  · obtain ⟨a, _, ha⟩ := (isUnit_bivariate_iff _).mp hu2
    have hX1 : Q.natDegree = ((coeffY Q j₀).map Polynomial.C).natDegree := by
      conv_lhs => rw [hQ_factor]
      rw [Polynomial.natDegree_C_mul (pow_ne_zero j₀ Polynomial.X_ne_zero)]
    have hX2 := congrArg Polynomial.natDegree ha
    rw [← hX1, Polynomial.natDegree_C] at hX2
    omega

/-! ### Part 4 — Sylvester–Cramer Resultant Elimination -/

/-- Sylvester matrix of `C, D ∈ (ℚ[Y])[X]` both of `X`-degree `d`. -/
@[expose] noncomputable def sylvesterMatrix (C D : Polynomial (Polynomial ℚ)) (d : ℕ) :
    Matrix (Fin (d + d)) (Fin (d + d)) (Polynomial ℚ) :=
  Matrix.of fun i j ↦
    if j.1 < d then
      (Polynomial.X ^ j.1 * C).coeff i.1
    else
      (Polynomial.X ^ (j.1 - d) * D).coeff i.1

/-- **Sylvester–Cramer Resultant Lemma**:
if `C, D ∈ (ℚ[Y])[X]` satisfy `1 ≤ C.natDegree = D.natDegree`, `degY D = degY C`,
`C.IsPrimitive`, and share NO irreducible factor in `(ℚ[Y])[X]`, then there exists a nonzero
`R ∈ ℚ[Y]` of degree `≤ 2 * C.natDegree * degY C` vanishing at the `y`-coordinate of every
common root `(x, y) ∈ ℚ²` of `C` and `D`. -/
theorem exists_elimY_of_no_common_irred {C D : Polynomial (Polynomial ℚ)}
    (hd : 1 ≤ C.natDegree) (hdegX : D.natDegree = C.natDegree)
    (hdegY : degY D = degY C)
    (hcop : ∀ r : Polynomial (Polynomial ℚ), Irreducible r → r ∣ C → r ∣ D → False) :
    ∃ R : Polynomial ℚ, R ≠ 0 ∧ R.natDegree ≤ 2 * C.natDegree * degY C ∧
      ∀ x y : ℚ, evalXYHom x y C = 0 → evalXYHom x y D = 0 → R.eval y = 0 := by
  set d := C.natDegree with hd_def
  set S := sylvesterMatrix C D d
  have hCne : C ≠ 0 := by
    intro h0
    have : d = 0 := by rw [hd_def, h0, Polynomial.natDegree_zero]
    omega
  have hDne : D ≠ 0 := by
    intro h0
    have : d = 0 := by rw [← hdegX, h0, Polynomial.natDegree_zero]
    omega
  -- Step 1: `C` and `D` are coprime over `K = RatFunc ℚ` (fraction field of `ℚ[Y]`).
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  set CK := C.map ι
  set DK := D.map ι
  have hDK_deg : DK.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective hι_inj D, hdegX]
  have hCK_ne : CK ≠ 0 := (Polynomial.map_ne_zero_iff hι_inj).mpr hCne
  have hDK_ne : DK ≠ 0 := (Polynomial.map_ne_zero_iff hι_inj).mpr hDne
  have hcop_K : IsCoprime CK DK := by
    refine EuclideanDomain.isCoprime_of_dvd (fun h ↦ hCK_ne h.1) fun p hp hp_ne hpC hpD ↦ ?_
    set q₀ := IsLocalization.integerNormalization (Polynomial ℚ)⁰ p
    set p₀ := q₀.primPart
    have hp₀_prim : p₀.IsPrimitive := q₀.isPrimitive_primPart
    obtain ⟨b, hb_mem, hb_eq⟩ := IsLocalization.integerNormalization_spec (Polynomial ℚ)⁰ p
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
    have hb_eq' : q₀.map ι = (ι b) • p := by
      simpa only [ι, ← IsScalarTower.algebraMap_smul (RatFunc ℚ) b p] using hb_eq
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      have hsmul0 : (ι b) • p = 0 := by rw [← hb_eq', h0, Polynomial.map_zero]
      rcases smul_eq_zero.mp hsmul0 with hb0 | hp0
      · exact hb_ne (hι_inj (by simpa [ι] using hb0))
      · exact hp_ne hp0
    have hmap_p₀_dvd_p : p₀.map ι ∣ p := by
      have h1 : Polynomial.C (ι q₀.content) * p₀.map ι = (ι b) • p := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← q₀.eq_C_content_mul_primPart]
        exact hb_eq'
      refine ⟨Polynomial.C (ι q₀.content * (ι b)⁻¹), ?_⟩
      have hib_ne : ι b ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hb_ne
      calc
        p = (ι b)⁻¹ • ((ι b) • p) := by rw [smul_smul, inv_mul_cancel₀ hib_ne, one_smul]
        _ = Polynomial.C (ι b)⁻¹ * (Polynomial.C (ι q₀.content) * p₀.map ι) := by
          rw [← h1, Polynomial.smul_eq_C_mul]
        _ = p₀.map ι * Polynomial.C (ι q₀.content * (ι b)⁻¹) := by
          rw [Polynomial.C_mul]; ring
    have hp₀_dvd_C : p₀ ∣ C :=
      (hp₀_prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℚ)).mpr (dvd_trans hmap_p₀_dvd_p hpC)
    have hp₀_dvd_D : p₀ ∣ D :=
      (hp₀_prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℚ)).mpr (dvd_trans hmap_p₀_dvd_p hpD)
    have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ hCne (zero_dvd_iff.mp (h0 ▸ hp₀_dvd_C))
    have hp₀_not_unit : ¬ IsUnit p₀ := fun hu ↦
      hp (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hp_ne hu)
    obtain ⟨r, hr_irred, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hp₀_not_unit hp₀_ne
    exact hcop r hr_irred (dvd_trans hr_dvd hp₀_dvd_C) (dvd_trans hr_dvd hp₀_dvd_D)
  -- Step 2: `S.det ≠ 0` by checking injectivity of `S.map ι`.
  have hSdet_ne : S.det ≠ 0 := by
    intro hdet0
    have hmap_det0 : (S.map ι).det = 0 := by
      have hmd : ι S.det = (S.map ι).det := by simpa using ι.map_det S
      rw [← hmd, hdet0, map_zero]
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hmap_det0
    let U : Polynomial (RatFunc ℚ) :=
      ∑ j : Fin d, Polynomial.C (v ⟨j.1, by omega⟩) * Polynomial.X ^ j.1
    let V : Polynomial (RatFunc ℚ) :=
      ∑ j : Fin d, Polynomial.C (v ⟨d + j.1, by omega⟩) * Polynomial.X ^ j.1
    have hU_coeff : ∀ k : ℕ, U.coeff k = if hk : k < d then v ⟨k, by omega⟩ else 0 := by
      intro k
      simp only [U, coeff_finset_sum_poly, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < d
      · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro b _ hb
          have hne : k ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [dite_eq_right hk]
        exact Finset.sum_eq_zero fun b _ ↦ by
          have hne : k ≠ b.1 := fun h ↦ hk (h ▸ b.2)
          simp [hne]
    have hV_coeff : ∀ k : ℕ, V.coeff k = if hk : k < d then v ⟨d + k, by omega⟩ else 0 := by
      intro k
      simp only [V, coeff_finset_sum_poly, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < d
      · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro b _ hb
          have hne : k ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [dite_eq_right hk]
        exact Finset.sum_eq_zero fun b _ ↦ by
          have hne : k ≠ b.1 := fun h ↦ hk (h ▸ b.2)
          simp [hne]
    have hU_lt : ∀ k, d ≤ k → U.coeff k = 0 := fun k hk ↦ by
      rw [hU_coeff, dite_eq_right (by omega)]
    have hV_lt : ∀ k, d ≤ k → V.coeff k = 0 := fun k hk ↦ by
      rw [hV_coeff, dite_eq_right (by omega)]
    have hUV_zero : U * CK + V * DK = 0 := by
      ext i
      rw [Polynomial.coeff_zero, Polynomial.coeff_add]
      by_cases hi : i < d + d
      · have hmv := congrFun hv_mul ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply] at hmv
        rw [Fin.sum_univ_add] at hmv
        have hsum1 : ∑ j : Fin d, ι (S ⟨i, hi⟩ (Fin.castAdd d j)) * v (Fin.castAdd d j) =
            (U * CK).coeff i := by
          simp only [U, Finset.sum_mul, coeff_finset_sum_poly]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [S, sylvesterMatrix, Matrix.of_apply, Fin.val_castAdd,
            ite_eq_left_iff.mpr (fun h ↦ absurd j.2 h)]
          rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (v ⟨j.1, _⟩),
            ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
          rfl
        have hsum2 : ∑ j : Fin d, ι (S ⟨i, hi⟩ (Fin.natAdd d j)) * v (Fin.natAdd d j) =
            (V * DK).coeff i := by
          simp only [V, Finset.sum_mul, coeff_finset_sum_poly]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnot : ¬ (d + j.1 < d) := by omega
          simp only [S, sylvesterMatrix, Matrix.of_apply, Fin.val_natAdd,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), Nat.add_sub_cancel_left]
          rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (v ⟨d + j.1, _⟩),
            ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
          rfl
        rw [← hsum1, ← hsum2]
        exact hmv
      · have hUdeg : U.natDegree < d := by
          by_cases hU0 : U = 0
          · rw [hU0, Polynomial.natDegree_zero]; omega
          · exact lt_of_not_ge fun hge ↦
              Polynomial.leadingCoeff_ne_zero.mpr hU0 (hU_lt U.natDegree hge)
        have hVdeg : V.natDegree < d := by
          by_cases hV0 : V = 0
          · rw [hV0, Polynomial.natDegree_zero]; omega
          · exact lt_of_not_ge fun hge ↦
              Polynomial.leadingCoeff_ne_zero.mpr hV0 (hV_lt V.natDegree hge)
        have hCK_deg : CK.natDegree = d := Polynomial.natDegree_map_eq_of_injective hι_inj C
        have h1 : (U * CK).coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.natDegree_mul_le).trans_lt (by omega))
        have h2 : (V * DK).coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.natDegree_mul_le).trans_lt (by omega))
        rw [h1, h2, add_zero]
    have hDK_dvd_U : DK ∣ U := by
      have hdvd : DK ∣ U * CK := ⟨-V, by linear_combination hUV_zero⟩
      exact hcop_K.symm.dvd_of_dvd_mul_right hdvd
    have hU0 : U = 0 := by
      by_contra hUne
      have hle := Polynomial.natDegree_le_of_dvd hDK_dvd_U hUne
      rw [hDK_deg] at hle
      exact Polynomial.leadingCoeff_ne_zero.mpr hUne (hU_lt U.natDegree hle)
    have hV0 : V = 0 := by
      rw [hU0, zero_mul, zero_add] at hUV_zero
      exact (mul_eq_zero.mp hUV_zero).resolve_right hDK_ne
    apply hv_ne
    ext k
    by_cases hk : k.1 < d
    · have := hU_coeff k.1
      rw [hU0, Polynomial.coeff_zero, dite_eq_left hk] at this
      exact this.symm
    · have hk2 : k.1 - d < d := by omega
      have := hV_coeff (k.1 - d)
      rw [hV0, Polynomial.coeff_zero, dite_eq_left hk2] at this
      have hidx : (⟨d + (k.1 - d), by omega⟩ : Fin (d + d)) = k := by
        apply Fin.ext
        dsimp only
        omega
      rw [hidx] at this
      exact this.symm
  -- Step 3: Degree bound `S.det.natDegree ≤ 2 * d * degY C`.
  have hSdet_deg : S.det.natDegree ≤ 2 * d * degY C := by
    have hentry : ∀ i j : Fin (d + d), (S i j).natDegree ≤ degY C := by
      intro i j
      simp only [S, sylvesterMatrix, Matrix.of_apply]
      split_ifs with hj
      · rw [Polynomial.coeff_X_pow_mul']
        split_ifs
        · exact coeff_natDegree_le_degY C _
        · simp
      · rw [Polynomial.coeff_X_pow_mul']
        split_ifs
        · rw [← hdegY]; exact coeff_natDegree_le_degY D _
        · simp
    rw [Matrix.det_apply]
    refine natDegree_sum_le_of_forall _ _ fun σ _ ↦ ?_
    have hsign_deg : ∀ (u : ℤˣ) (f : Polynomial ℚ), (u • f).natDegree ≤ f.natDegree := by
      intro u f
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    calc
      (Equiv.Perm.sign σ • ∏ i : Fin (d + d), S (σ i) i).natDegree
        ≤ (∏ i : Fin (d + d), S (σ i) i).natDegree := hsign_deg _ _
      _ ≤ ∑ i : Fin (d + d), (S (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin (d + d), degY C := Finset.sum_le_sum fun i _ ↦ hentry (σ i) i
      _ = 2 * d * degY C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  -- Step 4: Cramer identity `U₀ * C + V₀ * D = C S.det` via `Matrix.mul_adjugate`.
  refine ⟨S.det, hSdet_ne, hSdet_deg, fun x y hx hy ↦ ?_⟩
  have hadj := Matrix.mul_adjugate S
  let i0 : Fin (d + d) := ⟨0, by omega⟩
  let U₀ : Polynomial (Polynomial ℚ) :=
    ∑ j : Fin d, Polynomial.C (S.adjugate (Fin.castAdd d j) i0) * Polynomial.X ^ j.1
  let V₀ : Polynomial (Polynomial ℚ) :=
    ∑ j : Fin d, Polynomial.C (S.adjugate (Fin.natAdd d j) i0) * Polynomial.X ^ j.1
  have hU₀_deg : U₀.natDegree < d := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall _ _ fun j _ ↦ ?_) (Nat.sub_lt (by omega) Nat.one_pos)
    calc
      (Polynomial.C (S.adjugate (Fin.castAdd d j) i0) * Polynomial.X ^ j.1).natDegree
        ≤ (Polynomial.C (S.adjugate (Fin.castAdd d j) i0)).natDegree +
            (Polynomial.X ^ j.1).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + j.1 := by
          rw [Polynomial.natDegree_C, zero_add, zero_add]
          exact Polynomial.natDegree_X_pow_le j.1
      _ ≤ d - 1 := by omega
  have hV₀_deg : V₀.natDegree < d := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall _ _ fun j _ ↦ ?_) (Nat.sub_lt (by omega) Nat.one_pos)
    calc
      (Polynomial.C (S.adjugate (Fin.natAdd d j) i0) * Polynomial.X ^ j.1).natDegree
        ≤ (Polynomial.C (S.adjugate (Fin.natAdd d j) i0)).natDegree +
            (Polynomial.X ^ j.1).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + j.1 := by
          rw [Polynomial.natDegree_C, zero_add, zero_add]
          exact Polynomial.natDegree_X_pow_le j.1
      _ ≤ d - 1 := by omega
  have hcramer : U₀ * C + V₀ * D = Polynomial.C S.det := by
    ext i
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    by_cases hi : i < d + d
    · have hmul := congrFun (congrFun hadj ⟨i, hi⟩) i0
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at hmul
      rw [Fin.sum_univ_add] at hmul
      have hs1 : ∑ j : Fin d, S ⟨i, hi⟩ (Fin.castAdd d j) * S.adjugate (Fin.castAdd d j) i0 =
          (U₀ * C).coeff i := by
        simp only [U₀, Finset.sum_mul, coeff_finset_sum_poly]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [S, sylvesterMatrix, Matrix.of_apply, Fin.val_castAdd,
          ite_eq_left_iff.mpr (fun h ↦ absurd j.2 h)]
        rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm]
      have hs2 : ∑ j : Fin d, S ⟨i, hi⟩ (Fin.natAdd d j) * S.adjugate (Fin.natAdd d j) i0 =
          (V₀ * D).coeff i := by
        simp only [V₀, Finset.sum_mul, coeff_finset_sum_poly]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ (d + j.1 < d) := by omega
        simp only [S, sylvesterMatrix, Matrix.of_apply, Fin.val_natAdd,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), Nat.add_sub_cancel_left]
        rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm]
      rw [← hs1, ← hs2, hmul]
      by_cases hi0 : i = 0
      · subst hi0; simp [i0]
      · have hne : (⟨i, hi⟩ : Fin (d + d)) ≠ i0 := fun h ↦ hi0 (congrArg Fin.val h)
        simp [hne, hi0]
    · have hne0 : i ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
      have h1 : (U₀ * C).coeff i = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_mul_le).trans_lt (by omega))
      have h2 : (V₀ * D).coeff i = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_mul_le).trans_lt (by omega))
      rw [h1, h2, add_zero]
  have hev := congrArg (evalXYHom x y) hcramer
  rw [map_add, map_mul, map_mul, hx, hy, mul_zero, mul_zero, add_zero, evalXYHom_C] at hev
  exact hev.symm

/-! ### Part 5 — Laurent's Zero Estimate on `[0, 2 R₀) × [0, 2 S₀)` -/

private theorem prime_dvd_multiset_prod {R : Type*} [CommMonoidWithZero R]
    {r : R} (hr : Prime r) {s : Multiset R} (h : r ∣ s.prod) :
    ∃ a ∈ s, r ∣ a := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero] at h
    exact absurd (isUnit_of_dvd_one h) hr.not_isUnit
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    rcases hr.dvd_or_dvd h with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨b, hb, hrb⟩ := ih hs
      exact ⟨b, Multiset.mem_cons_of_mem hb, hrb⟩

/-- **Laurent's Zero Estimate for `𝔾_a × 𝔾_m` over `ℚ`**:
let `α₁, α₂ ∈ ℚ_{>0}` be multiplicatively independent, `b₁, b₂ ∈ ℕ_{>0}` coprime,
`β = b₁ / b₂`, `K, L, R₀, S₀ ≥ 1` with `2 * K * L ≤ R₀ * S₀`, `(L - 1) ^ 2 < R₀ * S₀`,
and `R₀ ≤ b₁ ∨ S₀ ≤ b₂`. Then any polynomial `P ∈ (ℚ[Y])[X]` with `P.natDegree < K`
and `degY P < L` that vanishes at all `(r + s * β, α₁ ^ r * α₂ ^ s)` for
`0 ≤ r < 2 * R₀`, `0 ≤ s < 2 * S₀` must be identically zero. -/
theorem laurent_zero_estimate
    {α₁ α₂ : ℚ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hind : ∀ r s : ℤ, α₁ ^ r * α₂ ^ s = 1 → r = 0 ∧ s = 0)
    {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcop : Nat.Coprime b₁ b₂)
    {K L R₀ S₀ : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hR₀ : 1 ≤ R₀) (hS₀ : 1 ≤ S₀)
    (hRS_KL : 2 * K * L ≤ R₀ * S₀) (hRS_L2 : (L - 1) ^ 2 < R₀ * S₀)
    (hsmall : R₀ ≤ b₁ ∨ S₀ ≤ b₂)
    (P : Polynomial (Polynomial ℚ))
    (hdegX : P.natDegree < K) (hdegY : degY P < L)
    (hvan : ∀ r < 2 * R₀, ∀ s < 2 * S₀,
      evalXYHom ((r : ℚ) + (s : ℚ) * ((b₁ : ℚ) / b₂)) (α₁ ^ r * α₂ ^ s) P = 0) :
    P = 0 := by
  classical
  by_contra hPne
  set β : ℚ := (b₁ : ℚ) / b₂
  have hY_inj : Function.Injective (fun p : ℕ × ℕ ↦ α₁ ^ p.1 * α₂ ^ p.2) := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
    have h1 : α₁ ^ ((r₁ : ℤ) - r₂) * α₂ ^ ((s₁ : ℤ) - s₂) = 1 := by
      rw [zpow_sub₀ hα₁.ne', zpow_sub₀ hα₂.ne', zpow_natCast, zpow_natCast, zpow_natCast,
        zpow_natCast]
      have hpos : α₁ ^ r₂ * α₂ ^ s₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ hα₁.ne') (pow_ne_zero _ hα₂.ne')
      rw [div_mul_div_comm, div_eq_one_iff_eq hpos]
      exact h
    obtain ⟨hr, hs⟩ := hind ((r₁ : ℤ) - r₂) ((s₁ : ℤ) - s₂) h1
    ext <;> omega
  have hX_inj : Function.Injective
      (fun p : Fin R₀ × Fin S₀ ↦ (p.1.1 : ℚ) + (p.2.1 : ℚ) * β) := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨s₂, hs₂⟩⟩ h
    have hb₂_ne : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
    have hmul : ((r₁ : ℚ) + (s₁ : ℚ) * β) * b₂ = ((r₂ : ℚ) + (s₂ : ℚ) * β) * b₂ :=
      congrArg (· * (b₂ : ℚ)) h
    have hint : (r₁ : ℤ) * b₂ + (s₁ : ℤ) * b₁ = (r₂ : ℤ) * b₂ + (s₂ : ℤ) * b₁ := by
      have hq : (r₁ : ℚ) * b₂ + (s₁ : ℚ) * b₁ = (r₂ : ℚ) * b₂ + (s₂ : ℚ) * b₁ := by
        simpa [β, add_mul, mul_assoc, div_mul_cancel₀ _ hb₂_ne] using hmul
      exact_mod_cast hq
    have hdiff : ((r₁ : ℤ) - r₂) * b₂ = ((s₂ : ℤ) - s₁) * b₁ := by linarith
    have hdvd1 : (b₁ : ℤ) ∣ ((r₁ : ℤ) - r₂) := by
      have hcopZ : IsCoprime (b₁ : ℤ) (b₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      exact hcopZ.dvd_of_dvd_mul_right ⟨(s₂ : ℤ) - s₁, by linarith⟩
    have hdvd2 : (b₂ : ℤ) ∣ ((s₂ : ℤ) - s₁) := by
      have hcopZ : IsCoprime (b₂ : ℤ) (b₁ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
      exact hcopZ.dvd_of_dvd_mul_right ⟨(r₁ : ℤ) - r₂, by linarith⟩
    have hreq : r₁ = r₂ := by
      rcases hsmall with hRb | hSb
      · rcases hdvd1 with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hkne
          have hge : (b₁ : ℤ) ≤ |(r₁ : ℤ) - r₂| := by
            rw [hk, abs_mul, abs_of_pos (Int.natCast_pos.mpr hb₁)]
            exact le_mul_of_one_le_right (Int.natCast_nonneg b₁) (Int.one_le_abs hkne)
          have hlt : |(r₁ : ℤ) - r₂| < (b₁ : ℤ) := by rw [abs_lt]; omega
          omega
        rw [hk0, mul_zero] at hk
        omega
      · rcases hdvd2 with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hkne
          have hge : (b₂ : ℤ) ≤ |(s₂ : ℤ) - s₁| := by
            rw [hk, abs_mul, abs_of_pos (Int.natCast_pos.mpr hb₂)]
            exact le_mul_of_one_le_right (Int.natCast_nonneg b₂) (Int.one_le_abs hkne)
          have hlt : |(s₂ : ℤ) - s₁| < (b₂ : ℤ) := by rw [abs_lt]; omega
          omega
        rw [hk0, mul_zero] at hk
        have hs_eq : s₁ = s₂ := by omega
        have hzero : ((r₁ : ℤ) - r₂) * b₂ = 0 := by rw [hdiff, hs_eq]; ring
        have hsub0 := (mul_eq_zero.mp hzero).resolve_right (Int.natCast_ne_zero.mpr hb₂.ne')
        omega
    have hseq : s₁ = s₂ := by
      have hzero : ((s₂ : ℤ) - s₁) * b₁ = 0 := by rw [← hdiff, hreq]; ring
      have hsub0 := (mul_eq_zero.mp hzero).resolve_right (Int.natCast_ne_zero.mpr hb₁.ne')
      omega
    exact Prod.ext (Fin.ext hreq) (Fin.ext hseq)
  set F := UniqueFactorizationMonoid.factors P
  have hF_irred : ∀ q ∈ F, Irreducible q := fun q hq ↦
    UniqueFactorizationMonoid.irreducible_of_factor q hq
  have hF_ne : ∀ q ∈ F, q ≠ 0 := fun q hq ↦ (hF_irred q hq).ne_zero
  have hF_assoc : Associated F.prod P := UniqueFactorizationMonoid.factors_prod hPne
  set FA := F.filter fun q ↦ degY q = 0
  set FB := F.filter fun q ↦ degY q ≠ 0 ∧ q.natDegree = 0
  set FC := F.filter fun q ↦ degY q ≠ 0 ∧ q.natDegree ≠ 0
  have hF_split : F = FA + FB + FC := by
    have h1 := (Multiset.filter_add_not (fun q : Polynomial (Polynomial ℚ) ↦ degY q = 0) F).symm
    have h2 := (Multiset.filter_add_not (fun q : Polynomial (Polynomial ℚ) ↦ q.natDegree = 0)
      (F.filter fun q ↦ ¬ degY q = 0)).symm
    rw [Multiset.filter_filter, Multiset.filter_filter] at h2
    have hFB_eq : Multiset.filter (fun a ↦ a.natDegree = 0 ∧ ¬ degY a = 0) F = FB :=
      Multiset.filter_congr fun _ _ ↦ and_comm
    have hFC_eq : Multiset.filter (fun a ↦ ¬ a.natDegree = 0 ∧ ¬ degY a = 0) F = FC :=
      Multiset.filter_congr fun _ _ ↦ and_comm
    rw [hFB_eq, hFC_eq] at h2
    rw [h1, h2, add_assoc]
  have hFA_degY : degY FA.prod = 0 := by
    rw [degY_multiset_prod FA fun q hq ↦ hF_ne q (Multiset.mem_of_mem_filter hq)]
    exact Multiset.sum_eq_zero fun d hd ↦ by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
      exact (Multiset.mem_filter.mp hq).2
  have hFB_degX : FB.prod.natDegree = 0 := by
    rw [natDegree_multiset_prod FB fun q hq ↦ hF_ne q (Multiset.mem_of_mem_filter hq)]
    exact Multiset.sum_eq_zero fun d hd ↦ by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
      exact (Multiset.mem_filter.mp hq).2.2
  obtain ⟨A, hA_eq⟩ := (degY_eq_zero_iff_exists_map_C FA.prod).mp hFA_degY
  obtain ⟨B, hB_eq⟩ := (degX_eq_zero_iff_exists_C FB.prod).mp hFB_degX
  set C := FC.prod
  have hFA_ne : FA.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
    hF_ne 0 (Multiset.mem_of_mem_filter h0) rfl
  have hFB_ne : FB.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
    hF_ne 0 (Multiset.mem_of_mem_filter h0) rfl
  have hC_ne : C ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
    hF_ne 0 (Multiset.mem_of_mem_filter h0) rfl
  have hA_ne : A ≠ 0 := fun h0 ↦ hFA_ne (by rw [hA_eq, h0, Polynomial.map_zero])
  have hB_ne : B ≠ 0 := fun h0 ↦ hFB_ne (by rw [hB_eq, h0, map_zero])
  have hP_assoc : Associated (A.map Polynomial.C * Polynomial.C B * C) P := by
    rw [← hA_eq, ← hB_eq, ← Multiset.prod_add, ← Multiset.prod_add, ← hF_split]
    exact hF_assoc
  obtain ⟨uP, huP⟩ := hP_assoc
  obtain ⟨cP, hcP_ne, hucP⟩ := (isUnit_bivariate_iff (uP : Polynomial (Polynomial ℚ))).mp uP.isUnit
  have hP_eq : P = A.map Polynomial.C * Polynomial.C B * C * Polynomial.C (Polynomial.C cP) := by
    rw [← hucP]; exact huP.symm
  have hdegX_sum : A.natDegree + C.natDegree = P.natDegree := by
    have hA_deg : (A.map Polynomial.C).natDegree = A.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective A
    rw [hP_eq, Polynomial.natDegree_mul
      (mul_ne_zero (mul_ne_zero (hA_eq ▸ hFA_ne) (hB_eq ▸ hFB_ne)) hC_ne) (by simp [hcP_ne]),
      Polynomial.natDegree_C, add_zero,
      Polynomial.natDegree_mul (mul_ne_zero (hA_eq ▸ hFA_ne) (hB_eq ▸ hFB_ne)) hC_ne,
      Polynomial.natDegree_mul (hA_eq ▸ hFA_ne) (hB_eq ▸ hFB_ne),
      hA_deg, Polynomial.natDegree_C, add_zero]
  have hdegY_sum : B.natDegree + degY C = degY P := by
    rw [hP_eq, degY_mul
      (mul_ne_zero (mul_ne_zero (hA_eq ▸ hFA_ne) (hB_eq ▸ hFB_ne)) hC_ne) (by simp [hcP_ne]),
      degY_C, Polynomial.natDegree_C, add_zero,
      degY_mul (mul_ne_zero (hA_eq ▸ hFA_ne) (hB_eq ▸ hFB_ne)) hC_ne,
      degY_mul (hA_eq ▸ hFA_ne) (hB_eq ▸ hFB_ne), ← hA_eq, hFA_degY, zero_add, degY_C]
  have hcard_roots : ∀ (f : Polynomial ℚ) (_hf : f ≠ 0)
      (g : Fin R₀ × Fin S₀ → ℚ) (_hg : Function.Injective g),
      (Finset.univ.filter fun p : Fin R₀ × Fin S₀ ↦ f.eval (g p) = 0).card ≤ f.natDegree := by
    intro f hf g hg
    let S := Finset.univ.filter fun p : Fin R₀ × Fin S₀ ↦ f.eval (g p) = 0
    have hcard_eq : (S.image g).card = S.card :=
      Finset.card_image_of_injective S hg
    have hsub : S.image g ⊆ f.roots.toFinset := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
      exact (Finset.mem_filter.mp hp).2
    calc
      S.card = (S.image g).card := hcard_eq.symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  have hcard_le_sum : ∀ (s : Multiset (Polynomial (Polynomial ℚ))),
      (∀ q ∈ s, 1 ≤ degY q) → s.card ≤ (s.map degY).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      have ha1 := hs a (Multiset.mem_cons_self a s)
      have ih1 := ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
      omega
  have hFC_card : FC.card ≤ degY C := by
    rw [degY_multiset_prod FC fun q hq ↦ hF_ne q (Multiset.mem_of_mem_filter hq)]
    exact hcard_le_sum FC fun q hq ↦ Nat.pos_of_ne_zero (Multiset.mem_filter.mp hq).2.1
  by_cases hFC0 : FC = 0
  · have hC1 : C = 1 := by simp [C, hFC0]
    let Z1 := (Finset.univ : Finset (Fin R₀ × Fin S₀)).filter fun p ↦
      A.eval ((p.1.1 : ℚ) + (p.2.1 : ℚ) * β) = 0
    let Z2 := (Finset.univ : Finset (Fin R₀ × Fin S₀)).filter fun p ↦
      B.eval (α₁ ^ p.1.1 * α₂ ^ p.2.1) = 0
    have hcover : (Finset.univ : Finset (Fin R₀ × Fin S₀)) ⊆ Z1 ∪ Z2 := by
      intro p _
      have hv0 := hvan p.1.1 (by omega) p.2.1 (by omega)
      rw [hP_eq, hC1, mul_one, map_mul, map_mul, evalXYHom_map_C, evalXYHom_C, evalXYHom_C,
        Polynomial.eval_C] at hv0
      have hab0 : A.eval ((p.1.1 : ℚ) + (p.2.1 : ℚ) * β) * B.eval (α₁ ^ p.1.1 * α₂ ^ p.2.1) = 0 :=
        (mul_eq_zero.mp hv0).resolve_right hcP_ne
      rw [Finset.mem_union]
      rcases mul_eq_zero.mp hab0 with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hY_fin_inj : Function.Injective (fun p : Fin R₀ × Fin S₀ ↦ α₁ ^ p.1.1 * α₂ ^ p.2.1) := by
      intro p₁ p₂ h
      have hnat := hY_inj (a₁ := (p₁.1.1, p₁.2.1)) (a₂ := (p₂.1.1, p₂.2.1)) h
      exact Prod.ext (Fin.ext (congrArg Prod.fst hnat)) (Fin.ext (congrArg Prod.snd hnat))
    have hle : R₀ * S₀ ≤ A.natDegree + B.natDegree := by
      calc
        R₀ * S₀ = (Finset.univ : Finset (Fin R₀ × Fin S₀)).card := by
          simp [Fintype.card_prod]
        _ ≤ (Z1 ∪ Z2).card := Finset.card_le_card hcover
        _ ≤ Z1.card + Z2.card := Finset.card_union_le Z1 Z2
        _ ≤ A.natDegree + B.natDegree :=
          add_le_add (hcard_roots A hA_ne _ hX_inj) (hcard_roots B hB_ne _ hY_fin_inj)
    have hA_lt : A.natDegree < K := by omega
    have hB_lt : B.natDegree < L := by omega
    nlinarith
  have hFC_nonempty : ∃ q, q ∈ FC := Multiset.exists_mem_of_ne_zero hFC0
  have hC_degX_pos : 1 ≤ C.natDegree := by
    obtain ⟨q₀, hq₀⟩ := hFC_nonempty
    rw [natDegree_multiset_prod FC fun q hq ↦ hF_ne q (Multiset.mem_of_mem_filter hq)]
    have hmem_map : q₀.natDegree ∈ FC.map Polynomial.natDegree := Multiset.mem_map_of_mem _ hq₀
    have hq₀_pos : 1 ≤ q₀.natDegree := Nat.pos_of_ne_zero (Multiset.mem_filter.mp hq₀).2.2
    exact le_trans hq₀_pos (Multiset.le_sum_of_mem hmem_map)
  let SFC := FC.toFinset
  let shiftVec (v : Fin R₀ × Fin S₀) :=
    shiftScaleHom ((v.1.1 : ℚ) + (v.2.1 : ℚ) * β) (α₁ ^ v.1.1 * α₂ ^ v.2.1)
  let badFor (q₁ q₂ : Polynomial (Polynomial ℚ)) : Finset (Fin R₀ × Fin S₀) :=
    Finset.univ.filter fun v ↦ Associated (shiftVec v q₁) q₂
  have hbad_card_le_one : ∀ q₁ ∈ SFC, ∀ q₂ ∈ SFC, (badFor q₁ q₂).card ≤ 1 := by
    intro q₁ hq₁ q₂ _
    have hq₁_mem : q₁ ∈ FC := Multiset.mem_toFinset.mp hq₁
    have hq₁_irred : Irreducible q₁ := hF_irred q₁ (Multiset.mem_of_mem_filter hq₁_mem)
    have hq₁_X : 1 ≤ q₁.natDegree := Nat.pos_of_ne_zero (Multiset.mem_filter.mp hq₁_mem).2.2
    have hq₁_Y : 1 ≤ degY q₁ := Nat.pos_of_ne_zero (Multiset.mem_filter.mp hq₁_mem).2.1
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
    by_contra hne
    have ha₁ : Associated (shiftVec v₁ q₁) q₂ := (Finset.mem_filter.mp hv₁).2
    have ha₂ : Associated (shiftVec v₂ q₁) q₂ := (Finset.mem_filter.mp hv₂).2
    have hass : Associated (shiftVec v₁ q₁) (shiftVec v₂ q₁) := ha₁.trans ha₂.symm
    have hμ₂_ne : α₁ ^ v₂.1.1 * α₂ ^ v₂.2.1 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hα₁.ne') (pow_ne_zero _ hα₂.ne')
    let e₂ := shiftScaleEquiv ((v₂.1.1 : ℚ) + (v₂.2.1 : ℚ) * β) hμ₂_ne
    have hass_inv : Associated (e₂.symm (shiftVec v₁ q₁)) (e₂.symm (shiftVec v₂ q₁)) :=
      hass.map e₂.symm.toRingHom.toMonoidHom
    have hright : e₂.symm (shiftVec v₂ q₁) = q₁ := e₂.symm_apply_apply q₁
    set Δt : ℚ := -((v₂.1.1 : ℚ) + (v₂.2.1 : ℚ) * β) + ((v₁.1.1 : ℚ) + (v₁.2.1 : ℚ) * β)
    set Δμ : ℚ := (α₁ ^ v₂.1.1 * α₂ ^ v₂.2.1)⁻¹ * (α₁ ^ v₁.1.1 * α₂ ^ v₁.2.1)
    have hleft : e₂.symm (shiftVec v₁ q₁) = shiftScaleHom Δt Δμ q₁ := by
      exact shiftScaleHom_comp _ _ _ _ q₁
    rw [hleft, hright] at hass_inv
    have hΔμ_pos : 0 < Δμ := mul_pos (inv_pos.mpr (mul_pos (pow_pos hα₁ _) (pow_pos hα₂ _)))
      (mul_pos (pow_pos hα₁ _) (pow_pos hα₂ _))
    have hΔμ_ne1 : Δμ ≠ 1 := by
      intro h1
      have heq : α₁ ^ v₁.1.1 * α₂ ^ v₁.2.1 = α₁ ^ v₂.1.1 * α₂ ^ v₂.2.1 := by
        have := congrArg (fun z ↦ (α₁ ^ v₂.1.1 * α₂ ^ v₂.2.1) * z) h1
        dsimp only [Δμ] at this
        rwa [← mul_assoc, mul_inv_cancel₀ hμ₂_ne, one_mul, mul_one] at this
      have hpair := hY_inj (a₁ := (v₁.1.1, v₁.2.1)) (a₂ := (v₂.1.1, v₂.2.1)) heq
      exact hne (Prod.ext (Fin.ext (congrArg Prod.fst hpair)) (Fin.ext (congrArg Prod.snd hpair)))
    exact not_associated_shiftScale_of_irreducible hq₁_irred hq₁_X hq₁_Y Δt hΔμ_pos hΔμ_ne1 hass_inv
  let allBad : Finset (Fin R₀ × Fin S₀) :=
    (SFC ×ˢ SFC).biUnion fun pq ↦ badFor pq.1 pq.2
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin R₀ × Fin S₀)).card := by
    have hSFC_le : SFC.card ≤ L - 1 := by
      calc
        SFC.card ≤ FC.card := Multiset.toFinset_card_le FC
        _ ≤ degY C := hFC_card
        _ ≤ L - 1 := by omega
    calc
      allBad.card ≤ ∑ pq ∈ SFC ×ˢ SFC, (badFor pq.1 pq.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _pq ∈ SFC ×ˢ SFC, 1 := Finset.sum_le_sum fun pq hpq ↦
          hbad_card_le_one pq.1 (Finset.mem_product.mp hpq).1 pq.2 (Finset.mem_product.mp hpq).2
      _ = (SFC ×ˢ SFC).card := by simp
      _ = SFC.card * SFC.card := Finset.card_product _ _
      _ ≤ (L - 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hSFC_le hSFC_le
      _ < R₀ * S₀ := hRS_L2
      _ = (Finset.univ : Finset (Fin R₀ × Fin S₀)).card := by simp [Fintype.card_prod]
  obtain ⟨v, -, hv_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  set r₂ := v.1.1
  set s₂ := v.2.1
  set t : ℚ := (r₂ : ℚ) + (s₂ : ℚ) * β
  set μ : ℚ := α₁ ^ r₂ * α₂ ^ s₂
  have hμ_pos : 0 < μ := mul_pos (pow_pos hα₁ r₂) (pow_pos hα₂ s₂)
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  set D := shiftScaleHom t μ C
  have hD_degX : D.natDegree = C.natDegree := shiftScaleHom_natDegree t hμ_ne C
  have hD_degY : degY D = degY C := shiftScaleHom_degY t hμ_ne C
  have hno_common : ∀ r : Polynomial (Polynomial ℚ), Irreducible r → r ∣ C → r ∣ D → False := by
    intro r hr hrC hrD
    have hr_prime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr
    obtain ⟨q₂, hq₂_mem, hr_dvd_q₂⟩ := prime_dvd_multiset_prod hr_prime hrC
    have hD_prod : D = (FC.map (shiftScaleHom t μ)).prod := by
      simp [D, C, map_multiset_prod]
    rw [hD_prod] at hrD
    obtain ⟨q₁', hq₁'_mem, hr_dvd_q₁'⟩ := prime_dvd_multiset_prod hr_prime hrD
    obtain ⟨q₁, hq₁_mem, rfl⟩ := Multiset.mem_map.mp hq₁'_mem
    have hq₂_irred : Irreducible q₂ := hF_irred q₂ (Multiset.mem_of_mem_filter hq₂_mem)
    have hq₁_irred : Irreducible (shiftScaleHom t μ q₁) := by
      let e := shiftScaleEquiv t hμ_ne
      change Irreducible (e q₁)
      exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr
        (hF_irred q₁ (Multiset.mem_of_mem_filter hq₁_mem))
    have ha₂ : Associated r q₂ := hr_irred_associated hr hq₂_irred hr_dvd_q₂
    have ha₁ : Associated r (shiftScaleHom t μ q₁) :=
      hr_irred_associated hr hq₁_irred hr_dvd_q₁'
    have hass : Associated (shiftVec v q₁) q₂ := ha₁.symm.trans ha₂
    apply hv_good
    exact Finset.mem_biUnion.mpr
      ⟨(q₁, q₂), Finset.mem_product.mpr
        ⟨Multiset.mem_toFinset.mpr hq₁_mem, Multiset.mem_toFinset.mpr hq₂_mem⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ v, hass⟩⟩
  obtain ⟨R, hR_ne, hR_deg, hR_van⟩ :=
    exists_elimY_of_no_common_irred hC_degX_pos hD_degX hD_degY hno_common
  let Z1 := (Finset.univ : Finset (Fin R₀ × Fin S₀)).filter fun p ↦
    A.eval ((p.1.1 : ℚ) + (p.2.1 : ℚ) * β) = 0
  let Z2 := (Finset.univ : Finset (Fin R₀ × Fin S₀)).filter fun p ↦
    A.eval ((p.1.1 : ℚ) + (p.2.1 : ℚ) * β + t) = 0
  let Z3 := (Finset.univ : Finset (Fin R₀ × Fin S₀)).filter fun p ↦
    B.eval (α₁ ^ p.1.1 * α₂ ^ p.2.1) = 0
  let Z4 := (Finset.univ : Finset (Fin R₀ × Fin S₀)).filter fun p ↦
    B.eval (μ * (α₁ ^ p.1.1 * α₂ ^ p.2.1)) = 0
  let Z5 := (Finset.univ : Finset (Fin R₀ × Fin S₀)).filter fun p ↦
    R.eval (α₁ ^ p.1.1 * α₂ ^ p.2.1) = 0
  have hcover : (Finset.univ : Finset (Fin R₀ × Fin S₀)) ⊆ Z1 ∪ Z2 ∪ Z3 ∪ Z4 ∪ Z5 := by
    intro p _
    set x := (p.1.1 : ℚ) + (p.2.1 : ℚ) * β
    set y := α₁ ^ p.1.1 * α₂ ^ p.2.1
    have hv1 : evalXYHom x y P = 0 := hvan p.1.1 (by omega) p.2.1 (by omega)
    have hv2 : evalXYHom (x + t) (μ * y) P = 0 := by
      have hx_eq : x + t = ((p.1.1 + r₂ : ℕ) : ℚ) + ((p.2.1 + s₂ : ℕ) : ℚ) * β := by
        simp only [x, t, Nat.cast_add]; ring
      have hy_eq : μ * y = α₁ ^ (p.1.1 + r₂) * α₂ ^ (p.2.1 + s₂) := by
        simp only [y, μ, pow_add]; ring
      rw [hx_eq, hy_eq]
      exact hvan (p.1.1 + r₂) (by omega) (p.2.1 + s₂) (by omega)
    rw [hP_eq, map_mul, map_mul, map_mul, evalXYHom_map_C, evalXYHom_C, evalXYHom_C,
      Polynomial.eval_C] at hv1 hv2
    have hprod1 : A.eval x * B.eval y * evalXYHom x y C = 0 := (mul_eq_zero.mp hv1).resolve_right hcP_ne
    have hprod2 : A.eval (x + t) * B.eval (μ * y) * evalXYHom (x + t) (μ * y) C = 0 :=
      (mul_eq_zero.mp hv2).resolve_right hcP_ne
    by_cases hA1 : A.eval x = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1⟩))))
    by_cases hA2 : A.eval (x + t) = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2⟩))))
    by_cases hB1 : B.eval y = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB1⟩)))
    by_cases hB2 : B.eval (μ * y) = 0
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB2⟩))
    have hC1 : evalXYHom x y C = 0 := (mul_eq_zero.mp hprod1).resolve_left (mul_ne_zero hA1 hB1)
    have hC2 : evalXYHom x y D = 0 := by
      rw [show D = shiftScaleHom t μ C from rfl, evalXYHom_shiftScaleHom]
      exact (mul_eq_zero.mp hprod2).resolve_left (mul_ne_zero hA2 hB2)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_van x y hC1 hC2⟩)
  have hY_fin_inj : Function.Injective (fun p : Fin R₀ × Fin S₀ ↦ α₁ ^ p.1.1 * α₂ ^ p.2.1) := by
    intro p₁ p₂ h
    have hnat := hY_inj (a₁ := (p₁.1.1, p₁.2.1)) (a₂ := (p₂.1.1, p₂.2.1)) h
    exact Prod.ext (Fin.ext (congrArg Prod.fst hnat)) (Fin.ext (congrArg Prod.snd hnat))
  have hX_shift_inj : Function.Injective
      (fun p : Fin R₀ × Fin S₀ ↦ (p.1.1 : ℚ) + (p.2.1 : ℚ) * β + t) :=
    (add_left_injective t).comp hX_inj
  have hY_scale_inj : Function.Injective
      (fun p : Fin R₀ × Fin S₀ ↦ μ * (α₁ ^ p.1.1 * α₂ ^ p.2.1)) :=
    (mul_right_injective₀ hμ_ne).comp hY_fin_inj
  have hZ1 : Z1.card ≤ A.natDegree := hcard_roots A hA_ne _ hX_inj
  have hZ2 : Z2.card ≤ A.natDegree := hcard_roots A hA_ne _ hX_shift_inj
  have hZ3 : Z3.card ≤ B.natDegree := hcard_roots B hB_ne _ hY_fin_inj
  have hZ4 : Z4.card ≤ B.natDegree := hcard_roots B hB_ne _ hY_scale_inj
  have hZ5 : Z5.card ≤ R.natDegree := hcard_roots R hR_ne _ hY_fin_inj
  have htotal : R₀ * S₀ ≤ 2 * A.natDegree + 2 * B.natDegree + 2 * C.natDegree * degY C := by
    have hcard_u : (Finset.univ : Finset (Fin R₀ × Fin S₀)).card ≤
        Z1.card + Z2.card + Z3.card + Z4.card + Z5.card := by
      have h0 := Finset.card_le_card hcover
      have h1 := Finset.card_union_le (Z1 ∪ Z2 ∪ Z3 ∪ Z4) Z5
      have h2 := Finset.card_union_le (Z1 ∪ Z2 ∪ Z3) Z4
      have h3 := Finset.card_union_le (Z1 ∪ Z2) Z3
      have h4 := Finset.card_union_le Z1 Z2
      omega
    have hcard_RS : (Finset.univ : Finset (Fin R₀ × Fin S₀)).card = R₀ * S₀ := by
      simp [Fintype.card_prod]
    omega
  have ha_le : A.natDegree + C.natDegree ≤ K - 1 := by omega
  have hb_le : B.natDegree + degY C ≤ L - 1 := by omega
  have hbound : 2 * A.natDegree + 2 * B.natDegree + 2 * C.natDegree * degY C < 2 * K * L := by
    have h2 : A.natDegree + B.natDegree + C.natDegree * degY C ≤
        (K - 1) + (L - 1) + (K - 1) * (L - 1) := by
      have hcd : C.natDegree * degY C ≤ (K - 1) * (L - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h3 : (K - 1) + (L - 1) + (K - 1) * (L - 1) + 1 = K * L := by
      cases K with
      | zero => omega
      | succ K' =>
        cases L with
        | zero => omega
        | succ L' => simp only [Nat.add_sub_cancel]; ring
    have hmul1 : 2 * C.natDegree * degY C = 2 * (C.natDegree * degY C) := by ring
    have hmul2 : 2 * K * L = 2 * (K * L) := by ring
    omega
  omega
where
  hr_irred_associated {r q : Polynomial (Polynomial ℚ)} (hr : Irreducible r)
      (hq : Irreducible q) (hdvd : r ∣ q) : Associated r q := by
    rcases hdvd with ⟨u, hu⟩
    rcases hq.isUnit_or_isUnit hu with hru | huu
    · exact absurd hru hr.not_isUnit
    · exact ⟨huu.unit, hu.symm⟩

/-! ### Part 6 — Extraction of a Nonsingular Square Submatrix from Full Row Rank -/

/-- If an `N × M` matrix over a field `K` has trivial left kernel (`v ᵥ* A = 0 → v = 0`),
then there exist `N` columns forming an `N × N` submatrix with nonzero determinant. -/
theorem exists_submatrix_det_ne_zero_of_full_row_rank {K : Type*} [Field K] {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) K)
    (hfull : ∀ v : Fin N → K, Matrix.vecMul v A = 0 → v = 0) :
    ∃ col : Fin N → Fin M, (A.submatrix id col).det ≠ 0 := by
  classical
  have hrow_li : LinearIndependent K A.row := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hvm : Matrix.vecMul v A = 0 := by
      ext j
      have hj := congrFun hv j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.row_apply] using hj
    exact congrFun (hfull v hvm)
  have hrank : A.rank = N := by
    rw [← Matrix.finrank_span_range_row, finrank_span_eq_card hrow_li, Fintype.card_fin]
  have hcol_span : Submodule.span K (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hfin_col : Module.finrank K (Submodule.span K (Set.range A.col)) = A.rank := by
      rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_row]
      rfl
    rw [hfin_col, hrank, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range A.col)
  have hs_top : Submodule.span K s = ⊤ := by rwa [hs_span]
  have : Finite s := Set.Finite.to_subtype ((Set.finite_range A.col).subset hs_sub)
  let _ : Fintype s := Fintype.ofFinite s
  let b : Module.Basis s K (Fin N → K) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_top])
  have hcard_s : Fintype.card s = N := by
    have hfin := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hfin
    exact hfin.symm
  let e : Fin N ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  choose col hcol using fun i : Fin N ↦ hs_sub (e i).2
  refine ⟨col, ?_⟩
  have hsub_col_li : LinearIndependent K (A.submatrix id col).col := by
    have heq : (A.submatrix id col).col = fun i ↦ ((e i : Fin N → K)) := by
      ext i j
      exact congrFun (hcol i) j
    rw [heq]
    exact hs_li.comp e e.injective
  intro h0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hv_lin : ∑ i : Fin N, v i • (A.submatrix id col).col i = 0 := by
    ext j
    have hj := congrFun hv_mul j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, mul_comm] using hj
  have hv0 := Fintype.linearIndependent_iff.mp hsub_col_li v hv_lin
  exact hv_ne (funext hv0)

end Strategy.Proofs.LinearForms2Log
