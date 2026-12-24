module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Heights, Determinant Bounds, and Explicit Liouville Inequalities

Pure Mathlib `v4.37.0` foundation for the unconditional 2-logarithm linear forms stack:
- Univariate and multivariate polynomial `ℓ¹`-lengths (`polyLength`, `mvPolyLength`) and
  rational naive height (`ratHeight`).
- Archimedean determinant upper bounds (`abs_det_le_prod_row_l1`,
  `abs_det_le_factorial_mul_prod_bounds`).
- Explicit archimedean Liouville lower bounds for integer polynomials evaluated at rationals
  (`liouville_mv_rat_eval_lower`, `liouville_poly_rat_eval_lower`).
- Explicit `p`-adic Liouville lower bounds (`padic_liouville_int_lower`,
  `padic_valuation_int_le_log_div_log`, `padic_liouville_pow_diff_lower`) linking archimedean
  upper bounds on a nonzero integer `D` to `p`-adic lower bounds `|D|⁻¹ ≤ ‖(D : ℚ_[p])‖`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance` (`IMP-06`).
-/

public section

namespace Strategy.Proofs.LinearForms2Log

open Finset BigOperators

/-! ### Part 1 — Polynomial Lengths and Rational Height -/

/-- `ℓ¹`-length of an integer univariate polynomial: `∑ i ∈ f.support, |f.coeff i|`. -/
@[expose] noncomputable def polyLength (f : Polynomial ℤ) : ℝ :=
  ∑ i ∈ f.support, |(f.coeff i : ℝ)|

/-- `ℓ¹`-length of an integer multivariate polynomial: `∑ m ∈ P.support, |P.coeff m|`. -/
@[expose] noncomputable def mvPolyLength {σ : Type*} (P : MvPolynomial σ ℤ) : ℝ :=
  ∑ m ∈ P.support, |(P.coeff m : ℝ)|

/-- Naive multiplicative height of a rational number: `max |num| den`. -/
@[expose] def ratHeight (q : ℚ) : ℕ :=
  max q.num.natAbs q.den

theorem polyLength_nonneg (f : Polynomial ℤ) : 0 ≤ polyLength f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem polyLength_zero : polyLength 0 = 0 := by
  simp [polyLength]

theorem polyLength_eq_sum_range (f : Polynomial ℤ) {N : ℕ} (hN : f.natDegree < N) :
    polyLength f = ∑ i ∈ Finset.range N, |(f.coeff i : ℝ)| := by
  unfold polyLength
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hN
  · intro i _ hi
    rw [Polynomial.notMem_support_iff.mp hi]
    simp

theorem polyLength_add_le (f g : Polynomial ℤ) :
    polyLength (f + g) ≤ polyLength f + polyLength g := by
  classical
  let N := max f.natDegree g.natDegree + 1
  have hf : f.natDegree < N := by omega
  have hg : g.natDegree < N := by omega
  have hfg : (f + g).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_add_le f g) (by omega)
  rw [polyLength_eq_sum_range (f + g) hfg, polyLength_eq_sum_range f hf,
    polyLength_eq_sum_range g hg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Polynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

theorem abs_eval_le_polyLength_mul_pow (f : Polynomial ℤ) (x : ℝ) :
    |((f.map (Int.castRingHom ℝ)).eval x)| ≤ polyLength f * (max 1 |x|) ^ f.natDegree := by
  have hx1 : 1 ≤ max 1 |x| := le_max_left 1 |x|
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    |∑ i ∈ (f.map (Int.castRingHom ℝ)).support,
        (f.map (Int.castRingHom ℝ)).coeff i * x ^ i|
      ≤ ∑ i ∈ (f.map (Int.castRingHom ℝ)).support,
          |(f.map (Int.castRingHom ℝ)).coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.map (Int.castRingHom ℝ)).coeff i * x ^ i| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro i hi
        rw [Polynomial.mem_support_iff, Polynomial.coeff_map, Int.coe_castRingHom] at hi
        rw [Polynomial.mem_support_iff]
        exact fun h0 ↦ hi (by simp [h0])
    _ = ∑ i ∈ f.support, |(f.coeff i : ℝ)| * |x| ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.coeff_map, Int.coe_castRingHom, abs_mul, abs_pow]
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (max 1 |x|) ^ f.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc
          |x| ^ i ≤ (max 1 |x|) ^ i := pow_le_pow_left₀ (abs_nonneg x) (le_max_right 1 |x|) i
          _ ≤ (max 1 |x|) ^ f.natDegree :=
            pow_le_pow_right₀ hx1 (Polynomial.le_natDegree_of_mem_supp i hi)
    _ = polyLength f * (max 1 |x|) ^ f.natDegree := by
        rw [← Finset.sum_mul, polyLength]

theorem mvPolyLength_nonneg {σ : Type*} (P : MvPolynomial σ ℤ) : 0 ≤ mvPolyLength P :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem mvPolyLength_zero {σ : Type*} : mvPolyLength (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvPolyLength]

theorem mvPolyLength_add_le {σ : Type*} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    mvPolyLength (P + Q) ≤ mvPolyLength P + mvPolyLength Q := by
  unfold mvPolyLength
  let S := P.support ∪ Q.support
  have hsub : (P + Q).support ⊆ S := MvPolynomial.support_add
  have hP : ∑ m ∈ P.support, |(P.coeff m : ℝ)| = ∑ m ∈ S, |(P.coeff m : ℝ)| := by
    refine Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp
  have hQ : ∑ m ∈ Q.support, |(Q.coeff m : ℝ)| = ∑ m ∈ S, |(Q.coeff m : ℝ)| := by
    refine Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp
  have hPQ : ∑ m ∈ (P + Q).support, |((P + Q).coeff m : ℝ)| ≤
      ∑ m ∈ S, |((P + Q).coeff m : ℝ)| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
  rw [hP, hQ, ← Finset.sum_add_distrib]
  refine hPQ.trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hc : (P + Q).coeff m = P.coeff m + Q.coeff m := by
    rw [AddMonoidAlgebra.coeff_add]
    rfl
  rw [hc, Int.cast_add]
  exact abs_add_le _ _

theorem abs_eval_le_mvPolyLength_mul_prod {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (x : Fin n → ℝ) :
    |MvPolynomial.eval x (P.map (Int.castRingHom ℝ))| ≤
      mvPolyLength P * ∏ i : Fin n, (max 1 |x i|) ^ (P.degreeOf i) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  calc
    |∑ d ∈ P.support, (Int.castRingHom ℝ) (P.coeff d) * ∏ i : Fin n, x i ^ d i|
      ≤ ∑ d ∈ P.support, |(Int.castRingHom ℝ) (P.coeff d) * ∏ i : Fin n, x i ^ d i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ P.support, |(P.coeff d : ℝ)| * ∏ i : Fin n, (max 1 |x i|) ^ (P.degreeOf i) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Int.coe_castRingHom, abs_mul, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
        rw [abs_pow]
        calc
          |x i| ^ d i ≤ (max 1 |x i|) ^ d i :=
            pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) _
          _ ≤ (max 1 |x i|) ^ (P.degreeOf i) :=
            pow_le_pow_right₀ (le_max_left 1 _) (MvPolynomial.le_degreeOf_of_mem_support i hd)
    _ = mvPolyLength P * ∏ i : Fin n, (max 1 |x i|) ^ (P.degreeOf i) := by
        rw [← Finset.sum_mul, mvPolyLength]

theorem ratHeight_pos (q : ℚ) : 1 ≤ ratHeight q :=
  le_trans q.pos (le_max_right _ _)

theorem natAbs_num_le_ratHeight (q : ℚ) : q.num.natAbs ≤ ratHeight q :=
  le_max_left _ _

theorem den_le_ratHeight (q : ℚ) : q.den ≤ ratHeight q :=
  le_max_right _ _

theorem abs_rat_le_ratHeight (q : ℚ) : |(q : ℝ)| ≤ (ratHeight q : ℝ) := by
  rw [Rat.cast_def, abs_div]
  have hden_abs : |(q.den : ℝ)| = (q.den : ℝ) := abs_of_pos (Nat.cast_pos.mpr q.pos)
  rw [hden_abs]
  have h1 : |(q.num : ℝ)| ≤ (ratHeight q : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast natAbs_num_le_ratHeight q
  have hden1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
  exact (div_le_self (abs_nonneg _) hden1).trans h1

/-! ### Part 2 — Archimedean Determinant Upper Bounds -/

private lemma abs_sign_smul_real (u : ℤˣ) (x : ℝ) : |u • x| = |x| := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Row `ℓ¹` determinant bound: `|det M| ≤ ∏ i, ∑ j, |M i j|` for any real square matrix. -/
theorem abs_det_le_prod_row_l1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∏ i : Fin n, ∑ j : Fin n, |M i j| := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |M i (σ i)| := by
        have h1 : ∀ σ : Equiv.Perm (Fin n),
            |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| =
              ∏ i : Fin n, |M (σ i) i| := fun σ ↦ by
          rw [abs_sign_smul_real, Finset.abs_prod]
        simp_rw [h1]
        refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
        change ∏ i : Fin n, |M (σ i) i| = ∏ i : Fin n, |M i (σ⁻¹ i)|
        exact Fintype.prod_equiv σ _ _ fun i ↦ by simp
    _ ≤ ∑ f : Fin n → Fin n, ∏ i : Fin n, |M i (f i)| := by
        have hinj : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ (σ : Fin n → Fin n)) :=
          DFunLike.coe_injective
        rw [← Finset.sum_image (f := fun f : Fin n → Fin n ↦ ∏ i : Fin n, |M i (f i)|)
          (g := fun σ : Equiv.Perm (Fin n) ↦ (σ : Fin n → Fin n))
          (fun _ _ _ _ h ↦ hinj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    _ = ∏ i : Fin n, ∑ j : Fin n, |M i j| := (Fintype.prod_sum fun i j ↦ |M i j|).symm

/-- Product-of-row-and-column-bounds determinant inequality (Leibniz bound):
if `|M i j| ≤ r i * c j` for all `i, j`, then `|det M| ≤ n! * (∏ i, r i) * (∏ j, c j)`. -/
theorem abs_det_le_factorial_mul_prod_bounds {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hM : ∀ i j, |M i j| ≤ r i * c j) :
    |M.det| ≤ (n.factorial : ℝ) * (∏ i : Fin n, r i) * (∏ j : Fin n, c j) := by
  have _ := hr
  have _ := hc
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (∏ i : Fin n, r i) * (∏ j : Fin n, c j) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_sign_smul_real, Finset.abs_prod]
        calc
          ∏ i : Fin n, |M (σ i) i| ≤ ∏ i : Fin n, (r (σ i) * c i) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hM (σ i) i
          _ = (∏ i : Fin n, r (σ i)) * (∏ i : Fin n, c i) := Finset.prod_mul_distrib
          _ = (∏ i : Fin n, r i) * (∏ j : Fin n, c j) := by
              rw [Fintype.prod_equiv σ _ _ fun _ ↦ rfl]
    _ = (n.factorial : ℝ) * (∏ i : Fin n, r i) * (∏ j : Fin n, c j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- Integer matrix specialization of `abs_det_le_factorial_mul_prod_bounds`. -/
theorem int_abs_det_le_factorial_mul_prod_bounds {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (r c : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hM : ∀ i j, |(M i j : ℝ)| ≤ r i * c j) :
    |(M.det : ℝ)| ≤ (n.factorial : ℝ) * (∏ i : Fin n, r i) * (∏ j : Fin n, c j) := by
  have hdet : (M.det : ℝ) = (M.map (Int.castRingHom ℝ)).det := by
    simpa using (Int.castRingHom ℝ).map_det M
  rw [hdet]
  exact abs_det_le_factorial_mul_prod_bounds (M.map (Int.castRingHom ℝ)) r c hr hc
    fun i j ↦ by simpa using hM i j

/-! ### Part 3 — Explicit Archimedean Liouville Lower Bounds -/

/-- Denominator clearing for an integer multivariate polynomial evaluated at rationals:
`(∏ i, (q i).den ^ (P.degreeOf i)) * P(q)` is an integer. -/
theorem exists_int_eq_denom_mul_mv_eval {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (q : Fin n → ℚ) :
    ∃ m : ℤ,
      ((∏ i : Fin n, (q i).den ^ (P.degreeOf i) : ℕ) : ℚ) *
        MvPolynomial.eval q (P.map (Int.castRingHom ℚ)) = (m : ℚ) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', Finset.mul_sum]
  have hterm : ∀ d ∈ P.support, ∃ m : ℤ,
      ((∏ i : Fin n, (q i).den ^ (P.degreeOf i) : ℕ) : ℚ) *
        ((Int.castRingHom ℚ) (P.coeff d) * ∏ i : Fin n, q i ^ d i) = (m : ℚ) := by
    intro d hd
    refine ⟨P.coeff d * ∏ i : Fin n,
      (q i).num ^ (d i) * ((q i).den : ℤ) ^ (P.degreeOf i - d i), ?_⟩
    rw [Nat.cast_prod, Int.coe_castRingHom, Int.cast_mul, Int.cast_prod]
    have hprod_cast :
        (∏ i : Fin n, (((q i).den ^ P.degreeOf i : ℕ) : ℚ)) =
          ∏ i : Fin n, ((q i).den : ℚ) ^ P.degreeOf i :=
      Finset.prod_congr rfl fun i _ ↦ Nat.cast_pow _ _
    rw [hprod_cast, ← mul_assoc, mul_comm (∏ i : Fin n, ((q i).den : ℚ) ^ P.degreeOf i),
      mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hle : d i ≤ P.degreeOf i := MvPolynomial.le_degreeOf_of_mem_support i hd
    have hsplit : ((q i).den : ℚ) ^ P.degreeOf i =
        ((q i).den : ℚ) ^ (P.degreeOf i - d i) * ((q i).den : ℚ) ^ d i := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hmul : ((q i).den : ℚ) ^ d i * q i ^ d i = ((q i).num : ℚ) ^ d i := by
      rw [← mul_pow, mul_comm, Rat.mul_den_eq_num]
    rw [hsplit, mul_assoc, hmul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast,
      mul_comm]
  choose mf hmf using hterm
  refine ⟨∑ d ∈ P.support.attach, mf d.1 d.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach P.support]
  exact Finset.sum_congr rfl fun d _ ↦ hmf d.1 d.2

/-- **Explicit Archimedean Liouville Lower Bound (multivariate)**:
if `P ∈ ℤ[X_0, ..., X_{n-1}]` does not vanish at `q : Fin n → ℚ`, then
`∏ i, (q i).den ^ (-deg_i P) ≤ |P(q)|`. -/
theorem liouville_mv_rat_eval_lower {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (q : Fin n → ℚ)
    (hne : MvPolynomial.eval q (P.map (Int.castRingHom ℚ)) ≠ 0) :
    (∏ i : Fin n, ((q i).den : ℝ) ^ (P.degreeOf i))⁻¹ ≤
      |(MvPolynomial.eval q (P.map (Int.castRingHom ℚ)) : ℝ)| := by
  obtain ⟨m, hm⟩ := exists_int_eq_denom_mul_mv_eval P q
  set D : ℕ := ∏ i : Fin n, (q i).den ^ (P.degreeOf i)
  have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ pow_pos (q i).pos _
  have hmne : m ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero] at hm
    rcases mul_eq_zero.mp hm with h1 | h2
    · exact (Nat.cast_ne_zero.mpr hDpos.ne') h1
    · exact hne h2
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hmne
    exact_mod_cast this
  have hreal : (D : ℝ) * (MvPolynomial.eval q (P.map (Int.castRingHom ℚ)) : ℝ) = (m : ℝ) := by
    exact_mod_cast hm
  have hDreal : (D : ℝ) = ∏ i : Fin n, ((q i).den : ℝ) ^ (P.degreeOf i) := by
    simp only [D, Nat.cast_prod, Nat.cast_pow]
  have hDpos_r : 0 < (D : ℝ) := Nat.cast_pos.mpr hDpos
  rw [← hDreal, inv_le_iff_one_le_mul₀ hDpos_r, mul_comm]
  calc
    (1 : ℝ) ≤ |(m : ℝ)| := hm1
    _ = |(D : ℝ) * (MvPolynomial.eval q (P.map (Int.castRingHom ℚ)) : ℝ)| := by rw [hreal]
    _ = (D : ℝ) * |(MvPolynomial.eval q (P.map (Int.castRingHom ℚ)) : ℝ)| := by
      rw [abs_mul, abs_of_pos hDpos_r]

/-- **Explicit Archimedean Liouville Lower Bound (univariate)**:
if `f ∈ ℤ[X]` does not vanish at `q : ℚ`, then `(q.den ^ f.natDegree)⁻¹ ≤ |f(q)|`. -/
theorem liouville_poly_rat_eval_lower (f : Polynomial ℤ) (q : ℚ)
    (hne : (f.map (Int.castRingHom ℚ)).eval q ≠ 0) :
    (((q.den : ℝ) ^ f.natDegree)⁻¹) ≤ |(((f.map (Int.castRingHom ℚ)).eval q : ℚ) : ℝ)| := by
  have hden_pos : 0 < q.den := q.pos
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  have hint : ∃ m : ℤ,
      ((q.den : ℚ) ^ f.natDegree) * (f.map (Int.castRingHom ℚ)).eval q = (m : ℚ) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine ⟨∑ i ∈ f.support, f.coeff i * q.num ^ i * (q.den : ℤ) ^ (f.natDegree - i), ?_⟩
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ f.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
    have hsplit : (q.den : ℚ) ^ f.natDegree =
        (q.den : ℚ) ^ (f.natDegree - i) * (q.den : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hmul : (q.den : ℚ) ^ i * q ^ i = (q.num : ℚ) ^ i := by
      rw [← mul_pow, mul_comm, Rat.mul_den_eq_num]
    rw [Int.coe_castRingHom, hsplit, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow,
      Int.cast_natCast]
    calc
      (q.den : ℚ) ^ (f.natDegree - i) * (q.den : ℚ) ^ i * ((f.coeff i : ℚ) * q ^ i)
        = (f.coeff i : ℚ) * ((q.den : ℚ) ^ i * q ^ i) * (q.den : ℚ) ^ (f.natDegree - i) := by ring
      _ = (f.coeff i : ℚ) * (q.num : ℚ) ^ i * (q.den : ℚ) ^ (f.natDegree - i) := by rw [hmul]
  obtain ⟨m, hm⟩ := hint
  have hmne : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    rcases mul_eq_zero.mp hm with h1 | h2
    · exact pow_ne_zero _ hden_ne h1
    · exact hne h2
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hmne
    exact_mod_cast this
  have hreal :
      ((q.den : ℝ) ^ f.natDegree) * (((f.map (Int.castRingHom ℚ)).eval q : ℚ) : ℝ) = (m : ℝ) := by
    exact_mod_cast hm
  have hDpos_r : (0 : ℝ) < (q.den : ℝ) ^ f.natDegree := pow_pos (Nat.cast_pos.mpr hden_pos) _
  rw [inv_le_iff_one_le_mul₀ hDpos_r, mul_comm]
  calc
    (1 : ℝ) ≤ |(m : ℝ)| := hm1
    _ = |((q.den : ℝ) ^ f.natDegree) * (((f.map (Int.castRingHom ℚ)).eval q : ℚ) : ℝ)| := by
      rw [hreal]
    _ = ((q.den : ℝ) ^ f.natDegree) * |(((f.map (Int.castRingHom ℚ)).eval q : ℚ) : ℝ)| := by
      rw [abs_mul, abs_of_pos hDpos_r]

/-! ### Part 4 — Explicit `p`-adic Liouville Lower Bounds -/

/-- **Fundamental `p`-adic Liouville Lower Bound (Product Formula on `ℤ`)**:
for any prime `p` and any nonzero integer `D ≠ 0`, `|D|⁻¹ ≤ ‖(D : ℚ_[p])‖`. -/
theorem padic_liouville_int_lower (p : ℕ) [hp : Fact p.Prime] {D : ℤ} (hD : D ≠ 0) :
    (|(D : ℝ)|)⁻¹ ≤ ‖(D : ℚ_[p])‖ := by
  have hDnat_ne : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hDnat_pos : 0 < D.natAbs := Nat.pos_of_ne_zero hDnat_ne
  have hnorm_eq : ‖(D : ℚ_[p])‖ = ((p : ℝ) ^ multiplicity p D.natAbs)⁻¹ := by
    rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hD),
      Padic.valuation_intCast, padicValInt, zpow_neg, zpow_natCast]
  have hdvd : p ^ multiplicity p D.natAbs ∣ D.natAbs := pow_multiplicity_dvd p D.natAbs
  have hle_nat : p ^ multiplicity p D.natAbs ≤ D.natAbs := Nat.le_of_dvd hDnat_pos hdvd
  have hle_real : (p : ℝ) ^ multiplicity p D.natAbs ≤ |(D : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hle_nat
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ multiplicity p D.natAbs :=
    pow_pos (Nat.cast_pos.mpr hp.out.pos) _
  rw [hnorm_eq]
  exact inv_anti₀ hpow_pos hle_real

/-- Logarithmic form of `padic_liouville_int_lower`:
for `D ≠ 0`, `v_p(D) ≤ log |D| / log p`. -/
theorem padic_valuation_int_le_log_div_log (p : ℕ) [hp : Fact p.Prime] {D : ℤ} (hD : D ≠ 0) :
    (((D : ℚ_[p]).valuation : ℝ)) ≤ Real.log |(D : ℝ)| / Real.log (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hDpos : 0 < |(D : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hD)
  have hliouv := padic_liouville_int_lower p hD
  rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hD)] at hliouv
  have hle : (p : ℝ) ^ ((D : ℚ_[p]).valuation) ≤ |(D : ℝ)| := by
    rw [zpow_neg] at hliouv
    have hpos : 0 < (p : ℝ) ^ ((D : ℚ_[p]).valuation) := zpow_pos (by positivity) _
    exact (inv_le_inv₀ hDpos hpos).mp hliouv
  rw [le_div_iff₀ hlogp]
  have hlog := Real.log_le_log (zpow_pos (by positivity) _) hle
  rwa [Real.log_zpow] at hlog

/-- Explicit `p`-adic Liouville lower bound for a nonzero difference of two rational powers
`(a₁ / c₁) ^ b₁ - (a₂ / c₂) ^ b₂` with `p ∤ c₁ c₂`. -/
theorem padic_liouville_pow_diff_lower (p : ℕ) [hp : Fact p.Prime]
    {a₁ c₁ a₂ c₂ b₁ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hpc₁ : ¬ (p ∣ c₁)) (hpc₂ : ¬ (p ∣ c₂))
    (hne : ((a₁ : ℚ) / c₁) ^ b₁ ≠ ((a₂ : ℚ) / c₂) ^ b₂) :
    (((max a₁ c₁ : ℝ) ^ b₁ * (max a₂ c₂ : ℝ) ^ b₂)⁻¹) ≤
      ‖((a₁ : ℚ_[p]) / c₁) ^ b₁ - ((a₂ : ℚ_[p]) / c₂) ^ b₂‖ := by
  set D : ℤ := (a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁
  have hc₁_q : (c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₁.ne'
  have hc₂_q : (c₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₂.ne'
  have hDne : D ≠ 0 := by
    intro h0
    apply hne
    have hq : ((a₁ : ℚ) ^ b₁ * (c₂ : ℚ) ^ b₂) = ((a₂ : ℚ) ^ b₂ * (c₁ : ℚ) ^ b₁) := by
      have : (D : ℚ) = 0 := by exact_mod_cast h0
      simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at this
      linarith
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hc₁_q) (pow_ne_zero _ hc₂_q)]
    exact hq
  have hc₁_p : (c₁ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hc₁.ne'
  have hc₂_p : (c₂ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hc₂.ne'
  have hnorm_c₁ : ‖(c₁ : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpc₁)
  have hnorm_c₂ : ‖(c₂ : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpc₂)
  have hnorm_diff :
      ‖((a₁ : ℚ_[p]) / c₁) ^ b₁ - ((a₂ : ℚ_[p]) / c₂) ^ b₂‖ = ‖(D : ℚ_[p])‖ := by
    have heq : ((a₁ : ℚ_[p]) / c₁) ^ b₁ - ((a₂ : ℚ_[p]) / c₂) ^ b₂ =
        (D : ℚ_[p]) / ((c₁ : ℚ_[p]) ^ b₁ * (c₂ : ℚ_[p]) ^ b₂) := by
      simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [div_pow, div_pow, div_sub_div _ _ (pow_ne_zero _ hc₁_p) (pow_ne_zero _ hc₂_p)]
      ring
    rw [heq, norm_div, norm_mul, norm_pow, norm_pow, hnorm_c₁, hnorm_c₂, one_pow, one_pow,
      mul_one, div_one]
  rw [hnorm_diff]
  refine le_trans ?_ (padic_liouville_int_lower p hDne)
  have hpos1 : (0 : ℝ) < (a₁ : ℝ) ^ b₁ * (c₂ : ℝ) ^ b₂ := by positivity
  have hpos2 : (0 : ℝ) < (a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁ := by positivity
  have hle1 : (a₁ : ℝ) ^ b₁ * (c₂ : ℝ) ^ b₂ ≤ (max a₁ c₁ : ℝ) ^ b₁ * (max a₂ c₂ : ℝ) ^ b₂ := by
    gcongr
    · exact_mod_cast le_max_left a₁ c₁
    · exact_mod_cast le_max_right a₂ c₂
  have hle2 : (a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁ ≤ (max a₁ c₁ : ℝ) ^ b₁ * (max a₂ c₂ : ℝ) ^ b₂ := by
    rw [mul_comm ((max a₁ c₁ : ℝ) ^ b₁)]
    gcongr
    · exact_mod_cast le_max_left a₂ c₂
    · exact_mod_cast le_max_right a₁ c₁
  have hDabs : |(D : ℝ)| ≤ (max a₁ c₁ : ℝ) ^ b₁ * (max a₂ c₂ : ℝ) ^ b₂ := by
    have hDeq : (D : ℝ) = (a₁ : ℝ) ^ b₁ * (c₂ : ℝ) ^ b₂ - (a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁ := by
      simp [D]
    rw [hDeq, abs_le]
    constructor <;> linarith
  exact inv_anti₀ (abs_pos.mpr (Int.cast_ne_zero.mpr hDne)) hDabs

end Strategy.Proofs.LinearForms2Log
