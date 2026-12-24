module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-adic Gauss Norm, Gauss's Lemma, Derivative/Taylor Bounds, and Ultrametric Determinants

Pure Mathlib `v4.37.0` development of the `p`-adic Gauss norm on `Polynomial ℚ_[p]` and
`MvPolynomial σ ℚ_[p]`:
- `gaussNorm p f` (`sup_i ‖f.coeff i‖_p`), ultrametric triangle inequality, submultiplicativity,
  and **Gauss's Lemma** (`gaussNorm_mul : gaussNorm p (f * g) = gaussNorm p f * gaussNorm p g`).
- Evaluation bounds (`norm_eval_le_gaussNorm`, `norm_eval_le_gaussNorm_mul_pow`).
- Formal derivative and Taylor/Hasse derivative bounds (`gaussNorm_iterate_derivative_le`,
  `norm_iterate_derivative_eval_le`, `norm_eval_hasseDeriv_le_gaussNorm`,
  `gaussNorm_taylor_le`).
- Multivariate Gauss norm (`mvGaussNorm`) with ultrametric triangle inequality,
  submultiplicativity, and evaluation bound on the closed unit polydisc.
- Ultrametric determinant inequalities (`padic_norm_det_le_prod_row_bound`,
  `padic_norm_det_le_one`, `padic_norm_det_sub_le`).

Zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance` (`IMP-06`).
-/

public section

namespace Strategy.Proofs.LinearForms2Log

open Finset BigOperators

/-! ### Part 1 — Ultrametric Sum Helpers on `ℚ_[p]` -/

theorem padic_norm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ_[p]) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

theorem padic_norm_sum_lt {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ_[p]) {r : ℝ} (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-! ### Part 2 — Univariate `p`-adic Gauss Norm and Gauss's Lemma -/

/-- The `p`-adic Gauss norm of a univariate polynomial over `ℚ_[p]`:
`max_{i} ‖f.coeff i‖_p`. -/
@[expose] noncomputable def gaussNorm (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p]) : ℝ :=
  ((f.support.sup fun i ↦ ‖f.coeff i‖₊ : NNReal) : ℝ)

theorem gaussNorm_nonneg (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p]) :
    0 ≤ gaussNorm p f :=
  NNReal.coe_nonneg _

@[simp]
theorem gaussNorm_zero (p : ℕ) [Fact p.Prime] : gaussNorm p 0 = 0 := by
  simp [gaussNorm]

theorem norm_coeff_le_gaussNorm (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p]) (i : ℕ) :
    ‖f.coeff i‖ ≤ gaussNorm p f := by
  by_cases hi : i ∈ f.support
  · exact_mod_cast Finset.le_sup (f := fun j ↦ ‖f.coeff j‖₊) hi
  · rw [Polynomial.notMem_support_iff.mp hi, norm_zero]
    exact gaussNorm_nonneg p f

theorem gaussNorm_le_iff (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p]) {r : ℝ} (hr : 0 ≤ r) :
    gaussNorm p f ≤ r ↔ ∀ i : ℕ, ‖f.coeff i‖ ≤ r := by
  constructor
  · intro h i
    exact (norm_coeff_le_gaussNorm p f i).trans h
  · intro h
    unfold gaussNorm
    have hr_nn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr
    rw [← hr_nn]
    exact_mod_cast Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe, hr_nn]
      exact h i

theorem gaussNorm_eq_zero_iff (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p]) :
    gaussNorm p f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext i
    have hi : ‖f.coeff i‖ ≤ 0 := h ▸ norm_coeff_le_gaussNorm p f i
    exact norm_le_zero_iff.mp hi
  · rintro rfl
    exact gaussNorm_zero p

theorem gaussNorm_pos_of_ne_zero (p : ℕ) [Fact p.Prime] {f : Polynomial ℚ_[p]} (hf : f ≠ 0) :
    0 < gaussNorm p f :=
  lt_of_le_of_ne (gaussNorm_nonneg p f) (Ne.symm fun h ↦ hf ((gaussNorm_eq_zero_iff p f).mp h))

theorem gaussNorm_neg (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p]) :
    gaussNorm p (-f) = gaussNorm p f := by
  apply le_antisymm
  · rw [gaussNorm_le_iff p (-f) (gaussNorm_nonneg p f)]
    intro i
    rw [Polynomial.coeff_neg, norm_neg]
    exact norm_coeff_le_gaussNorm p f i
  · rw [gaussNorm_le_iff p f (gaussNorm_nonneg p (-f))]
    intro i
    simpa [Polynomial.coeff_neg, norm_neg] using norm_coeff_le_gaussNorm p (-f) i

theorem gaussNorm_add_le_max (p : ℕ) [Fact p.Prime] (f g : Polynomial ℚ_[p]) :
    gaussNorm p (f + g) ≤ max (gaussNorm p f) (gaussNorm p g) := by
  rw [gaussNorm_le_iff p (f + g) (le_max_of_le_left (gaussNorm_nonneg p f))]
  intro i
  rw [Polynomial.coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_coeff_le_gaussNorm p f i) (norm_coeff_le_gaussNorm p g i))

theorem gaussNorm_smul (p : ℕ) [Fact p.Prime] (c : ℚ_[p]) (f : Polynomial ℚ_[p]) :
    gaussNorm p (c • f) = ‖c‖ * gaussNorm p f := by
  apply le_antisymm
  · rw [gaussNorm_le_iff p (c • f) (mul_nonneg (norm_nonneg c) (gaussNorm_nonneg p f))]
    intro i
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_le_gaussNorm p f i) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos, gaussNorm_le_iff p f (div_nonneg (gaussNorm_nonneg p _) hcpos.le)]
      intro i
      rw [le_div_iff₀' hcpos, ← norm_mul]
      simpa [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using norm_coeff_le_gaussNorm p (c • f) i

theorem gaussNorm_C (p : ℕ) [Fact p.Prime] (c : ℚ_[p]) :
    gaussNorm p (Polynomial.C c) = ‖c‖ := by
  apply le_antisymm
  · rw [gaussNorm_le_iff p (Polynomial.C c) (norm_nonneg c)]
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · simp [Polynomial.coeff_C, hi]
  · simpa using norm_coeff_le_gaussNorm p (Polynomial.C c) 0

theorem gaussNorm_X (p : ℕ) [Fact p.Prime] : gaussNorm p (Polynomial.X : Polynomial ℚ_[p]) = 1 := by
  apply le_antisymm
  · rw [gaussNorm_le_iff p Polynomial.X zero_le_one]
    intro i
    by_cases hi : i = 1
    · simp [hi]
    · simp [Polynomial.coeff_X, hi]
  · simpa using norm_coeff_le_gaussNorm p Polynomial.X 1

/-- Submultiplicativity of the `p`-adic Gauss norm. -/
theorem gaussNorm_mul_le (p : ℕ) [Fact p.Prime] (f g : Polynomial ℚ_[p]) :
    gaussNorm p (f * g) ≤ gaussNorm p f * gaussNorm p g := by
  rw [gaussNorm_le_iff p (f * g) (mul_nonneg (gaussNorm_nonneg p f) (gaussNorm_nonneg p g))]
  intro n
  rw [Polynomial.coeff_mul]
  refine padic_norm_sum_le _ _ (mul_nonneg (gaussNorm_nonneg p f) (gaussNorm_nonneg p g)) ?_
  intro x _
  rw [norm_mul]
  exact mul_le_mul (norm_coeff_le_gaussNorm p f x.1) (norm_coeff_le_gaussNorm p g x.2)
    (norm_nonneg _) (gaussNorm_nonneg p f)

/-- Helper: every nonzero polynomial over `ℚ_[p]` attains its Gauss norm at a least index `i₀`. -/
private theorem exists_min_index_attaining_gaussNorm (p : ℕ) [Fact p.Prime]
    {f : Polynomial ℚ_[p]} (hf : f ≠ 0) :
    ∃ i₀ : ℕ, ‖f.coeff i₀‖ = gaussNorm p f ∧ ∀ i < i₀, ‖f.coeff i‖ < gaussNorm p f := by
  have hne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup f.support hne (fun i ↦ ‖f.coeff i‖₊)
  have hex : ∃ i : ℕ, ‖f.coeff i‖ = gaussNorm p f := by
    refine ⟨j, ?_⟩
    unfold gaussNorm
    rw [← coe_nnNorm]
    exact congrArg ((↑) : NNReal → ℝ) hj.symm
  classical
  let i₀ := Nat.find hex
  refine ⟨i₀, Nat.find_spec hex, fun i hi ↦ ?_⟩
  have hne_i : ‖f.coeff i‖ ≠ gaussNorm p f := Nat.find_min hex hi
  exact lt_of_le_of_ne (norm_coeff_le_gaussNorm p f i) hne_i

/-- **Gauss's Lemma on `Polynomial ℚ_[p]`**: the `p`-adic Gauss norm is strictly multiplicative. -/
theorem gaussNorm_mul (p : ℕ) [Fact p.Prime] (f g : Polynomial ℚ_[p]) :
    gaussNorm p (f * g) = gaussNorm p f * gaussNorm p g := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  apply le_antisymm (gaussNorm_mul_le p f g)
  obtain ⟨i₀, hi₀_eq, hi₀_min⟩ := exists_min_index_attaining_gaussNorm p hf
  obtain ⟨j₀, hj₀_eq, hj₀_min⟩ := exists_min_index_attaining_gaussNorm p hg
  have hfpos : 0 < gaussNorm p f := gaussNorm_pos_of_ne_zero p hf
  have hgpos : 0 < gaussNorm p g := gaussNorm_pos_of_ne_zero p hg
  have hprod_pos : 0 < gaussNorm p f * gaussNorm p g := mul_pos hfpos hgpos
  have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) :=
    Finset.mem_antidiagonal.mpr rfl
  have hsplit : (f * g).coeff (i₀ + j₀) =
      f.coeff i₀ * g.coeff j₀ +
        ∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), f.coeff x.1 * g.coeff x.2 := by
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hmain : ‖f.coeff i₀ * g.coeff j₀‖ = gaussNorm p f * gaussNorm p g := by
    rw [norm_mul, hi₀_eq, hj₀_eq]
  have hrest :
      ‖∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), f.coeff x.1 * g.coeff x.2‖ <
        gaussNorm p f * gaussNorm p g := by
    refine padic_norm_sum_lt _ _ hprod_pos fun x hx ↦ ?_
    obtain ⟨hne_pair, hsum⟩ := Finset.mem_erase.mp hx
    have hadd : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hsum
    rw [norm_mul]
    by_cases hlt1 : x.1 < i₀
    · calc
        ‖f.coeff x.1‖ * ‖g.coeff x.2‖ ≤ ‖f.coeff x.1‖ * gaussNorm p g :=
          mul_le_mul_of_nonneg_left (norm_coeff_le_gaussNorm p g x.2) (norm_nonneg _)
        _ < gaussNorm p f * gaussNorm p g :=
          mul_lt_mul_of_pos_right (hi₀_min x.1 hlt1) hgpos
    · have hlt2 : x.2 < j₀ := by
        rcases x with ⟨a, b⟩
        have hab : ¬ (a = i₀ ∧ b = j₀) := by simpa using hne_pair
        omega
      calc
        ‖f.coeff x.1‖ * ‖g.coeff x.2‖ ≤ gaussNorm p f * ‖g.coeff x.2‖ :=
          mul_le_mul_of_nonneg_right (norm_coeff_le_gaussNorm p f x.1) (norm_nonneg _)
        _ < gaussNorm p f * gaussNorm p g :=
          mul_lt_mul_of_pos_left (hj₀_min x.2 hlt2) hfpos
  have hcoeff_eq : ‖(f * g).coeff (i₀ + j₀)‖ = gaussNorm p f * gaussNorm p g := by
    rw [hsplit]
    have hlt' : ‖∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
        f.coeff x.1 * g.coeff x.2‖ < ‖f.coeff i₀ * g.coeff j₀‖ := by
      rwa [hmain]
    have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt'.ne'
    rw [hmax, max_eq_left hlt'.le, hmain]
  rw [← hcoeff_eq]
  exact norm_coeff_le_gaussNorm p (f * g) (i₀ + j₀)

/-! ### Part 3 — Evaluation, Formal Derivative, and Taylor Coefficient Bounds -/

/-- Ultrametric evaluation bound on the closed unit disc: `‖x‖ ≤ 1 → ‖f.eval x‖ ≤ gaussNorm p f`. -/
theorem norm_eval_le_gaussNorm (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p])
    {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    ‖f.eval x‖ ≤ gaussNorm p f := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine padic_norm_sum_le _ _ (gaussNorm_nonneg p f) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  have hxpow : ‖x‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  exact (mul_le_mul_of_nonneg_left hxpow (norm_nonneg _)).trans
    (by rw [mul_one]; exact norm_coeff_le_gaussNorm p f i)

/-- Ultrametric evaluation bound on a closed disc of radius `r ≥ 1`. -/
theorem norm_eval_le_gaussNorm_mul_pow (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p])
    {x : ℚ_[p]} {r : ℝ} (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) :
    ‖f.eval x‖ ≤ gaussNorm p f * r ^ f.natDegree := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine padic_norm_sum_le _ _ (mul_nonneg (gaussNorm_nonneg p f) (pow_nonneg hr0 _)) fun i hi ↦ ?_
  rw [norm_mul, norm_pow]
  have hdeg : i ≤ f.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have hxpow : ‖x‖ ^ i ≤ r ^ f.natDegree :=
    (pow_le_pow_left₀ (norm_nonneg x) hx i).trans (pow_le_pow_right₀ hr hdeg)
  exact mul_le_mul (norm_coeff_le_gaussNorm p f i) hxpow (pow_nonneg (norm_nonneg x) _)
    (gaussNorm_nonneg p f)

/-- Gauss norm of the first formal derivative is bounded by the Gauss norm of `f`. -/
theorem gaussNorm_derivative_le (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p]) :
    gaussNorm p f.derivative ≤ gaussNorm p f := by
  rw [gaussNorm_le_iff p f.derivative (gaussNorm_nonneg p f)]
  intro i
  rw [Polynomial.coeff_derivative, norm_mul]
  have hnat : ‖((i : ℚ_[p]) + 1)‖ ≤ 1 := by
    rw [← Nat.cast_add_one]
    exact IsUltrametricDist.norm_natCast_le_one ℚ_[p] (i + 1)
  calc
    ‖f.coeff (i + 1)‖ * ‖((i : ℚ_[p]) + 1)‖ ≤ ‖f.coeff (i + 1)‖ * 1 :=
      mul_le_mul_of_nonneg_left hnat (norm_nonneg _)
    _ = ‖f.coeff (i + 1)‖ := mul_one _
    _ ≤ gaussNorm p f := norm_coeff_le_gaussNorm p f (i + 1)

/-- Gauss norm of the `k`-th Hasse derivative is bounded by `gaussNorm p f`. -/
theorem gaussNorm_hasseDeriv_le (p : ℕ) [Fact p.Prime] (k : ℕ) (f : Polynomial ℚ_[p]) :
    gaussNorm p (Polynomial.hasseDeriv k f) ≤ gaussNorm p f := by
  rw [gaussNorm_le_iff p (Polynomial.hasseDeriv k f) (gaussNorm_nonneg p f)]
  intro i
  rw [Polynomial.hasseDeriv_coeff, norm_mul]
  have hch : ‖(((i + k).choose k : ℕ) : ℚ_[p])‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
  calc
    ‖(((i + k).choose k : ℕ) : ℚ_[p])‖ * ‖f.coeff (i + k)‖ ≤ 1 * ‖f.coeff (i + k)‖ :=
      mul_le_mul_of_nonneg_right hch (norm_nonneg _)
    _ = ‖f.coeff (i + k)‖ := one_mul _
    _ ≤ gaussNorm p f := norm_coeff_le_gaussNorm p f (i + k)

/-- Gauss norm of the `k`-th formal derivative satisfies
`gaussNorm p (derivative^[k] f) ≤ ‖k!‖_p * gaussNorm p f`. -/
theorem gaussNorm_iterate_derivative_le (p : ℕ) [Fact p.Prime] (k : ℕ) (f : Polynomial ℚ_[p]) :
    gaussNorm p (Polynomial.derivative^[k] f) ≤ ‖(k.factorial : ℚ_[p])‖ * gaussNorm p f := by
  have heq : Polynomial.derivative^[k] f = (k.factorial : ℚ_[p]) • Polynomial.hasseDeriv k f := by
    rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
  rw [heq, gaussNorm_smul]
  exact mul_le_mul_of_nonneg_left (gaussNorm_hasseDeriv_le p k f) (norm_nonneg _)

/-- Evaluation bound on the `k`-th formal derivative at a `p`-adic integer point `‖x‖ ≤ 1`. -/
theorem norm_iterate_derivative_eval_le (p : ℕ) [Fact p.Prime] (k : ℕ) (f : Polynomial ℚ_[p])
    {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    ‖(Polynomial.derivative^[k] f).eval x‖ ≤ ‖(k.factorial : ℚ_[p])‖ * gaussNorm p f :=
  (norm_eval_le_gaussNorm p (Polynomial.derivative^[k] f) hx).trans
    (gaussNorm_iterate_derivative_le p k f)

/-- Taylor coefficients at any `p`-adic integer point `‖x₀‖ ≤ 1` have norm bounded by `gaussNorm p f`. -/
theorem norm_eval_hasseDeriv_le_gaussNorm (p : ℕ) [Fact p.Prime] (k : ℕ) (f : Polynomial ℚ_[p])
    {x₀ : ℚ_[p]} (hx₀ : ‖x₀‖ ≤ 1) :
    ‖(Polynomial.hasseDeriv k f).eval x₀‖ ≤ gaussNorm p f :=
  (norm_eval_le_gaussNorm p (Polynomial.hasseDeriv k f) hx₀).trans
    (gaussNorm_hasseDeriv_le p k f)

/-- Taylor shift at a `p`-adic integer point does not increase the Gauss norm. -/
theorem gaussNorm_taylor_le (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p])
    {x₀ : ℚ_[p]} (hx₀ : ‖x₀‖ ≤ 1) :
    gaussNorm p (Polynomial.taylor x₀ f) ≤ gaussNorm p f := by
  rw [gaussNorm_le_iff p (Polynomial.taylor x₀ f) (gaussNorm_nonneg p f)]
  intro k
  rw [Polynomial.taylor_coeff]
  exact norm_eval_hasseDeriv_le_gaussNorm p k f hx₀

/-! ### Part 4 — Multivariate `p`-adic Gauss Norm -/

/-- The `p`-adic Gauss norm of a multivariate polynomial over `ℚ_[p]`. -/
@[expose] noncomputable def mvGaussNorm {σ : Type*} (p : ℕ) [Fact p.Prime]
    (P : MvPolynomial σ ℚ_[p]) : ℝ :=
  ((P.support.sup fun m ↦ ‖P.coeff m‖₊ : NNReal) : ℝ)

theorem mvGaussNorm_nonneg {σ : Type*} (p : ℕ) [Fact p.Prime] (P : MvPolynomial σ ℚ_[p]) :
    0 ≤ mvGaussNorm p P :=
  NNReal.coe_nonneg _

@[simp]
theorem mvGaussNorm_zero {σ : Type*} (p : ℕ) [Fact p.Prime] :
    mvGaussNorm p (0 : MvPolynomial σ ℚ_[p]) = 0 := by
  simp [mvGaussNorm]

theorem norm_mvCoeff_le_mvGaussNorm {σ : Type*} (p : ℕ) [Fact p.Prime]
    (P : MvPolynomial σ ℚ_[p]) (m : σ →₀ ℕ) :
    ‖P.coeff m‖ ≤ mvGaussNorm p P := by
  by_cases hm : m ∈ P.support
  · exact_mod_cast Finset.le_sup (f := fun d ↦ ‖P.coeff d‖₊) hm
  · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
    exact mvGaussNorm_nonneg p P

theorem mvGaussNorm_le_iff {σ : Type*} (p : ℕ) [Fact p.Prime]
    (P : MvPolynomial σ ℚ_[p]) {r : ℝ} (hr : 0 ≤ r) :
    mvGaussNorm p P ≤ r ↔ ∀ m : σ →₀ ℕ, ‖P.coeff m‖ ≤ r := by
  constructor
  · intro h m
    exact (norm_mvCoeff_le_mvGaussNorm p P m).trans h
  · intro h
    unfold mvGaussNorm
    have hr_nn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr
    rw [← hr_nn]
    exact_mod_cast Finset.sup_le fun m _ ↦ by
      rw [← NNReal.coe_le_coe, hr_nn]
      exact h m

theorem mvGaussNorm_add_le_max {σ : Type*} (p : ℕ) [Fact p.Prime]
    (P Q : MvPolynomial σ ℚ_[p]) :
    mvGaussNorm p (P + Q) ≤ max (mvGaussNorm p P) (mvGaussNorm p Q) := by
  rw [mvGaussNorm_le_iff p (P + Q) (le_max_of_le_left (mvGaussNorm_nonneg p P))]
  intro m
  have hc : (P + Q).coeff m = P.coeff m + Q.coeff m := by
    rw [AddMonoidAlgebra.coeff_add]
    rfl
  rw [hc]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_mvCoeff_le_mvGaussNorm p P m) (norm_mvCoeff_le_mvGaussNorm p Q m))

theorem mvGaussNorm_mul_le {σ : Type*} (p : ℕ) [Fact p.Prime]
    (P Q : MvPolynomial σ ℚ_[p]) :
    mvGaussNorm p (P * Q) ≤ mvGaussNorm p P * mvGaussNorm p Q := by
  classical
  rw [mvGaussNorm_le_iff p (P * Q) (mul_nonneg (mvGaussNorm_nonneg p P) (mvGaussNorm_nonneg p Q))]
  intro m
  rw [MvPolynomial.coeff_mul]
  refine padic_norm_sum_le _ _ (mul_nonneg (mvGaussNorm_nonneg p P) (mvGaussNorm_nonneg p Q)) ?_
  intro x _
  rw [norm_mul]
  exact mul_le_mul (norm_mvCoeff_le_mvGaussNorm p P x.1) (norm_mvCoeff_le_mvGaussNorm p Q x.2)
    (norm_nonneg _) (mvGaussNorm_nonneg p P)

theorem norm_mvEval_le_mvGaussNorm {σ : Type*} (p : ℕ) [Fact p.Prime]
    (P : MvPolynomial σ ℚ_[p]) {x : σ → ℚ_[p]} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖MvPolynomial.eval x P‖ ≤ mvGaussNorm p P := by
  rw [MvPolynomial.eval_eq]
  refine padic_norm_sum_le _ _ (mvGaussNorm_nonneg p P) fun d _ ↦ ?_
  rw [norm_mul, norm_prod]
  have hprod : ∏ i ∈ d.support, ‖x i ^ d i‖ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx i)
  calc
    ‖P.coeff d‖ * ∏ i ∈ d.support, ‖x i ^ d i‖ ≤ ‖P.coeff d‖ * 1 :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖P.coeff d‖ := mul_one _
    _ ≤ mvGaussNorm p P := norm_mvCoeff_le_mvGaussNorm p P d

/-! ### Part 5 — Ultrametric Determinant Inequalities on `ℚ_[p]` -/

private lemma padic_norm_sign_smul {p : ℕ} [Fact p.Prime] (u : ℤˣ) (x : ℚ_[p]) :
    ‖u • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Ultrametric determinant bound: if `‖M i j‖_p ≤ r i` for all `i, j`, then
`‖det M‖_p ≤ ∏ i, r i` (no `n!` factor!). -/
theorem padic_norm_det_le_prod_row_bound {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℚ_[p]) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hM : ∀ i j, ‖M i j‖ ≤ r i) :
    ‖M.det‖ ≤ ∏ i : Fin n, r i := by
  rw [Matrix.det_apply]
  refine padic_norm_sum_le _ _ (Finset.prod_nonneg fun i _ ↦ hr i) fun σ _ ↦ ?_
  rw [padic_norm_sign_smul, norm_prod]
  calc
    ∏ i : Fin n, ‖M (σ i) i‖ ≤ ∏ i : Fin n, r (σ i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hM (σ i) i
    _ = ∏ i : Fin n, r i := Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- If every entry of `M : Matrix (Fin n) (Fin n) ℚ_[p]` is a `p`-adic integer (`‖M i j‖ ≤ 1`),
then `‖M.det‖ ≤ 1`. -/
theorem padic_norm_det_le_one {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℚ_[p]) (hM : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ ≤ 1 := by
  simpa using padic_norm_det_le_prod_row_bound M (fun _ ↦ 1) (fun _ ↦ zero_le_one) hM

/-- Telescoping bound on the `p`-adic norm of a difference of products of `p`-adic integers. -/
private theorem padic_norm_prod_sub_prod_le {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (a b : ι → ℚ_[p]) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1)
    (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ ε) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_prod]
      have hpa : ∏ i ∈ s, ‖a i‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      exact (mul_le_mul_of_nonneg_left hpa (norm_nonneg _)).trans
        (by rw [mul_one]; exact hab x (Finset.mem_insert_self x s))
    · rw [norm_mul]
      have hih : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ε :=
        ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hab i (Finset.mem_insert_of_mem hi))
      have hbx : ‖b x‖ ≤ 1 := hb x (Finset.mem_insert_self x s)
      exact (mul_le_mul hbx hih (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

/-- Ultrametric Lipschitz bound on `Matrix.det` on the unit ball:
if `‖A i j‖ ≤ 1`, `‖B i j‖ ≤ 1`, and `‖A i j - B i j‖ ≤ ε`, then `‖det A - det B‖ ≤ ε`. -/
theorem padic_norm_det_sub_le {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℚ_[p]) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ‖A.det - B.det‖ ≤ ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine padic_norm_sum_le _ _ hε fun σ _ ↦ ?_
  rw [← smul_sub, padic_norm_sign_smul]
  exact padic_norm_prod_sub_prod_le Finset.univ (fun i ↦ A (σ i) i) (fun i ↦ B (σ i) i) hε
    (fun i _ ↦ hA (σ i) i) (fun i _ ↦ hB (σ i) i) (fun i _ ↦ hAB (σ i) i)

end Strategy.Proofs.LinearForms2Log
