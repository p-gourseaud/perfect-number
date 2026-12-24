module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Strategy.Proofs.LinearForms2Log.AlgHeight
public import Strategy.Proofs.LinearForms2Log.ZeroEstimate
public import Strategy.Proofs.LinearForms2Log.TwistedLattice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Explicit Archimedean / Complex 2-Logarithm Lower Bound (`ComplexTwoLog`)

100% unconditional, explicit Archimedean (complex) lower bound for linear forms in two
logarithms of positive rationals, reusing our algebraic `AlgHeight`, `ZeroEstimate`, and
`TwistedLattice` infrastructure — with **zero** Cauchy integral formula and **zero** Schwarz
lemma!

## Architecture
1. `complex_abs_det_le_factorial_mul_prod_bounds`: complex Leibniz bound
   `‖M.det‖ ≤ N! * (∏ i, r i) * (∏ j, c j)`.
2. `complex_interpolation_det_upper`: power-series interpolation determinant upper bound via
   `det_row_fintype_sum`, `twisted_lattice_covolume_shift`, `Real.sum_le_exp_of_nonneg`,
   `NormedSpace.expSeries_div_hasSum_exp`, and `le_of_tendsto`.
3. `archU`, `archV`, `archL`, `archN`: explicit Laurent-type Archimedean parameters.
4. `real_two_log_indep_coprime_lower` and **`real_two_log_lower_explicit`**: for ALL positive
   `a₁, c₁, a₂, c₂, b₁, b₂` with `(a₁ / c₁)^b₁ ≠ (a₂ / c₂)^b₂`,
   `3 ^ (-(2 * archN (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ)) ≤ |b₁ * log (a₁/c₁) - b₂ * log (a₂/c₂)|`.
5. `pow_diff_archimedean_lower_explicit`: explicit multiplicative lower bound on
   `|a₁^b₁ c₂^b₂ - a₂^b₂ c₁^b₁|`.
6. `le_of_le_add_mul_log_sq`, **`max_le_of_pow_sub_pow_eq_unconditional`**,
   **`finite_setOf_pow_sub_pow_eq_unconditional`**, and
   **`opn_two_prime_smooth_component_bound_unconditional`** (unconditional Pillai finiteness
   and 2-prime-smooth OPN component bound, ZERO Baker hypothesis!).

Zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance` (`IMP-06`).
-/

public section

namespace Strategy.Proofs.LinearForms2Log

open ArithmeticFunction Finset BigOperators Filter Topology
open scoped sigma

/-! ### Part 0 — Private Arithmetic & Elementary Real Helpers -/

private lemma norm_sign_smul_complex (u : ℤˣ) (x : ℂ) : ‖u • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem two_mul_sum_rowK_cplx (K L : ℕ) :
    2 * ∑ i : Fin (K * L), rowK (K := K) (L := L) i = K * L * (K - 1) := by
  have hsum : ∑ i : Fin (K * L), rowK (K := K) (L := L) i =
      ∑ p : Fin K × Fin L, p.1.1 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun n ↦ n) K]
  have hgauss : ∀ m : ℕ, 2 * ∑ n ∈ Finset.range m, n = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases k with
      | zero => simp
      | succ k' => simp only [Nat.add_sub_cancel]; ring
  calc
    2 * (L * ∑ n ∈ Finset.range K, n) = (2 * ∑ n ∈ Finset.range K, n) * L := by ring
    _ = K * (K - 1) * L := by rw [hgauss K]
    _ = K * L * (K - 1) := by ring

private theorem two_dvd_mul_pred_cplx (L : ℕ) : 2 ∣ L * (L - 1) := by
  cases L with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * m, by ring⟩
    · exact ⟨(m + 1) * (2 * m + 1), by ring⟩

private theorem one_lt_log_three_cplx : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at hlog

private theorem log_three_lt_two_cplx : Real.log 3 < 2 := by
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : (3 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlog := Real.log_lt_log (by norm_num) h3
  rwa [Real.log_exp] at hlog

private theorem half_lt_log_two_cplx : (1 / 2 : ℝ) < Real.log 2 := by
  have h : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem log_le_div_add_log_cplx {t C : ℝ} (ht : 0 < t) (hC : 0 < C) :
    Real.log t ≤ t / C + Real.log C := by
  have h1 : Real.log (t / C) ≤ t / C - 1 := Real.log_le_sub_one_of_pos (div_pos ht hC)
  rw [Real.log_div ht.ne' hC.ne'] at h1
  linarith

private theorem abs_log_div_le_log_max_cplx {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    |Real.log ((a : ℝ) / (c : ℝ))| ≤ Real.log ((max (max a c) 2 : ℕ) : ℝ) := by
  set M : ℕ := max (max a c) 2
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have ha_le : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left a c).trans (le_max_left _ 2)
  have hc_le : (c : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_right a c).trans (le_max_left _ 2)
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
  rcases le_total a c with hac | hca
  · have hdiv_le : (a : ℝ) / (c : ℝ) ≤ 1 := (div_le_one hc_pos).mpr (by exact_mod_cast hac)
    have hlog_nonpos : Real.log ((a : ℝ) / (c : ℝ)) ≤ 0 := Real.log_nonpos (by positivity) hdiv_le
    rw [abs_of_nonpos hlog_nonpos, ← Real.log_inv, inv_div]
    refine Real.log_le_log (by positivity) ?_
    exact (div_le_self hc_pos.le ha1).trans hc_le
  · have hdiv_ge : 1 ≤ (a : ℝ) / (c : ℝ) := (one_le_div hc_pos).mpr (by exact_mod_cast hca)
    have hlog_nonneg : 0 ≤ Real.log ((a : ℝ) / (c : ℝ)) := Real.log_nonneg hdiv_ge
    rw [abs_of_nonneg hlog_nonneg]
    refine Real.log_le_log (by positivity) ?_
    exact (div_le_self ha_pos.le hc1).trans ha_le

private theorem inv_max_le_abs_log_div_cplx {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hne : a ≠ c) :
    ((max a c : ℕ) : ℝ)⁻¹ ≤ |Real.log ((a : ℝ) / (c : ℝ))| := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmax : max a c = c := Nat.max_eq_right hlt.le
    rw [hmax]
    have h1 : Real.log ((a : ℝ) / (c : ℝ)) ≤ (a : ℝ) / (c : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha_pos hc_pos)
    have hdiff : (a : ℝ) / (c : ℝ) - 1 ≤ -(c : ℝ)⁻¹ := by
      have hca : (a : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hlt
      rw [div_sub_one hc_pos.ne', ← one_div, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hc_pos.le
    have hneg : Real.log ((a : ℝ) / (c : ℝ)) ≤ -(c : ℝ)⁻¹ := h1.trans hdiff
    have hneg0 : Real.log ((a : ℝ) / (c : ℝ)) ≤ 0 := hneg.trans (by linarith [inv_pos.mpr hc_pos])
    rw [abs_of_nonpos hneg0]
    linarith
  · have hmax : max a c = a := Nat.max_eq_left hgt.le
    rw [hmax]
    have h1 : Real.log ((c : ℝ) / (a : ℝ)) ≤ (c : ℝ) / (a : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hc_pos ha_pos)
    have hdiff : (c : ℝ) / (a : ℝ) - 1 ≤ -(a : ℝ)⁻¹ := by
      have hac : (c : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      rw [div_sub_one ha_pos.ne', ← one_div, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) ha_pos.le
    have hpos : (a : ℝ)⁻¹ ≤ Real.log ((a : ℝ) / (c : ℝ)) := by
      have hinv : Real.log ((a : ℝ) / (c : ℝ)) = -Real.log ((c : ℝ) / (a : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      linarith
    rw [abs_of_nonneg (le_trans (by positivity) hpos)]
    exact hpos

private theorem abs_exp_sub_one_le_two_mul_abs_cplx {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.exp y - 1| ≤ 2 * |y| := by
  rcases le_total 0 y with hnn | hnp
  · rw [abs_of_nonneg hnn] at hy ⊢
    have hsub : 0 ≤ Real.exp y - 1 := by linarith [Real.one_le_exp hnn]
    rw [abs_of_nonneg hsub]
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h1_pos : 0 < 1 - y := by linarith
    have hexp_le : Real.exp y ≤ (1 - y)⁻¹ := by
      rw [Real.exp_neg] at h1
      have hinv := inv_anti₀ h1_pos h1
      rwa [inv_inv] at hinv
    have hinv_le : (1 - y)⁻¹ ≤ 1 + 2 * y := by
      rw [inv_le_iff_one_le_mul₀' h1_pos]
      nlinarith
    linarith
  · rw [abs_of_nonpos hnp] at hy ⊢
    have hsub : Real.exp y - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.mpr hnp]
    rw [abs_of_nonpos hsub]
    have h1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    linarith

private theorem two_mul_lt_three_pow_cplx (N : ℕ) (hN : 1 ≤ N) : 2 * N < 3 ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ]
    omega

/-! ### Part 1 — Complex Leibniz Determinant Bound -/

/-- **Complex Leibniz Determinant Bound**:
if `‖M i j‖ ≤ r i * c j` for all `i, j : Fin N`, then
`‖M.det‖ ≤ N! * (∏ i, r i) * (∏ j, c j)`. -/
theorem complex_abs_det_le_factorial_mul_prod_bounds {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (r c : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hM : ∀ i j, ‖M i j‖ ≤ r i * c j) :
    ‖M.det‖ ≤ (N.factorial : ℝ) * (∏ i : Fin N, r i) * (∏ j : Fin N, c j) := by
  have _ := hr
  have _ := hc
  rw [Matrix.det_apply]
  calc
    ‖∑ τ : Equiv.Perm (Fin N), Equiv.Perm.sign τ • ∏ i : Fin N, M (τ i) i‖
      ≤ ∑ τ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign τ • ∏ i : Fin N, M (τ i) i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _τ : Equiv.Perm (Fin N), (∏ i : Fin N, r i) * (∏ j : Fin N, c j) := by
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        rw [norm_sign_smul_complex, norm_prod]
        calc
          ∏ i : Fin N, ‖M (τ i) i‖ ≤ ∏ i : Fin N, (r (τ i) * c i) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hM (τ i) i
          _ = (∏ i : Fin N, r (τ i)) * (∏ i : Fin N, c i) := Finset.prod_mul_distrib
          _ = (∏ i : Fin N, r i) * (∏ j : Fin N, c j) := by
              rw [Fintype.prod_equiv τ _ _ fun _ ↦ rfl]
    _ = (N.factorial : ℝ) * (∏ i : Fin N, r i) * (∏ j : Fin N, c j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-! ### Part 2 — Complex Power-Series Interpolation Determinant Upper Bound -/

/-- **Complex Power-Series Interpolation Determinant Upper Bound** (ZERO Cauchy integral,
ZERO Schwarz lemma!):
for `K, L ≥ 1`, `N = K * L`, `‖z j‖ ≤ Z` (`Z > 0`), `s j ≤ S` (`S ≥ 0`),
`L * ‖l₁‖ * Z ≤ X`, `L * ‖lam‖ * S ≤ Y`, and `1 < R`:
`‖det (z_j^(rowK i) * exp (rowL i * l₁ * z_j) * exp (-(rowL i * s_j * lam)))‖ ≤`
`N! * Z^(N*(K-1)/2) * exp (N * R * X + N * R^N * Y - N * (N - K) / 2 * log R)`. -/
theorem complex_interpolation_det_upper {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (z : Fin (K * L) → ℂ) {Z : ℝ} (hZ : 0 < Z) (hz : ∀ j, ‖z j‖ ≤ Z)
    (s : Fin (K * L) → ℕ) {S : ℝ} (hS : 0 ≤ S) (hs : ∀ j, (s j : ℝ) ≤ S)
    {l₁ lam : ℂ} {X Y R : ℝ}
    (hX : (L : ℝ) * ‖l₁‖ * Z ≤ X)
    (hY : (L : ℝ) * ‖lam‖ * S ≤ Y)
    (hR : 1 < R) :
    let N := K * L
    ‖(Matrix.of fun i j : Fin N ↦
        (z j) ^ (rowK i) *
          Complex.exp ((rowL i : ℂ) * l₁ * z j) *
          Complex.exp (-((rowL i : ℂ) * (s j : ℂ) * lam))).det‖ ≤
      (N.factorial : ℝ) * Z ^ (N * (K - 1) / 2) *
        Real.exp ((N : ℝ) * R * X + (N : ℝ) * R ^ N * Y -
          (N : ℝ) * ((N : ℝ) - (K : ℝ)) / 2 * Real.log R) := by
  intro N
  have hKN : K ≤ N := Nat.le_mul_of_pos_right K hL
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hX_nn : 0 ≤ X := le_trans (by positivity) hX
  have hY_nn : 0 ≤ Y := le_trans (by positivity) hY
  -- Exact parity identity `((N * (N - K) / 2 : ℕ) : ℝ) = N * (N - K) / 2`.
  have hNK_even : 2 ∣ N * (N - K) := by
    have hsub : N - K = K * (L - 1) := by
      dsimp only [N]
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hrew : N * (N - K) = (K * K) * (L * (L - 1)) := by
      rw [hsub]; dsimp only [N]; ring
    rw [hrew]
    exact dvd_mul_of_dvd_right (two_dvd_mul_pred_cplx L) _
  have hNK_cast : ((N * (N - K) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - (K : ℝ)) / 2 := by
    have h2 : 2 * (N * (N - K) / 2) = N * (N - K) := Nat.mul_div_cancel' hNK_even
    have h2r : (2 : ℝ) * ((N * (N - K) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N - K : ℕ) : ℝ) := by
      exact_mod_cast h2
    rw [Nat.cast_sub hKN] at h2r
    linarith
  have hsumK_eq : ∑ i : Fin N, rowK i = N * (K - 1) / 2 := by
    have h2 := two_mul_sum_rowK_cplx K L
    dsimp only [N]
    omega
  -- Series coefficients for each row `i` and indices `(n, m)`.
  let aCoeff (i : Fin N) (n : ℕ) : ℂ :=
    if n < rowK i then 0 else
      ((rowL i : ℂ) * l₁) ^ (n - rowK i) / (((n - rowK i).factorial : ℕ) : ℂ)
  let bCoeff (i : Fin N) (m : ℕ) : ℂ :=
    (-((rowL i : ℂ) * lam)) ^ m / ((m.factorial : ℕ) : ℂ)
  have hnorm_aZ : ∀ (i : Fin N) (n : ℕ), rowK i ≤ n →
      ‖aCoeff i n‖ * Z ^ n ≤
        Z ^ (rowK i) * (X ^ (n - rowK i) / (((n - rowK i).factorial : ℕ) : ℝ)) := by
    intro i n hkn
    have hnot : ¬ n < rowK i := by omega
    simp only [aCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), norm_div, norm_pow, norm_mul,
      Complex.norm_natCast]
    have hℓ_le : (rowL i : ℝ) ≤ (L : ℝ) := by
      have : rowL i < L := (finProdFinEquiv.symm i).2.2
      exact_mod_cast this.le
    have hstep : (rowL i : ℝ) * ‖l₁‖ * Z ≤ X := by
      calc
        (rowL i : ℝ) * ‖l₁‖ * Z ≤ (L : ℝ) * ‖l₁‖ * Z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hℓ_le (norm_nonneg _)) hZ.le
        _ ≤ X := hX
    have hZsplit : Z ^ n = Z ^ rowK i * Z ^ (n - rowK i) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hZsplit]
    have hpow_le : ((rowL i : ℝ) * ‖l₁‖ * Z) ^ (n - rowK i) ≤ X ^ (n - rowK i) :=
      pow_le_pow_left₀ (by positivity) hstep _
    calc
      ((rowL i : ℝ) * ‖l₁‖) ^ (n - rowK i) / (((n - rowK i).factorial : ℕ) : ℝ) *
          (Z ^ rowK i * Z ^ (n - rowK i))
        = Z ^ rowK i * (((rowL i : ℝ) * ‖l₁‖ * Z) ^ (n - rowK i) /
            (((n - rowK i).factorial : ℕ) : ℝ)) := by rw [mul_pow]; ring
      _ ≤ Z ^ rowK i * (X ^ (n - rowK i) / (((n - rowK i).factorial : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg _)) (pow_nonneg hZ.le _)
  have hnorm_bS : ∀ (i : Fin N) (m : ℕ),
      ‖bCoeff i m‖ * S ^ m ≤ Y ^ m / ((m.factorial : ℕ) : ℝ) := by
    intro i m
    simp only [bCoeff, norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_natCast]
    have hℓ_le : (rowL i : ℝ) ≤ (L : ℝ) := by
      have : rowL i < L := (finProdFinEquiv.symm i).2.2
      exact_mod_cast this.le
    have hstep : (rowL i : ℝ) * ‖lam‖ * S ≤ Y := by
      calc
        (rowL i : ℝ) * ‖lam‖ * S ≤ (L : ℝ) * ‖lam‖ * S :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hℓ_le (norm_nonneg _)) hS
        _ ≤ Y := hY
    have hpow_le : ((rowL i : ℝ) * ‖lam‖ * S) ^ m ≤ Y ^ m :=
      pow_le_pow_left₀ (by positivity) hstep _
    calc
      ((rowL i : ℝ) * ‖lam‖) ^ m / ((m.factorial : ℕ) : ℝ) * S ^ m
        = ((rowL i : ℝ) * ‖lam‖ * S) ^ m / ((m.factorial : ℕ) : ℝ) := by rw [mul_pow]; ring
      _ ≤ Y ^ m / ((m.factorial : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg _)
  -- Truncated matrix `MT T` for `T : ℕ`.
  let MT (T : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j ↦
      ∑ t : Fin T × Fin T,
        (aCoeff i t.1.1 * bCoeff i t.2.1) * ((z j) ^ t.1.1 * (s j : ℂ) ^ t.2.1)
  -- Step 1: Uniform bound on `‖(MT T).det‖` for all `T : ℕ`.
  let B_rhs : ℝ :=
    (N.factorial : ℝ) * Z ^ (N * (K - 1) / 2) *
      Real.exp ((N : ℝ) * R * X + (N : ℝ) * R ^ N * Y -
        (N : ℝ) * ((N : ℝ) - (K : ℝ)) / 2 * Real.log R)
  have hMT_bound : ∀ T : ℕ, ‖(MT T).det‖ ≤ B_rhs := by
    intro T
    rw [det_row_fintype_sum
      (c := fun i (t : Fin T × Fin T) ↦ aCoeff i t.1.1 * bCoeff i t.2.1)
      (B := fun (t : Fin T × Fin T) j ↦ (z j) ^ t.1.1 * (s j : ℂ) ^ t.2.1)]
    let gRow (i : Fin N) (t : Fin T × Fin T) : ℝ :=
      (if rowK i ≤ t.1.1 then
        (R * X) ^ (t.1.1 - rowK i) / (((t.1.1 - rowK i).factorial : ℕ) : ℝ)
      else 0) * ((R ^ N * Y) ^ t.2.1 / ((t.2.1.factorial : ℕ) : ℝ))
    have hgRow_nn : ∀ i t, 0 ≤ gRow i t := fun i t ↦ by
      dsimp only [gRow]
      refine mul_nonneg ?_ (by positivity)
      split_ifs <;> positivity
    set C₀ : ℝ := (N.factorial : ℝ) * Z ^ (N * (K - 1) / 2) * (R ^ (N * (N - K) / 2))⁻¹
    have hC₀_nn : 0 ≤ C₀ := by positivity
    -- Termwise bound for each `φ : Fin N → Fin T × Fin T`.
    have hterm : ∀ φ : Fin N → Fin T × Fin T,
        ‖(∏ i : Fin N, aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1) *
          (Matrix.of fun i j : Fin N ↦ (z j) ^ (φ i).1.1 * (s j : ℂ) ^ (φ i).2.1).det‖ ≤
          C₀ * ∏ i : Fin N, gRow i (φ i) := by
      intro φ
      by_cases hinj : Function.Injective φ
      · by_cases hge : ∀ i : Fin N, rowK i ≤ (φ i).1.1
        · rw [norm_mul, norm_prod]
          have hdet_le : ‖(Matrix.of fun i j : Fin N ↦
              (z j) ^ (φ i).1.1 * (s j : ℂ) ^ (φ i).2.1).det‖ ≤
              (N.factorial : ℝ) * (∏ i : Fin N, Z ^ (φ i).1.1 * S ^ (φ i).2.1) := by
            have hle := complex_abs_det_le_factorial_mul_prod_bounds
              (Matrix.of fun i j : Fin N ↦ (z j) ^ (φ i).1.1 * (s j : ℂ) ^ (φ i).2.1)
              (fun i ↦ Z ^ (φ i).1.1 * S ^ (φ i).2.1) (fun _ ↦ 1)
              (fun _ ↦ by positivity) (fun _ ↦ zero_le_one)
              fun i j ↦ by
                simp only [Matrix.of_apply, norm_mul, norm_pow, Complex.norm_natCast, mul_one]
                exact mul_le_mul
                  (pow_le_pow_left₀ (norm_nonneg _) (hz j) _)
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) (hs j) _)
                  (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hZ.le _)
            simpa only [Finset.prod_const_one, mul_one] using hle
          have hinj_nat : Function.Injective fun i : Fin N ↦ ((φ i).1.1, (φ i).2.1) := by
            intro i₁ i₂ heq
            exact hinj (Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq)))
          have hexp_ge : N * (N - K) / 2 ≤
              N * ∑ i : Fin N, (φ i).2.1 + ∑ i : Fin N, ((φ i).1.1 - rowK i) :=
            twisted_lattice_covolume_shift hK hKN (fun i ↦ (φ i).1.1) (fun i ↦ (φ i).2.1)
              (fun i ↦ rowK i) hinj_nat hge (two_mul_sum_rowK_cplx K L)
          have hR_weight : (1 : ℝ) ≤
              (R ^ (N * (N - K) / 2))⁻¹ *
                (R ^ (N * ∑ i : Fin N, (φ i).2.1 + ∑ i : Fin N, ((φ i).1.1 - rowK i))) := by
            rw [inv_mul_eq_div, one_le_div (pow_pos hR_pos _)]
            exact pow_le_pow_right₀ hR.le hexp_ge
          have hprod_bound :
              (∏ i : Fin N, ‖aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1‖) *
                (∏ i : Fin N, Z ^ (φ i).1.1 * S ^ (φ i).2.1) ≤
              Z ^ (N * (K - 1) / 2) *
                ∏ i : Fin N,
                  ((X ^ ((φ i).1.1 - rowK i) / ((((φ i).1.1 - rowK i).factorial : ℕ) : ℝ)) *
                    (Y ^ (φ i).2.1 / (((φ i).2.1.factorial : ℕ) : ℝ))) := by
            rw [← Finset.prod_mul_distrib]
            have h1 :
                ∏ i : Fin N,
                  (‖aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1‖ *
                    (Z ^ (φ i).1.1 * S ^ (φ i).2.1)) ≤
                ∏ i : Fin N,
                  (Z ^ rowK i *
                    ((X ^ ((φ i).1.1 - rowK i) / ((((φ i).1.1 - rowK i).factorial : ℕ) : ℝ)) *
                      (Y ^ (φ i).2.1 / (((φ i).2.1.factorial : ℕ) : ℝ)))) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
              rw [norm_mul]
              calc
                ‖aCoeff i (φ i).1.1‖ * ‖bCoeff i (φ i).2.1‖ * (Z ^ (φ i).1.1 * S ^ (φ i).2.1)
                  = (‖aCoeff i (φ i).1.1‖ * Z ^ (φ i).1.1) *
                      (‖bCoeff i (φ i).2.1‖ * S ^ (φ i).2.1) := by ring
                _ ≤ (Z ^ rowK i * (X ^ ((φ i).1.1 - rowK i) /
                        ((((φ i).1.1 - rowK i).factorial : ℕ) : ℝ))) *
                      (Y ^ (φ i).2.1 / (((φ i).2.1.factorial : ℕ) : ℝ)) :=
                    mul_le_mul (hnorm_aZ i (φ i).1.1 (hge i)) (hnorm_bS i (φ i).2.1)
                      (by positivity) (by positivity)
                _ = Z ^ rowK i *
                      ((X ^ ((φ i).1.1 - rowK i) / ((((φ i).1.1 - rowK i).factorial : ℕ) : ℝ)) *
                        (Y ^ (φ i).2.1 / (((φ i).2.1.factorial : ℕ) : ℝ))) := by ring
            refine h1.trans_eq ?_
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsumK_eq]
          have hR_prod :
              R ^ (N * ∑ i : Fin N, (φ i).2.1 + ∑ i : Fin N, ((φ i).1.1 - rowK i)) *
                (∏ i : Fin N,
                  ((X ^ ((φ i).1.1 - rowK i) / ((((φ i).1.1 - rowK i).factorial : ℕ) : ℝ)) *
                    (Y ^ (φ i).2.1 / (((φ i).2.1.factorial : ℕ) : ℝ)))) =
              ∏ i : Fin N, gRow i (φ i) := by
            have hR_split :
                R ^ (N * ∑ i : Fin N, (φ i).2.1 + ∑ i : Fin N, ((φ i).1.1 - rowK i)) =
                ∏ i : Fin N, (R ^ ((φ i).1.1 - rowK i) * (R ^ N) ^ (φ i).2.1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
                ← pow_mul, add_comm, pow_add]
            rw [hR_split, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            dsimp only [gRow]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hge i) h), mul_pow, mul_pow]
            ring
          calc
            (∏ i : Fin N, ‖aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1‖) *
                ‖(Matrix.of fun i j : Fin N ↦ (z j) ^ (φ i).1.1 * (s j : ℂ) ^ (φ i).2.1).det‖
              ≤ (∏ i : Fin N, ‖aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1‖) *
                  ((N.factorial : ℝ) * ∏ i : Fin N, Z ^ (φ i).1.1 * S ^ (φ i).2.1) :=
                mul_le_mul_of_nonneg_left hdet_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            _ = (N.factorial : ℝ) *
                  ((∏ i : Fin N, ‖aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1‖) *
                    (∏ i : Fin N, Z ^ (φ i).1.1 * S ^ (φ i).2.1)) := by ring
            _ ≤ (N.factorial : ℝ) * (Z ^ (N * (K - 1) / 2) *
                  ∏ i : Fin N,
                    ((X ^ ((φ i).1.1 - rowK i) / ((((φ i).1.1 - rowK i).factorial : ℕ) : ℝ)) *
                      (Y ^ (φ i).2.1 / (((φ i).2.1.factorial : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_left hprod_bound (Nat.cast_nonneg _)
            _ = ((N.factorial : ℝ) * Z ^ (N * (K - 1) / 2)) * 1 *
                  ∏ i : Fin N,
                    ((X ^ ((φ i).1.1 - rowK i) / ((((φ i).1.1 - rowK i).factorial : ℕ) : ℝ)) *
                      (Y ^ (φ i).2.1 / (((φ i).2.1.factorial : ℕ) : ℝ))) := by ring
            _ ≤ ((N.factorial : ℝ) * Z ^ (N * (K - 1) / 2)) *
                  ((R ^ (N * (N - K) / 2))⁻¹ *
                    R ^ (N * ∑ i : Fin N, (φ i).2.1 + ∑ i : Fin N, ((φ i).1.1 - rowK i))) *
                  ∏ i : Fin N,
                    ((X ^ ((φ i).1.1 - rowK i) / ((((φ i).1.1 - rowK i).factorial : ℕ) : ℝ)) *
                      (Y ^ (φ i).2.1 / (((φ i).2.1.factorial : ℕ) : ℝ))) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hR_weight (by positivity))
                  (Finset.prod_nonneg fun _ _ ↦ by positivity)
            _ = C₀ * (R ^ (N * ∑ i : Fin N, (φ i).2.1 + ∑ i : Fin N, ((φ i).1.1 - rowK i)) *
                  ∏ i : Fin N,
                    ((X ^ ((φ i).1.1 - rowK i) / ((((φ i).1.1 - rowK i).factorial : ℕ) : ℝ)) *
                      (Y ^ (φ i).2.1 / (((φ i).2.1.factorial : ℕ) : ℝ)))) := by
                dsimp only [C₀]; ring
            _ = C₀ * ∏ i : Fin N, gRow i (φ i) := by rw [hR_prod]
        · push Not at hge
          obtain ⟨i₀, hi₀⟩ := hge
          have hzero : ∏ i : Fin N, (aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [aCoeff, hi₀])
          rw [hzero, zero_mul, norm_zero]
          exact mul_nonneg hC₀_nn (Finset.prod_nonneg fun i _ ↦ hgRow_nn i (φ i))
      · have hex : ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ φ i₁ = φ i₂ := by
          by_contra h
          push Not at h
          exact hinj fun i₁ i₂ hφ ↦ by_contra fun hne ↦ h i₁ i₂ hne hφ
        obtain ⟨i₁, i₂, hne, hφeq⟩ := hex
        have hdet0 : (Matrix.of fun i j : Fin N ↦
            (z j) ^ (φ i).1.1 * (s j : ℂ) ^ (φ i).2.1).det = 0 :=
          Matrix.det_zero_of_row_eq hne (by ext j; simp [hφeq])
        rw [hdet0, mul_zero, norm_zero]
        exact mul_nonneg hC₀_nn (Finset.prod_nonneg fun i _ ↦ hgRow_nn i (φ i))
    -- Sum over all `φ` using `Fintype.prod_sum` and `Real.sum_le_exp_of_nonneg`!
    have hrow_exp : ∀ i : Fin N, ∑ t : Fin T × Fin T, gRow i t ≤
        Real.exp (R * X) * Real.exp (R ^ N * Y) := by
      intro i
      rw [Fintype.sum_prod_type]
      have hfactor : ∑ n : Fin T, ∑ m : Fin T, gRow i (n, m) =
          (∑ n : Fin T, if rowK i ≤ n.1 then
            (R * X) ^ (n.1 - rowK i) / (((n.1 - rowK i).factorial : ℕ) : ℝ) else 0) *
          (∑ m : Fin T, (R ^ N * Y) ^ m.1 / ((m.1.factorial : ℕ) : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hfactor]
      have hsum_m : ∑ m : Fin T, (R ^ N * Y) ^ m.1 / ((m.1.factorial : ℕ) : ℝ) ≤
          Real.exp (R ^ N * Y) := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ (R ^ N * Y) ^ m / ((m.factorial : ℕ) : ℝ)) T]
        exact Real.sum_le_exp_of_nonneg (by positivity) T
      have hsum_n : ∑ n : Fin T, (if rowK i ≤ n.1 then
            (R * X) ^ (n.1 - rowK i) / (((n.1 - rowK i).factorial : ℕ) : ℝ) else 0) ≤
          Real.exp (R * X) := by
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ if rowK i ≤ n then
          (R * X) ^ (n - rowK i) / (((n - rowK i).factorial : ℕ) : ℝ) else 0) T]
        by_cases hTk : rowK i ≤ T
        · let f_add : ℕ ↪ ℕ := ⟨fun d ↦ d + rowK i, fun _ _ h ↦ Nat.add_right_cancel h⟩
          have hsplit : Finset.range T =
              Finset.range (rowK i) ∪ (Finset.range (T - rowK i)).map f_add := by
            ext n
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map]
            constructor
            · intro hn
              by_cases hlt : n < rowK i
              · exact Or.inl hlt
              · exact Or.inr ⟨n - rowK i, by omega, by change (n - rowK i) + rowK i = n; omega⟩
            · rintro (hlt | ⟨d, hd, rfl⟩)
              · omega
              · change d + rowK i < T; omega
          have hdisj : Disjoint (Finset.range (rowK i))
              ((Finset.range (T - rowK i)).map f_add) := by
            rw [Finset.disjoint_left]
            intro n hn1 hn2
            rw [Finset.mem_range] at hn1
            obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp hn2
            change d + rowK i < rowK i at hn1
            omega
          rw [hsplit, Finset.sum_union hdisj]
          have hfirst0 : ∑ n ∈ Finset.range (rowK i), (if rowK i ≤ n then
              (R * X) ^ (n - rowK i) / (((n - rowK i).factorial : ℕ) : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              have hlt : n < rowK i := Finset.mem_range.mp hn
              exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          rw [hfirst0, zero_add, Finset.sum_map]
          have hcong : ∑ d ∈ Finset.range (T - rowK i), (if rowK i ≤ f_add d then
              (R * X) ^ (f_add d - rowK i) / (((f_add d - rowK i).factorial : ℕ) : ℝ) else 0) =
              ∑ d ∈ Finset.range (T - rowK i), (R * X) ^ d / ((d.factorial : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun d _ ↦ by
              change (if rowK i ≤ d + rowK i then
                (R * X) ^ (d + rowK i - rowK i) /
                  (((d + rowK i - rowK i).factorial : ℕ) : ℝ) else 0) = _
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left _ _) h), Nat.add_sub_cancel]
          rw [hcong]
          exact Real.sum_le_exp_of_nonneg (by positivity) (T - rowK i)
        · have hall0 : ∑ n ∈ Finset.range T, (if rowK i ≤ n then
              (R * X) ^ (n - rowK i) / (((n - rowK i).factorial : ℕ) : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              have hlt : n < T := Finset.mem_range.mp hn
              exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          rw [hall0]
          exact (Real.exp_pos _).le
      exact mul_le_mul hsum_n hsum_m
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le
    have hprod_exp : C₀ * ∏ i : Fin N, ∑ t : Fin T × Fin T, gRow i t ≤ B_rhs := by
      have h1 : ∏ i : Fin N, ∑ t : Fin T × Fin T, gRow i t ≤
          ∏ _i : Fin N, (Real.exp (R * X) * Real.exp (R ^ N * Y)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun t _ ↦ hgRow_nn i t)
          fun i _ ↦ hrow_exp i
      have h2 : ∏ _i : Fin N, (Real.exp (R * X) * Real.exp (R ^ N * Y)) =
          Real.exp ((N : ℝ) * R * X + (N : ℝ) * R ^ N * Y) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_add,
          ← Real.exp_natCast_mul]
        congr 1; ring
      have hRinv : (R ^ (N * (N - K) / 2))⁻¹ =
          Real.exp (-((N : ℝ) * ((N : ℝ) - (K : ℝ)) / 2 * Real.log R)) := by
        rw [Real.exp_neg, ← hNK_cast, mul_comm, Real.exp_natCast_mul, Real.exp_log hR_pos]
      calc
        C₀ * ∏ i : Fin N, ∑ t : Fin T × Fin T, gRow i t
          ≤ C₀ * Real.exp ((N : ℝ) * R * X + (N : ℝ) * R ^ N * Y) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq h2) hC₀_nn
        _ = B_rhs := by
            dsimp only [C₀, B_rhs]
            rw [hRinv, mul_assoc, ← Real.exp_add]
            congr 2; ring
    calc
      ‖∑ φ : Fin N → Fin T × Fin T,
          (∏ i : Fin N, aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1) *
            (Matrix.of fun i j : Fin N ↦ (z j) ^ (φ i).1.1 * (s j : ℂ) ^ (φ i).2.1).det‖
        ≤ ∑ φ : Fin N → Fin T × Fin T,
            ‖(∏ i : Fin N, aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1) *
              (Matrix.of fun i j : Fin N ↦ (z j) ^ (φ i).1.1 * (s j : ℂ) ^ (φ i).2.1).det‖ :=
          norm_sum_le _ _
      _ ≤ ∑ φ : Fin N → Fin T × Fin T, C₀ * ∏ i : Fin N, gRow i (φ i) :=
          Finset.sum_le_sum fun φ _ ↦ hterm φ
      _ = C₀ * ∑ φ : Fin N → Fin T × Fin T, ∏ i : Fin N, gRow i (φ i) :=
          (Finset.mul_sum _ _ _).symm
      _ = C₀ * ∏ i : Fin N, ∑ t : Fin T × Fin T, gRow i t := by
          rw [← Fintype.prod_sum]
      _ ≤ B_rhs := hprod_exp
  -- Step 2: Entrywise convergence `MT T i j → M i j`, hence `‖(MT T).det‖ → ‖M.det‖`.
  let M : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j ↦
      (z j) ^ (rowK i) *
        Complex.exp ((rowL i : ℂ) * l₁ * z j) *
        Complex.exp (-((rowL i : ℂ) * (s j : ℂ) * lam))
  have hhasSum_cexp : ∀ w : ℂ, HasSum (fun n : ℕ ↦ w ^ n / ((n.factorial : ℕ) : ℂ))
      (Complex.exp w) := fun w ↦ by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have hMT_tendsto : ∀ i j : Fin N, Tendsto (fun T ↦ MT T i j) atTop (𝓝 (M i j)) := by
    intro i j
    have hsum1 : Tendsto (fun T ↦ ∑ n ∈ Finset.range T, aCoeff i n * (z j) ^ n) atTop
        (𝓝 ((z j) ^ rowK i * Complex.exp ((rowL i : ℂ) * l₁ * z j))) := by
      have hexp1 := (hhasSum_cexp ((rowL i : ℂ) * l₁ * z j)).mul_left ((z j) ^ rowK i)
      have hcomp := hexp1.tendsto_sum_nat.comp (tendsto_sub_atTop_nat (rowK i))
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (rowK i)] with T hT
      simp only [Function.comp_apply]
      let f_add : ℕ ↪ ℕ := ⟨fun x ↦ x + rowK i, fun _ _ h ↦ Nat.add_right_cancel h⟩
      have hsplit : Finset.range T =
          Finset.range (rowK i) ∪ (Finset.range (T - rowK i)).map f_add := by
        ext n
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map]
        constructor
        · intro hn
          by_cases hlt : n < rowK i
          · exact Or.inl hlt
          · exact Or.inr ⟨n - rowK i, by omega, by change (n - rowK i) + rowK i = n; omega⟩
        · rintro (hlt | ⟨m, hm, rfl⟩)
          · omega
          · change m + rowK i < T; omega
      have hdisj : Disjoint (Finset.range (rowK i)) ((Finset.range (T - rowK i)).map f_add) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Finset.mem_range] at hn1
        obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hn2
        change m + rowK i < rowK i at hn1
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hfirst0 : ∑ n ∈ Finset.range (rowK i), aCoeff i n * (z j) ^ n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hlt : n < rowK i := Finset.mem_range.mp hn
          simp [aCoeff, hlt]
      rw [hfirst0, zero_add, Finset.sum_map]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hnot : ¬ (m + rowK i < rowK i) := by omega
      change (z j) ^ rowK i * (((rowL i : ℂ) * l₁ * z j) ^ m / ((m.factorial : ℕ) : ℂ)) =
        aCoeff i (m + rowK i) * (z j) ^ (m + rowK i)
      dsimp only [aCoeff]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), Nat.add_sub_cancel, mul_pow, pow_add]
      ring
    have hsum2 : Tendsto (fun T ↦ ∑ m ∈ Finset.range T, bCoeff i m * (s j : ℂ) ^ m) atTop
        (𝓝 (Complex.exp (-((rowL i : ℂ) * (s j : ℂ) * lam)))) := by
      refine (hhasSum_cexp (-((rowL i : ℂ) * (s j : ℂ) * lam))).tendsto_sum_nat.congr fun T ↦ ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [bCoeff]
      have heq : -((rowL i : ℂ) * (s j : ℂ) * lam) =
          -((rowL i : ℂ) * lam) * (s j : ℂ) := by ring
      rw [heq, mul_pow, div_mul_eq_mul_div]
    refine (hsum1.mul hsum2).congr fun T ↦ ?_
    simp only [MT, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun n ↦ _)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m ↦ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hdet_tendsto : Tendsto (fun T ↦ (MT T).det) atTop (𝓝 M.det) := by
    have hsum_t : ∀ {ι : Type} (S₀ : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ),
        (∀ a ∈ S₀, Tendsto (f a) atTop (𝓝 (g a))) →
        Tendsto (fun T ↦ ∑ a ∈ S₀, f a T) atTop (𝓝 (∑ a ∈ S₀, g a)) := by
      intro ι S₀ f g hfg
      classical
      induction S₀ using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hfg a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))
    have hprod_t : ∀ {ι : Type} (S₀ : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ),
        (∀ a ∈ S₀, Tendsto (f a) atTop (𝓝 (g a))) →
        Tendsto (fun T ↦ ∏ a ∈ S₀, f a T) atTop (𝓝 (∏ a ∈ S₀, g a)) := by
      intro ι S₀ f g hfg
      classical
      induction S₀ using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hfg a (Finset.mem_insert_self a s)).mul
          (ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))
    simp only [Matrix.det_apply]
    refine hsum_t (Finset.univ : Finset (Equiv.Perm (Fin N))) _ _ fun τ _ ↦ ?_
    exact (hprod_t (Finset.univ : Finset (Fin N)) _ _ fun i _ ↦ hMT_tendsto (τ i) i).const_smul _
  exact le_of_tendsto hdet_tendsto.norm (Filter.Eventually.of_forall hMT_bound)

/-! ### Part 3 — Explicit Archimedean Laurent Parameters -/

/-- Explicit Archimedean parameter `u = ⌈192 * log(max A₂ 2)⌉ + 1`. -/
@[expose] noncomputable def archU (A₂ : ℕ) : ℕ :=
  Nat.ceil (192 * Real.log (max A₂ 2 : ℝ)) + 1

/-- Explicit Archimedean parameter `v = ⌈96 * log(max A₁ 2)⌉ + 1`. -/
@[expose] noncomputable def archV (A₁ : ℕ) : ℕ :=
  Nat.ceil (96 * Real.log (max A₁ 2 : ℝ)) + 1

/-- Explicit Archimedean parameter `L = O(log(b₁ + b₂) + log log A₁ + log log A₂)`. -/
@[expose] noncomputable def archL (A₁ A₂ b₁ b₂ : ℕ) : ℕ :=
  Nat.ceil (16 * (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (archU A₂ : ℝ) ^ 2 * (archV A₁ : ℝ) ^ 2) +
    2 * Real.log 32 + 1)) + 6

/-- Explicit Archimedean matrix dimension `N = 2 * L² * u * v = O((log B)² log A₁ log A₂)`. -/
@[expose] noncomputable def archN (A₁ A₂ b₁ b₂ : ℕ) : ℕ :=
  2 * (archL A₁ A₂ b₁ b₂) ^ 2 * archU A₂ * archV A₁

private theorem archU_ge_cplx (A : ℕ) :
    192 * Real.log ((max A 2 : ℕ) : ℝ) ≤ (archU A : ℝ) := by
  have hcast : ((max A 2 : ℕ) : ℝ) = max (A : ℝ) 2 := by rw [Nat.cast_max]; norm_num
  have h1 := Nat.le_ceil (192 * Real.log (max (A : ℝ) 2))
  have h2 : (archU A : ℝ) = (Nat.ceil (192 * Real.log (max (A : ℝ) 2)) : ℝ) + 1 := by
    simp [archU]
  rw [hcast]
  linarith

private theorem archV_ge_cplx (A : ℕ) :
    96 * Real.log ((max A 2 : ℕ) : ℝ) ≤ (archV A : ℝ) := by
  have hcast : ((max A 2 : ℕ) : ℝ) = max (A : ℝ) 2 := by rw [Nat.cast_max]; norm_num
  have h1 := Nat.le_ceil (96 * Real.log (max (A : ℝ) 2))
  have h2 : (archV A : ℝ) = (Nat.ceil (96 * Real.log (max (A : ℝ) 2)) : ℝ) + 1 := by
    simp [archV]
  rw [hcast]
  linarith

/-! ### Part 4 — Unconditional Explicit Real 2-Logarithm Lower Bounds -/

/-- **Core Multiplicatively-Independent Coprime Archimedean 2-Logarithm Lower Bound**:
for positive `a₁, c₁, a₂, c₂, b₁, b₂` with `Nat.Coprime b₁ b₂` and `a₁/c₁, a₂/c₂`
multiplicatively independent:
`3 ^ (-(2 * archN (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ)) ≤ |b₁ * log (a₁/c₁) - b₂ * log (a₂/c₂)|`. -/
theorem real_two_log_indep_coprime_lower
    {a₁ c₁ a₂ c₂ b₁ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hcop : Nat.Coprime b₁ b₂)
    (hind : ∀ r s : ℤ, ((a₁ : ℚ) / c₁) ^ r * ((a₂ : ℚ) / c₂) ^ s = 1 → r = 0 ∧ s = 0) :
    (3 : ℝ) ^ (-(2 * (archN (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ))) ≤
      |(b₁ : ℝ) * Real.log ((a₁ : ℝ) / (c₁ : ℝ)) -
        (b₂ : ℝ) * Real.log ((a₂ : ℝ) / (c₂ : ℝ))| := by
  set A₁ := max a₁ c₁
  set A₂ := max a₂ c₂
  set A₁' := max A₁ 2
  set A₂' := max A₂ 2
  have hA₁'_ge2 : (2 : ℝ) ≤ (A₁' : ℝ) := by exact_mod_cast le_max_right A₁ 2
  have hA₂'_ge2 : (2 : ℝ) ≤ (A₂' : ℝ) := by exact_mod_cast le_max_right A₂ 2
  have hlogA₁_pos : 0 < Real.log (A₁' : ℝ) := Real.log_pos (by linarith)
  have hlogA₂_pos : 0 < Real.log (A₂' : ℝ) := Real.log_pos (by linarith)
  have hlogA₂_half : (1 / 2 : ℝ) < Real.log (A₂' : ℝ) :=
    lt_of_lt_of_le half_lt_log_two_cplx (Real.log_le_log (by norm_num) hA₂'_ge2)
  set u := archU A₂
  set v := archV A₁
  set L := archL A₁ A₂ b₁ b₂
  set R₀ := 2 * L * u
  set S₀ := 2 * L * v
  set K := 2 * L * u * v
  set N := K * L
  have hN_eq : N = archN A₁ A₂ b₁ b₂ := by
    simp only [N, K, archN, u, v, L]; ring
  have hu_ge1 : 1 ≤ u := by simp [u, archU]
  have hv_ge1 : 1 ≤ v := by simp [v, archV]
  have hL_ge6 : 6 ≤ L := by simp [L, archL]
  have hK_ge1 : 1 ≤ K :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega)) hu_ge1) hv_ge1
  have hR₀_ge1 : 1 ≤ R₀ := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega)) hu_ge1
  have hS₀_ge1 : 1 ≤ S₀ := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega)) hv_ge1
  have hN_ge72 : 72 ≤ N := by
    have hL2 : 36 ≤ L ^ 2 := by nlinarith
    have h1 : 2 * 36 * 1 * 1 ≤ 2 * L ^ 2 * u * v :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL2) hu_ge1) hv_ge1
    have h2 : N = 2 * L ^ 2 * u * v := by dsimp only [N, K]; ring
    omega
  have hu_bound : 192 * Real.log (A₂' : ℝ) ≤ (u : ℝ) := archU_ge_cplx A₂
  have hv_bound : 96 * Real.log (A₁' : ℝ) ≤ (v : ℝ) := archV_ge_cplx A₁
  have hL_bound : 16 * (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
      2 * Real.log 32 + 1) ≤ (L : ℝ) := by
    have h1 := Nat.le_ceil (16 * (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
      2 * Real.log 32 + 1))
    have h2 : (L : ℝ) = (Nat.ceil (16 *
      (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
        2 * Real.log 32 + 1)) : ℝ) + 6 := by
      simp [L, archL, u, v]
    linarith
  set α₁_q : ℚ := (a₁ : ℚ) / c₁
  set α₂_q : ℚ := (a₂ : ℚ) / c₂
  set α₁_r : ℝ := (a₁ : ℝ) / c₁
  set α₂_r : ℝ := (a₂ : ℝ) / c₂
  set Λ : ℝ := (b₁ : ℝ) * Real.log α₁_r - (b₂ : ℝ) * Real.log α₂_r
  rw [← hN_eq]
  have h3pow_lt_half : (3 : ℝ) ^ (-(2 * (N : ℝ))) < 1 / 2 := by
    have h1 : (3 : ℝ) ^ (-(2 * (N : ℝ))) ≤ (3 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (72 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge72
        linarith)
    rw [Real.rpow_neg_one] at h1
    linarith
  -- Case 1: Small exponents `b₁ < R₀ ∧ b₂ < S₀` (elementary Archimedean Liouville).
  by_cases hsmall : b₁ < R₀ ∧ b₂ < S₀
  · by_cases hbigΛ : 1 / 2 ≤ |Λ|
    · exact h3pow_lt_half.le.trans hbigΛ
    · push Not at hbigΛ
      have hne_q : α₁_q ^ b₁ ≠ α₂_q ^ b₂ := by
        intro heq
        have hα₂_ne : α₂_q ≠ 0 :=
          div_ne_zero (Nat.cast_ne_zero.mpr ha₂.ne') (Nat.cast_ne_zero.mpr hc₂.ne')
        have h1 : α₁_q ^ (b₁ : ℤ) * α₂_q ^ (-(b₂ : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, zpow_natCast, heq, mul_inv_cancel₀ (pow_ne_zero _ hα₂_ne)]
        have ⟨h0, _⟩ := hind b₁ (-b₂) h1
        omega
      set D : ℤ := (a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁
      have hD_ne : D ≠ 0 := by
        intro h0
        apply hne_q
        have hq : (a₁ : ℚ) ^ b₁ * (c₂ : ℚ) ^ b₂ = (a₂ : ℚ) ^ b₂ * (c₁ : ℚ) ^ b₁ := by
          have : (D : ℚ) = 0 := by exact_mod_cast h0
          simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at this
          linarith
        rw [div_pow, div_pow,
          div_eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₁.ne'))
            (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₂.ne'))]
        exact hq
      have hD_ge1 : (1 : ℝ) ≤ |(D : ℝ)| := by
        have : (1 : ℤ) ≤ |D| := Int.one_le_abs hD_ne
        exact_mod_cast this
      have hexpΛ : Real.exp Λ = ((a₁ : ℝ) ^ b₁ * (c₂ : ℝ) ^ b₂) / ((a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁) := by
        have hα₁_pos : 0 < α₁_r := div_pos (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr hc₁)
        have hα₂_pos : 0 < α₂_r := div_pos (Nat.cast_pos.mpr ha₂) (Nat.cast_pos.mpr hc₂)
        have hΛ_eq : Λ = Real.log (α₁_r ^ b₁ / α₂_r ^ b₂) := by
          rw [Real.log_div (pow_pos hα₁_pos _).ne' (pow_pos hα₂_pos _).ne',
            Real.log_pow, Real.log_pow]
        rw [hΛ_eq, Real.exp_log (by positivity)]
        dsimp only [α₁_r, α₂_r]
        rw [div_pow, div_pow, div_div_div_eq]
        ring
      have hdiff_ge : ((A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂)⁻¹ ≤ |Real.exp Λ - 1| := by
        rw [hexpΛ, div_sub_one (by positivity), abs_div]
        have hnum : |(a₁ : ℝ) ^ b₁ * (c₂ : ℝ) ^ b₂ - (a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁| = |(D : ℝ)| := by
          simp [D]
        rw [hnum, abs_of_pos (by positivity : (0 : ℝ) < (a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁)]
        have hden_le : (a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁ ≤ (A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂ := by
          rw [mul_comm ((A₁' : ℝ) ^ b₁)]
          gcongr
          · exact_mod_cast (le_max_left a₂ c₂).trans (le_max_left A₂ 2)
          · exact_mod_cast (le_max_right a₁ c₁).trans (le_max_left A₁ 2)
        calc
          ((A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂)⁻¹
            ≤ ((a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁)⁻¹ := inv_anti₀ (by positivity) hden_le
          _ = 1 / ((a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁) := (one_div _).symm
          _ ≤ |(D : ℝ)| / ((a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁) :=
              div_le_div_of_nonneg_right hD_ge1 (by positivity)
      have hΛ_ge : (2 * (A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂)⁻¹ ≤ |Λ| := by
        have h1 := hdiff_ge.trans (abs_exp_sub_one_le_two_mul_abs_cplx hbigΛ.le)
        rw [mul_assoc, mul_inv]
        linarith
      refine le_trans ?_ hΛ_ge
      have hlog_small : Real.log (2 * (A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂) ≤
          2 * (N : ℝ) * Real.log 3 := by
        rw [mul_assoc, Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        have hb₁_r : (b₁ : ℝ) ≤ 2 * (L : ℝ) * (u : ℝ) := by exact_mod_cast hsmall.1.le
        have hb₂_r : (b₂ : ℝ) ≤ 2 * (L : ℝ) * (v : ℝ) := by exact_mod_cast hsmall.2.le
        have h1 : (b₁ : ℝ) * Real.log (A₁' : ℝ) ≤ (2 * (L : ℝ) * (u : ℝ)) * ((v : ℝ) / 96) :=
          mul_le_mul hb₁_r (by linarith) hlogA₁_pos.le (by positivity)
        have h2 : (b₂ : ℝ) * Real.log (A₂' : ℝ) ≤ (2 * (L : ℝ) * (v : ℝ)) * ((u : ℝ) / 192) :=
          mul_le_mul hb₂_r (by linarith) hlogA₂_pos.le (by positivity)
        have hlog2_lt : Real.log 2 < 2 := lt_trans (Real.log_lt_log (by norm_num) (by norm_num))
          log_three_lt_two_cplx
        have hN_r : (N : ℝ) = 2 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) := by
          simp only [N, K]; push_cast; ring
        have h4N : 4 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) ≤ 2 * (N : ℝ) * Real.log 3 := by
          rw [hN_r]
          have hpos : (0 : ℝ) ≤ 4 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) := by positivity
          calc
            4 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ)
              = (4 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (4 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ)) * Real.log 3 :=
                mul_le_mul_of_nonneg_left one_lt_log_three_cplx.le hpos
            _ = 2 * (2 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ)) * Real.log 3 := by ring
        have hL2uv_ge36 : (36 : ℝ) ≤ (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) := by
          have hnat : 36 ≤ L ^ 2 * u * v := by
            have hL2 : 36 ≤ L ^ 2 := by
              calc 36 = 6 * 6 := by decide
                _ ≤ L * L := Nat.mul_le_mul hL_ge6 hL_ge6
                _ = L ^ 2 := (sq L).symm
            exact Nat.mul_le_mul (Nat.mul_le_mul hL2 hu_ge1) hv_ge1
          exact_mod_cast hnat
        have hLuv_le : (L : ℝ) * (u : ℝ) * (v : ℝ) ≤ (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) := by
          have hnat : L * u * v ≤ L ^ 2 * u * v := by
            have hL1 : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right L (by omega)
            exact Nat.mul_le_mul_right v (Nat.mul_le_mul_right u hL1)
          exact_mod_cast hnat
        linarith
      have hpow_le : 2 * (A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂ ≤ (3 : ℝ) ^ (2 * (N : ℝ)) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm (Real.log 3)]
        exact Real.exp_le_exp.mpr hlog_small
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      exact inv_anti₀ (by positivity) hpow_le
  -- Case 2: `R₀ ≤ b₁ ∨ S₀ ≤ b₂` (Archimedean interpolation determinant!).
  have hbig : R₀ ≤ b₁ ∨ S₀ ≤ b₂ := by
    by_contra h; push Not at h; exact hsmall h
  set R := 2 * R₀
  set S := 2 * S₀
  set β_q : ℚ := (b₁ : ℚ) / b₂
  let M_rect : Matrix (Fin N) (Fin (R * S)) ℚ :=
    Matrix.of fun i j ↦
      let rs := finProdFinEquiv.symm j
      ((rs.1.1 : ℚ) + (rs.2.1 : ℚ) * β_q) ^ (rowK i) *
        (α₁_q ^ rs.1.1 * α₂_q ^ rs.2.1) ^ (rowL i)
  have hM_full : ∀ w : Fin N → ℚ, Matrix.vecMul w M_rect = 0 → w = 0 := by
    intro w hw
    let P : Polynomial (Polynomial ℚ) :=
      ∑ i : Fin N, Polynomial.C (Polynomial.C (w i) * Polynomial.X ^ (rowL i)) *
        Polynomial.X ^ (rowK i)
    have hP_coeff : ∀ k ℓ : ℕ, (P.coeff k).coeff ℓ =
        if hk : k < K then if hℓ : ℓ < L then w (finProdFinEquiv (⟨k, hk⟩, ⟨ℓ, hℓ⟩)) else 0 else 0 := by
      intro k ℓ
      simp only [P]
      have hsum1 : (∑ i : Fin N, Polynomial.C (Polynomial.C (w i) * Polynomial.X ^ rowL i) *
          Polynomial.X ^ rowK i).coeff k =
          ∑ i : Fin N, (Polynomial.C (Polynomial.C (w i) * Polynomial.X ^ rowL i) *
            Polynomial.X ^ rowK i).coeff k := by simp
      rw [hsum1]
      have hsum2 : (∑ i : Fin N, (Polynomial.C (Polynomial.C (w i) * Polynomial.X ^ rowL i) *
          Polynomial.X ^ rowK i).coeff k).coeff ℓ =
          ∑ i : Fin N, ((Polynomial.C (Polynomial.C (w i) * Polynomial.X ^ rowL i) *
            Polynomial.X ^ rowK i).coeff k).coeff ℓ := by simp
      rw [hsum2]
      by_cases hk : k < K
      · by_cases hℓ : ℓ < L
        · rw [dite_eq_left hk, dite_eq_left hℓ]
          let i₀ := finProdFinEquiv (⟨k, hk⟩, ⟨ℓ, hℓ⟩)
          rw [Finset.sum_eq_single i₀]
          · have hk₀ : rowK i₀ = k := by simp [rowK, i₀]
            have hℓ₀ : rowL i₀ = ℓ := by simp [rowL, i₀]
            rw [hk₀, hℓ₀, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          · intro i _ hi
            rw [Polynomial.coeff_C_mul_X_pow]
            split_ifs with hki
            · rw [Polynomial.coeff_C_mul_X_pow]
              split_ifs with hℓi
              · exfalso
                apply hi
                apply finProdFinEquiv.symm.injective
                apply Prod.ext
                · exact Fin.ext (show (finProdFinEquiv.symm i).1.1 = (finProdFinEquiv.symm i₀).1.1 by
                    rw [show (finProdFinEquiv.symm i₀).1.1 = k by simp [i₀]]; exact hki.symm)
                · exact Fin.ext (show (finProdFinEquiv.symm i).2.1 = (finProdFinEquiv.symm i₀).2.1 by
                    rw [show (finProdFinEquiv.symm i₀).2.1 = ℓ by simp [i₀]]; exact hℓi.symm)
              · rfl
            · simp
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        · rw [dite_eq_left hk, dite_eq_right hℓ]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with hki
          · rw [Polynomial.coeff_C_mul_X_pow]
            have hne : ℓ ≠ rowL i := by
              have : rowL i < L := (finProdFinEquiv.symm i).2.2; omega
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
          · simp
      · rw [dite_eq_right hk]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : k ≠ rowK i := by
          have : rowK i < K := (finProdFinEquiv.symm i).1.2; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Polynomial.coeff_zero]
    have hP_degX : P.natDegree < K := by
      refine lt_of_not_ge fun hge ↦ ?_
      by_cases hP0 : P = 0
      · rw [hP0, Polynomial.natDegree_zero] at hge; omega
      · have hlc_ne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
        apply hlc_ne; ext ℓ
        rw [hP_coeff, dite_eq_right (by omega), Polynomial.coeff_zero]
    have hP_degY : degY P < L := by
      have hle : degY P ≤ L - 1 := by
        rw [degY_le_iff]; intro k
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun ℓ hℓ ↦ ?_
        rw [hP_coeff]
        split_ifs with hk hℓ'
        · omega
        · rfl
        · rfl
      omega
    have hP_van : ∀ r < 2 * R₀, ∀ s < 2 * S₀,
        evalXYHom ((r : ℚ) + (s : ℚ) * ((b₁ : ℚ) / b₂)) (α₁_q ^ r * α₂_q ^ s) P = 0 := by
      intro r hr s hs
      let j := finProdFinEquiv (⟨r, hr⟩, ⟨s, hs⟩)
      have hj := congrFun hw j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M_rect, Matrix.of_apply] at hj
      have hj_symm : finProdFinEquiv.symm j = (⟨r, hr⟩, ⟨s, hs⟩) := finProdFinEquiv.symm_apply_apply _
      rw [hj_symm] at hj
      simp only [P, map_sum, map_mul, map_pow, evalXYHom_C, evalXYHom_X,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [← hj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [β_q]; ring
    have hα₁_pos : 0 < α₁_q := div_pos (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr hc₁)
    have hα₂_pos : 0 < α₂_q := div_pos (Nat.cast_pos.mpr ha₂) (Nat.cast_pos.mpr hc₂)
    have hRS_KL : 2 * K * L ≤ R₀ * S₀ := by
      have : 2 * (2 * L * u * v) * L = (2 * L * u) * (2 * L * v) := by ring
      dsimp only [K, R₀, S₀]; exact this.le
    have hRS_L2 : (L - 1) ^ 2 < R₀ * S₀ := by
      have h1 : (L - 1) ^ 2 < L ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
      have h2 : L ^ 2 ≤ R₀ * S₀ := by
        dsimp only [R₀, S₀]
        have hLu : L ≤ 2 * L * u :=
          (Nat.le_mul_of_pos_left L (by decide)).trans (Nat.le_mul_of_pos_right _ hu_ge1)
        have hLv : L ≤ 2 * L * v :=
          (Nat.le_mul_of_pos_left L (by decide)).trans (Nat.le_mul_of_pos_right _ hv_ge1)
        rw [sq]; exact Nat.mul_le_mul hLu hLv
      exact lt_of_lt_of_le h1 h2
    have hP0 : P = 0 :=
      laurent_zero_estimate hα₁_pos hα₂_pos hind hb₁ hb₂ hcop hK_ge1 (by omega) hR₀_ge1 hS₀_ge1
        hRS_KL hRS_L2 hbig P hP_degX hP_degY hP_van
    ext i
    have hk : rowK i < K := (finProdFinEquiv.symm i).1.2
    have hℓ : rowL i < L := (finProdFinEquiv.symm i).2.2
    have hci := hP_coeff (rowK i) (rowL i)
    rw [hP0, Polynomial.coeff_zero, Polynomial.coeff_zero, dite_eq_left hk, dite_eq_left hℓ] at hci
    have hi_eq : finProdFinEquiv (⟨rowK i, hk⟩, ⟨rowL i, hℓ⟩) = i :=
      finProdFinEquiv.apply_symm_apply i
    rw [hi_eq] at hci
    exact hci.symm
  obtain ⟨col, hMsub_det_ne⟩ := exists_submatrix_det_ne_zero_of_full_row_rank M_rect hM_full
  let rCol (j : Fin N) : ℕ := (finProdFinEquiv.symm (col j)).1.1
  let sCol (j : Fin N) : ℕ := (finProdFinEquiv.symm (col j)).2.1
  have hrCol_lt : ∀ j, rCol j < R := fun j ↦ (finProdFinEquiv.symm (col j)).1.2
  have hsCol_lt : ∀ j, sCol j < S := fun j ↦ (finProdFinEquiv.symm (col j)).2.2
  set M_sub : Matrix (Fin N) (Fin N) ℚ := M_rect.submatrix id col
  -- Clear denominators to an integer matrix `M_int` with `M_int.det ≠ 0`, hence `1 ≤ ‖(M_int.det : ℂ)‖`.
  let M_int : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun i j ↦
      ((b₂ : ℤ) * rCol j + (b₁ : ℤ) * sCol j) ^ (rowK i) *
        (a₁ : ℤ) ^ (rowL i * rCol j) * (c₁ : ℤ) ^ ((L - 1 - rowL i) * rCol j) *
        (a₂ : ℤ) ^ (rowL i * sCol j) * (c₂ : ℤ) ^ ((L - 1 - rowL i) * sCol j)
  let rowScale : Fin N → ℚ := fun i ↦ (b₂ : ℚ) ^ (rowK i)
  let colScale : Fin N → ℚ := fun j ↦
    (c₁ : ℚ) ^ ((L - 1) * rCol j) * (c₂ : ℚ) ^ ((L - 1) * sCol j)
  have hMint_eq : M_int.map (Int.castRingHom ℚ) =
      Matrix.diagonal rowScale * M_sub * Matrix.diagonal colScale := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, M_int, Matrix.of_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, rowScale, colScale, M_sub, Matrix.submatrix_apply,
      id_eq, M_rect, rCol, sCol, β_q, α₁_q, α₂_q]
    have hℓ_le : rowL i ≤ L - 1 := by
      have : rowL i < L := (finProdFinEquiv.symm i).2.2; omega
    have hc₁_ne : (c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₁.ne'
    have hc₂_ne : (c₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₂.ne'
    have hb₂_ne : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
    have hsplit1 : (L - 1) * (finProdFinEquiv.symm (col j)).1.1 =
        rowL i * (finProdFinEquiv.symm (col j)).1.1 +
          (L - 1 - rowL i) * (finProdFinEquiv.symm (col j)).1.1 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hℓ_le]
    have hsplit2 : (L - 1) * (finProdFinEquiv.symm (col j)).2.1 =
        rowL i * (finProdFinEquiv.symm (col j)).2.1 +
          (L - 1 - rowL i) * (finProdFinEquiv.symm (col j)).2.1 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hℓ_le]
    have hlin : (b₂ : ℚ) * ((finProdFinEquiv.symm (col j)).1.1 : ℚ) +
        (b₁ : ℚ) * ((finProdFinEquiv.symm (col j)).2.1 : ℚ) =
        (b₂ : ℚ) * (((finProdFinEquiv.symm (col j)).1.1 : ℚ) +
          ((finProdFinEquiv.symm (col j)).2.1 : ℚ) * ((b₁ : ℚ) / b₂)) := by
      field_simp [hb₂_ne]
    push_cast
    rw [hlin, mul_pow, mul_pow, div_pow, div_pow, div_pow, div_pow,
      ← pow_mul (a₁ : ℚ), ← pow_mul (c₁ : ℚ), ← pow_mul (a₂ : ℚ), ← pow_mul (c₂ : ℚ),
      mul_comm ((finProdFinEquiv.symm (col j)).1.1) (rowL i),
      mul_comm ((finProdFinEquiv.symm (col j)).2.1) (rowL i),
      hsplit1, hsplit2, pow_add, pow_add]
    field_simp [hc₁_ne, hc₂_ne]
  have hMint_det_ne : M_int.det ≠ 0 := by
    intro h0
    have hq0 : (M_int.det : ℚ) = 0 := by exact_mod_cast h0
    have h1 : (M_int.det : ℚ) = (M_int.map (Int.castRingHom ℚ)).det := by
      simpa using (Int.castRingHom ℚ).map_det M_int
    rw [h1, hMint_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal] at hq0
    have hrs_ne : ∏ i, rowScale i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hb₂.ne')
    have hcs_ne : ∏ j, colScale j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₁.ne'))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₂.ne'))
    exact hMsub_det_ne
      ((mul_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_right hcs_ne)).resolve_left hrs_ne)
  -- Assume for contradiction `|Λ| < 3 ^ (-(2 * N))`.
  by_contra hlt
  push Not at hlt
  -- Relate `M_int` directly to the complex analytic interpolation matrix `M_an`!
  let z_c : Fin N → ℂ := fun j ↦ ((b₂ : ℂ) * (rCol j : ℂ) + (b₁ : ℂ) * (sCol j : ℂ))
  set l₁_c : ℂ := ((Real.log α₁_r / (b₂ : ℝ) : ℝ) : ℂ)
  set lam_c : ℂ := ((Λ / (b₂ : ℝ) : ℝ) : ℂ)
  let M_an : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j ↦
      (z_c j) ^ (rowK i) *
        Complex.exp ((rowL i : ℂ) * l₁_c * z_c j) *
        Complex.exp (-((rowL i : ℂ) * (sCol j : ℂ) * lam_c))
  let colScale_c : Fin N → ℂ := fun j ↦
    (c₁ : ℂ) ^ ((L - 1) * rCol j) * (c₂ : ℂ) ^ ((L - 1) * sCol j)
  have hMint_eq_an : M_int.map (Int.castRingHom ℂ) = M_an * Matrix.diagonal colScale_c := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, M_int, Matrix.of_apply,
      Matrix.mul_diagonal, M_an, colScale_c]
    have hℓ_le : rowL i ≤ L - 1 := by
      have : rowL i < L := (finProdFinEquiv.symm i).2.2; omega
    have hb₂_r_ne : (b₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
    have hc₁_c_ne : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc₁.ne'
    have hc₂_c_ne : (c₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc₂.ne'
    have hα₁_pos : 0 < α₁_r := div_pos (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr hc₁)
    have hα₂_pos : 0 < α₂_r := div_pos (Nat.cast_pos.mpr ha₂) (Nat.cast_pos.mpr hc₂)
    have hexp_eq :
        Complex.exp ((rowL i : ℂ) * l₁_c * z_c j) *
          Complex.exp (-((rowL i : ℂ) * (sCol j : ℂ) * lam_c)) =
        (((a₁ : ℂ) / (c₁ : ℂ)) ^ (rowL i * rCol j)) *
          (((a₂ : ℂ) / (c₂ : ℂ)) ^ (rowL i * sCol j)) := by
      rw [← Complex.exp_add]
      have harg_r :
          ((rowL i : ℂ) * l₁_c * z_c j + -((rowL i : ℂ) * (sCol j : ℂ) * lam_c)) =
          (((rowL i * rCol j : ℕ) : ℝ) * Real.log α₁_r +
            ((rowL i * sCol j : ℕ) : ℝ) * Real.log α₂_r : ℝ) := by
        dsimp only [z_c, l₁_c, lam_c, Λ]
        push_cast
        have hb₂_c_ne : (b₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
        field_simp [hb₂_c_ne]
        ring
      rw [harg_r, ← Complex.ofReal_exp, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul,
        Real.exp_log hα₁_pos, Real.exp_log hα₂_pos]
      dsimp only [α₁_r, α₂_r]
      push_cast; rfl
    conv_rhs => rw [mul_assoc (z_c j ^ rowK i), hexp_eq]
    have hsplit1 : (L - 1) * rCol j = rowL i * rCol j + (L - 1 - rowL i) * rCol j := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hℓ_le]
    have hsplit2 : (L - 1) * sCol j = rowL i * sCol j + (L - 1 - rowL i) * sCol j := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hℓ_le]
    dsimp only [z_c]
    push_cast
    rw [div_pow, div_pow, hsplit1, hsplit2, pow_add, pow_add]
    field_simp [hc₁_c_ne, hc₂_c_ne]
  have h1_le_det : (1 : ℝ) ≤
      ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) ^ N * ‖M_an.det‖ := by
    have h1 : (1 : ℝ) ≤ ‖(M_int.det : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have : (1 : ℤ) ≤ |M_int.det| := Int.one_le_abs hMint_det_ne
      exact_mod_cast this
    have hdet_c : (M_int.det : ℂ) = M_an.det * ∏ j : Fin N, colScale_c j := by
      have hmap : (M_int.det : ℂ) = (M_int.map (Int.castRingHom ℂ)).det := by
        simpa using (Int.castRingHom ℂ).map_det M_int
      rw [hmap, hMint_eq_an, Matrix.det_mul, Matrix.det_diagonal]
    have hprod_col : ‖∏ j : Fin N, colScale_c j‖ ≤
        ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) ^ N := by
      rw [norm_prod]
      calc
        ∏ j : Fin N, ‖colScale_c j‖
          ≤ ∏ _j : Fin N, ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
            simp only [colScale_c, norm_mul, norm_pow, Complex.norm_natCast]
            have hc₁_le : (c₁ : ℝ) ≤ (A₁' : ℝ) := by
              exact_mod_cast (le_max_right a₁ c₁).trans (le_max_left A₁ 2)
            have hc₂_le : (c₂ : ℝ) ≤ (A₂' : ℝ) := by
              exact_mod_cast (le_max_right a₂ c₂).trans (le_max_left A₂ 2)
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · calc
                (c₁ : ℝ) ^ ((L - 1) * rCol j) ≤ (A₁' : ℝ) ^ ((L - 1) * rCol j) :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hc₁_le _
                _ ≤ (A₁' : ℝ) ^ (L * R) :=
                  pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul (by omega) (hrCol_lt j).le)
            · calc
                (c₂ : ℝ) ^ ((L - 1) * sCol j) ≤ (A₂' : ℝ) ^ ((L - 1) * sCol j) :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hc₂_le _
                _ ≤ (A₂' : ℝ) ^ (L * S) :=
                  pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul (by omega) (hsCol_lt j).le)
        _ = ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) ^ N := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hdet_c, norm_mul, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hprod_col (norm_nonneg _))
  -- Apply `complex_interpolation_det_upper` with `Z = b₂ * R + b₁ * S`, `S_bd = S`, `R_rad = 3`!
  set Z_bd : ℝ := (b₂ : ℝ) * (R : ℝ) + (b₁ : ℝ) * (S : ℝ)
  have hZ_pos : 0 < Z_bd := by
    have hR_pos : 0 < R := by dsimp only [R]; omega
    positivity
  have hz_bound : ∀ j : Fin N, ‖z_c j‖ ≤ Z_bd := fun j ↦ by
    have hnn : (0 : ℝ) ≤ (b₂ : ℝ) * (rCol j : ℝ) + (b₁ : ℝ) * (sCol j : ℝ) := by positivity
    have hnorm : ‖z_c j‖ = (b₂ : ℝ) * (rCol j : ℝ) + (b₁ : ℝ) * (sCol j : ℝ) := by
      have heq : z_c j = (((b₂ : ℝ) * (rCol j : ℝ) + (b₁ : ℝ) * (sCol j : ℝ) : ℝ) : ℂ) := by
        dsimp only [z_c]; push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm]
    have hr_le : (rCol j : ℝ) ≤ (R : ℝ) := by exact_mod_cast (hrCol_lt j).le
    have hs_le : (sCol j : ℝ) ≤ (S : ℝ) := by exact_mod_cast (hsCol_lt j).le
    dsimp only [Z_bd]
    gcongr
  have hs_bound : ∀ j : Fin N, (sCol j : ℝ) ≤ (S : ℝ) := fun j ↦ by
    exact_mod_cast (hsCol_lt j).le
  set X_bd : ℝ := (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) / 12
  have hX_le : (L : ℝ) * ‖l₁_c‖ * Z_bd ≤ X_bd := by
    have hl₁_norm : ‖l₁_c‖ = |Real.log α₁_r| / (b₂ : ℝ) := by
      dsimp only [l₁_c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    rw [hl₁_norm]
    have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := Nat.cast_pos.mpr hb₂
    have hlog1 : |Real.log α₁_r| ≤ Real.log (A₁' : ℝ) := abs_log_div_le_log_max_cplx ha₁ hc₁
    have hlog2 : |Real.log α₂_r| ≤ Real.log (A₂' : ℝ) := abs_log_div_le_log_max_cplx ha₂ hc₂
    have hb1_log1 : (b₁ : ℝ) / (b₂ : ℝ) * |Real.log α₁_r| ≤ 2 * Real.log (A₂' : ℝ) := by
      have htri : (b₁ : ℝ) * |Real.log α₁_r| ≤ (b₂ : ℝ) * |Real.log α₂_r| + |Λ| := by
        have h1 : |(b₁ : ℝ) * Real.log α₁_r| = (b₁ : ℝ) * |Real.log α₁_r| := by
          rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr hb₁)]
        have h2 : |(b₂ : ℝ) * Real.log α₂_r| = (b₂ : ℝ) * |Real.log α₂_r| := by
          rw [abs_mul, abs_of_pos hb₂_pos]
        have heq : (b₁ : ℝ) * Real.log α₁_r = (b₂ : ℝ) * Real.log α₂_r + Λ := by
          dsimp only [Λ]; ring
        rw [← h1, heq]
        exact (abs_add_le _ _).trans (by rw [h2])
      have hdiv : (b₁ : ℝ) / (b₂ : ℝ) * |Real.log α₁_r| ≤ |Real.log α₂_r| + |Λ| / (b₂ : ℝ) := by
        have h := div_le_div_of_nonneg_right htri hb₂_pos.le
        rw [add_div, mul_div_cancel_left₀ _ hb₂_pos.ne', mul_div_right_comm] at h
        exact h
      have hΛ_small : |Λ| / (b₂ : ℝ) ≤ Real.log (A₂' : ℝ) := by
        have hb₂_ge1 : (1 : ℝ) ≤ (b₂ : ℝ) := Nat.one_le_cast.mpr hb₂
        exact ((div_le_self (abs_nonneg Λ) hb₂_ge1).trans hlt.le).trans
          (h3pow_lt_half.trans hlogA₂_half).le
      linarith
    have hprod : ‖l₁_c‖ * Z_bd ≤ (R : ℝ) * Real.log (A₁' : ℝ) + (S : ℝ) * (2 * Real.log (A₂' : ℝ)) := by
      rw [hl₁_norm]
      have hident : |Real.log α₁_r| / (b₂ : ℝ) * Z_bd =
          (R : ℝ) * |Real.log α₁_r| + (S : ℝ) * ((b₁ : ℝ) / (b₂ : ℝ) * |Real.log α₁_r|) := by
        dsimp only [Z_bd]; field_simp [hb₂_pos.ne']
      rw [hident]
      exact add_le_add (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg R))
        (mul_le_mul_of_nonneg_left hb1_log1 (Nat.cast_nonneg S))
    have hR_r : (R : ℝ) = 4 * (L : ℝ) * (u : ℝ) := by simp only [R, R₀]; push_cast; ring
    have hS_r : (S : ℝ) = 4 * (L : ℝ) * (v : ℝ) := by simp only [S, S₀]; push_cast; ring
    have hterm1 : (L : ℝ) * ((R : ℝ) * Real.log (A₁' : ℝ)) ≤
        (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) / 24 := by
      rw [hR_r]
      have : (L : ℝ) * (4 * (L : ℝ) * (u : ℝ) * Real.log (A₁' : ℝ)) ≤
          (L : ℝ) * (4 * (L : ℝ) * (u : ℝ) * ((v : ℝ) / 96)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Nat.cast_nonneg L)
      linarith
    have hterm2 : (L : ℝ) * ((S : ℝ) * (2 * Real.log (A₂' : ℝ))) ≤
        (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) / 24 := by
      rw [hS_r]
      have : (L : ℝ) * (4 * (L : ℝ) * (v : ℝ) * (2 * Real.log (A₂' : ℝ))) ≤
          (L : ℝ) * (4 * (L : ℝ) * (v : ℝ) * (2 * ((u : ℝ) / 192))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Nat.cast_nonneg L)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg L)
    rw [hl₁_norm, ← mul_assoc] at h1
    dsimp only [X_bd]
    linarith only [h1, hterm1, hterm2,
      show (L : ℝ) * ((R : ℝ) * Real.log (A₁' : ℝ) + (S : ℝ) * (2 * Real.log (A₂' : ℝ))) =
        (L : ℝ) * ((R : ℝ) * Real.log (A₁' : ℝ)) + (L : ℝ) * ((S : ℝ) * (2 * Real.log (A₂' : ℝ))) by
        ring]
  set Y_bd : ℝ := (L : ℝ) * ‖lam_c‖ * (S : ℝ)
  have hdet_up := complex_interpolation_det_upper hK_ge1 (by omega : 1 ≤ L)
    z_c hZ_pos hz_bound sCol (Nat.cast_nonneg S) hs_bound hX_le (le_refl Y_bd)
    (by norm_num : (1 : ℝ) < 3)
  -- Take logarithms of `1 ≤ ((A₁'^(L R) * A₂'^(L S))^N) * ‖M_an.det‖` and derive `< 0`!
  have hlog_ge0 : (0 : ℝ) ≤ Real.log (((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) ^ N *
      ((N.factorial : ℝ) * Z_bd ^ (N * (K - 1) / 2) *
        Real.exp ((N : ℝ) * 3 * X_bd + (N : ℝ) * (3 : ℝ) ^ N * Y_bd -
          (N : ℝ) * ((N : ℝ) - (K : ℝ)) / 2 * Real.log 3))) := by
    have hle := h1_le_det.trans (mul_le_mul_of_nonneg_left hdet_up (by positivity))
    simpa only [Real.log_one] using Real.log_le_log zero_lt_one hle
  -- Bound the log RHS strictly below `0`.
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hZ_le_B : Z_bd ≤ 4 * ((b₁ + b₂ : ℕ) : ℝ) * (L : ℝ) * (u : ℝ) * (v : ℝ) := by
    have hR_r : (R : ℝ) = 4 * (L : ℝ) * (u : ℝ) := by simp only [R, R₀]; push_cast; ring
    have hS_r : (S : ℝ) = 4 * (L : ℝ) * (v : ℝ) := by simp only [S, S₀]; push_cast; ring
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge1
    have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge1
    dsimp only [Z_bd]
    rw [hR_r, hS_r]
    push_cast
    have h1 : (b₂ : ℝ) * (4 * (L : ℝ) * (u : ℝ)) ≤ (b₂ : ℝ) * (4 * (L : ℝ) * (u : ℝ) * (v : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact le_mul_of_one_le_right (by positivity) hv1
    have h2 : (b₁ : ℝ) * (4 * (L : ℝ) * (v : ℝ)) ≤ (b₁ : ℝ) * (4 * (L : ℝ) * (u : ℝ) * (v : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc
        4 * (L : ℝ) * (v : ℝ) = (4 * (L : ℝ) * (v : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (4 * (L : ℝ) * (v : ℝ)) * (u : ℝ) := mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ = 4 * (L : ℝ) * (u : ℝ) * (v : ℝ) := by ring
    linarith
  set B_Z : ℝ := 4 * ((b₁ + b₂ : ℕ) : ℝ) * (L : ℝ) * (u : ℝ) * (v : ℝ)
  have hBZ_ge1 : 1 ≤ B_Z := by
    have hnat : 1 ≤ 4 * (b₁ + b₂) * L * u * v :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (by omega))
        (by omega)) hu_ge1) hv_ge1
    dsimp only [B_Z]; exact_mod_cast hnat
  have hY_bound : (3 : ℝ) ^ N * Y_bd ≤ 1 := by
    have hlam_le : ‖lam_c‖ ≤ (3 : ℝ) ^ (-(2 * (N : ℝ))) := by
      dsimp only [lam_c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact (div_le_self (abs_nonneg Λ) (Nat.one_le_cast.mpr hb₂)).trans hlt.le
    have hLS_le : (L : ℝ) * (S : ℝ) ≤ 2 * (N : ℝ) := by
      have hS_r : (S : ℝ) = 4 * (L : ℝ) * (v : ℝ) := by simp only [S, S₀]; push_cast; ring
      have hN_r : (N : ℝ) = 2 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) := by
        simp only [N, K]; push_cast; ring
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge1
      rw [hS_r, hN_r]
      have hpos : (0 : ℝ) ≤ 4 * (L : ℝ) ^ 2 * (v : ℝ) := by positivity
      calc
        (L : ℝ) * (4 * (L : ℝ) * (v : ℝ)) = 4 * (L : ℝ) ^ 2 * (v : ℝ) * 1 := by ring
        _ ≤ 4 * (L : ℝ) ^ 2 * (v : ℝ) * (u : ℝ) := mul_le_mul_of_nonneg_left hu1 hpos
        _ = 2 * (2 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ)) := by ring
    have h2N_lt : 2 * (N : ℝ) < (3 : ℝ) ^ N := by
      exact_mod_cast two_mul_lt_three_pow_cplx N (by omega)
    have h3pow_eq : (3 : ℝ) ^ N * (3 : ℝ) ^ (-(2 * (N : ℝ))) = ((3 : ℝ) ^ N)⁻¹ := by
      rw [← Real.rpow_natCast (3 : ℝ) N, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        show (N : ℝ) + -(2 * (N : ℝ)) = -(N : ℝ) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
    calc
      (3 : ℝ) ^ N * Y_bd = (3 : ℝ) ^ N * ((L : ℝ) * (S : ℝ) * ‖lam_c‖) := by
        dsimp only [Y_bd]; ring
      _ ≤ (3 : ℝ) ^ N * ((2 * (N : ℝ)) * (3 : ℝ) ^ (-(2 * (N : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hLS_le hlam_le (norm_nonneg _) (by positivity)
      _ = (2 * (N : ℝ)) * ((3 : ℝ) ^ N * (3 : ℝ) ^ (-(2 * (N : ℝ)))) := by ring
      _ = (2 * (N : ℝ)) * ((3 : ℝ) ^ N)⁻¹ := by rw [h3pow_eq]
      _ ≤ (3 : ℝ) ^ N * ((3 : ℝ) ^ N)⁻¹ :=
        mul_le_mul_of_nonneg_right h2N_lt.le (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hlog_expand :
      Real.log (((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) ^ N *
        ((N.factorial : ℝ) * Z_bd ^ (N * (K - 1) / 2) *
          Real.exp ((N : ℝ) * 3 * X_bd + (N : ℝ) * (3 : ℝ) ^ N * Y_bd -
            (N : ℝ) * ((N : ℝ) - (K : ℝ)) / 2 * Real.log 3))) ≤
      (N : ℝ) * ((L : ℝ) * (R : ℝ) * Real.log (A₁' : ℝ) +
        (L : ℝ) * (S : ℝ) * Real.log (A₂' : ℝ) +
        Real.log (N : ℝ) + ((K : ℝ) / 2) * Real.log B_Z +
        3 * X_bd + (3 : ℝ) ^ N * Y_bd -
        ((N : ℝ) - (K : ℝ)) / 2 * Real.log 3) := by
    have hfact_le : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    have hlog_fact : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos N)) hfact_le
      rwa [Real.log_pow] at h1
    have hlog_Z : ((N * (K - 1) / 2 : ℕ) : ℝ) * Real.log Z_bd ≤
        (N : ℝ) * ((K : ℝ) / 2) * Real.log B_Z := by
      have h1 : Real.log Z_bd ≤ Real.log B_Z := Real.log_le_log hZ_pos hZ_le_B
      have h2 : ((N * (K - 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) * ((K : ℝ) / 2) := by
        have hnat : 2 * (N * (K - 1) / 2) ≤ N * K := by
          have := Nat.mul_div_le (N * (K - 1)) 2
          have := Nat.mul_le_mul_left N (Nat.sub_le K 1); omega
        have hr : (2 : ℝ) * ((N * (K - 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) * (K : ℝ) := by exact_mod_cast hnat
        linarith
      calc
        ((N * (K - 1) / 2 : ℕ) : ℝ) * Real.log Z_bd
          ≤ ((N * (K - 1) / 2 : ℕ) : ℝ) * Real.log B_Z :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) * ((K : ℝ) / 2) * Real.log B_Z :=
            mul_le_mul_of_nonneg_right h2 (Real.log_nonneg hBZ_ge1)
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    linarith
  -- Now prove the inner parenthesis is strictly `< 0`!
  have hinner_neg :
      (L : ℝ) * (R : ℝ) * Real.log (A₁' : ℝ) +
      (L : ℝ) * (S : ℝ) * Real.log (A₂' : ℝ) +
      Real.log (N : ℝ) + ((K : ℝ) / 2) * Real.log B_Z +
      3 * X_bd + (3 : ℝ) ^ N * Y_bd -
      ((N : ℝ) - (K : ℝ)) / 2 * Real.log 3 < 0 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hL6_r : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge6
    have hu1_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge1
    have hv1_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge1
    have hLuv_ge6 : (6 : ℝ) ≤ (L : ℝ) * (u : ℝ) * (v : ℝ) := by
      exact_mod_cast (show 6 ≤ L * u * v from Nat.mul_le_mul (Nat.mul_le_mul hL_ge6 hu_ge1) hv_ge1)
    have hR_r : (R : ℝ) = 4 * (L : ℝ) * (u : ℝ) := by simp only [R, R₀]; push_cast; ring
    have hS_r : (S : ℝ) = 4 * (L : ℝ) * (v : ℝ) := by simp only [S, S₀]; push_cast; ring
    -- Term 1: `L * R * log A₁' ≤ L² u v / 24`.
    have hT1 : (L : ℝ) * (R : ℝ) * Real.log (A₁' : ℝ) ≤ (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) / 24 := by
      rw [hR_r]
      have := mul_le_mul_of_nonneg_left (show Real.log (A₁' : ℝ) ≤ (v : ℝ) / 96 by linarith only [hv_bound])
        (by positivity : (0 : ℝ) ≤ (L : ℝ) * (4 * (L : ℝ) * (u : ℝ)))
      linarith only [this]
    -- Term 2: `L * S * log A₂' ≤ L² u v / 48`.
    have hT2 : (L : ℝ) * (S : ℝ) * Real.log (A₂' : ℝ) ≤ (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) / 48 := by
      rw [hS_r]
      have := mul_le_mul_of_nonneg_left (show Real.log (A₂' : ℝ) ≤ (u : ℝ) / 192 by linarith only [hu_bound])
        (by positivity : (0 : ℝ) ≤ (L : ℝ) * (4 * (L : ℝ) * (v : ℝ)))
      linarith only [this]
    -- Term 3+4: `log N + (K/2) * log B_Z ≤ L² u v / 8 - L u v`.
    have hT34 : Real.log (N : ℝ) + ((K : ℝ) / 2) * Real.log B_Z ≤
        (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) / 8 - (L : ℝ) * (u : ℝ) * (v : ℝ) := by
      have hK_half : (K : ℝ) / 2 = (L : ℝ) * (u : ℝ) * (v : ℝ) := by
        simp only [K]; push_cast; ring
      have hlogN_le : Real.log (N : ℝ) ≤
          (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (2 * (L : ℝ) * (u : ℝ) * (v : ℝ)) := by
        have hNeq : (N : ℝ) = (2 * (u : ℝ) * (v : ℝ)) * (L : ℝ) ^ 2 := by
          simp only [N, K]; push_cast; ring
        have h2Luv : 2 * (L : ℝ) * (u : ℝ) * (v : ℝ) = (2 * (u : ℝ) * (v : ℝ)) * (L : ℝ) := by ring
        rw [hNeq, Real.log_mul (by positivity) (by positivity), Real.log_pow,
          h2Luv, Real.log_mul (by positivity) hL_pos.ne']
        have h2uv_ge1 : (1 : ℝ) ≤ 2 * (u : ℝ) * (v : ℝ) := by
          exact_mod_cast (show 1 ≤ 2 * u * v from Nat.mul_pos (Nat.mul_pos (by decide) hu_ge1) hv_ge1)
        have hlog2uv_nn : 0 ≤ Real.log (2 * (u : ℝ) * (v : ℝ)) := Real.log_nonneg h2uv_ge1
        have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by linarith only [hL6_r])
        have ha : Real.log (2 * (u : ℝ) * (v : ℝ)) ≤
            (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (2 * (u : ℝ) * (v : ℝ)) :=
          le_mul_of_one_le_left hlog2uv_nn (by linarith only [hLuv_ge6])
        have hb : (2 : ℝ) * Real.log (L : ℝ) ≤ (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (L : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hLuv_ge6]) hlogL_nn
        push_cast at ha hb ⊢
        linarith only [ha, hb]
      have hsum_logs : Real.log (2 * (L : ℝ) * (u : ℝ) * (v : ℝ)) + Real.log B_Z ≤
          (L : ℝ) / 8 - 1 := by
        have hprod_eq : (2 * (L : ℝ) * (u : ℝ) * (v : ℝ)) * B_Z =
            (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) * (L : ℝ) ^ 2 := by
          dsimp only [B_Z]; ring
        rw [← Real.log_mul (by positivity) (by positivity), hprod_eq,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have hlogL := log_le_div_add_log_cplx hL_pos (by norm_num : (0 : ℝ) < 32)
        simp only [Nat.cast_ofNat]
        linarith only [hL_bound, hlogL]
      rw [hK_half]
      have hpos : 0 < (L : ℝ) * (u : ℝ) * (v : ℝ) := by positivity
      calc
        Real.log (N : ℝ) + (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log B_Z
          ≤ (L : ℝ) * (u : ℝ) * (v : ℝ) * (Real.log (2 * (L : ℝ) * (u : ℝ) * (v : ℝ)) + Real.log B_Z) := by
            linarith only [hlogN_le]
        _ ≤ (L : ℝ) * (u : ℝ) * (v : ℝ) * ((L : ℝ) / 8 - 1) :=
            mul_le_mul_of_nonneg_left hsum_logs hpos.le
        _ = (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) / 8 - (L : ℝ) * (u : ℝ) * (v : ℝ) := by ring
    -- Term 5: `3 * X_bd = L² u v / 4`.
    have hT5 : 3 * X_bd = (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) / 4 := by
      dsimp only [X_bd]; ring
    -- Negative term: `((N - K) / 2) * log 3 > (5 / 6) * L² u v`.
    have hNeg : (5 / 6 : ℝ) * ((L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ)) <
        ((N : ℝ) - (K : ℝ)) / 2 * Real.log 3 := by
      have hNK_eq : ((N : ℝ) - (K : ℝ)) / 2 = (L : ℝ) * ((L : ℝ) - 1) * (u : ℝ) * (v : ℝ) := by
        simp only [N, K]; push_cast; ring
      rw [hNK_eq]
      have h1 : (5 / 6 : ℝ) * (L : ℝ) ≤ (L : ℝ) - 1 := by linarith only [hL6_r]
      have hpos_Luv : 0 < (L : ℝ) * (u : ℝ) * (v : ℝ) := by positivity
      have h2 : (5 / 6 : ℝ) * ((L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ)) ≤
          (L : ℝ) * ((L : ℝ) - 1) * (u : ℝ) * (v : ℝ) := by
        calc
          (5 / 6 : ℝ) * ((L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ))
            = ((5 / 6 : ℝ) * (L : ℝ)) * ((L : ℝ) * (u : ℝ) * (v : ℝ)) := by ring
          _ ≤ ((L : ℝ) - 1) * ((L : ℝ) * (u : ℝ) * (v : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hpos_Luv.le
          _ = (L : ℝ) * ((L : ℝ) - 1) * (u : ℝ) * (v : ℝ) := by ring
      have hpos_NK : 0 < (L : ℝ) * ((L : ℝ) - 1) * (u : ℝ) * (v : ℝ) :=
        mul_pos (mul_pos (mul_pos hL_pos (by linarith only [hL6_r])) (by linarith only [hu1_r]))
          (by linarith only [hv1_r])
      exact lt_of_le_of_lt h2 (lt_mul_of_one_lt_right hpos_NK one_lt_log_three_cplx)
    have hL2uv_pos : 0 < (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (pow_pos (by omega : 0 < L) 2) hu_ge1) hv_ge1
    linarith only [hT1, hT2, hT34, hT5, hY_bound, hNeg, hLuv_ge6, hL2uv_pos]
  have hlog_neg := hlog_expand.trans_lt (mul_neg_of_pos_of_neg hN_pos hinner_neg)
  linarith only [hlog_ge0, hlog_neg]

/-- **HEADLINE UNCONDITIONAL ARCHIMEDEAN 2-LOGARITHM LOWER BOUND**:
for ALL positive `a₁, c₁, a₂, c₂, b₁, b₂` with `(a₁ / c₁) ^ b₁ ≠ (a₂ / c₂) ^ b₂`
(removing coprimality and multiplicative-independence hypotheses!):
`3 ^ (-(2 * archN (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ)) ≤ |b₁ * log (a₁/c₁) - b₂ * log (a₂/c₂)|`. -/
theorem real_two_log_lower_explicit
    {a₁ c₁ a₂ c₂ b₁ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hne : ((a₁ : ℚ) / c₁) ^ b₁ ≠ ((a₂ : ℚ) / c₂) ^ b₂) :
    (3 : ℝ) ^ (-(2 * (archN (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ))) ≤
      |(b₁ : ℝ) * Real.log ((a₁ : ℝ) / (c₁ : ℝ)) -
        (b₂ : ℝ) * Real.log ((a₂ : ℝ) / (c₂ : ℝ))| := by
  set A₁ := max a₁ c₁
  set A₂ := max a₂ c₂
  set A₁' := max A₁ 2
  set A₂' := max A₂ 2
  set α₁_q : ℚ := (a₁ : ℚ) / c₁
  set α₂_q : ℚ := (a₂ : ℚ) / c₂
  set α₁_r : ℝ := (a₁ : ℝ) / c₁
  set α₂_r : ℝ := (a₂ : ℝ) / c₂
  set Λ : ℝ := (b₁ : ℝ) * Real.log α₁_r - (b₂ : ℝ) * Real.log α₂_r
  by_cases hind : ∀ r s : ℤ, α₁_q ^ r * α₂_q ^ s = 1 → r = 0 ∧ s = 0
  · -- Multiplicatively independent: divide `(b₁, b₂)` by `d = Nat.gcd b₁ b₂`.
    set d := Nat.gcd b₁ b₂
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b₂ hb₁
    set b₁' := b₁ / d
    set b₂' := b₂ / d
    have hb₁_eq : b₁ = d * b₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₂)).symm
    have hb₂_eq : b₂ = d * b₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₂)).symm
    have hb₁'_pos : 0 < b₁' := Nat.pos_of_mul_pos_left (hb₁_eq ▸ hb₁)
    have hb₂'_pos : 0 < b₂' := Nat.pos_of_mul_pos_left (hb₂_eq ▸ hb₂)
    have hcop' : Nat.Coprime b₁' b₂' := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcore := real_two_log_indep_coprime_lower ha₁ hc₁ ha₂ hc₂ hb₁'_pos hb₂'_pos hcop' hind
    have hN_le : archN A₁ A₂ b₁' b₂' ≤ archN A₁ A₂ b₁ b₂ := by
      simp only [archN]
      gcongr
      simp only [archL]
      refine Nat.add_le_add_right (Nat.ceil_mono ?_) 6
      have hb_le : b₁' + b₂' ≤ b₁ + b₂ := add_le_add (Nat.div_le_self b₁ d) (Nat.div_le_self b₂ d)
      have hu1 : (1 : ℝ) ≤ (archU A₂ : ℝ) := by simp [archU]
      have hv1 : (1 : ℝ) ≤ (archV A₁ : ℝ) := by simp [archV]
      have hpos' : (0 : ℝ) < ((b₁' + b₂' : ℕ) : ℝ) := by exact_mod_cast (show 0 < b₁' + b₂' by omega)
      have hlog_le : Real.log (8 * ((b₁' + b₂' : ℕ) : ℝ) * (archU A₂ : ℝ) ^ 2 * (archV A₁ : ℝ) ^ 2) ≤
          Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (archU A₂ : ℝ) ^ 2 * (archV A₁ : ℝ) ^ 2) := by
        refine Real.log_le_log (by positivity) ?_
        have hbr : ((b₁' + b₂' : ℕ) : ℝ) ≤ ((b₁ + b₂ : ℕ) : ℝ) := by exact_mod_cast hb_le
        gcongr
      linarith
    have h3_le : (3 : ℝ) ^ (-(2 * (archN A₁ A₂ b₁ b₂ : ℝ))) ≤
        (3 : ℝ) ^ (-(2 * (archN A₁ A₂ b₁' b₂' : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (archN A₁ A₂ b₁' b₂' : ℝ) ≤ (archN A₁ A₂ b₁ b₂ : ℝ) := by exact_mod_cast hN_le
      linarith
    have hΛ_eq : |Λ| = (d : ℝ) * |(b₁' : ℝ) * Real.log α₁_r - (b₂' : ℝ) * Real.log α₂_r| := by
      have h1 : Λ = (d : ℝ) * ((b₁' : ℝ) * Real.log α₁_r - (b₂' : ℝ) * Real.log α₂_r) := by
        dsimp only [Λ]; rw [hb₁_eq, hb₂_eq]; push_cast; ring
      rw [h1, abs_mul, abs_of_pos (Nat.cast_pos.mpr hd_pos)]
    rw [hΛ_eq]
    exact (h3_le.trans hcore).trans (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hd_pos))
  · -- Multiplicatively dependent: `|Λ| ≥ (max A₁' A₂') ^ (-2) ≥ 3 ^ (-2 * N)`.
    push Not at hind
    obtain ⟨r, s, hrs_eq, hrs_ne⟩ := hind
    have hN_ge_v : archV A₁ ≤ archN A₁ A₂ b₁ b₂ := by
      simp only [archN]
      have hL6 : 6 ≤ archL A₁ A₂ b₁ b₂ := by simp [archL]
      have hu1 : 1 ≤ archU A₂ := by simp [archU]
      have h1 : 1 ≤ 2 * (archL A₁ A₂ b₁ b₂) ^ 2 * archU A₂ := by nlinarith
      exact Nat.le_mul_of_pos_left _ h1
    have hN_ge_u : archU A₂ ≤ archN A₁ A₂ b₁ b₂ := by
      simp only [archN]
      have hL6 : 6 ≤ archL A₁ A₂ b₁ b₂ := by simp [archL]
      have hv1 : 1 ≤ archV A₁ := by simp [archV]
      have h1 : 1 ≤ 2 * (archL A₁ A₂ b₁ b₂) ^ 2 := by nlinarith
      calc archU A₂ ≤ (2 * (archL A₁ A₂ b₁ b₂) ^ 2) * archU A₂ := Nat.le_mul_of_pos_left _ h1
        _ ≤ 2 * (archL A₁ A₂ b₁ b₂) ^ 2 * archU A₂ * archV A₁ := Nat.le_mul_of_pos_right _ hv1
    have hA1sq_le : ((A₁' : ℝ) ^ 2)⁻¹ ≥ (3 : ℝ) ^ (-(2 * (archN A₁ A₂ b₁ b₂ : ℝ))) := by
      have hv_bd : 96 * Real.log (A₁' : ℝ) ≤ (archV A₁ : ℝ) := archV_ge_cplx A₁
      have hlog_le : Real.log ((A₁' : ℝ) ^ 2) ≤ 2 * (archN A₁ A₂ b₁ b₂ : ℝ) * Real.log 3 := by
        rw [Real.log_pow]
        have h2le : (2 : ℝ) ≤ (A₁' : ℝ) := by exact_mod_cast le_max_right A₁ 2
        have hA1_pos : 0 < Real.log (A₁' : ℝ) := Real.log_pos (by linarith)
        have hvr : (archV A₁ : ℝ) ≤ (archN A₁ A₂ b₁ b₂ : ℝ) := by exact_mod_cast hN_ge_v
        have h1 : Real.log (A₁' : ℝ) ≤ (archN A₁ A₂ b₁ b₂ : ℝ) := by linarith
        have h2 := mul_le_mul_of_nonneg_left one_lt_log_three_cplx.le (Nat.cast_nonneg (archN A₁ A₂ b₁ b₂))
        push_cast; linarith
      have hpow : (A₁' : ℝ) ^ 2 ≤ (3 : ℝ) ^ (2 * (archN A₁ A₂ b₁ b₂ : ℝ)) := by
        have hA1_pos : (0 : ℝ) < (A₁' : ℝ) := by
          exact_mod_cast (show 0 < A₁' by omega)
        rw [← Real.exp_log (pow_pos hA1_pos 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm (Real.log 3)]
        exact Real.exp_le_exp.mpr hlog_le
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      exact inv_anti₀ (by
        have hA1_pos : (0 : ℝ) < (A₁' : ℝ) := by exact_mod_cast (show 0 < A₁' by omega)
        exact pow_pos hA1_pos 2) hpow
    have hA2_le : ((A₂' : ℝ))⁻¹ ≥ (3 : ℝ) ^ (-(2 * (archN A₁ A₂ b₁ b₂ : ℝ))) := by
      have hu_bd : 192 * Real.log (A₂' : ℝ) ≤ (archU A₂ : ℝ) := archU_ge_cplx A₂
      have hlog_le : Real.log (A₂' : ℝ) ≤ 2 * (archN A₁ A₂ b₁ b₂ : ℝ) * Real.log 3 := by
        have h2le : (2 : ℝ) ≤ (A₂' : ℝ) := by exact_mod_cast le_max_right A₂ 2
        have hA2_pos : 0 < Real.log (A₂' : ℝ) := Real.log_pos (by linarith)
        have hur : (archU A₂ : ℝ) ≤ (archN A₁ A₂ b₁ b₂ : ℝ) := by exact_mod_cast hN_ge_u
        have h2 := mul_le_mul_of_nonneg_left one_lt_log_three_cplx.le (Nat.cast_nonneg (archN A₁ A₂ b₁ b₂))
        linarith
      have hpow : (A₂' : ℝ) ≤ (3 : ℝ) ^ (2 * (archN A₁ A₂ b₁ b₂ : ℝ)) := by
        have hA2_pos : (0 : ℝ) < (A₂' : ℝ) := by exact_mod_cast (show 0 < A₂' by omega)
        rw [← Real.exp_log hA2_pos,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm (Real.log 3)]
        exact Real.exp_le_exp.mpr hlog_le
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      exact inv_anti₀ (by exact_mod_cast (show 0 < A₂' by omega)) hpow
    by_cases h1 : a₁ = c₁
    · have h2 : a₂ ≠ c₂ := by
        intro h2eq
        apply hne
        simp [α₁_q, α₂_q, h1, h2eq, Nat.cast_ne_zero.mpr hc₁.ne', Nat.cast_ne_zero.mpr hc₂.ne']
      have hlog1 : Real.log α₁_r = 0 := by
        simp [α₁_r, h1, Nat.cast_ne_zero.mpr hc₁.ne']
      have hΛeq : |Λ| = (b₂ : ℝ) * |Real.log α₂_r| := by
        simp [Λ, hlog1, abs_mul, abs_of_pos (Nat.cast_pos (α := ℝ).mpr hb₂)]
      rw [hΛeq]
      have hlog2 := inv_max_le_abs_log_div_cplx ha₂ hc₂ h2
      have hinv_le : ((A₂' : ℝ))⁻¹ ≤ ((max a₂ c₂ : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast (show 0 < max a₂ c₂ by omega))
          (by exact_mod_cast le_max_left A₂ 2)
      exact (hA2_le.trans (hinv_le.trans hlog2)).trans
        (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hb₂))
    by_cases h2 : a₂ = c₂
    · have hlog2 : Real.log α₂_r = 0 := by
        simp [α₂_r, h2, Nat.cast_ne_zero.mpr hc₂.ne']
      have hΛeq : |Λ| = (b₁ : ℝ) * |Real.log α₁_r| := by
        simp [Λ, hlog2, abs_mul, abs_of_pos (Nat.cast_pos (α := ℝ).mpr hb₁)]
      rw [hΛeq]
      have hlog1 := inv_max_le_abs_log_div_cplx ha₁ hc₁ h1
      have hA1le : (A₁ : ℝ) ≤ (A₁' : ℝ) := by exact_mod_cast le_max_left A₁ 2
      have hA1sq : (A₁' : ℝ) ≤ (A₁' : ℝ) ^ 2 := by
        have hA1ge1 : (1 : ℝ) ≤ (A₁' : ℝ) := by exact_mod_cast (show 1 ≤ A₁' by omega)
        calc (A₁' : ℝ) = (A₁' : ℝ) * 1 := (mul_one _).symm
          _ ≤ (A₁' : ℝ) * (A₁' : ℝ) := mul_le_mul_of_nonneg_left hA1ge1 (by linarith)
          _ = (A₁' : ℝ) ^ 2 := (sq _).symm
      have hinv_le : ((A₁' : ℝ) ^ 2)⁻¹ ≤ ((max a₁ c₁ : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast (show 0 < max a₁ c₁ by omega)) (hA1le.trans hA1sq)
      exact (hA1sq_le.trans (hinv_le.trans hlog1)).trans
        (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hb₁))
    -- Both `a₁ ≠ c₁` and `a₂ ≠ c₂`.
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hs_ne : s ≠ 0 := hrs_ne hr0
      rw [hr0, zpow_zero, one_mul] at hrs_eq
      have hα₂_pos : 0 < α₂_q := div_pos (Nat.cast_pos.mpr ha₂) (Nat.cast_pos.mpr hc₂)
      have hα₂_ne1 : α₂_q ≠ 1 := fun heq ↦
        h2 (by
          have : (a₂ : ℚ) = (c₂ : ℚ) := (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hc₂.ne')).mp heq
          exact_mod_cast this)
      have hpow : α₂_q ^ s.natAbs = 1 := by
        cases s with
        | ofNat m => simpa using hrs_eq
        | negSucc m => rw [zpow_negSucc, inv_eq_one] at hrs_eq; simpa using hrs_eq
      rcases lt_or_gt_of_ne hα₂_ne1 with hlt | hgt
      · exact ne_of_lt (pow_lt_one₀ hα₂_pos.le hlt (Int.natAbs_ne_zero.mpr hs_ne)) hpow
      · exact ne_of_gt (one_lt_pow₀ hgt (Int.natAbs_ne_zero.mpr hs_ne)) hpow
    have hex_q : ∃ q : ℕ, q.Prime ∧ a₁.factorization q ≠ c₁.factorization q := by
      by_contra h; push Not at h; apply h1
      exact Nat.eq_of_factorization_eq ha₁.ne' hc₁.ne' fun q ↦ by
        by_cases hq : q.Prime
        · exact h q hq
        · rw [Nat.factorization_eq_zero_of_not_prime a₁ hq,
            Nat.factorization_eq_zero_of_not_prime c₁ hq]
    obtain ⟨q, hq_prime, hq_diff⟩ := hex_q
    set e₁ : ℤ := (a₁.factorization q : ℤ) - (c₁.factorization q : ℤ)
    set e₂ : ℤ := (a₂.factorization q : ℤ) - (c₂.factorization q : ℤ)
    have he₁_ne : e₁ ≠ 0 := by omega
    have hre_se : r * e₁ + s * e₂ = 0 := by
      have hval_zpow : ∀ {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (k : ℤ),
          ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ((a : ℚ) / c) ^ k = (u : ℚ) / v ∧
            ((u.factorization q : ℤ) - (v.factorization q : ℤ)) =
              k * ((a.factorization q : ℤ) - (c.factorization q : ℤ)) := by
        intro a c ha hc k
        cases k with
        | ofNat m =>
          refine ⟨a ^ m, c ^ m, pow_pos ha m, pow_pos hc m, by simp [div_pow], ?_⟩
          simp only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            Int.ofNat_eq_natCast]
          push_cast; ring
        | negSucc m =>
          refine ⟨c ^ (m + 1), a ^ (m + 1), pow_pos hc _, pow_pos ha _, by
            rw [zpow_negSucc, div_pow, inv_div]; simp, ?_⟩
          simp only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            Int.negSucc_eq]
          push_cast; ring
      obtain ⟨u₁, v₁, hu₁, hv₁, hq₁, hf₁⟩ := hval_zpow ha₁ hc₁ r
      obtain ⟨u₂, v₂, hu₂, hv₂, hq₂, hf₂⟩ := hval_zpow ha₂ hc₂ s
      rw [hq₁, hq₂, div_mul_div_comm, div_eq_one_iff_eq (by positivity)] at hrs_eq
      have hnat_eq : u₁ * u₂ = v₁ * v₂ := by exact_mod_cast hrs_eq
      have hfac := congrArg (fun n ↦ (n.factorization q : ℤ)) hnat_eq
      rw [Nat.factorization_mul hu₁.ne' hu₂.ne', Nat.factorization_mul hv₁.ne' hv₂.ne'] at hfac
      simp only [FunLike.coe_add, Pi.add_apply, Nat.cast_add] at hfac
      linarith
    have hlog_rel : (r : ℝ) * Real.log α₁_r + (s : ℝ) * Real.log α₂_r = 0 := by
      have h1r : α₁_r ^ r * α₂_r ^ s = 1 := by
        have := congrArg (algebraMap ℚ ℝ) hrs_eq
        simpa only [α₁_q, α₂_q, α₁_r, α₂_r, map_mul, map_zpow₀, map_div₀, map_natCast, map_one]
          using this
      have hα₁_pos : 0 < α₁_r := div_pos (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr hc₁)
      have hα₂_pos : 0 < α₂_r := div_pos (Nat.cast_pos.mpr ha₂) (Nat.cast_pos.mpr hc₂)
      have h2 := congrArg Real.log h1r
      rw [Real.log_mul (zpow_pos hα₁_pos r).ne' (zpow_pos hα₂_pos s).ne',
        Real.log_zpow, Real.log_zpow, Real.log_one] at h2
      exact h2
    have hlog_e : (e₁ : ℝ) * Real.log α₂_r = (e₂ : ℝ) * Real.log α₁_r := by
      have hmul : (r : ℝ) * ((e₁ : ℝ) * Real.log α₂_r - (e₂ : ℝ) * Real.log α₁_r) = 0 := by
        have hre_r : (r : ℝ) * (e₁ : ℝ) = -(s : ℝ) * (e₂ : ℝ) := by
          have : ((r * e₁ + s * e₂ : ℤ) : ℝ) = 0 := by rw [hre_se, Int.cast_zero]
          push_cast at this; linarith
        calc
          (r : ℝ) * ((e₁ : ℝ) * Real.log α₂_r - (e₂ : ℝ) * Real.log α₁_r)
            = ((r : ℝ) * (e₁ : ℝ)) * Real.log α₂_r - (e₂ : ℝ) * ((r : ℝ) * Real.log α₁_r) := by ring
          _ = (-(s : ℝ) * (e₂ : ℝ)) * Real.log α₂_r - (e₂ : ℝ) * ((r : ℝ) * Real.log α₁_r) := by
              rw [hre_r]
          _ = -(e₂ : ℝ) * ((r : ℝ) * Real.log α₁_r + (s : ℝ) * Real.log α₂_r) := by ring
          _ = 0 := by rw [hlog_rel, mul_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr hr_ne))
    set M : ℤ := (b₁ : ℤ) * e₁ - (b₂ : ℤ) * e₂
    have heΛ : (e₁ : ℝ) * Λ = (M : ℝ) * Real.log α₁_r := by
      dsimp only [Λ, M]; push_cast
      calc
        (e₁ : ℝ) * ((b₁ : ℝ) * Real.log α₁_r - (b₂ : ℝ) * Real.log α₂_r)
          = (b₁ : ℝ) * (e₁ : ℝ) * Real.log α₁_r - (b₂ : ℝ) * ((e₁ : ℝ) * Real.log α₂_r) := by ring
        _ = (b₁ : ℝ) * (e₁ : ℝ) * Real.log α₁_r - (b₂ : ℝ) * ((e₂ : ℝ) * Real.log α₁_r) := by
            rw [hlog_e]
        _ = ((b₁ : ℝ) * (e₁ : ℝ) - (b₂ : ℝ) * (e₂ : ℝ)) * Real.log α₁_r := by ring
    have hM_ne : M ≠ 0 := by
      intro hM0
      rw [hM0, Int.cast_zero, zero_mul] at heΛ
      have hΛ0 : Λ = 0 := (mul_eq_zero.mp heΛ).resolve_left (Int.cast_ne_zero.mpr he₁_ne)
      have hα₁_pos : 0 < α₁_r := div_pos (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr hc₁)
      have hα₂_pos : 0 < α₂_r := div_pos (Nat.cast_pos.mpr ha₂) (Nat.cast_pos.mpr hc₂)
      have hlog0 : Real.log (α₁_r ^ b₁ / α₂_r ^ b₂) = 0 := by
        rw [Real.log_div (pow_pos hα₁_pos _).ne' (pow_pos hα₂_pos _).ne',
          Real.log_pow, Real.log_pow]
        exact hΛ0
      have hdiv1 : α₁_r ^ b₁ / α₂_r ^ b₂ = 1 := by
        have := congrArg Real.exp hlog0
        rwa [Real.exp_log (by positivity), Real.exp_zero] at this
      have hr_eq : α₁_r ^ b₁ = α₂_r ^ b₂ :=
        (div_eq_one_iff_eq (pow_pos hα₂_pos _).ne').mp hdiv1
      apply hne
      have hinj : Function.Injective (algebraMap ℚ ℝ) := RingHom.injective _
      apply hinj
      simpa only [α₁_q, α₂_q, α₁_r, α₂_r, map_pow, map_div₀, map_natCast] using hr_eq
    have hM_ge1 : (1 : ℝ) ≤ |(M : ℝ)| := by
      have : (1 : ℤ) ≤ |M| := Int.one_le_abs hM_ne
      exact_mod_cast this
    have he₁_abs : |(e₁ : ℝ)| ≤ (A₁' : ℝ) := by
      have hfac_le : ∀ n : ℕ, 0 < n → n.factorization q ≤ n := fun n hn ↦ by
        have h1 : q ^ n.factorization q ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n q)
        have h2 : n.factorization q ≤ 2 ^ n.factorization q := Nat.lt_two_pow_self.le
        have h3 : 2 ^ n.factorization q ≤ q ^ n.factorization q :=
          Nat.pow_le_pow_left hq_prime.two_le _
        omega
      have ha_le : (a₁.factorization q : ℝ) ≤ (A₁' : ℝ) := by
        exact_mod_cast (hfac_le a₁ ha₁).trans ((le_max_left a₁ c₁).trans (le_max_left A₁ 2))
      have hc_le : (c₁.factorization q : ℝ) ≤ (A₁' : ℝ) := by
        exact_mod_cast (hfac_le c₁ hc₁).trans ((le_max_right a₁ c₁).trans (le_max_left A₁ 2))
      have heq : (e₁ : ℝ) = (a₁.factorization q : ℝ) - (c₁.factorization q : ℝ) := by simp [e₁]
      rw [heq, abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (a₁.factorization q),
        Nat.cast_nonneg (α := ℝ) (c₁.factorization q)]
    have he₁_pos : (0 : ℝ) < |(e₁ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr he₁_ne)
    have hlog1 := inv_max_le_abs_log_div_cplx ha₁ hc₁ h1
    have hinv_A1 : ((A₁' : ℝ))⁻¹ ≤ ((max a₁ c₁ : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (show 0 < max a₁ c₁ by omega))
        (by exact_mod_cast le_max_left A₁ 2)
    have hΛ_ge : ((A₁' : ℝ) ^ 2)⁻¹ ≤ |Λ| := by
      have habs := congrArg abs heΛ
      rw [abs_mul, abs_mul] at habs
      have h1' : (1 : ℝ) * ((A₁' : ℝ))⁻¹ ≤ |(e₁ : ℝ)| * |Λ| := by
        rw [habs]
        exact mul_le_mul hM_ge1 (hinv_A1.trans hlog1) (by positivity) (by positivity)
      have h2' : ((A₁' : ℝ))⁻¹ ≤ (A₁' : ℝ) * |Λ| := by
        have hle := h1'.trans (mul_le_mul_of_nonneg_right he₁_abs (abs_nonneg Λ))
        linarith
      have hA1_pos : (0 : ℝ) < (A₁' : ℝ) := by exact_mod_cast (show 0 < A₁' by omega)
      calc
        ((A₁' : ℝ) ^ 2)⁻¹ = ((A₁' : ℝ))⁻¹ * ((A₁' : ℝ))⁻¹ := by rw [sq, mul_inv]
        _ ≤ ((A₁' : ℝ))⁻¹ * ((A₁' : ℝ) * |Λ|) := mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = |Λ| := by field_simp [hA1_pos.ne']
    exact hA1sq_le.trans hΛ_ge

/-! ### Part 5 — Explicit Archimedean Power-Difference Lower Bound -/

/-- **Unconditional Explicit Archimedean Power-Difference Lower Bound**:
for positive `a₁, c₁, a₂, c₂, b₁, b₂` with `(a₁ / c₁)^b₁ ≠ (a₂ / c₂)^b₂`:
`max (a₁^b₁ c₂^b₂) (a₂^b₂ c₁^b₁) * (3 ^ (-(2 * archN (max a₁ c₁) (max a₂ c₂) b₁ b₂)) / 2) ≤`
`|a₁^b₁ c₂^b₂ - a₂^b₂ c₁^b₁|`. -/
theorem pow_diff_archimedean_lower_explicit
    {a₁ c₁ a₂ c₂ b₁ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hne : ((a₁ : ℚ) / c₁) ^ b₁ ≠ ((a₂ : ℚ) / c₂) ^ b₂) :
    max ((a₁ : ℝ) ^ b₁ * (c₂ : ℝ) ^ b₂) ((a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁) *
      ((3 : ℝ) ^ (-(2 * (archN (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ))) / 2) ≤
      |(a₁ : ℝ) ^ b₁ * (c₂ : ℝ) ^ b₂ - (a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁| := by
  set P : ℝ := (a₁ : ℝ) ^ b₁ * (c₂ : ℝ) ^ b₂
  set Q : ℝ := (a₂ : ℝ) ^ b₂ * (c₁ : ℝ) ^ b₁
  set δ : ℝ := (3 : ℝ) ^ (-(2 * (archN (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ)))
  have hP_pos : 0 < P := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have : (0 : ℝ) ≤ (archN (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ) := Nat.cast_nonneg _
    linarith)
  have hΛ_eq : (b₁ : ℝ) * Real.log ((a₁ : ℝ) / (c₁ : ℝ)) -
      (b₂ : ℝ) * Real.log ((a₂ : ℝ) / (c₂ : ℝ)) = Real.log (P / Q) := by
    have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) := Nat.cast_pos.mpr ha₁
    have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := Nat.cast_pos.mpr hc₁
    have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) := Nat.cast_pos.mpr ha₂
    have hc₂_pos : (0 : ℝ) < (c₂ : ℝ) := Nat.cast_pos.mpr hc₂
    rw [Real.log_div ha₁_pos.ne' hc₁_pos.ne', Real.log_div ha₂_pos.ne' hc₂_pos.ne',
      Real.log_div hP_pos.ne' hQ_pos.ne', Real.log_mul (pow_pos ha₁_pos _).ne' (pow_pos hc₂_pos _).ne',
      Real.log_mul (pow_pos ha₂_pos _).ne' (pow_pos hc₁_pos _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hlog_ge : δ ≤ |Real.log (P / Q)| := by
    rw [← hΛ_eq]
    exact real_two_log_lower_explicit ha₁ hc₁ ha₂ hc₂ hb₁ hb₂ hne
  have haux : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ y → δ ≤ Real.log (y / x) →
      y * (δ / 2) ≤ y - x := by
    intro x y hx hy _ hδ_log
    have h1 : 1 + δ ≤ y / x := by
      have hexp := Real.exp_le_exp.mpr hδ_log
      rw [Real.exp_log (div_pos hy hx)] at hexp
      exact (by linarith [Real.add_one_le_exp δ] : 1 + δ ≤ Real.exp δ).trans hexp
    have h2 : x / y ≤ (1 + δ)⁻¹ := by
      have := inv_anti₀ (by linarith : 0 < 1 + δ) h1
      rwa [inv_div] at this
    have h3 : δ / 2 ≤ 1 - x / y := by
      have h4 : δ / (1 + δ) = 1 - (1 + δ)⁻¹ := by field_simp [show (1 + δ) ≠ 0 by linarith]; ring
      have h5 : δ / 2 ≤ δ / (1 + δ) :=
        div_le_div_of_nonneg_left hδ_pos.le (by linarith) (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_left h3 hy.le
    have hrew : y * (1 - x / y) = y - x := by field_simp [hy.ne']
    rwa [hrew] at hmul
  rcases le_total Q P with hQP | hPQ
  · rw [max_eq_left hQP, abs_of_nonneg (by linarith)]
    have hdiv_ge1 : 1 ≤ P / Q := (one_le_div hQ_pos).mpr hQP
    rw [abs_of_nonneg (Real.log_nonneg hdiv_ge1)] at hlog_ge
    exact haux hQ_pos hP_pos hQP hlog_ge
  · rw [max_eq_right hPQ, abs_of_nonpos (by linarith)]
    have hdiv_le1 : P / Q ≤ 1 := (div_le_one hQ_pos).mpr hPQ
    rw [abs_of_nonpos (Real.log_nonpos (by positivity) hdiv_le1), ← Real.log_inv, inv_div] at hlog_ge
    have := haux hP_pos hQ_pos hPQ hlog_ge
    linarith

/-! ### Part 6 — Unconditional Pillai Finiteness & 2-Prime-Smooth OPN Component Bound -/

/-- **Log-Quadratic Inversion Lemma**:
if `1 ≤ x`, `0 ≤ C`, `0 ≤ D`, and `x ≤ C + D * (log x) ^ 2`, then `x ≤ 2 * C + 256 * D ^ 2`. -/
theorem le_of_le_add_mul_log_sq {x C D : ℝ} (hx : 1 ≤ x) (_hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : x ≤ C + D * (Real.log x) ^ 2) :
    x ≤ 2 * C + 256 * D ^ 2 := by
  have hx_pos : 0 < x := by linarith
  set s : ℝ := Real.sqrt (Real.sqrt x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hs2 : s ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hs4 : s ^ 4 = x := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [hs2]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlog_le : Real.log x ≤ 4 * s := by
    rw [← hs4, Real.log_pow]
    have h1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    push_cast; linarith
  have hlog_sq : (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg hx) hlog_le 2
    calc (Real.log x) ^ 2 ≤ (4 * s) ^ 2 := h1
      _ = 16 * s ^ 2 := by ring
      _ = 16 * Real.sqrt x := by rw [hs2]
  have hamgm : 16 * D * Real.sqrt x ≤ x / 2 + 128 * D ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt x - 16 * D) ^ 2 := sq_nonneg _
    have hrx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_pos.le
    nlinarith
  have hstep : x ≤ C + 16 * D * Real.sqrt x := by
    have := mul_le_mul_of_nonneg_left hlog_sq hD
    linarith
  linarith

/-- Explicit unconditional upper bound on `max m n` for `|a ^ m - b ^ n| ≤ k` (`a^m ≠ b^n`). -/
@[expose] noncomputable def powSubPowBound (a b k : ℕ) : ℝ :=
  let u : ℝ := (archU b : ℝ)
  let v : ℝ := (archV a : ℝ)
  let E₀ : ℝ := 16 * (Real.log (16 * u ^ 2 * v ^ 2) + 2 * Real.log 32 + 1) + 7
  let C : ℝ := 2 * Real.log (2 * (k : ℝ)) + 32 * u * v * E₀ ^ 2
  let D : ℝ := 8192 * u * v
  2 * C + 256 * D ^ 2

/-- **Unconditional Explicit Bound for `a ^ m - b ^ n = ±k` (Pillai's Equation)**:
for `2 ≤ a`, `2 ≤ b`, `1 ≤ k`, `1 ≤ m`, `1 ≤ n` with `a ^ m ≠ b ^ n` and
`|(a : ℝ) ^ m - (b : ℝ) ^ n| ≤ k`, we have `(max m n : ℝ) ≤ powSubPowBound a b k`. -/
theorem max_le_of_pow_sub_pow_eq_unconditional {a b k m n : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne : a ^ m ≠ b ^ n) (hdiff : |(a : ℝ) ^ m - (b : ℝ) ^ n| ≤ (k : ℝ)) :
    ((max m n : ℕ) : ℝ) ≤ powSubPowBound a b k := by
  have hne_q : ((a : ℚ) / (1 : ℕ)) ^ m ≠ ((b : ℚ) / (1 : ℕ)) ^ n := by
    intro h
    apply hne
    simp only [Nat.cast_one, div_one] at h
    exact_mod_cast h
  have hlow := pow_diff_archimedean_lower_explicit (by omega : 0 < a) (by decide : 0 < 1)
    (by omega : 0 < b) (by decide : 0 < 1) hm hn hne_q
  simp only [Nat.cast_one, one_pow, mul_one,
    show max a 1 = a by omega, show max b 1 = b by omega] at hlow
  set M : ℕ := max m n
  have hM1 : 1 ≤ M := le_trans hm (le_max_left m n)
  have hMr1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have h2M_le : (2 : ℝ) ^ M ≤ max ((a : ℝ) ^ m) ((b : ℝ) ^ n) := by
    rcases le_total m n with hmn | hnm
    · have hMeq : M = n := Nat.max_eq_right hmn
      rw [hMeq]
      exact (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb : (2 : ℝ) ≤ (b : ℝ)) n).trans
        (le_max_right _ _)
    · have hMeq : M = m := Nat.max_eq_left hnm
      rw [hMeq]
      exact (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ha : (2 : ℝ) ≤ (a : ℝ)) m).trans
        (le_max_left _ _)
  have h2M_upper : (2 : ℝ) ^ M ≤ 2 * (k : ℝ) * (3 : ℝ) ^ (2 * (archN a b m n : ℝ)) := by
    have h1 := (mul_le_mul_of_nonneg_right h2M_le (by positivity)).trans (hlow.trans hdiff)
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (2 * (archN a b m n : ℝ)) := by positivity
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ (2 * (archN a b m n : ℝ)))
    have hcancel : (2 : ℝ) ^ M * (((3 : ℝ) ^ (2 * (archN a b m n : ℝ)))⁻¹ * 2⁻¹) *
        (2 * (3 : ℝ) ^ (2 * (archN a b m n : ℝ))) = (2 : ℝ) ^ M := by
      field_simp [hpos3.ne']
    rw [hcancel] at h2
    linarith
  have hlog2M : (M : ℝ) * Real.log 2 ≤
      Real.log (2 * (k : ℝ)) + 2 * (archN a b m n : ℝ) * Real.log 3 := by
    have h1 := Real.log_le_log (by positivity) h2M_upper
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at h1
    exact h1
  set u : ℝ := (archU b : ℝ)
  set v : ℝ := (archV a : ℝ)
  have hu1 : (1 : ℝ) ≤ u := by simp [u, archU]
  have hv1 : (1 : ℝ) ≤ v := by simp [v, archV]
  set E₀ : ℝ := 16 * (Real.log (16 * u ^ 2 * v ^ 2) + 2 * Real.log 32 + 1) + 7
  have hu2v2_ge1 : (1 : ℝ) ≤ u ^ 2 * v ^ 2 := by
    have h1 : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ hu1
    have h2 : (1 : ℝ) ≤ v ^ 2 := one_le_pow₀ hv1
    nlinarith
  have hE₀_nn : 0 ≤ E₀ := by
    have h1 : 0 ≤ Real.log (16 * u ^ 2 * v ^ 2) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    dsimp only [E₀]; linarith
  have hL_le : (archL a b m n : ℝ) ≤ E₀ + 16 * Real.log (M : ℝ) := by
    set X := 16 * (Real.log (8 * ((m + n : ℕ) : ℝ) * u ^ 2 * v ^ 2) + 2 * Real.log 32 + 1)
    have hX_nn : 0 ≤ X := by
      have hmn2 : (2 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + n by omega)
      have h16 : (16 : ℝ) ≤ 8 * ((m + n : ℕ) : ℝ) := by linarith
      have hprod1 : (1 : ℝ) ≤ 8 * ((m + n : ℕ) : ℝ) * u ^ 2 * v ^ 2 := by
        calc (1 : ℝ) ≤ 16 * 1 := by norm_num
          _ ≤ (8 * ((m + n : ℕ) : ℝ)) * (u ^ 2 * v ^ 2) :=
              mul_le_mul h16 hu2v2_ge1 zero_le_one (by positivity)
          _ = 8 * ((m + n : ℕ) : ℝ) * u ^ 2 * v ^ 2 := by ring
      have h1 : 0 ≤ Real.log (8 * ((m + n : ℕ) : ℝ) * u ^ 2 * v ^ 2) := Real.log_nonneg hprod1
      have h2 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
      dsimp only [X]; linarith
    have hceil : (Nat.ceil X : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX_nn).le
    have hL_eq : (archL a b m n : ℝ) = (Nat.ceil X : ℝ) + 6 := by
      simp [archL, X, u, v]
    have hmn_le : ((m + n : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      have : m + n ≤ 2 * M := by omega
      exact_mod_cast this
    have hlog_mn : Real.log (8 * ((m + n : ℕ) : ℝ) * u ^ 2 * v ^ 2) ≤
        Real.log (16 * u ^ 2 * v ^ 2) + Real.log (M : ℝ) := by
      have h1 : 8 * ((m + n : ℕ) : ℝ) * u ^ 2 * v ^ 2 ≤ (16 * u ^ 2 * v ^ 2) * (M : ℝ) := by
        have hpos : 0 ≤ 8 * u ^ 2 * v ^ 2 := by positivity
        nlinarith
      have h2 := Real.log_le_log (by
        have : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n by omega)
        positivity) h1
      rw [Real.log_mul (by positivity : (16 * u ^ 2 * v ^ 2 : ℝ) ≠ 0) (by positivity : (M : ℝ) ≠ 0)] at h2
      exact h2
    rw [hL_eq]
    dsimp only [E₀, X] at hceil ⊢
    linarith
  have hLsq_le : (archL a b m n : ℝ) ^ 2 ≤ 2 * E₀ ^ 2 + 512 * (Real.log (M : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 2
    have h2 : (E₀ + 16 * Real.log (M : ℝ)) ^ 2 ≤ 2 * E₀ ^ 2 + 512 * (Real.log (M : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (E₀ - 16 * Real.log (M : ℝ))]
    exact hsq.trans h2
  have hN_le : (archN a b m n : ℝ) ≤
      4 * u * v * E₀ ^ 2 + 1024 * u * v * (Real.log (M : ℝ)) ^ 2 := by
    have hNeq : (archN a b m n : ℝ) = 2 * u * v * (archL a b m n : ℝ) ^ 2 := by
      simp only [archN, u, v]; push_cast; ring
    rw [hNeq]
    have hmul := mul_le_mul_of_nonneg_left hLsq_le (by positivity : (0 : ℝ) ≤ 2 * u * v)
    linarith
  have hM_ineq : (M : ℝ) ≤
      (2 * Real.log (2 * (k : ℝ)) + 32 * u * v * E₀ ^ 2) +
        (8192 * u * v) * (Real.log (M : ℝ)) ^ 2 := by
    have hlog2 : (1 / 2 : ℝ) * (M : ℝ) ≤ (M : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left half_lt_log_two_cplx.le (Nat.cast_nonneg M)
      linarith
    have hlog3 : 2 * (archN a b m n : ℝ) * Real.log 3 ≤ 4 * (archN a b m n : ℝ) := by
      have := mul_le_mul_of_nonneg_left log_three_lt_two_cplx.le
        (by positivity : (0 : ℝ) ≤ 2 * (archN a b m n : ℝ))
      linarith
    linarith
  have hC_nn : 0 ≤ 2 * Real.log (2 * (k : ℝ)) + 32 * u * v * E₀ ^ 2 := by
    have h2k : (2 : ℝ) ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
    have : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  exact le_of_le_add_mul_log_sq hMr1 hC_nn (by positivity) hM_ineq

/-- **Unconditional Finiteness of Pillai's Equation `|a ^ m - b ^ n| = k` (and `a ^ m - b ^ n = k`)**:
for ALL `2 ≤ a`, `2 ≤ b`, `1 ≤ k`, the solution set `{(m, n) ∈ ℕ × ℕ | |(a:ℤ)^m - b^n| = k}`
(and hence `{(m, n) ∈ ℕ × ℕ | (a:ℤ)^m - b^n = k}`) is **FINITE**. -/
theorem finite_setOf_pow_sub_pow_eq_unconditional {a b k : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 1 ≤ k) :
    {p : ℕ × ℕ | ((a : ℤ) ^ p.1 - (b : ℤ) ^ p.2).natAbs = k}.Finite ∧
    {p : ℕ × ℕ | (a : ℤ) ^ p.1 - (b : ℤ) ^ p.2 = (k : ℤ)}.Finite := by
  set B : ℕ := max (k + 1) (Nat.ceil (powSubPowBound a b k))
  have hsub1 : {p : ℕ × ℕ | ((a : ℤ) ^ p.1 - (b : ℤ) ^ p.2).natAbs = k} ⊆
      ((Finset.Iic B ×ˢ Finset.Iic B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨m, n⟩ hmem
    simp only [Set.mem_ofPred_eq] at hmem
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hbn : b ^ n ≤ k + 1 := by
        simp only [pow_zero] at hmem
        rw [← Nat.cast_pow] at hmem
        omega
      have hn_le : n ≤ k + 1 := by
        have h1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        have h2 : 2 ^ n ≤ b ^ n := Nat.pow_le_pow_left hb n
        omega
      exact ⟨by omega, hn_le.trans (le_max_left _ _)⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ham : a ^ m ≤ k + 1 := by
        simp only [pow_zero] at hmem
        rw [← Nat.cast_pow] at hmem
        omega
      have hm_le : m ≤ k + 1 := by
        have h1 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
        have h2 : 2 ^ m ≤ a ^ m := Nat.pow_le_pow_left ha m
        omega
      exact ⟨hm_le.trans (le_max_left _ _), by omega⟩
    have hne : a ^ m ≠ b ^ n := by
      intro heq
      have h0 : ((a : ℤ) ^ m - (b : ℤ) ^ n) = 0 := by
        have : ((a : ℤ) ^ m) = ((b : ℤ) ^ n) := by exact_mod_cast heq
        omega
      rw [h0, Int.natAbs_zero] at hmem
      omega
    have hdiff : |(a : ℝ) ^ m - (b : ℝ) ^ n| ≤ (k : ℝ) := by
      have habs : |(a : ℝ) ^ m - (b : ℝ) ^ n| =
          ((((a : ℤ) ^ m - (b : ℤ) ^ n).natAbs : ℕ) : ℝ) := by
        have h1 : |(a : ℝ) ^ m - (b : ℝ) ^ n| = |(((a : ℤ) ^ m - (b : ℤ) ^ n : ℤ) : ℝ)| := by
          push_cast; rfl
        rw [h1, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs, hmem]
    have hbd := max_le_of_pow_sub_pow_eq_unconditional ha hb hk hm hn hne hdiff
    have hM_le : max m n ≤ Nat.ceil (powSubPowBound a b k) := by
      exact_mod_cast (hbd.trans (Nat.le_ceil _))
    exact ⟨(le_max_left m n).trans (hM_le.trans (le_max_right _ _)),
      (le_max_right m n).trans (hM_le.trans (le_max_right _ _))⟩
  have hfin1 : {p : ℕ × ℕ | ((a : ℤ) ^ p.1 - (b : ℤ) ^ p.2).natAbs = k}.Finite :=
    (Finset.finite_toSet _).subset hsub1
  refine ⟨hfin1, hfin1.subset fun ⟨m, n⟩ h ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at h ⊢
  rw [h, Int.natAbs_natCast]

/-- **Unconditional 2-Prime-Smooth OPN Component Bound** (ZERO Baker hypothesis!):
for ANY odd perfect number `n` and ANY prime factor `q ∈ n.primeFactors`, if
`((q - 1) * σ 1 (q ^ n.factorization q)).primeFactors ⊆ {r}`, then `r.Prime` and
`n.factorization q` satisfies the explicit unconditional upper bound
`(n.factorization q : ℝ) ≤ powSubPowBound q r 1`. -/
theorem opn_two_prime_smooth_component_bound_unconditional
    {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors)
    (hsub : ((q - 1) * σ 1 (q ^ n.factorization q)).primeFactors ⊆ {r}) :
    r.Prime ∧ ((n.factorization q : ℕ) : ℝ) ≤ powSubPowBound q r 1 := by
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hn_pos : 0 < n := hperf.2
  have hq_odd : Odd q := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨t, ht⟩; omega
  set e : ℕ := n.factorization q
  have he1 : 1 ≤ e := (hq_pr.dvd_iff_one_le_factorization hn_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq)
  have hgeom : 1 + (q - 1) * σ 1 (q ^ e) = q ^ (e + 1) := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hq_pr]
    have hsum1 : ∑ j ∈ Finset.range (e + 1), q ^ (j * 1) = ∑ j ∈ Finset.range (e + 1), q ^ j := by
      simp only [mul_one]
    rw [hsum1]
    have hgm := geom_sum_mul (q : ℤ) (e + 1)
    have hz : 1 + ((q - 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range (e + 1), q ^ i : ℕ) : ℤ) =
        ((q ^ (e + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sum]
      simp only [Nat.cast_pow, Nat.cast_one]
      linarith
    exact_mod_cast hz
  set M : ℕ := (q - 1) * σ 1 (q ^ e)
  have hM_ge2 : 2 ≤ M := by
    have hσ1 : 1 ≤ σ 1 (q ^ e) := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hq_pr]
      have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (Nat.succ_pos e)
      exact le_trans (by simp) (Finset.single_le_sum (f := fun j ↦ q ^ (j * 1))
        (fun _ _ ↦ Nat.zero_le _) h0)
    have hqm1 : 2 ≤ q - 1 := by omega
    exact le_trans hqm1 (Nat.le_mul_of_pos_right _ hσ1)
  have hM_ne0 : M ≠ 0 := by omega
  have hM_pf_ne : M.primeFactors.Nonempty := by
    refine ⟨M.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd M, hM_ne0⟩⟩
  obtain ⟨p₀, hp₀⟩ := hM_pf_ne
  have hr_eq_p₀ : p₀ = r := Finset.mem_singleton.mp (hsub hp₀)
  have hr_pr : r.Prime := hr_eq_p₀ ▸ Nat.prime_of_mem_primeFactors hp₀
  have hM_pf_eq : M.primeFactors = {r} := by
    apply Finset.Subset.antisymm hsub
    rw [Finset.singleton_subset_iff]
    exact hr_eq_p₀ ▸ hp₀
  set j : ℕ := M.factorization r
  have hM_eq_rj : M = r ^ j := by
    have hprod := Nat.prod_factorization_pow_eq_self hM_ne0
    rw [Finsupp.prod, Nat.support_factorization, hM_pf_eq, Finset.prod_singleton] at hprod
    exact hprod.symm
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hjeq0 : j = 0 := by omega
    rw [hjeq0, pow_zero] at hM_eq_rj
    omega
  have hne : q ^ (e + 1) ≠ r ^ j := by
    intro heq
    rw [hM_eq_rj] at hgeom
    omega
  have hdiff : |(q : ℝ) ^ (e + 1) - (r : ℝ) ^ j| ≤ ((1 : ℕ) : ℝ) := by
    have h1 : (q : ℝ) ^ (e + 1) - (r : ℝ) ^ j = 1 := by
      have hz : ((1 + r ^ j : ℕ) : ℝ) = ((q ^ (e + 1) : ℕ) : ℝ) := by
        exact_mod_cast (hM_eq_rj ▸ hgeom)
      push_cast at hz
      linarith
    rw [h1, Nat.cast_one, abs_one]
  have hbd := max_le_of_pow_sub_pow_eq_unconditional (by omega : 2 ≤ q) hr_pr.two_le
    (le_refl 1) (by omega : 1 ≤ e + 1) hj1 hne hdiff
  have he_le : ((e : ℕ) : ℝ) ≤ ((max (e + 1) j : ℕ) : ℝ) := by
    exact_mod_cast (show e ≤ max (e + 1) j by omega)
  exact ⟨hr_pr, he_le.trans hbd⟩

end Strategy.Proofs.LinearForms2Log
