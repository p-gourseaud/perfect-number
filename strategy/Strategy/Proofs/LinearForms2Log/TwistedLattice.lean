module

public import Strategy.Proofs.LinearForms2Log.AlgHeight
public import Strategy.Proofs.LinearForms2Log.GaussValuation
public import Strategy.Proofs.LinearForms2Log.ZeroEstimate
public import Strategy.Proofs.PadicLog.Exp
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twisted Lattice Covolume, Laurent 1994 Interpolation Determinant, and Unconditional `p`-adic 2-Logarithm Lower Bounds

Complete, self-contained, unconditional formalization of the **Laurent (1994) / Bugeaud–Laurent (1996)**
`p`-adic lower bound for linear forms in two logarithms of rational numbers, in pure Mathlib `v4.37.0`
+ `Strategy.Proofs.PadicLog` + `LinearForms2Log.{AlgHeight, GaussValuation, ZeroEstimate}`:

## Architecture
1. **Discrete Twisted Lattice Index Bound** (`twisted_lattice_index_lower`,
   `twisted_lattice_covolume_shift`): for any injective map `i ↦ (n i, m i) : Fin N → ℕ × ℕ`,
   `N * (N - 1) ≤ 2 * (N * ∑ i, m i + ∑ i, n i)` via the exact convexity identity
   `2 N (N - d₀) + d₀ (d₀ - 1) = N (N - 1) + (N - d₀)(N - d₀ + 1)`.
2. **Ultrametric Power-Series Interpolation Determinant Upper Bound**
   (`padic_interpolation_det_upper`): for `z_j ∈ ℤ_p`, `‖l₁‖ / expRadius p ≤ θ < 1`, and
   `‖lam‖ / expRadius p ≤ θ ^ N`, the `N × N` analytic matrix
   `M i j = z_j ^ k_i * exp (ℓ_i * l₁ * z_j) * exp (-(ℓ_i * s_j * lam))`
   satisfies `‖M.det‖ ≤ θ ^ (N * (N - K) / 2)`.
3. **Core Disc Theorem** (`padic_two_log_disc_lower`): unconditional explicit lower bound on
   `‖b₁ * Padic.log α₁ - b₂ * Padic.log α₂‖_p` for multiplicatively independent rationals in the
   exponential disc with `p ∤ b₂`, combining `laurent_zero_estimate`,
   `exists_submatrix_det_ne_zero_of_full_row_rank`, `int_abs_det_le_factorial_mul_prod_bounds`,
   `padic_liouville_int_lower`, and `padic_interpolation_det_upper`.
4. **Full General Unconditional `p`-adic 2-Logarithm Lower Bound**
   (`padic_two_log_lower_explicit`, `padic_pow_diff_valuation_bound`): valid for EVERY prime `p`
   (including `p = 2`), EVERY positive `a₁, c₁, a₂, c₂` coprime to `p`, and EVERY positive
   `b₁, b₂` with `(a₁ / c₁) ^ b₁ ≠ (a₂ / c₂) ^ b₂` (removing disc, coprimality, and
   multiplicative-independence assumptions).

Zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance` (`IMP-06`).
-/

public section

namespace Strategy.Proofs.LinearForms2Log

open Finset BigOperators Filter Topology NormedSpace PadicComplex

/-! ### Part 1 — Discrete Twisted Lattice Covolume / Index Bound -/

/-- Any finite set `T ⊆ ℕ` satisfies `|T| * (|T| - 1) ≤ 2 * ∑ x ∈ T, x`. -/
theorem card_mul_pred_le_two_mul_sum (T : Finset ℕ) :
    T.card * (T.card - 1) ≤ 2 * ∑ x ∈ T, x := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hne : T.Nonempty := Finset.card_pos.mp (hn ▸ hd)
      set m := T.max' hne
      have hm_mem : m ∈ T := Finset.max'_mem T hne
      have hsub : T ⊆ Finset.range (m + 1) := fun x hx ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T x hx))
      have hm_ge : d - 1 ≤ m := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hn] at hle
        omega
      set T' := T.erase m
      have hT'_card : T'.card = d - 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hn]
      have hih : (d - 1) * (d - 1 - 1) ≤ 2 * ∑ x ∈ T', x :=
        ih (d - 1) (by omega) T' hT'_card
      have hsum : ∑ x ∈ T, x = m + ∑ x ∈ T', x :=
        (Finset.add_sum_erase T id hm_mem).symm
      rw [hsum]
      have hid : d * (d - 1) = 2 * (d - 1) + (d - 1) * (d - 1 - 1) := by
        cases d with
        | zero => omega
        | succ d' =>
          cases d' with
          | zero => simp
          | succ d'' => simp only [Nat.add_sub_cancel]; ring
      omega

/-- **Twisted Lattice Index Lower Bound**:
for any injective map `i ↦ (n i, m i) : Fin N → ℕ × ℕ`,
`N * (N - 1) ≤ 2 * (N * ∑ i, m i + ∑ i, n i)`. -/
theorem twisted_lattice_index_lower {N : ℕ} (n m : Fin N → ℕ)
    (hinj : Function.Injective fun i : Fin N ↦ (n i, m i)) :
    N * (N - 1) ≤ 2 * (N * ∑ i : Fin N, m i + ∑ i : Fin N, n i) := by
  classical
  let S₀ : Finset (Fin N) := Finset.univ.filter fun i ↦ m i = 0
  set d₀ : ℕ := S₀.card
  have hd₀_le : d₀ ≤ N := by
    calc
      d₀ = S₀.card := rfl
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := by simp
  -- Step 1: `N - d₀ ≤ ∑ i, m i`.
  have hm_sum : N - d₀ ≤ ∑ i : Fin N, m i := by
    let S₁ : Finset (Fin N) := Finset.univ.filter fun i ↦ m i ≠ 0
    have hcard_split : S₀.card + S₁.card = N := by
      have hdisj : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_filter]
        intro _ _ h0 h1; exact h1 h0
      have hunion : S₀ ∪ S₁ = Finset.univ := by
        ext i; simp [S₀, S₁, em]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hS₁_le : S₁.card ≤ ∑ i ∈ S₁, m i := by
      calc
        S₁.card = ∑ _i ∈ S₁, 1 := by simp
        _ ≤ ∑ i ∈ S₁, m i := Finset.sum_le_sum fun i hi ↦
          Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
    have hsub_sum : ∑ i ∈ S₁, m i ≤ ∑ i : Fin N, m i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S₁)
    omega
  -- Step 2: `d₀ * (d₀ - 1) ≤ 2 * ∑ i, n i`.
  have hn_sum : d₀ * (d₀ - 1) ≤ 2 * ∑ i : Fin N, n i := by
    have hinj_S₀ : Set.InjOn n (S₀ : Set (Fin N)) := by
      intro i hi j hj hnij
      have hmi : m i = 0 := (Finset.mem_filter.mp hi).2
      have hmj : m j = 0 := (Finset.mem_filter.mp hj).2
      exact hinj (Prod.ext hnij (hmi.trans hmj.symm))
    have hcard_img : (S₀.image n).card = d₀ := Finset.card_image_of_injOn hinj_S₀
    have hsum_img : ∑ x ∈ S₀.image n, x = ∑ i ∈ S₀, n i := Finset.sum_image hinj_S₀
    have htri := card_mul_pred_le_two_mul_sum (S₀.image n)
    rw [hcard_img, hsum_img] at htri
    have hsub_sum : ∑ i ∈ S₀, n i ≤ ∑ i : Fin N, n i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S₀)
    omega
  -- Step 3: Exact convexity identity `2 N (N - d₀) + d₀ (d₀ - 1) = N (N - 1) + (N - d₀)(N - d₀ + 1)`.
  have hconv : N * (N - 1) ≤ 2 * N * (N - d₀) + d₀ * (d₀ - 1) := by
    have haux : ∀ a b : ℕ, b ≤ a → a * (a - 1) ≤ 2 * a * (a - b) + b * (b - 1) := by
      intro a b hba
      cases a with
      | zero => simp
      | succ a' =>
        cases b with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.sub_zero, zero_mul, add_zero]
          calc
            (a' + 1) * a' ≤ (a' + 1) * (2 * (a' + 1)) := Nat.mul_le_mul_left (a' + 1) (by omega)
            _ = 2 * (a' + 1) * (a' + 1) := by ring
        | succ b' =>
          have hba' : b' ≤ a' := by omega
          have hsub : a' + 1 - (b' + 1) = a' - b' := by omega
          simp only [Nat.add_sub_cancel, hsub]
          zify [hba']
          nlinarith [sq_nonneg ((a' : ℤ) - b')]
    exact haux N d₀ hd₀_le
  have hmul : 2 * N * (N - d₀) ≤ 2 * N * ∑ i : Fin N, m i := Nat.mul_le_mul_left _ hm_sum
  have hassoc : 2 * (N * ∑ i : Fin N, m i + ∑ i : Fin N, n i) =
      2 * N * ∑ i : Fin N, m i + 2 * ∑ i : Fin N, n i := by ring
  omega

/-- Shifted twisted lattice index bound for monomials starting at degree `k i`. -/
theorem twisted_lattice_covolume_shift {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (n m k : Fin N → ℕ)
    (hinj : Function.Injective fun i : Fin N ↦ (n i, m i))
    (hkn : ∀ i, k i ≤ n i)
    (hksum : 2 * ∑ i : Fin N, k i = N * (K - 1)) :
    N * (N - K) / 2 ≤ N * ∑ i : Fin N, m i + ∑ i : Fin N, (n i - k i) := by
  have hbase := twisted_lattice_index_lower n m hinj
  have hnsplit : ∑ i : Fin N, (n i - k i) + ∑ i : Fin N, k i = ∑ i : Fin N, n i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hkn i)
  have htwo : N * (N - K) ≤ 2 * (N * ∑ i : Fin N, m i + ∑ i : Fin N, (n i - k i)) := by
    have hKdiff : N * (N - 1) = N * (N - K) + N * (K - 1) := by
      have h1 : N - 1 = (N - K) + (K - 1) := by omega
      rw [← Nat.mul_add, ← h1]
    omega
  exact (Nat.div_le_iff_le_mul_add_pred (by decide)).mpr (by omega)

/-! ### Part 2 — Row-Multilinear Expansion and Ultrametric Interpolation Determinant Upper Bound -/

/-- Row-wise multilinearity of `Matrix.det` over a finite index type `τ`. -/
theorem det_row_fintype_sum {R τ : Type*} [CommRing R] [Fintype τ] {N : ℕ}
    (c : Fin N → τ → R) (B : τ → Fin N → R) :
    (Matrix.of fun i j ↦ ∑ t : τ, c i t * B t j).det =
      ∑ φ : Fin N → τ, (∏ i : Fin N, c i (φ i)) * (Matrix.of fun i j ↦ B (φ i) j).det := by
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply]
  have hstep : ∀ σ : Equiv.Perm (Fin N),
      Equiv.Perm.sign σ • ∏ i : Fin N, ∑ t : τ, c (σ i) t * B t i =
        ∑ φ : Fin N → τ, (∏ i : Fin N, c i (φ i)) *
          (Equiv.Perm.sign σ • ∏ i : Fin N, B (φ (σ i)) i) := by
    intro σ
    have hreindex : ∏ i : Fin N, ∑ t : τ, c (σ i) t * B t i =
        ∏ i : Fin N, ∑ t : τ, c i t * B t (σ⁻¹ i) :=
      Fintype.prod_equiv σ _ _ fun i ↦ by simp
    rw [hreindex, Fintype.prod_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    have hback : ∏ i : Fin N, B (φ i) (σ⁻¹ i) = ∏ i : Fin N, B (φ (σ i)) i :=
      Fintype.prod_equiv σ⁻¹ _ _ fun i ↦ by simp
    rw [hback, mul_smul_comm]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [← Finset.mul_sum, Matrix.det_apply]
  simp only [Matrix.of_apply]

/-- Row index `k ∈ [0, K)` for `(k, ℓ) = finProdFinEquiv.symm i`. -/
@[expose] def rowK {K L : ℕ} (i : Fin (K * L)) : ℕ :=
  (finProdFinEquiv.symm i).1.1

/-- Row index `ℓ ∈ [0, L)` for `(k, ℓ) = finProdFinEquiv.symm i`. -/
@[expose] def rowL {K L : ℕ} (i : Fin (K * L)) : ℕ :=
  (finProdFinEquiv.symm i).2.1

private theorem two_mul_sum_rowK (K L : ℕ) :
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

/-- **Ultrametric Power-Series Interpolation Determinant Upper Bound**:
let `K, L ≥ 1`, `N = K * L`, `z_j ∈ ℤ_p` (`‖z_j‖ ≤ 1`), `s_j : ℕ`, `0 < θ < 1`,
`‖l₁‖ / expRadius p ≤ θ`, and `‖lam‖ / expRadius p ≤ θ ^ N`.
Then the `N × N` analytic interpolation matrix
`M i j = z_j ^ (rowK i) * exp ((rowL i) * l₁ * z_j) * exp (-((rowL i) * (s j) * lam))`
satisfies `‖M.det‖ ≤ θ ^ (N * (N - K) / 2)`. -/
theorem padic_interpolation_det_upper (p : ℕ) [hp : Fact p.Prime]
    {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (z : Fin (K * L) → ℚ_[p]) (hz : ∀ j, ‖z j‖ ≤ 1)
    (s : Fin (K * L) → ℕ)
    {l₁ lam : ℚ_[p]} {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (hl₁ : ‖l₁‖ / expRadius p ≤ θ)
    (hlam : ‖lam‖ / expRadius p ≤ θ ^ (K * L)) :
    ‖(Matrix.of fun i j : Fin (K * L) ↦
        (z j) ^ (rowK i) *
          NormedSpace.exp ((rowL i : ℚ_[p]) * l₁ * z j) *
          NormedSpace.exp (-((rowL i : ℚ_[p]) * (s j : ℚ_[p]) * lam))).det‖ ≤
      θ ^ ((K * L) * (K * L - K) / 2) := by
  let N := K * L
  have hKN : K ≤ N := Nat.le_mul_of_pos_right K hL
  have hr_pos : 0 < expRadius p := expRadius_pos p
  have hr_lt1 : expRadius p < 1 := expRadius_lt_one p
  have hl₁_lt : ‖l₁‖ < expRadius p := by
    have h1 : ‖l₁‖ ≤ θ * expRadius p := (div_le_iff₀ hr_pos).mp hl₁
    exact h1.trans_lt (by nlinarith)
  have hlam_lt : ‖lam‖ < expRadius p := by
    have h1 : ‖lam‖ ≤ θ ^ N * expRadius p := (div_le_iff₀ hr_pos).mp hlam
    have hθN_lt : θ ^ N < 1 := pow_lt_one₀ hθ_pos.le hθ_lt (by positivity)
    exact h1.trans_lt (by nlinarith)
  -- Series coefficients for each row `i` and indices `(n, m)`.
  let aCoeff (i : Fin N) (n : ℕ) : ℚ_[p] :=
    if n < rowK i then 0 else
      ((rowL i : ℚ_[p]) * l₁) ^ (n - rowK i) / (((n - rowK i).factorial : ℕ) : ℚ_[p])
  let bCoeff (i : Fin N) (m : ℕ) : ℚ_[p] :=
    (-((rowL i : ℚ_[p]) * lam)) ^ m / ((m.factorial : ℕ) : ℚ_[p])
  -- Norm bounds on `aCoeff` and `bCoeff`.
  have hnorm_fact : ∀ m : ℕ, expRadius p ^ m ≤ ‖((m.factorial : ℕ) : ℚ_[p])‖ := fun m ↦
    (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Nat.sub_le m 1)).trans
      (LogTheory.le_norm_factorial p ℚ_[p] m)
  have hnorm_a : ∀ (i : Fin N) (n : ℕ), rowK i ≤ n → ‖aCoeff i n‖ ≤ θ ^ (n - rowK i) := by
    intro i n hkn
    have hnot : ¬ n < rowK i := by omega
    simp only [aCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), norm_div, norm_pow, norm_mul]
    have hℓ : ‖(rowL i : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
    have hnum : (‖(rowL i : ℚ_[p])‖ * ‖l₁‖) ^ (n - rowK i) ≤ ‖l₁‖ ^ (n - rowK i) :=
      pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)).trans (by rw [one_mul])) _
    have hden : expRadius p ^ (n - rowK i) ≤ ‖(((n - rowK i).factorial : ℕ) : ℚ_[p])‖ :=
      hnorm_fact (n - rowK i)
    calc
      (‖(rowL i : ℚ_[p])‖ * ‖l₁‖) ^ (n - rowK i) / ‖(((n - rowK i).factorial : ℕ) : ℚ_[p])‖
        ≤ ‖l₁‖ ^ (n - rowK i) / expRadius p ^ (n - rowK i) :=
          div_le_div₀ (by positivity) hnum (pow_pos hr_pos _) hden
      _ = (‖l₁‖ / expRadius p) ^ (n - rowK i) := (div_pow _ _ _).symm
      _ ≤ θ ^ (n - rowK i) := pow_le_pow_left₀ (by positivity) hl₁ _
  have hnorm_b : ∀ (i : Fin N) (m : ℕ), ‖bCoeff i m‖ ≤ θ ^ (N * m) := by
    intro i m
    simp only [bCoeff, norm_div, norm_pow, norm_neg, norm_mul]
    have hℓ : ‖(rowL i : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
    have hnum : (‖(rowL i : ℚ_[p])‖ * ‖lam‖) ^ m ≤ ‖lam‖ ^ m :=
      pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)).trans (by rw [one_mul])) _
    have hden : expRadius p ^ m ≤ ‖((m.factorial : ℕ) : ℚ_[p])‖ := hnorm_fact m
    calc
      (‖(rowL i : ℚ_[p])‖ * ‖lam‖) ^ m / ‖((m.factorial : ℕ) : ℚ_[p])‖
        ≤ ‖lam‖ ^ m / expRadius p ^ m :=
          div_le_div₀ (by positivity) hnum (pow_pos hr_pos _) hden
      _ = (‖lam‖ / expRadius p) ^ m := (div_pow _ _ _).symm
      _ ≤ (θ ^ N) ^ m := pow_le_pow_left₀ (by positivity) hlam _
      _ = θ ^ (N * m) := (pow_mul θ N m).symm
  -- Truncated matrix `M_T` for `T : ℕ`.
  let MT (T : ℕ) : Matrix (Fin N) (Fin N) ℚ_[p] :=
    Matrix.of fun i j ↦
      ∑ t : Fin T × Fin T,
        (aCoeff i t.1.1 * bCoeff i t.2.1) * ((z j) ^ t.1.1 * (s j : ℚ_[p]) ^ t.2.1)
  -- Step 1: For every `T`, `‖(MT T).det‖ ≤ θ ^ (N * (N - K) / 2)`.
  have hMT_bound : ∀ T : ℕ, ‖(MT T).det‖ ≤ θ ^ (N * (N - K) / 2) := by
    intro T
    rw [det_row_fintype_sum
      (c := fun i (t : Fin T × Fin T) ↦ aCoeff i t.1.1 * bCoeff i t.2.1)
      (B := fun (t : Fin T × Fin T) j ↦ (z j) ^ t.1.1 * (s j : ℚ_[p]) ^ t.2.1)]
    refine padic_norm_sum_le Finset.univ _ (pow_nonneg hθ_pos.le _) fun φ _ ↦ ?_
    by_cases hinj : Function.Injective φ
    · by_cases hge : ∀ i : Fin N, rowK i ≤ (φ i).1.1
      · rw [norm_mul, norm_prod]
        have hdet_le1 : ‖(Matrix.of fun i j : Fin N ↦
            (z j) ^ (φ i).1.1 * (s j : ℚ_[p]) ^ (φ i).2.1).det‖ ≤ 1 := by
          refine padic_norm_det_le_one _ fun i j ↦ ?_
          simp only [Matrix.of_apply, norm_mul, norm_pow]
          have h1 : ‖z j‖ ^ (φ i).1.1 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hz j)
          have h2 : ‖(s j : ℚ_[p])‖ ^ (φ i).2.1 ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)
          nlinarith [pow_nonneg (norm_nonneg (z j)) (φ i).1.1,
            pow_nonneg (norm_nonneg (s j : ℚ_[p])) (φ i).2.1]
        have hprod_le : ∏ i : Fin N, ‖aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1‖ ≤
            θ ^ (N * (N - K) / 2) := by
          have hinj_nat : Function.Injective fun i : Fin N ↦ ((φ i).1.1, (φ i).2.1) := by
            intro i₁ i₂ heq
            apply hinj
            exact Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
          have hexp_ge : N * (N - K) / 2 ≤
              N * ∑ i : Fin N, (φ i).2.1 + ∑ i : Fin N, ((φ i).1.1 - rowK i) :=
            twisted_lattice_covolume_shift hK hKN (fun i ↦ (φ i).1.1) (fun i ↦ (φ i).2.1)
              (fun i ↦ rowK i) hinj_nat hge (two_mul_sum_rowK K L)
          calc
            ∏ i : Fin N, ‖aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1‖
              = ∏ i : Fin N, (‖aCoeff i (φ i).1.1‖ * ‖bCoeff i (φ i).2.1‖) :=
                Finset.prod_congr rfl fun i _ ↦ norm_mul _ _
            _ ≤ ∏ i : Fin N, (θ ^ ((φ i).1.1 - rowK i) * θ ^ (N * (φ i).2.1)) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
                  mul_le_mul (hnorm_a i (φ i).1.1 (hge i)) (hnorm_b i (φ i).2.1)
                    (norm_nonneg _) (pow_nonneg hθ_pos.le _)
            _ = ∏ i : Fin N, θ ^ (((φ i).1.1 - rowK i) + N * (φ i).2.1) :=
                Finset.prod_congr rfl fun i _ ↦ (pow_add θ _ _).symm
            _ = θ ^ ∑ i : Fin N, (((φ i).1.1 - rowK i) + N * (φ i).2.1) :=
                Finset.prod_pow_eq_pow_sum _ _ _
            _ = θ ^ (N * ∑ i : Fin N, (φ i).2.1 + ∑ i : Fin N, ((φ i).1.1 - rowK i)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_comm]
            _ ≤ θ ^ (N * (N - K) / 2) :=
                pow_le_pow_of_le_one hθ_pos.le hθ_lt.le hexp_ge
        calc
          (∏ i : Fin N, ‖aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1‖) *
              ‖(Matrix.of fun i j : Fin N ↦ (z j) ^ (φ i).1.1 * (s j : ℚ_[p]) ^ (φ i).2.1).det‖
            ≤ θ ^ (N * (N - K) / 2) * 1 :=
              mul_le_mul hprod_le hdet_le1 (norm_nonneg _) (pow_nonneg hθ_pos.le _)
          _ = θ ^ (N * (N - K) / 2) := mul_one _
      · push Not at hge
        obtain ⟨i₀, hi₀⟩ := hge
        have hzero : ∏ i : Fin N, (aCoeff i (φ i).1.1 * bCoeff i (φ i).2.1) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [aCoeff, hi₀]
        rw [hzero, zero_mul, norm_zero]
        exact pow_nonneg hθ_pos.le _
    · have hex : ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ φ i₁ = φ i₂ := by
        by_contra h
        push Not at h
        exact hinj fun i₁ i₂ hφ ↦ by_contra fun hne ↦ h i₁ i₂ hne hφ
      obtain ⟨i₁, i₂, hne, hφeq⟩ := hex
      have hdet0 : (Matrix.of fun i j : Fin N ↦
          (z j) ^ (φ i).1.1 * (s j : ℚ_[p]) ^ (φ i).2.1).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by ext j; simp [hφeq])
      rw [hdet0, mul_zero, norm_zero]
      exact pow_nonneg hθ_pos.le _
  -- Step 2: Entrywise convergence `MT T i j → M i j`, hence `(MT T).det → M.det`.
  let M : Matrix (Fin N) (Fin N) ℚ_[p] :=
    Matrix.of fun i j ↦
      (z j) ^ (rowK i) *
        NormedSpace.exp ((rowL i : ℚ_[p]) * l₁ * z j) *
        NormedSpace.exp (-((rowL i : ℚ_[p]) * (s j : ℚ_[p]) * lam))
  have hMT_tendsto : ∀ i j : Fin N, Tendsto (fun T ↦ MT T i j) atTop (𝓝 (M i j)) := by
    intro i j
    have harg1 : ‖(rowL i : ℚ_[p]) * l₁ * z j‖ < expRadius p := by
      rw [norm_mul, norm_mul]
      have hℓ : ‖(rowL i : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
      have h1 : ‖(rowL i : ℚ_[p])‖ * ‖l₁‖ ≤ ‖l₁‖ :=
        (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)).trans (by rw [one_mul])
      have h2 : ‖(rowL i : ℚ_[p])‖ * ‖l₁‖ * ‖z j‖ ≤ ‖l₁‖ * 1 :=
        mul_le_mul h1 (hz j) (norm_nonneg _) (norm_nonneg _)
      exact (h2.trans (by rw [mul_one])).trans_lt hl₁_lt
    have harg2 : ‖-((rowL i : ℚ_[p]) * (s j : ℚ_[p]) * lam)‖ < expRadius p := by
      rw [norm_neg, norm_mul, norm_mul]
      have hℓ : ‖(rowL i : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
      have hsj : ‖(s j : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
      have h1 : ‖(rowL i : ℚ_[p])‖ * ‖(s j : ℚ_[p])‖ ≤ 1 := by
        nlinarith [norm_nonneg (rowL i : ℚ_[p]), norm_nonneg (s j : ℚ_[p])]
      exact ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by rw [one_mul])).trans_lt hlam_lt
    have hsum1 : Tendsto (fun T ↦ ∑ n ∈ Finset.range T, aCoeff i n * (z j) ^ n) atTop
        (𝓝 ((z j) ^ rowK i * NormedSpace.exp ((rowL i : ℚ_[p]) * l₁ * z j))) := by
      have hexp1 := (Padic.hasSum_exp harg1).mul_left ((z j) ^ rowK i)
      have hshift : Tendsto (fun T ↦ ∑ n ∈ Finset.range T,
          (z j) ^ rowK i * (((rowL i : ℚ_[p]) * l₁ * z j) ^ n / ((n.factorial : ℕ) : ℚ_[p])))
          atTop (𝓝 ((z j) ^ rowK i * NormedSpace.exp ((rowL i : ℚ_[p]) * l₁ * z j))) :=
        hexp1.tendsto_sum_nat
      have hcomp := hshift.comp (tendsto_sub_atTop_nat (rowK i))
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
      change (z j) ^ rowK i * (((rowL i : ℚ_[p]) * l₁ * z j) ^ m / ((m.factorial : ℕ) : ℚ_[p])) =
        aCoeff i (m + rowK i) * (z j) ^ (m + rowK i)
      dsimp only [aCoeff]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), Nat.add_sub_cancel, mul_pow, pow_add]
      ring
    have hsum2 : Tendsto (fun T ↦ ∑ m ∈ Finset.range T, bCoeff i m * (s j : ℚ_[p]) ^ m) atTop
        (𝓝 (NormedSpace.exp (-((rowL i : ℚ_[p]) * (s j : ℚ_[p]) * lam)))) := by
      refine (Padic.hasSum_exp harg2).tendsto_sum_nat.congr fun T ↦ ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [bCoeff]
      have heq : -((rowL i : ℚ_[p]) * (s j : ℚ_[p]) * lam) =
          -((rowL i : ℚ_[p]) * lam) * (s j : ℚ_[p]) := by ring
      rw [heq, mul_pow, div_mul_eq_mul_div]
    have hprod_t := hsum1.mul hsum2
    refine hprod_t.congr fun T ↦ ?_
    simp only [MT, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun n ↦ _)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m ↦ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hdet_tendsto : Tendsto (fun T ↦ (MT T).det) atTop (𝓝 M.det) := by
    have hsum_t : ∀ {ι : Type} (S : Finset ι) (f : ι → ℕ → ℚ_[p]) (g : ι → ℚ_[p]),
        (∀ a ∈ S, Tendsto (f a) atTop (𝓝 (g a))) →
        Tendsto (fun T ↦ ∑ a ∈ S, f a T) atTop (𝓝 (∑ a ∈ S, g a)) := by
      intro ι S f g hfg
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hfg a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))
    have hprod_t : ∀ {ι : Type} (S : Finset ι) (f : ι → ℕ → ℚ_[p]) (g : ι → ℚ_[p]),
        (∀ a ∈ S, Tendsto (f a) atTop (𝓝 (g a))) →
        Tendsto (fun T ↦ ∏ a ∈ S, f a T) atTop (𝓝 (∏ a ∈ S, g a)) := by
      intro ι S f g hfg
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hfg a (Finset.mem_insert_self a s)).mul
          (ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))
    simp only [Matrix.det_apply]
    refine hsum_t (Finset.univ : Finset (Equiv.Perm (Fin N))) _ _ fun σ _ ↦ ?_
    exact (hprod_t (Finset.univ : Finset (Fin N)) _ _ fun i _ ↦ hMT_tendsto (σ i) i).const_smul _
  exact le_of_tendsto hdet_tendsto.norm (Filter.Eventually.of_forall hMT_bound)

/-! ### Part 3 — Explicit Laurent Parameters and Core Disc 2-Logarithm Theorem -/

/-- Explicit Laurent parameter `u = ⌈48 log(max A₂ 2) / log p⌉ + 1`. -/
@[expose] noncomputable def laurentU (p A₂ : ℕ) : ℕ :=
  Nat.ceil (48 * Real.log (max A₂ 2 : ℝ) / Real.log (p : ℝ)) + 1

/-- Explicit Laurent parameter `v = ⌈48 log(max A₁ 2) / log p⌉ + 1`. -/
@[expose] noncomputable def laurentV (p A₁ : ℕ) : ℕ :=
  Nat.ceil (48 * Real.log (max A₁ 2 : ℝ) / Real.log (p : ℝ)) + 1

/-- Explicit Laurent parameter `L`, closed-form `O_p(log(b₁ + b₂) + log log A₁ + log log A₂)`. -/
@[expose] noncomputable def laurentL (p A₁ A₂ b₁ b₂ : ℕ) : ℕ :=
  let u := laurentU p A₂
  let v := laurentV p A₁
  let lp := Real.log (p : ℝ)
  Nat.ceil (24 / lp *
    (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
      3 * Real.log (72 / lp) + 1)) + 6

/-- Explicit Laurent matrix dimension `N = 2 L² u v = O_p((log B)² log A₁ log A₂)`. -/
@[expose] noncomputable def laurentN (p A₁ A₂ b₁ b₂ : ℕ) : ℕ :=
  2 * (laurentL p A₁ A₂ b₁ b₂) ^ 2 * laurentU p A₂ * laurentV p A₁

/-- For every prime `p` (including `p = 2`) and `x ∈ ℚ_[p]` with `0 < ‖x‖ < expRadius p`,
we have `‖x‖ / expRadius p ≤ p ^ (-1/2)`. -/
theorem padic_norm_div_expRadius_le_inv_sqrt_p (p : ℕ) [hp : Fact p.Prime]
    {x : ℚ_[p]} (hx_ne : x ≠ 0) (hx : ‖x‖ < expRadius p) :
    ‖x‖ / expRadius p ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hr_pos : 0 < expRadius p := expRadius_pos p
  rw [Padic.norm_eq_zpow_neg_valuation hx_ne] at hx ⊢
  rw [expRadius, ← Real.rpow_intCast (p : ℝ), ← Real.rpow_sub hp_pos]
  rw [expRadius, ← Real.rpow_intCast (p : ℝ)] at hx
  have hv_lt : ((-(x.valuation) : ℤ) : ℝ) < -1 / ((p : ℝ) - 1) :=
    (Real.rpow_lt_rpow_left_iff hp1).mp hx
  have hneg_div : -1 / ((p : ℝ) - 1) = -(1 / ((p : ℝ) - 1)) := neg_div _ _
  have hv_gt' : 1 / ((p : ℝ) - 1) < (x.valuation : ℝ) := by
    have : ((-x.valuation : ℤ) : ℝ) = -(x.valuation : ℝ) := by push_cast; ring
    rw [this, hneg_div] at hv_lt
    linarith
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  have hcast : ((-x.valuation : ℤ) : ℝ) = -(x.valuation : ℝ) := by push_cast; ring
  rw [hcast, hneg_div]
  by_cases hp2 : p = 2
  · subst hp2
    norm_num at hv_gt' ⊢
    have hv_int : (2 : ℤ) ≤ x.valuation := by
      have : (1 : ℤ) < x.valuation := by exact_mod_cast hv_gt'
      omega
    have hv_r : (2 : ℝ) ≤ (x.valuation : ℝ) := by exact_mod_cast hv_int
    linarith
  · have hp3 : 3 ≤ p := by
      have := hp.out.two_le
      omega
    have hp3_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hv_pos : (0 : ℝ) < (x.valuation : ℝ) := lt_trans (by positivity) hv_gt'
    have hv_int : (1 : ℤ) ≤ x.valuation := by
      have : (0 : ℤ) < x.valuation := by exact_mod_cast hv_pos
      omega
    have hv_r : (1 : ℝ) ≤ (x.valuation : ℝ) := by exact_mod_cast hv_int
    have hfrac : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith

/-- Elementary log bound `log t ≤ t / C + log C` for `t > 0, C > 0`. -/
private theorem log_le_div_add_log {t C : ℝ} (ht : 0 < t) (hC : 0 < C) :
    Real.log t ≤ t / C + Real.log C := by
  have h1 : Real.log (t / C) ≤ t / C - 1 := Real.log_le_sub_one_of_pos (div_pos ht hC)
  rw [Real.log_div ht.ne' hC.ne'] at h1
  linarith

/-- **Core Disc Unconditional `p`-adic 2-Logarithm Lower Bound**:
let `p` be any prime, `α₁ = a₁ / c₁`, `α₂ = a₂ / c₂ ∈ ℚ_{>0}` multiplicatively independent
with `p ∤ a₁ c₁ a₂ c₂` and `‖α₁ - 1‖_p < expRadius p`, `‖α₂ - 1‖_p < expRadius p`.
Let `b₁, b₂ ∈ ℕ_{>0}` be coprime with `p ∤ b₂`.
Then:
`expRadius p * p ^ (- laurentN p (max a₁ c₁) (max a₂ c₂) b₁ b₂ / 2) < ‖b₁ * Padic.log α₁ - b₂ * Padic.log α₂‖_p`. -/
theorem padic_two_log_disc_lower (p : ℕ) [hp : Fact p.Prime]
    {a₁ c₁ a₂ c₂ b₁ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (_hpa₁ : ¬ p ∣ a₁) (hpc₁ : ¬ p ∣ c₁) (_hpa₂ : ¬ p ∣ a₂) (hpc₂ : ¬ p ∣ c₂)
    (hcop : Nat.Coprime b₁ b₂) (hpb₂ : ¬ p ∣ b₂)
    (hdisc₁ : ‖((a₁ : ℚ_[p]) / (c₁ : ℚ_[p])) - 1‖ < expRadius p)
    (hdisc₂ : ‖((a₂ : ℚ_[p]) / (c₂ : ℚ_[p])) - 1‖ < expRadius p)
    (hind : ∀ r s : ℤ, ((a₁ : ℚ) / c₁) ^ r * ((a₂ : ℚ) / c₂) ^ s = 1 → r = 0 ∧ s = 0) :
    expRadius p * (p : ℝ) ^ (-(laurentN p (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ) / 2) <
      ‖(b₁ : ℚ_[p]) * Padic.log ((a₁ : ℚ_[p]) / (c₁ : ℚ_[p])) -
        (b₂ : ℚ_[p]) * Padic.log ((a₂ : ℚ_[p]) / (c₂ : ℚ_[p]))‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hr_pos : 0 < expRadius p := expRadius_pos p
  have hr_lt1 : expRadius p < 1 := expRadius_lt_one p
  set A₁ := max a₁ c₁
  set A₂ := max a₂ c₂
  set A₁' := max A₁ 2
  set A₂' := max A₂ 2
  have hA₁'_ge2 : (2 : ℝ) ≤ (A₁' : ℝ) := by exact_mod_cast le_max_right A₁ 2
  have hA₂'_ge2 : (2 : ℝ) ≤ (A₂' : ℝ) := by exact_mod_cast le_max_right A₂ 2
  have hlogA₁_pos : 0 < Real.log (A₁' : ℝ) := Real.log_pos (by linarith)
  have hlogA₂_pos : 0 < Real.log (A₂' : ℝ) := Real.log_pos (by linarith)
  set u := laurentU p A₂
  set v := laurentV p A₁
  set L := laurentL p A₁ A₂ b₁ b₂
  set R₀ := 2 * L * u
  set S₀ := 2 * L * v
  set K := 2 * L * u * v
  set N := K * L
  have hN_eq : N = laurentN p A₁ A₂ b₁ b₂ := by
    simp only [N, K, laurentN, u, v, L]; ring
  have hu_ge1 : 1 ≤ u := by simp [u, laurentU]
  have hv_ge1 : 1 ≤ v := by simp [v, laurentV]
  have hL_ge6 : 6 ≤ L := by simp [L, laurentL]
  have hK_ge1 : 1 ≤ K :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega)) hu_ge1) hv_ge1
  have hR₀_ge1 : 1 ≤ R₀ := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega)) hu_ge1
  have hS₀_ge1 : 1 ≤ S₀ := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega)) hv_ge1
  have hu_bound : 48 * Real.log (A₂' : ℝ) / Real.log (p : ℝ) ≤ (u : ℝ) := by
    have h1 := Nat.le_ceil (48 * Real.log (A₂' : ℝ) / Real.log (p : ℝ))
    have h2 : (u : ℝ) = (Nat.ceil (48 * Real.log (A₂' : ℝ) / Real.log (p : ℝ)) : ℝ) + 1 := by
      simp [u, laurentU, A₂']
    linarith
  have hv_bound : 48 * Real.log (A₁' : ℝ) / Real.log (p : ℝ) ≤ (v : ℝ) := by
    have h1 := Nat.le_ceil (48 * Real.log (A₁' : ℝ) / Real.log (p : ℝ))
    have h2 : (v : ℝ) = (Nat.ceil (48 * Real.log (A₁' : ℝ) / Real.log (p : ℝ)) : ℝ) + 1 := by
      simp [v, laurentV, A₁']
    linarith
  have hL_bound : 24 / Real.log (p : ℝ) *
      (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
        3 * Real.log (72 / Real.log (p : ℝ)) + 1) ≤ (L : ℝ) := by
    have h1 := Nat.le_ceil (24 / Real.log (p : ℝ) *
      (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
        3 * Real.log (72 / Real.log (p : ℝ)) + 1))
    have h2 : (L : ℝ) = (Nat.ceil (24 / Real.log (p : ℝ) *
      (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
        3 * Real.log (72 / Real.log (p : ℝ)) + 1)) : ℝ) + 6 := by
      simp [L, laurentL, u, v]
    linarith
  set α₁_q : ℚ := (a₁ : ℚ) / c₁
  set α₂_q : ℚ := (a₂ : ℚ) / c₂
  set α₁ : ℚ_[p] := (a₁ : ℚ_[p]) / (c₁ : ℚ_[p])
  set α₂ : ℚ_[p] := (a₂ : ℚ_[p]) / (c₂ : ℚ_[p])
  set Λ : ℚ_[p] := (b₁ : ℚ_[p]) * Padic.log α₁ - (b₂ : ℚ_[p]) * Padic.log α₂
  rw [← hN_eq]
  -- Case 1: Both `b₁ < R₀` and `b₂ < S₀` (small exponents: Liouville directly beats Laurent!).
  by_cases hsmall : b₁ < R₀ ∧ b₂ < S₀
  · have hne_q : α₁_q ^ b₁ ≠ α₂_q ^ b₂ := by
      intro heq
      have hα₂_ne : α₂_q ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr ha₂.ne') (Nat.cast_ne_zero.mpr hc₂.ne')
      have h1 : α₁_q ^ (b₁ : ℤ) * α₂_q ^ (-(b₂ : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, zpow_natCast, heq, mul_inv_cancel₀ (pow_ne_zero _ hα₂_ne)]
      have ⟨h0, _⟩ := hind b₁ (-b₂) h1
      omega
    have hnorm_Λ : ‖Λ‖ = ‖α₁ ^ b₁ - α₂ ^ b₂‖ := by
      have h1 : ‖α₁ ^ b₁ - 1‖ < expRadius p := LogTheory.close_pow hr_lt1.le hdisc₁ b₁
      have h2 : ‖α₂ ^ b₂ - 1‖ < expRadius p := LogTheory.close_pow hr_lt1.le hdisc₂ b₂
      have hlog := LogTheory.norm_log_sub_log (Padic.isLog p) h1 h2
      simpa only [Λ, Padic.log_pow] using hlog
    rw [hnorm_Λ]
    have hliouv := padic_liouville_pow_diff_lower p ha₁ hc₁ ha₂ hc₂ hpc₁ hpc₂ hne_q
    have hA_le : (A₁ : ℝ) ^ b₁ * (A₂ : ℝ) ^ b₂ ≤ (A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂ := by
      gcongr
      · exact_mod_cast le_max_left A₁ 2
      · exact_mod_cast le_max_left A₂ 2
    have hlog_small : Real.log ((A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂) < (N : ℝ) / 2 * Real.log (p : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have h1 : Real.log (A₁' : ℝ) ≤ (v : ℝ) * Real.log (p : ℝ) / 48 := by
        have := (div_le_iff₀ hlp).mp hv_bound
        linarith
      have h2 : Real.log (A₂' : ℝ) ≤ (u : ℝ) * Real.log (p : ℝ) / 48 := by
        have := (div_le_iff₀ hlp).mp hu_bound
        linarith
      have hb₁_r : (b₁ : ℝ) < (2 * L * u : ℝ) := by exact_mod_cast hsmall.1
      have hb₂_r : (b₂ : ℝ) < (2 * L * v : ℝ) := by exact_mod_cast hsmall.2
      have hN_r : (N : ℝ) = 2 * (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) := by
        simp only [N, K]; push_cast; ring
      have hL_r : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge6
      have hu_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge1
      have hv_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge1
      have ht1 : (b₁ : ℝ) * Real.log (A₁' : ℝ) ≤ (2 * (L : ℝ) * (u : ℝ)) * ((v : ℝ) * Real.log (p : ℝ) / 48) :=
        mul_le_mul hb₁_r.le h1 hlogA₁_pos.le (by positivity)
      have ht2 : (b₂ : ℝ) * Real.log (A₂' : ℝ) ≤ (2 * (L : ℝ) * (v : ℝ)) * ((u : ℝ) * Real.log (p : ℝ) / 48) :=
        mul_le_mul hb₂_r.le h2 hlogA₂_pos.le (by positivity)
      have hsum_le : (b₁ : ℝ) * Real.log (A₁' : ℝ) + (b₂ : ℝ) * Real.log (A₂' : ℝ) ≤
          (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 12 := by linarith
      have hstrict : (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 12 <
          (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) := by
        have huv : 0 < (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) := by positivity
        have hLlt : (L : ℝ) / 12 < (L : ℝ) ^ 2 := by
          have : (6 : ℝ) ≤ (L : ℝ) ^ 2 := by
            calc (6 : ℝ) ≤ (L : ℝ) * 1 := by linarith
              _ ≤ (L : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              _ = (L : ℝ) ^ 2 := (sq _).symm
          have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
            calc (L : ℝ) = (L : ℝ) * 1 := (mul_one _).symm
              _ ≤ (L : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              _ = (L : ℝ) ^ 2 := (sq _).symm
          linarith
        calc
          (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 12
            = ((L : ℝ) / 12) * ((u : ℝ) * (v : ℝ) * Real.log (p : ℝ)) := by ring
          _ < (L : ℝ) ^ 2 * ((u : ℝ) * (v : ℝ) * Real.log (p : ℝ)) :=
              mul_lt_mul_of_pos_right hLlt huv
          _ = (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) := by ring
      rw [hN_r]
      linarith
    have hpow_lt : (A₁ : ℝ) ^ b₁ * (A₂ : ℝ) ^ b₂ < (p : ℝ) ^ ((N : ℝ) / 2) := by
      refine hA_le.trans_lt ?_
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (A₁' : ℝ) ^ b₁ * (A₂' : ℝ) ^ b₂),
        Real.rpow_def_of_pos hp_pos, mul_comm (Real.log (p : ℝ))]
      exact Real.exp_lt_exp.mpr hlog_small
    have hinv_gt : (p : ℝ) ^ (-(N : ℝ) / 2) <
        ((max (a₁ : ℝ) (c₁ : ℝ)) ^ b₁ * (max (a₂ : ℝ) (c₂ : ℝ)) ^ b₂)⁻¹ := by
      have hA1c : (A₁ : ℝ) = max (a₁ : ℝ) (c₁ : ℝ) := Nat.cast_max a₁ c₁
      have hA2c : (A₂ : ℝ) = max (a₂ : ℝ) (c₂ : ℝ) := Nat.cast_max a₂ c₂
      rw [← hA1c, ← hA2c, neg_div, Real.rpow_neg hp_pos.le]
      exact inv_strictAnti₀ (by positivity) hpow_lt
    have hrad_lt : expRadius p * (p : ℝ) ^ (-(N : ℝ) / 2) < (p : ℝ) ^ (-(N : ℝ) / 2) := by
      have hpN : 0 < (p : ℝ) ^ (-(N : ℝ) / 2) := Real.rpow_pos_of_pos hp_pos _
      calc
        expRadius p * (p : ℝ) ^ (-(N : ℝ) / 2) < 1 * (p : ℝ) ^ (-(N : ℝ) / 2) :=
          mul_lt_mul_of_pos_right hr_lt1 hpN
        _ = (p : ℝ) ^ (-(N : ℝ) / 2) := one_mul _
    exact hrad_lt.trans (hinv_gt.trans_le hliouv)
  -- Case 2: `R₀ ≤ b₁ ∨ S₀ ≤ b₂` (Laurent interpolation determinant!).
  have hbig : R₀ ≤ b₁ ∨ S₀ ≤ b₂ := by
    by_contra h
    push Not at h
    exact hsmall h
  -- Step 2a: Rectangular interpolation matrix `M_rect` over `ℚ` has full row rank by `laurent_zero_estimate`.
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
            Polynomial.X ^ rowK i).coeff k := by
        simp
      rw [hsum1]
      have hsum2 : (∑ i : Fin N, (Polynomial.C (Polynomial.C (w i) * Polynomial.X ^ rowL i) *
          Polynomial.X ^ rowK i).coeff k).coeff ℓ =
          ∑ i : Fin N, ((Polynomial.C (Polynomial.C (w i) * Polynomial.X ^ rowL i) *
            Polynomial.X ^ rowK i).coeff k).coeff ℓ := by
        simp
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
              have : rowL i < L := (finProdFinEquiv.symm i).2.2
              omega
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
          · simp
      · rw [dite_eq_right hk]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : k ≠ rowK i := by
          have : rowK i < K := (finProdFinEquiv.symm i).1.2
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Polynomial.coeff_zero]
    have hP_degX : P.natDegree < K := by
      refine lt_of_not_ge fun hge ↦ ?_
      by_cases hP0 : P = 0
      · rw [hP0, Polynomial.natDegree_zero] at hge; omega
      · have hlc_ne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
        apply hlc_ne
        ext ℓ
        rw [hP_coeff, dite_eq_right (by omega), Polynomial.coeff_zero]
    have hP_degY : degY P < L := by
      have hle : degY P ≤ L - 1 := by
        rw [degY_le_iff]
        intro k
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
      dsimp only [K, R₀, S₀]
      exact this.le
    have hRS_L2 : (L - 1) ^ 2 < R₀ * S₀ := by
      have h1 : (L - 1) ^ 2 < L ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
      have h2 : L ^ 2 ≤ R₀ * S₀ := by
        dsimp only [R₀, S₀]
        have hLu : L ≤ 2 * L * u := by
          calc L ≤ 2 * L := Nat.le_mul_of_pos_left L (by decide)
            _ ≤ 2 * L * u := Nat.le_mul_of_pos_right _ hu_ge1
        have hLv : L ≤ 2 * L * v := by
          calc L ≤ 2 * L := Nat.le_mul_of_pos_left L (by decide)
            _ ≤ 2 * L * v := Nat.le_mul_of_pos_right _ hv_ge1
        rw [sq]
        exact Nat.mul_le_mul hLu hLv
      exact lt_of_lt_of_le h1 h2
    have hP0 : P = 0 :=
      laurent_zero_estimate hα₁_pos hα₂_pos hind hb₁ hb₂ hcop hK_ge1 (by omega) hR₀_ge1 hS₀_ge1
        hRS_KL hRS_L2 hbig P hP_degX hP_degY hP_van
    ext i
    have hk : rowK i < K := (finProdFinEquiv.symm i).1.2
    have hℓ : rowL i < L := (finProdFinEquiv.symm i).2.2
    have hci := hP_coeff (rowK i) (rowL i)
    rw [hP0, Polynomial.coeff_zero, Polynomial.coeff_zero, dite_eq_left hk, dite_eq_left hℓ] at hci
    have hi_eq : finProdFinEquiv (⟨rowK i, hk⟩, ⟨rowL i, hℓ⟩) = i := by
      change finProdFinEquiv (finProdFinEquiv.symm i) = i
      exact finProdFinEquiv.apply_symm_apply i
    rw [hi_eq] at hci
    exact hci.symm
  -- Step 2b: Extract `N` columns giving a nonsingular `N × N` submatrix `M_sub`.
  obtain ⟨col, hMsub_det_ne⟩ := exists_submatrix_det_ne_zero_of_full_row_rank M_rect hM_full
  let rCol (j : Fin N) : ℕ := (finProdFinEquiv.symm (col j)).1.1
  let sCol (j : Fin N) : ℕ := (finProdFinEquiv.symm (col j)).2.1
  have hrCol_lt : ∀ j, rCol j < R := fun j ↦ (finProdFinEquiv.symm (col j)).1.2
  have hsCol_lt : ∀ j, sCol j < S := fun j ↦ (finProdFinEquiv.symm (col j)).2.2
  set M_sub : Matrix (Fin N) (Fin N) ℚ := M_rect.submatrix id col
  -- Step 2c: Clear denominators to an integer matrix `M_int` with `M_int.det ≠ 0`.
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
      have : rowL i < L := (finProdFinEquiv.symm i).2.2
      omega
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
  have hMint_det_q : (M_int.det : ℚ) = (∏ i, rowScale i) * M_sub.det * (∏ j, colScale j) := by
    have h1 : (M_int.det : ℚ) = (M_int.map (Int.castRingHom ℚ)).det := by
      simpa using (Int.castRingHom ℚ).map_det M_int
    rw [h1, hMint_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hMint_det_ne : M_int.det ≠ 0 := by
    intro h0
    have hq0 : (M_int.det : ℚ) = 0 := by exact_mod_cast h0
    rw [hMint_det_q] at hq0
    have hrs_ne : ∏ i, rowScale i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hb₂.ne')
    have hcs_ne : ∏ j, colScale j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₁.ne'))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₂.ne'))
    exact hMsub_det_ne ((mul_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_right hcs_ne)).resolve_left hrs_ne)
  -- Step 2d: `p`-adic norm of `M_int.det` equals `p`-adic norm of `M_sub.det`.
  have hnorm_b₂ : ‖(b₂ : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpb₂)
  have hnorm_c₁ : ‖(c₁ : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpc₁)
  have hnorm_c₂ : ‖(c₂ : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpc₂)
  have hMint_padic_eq : ‖(M_int.det : ℚ_[p])‖ = ‖(M_sub.map (algebraMap ℚ ℚ_[p])).det‖ := by
    have hcast_eq : (M_int.det : ℚ_[p]) = algebraMap ℚ ℚ_[p] (M_int.det : ℚ) := by simp
    rw [hcast_eq, hMint_det_q, map_mul, map_mul, map_prod, map_prod,
      norm_mul, norm_mul, norm_prod, norm_prod]
    have h1 : ∏ i : Fin N, ‖algebraMap ℚ ℚ_[p] (rowScale i)‖ = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [rowScale, hnorm_b₂]
    have h2 : ∏ j : Fin N, ‖algebraMap ℚ ℚ_[p] (colScale j)‖ = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [colScale, hnorm_c₁, hnorm_c₂]
    have h3 : algebraMap ℚ ℚ_[p] M_sub.det = (M_sub.map (algebraMap ℚ ℚ_[p])).det := by
      simpa using (algebraMap ℚ ℚ_[p]).map_det M_sub
    rw [h1, h2, h3, one_mul, mul_one]
  -- Step 2e: Archimedean upper bound on `|M_int.det|` beats `θ₀ ^ (N * (N - K) / 2)`.
  set θ₀ : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ))
  have hθ₀_pos : 0 < θ₀ := Real.rpow_pos_of_pos hp_pos _
  have hθ₀_lt1 : θ₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  set B_arch : ℝ := 4 * ((b₁ + b₂ : ℕ) : ℝ) * (L : ℝ) * (u : ℝ) * (v : ℝ)
  have hB_pos : 0 < B_arch := by positivity
  have hB_ge1 : 1 ≤ B_arch := by
    have hnat : 1 ≤ 4 * (b₁ + b₂) * L * u * v :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (by omega))
        (by omega)) hu_ge1) hv_ge1
    dsimp only [B_arch]
    exact_mod_cast hnat
  have hMint_arch : |(M_int.det : ℝ)| ≤
      (N.factorial : ℝ) * B_arch ^ (N * (K - 1) / 2) *
        ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) ^ N := by
    have hentry : ∀ i j : Fin N,
        |(M_int i j : ℝ)| ≤
          B_arch ^ (rowK i) * ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) := by
      intro i j
      simp only [M_int, Matrix.of_apply, Int.cast_mul, Int.cast_pow, Int.cast_add,
        Int.cast_natCast, abs_mul, abs_pow]
      have hlin_pos : (0 : ℝ) ≤ (b₂ : ℝ) * (rCol j : ℝ) + (b₁ : ℝ) * (sCol j : ℝ) := by positivity
      have hlin_le : |(b₂ : ℝ) * (rCol j : ℝ) + (b₁ : ℝ) * (sCol j : ℝ)| ≤ B_arch := by
        rw [abs_of_nonneg hlin_pos]
        have hr_le : (rCol j : ℝ) ≤ 4 * (L : ℝ) * (u : ℝ) := by
          have : rCol j ≤ R := (hrCol_lt j).le
          exact_mod_cast (show rCol j ≤ 4 * L * u by
            have hR : R = 4 * L * u := by dsimp only [R, R₀]; ring
            omega)
        have hs_le : (sCol j : ℝ) ≤ 4 * (L : ℝ) * (v : ℝ) := by
          have : sCol j ≤ S := (hsCol_lt j).le
          exact_mod_cast (show sCol j ≤ 4 * L * v by
            have hS : S = 4 * L * v := by dsimp only [S, S₀]; ring
            omega)
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge1
        have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge1
        have hL1 : (0 : ℝ) ≤ (L : ℝ) := by positivity
        have h1 : (b₂ : ℝ) * (rCol j : ℝ) ≤ (b₂ : ℝ) * (4 * (L : ℝ) * (u : ℝ) * (v : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (hr_le.trans ?_) (Nat.cast_nonneg _)
          exact le_mul_of_one_le_right (by positivity) hv1
        have h2 : (b₁ : ℝ) * (sCol j : ℝ) ≤ (b₁ : ℝ) * (4 * (L : ℝ) * (u : ℝ) * (v : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (hs_le.trans ?_) (Nat.cast_nonneg _)
          calc
            4 * (L : ℝ) * (v : ℝ) = (4 * (L : ℝ) * (v : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (4 * (L : ℝ) * (v : ℝ)) * (u : ℝ) := mul_le_mul_of_nonneg_left hu1 (by positivity)
            _ = 4 * (L : ℝ) * (u : ℝ) * (v : ℝ) := by ring
        dsimp only [B_arch]
        push_cast
        linarith
      have hpowB : |(b₂ : ℝ) * (rCol j : ℝ) + (b₁ : ℝ) * (sCol j : ℝ)| ^ rowK i ≤
          B_arch ^ rowK i := pow_le_pow_left₀ (abs_nonneg _) hlin_le _
      have ha₁_le : |(a₁ : ℝ)| ≤ (A₁' : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (le_max_left a₁ c₁).trans (le_max_left A₁ 2)
      have hc₁_le : |(c₁ : ℝ)| ≤ (A₁' : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (le_max_right a₁ c₁).trans (le_max_left A₁ 2)
      have ha₂_le : |(a₂ : ℝ)| ≤ (A₂' : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (le_max_left a₂ c₂).trans (le_max_left A₂ 2)
      have hc₂_le : |(c₂ : ℝ)| ≤ (A₂' : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (le_max_right a₂ c₂).trans (le_max_left A₂ 2)
      have hℓ_le : rowL i ≤ L - 1 := by
        have : rowL i < L := (finProdFinEquiv.symm i).2.2; omega
      have hA1_pow : |(a₁ : ℝ)| ^ (rowL i * rCol j) * |(c₁ : ℝ)| ^ ((L - 1 - rowL i) * rCol j) ≤
          (A₁' : ℝ) ^ (L * R) := by
        calc
          |(a₁ : ℝ)| ^ (rowL i * rCol j) * |(c₁ : ℝ)| ^ ((L - 1 - rowL i) * rCol j)
            ≤ (A₁' : ℝ) ^ (rowL i * rCol j) * (A₁' : ℝ) ^ ((L - 1 - rowL i) * rCol j) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha₁_le _)
                (pow_le_pow_left₀ (abs_nonneg _) hc₁_le _) (by positivity) (by positivity)
          _ = (A₁' : ℝ) ^ ((L - 1) * rCol j) := by
              rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le hℓ_le]
          _ ≤ (A₁' : ℝ) ^ (L * R) :=
              pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul (by omega) (hrCol_lt j).le)
      have hA2_pow : |(a₂ : ℝ)| ^ (rowL i * sCol j) * |(c₂ : ℝ)| ^ ((L - 1 - rowL i) * sCol j) ≤
          (A₂' : ℝ) ^ (L * S) := by
        calc
          |(a₂ : ℝ)| ^ (rowL i * sCol j) * |(c₂ : ℝ)| ^ ((L - 1 - rowL i) * sCol j)
            ≤ (A₂' : ℝ) ^ (rowL i * sCol j) * (A₂' : ℝ) ^ ((L - 1 - rowL i) * sCol j) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha₂_le _)
                (pow_le_pow_left₀ (abs_nonneg _) hc₂_le _) (by positivity) (by positivity)
          _ = (A₂' : ℝ) ^ ((L - 1) * sCol j) := by
              rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le hℓ_le]
          _ ≤ (A₂' : ℝ) ^ (L * S) :=
              pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul (by omega) (hsCol_lt j).le)
      have hA12 : |(a₁ : ℝ)| ^ (rowL i * rCol j) * |(c₁ : ℝ)| ^ ((L - 1 - rowL i) * rCol j) *
          (|(a₂ : ℝ)| ^ (rowL i * sCol j) * |(c₂ : ℝ)| ^ ((L - 1 - rowL i) * sCol j)) ≤
          (A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S) :=
        mul_le_mul hA1_pow hA2_pow (by positivity) (by positivity)
      calc
        |(b₂ : ℝ) * (rCol j : ℝ) + (b₁ : ℝ) * (sCol j : ℝ)| ^ rowK i *
            |(a₁ : ℝ)| ^ (rowL i * rCol j) * |(c₁ : ℝ)| ^ ((L - 1 - rowL i) * rCol j) *
            |(a₂ : ℝ)| ^ (rowL i * sCol j) * |(c₂ : ℝ)| ^ ((L - 1 - rowL i) * sCol j)
          = |(b₂ : ℝ) * (rCol j : ℝ) + (b₁ : ℝ) * (sCol j : ℝ)| ^ rowK i *
              (|(a₁ : ℝ)| ^ (rowL i * rCol j) * |(c₁ : ℝ)| ^ ((L - 1 - rowL i) * rCol j) *
                (|(a₂ : ℝ)| ^ (rowL i * sCol j) * |(c₂ : ℝ)| ^ ((L - 1 - rowL i) * sCol j))) := by
            ring
        _ ≤ B_arch ^ rowK i * ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) :=
            mul_le_mul hpowB hA12 (by positivity) (by positivity)
    have hdet_le := int_abs_det_le_factorial_mul_prod_bounds M_int
      (fun i ↦ B_arch ^ rowK i) (fun _ ↦ (A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) hentry
    have hprod_B : ∏ i : Fin N, B_arch ^ rowK i = B_arch ^ (N * (K - 1) / 2) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have h2 := two_mul_sum_rowK K L
      dsimp only [N]
      omega
    have hprod_A : ∏ _j : Fin N, ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) =
        ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) ^ N := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rwa [hprod_B, hprod_A] at hdet_le
  -- Prove `θ₀ ^ (N * (N - K) / 2) < |(M_int.det : ℝ)|⁻¹`.
  have harch_beats : θ₀ ^ (N * (N - K) / 2) < (|(M_int.det : ℝ)|)⁻¹ := by
    have hdet_pos : 0 < |(M_int.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hMint_det_ne)
    -- Equivalently `log |M_int.det| < (N * (N - K) / 2) * (log p / 2)`.
    have hlog_lt : Real.log |(M_int.det : ℝ)| <
        ((N * (N - K) / 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / 2) := by
      have hfact_le : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by
        exact_mod_cast Nat.factorial_le_pow N
      have hN_pos_nat : 0 < N := Nat.mul_pos hK_ge1 (by omega)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
      have hlog_det : Real.log |(M_int.det : ℝ)| ≤
          (N : ℝ) * (Real.log (N : ℝ) + ((K : ℝ) / 2) * Real.log B_arch +
            (L : ℝ) * (R : ℝ) * Real.log (A₁' : ℝ) + (L : ℝ) * (S : ℝ) * Real.log (A₂' : ℝ)) := by
        have hle1 : |(M_int.det : ℝ)| ≤
            (N : ℝ) ^ N * B_arch ^ (N * (K - 1) / 2) *
              ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) ^ N := by
          refine hMint_arch.trans ?_
          gcongr
        have hlogA : Real.log ((A₁' : ℝ) ^ (L * R) * (A₂' : ℝ) ^ (L * S)) =
            ((L * R : ℕ) : ℝ) * Real.log (A₁' : ℝ) + ((L * S : ℕ) : ℝ) * Real.log (A₂' : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        have hlg := Real.log_le_log hdet_pos hle1
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, hlogA] at hlg
        have hdiv_le : ((N * (K - 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) * ((K : ℝ) / 2) := by
          have h1 : 2 * (N * (K - 1) / 2) ≤ N * K := by
            have := Nat.mul_div_le (N * (K - 1)) 2
            have : N * (K - 1) ≤ N * K := Nat.mul_le_mul_left N (Nat.sub_le K 1)
            omega
          have h1r : (2 : ℝ) * ((N * (K - 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) * (K : ℝ) := by
            exact_mod_cast h1
          linarith
        have hlogB_nonneg : 0 ≤ Real.log B_arch := Real.log_nonneg hB_ge1
        have hmul_B : ((N * (K - 1) / 2 : ℕ) : ℝ) * Real.log B_arch ≤
            (N : ℝ) * ((K : ℝ) / 2) * Real.log B_arch :=
          mul_le_mul_of_nonneg_right hdiv_le hlogB_nonneg
        push_cast at hlg ⊢
        linarith
      -- Now divide the target inequality by `N * L² * u * v`!
      have hdiv_exact : 2 * (N * (N - K) / 2) = N * (N - K) := by
        have heven : 2 ∣ N := by simp only [N, K]; exact ⟨L * u * v * L, by ring⟩
        rcases heven with ⟨q, hq⟩
        rw [hq, mul_assoc, Nat.mul_div_right _ (by decide)]
      have hNK_r : ((N * (N - K) / 2 : ℕ) : ℝ) = (N : ℝ) * ((L : ℝ) * ((L : ℝ) - 1) * (u : ℝ) * (v : ℝ)) := by
        have h1 : (2 : ℝ) * ((N * (N - K) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N - K : ℕ) : ℝ) := by
          exact_mod_cast hdiv_exact
        have hKN_le : K ≤ N := Nat.le_mul_of_pos_right K (by omega)
        have hNK_sub : ((N - K : ℕ) : ℝ) = 2 * (L : ℝ) * ((L : ℝ) - 1) * (u : ℝ) * (v : ℝ) := by
          rw [Nat.cast_sub hKN_le]
          simp only [N, K]; push_cast; ring
        rw [hNK_sub] at h1
        linarith
      -- Bound each of the 4 terms inside `N * (...)` by `L² * u * v * log p / 12`!
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
      have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
      have hterm_log : Real.log (N : ℝ) + ((K : ℝ) / 2) * Real.log B_arch <
          (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 6 := by
        have hlogN_le : Real.log (N : ℝ) ≤ (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (N : ℝ) := by
          have h1 : (1 : ℝ) ≤ (L : ℝ) * (u : ℝ) * (v : ℝ) := by
            have : 1 ≤ L * u * v := Nat.mul_pos (Nat.mul_pos (by omega) hu_ge1) hv_ge1
            exact_mod_cast this
          have h2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos_nat)
          exact le_mul_of_one_le_left h2 h1
        have hK_half : (K : ℝ) / 2 = (L : ℝ) * (u : ℝ) * (v : ℝ) := by
          simp only [K]; push_cast; ring
        have hsum_logs : Real.log (N : ℝ) + Real.log B_arch < (L : ℝ) * Real.log (p : ℝ) / 6 := by
          have hN_B : (N : ℝ) * B_arch =
              (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) * (L : ℝ) ^ 3 := by
            simp only [N, K, B_arch]; push_cast; ring
          rw [← Real.log_mul hN_pos.ne' hB_pos.ne', hN_B,
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          have hlogL := log_le_div_add_log hL_pos (div_pos (by norm_num : (0 : ℝ) < 72) hlp)
          have hdiv72 : (L : ℝ) / (72 / Real.log (p : ℝ)) = (L : ℝ) * Real.log (p : ℝ) / 72 := by
            field_simp [hlp.ne']
          rw [hdiv72] at hlogL
          have hL_ineq : Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
              3 * Real.log (72 / Real.log (p : ℝ)) + 1 ≤ (L : ℝ) * Real.log (p : ℝ) / 24 := by
            have := mul_le_mul_of_nonneg_left hL_bound hlp.le
            have hcancel : Real.log (p : ℝ) * (24 / Real.log (p : ℝ)) = 24 := by
              field_simp [hlp.ne']
            linarith [show Real.log (p : ℝ) * (24 / Real.log (p : ℝ) *
              (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
                3 * Real.log (72 / Real.log (p : ℝ)) + 1)) =
              24 * (Real.log (8 * ((b₁ + b₂ : ℕ) : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2) +
                3 * Real.log (72 / Real.log (p : ℝ)) + 1) by rw [← mul_assoc, hcancel]]
          have hLlp : 0 < (L : ℝ) * Real.log (p : ℝ) := mul_pos hL_pos hlp
          push_cast at hL_ineq ⊢
          linarith
        rw [hK_half]
        have hpos_luv : 0 < (L : ℝ) * (u : ℝ) * (v : ℝ) := by positivity
        calc
          Real.log (N : ℝ) + (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log B_arch
            ≤ (L : ℝ) * (u : ℝ) * (v : ℝ) * (Real.log (N : ℝ) + Real.log B_arch) := by linarith
          _ < (L : ℝ) * (u : ℝ) * (v : ℝ) * ((L : ℝ) * Real.log (p : ℝ) / 6) :=
              mul_lt_mul_of_pos_left hsum_logs hpos_luv
          _ = (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 6 := by ring
      have hterm_A1 : (L : ℝ) * (R : ℝ) * Real.log (A₁' : ℝ) ≤
          (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 12 := by
        have h1 : Real.log (A₁' : ℝ) ≤ (v : ℝ) * Real.log (p : ℝ) / 48 := by
          have := (div_le_iff₀ hlp).mp hv_bound; linarith
        have hR_r : (R : ℝ) = 4 * (L : ℝ) * (u : ℝ) := by simp only [R, R₀]; push_cast; ring
        rw [hR_r]
        have hpos : 0 ≤ (L : ℝ) * (4 * (L : ℝ) * (u : ℝ)) := by positivity
        calc
          (L : ℝ) * (4 * (L : ℝ) * (u : ℝ)) * Real.log (A₁' : ℝ)
            ≤ (L : ℝ) * (4 * (L : ℝ) * (u : ℝ)) * ((v : ℝ) * Real.log (p : ℝ) / 48) :=
              mul_le_mul_of_nonneg_left h1 hpos
          _ = (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 12 := by ring
      have hterm_A2 : (L : ℝ) * (S : ℝ) * Real.log (A₂' : ℝ) ≤
          (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 12 := by
        have h2 : Real.log (A₂' : ℝ) ≤ (u : ℝ) * Real.log (p : ℝ) / 48 := by
          have := (div_le_iff₀ hlp).mp hu_bound; linarith
        have hS_r : (S : ℝ) = 4 * (L : ℝ) * (v : ℝ) := by simp only [S, S₀]; push_cast; ring
        rw [hS_r]
        have hpos : 0 ≤ (L : ℝ) * (4 * (L : ℝ) * (v : ℝ)) := by positivity
        calc
          (L : ℝ) * (4 * (L : ℝ) * (v : ℝ)) * Real.log (A₂' : ℝ)
            ≤ (L : ℝ) * (4 * (L : ℝ) * (v : ℝ)) * ((u : ℝ) * Real.log (p : ℝ) / 48) :=
              mul_le_mul_of_nonneg_left h2 hpos
          _ = (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 12 := by ring
      have hinner_lt : Real.log (N : ℝ) + ((K : ℝ) / 2) * Real.log B_arch +
          (L : ℝ) * (R : ℝ) * Real.log (A₁' : ℝ) + (L : ℝ) * (S : ℝ) * Real.log (A₂' : ℝ) <
          (L : ℝ) * ((L : ℝ) - 1) * (u : ℝ) * (v : ℝ) * (Real.log (p : ℝ) / 2) := by
        have hL6_r : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge6
        have hsum_lt : Real.log (N : ℝ) + ((K : ℝ) / 2) * Real.log B_arch +
            (L : ℝ) * (R : ℝ) * Real.log (A₁' : ℝ) + (L : ℝ) * (S : ℝ) * Real.log (A₂' : ℝ) <
            (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 3 := by linarith
        have hgap : (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 3 ≤
            (L : ℝ) * ((L : ℝ) - 1) * (u : ℝ) * (v : ℝ) * (Real.log (p : ℝ) / 2) := by
          have huvp : 0 ≤ (L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) := by positivity
          have hcoef : (L : ℝ) / 3 ≤ ((L : ℝ) - 1) / 2 := by linarith
          calc
            (L : ℝ) ^ 2 * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ) / 3
              = ((L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ)) * ((L : ℝ) / 3) := by ring
            _ ≤ ((L : ℝ) * (u : ℝ) * (v : ℝ) * Real.log (p : ℝ)) * (((L : ℝ) - 1) / 2) :=
                mul_le_mul_of_nonneg_left hcoef huvp
            _ = (L : ℝ) * ((L : ℝ) - 1) * (u : ℝ) * (v : ℝ) * (Real.log (p : ℝ) / 2) := by ring
        exact hsum_lt.trans_le hgap
      rw [hNK_r, mul_assoc]
      exact hlog_det.trans_lt (mul_lt_mul_of_pos_left hinner_lt hN_pos)
    have hθ_inv : (θ₀ ^ (N * (N - K) / 2))⁻¹ =
        Real.exp (((N * (N - K) / 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / 2)) := by
      dsimp only [θ₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg hp_pos.le,
        Real.rpow_def_of_pos hp_pos]
      congr 1
      ring
    rw [← inv_lt_inv₀ (inv_pos.mpr hdet_pos) (pow_pos hθ₀_pos _), inv_inv, hθ_inv,
      ← Real.exp_log hdet_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  -- Step 2f: Contradiction if `‖Λ‖ ≤ expRadius p * p ^ (-N / 2)`.
  by_contra hle
  push Not at hle
  set lam : ℚ_[p] := Λ / (b₂ : ℚ_[p])
  have hb₂_p_ne : (b₂ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
  have hnorm_lam : ‖lam‖ = ‖Λ‖ := by
    rw [norm_div, hnorm_b₂, div_one]
  have hlam_bound : ‖lam‖ / expRadius p ≤ θ₀ ^ N := by
    rw [hnorm_lam, div_le_iff₀ hr_pos]
    have hθN : θ₀ ^ N = (p : ℝ) ^ (-(N : ℝ) / 2) := by
      dsimp only [θ₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      congr 1; ring
    rw [hθN, mul_comm]
    exact hle
  -- Check `‖Padic.log α₁‖ / expRadius p ≤ θ₀`.
  have hα₁_ne1 : α₁ ≠ 1 := by
    intro h1
    have hq1 : α₁_q = 1 := by
      have : (a₁ : ℚ_[p]) = (c₁ : ℚ_[p]) := by
        have hc₁p : (c₁ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hc₁.ne'
        exact (div_eq_one_iff_eq hc₁p).mp h1
      have hnat : a₁ = c₁ := by exact_mod_cast this
      simp [α₁_q, hnat, Nat.cast_ne_zero.mpr hc₁.ne']
    have ⟨h0, _⟩ := hind 1 0 (by simp [hq1])
    omega
  have hl₁_bound : ‖Padic.log α₁‖ / expRadius p ≤ θ₀ := by
    rw [Padic.norm_log hdisc₁]
    exact padic_norm_div_expRadius_le_inv_sqrt_p p (sub_ne_zero.mpr hα₁_ne1) hdisc₁
  -- Identify `M_sub.map (algebraMap ℚ ℚ_[p])` with the analytic exponential matrix!
  let z_p : Fin N → ℚ_[p] := fun j ↦ (rCol j : ℚ_[p]) + (sCol j : ℚ_[p]) * ((b₁ : ℚ_[p]) / (b₂ : ℚ_[p]))
  have hz_le1 : ∀ j, ‖z_p j‖ ≤ 1 := fun j ↦ by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
    · rw [norm_mul, norm_div, hnorm_b₂, div_one]
      have h1 : ‖(sCol j : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
      have h2 : ‖(b₁ : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hMsub_eq_an : M_sub.map (algebraMap ℚ ℚ_[p]) =
      Matrix.of fun i j : Fin N ↦
        (z_p j) ^ (rowK i) *
          NormedSpace.exp ((rowL i : ℚ_[p]) * Padic.log α₁ * z_p j) *
          NormedSpace.exp (-((rowL i : ℚ_[p]) * (sCol j : ℚ_[p]) * lam)) := by
    ext i j
    simp only [Matrix.map_apply, M_sub, Matrix.submatrix_apply, id_eq, M_rect, Matrix.of_apply,
      map_mul, map_pow, map_add, map_div₀, map_natCast, β_q, α₁_q, α₂_q]
    have hlog1_lt : ‖Padic.log α₁‖ < expRadius p := by
      rw [Padic.norm_log hdisc₁]; exact hdisc₁
    have hlog2_lt : ‖Padic.log α₂‖ < expRadius p := by
      rw [Padic.norm_log hdisc₂]; exact hdisc₂
    have hlam_lt : ‖lam‖ < expRadius p := by
      have h1 : ‖lam‖ ≤ θ₀ ^ N * expRadius p := (div_le_iff₀ hr_pos).mp hlam_bound
      have hNpos : N ≠ 0 := (Nat.mul_pos hK_ge1 (by omega)).ne'
      have hθN_lt : θ₀ ^ N < 1 := pow_lt_one₀ hθ₀_pos.le hθ₀_lt1 hNpos
      exact h1.trans_lt ((mul_lt_mul_of_pos_right hθN_lt hr_pos).trans_eq (one_mul _))
    have harg1 : ‖(rowL i : ℚ_[p]) * Padic.log α₁ * z_p j‖ < expRadius p := by
      rw [norm_mul, norm_mul]
      have hℓ : ‖(rowL i : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
      have h1 : ‖(rowL i : ℚ_[p])‖ * ‖Padic.log α₁‖ ≤ ‖Padic.log α₁‖ :=
        (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)).trans (by rw [one_mul])
      have h2 : ‖(rowL i : ℚ_[p])‖ * ‖Padic.log α₁‖ * ‖z_p j‖ ≤ ‖Padic.log α₁‖ * 1 :=
        mul_le_mul h1 (hz_le1 j) (norm_nonneg _) (norm_nonneg _)
      exact (h2.trans (by rw [mul_one])).trans_lt hlog1_lt
    have harg2 : ‖-((rowL i : ℚ_[p]) * (sCol j : ℚ_[p]) * lam)‖ < expRadius p := by
      rw [norm_neg, norm_mul, norm_mul]
      have hℓ : ‖(rowL i : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
      have hsj : ‖(sCol j : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
      have h1 : ‖(rowL i : ℚ_[p])‖ * ‖(sCol j : ℚ_[p])‖ ≤ 1 :=
        (mul_le_mul hℓ hsj (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      exact ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by rw [one_mul])).trans_lt hlam_lt
    have hexp_comb :
        NormedSpace.exp ((rowL i : ℚ_[p]) * Padic.log α₁ * z_p j) *
          NormedSpace.exp (-((rowL i : ℚ_[p]) * (sCol j : ℚ_[p]) * lam)) =
          (α₁ ^ rCol j * α₂ ^ sCol j) ^ (rowL i) := by
      rw [← LogTheory.exp_add harg1 harg2]
      have hsum_arg :
          (rowL i : ℚ_[p]) * Padic.log α₁ * z_p j +
            -((rowL i : ℚ_[p]) * (sCol j : ℚ_[p]) * lam) =
          ((rowL i * rCol j : ℕ) : ℚ_[p]) * Padic.log α₁ +
            ((rowL i * sCol j : ℕ) : ℚ_[p]) * Padic.log α₂ := by
        simp only [z_p, lam, Λ, Nat.cast_mul]
        field_simp [hb₂_p_ne]
        ring
      rw [hsum_arg]
      have ha1 : ‖((rowL i * rCol j : ℕ) : ℚ_[p]) * Padic.log α₁‖ < expRadius p := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)).trans_lt hlog1_lt
      have ha2 : ‖((rowL i * sCol j : ℕ) : ℚ_[p]) * Padic.log α₂‖ < expRadius p := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)).trans_lt hlog2_lt
      rw [LogTheory.exp_add ha1 ha2, LogTheory.exp_nat_mul hlog1_lt,
        LogTheory.exp_nat_mul hlog2_lt, Padic.exp_log hdisc₁, Padic.exp_log hdisc₂,
        mul_pow, ← pow_mul, ← pow_mul, mul_comm (rCol j), mul_comm (sCol j)]
    conv_rhs => rw [mul_assoc, hexp_comb]
  have hpadic_up : ‖(M_int.det : ℚ_[p])‖ ≤ θ₀ ^ (N * (N - K) / 2) := by
    rw [hMint_padic_eq, hMsub_eq_an]
    exact padic_interpolation_det_upper p hK_ge1 (by omega) z_p hz_le1 sCol
      hθ₀_pos hθ₀_lt1 hl₁_bound hlam_bound
  have hliouv_det : (|(M_int.det : ℝ)|)⁻¹ ≤ ‖(M_int.det : ℚ_[p])‖ :=
    padic_liouville_int_lower p hMint_det_ne
  linarith

/-! ### Part 4 — Full General Unconditional `p`-adic 2-Logarithm Lower Bound -/

/-- Disc-lifting exponent `g(p)`: `2` if `p = 2` (since odd squares are `≡ 1 (mod 8)`),
and `p - 1` if `p` is odd (since `a ^ (p - 1) ≡ 1 (mod p)` by Fermat's Little Theorem). -/
@[expose] def discLiftExp (p : ℕ) : ℕ :=
  if p = 2 then 2 else p - 1

theorem discLiftExp_pos (p : ℕ) [hp : Fact p.Prime] : 0 < discLiftExp p := by
  unfold discLiftExp
  split_ifs with h
  · decide
  · have := hp.out.two_le; omega

theorem discLiftExp_le (p : ℕ) : discLiftExp p ≤ p := by
  unfold discLiftExp
  split_ifs with h
  · omega
  · omega

/-- Lifting any `p`-adic unit `a / c` (`p ∤ a c`) into the open exponential disc `‖x - 1‖ < expRadius p`. -/
theorem norm_pow_discLiftExp_sub_one_lt_expRadius (p : ℕ) [hp : Fact p.Prime]
    {a c : ℕ} (_ha : 0 < a) (hc : 0 < c) (hpa : ¬ p ∣ a) (hpc : ¬ p ∣ c) :
    ‖((a : ℚ_[p]) / (c : ℚ_[p])) ^ discLiftExp p - 1‖ < expRadius p := by
  have hc_ne : (c : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hnorm_c : ‖(c : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpc)
  have hdiff : ((a : ℚ_[p]) / (c : ℚ_[p])) ^ discLiftExp p - 1 =
      ((((a ^ discLiftExp p : ℕ) : ℤ) - ((c ^ discLiftExp p : ℕ) : ℤ) : ℤ) : ℚ_[p]) /
        ((c : ℚ_[p]) ^ discLiftExp p) := by
    rw [div_pow, div_sub_one (pow_ne_zero _ hc_ne)]
    push_cast; rfl
  rw [hdiff, norm_div, norm_pow, hnorm_c, one_pow, div_one]
  by_cases hp2 : p = 2
  · subst hp2
    have ha_mod : a % 2 = 1 := by
      have hlt := Nat.mod_lt a (by decide : 0 < 2)
      have hne : a % 2 ≠ 0 := fun h0 ↦ hpa (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hc_mod : c % 2 = 1 := by
      have hlt := Nat.mod_lt c (by decide : 0 < 2)
      have hne : c % 2 ≠ 0 := fun h0 ↦ hpc (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hdvd4 : (4 : ℤ) ∣ ((a ^ 2 : ℕ) : ℤ) - ((c ^ 2 : ℕ) : ℤ) := by
      have ha_eq : a = 2 * (a / 2) + 1 := by omega
      have hc_eq : c = 2 * (c / 2) + 1 := by omega
      refine ⟨((a / 2 : ℕ) : ℤ) ^ 2 + (a / 2 : ℕ) - ((c / 2 : ℕ) : ℤ) ^ 2 - (c / 2 : ℕ), ?_⟩
      have h1 : ((a ^ 2 : ℕ) : ℤ) = (2 * ((a / 2 : ℕ) : ℤ) + 1) ^ 2 := by
        have hnat : a ^ 2 = (2 * (a / 2) + 1) ^ 2 := by conv_lhs => rw [ha_eq]
        exact_mod_cast hnat
      have h2 : ((c ^ 2 : ℕ) : ℤ) = (2 * ((c / 2 : ℕ) : ℤ) + 1) ^ 2 := by
        have hnat : c ^ 2 = (2 * (c / 2) + 1) ^ 2 := by conv_lhs => rw [hc_eq]
        exact_mod_cast hnat
      rw [h1, h2]; ring
    rcases hdvd4 with ⟨k, hk⟩
    have hnorm_le :
        ‖((((a ^ discLiftExp 2 : ℕ) : ℤ) - ((c ^ discLiftExp 2 : ℕ) : ℤ) : ℤ) : ℚ_[2])‖ ≤
        (1 / 4 : ℝ) := by
      have hg2 : discLiftExp 2 = 2 := by simp [discLiftExp]
      rw [hg2, hk, Int.cast_mul, norm_mul]
      have h4 : ‖((4 : ℤ) : ℚ_[2])‖ = (1 / 4 : ℝ) := by
        have : ((4 : ℤ) : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 2 := by norm_num
        rw [this, norm_pow, Padic.norm_p]
        norm_num
      rw [h4]
      exact mul_le_of_le_one_right (by norm_num) (Padic.norm_int_le_one k)
    have hexp2 : expRadius 2 = (1 / 2 : ℝ) := by
      rw [expRadius]; norm_num
    rw [hexp2]
    linarith
  · have hp3 : 2 < p := by
      have := hp.out.two_le; omega
    have hdisc_eq : discLiftExp p = p - 1 := by simp [discLiftExp, hp2]
    rw [hdisc_eq]
    have hdvd_p : (p : ℤ) ∣ ((a ^ (p - 1) : ℕ) : ℤ) - ((c ^ (p - 1) : ℕ) : ℤ) := by
      have hfa : (a : ZMod p) ^ (p - 1) = 1 :=
        ZMod.pow_card_sub_one_eq_one (by
          intro h0
          exact hpa ((ZMod.natCast_eq_zero_iff a p).mp h0))
      have hfc : (c : ZMod p) ^ (p - 1) = 1 :=
        ZMod.pow_card_sub_one_eq_one (by
          intro h0
          exact hpc ((ZMod.natCast_eq_zero_iff c p).mp h0))
      have hsub0 : ((((a ^ (p - 1) : ℕ) : ℤ) - ((c ^ (p - 1) : ℕ) : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hfa, hfc, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub0
    rcases hdvd_p with ⟨k, hk⟩
    have hnorm_le :
        ‖((((a ^ (p - 1) : ℕ) : ℤ) - ((c ^ (p - 1) : ℕ) : ℤ) : ℤ) : ℚ_[p])‖ ≤
        (p : ℝ)⁻¹ := by
      rw [hk, Int.cast_mul, Int.cast_natCast, norm_mul, Padic.norm_p]
      exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one k)
    exact hnorm_le.trans_lt (inv_p_lt_expRadius_of_two_lt p hp3)

/-- Explicit valuation upper bound `C(p, A₁, A₂, b₁, b₂)` for the general `p`-adic 2-log theorem.
Grows like `O_p((log(b₁ + b₂) + log log A₁ + log log A₂)² * log A₁ * log A₂)` for fixed `p`. -/
@[expose] noncomputable def laurentGeneralN (p A₁ A₂ b₁ b₂ : ℕ) : ℕ :=
  let g := discLiftExp p
  max (laurentN p (A₁ ^ g) (A₂ ^ g) b₁ b₂) (laurentN p (A₂ ^ g) (A₁ ^ g) b₂ b₁)

/-- Explicit real lower bound for `‖b₁ * Padic.log (a₁/c₁) - b₂ * Padic.log (a₂/c₂)‖_p`
in the completely general unconditional theorem (covering both multiplicatively independent
and multiplicatively dependent pairs). -/
@[expose] noncomputable def laurentLowerBound (p A₁ A₂ b₁ b₂ : ℕ) : ℝ :=
  min
    (expRadius p * (p : ℝ) ^ (-(laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) / 2) /
      ((p : ℝ) * (max b₁ b₂ : ℝ)))
    (((p : ℝ) * ((b₁ + b₂ : ℕ) : ℝ) *
      ((max (max A₁ A₂) 2 : ℕ) : ℝ) ^ (discLiftExp p + 1))⁻¹)

/-- **HEADLINE UNCONDITIONAL `p`-ADIC 2-LOGARITHM LOWER BOUND (Laurent 1994 / Bugeaud–Laurent 1996)**:
for EVERY prime `p` (including `p = 2`), EVERY positive `a₁, c₁, a₂, c₂` coprime to `p`,
and EVERY positive `b₁, b₂` with `(a₁ / c₁) ^ b₁ ≠ (a₂ / c₂) ^ b₂`:
`laurentLowerBound p (max a₁ c₁) (max a₂ c₂) b₁ b₂ ≤ ‖b₁ * Padic.log (a₁/c₁) - b₂ * Padic.log (a₂/c₂)‖_p`. -/
theorem padic_two_log_lower_explicit (p : ℕ) [hp : Fact p.Prime]
    {a₁ c₁ a₂ c₂ b₁ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hpa₁ : ¬ p ∣ a₁) (hpc₁ : ¬ p ∣ c₁) (hpa₂ : ¬ p ∣ a₂) (hpc₂ : ¬ p ∣ c₂)
    (hne : ((a₁ : ℚ) / c₁) ^ b₁ ≠ ((a₂ : ℚ) / c₂) ^ b₂) :
    laurentLowerBound p (max a₁ c₁) (max a₂ c₂) b₁ b₂ ≤
      ‖(b₁ : ℚ_[p]) * Padic.log ((a₁ : ℚ_[p]) / (c₁ : ℚ_[p])) -
        (b₂ : ℚ_[p]) * Padic.log ((a₂ : ℚ_[p]) / (c₂ : ℚ_[p]))‖ := by
  set g := discLiftExp p
  have hg_pos : 0 < g := discLiftExp_pos p
  have hg_le : g ≤ p := discLiftExp_le p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  set A₁ := max a₁ c₁
  set A₂ := max a₂ c₂
  set Amax := max (max A₁ A₂) 2
  set α₁_q : ℚ := (a₁ : ℚ) / c₁
  set α₂_q : ℚ := (a₂ : ℚ) / c₂
  set α₁ : ℚ_[p] := (a₁ : ℚ_[p]) / (c₁ : ℚ_[p])
  set α₂ : ℚ_[p] := (a₂ : ℚ_[p]) / (c₂ : ℚ_[p])
  set Λ : ℚ_[p] := (b₁ : ℚ_[p]) * Padic.log α₁ - (b₂ : ℚ_[p]) * Padic.log α₂
  -- Lift into the exponential disc via `g = discLiftExp p`.
  have hdisc₁ : ‖((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p]) - 1‖ < expRadius p := by
    have h := norm_pow_discLiftExp_sub_one_lt_expRadius p ha₁ hc₁ hpa₁ hpc₁
    simpa only [div_pow, Nat.cast_pow] using h
  have hdisc₂ : ‖((a₂ ^ g : ℕ) : ℚ_[p]) / ((c₂ ^ g : ℕ) : ℚ_[p]) - 1‖ < expRadius p := by
    have h := norm_pow_discLiftExp_sub_one_lt_expRadius p ha₂ hc₂ hpa₂ hpc₂
    simpa only [div_pow, Nat.cast_pow] using h
  have hlog_lift : (g : ℚ_[p]) * Λ =
      (b₁ : ℚ_[p]) * Padic.log (((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p])) -
        (b₂ : ℚ_[p]) * Padic.log (((a₂ ^ g : ℕ) : ℚ_[p]) / ((c₂ ^ g : ℕ) : ℚ_[p])) := by
    have h1 : Padic.log (((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p])) =
        (g : ℚ_[p]) * Padic.log α₁ := by
      have : ((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p]) = α₁ ^ g := by
        simp [α₁, div_pow]
      rw [this, Padic.log_pow]
    have h2 : Padic.log (((a₂ ^ g : ℕ) : ℚ_[p]) / ((c₂ ^ g : ℕ) : ℚ_[p])) =
        (g : ℚ_[p]) * Padic.log α₂ := by
      have : ((a₂ ^ g : ℕ) : ℚ_[p]) / ((c₂ ^ g : ℕ) : ℚ_[p]) = α₂ ^ g := by
        simp [α₂, div_pow]
      rw [this, Padic.log_pow]
    rw [h1, h2]
    dsimp only [Λ]
    ring
  -- Split on whether `α₁_q, α₂_q` are multiplicatively independent!
  by_cases hind : ∀ r s : ℤ, α₁_q ^ r * α₂_q ^ s = 1 → r = 0 ∧ s = 0
  · -- Multiplicatively independent case: divide `(b₁, b₂)` by `d = gcd b₁ b₂` and apply `padic_two_log_disc_lower`.
    refine le_trans (min_le_left _ _) ?_
    set d := Nat.gcd b₁ b₂
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b₂ hb₁
    have hd_le : d ≤ max b₁ b₂ := (Nat.gcd_le_left b₂ hb₁).trans (le_max_left b₁ b₂)
    set b₁' := b₁ / d
    set b₂' := b₂ / d
    have hb₁_eq : b₁ = d * b₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₂)).symm
    have hb₂_eq : b₂ = d * b₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₂)).symm
    have hb₁'_pos : 0 < b₁' := by
      have : 0 < d * b₁' := hb₁_eq ▸ hb₁
      exact Nat.pos_of_mul_pos_left this
    have hb₂'_pos : 0 < b₂' := by
      have : 0 < d * b₂' := hb₂_eq ▸ hb₂
      exact Nat.pos_of_mul_pos_left this
    have hcop' : Nat.Coprime b₁' b₂' := Nat.coprime_div_gcd_div_gcd hd_pos
    have hb₁'_le : b₁' ≤ b₁ := Nat.div_le_self b₁ d
    have hb₂'_le : b₂' ≤ b₂ := Nat.div_le_self b₂ d
    have hind_g : ∀ r s : ℤ, (((a₁ ^ g : ℕ) : ℚ) / (c₁ ^ g : ℕ)) ^ r *
        (((a₂ ^ g : ℕ) : ℚ) / (c₂ ^ g : ℕ)) ^ s = 1 → r = 0 ∧ s = 0 := by
      intro r s h
      have heq : α₁_q ^ ((g : ℤ) * r) * α₂_q ^ ((g : ℤ) * s) = 1 := by
        rw [zpow_mul, zpow_mul]
        simpa only [α₁_q, α₂_q, div_pow, Nat.cast_pow, zpow_natCast] using h
      obtain ⟨h1, h2⟩ := hind (g * r) (g * s) heq
      have hgZ : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
      exact ⟨(mul_eq_zero.mp h1).resolve_left hgZ, (mul_eq_zero.mp h2).resolve_left hgZ⟩
    have hpa₁g : ¬ p ∣ a₁ ^ g := fun h ↦ hpa₁ (hp.out.dvd_of_dvd_pow h)
    have hpc₁g : ¬ p ∣ c₁ ^ g := fun h ↦ hpc₁ (hp.out.dvd_of_dvd_pow h)
    have hpa₂g : ¬ p ∣ a₂ ^ g := fun h ↦ hpa₂ (hp.out.dvd_of_dvd_pow h)
    have hpc₂g : ¬ p ∣ c₂ ^ g := fun h ↦ hpc₂ (hp.out.dvd_of_dvd_pow h)
    have hmax₁ : max (a₁ ^ g) (c₁ ^ g) = A₁ ^ g := by
      dsimp only [A₁]
      rcases le_total a₁ c₁ with h | h
      · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h g)]
      · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h g)]
    have hmax₂ : max (a₂ ^ g) (c₂ ^ g) = A₂ ^ g := by
      dsimp only [A₂]
      rcases le_total a₂ c₂ with h | h
      · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h g)]
      · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h g)]
    have hΛ_factor : (g : ℚ_[p]) * Λ = (d : ℚ_[p]) *
        ((b₁' : ℚ_[p]) * Padic.log (((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p])) -
          (b₂' : ℚ_[p]) * Padic.log (((a₂ ^ g : ℕ) : ℚ_[p]) / ((c₂ ^ g : ℕ) : ℚ_[p]))) := by
      rw [hlog_lift, hb₁_eq, hb₂_eq, Nat.cast_mul, Nat.cast_mul]
      ring
    set Λ' : ℚ_[p] :=
      (b₁' : ℚ_[p]) * Padic.log (((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p])) -
        (b₂' : ℚ_[p]) * Padic.log (((a₂ ^ g : ℕ) : ℚ_[p]) / ((c₂ ^ g : ℕ) : ℚ_[p]))
    have hN_mono : ∀ X₁ X₂ x₁ x₂ y₁ y₂ : ℕ, x₁ ≤ y₁ → x₂ ≤ y₂ → 0 < x₁ → 0 < x₂ →
        laurentN p X₁ X₂ x₁ x₂ ≤ laurentN p X₁ X₂ y₁ y₂ := by
      intro X₁ X₂ x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁p hx₂p
      simp only [laurentN]
      gcongr
      simp only [laurentL]
      refine Nat.add_le_add_right (Nat.ceil_mono ?_) 6
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.out.one_lt)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hu1 : (1 : ℝ) ≤ (laurentU p X₂ : ℝ) := by simp [laurentU]
      have hv1 : (1 : ℝ) ≤ (laurentV p X₁ : ℝ) := by simp [laurentV]
      have hx12 : (0 : ℝ) < ((x₁ + x₂ : ℕ) : ℝ) := by exact_mod_cast (show 0 < x₁ + x₂ by omega)
      have hlog_le : Real.log (8 * ((x₁ + x₂ : ℕ) : ℝ) * (laurentU p X₂ : ℝ) ^ 2 * (laurentV p X₁ : ℝ) ^ 2) ≤
          Real.log (8 * ((y₁ + y₂ : ℕ) : ℝ) * (laurentU p X₂ : ℝ) ^ 2 * (laurentV p X₁ : ℝ) ^ 2) := by
        refine Real.log_le_log (by positivity) ?_
        have hxy : ((x₁ + x₂ : ℕ) : ℝ) ≤ ((y₁ + y₂ : ℕ) : ℝ) := by
          exact_mod_cast (show x₁ + x₂ ≤ y₁ + y₂ by omega)
        gcongr
      linarith
    have hΛ'_gt : expRadius p * (p : ℝ) ^ (-(laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) / 2) < ‖Λ'‖ := by
      by_cases hpb₂' : ¬ p ∣ b₂'
      · have hcore := padic_two_log_disc_lower p (pow_pos ha₁ g) (pow_pos hc₁ g)
          (pow_pos ha₂ g) (pow_pos hc₂ g) hb₁'_pos hb₂'_pos hpa₁g hpc₁g hpa₂g hpc₂g
          hcop' hpb₂' hdisc₁ hdisc₂ hind_g
        rw [hmax₁, hmax₂] at hcore
        have hNle : laurentN p (A₁ ^ g) (A₂ ^ g) b₁' b₂' ≤ laurentGeneralN p A₁ A₂ b₁ b₂ :=
          (hN_mono _ _ _ _ _ _ hb₁'_le hb₂'_le hb₁'_pos hb₂'_pos).trans (le_max_left _ _)
        have hle_tmp : expRadius p * (p : ℝ) ^ (-(laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) / 2) ≤
            expRadius p * (p : ℝ) ^ (-(laurentN p (A₁ ^ g) (A₂ ^ g) b₁' b₂' : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (expRadius_pos p).le
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le) ?_
          have : (laurentN p (A₁ ^ g) (A₂ ^ g) b₁' b₂' : ℝ) ≤ (laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) := by
            exact_mod_cast hNle
          linarith
        exact hle_tmp.trans_lt hcore
      · push Not at hpb₂'
        have hpb₁' : ¬ p ∣ b₁' := by
          intro hpb₁'
          have h1 : p ∣ Nat.gcd b₁' b₂' := Nat.dvd_gcd hpb₁' hpb₂'
          rw [hcop'.gcd_eq_one] at h1
          exact hp.out.not_dvd_one h1
        have hind_g_swap : ∀ r s : ℤ, (((a₂ ^ g : ℕ) : ℚ) / (c₂ ^ g : ℕ)) ^ r *
            (((a₁ ^ g : ℕ) : ℚ) / (c₁ ^ g : ℕ)) ^ s = 1 → r = 0 ∧ s = 0 := by
          intro r s h
          rw [mul_comm] at h
          have ⟨h1, h2⟩ := hind_g s r h
          exact ⟨h2, h1⟩
        have hcore := padic_two_log_disc_lower p (pow_pos ha₂ g) (pow_pos hc₂ g)
          (pow_pos ha₁ g) (pow_pos hc₁ g) hb₂'_pos hb₁'_pos hpa₂g hpc₂g hpa₁g hpc₁g
          hcop'.symm hpb₁' hdisc₂ hdisc₁ hind_g_swap
        rw [hmax₁, hmax₂] at hcore
        have hneg : ‖(b₂' : ℚ_[p]) * Padic.log (((a₂ ^ g : ℕ) : ℚ_[p]) / ((c₂ ^ g : ℕ) : ℚ_[p])) -
            (b₁' : ℚ_[p]) * Padic.log (((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p]))‖ = ‖Λ'‖ := by
          rw [← norm_neg]; congr 1; dsimp only [Λ']; ring
        rw [hneg] at hcore
        have hNle : laurentN p (A₂ ^ g) (A₁ ^ g) b₂' b₁' ≤ laurentGeneralN p A₁ A₂ b₁ b₂ :=
          (hN_mono _ _ _ _ _ _ hb₂'_le hb₁'_le hb₂'_pos hb₁'_pos).trans (le_max_right _ _)
        have hle_tmp : expRadius p * (p : ℝ) ^ (-(laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) / 2) ≤
            expRadius p * (p : ℝ) ^ (-(laurentN p (A₂ ^ g) (A₁ ^ g) b₂' b₁' : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (expRadius_pos p).le
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le) ?_
          have : (laurentN p (A₂ ^ g) (A₁ ^ g) b₂' b₁' : ℝ) ≤ (laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) := by
            exact_mod_cast hNle
          linarith
        exact hle_tmp.trans_lt hcore
    -- Combine `‖g‖ * ‖Λ‖ = ‖d‖ * ‖Λ'‖` with `‖g‖ ≤ 1`, `‖d‖ ≥ d⁻¹ ≥ (max b₁ b₂)⁻¹`.
    have hnorm_g_le1 : ‖(g : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] g
    have hnorm_d_ge : ((max b₁ b₂ : ℝ))⁻¹ ≤ ‖(d : ℚ_[p])‖ := by
      have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
      have h1 := padic_liouville_int_lower p hd_ne
      have h2 : |(d : ℝ)| ≤ (max b₁ b₂ : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg d)]; exact_mod_cast hd_le
      exact (inv_anti₀ (by positivity) h2).trans (by simpa using h1)
    have hnorm_eq : ‖(g : ℚ_[p])‖ * ‖Λ‖ = ‖(d : ℚ_[p])‖ * ‖Λ'‖ := by
      have := congrArg norm hΛ_factor
      simpa only [norm_mul] using this
    have hmax_pos : (0 : ℝ) < (max b₁ b₂ : ℝ) := by
      have : 0 < max b₁ b₂ := lt_of_lt_of_le hb₁ (le_max_left b₁ b₂)
      exact_mod_cast this
    have hp1_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
    have hnum_nn : 0 ≤ expRadius p * (p : ℝ) ^ (-(laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) / 2) :=
      mul_nonneg (expRadius_pos p).le (Real.rpow_nonneg hp_pos.le _)
    calc
      expRadius p * (p : ℝ) ^ (-(laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) / 2) /
          ((p : ℝ) * (max b₁ b₂ : ℝ))
        ≤ expRadius p * (p : ℝ) ^ (-(laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) / 2) / (max b₁ b₂ : ℝ) := by
          refine div_le_div_of_nonneg_left hnum_nn hmax_pos ?_
          nlinarith
      _ = ((max b₁ b₂ : ℝ))⁻¹ *
            (expRadius p * (p : ℝ) ^ (-(laurentGeneralN p A₁ A₂ b₁ b₂ : ℝ) / 2)) := by
          rw [div_eq_inv_mul]
      _ ≤ ‖(d : ℚ_[p])‖ * ‖Λ'‖ :=
          mul_le_mul hnorm_d_ge hΛ'_gt.le hnum_nn (norm_nonneg _)
      _ = ‖(g : ℚ_[p])‖ * ‖Λ‖ := hnorm_eq.symm
      _ ≤ 1 * ‖Λ‖ := mul_le_mul_of_nonneg_right hnorm_g_le1 (norm_nonneg _)
      _ = ‖Λ‖ := one_mul _
  · -- Multiplicatively dependent case: explicit prime-valuation relation + `padic_liouville_int_lower`!
    refine le_trans (min_le_right _ _) ?_
    push Not at hind
    obtain ⟨r, s, hrs_eq, hrs_ne⟩ := hind
    -- First handle the trivial subcase `α₁_q = 1` or `α₂_q = 1`.
    have hsingle : ∀ {a c b : ℕ}, 0 < a → 0 < c → 0 < b → ¬ p ∣ a → ¬ p ∣ c →
        (a : ℚ) / c ≠ 1 → max a c ≤ Amax → b ≤ b₁ + b₂ →
        ((p : ℝ) * ((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) ^ (g + 1))⁻¹ ≤
          ‖(b : ℚ_[p]) * Padic.log ((a : ℚ_[p]) / (c : ℚ_[p]))‖ := by
      intro a c b ha hc hb hpa hpc hne1 hAmax hb_le
      have hdisc : ‖((a ^ g : ℕ) : ℚ_[p]) / ((c ^ g : ℕ) : ℚ_[p]) - 1‖ < expRadius p := by
        simpa only [div_pow, Nat.cast_pow] using
          norm_pow_discLiftExp_sub_one_lt_expRadius p ha hc hpa hpc
      have hne_g : ((a ^ g : ℕ) : ℚ) / (c ^ g : ℕ) ≠ (1 : ℚ) := by
        intro h1
        have hpos : (0 : ℚ) < (a : ℚ) / c := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hc)
        have hpow1 : ((a : ℚ) / c) ^ g = 1 := by simpa only [div_pow, Nat.cast_pow] using h1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact ne_of_lt (pow_lt_one₀ hpos.le hlt hg_pos.ne') hpow1
        · exact ne_of_gt (one_lt_pow₀ hgt hg_pos.ne') hpow1
      have hliouv_a : (((max ((a ^ g : ℕ) : ℝ) ((c ^ g : ℕ) : ℝ)) ^ 1 * (max (1 : ℝ) 1) ^ 1)⁻¹) ≤
          ‖((a ^ g : ℕ) : ℚ_[p]) / ((c ^ g : ℕ) : ℚ_[p]) - 1‖ := by
        simpa only [pow_one, Nat.cast_one, div_one] using
          padic_liouville_pow_diff_lower p (pow_pos ha g) (pow_pos hc g) one_pos one_pos
            (fun h ↦ hpc (hp.out.dvd_of_dvd_pow h)) (hp.out.not_dvd_one)
            (b₁ := 1) (b₂ := 1) (by simpa only [pow_one, Nat.cast_one, div_one] using hne_g)
      have hlog_ge : ((Amax : ℝ) ^ g)⁻¹ ≤ ‖Padic.log ((a : ℚ_[p]) / (c : ℚ_[p]))‖ := by
        have hlg : ‖(g : ℚ_[p])‖ * ‖Padic.log ((a : ℚ_[p]) / (c : ℚ_[p]))‖ =
            ‖((a ^ g : ℕ) : ℚ_[p]) / ((c ^ g : ℕ) : ℚ_[p]) - 1‖ := by
          rw [← norm_mul, ← Padic.log_pow, ← Padic.norm_log hdisc]
          congr 2; simp [div_pow]
        have hmax_le : max ((a ^ g : ℕ) : ℝ) ((c ^ g : ℕ) : ℝ) ≤ (Amax : ℝ) ^ g := by
          rw [← Nat.cast_max]
          have h1 : max (a ^ g) (c ^ g) = (max a c) ^ g := by
            rcases le_total a c with h | h
            · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h g)]
            · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h g)]
          rw [h1]
          exact_mod_cast Nat.pow_le_pow_left hAmax g
        have h1 : ((Amax : ℝ) ^ g)⁻¹ ≤ ‖((a ^ g : ℕ) : ℚ_[p]) / ((c ^ g : ℕ) : ℚ_[p]) - 1‖ := by
          refine le_trans ?_ hliouv_a
          simp only [max_self, mul_one, pow_one]
          exact inv_anti₀ (by positivity) hmax_le
        have hgn : ‖(g : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] g
        calc
          ((Amax : ℝ) ^ g)⁻¹ ≤ ‖(g : ℚ_[p])‖ * ‖Padic.log ((a : ℚ_[p]) / (c : ℚ_[p]))‖ := by
            rwa [hlg]
          _ ≤ 1 * ‖Padic.log ((a : ℚ_[p]) / (c : ℚ_[p]))‖ :=
            mul_le_mul_of_nonneg_right hgn (norm_nonneg _)
          _ = ‖Padic.log ((a : ℚ_[p]) / (c : ℚ_[p]))‖ := one_mul _
      have hb_ge : (((b₁ + b₂ : ℕ) : ℝ))⁻¹ ≤ ‖(b : ℚ_[p])‖ := by
        have h1 := padic_liouville_int_lower p (Int.natCast_ne_zero.mpr hb.ne')
        have h2 : |(b : ℝ)| ≤ ((b₁ + b₂ : ℕ) : ℝ) := by
          rw [abs_of_nonneg (Nat.cast_nonneg b)]; exact_mod_cast hb_le
        exact (inv_anti₀ (by positivity) h2).trans (by simpa using h1)
      have hAmax1 : (1 : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast (show 1 ≤ Amax by omega)
      have hp1_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
      rw [norm_mul]
      calc
        ((p : ℝ) * ((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) ^ (g + 1))⁻¹
          ≤ (((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) ^ g)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            rw [pow_succ]
            have : (1 : ℝ) ≤ (p : ℝ) * (Amax : ℝ) := by nlinarith
            have hpos : (0 : ℝ) ≤ ((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) ^ g := by positivity
            calc
              ((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) ^ g
                = 1 * (((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) ^ g) := (one_mul _).symm
              _ ≤ ((p : ℝ) * (Amax : ℝ)) * (((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) ^ g) :=
                  mul_le_mul_of_nonneg_right this hpos
              _ = (p : ℝ) * ((b₁ + b₂ : ℕ) : ℝ) * ((Amax : ℝ) ^ g * (Amax : ℝ)) := by ring
        _ = (((b₁ + b₂ : ℕ) : ℝ))⁻¹ * ((Amax : ℝ) ^ g)⁻¹ := mul_inv _ _
        _ ≤ ‖(b : ℚ_[p])‖ * ‖Padic.log ((a : ℚ_[p]) / (c : ℚ_[p]))‖ :=
            mul_le_mul hb_ge hlog_ge (by positivity) (norm_nonneg _)
    by_cases h1 : α₁_q = 1
    · have h1p : α₁ = 1 := by
        have : (a₁ : ℚ) = (c₁ : ℚ) := (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hc₁.ne')).mp h1
        have hnat : a₁ = c₁ := by exact_mod_cast this
        simp [α₁, hnat, Nat.cast_ne_zero.mpr hc₁.ne']
      have h2ne1 : α₂_q ≠ 1 := by
        intro h2; exact hne (by rw [h1, h2, one_pow, one_pow])
      have hΛeq : ‖Λ‖ = ‖(b₂ : ℚ_[p]) * Padic.log α₂‖ := by
        simp [Λ, h1p, Padic.log_one]
      rw [hΛeq]
      exact hsingle ha₂ hc₂ hb₂ hpa₂ hpc₂ h2ne1
        ((le_max_right A₁ A₂).trans (le_max_left _ 2)) (Nat.le_add_left b₂ b₁)
    by_cases h2 : α₂_q = 1
    · have h2p : α₂ = 1 := by
        have : (a₂ : ℚ) = (c₂ : ℚ) := (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hc₂.ne')).mp h2
        have hnat : a₂ = c₂ := by exact_mod_cast this
        simp [α₂, hnat, Nat.cast_ne_zero.mpr hc₂.ne']
      have hΛeq : ‖Λ‖ = ‖(b₁ : ℚ_[p]) * Padic.log α₁‖ := by
        simp [Λ, h2p, Padic.log_one]
      rw [hΛeq]
      exact hsingle ha₁ hc₁ hb₁ hpa₁ hpc₁ h1
        ((le_max_left A₁ A₂).trans (le_max_left _ 2)) (Nat.le_add_right b₁ b₂)
    -- Both `α₁_q ≠ 1` and `α₂_q ≠ 1`: extract a prime `q` with `e₁ = v_q(α₁_q) ≠ 0`.
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hs_ne : s ≠ 0 := hrs_ne hr0
      rw [hr0, zpow_zero, one_mul] at hrs_eq
      have hα₂_pos : 0 < α₂_q := div_pos (Nat.cast_pos.mpr ha₂) (Nat.cast_pos.mpr hc₂)
      have hpow : α₂_q ^ s.natAbs = 1 := by
        cases s with
        | ofNat m => simpa using hrs_eq
        | negSucc m =>
          rw [zpow_negSucc, inv_eq_one] at hrs_eq
          simpa using hrs_eq
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · exact ne_of_lt (pow_lt_one₀ hα₂_pos.le hlt (Int.natAbs_ne_zero.mpr hs_ne)) hpow
      · exact ne_of_gt (one_lt_pow₀ hgt (Int.natAbs_ne_zero.mpr hs_ne)) hpow
    -- Since `a₁ ≠ c₁`, there exists a prime `q` with `a₁.factorization q ≠ c₁.factorization q`.
    have ha₁_ne_c₁ : a₁ ≠ c₁ := fun heq ↦ h1 (by simp [α₁_q, heq, Nat.cast_ne_zero.mpr hc₁.ne'])
    have hex_q : ∃ q : ℕ, q.Prime ∧ a₁.factorization q ≠ c₁.factorization q := by
      by_contra h
      push Not at h
      apply ha₁_ne_c₁
      exact Nat.eq_of_factorization_eq ha₁.ne' hc₁.ne' fun q ↦ by
        by_cases hq : q.Prime
        · exact h q hq
        · rw [Nat.factorization_eq_zero_of_not_prime a₁ hq,
            Nat.factorization_eq_zero_of_not_prime c₁ hq]
    obtain ⟨q, hq_prime, hq_diff⟩ := hex_q
    set e₁ : ℤ := (a₁.factorization q : ℤ) - (c₁.factorization q : ℤ)
    set e₂ : ℤ := (a₂.factorization q : ℤ) - (c₂.factorization q : ℤ)
    have he₁_ne : e₁ ≠ 0 := by omega
    -- Show `r * e₁ + s * e₂ = 0` from `α₁_q ^ r * α₂_q ^ s = 1`!
    have hre_se : r * e₁ + s * e₂ = 0 := by
      -- Clear negative powers in `α₁_q ^ r * α₂_q ^ s = 1` to get an equality in `ℕ` and compare `factorization q`.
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
          push_cast
          ring
        | negSucc m =>
          refine ⟨c ^ (m + 1), a ^ (m + 1), pow_pos hc _, pow_pos ha _, by
            rw [zpow_negSucc, div_pow, inv_div]; simp, ?_⟩
          simp only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            Int.negSucc_eq]
          push_cast
          ring
      obtain ⟨u₁, v₁, hu₁, hv₁, hq₁, hf₁⟩ := hval_zpow ha₁ hc₁ r
      obtain ⟨u₂, v₂, hu₂, hv₂, hq₂, hf₂⟩ := hval_zpow ha₂ hc₂ s
      rw [hq₁, hq₂, div_mul_div_comm, div_eq_one_iff_eq (by positivity)] at hrs_eq
      have hnat_eq : u₁ * u₂ = v₁ * v₂ := by exact_mod_cast hrs_eq
      have hfac := congrArg (fun n ↦ (n.factorization q : ℤ)) hnat_eq
      rw [Nat.factorization_mul hu₁.ne' hu₂.ne', Nat.factorization_mul hv₁.ne' hv₂.ne'] at hfac
      simp only [FunLike.coe_add, Pi.add_apply, Nat.cast_add] at hfac
      linarith
    -- Deduce `e₁ * Padic.log α₂ = -e₂ * Padic.log α₁` (from `r * log α₁ + s * log α₂ = 0`).
    have hlog_rel : (r : ℚ_[p]) * Padic.log α₁ + (s : ℚ_[p]) * Padic.log α₂ = 0 := by
      have h1 : α₁ ^ r * α₂ ^ s = 1 := by
        have := congrArg (algebraMap ℚ ℚ_[p]) hrs_eq
        simpa only [α₁_q, α₂_q, α₁, α₂, map_mul, map_zpow₀, map_div₀, map_natCast, map_one] using this
      have hα₁_ne : α₁ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr ha₁.ne') (Nat.cast_ne_zero.mpr hc₁.ne')
      have hα₂_ne : α₂ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr ha₂.ne') (Nat.cast_ne_zero.mpr hc₂.ne')
      have h2 := congrArg Padic.log h1
      rwa [Padic.log_mul (zpow_ne_zero r hα₁_ne) (zpow_ne_zero s hα₂_ne),
        Padic.log_zpow, Padic.log_zpow, Padic.log_one] at h2
    have hlog_e : (e₁ : ℚ_[p]) * Padic.log α₂ = (e₂ : ℚ_[p]) * Padic.log α₁ := by
      have hmul : (r : ℚ_[p]) * ((e₁ : ℚ_[p]) * Padic.log α₂ - (e₂ : ℚ_[p]) * Padic.log α₁) = 0 := by
        have hre_p : (r : ℚ_[p]) * (e₁ : ℚ_[p]) = -(s : ℚ_[p]) * (e₂ : ℚ_[p]) := by
          have : ((r * e₁ + s * e₂ : ℤ) : ℚ_[p]) = 0 := by rw [hre_se, Int.cast_zero]
          push_cast at this
          linear_combination this
        calc
          (r : ℚ_[p]) * ((e₁ : ℚ_[p]) * Padic.log α₂ - (e₂ : ℚ_[p]) * Padic.log α₁)
            = ((r : ℚ_[p]) * (e₁ : ℚ_[p])) * Padic.log α₂ -
                (e₂ : ℚ_[p]) * ((r : ℚ_[p]) * Padic.log α₁) := by ring
          _ = (-(s : ℚ_[p]) * (e₂ : ℚ_[p])) * Padic.log α₂ -
                (e₂ : ℚ_[p]) * ((r : ℚ_[p]) * Padic.log α₁) := by rw [hre_p]
          _ = -(e₂ : ℚ_[p]) * ((r : ℚ_[p]) * Padic.log α₁ + (s : ℚ_[p]) * Padic.log α₂) := by ring
          _ = 0 := by rw [hlog_rel, mul_zero]
      have hdiff0 := (mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr hr_ne)
      exact sub_eq_zero.mp hdiff0
    -- Thus `e₁ * Λ = (b₁ * e₁ - b₂ * e₂) * Padic.log α₁`.
    set M : ℤ := (b₁ : ℤ) * e₁ - (b₂ : ℤ) * e₂
    have heΛ : (e₁ : ℚ_[p]) * Λ = (M : ℚ_[p]) * Padic.log α₁ := by
      dsimp only [Λ, M]
      push_cast
      calc
        (e₁ : ℚ_[p]) * ((b₁ : ℚ_[p]) * Padic.log α₁ - (b₂ : ℚ_[p]) * Padic.log α₂)
          = (b₁ : ℚ_[p]) * (e₁ : ℚ_[p]) * Padic.log α₁ -
              (b₂ : ℚ_[p]) * ((e₁ : ℚ_[p]) * Padic.log α₂) := by ring
        _ = (b₁ : ℚ_[p]) * (e₁ : ℚ_[p]) * Padic.log α₁ -
              (b₂ : ℚ_[p]) * ((e₂ : ℚ_[p]) * Padic.log α₁) := by rw [hlog_e]
        _ = ((b₁ : ℚ_[p]) * (e₁ : ℚ_[p]) - (b₂ : ℚ_[p]) * (e₂ : ℚ_[p])) * Padic.log α₁ := by ring
    -- Show `M ≠ 0` (otherwise `Λ = 0`, contradicting `(a₁/c₁)^b₁ ≠ (a₂/c₂)^b₂`).
    have hM_ne : M ≠ 0 := by
      intro hM0
      rw [hM0, Int.cast_zero, zero_mul] at heΛ
      have hΛ0 : Λ = 0 := (mul_eq_zero.mp heΛ).resolve_left (Int.cast_ne_zero.mpr he₁_ne)
      have hα₁_ne : α₁ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr ha₁.ne') (Nat.cast_ne_zero.mpr hc₁.ne')
      have hα₂_ne : α₂ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr ha₂.ne') (Nat.cast_ne_zero.mpr hc₂.ne')
      have hlog_ratio : Padic.log (α₁ ^ b₁ / α₂ ^ b₂) = 0 := by
        rw [div_eq_mul_inv, Padic.log_mul (pow_ne_zero _ hα₁_ne) (inv_ne_zero (pow_ne_zero _ hα₂_ne)),
          Padic.log_inv, Padic.log_pow, Padic.log_pow, ← sub_eq_add_neg]
        exact hΛ0
      obtain ⟨m, hm_pos, z, hmz⟩ :=
        (Padic.log_eq_zero (div_ne_zero (pow_ne_zero _ hα₁_ne) (pow_ne_zero _ hα₂_ne))).mp hlog_ratio
      have hnorm_unit : ‖α₁ ^ b₁ / α₂ ^ b₂‖ = 1 := by
        have ha₁p : ‖(a₁ : ℚ_[p])‖ = 1 :=
          Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpa₁)
        have hc₁p : ‖(c₁ : ℚ_[p])‖ = 1 :=
          Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpc₁)
        have ha₂p : ‖(a₂ : ℚ_[p])‖ = 1 :=
          Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpa₂)
        have hc₂p : ‖(c₂ : ℚ_[p])‖ = 1 :=
          Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpc₂)
        simp [α₁, α₂, ha₁p, hc₁p, ha₂p, hc₂p]
      have hz0 : z = 0 := by
        have hnm := congrArg norm hmz
        rw [norm_pow, hnorm_unit, one_pow, norm_zpow, Padic.norm_p, inv_zpow,
          ← zpow_neg] at hnm
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
        have hneg0 : -z = 0 := by
          by_contra hnz
          rcases lt_or_gt_of_ne hnz with hlt | hgt
          · have : (p : ℝ) ^ (-z) < (p : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ hp1 hlt
            rw [zpow_zero] at this; linarith
          · have : (p : ℝ) ^ (0 : ℤ) < (p : ℝ) ^ (-z) := zpow_lt_zpow_right₀ hp1 hgt
            rw [zpow_zero] at this; linarith
        omega
      rw [hz0, zpow_zero] at hmz
      have hq_pow : (α₁_q ^ b₁ / α₂_q ^ b₂) ^ m = 1 := by
        have hinj : Function.Injective (algebraMap ℚ ℚ_[p]) := RingHom.injective _
        apply hinj
        simpa only [α₁_q, α₂_q, α₁, α₂, map_pow, map_div₀, map_natCast, map_one] using hmz
      have hratio_pos : 0 < α₁_q ^ b₁ / α₂_q ^ b₂ := by
        have h1pos : 0 < α₁_q := div_pos (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr hc₁)
        have h2pos : 0 < α₂_q := div_pos (Nat.cast_pos.mpr ha₂) (Nat.cast_pos.mpr hc₂)
        positivity
      have hratio_eq1 : α₁_q ^ b₁ / α₂_q ^ b₂ = 1 := by
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact ne_of_lt (pow_lt_one₀ hratio_pos.le hlt hm_pos.ne') hq_pow
        · exact ne_of_gt (one_lt_pow₀ hgt hm_pos.ne') hq_pow
      exact hne ((div_eq_one_iff_eq (pow_ne_zero _
        (div_ne_zero (Nat.cast_ne_zero.mpr ha₂.ne') (Nat.cast_ne_zero.mpr hc₂.ne')))).mp hratio_eq1)
    -- Bound `|e₁| ≤ Amax`, `|e₂| ≤ Amax`, hence `|M| ≤ (b₁ + b₂) * Amax`.
    have hfac_le_self : ∀ n : ℕ, 0 < n → n.factorization q ≤ n := by
      intro n hn
      have hdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
      have hle1 : q ^ n.factorization q ≤ n := Nat.le_of_dvd hn hdvd
      have h2le : n.factorization q ≤ 2 ^ n.factorization q :=
        (Nat.lt_two_pow_self).le
      have hpow_le : 2 ^ n.factorization q ≤ q ^ n.factorization q :=
        Nat.pow_le_pow_left hq_prime.two_le _
      omega
    have he₁_abs : |(e₁ : ℝ)| ≤ (Amax : ℝ) := by
      have h1 : a₁.factorization q ≤ Amax :=
        (hfac_le_self a₁ ha₁).trans ((le_max_left a₁ c₁).trans ((le_max_left A₁ A₂).trans (le_max_left _ 2)))
      have h2 : c₁.factorization q ≤ Amax :=
        (hfac_le_self c₁ hc₁).trans ((le_max_right a₁ c₁).trans ((le_max_left A₁ A₂).trans (le_max_left _ 2)))
      have h1r : (a₁.factorization q : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast h1
      have h2r : (c₁.factorization q : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast h2
      have h0a : (0 : ℝ) ≤ (a₁.factorization q : ℝ) := Nat.cast_nonneg _
      have h0c : (0 : ℝ) ≤ (c₁.factorization q : ℝ) := Nat.cast_nonneg _
      have heq : (e₁ : ℝ) = (a₁.factorization q : ℝ) - (c₁.factorization q : ℝ) := by simp [e₁]
      rw [heq, abs_le]; constructor <;> linarith
    have he₂_abs : |(e₂ : ℝ)| ≤ (Amax : ℝ) := by
      have h1 : a₂.factorization q ≤ Amax :=
        (hfac_le_self a₂ ha₂).trans ((le_max_left a₂ c₂).trans ((le_max_right A₁ A₂).trans (le_max_left _ 2)))
      have h2 : c₂.factorization q ≤ Amax :=
        (hfac_le_self c₂ hc₂).trans ((le_max_right a₂ c₂).trans ((le_max_right A₁ A₂).trans (le_max_left _ 2)))
      have h1r : (a₂.factorization q : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast h1
      have h2r : (c₂.factorization q : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast h2
      have h0a : (0 : ℝ) ≤ (a₂.factorization q : ℝ) := Nat.cast_nonneg _
      have h0c : (0 : ℝ) ≤ (c₂.factorization q : ℝ) := Nat.cast_nonneg _
      have heq : (e₂ : ℝ) = (a₂.factorization q : ℝ) - (c₂.factorization q : ℝ) := by simp [e₂]
      rw [heq, abs_le]; constructor <;> linarith
    have hM_abs : |(M : ℝ)| ≤ ((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) := by
      have hMeq : (M : ℝ) = (b₁ : ℝ) * (e₁ : ℝ) - (b₂ : ℝ) * (e₂ : ℝ) := by simp [M]
      rw [hMeq]
      calc
        |(b₁ : ℝ) * (e₁ : ℝ) - (b₂ : ℝ) * (e₂ : ℝ)|
          ≤ |(b₁ : ℝ) * (e₁ : ℝ)| + |(b₂ : ℝ) * (e₂ : ℝ)| := abs_sub _ _
        _ = (b₁ : ℝ) * |(e₁ : ℝ)| + (b₂ : ℝ) * |(e₂ : ℝ)| := by
            simp only [abs_mul, Nat.abs_cast]
        _ ≤ (b₁ : ℝ) * (Amax : ℝ) + (b₂ : ℝ) * (Amax : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left he₁_abs (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left he₂_abs (Nat.cast_nonneg _))
        _ = ((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) := by push_cast; ring
    have hM_norm : (((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ))⁻¹ ≤ ‖(M : ℚ_[p])‖ :=
      (inv_anti₀ (abs_pos.mpr (Int.cast_ne_zero.mpr hM_ne)) hM_abs).trans
        (padic_liouville_int_lower p hM_ne)
    -- Also `‖Padic.log α₁‖ ≥ ((Amax : ℝ) ^ g)⁻¹` (same argument as `hsingle` with `b = 1`).
    have hlog1_ge : ((Amax : ℝ) ^ g)⁻¹ ≤ ‖Padic.log α₁‖ := by
      have hne_g : ((a₁ ^ g : ℕ) : ℚ) / (c₁ ^ g : ℕ) ≠ (1 : ℚ) := by
        intro h1'
        have hpos : (0 : ℚ) < α₁_q := div_pos (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr hc₁)
        have hpow1 : α₁_q ^ g = 1 := by simpa only [α₁_q, div_pow, Nat.cast_pow] using h1'
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact ne_of_lt (pow_lt_one₀ hpos.le hlt hg_pos.ne') hpow1
        · exact ne_of_gt (one_lt_pow₀ hgt hg_pos.ne') hpow1
      have hliouv_a : (((max ((a₁ ^ g : ℕ) : ℝ) ((c₁ ^ g : ℕ) : ℝ)) ^ 1 * (max (1 : ℝ) 1) ^ 1)⁻¹) ≤
          ‖((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p]) - 1‖ := by
        simpa only [pow_one, Nat.cast_one, div_one] using
          padic_liouville_pow_diff_lower p (pow_pos ha₁ g) (pow_pos hc₁ g) one_pos one_pos
            (fun h ↦ hpc₁ (hp.out.dvd_of_dvd_pow h)) (hp.out.not_dvd_one)
            (b₁ := 1) (b₂ := 1) (by simpa only [pow_one, Nat.cast_one, div_one] using hne_g)
      have hlg : ‖(g : ℚ_[p])‖ * ‖Padic.log α₁‖ =
          ‖((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p]) - 1‖ := by
        rw [← norm_mul, ← Padic.log_pow, ← Padic.norm_log hdisc₁]
        congr 2; simp [α₁, div_pow]
      have hmax_le : max ((a₁ ^ g : ℕ) : ℝ) ((c₁ ^ g : ℕ) : ℝ) ≤ (Amax : ℝ) ^ g := by
        rw [← Nat.cast_max]
        have h1' : max (a₁ ^ g) (c₁ ^ g) = A₁ ^ g := by
          dsimp only [A₁]
          rcases le_total a₁ c₁ with h | h
          · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h g)]
          · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h g)]
        rw [h1']
        exact_mod_cast Nat.pow_le_pow_left ((le_max_left A₁ A₂).trans (le_max_left _ 2)) g
      have h1' : ((Amax : ℝ) ^ g)⁻¹ ≤ ‖((a₁ ^ g : ℕ) : ℚ_[p]) / ((c₁ ^ g : ℕ) : ℚ_[p]) - 1‖ := by
        refine le_trans ?_ hliouv_a
        simp only [max_self, mul_one, pow_one]
        exact inv_anti₀ (by positivity) hmax_le
      have hgn : ‖(g : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] g
      calc
        ((Amax : ℝ) ^ g)⁻¹ ≤ ‖(g : ℚ_[p])‖ * ‖Padic.log α₁‖ := by rwa [hlg]
        _ ≤ 1 * ‖Padic.log α₁‖ := mul_le_mul_of_nonneg_right hgn (norm_nonneg _)
        _ = ‖Padic.log α₁‖ := one_mul _
    have he₁_norm : ‖(e₁ : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one e₁
    have hnorm_eq : ‖(e₁ : ℚ_[p])‖ * ‖Λ‖ = ‖(M : ℚ_[p])‖ * ‖Padic.log α₁‖ := by
      have := congrArg norm heΛ
      simpa only [norm_mul] using this
    have hp1_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
    calc
      ((p : ℝ) * ((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) ^ (g + 1))⁻¹
        ≤ (((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) * (Amax : ℝ) ^ g)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          have hpow_eq : (Amax : ℝ) ^ (g + 1) = (Amax : ℝ) * (Amax : ℝ) ^ g := by
            rw [pow_succ, mul_comm]
          rw [hpow_eq]
          have hpos : (0 : ℝ) ≤ ((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) * (Amax : ℝ) ^ g := by positivity
          calc
            ((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) * (Amax : ℝ) ^ g
              = 1 * (((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) * (Amax : ℝ) ^ g) := (one_mul _).symm
            _ ≤ (p : ℝ) * (((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ) * (Amax : ℝ) ^ g) :=
                mul_le_mul_of_nonneg_right hp1_r hpos
            _ = (p : ℝ) * ((b₁ + b₂ : ℕ) : ℝ) * ((Amax : ℝ) * (Amax : ℝ) ^ g) := by ring
      _ = (((b₁ + b₂ : ℕ) : ℝ) * (Amax : ℝ))⁻¹ * ((Amax : ℝ) ^ g)⁻¹ := mul_inv _ _
      _ ≤ ‖(M : ℚ_[p])‖ * ‖Padic.log α₁‖ :=
          mul_le_mul hM_norm hlog1_ge (by positivity) (norm_nonneg _)
      _ = ‖(e₁ : ℚ_[p])‖ * ‖Λ‖ := hnorm_eq.symm
      _ ≤ 1 * ‖Λ‖ := mul_le_mul_of_nonneg_right he₁_norm (norm_nonneg _)
      _ = ‖Λ‖ := one_mul _

/-- **Direct Integer Power-Difference Lower Bound**:
for EVERY prime `p` and positive `a₁, c₁, a₂, c₂, b₁, b₂` with `p ∤ a₁ c₁ a₂ c₂` and
`(a₁ / c₁) ^ b₁ ≠ (a₂ / c₂) ^ b₂`:
`laurentLowerBound p (max a₁ c₁) (max a₂ c₂) b₁ b₂ ≤ ‖(a₁ ^ b₁ * c₂ ^ b₂ - a₂ ^ b₂ * c₁ ^ b₁ : ℤ)‖_p`. -/
theorem padic_pow_diff_norm_lower (p : ℕ) [hp : Fact p.Prime]
    {a₁ c₁ a₂ c₂ b₁ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hpa₁ : ¬ p ∣ a₁) (hpc₁ : ¬ p ∣ c₁) (hpa₂ : ¬ p ∣ a₂) (hpc₂ : ¬ p ∣ c₂)
    (hne : ((a₁ : ℚ) / c₁) ^ b₁ ≠ ((a₂ : ℚ) / c₂) ^ b₂) :
    laurentLowerBound p (max a₁ c₁) (max a₂ c₂) b₁ b₂ ≤
      ‖(((a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁ : ℤ) : ℚ_[p])‖ := by
  set α₁ : ℚ_[p] := (a₁ : ℚ_[p]) / (c₁ : ℚ_[p])
  set α₂ : ℚ_[p] := (a₂ : ℚ_[p]) / (c₂ : ℚ_[p])
  have hc₁_ne : (c₁ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hc₁.ne'
  have hc₂_ne : (c₂ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hc₂.ne'
  have ha₁_ne : (a₁ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr ha₁.ne'
  have ha₂_ne : (a₂ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr ha₂.ne'
  have ha₁p : ‖(a₁ : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpa₁)
  have hc₁p : ‖(c₁ : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpc₁)
  have ha₂p : ‖(a₂ : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpa₂)
  have hc₂p : ‖(c₂ : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpc₂)
  have hnorm_D :
      ‖(((a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁ : ℤ) : ℚ_[p])‖ =
        ‖α₁ ^ b₁ / α₂ ^ b₂ - 1‖ := by
    have hα₂_ne : α₂ ≠ 0 := div_ne_zero ha₂_ne hc₂_ne
    have hnorm_α₂ : ‖α₂‖ = 1 := by simp [α₂, ha₂p, hc₂p]
    have h1 : α₁ ^ b₁ / α₂ ^ b₂ - 1 = (α₁ ^ b₁ - α₂ ^ b₂) / α₂ ^ b₂ :=
      div_sub_one (pow_ne_zero _ hα₂_ne)
    rw [h1, norm_div, norm_pow, hnorm_α₂, one_pow, div_one]
    have h2 : α₁ ^ b₁ - α₂ ^ b₂ =
        (((a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁ : ℤ) : ℚ_[p]) /
          ((c₁ : ℚ_[p]) ^ b₁ * (c₂ : ℚ_[p]) ^ b₂) := by
      simp only [α₁, α₂, div_pow, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [div_sub_div _ _ (pow_ne_zero _ hc₁_ne) (pow_ne_zero _ hc₂_ne)]
      ring
    rw [h2, norm_div, norm_mul, norm_pow, norm_pow, hc₁p, hc₂p, one_pow, one_pow, mul_one, div_one]
  rw [hnorm_D]
  by_cases hlt : ‖α₁ ^ b₁ / α₂ ^ b₂ - 1‖ < expRadius p
  · rw [← Padic.norm_log hlt, div_eq_mul_inv,
      Padic.log_mul (pow_ne_zero _ (div_ne_zero ha₁_ne hc₁_ne))
        (inv_ne_zero (pow_ne_zero _ (div_ne_zero ha₂_ne hc₂_ne))),
      Padic.log_inv, Padic.log_pow, Padic.log_pow, ← sub_eq_add_neg]
    exact padic_two_log_lower_explicit p ha₁ hc₁ ha₂ hc₂ hb₁ hb₂ hpa₁ hpc₁ hpa₂ hpc₂ hne
  · push Not at hlt
    refine (min_le_left _ _).trans ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
    have hmax1 : (1 : ℝ) ≤ (max b₁ b₂ : ℝ) := by
      exact_mod_cast (show 1 ≤ max b₁ b₂ by omega)
    have hpN : (p : ℝ) ^ (-(laurentGeneralN p (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1 (by
        have : (0 : ℝ) ≤ (laurentGeneralN p (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ) := Nat.cast_nonneg _
        linarith)
    have hden1 : (1 : ℝ) ≤ (p : ℝ) * (max b₁ b₂ : ℝ) := by nlinarith
    calc
      expRadius p * (p : ℝ) ^ (-(laurentGeneralN p (max a₁ c₁) (max a₂ c₂) b₁ b₂ : ℝ) / 2) /
          ((p : ℝ) * (max b₁ b₂ : ℝ))
        ≤ expRadius p * 1 / 1 :=
          div_le_div₀ (by linarith [expRadius_pos p])
            (mul_le_mul_of_nonneg_left hpN (expRadius_pos p).le) zero_lt_one hden1
      _ = expRadius p := by ring
      _ ≤ ‖α₁ ^ b₁ / α₂ ^ b₂ - 1‖ := hlt

/-- **Explicit `p`-adic Valuation Upper Bound on `a₁^b₁ * c₂^b₂ - a₂^b₂ * c₁^b₁`**:
unconditional `O_p((log(b₁+b₂) + log log A₁ + log log A₂)² * log A₁ * log A₂)` upper bound on
`v_p(a₁^b₁ * c₂^b₂ - a₂^b₂ * c₁^b₁)`. -/
theorem padic_pow_diff_valuation_upper (p : ℕ) [hp : Fact p.Prime]
    {a₁ c₁ a₂ c₂ b₁ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hpa₁ : ¬ p ∣ a₁) (hpc₁ : ¬ p ∣ c₁) (hpa₂ : ¬ p ∣ a₂) (hpc₂ : ¬ p ∣ c₂)
    (hne : ((a₁ : ℚ) / c₁) ^ b₁ ≠ ((a₂ : ℚ) / c₂) ^ b₂) :
    (multiplicity p (((a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁).natAbs) : ℝ) ≤
      -Real.log (laurentLowerBound p (max a₁ c₁) (max a₂ c₂) b₁ b₂) / Real.log (p : ℝ) := by
  set D : ℤ := (a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁
  have hDne : D ≠ 0 := by
    intro h0
    apply hne
    have hq : (a₁ : ℚ) ^ b₁ * (c₂ : ℚ) ^ b₂ = (a₂ : ℚ) ^ b₂ * (c₁ : ℚ) ^ b₁ := by
      have : (D : ℚ) = 0 := by exact_mod_cast h0
      simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at this
      linarith
    rw [div_pow, div_pow,
      div_eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₁.ne'))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₂.ne'))]
    exact hq
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlb_pos : 0 < laurentLowerBound p (max a₁ c₁) (max a₂ c₂) b₁ b₂ := by
    unfold laurentLowerBound
    refine lt_min ?_ ?_
    · have hmax_pos : (0 : ℝ) < (max b₁ b₂ : ℝ) := by
        exact_mod_cast (show 0 < max b₁ b₂ by omega)
      exact div_pos (mul_pos (expRadius_pos p) (Real.rpow_pos_of_pos hp_pos _)) (mul_pos hp_pos hmax_pos)
    · have h1 : (0 : ℝ) < ((b₁ + b₂ : ℕ) : ℝ) := by exact_mod_cast (show 0 < b₁ + b₂ by omega)
      have h2 : (0 : ℝ) < ((max (max (max a₁ c₁) (max a₂ c₂)) 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < max (max (max a₁ c₁) (max a₂ c₂)) 2 by omega)
      positivity
  have hnorm_ge := padic_pow_diff_norm_lower p ha₁ hc₁ ha₂ hc₂ hb₁ hb₂ hpa₁ hpc₁ hpa₂ hpc₂ hne
  have hnorm_eq : ‖(D : ℚ_[p])‖ = ((p : ℝ) ^ multiplicity p D.natAbs)⁻¹ := by
    rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hDne),
      Padic.valuation_intCast, padicValInt, zpow_neg, zpow_natCast]
  rw [hnorm_eq] at hnorm_ge
  have hlog := Real.log_le_log hlb_pos hnorm_ge
  rw [Real.log_inv, Real.log_pow] at hlog
  rw [le_div_iff₀ hlp]
  linarith

end Strategy.Proofs.LinearForms2Log

