module

public import Assumptions.Helpers
public import Assumptions.Proofs.Euler
public import Assumptions.Proofs.Sylvester
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.Phi3LinkingMap
import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ochem–Zelinsky `q₀ = 3` Theorem for 1-Restrained Odd Perfect Numbers & `k ≤ 13` Extension

Self-contained elementary formalization of:
1. The log-Euler inequality `log ((q² + q + 1) / q²) ≤ M⁻¹/² + (29/25) · M⁻¹` (`M = q² + q + 1`,
   `q ≥ 5`) and finite non-square `Q`-smooth Euler-product upper bounds (zero heavy analysis).
2. `one_restrained_three_dvd`: every 1-restrained odd perfect number is divisible by `3`.
3. `k_restrained_mod2_three_dvd`: every `k`-restrained odd perfect number (`k ≤ 13`) whose
   exceptional non-Euler primes all satisfy `q ≡ 2 (mod 3)` is divisible by `3`.
4. `one_restrained_q0_eq_three`: Ochem–Zelinsky (July 2026) `q₀ = 3` theorem — every
   1-restrained odd perfect number satisfies `3 ^ 4 ∣ n`, closing all 9 exhaustive leaves via
   elementary abundancy bounds, a mod-4 parity filter, and verified zero-primality arithmetic
   checkers (`IMP-14` compliant).
5. `one_restrained_three_adic_conservation`: exact 3-adic conservation law for 1-restrained
   odd perfect numbers proved purely from elementary 3-adic LTE in Mathlib, together with
   anti-spoof verification on Descartes' spoof `198585576189` (`2 ≠ 3 ⇒ ¬ Nat.Perfect`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Section 1 — Elementary Analytic Log-Euler & Non-Square Smooth Euler-Product Bounds -/

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow, one_div]

private lemma rpow_neg_one_eq_inv (x : ℝ) :
    x ^ (-1 : ℝ) = x⁻¹ := by
  rw [Real.rpow_neg_one]

/-- Elementary log-Euler bound: for all `q ≥ 5`, writing `M = q² + q + 1`,
`log (M / q²) ≤ M ^ (-1/2) + (29 / 25) * M ^ (-1)`.
Proved purely algebraically via `1 + y + y² / 2 ≤ exp y` (zero calculus). -/
theorem log_phi3_div_sq_le (q : ℕ) (hq : 5 ≤ q) :
    Real.log (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      ((q : ℝ) ^ 2 + (q : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        (29 / 25 : ℝ) * ((q : ℝ) ^ 2 + (q : ℝ) + 1) ^ (-1 : ℝ) := by
  set x : ℝ := (q : ℝ)
  set M : ℝ := x ^ 2 + x + 1
  have hx5 : (5 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hq
  have hx_pos : 0 < x := by linarith
  have hM_pos : 0 < M := by positivity
  rw [rpow_neg_half_eq_inv_sqrt hM_pos.le, rpow_neg_one_eq_inv]
  set s : ℝ := Real.sqrt M
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hM_pos
  have hs_sq : s ^ 2 = M := Real.sq_sqrt hM_pos.le
  set y : ℝ := s⁻¹ + (29 / 25 : ℝ) * M⁻¹
  have hy_nonneg : 0 ≤ y := by positivity
  have hexp : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy_nonneg 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hsum
    linarith
  have hM_le_exp : M / x ^ 2 ≤ Real.exp y := by
    refine le_trans ?_ hexp
    have hq_split : q = 5 ∨ 6 ≤ q := by omega
    rcases hq_split with rfl | hq6
    · have hM31 : M = 31 := by norm_num [M, x]
      have hs_ub : s ≤ 5568 / 1000 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by rw [hM31]; norm_num⟩
      have hs_inv_lb : (1000 / 5568 : ℝ) ≤ s⁻¹ := by
        have := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 5568 / 1000) hs_pos).mpr hs_ub
        linarith [show ((5568 / 1000 : ℝ))⁻¹ = 1000 / 5568 by norm_num]
      have hy_lb : (1000 / 5568 : ℝ) + (29 / 25 : ℝ) * (31 : ℝ)⁻¹ ≤ y := by
        dsimp only [y]
        rw [hM31]
        linarith
      have hsq_lb : ((1000 / 5568 : ℝ) + (29 / 25 : ℝ) * (31 : ℝ)⁻¹) ^ 2 ≤ y ^ 2 := by
        nlinarith
      have htarget : M / x ^ 2 = 31 / 25 := by norm_num [M, x]
      rw [htarget]
      nlinarith
    · have hx6 : (6 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hq6
      set u : ℝ := x + 1 / 2 + 3 / (8 * x)
      have hu_pos : 0 < u := by positivity
      have hs_le_u : s ≤ u := by
        rw [Real.sqrt_le_iff]
        refine ⟨hu_pos.le, ?_⟩
        dsimp only [M, u]
        have hdiff : (x + 1 / 2 + 3 / (8 * x)) ^ 2 - (x ^ 2 + x + 1) =
            3 / (8 * x) + 9 / (64 * x ^ 2) := by
          field_simp
          ring
        have hpos : 0 ≤ 3 / (8 * x) + 9 / (64 * x ^ 2) := by positivity
        linarith
      have hsinv : u⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos hs_le_u
      have hy_expand : y + y ^ 2 / 2 ≥
          u⁻¹ + (83 / 50 : ℝ) * M⁻¹ + (29 / 25 : ℝ) * (u⁻¹ * M⁻¹) := by
        have hsq_eq : y ^ 2 / 2 = (1 / 2 : ℝ) * M⁻¹ + (29 / 25 : ℝ) * (s⁻¹ * M⁻¹) +
            ((29 / 25 : ℝ) * M⁻¹) ^ 2 / 2 := by
          dsimp only [y]
          have hs2 : s⁻¹ ^ 2 = M⁻¹ := by
            rw [inv_pow, hs_sq]
          nlinarith [hs2]
        have hterm3 : 0 ≤ ((29 / 25 : ℝ) * M⁻¹) ^ 2 / 2 := by positivity
        have hmul_le : u⁻¹ * M⁻¹ ≤ s⁻¹ * M⁻¹ :=
          mul_le_mul_of_nonneg_right hsinv (inv_nonneg.mpr hM_pos.le)
        dsimp only [y] at hsq_eq ⊢
        linarith
      suffices hrat : (x + 1) / x ^ 2 ≤
          u⁻¹ + (83 / 50 : ℝ) * M⁻¹ + (29 / 25 : ℝ) * (u⁻¹ * M⁻¹) by
        have hM_split : M / x ^ 2 = 1 + (x + 1) / x ^ 2 := by
          dsimp only [M]
          field_simp
          ring
        linarith
      have hu_eq : u = (8 * x ^ 2 + 4 * x + 3) / (8 * x) := by
        dsimp only [u]; field_simp; ring
      have hD_pos : 0 < 8 * x ^ 2 + 4 * x + 3 := by positivity
      rw [← sub_nonneg]
      have hcomb :
          u⁻¹ + (83 / 50 : ℝ) * M⁻¹ + (29 / 25 : ℝ) * (u⁻¹ * M⁻¹) - (x + 1) / x ^ 2 =
          (64 * x ^ 4 - 154 * x ^ 3 - 851 * x ^ 2 - 500 * x - 150) /
            (50 * x ^ 2 * M * (8 * x ^ 2 + 4 * x + 3)) := by
        rw [hu_eq]
        dsimp only [M]
        field_simp
        ring
      rw [hcomb]
      refine div_nonneg ?_ (by positivity)
      have hpoly : 64 * x ^ 4 - 154 * x ^ 3 - 851 * x ^ 2 - 500 * x - 150 =
          (((64 * x - 154) * x - 851) * x - 500) * x - 150 := by ring
      have h1 : (230 : ℝ) ≤ 64 * x - 154 := by linarith
      have h2 : (529 : ℝ) ≤ (64 * x - 154) * x - 851 := by nlinarith
      have h3 : (2674 : ℝ) ≤ ((64 * x - 154) * x - 851) * x - 500 := by nlinarith
      nlinarith
  have hdiv_pos : 0 < M / x ^ 2 := div_pos hM_pos (pow_pos hx_pos 2)
  rw [← Real.exp_le_exp, Real.exp_log hdiv_pos]
  exact hM_le_exp

/-- Elementary `Real.exp` upper bound: for `k ≥ 1` and `x < k`, `exp x ≤ (1 - x / k)⁻¹ ^ k`. -/
private lemma exp_le_inv_pow {x : ℝ} {k : ℕ} (hk : 0 < k) (hx : x < (k : ℝ)) :
    Real.exp x ≤ (1 - x / (k : ℝ))⁻¹ ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hu_pos : 0 < 1 - x / (k : ℝ) := by
    have : x / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr hx
    linarith
  have h1 : 1 - x / (k : ℝ) ≤ Real.exp (-(x / (k : ℝ))) := by
    linarith [Real.add_one_le_exp (-(x / (k : ℝ)))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (x / (k : ℝ)) ≤ (1 - x / (k : ℝ))⁻¹ := by
    have hinv := inv_anti₀ hu_pos h1
    rwa [inv_inv] at hinv
  have hpow : (Real.exp (x / (k : ℝ))) ^ k ≤ (1 - x / (k : ℝ))⁻¹ ^ k :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 k
  have heq : (Real.exp (x / (k : ℝ))) ^ k = Real.exp x := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  rwa [heq] at hpow

/-- Convenience `k = 1` version: for `x < 1`, `exp x ≤ (1 - x)⁻¹`. -/
private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  simpa using exp_le_inv_pow (k := 1) (by decide) (by simpa using hx)

/-- **Finite Non-Square `Q`-Smooth Euler-Product Upper Bound**:
For any finite set `Q` of primes, any completely multiplicative function `α : ℕ → ℝ` with
`0 < α r < 1` on `Q`, and any disjoint finite sets `F, E` of positive non-square `Q`-smooth
integers,
`∑ M ∈ F, α M ≤ (∏ r ∈ Q, (1 - α r)⁻¹) - (∏ r ∈ Q, (1 - (α r)²)⁻¹) - ∑ M ∈ E, α M`.
Zero infinite series, zero topology: proved directly via the exact factorized finite geometric
identity `∏ (1 - α(r)^{2N}) · (∏ (1 - α(r))⁻¹ - ∏ (1 - α(r)²)⁻¹)`. -/
theorem nonSquare_smooth_sum_le
    (Q : Finset ℕ) (_hQ : ∀ r ∈ Q, r.Prime)
    (α : ℕ → ℝ) (hα1 : α 1 = 1) (hα_mul : ∀ a b, α (a * b) = α a * α b)
    (hα_pos : ∀ r ∈ Q, 0 < α r) (hα_lt1 : ∀ r ∈ Q, α r < 1)
    (F E : Finset ℕ) (hdisj : Disjoint F E)
    (hF_pos : ∀ M ∈ F, 0 < M) (hF_sm : ∀ M ∈ F, M.primeFactors ⊆ Q)
    (hF_nsq : ∀ M ∈ F, ¬ IsSquare M)
    (hE_pos : ∀ M ∈ E, 0 < M) (hE_sm : ∀ M ∈ E, M.primeFactors ⊆ Q)
    (hE_nsq : ∀ M ∈ E, ¬ IsSquare M) :
    ∑ M ∈ F, α M ≤
      (∏ r ∈ Q, (1 - α r)⁻¹) - (∏ r ∈ Q, (1 - (α r) ^ 2)⁻¹) - ∑ M ∈ E, α M := by
  classical
  have hα_pow : ∀ (a k : ℕ), α (a ^ k) = (α a) ^ k := by
    intro a k
    induction k with
    | zero => simp [hα1]
    | succ k ih => rw [pow_succ, hα_mul, ih, pow_succ]
  set U : Finset ℕ := F ∪ E
  have hU_pos : ∀ M ∈ U, 0 < M := fun M hM ↦ by
    rcases mem_union.mp hM with h | h
    · exact hF_pos M h
    · exact hE_pos M h
  have hU_sm : ∀ M ∈ U, M.primeFactors ⊆ Q := fun M hM ↦ by
    rcases mem_union.mp hM with h | h
    · exact hF_sm M h
    · exact hE_sm M h
  have hU_nsq : ∀ M ∈ U, ¬ IsSquare M := fun M hM ↦ by
    rcases mem_union.mp hM with h | h
    · exact hF_nsq M h
    · exact hE_nsq M h
  set maxExp : ℕ := U.sup (fun M ↦ Q.sup (fun r ↦ M.factorization r))
  set N : ℕ := maxExp + 1
  -- All functions `e : Q → ℕ` with `e r < 2 * N`
  let AllE : Finset ({r // r ∈ Q} → ℕ) := Fintype.piFinset (fun _ ↦ range (2 * N))
  let EvenE : Finset ({r // r ∈ Q} → ℕ) := Fintype.piFinset (fun _ ↦ (range N).image (2 * ·))
  have hEven_sub : EvenE ⊆ AllE := by
    intro e he
    rw [Fintype.mem_piFinset] at he ⊢
    intro r
    obtain ⟨j, hj, hje⟩ := mem_image.mp (he r)
    rw [← hje, mem_range]
    rw [mem_range] at hj
    omega
  -- Map `e ↦ ∏ r : {r // r ∈ Q}, (r : ℕ) ^ e r`
  let valOf (e : {r // r ∈ Q} → ℕ) : ℕ := ∏ r : {r // r ∈ Q}, (r : ℕ) ^ e r
  -- Every `M ∈ U` equals `valOf (fun r ↦ M.factorization r.1)` and lies in `AllE \ EvenE`
  let expOf (M : ℕ) : {r // r ∈ Q} → ℕ := fun r ↦ M.factorization r.1
  have hexp_val : ∀ M ∈ U, valOf (expOf M) = M := by
    intro M hM
    have hM0 : M ≠ 0 := (hU_pos M hM).ne'
    dsimp only [valOf, expOf]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hM0]
    rw [Finsupp.prod, Nat.support_factorization, Finset.prod_coe_sort Q (fun r ↦ r ^ M.factorization r)]
    refine (Finset.prod_subset (hU_sm M hM) ?_).symm
    intro r _ hr_not
    have h0 : M.factorization r = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [h0, pow_zero]
  have hexp_mem : ∀ M ∈ U, expOf M ∈ AllE \ EvenE := by
    intro M hM
    rw [mem_sdiff]
    refine ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro r
      rw [mem_range]
      have hle1 : M.factorization r.1 ≤ Q.sup (fun r ↦ M.factorization r) :=
        Finset.le_sup (f := fun r ↦ M.factorization r) r.2
      have hle2 : Q.sup (fun r ↦ M.factorization r) ≤ maxExp :=
        Finset.le_sup (f := fun M ↦ Q.sup (fun r ↦ M.factorization r)) hM
      dsimp only [expOf]
      omega
    · intro hev
      rw [Fintype.mem_piFinset] at hev
      apply hU_nsq M hM
      refine ⟨∏ r : {r // r ∈ Q}, (r : ℕ) ^ (M.factorization r.1 / 2), ?_⟩
      calc
        M = valOf (expOf M) := (hexp_val M hM).symm
        _ = ∏ r : {r // r ∈ Q}, (r : ℕ) ^ (M.factorization r.1 / 2) *
              (r : ℕ) ^ (M.factorization r.1 / 2) := by
            dsimp only [valOf, expOf]
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            obtain ⟨j, _, hj⟩ := mem_image.mp (hev r)
            dsimp only [expOf] at hj
            rw [← pow_add]
            congr 1
            omega
        _ = (∏ r : {r // r ∈ Q}, (r : ℕ) ^ (M.factorization r.1 / 2)) *
              (∏ r : {r // r ∈ Q}, (r : ℕ) ^ (M.factorization r.1 / 2)) :=
            Finset.prod_mul_distrib
  have hexp_inj : Set.InjOn expOf (U : Set ℕ) := by
    intro M₁ hM₁ M₂ hM₂ heq
    rw [← hexp_val M₁ hM₁, ← hexp_val M₂ hM₂, heq]
  have hα_val : ∀ e : {r // r ∈ Q} → ℕ, α (valOf e) = ∏ r : {r // r ∈ Q}, (α r.1) ^ e r := by
    intro e
    dsimp only [valOf]
    rw [Finset.prod_coe_sort_eq_attach]
    have h1 : ∀ (s : Finset {r // r ∈ Q}) (g : {r // r ∈ Q} → ℕ),
        α (∏ x ∈ s, g x) = ∏ x ∈ s, α (g x) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [hα1]
      | insert a s ha ih => rw [prod_insert ha, hα_mul, ih, prod_insert ha]
    rw [h1]
    rw [Finset.prod_coe_sort_eq_attach]
    refine Finset.prod_congr rfl fun r _ ↦ hα_pow r.1 (e r)
  have hα_nonneg : ∀ e : {r // r ∈ Q} → ℕ, 0 ≤ ∏ r : {r // r ∈ Q}, (α r.1) ^ e r := fun e ↦
    Finset.prod_nonneg fun r _ ↦ pow_nonneg (hα_pos r.1 r.2).le _
  have hsum_U_le : ∑ M ∈ U, α M ≤ ∑ e ∈ AllE \ EvenE, ∏ r : {r // r ∈ Q}, (α r.1) ^ e r := by
    calc
      ∑ M ∈ U, α M = ∑ M ∈ U, α (valOf (expOf M)) :=
        Finset.sum_congr rfl fun M hM ↦ by rw [hexp_val M hM]
      _ = ∑ M ∈ U, ∏ r : {r // r ∈ Q}, (α r.1) ^ (expOf M) r :=
        Finset.sum_congr rfl fun M _ ↦ hα_val (expOf M)
      _ = ∑ e ∈ U.image expOf, ∏ r : {r // r ∈ Q}, (α r.1) ^ e r := by
        rw [Finset.sum_image hexp_inj]
      _ ≤ ∑ e ∈ AllE \ EvenE, ∏ r : {r // r ∈ Q}, (α r.1) ^ e r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ ↦ hα_nonneg e)
        intro e he
        obtain ⟨M, hM, rfl⟩ := mem_image.mp he
        exact hexp_mem M hM
  -- Evaluate `∑_{e ∈ AllE}` and `∑_{e ∈ EvenE}` via `Finset.prod_univ_sum`
  have hsum_All : (∑ e ∈ AllE, ∏ r : {r // r ∈ Q}, (α r.1) ^ e r) =
      ∏ r ∈ Q, ∑ k ∈ range (2 * N), (α r) ^ k := by
    rw [← Finset.prod_univ_sum (t := fun _ : {r // r ∈ Q} ↦ range (2 * N))
      (f := fun r k ↦ (α r.1) ^ k)]
    exact Finset.prod_coe_sort Q (fun r ↦ ∑ k ∈ range (2 * N), (α r) ^ k)
  have hsum_Even : (∑ e ∈ EvenE, ∏ r : {r // r ∈ Q}, (α r.1) ^ e r) =
      ∏ r ∈ Q, ∑ j ∈ range N, ((α r) ^ 2) ^ j := by
    rw [← Finset.prod_univ_sum (t := fun _ : {r // r ∈ Q} ↦ (range N).image (2 * ·))
      (f := fun r k ↦ (α r.1) ^ k)]
    rw [Finset.prod_coe_sort Q (fun r ↦ ∑ k ∈ (range N).image (2 * ·), (α r) ^ k)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul]
  have hdiff_eq : (∑ e ∈ AllE \ EvenE, ∏ r : {r // r ∈ Q}, (α r.1) ^ e r) =
      (∏ r ∈ Q, ∑ k ∈ range (2 * N), (α r) ^ k) -
      (∏ r ∈ Q, ∑ j ∈ range N, ((α r) ^ 2) ^ j) := by
    rw [← hsum_All, ← hsum_Even, Finset.sum_sdiff_eq_sub hEven_sub]
  -- Exact factorized geometric identity!
  have hgeom_all : (∏ r ∈ Q, ∑ k ∈ range (2 * N), (α r) ^ k) =
      (∏ r ∈ Q, (1 - (α r) ^ (2 * N))) * (∏ r ∈ Q, (1 - α r)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hne : α r ≠ 1 := (hα_lt1 r hr).ne
    rw [geom_sum_eq hne, div_eq_mul_inv]
    have hneg : (α r) ^ (2 * N) - 1 = -(1 - (α r) ^ (2 * N)) := by ring
    have hneg2 : α r - 1 = -(1 - α r) := by ring
    rw [hneg, hneg2, inv_neg, mul_neg, neg_mul, neg_neg]
  have hgeom_even : (∏ r ∈ Q, ∑ j ∈ range N, ((α r) ^ 2) ^ j) =
      (∏ r ∈ Q, (1 - (α r) ^ (2 * N))) * (∏ r ∈ Q, (1 - (α r) ^ 2)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hlt : (α r) ^ 2 < 1 := by nlinarith [hα_pos r hr, hα_lt1 r hr]
    rw [geom_sum_eq hlt.ne, div_eq_mul_inv, ← pow_mul]
    have hneg : (α r) ^ (2 * N) - 1 = -(1 - (α r) ^ (2 * N)) := by ring
    have hneg2 : (α r) ^ 2 - 1 = -(1 - (α r) ^ 2) := by ring
    rw [hneg, hneg2, inv_neg, mul_neg, neg_mul, neg_neg]
  have hfactor_le1 : ∏ r ∈ Q, (1 - (α r) ^ (2 * N)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hlt : (α r) ^ (2 * N) ≤ 1 := pow_le_one₀ (hα_pos r hr).le (hα_lt1 r hr).le
      linarith
    · have h0 : 0 ≤ (α r) ^ (2 * N) := pow_nonneg (hα_pos r hr).le _
      linarith
  have hdiff_nonneg : 0 ≤ (∏ r ∈ Q, (1 - α r)⁻¹) - (∏ r ∈ Q, (1 - (α r) ^ 2)⁻¹) := by
    have hle : (∏ r ∈ Q, (1 - (α r) ^ 2)⁻¹) ≤ ∏ r ∈ Q, (1 - α r)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · have hlt : (α r) ^ 2 < 1 := by nlinarith [hα_pos r hr, hα_lt1 r hr]
        exact inv_nonneg.mpr (by linarith)
      · have h1 : 0 < 1 - α r := by linarith [hα_lt1 r hr]
        have h2 : 1 - α r ≤ 1 - (α r) ^ 2 := by nlinarith [hα_pos r hr, hα_lt1 r hr]
        exact inv_anti₀ h1 h2
    linarith
  have hbound : (∑ e ∈ AllE \ EvenE, ∏ r : {r // r ∈ Q}, (α r.1) ^ e r) ≤
      (∏ r ∈ Q, (1 - α r)⁻¹) - (∏ r ∈ Q, (1 - (α r) ^ 2)⁻¹) := by
    rw [hdiff_eq, hgeom_all, hgeom_even, ← mul_sub]
    calc
      (∏ r ∈ Q, (1 - (α r) ^ (2 * N))) *
          ((∏ r ∈ Q, (1 - α r)⁻¹) - (∏ r ∈ Q, (1 - (α r) ^ 2)⁻¹))
        ≤ 1 * ((∏ r ∈ Q, (1 - α r)⁻¹) - (∏ r ∈ Q, (1 - (α r) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_right hfactor_le1 hdiff_nonneg
      _ = (∏ r ∈ Q, (1 - α r)⁻¹) - (∏ r ∈ Q, (1 - (α r) ^ 2)⁻¹) := one_mul _
  have hsum_union : ∑ M ∈ U, α M = ∑ M ∈ F, α M + ∑ M ∈ E, α M :=
    Finset.sum_union hdisj
  linarith

/-- Non-square `Q`-smooth Euler-product upper bound for `M ^ (-1/2)`. -/
theorem nonSquare_smooth_inv_sqrt_sum_le
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime)
    (F E : Finset ℕ) (hdisj : Disjoint F E)
    (hF_pos : ∀ M ∈ F, 0 < M) (hF_sm : ∀ M ∈ F, M.primeFactors ⊆ Q)
    (hF_nsq : ∀ M ∈ F, ¬ IsSquare M)
    (hE_pos : ∀ M ∈ E, 0 < M) (hE_sm : ∀ M ∈ E, M.primeFactors ⊆ Q)
    (hE_nsq : ∀ M ∈ E, ¬ IsSquare M) :
    ∑ M ∈ F, (M : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (∏ r ∈ Q, (1 - (Real.sqrt (r : ℝ))⁻¹)⁻¹) -
        (∏ r ∈ Q, (1 - (r : ℝ)⁻¹)⁻¹) - ∑ M ∈ E, (Real.sqrt (M : ℝ))⁻¹ := by
  have h := nonSquare_smooth_sum_le Q hQ (fun M ↦ (Real.sqrt (M : ℝ))⁻¹)
    (by simp)
    (fun a b ↦ by rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), mul_inv])
    (fun r hr ↦ inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hQ r hr).pos)))
    (fun r hr ↦ by
      rw [inv_lt_one_iff₀]
      right
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hQ r hr).two_le
      have h1 : (1 : ℝ) < Real.sqrt (r : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith
      exact h1)
    F E hdisj hF_pos hF_sm hF_nsq hE_pos hE_sm hE_nsq
  have hsq : ∀ r ∈ Q, ((Real.sqrt (r : ℝ))⁻¹) ^ 2 = (r : ℝ)⁻¹ := fun r _ ↦ by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  have hLHS : ∑ M ∈ F, (M : ℝ) ^ (-(1 / 2 : ℝ)) = ∑ M ∈ F, (Real.sqrt (M : ℝ))⁻¹ :=
    Finset.sum_congr rfl fun M _ ↦ rpow_neg_half_eq_inv_sqrt (Nat.cast_nonneg M)
  rw [hLHS]
  calc
    ∑ M ∈ F, (Real.sqrt (M : ℝ))⁻¹
      ≤ (∏ r ∈ Q, (1 - (Real.sqrt (r : ℝ))⁻¹)⁻¹) -
          (∏ r ∈ Q, (1 - ((Real.sqrt (r : ℝ))⁻¹) ^ 2)⁻¹) - ∑ M ∈ E, (Real.sqrt (M : ℝ))⁻¹ := h
    _ = (∏ r ∈ Q, (1 - (Real.sqrt (r : ℝ))⁻¹)⁻¹) -
          (∏ r ∈ Q, (1 - (r : ℝ)⁻¹)⁻¹) - ∑ M ∈ E, (Real.sqrt (M : ℝ))⁻¹ := by
        congr 2
        exact Finset.prod_congr rfl fun r hr ↦ by rw [hsq r hr]

/-- Non-square `Q`-smooth Euler-product upper bound for `M ^ (-1)`. -/
theorem nonSquare_smooth_inv_sum_le
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime)
    (F E : Finset ℕ) (hdisj : Disjoint F E)
    (hF_pos : ∀ M ∈ F, 0 < M) (hF_sm : ∀ M ∈ F, M.primeFactors ⊆ Q)
    (hF_nsq : ∀ M ∈ F, ¬ IsSquare M)
    (hE_pos : ∀ M ∈ E, 0 < M) (hE_sm : ∀ M ∈ E, M.primeFactors ⊆ Q)
    (hE_nsq : ∀ M ∈ E, ¬ IsSquare M) :
    ∑ M ∈ F, (M : ℝ) ^ (-1 : ℝ) ≤
      (∏ r ∈ Q, (1 - (r : ℝ)⁻¹)⁻¹) -
        (∏ r ∈ Q, (1 - ((r : ℝ)⁻¹) ^ 2)⁻¹) - ∑ M ∈ E, (M : ℝ)⁻¹ := by
  have h := nonSquare_smooth_sum_le Q hQ (fun M ↦ (M : ℝ)⁻¹)
    (by simp)
    (fun a b ↦ by rw [Nat.cast_mul, mul_inv])
    (fun r hr ↦ inv_pos.mpr (Nat.cast_pos.mpr (hQ r hr).pos))
    (fun r hr ↦ by
      rw [inv_lt_one_iff₀]
      right
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hQ r hr).two_le
      linarith)
    F E hdisj hF_pos hF_sm hF_nsq hE_pos hE_sm hE_nsq
  have hLHS : ∑ M ∈ F, (M : ℝ) ^ (-1 : ℝ) = ∑ M ∈ F, (M : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun M _ ↦ rpow_neg_one_eq_inv (M : ℝ)
  rwa [hLHS]

/-- Combining `log_phi3_div_sq_le` with `nonSquare_smooth_inv_sqrt_sum_le` and
`nonSquare_smooth_inv_sum_le`: for any finite set `S` of integers `≥ 5` whose images
`q² + q + 1` are `Q`-smooth and disjoint from a non-square `Q`-smooth set `E`,
`∏ q ∈ S, (q² + q + 1) / q² ≤ exp (S_{1/2}(Q, E) + (29/25) · S_1(Q, E))`. -/
theorem prod_phi3_div_sq_le_exp_euler
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime)
    (S E : Finset ℕ)
    (hS5 : ∀ q ∈ S, 5 ≤ q)
    (hS_sm : ∀ q ∈ S, (q ^ 2 + q + 1).primeFactors ⊆ Q)
    (hE_pos : ∀ M ∈ E, 0 < M) (hE_sm : ∀ M ∈ E, M.primeFactors ⊆ Q)
    (hE_nsq : ∀ M ∈ E, ¬ IsSquare M)
    (hdisj : ∀ q ∈ S, q ^ 2 + q + 1 ∉ E) :
    ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      Real.exp (
        ((∏ r ∈ Q, (1 - (Real.sqrt (r : ℝ))⁻¹)⁻¹) -
          (∏ r ∈ Q, (1 - (r : ℝ)⁻¹)⁻¹) - ∑ M ∈ E, (Real.sqrt (M : ℝ))⁻¹) +
        (29 / 25 : ℝ) *
          ((∏ r ∈ Q, (1 - (r : ℝ)⁻¹)⁻¹) -
            (∏ r ∈ Q, (1 - ((r : ℝ)⁻¹) ^ 2)⁻¹) - ∑ M ∈ E, (M : ℝ)⁻¹)) := by
  classical
  set F : Finset ℕ := S.image (fun q ↦ q ^ 2 + q + 1)
  have hF_disj : Disjoint F E := by
    rw [Finset.disjoint_left]
    intro M hMF hME
    obtain ⟨q, hqS, rfl⟩ := mem_image.mp hMF
    exact hdisj q hqS hME
  have hF_pos : ∀ M ∈ F, 0 < M := by
    intro M hM; obtain ⟨q, _, rfl⟩ := mem_image.mp hM; positivity
  have hF_sm : ∀ M ∈ F, M.primeFactors ⊆ Q := by
    intro M hM; obtain ⟨q, hq, rfl⟩ := mem_image.mp hM; exact hS_sm q hq
  have hF_nsq : ∀ M ∈ F, ¬ IsSquare M := by
    intro M hM hsq
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hM
    rcases hsq with ⟨r, hr⟩
    rw [← sq] at hr
    exact phi3_not_sq (by have := hS5 q hq; omega) hr
  have h1 := nonSquare_smooth_inv_sqrt_sum_le Q hQ F E hF_disj hF_pos hF_sm hF_nsq hE_pos hE_sm hE_nsq
  have h2 := nonSquare_smooth_inv_sum_le Q hQ F E hF_disj hF_pos hF_sm hF_nsq hE_pos hE_sm hE_nsq
  have hinj : Set.InjOn (fun q : ℕ ↦ q ^ 2 + q + 1) (S : Set ℕ) :=
    fun _ _ _ _ h ↦ phi3_inj h
  have hprod_pos : ∀ q ∈ S, 0 < (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := hS5 q hq; omega : 0 < q)
    positivity
  have hprod_eq : ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) =
      Real.exp (∑ q ∈ S, Real.log (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun q hq ↦ (Real.exp_log (hprod_pos q hq)).symm
  rw [hprod_eq]
  apply Real.exp_le_exp.mpr
  calc
    ∑ q ∈ S, Real.log (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
      ≤ ∑ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
          (29 / 25 : ℝ) * ((q : ℝ) ^ 2 + (q : ℝ) + 1) ^ (-1 : ℝ)) :=
        Finset.sum_le_sum fun q hq ↦ log_phi3_div_sq_le q (hS5 q hq)
    _ = (∑ q ∈ S, ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) +
        (29 / 25 : ℝ) * (∑ q ∈ S, ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun q _ ↦ by push_cast; rfl
        · congr 1
          exact Finset.sum_congr rfl fun q _ ↦ by push_cast; rfl
    _ = (∑ M ∈ F, (M : ℝ) ^ (-(1 / 2 : ℝ))) +
        (29 / 25 : ℝ) * (∑ M ∈ F, (M : ℝ) ^ (-1 : ℝ)) := by
        rw [Finset.sum_image hinj, Finset.sum_image hinj]
    _ ≤ _ := by linarith

/-! ### Positive-Form Algebraic Identities for `|Q| = 1` and `|Q| = 2` -/

private lemma euler_one_no_excl {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (1 - a)⁻¹ - (1 - a ^ 2)⁻¹ = a / (1 - a ^ 2) := by
  have h1 : 1 - a ≠ 0 := by linarith
  have h2 : 1 - a ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma euler_one_excl {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (1 - a)⁻¹ - (1 - a ^ 2)⁻¹ - a = a ^ 3 / (1 - a ^ 2) := by
  have h1 : 1 - a ≠ 0 := by linarith
  have h2 : 1 - a ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma euler_two_no_excl {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (1 - a)⁻¹ * (1 - b)⁻¹ - (1 - a ^ 2)⁻¹ * (1 - b ^ 2)⁻¹ =
      (a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2)) := by
  have h1 : 1 - a ≠ 0 := by linarith
  have h2 : 1 - b ≠ 0 := by linarith
  have h3 : 1 - a ^ 2 ≠ 0 := by nlinarith
  have h4 : 1 - b ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma euler_two_excl_left {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (1 - a)⁻¹ * (1 - b)⁻¹ - (1 - a ^ 2)⁻¹ * (1 - b ^ 2)⁻¹ - a =
      a ^ 3 / (1 - a ^ 2) + b / (1 - a) +
        b ^ 2 * (a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2)) := by
  have h1 : 1 - a ≠ 0 := by linarith
  have h2 : 1 - b ≠ 0 := by linarith
  have h3 : 1 - a ^ 2 ≠ 0 := by nlinarith
  have h4 : 1 - b ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma euler_two_excl_both {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (1 - a)⁻¹ * (1 - b)⁻¹ - (1 - a ^ 2)⁻¹ * (1 - b ^ 2)⁻¹ - a - b =
      a ^ 3 / (1 - a ^ 2) + a * b / (1 - a) +
        b ^ 2 * (a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2)) := by
  have h1 : 1 - a ≠ 0 := by linarith
  have h2 : 1 - b ≠ 0 := by linarith
  have h3 : 1 - a ^ 2 ≠ 0 := by nlinarith
  have h4 : 1 - b ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Generic swapping lemma: if `f : ℕ → ℝ` is antitone on `≥ 1` and takes values `≥ 1`,
`S.card ≤ L.card`, and every `x ∈ S` either lies in `L` or satisfies `∀ c ∈ L, c ≤ x`,
then `∏ x ∈ S, f x ≤ ∏ c ∈ L, f c`. -/
private lemma prod_antitone_le_finset {f : ℕ → ℝ} {lo : ℕ}
    (hf1 : ∀ n, lo ≤ n → 1 ≤ f n)
    (hf_anti : ∀ a b, lo ≤ a → a ≤ b → f b ≤ f a)
    {S L : Finset ℕ} (hcard : S.card ≤ L.card)
    (hS1 : ∀ x ∈ S, lo ≤ x) (hL1 : ∀ c ∈ L, lo ≤ c)
    (hm : ℕ) (hm1 : lo ≤ hm)
    (hL_le : ∀ c ∈ L, c ≤ hm)
    (hS_ge : ∀ x ∈ S \ L, hm ≤ x) :
    ∏ x ∈ S, f x ≤ ∏ c ∈ L, f c := by
  classical
  have hS_split : ∏ x ∈ S, f x = (∏ x ∈ S ∩ L, f x) * (∏ x ∈ S \ L, f x) := by
    have hdisj : Disjoint (S ∩ L) (S \ L) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
    have hunion : (S ∩ L) ∪ (S \ L) = S := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    rw [← Finset.prod_union hdisj, hunion]
  have hL_split : ∏ c ∈ L, f c = (∏ c ∈ S ∩ L, f c) * (∏ c ∈ L \ S, f c) := by
    have hdisj : Disjoint (S ∩ L) (L \ S) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).1
    have hunion : (S ∩ L) ∪ (L \ S) = L := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    rw [← Finset.prod_union hdisj, hunion]
  rw [hS_split, hL_split]
  have hA_nonneg : 0 ≤ ∏ x ∈ S ∩ L, f x :=
    Finset.prod_nonneg fun x hx ↦ le_trans zero_le_one (hf1 x (hS1 x (mem_inter.mp hx).1))
  refine mul_le_mul_of_nonneg_left ?_ hA_nonneg
  have hcard_diff : (S \ L).card ≤ (L \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S L
    have h2 := Finset.card_sdiff_add_card_inter L S
    rw [Finset.inter_comm] at h2
    omega
  calc
    ∏ x ∈ S \ L, f x ≤ ∏ _x ∈ S \ L, f hm := by
      refine Finset.prod_le_prod₀ (fun x hx ↦ le_trans zero_le_one (hf1 x (hS1 x (mem_sdiff.mp hx).1)))
        (fun x hx ↦ hf_anti hm x hm1 (hS_ge x hx))
    _ = (f hm) ^ (S \ L).card := Finset.prod_const (f hm)
    _ ≤ (f hm) ^ (L \ S).card := pow_le_pow_right₀ (hf1 hm hm1) hcard_diff
    _ = ∏ _c ∈ L \ S, f hm := (Finset.prod_const (f hm)).symm
    _ ≤ ∏ c ∈ L \ S, f c := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ le_trans zero_le_one (hf1 hm hm1))
        (fun c hc ↦ hf_anti c hm (hL1 c (mem_sdiff.mp hc).1) (hL_le c (mem_sdiff.mp hc).1))

/-! ### Section 2 — Real Abundancy Bridge, Monotonicity & Elementary Prime Helpers -/

private lemma inv_sqrt_le_of_sq_le {r : ℕ} {a : ℝ} (ha : 0 < a) (hsq : a ^ 2 ≤ (r : ℝ)) :
    (Real.sqrt (r : ℝ))⁻¹ ≤ a⁻¹ := by
  have hle : a ≤ Real.sqrt (r : ℝ) := Real.le_sqrt_of_sq_le hsq
  exact inv_anti₀ ha hle

private lemma inv_sqrt_le_of_ge {r k : ℕ} {a b : ℝ} (hk : k ≤ r) (ha : 0 < a)
    (hsq : a ^ 2 ≤ (k : ℝ)) (hb : a⁻¹ = b) : (Real.sqrt (r : ℝ))⁻¹ ≤ b := by
  rw [← hb]
  exact inv_sqrt_le_of_sq_le ha (le_trans hsq (by exact_mod_cast hk))

private lemma mul_three_lt {a b c A B C : ℝ}
    (ha : a < A) (hb : b ≤ B) (hc : c ≤ C)
    (hb0 : 0 < b) (hc0 : 0 < c) (hA0 : 0 < A) (hB0 : 0 < B) :
    a * b * c < A * B * C := by
  have h1 : a * b < A * B := by
    calc a * b < A * b := mul_lt_mul_of_pos_right ha hb0
    _ ≤ A * B := mul_le_mul_of_nonneg_left hb hA0.le
  calc a * b * c < A * B * c := mul_lt_mul_of_pos_right h1 hc0
  _ ≤ A * B * C := mul_le_mul_of_nonneg_left hc (mul_pos hA0 hB0).le

private lemma le_inv_sqrt_of_le_sq {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 0 < b)
    (hsq : (M : ℝ) ≤ b ^ 2) :
    b⁻¹ ≤ (Real.sqrt (M : ℝ))⁻¹ := by
  have hs : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have hle : Real.sqrt (M : ℝ) ≤ b := Real.sqrt_le_iff.mpr ⟨hb.le, hsq⟩
  exact inv_anti₀ hs hle

private lemma euler_one_no_excl_mono {a a' : ℝ} (ha0 : 0 < a) (haa' : a ≤ a') (ha'1 : a' < 1) :
    a / (1 - a ^ 2) ≤ a' / (1 - a' ^ 2) := by
  have h1 : 0 < 1 - a' ^ 2 := by nlinarith
  have h2 : 1 - a' ^ 2 ≤ 1 - a ^ 2 := by nlinarith
  exact div_le_div₀ (by linarith) haa' h1 h2

private lemma euler_one_excl_mono {a a' : ℝ} (ha0 : 0 < a) (haa' : a ≤ a') (ha'1 : a' < 1) :
    a ^ 3 / (1 - a ^ 2) ≤ a' ^ 3 / (1 - a' ^ 2) := by
  have h1 : 0 < 1 - a' ^ 2 := by nlinarith
  have h2 : 1 - a' ^ 2 ≤ 1 - a ^ 2 := by nlinarith
  have h3 : a ^ 3 ≤ a' ^ 3 := pow_le_pow_left₀ ha0.le haa' 3
  exact div_le_div₀ (pow_nonneg (by linarith) 3) h3 h1 h2

private lemma euler_two_no_excl_mono {a a' b b' : ℝ}
    (ha0 : 0 < a) (haa' : a ≤ a') (ha'1 : a' < 1)
    (hb0 : 0 < b) (hbb' : b ≤ b') (hb'1 : b' < 1) :
    (a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2)) ≤
      (a' + b' + a' * b') / ((1 - a' ^ 2) * (1 - b' ^ 2)) := by
  have hd_pos : 0 < (1 - a' ^ 2) * (1 - b' ^ 2) := mul_pos (by nlinarith) (by nlinarith)
  have hd_le : (1 - a' ^ 2) * (1 - b' ^ 2) ≤ (1 - a ^ 2) * (1 - b ^ 2) :=
    mul_le_mul (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  have hn_le : a + b + a * b ≤ a' + b' + a' * b' := by nlinarith
  exact div_le_div₀ (by nlinarith) hn_le hd_pos hd_le

private lemma euler_two_excl_left_mono {a a' b b' : ℝ}
    (ha0 : 0 < a) (haa' : a ≤ a') (ha'1 : a' < 1)
    (hb0 : 0 < b) (hbb' : b ≤ b') (hb'1 : b' < 1) :
    a ^ 3 / (1 - a ^ 2) + b / (1 - a) +
      b ^ 2 * (a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2)) ≤
    a' ^ 3 / (1 - a' ^ 2) + b' / (1 - a') +
      b' ^ 2 * (a' + b' + a' * b') / ((1 - a' ^ 2) * (1 - b' ^ 2)) := by
  have h1 := euler_one_excl_mono ha0 haa' ha'1
  have h2 : b / (1 - a) ≤ b' / (1 - a') :=
    div_le_div₀ (by linarith) hbb' (by linarith) (by linarith)
  have h3 := euler_two_no_excl_mono ha0 haa' ha'1 hb0 hbb' hb'1
  have h4 : b ^ 2 * ((a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2))) ≤
      b' ^ 2 * ((a' + b' + a' * b') / ((1 - a' ^ 2) * (1 - b' ^ 2))) := by
    refine mul_le_mul (pow_le_pow_left₀ hb0.le hbb' 2) h3 ?_ (by positivity)
    exact div_nonneg (by positivity) (mul_nonneg (by nlinarith) (by nlinarith))
  have hl : b ^ 2 * (a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2)) =
      b ^ 2 * ((a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2))) := by ring
  have hr : b' ^ 2 * (a' + b' + a' * b') / ((1 - a' ^ 2) * (1 - b' ^ 2)) =
      b' ^ 2 * ((a' + b' + a' * b') / ((1 - a' ^ 2) * (1 - b' ^ 2))) := by ring
  linarith

private lemma euler_two_excl_both_mono {a a' b b' : ℝ}
    (ha0 : 0 < a) (haa' : a ≤ a') (ha'1 : a' < 1)
    (hb0 : 0 < b) (hbb' : b ≤ b') (hb'1 : b' < 1) :
    a ^ 3 / (1 - a ^ 2) + a * b / (1 - a) +
      b ^ 2 * (a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2)) ≤
    a' ^ 3 / (1 - a' ^ 2) + a' * b' / (1 - a') +
      b' ^ 2 * (a' + b' + a' * b') / ((1 - a' ^ 2) * (1 - b' ^ 2)) := by
  have h1 := euler_one_excl_mono ha0 haa' ha'1
  have h2 : a * b / (1 - a) ≤ a' * b' / (1 - a') :=
    div_le_div₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith) (by linarith) (by linarith)
  have h3 := euler_two_no_excl_mono ha0 haa' ha'1 hb0 hbb' hb'1
  have h4 : b ^ 2 * ((a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2))) ≤
      b' ^ 2 * ((a' + b' + a' * b') / ((1 - a' ^ 2) * (1 - b' ^ 2))) := by
    refine mul_le_mul (pow_le_pow_left₀ hb0.le hbb' 2) h3 ?_ (pow_nonneg (by linarith) 2)
    exact div_nonneg (by nlinarith) (mul_nonneg (by nlinarith) (by nlinarith))
  have hl : b ^ 2 * (a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2)) =
      b ^ 2 * ((a + b + a * b) / ((1 - a ^ 2) * (1 - b ^ 2))) := by ring
  have hr : b' ^ 2 * (a' + b' + a' * b') / ((1 - a' ^ 2) * (1 - b' ^ 2)) =
      b' ^ 2 * ((a' + b' + a' * b') / ((1 - a' ^ 2) * (1 - b' ^ 2))) := by ring
  linarith

/-- Real abundancy identity `∏_{q ∣ n} σ(q^{v_q(n)}) / q^{v_q(n)} = 2` for perfect `n`. -/
private lemma abundancy_eq_two {n : ℕ} (hn : Nat.Perfect n) :
    ∏ q ∈ n.primeFactors,
      ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ)) = 2 := by
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hn
  have hprod_num : ∏ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q) : ℝ) = (2 * n : ℝ) := by
    rw [← Nat.cast_prod, ← sigma_one_eq_prod_primeFactors hn0, hσ]
    push_cast
    rfl
  have hprod_den : ∏ q ∈ n.primeFactors, ((q ^ n.factorization q : ℕ) : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_prod]
    congr 1
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  rw [Finset.prod_div_distrib, hprod_num, hprod_den]
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  field_simp

private lemma sigma_div_pow_lt {q : ℕ} (hq : q.Prime) (a : ℕ) :
    (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ) < (q : ℝ) / ((q : ℝ) - 1) := by
  have hgeom : (q - 1) * σ 1 (q ^ a) + 1 = q ^ (a + 1) := by
    rw [sigma_one_prime_pow hq]
    induction a with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]
      exact Nat.sub_add_cancel hq.one_le
    | succ a ih =>
      rw [sum_range_succ, mul_add, add_assoc, add_comm ((q - 1) * q ^ (a + 1)) 1, ← add_assoc, ih]
      have hsub : (q - 1) * q ^ (a + 1) + q ^ (a + 1) = q * q ^ (a + 1) := by
        calc
          (q - 1) * q ^ (a + 1) + q ^ (a + 1) = (q - 1 + 1) * q ^ (a + 1) := by ring
          _ = q * q ^ (a + 1) := by rw [Nat.sub_add_cancel hq.one_le]
      rw [add_comm (q ^ (a + 1)), hsub, ← pow_succ']
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hq_sub_pos : 0 < (q : ℝ) - 1 := by linarith
  have hqa_pos : (0 : ℝ) < ((q ^ a : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos a)
  rw [div_lt_div_iff₀ hqa_pos hq_sub_pos]
  have hnat : (q - 1) * σ 1 (q ^ a) < q * q ^ a := by rw [pow_succ'] at hgeom; omega
  have hreal : (((q - 1 : ℕ) : ℝ) * (σ 1 (q ^ a) : ℝ)) < (q : ℝ) * ((q ^ a : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hq.one_le, Nat.cast_one] at hreal
  linarith

private lemma sigma_div_pow_ge_one {q : ℕ} (hq : q.Prime) (a : ℕ) :
    (1 : ℝ) ≤ (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ) := by
  have hqa_pos : (0 : ℝ) < ((q ^ a : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos a)
  rw [one_le_div hqa_pos]
  have hle : q ^ a ≤ σ 1 (q ^ a) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hq.pos a).ne'⟩)
  exact_mod_cast hle

private lemma sigma_div_pow_mono {q : ℕ} (hq : q.Prime) {a b : ℕ} (hab : a ≤ b) :
    (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ) ≤ (σ 1 (q ^ b) : ℝ) / ((q ^ b : ℕ) : ℝ) := by
  have ha_pos : (0 : ℝ) < ((q ^ a : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos a)
  have hb_pos : (0 : ℝ) < ((q ^ b : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos b)
  rw [div_le_div_iff₀ ha_pos hb_pos]
  have h := abundancy_mono_prime_pow hq hab
  exact_mod_cast h

private lemma sigma_div_sq_eq {q : ℕ} (hq : q.Prime) :
    (σ 1 (q ^ 2) : ℝ) / ((q ^ 2 : ℕ) : ℝ) = ((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2 := by
  have hσ : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
    rw [sigma_one_prime_pow hq, sum_range_succ, sum_range_succ, sum_range_one]
    ring
  rw [hσ]
  push_cast
  ring

private lemma abundancy_subset_le_two {n : ℕ} (hn : Nat.Perfect n) {A : Finset ℕ}
    (hA : A ⊆ n.primeFactors) :
    ∏ q ∈ A, ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ)) ≤ 2 := by
  rw [← abundancy_eq_two hn]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ hA ?_ ?_
  · intro q hq
    exact le_trans zero_le_one (sigma_div_pow_ge_one (Nat.prime_of_mem_primeFactors (hA hq)) _)
  · intro q hq _
    exact sigma_div_pow_ge_one (Nat.prime_of_mem_primeFactors hq) _

private lemma prime_ratio_ge_one (q : ℕ) (hq : 2 ≤ q) : (1 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [one_le_div (by linarith)]
  linarith

private lemma prime_ratio_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma phi3_ratio_ge_one (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℝ) ≤ ((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [one_le_div (by positivity)]
  nlinarith

private lemma phi3_ratio_antitone {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b : ℝ) ^ 2 + (b : ℝ) + 1) / (b : ℝ) ^ 2 ≤ ((a : ℝ) ^ 2 + (a : ℝ) + 1) / (a : ℝ) ^ 2 := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := le_trans ha1 hab'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : ((a : ℝ) ^ 2 + (a : ℝ) + 1) * (b : ℝ) ^ 2 -
      ((b : ℝ) ^ 2 + (b : ℝ) + 1) * (a : ℝ) ^ 2 =
      ((b : ℝ) - (a : ℝ)) * ((a : ℝ) * (b : ℝ) + (a : ℝ) + (b : ℝ)) := by ring
  have hnonneg : 0 ≤ ((b : ℝ) - (a : ℝ)) * ((a : ℝ) * (b : ℝ) + (a : ℝ) + (b : ℝ)) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

/-- Structural properties extracted from `OddPerfectParams n`. -/
private lemma params_basic {n : ℕ} (hn : Nat.Perfect n) (hodd : Odd n) (P : OddPerfectParams n) :
    P.p ∈ n.primeFactors ∧
    n.factorization P.p = P.α ∧
    Odd P.α ∧
    5 ≤ P.p ∧
    (∀ q ∈ n.primeFactors, Odd q ∧ 3 ≤ q) ∧
    (∀ q ∈ n.primeFactors, q ≠ P.p → Even (n.factorization q) ∧ 2 ≤ n.factorization q) ∧
    (∀ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) ∣ 2 * n) ∧
    (∀ q ∈ n.primeFactors, n.factorization q = 2 → q ^ 2 + q + 1 ∣ n) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hα_pos : 0 < P.α := by have := P.hα4; omega
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hp_mem : P.p ∈ n.primeFactors := by
    have h := (omega_and_radical_eq_of_params n P).1
    rw [h]
    exact mem_insert_self _ _
  have hp_not_m : P.p ∉ P.m.primeFactors := (omega_and_radical_eq_of_params n P).2.1
  have hfact_eq_n : n.factorization = (P.p ^ P.α * P.m ^ 2).factorization :=
    congrArg Nat.factorization P.hn_eq
  have hfact_p : n.factorization P.p = P.α := by
    have hcop : P.m.factorization P.p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [hfact_eq_n, Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) (pow_ne_zero _ hm_pos.ne'),
      Nat.factorization_pow, Nat.factorization_pow, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      P.hp_prime.factorization_self, hcop]
    omega
  have hp5 : 5 ≤ P.p := by
    have h2 := P.hp_prime.two_le
    have h4 := P.hp4
    omega
  have hq_odd : ∀ q ∈ n.primeFactors, Odd q ∧ 3 ≤ q := by
    intro q hq
    have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hod : Odd q := by
      rcases Nat.even_or_odd q with hev | hod
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hdvd))
      · exact hod
    have h2 := hpr.two_le
    have hm2 := Nat.odd_iff.mp hod
    exact ⟨hod, by omega⟩
  have hq_even : ∀ q ∈ n.primeFactors, q ≠ P.p → Even (n.factorization q) ∧ 2 ≤ n.factorization q := by
    intro q hq hqp
    have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqm : q ∈ P.m.primeFactors := by
      have h := (omega_and_radical_eq_of_params n P).1
      rw [h, mem_insert] at hq
      rcases hq with rfl | hm
      · exact absurd rfl hqp
      · exact hm
    have hfact_q : n.factorization q = 2 * P.m.factorization q := by
      have hq_ndvd_p : ¬ q ∣ P.p := (Nat.prime_dvd_prime_iff_eq hpr P.hp_prime).not.mpr hqp
      rw [hfact_eq_n, Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) (pow_ne_zero _ hm_pos.ne'),
        Nat.factorization_pow, Nat.factorization_pow, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hq_ndvd_p]
      ring
    have hm_ge1 : 1 ≤ P.m.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    rw [hfact_q]
    exact ⟨⟨P.m.factorization q, by ring⟩, by omega⟩
  have hσ_dvd : ∀ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    intro q hq
    have hσ : σ 1 n = 2 * n := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
    rw [← hσ, sigma_one_eq_prod_primeFactors hn0]
    exact Finset.dvd_prod_of_mem _ hq
  have hφ_dvd : ∀ q ∈ n.primeFactors, n.factorization q = 2 → q ^ 2 + q + 1 ∣ n := by
    intro q hq h2
    have hdvd2 := hσ_dvd q hq
    rw [h2] at hdvd2
    have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hσ2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
      rw [sigma_one_prime_pow hpr, sum_range_succ, sum_range_succ, sum_range_one]; ring
    rw [hσ2] at hdvd2
    have hcop2 : Nat.Coprime (q ^ 2 + q + 1) 2 := (phi3_odd q).coprime_two_right
    exact hcop2.dvd_of_dvd_mul_left hdvd2
  exact ⟨hp_mem, hfact_p, hα_odd, hp5, hq_odd, hq_even, hσ_dvd, hφ_dvd⟩

private lemma prime_in_Q1_ge_31 {r q : ℕ} (hq5 : 5 ≤ q) (hr : r = q ^ 2 + q + 1) : 31 ≤ r := by
  nlinarith

private lemma euler_prime_in_Q1_ge_3541 {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hq3 : q % 3 = 2) (heq : p = q ^ 2 + q + 1) :
    59 ≤ q ∧ 3541 ≤ p := by
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hq4 : q % 4 = 3 := by
    have hrem : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hrem with h1 | h3
    · exfalso
      set k := q / 4
      have hq' : q = 4 * k + 1 := by omega
      have hmod : (q ^ 2 + q + 1) % 4 = 3 := by
        have : q ^ 2 + q + 1 = 4 * (4 * k ^ 2 + 3 * k) + 3 := by rw [hq']; ring
        omega
      omega
    · exact h3
  have hq12 : q % 12 = 11 := by omega
  have hq59 : 59 ≤ q := by
    by_contra hlt
    have hcases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [heq] at hp
      exact Nat.not_prime_mul (by decide : 7 ≠ 1) (by decide : 19 ≠ 1) (by norm_num at hp; exact hp)
    · rw [heq] at hp
      exact Nat.not_prime_mul (by decide : 7 ≠ 1) (by decide : 79 ≠ 1) (by norm_num at hp; exact hp)
    · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 7 ≠ 1) hq
    · rw [heq] at hp
      exact Nat.not_prime_mul (by decide : 37 ≠ 1) (by decide : 61 ≠ 1) (by norm_num at hp; exact hp)
  exact ⟨hq59, by nlinarith⟩

private lemma prime_mod3_eq2_first13 {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) (hq5 : 5 ≤ q) :
    q ∈ ({5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101} : Finset ℕ) ∨ 101 ≤ q := by
  by_cases hle : 101 ≤ q
  · exact Or.inr hle
  · left
    have hodd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hmod6 : q % 6 = 5 := by omega
    have hlt : q < 101 := by omega
    have hcases :
        q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ q = 29 ∨ q = 35 ∨ q = 41 ∨ q = 47 ∨
        q = 53 ∨ q = 59 ∨ q = 65 ∨ q = 71 ∨ q = 77 ∨ q = 83 ∨ q = 89 ∨ q = 95 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact absurd hq (by decide)

/-! ### Verified Zero-Primality `stripP` Smoothness Checker (`IMP-14` Compliant) -/

/-- Tail-recursive bounded factor stripping `stripP fuel n p` (structural on `fuel`). -/
private def stripP : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | k + 1, n, p => if n % p = 0 then stripP k (n / p) p else n

private lemma stripP_spec : ∀ k n p : ℕ, ∃ e : ℕ, n = p ^ e * stripP k n p
  | 0, n, _ => ⟨0, by simp [stripP]⟩
  | k + 1, n, p => by
    unfold stripP
    split_ifs with h
    · obtain ⟨e, he⟩ := stripP_spec k (n / p) p
      refine ⟨e + 1, ?_⟩
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h
      calc
        n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
        _ = p * (p ^ e * stripP k (n / p) p) := by rw [← he]
        _ = p ^ (e + 1) * stripP k (n / p) p := by rw [pow_succ']; ring
    · exact ⟨0, by simp⟩

private lemma stripP_dvd (k n p : ℕ) : stripP k n p ∣ n := by
  obtain ⟨e, he⟩ := stripP_spec k n p
  exact ⟨p ^ e, by rw [mul_comm, ← he]⟩

private lemma primeFactors_subset_of_dvd {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    a.primeFactors ⊆ b.primeFactors := by
  intro r hr
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at hr; simp at hr
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hr, dvd_trans (Nat.dvd_of_mem_primeFactors hr) hdvd, hb⟩

private lemma eq_one_of_primeFactors_empty {m : ℕ} (hm : 0 < m) (h : m.primeFactors = ∅) :
    m = 1 := by
  by_contra h1
  have hgt : 1 < m := by omega
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hgt
  rw [h] at hp
  exact absurd hp (Finset.notMem_empty _)

/-! ### Section 3 — `k_restrained_mod2_three_dvd` (`k ≤ 13`) and `one_restrained_three_dvd` -/

/-- Helper for `3 ∤ n`: every `q ∈ S` (`v_q = 2`) has `q % 3 = 2` and `q² + q + 1` is `Q`-smooth
where `Q = n.primeFactors.filter (· % 3 = 1)`. -/
private lemma not_three_dvd_S_props {n : ℕ} (hn : Nat.Perfect n) (hodd : Odd n)
    (P : OddPerfectParams n) (h3 : ¬ 3 ∣ n) :
    let S := n.primeFactors.filter fun q ↦ n.factorization q = 2
    let Q := n.primeFactors.filter fun r ↦ r % 3 = 1
    P.p % 3 = 1 ∧ 13 ≤ P.p ∧
    (∀ q ∈ S, 5 ≤ q ∧ q % 3 = 2 ∧ (q ^ 2 + q + 1).primeFactors ⊆ Q) := by
  obtain ⟨hp_mem, hfact_p, hα_odd, hp5, hq_odd, _, hσ_dvd, hφ_dvd⟩ := params_basic hn hodd P
  have hp_mod3 : P.p % 3 = 1 := by
    have hp_ne3 : P.p ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hp_mem)
    have hrem : P.p % 3 = 1 ∨ P.p % 3 = 2 := by
      have h0 : P.p % 3 ≠ 0 := fun h0 ↦ by
        have h3p : 3 ∣ P.p := Nat.dvd_of_mod_eq_zero h0
        rcases P.hp_prime.eq_one_or_self_of_dvd 3 h3p with h1 | h3'
        · omega
        · exact hp_ne3 h3'.symm
      omega
    rcases hrem with h1 | h2
    · exact h1
    · exfalso
      have h3p1 : 3 ∣ P.p + 1 := by omega
      have h3σ : 3 ∣ σ 1 (P.p ^ P.α) :=
        dvd_trans h3p1 (one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd)
      have h3_2n : 3 ∣ 2 * n := dvd_trans h3σ (hfact_p ▸ hσ_dvd P.p hp_mem)
      exact h3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_2n)
  have hp13 : 13 ≤ P.p := by
    have hp4 := P.hp4
    have hne1 : P.p ≠ 1 := P.hp_prime.ne_one
    omega
  refine ⟨hp_mod3, hp13, ?_⟩
  intro q hqS
  have hq_mem : q ∈ n.primeFactors := (mem_filter.mp hqS).1
  have hq_exp : n.factorization q = 2 := (mem_filter.mp hqS).2
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_ne3 : q ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hq_mem)
  have hq5 : 5 ≤ q := by
    have ⟨_, h3le⟩ := hq_odd q hq_mem
    have hne4 : q ≠ 4 := fun h ↦ by rw [h] at hq_pr; exact absurd hq_pr (by decide)
    omega
  have hφ : q ^ 2 + q + 1 ∣ n := hφ_dvd q hq_mem hq_exp
  have hq_mod3 : q % 3 = 2 := by
    have h0 : q % 3 ≠ 0 := fun h0 ↦ by
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      rcases hq_pr.eq_one_or_self_of_dvd 3 h3q with h1 | h3'
      · omega
      · exact hq_ne3 h3'.symm
    have hne1 : q % 3 ≠ 1 := fun h1 ↦
      h3 (dvd_trans ((three_dvd_phi3_iff q).mpr h1) hφ)
    omega
  refine ⟨hq5, hq_mod3, ?_⟩
  intro r hr
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd_φ : r ∣ q ^ 2 + q + 1 := Nat.dvd_of_mem_primeFactors hr
  have hr_dvd_n : r ∣ n := dvd_trans hr_dvd_φ hφ
  have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_n, hn.2.ne'⟩
  have hr_ne3 : r ≠ 3 := fun h ↦ h3 (h ▸ hr_dvd_n)
  have hr_mod3 : r % 3 = 1 := by
    rcases phi3_prime_factor_mod_three hr_pr hr_dvd_φ with h3' | h1
    · exact absurd h3' hr_ne3
    · exact h1
  exact mem_filter.mpr ⟨hr_mem, hr_mod3⟩

/-- Partition of `n.primeFactors` into `{P.p}`, `T` (even exp `≥ 4`), and `S` (exp `= 2`). -/
private lemma abundancy_split_p_T_S {n : ℕ} (hn : Nat.Perfect n) (hodd : Odd n)
    (P : OddPerfectParams n) :
    let T := n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q
    let S := n.primeFactors.filter fun q ↦ n.factorization q = 2
    (2 : ℝ) =
      ((σ 1 (P.p ^ n.factorization P.p) : ℝ) / ((P.p ^ n.factorization P.p : ℕ) : ℝ)) *
      (∏ q ∈ T, ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ))) *
      (∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) := by
  intro T S
  obtain ⟨hp_mem, hfact_p, hα_odd, _, _, hq_even, _, _⟩ := params_basic hn hodd P
  have hpart : n.primeFactors = insert P.p (T ∪ S) := by
    ext q
    simp only [T, S, mem_insert, mem_union, mem_filter]
    constructor
    · intro hq
      by_cases hqp : q = P.p
      · exact Or.inl hqp
      · right
        obtain ⟨hev, h2le⟩ := hq_even q hq hqp
        rcases hev with ⟨k, hk⟩
        by_cases hk1 : k = 1
        · right; exact ⟨hq, by omega⟩
        · left; exact ⟨hq, ⟨k, hk⟩, by omega⟩
    · rintro (rfl | ⟨hq, _⟩ | ⟨hq, _⟩) <;> assumption
  have hp_not_TS : P.p ∉ T ∪ S := by
    simp only [T, S, mem_union, mem_filter, not_or]
    constructor
    · rintro ⟨_, hev, _⟩
      rw [hfact_p] at hev
      exact (Nat.not_even_iff_odd.mpr hα_odd) hev
    · rintro ⟨_, h2⟩
      rw [hfact_p] at h2
      rcases hα_odd with ⟨k, hk⟩
      omega
  have hTS_disj : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro q hqT hqS
    have h4 := (mem_filter.mp hqT).2.2
    have h2 := (mem_filter.mp hqS).2
    omega
  rw [← abundancy_eq_two hn, hpart, Finset.prod_insert hp_not_TS, Finset.prod_union hTS_disj,
    mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun q hqS ↦ ?_
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hqS).1
  rw [(mem_filter.mp hqS).2, sigma_div_sq_eq hq_pr]

/-- **Theorem (`k ≤ 13` Restrained `3 ∣ n`)**:
For any odd perfect number `n` having at most `13` non-Euler prime factors of exponent `≥ 4`,
all congruent to `2 (mod 3)`, we have `3 ∣ n`. -/
theorem k_restrained_mod2_three_dvd (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n)
    (hk : (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ 13)
    (hmod : ∀ q ∈ n.primeFactors, Even (n.factorization q) → 4 ≤ n.factorization q → q % 3 = 2) :
    3 ∣ n := by
  by_contra h3
  obtain ⟨P⟩ := canonical_decomposition n hodd hn
  obtain ⟨hp_mem, hfact_p, _, _, hq_odd, _, _, _⟩ := params_basic hn hodd P
  obtain ⟨hp_mod3, hp13, hS_props⟩ := not_three_dvd_S_props hn hodd P h3
  set T := n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q
  set S := n.primeFactors.filter fun q ↦ n.factorization q = 2
  set Q := n.primeFactors.filter fun r ↦ r % 3 = 1
  -- Show `Q = {P.p}` since all `q ∈ T ∪ S` have `q % 3 = 2`
  have hQ_eq : Q = {P.p} := by
    ext r
    simp only [Q, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hr_mem, hr1⟩
      by_contra hrp
      obtain ⟨hev, h2le⟩ := (params_basic hn hodd P).2.2.2.2.2.1 r hr_mem hrp
      rcases hev with ⟨k, hk'⟩
      by_cases hk1 : k = 1
      · have hrS : r ∈ S := mem_filter.mpr ⟨hr_mem, by omega⟩
        have hr2 := (hS_props r hrS).2.1
        omega
      · have hr2 := hmod r hr_mem ⟨k, hk'⟩ (by omega)
        omega
    · rintro rfl
      exact ⟨hp_mem, hp_mod3⟩
  -- Bound `∏_{q ∈ T} I(q^{v_q}) ≤ ∏_{c ∈ L13} c / (c - 1)`
  let L13 : Finset ℕ := {5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101}
  have hT_le :
      ∏ q ∈ T, ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ)) ≤
        ∏ c ∈ L13, ((c : ℝ) / ((c : ℝ) - 1)) := by
    calc
      ∏ q ∈ T, ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ))
        ≤ ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) := by
          refine Finset.prod_le_prod₀
            (fun q hq ↦ le_trans zero_le_one
              (sigma_div_pow_ge_one (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) _))
            (fun q hq ↦ (sigma_div_pow_lt (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) _).le)
      _ ≤ ∏ c ∈ L13, ((c : ℝ) / ((c : ℝ) - 1)) := by
          refine prod_antitone_le_finset (f := fun q ↦ (q : ℝ) / ((q : ℝ) - 1)) (lo := 2)
            (fun q hq ↦ prime_ratio_ge_one q hq)
            (fun a b ha hab ↦ prime_ratio_antitone ha hab)
            (by simpa [L13] using hk)
            (fun q hq ↦ (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).two_le)
            (fun c hc ↦ by simp only [L13, mem_insert, mem_singleton] at hc; omega)
            101 (by decide)
            (fun c hc ↦ by simp only [L13, mem_insert, mem_singleton] at hc; omega)
            (fun q hq ↦ ?_)
          have hqT : q ∈ T := (mem_sdiff.mp hq).1
          have hqnotL : q ∉ L13 := (mem_sdiff.mp hq).2
          have hq_mem : q ∈ n.primeFactors := (mem_filter.mp hqT).1
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
          have hq_mod3 : q % 3 = 2 :=
            hmod q hq_mem (mem_filter.mp hqT).2.1 (mem_filter.mp hqT).2.2
          have hq5 : 5 ≤ q := by
            have ⟨_, h3le⟩ := hq_odd q hq_mem
            have hne3 : q ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hq_mem)
            have hne4 : q ≠ 4 := fun h ↦ by rw [h] at hq_pr; exact absurd hq_pr (by decide)
            omega
          rcases prime_mod3_eq2_first13 hq_pr hq_mod3 hq5 with hin | hge
          · exact absurd hin hqnotL
          · exact hge
  have hL13_val : ∏ c ∈ L13, ((c : ℝ) / ((c : ℝ) - 1)) ≤ 180132 / 100000 := by
    dsimp only [L13]
    norm_num
  have h2_eq := abundancy_split_p_T_S hn hodd P
  dsimp only at h2_eq
  have hp_lt : (σ 1 (P.p ^ n.factorization P.p) : ℝ) / ((P.p ^ n.factorization P.p : ℕ) : ℝ) <
      (P.p : ℝ) / ((P.p : ℝ) - 1) := sigma_div_pow_lt P.hp_prime _
  have hQ_pr : ∀ r ∈ Q, r.Prime := fun r hr ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
  have hS5 : ∀ q ∈ S, 5 ≤ q := fun q hq ↦ (hS_props q hq).1
  have hS_sm : ∀ q ∈ S, (q ^ 2 + q + 1).primeFactors ⊆ Q := fun q hq ↦ (hS_props q hq).2.2
  have hp_pos : (0 : ℝ) < (Real.sqrt (P.p : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr P.hp_prime.pos))
  have hp_lt1 : (Real.sqrt (P.p : ℝ))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right
    rw [Real.lt_sqrt (by norm_num)]
    have : (13 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp13
    linarith
  have hpi_pos : (0 : ℝ) < (P.p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr P.hp_prime.pos)
  have hpi_lt1 : (P.p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right
    have : (13 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp13
    linarith
  have hsp_sq : (Real.sqrt (P.p : ℝ))⁻¹ ^ 2 = (P.p : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg P.p)]
  -- Split on whether `P.p ∈ S.image (q ↦ q² + q + 1)`
  by_cases hp_in : ∃ q ∈ S, q ^ 2 + q + 1 = P.p
  · obtain ⟨q₀, hq₀S, hq₀_eq⟩ := hp_in
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq₀S).1
    have ⟨_, hp3541⟩ := euler_prime_in_Q1_ge_3541 P.hp_prime P.hp4 hq₀_pr
      (hS_props q₀ hq₀S).1 (hS_props q₀ hq₀S).2.1 hq₀_eq.symm
    have hS_ub := prod_phi3_div_sq_le_exp_euler Q hQ_pr S ∅ hS5 hS_sm
      (by simp) (by simp) (by simp) (by simp)
    rw [hQ_eq] at hS_ub
    simp only [prod_singleton, sum_empty, sub_zero] at hS_ub
    have harg_eq :
        ((1 - (Real.sqrt (P.p : ℝ))⁻¹)⁻¹ - (1 - (P.p : ℝ)⁻¹)⁻¹) +
          (29 / 25 : ℝ) * ((1 - (P.p : ℝ)⁻¹)⁻¹ - (1 - (P.p : ℝ)⁻¹ ^ 2)⁻¹) =
        (Real.sqrt (P.p : ℝ))⁻¹ / (1 - (Real.sqrt (P.p : ℝ))⁻¹ ^ 2) +
          (29 / 25 : ℝ) * ((P.p : ℝ)⁻¹ / (1 - (P.p : ℝ)⁻¹ ^ 2)) := by
      have hA : (1 - (Real.sqrt (P.p : ℝ))⁻¹)⁻¹ - (1 - (P.p : ℝ)⁻¹)⁻¹ =
          (Real.sqrt (P.p : ℝ))⁻¹ / (1 - (Real.sqrt (P.p : ℝ))⁻¹ ^ 2) := by
        rw [← hsp_sq]; exact euler_one_no_excl hp_pos hp_lt1
      rw [hA, euler_one_no_excl hpi_pos hpi_lt1]
    rw [harg_eq] at hS_ub
    have hs_le : (Real.sqrt (P.p : ℝ))⁻¹ ≤ (10 / 595 : ℝ) :=
      inv_sqrt_le_of_ge hp3541 (a := 595 / 10) (by norm_num) (by norm_num) (by norm_num)
    have hi_le : (P.p : ℝ)⁻¹ ≤ (1 / 3541 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp3541)
    have h1 := euler_one_no_excl_mono hp_pos hs_le (by norm_num)
    have h2 := euler_one_no_excl_mono hpi_pos hi_le (by norm_num)
    have hexp_arg : (Real.sqrt (P.p : ℝ))⁻¹ / (1 - (Real.sqrt (P.p : ℝ))⁻¹ ^ 2) +
        (29 / 25 : ℝ) * ((P.p : ℝ)⁻¹ / (1 - (P.p : ℝ)⁻¹ ^ 2)) ≤ 18 / 1000 := by
      have hnum : (10 / 595 : ℝ) / (1 - (10 / 595 : ℝ) ^ 2) +
          (29 / 25 : ℝ) * ((1 / 3541 : ℝ) / (1 - (1 / 3541 : ℝ) ^ 2)) ≤ 18 / 1000 := by norm_num
      linarith
    have hS_le : ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (18 / 1000 : ℝ))⁻¹ :=
      le_trans hS_ub (le_trans (Real.exp_le_exp.mpr hexp_arg) (exp_le_inv_one_sub (by norm_num)))
    have hp_ratio : (P.p : ℝ) / ((P.p : ℝ) - 1) ≤ 3541 / 3540 := by
      have h := prime_ratio_antitone (a := 3541) (b := P.p) (by decide) hp3541
      norm_num at h; exact h
    have hT_pos : 0 < ∏ q ∈ T, ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ)) :=
      Finset.prod_pos fun q hq ↦
        lt_of_lt_of_le zero_lt_one (sigma_div_pow_ge_one (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) _)
    have hS_pos : 0 < ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
      Finset.prod_pos fun q hq ↦ lt_of_lt_of_le zero_lt_one (phi3_ratio_ge_one q (by have := hS5 q hq; omega))
    have hprod_lt : (2 : ℝ) < (3541 / 3540 : ℝ) * (180132 / 100000 : ℝ) * (1 - (18 / 1000 : ℝ))⁻¹ := by
      rw [h2_eq]
      exact mul_three_lt (lt_of_lt_of_le hp_lt hp_ratio) (le_trans hT_le hL13_val) hS_le
        hT_pos hS_pos (by norm_num) (by norm_num)
    norm_num at hprod_lt
  · push Not at hp_in
    have hp_nsq : ¬ IsSquare P.p := by
      rintro ⟨k, hk⟩
      have hpr := P.hp_prime
      rcases hpr.eq_one_or_self_of_dvd k ⟨k, hk⟩ with h1 | hself
      · rw [h1, mul_one] at hk; exact hpr.ne_one hk
      · rw [hself] at hk
        have : P.p * 1 = P.p * P.p := by linarith
        have := Nat.eq_of_mul_eq_mul_left hpr.pos this
        exact hpr.ne_one this.symm
    have hS_ub := prod_phi3_div_sq_le_exp_euler Q hQ_pr S {P.p} hS5 hS_sm
      (by simp [P.hp_prime.pos])
      (by intro M hM; simp only [mem_singleton] at hM; subst hM; rw [P.hp_prime.primeFactors, hQ_eq])
      (by intro M hM; simp only [mem_singleton] at hM; rwa [hM])
      (by intro q hq; simp only [mem_singleton]; exact hp_in q hq)
    rw [hQ_eq] at hS_ub
    simp only [prod_singleton, sum_singleton] at hS_ub
    have harg_eq :
        ((1 - (Real.sqrt (P.p : ℝ))⁻¹)⁻¹ - (1 - (P.p : ℝ)⁻¹)⁻¹ - (Real.sqrt (P.p : ℝ))⁻¹) +
          (29 / 25 : ℝ) * ((1 - (P.p : ℝ)⁻¹)⁻¹ - (1 - (P.p : ℝ)⁻¹ ^ 2)⁻¹ - (P.p : ℝ)⁻¹) =
        (Real.sqrt (P.p : ℝ))⁻¹ ^ 3 / (1 - (Real.sqrt (P.p : ℝ))⁻¹ ^ 2) +
          (29 / 25 : ℝ) * ((P.p : ℝ)⁻¹ ^ 3 / (1 - (P.p : ℝ)⁻¹ ^ 2)) := by
      have hA : (1 - (Real.sqrt (P.p : ℝ))⁻¹)⁻¹ - (1 - (P.p : ℝ)⁻¹)⁻¹ - (Real.sqrt (P.p : ℝ))⁻¹ =
          (Real.sqrt (P.p : ℝ))⁻¹ ^ 3 / (1 - (Real.sqrt (P.p : ℝ))⁻¹ ^ 2) := by
        rw [← hsp_sq]; exact euler_one_excl hp_pos hp_lt1
      rw [hA, euler_one_excl hpi_pos hpi_lt1]
    rw [harg_eq] at hS_ub
    have hs_le : (Real.sqrt (P.p : ℝ))⁻¹ ≤ (1000 / 3605 : ℝ) :=
      inv_sqrt_le_of_ge hp13 (a := 3605 / 1000) (by norm_num) (by norm_num) (by norm_num)
    have hi_le : (P.p : ℝ)⁻¹ ≤ (1 / 13 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp13)
    have h1 := euler_one_excl_mono hp_pos hs_le (by norm_num)
    have h2 := euler_one_excl_mono hpi_pos hi_le (by norm_num)
    have hexp_arg : (Real.sqrt (P.p : ℝ))⁻¹ ^ 3 / (1 - (Real.sqrt (P.p : ℝ))⁻¹ ^ 2) +
        (29 / 25 : ℝ) * ((P.p : ℝ)⁻¹ ^ 3 / (1 - (P.p : ℝ)⁻¹ ^ 2)) ≤ 2366 / 100000 := by
      have hnum : (1000 / 3605 : ℝ) ^ 3 / (1 - (1000 / 3605 : ℝ) ^ 2) +
          (29 / 25 : ℝ) * ((1 / 13 : ℝ) ^ 3 / (1 - (1 / 13 : ℝ) ^ 2)) ≤ 2366 / 100000 := by norm_num
      linarith
    have hS_le : ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (2366 / 100000 : ℝ))⁻¹ :=
      le_trans hS_ub (le_trans (Real.exp_le_exp.mpr hexp_arg) (exp_le_inv_one_sub (by norm_num)))
    have hp_ratio : (P.p : ℝ) / ((P.p : ℝ) - 1) ≤ 13 / 12 := by
      have h := prime_ratio_antitone (a := 13) (b := P.p) (by decide) hp13
      norm_num at h; exact h
    have hT_pos : 0 < ∏ q ∈ T, ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ)) :=
      Finset.prod_pos fun q hq ↦
        lt_of_lt_of_le zero_lt_one (sigma_div_pow_ge_one (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) _)
    have hS_pos : 0 < ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
      Finset.prod_pos fun q hq ↦ lt_of_lt_of_le zero_lt_one (phi3_ratio_ge_one q (by have := hS5 q hq; omega))
    have hprod_lt : (2 : ℝ) < (13 / 12 : ℝ) * (180132 / 100000 : ℝ) * (1 - (2366 / 100000 : ℝ))⁻¹ := by
      rw [h2_eq]
      exact mul_three_lt (lt_of_lt_of_le hp_lt hp_ratio) (le_trans hT_le hL13_val) hS_le
        hT_pos hS_pos (by norm_num) (by norm_num)
    norm_num at hprod_lt

private lemma prime_not_isSquare {p : ℕ} (hp : p.Prime) : ¬ IsSquare p := by
  rintro ⟨k, hk⟩
  rcases hp.eq_one_or_self_of_dvd k ⟨k, hk⟩ with h1 | hself
  · rw [h1, mul_one] at hk; exact hp.ne_one hk
  · rw [hself] at hk
    have : p * 1 = p * p := by linarith
    have := Nat.eq_of_mul_eq_mul_left hp.pos this
    exact hp.ne_one this.symm

/-- Helper bounding `∏ q ∈ S, (q² + q + 1) / q²` for a 2-prime smooth base `Q = {a, b}` (`a ≠ b`),
with 0, 1, or 2 primes excluded. -/
private lemma prod_phi3_two_prime_euler_bound
    {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    {S : Finset ℕ} (hS5 : ∀ q ∈ S, 5 ≤ q)
    (hS_sm : ∀ q ∈ S, (q ^ 2 + q + 1).primeFactors ⊆ ({a, b} : Finset ℕ)) :
    let sa : ℝ := (Real.sqrt (a : ℝ))⁻¹
    let sb : ℝ := (Real.sqrt (b : ℝ))⁻¹
    let ia : ℝ := (a : ℝ)⁻¹
    let ib : ℝ := (b : ℝ)⁻¹
    (∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      Real.exp (
        (sa + sb + sa * sb) / ((1 - sa ^ 2) * (1 - sb ^ 2)) +
        (29 / 25 : ℝ) * ((ia + ib + ia * ib) / ((1 - ia ^ 2) * (1 - ib ^ 2))))) ∧
    ((∀ q ∈ S, q ^ 2 + q + 1 ≠ a) →
      ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
        Real.exp (
          (sa ^ 3 / (1 - sa ^ 2) + sb / (1 - sa) +
            sb ^ 2 * (sa + sb + sa * sb) / ((1 - sa ^ 2) * (1 - sb ^ 2))) +
          (29 / 25 : ℝ) *
            (ia ^ 3 / (1 - ia ^ 2) + ib / (1 - ia) +
              ib ^ 2 * (ia + ib + ia * ib) / ((1 - ia ^ 2) * (1 - ib ^ 2))))) ∧
    ((∀ q ∈ S, q ^ 2 + q + 1 ≠ a) → (∀ q ∈ S, q ^ 2 + q + 1 ≠ b) →
      ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
        Real.exp (
          (sa ^ 3 / (1 - sa ^ 2) + sa * sb / (1 - sa) +
            sb ^ 2 * (sa + sb + sa * sb) / ((1 - sa ^ 2) * (1 - sb ^ 2))) +
          (29 / 25 : ℝ) *
            (ia ^ 3 / (1 - ia ^ 2) + ia * ib / (1 - ia) +
              ib ^ 2 * (ia + ib + ia * ib) / ((1 - ia ^ 2) * (1 - ib ^ 2))))) := by
  intro sa sb ia ib
  have hQ_pr : ∀ r ∈ ({a, b} : Finset ℕ), r.Prime := by
    intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
  have hsa0 : 0 < sa := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha.pos))
  have hsb0 : 0 < sb := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb.pos))
  have hia0 : 0 < ia := inv_pos.mpr (Nat.cast_pos.mpr ha.pos)
  have hib0 : 0 < ib := inv_pos.mpr (Nat.cast_pos.mpr hb.pos)
  have hsa1 : sa < 1 := by
    rw [inv_lt_one_iff₀]; right; rw [Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.two_le
    linarith
  have hsb1 : sb < 1 := by
    rw [inv_lt_one_iff₀]; right; rw [Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.two_le
    linarith
  have hia1 : ia < 1 := by
    rw [inv_lt_one_iff₀]; right
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.two_le
    linarith
  have hib1 : ib < 1 := by
    rw [inv_lt_one_iff₀]; right
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.two_le
    linarith
  have hsa_sq : sa ^ 2 = ia := by dsimp only [sa, ia]; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
  have hsb_sq : sb ^ 2 = ib := by dsimp only [sb, ib]; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg b)]
  refine ⟨?_, ?_, ?_⟩
  · have h := prod_phi3_div_sq_le_exp_euler {a, b} hQ_pr S ∅ hS5 hS_sm
      (by simp) (by simp) (by simp) (by simp)
    simp only [prod_pair hab, sum_empty, sub_zero] at h
    have harg :
        ((1 - sa)⁻¹ * (1 - sb)⁻¹ - (1 - ia)⁻¹ * (1 - ib)⁻¹) +
          (29 / 25 : ℝ) * ((1 - ia)⁻¹ * (1 - ib)⁻¹ - (1 - ia ^ 2)⁻¹ * (1 - ib ^ 2)⁻¹) =
        (sa + sb + sa * sb) / ((1 - sa ^ 2) * (1 - sb ^ 2)) +
          (29 / 25 : ℝ) * ((ia + ib + ia * ib) / ((1 - ia ^ 2) * (1 - ib ^ 2))) := by
      have hA : (1 - sa)⁻¹ * (1 - sb)⁻¹ - (1 - ia)⁻¹ * (1 - ib)⁻¹ =
          (sa + sb + sa * sb) / ((1 - sa ^ 2) * (1 - sb ^ 2)) := by
        rw [← hsa_sq, ← hsb_sq]; exact euler_two_no_excl hsa0 hsa1 hsb0 hsb1
      rw [hA, euler_two_no_excl hia0 hia1 hib0 hib1]
    exact h.trans_eq (congrArg Real.exp harg)
  · intro hna
    have h := prod_phi3_div_sq_le_exp_euler {a, b} hQ_pr S {a} hS5 hS_sm
      (by simp [ha.pos])
      (by intro M hM; simp only [mem_singleton] at hM; subst hM; rw [ha.primeFactors]; intro x hx; simp only [mem_singleton] at hx; subst hx; exact mem_insert_self _ _)
      (by intro M hM; simp only [mem_singleton] at hM; subst hM; exact prime_not_isSquare ha)
      (by intro q hq; simp only [mem_singleton]; exact hna q hq)
    simp only [prod_pair hab, sum_singleton] at h
    have harg :
        ((1 - sa)⁻¹ * (1 - sb)⁻¹ - (1 - ia)⁻¹ * (1 - ib)⁻¹ - sa) +
          (29 / 25 : ℝ) * ((1 - ia)⁻¹ * (1 - ib)⁻¹ - (1 - ia ^ 2)⁻¹ * (1 - ib ^ 2)⁻¹ - ia) =
        (sa ^ 3 / (1 - sa ^ 2) + sb / (1 - sa) +
          sb ^ 2 * (sa + sb + sa * sb) / ((1 - sa ^ 2) * (1 - sb ^ 2))) +
        (29 / 25 : ℝ) *
          (ia ^ 3 / (1 - ia ^ 2) + ib / (1 - ia) +
            ib ^ 2 * (ia + ib + ia * ib) / ((1 - ia ^ 2) * (1 - ib ^ 2))) := by
      have hA : (1 - sa)⁻¹ * (1 - sb)⁻¹ - (1 - ia)⁻¹ * (1 - ib)⁻¹ - sa =
          sa ^ 3 / (1 - sa ^ 2) + sb / (1 - sa) +
            sb ^ 2 * (sa + sb + sa * sb) / ((1 - sa ^ 2) * (1 - sb ^ 2)) := by
        rw [← hsa_sq, ← hsb_sq]; exact euler_two_excl_left hsa0 hsa1 hsb0 hsb1
      rw [hA, euler_two_excl_left hia0 hia1 hib0 hib1]
    exact h.trans_eq (congrArg Real.exp harg)
  · intro hna hnb
    have h := prod_phi3_div_sq_le_exp_euler {a, b} hQ_pr S {a, b} hS5 hS_sm
      (by intro M hM; simp only [mem_insert, mem_singleton] at hM; rcases hM with rfl | rfl <;> exact Nat.Prime.pos ‹_›)
      (by
        intro M hM; simp only [mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl
        · rw [ha.primeFactors]; intro x hx; simp only [mem_singleton] at hx; subst hx; exact mem_insert_self _ _
        · rw [hb.primeFactors]; intro x hx; simp only [mem_singleton] at hx; subst hx; exact mem_insert_of_mem (mem_singleton_self _))
      (by
        intro M hM; simp only [mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl
        · exact prime_not_isSquare ha
        · exact prime_not_isSquare hb)
      (by
        intro q hq; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hna q hq, hnb q hq⟩)
    simp only [prod_pair hab, sum_pair hab] at h
    have harg :
        ((1 - sa)⁻¹ * (1 - sb)⁻¹ - (1 - ia)⁻¹ * (1 - ib)⁻¹ - (sa + sb)) +
          (29 / 25 : ℝ) * ((1 - ia)⁻¹ * (1 - ib)⁻¹ - (1 - ia ^ 2)⁻¹ * (1 - ib ^ 2)⁻¹ - (ia + ib)) =
        (sa ^ 3 / (1 - sa ^ 2) + sa * sb / (1 - sa) +
          sb ^ 2 * (sa + sb + sa * sb) / ((1 - sa ^ 2) * (1 - sb ^ 2))) +
        (29 / 25 : ℝ) *
          (ia ^ 3 / (1 - ia ^ 2) + ia * ib / (1 - ia) +
            ib ^ 2 * (ia + ib + ia * ib) / ((1 - ia ^ 2) * (1 - ib ^ 2))) := by
      have hA : (1 - sa)⁻¹ * (1 - sb)⁻¹ - (1 - ia)⁻¹ * (1 - ib)⁻¹ - (sa + sb) =
          sa ^ 3 / (1 - sa ^ 2) + sa * sb / (1 - sa) +
            sb ^ 2 * (sa + sb + sa * sb) / ((1 - sa ^ 2) * (1 - sb ^ 2)) := by
        rw [← hsa_sq, ← hsb_sq]
        have : (1 - sa)⁻¹ * (1 - sb)⁻¹ - (1 - sa ^ 2)⁻¹ * (1 - sb ^ 2)⁻¹ - (sa + sb) =
            (1 - sa)⁻¹ * (1 - sb)⁻¹ - (1 - sa ^ 2)⁻¹ * (1 - sb ^ 2)⁻¹ - sa - sb := by ring
        rw [this]
        exact euler_two_excl_both hsa0 hsa1 hsb0 hsb1
      have hB : (1 - ia)⁻¹ * (1 - ib)⁻¹ - (1 - ia ^ 2)⁻¹ * (1 - ib ^ 2)⁻¹ - (ia + ib) =
          ia ^ 3 / (1 - ia ^ 2) + ia * ib / (1 - ia) +
            ib ^ 2 * (ia + ib + ia * ib) / ((1 - ia ^ 2) * (1 - ib ^ 2)) := by
        have : (1 - ia)⁻¹ * (1 - ib)⁻¹ - (1 - ia ^ 2)⁻¹ * (1 - ib ^ 2)⁻¹ - (ia + ib) =
            (1 - ia)⁻¹ * (1 - ib)⁻¹ - (1 - ia ^ 2)⁻¹ * (1 - ib ^ 2)⁻¹ - ia - ib := by ring
        rw [this]
        exact euler_two_excl_both hia0 hia1 hib0 hib1
      rw [hA, hB]
    exact h.trans_eq (congrArg Real.exp harg)

/-- **Theorem (`1`-Restrained `3 ∣ n`)**:
For any odd perfect number `n` with at most one non-Euler prime factor of exponent `≥ 4`,
we have `3 ∣ n`. -/
theorem one_restrained_three_dvd (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n)
    (h1 : (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ 1) :
    3 ∣ n := by
  by_contra h3
  set T := n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q
  -- If all primes in `T` satisfy `q % 3 = 2` (including `T = ∅`), `k_restrained_mod2_three_dvd` closes immediately!
  by_cases hmod2 : ∀ q ∈ T, q % 3 = 2
  · exact h3 (k_restrained_mod2_three_dvd n hn hodd (le_trans h1 (by decide))
      (fun q hq hev h4 ↦ hmod2 q (mem_filter.mpr ⟨hq, hev, h4⟩)))
  · push Not at hmod2
    obtain ⟨q₀, hq₀T, hq₀_ne2⟩ := hmod2
    have hT_eq : T = {q₀} := by
      have hcard1 : T.card = 1 := by
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨q₀, hq₀T⟩
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      rw [hx] at hq₀T
      simp only [mem_singleton] at hq₀T
      rwa [← hq₀T] at hx
    obtain ⟨P⟩ := canonical_decomposition n hodd hn
    obtain ⟨hp_mem, hfact_p, hα_odd, _, hq_odd, hq_even, _, _⟩ := params_basic hn hodd P
    obtain ⟨hp_mod3, hp13, hS_props⟩ := not_three_dvd_S_props hn hodd P h3
    set S := n.primeFactors.filter fun q ↦ n.factorization q = 2
    set Q := n.primeFactors.filter fun r ↦ r % 3 = 1
    have hq₀_mem : q₀ ∈ n.primeFactors := (mem_filter.mp hq₀T).1
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
    have hq₀_ne_p : q₀ ≠ P.p := by
      intro h
      have hev := (mem_filter.mp hq₀T).2.1
      rw [h, hfact_p] at hev
      exact (Nat.not_even_iff_odd.mpr hα_odd) hev
    have hq₀_ne3 : q₀ ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hq₀_mem)
    have hq₀_mod3 : q₀ % 3 = 1 := by
      have h0 : q₀ % 3 ≠ 0 := fun h0 ↦ by
        have h3q : 3 ∣ q₀ := Nat.dvd_of_mod_eq_zero h0
        rcases hq₀_pr.eq_one_or_self_of_dvd 3 h3q with h1' | h3'
        · omega
        · exact hq₀_ne3 h3'.symm
      omega
    have hq₀7 : 7 ≤ q₀ := by
      have ⟨hq₀_odd, h3le⟩ := hq_odd q₀ hq₀_mem
      have hm2 := Nat.odd_iff.mp hq₀_odd
      omega
    have hQ_eq : Q = {q₀, P.p} := by
      ext r
      simp only [Q, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hr_mem, hr1⟩
        by_cases hrp : r = P.p
        · exact Or.inr hrp
        · left
          obtain ⟨hev, h2le⟩ := hq_even r hr_mem hrp
          rcases hev with ⟨k, hk⟩
          by_cases hk1 : k = 1
          · have hrS : r ∈ S := mem_filter.mpr ⟨hr_mem, by omega⟩
            have hr2 := (hS_props r hrS).2.1
            omega
          · have hrT : r ∈ T := mem_filter.mpr ⟨hr_mem, ⟨k, hk⟩, by omega⟩
            rw [hT_eq, mem_singleton] at hrT
            exact hrT
      · rintro (rfl | rfl)
        · exact ⟨hq₀_mem, hq₀_mod3⟩
        · exact ⟨hp_mem, hp_mod3⟩
    have hS5 : ∀ q ∈ S, 5 ≤ q := fun q hq ↦ (hS_props q hq).1
    have hS_sm : ∀ q ∈ S, (q ^ 2 + q + 1).primeFactors ⊆ ({q₀, P.p} : Finset ℕ) := by
      intro q hq; rw [← hQ_eq]; exact (hS_props q hq).2.2
    have h2_eq : (2 : ℝ) =
        ((σ 1 (P.p ^ n.factorization P.p) : ℝ) / ((P.p ^ n.factorization P.p : ℕ) : ℝ)) *
        ((σ 1 (q₀ ^ n.factorization q₀) : ℝ) / ((q₀ ^ n.factorization q₀ : ℕ) : ℝ)) *
        (∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) := by
      have h := abundancy_split_p_T_S hn hodd P
      dsimp only at h
      change (2 : ℝ) =
        ((σ 1 (P.p ^ n.factorization P.p) : ℝ) / ((P.p ^ n.factorization P.p : ℕ) : ℝ)) *
        (∏ q ∈ T, ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ))) *
        (∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) at h
      rwa [hT_eq, prod_singleton] at h
    have hp_lt := sigma_div_pow_lt P.hp_prime (n.factorization P.p)
    have hq₀_lt := sigma_div_pow_lt hq₀_pr (n.factorization q₀)
    have hq₀_pos_r : (0 : ℝ) < (σ 1 (q₀ ^ n.factorization q₀) : ℝ) / ((q₀ ^ n.factorization q₀ : ℕ) : ℝ) :=
      lt_of_lt_of_le zero_lt_one (sigma_div_pow_ge_one hq₀_pr _)
    have hS_pos_r : 0 < ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
      Finset.prod_pos fun q hq ↦ lt_of_lt_of_le zero_lt_one (phi3_ratio_ge_one q (by have := hS5 q hq; omega))
    have hsq0 : (0 : ℝ) < (Real.sqrt (q₀ : ℝ))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq₀_pr.pos))
    have hsp0 : (0 : ℝ) < (Real.sqrt (P.p : ℝ))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr P.hp_prime.pos))
    have hiq0 : (0 : ℝ) < (q₀ : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hq₀_pr.pos)
    have hip0 : (0 : ℝ) < (P.p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr P.hp_prime.pos)
    have hS_sm_swap : ∀ q ∈ S, (q ^ 2 + q + 1).primeFactors ⊆ ({P.p, q₀} : Finset ℕ) := by
      intro q hq r hr
      have := hS_sm q hq hr
      simp only [mem_insert, mem_singleton] at this ⊢
      tauto
    -- Split into 4 cases according to whether `q₀` and `P.p` lie in `S.image (q ↦ q² + q + 1)`
    by_cases hq₀_in : ∃ q ∈ S, q ^ 2 + q + 1 = q₀ <;>
    by_cases hp_in : ∃ q ∈ S, q ^ 2 + q + 1 = P.p
    · -- Case D: both `q₀ ∈ Q₁` (`q₀ ≥ 31`) and `P.p ∈ Q₁` (`P.p ≥ 3541`)
      obtain ⟨q1, hq1S, hq1_eq⟩ := hq₀_in
      obtain ⟨q2, hq2S, hq2_eq⟩ := hp_in
      have hq₀31 : 31 ≤ q₀ := prime_in_Q1_ge_31 (hS_props q1 hq1S).1 hq1_eq.symm
      have ⟨_, hp3541⟩ := euler_prime_in_Q1_ge_3541 P.hp_prime P.hp4
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hq2S).1)
        (hS_props q2 hq2S).1 (hS_props q2 hq2S).2.1 hq2_eq.symm
      have hS_ub := (prod_phi3_two_prime_euler_bound hq₀_pr P.hp_prime hq₀_ne_p hS5 hS_sm).1
      have hsq_le : (Real.sqrt (q₀ : ℝ))⁻¹ ≤ (100 / 556 : ℝ) :=
        inv_sqrt_le_of_ge hq₀31 (a := 556 / 100) (by norm_num) (by norm_num) (by norm_num)
      have hsp_le : (Real.sqrt (P.p : ℝ))⁻¹ ≤ (10 / 595 : ℝ) :=
        inv_sqrt_le_of_ge hp3541 (a := 595 / 10) (by norm_num) (by norm_num) (by norm_num)
      have hiq_le : (q₀ : ℝ)⁻¹ ≤ (1 / 31 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hq₀31)
      have hip_le : (P.p : ℝ)⁻¹ ≤ (1 / 3541 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp3541)
      have hm1 := euler_two_no_excl_mono hsq0 hsq_le (by norm_num) hsp0 hsp_le (by norm_num)
      have hm2 := euler_two_no_excl_mono hiq0 hiq_le (by norm_num) hip0 hip_le (by norm_num)
      have hS_le : ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (25 / 100 : ℝ))⁻¹ := by
        refine le_trans hS_ub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_one_sub (by norm_num)))
        have hnum : ((100 / 556 : ℝ) + 10 / 595 + (100 / 556) * (10 / 595)) /
            ((1 - (100 / 556 : ℝ) ^ 2) * (1 - (10 / 595 : ℝ) ^ 2)) +
          (29 / 25 : ℝ) * (((1 / 31 : ℝ) + 1 / 3541 + (1 / 31) * (1 / 3541)) /
            ((1 - (1 / 31 : ℝ) ^ 2) * (1 - (1 / 3541 : ℝ) ^ 2))) ≤ 25 / 100 := by norm_num
        linarith
      have hp_r : (P.p : ℝ) / ((P.p : ℝ) - 1) ≤ 3541 / 3540 := by
        have := prime_ratio_antitone (a := 3541) (b := P.p) (by decide) hp3541; norm_num at this; exact this
      have hq_r : (q₀ : ℝ) / ((q₀ : ℝ) - 1) ≤ 31 / 30 := by
        have := prime_ratio_antitone (a := 31) (b := q₀) (by decide) hq₀31; norm_num at this; exact this
      have hlt : (2 : ℝ) < (3541 / 3540 : ℝ) * (31 / 30 : ℝ) * (1 - (25 / 100 : ℝ))⁻¹ := by
        rw [h2_eq]
        exact mul_three_lt (lt_of_lt_of_le hp_lt hp_r) (lt_of_lt_of_le hq₀_lt hq_r).le hS_le
          hq₀_pos_r hS_pos_r (by norm_num) (by norm_num)
      norm_num at hlt
    · -- Case B: only `q₀ ∈ Q₁` (`q₀ ≥ 31`), `P.p ∉ Q₁` (`P.p ≥ 13`); exclude `P.p`
      push Not at hp_in
      obtain ⟨q1, hq1S, hq1_eq⟩ := hq₀_in
      have hq₀31 : 31 ≤ q₀ := prime_in_Q1_ge_31 (hS_props q1 hq1S).1 hq1_eq.symm
      have hS_ub := (prod_phi3_two_prime_euler_bound P.hp_prime hq₀_pr hq₀_ne_p.symm hS5 hS_sm_swap).2.1 hp_in
      have hsp_le : (Real.sqrt (P.p : ℝ))⁻¹ ≤ (1000 / 3605 : ℝ) :=
        inv_sqrt_le_of_ge hp13 (a := 3605 / 1000) (by norm_num) (by norm_num) (by norm_num)
      have hsq_le : (Real.sqrt (q₀ : ℝ))⁻¹ ≤ (100 / 556 : ℝ) :=
        inv_sqrt_le_of_ge hq₀31 (a := 556 / 100) (by norm_num) (by norm_num) (by norm_num)
      have hip_le : (P.p : ℝ)⁻¹ ≤ (1 / 13 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp13)
      have hiq_le : (q₀ : ℝ)⁻¹ ≤ (1 / 31 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hq₀31)
      have hm1 := euler_two_excl_left_mono hsp0 hsp_le (by norm_num) hsq0 hsq_le (by norm_num)
      have hm2 := euler_two_excl_left_mono hip0 hip_le (by norm_num) hiq0 hiq_le (by norm_num)
      have hS_le : ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (34 / 100 : ℝ) / 4)⁻¹ ^ 4 := by
        refine le_trans hS_ub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_pow (k := 4) (by decide) (by norm_num)))
        have hnum : ((1000 / 3605 : ℝ) ^ 3 / (1 - (1000 / 3605 : ℝ) ^ 2) +
            (100 / 556 : ℝ) / (1 - 1000 / 3605) +
            (100 / 556 : ℝ) ^ 2 * ((1000 / 3605 : ℝ) + 100 / 556 + (1000 / 3605) * (100 / 556)) /
              ((1 - (1000 / 3605 : ℝ) ^ 2) * (1 - (100 / 556 : ℝ) ^ 2))) +
          (29 / 25 : ℝ) * ((1 / 13 : ℝ) ^ 3 / (1 - (1 / 13 : ℝ) ^ 2) +
            (1 / 31 : ℝ) / (1 - 1 / 13) +
            (1 / 31 : ℝ) ^ 2 * ((1 / 13 : ℝ) + 1 / 31 + (1 / 13) * (1 / 31)) /
              ((1 - (1 / 13 : ℝ) ^ 2) * (1 - (1 / 31 : ℝ) ^ 2))) ≤ 34 / 100 := by norm_num
        linarith
      have hp_r : (P.p : ℝ) / ((P.p : ℝ) - 1) ≤ 13 / 12 := by
        have := prime_ratio_antitone (a := 13) (b := P.p) (by decide) hp13; norm_num at this; exact this
      have hq_r : (q₀ : ℝ) / ((q₀ : ℝ) - 1) ≤ 31 / 30 := by
        have := prime_ratio_antitone (a := 31) (b := q₀) (by decide) hq₀31; norm_num at this; exact this
      have hlt : (2 : ℝ) < (13 / 12 : ℝ) * (31 / 30 : ℝ) * (1 - (34 / 100 : ℝ) / 4)⁻¹ ^ 4 := by
        rw [h2_eq]
        exact mul_three_lt (lt_of_lt_of_le hp_lt hp_r) (lt_of_lt_of_le hq₀_lt hq_r).le hS_le
          hq₀_pos_r hS_pos_r (by norm_num) (by norm_num)
      norm_num at hlt
    · -- Case C: only `P.p ∈ Q₁` (`P.p ≥ 3541`), `q₀ ∉ Q₁` (`q₀ ≥ 7`); exclude `q₀`
      push Not at hq₀_in
      obtain ⟨q2, hq2S, hq2_eq⟩ := hp_in
      have ⟨_, hp3541⟩ := euler_prime_in_Q1_ge_3541 P.hp_prime P.hp4
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hq2S).1)
        (hS_props q2 hq2S).1 (hS_props q2 hq2S).2.1 hq2_eq.symm
      have hS_ub := (prod_phi3_two_prime_euler_bound hq₀_pr P.hp_prime hq₀_ne_p hS5 hS_sm).2.1 hq₀_in
      have hsq_le : (Real.sqrt (q₀ : ℝ))⁻¹ ≤ (100 / 264 : ℝ) :=
        inv_sqrt_le_of_ge hq₀7 (a := 264 / 100) (by norm_num) (by norm_num) (by norm_num)
      have hsp_le : (Real.sqrt (P.p : ℝ))⁻¹ ≤ (10 / 595 : ℝ) :=
        inv_sqrt_le_of_ge hp3541 (a := 595 / 10) (by norm_num) (by norm_num) (by norm_num)
      have hiq_le : (q₀ : ℝ)⁻¹ ≤ (1 / 7 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hq₀7)
      have hip_le : (P.p : ℝ)⁻¹ ≤ (1 / 3541 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp3541)
      have hm1 := euler_two_excl_left_mono hsq0 hsq_le (by norm_num) hsp0 hsp_le (by norm_num)
      have hm2 := euler_two_excl_left_mono hiq0 hiq_le (by norm_num) hip0 hip_le (by norm_num)
      have hS_le : ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (10 / 100 : ℝ))⁻¹ := by
        refine le_trans hS_ub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_one_sub (by norm_num)))
        have hnum : ((100 / 264 : ℝ) ^ 3 / (1 - (100 / 264 : ℝ) ^ 2) +
            (10 / 595 : ℝ) / (1 - 100 / 264) +
            (10 / 595 : ℝ) ^ 2 * ((100 / 264 : ℝ) + 10 / 595 + (100 / 264) * (10 / 595)) /
              ((1 - (100 / 264 : ℝ) ^ 2) * (1 - (10 / 595 : ℝ) ^ 2))) +
          (29 / 25 : ℝ) * ((1 / 7 : ℝ) ^ 3 / (1 - (1 / 7 : ℝ) ^ 2) +
            (1 / 3541 : ℝ) / (1 - 1 / 7) +
            (1 / 3541 : ℝ) ^ 2 * ((1 / 7 : ℝ) + 1 / 3541 + (1 / 7) * (1 / 3541)) /
              ((1 - (1 / 7 : ℝ) ^ 2) * (1 - (1 / 3541 : ℝ) ^ 2))) ≤ 10 / 100 := by norm_num
        linarith
      have hp_r : (P.p : ℝ) / ((P.p : ℝ) - 1) ≤ 3541 / 3540 := by
        have := prime_ratio_antitone (a := 3541) (b := P.p) (by decide) hp3541; norm_num at this; exact this
      have hq_r : (q₀ : ℝ) / ((q₀ : ℝ) - 1) ≤ 7 / 6 := by
        have := prime_ratio_antitone (a := 7) (b := q₀) (by decide) hq₀7; norm_num at this; exact this
      have hlt : (2 : ℝ) < (3541 / 3540 : ℝ) * (7 / 6 : ℝ) * (1 - (10 / 100 : ℝ))⁻¹ := by
        rw [h2_eq]
        exact mul_three_lt (lt_of_lt_of_le hp_lt hp_r) (lt_of_lt_of_le hq₀_lt hq_r).le hS_le
          hq₀_pos_r hS_pos_r (by norm_num) (by norm_num)
      norm_num at hlt
    · -- Case A: neither in `Q₁` (`q₀ ≥ 7`, `P.p ≥ 13`); exclude both `q₀` and `P.p`
      push Not at hq₀_in hp_in
      have hS_ub := (prod_phi3_two_prime_euler_bound hq₀_pr P.hp_prime hq₀_ne_p hS5 hS_sm).2.2 hq₀_in hp_in
      have hsq_le : (Real.sqrt (q₀ : ℝ))⁻¹ ≤ (100 / 264 : ℝ) :=
        inv_sqrt_le_of_ge hq₀7 (a := 264 / 100) (by norm_num) (by norm_num) (by norm_num)
      have hsp_le : (Real.sqrt (P.p : ℝ))⁻¹ ≤ (1000 / 3605 : ℝ) :=
        inv_sqrt_le_of_ge hp13 (a := 3605 / 1000) (by norm_num) (by norm_num) (by norm_num)
      have hiq_le : (q₀ : ℝ)⁻¹ ≤ (1 / 7 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hq₀7)
      have hip_le : (P.p : ℝ)⁻¹ ≤ (1 / 13 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp13)
      have hm1 := euler_two_excl_both_mono hsq0 hsq_le (by norm_num) hsp0 hsp_le (by norm_num)
      have hm2 := euler_two_excl_both_mono hiq0 hiq_le (by norm_num) hip0 hip_le (by norm_num)
      have hS_le : ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (33 / 100 : ℝ) / 4)⁻¹ ^ 4 := by
        refine le_trans hS_ub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_pow (k := 4) (by decide) (by norm_num)))
        have hnum : ((100 / 264 : ℝ) ^ 3 / (1 - (100 / 264 : ℝ) ^ 2) +
            (100 / 264 : ℝ) * (1000 / 3605) / (1 - 100 / 264) +
            (1000 / 3605 : ℝ) ^ 2 * ((100 / 264 : ℝ) + 1000 / 3605 + (100 / 264) * (1000 / 3605)) /
              ((1 - (100 / 264 : ℝ) ^ 2) * (1 - (1000 / 3605 : ℝ) ^ 2))) +
          (29 / 25 : ℝ) * ((1 / 7 : ℝ) ^ 3 / (1 - (1 / 7 : ℝ) ^ 2) +
            (1 / 7 : ℝ) * (1 / 13) / (1 - 1 / 7) +
            (1 / 13 : ℝ) ^ 2 * ((1 / 7 : ℝ) + 1 / 13 + (1 / 7) * (1 / 13)) /
              ((1 - (1 / 7 : ℝ) ^ 2) * (1 - (1 / 13 : ℝ) ^ 2))) ≤ 33 / 100 := by norm_num
        linarith
      have hp_r : (P.p : ℝ) / ((P.p : ℝ) - 1) ≤ 13 / 12 := by
        have := prime_ratio_antitone (a := 13) (b := P.p) (by decide) hp13; norm_num at this; exact this
      have hq_r : (q₀ : ℝ) / ((q₀ : ℝ) - 1) ≤ 7 / 6 := by
        have := prime_ratio_antitone (a := 7) (b := q₀) (by decide) hq₀7; norm_num at this; exact this
      have hlt : (2 : ℝ) < (13 / 12 : ℝ) * (7 / 6 : ℝ) * (1 - (33 / 100 : ℝ) / 4)⁻¹ ^ 4 := by
        rw [h2_eq]
        exact mul_three_lt (lt_of_lt_of_le hp_lt hp_r) (lt_of_lt_of_le hq₀_lt hq_r).le hS_le
          hq₀_pos_r hS_pos_r (by norm_num) (by norm_num)
      norm_num at hlt

/-! ### Section 4 — Shared Structural Framework & 9-Leaf Reduction for `3 ∣ n ∧ ¬ 3^4 ∣ n` -/

/-- Six-factor abundancy contradiction helper shared by all 9 leaves. -/
private lemma abundancy_six_contradiction
    {xp xq x1 x2 x3 Bp Bq B1 B2 B3 : ℝ}
    (heq : (2 : ℝ) = (13 / 9 : ℝ) * xp * xq * x1 * x2 * x3)
    (hp : xp < Bp) (hq : xq ≤ Bq) (h1 : x1 ≤ B1) (h2 : x2 ≤ B2) (h3 : x3 ≤ B3)
    (hxq : 0 < xq) (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3)
    (hBp : 0 < Bp) (hBq : 0 < Bq) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hfin : (13 / 9 : ℝ) * Bp * Bq * B1 * B2 * B3 ≤ 2) : False := by
  have hlt1 : (13 / 9 : ℝ) * xp < (13 / 9 : ℝ) * Bp :=
    mul_lt_mul_of_pos_left hp (by norm_num)
  have hlt2 : (13 / 9 : ℝ) * xp * xq < (13 / 9 : ℝ) * Bp * Bq := by
    calc (13 / 9 : ℝ) * xp * xq < (13 / 9 : ℝ) * Bp * xq := mul_lt_mul_of_pos_right hlt1 hxq
    _ ≤ (13 / 9 : ℝ) * Bp * Bq := mul_le_mul_of_nonneg_left hq (by positivity)
  have hlt3 : (13 / 9 : ℝ) * xp * xq * x1 < (13 / 9 : ℝ) * Bp * Bq * B1 := by
    calc (13 / 9 : ℝ) * xp * xq * x1 < (13 / 9 : ℝ) * Bp * Bq * x1 := mul_lt_mul_of_pos_right hlt2 hx1
    _ ≤ (13 / 9 : ℝ) * Bp * Bq * B1 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hlt4 : (13 / 9 : ℝ) * xp * xq * x1 * x2 < (13 / 9 : ℝ) * Bp * Bq * B1 * B2 := by
    calc (13 / 9 : ℝ) * xp * xq * x1 * x2 < (13 / 9 : ℝ) * Bp * Bq * B1 * x2 := mul_lt_mul_of_pos_right hlt3 hx2
    _ ≤ (13 / 9 : ℝ) * Bp * Bq * B1 * B2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hlt5 : (13 / 9 : ℝ) * xp * xq * x1 * x2 * x3 < (13 / 9 : ℝ) * Bp * Bq * B1 * B2 * B3 := by
    calc (13 / 9 : ℝ) * xp * xq * x1 * x2 * x3 < (13 / 9 : ℝ) * Bp * Bq * B1 * B2 * x3 :=
          mul_lt_mul_of_pos_right hlt4 hx3
    _ ≤ (13 / 9 : ℝ) * Bp * Bq * B1 * B2 * B3 := mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-- If `m % 4 = 3`, then `m` has a prime factor `t ≡ 3 (mod 4)`. -/
private lemma exists_prime_mod4_eq3_of_mod4_eq3 {m : ℕ} (hm : m % 4 = 3) :
    ∃ t ∈ m.primeFactors, t % 4 = 3 := by
  by_contra hall
  push Not at hall
  have hm0 : m ≠ 0 := by omega
  have hmod1 : ∀ t ∈ m.primeFactors, t % 4 = 1 := by
    intro t ht
    have htdvd : t ∣ m := Nat.dvd_of_mem_primeFactors ht
    have ht_odd : t % 2 = 1 := by
      rcases (Nat.prime_of_mem_primeFactors ht).eq_two_or_odd with rfl | h
      · rcases htdvd with ⟨k, hk⟩; omega
      · exact h
    have hne3 := hall t ht
    omega
  have hprod_mod1 : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ x ∈ s, f x % 4 = 1) → (∏ x ∈ s, f x) % 4 = 1 := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, Nat.mul_mod, hf a (mem_insert_self a s),
        ih (fun x hx ↦ hf x (mem_insert_of_mem hx))]
  have hm_eq : m = ∏ t ∈ m.primeFactors, t ^ m.factorization t := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hm1 : m % 4 = 1 := by
    rw [hm_eq]
    refine hprod_mod1 _ _ fun t ht ↦ ?_
    rw [Nat.pow_mod, hmod1 t ht, one_pow]
    rfl
  omega

/-- Bundled structural context for a hypothetical 1-restrained OPN with `3 ∣ n ∧ ¬ 3 ^ 4 ∣ n`. -/
private structure LeafCtx (n : ℕ) where
  hn : Nat.Perfect n
  hodd : Odd n
  P : OddPerfectParams n
  q₀ : ℕ
  h3_mem : 3 ∈ n.primeFactors
  h3_fact : n.factorization 3 = 2
  hT_eq : (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q) = {q₀}
  hq₀_mem : q₀ ∈ n.primeFactors
  hq₀_pr : q₀.Prime
  hq₀_ne_p : q₀ ≠ P.p
  hq₀_mod3 : q₀ % 3 = 1
  hq₀_exp : 4 ≤ n.factorization q₀

private def LeafCtx.S1 {n : ℕ} (_C : LeafCtx n) : Finset ℕ :=
  (n.primeFactors.filter fun q ↦ n.factorization q = 2).filter fun q ↦ q % 3 = 1

private def LeafCtx.S2 {n : ℕ} (_C : LeafCtx n) : Finset ℕ :=
  (n.primeFactors.filter fun q ↦ n.factorization q = 2).filter fun q ↦ q % 3 = 2

private def LeafCtx.Qbase {n : ℕ} (C : LeafCtx n) : Finset ℕ :=
  if C.P.p % 3 = 1 then {C.q₀, C.P.p} else {C.q₀}

private def LeafCtx.S2base {n : ℕ} (C : LeafCtx n) : Finset ℕ :=
  C.S2.filter fun q ↦ (q ^ 2 + q + 1).primeFactors ⊆ C.Qbase

private def LeafCtx.S2hit {n : ℕ} (C : LeafCtx n) : Finset ℕ :=
  C.S2 \ C.S2base

private def LeafCtx.H {n : ℕ} (C : LeafCtx n) (r : ℕ) : Finset ℕ :=
  C.S2.filter fun q ↦ r ∣ q ^ 2 + q + 1

private lemma LeafCtx.Qbase_prime {n : ℕ} (C : LeafCtx n) : ∀ r ∈ C.Qbase, r.Prime := by
  intro r hr
  dsimp only [LeafCtx.Qbase] at hr
  split_ifs at hr
  · simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact C.hq₀_pr
    · exact C.P.hp_prime
  · simp only [mem_singleton] at hr
    rw [hr]; exact C.hq₀_pr

private lemma LeafCtx.S1_props {n : ℕ} (C : LeafCtx n) :
    ∀ r ∈ C.S1, r ∈ n.primeFactors ∧ r.Prime ∧ n.factorization r = 2 ∧ r % 3 = 1 ∧
      7 ≤ r ∧ r % 6 = 1 ∧ r ≠ C.q₀ ∧ r ≠ C.P.p := by
  intro r hr
  obtain ⟨hrS, hr1⟩ := mem_filter.mp hr
  obtain ⟨hr_mem, hr2⟩ := mem_filter.mp hrS
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have ⟨hr_odd, h3le⟩ := (params_basic C.hn C.hodd C.P).2.2.2.2.1 r hr_mem
  have hm2 := Nat.odd_iff.mp hr_odd
  have hr_ne_q₀ : r ≠ C.q₀ := by
    intro h; rw [h] at hr2; have := C.hq₀_exp; omega
  have hr_ne_p : r ≠ C.P.p := by
    intro h
    have ⟨_, hfp, hα, _⟩ := params_basic C.hn C.hodd C.P
    rw [h, hfp] at hr2
    rcases hα with ⟨k, hk⟩; omega
  exact ⟨hr_mem, hr_pr, hr2, hr1, by omega, by omega, hr_ne_q₀, hr_ne_p⟩

private lemma LeafCtx.S2_props {n : ℕ} (C : LeafCtx n) :
    ∀ q ∈ C.S2, q ∈ n.primeFactors ∧ q.Prime ∧ n.factorization q = 2 ∧ q % 3 = 2 ∧
      5 ≤ q ∧ q % 6 = 5 ∧ q ≠ C.q₀ ∧ q ≠ C.P.p ∧ q ^ 2 + q + 1 ∣ n := by
  intro q hq
  obtain ⟨hqS, hq2⟩ := mem_filter.mp hq
  obtain ⟨hq_mem, hq_exp⟩ := mem_filter.mp hqS
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have ⟨_, hfp, hα, _, hq_odd, _, _, hφ_dvd⟩ := params_basic C.hn C.hodd C.P
  have ⟨hq_od, h3le⟩ := hq_odd q hq_mem
  have hm2 := Nat.odd_iff.mp hq_od
  have hq_ne_q₀ : q ≠ C.q₀ := by intro h; rw [h] at hq_exp; have := C.hq₀_exp; omega
  have hq_ne_p : q ≠ C.P.p := by
    intro h; rw [h, hfp] at hq_exp; rcases hα with ⟨k, hk⟩; omega
  exact ⟨hq_mem, hq_pr, hq_exp, hq2, by omega, by omega, hq_ne_q₀, hq_ne_p, hφ_dvd q hq_mem hq_exp⟩

private lemma LeafCtx.Q_all_eq {n : ℕ} (C : LeafCtx n) :
    (n.primeFactors.filter fun r ↦ r % 3 = 1) = C.Qbase ∪ C.S1 := by
  obtain ⟨hp_mem, _, _, _, _, hq_even, _, _⟩ := params_basic C.hn C.hodd C.P
  ext r
  simp only [LeafCtx.Qbase, LeafCtx.S1, mem_union, mem_filter]
  split_ifs with hp1
  · simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hr_mem, hr1⟩
      by_cases hrp : r = C.P.p
      · exact Or.inl (Or.inr hrp)
      · obtain ⟨hev, h2le⟩ := hq_even r hr_mem hrp
        rcases hev with ⟨k, hk⟩
        by_cases hk1 : k = 1
        · exact Or.inr ⟨⟨hr_mem, by omega⟩, hr1⟩
        · left; left
          have hrT : r ∈ n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q :=
            mem_filter.mpr ⟨hr_mem, ⟨k, hk⟩, by omega⟩
          rw [C.hT_eq, mem_singleton] at hrT
          exact hrT
    · rintro ((rfl | rfl) | ⟨⟨hr_mem, _⟩, hr1⟩)
      · exact ⟨C.hq₀_mem, C.hq₀_mod3⟩
      · exact ⟨hp_mem, hp1⟩
      · exact ⟨hr_mem, hr1⟩
  · simp only [mem_singleton]
    constructor
    · rintro ⟨hr_mem, hr1⟩
      have hrp : r ≠ C.P.p := fun h ↦ hp1 (h ▸ hr1)
      obtain ⟨hev, h2le⟩ := hq_even r hr_mem hrp
      rcases hev with ⟨k, hk⟩
      by_cases hk1 : k = 1
      · exact Or.inr ⟨⟨hr_mem, by omega⟩, hr1⟩
      · left
        have hrT : r ∈ n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q :=
          mem_filter.mpr ⟨hr_mem, ⟨k, hk⟩, by omega⟩
        rw [C.hT_eq, mem_singleton] at hrT
        exact hrT
    · rintro (rfl | ⟨⟨hr_mem, _⟩, hr1⟩)
      · exact ⟨C.hq₀_mem, C.hq₀_mod3⟩
      · exact ⟨hr_mem, hr1⟩

private lemma LeafCtx.S1_closure {n : ℕ} (C : LeafCtx n) {r : ℕ} (hr : r ∈ C.S1) :
    ((r ^ 2 + r + 1) / 3).primeFactors ⊆ C.Qbase ∪ (C.S1.erase r) := by
  obtain ⟨hr_mem, hr_pr, hr2, hr1, _, _, _, _⟩ := C.S1_props r hr
  have hφ_dvd : r ^ 2 + r + 1 ∣ n := (params_basic C.hn C.hodd C.P).2.2.2.2.2.2.2 r hr_mem hr2
  have h3dvd : 3 ∣ r ^ 2 + r + 1 := (three_dvd_phi3_iff r).mpr hr1
  have hm_mul : 3 * ((r ^ 2 + r + 1) / 3) = r ^ 2 + r + 1 := Nat.mul_div_cancel' h3dvd
  intro t ht
  have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors ht
  have ht_dvd_m : t ∣ (r ^ 2 + r + 1) / 3 := Nat.dvd_of_mem_primeFactors ht
  have ht_dvd_φ : t ∣ r ^ 2 + r + 1 := dvd_trans ht_dvd_m ⟨3, by rw [mul_comm, hm_mul]⟩
  have ht_ne3 : t ≠ 3 := by
    intro h3
    rw [h3] at ht_dvd_m
    rcases ht_dvd_m with ⟨k, hk⟩
    exact not_nine_dvd_phi3 r ⟨k, by linarith⟩
  have ht_mod3 : t % 3 = 1 := by
    rcases phi3_prime_factor_mod_three ht_pr ht_dvd_φ with h3 | h1
    · exact absurd h3 ht_ne3
    · exact h1
  have ht_ne_r : t ≠ r := by
    intro htr
    rw [htr] at ht_dvd_φ
    have h1 : r ∣ r ^ 2 + r := ⟨r + 1, by ring⟩
    have hr1' : r ∣ 1 := (Nat.dvd_add_right h1).mp ht_dvd_φ
    exact hr_pr.not_dvd_one hr1'
  have ht_mem : t ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨ht_pr, dvd_trans ht_dvd_φ hφ_dvd, C.hn.2.ne'⟩
  have ht_in : t ∈ C.Qbase ∪ C.S1 := by
    rw [← C.Q_all_eq]
    exact mem_filter.mpr ⟨ht_mem, ht_mod3⟩
  rcases mem_union.mp ht_in with hqb | hs1
  · exact mem_union_left _ hqb
  · exact mem_union_right _ (mem_erase.mpr ⟨ht_ne_r, hs1⟩)

private lemma LeafCtx.S2_smooth {n : ℕ} (C : LeafCtx n) {q : ℕ} (hq : q ∈ C.S2) :
    (q ^ 2 + q + 1).primeFactors ⊆ C.Qbase ∪ C.S1 := by
  obtain ⟨_, _, _, hq2, _, _, _, _, hφ_dvd⟩ := C.S2_props q hq
  rw [← C.Q_all_eq]
  intro t ht
  have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors ht
  have ht_dvd_φ : t ∣ q ^ 2 + q + 1 := Nat.dvd_of_mem_primeFactors ht
  have ht_ne3 : t ≠ 3 := by
    intro h3; rw [h3] at ht_dvd_φ
    have := (three_dvd_phi3_iff q).mp ht_dvd_φ; omega
  have ht_mod3 : t % 3 = 1 := by
    rcases phi3_prime_factor_mod_three ht_pr ht_dvd_φ with h3 | h1
    · exact absurd h3 ht_ne3
    · exact h1
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ht_pr, dvd_trans ht_dvd_φ hφ_dvd, C.hn.2.ne'⟩, ht_mod3⟩

private lemma LeafCtx.S2hit_subset_biUnion {n : ℕ} (C : LeafCtx n) :
    C.S2hit ⊆ C.S1.biUnion C.H := by
  intro q hq
  obtain ⟨hqS2, hq_notbase⟩ := mem_sdiff.mp hq
  dsimp only [LeafCtx.S2base] at hq_notbase
  rw [mem_filter] at hq_notbase
  have hnot_sub : ¬ (q ^ 2 + q + 1).primeFactors ⊆ C.Qbase := fun h ↦ hq_notbase ⟨hqS2, h⟩
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨r, hr_pf, hr_notQ⟩ := hnot_sub
  have hr_in : r ∈ C.Qbase ∪ C.S1 := C.S2_smooth hqS2 hr_pf
  have hrS1 : r ∈ C.S1 := by
    rcases mem_union.mp hr_in with h1 | h2
    · exact absurd h1 hr_notQ
    · exact h2
  exact mem_biUnion.mpr ⟨r, hrS1, mem_filter.mpr ⟨hqS2, Nat.dvd_of_mem_primeFactors hr_pf⟩⟩

private lemma finsupp_sum_apply {ι α : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → α →₀ ℕ) (a : α) : (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx, FunLike.coe_add, Pi.add_apply, ih, sum_insert hx]

private lemma prime_331 : Nat.Prime 331 := by
  rw [← Nat.irreducible_iff_nat_prime]
  refine ⟨by decide, fun a b hab ↦ ?_⟩
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hab; omega
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hab; omega
  by_cases ha1 : a = 1
  · left; exact isUnit_iff_eq_one.mpr ha1
  · by_cases hb1 : b = 1
    · right; exact isUnit_iff_eq_one.mpr hb1
    · exfalso
      have hmin : a ≤ 18 ∨ b ≤ 18 := by by_contra h; push Not at h; nlinarith
      rcases hmin with h | h
      · have hcases : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨
            a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · have hcases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨
            b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Valuation of `σ(n) = 2 * n` at any odd prime `r` decomposes as a sum over `n.primeFactors`. -/
private lemma sigma_factorization_sum {n r : ℕ} (hn : Nat.Perfect n) (hr : r.Prime) (hr2 : r ≠ 2) :
    n.factorization r = ∑ x ∈ n.primeFactors, (σ 1 (x ^ n.factorization x)).factorization r := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have hprod : 2 * n = ∏ x ∈ n.primeFactors, σ 1 (x ^ n.factorization x) := by
    rw [← hσ, sigma_one_eq_prod_primeFactors hn0]
  have hne0 : ∀ x ∈ n.primeFactors, σ 1 (x ^ n.factorization x) ≠ 0 := by
    intro x hx
    have hpr := Nat.prime_of_mem_primeFactors hx
    rw [sigma_one_prime_pow hpr]
    exact (Finset.sum_pos (fun i _ ↦ pow_pos hpr.pos i) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩).ne'
  have h2n : (2 * n).factorization r = n.factorization r := by
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn0, FunLike.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).not.mpr hr2),
      zero_add]
  rw [← h2n, hprod, Nat.factorization_prod hne0, finsupp_sum_apply]

/-- `3`-adic valuation bound when `n.factorization 3 = 2`: `|S1| + v_3(σ(P.p^α)) ≤ 2`. -/
private lemma LeafCtx.S1_card_bound {n : ℕ} (C : LeafCtx n) :
    C.S1.card + (σ 1 (C.P.p ^ n.factorization C.P.p)).factorization 3 ≤ 2 := by
  have hsum := sigma_factorization_sum C.hn (by decide : Nat.Prime 3) (by decide : 3 ≠ 2)
  rw [C.h3_fact] at hsum
  obtain ⟨hp_mem, _, _, _, _, _, _, _⟩ := params_basic C.hn C.hodd C.P
  have hS1_sub : C.S1 ⊆ n.primeFactors := fun r hr ↦ (C.S1_props r hr).1
  have hp_not_S1 : C.P.p ∉ C.S1 := fun h ↦ (C.S1_props C.P.p h).2.2.2.2.2.2.2 rfl
  have hsub : insert C.P.p C.S1 ⊆ n.primeFactors := Finset.insert_subset hp_mem hS1_sub
  have hle : ∑ x ∈ insert C.P.p C.S1, (σ 1 (x ^ n.factorization x)).factorization 3 ≤ 2 := by
    rw [hsum]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hp_not_S1] at hle
  have hS1_ge : C.S1.card ≤ ∑ r ∈ C.S1, (σ 1 (r ^ n.factorization r)).factorization 3 := by
    calc
      C.S1.card = ∑ _r ∈ C.S1, 1 := by simp
      _ ≤ ∑ r ∈ C.S1, (σ 1 (r ^ n.factorization r)).factorization 3 := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        obtain ⟨_, hr_pr, hr2, hr1, _, _, _, _⟩ := C.S1_props r hr
        rw [hr2]
        have hσ2 : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
          rw [sigma_one_prime_pow hr_pr, sum_range_succ, sum_range_succ, sum_range_one]; ring
        rw [hσ2]
        have h3dvd : 3 ^ 1 ∣ r ^ 2 + r + 1 := by simpa using (three_dvd_phi3_iff r).mpr hr1
        exact ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by positivity)).mp h3dvd
  omega

private lemma LeafCtx.S1_card_le_two {n : ℕ} (C : LeafCtx n) : C.S1.card ≤ 2 := by
  have := C.S1_card_bound; omega

private lemma LeafCtx.S1_card_le_one_of_p_mod3_eq2 {n : ℕ} (C : LeafCtx n) (hp2 : C.P.p % 3 = 2) :
    C.S1.card ≤ 1 := by
  have h := C.S1_card_bound
  obtain ⟨_, hfp, hα, _, _, _, _, _⟩ := params_basic C.hn C.hodd C.P
  have h3p1 : 3 ∣ C.P.p + 1 := by omega
  have h3σ : 3 ∣ σ 1 (C.P.p ^ n.factorization C.P.p) := by
    rw [hfp]; exact dvd_trans h3p1 (one_add_dvd_sigma_one_prime_pow_of_odd C.P.hp_prime hα)
  have hσ_ne0 : σ 1 (C.P.p ^ n.factorization C.P.p) ≠ 0 := by
    rw [sigma_one_prime_pow C.P.hp_prime]
    exact (Finset.sum_pos (fun i _ ↦ pow_pos C.P.hp_prime.pos i) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩).ne'
  have h1le : 1 ≤ (σ 1 (C.P.p ^ n.factorization C.P.p)).factorization 3 :=
    ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hσ_ne0).mp (by simpa using h3σ)
  omega

/-- Budget lemma for `r ∈ S1`: `|H(r)| + ∑_{x ∈ K} v_r(σ(x^{v_x})) ≤ 2` for `K ⊆ n.primeFactors \ S2`. -/
private lemma LeafCtx.H_card_budget {n : ℕ} (C : LeafCtx n) {r : ℕ} (hr : r ∈ C.S1)
    {K : Finset ℕ} (hK_sub : K ⊆ n.primeFactors) (hK_disj : Disjoint K C.S2) :
    (C.H r).card + ∑ x ∈ K, (σ 1 (x ^ n.factorization x)).factorization r ≤ 2 := by
  obtain ⟨_, hr_pr, hr2, _, hr7, _, _, _⟩ := C.S1_props r hr
  have hsum := sigma_factorization_sum C.hn hr_pr (by omega)
  rw [hr2] at hsum
  have hH_sub : C.H r ⊆ C.S2 := Finset.filter_subset _ _
  have hHK_disj : Disjoint (C.H r) K := Disjoint.mono_left hH_sub hK_disj.symm
  have hHK_sub : C.H r ∪ K ⊆ n.primeFactors := by
    refine Finset.union_subset ?_ hK_sub
    exact Finset.Subset.trans hH_sub (fun q hq ↦ (C.S2_props q hq).1)
  have hle : ∑ x ∈ C.H r ∪ K, (σ 1 (x ^ n.factorization x)).factorization r ≤ 2 := by
    rw [hsum]
    exact Finset.sum_le_sum_of_subset hHK_sub
  rw [Finset.sum_union hHK_disj] at hle
  have hH_ge : (C.H r).card ≤ ∑ q ∈ C.H r, (σ 1 (q ^ n.factorization q)).factorization r := by
    calc
      (C.H r).card = ∑ _q ∈ C.H r, 1 := by simp
      _ ≤ ∑ q ∈ C.H r, (σ 1 (q ^ n.factorization q)).factorization r := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        obtain ⟨hqS2, hrdvd⟩ := mem_filter.mp hq
        obtain ⟨_, hq_pr, hq2, _, _, _, _, _, _⟩ := C.S2_props q hqS2
        rw [hq2]
        have hσ2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
          rw [sigma_one_prime_pow hq_pr, sum_range_succ, sum_range_succ, sum_range_one]; ring
        rw [hσ2]
        exact (hr_pr.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using hrdvd)
  omega

private lemma LeafCtx.H_card_le_two {n : ℕ} (C : LeafCtx n) {r : ℕ} (hr : r ∈ C.S1) :
    (C.H r).card ≤ 2 := by
  have h := C.H_card_budget hr (K := ∅) (by simp) (by simp)
  simpa using h

private lemma LeafCtx.H_card_le_one {n : ℕ} (C : LeafCtx n) {r x : ℕ} (hr : r ∈ C.S1)
    (hx_mem : x ∈ n.primeFactors) (hx_notS2 : x ∉ C.S2)
    (hdvd : r ∣ σ 1 (x ^ n.factorization x)) : (C.H r).card ≤ 1 := by
  have h := C.H_card_budget hr (K := {x}) (Finset.singleton_subset_iff.mpr hx_mem)
    (Finset.disjoint_singleton_left.mpr hx_notS2)
  rw [sum_singleton] at h
  have hr_pr := (C.S1_props r hr).2.1
  have hx_pr := Nat.prime_of_mem_primeFactors hx_mem
  have hσ_ne0 : σ 1 (x ^ n.factorization x) ≠ 0 := by
    rw [sigma_one_prime_pow hx_pr]
    exact (Finset.sum_pos (fun i _ ↦ pow_pos hx_pr.pos i) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩).ne'
  have h1 : 1 ≤ (σ 1 (x ^ n.factorization x)).factorization r :=
    (hr_pr.pow_dvd_iff_le_factorization hσ_ne0).mp (by simpa using hdvd)
  omega

private lemma LeafCtx.H_card_eq_zero {n : ℕ} (C : LeafCtx n) {r x y : ℕ} (hr : r ∈ C.S1)
    (hxy : x ≠ y) (hx_mem : x ∈ n.primeFactors) (hy_mem : y ∈ n.primeFactors)
    (hx_notS2 : x ∉ C.S2) (hy_notS2 : y ∉ C.S2)
    (hdvd1 : r ∣ σ 1 (x ^ n.factorization x)) (hdvd2 : r ∣ σ 1 (y ^ n.factorization y)) :
    C.H r = ∅ := by
  have h := C.H_card_budget hr (K := {x, y})
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by rw [Finset.disjoint_left]; intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
  rw [sum_pair hxy] at h
  have hr_pr := (C.S1_props r hr).2.1
  have h1 : 1 ≤ (σ 1 (x ^ n.factorization x)).factorization r := by
    have hx_pr := Nat.prime_of_mem_primeFactors hx_mem
    have hσ_ne0 : σ 1 (x ^ n.factorization x) ≠ 0 := by
      rw [sigma_one_prime_pow hx_pr]
      exact (Finset.sum_pos (fun i _ ↦ pow_pos hx_pr.pos i) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩).ne'
    exact (hr_pr.pow_dvd_iff_le_factorization hσ_ne0).mp (by simpa using hdvd1)
  have h2 : 1 ≤ (σ 1 (y ^ n.factorization y)).factorization r := by
    have hy_pr := Nat.prime_of_mem_primeFactors hy_mem
    have hσ_ne0 : σ 1 (y ^ n.factorization y) ≠ 0 := by
      rw [sigma_one_prime_pow hy_pr]
      exact (Finset.sum_pos (fun i _ ↦ pow_pos hy_pr.pos i) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩).ne'
    exact (hr_pr.pow_dvd_iff_le_factorization hσ_ne0).mp (by simpa using hdvd2)
  exact Finset.card_eq_zero.mp (by omega)

/-- **Mod-4 Parity Filter**: If every prime in `Qbase` is `≡ 1 (mod 4)`, then every `r ∈ S1`
with `r ≡ 3 (mod 4)` has a distinct partner `r' ∈ S1` with `r' ≡ 3 (mod 4)` and `r' ∣ (r² + r + 1) / 3`. -/
private lemma LeafCtx.mod4_parity {n : ℕ} (C : LeafCtx n)
    (hQ4 : ∀ a ∈ C.Qbase, a % 4 = 1) {r : ℕ} (hr : r ∈ C.S1) (hr4 : r % 4 = 3) :
    ∃ r' ∈ C.S1, r' ≠ r ∧ r' % 4 = 3 ∧ r' ∣ (r ^ 2 + r + 1) / 3 := by
  have hr1 : r % 3 = 1 := (C.S1_props r hr).2.2.2.1
  set k := r / 12
  have hr_eq : r = 12 * k + 7 := by omega
  have hm_eq : (r ^ 2 + r + 1) / 3 = 48 * k ^ 2 + 60 * k + 19 := by
    have h3 : r ^ 2 + r + 1 = 3 * (48 * k ^ 2 + 60 * k + 19) := by rw [hr_eq]; ring
    rw [h3, Nat.mul_div_cancel_left _ (by decide)]
  have hm4 : ((r ^ 2 + r + 1) / 3) % 4 = 3 := by rw [hm_eq]; omega
  obtain ⟨r', hr'_pf, hr'4⟩ := exists_prime_mod4_eq3_of_mod4_eq3 hm4
  have hr'_in : r' ∈ C.Qbase ∪ C.S1.erase r := C.S1_closure hr hr'_pf
  rcases mem_union.mp hr'_in with hq | hs
  · have := hQ4 r' hq; omega
  · obtain ⟨hne, hr'S1⟩ := mem_erase.mp hs
    exact ⟨r', hr'S1, hne, hr'4, Nat.dvd_of_mem_primeFactors hr'_pf⟩

/-- Abundancy factorization into the 6 canonical factors for `LeafCtx n`. -/
private lemma LeafCtx.abundancy_split {n : ℕ} (C : LeafCtx n) :
    (2 : ℝ) = (13 / 9 : ℝ) *
      ((σ 1 (C.P.p ^ n.factorization C.P.p) : ℝ) / ((C.P.p ^ n.factorization C.P.p : ℕ) : ℝ)) *
      ((σ 1 (C.q₀ ^ n.factorization C.q₀) : ℝ) / ((C.q₀ ^ n.factorization C.q₀ : ℕ) : ℝ)) *
      (∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
      (∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) *
      (∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) := by
  have h := abundancy_split_p_T_S C.hn C.hodd C.P
  dsimp only at h
  rw [C.hT_eq, prod_singleton] at h
  set S := n.primeFactors.filter fun q ↦ n.factorization q = 2
  have hS_eq : S = insert 3 (C.S1 ∪ C.S2) := by
    ext q
    simp only [S, LeafCtx.S1, LeafCtx.S2, mem_insert, mem_union, mem_filter]
    constructor
    · intro ⟨hq_mem, hq2⟩
      by_cases hq3 : q = 3
      · exact Or.inl hq3
      · right
        have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
        have hne0 : q % 3 ≠ 0 := fun h0 ↦ by
          rcases hq_pr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3'
          · omega
          · exact hq3 h3'.symm
        have hrem : q % 3 = 1 ∨ q % 3 = 2 := by omega
        rcases hrem with h1 | h2
        · exact Or.inl ⟨⟨hq_mem, hq2⟩, h1⟩
        · exact Or.inr ⟨⟨hq_mem, hq2⟩, h2⟩
    · rintro (rfl | ⟨⟨hq_mem, hq2⟩, _⟩ | ⟨⟨hq_mem, hq2⟩, _⟩)
      · exact ⟨C.h3_mem, C.h3_fact⟩
      · exact ⟨hq_mem, hq2⟩
      · exact ⟨hq_mem, hq2⟩
  have h3_not : 3 ∉ C.S1 ∪ C.S2 := by
    simp only [LeafCtx.S1, LeafCtx.S2, mem_union, mem_filter]; omega
  have h12_disj : Disjoint C.S1 C.S2 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; omega
  have hS2_eq : C.S2 = C.S2base ∪ C.S2hit := by
    ext q
    simp only [LeafCtx.S2hit, mem_union, mem_sdiff]
    by_cases hb : q ∈ C.S2base
    · have hqS2 : q ∈ C.S2 := (mem_filter.mp hb).1
      tauto
    · tauto
  have hS2_disj : Disjoint C.S2base C.S2hit := by
    rw [Finset.disjoint_left]; intro q hb hh; exact (mem_sdiff.mp hh).2 hb
  have hS_prod :
      ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) =
      (13 / 9 : ℝ) *
      (∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
      (∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) *
      (∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) := by
    rw [hS_eq, Finset.prod_insert h3_not, Finset.prod_union h12_disj,
      hS2_eq, Finset.prod_union hS2_disj]
    have h3val : (((3 : ℕ) : ℝ) ^ 2 + ((3 : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ) ^ 2 = 13 / 9 := by norm_num
    rw [h3val]
    ring
  rw [hS_prod] at h
  linarith

/-- Exhaustive 9-leaf disjunction for a 1-restrained OPN with `3 ∣ n ∧ ¬ 3 ^ 4 ∣ n`. -/
private def LeafCtx.InNineLeaves {n : ℕ} (C : LeafCtx n) : Prop :=
  (C.P.p = 13 ∧ C.q₀ = 7) ∨
  (C.P.p = 13 ∧ 7 ∈ C.S1 ∧ C.q₀ = 19) ∨
  (C.P.p = 13 ∧ C.S1 = {7, 19} ∧ C.q₀ = 127) ∨
  (C.q₀ = 13) ∨
  (13 ∈ C.S1 ∧ C.P.p = 61 ∧ C.q₀ = 31) ∨
  (C.S1 = {13, 31} ∧ C.P.p = 61 ∧ C.q₀ = 331) ∨
  (13 ∈ C.S1 ∧ C.q₀ = 61) ∨
  (C.S1 = {13, 61} ∧ C.q₀ = 97 ∧ C.P.p % 3 = 1) ∨
  (C.S1 = {13, 61} ∧ C.P.p = 97 ∧ C.q₀ = 7)

/-- Helper: if `r ∣ n`, `r` prime, `r % 3 = 1`, `r ≠ P.p`, and `r ∉ S1`, then `r ∈ T`. -/
private lemma mem_T_of_not_p_not_S1 {n r : ℕ} (hn : Nat.Perfect n) (hodd : Odd n)
    (P : OddPerfectParams n) (hr_mem : r ∈ n.primeFactors) (hr1 : r % 3 = 1)
    (hr_ne_p : r ≠ P.p)
    (hr_not_S1 : r ∉ (n.primeFactors.filter fun q ↦ n.factorization q = 2).filter (· % 3 = 1)) :
    r ∈ n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q := by
  obtain ⟨hev, h2le⟩ := (params_basic hn hodd P).2.2.2.2.2.1 r hr_mem hr_ne_p
  rcases hev with ⟨k, hk⟩
  have hne2 : n.factorization r ≠ 2 := fun h2 ↦
    hr_not_S1 (mem_filter.mpr ⟨mem_filter.mpr ⟨hr_mem, h2⟩, hr1⟩)
  exact mem_filter.mpr ⟨hr_mem, ⟨k, hk⟩, by omega⟩

/-- Helper: from `T.card ≤ 1` and `q₀ ∈ T`, deduce `T = {q₀}`. -/
private lemma T_eq_singleton_of_mem {T : Finset ℕ} {q₀ : ℕ} (h1 : T.card ≤ 1) (hq : q₀ ∈ T) :
    T = {q₀} := by
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨q₀, hq⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
  rw [hx, mem_singleton] at hq
  rwa [← hq] at hx

/-- Helper: if `P.p = p0`, then `(p0 + 1) / 2 ∣ n` (when `2 ∣ p0 + 1`). -/
private lemma half_succ_p_dvd_n {n : ℕ} (hn : Nat.Perfect n) (hodd : Odd n)
    (P : OddPerfectParams n) {k : ℕ} (hk : P.p + 1 = 2 * k) : k ∣ n := by
  obtain ⟨hp_mem, hfp, hα, _, _, _, hσ_dvd, _⟩ := params_basic hn hodd P
  have hdvd1 : 2 * k ∣ σ 1 (P.p ^ n.factorization P.p) := by
    rw [hfp, ← hk]
    exact one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα
  have hdvd2 : 2 * k ∣ 2 * n := dvd_trans hdvd1 (hσ_dvd P.p hp_mem)
  exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd2

/-- **Exhaustive 9-Leaf Reduction**: Any 1-restrained odd perfect number with `3 ∣ n ∧ ¬ 3^4 ∣ n`
gives a `LeafCtx n` falling into one of the 9 explicit leaves! -/
private lemma build_nine_leaves {n : ℕ} (hn : Nat.Perfect n) (hodd : Odd n)
    (h1 : (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ 1)
    (h3 : 3 ∣ n) (hn34 : ¬ 3 ^ 4 ∣ n) :
    ∃ C : LeafCtx n, C.InNineLeaves := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hn
  obtain ⟨hp_mem, hfp, hα, _, _, hq_even, hσ_dvd, hφ_dvd⟩ := params_basic hn hodd P
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have h3_fact : n.factorization 3 = 2 := by
    obtain ⟨⟨k, hk⟩, h2le⟩ := hq_even 3 h3_mem h3_ne_p
    have hlt4 : n.factorization 3 < 4 := by
      by_contra hge4
      exact hn34 (((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hn0).mpr (by omega))
    omega
  set T := n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q
  set S1 := (n.primeFactors.filter fun q ↦ n.factorization q = 2).filter fun q ↦ q % 3 = 1
  -- Direct bound `S1.card ≤ 2` before constructing `LeafCtx`
  have hS1_le2 : S1.card ≤ 2 := by
    have hsum := sigma_factorization_sum hn (by decide : Nat.Prime 3) (by decide : 3 ≠ 2)
    rw [h3_fact] at hsum
    have hsub : S1 ⊆ n.primeFactors := fun r hr ↦ (mem_filter.mp (mem_filter.mp hr).1).1
    have hle : ∑ r ∈ S1, (σ 1 (r ^ n.factorization r)).factorization 3 ≤ 2 := by
      rw [hsum]; exact Finset.sum_le_sum_of_subset hsub
    have hge : S1.card ≤ ∑ r ∈ S1, (σ 1 (r ^ n.factorization r)).factorization 3 := by
      calc S1.card = ∑ _r ∈ S1, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun r hr ↦ by
        obtain ⟨hrS, hr1⟩ := mem_filter.mp hr
        obtain ⟨hr_mem, hr2⟩ := mem_filter.mp hrS
        have hr_pr := Nat.prime_of_mem_primeFactors hr_mem
        rw [hr2]
        have hσ2 : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
          rw [sigma_one_prime_pow hr_pr, sum_range_succ, sum_range_succ, sum_range_one]; ring
        rw [hσ2]
        exact ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by positivity)).mp
          (by simpa using (three_dvd_phi3_iff r).mpr hr1)
    omega
  -- Helper to construct `LeafCtx` once `q₀ ∈ T` with `q₀ % 3 = 1` is identified
  let mkCtx : ∀ q₀, q₀ ∈ T → q₀ % 3 = 1 → LeafCtx n := fun q₀ hq₀T hq₀1 ↦ by
    have hq₀_mem : q₀ ∈ n.primeFactors := (mem_filter.mp hq₀T).1
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
    have hq₀_ne_p : q₀ ≠ P.p := by
      intro h; have hev := (mem_filter.mp hq₀T).2.1; rw [h, hfp] at hev
      exact (Nat.not_even_iff_odd.mpr hα) hev
    exact {
      hn := hn, hodd := hodd, P := P, q₀ := q₀,
      h3_mem := h3_mem, h3_fact := h3_fact,
      hT_eq := T_eq_singleton_of_mem h1 hq₀T,
      hq₀_mem := hq₀_mem, hq₀_pr := hq₀_pr, hq₀_ne_p := hq₀_ne_p,
      hq₀_mod3 := hq₀1, hq₀_exp := (mem_filter.mp hq₀T).2.2
    }
  -- `13 = σ(3^2) ∣ n`
  have h13_dvd : 13 ∣ n := by
    have := hφ_dvd 3 h3_mem h3_fact
    norm_num at this; exact this
  have h13_mem : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13_dvd, hn0⟩
  by_cases hp13 : P.p = 13
  · -- Case I: `P.p = 13`, so `7 ∣ n`
    have h7_dvd : 7 ∣ n := half_succ_p_dvd_n hn hodd P (k := 7) (by omega)
    have h7_mem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7_dvd, hn0⟩
    by_cases h7S1 : 7 ∈ S1
    · -- `7 ∈ S1` ⇒ `σ(7^2) = 57 = 3 * 19 ∣ n` ⇒ `19 ∣ n`
      have h19_dvd : 19 ∣ n := dvd_trans (by decide : 19 ∣ 7 ^ 2 + 7 + 1)
        (hφ_dvd 7 h7_mem (mem_filter.mp (mem_filter.mp h7S1).1).2)
      have h19_mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19_dvd, hn0⟩
      by_cases h19S1 : 19 ∈ S1
      · -- Leaf 3: `S1 = {7, 19}`, `127 ∣ n`, `127 ∈ T`
        have hS1_eq : S1 = {7, 19} := by
          have hsub : ({7, 19} : Finset ℕ) ⊆ S1 := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          have hcard : ({7, 19} : Finset ℕ).card = 2 := by decide
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have h127_dvd : 127 ∣ n := dvd_trans (by decide : 127 ∣ 19 ^ 2 + 19 + 1)
          (hφ_dvd 19 h19_mem (mem_filter.mp (mem_filter.mp h19S1).1).2)
        have h127_mem : 127 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h127_dvd, hn0⟩
        have h127_notS1 : 127 ∉ S1 := by rw [hS1_eq]; decide
        have h127T : 127 ∈ T := mem_T_of_not_p_not_S1 hn hodd P h127_mem rfl (by omega) h127_notS1
        refine ⟨mkCtx 127 h127T rfl, Or.inr (Or.inr (Or.inl ⟨hp13, hS1_eq, rfl⟩))⟩
      · -- Leaf 2: `p = 13, 7 ∈ S1, q₀ = 19`
        have h19T : 19 ∈ T := mem_T_of_not_p_not_S1 hn hodd P h19_mem rfl (by omega) h19S1
        refine ⟨mkCtx 19 h19T rfl, Or.inr (Or.inl ⟨hp13, h7S1, rfl⟩)⟩
    · -- Leaf 1: `p = 13, q₀ = 7`
      have h7T : 7 ∈ T := mem_T_of_not_p_not_S1 hn hodd P h7_mem rfl (by omega) h7S1
      refine ⟨mkCtx 7 h7T rfl, Or.inl ⟨hp13, rfl⟩⟩
  · by_cases h13S1 : 13 ∈ S1
    · -- Case III: `13 ∈ S1`, so `σ(13^2) = 183 = 3 * 61 ∣ n` ⇒ `61 ∣ n`
      have h61_dvd : 61 ∣ n := dvd_trans (by decide : 61 ∣ 13 ^ 2 + 13 + 1)
        (hφ_dvd 13 h13_mem (mem_filter.mp (mem_filter.mp h13S1).1).2)
      have h61_mem : 61 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h61_dvd, hn0⟩
      by_cases hp61 : P.p = 61
      · -- Subcase III.1: `P.p = 61` ⇒ `31 ∣ n`
        have h31_dvd : 31 ∣ n := half_succ_p_dvd_n hn hodd P (k := 31) (by omega)
        have h31_mem : 31 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31_dvd, hn0⟩
        by_cases h31S1 : 31 ∈ S1
        · -- Leaf 6: `S1 = {13, 31}, p = 61, q₀ = 331`
          have hS1_eq : S1 = {13, 31} := by
            have hsub : ({13, 31} : Finset ℕ) ⊆ S1 := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
            have hcard : ({13, 31} : Finset ℕ).card = 2 := by decide
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have h331_dvd : 331 ∣ n := dvd_trans (by decide : 331 ∣ 31 ^ 2 + 31 + 1)
            (hφ_dvd 31 h31_mem (mem_filter.mp (mem_filter.mp h31S1).1).2)
          have h331_mem : 331 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_331, h331_dvd, hn0⟩
          have h331_notS1 : 331 ∉ S1 := by rw [hS1_eq]; decide
          have h331T : 331 ∈ T := mem_T_of_not_p_not_S1 hn hodd P h331_mem rfl (by omega) h331_notS1
          refine ⟨mkCtx 331 h331T rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hS1_eq, hp61, rfl⟩)))))⟩
        · -- Leaf 5: `13 ∈ S1, p = 61, q₀ = 31`
          have h31T : 31 ∈ T := mem_T_of_not_p_not_S1 hn hodd P h31_mem rfl (by omega) h31S1
          refine ⟨mkCtx 31 h31T rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h13S1, hp61, rfl⟩))))⟩
      · by_cases h61S1 : 61 ∈ S1
        · -- Subcase III.3: `S1 = {13, 61}`, `σ(61^2) = 3783 = 3 * 13 * 97 ∣ n` ⇒ `97 ∣ n`
          have hS1_eq : S1 = {13, 61} := by
            have hsub : ({13, 61} : Finset ℕ) ⊆ S1 := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
            have hcard : ({13, 61} : Finset ℕ).card = 2 := by decide
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have h97_dvd : 97 ∣ n := dvd_trans (by decide : 97 ∣ 61 ^ 2 + 61 + 1)
            (hφ_dvd 61 h61_mem (mem_filter.mp (mem_filter.mp h61S1).1).2)
          have h97_mem : 97 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h97_dvd, hn0⟩
          by_cases hp97 : P.p = 97
          · -- Leaf 9: `S1 = {13, 61}, p = 97, q₀ = 7`
            have h49_dvd : 49 ∣ n := half_succ_p_dvd_n hn hodd P (k := 49) (by omega)
            have h7_dvd : 7 ∣ n := dvd_trans (by decide : 7 ∣ 49) h49_dvd
            have h7_mem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7_dvd, hn0⟩
            have h7_notS1 : 7 ∉ S1 := by rw [hS1_eq]; decide
            have h7T : 7 ∈ T := mem_T_of_not_p_not_S1 hn hodd P h7_mem rfl (by omega) h7_notS1
            refine ⟨mkCtx 7 h7T rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hS1_eq, hp97, rfl⟩)))))))⟩
          · -- Leaf 8: `S1 = {13, 61}, q₀ = 97, p % 3 = 1`
            have h97_notS1 : 97 ∉ S1 := by rw [hS1_eq]; decide
            have h97T : 97 ∈ T := mem_T_of_not_p_not_S1 hn hodd P h97_mem rfl (Ne.symm hp97) h97_notS1
            let C := mkCtx 97 h97T rfl
            have hp_mod3 : C.P.p % 3 = 1 := by
              have hne3 : C.P.p ≠ 3 := by have := C.P.hp4; omega
              have h0 : C.P.p % 3 ≠ 0 := fun h0 ↦ by
                rcases C.P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1' | h3'
                · omega
                · exact hne3 h3'.symm
              have hne2 : C.P.p % 3 ≠ 2 := fun h2 ↦ by
                have hle1 := C.S1_card_le_one_of_p_mod3_eq2 h2
                have hcard2 : C.S1.card = 2 := by change S1.card = 2; rw [hS1_eq]; decide
                omega
              omega
            refine ⟨C, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hS1_eq, rfl, hp_mod3⟩)))))))⟩
        · -- Leaf 7: `13 ∈ S1, q₀ = 61`
          have h61T : 61 ∈ T := mem_T_of_not_p_not_S1 hn hodd P h61_mem rfl (Ne.symm hp61) h61S1
          refine ⟨mkCtx 61 h61T rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h13S1, rfl⟩))))))⟩
    · -- Case II (Leaf 4): `q₀ = 13`
      have h13T : 13 ∈ T := mem_T_of_not_p_not_S1 hn hodd P h13_mem rfl (Ne.symm hp13) h13S1
      refine ⟨mkCtx 13 h13T rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-! ### Section 5 — Verified Zero-Primality Finite Checkers (`IMP-14` Compliant) -/

/-- Check that `∀ i < len, f (start + step * i) = true` via structural recursion on `len`. -/
private def checkRange (f : ℕ → Bool) (start step : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => f (start + step * k) && checkRange f start step k

private lemma checkRange_sound {f : ℕ → Bool} {start step : ℕ} :
    ∀ len, checkRange f start step len = true →
      ∀ i < len, f (start + step * i) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hik : i = k
    · subst hik; exact h.1
    · exact checkRange_sound k h.2 i (by omega)

/-- Leaf 2 (`r < 6000`, `r % 6 = 1`, `r ∉ {7, 13, 19}`): `(r² + r + 1) / 3` is NOT `{7, 13, 19}`-smooth. -/
private def leaf2Check (r : ℕ) : Bool :=
  if r == 7 || r == 13 || r == 19 then true
  else
    let m0 := (r * r + r + 1) / 3
    let m1 := stripP 10 m0 7
    let m2 := stripP 8 m1 13
    let m3 := stripP 7 m2 19
    (m3 != 1) && (m3 % 7 != 0) && (m3 % 13 != 0) && (m3 % 19 != 0)

private lemma leaf2Check_0 : checkRange leaf2Check 7 6 125 = true := by decide
private lemma leaf2Check_1 : checkRange leaf2Check 757 6 125 = true := by decide
private lemma leaf2Check_2 : checkRange leaf2Check 1507 6 125 = true := by decide
private lemma leaf2Check_3 : checkRange leaf2Check 2257 6 125 = true := by decide
private lemma leaf2Check_4 : checkRange leaf2Check 3007 6 125 = true := by decide
private lemma leaf2Check_5 : checkRange leaf2Check 3757 6 125 = true := by decide
private lemma leaf2Check_6 : checkRange leaf2Check 4507 6 125 = true := by decide
private lemma leaf2Check_7 : checkRange leaf2Check 5257 6 125 = true := by decide

private lemma leaf2_r_ge_6000 {r : ℕ} (hr7 : 7 ≤ r) (hr6 : r % 6 = 1)
    (hne7 : r ≠ 7) (hne13 : r ≠ 13) (hne19 : r ≠ 19)
    (hsm : ((r ^ 2 + r + 1) / 3).primeFactors ⊆ ({7, 13, 19} : Finset ℕ)) :
    6000 ≤ r := by
  by_contra hlt
  have hk_lt : (r - 7) / 6 < 1000 := by omega
  have hr_eq : r = 7 + 6 * ((r - 7) / 6) := by omega
  set idx := (r - 7) / 6
  have hchk : leaf2Check r = true := by
    have hsplit : idx < 125 ∨ (125 ≤ idx ∧ idx < 250) ∨ (250 ≤ idx ∧ idx < 375) ∨
        (375 ≤ idx ∧ idx < 500) ∨ (500 ≤ idx ∧ idx < 625) ∨ (625 ≤ idx ∧ idx < 750) ∨
        (750 ≤ idx ∧ idx < 875) ∨ (875 ≤ idx ∧ idx < 1000) := by omega
    rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hr_eq]; exact checkRange_sound 125 leaf2Check_0 idx h
    · rw [show r = 757 + 6 * (idx - 125) by omega]; exact checkRange_sound 125 leaf2Check_1 _ (by omega)
    · rw [show r = 1507 + 6 * (idx - 250) by omega]; exact checkRange_sound 125 leaf2Check_2 _ (by omega)
    · rw [show r = 2257 + 6 * (idx - 375) by omega]; exact checkRange_sound 125 leaf2Check_3 _ (by omega)
    · rw [show r = 3007 + 6 * (idx - 500) by omega]; exact checkRange_sound 125 leaf2Check_4 _ (by omega)
    · rw [show r = 3757 + 6 * (idx - 625) by omega]; exact checkRange_sound 125 leaf2Check_5 _ (by omega)
    · rw [show r = 4507 + 6 * (idx - 750) by omega]; exact checkRange_sound 125 leaf2Check_6 _ (by omega)
    · rw [show r = 5257 + 6 * (idx - 875) by omega]; exact checkRange_sound 125 leaf2Check_7 _ (by omega)
  unfold leaf2Check at hchk
  have hcond : (r == 7 || r == 13 || r == 19) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨hne7, hne13⟩, hne19⟩
  rw [hcond] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
  obtain ⟨⟨⟨hne1, hnd7⟩, hnd13⟩, hnd19⟩ := hchk
  set m0 := (r * r + r + 1) / 3
  set m1 := stripP 10 m0 7
  set m2 := stripP 8 m1 13
  set m3 := stripP 7 m2 19
  have hm0_eq : m0 = (r ^ 2 + r + 1) / 3 := by dsimp only [m0]; rw [sq]
  have hm0_pos : 0 < m0 := Nat.div_pos (by nlinarith) (by decide)
  have hm3_dvd : m3 ∣ m0 := dvd_trans (stripP_dvd 7 m2 19) (dvd_trans (stripP_dvd 8 m1 13) (stripP_dvd 10 m0 7))
  have hm3_pos : 0 < m3 := Nat.pos_of_dvd_of_pos hm3_dvd hm0_pos
  have hm3_pf : m3.primeFactors = ∅ := by
    ext p
    simp only [notMem_empty, iff_false]
    intro hp
    have hp_in : p ∈ ({7, 13, 19} : Finset ℕ) :=
      hsm (hm0_eq ▸ primeFactors_subset_of_dvd hm0_pos.ne' hm3_dvd hp)
    have hpdvd : p ∣ m3 := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_insert, mem_singleton] at hp_in
    rcases hp_in with rfl | rfl | rfl
    · exact hnd7 (Nat.mod_eq_zero_of_dvd hpdvd)
    · exact hnd13 (Nat.mod_eq_zero_of_dvd hpdvd)
    · exact hnd19 (Nat.mod_eq_zero_of_dvd hpdvd)
  exact hne1 (eq_one_of_primeFactors_empty hm3_pos hm3_pf)

/-- Leaf 5 (`r < 300`, `r % 6 = 1`, `r ∉ {13, 31, 61}`): `(r² + r + 1) / 3` is NOT `{13, 31, 61}`-smooth. -/
private def leaf5Check (r : ℕ) : Bool :=
  if r == 13 || r == 31 || r == 61 then true
  else
    let m0 := (r * r + r + 1) / 3
    let m1 := stripP 6 m0 13
    let m2 := stripP 5 m1 31
    let m3 := stripP 4 m2 61
    (m3 != 1) && (m3 % 13 != 0) && (m3 % 31 != 0) && (m3 % 61 != 0)

private lemma leaf5Check_all : checkRange leaf5Check 7 6 50 = true := by decide

private lemma leaf5_r_ge_300 {r : ℕ} (hr7 : 7 ≤ r) (hr6 : r % 6 = 1)
    (hne13 : r ≠ 13) (hne31 : r ≠ 31) (hne61 : r ≠ 61)
    (hsm : ((r ^ 2 + r + 1) / 3).primeFactors ⊆ ({13, 31, 61} : Finset ℕ)) :
    300 ≤ r := by
  by_contra hlt
  have hchk : leaf5Check r = true := by
    rw [show r = 7 + 6 * ((r - 7) / 6) by omega]
    exact checkRange_sound 50 leaf5Check_all _ (by omega)
  unfold leaf5Check at hchk
  have hcond : (r == 13 || r == 31 || r == 61) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨hne13, hne31⟩, hne61⟩
  rw [hcond] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
  obtain ⟨⟨⟨hne1, hnd13⟩, hnd31⟩, hnd61⟩ := hchk
  set m0 := (r * r + r + 1) / 3
  set m1 := stripP 6 m0 13
  set m2 := stripP 5 m1 31
  set m3 := stripP 4 m2 61
  have hm0_eq : m0 = (r ^ 2 + r + 1) / 3 := by dsimp only [m0]; rw [sq]
  have hm0_pos : 0 < m0 := Nat.div_pos (by nlinarith) (by decide)
  have hm3_dvd : m3 ∣ m0 := dvd_trans (stripP_dvd 4 m2 61) (dvd_trans (stripP_dvd 5 m1 31) (stripP_dvd 6 m0 13))
  have hm3_pos : 0 < m3 := Nat.pos_of_dvd_of_pos hm3_dvd hm0_pos
  have hm3_pf : m3.primeFactors = ∅ := by
    ext p
    simp only [notMem_empty, iff_false]
    intro hp
    have hp_in : p ∈ ({13, 31, 61} : Finset ℕ) :=
      hsm (hm0_eq ▸ primeFactors_subset_of_dvd hm0_pos.ne' hm3_dvd hp)
    have hpdvd : p ∣ m3 := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_insert, mem_singleton] at hp_in
    rcases hp_in with rfl | rfl | rfl
    · exact hnd13 (Nat.mod_eq_zero_of_dvd hpdvd)
    · exact hnd31 (Nat.mod_eq_zero_of_dvd hpdvd)
    · exact hnd61 (Nat.mod_eq_zero_of_dvd hpdvd)
  exact hne1 (eq_one_of_primeFactors_empty hm3_pos hm3_pf)

private lemma not_sq_strictly_between {a x : ℕ} (h1 : a ^ 2 < x ^ 2) (h2 : x ^ 2 < (a + 1) ^ 2) :
    False := by
  have hlt1 : a < x := by nlinarith
  have hlt2 : x < a + 1 := by nlinarith
  omega

/-- Leaf 4a/4b (`Qbase = {13}`, `S1 = {r}`): `(r² + r + 1) / 3 = 13 ^ k` forces `k ≥ 8` and `r ≥ 49468`. -/
private lemma leaf4_single_S1_ge_49468 {r : ℕ} (hr_pr : r.Prime) (hr1 : r % 3 = 1)
    (hsm : ((r ^ 2 + r + 1) / 3).primeFactors ⊆ ({13} : Finset ℕ)) :
    49468 ≤ r := by
  have h3dvd : 3 ∣ r ^ 2 + r + 1 := (three_dvd_phi3_iff r).mpr hr1
  have hm_mul : 3 * ((r ^ 2 + r + 1) / 3) = r ^ 2 + r + 1 := Nat.mul_div_cancel' h3dvd
  set m := (r ^ 2 + r + 1) / 3
  have hm_pos : 0 < m := by
    have : 0 < r ^ 2 + r + 1 := by positivity
    omega
  have hm_pow : m = 13 ^ m.factorization 13 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    have hsub := hsm
    rw [Finset.subset_singleton_iff] at hsub
    rcases hsub with hemp | hsing
    · rw [hemp, prod_empty]
      have : m.factorization 13 = 0 :=
        Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization, hemp]; simp)
      rw [this, pow_zero]
    · rw [hsing, prod_singleton]
  set k := m.factorization 13
  have hsq : (2 * r + 1) ^ 2 + 3 = 12 * 13 ^ k := by
    have : r ^ 2 + r + 1 = 3 * 13 ^ k := by rw [← hm_mul, hm_pow]
    nlinarith
  have hk8 : 8 ≤ k := by
    by_contra hlt
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with hk | hk | hk | hk | hk | hk | hk | hk <;> rw [hk] at hsq
    · have := hr_pr.two_le; nlinarith
    · exact not_sq_strictly_between (a := 12) (x := 2 * r + 1) (by omega) (by omega)
    · have hr22 : 2 * r + 1 = 45 := by nlinarith
      have : r = 22 := by omega
      subst this; exact Nat.not_prime_mul (by decide : 2 ≠ 1) (by decide : 11 ≠ 1) hr_pr
    · exact not_sq_strictly_between (a := 162) (x := 2 * r + 1) (by omega) (by omega)
    · exact not_sq_strictly_between (a := 585) (x := 2 * r + 1) (by omega) (by omega)
    · exact not_sq_strictly_between (a := 2110) (x := 2 * r + 1) (by omega) (by omega)
    · exact not_sq_strictly_between (a := 7610) (x := 2 * r + 1) (by omega) (by omega)
    · exact not_sq_strictly_between (a := 27440) (x := 2 * r + 1) (by omega) (by omega)
  have hpow_ge : 13 ^ 8 ≤ 13 ^ k := Nat.pow_le_pow_right (by decide) hk8
  have : 12 * 13 ^ 8 ≤ (2 * r + 1) ^ 2 + 3 := by omega
  nlinarith

/-- Leaf 4c-ii (`r₁ < r₂`, both `≡ 7 mod 12`, `r₂ ∣ (r₁² + r₁ + 1)/3`, `r₁ ∣ r₂² + r₂ + 1`):
Binary divide-and-conquer checker (recursion depth `≤ 10`, zero `maxRecDepth` risk!). -/
private def checkKRange (r m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _, _, 0 => true
  | _, lo, 1 => !((m % lo == 0) && ((9 * lo * lo + 3 * lo + 1) % r == 0))
  | fuel + 1, lo, len =>
    let half := len / 2
    checkKRange r m fuel lo half && checkKRange r m fuel (lo + half) (len - half)

private lemma checkKRange_sound {r m : ℕ} :
    ∀ fuel lo len, checkKRange r m fuel lo len = true →
      ∀ k, lo ≤ k → k < lo + len → ¬ (m % k = 0 ∧ (9 * k * k + 3 * k + 1) % r = 0)
  | 0, _, _, h, _, _, _ => by simp [checkKRange] at h
  | _ + 1, _, 0, _, _, h1, h2 => by omega
  | _ + 1, lo, 1, h, k, h1, h2 => by
    have hk : k = lo := by omega
    subst hk
    simp only [checkKRange, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    rintro ⟨ha, hb⟩
    rcases h with h | h
    · exact h ha
    · exact h hb
  | fuel + 1, lo, len + 2, h, k, h1, h2 => by
    simp only [checkKRange, Bool.and_eq_true] at h
    set half := (len + 2) / 2
    by_cases hlt : k < lo + half
    · exact checkKRange_sound fuel lo half h.1 k h1 hlt
    · exact checkKRange_sound fuel (lo + half) (len + 2 - half) h.2 k (by omega) (by omega)

private def leaf4c2Check (r : ℕ) : Bool :=
  checkKRange r ((r * r + r + 1) / 3) 12 1 (r / 3)

private lemma leaf4c2_0 : checkRange leaf4c2Check 7 12 42 = true := by decide
private lemma leaf4c2_1 : checkRange leaf4c2Check 511 12 42 = true := by decide
private lemma leaf4c2_2 : checkRange leaf4c2Check 1015 12 42 = true := by decide
private lemma leaf4c2_3 : checkRange leaf4c2Check 1519 12 42 = true := by decide

private lemma leaf4c2_r1_ge_2000 {r₁ r₂ : ℕ} (h12 : r₁ < r₂)
    (hr₁_7 : 7 ≤ r₁) (hr₁_mod : r₁ % 12 = 7)
    (hdvd1 : r₂ ∣ (r₁ ^ 2 + r₁ + 1) / 3) (hdvd2 : r₁ ∣ r₂ ^ 2 + r₂ + 1) :
    2000 ≤ r₁ := by
  by_contra hlt
  have h3dvd : 3 ∣ r₁ ^ 2 + r₁ + 1 := (three_dvd_phi3_iff r₁).mpr (by omega)
  have hm_mul : 3 * ((r₁ ^ 2 + r₁ + 1) / 3) = r₁ ^ 2 + r₁ + 1 := Nat.mul_div_cancel' h3dvd
  obtain ⟨k, hk_eq⟩ := hdvd1
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk_eq
    have : 0 < r₁ ^ 2 + r₁ + 1 := by positivity
    omega
  have hk_le : k ≤ r₁ / 3 := by
    have hmul : 3 * r₂ * k = r₁ ^ 2 + r₁ + 1 := by linarith
    have hlt_mul : 3 * r₁ * k < r₁ ^ 2 + r₁ + 1 := by nlinarith
    have h3k : 3 * k ≤ r₁ + 1 := by nlinarith
    omega
  have h9k_dvd : r₁ ∣ 9 * k * k + 3 * k + 1 := by
    have hid : 9 * k * k * (r₂ ^ 2 + r₂ + 1) =
        (r₁ ^ 2 + r₁ + 1) ^ 2 + 3 * k * (r₁ ^ 2 + r₁ + 1) + 9 * k * k := by
      have h3r2k : 3 * k * r₂ = r₁ ^ 2 + r₁ + 1 := by linarith
      nlinarith
    have hmod_id : (r₁ ^ 2 + r₁ + 1) ^ 2 + 3 * k * (r₁ ^ 2 + r₁ + 1) + 9 * k * k =
        r₁ * (r₁ ^ 3 + 2 * r₁ ^ 2 + 3 * r₁ + 2 + 3 * k * r₁ + 3 * k) + (9 * k * k + 3 * k + 1) := by
      ring
    have hdvd_lhs : r₁ ∣ 9 * k * k * (r₂ ^ 2 + r₂ + 1) := dvd_mul_of_dvd_right hdvd2 _
    rw [hid, hmod_id] at hdvd_lhs
    exact (Nat.dvd_add_right (dvd_mul_right r₁ _)).mp hdvd_lhs
  have hchk : leaf4c2Check r₁ = true := by
    set idx := (r₁ - 7) / 12
    have hsplit : idx < 42 ∨ (42 ≤ idx ∧ idx < 84) ∨ (84 ≤ idx ∧ idx < 126) ∨ (126 ≤ idx ∧ idx < 168) := by omega
    rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show r₁ = 7 + 12 * idx by omega]; exact checkRange_sound 42 leaf4c2_0 idx h
    · rw [show r₁ = 511 + 12 * (idx - 42) by omega]; exact checkRange_sound 42 leaf4c2_1 _ (by omega)
    · rw [show r₁ = 1015 + 12 * (idx - 84) by omega]; exact checkRange_sound 42 leaf4c2_2 _ (by omega)
    · rw [show r₁ = 1519 + 12 * (idx - 126) by omega]; exact checkRange_sound 42 leaf4c2_3 _ (by omega)
  have hno := checkKRange_sound 12 1 (r₁ / 3) hchk k hk1 (by omega)
  have hm_dvd_k : ((r₁ * r₁ + r₁ + 1) / 3) % k = 0 := by
    rw [← sq, hk_eq]; exact Nat.mul_mod_left r₂ k
  exact hno ⟨hm_dvd_k, Nat.mod_eq_zero_of_dvd h9k_dvd⟩

/-- Leaf 1 (`r₁ < 5000`, `r₁ % 6 = 1`, `r₁ ∉ {7, 13}`):
For `m = strip((r₁² + r₁ + 1) / 3, {7, 13})`, neither `m = 1` nor (`r₁ < m` and
`(m² + m + 1) / 3` is `{7, 13, r₁}`-smooth). -/
private def leaf1Check (r : ℕ) : Bool :=
  if r == 7 || r == 13 then true
  else
    let m0 := (r * r + r + 1) / 3
    let m1 := stripP 10 m0 7
    let m := stripP 8 m1 13
    if (m % 7 == 0) || (m % 13 == 0) then false
    else if m == 1 then false
    else if m <= r then true
    else
      let n0 := (m * m + m + 1) / 3
      let n1 := stripP 18 n0 7
      let n2 := stripP 14 n1 13
      let n3 := stripP 8 n2 r
      (n3 != 1) && (n3 % 7 != 0) && (n3 % 13 != 0) && (n3 % r != 0)

private lemma leaf1Check_0 : checkRange leaf1Check 7 6 105 = true := by decide
private lemma leaf1Check_1 : checkRange leaf1Check 637 6 105 = true := by decide
private lemma leaf1Check_2 : checkRange leaf1Check 1267 6 105 = true := by decide
private lemma leaf1Check_3 : checkRange leaf1Check 1897 6 105 = true := by decide
private lemma leaf1Check_4 : checkRange leaf1Check 2527 6 105 = true := by decide
private lemma leaf1Check_5 : checkRange leaf1Check 3157 6 105 = true := by decide
private lemma leaf1Check_6 : checkRange leaf1Check 3787 6 105 = true := by decide
private lemma leaf1Check_7 : checkRange leaf1Check 4417 6 105 = true := by decide

private lemma leaf1_r_ge_5000_single {r : ℕ} (hr7 : 7 ≤ r) (hr6 : r % 6 = 1)
    (hne7 : r ≠ 7) (hne13 : r ≠ 13)
    (hsm : ((r ^ 2 + r + 1) / 3).primeFactors ⊆ ({7, 13} : Finset ℕ)) :
    5000 ≤ r := by
  by_contra hlt
  set idx := (r - 7) / 6
  have hchk : leaf1Check r = true := by
    have hsplit : idx < 105 ∨ (105 ≤ idx ∧ idx < 210) ∨ (210 ≤ idx ∧ idx < 315) ∨
        (315 ≤ idx ∧ idx < 420) ∨ (420 ≤ idx ∧ idx < 525) ∨ (525 ≤ idx ∧ idx < 630) ∨
        (630 ≤ idx ∧ idx < 735) ∨ (735 ≤ idx ∧ idx < 840) := by omega
    rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show r = 7 + 6 * idx by omega]; exact checkRange_sound 105 leaf1Check_0 idx h
    · rw [show r = 637 + 6 * (idx - 105) by omega]; exact checkRange_sound 105 leaf1Check_1 _ (by omega)
    · rw [show r = 1267 + 6 * (idx - 210) by omega]; exact checkRange_sound 105 leaf1Check_2 _ (by omega)
    · rw [show r = 1897 + 6 * (idx - 315) by omega]; exact checkRange_sound 105 leaf1Check_3 _ (by omega)
    · rw [show r = 2527 + 6 * (idx - 420) by omega]; exact checkRange_sound 105 leaf1Check_4 _ (by omega)
    · rw [show r = 3157 + 6 * (idx - 525) by omega]; exact checkRange_sound 105 leaf1Check_5 _ (by omega)
    · rw [show r = 3787 + 6 * (idx - 630) by omega]; exact checkRange_sound 105 leaf1Check_6 _ (by omega)
    · rw [show r = 4417 + 6 * (idx - 735) by omega]; exact checkRange_sound 105 leaf1Check_7 _ (by omega)
  unfold leaf1Check at hchk
  have hcond : (r == 7 || r == 13) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hne7, hne13⟩
  rw [hcond] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set m0 := (r * r + r + 1) / 3
  set m1 := stripP 10 m0 7
  set m := stripP 8 m1 13
  have hm0_eq : m0 = (r ^ 2 + r + 1) / 3 := by dsimp only [m0]; rw [sq]
  have hm0_pos : 0 < m0 := Nat.div_pos (by nlinarith) (by decide)
  have hm_dvd : m ∣ m0 := dvd_trans (stripP_dvd 8 m1 13) (stripP_dvd 10 m0 7)
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hm0_pos
  by_cases hmod0 : ((m % 7 == 0) || (m % 13 == 0)) = true
  · rw [hmod0] at hchk; simp at hchk
  · have hnd7 : m % 7 ≠ 0 := by
      intro h; apply hmod0; simp [h]
    have hnd13 : m % 13 ≠ 0 := by
      intro h; apply hmod0; simp [h]
    have hm1_eq : m = 1 := by
      refine eq_one_of_primeFactors_empty hm_pos ?_
      ext p; simp only [notMem_empty, iff_false]; intro hp
      have hp_in : p ∈ ({7, 13} : Finset ℕ) :=
        hsm (hm0_eq ▸ primeFactors_subset_of_dvd hm0_pos.ne' hm_dvd hp)
      have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      simp only [mem_insert, mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · exact hnd7 (Nat.mod_eq_zero_of_dvd hpdvd)
      · exact hnd13 (Nat.mod_eq_zero_of_dvd hpdvd)
    rw [Bool.eq_false_iff.mpr hmod0] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, hm1_eq, beq_self_eq_true] at hchk

private lemma leaf1_r_ge_5000_pair {r₁ r₂ : ℕ} (h12 : r₁ < r₂)
    (hr₁7 : 7 ≤ r₁) (hr₁6 : r₁ % 6 = 1) (hne7 : r₁ ≠ 7) (hne13 : r₁ ≠ 13)
    (hr₂_pr : r₂.Prime)
    (hsm1 : ((r₁ ^ 2 + r₁ + 1) / 3).primeFactors ⊆ ({7, 13, r₂} : Finset ℕ))
    (hsm2 : ((r₂ ^ 2 + r₂ + 1) / 3).primeFactors ⊆ ({7, 13, r₁} : Finset ℕ)) :
    5000 ≤ r₁ := by
  by_contra hlt
  set idx := (r₁ - 7) / 6
  have hchk : leaf1Check r₁ = true := by
    have hsplit : idx < 105 ∨ (105 ≤ idx ∧ idx < 210) ∨ (210 ≤ idx ∧ idx < 315) ∨
        (315 ≤ idx ∧ idx < 420) ∨ (420 ≤ idx ∧ idx < 525) ∨ (525 ≤ idx ∧ idx < 630) ∨
        (630 ≤ idx ∧ idx < 735) ∨ (735 ≤ idx ∧ idx < 840) := by omega
    rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show r₁ = 7 + 6 * idx by omega]; exact checkRange_sound 105 leaf1Check_0 idx h
    · rw [show r₁ = 637 + 6 * (idx - 105) by omega]; exact checkRange_sound 105 leaf1Check_1 _ (by omega)
    · rw [show r₁ = 1267 + 6 * (idx - 210) by omega]; exact checkRange_sound 105 leaf1Check_2 _ (by omega)
    · rw [show r₁ = 1897 + 6 * (idx - 315) by omega]; exact checkRange_sound 105 leaf1Check_3 _ (by omega)
    · rw [show r₁ = 2527 + 6 * (idx - 420) by omega]; exact checkRange_sound 105 leaf1Check_4 _ (by omega)
    · rw [show r₁ = 3157 + 6 * (idx - 525) by omega]; exact checkRange_sound 105 leaf1Check_5 _ (by omega)
    · rw [show r₁ = 3787 + 6 * (idx - 630) by omega]; exact checkRange_sound 105 leaf1Check_6 _ (by omega)
    · rw [show r₁ = 4417 + 6 * (idx - 735) by omega]; exact checkRange_sound 105 leaf1Check_7 _ (by omega)
  unfold leaf1Check at hchk
  have hcond : (r₁ == 7 || r₁ == 13) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hne7, hne13⟩
  rw [hcond] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set m0 := (r₁ * r₁ + r₁ + 1) / 3
  set m1 := stripP 10 m0 7
  set m := stripP 8 m1 13
  have hm0_eq : m0 = (r₁ ^ 2 + r₁ + 1) / 3 := by dsimp only [m0]; rw [sq]
  have hm0_pos : 0 < m0 := Nat.div_pos (by nlinarith) (by decide)
  have hm_dvd : m ∣ m0 := dvd_trans (stripP_dvd 8 m1 13) (stripP_dvd 10 m0 7)
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hm0_pos
  have hmod0 : ((m % 7 == 0) || (m % 13 == 0)) = false := by
    cases h : ((m % 7 == 0) || (m % 13 == 0))
    · rfl
    · rw [h] at hchk; simp at hchk
  rw [hmod0] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hnd7 : m % 7 ≠ 0 := by intro h; simp [h] at hmod0
  have hnd13 : m % 13 ≠ 0 := by intro h; simp [h] at hmod0
  have hm_pf_sub : m.primeFactors ⊆ ({r₂} : Finset ℕ) := by
    intro p hp
    have hp_in : p ∈ ({7, 13, r₂} : Finset ℕ) :=
      hsm1 (hm0_eq ▸ primeFactors_subset_of_dvd hm0_pos.ne' hm_dvd hp)
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_insert, mem_singleton] at hp_in ⊢
    rcases hp_in with rfl | rfl | rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hpdvd) hnd7
    · exact absurd (Nat.mod_eq_zero_of_dvd hpdvd) hnd13
    · rfl
  have hm_pow : m = r₂ ^ m.factorization r₂ := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    rw [Finset.subset_singleton_iff] at hm_pf_sub
    rcases hm_pf_sub with hemp | hsing
    · rw [hemp, prod_empty]
      have : m.factorization r₂ = 0 :=
        Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization, hemp]; simp)
      rw [this, pow_zero]
    · rw [hsing, prod_singleton]
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    rw [hm1] at hchk; simp at hchk
  have he_pos : 1 ≤ m.factorization r₂ := by
    by_contra h0
    have : m.factorization r₂ = 0 := by omega
    rw [this, pow_zero] at hm_pow
    exact hm_ne1 hm_pow
  have he_le1 : m.factorization r₂ ≤ 1 := by
    by_contra hge2
    have hr2_sq : r₂ ^ 2 ≤ m := by
      rw [hm_pow]; exact Nat.pow_le_pow_right hr₂_pr.pos (by omega)
    have hm_le_m0 : m ≤ m0 := Nat.le_of_dvd hm0_pos hm_dvd
    have hm0_lt : m0 < r₁ ^ 2 := Nat.div_lt_of_lt_mul (by nlinarith)
    have : r₂ ^ 2 < r₁ ^ 2 := lt_of_le_of_lt (le_trans hr2_sq hm_le_m0) hm0_lt
    nlinarith
  have hm_eq_r2 : m = r₂ := by
    have : m.factorization r₂ = 1 := by omega
    rwa [this, pow_one] at hm_pow
  have hne1_b : (m == 1) = false := beq_false_of_ne hm_ne1
  rw [hne1_b] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  split_ifs at hchk with hmr
  · omega
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
  obtain ⟨⟨⟨hn3_ne1, hn3_7⟩, hn3_13⟩, hn3_r1⟩ := hchk
  set n0 := (m * m + m + 1) / 3
  set n1 := stripP 18 n0 7
  set n2 := stripP 14 n1 13
  set n3 := stripP 8 n2 r₁
  have hn0_eq : n0 = (r₂ ^ 2 + r₂ + 1) / 3 := by dsimp only [n0]; rw [hm_eq_r2, sq]
  have hn0_pos : 0 < n0 := Nat.div_pos (by rw [hm_eq_r2]; nlinarith [hr₂_pr.two_le]) (by decide)
  have hn3_dvd : n3 ∣ n0 :=
    dvd_trans (stripP_dvd 8 n2 r₁) (dvd_trans (stripP_dvd 14 n1 13) (stripP_dvd 18 n0 7))
  have hn3_pos : 0 < n3 := Nat.pos_of_dvd_of_pos hn3_dvd hn0_pos
  have hn3_pf : n3.primeFactors = ∅ := by
    ext p; simp only [notMem_empty, iff_false]; intro hp
    have hp_in : p ∈ ({7, 13, r₁} : Finset ℕ) :=
      hsm2 (hn0_eq ▸ primeFactors_subset_of_dvd hn0_pos.ne' hn3_dvd hp)
    have hpdvd : p ∣ n3 := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_insert, mem_singleton] at hp_in
    rcases hp_in with rfl | rfl | rfl
    · exact hn3_7 (Nat.mod_eq_zero_of_dvd hpdvd)
    · exact hn3_13 (Nat.mod_eq_zero_of_dvd hpdvd)
    · exact hn3_r1 (Nat.mod_eq_zero_of_dvd hpdvd)
  exact hn3_ne1 (eq_one_of_primeFactors_empty hn3_pos hn3_pf)

/-! ### Section 6 — Shared Leaf-Closing Tools & Closure of All 9 Leaves -/

/-- Core abundancy lower bound for killing small primes `q ∈ S2` by `I_min * I(q^2) > 2`. -/
private lemma LeafCtx.Imin_le_two {n : ℕ} (C : LeafCtx n) {R : Finset ℕ} (hR : R ⊆ C.S1)
    {q : ℕ} (hq : q ∈ C.S2) :
    (13 / 9 : ℝ) *
      (((C.P.p : ℝ) + 1) / (C.P.p : ℝ)) *
      ((((C.q₀ : ℝ) ^ 4 + (C.q₀ : ℝ) ^ 3 + (C.q₀ : ℝ) ^ 2 + (C.q₀ : ℝ) + 1) / (C.q₀ : ℝ) ^ 4)) *
      (∏ r ∈ R, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
      (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ 2 := by
  obtain ⟨hp_mem, hfp, hα, _, _, _, _, _⟩ := params_basic C.hn C.hodd C.P
  obtain ⟨hq_mem, hq_pr, hq2, hq_m3, _, _, hq_ne_q₀, hq_ne_p, _⟩ := C.S2_props q hq
  have h3_ne_p : (3 : ℕ) ≠ C.P.p := by have := C.P.hp4; omega
  have h3_ne_q₀ : (3 : ℕ) ≠ C.q₀ := by have := C.hq₀_mod3; omega
  have h3_ne_q : (3 : ℕ) ≠ q := by omega
  have h3_not_R : 3 ∉ R := fun h ↦ by have := (C.S1_props 3 (hR h)).2.2.2.1; omega
  have hp_not_R : C.P.p ∉ R := fun h ↦ (C.S1_props C.P.p (hR h)).2.2.2.2.2.2.2 rfl
  have hq₀_not_R : C.q₀ ∉ R := fun h ↦ (C.S1_props C.q₀ (hR h)).2.2.2.2.2.2.1 rfl
  have hq_not_R : q ∉ R := fun h ↦ by have := (C.S1_props q (hR h)).2.2.2.1; omega
  let A : Finset ℕ := insert q (insert 3 (insert C.P.p (insert C.q₀ R)))
  have hA_sub : A ⊆ n.primeFactors := by
    intro x hx
    simp only [A, mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | hxR
    · exact hq_mem
    · exact C.h3_mem
    · exact hp_mem
    · exact C.hq₀_mem
    · exact (C.S1_props x (hR hxR)).1
  have hle2 := abundancy_subset_le_two C.hn hA_sub
  have hq_ni : q ∉ insert 3 (insert C.P.p (insert C.q₀ R)) := by
    simp only [mem_insert, not_or]; exact ⟨hq_ne_q₀.symm |> fun _ ↦ h3_ne_q.symm, hq_ne_p, hq_ne_q₀, hq_not_R⟩
  have h3_ni : 3 ∉ insert C.P.p (insert C.q₀ R) := by
    simp only [mem_insert, not_or]; exact ⟨h3_ne_p, h3_ne_q₀, h3_not_R⟩
  have hp_ni : C.P.p ∉ insert C.q₀ R := by
    simp only [mem_insert, not_or]; exact ⟨C.hq₀_ne_p.symm, hp_not_R⟩
  dsimp only [A] at hle2
  rw [prod_insert hq_ni, prod_insert h3_ni, prod_insert hp_ni, prod_insert hq₀_not_R] at hle2
  -- Lower bound each factor
  have hI3 : (13 / 9 : ℝ) = (σ 1 (3 ^ n.factorization 3) : ℝ) / ((3 ^ n.factorization 3 : ℕ) : ℝ) := by
    rw [C.h3_fact, sigma_div_sq_eq (by decide)]; norm_num
  have hIp : (((C.P.p : ℝ) + 1) / (C.P.p : ℝ)) ≤
      (σ 1 (C.P.p ^ n.factorization C.P.p) : ℝ) / ((C.P.p ^ n.factorization C.P.p : ℕ) : ℝ) := by
    have h1le : 1 ≤ n.factorization C.P.p := by rw [hfp]; rcases hα with ⟨k, hk⟩; omega
    have hm := sigma_div_pow_mono C.P.hp_prime h1le
    have hσ1 : σ 1 (C.P.p ^ 1) = C.P.p + 1 := by
      rw [sigma_one_prime_pow C.P.hp_prime, sum_range_succ, sum_range_one]; ring
    rw [hσ1, pow_one] at hm
    simpa using hm
  have hIq₀ : (((C.q₀ : ℝ) ^ 4 + (C.q₀ : ℝ) ^ 3 + (C.q₀ : ℝ) ^ 2 + (C.q₀ : ℝ) + 1) / (C.q₀ : ℝ) ^ 4) ≤
      (σ 1 (C.q₀ ^ n.factorization C.q₀) : ℝ) / ((C.q₀ ^ n.factorization C.q₀ : ℕ) : ℝ) := by
    have hm := sigma_div_pow_mono C.hq₀_pr C.hq₀_exp
    have hσ4 : σ 1 (C.q₀ ^ 4) = C.q₀ ^ 4 + C.q₀ ^ 3 + C.q₀ ^ 2 + C.q₀ + 1 := by
      rw [sigma_one_prime_pow C.hq₀_pr, sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_succ, sum_range_one]; ring
    rw [hσ4] at hm
    have hcast : ((C.q₀ ^ 4 + C.q₀ ^ 3 + C.q₀ ^ 2 + C.q₀ + 1 : ℕ) : ℝ) / ((C.q₀ ^ 4 : ℕ) : ℝ) =
        ((C.q₀ : ℝ) ^ 4 + (C.q₀ : ℝ) ^ 3 + (C.q₀ : ℝ) ^ 2 + (C.q₀ : ℝ) + 1) / (C.q₀ : ℝ) ^ 4 := by
      push_cast; rfl
    rwa [hcast] at hm
  have hIR : ∏ r ∈ R, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) =
      ∏ r ∈ R, ((σ 1 (r ^ n.factorization r) : ℝ) / ((r ^ n.factorization r : ℕ) : ℝ)) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    obtain ⟨_, hr_pr, hr2, _⟩ := C.S1_props r (hR hr)
    rw [hr2, sigma_div_sq_eq hr_pr]
  have hIq : (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) =
      (σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ) := by
    rw [hq2, sigma_div_sq_eq hq_pr]
  have hR_pos : 0 ≤ ∏ r ∈ R, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) :=
    Finset.prod_nonneg fun r hr ↦
      le_trans zero_le_one (phi3_ratio_ge_one r (by have := (C.S1_props r (hR hr)).2.2.2.2.1; omega))
  have hq_pos : 0 ≤ (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
    le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q hq).2.2.2.2.1; omega))
  have hp_pos : (0 : ℝ) ≤ ((C.P.p : ℝ) + 1) / (C.P.p : ℝ) := by positivity
  have hq₀_pos : (0 : ℝ) ≤ ((C.q₀ : ℝ) ^ 4 + (C.q₀ : ℝ) ^ 3 + (C.q₀ : ℝ) ^ 2 + (C.q₀ : ℝ) + 1) / (C.q₀ : ℝ) ^ 4 := by
    positivity
  have hstep :
      (13 / 9 : ℝ) * (((C.P.p : ℝ) + 1) / (C.P.p : ℝ)) *
        ((((C.q₀ : ℝ) ^ 4 + (C.q₀ : ℝ) ^ 3 + (C.q₀ : ℝ) ^ 2 + (C.q₀ : ℝ) + 1) / (C.q₀ : ℝ) ^ 4)) *
        (∏ r ∈ R, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
        (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ)) *
        (((σ 1 (3 ^ n.factorization 3) : ℝ) / ((3 ^ n.factorization 3 : ℕ) : ℝ)) *
          (((σ 1 (C.P.p ^ n.factorization C.P.p) : ℝ) / ((C.P.p ^ n.factorization C.P.p : ℕ) : ℝ)) *
            (((σ 1 (C.q₀ ^ n.factorization C.q₀) : ℝ) / ((C.q₀ ^ n.factorization C.q₀ : ℕ) : ℝ)) *
              (∏ r ∈ R, ((σ 1 (r ^ n.factorization r) : ℝ) / ((r ^ n.factorization r : ℕ) : ℝ)))))) := by
    rw [← hI3, ← hIR, ← hIq]
    have hmul := mul_le_mul hIp hIq₀ hq₀_pos (le_trans hp_pos hIp)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 13 / 9)
    have hmul3 := mul_le_mul_of_nonneg_right hmul2 hR_pos
    have hmul4 := mul_le_mul_of_nonneg_right hmul3 hq_pos
    linarith
  exact le_trans hstep hle2

private lemma LeafCtx.not_five_mem_S2_of_seven {n : ℕ} (C : LeafCtx n) (h7 : 7 ∣ n) :
    5 ∉ C.S2 := by
  intro h5
  have h3 : 3 ∣ n := Nat.dvd_of_mem_primeFactors C.h3_mem
  have h5d : 5 ∣ n := Nat.dvd_of_mem_primeFactors (C.S2_props 5 h5).1
  have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5d
  have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7
  exact sylvester_not_dvd_105 n C.hodd C.hn h105

private lemma prod_phi3_le_pow {F : Finset ℕ} {k m : ℕ} (hm : 1 ≤ m)
    (hcard : F.card ≤ k) (hge : ∀ x ∈ F, m ≤ x) :
    ∏ x ∈ F, (((x : ℝ) ^ 2 + (x : ℝ) + 1) / (x : ℝ) ^ 2) ≤
      (((m : ℝ) ^ 2 + (m : ℝ) + 1) / (m : ℝ) ^ 2) ^ k := by
  calc
    ∏ x ∈ F, (((x : ℝ) ^ 2 + (x : ℝ) + 1) / (x : ℝ) ^ 2)
      ≤ ∏ _x ∈ F, (((m : ℝ) ^ 2 + (m : ℝ) + 1) / (m : ℝ) ^ 2) := by
        refine Finset.prod_le_prod₀
          (fun x hx ↦ le_trans zero_le_one (phi3_ratio_ge_one x (le_trans hm (hge x hx))))
          (fun x hx ↦ phi3_ratio_antitone hm (hge x hx))
    _ = (((m : ℝ) ^ 2 + (m : ℝ) + 1) / (m : ℝ) ^ 2) ^ F.card := Finset.prod_const _
    _ ≤ (((m : ℝ) ^ 2 + (m : ℝ) + 1) / (m : ℝ) ^ 2) ^ k :=
        pow_le_pow_right₀ (phi3_ratio_ge_one m hm) hcard

private lemma phi3_ge_of_dvd {q r R s : ℕ} (hdvd : r ∣ q ^ 2 + q + 1) (hR : R ≤ r)
    (hs : s ^ 2 + s + 1 < R) : s + 1 ≤ q := by
  have hle : r ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hdvd
  by_contra hlt
  have hqs : q ≤ s := by omega
  have : q ^ 2 + q + 1 ≤ s ^ 2 + s + 1 := by nlinarith
  omega

private lemma not_isSquare_between {M s : ℕ} (h1 : s ^ 2 < M) (h2 : M < (s + 1) ^ 2) :
    ¬ IsSquare M := by
  rintro ⟨k, hk⟩
  rw [← sq] at hk
  exact not_sq_strictly_between (a := s) (x := k) (by omega) (by omega)

private lemma not_phi3_between {M s : ℕ} (h1 : s ^ 2 < 4 * M - 3) (h2 : 4 * M - 3 < (s + 1) ^ 2)
    (hM1 : 1 ≤ M) : ∀ q : ℕ, q ^ 2 + q + 1 ≠ M := by
  intro q heq
  have h4 : (2 * q + 1) ^ 2 + 3 = 4 * (q ^ 2 + q + 1) := by ring
  have hsq : (2 * q + 1) ^ 2 = 4 * M - 3 := by omega
  exact not_sq_strictly_between (a := s) (x := 2 * q + 1) (by omega) (by omega)

private lemma phi3_mod_eq (q d : ℕ) :
    (q ^ 2 + q + 1) % d = ((q % d) * (q % d) + (q % d) + 1) % d := by
  have h : q ^ 2 + q + 1 ≡ (q % d) * (q % d) + (q % d) + 1 [MOD d] := by
    rw [sq]
    exact (((Nat.mod_modEq q d).symm.mul (Nat.mod_modEq q d).symm).add
      (Nat.mod_modEq q d).symm).add_right 1
  exact h

private lemma not_smooth_two_of_strip {m a b k₁ k₂ : ℕ} (hm : 0 < m)
    (hsm : m.primeFactors ⊆ ({a, b} : Finset ℕ))
    (hne1 : stripP k₂ (stripP k₁ m a) b ≠ 1)
    (ha : stripP k₂ (stripP k₁ m a) b % a ≠ 0)
    (hb : stripP k₂ (stripP k₁ m a) b % b ≠ 0) : False := by
  set d := stripP k₂ (stripP k₁ m a) b
  have hd_dvd : d ∣ m := dvd_trans (stripP_dvd k₂ _ b) (stripP_dvd k₁ m a)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm
  have hpf : d.primeFactors = ∅ := by
    ext p; simp only [notMem_empty, iff_false]; intro hp
    have hin : p ∈ ({a, b} : Finset ℕ) := hsm (primeFactors_subset_of_dvd hm.ne' hd_dvd hp)
    have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_insert, mem_singleton] at hin
    rcases hin with rfl | rfl
    · exact ha (Nat.mod_eq_zero_of_dvd hpdvd)
    · exact hb (Nat.mod_eq_zero_of_dvd hpdvd)
  exact hne1 (eq_one_of_primeFactors_empty hd_pos hpf)

private lemma not_smooth_three_of_strip {m a b c k₁ k₂ k₃ : ℕ} (hm : 0 < m)
    (hsm : m.primeFactors ⊆ ({a, b, c} : Finset ℕ))
    (hne1 : stripP k₃ (stripP k₂ (stripP k₁ m a) b) c ≠ 1)
    (ha : stripP k₃ (stripP k₂ (stripP k₁ m a) b) c % a ≠ 0)
    (hb : stripP k₃ (stripP k₂ (stripP k₁ m a) b) c % b ≠ 0)
    (hc : stripP k₃ (stripP k₂ (stripP k₁ m a) b) c % c ≠ 0) : False := by
  set d := stripP k₃ (stripP k₂ (stripP k₁ m a) b) c
  have hd_dvd : d ∣ m := dvd_trans (stripP_dvd k₃ _ c) (dvd_trans (stripP_dvd k₂ _ b) (stripP_dvd k₁ m a))
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm
  have hpf : d.primeFactors = ∅ := by
    ext p; simp only [notMem_empty, iff_false]; intro hp
    have hin : p ∈ ({a, b, c} : Finset ℕ) := hsm (primeFactors_subset_of_dvd hm.ne' hd_dvd hp)
    have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_insert, mem_singleton] at hin
    rcases hin with rfl | rfl | rfl
    · exact ha (Nat.mod_eq_zero_of_dvd hpdvd)
    · exact hb (Nat.mod_eq_zero_of_dvd hpdvd)
    · exact hc (Nat.mod_eq_zero_of_dvd hpdvd)
  exact hne1 (eq_one_of_primeFactors_empty hd_pos hpf)

private lemma prod_union_le_mul_of_one_le {A B : Finset ℕ} {f : ℕ → ℝ}
    (hA : ∀ x ∈ A, 1 ≤ f x) (hB : ∀ x ∈ B, 1 ≤ f x) :
    ∏ x ∈ A ∪ B, f x ≤ (∏ x ∈ A, f x) * (∏ x ∈ B, f x) := by
  have h1 : ∏ x ∈ A ∪ B, f x = (∏ x ∈ A, f x) * (∏ x ∈ B \ A, f x) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  rw [h1]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset
      (fun x hx ↦ le_trans zero_le_one (hB x (mem_sdiff.mp hx).1))
      (fun x hx _ ↦ hB x hx))
    (Finset.prod_nonneg fun x hx ↦ le_trans zero_le_one (hA x hx))

private lemma sigma_div_pow_lt_of_eq {q k : ℕ} (hq : q.Prime) (a : ℕ) (hk : q = k) :
    (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ) < (k : ℝ) / ((k : ℝ) - 1) := by
  simpa [hk] using sigma_div_pow_lt hq a

private lemma not_phi3_of_eq_val {M a : ℕ} (heq : a ^ 2 + a + 1 = M) {q : ℕ} (hne : q ≠ a) :
    q ^ 2 + q + 1 ≠ M := by
  intro h
  exact hne (phi3_inj (h.trans heq.symm))

private lemma primeFactors_pow_mul_subset {M a b i j : ℕ} (hM : M = a ^ i * b ^ j)
    (ha : a.Prime) (hb : b.Prime) : M.primeFactors ⊆ ({a, b} : Finset ℕ) := by
  intro p hp
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ a ^ i * b ^ j := hM ▸ Nat.dvd_of_mem_primeFactors hp
  simp only [mem_insert, mem_singleton]
  rcases hp_pr.dvd_mul.mp hdvd with h1 | h2
  · left; exact (Nat.prime_dvd_prime_iff_eq hp_pr ha).mp (hp_pr.dvd_of_dvd_pow h1)
  · right; exact (Nat.prime_dvd_prime_iff_eq hp_pr hb).mp (hp_pr.dvd_of_dvd_pow h2)

private lemma primeFactors_pow_subset {M a i : ℕ} (hM : M = a ^ i) (ha : a.Prime) :
    M.primeFactors ⊆ ({a} : Finset ℕ) := by
  intro p hp
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ a ^ i := hM ▸ Nat.dvd_of_mem_primeFactors hp
  simp only [mem_singleton]
  exact (Nat.prime_dvd_prime_iff_eq hp_pr ha).mp (hp_pr.dvd_of_dvd_pow hdvd)

/-- Small primes `≡ 1 (mod 12)` other than `13`. -/
private lemma prime_mod12_eq1_skip13 {r : ℕ} (hr : r.Prime) (hr12 : r % 12 = 1) (hne13 : r ≠ 13) :
    r ∈ ({37, 61, 73} : Finset ℕ) ∨ 73 ≤ r := by
  by_cases hge : 73 ≤ r
  · exact Or.inr hge
  · left
    have hcases : r = 1 ∨ r = 25 ∨ r = 37 ∨ r = 49 ∨ r = 61 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact absurd hr (by decide)
    · exact absurd hr (Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 5 ≠ 1))
    · decide
    · exact absurd hr (Nat.not_prime_mul (by decide : 7 ≠ 1) (by decide : 7 ≠ 1))
    · decide

/-- Small primes `≡ 1 (mod 12)` other than `13` and `61`. -/
private lemma prime_mod12_eq1_skip13_61 {r : ℕ} (hr : r.Prime) (hr12 : r % 12 = 1)
    (hne13 : r ≠ 13) (hne61 : r ≠ 61) : r = 37 ∨ 73 ≤ r := by
  rcases prime_mod12_eq1_skip13 hr hr12 hne13 with hin | hge
  · simp only [mem_insert, mem_singleton] at hin
    rcases hin with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd rfl hne61
    · exact Or.inr le_rfl
  · exact Or.inr hge

/-- Mod-4 filter on `S2`: if every prime in `Qbase ∪ S1` is `≡ 1 (mod 4)`, then every `q ∈ S2`
lies in `{47, 59, 71, 131}` or is `≥ 131`. -/
private lemma LeafCtx.S2_mod4_filter {n : ℕ} (C : LeafCtx n)
    (hall4 : ∀ r ∈ C.Qbase ∪ C.S1, r % 4 = 1) {q : ℕ} (hq : q ∈ C.S2) :
    q ∈ ({47, 59, 71, 131} : Finset ℕ) ∨ 131 ≤ q := by
  by_cases hge : 131 ≤ q
  · exact Or.inr hge
  · left
    obtain ⟨_, hq_pr, _, hq3, hq5, hq6, _, _, _⟩ := C.S2_props q hq
    have hno_mod3 : ∀ t : ℕ, t.Prime → t % 4 = 3 → ¬ t ∣ q ^ 2 + q + 1 := by
      intro t ht ht4 hdvd
      have ht_pf : t ∈ (q ^ 2 + q + 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨ht, hdvd, by positivity⟩
      have := hall4 t (C.S2_smooth hq ht_pf)
      omega
    have hq4 : q % 4 = 3 := by
      have hrem : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases hrem with h1 | h3
      · exfalso
        set k := q / 4
        have hq_eq : q = 4 * k + 1 := by omega
        have hm4 : (q ^ 2 + q + 1) % 4 = 3 := by
          have : q ^ 2 + q + 1 = 4 * (4 * k ^ 2 + 3 * k) + 3 := by rw [hq_eq]; ring
          omega
        obtain ⟨t, ht_pf, ht4⟩ := exists_prime_mod4_eq3_of_mod4_eq3 hm4
        exact hno_mod3 t (Nat.prime_of_mem_primeFactors ht_pf) ht4 (Nat.dvd_of_mem_primeFactors ht_pf)
      · exact h3
    have hcases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 ∨ q = 59 ∨ q = 71 ∨
        q = 83 ∨ q = 95 ∨ q = 107 ∨ q = 119 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide : 7 ∣ 11 ^ 2 + 11 + 1) (hno_mod3 7 (by decide) rfl)
    · exact absurd (by decide : 7 ∣ 23 ^ 2 + 23 + 1) (hno_mod3 7 (by decide) rfl)
    · exact absurd hq_pr (Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 7 ≠ 1))
    · decide
    · decide
    · decide
    · exact absurd (by decide : 19 ∣ 83 ^ 2 + 83 + 1) (hno_mod3 19 (by decide) rfl)
    · exact absurd hq_pr (Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 19 ≠ 1))
    · exact absurd (by decide : 7 ∣ 107 ^ 2 + 107 + 1) (hno_mod3 7 (by decide) rfl)
    · exact absurd hq_pr (Nat.not_prime_mul (by decide : 7 ≠ 1) (by decide : 17 ≠ 1))

/-- Helper: positive values of the 4 product terms in `abundancy_split`. -/
private lemma LeafCtx.pos_factors {n : ℕ} (C : LeafCtx n) :
    (0 : ℝ) < (σ 1 (C.q₀ ^ n.factorization C.q₀) : ℝ) / ((C.q₀ ^ n.factorization C.q₀ : ℕ) : ℝ) ∧
    (0 : ℝ) < ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ∧
    (0 : ℝ) < ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ∧
    (0 : ℝ) < ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) := by
  refine ⟨lt_of_lt_of_le zero_lt_one (sigma_div_pow_ge_one C.hq₀_pr _), ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun r hr ↦
      lt_of_lt_of_le zero_lt_one (phi3_ratio_ge_one r (by have := (C.S1_props r hr).2.2.2.2.1; omega))
  · exact Finset.prod_pos fun q hq ↦
      lt_of_lt_of_le zero_lt_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
  · exact Finset.prod_pos fun q hq ↦
      lt_of_lt_of_le zero_lt_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega))

/-- Concrete 2-prime smooth Euler bound with arbitrary finite excluded set `E`. -/
private lemma LeafCtx.S2base_two_prime_concrete {n a b : ℕ} (C : LeafCtx n)
    (hQ : C.Qbase = {a, b}) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (E : Finset ℕ) (hE_pos : ∀ M ∈ E, 0 < M)
    (hE_sm : ∀ M ∈ E, M.primeFactors ⊆ ({a, b} : Finset ℕ))
    (hE_nsq : ∀ M ∈ E, ¬ IsSquare M)
    (hdisj : ∀ q ∈ C.S2base, q ^ 2 + q + 1 ∉ E)
    {sa_hi sb_hi sum_h_lo : ℝ}
    (hsa_le : (Real.sqrt (a : ℝ))⁻¹ ≤ sa_hi) (hsa_lt1 : sa_hi < 1)
    (hsb_le : (Real.sqrt (b : ℝ))⁻¹ ≤ sb_hi) (hsb_lt1 : sb_hi < 1)
    (hsum_h : sum_h_lo ≤ ∑ M ∈ E, (Real.sqrt (M : ℝ))⁻¹)
    {B : ℝ} (hB1 : B < 1)
    (hnum :
      ((sa_hi + sb_hi + sa_hi * sb_hi) / ((1 - sa_hi ^ 2) * (1 - sb_hi ^ 2)) - sum_h_lo) +
      (29 / 25 : ℝ) *
        (((a : ℝ)⁻¹ + (b : ℝ)⁻¹ + (a : ℝ)⁻¹ * (b : ℝ)⁻¹) /
            ((1 - (a : ℝ)⁻¹ ^ 2) * (1 - (b : ℝ)⁻¹ ^ 2)) - ∑ M ∈ E, (M : ℝ)⁻¹) ≤ B) :
    ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - B)⁻¹ := by
  have hQ_pr : ∀ r ∈ ({a, b} : Finset ℕ), r.Prime := by
    intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
  have hS5 : ∀ q ∈ C.S2base, 5 ≤ q := fun q hq ↦ (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
  have hS_sm : ∀ q ∈ C.S2base, (q ^ 2 + q + 1).primeFactors ⊆ ({a, b} : Finset ℕ) := by
    intro q hq; rw [← hQ]; exact (mem_filter.mp hq).2
  have hub := prod_phi3_div_sq_le_exp_euler {a, b} hQ_pr C.S2base E hS5 hS_sm hE_pos hE_sm hE_nsq hdisj
  simp only [prod_pair hab] at hub
  have hsa0 : (0 : ℝ) < (Real.sqrt (a : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha.pos))
  have hsb0 : (0 : ℝ) < (Real.sqrt (b : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb.pos))
  have hia0 : (0 : ℝ) < (a : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr ha.pos)
  have hib0 : (0 : ℝ) < (b : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hb.pos)
  have hsa1 : (Real.sqrt (a : ℝ))⁻¹ < 1 := lt_of_le_of_lt hsa_le hsa_lt1
  have hsb1 : (Real.sqrt (b : ℝ))⁻¹ < 1 := lt_of_le_of_lt hsb_le hsb_lt1
  have hia1 : (a : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.two_le
    linarith
  have hib1 : (b : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.two_le
    linarith
  have hsa_sq : (Real.sqrt (a : ℝ))⁻¹ ^ 2 = (a : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
  have hsb_sq : (Real.sqrt (b : ℝ))⁻¹ ^ 2 = (b : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg b)]
  have hA : (1 - (Real.sqrt (a : ℝ))⁻¹)⁻¹ * (1 - (Real.sqrt (b : ℝ))⁻¹)⁻¹ - (1 - (a : ℝ)⁻¹)⁻¹ * (1 - (b : ℝ)⁻¹)⁻¹ =
      ((Real.sqrt (a : ℝ))⁻¹ + (Real.sqrt (b : ℝ))⁻¹ + (Real.sqrt (a : ℝ))⁻¹ * (Real.sqrt (b : ℝ))⁻¹) /
        ((1 - (Real.sqrt (a : ℝ))⁻¹ ^ 2) * (1 - (Real.sqrt (b : ℝ))⁻¹ ^ 2)) := by
    rw [← hsa_sq, ← hsb_sq]; exact euler_two_no_excl hsa0 hsa1 hsb0 hsb1
  have hB : (1 - (a : ℝ)⁻¹)⁻¹ * (1 - (b : ℝ)⁻¹)⁻¹ - (1 - (a : ℝ)⁻¹ ^ 2)⁻¹ * (1 - (b : ℝ)⁻¹ ^ 2)⁻¹ =
      ((a : ℝ)⁻¹ + (b : ℝ)⁻¹ + (a : ℝ)⁻¹ * (b : ℝ)⁻¹) /
        ((1 - (a : ℝ)⁻¹ ^ 2) * (1 - (b : ℝ)⁻¹ ^ 2)) :=
    euler_two_no_excl hia0 hia1 hib0 hib1
  have hmono := euler_two_no_excl_mono hsa0 hsa_le hsa_lt1 hsb0 hsb_le hsb_lt1
  refine le_trans hub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_one_sub hB1))
  rw [hA, hB]
  linarith

/-- Concrete 1-prime smooth Euler bound with arbitrary finite excluded set `E`. -/
private lemma LeafCtx.S2base_one_prime_concrete {n a : ℕ} (C : LeafCtx n)
    (hQ : C.Qbase = {a}) (ha : a.Prime)
    (E : Finset ℕ) (hE_pos : ∀ M ∈ E, 0 < M)
    (hE_sm : ∀ M ∈ E, M.primeFactors ⊆ ({a} : Finset ℕ))
    (hE_nsq : ∀ M ∈ E, ¬ IsSquare M)
    (hdisj : ∀ q ∈ C.S2base, q ^ 2 + q + 1 ∉ E)
    {sa_hi sum_h_lo : ℝ}
    (hsa_le : (Real.sqrt (a : ℝ))⁻¹ ≤ sa_hi) (hsa_lt1 : sa_hi < 1)
    (hsum_h : sum_h_lo ≤ ∑ M ∈ E, (Real.sqrt (M : ℝ))⁻¹)
    {B : ℝ} (hB1 : B < 1)
    (hnum :
      (sa_hi / (1 - sa_hi ^ 2) - sum_h_lo) +
      (29 / 25 : ℝ) * ((a : ℝ)⁻¹ / (1 - (a : ℝ)⁻¹ ^ 2) - ∑ M ∈ E, (M : ℝ)⁻¹) ≤ B) :
    ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - B)⁻¹ := by
  have hQ_pr : ∀ r ∈ ({a} : Finset ℕ), r.Prime := by
    intro r hr; simp only [mem_singleton] at hr; rwa [hr]
  have hS5 : ∀ q ∈ C.S2base, 5 ≤ q := fun q hq ↦ (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
  have hS_sm : ∀ q ∈ C.S2base, (q ^ 2 + q + 1).primeFactors ⊆ ({a} : Finset ℕ) := by
    intro q hq; rw [← hQ]; exact (mem_filter.mp hq).2
  have hub := prod_phi3_div_sq_le_exp_euler {a} hQ_pr C.S2base E hS5 hS_sm hE_pos hE_sm hE_nsq hdisj
  simp only [prod_singleton] at hub
  have hsa0 : (0 : ℝ) < (Real.sqrt (a : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha.pos))
  have hia0 : (0 : ℝ) < (a : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr ha.pos)
  have hsa1 : (Real.sqrt (a : ℝ))⁻¹ < 1 := lt_of_le_of_lt hsa_le hsa_lt1
  have hia1 : (a : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.two_le
    linarith
  have hsa_sq : (Real.sqrt (a : ℝ))⁻¹ ^ 2 = (a : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
  have hA : (1 - (Real.sqrt (a : ℝ))⁻¹)⁻¹ - (1 - (a : ℝ)⁻¹)⁻¹ =
      (Real.sqrt (a : ℝ))⁻¹ / (1 - (Real.sqrt (a : ℝ))⁻¹ ^ 2) := by
    rw [← hsa_sq]; exact euler_one_no_excl hsa0 hsa1
  have hB : (1 - (a : ℝ)⁻¹)⁻¹ - (1 - (a : ℝ)⁻¹ ^ 2)⁻¹ = (a : ℝ)⁻¹ / (1 - (a : ℝ)⁻¹ ^ 2) :=
    euler_one_no_excl hia0 hia1
  have hmono := euler_one_no_excl_mono hsa0 hsa_le hsa_lt1
  refine le_trans hub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_one_sub hB1))
  rw [hA, hB]
  linarith

/-! ### Closure of Leaf 6 (`S1 = {13, 31}, p = 61, q₀ = 331`) -/

private lemma close_leaf6 {n : ℕ} (C : LeafCtx n)
    (hS1 : C.S1 = {13, 31}) (hp : C.P.p = 61) (hq₀ : C.q₀ = 331) : False := by
  have h5_not : 5 ∉ C.S2 := fun h5 ↦ by
    have h := C.Imin_le_two (R := {13, 31}) (by rw [hS1]) h5
    rw [hp, hq₀, prod_pair (by decide : (13 : ℕ) ≠ 31)] at h
    norm_num at h
  -- Budget: `13 ∣ σ(3^2)` ⇒ `|H(13)| ≤ 1`; `31 ∣ σ(61^α)` ⇒ `|H(31)| ≤ 1`
  have h13_S1 : 13 ∈ C.S1 := by rw [hS1]; decide
  have h31_S1 : 31 ∈ C.S1 := by rw [hS1]; decide
  have h3_notS2 : 3 ∉ C.S2 := fun h ↦ by have := (C.S2_props 3 h).2.2.2.1; omega
  have hp_notS2 : C.P.p ∉ C.S2 := fun h ↦ (C.S2_props C.P.p h).2.2.2.2.2.2.2.1 rfl
  have hH13 : (C.H 13).card ≤ 1 := by
    refine C.H_card_le_one h13_S1 C.h3_mem h3_notS2 ?_
    rw [C.h3_fact, sigma_one_prime_pow (by decide : Nat.Prime 3)]
    decide
  have hH31 : (C.H 31).card ≤ 1 := by
    obtain ⟨hp_mem, hfp, hα, _⟩ := params_basic C.hn C.hodd C.P
    refine C.H_card_le_one h31_S1 hp_mem hp_notS2 ?_
    rw [hfp]
    exact dvd_trans (by omega : 31 ∣ C.P.p + 1) (one_add_dvd_sigma_one_prime_pow_of_odd C.P.hp_prime hα)
  have hq13_ge : ∀ q ∈ C.H 13, 29 ≤ q := by
    intro q hq
    obtain ⟨hqS2, hdvd⟩ := mem_filter.mp hq
    obtain ⟨_, _, _, _, hq5, hq6, _, _, _⟩ := C.S2_props q hqS2
    by_contra hlt
    have hcases : q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact h5_not hqS2
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
  have hq31_ge : ∀ q ∈ C.H 31, 149 ≤ q := by
    intro q hq
    obtain ⟨hqS2, hdvd⟩ := mem_filter.mp hq
    obtain ⟨_, hq_pr, _, _, hq5, hq6, _, _, _⟩ := C.S2_props q hqS2
    by_contra hlt
    have hmod : (q ^ 2 + q + 1) % 31 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hq_mod31 : q % 31 = 5 ∨ q % 31 = 25 := by
      set r := q % 31
      have hrm : (r * r + r + 1) % 31 = 0 := by
        rw [← phi3_mod_eq q 31]; exact hmod
      have hrlt : r < 31 := Nat.mod_lt q (by decide)
      interval_cases r <;> omega
    have hcases : q = 5 ∨ q = 25 ∨ q = 36 ∨ q = 56 ∨ q = 67 ∨ q = 87 ∨ q = 98 ∨ q = 118 ∨ q = 129 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5_not hqS2
    · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 5 ≠ 1) hq_pr
    all_goals omega
  -- Bound `∏_{q ∈ S2hit} ≤ phi3(29) * phi3(149)`
  have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      (((29 : ℝ) ^ 2 + 29 + 1) / 29 ^ 2) * (((149 : ℝ) ^ 2 + 149 + 1) / 149 ^ 2) := by
    have hsub : C.S2hit ⊆ C.H 13 ∪ C.H 31 := by
      have h := C.S2hit_subset_biUnion
      rw [hS1, Finset.biUnion_insert, Finset.singleton_biUnion] at h; exact h
    calc
      ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
        ≤ ∏ q ∈ C.H 13 ∪ C.H 31, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub
            (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
            (fun q hq _ ↦ by
              have hqS2 : q ∈ C.S2 := by
                rcases mem_union.mp hq with h | h <;> exact (mem_filter.mp h).1
              exact phi3_ratio_ge_one q (by have := (C.S2_props q hqS2).2.2.2.2.1; omega))
      _ ≤ (∏ q ∈ C.H 13, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) *
          (∏ q ∈ C.H 31, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) :=
          prod_union_le_mul_of_one_le
            (fun q hq ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
            (fun q hq ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
      _ ≤ (((29 : ℝ) ^ 2 + 29 + 1) / 29 ^ 2) ^ 1 * (((149 : ℝ) ^ 2 + 149 + 1) / 149 ^ 2) ^ 1 :=
          mul_le_mul (prod_phi3_le_pow (by decide) hH13 hq13_ge)
            (prod_phi3_le_pow (by decide) hH31 hq31_ge)
            (Finset.prod_nonneg fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega)))
            (by positivity)
      _ = _ := by ring
  -- Bound `S2base` with `Qbase = {61, 331}` and `E = {61, 331}`
  have hQ : C.Qbase = {61, 331} := by
    dsimp only [LeafCtx.Qbase]; rw [hp, hq₀]; simp [pair_comm]
  have hS2base_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (12 / 1000 : ℝ))⁻¹ := by
    refine C.S2base_two_prime_concrete hQ (by decide) prime_331 (by decide) {61, 331}
      (by intro M hM; simp only [mem_insert, mem_singleton] at hM; rcases hM with rfl | rfl <;> decide)
      (by
        intro M hM; simp only [mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl
        · exact primeFactors_pow_mul_subset (a := 61) (b := 331) (i := 1) (j := 0) (by norm_num) (by decide) prime_331
        · exact primeFactors_pow_mul_subset (a := 61) (b := 331) (i := 0) (j := 1) (by norm_num) (by decide) prime_331)
      (by
        intro M hM; simp only [mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl
        · exact not_isSquare_between (s := 7) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 18) (by norm_num) (by norm_num))
      (by
        intro q hq hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · exact not_phi3_between (M := 61) (s := 15) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 331) (s := 36) (by norm_num) (by norm_num) (by decide) q h)
      (sa_hi := 1000 / 7810) (inv_sqrt_le_of_ge le_rfl (a := 7810 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sb_hi := 1000 / 18193) (inv_sqrt_le_of_ge le_rfl (a := 18193 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sum_h_lo := (1000 / 7811 : ℝ) + 1000 / 18194) (by
        rw [sum_pair (by decide : (61 : ℕ) ≠ 331)]
        have h1 := le_inv_sqrt_of_le_sq (M := 61) (by decide) (b := 7811 / 1000) (by norm_num) (by norm_num)
        have h2 := le_inv_sqrt_of_le_sq (M := 331) (by decide) (b := 18194 / 1000) (by norm_num) (by norm_num)
        linarith [show ((7811 / 1000 : ℝ))⁻¹ = 1000 / 7811 by norm_num,
                  show ((18194 / 1000 : ℝ))⁻¹ = 1000 / 18194 by norm_num])
      (B := 12 / 1000) (by norm_num) (by rw [sum_pair (by decide : (61 : ℕ) ≠ 331)]; norm_num)
  have ⟨hxq, hx1, hx2, hx3⟩ := C.pos_factors
  have hS1_val : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤ (183 / 169 : ℝ) * (993 / 961) := by
    rw [hS1, prod_pair (by decide : (13 : ℕ) ≠ 31)]; norm_num
  exact abundancy_six_contradiction C.abundancy_split
    (sigma_div_pow_lt_of_eq C.P.hp_prime _ hp)
    (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
    hS1_val hS2base_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### Closure of Leaf 8 (`S1 = {13, 61}, q₀ = 97, p % 3 = 1`) -/

private lemma close_leaf8 {n : ℕ} (C : LeafCtx n)
    (hS1 : C.S1 = {13, 61}) (hq₀ : C.q₀ = 97) (hp3 : C.P.p % 3 = 1) : False := by
  have hp12 : C.P.p % 12 = 1 := by have := C.P.hp4; omega
  have hp_ne13 : C.P.p ≠ 13 := fun h ↦ (C.S1_props 13 (by rw [hS1]; decide)).2.2.2.2.2.2.2 h.symm
  have hp_ne61 : C.P.p ≠ 61 := fun h ↦ (C.S1_props 61 (by rw [hS1]; decide)).2.2.2.2.2.2.2 h.symm
  have hp37 : 37 ≤ C.P.p := by
    rcases prime_mod12_eq1_skip13_61 C.P.hp_prime hp12 hp_ne13 hp_ne61 with h | h <;> omega
  -- `13` has budget 0 (`13 ∣ σ(3^2)` and `13 ∣ σ(61^2)`); `61` has budget 1 (`61 ∣ σ(13^2)`)
  have h13_S1 : 13 ∈ C.S1 := by rw [hS1]; decide
  have h61_S1 : 61 ∈ C.S1 := by rw [hS1]; decide
  have h3_notS2 : 3 ∉ C.S2 := fun h ↦ by have := (C.S2_props 3 h).2.2.2.1; omega
  have h13_notS2 : 13 ∉ C.S2 := fun h ↦ by have := (C.S2_props 13 h).2.2.2.1; omega
  have h61_notS2 : 61 ∉ C.S2 := fun h ↦ by have := (C.S2_props 61 h).2.2.2.1; omega
  have hH13 : C.H 13 = ∅ := by
    refine C.H_card_eq_zero h13_S1 (by decide : (3 : ℕ) ≠ 61) C.h3_mem (C.S1_props 61 h61_S1).1
      h3_notS2 h61_notS2 ?_ ?_
    · rw [C.h3_fact, sigma_one_prime_pow (by decide : Nat.Prime 3)]; decide
    · rw [(C.S1_props 61 h61_S1).2.2.1, sigma_one_prime_pow (by decide : Nat.Prime 61)]; decide
  have hH61 : (C.H 61).card ≤ 1 := by
    refine C.H_card_le_one h61_S1 (C.S1_props 13 h13_S1).1 h13_notS2 ?_
    rw [(C.S1_props 13 h13_S1).2.2.1, sigma_one_prime_pow (by decide : Nat.Prime 13)]; decide
  -- All primes in `Qbase ∪ S1` are `≡ 1 (mod 4)`, so every `q ∈ H 61` has `47 ≤ q`!
  have hall4 : ∀ r ∈ C.Qbase ∪ C.S1, r % 4 = 1 := by
    intro r hr
    rcases mem_union.mp hr with hqb | hs1
    · dsimp only [LeafCtx.Qbase] at hqb; simp only [hp3, ↓reduceIte, hq₀] at hqb
      simp only [mem_insert, mem_singleton] at hqb
      rcases hqb with rfl | rfl
      · rfl
      · exact C.P.hp4
    · rw [hS1] at hs1; simp only [mem_insert, mem_singleton] at hs1
      rcases hs1 with rfl | rfl <;> rfl
  have hq61_ge : ∀ q ∈ C.H 61, 47 ≤ q := fun q hq ↦ by
    rcases C.S2_mod4_filter hall4 (mem_filter.mp hq).1 with hin | hge
    · simp only [mem_insert, mem_singleton] at hin; omega
    · omega
  have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      (((47 : ℝ) ^ 2 + 47 + 1) / 47 ^ 2) := by
    have hsub : C.S2hit ⊆ C.H 61 := by
      have h := C.S2hit_subset_biUnion
      rw [hS1, Finset.biUnion_insert, Finset.singleton_biUnion, hH13, empty_union] at h; exact h
    calc
      ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
        ≤ ∏ q ∈ C.H 61, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub
            (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
            (fun q hq _ ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
      _ ≤ (((47 : ℝ) ^ 2 + 47 + 1) / 47 ^ 2) ^ 1 := prod_phi3_le_pow (by decide) hH61 hq61_ge
      _ = _ := by ring
  have hS1_val : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤ (183 / 169 : ℝ) * (3783 / 3721) := by
    rw [hS1, prod_pair (by decide : (13 : ℕ) ≠ 61)]; norm_num
  have hQ : C.Qbase = {97, C.P.p} := by dsimp only [LeafCtx.Qbase]; simp only [hp3, ↓reduceIte, hq₀]
  have hS5 : ∀ q ∈ C.S2base, 5 ≤ q := fun q hq ↦ (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
  have hS_sm : ∀ q ∈ C.S2base, (q ^ 2 + q + 1).primeFactors ⊆ ({97, C.P.p} : Finset ℕ) := by
    intro q hq; rw [← hQ]; exact (mem_filter.mp hq).2
  have h97_ne_p : (97 : ℕ) ≠ C.P.p := by rw [← hq₀]; exact C.hq₀_ne_p
  have hno97 : ∀ q ∈ C.S2base, q ^ 2 + q + 1 ≠ 97 := fun q _ ↦
    not_phi3_between (M := 97) (s := 19) (by norm_num) (by norm_num) (by decide) q
  have ⟨hxq, hx1, hx2, hx3⟩ := C.pos_factors
  have hs97_0 : (0 : ℝ) < (Real.sqrt (97 : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hsp_0 : (0 : ℝ) < (Real.sqrt (C.P.p : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr C.P.hp_prime.pos))
  have hi97_0 : (0 : ℝ) < (97 : ℝ)⁻¹ := by norm_num
  have hip_0 : (0 : ℝ) < (C.P.p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr C.P.hp_prime.pos)
  have hs97_le : (Real.sqrt (97 : ℝ))⁻¹ ≤ (1000 / 9848 : ℝ) :=
    inv_sqrt_le_of_ge le_rfl (a := 9848 / 1000) (by norm_num) (by norm_num) (by norm_num)
  by_cases hp_in : ∃ q ∈ C.S2base, q ^ 2 + q + 1 = C.P.p
  · obtain ⟨q0, hq0, hq0_eq⟩ := hp_in
    have hq0S2 := (mem_filter.mp hq0).1
    have ⟨_, hp3541⟩ := euler_prime_in_Q1_ge_3541 C.P.hp_prime C.P.hp4
      (C.S2_props q0 hq0S2).2.1 (C.S2_props q0 hq0S2).2.2.2.2.1 (C.S2_props q0 hq0S2).2.2.2.1 hq0_eq.symm
    have hub := (prod_phi3_two_prime_euler_bound (by decide : Nat.Prime 97) C.P.hp_prime h97_ne_p hS5 hS_sm).2.1 hno97
    have hsp_le : (Real.sqrt (C.P.p : ℝ))⁻¹ ≤ (10 / 595 : ℝ) :=
      inv_sqrt_le_of_ge hp3541 (a := 595 / 10) (by norm_num) (by norm_num) (by norm_num)
    have hip_le : (C.P.p : ℝ)⁻¹ ≤ (1 / 3541 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp3541)
    have hm1 := euler_two_excl_left_mono hs97_0 hs97_le (by norm_num) hsp_0 hsp_le (by norm_num)
    have hm2 := euler_two_excl_left_mono hi97_0 le_rfl (by norm_num) hip_0 hip_le (by norm_num)
    have hS2b_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (3 / 100 : ℝ))⁻¹ := by
      refine le_trans hub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_one_sub (by norm_num)))
      have hnum : ((1000 / 9848 : ℝ) ^ 3 / (1 - (1000 / 9848 : ℝ) ^ 2) +
          (10 / 595 : ℝ) / (1 - 1000 / 9848) +
          (10 / 595 : ℝ) ^ 2 * ((1000 / 9848 : ℝ) + 10 / 595 + (1000 / 9848) * (10 / 595)) /
            ((1 - (1000 / 9848 : ℝ) ^ 2) * (1 - (10 / 595 : ℝ) ^ 2))) +
        (29 / 25 : ℝ) * ((97 : ℝ)⁻¹ ^ 3 / (1 - (97 : ℝ)⁻¹ ^ 2) +
          (1 / 3541 : ℝ) / (1 - (97 : ℝ)⁻¹) +
          (1 / 3541 : ℝ) ^ 2 * ((97 : ℝ)⁻¹ + 1 / 3541 + (97 : ℝ)⁻¹ * (1 / 3541)) /
            ((1 - (97 : ℝ)⁻¹ ^ 2) * (1 - (1 / 3541 : ℝ) ^ 2))) ≤ 3 / 100 := by norm_num
      linarith
    exact abundancy_six_contradiction C.abundancy_split
      (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 3541) (b := C.P.p) (by decide) hp3541; norm_num at this; exact this))
      (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
      hS1_val hS2b_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · push Not at hp_in
    have hub := (prod_phi3_two_prime_euler_bound (by decide : Nat.Prime 97) C.P.hp_prime h97_ne_p hS5 hS_sm).2.2 hno97 hp_in
    have hsp_le : (Real.sqrt (C.P.p : ℝ))⁻¹ ≤ (1000 / 6082 : ℝ) :=
      inv_sqrt_le_of_ge hp37 (a := 6082 / 1000) (by norm_num) (by norm_num) (by norm_num)
    have hip_le : (C.P.p : ℝ)⁻¹ ≤ (1 / 37 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp37)
    have hm1 := euler_two_excl_both_mono hs97_0 hs97_le (by norm_num) hsp_0 hsp_le (by norm_num)
    have hm2 := euler_two_excl_both_mono hi97_0 le_rfl (by norm_num) hip_0 hip_le (by norm_num)
    have hS2b_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (3 / 100 : ℝ))⁻¹ := by
      refine le_trans hub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_one_sub (by norm_num)))
      have hnum : ((1000 / 9848 : ℝ) ^ 3 / (1 - (1000 / 9848 : ℝ) ^ 2) +
          (1000 / 9848 : ℝ) * (1000 / 6082) / (1 - 1000 / 9848) +
          (1000 / 6082 : ℝ) ^ 2 * ((1000 / 9848 : ℝ) + 1000 / 6082 + (1000 / 9848) * (1000 / 6082)) /
            ((1 - (1000 / 9848 : ℝ) ^ 2) * (1 - (1000 / 6082 : ℝ) ^ 2))) +
        (29 / 25 : ℝ) * ((97 : ℝ)⁻¹ ^ 3 / (1 - (97 : ℝ)⁻¹ ^ 2) +
          (97 : ℝ)⁻¹ * (1 / 37) / (1 - (97 : ℝ)⁻¹) +
          (1 / 37 : ℝ) ^ 2 * ((97 : ℝ)⁻¹ + 1 / 37 + (97 : ℝ)⁻¹ * (1 / 37)) /
            ((1 - (97 : ℝ)⁻¹ ^ 2) * (1 - (1 / 37 : ℝ) ^ 2))) ≤ 3 / 100 := by norm_num
      linarith
    exact abundancy_six_contradiction C.abundancy_split
      (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 37) (b := C.P.p) (by decide) hp37; norm_num at this; exact this))
      (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
      hS1_val hS2b_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-! ### Closure of Leaf 9 (`S1 = {13, 61}, p = 97, q₀ = 7`) -/

private lemma close_leaf9 {n : ℕ} (C : LeafCtx n)
    (hS1 : C.S1 = {13, 61}) (hp : C.P.p = 97) (hq₀ : C.q₀ = 7) : False := by
  have h5_not : 5 ∉ C.S2 := C.not_five_mem_S2_of_seven (hq₀ ▸ Nat.dvd_of_mem_primeFactors C.hq₀_mem)
  have h11_not : 11 ∉ C.S2 := fun h11 ↦ by
    have h := C.Imin_le_two (R := {13, 61}) (by rw [hS1]) h11
    rw [hp, hq₀, prod_pair (by decide : (13 : ℕ) ≠ 61)] at h
    norm_num at h
  have h13_S1 : 13 ∈ C.S1 := by rw [hS1]; decide
  have h61_S1 : 61 ∈ C.S1 := by rw [hS1]; decide
  have h3_notS2 : 3 ∉ C.S2 := fun h ↦ by have := (C.S2_props 3 h).2.2.2.1; omega
  have h13_notS2 : 13 ∉ C.S2 := fun h ↦ by have := (C.S2_props 13 h).2.2.2.1; omega
  have h61_notS2 : 61 ∉ C.S2 := fun h ↦ by have := (C.S2_props 61 h).2.2.2.1; omega
  have hH13 : C.H 13 = ∅ := by
    refine C.H_card_eq_zero h13_S1 (by decide : (3 : ℕ) ≠ 61) C.h3_mem (C.S1_props 61 h61_S1).1
      h3_notS2 h61_notS2 ?_ ?_
    · rw [C.h3_fact, sigma_one_prime_pow (by decide : Nat.Prime 3)]; decide
    · rw [(C.S1_props 61 h61_S1).2.2.1, sigma_one_prime_pow (by decide : Nat.Prime 61)]; decide
  have hH61 : (C.H 61).card ≤ 1 := by
    refine C.H_card_le_one h61_S1 (C.S1_props 13 h13_S1).1 h13_notS2 ?_
    rw [(C.S1_props 13 h13_S1).2.2.1, sigma_one_prime_pow (by decide : Nat.Prime 13)]; decide
  have hq61_ge : ∀ q ∈ C.H 61, 47 ≤ q := by
    intro q hq
    obtain ⟨hqS2, hdvd⟩ := mem_filter.mp hq
    obtain ⟨_, hq_pr, _, _, hq5, hq6, _, _, _⟩ := C.S2_props q hqS2
    by_contra hlt
    have hcases : q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ q = 29 ∨ q = 35 ∨ q = 41 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5_not hqS2
    · exact h11_not hqS2
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 7 ≠ 1) hq_pr
    · exact absurd hdvd (by decide)
  have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      (((47 : ℝ) ^ 2 + 47 + 1) / 47 ^ 2) := by
    have hsub : C.S2hit ⊆ C.H 61 := by
      have h := C.S2hit_subset_biUnion
      rw [hS1, Finset.biUnion_insert, Finset.singleton_biUnion, hH13, empty_union] at h; exact h
    calc
      ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
        ≤ ∏ q ∈ C.H 61, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub
            (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
            (fun q hq _ ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
      _ ≤ (((47 : ℝ) ^ 2 + 47 + 1) / 47 ^ 2) ^ 1 := prod_phi3_le_pow (by decide) hH61 hq61_ge
      _ = _ := by ring
  have hQ : C.Qbase = {7, 97} := by dsimp only [LeafCtx.Qbase]; rw [hp, hq₀]; simp
  let E9 : Finset ℕ := {7, 97, 343, 679, 4753}
  have hS2base_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (26 / 1000 : ℝ))⁻¹ := by
    refine C.S2base_two_prime_concrete hQ (by decide) (by decide) (by decide) E9
      (by intro M hM; simp only [E9, mem_insert, mem_singleton] at hM; rcases hM with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by
        intro M hM; simp only [E9, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl
        · exact primeFactors_pow_mul_subset (a := 7) (b := 97) (i := 1) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 97) (i := 0) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 97) (i := 3) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 97) (i := 1) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 97) (i := 2) (j := 1) (by norm_num) (by decide) (by decide))
      (by
        intro M hM; simp only [E9, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl
        · exact not_isSquare_between (s := 2) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 9) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 18) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 26) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 68) (by norm_num) (by norm_num))
      (by
        intro q hq hmem; simp only [E9, mem_insert, mem_singleton] at hmem
        have hq5 := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
        have hq6 := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.2.1
        rcases hmem with h | h | h | h | h
        · exact not_phi3_of_eq_val (a := 2) (by norm_num) (by omega) h
        · exact not_phi3_between (M := 97) (s := 19) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_of_eq_val (a := 18) (by norm_num) (by omega) h
        · exact not_phi3_between (M := 679) (s := 52) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 4753) (s := 137) (by norm_num) (by norm_num) (by decide) q h)
      (sa_hi := 1000 / 2645) (inv_sqrt_le_of_ge le_rfl (a := 2645 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sb_hi := 1000 / 9848) (inv_sqrt_le_of_ge le_rfl (a := 9848 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sum_h_lo := (1000 / 2646 : ℝ) + 1000 / 9849 + 1000 / 18521 + 1000 / 26058 + 1000 / 68943) (by
        dsimp only [E9]
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
        have h1 := le_inv_sqrt_of_le_sq (M := 7) (by decide) (b := 2646 / 1000) (by norm_num) (by norm_num)
        have h2 := le_inv_sqrt_of_le_sq (M := 97) (by decide) (b := 9849 / 1000) (by norm_num) (by norm_num)
        have h3 := le_inv_sqrt_of_le_sq (M := 343) (by decide) (b := 18521 / 1000) (by norm_num) (by norm_num)
        have h4 := le_inv_sqrt_of_le_sq (M := 679) (by decide) (b := 26058 / 1000) (by norm_num) (by norm_num)
        have h5 := le_inv_sqrt_of_le_sq (M := 4753) (by decide) (b := 68943 / 1000) (by norm_num) (by norm_num)
        linarith [show ((2646 / 1000 : ℝ))⁻¹ = 1000 / 2646 by norm_num,
                  show ((9849 / 1000 : ℝ))⁻¹ = 1000 / 9849 by norm_num,
                  show ((18521 / 1000 : ℝ))⁻¹ = 1000 / 18521 by norm_num,
                  show ((26058 / 1000 : ℝ))⁻¹ = 1000 / 26058 by norm_num,
                  show ((68943 / 1000 : ℝ))⁻¹ = 1000 / 68943 by norm_num])
      (B := 26 / 1000) (by norm_num) (by
        dsimp only [E9]
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
        norm_num)
  have ⟨hxq, hx1, hx2, hx3⟩ := C.pos_factors
  have hS1_val : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤ (183 / 169 : ℝ) * (3783 / 3721) := by
    rw [hS1, prod_pair (by decide : (13 : ℕ) ≠ 61)]; norm_num
  exact abundancy_six_contradiction C.abundancy_split
    (sigma_div_pow_lt_of_eq C.P.hp_prime _ hp)
    (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
    hS1_val hS2base_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### Closure of Leaf 5 (`13 ∈ S1, p = 61, q₀ = 31`) -/

private lemma close_leaf5 {n : ℕ} (C : LeafCtx n)
    (h13 : 13 ∈ C.S1) (hp : C.P.p = 61) (hq₀ : C.q₀ = 31) : False := by
  have h5_not : 5 ∉ C.S2 := fun h5 ↦ by
    have h := C.Imin_le_two (R := {13}) (Finset.singleton_subset_iff.mpr h13) h5
    rw [hp, hq₀, prod_singleton] at h
    norm_num at h
  have h3_notS2 : 3 ∉ C.S2 := fun h ↦ by have := (C.S2_props 3 h).2.2.2.1; omega
  have hH13 : (C.H 13).card ≤ 1 := by
    refine C.H_card_le_one h13 C.h3_mem h3_notS2 ?_
    rw [C.h3_fact, sigma_one_prime_pow (by decide : Nat.Prime 3)]; decide
  have hq13_ge : ∀ q ∈ C.H 13, 29 ≤ q := by
    intro q hq
    obtain ⟨hqS2, hdvd⟩ := mem_filter.mp hq
    obtain ⟨_, _, _, _, hq5, hq6, _, _, _⟩ := C.S2_props q hqS2
    by_contra hlt
    have hcases : q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact h5_not hqS2
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
  have hQ : C.Qbase = {31, 61} := by dsimp only [LeafCtx.Qbase]; rw [hp, hq₀]; simp
  -- Any unknown `r ∈ S1 \ {13}` satisfies `300 ≤ r`!
  have hr_unk_ge : ∀ r ∈ C.S1.erase 13, 300 ≤ r := by
    intro r hr
    obtain ⟨hne13, hrS1⟩ := mem_erase.mp hr
    obtain ⟨_, _, _, _, hr7, hr6, hne31, hne61⟩ := C.S1_props r hrS1
    rw [hq₀] at hne31; rw [hp] at hne61
    have hS1_er : C.S1.erase r = {13} := by
      have h13_in : 13 ∈ C.S1.erase r := mem_erase.mpr ⟨hne13.symm, h13⟩
      have hcard : (C.S1.erase r).card ≤ 1 := by
        have := C.S1_card_le_two
        have := Finset.card_erase_of_mem hrS1
        omega
      exact T_eq_singleton_of_mem hcard h13_in
    have hsm : ((r ^ 2 + r + 1) / 3).primeFactors ⊆ ({13, 31, 61} : Finset ℕ) := by
      have hcl := C.S1_closure hrS1
      rw [hQ, hS1_er] at hcl
      intro x hx
      have := hcl hx
      simp only [mem_union, mem_insert, mem_singleton] at this ⊢
      tauto
    exact leaf5_r_ge_300 hr7 hr6 hne13 hne31 hne61 hsm
  -- Bound `∏_{r ∈ S1}` and `∏_{q ∈ S2hit}` uniformly whether `S1 = {13}` or `S1 = {13, r}`
  have hS1_er_card : (C.S1.erase 13).card ≤ 1 := by
    have := C.S1_card_le_two; have := Finset.card_erase_of_mem h13; omega
  have hS1_val : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤
      (183 / 169 : ℝ) * (((300 : ℝ) ^ 2 + 300 + 1) / 300 ^ 2) := by
    rw [← Finset.mul_prod_erase C.S1 _ h13]
    have h1 : (((13 : ℕ) : ℝ) ^ 2 + (13 : ℕ) + 1) / ((13 : ℕ) : ℝ) ^ 2 = 183 / 169 := by norm_num
    rw [h1]
    have h2 := prod_phi3_le_pow (by decide) hS1_er_card hr_unk_ge
    rw [pow_one] at h2
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      (((29 : ℝ) ^ 2 + 29 + 1) / 29 ^ 2) * (((17 : ℝ) ^ 2 + 17 + 1) / 17 ^ 2) ^ 2 := by
    rcases (C.S1.erase 13).eq_empty_or_nonempty with hemp | ⟨r, hr⟩
    · have hS1_eq : C.S1 = {13} := by
        ext x; constructor
        · intro hx; by_cases hx13 : x = 13
          · simp [hx13]
          · exfalso; have : x ∈ C.S1.erase 13 := mem_erase.mpr ⟨hx13, hx⟩; rw [hemp] at this; exact absurd this (notMem_empty _)
        · intro hx; simp only [mem_singleton] at hx; rwa [hx]
      have hsub : C.S2hit ⊆ C.H 13 := by
        have h := C.S2hit_subset_biUnion; rw [hS1_eq, Finset.singleton_biUnion] at h; exact h
      calc
        ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
          ≤ ∏ q ∈ C.H 13, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
            Finset.prod_le_prod_of_subset_of_one_le₀ hsub
              (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
              (fun q hq _ ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
        _ ≤ (((29 : ℝ) ^ 2 + 29 + 1) / 29 ^ 2) ^ 1 := prod_phi3_le_pow (by decide) hH13 hq13_ge
        _ ≤ _ := by norm_num
    · have hS1_eq : C.S1 = {13, r} := by
        have her : C.S1.erase 13 = {r} := T_eq_singleton_of_mem hS1_er_card hr
        rw [← Finset.insert_erase h13, her]
      have hrS1 : r ∈ C.S1 := (mem_erase.mp hr).2
      have hqr_ge : ∀ q ∈ C.H r, 17 ≤ q := fun q hq ↦
        phi3_ge_of_dvd (mem_filter.mp hq).2 (hr_unk_ge r hr) (by norm_num : 16 ^ 2 + 16 + 1 < 300)
      have hsub : C.S2hit ⊆ C.H 13 ∪ C.H r := by
        have h := C.S2hit_subset_biUnion; rw [hS1_eq, Finset.biUnion_insert, Finset.singleton_biUnion] at h; exact h
      calc
        ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
          ≤ ∏ q ∈ C.H 13 ∪ C.H r, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
            Finset.prod_le_prod_of_subset_of_one_le₀ hsub
              (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
              (fun q hq _ ↦ by
                have hqS2 : q ∈ C.S2 := by rcases mem_union.mp hq with h | h <;> exact (mem_filter.mp h).1
                exact phi3_ratio_ge_one q (by have := (C.S2_props q hqS2).2.2.2.2.1; omega))
        _ ≤ (∏ q ∈ C.H 13, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) *
            (∏ q ∈ C.H r, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) :=
            prod_union_le_mul_of_one_le
              (fun q hq ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
              (fun q hq ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
        _ ≤ (((29 : ℝ) ^ 2 + 29 + 1) / 29 ^ 2) ^ 1 * (((17 : ℝ) ^ 2 + 17 + 1) / 17 ^ 2) ^ 2 :=
            mul_le_mul (prod_phi3_le_pow (by decide) hH13 hq13_ge)
              (prod_phi3_le_pow (by decide) (C.H_card_le_two hrS1) hqr_ge)
              (Finset.prod_nonneg fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega)))
              (by positivity)
        _ = _ := by ring
  let E5 : Finset ℕ := {31, 61, 1891}
  have hS2base_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (18 / 1000 : ℝ))⁻¹ := by
    refine C.S2base_two_prime_concrete hQ (by decide) (by decide) (by decide) E5
      (by intro M hM; simp only [E5, mem_insert, mem_singleton] at hM; rcases hM with rfl | rfl | rfl <;> decide)
      (by
        intro M hM; simp only [E5, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl
        · exact primeFactors_pow_mul_subset (a := 31) (b := 61) (i := 1) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 31) (b := 61) (i := 0) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 31) (b := 61) (i := 1) (j := 1) (by norm_num) (by decide) (by decide))
      (by
        intro M hM; simp only [E5, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl
        · exact not_isSquare_between (s := 5) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 7) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 43) (by norm_num) (by norm_num))
      (by
        intro q hq hmem; simp only [E5, mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact not_phi3_of_eq_val (a := 5) (by norm_num) (fun hq5 ↦ h5_not (hq5 ▸ (mem_filter.mp hq).1)) h
        · exact not_phi3_between (M := 61) (s := 15) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 1891) (s := 86) (by norm_num) (by norm_num) (by decide) q h)
      (sa_hi := 1000 / 5567) (inv_sqrt_le_of_ge le_rfl (a := 5567 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sb_hi := 1000 / 7810) (inv_sqrt_le_of_ge le_rfl (a := 7810 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sum_h_lo := (1000 / 5568 : ℝ) + 1000 / 7811 + 1000 / 43486) (by
        dsimp only [E5]
        rw [sum_insert (by decide), sum_pair (by decide)]
        have h1 := le_inv_sqrt_of_le_sq (M := 31) (by decide) (b := 5568 / 1000) (by norm_num) (by norm_num)
        have h2 := le_inv_sqrt_of_le_sq (M := 61) (by decide) (b := 7811 / 1000) (by norm_num) (by norm_num)
        have h3 := le_inv_sqrt_of_le_sq (M := 1891) (by decide) (b := 43486 / 1000) (by norm_num) (by norm_num)
        linarith [show ((5568 / 1000 : ℝ))⁻¹ = 1000 / 5568 by norm_num,
                  show ((7811 / 1000 : ℝ))⁻¹ = 1000 / 7811 by norm_num,
                  show ((43486 / 1000 : ℝ))⁻¹ = 1000 / 43486 by norm_num])
      (B := 18 / 1000) (by norm_num) (by
        dsimp only [E5]
        rw [sum_insert (by decide), sum_pair (by decide)]
        norm_num)
  have ⟨hxq, hx1, hx2, hx3⟩ := C.pos_factors
  exact abundancy_six_contradiction C.abundancy_split
    (sigma_div_pow_lt_of_eq C.P.hp_prime _ hp)
    (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
    hS1_val hS2base_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### Closure of Leaf 3 (`p = 13, S1 = {7, 19}, q₀ = 127`) -/

private lemma close_leaf3 {n : ℕ} (C : LeafCtx n)
    (hp : C.P.p = 13) (hS1 : C.S1 = {7, 19}) (hq₀ : C.q₀ = 127) : False := by
  have h7_S1 : 7 ∈ C.S1 := by rw [hS1]; decide
  have h19_S1 : 19 ∈ C.S1 := by rw [hS1]; decide
  have h5_not : 5 ∉ C.S2 := C.not_five_mem_S2_of_seven (Nat.dvd_of_mem_primeFactors (C.S1_props 7 h7_S1).1)
  have h11_not : 11 ∉ C.S2 := fun h ↦ by
    have := C.Imin_le_two (R := {7, 19}) (by rw [hS1]) h
    rw [hp, hq₀, prod_pair (by decide : (7 : ℕ) ≠ 19)] at this; norm_num at this
  have h17_not : 17 ∉ C.S2 := fun h ↦ by
    have := C.Imin_le_two (R := {7, 19}) (by rw [hS1]) h
    rw [hp, hq₀, prod_pair (by decide : (7 : ℕ) ≠ 19)] at this; norm_num at this
  have h23_not : 23 ∉ C.S2 := fun h ↦ by
    have := C.Imin_le_two (R := {7, 19}) (by rw [hS1]) h
    rw [hp, hq₀, prod_pair (by decide : (7 : ℕ) ≠ 19)] at this; norm_num at this
  have hp_notS2 : C.P.p ∉ C.S2 := fun h ↦ (C.S2_props C.P.p h).2.2.2.2.2.2.2.1 rfl
  have h7_notS2 : 7 ∉ C.S2 := fun h ↦ by have := (C.S2_props 7 h).2.2.2.1; omega
  have hH7 : (C.H 7).card ≤ 1 := by
    obtain ⟨hp_mem, hfp, hα, _⟩ := params_basic C.hn C.hodd C.P
    refine C.H_card_le_one h7_S1 hp_mem hp_notS2 ?_
    rw [hfp]
    exact dvd_trans (by omega : 7 ∣ C.P.p + 1) (one_add_dvd_sigma_one_prime_pow_of_odd C.P.hp_prime hα)
  have hH19 : (C.H 19).card ≤ 1 := by
    refine C.H_card_le_one h19_S1 (C.S1_props 7 h7_S1).1 h7_notS2 ?_
    rw [(C.S1_props 7 h7_S1).2.2.1, sigma_one_prime_pow (by decide : Nat.Prime 7)]; decide
  have hQ : C.Qbase = {13, 127} := by dsimp only [LeafCtx.Qbase]; rw [hp, hq₀]; simp [pair_comm]
  have hq7_ge : ∀ q ∈ C.H 7, 107 ≤ q := by
    intro q hq
    obtain ⟨hqS2, hdvd⟩ := mem_filter.mp hq
    obtain ⟨_, hq_pr, _, _, hq5, hq6, _, _, _⟩ := C.S2_props q hqS2
    by_contra hlt
    have hq_mod7 : q % 7 = 2 ∨ q % 7 = 4 := by
      set r := q % 7
      have hrm : (r * r + r + 1) % 7 = 0 := by
        rw [← phi3_mod_eq q 7]; exact Nat.mod_eq_zero_of_dvd hdvd
      have hrlt : r < 7 := Nat.mod_lt q (by decide)
      interval_cases r <;> omega
    have hcases : q = 11 ∨ q = 23 ∨ q = 53 ∨ q = 65 ∨ q = 95 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact h11_not hqS2
    · exact h23_not hqS2
    · -- `53^2 + 53 + 1 = 2863 = 7 * 409`; `409 ∉ {13, 127, 7, 19}`!
      have h409 : 409 ∈ (53 ^ 2 + 53 + 1).primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨?_, by decide, by decide⟩
        rw [← Nat.irreducible_iff_nat_prime]
        refine ⟨by decide, fun a b hab ↦ ?_⟩
        have ha0 : 0 < a := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hab; omega
        have hb0 : 0 < b := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hab; omega
        by_cases ha1 : a = 1
        · left; exact isUnit_iff_eq_one.mpr ha1
        · by_cases hb1 : b = 1
          · right; exact isUnit_iff_eq_one.mpr hb1
          · exfalso
            have hmin : a ≤ 20 ∨ b ≤ 20 := by by_contra h; push Not at h; nlinarith
            rcases hmin with h | h
            · interval_cases a <;> omega
            · interval_cases b <;> omega
      have hin := C.S2_smooth hqS2 h409
      rw [hQ, hS1] at hin
      simp only [mem_union, mem_insert, mem_singleton] at hin
      omega
    · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 13 ≠ 1) hq_pr
    · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 19 ≠ 1) hq_pr
  have hq19_ge : ∀ q ∈ C.H 19, 83 ≤ q := by
    intro q hq
    obtain ⟨hqS2, hdvd⟩ := mem_filter.mp hq
    obtain ⟨_, hq_pr, _, _, hq5, hq6, _, _, _⟩ := C.S2_props q hqS2
    by_contra hlt
    have hq_mod19 : q % 19 = 7 ∨ q % 19 = 11 := by
      set r := q % 19
      have hrm : (r * r + r + 1) % 19 = 0 := by
        rw [← phi3_mod_eq q 19]; exact Nat.mod_eq_zero_of_dvd hdvd
      have hrlt : r < 19 := Nat.mod_lt q (by decide)
      interval_cases r <;> omega
    have hcases : q = 11 ∨ q = 65 := by omega
    rcases hcases with rfl | rfl
    · exact h11_not hqS2
    · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 13 ≠ 1) hq_pr
  have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      (((107 : ℝ) ^ 2 + 107 + 1) / 107 ^ 2) * (((83 : ℝ) ^ 2 + 83 + 1) / 83 ^ 2) := by
    have hsub : C.S2hit ⊆ C.H 7 ∪ C.H 19 := by
      have h := C.S2hit_subset_biUnion; rw [hS1, Finset.biUnion_insert, Finset.singleton_biUnion] at h; exact h
    calc
      ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
        ≤ ∏ q ∈ C.H 7 ∪ C.H 19, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub
            (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
            (fun q hq _ ↦ by
              have hqS2 : q ∈ C.S2 := by rcases mem_union.mp hq with h | h <;> exact (mem_filter.mp h).1
              exact phi3_ratio_ge_one q (by have := (C.S2_props q hqS2).2.2.2.2.1; omega))
      _ ≤ (∏ q ∈ C.H 7, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) *
          (∏ q ∈ C.H 19, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) :=
          prod_union_le_mul_of_one_le
            (fun q hq ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
            (fun q hq ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
      _ ≤ (((107 : ℝ) ^ 2 + 107 + 1) / 107 ^ 2) ^ 1 * (((83 : ℝ) ^ 2 + 83 + 1) / 83 ^ 2) ^ 1 :=
          mul_le_mul (prod_phi3_le_pow (by decide) hH7 hq7_ge)
            (prod_phi3_le_pow (by decide) hH19 hq19_ge)
            (Finset.prod_nonneg fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega)))
            (by positivity)
      _ = _ := by ring
  let E3 : Finset ℕ := {13, 127, 1651, 2197, 21463, 209677}
  have hS2base_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (6 / 1000 : ℝ))⁻¹ := by
    refine C.S2base_two_prime_concrete hQ (by decide) (by decide) (by decide) E3
      (by intro M hM; simp only [E3, mem_insert, mem_singleton] at hM; rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by
        intro M hM; simp only [E3, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
        · exact primeFactors_pow_mul_subset (a := 13) (b := 127) (i := 1) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 127) (i := 0) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 127) (i := 1) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 127) (i := 3) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 127) (i := 2) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 127) (i := 1) (j := 2) (by norm_num) (by decide) (by decide))
      (by
        intro M hM; simp only [E3, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
        · exact not_isSquare_between (s := 3) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 11) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 40) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 46) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 146) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 457) (by norm_num) (by norm_num))
      (by
        intro q hq hmem; simp only [E3, mem_insert, mem_singleton] at hmem
        have hq5 := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
        have hq6 := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.2.1
        rcases hmem with h | h | h | h | h | h
        · exact not_phi3_of_eq_val (a := 3) (by norm_num) (by omega) h
        · exact not_phi3_between (M := 127) (s := 22) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 1651) (s := 81) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 2197) (s := 93) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_of_eq_val (a := 146) (by norm_num) (by omega) h
        · exact not_phi3_between (M := 209677) (s := 915) (by norm_num) (by norm_num) (by decide) q h)
      (sa_hi := 1000 / 3605) (inv_sqrt_le_of_ge le_rfl (a := 3605 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sb_hi := 1000 / 11269) (inv_sqrt_le_of_ge le_rfl (a := 11269 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sum_h_lo := (1000 / 3606 : ℝ) + 1000 / 11270 + 1000 / 40633 + 1000 / 46873 + 1000 / 146503 + 1000 / 457906) (by
        dsimp only [E3]
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
        have h1 := le_inv_sqrt_of_le_sq (M := 13) (by decide) (b := 3606 / 1000) (by norm_num) (by norm_num)
        have h2 := le_inv_sqrt_of_le_sq (M := 127) (by decide) (b := 11270 / 1000) (by norm_num) (by norm_num)
        have h3 := le_inv_sqrt_of_le_sq (M := 1651) (by decide) (b := 40633 / 1000) (by norm_num) (by norm_num)
        have h4 := le_inv_sqrt_of_le_sq (M := 2197) (by decide) (b := 46873 / 1000) (by norm_num) (by norm_num)
        have h5 := le_inv_sqrt_of_le_sq (M := 21463) (by decide) (b := 146503 / 1000) (by norm_num) (by norm_num)
        have h6 := le_inv_sqrt_of_le_sq (M := 209677) (by decide) (b := 457906 / 1000) (by norm_num) (by norm_num)
        linarith [show ((3606 / 1000 : ℝ))⁻¹ = 1000 / 3606 by norm_num,
                  show ((11270 / 1000 : ℝ))⁻¹ = 1000 / 11270 by norm_num,
                  show ((40633 / 1000 : ℝ))⁻¹ = 1000 / 40633 by norm_num,
                  show ((46873 / 1000 : ℝ))⁻¹ = 1000 / 46873 by norm_num,
                  show ((146503 / 1000 : ℝ))⁻¹ = 1000 / 146503 by norm_num,
                  show ((457906 / 1000 : ℝ))⁻¹ = 1000 / 457906 by norm_num])
      (B := 6 / 1000) (by norm_num) (by
        dsimp only [E3]
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
        norm_num)
  have ⟨hxq, hx1, hx2, hx3⟩ := C.pos_factors
  have hS1_val : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤ (57 / 49 : ℝ) * (381 / 361) := by
    rw [hS1, prod_pair (by decide : (7 : ℕ) ≠ 19)]; norm_num
  exact abundancy_six_contradiction C.abundancy_split
    (sigma_div_pow_lt_of_eq C.P.hp_prime _ hp)
    (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
    hS1_val hS2base_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### Closure of Leaf 7 (`13 ∈ S1, q₀ = 61, p arbitrary`) -/

private lemma close_leaf7 {n : ℕ} (C : LeafCtx n)
    (h13 : 13 ∈ C.S1) (hq₀ : C.q₀ = 61) : False := by
  have h3_notS2 : 3 ∉ C.S2 := fun h ↦ by have := (C.S2_props 3 h).2.2.2.1; omega
  have hH13 : (C.H 13).card ≤ 1 := by
    refine C.H_card_le_one h13 C.h3_mem h3_notS2 ?_
    rw [C.h3_fact, sigma_one_prime_pow (by decide : Nat.Prime 3)]; decide
  have ⟨hxq, hx1, hx2, hx3⟩ := C.pos_factors
  have hp_ne3 : C.P.p ≠ 3 := by have := C.P.hp4; omega
  have hp_mod3_cases : C.P.p % 3 = 1 ∨ C.P.p % 3 = 2 := by
    have h0 : C.P.p % 3 ≠ 0 := fun h0 ↦ by
      rcases C.P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
      · omega
      · exact hp_ne3 h3.symm
    omega
  rcases hp_mod3_cases with hp3_1 | hp3_2
  · -- Leaf 7c: `p % 12 = 1`, `p ≥ 37`, `p ≠ 13, 61`, Mod-4 parity forces all `r ∈ S1` to be `≡ 1 (mod 4)`!
    have hp12 : C.P.p % 12 = 1 := by have := C.P.hp4; omega
    have hp_ne13 : C.P.p ≠ 13 := fun h ↦ (C.S1_props 13 h13).2.2.2.2.2.2.2 h.symm
    have hp_ne61 : C.P.p ≠ 61 := by rw [← hq₀]; exact C.hq₀_ne_p.symm
    have hp37 : 37 ≤ C.P.p := by
      rcases prime_mod12_eq1_skip13_61 C.P.hp_prime hp12 hp_ne13 hp_ne61 with h | h <;> omega
    have hQ : C.Qbase = {61, C.P.p} := by dsimp only [LeafCtx.Qbase]; simp only [hp3_1, ↓reduceIte, hq₀]
    have hQ4 : ∀ a ∈ C.Qbase, a % 4 = 1 := by
      intro a ha; rw [hQ] at ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · rfl
      · exact C.P.hp4
    have hS1_mod4 : ∀ r ∈ C.S1, r % 4 = 1 := by
      intro r hr
      by_contra hne1
      have hr_odd : r % 2 = 1 := by have := (C.S1_props r hr).2.2.2.2.2.1; omega
      have hr4 : r % 4 = 3 := by omega
      obtain ⟨r', hr'S1, hr'_ne_r, hr'4, _⟩ := C.mod4_parity hQ4 hr hr4
      have hr_ne13 : r ≠ 13 := by omega
      have hr'_ne13 : r' ≠ 13 := by omega
      have hsub : ({13, r, r'} : Finset ℕ) ⊆ C.S1 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({13, r, r'} : Finset ℕ).card = 3 := by
        rw [card_insert_of_notMem (by simp [hr_ne13.symm, hr'_ne13.symm]),
          card_pair hr'_ne_r.symm]
      have hle2 := C.S1_card_le_two
      have hle := Finset.card_le_card hsub
      omega
    have hall4 : ∀ r ∈ C.Qbase ∪ C.S1, r % 4 = 1 := fun r hr ↦ by
      rcases mem_union.mp hr with h | h
      · exact hQ4 r h
      · exact hS1_mod4 r h
    -- `S2hit.card ≤ 3` (`|H 13| ≤ 1` + at most one other `r ∈ S1` with `|H r| ≤ 2`)
    have hS2hit_card : C.S2hit.card ≤ 3 := by
      have hsub := C.S2hit_subset_biUnion
      have hle1 : C.S2hit.card ≤ (C.S1.biUnion C.H).card := Finset.card_le_card hsub
      have hle2 : (C.S1.biUnion C.H).card ≤ ∑ r ∈ C.S1, (C.H r).card := Finset.card_biUnion_le
      rw [← Finset.add_sum_erase C.S1 (fun r ↦ (C.H r).card) h13] at hle2
      have her_card : (C.S1.erase 13).card ≤ 1 := by
        have := C.S1_card_le_two; have := Finset.card_erase_of_mem h13; omega
      have hsum_er : ∑ r ∈ C.S1.erase 13, (C.H r).card ≤ 2 := by
        calc ∑ r ∈ C.S1.erase 13, (C.H r).card ≤ ∑ _r ∈ C.S1.erase 13, 2 :=
              Finset.sum_le_sum fun r hr ↦ C.H_card_le_two (mem_erase.mp hr).2
          _ = (C.S1.erase 13).card * 2 := by simp
          _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 her_card
          _ = 2 := by norm_num
      omega
    let L7 : Finset ℕ := {47, 59, 71}
    have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
        ∏ c ∈ L7, (((c : ℝ) ^ 2 + (c : ℝ) + 1) / (c : ℝ) ^ 2) := by
      refine prod_antitone_le_finset (f := fun q ↦ (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) (lo := 1)
        phi3_ratio_ge_one (fun a b ha hab ↦ phi3_ratio_antitone ha hab)
        (by simpa [L7] using hS2hit_card)
        (fun q hq ↦ by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)
        (fun c hc ↦ by simp only [L7, mem_insert, mem_singleton] at hc; omega)
        71 (by decide)
        (fun c hc ↦ by simp only [L7, mem_insert, mem_singleton] at hc; omega)
        (fun q hq ↦ by
          obtain ⟨hqh, hqnot⟩ := mem_sdiff.mp hq
          rcases C.S2_mod4_filter hall4 (mem_sdiff.mp hqh).1 with hin | hge
          · simp only [mem_insert, mem_singleton] at hin
            rcases hin with rfl | rfl | rfl | rfl
            · exact absurd (by decide : 47 ∈ L7) hqnot
            · exact absurd (by decide : 59 ∈ L7) hqnot
            · exact absurd (by decide : 71 ∈ L7) hqnot
            · decide
          · omega)
    have hL7_val : ∏ c ∈ L7, (((c : ℝ) ^ 2 + (c : ℝ) + 1) / (c : ℝ) ^ 2) =
        ((47 : ℝ) ^ 2 + 47 + 1) / 47 ^ 2 * (((59 : ℝ) ^ 2 + 59 + 1) / 59 ^ 2) *
          (((71 : ℝ) ^ 2 + 71 + 1) / 71 ^ 2) := by
      dsimp only [L7]; rw [prod_insert (by decide), prod_pair (by decide)]; ring
    rw [hL7_val] at hS2hit_le
    have hS5 : ∀ q ∈ C.S2base, 5 ≤ q := fun q hq ↦ (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
    have hS_sm : ∀ q ∈ C.S2base, (q ^ 2 + q + 1).primeFactors ⊆ ({61, C.P.p} : Finset ℕ) := by
      intro q hq; rw [← hQ]; exact (mem_filter.mp hq).2
    have hno61 : ∀ q ∈ C.S2base, q ^ 2 + q + 1 ≠ 61 := fun q _ ↦
      not_phi3_between (M := 61) (s := 15) (by norm_num) (by norm_num) (by decide) q
    have hs61_0 : (0 : ℝ) < (Real.sqrt (61 : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hsp_0 : (0 : ℝ) < (Real.sqrt (C.P.p : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr C.P.hp_prime.pos))
    have hi61_0 : (0 : ℝ) < (61 : ℝ)⁻¹ := by norm_num
    have hip_0 : (0 : ℝ) < (C.P.p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr C.P.hp_prime.pos)
    have hs61_le : (Real.sqrt (61 : ℝ))⁻¹ ≤ (1000 / 7810 : ℝ) :=
      inv_sqrt_le_of_ge le_rfl (a := 7810 / 1000) (by norm_num) (by norm_num) (by norm_num)
    have her_card : (C.S1.erase 13).card ≤ 1 := by
      have := C.S1_card_le_two; have := Finset.card_erase_of_mem h13; omega
    have her_ge37 : ∀ r ∈ C.S1.erase 13, 37 ≤ r := fun r hr ↦ by
      obtain ⟨hne13, hrS1⟩ := mem_erase.mp hr
      obtain ⟨_, hr_pr, _, hr3, _, _, hne61, _⟩ := C.S1_props r hrS1
      rw [hq₀] at hne61
      have hr4 := hS1_mod4 r hrS1
      rcases prime_mod12_eq1_skip13_61 hr_pr (by omega) hne13 hne61 with rfl | hge <;> omega
    by_cases hp_in : ∃ q ∈ C.S2base, q ^ 2 + q + 1 = C.P.p
    · obtain ⟨q0, hq0, hq0_eq⟩ := hp_in
      have hq0S2 := (mem_filter.mp hq0).1
      have ⟨_, hp3541⟩ := euler_prime_in_Q1_ge_3541 C.P.hp_prime C.P.hp4
        (C.S2_props q0 hq0S2).2.1 (C.S2_props q0 hq0S2).2.2.2.2.1 (C.S2_props q0 hq0S2).2.2.2.1 hq0_eq.symm
      have hub := (prod_phi3_two_prime_euler_bound (by decide : Nat.Prime 61) C.P.hp_prime hp_ne61.symm hS5 hS_sm).2.1 hno61
      have hsp_le : (Real.sqrt (C.P.p : ℝ))⁻¹ ≤ (10 / 595 : ℝ) :=
        inv_sqrt_le_of_ge hp3541 (a := 595 / 10) (by norm_num) (by norm_num) (by norm_num)
      have hip_le : (C.P.p : ℝ)⁻¹ ≤ (1 / 3541 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp3541)
      have hm1 := euler_two_excl_left_mono hs61_0 hs61_le (by norm_num) hsp_0 hsp_le (by norm_num)
      have hm2 := euler_two_excl_left_mono hi61_0 le_rfl (by norm_num) hip_0 hip_le (by norm_num)
      have hS2b_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (25 / 1000 : ℝ))⁻¹ := by
        refine le_trans hub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_one_sub (by norm_num)))
        have hnum : ((1000 / 7810 : ℝ) ^ 3 / (1 - (1000 / 7810 : ℝ) ^ 2) +
            (10 / 595 : ℝ) / (1 - 1000 / 7810) +
            (10 / 595 : ℝ) ^ 2 * ((1000 / 7810 : ℝ) + 10 / 595 + (1000 / 7810) * (10 / 595)) /
              ((1 - (1000 / 7810 : ℝ) ^ 2) * (1 - (10 / 595 : ℝ) ^ 2))) +
          (29 / 25 : ℝ) * ((61 : ℝ)⁻¹ ^ 3 / (1 - (61 : ℝ)⁻¹ ^ 2) +
            (1 / 3541 : ℝ) / (1 - (61 : ℝ)⁻¹) +
            (1 / 3541 : ℝ) ^ 2 * ((61 : ℝ)⁻¹ + 1 / 3541 + (61 : ℝ)⁻¹ * (1 / 3541)) /
              ((1 - (61 : ℝ)⁻¹ ^ 2) * (1 - (1 / 3541 : ℝ) ^ 2))) ≤ 25 / 1000 := by norm_num
        linarith
      have hS1_le : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤
          (183 / 169 : ℝ) * (((37 : ℝ) ^ 2 + 37 + 1) / 37 ^ 2) := by
        rw [← Finset.mul_prod_erase C.S1 _ h13]
        have h13v : (((13 : ℕ) : ℝ) ^ 2 + (13 : ℕ) + 1) / ((13 : ℕ) : ℝ) ^ 2 = 183 / 169 := by norm_num
        rw [h13v]
        have h2 := prod_phi3_le_pow (by decide) her_card her_ge37
        rw [pow_one] at h2
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      exact abundancy_six_contradiction C.abundancy_split
        (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 3541) (b := C.P.p) (by decide) hp3541; norm_num at this; exact this))
        (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
        hS1_le hS2b_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · push Not at hp_in
      have hub := (prod_phi3_two_prime_euler_bound (by decide : Nat.Prime 61) C.P.hp_prime hp_ne61.symm hS5 hS_sm).2.2 hno61 hp_in
      have hsp_le : (Real.sqrt (C.P.p : ℝ))⁻¹ ≤ (1000 / 6082 : ℝ) :=
        inv_sqrt_le_of_ge hp37 (a := 6082 / 1000) (by norm_num) (by norm_num) (by norm_num)
      have hip_le : (C.P.p : ℝ)⁻¹ ≤ (1 / 37 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp37)
      have hm1 := euler_two_excl_both_mono hs61_0 hs61_le (by norm_num) hsp_0 hsp_le (by norm_num)
      have hm2 := euler_two_excl_both_mono hi61_0 le_rfl (by norm_num) hip_0 hip_le (by norm_num)
      have hS2b_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (4 / 100 : ℝ))⁻¹ := by
        refine le_trans hub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_one_sub (by norm_num)))
        have hnum : ((1000 / 7810 : ℝ) ^ 3 / (1 - (1000 / 7810 : ℝ) ^ 2) +
            (1000 / 7810 : ℝ) * (1000 / 6082) / (1 - 1000 / 7810) +
            (1000 / 6082 : ℝ) ^ 2 * ((1000 / 7810 : ℝ) + 1000 / 6082 + (1000 / 7810) * (1000 / 6082)) /
              ((1 - (1000 / 7810 : ℝ) ^ 2) * (1 - (1000 / 6082 : ℝ) ^ 2))) +
          (29 / 25 : ℝ) * ((61 : ℝ)⁻¹ ^ 3 / (1 - (61 : ℝ)⁻¹ ^ 2) +
            (61 : ℝ)⁻¹ * (1 / 37) / (1 - (61 : ℝ)⁻¹) +
            (1 / 37 : ℝ) ^ 2 * ((61 : ℝ)⁻¹ + 1 / 37 + (61 : ℝ)⁻¹ * (1 / 37)) /
              ((1 - (61 : ℝ)⁻¹ ^ 2) * (1 - (1 / 37 : ℝ) ^ 2))) ≤ 4 / 100 := by norm_num
        linarith
      -- Even without swapping `p` and `S1`, `(37/36) * (183/169) * phi3(37) < 1.84 < 2`!!
      have hS1_le : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤
          (183 / 169 : ℝ) * (((37 : ℝ) ^ 2 + 37 + 1) / 37 ^ 2) := by
        rw [← Finset.mul_prod_erase C.S1 _ h13]
        have h13v : (((13 : ℕ) : ℝ) ^ 2 + (13 : ℕ) + 1) / ((13 : ℕ) : ℝ) ^ 2 = 183 / 169 := by norm_num
        rw [h13v]
        have h2 := prod_phi3_le_pow (by decide) her_card her_ge37
        rw [pow_one] at h2
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      exact abundancy_six_contradiction C.abundancy_split
        (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 37) (b := C.P.p) (by decide) hp37; norm_num at this; exact this))
        (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
        hS1_le hS2b_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
  · -- `p % 3 = 2` ⇒ `S1.card ≤ 1` ⇒ `S1 = {13}` and `Qbase = {61}`!
    have hS1_eq : C.S1 = {13} := T_eq_singleton_of_mem (C.S1_card_le_one_of_p_mod3_eq2 hp3_2) h13
    have hQ : C.Qbase = {61} := by
      dsimp only [LeafCtx.Qbase]; have hne1 : C.P.p % 3 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, hq₀]
    have hS1_val : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤ 183 / 169 := by
      rw [hS1_eq, prod_singleton]; norm_num
    have hsub_hit : C.S2hit ⊆ C.H 13 := by
      have h := C.S2hit_subset_biUnion; rw [hS1_eq, Finset.singleton_biUnion] at h; exact h
    by_cases hp5 : C.P.p = 5
    · -- Leaf 7a: `p = 5`, `S1 = {13}`, `q₀ = 61`
      have h5_not : 5 ∉ C.S2 := fun h ↦ (C.S2_props 5 h).2.2.2.2.2.2.2.1 hp5.symm
      have h11_not : 11 ∉ C.S2 := fun h ↦ by
        have := C.Imin_le_two (R := {13}) (by rw [hS1_eq]) h
        rw [hp5, hq₀, prod_singleton] at this; norm_num at this
      have h17_not : 17 ∉ C.S2 := fun h ↦ by
        have := C.Imin_le_two (R := {13}) (by rw [hS1_eq]) h
        rw [hp5, hq₀, prod_singleton] at this; norm_num at this
      have hq13_ge : ∀ q ∈ C.H 13, 341 ≤ q := by
        intro q hq
        obtain ⟨hqS2, hdvd⟩ := mem_filter.mp hq
        obtain ⟨_, hq_pr, _, _, hq5, hq6, _, _, _⟩ := C.S2_props q hqS2
        have hsm : (q ^ 2 + q + 1).primeFactors ⊆ ({13, 61} : Finset ℕ) := by
          have h := C.S2_smooth hqS2; rw [hQ, hS1_eq] at h
          intro x hx; have := h hx; simp only [mem_union, mem_insert, mem_singleton] at this ⊢; tauto
        by_contra hlt
        have hq_m13 : q % 13 = 3 ∨ q % 13 = 9 := by
          set r := q % 13
          have hrm : (r * r + r + 1) % 13 = 0 := by
            rw [← phi3_mod_eq q 13]; exact Nat.mod_eq_zero_of_dvd hdvd
          have hrlt : r < 13 := Nat.mod_lt q (by decide)
          interval_cases r <;> omega
        have hcases : q = 29 ∨ q = 35 ∨ q = 107 ∨ q = 113 ∨ q = 185 ∨ q = 191 ∨ q = 263 ∨ q = 269 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact not_smooth_two_of_strip (k₁ := 4) (k₂ := 4) (by decide) hsm (by decide) (by decide) (by decide)
        · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 7 ≠ 1) hq_pr
        · exact not_smooth_two_of_strip (k₁ := 4) (k₂ := 4) (by decide) hsm (by decide) (by decide) (by decide)
        · exact not_smooth_two_of_strip (k₁ := 4) (k₂ := 4) (by decide) hsm (by decide) (by decide) (by decide)
        · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 37 ≠ 1) hq_pr
        · exact not_smooth_two_of_strip (k₁ := 4) (k₂ := 4) (by decide) hsm (by decide) (by decide) (by decide)
        · exact not_smooth_two_of_strip (k₁ := 4) (k₂ := 4) (by decide) hsm (by decide) (by decide) (by decide)
        · exact not_smooth_two_of_strip (k₁ := 4) (k₂ := 4) (by decide) hsm (by decide) (by decide) (by decide)
      have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
          (((341 : ℝ) ^ 2 + 341 + 1) / 341 ^ 2) := by
        calc
          ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
            ≤ ∏ q ∈ C.H 13, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
              Finset.prod_le_prod_of_subset_of_one_le₀ hsub_hit
                (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
                (fun q hq _ ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
          _ ≤ (((341 : ℝ) ^ 2 + 341 + 1) / 341 ^ 2) ^ 1 := prod_phi3_le_pow (by decide) hH13 hq13_ge
          _ = _ := by ring
      let E7a : Finset ℕ := {61, 226981}
      have hS2base_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (5 / 100000 : ℝ))⁻¹ := by
        refine C.S2base_one_prime_concrete hQ (by decide) E7a
          (by intro M hM; simp only [E7a, mem_insert, mem_singleton] at hM; rcases hM with rfl | rfl <;> decide)
          (by
            intro M hM; simp only [E7a, mem_insert, mem_singleton] at hM
            rcases hM with rfl | rfl
            · exact primeFactors_pow_subset (a := 61) (i := 1) (by norm_num) (by decide)
            · exact primeFactors_pow_subset (a := 61) (i := 3) (by norm_num) (by decide))
          (by
            intro M hM; simp only [E7a, mem_insert, mem_singleton] at hM
            rcases hM with rfl | rfl
            · exact not_isSquare_between (s := 7) (by norm_num) (by norm_num)
            · exact not_isSquare_between (s := 476) (by norm_num) (by norm_num))
          (by
            intro q _ hmem; simp only [E7a, mem_insert, mem_singleton] at hmem
            rcases hmem with h | h
            · exact not_phi3_between (M := 61) (s := 15) (by norm_num) (by norm_num) (by decide) q h
            · exact not_phi3_between (M := 226981) (s := 952) (by norm_num) (by norm_num) (by decide) q h)
          (sa_hi := 10000 / 78102) (inv_sqrt_le_of_ge le_rfl (a := 78102 / 10000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
          (sum_h_lo := (10000 / 78103 : ℝ) + 10000 / 4764253) (by
            dsimp only [E7a]; rw [sum_pair (by decide)]
            have h1 := le_inv_sqrt_of_le_sq (M := 61) (by decide) (b := 78103 / 10000) (by norm_num) (by norm_num)
            have h2 := le_inv_sqrt_of_le_sq (M := 226981) (by decide) (b := 4764253 / 10000) (by norm_num) (by norm_num)
            linarith [show ((78103 / 10000 : ℝ))⁻¹ = 10000 / 78103 by norm_num,
                      show ((4764253 / 10000 : ℝ))⁻¹ = 10000 / 4764253 by norm_num])
          (B := 5 / 100000) (by norm_num) (by dsimp only [E7a]; rw [sum_pair (by decide)]; norm_num)
      exact abundancy_six_contradiction C.abundancy_split
        (sigma_div_pow_lt_of_eq C.P.hp_prime _ hp5)
        (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
        hS1_val hS2base_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · -- Leaf 7b: `p % 12 = 5`, `p ≥ 17`, `S1 = {13}`, `q₀ = 61`
      have hp17 : 17 ≤ C.P.p := by have := C.P.hp4; omega
      have hq13_ge : ∀ q ∈ C.H 13, 29 ≤ q := by
        intro q hq
        obtain ⟨hqS2, hdvd⟩ := mem_filter.mp hq
        obtain ⟨_, _, _, _, hq5, hq6, _, _, _⟩ := C.S2_props q hqS2
        by_contra hlt
        have hcases : q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
      have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
          (((29 : ℝ) ^ 2 + 29 + 1) / 29 ^ 2) := by
        calc
          ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
            ≤ ∏ q ∈ C.H 13, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
              Finset.prod_le_prod_of_subset_of_one_le₀ hsub_hit
                (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
                (fun q hq _ ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
          _ ≤ (((29 : ℝ) ^ 2 + 29 + 1) / 29 ^ 2) ^ 1 := prod_phi3_le_pow (by decide) hH13 hq13_ge
          _ = _ := by ring
      have hS2base_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (3 / 1000 : ℝ))⁻¹ := by
        refine C.S2base_one_prime_concrete hQ (by decide) {61}
          (by simp)
          (by intro M hM; simp only [mem_singleton] at hM; subst hM; exact primeFactors_pow_subset (a := 61) (i := 1) (by norm_num) (by decide))
          (by intro M hM; simp only [mem_singleton] at hM; subst hM; exact not_isSquare_between (s := 7) (by norm_num) (by norm_num))
          (by intro q _ hmem; simp only [mem_singleton] at hmem; exact not_phi3_between (M := 61) (s := 15) (by norm_num) (by norm_num) (by decide) q hmem)
          (sa_hi := 1000 / 7810) (inv_sqrt_le_of_ge le_rfl (a := 7810 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
          (sum_h_lo := 1000 / 7811) (by
            rw [sum_singleton]
            have h1 := le_inv_sqrt_of_le_sq (M := 61) (by decide) (b := 7811 / 1000) (by norm_num) (by norm_num)
            linarith [show ((7811 / 1000 : ℝ))⁻¹ = 1000 / 7811 by norm_num])
          (B := 3 / 1000) (by norm_num) (by rw [sum_singleton]; norm_num)
      exact abundancy_six_contradiction C.abundancy_split
        (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 17) (b := C.P.p) (by decide) hp17; norm_num at this; exact this))
        (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
        hS1_val hS2base_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)

/-! ### Closure of Leaf 4 (`q₀ = 13, p arbitrary`) -/

private lemma close_leaf4 {n : ℕ} (C : LeafCtx n) (hq₀ : C.q₀ = 13) : False := by
  have ⟨hxq, hx1, hx2, hx3⟩ := C.pos_factors
  have hp_ne3 : C.P.p ≠ 3 := by have := C.P.hp4; omega
  have hp_mod3_cases : C.P.p % 3 = 1 ∨ C.P.p % 3 = 2 := by
    have h0 : C.P.p % 3 ≠ 0 := fun h0 ↦ by
      rcases C.P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
      · omega
      · exact hp_ne3 h3.symm
    omega
  rcases hp_mod3_cases with hp3_1 | hp3_2
  · -- Leaf 4c: `p % 12 = 1`, `p ≥ 37` (since `p ≠ 13 = q₀`), `Qbase = {13, p}`
    have hp12 : C.P.p % 12 = 1 := by have := C.P.hp4; omega
    have hp_ne13 : C.P.p ≠ 13 := by rw [← hq₀]; exact C.hq₀_ne_p.symm
    have hp37 : 37 ≤ C.P.p := by
      rcases prime_mod12_eq1_skip13 C.P.hp_prime hp12 hp_ne13 with hin | hge
      · simp only [mem_insert, mem_singleton] at hin; omega
      · omega
    have hQ : C.Qbase = {13, C.P.p} := by dsimp only [LeafCtx.Qbase]; simp only [hp3_1, ↓reduceIte, hq₀]
    have hQ4 : ∀ a ∈ C.Qbase, a % 4 = 1 := by
      intro a ha; rw [hQ] at ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · rfl
      · exact C.P.hp4
    have hS5 : ∀ q ∈ C.S2base, 5 ≤ q := fun q hq ↦ (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
    have hS_sm : ∀ q ∈ C.S2base, (q ^ 2 + q + 1).primeFactors ⊆ ({13, C.P.p} : Finset ℕ) := by
      intro q hq; rw [← hQ]; exact (mem_filter.mp hq).2
    have hno13 : ∀ q ∈ C.S2base, q ^ 2 + q + 1 ≠ 13 := fun q hq ↦
      not_phi3_of_eq_val (a := 3) (by norm_num) (by have := hS5 q hq; omega)
    have hs13_0 : (0 : ℝ) < (Real.sqrt (13 : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hsp_0 : (0 : ℝ) < (Real.sqrt (C.P.p : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr C.P.hp_prime.pos))
    have hi13_0 : (0 : ℝ) < (13 : ℝ)⁻¹ := by norm_num
    have hip_0 : (0 : ℝ) < (C.P.p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr C.P.hp_prime.pos)
    have hs13_le : (Real.sqrt (13 : ℝ))⁻¹ ≤ (1000 / 3605 : ℝ) :=
      inv_sqrt_le_of_ge le_rfl (a := 3605 / 1000) (by norm_num) (by norm_num) (by norm_num)
    -- `S2hit.card ≤ 4` ALWAYS (`|S1| ≤ 2`, each `|H r| ≤ 2`)
    have hS2hit_card : C.S2hit.card ≤ 4 := by
      calc C.S2hit.card ≤ (C.S1.biUnion C.H).card := Finset.card_le_card C.S2hit_subset_biUnion
        _ ≤ ∑ r ∈ C.S1, (C.H r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ C.S1, 2 := Finset.sum_le_sum fun r hr ↦ C.H_card_le_two hr
        _ = C.S1.card * 2 := by simp
        _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 C.S1_card_le_two
        _ = 4 := by norm_num
    -- Reusable `S2base` bounds for `p ∈ Q1` vs `p ∉ Q1`
    have hS2b_Q1 : (∃ q ∈ C.S2base, q ^ 2 + q + 1 = C.P.p) →
        3541 ≤ C.P.p ∧ ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (5 / 100 : ℝ))⁻¹ := by
      rintro ⟨q0, hq0, hq0_eq⟩
      have hq0S2 := (mem_filter.mp hq0).1
      have ⟨_, hp3541⟩ := euler_prime_in_Q1_ge_3541 C.P.hp_prime C.P.hp4
        (C.S2_props q0 hq0S2).2.1 (C.S2_props q0 hq0S2).2.2.2.2.1 (C.S2_props q0 hq0S2).2.2.2.1 hq0_eq.symm
      refine ⟨hp3541, ?_⟩
      have hub := (prod_phi3_two_prime_euler_bound (by decide : Nat.Prime 13) C.P.hp_prime hp_ne13.symm hS5 hS_sm).2.1 hno13
      have hsp_le : (Real.sqrt (C.P.p : ℝ))⁻¹ ≤ (10 / 595 : ℝ) :=
        inv_sqrt_le_of_ge hp3541 (a := 595 / 10) (by norm_num) (by norm_num) (by norm_num)
      have hip_le : (C.P.p : ℝ)⁻¹ ≤ (1 / 3541 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp3541)
      have hm1 := euler_two_excl_left_mono hs13_0 hs13_le (by norm_num) hsp_0 hsp_le (by norm_num)
      have hm2 := euler_two_excl_left_mono hi13_0 le_rfl (by norm_num) hip_0 hip_le (by norm_num)
      refine le_trans hub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_one_sub (by norm_num)))
      have hnum : ((1000 / 3605 : ℝ) ^ 3 / (1 - (1000 / 3605 : ℝ) ^ 2) +
          (10 / 595 : ℝ) / (1 - 1000 / 3605) +
          (10 / 595 : ℝ) ^ 2 * ((1000 / 3605 : ℝ) + 10 / 595 + (1000 / 3605) * (10 / 595)) /
            ((1 - (1000 / 3605 : ℝ) ^ 2) * (1 - (10 / 595 : ℝ) ^ 2))) +
        (29 / 25 : ℝ) * ((13 : ℝ)⁻¹ ^ 3 / (1 - (13 : ℝ)⁻¹ ^ 2) +
          (1 / 3541 : ℝ) / (1 - (13 : ℝ)⁻¹) +
          (1 / 3541 : ℝ) ^ 2 * ((13 : ℝ)⁻¹ + 1 / 3541 + (13 : ℝ)⁻¹ * (1 / 3541)) /
            ((1 - (13 : ℝ)⁻¹ ^ 2) * (1 - (1 / 3541 : ℝ) ^ 2))) ≤ 5 / 100 := by norm_num
      linarith
    have hS2b_notQ1 : (∀ q ∈ C.S2base, q ^ 2 + q + 1 ≠ C.P.p) →
        ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (105 / 1000 : ℝ) / 2)⁻¹ ^ 2 := by
      intro hp_in
      have hub := (prod_phi3_two_prime_euler_bound (by decide : Nat.Prime 13) C.P.hp_prime hp_ne13.symm hS5 hS_sm).2.2 hno13 hp_in
      have hsp_le : (Real.sqrt (C.P.p : ℝ))⁻¹ ≤ (1000 / 6082 : ℝ) :=
        inv_sqrt_le_of_ge hp37 (a := 6082 / 1000) (by norm_num) (by norm_num) (by norm_num)
      have hip_le : (C.P.p : ℝ)⁻¹ ≤ (1 / 37 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp37)
      have hm1 := euler_two_excl_both_mono hs13_0 hs13_le (by norm_num) hsp_0 hsp_le (by norm_num)
      have hm2 := euler_two_excl_both_mono hi13_0 le_rfl (by norm_num) hip_0 hip_le (by norm_num)
      refine le_trans hub (le_trans (Real.exp_le_exp.mpr ?_) (exp_le_inv_pow (k := 2) (by decide) (by norm_num)))
      have hnum : ((1000 / 3605 : ℝ) ^ 3 / (1 - (1000 / 3605 : ℝ) ^ 2) +
          (1000 / 3605 : ℝ) * (1000 / 6082) / (1 - 1000 / 3605) +
          (1000 / 6082 : ℝ) ^ 2 * ((1000 / 3605 : ℝ) + 1000 / 6082 + (1000 / 3605) * (1000 / 6082)) /
            ((1 - (1000 / 3605 : ℝ) ^ 2) * (1 - (1000 / 6082 : ℝ) ^ 2))) +
        (29 / 25 : ℝ) * ((13 : ℝ)⁻¹ ^ 3 / (1 - (13 : ℝ)⁻¹ ^ 2) +
          (13 : ℝ)⁻¹ * (1 / 37) / (1 - (13 : ℝ)⁻¹) +
          (1 / 37 : ℝ) ^ 2 * ((13 : ℝ)⁻¹ + 1 / 37 + (13 : ℝ)⁻¹ * (1 / 37)) /
            ((1 - (13 : ℝ)⁻¹ ^ 2) * (1 - (1 / 37 : ℝ) ^ 2))) ≤ 105 / 1000 := by norm_num
      linarith
    -- Split by Mod-4 parity of `S1`!
    by_cases hall1 : ∀ r ∈ C.S1, r % 4 = 1
    · -- Subcase 4c-i: ZERO primes in `S1` are `≡ 3 (mod 4)`!
      have hall4 : ∀ r ∈ C.Qbase ∪ C.S1, r % 4 = 1 := fun r hr ↦ by
        rcases mem_union.mp hr with h | h
        · exact hQ4 r h
        · exact hall1 r h
      let L4 : Finset ℕ := {47, 59, 71, 131}
      have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
          ∏ c ∈ L4, (((c : ℝ) ^ 2 + (c : ℝ) + 1) / (c : ℝ) ^ 2) := by
        refine prod_antitone_le_finset (f := fun q ↦ (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) (lo := 1)
          phi3_ratio_ge_one (fun a b ha hab ↦ phi3_ratio_antitone ha hab)
          (by simpa [L4] using hS2hit_card)
          (fun q hq ↦ by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)
          (fun c hc ↦ by simp only [L4, mem_insert, mem_singleton] at hc; omega)
          131 (by decide)
          (fun c hc ↦ by simp only [L4, mem_insert, mem_singleton] at hc; omega)
          (fun q hq ↦ by
            obtain ⟨hqh, hqnot⟩ := mem_sdiff.mp hq
            rcases C.S2_mod4_filter hall4 (mem_sdiff.mp hqh).1 with hin | hge
            · exact absurd hin hqnot
            · exact hge)
      have hL4_val : ∏ c ∈ L4, (((c : ℝ) ^ 2 + (c : ℝ) + 1) / (c : ℝ) ^ 2) =
          ((47 : ℝ) ^ 2 + 47 + 1) / 47 ^ 2 * (((59 : ℝ) ^ 2 + 59 + 1) / 59 ^ 2) *
          (((71 : ℝ) ^ 2 + 71 + 1) / 71 ^ 2) * (((131 : ℝ) ^ 2 + 131 + 1) / 131 ^ 2) := by
        dsimp only [L4]; rw [prod_insert (by decide), prod_insert (by decide), prod_pair (by decide)]; ring
      rw [hL4_val] at hS2hit_le
      have hS1_ge37_61 : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤
          ((37 : ℝ) ^ 2 + 37 + 1) / 37 ^ 2 * (((61 : ℝ) ^ 2 + 61 + 1) / 61 ^ 2) := by
        let L37 : Finset ℕ := {37, 61}
        have h := prod_antitone_le_finset (f := fun r ↦ (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2))
          (S := C.S1) (L := L37) (lo := 1)
          phi3_ratio_ge_one (fun a b ha hab ↦ phi3_ratio_antitone ha hab)
          (by have hL : L37.card = 2 := by decide
              have hS := C.S1_card_le_two; omega)
          (fun r hr ↦ by have := (C.S1_props r hr).2.2.2.2.1; omega)
          (fun c hc ↦ by simp only [L37, mem_insert, mem_singleton] at hc; omega)
          61 (by decide)
          (fun c hc ↦ by simp only [L37, mem_insert, mem_singleton] at hc; omega)
          (fun r hr ↦ by
            obtain ⟨hrS1, hrnot⟩ := mem_sdiff.mp hr
            obtain ⟨_, hr_pr, _, hr3, _, _, hne13, _⟩ := C.S1_props r hrS1
            rw [hq₀] at hne13
            have hr4 := hall1 r hrS1
            rcases prime_mod12_eq1_skip13 hr_pr (by omega) hne13 with hin | hge
            · simp only [mem_insert, mem_singleton] at hin
              rcases hin with rfl | rfl | rfl
              · exact absurd (by decide : 37 ∈ L37) hrnot
              · exact absurd (by decide : 61 ∈ L37) hrnot
              · decide
            · omega)
        dsimp only [L37] at h; rw [prod_pair (by decide)] at h; exact h
      by_cases hp_in : ∃ q ∈ C.S2base, q ^ 2 + q + 1 = C.P.p
      · obtain ⟨hp3541, hS2b_le⟩ := hS2b_Q1 hp_in
        exact abundancy_six_contradiction C.abundancy_split
          (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 3541) (b := C.P.p) (by decide) hp3541; norm_num at this; exact this))
          (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
          hS1_ge37_61 hS2b_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      · push Not at hp_in
        have hS2b_le := hS2b_notQ1 hp_in
        -- Even without swapping `p` and `S1`, `(13/9)*(37/36)*(13/12)*phi3(37)*phi3(61)*L4*(1-0.105/2)^-2 = 1.981 < 2`!
        exact abundancy_six_contradiction C.abundancy_split
          (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 37) (b := C.P.p) (by decide) hp37; norm_num at this; exact this))
          (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
          hS1_ge37_61 hS2b_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
    · -- Subcase 4c-ii: `∃ r₁ ∈ S1, r₁ % 4 = 3` ⇒ Mod-4 parity forces `S1 = {r₁, r₂}` both `≡ 7 (mod 12)`!
      push Not at hall1
      obtain ⟨ra, hraS1, hra_ne1⟩ := hall1
      have hra4 : ra % 4 = 3 := by have := (C.S1_props ra hraS1).2.2.2.2.2.1; omega
      obtain ⟨rb, hrbS1, hrb_ne_ra, hrb4, hrb_dvd⟩ := C.mod4_parity hQ4 hraS1 hra4
      have hS1_eq : C.S1 = {ra, rb} := by
        have hsub : ({ra, rb} : Finset ℕ) ⊆ C.S1 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hcard : ({ra, rb} : Finset ℕ).card = 2 := card_pair hrb_ne_ra.symm
        exact (Finset.eq_of_subset_of_card_le hsub (by have := C.S1_card_le_two; omega)).symm
      obtain ⟨ra', hra'S1, hra'_ne_rb, _, hra'_dvd⟩ := C.mod4_parity hQ4 hrbS1 hrb4
      have hra'_eq : ra' = ra := by
        rw [hS1_eq] at hra'S1; simp only [mem_insert, mem_singleton] at hra'S1
        rcases hra'S1 with rfl | rfl
        · rfl
        · exact absurd rfl hra'_ne_rb
      rw [hra'_eq] at hra'_dvd
      -- Order `r₁ < r₂` from `{ra, rb}`
      have hge2000 : ∀ r ∈ C.S1, 2000 ≤ r := by
        have hboth : 2000 ≤ ra ∧ 2000 ≤ rb := by
          rcases lt_or_gt_of_ne hrb_ne_ra.symm with hlt | hgt
          · have h1 := leaf4c2_r1_ge_2000 hlt (C.S1_props ra hraS1).2.2.2.2.1
              (by have := (C.S1_props ra hraS1).2.2.2.1; omega) hrb_dvd
              (dvd_trans hra'_dvd ⟨3, by rw [mul_comm, Nat.mul_div_cancel' ((three_dvd_phi3_iff rb).mpr (C.S1_props rb hrbS1).2.2.2.1)]⟩)
            exact ⟨h1, by omega⟩
          · have h1 := leaf4c2_r1_ge_2000 hgt (C.S1_props rb hrbS1).2.2.2.2.1
              (by have := (C.S1_props rb hrbS1).2.2.2.1; omega) hra'_dvd
              (dvd_trans hrb_dvd ⟨3, by rw [mul_comm, Nat.mul_div_cancel' ((three_dvd_phi3_iff ra).mpr (C.S1_props ra hraS1).2.2.2.1)]⟩)
            exact ⟨by omega, h1⟩
        intro r hr; rw [hS1_eq] at hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact hboth.1
        · exact hboth.2
      have hS1_le : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤
          (((2000 : ℝ) ^ 2 + 2000 + 1) / 2000 ^ 2) ^ 2 :=
        prod_phi3_le_pow (by decide) C.S1_card_le_two hge2000
      have hS2hit_ge : ∀ q ∈ C.S2hit, 44 ≤ q := by
        intro q hq
        obtain ⟨r, hrS1, hqH⟩ := mem_biUnion.mp (C.S2hit_subset_biUnion hq)
        exact phi3_ge_of_dvd (mem_filter.mp hqH).2 (hge2000 r hrS1) (by norm_num : 43 ^ 2 + 43 + 1 < 2000)
      have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
          (((44 : ℝ) ^ 2 + 44 + 1) / 44 ^ 2) ^ 4 :=
        prod_phi3_le_pow (by decide) hS2hit_card hS2hit_ge
      by_cases hp_in : ∃ q ∈ C.S2base, q ^ 2 + q + 1 = C.P.p
      · obtain ⟨hp3541, hS2b_le⟩ := hS2b_Q1 hp_in
        exact abundancy_six_contradiction C.abundancy_split
          (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 3541) (b := C.P.p) (by decide) hp3541; norm_num at this; exact this))
          (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
          hS1_le hS2b_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      · push Not at hp_in
        have hS2b_le := hS2b_notQ1 hp_in
        exact abundancy_six_contradiction C.abundancy_split
          (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 37) (b := C.P.p) (by decide) hp37; norm_num at this; exact this))
          (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
          hS1_le hS2b_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
  · -- Leaf 4a & 4b: `p % 3 = 2` ⇒ `S1.card ≤ 1` and `Qbase = {13}`!
    have hS1_card1 : C.S1.card ≤ 1 := C.S1_card_le_one_of_p_mod3_eq2 hp3_2
    have hQ : C.Qbase = {13} := by
      dsimp only [LeafCtx.Qbase]; have hne1 : C.P.p % 3 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, hq₀]
    -- Every `r ∈ S1` satisfies `49468 ≤ r` (via `leaf4_single_S1_ge_49468`)!
    have hr_ge : ∀ r ∈ C.S1, 49468 ≤ r := by
      intro r hr
      have hS1_eq : C.S1 = {r} := T_eq_singleton_of_mem hS1_card1 hr
      have hcl := C.S1_closure hr
      rw [hQ, hS1_eq, erase_singleton, union_empty] at hcl
      exact leaf4_single_S1_ge_49468 (C.S1_props r hr).2.1 (C.S1_props r hr).2.2.2.1 hcl
    have hS1_le : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤
        (((49468 : ℝ) ^ 2 + 49468 + 1) / 49468 ^ 2) := by
      have h := prod_phi3_le_pow (by decide) hS1_card1 hr_ge
      rwa [pow_one] at h
    have hS2hit_card : C.S2hit.card ≤ 2 := by
      calc C.S2hit.card ≤ (C.S1.biUnion C.H).card := Finset.card_le_card C.S2hit_subset_biUnion
        _ ≤ ∑ r ∈ C.S1, (C.H r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ C.S1, 2 := Finset.sum_le_sum fun r hr ↦ C.H_card_le_two hr
        _ = C.S1.card * 2 := by simp
        _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 hS1_card1
        _ = 2 := by norm_num
    have hS2hit_ge : ∀ q ∈ C.S2hit, 222 ≤ q := by
      intro q hq
      obtain ⟨r, hrS1, hqH⟩ := mem_biUnion.mp (C.S2hit_subset_biUnion hq)
      exact phi3_ge_of_dvd (mem_filter.mp hqH).2 (hr_ge r hrS1) (by norm_num : 221 ^ 2 + 221 + 1 < 49468)
    have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
        (((222 : ℝ) ^ 2 + 222 + 1) / 222 ^ 2) ^ 2 :=
      prod_phi3_le_pow (by decide) hS2hit_card hS2hit_ge
    let E4a : Finset ℕ := {13, 2197, 371293}
    have hS2base_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (2 / 10000 : ℝ))⁻¹ := by
      refine C.S2base_one_prime_concrete hQ (by decide) E4a
        (by intro M hM; simp only [E4a, mem_insert, mem_singleton] at hM; rcases hM with rfl | rfl | rfl <;> decide)
        (by
          intro M hM; simp only [E4a, mem_insert, mem_singleton] at hM
          rcases hM with rfl | rfl | rfl
          · exact primeFactors_pow_subset (a := 13) (i := 1) (by norm_num) (by decide)
          · exact primeFactors_pow_subset (a := 13) (i := 3) (by norm_num) (by decide)
          · exact primeFactors_pow_subset (a := 13) (i := 5) (by norm_num) (by decide))
        (by
          intro M hM; simp only [E4a, mem_insert, mem_singleton] at hM
          rcases hM with rfl | rfl | rfl
          · exact not_isSquare_between (s := 3) (by norm_num) (by norm_num)
          · exact not_isSquare_between (s := 46) (by norm_num) (by norm_num)
          · exact not_isSquare_between (s := 609) (by norm_num) (by norm_num))
        (by
          intro q hq hmem; simp only [E4a, mem_insert, mem_singleton] at hmem
          have hq5 := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
          rcases hmem with h | h | h
          · exact not_phi3_of_eq_val (a := 3) (by norm_num) (by omega) h
          · exact not_phi3_between (M := 2197) (s := 93) (by norm_num) (by norm_num) (by decide) q h
          · exact not_phi3_between (M := 371293) (s := 1218) (by norm_num) (by norm_num) (by decide) q h)
        (sa_hi := 10000 / 36055) (inv_sqrt_le_of_ge le_rfl (a := 36055 / 10000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        (sum_h_lo := (10000 / 36056 : ℝ) + 10000 / 468722 + 10000 / 6093382) (by
          dsimp only [E4a]; rw [sum_insert (by decide), sum_pair (by decide)]
          have h1 := le_inv_sqrt_of_le_sq (M := 13) (by decide) (b := 36056 / 10000) (by norm_num) (by norm_num)
          have h2 := le_inv_sqrt_of_le_sq (M := 2197) (by decide) (b := 468722 / 10000) (by norm_num) (by norm_num)
          have h3 := le_inv_sqrt_of_le_sq (M := 371293) (by decide) (b := 6093382 / 10000) (by norm_num) (by norm_num)
          linarith [show ((36056 / 10000 : ℝ))⁻¹ = 10000 / 36056 by norm_num,
                    show ((468722 / 10000 : ℝ))⁻¹ = 10000 / 468722 by norm_num,
                    show ((6093382 / 10000 : ℝ))⁻¹ = 10000 / 6093382 by norm_num])
        (B := 2 / 10000) (by norm_num) (by dsimp only [E4a]; rw [sum_insert (by decide), sum_pair (by decide)]; norm_num)
    -- Both `p = 5` and `p ≥ 17` close IMMEDIATELY with `p ≥ 5`!
    have hp5 : 5 ≤ C.P.p := (params_basic C.hn C.hodd C.P).2.2.2.1
    exact abundancy_six_contradiction C.abundancy_split
      (lt_of_lt_of_le (sigma_div_pow_lt C.P.hp_prime _) (by have := prime_ratio_antitone (a := 5) (b := C.P.p) (by decide) hp5; norm_num at this; exact this))
      (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
      hS1_le hS2base_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-! ### Closure of Leaf 2 (`p = 13, 7 ∈ S1, q₀ = 19`) -/

private lemma close_leaf2 {n : ℕ} (C : LeafCtx n)
    (hp : C.P.p = 13) (h7 : 7 ∈ C.S1) (hq₀ : C.q₀ = 19) : False := by
  have h5_not : 5 ∉ C.S2 := C.not_five_mem_S2_of_seven (Nat.dvd_of_mem_primeFactors (C.S1_props 7 h7).1)
  have h11_not : 11 ∉ C.S2 := fun h ↦ by
    have := C.Imin_le_two (R := {7}) (Finset.singleton_subset_iff.mpr h7) h
    rw [hp, hq₀, prod_singleton] at this; norm_num at this
  have h17_not : 17 ∉ C.S2 := fun h ↦ by
    have := C.Imin_le_two (R := {7}) (Finset.singleton_subset_iff.mpr h7) h
    rw [hp, hq₀, prod_singleton] at this; norm_num at this
  have hp_notS2 : C.P.p ∉ C.S2 := fun h ↦ (C.S2_props C.P.p h).2.2.2.2.2.2.2.1 rfl
  have hH7 : (C.H 7).card ≤ 1 := by
    obtain ⟨hp_mem, hfp, hα, _⟩ := params_basic C.hn C.hodd C.P
    refine C.H_card_le_one h7 hp_mem hp_notS2 ?_
    rw [hfp]
    exact dvd_trans (by omega : 7 ∣ C.P.p + 1) (one_add_dvd_sigma_one_prime_pow_of_odd C.P.hp_prime hα)
  have hQ : C.Qbase = {13, 19} := by dsimp only [LeafCtx.Qbase]; rw [hp, hq₀]; simp [pair_comm]
  have hr_unk_ge : ∀ r ∈ C.S1.erase 7, 6000 ≤ r := by
    intro r hr
    obtain ⟨hne7, hrS1⟩ := mem_erase.mp hr
    obtain ⟨_, _, _, _, hr7, hr6, hne19, hne13⟩ := C.S1_props r hrS1
    rw [hq₀] at hne19; rw [hp] at hne13
    have hS1_er : C.S1.erase r = {7} := by
      have h7_in : 7 ∈ C.S1.erase r := mem_erase.mpr ⟨hne7.symm, h7⟩
      have hcard : (C.S1.erase r).card ≤ 1 := by
        have := C.S1_card_le_two; have := Finset.card_erase_of_mem hrS1; omega
      exact T_eq_singleton_of_mem hcard h7_in
    have hsm : ((r ^ 2 + r + 1) / 3).primeFactors ⊆ ({7, 13, 19} : Finset ℕ) := by
      have hcl := C.S1_closure hrS1
      rw [hQ, hS1_er] at hcl
      intro x hx; have := hcl hx; simp only [mem_union, mem_insert, mem_singleton] at this ⊢; tauto
    exact leaf2_r_ge_6000 hr7 hr6 hne7 hne13 hne19 hsm
  have hq7_ge : ∀ q ∈ C.H 7, 205 ≤ q := by
    intro q hq
    obtain ⟨hqS2, hdvd7⟩ := mem_filter.mp hq
    obtain ⟨_, hq_pr, _, _, hq5, hq6, _, _, _⟩ := C.S2_props q hqS2
    by_cases hhit_unk : ∃ r ∈ C.S1.erase 7, r ∣ q ^ 2 + q + 1
    · obtain ⟨r, hr, hr_dvd⟩ := hhit_unk
      have hr_pr := (C.S1_props r (mem_erase.mp hr).2).2.1
      have hne7 : r ≠ 7 := (mem_erase.mp hr).1
      have hcop : Nat.Coprime 7 r := (Nat.coprime_primes (by decide) hr_pr).mpr hne7.symm
      have h7r_dvd : 7 * r ∣ q ^ 2 + q + 1 := hcop.mul_dvd_of_dvd_of_dvd hdvd7 hr_dvd
      have h7r_ge : 42000 ≤ 7 * r := by have := hr_unk_ge r hr; omega
      exact phi3_ge_of_dvd h7r_dvd h7r_ge (by norm_num : 204 ^ 2 + 204 + 1 < 42000)
    · push Not at hhit_unk
      have hsm : (q ^ 2 + q + 1).primeFactors ⊆ ({7, 13, 19} : Finset ℕ) := by
        intro p hp'
        have hin := C.S2_smooth hqS2 hp'
        rw [hQ] at hin
        rcases mem_union.mp hin with hqb | hs1
        · simp only [mem_insert, mem_singleton] at hqb ⊢; tauto
        · by_cases hp7 : p = 7
          · simp [hp7]
          · exfalso
            exact hhit_unk p (mem_erase.mpr ⟨hp7, hs1⟩) (Nat.dvd_of_mem_primeFactors hp')
      by_contra hlt
      have hq_m7 : q % 7 = 2 ∨ q % 7 = 4 := by
        set r := q % 7
        have hrm : (r * r + r + 1) % 7 = 0 := by
          rw [← phi3_mod_eq q 7]; exact Nat.mod_eq_zero_of_dvd hdvd7
        have hrlt : r < 7 := Nat.mod_lt q (by decide)
        interval_cases r <;> omega
      have hcases : q = 11 ∨ q = 23 ∨ q = 53 ∨ q = 65 ∨ q = 95 ∨ q = 107 ∨ q = 137 ∨ q = 149 ∨ q = 179 ∨ q = 191 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h11_not hqS2
      · exact not_smooth_three_of_strip (k₁ := 4) (k₂ := 4) (k₃ := 4) (by decide) hsm (by decide) (by decide) (by decide) (by decide)
      · exact not_smooth_three_of_strip (k₁ := 4) (k₂ := 4) (k₃ := 4) (by decide) hsm (by decide) (by decide) (by decide) (by decide)
      · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 13 ≠ 1) hq_pr
      · exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 19 ≠ 1) hq_pr
      · exact not_smooth_three_of_strip (k₁ := 4) (k₂ := 4) (k₃ := 4) (by decide) hsm (by decide) (by decide) (by decide) (by decide)
      · exact not_smooth_three_of_strip (k₁ := 4) (k₂ := 4) (k₃ := 4) (by decide) hsm (by decide) (by decide) (by decide) (by decide)
      · exact not_smooth_three_of_strip (k₁ := 4) (k₂ := 4) (k₃ := 4) (by decide) hsm (by decide) (by decide) (by decide) (by decide)
      · exact not_smooth_three_of_strip (k₁ := 4) (k₂ := 4) (k₃ := 4) (by decide) hsm (by decide) (by decide) (by decide) (by decide)
      · exact not_smooth_three_of_strip (k₁ := 4) (k₂ := 4) (k₃ := 4) (by decide) hsm (by decide) (by decide) (by decide) (by decide)
  have hS1_er_card : (C.S1.erase 7).card ≤ 1 := by
    have := C.S1_card_le_two; have := Finset.card_erase_of_mem h7; omega
  have hS1_val : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤
      (57 / 49 : ℝ) * (((6000 : ℝ) ^ 2 + 6000 + 1) / 6000 ^ 2) := by
    rw [← Finset.mul_prod_erase C.S1 _ h7]
    have h7v : (((7 : ℕ) : ℝ) ^ 2 + (7 : ℕ) + 1) / ((7 : ℕ) : ℝ) ^ 2 = 57 / 49 := by norm_num
    rw [h7v]
    have h2 := prod_phi3_le_pow (by decide) hS1_er_card hr_unk_ge
    rw [pow_one] at h2
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      (((205 : ℝ) ^ 2 + 205 + 1) / 205 ^ 2) * (((77 : ℝ) ^ 2 + 77 + 1) / 77 ^ 2) ^ 2 := by
    rcases (C.S1.erase 7).eq_empty_or_nonempty with hemp | ⟨r, hr⟩
    · have hS1_eq : C.S1 = {7} := by
        ext x; constructor
        · intro hx; by_cases hx7 : x = 7
          · simp [hx7]
          · exfalso; have : x ∈ C.S1.erase 7 := mem_erase.mpr ⟨hx7, hx⟩; rw [hemp] at this; exact absurd this (notMem_empty _)
        · intro hx; simp only [mem_singleton] at hx; rwa [hx]
      have hsub : C.S2hit ⊆ C.H 7 := by
        have h := C.S2hit_subset_biUnion; rw [hS1_eq, Finset.singleton_biUnion] at h; exact h
      calc
        ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
          ≤ ∏ q ∈ C.H 7, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
            Finset.prod_le_prod_of_subset_of_one_le₀ hsub
              (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
              (fun q hq _ ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
        _ ≤ (((205 : ℝ) ^ 2 + 205 + 1) / 205 ^ 2) ^ 1 := prod_phi3_le_pow (by decide) hH7 hq7_ge
        _ ≤ _ := by norm_num
    · have hS1_eq : C.S1 = {7, r} := by
        have her : C.S1.erase 7 = {r} := T_eq_singleton_of_mem hS1_er_card hr
        rw [← Finset.insert_erase h7, her]
      have hrS1 : r ∈ C.S1 := (mem_erase.mp hr).2
      have hqr_ge : ∀ q ∈ C.H r, 77 ≤ q := fun q hq ↦
        phi3_ge_of_dvd (mem_filter.mp hq).2 (hr_unk_ge r hr) (by norm_num : 76 ^ 2 + 76 + 1 < 6000)
      have hsub : C.S2hit ⊆ C.H 7 ∪ C.H r := by
        have h := C.S2hit_subset_biUnion; rw [hS1_eq, Finset.biUnion_insert, Finset.singleton_biUnion] at h; exact h
      calc
        ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)
          ≤ ∏ q ∈ C.H 7 ∪ C.H r, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
            Finset.prod_le_prod_of_subset_of_one_le₀ hsub
              (fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_sdiff.mp hq).1).2.2.2.2.1; omega)))
              (fun q hq _ ↦ by
                have hqS2 : q ∈ C.S2 := by rcases mem_union.mp hq with h | h <;> exact (mem_filter.mp h).1
                exact phi3_ratio_ge_one q (by have := (C.S2_props q hqS2).2.2.2.2.1; omega))
        _ ≤ (∏ q ∈ C.H 7, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) *
            (∏ q ∈ C.H r, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) :=
            prod_union_le_mul_of_one_le
              (fun q hq ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
              (fun q hq ↦ phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega))
        _ ≤ (((205 : ℝ) ^ 2 + 205 + 1) / 205 ^ 2) ^ 1 * (((77 : ℝ) ^ 2 + 77 + 1) / 77 ^ 2) ^ 2 :=
            mul_le_mul (prod_phi3_le_pow (by decide) hH7 hq7_ge)
              (prod_phi3_le_pow (by decide) (C.H_card_le_two hrS1) hqr_ge)
              (Finset.prod_nonneg fun q hq ↦ le_trans zero_le_one (phi3_ratio_ge_one q (by have := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1; omega)))
              (by positivity)
        _ = _ := by ring
  let E2 : Finset ℕ := {13, 19, 247, 2197, 3211, 4693, 6859, 41743, 89167, 371293}
  have hS2base_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (65 / 10000 : ℝ))⁻¹ := by
    refine C.S2base_two_prime_concrete hQ (by decide) (by decide) (by decide) E2
      (by intro M hM; simp only [E2, mem_insert, mem_singleton] at hM; rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by
        intro M hM; simp only [E2, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 1) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 0) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 1) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 3) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 2) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 1) (j := 2) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 0) (j := 3) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 3) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 1) (j := 3) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 13) (b := 19) (i := 5) (j := 0) (by norm_num) (by decide) (by decide))
      (by
        intro M hM; simp only [E2, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact not_isSquare_between (s := 3) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 4) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 15) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 46) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 56) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 68) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 82) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 204) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 298) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 609) (by norm_num) (by norm_num))
      (by
        intro q hq hmem; simp only [E2, mem_insert, mem_singleton] at hmem
        have hq5 := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
        have hq6 := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.2.1
        rcases hmem with h | h | h | h | h | h | h | h | h | h
        · exact not_phi3_of_eq_val (a := 3) (by norm_num) (by omega) h
        · exact not_phi3_between (M := 19) (s := 8) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 247) (s := 31) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 2197) (s := 93) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 3211) (s := 113) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_of_eq_val (a := 68) (by norm_num) (by omega) h
        · exact not_phi3_between (M := 6859) (s := 165) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 41743) (s := 408) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 89167) (s := 597) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 371293) (s := 1218) (by norm_num) (by norm_num) (by decide) q h)
      (sa_hi := 10000 / 36055) (inv_sqrt_le_of_ge le_rfl (a := 36055 / 10000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sb_hi := 10000 / 43588) (inv_sqrt_le_of_ge le_rfl (a := 43588 / 10000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sum_h_lo := (10000 / 36056 : ℝ) + 10000 / 43589 + 10000 / 157163 + 10000 / 468722 +
        10000 / 566657 + 10000 / 685055 + 10000 / 828191 + 10000 / 2043111 + 10000 / 2986085 + 10000 / 6093382) (by
        dsimp only [E2]
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
          sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
        have h1 := le_inv_sqrt_of_le_sq (M := 13) (by decide) (b := 36056 / 10000) (by norm_num) (by norm_num)
        have h2 := le_inv_sqrt_of_le_sq (M := 19) (by decide) (b := 43589 / 10000) (by norm_num) (by norm_num)
        have h3 := le_inv_sqrt_of_le_sq (M := 247) (by decide) (b := 157163 / 10000) (by norm_num) (by norm_num)
        have h4 := le_inv_sqrt_of_le_sq (M := 2197) (by decide) (b := 468722 / 10000) (by norm_num) (by norm_num)
        have h5 := le_inv_sqrt_of_le_sq (M := 3211) (by decide) (b := 566657 / 10000) (by norm_num) (by norm_num)
        have h6 := le_inv_sqrt_of_le_sq (M := 4693) (by decide) (b := 685055 / 10000) (by norm_num) (by norm_num)
        have h7 := le_inv_sqrt_of_le_sq (M := 6859) (by decide) (b := 828191 / 10000) (by norm_num) (by norm_num)
        have h8 := le_inv_sqrt_of_le_sq (M := 41743) (by decide) (b := 2043111 / 10000) (by norm_num) (by norm_num)
        have h9 := le_inv_sqrt_of_le_sq (M := 89167) (by decide) (b := 2986085 / 10000) (by norm_num) (by norm_num)
        have h10 := le_inv_sqrt_of_le_sq (M := 371293) (by decide) (b := 6093382 / 10000) (by norm_num) (by norm_num)
        linarith [show ((36056 / 10000 : ℝ))⁻¹ = 10000 / 36056 by norm_num,
                  show ((43589 / 10000 : ℝ))⁻¹ = 10000 / 43589 by norm_num,
                  show ((157163 / 10000 : ℝ))⁻¹ = 10000 / 157163 by norm_num,
                  show ((468722 / 10000 : ℝ))⁻¹ = 10000 / 468722 by norm_num,
                  show ((566657 / 10000 : ℝ))⁻¹ = 10000 / 566657 by norm_num,
                  show ((685055 / 10000 : ℝ))⁻¹ = 10000 / 685055 by norm_num,
                  show ((828191 / 10000 : ℝ))⁻¹ = 10000 / 828191 by norm_num,
                  show ((2043111 / 10000 : ℝ))⁻¹ = 10000 / 2043111 by norm_num,
                  show ((2986085 / 10000 : ℝ))⁻¹ = 10000 / 2986085 by norm_num,
                  show ((6093382 / 10000 : ℝ))⁻¹ = 10000 / 6093382 by norm_num])
      (B := 65 / 10000) (by norm_num) (by
        dsimp only [E2]
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
          sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
        norm_num)
  have ⟨hxq, hx1, hx2, hx3⟩ := C.pos_factors
  exact abundancy_six_contradiction C.abundancy_split
    (sigma_div_pow_lt_of_eq C.P.hp_prime _ hp)
    (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
    hS1_val hS2base_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### Closure of Leaf 1 (`p = 13, q₀ = 7`) -/

private lemma close_leaf1 {n : ℕ} (C : LeafCtx n) (hp : C.P.p = 13) (hq₀ : C.q₀ = 7) : False := by
  have hQ : C.Qbase = {7, 13} := by dsimp only [LeafCtx.Qbase]; rw [hp, hq₀]; simp
  have hr_ge : ∀ r ∈ C.S1, 5000 ≤ r := by
    have hcard := C.S1_card_le_two
    have hcases : C.S1.card = 0 ∨ C.S1.card = 1 ∨ C.S1.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · intro r hr; rw [Finset.card_eq_zero.mp h0] at hr; exact absurd hr (notMem_empty _)
    · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1
      intro r hr; rw [hr₀, mem_singleton] at hr; rw [hr]
      have hrS1 : r₀ ∈ C.S1 := by rw [hr₀]; exact mem_singleton_self _
      obtain ⟨_, _, _, _, hr7, hr6, hne7, hne13⟩ := C.S1_props r₀ hrS1
      rw [hq₀] at hne7; rw [hp] at hne13
      have hcl := C.S1_closure hrS1
      rw [hQ, hr₀, erase_singleton, union_empty] at hcl
      exact leaf1_r_ge_5000_single hr7 hr6 hne7 hne13 hcl
    · obtain ⟨ra, rb, hab, hS1_eq⟩ := Finset.card_eq_two.mp h2
      have hraS1 : ra ∈ C.S1 := by rw [hS1_eq]; simp
      have hrbS1 : rb ∈ C.S1 := by rw [hS1_eq]; simp
      have hcl_a : ((ra ^ 2 + ra + 1) / 3).primeFactors ⊆ ({7, 13, rb} : Finset ℕ) := by
        have h := C.S1_closure hraS1
        rw [hQ, hS1_eq, erase_insert (by simp [hab])] at h
        intro x hx; have := h hx; simp only [mem_union, mem_insert, mem_singleton] at this ⊢; tauto
      have hcl_b : ((rb ^ 2 + rb + 1) / 3).primeFactors ⊆ ({7, 13, ra} : Finset ℕ) := by
        have h := C.S1_closure hrbS1
        have her : ({ra, rb} : Finset ℕ).erase rb = {ra} := by
          ext x; simp only [mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl⟩
            · rfl
            · exact absurd rfl hne
          · rintro rfl; exact ⟨hab, Or.inl rfl⟩
        rw [hQ, hS1_eq, her] at h
        intro x hx; have := h hx; simp only [mem_union, mem_insert, mem_singleton] at this ⊢; tauto
      have hboth : 5000 ≤ ra ∧ 5000 ≤ rb := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · obtain ⟨_, _, _, _, ha7, ha6, hne7, hne13⟩ := C.S1_props ra hraS1
          rw [hq₀] at hne7; rw [hp] at hne13
          have h5000 := leaf1_r_ge_5000_pair hlt ha7 ha6 hne7 hne13 (C.S1_props rb hrbS1).2.1 hcl_a hcl_b
          exact ⟨h5000, by omega⟩
        · obtain ⟨_, _, _, _, hb7, hb6, hne7, hne13⟩ := C.S1_props rb hrbS1
          rw [hq₀] at hne7; rw [hp] at hne13
          have h5000 := leaf1_r_ge_5000_pair hgt hb7 hb6 hne7 hne13 (C.S1_props ra hraS1).2.1 hcl_b hcl_a
          exact ⟨by omega, h5000⟩
      intro r hr; rw [hS1_eq] at hr; simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hboth.1
      · exact hboth.2
  have hS1_le : ∏ r ∈ C.S1, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤
      (((5000 : ℝ) ^ 2 + 5000 + 1) / 5000 ^ 2) ^ 2 :=
    prod_phi3_le_pow (by decide) C.S1_card_le_two hr_ge
  have hS2hit_card : C.S2hit.card ≤ 4 := by
    calc C.S2hit.card ≤ (C.S1.biUnion C.H).card := Finset.card_le_card C.S2hit_subset_biUnion
      _ ≤ ∑ r ∈ C.S1, (C.H r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ C.S1, 2 := Finset.sum_le_sum fun r hr ↦ C.H_card_le_two hr
      _ = C.S1.card * 2 := by simp
      _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 C.S1_card_le_two
      _ = 4 := by norm_num
  have hS2hit_ge : ∀ q ∈ C.S2hit, 70 ≤ q := by
    intro q hq
    obtain ⟨r, hrS1, hqH⟩ := mem_biUnion.mp (C.S2hit_subset_biUnion hq)
    exact phi3_ge_of_dvd (mem_filter.mp hqH).2 (hr_ge r hrS1) (by norm_num : 69 ^ 2 + 69 + 1 < 5000)
  have hS2hit_le : ∏ q ∈ C.S2hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
      (((70 : ℝ) ^ 2 + 70 + 1) / 70 ^ 2) ^ 4 :=
    prod_phi3_le_pow (by decide) hS2hit_card hS2hit_ge
  let E1 : Finset ℕ := {7, 13, 91, 343, 637, 1183, 2197, 4459, 15379, 16807, 31213, 57967}
  have hS2base_le : ∏ q ∈ C.S2base, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (1 - (17 / 1000 : ℝ))⁻¹ := by
    refine C.S2base_two_prime_concrete hQ (by decide) (by decide) (by decide) E1
      (by intro M hM; simp only [E1, mem_insert, mem_singleton] at hM; rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by
        intro M hM; simp only [E1, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 1) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 0) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 1) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 3) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 2) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 1) (j := 2) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 0) (j := 3) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 3) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 1) (j := 3) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 5) (j := 0) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 4) (j := 1) (by norm_num) (by decide) (by decide)
        · exact primeFactors_pow_mul_subset (a := 7) (b := 13) (i := 3) (j := 2) (by norm_num) (by decide) (by decide))
      (by
        intro M hM; simp only [E1, mem_insert, mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact not_isSquare_between (s := 2) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 3) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 9) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 18) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 25) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 34) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 46) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 66) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 124) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 129) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 176) (by norm_num) (by norm_num)
        · exact not_isSquare_between (s := 240) (by norm_num) (by norm_num))
      (by
        intro q hq hmem; simp only [E1, mem_insert, mem_singleton] at hmem
        have hq5 := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.1
        have hq6 := (C.S2_props q (mem_filter.mp hq).1).2.2.2.2.2.1
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
        · exact not_phi3_of_eq_val (a := 2) (by norm_num) (by omega) h
        · exact not_phi3_of_eq_val (a := 3) (by norm_num) (by omega) h
        · exact not_phi3_of_eq_val (a := 9) (by norm_num) (by omega) h
        · exact not_phi3_of_eq_val (a := 18) (by norm_num) (by omega) h
        · exact not_phi3_between (M := 637) (s := 50) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 1183) (s := 68) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 2197) (s := 93) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 4459) (s := 133) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 15379) (s := 248) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 16807) (s := 259) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 31213) (s := 353) (by norm_num) (by norm_num) (by decide) q h
        · exact not_phi3_between (M := 57967) (s := 481) (by norm_num) (by norm_num) (by decide) q h)
      (sa_hi := 1000 / 2645) (inv_sqrt_le_of_ge le_rfl (a := 2645 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sb_hi := 1000 / 3605) (inv_sqrt_le_of_ge le_rfl (a := 3605 / 1000) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (sum_h_lo := (1000 / 2646 : ℝ) + 1000 / 3606 + 1000 / 9540 + 1000 / 18521 + 1000 / 25239 +
        1000 / 34395 + 1000 / 46873 + 1000 / 66776 + 1000 / 124013 + 1000 / 129642 + 1000 / 176673 + 1000 / 240764) (by
        dsimp only [E1]
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
          sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
          sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
        have h1 := le_inv_sqrt_of_le_sq (M := 7) (by decide) (b := 2646 / 1000) (by norm_num) (by norm_num)
        have h2 := le_inv_sqrt_of_le_sq (M := 13) (by decide) (b := 3606 / 1000) (by norm_num) (by norm_num)
        have h3 := le_inv_sqrt_of_le_sq (M := 91) (by decide) (b := 9540 / 1000) (by norm_num) (by norm_num)
        have h4 := le_inv_sqrt_of_le_sq (M := 343) (by decide) (b := 18521 / 1000) (by norm_num) (by norm_num)
        have h5 := le_inv_sqrt_of_le_sq (M := 637) (by decide) (b := 25239 / 1000) (by norm_num) (by norm_num)
        have h6 := le_inv_sqrt_of_le_sq (M := 1183) (by decide) (b := 34395 / 1000) (by norm_num) (by norm_num)
        have h7 := le_inv_sqrt_of_le_sq (M := 2197) (by decide) (b := 46873 / 1000) (by norm_num) (by norm_num)
        have h8 := le_inv_sqrt_of_le_sq (M := 4459) (by decide) (b := 66776 / 1000) (by norm_num) (by norm_num)
        have h9 := le_inv_sqrt_of_le_sq (M := 15379) (by decide) (b := 124013 / 1000) (by norm_num) (by norm_num)
        have h10 := le_inv_sqrt_of_le_sq (M := 16807) (by decide) (b := 129642 / 1000) (by norm_num) (by norm_num)
        have h11 := le_inv_sqrt_of_le_sq (M := 31213) (by decide) (b := 176673 / 1000) (by norm_num) (by norm_num)
        have h12 := le_inv_sqrt_of_le_sq (M := 57967) (by decide) (b := 240764 / 1000) (by norm_num) (by norm_num)
        linarith [show ((2646 / 1000 : ℝ))⁻¹ = 1000 / 2646 by norm_num,
                  show ((3606 / 1000 : ℝ))⁻¹ = 1000 / 3606 by norm_num,
                  show ((9540 / 1000 : ℝ))⁻¹ = 1000 / 9540 by norm_num,
                  show ((18521 / 1000 : ℝ))⁻¹ = 1000 / 18521 by norm_num,
                  show ((25239 / 1000 : ℝ))⁻¹ = 1000 / 25239 by norm_num,
                  show ((34395 / 1000 : ℝ))⁻¹ = 1000 / 34395 by norm_num,
                  show ((46873 / 1000 : ℝ))⁻¹ = 1000 / 46873 by norm_num,
                  show ((66776 / 1000 : ℝ))⁻¹ = 1000 / 66776 by norm_num,
                  show ((124013 / 1000 : ℝ))⁻¹ = 1000 / 124013 by norm_num,
                  show ((129642 / 1000 : ℝ))⁻¹ = 1000 / 129642 by norm_num,
                  show ((176673 / 1000 : ℝ))⁻¹ = 1000 / 176673 by norm_num,
                  show ((240764 / 1000 : ℝ))⁻¹ = 1000 / 240764 by norm_num])
      (B := 17 / 1000) (by norm_num) (by
        dsimp only [E1]
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
          sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
          sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
        norm_num)
  have ⟨hxq, hx1, hx2, hx3⟩ := C.pos_factors
  exact abundancy_six_contradiction C.abundancy_split
    (sigma_div_pow_lt_of_eq C.P.hp_prime _ hp)
    (sigma_div_pow_lt_of_eq C.hq₀_pr _ hq₀).le
    hS1_le hS2base_le hS2hit_le hxq hx1 hx2 hx3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### Headline Theorem — Ochem–Zelinsky (July 2026) `q₀ = 3` Theorem for 1-Restrained OPNs -/

/-- **Ochem–Zelinsky (July 2026) `q₀ = 3` Theorem for 1-Restrained Odd Perfect Numbers**:
If `n` is an odd perfect number with at most one non-Euler prime factor of exponent `≥ 4`,
then `3 ^ 4 ∣ n`. -/
theorem one_restrained_q0_eq_three (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n)
    (h1 : (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ 1) :
    3 ^ 4 ∣ n := by
  have h3 : 3 ∣ n := one_restrained_three_dvd n hn hodd h1
  by_contra hn34
  obtain ⟨C, hleaves⟩ := build_nine_leaves hn hodd h1 h3 hn34
  rcases hleaves with
    ⟨hp, hq₀⟩ | ⟨hp, h7, hq₀⟩ | ⟨hp, hS1, hq₀⟩ | hq₀ |
    ⟨h13, hp, hq₀⟩ | ⟨hS1, hp, hq₀⟩ | ⟨h13, hq₀⟩ | ⟨hS1, hq₀, hp3⟩ | ⟨hS1, hp, hq₀⟩
  · exact close_leaf1 C hp hq₀
  · exact close_leaf2 C hp h7 hq₀
  · exact close_leaf3 C hp hS1 hq₀
  · exact close_leaf4 C hq₀
  · exact close_leaf5 C h13 hp hq₀
  · exact close_leaf6 C hS1 hp hq₀
  · exact close_leaf7 C h13 hq₀
  · exact close_leaf8 C hS1 hq₀ hp3
  · exact close_leaf9 C hS1 hp hq₀


/-! ### Elementary 3-Adic Conservation Law for 1-Restrained OPNs (Pure Mathlib) -/

private theorem sigma_one_prime_pow_pos_orq3 {q : ℕ} (hq : q.Prime) (a : ℕ) :
    0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, mem_range.mpr (Nat.succ_pos a)⟩

private theorem odd_factorization_imp_mod_four_eq_one_orq3 {n q : ℕ} (hn : Nat.Perfect n)
    (hodd : Odd n) (ha : Odd (n.factorization q)) :
    q % 4 = 1 := by
  obtain ⟨p, α, m, hp, _hcop, hp4, _hα4, hn_eq⟩ := euler_odd_perfect n hodd hn
  have hm0 : m ≠ 0 := by
    intro hm
    rw [hm, zero_pow (by decide), mul_zero] at hn_eq
    exact hn.2.ne' hn_eq
  have hpα0 : p ^ α ≠ 0 := pow_ne_zero α hp.ne_zero
  have hm20 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  by_cases hqp : q = p
  · subst hqp
    exact hp4
  · exfalso
    have hfact : n.factorization q = 2 * m.factorization q := by
      rw [hn_eq, Nat.factorization_mul hpα0 hm20, Nat.factorization_pow, Nat.factorization_pow]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hp.factorization, Finsupp.single_eq_of_ne hqp, mul_zero, zero_add]
    have hev : Even (n.factorization q) := ⟨m.factorization q, by omega⟩
    exact (Nat.not_even_iff_odd.mpr ha) hev

private theorem factorization_three_sigma_prime_pow_three_orq3 (e : ℕ) :
    (σ 1 (3 ^ e)).factorization 3 = 0 := by
  have hmod : σ 1 (3 ^ e) % 3 = 1 := by
    rw [sigma_one_prime_pow Nat.prime_three]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ, Nat.add_mod, ih]
      have h3 : 3 ^ (e + 1) % 3 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (Nat.succ_ne_zero e))
      rw [h3]
  have hndvd : ¬ 3 ∣ σ 1 (3 ^ e) := by omega
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

private theorem factorization_three_phi3_eq_one_orq3 {a : ℕ} (ha : a % 3 = 1) :
    (a ^ 2 + a + 1).factorization 3 = 1 := by
  have hpos : a ^ 2 + a + 1 ≠ 0 := by positivity
  have h3_dvd : 3 ∣ a ^ 2 + a + 1 := (three_dvd_phi3_iff a).mpr ha
  have hge1 : 1 ≤ (a ^ 2 + a + 1).factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hpos h3_dvd
  have hnot9 : ¬ 3 ^ 2 ∣ a ^ 2 + a + 1 := by
    simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using not_nine_dvd_phi3 a
  have hlt2 : ¬ 2 ≤ (a ^ 2 + a + 1).factorization 3 := fun h2 ↦
    hnot9 ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).mpr h2)
  omega

private theorem factorization_three_sigma_prime_sq_orq3 {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) :
    (σ 1 (q ^ 2)).factorization 3 = if q % 3 = 1 then 1 else 0 := by
  have hval : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
    rw [sigma_one_prime_pow hq]
    simp only [sum_range_succ, range_one, sum_singleton, pow_zero, pow_one]
    ring
  have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have hndvd : ¬ 3 ∣ q := fun h ↦
      hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
    omega
  rw [hval]
  rcases hmod3 with h1 | h2
  · rw [ite_eq_left h1]
    exact factorization_three_phi3_eq_one_orq3 h1
  · rw [ite_eq_right (by omega : q % 3 ≠ 1)]
    have hndvd : ¬ 3 ∣ q ^ 2 + q + 1 := fun h ↦ by
      have := (three_dvd_phi3_iff q).mp h
      omega
    exact Nat.factorization_eq_zero_of_not_dvd hndvd

private theorem geom_sum_mod_three_of_mod_three_eq_one_orq3 {a : ℕ} (ha : a % 3 = 1) (m : ℕ) :
    (∑ i ∈ range m, a ^ i) % 3 = m % 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, ha, one_pow]
    omega

private theorem pred_mul_geom_sum_eq_pow_sub_one_orq3 {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    (a - 1) * ∑ i ∈ range m, a ^ i = a ^ m - 1 := by
  have hgeom : 1 + (a - 1) * ∑ i ∈ range m, a ^ i = a ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ← add_assoc, ih]
      have hmul : (a - 1) * a ^ m + a ^ m = a * a ^ m := by
        rw [← add_one_mul, Nat.sub_add_cancel ha]
      rw [add_comm (a ^ m), hmul, ← pow_succ']
  omega

/-- Elementary 3-adic Lifting-the-Exponent Lemma (pure `ℕ` / Mathlib):
for `a > 1` with `a ≡ 1 [MOD 3]` and `k > 0`,
`v_3(a ^ k - 1) = v_3(a - 1) + v_3(k)`. -/
private theorem factorization_three_pow_sub_one_lte_orq3 :
    ∀ k a : ℕ, 1 < a → a % 3 = 1 → 0 < k →
      (a ^ k - 1).factorization 3 = (a - 1).factorization 3 + k.factorization 3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a ha ha1 hk
    have ha_sub_ne0 : a - 1 ≠ 0 := by omega
    by_cases h3k : 3 ∣ k
    · rcases h3k with ⟨k', rfl⟩
      have hk'_pos : 0 < k' := by omega
      have hk'_lt : k' < 3 * k' := by omega
      have ha3_gt1 : 1 < a ^ 3 := one_lt_pow₀ ha (by decide)
      have ha3_mod : a ^ 3 % 3 = 1 := by rw [Nat.pow_mod, ha1]
      have hpow : a ^ (3 * k') = (a ^ 3) ^ k' := pow_mul a 3 k'
      have hih := ih k' hk'_lt (a ^ 3) ha3_gt1 ha3_mod hk'_pos
      have hcube : (a - 1) * (a ^ 2 + a + 1) = a ^ 3 - 1 := by
        have h := pred_mul_geom_sum_eq_pow_sub_one_orq3 (by omega : 1 ≤ a) 3
        simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one] at h
        have hsum : 1 + a + a ^ 2 = a ^ 2 + a + 1 := by ring
        rwa [hsum] at h
      have hv_cube : (a ^ 3 - 1).factorization 3 = (a - 1).factorization 3 + 1 := by
        rw [← hcube, Nat.factorization_mul ha_sub_ne0 (by positivity)]
        simp only [FunLike.coe_add, Pi.add_apply]
        rw [factorization_three_phi3_eq_one_orq3 ha1]
      have hv_k : (3 * k').factorization 3 = 1 + k'.factorization 3 := by
        rw [Nat.factorization_mul (by decide : 3 ≠ 0) hk'_pos.ne']
        simp only [FunLike.coe_add, Pi.add_apply, Nat.prime_three.factorization_self]
      rw [hpow, hih, hv_cube, hv_k]
      omega
    · have hv_k : k.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3k
      have hsum_pos : 0 < ∑ i ∈ range k, a ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos (by omega : 0 < a) i) ⟨0, mem_range.mpr hk⟩
      have hsum_mod : (∑ i ∈ range k, a ^ i) % 3 = k % 3 :=
        geom_sum_mod_three_of_mod_three_eq_one_orq3 ha1 k
      have hsum_ndvd : ¬ 3 ∣ ∑ i ∈ range k, a ^ i := by omega
      have hsum_v3 : (∑ i ∈ range k, a ^ i).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hsum_ndvd
      rw [← pred_mul_geom_sum_eq_pow_sub_one_orq3 (by omega : 1 ≤ a) k,
        Nat.factorization_mul ha_sub_ne0 hsum_pos.ne']
      simp only [FunLike.coe_add, Pi.add_apply, hsum_v3, hv_k, add_zero]

private theorem factorization_three_sigma_euler_orq3 {p α : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hα : Odd α) :
    (σ 1 (p ^ α)).factorization 3 =
      (α + 1).factorization 3 + (if p % 3 = 2 then (p + 1).factorization 3 else 0) := by
  have hp1 : 1 < p := hp.one_lt
  have hsub_ne0 : p - 1 ≠ 0 := by omega
  have hσ_ne0 : σ 1 (p ^ α) ≠ 0 := (sigma_one_prime_pow_pos_orq3 hp α).ne'
  have hprod : (p - 1) * σ 1 (p ^ α) = p ^ (α + 1) - 1 := by
    have := one_add_pred_mul_sigma_one_prime_pow hp α
    omega
  have hmul : (p - 1).factorization 3 + (σ 1 (p ^ α)).factorization 3 =
      (p ^ (α + 1) - 1).factorization 3 := by
    rw [← hprod, Nat.factorization_mul hsub_ne0 hσ_ne0]
    simp only [FunLike.coe_add, Pi.add_apply]
  have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ 3 ∣ p := fun h ↦
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    omega
  rcases hp_mod with h1 | h2
  · rw [ite_eq_right (by omega : p % 3 ≠ 2), add_zero]
    have hlte := factorization_three_pow_sub_one_lte_orq3 (α + 1) p hp1 h1 (Nat.succ_pos α)
    omega
  · rw [ite_eq_left h2]
    rcases hα with ⟨k, rfl⟩
    have hk_eq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have hp2_gt1 : 1 < p ^ 2 := one_lt_pow₀ hp1 (by decide)
    have hp2_mod : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h2]
    have hlte := factorization_three_pow_sub_one_lte_orq3 (k + 1) (p ^ 2) hp2_gt1 hp2_mod
      (Nat.succ_pos k)
    have hpow : (p ^ 2) ^ (k + 1) = p ^ (2 * k + 1 + 1) := by
      rw [← pow_mul, hk_eq]
    rw [hpow] at hlte
    have hsq_eq : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      simpa only [one_pow] using Nat.sq_sub_sq p 1
    have hsq_fact : (p ^ 2 - 1).factorization 3 =
        (p + 1).factorization 3 + (p - 1).factorization 3 := by
      rw [hsq_eq, Nat.factorization_mul (Nat.succ_ne_zero p) hsub_ne0]
      simp only [FunLike.coe_add, Pi.add_apply]
    have hv2 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hα_fact : (2 * k + 1 + 1).factorization 3 = (k + 1).factorization 3 := by
      rw [hk_eq, Nat.factorization_mul (by decide : 2 ≠ 0) (Nat.succ_ne_zero k)]
      simp only [FunLike.coe_add, Pi.add_apply, hv2, zero_add]
    omega

/-- **Exact 3-adic conservation law for 1-restrained odd perfect numbers**:
if every prime `q ∈ n.primeFactors` other than `p` and `3` satisfies `n.factorization q = 2`,
then `v_3(n) = |{r ∣ n : r ≠ p ∧ r ≡ 1 [MOD 3]}| + v_3(v_p(n) + 1) + [p ≡ 2 [MOD 3]] · v_3(p + 1)`.
Proved purely from elementary 3-adic LTE in Mathlib. -/
theorem one_restrained_three_adic_conservation (n p : ℕ) (hn : Nat.Perfect n) (hodd : Odd n)
    (hp : p ∈ n.primeFactors) (hα : Odd (n.factorization p))
    (h1 : ∀ q ∈ n.primeFactors, q ≠ p → q ≠ 3 → n.factorization q = 2) :
    n.factorization 3 =
      (n.primeFactors.filter fun r ↦ r ≠ p ∧ r % 3 = 1).card +
        (n.factorization p + 1).factorization 3 +
        (if p % 3 = 2 then (p + 1).factorization 3 else 0) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp4 : p % 4 = 1 := odd_factorization_imp_mod_four_eq_one_orq3 hn hodd hα
  have hp3 : p ≠ 3 := by omega
  have hσ_eq : 2 * n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact ((Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn).symm
  have hv3_lhs : (2 * n).factorization 3 = n.factorization 3 := by
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn0]
    simp only [FunLike.coe_add, Pi.add_apply]
    have h2 : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  have hv3_prod : (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)).factorization 3 =
      ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization 3 := by
    rw [Nat.factorization_prod fun q hq ↦
      (sigma_one_prime_pow_pos_orq3 (Nat.prime_of_mem_primeFactors hq) _).ne']
    have hsum_apply : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ ℕ),
        (∑ q ∈ s, g q) 3 = ∑ q ∈ s, g q 3 := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
    exact hsum_apply n.primeFactors _
  have hsum : n.factorization 3 =
      ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization 3 := by
    rw [← hv3_lhs, hσ_eq, hv3_prod]
  rw [hsum, ← Finset.add_sum_erase _ _ hp]
  have hsum_erase :
      ∑ q ∈ n.primeFactors.erase p, (σ 1 (q ^ n.factorization q)).factorization 3 =
        (n.primeFactors.filter fun r ↦ r ≠ p ∧ r % 3 = 1).card := by
    have hcongr :
        ∑ q ∈ n.primeFactors.erase p, (σ 1 (q ^ n.factorization q)).factorization 3 =
          ∑ q ∈ n.primeFactors.erase p, if q % 3 = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqp : q ≠ p := (mem_erase.mp hq).1
      have hq_mem : q ∈ n.primeFactors := (mem_erase.mp hq).2
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      by_cases hq3 : q = 3
      · subst hq3
        rw [factorization_three_sigma_prime_pow_three_orq3]
        simp
      · rw [h1 q hq_mem hqp hq3, factorization_three_sigma_prime_sq_orq3 hq_prime hq3]
    rw [hcongr, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext r
    simp only [mem_filter, mem_erase, and_assoc]
    tauto
  rw [hsum_erase, factorization_three_sigma_euler_orq3 hp_prime hp3 hα]
  omega

private theorem descartes_spoof_eq_orq3 :
    (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by
  norm_num

private theorem descartes_spoof_primeFactors_orq3 :
    (198585576189 : ℕ).primeFactors = {3, 7, 11, 13, 19, 61} := by
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp61 : Nat.Prime 61 := by decide
  rw [descartes_spoof_eq_orq3]
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) hp3,
    Nat.primeFactors_prime_pow (by norm_num) hp7,
    Nat.primeFactors_prime_pow (by norm_num) hp11,
    Nat.primeFactors_prime_pow (by norm_num) hp13,
    Nat.primeFactors_prime_pow (by norm_num) hp19,
    hp61.primeFactors]
  ext x
  simp only [mem_union, mem_singleton, mem_insert]
  tauto

private theorem descartes_spoof_factorization_orq3 (q : ℕ) :
    (198585576189 : ℕ).factorization q =
      (if q = 3 then 2 else 0) + (if q = 7 then 2 else 0) +
      (if q = 11 then 2 else 0) + (if q = 13 then 2 else 0) +
      (if q = 19 then 2 else 0) + (if q = 61 then 1 else 0) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp61 : Nat.Prime 61 := by decide
  rw [descartes_spoof_eq_orq3]
  rw [Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_pow, Nat.factorization_pow,
    hp3.factorization, hp7.factorization, hp11.factorization,
    hp13.factorization, hp19.factorization, hp61.factorization]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  split_ifs <;> omega

/-- Anti-spoof verification: Descartes' spoof `198585576189 = 3²·7²·11²·13²·19²·61` satisfies
all 1-restrained structural hypotheses (with `p = 61`) yet strictly violates the 3-adic
conservation law (`2 ≠ 3`). -/
theorem descartes_spoof_fails_three_adic_conservation :
    (198585576189 : ℕ).factorization 3 = 2 ∧
    ((198585576189 : ℕ).primeFactors.filter fun r ↦ r ≠ 61 ∧ r % 3 = 1).card +
      ((198585576189 : ℕ).factorization 61 + 1).factorization 3 +
      (if 61 % 3 = 2 then (61 + 1).factorization 3 else 0) = 3 ∧
    (198585576189 : ℕ).factorization 3 ≠
      ((198585576189 : ℕ).primeFactors.filter fun r ↦ r ≠ 61 ∧ r % 3 = 1).card +
        ((198585576189 : ℕ).factorization 61 + 1).factorization 3 +
        (if 61 % 3 = 2 then (61 + 1).factorization 3 else 0) := by
  have hv3 : (198585576189 : ℕ).factorization 3 = 2 := by
    rw [descartes_spoof_factorization_orq3]
    norm_num
  have hv61 : (198585576189 : ℕ).factorization 61 = 1 := by
    rw [descartes_spoof_factorization_orq3]
    norm_num
  have hfilt :
      ((198585576189 : ℕ).primeFactors.filter fun r ↦ r ≠ 61 ∧ r % 3 = 1) = {7, 13, 19} := by
    rw [descartes_spoof_primeFactors_orq3]
    ext r
    simp only [mem_filter, mem_insert, mem_singleton]
    omega
  have hcard :
      ((198585576189 : ℕ).primeFactors.filter fun r ↦ r ≠ 61 ∧ r % 3 = 1).card = 3 := by
    rw [hfilt]
    decide
  have h2_v3 : (2 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hrhs :
      ((198585576189 : ℕ).primeFactors.filter fun r ↦ r ≠ 61 ∧ r % 3 = 1).card +
        ((198585576189 : ℕ).factorization 61 + 1).factorization 3 +
        (if 61 % 3 = 2 then (61 + 1).factorization 3 else 0) = 3 := by
    rw [hcard, hv61, h2_v3]
    norm_num
  exact ⟨hv3, hrhs, by omega⟩

/-- Corollary: Descartes' spoof `198585576189` is not perfect, proved directly from
`one_restrained_three_adic_conservation`. -/
theorem descartes_spoof_not_perfect : ¬ Nat.Perfect 198585576189 := by
  intro hperf
  have hodd : Odd (198585576189 : ℕ) := ⟨99292788094, by norm_num⟩
  have h61_mem : 61 ∈ (198585576189 : ℕ).primeFactors := by
    rw [descartes_spoof_primeFactors_orq3]
    simp
  have h61_odd : Odd ((198585576189 : ℕ).factorization 61) := by
    rw [descartes_spoof_factorization_orq3]
    exact ⟨0, by norm_num⟩
  have h1 : ∀ q ∈ (198585576189 : ℕ).primeFactors, q ≠ 61 → q ≠ 3 →
      (198585576189 : ℕ).factorization q = 2 := by
    intro q hq hq61 hq3
    rw [descartes_spoof_primeFactors_orq3] at hq
    simp only [mem_insert, mem_singleton] at hq
    rw [descartes_spoof_factorization_orq3]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hq3
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact absurd rfl hq61
  have heq := one_restrained_three_adic_conservation 198585576189 61 hperf hodd h61_mem h61_odd h1
  exact descartes_spoof_fails_three_adic_conservation.2.2 heq

end Strategy.Proofs
