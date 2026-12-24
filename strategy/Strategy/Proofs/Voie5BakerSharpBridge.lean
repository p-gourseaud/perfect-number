module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.Proofs.ResidualLocksTight
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.Prime

/-!
# Voie 5 — Sharp Prime-Product Baker Bridge, Crushed `B_rad`, Narrow Band, and Lock B Annihilations

Completely proved in Lean `v4.37.0` (zero `sorry`, zero `axiom`, zero `native_decide`, zero
`TauCeti`):

## Block 1 — Elementary Erdős Primorial & Prime-Counting Bounds (pure Mathlib)
1. `prod_primes_le_four_pow`: `∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n`;
2. `primeCounting_le_four_mul_div_log`: `π(k) ≤ 4 * k / Real.log k` for `2 ≤ k`;
3. `sum_log_div_prime_le`: `∑_{p ≤ X} log (X / p) ≤ 18 * X / log X` for `2 ≤ X`.

## Block 2 — Exact Optimal Prime-Product `BakerExplicitABC → EffectiveABC` Bridge
- `@[expose] noncomputable def bakerPrimeProdFactor`;
- `@[expose] noncomputable def bakerSharpABCConst`;
4. `baker_prime_prod_absorption`;
5. `baker_prime_prod_sharp_at_primorial`;
6. `baker_prime_prod_upper_closed_form`;
7. `baker_explicit_abc_imp_effective_abc_sharp`.

## Block 3 — 54-Prime Kernel Certificate (`ε = 1 / 2`)
8. `baker_prime_prod_quarter_quarter_cert`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private helpers (`_v5b`) -/

private theorem log_le_sqrt_v5b {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x / 2) ≤ Real.sqrt x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hs_pos (by norm_num))
  rw [Real.log_div hs_pos.ne' (by norm_num), Real.log_sqrt hx.le] at h1
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  linarith

private theorem primeCounting_floor_le_four_mul_div_log_v5b {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 4 * x / Real.log x := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hpi := Chebyshev.pi_le_log4_mul_div hx
  have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
  have hfirst : Real.log 4 * x / Real.log (Real.sqrt x) = (4 * Real.log 2) * x / Real.log x := by
    rw [hlog_sqrt, hlog4]
    field_simp [hlog_pos.ne']
    ring
  have hsqrt_le : Real.sqrt x ≤ x / Real.log x := by
    rw [le_div_iff₀ hlog_pos]
    calc
      Real.sqrt x * Real.log x ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left (log_le_sqrt_v5b hx_pos) (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hcoef : 4 * Real.log 2 + 1 ≤ 4 := by linarith
  have hdiv_nn : 0 ≤ x / Real.log x := div_nonneg hx_pos.le hlog_pos.le
  calc
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x := hpi
    _ = (4 * Real.log 2) * x / Real.log x + Real.sqrt x := by rw [hfirst]
    _ ≤ (4 * Real.log 2) * x / Real.log x + x / Real.log x := by linarith
    _ = (4 * Real.log 2 + 1) * (x / Real.log x) := by ring
    _ ≤ 4 * (x / Real.log x) := mul_le_mul_of_nonneg_right hcoef hdiv_nn
    _ = 4 * x / Real.log x := by ring

private theorem intervalIntegrable_primeCounting_div_v5b {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t)
      MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hg : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / t) (Set.Icc a b)
      MeasureTheory.volume := by
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    fun_prop
  have hsum := integrableOn_mul_sum_Icc (c := fun k : ℕ ↦ if k.Prime then (1 : ℝ) else 0)
    (m := 1) (by linarith : (0 : ℝ) ≤ a) hg
  refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  have hcard :
      ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (if k.Prime then (1 : ℝ) else 0) =
        (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
  dsimp only
  rw [hcard, one_div, inv_mul_eq_div]

private theorem intervalIntegrable_four_div_log_v5b {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (4 : ℝ) / Real.log t) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.mem_uIcc] at ht
  have ht2 : 2 ≤ t := by rcases ht with h | h <;> linarith [h.1]
  have ht_ne : t ≠ 0 := by linarith
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith : (1 : ℝ) < t)).ne'
  fun_prop

private theorem finset_prod_rpow_v5b {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem one_le_finset_prod_real_v5b {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem finset_prod_le_one_real_v5b {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-! ### Block 1 — Elementary Erdős Primorial & Prime-Counting Bounds (pure Mathlib) -/

/-- Erdős's elementary primorial upper bound `∏_{p ≤ n} p ≤ 4 ^ n` (pure Mathlib). -/
theorem prod_primes_le_four_pow (n : ℕ) :
    ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n := by
  rw [← Nat.primesLE_eq_filter_Icc_one, ← primorial_eq_prod_primesLE]
  exact primorial_le_four_pow n

/-- Elementary Chebyshev prime-counting upper bound `π(k) ≤ 4 * k / log k` for all `2 ≤ k`. -/
theorem primeCounting_le_four_mul_div_log {k : ℕ} (hk : 2 ≤ k) :
    (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) ≤ 4 * (k : ℝ) / Real.log (k : ℝ) := by
  rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have h := primeCounting_floor_le_four_mul_div_log_v5b hk1
  rwa [Nat.floor_natCast] at h

/-- Prime-logarithmic defect upper bound `∑_{p ≤ X} log (X / p) ≤ 18 * X / log X` for `2 ≤ X`. -/
theorem sum_log_div_prime_le {X : ℝ} (hX : 2 ≤ X) :
    ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, Real.log (X / (p : ℝ)) ≤
      18 * X / Real.log X := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hsum_eq :
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, Real.log (X / (p : ℝ)) =
        (Nat.primeCounting ⌊X⌋₊ : ℝ) * Real.log X - Chebyshev.theta X := by
    have hsplit :
        ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, Real.log (X / (p : ℝ)) =
          ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (Real.log X - Real.log (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
      exact Real.log_div hX_pos.ne' hp_pos.ne'
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting,
      Chebyshev.theta_eq_sum_primesLE]
  rw [hsum_eq]
  by_cases hX4 : X < 4
  · have hpi := primeCounting_floor_le_four_mul_div_log_v5b (by linarith : (1 : ℝ) < X)
    have htheta_nn : 0 ≤ Chebyshev.theta X := Chebyshev.theta_nonneg X
    have hlog_le : Real.log X ≤ 4 := by
      have h1 : Real.log X ≤ Real.log 4 := Real.log_le_log hX_pos hX4.le
      rw [Real.log_four_eq] at h1
      have h2 := Real.log_two_lt_d9
      linarith
    have h4X : (Nat.primeCounting ⌊X⌋₊ : ℝ) * Real.log X ≤ 4 * X := by
      calc
        (Nat.primeCounting ⌊X⌋₊ : ℝ) * Real.log X ≤ (4 * X / Real.log X) * Real.log X :=
          mul_le_mul_of_nonneg_right hpi hlogX_pos.le
        _ = 4 * X := div_mul_cancel₀ _ hlogX_pos.ne'
    have h18 : 4 * X ≤ 18 * X / Real.log X := by
      rw [le_div_iff₀ hlogX_pos]
      nlinarith
    linarith
  · push Not at hX4
    have htheta := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hX
    have hint_eq :
        (Nat.primeCounting ⌊X⌋₊ : ℝ) * Real.log X - Chebyshev.theta X =
          ∫ t in (2 : ℝ)..X, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t := by
      linarith
    rw [hint_eq]
    have h2_le_sqrt : (2 : ℝ) ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) hX_pos.le]
      norm_num
      linarith
    have hsqrt_le_X : Real.sqrt X ≤ X :=
      (Real.sqrt_le_left hX_pos.le).mpr (by nlinarith)
    have hmono :
        ∫ t in (2 : ℝ)..X, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ≤
          ∫ t in (2 : ℝ)..X, (4 : ℝ) / Real.log t := by
      refine intervalIntegral.integral_mono_on hX
        (intervalIntegrable_primeCounting_div_v5b le_rfl hX)
        (intervalIntegrable_four_div_log_v5b le_rfl hX) fun t ht ↦ ?_
      have ht1 : (1 : ℝ) < t := by linarith [ht.1]
      have ht_pos : (0 : ℝ) < t := by linarith [ht.1]
      have hpi := primeCounting_floor_le_four_mul_div_log_v5b ht1
      calc
        (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ≤ (4 * t / Real.log t) / t :=
          div_le_div_of_nonneg_right hpi ht_pos.le
        _ = 4 / Real.log t := by
          rw [div_div, mul_comm (Real.log t) t, ← div_div, mul_div_cancel_right₀ _ ht_pos.ne']
    have hsplit_int :
        ∫ t in (2 : ℝ)..X, (4 : ℝ) / Real.log t =
          (∫ t in (2 : ℝ)..Real.sqrt X, (4 : ℝ) / Real.log t) +
            ∫ t in Real.sqrt X..X, (4 : ℝ) / Real.log t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_four_div_log_v5b le_rfl h2_le_sqrt)
        (intervalIntegrable_four_div_log_v5b h2_le_sqrt hX)).symm
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpart1 :
        ∫ t in (2 : ℝ)..Real.sqrt X, (4 : ℝ) / Real.log t ≤
          4 / Real.log 2 * Real.sqrt X := by
      have h1 :
          ∫ t in (2 : ℝ)..Real.sqrt X, (4 : ℝ) / Real.log t ≤
            ∫ _t in (2 : ℝ)..Real.sqrt X, (4 : ℝ) / Real.log 2 := by
        refine intervalIntegral.integral_mono_on h2_le_sqrt
          (intervalIntegrable_four_div_log_v5b le_rfl h2_le_sqrt)
          intervalIntegrable_const fun t ht ↦ ?_
        exact div_le_div_of_nonneg_left (by norm_num) hlog2_pos
          (Real.log_le_log (by norm_num) ht.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hsub : Real.sqrt X - 2 ≤ Real.sqrt X := by linarith
      have hnn : 0 ≤ (4 : ℝ) / Real.log 2 := div_nonneg (by norm_num) hlog2_pos.le
      calc
        ∫ t in (2 : ℝ)..Real.sqrt X, (4 : ℝ) / Real.log t
          ≤ (Real.sqrt X - 2) * (4 / Real.log 2) := h1
        _ ≤ Real.sqrt X * (4 / Real.log 2) := mul_le_mul_of_nonneg_right hsub hnn
        _ = 4 / Real.log 2 * Real.sqrt X := mul_comm _ _
    have hlog_sqrt_pos : 0 < Real.log (Real.sqrt X) := Real.log_pos (by linarith)
    have hpart2 :
        ∫ t in Real.sqrt X..X, (4 : ℝ) / Real.log t ≤ 8 * X / Real.log X := by
      have h1 :
          ∫ t in Real.sqrt X..X, (4 : ℝ) / Real.log t ≤
            ∫ _t in Real.sqrt X..X, (4 : ℝ) / Real.log (Real.sqrt X) := by
        refine intervalIntegral.integral_mono_on hsqrt_le_X
          (intervalIntegrable_four_div_log_v5b h2_le_sqrt hX)
          intervalIntegrable_const fun t ht ↦ ?_
        exact div_le_div_of_nonneg_left (by norm_num) hlog_sqrt_pos
          (Real.log_le_log (by linarith) ht.1)
      rw [intervalIntegral.integral_const, smul_eq_mul, Real.log_sqrt hX_pos.le] at h1
      have h4_eq : (4 : ℝ) / (Real.log X / 2) = 8 / Real.log X := by
        field_simp [hlogX_pos.ne']
        norm_num
      rw [h4_eq] at h1
      have hsub : X - Real.sqrt X ≤ X := by linarith [Real.sqrt_nonneg X]
      have hnn : 0 ≤ (8 : ℝ) / Real.log X := div_nonneg (by norm_num) hlogX_pos.le
      calc
        ∫ t in Real.sqrt X..X, (4 : ℝ) / Real.log t
          ≤ (X - Real.sqrt X) * (8 / Real.log X) := h1
        _ ≤ X * (8 / Real.log X) := mul_le_mul_of_nonneg_right hsub hnn
        _ = 8 * X / Real.log X := by ring
    have hsqrt_le_div : Real.sqrt X ≤ X / Real.log X := by
      rw [le_div_iff₀ hlogX_pos]
      calc
        Real.sqrt X * Real.log X ≤ Real.sqrt X * Real.sqrt X :=
          mul_le_mul_of_nonneg_left (log_le_sqrt_v5b hX_pos) (Real.sqrt_nonneg X)
        _ = X := Real.mul_self_sqrt hX_pos.le
    have h4log2_le : (4 : ℝ) / Real.log 2 ≤ 10 := by
      rw [div_le_iff₀ hlog2_pos]
      have hgt := Real.log_two_gt_d9
      linarith
    have hpart1' : 4 / Real.log 2 * Real.sqrt X ≤ 10 * X / Real.log X := by
      calc
        4 / Real.log 2 * Real.sqrt X ≤ 10 * Real.sqrt X :=
          mul_le_mul_of_nonneg_right h4log2_le (Real.sqrt_nonneg X)
        _ ≤ 10 * (X / Real.log X) := mul_le_mul_of_nonneg_left hsqrt_le_div (by norm_num)
        _ = 10 * X / Real.log X := by ring
    calc
      ∫ t in (2 : ℝ)..X, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t
        ≤ ∫ t in (2 : ℝ)..X, (4 : ℝ) / Real.log t := hmono
      _ = (∫ t in (2 : ℝ)..Real.sqrt X, (4 : ℝ) / Real.log t) +
            ∫ t in Real.sqrt X..X, (4 : ℝ) / Real.log t := hsplit_int
      _ ≤ 10 * X / Real.log X + 8 * X / Real.log X := add_le_add (le_trans hpart1 hpart1') hpart2
      _ = 18 * X / Real.log X := by ring

/-! ### Block 2 — Exact Optimal Prime-Product `BakerExplicitABC → EffectiveABC` Bridge -/

/-- Exact optimal prime-product absorption factor for splitting Baker's `ε₀ ^ (-ω(M))` into
`bakerPrimeProdFactor ε₀ δ * (radical M) ^ δ`. -/
@[expose] noncomputable def bakerPrimeProdFactor (ε₀ δ : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc 1 ⌊ε₀ ^ (-(1 / δ))⌋₊).filter Nat.Prime,
    ε₀⁻¹ * (p : ℝ) ^ (-δ)

/-- Sharp explicit `EffectiveABCConjectureStmt` constant derived from Baker's constant `C`. -/
@[expose] noncomputable def bakerSharpABCConst (C ε : ℝ) : ℝ :=
  let θ := 1 / max 2 (Real.log (Real.exp 1 / ε))
  C * bakerPrimeProdFactor (θ * ε) ((1 - θ) * ε)

/-- Exact prime-product absorption: `ε₀ ^ (-ω(M)) ≤ bakerPrimeProdFactor ε₀ δ * (radical M) ^ δ`. -/
theorem baker_prime_prod_absorption {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    {M : ℕ} (hM : M ≠ 0) :
    ε₀ ^ (-(omega M : ℤ)) ≤ bakerPrimeProdFactor ε₀ δ * (radical M : ℝ) ^ δ := by
  have _ := hM
  set X : ℝ := ε₀ ^ (-(1 / δ))
  set S : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  set f : ℕ → ℝ := fun p ↦ ε₀⁻¹ * (p : ℝ) ^ (-δ)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hε₀ _
  have hX_pow : X ^ δ = ε₀⁻¹ := by
    dsimp only [X]
    rw [← Real.rpow_mul hε₀.le]
    have hexp : -(1 / δ) * δ = -1 := by field_simp [hδ.ne']
    rw [hexp, Real.rpow_neg_one]
  have hf_pos : ∀ p : ℕ, p.Prime → 0 < f p := fun p hp ↦
    mul_pos (inv_pos.mpr hε₀) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)
  have hf_ge1 : ∀ p ∈ S, 1 ≤ f p := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hp_le_X : (p : ℝ) ≤ X :=
      (Nat.le_floor_iff hX_pos.le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hpδ_le : (p : ℝ) ^ δ ≤ ε₀⁻¹ := by
      calc
        (p : ℝ) ^ δ ≤ X ^ δ := Real.rpow_le_rpow hp_pos.le hp_le_X hδ.le
        _ = ε₀⁻¹ := hX_pow
    have hmul := mul_le_mul_of_nonneg_right hpδ_le (Real.rpow_pos_of_pos hp_pos (-δ)).le
    have hcancel : (p : ℝ) ^ δ * (p : ℝ) ^ (-δ) = 1 := by
      rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
    rwa [hcancel] at hmul
  have hf_le1 : ∀ p ∈ M.primeFactors \ S, f p ≤ 1 := by
    intro p hp
    have hp_mem : p ∈ M.primeFactors := (Finset.mem_sdiff.mp hp).1
    have hp_notS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hfloor_lt : ⌊X⌋₊ < p := by
      by_contra hle
      push Not at hle
      exact hp_notS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hle⟩, hp_prime⟩)
    have hX_lt_p : X < (p : ℝ) := (Nat.floor_lt hX_pos.le).mp hfloor_lt
    have hinv_le : ε₀⁻¹ ≤ (p : ℝ) ^ δ := by
      rw [← hX_pow]
      exact Real.rpow_le_rpow hX_pos.le hX_lt_p.le hδ.le
    have hmul := mul_le_mul_of_nonneg_right hinv_le (Real.rpow_pos_of_pos hp_pos (-δ)).le
    have hcancel : (p : ℝ) ^ δ * (p : ℝ) ^ (-δ) = 1 := by
      rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
    rwa [hcancel] at hmul
  have hprod_le : ∏ p ∈ M.primeFactors, f p ≤ ∏ p ∈ S, f p := by
    have hunion : (M.primeFactors ∩ S) ∪ (M.primeFactors \ S) = M.primeFactors := by
      ext p
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (M.primeFactors ∩ S) (M.primeFactors \ S) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      ext p
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      tauto
    have hpart1 : ∏ p ∈ M.primeFactors ∩ S, f p ≤ ∏ p ∈ S, f p := by
      have hsplitS : (M.primeFactors ∩ S) ∪ (S \ (M.primeFactors ∩ S)) = S :=
        Finset.union_sdiff_of_subset Finset.inter_subset_right
      have hge1 : 1 ≤ ∏ p ∈ S \ (M.primeFactors ∩ S), f p :=
        one_le_finset_prod_real_v5b _ _ fun p hp ↦ hf_ge1 p (Finset.mem_sdiff.mp hp).1
      have hnn1 : 0 ≤ ∏ p ∈ M.primeFactors ∩ S, f p :=
        Finset.prod_nonneg fun p hp ↦ (hf_pos p
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)).le
      calc
        ∏ p ∈ M.primeFactors ∩ S, f p
          = (∏ p ∈ M.primeFactors ∩ S, f p) * 1 := (mul_one _).symm
        _ ≤ (∏ p ∈ M.primeFactors ∩ S, f p) * (∏ p ∈ S \ (M.primeFactors ∩ S), f p) :=
            mul_le_mul_of_nonneg_left hge1 hnn1
        _ = ∏ p ∈ S, f p := by rw [← Finset.prod_union Finset.disjoint_sdiff, hsplitS]
    have hpart2 : ∏ p ∈ M.primeFactors \ S, f p ≤ 1 :=
      finset_prod_le_one_real_v5b _ _
        (fun p hp ↦ (hf_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)).le)
        hf_le1
    have hnn1 : 0 ≤ ∏ p ∈ M.primeFactors ∩ S, f p :=
      Finset.prod_nonneg fun p hp ↦ (hf_pos p
        (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)).le
    calc
      ∏ p ∈ M.primeFactors, f p
        = (∏ p ∈ M.primeFactors ∩ S, f p) * (∏ p ∈ M.primeFactors \ S, f p) := by
            rw [← Finset.prod_union hdisj, hunion]
      _ ≤ (∏ p ∈ M.primeFactors ∩ S, f p) * 1 := mul_le_mul_of_nonneg_left hpart2 hnn1
      _ = ∏ p ∈ M.primeFactors ∩ S, f p := mul_one _
      _ ≤ ∏ p ∈ S, f p := hpart1
  have hrad_rpow : (radical M : ℝ) ^ δ = ∏ p ∈ M.primeFactors, (p : ℝ) ^ δ := by
    unfold radical
    rw [Nat.cast_prod, finset_prod_rpow_v5b _ _ _ fun p _ ↦ Nat.cast_nonneg p]
  have hLHS :
      (∏ p ∈ M.primeFactors, f p) * (radical M : ℝ) ^ δ = ε₀ ^ (-(omega M : ℤ)) := by
    rw [hrad_rpow, ← Finset.prod_mul_distrib]
    have hcongr :
        ∏ p ∈ M.primeFactors, (f p * (p : ℝ) ^ δ) = ∏ _p ∈ M.primeFactors, ε₀⁻¹ := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      dsimp only [f]
      rw [mul_assoc, ← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hcongr, Finset.prod_const, zpow_neg, zpow_natCast, ← inv_pow]
    rfl
  rw [← hLHS]
  exact mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Sharpness of `baker_prime_prod_absorption`: exact equality at the primorial cutoff. -/
theorem baker_prime_prod_sharp_at_primorial {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ) :
    let M := ∏ p ∈ (Finset.Icc 1 ⌊ε₀ ^ (-(1 / δ))⌋₊).filter Nat.Prime, p
    ε₀ ^ (-(omega M : ℤ)) = bakerPrimeProdFactor ε₀ δ * (radical M : ℝ) ^ δ := by
  have _ := hε₀
  have _ := hδ
  intro M
  set k : ℕ := ⌊ε₀ ^ (-(1 / δ))⌋₊
  set S : Finset ℕ := (Finset.Icc 1 k).filter Nat.Prime
  have hM_prim : M = primorial k := by
    dsimp only [M]
    rw [← Nat.primesLE_eq_filter_Icc_one, ← primorial_eq_prod_primesLE]
  have hpf : M.primeFactors = S := by
    rw [hM_prim, primeFactors_primorial, Nat.primesLE_eq_filter_Icc_one]
  have hrad_rpow : (radical M : ℝ) ^ δ = ∏ p ∈ S, (p : ℝ) ^ δ := by
    unfold radical
    rw [hpf, Nat.cast_prod, finset_prod_rpow_v5b _ _ _ fun p _ ↦ Nat.cast_nonneg p]
  dsimp only [bakerPrimeProdFactor]
  rw [hrad_rpow, ← Finset.prod_mul_distrib]
  have hcongr :
      ∏ p ∈ S, (ε₀⁻¹ * (p : ℝ) ^ (-δ) * (p : ℝ) ^ δ) = ∏ _p ∈ S, ε₀⁻¹ := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
    rw [mul_assoc, ← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hcongr, Finset.prod_const, zpow_neg, zpow_natCast, ← inv_pow]
  unfold omega
  rw [hpf]

/-- Closed-form exponential upper bound on `bakerPrimeProdFactor ε₀ δ`. -/
theorem baker_prime_prod_upper_closed_form {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    (hX : 2 ≤ ε₀ ^ (-(1 / δ))) :
    bakerPrimeProdFactor ε₀ δ ≤
      Real.exp (18 * δ ^ 2 / Real.log (1 / ε₀) * ε₀ ^ (-(1 / δ))) := by
  set X : ℝ := ε₀ ^ (-(1 / δ))
  set S : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  have hX_pos : 0 < X := by linarith
  have hX_pow : X ^ δ = ε₀⁻¹ := by
    dsimp only [X]
    rw [← Real.rpow_mul hε₀.le]
    have hexp : -(1 / δ) * δ = -1 := by field_simp [hδ.ne']
    rw [hexp, Real.rpow_neg_one]
  have hlogX_eq : Real.log X = Real.log (1 / ε₀) / δ := by
    dsimp only [X]
    rw [Real.log_rpow hε₀, Real.log_div one_ne_zero hε₀.ne', Real.log_one, zero_sub]
    field_simp [hδ.ne']
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog_inv_pos : 0 < Real.log (1 / ε₀) := by
    have h1 : 0 < Real.log (1 / ε₀) / δ := hlogX_eq ▸ hlogX_pos
    exact (div_pos_iff_of_pos_right hδ).mp h1
  have hfac_pos : 0 < bakerPrimeProdFactor ε₀ δ := by
    dsimp only [bakerPrimeProdFactor]
    exact Finset.prod_pos fun p hp ↦
      mul_pos (inv_pos.mpr hε₀)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos) _)
  have hlog_fac :
      Real.log (bakerPrimeProdFactor ε₀ δ) =
        δ * ∑ p ∈ S, Real.log (X / (p : ℝ)) := by
    dsimp only [bakerPrimeProdFactor]
    rw [Real.log_prod fun p hp ↦ (mul_pos (inv_pos.mpr hε₀)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos) _)).ne',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
    have heq : ε₀⁻¹ * (p : ℝ) ^ (-δ) = (X / (p : ℝ)) ^ δ := by
      rw [← hX_pow, Real.div_rpow hX_pos.le hp_pos.le, div_eq_mul_inv, Real.rpow_neg hp_pos.le]
    rw [heq, Real.log_rpow (div_pos hX_pos hp_pos)]
  have hlog_le :
      Real.log (bakerPrimeProdFactor ε₀ δ) ≤
        18 * δ ^ 2 / Real.log (1 / ε₀) * X := by
    rw [hlog_fac]
    have hsum := sum_log_div_prime_le hX
    calc
      δ * ∑ p ∈ S, Real.log (X / (p : ℝ)) ≤ δ * (18 * X / Real.log X) :=
        mul_le_mul_of_nonneg_left hsum hδ.le
      _ = 18 * δ ^ 2 / Real.log (1 / ε₀) * X := by
        rw [hlogX_eq]
        field_simp [hδ.ne', hlog_inv_pos.ne']
  rw [← Real.exp_log hfac_pos]
  exact Real.exp_le_exp.mpr hlog_le

/-- Sharp Baker-to-Effective-*abc* bridge: replaces `m ^ (m ^ m)` with `bakerSharpABCConst C`. -/
theorem baker_explicit_abc_imp_effective_abc_sharp (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    EffectiveABCConjectureStmt (bakerSharpABCConst C) := by
  intro ε hε
  set θ : ℝ := 1 / max 2 (Real.log (Real.exp 1 / ε))
  have hmax_ge2 : (2 : ℝ) ≤ max 2 (Real.log (Real.exp 1 / ε)) := le_max_left _ _
  have hθ_pos : 0 < θ := div_pos zero_lt_one (by linarith)
  have hθ_le : θ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hmax_ge2
  have h1θ_pos : 0 < 1 - θ := by linarith
  set ε₀ : ℝ := θ * ε
  set δ : ℝ := (1 - θ) * ε
  have hε₀ : 0 < ε₀ := mul_pos hθ_pos hε
  have hδ : 0 < δ := mul_pos h1θ_pos hε
  have hfac_pos : 0 < bakerPrimeProdFactor ε₀ δ := by
    dsimp only [bakerPrimeProdFactor]
    exact Finset.prod_pos fun p hp ↦
      mul_pos (inv_pos.mpr hε₀)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos) _)
  refine ⟨mul_pos hC hfac_pos, fun a b c ha hb hab hcop ↦ ?_⟩
  set M : ℕ := a * b * c
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (by omega)
  have hR_pos : (0 : ℝ) < (radical M : ℝ) := Nat.cast_pos.mpr (radical_dvd_self hM).2
  have hstep := hBaker ε₀ hε₀ a b c ha hb hab hcop
  have habs := baker_prime_prod_absorption hε₀ hδ hM
  have hR_add : (radical M : ℝ) ^ δ * (radical M : ℝ) ^ (1 + ε₀) = (radical M : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add hR_pos]
    congr 1
    dsimp only [ε₀, δ]
    ring
  calc
    (c : ℝ) < C * ε₀ ^ (-(omega M : ℤ)) * (radical M : ℝ) ^ (1 + ε₀) := hstep
    _ ≤ C * (bakerPrimeProdFactor ε₀ δ * (radical M : ℝ) ^ δ) * (radical M : ℝ) ^ (1 + ε₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hC.le) (by positivity)
    _ = (C * bakerPrimeProdFactor ε₀ δ) * ((radical M : ℝ) ^ δ * (radical M : ℝ) ^ (1 + ε₀)) := by
        ring
    _ = bakerSharpABCConst C ε * (radical M : ℝ) ^ (1 + ε) := by
        rw [hR_add]
        rfl

/-! ### Block 3 — 54-Prime Kernel Certificate (`ε = 1 / 2`) -/

private def isPrimeLe256_v5b (n : ℕ) : Bool :=
  decide (2 ≤ n) && ([2, 3, 5, 7, 11, 13] : List ℕ).all fun d ↦ !(decide (d < n) && n % d == 0)

private theorem prime_iff_isPrimeLe256_v5b {n : ℕ} (hn : n ≤ 256) :
    n.Prime ↔ isPrimeLe256_v5b n = true := by
  simp only [isPrimeLe256_v5b, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    by_cases hdn : d < n
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hd2 : 2 ≤ d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact Or.inl hdn
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le16 : n.minFac ≤ 16 := by nlinarith
    have hm_lt : n.minFac < n := by
      have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hne : n.minFac ≠ n := fun h ↦ hnp (h ▸ hm_prime)
      omega
    have hm_mem : n.minFac ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
      have hm2 := hm_prime.two_le
      have hcases :
          n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨ n.minFac = 6 ∨
          n.minFac = 7 ∨ n.minFac = 8 ∨ n.minFac = 9 ∨ n.minFac = 10 ∨ n.minFac = 11 ∨
          n.minFac = 12 ∨ n.minFac = 13 ∨ n.minFac = 14 ∨ n.minFac = 15 ∨ n.minFac = 16 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · simp [h]
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
    rcases hall n.minFac hm_mem with hnotlt | hmod
    · exact hnotlt hm_lt
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private def primesLe256List_v5b : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private theorem filter_primes_Icc_256_eq_v5b :
    (Finset.Icc 1 256).filter Nat.Prime = primesLe256List_v5b.toFinset := by
  have hlist : (List.range 257).filter isPrimeLe256_v5b = primesLe256List_v5b := by decide
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, ← hlist, List.mem_filter,
    List.mem_range]
  constructor
  · rintro ⟨⟨_, hn256⟩, hp⟩
    exact ⟨by omega, (prime_iff_isPrimeLe256_v5b hn256).mp hp⟩
  · rintro ⟨hn257, hbool⟩
    have hn256 : n ≤ 256 := by omega
    have hp : n.Prime := (prime_iff_isPrimeLe256_v5b hn256).mpr hbool
    exact ⟨⟨hp.one_le, hn256⟩, hp⟩

private theorem prod_primesLe256_eq_v5b :
    ∏ p ∈ primesLe256List_v5b.toFinset, p =
      13082761331670030 * 196164712672886348479652149 *
        11619338480236377089380289447 * 2155171312918486894641801011047 := by
  have hnodup : primesLe256List_v5b.Nodup := by decide
  rw [List.prod_toFinset _ hnodup]
  let L₁ : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  let L₂ : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]
  let L₃ : List ℕ := [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]
  let L₄ : List ℕ := [181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]
  have hsplit : primesLe256List_v5b = L₁ ++ (L₂ ++ (L₃ ++ L₄)) := rfl
  have h1 : L₁.prod = 13082761331670030 := by
    dsimp only [L₁]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h2 : L₂.prod = 196164712672886348479652149 := by
    dsimp only [L₂]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h3 : L₃.prod = 11619338480236377089380289447 := by
    dsimp only [L₃]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h4 : L₄.prod = 2155171312918486894641801011047 := by
    dsimp only [L₄]; simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [List.map_id', hsplit, List.prod_append, List.prod_append, List.prod_append, h1, h2, h3, h4]
  ring

/-- 54-prime kernel certificate for `ε = 1 / 2`: `bakerPrimeProdFactor (1/4) (1/4) ≤ 20381853`
and `bakerPrimeProdFactor (1/4) (1/4) ^ 4 < 10 ^ 30`. -/
theorem baker_prime_prod_quarter_quarter_cert :
    bakerPrimeProdFactor (1 / 4) (1 / 4) ^ 4 < (10 : ℝ) ^ 30 ∧
    bakerPrimeProdFactor (1 / 4) (1 / 4) ≤ 20381853 := by
  have hcutoff : (1 / 4 : ℝ) ^ (-(1 / (1 / 4 : ℝ))) = 256 := by
    have h4 : -(1 / (1 / 4 : ℝ)) = (-4 : ℝ) := by norm_num
    rw [h4, Real.rpow_neg (by norm_num)]
    have h4n : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4n, Real.rpow_natCast]
    norm_num
  have hfloor : ⌊(1 / 4 : ℝ) ^ (-(1 / (1 / 4 : ℝ)))⌋₊ = 256 := by
    rw [hcutoff]
    exact Nat.floor_natCast 256
  set S : Finset ℕ := (Finset.Icc 1 256).filter Nat.Prime
  have hS_eq : S = primesLe256List_v5b.toFinset := filter_primes_Icc_256_eq_v5b
  have hcard : S.card = 54 := by rw [hS_eq]; decide
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos)
  have hpow4 :
      bakerPrimeProdFactor (1 / 4) (1 / 4) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) = (256 : ℝ) ^ 54 := by
    dsimp only [bakerPrimeProdFactor]
    rw [hfloor]
    change (∏ p ∈ S, (1 / 4 : ℝ)⁻¹ * (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) = _
    rw [← Finset.prod_pow, Nat.cast_prod, ← Finset.prod_mul_distrib]
    have hcongr :
        ∏ p ∈ S, (((1 / 4 : ℝ)⁻¹ * (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 * (p : ℝ)) =
          ∏ _p ∈ S, (256 : ℝ) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul hp_pos.le]
      have hneg1 : -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 := by norm_num
      have h256 : ((1 / 4 : ℝ)⁻¹) ^ 4 = (256 : ℝ) := by norm_num
      rw [hneg1, Real.rpow_neg_one, h256, mul_assoc, inv_mul_cancel₀ hp_pos.ne', mul_one]
    rw [hcongr, Finset.prod_const, hcard]
  have hcert_nat : 256 ^ 54 ≤ 20381853 ^ 4 * ∏ p ∈ S, p := by
    rw [hS_eq, prod_primesLe256_eq_v5b]
    norm_num
  have hcert_r : (256 : ℝ) ^ 54 ≤ (20381853 : ℝ) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) := by
    have hcast : ((256 ^ 54 : ℕ) : ℝ) ≤ ((20381853 ^ 4 * ∏ p ∈ S, p : ℕ) : ℝ) := by
      exact_mod_cast hcert_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hpow4_le : bakerPrimeProdFactor (1 / 4) (1 / 4) ^ 4 ≤ (20381853 : ℝ) ^ 4 := by
    have hmul :
        bakerPrimeProdFactor (1 / 4) (1 / 4) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) ≤
          (20381853 : ℝ) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [hpow4]
      exact hcert_r
    exact le_of_mul_le_mul_right hmul hprod_pos
  have hle : bakerPrimeProdFactor (1 / 4) (1 / 4) ≤ 20381853 := by
    have hnn : 0 ≤ bakerPrimeProdFactor (1 / 4) (1 / 4) := by
      dsimp only [bakerPrimeProdFactor]
      exact Finset.prod_nonneg fun p hp ↦
        mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) hpow4_le
  have hlt30 : bakerPrimeProdFactor (1 / 4) (1 / 4) ^ 4 < (10 : ℝ) ^ 30 :=
    lt_of_le_of_lt hpow4_le (by norm_num : (20381853 : ℝ) ^ 4 < (10 : ℝ) ^ 30)
  exact ⟨hlt30, hle⟩

/-! ### Block 4 — Crushed `B_rad` for Bounded `radical P.index ≤ R` (`B₁^B₁ → exp(48 √B₁)`) -/

private theorem floor_real_sqrt_nat_v5b (B : ℕ) : ⌊Real.sqrt (B : ℝ)⌋₊ = Nat.sqrt B := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  constructor
  · rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hsq : Nat.sqrt B * Nat.sqrt B ≤ B := Nat.sqrt_le B
    have hcast : ((Nat.sqrt B * Nat.sqrt B : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hsq
    simpa only [Nat.cast_mul, sq] using hcast
  · rw [Real.sqrt_lt' (by positivity)]
    have hlt : B < (Nat.sqrt B + 1) * (Nat.sqrt B + 1) := Nat.lt_succ_sqrt B
    have hcast : (B : ℝ) < (((Nat.sqrt B + 1) * (Nat.sqrt B + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, sq] using hcast

private theorem factorization_prod_prime_pow_v5b (T : Finset ℕ) (f : ℕ → ℕ)
    (hT : ∀ q ∈ T, q.Prime) (r : ℕ) :
    (∏ q ∈ T, q ^ f q).factorization r = if r ∈ T then f r else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.factorization_one, zero_apply,
      Finset.notMem_empty, ↓reduceIte]
  | insert a s ha ih =>
    have ha_prime : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    have ha_ne0 : a ^ f a ≠ 0 := pow_ne_zero (f a) ha_prime.ne_zero
    have hs_ne0 : (∏ q ∈ s, q ^ f q) ≠ 0 :=
      (Finset.prod_pos fun q hq ↦ pow_pos (hs_prime q hq).pos (f q)).ne'
    rw [Finset.prod_insert ha, Nat.factorization_mul ha_ne0 hs_ne0, add_apply,
      ha_prime.factorization_pow, Finsupp.single_apply, ih hs_prime]
    by_cases hra : r = a
    · subst hra
      simp only [Finset.mem_insert_self, ↓reduceIte, ha, add_zero]
    · simp only [↓reduceIte, zero_add, Finset.mem_insert, hra, false_or]

/-- Crushed prime-power bound: if `q ^ (2 * v_q(M)) < B` for every `q ∣ M` and `4 ≤ B`, then
`M ≤ B ^ π(⌊√B⌋)` and `(M : ℝ) ≤ exp(4 √B)`. -/
theorem le_exp_four_sqrt_of_prime_pow_lt {M B : ℕ} (hM : 0 < M) (hB : 4 ≤ B)
    (h : ∀ q ∈ M.primeFactors, q ^ (2 * M.factorization q) < B) :
    M ≤ B ^ ((Finset.Icc 1 (Nat.sqrt B)).filter Nat.Prime).card ∧
    (M : ℝ) ≤ Real.exp (4 * Real.sqrt (B : ℝ)) := by
  set S : Finset ℕ := (Finset.Icc 1 (Nat.sqrt B)).filter Nat.Prime
  have hsub : M.primeFactors ⊆ S := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hfq : 1 ≤ M.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hM.ne').mp (Nat.dvd_of_mem_primeFactors hq)
    have hq2_lt : q ^ 2 < B := by
      have hle : q ^ 2 ≤ q ^ (2 * M.factorization q) :=
        Nat.pow_le_pow_right hq_prime.pos (by omega)
      exact lt_of_le_of_lt hle (h q hq)
    have hq_le_sqrt : q ≤ Nat.sqrt B := by
      by_contra hgt
      have hge : Nat.sqrt B + 1 ≤ q := by omega
      have hlt_succ : B < (Nat.sqrt B + 1) * (Nat.sqrt B + 1) := Nat.lt_succ_sqrt B
      have hsq_ge : (Nat.sqrt B + 1) * (Nat.sqrt B + 1) ≤ q * q := Nat.mul_le_mul hge hge
      rw [sq] at hq2_lt
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.one_le, hq_le_sqrt⟩, hq_prime⟩
  have hcard_le : M.primeFactors.card ≤ S.card := Finset.card_le_card hsub
  have hprod_eq : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M := by
    rw [← Nat.support_factorization M]
    exact Nat.prod_factorization_pow_eq_self hM.ne'
  have hM2_le : M ^ 2 ≤ B ^ S.card := by
    have hM2_eq : M ^ 2 = ∏ q ∈ M.primeFactors, q ^ (2 * M.factorization q) := by
      conv_lhs => rw [← hprod_eq]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [← pow_mul, mul_comm (M.factorization q) 2]
    have hprod_le : ∏ q ∈ M.primeFactors, q ^ (2 * M.factorization q) ≤ B ^ M.primeFactors.card := by
      calc
        ∏ q ∈ M.primeFactors, q ^ (2 * M.factorization q) ≤ ∏ _q ∈ M.primeFactors, B :=
          Finset.prod_le_prod fun q hq ↦ le_of_lt (h q hq)
        _ = B ^ M.primeFactors.card := Finset.prod_const B
    calc
      M ^ 2 = ∏ q ∈ M.primeFactors, q ^ (2 * M.factorization q) := hM2_eq
      _ ≤ B ^ M.primeFactors.card := hprod_le
      _ ≤ B ^ S.card := Nat.pow_le_pow_right (by omega) hcard_le
  have hM_le_B : M ≤ B ^ S.card := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) M) hM2_le
  have hB_r : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (B : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hB_pos.le]
    norm_num
    linarith
  have hcard_r : (S.card : ℝ) ≤ 8 * Real.sqrt (B : ℝ) / Real.log (B : ℝ) := by
    have hpi_eq : S.card = Nat.primeCounting ⌊Real.sqrt (B : ℝ)⌋₊ := by
      rw [floor_real_sqrt_nat_v5b B]
      dsimp only [S]
      rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
    rw [hpi_eq]
    have hpi := primeCounting_floor_le_four_mul_div_log_v5b (by linarith : (1 : ℝ) < Real.sqrt (B : ℝ))
    rw [Real.log_sqrt hB_pos.le] at hpi
    have hrhs : 4 * Real.sqrt (B : ℝ) / (Real.log (B : ℝ) / 2) =
        8 * Real.sqrt (B : ℝ) / Real.log (B : ℝ) := by
      field_simp [hlogB_pos.ne']
      ring
    rwa [hrhs] at hpi
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM2_r : (M : ℝ) ^ 2 ≤ (B : ℝ) ^ S.card := by
    have hcast : ((M ^ 2 : ℕ) : ℝ) ≤ ((B ^ S.card : ℕ) : ℝ) := by exact_mod_cast hM2_le
    simpa only [Nat.cast_pow] using hcast
  have hlogM2 : Real.log ((M : ℝ) ^ 2) ≤ Real.log ((B : ℝ) ^ S.card) :=
    Real.log_le_log (pow_pos hM_rpos 2) hM2_r
  rw [Real.log_pow, Real.log_pow] at hlogM2
  have hlogM_le : Real.log (M : ℝ) ≤ 4 * Real.sqrt (B : ℝ) := by
    have hmul : (S.card : ℝ) * Real.log (B : ℝ) ≤ 8 * Real.sqrt (B : ℝ) := by
      calc
        (S.card : ℝ) * Real.log (B : ℝ)
          ≤ (8 * Real.sqrt (B : ℝ) / Real.log (B : ℝ)) * Real.log (B : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_r hlogB_pos.le
        _ = 8 * Real.sqrt (B : ℝ) := div_mul_cancel₀ _ hlogB_pos.ne'
    have h2 : (2 : ℝ) * Real.log (M : ℝ) ≤ 8 * Real.sqrt (B : ℝ) := by
      have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [hcast2] at hlogM2
      exact le_trans hlogM2 hmul
    linarith
  have hM_exp : (M : ℝ) ≤ Real.exp (4 * Real.sqrt (B : ℝ)) := by
    rw [← Real.exp_log hM_rpos]
    exact Real.exp_le_exp.mpr hlogM_le
  exact ⟨hM_le_B, hM_exp⟩

/-- Crushed explicit *abc* bound for bounded index radical `radical P.index ≤ R`, reducing
`B₁ ^ B₁` down to `exp(48 √B₁)` and splitting `5 ≤ P.α` into at most `Nat.log 5 B_p`
Euler-generating components plus a crushed non-generator part. -/
theorem bounded_radical_index_crushed_explicit_abc_bound (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R B₁ B_p B₂ : ℕ)
    (hB₁_4 : 4 ≤ B₁) (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp_5 : 5 ≤ B_p) (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂) (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hrad : radical P.index ≤ R) :
    (n : ℝ) ≤ max (10 * Real.exp (48 * Real.sqrt (B₁ : ℝ)))
      ((B_p : ℝ) * (B₂ : ℝ) ^ (Nat.log 5 B_p) * Real.exp (8 * Real.sqrt (B₁ : ℝ))) := by
  have _ := hBp_5
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hmax_eq : ((max R 1 : ℕ) : ℝ) = (max R 1 : ℝ) := by rw [Nat.cast_max, Nat.cast_one]
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hindex_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hcases with hα1 | hα5
  · obtain ⟨q₀, hq₀, hp_dvd, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _⟩ :=
      alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hm₀_exp : (nonGeneratorPart P q₀ : ℝ) ≤ Real.exp (4 * Real.sqrt (B₁ : ℝ)) := by
      refine (le_exp_four_sqrt_of_prime_pow_lt hm₀_pos hB₁_4 fun q hq ↦ ?_).2
      have hq_er : q ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hq
      rcases Finset.mem_erase.mp hq_er with ⟨hq_ne, hq_m⟩
      rw [hm₀_fact q hq]
      have hndvd : ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) := fun hd ↦ hq_ne (huniq q hq_m hd)
      have hcomp :=
        ((per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq_m).2.2.2 hndvd).2.1
      have hrad_r : (radical P.index : ℝ) ≤ (max R 1 : ℝ) := by
        rw [← hmax_eq]
        exact_mod_cast le_trans hrad (le_max_left R 1)
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 7
      have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₁ : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_trans (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6)))
          hB₁
      exact Nat.cast_lt.mp hlt
    have hn_lt : n < 10 * (nonGeneratorPart P q₀) ^ 12 :=
      (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀
        hp_dvd).2.2.2.2.2.2.2.1
    have hn_r : (n : ℝ) ≤ 10 * (nonGeneratorPart P q₀ : ℝ) ^ 12 := by
      have hcast : (n : ℝ) ≤ ((10 * (nonGeneratorPart P q₀) ^ 12 : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hn_lt
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hexp12 : (Real.exp (4 * Real.sqrt (B₁ : ℝ))) ^ 12 = Real.exp (48 * Real.sqrt (B₁ : ℝ)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hn_bound : (n : ℝ) ≤ 10 * Real.exp (48 * Real.sqrt (B₁ : ℝ)) := by
      calc
        (n : ℝ) ≤ 10 * (nonGeneratorPart P q₀ : ℝ) ^ 12 := hn_r
        _ ≤ 10 * (Real.exp (4 * Real.sqrt (B₁ : ℝ))) ^ 12 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm₀_exp 12) (by norm_num)
        _ = 10 * Real.exp (48 * Real.sqrt (B₁ : ℝ)) := by rw [hexp12]
    exact le_trans hn_bound (le_max_left _ _)
  · have hpα9 := (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).2.2.2.1
    have hs_dvd_rad : P.s ∣ radical P.index :=
      (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.2.2.2.2.2.2.2.1
    have hs_le_R : (P.s : ℝ) ≤ (max R 1 : ℝ) := by
      have hrad_pos : 0 < radical P.index := (radical_dvd_self hindex_pos.ne').2
      rw [← hmax_eq]
      exact_mod_cast le_trans (Nat.le_of_dvd hrad_pos hs_dvd_rad) (le_trans hrad (le_max_left R 1))
    have hpα_le_lhs : ((P.p ^ P.α : ℕ) : ℝ) ≤ 128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by
      have hpow_nat : P.p ^ P.α ≤ (P.p ^ P.α) ^ 9 := by
        calc
          P.p ^ P.α = (P.p ^ P.α) ^ 1 := (pow_one _).symm
          _ ≤ (P.p ^ P.α) ^ 9 := Nat.pow_le_pow_right (pow_pos P.hp_prime.pos P.α) (by decide)
      have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by exact_mod_cast hpow_nat
      have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ 5 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 128)
      calc
        ((P.p ^ P.α : ℕ) : ℝ) = 1 * ((P.p ^ P.α : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ (128 : ℝ) ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 :=
            mul_le_mul h128 h1 (Nat.cast_nonneg _) (by positivity)
    have hpα_lt : P.p ^ P.α < B_p := Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hpα_le_lhs
      (lt_of_lt_of_le hpα9 (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_R 35) (pow_nonneg hK_pos.le 60)))) hBp)
    have hp5 : 5 ≤ P.p := by
      have := P.hp_prime.two_le
      have := P.hp4
      omega
    have hp_le : P.p ≤ B_p := by
      have hp_le_pow : P.p ≤ P.p ^ P.α := by
        calc
          P.p = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
      exact le_trans hp_le_pow (le_of_lt hpα_lt)
    have hα_le_log : P.α ≤ Nat.log 5 B_p := by
      refine Nat.le_log_of_pow_le (by decide : 1 < 5) ?_
      exact le_trans (Nat.pow_le_pow_left hp5 P.α) (le_of_lt hpα_lt)
    set G : Finset ℕ := P.m.primeFactors.filter (fun q ↦ P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    set NG : Finset ℕ := P.m.primeFactors.filter (fun q ↦ ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))))
    have hG_card_le : G.card ≤ P.α := by
      have hm2_ne0 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
      have hσ_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
        rw [sigma_one_eq_prod_primeFactors hm2_ne0, Nat.primeFactors_pow P.m (by decide)]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
        rw [P.hsigma_m]
        dsimp only [OddPerfectParams.index]
        ring
      have hp_dvd_G : P.p ^ G.card ∣ ∏ q ∈ G, σ 1 (q ^ (2 * P.m.factorization q)) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ (Finset.mem_filter.mp hq).2
      have hG_dvd_σ : (∏ q ∈ G, σ 1 (q ^ (2 * P.m.factorization q))) ∣ P.p ^ P.α * P.index := by
        rw [← hσ_eq, hσ_prod]
        exact Finset.prod_dvd_prod_of_subset G P.m.primeFactors _ (Finset.filter_subset _ _)
      have hcop_pd : Nat.Coprime (P.p ^ G.card) P.index := by
        have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]
          exact ⟨P.s * P.v ^ 2, by ring⟩
        exact ((P.hcop.pow_right 2).coprime_dvd_right hd_dvd_m2).pow_left G.card
      have hp_dvd_pα : P.p ^ G.card ∣ P.p ^ P.α :=
        hcop_pd.dvd_of_dvd_mul_right (dvd_trans hp_dvd_G hG_dvd_σ)
      exact (Nat.pow_dvd_pow_iff_le_right P.hp_prime.one_lt).mp hp_dvd_pα
    have hG_prod_le : ∏ q ∈ G, q ^ (2 * P.m.factorization q) ≤ B₂ ^ Nat.log 5 B_p := by
      have hle_B₂ : ∀ q ∈ G, q ^ (2 * P.m.factorization q) ≤ B₂ := by
        intro q hq
        have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
        have hcomp := (per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq_m).2.2.1
        have hprod_le : ((P.p * radical P.index : ℕ) : ℝ) ≤ ((B_p * max R 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul hp_le (le_trans hrad (le_max_left R 1))
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le 7
        have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₂ : ℝ) := by
          rw [Nat.cast_pow]
          exact lt_trans (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6)))
            hB₂
        exact le_of_lt (Nat.cast_lt.mp hlt)
      calc
        ∏ q ∈ G, q ^ (2 * P.m.factorization q) ≤ ∏ _q ∈ G, B₂ := Finset.prod_le_prod hle_B₂
        _ = B₂ ^ G.card := Finset.prod_const B₂
        _ ≤ B₂ ^ Nat.log 5 B_p := Nat.pow_le_pow_right hB₂_pos (le_trans hG_card_le hα_le_log)
    set M_ng : ℕ := ∏ q ∈ NG, q ^ P.m.factorization q
    have hNG_prime : ∀ q ∈ NG, q.Prime := fun q hq ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hMng_pos : 0 < M_ng :=
      Finset.prod_pos fun q hq ↦ pow_pos (hNG_prime q hq).pos _
    have hMng_exp : (M_ng : ℝ) ≤ Real.exp (4 * Real.sqrt (B₁ : ℝ)) := by
      refine (le_exp_four_sqrt_of_prime_pow_lt hMng_pos hB₁_4 fun q hq ↦ ?_).2
      have hfact_q := factorization_prod_prime_pow_v5b NG (fun r ↦ P.m.factorization r) hNG_prime q
      have hq_ne0 : M_ng.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hq
      have hq_NG : q ∈ NG := by
        split_ifs at hfact_q with hmem
        · exact hmem
        · exact absurd hfact_q hq_ne0
      simp only [hq_NG, ↓reduceIte] at hfact_q
      rw [hfact_q]
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_NG).1
      have hndvd : ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) := (Finset.mem_filter.mp hq_NG).2
      have hcomp :=
        ((per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq_m).2.2.2 hndvd).2.1
      have hrad_r : (radical P.index : ℝ) ≤ (max R 1 : ℝ) := by
        rw [← hmax_eq]
        exact_mod_cast le_trans hrad (le_max_left R 1)
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 7
      have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₁ : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_trans (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6)))
          hB₁
      exact Nat.cast_lt.mp hlt
    have hm2_split : P.m ^ 2 = (∏ q ∈ G, q ^ (2 * P.m.factorization q)) * M_ng ^ 2 := by
      have hm_prod : P.m = ∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q := by
        rw [← Nat.support_factorization P.m]
        exact (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
      have hm2_prod : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := by
        conv_lhs => rw [hm_prod]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← pow_mul, mul_comm (P.m.factorization q) 2]
      have hMng2 : M_ng ^ 2 = ∏ q ∈ NG, q ^ (2 * P.m.factorization q) := by
        dsimp only [M_ng]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← pow_mul, mul_comm (P.m.factorization q) 2]
      rw [hm2_prod, hMng2, ← Finset.prod_filter_mul_prod_filter_not P.m.primeFactors
        (fun q ↦ P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))]
    have hn_r : (n : ℝ) ≤ (B_p : ℝ) * (B₂ : ℝ) ^ (Nat.log 5 B_p) * Real.exp (8 * Real.sqrt (B₁ : ℝ)) := by
      have hn_nat : n ≤ B_p * B₂ ^ Nat.log 5 B_p * M_ng ^ 2 := by
        rw [P.hn_eq, hm2_split, ← mul_assoc]
        exact Nat.mul_le_mul_right (M_ng ^ 2) (Nat.mul_le_mul (le_of_lt hpα_lt) hG_prod_le)
      have hn_cast : (n : ℝ) ≤ (B_p : ℝ) * (B₂ : ℝ) ^ (Nat.log 5 B_p) * (M_ng : ℝ) ^ 2 := by
        have hcast : (n : ℝ) ≤ ((B_p * B₂ ^ Nat.log 5 B_p * M_ng ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hn_nat
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      have hexp8 : (Real.exp (4 * Real.sqrt (B₁ : ℝ))) ^ 2 = Real.exp (8 * Real.sqrt (B₁ : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      have hMng2_le : (M_ng : ℝ) ^ 2 ≤ Real.exp (8 * Real.sqrt (B₁ : ℝ)) := by
        rw [← hexp8]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hMng_exp 2
      exact le_trans hn_cast (mul_le_mul_of_nonneg_left hMng2_le (by positivity))
    exact le_trans hn_r (le_max_right _ _)

/-! ### Block 5 — Upgraded Dris Narrow Band (`α = 1`, `m < p`): Pure-Integer Breakthrough -/

private theorem pow_omega_le_of_finset_v5b {B M K : ℕ} (hM : 0 < M) (S : Finset ℕ)
    (hS_pos : ∀ r ∈ S, 0 < r) (hS_le : ∀ r ∈ S, r ≤ B)
    (houtside : ∀ r ∈ M.primeFactors, r ∉ S → B ≤ r)
    (hcert : B ^ S.card ≤ K * ∏ r ∈ S, r) :
    B ^ omega M ≤ K * M := by
  set A : Finset ℕ := M.primeFactors ∩ S
  set D : Finset ℕ := M.primeFactors \ S
  have hdisj : Disjoint A D := Finset.disjoint_iff_inter_eq_empty.mpr (by
    ext x
    simp only [A, D, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    tauto)
  have hunion : A ∪ D = M.primeFactors := by
    ext x
    simp only [A, D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hA_sub : A ⊆ S := Finset.inter_subset_right
  have hcard : omega M = A.card + D.card := by
    unfold omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hrad : radical M = (∏ r ∈ A, r) * (∏ r ∈ D, r) := by
    unfold radical
    rw [← hunion, Finset.prod_union hdisj]
  have hS_prod : ∏ r ∈ S, r = (∏ r ∈ A, r) * (∏ r ∈ S \ A, r) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
  have hS_card : S.card = A.card + (S \ A).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
  have hprod_SA : ∏ r ∈ S \ A, r ≤ B ^ (S \ A).card := by
    calc
      ∏ r ∈ S \ A, r ≤ ∏ _r ∈ S \ A, B :=
        Finset.prod_le_prod fun r hr ↦ hS_le r (Finset.mem_sdiff.mp hr).1
      _ = B ^ (S \ A).card := Finset.prod_const B
  have hS_pos_prod : 0 < ∏ r ∈ S, r := Finset.prod_pos hS_pos
  have hA_bound : B ^ A.card ≤ K * ∏ r ∈ A, r := by
    have hmul : B ^ A.card * (∏ r ∈ S, r) ≤ (K * ∏ r ∈ A, r) * (∏ r ∈ S, r) := by
      calc
        B ^ A.card * (∏ r ∈ S, r)
          = B ^ A.card * ((∏ r ∈ A, r) * (∏ r ∈ S \ A, r)) := by rw [hS_prod]
        _ ≤ B ^ A.card * ((∏ r ∈ A, r) * B ^ (S \ A).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod_SA)
        _ = (∏ r ∈ A, r) * (B ^ A.card * B ^ (S \ A).card) := by ring
        _ = (∏ r ∈ A, r) * B ^ S.card := by rw [← pow_add, ← hS_card]
        _ ≤ (∏ r ∈ A, r) * (K * ∏ r ∈ S, r) := Nat.mul_le_mul_left _ hcert
        _ = (K * ∏ r ∈ A, r) * (∏ r ∈ S, r) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hS_pos_prod
  have hD_bound : B ^ D.card ≤ ∏ r ∈ D, r := by
    calc
      B ^ D.card = ∏ _r ∈ D, B := (Finset.prod_const B).symm
      _ ≤ ∏ r ∈ D, r := Finset.prod_le_prod
          fun r hr ↦ houtside r (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
  have hrad_le_M : radical M ≤ M := Nat.le_of_dvd hM (radical_dvd_self hM.ne').1
  calc
    B ^ omega M = B ^ A.card * B ^ D.card := by rw [hcard, pow_add]
    _ ≤ (K * ∏ r ∈ A, r) * (∏ r ∈ D, r) := Nat.mul_le_mul hA_bound hD_bound
    _ = K * radical M := by rw [hrad]; ring
    _ ≤ K * M := Nat.mul_le_mul_left K hrad_le_M

private theorem pow4_omega_le_three_mul_v5b {M : ℕ} (hM : 0 < M) :
    4 ^ omega M ≤ 3 * M := by
  refine pow_omega_le_of_finset_v5b hM ({2, 3} : Finset ℕ) (by decide) (by decide) ?_ (by decide)
  intro r hr hnot
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hr_prime.two_le
  have hne2 : r ≠ 2 := fun h ↦ hnot (by subst h; decide)
  have hne3 : r ≠ 3 := fun h ↦ hnot (by subst h; decide)
  omega

private def primesLt64List_v5b : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private theorem pow64_omega_le_three_e9_mul_v5b {M : ℕ} (hM : 0 < M) :
    64 ^ omega M ≤ 3 * 10 ^ 9 * M := by
  have hlist64 : (List.range 64).filter isPrimeLe256_v5b = primesLt64List_v5b := by decide
  refine pow_omega_le_of_finset_v5b hM primesLt64List_v5b.toFinset (by decide) (by decide) ?_ ?_
  · intro r hr hnot
    by_contra hlt
    have hr64 : r < 64 := by omega
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hbool : isPrimeLe256_v5b r = true := (prime_iff_isPrimeLe256_v5b (by omega)).mp hr_prime
    have hmem : r ∈ primesLt64List_v5b := by
      rw [← hlist64, List.mem_filter, List.mem_range]
      exact ⟨hr64, hbool⟩
    exact hnot (List.mem_toFinset.mpr hmem)
  · have hcard : primesLt64List_v5b.toFinset.card = 18 := by decide
    have hnodup : primesLt64List_v5b.Nodup := by decide
    have hprod : ∏ r ∈ primesLt64List_v5b.toFinset, r = 223092870 * 525737919635921 := by
      rw [List.prod_toFinset _ hnodup, List.map_id']
      let A₁ : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
      let A₂ : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59, 61]
      have hsp : primesLt64List_v5b = A₁ ++ A₂ := rfl
      have h1 : A₁.prod = 223092870 := by
        dsimp only [A₁]; simp only [List.prod_cons, List.prod_nil, mul_one]
      have h2 : A₂.prod = 525737919635921 := by
        dsimp only [A₂]; simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [hsp, List.prod_append, h1, h2]
    rw [hcard, hprod]
    norm_num

private theorem narrow_band_n_lt_q_pow_six_e_v5b {n q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_prime : q.Prime) (hq7 : 7 ≤ q) (he1 : 1 ≤ P.m.factorization q)
    (hs1 : P.s = 1) (hu_eq : P.u = q ^ P.m.factorization q)
    (hp_eq : P.p = σ 1 (q ^ (2 * P.m.factorization q))) (h2v2 : 2 * P.v ^ 2 = P.p + 1) :
    n < (q ^ (2 * P.m.factorization q)) ^ 3 := by
  set e : ℕ := P.m.factorization q
  set Q : ℕ := q ^ (2 * e)
  have hQ_pos : 0 < Q := pow_pos hq_prime.pos (2 * e)
  have hQ_ge7 : 7 ≤ Q := by
    calc
      7 ≤ q := hq7
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (2 * e) := Nat.pow_le_pow_right hq_prime.pos (by omega)
  have h6p_lt : 6 * P.p < 7 * Q := by
    rw [hp_eq]
    have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
    have hle : 6 * q ≤ 7 * (q - 1) := by omega
    have hmul : (q - 1) * (6 * σ 1 (q ^ (2 * e))) < (q - 1) * (7 * Q) := by
      calc
        (q - 1) * (6 * σ 1 (q ^ (2 * e))) = 6 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
        _ < 6 * (q * Q) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (6 * q) * Q := by ring
        _ ≤ (7 * (q - 1)) * Q := Nat.mul_le_mul_right Q hle
        _ = (q - 1) * (7 * Q) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2n_eq : 2 * n = P.p * (P.p + 1) * Q := by
    have hm2 : P.m ^ 2 = Q * P.v ^ 2 := by
      dsimp only [OddPerfectParams.m, Q]
      rw [hs1, one_mul, hu_eq, mul_pow, ← pow_mul, mul_comm e 2]
    calc
      2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := by conv_lhs => rw [P.hn_eq]
      _ = P.p * (2 * P.v ^ 2) * Q := by rw [hα1, pow_one, hm2]; ring
      _ = P.p * (P.p + 1) * Q := by rw [h2v2]
  have h72n_lt : 72 * n < 72 * Q ^ 3 := by
    have h6p6_lt : 6 * P.p + 6 < 8 * Q := by omega
    have hprod := Nat.mul_lt_mul_of_lt_of_lt h6p_lt h6p6_lt
    calc
      72 * n = 36 * (2 * n) := by ring
      _ = ((6 * P.p) * (6 * P.p + 6)) * Q := by rw [h2n_eq]; ring
      _ < ((7 * Q) * (8 * Q)) * Q := Nat.mul_lt_mul_of_pos_right hprod hQ_pos
      _ = 56 * Q ^ 3 := by ring
      _ < 72 * Q ^ 3 := Nat.mul_lt_mul_of_pos_right (by decide : 56 < 72) (pow_pos hQ_pos 3)
  exact Nat.lt_of_mul_lt_mul_left h72n_lt

private theorem generator_unique_v5b {n q q' : ℕ} (P : OddPerfectParams n)
    (hq_mem : q ∈ P.m.primeFactors) (hq'_mem : q' ∈ P.m.primeFactors)
    (hq_u : P.u = q ^ P.m.factorization q) (hq'_u : P.u = q' ^ P.m.factorization q') :
    q = q' := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq'_prime : q'.Prime := Nat.prime_of_mem_primeFactors hq'_mem
  have he1 : 1 ≤ P.m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have hq_dvd_pow : q ∣ q' ^ P.m.factorization q' := by
    rw [← hq'_u, hq_u]
    exact dvd_pow_self q (by omega)
  exact (Nat.prime_dvd_prime_iff_eq hq_prime hq'_prime).mp (hq_prime.dvd_of_dvd_pow hq_dvd_pow)

/-- Crushed Dris narrow-band Baker bound (`ε = 1 / 4`, 18-prime certificate, `9 ^ 7 ≤ 7 ^ 8`):
`(n : ℝ) < 10 ^ 222 * (max C 1) ^ 24`, slashing `10 ^ 252 * C ^ 54` by `C ^ 30`. -/
theorem dris_narrow_band_baker_crushed_bounds (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      P.α = 1 → P.m < P.p → (n : ℝ) < (10 : ℝ) ^ 222 * (max C 1) ^ 24 := by
  intro n hodd hperf P hα1 hm_lt
  obtain ⟨hs1, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  obtain ⟨q, hq_mem, hu_eq, he8, hfree, _, _, _⟩ :=
    dris_narrow_band_baker_abc_bounds C hC hBaker n hodd hperf P hα1 hm_lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q', hq'_mem, hq'7, _, _, _, hu'_eq, _, hp'_eq, h2v2',
    _, _, h3pow', _, _⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := generator_unique_v5b P hq_mem hq'_mem hu_eq hu'_eq
  subst hqq'
  set e : ℕ := P.m.factorization q
  set W : ℕ := narrowBandBakerOmega q e P.v
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  obtain ⟨_, _, hW_ub⟩ := narrowBandBakerOmega_bounds n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  set N : ℕ := (q - 2) * (q - 1)
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hcop_q21 : Nat.Coprime (q - 2) (q - 1) := by
    have h1 : q - 1 = (q - 2) + 1 := by omega
    rw [h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hωN : omega N = omega (q - 2) + omega (q - 1) := by
    unfold omega
    have hdisj : Disjoint (q - 2).primeFactors (q - 1).primeFactors := by
      refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr1
      have hrg : r ∣ Nat.gcd (q - 2) (q - 1) :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr1) (Nat.dvd_of_mem_primeFactors hr2)
      rw [hcop_q21.gcd_eq_one] at hrg
      exact hrp.not_dvd_one hrg
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint hdisj]
  have hW_ub' : W ≤ 1 + omega N + omega P.v := by
    have h1 : W ≤ 1 + omega (q - 2) + omega (q - 1) + omega P.v := hW_ub
    omega
  have hN_lt_q2 : N < q ^ 2 := by
    dsimp only [N]
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have h4W_nat : 4 ^ (16 * W) < 10 ^ 58 * 9 ^ (7 * e) * q ^ 19 := by
    have h4_16_N : 4 ^ (16 * omega N) ≤ 3 * (3 * 10 ^ 9) ^ 5 * N ^ 6 := by
      have hsplit : 4 ^ (16 * omega N) = 4 ^ omega N * (64 ^ omega N) ^ 5 := by
        have h64 : (64 : ℕ) = 4 ^ 3 := by decide
        rw [h64, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      have h1 := pow4_omega_le_three_mul_v5b hN_pos
      have h2 := Nat.pow_le_pow_left (pow64_omega_le_three_e9_mul_v5b hN_pos) 5
      rw [mul_pow] at h2
      calc
        4 ^ (16 * omega N) = 4 ^ omega N * (64 ^ omega N) ^ 5 := hsplit
        _ ≤ (3 * N) * ((3 * 10 ^ 9) ^ 5 * N ^ 5) := Nat.mul_le_mul h1 h2
        _ = 3 * (3 * 10 ^ 9) ^ 5 * N ^ 6 := by ring
    have h4_16_v : 4 ^ (16 * omega P.v) < 9 ^ (7 * e) * q ^ 7 := by
      have h4le27 : 4 ^ 16 ≤ 27 ^ 7 := by norm_num
      have h27eq : 27 ^ omega P.v = 3 ^ (3 * omega P.v) := by
        have h33 : (27 : ℕ) = 3 ^ 3 := by decide
        rw [h33, ← pow_mul]
      calc
        4 ^ (16 * omega P.v) = (4 ^ 16) ^ omega P.v := by rw [← pow_mul]
        _ ≤ (27 ^ 7) ^ omega P.v := Nat.pow_le_pow_left h4le27 _
        _ = (27 ^ omega P.v) ^ 7 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = (3 ^ (3 * omega P.v)) ^ 7 := by rw [h27eq]
        _ < (9 ^ e * q) ^ 7 := Nat.pow_lt_pow_left h3pow' (by decide : 7 ≠ 0)
        _ = 9 ^ (7 * e) * q ^ 7 := by rw [mul_pow, ← pow_mul, mul_comm e 7]
    have hcoef : 4 ^ 16 * (3 * (3 * 10 ^ 9) ^ 5) ≤ 10 ^ 58 := by
      have h1 : 4 ^ 16 ≤ 10 ^ 10 := by norm_num
      have h2 : 3 * 3 ^ 5 ≤ 10 ^ 3 := by norm_num
      have h3 : (3 * 10 ^ 9) ^ 5 = 3 ^ 5 * 10 ^ 45 := by rw [mul_pow, ← pow_mul]
      calc
        4 ^ 16 * (3 * (3 * 10 ^ 9) ^ 5) = 4 ^ 16 * (3 * 3 ^ 5) * 10 ^ 45 := by rw [h3]; ring
        _ ≤ 10 ^ 10 * 10 ^ 3 * 10 ^ 45 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
        _ = 10 ^ 58 := by rw [← pow_add, ← pow_add]
    have hN6_le : N ^ 6 ≤ q ^ 12 := by
      calc
        N ^ 6 ≤ (q ^ 2) ^ 6 := Nat.pow_le_pow_left (le_of_lt hN_lt_q2) 6
        _ = q ^ 12 := by rw [← pow_mul]
    have hpos_left : 0 < 4 ^ 16 * (3 * (3 * 10 ^ 9) ^ 5 * N ^ 6) := by positivity
    calc
      4 ^ (16 * W) ≤ 4 ^ (16 * (1 + omega N + omega P.v)) :=
        Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.mul_le_mul_left 16 hW_ub')
      _ = 4 ^ 16 * 4 ^ (16 * omega N) * 4 ^ (16 * omega P.v) := by
          rw [mul_add, mul_add, mul_one, pow_add, pow_add]
      _ ≤ 4 ^ 16 * (3 * (3 * 10 ^ 9) ^ 5 * N ^ 6) * 4 ^ (16 * omega P.v) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4_16_N)
      _ < 4 ^ 16 * (3 * (3 * 10 ^ 9) ^ 5 * N ^ 6) * (9 ^ (7 * e) * q ^ 7) :=
          Nat.mul_lt_mul_of_pos_left h4_16_v hpos_left
      _ = (4 ^ 16 * (3 * (3 * 10 ^ 9) ^ 5)) * 9 ^ (7 * e) * (N ^ 6 * q ^ 7) := by ring
      _ ≤ 10 ^ 58 * 9 ^ (7 * e) * (q ^ 12 * q ^ 7) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoef) (Nat.mul_le_mul_right _ hN6_le)
      _ = 10 ^ 58 * 9 ^ (7 * e) * q ^ 19 := by rw [← pow_add]
  have h14 := hfree (1 / 4) (by norm_num)
  have hinv4 : (1 / 4 : ℝ) ^ (-(W : ℤ)) = (4 : ℝ) ^ W := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
  have h54 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
  rw [hinv4, h54] at h14
  have hpow16 := pow_lt_pow_left₀ h14 (by positivity) (by decide : 16 ≠ 0)
  have hLHS16 : ((q : ℝ) ^ (2 * e + 1)) ^ 16 = (q : ℝ) ^ (32 * e + 16) := by
    rw [← pow_mul]; congr 1; ring
  have hrpow16 :
      (((q ^ (e + 3) : ℕ) : ℝ) ^ (5 / 4 : ℝ)) ^ (16 : ℕ) = (q : ℝ) ^ (20 * e + 60) := by
    rw [← Real.rpow_natCast (((q ^ (e + 3) : ℕ) : ℝ) ^ (5 / 4 : ℝ)) 16,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have h20 : (5 / 4 : ℝ) * (16 : ℕ) = (20 : ℕ) := by norm_num
    rw [h20, Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
    congr 1; ring
  have h4W_r : ((4 : ℝ) ^ W) ^ 16 = ((4 ^ (16 * W) : ℕ) : ℝ) := by
    rw [← pow_mul, mul_comm W 16]; push_cast; rfl
  rw [hLHS16, mul_pow, mul_pow, hrpow16, h4W_r] at hpow16
  have h4W_r_lt : ((4 ^ (16 * W) : ℕ) : ℝ) < (10 : ℝ) ^ 58 * (9 : ℝ) ^ (7 * e) * (q : ℝ) ^ 19 := by
    have hcast : ((4 ^ (16 * W) : ℕ) : ℝ) < ((10 ^ 58 * 9 ^ (7 * e) * q ^ 19 : ℕ) : ℝ) := by
      exact_mod_cast h4W_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have h9_le_q : (9 : ℝ) ^ (7 * e) ≤ (10 : ℝ) ^ 54 * (q : ℝ) ^ (8 * e - 63) := by
    have h97 : 9 ^ 7 ≤ 7 ^ 8 := by norm_num
    have h7_63 : 7 ^ 63 ≤ 10 ^ 54 := by
      have h77 : 7 ^ 7 ≤ 10 ^ 6 := by norm_num
      calc
        7 ^ 63 = (7 ^ 7) ^ 9 := by rw [← pow_mul]
        _ ≤ (10 ^ 6) ^ 9 := Nat.pow_le_pow_left h77 9
        _ = 10 ^ 54 := by rw [← pow_mul]
    have hnat : 9 ^ (7 * e) ≤ 10 ^ 54 * q ^ (8 * e - 63) := by
      have hsplit : 8 * e = 63 + (8 * e - 63) := by omega
      calc
        9 ^ (7 * e) = (9 ^ 7) ^ e := by rw [← pow_mul]
        _ ≤ (7 ^ 8) ^ e := Nat.pow_le_pow_left h97 e
        _ = 7 ^ (8 * e) := by rw [← pow_mul]
        _ = 7 ^ 63 * 7 ^ (8 * e - 63) := by conv_lhs => rw [hsplit]; rw [pow_add]
        _ ≤ 10 ^ 54 * q ^ (8 * e - 63) := Nat.mul_le_mul h7_63 (Nat.pow_le_pow_left hq'7 _)
    have hcast : ((9 ^ (7 * e) : ℕ) : ℝ) ≤ ((10 ^ 54 * q ^ (8 * e - 63) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hq4e_lt : (q : ℝ) ^ (4 * e) < (10 : ℝ) ^ 148 * (max C 1) ^ 16 := by
    have hsplit_lhs :
        (q : ℝ) ^ (32 * e + 16) =
          (q : ℝ) ^ (4 * e) * ((q : ℝ) ^ (8 * e - 63) * (q : ℝ) ^ (20 * e + 79)) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hcomb :
        (q : ℝ) ^ (4 * e) * ((q : ℝ) ^ (8 * e - 63) * (q : ℝ) ^ (20 * e + 79)) <
          ((10 : ℝ) ^ 112 * C ^ 16) * ((q : ℝ) ^ (8 * e - 63) * (q : ℝ) ^ (20 * e + 79)) := by
      have hq19_20 : (q : ℝ) ^ 19 * (q : ℝ) ^ (20 * e + 60) = (q : ℝ) ^ (20 * e + 79) := by
        rw [← pow_add]; congr 1; omega
      have h10_112 : (10 : ℝ) ^ 58 * (10 : ℝ) ^ 54 = (10 : ℝ) ^ 112 := by rw [← pow_add]
      calc
        (q : ℝ) ^ (4 * e) * ((q : ℝ) ^ (8 * e - 63) * (q : ℝ) ^ (20 * e + 79))
          = (q : ℝ) ^ (32 * e + 16) := hsplit_lhs.symm
        _ < C ^ 16 * ((4 ^ (16 * W) : ℕ) : ℝ) * (q : ℝ) ^ (20 * e + 60) := hpow16
        _ < C ^ 16 * ((10 : ℝ) ^ 58 * (9 : ℝ) ^ (7 * e) * (q : ℝ) ^ 19) * (q : ℝ) ^ (20 * e + 60) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4W_r_lt (pow_pos hC 16)) (by positivity)
        _ = (10 : ℝ) ^ 58 * C ^ 16 * (9 : ℝ) ^ (7 * e) * ((q : ℝ) ^ 19 * (q : ℝ) ^ (20 * e + 60)) := by
            ring
        _ = (10 : ℝ) ^ 58 * C ^ 16 * (9 : ℝ) ^ (7 * e) * (q : ℝ) ^ (20 * e + 79) := by rw [hq19_20]
        _ ≤ (10 : ℝ) ^ 58 * C ^ 16 * ((10 : ℝ) ^ 54 * (q : ℝ) ^ (8 * e - 63)) *
              (q : ℝ) ^ (20 * e + 79) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h9_le_q (by positivity)) (by positivity)
        _ = ((10 : ℝ) ^ 58 * (10 : ℝ) ^ 54 * C ^ 16) *
              ((q : ℝ) ^ (8 * e - 63) * (q : ℝ) ^ (20 * e + 79)) := by ring
        _ = ((10 : ℝ) ^ 112 * C ^ 16) * ((q : ℝ) ^ (8 * e - 63) * (q : ℝ) ^ (20 * e + 79)) := by
            rw [h10_112]
    have hq4e_112 : (q : ℝ) ^ (4 * e) < (10 : ℝ) ^ 112 * C ^ 16 :=
      lt_of_mul_lt_mul_right hcomb (by positivity)
    have h112_le : (10 : ℝ) ^ 112 ≤ (10 : ℝ) ^ 148 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide)
    have hC16_le : C ^ 16 ≤ (max C 1) ^ 16 :=
      pow_le_pow_left₀ hC.le (le_max_left C 1) 16
    exact lt_of_lt_of_le hq4e_112 (mul_le_mul h112_le hC16_le (by positivity) (by positivity))
  have hq2e_lt : (q : ℝ) ^ (2 * e) < (10 : ℝ) ^ 74 * (max C 1) ^ 8 := by
    have hsq : ((q : ℝ) ^ (2 * e)) ^ 2 < ((10 : ℝ) ^ 74 * (max C 1) ^ 8) ^ 2 := by
      have hL : ((q : ℝ) ^ (2 * e)) ^ 2 = (q : ℝ) ^ (4 * e) := by rw [← pow_mul]; congr 1; ring
      have hR : ((10 : ℝ) ^ 74 * (max C 1) ^ 8) ^ 2 = (10 : ℝ) ^ 148 * (max C 1) ^ 16 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      rwa [hL, hR]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hn_lt_nat : n < (q ^ (2 * e)) ^ 3 :=
    narrow_band_n_lt_q_pow_six_e_v5b P hα1 hq_prime hq'7 (by omega) hs1 hu_eq hp'_eq h2v2'
  have hn_lt_r : (n : ℝ) < ((q : ℝ) ^ (2 * e)) ^ 3 := by
    have hcast : (n : ℝ) < (((q ^ (2 * e)) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hn_lt_nat
    simpa only [Nat.cast_pow] using hcast
  have hcube := pow_lt_pow_left₀ hq2e_lt (by positivity) (by decide : 3 ≠ 0)
  have hRHS3 : ((10 : ℝ) ^ 74 * (max C 1) ^ 8) ^ 3 = (10 : ℝ) ^ 222 * (max C 1) ^ 24 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [hRHS3] at hcube
  exact lt_trans hn_lt_r hcube

private theorem sublist_append_singleton_v5b {α : Type*} {S A : List α} {x : α}
    (h : S.Sublist (A ++ [x])) :
    S.Sublist A ∨ ∃ S₁ : List α, S = S₁ ++ [x] ∧ S₁.Sublist A := by
  have hrev := h.reverse
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
  generalize hrev_eq : S.reverse = l at hrev
  cases hrev with
  | cons _ hsub =>
    left
    have h1 := hsub.reverse
    rw [← hrev_eq, List.reverse_reverse, List.reverse_reverse] at h1
    exact h1
  | cons_cons _ hsub =>
    rename_i l₁
    right
    refine ⟨l₁.reverse, ?_, ?_⟩
    · have h1 := congrArg List.reverse hrev_eq
      simpa only [List.reverse_reverse, List.reverse_cons] using h1
    · have h1 := hsub.reverse
      rwa [List.reverse_reverse] at h1

private theorem sublist_sum_le_of_nonneg_v5b {S A : List ℤ} (hsub : S.Sublist A)
    (hnn : ∀ x ∈ A, 0 ≤ x) : S.sum ≤ A.sum := by
  induction hsub with
  | slnil => exact le_refl 0
  | cons a _ ih =>
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have hle := ih fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons]
    linarith
  | cons_cons a _ ih =>
    have hle := ih fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons]
    linarith

private theorem sublist_sum_lt_of_pos_v5b {S A : List ℤ} (hsub : S.Sublist A)
    (hpos : ∀ x ∈ A, 0 < x) (hlt : S.length < A.length) : S.sum < A.sum := by
  induction hsub with
  | slnil => simp only [List.length_nil] at hlt; omega
  | cons a hsub' _ =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have hle := sublist_sum_le_of_nonneg_v5b hsub'
      fun x hx ↦ le_of_lt (hpos x (List.mem_cons_of_mem a hx))
    simp only [List.sum_cons]
    linarith
  | cons_cons a _ ih =>
    simp only [List.length_cons, List.sum_cons] at hlt ⊢
    have hlt' := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)) (by omega)
    linarith

private theorem list_sum_pos_of_pos_v5b {S : List ℤ} (hne : S ≠ [])
    (hpos : ∀ x ∈ S, 0 < x) : 0 < S.sum := by
  cases S with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have ht : 0 ≤ t.sum := by
      have hle := sublist_sum_le_of_nonneg_v5b (List.nil_sublist t)
        fun x hx ↦ le_of_lt (hpos x (List.mem_cons_of_mem a hx))
      simpa only [List.sum_nil] using hle
    simp only [List.sum_cons]
    linarith

private theorem dris_narrow_band_four_term_alone_v5b (K4 : ℝ → ℝ)
    (hABC4 : FourTermABCConjectureStmt K4)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    (n : ℝ) < K4 (1 / 22) ^ 96 := by
  obtain ⟨hs1, hvu, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q, hq_mem, hq7, he8, _, _, hu_eq, _, hp_eq, h2v2,
    _, _, _, _, _⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_prime.one_le
  set a : ℕ := q - 2
  set b : ℕ := q ^ (2 * e + 1)
  set c : ℕ := 2 * (q - 1) * P.v ^ 2
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := pow_pos hq_prime.pos (2 * e + 1)
  have hv_pos : 0 < P.v := by
    rcases Nat.eq_zero_or_pos P.v with hv0 | hv
    · rw [hv0] at h2v2
      omega
    · exact hv
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hv_pos)
  have hsum : a + b = c := by
    have hgeom : 1 + (q - 1) * P.p = q ^ (2 * e + 1) := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
      rwa [← hp_eq] at h
    have hq21 : (q - 2) + 1 = q - 1 := by omega
    calc
      a + b = (q - 2) + (1 + (q - 1) * P.p) := by dsimp only [a, b]; rw [← hgeom]
      _ = ((q - 2) + 1) + (q - 1) * P.p := by ring
      _ = (q - 1) + (q - 1) * P.p := by rw [hq21]
      _ = (q - 1) * (P.p + 1) := by ring
      _ = (q - 1) * (2 * P.v ^ 2) := by rw [h2v2]
      _ = c := by dsimp only [c]; ring
  have hcop : Nat.Coprime a b := by
    refine Nat.Coprime.pow_right (2 * e + 1) ?_
    refine (hq_prime.coprime_iff_not_dvd.mpr fun hq_dvd ↦ ?_).symm
    have hle := Nat.le_of_dvd ha_pos hq_dvd
    omega
  have hrad_qe3 : radical (a * b * c) < q ^ (e + 3) := by
    have h2_dvd_q1 : 2 ∣ q - 1 := by
      have hq_odd := hq_prime.odd_of_ne_two (by omega)
      have := Nat.odd_iff.mp hq_odd
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hprod_pos : 0 < (q - 2) * q * (q - 1) * P.v :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq_prime.pos) (by omega)) P.hv_pos
    have hrad_le : radical (a * b * c) ≤ (q - 2) * q * (q - 1) * P.v := by
      refine radical_le_of_primeFactors_dvd hprod_pos fun r hr ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      rcases hrp.dvd_mul.mp hrd with hab | hc
      · rcases hrp.dvd_mul.mp hab with ha' | hb'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha' q) (q - 1)) P.v
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (hrp.dvd_of_dvd_pow hb') (q - 2)) (q - 1)) P.v
      · rcases hrp.dvd_mul.mp hc with h2q1 | hv2
        · rcases hrp.dvd_mul.mp h2q1 with hr2 | hq1
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_q1) _) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1 _) P.v
        · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hv2) _
    have hlt_q3 : (q - 2) * q * (q - 1) < q ^ 3 := by
      have h1 : (q - 2) * (q - 1) < q * q := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      calc
        (q - 2) * q * (q - 1) = q * ((q - 2) * (q - 1)) := by ring
        _ < q * (q * q) := Nat.mul_lt_mul_of_pos_left h1 hq_prime.pos
        _ = q ^ 3 := by ring
    have hv_lt_qe : P.v < q ^ e := by rw [← hu_eq]; exact hvu
    calc
      radical (a * b * c) ≤ (q - 2) * q * (q - 1) * P.v := hrad_le
      _ < q ^ 3 * q ^ e := Nat.mul_lt_mul_of_lt_of_lt hlt_q3 hv_lt_qe
      _ = q ^ (e + 3) := by rw [← pow_add, add_comm]
  obtain ⟨hK4_pos, hNT4⟩ := hABC4 (1 / 22) (by norm_num)
  set t₁ : ℕ := a ^ 2
  set t₂ : ℕ := 2 * a * b
  set t₃ : ℕ := b ^ 2
  set t₄ : ℕ := c ^ 2
  have ht1_pos : 0 < t₁ := pow_pos ha_pos 2
  have ht2_pos : 0 < t₂ := Nat.mul_pos (Nat.mul_pos (by decide) ha_pos) hb_pos
  have ht3_pos : 0 < t₃ := pow_pos hb_pos 2
  have ht4_pos : 0 < t₄ := pow_pos hc_pos 2
  have ht_sum : t₁ + t₂ + t₃ = t₄ := by
    dsimp only [t₁, t₂, t₃, t₄]
    rw [← hsum]
    ring
  let A : List ℤ := [(t₁ : ℤ), (t₂ : ℤ), (t₃ : ℤ)]
  let L : List ℤ := [(t₁ : ℤ), (t₂ : ℤ), (t₃ : ℤ), -(t₄ : ℤ)]
  have hL_eq : L = A ++ [-A.sum] := by
    dsimp only [L, A]
    simp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero]
    have hsum_z : (t₁ : ℤ) + ((t₂ : ℤ) + (t₃ : ℤ)) = (t₄ : ℤ) := by
      have h : t₁ + (t₂ + t₃) = t₄ := by omega
      exact_mod_cast h
    rw [hsum_z]
  have hgcd : L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 := by
    dsimp only [L]
    simp only [List.foldr_cons, List.foldr_nil, Int.natAbs_natCast, Int.natAbs_neg, Nat.gcd_zero_right]
    set g : ℕ := Nat.gcd t₁ (Nat.gcd t₂ (Nat.gcd t₃ t₄))
    have hg1 : g ∣ t₁ := Nat.gcd_dvd_left _ _
    have hg3 : g ∣ t₃ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hcop_sq : Nat.Coprime t₁ t₃ := (hcop.pow_left 2).pow_right 2
    exact Nat.eq_one_of_dvd_one (by rw [← hcop_sq.gcd_eq_one]; exact Nat.dvd_gcd hg1 hg3)
  have hnosub : ∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0 := by
    rw [hL_eq]
    intro S hsub hne hlen
    have hA_pos : ∀ x ∈ A, 0 < x := by
      intro x hx
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    rcases sublist_append_singleton_v5b hsub with hSA | ⟨S₁, rfl, hS₁A⟩
    · have hSpos : 0 < S.sum := list_sum_pos_of_pos_v5b hne fun x hx ↦ hA_pos x (hSA.subset hx)
      omega
    · simp only [List.length_append, List.length_singleton] at hlen
      have hS₁lt : S₁.sum < A.sum := sublist_sum_lt_of_pos_v5b hS₁A hA_pos (by omega)
      rw [List.sum_append, List.sum_singleton]
      omega
  have hbound4 := hNT4 L rfl (by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega) hgcd (by
    dsimp only [L]; simp only [List.sum_cons, List.sum_nil, add_zero]; omega) hnosub (t₃ : ℤ)
    (by simp only [L, List.mem_cons, true_or, or_true])
  have hrad_L_le : radical (L.map Int.natAbs).prod ≤ radical (a * b * c) := by
    have hprod_eq : (L.map Int.natAbs).prod = 2 * a ^ 3 * b ^ 3 * c ^ 2 := by
      dsimp only [L, t₁, t₂, t₃, t₄]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Int.natAbs_natCast, Int.natAbs_neg, mul_one]
      ring
    have habc_ne0 : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha_pos.ne' hb_pos.ne') hc_pos.ne'
    have hsub_pf : (L.map Int.natAbs).prod.primeFactors ⊆ (a * b * c).primeFactors := by
      intro r hr
      rw [hprod_eq] at hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      have hr_abc : r ∣ a * b * c := by
        rcases hrp.dvd_mul.mp hrd with hleft | hc2
        · rcases hrp.dvd_mul.mp hleft with hleft2 | hb3
          · rcases hrp.dvd_mul.mp hleft2 with hr2 | ha3
            · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 (q - 1)) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow ha3) b) c
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hb3) a) c
        · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hc2) _
      exact Nat.mem_primeFactors.mpr ⟨hrp, hr_abc, habc_ne0⟩
    unfold radical
    exact Finset.prod_le_prod_of_subset_of_one_le hsub_pf
      fun r hr _ ↦ (Nat.prime_of_mem_primeFactors hr).one_le
  have ht3_eq : t₃ = q ^ (4 * e + 2) := by
    dsimp only [t₃, b]; rw [← pow_mul]; congr 1; ring
  have habc4_q : (q : ℝ) ^ (4 * e + 2) < K4 (1 / 22) * ((q : ℝ) ^ (e + 3)) ^ (67 / 22 : ℝ) := by
    have h67 : (3 : ℝ) + (1 / 22 : ℝ) = 67 / 22 := by norm_num
    rw [Int.natAbs_natCast, ht3_eq, h67] at hbound4
    have hrad_r : (radical (L.map Int.natAbs).prod : ℝ) ≤ (q : ℝ) ^ (e + 3) := by
      have hcast : ((radical (L.map Int.natAbs).prod : ℕ) : ℝ) ≤ ((q ^ (e + 3) : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt (lt_of_le_of_lt hrad_L_le hrad_qe3)
      simpa only [Nat.cast_pow] using hcast
    have hrpow_le := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num : (0 : ℝ) ≤ 67 / 22)
    have hq_cast : (q : ℝ) ^ (4 * e + 2) = ((q ^ (4 * e + 2) : ℕ) : ℝ) := by push_cast; rfl
    rw [hq_cast]
    exact lt_of_lt_of_le hbound4 (mul_le_mul_of_nonneg_left hrpow_le hK4_pos.le)
  have hexp4_le :
      ((2 * e : ℕ) : ℝ) * (1 / 32 : ℝ) + ((e + 3 : ℕ) : ℝ) * (67 / 22 : ℝ) ≤
        ((4 * e + 2 : ℕ) : ℝ) := by
    have he_r : (8 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he8
    push_cast
    linarith
  have hsplit4 :
      ((q : ℝ) ^ (2 * e)) ^ (1 / 32 : ℝ) * ((q : ℝ) ^ (e + 3)) ^ (67 / 22 : ℝ) ≤
        (q : ℝ) ^ (4 * e + 2) := by
    rw [← Real.rpow_natCast (q : ℝ) (2 * e), ← Real.rpow_mul hq_pos_r.le,
      ← Real.rpow_natCast (q : ℝ) (e + 3), ← Real.rpow_mul hq_pos_r.le,
      ← Real.rpow_add hq_pos_r, ← Real.rpow_natCast (q : ℝ) (4 * e + 2)]
    exact Real.rpow_le_rpow_of_exponent_le hq_ge1_r hexp4_le
  have hq32_lt : ((q : ℝ) ^ (2 * e)) ^ (1 / 32 : ℝ) < K4 (1 / 22) :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hsplit4 habc4_q) (by positivity)
  have hq4 : (q : ℝ) ^ (2 * e) < K4 (1 / 22) ^ 32 := by
    have hraise := pow_lt_pow_left₀ hq32_lt (by positivity) (by decide : 32 ≠ 0)
    have hLHS : (((q : ℝ) ^ (2 * e)) ^ (1 / 32 : ℝ)) ^ (32 : ℕ) = (q : ℝ) ^ (2 * e) := by
      rw [← Real.rpow_natCast (((q : ℝ) ^ (2 * e)) ^ (1 / 32 : ℝ)) 32,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (2 * e))]
      have h1 : (1 / 32 : ℝ) * (32 : ℕ) = 1 := by norm_num
      rw [h1, Real.rpow_one]
    rwa [hLHS] at hraise
  have hn_lt_nat : n < (q ^ (2 * e)) ^ 3 :=
    narrow_band_n_lt_q_pow_six_e_v5b P hα1 hq_prime hq7 (by omega) hs1 hu_eq hp_eq h2v2
  have hn_lt_r : (n : ℝ) < ((q : ℝ) ^ (2 * e)) ^ 3 := by
    have hcast : (n : ℝ) < (((q ^ (2 * e)) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hn_lt_nat
    simpa only [Nat.cast_pow] using hcast
  have hcube := pow_lt_pow_left₀ hq4 (by positivity) (by decide : 3 ≠ 0)
  have h96 : (K4 (1 / 22) ^ 32) ^ 3 = K4 (1 / 22) ^ 96 := by rw [← pow_mul]
  rw [h96] at hcube
  exact lt_trans hn_lt_r hcube

/-- Crushed Ochem–Rao (`10 ^ 1500` and updated `10 ^ 2200`) elimination of the Dris narrow band:
raises the Baker threshold from `C ≤ 10 ^ 23` to `C ≤ 10 ^ 53` (at `10 ^ 1500`) and `C ≤ 10 ^ 82`
(at `10 ^ 2200`), alongside `K (2 / 11) ≤ 10 ^ 183` and `K4 (1 / 22) ≤ 10 ^ 22`. -/
theorem dris_narrow_band_impossible_of_ochem_rao_crushed :
    (OchemRaoLowerBoundStmt →
      (∃ C : ℝ, 0 < C ∧ C ≤ (10 : ℝ) ^ 53 ∧
        ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      GoalAlphaOneDrisNarrowBandImpossibleStmt) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      ((∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K ∧ K (2 / 11) ≤ (10 : ℝ) ^ 183) ∨
       (∃ K4 : ℝ → ℝ, FourTermABCConjectureStmt K4 ∧ K4 (1 / 22) ≤ (10 : ℝ) ^ 22) ∨
       (∃ C : ℝ, 0 < C ∧ C ≤ (10 : ℝ) ^ 82 ∧
         ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
           (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))) →
      GoalAlphaOneDrisNarrowBandImpossibleStmt) := by
  constructor
  · rintro hOR ⟨C, hC_pos, hC_le, hBaker⟩ n hodd hperf P hα1 _ hu_lt
    have hm_lt : P.m < P.p := (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu_lt
    have hn_gt : (10 : ℝ) ^ 1500 < (n : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr (hOR n hodd hperf).1
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have hn_lt := dris_narrow_band_baker_crushed_bounds C hC_pos hBaker n hodd hperf P hα1 hm_lt
    have hmax_le : max C 1 ≤ (10 : ℝ) ^ 53 :=
      max_le hC_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
    have hle : (10 : ℝ) ^ 222 * (max C 1) ^ 24 ≤ (10 : ℝ) ^ 1500 := by
      have hpow24 : (max C 1) ^ 24 ≤ (10 : ℝ) ^ 1272 := by
        calc
          (max C 1) ^ 24 ≤ ((10 : ℝ) ^ 53) ^ 24 :=
            pow_le_pow_left₀ (le_trans zero_le_one (le_max_right C 1)) hmax_le 24
          _ = (10 : ℝ) ^ (53 * 24) := by rw [← pow_mul]
          _ = (10 : ℝ) ^ 1272 := by norm_num
      calc
        (10 : ℝ) ^ 222 * (max C 1) ^ 24 ≤ (10 : ℝ) ^ 222 * (10 : ℝ) ^ 1272 :=
          mul_le_mul_of_nonneg_left hpow24 (by positivity)
        _ = (10 : ℝ) ^ 1494 := by rw [← pow_add]
        _ ≤ (10 : ℝ) ^ 1500 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide)
    exact not_lt_of_ge hle (lt_trans hn_gt hn_lt)
  · intro hORUpd hCond n hodd hperf P hα1 _ hu_lt
    have hm_lt : P.m < P.p := (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu_lt
    have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr (hORUpd n hodd hperf).1
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    rcases hCond with ⟨K, hABC, hK_le⟩ | ⟨K4, hABC4, hK4_le⟩ | ⟨C, hC_pos, hC_le, hBaker⟩
    · have hK_pos : 0 < K (2 / 11) := (hABC (2 / 11) (by norm_num)).1
      obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
        dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt
      have hle : K (2 / 11) ^ 12 ≤ (10 : ℝ) ^ 2200 := by
        calc
          K (2 / 11) ^ 12 ≤ ((10 : ℝ) ^ 183) ^ 12 := pow_le_pow_left₀ hK_pos.le hK_le 12
          _ = (10 : ℝ) ^ (183 * 12) := by rw [← pow_mul]
          _ = (10 : ℝ) ^ 2196 := by norm_num
          _ ≤ (10 : ℝ) ^ 2200 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide)
      exact not_lt_of_ge hle (lt_trans hn_gt hn_lt)
    · have hK4_pos : 0 < K4 (1 / 22) := (hABC4 (1 / 22) (by norm_num)).1
      have hn_lt := dris_narrow_band_four_term_alone_v5b K4 hABC4 n hodd hperf P hα1 hm_lt
      have hle : K4 (1 / 22) ^ 96 ≤ (10 : ℝ) ^ 2200 := by
        calc
          K4 (1 / 22) ^ 96 ≤ ((10 : ℝ) ^ 22) ^ 96 := pow_le_pow_left₀ hK4_pos.le hK4_le 96
          _ = (10 : ℝ) ^ (22 * 96) := by rw [← pow_mul]
          _ = (10 : ℝ) ^ 2112 := by norm_num
          _ ≤ (10 : ℝ) ^ 2200 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide)
      exact not_lt_of_ge hle (lt_trans hn_gt hn_lt)
    · have hn_lt := dris_narrow_band_baker_crushed_bounds C hC_pos hBaker n hodd hperf P hα1 hm_lt
      have hmax_le : max C 1 ≤ (10 : ℝ) ^ 82 :=
        max_le hC_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
      have hle : (10 : ℝ) ^ 222 * (max C 1) ^ 24 ≤ (10 : ℝ) ^ 2200 := by
        have hpow24 : (max C 1) ^ 24 ≤ (10 : ℝ) ^ 1968 := by
          calc
            (max C 1) ^ 24 ≤ ((10 : ℝ) ^ 82) ^ 24 :=
              pow_le_pow_left₀ (le_trans zero_le_one (le_max_right C 1)) hmax_le 24
            _ = (10 : ℝ) ^ (82 * 24) := by rw [← pow_mul]
            _ = (10 : ℝ) ^ 1968 := by norm_num
        calc
          (10 : ℝ) ^ 222 * (max C 1) ^ 24 ≤ (10 : ℝ) ^ 222 * (10 : ℝ) ^ 1968 :=
            mul_le_mul_of_nonneg_left hpow24 (by positivity)
          _ = (10 : ℝ) ^ 2190 := by rw [← pow_add]
          _ ≤ (10 : ℝ) ^ 2200 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide)
      exact not_lt_of_ge hle (lt_trans hn_gt hn_lt)

end Strategy.Proofs
