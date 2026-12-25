module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.RestrainedBigOmega
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Primorial
import Strategy.Proofs.GrunAndMinFac
import Strategy.Proofs.OmegaSixComplete
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.RadicalRegimeWorldRecord49_82
import Strategy.Proofs.SuperNortonPastenCoupling
import Strategy.Proofs.TierCThreeFourthsHighOmegaAndPinch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Mertens 1 & 2, Mertens mod 3 (`χ₃`), Universal Quadratic Norton (`P₀ = 0`),
Quartic `3 ∤ n` Dichotomy, and Exponential Exact Tier C Euler Pinch

100% unconditional, pure-Mathlib (zero `MeasureTheory`, zero PNT, zero `ℂ`, zero `sorry`, zero `instance`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped Nat sigma

/-! ### Block 1 — Stirling Factorial, Prime-Power Tail, and Mertens 1 -/

private theorem Icc_insert_right_mn {a b : ℕ} (h : a ≤ b + 1) : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private theorem sum_Icc_split_mn (f : ℕ → ℝ) {a b c : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ c) : ∑ x ∈ Finset.Icc a c, f x = (∑ x ∈ Finset.Icc a b, f x) + ∑ x ∈ Finset.Icc (b + 1) c, f x := by
  rw [show Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c from by ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega, Finset.sum_union (Finset.disjoint_left.mpr fun x h1' h2' ↦ by have := (Finset.mem_Icc.mp h1').2; have := (Finset.mem_Icc.mp h2').1; omega)]
private theorem sum_Icc_sub_succ_mn (a N : ℕ) (f : ℕ → ℝ) (h : a ≤ N) : ∑ k ∈ Finset.Icc a N, (f (k - 1) - f k) = f (a - 1) - f N := by
  induction N, h using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton]
  | succ m hm ih => rw [Icc_insert_right_mn (by omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]; ring
private theorem sum_by_parts_Icc_mn (A f : ℕ → ℝ) {a N : ℕ} (haN : a ≤ N) : ∑ k ∈ Finset.Icc a N, (A k - A (k - 1)) * f k = A N * f N - A (a - 1) * f a + ∑ k ∈ Finset.Ico a N, A k * (f k - f (k + 1)) := by
  induction N, haN using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]; ring
  | succ m hm ih => rw [Icc_insert_right_mn (by omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel, Finset.sum_Ico_succ_top hm]; ring
private theorem sum_inv_eq_diff_div_log_mn (P : ℕ → Prop) [DecidablePred P] {a N : ℕ} (ha : 2 ≤ a) :
    ∑ p ∈ (Finset.Icc a N).filter P, (1 : ℝ) / (p : ℝ) = ∑ k ∈ Finset.Icc a N, ((∑ p ∈ (Finset.Icc 2 k).filter P, Real.log (p : ℝ) / (p : ℝ)) - (∑ p ∈ (Finset.Icc 2 (k - 1)).filter P, Real.log (p : ℝ) / (p : ℝ))) / Real.log (k : ℝ) := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 ≤ k := le_trans ha (Finset.mem_Icc.mp hk).1; have hlog_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < k by omega))).ne'
  rw [show Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) from by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.filter_insert]
  split_ifs; · rw [Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega), add_sub_cancel_right]; field_simp
  · rw [sub_self, zero_div]
private theorem log_sub_le_mn {c u : ℝ} (hc : 0 < c) (hcu : 0 < c - u) : Real.log (c - u) ≤ Real.log c - u / c := by
  have h := Real.log_le_sub_one_of_pos (div_pos hcu hc); rw [Real.log_div hcu.ne' hc.ne'] at h; have : (c - u) / c - 1 = -(u / c) := (by field_simp; ring); linarith

/-- Elementary integral-free Stirling bounds on `log (N !)` for all `1 ≤ N`. -/
theorem log_factorial_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 ≤ Real.log ((N ! : ℕ) : ℝ) ∧
    Real.log ((N ! : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) - (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub, neg_add_cancel, Nat.factorial_one, le_refl, true_and]; have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by positivity); rw [one_div, Real.log_inv] at h; norm_num; linarith
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := (by exact_mod_cast (show 0 < k by omega))
    have hfact : Real.log (((k + 1)! : ℕ) : ℝ) = Real.log ((k : ℝ) + 1) + Real.log ((k ! : ℕ) : ℝ) := (by rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by exact_mod_cast Nat.succ_ne_zero k) (by exact_mod_cast Nat.factorial_ne_zero k), Nat.cast_add, Nat.cast_one])
    have hlo : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := (by have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1) hk_pos); rw [Real.log_div (by linarith) hk_pos.ne'] at h; have : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := (by field_simp; ring); linarith [mul_le_mul_of_nonneg_left h hk_pos.le])
    have hhi : 1 ≤ ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := (by have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1) (by linarith : (0 : ℝ) < (k : ℝ) + 2)); rw [Real.log_div (by linarith) (by linarith)] at h; have : ((k : ℝ) + 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2) - 1) = -1 := (by field_simp; ring); linarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ (k : ℝ) + 2)])
    push_cast; rw [hfact, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private theorem log_le_sqrt_pred_mn {k : ℕ} (hk : 2 ≤ k) : Real.log (k : ℝ) ≤ Real.sqrt ((k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (k : ℝ) / 2 by positivity); rw [Real.log_div (Real.sqrt_pos.mpr (by linarith)).ne' (by norm_num)] at h1
  have hlog : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := (by rw [Real.log_sqrt (by linarith)]; ring); have hsq1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) - 1) := le_trans (by rw [Real.sqrt_one]) (Real.sqrt_le_sqrt (by linarith))
  have hsq : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) - 1) + 1 / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1); nlinarith⟩; linarith [Real.log_two_lt_d9]

/-- Explicit prime-power tail bound `∑_{p ≤ N} log p / (p (p - 1)) < 7 / 4`. -/
theorem sum_prime_log_div_mul_pred_lt (N : ℕ) :
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) < 7 / 4 := by
  set g : ℕ → ℝ := fun k ↦ Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
  have hle1 : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, g p ≤ g 2 + g 3 + ∑ k ∈ Finset.Icc 5 N, g k := by
    have hsub : (Finset.Icc 2 N).filter Nat.Prime ⊆ ({2, 3} : Finset ℕ) ∪ Finset.Icc 5 N := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩; rcases Finset.mem_Icc.mp hI with ⟨_, _⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      have : p ≠ 4 := fun h ↦ absurd (h ▸ hpr) (by decide); omega
    calc _ ≤ ∑ k ∈ ({2, 3} : Finset ℕ) ∪ Finset.Icc 5 N, g k := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ by
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast (show 2 ≤ k by omega)); exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
      _ = g 2 + g 3 + ∑ k ∈ Finset.Icc 5 N, g k := by rw [Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at h1; have := (Finset.mem_Icc.mp h2).1; omega), Finset.sum_pair (by decide)]
  have htail : ∑ k ∈ Finset.Icc 5 N, g k ≤ 1 := by
    by_cases h5 : 5 ≤ N
    · have hterm : ∀ k ∈ Finset.Icc 5 N, g k ≤ 2 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := fun k hk ↦ by
        have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1; have hk5r : (5 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk5)
        have hsk := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (k : ℝ)); have hsk1 := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (k : ℝ) - 1)
        have hstep1 : g k ≤ 1 / ((k : ℝ) * Real.sqrt ((k : ℝ) - 1)) := by
          dsimp only [g]; rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; have := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
          nlinarith [mul_le_mul_of_nonneg_right (log_le_sqrt_pred_mn (show 2 ≤ k by omega)) (by positivity : (0 : ℝ) ≤ (k : ℝ) * Real.sqrt ((k : ℝ) - 1))]
        have hstep2 : 1 / ((k : ℝ) * Real.sqrt ((k : ℝ) - 1)) ≤ 2 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
          rw [show 1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) = (Real.sqrt (k : ℝ) - Real.sqrt ((k : ℝ) - 1)) / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ)) by field_simp, mul_div_assoc', div_le_div_iff₀ (by positivity) (mul_pos hsk1 hsk)]
          refine le_of_mul_le_mul_right ?_ (show 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) by linarith)
          have h1 : Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) ≤ 2 * (k : ℝ) := by have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ)); nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : (k : ℝ) - 1 ≤ (k : ℝ))) hsk.le]
          calc _ = Real.sqrt ((k : ℝ) - 1) * (Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by ring
            _ ≤ Real.sqrt ((k : ℝ) - 1) * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left h1 hsk1.le
            _ = 2 * (Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k : ℝ) - 1) ^ 2) * ((k : ℝ) * Real.sqrt ((k : ℝ) - 1)) := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
            _ = _ := by ring
        rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
      calc ∑ k ∈ Finset.Icc 5 N, g k ≤ 2 * ∑ k ∈ Finset.Icc 5 N, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ = 2 * (1 / Real.sqrt ((4 : ℕ) : ℝ) - 1 / Real.sqrt (N : ℝ)) := by rw [sum_Icc_sub_succ_mn 5 N (fun j ↦ 1 / Real.sqrt (j : ℝ)) h5]
        _ ≤ 1 := by rw [show Real.sqrt ((4 : ℕ) : ℝ) = 2 from by rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ) by positivity]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  have hg2 : g 2 = Real.log 2 / 2 := (by dsimp only [g]; norm_num); have hg3 : g 3 = Real.log 3 / 6 := (by dsimp only [g]; norm_num)
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

/-- Mertens' first sum `M₁(N) = ∑_{p ≤ N} log p / p`. -/
@[expose] noncomputable def M₁ (N : ℕ) : ℝ := ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private theorem sum_log_primes_le_log4_mul_mn (N : ℕ) :
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) ≤ (N : ℝ) * Real.log 4 := by
  have hprod : Real.log ((primorial N : ℕ) : ℝ) = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [show (Finset.Icc 2 N).filter Nat.Prime = (Finset.range (N + 1)).filter Nat.Prime from by ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]; exact ⟨fun ⟨⟨_, hN⟩, hp⟩ ↦ ⟨by omega, hp⟩, fun ⟨hN, hp⟩ ↦ ⟨⟨hp.two_le, by omega⟩, hp⟩⟩]
    unfold primorial; push_cast; exact Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  rw [← hprod]; calc _ ≤ Real.log (((4 ^ N : ℕ) : ℝ)) := Real.log_le_log (by exact_mod_cast primorial_pos N) (by exact_mod_cast primorial_le_four_pow N)
    _ = (N : ℝ) * Real.log 4 := by push_cast; exact Real.log_pow 4 N

/-- Explicit integral-free Mertens' first theorem: `log N - 11/4 ≤ M₁(N) ≤ log N + 1` for `2 ≤ N`. -/
theorem mertens_first_bounds {N : ℕ} (hN : 2 ≤ N) :
    Real.log (N : ℝ) - 11 / 4 ≤ M₁ N ∧ M₁ N ≤ Real.log (N : ℝ) + 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := (by exact_mod_cast (show 0 < N by omega))
  have hlog_fact : Real.log ((N ! : ℕ) : ℝ) = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ((N !).factorization p : ℝ) * Real.log (p : ℝ) := by
    have hnat : ((N ! : ℕ) : ℝ) = ∏ p ∈ (N !).primeFactors, (p : ℝ) ^ (N !).factorization p := by
      have h1 : N ! = ∏ p ∈ (N !).primeFactors, p ^ (N !).factorization p := by simpa only [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero N)).symm
      conv_lhs => rw [h1]
      push_cast; rfl
    have hpf : (N !).primeFactors = (Finset.Icc 2 N).filter Nat.Prime := by ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]; exact ⟨fun ⟨hp, hdvd, _⟩ ↦ ⟨⟨hp.two_le, hp.dvd_factorial.mp hdvd⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hp, hp.dvd_factorial.mpr hle, Nat.factorial_ne_zero N⟩⟩
    rw [hnat, Real.log_prod fun p hp ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero), hpf]; exact Finset.sum_congr rfl fun p _ ↦ Real.log_pow (p : ℝ) ((N !).factorization p)
  have hstirl := log_factorial_bounds (show 1 ≤ N by omega)
  have hlower : Real.log (N : ℝ) - 11 / 4 ≤ M₁ N := by
    have hsum_le : Real.log ((N ! : ℕ) : ℝ) ≤ (N : ℝ) * M₁ N + (N : ℝ) * ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hlog_fact, M₁, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpr := (Finset.mem_filter.mp hp).2; have hp2 : (2 : ℝ) ≤ (p : ℝ) := (by exact_mod_cast hpr.two_le)
      have hv : ((N !).factorization p : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := (by have hcast : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le; rw [Nat.cast_sub (by have := hpr.two_le; omega), Nat.cast_one] at hcast; exact le_trans (by exact_mod_cast Nat.factorization_factorial_le_div_pred hpr N) hcast)
      have hsplit : (N : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) = (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) + (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := (by have h1 : (p : ℝ) ≠ 0 := (by linarith); have h2 : (p : ℝ) - 1 ≠ 0 := (by linarith); field_simp [h1, h2]; ring)
      linarith [mul_le_mul_of_nonneg_right hv (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (p : ℝ)))]
    exact le_of_mul_le_mul_left (by nlinarith [mul_lt_mul_of_pos_left (sum_prime_log_div_mul_pred_lt N) hN_pos]) hN_pos
  refine ⟨hlower, ?_⟩
  by_cases hN5 : 5 ≤ N
  · have hsum_ge : (N : ℝ) * M₁ N - ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log ((N ! : ℕ) : ℝ) := by
      rw [hlog_fact, M₁, Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun p hp ↦ ?_
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩; have hp_pos : (0 : ℝ) < (p : ℝ) := (by exact_mod_cast hpr.pos)
      have hlog_ge1 : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le hpr.one_lt (by simpa only [pow_one] using (Finset.mem_Icc.mp hI).2)
      have hv_ge : N / p ≤ (N !).factorization p := (by rw [Nat.factorization_factorial hpr (Nat.lt_add_one (Nat.log p N))]; simpa only [pow_one] using Finset.single_le_sum (f := fun i ↦ N / p ^ i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hlog_ge1⟩))
      have hdiv_ge : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := (by have hlt : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := (by exact_mod_cast Nat.lt_mul_div_succ N hpr.pos); rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; linarith)
      rw [show (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) = ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) by field_simp]; exact mul_le_mul_of_nonneg_right (le_trans hdiv_ge (by exact_mod_cast hv_ge)) (Real.log_nonneg (by exact_mod_cast hpr.one_le))
    have hN5r : (5 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN5)
    have hlog_ratio : (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log (N : ℝ)) ≤ 1 := (by have h := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / (N : ℝ) by positivity); rw [Real.log_div (by linarith) hN_pos.ne'] at h; have : (N : ℝ) * (((N : ℝ) + 1) / (N : ℝ) - 1) = 1 := (by field_simp; ring); linarith [mul_le_mul_of_nonneg_left h hN_pos.le])
    have hlog6 : Real.log ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) / 6 - 1 + (Real.log 2 + Real.log 3) := (by have h := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / 6 by positivity); rw [Real.log_div (by linarith) (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h; linarith)
    exact le_of_mul_le_mul_left (by nlinarith [sum_log_primes_le_log4_mul_mn N, Real.log_four_eq, Real.log_two_lt_d9, Real.log_three_lt_d9]) hN_pos
  · rcases (show N = 2 ∨ N = 3 ∨ N = 4 by omega) with rfl | rfl | rfl
    · rw [M₁, show (Finset.Icc 2 2).filter Nat.Prime = {2} from by decide, Finset.sum_singleton]; push_cast; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    · rw [M₁, show (Finset.Icc 2 3).filter Nat.Prime = {2, 3} from by decide, Finset.sum_pair (by decide)]; push_cast; linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 3 by norm_num), Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
    · rw [M₁, show (Finset.Icc 2 4).filter Nat.Prime = {2, 3} from by decide, Finset.sum_pair (by decide)]; push_cast; linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 3 by norm_num), Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 4 by norm_num), Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

/-! ### Block 2 — Integral-Free Discrete Abel Summation & Mertens 2 -/

/-- Integral-free discrete Abel summation for inverse-log weights (`3 ≤ a ≤ N`). -/
theorem abel_mertens_sum_inv_upper {A : ℕ → ℝ} {a N : ℕ} {α c₁ c₂ : ℝ} (ha : 3 ≤ a) (haN : a ≤ N) (hα : 0 ≤ α)
    (hlo : α * Real.log ((a - 1 : ℕ) : ℝ) - c₁ ≤ A (a - 1)) (hhi : ∀ k ∈ Finset.Icc a N, A k ≤ α * Real.log (k : ℝ) + c₂) :
    ∑ k ∈ Finset.Icc a N, (A k - A (k - 1)) / Real.log (k : ℝ) ≤ α * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + (c₁ + c₂ + α / ((a - 1 : ℕ) : ℝ)) / Real.log (a : ℝ) := by
  set f : ℕ → ℝ := fun k ↦ 1 / Real.log (k : ℝ)
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk ↦ Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hfa := one_div_pos.mpr (hlog_pos a (by omega)); have hfN := one_div_pos.mpr (hlog_pos N (by omega))
  rw [show ∑ k ∈ Finset.Icc a N, (A k - A (k - 1)) / Real.log (k : ℝ) = A N * f N - A (a - 1) * f a + ∑ k ∈ Finset.Ico a N, A k * (f k - f (k + 1)) from by rw [← sum_by_parts_Icc_mn A f haN]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring]
  have htele : ∑ k ∈ Finset.Ico a N, (f k - f (k + 1)) = f a - f N := by simpa only [sub_neg_eq_add, neg_add_eq_sub] using Finset.sum_Ico_sub (f := fun k ↦ -f k) haN
  have hsum_ub : ∑ k ∈ Finset.Ico a N, A k * (f k - f (k + 1)) ≤ α * ∑ k ∈ Finset.Ico a N, Real.log (k : ℝ) * (f k - f (k + 1)) + c₂ * (f a - f N) := by
    calc _ ≤ ∑ k ∈ Finset.Ico a N, (α * Real.log (k : ℝ) + c₂) * (f k - f (k + 1)) := Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hhi k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, le_of_lt (Finset.mem_Ico.mp hk).2⟩))
          (sub_nonneg.mpr (one_div_le_one_div_of_le (hlog_pos k (by have := (Finset.mem_Ico.mp hk).1; omega)) (Real.log_le_log (by exact_mod_cast (show 0 < k by have := (Finset.mem_Ico.mp hk).1; omega)) (by exact_mod_cast Nat.le_succ k))))
      _ = α * ∑ k ∈ Finset.Ico a N, Real.log (k : ℝ) * (f k - f (k + 1)) + c₂ * ∑ k ∈ Finset.Ico a N, (f k - f (k + 1)) := by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by rw [htele]
  have hlog_step : ∑ k ∈ Finset.Ico a N, Real.log (k : ℝ) * (f k - f (k + 1)) ≤ Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) := by
    calc _ ≤ ∑ k ∈ Finset.Ico a N, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) := Finset.sum_le_sum fun k hk ↦ by
            have hu := hlog_pos k (by have := (Finset.mem_Ico.mp hk).1; omega); have hv := hlog_pos (k + 1) (by have := (Finset.mem_Ico.mp hk).1; omega)
            have h1 := Real.log_le_sub_one_of_pos (div_pos hu hv); rw [Real.log_div hu.ne' hv.ne'] at h1
            have : Real.log (k : ℝ) * (f k - f (k + 1)) = 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := (by dsimp only [f]; field_simp); linarith
      _ = Real.log (Real.log (N : ℝ)) - Real.log (Real.log (a : ℝ)) := Finset.sum_Ico_sub (f := fun k ↦ Real.log (Real.log (k : ℝ))) haN
      _ = _ := (Real.log_div (hlog_pos N (by omega)).ne' (hlog_pos a (by omega)).ne').symm
  have hAN := mul_le_mul_of_nonneg_right (hhi N (Finset.mem_Icc.mpr ⟨haN, le_rfl⟩)) hfN.le; have hAa := mul_le_mul_of_nonneg_right hlo hfa.le
  have hAN_eq : (α * Real.log (N : ℝ) + c₂) * f N = α + c₂ * f N := (by dsimp only [f]; have := (hlog_pos N (by omega)).ne'; field_simp)
  have hbd : α - α * Real.log ((a - 1 : ℕ) : ℝ) * f a ≤ α / ((a - 1 : ℕ) : ℝ) * f a := by
    have ham1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := (by exact_mod_cast (show 0 < a - 1 by omega)); have ha_pos : (0 : ℝ) < (a : ℝ) := (by exact_mod_cast (show 0 < a by omega))
    have hstep_a : Real.log (a : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) ≤ 1 / ((a - 1 : ℕ) : ℝ) := (by have h := Real.log_le_sub_one_of_pos (div_pos ha_pos ham1_pos); rw [Real.log_div ha_pos.ne' ham1_pos.ne'] at h; have hcast : (a : ℝ) = ((a - 1 : ℕ) : ℝ) + 1 := (by exact_mod_cast (show a = (a - 1) + 1 by omega)); have : (a : ℝ) / ((a - 1 : ℕ) : ℝ) - 1 = 1 / ((a - 1 : ℕ) : ℝ) := (by rw [hcast]; field_simp; ring); linarith)
    rw [show α - α * Real.log ((a - 1 : ℕ) : ℝ) * f a = α * (Real.log (a : ℝ) - Real.log ((a - 1 : ℕ) : ℝ)) * f a by dsimp only [f]; have := (hlog_pos a (by omega)).ne'; field_simp]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_a hα) hfa.le, show α * (1 / ((a - 1 : ℕ) : ℝ)) * f a = α / ((a - 1 : ℕ) : ℝ) * f a by ring]
  rw [show (c₁ + c₂ + α / ((a - 1 : ℕ) : ℝ)) / Real.log (a : ℝ) = (c₁ + c₂ + α / ((a - 1 : ℕ) : ℝ)) * f a by dsimp only [f]; ring]; linarith [mul_le_mul_of_nonneg_left hlog_step hα]

/-- Explicit Mertens' second theorem upper bound (`3 ≤ a ≤ N`, exact constant `1.000`). -/
theorem mertens_second_upper {a N : ℕ} (ha : 3 ≤ a) (haN : a ≤ N) :
    ∑ p ∈ (Finset.Icc a N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + (17 / 4) / Real.log (a : ℝ) := by
  rw [sum_inv_eq_diff_div_log_mn Nat.Prime (by omega)]
  have hab := abel_mertens_sum_inv_upper (A := M₁) (α := 1) (c₁ := 11 / 4) (c₂ := 1) ha haN (by norm_num)
    (by simpa only [one_mul] using (mertens_first_bounds (show 2 ≤ a - 1 by omega)).1)
    (fun k hk ↦ by simpa only [one_mul] using (mertens_first_bounds (show 2 ≤ k by have := (Finset.mem_Icc.mp hk).1; omega)).2)
  unfold M₁ at hab; have hlog_pos := Real.log_pos (by exact_mod_cast (show 1 < a by omega) : (1 : ℝ) < (a : ℝ))
  have ham1 : (1 : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ a - 1 by omega))
  linarith [div_le_div_of_nonneg_right (by linarith : 11 / 4 + 1 + (1 : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ 17 / 4) hlog_pos.le]

/-! ### Block 3 — Character `χ₃` & Mertens mod 3 (`p ≡ 2 [3]`) -/

/-- Non-principal real Dirichlet character modulo `3`: `χ₃(n) ∈ {1, -1, 0}`. -/
@[expose] def chi3 (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private theorem chi3_mul_mn (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  unfold chi3; have hmul := Nat.mul_mod a b 3
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with ha | ha | ha <;> rcases (show b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 by omega) with hb | hb | hb <;> simp only [hmul, ha, hb] <;> norm_num

private theorem sum_chi3_Icc_one_mn (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, chi3 n = if N % 3 = 1 then 1 else 0 := by
  induction N with
  | zero => simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]; norm_num
  | succ k ih =>
    rw [Icc_insert_right_mn (by omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; unfold chi3
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with hk | hk | hk
    · simp only [hk, show (k + 1) % 3 = 1 by omega]; norm_num
    · simp only [hk, show (k + 1) % 3 = 2 by omega]; norm_num
    · simp only [hk, show (k + 1) % 3 = 0 by omega]; norm_num

/-- Discrete Dirichlet test for `χ₃`: `|∑_{k=a}^N χ₃(k) f(k)| ≤ f(a)` for nonneg antitone `f`. -/
theorem abs_sum_chi3_mul_antitone_le {f : ℕ → ℝ} {a N : ℕ} (haN : a ≤ N)
    (hf_nn : ∀ k ∈ Finset.Icc a N, 0 ≤ f k) (hf_anti : ∀ k, a ≤ k → k < N → f (k + 1) ≤ f k) :
    |∑ k ∈ Finset.Icc a N, chi3 k * f k| ≤ f a := by
  have hpos : ∀ {a' : ℕ}, 1 ≤ a' → a' ≤ N → (∀ k ∈ Finset.Icc a' N, 0 ≤ f k) → (∀ k, a' ≤ k → k < N → f (k + 1) ≤ f k) → |∑ k ∈ Finset.Icc a' N, chi3 k * f k| ≤ f a' := by
    intro a' ha1 ha'N hnn hanti; set C : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Icc 1 k, chi3 n; set B : ℕ → ℝ := fun k ↦ C k - C (a' - 1)
    have hB_abs : ∀ k, |B k| ≤ 1 := fun k ↦ by dsimp only [B, C]; rw [sum_chi3_Icc_one_mn, sum_chi3_Icc_one_mn]; split_ifs <;> norm_num
    have hB_diff : ∀ k ∈ Finset.Icc a' N, B k - B (k - 1) = chi3 k := fun k hk ↦ by
      have hk1 : 1 ≤ k := le_trans ha1 (Finset.mem_Icc.mp hk).1; dsimp only [B, C]
      rw [show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) from by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [← hB_diff k hk], sum_by_parts_Icc_mn B f ha'N, show B (a' - 1) = 0 from sub_self _, zero_mul, sub_zero]
    calc |B N * f N + ∑ k ∈ Finset.Ico a' N, B k * (f k - f (k + 1))| ≤ |B N * f N| + |∑ k ∈ Finset.Ico a' N, B k * (f k - f (k + 1))| := abs_add_le _ _
      _ ≤ 1 * f N + ∑ k ∈ Finset.Ico a' N, 1 * (f k - f (k + 1)) := add_le_add
          (by rw [abs_mul, abs_of_nonneg (hnn N (Finset.mem_Icc.mpr ⟨ha'N, le_rfl⟩))]; exact mul_le_mul_of_nonneg_right (hB_abs N) (hnn N (Finset.mem_Icc.mpr ⟨ha'N, le_rfl⟩)))
          (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk ↦ by have hd := sub_nonneg.mpr (hanti k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2); rw [abs_mul, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_right (hB_abs k) hd))
      _ = f a' := by simp only [one_mul]; have : ∑ k ∈ Finset.Ico a' N, (f k - f (k + 1)) = f a' - f N := (by simpa only [sub_neg_eq_add, neg_add_eq_sub] using Finset.sum_Ico_sub (f := fun k ↦ -f k) ha'N); linarith
  by_cases ha0 : a = 0
  · subst ha0; by_cases hN0 : N = 0
    · subst hN0; rw [Finset.Icc_self, Finset.sum_singleton, show chi3 0 = 0 from by unfold chi3; norm_num, zero_mul, abs_zero]; exact hf_nn 0 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    · rw [show Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) from by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), show chi3 0 = 0 from by unfold chi3; norm_num, zero_mul, zero_add]
      exact le_trans (hpos le_rfl (by omega) (fun k hk ↦ hf_nn k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, (Finset.mem_Icc.mp hk).2⟩)) (fun k _ hlt ↦ hf_anti k (Nat.zero_le k) hlt)) (hf_anti 0 le_rfl (by omega))
  · exact hpos (by omega) haN hf_nn hf_anti

private theorem abs_S_chi3_and_T_ge_half_mn {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, chi3 n * (Real.log (n : ℝ) / (n : ℝ))| ≤ 1 / 2 ∧ (1 : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc 1 N, chi3 m / (m : ℝ) := by
  have hc1 : chi3 1 = 1 := (by unfold chi3; norm_num); have hc2 : chi3 2 = -1 := (by unfold chi3; norm_num)
  have hc3 : chi3 3 = 0 := (by unfold chi3; norm_num); have hc4 : chi3 4 = 1 := (by unfold chi3; norm_num)
  have hS4 : ∑ n ∈ Finset.Icc 1 4, chi3 n * (Real.log (n : ℝ) / (n : ℝ)) = 0 := by rw [show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide), hc1, hc2, hc3, hc4]; push_cast; rw [Real.log_one, Real.log_four_eq]; ring
  have hT4 : ∑ m ∈ Finset.Icc 1 4, chi3 m / (m : ℝ) = 3 / 4 := by rw [show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide), hc1, hc2, hc3, hc4]; norm_num
  by_cases hN5 : 5 ≤ N
  · refine ⟨?_, ?_⟩
    · rw [sum_Icc_split_mn (fun n ↦ chi3 n * (Real.log (n : ℝ) / (n : ℝ))) (b := 4) (by decide) (by omega), hS4, zero_add]
      have habs := abs_sum_chi3_mul_antitone_le (f := fun k ↦ Real.log (k : ℝ) / (k : ℝ)) hN5
        (fun k hk ↦ div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Icc.mp hk).1; omega))) (Nat.cast_nonneg k))
        (fun k hk _ ↦ by
          have hk_pos : (0 : ℝ) < (k : ℝ) := (by exact_mod_cast (show 0 < k by omega)); have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.succ_pos k)
          rw [div_le_div_iff₀ hk1_pos hk_pos]; have hstep := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos); rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hstep
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := (by push_cast; rfl); have h1 : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := (by field_simp; ring)
          have hlog3 : 1 ≤ Real.log (k : ℝ) := (by linarith [Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast (show 3 ≤ k by omega)), Real.log_three_gt_d9])
          have hmul := mul_le_mul_of_nonneg_left hstep hk_pos.le; rw [hcast] at hmul ⊢; nlinarith)
      push_cast at habs; linarith [Real.log_five_lt_d9]
    · rw [sum_Icc_split_mn (fun m ↦ chi3 m / (m : ℝ)) (b := 4) (by decide) (by omega), hT4]
      have habs := abs_sum_chi3_mul_antitone_le (f := fun m ↦ 1 / (m : ℝ)) hN5 (fun _ _ ↦ by positivity) (fun m hm _ ↦ one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast Nat.le_succ m))
      simp only [mul_one_div] at habs; push_cast at habs; linarith [(abs_le.mp habs).1]
  · rcases (show N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨by rw [Finset.Icc_self, Finset.sum_singleton]; push_cast; simp only [Real.log_one, zero_div, mul_zero, abs_zero]; norm_num, by rw [Finset.Icc_self, Finset.sum_singleton, hc1]; norm_num⟩
    · exact ⟨by rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide), hc1, hc2]; push_cast; rw [Real.log_one]; simp only [zero_div, mul_zero, zero_add, neg_one_mul, abs_neg]; rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]; linarith [Real.log_two_lt_d9], by rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide), hc1, hc2]; norm_num⟩
    · exact ⟨by rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hc1, hc2, hc3]; push_cast; rw [Real.log_one]; simp only [zero_div, mul_zero, zero_mul, zero_add, add_zero, neg_one_mul, abs_neg]; rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]; linarith [Real.log_two_lt_d9], by rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hc1, hc2, hc3]; norm_num⟩
    · exact ⟨by rw [hS4, abs_zero]; norm_num, by rw [hT4]; norm_num⟩

private theorem vonMangoldt_nonprime_sum_le_mn (N : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), Λ d * w d ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), w (p ^ k) := by
  set S := (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime ∧ IsPrimePow d); set P := (Finset.Icc 2 N).filter Nat.Prime; set T := P.sigma (fun p ↦ Finset.Icc 2 (Nat.log p N))
  rw [(Finset.sum_subset (s₁ := S) (fun d hd ↦ by rcases Finset.mem_filter.mp hd with ⟨hI, hnp, _⟩; exact Finset.mem_filter.mpr ⟨hI, hnp⟩)
      fun d hd hnot ↦ by rcases Finset.mem_filter.mp hd with ⟨hI, hnp⟩; rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hpp ↦ hnot (Finset.mem_filter.mpr ⟨hI, hnp, hpp⟩)), zero_mul]).symm,
    show ∑ p ∈ P, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), w (p ^ k) = ∑ x ∈ T, Real.log (x.1 : ℝ) * w (x.1 ^ x.2) from by rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _]
  set emb : ℕ → Σ _ : ℕ, ℕ := fun d ↦ ⟨d.minFac, Nat.log d.minFac d⟩
  have hspec : ∀ d ∈ S, d.minFac ^ Nat.log d.minFac d = d ∧ emb d ∈ T ∧ Λ d * w d = Real.log ((emb d).1 : ℝ) * w ((emb d).1 ^ (emb d).2) := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hI, hnp, hpp⟩; rcases (isPrimePow_nat_iff d).mp hpp with ⟨p, k, hp, hk, hpk⟩
    have hmf : d.minFac = p := (by rw [← hpk, Nat.pow_minFac hk.ne', hp.minFac_eq]); have hlogk : Nat.log p d = k := (by rw [← hpk, Nat.log_pow hp.one_lt])
    have hpow : d.minFac ^ Nat.log d.minFac d = d := (by rw [hmf, hlogk, hpk]); have hdN : d ≤ N := (Finset.mem_Icc.mp hI).2
    have hk2 : 2 ≤ k := (by by_contra hlt; have hk1 : k = 1 := (by omega); rw [hk1, pow_one] at hpk; exact hnp (hpk ▸ hp))
    refine ⟨hpow, Finset.mem_sigma.mpr ?_, by dsimp only [emb]; rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hpp, hpow]⟩
    dsimp only [emb]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmf ▸ hp.two_le, hmf ▸ le_trans (by rw [← hpk]; exact Nat.le_self_pow hk.ne' p) hdN⟩, hmf ▸ hp⟩, Finset.mem_Icc.mpr ⟨by rw [hmf, hlogk]; exact hk2, by rw [hmf]; exact Nat.log_mono_right hdN⟩⟩
  have hinj : Set.InjOn emb S := fun d₁ h₁ d₂ h₂ heq ↦ by
    have hf1 : (emb d₁).1 = (emb d₂).1 := congrArg Sigma.fst heq; have hf2 : (emb d₁).2 = (emb d₂).2 := congrArg Sigma.snd heq
    dsimp only [emb] at hf1 hf2; calc d₁ = d₁.minFac ^ Nat.log d₁.minFac d₁ := (hspec d₁ h₁).1.symm
      _ = d₂.minFac ^ Nat.log d₂.minFac d₂ := by rw [hf2, hf1]
      _ = d₂ := (hspec d₂ h₂).1
  calc ∑ d ∈ S, Λ d * w d = ∑ d ∈ S, Real.log ((emb d).1 : ℝ) * w ((emb d).1 ^ (emb d).2) := Finset.sum_congr rfl fun d hd ↦ (hspec d hd).2.2
    _ = ∑ x ∈ S.image emb, Real.log (x.1 : ℝ) * w (x.1 ^ x.2) := (Finset.sum_image (f := fun x : Σ _ : ℕ, ℕ ↦ Real.log (x.1 : ℝ) * w (x.1 ^ x.2)) hinj).symm
    _ ≤ ∑ x ∈ T, Real.log (x.1 : ℝ) * w (x.1 ^ x.2) := Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩; exact (hspec d hd).2.1) fun x hx _ ↦ mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2.one_le)) (hw _)

private theorem abs_M_chi3_le_mn {N : ℕ} (hN : 1 ≤ N) :
    |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, chi3 p * Real.log (p : ℝ) / (p : ℝ)| ≤ 8 := by
  set T : ℕ → ℝ := fun M ↦ ∑ m ∈ Finset.Icc 1 M, chi3 m / (m : ℝ)
  have hI12 : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := by ext p; simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩⟩
  have hpsi : ∑ d ∈ Finset.Icc 1 N, Λ d ≤ (Real.log 4 + 1) * (N : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime (fun d ↦ Λ d), hI12, Finset.sum_congr rfl fun p hp ↦ ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    have hnonpr : ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), Λ d ≤ (N : ℝ) := by
      by_cases hN2 : 2 ≤ N
      · have h1 := vonMangoldt_nonprime_sum_le_mn N (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one); simp only [mul_one] at h1
        set Q := (Finset.Icc 2 N).filter (fun p ↦ p.Prime ∧ 2 ≤ Nat.log p N)
        have heqQ : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) * ∑ _k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) = ∑ p ∈ Q, Real.log (p : ℝ) * ∑ _k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) :=
          (Finset.sum_subset (fun p hp ↦ by rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩; exact Finset.mem_filter.mpr ⟨hI, hpr⟩)
            fun p hp hnot ↦ by rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩; rw [Finset.Icc_eq_empty (fun h2 ↦ hnot (Finset.mem_filter.mpr ⟨hI, hpr, h2⟩)), Finset.sum_empty, mul_zero]).symm
        have h2 : ∑ p ∈ Q, Real.log (p : ℝ) * ∑ _k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) ≤ (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) * Real.log (N : ℝ) :=
          calc _ ≤ ∑ _p ∈ Q, Real.log (N : ℝ) := Finset.sum_le_sum fun p hp ↦ by
                rcases Finset.mem_filter.mp hp with ⟨_, hpr, _⟩; simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
                have hle_log : ((Nat.log p N + 1 - 2 : ℕ) : ℝ) ≤ (Nat.log p N : ℝ) := (by exact_mod_cast (show Nat.log p N + 1 - 2 ≤ Nat.log p N by omega))
                have hpow : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := (by rw [← Real.log_pow]; exact Real.log_le_log (by exact_mod_cast pow_pos hpr.pos _) (by exact_mod_cast Nat.pow_log_le_self p (by omega)))
                nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)]
            _ ≤ ∑ _p ∈ Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊, Real.log (N : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by rcases Finset.mem_filter.mp hp with ⟨_, hpr, hlog2⟩; exact Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast (Nat.le_log_iff_pow_le hpr.one_lt (by omega)).mp hlog2))⟩) fun _ _ _ ↦ Real.log_nonneg (by exact_mod_cast hN)
            _ = _ := by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hfl := Nat.floor_le (Real.sqrt_nonneg (N : ℝ)); have hsq := Real.mul_self_sqrt (Nat.cast_nonneg N)
        have hlog_le := le_trans (log_le_sqrt_pred_mn hN2) (Real.sqrt_le_sqrt (by linarith : (N : ℝ) - 1 ≤ (N : ℝ))); nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]
      · have hN1 : N = 1 := (by omega); subst hN1; simp only [Finset.Icc_self, Finset.filter_singleton, Nat.not_prime_one, not_false_eq_true, ↓reduceIte, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, Nat.cast_one, zero_le_one]
    linarith [sum_log_primes_le_log4_mul_mn N]
  have hdouble : ∑ n ∈ Finset.Icc 1 N, chi3 n * (Real.log (n : ℝ) / (n : ℝ)) = ∑ d ∈ Finset.Icc 1 N, (chi3 d * Λ d / (d : ℝ)) * T (N / d) := by
    rw [show ∑ n ∈ Finset.Icc 1 N, chi3 n * (Real.log (n : ℝ) / (n : ℝ)) = ∑ x ∈ (Finset.Icc 1 N).sigma (fun n ↦ n.divisors), chi3 x.1 * Λ x.2 / (x.1 : ℝ) from by rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun n _ ↦ by rw [← ArithmeticFunction.vonMangoldt_sum, mul_div_assoc', Finset.mul_sum, Finset.sum_div],
      show ∑ d ∈ Finset.Icc 1 N, (chi3 d * Λ d / (d : ℝ)) * T (N / d) = ∑ y ∈ (Finset.Icc 1 N).sigma (fun d ↦ Finset.Icc 1 (N / d)), chi3 (y.1 * y.2) * Λ y.1 / ((y.1 * y.2 : ℕ) : ℝ) from by rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun d _ ↦ ?_; dsimp only [T]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [chi3_mul_mn, Nat.cast_mul]; ring]
    refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 / x.2⟩) (fun y ↦ ⟨y.1 * y.2, y.1⟩)
      (fun x hx ↦ by rcases Finset.mem_sigma.mp hx with ⟨hxI, hxd⟩; rcases Finset.mem_Icc.mp hxI with ⟨h1, hN'⟩; rcases Nat.mem_divisors.mp hxd with ⟨hdvd, _⟩; have hd_pos := Nat.pos_of_dvd_of_pos hdvd (by omega); have hd_le := Nat.le_of_dvd (by omega) hdvd; exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, le_trans hd_le hN'⟩, Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hN'⟩⟩)
      (fun y hy ↦ by rcases Finset.mem_sigma.mp hy with ⟨hyI, hym⟩; rcases Finset.mem_Icc.mp hyI with ⟨hd1, _⟩; rcases Finset.mem_Icc.mp hym with ⟨hm1, hmN⟩; have hpos : 0 < y.1 * y.2 := Nat.mul_pos (by omega) (by omega); exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, le_trans (Nat.mul_le_mul_left y.1 hmN) (Nat.mul_div_le N y.1)⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, hpos.ne'⟩⟩)
      (fun x hx ↦ Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).2).1) (heq_of_eq rfl))
      (fun y hy ↦ Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left y.2 (Finset.mem_Icc.mp (Finset.mem_sigma.mp hy).1).1)))
      (fun x hx ↦ by dsimp only; rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).2).1])
  set Λsum := ∑ d ∈ Finset.Icc 1 N, chi3 d * Λ d / (d : ℝ); have hchi_le : ∀ n, |chi3 n| ≤ 1 := fun n ↦ by unfold chi3; split_ifs <;> norm_num
  have herr : |∑ d ∈ Finset.Icc 1 N, (chi3 d * Λ d / (d : ℝ)) * (T (N / d) - T N)| ≤ Real.log 4 + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := (by exact_mod_cast (show 0 < N by omega))
    calc _ ≤ ∑ d ∈ Finset.Icc 1 N, |(chi3 d * Λ d / (d : ℝ)) * (T (N / d) - T N)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, Λ d / (N : ℝ) := Finset.sum_le_sum fun d hd ↦ by
          rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩; have hd_pos : (0 : ℝ) < (d : ℝ) := (by exact_mod_cast (show 0 < d by omega))
          have hTdiff : |T (N / d) - T N| ≤ (d : ℝ) / (N : ℝ) := by
            have hle := Nat.div_le_self N d; have hdiv1 := Nat.div_pos hdN (by omega)
            by_cases heq : N / d = N
            · rw [heq, sub_self, abs_zero]; positivity
            · have hsp := sum_Icc_split_mn (fun m ↦ chi3 m / (m : ℝ)) (a := 1) (b := N / d) (c := N) (by omega) hle
              rw [show T (N / d) - T N = -(∑ m ∈ Finset.Icc (N / d + 1) N, chi3 m * (1 / (m : ℝ))) by dsimp only [T]; simp only [mul_one_div]; linarith, abs_neg]
              have habs := abs_sum_chi3_mul_antitone_le (f := fun m ↦ 1 / (m : ℝ)) (a := N / d + 1) (N := N) (by omega) (fun _ _ ↦ by positivity) (fun m hm _ ↦ one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast Nat.le_succ m))
              have hlt : (N : ℝ) < (d : ℝ) * (((N / d + 1 : ℕ) : ℝ)) := (by exact_mod_cast Nat.lt_mul_div_succ N (by omega)); exact le_trans habs ((div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos (N / d)) hN_pos).mpr (by linarith))
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hd_pos]
          calc _ ≤ 1 * Λ d / (d : ℝ) * ((d : ℝ) / (N : ℝ)) := mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hchi_le d) ArithmeticFunction.vonMangoldt_nonneg) hd_pos.le) hTdiff (abs_nonneg _) (by positivity)
            _ = Λ d / (N : ℝ) := by field_simp
      _ = (∑ d ∈ Finset.Icc 1 N, Λ d) / (N : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ Real.log 4 + 1 := (div_le_iff₀ hN_pos).mpr hpsi
  obtain ⟨hS_le, hTN⟩ := abs_S_chi3_and_T_ge_half_mn hN
  have hΛsum_abs : |Λsum| ≤ 2 * (1 / 2 + Real.log 4 + 1) := by
    have hEq : T N * Λsum = (∑ n ∈ Finset.Icc 1 N, chi3 n * (Real.log (n : ℝ) / (n : ℝ))) - ∑ d ∈ Finset.Icc 1 N, (chi3 d * Λ d / (d : ℝ)) * (T (N / d) - T N) := by rw [hdouble]; dsimp only [Λsum]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun d _ ↦ by ring
    have h1 : (1 / 2) * |Λsum| ≤ |T N * Λsum| := (by rw [abs_mul, abs_of_pos (by linarith : 0 < T N)]; exact mul_le_mul_of_nonneg_right hTN (abs_nonneg _))
    have h2 : |T N * Λsum| ≤ 1 / 2 + (Real.log 4 + 1) := hEq ▸ le_trans (abs_sub _ _) (add_le_add hS_le herr); linarith
  have hM_split : Λsum = (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, chi3 p * Real.log (p : ℝ) / (p : ℝ)) + ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), chi3 d * Λ d / (d : ℝ) := by
    dsimp only [Λsum]; rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime (fun d ↦ chi3 d * Λ d / (d : ℝ)), hI12]; congr 1; exact Finset.sum_congr rfl fun p hp ↦ by rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hnonpr_abs : |∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), chi3 d * Λ d / (d : ℝ)| ≤ 7 / 4 := by
    have h1 : |∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), chi3 d * Λ d / (d : ℝ)| ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), Λ d * (1 / (d : ℝ)) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd ↦ by
        have hd_pos : (0 : ℝ) < (d : ℝ) := (by exact_mod_cast (show 0 < d by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega))
        rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hd_pos, mul_one_div]
        exact div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hchi_le d) ArithmeticFunction.vonMangoldt_nonneg) hd_pos.le)
    have h2 := vonMangoldt_nonprime_sum_le_mn N (fun d ↦ 1 / (d : ℝ)) (fun _ ↦ by positivity)
    have h3 : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := Finset.sum_le_sum fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := (by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le)
      have hgeom : ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        by_cases h2k : 2 ≤ Nat.log p N
        · have htele : ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) = 1 / (p : ℝ) - 1 / (p : ℝ) ^ Nat.log p N := by
            rw [Finset.mul_sum, show ∑ k ∈ Finset.Icc 2 (Nat.log p N), ((p : ℝ) - 1) * ((1 : ℝ) / ((p ^ k : ℕ) : ℝ)) = ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 / (p : ℝ) ^ (k - 1) - 1 / (p : ℝ) ^ k) from Finset.sum_congr rfl fun k hk ↦ by
              have hp_ne : (p : ℝ) ≠ 0 := (by linarith); have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := (by rw [← pow_succ, Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hk).1; omega)]); rw [Nat.cast_pow, hpk]; field_simp [hp_ne]]
            rw [sum_Icc_sub_succ_mn 2 (Nat.log p N) (fun j ↦ 1 / (p : ℝ) ^ j) h2k, show 2 - 1 = 1 from rfl, pow_one]
          have hne : (p : ℝ) - 1 ≠ 0 := (by linarith); refine le_of_mul_le_mul_left ?_ (show 0 < (p : ℝ) - 1 by linarith)
          rw [htele, show ((p : ℝ) - 1) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) = 1 / (p : ℝ) by field_simp [hne]]; linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ Nat.log p N by positivity]
        · rw [Finset.Icc_eq_empty h2k, Finset.sum_empty]; exact div_nonneg zero_le_one (by nlinarith)
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hgeom (Real.log_nonneg (by linarith))
    linarith [sum_prime_log_div_mul_pred_lt N]
  have hfinal : |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, chi3 p * Real.log (p : ℝ) / (p : ℝ)| ≤ |Λsum| + |∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), chi3 d * Λ d / (d : ℝ)| := by
    rw [show ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, chi3 p * Real.log (p : ℝ) / (p : ℝ) = Λsum - ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), chi3 d * Λ d / (d : ℝ) by linarith]; exact abs_sub _ _
  linarith [Real.log_four_eq, Real.log_two_lt_d9]

/-- Explicit Mertens' second theorem for primes `p ≡ 2 (mod 3)` (`5 ≤ a ≤ N`, exact coeff `1/2`). -/
theorem mertens_mod3_two_upper {a N : ℕ} (ha : 5 ≤ a) (haN : a ≤ N) :
    ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 3 = 2), (1 : ℝ) / (p : ℝ) ≤ (1 / 2) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) + (23 / 2) / Real.log (a : ℝ) := by
  set M₂ : ℕ → ℝ := fun k ↦ ∑ p ∈ (Finset.Icc 2 k).filter (fun p ↦ p.Prime ∧ p % 3 = 2), Real.log (p : ℝ) / (p : ℝ)
  have hM₂_id : ∀ k, 4 ≤ k → 2 * M₂ k = M₁ k - (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, chi3 p * Real.log (p : ℝ) / (p : ℝ)) - Real.log 3 / 3 := fun k hk ↦ by
    set P := (Finset.Icc 2 k).filter Nat.Prime; have h3mem : 3 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, by decide⟩
    have h1 : M₁ k - ∑ p ∈ P, chi3 p * Real.log (p : ℝ) / (p : ℝ) = ∑ p ∈ P, (1 - chi3 p) * (Real.log (p : ℝ) / (p : ℝ)) := (by unfold M₁; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring)
    rw [h1, ← Finset.add_sum_erase _ _ h3mem, show (1 - chi3 3) * (Real.log ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = Real.log 3 / 3 from by unfold chi3; norm_num]
    have h2 : ∑ p ∈ P.erase 3, (1 - chi3 p) * (Real.log (p : ℝ) / (p : ℝ)) = 2 * M₂ k := by
      dsimp only [M₂]; rw [Finset.mul_sum, show (Finset.Icc 2 k).filter (fun p ↦ p.Prime ∧ p % 3 = 2) = (P.erase 3).filter (fun p ↦ p % 3 = 2) from by ext p; simp only [P, Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨hI, hpr, hm⟩ ↦ ⟨⟨by omega, hI, hpr⟩, hm⟩, fun ⟨⟨_, hI, hpr⟩, hm⟩ ↦ ⟨hI, hpr, hm⟩⟩, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp ↦ ?_; rcases Finset.mem_erase.mp hp with ⟨hp3, hpP⟩
      have hmod0 : p % 3 ≠ 0 := fun h0 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Finset.mem_filter.mp hpP).2).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      unfold chi3; rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with hm | hm <;> simp only [hm] <;> norm_num
    linarith
  rw [sum_inv_eq_diff_div_log_mn (fun p ↦ p.Prime ∧ p % 3 = 2) (by omega)]
  have hab := abel_mertens_sum_inv_upper (A := M₂) (α := 1 / 2) (c₁ := (11 / 4 + 8 + Real.log 3 / 3) / 2) (c₂ := (1 + 8 - Real.log 3 / 3) / 2) (by omega) haN (by norm_num)
    (by linarith [(mertens_first_bounds (show 2 ≤ a - 1 by omega)).1, (abs_le.mp (abs_M_chi3_le_mn (show 1 ≤ a - 1 by omega))).2, hM₂_id (a - 1) (by omega)])
    (fun k hk ↦ by have hk5 := le_trans ha (Finset.mem_Icc.mp hk).1; linarith [(mertens_first_bounds (show 2 ≤ k by omega)).2, (abs_le.mp (abs_M_chi3_le_mn (show 1 ≤ k by omega))).1, hM₂_id k (by omega)])
  have hlog_pos := Real.log_pos (by exact_mod_cast (show 1 < a by omega) : (1 : ℝ) < (a : ℝ))
  have ham1 : ((1 : ℝ) / 2) / ((a - 1 : ℕ) : ℝ) ≤ 1 / 8 := (by rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < a - 1 by omega)) (by norm_num)]; have h4 : (4 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := (by exact_mod_cast (show 4 ≤ a - 1 by omega)); linarith)
  linarith [div_le_div_of_nonneg_right (by linarith : (11 / 4 + 8 + Real.log 3 / 3) / 2 + (1 + 8 - Real.log 3 / 3) / 2 + ((1 : ℝ) / 2) / ((a - 1 : ℕ) : ℝ) ≤ 23 / 2) hlog_pos.le]

/-! ### Block 4 — Universal Quadratic Norton (`P₀ = 0`) & Quartic `3 ∤ n` Dichotomy -/

private theorem opn_facts_and_abundancy_mn {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    3 ≤ n.minFac ∧ n.minFac < nthLargestPrimeFactor n 1 ∧ (∀ q ∈ n.primeFactors, q.Prime ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1) ∧
    (omega n : ℝ) * Real.log (n.minFac : ℝ) ≤ Real.log (radical n : ℝ) ∧ Real.log 2 < (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) := by
  have hω_gt := minFac_lt_omega n hodd hperf
  have hn1 : n ≠ 1 := fun h1 ↦ by rw [h1] at hperf; have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf; simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega
  have hmf_pr := Nat.minFac_prime hn1
  have hmf3 : 3 ≤ n.minFac := (by have h2 : n.minFac ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ Nat.minFac_dvd n)); have := hmf_pr.two_le; omega)
  have hq_all : ∀ q ∈ n.primeFactors, q.Prime ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1 := fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors hq, Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq), le_nthLargestPrimeFactor_one_of_mem hq⟩
  have hmf_lt_P1 : n.minFac < nthLargestPrimeFactor n 1 := by
    have hle := (hq_all n.minFac ((Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨hmf_pr, Nat.minFac_dvd n⟩)).2.2
    by_contra hge; have heq : nthLargestPrimeFactor n 1 = n.minFac := (by omega)
    have hsub : n.primeFactors ⊆ {n.minFac} := fun q hq ↦ Finset.mem_singleton.mpr (by have := (hq_all q hq).2; omega)
    have hcard : omega n ≤ 1 := (by unfold omega; exact le_trans (Finset.card_le_card hsub) (by simp only [Finset.card_singleton, le_refl])); omega
  have hrad_log : (omega n : ℝ) * Real.log (n.minFac : ℝ) ≤ Real.log (radical n : ℝ) := by
    unfold radical omega; rw [Nat.cast_prod, Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr (hq_all q hq).1.ne_zero]
    calc _ = ∑ _q ∈ n.primeFactors, Real.log (n.minFac : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun q hq ↦ Real.log_le_log (by exact_mod_cast hmf_pr.pos) (by exact_mod_cast (hq_all q hq).2.1)
  have hab : Real.log 2 < (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) := by
    have hreal : ((2 * ∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℝ) < ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) := Nat.cast_lt.mpr (abundancy_radical_totient_bound n hperf).2
    push_cast at hreal; have hprod_pos : (0 : ℝ) < ∏ q ∈ n.primeFactors, ((q - 1 : ℕ) : ℝ) := Finset.prod_pos fun q hq ↦ by exact_mod_cast (show 0 < q - 1 by have := (hq_all q hq).1.two_le; omega)
    have hlog := Real.log_lt_log (by positivity) hreal
    rw [Real.log_mul (by norm_num) hprod_pos.ne', Real.log_prod fun q hq ↦ by exact_mod_cast (show q - 1 ≠ 0 by have := (hq_all q hq).1.two_le; omega), Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr (hq_all q hq).1.ne_zero] at hlog
    have hsum_log : Real.log 2 < ∑ q ∈ n.primeFactors, (1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ))) := by
      refine lt_of_lt_of_le (by rw [Finset.sum_sub_distrib]; linarith : Real.log 2 < ∑ q ∈ n.primeFactors, (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) (Finset.sum_le_sum fun q hq ↦ ?_)
      have hq2 := (hq_all q hq).1.two_le; have hq_pos : (0 : ℝ) < (q : ℝ) := (by exact_mod_cast (show 0 < q by omega)); have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := (by exact_mod_cast (show 0 < q - 1 by omega))
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hqm1_pos); rw [Real.log_div hq_pos.ne' hqm1_pos.ne'] at h1
      have hcast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := (by exact_mod_cast (show q = (q - 1) + 1 by omega))
      have : (q : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 = 1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := (by rw [hcast]; field_simp; ring); linarith
    have htail : ∑ q ∈ n.primeFactors, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) ≤ 1 / ((n.minFac : ℝ) - 1) := by
      calc _ ≤ ∑ k ∈ Finset.Icc n.minFac (nthLargestPrimeFactor n 1), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ Finset.mem_Icc.mpr (hq_all q hq).2) fun k hk _ ↦ sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k - 1 by have := (Finset.mem_Icc.mp hk).1; omega)) (by exact_mod_cast Nat.sub_le k 1))
        _ = 1 / ((n.minFac - 1 : ℕ) : ℝ) - 1 / (nthLargestPrimeFactor n 1 : ℝ) := sum_Icc_sub_succ_mn _ _ (fun j ↦ 1 / (j : ℝ)) (le_of_lt hmf_lt_P1)
        _ ≤ _ := by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (0 : ℝ) ≤ 1 / (nthLargestPrimeFactor n 1 : ℝ) by positivity]
    rw [Finset.sum_add_distrib] at hsum_log; linarith
  exact ⟨hmf3, hmf_lt_P1, hq_all, hrad_log, hab⟩

private theorem log_floor_ratio_mn {p X k : ℕ} {A : ℝ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hA : A < (k : ℝ) * Real.log (p : ℝ))
    (hpX : p ≤ X) (hXY : (X : ℝ) ≤ Real.exp (-A) * (p : ℝ) ^ k) :
    Real.log (Real.log (X : ℝ) / Real.log (p : ℝ)) ≤ Real.log (k : ℝ) - (A / (k : ℝ)) / Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := (by exact_mod_cast (show 0 < p by omega)); have hX_pos : (0 : ℝ) < (X : ℝ) := (by exact_mod_cast (show 0 < X by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := (by exact_mod_cast (show 0 < k by omega)); have hlogp := Real.log_pos (by exact_mod_cast (show 1 < p by omega) : (1 : ℝ) < (p : ℝ))
  have hlogX : Real.log (X : ℝ) ≤ (k : ℝ) * Real.log (p : ℝ) - A := (by have h := Real.log_le_log hX_pos hXY; rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero k hp_pos.ne'), Real.log_exp, Real.log_pow] at h; linarith)
  have hrat_pos : 0 < Real.log (X : ℝ) / Real.log (p : ℝ) := div_pos (by linarith [Real.log_le_log hp_pos (show (p : ℝ) ≤ (X : ℝ) by exact_mod_cast hpX)]) hlogp
  have hrat_le : Real.log (X : ℝ) / Real.log (p : ℝ) ≤ (k : ℝ) - A / Real.log (p : ℝ) := (by rw [div_le_iff₀ hlogp]; field_simp [hlogp.ne']; linarith)
  have h1 := le_trans (Real.log_le_log hrat_pos hrat_le) (log_sub_le_mn hk_pos (by rw [sub_pos, div_lt_iff₀ hlogp]; linarith))
  have : (A / Real.log (p : ℝ)) / (k : ℝ) = (A / (k : ℝ)) / Real.log (p : ℝ) := (by ring); linarith

private theorem norton_small_and_cut_mn {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) {Y δ : ℝ} (hY_pos : 0 < Y) (hδ : 0 < δ) :
    (Y ≤ (n.minFac : ℝ) → δ ≤ 1 / 2 → Y < (nthLargestPrimeFactor n 1 : ℝ) ∧ δ * Y / Real.log (n.minFac : ℝ) < (omega n : ℝ) ∧ δ * Y < Real.log (radical n : ℝ)) ∧
    ((∑ q ∈ n.primeFactors.filter (· ≤ ⌊Y⌋₊), (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) ≤ Real.log 2 - δ / Real.log (n.minFac : ℝ) →
      Y < (nthLargestPrimeFactor n 1 : ℝ) ∧ δ * Y / Real.log (n.minFac : ℝ) < (omega n : ℝ) ∧ δ * Y < Real.log (radical n : ℝ)) := by
  obtain ⟨hmf3, hmf_lt_P1, hq_all, hrad_log, hab⟩ := opn_facts_and_abundancy_mn hodd hperf
  have hlog3 : 1 < Real.log (n.minFac : ℝ) := (by linarith [Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ (n.minFac : ℝ) by exact_mod_cast hmf3), Real.log_three_gt_d9])
  refine ⟨fun hY_le hδ2 ↦ ?_, fun hlo ↦ ?_⟩
  · have hω : δ * Y / Real.log (n.minFac : ℝ) < (omega n : ℝ) := by
      have hgrun : (n.minFac : ℝ) < (omega n : ℝ) := (by exact_mod_cast minFac_lt_omega n hodd hperf)
      have h1 : δ * Y / Real.log (n.minFac : ℝ) ≤ (n.minFac : ℝ) / 2 := (by rw [div_le_iff₀ (by linarith)]; nlinarith); linarith
    exact ⟨lt_of_le_of_lt hY_le (by exact_mod_cast hmf_lt_P1), hω, by have hmul := mul_lt_mul_of_pos_right hω (by linarith : 0 < Real.log (n.minFac : ℝ)); rw [div_mul_cancel₀ _ (by linarith)] at hmul; linarith⟩
  · set Shi := n.primeFactors.filter (fun q ↦ ¬ q ≤ ⌊Y⌋₊)
    have hsplit := (Finset.sum_filter_add_sum_filter_not n.primeFactors (· ≤ ⌊Y⌋₊) (fun q ↦ (1 : ℝ) / (q : ℝ))).symm
    have hShi_le : ∑ q ∈ Shi, (1 : ℝ) / (q : ℝ) ≤ (Shi.card : ℝ) / Y := by calc _ ≤ ∑ _q ∈ Shi, (1 : ℝ) / Y := Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le hY_pos (le_of_lt (Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq).2)))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hShi_card : δ * Y / Real.log (n.minFac : ℝ) < (Shi.card : ℝ) := by have hmul := mul_lt_mul_of_pos_right (show δ / Real.log (n.minFac : ℝ) < (Shi.card : ℝ) / Y by linarith) hY_pos; rw [div_mul_cancel₀ _ hY_pos.ne'] at hmul; rw [show δ * Y / Real.log (n.minFac : ℝ) = δ / Real.log (n.minFac : ℝ) * Y by ring]; exact hmul
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (show 0 < Shi.card by have hpos : (0 : ℝ) < (Shi.card : ℝ) := lt_trans (by positivity) hShi_card; exact_mod_cast hpos)
    have hω : δ * Y / Real.log (n.minFac : ℝ) < (omega n : ℝ) := lt_of_lt_of_le hShi_card (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
    exact ⟨lt_of_lt_of_le (Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq₀).2)) (by exact_mod_cast (hq_all q₀ (Finset.mem_filter.mp hq₀).1).2.2), hω,
      by have hmul := mul_lt_mul_of_pos_right hω (by linarith : 0 < Real.log (n.minFac : ℝ)); rw [div_mul_cancel₀ _ (by linarith)] at hmul; linarith⟩

/-- **[Theorem 6 — Universal Quadratic Norton (`P₀ = 0`)]**:
Every odd perfect number `n` unconditionally satisfies quadratic lower bounds on `P₁(n)`,
`ω(n)`, `log rad(n)`, and `log n` in terms of `p₁ = n.minFac` (zero threshold `P₀ = 0`). -/
theorem odd_perfect_norton_quadratic (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    let p₁ := n.minFac
    Real.exp (-10) * (p₁ : ℝ) ^ 2 < (nthLargestPrimeFactor n 1 : ℝ) ∧
    (Real.exp (-11) / 2) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) < (omega n : ℝ) ∧
    (Real.exp (-11) / 2) * (p₁ : ℝ) ^ 2 < Real.log (radical n : ℝ) ∧
    (41 / 49) * Real.exp (-11) * (p₁ : ℝ) ^ 2 < Real.log (n : ℝ) := by
  dsimp only; obtain ⟨hmf3, _, hq_all, _, _⟩ := opn_facts_and_abundancy_mn hodd hperf; have hp1r : (3 : ℝ) ≤ (n.minFac : ℝ) := (by exact_mod_cast hmf3)
  have hquad : ∀ {A δ : ℝ}, 10 ≤ A → δ ≤ A / 2 - 19 / 4 → 0 < δ → δ ≤ 1 / 2 →
      let Y := Real.exp (-A) * (n.minFac : ℝ) ^ 2
      Y < (nthLargestPrimeFactor n 1 : ℝ) ∧ δ * Y / Real.log (n.minFac : ℝ) < (omega n : ℝ) ∧ δ * Y < Real.log (radical n : ℝ) := by
    intro A δ hA10 hδ_le hδ_pos hδ2; dsimp only; set Y : ℝ := Real.exp (-A) * (n.minFac : ℝ) ^ 2
    have hcore := norton_small_and_cut_mn hodd hperf (show 0 < Y by positivity) hδ_pos
    by_cases hsm : Real.log (n.minFac : ℝ) ≤ A
    · exact hcore.1 (by have h1 : Real.exp (-A) * (n.minFac : ℝ) ≤ 1 := (by rw [← Real.exp_log (by linarith : (0 : ℝ) < (n.minFac : ℝ)), ← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)); dsimp only [Y]; nlinarith) hδ2
    · have hgt : A < Real.log (n.minFac : ℝ) := not_le.mp hsm; set X : ℕ := ⌊Y⌋₊
      have hY_gt : (n.minFac : ℝ) < Y := (by have h1 : 1 < Real.exp (-A) * (n.minFac : ℝ) := (by rw [← Real.exp_log (by linarith : (0 : ℝ) < (n.minFac : ℝ)), ← Real.exp_add]; exact Real.one_lt_exp_iff.mpr (by linarith)); dsimp only [Y]; nlinarith)
      have hp1_le_X : n.minFac ≤ X := Nat.le_floor (le_of_lt hY_gt); refine hcore.2 ?_
      have hsub : n.primeFactors.filter (· ≤ X) ⊆ (Finset.Icc n.minFac X).filter Nat.Prime := fun q hq ↦ by rcases Finset.mem_filter.mp hq with ⟨hqn, hleX⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hq_all q hqn).2.1, hleX⟩, (hq_all q hqn).1⟩
      have hm2 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (mertens_second_upper hmf3 hp1_le_X)
      have hlog_ub := log_floor_ratio_mn (show 2 ≤ n.minFac by omega) (by decide : 1 ≤ 2) (by norm_num; linarith) hp1_le_X (Nat.floor_le (by positivity))
      have hpred : 1 / ((n.minFac : ℝ) - 1) ≤ (1 / 2) / Real.log (n.minFac : ℝ) := (by have hsq := log_le_sqrt_pred_mn (show 2 ≤ n.minFac by omega); have hsq2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (n.minFac : ℝ) - 1); rw [div_le_div_iff₀ (by linarith) (by linarith : 0 < Real.log (n.minFac : ℝ))]; nlinarith)
      have hdiv : -(A / 2 / Real.log (n.minFac : ℝ)) + (17 / 4) / Real.log (n.minFac : ℝ) + (1 / 2) / Real.log (n.minFac : ℝ) ≤ -(δ / Real.log (n.minFac : ℝ)) := by
        rw [show -(A / 2 / Real.log (n.minFac : ℝ)) + (17 / 4) / Real.log (n.minFac : ℝ) + (1 / 2) / Real.log (n.minFac : ℝ) = (-(A / 2 - 19 / 4)) / Real.log (n.minFac : ℝ) by ring, show -(δ / Real.log (n.minFac : ℝ)) = (-δ) / Real.log (n.minFac : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      norm_num at hlog_ub; linarith
  have h10 := hquad (A := 10) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num); have h11 := hquad (A := 11) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hω_bd : (Real.exp (-11) / 2) * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) < (omega n : ℝ) := (by rw [show (Real.exp (-11) / 2) * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) = (1 / 2) * (Real.exp (-11) * (n.minFac : ℝ) ^ 2) / Real.log (n.minFac : ℝ) by ring]; exact h11.2.1)
  have hrad_bd : (Real.exp (-11) / 2) * (n.minFac : ℝ) ^ 2 < Real.log (radical n : ℝ) := (by rw [show (Real.exp (-11) / 2) * (n.minFac : ℝ) ^ 2 = (1 / 2) * (Real.exp (-11) * (n.minFac : ℝ) ^ 2) by ring]; exact h11.2.2)
  have hn_bd : (41 / 49) * Real.exp (-11) * (n.minFac : ℝ) ^ 2 < Real.log (n : ℝ) := by
    have hlog82 := Real.log_lt_log (by exact_mod_cast pow_pos (Finset.prod_pos fun q hq ↦ (hq_all q hq).1.pos) 82) (show ((radical n : ℝ) ^ 82) < (n : ℝ) ^ 49 by exact_mod_cast odd_perfect_radical_pow_eightytwo_lt_pow_fortynine n hodd hperf)
    rw [Real.log_pow, Real.log_pow] at hlog82; push_cast at hlog82; linarith
  exact ⟨h10.1, hω_bd, hrad_bd, hn_bd⟩

/-- **[Theorem 7 — Quartic `3 ∤ n` Dichotomy]**:
For every odd perfect number `n` with `3 ∤ n`, writing `H = {q ∣ n : v_q(n) ≠ 2}`, either
`p₁ / (2 log p₁) < |H|` or `P₁(n)`, `ω(n)`, and `log rad(n)` grow quartically in `p₁ = n.minFac`. -/
theorem odd_perfect_not_three_dvd_quartic_dichotomy
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n)) :
    let p₁ := n.minFac; let H := n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)
    (p₁ : ℝ) / (2 * Real.log (p₁ : ℝ)) < (H.card : ℝ) ∨ (Real.exp (-104) * (p₁ : ℝ) ^ 4 < (nthLargestPrimeFactor n 1 : ℝ) ∧
       (Real.exp (-104) / 2) * (p₁ : ℝ) ^ 4 / Real.log (p₁ : ℝ) < (omega n : ℝ) ∧ (Real.exp (-104) / 2) * (p₁ : ℝ) ^ 4 < Real.log (radical n : ℝ)) := by
  dsimp only; set H := n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)
  by_cases hH : (n.minFac : ℝ) / (2 * Real.log (n.minFac : ℝ)) < (H.card : ℝ)
  · exact Or.inl hH
  · right; have hH_le : (H.card : ℝ) ≤ (n.minFac : ℝ) / (2 * Real.log (n.minFac : ℝ)) := not_lt.mp hH
    obtain ⟨hmf3, _, hq_all, _, _⟩ := opn_facts_and_abundancy_mn hodd hperf
    have hmf5 : 5 ≤ n.minFac := (by have hn1 : n ≠ 1 := (by intro h1; rw [h1] at hmf3; norm_num at hmf3); have hne3 : n.minFac ≠ 3 := fun h3 ↦ hnot3 (h3 ▸ Nat.minFac_dvd n); have hne4 : n.minFac ≠ 4 := fun h4 ↦ absurd (h4 ▸ Nat.minFac_prime hn1) (by decide); omega)
    have hp5r : (5 : ℝ) ≤ (n.minFac : ℝ) := (by exact_mod_cast hmf5); set Y : ℝ := Real.exp (-104) * (n.minFac : ℝ) ^ 4
    have hcore := norton_small_and_cut_mn hodd hperf (show 0 < Y by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    have hcut : Y < (nthLargestPrimeFactor n 1 : ℝ) ∧ (1 / 2) * Y / Real.log (n.minFac : ℝ) < (omega n : ℝ) ∧ (1 / 2) * Y < Real.log (radical n : ℝ) := by
      have hpow3 : (n.minFac : ℝ) ^ 3 = Real.exp (3 * Real.log (n.minFac : ℝ)) := (by rw [← Real.exp_log (pow_pos (by linarith) 3), Real.log_pow]; norm_num)
      by_cases hsm : 3 * Real.log (n.minFac : ℝ) ≤ 104
      · refine hcore.1 ?_ le_rfl; have h1 : Real.exp (-104) * (n.minFac : ℝ) ^ 3 ≤ 1 := (by rw [hpow3, ← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith))
        have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (n.minFac : ℝ)); linarith [show Y = Real.exp (-104) * (n.minFac : ℝ) ^ 3 * (n.minFac : ℝ) by dsimp only [Y]; ring]
      · have hgt : 104 < 3 * Real.log (n.minFac : ℝ) := not_le.mp hsm; set X : ℕ := ⌊Y⌋₊
        have hY_gt : (n.minFac : ℝ) < Y := (by have h1 : 1 < Real.exp (-104) * (n.minFac : ℝ) ^ 3 := (by rw [hpow3, ← Real.exp_add]; exact Real.one_lt_exp_iff.mpr (by linarith)); have hmul := mul_lt_mul_of_pos_right h1 (by linarith : (0 : ℝ) < (n.minFac : ℝ)); linarith [show Y = Real.exp (-104) * (n.minFac : ℝ) ^ 3 * (n.minFac : ℝ) by dsimp only [Y]; ring])
        have hp1_le_X : n.minFac ≤ X := Nat.le_floor (le_of_lt hY_gt)
        have hmod2 : ∀ q ∈ n.primeFactors, n.factorization q = 2 → q % 3 = 2 := fun q hq hv2 ↦ by
          have hqp := (hq_all q hq).1; have hq3 : q ≠ 3 := fun h ↦ hnot3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
          have hmod0 : q % 3 ≠ 0 := fun h0 ↦ hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
          by_contra hne2; have hm1 : q % 3 = 1 := (by omega)
          have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := (by have hσ : σ 1 n = 2 * n := (by rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf); rw [← hσ, sigma_one_eq_prod_primeFactors hperf.2.ne']; exact Finset.dvd_prod_of_mem _ hq)
          rw [hv2] at hσ_dvd; have hσq : σ 1 (q ^ 2) = q ^ 2 + q + 1 := (by rw [sigma_one_prime_pow hqp]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring)
          set t := q / 3; have hqeq : q = 3 * t + 1 := (by omega); have h3σ : 3 ∣ q ^ 2 + q + 1 := ⟨3 * t ^ 2 + 3 * t + 1, by rw [hqeq]; ring⟩
          exact hnot3 ((Nat.Prime.dvd_mul Nat.prime_three).mp (dvd_trans h3σ (hσq ▸ hσ_dvd)) |>.resolve_left (by decide))
        refine hcore.2 ?_; set S2 := n.primeFactors.filter (fun q ↦ q ≤ X ∧ q % 3 = 2)
        have hcov : ∑ q ∈ n.primeFactors.filter (· ≤ X), (1 : ℝ) / (q : ℝ) ≤ (∑ q ∈ H, (1 : ℝ) / (q : ℝ)) + ∑ q ∈ S2, (1 : ℝ) / (q : ℝ) := by
          have hsub : n.primeFactors.filter (· ≤ X) ⊆ H ∪ S2 := fun q hq ↦ by
            rcases Finset.mem_filter.mp hq with ⟨hqn, hleX⟩; simp only [Finset.mem_union, H, S2, Finset.mem_filter]
            by_cases hv : n.factorization q = 2; · exact Or.inr ⟨hqn, hleX, hmod2 q hqn hv⟩
            · exact Or.inl ⟨hqn, hv⟩
          have hadd := Finset.sum_union_inter (s₁ := H) (s₂ := S2) (f := fun q ↦ (1 : ℝ) / (q : ℝ))
          have hinter_nn : (0 : ℝ) ≤ ∑ q ∈ H ∩ S2, (1 : ℝ) / (q : ℝ) := Finset.sum_nonneg fun q _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg q)
          linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) hsub fun q _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg q)]
        have hH_sum : ∑ q ∈ H, (1 : ℝ) / (q : ℝ) ≤ (1 / 2) / Real.log (n.minFac : ℝ) := by
          calc _ ≤ ∑ _q ∈ H, (1 : ℝ) / (n.minFac : ℝ) := Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (hq_all q (Finset.mem_filter.mp hq).1).2.1)
            _ = (H.card : ℝ) / (n.minFac : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            _ ≤ ((n.minFac : ℝ) / (2 * Real.log (n.minFac : ℝ))) / (n.minFac : ℝ) := div_le_div_of_nonneg_right hH_le (by linarith)
            _ = (1 / 2) / Real.log (n.minFac : ℝ) := by field_simp [show (n.minFac : ℝ) ≠ 0 by linarith]
        have hS2_sum : ∑ q ∈ S2, (1 : ℝ) / (q : ℝ) ≤ Real.log 2 - 13 / Real.log (n.minFac : ℝ) + (23 / 2) / Real.log (n.minFac : ℝ) := by
          have hsub : S2 ⊆ (Finset.Icc n.minFac X).filter (fun q ↦ q.Prime ∧ q % 3 = 2) := fun q hq ↦ by rcases Finset.mem_filter.mp hq with ⟨hqn, hleX, hm2⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hq_all q hqn).2.1, hleX⟩, (hq_all q hqn).1, hm2⟩
          have hm3 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (mertens_mod3_two_upper hmf5 hp1_le_X)
          have hlog_ub := log_floor_ratio_mn (show 2 ≤ n.minFac by omega) (by decide : 1 ≤ 4) (by norm_num; linarith) hp1_le_X (Nat.floor_le (by positivity))
          norm_num [Real.log_four_eq] at hlog_ub; have : (1 / 2) * (2 * Real.log 2 - 26 / Real.log (n.minFac : ℝ)) = Real.log 2 - 13 / Real.log (n.minFac : ℝ) := (by ring); linarith
        have hpred : 1 / ((n.minFac : ℝ) - 1) < (1 / 2) / Real.log (n.minFac : ℝ) := (by have h5 := Real.log_le_sub_one_of_pos (show 0 < (n.minFac : ℝ) / 5 by positivity); rw [Real.log_div (by linarith) (by norm_num)] at h5; have h2log : 2 * Real.log (n.minFac : ℝ) < (n.minFac : ℝ) - 1 := (by linarith [Real.log_five_lt_d9]); rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < (n.minFac : ℝ) - 1) (by linarith : 0 < Real.log (n.minFac : ℝ))]; linarith)
        have hsum_id : (1 / 2) / Real.log (n.minFac : ℝ) + (Real.log 2 - 13 / Real.log (n.minFac : ℝ) + (23 / 2) / Real.log (n.minFac : ℝ)) + (1 / 2) / Real.log (n.minFac : ℝ) = Real.log 2 - (1 / 2) / Real.log (n.minFac : ℝ) := (by ring); linarith
    exact ⟨hcut.1, by rw [show (Real.exp (-104) / 2) * (n.minFac : ℝ) ^ 4 / Real.log (n.minFac : ℝ) = (1 / 2) * Y / Real.log (n.minFac : ℝ) by dsimp only [Y]; ring]; exact hcut.2.1,
      by rw [show (Real.exp (-104) / 2) * (n.minFac : ℝ) ^ 4 = (1 / 2) * Y by dsimp only [Y]; ring]; exact hcut.2.2⟩

/-! ### Block 5 — Exponential Tier C Euler Pinch, High-Exp Tradeoff, & Descartes Anti-Spoof -/

/-- **[Theorem 8 — Exponential Exact Tier C Euler Pinch & High-Exponent Tradeoff]**:
Couples universal quadratic/quartic Norton with Exact Tier C (`20/29`) and `51/19` max-exponent tradeoff. -/
theorem odd_perfect_tierC_exponential_euler_pinch_and_high_exp_tradeoff
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    let p₁ := n.minFac; let H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q); let H_ne2 := n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)
    (n ≤ (radical n) ^ 2 → 10 * Real.exp (-11) * (p₁ : ℝ) ^ 2 < 29 * Real.log (P.p : ℝ) + 113 * Real.log (p₁ : ℝ)) ∧
    (29 * Real.log (P.p : ℝ) + 113 * Real.log (p₁ : ℝ) ≤ 10 * Real.exp (-11) * (p₁ : ℝ) ^ 2 → (radical n) ^ 2 < n) ∧
    (¬ (3 ∣ n) → n ≤ (radical n) ^ 2 → (p₁ : ℝ) / (2 * Real.log (p₁ : ℝ)) < (H_ne2.card : ℝ) ∨ 10 * Real.exp (-104) * (p₁ : ℝ) ^ 4 < 29 * Real.log (P.p : ℝ) + 113 * Real.log (p₁ : ℝ)) ∧
    ∃ q ∈ H, (13 / 38) * Real.exp (-11) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) ≤ (H.card : ℝ) * (n.factorization q : ℝ) + 6 := by
  dsimp only; set p₁ := n.minFac; set H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
  obtain ⟨hmf3, _, _, _, _⟩ := opn_facts_and_abundancy_mn hodd hperf
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := (by exact_mod_cast (show 0 < p₁ by omega)); have hlog_pos := Real.log_pos (by exact_mod_cast (show 1 < p₁ by omega) : (1 : ℝ) < (p₁ : ℝ))
  have htierC_log : n ≤ (radical n) ^ 2 → 20 * (omega n : ℝ) * Real.log (p₁ : ℝ) ≤ 29 * Real.log (P.p : ℝ) + 113 * Real.log (p₁ : ℝ) := fun hfail ↦ by
    have hnat : p₁ ^ (20 * omega n) ≤ P.p ^ 29 * p₁ ^ 113 := (by by_contra hlt; have := (odd_perfect_radical_sq_lt_self_sharp_high_omega n hodd hperf P.p P.α P.m P.hp_prime P.hcop P.hα4 P.hn_eq).1 (not_le.mp hlt); omega)
    have hlog := Real.log_le_log (pow_pos hp1_pos _) (show (p₁ : ℝ) ^ (20 * omega n) ≤ (P.p : ℝ) ^ 29 * (p₁ : ℝ) ^ 113 by exact_mod_cast hnat); rw [Real.log_mul (pow_ne_zero 29 (by exact_mod_cast P.hp_prime.ne_zero)) (pow_ne_zero 113 hp1_pos.ne'), Real.log_pow, Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hω_quad := (odd_perfect_norton_quadratic n hodd hperf).2.1
  have hquad_pinch : n ≤ (radical n) ^ 2 → 10 * Real.exp (-11) * (p₁ : ℝ) ^ 2 < 29 * Real.log (P.p : ℝ) + 113 * Real.log (p₁ : ℝ) := fun hfail ↦ by
    have hmul := mul_lt_mul_of_pos_right hω_quad (show 0 < 20 * Real.log (p₁ : ℝ) by linarith); have : (Real.exp (-11) / 2) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) * (20 * Real.log (p₁ : ℝ)) = 10 * Real.exp (-11) * (p₁ : ℝ) ^ 2 := (by field_simp [hlog_pos.ne']; ring); linarith [htierC_log hfail]
  have hquartic : ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 → (p₁ : ℝ) / (2 * Real.log (p₁ : ℝ)) < (n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)).card ∨ 10 * Real.exp (-104) * (p₁ : ℝ) ^ 4 < 29 * Real.log (P.p : ℝ) + 113 * Real.log (p₁ : ℝ) := fun hnot3 hfail ↦ by
    rcases odd_perfect_not_three_dvd_quartic_dichotomy n hodd hperf hnot3 with hH | ⟨_, hω4, _⟩
    · exact Or.inl hH
    · right; have hmul := mul_lt_mul_of_pos_right hω4 (show 0 < 20 * Real.log (p₁ : ℝ) by linarith); have : (Real.exp (-104) / 2) * (p₁ : ℝ) ^ 4 / Real.log (p₁ : ℝ) * (20 * Real.log (p₁ : ℝ)) = 10 * Real.exp (-104) * (p₁ : ℝ) ^ 4 := (by field_simp [hlog_pos.ne']; ring); linarith [htierC_log hfail]
  have htradeoff : ∃ q ∈ H, (13 / 38) * Real.exp (-11) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) ≤ (H.card : ℝ) * (n.factorization q : ℝ) + 6 := by
    obtain ⟨q, hqH, h51⟩ := (opn_max_exp_lower_of_bigOmega_51_19 n hodd hperf).2.2.2 (kuhnel_omega_ge_six n hodd hperf); have h51r : (13 : ℝ) * (omega n : ℝ) + 38 * (H.card : ℝ) ≤ 19 * (H.card : ℝ) * (n.factorization q : ℝ) + 96 := (by unfold omega; exact_mod_cast h51)
    have hnn : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg _; have h13 : (13 / 38) * Real.exp (-11) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) = (13 / 19) * ((Real.exp (-11) / 2) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ)) := (by ring); exact ⟨q, hqH, by linarith⟩
  exact ⟨hquad_pinch, fun hle ↦ by by_contra hnot; linarith [hquad_pinch (not_lt.mp hnot)], hquartic, htradeoff⟩

/-- **[Theorem 9 — Descartes Anti-Spoof Filter]**:
Descartes' spoof `N = 198585576189` satisfies all quadratic Mertens-Norton bounds and the Tier C
Euler pinch, while strictly failing the high-exponent existence conclusion (`H = ∅`, `¬ Nat.Perfect N`). -/
theorem descartesSpoof_mertens_norton_filter :
    let N := descartesSpoofNat; let H := N.primeFactors.filter (fun q ↦ 2 < N.factorization q)
    N = 198585576189 ∧ N.minFac = 3 ∧ omega N = 6 ∧ nthLargestPrimeFactor N 1 = 61 ∧
    Real.exp (-10) * (N.minFac : ℝ) ^ 2 < (nthLargestPrimeFactor N 1 : ℝ) ∧ (Real.exp (-11) / 2) * (N.minFac : ℝ) ^ 2 / Real.log (N.minFac : ℝ) < (omega N : ℝ) ∧
    (Real.exp (-11) / 2) * (N.minFac : ℝ) ^ 2 < Real.log (radical N : ℝ) ∧ (41 / 49) * Real.exp (-11) * (N.minFac : ℝ) ^ 2 < Real.log (N : ℝ) ∧
    N ≤ (radical N) ^ 2 ∧ 10 * Real.exp (-11) * (N.minFac : ℝ) ^ 2 < 29 * Real.log (61 : ℝ) + 113 * Real.log (N.minFac : ℝ) ∧ H = ∅ ∧ ¬ Nat.Perfect N := by
  dsimp only; obtain ⟨hNeq, _, hmf, hω, _, hrad_le, _, _, hnotperf⟩ := descartesSpoof_tier_C_three_fourths_anti_spoof_filter
  have hrad : radical descartesSpoofNat = 3480477 := (by unfold radical; rw [descartesSpoofNat_primeFactors]; norm_num)
  have hP1 : nthLargestPrimeFactor descartesSpoofNat 1 = 61 := (by have hmem61 : 61 ∈ descartesSpoofNat.primeFactors := (by rw [descartesSpoofNat_primeFactors]; decide); have hge := le_nthLargestPrimeFactor_one_of_mem hmem61; have hmemP1 := nthLargestPrimeFactor_one_mem_primeFactors ⟨61, hmem61⟩; rw [descartesSpoofNat_primeFactors] at hmemP1; simp only [Finset.mem_insert, Finset.mem_singleton] at hmemP1; omega)
  have hH_empty : descartesSpoofNat.primeFactors.filter (fun q ↦ 2 < descartesSpoofNat.factorization q) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro q hq; rw [descartesSpoofNat_primeFactors] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    have hndvd : ∀ r : ℕ, r.Prime → ¬ (r ^ 3 ∣ descartesSpoofNat) → ¬ (2 < descartesSpoofNat.factorization r) := fun r hr hnd hgt ↦ hnd ((hr.pow_dvd_iff_le_factorization (by rw [hNeq]; omega)).mpr (by omega))
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hndvd _ (by norm_num) (by rw [hNeq]; norm_num)
  have hexp10 : Real.exp (-10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num); have hexp11 : Real.exp (-11) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hlog3 : 1 < Real.log (3 : ℝ) := (by linarith [Real.log_three_gt_d9]); have hlog61 : 0 < Real.log (61 : ℝ) := Real.log_pos (by norm_num)
  have hlog_rad : 5 < Real.log (3480477 : ℝ) := (by linarith [show 5 * Real.log (3 : ℝ) ≤ Real.log (3480477 : ℝ) from by rw [show (5 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 5) by rw [Real.log_pow]; norm_num]; exact Real.log_le_log (by positivity) (by norm_num)])
  have hlog_N : 8 < Real.log (198585576189 : ℝ) := (by linarith [show 8 * Real.log (3 : ℝ) ≤ Real.log (198585576189 : ℝ) from by rw [show (8 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 8) by rw [Real.log_pow]; norm_num]; exact Real.log_le_log (by positivity) (by norm_num)])
  exact ⟨hNeq, hmf, hω, hP1, by rw [hmf, hP1]; push_cast; linarith, by rw [hmf, hω]; push_cast; have : (Real.exp (-11) / 2) * (3 : ℝ) ^ 2 / Real.log 3 ≤ 9 / 2 := (by rw [div_le_iff₀ (by linarith)]; nlinarith); linarith, by rw [hmf, hrad]; push_cast; linarith, by rw [hmf, hNeq]; push_cast; linarith, hrad_le, by rw [hmf]; push_cast; linarith, hH_empty, hnotperf⟩

end Strategy.Proofs
