module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Divisors
public import PerfectNumber.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.DrisGlobalValuationInvariant
public import Strategy.Proofs.RestrainedBigOmega
public import Strategy.Proofs.SuperNortonPastenCoupling
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Exponent
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Assumptions.Proofs.Euler
import Strategy.Proofs.BipartiteMonsterOmegaAndMertensKill
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.CyclotomicResidueDensity
import Strategy.Proofs.ExplicitMertensNortonAndMod3Quartic
import Strategy.Proofs.JointRadicalCriticalTwoThirdsWall
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.UnconditionalSelbergSieveSuperNorton
import Strategy.Proofs.UniformAndBoundedExpFiniteness

/-!
# All-Odd-Prime Unconditional Selberg Sieve & Zero-GRH Discharge of `SuperNortonConcentrationStmt`

Historic 100% unconditional, pure-Mathlib `v4.37.0` breakthrough eliminating GRH from the entire
Super-Norton architecture (ZERO GRH, ZERO PNT, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`,
ZERO new global `instance`, ZERO `ℂ`/`LSeries` leakage into public signatures):

1. **Block 1 (`mertens_mod_odd_prime_one_bounds`)**: unconditional two-sided Mertens' second
   theorem for primes `p ≡ 1 (mod r)` for EVERY odd prime `r ≥ 3`, powered by Mathlib's
   `DirichletCharacter.LFunction_apply_one_ne_zero` + discrete Abel summation.
2. **Block 2 (`selberg_L_rankin_lower_bound_general`,
   `opn_odd_prime_dvd_exp_succ_selberg_card_le_of_mertens`,
   `opn_odd_prime_dvd_exp_succ_selberg_card_le`)**: uniform parameterized all-odd-prime Selberg
   sieve (`κ(r) = 2`, `B(r) = 8r + 2`) bounding `#{q ∣ n : q ≤ X ∧ r ∣ v_q(n) + 1} ≤ C_r X / (log p₁)²`.
3. **Block 3 (`unconditional_smooth_super_norton_superpoly`,
   `super_norton_concentration_unconditional`, `unconditional_super_norton_high_exp_norton_scale`)**:
   complete ZERO-GRH discharge of `SuperNortonConcentrationStmt` for ALL `K ≥ 1`, super-polynomial
   growth `exp(c₀ (log p₁)²) < P₁(n), ω(n)` for arbitrary finite odd-prime sets `PS`, and
   unconditional constant-fraction Norton-scale high-exponent count `10⁻⁶ p₁² / log p₁`.
4. **Block 4**: zero-GRH finiteness for polynomial spread / bounded `m`-exponents (unbounded `P.α`),
   zero-GRH upgrades of `SuperNortonPastenCoupling`, Wall 1 (`JointRadicalBoundStmt`) synergy at
   exact quadratic spread `D = 2`, and pure-`ℕ` anti-spoof certification on `descartesSpoofNat`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Discrete Abel Lower Bound & All-Odd-Prime Unconditional Mertens Mod `r` -/

private theorem Icc_insert_right_aops {a b : ℕ} (h : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem sum_Icc_split_aops {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (h1 : a ≤ b + 1) (h2 : b ≤ c) :
    ∑ x ∈ Finset.Icc a c, f x =
      (∑ x ∈ Finset.Icc a b, f x) + ∑ x ∈ Finset.Icc (b + 1) c, f x := by
  rw [show Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c from by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun x h1' h2' ↦ by
      have := (Finset.mem_Icc.mp h1').2; have := (Finset.mem_Icc.mp h2').1; omega)]

private theorem sum_Icc_sub_succ_aops (a N : ℕ) (f : ℕ → ℝ) (h : a ≤ N) :
    ∑ k ∈ Finset.Icc a N, (f (k - 1) - f k) = f (a - 1) - f N := by
  induction N, h using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton]
  | succ m hm ih =>
    rw [Icc_insert_right_aops (by omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]
    ring

private theorem sum_by_parts_Icc_aops (A f : ℕ → ℝ) {a N : ℕ} (haN : a ≤ N) :
    ∑ k ∈ Finset.Icc a N, (A k - A (k - 1)) * f k =
      A N * f N - A (a - 1) * f a + ∑ k ∈ Finset.Ico a N, A k * (f k - f (k + 1)) := by
  induction N, haN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    ring
  | succ m hm ih =>
    rw [Icc_insert_right_aops (by omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel,
      Finset.sum_Ico_succ_top hm]
    ring

/-- Integral-free discrete Abel summation lower bound for inverse-log weights (`3 ≤ a ≤ N`). -/
theorem abel_mertens_sum_inv_lower {A : ℕ → ℝ} {a N : ℕ} {α c₁ c₂ : ℝ}
    (ha : 3 ≤ a) (haN : a ≤ N) (hα : 0 ≤ α)
    (hhi : A (a - 1) ≤ α * Real.log ((a - 1 : ℕ) : ℝ) + c₂)
    (hlo : ∀ k ∈ Finset.Icc a N, α * Real.log (k : ℝ) - c₁ ≤ A k) :
    α * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - (c₁ + c₂ + α) / Real.log (a : ℝ) ≤
      ∑ k ∈ Finset.Icc a N, (A k - A (k - 1)) / Real.log (k : ℝ) := by
  set f : ℕ → ℝ := fun k ↦ 1 / Real.log (k : ℝ)
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk ↦
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hfa : 0 < f a := one_div_pos.mpr (hlog_pos a (by omega))
  have hfN : 0 < f N := one_div_pos.mpr (hlog_pos N (by omega))
  rw [show ∑ k ∈ Finset.Icc a N, (A k - A (k - 1)) / Real.log (k : ℝ) =
      A N * f N - A (a - 1) * f a + ∑ k ∈ Finset.Ico a N, A k * (f k - f (k + 1)) from by
    rw [← sum_by_parts_Icc_aops A f haN]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring]
  have htele_f : ∑ k ∈ Finset.Ico a N, (f k - f (k + 1)) = f a - f N := by
    simpa only [sub_neg_eq_add, neg_add_eq_sub] using Finset.sum_Ico_sub (f := fun k ↦ -f k) haN
  have htele_log : ∑ k ∈ Finset.Ico a N,
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) := by
    rw [Finset.sum_Ico_sub (f := fun k ↦ Real.log (Real.log (k : ℝ))) haN,
      Real.log_div (hlog_pos N (by omega)).ne' (hlog_pos a (by omega)).ne']
  have hAN : α - c₁ * f N ≤ A N * f N := by
    have h1 := mul_le_mul_of_nonneg_right (hlo N (Finset.mem_Icc.mpr ⟨haN, le_rfl⟩)) hfN.le
    have h2 : (α * Real.log (N : ℝ) - c₁) * f N = α - c₁ * f N := by
      dsimp only [f]; field_simp [(hlog_pos N (by omega)).ne']
    linarith
  have hAa : A (a - 1) * f a ≤ α + c₂ * f a := by
    have hlog_le : Real.log ((a - 1 : ℕ) : ℝ) ≤ Real.log (a : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < a - 1 by omega)) (by exact_mod_cast Nat.sub_le a 1)
    have h1 : A (a - 1) ≤ α * Real.log (a : ℝ) + c₂ := by
      have := mul_le_mul_of_nonneg_left hlog_le hα; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hfa.le
    have h3 : (α * Real.log (a : ℝ) + c₂) * f a = α + c₂ * f a := by
      dsimp only [f]; field_simp [(hlog_pos a (by omega)).ne']
    linarith
  have hlog_step : Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - (f a - f N) ≤
      ∑ k ∈ Finset.Ico a N, Real.log (k : ℝ) * (f k - f (k + 1)) := by
    have hterm : ∀ k ∈ Finset.Ico a N,
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
          (f k - f (k + 1)) ≤ Real.log (k : ℝ) * (f k - f (k + 1)) := fun k hk ↦ by
      have hk3 : 3 ≤ k := le_trans ha (Finset.mem_Ico.mp hk).1
      have hu : 0 < Real.log (k : ℝ) := hlog_pos k (by omega)
      have hv : 0 < Real.log ((k + 1 : ℕ) : ℝ) := hlog_pos (k + 1) (by omega)
      have huv : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast Nat.le_succ k)
      have hdf_nn : 0 ≤ f k - f (k + 1) := sub_nonneg.mpr (one_div_le_one_div_of_le hu huv)
      have hloglog : Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
        rw [Real.log_div hv.ne' hu.ne'] at h
        have : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 =
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
          field_simp [hu.ne']
        linarith
      have hdiff_le1 : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have h := Real.log_le_sub_one_of_pos
          (div_pos (by exact_mod_cast Nat.succ_pos k : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk_pos)
        rw [Real.log_div (by exact_mod_cast Nat.succ_ne_zero k) hk_pos.ne'] at h
        have hcast : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']; ring
        have h1k : 1 / (k : ℝ) ≤ 1 := by
          rw [div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by omega)
        linarith
      have hid : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) -
          Real.log (k : ℝ) * (f k - f (k + 1)) =
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (f k - f (k + 1)) := by
        dsimp only [f]; field_simp [hu.ne', hv.ne']
      have hmul_le : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (f k - f (k + 1)) ≤
          1 * (f k - f (k + 1)) := mul_le_mul_of_nonneg_right hdiff_le1 hdf_nn
      linarith
    calc Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - (f a - f N)
        = ∑ k ∈ Finset.Ico a N,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
              (f k - f (k + 1))) := by
          rw [Finset.sum_sub_distrib, htele_log, htele_f]
      _ ≤ ∑ k ∈ Finset.Ico a N, Real.log (k : ℝ) * (f k - f (k + 1)) := Finset.sum_le_sum hterm
  have hsum_lb : α * (Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - (f a - f N)) -
      c₁ * (f a - f N) ≤ ∑ k ∈ Finset.Ico a N, A k * (f k - f (k + 1)) := by
    calc α * (Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - (f a - f N)) - c₁ * (f a - f N)
        ≤ α * (∑ k ∈ Finset.Ico a N, Real.log (k : ℝ) * (f k - f (k + 1))) - c₁ * (f a - f N) := by
          linarith [mul_le_mul_of_nonneg_left hlog_step hα]
      _ = ∑ k ∈ Finset.Ico a N, (α * Real.log (k : ℝ) - c₁) * (f k - f (k + 1)) := by
          rw [← htele_f, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.Ico a N, A k * (f k - f (k + 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (hlo k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, le_of_lt (Finset.mem_Ico.mp hk).2⟩)) ?_
          exact sub_nonneg.mpr (one_div_le_one_div_of_le
            (hlog_pos k (by have := (Finset.mem_Ico.mp hk).1; omega))
            (Real.log_le_log (by exact_mod_cast (show 0 < k by have := (Finset.mem_Ico.mp hk).1; omega))
              (by exact_mod_cast Nat.le_succ k)))
  have hαfN_nn : 0 ≤ α * f N := mul_nonneg hα hfN.le
  rw [show (c₁ + c₂ + α) / Real.log (a : ℝ) = (c₁ + c₂ + α) * f a by dsimp only [f]; ring]
  linarith

/-- Lower mirror of `mertens_prog_upper_bm` for prime subsets selected by a bounded character weight `w`. -/
theorem mertens_prog_lower {R : ℕ → Prop} [DecidablePred R] {w : ℕ → ℝ} {q₀ a N : ℕ} {D B C : ℝ}
    (hq₀ : q₀.Prime) (ha : q₀ + 1 ≤ a) (haN : a ≤ N) (hD : 0 < D) (hwq : w q₀ = 1) (hR_q0 : ¬ R q₀)
    (hw_ne : ∀ p, p.Prime → p ≠ q₀ → w p = if R p then D else 0)
    (hE : ∀ k, 1 ≤ k →
      |∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (w p - 1) * (Real.log (p : ℝ) / (p : ℝ))| ≤ B)
    (hC : (19 / 4 + 2 * B) / D ≤ C) :
    (1 / D) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - C / Real.log (a : ℝ) ≤
      ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ R p), (1 : ℝ) / (p : ℝ) := by
  set M_R : ℕ → ℝ := fun k ↦
    ∑ p ∈ (Finset.Icc 2 k).filter (fun p ↦ p.Prime ∧ R p), Real.log (p : ℝ) / (p : ℝ)
  have hq₀2 : 2 ≤ q₀ := hq₀.two_le
  have hid : ∀ k, q₀ ≤ k →
      D * M_R k = M₁ k +
        (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (w p - 1) * (Real.log (p : ℝ) / (p : ℝ))) -
        Real.log (q₀ : ℝ) / (q₀ : ℝ) := fun k hk ↦ by
    set P := (Finset.Icc 2 k).filter Nat.Prime
    have hqmem : q₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₀2, hk⟩, hq₀⟩
    have hcomb : M₁ k + ∑ p ∈ P, (w p - 1) * (Real.log (p : ℝ) / (p : ℝ)) =
        ∑ p ∈ P, w p * (Real.log (p : ℝ) / (p : ℝ)) := by
      dsimp only [P, M₁]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hcomb, ← Finset.add_sum_erase _ _ hqmem, hwq, one_mul]
    have herase : ∑ p ∈ P.erase q₀, w p * (Real.log (p : ℝ) / (p : ℝ)) = D * M_R k := by
      dsimp only [M_R]
      rw [Finset.mul_sum, show (Finset.Icc 2 k).filter (fun p ↦ p.Prime ∧ R p) =
          (P.erase q₀).filter R from by
        ext p; simp only [P, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hI, hpr, hR⟩ ↦ ⟨⟨fun heq ↦ hR_q0 (heq ▸ hR), hI, hpr⟩, hR⟩,
          fun ⟨⟨_, hI, hpr⟩, hR⟩ ↦ ⟨hI, hpr, hR⟩⟩, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_erase.mp hp with ⟨hpq, hpP⟩
      rw [hw_ne p (Finset.mem_filter.mp hpP).2 hpq]; split_ifs <;> ring
    linarith
  have hsum_eq : ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ R p), (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc a N, (M_R k - M_R (k - 1)) / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1
    have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < k by omega))).ne'
    dsimp only [M_R]
    rw [show Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.filter_insert]
    split_ifs
    · rw [Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega),
        add_sub_cancel_right]
      field_simp
    · rw [sub_self, zero_div]
  rw [hsum_eq]
  have hab := abel_mertens_sum_inv_lower (A := M_R) (α := 1 / D)
    (c₁ := (11 / 4 + B + Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D)
    (c₂ := (1 + B - Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D) (by omega) haN (by positivity)
    (by
      have hm := (mertens_first_bounds (show 2 ≤ a - 1 by omega)).2
      have he := (abs_le.mp (hE (a - 1) (by omega))).2
      have hi := hid (a - 1) (by omega)
      refine le_of_mul_le_mul_left ?_ hD
      rw [show D * (1 / D * Real.log ((a - 1 : ℕ) : ℝ) +
          (1 + B - Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D) =
          Real.log ((a - 1 : ℕ) : ℝ) + (1 + B - Real.log (q₀ : ℝ) / (q₀ : ℝ)) by
        field_simp [hD.ne']]
      linarith)
    (fun k hk ↦ by
      have hk' : q₀ ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1
      have hm := (mertens_first_bounds (show 2 ≤ k by omega)).1
      have he := (abs_le.mp (hE k (by omega))).1
      have hi := hid k hk'
      refine le_of_mul_le_mul_left ?_ hD
      rw [show D * (1 / D * Real.log (k : ℝ) -
          (11 / 4 + B + Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D) =
          Real.log (k : ℝ) - (11 / 4 + B + Real.log (q₀ : ℝ) / (q₀ : ℝ)) by
        field_simp [hD.ne']]
      linarith)
  have hlog_pos := Real.log_pos (by exact_mod_cast (show 1 < a by omega) : (1 : ℝ) < (a : ℝ))
  have hnum : (11 / 4 + B + Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D +
      (1 + B - Real.log (q₀ : ℝ) / (q₀ : ℝ)) / D + 1 / D = (19 / 4 + 2 * B) / D := by ring
  rw [hnum] at hab
  linarith [div_le_div_of_nonneg_right hC hlog_pos.le]

private theorem norm_sum_complex_bounded_mul_antitone_aops {g : ℕ → ℂ} {f : ℕ → ℝ}
    {B_r B_i : ℝ} {a N : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (hBr : 0 ≤ B_r) (hBi : 0 ≤ B_i)
    (hSr : ∀ k, |∑ n ∈ Finset.Icc 1 k, (g n).re| ≤ B_r)
    (hSi : ∀ k, |∑ n ∈ Finset.Icc 1 k, (g n).im| ≤ B_i)
    (hf_nn : ∀ k ∈ Finset.Icc a N, 0 ≤ f k) (hf_anti : ∀ k, a ≤ k → k < N → f (k + 1) ≤ f k) :
    ‖∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)‖ ≤ 2 * (B_r + B_i) * f a := by
  have hre : (∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)).re =
      ∑ k ∈ Finset.Icc a N, (g k).re * f k := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have him : (∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)).im =
      ∑ k ∈ Finset.Icc a N, (g k).im * f k := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  calc ‖∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)‖
      ≤ |(∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)).re| +
        |(∑ k ∈ Finset.Icc a N, g k * (f k : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * B_r * f a + 2 * B_i * f a := by
        rw [hre, him]
        exact add_le_add
          (abs_sum_real_bounded_mul_antitone_le ha haN hBr hSr hf_nn hf_anti)
          (abs_sum_real_bounded_mul_antitone_le ha haN hBi hSi hf_nn hf_anti)
    _ = 2 * (B_r + B_i) * f a := by ring

private theorem vonMangoldt_nonprime_sum_le_aops (N : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), Λ d * w d ≤
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), w (p ^ k) := by
  set S := (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime ∧ IsPrimePow d)
  set P := (Finset.Icc 2 N).filter Nat.Prime
  set T := P.sigma (fun p ↦ Finset.Icc 2 (Nat.log p N))
  rw [(Finset.sum_subset (s₁ := S)
        (fun d hd ↦ by
          rcases Finset.mem_filter.mp hd with ⟨hI, hnp, _⟩
          exact Finset.mem_filter.mpr ⟨hI, hnp⟩)
        fun d hd hnot ↦ by
          rcases Finset.mem_filter.mp hd with ⟨hI, hnp⟩
          rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
            (fun hpp ↦ hnot (Finset.mem_filter.mpr ⟨hI, hnp, hpp⟩)), zero_mul]).symm,
    show ∑ p ∈ P, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), w (p ^ k) =
        ∑ x ∈ T, Real.log (x.1 : ℝ) * w (x.1 ^ x.2) from by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _]
  set emb : ℕ → Σ _ : ℕ, ℕ := fun d ↦ ⟨d.minFac, Nat.log d.minFac d⟩
  have hspec : ∀ d ∈ S, d.minFac ^ Nat.log d.minFac d = d ∧ emb d ∈ T ∧
      Λ d * w d = Real.log ((emb d).1 : ℝ) * w ((emb d).1 ^ (emb d).2) := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hI, hnp, hpp⟩
    rcases (isPrimePow_nat_iff d).mp hpp with ⟨p, k, hp, hk, hpk⟩
    have hmf : d.minFac = p := by rw [← hpk, Nat.pow_minFac hk.ne', hp.minFac_eq]
    have hlogk : Nat.log p d = k := by rw [← hpk, Nat.log_pow hp.one_lt]
    have hpow : d.minFac ^ Nat.log d.minFac d = d := by rw [hmf, hlogk, hpk]
    have hdN : d ≤ N := (Finset.mem_Icc.mp hI).2
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk; exact hnp (hpk ▸ hp)
    refine ⟨hpow, Finset.mem_sigma.mpr (by
      dsimp only [emb]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hmf ▸ hp.two_le, hmf ▸ le_trans (by rw [← hpk]; exact Nat.le_self_pow hk.ne' p) hdN⟩,
          hmf ▸ hp⟩,
        Finset.mem_Icc.mpr ⟨by rw [hmf, hlogk]; exact hk2,
          by rw [hmf]; exact Nat.log_mono_right hdN⟩⟩),
      by dsimp only [emb]; rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hpp, hpow]⟩
  have hinj : Set.InjOn emb S := fun d₁ h₁ d₂ h₂ heq ↦ by
    have hf1 := congrArg Sigma.fst heq
    have hf2 := congrArg Sigma.snd heq
    dsimp only [emb] at hf1 hf2
    calc d₁ = d₁.minFac ^ Nat.log d₁.minFac d₁ := (hspec d₁ h₁).1.symm
      _ = d₂.minFac ^ Nat.log d₂.minFac d₂ := by rw [hf2, hf1]
      _ = d₂ := (hspec d₂ h₂).1
  calc ∑ d ∈ S, Λ d * w d
      = ∑ d ∈ S, Real.log ((emb d).1 : ℝ) * w ((emb d).1 ^ (emb d).2) :=
        Finset.sum_congr rfl fun d hd ↦ (hspec d hd).2.2
    _ = ∑ x ∈ S.image emb, Real.log (x.1 : ℝ) * w (x.1 ^ x.2) :=
        (Finset.sum_image (f := fun x : Σ _ : ℕ, ℕ ↦
          Real.log (x.1 : ℝ) * w (x.1 ^ x.2)) hinj).symm
    _ ≤ ∑ x ∈ T, Real.log (x.1 : ℝ) * w (x.1 ^ x.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩; exact (hspec d hd).2.1)
          fun x hx _ ↦ mul_nonneg
            (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2.one_le))
            (hw _)

private theorem sum_vonMangoldt_le_aops {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, Λ d ≤ (Real.log 4 + 1) * (N : ℝ) := by
  have hI12 : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime (fun d ↦ Λ d), hI12,
    Finset.sum_congr rfl fun p hp ↦ ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hprim : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) ≤ (N : ℝ) * Real.log 4 := by
    have hprod : Real.log ((primorial N : ℕ) : ℝ) =
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [show (Finset.Icc 2 N).filter Nat.Prime = (Finset.range (N + 1)).filter Nat.Prime from by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        exact ⟨fun ⟨⟨_, hN'⟩, hp⟩ ↦ ⟨by omega, hp⟩, fun ⟨hN', hp⟩ ↦ ⟨⟨hp.two_le, by omega⟩, hp⟩⟩]
      unfold primorial; push_cast
      exact Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    rw [← hprod]
    calc _ ≤ Real.log (((4 ^ N : ℕ) : ℝ)) :=
          Real.log_le_log (by exact_mod_cast primorial_pos N)
            (by exact_mod_cast primorial_le_four_pow N)
      _ = (N : ℝ) * Real.log 4 := by push_cast; exact Real.log_pow 4 N
  have hnonpr : ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), Λ d ≤ (N : ℝ) := by
    by_cases hN2 : 2 ≤ N
    · have h1 := vonMangoldt_nonprime_sum_le_aops N (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      simp only [mul_one] at h1
      set Q := (Finset.Icc 2 N).filter (fun p ↦ p.Prime ∧ 2 ≤ Nat.log p N)
      have heqQ : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            Real.log (p : ℝ) * ∑ _k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) =
          ∑ p ∈ Q, Real.log (p : ℝ) * ∑ _k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) :=
        (Finset.sum_subset
          (fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩; exact Finset.mem_filter.mpr ⟨hI, hpr⟩)
          fun p hp hnot ↦ by
            rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
            rw [Finset.Icc_eq_empty (fun h2 ↦ hnot (Finset.mem_filter.mpr ⟨hI, hpr, h2⟩)),
              Finset.sum_empty, mul_zero]).symm
      have h2 : ∑ p ∈ Q, Real.log (p : ℝ) * ∑ _k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) ≤
          (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) * Real.log (N : ℝ) :=
        calc _ ≤ ∑ _p ∈ Q, Real.log (N : ℝ) := Finset.sum_le_sum fun p hp ↦ by
              rcases Finset.mem_filter.mp hp with ⟨_, hpr, _⟩
              simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
              have hle_log : ((Nat.log p N + 1 - 2 : ℕ) : ℝ) ≤ (Nat.log p N : ℝ) := by
                exact_mod_cast (show Nat.log p N + 1 - 2 ≤ Nat.log p N by omega)
              have hpow : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
                rw [← Real.log_pow]
                exact Real.log_le_log (by exact_mod_cast pow_pos hpr.pos _)
                  (by exact_mod_cast Nat.pow_log_le_self p (by omega))
              nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)]
          _ ≤ ∑ _p ∈ Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊, Real.log (N : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun p hp ↦ by
                  rcases Finset.mem_filter.mp hp with ⟨_, hpr, hlog2⟩
                  exact Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (Real.le_sqrt_of_sq_le
                    (by exact_mod_cast (Nat.le_log_iff_pow_le hpr.one_lt (by omega)).mp hlog2))⟩)
                fun _ _ _ ↦ Real.log_nonneg (by exact_mod_cast hN)
          _ = _ := by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hlog_sq : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have h1' := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (N : ℝ) / 2 by positivity)
        rw [Real.log_div (Real.sqrt_pos.mpr hN_pos).ne' (by norm_num)] at h1'
        have hlog : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
          rw [Real.log_sqrt hN_pos.le]; ring
        linarith [Real.log_two_lt_d9]
      have hfl := Nat.floor_le (Real.sqrt_nonneg (N : ℝ))
      have hsq := Real.mul_self_sqrt (Nat.cast_nonneg N)
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]
    · have hN1 : N = 1 := by omega
      subst hN1
      simp only [Finset.Icc_self, Finset.filter_singleton, Nat.not_prime_one, not_false_eq_true,
        ↓reduceIte, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, Nat.cast_one,
        zero_le_one]
  linarith

private theorem norm_M_dirichlet_at_N_aops {χ : ℕ → ℂ} {B_r B_i c₀ : ℝ}
    (hBr : 0 ≤ B_r) (hBi : 0 ≤ B_i) (hc₀ : 0 < c₀)
    (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b) (hχ_norm : ∀ n, ‖χ n‖ ≤ 1)
    (hS_re : ∀ k, |∑ n ∈ Finset.Icc 1 k, (χ n).re| ≤ B_r)
    (hS_im : ∀ k, |∑ n ∈ Finset.Icc 1 k, (χ n).im| ≤ B_i)
    {N : ℕ} (hN : 1 ≤ N) (hT_norm : c₀ ≤ ‖∑ m ∈ Finset.Icc 1 N, χ m / (m : ℂ)‖) :
    ‖∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)‖ ≤
      (2 + 2 * (B_r + B_i) * (Real.log 4 + 2)) / c₀ + 7 / 4 := by
  set T : ℕ → ℂ := fun M ↦ ∑ m ∈ Finset.Icc 1 M, χ m / (m : ℂ)
  set Λsum : ℂ := ∑ d ∈ Finset.Icc 1 N, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)
  have hI12 : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩⟩
  have hdouble : ∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      ∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * T (N / d) := by
    rw [show ∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
          ∑ x ∈ (Finset.Icc 1 N).sigma (fun n ↦ n.divisors),
            χ x.1 * (((Λ x.2 / (x.1 : ℝ)) : ℝ) : ℂ) from by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun n _ ↦ by
          rw [← ArithmeticFunction.vonMangoldt_sum, Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum],
      show ∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * T (N / d) =
          ∑ y ∈ (Finset.Icc 1 N).sigma (fun d ↦ Finset.Icc 1 (N / d)),
            χ (y.1 * y.2) * (((Λ y.1 / ((y.1 * y.2 : ℕ) : ℝ)) : ℝ) : ℂ) from by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        dsimp only [T]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [hχ_mul, Nat.cast_mul, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_natCast, Complex.ofReal_natCast]; ring]
    exact Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 / x.2⟩) (fun y ↦ ⟨y.1 * y.2, y.1⟩)
      (fun x hx ↦ by
        rcases Finset.mem_sigma.mp hx with ⟨hxI, hxd⟩
        rcases Finset.mem_Icc.mp hxI with ⟨h1, hN'⟩
        rcases Nat.mem_divisors.mp hxd with ⟨hdvd, _⟩
        have hd_pos := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hd_le := Nat.le_of_dvd (by omega) hdvd
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, le_trans hd_le hN'⟩,
          Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hN'⟩⟩)
      (fun y hy ↦ by
        rcases Finset.mem_sigma.mp hy with ⟨hyI, hym⟩
        rcases Finset.mem_Icc.mp hyI with ⟨hd1, _⟩
        rcases Finset.mem_Icc.mp hym with ⟨hm1, hmN⟩
        have hpos : 0 < y.1 * y.2 := Nat.mul_pos (by omega) (by omega)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr
            ⟨hpos, le_trans (Nat.mul_le_mul_left y.1 hmN) (Nat.mul_div_le N y.1)⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, hpos.ne'⟩⟩)
      (fun x hx ↦ Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).2).1)
        (heq_of_eq rfl))
      (fun y hy ↦ Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left y.2
        (Finset.mem_Icc.mp (Finset.mem_sigma.mp hy).1).1)))
      (fun x hx ↦ by
        dsimp only; rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).2).1])
  have hS12 : ‖∑ n ∈ Finset.Icc 1 2, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 ≤ Real.log ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    rw [abs_of_nonneg hpos]; push_cast
    have hmul := mul_le_mul_of_nonneg_right (hχ_norm 2) hpos
    push_cast at hmul; linarith [Real.log_two_lt_d9]
  have hS_norm : ‖∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)‖ ≤
      2 + 2 * (B_r + B_i) := by
    by_cases hN3 : 3 ≤ N
    · rw [sum_Icc_split_aops (fun n ↦ χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ))
        (b := 2) (by decide) (by omega)]
      have h3N : ‖∑ n ∈ Finset.Icc 3 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)‖ ≤
          2 * (B_r + B_i) := by
        have hab := norm_sum_complex_bounded_mul_antitone_aops (g := χ)
          (f := fun k ↦ Real.log (k : ℝ) / (k : ℝ)) (by decide) hN3 hBr hBi hS_re hS_im
          (fun k hk ↦ div_nonneg (Real.log_nonneg (by
            exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Icc.mp hk).1; omega)))
            (Nat.cast_nonneg k))
          fun k hk _ ↦ by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            rw [div_le_div_iff₀ hk1_pos hk_pos]
            have hstep := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
            rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hstep
            have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
            have h1 : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by field_simp; ring
            have hlog3 : 1 ≤ Real.log (k : ℝ) := by
              linarith [Real.log_le_log (by norm_num)
                (show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk), Real.log_three_gt_d9]
            have hmul := mul_le_mul_of_nonneg_left hstep hk_pos.le
            rw [hcast] at hmul ⊢; nlinarith
        have hlog3_le1 : Real.log ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ≤ 1 := by
          push_cast; linarith [Real.log_three_lt_d9]
        exact le_trans hab (by nlinarith)
      exact le_trans (norm_add_le _ _) (add_le_add hS12 h3N)
    · rcases (show N = 1 ∨ N = 2 by omega) with rfl | rfl
      · rw [Finset.Icc_self, Finset.sum_singleton]
        simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, norm_zero]
        linarith
      · linarith
  have herr : ‖∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (T (N / d) - T N)‖ ≤
      2 * (B_r + B_i) * (Real.log 4 + 1) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    calc _ ≤ ∑ d ∈ Finset.Icc 1 N,
          ‖(χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (T (N / d) - T N)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, 2 * (B_r + B_i) * (Λ d / (N : ℝ)) :=
          Finset.sum_le_sum fun d hd ↦ by
            rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
            have hTdiff : ‖T (N / d) - T N‖ ≤ 2 * (B_r + B_i) * ((d : ℝ) / (N : ℝ)) := by
              have hle := Nat.div_le_self N d
              have hdiv1 : 1 ≤ N / d := Nat.div_pos hdN (by omega)
              by_cases heq : N / d = N
              · rw [heq, sub_self, norm_zero]; positivity
              · have hsp := sum_Icc_split_aops (fun m ↦ χ m / (m : ℂ)) (a := 1) (b := N / d)
                  (c := N) (by omega) hle
                rw [show T (N / d) - T N =
                    -(∑ m ∈ Finset.Icc (N / d + 1) N, χ m * (((1 / (m : ℝ)) : ℝ) : ℂ)) by
                  dsimp only [T]
                  rw [hsp, show ∑ m ∈ Finset.Icc (N / d + 1) N, χ m / (m : ℂ) =
                      ∑ m ∈ Finset.Icc (N / d + 1) N, χ m * (((1 / (m : ℝ)) : ℝ) : ℂ) from
                    Finset.sum_congr rfl fun m _ ↦ by
                      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
                        mul_one_div]]
                  ring, norm_neg]
                have hab := norm_sum_complex_bounded_mul_antitone_aops (g := χ)
                  (f := fun m ↦ 1 / (m : ℝ)) (a := N / d + 1) (N := N) (by omega) (by omega)
                  hBr hBi hS_re hS_im (fun _ _ ↦ by positivity)
                  (fun m hm _ ↦ one_div_le_one_div_of_le
                    (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast Nat.le_succ m))
                have hlt : (N : ℝ) < (d : ℝ) * (((N / d + 1 : ℕ) : ℝ)) := by
                  exact_mod_cast Nat.lt_mul_div_succ N (by omega)
                exact le_trans hab (mul_le_mul_of_nonneg_left
                  ((div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos (N / d)) hN_pos).mpr
                    (by linarith))
                  (by linarith))
            have hcoef : ‖χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ Λ d / (d : ℝ) := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le)]
              simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ_norm d)
                (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le)
            rw [norm_mul]
            calc _ ≤ (Λ d / (d : ℝ)) * (2 * (B_r + B_i) * ((d : ℝ) / (N : ℝ))) :=
                  mul_le_mul hcoef hTdiff (norm_nonneg _)
                    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le)
              _ = 2 * (B_r + B_i) * (Λ d / (N : ℝ)) := by field_simp
      _ = 2 * (B_r + B_i) * ((∑ d ∈ Finset.Icc 1 N, Λ d) / (N : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_div]
      _ ≤ 2 * (B_r + B_i) * (Real.log 4 + 1) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hN_pos).mpr (sum_vonMangoldt_le_aops hN))
            (by linarith)
  have hΛ_norm : ‖Λsum‖ ≤ (2 + 2 * (B_r + B_i) * (Real.log 4 + 2)) / c₀ := by
    have hEq : T N * Λsum =
        (∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)) -
        ∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (T (N / d) - T N) := by
      rw [hdouble]; dsimp only [Λsum]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    exact (le_div_iff₀ hc₀).mpr (by
      have hmul_le : c₀ * ‖Λsum‖ ≤ 2 + 2 * (B_r + B_i) * (Real.log 4 + 2) :=
        calc c₀ * ‖Λsum‖ ≤ ‖T N‖ * ‖Λsum‖ := mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)
          _ = ‖T N * Λsum‖ := (norm_mul _ _).symm
          _ ≤ ‖∑ n ∈ Finset.Icc 1 N, χ n * (((Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ)‖ +
              ‖∑ d ∈ Finset.Icc 1 N, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (T (N / d) - T N)‖ := by
              rw [hEq]; exact norm_sub_le _ _
          _ ≤ (2 + 2 * (B_r + B_i)) + 2 * (B_r + B_i) * (Real.log 4 + 1) := add_le_add hS_norm herr
          _ = 2 + 2 * (B_r + B_i) * (Real.log 4 + 2) := by ring
      linarith)
  have hM_split : Λsum =
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)) +
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ) := by
    dsimp only [Λsum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
        (fun d ↦ χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)), hI12]
    congr 1
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hnonpr_norm : ‖∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime),
      χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ 7 / 4 := by
    have h1 : ‖∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime),
          χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤
        ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), Λ d * (1 / (d : ℝ)) :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d hd ↦ by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by
          exact_mod_cast (show 0 < d by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le), mul_one_div]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ_norm d)
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le))
    have h2 := vonMangoldt_nonprime_sum_le_aops N (fun d ↦ 1 / (d : ℝ)) (fun _ ↦ by positivity)
    have h3 : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) ≤
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
      Finset.sum_le_sum fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have hgeom : ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) ≤
            1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          by_cases h2k : 2 ≤ Nat.log p N
          · have htele : ((p : ℝ) - 1) *
                ∑ k ∈ Finset.Icc 2 (Nat.log p N), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) =
                1 / (p : ℝ) - 1 / (p : ℝ) ^ Nat.log p N := by
              rw [Finset.mul_sum, show ∑ k ∈ Finset.Icc 2 (Nat.log p N),
                    ((p : ℝ) - 1) * ((1 : ℝ) / ((p ^ k : ℕ) : ℝ)) =
                  ∑ k ∈ Finset.Icc 2 (Nat.log p N),
                    (1 / (p : ℝ) ^ (k - 1) - 1 / (p : ℝ) ^ k) from
                Finset.sum_congr rfl fun k hk ↦ by
                  have hp_ne : (p : ℝ) ≠ 0 := by linarith
                  have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
                    rw [← pow_succ, Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hk).1; omega)]
                  rw [Nat.cast_pow, hpk]; field_simp [hp_ne],
                sum_Icc_sub_succ_aops 2 (Nat.log p N) (fun j ↦ 1 / (p : ℝ) ^ j) h2k,
                show 2 - 1 = 1 from rfl, pow_one]
            refine le_of_mul_le_mul_left ?_ (show 0 < (p : ℝ) - 1 by linarith)
            rw [htele, show ((p : ℝ) - 1) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) = 1 / (p : ℝ) by
              field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]]
            linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ Nat.log p N by positivity]
          · rw [Finset.Icc_eq_empty h2k, Finset.sum_empty]
            exact div_nonneg zero_le_one (by nlinarith)
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hgeom (Real.log_nonneg (by linarith))
    linarith [sum_prime_log_div_mul_pred_lt N]
  rw [show ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
      Λsum - ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime),
        χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ) by rw [hM_split, add_sub_cancel_right]]
  linarith [norm_sub_le Λsum
    (∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ))]

private theorem norm_M_dirichlet_of_norm_ge {χ : ℕ → ℂ} {B_r B_i c₀ : ℝ} {N₀ : ℕ}
    (hBr : 0 ≤ B_r) (hBi : 0 ≤ B_i) (hc₀ : 0 < c₀)
    (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b) (hχ_norm : ∀ n, ‖χ n‖ ≤ 1)
    (hS_re : ∀ k, |∑ n ∈ Finset.Icc 1 k, (χ n).re| ≤ B_r)
    (hS_im : ∀ k, |∑ n ∈ Finset.Icc 1 k, (χ n).im| ≤ B_i)
    (hT_norm : ∀ N, N₀ ≤ N → c₀ ≤ ‖∑ m ∈ Finset.Icc 1 N, χ m / (m : ℂ)‖)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)‖ ≤
      max ((2 + 2 * (B_r + B_i) * (Real.log 4 + 2)) / c₀ + 7 / 4) (M₁ N₀) := by
  by_cases hge : N₀ ≤ N
  · exact le_trans (norm_M_dirichlet_at_N_aops hBr hBi hc₀ hχ_mul hχ_norm hS_re hS_im hN
      (hT_norm N hge)) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    calc ‖∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)‖
        ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            ‖χ p * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum fun p hp ↦ by
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
            have hnn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
                hp_pos.le
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ_norm p) hnn
      _ ≤ M₁ N₀ := by
          unfold M₁
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ ↦
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
              (Nat.cast_nonneg p)
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
          rcases Finset.mem_Icc.mp hI with ⟨h2, hpN⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, by omega⟩, hpr⟩

private theorem abs_sum_dirichlet_char_le {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hχ : χ ≠ 1) (k : ℕ) :
    |∑ n ∈ Finset.Icc 1 k, (χ (n : ZMod r)).re| ≤ (r : ℝ) ∧
    |∑ n ∈ Finset.Icc 1 k, (χ (n : ZMod r)).im| ≤ (r : ℝ) := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hsum_range : ∑ n ∈ Finset.range r, χ (n : ZMod r) = 0 := by
    have hbij : ∑ n ∈ Finset.range r, χ (n : ZMod r) = ∑ a : ZMod r, χ a :=
      Finset.sum_nbij' (fun n ↦ (n : ZMod r)) (fun a ↦ a.val)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
        (fun n hn ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hn))
        (fun a _ ↦ ZMod.natCast_zmod_val a)
        (fun _ _ ↦ rfl)
    rw [hbij]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hsum_Icc_r : ∑ n ∈ Finset.Icc 1 r, χ (n : ZMod r) = 0 := by
    have h1 : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hsum_range
    rw [h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hr0 : (r : ZMod r) = (0 : ZMod r) := by simp only [ZMod.natCast_self]
    rw [hr0]; simpa only [Nat.cast_zero] using hsum_range
  have hper : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, χ (n : ZMod r) =
      ∑ n ∈ Finset.Icc 1 (m % r), χ (n : ZMod r) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hlt : m < r
      · rw [Nat.mod_eq_of_lt hlt]
      · have hrm : r ≤ m := not_lt.mp hlt
        rw [sum_Icc_split_aops (fun n ↦ χ (n : ZMod r)) (a := 1) (b := r) (c := m)
            (by omega) hrm, hsum_Icc_r, zero_add]
        have hshift : ∑ x ∈ Finset.Icc (r + 1) m, χ (x : ZMod r) =
            ∑ n ∈ Finset.Icc 1 (m - r), χ (n : ZMod r) :=
          Finset.sum_nbij' (fun x ↦ x - r) (fun n ↦ n + r)
            (fun x hx ↦ by
              rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun n hn ↦ by
              rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun x hx ↦ by have := (Finset.mem_Icc.mp hx).1; omega)
            (fun _ _ ↦ by omega)
            (fun x hx ↦ by
              have h1 := (Finset.mem_Icc.mp hx).1
              have hcast : (x : ZMod r) = ((x - r : ℕ) : ZMod r) := by
                conv_lhs => rw [show x = (x - r) + r by omega]
                simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
              rw [hcast])
        rw [hshift, ih (m - r) (by omega), show (m - r) % r = m % r from by
          have := Nat.add_mod_right (m - r) r; rw [Nat.sub_add_cancel hrm] at this; exact this.symm]
  have hnorm : ‖∑ n ∈ Finset.Icc 1 k, χ (n : ZMod r)‖ ≤ (r : ℝ) := by
    rw [hper k]
    calc ‖∑ n ∈ Finset.Icc 1 (k % r), χ (n : ZMod r)‖
        ≤ ∑ n ∈ Finset.Icc 1 (k % r), ‖χ (n : ZMod r)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 (k % r), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ DirichletCharacter.norm_le_one χ (n : ZMod r)
      _ = ((k % r : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ (r : ℝ) := by exact_mod_cast (Nat.mod_lt k hr_pos).le
  refine ⟨?_, ?_⟩
  · rw [← Complex.re_sum]; exact le_trans (Complex.abs_re_le_norm _) hnorm
  · rw [← Complex.im_sum]; exact le_trans (Complex.abs_im_le_norm _) hnorm

private theorem norm_LFunction_one_sub_partial_sum_le {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖DirichletCharacter.LFunction χ 1 - ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ)‖ ≤
      4 * (r : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSr : ∀ k : ℕ, |∑ n ∈ Finset.Icc 1 k, (χ (n : ZMod r)).re| ≤ (r : ℝ) :=
    fun k ↦ (abs_sum_dirichlet_char_le hχ k).1
  have hSi : ∀ k : ℕ, |∑ n ∈ Finset.Icc 1 k, (χ (n : ZMod r)).im| ≤ (r : ℝ) :=
    fun k ↦ (abs_sum_dirichlet_char_le hχ k).2
  have hsigma : ∀ s_r : ℝ, 1 < s_r →
      ‖DirichletCharacter.LFunction χ (s_r : ℂ) -
        ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ) ^ (s_r : ℂ)‖ ≤ 4 * (r : ℝ) / (N : ℝ) := by
    intro s_r hs_r
    have hs : 1 < ((s_r : ℂ)).re := by simpa only [Complex.ofReal_re] using hs_r
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    have hsum : Summable (LSeries.term (fun n : ℕ ↦ χ (n : ZMod r)) (s_r : ℂ)) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
    have hterm_eq : ∀ m : ℕ, 1 ≤ m →
        LSeries.term (fun n : ℕ ↦ χ (n : ZMod r)) (s_r : ℂ) m =
          χ (m : ZMod r) / (m : ℂ) ^ (s_r : ℂ) := fun m hm ↦
      LSeries.term_of_ne_zero (by omega) _ _
    have htail_bd : ∀ M : ℕ, N + 1 ≤ M →
        ‖(∑ m ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ ↦ χ (n : ZMod r)) (s_r : ℂ) m) -
          ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ) ^ (s_r : ℂ)‖ ≤ 4 * (r : ℝ) / (N : ℝ) := by
      intro M hM
      have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hsplit : ∑ m ∈ Finset.range (M + 1),
            LSeries.term (fun n : ℕ ↦ χ (n : ZMod r)) (s_r : ℂ) m =
          (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ) ^ (s_r : ℂ)) +
          ∑ m ∈ Finset.Icc (N + 1) M, χ (m : ZMod r) * (((1 / (m : ℝ) ^ s_r) : ℝ) : ℂ) := by
        rw [hrange, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          LSeries.term_zero, zero_add,
          sum_Icc_split_aops _ (a := 1) (b := N) (c := M) (by omega) (by omega)]
        congr 1
        · exact Finset.sum_congr rfl fun m hm ↦ hterm_eq m (Finset.mem_Icc.mp hm).1
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [hterm_eq m (by have := (Finset.mem_Icc.mp hm).1; omega),
            Complex.ofReal_div, Complex.ofReal_one,
            Complex.ofReal_cpow (Nat.cast_nonneg m), Complex.ofReal_natCast, mul_one_div]
      rw [hsplit, add_sub_cancel_left]
      have hab := norm_sum_complex_bounded_mul_antitone_aops
        (g := fun m ↦ χ (m : ZMod r)) (f := fun m ↦ 1 / (m : ℝ) ^ s_r)
        (a := N + 1) (N := M) (by omega) hM (Nat.cast_nonneg r) (Nat.cast_nonneg r) hSr hSi
        (fun m _ ↦ by positivity)
        (fun m hm _ ↦ one_div_le_one_div_of_le
          (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) s_r)
          (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_succ m) (by linarith)))
      have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ s_r := by
        have h1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
        have h2 : ((N + 1 : ℕ) : ℝ) ^ (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ s_r :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N + 1 by omega)) hs_r.le
        rw [Real.rpow_one] at h2; exact le_trans h1 h2
      have hdiv : 1 / ((N + 1 : ℕ) : ℝ) ^ s_r ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos hN_le
      calc ‖∑ m ∈ Finset.Icc (N + 1) M, χ (m : ZMod r) * (((1 / (m : ℝ) ^ s_r) : ℝ) : ℂ)‖
          ≤ 2 * ((r : ℝ) + (r : ℝ)) * (1 / ((N + 1 : ℕ) : ℝ) ^ s_r) := hab
        _ ≤ 2 * ((r : ℝ) + (r : ℝ)) * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 4 * (r : ℝ) / (N : ℝ) := by ring
    have htend : Filter.Tendsto
        (fun M : ℕ ↦ ‖(∑ m ∈ Finset.range (M + 1),
            LSeries.term (fun n : ℕ ↦ χ (n : ZMod r)) (s_r : ℂ) m) -
          ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ) ^ (s_r : ℂ)‖)
        Filter.atTop
        (nhds ‖LSeries (fun n : ℕ ↦ χ (n : ZMod r)) (s_r : ℂ) -
          ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ) ^ (s_r : ℂ)‖) := by
      have h1 : Filter.Tendsto
          (fun M : ℕ ↦ ∑ m ∈ Finset.range (M + 1),
            LSeries.term (fun n : ℕ ↦ χ (n : ZMod r)) (s_r : ℂ) m)
          Filter.atTop (nhds (LSeries (fun n : ℕ ↦ χ (n : ZMod r)) (s_r : ℂ))) :=
        hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      exact (h1.sub tendsto_const_nhds).norm
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N + 1, htail_bd⟩)
  let seqR : ℕ → ℝ := fun k ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)
  let seq : ℕ → ℂ := fun k ↦ Complex.ofReal (seqR k)
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds (1 : ℂ)) := by
    have hreal : Filter.Tendsto seqR Filter.atTop (nhds ((1 : ℝ) + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hreal
    have hc : Filter.Tendsto (Complex.ofReal ∘ seqR) Filter.atTop (nhds (Complex.ofReal 1)) :=
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hreal
    rw [Complex.ofReal_one] at hc
    exact hc
  have hL_tend : Filter.Tendsto (fun k : ℕ ↦ DirichletCharacter.LFunction χ (seq k))
      Filter.atTop (nhds (DirichletCharacter.LFunction χ 1)) :=
    ((DirichletCharacter.differentiable_LFunction hχ).continuous.continuousAt).tendsto.comp hseq_tend
  have hS_tend : Filter.Tendsto
      (fun k : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ) ^ (seq k))
      Filter.atTop
      (nhds (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ))) := by
    refine tendsto_finsetSum _ fun m hm ↦ ?_
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    have hpow_tend : Filter.Tendsto (fun k : ℕ ↦ (m : ℂ) ^ (seq k))
        Filter.atTop (nhds ((m : ℂ) ^ (1 : ℂ))) :=
      (continuousAt_const_cpow hm_ne).tendsto.comp hseq_tend
    rw [Complex.cpow_one] at hpow_tend
    exact tendsto_const_nhds.div hpow_tend hm_ne
  exact le_of_tendsto (hL_tend.sub hS_tend).norm (Filter.Eventually.of_forall fun k ↦
    hsigma (seqR k) (by dsimp only [seqR]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))

/-- **[Block 1 — All-Odd-Prime Unconditional Two-Sided Mertens' Second Theorem (`p ≡ 1 (mod r)`)]**:
For EVERY odd prime `r ≥ 3`, there exists an unconditional constant `C_r > 0` (ZERO GRH!) such that
for all `r + 1 ≤ a ≤ N`,
`(1 / (r - 1)) * log(log N / log a) - C_r / log a ≤ ∑_{a ≤ p ≤ N, p ≡ 1 [r]} 1/p ≤ (1 / (r - 1)) * log(log N / log a) + C_r / log a`. -/
theorem mertens_mod_odd_prime_one_bounds {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ a N : ℕ, r + 1 ≤ a → a ≤ N →
      (1 / ((r : ℝ) - 1)) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) -
          C_r / Real.log (a : ℝ) ≤
        ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % r = 1), (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % r = 1), (1 : ℝ) / (p : ℝ) ≤
        (1 / ((r : ℝ) - 1)) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) +
          C_r / Real.log (a : ℝ) := by
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact (1 < r) := ⟨hr.one_lt⟩
  have : NeZero (Monoid.exponent (ZMod r)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  set S_nt : Finset (DirichletCharacter ℂ r) := Finset.univ.erase 1
  have hchar_bd : ∀ χ ∈ S_nt, ∃ B_χ : ℝ, 0 ≤ B_χ ∧ ∀ k : ℕ, 1 ≤ k →
      |∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
        (χ (p : ZMod r)).re * (Real.log (p : ℝ) / (p : ℝ))| ≤ B_χ := by
    intro χ hχ_mem
    have hχ : χ ≠ 1 := (Finset.mem_erase.mp hχ_mem).1
    have hL_ne : DirichletCharacter.LFunction χ 1 ≠ 0 :=
      DirichletCharacter.LFunction_apply_one_ne_zero hχ
    have hL_pos : 0 < ‖DirichletCharacter.LFunction χ 1‖ := norm_pos_iff.mpr hL_ne
    set c_χ : ℝ := ‖DirichletCharacter.LFunction χ 1‖ / 2
    have hc_pos : 0 < c_χ := half_pos hL_pos
    set N_χ : ℕ := Nat.ceil (8 * (r : ℝ) / ‖DirichletCharacter.LFunction χ 1‖) + 1
    have hT_ge : ∀ N : ℕ, N_χ ≤ N → c_χ ≤ ‖∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ)‖ := by
      intro N hN
      have hN1 : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hN
      have herr := norm_LFunction_one_sub_partial_sum_le hχ hN1
      have hN_gt : 8 * (r : ℝ) / ‖DirichletCharacter.LFunction χ 1‖ < (N : ℝ) := by
        have h1 : 8 * (r : ℝ) / ‖DirichletCharacter.LFunction χ 1‖ ≤
            (Nat.ceil (8 * (r : ℝ) / ‖DirichletCharacter.LFunction χ 1‖) : ℝ) := Nat.le_ceil _
        have h2 : (N_χ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        dsimp only [N_χ] at h2
        push_cast at h2; linarith
      have h4r : 4 * (r : ℝ) / (N : ℝ) ≤ c_χ := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        have hmul := (div_lt_iff₀ hL_pos).mp hN_gt
        dsimp only [c_χ]; linarith
      have htri := norm_sub_norm_le (DirichletCharacter.LFunction χ 1)
        (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod r) / (m : ℂ))
      dsimp only [c_χ] at h4r ⊢; linarith
    set B_χ : ℝ := max ((2 + 2 * ((r : ℝ) + (r : ℝ)) * (Real.log 4 + 2)) / c_χ + 7 / 4) (M₁ N_χ)
    have hB_nn : 0 ≤ B_χ := by
      refine le_trans ?_ (le_max_left _ _)
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    refine ⟨B_χ, hB_nn, fun k hk ↦ ?_⟩
    have hdir := norm_M_dirichlet_of_norm_ge (χ := fun n ↦ χ (n : ZMod r))
      (B_r := (r : ℝ)) (B_i := (r : ℝ)) (c₀ := c_χ) (N₀ := N_χ)
      (Nat.cast_nonneg r) (Nat.cast_nonneg r) hc_pos
      (fun a b ↦ by rw [Nat.cast_mul, map_mul])
      (fun n ↦ DirichletCharacter.norm_le_one χ (n : ZMod r))
      (fun m ↦ (abs_sum_dirichlet_char_le hχ m).1)
      (fun m ↦ (abs_sum_dirichlet_char_le hχ m).2)
      hT_ge hk
    have hre_eq : (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
          χ (p : ZMod r) * (((Real.log (p : ℝ) / (p : ℝ)) : ℝ) : ℂ)).re =
        ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
          (χ (p : ZMod r)).re * (Real.log (p : ℝ) / (p : ℝ)) := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [← hre_eq]
    exact le_trans (Complex.abs_re_le_norm _) hdir
  set B_tot : ℝ := ∑ χ ∈ S_nt, if h : χ ∈ S_nt then Classical.choose (hchar_bd χ h) else 0
  have hB_tot_nn : 0 ≤ B_tot := Finset.sum_nonneg fun χ hχ ↦ by
    rw [dite_eq_left hχ]; exact (Classical.choose_spec (hchar_bd χ hχ)).1
  set w : ℕ → ℝ := fun n ↦ 1 + ∑ χ ∈ S_nt, (χ (n : ZMod r)).re
  have hwr : w r = 1 := by
    dsimp only [w]
    have h0 : ∑ χ ∈ S_nt, (χ (r : ZMod r)).re = 0 :=
      Finset.sum_eq_zero fun χ _ ↦ by
        rw [ZMod.natCast_self, MulChar.map_zero, Complex.zero_re]
    linarith
  have hw_ne : ∀ p : ℕ, p.Prime → p ≠ r →
      w p = if p % r = 1 then ((r : ℝ) - 1) else 0 := by
    intro p hp hpr
    have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
    have hunit : IsUnit (p : ZMod r) := (ZMod.isUnit_iff_coprime p r).mpr hcop
    have hone : (1 : DirichletCharacter ℂ r) (p : ZMod r) = 1 := MulChar.one_apply hunit
    have hsum_all : (1 : ℂ) + ∑ χ ∈ S_nt, χ (p : ZMod r) =
        ∑ χ : DirichletCharacter ℂ r, χ (p : ZMod r) := by
      rw [← hone]
      exact Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ r ↦ χ (p : ZMod r))
        (Finset.mem_univ 1)
    have horth := DirichletCharacter.sum_characters_eq ℂ (p : ZMod r)
    have hiff : (p : ZMod r) = 1 ↔ p % r = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr.one_lt]
    have hw_re : w p = ((1 : ℂ) + ∑ χ ∈ S_nt, χ (p : ZMod r)).re := by
      dsimp only [w]; rw [Complex.add_re, Complex.one_re, Complex.re_sum]
    rw [hw_re, hsum_all, horth, Nat.totient_prime hr]
    by_cases hm : p % r = 1
    · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, Complex.natCast_re,
        Nat.cast_sub hr.one_le, Nat.cast_one]
    · rw [ite_eq_right (fun h ↦ hm (hiff.mp h)), ite_eq_right hm, Complex.zero_re]
  have hE_bd : ∀ k : ℕ, 1 ≤ k →
      |∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (w p - 1) * (Real.log (p : ℝ) / (p : ℝ))| ≤ B_tot := by
    intro k hk
    have hrew : ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (w p - 1) * (Real.log (p : ℝ) / (p : ℝ)) =
        ∑ χ ∈ S_nt, ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
          (χ (p : ZMod r)).re * (Real.log (p : ℝ) / (p : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [w]; rw [add_sub_cancel_left, Finset.sum_mul]
    rw [hrew]
    calc |∑ χ ∈ S_nt, ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
            (χ (p : ZMod r)).re * (Real.log (p : ℝ) / (p : ℝ))|
        ≤ ∑ χ ∈ S_nt, |∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
            (χ (p : ZMod r)).re * (Real.log (p : ℝ) / (p : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ B_tot := Finset.sum_le_sum fun χ hχ ↦ by
          rw [dite_eq_left hχ]; exact (Classical.choose_spec (hchar_bd χ hχ)).2 k hk
  have hD_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have hr3R : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    linarith
  set C_r : ℝ := max 1 ((19 / 4 + 2 * B_tot) / ((r : ℝ) - 1))
  have hCr_pos : 0 < C_r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCr_ge : (19 / 4 + 2 * B_tot) / ((r : ℝ) - 1) ≤ C_r := le_max_right _ _
  refine ⟨C_r, hCr_pos, fun a N ha haN ↦ ⟨?_, ?_⟩⟩
  · exact mertens_prog_lower (R := fun p ↦ p % r = 1) (w := w) (q₀ := r)
      hr ha haN hD_pos hwr (by rw [Nat.mod_self]; omega) hw_ne hE_bd hCr_ge
  · exact mertens_prog_upper_bm (R := fun p ↦ p % r = 1) (w := w) (q₀ := r)
      hr ha haN hD_pos hwr (by rw [Nat.mod_self]; omega) hw_ne hE_bd hCr_ge

/-! ### Block 2 — Uniform Parameterized All-Odd-Prime Selberg Sieve (`κ(r) = 2`, `B(r) = 8r + 2`) -/

private theorem exp_sub_one_le_two_mul_aops {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ 2 * t := by
  by_cases hhalf : t ≤ 1 / 2
  · have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    rw [Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
    rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at hmul
    have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
    have hle : Real.exp t * (1 - t) ≤ (1 + 2 * t) * (1 - t) := by linarith
    have hexp : Real.exp t ≤ 1 + 2 * t := le_of_mul_le_mul_right hle (by linarith)
    linarith
  · push Not at hhalf
    set u : ℝ := t / 6
    set w : ℝ := 1 / 6 - u
    have hw0 : 0 ≤ w := by dsimp only [w, u]; linarith
    have hw1 : w ≤ 1 / 12 := by dsimp only [w, u]; linarith
    have h1u_pos : 0 < 1 - u := by dsimp only [u]; linarith
    have h1u : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    rw [Real.exp_neg] at h1u
    have hpow : (1 - u) ^ 6 ≤ (Real.exp u)⁻¹ ^ 6 := pow_le_pow_left₀ h1u_pos.le h1u 6
    have hexp6 : (Real.exp u)⁻¹ ^ 6 = (Real.exp t)⁻¹ := by
      rw [inv_pow, ← Real.exp_natCast_mul]
      congr 1; dsimp only [u]; norm_num; ring
    rw [hexp6] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos t).le
    rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at hmul
    have h1u_eq : 1 - u = 5 / 6 + w := by dsimp only [w, u]; ring
    have h2t_eq : 1 + 2 * t = 3 - 12 * w := by dsimp only [w, u]; ring
    have hpow_ge : (5 / 6 : ℝ) ^ 6 + 6 * (5 / 6 : ℝ) ^ 5 * w ≤ (5 / 6 + w) ^ 6 := by
      have hdiff : (5 / 6 + w) ^ 6 - ((5 / 6 : ℝ) ^ 6 + 6 * (5 / 6 : ℝ) ^ 5 * w) =
          15 * (5 / 6 : ℝ) ^ 4 * w ^ 2 + 20 * (5 / 6 : ℝ) ^ 3 * w ^ 3 +
          15 * (5 / 6 : ℝ) ^ 2 * w ^ 4 + 6 * (5 / 6 : ℝ) * w ^ 5 + w ^ 6 := by ring
      have hnn : 0 ≤ 15 * (5 / 6 : ℝ) ^ 4 * w ^ 2 + 20 * (5 / 6 : ℝ) ^ 3 * w ^ 3 +
          15 * (5 / 6 : ℝ) ^ 2 * w ^ 4 + 6 * (5 / 6 : ℝ) * w ^ 5 + w ^ 6 := by positivity
      linarith
    have hprod_ge : 1 ≤ ((5 / 6 : ℝ) ^ 6 + 6 * (5 / 6 : ℝ) ^ 5 * w) * (3 - 12 * w) := by
      have hrew : ((5 / 6 : ℝ) ^ 6 + 6 * (5 / 6 : ℝ) ^ 5 * w) * (3 - 12 * w) =
          3 * (5 / 6 : ℝ) ^ 6 + (5 / 6 : ℝ) ^ 5 * w * (8 - 72 * w) := by ring
      rw [hrew]
      have h8w : 0 ≤ (5 / 6 : ℝ) ^ 5 * w * (8 - 72 * w) := by nlinarith
      norm_num at h8w ⊢; linarith
    have hprod : 1 ≤ (1 - u) ^ 6 * (1 + 2 * t) := by
      rw [h1u_eq, h2t_eq]
      exact le_trans hprod_ge (mul_le_mul_of_nonneg_right hpow_ge (by linarith))
    have hle : Real.exp t * (1 - u) ^ 6 ≤ (1 + 2 * t) * (1 - u) ^ 6 := by linarith
    have hexp : Real.exp t ≤ 1 + 2 * t := le_of_mul_le_mul_right hle (pow_pos h1u_pos 6)
    linarith

private theorem one_lt_log_three_aops : (1 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at hlog

private theorem half_lt_log_two_aops : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem prime_prod_pos_aops {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    0 < ∏ ℓ ∈ S, ℓ :=
  Finset.prod_pos fun ℓ hℓ ↦ (hS ℓ hℓ).pos

private theorem coprime_prime_prod_of_notMem_aops {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ ℓ ∈ S, ℓ.Prime) (hnot : p ∉ S) :
    Nat.Coprime p (∏ ℓ ∈ S, ℓ) :=
  Nat.Coprime.prod_right fun ℓ hℓ ↦
    (Nat.coprime_primes hp (hS ℓ hℓ)).mpr fun heq ↦ hnot (heq ▸ hℓ)

private theorem primeFactors_prod_primes_aops {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    (∏ ℓ ∈ S, ℓ).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.primeFactors_one]
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    rw [Finset.prod_insert hp,
      Nat.primeFactors_mul hp_pr.ne_zero (prime_prod_pos_aops hS_pr).ne',
      hp_pr.primeFactors, ih hS_pr, Finset.singleton_union]

private theorem squarefree_prod_primes_aops {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    Squarefree (∏ ℓ ∈ S, ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact squarefree_one
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul (coprime_prime_prod_of_notMem_aops hp_pr hS_pr hp)).mpr
      ⟨hp_pr.squarefree, ih hS_pr⟩

private theorem prod_primeFactors_eq_self_of_dvd_prod_primes_aops {P_set : Finset ℕ}
    (hP : ∀ ℓ ∈ P_set, ℓ.Prime) {d : ℕ} (hd : d ∣ ∏ ℓ ∈ P_set, ℓ) :
    0 < d ∧ Squarefree d ∧ d.primeFactors ⊆ P_set ∧ ∏ ℓ ∈ d.primeFactors, ℓ = d := by
  have hP_pos := prime_prod_pos_aops hP
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hP_pos
  have hd_sf : Squarefree d := (squarefree_prod_primes_aops hP).squarefree_of_dvd hd
  have hsub : d.primeFactors ⊆ P_set := by
    rw [← primeFactors_prod_primes_aops hP]
    exact Nat.primeFactors_mono hd hP_pos.ne'
  have hprod : ∏ ℓ ∈ d.primeFactors, ℓ = d := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have h1 : 1 ≤ d.factorization ℓ :=
      (hℓ_pr.dvd_iff_one_le_factorization hd_pos.ne').mp (Nat.dvd_of_mem_primeFactors hℓ)
    have hle1 : d.factorization ℓ ≤ 1 := by
      by_contra hgt
      have hsq : ℓ * ℓ ∣ d := by
        rw [← sq]
        exact (hℓ_pr.pow_dvd_iff_le_factorization hd_pos.ne').mpr (by omega)
      exact hℓ_pr.ne_one (Nat.isUnit_iff.mp (hd_sf ℓ hsq))
    have heq : d.factorization ℓ = 1 := by omega
    rw [heq, pow_one]
  exact ⟨hd_pos, hd_sf, hsub, hprod⟩

private theorem primeFactors_prod_mul_of_coprime_aops (φ : ℕ → ℝ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    ∏ ℓ ∈ (a * b).primeFactors, φ ℓ =
      (∏ ℓ ∈ a.primeFactors, φ ℓ) * (∏ ℓ ∈ b.primeFactors, φ ℓ) := by
  have hdisj : Disjoint a.primeFactors b.primeFactors :=
    Finset.disjoint_left.mpr fun _ hpa hpb ↦
      (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa)
          (Nat.dvd_of_mem_primeFactors hpb))
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]

private theorem sum_divisors_prod_primes_aops {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (h : ℕ → ℝ) (h1 : h 1 = 1)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → h (a * b) = h a * h b) :
    ∑ d ∈ (∏ ℓ ∈ S, ℓ).divisors, h d = ∏ ℓ ∈ S, (1 + h ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton, h1]
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    set M : ℕ := ∏ ℓ ∈ S, ℓ
    have hM_pos : 0 < M := prime_prod_pos_aops hS_pr
    have hcop : Nat.Coprime p M := coprime_prime_prod_of_notMem_aops hp_pr hS_pr hp
    have hdiv_eq : (p * M).divisors = M.divisors ∪ M.divisors.image (p * ·) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hdvd, _⟩
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨k, rfl⟩
          exact Or.inr ⟨k, ⟨(Nat.mul_dvd_mul_iff_left hp_pr.pos).mp hdvd, hM_pos.ne'⟩, rfl⟩
        · exact Or.inl
            ⟨(hp_pr.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdvd, hM_pos.ne'⟩
      · rintro (⟨hdM, _⟩ | ⟨k, ⟨hkM, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hdM p, mul_ne_zero hp_pr.ne_zero hM_pos.ne'⟩
        · exact ⟨mul_dvd_mul_left p hkM, mul_ne_zero hp_pr.ne_zero hM_pos.ne'⟩
    have hdisj : Disjoint M.divisors (M.divisors.image (p * ·)) := by
      refine Finset.disjoint_left.mpr fun d hdM hdImg ↦ ?_
      rcases Finset.mem_image.mp hdImg with ⟨k, _, rfl⟩
      exact hp_pr.not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p)
          (dvd_trans (dvd_mul_right p k) (Nat.mem_divisors.mp hdM).1))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ heq ↦ Nat.eq_of_mul_eq_mul_left hp_pr.pos heq)]
    have hsum_mul : ∑ d ∈ M.divisors, h (p * d) = h p * ∑ d ∈ M.divisors, h d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ M := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd_dvd hM_pos).ne'
      exact hmul p d hp_pr.ne_zero hd0 (hcop.coprime_dvd_right hd_dvd)
    rw [hsum_mul, ih hS_pr]
    ring

/-- **[Block 2 — T1 (Uniform Parameterized All-Odd-Prime Rankin Lower Bound on `L(z)`)]**:
For EVERY odd prime `r ≥ 3`, `1 ≤ z`, `B := 8 * r + 2`, `y := ⌊z^(1/B)⌋₊`,
`ω_loc ℓ := if ℓ % r = 1 then r else 1`, and any finite prime set `P_set` of primes `≥ r + 1`
containing all primes in `[r + 1, y]`,
`(1 / 2) * exp(∑_{r+1 ≤ ℓ ≤ y} ω_loc(ℓ) / ℓ) ≤ ∑_{d ∣ ∏ P_set, d ≤ z} ∏_{ℓ ∣ d} ω_loc(ℓ) / (ℓ - ω_loc(ℓ))`. -/
theorem selberg_L_rankin_lower_bound_general {r z : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hz : 1 ≤ z)
    {P_set : Finset ℕ} (hP : ∀ ℓ ∈ P_set, ℓ.Prime ∧ r + 1 ≤ ℓ)
    (hsub : (Finset.Icc (r + 1) ⌊(z : ℝ) ^ ((1 : ℝ) / ((8 * r + 2 : ℕ) : ℝ))⌋₊).filter Nat.Prime ⊆ P_set) :
    let ω_loc : ℕ → ℕ := fun ℓ ↦ if ℓ % r = 1 then r else 1
    let y := ⌊(z : ℝ) ^ ((1 : ℝ) / ((8 * r + 2 : ℕ) : ℝ))⌋₊
    let D := (∏ ℓ ∈ P_set, ℓ).divisors.filter (· ≤ z)
    (1 / 2 : ℝ) * Real.exp
      (∑ ℓ ∈ (Finset.Icc (r + 1) y).filter Nat.Prime, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) ≤
      ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := by
  dsimp only
  set B : ℕ := 8 * r + 2
  set ω_loc : ℕ → ℕ := fun ℓ ↦ if ℓ % r = 1 then r else 1
  set y : ℕ := ⌊(z : ℝ) ^ ((1 : ℝ) / (B : ℝ))⌋₊
  set Q : Finset ℕ := (Finset.Icc (r + 1) y).filter Nat.Prime
  set M : ℕ := ∏ ℓ ∈ Q, ℓ
  set P : ℕ := ∏ ℓ ∈ P_set, ℓ
  set D : Finset ℕ := P.divisors.filter (· ≤ z)
  set g : ℕ → ℝ := fun d ↦ ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  have hP_pr : ∀ ℓ ∈ P_set, ℓ.Prime := fun ℓ hℓ ↦ (hP ℓ hℓ).1
  have hQ_pr : ∀ ℓ ∈ Q, ℓ.Prime := fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
  have hP_pos : 0 < P := prime_prod_pos_aops hP_pr
  have hM_pos : 0 < M := prime_prod_pos_aops hQ_pr
  have hω_lt : ∀ ℓ ∈ P_set, 0 < ω_loc ℓ ∧ ω_loc ℓ < ℓ := fun ℓ hℓ ↦ by
    have hge := (hP ℓ hℓ).2; dsimp only [ω_loc]; split_ifs <;> omega
  have hg_pos : ∀ d, d ∣ P → 0 < g d := fun d hd ↦ by
    obtain ⟨_, _, hsubd, _⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_aops hP_pr hd
    refine Finset.prod_pos fun ℓ hℓ ↦ div_pos (Nat.cast_pos.mpr (hω_lt ℓ (hsubd hℓ)).1) ?_
    have hlt : (ω_loc ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hω_lt ℓ (hsubd hℓ)).2
    linarith
  have hM_dvd_P : M ∣ P := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hDM_sub : M.divisors.filter (· ≤ z) ⊆ D := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hdM, hdz⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hdM).1 hM_dvd_P, hP_pos.ne'⟩, hdz⟩
  suffices hM_lb : (1 / 2 : ℝ) * Real.exp (∑ ℓ ∈ Q, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) ≤
      ∑ d ∈ M.divisors.filter (· ≤ z), g d by
    exact le_trans hM_lb (Finset.sum_le_sum_of_subset_of_nonneg hDM_sub fun d hd _ ↦
      (hg_pos d (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1).le)
  by_cases hyr : y < r + 1
  · have hQ_emp : Q = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ℓ hℓ; have := (Finset.mem_Icc.mp hℓ).1; have := (Finset.mem_Icc.mp hℓ).2; omega
    rw [hQ_emp, Finset.sum_empty, Real.exp_zero, mul_one]
    have h1M : 1 ∈ M.divisors.filter (· ≤ z) :=
      Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hM_pos.ne', hz⟩
    have hg1 : g 1 = 1 := by simp only [g, Nat.primeFactors_one, Finset.prod_empty]
    have hge1 : 1 ≤ ∑ d ∈ M.divisors.filter (· ≤ z), g d := by
      rw [← hg1]
      exact Finset.single_le_sum (fun d hd ↦
        (hg_pos d (dvd_trans (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hM_dvd_P)).le) h1M
    linarith
  · push Not at hyr
    have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy_posR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by dsimp only [B]; omega)
    have hlogy_gt1 : 1 < Real.log (y : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_aops
        (Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ y by omega)))
    have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
    have hy_le_z : (y : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg hz_posR.le _)
    have hBlogy : (B : ℝ) * Real.log (y : ℝ) ≤ Real.log (z : ℝ) := by
      have h := Real.log_le_log hy_posR hy_le_z
      rw [Real.log_rpow hz_posR] at h
      have hmul := mul_le_mul_of_nonneg_left h hB_posR.le
      rw [show (B : ℝ) * (((1 : ℝ) / (B : ℝ)) * Real.log (z : ℝ)) = Real.log (z : ℝ) by
        field_simp [hB_posR.ne']] at hmul
      exact hmul
    set α : ℝ := 1 / Real.log (y : ℝ)
    have hα_pos : 0 < α := one_div_pos.mpr hlogy_pos
    set P_all : ℝ := ∑ d ∈ M.divisors, g d
    have hPall_eq : P_all = ∏ ℓ ∈ Q, (1 + g ℓ) :=
      sum_divisors_prod_primes_aops hQ_pr g
        (by simp only [g, Nat.primeFactors_one, Finset.prod_empty])
        (fun a b ha hb hcop ↦ primeFactors_prod_mul_of_coprime_aops _ ha hb hcop)
    have hg_prime : ∀ ℓ ∈ Q, g ℓ = (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := fun ℓ hℓ ↦ by
      simp only [g, (hQ_pr ℓ hℓ).primeFactors, Finset.prod_singleton]
    have hPall_ge : Real.exp (∑ ℓ ∈ Q, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) ≤ P_all := by
      rw [hPall_eq, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun ℓ _ ↦ (Real.exp_pos _).le) fun ℓ hℓ ↦ ?_
      rw [hg_prime ℓ hℓ]
      have hℓP := hsub hℓ
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (hQ_pr ℓ hℓ).pos
      have hdiff_pos : (0 : ℝ) < (ℓ : ℝ) - (ω_loc ℓ : ℝ) := by
        have : (ω_loc ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hω_lt ℓ hℓP).2
        linarith
      set t : ℝ := (ω_loc ℓ : ℝ) / (ℓ : ℝ)
      have h1t_pos : 0 < 1 - t := by
        dsimp only [t]; rw [sub_pos, div_lt_one hℓ_pos]; exact_mod_cast (hω_lt ℓ hℓP).2
      have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      rw [Real.exp_neg] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
      rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at hmul
      have hrhs : 1 + (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) = 1 / (1 - t) := by
        dsimp only [t]; field_simp [hℓ_pos.ne', hdiff_pos.ne']; ring
      rw [hrhs, le_div_iff₀ h1t_pos]
      exact hmul
    have hPall_pos : 0 < P_all := lt_of_lt_of_le (Real.exp_pos _) hPall_ge
    have hsplit : ∑ d ∈ M.divisors.filter (· ≤ z), g d +
        ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d = P_all :=
      Finset.sum_filter_add_sum_filter_not M.divisors (· ≤ z) g
    have htail_le : ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d ≤ (1 / 2 : ℝ) * P_all := by
      have hstep1 : ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d ≤
          (z : ℝ) ^ (-α) * ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α := by
        rw [Finset.mul_sum]
        have hle_sub : ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d ≤
            ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), (z : ℝ) ^ (-α) * (g d * (d : ℝ) ^ α) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rcases Finset.mem_filter.mp hd with ⟨hdM, hdgt⟩
          have hd_gt : (z : ℝ) < (d : ℝ) := by exact_mod_cast (show z < d by omega)
          have hpow : (z : ℝ) ^ α ≤ (d : ℝ) ^ α := Real.rpow_le_rpow hz_posR.le hd_gt.le hα_pos.le
          have h1 : 1 ≤ (z : ℝ) ^ (-α) * (d : ℝ) ^ α := by
            rw [Real.rpow_neg hz_posR.le]
            have hmul := mul_le_mul_of_nonneg_left hpow
              (inv_nonneg.mpr (Real.rpow_pos_of_pos hz_posR α).le)
            rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos hz_posR α).ne'] at hmul
          have hgd_nn : 0 ≤ g d := (hg_pos d (dvd_trans (Nat.mem_divisors.mp hdM).1 hM_dvd_P)).le
          calc g d = g d * 1 := (mul_one _).symm
            _ ≤ g d * ((z : ℝ) ^ (-α) * (d : ℝ) ^ α) := mul_le_mul_of_nonneg_left h1 hgd_nn
            _ = (z : ℝ) ^ (-α) * (g d * (d : ℝ) ^ α) := by ring
        refine le_trans hle_sub (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun d hd _ ↦ ?_)
        exact mul_nonneg (Real.rpow_nonneg hz_posR.le _)
          (mul_nonneg (hg_pos d (dvd_trans (Nat.mem_divisors.mp hd).1 hM_dvd_P)).le
            (Real.rpow_nonneg (Nat.cast_nonneg d) _))
      have hprod_α : ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α = ∏ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α) :=
        sum_divisors_prod_primes_aops hQ_pr (fun d ↦ g d * (d : ℝ) ^ α)
          (by simp only [g, Nat.primeFactors_one, Finset.prod_empty, Nat.cast_one, Real.one_rpow,
            mul_one])
          (fun a b ha hb hcop ↦ by
            dsimp only [g]
            rw [primeFactors_prod_mul_of_coprime_aops _ ha hb hcop, Nat.cast_mul,
              Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
            ring)
      have hratio : (∏ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α)) / P_all ≤ Real.exp (8 * (r : ℝ)) := by
        rw [hPall_eq, ← Finset.prod_div_distrib]
        have hfac : ∀ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α) / (1 + g ℓ) ≤
            Real.exp ((4 * (r : ℝ) * α) * (Real.log (ℓ : ℝ) / (ℓ : ℝ))) := fun ℓ hℓ ↦ by
          rcases Finset.mem_filter.mp hℓ with ⟨hℓI, hℓ_pr⟩
          rcases Finset.mem_Icc.mp hℓI with ⟨hℓr, hℓy⟩
          have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pr.pos
          have hgℓ_pos : 0 < g ℓ :=
            hg_pos ℓ (dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ x) hℓ) hM_dvd_P)
          have hgℓ_le : g ℓ ≤ 2 * (r : ℝ) / (ℓ : ℝ) := by
            rw [hg_prime ℓ hℓ]
            dsimp only [ω_loc]
            split_ifs with hmod
            · have hℓ_ne_r1 : ℓ ≠ r + 1 := by
                intro heq
                rcases hr_odd with ⟨k, hk⟩
                have h2dvd : 2 ∣ ℓ := ⟨k + 1, by omega⟩
                have hℓ2 : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ_pr).mp h2dvd |>.symm
                omega
              have hℓ_ge : 2 * r + 1 ≤ ℓ := by
                have hdiv : r * (ℓ / r) + ℓ % r = ℓ := Nat.div_add_mod ℓ r
                rcases hq : ℓ / r with _ | _ | k
                · rw [hq, mul_zero] at hdiv; omega
                · rw [hq, zero_add, mul_one] at hdiv; omega
                · rw [hq] at hdiv; nlinarith
              have hℓ_geR : (2 * (r : ℝ) + 1) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
              have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
              rw [div_le_div_iff₀ (by linarith) hℓ_pos]
              nlinarith
            · have hℓrR : ((r : ℝ) + 1) ≤ (ℓ : ℝ) := by exact_mod_cast hℓr
              have hr3R : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
              push_cast
              rw [div_le_div_iff₀ (by linarith) hℓ_pos]
              nlinarith
          have ht0 : 0 ≤ α * Real.log (ℓ : ℝ) :=
            mul_nonneg hα_pos.le (Real.log_nonneg (by exact_mod_cast hℓ_pr.one_le))
          have ht1 : α * Real.log (ℓ : ℝ) ≤ 1 := by
            dsimp only [α]; rw [one_div_mul_eq_div, div_le_one hlogy_pos]
            exact Real.log_le_log hℓ_pos (by exact_mod_cast hℓy)
          have hpow_sub : (ℓ : ℝ) ^ α - 1 ≤ 2 * (α * Real.log (ℓ : ℝ)) := by
            rw [Real.rpow_def_of_pos hℓ_pos, mul_comm]
            exact exp_sub_one_le_two_mul_aops ht0 ht1
          have hpow_ge1 : 1 ≤ (ℓ : ℝ) ^ α :=
            Real.one_le_rpow (by exact_mod_cast hℓ_pr.one_le) hα_pos.le
          have hstepA : (1 + g ℓ * (ℓ : ℝ) ^ α) / (1 + g ℓ) ≤ 1 + g ℓ * ((ℓ : ℝ) ^ α - 1) := by
            rw [div_le_iff₀ (by linarith)]
            have hdiff_nn : 0 ≤ g ℓ ^ 2 * ((ℓ : ℝ) ^ α - 1) :=
              mul_nonneg (sq_nonneg _) (by linarith)
            have hid : (1 + g ℓ * ((ℓ : ℝ) ^ α - 1)) * (1 + g ℓ) - (1 + g ℓ * (ℓ : ℝ) ^ α) =
                g ℓ ^ 2 * ((ℓ : ℝ) ^ α - 1) := by ring
            linarith
          have hstepB : g ℓ * ((ℓ : ℝ) ^ α - 1) ≤
              (4 * (r : ℝ) * α) * (Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by
            calc g ℓ * ((ℓ : ℝ) ^ α - 1)
                ≤ (2 * (r : ℝ) / (ℓ : ℝ)) * (2 * (α * Real.log (ℓ : ℝ))) :=
                  mul_le_mul hgℓ_le hpow_sub (by linarith) (by positivity)
              _ = (4 * (r : ℝ) * α) * (Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by ring
          exact le_trans hstepA (le_trans (by linarith) (Real.add_one_le_exp _))
        have hprod_le : ∏ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α) / (1 + g ℓ) ≤
            Real.exp ((4 * (r : ℝ) * α) * ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by
          rw [Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_le_prod₀ (fun ℓ hℓ ↦ ?_) hfac
          have hgℓ_pos : 0 < g ℓ :=
            hg_pos ℓ (dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ x) hℓ) hM_dvd_P)
          exact div_nonneg (add_nonneg zero_le_one
              (mul_nonneg hgℓ_pos.le (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _)))
            (by linarith)
        have hQ_le_M1 : ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤ M₁ y := by
          unfold M₁
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ ?_) fun p hp _ ↦
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
              (Nat.cast_nonneg p)
          rcases Finset.mem_filter.mp hℓ with ⟨hℓI, hℓ_pr⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hℓI).1; omega, (Finset.mem_Icc.mp hℓI).2⟩, hℓ_pr⟩
        have hM1_ub : M₁ y ≤ Real.log (y : ℝ) + 1 := (mertens_first_bounds (show 2 ≤ y by omega)).2
        have hexp_arg : (4 * (r : ℝ) * α) * ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤ 8 * (r : ℝ) := by
          calc (4 * (r : ℝ) * α) * ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ)
              ≤ (4 * (r : ℝ) * α) * (Real.log (y : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left (le_trans hQ_le_M1 hM1_ub) (by positivity)
            _ = 4 * (r : ℝ) + 4 * (r : ℝ) / Real.log (y : ℝ) := by
                dsimp only [α]; field_simp [hlogy_pos.ne']
            _ ≤ 8 * (r : ℝ) := by
                have hdiv : 4 * (r : ℝ) / Real.log (y : ℝ) ≤ 4 * (r : ℝ) := by
                  rw [div_le_iff₀ hlogy_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
                linarith
        exact le_trans hprod_le (Real.exp_le_exp.mpr hexp_arg)
      have hz_rpow_le : (z : ℝ) ^ (-α) ≤ Real.exp (-(B : ℝ)) := by
        rw [Real.rpow_def_of_pos hz_posR]
        refine Real.exp_le_exp.mpr ?_
        dsimp only [α]
        rw [show Real.log (z : ℝ) * -(1 / Real.log (y : ℝ)) =
          -(Real.log (z : ℝ) / Real.log (y : ℝ)) by ring]
        have : (B : ℝ) ≤ Real.log (z : ℝ) / Real.log (y : ℝ) := (le_div_iff₀ hlogy_pos).mpr hBlogy
        linarith
      have hexp_m2 : Real.exp (-(B : ℝ)) * Real.exp (8 * (r : ℝ)) ≤ 1 / 2 := by
        have hBcast : (B : ℝ) = 8 * (r : ℝ) + 2 := by dsimp only [B]; push_cast; ring
        rw [← Real.exp_add, hBcast, show -(8 * (r : ℝ) + 2) + 8 * (r : ℝ) = -2 by ring, Real.exp_neg]
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have hinv : (Real.exp 2)⁻¹ ≤ 1 / 3 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
        linarith
      have hprod_le : ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α ≤ Real.exp (8 * (r : ℝ)) * P_all := by
        rw [hprod_α]; exact (div_le_iff₀ hPall_pos).mp hratio
      calc ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d
          ≤ (z : ℝ) ^ (-α) * ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α := hstep1
        _ ≤ Real.exp (-(B : ℝ)) * (Real.exp (8 * (r : ℝ)) * P_all) :=
            mul_le_mul hz_rpow_le hprod_le (Finset.sum_nonneg fun d hd ↦
              mul_nonneg (hg_pos d (dvd_trans (Nat.mem_divisors.mp hd).1 hM_dvd_P)).le
                (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (Real.exp_pos _).le
        _ = (Real.exp (-(B : ℝ)) * Real.exp (8 * (r : ℝ))) * P_all := by ring
        _ ≤ (1 / 2 : ℝ) * P_all := mul_le_mul_of_nonneg_right hexp_m2 hPall_pos.le
    linarith

private abbrev P_forbid_prime_aops (r ℓ x : ℕ) : Prop :=
  x = 0 ∨ (ℓ % r = 1 ∧ (∑ i ∈ Finset.range r, x ^ i) % ℓ = 0)

private theorem card_P_forbid_prime_aops {r ℓ : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime) (hℓr : r + 1 ≤ ℓ) :
    ((Finset.range ℓ).filter (P_forbid_prime_aops r ℓ)).card = if ℓ % r = 1 then r else 1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hmod : ℓ % r = 1
  · rw [ite_eq_left hmod]
    set S₀ : Finset ℕ := {0}
    set S₁ : Finset ℕ :=
      (Finset.range ℓ).filter (fun x ↦ x ≠ 0 ∧ (∑ i ∈ Finset.range r, x ^ i) % ℓ = 0)
    have hunion : (Finset.range ℓ).filter (P_forbid_prime_aops r ℓ) = S₀ ∪ S₁ := by
      ext x
      simp only [S₀, S₁, P_forbid_prime_aops, Finset.mem_filter, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_range, hmod, true_and]
      constructor
      · rintro ⟨hxlt, rfl | hdiv⟩
        · exact Or.inl rfl
        · by_cases hx0 : x = 0
          · exact Or.inl hx0
          · exact Or.inr ⟨hxlt, hx0, hdiv⟩
      · rintro (rfl | ⟨hxlt, _, hdiv⟩)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨hxlt, Or.inr hdiv⟩
    have hdisj : Disjoint S₀ S₁ :=
      Finset.disjoint_left.mpr fun x hx0 hx1 ↦
        (Finset.mem_filter.mp hx1).2.1 (Finset.mem_singleton.mp hx0)
    have hS₁_card : S₁.card = r - 1 := by
      have hroots := card_roots_phi_prime_zmod hr hℓ
        (by rw [Nat.ModEq, Nat.mod_eq_of_lt hr.one_lt]; exact hmod)
      rw [← hroots]
      refine Finset.card_bij
        (fun x (hx : x ∈ S₁) ↦ Units.mk0 (x : ZMod ℓ) (by
          intro h0
          rcases Finset.mem_filter.mp hx with ⟨hxlt, hx0, _⟩
          have hdvd : ℓ ∣ x := (ZMod.natCast_eq_zero_iff x ℓ).mp h0
          have := Nat.le_of_dvd (by omega) hdvd
          have := Finset.mem_range.mp hxlt
          omega)) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, _, hdiv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mk0]
        have hcast : (∑ i ∈ Finset.range r, (x : ZMod ℓ) ^ i) =
            ((∑ i ∈ Finset.range r, x ^ i : ℕ) : ZMod ℓ) := by push_cast; rfl
        rw [hcast, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hdiv
      · intro x₁ hx₁ x₂ hx₂ heq
        have hval : (x₁ : ZMod ℓ) = (x₂ : ZMod ℓ) := by
          simpa only [Units.val_mk0] using congrArg Units.val heq
        have hmeq : x₁ ≡ x₂ [MOD ℓ] := (ZMod.natCast_eq_natCast_iff x₁ x₂ ℓ).mp hval
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmeq
        exact hmeq
      · intro a ha
        have hsum0 : ∑ i ∈ Finset.range r, (a : ZMod ℓ) ^ i = 0 := (Finset.mem_filter.mp ha).2
        set x : ℕ := (a : ZMod ℓ).val
        have hxlt : x < ℓ := ZMod.val_lt (a : ZMod ℓ)
        have hxcast : (x : ZMod ℓ) = (a : ZMod ℓ) := ZMod.natCast_zmod_val (a : ZMod ℓ)
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0, Nat.cast_zero] at hxcast; exact a.ne_zero hxcast.symm
        have hdiv : (∑ i ∈ Finset.range r, x ^ i) % ℓ = 0 := by
          have hz0 : ((∑ i ∈ Finset.range r, x ^ i : ℕ) : ZMod ℓ) = 0 := by
            push_cast
            simpa only [hxcast] using hsum0
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ ℓ).mp hz0)
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hx0, hdiv⟩, ?_⟩
        apply Units.ext
        simpa only [Units.val_mk0] using hxcast
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS₁_card]
    have := hr.one_le; omega
  · rw [ite_eq_right hmod]
    have heq : (Finset.range ℓ).filter (P_forbid_prime_aops r ℓ) = {0} := by
      ext x
      simp only [P_forbid_prime_aops, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun h2 ↦ absurd h2.1 hmod), fun hx ↦ ⟨by omega, Or.inl hx⟩⟩
    rw [heq, Finset.card_singleton]

private theorem geom_sum_dvd_sigma_aops {q r e : ℕ} (hq : q.Prime) (hr : r ∣ e + 1) :
    (∑ i ∈ Finset.range r, q ^ i) ∣ σ 1 (q ^ e) := by
  rcases hr with ⟨m, hm⟩
  rw [sigma_one_prime_pow hq, hm]
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range r, q ^ i) * (∑ t ∈ Finset.range k, q ^ (r * t)) =
      ∑ i ∈ Finset.range (r * k), q ^ i := by
    intro k
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ (fun t ↦ q ^ (r * t)) k, mul_add, ih, Nat.mul_succ,
        Finset.sum_range_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, add_comm]
  exact ⟨∑ t ∈ Finset.range m, q ^ (r * t), (hgeom m).symm⟩

private theorem odd_prime_dvd_exp_succ_avoids_forbid_aops {n q r ℓ : ℕ}
    (hperf : Nat.Perfect n) (hq : q ∈ n.primeFactors) (hr3 : 3 ≤ r)
    (hr : r ∣ n.factorization q + 1) (hℓ : ℓ.Prime) (hℓr : r + 1 ≤ ℓ) (hℓ_lt : ℓ < n.minFac) :
    ¬ P_forbid_prime_aops r ℓ (q % ℓ) := by
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hmf_le_q : n.minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le (Nat.dvd_of_mem_primeFactors hq)
  rintro (h0 | ⟨_, hmod⟩)
  · have hdvd : ℓ ∣ q := Nat.dvd_of_mod_eq_zero h0
    have heq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hq_pr).mp hdvd
    omega
  · have hℓ_dvd_phi : ℓ ∣ ∑ i ∈ Finset.range r, q ^ i := by
      have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have hz0 : ((∑ i ∈ Finset.range r, (q % ℓ) ^ i : ℕ) : ZMod ℓ) = 0 :=
        (ZMod.natCast_eq_zero_iff _ ℓ).mpr (Nat.dvd_of_mod_eq_zero hmod)
      have hcast : ((∑ i ∈ Finset.range r, q ^ i : ℕ) : ZMod ℓ) =
          ((∑ i ∈ Finset.range r, (q % ℓ) ^ i : ℕ) : ZMod ℓ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ZMod.natCast_mod]
      rw [hcast, hz0]
    have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
      have hσn : σ 1 n = 2 * n := by
        rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      rw [← hσn, sigma_one_eq_prod_primeFactors hperf.2.ne']
      exact Finset.dvd_prod_of_mem _ hq
    have hℓ_dvd_2n : ℓ ∣ 2 * n :=
      dvd_trans hℓ_dvd_phi (dvd_trans (geom_sum_dvd_sigma_aops hq_pr hr) hσ_dvd)
    have hℓ_dvd_n : ℓ ∣ n := (hℓ.dvd_mul.mp hℓ_dvd_2n).resolve_left fun h2 ↦ by
      have := Nat.le_of_dvd (by decide) h2; omega
    have hmf_le_ℓ : n.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓ.two_le hℓ_dvd_n
    omega

/-- **[Block 2 — T2 (Parameterized All-Odd-Prime Selberg Upper Bound from Lower Mertens Mod `r`)]**:
For any odd prime `r ≥ 3` satisfying a lower Mertens bound mod `r`, every odd perfect number `n`
with `P₀ ≤ n.minFac` and every `X ≥ n.minFac` satisfies
`#{q ∈ n.primeFactors : q ≤ X ∧ r ∣ v_q(n) + 1} ≤ C_sel * X / (log n.minFac)²`. -/
theorem opn_odd_prime_dvd_exp_succ_selberg_card_le_of_mertens
    {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) {C_r : ℝ} (_hCr : 0 < C_r)
    (hMert : ∀ a N : ℕ, r + 1 ≤ a → a ≤ N →
      (1 / ((r : ℝ) - 1)) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) -
          C_r / Real.log (a : ℝ) ≤
        ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % r = 1), (1 : ℝ) / (p : ℝ)) :
    ∃ P₀ : ℕ, ∃ C_sel : ℝ, 0 < C_sel ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        ∀ X : ℕ, n.minFac ≤ X →
          ((n.primeFactors.filter (fun q ↦ q ≤ X ∧ r ∣ n.factorization q + 1)).card : ℝ) ≤
            C_sel * (X : ℝ) / (Real.log (n.minFac : ℝ)) ^ 2 := by
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tau_le_const_mul_rpow (δ := (1 : ℝ) / (10 * (r : ℝ))) (by positivity)
  set B : ℕ := 8 * r + 2
  have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by dsimp only [B]; omega)
  have hlogr1_pos : 0 < Real.log ((r + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < r + 1 by omega))
  set E_r : ℝ := 15 / 2 + ((r : ℝ) - 1) * C_r
  set c_L : ℝ := (1 / 2 : ℝ) * Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) /
    (8 * (B : ℝ) * Real.log ((r + 1 : ℕ) : ℝ)) ^ 2
  have hcL_pos : 0 < c_L := by positivity
  set P₀ : ℕ := Nat.ceil (Real.exp (max 600 (8 * (B : ℝ) * Real.log ((r + 2 : ℕ) : ℝ))))
  set C_sel : ℝ := 1 / c_L + Cτ ^ (2 * r) * (225 / 4)
  have hCsel_pos : 0 < C_sel := by positivity
  refine ⟨P₀, C_sel, hCsel_pos, fun n _ hperf hP₀ X hX ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  have hexp_le : Real.exp (max 600 (8 * (B : ℝ) * Real.log ((r + 2 : ℕ) : ℝ))) ≤ (p₁ : ℝ) := by
    have hP₀R : (P₀ : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hP₀
    exact le_trans (Nat.le_ceil _) hP₀R
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexp_le
  have hlogp₁_ge_max : max 600 (8 * (B : ℝ) * Real.log ((r + 2 : ℕ) : ℝ)) ≤ Real.log (p₁ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hlogp₁_ge600 : (600 : ℝ) ≤ Real.log (p₁ : ℝ) := le_trans (le_max_left _ _) hlogp₁_ge_max
  have hlogp₁_geB : 8 * (B : ℝ) * Real.log ((r + 2 : ℕ) : ℝ) ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_max_right _ _) hlogp₁_ge_max
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) := by linarith
  have hp₁_ge_601 : 601 ≤ p₁ := by
    have h600 : Real.exp 600 ≤ (p₁ : ℝ) :=
      le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hexp_le
    have h601 : (601 : ℝ) ≤ (p₁ : ℝ) := by linarith [Real.add_one_le_exp (600 : ℝ)]
    exact_mod_cast h601
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set z : ℕ := min (p₁ - 1) ⌊(X : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hp₁_rpow_le_pred : (p₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ ((p₁ - 1 : ℕ) : ℝ) := by
    have hpred_nn : (0 : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcube : (p₁ : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) ^ 3 := by
      have hcast : ((p₁ - 1 : ℕ) : ℝ) = (p₁ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have hp3 : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 3 ≤ p₁ by omega)
      have hfac : ((p₁ : ℝ) - 1) ^ 3 - (p₁ : ℝ) =
          ((p₁ : ℝ) - 3) ^ 3 + 6 * ((p₁ : ℝ) - 3) ^ 2 + 11 * ((p₁ : ℝ) - 3) + 5 := by ring
      have hnn : 0 ≤ ((p₁ : ℝ) - 3) ^ 3 + 6 * ((p₁ : ℝ) - 3) ^ 2 +
          11 * ((p₁ : ℝ) - 3) + 5 := by
        have h0 : 0 ≤ (p₁ : ℝ) - 3 := by linarith
        positivity
      linarith
    have h := Real.rpow_le_rpow hp₁_pos.le hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hpred_nn,
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h
  have hp₁_fl_le_z : ⌊(p₁ : ℝ) ^ ((1 : ℝ) / 3)⌋₊ ≤ z :=
    le_min (Nat.floor_le_of_le hp₁_rpow_le_pred)
      (Nat.floor_mono (Real.rpow_le_rpow hp₁_pos.le (by exact_mod_cast hX) (by norm_num)))
  have hz_ge_rpow4 : (p₁ : ℝ) ^ ((1 : ℝ) / 4) ≤ (z : ℝ) := by
    have hp13_ge : (201 : ℝ) ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.rpow_def_of_pos hp₁_pos]
      have h1 : (200 : ℝ) ≤ Real.log (p₁ : ℝ) * (1 / 3) := by linarith
      linarith [Real.add_one_le_exp (Real.log (p₁ : ℝ) * (1 / 3))]
    have hz_ge_half : (1 / 2 : ℝ) * (p₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ (z : ℝ) := by
      have hfl : (p₁ : ℝ) ^ ((1 : ℝ) / 3) - 1 < (⌊(p₁ : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor _
      have hle : (⌊(p₁ : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤ (z : ℝ) := by exact_mod_cast hp₁_fl_le_z
      linarith
    have h2_le_p12 : (2 : ℝ) ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [Real.rpow_def_of_pos hp₁_pos]
      have h1 : (50 : ℝ) ≤ Real.log (p₁ : ℝ) * (1 / 12) := by linarith
      linarith [Real.add_one_le_exp (Real.log (p₁ : ℝ) * (1 / 12))]
    have hsplit : (p₁ : ℝ) ^ ((1 : ℝ) / 3) =
        (p₁ : ℝ) ^ ((1 : ℝ) / 12) * (p₁ : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hp₁_pos]; norm_num
    rw [hsplit] at hz_ge_half
    have hmul := mul_le_mul_of_nonneg_right h2_le_p12 (Real.rpow_nonneg hp₁_pos.le ((1 : ℝ) / 4))
    linarith
  have hz_ge1 : 1 ≤ z := by
    have h1 : (1 : ℝ) ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ p₁ by omega)) (by norm_num)
    exact_mod_cast le_trans h1 hz_ge_rpow4
  have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_le_X13 : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
    le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le (Real.rpow_nonneg hX_posR.le _))
  set y : ℕ := ⌊(z : ℝ) ^ ((1 : ℝ) / (B : ℝ))⌋₊
  set t : ℝ := (p₁ : ℝ) ^ ((1 : ℝ) / (8 * (B : ℝ)))
  have ht_ge_r2 : ((r + 2 : ℕ) : ℝ) ≤ t := by
    dsimp only [t]; rw [Real.rpow_def_of_pos hp₁_pos]
    have hlog_le : Real.log ((r + 2 : ℕ) : ℝ) ≤ Real.log (p₁ : ℝ) * ((1 : ℝ) / (8 * (B : ℝ))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (by exact_mod_cast (show 0 < r + 2 by omega))] at hexp
  have ht_ge5 : (5 : ℝ) ≤ t := le_trans (by exact_mod_cast (show 5 ≤ r + 2 by omega)) ht_ge_r2
  have ht_lt_y : t < (y : ℝ) := by
    have hzB_ge : t * t ≤ (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) := by
      have h1 : (p₁ : ℝ) ^ ((1 : ℝ) / (4 * (B : ℝ))) ≤ (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg hp₁_pos.le _) hz_ge_rpow4
          (show (0 : ℝ) ≤ (1 : ℝ) / (B : ℝ) by positivity)
        rwa [← Real.rpow_mul hp₁_pos.le,
          show ((1 : ℝ) / 4) * ((1 : ℝ) / (B : ℝ)) = 1 / (4 * (B : ℝ)) by ring] at h
      have h2 : t * t = (p₁ : ℝ) ^ ((1 : ℝ) / (4 * (B : ℝ))) := by
        dsimp only [t]; rw [← Real.rpow_add hp₁_pos]; congr 1; field_simp [hB_posR.ne']; ring
      linarith
    have hfl : (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
    nlinarith
  have hy_ge : r + 1 ≤ y := by
    have : ((r + 1 : ℕ) : ℝ) < (y : ℝ) :=
      lt_of_le_of_lt (le_trans (by exact_mod_cast (show r + 1 ≤ r + 2 by omega)) ht_ge_r2) ht_lt_y
    exact_mod_cast this.le
  have hy_lt_p₁ : y < p₁ := by
    have hz1B : (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) ≤ (z : ℝ) := by
      have h1 : (1 : ℝ) / (B : ℝ) ≤ 1 := by
        rw [div_le_one hB_posR]; exact_mod_cast (show 1 ≤ B by dsimp only [B]; omega)
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz_ge1) h1
      rwa [Real.rpow_one] at h
    have hy_le_z : y ≤ z := Nat.floor_le_of_le hz1B
    have hz_le_pred : z ≤ p₁ - 1 := min_le_left _ _
    omega
  have hlogy_ge : (1 / (8 * (B : ℝ))) * Real.log (p₁ : ℝ) ≤ Real.log (y : ℝ) := by
    have ht_pos : 0 < t := by linarith
    have h := Real.log_le_log ht_pos ht_lt_y.le
    dsimp only [t] at h
    rw [Real.log_rpow hp₁_pos] at h
    linarith
  set P_set : Finset ℕ := (Finset.Icc (r + 1) y).filter Nat.Prime
  set ω_loc : ℕ → ℕ := fun ℓ ↦ if ℓ % r = 1 then r else 1
  set P : ℕ := ∏ ℓ ∈ P_set, ℓ
  set D : Finset ℕ := P.divisors.filter (· ≤ z)
  have hP_info : ∀ ℓ ∈ P_set, ℓ.Prime ∧ r + 1 ≤ ℓ := fun ℓ hℓ ↦
    ⟨(Finset.mem_filter.mp hℓ).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1⟩
  have hcard_forb : ∀ ℓ ∈ P_set,
      ((Finset.range ℓ).filter (P_forbid_prime_aops r ℓ)).card = ω_loc ℓ := fun ℓ hℓ ↦
    card_P_forbid_prime_aops hr (hP_info ℓ hℓ).1 (hP_info ℓ hℓ).2
  have hsub_sift : n.primeFactors.filter (fun q ↦ q ≤ X ∧ r ∣ n.factorization q + 1) ⊆
      (Finset.Icc 1 X).filter (fun m ↦ ∀ ℓ ∈ P_set, ¬ P_forbid_prime_aops r ℓ (m % ℓ)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqn, hqX, hhr⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hqn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hqX⟩, fun ℓ hℓ ↦ ?_⟩
    have hℓ_le_y : ℓ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2
    exact odd_prime_dvd_exp_succ_avoids_forbid_aops hperf hqn hr3 hhr
      (hP_info ℓ hℓ).1 (hP_info ℓ hℓ).2 (lt_of_le_of_lt hℓ_le_y hy_lt_p₁)
  have hsieve := selberg_sieve_upper_bound (P_forbid_prime_aops r) P_set
    (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1) X z hz_ge1 fun ℓ hℓ ↦ by
      rw [hcard_forb ℓ hℓ]
      have hge := (hP_info ℓ hℓ).2
      dsimp only [ω_loc]; split_ifs <;> omega
  dsimp only at hsieve
  have hsieve_rew :
      (((Finset.Icc 1 X).filter (fun m ↦ ∀ ℓ ∈ P_set, ¬ P_forbid_prime_aops r ℓ (m % ℓ))).card : ℝ) ≤
        (X : ℝ) / (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))) +
        (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 := by
    have hL_congr : ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors,
          (((Finset.range ℓ).filter (P_forbid_prime_aops r ℓ)).card : ℝ) /
            ((ℓ : ℝ) - (((Finset.range ℓ).filter (P_forbid_prime_aops r ℓ)).card : ℝ)) =
        ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := by
      refine Finset.sum_congr rfl fun d hd ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓP : ℓ ∈ P_set :=
        (prod_primeFactors_eq_self_of_dvd_prod_primes_aops (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1)
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1).2.2.1 hℓ
      rw [hcard_forb ℓ hℓP]
    have hE_congr : ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors,
          (((Finset.range ℓ).filter (P_forbid_prime_aops r ℓ)).card : ℝ) =
        ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) := by
      refine Finset.sum_congr rfl fun d hd ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓP : ℓ ∈ P_set :=
        (prod_primeFactors_eq_self_of_dvd_prod_primes_aops (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1)
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1).2.2.1 hℓ
      rw [hcard_forb ℓ hℓP]
    rwa [hL_congr, hE_congr] at hsieve
  have hcard_le_sift :
      ((n.primeFactors.filter (fun q ↦ q ≤ X ∧ r ∣ n.factorization q + 1)).card : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun m ↦ ∀ ℓ ∈ P_set, ¬ P_forbid_prime_aops r ℓ (m % ℓ))).card : ℝ) :=
    by exact_mod_cast Finset.card_le_card hsub_sift
  set Lz : ℝ := ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))
  have hLz_lb : c_L * (Real.log (p₁ : ℝ)) ^ 2 ≤ Lz := by
    have hrank := selberg_L_rankin_lower_bound_general hr hr3 hz_ge1 hP_info le_rfl
    dsimp only at hrank
    have hsum_ω : ∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ) =
        (∑ ℓ ∈ (Finset.Icc (r + 1) y).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) +
        ((r : ℝ) - 1) * ∑ ℓ ∈ (Finset.Icc (r + 1) y).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % r = 1),
          (1 : ℝ) / (ℓ : ℝ) := by
      have hfilt_eq : (Finset.Icc (r + 1) y).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % r = 1) =
          P_set.filter (fun ℓ ↦ ℓ % r = 1) := by
        ext ℓ; simp only [P_set, Finset.mem_filter, and_assoc]
      rw [hfilt_eq, Finset.sum_filter (s := P_set), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [ω_loc]; split_ifs <;> push_cast <;> ring
    have hm1 := mertens_second_lower (show 3 ≤ r + 1 by omega) hy_ge
    have hm2 := hMert (r + 1) y le_rfl hy_ge
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      linarith
    have hm2_scaled : Real.log (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
        ((r : ℝ) - 1) * C_r / Real.log ((r + 1 : ℕ) : ℝ) ≤
        ((r : ℝ) - 1) * ∑ ℓ ∈ (Finset.Icc (r + 1) y).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % r = 1),
          (1 : ℝ) / (ℓ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hm2 hr1_pos.le
      have halg : ((r : ℝ) - 1) *
            ((1 / ((r : ℝ) - 1)) * Real.log (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
              C_r / Real.log ((r + 1 : ℕ) : ℝ)) =
          Real.log (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
            ((r : ℝ) - 1) * C_r / Real.log ((r + 1 : ℕ) : ℝ) := by
        field_simp [hr1_pos.ne']
      linarith
    have hsum_lb : 2 * Real.log (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
        E_r / Real.log ((r + 1 : ℕ) : ℝ) ≤ ∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ) := by
      rw [hsum_ω]
      have hconst : (15 : ℝ) / (2 * Real.log ((r + 1 : ℕ) : ℝ)) +
          ((r : ℝ) - 1) * C_r / Real.log ((r + 1 : ℕ) : ℝ) =
          E_r / Real.log ((r + 1 : ℕ) : ℝ) := by dsimp only [E_r]; ring
      linarith
    have hrat_pos : 0 < Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ) :=
      div_pos (lt_of_lt_of_le (by positivity) hlogy_ge) hlogr1_pos
    have hexp_lb : Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) *
        (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) ^ 2 ≤
        Real.exp (∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) := by
      have hrew : Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) *
            (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) ^ 2 =
          Real.exp (2 * Real.log (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
            E_r / Real.log ((r + 1 : ℕ) : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add,
          show (2 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) =
            Real.log ((Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) ^ 2) by
              rw [Real.log_pow]; norm_num,
          Real.exp_log (pow_pos hrat_pos 2), mul_comm]
        congr 2; ring
      rw [hrew]
      exact Real.exp_le_exp.mpr hsum_lb
    have hsq_le : ((1 / (8 * (B : ℝ))) * Real.log (p₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) ^ 2 ≤
        (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlogy_ge hlogr1_pos.le) 2
    have hcL_eq : c_L * (Real.log (p₁ : ℝ)) ^ 2 =
        (1 / 2 : ℝ) * (Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) *
          ((1 / (8 * (B : ℝ))) * Real.log (p₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) ^ 2) := by
      dsimp only [c_L]; ring
    rw [hcL_eq]
    calc _ ≤ (1 / 2 : ℝ) * (Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) *
            (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le)
            (by norm_num)
      _ ≤ (1 / 2 : ℝ) * Real.exp (∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_lb (by norm_num)
      _ ≤ Lz := hrank
  have hmain_ub : (X : ℝ) / Lz ≤ (1 / c_L) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_left hX_posR.le
      (by positivity : 0 < c_L * (Real.log (p₁ : ℝ)) ^ 2) hLz_lb
    have heq : (X : ℝ) / (c_L * (Real.log (p₁ : ℝ)) ^ 2) =
        (1 / c_L) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 := by
      field_simp [hcL_pos.ne', hlogp₁_pos.ne']
    linarith
  have herr_ub : (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 ≤
      Cτ ^ (2 * r) * (225 / 4) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 := by
    have hr_le_2r : (r : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
    have hterm_ω : ∀ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) ≤
        Cτ ^ r * (z : ℝ) ^ ((1 : ℝ) / 10) := fun d hd ↦ by
      have hdP : d ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hdz : d ≤ z := (Finset.mem_filter.mp hd).2
      obtain ⟨hd_pos, hd_sf, _, _⟩ :=
        prod_primeFactors_eq_self_of_dvd_prod_primes_aops (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1) hdP
      have hcard_div : d.divisors.card = 2 ^ d.primeFactors.card := by
        rw [Nat.card_divisors hd_pos.ne']
        have hcongr : ∏ ℓ ∈ d.primeFactors, (d.factorization ℓ + 1) =
            ∏ _ℓ ∈ d.primeFactors, 2 := by
          refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
          have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
          have h1 : 1 ≤ d.factorization ℓ :=
            (hℓ_pr.dvd_iff_one_le_factorization hd_pos.ne').mp (Nat.dvd_of_mem_primeFactors hℓ)
          have hle1 : d.factorization ℓ ≤ 1 := by
            by_contra hgt
            have hsq : ℓ * ℓ ∣ d := by
              rw [← sq]; exact (hℓ_pr.pow_dvd_iff_le_factorization hd_pos.ne').mpr (by omega)
            exact hℓ_pr.ne_one (Nat.isUnit_iff.mp (hd_sf ℓ hsq))
          omega
        rw [hcongr, Finset.prod_const]
      have hω_le_r : ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) ≤ (r : ℝ) ^ d.primeFactors.card := by
        calc _ ≤ ∏ _ℓ ∈ d.primeFactors, (r : ℝ) :=
              Finset.prod_le_prod₀ (fun ℓ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by
                dsimp only [ω_loc]; split_ifs
                · exact le_rfl
                · exact_mod_cast hr.one_le
          _ = (r : ℝ) ^ d.primeFactors.card := Finset.prod_const _
      have hr_le_divr : (r : ℝ) ^ d.primeFactors.card ≤ (d.divisors.card : ℝ) ^ r := by
        rw [hcard_div]; push_cast; rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_2r _
      have hτ_d := hτ d hd_pos
      have hτ_r : (d.divisors.card : ℝ) ^ r ≤ Cτ ^ r * (d : ℝ) ^ ((1 : ℝ) / 10) := by
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_d r
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg d),
          show ((1 : ℝ) / (10 * (r : ℝ))) * (r : ℝ) = 1 / 10 by
            field_simp [hr_posR.ne']] at hpow
        exact hpow
      have hd_le_z : (d : ℝ) ^ ((1 : ℝ) / 10) ≤ (z : ℝ) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hdz) (by norm_num)
      exact le_trans (le_trans hω_le_r hr_le_divr)
        (le_trans hτ_r (mul_le_mul_of_nonneg_left hd_le_z (pow_nonneg hCτ_pos.le r)))
    have hD_card : (D.card : ℝ) ≤ (z : ℝ) := by
      have hsub : D ⊆ Finset.Icc 1 z := fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hdP, hdz⟩
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdP).1
          (prime_prod_pos_aops (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1)), hdz⟩
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
      exact_mod_cast hle
    have hsum_le : ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) ≤
        Cτ ^ r * (z : ℝ) ^ ((11 : ℝ) / 10) := by
      calc ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)
          ≤ ∑ _d ∈ D, (Cτ ^ r * (z : ℝ) ^ ((1 : ℝ) / 10)) := Finset.sum_le_sum hterm_ω
        _ = (D.card : ℝ) * (Cτ ^ r * (z : ℝ) ^ ((1 : ℝ) / 10)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℝ) * (Cτ ^ r * (z : ℝ) ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_right hD_card (by positivity)
        _ = Cτ ^ r * ((z : ℝ) ^ (1 : ℝ) * (z : ℝ) ^ ((1 : ℝ) / 10)) := by
            rw [Real.rpow_one]; ring
        _ = Cτ ^ r * (z : ℝ) ^ ((11 : ℝ) / 10) := by rw [← Real.rpow_add hz_posR]; norm_num
    have hsq_le : (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 ≤
        Cτ ^ (2 * r) * (X : ℝ) ^ ((11 : ℝ) / 15) := by
      have hsum_nn : 0 ≤ ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have h1 := pow_le_pow_left₀ hsum_nn hsum_le 2
      have h2 : (Cτ ^ r * (z : ℝ) ^ ((11 : ℝ) / 10)) ^ 2 =
          Cτ ^ (2 * r) * (z : ℝ) ^ ((11 : ℝ) / 5) := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, ← Real.rpow_natCast ((z : ℝ) ^ _),
          ← Real.rpow_mul hz_posR.le]
        norm_num
      have h3 : (z : ℝ) ^ ((11 : ℝ) / 5) ≤ (X : ℝ) ^ ((11 : ℝ) / 15) := by
        have hz13 := Real.rpow_le_rpow hz_posR.le hz_le_X13 (by norm_num : (0 : ℝ) ≤ 11 / 5)
        rwa [← Real.rpow_mul hX_posR.le, show ((1 : ℝ) / 3) * (11 / 5) = 11 / 15 by norm_num] at hz13
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hlog_ub : (Real.log (p₁ : ℝ)) ^ 2 ≤ (225 / 4 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 15) := by
      have hlogp_le_X : Real.log (p₁ : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hp₁_pos (by exact_mod_cast hX)
      have hlogX_le : Real.log (X : ℝ) ≤ (15 / 2 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 15) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_posR ((2 : ℝ) / 15))
        rw [Real.log_rpow hX_posR] at h
        linarith
      have hsq := pow_le_pow_left₀ hlogp₁_pos.le (le_trans hlogp_le_X hlogX_le) 2
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_posR.le] at hsq
      norm_num at hsq ⊢; linarith
    rw [le_div_iff₀ (pow_pos hlogp₁_pos 2)]
    calc (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2
        ≤ (Cτ ^ (2 * r) * (X : ℝ) ^ ((11 : ℝ) / 15)) * ((225 / 4 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 15)) :=
          mul_le_mul hsq_le hlog_ub (sq_nonneg _) (by positivity)
      _ = Cτ ^ (2 * r) * (225 / 4 : ℝ) *
            ((X : ℝ) ^ ((11 : ℝ) / 15) * (X : ℝ) ^ ((4 : ℝ) / 15)) := by ring
      _ = Cτ ^ (2 * r) * (225 / 4 : ℝ) * (X : ℝ) := by
          rw [← Real.rpow_add hX_posR, show (11 : ℝ) / 15 + 4 / 15 = 1 by norm_num, Real.rpow_one]
  have hCsel_split : C_sel * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 =
      (1 / c_L) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 +
      Cτ ^ (2 * r) * (225 / 4) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 := by
    dsimp only [C_sel]; ring
  linarith

/-- **[Block 2 — T3 (100% Unconditional All-Odd-Prime Selberg Upper Bound, ZERO GRH!)]**:
For EVERY odd prime `r ≥ 3`, there exist unconditional constants `P₀ : ℕ` and `C_sel > 0` such
that for every odd perfect number `n` with `P₀ ≤ n.minFac` and every `X ≥ n.minFac`,
`#{q ∈ n.primeFactors : q ≤ X ∧ r ∣ v_q(n) + 1} ≤ C_sel * X / (log n.minFac)²`. -/
theorem opn_odd_prime_dvd_exp_succ_selberg_card_le
    {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    ∃ P₀ : ℕ, ∃ C_sel : ℝ, 0 < C_sel ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        ∀ X : ℕ, n.minFac ≤ X →
          ((n.primeFactors.filter (fun q ↦ q ≤ X ∧ r ∣ n.factorization q + 1)).card : ℝ) ≤
            C_sel * (X : ℝ) / (Real.log (n.minFac : ℝ)) ^ 2 := by
  obtain ⟨C_r, hCr_pos, hMert⟩ := mertens_mod_odd_prime_one_bounds hr hr3
  exact opn_odd_prime_dvd_exp_succ_selberg_card_le_of_mertens hr hr3 hCr_pos
    fun a N ha haN ↦ (hMert a N ha haN).1

/-! ### Block 3 — Zero-GRH Discharge of `SuperNortonConcentrationStmt` & Unconditional Norton-Scale High-Exp Count -/

private theorem sum_biUnion_le_aops {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℕ)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private theorem dyadic_shell_cover_aops {A : Finset ℕ} {p₁ K : ℕ} (hp₁ : 1 ≤ p₁)
    (hA : ∀ q ∈ A, p₁ ≤ q ∧ q < 2 ^ K * p₁) :
    A ⊆ (Finset.range K).biUnion
      (fun k ↦ A.filter (fun q ↦ 2 ^ k * p₁ ≤ q ∧ q < 2 ^ (k + 1) * p₁)) := by
  intro q hq
  obtain ⟨hpq, hqlt⟩ := hA q hq
  set k : ℕ := Nat.log 2 (q / p₁)
  have hdiv_pos : 1 ≤ q / p₁ := Nat.div_pos hpq hp₁
  have h2k_le : 2 ^ k ≤ q / p₁ := Nat.pow_log_le_self 2 (by omega)
  have hlt_2k1 : q / p₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (q / p₁)
  have hlo : 2 ^ k * p₁ ≤ q := le_trans (Nat.mul_le_mul_right p₁ h2k_le) (Nat.div_mul_le_self q p₁)
  have hhi : q < 2 ^ (k + 1) * p₁ := by
    have h1 : q / p₁ + 1 ≤ 2 ^ (k + 1) := hlt_2k1
    have h2 : q < (q / p₁ + 1) * p₁ := by rw [mul_comm]; exact Nat.lt_mul_div_succ q hp₁
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right p₁ h1)
  have hk_lt : k < K := by
    by_contra hge
    have hpow : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ K * p₁ ≤ q := le_trans (Nat.mul_le_mul_right p₁ hpow) hlo
    omega
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hq, hlo, hhi⟩⟩

private theorem opn_facts_and_abundancy_aops {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    3 ≤ n.minFac ∧ Odd n.minFac ∧
    (∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1) ∧
    Real.log 2 < (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) := by
  have hn_pos : 0 < n := hperf.2
  have hn1 : n ≠ 1 := fun h1 ↦ by
    rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega
  have hmf_pr : n.minFac.Prime := Nat.minFac_prime hn1
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_odd : Odd n.minFac := Odd.of_dvd_nat hodd hmf_dvd
  have hmf3 : 3 ≤ n.minFac := by have := hmf_pr.two_le; have := Nat.odd_iff.mp hmf_odd; omega
  have hq_all : ∀ q ∈ n.primeFactors,
      q.Prime ∧ Odd q ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1 := fun q hq ↦
    ⟨Nat.prime_of_mem_primeFactors hq, Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hq),
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq),
      le_nthLargestPrimeFactor_one_of_mem hq⟩
  have hmf_mem : n.minFac ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_pos.ne').mpr ⟨hmf_pr, hmf_dvd⟩
  have hmf_le_P1 : n.minFac ≤ nthLargestPrimeFactor n 1 := (hq_all n.minFac hmf_mem).2.2.2
  have hab : Real.log 2 < (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) := by
    have hreal : ((2 * ∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℝ) <
        ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (abundancy_radical_totient_bound n hperf).2
    push_cast at hreal
    have hprod_pos : (0 : ℝ) < ∏ q ∈ n.primeFactors, ((q - 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun q hq ↦ by
        exact_mod_cast (show 0 < q - 1 by have := (hq_all q hq).1.two_le; omega)
    have hlog := Real.log_lt_log (by positivity) hreal
    rw [Real.log_mul (by norm_num) hprod_pos.ne',
      Real.log_prod fun q hq ↦ by
        exact_mod_cast (show q - 1 ≠ 0 by have := (hq_all q hq).1.two_le; omega),
      Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr (hq_all q hq).1.ne_zero] at hlog
    have hlog_diff : Real.log 2 <
        ∑ q ∈ n.primeFactors, (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_sub_distrib]; linarith
    have hsum_log : Real.log 2 <
        ∑ q ∈ n.primeFactors, (1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ))) := by
      refine lt_of_lt_of_le hlog_diff (Finset.sum_le_sum fun q hq ↦ ?_)
      have hq2 := (hq_all q hq).1.two_le
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hqm1_pos)
      rw [Real.log_div hq_pos.ne' hqm1_pos.ne'] at h1
      have hcast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show q = (q - 1) + 1 by omega)
      have : (q : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 =
          1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by
        rw [hcast]; field_simp; ring
      linarith
    have htail : ∑ q ∈ n.primeFactors, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) ≤
        1 / ((n.minFac : ℝ) - 1) := by
      calc _ ≤ ∑ k ∈ Finset.Icc n.minFac (nthLargestPrimeFactor n 1),
              (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun q hq ↦ Finset.mem_Icc.mpr ⟨(hq_all q hq).2.2.1, (hq_all q hq).2.2.2⟩)
              fun k hk _ ↦ sub_nonneg.mpr (one_div_le_one_div_of_le
                (by exact_mod_cast (show 0 < k - 1 by have := (Finset.mem_Icc.mp hk).1; omega))
                (by exact_mod_cast Nat.sub_le k 1))
        _ = 1 / ((n.minFac - 1 : ℕ) : ℝ) - 1 / (nthLargestPrimeFactor n 1 : ℝ) :=
            sum_Icc_sub_succ_aops n.minFac (nthLargestPrimeFactor n 1) (fun j ↦ 1 / (j : ℝ))
              hmf_le_P1
        _ ≤ _ := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            linarith [show (0 : ℝ) ≤ 1 / (nthLargestPrimeFactor n 1 : ℝ) by positivity]
    rw [Finset.sum_add_distrib] at hsum_log; linarith
  exact ⟨hmf3, hmf_odd, hq_all, hab⟩

private theorem opn_PS_selberg_card_le_aops
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r) :
    ∃ P_PS : ℕ, ∃ C_PS : ℝ, 0 < C_PS ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P_PS ≤ n.minFac →
        ∀ X : ℕ, n.minFac ≤ X →
          ((n.primeFactors.filter (fun q ↦ q ≤ X ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1)).card : ℝ) ≤
            C_PS * (X : ℝ) / (Real.log (n.minFac : ℝ)) ^ 2 := by
  classical
  induction PS using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, zero_lt_one, fun n _ _ _ X _ ↦ ?_⟩
    have hemp : n.primeFactors.filter
        (fun q ↦ q ≤ X ∧ ∃ r ∈ (∅ : Finset ℕ), r ∣ n.factorization q + 1) = ∅ := by
      simp only [Finset.notMem_empty, false_and, exists_false, and_false, Finset.filter_false]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  | insert r S hrS ih =>
    have hr_info := hPS r (Finset.mem_insert_self r S)
    have hr3 : 3 ≤ r := by
      have := hr_info.1.two_le; have := Nat.odd_iff.mp hr_info.2; omega
    obtain ⟨P_r, C_r, hCr_pos, hSel_r⟩ := opn_odd_prime_dvd_exp_succ_selberg_card_le hr_info.1 hr3
    obtain ⟨P_S, C_S, hCS_pos, hSel_S⟩ := ih fun s hs ↦ hPS s (Finset.mem_insert_of_mem hs)
    refine ⟨max P_r P_S, C_r + C_S, by linarith, fun n hodd hperf hP X hX ↦ ?_⟩
    set A := n.primeFactors.filter (fun q ↦ q ≤ X ∧ r ∣ n.factorization q + 1)
    set B := n.primeFactors.filter (fun q ↦ q ≤ X ∧ ∃ s ∈ S, s ∣ n.factorization q + 1)
    have hsub : n.primeFactors.filter
          (fun q ↦ q ≤ X ∧ ∃ s ∈ insert r S, s ∣ n.factorization q + 1) ⊆ A ∪ B := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqn, hqX, s, hs, hsdvd⟩
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hqn, hqX, hsdvd⟩)
      · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hqn, hqX, s, hsS, hsdvd⟩)
    have hcard_le : ((n.primeFactors.filter
          (fun q ↦ q ≤ X ∧ ∃ s ∈ insert r S, s ∣ n.factorization q + 1)).card : ℝ) ≤
        (A.card : ℝ) + (B.card : ℝ) := by
      have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
      exact_mod_cast hnat
    have hA := hSel_r n hodd hperf (le_trans (le_max_left P_r P_S) hP) X hX
    have hB := hSel_S n hodd hperf (le_trans (le_max_right P_r P_S) hP) X hX
    have hadd : C_r * (X : ℝ) / (Real.log (n.minFac : ℝ)) ^ 2 +
        C_S * (X : ℝ) / (Real.log (n.minFac : ℝ)) ^ 2 =
        (C_r + C_S) * (X : ℝ) / (Real.log (n.minFac : ℝ)) ^ 2 := by ring
    linarith

/-- Finite set of smallest odd prime factors of `2 * j + 1` for `1 ≤ j ≤ K`. -/
@[expose] def psUpTo (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).image (fun j ↦ (2 * j + 1).minFac)

theorem psUpTo_prime_odd (K : ℕ) : ∀ r ∈ psUpTo K, r.Prime ∧ Odd r := by
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hpr : (2 * j + 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hodd : Odd (2 * j + 1).minFac :=
    Odd.of_dvd_nat ⟨j, by ring⟩ (Nat.minFac_dvd (2 * j + 1))
  exact ⟨hpr, hodd⟩

private theorem opn_non_psUpTo_subset_aops {n K : ℕ} (P : OddPerfectParams n) :
    n.primeFactors.filter (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1)) ⊆
      insert P.p (n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)) := by
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hqn, hno⟩
  rw [Finset.mem_insert]
  by_cases hqp : q = P.p
  · exact Or.inl hqp
  · right
    refine Finset.mem_filter.mpr ⟨hqn, ?_⟩
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have hfact_q : n.factorization q = 2 * P.m.factorization q := by
      have h1 : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
        congrArg (fun x ↦ x.factorization q) P.hn_eq
      rw [h1, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hq_pos : 1 ≤ n.factorization q :=
      (Nat.prime_of_mem_primeFactors hqn).dvd_iff_one_le_factorization
        (by rw [P.hn_eq]; exact (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos hm_pos 2)).ne') |>.mp
        (Nat.dvd_of_mem_primeFactors hqn)
    by_contra hle
    have hj_mem : P.m.factorization q ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hr_mem : (2 * P.m.factorization q + 1).minFac ∈ psUpTo K :=
      Finset.mem_image.mpr ⟨P.m.factorization q, hj_mem, rfl⟩
    exact hno _ hr_mem (hfact_q ▸ Nat.minFac_dvd (2 * P.m.factorization q + 1))

/-- **[Block 3 — T1 (100% Unconditional Smooth Super-Norton Super-Polynomial Growth, ZERO GRH!)]**:
For EVERY finite set `PS` of odd primes and EVERY `β < 2`, there exist unconditional constants
`P₀ : ℕ` and `c₀ > 0` such that every odd perfect number `n` with `P₀ ≤ n.minFac` and
`#{q ∣ n : ∀ r ∈ PS, ¬ (r ∣ v_q(n) + 1)} ≤ (n.minFac)^β` satisfies BOTH
`exp(c₀ * (log n.minFac)²) < nthLargestPrimeFactor n 1` and
`exp(c₀ * (log n.minFac)²) < omega n`. -/
theorem unconditional_smooth_super_norton_superpoly
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r) {β : ℝ} (hβ : β < 2) :
    ∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
          (n.minFac : ℝ) ^ β →
        Real.exp (c₀ * (Real.log (n.minFac : ℝ)) ^ 2) < (nthLargestPrimeFactor n 1 : ℝ) ∧
        Real.exp (c₀ * (Real.log (n.minFac : ℝ)) ^ 2) < (omega n : ℝ) := by
  obtain ⟨P_PS, C_PS, hCPS_pos, hSel⟩ := opn_PS_selberg_card_le_aops PS hPS
  set γ : ℝ := max (3 / 2) ((β + 2) / 2)
  have hγ_ge : (3 / 2 : ℝ) ≤ γ := le_max_left _ _
  have hγ_lt2 : γ < 2 := max_lt (by norm_num) (by linarith)
  have hβ_lt_γ : β < γ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hγβ_pos : 0 < γ - β := by linarith
  have hγ_pos : 0 < γ := by linarith
  set δ : ℝ := (Real.log 2 - Real.log γ) / 2
  have hδ_pos : 0 < δ := by
    have : Real.log γ < Real.log 2 := Real.log_lt_log hγ_pos hγ_lt2
    dsimp only [δ]; linarith
  set c₁ : ℝ := δ / (24 * C_PS)
  have hc₁_pos : 0 < c₁ := by positivity
  set c₀ : ℝ := c₁ / 2
  have hc₀_pos : 0 < c₀ := by positivity
  set L_thr : ℝ := max (max 4 (4 / ((γ - β) * δ))) (max (max (17 / δ) (2 / c₁)) (2 / (c₁ * δ)))
  set P₀ : ℕ := max (max 4 P_PS) (Nat.ceil (Real.exp L_thr))
  refine ⟨P₀, c₀, hc₀_pos, fun n hodd hperf hP₀ hH ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  have hPPS_le : P_PS ≤ p₁ := le_trans (le_trans (le_max_right 4 P_PS) (le_max_left _ _)) hP₀
  have hp₁4 : 4 ≤ p₁ := le_trans (le_trans (le_max_left 4 P_PS) (le_max_left _ _)) hP₀
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : Real.exp L_thr ≤ (p₁ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right (max 4 P_PS) _) hP₀)
  have hlogp_ge : L_thr ≤ Real.log (p₁ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos L_thr) hexp_le
    rwa [Real.log_exp] at h
  have hlogp4 : 4 ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogp_ge
  have hlogp_pos : 0 < Real.log (p₁ : ℝ) := by linarith
  obtain ⟨hmf3, _, hq_all, hab⟩ := opn_facts_and_abundancy_aops hodd hperf
  set H : Finset ℕ := n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))
  set Y : ℝ := Real.exp (c₁ * (Real.log (p₁ : ℝ)) ^ 2)
  have hY_pos : 0 < Y := Real.exp_pos _
  set X_Y : ℕ := ⌊Y⌋₊
  have hH_sum : ∑ q ∈ H, (1 : ℝ) / (q : ℝ) ≤ Real.log γ + δ / 2 := by
    set U : ℕ := ⌊(p₁ : ℝ) ^ γ⌋₊
    have hp₁_le_U : p₁ ≤ U := by
      refine Nat.le_floor ?_
      have h1 : (p₁ : ℝ) ^ (1 : ℝ) ≤ (p₁ : ℝ) ^ γ :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p₁ by omega)) (by linarith)
      rwa [Real.rpow_one] at h1
    have hsplitH := (Finset.sum_filter_add_sum_filter_not H (· ≤ U) (fun q ↦ (1 : ℝ) / (q : ℝ))).symm
    have hH_lo : ∑ q ∈ H.filter (· ≤ U), (1 : ℝ) / (q : ℝ) ≤ Real.log γ + δ / 4 := by
      have hsub : H.filter (· ≤ U) ⊆ (Finset.Icc p₁ U).filter Nat.Prime := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqH, hqU⟩
        have hqn := (Finset.mem_filter.mp hqH).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hq_all q hqn).2.2.1, hqU⟩, (hq_all q hqn).1⟩
      have hm := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
        (mertens_second_upper hmf3 hp₁_le_U)
      have hlogU_le : Real.log (U : ℝ) / Real.log (p₁ : ℝ) ≤ γ := by
        rw [div_le_iff₀ hlogp_pos]
        have hU_le : (U : ℝ) ≤ (p₁ : ℝ) ^ γ := Nat.floor_le (Real.rpow_nonneg hp₁_pos.le _)
        have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog := Real.log_le_log hU_pos hU_le
        rw [Real.log_rpow hp₁_pos] at hlog; linarith
      have hlograt : Real.log (Real.log (U : ℝ) / Real.log (p₁ : ℝ)) ≤ Real.log γ :=
        Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (show 1 < U by omega))) hlogp_pos)
          hlogU_le
      have herr17 : (17 / 4 : ℝ) / Real.log (p₁ : ℝ) ≤ δ / 4 := by
        have h17 : 17 / δ ≤ Real.log (p₁ : ℝ) :=
          le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
            hlogp_ge
        rw [div_le_iff₀ hδ_pos] at h17
        rw [div_le_div_iff₀ hlogp_pos (by norm_num)]; linarith
      linarith
    have hH_hi : ∑ q ∈ H.filter (fun q ↦ ¬ q ≤ U), (1 : ℝ) / (q : ℝ) ≤ δ / 4 := by
      have h1 : ∑ q ∈ H.filter (fun q ↦ ¬ q ≤ U), (1 : ℝ) / (q : ℝ) ≤
          (H.card : ℝ) / (p₁ : ℝ) ^ γ := by
        calc _ ≤ ∑ _q ∈ H.filter (fun q ↦ ¬ q ≤ U), (1 : ℝ) / (p₁ : ℝ) ^ γ :=
              Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp₁_pos γ)
                (le_of_lt (Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq).2)))
          _ = ((H.filter (fun q ↦ ¬ q ≤ U)).card : ℝ) / (p₁ : ℝ) ^ γ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ (H.card : ℝ) / (p₁ : ℝ) ^ γ :=
              div_le_div_of_nonneg_right
                (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
                (Real.rpow_nonneg hp₁_pos.le _)
      have h2 : (H.card : ℝ) / (p₁ : ℝ) ^ γ ≤ (p₁ : ℝ) ^ (β - γ) := by
        rw [Real.rpow_sub hp₁_pos]
        exact div_le_div_of_nonneg_right hH (Real.rpow_nonneg hp₁_pos.le _)
      have h3 : (p₁ : ℝ) ^ (β - γ) ≤ δ / 4 := by
        rw [Real.rpow_def_of_pos hp₁_pos,
          show Real.log (p₁ : ℝ) * (β - γ) = -((γ - β) * Real.log (p₁ : ℝ)) by ring, Real.exp_neg]
        have harg : 4 / δ ≤ (γ - β) * Real.log (p₁ : ℝ) := by
          have hge : 4 / ((γ - β) * δ) ≤ Real.log (p₁ : ℝ) :=
            le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogp_ge
          rw [div_le_iff₀ (mul_pos hγβ_pos hδ_pos)] at hge
          rw [div_le_iff₀ hδ_pos]; linarith
        have hexp : 4 / δ ≤ Real.exp ((γ - β) * Real.log (p₁ : ℝ)) :=
          le_trans harg (by linarith [Real.add_one_le_exp ((γ - β) * Real.log (p₁ : ℝ))])
        rw [inv_eq_one_div]
        have hinv := one_div_le_one_div_of_le (by positivity) hexp
        rwa [one_div_div] at hinv
      exact le_trans (le_trans h1 h2) h3
    linarith
  have hSPS_sum : ∑ q ∈ n.primeFactors.filter
      (fun q ↦ q ≤ X_Y ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1), (1 : ℝ) / (q : ℝ) ≤ δ / 4 := by
    set S_PS := n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1)
    set K : ℕ := Nat.ceil (c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2) + 1
    set Sh : ℕ → Finset ℕ := fun k ↦ S_PS.filter (fun q ↦ 2 ^ k * p₁ ≤ q ∧ q < 2 ^ (k + 1) * p₁)
    have hXY_lt : X_Y < 2 ^ K * p₁ := by
      have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hK_ge : c₁ * (Real.log (p₁ : ℝ)) ^ 2 ≤ (K : ℝ) * Real.log 2 := by
        have h1 : c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2 ≤ (K : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
        exact (div_le_iff₀ hlog2_pos).mp h1
      have hY_le_2K : Y ≤ (2 : ℝ) ^ K := by
        dsimp only [Y]
        have h2K : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos (by norm_num) K)]
        rw [h2K]
        exact Real.exp_le_exp.mpr hK_ge
      have hY_lt : Y < ((2 ^ K * p₁ : ℕ) : ℝ) := by
        push_cast
        have hp₁_gt1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (show 1 < p₁ by omega)
        have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
        nlinarith
      exact_mod_cast lt_of_le_of_lt (Nat.floor_le hY_pos.le) hY_lt
    have hcov : S_PS ⊆ (Finset.range K).biUnion Sh :=
      dyadic_shell_cover_aops (by omega) fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqn, hqXY, _⟩
        exact ⟨(hq_all q hqn).2.2.1, lt_of_le_of_lt hqXY hXY_lt⟩
    have hshell : ∀ k ∈ Finset.range K,
        ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ≤ 2 * C_PS / (Real.log (p₁ : ℝ)) ^ 2 := fun k _ ↦ by
      set Xk : ℕ := 2 ^ (k + 1) * p₁
      have hXk_ge : p₁ ≤ Xk := Nat.le_mul_of_pos_left p₁ (pow_pos (by decide) _)
      have hSh_sub : Sh k ⊆ n.primeFactors.filter
          (fun q ↦ q ≤ Xk ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqS, _, hqlt⟩
        rcases Finset.mem_filter.mp hqS with ⟨hqn, _, hex⟩
        exact Finset.mem_filter.mpr ⟨hqn, le_of_lt hqlt, hex⟩
      have hcard : ((Sh k).card : ℝ) ≤ C_PS * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 :=
        le_trans (by exact_mod_cast Finset.card_le_card hSh_sub)
          (hSel n hodd hperf hPPS_le Xk hXk_ge)
      have hterm : ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ≤
          ((Sh k).card : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := by
        calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ)
            ≤ ∑ _q ∈ Sh k, (1 : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := Finset.sum_le_sum fun q hq ↦
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_filter.mp hq).2.1)
          _ = ((Sh k).card : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have halg : (C_PS * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2) / ((2 ^ k * p₁ : ℕ) : ℝ) =
          2 * C_PS / (Real.log (p₁ : ℝ)) ^ 2 := by
        dsimp only [Xk]; push_cast; rw [pow_succ]
        have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp [hp₁_pos.ne', hlogp_pos.ne', h2k_ne]
      calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ)
          ≤ ((Sh k).card : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := hterm
        _ ≤ (C_PS * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2) / ((2 ^ k * p₁ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hcard (by positivity)
        _ = 2 * C_PS / (Real.log (p₁ : ℝ)) ^ 2 := halg
    have hK_le : (K : ℝ) ≤ 3 * c₁ * (Real.log (p₁ : ℝ)) ^ 2 := by
      have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hceil_lt : ((Nat.ceil (c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2) : ℕ) : ℝ) <
          c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hinv_log2 : c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2 ≤
          2 * c₁ * (Real.log (p₁ : ℝ)) ^ 2 := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith [half_lt_log_two_aops, mul_pos hc₁_pos (pow_pos hlogp_pos 2)]
      have h2_le : 2 ≤ c₁ * (Real.log (p₁ : ℝ)) ^ 2 := by
        have h2c : 2 / c₁ ≤ Real.log (p₁ : ℝ) :=
          le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
            hlogp_ge
        rw [div_le_iff₀ hc₁_pos] at h2c
        have hsq : Real.log (p₁ : ℝ) ≤ (Real.log (p₁ : ℝ)) ^ 2 := by nlinarith
        nlinarith
      dsimp only [K]; push_cast; linarith
    calc ∑ q ∈ S_PS, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ (Finset.range K).biUnion Sh, (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) :=
          sum_biUnion_le_aops (Finset.range K) Sh (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
            (fun _ ↦ by positivity)
      _ ≤ ∑ _k ∈ Finset.range K, (2 * C_PS / (Real.log (p₁ : ℝ)) ^ 2) := Finset.sum_le_sum hshell
      _ = (K : ℝ) * (2 * C_PS / (Real.log (p₁ : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * c₁ * (Real.log (p₁ : ℝ)) ^ 2) * (2 * C_PS / (Real.log (p₁ : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = δ / 4 := by dsimp only [c₁]; field_simp [hCPS_pos.ne', hlogp_pos.ne']; ring
  have hlo_cov : ∑ q ∈ n.primeFactors.filter (· ≤ X_Y), (1 : ℝ) / (q : ℝ) ≤
      (∑ q ∈ H, (1 : ℝ) / (q : ℝ)) +
      (∑ q ∈ n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1),
        (1 : ℝ) / (q : ℝ)) := by
    set S_PS := n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1)
    have hsub : n.primeFactors.filter (· ≤ X_Y) ⊆ H ∪ S_PS := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqn, hqXY⟩
      by_cases hex : ∃ r ∈ PS, r ∣ n.factorization q + 1
      · exact Finset.mem_union_right H (Finset.mem_filter.mpr ⟨hqn, hqXY, hex⟩)
      · push Not at hex
        exact Finset.mem_union_left S_PS (Finset.mem_filter.mpr ⟨hqn, hex⟩)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) hsub
      fun _ _ _ ↦ by positivity
    have h2 := Finset.sum_union_inter (s₁ := H) (s₂ := S_PS) (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have hnn : 0 ≤ ∑ q ∈ H ∩ S_PS, (1 : ℝ) / (q : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hpred : 1 / ((p₁ : ℝ) - 1) ≤ δ / 4 := by
    have h1 : Real.log (p₁ : ℝ) ≤ (p₁ : ℝ) - 1 := Real.log_le_sub_one_of_pos hp₁_pos
    have h2 : 1 / ((p₁ : ℝ) - 1) ≤ 1 / Real.log (p₁ : ℝ) := one_div_le_one_div_of_le hlogp_pos h1
    have h17 : 17 / δ ≤ Real.log (p₁ : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hlogp_ge
    rw [div_le_iff₀ hδ_pos] at h17
    have h3 : 1 / Real.log (p₁ : ℝ) ≤ δ / 4 := by
      rw [div_le_div_iff₀ hlogp_pos (by norm_num)]; linarith
    exact le_trans h2 h3
  set Shi : Finset ℕ := n.primeFactors.filter (fun q ↦ ¬ q ≤ X_Y)
  have hsplit_n := (Finset.sum_filter_add_sum_filter_not n.primeFactors (· ≤ X_Y)
    (fun q ↦ (1 : ℝ) / (q : ℝ))).symm
  have hShi_gt : δ < ∑ q ∈ Shi, (1 : ℝ) / (q : ℝ) := by
    have hγδ : Real.log γ + δ = Real.log 2 - δ := by dsimp only [δ]; ring
    linarith
  have hShi_le : ∑ q ∈ Shi, (1 : ℝ) / (q : ℝ) ≤ (Shi.card : ℝ) / Y := by
    calc ∑ q ∈ Shi, (1 : ℝ) / (q : ℝ)
        ≤ ∑ _q ∈ Shi, (1 : ℝ) / Y := Finset.sum_le_sum fun q hq ↦
          one_div_le_one_div_of_le hY_pos
            (le_of_lt (Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq).2)))
      _ = (Shi.card : ℝ) / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hShi_card_gt : δ * Y < (Shi.card : ℝ) := by
    have h := lt_of_lt_of_le hShi_gt hShi_le
    rwa [lt_div_iff₀ hY_pos] at h
  have hδY_ge : Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) ≤ δ * Y := by
    have h2cd : 2 / (c₁ * δ) ≤ Real.log (p₁ : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogp_ge
    rw [div_le_iff₀ (mul_pos hc₁_pos hδ_pos)] at h2cd
    have h1δ_le : 1 / δ ≤ c₀ * (Real.log (p₁ : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hδ_pos]
      have hsq : Real.log (p₁ : ℝ) ≤ (Real.log (p₁ : ℝ)) ^ 2 := by nlinarith
      dsimp only [c₀]; nlinarith
    have hexp_ge : 1 / δ ≤ Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) :=
      le_trans h1δ_le (by linarith [Real.add_one_le_exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2)])
    have hY_sq : Y = Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) *
        Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) := by
      dsimp only [Y, c₀]; rw [← Real.exp_add]; congr 1; ring
    rw [hY_sq]
    have h1 : 1 ≤ δ * Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hexp_ge hδ_pos.le
      rwa [mul_one_div_cancel hδ_pos.ne'] at h
    nlinarith [Real.exp_pos (c₀ * (Real.log (p₁ : ℝ)) ^ 2)]
  have hShi_ne : Shi.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (Shi.card : ℝ) := lt_trans (mul_pos hδ_pos hY_pos) hShi_card_gt
    exact_mod_cast hpos)
  obtain ⟨q₀, hq₀⟩ := hShi_ne
  have hP1_gt : Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) < (nthLargestPrimeFactor n 1 : ℝ) := by
    have hexp_lt_Y : Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) < Y := by
      dsimp only [Y, c₀]; exact Real.exp_lt_exp.mpr (by nlinarith [pow_pos hlogp_pos 2])
    have hY_lt_q₀ : Y < (q₀ : ℝ) := Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq₀).2)
    have hq₀_le : (q₀ : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) := by
      exact_mod_cast (hq_all q₀ (Finset.mem_filter.mp hq₀).1).2.2.2
    linarith
  have hω_gt : Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) < (omega n : ℝ) := by
    have hle : (Shi.card : ℝ) ≤ (omega n : ℝ) := by
      unfold omega; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    linarith
  exact ⟨hP1_gt, hω_gt⟩

/-- **[Block 3 — T2 (HISTORIC 100% UNCONDITIONAL ZERO-GRH DISCHARGE OF `SuperNortonConcentrationStmt`)]**:
Complete unconditional proof of `SuperNortonConcentrationStmt` for ALL `K ≥ 1`, `β < 2`, `A > 0`
(ZERO GRH, ZERO PNT, ZERO `abc`). -/
theorem super_norton_concentration_unconditional : SuperNortonConcentrationStmt := by
  intro K _hK β A hβ hA
  set β' : ℝ := (max 1 β + 2) / 2
  have hβ'_gt1 : 1 < β' := by dsimp only [β']; linarith [le_max_left 1 β]
  have hβ'_lt2 : β' < 2 := by dsimp only [β']; linarith [max_lt (by norm_num : (1 : ℝ) < 2) hβ]
  have hβ_lt_β' : β < β' := by dsimp only [β']; linarith [le_max_right 1 β]
  obtain ⟨P₁, c₀, hc₀_pos, hP₁⟩ :=
    unconditional_smooth_super_norton_superpoly (psUpTo K) (psUpTo_prime_odd K) hβ'_lt2
  set P₂ : ℕ := max 3 ⌈(2 : ℝ) ^ (1 / (β' - max 0 β))⌉₊
  set P₃ : ℕ := ⌈Real.exp (A / c₀)⌉₊ + 1
  refine ⟨max P₁ (max P₂ P₃), fun n hodd hperf hmin hH_ub ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hP₁_le : P₁ ≤ n.minFac := le_trans (le_max_left _ _) hmin
  have hP₂_le : P₂ ≤ n.minFac := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hmin)
  have hP₃_le : P₃ ≤ n.minFac := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hmin)
  have hmf3 : (3 : ℝ) ≤ (n.minFac : ℝ) := by
    exact_mod_cast le_trans (le_max_left 3 _) hP₂_le
  have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := by linarith
  have hcard_le :
      ((n.primeFactors.filter (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        (n.minFac : ℝ) ^ β' := by
    have hnat := (Finset.card_le_card (opn_non_psUpTo_subset_aops (K := K) P)).trans
      (Finset.card_insert_le _ _)
    have hstep : ((n.primeFactors.filter
          (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        (n.minFac : ℝ) ^ β + 1 := by
      have : ((n.primeFactors.filter
            (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
          ((n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)).card : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    have hgap_pos : 0 < β' - max 0 β := by
      have : max 0 β < β' := max_lt (by linarith) hβ_lt_β'; linarith
    have h2le : (2 : ℝ) ≤ (n.minFac : ℝ) ^ (β' - max 0 β) := by
      have hp_big : (2 : ℝ) ^ (1 / (β' - max 0 β)) ≤ (n.minFac : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right 3 _) hP₂_le))
      have hpow := Real.rpow_le_rpow (by positivity) hp_big hgap_pos.le
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hgap_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hpow_ge1 : (1 : ℝ) ≤ (n.minFac : ℝ) ^ max 0 β :=
      Real.one_le_rpow (by linarith) (le_max_left 0 β)
    have hβ_le_max : (n.minFac : ℝ) ^ β ≤ (n.minFac : ℝ) ^ max 0 β :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right 0 β)
    have h2mul : (2 : ℝ) * (n.minFac : ℝ) ^ max 0 β ≤ (n.minFac : ℝ) ^ β' := by
      calc (2 : ℝ) * (n.minFac : ℝ) ^ max 0 β
          ≤ (n.minFac : ℝ) ^ (β' - max 0 β) * (n.minFac : ℝ) ^ max 0 β :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = (n.minFac : ℝ) ^ β' := by rw [← Real.rpow_add hmf_pos]; ring_nf
    linarith
  have hω_exp := (hP₁ n hodd hperf hP₁_le hcard_le).2
  have hexp_lt : Real.exp (A / c₀) < (n.minFac : ℝ) := by
    have h1 : Real.exp (A / c₀) ≤ (⌈Real.exp (A / c₀)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (P₃ : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hP₃_le
    dsimp only [P₃] at h2; push_cast at h2; linarith
  have hlog_gt : A / c₀ < Real.log (n.minFac : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (n.minFac : ℝ) :=
    lt_trans (div_pos hA hc₀_pos) hlog_gt
  have hpA_le : (n.minFac : ℝ) ^ A ≤ Real.exp (c₀ * (Real.log (n.minFac : ℝ)) ^ 2) := by
    rw [Real.rpow_def_of_pos hmf_pos]
    refine Real.exp_le_exp.mpr ?_
    have hA_lt : A < Real.log (n.minFac : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).mp hlog_gt
    nlinarith
  exact lt_of_le_of_lt hpA_le hω_exp

/-- **[Block 3 — T3 (100% Unconditional Constant-Fraction Norton-Scale High-Exp Count, ZERO GRH, ZERO PNT!)]**:
For EVERY `K ≥ 1` and `C > 0`, every odd perfect number with sufficiently large `p₁ = n.minFac`
at Norton scale `ω(n) ≤ C * p₁² / log p₁` has at least `10⁻⁶ * p₁² / log p₁` distinct prime factors
with exponent `> 2 * K`. -/
theorem unconditional_super_norton_high_exp_norton_scale
    (K : ℕ) (_hK : 1 ≤ K) {C : ℝ} (hC : 0 < C) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (omega n : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) →
      (1 / (10 ^ 6 : ℝ)) * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) ≤
        ((n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)).card : ℝ) := by
  obtain ⟨P_K, C_K, hCK_pos, hSelK⟩ := opn_PS_selberg_card_le_aops (psUpTo K) (psUpTo_prime_odd K)
  set D : ℝ := max 1 (4 * C)
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hD_ge4C : 4 * C ≤ D := le_max_right _ _
  have hD_pos : 0 < D := by linarith
  set L₀ : ℝ := max 13 (4 * C_K * D * Real.exp 12)
  set P₀ : ℕ := max (max 576 P_K) (Nat.ceil (Real.exp L₀))
  refine ⟨P₀, fun n hodd hperf hP₀ hω_ub ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  set H : Finset ℕ := n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)
  by_contra hH_lt
  push Not at hH_lt
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  obtain ⟨hmf3, _, hq_all, hab⟩ := opn_facts_and_abundancy_aops hodd hperf
  have hp₁_576 : 576 ≤ p₁ := le_trans (le_trans (le_max_left 576 P_K) (le_max_left _ _)) hP₀
  have hPK_le : P_K ≤ p₁ := le_trans (le_trans (le_max_right 576 P_K) (le_max_left _ _)) hP₀
  have hexp_le : Real.exp L₀ ≤ (p₁ : ℝ) := by
    have h1 : (Nat.ceil (Real.exp L₀) : ℝ) ≤ (p₁ : ℝ) := by
      exact_mod_cast le_trans (le_max_right (max 576 P_K) _) hP₀
    exact le_trans (Nat.le_ceil _) h1
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp_geL₀ : L₀ ≤ Real.log (p₁ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos L₀) hexp_le
    rwa [Real.log_exp] at h
  have hlogp13 : 13 ≤ Real.log (p₁ : ℝ) := le_trans (le_max_left _ _) hlogp_geL₀
  have hlogp_sel : 4 * C_K * D * Real.exp 12 ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_max_right _ _) hlogp_geL₀
  have hlogp_pos : 0 < Real.log (p₁ : ℝ) := by linarith
  set Y : ℝ := Real.exp (-12) * (p₁ : ℝ) ^ 2
  have hY_pos : 0 < Y := by positivity
  set X₁ : ℕ := ⌊Y⌋₊
  set Z : ℝ := D * (p₁ : ℝ) ^ 2
  have hZ_pos : 0 < Z := by positivity
  set X₂ : ℕ := ⌊Z⌋₊
  have hp₁_le_X₁ : p₁ ≤ X₁ := by
    refine Nat.le_floor ?_
    have h1 : 1 < Real.exp (-12) * (p₁ : ℝ) := by
      rw [← Real.exp_log hp₁_pos, ← Real.exp_add]
      exact Real.one_lt_exp_iff.mpr (by linarith)
    dsimp only [Y]; nlinarith
  have hp₁_le_X₂ : p₁ ≤ X₂ := by
    refine Nat.le_floor ?_
    have hp1_gt1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (show 1 < p₁ by omega)
    dsimp only [Z]; nlinarith
  set S₁ : Finset ℕ := n.primeFactors.filter (· ≤ X₁)
  set S₂ : Finset ℕ := H.filter (fun q ↦ ¬ q ≤ X₁)
  set S₃ : Finset ℕ := {P.p}
  set S₄ : Finset ℕ :=
    n.primeFactors.filter (fun q ↦ ¬ q ≤ X₁ ∧ q ≤ X₂ ∧ ∃ r ∈ psUpTo K, r ∣ n.factorization q + 1)
  set S₅ : Finset ℕ := n.primeFactors.filter (fun q ↦ ¬ q ≤ X₂)
  have hcov : n.primeFactors ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ := by
    intro q hq
    simp only [Finset.mem_union]
    by_cases h1 : q ≤ X₁
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hq, h1⟩))))
    · by_cases h2 : q ≤ X₂
      · by_cases hpq : q = P.p
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_singleton.mpr hpq)))
        · by_cases hex : ∃ r ∈ psUpTo K, r ∣ n.factorization q + 1
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hq, h1, h2, hex⟩))
          · push Not at hex
            have hmem := opn_non_psUpTo_subset_aops (K := K) P (Finset.mem_filter.mpr ⟨hq, hex⟩)
            have hqH : q ∈ H := (Finset.mem_insert.mp hmem).resolve_left hpq
            exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hqH, h1⟩))))
      · exact Or.inr (Finset.mem_filter.mpr ⟨hq, h2⟩)
  -- Piece 1: `∑_{q ∈ S₁} 1/q ≤ log 2 - (7/4) / log p₁`
  have hP1_sum : ∑ q ∈ S₁, (1 : ℝ) / (q : ℝ) ≤ Real.log 2 - (7 / 4 : ℝ) / Real.log (p₁ : ℝ) := by
    have hsub : S₁ ⊆ (Finset.Icc p₁ X₁).filter Nat.Prime := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqn, hqX₁⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hq_all q hqn).2.2.1, hqX₁⟩, (hq_all q hqn).1⟩
    have hm := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
      (mertens_second_upper hmf3 hp₁_le_X₁)
    have hX₁_pos : (0 : ℝ) < (X₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX₁_le : Real.log (X₁ : ℝ) ≤ 2 * Real.log (p₁ : ℝ) - 12 := by
      have h1 := Real.log_le_log hX₁_pos (Nat.floor_le hY_pos.le)
      dsimp only [Y] at h1
      rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero 2 hp₁_pos.ne'), Real.log_exp,
        Real.log_pow] at h1
      push_cast at h1; linarith
    have hrat_pos : 0 < Real.log (X₁ : ℝ) / Real.log (p₁ : ℝ) :=
      div_pos (Real.log_pos (by exact_mod_cast (show 1 < X₁ by omega))) hlogp_pos
    have hrat_le : Real.log (X₁ : ℝ) / Real.log (p₁ : ℝ) ≤ 2 - 12 / Real.log (p₁ : ℝ) := by
      rw [div_le_iff₀ hlogp_pos, sub_mul, div_mul_cancel₀ _ hlogp_pos.ne']
      linarith
    have h2u_pos : 0 < 2 - 12 / Real.log (p₁ : ℝ) := by
      have : 12 / Real.log (p₁ : ℝ) < 1 := by rw [div_lt_one hlogp_pos]; linarith
      linarith
    have hlograt : Real.log (Real.log (X₁ : ℝ) / Real.log (p₁ : ℝ)) ≤
        Real.log 2 - 6 / Real.log (p₁ : ℝ) := by
      have ha := Real.log_le_log hrat_pos hrat_le
      have hb := Real.log_le_sub_one_of_pos (div_pos h2u_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div h2u_pos.ne' (by norm_num)] at hb
      have h3 : (2 - 12 / Real.log (p₁ : ℝ)) / 2 - 1 = -(6 / Real.log (p₁ : ℝ)) := by ring
      linarith
    have hconst : Real.log 2 - 6 / Real.log (p₁ : ℝ) + (17 / 4 : ℝ) / Real.log (p₁ : ℝ) =
        Real.log 2 - (7 / 4 : ℝ) / Real.log (p₁ : ℝ) := by ring
    linarith
  -- Piece 2: `∑_{q ∈ S₂} 1/q < (1/4) / log p₁` (using `e^12 < 250000` and `Nat.lt_floor_add_one`)
  have hP2_sum : ∑ q ∈ S₂, (1 : ℝ) / (q : ℝ) < (1 / 4 : ℝ) / Real.log (p₁ : ℝ) := by
    have hgtY : ∀ q ∈ S₂, Y < (q : ℝ) := fun q hq ↦ by
      have hlt : X₁ < q := not_le.mp (Finset.mem_filter.mp hq).2
      have h1 : Y < (X₁ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have h2 : (X₁ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
      linarith
    have hS₂_le : ∑ q ∈ S₂, (1 : ℝ) / (q : ℝ) ≤ (H.card : ℝ) / Y := by
      calc ∑ q ∈ S₂, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ S₂, (1 : ℝ) / Y := Finset.sum_le_sum fun q hq ↦
            one_div_le_one_div_of_le hY_pos (hgtY q hq).le
        _ = (S₂.card : ℝ) / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (H.card : ℝ) / Y :=
            div_le_div_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hY_pos.le
    have hdiv_lt : (H.card : ℝ) / Y < (Real.exp 12 / (10 ^ 6 : ℝ)) / Real.log (p₁ : ℝ) := by
      have h1 := div_lt_div_of_pos_right hH_lt hY_pos
      have heq : ((1 / (10 ^ 6 : ℝ)) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ)) / Y =
          (Real.exp 12 / (10 ^ 6 : ℝ)) / Real.log (p₁ : ℝ) := by
        dsimp only [Y]; rw [Real.exp_neg]
        field_simp [hp₁_pos.ne', hlogp_pos.ne', (Real.exp_pos 12).ne']
      linarith
    have hexp12 : Real.exp 12 < 250000 := by
      have h1 : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h12 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide : 12 ≠ 0)
      rw [← Real.exp_natCast_mul] at h12
      norm_num at h12 ⊢; linarith
    have hfrac : (Real.exp 12 / (10 ^ 6 : ℝ)) / Real.log (p₁ : ℝ) ≤
        (1 / 4 : ℝ) / Real.log (p₁ : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hlogp_pos.le
      linarith
    linarith
  -- Piece 3: `1 / P.p + 1 / (p₁ - 1) ≤ (1/4) / log p₁`
  have hP3_sum : (∑ q ∈ S₃, (1 : ℝ) / (q : ℝ)) + 1 / ((p₁ : ℝ) - 1) ≤
      (1 / 4 : ℝ) / Real.log (p₁ : ℝ) := by
    rw [Finset.sum_singleton]
    have hp_dvd_n : P.p ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
    have hp₁_le_Pp : (p₁ : ℝ) ≤ (P.p : ℝ) := by
      exact_mod_cast Nat.minFac_le_of_dvd P.hp_prime.two_le hp_dvd_n
    have h1 : 1 / (P.p : ℝ) ≤ 1 / (p₁ : ℝ) := one_div_le_one_div_of_le hp₁_pos hp₁_le_Pp
    have h2 : 1 / ((p₁ : ℝ) - 1) ≤ 2 / (p₁ : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 2 ≤ p₁ by omega)
      rw [div_le_div_iff₀ (by linarith) hp₁_pos]; linarith
    have h3 : 3 / (p₁ : ℝ) ≤ (1 / 4 : ℝ) / Real.log (p₁ : ℝ) := by
      have hlog_sq : Real.log (p₁ : ℝ) ≤ 2 * Real.sqrt (p₁ : ℝ) := by
        have hs : 0 < Real.sqrt (p₁ : ℝ) := Real.sqrt_pos.mpr hp₁_pos
        have h := Real.log_le_sub_one_of_pos hs
        rw [Real.log_sqrt hp₁_pos.le] at h; linarith
      have hsq24 : (24 : ℝ) ≤ Real.sqrt (p₁ : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (show 24 ^ 2 ≤ p₁ by omega))
      have hsq_eq : Real.sqrt (p₁ : ℝ) * Real.sqrt (p₁ : ℝ) = (p₁ : ℝ) :=
        Real.mul_self_sqrt hp₁_pos.le
      rw [div_le_div_iff₀ hp₁_pos hlogp_pos]
      nlinarith
    have hsum : 1 / (p₁ : ℝ) + 2 / (p₁ : ℝ) = 3 / (p₁ : ℝ) := by ring
    linarith
  -- Piece 4: `∑_{q ∈ S₄} 1/q ≤ (1/4) / log p₁` (one Selberg call at `X₂`)
  have hP4_sum : ∑ q ∈ S₄, (1 : ℝ) / (q : ℝ) ≤ (1 / 4 : ℝ) / Real.log (p₁ : ℝ) := by
    have hgtY : ∀ q ∈ S₄, Y < (q : ℝ) := fun q hq ↦ by
      have hlt : X₁ < q := not_le.mp (Finset.mem_filter.mp hq).2.1
      have h1 : Y < (X₁ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have h2 : (X₁ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
      linarith
    have hS₄_sub : S₄ ⊆ n.primeFactors.filter
        (fun q ↦ q ≤ X₂ ∧ ∃ r ∈ psUpTo K, r ∣ n.factorization q + 1) := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqn, _, hqX₂, hex⟩
      exact Finset.mem_filter.mpr ⟨hqn, hqX₂, hex⟩
    have hS₄_card : (S₄.card : ℝ) ≤ C_K * Z / (Real.log (p₁ : ℝ)) ^ 2 := by
      have hcard4 : (S₄.card : ℝ) ≤
          ((n.primeFactors.filter
            (fun q ↦ q ≤ X₂ ∧ ∃ r ∈ psUpTo K, r ∣ n.factorization q + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hS₄_sub
      have h1 := le_trans hcard4 (hSelK n hodd hperf hPK_le X₂ hp₁_le_X₂)
      have hX₂_le : (X₂ : ℝ) ≤ Z := Nat.floor_le hZ_pos.le
      exact le_trans h1 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hX₂_le hCK_pos.le) (sq_nonneg _))
    have hS₄_le : ∑ q ∈ S₄, (1 : ℝ) / (q : ℝ) ≤ (S₄.card : ℝ) / Y := by
      calc ∑ q ∈ S₄, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ S₄, (1 : ℝ) / Y := Finset.sum_le_sum fun q hq ↦
            one_div_le_one_div_of_le hY_pos (hgtY q hq).le
        _ = (S₄.card : ℝ) / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hdiv_eq : (C_K * Z / (Real.log (p₁ : ℝ)) ^ 2) / Y =
        (C_K * D * Real.exp 12 / Real.log (p₁ : ℝ)) / Real.log (p₁ : ℝ) := by
      dsimp only [Y, Z]; rw [Real.exp_neg]
      field_simp [hp₁_pos.ne', hlogp_pos.ne', (Real.exp_pos 12).ne']
    have hsel_le : C_K * D * Real.exp 12 / Real.log (p₁ : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hlogp_pos]; linarith
    calc ∑ q ∈ S₄, (1 : ℝ) / (q : ℝ)
        ≤ (S₄.card : ℝ) / Y := hS₄_le
      _ ≤ (C_K * Z / (Real.log (p₁ : ℝ)) ^ 2) / Y := div_le_div_of_nonneg_right hS₄_card hY_pos.le
      _ = (C_K * D * Real.exp 12 / Real.log (p₁ : ℝ)) / Real.log (p₁ : ℝ) := hdiv_eq
      _ ≤ (1 / 4 : ℝ) / Real.log (p₁ : ℝ) := div_le_div_of_nonneg_right hsel_le hlogp_pos.le
  -- Piece 5: `∑_{q ∈ S₅} 1/q ≤ (1/4) / log p₁` (using `Nat.lt_floor_add_one`)
  have hP5_sum : ∑ q ∈ S₅, (1 : ℝ) / (q : ℝ) ≤ (1 / 4 : ℝ) / Real.log (p₁ : ℝ) := by
    have hgtZ : ∀ q ∈ S₅, Z < (q : ℝ) := fun q hq ↦ by
      have hlt : X₂ < q := not_le.mp (Finset.mem_filter.mp hq).2
      have h1 : Z < (X₂ : ℝ) + 1 := Nat.lt_floor_add_one Z
      have h2 : (X₂ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
      linarith
    have hS₅_le : ∑ q ∈ S₅, (1 : ℝ) / (q : ℝ) ≤ (omega n : ℝ) / Z := by
      calc ∑ q ∈ S₅, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ S₅, (1 : ℝ) / Z := Finset.sum_le_sum fun q hq ↦
            one_div_le_one_div_of_le hZ_pos (hgtZ q hq).le
        _ = (S₅.card : ℝ) / Z := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (omega n : ℝ) / Z :=
            div_le_div_of_nonneg_right
              (by unfold omega; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
              hZ_pos.le
    have hdiv_eq : (C * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ)) / Z = (C / D) / Real.log (p₁ : ℝ) := by
      dsimp only [Z]; field_simp [hp₁_pos.ne', hlogp_pos.ne', hD_pos.ne']
    have hCD : C / D ≤ 1 / 4 := by rw [div_le_iff₀ hD_pos]; linarith
    calc ∑ q ∈ S₅, (1 : ℝ) / (q : ℝ)
        ≤ (omega n : ℝ) / Z := hS₅_le
      _ ≤ (C * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ)) / Z :=
          div_le_div_of_nonneg_right hω_ub hZ_pos.le
      _ = (C / D) / Real.log (p₁ : ℝ) := hdiv_eq
      _ ≤ (1 / 4 : ℝ) / Real.log (p₁ : ℝ) := div_le_div_of_nonneg_right hCD hlogp_pos.le
  -- Combine all 5 pieces to contradict abundancy `log 2 < ∑ 1/q + 1/(p₁ - 1)`
  have htot : ∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) ≤
      (∑ q ∈ S₁, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ S₂, (1 : ℝ) / (q : ℝ)) +
      (∑ q ∈ S₃, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ S₄, (1 : ℝ) / (q : ℝ)) +
      (∑ q ∈ S₅, (1 : ℝ) / (q : ℝ)) := by
    have hnn : ∀ s : Finset ℕ, 0 ≤ ∑ q ∈ s, (1 : ℝ) / (q : ℝ) :=
      fun s ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
      hcov fun _ _ _ ↦ by positivity
    have u1 := Finset.sum_union_inter (s₁ := S₁ ∪ S₂ ∪ S₃ ∪ S₄) (s₂ := S₅)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have u2 := Finset.sum_union_inter (s₁ := S₁ ∪ S₂ ∪ S₃) (s₂ := S₄)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have u3 := Finset.sum_union_inter (s₁ := S₁ ∪ S₂) (s₂ := S₃)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have u4 := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    linarith [hnn ((S₁ ∪ S₂ ∪ S₃ ∪ S₄) ∩ S₅), hnn ((S₁ ∪ S₂ ∪ S₃) ∩ S₄),
      hnn ((S₁ ∪ S₂) ∩ S₃), hnn (S₁ ∩ S₂)]
  have hgap : -((7 / 4 : ℝ) / Real.log (p₁ : ℝ)) + (1 / 4 : ℝ) / Real.log (p₁ : ℝ) +
      (1 / 4 : ℝ) / Real.log (p₁ : ℝ) + (1 / 4 : ℝ) / Real.log (p₁ : ℝ) +
      (1 / 4 : ℝ) / Real.log (p₁ : ℝ) = -((3 / 4 : ℝ) / Real.log (p₁ : ℝ)) := by ring
  have hneg : -((3 / 4 : ℝ) / Real.log (p₁ : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
  linarith

/-! ### Block 4 — Historic Zero-GRH Corollaries, Wall 1 (`JRB`) Synergy, & Anti-Spoof -/

private theorem mul_rpow_lt_exp_sq_log_aops {C E c₀ x : ℝ} (hC : 0 < C) (hc₀ : 0 < c₀)
    (hx_pos : 0 < x) (hlog : max 1 ((max 0 (Real.log C) + E) / c₀ + 1) < Real.log x) :
    C * x ^ E < Real.exp (c₀ * (Real.log x) ^ 2) := by
  have hlog1 : 1 < Real.log x := lt_of_le_of_lt (le_max_left _ _) hlog
  have hlog_ge : (max 0 (Real.log C) + E) / c₀ + 1 < Real.log x :=
    lt_of_le_of_lt (le_max_right _ _) hlog
  have hmul : max 0 (Real.log C) + E < c₀ * Real.log x := by
    have h := (div_lt_iff₀ hc₀).mp (by linarith : (max 0 (Real.log C) + E) / c₀ < Real.log x)
    linarith
  have hC_le : Real.log C ≤ max 0 (Real.log C) := le_max_right _ _
  have hC_nn : 0 ≤ max 0 (Real.log C) := le_max_left _ _
  have hlog_lt : Real.log (C * x ^ E) < c₀ * (Real.log x) ^ 2 := by
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hx_pos E).ne', Real.log_rpow hx_pos]
    have h1 : max 0 (Real.log C) ≤ max 0 (Real.log C) * Real.log x :=
      le_mul_of_one_le_right hC_nn hlog1.le
    have h2 : (max 0 (Real.log C) + E) * Real.log x < (c₀ * Real.log x) * Real.log x :=
      mul_lt_mul_of_pos_right hmul (by linarith)
    nlinarith
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rwa [Real.exp_log (mul_pos hC (Real.rpow_pos_of_pos hx_pos E))] at hexp

/-- **[Block 4 — T1 (Unconditional Polynomial-Spread & Polynomial-`ω` Smooth-Exp Finiteness, ZERO GRH!)]**:
For EVERY finite odd-prime set `PS`, `β < 2`, `C > 0`, `D > 0`, `A > 0`, BOTH the polynomial-spread
set `P₁(n) ≤ C p₁^D` and the polynomial-`ω` set `ω(n) ≤ C p₁^A` with `≤ p₁^β` non-`PS`-smooth
exponents are unconditionally finite. -/
theorem finite_opn_of_poly_spread_or_omega_and_smooth_exp_unconditional
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r)
    {β C D A : ℝ} (hβ : β < 2) (hC : 0 < C) (hD : 0 < D) (hA : 0 < A) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D ∧
      ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        (n.minFac : ℝ) ^ β}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (omega n : ℝ) ≤ C * (n.minFac : ℝ) ^ A ∧
      ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        (n.minFac : ℝ) ^ β}.Finite := by
  obtain ⟨P₀, c₀, hc₀_pos, hSN⟩ := unconditional_smooth_super_norton_superpoly PS hPS hβ
  constructor
  · set L_D : ℝ := max 1 ((max 0 (Real.log C) + D) / c₀ + 1)
    set B_D : ℕ := max (max 3 P₀) (Nat.ceil (Real.exp L_D))
    set M_D : ℕ := Nat.floor (C * (B_D : ℝ) ^ D)
    refine (dickson_odd_perfect_omega_le_finite M_D).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, hP1_ub, hH_ub⟩
    refine ⟨hodd, hperf, ?_⟩
    obtain ⟨hmf3, _, hq_all, _⟩ := opn_facts_and_abundancy_aops hodd hperf
    have hmf_le : n.minFac ≤ B_D := by
      by_contra hgt; push Not at hgt
      have hP₀_le : P₀ ≤ n.minFac :=
        le_trans (le_trans (le_max_right 3 P₀) (le_max_left _ _)) hgt.le
      have hP1_lb := (hSN n hodd hperf hP₀_le hH_ub).1
      have hB_ge : ((Nat.ceil (Real.exp L_D) : ℕ) : ℝ) ≤ (B_D : ℝ) := by
        exact_mod_cast le_max_right (max 3 P₀) (Nat.ceil (Real.exp L_D))
      have hexp_lt : Real.exp L_D < (n.minFac : ℝ) :=
        lt_of_le_of_lt (le_trans (Nat.le_ceil _) hB_ge) (by exact_mod_cast hgt)
      have hlog_gt : L_D < Real.log (n.minFac : ℝ) := by
        have h := Real.log_lt_log (Real.exp_pos L_D) hexp_lt
        rwa [Real.log_exp] at h
      have hlt := mul_rpow_lt_exp_sq_log_aops hC hc₀_pos
        (Nat.cast_pos.mpr (by omega)) hlog_gt
      linarith
    have hP1_le_M : nthLargestPrimeFactor n 1 ≤ M_D := by
      have hle : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (B_D : ℝ) ^ D :=
        le_trans hP1_ub (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmf_le) hD.le) hC.le)
      exact Nat.le_floor hle
    have hsub : n.primeFactors ⊆ Finset.Icc 1 M_D := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(hq_all q hq).1.one_le, le_trans (hq_all q hq).2.2.2 hP1_le_M⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact hcard
  · set L_A : ℝ := max 1 ((max 0 (Real.log C) + A) / c₀ + 1)
    set B_A : ℕ := max (max 3 P₀) (Nat.ceil (Real.exp L_A))
    set M_A : ℕ := Nat.floor (C * (B_A : ℝ) ^ A)
    refine (dickson_odd_perfect_omega_le_finite M_A).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, hω_ub, hH_ub⟩
    refine ⟨hodd, hperf, ?_⟩
    obtain ⟨hmf3, _, _, _⟩ := opn_facts_and_abundancy_aops hodd hperf
    have hmf_le : n.minFac ≤ B_A := by
      by_contra hgt; push Not at hgt
      have hP₀_le : P₀ ≤ n.minFac :=
        le_trans (le_trans (le_max_right 3 P₀) (le_max_left _ _)) hgt.le
      have hω_lb := (hSN n hodd hperf hP₀_le hH_ub).2
      have hB_ge : ((Nat.ceil (Real.exp L_A) : ℕ) : ℝ) ≤ (B_A : ℝ) := by
        exact_mod_cast le_max_right (max 3 P₀) (Nat.ceil (Real.exp L_A))
      have hexp_lt : Real.exp L_A < (n.minFac : ℝ) :=
        lt_of_le_of_lt (le_trans (Nat.le_ceil _) hB_ge) (by exact_mod_cast hgt)
      have hlog_gt : L_A < Real.log (n.minFac : ℝ) := by
        have h := Real.log_lt_log (Real.exp_pos L_A) hexp_lt
        rwa [Real.log_exp] at h
      have hlt := mul_rpow_lt_exp_sq_log_aops hC hc₀_pos
        (Nat.cast_pos.mpr (by omega)) hlog_gt
      linarith
    have hω_le : (omega n : ℝ) ≤ C * (B_A : ℝ) ^ A :=
      le_trans hω_ub (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmf_le) hA.le) hC.le)
    exact Nat.le_floor hω_le

private theorem card_non_psUpTo_le_one_of_bounded_m_exp_aops {n K : ℕ}
    (P : OddPerfectParams n) (hbdd : ∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) :
    ((n.primeFactors.filter (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
      (n.minFac : ℝ) ^ (0 : ℝ) := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hsub1 := opn_non_psUpTo_subset_aops (K := K) P
  have hsub2 : insert P.p (n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)) ⊆ {P.p} := by
    intro q hq
    rw [Finset.mem_singleton]
    rcases Finset.mem_insert.mp hq with rfl | hqH
    · rfl
    · by_cases hqp : q = P.p
      · exact hqp
      · exfalso
        rcases Finset.mem_filter.mp hqH with ⟨hqn, hq_gt⟩
        have hfact_q : n.factorization q = 2 * P.m.factorization q := by
          have h1 : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
            congrArg (fun x ↦ x.factorization q) P.hn_eq
          rw [h1, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero)
              (pow_ne_zero 2 hm_pos.ne'), add_apply, P.hp_prime.factorization_pow,
            Finsupp.single_eq_of_ne hqp, zero_add, Nat.factorization_pow, smul_apply, smul_eq_mul]
        have hq_pr := Nat.prime_of_mem_primeFactors hqn
        have hq_dvd_m : q ∣ P.m := by
          have hq_dvd_n : q ∣ P.p ^ P.α * P.m ^ 2 := P.hn_eq ▸ Nat.dvd_of_mem_primeFactors hqn
          rcases hq_pr.dvd_mul.mp hq_dvd_n with h1 | h2
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq_pr P.hp_prime).mp (hq_pr.dvd_of_dvd_pow h1))
              hqp
          · exact hq_pr.dvd_of_dvd_pow h2
        have hqm : q ∈ P.m.primeFactors :=
          (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hq_pr, hq_dvd_m⟩
        have hle := hbdd q hqm
        omega
  have hcard : (n.primeFactors.filter
      (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1))).card ≤ 1 := by
    have hle := Finset.card_le_card (Finset.Subset.trans hsub1 hsub2)
    simpa only [Finset.card_singleton] using hle
  rw [Real.rpow_zero]
  exact_mod_cast hcard

/-- **[Block 4 — T2 (Unconditional Bounded-`m`-Exponent Super-Polynomial Growth & Polynomial-Spread Finiteness, UNBOUNDED `P.α`, ZERO GRH!)]**:
For EVERY `K ≥ 1` (covering `(6,10)`, `(6,10,12)`, `(4,6,10,12)`, `(2,4,6,8,10,12,14)`, ALL
bounded-`m`-exponent OPNs with **UNBOUNDED `P.α`**):
1. `exp(c₀ (log p₁)²) < P₁(n), ω(n)` unconditionally;
2. `{n OPN | ∃ P, (∀ q ∣ P.m, v_q(P.m) ≤ K) ∧ P₁(n) ≤ C p₁^D}.Finite` for ALL `C, D > 0`. -/
theorem unconditional_bounded_m_exp_superpoly_and_poly_spread_finite
    (K : ℕ) (_hK : 1 ≤ K) :
    (∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P₀ ≤ n.minFac → (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) →
        Real.exp (c₀ * (Real.log (n.minFac : ℝ)) ^ 2) < (nthLargestPrimeFactor n 1 : ℝ) ∧
        Real.exp (c₀ * (Real.log (n.minFac : ℝ)) ^ 2) < (omega n : ℝ)) ∧
    (∀ {C D : ℝ}, 0 < C → 0 < D →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D}.Finite) := by
  constructor
  · obtain ⟨P₀, c₀, hc₀_pos, hSN⟩ :=
      unconditional_smooth_super_norton_superpoly (psUpTo K) (psUpTo_prime_odd K)
        (by norm_num : (0 : ℝ) < 2)
    exact ⟨P₀, c₀, hc₀_pos, fun n hodd hperf P hP₀ hbdd ↦
      hSN n hodd hperf hP₀ (card_non_psUpTo_le_one_of_bounded_m_exp_aops P hbdd)⟩
  · intro C D hC hD
    have hfin := (finite_opn_of_poly_spread_or_omega_and_smooth_exp_unconditional
      (psUpTo K) (psUpTo_prime_odd K) (by norm_num : (0 : ℝ) < 2) hC hD one_pos).1
    refine hfin.subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, P, hbdd, hP1_ub⟩
    exact ⟨hodd, hperf, hP1_ub, card_non_psUpTo_le_one_of_bounded_m_exp_aops P hbdd⟩

/-- **[Block 4 — T3 (100% Unconditional Super-Polynomial Max Exponent — `0 GRH, 0 abc, 0 Pasten`!)]**:
Zero-GRH upgrade of `super_polynomial_max_exp_of_few_high_exp`. -/
theorem super_polynomial_max_exp_of_few_high_exp_unconditional
    {β A : ℝ} (hβ : β < 2) (hA : 0 < A) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ≤ (n.minFac : ℝ) ^ β →
      ∃ q ∈ n.primeFactors, (n.minFac : ℝ) ^ A < (n.factorization q : ℝ) :=
  super_polynomial_max_exp_of_few_high_exp super_norton_concentration_unconditional hβ hA

/-- **[Block 4 — T4 (Pasten Dec 2026 ALONE — `0 GRH, 0 abc`!)]**:
Zero-GRH upgrade of `subquadratic_high_exp_pasten_spread_or_local_radical`. -/
theorem subquadratic_high_exp_pasten_spread_or_local_radical_zero_grh
    {C : ℝ} (hPasten : PastenDec2026ABCStmt C)
    {β D R : ℝ} (hβ : β < 2) (hD : 0 < D) (hR : 0 < R) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ≤ (n.minFac : ℝ) ^ β →
      (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
      ∃ q ∈ n.primeFactors, (q : ℝ) ^ R < (radical (σ 1 (q ^ n.factorization q)) : ℝ) :=
  subquadratic_high_exp_pasten_spread_or_local_radical
    super_norton_concentration_unconditional hPasten hβ hD hR

/-- **[Block 4 — T5 (`EffectiveABCConjectureStmt` ALONE — `0 GRH`!)]**:
Zero-GRH upgrade of `super_norton_abc_component_radical_dichotomy`. -/
theorem super_norton_abc_component_radical_dichotomy_zero_grh
    {K : ℝ → ℝ} (hEff : EffectiveABCConjectureStmt K)
    (R : ℕ) {β A : ℝ} (hβ : β < 2) (hA : 0 < A) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) ∨
      (n.minFac : ℝ) ^ β <
        ((n.primeFactors.filter
          (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q)))).card : ℝ) :=
  super_norton_abc_component_radical_dichotomy
    super_norton_concentration_unconditional (fun ε hε ↦ ⟨K ε, hEff ε hε⟩) R hβ hA

/-- **[Block 4 — T6 (`EffectiveABCConjectureStmt` ALONE — `0 GRH`!)]**:
Zero-GRH upgrade of `super_norton_abc_spread_degree_trilemma`. -/
theorem super_norton_abc_spread_degree_trilemma_zero_grh
    {K : ℝ → ℝ} (hEff : EffectiveABCConjectureStmt K)
    (M : ℕ) {β A D : ℝ} (hβ : β < 2) (hA : 0 < A) (hD : 0 < D) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) ∨
      (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
      (n.minFac : ℝ) ^ β <
        ((n.primeFactors.filter
          (fun q ↦ M < (σ 1 (q ^ n.factorization q)).primeFactors.card)).card : ℝ) :=
  super_norton_abc_spread_degree_trilemma
    super_norton_concentration_unconditional (fun ε hε ↦ ⟨K ε, hEff ε hε⟩) M hβ hA hD

/-- **[Block 4 — T7 (`EffectiveABCConjectureStmt` ALONE — `0 GRH, 0 PNT`!)]**:
Norton-scale `ω(n) ≤ C p₁² / log p₁` unconditionally coupled with effective *abc* forces
`10⁻⁶ p₁² / log p₁ ≤ #{q ∣ n : q^R < rad(σ₁(q^{v_q}))}`. -/
theorem norton_scale_abc_high_radical_count_zero_grh
    {K : ℝ → ℝ} (hEff : EffectiveABCConjectureStmt K)
    (R : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (omega n : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) →
      (1 / (10 ^ 6 : ℝ)) * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) ≤
        ((n.primeFactors.filter
          (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q)))).card : ℝ) := by
  obtain ⟨hK1, hABC1⟩ := hEff 1 one_pos
  have hABC2 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K 1 * (radical (a * b * c) : ℝ) ^ 2 := fun a b c ha hb hadd hcop ↦ by
    have h := (hABC1 a b c ha hb hadd hcop).le
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at h
    exact h
  obtain ⟨P₁, hP₁⟩ := unconditional_super_norton_high_exp_norton_scale (R + 2) (by omega) hC
  refine ⟨max P₁ (⌊K 1⌋₊ + 1), fun n hodd hperf hmin hω ↦ ?_⟩
  have hP1_le : P₁ ≤ n.minFac := le_trans (le_max_left _ _) hmin
  have hK_lt_mf : K 1 < (n.minFac : ℝ) := by
    have h1 : K 1 < (⌊K 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (K 1)
    have h2 : ((⌊K 1⌋₊ + 1 : ℕ) : ℝ) ≤ (n.minFac : ℝ) := by
      exact_mod_cast le_trans (le_max_right P₁ (⌊K 1⌋₊ + 1)) hmin
    push_cast at h2; linarith
  obtain ⟨_, _, hq_all, _⟩ := opn_facts_and_abundancy_aops hodd hperf
  have hsub :
      n.primeFactors.filter (fun q ↦ 2 * (R + 2) < n.factorization q) ⊆
        n.primeFactors.filter (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q))) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_mem, hq_exp⟩
    have hq_pr := (hq_all q hq_mem).1
    have hmf_le_q : (n.minFac : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hq_all q hq_mem).2.2.1
    have hKq : K 1 < (q : ℝ) := lt_of_lt_of_le hK_lt_mf hmf_le_q
    exact Finset.mem_filter.mpr
      ⟨hq_mem, abc_high_exp_imp_component_radical_gt_pow hK1 hABC2 hq_pr hKq (by omega)⟩
  exact le_trans (hP₁ n hodd hperf hP1_le hω) (by exact_mod_cast Finset.card_le_card hsub)

open Classical in
/-- **[Block 4 — T8 (Wall 1 `JointRadicalBoundStmt` ALONE at Exact Quadratic Spread `D = 2`, ZERO GRH!)]**:
Combining `opn_quad_spread_p1_rough_card_and_recip_of_jointRadical` with
`unconditional_smooth_super_norton_superpoly`:
1. For EVERY finite odd-prime `PS` and `C > 0`, there are only finitely many OPNs with
   `P₁(n) ≤ C p₁²` whose every exponent `v_q(n) + 1` is either divisible by some `r ∈ PS` or `p₁`-rough;
2. For EVERY `β < 2`, every OPN with sufficiently large `p₁` and `P₁(n) ≤ C p₁²` has strictly more
   than `p₁^β` prime factors `q ∣ n` having a prime divisor `r ∣ v_q(n) + 1` in the strict medium
   window `r ∉ PS ∧ r < p₁`. -/
theorem finite_opn_quad_spread_PS_or_p1_rough_of_jointRadical
    (hJR : JointRadicalBoundStmt)
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r) {C : ℝ} (hC : 0 < C) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 ∧
      ∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
        (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))}.Finite ∧
    ∀ {β : ℝ}, β < 2 →
      ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 →
        (n.minFac : ℝ) ^ β <
          ((n.primeFactors.filter (fun q ↦
            ∃ r : ℕ, r.Prime ∧ r ∉ PS ∧ r < n.minFac ∧ r ∣ n.factorization q + 1)).card : ℝ) := by
  have hpart2_strong : ∀ {β : ℝ}, β < 2 →
      ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 →
        (n.minFac : ℝ) ^ β <
          ((n.primeFactors.filter (fun q ↦
            (∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1)) ∧
            ∃ r : ℕ, r.Prime ∧ r < n.minFac ∧ r ∣ n.factorization q + 1)).card : ℝ) := by
    intro β hβ
    obtain ⟨P_JR, C', hC'_pos, hJR_card⟩ :=
      opn_quad_spread_p1_rough_card_and_recip_of_jointRadical hJR hC
    set β' : ℝ := (max (3 / 2) β + 2) / 2
    have hβ'_gt1 : 1 < β' := by dsimp only [β']; linarith [le_max_left (3 / 2) β]
    have hβ'_lt2 : β' < 2 := by
      dsimp only [β']; linarith [max_lt (by norm_num : (3 / 2 : ℝ) < 2) hβ]
    have hβ_lt_β' : β < β' := by dsimp only [β']; linarith [le_max_right (3 / 2) β]
    have hgap1 : 0 < β' - 1 := by linarith
    have hgap2 : 0 < β' - β := by linarith
    obtain ⟨P_SN, c₀, hc₀_pos, hSN⟩ :=
      unconditional_smooth_super_norton_superpoly PS hPS hβ'_lt2
    set P₁ : ℕ := ⌈(2 * C') ^ (1 / (β' - 1))⌉₊
    set P₂ : ℕ := ⌈(2 : ℝ) ^ (1 / (β' - β))⌉₊
    set L_thr : ℝ := max 1 ((max 0 (Real.log C) + 2) / c₀ + 1)
    set P₃ : ℕ := ⌈Real.exp L_thr⌉₊ + 1
    set P₀ : ℕ := max (max 3 P_JR) (max P_SN (max P₁ (max P₂ P₃)))
    refine ⟨P₀, fun n hodd hperf hP₀ hspread ↦ ?_⟩
    set p₁ : ℕ := n.minFac
    set H_nonPS := n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))
    set H_rough := n.primeFactors.filter (fun q ↦
      ∀ r : ℕ, r.Prime → r < p₁ → ¬ (r ∣ n.factorization q + 1))
    set H_med := n.primeFactors.filter (fun q ↦
      (∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1)) ∧
      ∃ r : ℕ, r.Prime ∧ r < p₁ ∧ r ∣ n.factorization q + 1)
    by_contra hmed_le
    push Not at hmed_le
    have hp₁3 : 3 ≤ p₁ := le_trans (le_trans (le_max_left 3 P_JR) (le_max_left _ _)) hP₀
    have hPJR_le : P_JR ≤ p₁ := le_trans (le_trans (le_max_right 3 P_JR) (le_max_left _ _)) hP₀
    have hPSN_le : P_SN ≤ p₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP₀
    have hP₁_le : P₁ ≤ p₁ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hP₀
    have hP₂_le : P₂ ≤ p₁ :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hP₀
    have hP₃_le : P₃ ≤ p₁ :=
      le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hP₀
    have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogp_gt1 : 1 < Real.log (p₁ : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_aops (Real.log_le_log (by norm_num) (by exact_mod_cast hp₁3))
    have hsub : H_nonPS ⊆ H_rough ∪ H_med := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqn, hnoPS⟩
      by_cases hrgh : ∀ r : ℕ, r.Prime → r < p₁ → ¬ (r ∣ n.factorization q + 1)
      · exact Finset.mem_union_left H_med (Finset.mem_filter.mpr ⟨hqn, hrgh⟩)
      · push Not at hrgh
        exact Finset.mem_union_right H_rough (Finset.mem_filter.mpr ⟨hqn, hnoPS, hrgh⟩)
    have hcard_split : (H_nonPS.card : ℝ) ≤ (H_rough.card : ℝ) + (H_med.card : ℝ) := by
      have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le H_rough H_med)
      exact_mod_cast hnat
    have hrough_le : (H_rough.card : ℝ) ≤ (1 / 2 : ℝ) * (p₁ : ℝ) ^ β' := by
      have h1 := (hJR_card n hodd hperf hPJR_le hspread).1
      have h2 : C' * (p₁ : ℝ) / Real.log (p₁ : ℝ) ≤ C' * (p₁ : ℝ) :=
        div_le_self (by positivity) hlogp_gt1.le
      have h3 : 2 * C' ≤ (p₁ : ℝ) ^ (β' - 1) := by
        have hp_big : (2 * C') ^ (1 / (β' - 1)) ≤ (p₁ : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hP₁_le)
        have hpow := Real.rpow_le_rpow (by positivity) hp_big hgap1.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap1.ne', Real.rpow_one] at hpow
      have h4 : (p₁ : ℝ) ^ (β' - 1) * (p₁ : ℝ) = (p₁ : ℝ) ^ β' := by
        rw [show (p₁ : ℝ) ^ (β' - 1) * (p₁ : ℝ) = (p₁ : ℝ) ^ (β' - 1) * (p₁ : ℝ) ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hp₁_pos]; ring_nf
      have h5 : (2 * C') * (p₁ : ℝ) ≤ (p₁ : ℝ) ^ β' := by
        rw [← h4]; exact mul_le_mul_of_nonneg_right h3 hp₁_pos.le
      linarith
    have hmed_half : (H_med.card : ℝ) ≤ (1 / 2 : ℝ) * (p₁ : ℝ) ^ β' := by
      have h2 : (2 : ℝ) ≤ (p₁ : ℝ) ^ (β' - β) := by
        have hp_big : (2 : ℝ) ^ (1 / (β' - β)) ≤ (p₁ : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hP₂_le)
        have hpow := Real.rpow_le_rpow (by positivity) hp_big hgap2.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hgap2.ne', Real.rpow_one] at hpow
      have h3 : (p₁ : ℝ) ^ (β' - β) * (p₁ : ℝ) ^ β = (p₁ : ℝ) ^ β' := by
        rw [← Real.rpow_add hp₁_pos]; ring_nf
      have h4 : 2 * (p₁ : ℝ) ^ β ≤ (p₁ : ℝ) ^ β' := by
        rw [← h3]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp₁_pos.le β)
      linarith
    have hnonPS_le : (H_nonPS.card : ℝ) ≤ (p₁ : ℝ) ^ β' := by linarith
    have hP1_lb := (hSN n hodd hperf hPSN_le hnonPS_le).1
    have hlog_gt : L_thr < Real.log (p₁ : ℝ) := by
      have h1 : Real.exp L_thr ≤ (⌈Real.exp L_thr⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (P₃ : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hP₃_le
      dsimp only [P₃] at h2; push_cast at h2
      have h := Real.log_lt_log (Real.exp_pos L_thr) (by linarith : Real.exp L_thr < (p₁ : ℝ))
      rwa [Real.log_exp] at h
    have hspread_lt := mul_rpow_lt_exp_sq_log_aops (E := 2) hC hc₀_pos hp₁_pos hlog_gt
    rw [Real.rpow_two] at hspread_lt
    linarith
  refine ⟨?_, fun {β} hβ ↦ ?_⟩
  · obtain ⟨P₀, hP₀⟩ := hpart2_strong (β := 0) (by norm_num)
    set M : ℕ := Nat.floor (C * (P₀ : ℝ) ^ 2)
    refine (dickson_odd_perfect_omega_le_finite M).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, hspread, hall⟩
    refine ⟨hodd, hperf, ?_⟩
    obtain ⟨_, _, hq_all, _⟩ := opn_facts_and_abundancy_aops hodd hperf
    have hmf_lt : n.minFac < P₀ := by
      by_contra hge; push Not at hge
      have hgt := hP₀ n hodd hperf hge hspread
      have hemp : n.primeFactors.filter (fun q ↦
          (∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1)) ∧
          ∃ r : ℕ, r.Prime ∧ r < n.minFac ∧ r ∣ n.factorization q + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq ⟨hnoPS, r, hr_pr, hr_lt, hr_dvd⟩
        rcases hall q hq with ⟨s, hsPS, hs_dvd⟩ | hrough
        · exact hnoPS s hsPS hs_dvd
        · exact hrough r hr_pr hr_lt hr_dvd
      rw [hemp, Finset.card_empty, Nat.cast_zero, Real.rpow_zero] at hgt
      linarith
    have hP1_le_M : nthLargestPrimeFactor n 1 ≤ M := by
      have hle : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (P₀ : ℝ) ^ 2 :=
        le_trans hspread (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmf_lt.le) 2) hC.le)
      exact Nat.le_floor hle
    have hsub : n.primeFactors ⊆ Finset.Icc 1 M := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(hq_all q hq).1.one_le, le_trans (hq_all q hq).2.2.2 hP1_le_M⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact hcard
  · obtain ⟨P₀, hP₀⟩ := hpart2_strong hβ
    refine ⟨P₀, fun n hodd hperf hP₀_le hspread ↦ ?_⟩
    have hsub : n.primeFactors.filter (fun q ↦
          (∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1)) ∧
          ∃ r : ℕ, r.Prime ∧ r < n.minFac ∧ r ∣ n.factorization q + 1) ⊆
        n.primeFactors.filter (fun q ↦
          ∃ r : ℕ, r.Prime ∧ r ∉ PS ∧ r < n.minFac ∧ r ∣ n.factorization q + 1) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqn, hnoPS, r, hr_pr, hr_lt, hr_dvd⟩
      exact Finset.mem_filter.mpr ⟨hqn, r, hr_pr, fun hrPS ↦ hnoPS r hrPS hr_dvd, hr_lt, hr_dvd⟩
    exact lt_of_lt_of_le (hP₀ n hodd hperf hP₀_le hspread)
      (by exact_mod_cast Finset.card_le_card hsub)

/-- **[Block 4 — T9 (Pure-`ℕ` Anti-Spoof Certification on Descartes' Spoof `198585576189`)]**:
Verifies on `descartesSpoofNat = 198585576189 = 3² · 7² · 11² · 13² · 19² · 61` that
`Φ₃(19) = 3 * 127`, `Nat.Prime 127`, `¬ 127 ∣ descartesSpoofNat`, `¬ Nat.Perfect descartesSpoofNat`,
`psUpTo 7 = {3, 5, 7, 11, 13}`, and exactly `1` prime factor (`61`) avoids `psUpTo 7`. -/
theorem descartesSpoof_all_odd_prime_selberg_anti_spoof :
    descartesSpoofNat = 198585576189 ∧
    (∑ i ∈ Finset.range 3, 19 ^ i) = 3 * 127 ∧
    Nat.Prime 127 ∧
    ¬ (127 ∣ descartesSpoofNat) ∧
    ¬ Nat.Perfect descartesSpoofNat ∧
    psUpTo 7 = {3, 5, 7, 11, 13} ∧
    (descartesSpoofNat.primeFactors.filter
      (fun q ↦ ∀ r ∈ psUpTo 7, ¬ (r ∣ descartesSpoofNat.factorization q + 1))).card = 1 := by
  obtain ⟨hNeq, _, _, _, _, _, hnotperf⟩ := descartesSpoof_selberg_super_norton_anti_spoof
  have hps7 : psUpTo 7 = {3, 5, 7, 11, 13} := by
    have hm3 : (3 : ℕ).minFac = 3 := (by norm_num : Nat.Prime 3).minFac_eq
    have hm5 : (5 : ℕ).minFac = 5 := (by norm_num : Nat.Prime 5).minFac_eq
    have hm7 : (7 : ℕ).minFac = 7 := (by norm_num : Nat.Prime 7).minFac_eq
    have hm11 : (11 : ℕ).minFac = 11 := (by norm_num : Nat.Prime 11).minFac_eq
    have hm13 : (13 : ℕ).minFac = 13 := (by norm_num : Nat.Prime 13).minFac_eq
    have hm9 : (9 : ℕ).minFac = 3 := by
      have hpr := Nat.minFac_prime (by decide : (9 : ℕ) ≠ 1)
      have hle : (9 : ℕ).minFac ≤ 3 := Nat.minFac_le_of_dvd (by decide) (by decide)
      have hne2 : (9 : ℕ).minFac ≠ 2 := fun h2 ↦
        (by decide : ¬ (2 ∣ 9)) (h2 ▸ Nat.minFac_dvd 9)
      have := hpr.two_le; omega
    have hm15 : (15 : ℕ).minFac = 3 := by
      have hpr := Nat.minFac_prime (by decide : (15 : ℕ) ≠ 1)
      have hle : (15 : ℕ).minFac ≤ 3 := Nat.minFac_le_of_dvd (by decide) (by decide)
      have hne2 : (15 : ℕ).minFac ≠ 2 := fun h2 ↦
        (by decide : ¬ (2 ∣ 15)) (h2 ▸ Nat.minFac_dvd 15)
      have := hpr.two_le; omega
    ext r
    simp only [psUpTo, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, ⟨hj1, hj7⟩, rfl⟩
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hm3
      · exact Or.inr (Or.inl hm5)
      · exact Or.inr (Or.inr (Or.inl hm7))
      · exact Or.inl hm9
      · exact Or.inr (Or.inr (Or.inr (Or.inl hm11)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hm13)))
      · exact Or.inl hm15
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨1, ⟨by decide, by decide⟩, hm3⟩
      · exact ⟨2, ⟨by decide, by decide⟩, hm5⟩
      · exact ⟨3, ⟨by decide, by decide⟩, hm7⟩
      · exact ⟨5, ⟨by decide, by decide⟩, hm11⟩
      · exact ⟨6, ⟨by decide, by decide⟩, hm13⟩
  have hval : ∀ r : ℕ, r.Prime → r ^ 2 ∣ descartesSpoofNat → ¬ (r ^ 3 ∣ descartesSpoofNat) →
      descartesSpoofNat.factorization r = 2 := fun r hr h2 h3 ↦ by
    have hge := (hr.pow_dvd_iff_le_factorization (by rw [hNeq]; omega)).mp h2
    have hlt : ¬ (3 ≤ descartesSpoofNat.factorization r) := fun h ↦
      h3 ((hr.pow_dvd_iff_le_factorization (by rw [hNeq]; omega)).mpr h)
    omega
  have hv3 : descartesSpoofNat.factorization 3 = 2 :=
    hval 3 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
  have hv7 : descartesSpoofNat.factorization 7 = 2 :=
    hval 7 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
  have hv11 : descartesSpoofNat.factorization 11 = 2 :=
    hval 11 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
  have hv13 : descartesSpoofNat.factorization 13 = 2 :=
    hval 13 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
  have hv19 : descartesSpoofNat.factorization 19 = 2 :=
    hval 19 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
  have hv61 : descartesSpoofNat.factorization 61 = 1 := by
    have hpr : Nat.Prime 61 := by norm_num
    have h1 : 1 ≤ descartesSpoofNat.factorization 61 :=
      (hpr.dvd_iff_one_le_factorization (by rw [hNeq]; omega)).mp (by rw [hNeq]; norm_num)
    have h2 : ¬ (2 ≤ descartesSpoofNat.factorization 61) := fun h ↦
      (by rw [hNeq]; norm_num : ¬ (61 ^ 2 ∣ descartesSpoofNat))
        ((hpr.pow_dvd_iff_le_factorization (by rw [hNeq]; omega)).mpr h)
    omega
  have hfilt : descartesSpoofNat.primeFactors.filter
      (fun q ↦ ∀ r ∈ psUpTo 7, ¬ (r ∣ descartesSpoofNat.factorization q + 1)) = {61} := by
    ext q
    rw [Finset.mem_filter, descartesSpoofNat_primeFactors, hps7]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hno⟩
      · exfalso; exact hno 3 (Or.inl rfl) (by rw [hv3])
      · exfalso; exact hno 3 (Or.inl rfl) (by rw [hv7])
      · exfalso; exact hno 3 (Or.inl rfl) (by rw [hv11])
      · exfalso; exact hno 3 (Or.inl rfl) (by rw [hv13])
      · exfalso; exact hno 3 (Or.inl rfl) (by rw [hv19])
      · rfl
    · rintro rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), fun r hr ↦ ?_⟩
      rw [hv61]
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hNeq, by norm_num [Finset.sum_range_succ], by norm_num,
    by rw [hNeq]; norm_num, hnotperf, hps7, by rw [hfilt]; decide⟩

end Strategy.Proofs
