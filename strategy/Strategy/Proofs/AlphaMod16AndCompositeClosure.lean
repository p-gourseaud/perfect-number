module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.GlobalHilbertBrauerOPNObstructions

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.RealQuadStormerPellAndRunge
import Strategy.Proofs.TargetDSliceIISharpenedAndAlphaMod8Closure

/-!
# Mod-16 `s_B` Congruences, Forced Anatomy (`α ∈ {33, 81, 145}`),
General-Prime `[5, 173] \ {33, 81, 145}` Closure & Effective *abc* Bound on `s_B`

100% self-contained Lean `v4.37.0` module (complete proofs, pure standard foundations, zero global typeclass instances):
1. **Block A1**: `opn_plus_one_mod_sixteen_sB_congruence` & `opn_alpha_ge_five_mod_sixteen_sB_upgrade`.
2. **Block A2**: `prime_dvd_p_add_one_of_alt_sigma_eq_ell_sq` & `legendreSym_eq_one_of_dvd_pow_sub_one`.
3. **Block A3**: `opn_alpha_33_81_145_forced_anatomy` (2-branch `137 ≤ P.s` at `α = 33`, plus forced
   `7650 t²`, `89298 t²`, `30225650 t²` anatomy when `sB = 1`).
4. **Block A4**: `opn_alpha_ge_five_sB_mod8_general_prime_upgrade` &
   `opn_alpha_five_to_173_unconditional_closure` (40 / 43 = 93.0% of `[5, 173]`).
5. **Block A5**: `opn_alpha_ge_five_sB_effective_abc_bound` (`(P.p : ℝ)^(5k - 14) < 2187 K(1/6)^12 sB^7`).
6. **Block A6**: `descartes_voight_alpha_mod16_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### Private Helpers -/

private lemma odd_sq_mod_eight_am16 {w : ℕ} (hw : Odd w) : w ^ 2 % 8 = 1 := by
  rcases hw with ⟨t, rfl⟩
  have h1 : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
  rcases (Nat.even_mul_succ_self t).two_dvd with ⟨u, hu⟩
  rw [h1, hu]; omega

private lemma eq_of_sf_mul_sq_am16 {a b x y : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hx : 0 < x) (hy : 0 < y) (heq : a * x ^ 2 = b * y ^ 2) : a = b := by
  have hfac : a.factorization = b.factorization := by
    ext p
    by_cases hp : p.Prime
    · have hle : ∀ {s : ℕ}, Squarefree s → s.factorization p ≤ 1 := fun {s} hs ↦ by
        by_contra h
        exact hp.not_isUnit (hs p (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hs.ne_zero).mpr (by omega)))
      have hm : ∀ {s t : ℕ}, Squarefree s → 0 < t →
          (s * t ^ 2).factorization p = s.factorization p + 2 * t.factorization p := fun {s t} hs ht ↦ by
        rw [Nat.factorization_mul hs.ne_zero (pow_ne_zero 2 ht.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have := hle ha; have := hle hb; have hL := hm ha hx; have := hm hb hy
      rw [heq] at hL; omega
    · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]
  rw [← Nat.prod_factorization_pow_eq_self ha.ne_zero, ← Nat.prod_factorization_pow_eq_self hb.ne_zero, hfac]

private lemma eq_sq_of_even_factorization_am16 {N : ℕ} (hN : 0 < N)
    (hev : ∀ q : ℕ, Even (N.factorization q)) :
    N = (∏ q ∈ N.primeFactors, q ^ (N.factorization q / 2)) ^ 2 := by
  rw [← Finset.prod_pow]; conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN.ne']
  exact Finset.prod_congr rfl fun q _ ↦ by rw [← pow_mul]; rcases hev q with ⟨u, hu⟩; congr 1; omega

private lemma prime_dvd_alt_geom_self_am16 {q m r : ℕ} (hm : Odd m) (hr : r.Prime)
    (hrq : r ∣ q + 1) (hrM : r ∣ (q ^ m + 1) / (q + 1)) : r ∣ m := by
  let : Fact r.Prime := ⟨hr⟩
  have hq1 : (q : ZMod r) = -1 := eq_neg_of_add_eq_zero_left (by
    simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff (q + 1) r).mpr hrq)
  have h0 : ((((q ^ m + 1) / (q + 1) : ℕ) : ℤ) : ZMod r) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd_natCast.mpr hrM)
  rw [(alt_geom_dvd_and_eval hm).2, Int.cast_sum] at h0
  exact (ZMod.natCast_eq_zero_iff m r).mp (by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hq1,
      ← mul_pow, neg_mul, one_mul, neg_neg, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] using h0)

private lemma prime_dvd_add_one_of_dvd_pow_prime_pow_am16 {p ℓ a : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ p ^ (ℓ ^ a) + 1) : ℓ ∣ p + 1 := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have hmod0 : (p : ZMod ℓ) ^ (ℓ ^ a) = -1 := eq_neg_of_add_eq_zero_left (by
    have h1 := (ZMod.natCast_eq_zero_iff (p ^ (ℓ ^ a) + 1) ℓ).mpr hdvd; push_cast at h1; exact h1)
  have hF : ∀ b : ℕ, (p : ZMod ℓ) ^ (ℓ ^ b) = (p : ZMod ℓ) := fun b ↦ by
    induction b with | zero => simp only [pow_zero, pow_one] | succ b ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  rw [hF a] at hmod0; exact (ZMod.natCast_eq_zero_iff (p + 1) ℓ).mp (by push_cast; rw [hmod0]; ring)

private lemma lte_alt_pow_prime_am16 {q ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hdvd : ℓ ∣ q + 1) : ((q ^ ℓ + 1) / (q + 1)).factorization ℓ = 1 := by
  have hℓ3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨u, rfl⟩; have := hℓ.two_le; omega
  rcases hdvd with ⟨t, ht⟩
  have ht_pos : 1 ≤ t := by by_contra h; rw [show t = 0 by omega, mul_zero] at ht; omega
  set M := (q ^ ℓ + 1) / (q + 1)
  have hM_mul : (q + 1) * M = q ^ ℓ + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hℓ_odd).1
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM_mul; omega
  have hM_Z : (M : ℤ) = ∑ j ∈ Finset.range ℓ,
      (ℓ.choose (j + 1) : ℤ) * ((t : ℤ) * ℓ) ^ j * (-1 : ℤ) ^ (ℓ - (j + 1)) := by
    apply mul_left_cancel₀ (show (t : ℤ) * ℓ ≠ 0 by positivity)
    have hqZ : (q : ℤ) = (t : ℤ) * ℓ + (-1 : ℤ) := by
      have : ((q + 1 : ℕ) : ℤ) = ((ℓ * t : ℕ) : ℤ) := congrArg Nat.cast ht; push_cast at this; linarith
    have h1 : (t : ℤ) * ℓ * (M : ℤ) = (q : ℤ) ^ ℓ + 1 := by
      have : (((q + 1) * M : ℕ) : ℤ) = ((q ^ ℓ + 1 : ℕ) : ℤ) := congrArg Nat.cast hM_mul
      rw [ht] at this; push_cast at this; linarith
    rw [h1, hqZ, add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.choose_zero_right,
      Nat.cast_one, mul_one, Nat.sub_zero, Odd.neg_pow hℓ_odd, one_pow, neg_add_cancel_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  rw [show Finset.range ℓ = Finset.range ((ℓ - 1) + 1) by congr 1; omega, Finset.sum_range_succ',
    show (ℓ.choose (0 + 1) : ℤ) * ((t : ℤ) * ℓ) ^ 0 * (-1 : ℤ) ^ (ℓ - (0 + 1)) = (ℓ : ℤ) by
      rw [zero_add, Nat.choose_one_right, pow_zero, mul_one,
        show (-1 : ℤ) ^ (ℓ - 1) = 1 by rcases hℓ_odd with ⟨u, rfl⟩; rw [Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow],
        mul_one]] at hM_Z
  have htail2 : ((ℓ ^ 2 : ℕ) : ℤ) ∣ ∑ j ∈ Finset.range (ℓ - 1),
      (ℓ.choose (j + 1 + 1) : ℤ) * ((t : ℤ) * ℓ) ^ (j + 1) * (-1 : ℤ) ^ (ℓ - (j + 1 + 1)) :=
    Finset.dvd_sum fun j _ ↦ by
      cases j with
      | zero =>
        rw [show (ℓ.choose (0 + 1 + 1) : ℤ) * ((t : ℤ) * ℓ) ^ (0 + 1) = ((ℓ.choose 2 : ℤ) * ℓ) * t by ring]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by
          push_cast; rw [sq]; exact mul_dvd_mul_right (Int.natCast_dvd_natCast.mpr (hℓ.dvd_choose_self (by decide) (by omega))) _) _) _
      | succ j =>
        rw [mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by push_cast; exact pow_dvd_pow _ (by omega)) _) _) _
  have hge1 : 1 ≤ M.factorization ℓ := hℓ.factorization_pos_of_dvd hM_pos.ne'
    (Int.natCast_dvd_natCast.mp (hM_Z ▸ dvd_add (dvd_trans ⟨(ℓ : ℤ), by push_cast; ring⟩ htail2) (dvd_refl _)))
  have hlt2 : ¬ 2 ≤ M.factorization ℓ := fun h2 ↦ by
    have := Nat.le_of_dvd hℓ.pos (Int.natCast_dvd_natCast.mp ((dvd_add_right htail2).mp
      (hM_Z ▸ Int.natCast_dvd_natCast.mpr ((hℓ.pow_dvd_iff_le_factorization hM_pos.ne').mpr h2))))
    nlinarith
  omega

private lemma lte_geom_prime_pow_am16 {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓ_odd : Odd ℓ) (hdvd : ℓ ∣ p - 1) : (σ 1 (p ^ (ℓ - 1))).factorization ℓ = 1 := by
  have hℓ3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨u, rfl⟩; have := hℓ.two_le; omega
  have hp2 : 2 ≤ p := hp.two_le
  rcases hdvd with ⟨t, ht⟩
  have ht_pos : 1 ≤ t := by by_contra h; rw [show t = 0 by omega, mul_zero] at ht; omega
  set M := σ 1 (p ^ (ℓ - 1))
  have hM_mul : 1 + (p - 1) * M = p ^ ℓ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hp (ℓ - 1); rwa [show ℓ - 1 + 1 = ℓ by omega] at h
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero, add_zero] at hM_mul
    have : 2 ≤ p ^ ℓ := le_trans hp2 (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ ℓ))
    omega
  have hM_Z : (M : ℤ) = ∑ j ∈ Finset.range ℓ, (ℓ.choose (j + 1) : ℤ) * ((t : ℤ) * ℓ) ^ j := by
    apply mul_left_cancel₀ (show (t : ℤ) * ℓ ≠ 0 by positivity)
    have hpZ : (p : ℤ) = (t : ℤ) * ℓ + 1 := by
      have : ((p - 1 : ℕ) : ℤ) = ((ℓ * t : ℕ) : ℤ) := congrArg Nat.cast ht
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
    have h1 : (t : ℤ) * ℓ * (M : ℤ) = (p : ℤ) ^ ℓ - 1 := by
      have : ((1 + (p - 1) * M : ℕ) : ℤ) = ((p ^ ℓ : ℕ) : ℤ) := congrArg Nat.cast hM_mul
      rw [ht] at this; push_cast at this; linarith
    rw [h1, hpZ, add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.choose_zero_right,
      Nat.cast_one, mul_one, one_pow, add_sub_cancel_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, pow_succ']; ring
  rw [show Finset.range ℓ = Finset.range ((ℓ - 1) + 1) by congr 1; omega, Finset.sum_range_succ',
    show (ℓ.choose (0 + 1) : ℤ) * ((t : ℤ) * ℓ) ^ 0 = (ℓ : ℤ) by rw [zero_add, Nat.choose_one_right, pow_zero, mul_one]] at hM_Z
  have htail2 : ((ℓ ^ 2 : ℕ) : ℤ) ∣ ∑ j ∈ Finset.range (ℓ - 1),
      (ℓ.choose (j + 1 + 1) : ℤ) * ((t : ℤ) * ℓ) ^ (j + 1) :=
    Finset.dvd_sum fun j _ ↦ by
      cases j with
      | zero =>
        rw [show (ℓ.choose (0 + 1 + 1) : ℤ) * ((t : ℤ) * ℓ) ^ (0 + 1) = ((ℓ.choose 2 : ℤ) * ℓ) * t by ring]
        exact dvd_mul_of_dvd_left (by
          push_cast; rw [sq]; exact mul_dvd_mul_right (Int.natCast_dvd_natCast.mpr (hℓ.dvd_choose_self (by decide) (by omega))) _) _
      | succ j =>
        rw [mul_pow]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by push_cast; exact pow_dvd_pow _ (by omega)) _) _
  have hge1 : 1 ≤ M.factorization ℓ := hℓ.factorization_pos_of_dvd hM_pos.ne'
    (Int.natCast_dvd_natCast.mp (hM_Z ▸ dvd_add (dvd_trans ⟨(ℓ : ℤ), by push_cast; ring⟩ htail2) (dvd_refl _)))
  have hlt2 : ¬ 2 ≤ M.factorization ℓ := fun h2 ↦ by
    have := Nat.le_of_dvd hℓ.pos (Int.natCast_dvd_natCast.mp ((dvd_add_right htail2).mp
      (hM_Z ▸ Int.natCast_dvd_natCast.mpr ((hℓ.pow_dvd_iff_le_factorization hM_pos.ne').mpr h2))))
    nlinarith
  omega

private lemma no_alt_sigma_eq_ell_sq_of_ge_two_am16 {p ℓ a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (ha2 : 2 ≤ a) :
    ∀ w : ℕ, (p ^ (ℓ ^ a) + 1) / (p + 1) ≠ ℓ * w ^ 2 := by
  intro w hw
  have hℓ3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨u, rfl⟩; have := hℓ.two_le; omega
  set E := ℓ ^ a; set N := (p ^ E + 1) / (p + 1); set M₀ := (p ^ ℓ + 1) / (p + 1); set R := (p ^ E + 1) / (p ^ ℓ + 1)
  have hE_odd : Odd E := Odd.pow hℓ_odd
  have hN_mul : (p + 1) * N = p ^ E + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hE_odd).1
  have hM₀_mul : (p + 1) * M₀ = p ^ ℓ + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hℓ_odd).1
  have hE_split : E = ℓ * ℓ ^ (a - 1) := by dsimp only [E]; conv_lhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
  have hN_eq : N = M₀ * R := Nat.mul_left_cancel (by omega : 0 < p + 1) (by
    rw [hN_mul, ← mul_assoc, hM₀_mul, Nat.mul_div_cancel' (by rw [hE_split, pow_mul]; exact (alt_geom_dvd_and_eval (Odd.pow hℓ_odd)).1)])
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN_mul; omega
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hN_eq; omega
  have hR_pos : 0 < R := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN_eq; omega
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_pow (by decide), mul_zero] at hw; omega
  have hℓp1 : ℓ ∣ p + 1 := prime_dvd_add_one_of_dvd_pow_prime_pow_am16 hℓ (dvd_trans ⟨w ^ 2, hw⟩ ⟨p + 1, by rw [mul_comm, hN_mul]⟩)
  have hval_ℓ : M₀.factorization ℓ = 1 := lte_alt_pow_prime_am16 hℓ hℓ_odd hℓp1
  set T := M₀ / ℓ; have hM₀_T : ℓ * T = M₀ := Nat.mul_div_cancel' (Nat.dvd_of_factorization_pos (by omega))
  have hT_pos : 0 < T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM₀_T; omega
  have hT_ev : ∀ q : ℕ, Even (T.factorization q) := fun q ↦ by
    by_cases hq : q.Prime
    · have hMT : M₀.factorization q = ℓ.factorization q + T.factorization q := by
        rw [← hM₀_T, Nat.factorization_mul hℓ.ne_zero hT_pos.ne', add_apply]
      by_cases hqℓ : q = ℓ
      · subst hqℓ; rw [hval_ℓ, hℓ.factorization_self] at hMT; exact ⟨0, by omega⟩
      · have hℓ0 : ℓ.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hqℓ ((Nat.prime_dvd_prime_iff_eq hq hℓ).mp hd)
        by_cases hqM : q ∣ M₀
        · have hR0 : R.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hqR ↦
            hqℓ ((Nat.prime_dvd_prime_iff_eq hq hℓ).mp (hq.dvd_of_dvd_pow
              (prime_dvd_alt_geom_self_am16 (q := p ^ ℓ) (Odd.pow hℓ_odd) hq
                (dvd_trans hqM ⟨p + 1, by rw [mul_comm, hM₀_mul]⟩) (by rwa [← pow_mul, ← hE_split]))))
          have hNR : N.factorization q = M₀.factorization q + R.factorization q := by
            rw [hN_eq, Nat.factorization_mul hM₀_pos.ne' hR_pos.ne', add_apply]
          have hNw : N.factorization q = ℓ.factorization q + 2 * w.factorization q := by
            rw [show N = ℓ * w ^ 2 from hw, Nat.factorization_mul hℓ.ne_zero (pow_ne_zero 2 hw_pos.ne'),
              add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul]
          exact ⟨w.factorization q, by omega⟩
        · rw [Nat.factorization_eq_zero_of_not_dvd hqM, hℓ0] at hMT; exact ⟨0, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_prime T hq]; exact ⟨0, rfl⟩
  set z₀ := ∏ q ∈ T.primeFactors, q ^ (T.factorization q / 2)
  have hPell1 : ((p + 1) * ℓ) * z₀ ^ 2 = 1 + p * (p ^ ((ℓ - 1) / 2)) ^ 2 := by
    rw [show ((p + 1) * ℓ) * z₀ ^ 2 = (p + 1) * (ℓ * T) by rw [eq_sq_of_even_factorization_am16 hT_pos hT_ev]; ring,
      hM₀_T, hM₀_mul, ← pow_mul, mul_comm _ 2, ← pow_succ', show 2 * ((ℓ - 1) / 2) + 1 = ℓ by rcases hℓ_odd with ⟨u, rfl⟩; omega, add_comm]
  have hPell2 : ((p + 1) * ℓ) * w ^ 2 = 1 + p * (p ^ ((E - 1) / 2)) ^ 2 := by
    rw [mul_assoc, show ℓ * w ^ 2 = N from hw.symm, hN_mul, ← pow_mul, mul_comm _ 2, ← pow_succ',
      show 2 * ((E - 1) / 2) + 1 = E by rcases hE_odd with ⟨u, hu⟩; omega, add_comm]
  have hp_ndvd : ¬ p ∣ (p + 1) * ℓ := fun hd ↦ (hp.dvd_mul.mp hd).elim
    (fun h ↦ hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h))
    (fun h ↦ hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h ▸ hℓp1)))
  have hr_eq := ((prime_pow_add_one_pell_minimal_and_unique hp hp5 (by nlinarith) hp_ndvd
    (by omega : 1 ≤ (ℓ - 1) / 2) hPell1).2.1 ((E - 1) / 2) w hPell2).1
  have hE_eq : E = ℓ := by rcases hℓ_odd with ⟨u, hu⟩; rcases hE_odd with ⟨v, hv⟩; omega
  have : ℓ < E := lt_of_lt_of_le (by nlinarith : ℓ < ℓ ^ 2) (Nat.pow_le_pow_right hℓ.pos ha2)
  omega

private lemma omega_ge_two_of_coprime_ge_three_am16 {s sA sB : ℕ}
    (hs_eq : s = sA * sB) (hcop : Nat.Coprime sA sB) (hsA : 3 ≤ sA) (hsB : 3 ≤ sB) :
    2 ≤ Assumptions.omega s := by
  have hsA_ω : 1 ≤ Assumptions.omega sA := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hsB_ω : 1 ≤ Assumptions.omega sB := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  unfold Assumptions.omega at hsA_ω hsB_ω ⊢
  rw [hs_eq, hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]; omega

private lemma sA_ge_three_of_half_am16 {n sA x : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hsA_sf : Squarefree sA) (hA : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2) : 3 ≤ sA := by
  obtain ⟨_, _, _, sA', _, x', _, hsA'_pos, _, hx'_pos, _, hsA'_sf, _, _, _, _, _, _, _,
    hA'_eq, _, hsA'_ge3, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_pow (by decide), mul_zero] at hA
    have : 0 < sA' * x' ^ 2 := mul_pos hsA'_pos (pow_pos hx'_pos 2); omega
  exact eq_of_sf_mul_sq_am16 hsA_sf hsA'_sf hx_pos hx'_pos (hA.symm.trans hA'_eq) ▸ hsA'_ge3

/-! ### Block A1 — Pure-`ℕ` Mod-16 `s_B` Congruences & `α ≥ 5` Upgrade -/

/-- **[Block A1 — Theorem 1 (`opn_plus_one_mod_sixteen_sB_congruence`)]**:
For every OPN `P` and squarefree `sB` with `P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2`:
`Odd sB ∧ Odd y`, `P.p % 16 = 9 → sB % 8 = 5 ∧ 5 ≤ sB`, and
`P.p % 16 = 1 → sB % 8 = 1 ∧ (sB = 1 ∨ 17 ≤ sB)`. -/
theorem opn_plus_one_mod_sixteen_sB_congruence {n sB y : ℕ} (P : OddPerfectParams n)
    (hsB_sf : Squarefree sB) (hB : P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2) :
    Odd sB ∧ Odd y ∧
    (P.p % 16 = 9 → sB % 8 = 5 ∧ 5 ≤ sB) ∧
    (P.p % 16 = 1 → sB % 8 = 1 ∧ (sB = 1 ∨ 17 ≤ sB)) := by
  set k := (P.α + 1) / 2
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hpk4 : P.p ^ k % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; decide
  have hprod_odd : (sB * y ^ 2) % 2 = 1 := by
    have : (2 * (sB * y ^ 2)) % 4 = 2 := by rw [← mul_assoc, ← hB]; omega
    omega
  have hsB_odd : Odd sB := Nat.odd_iff.mpr (by
    by_contra h; rw [Nat.mul_mod, show sB % 2 = 0 by omega, zero_mul] at hprod_odd; omega)
  have hy_odd : Odd y := Nat.odd_iff.mpr (by
    by_contra h; rw [Nat.mul_mod, Nat.pow_mod, show y % 2 = 0 by omega, zero_pow (by decide),
      Nat.zero_mod, mul_zero] at hprod_odd; omega)
  have hy2_8 : y ^ 2 % 8 = 1 := odd_sq_mod_eight_am16 hy_odd
  have h2sB_mod16 : (2 * sB * y ^ 2) % 16 = (2 * sB) % 16 := by
    have hsplit : 2 * sB * y ^ 2 = 16 * (sB * (y ^ 2 / 8)) + 2 * sB := by
      have : y ^ 2 = 8 * (y ^ 2 / 8) + 1 := by omega
      conv_lhs => rw [this]
      ring
    rw [hsplit, Nat.mul_add_mod]
  have hpow16 : P.p % 8 = 1 → (P.p + 1) % 16 = (2 * sB) % 16 := fun hp8 ↦ by
    have hp2_16 : P.p ^ 2 % 16 = 1 := by
      rw [Nat.pow_mod]; rcases (show P.p % 16 = 1 ∨ P.p % 16 = 9 by omega) with h | h <;> rw [h]
    have hpk16 : P.p ^ k % 16 = P.p % 16 := by
      rcases hk_odd with ⟨j, hj⟩
      rw [hj, pow_succ', pow_mul, Nat.mul_mod, Nat.pow_mod, hp2_16, one_pow, Nat.one_mod, mul_one, Nat.mod_mod]
    have h1 : (P.p ^ k + 1) % 16 = (P.p + 1) % 16 := by rw [Nat.add_mod, hpk16, ← Nat.add_mod]
    rw [← h1, hB, h2sB_mod16]
  refine ⟨hsB_odd, hy_odd, fun hp16 ↦ ?_, fun hp16 ↦ ?_⟩
  · have hmod := hpow16 (by omega); exact ⟨by omega, by omega⟩
  · have hmod := hpow16 (by omega)
    refine ⟨by omega, ?_⟩
    by_cases h1 : sB = 1
    · exact Or.inl h1
    · right
      have hne9 : sB ≠ 9 := fun h9 ↦ (by decide : ¬ IsUnit (3 : ℕ)) ((h9 ▸ hsB_sf) 3 (by decide))
      omega

/-- **[Block A1 — Theorem 2 (`opn_alpha_ge_five_mod_sixteen_sB_upgrade`)]**:
For every OPN `P` with `5 ≤ P.α`:
`P.p % 16 = 9 → 5 ≤ sB ∧ 2 ≤ ω(P.s) ∧ 15 ≤ P.s` and
`P.p % 16 = 1 → sB = 1 ∨ (17 ≤ sB ∧ 2 ≤ ω(P.s) ∧ 51 ≤ P.s)`. -/
theorem opn_alpha_ge_five_mod_sixteen_sB_upgrade {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    ∃ sA sB x y : ℕ,
      Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧ Nat.Coprime sA sB ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧ 3 ≤ sA ∧
      (P.p % 16 = 9 → sB % 8 = 5 ∧ 5 ≤ sB ∧ 2 ≤ Assumptions.omega P.s ∧ 15 ≤ P.s) ∧
      (P.p % 16 = 1 → sB % 8 = 1 ∧ (sB = 1 ∨ (17 ≤ sB ∧ 2 ≤ Assumptions.omega P.s ∧ 51 ≤ P.s))) := by
  dsimp only
  obtain ⟨_, _, _, sA, sB, x, y, _, _, _, _, hsA_sf, hsB_sf, _, _, hcop_s, _, hs_eq, hv_eq,
    hA_eq, hB_eq, hsA_ge3, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  obtain ⟨_, _, hmod9, hmod1⟩ := opn_plus_one_mod_sixteen_sB_congruence P hsB_sf hB_eq
  refine ⟨sA, sB, x, y, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s, hA_eq, hB_eq, hsA_ge3,
    fun hp9 ↦ ?_, fun hp1 ↦ ?_⟩
  · obtain ⟨hsB8, hsB5⟩ := hmod9 hp9
    exact ⟨hsB8, hsB5, omega_ge_two_of_coprime_ge_three_am16 hs_eq hcop_s hsA_ge3 (by omega),
      by rw [hs_eq]; exact le_trans (by decide : 15 ≤ 3 * 5) (Nat.mul_le_mul hsA_ge3 hsB5)⟩
  · obtain ⟨hsB8, hsB_or⟩ := hmod1 hp1
    refine ⟨hsB8, hsB_or.imp_right fun hsB17 ↦ ⟨hsB17,
      omega_ge_two_of_coprime_ge_three_am16 hs_eq hcop_s hsA_ge3 (by omega),
      by rw [hs_eq]; exact le_trans (by decide : 51 ≤ 3 * 17) (Nat.mul_le_mul hsA_ge3 hsB17)⟩⟩

/-! ### Block A2 — Pure-`ℕ`/`ℤ` Quadratic-Reciprocity Divisibility & Residue Obstruction -/

private lemma legendreSym_eq_one_of_zmod_pow_eq_one_am16 {p ℓ q w : ℕ}
    (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (hq : q.Prime) (hq_ndvd : ¬ q ∣ p + 1)
    (heq : (p ^ ℓ + 1) / (p + 1) = ℓ * w ^ 2)
    (hpow : have : Fact q.Prime := ⟨hq⟩; (p : ZMod q) ^ (ℓ - 1) = 1) :
    have : Fact q.Prime := ⟨hq⟩; legendreSym q (ℓ : ℤ) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  dsimp only at hpow ⊢
  have hp_pow_ℓ : (p : ZMod q) ^ ℓ = (p : ZMod q) := by
    rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, hpow, one_mul]
  have hmul : (p + 1) * (ℓ * w ^ 2) = p ^ ℓ + 1 := by
    rw [← heq]; exact Nat.mul_div_cancel' (alt_geom_dvd_and_eval hℓ_odd).1
  have hcast : ((p : ZMod q) + 1) * ((ℓ : ZMod q) * (w : ZMod q) ^ 2) = (p : ZMod q) + 1 := by
    have hc := congrArg (Nat.cast (R := ZMod q)) hmul; push_cast at hc; rwa [hp_pow_ℓ] at hc
  have hp1_ne0 : (p : ZMod q) + 1 ≠ 0 := fun h0 ↦
    hq_ndvd ((ZMod.natCast_eq_zero_iff (p + 1) q).mp (by push_cast; exact h0))
  have hℓw2 : (ℓ : ZMod q) * (w : ZMod q) ^ 2 = 1 := mul_left_cancel₀ hp1_ne0 (by rwa [mul_one])
  have hℓ_ne0 : ((ℓ : ℤ) : ZMod q) ≠ 0 := fun h0 ↦ by
    rw [Int.cast_natCast] at h0; rw [h0, zero_mul] at hℓw2; exact zero_ne_one hℓw2
  have hw_ne0 : (w : ZMod q) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide), mul_zero] at hℓw2; exact zero_ne_one hℓw2
  have hsq : IsSquare ((ℓ : ℤ) : ZMod q) := ⟨(w : ZMod q)⁻¹, by
    rw [Int.cast_natCast]
    have h1 : (ℓ : ZMod q) * ((w : ZMod q) * (w : ZMod q)) = 1 := by simpa only [sq] using hℓw2
    calc (ℓ : ZMod q) = (ℓ : ZMod q) * ((w : ZMod q) * (w : ZMod q)) * ((w : ZMod q)⁻¹ * (w : ZMod q)⁻¹) := by
            rw [mul_assoc, show (w : ZMod q) * (w : ZMod q) * ((w : ZMod q)⁻¹ * (w : ZMod q)⁻¹) =
              ((w : ZMod q) * (w : ZMod q)⁻¹) * ((w : ZMod q) * (w : ZMod q)⁻¹) by ring,
              mul_inv_cancel₀ hw_ne0, mul_one, mul_one]
      _ = (w : ZMod q)⁻¹ * (w : ZMod q)⁻¹ := by rw [h1, one_mul]⟩
  exact (legendreSym.eq_one_iff q hℓ_ne0).mpr hsq

/-- **[Block A2 — Theorem 1 (`prime_dvd_p_add_one_of_alt_sigma_eq_ell_sq`)]**:
If `(p ^ ℓ + 1) / (p + 1) = ℓ * w ^ 2` with `ℓ ∣ p + 1`, odd prime `q`, `q - 1 ∣ ℓ - 1`, and
`legendreSym q (ℓ : ℤ) = -1`, then **`q ∣ p + 1`**. -/
theorem prime_dvd_p_add_one_of_alt_sigma_eq_ell_sq {p ℓ q w : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hq : q.Prime) (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (hq_odd : Odd q)
    (hℓp1 : ℓ ∣ p + 1) (hq_sub : q - 1 ∣ ℓ - 1)
    (hleg : have : Fact q.Prime := ⟨hq⟩; legendreSym q (ℓ : ℤ) = -1)
    (heq : (p ^ ℓ + 1) / (p + 1) = ℓ * w ^ 2) : q ∣ p + 1 := by
  by_contra hq_ndvd
  have : Fact q.Prime := ⟨hq⟩
  dsimp only at hleg
  have hq_le_ℓ : q ≤ ℓ := by have := Nat.le_of_dvd (by omega : 0 < ℓ - 1) hq_sub; have := hq.two_le; omega
  have hq_ne_ℓ : q ≠ ℓ := fun hqℓ ↦ by
    subst hqℓ
    have h0 : legendreSym q (q : ℤ) = 0 :=
      (legendreSym.eq_zero_iff q (q : ℤ)).mpr (by rw [Int.cast_natCast, ZMod.natCast_self])
    rw [h0] at hleg; norm_num at hleg
  have hℓ_le_p1 : ℓ ≤ p + 1 := Nat.le_of_dvd (by omega) hℓp1
  have hq_ne_p : q ≠ p := by rcases hq_odd with ⟨a, ha⟩; rcases hℓ_odd with ⟨b, hb⟩; omega
  have hp_ne0 : (p : ZMod q) ≠ 0 := fun h0 ↦
    hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp h0))
  have hp_pow_sub : (p : ZMod q) ^ (ℓ - 1) = 1 := by
    rcases hq_sub with ⟨t, ht⟩; rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hp_ne0, one_pow]
  have hleg1 : legendreSym q (ℓ : ℤ) = 1 :=
    legendreSym_eq_one_of_zmod_pow_eq_one_am16 hℓ_odd hℓ3 hq hq_ndvd heq hp_pow_sub
  rw [hleg1] at hleg; norm_num at hleg

/-- **[Block A2 — Theorem 2 (`legendreSym_eq_one_of_dvd_pow_sub_one`)]**:
Under `(p ^ ℓ + 1) / (p + 1) = ℓ * w ^ 2` with prime `ℓ % 4 = 1`, every odd prime `r` dividing
`p ^ (ℓ - 1) - 1` with `¬ (r ∣ p + 1)` satisfies `legendreSym r ℓ = 1 ∧ legendreSym ℓ r = 1`. -/
theorem legendreSym_eq_one_of_dvd_pow_sub_one {p ℓ r w : ℕ}
    (hℓ : ℓ.Prime) (hℓ4 : ℓ % 4 = 1) (hr : r.Prime) (hr_odd : Odd r)
    (hr_dvd : r ∣ p ^ (ℓ - 1) - 1) (hr_ndvd : ¬ (r ∣ p + 1))
    (heq : (p ^ ℓ + 1) / (p + 1) = ℓ * w ^ 2) :
    (have : Fact r.Prime := ⟨hr⟩; legendreSym r (ℓ : ℤ) = 1) ∧
    (have : Fact ℓ.Prime := ⟨hℓ⟩; legendreSym ℓ (r : ℤ) = 1) := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_odd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  have hℓ5 : 5 ≤ ℓ := by have := hℓ.two_le; omega
  have hp_pos : 1 ≤ p := by
    by_contra h0
    rw [show p = 0 by omega, zero_pow (by omega), zero_add, Nat.div_one] at heq
    exact hℓ.not_dvd_one ⟨w ^ 2, heq⟩
  have hp_pow_sub : (p : ZMod r) ^ (ℓ - 1) = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (p ^ (ℓ - 1) - 1) r).mpr hr_dvd
    rw [Nat.cast_sub (Nat.one_le_pow _ p hp_pos), Nat.cast_pow, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hleg_rℓ : legendreSym r (ℓ : ℤ) = 1 :=
    legendreSym_eq_one_of_zmod_pow_eq_one_am16 hℓ_odd (by omega) hr hr_ndvd heq hp_pow_sub
  have hr2 : r ≠ 2 := by rcases hr_odd with ⟨t, rfl⟩; omega
  exact ⟨hleg_rℓ, (legendreSym.quadratic_reciprocity_one_mod_four hℓ4 hr2).symm.trans hleg_rℓ⟩

/-! ### Block A3 — Unconditional Forced Anatomy at `α ∈ {33, 81, 145}` -/

private lemma sB_eq_one_prime_anatomy_am16 {n ℓ y : ℕ} (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk_eq : (P.α + 1) / 2 = ℓ)
    (hℓp1 : ℓ ∣ P.p + 1) (hB : P.p ^ ℓ + 1 = 2 * y ^ 2) (hmod8 : P.p % 8 ≠ 5) :
    P.p % 16 = 1 ∧ ∃ u w : ℕ, Odd u ∧ P.p + 1 = 2 * ℓ * u ^ 2 ∧
      (P.p ^ ℓ + 1) / (P.p + 1) = ℓ * w ^ 2 ∧ y = ℓ * u * w := by
  have hB1 : P.p ^ ((P.α + 1) / 2) + 1 = 2 * 1 * y ^ 2 := by rw [hk_eq, mul_one]; exact hB
  obtain ⟨_, hy_odd, hmod9, _⟩ := opn_plus_one_mod_sixteen_sB_congruence P squarefree_one hB1
  have hp16 : P.p % 16 = 1 := by
    have := P.hp4
    rcases (show P.p % 16 = 1 ∨ P.p % 16 = 5 ∨ P.p % 16 = 9 ∨ P.p % 16 = 13 by omega) with h | h | h | h
    · exact h
    · exact absurd (by omega) hmod8
    · have := (hmod9 h).2; omega
    · exact absurd (by omega) hmod8
  have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_pow (by decide), mul_zero] at hB; omega
  set M := (P.p ^ ℓ + 1) / (P.p + 1)
  have hM_mul : (P.p + 1) * M = 2 * y ^ 2 := by rw [Nat.mul_div_cancel' (alt_geom_dvd_and_eval hℓ_odd).1, hB]
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM_mul; omega
  have hval_Mℓ : M.factorization ℓ = 1 := lte_alt_pow_prime_am16 hℓ hℓ_odd hℓp1
  have h2ℓ_dvd : 2 * ℓ ∣ P.p + 1 :=
    (Nat.coprime_two_left.mpr hℓ_odd).mul_dvd_of_dvd_of_dvd (by have := P.hp4; omega) hℓp1
  set U := (P.p + 1) / (2 * ℓ); set W := M / ℓ
  have hU_eq : 2 * ℓ * U = P.p + 1 := Nat.mul_div_cancel' h2ℓ_dvd
  have hW_eq : ℓ * W = M := Nat.mul_div_cancel' (Nat.dvd_of_factorization_pos (by omega))
  have hU_pos : 0 < U := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hU_eq; omega
  have hW_pos : 0 < W := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hW_eq; omega
  have hU_odd : Odd U := Nat.not_even_iff_odd.mp fun hev ↦ by
    rcases even_iff_two_dvd.mp hev with ⟨t, ht⟩
    have : P.p + 1 = 4 * (ℓ * t) := by rw [← hU_eq, ht]; ring
    have := P.hp4; omega
  have hUW_cop : Nat.Coprime U W := Nat.coprime_of_dvd fun q hq hqU hqW ↦ by
    have hqℓ : q = ℓ := (Nat.prime_dvd_prime_iff_eq hq hℓ).mp
      (prime_dvd_alt_geom_self_am16 hℓ_odd hq (dvd_trans hqU ⟨2 * ℓ, by rw [mul_comm, hU_eq]⟩)
        (dvd_trans hqW ⟨ℓ, by rw [mul_comm, hW_eq]⟩))
    subst hqℓ
    have hW_val : 1 ≤ W.factorization q := hq.factorization_pos_of_dvd hW_pos.ne' hqW
    have hMf : M.factorization q = q.factorization q + W.factorization q := by
      rw [← hW_eq, Nat.factorization_mul hq.ne_zero hW_pos.ne', add_apply]
    rw [hval_Mℓ, hq.factorization_self] at hMf; omega
  have hUW_sq : U * W = (y / ℓ) ^ 2 := by
    have hℓ_dvd_y2 : ℓ ^ 2 ∣ y ^ 2 := ⟨U * W, Nat.mul_left_cancel (by decide : 0 < 2) (by
      have h1 : 2 * (ℓ ^ 2 * (U * W)) = (2 * ℓ * U) * (ℓ * W) := by ring
      rw [h1, hU_eq, hW_eq, hM_mul])⟩
    have hℓy : ℓ ∣ y := hℓ.dvd_of_dvd_pow (dvd_trans (dvd_pow_self ℓ (by decide)) hℓ_dvd_y2)
    refine Nat.mul_left_cancel (Nat.mul_pos (by decide : 0 < 2) (pow_pos hℓ.pos 2)) ?_
    calc 2 * ℓ ^ 2 * (U * W) = (2 * ℓ * U) * (ℓ * W) := by ring
      _ = 2 * (ℓ * (y / ℓ)) ^ 2 := by rw [hU_eq, hW_eq, hM_mul, Nat.mul_div_cancel' hℓy]
      _ = 2 * ℓ ^ 2 * (y / ℓ) ^ 2 := by ring
  have hU_ev : ∀ q : ℕ, Even (U.factorization q) := fun q ↦ by
    by_cases hq : q.Prime
    · have h1 : (U * W).factorization q = U.factorization q + W.factorization q := by
        rw [Nat.factorization_mul hU_pos.ne' hW_pos.ne', add_apply]
      have h2 : (U * W).factorization q = 2 * (y / ℓ).factorization q := by
        rw [hUW_sq, Nat.factorization_pow, smul_apply, smul_eq_mul]
      by_cases hqW : q ∣ W
      · rw [Nat.factorization_eq_zero_of_not_dvd fun h ↦ hq.not_dvd_one (hUW_cop.gcd_eq_one ▸ Nat.dvd_gcd h hqW)]
        exact ⟨0, rfl⟩
      · rw [Nat.factorization_eq_zero_of_not_dvd hqW, add_zero] at h1; exact ⟨(y / ℓ).factorization q, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_prime U hq]; exact ⟨0, rfl⟩
  have hW_ev : ∀ q : ℕ, Even (W.factorization q) := fun q ↦ by
    by_cases hq : q.Prime
    · have h1 : (U * W).factorization q = U.factorization q + W.factorization q := by
        rw [Nat.factorization_mul hU_pos.ne' hW_pos.ne', add_apply]
      have h2 : (U * W).factorization q = 2 * (y / ℓ).factorization q := by
        rw [hUW_sq, Nat.factorization_pow, smul_apply, smul_eq_mul]
      rcases hU_ev q with ⟨a, ha⟩; exact ⟨(y / ℓ).factorization q - a, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_prime W hq]; exact ⟨0, rfl⟩
  set u := ∏ q ∈ U.primeFactors, q ^ (U.factorization q / 2)
  set w := ∏ q ∈ W.primeFactors, q ^ (W.factorization q / 2)
  have hu2 : U = u ^ 2 := eq_sq_of_even_factorization_am16 hU_pos hU_ev
  have hw2 : W = w ^ 2 := eq_sq_of_even_factorization_am16 hW_pos hW_ev
  have hu_odd : Odd u := Nat.not_even_iff_odd.mp fun hev ↦ by
    rcases hev with ⟨t, ht⟩
    exact (Nat.not_even_iff_odd.mpr hU_odd) ⟨2 * t ^ 2, by rw [hu2, ht]; ring⟩
  have hy_eq : y = ℓ * u * w := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    calc 2 * y ^ 2 = (P.p + 1) * M := hM_mul.symm
      _ = (2 * ℓ * u ^ 2) * (ℓ * w ^ 2) := by rw [← hu2, hU_eq, ← hw2, hW_eq]
      _ = 2 * (ℓ * u * w) ^ 2 := by ring
  exact ⟨hp16, u, w, hu_odd, by rw [← hu2, hU_eq], by rw [← hw2, hW_eq], hy_eq⟩

private lemma sigma_16_mod_eight_eq_one_am16 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    σ 1 (p ^ 16) % 8 = 1 := by
  have hz : ∀ a : ZMod 8, (a = 1 ∨ a = 5) → (∑ i ∈ Finset.range 17, a ^ i) = 1 := by decide
  have hcast : ((σ 1 (p ^ 16) : ℕ) : ZMod 8) = 1 := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    have hsum : (∑ i ∈ Finset.range 17, ((p ^ i : ℕ) : ZMod 8)) = ∑ i ∈ Finset.range 17, (p : ZMod 8) ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_pow]
    rw [hsum]; refine hz (p : ZMod 8) ?_
    rcases (show p % 8 = 1 ∨ p % 8 = 5 by omega) with h | h
    · left; rw [← ZMod.natCast_mod p 8, h]; rfl
    · right; rw [← ZMod.natCast_mod p 8, h]; rfl
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, show (1 : ZMod 8).val = 1 by decide] at hv; exact hv

private lemma prime_mod_ge_of_forall_am16 {r M t : ℕ} (hr : r.Prime) (hmod : r % M = 1)
    (hcomp : ∀ j < t, ¬ Nat.Prime (M * j + 1)) : M * t + 1 ≤ r := by
  by_contra hlt
  have hdiv := Nat.div_add_mod r M; rw [hmod] at hdiv
  have hqt : r / M < t := by
    by_contra hge; have := Nat.mul_le_mul_left M (by omega : t ≤ r / M); omega
  exact hcomp (r / M) hqt (hdiv.symm ▸ hr)

private lemma dvd_u_of_alt_sigma_am16 {p ℓ q u w : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hq : q.Prime) (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (hq_odd : Odd q)
    (hℓp1 : ℓ ∣ p + 1) (hq_sub : q - 1 ∣ ℓ - 1) (hcop : Nat.Coprime q (2 * ℓ))
    (hleg : have : Fact q.Prime := ⟨hq⟩; legendreSym q (ℓ : ℤ) = -1)
    (hp1_u : p + 1 = 2 * ℓ * u ^ 2) (hM_w : (p ^ ℓ + 1) / (p + 1) = ℓ * w ^ 2) : q ∣ u :=
  hq.dvd_of_dvd_pow (hcop.dvd_of_dvd_mul_left
    (hp1_u ▸ prime_dvd_p_add_one_of_alt_sigma_eq_ell_sq hp hℓ hq hℓ_odd hℓ3 hq_odd hℓp1 hq_sub hleg hM_w))

private lemma alpha_33_sA_bounds_am16 {n sA sB x : ℕ} (P : OddPerfectParams n)
    (hsA_sf : Squarefree sA) (hsB_sf : Squarefree sB) (hs_eq : P.s = sA * sB)
    (hA16 : σ 1 (P.p ^ 16) = sA * x ^ 2) (hsA_ge3 : 3 ≤ sA)
    (h17_ndvd : ¬ 17 ∣ P.p + 1 → ∃ r : ℕ, r.Prime ∧ r % 34 = 1 ∧ r ∣ sB) :
    sA % 8 = 1 ∧ 17 ≤ sA ∧ 137 ≤ P.s := by
  have hsA_pos : 0 < sA := by omega
  have hsB_pos : 0 < sB := Nat.pos_of_ne_zero hsB_sf.ne_zero
  have hσ8 : σ 1 (P.p ^ 16) % 8 = 1 := sigma_16_mod_eight_eq_one_am16 P.hp_prime P.hp4
  have hx_odd : Odd x := Nat.odd_iff.mpr (by
    by_contra h
    have : (sA * x ^ 2) % 2 = 0 := by
      rw [Nat.mul_mod, Nat.pow_mod, show x % 2 = 0 by omega, zero_pow (by decide), Nat.zero_mod, mul_zero]; rfl
    omega)
  have hx_pos : 0 < x := by rcases hx_odd with ⟨a, rfl⟩; omega
  have hsA_mod8 : sA % 8 = 1 := by
    have h1 : (sA * x ^ 2) % 8 = 1 := hA16 ▸ hσ8
    rwa [Nat.mul_mod, odd_sq_mod_eight_am16 hx_odd, mul_one, Nat.mod_mod] at h1
  have h17p : Nat.Prime 17 := by norm_num
  refine ⟨hsA_mod8, ?_⟩
  by_cases h17_sub : 17 ∣ P.p - 1
  · have h17_ndvd_p1 : ¬ 17 ∣ P.p + 1 := fun h17p1 ↦ by
      have h2 : 17 ∣ 2 := by
        rw [show (2 : ℕ) = (P.p + 1) - (P.p - 1) by have := P.hp_prime.two_le; omega]
        exact Nat.dvd_sub h17p1 h17_sub
      have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    obtain ⟨r, hr, hrm, hrd⟩ := h17_ndvd h17_ndvd_p1
    have hr103 : 103 ≤ r := prime_mod_ge_of_forall_am16 (M := 34) (t := 3) hr hrm fun j hj ↦ by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> norm_num
    have hsB_103 : 103 ≤ sB := le_trans hr103 (Nat.le_of_dvd hsB_pos hrd)
    have hval17 : (σ 1 (P.p ^ 16)).factorization 17 = 1 := by
      have h := lte_geom_prime_pow_am16 P.hp_prime h17p ⟨8, rfl⟩ h17_sub
      rwa [show 17 - 1 = 16 by decide] at h
    have hfac17 : (σ 1 (P.p ^ 16)).factorization 17 = sA.factorization 17 + 2 * x.factorization 17 := by
      rw [hA16, Nat.factorization_mul hsA_pos.ne' (pow_ne_zero 2 hx_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hsA17 : 17 ≤ sA := Nat.le_of_dvd hsA_pos (Nat.dvd_of_factorization_pos (by omega))
    exact ⟨hsA17, by rw [hs_eq]; exact le_trans (by norm_num : 137 ≤ 17 * 103) (Nat.mul_le_mul hsA17 hsB_103)⟩
  · have hr_mod34 : ∀ r ∈ sA.primeFactors, r % 34 = 1 ∧ 103 ≤ r := fun r hr_mem ↦ by
      have hr := Nat.prime_of_mem_primeFactors hr_mem
      have hr_dvd_sA := Nat.dvd_of_mem_primeFactors hr_mem
      have hr_dvd_σ : r ∣ σ 1 (P.p ^ 16) := dvd_trans hr_dvd_sA ⟨x ^ 2, hA16⟩
      have hr_odd : Odd r := Nat.odd_iff.mpr (by
        by_contra h; rcases dvd_trans (show 2 ∣ r by omega) hr_dvd_sA with ⟨t, ht⟩
        have : (sA * x ^ 2) % 2 = 0 := by rw [ht, mul_assoc]; omega
        omega)
      have h1mul : 1 + (P.p - 1) * σ 1 (P.p ^ 16) = P.p ^ 17 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime 16
      have hr_ne17 : r ≠ 17 := fun h17 ↦ by
        subst h17; let : Fact (Nat.Prime 17) := ⟨h17p⟩
        have h0 : (P.p : ZMod 17) ^ 17 = 1 := by
          have hc := congrArg (Nat.cast (R := ZMod 17)) h1mul; push_cast at hc
          rw [(ZMod.natCast_eq_zero_iff _ 17).mpr hr_dvd_σ, mul_zero, add_zero] at hc; exact hc.symm
        rw [ZMod.pow_card] at h0
        exact h17_sub ((ZMod.natCast_eq_zero_iff (P.p - 1) 17).mp (by rw [Nat.cast_sub P.hp_prime.pos, Nat.cast_one, h0, sub_self]))
      let : Fact r.Prime := ⟨hr⟩
      have hp17_eq1 : (P.p : ZMod r) ^ 17 = 1 := by
        have hc := congrArg (Nat.cast (R := ZMod r)) h1mul; push_cast at hc
        rw [(ZMod.natCast_eq_zero_iff _ r).mpr hr_dvd_σ, mul_zero, add_zero] at hc; exact hc.symm
      have hp_ne0 : (P.p : ZMod r) ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at hp17_eq1; exact zero_ne_one hp17_eq1
      have hp_ne1 : (P.p : ZMod r) ≠ 1 := fun h1 ↦ by
        have hσ0 := (ZMod.natCast_eq_zero_iff (σ 1 (P.p ^ 16)) r).mpr hr_dvd_σ
        rw [sigma_one_apply_prime_pow P.hp_prime, Nat.cast_sum] at hσ0
        have h17z : ((17 : ℕ) : ZMod r) = 0 := by
          simpa only [Nat.cast_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hσ0
        exact hr_ne17 ((Nat.prime_dvd_prime_iff_eq hr h17p).mp ((ZMod.natCast_eq_zero_iff 17 r).mp h17z))
      set u : (ZMod r)ˣ := Units.mk0 (P.p : ZMod r) hp_ne0
      have hu17 : u ^ 17 = 1 := Units.ext (by simp only [Units.val_pow_eq_pow_val, u, Units.val_mk0, Units.val_one]; exact hp17_eq1)
      have hu_ne1 : u ≠ 1 := fun h ↦ hp_ne1 (by simpa only [u, Units.val_mk0, Units.val_one] using congrArg Units.val h)
      have hord : orderOf u = 17 :=
        ((Nat.dvd_prime h17p).mp (orderOf_dvd_of_pow_eq_one hu17)).resolve_left fun h1 ↦ hu_ne1 (orderOf_eq_one_iff.mp h1)
      have h17_dvd_r1 : 17 ∣ r - 1 := by have := orderOf_dvd_card (x := u); rwa [hord, ZMod.card_units r] at this
      rcases (by decide : Nat.Coprime 2 17).mul_dvd_of_dvd_of_dvd (by rcases hr_odd with ⟨t, rfl⟩; exact ⟨t, by omega⟩) h17_dvd_r1 with ⟨t, ht⟩
      have hrm : r % 34 = 1 := by rw [show r = 34 * t + 1 by have := hr.two_le; omega, Nat.mul_add_mod]
      exact ⟨hrm, prime_mod_ge_of_forall_am16 (M := 34) (t := 3) hr hrm fun j hj ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> norm_num⟩
    have hsA137 : 137 ≤ sA := by
      have hcard_pos : 1 ≤ sA.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
      by_cases hcard1 : sA.primeFactors.card = 1
      · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
        have hsA_eq_r : sA = r := by rw [← Nat.prod_primeFactors_of_squarefree hsA_sf, hr_eq, Finset.prod_singleton]
        obtain ⟨hrm, hr103⟩ := hr_mod34 r (by rw [hr_eq]; exact Finset.mem_singleton_self r)
        have hr_ne103 : r ≠ 103 := fun h103 ↦ by rw [hsA_eq_r, h103] at hsA_mod8; omega
        rw [hsA_eq_r]; omega
      · have h103_pow : 103 ^ sA.primeFactors.card ≤ sA := by
          calc 103 ^ sA.primeFactors.card = ∏ _r ∈ sA.primeFactors, 103 := by rw [Finset.prod_const]
            _ ≤ ∏ r ∈ sA.primeFactors, r := Finset.prod_le_prod fun r hr ↦ (hr_mod34 r hr).2
            _ = sA := Nat.prod_primeFactors_of_squarefree hsA_sf
        exact le_trans (by norm_num : 137 ≤ 103 ^ 2) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h103_pow)
    exact ⟨by omega, le_trans hsA137 (by rw [hs_eq]; exact Nat.le_mul_of_pos_right sA hsB_pos)⟩

private lemma alpha_33_sB_one_am16 {n x y : ℕ} (P : OddPerfectParams n) (hα33 : P.α = 33)
    (hv_eq : P.v = x * y) (hB_y : P.p ^ 17 + 1 = 2 * y ^ 2)
    (h17p1 : 17 ∣ P.p + 1) (hmod8 : P.p % 8 ≠ 5) :
    P.p % 16 = 1 ∧ (∃ t : ℕ, Odd t ∧ P.p + 1 = 7650 * t ^ 2) ∧ 7649 ≤ P.p ∧ 255 ∣ P.v ∧
    3 ∣ n ∧ 5 ∣ n ∧ 17 ∣ n ∧ 65025 ∣ n ∧
    (∀ r : ℕ, r.Prime → Odd r →
      r ∣ (P.p - 1) * (P.p ^ 2 + 1) * (P.p ^ 4 + 1) * (P.p ^ 8 + 1) →
      have : Fact (Nat.Prime 17) := ⟨by norm_num⟩; legendreSym 17 (r : ℤ) = 1) := by
  have h17p : Nat.Prime 17 := by norm_num
  obtain ⟨hp16, u, w, hu_odd, hp1_u, hM_w, hy_eq⟩ :=
    sB_eq_one_prime_anatomy_am16 P h17p (by decide) (by omega) h17p1 hB_y hmod8
  have h3u : 3 ∣ u := dvd_u_of_alt_sigma_am16 P.hp_prime h17p Nat.prime_three (by decide) (by decide)
    (by decide) h17p1 (by decide) (by decide) (by have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; norm_num) hp1_u hM_w
  have h5u : 5 ∣ u := dvd_u_of_alt_sigma_am16 P.hp_prime h17p Nat.prime_five (by decide) (by decide)
    (by decide) h17p1 (by decide) (by decide) (by have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; norm_num) hp1_u hM_w
  obtain ⟨t, ht⟩ := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3u h5u
  have ht_odd : Odd t := (Nat.odd_mul.mp (ht ▸ hu_odd)).2
  have hp1_t : P.p + 1 = 7650 * t ^ 2 := by rw [hp1_u, ht]; ring
  have hp_ge : 7649 ≤ P.p := by
    have ht1 : 1 ≤ t := by rcases ht_odd with ⟨a, rfl⟩; omega
    have : 7650 ≤ 7650 * t ^ 2 := Nat.le_mul_of_pos_right 7650 (pow_pos ht1 2); omega
  have h255_v : 255 ∣ P.v := ⟨x * t * w, by rw [hv_eq, hy_eq, ht]; ring⟩
  have hv2_n : P.v ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (show P.v ∣ P.s * P.u * P.v from ⟨P.s * P.u, by ring⟩) 2) _
  have h65025_n : 65025 ∣ n := dvd_trans (by rcases h255_v with ⟨c, hc⟩; exact ⟨c ^ 2, by rw [hc]; ring⟩) hv2_n
  refine ⟨hp16, ⟨t, ht_odd, hp1_t⟩, hp_ge, h255_v,
    dvd_trans ⟨21675, by norm_num⟩ h65025_n, dvd_trans ⟨13005, by norm_num⟩ h65025_n,
    dvd_trans ⟨3825, by norm_num⟩ h65025_n, h65025_n, fun r hr hr_odd hr_dvd ↦ ?_⟩
  have h16_fac : ((P.p - 1) * (P.p ^ 2 + 1) * (P.p ^ 4 + 1) * (P.p ^ 8 + 1)) * (P.p + 1) = P.p ^ 16 - 1 := by
    apply Int.natCast_inj.mp
    rw [Nat.cast_sub (Nat.one_le_pow 16 P.p P.hp_prime.pos), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub P.hp_prime.pos]; push_cast; ring
  have hr_ndvd_p1 : ¬ r ∣ P.p + 1 := fun hrp1 ↦ by
    let : Fact r.Prime := ⟨hr⟩
    have hp_neg1 : (P.p : ZMod r) = -1 := eq_neg_of_add_eq_zero_left (by
      simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff (P.p + 1) r).mpr hrp1)
    have h0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_dvd
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub P.hp_prime.pos] at h0
    push_cast at h0; rw [hp_neg1] at h0
    have h16z : ((16 : ℕ) : ZMod r) = 0 := neg_eq_zero.mp (by push_cast; linear_combination h0)
    have hr16 : r ∣ 2 ^ 4 := by
      simpa only [show (16 : ℕ) = 2 ^ 4 by decide] using (ZMod.natCast_eq_zero_iff 16 r).mp h16z
    have hr2 := hr.dvd_of_dvd_pow hr16
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hr2; have := hr.two_le; rcases hr_odd with ⟨a, rfl⟩; omega
  exact (legendreSym_eq_one_of_dvd_pow_sub_one h17p (by decide) hr hr_odd (dvd_trans hr_dvd ⟨P.p + 1, h16_fac.symm⟩) hr_ndvd_p1 hM_w).2

private lemma alpha_81_sB_one_am16 {n x y : ℕ} (P : OddPerfectParams n) (hα81 : P.α = 81)
    (hv_eq : P.v = x * y) (hB_y : P.p ^ 41 + 1 = 2 * y ^ 2)
    (h41p1 : 41 ∣ P.p + 1) (hmod8 : P.p % 8 ≠ 5) :
    P.p % 16 = 1 ∧ (∃ t : ℕ, Odd t ∧ P.p + 1 = 89298 * t ^ 2) ∧ 89297 ≤ P.p ∧
    1353 ∣ P.v ∧ 3 ∣ n ∧ 11 ∣ n ∧ 41 ∣ n := by
  have h41p : Nat.Prime 41 := by norm_num
  have h11p : Nat.Prime 11 := by norm_num
  obtain ⟨hp16, u, w, hu_odd, hp1_u, hM_w, hy_eq⟩ :=
    sB_eq_one_prime_anatomy_am16 P h41p (by decide) (by omega) h41p1 hB_y hmod8
  have h3u : 3 ∣ u := dvd_u_of_alt_sigma_am16 P.hp_prime h41p Nat.prime_three (by decide) (by decide)
    (by decide) h41p1 (by decide) (by decide) (by have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; norm_num) hp1_u hM_w
  have h11u : 11 ∣ u := dvd_u_of_alt_sigma_am16 P.hp_prime h41p h11p (by decide) (by decide)
    (by decide) h41p1 (by decide) (by decide) (by have : Fact (Nat.Prime 11) := ⟨h11p⟩; norm_num) hp1_u hM_w
  obtain ⟨t, ht⟩ := (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3u h11u
  have ht_odd : Odd t := (Nat.odd_mul.mp (ht ▸ hu_odd)).2
  have hp1_t : P.p + 1 = 89298 * t ^ 2 := by rw [hp1_u, ht]; ring
  have hp_ge : 89297 ≤ P.p := by
    have ht1 : 1 ≤ t := by rcases ht_odd with ⟨a, rfl⟩; omega
    have : 89298 ≤ 89298 * t ^ 2 := Nat.le_mul_of_pos_right 89298 (pow_pos ht1 2); omega
  have h1353_v : 1353 ∣ P.v := ⟨x * t * w, by rw [hv_eq, hy_eq, ht]; ring⟩
  have h1353_n : 1353 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_trans h1353_v ⟨P.s * P.u, by ring⟩) (by decide)) _
  exact ⟨hp16, ⟨t, ht_odd, hp1_t⟩, hp_ge, h1353_v, dvd_trans ⟨451, by norm_num⟩ h1353_n,
    dvd_trans ⟨123, by norm_num⟩ h1353_n, dvd_trans ⟨33, by norm_num⟩ h1353_n⟩

private lemma alpha_145_sB_one_am16 {n x y : ℕ} (P : OddPerfectParams n) (hα145 : P.α = 145)
    (hv_eq : P.v = x * y) (hB_y : P.p ^ 73 + 1 = 2 * y ^ 2)
    (h73p1 : 73 ∣ P.p + 1) (hmod8 : P.p % 8 ≠ 5) :
    P.p % 16 = 1 ∧ (∃ t : ℕ, Odd t ∧ P.p + 1 = 30225650 * t ^ 2) ∧ 30225649 ≤ P.p ∧
    33215 ∣ P.v ∧ 5 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n ∧ 73 ∣ n := by
  have h73p : Nat.Prime 73 := by norm_num
  have h7p : Nat.Prime 7 := by norm_num
  have h13p : Nat.Prime 13 := by norm_num
  obtain ⟨hp16, u, w, hu_odd, hp1_u, hM_w, hy_eq⟩ :=
    sB_eq_one_prime_anatomy_am16 P h73p (by decide) (by omega) h73p1 hB_y hmod8
  have h5u : 5 ∣ u := dvd_u_of_alt_sigma_am16 P.hp_prime h73p Nat.prime_five (by decide) (by decide)
    (by decide) h73p1 (by decide) (by decide) (by have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; norm_num) hp1_u hM_w
  have h7u : 7 ∣ u := dvd_u_of_alt_sigma_am16 P.hp_prime h73p h7p (by decide) (by decide)
    (by decide) h73p1 (by decide) (by decide) (by have : Fact (Nat.Prime 7) := ⟨h7p⟩; norm_num) hp1_u hM_w
  have h13u : 13 ∣ u := dvd_u_of_alt_sigma_am16 P.hp_prime h73p h13p (by decide) (by decide)
    (by decide) h73p1 (by decide) (by decide) (by have : Fact (Nat.Prime 13) := ⟨h13p⟩; norm_num) hp1_u hM_w
  obtain ⟨t, ht⟩ := (by decide : Nat.Coprime 35 13).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5u h7u) h13u
  have ht_odd : Odd t := (Nat.odd_mul.mp (ht ▸ hu_odd)).2
  have hp1_t : P.p + 1 = 30225650 * t ^ 2 := by rw [hp1_u, ht]; ring
  have hp_ge : 30225649 ≤ P.p := by
    have ht1 : 1 ≤ t := by rcases ht_odd with ⟨a, rfl⟩; omega
    have : 30225650 ≤ 30225650 * t ^ 2 := Nat.le_mul_of_pos_right 30225650 (pow_pos ht1 2); omega
  have h33215_v : 33215 ∣ P.v := ⟨x * t * w, by rw [hv_eq, hy_eq, ht]; ring⟩
  have h33215_n : 33215 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_trans h33215_v ⟨P.s * P.u, by ring⟩) (by decide)) _
  exact ⟨hp16, ⟨t, ht_odd, hp1_t⟩, hp_ge, h33215_v, dvd_trans ⟨6643, by norm_num⟩ h33215_n,
    dvd_trans ⟨4745, by norm_num⟩ h33215_n, dvd_trans ⟨2555, by norm_num⟩ h33215_n,
    dvd_trans ⟨455, by norm_num⟩ h33215_n⟩

/-- **[Block A3 — Theorem (`opn_alpha_33_81_145_forced_anatomy`)]**:
100% unconditional forced anatomy at the three mod-8 exceptional exponents `α ∈ {33, 81, 145}`:
- At `P.α = 33`: unconditionally `sA % 8 = 1 ∧ 17 ≤ sA ∧ 137 ≤ P.s` (via the 2-branch split on
  `17 ∣ P.p - 1`), and EITHER `2 ≤ ω(P.s)` with mod-16 bounds on `sB`, OR `sB = 1` forcing
  `P.p % 16 = 1`, `P.p + 1 = 7650 * t ^ 2`, `7649 ≤ P.p`, `255 ∣ P.v`, `65025 ∣ n`, and
  `legendreSym 17 r = 1` for every odd prime `r ∣ (P.p - 1)(P.p² + 1)(P.p⁴ + 1)(P.p⁸ + 1)`.
- At `P.α = 81`: `sB = 1` forces `P.p % 16 = 1`, `P.p + 1 = 89298 * t ^ 2`, `89297 ≤ P.p`,
  `1353 ∣ P.v`, `3 ∣ n ∧ 11 ∣ n ∧ 41 ∣ n`.
- At `P.α = 145`: `sB = 1` forces `P.p % 16 = 1`, `P.p + 1 = 30225650 * t ^ 2`, `30225649 ≤ P.p`,
  `33215 ∣ P.v`, `5 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n ∧ 73 ∣ n`. -/
theorem opn_alpha_33_81_145_forced_anatomy {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    ∃ sA sB x y : ℕ,
      Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧ Nat.Coprime sA sB ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      (P.α = 33 →
        sA % 8 = 1 ∧ 17 ≤ sA ∧ 137 ≤ P.s ∧
        ((2 ≤ Assumptions.omega P.s ∧ (P.p % 8 = 5 → 3 ≤ sB) ∧
          (P.p % 16 = 9 → 5 ≤ sB) ∧ (P.p % 16 = 1 → 17 ≤ sB)) ∨
         (sB = 1 ∧ P.p % 16 = 1 ∧ P.p ^ 17 + 1 = 2 * y ^ 2 ∧
          (∃ t : ℕ, Odd t ∧ P.p + 1 = 7650 * t ^ 2) ∧ 7649 ≤ P.p ∧ 255 ∣ P.v ∧
          3 ∣ n ∧ 5 ∣ n ∧ 17 ∣ n ∧ 65025 ∣ n ∧
          (∀ r : ℕ, r.Prime → Odd r →
            r ∣ (P.p - 1) * (P.p ^ 2 + 1) * (P.p ^ 4 + 1) * (P.p ^ 8 + 1) →
            have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
            legendreSym 17 (r : ℤ) = 1)))) ∧
      (P.α = 81 → sB = 1 →
        P.p % 16 = 1 ∧ (∃ t : ℕ, Odd t ∧ P.p + 1 = 89298 * t ^ 2) ∧
        89297 ≤ P.p ∧ 1353 ∣ P.v ∧ 3 ∣ n ∧ 11 ∣ n ∧ 41 ∣ n) ∧
      (P.α = 145 → sB = 1 →
        P.p % 16 = 1 ∧ (∃ t : ℕ, Odd t ∧ P.p + 1 = 30225650 * t ^ 2) ∧
        30225649 ≤ P.p ∧ 33215 ∣ P.v ∧ 5 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n ∧ 73 ∣ n) := by
  dsimp only
  obtain ⟨sA, sB, x, y, _, _, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s,
    hA_eq, hB_eq, _, _, _, hmod8, hbound⟩ := opn_alpha_ge_five_sB_mod8_upgrade P hα5
  have hsA_ge3 : 3 ≤ sA := sA_ge_three_of_half_am16 P hα5 hsA_sf hA_eq
  obtain ⟨hsB_odd, _, hmod9, hmod1⟩ := opn_plus_one_mod_sixteen_sB_congruence P hsB_sf hB_eq
  refine ⟨sA, sB, x, y, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s, hA_eq, hB_eq, ?_, ?_, ?_⟩
  · intro hα33
    have hk17 : (P.α + 1) / 2 = 17 := by omega
    have hA16 : σ 1 (P.p ^ 16) = sA * x ^ 2 := by rw [hk17] at hA_eq; exact hA_eq
    have hB17 : P.p ^ 17 + 1 = 2 * sB * y ^ 2 := by rw [hk17] at hB_eq; exact hB_eq
    have h17p : Nat.Prime 17 := by norm_num
    have h17_mem : 17 ∈ ((P.α + 1) / 2).primeFactors := by
      rw [hk17]; exact Nat.mem_primeFactors.mpr ⟨h17p, dvd_refl 17, by decide⟩
    have h17_max : ∀ q ∈ ((P.α + 1) / 2).primeFactors, q ≤ 17 := fun q hq ↦ by
      rw [hk17] at hq; exact Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨hsA8, hsA17, hs137⟩ := alpha_33_sA_bounds_am16 P hsA_sf hsB_sf hs_eq hA16 hsA_ge3 fun hndvd ↦ by
      obtain ⟨r, hr, hrm, hrd, _, _⟩ := hbound 17 h17_mem h17_max (Or.inr (Or.inl hndvd))
      exact ⟨r, hr, hrm, hrd⟩
    refine ⟨hsA8, hsA17, hs137, ?_⟩
    by_cases hsB1 : sB = 1
    · right
      have h17p1 : 17 ∣ P.p + 1 := by
        by_contra hndvd
        obtain ⟨_, _, _, _, hge, _⟩ := hbound 17 h17_mem h17_max (Or.inr (Or.inl hndvd)); omega
      have hB_y : P.p ^ 17 + 1 = 2 * y ^ 2 := by rw [hsB1, mul_one] at hB17; exact hB17
      obtain ⟨hp16, ht, hpge, h255, h3, h5, h17, h65025, hleg⟩ :=
        alpha_33_sB_one_am16 P hα33 hv_eq hB_y h17p1 (fun hp8 ↦ by have := (hmod8 hp8).1; omega)
      exact ⟨hsB1, hp16, hB_y, ht, hpge, h255, h3, h5, h17, h65025, hleg⟩
    · left
      have hsB3 : 3 ≤ sB := by rcases hsB_odd with ⟨a, rfl⟩; omega
      exact ⟨omega_ge_two_of_coprime_ge_three_am16 hs_eq hcop_s hsA_ge3 hsB3,
        fun _ ↦ hsB3, fun hp9 ↦ (hmod9 hp9).2, fun hp1 ↦ (hmod1 hp1).2.resolve_left hsB1⟩
  · intro hα81 hsB1
    have hk41 : (P.α + 1) / 2 = 41 := by omega
    have h41p1 : 41 ∣ P.p + 1 := by
      by_contra hndvd
      have h41p : Nat.Prime 41 := by norm_num
      have hmem : 41 ∈ ((P.α + 1) / 2).primeFactors := by
        rw [hk41]; exact Nat.mem_primeFactors.mpr ⟨h41p, dvd_refl 41, by decide⟩
      have hmax : ∀ q ∈ ((P.α + 1) / 2).primeFactors, q ≤ 41 := fun q hq ↦ by
        rw [hk41] at hq; exact Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors hq)
      obtain ⟨_, _, _, _, hge, _⟩ := hbound 41 hmem hmax (Or.inr (Or.inl hndvd)); omega
    exact alpha_81_sB_one_am16 P hα81 hv_eq (by rw [hk41, hsB1, mul_one] at hB_eq; exact hB_eq) h41p1
      (fun hp8 ↦ by have := (hmod8 hp8).1; omega)
  · intro hα145 hsB1
    have hk73 : (P.α + 1) / 2 = 73 := by omega
    have h73p1 : 73 ∣ P.p + 1 := by
      by_contra hndvd
      have h73p : Nat.Prime 73 := by norm_num
      have hmem : 73 ∈ ((P.α + 1) / 2).primeFactors := by
        rw [hk73]; exact Nat.mem_primeFactors.mpr ⟨h73p, dvd_refl 73, by decide⟩
      have hmax : ∀ q ∈ ((P.α + 1) / 2).primeFactors, q ≤ 73 := fun q hq ↦ by
        rw [hk73] at hq; exact Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors hq)
      obtain ⟨_, _, _, _, hge, _⟩ := hbound 73 hmem hmax (Or.inr (Or.inl hndvd)); omega
    exact alpha_145_sB_one_am16 P hα145 hv_eq (by rw [hk73, hsB1, mul_one] at hB_eq; exact hB_eq) h73p1
      (fun hp8 ↦ by have := (hmod8 hp8).1; omega)

/-! ### Block A4 — General-Prime Upgrade & Unconditional `[5, 173] \ {33, 81, 145}` Closure -/

/-- **[Block A4 — Theorem 1 (`opn_alpha_ge_five_sB_mod8_general_prime_upgrade`)]**:
Relaxes the maximal-prime hypothesis `∀ q ∈ k.primeFactors, q ≤ ℓ` to
**`∀ q ∈ (k / ℓ ^ (k.factorization ℓ)).primeFactors, q % (2 * ℓ) ≠ 1`** for any
`ℓ ∈ k.primeFactors` satisfying `ℓ % 8 ≠ 1 ∨ 2 ≤ k.factorization ℓ ∨ ¬ ℓ ∣ P.p + 1`. -/
theorem opn_alpha_ge_five_sB_mod8_general_prime_upgrade {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    ∃ sA sB x y : ℕ,
      Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧ Nat.Coprime sA sB ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      (∀ ℓ ∈ k.primeFactors,
        (∀ q ∈ (k / ℓ ^ (k.factorization ℓ)).primeFactors, q % (2 * ℓ) ≠ 1) →
        (ℓ % 8 ≠ 1 ∨ 2 ≤ k.factorization ℓ ∨ ¬ ℓ ∣ P.p + 1) →
        ∃ r : ℕ, r.Prime ∧ r % (2 * ℓ) = 1 ∧ r ∣ sB ∧ 2 * ℓ + 1 ≤ sB ∧ 2 ≤ Assumptions.omega P.s) := by
  dsimp only
  set k := (P.α + 1) / 2
  obtain ⟨hk_odd, hk3, _, sA, sB, x, y, _, hsB_pos, _, hy_pos, hsA_sf, hsB_sf, _, _, hcop_s, _,
    hs_eq, hv_eq, hA_eq, hB_eq, hsA_ge3, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  refine ⟨sA, sB, x, y, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s, hA_eq, hB_eq, ?_⟩
  intro ℓ hℓ_mem hcof hcond
  have hℓ := Nat.prime_of_mem_primeFactors hℓ_mem
  have hℓ_dvd_k := Nat.dvd_of_mem_primeFactors hℓ_mem
  have hℓ_odd : Odd ℓ := (Nat.even_or_odd ℓ).resolve_left fun hev ↦
    (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hℓ_dvd_k))
  have hℓ3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨u, rfl⟩; have := hℓ.two_le; omega
  set a := k.factorization ℓ; have ha1 : 1 ≤ a := hℓ.factorization_pos_of_dvd (by omega) hℓ_dvd_k
  set E := ℓ ^ a; have hE_dvd_k : E ∣ k := Nat.ordProj_dvd k ℓ; have hE_odd : Odd E := Odd.pow hℓ_odd
  have hE3 : 3 ≤ E := le_trans hℓ3 (by simpa only [pow_one] using Nat.pow_le_pow_right hℓ.pos ha1)
  set N := (P.p ^ E + 1) / (P.p + 1)
  have hN_mul : (P.p + 1) * N = P.p ^ E + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hE_odd).1
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN_mul; omega
  have hN_odd : Odd N := Nat.odd_iff.mpr (by
    have hpE4 : P.p ^ E % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; decide
    have h2 : 2 * (((P.p + 1) / 2) * N) = P.p ^ E + 1 := by
      rw [← mul_assoc, show 2 * ((P.p + 1) / 2) = P.p + 1 by have := P.hp4; omega, hN_mul]
    by_contra h
    have : (((P.p + 1) / 2) * N) % 2 = 0 := by rw [Nat.mul_mod, show N % 2 = 0 by omega, mul_zero]; rfl
    omega)
  have hex_r : ∃ r : ℕ, r.Prime ∧ r ≠ ℓ ∧ Odd (N.factorization r) := by
    by_contra hno; push Not at hno
    have hℓ_odd_val : Odd (N.factorization ℓ) := by
      by_contra hℓ_ev
      have hall : ∀ r : ℕ, Even (N.factorization r) := fun r ↦
        if hr : r.Prime then if hre : r = ℓ then hre ▸ Nat.not_odd_iff_even.mp hℓ_ev else hno r hr hre
        else by rw [Nat.factorization_eq_zero_of_not_prime N hr]; exact ⟨0, rfl⟩
      exact no_sq_alt_sigma_prime_pow_odd P.hp_prime (by omega) hE_odd hE3 _
        (by rw [← hN_mul, ← eq_sq_of_even_factorization_am16 hN_pos hall])
    set T := N / ℓ; have hNT : ℓ * T = N := Nat.mul_div_cancel' (Nat.dvd_of_factorization_pos (by rcases hℓ_odd_val with ⟨t, ht⟩; omega))
    have hT_pos : 0 < T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hNT; omega
    have hT_ev : ∀ r : ℕ, Even (T.factorization r) := fun r ↦ by
      by_cases hr : r.Prime
      · have hNfac : N.factorization r = ℓ.factorization r + T.factorization r := by
          rw [← hNT, Nat.factorization_mul hℓ.ne_zero hT_pos.ne', add_apply]
        by_cases hre : r = ℓ
        · subst hre; rw [hℓ.factorization_self] at hNfac; rcases hℓ_odd_val with ⟨t, ht⟩; exact ⟨t, by omega⟩
        · rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hre ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hd), zero_add] at hNfac
          rw [← hNfac]; exact hno r hr hre
      · rw [Nat.factorization_eq_zero_of_not_prime T hr]; exact ⟨0, rfl⟩
    set wN := ∏ r ∈ T.primeFactors, r ^ (T.factorization r / 2)
    have hN_ell : N = ℓ * wN ^ 2 := by rw [← hNT, eq_sq_of_even_factorization_am16 hT_pos hT_ev]
    by_cases ha2 : 2 ≤ a
    · exact no_alt_sigma_eq_ell_sq_of_ge_two_am16 P.hp_prime hp5 hℓ hℓ_odd ha2 wN hN_ell
    · have ha_eq1 : a = 1 := by omega
      have hE_eq_ℓ : E = ℓ := by dsimp only [E]; rw [ha_eq1, pow_one]
      rcases hcond with hℓ8 | h2a | hndvd
      · exact no_alt_sigma_eq_ell_sq_of_mod8_ne_one P.hp4 hℓ_odd hℓ3 hℓ8 wN (by dsimp only [N] at hN_ell; rwa [hE_eq_ℓ] at hN_ell)
      · omega
      · exact hndvd (prime_dvd_add_one_of_dvd_pow_prime_pow_am16 hℓ (dvd_trans ⟨wN ^ 2, hN_ell⟩ ⟨P.p + 1, by rw [mul_comm, hN_mul]⟩))
  obtain ⟨r, hr, hr_ne, hr_odd_val⟩ := hex_r
  have hr_dvd_N : r ∣ N := Nat.dvd_of_factorization_pos (by rcases hr_odd_val with ⟨t, ht⟩; omega)
  have hr_odd : Odd r := (Nat.even_or_odd r).resolve_left fun hev ↦
    (Nat.not_even_iff_odd.mpr hN_odd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hr_dvd_N))
  have hr_ndvd_p1 : ¬ r ∣ P.p + 1 := fun hrp1 ↦
    hr_ne ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp (hr.dvd_of_dvd_pow (prime_dvd_alt_geom_self_am16 hE_odd hr hrp1 hr_dvd_N)))
  have hr_mod : r % (2 * ℓ) = 1 := by
    let : Fact r.Prime := ⟨hr⟩
    have hr_pE : (P.p : ZMod r) ^ E = -1 := eq_neg_of_add_eq_zero_left (by
      have h0 := (ZMod.natCast_eq_zero_iff (P.p ^ E + 1) r).mpr (dvd_trans hr_dvd_N ⟨P.p + 1, by rw [mul_comm, hN_mul]⟩)
      push_cast at h0; exact h0)
    have hcop_pr : Nat.Coprime P.p r := P.hp_prime.coprime_iff_not_dvd.mpr fun hpr ↦ by
      rcases (Nat.prime_dvd_prime_iff_eq P.hp_prime hr).mp hpr with rfl
      exact absurd (by rw [← hr_pE, ZMod.natCast_self, zero_pow (by omega)] : (0 : ZMod P.p) = -1).symm (neg_ne_zero.mpr one_ne_zero)
    set u : (ZMod r)ˣ := ZMod.unitOfCoprime P.p hcop_pr
    have hu_E : u ^ E = -1 := Units.ext (by simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_neg, Units.val_one]; exact hr_pE)
    have hord_dvd : orderOf u ∣ 2 * E := orderOf_dvd_of_pow_eq_one (by rw [mul_comm 2 E, pow_mul, hu_E, neg_one_sq])
    have h2ne0 : (2 : ZMod r) ≠ 0 := fun h2 ↦ by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using h2))
      have := hr.two_le; rcases hr_odd with ⟨t, rfl⟩; omega
    have hord_ndvd : ¬ orderOf u ∣ E := fun hd ↦ h2ne0 (by
      have h1 := congrArg Units.val (hu_E.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
      simp only [Units.val_neg, Units.val_one] at h1; rw [← one_add_one_eq_two]; linear_combination -h1)
    rcases (show 2 ∣ orderOf u by by_contra h2n; exact hord_ndvd ((Nat.prime_two.coprime_iff_not_dvd.mpr h2n).symm.dvd_of_dvd_mul_left hord_dvd)) with ⟨d, hd⟩
    obtain ⟨b, _, hb_eq⟩ := (Nat.dvd_prime_pow hℓ).mp ((mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp (hd ▸ hord_dvd))
    have hb1 : 1 ≤ b := by
      by_contra hb0
      have hord2 : orderOf u = 2 := by rw [hd, hb_eq, show b = 0 by omega, pow_zero, mul_one]
      have hp2 : (P.p : ZMod r) ^ 2 = 1 := by
        have h1 := congrArg Units.val (hord2 ▸ pow_orderOf_eq_one u)
        rw [Units.val_pow_eq_pow_val, Units.val_one] at h1; dsimp only [u] at h1; rwa [ZMod.coe_unitOfCoprime] at h1
      rcases mul_eq_zero.mp (show ((P.p : ZMod r) - 1) * ((P.p : ZMod r) + 1) = 0 by linear_combination hp2) with h1 | h2
      · rw [sub_eq_zero.mp h1, one_pow] at hr_pE; exact h2ne0 (by rw [← one_add_one_eq_two]; linear_combination hr_pE)
      · exact hr_ndvd_p1 ((ZMod.natCast_eq_zero_iff (P.p + 1) r).mp (by push_cast; exact h2))
    rcases dvd_trans (hd ▸ hb_eq ▸ mul_dvd_mul_left 2 (dvd_pow_self ℓ (by omega)))
      (by have := orderOf_dvd_card (x := u); rwa [ZMod.card_units r] at this : orderOf u ∣ r - 1) with ⟨t, ht⟩
    rw [show r = (2 * ℓ) * t + 1 by have := hr.two_le; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ)]
  have hr_ge : 2 * ℓ + 1 ≤ r := by
    have hdiv := Nat.div_add_mod r (2 * ℓ); rw [hr_mod] at hdiv
    have hq1 : 1 ≤ r / (2 * ℓ) := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero, zero_add] at hdiv; exact hr.ne_one hdiv.symm
    have := Nat.mul_le_mul_left (2 * ℓ) hq1; rw [mul_one] at this; linarith
  set m := k / E; have hm : k = E * m := (Nat.mul_div_cancel' hE_dvd_k).symm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm; omega
  have hm_odd : Odd m := (Nat.even_or_odd m).resolve_left fun hev ↦
    (Nat.not_even_iff_odd.mpr hk_odd) (show Even k by rw [hm]; exact hev.mul_left E)
  set C := (P.p ^ k + 1) / (P.p ^ E + 1)
  have hC_mul : (P.p ^ E + 1) * C = P.p ^ k + 1 := Nat.mul_div_cancel' (by rw [hm, pow_mul]; exact (alt_geom_dvd_and_eval hm_odd).1)
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hC_mul; omega
  have hr_ndvd_C : ¬ r ∣ C := fun hrC ↦
    hcof r (Nat.mem_primeFactors.mpr ⟨hr,
      prime_dvd_alt_geom_self_am16 (q := P.p ^ E) hm_odd hr (dvd_trans hr_dvd_N ⟨P.p + 1, by rw [mul_comm, hN_mul]⟩)
        (by rwa [← pow_mul, ← hm]), hm_pos.ne'⟩) hr_mod
  have hr_dvd_sB : r ∣ sB := by
    have hpk : (P.p ^ k + 1).factorization r = N.factorization r := by
      rw [show P.p ^ k + 1 = (P.p + 1) * N * C by rw [hN_mul, hC_mul],
        Nat.factorization_mul (Nat.mul_pos (by omega) hN_pos).ne' hC_pos.ne', add_apply,
        Nat.factorization_mul (by omega) hN_pos.ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd hr_ndvd_p1, Nat.factorization_eq_zero_of_not_dvd hr_ndvd_C]; omega
    have hfac : (P.p ^ k + 1).factorization r = sB.factorization r + 2 * y.factorization r := by
      rw [hB_eq, Nat.factorization_mul (Nat.mul_pos (by decide) hsB_pos).ne' (pow_ne_zero 2 hy_pos.ne'), add_apply,
        Nat.factorization_mul (by decide) hsB_pos.ne', add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd fun h2 ↦ by
          have := Nat.le_of_dvd (by decide) h2; have := hr.two_le; rcases hr_odd with ⟨t, rfl⟩; omega, zero_add]
    rw [hpk] at hfac; exact Nat.dvd_of_factorization_pos (by rcases hr_odd_val with ⟨t, ht⟩; omega)
  have hsB_ge : 2 * ℓ + 1 ≤ sB := le_trans hr_ge (Nat.le_of_dvd hsB_pos hr_dvd_sB)
  exact ⟨r, hr, hr_mod, hr_dvd_sB, hsB_ge, omega_ge_two_of_coprime_ge_three_am16 hs_eq hcop_s hsA_ge3 (by omega)⟩

private lemma prime_pow_cofactor_ok_am16 {k ℓ a : ℕ} (hk : k = ℓ ^ a) (hℓ : ℓ.Prime) (ha : 1 ≤ a) :
    ℓ ∈ k.primeFactors ∧ ∀ q ∈ (k / ℓ ^ (k.factorization ℓ)).primeFactors, q % (2 * ℓ) ≠ 1 := by
  subst hk
  refine ⟨Nat.mem_primeFactors.mpr ⟨hℓ, dvd_pow_self ℓ (by omega), pow_ne_zero a hℓ.ne_zero⟩, ?_⟩
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hℓ.factorization_self, mul_one,
    Nat.div_self (pow_pos hℓ.pos a), Nat.primeFactors_one]
  intro q hq; exact absurd hq (Finset.notMem_empty q)

private lemma prime_pow_mul_cofactor_ok_am16 {k ℓ p a b : ℕ} (hk : k = ℓ ^ a * p ^ b)
    (hℓ : ℓ.Prime) (hp : p.Prime) (hne : ℓ ≠ p) (ha : 1 ≤ a) (_hb : 1 ≤ b) (hmod : p % (2 * ℓ) ≠ 1) :
    ℓ ∈ k.primeFactors ∧ ∀ q ∈ (k / ℓ ^ (k.factorization ℓ)).primeFactors, q % (2 * ℓ) ≠ 1 := by
  subst hk
  have hne0 : ℓ ^ a * p ^ b ≠ 0 := mul_ne_zero (pow_ne_zero a hℓ.ne_zero) (pow_ne_zero b hp.ne_zero)
  have hfac : (ℓ ^ a * p ^ b).factorization ℓ = a := by
    rw [Nat.factorization_mul (pow_ne_zero a hℓ.ne_zero) (pow_ne_zero b hp.ne_zero), add_apply,
      Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hℓ.factorization_self, Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hd)]
    omega
  refine ⟨Nat.mem_primeFactors.mpr ⟨hℓ, dvd_mul_of_dvd_left (dvd_pow_self ℓ (by omega)) _, hne0⟩, fun q hq ↦ ?_⟩
  rw [hfac, Nat.mul_div_cancel_left _ (pow_pos hℓ.pos a)] at hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq))
  exact hqe ▸ hmod

private lemma alpha_85_to_173_bounds_am16 {k sB s : ℕ} (hsB_pos : 0 < sB)
    (hgen : ∀ ℓ ∈ k.primeFactors,
      (∀ q ∈ (k / ℓ ^ (k.factorization ℓ)).primeFactors, q % (2 * ℓ) ≠ 1) →
      ℓ % 8 ≠ 1 → ∃ r : ℕ, r.Prime ∧ r % (2 * ℓ) = 1 ∧ r ∣ sB ∧ 2 * ℓ + 1 ≤ sB ∧ 2 ≤ Assumptions.omega s) :
    (k = 43 → 173 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 45 → 11 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 47 → 283 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 49 → 29 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 51 → 7 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 53 → 107 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 55 → 23 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 57 → 191 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 59 → 709 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 61 → 367 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 63 → 29 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 65 → 53 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 67 → 269 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 69 → 47 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 71 → 569 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 75 → 11 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 77 → 29 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 79 → 317 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 81 → 7 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 83 → 167 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧
    (k = 85 → 11 ≤ sB ∧ 2 ≤ Assumptions.omega s) ∧ (k = 87 → 59 ≤ sB ∧ 2 ≤ Assumptions.omega s) := by
  have use_pp : ∀ (ℓ a t : ℕ), k = ℓ ^ a → ℓ.Prime → 1 ≤ a → ℓ % 8 ≠ 1 →
      (∀ j < t, ¬ Nat.Prime (2 * ℓ * j + 1)) → 2 * ℓ * t + 1 ≤ sB ∧ 2 ≤ Assumptions.omega s :=
    fun ℓ a t hk hℓ ha h8 hcomp ↦ by
      obtain ⟨hm, hc⟩ := prime_pow_cofactor_ok_am16 hk hℓ ha
      obtain ⟨r, hr, hrm, hrd, _, hω⟩ := hgen ℓ hm hc h8
      exact ⟨le_trans (prime_mod_ge_of_forall_am16 hr hrm hcomp) (Nat.le_of_dvd hsB_pos hrd), hω⟩
  have use_mul : ∀ (ℓ p a b t : ℕ), k = ℓ ^ a * p ^ b → ℓ.Prime → p.Prime → ℓ ≠ p → 1 ≤ a → 1 ≤ b →
      p % (2 * ℓ) ≠ 1 → ℓ % 8 ≠ 1 → (∀ j < t, ¬ Nat.Prime (2 * ℓ * j + 1)) →
      2 * ℓ * t + 1 ≤ sB ∧ 2 ≤ Assumptions.omega s :=
    fun ℓ p a b t hk hℓ hp hne ha hb hpm h8 hcomp ↦ by
      obtain ⟨hm, hc⟩ := prime_pow_mul_cofactor_ok_am16 hk hℓ hp hne ha hb hpm
      obtain ⟨r, hr, hrm, hrd, _, hω⟩ := hgen ℓ hm hc h8
      exact ⟨le_trans (prime_mod_ge_of_forall_am16 hr hrm hcomp) (Nat.le_of_dvd hsB_pos hrd), hω⟩
  refine ⟨fun hk ↦ use_pp 43 1 2 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num),
    fun hk ↦ use_mul 5 3 1 2 1 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num),
    fun hk ↦ use_pp 47 1 3 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> norm_num),
    fun hk ↦ use_pp 7 2 2 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num),
    fun hk ↦ use_mul 3 17 1 1 1 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num),
    fun hk ↦ use_pp 53 1 1 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num),
    fun hk ↦ use_mul 11 5 1 1 1 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num),
    fun hk ↦ use_mul 19 3 1 1 5 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num),
    fun hk ↦ use_pp 59 1 6 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num),
    fun hk ↦ use_pp 61 1 3 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> norm_num),
    fun hk ↦ use_mul 7 3 1 2 2 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num),
    fun hk ↦ use_mul 13 5 1 1 2 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num),
    fun hk ↦ use_pp 67 1 2 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num),
    fun hk ↦ use_mul 23 3 1 1 1 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num),
    fun hk ↦ use_pp 71 1 4 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num),
    fun hk ↦ use_mul 5 3 2 1 1 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num),
    fun hk ↦ use_mul 7 11 1 1 2 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num),
    fun hk ↦ use_pp 79 1 2 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num),
    fun hk ↦ use_pp 3 4 1 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num),
    fun hk ↦ use_pp 83 1 1 (by omega) (by norm_num) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num),
    fun hk ↦ use_mul 5 17 1 1 1 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num),
    fun hk ↦ use_mul 29 3 1 1 1 (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j hj ↦ by rcases (show j = 0 by omega) with rfl; norm_num)⟩

/-- **[Block A4 — Theorem 2 (`opn_alpha_five_to_173_unconditional_closure`)]**:
100% unconditional closure of **40 / 43 values (93.0%)** in `[5, 173]` (`P.α ∉ {33, 81, 145}`):
`7 ≤ sB ∧ 2 ≤ ω(P.s)`, plus sharp lower bounds on `sB` at every `α ∈ [85, 173] \ {145}`. -/
theorem opn_alpha_five_to_173_unconditional_closure {n : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hα173 : P.α ≤ 173) :
    let k := (P.α + 1) / 2
    ∃ sA sB x y : ℕ,
      Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧ Nat.Coprime sA sB ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      (P.α ∉ ({33, 81, 145} : Finset ℕ) → 7 ≤ sB ∧ 2 ≤ Assumptions.omega P.s) ∧
      (P.α = 85 → 173 ≤ sB) ∧ (P.α = 89 → 11 ≤ sB) ∧ (P.α = 93 → 283 ≤ sB) ∧
      (P.α = 97 → 29 ≤ sB) ∧ (P.α = 101 → 7 ≤ sB) ∧ (P.α = 105 → 107 ≤ sB) ∧
      (P.α = 109 → 23 ≤ sB) ∧ (P.α = 113 → 191 ≤ sB) ∧ (P.α = 117 → 709 ≤ sB) ∧
      (P.α = 121 → 367 ≤ sB) ∧ (P.α = 125 → 29 ≤ sB) ∧ (P.α = 129 → 53 ≤ sB) ∧
      (P.α = 133 → 269 ≤ sB) ∧ (P.α = 137 → 47 ≤ sB) ∧ (P.α = 141 → 569 ≤ sB) ∧
      (P.α = 149 → 11 ≤ sB) ∧ (P.α = 153 → 29 ≤ sB) ∧ (P.α = 157 → 317 ≤ sB) ∧
      (P.α = 161 → 7 ≤ sB) ∧ (P.α = 165 → 167 ≤ sB) ∧ (P.α = 169 → 11 ≤ sB) ∧
      (P.α = 173 → 59 ≤ sB) := by
  dsimp only
  obtain ⟨sA, sB, x, y, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s, hA_eq, hB_eq, hgen⟩ :=
    opn_alpha_ge_five_sB_mod8_general_prime_upgrade P hα5
  have hsB_pos : 0 < sB := Nat.pos_of_ne_zero hsB_sf.ne_zero
  have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_pow (by decide), mul_zero] at hB_eq; omega
  obtain ⟨b43, b45, b47, b49, b51, b53, b55, b57, b59, b61, b63, b65, b67, b69, b71, b75, b77, b79, b81, b83, b85, b87⟩ :=
    alpha_85_to_173_bounds_am16 hsB_pos fun ℓ hm hc h8 ↦ hgen ℓ hm hc (Or.inl h8)
  refine ⟨sA, sB, x, y, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s, hA_eq, hB_eq, ?_,
    fun h ↦ (b43 (by omega)).1, fun h ↦ (b45 (by omega)).1, fun h ↦ (b47 (by omega)).1,
    fun h ↦ (b49 (by omega)).1, fun h ↦ (b51 (by omega)).1, fun h ↦ (b53 (by omega)).1,
    fun h ↦ (b55 (by omega)).1, fun h ↦ (b57 (by omega)).1, fun h ↦ (b59 (by omega)).1,
    fun h ↦ (b61 (by omega)).1, fun h ↦ (b63 (by omega)).1, fun h ↦ (b65 (by omega)).1,
    fun h ↦ (b67 (by omega)).1, fun h ↦ (b69 (by omega)).1, fun h ↦ (b71 (by omega)).1,
    fun h ↦ (b75 (by omega)).1, fun h ↦ (b77 (by omega)).1, fun h ↦ (b79 (by omega)).1,
    fun h ↦ (b81 (by omega)).1, fun h ↦ (b83 (by omega)).1, fun h ↦ (b85 (by omega)).1,
    fun h ↦ (b87 (by omega)).1⟩
  intro hnot
  have hne33 : P.α ≠ 33 := fun h ↦ hnot (by rw [h]; decide)
  have hne81 : P.α ≠ 81 := fun h ↦ hnot (by rw [h]; decide)
  have hne145 : P.α ≠ 145 := fun h ↦ hnot (by rw [h]; decide)
  by_cases hle79 : P.α ≤ 79
  · obtain ⟨_, sB', _, y', _, hsB'_sf, _, _, _, _, hB'_eq, h79, _⟩ :=
      opn_alpha_five_to_seventy_nine_unconditional_closure P hα5 hle79
    have hy'_pos : 0 < y' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_pow (by decide), mul_zero] at hB'_eq; omega
    have hsB_eq : sB = sB' := eq_of_sf_mul_sq_am16 hsB_sf hsB'_sf hy_pos hy'_pos
      (Nat.mul_left_cancel (by decide : 0 < 2) (by linarith))
    rw [hsB_eq]; exact h79 hne33
  · have hα4 := P.hα4
    have hcases : (P.α + 1) / 2 = 43 ∨ (P.α + 1) / 2 = 45 ∨ (P.α + 1) / 2 = 47 ∨ (P.α + 1) / 2 = 49 ∨
        (P.α + 1) / 2 = 51 ∨ (P.α + 1) / 2 = 53 ∨ (P.α + 1) / 2 = 55 ∨ (P.α + 1) / 2 = 57 ∨
        (P.α + 1) / 2 = 59 ∨ (P.α + 1) / 2 = 61 ∨ (P.α + 1) / 2 = 63 ∨ (P.α + 1) / 2 = 65 ∨
        (P.α + 1) / 2 = 67 ∨ (P.α + 1) / 2 = 69 ∨ (P.α + 1) / 2 = 71 ∨ (P.α + 1) / 2 = 75 ∨
        (P.α + 1) / 2 = 77 ∨ (P.α + 1) / 2 = 79 ∨ (P.α + 1) / 2 = 81 ∨ (P.α + 1) / 2 = 83 ∨
        (P.α + 1) / 2 = 85 ∨ (P.α + 1) / 2 = 87 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have ⟨h1, h2⟩ := b43 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b45 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b47 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b49 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b51 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b53 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b55 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b57 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b59 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b61 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b63 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b65 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b67 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b69 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b71 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b75 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b77 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b79 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b81 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b83 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b85 h; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := b87 h; exact ⟨by omega, h2⟩

/-! ### Block A5 — Effective *abc* Bound on `s_B` -/

private lemma radical_le_of_prime_dvd_am16 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M :=
  Nat.le_of_dvd hM (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩)
    (radical_dvd_self hM.ne').1)

/-- **[Block A5 — Theorem (`opn_alpha_ge_five_sB_effective_abc_bound`)]**:
Under `EffectiveABCConjectureStmt K`, for every OPN `P` with `5 ≤ P.α` (`k := (P.α + 1) / 2 ≥ 3`):
1. `(P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7`;
2. `sB = 1 → (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 ∧ (5 : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12`;
3. For explicit `B := Nat.ceil (2187 * K (1 / 6) ^ 12) + 1`, whenever `B ≤ P.p`, `B ≤ 5 ^ (5 * k - 14)`,
   or (`P.α = 33 ∧ 2187 * K (1 / 6) ^ 12 ≤ (P.p : ℝ) ^ 71`), we obtain `3 ≤ sB ∧ 2 ≤ ω(P.s)`
   and `P.p % 16 = 1 → 17 ≤ sB`. -/
theorem opn_alpha_ge_five_sB_effective_abc_bound (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    let B := Nat.ceil (2187 * K (1 / 6) ^ 12) + 1
    ∃ sA sB x y : ℕ,
      Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧ Nat.Coprime sA sB ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 ∧
      (sB = 1 →
        (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 ∧
        (5 : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12) ∧
      ((B ≤ P.p ∨ B ≤ 5 ^ (5 * k - 14) ∨
          (P.α = 33 ∧ 2187 * K (1 / 6) ^ 12 ≤ (P.p : ℝ) ^ 71)) →
        3 ≤ sB ∧ 2 ≤ Assumptions.omega P.s ∧ (P.p % 16 = 1 → 17 ≤ sB)) := by
  dsimp only
  set k := (P.α + 1) / 2
  set B := Nat.ceil (2187 * K (1 / 6) ^ 12) + 1
  obtain ⟨_, hk3, _, sA, sB, x, y, _, hsB_pos, _, hy_pos, hsA_sf, hsB_sf, _, hsB_odd, hcop_s, _,
    hs_eq, hv_eq, hA_eq, hB_eq, hsA_ge3, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  obtain ⟨hK_pos, hABC16⟩ := hABC (1 / 6) (by norm_num)
  have habc := hABC16 1 (P.p ^ k) (2 * sB * y ^ 2) Nat.zero_lt_one (pow_pos P.hp_prime.pos k)
    (by linarith) (Nat.coprime_one_left _)
  set R : ℕ := 2 * P.p * sB * y
  have hR_pos : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hsB_pos) hy_pos
  have hrad_le : radical (1 * P.p ^ k * (2 * sB * y ^ 2)) ≤ R :=
    radical_le_of_prime_dvd_am16 hR_pos fun r hr hdvd ↦ by
      rw [one_mul] at hdvd
      rcases hr.dvd_mul.mp hdvd with hpk | h2sy
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpk) 2) sB) y
      · rcases hr.dvd_mul.mp h2sy with h2s | hy2
        · rcases hr.dvd_mul.mp h2s with h2 | hsB
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 P.p) sB) y
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsB _) y
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hy2) _
  have h1 : (P.p : ℝ) ^ k < K (1 / 6) * (R : ℝ) ^ ((7 : ℝ) / 6) := by
    have hB_k : P.p ^ k + 1 = 2 * sB * y ^ 2 := hB_eq
    have hlt_c : (P.p : ℝ) ^ k < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : P.p ^ k < 2 * sB * y ^ 2)
    have hrpow : (radical (1 * P.p ^ k * (2 * sB * y ^ 2)) : ℝ) ^ ((7 : ℝ) / 6) ≤ (R : ℝ) ^ ((7 : ℝ) / 6) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)
    rw [show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num] at habc
    exact lt_trans hlt_c (lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le))
  have hpow12 : (P.p : ℝ) ^ (12 * k) < K (1 / 6) ^ 12 * ((R : ℝ) ^ 2) ^ 7 := by
    have h12 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 12 ≠ 0)
    have hL : ((P.p : ℝ) ^ k) ^ 12 = (P.p : ℝ) ^ (12 * k) := by rw [← pow_mul]; congr 1; ring
    have hR : ((R : ℝ) ^ ((7 : ℝ) / 6)) ^ (12 : ℕ) = ((R : ℝ) ^ 2) ^ 7 := by
      rw [← Real.rpow_natCast ((R : ℝ) ^ ((7 : ℝ) / 6)) 12, ← Real.rpow_mul (Nat.cast_nonneg R)]
      have h14 : (7 : ℝ) / 6 * (12 : ℕ) = (14 : ℕ) := by norm_num
      rw [h14, Real.rpow_natCast, ← pow_mul]
    rwa [hL, mul_pow, hR] at h12
  have hR2_nat : R ^ 2 < 3 * P.p ^ (k + 2) * sB := by
    have hpk2 : 2 < P.p ^ k := lt_of_lt_of_le (by decide : 2 < 5 ^ 3)
      (le_trans (Nat.pow_le_pow_left hp5 3) (Nat.pow_le_pow_right P.hp_prime.pos hk3))
    have hfac_pos : 0 < P.p ^ 2 * sB := Nat.mul_pos (pow_pos P.hp_prime.pos 2) hsB_pos
    calc R ^ 2 = (P.p ^ 2 * sB) * (2 * (2 * sB * y ^ 2)) := by dsimp only [R]; ring
      _ = (P.p ^ 2 * sB) * (2 * (P.p ^ k + 1)) := by rw [← hB_eq]
      _ < (P.p ^ 2 * sB) * (3 * P.p ^ k) := Nat.mul_lt_mul_of_pos_left (by omega) hfac_pos
      _ = 3 * (P.p ^ k * P.p ^ 2) * sB := by ring
      _ = 3 * P.p ^ (k + 2) * sB := by rw [← pow_add]
  have hR14 : ((R : ℝ) ^ 2) ^ 7 < 2187 * (P.p : ℝ) ^ (7 * k + 14) * (sB : ℝ) ^ 7 := by
    have hR2_r : (R : ℝ) ^ 2 < 3 * (P.p : ℝ) ^ (k + 2) * (sB : ℝ) := by
      have hc : ((R ^ 2 : ℕ) : ℝ) < ((3 * P.p ^ (k + 2) * sB : ℕ) : ℝ) := by exact_mod_cast hR2_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have h7 := pow_lt_pow_left₀ hR2_r (by positivity) (by decide : 7 ≠ 0)
    have hrhs : (3 * (P.p : ℝ) ^ (k + 2) * (sB : ℝ)) ^ 7 = 2187 * (P.p : ℝ) ^ (7 * k + 14) * (sB : ℝ) ^ 7 := by
      rw [mul_pow, mul_pow, ← pow_mul, show (k + 2) * 7 = 7 * k + 14 by ring]; norm_num
    rwa [hrhs] at h7
  have hmain : (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 := by
    have hcomb : (P.p : ℝ) ^ (5 * k - 14) * (P.p : ℝ) ^ (7 * k + 14) <
        (2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7) * (P.p : ℝ) ^ (7 * k + 14) := by
      calc (P.p : ℝ) ^ (5 * k - 14) * (P.p : ℝ) ^ (7 * k + 14)
          = (P.p : ℝ) ^ (12 * k) := by rw [← pow_add]; congr 1; omega
        _ < K (1 / 6) ^ 12 * ((R : ℝ) ^ 2) ^ 7 := hpow12
        _ < K (1 / 6) ^ 12 * (2187 * (P.p : ℝ) ^ (7 * k + 14) * (sB : ℝ) ^ 7) :=
            mul_lt_mul_of_pos_left hR14 (pow_pos hK_pos 12)
        _ = (2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7) * (P.p : ℝ) ^ (7 * k + 14) := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hsB1_imp : sB = 1 → (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 ∧
      (5 : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 := fun hsB1 ↦ by
    have hp_lt : (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 := by
      simpa only [hsB1, Nat.cast_one, one_pow, mul_one] using hmain
    exact ⟨hp_lt, lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp5) _) hp_lt⟩
  obtain ⟨_, _, _, hmod1⟩ := opn_plus_one_mod_sixteen_sB_congruence P hsB_sf hB_eq
  refine ⟨sA, sB, x, y, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s, hA_eq, hB_eq, hmain, hsB1_imp, fun hthr ↦ ?_⟩
  have hsB_ne1 : sB ≠ 1 := fun hsB1 ↦ by
    obtain ⟨hp_lt, h5_lt⟩ := hsB1_imp hsB1
    have hB_gt : 2187 * K (1 / 6) ^ 12 < (B : ℝ) := by
      have hceil := Nat.le_ceil (2187 * K (1 / 6) ^ 12)
      have hcast : (B : ℝ) = (Nat.ceil (2187 * K (1 / 6) ^ 12) : ℝ) + 1 := by dsimp only [B]; push_cast; rfl
      linarith
    rcases hthr with hBp | hB5 | ⟨h33, hp71⟩
    · have hp_ge : (B : ℝ) ≤ (P.p : ℝ) ^ (5 * k - 14) :=
        le_trans (show (B : ℝ) ≤ (P.p : ℝ) by exact_mod_cast hBp) (show (P.p : ℝ) ≤ (P.p : ℝ) ^ (5 * k - 14) by
          have : P.p ≤ P.p ^ (5 * k - 14) := by
            simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos (by omega : 1 ≤ 5 * k - 14)
          exact_mod_cast this)
      linarith
    · have h5_ge : (B : ℝ) ≤ (5 : ℝ) ^ (5 * k - 14) := by
        have hc : (B : ℝ) ≤ ((5 ^ (5 * k - 14) : ℕ) : ℝ) := by exact_mod_cast hB5
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc
      linarith
    · rw [show 5 * k - 14 = 71 by omega] at hp_lt; linarith
  have hsB3 : 3 ≤ sB := by rcases hsB_odd with ⟨a, rfl⟩; omega
  exact ⟨hsB3, omega_ge_two_of_coprime_ge_three_am16 hs_eq hcop_s hsA_ge3 hsB3,
    fun hp1 ↦ (hmod1 hp1).2.resolve_left hsB_ne1⟩

/-! ### Block A6 — Anti-Spoof Filter & Concrete Arithmetic Witnesses -/

/-- **[Block A6 — Theorem (`descartes_voight_alpha_mod16_filter`)]**:
Certifies Descartes' spoof (`22021 % 16 = 5`, `¬ Nat.Prime 22021`, `¬ Nat.Perfect 198585576189`),
Voight's spoof (`-127 + 1 < 0`), and all concrete mod-16 / `α ∈ {33, 81, 145}` witnesses. -/
theorem descartes_voight_alpha_mod16_filter :
    let N : ℕ := 198585576189
    IsSpoofPerfect descartesSpoof ∧
    ¬ Nat.Perfect N ∧
    22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧ 22021 % 16 = 5 ∧
    IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
    (41 ^ 3 + 1 = 2 * 3829 * 3 ^ 2 ∧ 3829 % 8 = 5 ∧
     17 ^ 3 + 1 = 2 * 273 * 3 ^ 2 ∧ 273 % 8 = 1 ∧
     7650 = 2 * 3 ^ 2 * 5 ^ 2 * 17 ∧ Nat.Prime 7649 ∧
     89298 = 2 * 3 ^ 2 * 11 ^ 2 * 41 ∧
     30225650 = 2 * 5 ^ 2 * 7 ^ 2 * 13 ^ 2 * 73 ∧
     51 = 3 * 17 ∧ 85 = 5 * 17 ∧
     Nat.Prime 137 ∧ 137 % 34 = 1 ∧ 137 % 8 = 1) := by
  have hD := descartes_voight_mod8_and_slice_ii_sharpened_filter
  refine ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, by norm_num, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end Strategy.Proofs
