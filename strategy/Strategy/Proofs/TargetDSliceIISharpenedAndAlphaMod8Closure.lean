module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
public import Strategy.Proofs.GlobalHilbertBrauerOPNObstructions
public import Strategy.Proofs.TierCFinalThreeSlicesDawn

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.RealQuadGenusAndImagCoupling
import Strategy.Proofs.RealQuadStormerPellAndRunge
import Strategy.Proofs.TargetDSliceClosureBreakthrough
import Strategy.Proofs.TierCCorridorCrushAndNoOpnReduction

/-!
# Target D — Mod-8 Cyclotomic `[5, 79] \ {33}` Closure, Sharpened `S₂₁ / S₂₂` Slice (ii) Feedback & Slice (i) `k = 1` Kill

This module delivers three mutually reinforcing breakthroughs across `α ≥ 5` and Exact Tier C
(`n ≤ (radical n) ^ 2`, `P.α = 1`):

1. **Block 1 (100% Unconditional Pure-`ℕ` Mod-8 Cyclotomic Kill & `[5, 79] \ {33}` Closure)**:
   - `alt_geom_mod_eight_eq_one`: `((p ^ ℓ + 1) / (p + 1)) % 8 = 1` for `p % 4 = 1`, `ℓ % 4 = 1`, `5 ≤ ℓ`;
   - `no_alt_sigma_eq_ell_sq_of_mod8_ne_one`: `(p ^ ℓ + 1) / (p + 1) ≠ ℓ * w ^ 2` for `ℓ % 8 ≠ 1` (75% of all odd primes);
   - `opn_alpha_ge_five_sB_mod8_upgrade`: upgrades `opn_alpha_ge_five_sB_lower_bound_and_composite_s` from `ℓ % 4 = 3` to `ℓ % 8 ≠ 1`;
   - `opn_alpha_five_to_seventy_nine_unconditional_closure`: unconditionally closes ALL `5 ≤ P.α ≤ 79, P.α ≠ 33` (100% of `[5, 31]` and 18/19 values in `[5, 79]`) with sharp lower bounds on `sB` and `P.α = 33` split.
2. **Block 2 (Sharpened `3 ∤ n` Slice (ii) `S₂₁ / S₂₂` Feedback & `e₀ ∈ {2, 3}, a = 0` Closures)**:
   - `not_three_dvd_sigma_M12_sharpened_S21_S22_feedback`: 100% unconditional `{q₀} ∪ S₂₁`-part cancellation of `M₂₂²` yielding
     `q₀ ^ (2 * a) * (radical (g * s₀ * P.v)) ^ 4 ≤ q₀ ^ (4 * e₀) * K'_{A,1} ^ 2 * K'_{21,=2} ^ 8 * K'_{21,≥3} ^ 7 * K'_{22} ^ 4`;
   - `slice_ii_not3_e0_three_a0_sharpened_m4_closure`: 100% finiteness when `S₂₁^{(=2)} = ∅` (`c = 55 / 54`, zero bound on `K', g, P.s`) and sharpened coupling closure under `MinimalFourTermExceptionStmt`;
   - `slice_ii_not3_e0_two_a0_sharpened_m4_closure`: sharpened `S₂₁ = ∅` and `S₂₁^{(=2)} = ∅` closures at `e₀ = 2, a = 0`.
3. **Block 3 (Slice (i) `P.v = 1, P.s` Prime `k = 1` Kill of `r₀ % 4 = 3` & Anti-Spoof Filter)**:
   - `slice_i_prime_s_k_eq_one_kill_mod4_eq3`: unconditionally pins `(2 * r₁ + 1) ^ 2 = 3 ^ (2 * e₃ + 2)`, forces `(2 * e₃ + 1) % 4 = 1`, and kills `r₁ ∣ P.s ^ 2 + P.s + 1`;
   - `descartes_voight_mod8_and_slice_ii_sharpened_filter`: Descartes/Voight anti-spoof, prime witnesses, and the sharp `r₀ = 5` non-OPN witness.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### Block 1 — 100% Unconditional Pure-`ℕ` Mod-8 Cyclotomic Kill & `[5, 79] \ {33}` Closure -/

private lemma odd_sq_mod_eight_m8 {w : ℕ} (hw : w % 2 = 1) : w ^ 2 % 8 = 1 := by
  have h1 : w = 2 * (w / 2) + 1 := by omega
  have h2 : w ^ 2 = 4 * ((w / 2) * (w / 2 + 1)) + 1 := by
    conv_lhs => rw [h1]
    ring
  rcases (Nat.even_mul_succ_self (w / 2)).two_dvd with ⟨t, ht⟩
  rw [h2, ht]
  omega

private lemma eq_of_sf_mul_sq_m8 {a b x y : ℕ} (ha : Squarefree a) (hb : Squarefree b)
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

private lemma eq_sq_of_even_factorization_m8 {N : ℕ} (hN : 0 < N)
    (hev : ∀ q : ℕ, Even (N.factorization q)) :
    N = (∏ q ∈ N.primeFactors, q ^ (N.factorization q / 2)) ^ 2 := by
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN.ne']
  exact Finset.prod_congr rfl fun q _ ↦ by
    rw [← pow_mul]
    rcases hev q with ⟨u, hu⟩
    congr 1; omega

private lemma prime_dvd_alt_geom_self_m8 {q m r : ℕ} (hm : Odd m) (hr : r.Prime)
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

private lemma two_dvd_sum_even_range_odd_sq_m8 {p : ℕ} (hp : p % 2 = 1) (m : ℕ) :
    2 ∣ ∑ i ∈ Finset.range (2 * m), (p ^ 2) ^ i := by
  induction m with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty, dvd_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    have hpow_odd : ∀ j : ℕ, (p ^ 2) ^ j % 2 = 1 := fun j ↦ by
      rw [← pow_mul, Nat.pow_mod, hp, one_pow]; decide
    have h1 := hpow_odd (2 * m)
    have h2 := hpow_odd (2 * m + 1)
    omega

/-- **[Block 1 — Theorem 1 (Pure-`ℕ` Mod-8 Alternating Geometric Congruence)]**:
For all `p, ℓ : ℕ` with `p % 4 = 1`, `ℓ % 4 = 1`, and `5 ≤ ℓ`,
`((p ^ ℓ + 1) / (p + 1)) % 8 = 1`. -/
theorem alt_geom_mod_eight_eq_one {p ℓ : ℕ} (hp : p % 4 = 1) (hℓ4 : ℓ % 4 = 1) (_hℓ5 : 5 ≤ ℓ) :
    ((p ^ ℓ + 1) / (p + 1)) % 8 = 1 := by
  set m : ℕ := (ℓ - 1) / 4
  have hℓ_eq : ℓ = 4 * m + 1 := by omega
  set S : ℕ := ∑ i ∈ Finset.range (2 * m), (p ^ 2) ^ i
  have hp1 : 1 ≤ p := by omega
  have hmul : (p + 1) * (1 + p * (p - 1) * S) = p ^ ℓ + 1 := by
    apply Int.natCast_inj.mp
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one,
      Nat.cast_add, Nat.cast_pow, Nat.cast_one, hℓ_eq]
    have hS_cast : (S : ℤ) = ∑ i ∈ Finset.range (2 * m), ((p : ℤ) ^ 2) ^ i := by
      dsimp only [S]; push_cast; rfl
    rw [hS_cast]
    have hgeom := geom_sum_mul ((p : ℤ) ^ 2) (2 * m)
    have hpow4 : ((p : ℤ) ^ 2) ^ (2 * m) = (p : ℤ) ^ (4 * m) := by
      rw [← pow_mul]; congr 1; ring
    rw [hpow4] at hgeom
    have h1 : ((p : ℤ) + 1) * (1 + (p : ℤ) * ((p : ℤ) - 1) * ∑ i ∈ Finset.range (2 * m), ((p : ℤ) ^ 2) ^ i) =
        ((p : ℤ) + 1) + (p : ℤ) * ((∑ i ∈ Finset.range (2 * m), ((p : ℤ) ^ 2) ^ i) * ((p : ℤ) ^ 2 - 1)) := by
      ring
    rw [h1, hgeom, pow_succ]
    ring
  have hdiv : (p ^ ℓ + 1) / (p + 1) = 1 + p * (p - 1) * S := by
    rw [← hmul, Nat.mul_div_cancel_left _ (by omega : 0 < p + 1)]
  rw [hdiv]
  have h4 : 4 ∣ p - 1 := by omega
  have h2 : 2 ∣ S := two_dvd_sum_even_range_odd_sq_m8 (by omega) m
  have h8 : 8 ∣ p * (p - 1) * S := by
    rcases h4 with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    exact ⟨p * a * b, by rw [ha, hb]; ring⟩
  rcases h8 with ⟨k, hk⟩
  rw [hk]; omega

/-- **[Block 1 — Theorem 2 (Pure-`ℕ` Mod-8 Cyclotomic Exclusion, 75% of All Odd Primes)]**:
For all `p, ℓ : ℕ` with `p % 4 = 1`, `Odd ℓ`, `3 ≤ ℓ`, and `ℓ % 8 ≠ 1`:
`∀ w : ℕ, (p ^ ℓ + 1) / (p + 1) ≠ ℓ * w ^ 2`. -/
theorem no_alt_sigma_eq_ell_sq_of_mod8_ne_one {p ℓ : ℕ} (hp : p % 4 = 1)
    (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (hℓ8 : ℓ % 8 ≠ 1) :
    ∀ w : ℕ, (p ^ ℓ + 1) / (p + 1) ≠ ℓ * w ^ 2 := by
  intro w hw
  set N : ℕ := (p ^ ℓ + 1) / (p + 1)
  have hN_mul : (p + 1) * N = p ^ ℓ + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hℓ_odd).1
  have hN_mod4 : N % 4 = 1 := by
    have hp8 : p ^ ℓ % 8 = p % 8 := by
      rcases hℓ_odd with ⟨u, hu⟩
      rw [hu, pow_succ', pow_mul, Nat.mul_mod, Nat.pow_mod,
        odd_sq_mod_eight_m8 (by omega), one_pow, Nat.one_mod, mul_one, Nat.mod_mod]
    have h2 : 2 * (((p + 1) / 2) * N) = p ^ ℓ + 1 := by
      rw [← mul_assoc, show 2 * ((p + 1) / 2) = p + 1 by omega, hN_mul]
    have hprod4 : (((p + 1) / 2) * N) % 4 = ((p + 1) / 2) % 4 := by omega
    rw [Nat.mul_mod] at hprod4
    rcases (show ((p + 1) / 2) % 4 = 1 ∨ ((p + 1) / 2) % 4 = 3 by omega) with h | h <;>
      rw [h] at hprod4 <;> omega
  have hw_odd : w % 2 = 1 := by
    have h1 : (ℓ * w ^ 2) % 2 = 1 := by rw [← hw]; omega
    by_contra h
    rw [Nat.mul_mod, Nat.pow_mod, show w % 2 = 0 by omega] at h1
    omega
  have hw2_8 : w ^ 2 % 8 = 1 := odd_sq_mod_eight_m8 hw_odd
  have hw2_4 : w ^ 2 % 4 = 1 := by omega
  have hℓ_mod2 : ℓ % 2 = 1 := Nat.odd_iff.mp hℓ_odd
  by_cases hℓ4 : ℓ % 4 = 3
  · have h4 : N % 4 = 3 := by
      rw [show N = ℓ * w ^ 2 from hw, Nat.mul_mod, hℓ4, hw2_4]
    omega
  · have hℓ4_1 : ℓ % 4 = 1 := by omega
    have hℓ8_5 : ℓ % 8 = 5 := by omega
    have hℓ5 : 5 ≤ ℓ := by omega
    have hN_mod8 : N % 8 = 1 := alt_geom_mod_eight_eq_one hp hℓ4_1 hℓ5
    have h8 : N % 8 = 5 := by
      rw [show N = ℓ * w ^ 2 from hw, Nat.mul_mod, hℓ8_5, hw2_8]
    omega

/-- **[Block 1 — Theorem 3 (`opn_alpha_ge_five_sB_mod8_upgrade`)]**:
Upgrades `opn_alpha_ge_five_sB_lower_bound_and_composite_s`, replacing `ℓ % 4 = 3` by
**`ℓ % 8 ≠ 1`** (covering 75% of all odd primes unconditionally in pure `ℕ`). -/
theorem opn_alpha_ge_five_sB_mod8_upgrade {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    ∃ sA sB x y sBstar z : ℕ,
      Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧ Nat.Coprime sA sB ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      Squarefree sBstar ∧ (P.p ^ k + 1) / (P.p + 1) = sBstar * z ^ 2 ∧ 1 < sBstar ∧
      (P.p % 8 = 5 → 3 ≤ sB ∧ 2 ≤ Assumptions.omega P.s) ∧
      (∀ ℓ ∈ k.primeFactors, (∀ q ∈ k.primeFactors, q ≤ ℓ) →
        (ℓ % 8 ≠ 1 ∨ ¬ ℓ ∣ P.p + 1 ∨ k.factorization ℓ ≠ 1) →
        ∃ r : ℕ, r.Prime ∧ r % (2 * ℓ) = 1 ∧ r ∣ sB ∧ 2 * ℓ + 1 ≤ sB ∧ 2 ≤ Assumptions.omega P.s) := by
  dsimp only
  set k := (P.α + 1) / 2
  obtain ⟨sA, sB, x, y, sBstar, z, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s,
    hA_eq, hB_eq, hsf_star, hstar_eq, hsBstar_gt1, hmod8, hbound_old⟩ :=
    opn_alpha_ge_five_sB_lower_bound_and_composite_s P hα5
  obtain ⟨hk_odd, hk3, _, sA', _, x', _, hsA'_pos, _, hx'_pos, _, hsA'_sf, _, _, _, _, _, _, _,
    hA'_eq, _, _, hsA'_ω, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  have hsB_pos : 0 < sB := Nat.pos_of_ne_zero hsB_sf.ne_zero
  have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_pow (by decide), mul_zero] at hB_eq; omega
  have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_pow (by decide), mul_zero] at hA_eq
    have : 0 < sA' * x' ^ 2 := mul_pos hsA'_pos (pow_pos hx'_pos 2)
    omega
  have hsA_eq : sA = sA' := eq_of_sf_mul_sq_m8 hsA_sf hsA'_sf hx_pos hx'_pos (hA_eq.symm.trans hA'_eq)
  have hsA_ω : 1 ≤ Assumptions.omega sA := hsA_eq ▸ hsA'_ω
  refine ⟨sA, sB, x, y, sBstar, z, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s,
    hA_eq, hB_eq, hsf_star, hstar_eq, hsBstar_gt1, hmod8, ?_⟩
  intro ℓ hℓ_mem hℓ_max hcond
  by_cases hold : ℓ % 4 = 3 ∨ ¬ ℓ ∣ P.p + 1 ∨ k.factorization ℓ ≠ 1
  · exact hbound_old ℓ hℓ_mem hℓ_max hold
  · push Not at hold
    rcases hold with ⟨_, _, ha1⟩
    have hℓ8 : ℓ % 8 ≠ 1 := by
      rcases hcond with h | h | h
      · exact h
      · exact absurd h (by tauto)
      · exact absurd ha1 h
    have hℓ := Nat.prime_of_mem_primeFactors hℓ_mem
    have hℓ_dvd_k := Nat.dvd_of_mem_primeFactors hℓ_mem
    have hℓ_odd : Odd ℓ := (Nat.even_or_odd ℓ).resolve_left fun hev ↦
      (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hℓ_dvd_k))
    have hℓ3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨u, rfl⟩; have := hℓ.two_le; omega
    have hℓ4 : ℓ % 4 = 1 := by rcases hℓ_odd with ⟨u, rfl⟩; omega
    have hℓ5 : 5 ≤ ℓ := by omega
    set N := (P.p ^ ℓ + 1) / (P.p + 1)
    have hN_mul : (P.p + 1) * N = P.p ^ ℓ + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hℓ_odd).1
    have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN_mul; omega
    have hN_mod8 : N % 8 = 1 := alt_geom_mod_eight_eq_one P.hp4 hℓ4 hℓ5
    have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
    have hp3 : 3 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have hex_r : ∃ r : ℕ, r.Prime ∧ r ≠ ℓ ∧ Odd (N.factorization r) := by
      by_contra hno; push Not at hno
      have hℓ_odd_val : Odd (N.factorization ℓ) := by
        by_contra hℓ_ev
        have hall : ∀ r : ℕ, Even (N.factorization r) := fun r ↦
          if hr : r.Prime then
            if hre : r = ℓ then hre ▸ Nat.not_odd_iff_even.mp hℓ_ev else hno r hr hre
          else by rw [Nat.factorization_eq_zero_of_not_prime N hr]; exact ⟨0, rfl⟩
        exact no_sq_alt_sigma_prime_pow_odd P.hp_prime hp3 hℓ_odd hℓ3 _
          (by rw [← hN_mul, ← eq_sq_of_even_factorization_m8 hN_pos hall])
      set T := N / ℓ
      have hNT : ℓ * T = N := Nat.mul_div_cancel' (Nat.dvd_of_factorization_pos (by rcases hℓ_odd_val with ⟨t, ht⟩; omega))
      have hT_pos : 0 < T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hNT; omega
      have hT_ev : ∀ r : ℕ, Even (T.factorization r) := fun r ↦ by
        by_cases hr : r.Prime
        · have hNfac : N.factorization r = ℓ.factorization r + T.factorization r := by
            rw [← hNT, Nat.factorization_mul hℓ.ne_zero hT_pos.ne', add_apply]
          by_cases hre : r = ℓ
          · subst hre; rw [hℓ.factorization_self] at hNfac; rcases hℓ_odd_val with ⟨t, ht⟩; exact ⟨t, by omega⟩
          · rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hre ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hd),
              zero_add] at hNfac
            rw [← hNfac]; exact hno r hr hre
        · rw [Nat.factorization_eq_zero_of_not_prime T hr]; exact ⟨0, rfl⟩
      set wN := ∏ r ∈ T.primeFactors, r ^ (T.factorization r / 2)
      have hN_ell : N = ℓ * wN ^ 2 := by rw [← hNT, eq_sq_of_even_factorization_m8 hT_pos hT_ev]
      exact no_alt_sigma_eq_ell_sq_of_mod8_ne_one P.hp4 hℓ_odd hℓ3 hℓ8 wN hN_ell
    obtain ⟨r, hr, hr_ne, hr_odd_val⟩ := hex_r
    have hr_dvd_N : r ∣ N := Nat.dvd_of_factorization_pos (by rcases hr_odd_val with ⟨t, ht⟩; omega)
    have hr_odd : Odd r := (Nat.even_or_odd r).resolve_left fun hev ↦
      (Nat.not_even_iff_odd.mpr hN_odd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hr_dvd_N))
    have hr_ndvd_p1 : ¬ r ∣ P.p + 1 := fun hrp1 ↦
      hr_ne ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp (prime_dvd_alt_geom_self_m8 hℓ_odd hr hrp1 hr_dvd_N))
    have hr_mod : r % (2 * ℓ) = 1 := by
      let : Fact r.Prime := ⟨hr⟩
      have hr_pℓ : (P.p : ZMod r) ^ ℓ = -1 := eq_neg_of_add_eq_zero_left (by
        have h0 := (ZMod.natCast_eq_zero_iff (P.p ^ ℓ + 1) r).mpr
          (dvd_trans hr_dvd_N ⟨P.p + 1, by rw [mul_comm, hN_mul]⟩)
        push_cast at h0; exact h0)
      have hcop_pr : Nat.Coprime P.p r := P.hp_prime.coprime_iff_not_dvd.mpr fun hpr ↦ by
        rcases (Nat.prime_dvd_prime_iff_eq P.hp_prime hr).mp hpr with rfl
        exact absurd (by rw [← hr_pℓ, ZMod.natCast_self, zero_pow (by omega)] : (0 : ZMod P.p) = -1).symm
          (neg_ne_zero.mpr one_ne_zero)
      set u : (ZMod r)ˣ := ZMod.unitOfCoprime P.p hcop_pr
      have hu_ℓ : u ^ ℓ = -1 := Units.ext (by
        simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_neg, Units.val_one]
        exact hr_pℓ)
      have hord_dvd : orderOf u ∣ 2 * ℓ := orderOf_dvd_of_pow_eq_one (by rw [mul_comm 2 ℓ, pow_mul, hu_ℓ, neg_one_sq])
      have h2ne0 : (2 : ZMod r) ≠ 0 := fun h2 ↦ by
        have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using h2))
        have := hr.two_le; rcases hr_odd with ⟨t, rfl⟩; omega
      have hord_ndvd : ¬ orderOf u ∣ ℓ := fun hd ↦ h2ne0 (by
        have h1 := congrArg Units.val (hu_ℓ.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
        simp only [Units.val_neg, Units.val_one] at h1
        rw [← one_add_one_eq_two]; linear_combination -h1)
      have h2_dvd_ord : 2 ∣ orderOf u := by
        by_contra h2n
        exact hord_ndvd ((Nat.prime_two.coprime_iff_not_dvd.mpr h2n).symm.dvd_of_dvd_mul_left hord_dvd)
      rcases h2_dvd_ord with ⟨d, hd⟩
      have hd_dvd_ℓ : d ∣ ℓ := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp (hd ▸ hord_dvd)
      have hd_eq : d = ℓ := (Nat.dvd_prime hℓ).mp hd_dvd_ℓ |>.resolve_left fun hd1 ↦ by
        have hord2 : orderOf u = 2 := by rw [hd, hd1, mul_one]
        have hp2 : (P.p : ZMod r) ^ 2 = 1 := by
          have h1 := congrArg Units.val (hord2 ▸ pow_orderOf_eq_one u)
          rw [Units.val_pow_eq_pow_val, Units.val_one] at h1
          dsimp only [u] at h1; rwa [ZMod.coe_unitOfCoprime] at h1
        rcases mul_eq_zero.mp (show ((P.p : ZMod r) - 1) * ((P.p : ZMod r) + 1) = 0 by linear_combination hp2) with h1 | h2
        · rw [sub_eq_zero.mp h1, one_pow] at hr_pℓ
          exact h2ne0 (by rw [← one_add_one_eq_two]; linear_combination hr_pℓ)
        · exact hr_ndvd_p1 ((ZMod.natCast_eq_zero_iff (P.p + 1) r).mp (by push_cast; exact h2))
      have hord_eq : orderOf u = 2 * ℓ := by rw [hd, hd_eq]
      rcases (by have := orderOf_dvd_card (x := u); rwa [hord_eq, ZMod.card_units r] at this : 2 * ℓ ∣ r - 1) with ⟨t, ht⟩
      rw [show r = (2 * ℓ) * t + 1 by have := hr.two_le; omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ)]
    have hr_ge : 2 * ℓ + 1 ≤ r := by
      have hdiv := Nat.div_add_mod r (2 * ℓ); rw [hr_mod] at hdiv
      have hq1 : 1 ≤ r / (2 * ℓ) := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero, zero_add] at hdiv; exact hr.ne_one hdiv.symm
      have := Nat.mul_le_mul_left (2 * ℓ) hq1; rw [mul_one] at this; linarith
    rcases hℓ_dvd_k with ⟨m, hm⟩
    have hm_odd : Odd m := (Nat.even_or_odd m).resolve_left fun hev ↦
      (Nat.not_even_iff_odd.mpr hk_odd) (show Even k from hm ▸ hev.mul_left ℓ)
    set C := (P.p ^ k + 1) / (P.p ^ ℓ + 1)
    have hC_mul : (P.p ^ ℓ + 1) * C = P.p ^ k + 1 :=
      Nat.mul_div_cancel' (by rw [hm, pow_mul]; exact (alt_geom_dvd_and_eval hm_odd).1)
    have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hC_mul; omega
    have hr_ndvd_C : ¬ r ∣ C := fun hrC ↦ by
      have := hℓ_max r (Nat.mem_primeFactors.mpr ⟨hr,
        dvd_trans (prime_dvd_alt_geom_self_m8 (q := P.p ^ ℓ) hm_odd hr
          (dvd_trans hr_dvd_N ⟨P.p + 1, by rw [mul_comm, hN_mul]⟩) (by rwa [← pow_mul, ← hm]))
          ⟨ℓ, by rw [hm, mul_comm]⟩, by omega⟩)
      omega
    have hr_dvd_sB : r ∣ sB := by
      have hpk : (P.p ^ k + 1).factorization r = N.factorization r := by
        rw [show P.p ^ k + 1 = (P.p + 1) * N * C by rw [hN_mul, hC_mul],
          Nat.factorization_mul (Nat.mul_pos (by omega) hN_pos).ne' hC_pos.ne', add_apply,
          Nat.factorization_mul (by omega) hN_pos.ne', add_apply,
          Nat.factorization_eq_zero_of_not_dvd hr_ndvd_p1,
          Nat.factorization_eq_zero_of_not_dvd hr_ndvd_C]
        omega
      have hfac : (P.p ^ k + 1).factorization r = sB.factorization r + 2 * y.factorization r := by
        rw [hB_eq, Nat.factorization_mul (Nat.mul_pos (by decide) hsB_pos).ne' (pow_ne_zero 2 hy_pos.ne'),
          add_apply, Nat.factorization_mul (by decide) hsB_pos.ne', add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (fun h2 ↦ by
            have := Nat.le_of_dvd (by decide) h2; have := hr.two_le; rcases hr_odd with ⟨t, rfl⟩; omega),
          zero_add]
      rw [hpk] at hfac
      exact Nat.dvd_of_factorization_pos (by rcases hr_odd_val with ⟨t, ht⟩; omega)
    have hω_s : 2 ≤ Assumptions.omega P.s := by
      have hsB_ω : 1 ≤ Assumptions.omega sB :=
        Finset.card_pos.mpr ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hr_dvd_sB, hsB_pos.ne'⟩⟩
      unfold Assumptions.omega at hsA_ω hsB_ω ⊢
      rw [hs_eq, hcop_s.primeFactors_mul, Finset.card_union_of_disjoint hcop_s.disjoint_primeFactors]
      omega
    exact ⟨r, hr, hr_mod, hr_dvd_sB, le_trans hr_ge (Nat.le_of_dvd hsB_pos hr_dvd_sB), hω_s⟩

private lemma max_pf_of_eq_prime_m8 {k p : ℕ} (hk : k = p) (hp : p.Prime) :
    p ∈ k.primeFactors ∧ ∀ q ∈ k.primeFactors, q ≤ p := by
  rw [hk]
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_refl p, hp.ne_zero⟩,
    fun _ hq ↦ Nat.le_of_dvd hp.pos (Nat.dvd_of_mem_primeFactors hq)⟩

private lemma max_pf_of_eq_prime_pow_m8 {k p a : ℕ} (hk : k = p ^ a) (hp : p.Prime) (ha : 1 ≤ a) :
    p ∈ k.primeFactors ∧ ∀ q ∈ k.primeFactors, q ≤ p := by
  subst hk
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_pow_self p (by omega), pow_ne_zero a hp.ne_zero⟩,
    fun q hq ↦ by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)
      exact ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hqd).le⟩

private lemma max_pf_of_eq_mul_primes_m8 {k p q : ℕ} (hk : k = p * q)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    q ∈ k.primeFactors ∧ ∀ t ∈ k.primeFactors, t ≤ q := by
  subst hk
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q p, mul_ne_zero hp.ne_zero hq.ne_zero⟩,
    fun t ht ↦ by
      have htp := Nat.prime_of_mem_primeFactors ht
      rcases htp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors ht) with h1 | h2
      · exact le_trans ((Nat.prime_dvd_prime_iff_eq htp hp).mp h1).le hpq
      · exact ((Nat.prime_dvd_prime_iff_eq htp hq).mp h2).le⟩

private lemma prime_mod_26_ge_53_m8 {r : ℕ} (hr : r.Prime) (hmod : r % 26 = 1) : 53 ≤ r := by
  have hdiv := Nat.div_add_mod r 26; rw [hmod] at hdiv
  by_contra hlt
  have hq : r / 26 = 0 ∨ r / 26 = 1 := by omega
  rcases hq with h0 | h1
  · exact hr.ne_one (by omega)
  · have : r = 27 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 27) hr

private lemma prime_mod_34_ge_103_m8 {r : ℕ} (hr : r.Prime) (hmod : r % 34 = 1) : 103 ≤ r := by
  have hdiv := Nat.div_add_mod r 34; rw [hmod] at hdiv
  by_contra hlt
  have hq : r / 34 = 0 ∨ r / 34 = 1 ∨ r / 34 = 2 := by omega
  rcases hq with h0 | h1 | h2
  · exact hr.ne_one (by omega)
  · have : r = 35 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 35) hr
  · have : r = 69 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 69) hr

private lemma prime_mod_38_ge_191_m8 {r : ℕ} (hr : r.Prime) (hmod : r % 38 = 1) : 191 ≤ r := by
  have hdiv := Nat.div_add_mod r 38; rw [hmod] at hdiv
  by_contra hlt
  have hq : r / 38 = 0 ∨ r / 38 = 1 ∨ r / 38 = 2 ∨ r / 38 = 3 ∨ r / 38 = 4 := by omega
  rcases hq with h0 | h1 | h2 | h3 | h4
  · exact hr.ne_one (by omega)
  · have : r = 39 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 39) hr
  · have : r = 77 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 77) hr
  · have : r = 115 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 115) hr
  · have : r = 153 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 153) hr

private lemma prime_mod_62_ge_311_m8 {r : ℕ} (hr : r.Prime) (hmod : r % 62 = 1) : 311 ≤ r := by
  have hdiv := Nat.div_add_mod r 62; rw [hmod] at hdiv
  by_contra hlt
  have hq : r / 62 = 0 ∨ r / 62 = 1 ∨ r / 62 = 2 ∨ r / 62 = 3 ∨ r / 62 = 4 := by omega
  rcases hq with h0 | h1 | h2 | h3 | h4
  · exact hr.ne_one (by omega)
  · have : r = 63 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 63) hr
  · have : r = 125 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 125) hr
  · have : r = 187 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 187) hr
  · have : r = 249 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 249) hr

private lemma prime_mod_74_ge_149_m8 {r : ℕ} (hr : r.Prime) (hmod : r % 74 = 1) : 149 ≤ r := by
  have hdiv := Nat.div_add_mod r 74; rw [hmod] at hdiv
  by_contra hlt
  have hq : r / 74 = 0 ∨ r / 74 = 1 := by omega
  rcases hq with h0 | h1
  · exact hr.ne_one (by omega)
  · have : r = 75 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 75) hr

/-- **[Block 1 — Theorem 4 (100% Unconditional Pure-`ℕ` `[5, 79] \ {33}` Closure)]**:
For EVERY OPN `P` with `5 ≤ P.α ≤ 79`, `P.α ≠ 33` (100% of `5 ≤ P.α ≤ 31` and 18/19 values in
`[5, 79]`): `7 ≤ sB ∧ 2 ≤ ω(P.s)`, plus sharp lower bounds at `25, 29, 37, 45, 57, 61, 73, 77`
and the conditional/mod-8 split at `P.α = 33`. -/
theorem opn_alpha_five_to_seventy_nine_unconditional_closure {n : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hα79 : P.α ≤ 79) :
    let k := (P.α + 1) / 2
    ∃ sA sB x y : ℕ,
      Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧ Nat.Coprime sA sB ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      (P.α ≠ 33 → 7 ≤ sB ∧ 2 ≤ Assumptions.omega P.s) ∧
      (P.α = 25 → 53 ≤ sB) ∧
      (P.α = 29 → 11 ≤ sB) ∧
      (P.α = 37 → 191 ≤ sB) ∧
      (P.α = 45 → 47 ≤ sB) ∧
      (P.α = 57 → 59 ≤ sB) ∧
      (P.α = 61 → 311 ≤ sB) ∧
      (P.α = 73 → 149 ≤ sB) ∧
      (P.α = 77 → 53 ≤ sB) ∧
      (P.α = 33 →
        (P.p % 8 = 5 → 3 ≤ sB ∧ 2 ≤ Assumptions.omega P.s) ∧
        (¬ 17 ∣ P.p + 1 → 103 ≤ sB ∧ 2 ≤ Assumptions.omega P.s)) := by
  dsimp only
  set k := (P.α + 1) / 2
  obtain ⟨sA, sB, x, y, _, _, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s,
    hA_eq, hB_eq, _, _, _, hmod8, hbound⟩ := opn_alpha_ge_five_sB_mod8_upgrade P hα5
  have hsB_pos : 0 < sB := Nat.pos_of_ne_zero hsB_sf.ne_zero
  have hof : ∀ ℓ : ℕ, ℓ ∈ k.primeFactors → (∀ q ∈ k.primeFactors, q ≤ ℓ) → ℓ % 8 ≠ 1 →
      ∃ r : ℕ, r.Prime ∧ r % (2 * ℓ) = 1 ∧ r ∣ sB ∧ 2 * ℓ + 1 ≤ sB ∧ 2 ≤ Assumptions.omega P.s :=
    fun ℓ hm hmax h8 ↦ hbound ℓ hm hmax (Or.inl h8)
  have h13 : k = 13 → 53 ≤ sB ∧ 2 ≤ Assumptions.omega P.s := fun hk ↦ by
    have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 13)
    obtain ⟨r, hr, hrm, hrd, _, hω⟩ := hof 13 hm hmax (by decide)
    exact ⟨le_trans (prime_mod_26_ge_53_m8 hr hrm) (Nat.le_of_dvd hsB_pos hrd), hω⟩
  have h15 : k = 15 → 11 ≤ sB ∧ 2 ≤ Assumptions.omega P.s := fun hk ↦ by
    have ⟨hm, hmax⟩ := max_pf_of_eq_mul_primes_m8 (show k = 3 * 5 by omega) (by norm_num) (by norm_num) (by decide)
    obtain ⟨_, _, _, _, hge, hω⟩ := hof 5 hm hmax (by decide)
    exact ⟨hge, hω⟩
  have h19 : k = 19 → 191 ≤ sB ∧ 2 ≤ Assumptions.omega P.s := fun hk ↦ by
    have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 19)
    obtain ⟨r, hr, hrm, hrd, _, hω⟩ := hof 19 hm hmax (by decide)
    exact ⟨le_trans (prime_mod_38_ge_191_m8 hr hrm) (Nat.le_of_dvd hsB_pos hrd), hω⟩
  have h23 : k = 23 → 47 ≤ sB ∧ 2 ≤ Assumptions.omega P.s := fun hk ↦ by
    have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 23)
    obtain ⟨_, _, _, _, hge, hω⟩ := hof 23 hm hmax (by decide)
    exact ⟨hge, hω⟩
  have h29 : k = 29 → 59 ≤ sB ∧ 2 ≤ Assumptions.omega P.s := fun hk ↦ by
    have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 29)
    obtain ⟨_, _, _, _, hge, hω⟩ := hof 29 hm hmax (by decide)
    exact ⟨hge, hω⟩
  have h31 : k = 31 → 311 ≤ sB ∧ 2 ≤ Assumptions.omega P.s := fun hk ↦ by
    have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 31)
    obtain ⟨r, hr, hrm, hrd, _, hω⟩ := hof 31 hm hmax (by decide)
    exact ⟨le_trans (prime_mod_62_ge_311_m8 hr hrm) (Nat.le_of_dvd hsB_pos hrd), hω⟩
  have h37 : k = 37 → 149 ≤ sB ∧ 2 ≤ Assumptions.omega P.s := fun hk ↦ by
    have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 37)
    obtain ⟨r, hr, hrm, hrd, _, hω⟩ := hof 37 hm hmax (by decide)
    exact ⟨le_trans (prime_mod_74_ge_149_m8 hr hrm) (Nat.le_of_dvd hsB_pos hrd), hω⟩
  have h39 : k = 39 → 53 ≤ sB ∧ 2 ≤ Assumptions.omega P.s := fun hk ↦ by
    have ⟨hm, hmax⟩ := max_pf_of_eq_mul_primes_m8 (show k = 3 * 13 by omega) (by norm_num) (by norm_num) (by decide)
    obtain ⟨r, hr, hrm, hrd, _, hω⟩ := hof 13 hm hmax (by decide)
    exact ⟨le_trans (prime_mod_26_ge_53_m8 hr hrm) (Nat.le_of_dvd hsB_pos hrd), hω⟩
  refine ⟨sA, sB, x, y, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s, hA_eq, hB_eq, ?_,
    fun h ↦ (h13 (by omega)).1, fun h ↦ (h15 (by omega)).1, fun h ↦ (h19 (by omega)).1,
    fun h ↦ (h23 (by omega)).1, fun h ↦ (h29 (by omega)).1, fun h ↦ (h31 (by omega)).1,
    fun h ↦ (h37 (by omega)).1, fun h ↦ (h39 (by omega)).1, fun h33 ↦ ⟨hmod8, fun hndvd ↦ ?_⟩⟩
  · intro hne33
    have hα4 := P.hα4
    have hcases :
        k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 19 ∨ k = 21 ∨
        k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 ∨ k = 31 ∨ k = 33 ∨ k = 35 ∨ k = 37 ∨ k = 39 := by omega
    rcases hcases with hk | hk | hk | hk | hk | hk | hk | hk | hk |
        hk | hk | hk | hk | hk | hk | hk | hk | hk
    · have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 3)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 3 hm hmax (by decide); exact ⟨hge, hω⟩
    · have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 5)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 5 hm hmax (by decide); exact ⟨by omega, hω⟩
    · have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 7)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 7 hm hmax (by decide); exact ⟨by omega, hω⟩
    · have ⟨hm, hmax⟩ := max_pf_of_eq_prime_pow_m8 (show k = 3 ^ 2 by omega) (by norm_num) (by decide)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 3 hm hmax (by decide); exact ⟨hge, hω⟩
    · have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 hk (by norm_num : Nat.Prime 11)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 11 hm hmax (by decide); exact ⟨by omega, hω⟩
    · have ⟨h1, h2⟩ := h13 hk; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := h15 hk; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := h19 hk; exact ⟨by omega, h2⟩
    · have ⟨hm, hmax⟩ := max_pf_of_eq_mul_primes_m8 (show k = 3 * 7 by omega) (by norm_num) (by norm_num) (by decide)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 7 hm hmax (by decide); exact ⟨by omega, hω⟩
    · have ⟨h1, h2⟩ := h23 hk; exact ⟨by omega, h2⟩
    · have ⟨hm, hmax⟩ := max_pf_of_eq_prime_pow_m8 (show k = 5 ^ 2 by omega) (by norm_num) (by decide)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 5 hm hmax (by decide); exact ⟨by omega, hω⟩
    · have ⟨hm, hmax⟩ := max_pf_of_eq_prime_pow_m8 (show k = 3 ^ 3 by omega) (by norm_num) (by decide)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 3 hm hmax (by decide); exact ⟨hge, hω⟩
    · have ⟨h1, h2⟩ := h29 hk; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := h31 hk; exact ⟨by omega, h2⟩
    · have ⟨hm, hmax⟩ := max_pf_of_eq_mul_primes_m8 (show k = 3 * 11 by omega) (by norm_num) (by norm_num) (by decide)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 11 hm hmax (by decide); exact ⟨by omega, hω⟩
    · have ⟨hm, hmax⟩ := max_pf_of_eq_mul_primes_m8 (show k = 5 * 7 by omega) (by norm_num) (by norm_num) (by decide)
      obtain ⟨_, _, _, _, hge, hω⟩ := hof 7 hm hmax (by decide); exact ⟨by omega, hω⟩
    · have ⟨h1, h2⟩ := h37 hk; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := h39 hk; exact ⟨by omega, h2⟩
  · have ⟨hm, hmax⟩ := max_pf_of_eq_prime_m8 (show k = 17 by omega) (by norm_num : Nat.Prime 17)
    obtain ⟨r, hr, hrm, hrd, _, hω⟩ := hbound 17 hm hmax (Or.inr (Or.inl hndvd))
    exact ⟨le_trans (prime_mod_34_ge_103_m8 hr hrm) (Nat.le_of_dvd hsB_pos hrd), hω⟩

/-! ### Block 2 — Sharpened `3 ∤ n` Slice (ii) `S₂₁ / S₂₂` Feedback & `e₀ ∈ {2, 3}, a = 0` Closures -/

private theorem m_pos_s2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_eq_alpha_one_s2 {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq; rwa [hα, pow_one] at h

private theorem p_add_one_eq_s2 {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    P.p + 1 = 2 * P.s * P.v ^ 2 := by
  have h1 := P.hsigma_p
  rwa [hα, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h1

private theorem odd_of_dvd_odd_s2 {a b : ℕ} (hb : Odd b) (hd : a ∣ b) : Odd a := by
  rcases hd with ⟨k, rfl⟩; exact (Nat.odd_mul.mp hb).1

private theorem m_odd_s2 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm2 : P.m ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_left (P.m ^ 2) _
  exact odd_of_dvd_odd_s2 hodd (dvd_trans (dvd_pow_self P.m (by decide)) hm2)

private theorem radical_pos_s2 (m : ℕ) : 0 < radical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_s2 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M :=
  Nat.le_of_dvd hM (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩)
    (radical_dvd_self hM.ne').1)

private theorem sigma_one_prime_sq_s2 {r : ℕ} (hr : r.Prime) : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_apply_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_ge_self_s2 {m : ℕ} (hm : 0 < m) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self m hm.ne')

private theorem sigma_one_prod_prime_pow_s2 (S : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ r ∈ S, r.Prime) : σ 1 (∏ r ∈ S, r ^ f r) = ∏ r ∈ S, σ 1 (r ^ f r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rw [sigma_one_apply]; decide
  | @insert a s ha ih =>
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) :=
      Nat.Coprime.prod_right fun r hr ↦
        ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr (fun h ↦ ha (h ▸ hr))).pow _ _
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem no_prime_mod3_eq2_dvd_geom_sq_s2 {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2)
    (r : ℕ) : ¬ (q ∣ r ^ 2 + r + 1) := by
  intro hdvd
  let : Fact q.Prime := ⟨hq⟩
  have hzero : ((r : ZMod q) ^ 2 + (r : ZMod q) + 1) = 0 := by
    have hc : ((r ^ 2 + r + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hc; exact hc
  have hr_ne0 : (r : ZMod q) ≠ 0 := fun h0 ↦ by rw [h0] at hzero; norm_num at hzero
  have hr_ne1 : (r : ZMod q) ≠ 1 := fun h1 ↦ by
    rw [h1] at hzero
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hzero
    have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp h3)
    omega
  have hr3 : (r : ZMod q) ^ 3 = 1 :=
    sub_eq_zero.mp (by linear_combination ((r : ZMod q) - 1) * hzero)
  let u : (ZMod q)ˣ := Units.mk0 (r : ZMod q) hr_ne0
  have hu3 : u ^ 3 = 1 := by ext; simpa [u] using hr3
  have hu_ne1 : u ≠ 1 := fun h1 ↦ hr_ne1 (by have := congrArg Units.val h1; simpa [u] using this)
  have hord3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hu3) with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
    · exact h3
  have h3_dvd : 3 ∣ q - 1 := by
    have hd := orderOf_dvd_card (x := u); rwa [hord3, ZMod.card_units q] at hd
  have := hq.two_le; omega

private theorem prod_prime_pow_dvd_of_dvd_s2 {S : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hpr : ∀ r ∈ S, r.Prime) (hdvd : ∀ r ∈ S, r ^ f r ∣ M) :
    (∏ r ∈ S, r ^ f r) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | @insert a s ha ih =>
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) :=
      Nat.Coprime.prod_right fun r hr ↦
        ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr (fun h ↦ ha (h ▸ hr))).pow _ _
    rw [Finset.prod_insert ha]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hs_pr fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr))

private theorem nonGeneratorExcess_eq_prod_S2_s2 {n q₀ : ℕ} (P : OddPerfectParams n)
    (hq₀ : q₀ ∈ P.m.primeFactors) :
    nonGeneratorExcess P q₀ =
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
  have hm_pos := m_pos_s2 P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have hrad_fact : ∀ r ∈ P.m.primeFactors, (radical P.m).factorization r = 1 := fun r hr ↦ by
    unfold radical
    rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
    have hsum : ∑ s ∈ P.m.primeFactors, s.factorization r =
        ∑ s ∈ P.m.primeFactors, if r = s then 1 else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]; simp only [hr, ↓reduceIte]
  have hK_fact : ∀ r ∈ P.m.primeFactors, K.factorization r = P.m.factorization r - 1 := fun r hr ↦ by
    have hmul : (K * radical P.m).factorization r = K.factorization r + (radical P.m).factorization r := by
      rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
    rw [hKm, hrad_fact r hr] at hmul; omega
  have hK_prod : K = ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1) := by
    have hsub : K.primeFactors ⊆ P.m.primeFactors := fun r hr ↦
      (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
        ⟨Nat.prime_of_mem_primeFactors hr,
          dvd_trans (Nat.dvd_of_mem_primeFactors hr) ⟨radical P.m, hKm.symm⟩⟩
    have h1 := (Nat.prod_factorization_pow_eq_self hK_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at h1; rw [h1]
    have h2 : ∏ r ∈ K.primeFactors, r ^ K.factorization r =
        ∏ r ∈ P.m.primeFactors, r ^ K.factorization r :=
      Finset.prod_subset hsub fun r hr hnot ↦ by
        have h0 : K.factorization r = 0 := by
          by_contra hne
          have hr_pr := Nat.prime_of_mem_primeFactors hr
          exact hnot ((Nat.mem_primeFactors_of_ne_zero hK_pos.ne').mpr
            ⟨hr_pr, (hr_pr.dvd_iff_one_le_factorization hK_pos.ne').mpr (by omega)⟩)
        rw [h0, pow_zero]
    rw [h2]; exact Finset.prod_congr rfl fun r hr ↦ by rw [hK_fact r hr]
  have hK_split : K = q₀ ^ (P.m.factorization q₀ - 1) *
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
    rw [hK_prod, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀]
    congr 1; symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    have hle1 : P.m.factorization r ≤ 1 := by
      by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hr, by omega⟩)
    rw [show P.m.factorization r - 1 = 0 by omega, pow_zero]
  unfold nonGeneratorExcess
  change K / q₀ ^ (P.m.factorization q₀ - 1) = _
  rw [hK_split, Nat.mul_div_cancel_left _ (pow_pos (Nat.prime_of_mem_primeFactors hq₀).pos _)]

private theorem prime_exp_one_mod3_one_imp_three_dvd_n_s2 {n r : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hr : r ∈ P.m.primeFactors) (he1 : P.m.factorization r = 1) (hr1 : r % 3 = 1) : 3 ∣ n := by
  have hm_pos := m_pos_s2 P
  have hr_pr := Nat.prime_of_mem_primeFactors hr
  have h3_dvd_σr : 3 ∣ σ 1 (r ^ 2) := by
    rw [sigma_one_prime_sq_s2 hr_pr]
    refine ⟨3 * (r / 3) ^ 2 + 3 * (r / 3) + 1, ?_⟩
    have hr_eq : r = 3 * (r / 3) + 1 := by omega
    conv_lhs => rw [hr_eq]
    ring
  have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr) 2
  have hcop_r : Nat.Coprime (r ^ 2) (P.m ^ 2 / r ^ 2) := by
    refine (hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left 2
    have hr3 : r ^ 3 ∣ P.m ^ 2 := by
      rw [← Nat.mul_div_cancel' hr2_dvd_m2, show r ^ 3 = r ^ 2 * r by ring]
      exact mul_dvd_mul_left (r ^ 2) hd
    have hv := (hr_pr.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm_pos.ne')).mp hr3
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hv; omega
  have hσr_dvd_2n : σ 1 (r ^ 2) ∣ 2 * n := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    rw [← hσn]; conv_rhs => rw [n_eq_alpha_one_s2 P hα1]
    rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2)]
    refine dvd_mul_of_dvd_right ?_ _
    rw [← Nat.mul_div_cancel' hr2_dvd_m2, isMultiplicative_sigma.map_mul_of_coprime hcop_r]
    exact dvd_mul_right _ _
  exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (dvd_trans h3_dvd_σr hσr_dvd_2n)

private theorem q0_mod3_eq1_of_not3_ge2_s2
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he2 : 2 ≤ P.m.factorization q₀) : q₀ % 3 = 1 := by
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  rcases (show q₀ % 3 = 0 ∨ q₀ % 3 = 1 ∨ q₀ % 3 = 2 by omega) with h0 | h1 | h2
  · exfalso
    have hq3 : q₀ = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_pr).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
    exact h3 (by
      conv_rhs => rw [n_eq_alpha_one_s2 P hα1]
      exact dvd_mul_of_dvd_right (dvd_pow (hq3 ▸ Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _)
  · exact h1
  · exfalso
    have he1 := (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd h2).1
    omega

private theorem rpow_le_to_base_s2 {q M δ : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    (h : q ^ δ ≤ M) : q ≤ M ^ (1 / δ) := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) h (div_nonneg zero_le_one hδ.le)
  rwa [← Real.rpow_mul hq.le, mul_one_div_cancel hδ.ne', Real.rpow_one] at h1

private theorem g_mul_K'_sq_lt_two_q0_sq_s2
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    eulerGeneratorCofactor P q₀ * (nonGeneratorExcess P q₀) ^ 2 < 2 * q₀ ^ 2 := by
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq2 := hq₀_pr.two_le
  have hpinch : (q₀ - 1) * eulerGeneratorCofactor P q₀ * (nonGeneratorExcess P q₀) ^ 2 < q₀ ^ 3 :=
    ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
      (not_lt_of_ge htierC)).2
  refine Nat.lt_of_mul_lt_mul_left (a := q₀ - 1) ?_
  calc (q₀ - 1) * (eulerGeneratorCofactor P q₀ * (nonGeneratorExcess P q₀) ^ 2)
        = (q₀ - 1) * eulerGeneratorCofactor P q₀ * (nonGeneratorExcess P q₀) ^ 2 := by ring
    _ < q₀ ^ 3 := hpinch
    _ = q₀ * q₀ ^ 2 := by ring
    _ ≤ (2 * (q₀ - 1)) * q₀ ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = (q₀ - 1) * (2 * q₀ ^ 2) := by ring

/-- **[Block 2 — Theorem 5 (100% Unconditional Pure-`ℕ` Sharpened `S₂₁ / S₂₂` Feedback)]**:
Cancelling the `{q₀} ∪ S₂₁`-coprime factor `M₂₂²` out of `σ 1 (M₁₂²)` balance yields:
1. `K'_{21,=2} * K'_{21,≥3} * K'_{22} = nonGeneratorExcess P q₀ ∧ K'_{A,1} ∣ K'_{21,=2}`;
2. `q₀ ^ (2 * a) * (radical (g * s₀ * P.v)) ^ 4 ≤ q₀ ^ (4 * e₀) * K'_{A,1} ^ 2 * K'_{21,=2} ^ 8 * K'_{21,≥3} ^ 7 * K'_{22} ^ 4`. -/
theorem not_three_dvd_sigma_M12_sharpened_S21_S22_feedback
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (_hq₀_mod3 : q₀ % 3 = 1) (ha_le1 : ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2)) :
    let e₀ := P.m.factorization q₀
    let a := (P.s * P.v ^ 2).factorization q₀
    let s₀ := P.s / q₀ ^ a
    let g := eulerGeneratorCofactor P q₀
    let S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
    let S₂₁ := S₂.filter (fun r ↦ r % 3 = 1)
    let S₂₂ := S₂.filter (fun r ↦ r % 3 = 2)
    let K'₂₁_eq2 := ∏ r ∈ S₂₁.filter (fun r ↦ P.m.factorization r = 2), r
    let K'₂₁_ge3 := ∏ r ∈ S₂₁.filter (fun r ↦ 3 ≤ P.m.factorization r), r ^ (P.m.factorization r - 1)
    let K'₂₂ := ∏ r ∈ S₂₂, r ^ (P.m.factorization r - 1)
    let K'_A1 := ∏ r ∈ (S₂₁.filter (fun r ↦ P.m.factorization r = 2)).filter
      (fun r ↦ (g * s₀ * P.v ^ 2).factorization r = 1), r
    (K'₂₁_eq2 * K'₂₁_ge3 * K'₂₂ = nonGeneratorExcess P q₀ ∧ K'_A1 ∣ K'₂₁_eq2) ∧
    q₀ ^ (2 * a) * (radical (g * s₀ * P.v)) ^ 4 ≤
      q₀ ^ (4 * e₀) * K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4 := by
  intro e₀ a s₀ g S₂ S₂₁ S₂₂ K'₂₁_eq2 K'₂₁_ge3 K'₂₂ K'_A1
  have hm_pos := m_pos_s2 P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have h3_ndvd_m : ¬ (3 ∣ P.m) := fun h3m ↦ h3 (by
    conv_rhs => rw [n_eq_alpha_one_s2 P hα1]
    exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _)
  -- Step 1: `a ≤ 1`, `P.s = q₀ ^ a * s₀`, `¬ q₀ ∣ s₀`, `¬ q₀ ∣ P.v`.
  have hsv2_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have ha_le : a ≤ 1 := by
    by_contra hgt; exact ha_le1 ((hq₀_pr.pow_dvd_iff_le_factorization hsv2_pos.ne').mpr (by omega))
  have hq₀_ndvd_v : ¬ (q₀ ∣ P.v) := fun hqv ↦
    ha_le1 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqv 2) P.s)
  have hq₀a_dvd_s : q₀ ^ a ∣ P.s := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha0 | ha1
    · rw [ha0, pow_zero]; exact one_dvd _
    · rw [ha1, pow_one]
      have hq_sv2 : q₀ ∣ P.s * P.v ^ 2 :=
        (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mpr (by omega)
      exact (hq₀_pr.dvd_mul.mp hq_sv2).resolve_right fun hv2 ↦ hq₀_ndvd_v (hq₀_pr.dvd_of_dvd_pow hv2)
  have hs_eq : q₀ ^ a * s₀ = P.s := Nat.mul_div_cancel' hq₀a_dvd_s
  have hs₀_pos : 0 < s₀ := Nat.div_pos (Nat.le_of_dvd P.hs_pos hq₀a_dvd_s) (pow_pos hq₀_pr.pos a)
  have hq₀_ndvd_s₀ : ¬ (q₀ ∣ s₀) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha0 | ha1
    · intro hqs
      have hv1 := (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mp
        (dvd_mul_of_dvd_left (by rwa [← hs_eq, ha0, pow_zero, one_mul]) _)
      omega
    · intro hqs
      exact hq₀_pr.not_isUnit (P.hs_squarefree q₀
        (by rw [← hs_eq, ha1, pow_one]; exact mul_dvd_mul_left q₀ hqs))
  -- Step 2: Partition `P.m.primeFactors.erase q₀ = S₁₂ ⊔ (S₂₁_eq2 ⊔ S₂₁_ge3 ⊔ S₂₂)`.
  set S₁₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
  set S₂₁_eq2 := S₂₁.filter (fun r ↦ P.m.factorization r = 2)
  set S₂₁_ge3 := S₂₁.filter (fun r ↦ 3 ≤ P.m.factorization r)
  have hdisj_12_2 : Disjoint S₁₂ S₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_21_22 : Disjoint S₂₁ S₂₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_eq2_ge3 : Disjoint S₂₁_eq2 S₂₁_ge3 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have herase : P.m.primeFactors.erase q₀ = S₁₂ ∪ S₂ := by
    ext r; simp only [Finset.mem_union, S₁₂, S₂, Finset.mem_filter]
    refine ⟨fun hr ↦ ?_, fun h ↦ by rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr⟩
    have hr_m := Finset.mem_of_mem_erase hr
    have hr_pr := Nat.prime_of_mem_primeFactors hr_m
    have he1 : 1 ≤ P.m.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
    by_cases h2 : 2 ≤ P.m.factorization r
    · exact Or.inr ⟨hr, h2⟩
    · have heq1 : P.m.factorization r = 1 := by omega
      have hne0 : r % 3 ≠ 0 := fun h0 ↦ h3_ndvd_m
        (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm ▸ Nat.dvd_of_mem_primeFactors hr_m)
      have hne1 : r % 3 ≠ 1 := fun h1 ↦
        h3 (prime_exp_one_mod3_one_imp_three_dvd_n_s2 hperf P hα1 hr_m heq1 h1)
      exact Or.inl ⟨hr, heq1, by omega⟩
  have hS₂_union : S₂ = S₂₁ ∪ S₂₂ := by
    ext r; simp only [Finset.mem_union, S₂₁, S₂₂, Finset.mem_filter]
    refine ⟨fun hr ↦ ?_, fun h ↦ by rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr⟩
    have hr_m := Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
    have hr_pr := Nat.prime_of_mem_primeFactors hr_m
    have hne0 : r % 3 ≠ 0 := fun h0 ↦ h3_ndvd_m
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm ▸ Nat.dvd_of_mem_primeFactors hr_m)
    by_cases h1 : r % 3 = 1
    · exact Or.inl ⟨hr, h1⟩
    · exact Or.inr ⟨hr, by omega⟩
  have hS₂₁_union : S₂₁ = S₂₁_eq2 ∪ S₂₁_ge3 := by
    ext r; simp only [Finset.mem_union, S₂₁_eq2, S₂₁_ge3, Finset.mem_filter]
    refine ⟨fun hr ↦ ?_, fun h ↦ by rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr⟩
    have h2 : 2 ≤ P.m.factorization r := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    by_cases heq2 : P.m.factorization r = 2
    · exact Or.inl ⟨hr, heq2⟩
    · exact Or.inr ⟨hr, by omega⟩
  -- Conjunct 1: `K'₂₁_eq2 * K'₂₁_ge3 * K'₂₂ = nonGeneratorExcess P q₀` and `K'_A1 ∣ K'₂₁_eq2`.
  have hK'_split : K'₂₁_eq2 * K'₂₁_ge3 * K'₂₂ = nonGeneratorExcess P q₀ := by
    rw [nonGeneratorExcess_eq_prod_S2_s2 P hq₀]
    change K'₂₁_eq2 * K'₂₁_ge3 * K'₂₂ = ∏ r ∈ S₂, r ^ (P.m.factorization r - 1)
    rw [hS₂_union, Finset.prod_union hdisj_21_22, hS₂₁_union, Finset.prod_union hdisj_eq2_ge3]
    congr 2
    exact Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]; exact (pow_one r).symm
  have hKA1_dvd : K'_A1 ∣ K'₂₁_eq2 :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  -- Step 3: Exact balance equation and `M₂ = M₂₁ * M₂₂` split.
  set M₁₂ := ∏ r ∈ S₁₂, r
  set M₂ := ∏ r ∈ S₂, r ^ P.m.factorization r
  set M₂₁ := ∏ r ∈ S₂₁, r ^ P.m.factorization r
  set M₂₂ := ∏ r ∈ S₂₂, r ^ P.m.factorization r
  have hM₂_split : M₂ = M₂₁ * M₂₂ := by
    dsimp only [M₂, M₂₁, M₂₂]; rw [hS₂_union, Finset.prod_union hdisj_21_22]
  have hM₁₂_pos : 0 < M₁₂ := Finset.prod_pos fun r hr ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos
  have hM₂_pos : 0 < M₂ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hM₂₂_pos : 0 < M₂₂ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).pos _
  have hm_eq : P.m = q₀ ^ e₀ * M₁₂ * M₂ := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀,
      herase, Finset.prod_union hdisj_12_2] at hfac
    have h1 : ∏ r ∈ S₁₂, r ^ P.m.factorization r = M₁₂ :=
      Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2.1, pow_one]
    rw [h1, ← mul_assoc] at hfac; exact hfac
  have hcop_q_12 : Nat.Coprime (q₀ ^ e₀) M₁₂ :=
    (Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes hq₀_pr
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))).mpr
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1).symm).pow_left e₀
  have hcop_q_2 : Nat.Coprime (q₀ ^ e₀) M₂ :=
    (Nat.Coprime.prod_right fun r hr ↦ ((Nat.coprime_primes hq₀_pr
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))).mpr
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1).symm).pow_right _).pow_left e₀
  have hcop_12_2 : Nat.Coprime M₁₂ M₂ :=
    Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun t ht ↦
      ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1))).mpr
        (fun h ↦ Finset.disjoint_left.mp hdisj_12_2 hr (h ▸ ht))).pow_right _
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hcof.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  set H := g * s₀ * P.v ^ 2
  have hH_pos : 0 < H := mul_pos (mul_pos hg_pos hs₀_pos) (pow_pos P.hv_pos 2)
  have hbal : q₀ ^ a * (H * σ 1 (M₂ ^ 2)) * σ 1 (M₁₂ ^ 2) = q₀ ^ (2 * e₀) * M₁₂ ^ 2 * M₂ ^ 2 := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have hσm2 : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ (2 * e₀)) * σ 1 (M₁₂ ^ 2) * σ 1 (M₂ ^ 2) := by
      rw [hm_eq, mul_pow,
        isMultiplicative_sigma.map_mul_of_coprime ((hcop_q_2.mul_left hcop_12_2).pow 2 2),
        mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_q_12.pow 2 2),
        ← pow_mul, mul_comm e₀ 2]
    refine Nat.eq_of_mul_eq_mul_left (mul_pos (by decide : 0 < 2) P.hp_prime.pos) ?_
    have hL : 2 * P.p * (q₀ ^ a * (H * σ 1 (M₂ ^ 2)) * σ 1 (M₁₂ ^ 2)) = σ 1 n := by
      conv_rhs =>
        rw [n_eq_alpha_one_s2 P hα1, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
          sigma_one_apply, P.hp_prime.divisors, Finset.sum_pair P.hp_prime.ne_one.symm, add_comm,
          p_add_one_eq_s2 P hα1, hσm2, ← hs_eq, ← hpg]
      dsimp only [H]; ring
    have hR : 2 * P.p * (q₀ ^ (2 * e₀) * M₁₂ ^ 2 * M₂ ^ 2) = 2 * n := by
      conv_rhs => rw [n_eq_alpha_one_s2 P hα1]
      rw [hm_eq]; ring
    rw [hL, hR, hσn]
  have hmain_le : q₀ ^ a * (H * σ 1 (M₂ ^ 2)) ≤ q₀ ^ (2 * e₀) * M₂₁ ^ 2 * M₂₂ ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hM₁₂_pos 2)
    calc q₀ ^ a * (H * σ 1 (M₂ ^ 2)) * M₁₂ ^ 2
          ≤ q₀ ^ a * (H * σ 1 (M₂ ^ 2)) * σ 1 (M₁₂ ^ 2) :=
            Nat.mul_le_mul_left _ (sigma_one_ge_self_s2 (pow_pos hM₁₂_pos 2))
      _ = q₀ ^ (2 * e₀) * M₁₂ ^ 2 * (M₂₁ * M₂₂) ^ 2 := by rw [hbal, hM₂_split]
      _ = q₀ ^ (2 * e₀) * M₂₁ ^ 2 * M₂₂ ^ 2 * M₁₂ ^ 2 := by ring
  -- Step 4: Four-way partition of `(g * s₀ * P.v).primeFactors`.
  have hgsv_pos : 0 < g * s₀ * P.v := mul_pos (mul_pos hg_pos hs₀_pos) P.hv_pos
  have hgsv_sub : (g * s₀ * P.v).primeFactors ⊆ S₁₂ ∪ S₂ := fun r hr ↦ by
    rw [← herase, Finset.mem_erase]
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hr_dvd := Nat.dvd_of_mem_primeFactors hr
    have hr_ne_q₀ : r ≠ q₀ := fun h ↦ by
      subst h
      rcases hr_pr.dvd_mul.mp hr_dvd with hgs | hv
      · rcases hr_pr.dvd_mul.mp hgs with hgd | hsd
        · exact (hq₀_pr.coprime_iff_not_dvd.mp hcof.2.2.2.1.symm) hgd
        · exact hq₀_ndvd_s₀ hsd
      · exact hq₀_ndvd_v hv
    have hr_dvd_m : r ∣ P.m := by
      rcases hr_pr.dvd_mul.mp hr_dvd with hgs | hv
      · rcases hr_pr.dvd_mul.mp hgs with hgd | hsd
        · have hm2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by
            dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
          exact hr_pr.dvd_of_dvd_pow (dvd_trans hgd (dvd_trans hcof.2.2.2.2.2.1 hm2))
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans hsd ⟨q₀ ^ a, by rw [← hs_eq, mul_comm]⟩) P.u) P.v
      · exact dvd_mul_of_dvd_right hv (P.s * P.u)
    exact ⟨hr_ne_q₀, (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hr_pr, hr_dvd_m⟩⟩
  set F₁₂ := (g * s₀ * P.v).primeFactors.filter (· ∈ S₁₂)
  set F₂₁_eq2 := (g * s₀ * P.v).primeFactors.filter (· ∈ S₂₁_eq2)
  set F₂₁_ge3 := (g * s₀ * P.v).primeFactors.filter (· ∈ S₂₁_ge3)
  set F₂₂ := (g * s₀ * P.v).primeFactors.filter (· ∈ S₂₂)
  set R₁₂ := ∏ r ∈ F₁₂, r
  set R₂₁_eq2 := ∏ r ∈ F₂₁_eq2, r
  set R₂₁_ge3 := ∏ r ∈ F₂₁_ge3, r
  set R₂₂ := ∏ r ∈ F₂₂, r
  have hrad_split : radical (g * s₀ * P.v) = R₁₂ * R₂₁_eq2 * R₂₁_ge3 * R₂₂ := by
    have hd1 : Disjoint F₁₂ F₂₁_eq2 := Finset.disjoint_left.mpr fun r h1 h2 ↦
      Finset.disjoint_left.mp hdisj_12_2 (Finset.mem_filter.mp h1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).1).1
    have hd2 : Disjoint (F₁₂ ∪ F₂₁_eq2) F₂₁_ge3 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have hge := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h12 | heq2
      · exact Finset.disjoint_left.mp hdisj_12_2 (Finset.mem_filter.mp h12).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hge).1).1
      · exact Finset.disjoint_left.mp hdisj_eq2_ge3 (Finset.mem_filter.mp heq2).2 hge
    have hd3 : Disjoint (F₁₂ ∪ F₂₁_eq2 ∪ F₂₁_ge3) F₂₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have h22 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | hge
      · rcases Finset.mem_union.mp h1a with h12 | heq2
        · exact Finset.disjoint_left.mp hdisj_12_2 (Finset.mem_filter.mp h12).2 (Finset.mem_filter.mp h22).1
        · exact Finset.disjoint_left.mp hdisj_21_22 (Finset.mem_filter.mp (Finset.mem_filter.mp heq2).2).1 h22
      · exact Finset.disjoint_left.mp hdisj_21_22 (Finset.mem_filter.mp (Finset.mem_filter.mp hge).2).1 h22
    have hunion : (g * s₀ * P.v).primeFactors = F₁₂ ∪ F₂₁_eq2 ∪ F₂₁_ge3 ∪ F₂₂ := by
      ext r; simp only [Finset.mem_union, F₁₂, F₂₁_eq2, F₂₁_ge3, F₂₂, Finset.mem_filter]
      refine ⟨fun hr ↦ ?_, fun h ↦ by rcases h with (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
      rcases Finset.mem_union.mp (hgsv_sub hr) with h12 | h2
      · exact Or.inl (Or.inl (Or.inl ⟨hr, h12⟩))
      · rw [hS₂_union] at h2
        rcases Finset.mem_union.mp h2 with h21 | h22
        · rw [hS₂₁_union] at h21
          rcases Finset.mem_union.mp h21 with heq2 | hge3
          · exact Or.inl (Or.inl (Or.inr ⟨hr, heq2⟩))
          · exact Or.inl (Or.inr ⟨hr, hge3⟩)
        · exact Or.inr ⟨hr, h22⟩
    unfold radical
    rw [hunion, Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1]
  -- Step 5: Four pairwise coprime divisors of `H * σ 1 (M₂ ^ 2)`, including `M₂₂ ^ 2`!
  have hσM₁₂_eq : σ 1 (M₁₂ ^ 2) = ∏ t ∈ S₁₂, (t ^ 2 + t + 1) := by
    rw [show M₁₂ ^ 2 = ∏ t ∈ S₁₂, t ^ 2 from (Finset.prod_pow S₁₂ 2 id).symm,
      sigma_one_prod_prime_pow_s2 S₁₂ (fun _ ↦ 2)
        (fun t ht ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1))]
    exact Finset.prod_congr rfl fun t ht ↦
      sigma_one_prime_sq_s2 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1))
  have hcop_mod3_eq2 : ∀ r : ℕ, r.Prime → r ≠ q₀ → r % 3 = 2 →
      Nat.Coprime r (q₀ ^ a * σ 1 (M₁₂ ^ 2)) := fun r hr hrq hr2 ↦ by
    refine Nat.Coprime.mul_right (((Nat.coprime_primes hr hq₀_pr).mpr hrq).pow_right a) ?_
    rw [hσM₁₂_eq]
    exact Nat.Coprime.prod_right fun t _ ↦
      hr.coprime_iff_not_dvd.mpr (no_prime_mod3_eq2_dvd_geom_sq_s2 hr hr2 t)
  have hR₁₂_sq_dvd : R₁₂ ^ 2 ∣ H * σ 1 (M₂ ^ 2) := by
    have hdiv_lhs : R₁₂ ^ 2 ∣ (H * σ 1 (M₂ ^ 2)) * (q₀ ^ a * σ 1 (M₁₂ ^ 2)) := by
      rw [show (H * σ 1 (M₂ ^ 2)) * (q₀ ^ a * σ 1 (M₁₂ ^ 2)) = q₀ ^ (2 * e₀) * M₁₂ ^ 2 * M₂ ^ 2 by
        rw [← hbal]; ring]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2) 2) _) _
    have hcop : Nat.Coprime (R₁₂ ^ 2) (q₀ ^ a * σ 1 (M₁₂ ^ 2)) :=
      (Nat.Coprime.prod_left fun r hr ↦ by
        have h12 := (Finset.mem_filter.mp hr).2
        exact hcop_mod3_eq2 r
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h12).1))
          (Finset.ne_of_mem_erase (Finset.mem_filter.mp h12).1)
          (Finset.mem_filter.mp h12).2.2).pow_left 2
    exact hcop.dvd_of_dvd_mul_right hdiv_lhs
  have hM₂₂_sq_dvd : M₂₂ ^ 2 ∣ H * σ 1 (M₂ ^ 2) := by
    have hdiv_lhs : M₂₂ ^ 2 ∣ (H * σ 1 (M₂ ^ 2)) * (q₀ ^ a * σ 1 (M₁₂ ^ 2)) := by
      have heq : (H * σ 1 (M₂ ^ 2)) * (q₀ ^ a * σ 1 (M₁₂ ^ 2)) = q₀ ^ (2 * e₀) * M₁₂ ^ 2 * (M₂₁ ^ 2 * M₂₂ ^ 2) := by
        calc (H * σ 1 (M₂ ^ 2)) * (q₀ ^ a * σ 1 (M₁₂ ^ 2))
              = q₀ ^ a * (H * σ 1 (M₂ ^ 2)) * σ 1 (M₁₂ ^ 2) := by ring
          _ = q₀ ^ (2 * e₀) * M₁₂ ^ 2 * M₂ ^ 2 := hbal
          _ = q₀ ^ (2 * e₀) * M₁₂ ^ 2 * (M₂₁ ^ 2 * M₂₂ ^ 2) := by rw [hM₂_split, mul_pow]
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hcop : Nat.Coprime (M₂₂ ^ 2) (q₀ ^ a * σ 1 (M₁₂ ^ 2)) :=
      (Nat.Coprime.prod_left fun r hr ↦ by
        have hr2 := (Finset.mem_filter.mp hr).2
        have hrer := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        exact (hcop_mod3_eq2 r (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hrer))
          (Finset.ne_of_mem_erase hrer) hr2).pow_left _).pow_left 2
    exact hcop.dvd_of_dvd_mul_right hdiv_lhs
  set B₂ := ∏ r ∈ F₂₁_eq2, r ^ (if H.factorization r = 1 then 1 else 2)
  have hB₂_dvd : B₂ ∣ H :=
    prod_prime_pow_dvd_of_dvd_s2
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) fun r hr ↦ by
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      have hr_dvd_H : r ∣ H := dvd_trans (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1) ⟨P.v, by dsimp only [H]; ring⟩
      have hv1 : 1 ≤ H.factorization r := (hr_pr.dvd_iff_one_le_factorization hH_pos.ne').mp hr_dvd_H
      split_ifs with h1
      · rwa [pow_one]
      · exact (hr_pr.pow_dvd_iff_le_factorization hH_pos.ne').mpr (by omega)
  have hR₂₁_ge3_dvd : R₂₁_ge3 ∣ H := by
    have h1 : R₂₁_ge3 = ∏ r ∈ F₂₁_ge3, r ^ 1 := Finset.prod_congr rfl fun _ _ ↦ (pow_one _).symm
    rw [h1]
    exact prod_prime_pow_dvd_of_dvd_s2
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) fun r hr ↦ by
        rw [pow_one]
        exact dvd_trans (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1) ⟨P.v, by dsimp only [H]; ring⟩
  have hcop_R₁₂_M₂₂ : Nat.Coprime (R₁₂ ^ 2) (M₂₂ ^ 2) :=
    ((Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun t ht ↦
      ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1))).mpr
        fun h ↦ Finset.disjoint_left.mp hdisj_12_2 (Finset.mem_filter.mp hr).2 (h ▸ (Finset.mem_filter.mp ht).1)).pow_right _).pow_left 2).pow_right 2
  have hcop_B₂_Rge3 : Nat.Coprime B₂ R₂₁_ge3 :=
    Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun t ht ↦
      ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht).1)).mpr
        fun h ↦ Finset.disjoint_left.mp hdisj_eq2_ge3 (Finset.mem_filter.mp hr).2 (h ▸ (Finset.mem_filter.mp ht).2)).pow_left _
  have hcop_left_right : Nat.Coprime (R₁₂ ^ 2 * M₂₂ ^ 2) (B₂ * R₂₁_ge3) := by
    have h1 : Nat.Coprime (R₁₂ ^ 2) (B₂ * R₂₁_ge3) :=
      ((Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.mul_right
        (Nat.Coprime.prod_right fun t ht ↦
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht).1)).mpr
            fun h ↦ Finset.disjoint_left.mp hdisj_12_2 (Finset.mem_filter.mp hr).2
              (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).1).1)).pow_right _)
        (Nat.Coprime.prod_right fun t ht ↦
          (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht).1)).mpr
            fun h ↦ Finset.disjoint_left.mp hdisj_12_2 (Finset.mem_filter.mp hr).2
              (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).1).1))).pow_left 2)
    have h2 : Nat.Coprime (M₂₂ ^ 2) (B₂ * R₂₁_ge3) :=
      ((Nat.Coprime.prod_left fun r hr ↦ (Nat.Coprime.mul_right
        (Nat.Coprime.prod_right fun t ht ↦
          ((Nat.coprime_primes
            (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1))
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht).1)).mpr
            fun h ↦ Finset.disjoint_left.mp hdisj_21_22 (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).1 (h ▸ hr)).pow_right _)
        (Nat.Coprime.prod_right fun t ht ↦
          (Nat.coprime_primes
            (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1))
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht).1)).mpr
            fun h ↦ Finset.disjoint_left.mp hdisj_21_22 (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).1 (h ▸ hr))).pow_left _).pow_left 2)
    exact h1.mul_left h2
  have hprod4_dvd : (R₁₂ ^ 2 * M₂₂ ^ 2) * (B₂ * R₂₁_ge3) ∣ H * σ 1 (M₂ ^ 2) :=
    hcop_left_right.mul_dvd_of_dvd_of_dvd (hcop_R₁₂_M₂₂.mul_dvd_of_dvd_of_dvd hR₁₂_sq_dvd hM₂₂_sq_dvd)
      (dvd_mul_of_dvd_left (hcop_B₂_Rge3.mul_dvd_of_dvd_of_dvd hB₂_dvd hR₂₁_ge3_dvd) _)
  have hσM₂_pos : 0 < σ 1 (M₂ ^ 2) := lt_of_lt_of_le (pow_pos hM₂_pos 2) (sigma_one_ge_self_s2 (pow_pos hM₂_pos 2))
  have hprod4_le : (R₁₂ ^ 2 * M₂₂ ^ 2) * (B₂ * R₂₁_ge3) ≤ H * σ 1 (M₂ ^ 2) :=
    Nat.le_of_dvd (mul_pos hH_pos hσM₂_pos) hprod4_dvd
  -- Step 6: Cancel `M₂₂ ^ 2`!
  have hcancel : q₀ ^ a * R₁₂ ^ 2 * B₂ * R₂₁_ge3 ≤ q₀ ^ (2 * e₀) * M₂₁ ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hM₂₂_pos 2)
    calc q₀ ^ a * R₁₂ ^ 2 * B₂ * R₂₁_ge3 * M₂₂ ^ 2
          = q₀ ^ a * ((R₁₂ ^ 2 * M₂₂ ^ 2) * (B₂ * R₂₁_ge3)) := by ring
      _ ≤ q₀ ^ a * (H * σ 1 (M₂ ^ 2)) := Nat.mul_le_mul_left _ hprod4_le
      _ ≤ q₀ ^ (2 * e₀) * M₂₁ ^ 2 * M₂₂ ^ 2 := hmain_le
  -- Step 7: Show `B₂ * K'_A1 = R₂₁_eq2 ^ 2`, square, and bound in terms of `K'₂₁_eq2, K'₂₁_ge3, K'₂₂`.
  have hB₂_KA1 : B₂ * K'_A1 = R₂₁_eq2 ^ 2 := by
    have hA1_eq : S₂₁_eq2.filter (fun r ↦ H.factorization r = 1) = F₂₁_eq2.filter (fun r ↦ H.factorization r = 1) := by
      ext r; simp only [F₂₁_eq2, Finset.mem_filter]
      refine ⟨fun ⟨hr2, hv1⟩ ↦ ⟨⟨?_, hr2⟩, hv1⟩, fun ⟨⟨_, hr2⟩, hv1⟩ ↦ ⟨hr2, hv1⟩⟩
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).1).1)
      have hr_dvd_H : r ∣ H := (hr_pr.dvd_iff_one_le_factorization hH_pos.ne').mpr (by omega)
      have hr_dvd_gsv : r ∣ g * s₀ * P.v := by
        rcases hr_pr.dvd_mul.mp hr_dvd_H with hgs | hv2
        · exact dvd_mul_of_dvd_left hgs P.v
        · exact dvd_mul_of_dvd_right (hr_pr.dvd_of_dvd_pow hv2) (g * s₀)
      exact (Nat.mem_primeFactors_of_ne_zero hgsv_pos.ne').mpr ⟨hr_pr, hr_dvd_gsv⟩
    have hKA1_if : K'_A1 = ∏ r ∈ F₂₁_eq2, if H.factorization r = 1 then r else 1 := by
      change (∏ r ∈ S₂₁_eq2.filter (fun r ↦ H.factorization r = 1), r) = _
      rw [hA1_eq, Finset.prod_filter]
    rw [hKA1_if]; dsimp only [B₂, R₂₁_eq2]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun r _ ↦ by split_ifs <;> ring
  have hstep1 : q₀ ^ a * R₁₂ ^ 2 * R₂₁_eq2 ^ 2 * R₂₁_ge3 ≤ q₀ ^ (2 * e₀) * K'_A1 * M₂₁ ^ 2 := by
    calc q₀ ^ a * R₁₂ ^ 2 * R₂₁_eq2 ^ 2 * R₂₁_ge3
          = (q₀ ^ a * R₁₂ ^ 2 * B₂ * R₂₁_ge3) * K'_A1 := by rw [← hB₂_KA1]; ring
      _ ≤ (q₀ ^ (2 * e₀) * M₂₁ ^ 2) * K'_A1 := Nat.mul_le_mul_right K'_A1 hcancel
      _ = q₀ ^ (2 * e₀) * K'_A1 * M₂₁ ^ 2 := by ring
  have hsq := Nat.pow_le_pow_left hstep1 2
  set M₂₁_eq2 := ∏ r ∈ S₂₁_eq2, r ^ P.m.factorization r
  set M₂₁_ge3 := ∏ r ∈ S₂₁_ge3, r ^ P.m.factorization r
  have hM₂₁_split : M₂₁ = M₂₁_eq2 * M₂₁_ge3 := by
    dsimp only [M₂₁, M₂₁_eq2, M₂₁_ge3]; rw [hS₂₁_union, Finset.prod_union hdisj_eq2_ge3]
  have hM₂₁_eq2_val : M₂₁_eq2 = K'₂₁_eq2 ^ 2 := by
    dsimp only [M₂₁_eq2, K'₂₁_eq2]; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  have hM₂₁_ge3_bd : M₂₁_ge3 ^ 4 * R₂₁_ge3 ^ 2 ≤ K'₂₁_ge3 ^ 7 := by
    have hR_le : R₂₁_ge3 ≤ ∏ r ∈ S₂₁_ge3, r :=
      Nat.le_of_dvd (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)).pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2)
    calc M₂₁_ge3 ^ 4 * R₂₁_ge3 ^ 2
          ≤ M₂₁_ge3 ^ 4 * (∏ r ∈ S₂₁_ge3, r) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR_le 2)
      _ = ∏ r ∈ S₂₁_ge3, r ^ (4 * P.m.factorization r + 2) := by
          dsimp only [M₂₁_ge3]; rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm _ 4, ← pow_add]
      _ ≤ ∏ r ∈ S₂₁_ge3, r ^ (7 * (P.m.factorization r - 1)) :=
          Finset.prod_le_prod fun r hr ↦ by
            have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)
            have h3e := (Finset.mem_filter.mp hr).2
            exact Nat.pow_le_pow_right hr_pr.pos (by omega)
      _ = K'₂₁_ge3 ^ 7 := by
          dsimp only [K'₂₁_ge3]; rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm 7]
  have hR₂₂_le : R₂₂ ≤ K'₂₂ := by
    have hK22_pos : 0 < K'₂₂ := Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).pos _
    refine Nat.le_of_dvd hK22_pos (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2)
      (Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_))
    have h2e := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    simpa only [pow_one] using pow_dvd_pow r (by omega : 1 ≤ P.m.factorization r - 1)
  refine ⟨⟨hK'_split, hKA1_dvd⟩, ?_⟩
  calc q₀ ^ (2 * a) * (radical (g * s₀ * P.v)) ^ 4
        = (q₀ ^ a * R₁₂ ^ 2 * R₂₁_eq2 ^ 2 * R₂₁_ge3) ^ 2 * (R₂₁_ge3 ^ 2 * R₂₂ ^ 4) := by
            rw [hrad_split]; ring
    _ ≤ (q₀ ^ (2 * e₀) * K'_A1 * M₂₁ ^ 2) ^ 2 * (R₂₁_ge3 ^ 2 * R₂₂ ^ 4) :=
          Nat.mul_le_mul_right _ hsq
    _ = q₀ ^ (4 * e₀) * K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * (M₂₁_ge3 ^ 4 * R₂₁_ge3 ^ 2) * R₂₂ ^ 4 := by
          rw [hM₂₁_split, hM₂₁_eq2_val]; ring
    _ ≤ q₀ ^ (4 * e₀) * K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hM₂₁_ge3_bd) (Nat.pow_le_pow_left hR₂₂_le 4)

private theorem four_term_slice_ii_not3_sharpened_setup_s2
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he2 : 2 ≤ P.m.factorization q₀)
    {c C : ℝ} (hc : 1 < c) (hC : 0 < C)
    {P_exc : MvPolynomial (Fin 2) ℚ}
    (hM4_bd : ∀ x₀ x₁ x₂ x₃ : ℤ, x₀ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 →
      x₀ + x₁ + x₂ + x₃ = 0 → x₀ + x₁ ≠ 0 → x₀ + x₂ ≠ 0 → x₀ + x₃ ≠ 0 →
      MvPolynomial.aeval (fun i : Fin 2 ↦
        if i = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) P_exc ≠ 0 →
      (max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) : ℝ) ≤
        C * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c)
    (hP_nz : let e₀ := P.m.factorization q₀; let g := eulerGeneratorCofactor P q₀
      MvPolynomial.aeval (fun i : Fin 2 ↦
        if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)
        else (-1 : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)) P_exc ≠ 0) :
    let e₀ := P.m.factorization q₀
    let a := (P.s * P.v ^ 2).factorization q₀
    let s₀ := P.s / q₀ ^ a
    let g := eulerGeneratorCofactor P q₀
    let S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
    let S₂₁ := S₂.filter (fun r ↦ r % 3 = 1)
    let S₂₂ := S₂.filter (fun r ↦ r % 3 = 2)
    let K'₂₁_eq2 := ∏ r ∈ S₂₁.filter (fun r ↦ P.m.factorization r = 2), r
    let K'₂₁_ge3 := ∏ r ∈ S₂₁.filter (fun r ↦ 3 ≤ P.m.factorization r), r ^ (P.m.factorization r - 1)
    let K'₂₂ := ∏ r ∈ S₂₂, r ^ (P.m.factorization r - 1)
    let K'_A1 := ∏ r ∈ (S₂₁.filter (fun r ↦ P.m.factorization r = 2)).filter
      (fun r ↦ (g * s₀ * P.v ^ 2).factorization r = 1), r
    a ≤ 1 ∧ K'₂₁_eq2 * K'₂₁_ge3 * K'₂₂ = nonGeneratorExcess P q₀ ∧
    ((q₀ : ℝ) ^ (8 * e₀ + 4) <
      C ^ 4 * ((q₀ : ℝ) ^ (4 * e₀ + 8 - 2 * a) * (K'_A1 : ℝ) ^ 2 *
        (K'₂₁_eq2 : ℝ) ^ 8 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) ^ c) := by
  intro e₀ a s₀ g S₂ S₂₁ S₂₂ K'₂₁_eq2 K'₂₁_ge3 K'₂₂ K'_A1
  have hm_odd := m_odd_s2 hodd P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd := odd_of_dvd_odd_s2 hm_odd (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_mod3 : q₀ % 3 = 1 :=
    q0_mod3_eq1_of_not3_ge2_s2 hodd hperf h3 htierC P hα1 hq₀ hp_dvd he2
  have hq₀_ge7 : 7 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have ha_le1 : ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) := fun ha2 ↦
    not_lt_of_ge htierC (odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd ha2)
  have hsv2_pos : 0 < P.s * P.v ^ 2 := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have ha_le : a ≤ 1 := by
    by_contra hgt; exact ha_le1 ((hq₀_pr.pow_dvd_iff_le_factorization hsv2_pos.ne').mpr (by omega))
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hcof.1
  have hsum_nat : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hcof.2.2.2.2.2.2.2.2.2.1
  have hgq_ge1 : 1 ≤ g * (q₀ - 1) := mul_pos hg_pos (by omega)
  set x₀ : ℤ := ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℤ)
  set x₁ : ℤ := ((g * (q₀ - 1) : ℕ) : ℤ)
  set x₂ : ℤ := -1
  set x₃ : ℤ := -((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℤ)
  have hx₀_ne : x₀ ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero _ hq₀_pr.ne_zero)
  have hx₁_ne : x₁ ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hx₂_ne : x₂ ≠ 0 := by decide
  have hx₃_ne : x₃ ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hg_pos.ne') (by omega))
      P.hs_pos.ne') (pow_ne_zero 2 P.hv_pos.ne')))
  have hgcd1 : Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 := by
    have : x₂.natAbs = 1 := rfl
    rw [this, Nat.gcd_one_left, Nat.gcd_one_right, Nat.gcd_one_right]
  have hsum_z : x₀ + x₁ + x₂ + x₃ = 0 := by
    have hz : ((g * (q₀ - 1) - 1 : ℕ) : ℤ) + ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℤ) =
        ((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℤ) := by exact_mod_cast hsum_nat
    rw [Nat.cast_sub hgq_ge1, Nat.cast_one] at hz; dsimp only [x₀, x₁, x₂, x₃]; linarith
  have hx01 : x₀ + x₁ ≠ 0 := by
    have h0 : (0 : ℤ) < x₀ := Int.natCast_pos.mpr (pow_pos hq₀_pr.pos _)
    have h1 : (0 : ℤ) < x₁ := Int.natCast_pos.mpr (by omega); linarith
  have hx02 : x₀ + x₂ ≠ 0 := by
    have h2 : (2 : ℤ) ≤ x₀ := by
      have : 2 ≤ q₀ ^ (2 * e₀ + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) q₀)
      dsimp only [x₀]; exact_mod_cast this
    dsimp only [x₂]; linarith
  have hx03 : x₀ + x₃ ≠ 0 := by
    have h12 : (2 : ℤ) ≤ x₁ := by
      have : 2 ≤ g * (q₀ - 1) := (by decide : 2 ≤ 1 * 6).trans (Nat.mul_le_mul hg_pos (by omega))
      dsimp only [x₁]; exact_mod_cast this
    dsimp only [x₂] at hsum_z; linarith
  have haeval_eq :
      (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) =
      (fun i : Fin 2 ↦
        if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)
        else (-1 : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)) := by
    funext i; dsimp only [x₀, x₁, x₂]; split_ifs <;> push_cast <;> rfl
  have hbd := hM4_bd x₀ x₁ x₂ x₃ hx₀_ne hx₁_ne hx₂_ne hx₃_ne hgcd1 hsum_z hx01 hx02 hx03
    (haeval_eq ▸ hP_nz)
  have hq₀a_dvd_s : q₀ ^ a ∣ P.s := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha0 | ha1
    · rw [ha0, pow_zero]; exact one_dvd _
    · rw [ha1, pow_one]
      have hq_sv2 : q₀ ∣ P.s * P.v ^ 2 :=
        (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mpr (by omega)
      exact (hq₀_pr.dvd_mul.mp hq_sv2).resolve_right fun hv2 ↦
        ha_le1 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hq₀_pr.dvd_of_dvd_pow hv2) 2) P.s)
  have hs_eq : q₀ ^ a * s₀ = P.s := Nat.mul_div_cancel' hq₀a_dvd_s
  have hs₀_pos : 0 < s₀ := Nat.div_pos (Nat.le_of_dvd P.hs_pos hq₀a_dvd_s) (pow_pos hq₀_pr.pos a)
  have h2_dvd_q1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hrad_le : radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) ≤
      q₀ * (q₀ - 1) * radical (g * s₀ * P.v) := by
    refine radical_le_of_prime_dvd_s2
      (mul_pos (mul_pos hq₀_pr.pos (by omega)) (radical_pos_s2 _)) fun r hr hd ↦ ?_
    have hgsv_pos : 0 < g * s₀ * P.v := mul_pos (mul_pos hg_pos hs₀_pos) P.hv_pos
    have hrad_of : ∀ x, r ∣ x → x ∣ g * s₀ * P.v → r ∣ radical (g * s₀ * P.v) := fun x hrx hxm ↦
      Finset.dvd_prod_of_mem id ((Nat.mem_primeFactors_of_ne_zero hgsv_pos.ne').mpr ⟨hr, dvd_trans hrx hxm⟩)
    have hnat : x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs =
        q₀ ^ (2 * e₀ + 1) * (g * (q₀ - 1)) * 1 * (2 * g * (q₀ - 1) * (q₀ ^ a * s₀) * P.v ^ 2) := by
      dsimp only [x₀, x₁, x₂, x₃]
      simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_one, hs_eq]
    rw [hnat, mul_one] at hd
    rcases hr.dvd_mul.mp hd with h1 | h3'
    · rcases hr.dvd_mul.mp h1 with hq | hgq1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hq) _) _
      · rcases hr.dvd_mul.mp hgq1 with hgd | hq1d
        · exact dvd_mul_of_dvd_right (hrad_of g hgd ⟨s₀ * P.v, by ring⟩) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1d _) _
    · rcases hr.dvd_mul.mp h3' with h4 | hv2
      · rcases hr.dvd_mul.mp h4 with h5 | hqs
        · rcases hr.dvd_mul.mp h5 with h6 | hq1d
          · rcases hr.dvd_mul.mp h6 with h2d | hgd
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h2d h2_dvd_q1) _) _
            · exact dvd_mul_of_dvd_right (hrad_of g hgd ⟨s₀ * P.v, by ring⟩) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1d _) _
        · rcases hr.dvd_mul.mp hqs with hqa | hs₀d
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hqa) _) _
          · exact dvd_mul_of_dvd_right (hrad_of s₀ hs₀d ⟨g * P.v, by ring⟩) _
      · exact dvd_mul_of_dvd_right (hrad_of P.v (hr.dvd_of_dvd_pow hv2) ⟨g * s₀, by ring⟩) _
  obtain ⟨⟨hK'_split, _⟩, hfb⟩ :=
    not_three_dvd_sigma_M12_sharpened_S21_S22_feedback hodd hperf h3 P hα1 hq₀ hp_dvd hq₀_mod3 ha_le1
  have hrad4_lt : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs)) ^ 4 <
      q₀ ^ (4 * e₀ + 8 - 2 * a) * K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q₀ ^ (2 * a)) ?_
    calc q₀ ^ (2 * a) * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs)) ^ 4
          ≤ q₀ ^ (2 * a) * (q₀ * (q₀ - 1) * radical (g * s₀ * P.v)) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_le 4)
      _ = q₀ ^ 4 * (q₀ - 1) ^ 4 * (q₀ ^ (2 * a) * (radical (g * s₀ * P.v)) ^ 4) := by ring
      _ < q₀ ^ 4 * q₀ ^ 4 * (q₀ ^ (4 * e₀) * K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4) :=
          Nat.mul_lt_mul_of_lt_of_le'
            (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) (pow_pos hq₀_pr.pos 4))
            hfb (mul_pos (pow_pos hq₀_pr.pos _) (pow_pos (radical_pos_s2 _) 4))
      _ = q₀ ^ (2 * a) * (q₀ ^ (4 * e₀ + 8 - 2 * a) * K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4) := by
          have hexp : q₀ ^ 4 * q₀ ^ 4 * q₀ ^ (4 * e₀) = q₀ ^ (2 * a) * q₀ ^ (4 * e₀ + 8 - 2 * a) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          calc q₀ ^ 4 * q₀ ^ 4 * (q₀ ^ (4 * e₀) * K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4)
                = (q₀ ^ 4 * q₀ ^ 4 * q₀ ^ (4 * e₀)) * (K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4) := by ring
            _ = (q₀ ^ (2 * a) * q₀ ^ (4 * e₀ + 8 - 2 * a)) * (K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4) := by rw [hexp]
            _ = q₀ ^ (2 * a) * (q₀ ^ (4 * e₀ + 8 - 2 * a) * K'_A1 ^ 2 * K'₂₁_eq2 ^ 8 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4) := by ring
  have hx0_le : (q₀ : ℝ) ^ (2 * e₀ + 1) ≤
      C * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c := by
    have hnat : q₀ ^ (2 * e₀ + 1) ≤ max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) := by
      have : x₀.natAbs = q₀ ^ (2 * e₀ + 1) := by dsimp only [x₀]; exact Int.natAbs_natCast _
      rw [← this]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    exact le_trans (by exact_mod_cast hnat) hbd
  have h4 := pow_le_pow_left₀ (by positivity) hx0_le 4
  have hrad_r : ((radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c) ^ 4 <
      ((q₀ : ℝ) ^ (4 * e₀ + 8 - 2 * a) * (K'_A1 : ℝ) ^ 2 *
        (K'₂₁_eq2 : ℝ) ^ 8 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) ^ c := by
    have hr4 : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ 4 <
        (q₀ : ℝ) ^ (4 * e₀ + 8 - 2 * a) * (K'_A1 : ℝ) ^ 2 *
          (K'₂₁_eq2 : ℝ) ^ 8 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4 := by exact_mod_cast hrad4_lt
    calc ((radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c) ^ 4
          = ((radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ 4) ^ c := by
              rw [← Real.rpow_natCast (_ ^ c) 4, ← Real.rpow_mul (Nat.cast_nonneg _),
                ← Real.rpow_natCast (radical _ : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
              congr 1; ring
      _ < _ := Real.rpow_lt_rpow (by positivity) hr4 (by linarith)
  refine ⟨ha_le, hK'_split, ?_⟩
  calc (q₀ : ℝ) ^ (8 * e₀ + 4)
        = ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 4 := by rw [← pow_mul, show (2 * e₀ + 1) * 4 = 8 * e₀ + 4 by ring]
    _ ≤ (C * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c) ^ 4 := h4
    _ = C ^ 4 * ((radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c) ^ 4 := mul_pow _ _ 4
    _ < _ := mul_lt_mul_of_pos_left hrad_r (pow_pos hC 4)

/-- **[Block 2 — Theorem 6 (`e₀ = 3, a = 0` Sharpened `MinimalFourTermException` Closure)]**:
Off the plane curve `P_exc(g(q₀-1)/q₀⁷, -1/q₀⁷) = 0`:
1. **100% FINITE whenever `S₂₁^{(=2)} = ∅`** (`c = 55 / 54`, ZERO bound on `K', g, P.s`!);
2. For every `δ > 0`, FINITE whenever `(K'_{A,1} : ℝ) ^ 2 * (q₀ : ℝ) ^ δ ≤ (g : ℝ) ^ 4 * (K'_{21,≥3} : ℝ) * (K'_{22} : ℝ) ^ 4`. -/
theorem slice_ii_not3_e0_three_a0_sharpened_m4_closure
    (hM4 : MinimalFourTermExceptionStmt) :
    (∃ (P_exc : MvPolynomial (Fin 2) ℚ) (B : ℕ), P_exc ≠ 0 ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 3 → P.p ∣ σ 1 (q₀ ^ 6) → ¬ (q₀ ∣ P.s * P.v ^ 2) →
          let g := eulerGeneratorCofactor P q₀
          let S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
          let S₂₁ := S₂.filter (fun r ↦ r % 3 = 1)
          S₂₁.filter (fun r ↦ P.m.factorization r = 2) = ∅ →
          MvPolynomial.aeval (fun i : Fin 2 ↦
            if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ 7
            else (-1 : ℚ) / (q₀ : ℚ) ^ 7) P_exc ≠ 0 →
          n ≤ B) ∧
    (∀ δ : ℝ, 0 < δ → ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (B : ℕ), P_exc ≠ 0 ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 3 → P.p ∣ σ 1 (q₀ ^ 6) → ¬ (q₀ ∣ P.s * P.v ^ 2) →
          let g := eulerGeneratorCofactor P q₀
          let S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
          let S₂₁ := S₂.filter (fun r ↦ r % 3 = 1)
          let S₂₂ := S₂.filter (fun r ↦ r % 3 = 2)
          let K'₂₁_ge3 := ∏ r ∈ S₂₁.filter (fun r ↦ 3 ≤ P.m.factorization r), r ^ (P.m.factorization r - 1)
          let K'₂₂ := ∏ r ∈ S₂₂, r ^ (P.m.factorization r - 1)
          let K'_A1 := ∏ r ∈ (S₂₁.filter (fun r ↦ P.m.factorization r = 2)).filter
            (fun r ↦ (g * P.s * P.v ^ 2).factorization r = 1), r
          MvPolynomial.aeval (fun i : Fin 2 ↦
            if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ 7
            else (-1 : ℚ) / (q₀ : ℚ) ^ 7) P_exc ≠ 0 →
          (K'_A1 : ℝ) ^ 2 * (q₀ : ℝ) ^ δ ≤ (g : ℝ) ^ 4 * (K'₂₁_ge3 : ℝ) * (K'₂₂ : ℝ) ^ 4 →
          n ≤ B) := by
  constructor
  · -- Part 1: `S₂₁^{(=2)} = ∅`, `c = 55 / 54`
    obtain ⟨P_exc, C, hP_ne, hC, hbd⟩ := hM4 (55 / 54 : ℝ) (by norm_num)
    set Q₀ : ℕ := max (Nat.floor ((144 * C ^ 4) ^ 2)) 1
    set R : ℕ := 9 * Q₀ ^ (2 * 3 + 4)
    refine ⟨P_exc, (R ^ R) ^ 2, hP_ne,
      fun n q₀ hodd hperf h3 htierC P hα1 hq₀ he3 hp_dvd ha0 hS21_eq2 hP_nz ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he3]
    obtain ⟨_, hK'_split, hcore⟩ :=
      four_term_slice_ii_not3_sharpened_setup_s2 hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
        (by norm_num : (1 : ℝ) < 55 / 54) hC hbd (by simpa only [he3] using hP_nz)
    have ha_eq0 : (P.s * P.v ^ 2).factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd ha0
    rw [he3, ha_eq0] at hcore
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    set S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
    set S₂₁ := S₂.filter (fun r ↦ r % 3 = 1)
    set S₂₂ := S₂.filter (fun r ↦ r % 3 = 2)
    set K'₂₁_ge3 := ∏ r ∈ S₂₁.filter (fun r ↦ 3 ≤ P.m.factorization r), r ^ (P.m.factorization r - 1)
    set K'₂₂ := ∏ r ∈ S₂₂, r ^ (P.m.factorization r - 1)
    have hKA1_one : (∏ r ∈ (S₂₁.filter (fun r ↦ P.m.factorization r = 2)).filter
        (fun r ↦ (eulerGeneratorCofactor P q₀ * (P.s / q₀ ^ 0) * P.v ^ 2).factorization r = 1), r) = 1 := by
      rw [hS21_eq2, Finset.filter_empty, Finset.prod_empty]
    have hK21_one : (∏ r ∈ S₂₁.filter (fun r ↦ P.m.factorization r = 2), r) = 1 := by
      rw [hS21_eq2, Finset.prod_empty]
    have hK'_eq : K'₂₁_ge3 * K'₂₂ = nonGeneratorExcess P q₀ := by
      have h1 : (∏ r ∈ S₂₁.filter (fun r ↦ P.m.factorization r = 2), r) * K'₂₁_ge3 * K'₂₂ =
          nonGeneratorExcess P q₀ := hK'_split
      rwa [hK21_one, one_mul] at h1
    have hK22_pos : 1 ≤ K'₂₂ := Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).pos _
    have hK7_le : K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4 ≤ (nonGeneratorExcess P q₀) ^ 7 := by
      rw [← hK'_eq, mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK22_pos (by decide))
    have hg_pos := (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd').1
    have hK2_lt : (nonGeneratorExcess P q₀) ^ 2 < 2 * q₀ ^ 2 :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hg_pos)
        (g_mul_K'_sq_lt_two_q0_sq_s2 hodd hperf htierC P hα1 hq₀ hp_dvd')
    have hK7_lt : (nonGeneratorExcess P q₀) ^ 7 < 12 * q₀ ^ 7 := by
      refine lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) ?_
      calc ((nonGeneratorExcess P q₀) ^ 7) ^ 2
            = ((nonGeneratorExcess P q₀) ^ 2) ^ 7 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 * q₀ ^ 2) ^ 7 := Nat.pow_lt_pow_left hK2_lt (by decide)
        _ = 128 * q₀ ^ 14 := by rw [mul_pow, ← pow_mul]; norm_num
        _ < 144 * q₀ ^ 14 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hq₀_pr.pos 14)
        _ = (12 * q₀ ^ 7) ^ 2 := by ring
    have hin_lt : (q₀ : ℝ) ^ 20 * ((1 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 8 *
        (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4 < 12 * (q₀ : ℝ) ^ 27 := by
      have hnat : q₀ ^ 20 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4 < 12 * q₀ ^ 27 := by
        calc q₀ ^ 20 * K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4
              = q₀ ^ 20 * (K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4) := by ring
          _ ≤ q₀ ^ 20 * (nonGeneratorExcess P q₀) ^ 7 := Nat.mul_le_mul_left _ hK7_le
          _ < q₀ ^ 20 * (12 * q₀ ^ 7) := Nat.mul_lt_mul_of_pos_left hK7_lt (pow_pos hq₀_pr.pos 20)
          _ = 12 * q₀ ^ 27 := by ring
      have hr : (q₀ : ℝ) ^ 20 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4 < 12 * (q₀ : ℝ) ^ 27 := by
        exact_mod_cast hnat
      simpa only [Nat.cast_one, one_pow, mul_one] using hr
    have hcore' : (q₀ : ℝ) ^ 28 < C ^ 4 * (12 * (q₀ : ℝ) ^ 27) ^ (55 / 54 : ℝ) := by
      have h1 : (q₀ : ℝ) ^ 28 < C ^ 4 * ((q₀ : ℝ) ^ 20 * ((1 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 8 *
          (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) ^ (55 / 54 : ℝ) := by
        simpa only [show 8 * 3 + 4 = 28 by decide, show 4 * 3 + 8 - 2 * 0 = 20 by decide,
          hKA1_one, hK21_one] using hcore
      exact lt_trans h1 (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (by positivity) hin_lt (by norm_num)) (pow_pos hC 4))
    have h12 : (12 : ℝ) ^ (55 / 54 : ℝ) ≤ 144 := by
      calc (12 : ℝ) ^ (55 / 54 : ℝ) ≤ (12 : ℝ) ^ ((2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 144 := by rw [Real.rpow_natCast]; norm_num
    have hq_half : (q₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ 144 * C ^ 4 := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((55 : ℝ) / 2))
      have hL : (q₀ : ℝ) ^ ((1 : ℝ) / 2) * (q₀ : ℝ) ^ ((55 : ℝ) / 2) = (q₀ : ℝ) ^ 28 := by
        rw [← Real.rpow_add hq_pos, show (1 : ℝ) / 2 + 55 / 2 = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hR : C ^ 4 * (12 * (q₀ : ℝ) ^ 27) ^ (55 / 54 : ℝ) ≤
          144 * C ^ 4 * (q₀ : ℝ) ^ ((55 : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (q₀ : ℝ) 27,
          ← Real.rpow_mul hq_pos.le, show ((27 : ℕ) : ℝ) * (55 / 54 : ℝ) = (55 : ℝ) / 2 by norm_num]
        have hmul := mul_le_mul_of_nonneg_right h12
          (mul_nonneg (pow_nonneg hC.le 4) (Real.rpow_nonneg hq_pos.le ((55 : ℝ) / 2)))
        linarith
      rw [hL]; exact hcore'.le.trans hR
    have hq_le : (q₀ : ℝ) ≤ (144 * C ^ 4) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hq_half 2
      rwa [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hq_pos.le,
        show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd'
      (le_trans (Nat.le_floor hq_le) (le_max_left _ _)) he3.le
  · -- Part 2: `K'_{A,1}^2 * q₀^δ ≤ g^4 * K'_{21,≥3} * K'_{22}^4`
    intro δ hδ
    set δ₁ : ℝ := min δ 1
    have hδ₁ : 0 < δ₁ := lt_min hδ zero_lt_one
    set c : ℝ := 1 + δ₁ / 56
    obtain ⟨P_exc, C, hP_ne, hC, hbd⟩ := hM4 c (by dsimp only [c]; linarith)
    set Q₀ : ℕ := max (Nat.floor ((256 * C ^ 4) ^ (2 / δ₁))) 1
    set R : ℕ := 9 * Q₀ ^ (2 * 3 + 4)
    refine ⟨P_exc, (R ^ R) ^ 2, hP_ne,
      fun n q₀ hodd hperf h3 htierC P hα1 hq₀ he3 hp_dvd ha0 hP_nz hcond ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he3]
    obtain ⟨_, hK'_split, hcore⟩ :=
      four_term_slice_ii_not3_sharpened_setup_s2 hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
        (by dsimp only [c]; linarith) hC hbd (by simpa only [he3] using hP_nz)
    have ha_eq0 : (P.s * P.v ^ 2).factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd ha0
    rw [he3, ha_eq0] at hcore
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_le
    set g := eulerGeneratorCofactor P q₀
    set S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
    set S₂₁ := S₂.filter (fun r ↦ r % 3 = 1)
    set S₂₂ := S₂.filter (fun r ↦ r % 3 = 2)
    set K'₂₁_eq2 := ∏ r ∈ S₂₁.filter (fun r ↦ P.m.factorization r = 2), r
    set K'₂₁_ge3 := ∏ r ∈ S₂₁.filter (fun r ↦ 3 ≤ P.m.factorization r), r ^ (P.m.factorization r - 1)
    set K'₂₂ := ∏ r ∈ S₂₂, r ^ (P.m.factorization r - 1)
    set K'_A1 := ∏ r ∈ (S₂₁.filter (fun r ↦ P.m.factorization r = 2)).filter
      (fun r ↦ (g * P.s * P.v ^ 2).factorization r = 1), r
    have hdiv0 : P.s / q₀ ^ 0 = P.s := by rw [pow_zero, Nat.div_one]
    have hcore' : (q₀ : ℝ) ^ 28 < C ^ 4 * ((q₀ : ℝ) ^ 20 * (K'_A1 : ℝ) ^ 2 *
        (K'₂₁_eq2 : ℝ) ^ 8 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) ^ c := by
      simpa only [show 8 * 3 + 4 = 28 by decide, show 4 * 3 + 8 - 2 * 0 = 20 by decide, hdiv0] using hcore
    have hgK2 : (g : ℝ) * (nonGeneratorExcess P q₀ : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ 2 := by
      exact_mod_cast g_mul_K'_sq_lt_two_q0_sq_s2 hodd hperf htierC P hα1 hq₀ hp_dvd'
    have hin_le : (q₀ : ℝ) ^ 20 * (K'_A1 : ℝ) ^ 2 * (K'₂₁_eq2 : ℝ) ^ 8 *
        (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4 ≤ 16 * (q₀ : ℝ) ^ (28 - δ₁) := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hq_pos δ₁)
      have hR : 16 * (q₀ : ℝ) ^ (28 - δ₁) * (q₀ : ℝ) ^ δ₁ = 16 * (q₀ : ℝ) ^ 28 := by
        rw [mul_assoc, ← Real.rpow_add hq_pos, show (28 - δ₁) + δ₁ = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hqδ : (q₀ : ℝ) ^ δ₁ ≤ (q₀ : ℝ) ^ δ :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 (min_le_left δ 1)
      have hK'_r : (K'₂₁_eq2 : ℝ) * (K'₂₁_ge3 : ℝ) * (K'₂₂ : ℝ) = (nonGeneratorExcess P q₀ : ℝ) := by
        exact_mod_cast hK'_split
      have h4 : ((g : ℝ) * (nonGeneratorExcess P q₀ : ℝ) ^ 2) ^ 4 ≤ 16 * (q₀ : ℝ) ^ 8 := by
        have h := pow_le_pow_left₀ (by positivity) hgK2.le 4
        have h16 : (2 * (q₀ : ℝ) ^ 2) ^ 4 = 16 * (q₀ : ℝ) ^ 8 := by ring
        linarith
      rw [hR]
      calc (q₀ : ℝ) ^ 20 * (K'_A1 : ℝ) ^ 2 * (K'₂₁_eq2 : ℝ) ^ 8 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4 *
              (q₀ : ℝ) ^ δ₁
            ≤ (q₀ : ℝ) ^ 20 * ((K'_A1 : ℝ) ^ 2 * (q₀ : ℝ) ^ δ) *
              ((K'₂₁_eq2 : ℝ) ^ 8 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) := by
                have hmul := mul_le_mul_of_nonneg_left hqδ
                  (show (0 : ℝ) ≤ (q₀ : ℝ) ^ 20 * (K'_A1 : ℝ) ^ 2 * (K'₂₁_eq2 : ℝ) ^ 8 *
                    (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4 by positivity)
                linarith
        _ ≤ (q₀ : ℝ) ^ 20 * ((g : ℝ) ^ 4 * (K'₂₁_ge3 : ℝ) * (K'₂₂ : ℝ) ^ 4) *
              ((K'₂₁_eq2 : ℝ) ^ 8 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcond (by positivity)) (by positivity)
        _ = (q₀ : ℝ) ^ 20 * ((g : ℝ) * ((K'₂₁_eq2 : ℝ) * (K'₂₁_ge3 : ℝ) * (K'₂₂ : ℝ)) ^ 2) ^ 4 := by ring
        _ = (q₀ : ℝ) ^ 20 * ((g : ℝ) * (nonGeneratorExcess P q₀ : ℝ) ^ 2) ^ 4 := by rw [hK'_r]
        _ ≤ (q₀ : ℝ) ^ 20 * (16 * (q₀ : ℝ) ^ 8) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 16 * (q₀ : ℝ) ^ 28 := by ring
    have hc_le2 : c ≤ 2 := by have : δ₁ ≤ 1 := min_le_right δ 1; dsimp only [c]; linarith
    have h16c : (16 : ℝ) ^ c ≤ 256 := by
      calc (16 : ℝ) ^ c ≤ (16 : ℝ) ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_le2
        _ = 256 := by rw [Real.rpow_natCast]; norm_num
    have hexp : (28 - δ₁) * c ≤ 28 - δ₁ / 2 := by
      dsimp only [c]; nlinarith
    have hq_δ : (q₀ : ℝ) ^ (δ₁ / 2) ≤ 256 * C ^ 4 := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hq_pos (28 - δ₁ / 2))
      have hL : (q₀ : ℝ) ^ (δ₁ / 2) * (q₀ : ℝ) ^ (28 - δ₁ / 2) = (q₀ : ℝ) ^ 28 := by
        rw [← Real.rpow_add hq_pos, show δ₁ / 2 + (28 - δ₁ / 2) = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hR : ((q₀ : ℝ) ^ 20 * (K'_A1 : ℝ) ^ 2 * (K'₂₁_eq2 : ℝ) ^ 8 *
          (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) ^ c ≤ 256 * (q₀ : ℝ) ^ (28 - δ₁ / 2) := by
        calc _ ≤ (16 * (q₀ : ℝ) ^ (28 - δ₁)) ^ c := Real.rpow_le_rpow (by positivity) hin_le (by dsimp only [c]; linarith)
          _ = (16 : ℝ) ^ c * (q₀ : ℝ) ^ ((28 - δ₁) * c) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hq_pos.le]
          _ ≤ 256 * (q₀ : ℝ) ^ (28 - δ₁ / 2) :=
              mul_le_mul h16c (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp) (by positivity) (by norm_num)
      rw [hL]
      calc (q₀ : ℝ) ^ 28 ≤ C ^ 4 * (256 * (q₀ : ℝ) ^ (28 - δ₁ / 2)) :=
            hcore'.le.trans (mul_le_mul_of_nonneg_left hR (by positivity))
        _ = 256 * C ^ 4 * (q₀ : ℝ) ^ (28 - δ₁ / 2) := by ring
    have hq_le := rpow_le_to_base_s2 hq_pos (by linarith : 0 < δ₁ / 2) hq_δ
    rw [show (1 : ℝ) / (δ₁ / 2) = 2 / δ₁ by field_simp] at hq_le
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd'
      (le_trans (Nat.le_floor hq_le) (le_max_left _ _)) he3.le

/-- **[Block 2 — Theorem 7 (`e₀ = 2, a = 0` Sharpened `MinimalFourTermException` Closure)]**:
Off the plane curve `P_exc(g(q₀-1)/q₀⁵, -1/q₀⁵) = 0`, for every `δ > 0`:
1. If `S₂₁ = ∅`: FINITE whenever `K' ≤ q₀ ^ (1 - δ)` OR `q₀ ^ δ ≤ g`;
2. If `S₂₁^{(=2)} = ∅`: FINITE whenever `K' ≤ q₀ ^ (4 / 7 - δ)` OR `2 * q₀ ^ (6 / 7 + 2 * δ) ≤ g`. -/
theorem slice_ii_not3_e0_two_a0_sharpened_m4_closure
    (hM4 : MinimalFourTermExceptionStmt) :
    ∀ δ : ℝ, 0 < δ → ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (B : ℕ), P_exc ≠ 0 ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 2 → P.p ∣ σ 1 (q₀ ^ 4) → ¬ (q₀ ∣ P.s * P.v ^ 2) →
          let g := eulerGeneratorCofactor P q₀
          let K' := nonGeneratorExcess P q₀
          let S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
          let S₂₁ := S₂.filter (fun r ↦ r % 3 = 1)
          MvPolynomial.aeval (fun i : Fin 2 ↦
            if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ 5
            else (-1 : ℚ) / (q₀ : ℚ) ^ 5) P_exc ≠ 0 →
          ((S₂₁ = ∅ ∧ ((K' : ℝ) ≤ (q₀ : ℝ) ^ ((1 : ℝ) - δ) ∨ (q₀ : ℝ) ^ δ ≤ (g : ℝ))) ∨
           (S₂₁.filter (fun r ↦ P.m.factorization r = 2) = ∅ ∧
             ((K' : ℝ) ≤ (q₀ : ℝ) ^ ((4 : ℝ) / 7 - δ) ∨
              2 * (q₀ : ℝ) ^ ((6 : ℝ) / 7 + 2 * δ) ≤ (g : ℝ)))) →
          n ≤ B := by
  intro δ hδ
  set δ₁ : ℝ := min δ (1 / 2)
  have hδ₁ : 0 < δ₁ := lt_min hδ (by norm_num)
  set c : ℝ := 1 + δ₁ / 20
  obtain ⟨P_exc, C, hP_ne, hC, hbd⟩ := hM4 c (by dsimp only [c]; linarith)
  set Q₀ : ℕ := max (Nat.floor ((16 * C ^ 4) ^ (1 / δ₁))) 1
  set R : ℕ := 9 * Q₀ ^ (2 * 2 + 4)
  refine ⟨P_exc, (R ^ R) ^ 2, hP_ne,
    fun n q₀ hodd hperf h3 htierC P hα1 hq₀ he2 hp_dvd ha0 hP_nz hcond ↦ ?_⟩
  have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he2]
  obtain ⟨_, hK'_split, hcore⟩ :=
    four_term_slice_ii_not3_sharpened_setup_s2 hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
      (by dsimp only [c]; linarith) hC hbd (by simpa only [he2] using hP_nz)
  have ha_eq0 : (P.s * P.v ^ 2).factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd ha0
  rw [he2, ha_eq0] at hcore
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_le
  set g := eulerGeneratorCofactor P q₀
  set K' := nonGeneratorExcess P q₀
  set S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
  set S₂₁ := S₂.filter (fun r ↦ r % 3 = 1)
  set S₂₂ := S₂.filter (fun r ↦ r % 3 = 2)
  set K'₂₁_eq2 := ∏ r ∈ S₂₁.filter (fun r ↦ P.m.factorization r = 2), r
  set K'₂₁_ge3 := ∏ r ∈ S₂₁.filter (fun r ↦ 3 ≤ P.m.factorization r), r ^ (P.m.factorization r - 1)
  set K'₂₂ := ∏ r ∈ S₂₂, r ^ (P.m.factorization r - 1)
  set K'_A1 := ∏ r ∈ (S₂₁.filter (fun r ↦ P.m.factorization r = 2)).filter
    (fun r ↦ (g * (P.s / q₀ ^ 0) * P.v ^ 2).factorization r = 1), r
  have hgK2 : (g : ℝ) * (K' : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ 2 := by
    exact_mod_cast g_mul_K'_sq_lt_two_q0_sq_s2 hodd hperf htierC P hα1 hq₀ hp_dvd'
  have hinner : (q₀ : ℝ) ^ 16 * (K'_A1 : ℝ) ^ 2 * (K'₂₁_eq2 : ℝ) ^ 8 *
      (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4 ≤ 4 * (q₀ : ℝ) ^ (20 - 2 * δ₁) := by
    rcases hcond with ⟨hS21_empty, hbr1⟩ | ⟨hS21_eq2_empty, hbr2⟩
    · have h1 : K'_A1 = 1 := by dsimp only [K'_A1]; rw [hS21_empty, Finset.filter_empty, Finset.filter_empty, Finset.prod_empty]
      have h2 : K'₂₁_eq2 = 1 := by dsimp only [K'₂₁_eq2]; rw [hS21_empty, Finset.filter_empty, Finset.prod_empty]
      have h3e : K'₂₁_ge3 = 1 := by dsimp only [K'₂₁_ge3]; rw [hS21_empty, Finset.filter_empty, Finset.prod_empty]
      have h4 : K'₂₂ = K' := by have h := hK'_split; rw [h2, h3e, one_mul, one_mul] at h; exact h
      have hK4 : (K' : ℝ) ^ 4 ≤ 4 * (q₀ : ℝ) ^ (4 - 2 * δ₁) := by
        rcases hbr1 with hK_bd | hg_bd
        · have hK1 : (K' : ℝ) ≤ (q₀ : ℝ) ^ ((1 : ℝ) - δ₁) :=
            hK_bd.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [min_le_left δ (1 / 2 : ℝ)]))
          have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hK1 4
          rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 4, ← Real.rpow_mul hq_pos.le,
            show ((1 : ℝ) - δ₁) * ((4 : ℕ) : ℝ) = 4 - 4 * δ₁ by push_cast; ring] at hpow
          have hle := Real.rpow_le_rpow_of_exponent_le hq_ge1 (show (4 : ℝ) - 4 * δ₁ ≤ 4 - 2 * δ₁ by linarith)
          linarith [Real.rpow_pos_of_pos hq_pos (4 - 2 * δ₁)]
        · have hg1 : (q₀ : ℝ) ^ δ₁ ≤ (g : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le hq_ge1 (min_le_left δ (1 / 2 : ℝ))).trans hg_bd
          have hmul : (q₀ : ℝ) ^ δ₁ * (K' : ℝ) ^ 2 ≤ 2 * (q₀ : ℝ) ^ 2 :=
            (mul_le_mul_of_nonneg_right hg1 (sq_nonneg _)).trans hgK2.le
          have hsq := pow_le_pow_left₀ (by positivity) hmul 2
          refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hq_pos (2 * δ₁))
          have hR : (q₀ : ℝ) ^ (2 * δ₁) * (4 * (q₀ : ℝ) ^ (4 - 2 * δ₁)) = (2 * (q₀ : ℝ) ^ 2) ^ 2 := by
            have hp : (q₀ : ℝ) ^ (2 * δ₁) * (q₀ : ℝ) ^ (4 - 2 * δ₁) = (q₀ : ℝ) ^ 4 := by
              rw [← Real.rpow_add hq_pos, show 2 * δ₁ + (4 - 2 * δ₁) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            calc (q₀ : ℝ) ^ (2 * δ₁) * (4 * (q₀ : ℝ) ^ (4 - 2 * δ₁))
                  = 4 * ((q₀ : ℝ) ^ (2 * δ₁) * (q₀ : ℝ) ^ (4 - 2 * δ₁)) := by ring
              _ = 4 * (q₀ : ℝ) ^ 4 := by rw [hp]
              _ = (2 * (q₀ : ℝ) ^ 2) ^ 2 := by ring
          have hL : ((q₀ : ℝ) ^ δ₁ * (K' : ℝ) ^ 2) ^ 2 = (q₀ : ℝ) ^ (2 * δ₁) * (K' : ℝ) ^ 4 := by
            rw [mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le,
              show δ₁ * ((2 : ℕ) : ℝ) = 2 * δ₁ by push_cast; ring]; ring
          rw [hR, ← hL]; exact hsq
      rw [h1, h2, h3e, h4]; simp only [Nat.cast_one, one_pow, mul_one]
      calc (q₀ : ℝ) ^ 16 * (K' : ℝ) ^ 4
            ≤ (q₀ : ℝ) ^ 16 * (4 * (q₀ : ℝ) ^ (4 - 2 * δ₁)) := mul_le_mul_of_nonneg_left hK4 (by positivity)
        _ = 4 * ((q₀ : ℝ) ^ 16 * (q₀ : ℝ) ^ (4 - 2 * δ₁)) := by ring
        _ = 4 * (q₀ : ℝ) ^ (20 - 2 * δ₁) := by
            rw [← Real.rpow_natCast (q₀ : ℝ) 16, ← Real.rpow_add hq_pos]; congr 2; push_cast; ring
    · have h1 : K'_A1 = 1 := by dsimp only [K'_A1]; rw [hS21_eq2_empty, Finset.filter_empty, Finset.prod_empty]
      have h2 : K'₂₁_eq2 = 1 := by dsimp only [K'₂₁_eq2]; rw [hS21_eq2_empty, Finset.prod_empty]
      have hK'_eq : K'₂₁_ge3 * K'₂₂ = K' := by have h := hK'_split; rw [h2, one_mul] at h; exact h
      have hK22_pos : 1 ≤ K'₂₂ := Finset.prod_pos fun r hr ↦
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).pos _
      have hK7_le : (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4 ≤ (K' : ℝ) ^ 7 := by
        have hnat : K'₂₁_ge3 ^ 7 * K'₂₂ ^ 4 ≤ K' ^ 7 := by
          rw [← hK'_eq, mul_pow]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK22_pos (by decide))
        exact_mod_cast hnat
      have hK_bd : (K' : ℝ) ≤ (q₀ : ℝ) ^ ((4 : ℝ) / 7 - δ) := by
        rcases hbr2 with hK | hg_ge
        · exact hK
        · have hsq_lt : (K' : ℝ) ^ 2 < ((q₀ : ℝ) ^ ((4 : ℝ) / 7 - δ)) ^ 2 := by
            refine lt_of_mul_lt_mul_left (a := 2 * (q₀ : ℝ) ^ ((6 : ℝ) / 7 + 2 * δ)) ?_ (by positivity)
            have hR : 2 * (q₀ : ℝ) ^ ((6 : ℝ) / 7 + 2 * δ) * ((q₀ : ℝ) ^ ((4 : ℝ) / 7 - δ)) ^ 2 =
                2 * (q₀ : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le, mul_assoc,
                ← Real.rpow_add hq_pos,
                show ((6 : ℝ) / 7 + 2 * δ) + ((4 : ℝ) / 7 - δ) * ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by
                  push_cast; ring, Real.rpow_natCast]
            rw [hR]
            exact (mul_le_mul_of_nonneg_right hg_ge (sq_nonneg _)).trans_lt hgK2
          nlinarith [Real.rpow_nonneg hq_pos.le ((4 : ℝ) / 7 - δ)]
      have hK1 : (K' : ℝ) ≤ (q₀ : ℝ) ^ ((4 : ℝ) / 7 - δ₁) :=
        hK_bd.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [min_le_left δ (1 / 2 : ℝ)]))
      have hK7 : (K' : ℝ) ^ 7 ≤ 4 * (q₀ : ℝ) ^ (4 - 2 * δ₁) := by
        have h7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK1 7
        rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 7, ← Real.rpow_mul hq_pos.le,
          show ((4 : ℝ) / 7 - δ₁) * ((7 : ℕ) : ℝ) = 4 - 7 * δ₁ by push_cast; ring] at h7
        have hle := Real.rpow_le_rpow_of_exponent_le hq_ge1 (show (4 : ℝ) - 7 * δ₁ ≤ 4 - 2 * δ₁ by linarith)
        linarith [Real.rpow_pos_of_pos hq_pos (4 - 2 * δ₁)]
      rw [h1, h2]; simp only [Nat.cast_one, one_pow, mul_one]
      calc (q₀ : ℝ) ^ 16 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4
            = (q₀ : ℝ) ^ 16 * ((K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) := by ring
        _ ≤ (q₀ : ℝ) ^ 16 * (K' : ℝ) ^ 7 := mul_le_mul_of_nonneg_left hK7_le (by positivity)
        _ ≤ (q₀ : ℝ) ^ 16 * (4 * (q₀ : ℝ) ^ (4 - 2 * δ₁)) := mul_le_mul_of_nonneg_left hK7 (by positivity)
        _ = 4 * ((q₀ : ℝ) ^ 16 * (q₀ : ℝ) ^ (4 - 2 * δ₁)) := by ring
        _ = 4 * (q₀ : ℝ) ^ (20 - 2 * δ₁) := by
            rw [← Real.rpow_natCast (q₀ : ℝ) 16, ← Real.rpow_add hq_pos]; congr 2; push_cast; ring
  have hc_le2 : c ≤ 2 := by have : δ₁ ≤ 1 / 2 := min_le_right δ (1 / 2); dsimp only [c]; linarith
  have h4c : (4 : ℝ) ^ c ≤ 16 := by
    calc (4 : ℝ) ^ c ≤ (4 : ℝ) ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_le2
      _ = 16 := by rw [Real.rpow_natCast]; norm_num
  have hexp : (20 - 2 * δ₁) * c ≤ 20 - δ₁ := by dsimp only [c]; nlinarith
  have hq_δ : (q₀ : ℝ) ^ δ₁ ≤ 16 * C ^ 4 := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hq_pos (20 - δ₁))
    have hL : (q₀ : ℝ) ^ δ₁ * (q₀ : ℝ) ^ (20 - δ₁) = (q₀ : ℝ) ^ 20 := by
      rw [← Real.rpow_add hq_pos, show δ₁ + (20 - δ₁) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hcore' : (q₀ : ℝ) ^ 20 < C ^ 4 * ((q₀ : ℝ) ^ 16 * (K'_A1 : ℝ) ^ 2 *
        (K'₂₁_eq2 : ℝ) ^ 8 * (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) ^ c := by
      simpa only [show 8 * 2 + 4 = 20 by decide, show 4 * 2 + 8 - 2 * 0 = 16 by decide] using hcore
    have hR : ((q₀ : ℝ) ^ 16 * (K'_A1 : ℝ) ^ 2 * (K'₂₁_eq2 : ℝ) ^ 8 *
        (K'₂₁_ge3 : ℝ) ^ 7 * (K'₂₂ : ℝ) ^ 4) ^ c ≤ 16 * (q₀ : ℝ) ^ (20 - δ₁) := by
      calc _ ≤ (4 * (q₀ : ℝ) ^ (20 - 2 * δ₁)) ^ c := Real.rpow_le_rpow (by positivity) hinner (by dsimp only [c]; linarith)
        _ = (4 : ℝ) ^ c * (q₀ : ℝ) ^ ((20 - 2 * δ₁) * c) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hq_pos.le]
        _ ≤ 16 * (q₀ : ℝ) ^ (20 - δ₁) :=
            mul_le_mul h4c (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp) (by positivity) (by norm_num)
    rw [hL]
    calc (q₀ : ℝ) ^ 20 ≤ C ^ 4 * (16 * (q₀ : ℝ) ^ (20 - δ₁)) :=
          hcore'.le.trans (mul_le_mul_of_nonneg_left hR (by positivity))
      _ = 16 * C ^ 4 * (q₀ : ℝ) ^ (20 - δ₁) := by ring
  exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd'
    (le_trans (Nat.le_floor (rpow_le_to_base_s2 hq_pos hδ₁ hq_δ)) (le_max_left _ _)) he2.le

/-! ### Block 3 — Slice (i) `P.v = 1, P.s` Prime `k = 1` Kill of `r₀ % 4 = 3` & Anti-Spoof -/

/-- **[Block 3 — Theorem 8 (100% Unconditional Slice (i) `k = 1` Kill of `r₀ % 4 = 3`)]**:
On Exact Tier C Slice (i) (`P.α = 1`, `q₀ = 3`, `P.p ∣ σ 1 (3 ^ (2 * e₃))`, `P.v = 1`, `P.s.Prime`),
if `r₁ ∈ S₁₁.erase P.s` satisfies `r₁ ^ 2 + r₁ + 1 = 3 * P.s`, then:
1. `(2 * r₁ + 1) ^ 2 = 3 ^ (2 * e₃ + 2)` and `r₁ = (3 ^ (e₃ + 1) - 1) / 2`;
2. **`(2 * e₃ + 1) % 4 = 1`** (eliminating 100% of `r₀ % 4 = 3` at `k = 1`);
3. **`¬ (r₁ ∣ P.s ^ 2 + P.s + 1)`** (via `9 * (P.s ^ 2 + P.s + 1) ≡ 13 (mod r₁)` and `13 < r₁`). -/
theorem slice_i_prime_s_k_eq_one_kill_mod4_eq3
    {n r₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (htierC : n ≤ (radical n) ^ 2)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (h3m : 3 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)))
    (hv1 : P.v = 1) (_hs_pr : P.s.Prime)
    (hr₁_mem : r₁ ∈ ((P.m.primeFactors.erase 3).filter
      (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)).erase P.s)
    (hr₁_eq : r₁ ^ 2 + r₁ + 1 = 3 * P.s) :
    let e₃ := P.m.factorization 3
    (2 * r₁ + 1) ^ 2 = 3 ^ (2 * e₃ + 2) ∧
    r₁ = (3 ^ (e₃ + 1) - 1) / 2 ∧
    (2 * e₃ + 1) % 4 = 1 ∧
    ¬ (r₁ ∣ P.s ^ 2 + P.s + 1) := by
  intro e₃
  obtain ⟨_, _, _, he₃_ge6, _, _, _, h4h, _, _, _⟩ :=
    tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd
  rw [hv1, one_pow, mul_one] at h4h
  change 4 * P.s = 3 ^ (2 * e₃ + 1) + 1 at h4h
  have hsq : (2 * r₁ + 1) ^ 2 = 3 ^ (2 * e₃ + 2) := by
    have h1 : (2 * r₁ + 1) ^ 2 + 3 = 4 * (r₁ ^ 2 + r₁ + 1) := by ring
    have h2 : 4 * (r₁ ^ 2 + r₁ + 1) = 3 * (4 * P.s) := by rw [hr₁_eq]; ring
    have h3p : 3 * (3 ^ (2 * e₃ + 1) + 1) = 3 ^ (2 * e₃ + 2) + 3 := by
      rw [mul_add, mul_one, ← pow_succ']
    linarith
  have hlin : 2 * r₁ + 1 = 3 ^ (e₃ + 1) :=
    Nat.pow_left_injective (by decide : 2 ≠ 0) (by dsimp only; rw [hsq, ← pow_mul]; congr 1; ring)
  have hr₁_val : r₁ = (3 ^ (e₃ + 1) - 1) / 2 := by omega
  have hr₁_m : r₁ ∈ P.m.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr₁_mem)).1
  have hr₁_odd : Odd r₁ := odd_of_dvd_odd_s2 (m_odd_s2 hodd P) (Nat.dvd_of_mem_primeFactors hr₁_m)
  have hmod4 : (2 * e₃ + 1) % 4 = 1 := by
    have h2r_mod4 : (2 * r₁ + 1) % 4 = 3 := by rcases hr₁_odd with ⟨t, ht⟩; omega
    have h3_mod4 : 3 ^ (e₃ + 1) % 4 = 3 := hlin ▸ h2r_mod4
    have he₃_ev : e₃ % 2 = 0 := by
      by_contra hodd_e
      have h2m : e₃ + 1 = 2 * ((e₃ + 1) / 2) := by omega
      have h1 : 3 ^ (e₃ + 1) % 4 = 1 := by
        rw [h2m, pow_mul, Nat.pow_mod, show 3 ^ 2 % 4 = 1 by decide, one_pow]; decide
      omega
    omega
  have hndvd : ¬ (r₁ ∣ P.s ^ 2 + P.s + 1) := by
    intro hd
    have h9 : 9 * (P.s ^ 2 + P.s + 1) = r₁ * (r₁ ^ 3 + 2 * r₁ ^ 2 + 6 * r₁ + 5) + 13 := by
      have h1 : 9 * (P.s ^ 2 + P.s + 1) = (3 * P.s) ^ 2 + 3 * (3 * P.s) + 9 := by ring
      rw [h1, ← hr₁_eq]; ring
    have hd13 : r₁ ∣ 13 :=
      (Nat.dvd_add_right (dvd_mul_right r₁ _)).mp (h9 ▸ dvd_mul_of_dvd_right hd 9)
    have hle13 : r₁ ≤ 13 := Nat.le_of_dvd (by decide) hd13
    have hpow7 : 3 ^ 7 ≤ 3 ^ (e₃ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h37 : 2187 = 3 ^ 7 := by decide
    omega
  exact ⟨hsq, hr₁_val, hmod4, hndvd⟩

/-- **[Block 3 — Theorem 9 (Anti-Spoof Filter, Prime Witnesses & Sharp `r₀ = 5` Non-OPN Witness)]**:
Certifies Descartes' spoof (`descartesSpoof`), Voight's negative spoof (`voightSpoof`, `-127 + 1 < 0`),
the mod-8 closure prime witnesses (`53, 191, 311, 149, 103`), and the sharp `k = 1` non-OPN witness
`r₀ = 5, P.s = 61, r₁ = 13, 13^2 + 13 + 1 = 3 * 61, 13 ∣ 61^2 + 61 + 1` (ruled out for OPNs by
compositeness of `P.p = (3^5 - 1)/2 = 121 = 11^2`). -/
theorem descartes_voight_mod8_and_slice_ii_sharpened_filter :
    let N : ℕ := 198585576189
    IsSpoofPerfect descartesSpoof ∧
    ¬ Nat.Perfect N ∧
    22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧
    IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
    (Nat.Prime 53 ∧ 53 % 26 = 1 ∧
     Nat.Prime 191 ∧ 191 % 38 = 1 ∧
     Nat.Prime 311 ∧ 311 % 62 = 1 ∧
     Nat.Prime 149 ∧ 149 % 74 = 1 ∧
     Nat.Prime 103 ∧ 103 % 34 = 1) ∧
    (4 * 61 = 3 ^ 5 + 1 ∧ 2 * 121 = 3 ^ 5 - 1 ∧ 121 = 11 ^ 2 ∧ ¬ Nat.Prime 121 ∧
     Nat.Prime 61 ∧ Nat.Prime 13 ∧
     13 ^ 2 + 13 + 1 = 3 * 61 ∧ 13 ∣ 61 ^ 2 + 61 + 1) := by
  have hD := descartes_and_voight_slice_closure_filter
  refine ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
    ⟨by norm_num, by decide, by norm_num, by decide, by norm_num, by decide,
     by norm_num, by decide, by norm_num, by decide⟩,
    ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by decide, by decide⟩⟩

end Strategy.Proofs
