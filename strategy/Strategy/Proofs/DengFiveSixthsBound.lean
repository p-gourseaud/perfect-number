module

public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Assumptions.Proofs.Euler
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Haowen Deng's `5/6` Unconditional Upper Bound on Odd Perfect Numbers

Proves Haowen Deng's December 2026 unconditional world record
`n ^ 6 < 2 ^ (5 * 4 ^ ω(n))` — strengthened with the exact sharp constant `441 = 21 ^ 2`:
`441 * n ^ 6 < 2 ^ (5 * 4 ^ ω(n))` (and `21 * n ^ 3 < 2 ^ (5 * 2 ^ (2 * ω(n) - 1))`),
together with Taylor's `7/8` and Nielsen's `1` corollaries, direct size-to-`ω(n)`
amplifications (`10 ^ 300 ⇒ ω ≥ 6`, `10 ^ 1028 ⇒ ω ≥ 7`, Ochem–Rao, Ochem–Zelinsky `ω ≥ 21`,
effective Dickson finiteness ceiling), and Descartes' spoof anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open Assumptions ArithmeticFunction Finset
open scoped sigma

/-! ### Shared Elementary Helpers -/

private theorem lt_of_pow_lt_pow_nat {a b k : ℕ} (h : a ^ k < b ^ k) : a < b := by
  by_contra hle
  exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) k) h

private theorem eq_of_int_dvd_sub_of_lt {a b c : ℕ}
    (ha : a < c) (hb : b < c) (hdvd : (c : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a = b := by
  rcases hdvd with ⟨k, hk⟩
  have hkz : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (c : ℤ) * k ≤ -(c : ℤ) := by nlinarith
      omega
    · have : (c : ℤ) ≤ (c : ℤ) * k := by nlinarith
      omega
  rw [hkz, mul_zero] at hk
  omega

private theorem odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_one_eq_two_mul_of_perfect {n : ℕ} (hperf : Nat.Perfect n) :
    σ 1 n = 2 * n := by
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf

private theorem pred_mul_sigma_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  rw [Assumptions.Proofs.sigma_one_prime_pow hp]
  induction e with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, pow_one, mul_one]
    have := hp.two_le
    omega
  | succ e ih =>
    rw [sum_range_succ, mul_add]
    have hp1 : (p - 1) + 1 = p := by have := hp.two_le; omega
    calc
      (p - 1) * ∑ i ∈ range (e + 1), p ^ i + (p - 1) * p ^ (e + 1) + 1
        = ((p - 1) * ∑ i ∈ range (e + 1), p ^ i + 1) + (p - 1) * p ^ (e + 1) := by ring
      _ = p ^ (e + 1) + (p - 1) * p ^ (e + 1) := by rw [ih]
      _ = ((p - 1) + 1) * p ^ (e + 1) := by ring
      _ = p * p ^ (e + 1) := by rw [hp1]
      _ = p ^ (e + 1 + 1) := (pow_succ' p (e + 1)).symm

private theorem self_lt_sigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e < σ 1 (p ^ e) := by
  rw [Assumptions.Proofs.sigma_one_prime_pow hp, sum_range_succ]
  have h1 : 1 ≤ ∑ i ∈ range e, p ^ i := by
    have h0 : 0 ∈ range e := mem_range.mpr (by omega)
    calc
      1 = p ^ 0 := (pow_zero p).symm
      _ ≤ ∑ i ∈ range e, p ^ i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
  omega

private theorem pow_four_lt_64_mul_seven_pow (u : ℕ) (hu : 1 ≤ u) : u ^ 4 < 64 * 7 ^ u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · have hih : (1 + k) ^ 4 < 64 * 7 ^ (1 + k) := ih (by omega)
      have hk1 : 1 ≤ k := by omega
      have hstep : (1 + (k + 1)) ^ 4 ≤ 7 * (1 + k) ^ 4 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
        nlinarith [sq_nonneg m, sq_nonneg (m ^ 2)]
      calc
        (1 + (k + 1)) ^ 4 ≤ 7 * (1 + k) ^ 4 := hstep
        _ < 7 * (64 * 7 ^ (1 + k)) := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 64 * 7 ^ (1 + (k + 1)) := by
            rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ']
            ring

private theorem distinct_odd_primes_prod_ge_15 {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q) (hpq : p ≠ q) :
    15 ≤ p * q ∧ p * q < 2 * (p - 1) * (q - 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hp_odd; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have h15 : 15 ≤ p * q := by
    by_cases hp3eq : p = 3
    · have hq5 : 5 ≤ q := by have := Nat.odd_iff.mp hq_odd; omega
      nlinarith
    · have hp5 : 5 ≤ p := by have := Nat.odd_iff.mp hp_odd; omega
      nlinarith
  have hlt : p * q < 2 * (p - 1) * (q - 1) := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    by_cases hp3eq : p = 3
    · have hq5 : 5 ≤ q := by have := Nat.odd_iff.mp hq_odd; omega
      zify at hp3eq hq5
      nlinarith
    · have hp5 : 5 ≤ p := by have := Nat.odd_iff.mp hp_odd; omega
      zify at hp5 hq3
      nlinarith
  exact ⟨h15, hlt⟩

private theorem pow_factor_of_le {b x y : ℕ} (hb : 2 ≤ b) (h : b ^ x ≤ b ^ y) :
    ∃ k, b ^ y = b ^ x * b ^ k ∧ (b ^ x < b ^ y → 1 ≤ k ∧ b ∣ b ^ k ∧ b ≤ b ^ k) := by
  have hxy : x ≤ y := (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp h
  refine ⟨y - x, ?_, ?_⟩
  · rw [← pow_add, Nat.add_sub_of_le hxy]
  · intro hlt
    have hxy_lt : x < y := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hlt
    have hk1 : 1 ≤ y - x := by omega
    refine ⟨hk1, dvd_pow_self b (by omega), ?_⟩
    calc
      b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (y - x) := Nat.pow_le_pow_right (by omega) hk1

/-! ### Block 3 — Deng's Two-Component Coupled Estimate (Pure `ℕ`) -/

/-- Wide branch (`Q < v`) of Deng's coupled estimate: derives `False` from
`64 * D ^ 3 * P ^ 4 * Q < v ^ 3` and `¬ (p ∣ D)`. -/
private theorem deng_coupled_wide_false
    {p q a' e' da de u v P Q A B D : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hP_def : P = p ^ (a' + 1)) (hQ_def : Q = q ^ (e' + 1))
    (hu_def : u = p ^ da) (hv_def : v = q ^ de)
    (hA_pos : 1 ≤ A) (hD_pos : 1 ≤ D)
    (hDu : D * u = Q + A) (hDv : D * v = P + B)
    (hPQ_eq : A * B + D = P * Q)
    (hAQ : A < Q) (hDv_ub : D * v < 2 * P * Q)
    (hp_ndvd_D : ¬ (p ∣ D))
    (hcontra : 64 * D ^ 3 * P ^ 4 * Q < v ^ 3)
    (hwide : Q < v) : False := by
  have hP3 : 3 ≤ P := by
    rw [hP_def]
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (a' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hQ3 : 3 ≤ Q := by
    rw [hQ_def]
    calc 3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (e' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hP_pos : 0 < P := by omega
  have hQ_pos : 0 < Q := by omega
  have hD0 : 0 < D := by omega
  have hp_dvd_P : p ∣ P := by rw [hP_def]; exact dvd_pow_self p (by omega)
  -- Write `v = Q * w` with `w = q ^ k`, `q ∣ w`, `3 ≤ q ≤ w`
  have hQ_le_v : q ^ (e' + 1) ≤ q ^ de := by rw [← hQ_def, ← hv_def]; exact le_of_lt hwide
  obtain ⟨kw, hvw_pow, hkw_info⟩ := pow_factor_of_le (by omega : 2 ≤ q) hQ_le_v
  set w := q ^ kw
  have hvw : v = Q * w := by rw [hv_def, hQ_def]; exact hvw_pow
  have ⟨hkw1, hq_dvd_w, hq_le_w⟩ := hkw_info (by rw [← hQ_def, ← hv_def]; exact hwide)
  have hw_pos : 0 < w := by omega
  -- `8 * D ^ 6 * P < Q ^ 2` and `2 * D < Q`
  have h8D6P_lt_Q2 : 8 * D ^ 6 * P < Q ^ 2 := by
    have hcube : D ^ 3 * v ^ 3 < 8 * P ^ 3 * Q ^ 3 := by
      have h1 : (D * v) ^ 3 < (2 * P * Q) ^ 3 := Nat.pow_lt_pow_left hDv_ub (by decide)
      calc
        D ^ 3 * v ^ 3 = (D * v) ^ 3 := by ring
        _ < (2 * P * Q) ^ 3 := h1
        _ = 8 * P ^ 3 * Q ^ 3 := by ring
    have hmul : (8 * D ^ 6 * P) * (8 * P ^ 3 * Q) < Q ^ 2 * (8 * P ^ 3 * Q) := by
      calc
        (8 * D ^ 6 * P) * (8 * P ^ 3 * Q)
          = D ^ 3 * (64 * D ^ 3 * P ^ 4 * Q) := by ring
        _ < D ^ 3 * v ^ 3 := Nat.mul_lt_mul_of_pos_left hcontra (pow_pos (by omega) 3)
        _ < 8 * P ^ 3 * Q ^ 3 := hcube
        _ = Q ^ 2 * (8 * P ^ 3 * Q) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h2D_lt_Q : 2 * D < Q := by
    refine lt_of_pow_lt_pow_nat (k := 2) ?_
    have hD2_le_D6 : D ^ 2 ≤ D ^ 6 := Nat.pow_le_pow_right hD_pos (by decide)
    calc
      (2 * D) ^ 2 = 4 * D ^ 2 := by ring
      _ ≤ 4 * D ^ 6 := Nat.mul_le_mul_left 4 hD2_le_D6
      _ < 8 * D ^ 6 * P := by nlinarith [pow_pos hD0 6]
      _ < Q ^ 2 := h8D6P_lt_Q2
  -- Key identity: `Q * (D * A * w) + D = P * A + P * Q`
  have hQDAw : Q * (D * A * w) + D = P * A + P * Q := by
    calc
      Q * (D * A * w) + D = A * (D * (Q * w)) + D := by ring
      _ = A * (D * v) + D := by rw [← hvw]
      _ = A * (P + B) + D := by rw [hDv]
      _ = P * A + (A * B + D) := by ring
      _ = P * A + P * Q := by rw [hPQ_eq]
  have hP_lt_DAw : P < D * A * w := by
    by_contra hle
    have hle' : D * A * w ≤ P := Nat.le_of_not_lt hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · rw [heq] at hQDAw
      have hD_eq : D = P * A := by
        have : P * Q + D = P * A + P * Q := by linarith
        omega
      exact hp_ndvd_D (by rw [hD_eq]; exact dvd_mul_of_dvd_left hp_dvd_P A)
    · have h1 : Q * (P - D * A * w) + P * A = D := by
        zify [le_of_lt hlt] at hQDAw ⊢
        linarith
      have h2 : Q ≤ Q * (P - D * A * w) := Nat.le_mul_of_pos_right Q (by omega)
      omega
  set H := D * A * w - P
  have hH_pos : 1 ≤ H := by omega
  have hPH_eq : P + H = D * A * w := by omega
  have hQH_eq : Q * H + D = P * A := by
    have h1 : Q * (P + H) + D = P * A + P * Q := by rw [hPH_eq]; exact hQDAw
    linarith
  have hH_lt_P : H < P := by
    have h1 : Q * H < Q * P := by
      calc
        Q * H < Q * H + D := by omega
        _ = P * A := hQH_eq
        _ < P * Q := Nat.mul_lt_mul_of_pos_left hAQ hP_pos
        _ = Q * P := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  -- Stronger bound: `8 * D ^ 6 * P * A ^ 3 < Q ^ 2`
  have h8D6PA3_lt_Q2 : 8 * D ^ 6 * P * A ^ 3 < Q ^ 2 := by
    have hDAv_lt : D * A * v < 2 * P * Q := by
      calc
        D * A * v = D * A * (Q * w) := by rw [hvw]
        _ = Q * (D * A * w) := by ring
        _ = Q * (P + H) := by rw [← hPH_eq]
        _ < Q * (2 * P) := Nat.mul_lt_mul_of_pos_left (by omega) hQ_pos
        _ = 2 * P * Q := by ring
    have hcube : D ^ 3 * A ^ 3 * v ^ 3 < 8 * P ^ 3 * Q ^ 3 := by
      have h1 : (D * A * v) ^ 3 < (2 * P * Q) ^ 3 := Nat.pow_lt_pow_left hDAv_lt (by decide)
      calc
        D ^ 3 * A ^ 3 * v ^ 3 = (D * A * v) ^ 3 := by ring
        _ < (2 * P * Q) ^ 3 := h1
        _ = 8 * P ^ 3 * Q ^ 3 := by ring
    have hmul : (8 * D ^ 6 * P * A ^ 3) * (8 * P ^ 3 * Q) < Q ^ 2 * (8 * P ^ 3 * Q) := by
      calc
        (8 * D ^ 6 * P * A ^ 3) * (8 * P ^ 3 * Q)
          = (D ^ 3 * A ^ 3) * (64 * D ^ 3 * P ^ 4 * Q) := by ring
        _ < (D ^ 3 * A ^ 3) * v ^ 3 :=
            Nat.mul_lt_mul_of_pos_left hcontra (Nat.mul_pos (pow_pos hD_pos 3) (pow_pos hA_pos 3))
        _ = D ^ 3 * A ^ 3 * v ^ 3 := by ring
        _ < 8 * P ^ 3 * Q ^ 3 := hcube
        _ = Q ^ 2 * (8 * P ^ 3 * Q) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Consequences: `8 * D ^ 6 * A * H ^ 2 < P`, `H ^ 2 < P`, `8 * D ^ 6 * A < P`
  have h8D6AH2_lt_P : 8 * D ^ 6 * A * H ^ 2 < P := by
    have hmul : (8 * D ^ 6 * A * H ^ 2) * (P * A ^ 2) < P * (P * A ^ 2) := by
      calc
        (8 * D ^ 6 * A * H ^ 2) * (P * A ^ 2)
          = (8 * D ^ 6 * P * A ^ 3) * H ^ 2 := by ring
        _ < Q ^ 2 * H ^ 2 := Nat.mul_lt_mul_of_pos_right h8D6PA3_lt_Q2 (pow_pos hH_pos 2)
        _ = (Q * H) ^ 2 := by ring
        _ < (P * A) ^ 2 := Nat.pow_lt_pow_left (by omega : Q * H < P * A) (by decide)
        _ = P * (P * A ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hH2_lt_P : H ^ 2 < P := by
    have h1 : 1 ≤ 8 * D ^ 6 * A :=
      Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hD_pos 6)) hA_pos
    calc
      H ^ 2 = 1 * H ^ 2 := (one_mul _).symm
      _ ≤ (8 * D ^ 6 * A) * H ^ 2 := Nat.mul_le_mul_right (H ^ 2) h1
      _ < P := h8D6AH2_lt_P
  have h8D6A_lt_P : 8 * D ^ 6 * A < P := by
    have h1 : 1 ≤ H ^ 2 := Nat.one_le_pow 2 H hH_pos
    calc
      8 * D ^ 6 * A = (8 * D ^ 6 * A) * 1 := (mul_one _).symm
      _ ≤ (8 * D ^ 6 * A) * H ^ 2 := Nat.mul_le_mul_left _ h1
      _ < P := h8D6AH2_lt_P
  -- Divisibility: `min Q w ∣ D + A * H`, hence `min Q w ≤ D + A * H`
  have hdiv_id : Q * H + (D + A * H) = w * (D * A ^ 2) := by
    calc
      Q * H + (D + A * H) = (Q * H + D) + A * H := by ring
      _ = P * A + A * H := by rw [hQH_eq]
      _ = A * (P + H) := by ring
      _ = A * (D * A * w) := by rw [hPH_eq]
      _ = w * (D * A ^ 2) := by ring
  have hmin_le : min Q w ≤ D + A * H := by
    have hmin_dvd : min Q w ∣ D + A * H := by
      rcases le_total Q w with hQw | hwQ
      · rw [min_eq_left hQw]
        have hQw' : q ^ (e' + 1) ≤ q ^ kw := by rw [← hQ_def]; exact hQw
        obtain ⟨k, hk, _⟩ := pow_factor_of_le (by omega : 2 ≤ q) hQw'
        have hQ_dvd_w : Q ∣ w := ⟨q ^ k, by dsimp only [w]; rw [hQ_def]; exact hk⟩
        have h1 : Q ∣ Q * H + (D + A * H) := by
          rw [hdiv_id]; exact dvd_mul_of_dvd_left hQ_dvd_w _
        exact (Nat.dvd_add_right (dvd_mul_right Q H)).mp h1
      · rw [min_eq_right hwQ]
        have hwQ' : q ^ kw ≤ q ^ (e' + 1) := by rw [← hQ_def]; exact hwQ
        obtain ⟨k, hk, _⟩ := pow_factor_of_le (by omega : 2 ≤ q) hwQ'
        have hw_dvd_Q : w ∣ Q := ⟨q ^ k, by dsimp only [w]; rw [hQ_def]; exact hk⟩
        have h1 : w ∣ Q * H + (D + A * H) := by rw [hdiv_id]; exact dvd_mul_right w _
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hw_dvd_Q H)).mp h1
    exact Nat.le_of_dvd (by omega) hmin_dvd
  -- Split W1 (`Q ≤ w`) vs W2 (`w < Q`)
  rcases le_or_gt Q w with hQw | hwQ
  · -- Subcase W1: `Q ≤ w`
    rw [min_eq_left hQw] at hmin_le
    have hQ2_lt : Q ^ 2 < D * Q + P * A ^ 2 := by
      calc
        Q ^ 2 = Q * Q := by ring
        _ ≤ Q * (D + A * H) := Nat.mul_le_mul_left Q hmin_le
        _ = D * Q + A * (Q * H) := by ring
        _ < D * Q + A * (P * A) := by
            have : Q * H < P * A := by omega
            exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left this hA_pos) _
        _ = D * Q + P * A ^ 2 := by ring
    have h8DQ : 8 * (D * Q) < 4 * Q ^ 2 := by
      calc
        8 * (D * Q) = 4 * ((2 * D) * Q) := by ring
        _ < 4 * (Q * Q) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h2D_lt_Q hQ_pos)
            (by decide)
        _ = 4 * Q ^ 2 := by ring
    have h8PA2 : 8 * (P * A ^ 2) < Q ^ 2 := by
      have h1 : 1 ≤ D ^ 6 * A := Nat.mul_pos (pow_pos hD_pos 6) hA_pos
      calc
        8 * (P * A ^ 2) = 1 * (8 * P * A ^ 2) := by ring
        _ ≤ (D ^ 6 * A) * (8 * P * A ^ 2) := Nat.mul_le_mul_right _ h1
        _ = 8 * D ^ 6 * P * A ^ 3 := by ring
        _ < Q ^ 2 := h8D6PA3_lt_Q2
    have htot : 8 * Q ^ 2 < 8 * (D * Q) + 8 * (P * A ^ 2) := by
      have := Nat.mul_lt_mul_of_pos_left hQ2_lt (by decide : 0 < 8)
      rwa [mul_add] at this
    omega
  · -- Subcase W2: `w < Q`
    rw [min_eq_right (le_of_lt hwQ)] at hmin_le
    have hPH_ub : P + H ≤ D ^ 2 * A + D * A ^ 2 * H := by
      calc
        P + H = D * A * w := hPH_eq
        _ ≤ D * A * (D + A * H) := Nat.mul_le_mul_left (D * A) hmin_le
        _ = D ^ 2 * A + D * A ^ 2 * H := by ring
    rcases le_or_gt (A ^ 3) (4 * D ^ 4 * P) with hA3_le | hA3_gt
    · -- Subcase W2a: `A ^ 3 ≤ 4 * D ^ 4 * P`
      have h8D2A : 8 * D ^ 2 * A < P := by
        have hD26 : D ^ 2 ≤ D ^ 6 := Nat.pow_le_pow_right hD_pos (by decide)
        calc
          8 * D ^ 2 * A ≤ 8 * D ^ 6 * A := by
            have := Nat.mul_le_mul_left 8 hD26
            exact Nat.mul_le_mul_right A this
          _ < P := h8D6A_lt_P
      have h8DA2H : 8 * D * A ^ 2 * H < 7 * P := by
        refine lt_of_pow_lt_pow_nat (k := 2) ?_
        have hmul : (8 * D * A ^ 2 * H) ^ 2 * D ^ 6 < (7 * P) ^ 2 * D ^ 6 := by
          calc
            (8 * D * A ^ 2 * H) ^ 2 * D ^ 6
              = (8 * D ^ 6 * A * H ^ 2) * (8 * D ^ 2 * A ^ 3) := by ring
            _ < P * (8 * D ^ 2 * A ^ 3) :=
                Nat.mul_lt_mul_of_pos_right h8D6AH2_lt_P
                  (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hD_pos 2)) (pow_pos hA_pos 3))
            _ ≤ P * (8 * D ^ 2 * (4 * D ^ 4 * P)) :=
                Nat.mul_le_mul_left P (Nat.mul_le_mul_left (8 * D ^ 2) hA3_le)
            _ = 32 * (P ^ 2 * D ^ 6) := by ring
            _ < 49 * (P ^ 2 * D ^ 6) :=
                Nat.mul_lt_mul_of_pos_right (by decide)
                  (Nat.mul_pos (pow_pos hP_pos 2) (pow_pos hD0 6))
            _ = (7 * P) ^ 2 * D ^ 6 := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have h8PH : 8 * (P + H) < 8 * P := by
        calc
          8 * (P + H) ≤ 8 * (D ^ 2 * A + D * A ^ 2 * H) := Nat.mul_le_mul_left 8 hPH_ub
          _ = 8 * D ^ 2 * A + 8 * D * A ^ 2 * H := by ring
          _ < P + 7 * P := Nat.add_lt_add h8D2A h8DA2H
          _ = 8 * P := by ring
      omega
    · -- Subcase W2b: `4 * D ^ 4 * P < A ^ 3`
      have h2D_lt_A : 2 * D < A := by
        refine lt_of_pow_lt_pow_nat (k := 3) ?_
        have hD34 : D ^ 3 ≤ D ^ 4 := Nat.pow_le_pow_right hD_pos (by decide)
        calc
          (2 * D) ^ 3 = 8 * D ^ 3 := by ring
          _ ≤ 8 * D ^ 4 := Nat.mul_le_mul_left 8 hD34
          _ < 12 * D ^ 4 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hD0 4)
          _ = 4 * D ^ 4 * 3 := by ring
          _ ≤ 4 * D ^ 4 * P := Nat.mul_le_mul_left (4 * D ^ 4) hP3
          _ < A ^ 3 := hA3_gt
      have hD2w_lt_P : D ^ 2 * w < P := by
        have hmul : (D ^ 2 * w) * A < P * A := by
          calc
            (D ^ 2 * w) * A = D * (D * A * w) := by ring
            _ = D * (P + H) := by rw [← hPH_eq]
            _ < D * (2 * P) := Nat.mul_lt_mul_of_pos_left (by omega) hD_pos
            _ = P * (2 * D) := by ring
            _ < P * A := Nat.mul_lt_mul_of_pos_left h2D_lt_A hP_pos
        exact Nat.lt_of_mul_lt_mul_right hmul
      have h5D5P_lt_Q : 5 * D ^ 5 * P < Q := by
        refine lt_of_pow_lt_pow_nat (k := 2) ?_
        calc
          (5 * D ^ 5 * P) ^ 2 = 25 * (D ^ 10 * P ^ 2) := by ring
          _ < 32 * (D ^ 10 * P ^ 2) :=
              Nat.mul_lt_mul_of_pos_right (by decide)
                (Nat.mul_pos (pow_pos hD0 10) (pow_pos hP_pos 2))
          _ = 8 * D ^ 6 * P * (4 * D ^ 4 * P) := by ring
          _ < 8 * D ^ 6 * P * A ^ 3 :=
              Nat.mul_lt_mul_of_pos_left hA3_gt
                (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hD0 6)) hP_pos)
          _ < Q ^ 2 := h8D6PA3_lt_Q2
      have hP_lt_u : P < u := by
        have hmul : D * P < D * u := by
          have hD15 : D ≤ D ^ 5 := by
            calc D = D ^ 1 := (pow_one D).symm
              _ ≤ D ^ 5 := Nat.pow_le_pow_right hD_pos (by decide)
          calc
            D * P ≤ 5 * D ^ 5 * P := by nlinarith
            _ < Q := h5D5P_lt_Q
            _ < Q + A := by omega
            _ = D * u := hDu.symm
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hP_le_u' : p ^ (a' + 1) ≤ p ^ da := by rw [← hP_def, ← hu_def]; exact le_of_lt hP_lt_u
      obtain ⟨ku, hPu_pow, _⟩ := pow_factor_of_le (by omega : 2 ≤ p) hP_le_u'
      have hP_dvd_u : P ∣ u := ⟨p ^ ku, by rw [hu_def, hP_def]; exact hPu_pow⟩
      -- Identity: `u * H + 1 = A ^ 2 * w`
      have huH_id : u * H + 1 = A ^ 2 * w := by
        have hmul : D * (u * H + 1) = D * (A ^ 2 * w) := by
          calc
            D * (u * H + 1) = (D * u) * H + D := by ring
            _ = (Q + A) * H + D := by rw [hDu]
            _ = (Q * H + D) + A * H := by ring
            _ = P * A + A * H := by rw [hQH_eq]
            _ = A * (P + H) := by ring
            _ = A * (D * A * w) := by rw [hPH_eq]
            _ = D * (A ^ 2 * w) := by ring
        exact Nat.eq_of_mul_eq_mul_left hD_pos hmul
      -- `(P : ℤ) ∣ (H : ℤ) ^ 2 - (D : ℤ) ^ 2 * w`
      have hP_dvd_diff : (P : ℤ) ∣ (H : ℤ) ^ 2 - (D : ℤ) ^ 2 * (w : ℤ) := by
        rcases hP_dvd_u with ⟨u₀, hu₀⟩
        refine ⟨(D : ℤ) ^ 2 * (w : ℤ) * (u₀ : ℤ) * (H : ℤ) - 2 * (D : ℤ) * (A : ℤ) * (w : ℤ) + (P : ℤ), ?_⟩
        have hz1 : (P : ℤ) + (H : ℤ) = (D : ℤ) * (A : ℤ) * (w : ℤ) := by exact_mod_cast hPH_eq
        have hz2 : (u : ℤ) * (H : ℤ) + 1 = (A : ℤ) ^ 2 * (w : ℤ) := by exact_mod_cast huH_id
        have hz3 : (u : ℤ) = (P : ℤ) * (u₀ : ℤ) := by exact_mod_cast hu₀
        have hHz : (H : ℤ) = (D : ℤ) * (A : ℤ) * (w : ℤ) - (P : ℤ) := by linarith
        have hAw : (A : ℤ) ^ 2 * (w : ℤ) - 1 = (u : ℤ) * (H : ℤ) := by linarith
        calc
          (H : ℤ) ^ 2 - (D : ℤ) ^ 2 * (w : ℤ)
            = ((D : ℤ) * (A : ℤ) * (w : ℤ) - (P : ℤ)) ^ 2 - (D : ℤ) ^ 2 * (w : ℤ) := by
                rw [hHz]
          _ = (D : ℤ) ^ 2 * (w : ℤ) * ((A : ℤ) ^ 2 * (w : ℤ) - 1) -
                2 * (D : ℤ) * (A : ℤ) * (w : ℤ) * (P : ℤ) + (P : ℤ) ^ 2 := by ring
          _ = (D : ℤ) ^ 2 * (w : ℤ) * ((u : ℤ) * (H : ℤ)) -
                2 * (D : ℤ) * (A : ℤ) * (w : ℤ) * (P : ℤ) + (P : ℤ) ^ 2 := by rw [hAw]
          _ = (D : ℤ) ^ 2 * (w : ℤ) * ((P : ℤ) * (u₀ : ℤ) * (H : ℤ)) -
                2 * (D : ℤ) * (A : ℤ) * (w : ℤ) * (P : ℤ) + (P : ℤ) ^ 2 := by rw [hz3]
          _ = (P : ℤ) * ((D : ℤ) ^ 2 * (w : ℤ) * (u₀ : ℤ) * (H : ℤ) -
                2 * (D : ℤ) * (A : ℤ) * (w : ℤ) + (P : ℤ)) := by ring
      have hH2_eq : H ^ 2 = D ^ 2 * w := by
        have hdvd' : (P : ℤ) ∣ ((H ^ 2 : ℕ) : ℤ) - ((D ^ 2 * w : ℕ) : ℤ) := by
          simpa only [Nat.cast_pow, Nat.cast_mul] using hP_dvd_diff
        exact eq_of_int_dvd_sub_of_lt hH2_lt_P hD2w_lt_P hdvd'
      have hq_dvd_H : q ∣ H :=
        hq.dvd_of_dvd_pow (by rw [hH2_eq]; exact dvd_mul_of_dvd_right hq_dvd_w (D ^ 2))
      have hq_dvd_P : q ∣ P := by
        have h1 : q ∣ P + H := by rw [hPH_eq]; exact dvd_mul_of_dvd_right hq_dvd_w (D * A)
        exact (Nat.dvd_add_left hq_dvd_H).mp h1
      have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow (by rwa [← hP_def])
      exact hpq (((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p).symm)

/-- Narrow branch (`v ≤ Q`) of Deng's coupled estimate: derives `False` from
`64 * D ^ 3 * P ^ 4 * Q < v ^ 3` and `¬ (p ∣ D)`. -/
private theorem deng_coupled_narrow_false
    {p q a' e' da de u v P Q A B D : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hP_def : P = p ^ (a' + 1)) (hQ_def : Q = q ^ (e' + 1))
    (hu_def : u = p ^ da) (hv_def : v = q ^ de)
    (hA_pos : 1 ≤ A) (hD_pos : 1 ≤ D)
    (hPu_eq : A * v + 1 = P * u)
    (hDu : D * u = Q + A) (hDv : D * v = P + B)
    (hPQ_eq : A * B + D = P * Q)
    (hDu_ub : D * u < 2 * Q)
    (hp_ndvd_D : ¬ (p ∣ D))
    (hcontra : 64 * D ^ 3 * P ^ 4 * Q < v ^ 3)
    (hnarrow : v ≤ Q) : False := by
  have hP3 : 3 ≤ P := by
    rw [hP_def]
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (a' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hP_pos : 0 < P := by omega
  have hD0 : 0 < D := by omega
  have hv_pos : 0 < v := by rw [hv_def]; exact pow_pos (by omega) _
  have hp_dvd_P : p ∣ P := by rw [hP_def]; exact dvd_pow_self p (by omega)
  -- Write `Q = v * w` with `w = q ^ kw`
  have hv_le_Q : q ^ de ≤ q ^ (e' + 1) := by rw [← hv_def, ← hQ_def]; exact hnarrow
  obtain ⟨kw, hQv_pow, _⟩ := pow_factor_of_le (by omega : 2 ≤ q) hv_le_Q
  set w := q ^ kw
  have hQv : Q = v * w := by rw [hQ_def, hv_def]; exact hQv_pow
  have hw_pos : 1 ≤ w := Nat.one_le_pow kw q (by omega)
  -- `64 * D ^ 3 * P ^ 4 * w < v ^ 2` and `64 * D ^ 3 * P ^ 4 < v ^ 2`
  have h64w_lt_v2 : 64 * D ^ 3 * P ^ 4 * w < v ^ 2 := by
    have hmul : (64 * D ^ 3 * P ^ 4 * w) * v < v ^ 2 * v := by
      calc
        (64 * D ^ 3 * P ^ 4 * w) * v = 64 * D ^ 3 * P ^ 4 * (v * w) := by ring
        _ = 64 * D ^ 3 * P ^ 4 * Q := by rw [← hQv]
        _ < v ^ 3 := hcontra
        _ = v ^ 2 * v := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h64_lt_v2 : 64 * D ^ 3 * P ^ 4 < v ^ 2 := by
    calc
      64 * D ^ 3 * P ^ 4 = 64 * D ^ 3 * P ^ 4 * 1 := (mul_one _).symm
      _ ≤ 64 * D ^ 3 * P ^ 4 * w := Nat.mul_le_mul_left _ hw_pos
      _ < v ^ 2 := h64w_lt_v2
  -- `P < u`, hence `P ∣ u`
  have hP_lt_u : P < u := by
    have hv_lt_Pu : v < P * u := by
      have : v ≤ A * v := Nat.le_mul_of_pos_left v hA_pos
      omega
    have hP2_lt_Pu : P ^ 2 < P * u := by
      refine lt_of_pow_lt_pow_nat (k := 2) ?_
      have hD3 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD_pos
      calc
        (P ^ 2) ^ 2 = 1 * P ^ 4 := by ring
        _ ≤ 1 * (D ^ 3 * P ^ 4) := Nat.mul_le_mul_left 1 (Nat.le_mul_of_pos_left (P ^ 4) hD3)
        _ < 64 * (D ^ 3 * P ^ 4) :=
            Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (pow_pos hD0 3) (pow_pos hP_pos 4))
        _ = 64 * D ^ 3 * P ^ 4 := by ring
        _ < v ^ 2 := h64_lt_v2
        _ < (P * u) ^ 2 := Nat.pow_lt_pow_left hv_lt_Pu (by decide)
    have : P * P < P * u := by simpa only [sq] using hP2_lt_Pu
    exact Nat.lt_of_mul_lt_mul_left this
  have hP_le_u' : p ^ (a' + 1) ≤ p ^ da := by rw [← hP_def, ← hu_def]; exact le_of_lt hP_lt_u
  obtain ⟨ku, hPu_pow, _⟩ := pow_factor_of_le (by omega : 2 ≤ p) hP_le_u'
  set u₀ := p ^ ku
  have hu_eq_Pu0 : u = P * u₀ := by rw [hu_def, hP_def]; exact hPu_pow
  -- Key identity: `v * (D * A) + D = P * A + v * (P * w)`
  have hvDA_id : v * (D * A) + D = P * A + v * (P * w) := by
    calc
      v * (D * A) + D = A * (D * v) + D := by ring
      _ = A * (P + B) + D := by rw [hDv]
      _ = P * A + (A * B + D) := by ring
      _ = P * A + P * Q := by rw [hPQ_eq]
      _ = P * A + v * (P * w) := by rw [hQv]; ring
  have hD_lt_v : D < v := by
    refine lt_of_pow_lt_pow_nat (k := 2) ?_
    have hD23 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD_pos (by decide)
    have hP4 : 1 ≤ P ^ 4 := Nat.one_le_pow 4 P (by omega)
    calc
      D ^ 2 ≤ D ^ 3 := hD23
      _ ≤ D ^ 3 * P ^ 4 := Nat.le_mul_of_pos_right (D ^ 3) hP4
      _ = 1 * (D ^ 3 * P ^ 4) := (one_mul _).symm
      _ < 64 * (D ^ 3 * P ^ 4) :=
          Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (pow_pos hD0 3) (pow_pos hP_pos 4))
      _ = 64 * D ^ 3 * P ^ 4 := by ring
      _ < v ^ 2 := h64_lt_v2
  have hPw_lt_DA : P * w < D * A := by
    by_contra hle
    have hle' : D * A ≤ P * w := Nat.le_of_not_lt hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · rw [heq] at hvDA_id
      have hD_eq : D = P * A := by omega
      exact hp_ndvd_D (by rw [hD_eq]; exact dvd_mul_of_dvd_left hp_dvd_P A)
    · have h1 : P * A + v * (P * w - D * A) = D := by
        zify [le_of_lt hlt] at hvDA_id ⊢
        linarith
      have h2 : v ≤ v * (P * w - D * A) := Nat.le_mul_of_pos_right v (by omega)
      omega
  set H := D * A - P * w
  have hH_pos : 1 ≤ H := by omega
  have hPwH_eq : P * w + H = D * A := by omega
  have hvH_eq : v * H + D = P * A := by
    have h1 : v * (P * w + H) + D = P * A + v * (P * w) := by rw [hPwH_eq]; exact hvDA_id
    linarith
  -- `D * A < 2 * P * w` and `D * v * H < 2 * P ^ 2 * w`
  have hDA_lt : D * A < 2 * P * w := by
    have hmul : (D * A) * v < (2 * P * w) * v := by
      calc
        (D * A) * v = D * (A * v) := by ring
        _ < D * (P * u) := Nat.mul_lt_mul_of_pos_left (by omega : A * v < P * u) hD_pos
        _ = P * (D * u) := by ring
        _ < P * (2 * Q) := Nat.mul_lt_mul_of_pos_left hDu_ub hP_pos
        _ = P * (2 * (v * w)) := by rw [hQv]
        _ = (2 * P * w) * v := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hDvH_lt : D * v * H < 2 * P ^ 2 * w := by
    calc
      D * v * H = D * (v * H) := by ring
      _ < D * (P * A) := Nat.mul_lt_mul_of_pos_left (by omega : v * H < P * A) hD_pos
      _ = P * (D * A) := by ring
      _ < P * (2 * P * w) := Nat.mul_lt_mul_of_pos_left hDA_lt hP_pos
      _ = 2 * P ^ 2 * w := by ring
  -- Eliminate `w = 1`
  have hw_gt1 : 1 < w := by
    by_contra hle
    have hw1 : w = 1 := by omega
    rw [hw1, mul_one] at hDvH_lt
    have hv_lt : v < 2 * P ^ 2 := by
      have h1 : v ≤ D * v * H := by
        calc v = 1 * v * 1 := by ring
          _ ≤ D * v * H := Nat.mul_le_mul (Nat.mul_le_mul_right v hD_pos) hH_pos
      omega
    have hv2_lt : v ^ 2 < 4 * P ^ 4 := by
      calc
        v ^ 2 < (2 * P ^ 2) ^ 2 := Nat.pow_lt_pow_left hv_lt (by decide)
        _ = 4 * P ^ 4 := by ring
    have h4_lt : 4 * P ^ 4 < 64 * D ^ 3 * P ^ 4 := by
      have hD3 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD_pos
      calc
        4 * P ^ 4 < 64 * P ^ 4 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hP_pos 4)
        _ = 64 * 1 * P ^ 4 := by ring
        _ ≤ 64 * D ^ 3 * P ^ 4 := Nat.mul_le_mul_right (P ^ 4) (Nat.mul_le_mul_left 64 hD3)
    omega
  -- `32 * D ^ 4 * P ^ 2 * H < v`
  have h32_lt_v : 32 * D ^ 4 * P ^ 2 * H < v := by
    have hmul : (32 * D ^ 4 * P ^ 2 * H) * v ^ 2 < v * v ^ 2 := by
      calc
        (32 * D ^ 4 * P ^ 2 * H) * v ^ 2
          = (32 * D ^ 3 * P ^ 2 * v) * (D * v * H) := by ring
        _ < (32 * D ^ 3 * P ^ 2 * v) * (2 * P ^ 2 * w) :=
            Nat.mul_lt_mul_of_pos_left hDvH_lt
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hD_pos 3))
                (pow_pos hP_pos 2)) hv_pos)
        _ = 64 * D ^ 3 * P ^ 4 * (v * w) := by ring
        _ = 64 * D ^ 3 * P ^ 4 * Q := by rw [← hQv]
        _ < v ^ 3 := hcontra
        _ = v * v ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Exact identity: `D * v * H + D ^ 2 = P ^ 2 * w + P * H`
  have hDvH_id : D * v * H + D ^ 2 = P ^ 2 * w + P * H := by
    calc
      D * v * H + D ^ 2 = D * (v * H + D) := by ring
      _ = D * (P * A) := by rw [hvH_eq]
      _ = P * (D * A) := by ring
      _ = P * (P * w + H) := by rw [← hPwH_eq]
      _ = P ^ 2 * w + P * H := by ring
  -- Split N1 (`v ≤ w`) vs N2 (`w < v`)
  rcases le_or_gt v w with hvw_le | hwv_lt
  · -- Subcase N1: `v ≤ w`, hence `v ∣ w`
    have hv_le_w' : q ^ de ≤ q ^ kw := by rw [← hv_def]; exact hvw_le
    obtain ⟨k, hk, _⟩ := pow_factor_of_le (by omega : 2 ≤ q) hv_le_w'
    have hv_dvd_w : v ∣ w := ⟨q ^ k, by dsimp only [w]; rw [hv_def]; exact hk⟩
    have hv_dvd_diff : (v : ℤ) ∣ ((P * H : ℕ) : ℤ) - ((D ^ 2 : ℕ) : ℤ) := by
      rcases hv_dvd_w with ⟨c, hc⟩
      refine ⟨(D : ℤ) * H - P ^ 2 * c, ?_⟩
      have hz1 : (D : ℤ) * v * H + D ^ 2 = P ^ 2 * w + P * H := by exact_mod_cast hDvH_id
      have hz2 : (w : ℤ) = v * c := by exact_mod_cast hc
      rw [Nat.cast_mul, Nat.cast_pow]
      rw [hz2] at hz1
      linarith
    have hPH_lt_v : P * H < v := by
      have h1 : P * H ≤ 32 * D ^ 4 * P ^ 2 * H := by
        have : 1 ≤ 32 * D ^ 4 * P :=
          Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hD0 4)) hP_pos
        calc
          P * H = 1 * (P * H) := (one_mul _).symm
          _ ≤ (32 * D ^ 4 * P) * (P * H) := Nat.mul_le_mul_right _ this
          _ = 32 * D ^ 4 * P ^ 2 * H := by ring
      omega
    have hD2_lt_v : D ^ 2 < v := by
      have h1 : 64 * D ^ 3 * P ^ 4 < v := by
        have hmul : (64 * D ^ 3 * P ^ 4) * v < v * v := by
          calc
            (64 * D ^ 3 * P ^ 4) * v ≤ 64 * D ^ 3 * P ^ 4 * w :=
              Nat.mul_le_mul_left _ hvw_le
            _ < v ^ 2 := h64w_lt_v2
            _ = v * v := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hD23 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD_pos (by decide)
      have hP4 : 1 ≤ P ^ 4 := Nat.one_le_pow 4 P (by omega)
      calc
        D ^ 2 ≤ D ^ 3 := hD23
        _ ≤ D ^ 3 * P ^ 4 := Nat.le_mul_of_pos_right (D ^ 3) hP4
        _ = 1 * (D ^ 3 * P ^ 4) := (one_mul _).symm
        _ < 64 * (D ^ 3 * P ^ 4) :=
            Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (pow_pos hD0 3) (pow_pos hP_pos 4))
        _ = 64 * D ^ 3 * P ^ 4 := by ring
        _ < v := h1
    have hPH_eq_D2 : P * H = D ^ 2 := eq_of_int_dvd_sub_of_lt hPH_lt_v hD2_lt_v hv_dvd_diff
    have hp_dvd_D2 : p ∣ D ^ 2 := by rw [← hPH_eq_D2]; exact dvd_mul_of_dvd_left hp_dvd_P H
    exact hp_ndvd_D (hp.dvd_of_dvd_pow hp_dvd_D2)
  · -- Subcase N2: `w < v`, hence `v = w * t` with `t = q ^ kt`, `q ≤ t`
    have hw_le_v' : q ^ kw ≤ q ^ de := by rw [← hv_def]; exact le_of_lt hwv_lt
    obtain ⟨kt, hvw_pow, hkt_info⟩ := pow_factor_of_le (by omega : 2 ≤ q) hw_le_v'
    set t := q ^ kt
    have hv_eq_wt : v = w * t := by dsimp only [w, t]; rw [hv_def]; exact hvw_pow
    have ⟨_, _, hq_le_t⟩ := hkt_info (by rw [← hv_def]; exact hwv_lt)
    have ht_pos : 0 < t := by omega
    have h64_lt_wt2 : 64 * D ^ 3 * P ^ 4 < w * t ^ 2 := by
      have hmul : (64 * D ^ 3 * P ^ 4) * w < (w * t ^ 2) * w := by
        calc
          (64 * D ^ 3 * P ^ 4) * w = 64 * D ^ 3 * P ^ 4 * w := rfl
          _ < v ^ 2 := h64w_lt_v2
          _ = (w * t) ^ 2 := by rw [hv_eq_wt]
          _ = (w * t ^ 2) * w := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    -- Prove `D ^ 2 < P * H`
    have hD2_lt_PH : D ^ 2 < P * H := by
      by_contra hle
      have hle' : P * H ≤ D ^ 2 := Nat.le_of_not_lt hle
      rcases eq_or_lt_of_le hle' with heq | hlt
      · have hp_dvd_D2 : p ∣ D ^ 2 := by rw [← heq]; exact dvd_mul_of_dvd_left hp_dvd_P H
        exact hp_ndvd_D (hp.dvd_of_dvd_pow hp_dvd_D2)
      · have hsub_id : D * w * t * H + (D ^ 2 - P * H) = P ^ 2 * w := by
          rw [hv_eq_wt] at hDvH_id
          have hre : D * (w * t) * H = D * w * t * H := by ring
          rw [hre] at hDvH_id
          omega
        have hw_dvd : w ∣ D ^ 2 - P * H := by
          have h1 : w ∣ D * w * t * H + (D ^ 2 - P * H) := by
            rw [hsub_id]; exact dvd_mul_left w (P ^ 2)
          have h2 : w ∣ D * w * t * H := ⟨D * t * H, by ring⟩
          exact (Nat.dvd_add_right h2).mp h1
        have hw_lt_D2 : w < D ^ 2 := by
          have hPH_pos : 0 < P * H := Nat.mul_pos hP_pos hH_pos
          have := Nat.le_of_dvd (by omega : 0 < D ^ 2 - P * H) hw_dvd
          omega
        have hDtH_lt_P2 : D * t * H < P ^ 2 := by
          have hmul : (D * t * H) * w < P ^ 2 * w := by
            have hre : (D * t * H) * w = D * w * t * H := by ring
            rw [hre]
            omega
          exact Nat.lt_of_mul_lt_mul_right hmul
        have hv_lt_DP2 : v < D * P ^ 2 := by
          have hmul : D * v < D * (D * P ^ 2) := by
            calc
              D * v ≤ D * v * H := Nat.le_mul_of_pos_right _ hH_pos
              _ = (D * t * H) * w := by rw [hv_eq_wt]; ring
              _ < P ^ 2 * w := Nat.mul_lt_mul_of_pos_right hDtH_lt_P2 hw_pos
              _ < P ^ 2 * D ^ 2 := Nat.mul_lt_mul_of_pos_left hw_lt_D2 (pow_pos hP_pos 2)
              _ = D * (D * P ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hv2_lt : v ^ 2 < D ^ 2 * P ^ 4 := by
          calc
            v ^ 2 < (D * P ^ 2) ^ 2 := Nat.pow_lt_pow_left hv_lt_DP2 (by decide)
            _ = D ^ 2 * P ^ 4 := by ring
        have hD23 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD_pos (by decide)
        have hlt64 : D ^ 2 * P ^ 4 < 64 * D ^ 3 * P ^ 4 := by
          calc
            D ^ 2 * P ^ 4 ≤ D ^ 3 * P ^ 4 := Nat.mul_le_mul_right (P ^ 4) hD23
            _ = 1 * (D ^ 3 * P ^ 4) := (one_mul _).symm
            _ < 64 * (D ^ 3 * P ^ 4) :=
                Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (pow_pos hD0 3) (pow_pos hP_pos 4))
            _ = 64 * D ^ 3 * P ^ 4 := by ring
        omega
    -- Define `J := D * t * H - P ^ 2`
    have hP2_lt_DtH : P ^ 2 < D * t * H := by
      have hmul : P ^ 2 * w < (D * t * H) * w := by
        rw [hv_eq_wt] at hDvH_id
        have : D * (w * t) * H = (D * t * H) * w := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    set J := D * t * H - P ^ 2
    have hJ_pos : 1 ≤ J := by omega
    have hP2J_eq : P ^ 2 + J = D * t * H := by omega
    have hD2wJ_eq : D ^ 2 + w * J = P * H := by
      rw [hv_eq_wt] at hDvH_id
      have h1 : D * (w * t) * H = P ^ 2 * w + w * J := by
        calc
          D * (w * t) * H = w * (D * t * H) := by ring
          _ = w * (P ^ 2 + J) := by rw [← hP2J_eq]
          _ = P ^ 2 * w + w * J := by ring
      omega
    -- Identity `u * H + w = A ^ 2`
    have huH_id : u * H + w = A ^ 2 := by
      have hmul : D * (u * H + w) = D * A ^ 2 := by
        calc
          D * (u * H + w) = (D * u) * H + D * w := by ring
          _ = (Q + A) * H + D * w := by rw [hDu]
          _ = (v * w) * H + A * H + D * w := by rw [hQv]; ring
          _ = w * (v * H + D) + A * H := by ring
          _ = w * (P * A) + A * H := by rw [hvH_eq]
          _ = A * (P * w + H) := by ring
          _ = A * (D * A) := by rw [hPwH_eq]
          _ = D * A ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left hD_pos hmul
    -- Double-modulus divisibility: `P * min w t ∣ D ^ 4 + J * H ^ 2`
    have hP_dvd_S : P ∣ D ^ 4 + J * H ^ 2 := by
      rw [← Int.natCast_dvd_natCast]
      set M_int : ℤ := (P : ℤ) * w ^ 2 + 2 * H * w - D ^ 2 * u₀ * H
      have hM_id : (D : ℤ) ^ 2 * w - (H : ℤ) ^ 2 = P * M_int := by
        have hz1 : (P : ℤ) * w + H = D * A := by exact_mod_cast hPwH_eq
        have hz2 : (u : ℤ) * H + w = A ^ 2 := by exact_mod_cast huH_id
        have hz3 : (u : ℤ) = P * u₀ := by exact_mod_cast hu_eq_Pu0
        have hsq : ((P : ℤ) * (w : ℤ) + (H : ℤ)) ^ 2 =
            (D : ℤ) ^ 2 * ((P : ℤ) * (u₀ : ℤ) * (H : ℤ) + (w : ℤ)) := by
          calc
            ((P : ℤ) * (w : ℤ) + (H : ℤ)) ^ 2 = ((D : ℤ) * (A : ℤ)) ^ 2 := by rw [hz1]
            _ = (D : ℤ) ^ 2 * (A : ℤ) ^ 2 := by ring
            _ = (D : ℤ) ^ 2 * ((u : ℤ) * (H : ℤ) + (w : ℤ)) := by rw [← hz2]
            _ = (D : ℤ) ^ 2 * ((P : ℤ) * (u₀ : ℤ) * (H : ℤ) + (w : ℤ)) := by rw [hz3]
        dsimp only [M_int]
        linarith
      refine ⟨(D : ℤ) ^ 2 * (H : ℤ) - (J : ℤ) * M_int, ?_⟩
      have hzD2 : (D : ℤ) ^ 2 + (w : ℤ) * (J : ℤ) = (P : ℤ) * (H : ℤ) := by exact_mod_cast hD2wJ_eq
      push_cast
      calc
        (D : ℤ) ^ 4 + (J : ℤ) * (H : ℤ) ^ 2
          = (D : ℤ) ^ 2 * ((P : ℤ) * (H : ℤ) - (w : ℤ) * (J : ℤ)) + (J : ℤ) * (H : ℤ) ^ 2 := by
              rw [show (P : ℤ) * (H : ℤ) - (w : ℤ) * (J : ℤ) = (D : ℤ) ^ 2 by linarith]; ring
        _ = (P : ℤ) * ((D : ℤ) ^ 2 * (H : ℤ)) -
              (J : ℤ) * ((D : ℤ) ^ 2 * (w : ℤ) - (H : ℤ) ^ 2) := by ring
        _ = (P : ℤ) * ((D : ℤ) ^ 2 * (H : ℤ)) - (J : ℤ) * ((P : ℤ) * M_int) := by rw [hM_id]
        _ = (P : ℤ) * ((D : ℤ) ^ 2 * (H : ℤ) - (J : ℤ) * M_int) := by ring
    have hmin_dvd_S : min w t ∣ D ^ 4 + J * H ^ 2 := by
      rw [← Int.natCast_dvd_natCast]
      have hident : ((D ^ 4 + J * H ^ 2 : ℕ) : ℤ) =
          (t : ℤ) * ((D : ℤ) * (H : ℤ) ^ 3) +
            (w : ℤ) * ((w : ℤ) * (J : ℤ) ^ 2 - 2 * (P : ℤ) * (H : ℤ) * (J : ℤ)) := by
        have hzD2 : (D : ℤ) ^ 2 + (w : ℤ) * (J : ℤ) = (P : ℤ) * (H : ℤ) := by
          exact_mod_cast hD2wJ_eq
        have hzP2 : (P : ℤ) ^ 2 + (J : ℤ) = (D : ℤ) * (t : ℤ) * (H : ℤ) := by
          exact_mod_cast hP2J_eq
        push_cast
        calc
          (D : ℤ) ^ 4 + (J : ℤ) * (H : ℤ) ^ 2
            = ((P : ℤ) * (H : ℤ) - (w : ℤ) * (J : ℤ)) ^ 2 + (J : ℤ) * (H : ℤ) ^ 2 := by
                rw [show (P : ℤ) * (H : ℤ) - (w : ℤ) * (J : ℤ) = (D : ℤ) ^ 2 by linarith]; ring
          _ = ((P : ℤ) ^ 2 + (J : ℤ)) * (H : ℤ) ^ 2 -
                2 * (P : ℤ) * (H : ℤ) * (w : ℤ) * (J : ℤ) + (w : ℤ) ^ 2 * (J : ℤ) ^ 2 := by ring
          _ = ((D : ℤ) * (t : ℤ) * (H : ℤ)) * (H : ℤ) ^ 2 -
                2 * (P : ℤ) * (H : ℤ) * (w : ℤ) * (J : ℤ) + (w : ℤ) ^ 2 * (J : ℤ) ^ 2 := by
                rw [hzP2]
          _ = (t : ℤ) * ((D : ℤ) * (H : ℤ) ^ 3) +
                (w : ℤ) * ((w : ℤ) * (J : ℤ) ^ 2 - 2 * (P : ℤ) * (H : ℤ) * (J : ℤ)) := by ring
      rw [hident]
      have hmin_dvd_w : ((min w t : ℕ) : ℤ) ∣ (w : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        rcases le_total w t with hwt | htw
        · rw [min_eq_left hwt]
        · rw [min_eq_right htw]
          obtain ⟨k, hk, _⟩ := pow_factor_of_le (by omega : 2 ≤ q) htw
          exact ⟨q ^ k, hk⟩
      have hmin_dvd_t : ((min w t : ℕ) : ℤ) ∣ (t : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        rcases le_total w t with hwt | htw
        · rw [min_eq_left hwt]
          obtain ⟨k, hk, _⟩ := pow_factor_of_le (by omega : 2 ≤ q) hwt
          exact ⟨q ^ k, hk⟩
        · rw [min_eq_right htw]
      exact dvd_add (dvd_mul_of_dvd_left hmin_dvd_t _) (dvd_mul_of_dvd_left hmin_dvd_w _)
    have hcop_P_min : Nat.Coprime P (min w t) := by
      have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
      rw [hP_def]
      rcases le_total w t with hwt | htw
      · rw [min_eq_left hwt]; exact hcop_pq.pow (a' + 1) kw
      · rw [min_eq_right htw]; exact hcop_pq.pow (a' + 1) kt
    have hPmin_le_S : P * min w t ≤ D ^ 4 + J * H ^ 2 :=
      Nat.le_of_dvd (by positivity) (hcop_P_min.mul_dvd_of_dvd_of_dvd hP_dvd_S hmin_dvd_S)
    -- Shared bound for both N2a and N2b: `D ^ 3 * v ^ 3 * (J * H ^ 2) < 8 * P ^ 7 * w ^ 2`
    have hDv3JH2_lt : D ^ 3 * v ^ 3 * (J * H ^ 2) < 8 * P ^ 7 * w ^ 2 := by
      have hJw_lt_PH : J * w < P * H := by
        have hD2_pos : 0 < D ^ 2 := pow_pos hD0 2
        have : w * J < P * H := by omega
        linarith
      have hcube : D ^ 3 * v ^ 3 * H ^ 3 < 8 * P ^ 6 * w ^ 3 := by
        have h1 : (D * v * H) ^ 3 < (2 * P ^ 2 * w) ^ 3 := Nat.pow_lt_pow_left hDvH_lt (by decide)
        calc
          D ^ 3 * v ^ 3 * H ^ 3 = (D * v * H) ^ 3 := by ring
          _ < (2 * P ^ 2 * w) ^ 3 := h1
          _ = 8 * P ^ 6 * w ^ 3 := by ring
      have hmul : (D ^ 3 * v ^ 3 * (J * H ^ 2)) * w < (8 * P ^ 7 * w ^ 2) * w := by
        calc
          (D ^ 3 * v ^ 3 * (J * H ^ 2)) * w
            = (D ^ 3 * v ^ 3 * H ^ 2) * (J * w) := by ring
          _ < (D ^ 3 * v ^ 3 * H ^ 2) * (P * H) :=
              Nat.mul_lt_mul_of_pos_left hJw_lt_PH
                (Nat.mul_pos (Nat.mul_pos (pow_pos hD0 3) (pow_pos hv_pos 3)) (pow_pos hH_pos 2))
          _ = P * (D ^ 3 * v ^ 3 * H ^ 3) := by ring
          _ < P * (8 * P ^ 6 * w ^ 3) := Nat.mul_lt_mul_of_pos_left hcube hP_pos
          _ = (8 * P ^ 7 * w ^ 2) * w := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    -- Split N2a (`w ≤ t`) vs N2b (`t < w`)
    rcases le_or_gt w t with hwt | htw
    · -- Subcase N2a: `w ≤ t`
      rw [min_eq_left hwt] at hPmin_le_S
      have h4D4_lt : 4 * D ^ 4 < P * w := by
        have hD3v_lt : D ^ 3 * v < 2 * P ^ 3 * w := by
          calc
            D ^ 3 * v = D ^ 2 * (D * v) := by ring
            _ < (P * H) * (D * v) :=
                Nat.mul_lt_mul_of_pos_right hD2_lt_PH (Nat.mul_pos hD0 hv_pos)
            _ = P * (D * v * H) := by ring
            _ < P * (2 * P ^ 2 * w) := Nat.mul_lt_mul_of_pos_left hDvH_lt hP_pos
            _ = 2 * P ^ 3 * w := by ring
        have h16D9_lt : 16 * D ^ 9 < P ^ 2 * w := by
          have hmul : (16 * D ^ 9) * (4 * P ^ 4 * w) < (P ^ 2 * w) * (4 * P ^ 4 * w) := by
            calc
              (16 * D ^ 9) * (4 * P ^ 4 * w)
                = D ^ 6 * (64 * D ^ 3 * P ^ 4 * w) := by ring
              _ < D ^ 6 * v ^ 2 := Nat.mul_lt_mul_of_pos_left h64w_lt_v2 (pow_pos hD0 6)
              _ = (D ^ 3 * v) ^ 2 := by ring
              _ < (2 * P ^ 3 * w) ^ 2 := Nat.pow_lt_pow_left hD3v_lt (by decide)
              _ = (P ^ 2 * w) * (4 * P ^ 4 * w) := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        refine lt_of_pow_lt_pow_nat (k := 2) ?_
        have hD89 : D ^ 8 ≤ D ^ 9 := Nat.pow_le_pow_right hD_pos (by decide)
        have hw12 : w ≤ w ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right w hw_pos
        calc
          (4 * D ^ 4) ^ 2 = 16 * D ^ 8 := by ring
          _ ≤ 16 * D ^ 9 := Nat.mul_le_mul_left 16 hD89
          _ < P ^ 2 * w := h16D9_lt
          _ ≤ P ^ 2 * w ^ 2 := Nat.mul_le_mul_left (P ^ 2) hw12
          _ = (P * w) ^ 2 := by ring
      have h64JH2_lt : 64 * J * H ^ 2 < P * w := by
        have h4096_lt : 4096 * D ^ 15 * (J * H ^ 2) ^ 2 < P ^ 2 * w := by
          have hcube_v2 : (64 * D ^ 3 * P ^ 4 * w) ^ 3 < (v ^ 2) ^ 3 :=
            Nat.pow_lt_pow_left h64w_lt_v2 (by decide)
          have hmul : (4096 * D ^ 15 * (J * H ^ 2) ^ 2) * (64 * P ^ 12 * w ^ 3) <
              (P ^ 2 * w) * (64 * P ^ 12 * w ^ 3) := by
            calc
              (4096 * D ^ 15 * (J * H ^ 2) ^ 2) * (64 * P ^ 12 * w ^ 3)
                = (D ^ 6 * (J * H ^ 2) ^ 2) * (64 * D ^ 3 * P ^ 4 * w) ^ 3 := by ring
              _ < (D ^ 6 * (J * H ^ 2) ^ 2) * (v ^ 2) ^ 3 :=
                  Nat.mul_lt_mul_of_pos_left hcube_v2
                    (Nat.mul_pos (pow_pos hD0 6)
                      (pow_pos (Nat.mul_pos hJ_pos (pow_pos hH_pos 2)) 2))
              _ = (D ^ 3 * v ^ 3 * (J * H ^ 2)) ^ 2 := by ring
              _ < (8 * P ^ 7 * w ^ 2) ^ 2 := Nat.pow_lt_pow_left hDv3JH2_lt (by decide)
              _ = (P ^ 2 * w) * (64 * P ^ 12 * w ^ 3) := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        refine lt_of_pow_lt_pow_nat (k := 2) ?_
        have hD15 : 1 ≤ D ^ 15 := Nat.one_le_pow 15 D hD_pos
        have hw12 : w ≤ w ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right w hw_pos
        calc
          (64 * J * H ^ 2) ^ 2 = 4096 * 1 * (J * H ^ 2) ^ 2 := by ring
          _ ≤ 4096 * D ^ 15 * (J * H ^ 2) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 hD15)
          _ < P ^ 2 * w := h4096_lt
          _ ≤ P ^ 2 * w ^ 2 := Nat.mul_le_mul_left (P ^ 2) hw12
          _ = (P * w) ^ 2 := by ring
      have h64JH2_lt' : 64 * (J * H ^ 2) < P * w := by rwa [← mul_assoc]
      omega
    · -- Subcase N2b: `t < w`
      rw [min_eq_right (le_of_lt htw)] at hPmin_le_S
      have hw_lt_PH : w < P * H := by
        have hD2_pos : 0 < D ^ 2 := pow_pos hD0 2
        have : w ≤ w * J := Nat.le_mul_of_pos_right w hJ_pos
        omega
      have h32P_lt_t : 32 * P < t := by
        have hmul : (32 * P) * (P * H) < t * (P * H) := by
          have hD4 : 1 ≤ D ^ 4 := Nat.one_le_pow 4 D hD_pos
          calc
            (32 * P) * (P * H) = 32 * 1 * P ^ 2 * H := by ring
            _ ≤ 32 * D ^ 4 * P ^ 2 * H :=
                Nat.mul_le_mul_right H (Nat.mul_le_mul_right (P ^ 2) (Nat.mul_le_mul_left 32 hD4))
            _ < v := h32_lt_v
            _ = t * w := by rw [hv_eq_wt]; ring
            _ < t * (P * H) := Nat.mul_lt_mul_of_pos_left hw_lt_PH ht_pos
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hDtH_lt_2P2 : D * t * H < 2 * P ^ 2 := by
        have hmul : (D * t * H) * w < (2 * P ^ 2) * w := by
          calc
            (D * t * H) * w = D * (w * t) * H := by ring
            _ = D * v * H := by rw [← hv_eq_wt]
            _ < 2 * P ^ 2 * w := hDvH_lt
        exact Nat.lt_of_mul_lt_mul_right hmul
      have h16DH_lt_P : 16 * D * H < P := by
        have hmul : (16 * D * H) * (2 * P) < P * (2 * P) := by
          calc
            (16 * D * H) * (2 * P) = (D * H) * (32 * P) := by ring
            _ < (D * H) * t := Nat.mul_lt_mul_of_pos_left h32P_lt_t (Nat.mul_pos hD_pos hH_pos)
            _ = D * t * H := by ring
            _ < 2 * P ^ 2 := hDtH_lt_2P2
            _ = P * (2 * P) := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have h16Dw_lt_P2 : 16 * D * w < P ^ 2 := by
        calc
          16 * D * w < 16 * D * (P * H) :=
            Nat.mul_lt_mul_of_pos_left hw_lt_PH (Nat.mul_pos (by decide) hD_pos)
          _ = P * (16 * D * H) := by ring
          _ < P * P := Nat.mul_lt_mul_of_pos_left h16DH_lt_P hP_pos
          _ = P ^ 2 := by ring
      have h32D2P_lt_t : 32 * D ^ 2 * P < t := by
        refine lt_of_pow_lt_pow_nat (k := 2) ?_
        have hmul : (32 * D ^ 2 * P) ^ 2 * P ^ 2 < t ^ 2 * P ^ 2 := by
          calc
            (32 * D ^ 2 * P) ^ 2 * P ^ 2
              = (16 * D) * (64 * D ^ 3 * P ^ 4) := by ring
            _ < (16 * D) * (w * t ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h64_lt_wt2 (Nat.mul_pos (by decide) hD_pos)
            _ = (16 * D * w) * t ^ 2 := by ring
            _ < P ^ 2 * t ^ 2 := Nat.mul_lt_mul_of_pos_right h16Dw_lt_P2 (pow_pos ht_pos 2)
            _ = t ^ 2 * P ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have h512D4_lt_Pt : 512 * D ^ 4 < P * t := by
        have hD3t_lt : D ^ 3 * t < 2 * P ^ 3 := by
          calc
            D ^ 3 * t = D ^ 2 * (D * t) := by ring
            _ < (P * H) * (D * t) :=
                Nat.mul_lt_mul_of_pos_right hD2_lt_PH (Nat.mul_pos hD_pos ht_pos)
            _ = P * (D * t * H) := by ring
            _ < P * (2 * P ^ 2) := Nat.mul_lt_mul_of_pos_left hDtH_lt_2P2 hP_pos
            _ = 2 * P ^ 3 := by ring
        have h16D4_lt_P2 : 16 * D ^ 4 < P ^ 2 := by
          have hmul : (16 * D ^ 4) * (2 * P) < P ^ 2 * (2 * P) := by
            have hD45 : D ^ 4 ≤ D ^ 5 := Nat.pow_le_pow_right hD_pos (by decide)
            calc
              (16 * D ^ 4) * (2 * P) = 32 * D ^ 4 * P := by ring
              _ ≤ 32 * D ^ 5 * P := Nat.mul_le_mul_right P (Nat.mul_le_mul_left 32 hD45)
              _ = D ^ 3 * (32 * D ^ 2 * P) := by ring
              _ < D ^ 3 * t := Nat.mul_lt_mul_of_pos_left h32D2P_lt_t (pow_pos hD0 3)
              _ < 2 * P ^ 3 := hD3t_lt
              _ = P ^ 2 * (2 * P) := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        have hmul : (512 * D ^ 4) * P < (P * t) * P := by
          calc
            (512 * D ^ 4) * P = (16 * D ^ 4) * (32 * P) := by ring
            _ < P ^ 2 * (32 * P) :=
                Nat.mul_lt_mul_of_pos_right h16D4_lt_P2 (Nat.mul_pos (by decide) hP_pos)
            _ < P ^ 2 * t := Nat.mul_lt_mul_of_pos_left h32P_lt_t (pow_pos hP_pos 2)
            _ = (P * t) * P := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have h8192JH2_lt_Pt : 8192 * J * H ^ 2 < P * t := by
        have h512_lt_v : 512 * P * J * H ^ 2 < v := by
          have hmul : (512 * P * J * H ^ 2) * v ^ 3 < v * v ^ 3 := by
            have hD9 : 1 ≤ D ^ 9 := Nat.one_le_pow 9 D hD_pos
            calc
              (512 * P * J * H ^ 2) * v ^ 3
                = 1 * ((512 * P * J * H ^ 2) * v ^ 3) := (one_mul _).symm
              _ ≤ D ^ 9 * ((512 * P * J * H ^ 2) * v ^ 3) := Nat.mul_le_mul_right _ hD9
              _ = (512 * P * D ^ 6) * (D ^ 3 * v ^ 3 * (J * H ^ 2)) := by ring
              _ < (512 * P * D ^ 6) * (8 * P ^ 7 * w ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hDv3JH2_lt
                    (Nat.mul_pos (Nat.mul_pos (by decide) hP_pos) (pow_pos hD0 6))
              _ = (64 * D ^ 3 * P ^ 4 * w) ^ 2 := by ring
              _ < (v ^ 2) ^ 2 := Nat.pow_lt_pow_left h64w_lt_v2 (by decide)
              _ = v * v ^ 3 := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        have hmul : (8192 * J * H ^ 2) * P < (P * t) * P := by
          calc
            (8192 * J * H ^ 2) * P
              = 16 * (512 * P * J * H ^ 2) := by ring
            _ ≤ (16 * D) * (512 * P * J * H ^ 2) :=
                Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 16 hD_pos)
            _ < (16 * D) * v :=
                Nat.mul_lt_mul_of_pos_left h512_lt_v (Nat.mul_pos (by decide) hD_pos)
            _ = (16 * D * w) * t := by rw [hv_eq_wt]; ring
            _ < P ^ 2 * t := Nat.mul_lt_mul_of_pos_right h16Dw_lt_P2 ht_pos
            _ = (P * t) * P := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have h8192JH2_lt' : 8192 * (J * H ^ 2) < P * t := by rwa [← mul_assoc]
      omega

/-- Sub-Block 3A: 6-line LTE guard proving `¬ (p ∣ D)` under `64 * D ^ 3 * P ^ 4 * Q < v ^ 3`. -/
private theorem deng_lte_not_dvd_D
    {M p q a e a' u v P Q B' A B D : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp_odd : Odd p) (hq_odd : Odd q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (ha'_def : a' = min a ((σ 1 M).factorization p))
    (hu_def : u = p ^ (a - a')) (hP_def : P = p ^ (a' + 1))
    (hQv_eq_pow : Q * v = q ^ (e + 1))
    (hvp_eq : (σ 1 M).factorization p + (σ 1 (q ^ e)).factorization p = a)
    (hB'_eq : σ 1 (q ^ e) = u * B')
    (hB'_pos : 1 ≤ B') (hA_pos : 1 ≤ A) (hD_pos : 1 ≤ D)
    (hB_def : B = (q - 1) * B')
    (hPu_eq : A * v + 1 = P * u) (hPQ_eq : A * B + D = P * Q)
    (hcontra : 64 * D ^ 3 * P ^ 4 * Q < v ^ 3) : ¬ (p ∣ D) := by
  intro hp_dvd_D
  have hu_pos : 0 < u := by rw [hu_def]; exact pow_pos hp.pos _
  have hP_pos : 0 < P := by rw [hP_def]; exact pow_pos hp.pos _
  have hQ_pos : 0 < Q := by
    by_contra h0
    have hQ0 : Q = 0 := by omega
    rw [hQ0, zero_mul] at hQv_eq_pow
    have : 0 < q ^ (e + 1) := pow_pos hq.pos _
    omega
  have hu_gt1 : 1 < u := by
    by_contra hle
    have hu1 : u = 1 := by omega
    rw [hu1, mul_one] at hPu_eq
    have hv_lt_P : v < P := by
      have : v ≤ A * v := Nat.le_mul_of_pos_left v hA_pos
      omega
    have hv3_lt : v ^ 3 < P ^ 3 := Nat.pow_lt_pow_left hv_lt_P (by decide)
    have hP3_le : P ^ 3 ≤ 64 * D ^ 3 * P ^ 4 * Q := by
      have h1 : 1 ≤ 64 * D ^ 3 * P * Q :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hD_pos 3)) hP_pos) hQ_pos
      calc
        P ^ 3 = P ^ 3 * 1 := (mul_one _).symm
        _ ≤ P ^ 3 * (64 * D ^ 3 * P * Q) := Nat.mul_le_mul_left _ h1
        _ = 64 * D ^ 3 * P ^ 4 * Q := by ring
    omega
  have ha'_lt : a' < a := by
    by_contra hge
    have h0 : a - a' = 0 := by omega
    have hu1 : u = 1 := by rw [hu_def, h0, pow_zero]
    omega
  have ha'_eq : a' = (σ 1 M).factorization p := by
    rw [ha'_def] at ha'_lt ⊢
    have hlt : (σ 1 M).factorization p < a := by omega
    exact min_eq_right (le_of_lt hlt)
  have hB'_ne : B' ≠ 0 := by omega
  have hp_ndvd_B' : ¬ (p ∣ B') := by
    have hvB' : B'.factorization p = 0 := by
      have h1 : (σ 1 (q ^ e)).factorization p = (a - a') + B'.factorization p := by
        rw [hB'_eq, Nat.factorization_mul hu_pos.ne' hB'_ne, hu_def]
        simp only [FunLike.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
      omega
    intro hd
    have : 1 ≤ B'.factorization p := (hp.dvd_iff_one_le_factorization hB'_ne).mp hd
    omega
  have hp_dvd_P : p ∣ P := by rw [hP_def]; exact dvd_pow_self p (by omega)
  have hp_ndvd_A : ¬ (p ∣ A) := by
    intro hd
    have h1 : p ∣ A * v := dvd_mul_of_dvd_left hd v
    have h2 : p ∣ A * v + 1 := by rw [hPu_eq]; exact dvd_mul_of_dvd_left hp_dvd_P u
    have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
    have := Nat.le_of_dvd (by decide) h3
    omega
  have hp_dvd_AB : p ∣ A * B := by
    have h1 : p ∣ A * B + D := by rw [hPQ_eq]; exact dvd_mul_of_dvd_left hp_dvd_P Q
    exact (Nat.dvd_add_left hp_dvd_D).mp h1
  have hp_dvd_B : p ∣ B := (hp.dvd_mul.mp hp_dvd_AB).resolve_left hp_ndvd_A
  have hp_dvd_q1 : p ∣ q - 1 := by
    rw [hB_def] at hp_dvd_B
    exact (hp.dvd_mul.mp hp_dvd_B).resolve_right hp_ndvd_B'
  have hq7 : 7 ≤ q := by
    rcases hp_dvd_q1 with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_even : Even k := by
      have hq1_ev : Even (q - 1) := by
        have := Nat.odd_iff.mp hq_odd
        exact Nat.even_iff.mpr (by omega)
      rw [hk, Nat.even_mul] at hq1_ev
      exact hq1_ev.resolve_left (Nat.not_even_iff_odd.mpr hp_odd)
    rcases hk_even with ⟨m, hm⟩
    have hk2 : 2 ≤ k := by omega
    have h6 : 6 ≤ p * k := by
      calc 6 = 3 * 2 := by norm_num
        _ ≤ p * k := Nat.mul_le_mul hp3 hk2
    omega
  -- Lifting the exponent: `u ∣ e + 1`
  have hp_ndvd_q : ¬ (p ∣ q) := fun hd ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hlte := Nat.emultiplicity_pow_sub_pow hp hp_odd hp_dvd_q1 hp_ndvd_q (e + 1)
  rw [one_pow] at hlte
  have hqpow_sub : q ^ (e + 1) - 1 = (q - 1) * (u * B') := by
    have hgeom := pred_mul_sigma_prime_pow hq e
    rw [hB'_eq] at hgeom
    omega
  rw [hqpow_sub, emultiplicity_mul hp.prime, emultiplicity_mul hp.prime] at hlte
  have hB'_zero : emultiplicity p B' = 0 := emultiplicity_eq_zero.mpr hp_ndvd_B'
  rw [hB'_zero, add_zero] at hlte
  have hfin_q1 : FiniteMultiplicity p (q - 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, by omega⟩
  have hfin_u : FiniteMultiplicity p u :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hu_pos⟩
  have hfin_e1 : FiniteMultiplicity p (e + 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, by omega⟩
  rw [hfin_q1.emultiplicity_eq_multiplicity, hfin_u.emultiplicity_eq_multiplicity,
    hfin_e1.emultiplicity_eq_multiplicity] at hlte
  norm_cast at hlte
  have hmu_eq : multiplicity p u = multiplicity p (e + 1) := by omega
  have hemu_eq : emultiplicity p u = emultiplicity p (e + 1) := by
    rw [hfin_u.emultiplicity_eq_multiplicity, hfin_e1.emultiplicity_eq_multiplicity, hmu_eq]
  have hu_dvd_e1 : u ∣ e + 1 := by
    have h1 : (↑(a - a') : ℕ∞) ≤ emultiplicity p (e + 1) := by
      rw [← hemu_eq, hu_def]
      exact le_emultiplicity_of_pow_dvd (dvd_refl _)
    rw [hu_def]
    exact pow_dvd_of_le_emultiplicity h1
  have hu_le_e1 : u ≤ e + 1 := Nat.le_of_dvd (by omega) hu_dvd_e1
  have h7u_le_Qv : 7 ^ u ≤ Q * v := by
    rw [hQv_eq_pow]
    calc
      7 ^ u ≤ q ^ u := Nat.pow_le_pow_left hq7 u
      _ ≤ q ^ (e + 1) := Nat.pow_le_pow_right (by omega) hu_le_e1
  have hv_lt_Pu : v < P * u := by
    have : v ≤ A * v := Nat.le_mul_of_pos_left v hA_pos
    omega
  have h64PQ_lt_u3 : 64 * P * Q < u ^ 3 := by
    have hmul : (64 * P * Q) * P ^ 3 < u ^ 3 * P ^ 3 := by
      have hD3 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD_pos
      calc
        (64 * P * Q) * P ^ 3 = 64 * 1 * P ^ 4 * Q := by ring
        _ ≤ 64 * D ^ 3 * P ^ 4 * Q := by
            have := Nat.mul_le_mul_left 64 hD3
            have := Nat.mul_le_mul_right (P ^ 4 * Q) this
            linarith
        _ < v ^ 3 := hcontra
        _ < (P * u) ^ 3 := Nat.pow_lt_pow_left hv_lt_Pu (by decide)
        _ = u ^ 3 * P ^ 3 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h64_7u_lt_u4 : 64 * 7 ^ u < u ^ 4 := by
    calc
      64 * 7 ^ u ≤ 64 * (Q * v) := Nat.mul_le_mul_left 64 h7u_le_Qv
      _ < 64 * (Q * (P * u)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hv_lt_Pu hQ_pos) (by decide)
      _ = (64 * P * Q) * u := by ring
      _ < u ^ 3 * u := Nat.mul_lt_mul_of_pos_right h64PQ_lt_u3 hu_pos
      _ = u ^ 4 := by ring
  have hbound := pow_four_lt_64_mul_seven_pow u (by omega)
  omega

/-- Core coupled estimate in the WLOG-ordered case `p ^ (a + 1) ≤ q ^ (e + 1)`. -/
private theorem deng_two_component_ordered
    {n M p q a e : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (he : 1 ≤ e)
    (hM_p : Nat.Coprime M (p ^ a)) (hM_q : Nat.Coprime M (q ^ e))
    (hn_eq : n = M * p ^ a * q ^ e)
    (hord : p ^ (a + 1) ≤ q ^ (e + 1)) :
    (p ^ (a + 1) * q ^ (e + 1)) ^ 3 < 512 * (σ 1 M * p * q) ^ 7 := by
  have hn_pos : 0 < n := hperf.2
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, zero_mul, zero_mul] at hn_eq
    omega
  have hp_dvd_n : p ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) M) _
  have hq_dvd_n : q ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hp_odd : Odd p := odd_of_dvd_odd hodd hp_dvd_n
  have hq_odd : Odd q := odd_of_dvd_odd hodd hq_dvd_n
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hp_odd; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_pa_qe : Nat.Coprime (p ^ a) (q ^ e) := hcop_pq.pow a e
  have hcop_Mpa_qe : Nat.Coprime (M * p ^ a) (q ^ e) := hM_q.mul_left hcop_pa_qe
  have hσ_eq : σ 1 M * σ 1 (p ^ a) * σ 1 (q ^ e) = 2 * M * p ^ a * q ^ e := by
    have h1 : σ 1 n = 2 * n := sigma_one_eq_two_mul_of_perfect hperf
    rw [hn_eq] at h1
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_Mpa_qe,
      isMultiplicative_sigma.map_mul_of_coprime hM_p] at h1
    linarith
  have hσM_pos : 0 < σ 1 M := by
    by_contra h0
    have h0' : σ 1 M = 0 := by omega
    rw [h0', zero_mul, zero_mul] at hσ_eq
    have : 0 < 2 * M * p ^ a * q ^ e := by positivity
    omega
  have hσpa_pos : 0 < σ 1 (p ^ a) :=
    lt_trans (pow_pos hp.pos a) (self_lt_sigma_prime_pow hp ha)
  have hσqe_pos : 0 < σ 1 (q ^ e) :=
    lt_trans (pow_pos hq.pos e) (self_lt_sigma_prime_pow hq he)
  have hcop_p_σpa : Nat.Coprime p (σ 1 (p ^ a)) := by
    refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hgeom := pred_mul_sigma_prime_pow hp a
    have h1 : p ∣ (p - 1) * σ 1 (p ^ a) := dvd_mul_of_dvd_right hdvd (p - 1)
    have h2 : p ∣ (p - 1) * σ 1 (p ^ a) + 1 := by
      rw [hgeom]; exact dvd_pow_self p (by omega)
    have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
    have := Nat.le_of_dvd (by decide) h3
    omega
  have hcop_q_σqe : Nat.Coprime q (σ 1 (q ^ e)) := by
    refine hq.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hgeom := pred_mul_sigma_prime_pow hq e
    have h1 : q ∣ (q - 1) * σ 1 (q ^ e) := dvd_mul_of_dvd_right hdvd (q - 1)
    have h2 : q ∣ (q - 1) * σ 1 (q ^ e) + 1 := by
      rw [hgeom]; exact dvd_pow_self q (by omega)
    have h3 : q ∣ 1 := (Nat.dvd_add_right h1).mp h2
    have := Nat.le_of_dvd (by decide) h3
    omega
  -- Define `a'`, `e'`, `u`, `v`, `P`, `Q`
  set a' := min a ((σ 1 M).factorization p)
  set e' := min e ((σ 1 M).factorization q)
  have ha'_le : a' ≤ a := min_le_left _ _
  have he'_le : e' ≤ e := min_le_left _ _
  set u := p ^ (a - a')
  set v := q ^ (e - e')
  set P := p ^ (a' + 1)
  set Q := q ^ (e' + 1)
  have hPu_eq_pow : P * u = p ^ (a + 1) := by
    dsimp only [P, u]
    rw [← pow_add, show a' + 1 + (a - a') = a + 1 by omega]
  have hQv_eq_pow : Q * v = q ^ (e + 1) := by
    dsimp only [Q, v]
    rw [← pow_add, show e' + 1 + (e - e') = e + 1 by omega]
  -- `P * Q ≤ σ 1 M * p * q`
  have hPQ_le : P * Q ≤ σ 1 M * p * q := by
    have hpa'_dvd : p ^ a' ∣ σ 1 M :=
      (hp.pow_dvd_iff_le_factorization hσM_pos.ne').mpr (min_le_right _ _)
    have hqe'_dvd : q ^ e' ∣ σ 1 M :=
      (hq.pow_dvd_iff_le_factorization hσM_pos.ne').mpr (min_le_right _ _)
    have hmul_dvd : p ^ a' * q ^ e' ∣ σ 1 M :=
      (hcop_pq.pow a' e').mul_dvd_of_dvd_of_dvd hpa'_dvd hqe'_dvd
    have hle : p ^ a' * q ^ e' ≤ σ 1 M := Nat.le_of_dvd hσM_pos hmul_dvd
    calc
      P * Q = (p ^ a' * q ^ e') * (p * q) := by dsimp only [P, Q]; rw [pow_succ, pow_succ]; ring
      _ ≤ σ 1 M * (p * q) := Nat.mul_le_mul_right (p * q) hle
      _ = σ 1 M * p * q := by ring
  -- Exact `p`-adic and `q`-adic valuation balances
  have hvp_eq : (σ 1 M).factorization p + (σ 1 (q ^ e)).factorization p = a := by
    have hLHS : (σ 1 M * σ 1 (p ^ a) * σ 1 (q ^ e)).factorization p =
        (σ 1 M).factorization p + (σ 1 (q ^ e)).factorization p := by
      rw [Nat.factorization_mul (Nat.mul_ne_zero hσM_pos.ne' hσpa_pos.ne') hσqe_pos.ne',
        Nat.factorization_mul hσM_pos.ne' hσpa_pos.ne']
      simp only [FunLike.coe_add, Pi.add_apply]
      have h0 : (σ 1 (p ^ a)).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop_p_σpa)
      omega
    have hRHS : (2 * M * p ^ a * q ^ e).factorization p = a := by
      have h2M_ne : 2 * M ≠ 0 := by positivity
      have hpa_ne : p ^ a ≠ 0 := (pow_pos hp.pos a).ne'
      have hqe_ne : q ^ e ≠ 0 := (pow_pos hq.pos e).ne'
      rw [Nat.factorization_mul (Nat.mul_ne_zero h2M_ne hpa_ne) hqe_ne,
        Nat.factorization_mul h2M_ne hpa_ne, Nat.factorization_mul (by decide) hM_pos.ne']
      simp only [FunLike.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
      have h2 : (2 : ℕ).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by intro hd; have := Nat.le_of_dvd (by decide) hd; omega)
      have hM : M.factorization p = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd fun hd ↦ ?_
        have hcop_Mp : Nat.Coprime M p :=
          (Nat.coprime_pow_right_iff (by omega : 0 < a) M p).mp hM_p
        have := hp.coprime_iff_not_dvd.mp hcop_Mp.symm
        exact this hd
      have hq0 : (q ^ e).factorization p = 0 := by
        rw [hq.factorization_pow, Finsupp.single_eq_of_ne hpq]
      omega
    rw [← hLHS, hσ_eq, hRHS]
  have hvq_eq : (σ 1 M).factorization q + (σ 1 (p ^ a)).factorization q = e := by
    have hLHS : (σ 1 M * σ 1 (p ^ a) * σ 1 (q ^ e)).factorization q =
        (σ 1 M).factorization q + (σ 1 (p ^ a)).factorization q := by
      rw [Nat.factorization_mul (Nat.mul_ne_zero hσM_pos.ne' hσpa_pos.ne') hσqe_pos.ne',
        Nat.factorization_mul hσM_pos.ne' hσpa_pos.ne']
      simp only [FunLike.coe_add, Pi.add_apply]
      have h0 : (σ 1 (q ^ e)).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hcop_q_σqe)
      omega
    have hRHS : (2 * M * p ^ a * q ^ e).factorization q = e := by
      have h2M_ne : 2 * M ≠ 0 := by positivity
      have hpa_ne : p ^ a ≠ 0 := (pow_pos hp.pos a).ne'
      have hqe_ne : q ^ e ≠ 0 := (pow_pos hq.pos e).ne'
      rw [Nat.factorization_mul (Nat.mul_ne_zero h2M_ne hpa_ne) hqe_ne,
        Nat.factorization_mul h2M_ne hpa_ne, Nat.factorization_mul (by decide) hM_pos.ne']
      simp only [FunLike.coe_add, Pi.add_apply, hq.factorization_pow, Finsupp.single_eq_same]
      have h2 : (2 : ℕ).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by intro hd; have := Nat.le_of_dvd (by decide) hd; omega)
      have hM : M.factorization q = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd fun hd ↦ ?_
        have hcop_Mq : Nat.Coprime M q :=
          (Nat.coprime_pow_right_iff (by omega : 0 < e) M q).mp hM_q
        have := hq.coprime_iff_not_dvd.mp hcop_Mq.symm
        exact this hd
      have hp0 : (p ^ a).factorization q = 0 := by
        rw [hp.factorization_pow, Finsupp.single_eq_of_ne hpq.symm]
      omega
    rw [← hLHS, hσ_eq, hRHS]
  -- Extract `A'`, `B'`, `A`, `B`, `D`
  have hu_dvd_σqe : u ∣ σ 1 (q ^ e) := by
    refine (hp.pow_dvd_iff_le_factorization hσqe_pos.ne').mpr ?_
    have : a' ≤ (σ 1 M).factorization p := min_le_right _ _
    rcases le_or_gt a ((σ 1 M).factorization p) with hle | hlt
    · have : a' = a := min_eq_left hle
      omega
    · have : a' = (σ 1 M).factorization p := min_eq_right (le_of_lt hlt)
      omega
  have hv_dvd_σpa : v ∣ σ 1 (p ^ a) := by
    refine (hq.pow_dvd_iff_le_factorization hσpa_pos.ne').mpr ?_
    rcases le_or_gt e ((σ 1 M).factorization q) with hle | hlt
    · have : e' = e := min_eq_left hle
      omega
    · have : e' = (σ 1 M).factorization q := min_eq_right (le_of_lt hlt)
      omega
  rcases hv_dvd_σpa with ⟨A', hA'_eq⟩
  rcases hu_dvd_σqe with ⟨B', hB'_eq⟩
  have hA'_pos : 1 ≤ A' := by
    by_contra h0
    have hA'0 : A' = 0 := by omega
    rw [hA'0, mul_zero] at hA'_eq
    omega
  have hB'_pos : 1 ≤ B' := by
    by_contra h0
    have hB'0 : B' = 0 := by omega
    rw [hB'0, mul_zero] at hB'_eq
    omega
  set A := (p - 1) * A'
  set B := (q - 1) * B'
  have hA_pos : 1 ≤ A := Nat.mul_pos (by omega) hA'_pos
  have hB_pos : 1 ≤ B := Nat.mul_pos (by omega) hB'_pos
  have hPu_eq : A * v + 1 = P * u := by
    rw [hPu_eq_pow, ← pred_mul_sigma_prime_pow hp a, hA'_eq]
    dsimp only [A]; ring
  have hQv_eq : B * u + 1 = Q * v := by
    rw [hQv_eq_pow, ← pred_mul_sigma_prime_pow hq e, hB'_eq]
    dsimp only [B]; ring
  have hprod_id : P * Q * u * v + 1 = A * B * u * v + P * u + Q * v := by
    have h1 : (P * u) * (Q * v) = (A * v + 1) * (B * u + 1) := by rw [hPu_eq, hQv_eq]
    linarith
  have hu_pos : 0 < u := pow_pos hp.pos _
  have hv_pos : 0 < v := pow_pos hq.pos _
  have hP_pos : 0 < P := pow_pos hp.pos _
  have hQ_pos : 0 < Q := pow_pos hq.pos _
  have hAB_lt_PQ : A * B < P * Q := by
    have hmul : A * B * (u * v) < P * Q * (u * v) := by
      have hPu3 : 3 ≤ P * u := by
        rw [hPu_eq_pow]
        calc 3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  set D := P * Q - A * B
  have hD_pos : 1 ≤ D := by omega
  have hPQ_eq : A * B + D = P * Q := by omega
  have hDuv_id : D * u * v + 1 = P * u + Q * v := by
    have : D * u * v + A * B * u * v = P * Q * u * v := by
      calc
        D * u * v + A * B * u * v = (A * B + D) * u * v := by ring
        _ = P * Q * u * v := by rw [hPQ_eq]
    linarith
  have hDu : D * u = Q + A := by
    have hmul : (D * u) * v = (Q + A) * v := by
      have : (D * u) * v + 1 = (Q + A) * v + 1 := by
        calc
          (D * u) * v + 1 = D * u * v + 1 := rfl
          _ = P * u + Q * v := hDuv_id
          _ = (A * v + 1) + Q * v := by rw [← hPu_eq]
          _ = (Q + A) * v + 1 := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_right hv_pos hmul
  have hDv : D * v = P + B := by
    have hmul : (D * v) * u = (P + B) * u := by
      have : (D * v) * u + 1 = (P + B) * u + 1 := by
        calc
          (D * v) * u + 1 = D * u * v + 1 := by ring
          _ = P * u + Q * v := hDuv_id
          _ = P * u + (B * u + 1) := by rw [← hQv_eq]
          _ = (P + B) * u + 1 := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_right hu_pos hmul
  have hPu_le_Qv : P * u ≤ Q * v := by rwa [hPu_eq_pow, hQv_eq_pow]
  have hAQ : A < Q := by
    have hmul : A * v < Q * v := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hDu_ub : D * u < 2 * Q := by omega
  have hDv_ub : D * v < 2 * P * Q := by
    have hB_lt : B < P * Q := by
      have : B ≤ A * B := Nat.le_mul_of_pos_left B hA_pos
      omega
    have hP_le : P ≤ P * Q := Nat.le_mul_of_pos_right P hQ_pos
    have h2PQ : 2 * P * Q = P * Q + P * Q := by ring
    omega
  -- Main claim: `v ^ 3 ≤ 64 * D ^ 3 * P ^ 4 * Q`
  have hv3_le : v ^ 3 ≤ 64 * D ^ 3 * P ^ 4 * Q := by
    by_contra hnot
    have hcontra : 64 * D ^ 3 * P ^ 4 * Q < v ^ 3 := Nat.lt_of_not_ge hnot
    have hp_ndvd_D : ¬ (p ∣ D) :=
      deng_lte_not_dvd_D hp hq hpq hp_odd hq_odd hp3 hq3 rfl rfl rfl hQv_eq_pow
        hvp_eq hB'_eq hB'_pos hA_pos hD_pos rfl hPu_eq hPQ_eq hcontra
    -- Dispatch Wide (`Q < v`) vs Narrow (`v ≤ Q`)
    rcases lt_or_ge Q v with hwide | hnarrow
    · exact deng_coupled_wide_false hp hq hpq hp3 hq3 rfl rfl rfl rfl
        hA_pos hD_pos hDu hDv hPQ_eq hAQ hDv_ub hp_ndvd_D hcontra hwide
    · exact deng_coupled_narrow_false hp hq hpq hp3 hq3 rfl rfl rfl rfl
        hA_pos hD_pos hPu_eq hDu hDv hPQ_eq hDu_ub hp_ndvd_D hcontra hnarrow
  -- Close `(P * u * (Q * v)) ^ 3 < 512 * (σ 1 M * p * q) ^ 7`
  have huv3_lt : (u * v) ^ 3 < 512 * P ^ 4 * Q ^ 4 := by
    have hD3u3_lt : D ^ 3 * u ^ 3 < 8 * Q ^ 3 := by
      have h1 : (D * u) ^ 3 < (2 * Q) ^ 3 := Nat.pow_lt_pow_left hDu_ub (by decide)
      calc
        D ^ 3 * u ^ 3 = (D * u) ^ 3 := by ring
        _ < (2 * Q) ^ 3 := h1
        _ = 8 * Q ^ 3 := by ring
    have hmul : D ^ 3 * (u * v) ^ 3 < D ^ 3 * (512 * P ^ 4 * Q ^ 4) := by
      calc
        D ^ 3 * (u * v) ^ 3 = (D ^ 3 * u ^ 3) * v ^ 3 := by ring
        _ < (8 * Q ^ 3) * v ^ 3 := Nat.mul_lt_mul_of_pos_right hD3u3_lt (pow_pos hv_pos 3)
        _ ≤ (8 * Q ^ 3) * (64 * D ^ 3 * P ^ 4 * Q) :=
            Nat.mul_le_mul_left (8 * Q ^ 3) hv3_le
        _ = D ^ 3 * (512 * P ^ 4 * Q ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  rw [← hPu_eq_pow, ← hQv_eq_pow]
  calc
    (P * u * (Q * v)) ^ 3 = (P * Q) ^ 3 * (u * v) ^ 3 := by ring
    _ < (P * Q) ^ 3 * (512 * P ^ 4 * Q ^ 4) :=
        Nat.mul_lt_mul_of_pos_left huv3_lt (pow_pos (Nat.mul_pos hP_pos hQ_pos) 3)
    _ = 512 * (P * Q) ^ 7 := by ring
    _ ≤ 512 * (σ 1 M * p * q) ^ 7 := Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hPQ_le 7)

/-- **Deng's Two-Component Coupled Estimate (Pure `ℕ`)**:
For any odd perfect `n = M * p ^ a * q ^ e` with distinct odd primes `p, q`, `1 ≤ a`, `1 ≤ e`,
and `Nat.Coprime M (p ^ a)`, `Nat.Coprime M (q ^ e)`:
`(p ^ (a + 1) * q ^ (e + 1)) ^ 3 < 512 * (σ 1 M * p * q) ^ 7`,
`n ^ 3 * (p * q) ^ 6 < 512 * (σ 1 M * p * q) ^ 10`, and
`21 * n ^ 3 < (M * p * q) ^ 10`. -/
theorem deng_two_component_estimate {n M p q a e : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (he : 1 ≤ e)
    (hM_p : Nat.Coprime M (p ^ a)) (hM_q : Nat.Coprime M (q ^ e))
    (hn_eq : n = M * p ^ a * q ^ e) :
    (p ^ (a + 1) * q ^ (e + 1)) ^ 3 < 512 * (σ 1 M * p * q) ^ 7 ∧
    n ^ 3 * (p * q) ^ 6 < 512 * (σ 1 M * p * q) ^ 10 ∧
    21 * n ^ 3 < (M * p * q) ^ 10 := by
  have hn_pos : 0 < n := hperf.2
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, zero_mul, zero_mul] at hn_eq
    omega
  have hp_odd : Odd p := odd_of_dvd_odd hodd (by
    rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) M) _)
  have hq_odd : Odd q := odd_of_dvd_odd hodd (by
    rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
  have ⟨h15_le_pq, _⟩ := distinct_odd_primes_prod_ge_15 hp hq hp_odd hq_odd hpq
  -- First conjunct via WLOG symmetry
  have h1 : (p ^ (a + 1) * q ^ (e + 1)) ^ 3 < 512 * (σ 1 M * p * q) ^ 7 := by
    rcases le_total (p ^ (a + 1)) (q ^ (e + 1)) with hle | hle
    · exact deng_two_component_ordered hodd hperf hp hq hpq ha he hM_p hM_q hn_eq hle
    · have hn_swap : n = M * q ^ e * p ^ a := by rw [hn_eq]; ring
      have hsym := deng_two_component_ordered hodd hperf hq hp hpq.symm he ha hM_q hM_p hn_swap hle
      simpa only [mul_comm (q ^ (e + 1)), mul_assoc, mul_comm q p] using hsym
  -- Multiplicativity for `M < σ 1 M < 2 * M`
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_Mpa_qe : Nat.Coprime (M * p ^ a) (q ^ e) := hM_q.mul_left (hcop_pq.pow a e)
  have hσ_eq : σ 1 M * σ 1 (p ^ a) * σ 1 (q ^ e) = 2 * M * p ^ a * q ^ e := by
    have h := sigma_one_eq_two_mul_of_perfect hperf
    rw [hn_eq] at h
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_Mpa_qe,
      isMultiplicative_sigma.map_mul_of_coprime hM_p] at h
    linarith
  have hσM_lt_2M : σ 1 M < 2 * M := by
    have hprod_lt : p ^ a * q ^ e < σ 1 (p ^ a) * σ 1 (q ^ e) :=
      Nat.mul_lt_mul'' (self_lt_sigma_prime_pow hp ha) (self_lt_sigma_prime_pow hq he)
    have hσM_pos : 0 < σ 1 M := by
      by_contra h0
      have h0' : σ 1 M = 0 := by omega
      rw [h0', zero_mul, zero_mul] at hσ_eq
      have : 0 < 2 * M * p ^ a * q ^ e := by positivity
      omega
    have hmul : σ 1 M * (p ^ a * q ^ e) < (2 * M) * (p ^ a * q ^ e) := by
      calc
        σ 1 M * (p ^ a * q ^ e) < σ 1 M * (σ 1 (p ^ a) * σ 1 (q ^ e)) :=
          Nat.mul_lt_mul_of_pos_left hprod_lt hσM_pos
        _ = σ 1 M * σ 1 (p ^ a) * σ 1 (q ^ e) := by ring
        _ = 2 * M * p ^ a * q ^ e := hσ_eq
        _ = (2 * M) * (p ^ a * q ^ e) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hM_le_σM : M ≤ σ 1 M := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors_self M hM_pos.ne')
  -- Second conjunct
  have h2 : n ^ 3 * (p * q) ^ 6 < 512 * (σ 1 M * p * q) ^ 10 := by
    have hnpq : n * (p * q) ^ 2 = (M * p * q) * (p ^ (a + 1) * q ^ (e + 1)) := by
      rw [hn_eq, pow_succ, pow_succ]; ring
    have hMpq_le : M * p * q ≤ σ 1 M * p * q := by
      exact Nat.mul_le_mul_right q (Nat.mul_le_mul_right p hM_le_σM)
    calc
      n ^ 3 * (p * q) ^ 6 = (n * (p * q) ^ 2) ^ 3 := by ring
      _ = (M * p * q) ^ 3 * (p ^ (a + 1) * q ^ (e + 1)) ^ 3 := by rw [hnpq]; ring
      _ < (M * p * q) ^ 3 * (512 * (σ 1 M * p * q) ^ 7) :=
          Nat.mul_lt_mul_of_pos_left h1 (pow_pos (by positivity) 3)
      _ ≤ (σ 1 M * p * q) ^ 3 * (512 * (σ 1 M * p * q) ^ 7) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMpq_le 3)
      _ = 512 * (σ 1 M * p * q) ^ 10 := by ring
  -- Third conjunct
  have h3 : 21 * n ^ 3 < (M * p * q) ^ 10 := by
    have h15_6 : 21 * (512 * 1024) ≤ (p * q) ^ 6 := by
      calc
        21 * (512 * 1024) ≤ 15 ^ 6 := by norm_num
        _ ≤ (p * q) ^ 6 := Nat.pow_le_pow_left h15_le_pq 6
    have hσM_10 : (σ 1 M * p * q) ^ 10 ≤ 1024 * (M * p * q) ^ 10 := by
      have hle : σ 1 M * p * q ≤ 2 * (M * p * q) := by
        have : σ 1 M ≤ 2 * M := le_of_lt hσM_lt_2M
        calc
          σ 1 M * p * q ≤ (2 * M) * p * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_right p this)
          _ = 2 * (M * p * q) := by ring
      calc
        (σ 1 M * p * q) ^ 10 ≤ (2 * (M * p * q)) ^ 10 := Nat.pow_le_pow_left hle 10
        _ = 1024 * (M * p * q) ^ 10 := by ring
    have hmul : (21 * n ^ 3) * (512 * 1024) < (M * p * q) ^ 10 * (512 * 1024) := by
      calc
        (21 * n ^ 3) * (512 * 1024) = n ^ 3 * (21 * (512 * 1024)) := by ring
        _ ≤ n ^ 3 * (p * q) ^ 6 := Nat.mul_le_mul_left (n ^ 3) h15_6
        _ < 512 * (σ 1 M * p * q) ^ 10 := h2
        _ ≤ 512 * (1024 * (M * p * q) ^ 10) := Nat.mul_le_mul_left 512 hσM_10
        _ = (M * p * q) ^ 10 * (512 * 1024) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨h1, h2, h3⟩

/-! ### Block 1 — `ω(n) ≥ 3`, Pure-`ℕ` `nielsen_prod_bound_deng`, and Forward State Machine -/

private theorem prod_pow_primeFactors_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private theorem odd_mem_primeFactors {n p : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) :
    p.Prime ∧ Odd p ∧ 3 ≤ p ∧ 1 ≤ n.factorization p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_odd : Odd p := odd_of_dvd_odd hodd hp_dvd
  have hp_ge3 : 3 ≤ p := by
    have := hp_prime.two_le
    have := Nat.odd_iff.mp hp_odd
    omega
  have he1 : 1 ≤ n.factorization p :=
    (hp_prime.dvd_iff_one_le_factorization hperf.2.ne').mp hp_dvd
  exact ⟨hp_prime, hp_odd, hp_ge3, he1⟩

private theorem odd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ x ∈ s, Odd (f x)) : Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact odd_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun x hx ↦ h x (mem_insert_of_mem hx))

private theorem omega_ge_three_of_odd_perfect {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    3 ≤ omega n := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hσ_eq : σ 1 n = 2 * n := sigma_one_eq_two_mul_of_perfect hperf
  by_contra hlt
  have hle2 : n.primeFactors.card ≤ 2 := by unfold omega at hlt; omega
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hn1 : n = 1 := by
      have := prod_pow_primeFactors_eq hn0
      rw [hemp, Finset.prod_empty] at this
      exact this.symm
    rw [hn1] at hσ_eq
    norm_num [sigma_one_apply] at hσ_eq
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact mem_singleton_self p
    obtain ⟨hp, _, hp3, _⟩ := odd_mem_primeFactors hodd hperf hp_mem
    have hn_eq : n = p ^ n.factorization p := by
      have := prod_pow_primeFactors_eq hn0
      rw [hp_eq, Finset.prod_singleton] at this
      exact this.symm
    have hσ_p : σ 1 (p ^ n.factorization p) = 2 * p ^ n.factorization p := by
      rwa [hn_eq] at hσ_eq
    have hgeom := pred_mul_sigma_prime_pow hp (n.factorization p)
    rw [hσ_p, pow_succ'] at hgeom
    have hmul : (2 * (p - 1)) * p ^ n.factorization p < p * p ^ n.factorization p := by
      calc
        (2 * (p - 1)) * p ^ n.factorization p = (p - 1) * (2 * p ^ n.factorization p) := by ring
        _ < (p - 1) * (2 * p ^ n.factorization p) + 1 := by omega
        _ = p * p ^ n.factorization p := hgeom
    have := Nat.lt_of_mul_lt_mul_right hmul
    omega
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2
    have hp_mem : p ∈ n.primeFactors := by rw [hpq_eq]; exact mem_insert_self p {q}
    have hq_mem : q ∈ n.primeFactors := by
      rw [hpq_eq]; exact mem_insert_of_mem (mem_singleton_self q)
    obtain ⟨hp, hp_odd, _, _⟩ := odd_mem_primeFactors hodd hperf hp_mem
    obtain ⟨hq, hq_odd, _, _⟩ := odd_mem_primeFactors hodd hperf hq_mem
    have hpa : p ∉ ({q} : Finset ℕ) := by simp only [mem_singleton]; exact hpq
    have hn_eq : n = p ^ n.factorization p * q ^ n.factorization q := by
      have := prod_pow_primeFactors_eq hn0
      rw [hpq_eq, Finset.prod_insert hpa, Finset.prod_singleton] at this
      exact this.symm
    have hσ_pq : σ 1 (p ^ n.factorization p) * σ 1 (q ^ n.factorization q) =
        2 * (p ^ n.factorization p * q ^ n.factorization q) := by
      have h := Assumptions.Proofs.sigma_one_eq_prod_primeFactors hn0
      rw [hpq_eq, Finset.prod_insert hpa, Finset.prod_singleton, hσ_eq] at h
      rw [← h, ← hn_eq]
    have hgp := pred_mul_sigma_prime_pow hp (n.factorization p)
    have hgq := pred_mul_sigma_prime_pow hq (n.factorization q)
    rw [pow_succ'] at hgp hgq
    have hmul_lt : (2 * (p - 1) * (q - 1)) * (p ^ n.factorization p * q ^ n.factorization q) <
        (p * q) * (p ^ n.factorization p * q ^ n.factorization q) := by
      calc
        (2 * (p - 1) * (q - 1)) * (p ^ n.factorization p * q ^ n.factorization q)
          = (p - 1) * (q - 1) * (2 * (p ^ n.factorization p * q ^ n.factorization q)) := by ring
        _ = (p - 1) * (q - 1) * (σ 1 (p ^ n.factorization p) * σ 1 (q ^ n.factorization q)) := by
            rw [← hσ_pq]
        _ = ((p - 1) * σ 1 (p ^ n.factorization p)) * ((q - 1) * σ 1 (q ^ n.factorization q)) := by
            ring
        _ < (p * p ^ n.factorization p) * (q * q ^ n.factorization q) :=
            Nat.mul_lt_mul'' (by omega) (by omega)
        _ = (p * q) * (p ^ n.factorization p * q ^ n.factorization q) := by ring
    have hlt' := Nat.lt_of_mul_lt_mul_right hmul_lt
    have ⟨_, hcontr⟩ := distinct_odd_primes_prod_ge_15 hp hq hp_odd hq_odd hpq
    omega

private theorem pow_sub_mono {u v k : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (_hk : 1 ≤ k) :
    v ^ k + u ^ (2 * k) ≤ u ^ k + v ^ (2 * k) := by
  have hu2 : u ^ (2 * k) = (u ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  have hv2 : v ^ (2 * k) = (v ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hu2, hv2]
  have ha : 1 ≤ u ^ k := Nat.one_le_pow k u (by omega)
  have hab : u ^ k ≤ v ^ k := Nat.pow_le_pow_left huv k
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  rw [hd]
  nlinarith

private theorem bernoulli_strict_nat {t s : ℕ} (ht : 2 ≤ t) (hs : 2 ≤ s) :
    t ^ s < (t - 1) ^ s + s * t ^ (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero =>
    simp only [add_zero]
    rw [show 2 - 1 = 1 by rfl, pow_one]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hsub : 2 + u - 1 = 1 + u := by omega
    rw [hsub]
    nlinarith
  | succ k ih =>
    have hprev : t ^ (2 + k) < (t - 1) ^ (2 + k) + (2 + k) * t ^ (2 + k - 1) := ih (by omega)
    have ht_pos : 0 < t := by omega
    have hmul : t * t ^ (2 + k) < t * ((t - 1) ^ (2 + k) + (2 + k) * t ^ (2 + k - 1)) :=
      Nat.mul_lt_mul_of_pos_left hprev ht_pos
    have hpow_l : t ^ (2 + (k + 1)) = t * t ^ (2 + k) := by
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ']
    have hsub1 : (t - 1) + 1 = t := by omega
    have hpow_r1 : t * (t - 1) ^ (2 + k) = (t - 1) ^ (2 + (k + 1)) + (t - 1) ^ (2 + k) := by
      calc
        t * (t - 1) ^ (2 + k) = ((t - 1) + 1) * (t - 1) ^ (2 + k) := by rw [hsub1]
        _ = (t - 1) * (t - 1) ^ (2 + k) + (t - 1) ^ (2 + k) := by ring
        _ = (t - 1) ^ (2 + (k + 1)) + (t - 1) ^ (2 + k) := by
            rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ']
    have hpow_r2 : t * ((2 + k) * t ^ (2 + k - 1)) = (2 + k) * t ^ (2 + k) := by
      have h1 : t * t ^ (2 + k - 1) = t ^ (2 + k) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc
        t * ((2 + k) * t ^ (2 + k - 1)) = (2 + k) * (t * t ^ (2 + k - 1)) := by ring
        _ = (2 + k) * t ^ (2 + k) := by rw [h1]
    have hle : (t - 1) ^ (2 + k) ≤ t ^ (2 + k) := Nat.pow_le_pow_left (Nat.sub_le t 1) (2 + k)
    have hsub_exp : 2 + (k + 1) - 1 = 2 + k := by omega
    rw [hpow_l, hsub_exp]
    rw [mul_add, hpow_r1, hpow_r2] at hmul
    calc
      t * t ^ (2 + k) < (t - 1) ^ (2 + (k + 1)) + (t - 1) ^ (2 + k) + (2 + k) * t ^ (2 + k) := hmul
      _ ≤ (t - 1) ^ (2 + (k + 1)) + t ^ (2 + k) + (2 + k) * t ^ (2 + k) := by omega
      _ = (t - 1) ^ (2 + (k + 1)) + (2 + (k + 1)) * t ^ (2 + k) := by ring

private theorem prod_pos_of_ge_two {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) : 0 < l.prod := by
  induction l with
  | nil => simp only [List.prod_nil]; omega
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (by have := hl a (List.mem_cons_self ..); omega)
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

private theorem predProd_pos_of_ge_two {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) :
    0 < (l.map (· - 1)).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; omega
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (by have := hl a (List.mem_cons_self ..); omega)
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

private theorem predProd_le_prod (l : List ℕ) : (l.map (· - 1)).prod ≤ l.prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, le_refl]
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le a 1) ih

private theorem ratio_antitone_prefix {l : List ℕ} {A B r k : ℕ}
    (hl : ∀ x ∈ l, 2 ≤ x) (hrk : r ≤ k)
    (h : A * (l.take k).prod < B * ((l.take k).map (· - 1)).prod) :
    A * (l.take r).prod < B * ((l.take r).map (· - 1)).prod := by
  let rest := (l.take k).drop r
  have hsplit : l.take r ++ rest = l.take k := by
    have h1 : (l.take k).take r = l.take r := by rw [List.take_take, Nat.min_eq_left hrk]
    rw [← h1]
    exact List.take_append_drop r (l.take k)
  have hrest_ge2 : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦
    hl x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
  have hrest_le : (rest.map (· - 1)).prod ≤ rest.prod := predProd_le_prod rest
  have hprod_eq : (l.take k).prod = (l.take r).prod * rest.prod := by
    rw [← hsplit, List.prod_append]
  have hpred_eq : ((l.take k).map (· - 1)).prod =
      ((l.take r).map (· - 1)).prod * (rest.map (· - 1)).prod := by
    rw [← hsplit, List.map_append, List.prod_append]
  rw [hprod_eq, hpred_eq] at h
  have hmul : (A * (l.take r).prod) * rest.prod < (B * ((l.take r).map (· - 1)).prod) * rest.prod := by
    calc
      (A * (l.take r).prod) * rest.prod
        = A * ((l.take r).prod * rest.prod) := by ring
      _ < B * (((l.take r).map (· - 1)).prod * (rest.map (· - 1)).prod) := h
      _ = (B * ((l.take r).map (· - 1)).prod) * (rest.map (· - 1)).prod := by ring
      _ ≤ (B * ((l.take r).map (· - 1)).prod) * rest.prod := Nat.mul_le_mul_left _ hrest_le
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem exists_minimal_prefix {l : List ℕ} {A B : ℕ}
    (hAB : A < B) (h : B * (l.map (· - 1)).prod ≤ A * l.prod) :
    ∃ r, 1 ≤ r ∧ r ≤ l.length ∧
      B * ((l.take r).map (· - 1)).prod ≤ A * (l.take r).prod ∧
      A * (l.take (r - 1)).prod < B * ((l.take (r - 1)).map (· - 1)).prod := by
  classical
  have hex : ∃ k, B * ((l.take k).map (· - 1)).prod ≤ A * (l.take k).prod :=
    ⟨l.length, by simpa only [List.take_length] using h⟩
  let r := Nat.find hex
  have hr_spec : B * ((l.take r).map (· - 1)).prod ≤ A * (l.take r).prod := Nat.find_spec hex
  have hr_le : r ≤ l.length := Nat.find_min' hex (by simpa only [List.take_length] using h)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, List.take_zero, List.map_nil, List.prod_nil, mul_one, mul_one] at hr_spec
    omega
  have hr_prev : A * (l.take (r - 1)).prod < B * ((l.take (r - 1)).map (· - 1)).prod := by
    have hnot : ¬ (B * ((l.take (r - 1)).map (· - 1)).prod ≤ A * (l.take (r - 1)).prod) :=
      Nat.find_min hex (by omega)
    exact Nat.lt_of_not_ge hnot
  exact ⟨r, hr_pos, hr_le, hr_spec, hr_prev⟩

private theorem pow_pred_mul_prod_le {l : List ℕ} {x : ℕ} (hx : 2 ≤ x) (hle : ∀ y ∈ l, x ≤ y) :
    (x - 1) ^ l.length * l.prod ≤ x ^ l.length * (l.map (· - 1)).prod := by
  induction l with
  | nil => simp only [List.length_nil, pow_zero, List.prod_nil, List.map_nil, mul_one, le_refl]
  | cons y ys ih =>
    have hxy : x ≤ y := hle y (List.mem_cons_self ..)
    have hstep : (x - 1) * y ≤ x * (y - 1) := by
      have hx1 : (x - 1) + 1 = x := by omega
      have hy1 : (y - 1) + 1 = y := by omega
      have h1 : (x - 1) * y + y = x * y := by
        calc (x - 1) * y + y = ((x - 1) + 1) * y := by ring
        _ = x * y := by rw [hx1]
      have h2 : x * (y - 1) + x = x * y := by
        calc x * (y - 1) + x = x * ((y - 1) + 1) := by ring
        _ = x * y := by rw [hy1]
      omega
    have hih := ih fun z hz ↦ hle z (List.mem_cons_of_mem y hz)
    rw [List.length_cons, List.prod_cons, List.map_cons, List.prod_cons, pow_succ', pow_succ']
    calc
      (x - 1) * (x - 1) ^ ys.length * (y * ys.prod)
        = ((x - 1) * y) * ((x - 1) ^ ys.length * ys.prod) := by ring
      _ ≤ (x * (y - 1)) * (x ^ ys.length * (ys.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
      _ = x * x ^ ys.length * ((y - 1) * (ys.map (· - 1)).prod) := by ring

private theorem head_lt_mul_of_sorted_le {l : List ℕ} {x C s : ℕ}
    (hlen : l.length = s) (hs : 2 ≤ s) (hx : 2 ≤ x) (hle : ∀ y ∈ l, x ≤ y)
    (h : (C + 1) * (l.map (· - 1)).prod ≤ C * l.prod) : x < s * (C + 1) := by
  have hprod_pos : 0 < l.prod := prod_pos_of_ge_two fun y hy ↦ le_trans hx (hle y hy)
  have hpow_le : (x - 1) ^ s * l.prod ≤ x ^ s * (l.map (· - 1)).prod := by
    rw [← hlen]
    exact pow_pred_mul_prod_le hx hle
  have hmul : ((C + 1) * (x - 1) ^ s) * l.prod ≤ (C * x ^ s) * l.prod := by
    calc
      ((C + 1) * (x - 1) ^ s) * l.prod
        = (C + 1) * ((x - 1) ^ s * l.prod) := by ring
      _ ≤ (C + 1) * (x ^ s * (l.map (· - 1)).prod) := Nat.mul_le_mul_left (C + 1) hpow_le
      _ = x ^ s * ((C + 1) * (l.map (· - 1)).prod) := by ring
      _ ≤ x ^ s * (C * l.prod) := Nat.mul_le_mul_left (x ^ s) h
      _ = (C * x ^ s) * l.prod := by ring
  have hcore : (C + 1) * (x - 1) ^ s ≤ C * x ^ s := Nat.le_of_mul_le_mul_right hmul hprod_pos
  by_contra hnot
  have hge : s * (C + 1) ≤ x := Nat.le_of_not_lt hnot
  have hbern : x ^ s < (x - 1) ^ s + s * x ^ (s - 1) := bernoulli_strict_nat hx hs
  have hterm : (C + 1) * (s * x ^ (s - 1)) ≤ x ^ s := by
    calc
      (C + 1) * (s * x ^ (s - 1)) = (s * (C + 1)) * x ^ (s - 1) := by ring
      _ ≤ x * x ^ (s - 1) := Nat.mul_le_mul_right _ hge
      _ = x ^ s := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hlt : (C + 1) * x ^ s < (C + 1) * ((x - 1) ^ s + s * x ^ (s - 1)) :=
    Nat.mul_lt_mul_of_pos_left hbern (Nat.succ_pos C)
  rw [mul_add] at hlt
  have hsum_le : (C + 1) * (x - 1) ^ s + (C + 1) * (s * x ^ (s - 1)) ≤ (C + 1) * x ^ s := by
    calc
      (C + 1) * (x - 1) ^ s + (C + 1) * (s * x ^ (s - 1))
        ≤ C * x ^ s + x ^ s := Nat.add_le_add hcore hterm
      _ = (C + 1) * x ^ s := by ring
  omega

private theorem ceil_div_spec {n d : ℕ} (hd : 1 ≤ d) :
    let C := (n + d - 1) / d
    n ≤ d * C ∧ d * C ≤ n + d - 1 ∧ ∀ K, n ≤ d * K → C ≤ K := by
  dsimp only
  set C := (n + d - 1) / d
  have hdm : d * C + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod (n + d - 1) d
  have hmod : (n + d - 1) % d < d := Nat.mod_lt (n + d - 1) (by omega)
  refine ⟨by omega, by omega, fun K hK ↦ ?_⟩
  by_contra hnot
  have hge : K + 1 ≤ C := by omega
  have h1 : d * (K + 1) ≤ d * C := Nat.mul_le_mul_left d hge
  rw [mul_add, mul_one] at h1
  omega

private theorem nielsen_case_m2 {A x y : ℕ} (hA : 1 ≤ A) (hx : A + 2 ≤ x) (hxy : x ≤ y)
    (h : (A + 1) * (x - 1) * (y - 1) ≤ A * x * y) :
    A * x * y + (A + 1) ^ 2 ≤ (A + 1) ^ 4 := by
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  zify [hx1, hy1] at h hA hx hxy ⊢
  set Az : ℤ := (A : ℤ)
  set xz : ℤ := (x : ℤ)
  set yz : ℤ := (y : ℤ)
  set X : ℤ := Az + 1
  set d : ℤ := xz - X
  have hAz : 1 ≤ Az := hA
  have hX : 2 ≤ X := by omega
  have hd : 1 ≤ d := by dsimp only [X, d]; omega
  have hxyz : xz ≤ yz := hxy
  have hdy : d * yz ≤ X * (xz - 1) := by
    have hid : (Az + 1) * (xz - 1) * (yz - 1) = Az * xz * yz + d * yz - X * (xz - 1) := by
      dsimp only [X, d]
      ring
    linarith
  have hdx : d * xz ≤ X * (xz - 1) := by
    have : d * xz ≤ d * yz := mul_le_mul_of_nonneg_left hxyz (by omega)
    linarith
  have hx_ub : xz ≤ 2 * X - 1 := by
    by_contra hnot
    have hge : 2 * X ≤ xz := by omega
    have hsq : 2 * X * xz ≤ xz * xz := mul_le_mul_of_nonneg_right hge (by omega)
    have hlin : xz * xz + X ≤ 2 * X * xz := by
      have : d * xz = xz * xz - X * xz := by dsimp only [d]; ring
      linarith
    linarith
  have hx_sq : xz ≤ X ^ 2 := by nlinarith
  have h_prod_ub : d * (Az * xz * yz) ≤ Az * X * xz * (xz - 1) := by
    calc
      d * (Az * xz * yz) = (Az * xz) * (d * yz) := by ring
      _ ≤ (Az * xz) * (X * (xz - 1)) :=
          mul_le_mul_of_nonneg_left hdy (mul_nonneg (by omega) (by omega))
      _ = Az * X * xz * (xz - 1) := by ring
  have hid2 : d * (X ^ 4 - X ^ 2) - Az * X * xz * (xz - 1) =
      Az * X * (xz - (X + 1)) * (X ^ 2 - xz) := by
    dsimp only [X, d]
    ring
  have hnonneg : 0 ≤ Az * X * (xz - (X + 1)) * (X ^ 2 - xz) := by
    have h1 : 0 ≤ Az * X := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ xz - (X + 1) := by dsimp only [X]; omega
    have h3 : 0 ≤ X ^ 2 - xz := by omega
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hfinal_mul : d * (Az * xz * yz + X ^ 2) ≤ d * X ^ 4 := by linarith
  nlinarith

private theorem nielsen_subcase_s1 {A d C y : ℕ} (hA : 1 ≤ A) (hd : 2 ≤ d)
    (hC : d * C ≤ A * (A + 1 + d) + d - 1) (hy1 : A + 1 + d ≤ y) (hy2 : y ≤ C + 1) :
    A * (A + 1 + d) * y + (A + 1) ^ 2 ≤ (A + 1) ^ 4 := by
  have hsub_ok : 1 ≤ A * (A + 1 + d) + d := by omega
  zify [hsub_ok] at hC hA hd hy1 hy2 ⊢
  set Az : ℤ := (A : ℤ)
  set dz : ℤ := (d : ℤ)
  set Cz : ℤ := (C : ℤ)
  set yz : ℤ := (y : ℤ)
  set X : ℤ := Az + 1
  have hAz : 1 ≤ Az := hA
  have hdz : 2 ≤ dz := hd
  have hy1z : X + dz ≤ yz := by dsimp only [X]; linarith
  have hy2z : yz ≤ Cz + 1 := hy2
  have hdy_ub : dz * yz ≤ (X - 1) * (X + dz) + 2 * dz - 1 := by
    have h1 : dz * yz ≤ dz * (Cz + 1) := mul_le_mul_of_nonneg_left hy2z (by omega)
    have h2 : (X - 1) * (X + dz) = Az * (Az + 1 + dz) := by dsimp only [X]; ring
    linarith
  have hdXd_ub : dz * (X + dz) ≤ (X - 1) * (X + dz) + 2 * dz - 1 := by
    have h1 : dz * (X + dz) ≤ dz * yz := mul_le_mul_of_nonneg_left hy1z (by omega)
    linarith
  have hdX_lt : dz + 1 ≤ X := by
    by_contra hnot
    have hXd : X ≤ dz := by omega
    have h1 : X * (X - 1) ≤ dz * (dz - 1) :=
      mul_le_mul hXd (by omega) (by omega) (by omega)
    have h2 : dz * (dz - 1) + 1 ≤ X * (X - 1) := by nlinarith
    omega
  have hX3 : 3 ≤ X := by omega
  have h_prod_ub : dz * ((X - 1) * (X + dz) * yz) ≤
      (X - 1) * (X + dz) * ((X - 1) * (X + dz) + 2 * dz - 1) := by
    calc
      dz * ((X - 1) * (X + dz) * yz) = ((X - 1) * (X + dz)) * (dz * yz) := by ring
      _ ≤ ((X - 1) * (X + dz)) * ((X - 1) * (X + dz) + 2 * dz - 1) :=
          mul_le_mul_of_nonneg_left hdy_ub (mul_nonneg (by omega) (by omega))
  have hid : dz * (X ^ 4 - X ^ 2) - (X - 1) * (X + dz) * ((X - 1) * (X + dz) + 2 * dz - 1) =
      (X - 1) * (dz - 1) * ((X - 1 - dz) * (X + 1) + (X - 3) * X ^ 2 + X * (X - 1) + 1) := by
    ring
  have hinner : 0 ≤ (X - 1 - dz) * (X + 1) + (X - 3) * X ^ 2 + X * (X - 1) + 1 := by
    have t1 : 0 ≤ (X - 1 - dz) * (X + 1) := mul_nonneg (by omega) (by omega)
    have t2 : 0 ≤ (X - 3) * X ^ 2 := mul_nonneg (by omega) (sq_nonneg X)
    have t3 : 0 ≤ X * (X - 1) := mul_nonneg (by omega) (by omega)
    linarith
  have hnonneg :
      0 ≤ (X - 1) * (dz - 1) * ((X - 1 - dz) * (X + 1) + (X - 3) * X ^ 2 + X * (X - 1) + 1) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) hinner
  have hfinal_mul : dz * ((X - 1) * (X + dz) * yz + X ^ 2) ≤ dz * X ^ 4 := by linarith
  have hgoal_X : (X - 1) * (X + dz) * yz + X ^ 2 ≤ X ^ 4 := by nlinarith
  have heq_lhs : Az * (Az + 1 + dz) * yz + (Az + 1) ^ 2 = (X - 1) * (X + dz) * yz + X ^ 2 := by
    dsimp only [X]
    ring
  have heq_rhs : (Az + 1) ^ 4 = X ^ 4 := rfl
  linarith

private theorem small_d_exp_ratio {M : ℕ} (hM : 4 ≤ M) :
    32 * 3 ^ (M - 1) ≤ 15 * 4 ^ (M - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev : 32 * 3 ^ (4 + k - 1) ≤ 15 * 4 ^ (4 + k - 1) := ih (by omega)
    have h1 : 4 + (k + 1) - 1 = (4 + k - 1) + 1 := by omega
    rw [h1, pow_succ, pow_succ]
    calc
      32 * (3 ^ (4 + k - 1) * 3) = 3 * (32 * 3 ^ (4 + k - 1)) := by ring
      _ ≤ 3 * (15 * 4 ^ (4 + k - 1)) := Nat.mul_le_mul_left 3 hprev
      _ ≤ 4 * (15 * 4 ^ (4 + k - 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = 15 * (4 ^ (4 + k - 1) * 4) := by ring

private theorem nielsen_subcase_sge2_small_d {X d C s : ℕ} (hX : 2 ≤ X) (hd : 2 ≤ d)
    (hdX : d ≤ X) (hs : 2 ≤ s) (hC : C = ((X - 1) * (X + d) + d - 1) / d) :
    d * (C + 1) ^ (2 ^ s) + X ^ (2 ^ s) ≤ X ^ (2 ^ (s + 1)) := by
  have hspec := ceil_div_spec (n := (X - 1) * (X + d)) (d := d) (by omega)
  dsimp only at hspec
  rw [← hC] at hspec
  obtain ⟨_, hC_ub, hC_min⟩ := hspec
  have hdC1 : d * (C + 1) ≤ 2 * X ^ 2 := by
    have h1 : d * (C + 1) ≤ (X - 1) * (X + d) + 2 * d - 1 := by
      have : d * (C + 1) = d * C + d := by ring
      omega
    have h2 : (X - 1) * (X + d) + 2 * d - 1 ≤ 2 * X ^ 2 := by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hX
      have hsub : 2 + u - 1 = 1 + u := by omega
      rw [hsub]
      have h3 : (1 + u) * (2 + u + d) + 2 * d ≤ 2 * (2 + u) ^ 2 + 1 := by nlinarith
      omega
    exact le_trans h1 h2
  have h4C1 : 4 * (C + 1) ≤ 3 * X ^ 2 := by
    have hev : Even (X * (X + 1)) := Nat.even_mul_succ_self X
    rcases hev with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by nlinarith
    let K := m - 1
    have h2K : 2 * K + 2 = X * (X + 1) := by omega
    have hCK : C ≤ K := by
      refine hC_min K ?_
      have h2le : 2 * ((X - 1) * (X + d)) ≤ 2 * (d * K) := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hX
        obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hd
        have hsub : 2 + u - 1 = 1 + u := by omega
        rw [hsub]
        have hmul2 : 2 * ((2 + v) * K) = (2 + v) * (2 * K) := by ring
        rw [hmul2]
        have h2K_eq : 2 * K + 2 = (2 + u) * (2 + u + 1) := h2K
        have hid : (2 + v) * ((2 + u) * (2 + u + 1)) =
            2 * ((1 + u) * (2 + u + (2 + v))) + (2 + v) * 2 + v * (2 + u) * (1 + u) := by ring
        have hadd : 2 * ((1 + u) * (2 + u + (2 + v))) + (2 + v) * 2 ≤
            (2 + v) * (2 * K + 2) := by
          rw [h2K_eq, hid]
          exact Nat.le_add_right _ _
        have hdist : (2 + v) * (2 * K + 2) = (2 + v) * (2 * K) + (2 + v) * 2 := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h2le (by decide : 0 < 2)
    have h2C1 : 2 * (C + 1) ≤ X * (X + 1) := by omega
    nlinarith
  set M := 2 ^ s
  have hM4 : 4 ≤ M := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
  have h2M : 2 ^ (s + 1) = 2 * M := by dsimp only [M]; rw [pow_succ']
  rw [h2M]
  have hM_split : M = (M - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hterm1 : 4 ^ (M - 1) * (d * (C + 1) ^ M) ≤ 2 * 3 ^ (M - 1) * X ^ (2 * M) := by
    have hCpow : (C + 1) ^ M = (C + 1) * (C + 1) ^ (M - 1) := by
      conv_lhs => rw [hM_split, pow_succ']
    have hXpow : X ^ (2 * M) = X ^ 2 * (X ^ 2) ^ (M - 1) := by
      calc
        X ^ (2 * M) = (X ^ 2) ^ M := by rw [pow_mul]
        _ = X ^ 2 * (X ^ 2) ^ (M - 1) := by conv_lhs => rw [hM_split, pow_succ']
    rw [hCpow, hXpow]
    calc
      4 ^ (M - 1) * (d * ((C + 1) * (C + 1) ^ (M - 1)))
        = (d * (C + 1)) * (4 * (C + 1)) ^ (M - 1) := by rw [mul_pow]; ring
      _ ≤ (2 * X ^ 2) * (3 * X ^ 2) ^ (M - 1) :=
          Nat.mul_le_mul hdC1 (Nat.pow_le_pow_left h4C1 (M - 1))
      _ = 2 * 3 ^ (M - 1) * (X ^ 2 * (X ^ 2) ^ (M - 1)) := by rw [mul_pow]; ring
  have hratio : 32 * 3 ^ (M - 1) ≤ 15 * 4 ^ (M - 1) := small_d_exp_ratio hM4
  have h16XM : 16 * X ^ M ≤ X ^ (2 * M) := by
    have h16 : 16 ≤ X ^ M := by
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ X ^ 4 := Nat.pow_le_pow_left hX 4
        _ ≤ X ^ M := Nat.pow_le_pow_right (by omega) hM4
    calc
      16 * X ^ M ≤ X ^ M * X ^ M := Nat.mul_le_mul_right (X ^ M) h16
      _ = X ^ (2 * M) := by rw [← pow_add, two_mul]
  have hpart1 : 16 * 4 ^ (M - 1) * (d * (C + 1) ^ M) ≤ 15 * 4 ^ (M - 1) * X ^ (2 * M) := by
    calc
      16 * 4 ^ (M - 1) * (d * (C + 1) ^ M)
        = 16 * (4 ^ (M - 1) * (d * (C + 1) ^ M)) := by ring
      _ ≤ 16 * (2 * 3 ^ (M - 1) * X ^ (2 * M)) := Nat.mul_le_mul_left 16 hterm1
      _ = (32 * 3 ^ (M - 1)) * X ^ (2 * M) := by ring
      _ ≤ (15 * 4 ^ (M - 1)) * X ^ (2 * M) := Nat.mul_le_mul_right _ hratio
  have hpart2 : 16 * 4 ^ (M - 1) * X ^ M ≤ 4 ^ (M - 1) * X ^ (2 * M) := by
    calc
      16 * 4 ^ (M - 1) * X ^ M = 4 ^ (M - 1) * (16 * X ^ M) := by ring
      _ ≤ 4 ^ (M - 1) * X ^ (2 * M) := Nat.mul_le_mul_left _ h16XM
  have htot : 16 * 4 ^ (M - 1) * (d * (C + 1) ^ M + X ^ M) ≤ 16 * 4 ^ (M - 1) * X ^ (2 * M) := by
    rw [mul_add]
    calc
      16 * 4 ^ (M - 1) * (d * (C + 1) ^ M) + 16 * 4 ^ (M - 1) * X ^ M
        ≤ 15 * 4 ^ (M - 1) * X ^ (2 * M) + 4 ^ (M - 1) * X ^ (2 * M) :=
          Nat.add_le_add hpart1 hpart2
      _ = 16 * 4 ^ (M - 1) * X ^ (2 * M) := by ring
  exact Nat.le_of_mul_le_mul_left htot (Nat.mul_pos (by decide) (pow_pos (by decide) (M - 1)))

private theorem large_d_X2_exp {s : ℕ} (hs : 4 ≤ s) :
    6 * s * 3 ^ (2 ^ s) ≤ 4 ^ (2 ^ s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev : 6 * (4 + k) * 3 ^ (2 ^ (4 + k)) ≤ 4 ^ (2 ^ (4 + k)) := ih (by omega)
    have hsq : (6 * (4 + k) * 3 ^ (2 ^ (4 + k))) ^ 2 ≤ (4 ^ (2 ^ (4 + k))) ^ 2 :=
      Nat.pow_le_pow_left hprev 2
    have h3 : (3 ^ (2 ^ (4 + k))) ^ 2 = 3 ^ (2 ^ (4 + (k + 1))) := by
      rw [← pow_mul, show 2 ^ (4 + k) * 2 = 2 ^ (4 + (k + 1)) by
        rw [show 4 + (k + 1) = (4 + k) + 1 by omega, pow_succ]]
    have h4 : (4 ^ (2 ^ (4 + k))) ^ 2 = 4 ^ (2 ^ (4 + (k + 1))) := by
      rw [← pow_mul, show 2 ^ (4 + k) * 2 = 2 ^ (4 + (k + 1)) by
        rw [show 4 + (k + 1) = (4 + k) + 1 by omega, pow_succ]]
    have hcoef : 6 * (4 + (k + 1)) ≤ (6 * (4 + k)) ^ 2 := by nlinarith
    calc
      6 * (4 + (k + 1)) * 3 ^ (2 ^ (4 + (k + 1)))
        ≤ (6 * (4 + k)) ^ 2 * 3 ^ (2 ^ (4 + (k + 1))) := Nat.mul_le_mul_right _ hcoef
      _ = (6 * (4 + k) * 3 ^ (2 ^ (4 + k))) ^ 2 := by rw [← h3]; ring
      _ ≤ (4 ^ (2 ^ (4 + k))) ^ 2 := hsq
      _ = 4 ^ (2 ^ (4 + (k + 1))) := h4

private theorem large_d_Xge3_exp {s : ℕ} (hs : 4 ≤ s) :
    s * 2 ^ (2 ^ s + 2) ≤ 3 ^ (2 ^ s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev : (4 + k) * 2 ^ (2 ^ (4 + k) + 2) ≤ 3 ^ (2 ^ (4 + k) - 1) := ih (by omega)
    have hM_pos : 1 ≤ 2 ^ (4 + k) := Nat.one_le_pow _ 2 (by decide)
    have hsq : ((4 + k) * 2 ^ (2 ^ (4 + k) + 2)) ^ 2 ≤ (3 ^ (2 ^ (4 + k) - 1)) ^ 2 :=
      Nat.pow_le_pow_left hprev 2
    have h2exp : 2 ^ (4 + (k + 1)) = 2 * 2 ^ (4 + k) := by
      rw [show 4 + (k + 1) = (4 + k) + 1 by omega, pow_succ']
    have h3pow : 3 * (3 ^ (2 ^ (4 + k) - 1)) ^ 2 = 3 ^ (2 ^ (4 + (k + 1)) - 1) := by
      rw [← pow_mul, ← pow_succ', h2exp]
      congr 1
      omega
    have h2pow : (2 ^ (2 ^ (4 + k) + 2)) ^ 2 = 4 * 2 ^ (2 ^ (4 + (k + 1)) + 2) := by
      rw [← pow_mul, h2exp]
      have hsub : (2 ^ (4 + k) + 2) * 2 = 2 + (2 * 2 ^ (4 + k) + 2) := by omega
      rw [hsub, pow_add]
      norm_num
    have hcoef : 4 + (k + 1) ≤ 12 * (4 + k) ^ 2 := by nlinarith
    calc
      (4 + (k + 1)) * 2 ^ (2 ^ (4 + (k + 1)) + 2)
        ≤ (12 * (4 + k) ^ 2) * 2 ^ (2 ^ (4 + (k + 1)) + 2) := Nat.mul_le_mul_right _ hcoef
      _ = 3 * ((4 + k) ^ 2 * (4 * 2 ^ (2 ^ (4 + (k + 1)) + 2))) := by ring
      _ = 3 * ((4 + k) * 2 ^ (2 ^ (4 + k) + 2)) ^ 2 := by rw [mul_pow, h2pow]
      _ ≤ 3 * (3 ^ (2 ^ (4 + k) - 1)) ^ 2 := Nat.mul_le_mul_left 3 hsq
      _ = 3 ^ (2 ^ (4 + (k + 1)) - 1) := h3pow

private theorem nielsen_subcase_sge2_large_d {X d C s : ℕ} (hX : 2 ≤ X) (hdX : X + 1 ≤ d)
    (hs : 2 ≤ s) (hC : C = ((X - 1) * (X + d) + d - 1) / d) (hlt : X + d < s * (C + 1)) :
    d * (C + 1) ^ (2 ^ s) + X ^ (2 ^ s) ≤ X ^ (2 ^ (s + 1)) + d * (C + 1) ^ (2 ^ (s - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hspec := ceil_div_spec (n := (X - 1) * (X + d)) (d := d) hd1
  dsimp only at hspec
  rw [← hC] at hspec
  have hC_ub : C ≤ 2 * X - 2 := by
    refine hspec.2.2 (2 * X - 2) ?_
    have h2X : 2 * X - 2 = 2 * (X - 1) := by omega
    rw [h2X]
    have hle : X + d ≤ 2 * d := by omega
    calc
      (X - 1) * (X + d) ≤ (X - 1) * (2 * d) := Nat.mul_le_mul_left (X - 1) hle
      _ = d * (2 * (X - 1)) := by ring
  have hC1_ub : C + 1 ≤ 2 * X - 1 := by omega
  have hd_ub : d + X + 1 ≤ s * (2 * X - 1) := by
    have : s * (C + 1) ≤ s * (2 * X - 1) := Nat.mul_le_mul_left s hC1_ub
    omega
  by_cases hX2 : X = 2
  · subst hX2
    have hC1_3 : C + 1 ≤ 3 := by omega
    have hd_3s : d + 3 ≤ 3 * s := by omega
    have hmono := pow_sub_mono (u := C + 1) (v := 3) (k := 2 ^ (s - 1))
      (by omega) hC1_3 (Nat.one_le_pow _ 2 (by decide))
    have h2k : 2 * 2 ^ (s - 1) = 2 ^ s := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h2k] at hmono
    have hmono_d : d * 3 ^ (2 ^ (s - 1)) + d * (C + 1) ^ (2 ^ s) ≤
        d * (C + 1) ^ (2 ^ (s - 1)) + d * 3 ^ (2 ^ s) := by
      have := Nat.mul_le_mul_left d hmono
      rw [mul_add, mul_add] at this
      exact this
    suffices h3 : d * 3 ^ (2 ^ s) + 2 ^ (2 ^ s) ≤ 2 ^ (2 ^ (s + 1)) + d * 3 ^ (2 ^ (s - 1)) by
      omega
    have hcases : s = 2 ∨ s = 3 ∨ 4 ≤ s := by omega
    rcases hcases with rfl | rfl | hs4
    · have : d ≤ 3 := by omega
      have h1 : d * (3 ^ 4 - 3 ^ 2) ≤ 3 * (3 ^ 4 - 3 ^ 2) := Nat.mul_le_mul_right _ this
      have h2 : d * 3 ^ 4 = d * (3 ^ 4 - 3 ^ 2) + d * 3 ^ 2 := by
        rw [← mul_add, Nat.sub_add_cancel (by norm_num)]
      norm_num at h1 h2 ⊢
      linarith
    · have : d ≤ 6 := by omega
      have h1 : d * (3 ^ 8 - 3 ^ 4) ≤ 6 * (3 ^ 8 - 3 ^ 4) := Nat.mul_le_mul_right _ this
      have h2 : d * 3 ^ 8 = d * (3 ^ 8 - 3 ^ 4) + d * 3 ^ 4 := by
        rw [← mul_add, Nat.sub_add_cancel (by norm_num)]
      norm_num at h1 h2 ⊢
      linarith
    · have h4eq : 2 ^ (2 ^ (s + 1)) = 4 ^ (2 ^ s) := by
        rw [pow_succ', pow_mul]
        norm_num
      have h2le3 : 2 ^ (2 ^ s) ≤ 3 ^ (2 ^ s) := Nat.pow_le_pow_left (by omega) _
      have hd_le : d ≤ 3 * s := by omega
      have h1 : d * 3 ^ (2 ^ s) + 2 ^ (2 ^ s) ≤ 6 * s * 3 ^ (2 ^ s) := by
        calc
          d * 3 ^ (2 ^ s) + 2 ^ (2 ^ s)
            ≤ (3 * s) * 3 ^ (2 ^ s) + 3 ^ (2 ^ s) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ hd_le) h2le3
          _ = (3 * s + 1) * 3 ^ (2 ^ s) := by ring
          _ ≤ (6 * s) * 3 ^ (2 ^ s) := Nat.mul_le_mul_right _ (by omega)
      calc
        d * 3 ^ (2 ^ s) + 2 ^ (2 ^ s) ≤ 6 * s * 3 ^ (2 ^ s) := h1
        _ ≤ 4 ^ (2 ^ s) := large_d_X2_exp hs4
        _ = 2 ^ (2 ^ (s + 1)) := h4eq.symm
        _ ≤ 2 ^ (2 ^ (s + 1)) + d * 3 ^ (2 ^ (s - 1)) := Nat.le_add_right _ _
  · have hX3 : 3 ≤ X := by omega
    suffices hstrong : d * (C + 1) ^ (2 ^ s) + X ^ (2 ^ s) ≤ X ^ (2 ^ (s + 1)) by
      exact le_trans hstrong (Nat.le_add_right _ _)
    have hcases : s = 2 ∨ s = 3 ∨ 4 ≤ s := by omega
    rcases hcases with rfl | rfl | hs4
    · by_cases hXeq3 : X = 3
      · subst hXeq3
        have hd6 : d ≤ 6 := by omega
        have hC5 : C + 1 ≤ 5 := by omega
        have h1 : d * (C + 1) ^ 4 ≤ 6 * 5 ^ 4 := Nat.mul_le_mul hd6 (Nat.pow_le_pow_left hC5 4)
        norm_num at h1 ⊢
        omega
      · have hX4 : 4 ≤ X := by omega
        have hd3X : d ≤ 3 * X := by omega
        have hC2X : C + 1 ≤ 2 * X := by omega
        have hX3_ge : 49 ≤ X ^ 3 := by
          calc
            49 ≤ 4 ^ 3 := by norm_num
            _ ≤ X ^ 3 := Nat.pow_le_pow_left hX4 3
        have hX4_le : X ^ 4 ≤ X ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        calc
          d * (C + 1) ^ (2 ^ 2) + X ^ (2 ^ 2)
            = d * (C + 1) ^ 4 + X ^ 4 := by norm_num
          _ ≤ (3 * X) * (2 * X) ^ 4 + X ^ 5 :=
              Nat.add_le_add (Nat.mul_le_mul hd3X (Nat.pow_le_pow_left hC2X 4)) hX4_le
          _ = 49 * X ^ 5 := by ring
          _ ≤ X ^ 3 * X ^ 5 := Nat.mul_le_mul_right _ hX3_ge
          _ = X ^ (2 ^ (2 + 1)) := by norm_num; ring
    · by_cases hXeq3 : X = 3
      · subst hXeq3
        have hd11 : d ≤ 11 := by omega
        have hC5 : C + 1 ≤ 5 := by omega
        have h1 : d * (C + 1) ^ 8 ≤ 11 * 5 ^ 8 := Nat.mul_le_mul hd11 (Nat.pow_le_pow_left hC5 8)
        norm_num at h1 ⊢
        omega
      · have hX4 : 4 ≤ X := by omega
        have hd6X : d ≤ 6 * X := by omega
        have hC2X : C + 1 ≤ 2 * X := by omega
        have hX7_ge : 1537 ≤ X ^ 7 := by
          calc
            1537 ≤ 4 ^ 7 := by norm_num
            _ ≤ X ^ 7 := Nat.pow_le_pow_left hX4 7
        have hX8_le : X ^ 8 ≤ X ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
        calc
          d * (C + 1) ^ (2 ^ 3) + X ^ (2 ^ 3)
            = d * (C + 1) ^ 8 + X ^ 8 := by norm_num
          _ ≤ (6 * X) * (2 * X) ^ 8 + X ^ 9 :=
              Nat.add_le_add (Nat.mul_le_mul hd6X (Nat.pow_le_pow_left hC2X 8)) hX8_le
          _ = 1537 * X ^ 9 := by ring
          _ ≤ X ^ 7 * X ^ 9 := Nat.mul_le_mul_right _ hX7_ge
          _ = X ^ (2 ^ (3 + 1)) := by norm_num; ring
    · set M := 2 ^ s
      have hM_ge : 16 ≤ M := by
        calc
          16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs4
      have h2M : 2 ^ (s + 1) = 2 * M := by dsimp only [M]; rw [pow_succ']
      rw [h2M]
      have hd2sX : d ≤ 2 * s * X := by
        have : s * (2 * X - 1) ≤ 2 * s * X := by
          calc
            s * (2 * X - 1) ≤ s * (2 * X) := Nat.mul_le_mul_left s (Nat.sub_le _ 1)
            _ = 2 * s * X := by ring
        omega
      have hC2X : C + 1 ≤ 2 * X := by omega
      have hterm1 : d * (C + 1) ^ M ≤ s * 2 ^ (M + 1) * X ^ (M + 1) := by
        calc
          d * (C + 1) ^ M ≤ (2 * s * X) * (2 * X) ^ M :=
              Nat.mul_le_mul hd2sX (Nat.pow_le_pow_left hC2X M)
          _ = s * (2 * 2 ^ M) * (X * X ^ M) := by rw [mul_pow]; ring
          _ = s * 2 ^ (M + 1) * X ^ (M + 1) := by rw [← pow_succ', ← pow_succ']
      have hterm2 : X ^ M ≤ s * 2 ^ (M + 1) * X ^ (M + 1) := by
        have h1 : 1 ≤ s * 2 ^ (M + 1) := Nat.mul_pos (by omega) (pow_pos (by decide) _)
        have h2 : X ^ M ≤ X ^ (M + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ M)
        calc
          X ^ M = 1 * X ^ M := (one_mul _).symm
          _ ≤ (s * 2 ^ (M + 1)) * X ^ (M + 1) := Nat.mul_le_mul h1 h2
      have hexp := large_d_Xge3_exp hs4
      have h3X : 3 ^ (M - 1) ≤ X ^ (M - 1) := Nat.pow_le_pow_left hX3 (M - 1)
      calc
        d * (C + 1) ^ M + X ^ M
          ≤ s * 2 ^ (M + 1) * X ^ (M + 1) + s * 2 ^ (M + 1) * X ^ (M + 1) :=
            Nat.add_le_add hterm1 hterm2
        _ = s * (2 * 2 ^ (M + 1)) * X ^ (M + 1) := by ring
        _ = s * 2 ^ (M + 2) * X ^ (M + 1) := by rw [← pow_succ']
        _ ≤ 3 ^ (M - 1) * X ^ (M + 1) := Nat.mul_le_mul_right _ hexp
        _ ≤ X ^ (M - 1) * X ^ (M + 1) := Nat.mul_le_mul_right _ h3X
        _ = X ^ (2 * M) := by rw [← pow_add, show (M - 1) + (M + 1) = 2 * M by omega]

private theorem take_append_drop_take {α : Type*} (l : List α) {r k : ℕ} (hrk : r ≤ k) :
    l.take r ++ (l.drop r).take (k - r) = l.take k := by
  have h1 : (l.take k).take r = l.take r := by rw [List.take_take, Nat.min_eq_left hrk]
  have h2 : (l.take k).drop r = (l.drop r).take (k - r) := List.drop_take
  rw [← h1, ← h2]
  exact List.take_append_drop r (l.take k)

private theorem pairwise_take {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) (k : ℕ) : (l.take k).Pairwise R := by
  rw [← List.take_append_drop k l] at h
  exact (List.pairwise_append.mp h).1

private theorem pairwise_drop {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) (k : ℕ) : (l.drop k).Pairwise R := by
  rw [← List.take_append_drop k l] at h
  exact (List.pairwise_append.mp h).2.1

private theorem combine_prefix_suffix_bound {P A' X r t : ℕ}
    (ht : 1 ≤ t) (hA' : A' + 1 ≤ X ^ (2 ^ r))
    (hP : P + (A' + 1) ^ (2 ^ (t - 1)) ≤ (A' + 1) ^ (2 ^ t)) :
    P + X ^ (2 ^ (r + t - 1)) ≤ X ^ (2 ^ (r + t)) := by
  have hk_pos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ 2 (by decide)
  have hmono := pow_sub_mono (u := A' + 1) (v := X ^ (2 ^ r)) (k := 2 ^ (t - 1))
    (by omega) hA' hk_pos
  have h2k : 2 * 2 ^ (t - 1) = 2 ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  have hvk : (X ^ (2 ^ r)) ^ (2 ^ (t - 1)) = X ^ (2 ^ (r + t - 1)) := by
    rw [← pow_mul, ← pow_add, show r + (t - 1) = r + t - 1 by omega]
  have hv2k : (X ^ (2 ^ r)) ^ (2 * 2 ^ (t - 1)) = X ^ (2 ^ (r + t)) := by
    rw [h2k, ← pow_mul, ← pow_add]
  rw [hv2k, h2k, hvk] at hmono
  omega

private theorem nielsen_prod_bound_deng (m : ℕ) (hm : 1 ≤ m) :
    ∀ (l : List ℕ) (A B : ℕ),
      l.length = m →
      (∀ x ∈ l, 2 ≤ x) →
      l.Pairwise (· ≤ ·) →
      1 ≤ A →
      A < B →
      B * (l.map (· - 1)).prod ≤ A * l.prod →
      A * (l.take (m - 1)).prod < B * ((l.take (m - 1)).map (· - 1)).prod →
      A * l.prod + (A + 1) ^ (2 ^ (m - 1)) ≤ (A + 1) ^ (2 ^ m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro l A B hlen hge2 hsort hA hAB hprod hprev
    by_cases hm1 : m = 1
    · subst hm1
      rw [List.length_eq_one_iff] at hlen
      rcases hlen with ⟨x, rfl⟩
      have hx2 : 2 ≤ x := hge2 x (List.mem_cons_self ..)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod ⊢
      have hle : (A + 1) * (x - 1) ≤ A * x :=
        le_trans (Nat.mul_le_mul_right (x - 1) (by omega : A + 1 ≤ B)) hprod
      have hx_le : x ≤ A + 1 := by
        have h1 : (A + 1) * (x - 1) + (A + 1) = A * x + x := by
          have : (x - 1) + 1 = x := by omega
          calc
            (A + 1) * (x - 1) + (A + 1) = (A + 1) * ((x - 1) + 1) := by ring
            _ = (A + 1) * x := by rw [this]
            _ = A * x + x := by ring
        omega
      rw [Nat.sub_self, pow_zero, pow_one, pow_one]
      calc
        A * x + (A + 1) ≤ A * (A + 1) + (A + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left A hx_le) (A + 1)
        _ = (A + 1) ^ 2 := by ring
    · have hm2 : 2 ≤ m := by omega
      have hA1_prod : (A + 1) * (l.map (· - 1)).prod ≤ A * l.prod :=
        le_trans (Nat.mul_le_mul_right _ (by omega : A + 1 ≤ B)) hprod
      obtain ⟨r, hr1, hrm, hr_le, hr_prev⟩ :=
        exists_minimal_prefix (l := l) (A := A) (B := A + 1) (by omega) hA1_prod
      rw [hlen] at hrm
      by_cases hrl : r < m
      · let l₁ := l.take r
        let l₂ := l.drop r
        have hl₁_len : l₁.length = r := by dsimp only [l₁]; rw [List.length_take, hlen]; omega
        have hl₂_len : l₂.length = m - r := by dsimp only [l₂]; rw [List.length_drop, hlen]
        have hl₁_ge2 : ∀ y ∈ l₁, 2 ≤ y := fun y hy ↦ hge2 y (List.mem_of_mem_take hy)
        have hl₂_ge2 : ∀ y ∈ l₂, 2 ≤ y := fun y hy ↦ hge2 y (List.mem_of_mem_drop hy)
        have hl₁_sort : l₁.Pairwise (· ≤ ·) := pairwise_take hsort r
        have hl₂_sort : l₂.Pairwise (· ≤ ·) := pairwise_drop hsort r
        have hl₁_prev : A * (l₁.take (r - 1)).prod <
            (A + 1) * ((l₁.take (r - 1)).map (· - 1)).prod := by
          have : l₁.take (r - 1) = l.take (r - 1) := by
            dsimp only [l₁]
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rwa [this]
        have h1 := ih r hrl hr1 l₁ A (A + 1) hl₁_len hl₁_ge2 hl₁_sort hA (by omega) hr_le hl₁_prev
        let A' := A * l₁.prod
        let B' := B * (l₁.map (· - 1)).prod
        have hA'_pos : 1 ≤ A' := Nat.mul_pos (by omega) (prod_pos_of_ge_two hl₁_ge2)
        have hA'ltB' : A' < B' :=
          ratio_antitone_prefix hge2 (by omega : r ≤ m - 1) hprev
        have hsplit : l₁ ++ l₂ = l := List.take_append_drop r l
        have hprod_split : l₁.prod * l₂.prod = l.prod := by rw [← List.prod_append, hsplit]
        have hpred_split : (l₁.map (· - 1)).prod * (l₂.map (· - 1)).prod =
            (l.map (· - 1)).prod := by
          rw [← List.prod_append, ← List.map_append, hsplit]
        have hl₂_prod : B' * (l₂.map (· - 1)).prod ≤ A' * l₂.prod := by
          dsimp only [A', B']
          rw [mul_assoc, hpred_split, mul_assoc, hprod_split]
          exact hprod
        have hl₂_take : l₁ ++ l₂.take (m - r - 1) = l.take (m - 1) := by
          have hsub : m - 1 - r = m - r - 1 := by omega
          rw [← hsub]
          exact take_append_drop_take l (by omega : r ≤ m - 1)
        have hl₂_prev : A' * (l₂.take (m - r - 1)).prod <
            B' * ((l₂.take (m - r - 1)).map (· - 1)).prod := by
          dsimp only [A', B']
          rw [mul_assoc, ← List.prod_append, hl₂_take,
            mul_assoc, ← List.prod_append, ← List.map_append, hl₂_take]
          exact hprev
        have h2 := ih (m - r) (by omega) (by omega) l₂ A' B' hl₂_len hl₂_ge2 hl₂_sort
          hA'_pos hA'ltB' hl₂_prod hl₂_prev
        have hA'l₂ : A' * l₂.prod = A * l.prod := by
          dsimp only [A']
          rw [mul_assoc, hprod_split]
        rw [hA'l₂] at h2
        have hA'1 : A' + 1 ≤ (A + 1) ^ (2 ^ r) := by
          have hpow1 : 1 ≤ (A + 1) ^ (2 ^ (r - 1)) := Nat.one_le_pow _ _ (by omega)
          dsimp only [A']
          omega
        have hcomb := combine_prefix_suffix_bound (P := A * l.prod) (A' := A') (X := A + 1)
          (r := r) (t := m - r) (by omega) hA'1 h2
        rwa [Nat.add_sub_of_le (by omega : r ≤ m)] at hcomb
      · have hreq : r = m := by omega
        subst hreq
        have htake_m : l.take r = l := by rw [← hlen, List.take_length]
        rw [htake_m] at hr_le
        cases hl_eq : l with
        | nil => rw [hl_eq, List.length_nil] at hlen; omega
        | cons x xs =>
          rw [hl_eq] at hlen hge2 hsort hr_le hr_prev
          have hxs_len : xs.length = r - 1 := by simp only [List.length_cons] at hlen; omega
          have hx2 : 2 ≤ x := hge2 x (List.mem_cons_self ..)
          have hxs_ge2 : ∀ y ∈ xs, 2 ≤ y := fun y hy ↦ hge2 y (List.mem_cons_of_mem x hy)
          have hx_le_xs : ∀ y ∈ xs, x ≤ y := (List.pairwise_cons.mp hsort).1
          have hxs_sort : xs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
          have hx_gt : A + 2 ≤ x := by
            have h1 := ratio_antitone_prefix (l := x :: xs) (A := A) (B := A + 1)
              (r := 1) (k := r - 1) hge2 (by omega) hr_prev
            simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, mul_one] at h1
            have hsub : (A + 1) * (x - 1) + (A + 1) = A * x + x := by
              have : (x - 1) + 1 = x := by omega
              calc
                (A + 1) * (x - 1) + (A + 1) = (A + 1) * ((x - 1) + 1) := by ring
                _ = (A + 1) * x := by rw [this]
                _ = A * x + x := by ring
            omega
          set X := A + 1
          set d := x - X
          have hX2 : 2 ≤ X := by omega
          have hd1 : 1 ≤ d := by omega
          have hx_eq : x = X + d := by omega
          have hAx_id : X * (x - 1) = A * x + d := by
            have h1 : x - 1 = A + d := by omega
            rw [h1, hx_eq]
            dsimp only [X]
            ring
          have hxs_prod_ineq : (A * x + d) * (xs.map (· - 1)).prod ≤ (A * x) * xs.prod := by
            simp only [List.map_cons, List.prod_cons] at hr_le
            calc
              (A * x + d) * (xs.map (· - 1)).prod
                = (X * (x - 1)) * (xs.map (· - 1)).prod := by rw [hAx_id]
              _ = (A + 1) * ((x - 1) * (xs.map (· - 1)).prod) := by dsimp only [X]; ring
              _ ≤ A * (x * xs.prod) := hr_le
              _ = (A * x) * xs.prod := by ring
          have hxs_prev_ineq : (A * x) * (xs.take (r - 2)).prod <
              (A * x + d) * ((xs.take (r - 2)).map (· - 1)).prod := by
            have htake_eq : (x :: xs).take (r - 1) = x :: xs.take (r - 2) := by
              rw [show r - 1 = (r - 2) + 1 by omega, List.take_succ_cons]
            rw [htake_eq] at hr_prev
            simp only [List.map_cons, List.prod_cons] at hr_prev
            calc
              (A * x) * (xs.take (r - 2)).prod
                = A * (x * (xs.take (r - 2)).prod) := by ring
              _ < (A + 1) * ((x - 1) * ((xs.take (r - 2)).map (· - 1)).prod) := hr_prev
              _ = (X * (x - 1)) * ((xs.take (r - 2)).map (· - 1)).prod := by dsimp only [X]; ring
              _ = (A * x + d) * ((xs.take (r - 2)).map (· - 1)).prod := by rw [hAx_id]
          by_cases hd_eq1 : d = 1
          · have hxs_bound := ih (r - 1) (by omega) (by omega) xs (A * x) (A * x + 1)
              hxs_len hxs_ge2 hxs_sort (Nat.mul_pos (by omega) (by omega)) (by omega)
              (by simpa only [hd_eq1] using hxs_prod_ineq)
              (by rw [show r - 1 - 1 = r - 2 by omega]; simpa only [hd_eq1] using hxs_prev_ineq)
            have hAx1 : A * x + 1 = X ^ 2 := by
              rw [hx_eq, hd_eq1]
              dsimp only [X]
              ring
            have hp1 : (A * x + 1) ^ (2 ^ (r - 1 - 1)) = X ^ (2 ^ (r - 1)) := by
              rw [hAx1, ← pow_mul, ← pow_succ', show r - 1 - 1 + 1 = r - 1 by omega]
            have hp2 : (A * x + 1) ^ (2 ^ (r - 1)) = X ^ (2 ^ r) := by
              rw [hAx1, ← pow_mul, ← pow_succ', show r - 1 + 1 = r by omega]
            rw [hp1, hp2] at hxs_bound
            simpa only [List.prod_cons, mul_assoc] using hxs_bound
          · have hd2 : 2 ≤ d := by omega
            by_cases hr2 : r = 2
            · subst hr2
              rw [show 2 - 1 = 1 by rfl, List.length_eq_one_iff] at hxs_len
              rcases hxs_len with ⟨y, rfl⟩
              have hxy : x ≤ y := hx_le_xs y (List.mem_cons_self ..)
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                mul_one] at hr_le ⊢
              rw [show 2 - 1 = 1 by rfl, pow_one, show 2 ^ 2 = 4 by norm_num]
              have hle2 : (A + 1) * (x - 1) * (y - 1) ≤ A * x * y := by
                dsimp only [X] at hr_le
                linarith
              have hm2_res := nielsen_case_m2 hA hx_gt hxy hle2
              calc
                A * (x * y) + (A + 1) ^ 2 = A * x * y + (A + 1) ^ 2 := by ring
                _ ≤ (A + 1) ^ 4 := hm2_res
            · have hr3 : 3 ≤ r := by omega
              let C := (A * x + d - 1) / d
              have hC_spec := ceil_div_spec (n := A * x) (d := d) hd1
              dsimp only at hC_spec
              obtain ⟨hAx_le_dC, hdC_le, _⟩ := hC_spec
              change A * x ≤ d * C at hAx_le_dC
              change d * C ≤ A * x + d - 1 at hdC_le
              have hC_pos : 1 ≤ C := by
                rcases Nat.eq_zero_or_pos C with hC0 | hCpos
                · rw [hC0, mul_zero] at hAx_le_dC
                  have : 1 ≤ A * x := Nat.mul_pos (by omega) (by omega)
                  omega
                · exact hCpos
              have hC_xs : (C + 1) * (xs.map (· - 1)).prod ≤ C * xs.prod := by
                obtain ⟨Δ, hΔ⟩ := Nat.exists_eq_add_of_le hAx_le_dC
                have hmul : d * ((C + 1) * (xs.map (· - 1)).prod) ≤ d * (C * xs.prod) := by
                  calc
                    d * ((C + 1) * (xs.map (· - 1)).prod)
                      = (d * C + d) * (xs.map (· - 1)).prod := by ring
                    _ = (A * x + d) * (xs.map (· - 1)).prod + Δ * (xs.map (· - 1)).prod := by
                        rw [hΔ]; ring
                    _ ≤ (A * x) * xs.prod + Δ * xs.prod :=
                        Nat.add_le_add hxs_prod_ineq (Nat.mul_le_mul_left Δ (predProd_le_prod xs))
                    _ = (A * x + Δ) * xs.prod := by ring
                    _ = d * (C * xs.prod) := by rw [← hΔ]; ring
                exact Nat.le_of_mul_le_mul_left hmul (by omega)
              obtain ⟨s, hs1, hs_le_len, hs_le, hs_prev⟩ :=
                exists_minimal_prefix (l := xs) (A := C) (B := C + 1) (by omega) hC_xs
              rw [hxs_len] at hs_le_len
              let ys := xs.take s
              have hys_len : ys.length = s := by
                dsimp only [ys]; rw [List.length_take, hxs_len]; omega
              have hys_ge2 : ∀ y ∈ ys, 2 ≤ y := fun y hy ↦ hxs_ge2 y (List.mem_of_mem_take hy)
              have hx_le_ys : ∀ y ∈ ys, x ≤ y := fun y hy ↦ hx_le_xs y (List.mem_of_mem_take hy)
              have hys_sort : ys.Pairwise (· ≤ ·) := pairwise_take hxs_sort s
              have hprefix_bound : A * x * ys.prod + X ^ (2 ^ s) ≤ X ^ (2 ^ (s + 1)) := by
                by_cases hs_eq1 : s = 1
                · subst hs_eq1
                  rw [List.length_eq_one_iff] at hys_len
                  rcases hys_len with ⟨y, hys_eq⟩
                  have hy_ge : x ≤ y := hx_le_ys y (by rw [hys_eq]; exact List.mem_cons_self ..)
                  have hy_le : y ≤ C + 1 := by
                    change (C + 1) * (ys.map (· - 1)).prod ≤ C * ys.prod at hs_le
                    rw [hys_eq] at hs_le
                    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                      mul_one] at hs_le
                    have hsub : (C + 1) * (y - 1) + (C + 1) = C * y + y := by
                      have : (y - 1) + 1 = y := by omega
                      calc
                        (C + 1) * (y - 1) + (C + 1) = (C + 1) * ((y - 1) + 1) := by ring
                        _ = (C + 1) * y := by rw [this]
                        _ = C * y + y := by ring
                    omega
                  rw [hys_eq, List.prod_cons, List.prod_nil, mul_one,
                    show 2 ^ 1 = 2 by norm_num, show 2 ^ (1 + 1) = 4 by norm_num]
                  rw [hx_eq] at hdC_le hy_ge ⊢
                  exact nielsen_subcase_s1 hA hd2 hdC_le hy_ge hy_le
                · have hs2 : 2 ≤ s := by omega
                  have hys_prev : C * (ys.take (s - 1)).prod <
                      (C + 1) * ((ys.take (s - 1)).map (· - 1)).prod := by
                    have : ys.take (s - 1) = xs.take (s - 1) := by
                      dsimp only [ys]; rw [List.take_take, Nat.min_eq_left (by omega)]
                    rwa [this]
                  have hys_ih := ih s (by omega) hs1 ys C (C + 1) hys_len hys_ge2 hys_sort
                    hC_pos (by omega) hs_le hys_prev
                  have hC_eq_X : C = ((X - 1) * (X + d) + d - 1) / d := by
                    dsimp only [C]
                    rw [show X - 1 = A by omega, ← hx_eq]
                  have hmul_ih : A * x * ys.prod + d * (C + 1) ^ (2 ^ (s - 1)) ≤
                      d * (C + 1) ^ (2 ^ s) := by
                    have h1 := Nat.mul_le_mul_left d hys_ih
                    rw [mul_add] at h1
                    have h2 : A * x * ys.prod ≤ d * (C * ys.prod) := by
                      calc
                        A * x * ys.prod ≤ (d * C) * ys.prod := Nat.mul_le_mul_right _ hAx_le_dC
                        _ = d * (C * ys.prod) := by ring
                    omega
                  by_cases hdX : d ≤ X
                  · have hsmall := nielsen_subcase_sge2_small_d hX2 hd2 hdX hs2 hC_eq_X
                    omega
                  · have hdX' : X + 1 ≤ d := by omega
                    have hlt_head : X + d < s * (C + 1) := by
                      rw [← hx_eq]
                      exact head_lt_mul_of_sorted_le hys_len hs2 hx2 hx_le_ys hs_le
                    have hlarge := nielsen_subcase_sge2_large_d hX2 hdX' hs2 hC_eq_X hlt_head
                    omega
              by_cases hs_full : s = r - 1
              · have hys_eq_xs : ys = xs := by
                  dsimp only [ys]
                  rw [hs_full, ← hxs_len, List.take_length]
                rw [hys_eq_xs, hs_full, show r - 1 + 1 = r by omega] at hprefix_bound
                simpa only [List.prod_cons, mul_assoc] using hprefix_bound
              · have hs_lt : s < r - 1 := by omega
                let zs := xs.drop s
                let t := r - 1 - s
                have ht1 : 1 ≤ t := by omega
                have hzs_len : zs.length = t := by
                  dsimp only [zs, t]; rw [List.length_drop, hxs_len]
                have hzs_ge2 : ∀ y ∈ zs, 2 ≤ y := fun y hy ↦ hxs_ge2 y (List.mem_of_mem_drop hy)
                have hzs_sort : zs.Pairwise (· ≤ ·) := pairwise_drop hxs_sort s
                let A'' := A * x * ys.prod
                let B'' := (A + 1) * (x - 1) * (ys.map (· - 1)).prod
                have hA''_pos : 1 ≤ A'' :=
                  Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (prod_pos_of_ge_two hys_ge2)
                have htake_s1 : (x :: xs).take (s + 1) = x :: ys := by
                  dsimp only [ys]; rw [List.take_succ_cons]
                have hA''_lt_B'' : A'' < B'' := by
                  have h1 := ratio_antitone_prefix (l := x :: xs) (A := A) (B := A + 1)
                    (r := s + 1) (k := r - 1) hge2 (by omega) hr_prev
                  rw [htake_s1] at h1
                  simp only [List.map_cons, List.prod_cons] at h1
                  dsimp only [A'', B'']
                  linarith
                have hxs_split : ys ++ zs = xs := List.take_append_drop s xs
                have hzs_prod_eq : ys.prod * zs.prod = xs.prod := by
                  rw [← List.prod_append, hxs_split]
                have hzs_pred_eq : (ys.map (· - 1)).prod * (zs.map (· - 1)).prod =
                    (xs.map (· - 1)).prod := by
                  rw [← List.prod_append, ← List.map_append, hxs_split]
                have hzs_prod : B'' * (zs.map (· - 1)).prod ≤ A'' * zs.prod := by
                  simp only [List.map_cons, List.prod_cons] at hr_le
                  dsimp only [A'', B'', X] at hr_le ⊢
                  calc
                    (A + 1) * (x - 1) * (ys.map (· - 1)).prod * (zs.map (· - 1)).prod
                      = (A + 1) * ((x - 1) * ((ys.map (· - 1)).prod *
                          (zs.map (· - 1)).prod)) := by ring
                    _ = (A + 1) * ((x - 1) * (xs.map (· - 1)).prod) := by rw [hzs_pred_eq]
                    _ ≤ A * (x * xs.prod) := hr_le
                    _ = A * (x * (ys.prod * zs.prod)) := by rw [hzs_prod_eq]
                    _ = A * x * ys.prod * zs.prod := by ring
                have hzs_take : ys ++ zs.take (t - 1) = xs.take (r - 2) := by
                  have hsub : r - 2 - s = t - 1 := by omega
                  rw [← hsub]
                  exact take_append_drop_take xs (by omega : s ≤ r - 2)
                have hzs_prev : A'' * (zs.take (t - 1)).prod <
                    B'' * ((zs.take (t - 1)).map (· - 1)).prod := by
                  have htake_r1 : (x :: xs).take (r - 1) = x :: xs.take (r - 2) := by
                    rw [show r - 1 = (r - 2) + 1 by omega, List.take_succ_cons]
                  rw [htake_r1] at hr_prev
                  simp only [List.map_cons, List.prod_cons] at hr_prev
                  have hp_take : ys.prod * (zs.take (t - 1)).prod = (xs.take (r - 2)).prod := by
                    rw [← List.prod_append, hzs_take]
                  have hq_take : (ys.map (· - 1)).prod * ((zs.take (t - 1)).map (· - 1)).prod =
                      ((xs.take (r - 2)).map (· - 1)).prod := by
                    rw [← List.prod_append, ← List.map_append, hzs_take]
                  dsimp only [A'', B'', X] at hr_prev ⊢
                  calc
                    A * x * ys.prod * (zs.take (t - 1)).prod
                      = A * (x * (ys.prod * (zs.take (t - 1)).prod)) := by ring
                    _ = A * (x * (xs.take (r - 2)).prod) := by rw [hp_take]
                    _ < (A + 1) * ((x - 1) * ((xs.take (r - 2)).map (· - 1)).prod) := hr_prev
                    _ = (A + 1) * ((x - 1) * ((ys.map (· - 1)).prod *
                          ((zs.take (t - 1)).map (· - 1)).prod)) := by rw [hq_take]
                    _ = (A + 1) * (x - 1) * (ys.map (· - 1)).prod *
                          ((zs.take (t - 1)).map (· - 1)).prod := by ring
                have hzs_ih := ih t (by omega) ht1 zs A'' B'' hzs_len hzs_ge2 hzs_sort
                  hA''_pos hA''_lt_B'' hzs_prod hzs_prev
                have hA''zs : A'' * zs.prod = A * (x :: xs).prod := by
                  dsimp only [A'']
                  rw [mul_assoc, hzs_prod_eq, List.prod_cons, mul_assoc]
                rw [hA''zs] at hzs_ih
                have hA''1 : A'' + 1 ≤ X ^ (2 ^ (s + 1)) := by
                  have hpow1 : 1 ≤ X ^ (2 ^ s) := Nat.one_le_pow _ _ (by omega)
                  dsimp only [A'']
                  omega
                have hcomb := combine_prefix_suffix_bound (P := A * (x :: xs).prod) (A' := A'')
                  (X := X) (r := s + 1) (t := t) ht1 hA''1 hzs_ih
                rwa [show s + 1 + t = r by omega] at hcomb

private def partA (n : ℕ) (W Z : Finset ℕ) : ℕ :=
  (∏ p ∈ Z, σ 1 (p ^ n.factorization p)) * (∏ p ∈ W, p)

private def partB (n : ℕ) (W Z : Finset ℕ) : ℕ :=
  2 * (∏ p ∈ Z, p ^ n.factorization p) * (∏ p ∈ W, (p - 1))

private theorem prod_union_three {ι : Type*} [DecidableEq ι] {U W Z : Finset ι}
    (hUW : Disjoint U W) (hUZ : Disjoint U Z) (hWZ : Disjoint W Z) (f : ι → ℕ) :
    ∏ x ∈ U ∪ W ∪ Z, f x = (∏ x ∈ U, f x) * (∏ x ∈ W, f x) * (∏ x ∈ Z, f x) := by
  rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hUZ, hWZ⟩), Finset.prod_union hUW]

private theorem partition_ratio_identity {n : ℕ} (hperf : Nat.Perfect n)
    {U W Z : Finset ℕ} (hUW : Disjoint U W) (hUZ : Disjoint U Z) (hWZ : Disjoint W Z)
    (hpart : U ∪ W ∪ Z = n.primeFactors) :
    partA n W Z * (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
        (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1)) =
      partB n W Z * (∏ p ∈ U, p ^ n.factorization p) *
        (∏ p ∈ W, p ^ (n.factorization p + 1)) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hW_sub : W ⊆ n.primeFactors := by
    rw [← hpart]
    exact subset_trans Finset.subset_union_right Finset.subset_union_left
  have hW_pred : ∏ p ∈ W, (p ^ (n.factorization p + 1) - 1) =
      (∏ p ∈ W, (p - 1)) * (∏ p ∈ W, σ 1 (p ^ n.factorization p)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hgeom := pred_mul_sigma_prime_pow (Nat.prime_of_mem_primeFactors (hW_sub hp))
      (n.factorization p)
    omega
  have hW_pow : ∏ p ∈ W, p ^ (n.factorization p + 1) =
      (∏ p ∈ W, p) * (∏ p ∈ W, p ^ n.factorization p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ pow_succ' p _
  have hσ_tot : (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
      (∏ p ∈ W, σ 1 (p ^ n.factorization p)) *
      (∏ p ∈ Z, σ 1 (p ^ n.factorization p)) = 2 * n := by
    rw [← prod_union_three hUW hUZ hWZ, hpart,
      ← Assumptions.Proofs.sigma_one_eq_prod_primeFactors hn0,
      sigma_one_eq_two_mul_of_perfect hperf]
  have hn_tot : (∏ p ∈ U, p ^ n.factorization p) *
      (∏ p ∈ W, p ^ n.factorization p) *
      (∏ p ∈ Z, p ^ n.factorization p) = n := by
    rw [← prod_union_three hUW hUZ hWZ, hpart, prod_pow_primeFactors_eq hn0]
  unfold partA partB
  rw [hW_pred, hW_pow]
  calc
    (∏ p ∈ Z, σ 1 (p ^ n.factorization p)) * (∏ p ∈ W, p) *
        (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
        ((∏ p ∈ W, (p - 1)) * (∏ p ∈ W, σ 1 (p ^ n.factorization p)))
      = (∏ p ∈ W, p) * (∏ p ∈ W, (p - 1)) *
          ((∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
            (∏ p ∈ W, σ 1 (p ^ n.factorization p)) *
            (∏ p ∈ Z, σ 1 (p ^ n.factorization p))) := by ring
    _ = (∏ p ∈ W, p) * (∏ p ∈ W, (p - 1)) * (2 * n) := by rw [hσ_tot]
    _ = 2 * (∏ p ∈ W, p) * (∏ p ∈ W, (p - 1)) * n := by ring
    _ = 2 * (∏ p ∈ W, p) * (∏ p ∈ W, (p - 1)) *
          ((∏ p ∈ U, p ^ n.factorization p) *
            (∏ p ∈ W, p ^ n.factorization p) *
            (∏ p ∈ Z, p ^ n.factorization p)) := by rw [hn_tot]
    _ = 2 * (∏ p ∈ Z, p ^ n.factorization p) * (∏ p ∈ W, (p - 1)) *
          (∏ p ∈ U, p ^ n.factorization p) *
          ((∏ p ∈ W, p) * (∏ p ∈ W, p ^ n.factorization p)) := by ring

private theorem partA_pos {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    {W Z : Finset ℕ} (hW : W ⊆ n.primeFactors) (hZ : Z ⊆ n.primeFactors) :
    1 ≤ partA n W Z := by
  unfold partA
  have h1 : 0 < ∏ p ∈ Z, σ 1 (p ^ n.factorization p) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    obtain ⟨hp_prime, _, _, he1⟩ := odd_mem_primeFactors hodd hperf (hZ hp)
    exact lt_trans (pow_pos hp_prime.pos _) (self_lt_sigma_prime_pow hp_prime he1)
  have h2 : 0 < ∏ p ∈ W, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (hW hp)).pos
  exact Nat.mul_pos h1 h2

private theorem partB_pos {n : ℕ}
    {W Z : Finset ℕ} (hW : W ⊆ n.primeFactors) (hZ : Z ⊆ n.primeFactors) :
    1 ≤ partB n W Z := by
  unfold partB
  have h1 : 0 < ∏ p ∈ Z, p ^ n.factorization p :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors (hZ hp)).pos _
  have h2 : 0 < ∏ p ∈ W, (p - 1) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have := (Nat.prime_of_mem_primeFactors (hW hp)).two_le
    omega
  exact Nat.mul_pos (Nat.mul_pos (by decide) h1) h2

private theorem partition_A_ne_B {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    {U W Z : Finset ℕ} (hUW : Disjoint U W) (hUZ : Disjoint U Z) (hWZ : Disjoint W Z)
    (hpart : U ∪ W ∪ Z = n.primeFactors) (hne : U.Nonempty ∨ W.Nonempty) :
    partA n W Z ≠ partB n W Z := by
  have hU_sub : U ⊆ n.primeFactors := by
    rw [← hpart]
    exact subset_trans Finset.subset_union_left Finset.subset_union_left
  have hW_sub : W ⊆ n.primeFactors := by
    rw [← hpart]
    exact subset_trans Finset.subset_union_right Finset.subset_union_left
  have hZ_sub : Z ⊆ n.primeFactors := by
    rw [← hpart]
    exact Finset.subset_union_right
  by_cases hWne : W.Nonempty
  · obtain ⟨p₀, hp₀W⟩ := hWne
    obtain ⟨_, hp₀_odd, _, _⟩ := odd_mem_primeFactors hodd hperf (hW_sub hp₀W)
    have h2_pred : 2 ∣ p₀ - 1 := by
      have := Nat.odd_iff.mp hp₀_odd
      omega
    have h2_prod : 2 ∣ ∏ p ∈ W, (p - 1) := dvd_trans h2_pred (Finset.dvd_prod_of_mem _ hp₀W)
    have h4_B : 4 ∣ partB n W Z := by
      unfold partB
      rcases h2_prod with ⟨k, hk⟩
      refine ⟨(∏ p ∈ Z, p ^ n.factorization p) * k, ?_⟩
      rw [hk]
      ring
    have h4_not_A : ¬ (4 ∣ partA n W Z) := by
      intro h4A
      unfold partA at h4A
      have hprodW_odd : Odd (∏ p ∈ W, p) :=
        odd_finset_prod W id fun p hp ↦ (odd_mem_primeFactors hodd hperf (hW_sub hp)).2.1
      have hcop4 : Nat.Coprime 4 (∏ p ∈ W, p) := by
        simpa only [show (4 : ℕ) = 2 ^ 2 by rfl] using hprodW_odd.coprime_two_left.pow_left 2
      have h4_Z : 4 ∣ ∏ p ∈ Z, σ 1 (p ^ n.factorization p) :=
        hcop4.dvd_of_dvd_mul_right h4A
      have hZ_dvd_2n : (∏ p ∈ Z, σ 1 (p ^ n.factorization p)) ∣ 2 * n := by
        rw [← sigma_one_eq_two_mul_of_perfect hperf,
          Assumptions.Proofs.sigma_one_eq_prod_primeFactors hperf.2.ne']
        exact Finset.prod_dvd_prod_of_subset Z n.primeFactors _ hZ_sub
      have h4_2n : 4 ∣ 2 * n := dvd_trans h4_Z hZ_dvd_2n
      rcases h4_2n with ⟨k, hk⟩
      have hev : Even n := ⟨k, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    intro heq
    rw [heq] at h4_not_A
    exact h4_not_A h4_B
  · have hW_emp : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hWne
    subst hW_emp
    have hUne : U.Nonempty := hne.resolve_right hWne
    have hid := partition_ratio_identity hperf hUW hUZ hWZ hpart
    simp only [Finset.prod_empty, mul_one] at hid
    have hprod_lt : ∏ p ∈ U, p ^ n.factorization p < ∏ p ∈ U, σ 1 (p ^ n.factorization p) := by
      refine Finset.prod_lt_prod_of_nonempty₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_) hUne
      · exact pow_pos (Nat.prime_of_mem_primeFactors (hU_sub hp)).pos _
      · obtain ⟨hp_prime, _, _, he1⟩ := odd_mem_primeFactors hodd hperf (hU_sub hp)
        exact self_lt_sigma_prime_pow hp_prime he1
    have hA_pos : 0 < partA n ∅ Z := partA_pos hodd hperf hW_sub hZ_sub
    intro heq
    rw [heq] at hid hA_pos
    have hlt := Nat.mul_lt_mul_of_pos_left hprod_lt hA_pos
    omega

/-- Forward alternating Down/Up `(U, W, Z)` state machine stopping at the unique
Final Up-Phase `(U = ∅, W = D, Z = T)`. -/
private theorem final_up_phase_induction {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    ∀ m : ℕ, ∀ U W Z : Finset ℕ,
      Disjoint U W → Disjoint U Z → Disjoint W Z →
      U ∪ W ∪ Z = n.primeFactors →
      U.Nonempty →
      2 * U.card + W.card = m →
      min (partA n W Z) (partB n W Z) + 1 ≤ 2 ^ (2 ^ (2 * omega n - m)) →
      ∃ D T : Finset ℕ,
        Disjoint D T ∧
        D ∪ T = n.primeFactors ∧
        D.Nonempty ∧
        partB n D T < partA n D T ∧
        partA n D T + 1 ≤ 2 ^ (2 ^ (2 * omega n - D.card)) ∧
        (D.card = 1 → partA n ∅ T + 1 ≤ 2 ^ (2 ^ (2 * omega n - 2))) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U W Z hUW hUZ hWZ hpart hUne hm hinv
    have hU_sub : U ⊆ n.primeFactors := by
      rw [← hpart]
      exact subset_trans Finset.subset_union_left Finset.subset_union_left
    have hW_sub : W ⊆ n.primeFactors := by
      rw [← hpart]
      exact subset_trans Finset.subset_union_right Finset.subset_union_left
    have hZ_sub : Z ⊆ n.primeFactors := by
      rw [← hpart]
      exact Finset.subset_union_right
    have hcard_sum : U.card + W.card + Z.card = omega n := by
      unfold omega
      rw [← hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hUZ, hWZ⟩),
        Finset.card_union_of_disjoint hUW]
    have hm_le : m ≤ 2 * omega n := by omega
    have hAneB : partA n W Z ≠ partB n W Z :=
      partition_A_ne_B hodd hperf hUW hUZ hWZ hpart (Or.inl hUne)
    have hA_pos : 1 ≤ partA n W Z := partA_pos hodd hperf hW_sub hZ_sub
    have hB_pos : 1 ≤ partB n W Z := partB_pos hW_sub hZ_sub
    have hid := partition_ratio_identity hperf hUW hUZ hWZ hpart
    rcases lt_or_gt_of_ne hAneB with hAltB | hBltA
    · -- Down step: `partA < partB`
      rw [min_eq_left (le_of_lt hAltB)] at hinv
      have hU_ineq : partB n W Z * (∏ p ∈ U, (p - 1)) ≤ partA n W Z * (∏ p ∈ U, p) := by
        have h1 : (∏ p ∈ U, (p - 1)) * (∏ p ∈ U, σ 1 (p ^ n.factorization p)) ≤
            (∏ p ∈ U, p) * (∏ p ∈ U, p ^ n.factorization p) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun p hp ↦ ?_
          have hgeom := pred_mul_sigma_prime_pow (Nat.prime_of_mem_primeFactors (hU_sub hp))
            (n.factorization p)
          rw [pow_succ'] at hgeom
          omega
        have h2 : ∏ p ∈ W, (p ^ (n.factorization p + 1) - 1) ≤
            ∏ p ∈ W, p ^ (n.factorization p + 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun _ _ ↦ Nat.sub_le _ 1
        have hden_pos : 0 < (∏ p ∈ U, p ^ n.factorization p) *
            (∏ p ∈ W, p ^ (n.factorization p + 1)) := by
          refine Nat.mul_pos (Finset.prod_pos fun p hp ↦ ?_) (Finset.prod_pos fun p hp ↦ ?_)
          · exact pow_pos (Nat.prime_of_mem_primeFactors (hU_sub hp)).pos _
          · exact pow_pos (Nat.prime_of_mem_primeFactors (hW_sub hp)).pos _
        have hmul :
            (partB n W Z * (∏ p ∈ U, (p - 1))) *
                ((∏ p ∈ U, p ^ n.factorization p) * (∏ p ∈ W, p ^ (n.factorization p + 1))) ≤
              (partA n W Z * (∏ p ∈ U, p)) *
                ((∏ p ∈ U, p ^ n.factorization p) * (∏ p ∈ W, p ^ (n.factorization p + 1))) := by
          calc
            (partB n W Z * (∏ p ∈ U, (p - 1))) *
                ((∏ p ∈ U, p ^ n.factorization p) * (∏ p ∈ W, p ^ (n.factorization p + 1)))
              = (∏ p ∈ U, (p - 1)) * (partB n W Z * (∏ p ∈ U, p ^ n.factorization p) *
                  (∏ p ∈ W, p ^ (n.factorization p + 1))) := by ring
            _ = (∏ p ∈ U, (p - 1)) * (partA n W Z * (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
                  (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1))) := by rw [← hid]
            _ = partA n W Z *
                  (((∏ p ∈ U, (p - 1)) * (∏ p ∈ U, σ 1 (p ^ n.factorization p))) *
                    (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1))) := by ring
            _ ≤ partA n W Z *
                  (((∏ p ∈ U, p) * (∏ p ∈ U, p ^ n.factorization p)) *
                    (∏ p ∈ W, p ^ (n.factorization p + 1))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
            _ = (partA n W Z * (∏ p ∈ U, p)) *
                  ((∏ p ∈ U, p ^ n.factorization p) * (∏ p ∈ W, p ^ (n.factorization p + 1))) := by
                ring
        exact Nat.le_of_mul_le_mul_right hmul hden_pos
      let l : List ℕ := U.sort (· ≤ ·)
      have hl_nodup : l.Nodup := Finset.sort_nodup U (· ≤ ·)
      have hl_len : l.length = U.card := Finset.length_sort (· ≤ ·)
      have hl_sort : l.Pairwise (· ≤ ·) := Finset.pairwise_sort U (· ≤ ·)
      have hl_toFinset : l.toFinset = U := Finset.sort_toFinset U (· ≤ ·)
      have hl_ge2 : ∀ p ∈ l, 2 ≤ p := fun p hp ↦ by
        have hpU : p ∈ U := (Finset.mem_sort (r := (· ≤ ·))).mp hp
        exact (Nat.prime_of_mem_primeFactors (hU_sub hpU)).two_le
      have hl_prod : l.prod = ∏ p ∈ U, p := by
        have h := List.prod_toFinset (f := id) hl_nodup
        rw [hl_toFinset, List.map_id] at h
        exact h.symm
      have hl_pred : (l.map (· - 1)).prod = ∏ p ∈ U, (p - 1) := by
        have h := List.prod_toFinset (f := fun x : ℕ ↦ x - 1) hl_nodup
        rw [hl_toFinset] at h
        exact h.symm
      rw [← hl_pred, ← hl_prod] at hU_ineq
      obtain ⟨r, hr1, hrl, hr_le, hr_prev⟩ :=
        exists_minimal_prefix (l := l) (A := partA n W Z) (B := partB n W Z) hAltB hU_ineq
      let l₁ := l.take r
      have hl₁_len : l₁.length = r := by dsimp only [l₁]; rw [List.length_take]; omega
      have hl₁_nodup : l₁.Nodup := hl_nodup.sublist (List.take_sublist r l)
      have hl₁_ge2 : ∀ p ∈ l₁, 2 ≤ p := fun p hp ↦ hl_ge2 p (List.mem_of_mem_take hp)
      have hl₁_sort : l₁.Pairwise (· ≤ ·) := pairwise_take hl_sort r
      have hl₁_prev : partA n W Z * (l₁.take (r - 1)).prod <
          partB n W Z * ((l₁.take (r - 1)).map (· - 1)).prod := by
        have : l₁.take (r - 1) = l.take (r - 1) := by
          dsimp only [l₁]; rw [List.take_take, Nat.min_eq_left (by omega)]
        rwa [this]
      have hbound := nielsen_prod_bound_deng r hr1 l₁ (partA n W Z) (partB n W Z)
        hl₁_len hl₁_ge2 hl₁_sort hA_pos hAltB hr_le hl₁_prev
      let S : Finset ℕ := l₁.toFinset
      have hS_card : S.card = r := by
        dsimp only [S]
        rw [List.toFinset_card_of_nodup hl₁_nodup, hl₁_len]
      have hS_sub_U : S ⊆ U := by
        intro p hp
        rw [List.mem_toFinset] at hp
        exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_mem_take hp)
      have hS_prod : ∏ p ∈ S, p = l₁.prod := by
        have h := List.prod_toFinset (f := id) hl₁_nodup
        rw [List.map_id] at h
        exact h
      let U' := U \ S
      let W' := W ∪ S
      have hSW : Disjoint S W := Finset.disjoint_of_subset_left hS_sub_U hUW
      have hSZ : Disjoint S Z := Finset.disjoint_of_subset_left hS_sub_U hUZ
      have hU'W' : Disjoint U' W' := by
        refine Finset.disjoint_union_right.mpr ⟨?_, Finset.sdiff_disjoint⟩
        exact Finset.disjoint_of_subset_left Finset.sdiff_subset hUW
      have hU'Z : Disjoint U' Z := Finset.disjoint_of_subset_left Finset.sdiff_subset hUZ
      have hW'Z : Disjoint W' Z := Finset.disjoint_union_left.mpr ⟨hWZ, hSZ⟩
      have hpart' : U' ∪ W' ∪ Z = n.primeFactors := by
        rw [← hpart]
        have h1 : (U \ S) ∪ (W ∪ S) = U ∪ W := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨hxU, _⟩ | hxW | hxS)
            · exact Or.inl hxU
            · exact Or.inr hxW
            · exact Or.inl (hS_sub_U hxS)
          · rintro (hxU | hxW)
            · by_cases hxS : x ∈ S
              · exact Or.inr (Or.inr hxS)
              · exact Or.inl ⟨hxU, hxS⟩
            · exact Or.inr (Or.inl hxW)
        dsimp only [U', W']
        rw [h1]
      have hUc : U'.card = U.card - r := by
        dsimp only [U']
        rw [Finset.card_sdiff_of_subset hS_sub_U, hS_card]
      have hWc : W'.card = W.card + r := by
        dsimp only [W']
        rw [Finset.card_union_of_disjoint hSW.symm, hS_card]
      have hrU : r ≤ U.card := by omega
      have hm' : 2 * U'.card + W'.card = m - r := by omega
      have hA'_eq : partA n W' Z = partA n W Z * l₁.prod := by
        unfold partA
        dsimp only [W']
        rw [Finset.prod_union hSW.symm, hS_prod]
        ring
      have hA'_bound : partA n W' Z + 1 ≤ 2 ^ (2 ^ (2 * omega n - (m - r))) := by
        have hpow1 : 1 ≤ (partA n W Z + 1) ^ (2 ^ (r - 1)) := Nat.one_le_pow _ _ (by omega)
        have hstep1 : partA n W' Z + 1 ≤ (partA n W Z + 1) ^ (2 ^ r) := by
          rw [hA'_eq]; omega
        calc
          partA n W' Z + 1 ≤ (partA n W Z + 1) ^ (2 ^ r) := hstep1
          _ ≤ (2 ^ (2 ^ (2 * omega n - m))) ^ (2 ^ r) := Nat.pow_le_pow_left hinv _
          _ = 2 ^ (2 ^ (2 * omega n - m) * 2 ^ r) := (pow_mul _ _ _).symm
          _ = 2 ^ (2 ^ (2 * omega n - m + r)) := by rw [← pow_add]
          _ = 2 ^ (2 ^ (2 * omega n - (m - r))) := by
              congr 2; omega
      rcases U'.eq_empty_or_nonempty with hU'emp | hU'ne
      · -- Reached the Final Up-Phase!
        have hW'Z_eq : W' ∪ Z = n.primeFactors := by
          simpa only [hU'emp, Finset.empty_union] using hpart'
        have hW'_ne : W'.Nonempty := Finset.card_pos.mp (by omega)
        have hm'_eq : m - r = W'.card := by
          rw [← hm', hU'emp, Finset.card_empty, mul_zero, zero_add]
        have hW'_sub : W' ⊆ n.primeFactors := by rw [← hW'Z_eq]; exact Finset.subset_union_left
        have hB'_lt_A' : partB n W' Z < partA n W' Z := by
          have hid' := partition_ratio_identity hperf (Finset.disjoint_empty_left W')
            (Finset.disjoint_empty_left Z) hW'Z
            (by simpa only [Finset.empty_union] using hW'Z_eq)
          simp only [Finset.prod_empty, mul_one] at hid'
          have hprod_lt : ∏ p ∈ W', (p ^ (n.factorization p + 1) - 1) <
              ∏ p ∈ W', p ^ (n.factorization p + 1) := by
            refine Finset.prod_lt_prod_of_nonempty₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_) hW'_ne
            · obtain ⟨_, _, hp3, _⟩ := odd_mem_primeFactors hodd hperf (hW'_sub hp)
              have h9 : 3 ≤ p ^ (n.factorization p + 1) := by
                calc 3 ≤ p := hp3
                  _ = p ^ 1 := (pow_one p).symm
                  _ ≤ p ^ (n.factorization p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            · obtain ⟨_, _, hp3, _⟩ := odd_mem_primeFactors hodd hperf (hW'_sub hp)
              have : 0 < p ^ (n.factorization p + 1) := pow_pos (by omega) _
              omega
          have hB'_pos : 0 < partB n W' Z := partB_pos hW'_sub hZ_sub
          have hmul : partB n W' Z * (∏ p ∈ W', (p ^ (n.factorization p + 1) - 1)) <
              partA n W' Z * (∏ p ∈ W', (p ^ (n.factorization p + 1) - 1)) := by
            rw [hid']
            exact Nat.mul_lt_mul_of_pos_left hprod_lt hB'_pos
          exact Nat.lt_of_mul_lt_mul_right hmul
        refine ⟨W', Z, hW'Z, hW'Z_eq, hW'_ne, hB'_lt_A', ?_, ?_⟩
        · rwa [hm'_eq] at hA'_bound
        · intro hcard1
          have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
          have hU'0 : U'.card = 0 := by rw [hU'emp, Finset.card_empty]
          have hm2 : m = 2 := by omega
          simpa only [hW0, hm2] using hinv
      · -- Continue induction with `U'.Nonempty`
        have hinv' : min (partA n W' Z) (partB n W' Z) + 1 ≤
            2 ^ (2 ^ (2 * omega n - (m - r))) := by
          have : min (partA n W' Z) (partB n W' Z) ≤ partA n W' Z := min_le_left _ _
          omega
        exact ih (m - r) (by omega) U' W' Z hU'W' hU'Z hW'Z hpart' hU'ne hm' hinv'
    · -- Up step: `partB < partA`
      rw [min_eq_right (le_of_lt hBltA)] at hinv
      let f : ℕ → ℕ := fun p ↦ p ^ (n.factorization p + 1)
      have hW_ineq : partA n W Z * (∏ p ∈ W, (f p - 1)) ≤ partB n W Z * (∏ p ∈ W, f p) := by
        have h1 : ∏ p ∈ U, p ^ n.factorization p ≤ ∏ p ∈ U, σ 1 (p ^ n.factorization p) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun p hp ↦ ?_
          obtain ⟨hp_prime, _, _, he1⟩ := odd_mem_primeFactors hodd hperf (hU_sub hp)
          exact le_of_lt (self_lt_sigma_prime_pow hp_prime he1)
        have hU_pos : 0 < ∏ p ∈ U, p ^ n.factorization p :=
          Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors (hU_sub hp)).pos _
        have hmul :
            (partA n W Z * (∏ p ∈ W, (f p - 1))) * (∏ p ∈ U, p ^ n.factorization p) ≤
              (partB n W Z * (∏ p ∈ W, f p)) * (∏ p ∈ U, p ^ n.factorization p) := by
          dsimp only [f]
          calc
            (partA n W Z * (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1))) *
                (∏ p ∈ U, p ^ n.factorization p)
              = partA n W Z * (∏ p ∈ U, p ^ n.factorization p) *
                  (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1)) := by ring
            _ ≤ partA n W Z * (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
                  (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
            _ = partB n W Z * (∏ p ∈ U, p ^ n.factorization p) *
                  (∏ p ∈ W, p ^ (n.factorization p + 1)) := hid
            _ = (partB n W Z * (∏ p ∈ W, p ^ (n.factorization p + 1))) *
                  (∏ p ∈ U, p ^ n.factorization p) := by ring
        exact Nat.le_of_mul_le_mul_right hmul hU_pos
      let leF : ℕ → ℕ → Bool := fun p q ↦ decide (f p ≤ f q)
      let wList : List ℕ := W.toList.mergeSort leF
      have hperm : wList.Perm W.toList := List.mergeSort_perm W.toList leF
      have hw_nodup : wList.Nodup := hperm.nodup_iff.mpr W.nodup_toList
      have hw_len : wList.length = W.card := by rw [hperm.length_eq, Finset.length_toList]
      have hw_mem : ∀ p, p ∈ wList ↔ p ∈ W := fun p ↦ by rw [hperm.mem_iff, Finset.mem_toList]
      have hw_toFinset : wList.toFinset = W := by
        ext p; rw [List.mem_toFinset, hw_mem]
      have hw_pair : wList.Pairwise (fun p q ↦ f p ≤ f q) := by
        have h := List.pairwise_mergeSort (le := leF)
          (fun a b c hab hbc ↦ by
            dsimp only [leF] at hab hbc ⊢
            exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
          (fun a b ↦ by
            dsimp only [leF]
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            exact le_total (f a) (f b))
          W.toList
        exact h.imp fun hxy ↦ of_decide_eq_true hxy
      let l : List ℕ := wList.map f
      have hl_len : l.length = W.card := by dsimp only [l]; rw [List.length_map, hw_len]
      have hl_sort : l.Pairwise (· ≤ ·) := List.pairwise_map.mpr hw_pair
      have hl_ge2 : ∀ x ∈ l, 2 ≤ x := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨p, hpW, rfl⟩
        have hp_mem : p ∈ n.primeFactors := hW_sub ((hw_mem p).mp hpW)
        have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp_mem).two_le
        dsimp only [f]
        calc
          2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (n.factorization p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hl_prod : l.prod = ∏ p ∈ W, f p := by
        have h := List.prod_toFinset f hw_nodup
        rw [hw_toFinset] at h
        exact h.symm
      have hl_pred : (l.map (· - 1)).prod = ∏ p ∈ W, (f p - 1) := by
        have h := List.prod_toFinset (fun p ↦ f p - 1) hw_nodup
        rw [hw_toFinset] at h
        dsimp only [l]
        rw [List.map_map]
        exact h.symm
      rw [← hl_pred, ← hl_prod] at hW_ineq
      obtain ⟨r, hr1, hrl, hr_le, hr_prev⟩ :=
        exists_minimal_prefix (l := l) (A := partB n W Z) (B := partA n W Z) hBltA hW_ineq
      let l₁ := l.take r
      have hl₁_len : l₁.length = r := by dsimp only [l₁]; rw [List.length_take]; omega
      have hl₁_ge2 : ∀ x ∈ l₁, 2 ≤ x := fun x hx ↦ hl_ge2 x (List.mem_of_mem_take hx)
      have hl₁_sort : l₁.Pairwise (· ≤ ·) := pairwise_take hl_sort r
      have hl₁_prev : partB n W Z * (l₁.take (r - 1)).prod <
          partA n W Z * ((l₁.take (r - 1)).map (· - 1)).prod := by
        have : l₁.take (r - 1) = l.take (r - 1) := by
          dsimp only [l₁]; rw [List.take_take, Nat.min_eq_left (by omega)]
        rwa [this]
      have hbound := nielsen_prod_bound_deng r hr1 l₁ (partB n W Z) (partA n W Z)
        hl₁_len hl₁_ge2 hl₁_sort hB_pos hBltA hr_le hl₁_prev
      let w₁ := wList.take r
      have hw₁_len : w₁.length = r := by
        dsimp only [w₁]; rw [List.length_take, hw_len]; omega
      have hw₁_nodup : w₁.Nodup := hw_nodup.sublist (List.take_sublist r wList)
      have hl₁_eq : l₁ = w₁.map f := by dsimp only [l₁, l, w₁]; rw [List.map_take]
      let S : Finset ℕ := w₁.toFinset
      have hS_card : S.card = r := by
        dsimp only [S]
        rw [List.toFinset_card_of_nodup hw₁_nodup, hw₁_len]
      have hS_sub_W : S ⊆ W := by
        intro p hp
        rw [List.mem_toFinset] at hp
        exact (hw_mem p).mp (List.mem_of_mem_take hp)
      have hS_prod : ∏ p ∈ S, f p = l₁.prod := by
        rw [hl₁_eq]
        exact List.prod_toFinset f hw₁_nodup
      let W' := W \ S
      let Z' := Z ∪ S
      have hSU : Disjoint S U := Finset.disjoint_of_subset_left hS_sub_W hUW.symm
      have hSZ : Disjoint S Z := Finset.disjoint_of_subset_left hS_sub_W hWZ
      have hUW' : Disjoint U W' := Finset.disjoint_of_subset_right Finset.sdiff_subset hUW
      have hUZ' : Disjoint U Z' := Finset.disjoint_union_right.mpr ⟨hUZ, hSU.symm⟩
      have hW'Z' : Disjoint W' Z' := by
        refine Finset.disjoint_union_right.mpr ⟨?_, Finset.sdiff_disjoint⟩
        exact Finset.disjoint_of_subset_left Finset.sdiff_subset hWZ
      have hpart' : U ∪ W' ∪ Z' = n.primeFactors := by
        rw [← hpart]
        have h1 : (W \ S) ∪ (Z ∪ S) = W ∪ Z := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨hxW, _⟩ | hxZ | hxS)
            · exact Or.inl hxW
            · exact Or.inr hxZ
            · exact Or.inl (hS_sub_W hxS)
          · rintro (hxW | hxZ)
            · by_cases hxS : x ∈ S
              · exact Or.inr (Or.inr hxS)
              · exact Or.inl ⟨hxW, hxS⟩
            · exact Or.inr (Or.inl hxZ)
        dsimp only [W', Z']
        rw [Finset.union_assoc, h1, ← Finset.union_assoc]
      have hm' : 2 * U.card + W'.card = m - r := by
        have hWc : W'.card = W.card - r := by
          dsimp only [W']
          rw [Finset.card_sdiff_of_subset hS_sub_W, hS_card]
        have hrW : r ≤ W.card := by omega
        omega
      have hB'_le : partB n W' Z' ≤ partB n W Z * l₁.prod := by
        have hW_split : ∏ p ∈ W, (p - 1) =
            (∏ p ∈ W', (p - 1)) * (∏ p ∈ S, (p - 1)) := by
          dsimp only [W']
          rw [Finset.prod_sdiff hS_sub_W]
        have hS_pow_split : ∏ p ∈ S, f p =
            (∏ p ∈ S, p) * (∏ p ∈ S, p ^ n.factorization p) := by
          dsimp only [f]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ ↦ pow_succ' p _
        have hD_pos : 1 ≤ (∏ p ∈ S, p) * (∏ p ∈ S, (p - 1)) := by
          refine Nat.mul_pos (Finset.prod_pos fun p hp ↦ ?_) (Finset.prod_pos fun p hp ↦ ?_)
          · exact (Nat.prime_of_mem_primeFactors (hW_sub (hS_sub_W hp))).pos
          · have := (Nat.prime_of_mem_primeFactors (hW_sub (hS_sub_W hp))).two_le
            omega
        have hB_mul : partB n W Z * l₁.prod =
            partB n W' Z' * ((∏ p ∈ S, p) * (∏ p ∈ S, (p - 1))) := by
          unfold partB
          dsimp only [Z']
          rw [← hS_prod, hW_split, hS_pow_split, Finset.prod_union hSZ.symm]
          ring
        calc
          partB n W' Z' = partB n W' Z' * 1 := (mul_one _).symm
          _ ≤ partB n W' Z' * ((∏ p ∈ S, p) * (∏ p ∈ S, (p - 1))) :=
              Nat.mul_le_mul_left _ hD_pos
          _ = partB n W Z * l₁.prod := hB_mul.symm
      have hinv' : min (partA n W' Z') (partB n W' Z') + 1 ≤
          2 ^ (2 ^ (2 * omega n - (m - r))) := by
        have h1 : min (partA n W' Z') (partB n W' Z') ≤ partB n W' Z' := min_le_right _ _
        have hpow1 : 1 ≤ (partB n W Z + 1) ^ (2 ^ (r - 1)) := Nat.one_le_pow _ _ (by omega)
        have hstep1 : min (partA n W' Z') (partB n W' Z') + 1 ≤ (partB n W Z + 1) ^ (2 ^ r) := by
          omega
        calc
          min (partA n W' Z') (partB n W' Z') + 1 ≤ (partB n W Z + 1) ^ (2 ^ r) := hstep1
          _ ≤ (2 ^ (2 ^ (2 * omega n - m))) ^ (2 ^ r) := Nat.pow_le_pow_left hinv _
          _ = 2 ^ (2 ^ (2 * omega n - m) * 2 ^ r) := (pow_mul _ _ _).symm
          _ = 2 ^ (2 ^ (2 * omega n - m + r)) := by rw [← pow_add]
          _ = 2 ^ (2 ^ (2 * omega n - (m - r))) := by
              congr 2; omega
      exact ih (m - r) (by omega) U W' Z' hUW' hUZ' hW'Z' hpart' hUne hm' hinv'

private theorem exists_final_up_phase {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    ∃ D T : Finset ℕ,
      Disjoint D T ∧
      D ∪ T = n.primeFactors ∧
      D.Nonempty ∧
      partB n D T < partA n D T ∧
      partA n D T + 1 ≤ 2 ^ (2 ^ (2 * omega n - D.card)) ∧
      (D.card = 1 → partA n ∅ T + 1 ≤ 2 ^ (2 ^ (2 * omega n - 2))) := by
  have hω3 : 3 ≤ omega n := omega_ge_three_of_odd_perfect hodd hperf
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by unfold omega at hω3; omega)
  refine final_up_phase_induction hodd hperf (2 * omega n) n.primeFactors ∅ ∅
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _)
    (by simp only [Finset.union_empty]) hne
    (by simp only [Finset.card_empty, add_zero, omega]) ?_
  have hA1 : partA n ∅ ∅ = 1 := by simp only [partA, Finset.prod_empty, mul_one]
  have hB2 : partB n ∅ ∅ = 2 := by simp only [partB, Finset.prod_empty, mul_one]
  rw [hA1, hB2, Nat.sub_self]
  norm_num

/-! ### Block 2 — Oracle-4 Repaired Final Up-Phase (`s = 1`, `s = 2`, `s ≥ 3`) -/

private theorem succ_le_two_pow (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ']
    omega

private theorem eleven_pow_lt_three_mul_six_twenty (d : ℕ) :
    11 ^ (d + 1) < 3 ^ (d + 1) * (6 * 20 ^ d) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    calc
      11 ^ (d + 1 + 1) = 11 * 11 ^ (d + 1) := by rw [pow_succ']
      _ < 11 * (3 ^ (d + 1) * (6 * 20 ^ d)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 60 * (3 ^ (d + 1) * (6 * 20 ^ d)) := Nat.mul_le_mul_right _ (by decide)
      _ = 3 ^ (d + 1 + 1) * (6 * 20 ^ (d + 1)) := by rw [pow_succ', pow_succ']; ring

private theorem pred_mul_le_mul_pred {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (x - 1) * y ≤ x * (y - 1) := by
  zify [hx, le_trans hx hxy] at hxy ⊢
  nlinarith

private theorem cubic_div_three_lt {y : ℕ} (hy : 9 ≤ y) :
    let u := y / 3
    3 ≤ u ∧ 3 * y ≤ 11 * u ∧ (u - 1) * y ^ 3 < u * (y - 1) ^ 3 := by
  dsimp only
  set u := y / 3
  have hmod : y % 3 < 3 := Nat.mod_lt y (by decide)
  have hdiv : 3 * u + y % 3 = y := Nat.div_add_mod y 3
  have hu3 : 3 ≤ u := by omega
  have h3y : 3 * y ≤ 11 * u := by omega
  have hcub1 : 27 * u ^ 2 * (u - 1) < (3 * u - 1) ^ 3 := by
    zify [show 1 ≤ u by omega, show 1 ≤ 3 * u by omega]
    nlinarith
  have hstep : y * (3 * u - 1) ≤ (y - 1) * (3 * u) := by
    have h := pred_mul_le_mul_pred (x := 3 * u) (y := y) (by omega) (by omega)
    linarith
  have hcub2 : y ^ 3 * (3 * u - 1) ^ 3 ≤ (y - 1) ^ 3 * (27 * u ^ 3) := by
    calc
      y ^ 3 * (3 * u - 1) ^ 3 = (y * (3 * u - 1)) ^ 3 := by ring
      _ ≤ ((y - 1) * (3 * u)) ^ 3 := Nat.pow_le_pow_left hstep 3
      _ = (y - 1) ^ 3 * (27 * u ^ 3) := by ring
  have hmul : ((u - 1) * y ^ 3) * (27 * u ^ 2) < (u * (y - 1) ^ 3) * (27 * u ^ 2) := by
    calc
      ((u - 1) * y ^ 3) * (27 * u ^ 2) = y ^ 3 * (27 * u ^ 2 * (u - 1)) := by ring
      _ < y ^ 3 * (3 * u - 1) ^ 3 := Nat.mul_lt_mul_of_pos_left hcub1 (pow_pos (by omega) 3)
      _ ≤ (y - 1) ^ 3 * (27 * u ^ 3) := hcub2
      _ = (u * (y - 1) ^ 3) * (27 * u ^ 2) := by ring
  exact ⟨hu3, h3y, Nat.lt_of_mul_lt_mul_right hmul⟩

private theorem list_prod_pos_of_one_le {l : List ℕ} (hpos : ∀ y ∈ l, 1 ≤ y) : 1 ≤ l.prod := by
  induction l with
  | nil => simp only [List.prod_nil, le_refl]
  | cons b bs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hpos b (List.mem_cons_self ..))
      (ih fun z hz ↦ hpos z (List.mem_cons_of_mem b hz))

private theorem mem_le_prod_of_pos {l : List ℕ} {x : ℕ} (hx : x ∈ l) (hpos : ∀ y ∈ l, 1 ≤ y) :
    x ≤ l.prod := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.prod_cons]
    have ha : 1 ≤ a := hpos a (List.mem_cons_self ..)
    have ht : ∀ y ∈ t, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem a hy)
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Nat.le_mul_of_pos_right x (list_prod_pos_of_one_le ht)
    · exact le_trans (ih hxt ht) (Nat.le_mul_of_pos_left t.prod ha)

private theorem three_pow_mul_prod_le_eleven_pow {l : List ℕ} {u : ℕ}
    (hle : ∀ x ∈ l, 3 * x ≤ 11 * u) :
    3 ^ l.length * l.prod ≤ 11 ^ l.length * u ^ l.length := by
  induction l with
  | nil => simp only [List.length_nil, pow_zero, List.prod_nil, mul_one, le_refl]
  | cons a t ih =>
    have ha : 3 * a ≤ 11 * u := hle a (List.mem_cons_self ..)
    have hih := ih fun y hy ↦ hle y (List.mem_cons_of_mem a hy)
    rw [List.length_cons, List.prod_cons, pow_succ', pow_succ', pow_succ']
    calc
      3 * 3 ^ t.length * (a * t.prod) = (3 * a) * (3 ^ t.length * t.prod) := by ring
      _ ≤ (11 * u) * (11 ^ t.length * u ^ t.length) := Nat.mul_le_mul ha hih
      _ = 11 * 11 ^ t.length * (u * u ^ t.length) := by ring

private theorem multiset_predProd_le_prod (s : Multiset ℕ) : (s.map (· - 1)).prod ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, le_refl]
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le a 1) ih

private theorem prod_prime_mul_pred_ge {S : Finset ℕ} {d : ℕ}
    (hodd_p : ∀ r ∈ S, r.Prime ∧ Odd r) (hcard : d + 1 ≤ S.card) :
    6 * 20 ^ d ≤ ∏ r ∈ S, r * (r - 1) := by
  classical
  have hge5_prod : ∀ R : Finset ℕ, (∀ r ∈ R, 5 ≤ r) → 20 ^ R.card ≤ ∏ r ∈ R, r * (r - 1) := by
    intro R hR
    calc
      20 ^ R.card = ∏ _r ∈ R, 20 := by rw [Finset.prod_const]
      _ ≤ ∏ r ∈ R, r * (r - 1) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun r hr ↦ ?_
          have hr5 : 5 ≤ r := hR r hr
          have hr4 : 4 ≤ r - 1 := by omega
          calc 20 = 5 * 4 := by norm_num
            _ ≤ r * (r - 1) := Nat.mul_le_mul hr5 hr4
  by_cases h3 : 3 ∈ S
  · have hsplit := Finset.mul_prod_erase S (fun r ↦ r * (r - 1)) h3
    rw [← hsplit]
    have hcard_er : d ≤ (S.erase 3).card := by
      rw [Finset.card_erase_of_mem h3]
      omega
    have hge5 : ∀ r ∈ S.erase 3, 5 ≤ r := by
      intro r hr
      have hr_ne3 : r ≠ 3 := (Finset.mem_erase.mp hr).1
      have ⟨hr_pr, hr_odd⟩ := hodd_p r (Finset.mem_erase.mp hr).2
      have := hr_pr.two_le
      have := Nat.odd_iff.mp hr_odd
      omega
    have h1 := hge5_prod (S.erase 3) hge5
    have h2 : 20 ^ d ≤ 20 ^ (S.erase 3).card := Nat.pow_le_pow_right (by decide) hcard_er
    have h3val : 3 * (3 - 1) = 6 := by norm_num
    rw [h3val]
    exact Nat.mul_le_mul_left 6 (le_trans h2 h1)
  · have hge5 : ∀ r ∈ S, 5 ≤ r := by
      intro r hr
      have hr_ne3 : r ≠ 3 := fun heq ↦ h3 (heq ▸ hr)
      have ⟨hr_pr, hr_odd⟩ := hodd_p r hr
      have := hr_pr.two_le
      have := Nat.odd_iff.mp hr_odd
      omega
    have h1 := hge5_prod S hge5
    have h2 : 20 ^ (d + 1) ≤ 20 ^ S.card := Nat.pow_le_pow_right (by decide) hcard
    calc
      6 * 20 ^ d ≤ 20 * 20 ^ d := Nat.mul_le_mul_right _ (by decide)
      _ = 20 ^ (d + 1) := (pow_succ' 20 d).symm
      _ ≤ 20 ^ S.card := h2
      _ ≤ ∏ r ∈ S, r * (r - 1) := h1

private theorem coprime_prod_primeFactors_pow {n p a : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : S ⊆ n.primeFactors) (hpS : p ∉ S) :
    Nat.Coprime (∏ r ∈ S, r ^ n.factorization r) (p ^ a) := by
  refine Nat.Coprime.prod_left fun r hr ↦ ?_
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (hS hr)
  have hrp : r ≠ p := fun heq ↦ hpS (heq ▸ hr)
  exact ((Nat.coprime_primes hr_pr hp).mpr hrp).pow _ _

private theorem sigma_one_prod_primeFactors_subset {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) :
    σ 1 (∏ r ∈ S, r ^ n.factorization r) = ∏ r ∈ S, σ 1 (r ^ n.factorization r) := by
  exact isMultiplicative_sigma.map_prod (fun r ↦ r ^ n.factorization r) S fun p hp q hq hpq ↦
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS hp))
      (Nat.prime_of_mem_primeFactors (hS hq))).mpr hpq).pow _ _

/-- Master Deng bound `21 * n ^ 3 < 2 ^ (5 * 2 ^ (2 * omega n - 1))` from the Final Up-Phase. -/
private theorem deng_cube_sharp_bound {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    21 * n ^ 3 < 2 ^ (5 * 2 ^ (2 * omega n - 1)) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hω3 : 3 ≤ omega n := omega_ge_three_of_odd_perfect hodd hperf
  have hexp_10 : (2 ^ (2 ^ (2 * omega n - 2))) ^ 10 = 2 ^ (5 * 2 ^ (2 * omega n - 1)) := by
    rw [← pow_mul]
    congr 1
    have h1 : 2 * omega n - 1 = (2 * omega n - 2) + 1 := by omega
    rw [h1, pow_succ']
    ring
  obtain ⟨D, T, hDT, hDT_eq, hD_ne, hB_lt_A, hA_bound, hS1_bound⟩ :=
    exists_final_up_phase hodd hperf
  have hD_sub : D ⊆ n.primeFactors := by rw [← hDT_eq]; exact Finset.subset_union_left
  have hT_sub : T ⊆ n.primeFactors := by rw [← hDT_eq]; exact Finset.subset_union_right
  have hDT_card : D.card + T.card = omega n := by
    unfold omega
    rw [← hDT_eq, Finset.card_union_of_disjoint hDT]
  have hs_pos : 1 ≤ D.card := Finset.card_pos.mpr hD_ne
  have hcases : D.card = 1 ∨ D.card = 2 ∨ 3 ≤ D.card := by omega
  rcases hcases with hs1 | hs2 | hs3
  · -- Case `s = 1`: direct from preceding state `(U = {q}, W = ∅, Z = T)`
    obtain ⟨q, hD_eq⟩ := Finset.card_eq_one.mp hs1
    have hq_mem : q ∈ n.primeFactors := hD_sub (by rw [hD_eq]; exact mem_singleton_self q)
    obtain ⟨hq, _, _, he1⟩ := odd_mem_primeFactors hodd hperf hq_mem
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    set M := ∏ r ∈ T, r ^ n.factorization r
    set S_M := partA n ∅ T
    have hSM_eq : S_M = ∏ r ∈ T, σ 1 (r ^ n.factorization r) := by
      dsimp only [S_M, partA]
      rw [Finset.prod_empty, mul_one]
    have hn_eq : n = M * q ^ n.factorization q := by
      have h := prod_pow_primeFactors_eq hn0
      rw [← hDT_eq, Finset.prod_union hDT, hD_eq, Finset.prod_singleton] at h
      calc n = q ^ n.factorization q * M := h.symm
        _ = M * q ^ n.factorization q := mul_comm _ _
    have hσ_eq : S_M * σ 1 (q ^ n.factorization q) = 2 * M * q ^ n.factorization q := by
      have h := Assumptions.Proofs.sigma_one_eq_prod_primeFactors hn0
      rw [← hDT_eq, Finset.prod_union hDT, hD_eq, Finset.prod_singleton,
        sigma_one_eq_two_mul_of_perfect hperf] at h
      rw [hSM_eq]
      calc
        (∏ r ∈ T, σ 1 (r ^ n.factorization r)) * σ 1 (q ^ n.factorization q)
          = σ 1 (q ^ n.factorization q) * (∏ r ∈ T, σ 1 (r ^ n.factorization r)) := mul_comm _ _
        _ = 2 * n := h.symm
        _ = 2 * (M * q ^ n.factorization q) := by conv_lhs => rw [hn_eq]
        _ = 2 * M * q ^ n.factorization q := by ring
    have hM_lt_SM : M < S_M := by
      rw [hSM_eq]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun r hr ↦ ?_) (fun r hr ↦ ?_) hT_ne
      · exact pow_pos (Nat.prime_of_mem_primeFactors (hT_sub hr)).pos _
      · obtain ⟨hr_pr, _, _, hr_e⟩ := odd_mem_primeFactors hodd hperf (hT_sub hr)
        exact self_lt_sigma_prime_pow hr_pr hr_e
    have hSM_pos : 0 < S_M := Nat.lt_of_le_of_lt (Nat.zero_le M) hM_lt_SM
    have hqe_le_SM : q ^ n.factorization q ≤ S_M := by
      have hgeom := pred_mul_sigma_prime_pow hq (n.factorization q)
      rw [pow_succ'] at hgeom
      have hid : S_M + 2 * M * (q - 1) * q ^ n.factorization q =
          (S_M * q) * q ^ n.factorization q := by
        calc
          S_M + 2 * M * (q - 1) * q ^ n.factorization q
            = S_M + (q - 1) * (2 * M * q ^ n.factorization q) := by ring
          _ = S_M + (q - 1) * (S_M * σ 1 (q ^ n.factorization q)) := by rw [← hσ_eq]
          _ = S_M * ((q - 1) * σ 1 (q ^ n.factorization q) + 1) := by ring
          _ = S_M * (q * q ^ n.factorization q) := by rw [hgeom]
          _ = (S_M * q) * q ^ n.factorization q := by ring
      have hdvd : q ^ n.factorization q ∣ S_M := by
        have h1 : q ^ n.factorization q ∣ S_M + 2 * M * (q - 1) * q ^ n.factorization q := by
          rw [hid]; exact dvd_mul_left _ _
        exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp h1
      exact Nat.le_of_dvd hSM_pos hdvd
    set X := 2 ^ (2 ^ (2 * omega n - 2))
    have hSM_lt_X : S_M < X := by
      have := hS1_bound hs1
      omega
    have hn_lt_X2 : n < X ^ 2 := by
      calc
        n = M * q ^ n.factorization q := hn_eq
        _ < S_M * q ^ n.factorization q :=
            Nat.mul_lt_mul_of_pos_right hM_lt_SM (pow_pos hq.pos _)
        _ ≤ S_M * S_M := Nat.mul_le_mul_left S_M hqe_le_SM
        _ = S_M ^ 2 := by ring
        _ < X ^ 2 := Nat.pow_lt_pow_left hSM_lt_X (by decide)
    have h21_lt_X4 : 21 < X ^ 4 := by
      have h16 : 16 ≤ 2 ^ (2 * omega n - 2) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (2 * omega n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hX_ge : 2 ^ 16 ≤ X := Nat.pow_le_pow_right (by decide) h16
      have hX1 : 1 ≤ X := by omega
      calc
        21 < 2 ^ 16 := by norm_num
        _ ≤ X := hX_ge
        _ = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by decide)
    rw [← hexp_10]
    calc
      21 * n ^ 3 < X ^ 4 * (X ^ 2) ^ 3 :=
          Nat.mul_lt_mul'' h21_lt_X4 (Nat.pow_lt_pow_left hn_lt_X2 (by decide))
      _ = X ^ 10 := by ring
  · -- Case `s = 2`: `M * p * q < A_* < 2 ^ (2 ^ (2 * ω(n) - 2))` directly into Block 3
    obtain ⟨p, q, hpq, hD_eq⟩ := Finset.card_eq_two.mp hs2
    have hpa : p ∉ ({q} : Finset ℕ) := by simp only [mem_singleton]; exact hpq
    have hp_mem : p ∈ n.primeFactors := hD_sub (by rw [hD_eq]; exact mem_insert_self p {q})
    have hq_mem : q ∈ n.primeFactors :=
      hD_sub (by rw [hD_eq]; exact mem_insert_of_mem (mem_singleton_self q))
    obtain ⟨hp, _, _, ha1⟩ := odd_mem_primeFactors hodd hperf hp_mem
    obtain ⟨hq, _, _, he1⟩ := odd_mem_primeFactors hodd hperf hq_mem
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    set M := ∏ r ∈ T, r ^ n.factorization r
    have hpT : p ∉ T := Finset.disjoint_left.mp hDT (by rw [hD_eq]; exact mem_insert_self p {q})
    have hqT : q ∉ T :=
      Finset.disjoint_left.mp hDT (by rw [hD_eq]; exact mem_insert_of_mem (mem_singleton_self q))
    have hM_p : Nat.Coprime M (p ^ n.factorization p) :=
      coprime_prod_primeFactors_pow hp hT_sub hpT
    have hM_q : Nat.Coprime M (q ^ n.factorization q) :=
      coprime_prod_primeFactors_pow hq hT_sub hqT
    have hn_eq : n = M * p ^ n.factorization p * q ^ n.factorization q := by
      have h := prod_pow_primeFactors_eq hn0
      rw [← hDT_eq, Finset.prod_union hDT, hD_eq, Finset.prod_insert hpa, Finset.prod_singleton] at h
      calc n = p ^ n.factorization p * q ^ n.factorization q * M := h.symm
        _ = M * p ^ n.factorization p * q ^ n.factorization q := by ring
    have hM_lt_σM : M < σ 1 M := by
      rw [sigma_one_prod_primeFactors_subset hT_sub]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun r hr ↦ ?_) (fun r hr ↦ ?_) hT_ne
      · exact pow_pos (Nat.prime_of_mem_primeFactors (hT_sub hr)).pos _
      · obtain ⟨hr_pr, _, _, hr_e⟩ := odd_mem_primeFactors hodd hperf (hT_sub hr)
        exact self_lt_sigma_prime_pow hr_pr hr_e
    have hpartA_eq : partA n D T = σ 1 M * p * q := by
      unfold partA
      rw [← sigma_one_prod_primeFactors_subset hT_sub, hD_eq, Finset.prod_insert hpa,
        Finset.prod_singleton]
      ring
    have hMpq_lt : M * p * q < 2 ^ (2 ^ (2 * omega n - 2)) := by
      have hA_lt : partA n D T < 2 ^ (2 ^ (2 * omega n - 2)) := by
        rw [hs2] at hA_bound
        omega
      calc
        M * p * q < σ 1 M * p * q :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hM_lt_σM hp.pos) hq.pos
        _ = partA n D T := hpartA_eq.symm
        _ < 2 ^ (2 ^ (2 * omega n - 2)) := hA_lt
    have ⟨_, _, h21⟩ := deng_two_component_estimate hodd hperf hp hq hpq ha1 he1 hM_p hM_q hn_eq
    rw [← hexp_10]
    exact lt_trans h21 (Nat.pow_lt_pow_left hMpq_lt (by decide))
  · -- Case `s ≥ 3`: Oracle-4's 15-line `u = y_m / 3` + `nielsen_prod_bound_deng` repair
    set s := D.card
    set m := s - 2
    have hm1 : 1 ≤ m := by omega
    let f : ℕ → ℕ := fun r ↦ r ^ (n.factorization r + 1)
    let leF : ℕ → ℕ → Bool := fun x y ↦ decide (f x ≤ f y)
    let wList : List ℕ := D.toList.mergeSort leF
    have hperm_w : wList.Perm D.toList := List.mergeSort_perm D.toList leF
    have hw_nodup : wList.Nodup := hperm_w.nodup_iff.mpr D.nodup_toList
    have hw_len : wList.length = s := by rw [hperm_w.length_eq, Finset.length_toList]
    have hw_mem : ∀ r, r ∈ wList ↔ r ∈ D := fun r ↦ by rw [hperm_w.mem_iff, Finset.mem_toList]
    have hw_toFinset : wList.toFinset = D := by ext r; rw [List.mem_toFinset, hw_mem]
    have hw_pair : wList.Pairwise (fun x y ↦ f x ≤ f y) := by
      have h := List.pairwise_mergeSort (le := leF)
        (fun a b c hab hbc ↦ by
          dsimp only [leF] at hab hbc ⊢
          exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b ↦ by
          dsimp only [leF]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact le_total (f a) (f b))
        D.toList
      exact h.imp fun hxy ↦ of_decide_eq_true hxy
    -- Split `wList = wHead ++ [pm, p, q]` with `wPref = wHead ++ [pm]`
    let wPref := wList.take m
    have hwPref_len : wPref.length = m := by dsimp only [wPref]; rw [List.length_take, hw_len]; omega
    have hwLast_len : (wList.drop m).length = 2 := by rw [List.length_drop, hw_len]; omega
    rcases hwLast_eq : wList.drop m with _ | ⟨p, _ | ⟨q, _ | ⟨z, zs⟩⟩⟩
    · rw [hwLast_eq, List.length_nil] at hwLast_len; omega
    · rw [hwLast_eq, List.length_singleton] at hwLast_len; omega
    · -- `wList.drop m = [p, q]`
      have hwList_split1 : wList = wPref ++ [p, q] := by
        dsimp only [wPref]
        rw [← hwLast_eq]
        exact (List.take_append_drop m wList).symm
      let wHead := wPref.take (m - 1)
      have hwHead_len : wHead.length = m - 1 := by
        dsimp only [wHead]; rw [List.length_take, hwPref_len]; omega
      have hwMid_len : (wPref.drop (m - 1)).length = 1 := by
        rw [List.length_drop, hwPref_len]; omega
      rcases hwMid_eq : wPref.drop (m - 1) with _ | ⟨pm, _ | ⟨z, zs⟩⟩
      · rw [hwMid_eq, List.length_nil] at hwMid_len; omega
      · -- `wPref = wHead ++ [pm]`, `wList = wHead ++ [pm, p, q]`
        have hwPref_split : wPref = wHead ++ [pm] := by
          dsimp only [wHead]
          rw [← hwMid_eq]
          exact (List.take_append_drop (m - 1) wPref).symm
        have hwList_split : wList = wHead ++ [pm, p, q] := by
          rw [hwList_split1, hwPref_split, List.append_assoc]
          rfl
        have hwPref_nodup : wPref.Nodup := by
          rw [hwList_split1] at hw_nodup
          exact (List.nodup_append.mp hw_nodup).1
        have hpq : p ≠ q := by
          rw [hwList_split1] at hw_nodup
          have h2 := (List.nodup_append.mp hw_nodup).2.1
          simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at h2
          exact h2.1
        have hpm_mem_D : pm ∈ D := (hw_mem pm).mp (by rw [hwList_split]; simp)
        have hp_mem_D : p ∈ D := (hw_mem p).mp (by rw [hwList_split]; simp)
        have hq_mem_D : q ∈ D := (hw_mem q).mp (by rw [hwList_split]; simp)
        obtain ⟨hpm_pr, _, hpm3, hpm_e⟩ := odd_mem_primeFactors hodd hperf (hD_sub hpm_mem_D)
        obtain ⟨hp, hp_odd, _, ha1⟩ := odd_mem_primeFactors hodd hperf (hD_sub hp_mem_D)
        obtain ⟨hq, hq_odd, _, he1⟩ := odd_mem_primeFactors hodd hperf (hD_sub hq_mem_D)
        -- Ordering from `hw_pair`
        have hpair_head_mid : ∀ r ∈ wHead, f r ≤ f pm := by
          have hp1 : wPref.Pairwise (fun x y ↦ f x ≤ f y) := by
            rw [hwList_split1] at hw_pair
            exact (List.pairwise_append.mp hw_pair).1
          rw [hwPref_split] at hp1
          intro r hr
          exact (List.pairwise_append.mp hp1).2.2 r hr pm (List.mem_singleton_self pm)
        have hfm_le_fp : f pm ≤ f p := by
          rw [hwList_split] at hw_pair
          have htail := (List.pairwise_append.mp hw_pair).2.1
          exact (List.pairwise_cons.mp htail).1 p (by simp)
        have hfm_le_fq : f pm ≤ f q := by
          rw [hwList_split] at hw_pair
          have htail := (List.pairwise_append.mp hw_pair).2.1
          exact (List.pairwise_cons.mp htail).1 q (by simp)
        -- Setup `S_m := wPref.toFinset`, `M := ∏ r ∈ T ∪ S_m, r ^ v_r`
        let S_m : Finset ℕ := wPref.toFinset
        have hSm_card : S_m.card = m := by
          dsimp only [S_m]
          rw [List.toFinset_card_of_nodup hwPref_nodup, hwPref_len]
        have hSm_sub_D : S_m ⊆ D := by
          intro r hr
          rw [List.mem_toFinset] at hr
          exact (hw_mem r).mp (by rw [hwList_split1]; exact List.mem_append_left _ hr)
        have hp_not_Sm : p ∉ S_m := by
          intro hpSm
          rw [List.mem_toFinset] at hpSm
          rw [hwList_split1] at hw_nodup
          exact (List.nodup_append.mp hw_nodup).2.2 p hpSm p (List.mem_cons_self ..) rfl
        have hq_not_Sm : q ∉ S_m := by
          intro hqSm
          rw [List.mem_toFinset] at hqSm
          rw [hwList_split1] at hw_nodup
          exact (List.nodup_append.mp hw_nodup).2.2 q hqSm q (by simp) rfl
        have hSm_disj_pq : Disjoint S_m ({p, q} : Finset ℕ) := by
          rw [Finset.disjoint_right]
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact hp_not_Sm
          · exact hq_not_Sm
        have hD_split : D = S_m ∪ {p, q} := by
          rw [← hw_toFinset, hwList_split1, List.toFinset_append]
          ext r
          simp only [S_m, Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
        have hTSm_disj : Disjoint T S_m := Finset.disjoint_of_subset_right hSm_sub_D hDT.symm
        have hTSm_sub : T ∪ S_m ⊆ n.primeFactors :=
          Finset.union_subset hT_sub (subset_trans hSm_sub_D hD_sub)
        have hp_not_TSm : p ∉ T ∪ S_m := by
          simp only [Finset.mem_union, not_or]
          exact ⟨Finset.disjoint_left.mp hDT hp_mem_D, hp_not_Sm⟩
        have hq_not_TSm : q ∉ T ∪ S_m := by
          simp only [Finset.mem_union, not_or]
          exact ⟨Finset.disjoint_left.mp hDT hq_mem_D, hq_not_Sm⟩
        set M := ∏ r ∈ T ∪ S_m, r ^ n.factorization r
        have hM_p : Nat.Coprime M (p ^ n.factorization p) :=
          coprime_prod_primeFactors_pow hp hTSm_sub hp_not_TSm
        have hM_q : Nat.Coprime M (q ^ n.factorization q) :=
          coprime_prod_primeFactors_pow hq hTSm_sub hq_not_TSm
        have hpa : p ∉ ({q} : Finset ℕ) := by simp only [mem_singleton]; exact hpq
        have hn_eq : n = M * p ^ n.factorization p * q ^ n.factorization q := by
          have h := prod_pow_primeFactors_eq hn0
          have hdisj_all : Disjoint (T ∪ S_m) ({p, q} : Finset ℕ) := by
            rw [Finset.disjoint_right]
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact hp_not_TSm
            · exact hq_not_TSm
          have hunion_all : (T ∪ S_m) ∪ {p, q} = n.primeFactors := by
            rw [← hDT_eq, hD_split]
            ext r
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
          rw [← hunion_all, Finset.prod_union hdisj_all, Finset.prod_insert hpa,
            Finset.prod_singleton] at h
          calc n = M * (p ^ n.factorization p * q ^ n.factorization q) := h.symm
            _ = M * p ^ n.factorization p * q ^ n.factorization q := by ring
        -- Set `ym := f pm`, `yp := f p`, `yq := f q`, `u := ym / 3`
        set ym := f pm
        set yp := f p
        set yq := f q
        have hym9 : 9 ≤ ym := by
          dsimp only [ym, f]
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ pm ^ 2 := Nat.pow_le_pow_left hpm3 2
            _ ≤ pm ^ (n.factorization pm + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        set u := ym / 3
        have ⟨hu3, h3ym_le, hcub_lt⟩ := cubic_div_three_lt hym9
        -- `(u - 1) * (ym * yp * yq) < u * (ym - 1) * (yp - 1) * (yq - 1)`
        have htriple_lt : (u - 1) * (ym * yp * yq) < u * (ym - 1) * (yp - 1) * (yq - 1) := by
          have h1 : (ym - 1) * yp ≤ ym * (yp - 1) :=
            pred_mul_le_mul_pred (by omega) hfm_le_fp
          have h2 : (ym - 1) * yq ≤ ym * (yq - 1) :=
            pred_mul_le_mul_pred (by omega) hfm_le_fq
          have hmul : ((u - 1) * (ym * yp * yq)) * ym ^ 2 <
              (u * (ym - 1) * (yp - 1) * (yq - 1)) * ym ^ 2 := by
            calc
              ((u - 1) * (ym * yp * yq)) * ym ^ 2
                = ((u - 1) * ym ^ 3) * (yp * yq) := by ring
              _ < (u * (ym - 1) ^ 3) * (yp * yq) :=
                  Nat.mul_lt_mul_of_pos_right hcub_lt (Nat.mul_pos (by omega) (by omega))
              _ = u * (ym - 1) * (((ym - 1) * yp) * ((ym - 1) * yq)) := by ring
              _ ≤ u * (ym - 1) * ((ym * (yp - 1)) * (ym * (yq - 1))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
              _ = (u * (ym - 1) * (yp - 1) * (yq - 1)) * ym ^ 2 := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        -- Build sorted list `l` of `wHead.map f ++ [u]`
        let l0 : List ℕ := wHead.map f ++ [u]
        let l : List ℕ := l0.mergeSort (· ≤ ·)
        have hperm_l : l.Perm l0 := List.mergeSort_perm l0 (· ≤ ·)
        have hl_len : l.length = m := by
          rw [hperm_l.length_eq]
          dsimp only [l0]
          rw [List.length_append, List.length_map, hwHead_len, List.length_singleton]
          omega
        have hl_sort : l.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) l0
        have hl_ge2 : ∀ x ∈ l, 2 ≤ x := by
          intro x hx
          rw [hperm_l.mem_iff] at hx
          dsimp only [l0] at hx
          rcases List.mem_append.mp hx with hxh | hxu
          · rcases List.mem_map.mp hxh with ⟨r, hr, rfl⟩
            have hrD : r ∈ D := (hw_mem r).mp (by rw [hwList_split]; exact List.mem_append_left _ hr)
            obtain ⟨_, _, hr3, _⟩ := odd_mem_primeFactors hodd hperf (hD_sub hrD)
            dsimp only [f]
            calc 2 ≤ r := by omega
              _ = r ^ 1 := (pow_one r).symm
              _ ≤ r ^ (n.factorization r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          · rw [List.mem_singleton] at hxu; omega
        have hl_le_ym : ∀ x ∈ l, x ≤ ym := by
          intro x hx
          rw [hperm_l.mem_iff] at hx
          dsimp only [l0] at hx
          rcases List.mem_append.mp hx with hxh | hxu
          · rcases List.mem_map.mp hxh with ⟨r, hr, rfl⟩
            exact hpair_head_mid r hr
          · rw [List.mem_singleton] at hxu
            rw [hxu]
            exact Nat.div_le_self ym 3
        -- Exact products on `D`
        have hD_prod_f : ∏ r ∈ D, f r = (wHead.map f).prod * (ym * yp * yq) := by
          have h := List.prod_toFinset f hw_nodup
          rw [hw_toFinset] at h
          rw [h, hwList_split, List.map_append, List.prod_append]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ym, yp, yq]
          ring
        have hD_prod_pred : ∏ r ∈ D, (f r - 1) =
            ((wHead.map f).map (· - 1)).prod * ((ym - 1) * (yp - 1) * (yq - 1)) := by
          have h := List.prod_toFinset (fun r ↦ f r - 1) hw_nodup
          rw [hw_toFinset] at h
          rw [h, hwList_split, List.map_append, List.prod_append, List.map_map]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            Function.comp_def, ym, yp, yq]
          ring
        have hid_DT : partA n D T * (∏ r ∈ D, (f r - 1)) = partB n D T * (∏ r ∈ D, f r) := by
          have h := partition_ratio_identity hperf (Finset.disjoint_empty_left D)
            (Finset.disjoint_empty_left T) hDT (by simpa only [Finset.empty_union] using hDT_eq)
          simpa only [Finset.prod_empty, mul_one, f] using h
        have hl_prod : l.prod = (wHead.map f).prod * u := by
          rw [hperm_l.prod_eq]
          dsimp only [l0]
          rw [List.prod_append, List.prod_singleton]
        have hl_pred : (l.map (· - 1)).prod = ((wHead.map f).map (· - 1)).prod * (u - 1) := by
          rw [(hperm_l.map (· - 1)).prod_eq]
          dsimp only [l0]
          rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
        have hA_pos : 1 ≤ partA n D T := partA_pos hodd hperf hD_sub hT_sub
        have hB_pos : 1 ≤ partB n D T := partB_pos hD_sub hT_sub
        -- Crossing inequality for `l`
        have hl_cross : partA n D T * (l.map (· - 1)).prod < partB n D T * l.prod := by
          have hwHead_pred_pos : 0 < ((wHead.map f).map (· - 1)).prod :=
            predProd_pos_of_ge_two fun x hx ↦
              hl_ge2 x (hperm_l.mem_iff.mpr (List.mem_append_left _ hx))
          have hmul : (partA n D T * (l.map (· - 1)).prod) * (ym * yp * yq) <
              (partB n D T * l.prod) * (ym * yp * yq) := by
            calc
              (partA n D T * (l.map (· - 1)).prod) * (ym * yp * yq)
                = partA n D T * ((wHead.map f).map (· - 1)).prod * ((u - 1) * (ym * yp * yq)) := by
                    rw [hl_pred]; ring
              _ < partA n D T * ((wHead.map f).map (· - 1)).prod *
                    (u * (ym - 1) * (yp - 1) * (yq - 1)) :=
                  Nat.mul_lt_mul_of_pos_left htriple_lt (Nat.mul_pos hA_pos hwHead_pred_pos)
              _ = u * (partA n D T * (((wHead.map f).map (· - 1)).prod *
                    ((ym - 1) * (yp - 1) * (yq - 1)))) := by ring
              _ = u * (partA n D T * (∏ r ∈ D, (f r - 1))) := by rw [← hD_prod_pred]
              _ = u * (partB n D T * (∏ r ∈ D, f r)) := by rw [hid_DT]
              _ = u * (partB n D T * ((wHead.map f).prod * (ym * yp * yq))) := by rw [hD_prod_f]
              _ = (partB n D T * l.prod) * (ym * yp * yq) := by rw [hl_prod]; ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        -- Minimal prefix of `l` and `nielsen_prod_bound_deng`
        obtain ⟨r, hr1, hr_le_len, hr_le, hr_prev⟩ :=
          exists_minimal_prefix (l := l) (A := partB n D T) (B := partA n D T) hB_lt_A
            (le_of_lt hl_cross)
        rw [hl_len] at hr_le_len
        let l₁ := l.take r
        let l₂ := l.drop r
        have hl₁_len : l₁.length = r := by dsimp only [l₁]; rw [List.length_take, hl_len]; omega
        have hl₂_len : l₂.length = m - r := by dsimp only [l₂]; rw [List.length_drop, hl_len]
        have hl₁_ge2 : ∀ x ∈ l₁, 2 ≤ x := fun x hx ↦ hl_ge2 x (List.mem_of_mem_take hx)
        have hl₁_sort : l₁.Pairwise (· ≤ ·) := pairwise_take hl_sort r
        have hl₁_prev : partB n D T * (l₁.take (r - 1)).prod <
            partA n D T * ((l₁.take (r - 1)).map (· - 1)).prod := by
          have : l₁.take (r - 1) = l.take (r - 1) := by
            dsimp only [l₁]; rw [List.take_take, Nat.min_eq_left (by omega)]
          rwa [this]
        have hnielsen := nielsen_prod_bound_deng r hr1 l₁ (partB n D T) (partA n D T)
          hl₁_len hl₁_ge2 hl₁_sort hB_pos hB_lt_A hr_le hl₁_prev
        have hBl₁_lt : partB n D T * l₁.prod < (partA n D T) ^ (2 ^ r) := by
          have hpow1 : 1 ≤ (partB n D T + 1) ^ (2 ^ (r - 1)) := Nat.one_le_pow _ _ (by omega)
          have hB1_le_A : partB n D T + 1 ≤ partA n D T := by omega
          calc
            partB n D T * l₁.prod < partB n D T * l₁.prod + (partB n D T + 1) ^ (2 ^ (r - 1)) := by
              omega
            _ ≤ (partB n D T + 1) ^ (2 ^ r) := hnielsen
            _ ≤ (partA n D T) ^ (2 ^ r) := Nat.pow_le_pow_left hB1_le_A (2 ^ r)
        -- Prove `u ∈ l₁` via Multiset cancellation
        have hu_mem_l₁ : u ∈ l₁ := by
          by_contra hu_not
          have hms_eq : (l₁ : Multiset ℕ) + (l₂ : Multiset ℕ) =
              ((wHead.map f : List ℕ) : Multiset ℕ) + {u} := by
            calc
              (l₁ : Multiset ℕ) + (l₂ : Multiset ℕ) = ((l₁ ++ l₂ : List ℕ) : Multiset ℕ) :=
                (Multiset.coe_add l₁ l₂).symm
              _ = (l : Multiset ℕ) := by rw [show l₁ ++ l₂ = l from List.take_append_drop r l]
              _ = (l0 : Multiset ℕ) := Multiset.coe_eq_coe.mpr hperm_l
              _ = ((wHead.map f : List ℕ) : Multiset ℕ) + {u} := by
                  dsimp only [l0]
                  rw [← Multiset.coe_add]
                  rfl
          have hu_in_l₂ : u ∈ (l₂ : Multiset ℕ) := by
            have hu_in_sum : u ∈ (l₁ : Multiset ℕ) + (l₂ : Multiset ℕ) := by
              rw [hms_eq]
              exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self u))
            rcases Multiset.mem_add.mp hu_in_sum with h1 | h2
            · exact False.elim (hu_not (Multiset.mem_coe.mp h1))
            · exact h2
          set R : Multiset ℕ := (l₂ : Multiset ℕ).erase u
          have hW_split : ((wHead.map f : List ℕ) : Multiset ℕ) = (l₁ : Multiset ℕ) + R := by
            have hl₂_eq : (l₂ : Multiset ℕ) = R + {u} := by
              dsimp only [R]
              rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hu_in_l₂]
            rw [hl₂_eq, ← add_assoc] at hms_eq
            exact (add_right_cancel hms_eq).symm
          have hR_le : (R.map (· - 1)).prod ≤ R.prod := multiset_predProd_le_prod R
          have hwHead_le : partA n D T * ((wHead.map f).map (· - 1)).prod ≤
              partB n D T * (wHead.map f).prod := by
            have hW_prod : (wHead.map f).prod = l₁.prod * R.prod := by
              calc
                (wHead.map f).prod = ((wHead.map f : List ℕ) : Multiset ℕ).prod :=
                  (Multiset.prod_coe _).symm
                _ = ((l₁ : Multiset ℕ) + R).prod := by rw [hW_split]
                _ = (l₁ : Multiset ℕ).prod * R.prod := Multiset.prod_add _ _
                _ = l₁.prod * R.prod := by rw [Multiset.prod_coe]
            have hW_pred : ((wHead.map f).map (· - 1)).prod =
                (l₁.map (· - 1)).prod * (R.map (· - 1)).prod := by
              calc
                ((wHead.map f).map (· - 1)).prod
                  = (((wHead.map f : List ℕ) : Multiset ℕ).map (· - 1)).prod := by
                      rw [Multiset.map_coe, Multiset.prod_coe]
                _ = (((l₁ : Multiset ℕ) + R).map (· - 1)).prod := by rw [hW_split]
                _ = ((l₁ : Multiset ℕ).map (· - 1)).prod * (R.map (· - 1)).prod := by
                      rw [Multiset.map_add, Multiset.prod_add]
                _ = (l₁.map (· - 1)).prod * (R.map (· - 1)).prod := by congr 1
            rw [hW_pred, hW_prod]
            calc
              partA n D T * ((l₁.map (· - 1)).prod * (R.map (· - 1)).prod)
                = (partA n D T * (l₁.map (· - 1)).prod) * (R.map (· - 1)).prod := by ring
              _ ≤ (partB n D T * l₁.prod) * R.prod := Nat.mul_le_mul hr_le hR_le
              _ = partB n D T * (l₁.prod * R.prod) := by ring
          have htriple_strict : (ym - 1) * (yp - 1) * (yq - 1) < ym * yp * yq := by
            have h1 : (ym - 1) * (yp - 1) < ym * yp :=
              Nat.mul_lt_mul'' (by omega) (by omega)
            exact Nat.mul_lt_mul'' h1 (by omega)
          have hwHead_pred_pos : 0 < ((wHead.map f).map (· - 1)).prod :=
            predProd_pos_of_ge_two fun x hx ↦
              hl_ge2 x (hperm_l.mem_iff.mpr (List.mem_append_left _ hx))
          have hstrict : partA n D T * (∏ x ∈ D, (f x - 1)) < partB n D T * (∏ x ∈ D, f x) := by
            rw [hD_prod_pred, hD_prod_f]
            calc
              partA n D T * (((wHead.map f).map (· - 1)).prod * ((ym - 1) * (yp - 1) * (yq - 1)))
                = (partA n D T * ((wHead.map f).map (· - 1)).prod) *
                    ((ym - 1) * (yp - 1) * (yq - 1)) := by ring
              _ < (partA n D T * ((wHead.map f).map (· - 1)).prod) * (ym * yp * yq) :=
                  Nat.mul_lt_mul_of_pos_left htriple_strict (Nat.mul_pos hA_pos hwHead_pred_pos)
              _ ≤ (partB n D T * (wHead.map f).prod) * (ym * yp * yq) :=
                  Nat.mul_le_mul_right _ hwHead_le
              _ = partB n D T * ((wHead.map f).prod * (ym * yp * yq)) := by ring
          omega
        -- `u ≤ l₁.prod` and bound on `l₂`
        have hu_le_l₁ : u ≤ l₁.prod :=
          mem_le_prod_of_pos hu_mem_l₁ fun x hx ↦ le_trans (by decide : 1 ≤ 2) (hl₁_ge2 x hx)
        set d := m - r
        have hl₂_bound : 3 ^ d * l₂.prod ≤ 11 ^ d * u ^ d := by
          have h1 := three_pow_mul_prod_le_eleven_pow (l := l₂) (u := u) fun x hx ↦ by
            have hx_le : x ≤ ym := hl_le_ym x (List.mem_of_mem_drop hx)
            omega
          rwa [hl₂_len] at h1
        have hSm_prod_f : ∏ x ∈ S_m, f x = (wHead.map f).prod * ym := by
          have h := List.prod_toFinset f hwPref_nodup
          dsimp only [S_m]
          rw [h, hwPref_split, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton]
        have hl_prod_split : l₁.prod * l₂.prod = l.prod := by
          rw [← List.prod_append, show l₁ ++ l₂ = l from List.take_append_drop r l]
        have h3B_lt : 3 ^ (d + 1) * partB n D T * (∏ x ∈ S_m, f x) <
            11 ^ (d + 1) * (partA n D T) ^ (2 ^ m) := by
          have hmul_u : (3 ^ (d + 1) * partB n D T * (∏ x ∈ S_m, f x)) * u ≤
              (11 ^ (d + 1) * (partB n D T * l₁.prod) * u ^ d) * u := by
            have hid_u : (∏ x ∈ S_m, f x) * u = ym * (l₁.prod * l₂.prod) := by
              rw [hSm_prod_f, hl_prod_split, hl_prod]; ring
            calc
              (3 ^ (d + 1) * partB n D T * (∏ x ∈ S_m, f x)) * u
                = 3 ^ (d + 1) * partB n D T * ((∏ x ∈ S_m, f x) * u) := by ring
              _ = 3 ^ (d + 1) * partB n D T * (ym * (l₁.prod * l₂.prod)) := by rw [hid_u]
              _ = (3 * ym) * (partB n D T * l₁.prod) * (3 ^ d * l₂.prod) := by rw [pow_succ']; ring
              _ ≤ (11 * u) * (partB n D T * l₁.prod) * (11 ^ d * u ^ d) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ h3ym_le) hl₂_bound
              _ = (11 ^ (d + 1) * (partB n D T * l₁.prod) * u ^ d) * u := by rw [pow_succ']; ring
          have hstep1 : 3 ^ (d + 1) * partB n D T * (∏ x ∈ S_m, f x) ≤
              11 ^ (d + 1) * (partB n D T * l₁.prod) * u ^ d :=
            Nat.le_of_mul_le_mul_right hmul_u (by omega)
          have hu_le_Ar : u ≤ (partA n D T) ^ (2 ^ r) := by
            have : u ≤ partB n D T * l₁.prod := le_trans hu_le_l₁ (Nat.le_mul_of_pos_left _ hB_pos)
            exact le_of_lt (lt_of_le_of_lt this hBl₁_lt)
          have hprod_lt : (partB n D T * l₁.prod) * u ^ d < (partA n D T) ^ (2 ^ m) := by
            have hd_exp : (d + 1) * 2 ^ r ≤ 2 ^ m := by
              calc
                (d + 1) * 2 ^ r ≤ 2 ^ d * 2 ^ r := Nat.mul_le_mul_right _ (succ_le_two_pow d)
                _ = 2 ^ (d + r) := (pow_add 2 d r).symm
                _ = 2 ^ m := by congr 1; omega
            calc
              (partB n D T * l₁.prod) * u ^ d
                < (partA n D T) ^ (2 ^ r) * u ^ d :=
                  Nat.mul_lt_mul_of_pos_right hBl₁_lt (pow_pos (by omega) d)
              _ ≤ (partA n D T) ^ (2 ^ r) * ((partA n D T) ^ (2 ^ r)) ^ d :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu_le_Ar d)
              _ = ((partA n D T) ^ (2 ^ r)) ^ (d + 1) := (pow_succ' _ d).symm
              _ = (partA n D T) ^ ((d + 1) * 2 ^ r) := by rw [← pow_mul, mul_comm]
              _ ≤ (partA n D T) ^ (2 ^ m) := Nat.pow_le_pow_right hA_pos hd_exp
          calc
            3 ^ (d + 1) * partB n D T * (∏ x ∈ S_m, f x)
              ≤ 11 ^ (d + 1) * ((partB n D T * l₁.prod) * u ^ d) := by linarith
            _ < 11 ^ (d + 1) * (partA n D T) ^ (2 ^ m) :=
                Nat.mul_lt_mul_of_pos_left hprod_lt (pow_pos (by decide) _)
        -- Connect `partB n D T * ∏_{x ∈ S_m} f x` to `B_f = 2 * M * (p - 1) * (q - 1)`
        set B_f := 2 * M * (p - 1) * (q - 1)
        have hB_f_id : partB n D T * (∏ x ∈ S_m, f x) = B_f * (∏ x ∈ S_m, x * (x - 1)) := by
          have hM_split : M = (∏ x ∈ T, x ^ n.factorization x) * (∏ x ∈ S_m, x ^ n.factorization x) :=
            Finset.prod_union hTSm_disj
          have hD_pred : ∏ x ∈ D, (x - 1) = (∏ x ∈ S_m, (x - 1)) * ((p - 1) * (q - 1)) := by
            rw [hD_split, Finset.prod_union hSm_disj_pq, Finset.prod_insert hpa,
              Finset.prod_singleton]
          have hSm_f_split : ∏ x ∈ S_m, f x =
              (∏ x ∈ S_m, x) * (∏ x ∈ S_m, x ^ n.factorization x) := by
            dsimp only [f]
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun x _ ↦ pow_succ' x _
          have hSm_mul_pred : (∏ x ∈ S_m, x) * (∏ x ∈ S_m, (x - 1)) = ∏ x ∈ S_m, x * (x - 1) :=
            (Finset.prod_mul_distrib).symm
          unfold partB
          dsimp only [B_f]
          rw [hD_pred, hSm_f_split, hM_split, ← hSm_mul_pred]
          ring
        have hSm_lower : 6 * 20 ^ d ≤ ∏ x ∈ S_m, x * (x - 1) := by
          refine prod_prime_mul_pred_ge (fun x hx ↦ ?_) (by omega)
          have hx_mem := odd_mem_primeFactors hodd hperf (hD_sub (hSm_sub_D hx))
          exact ⟨hx_mem.1, hx_mem.2.1⟩
        have hBf_lt : B_f < (partA n D T) ^ (2 ^ m) := by
          have h11_lt := eleven_pow_lt_three_mul_six_twenty d
          have hmul : 11 ^ (d + 1) * B_f < 11 ^ (d + 1) * (partA n D T) ^ (2 ^ m) := by
            calc
              11 ^ (d + 1) * B_f
                ≤ (3 ^ (d + 1) * (6 * 20 ^ d)) * B_f := Nat.mul_le_mul_right B_f (le_of_lt h11_lt)
              _ = 3 ^ (d + 1) * (B_f * (6 * 20 ^ d)) := by ring
              _ ≤ 3 ^ (d + 1) * (B_f * (∏ x ∈ S_m, x * (x - 1))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left B_f hSm_lower)
              _ = 3 ^ (d + 1) * (partB n D T * (∏ x ∈ S_m, f x)) := by rw [← hB_f_id]
              _ = 3 ^ (d + 1) * partB n D T * (∏ x ∈ S_m, f x) := by ring
              _ < 11 ^ (d + 1) * (partA n D T) ^ (2 ^ m) := h3B_lt
          exact Nat.lt_of_mul_lt_mul_left hmul
        -- Conclude `M * p * q < 2 ^ (2 ^ (2 * omega n - 2))` and feed to Block 3
        have hM_pos : 0 < M :=
          Finset.prod_pos fun x hx ↦ pow_pos (Nat.prime_of_mem_primeFactors (hTSm_sub hx)).pos _
        have ⟨_, hpq_lt⟩ := distinct_odd_primes_prod_ge_15 hp hq hp_odd hq_odd hpq
        have hMpq_lt : M * p * q < 2 ^ (2 ^ (2 * omega n - 2)) := by
          have hA_lt : partA n D T < 2 ^ (2 ^ (2 * omega n - s)) := by omega
          calc
            M * p * q = M * (p * q) := by ring
            _ < M * (2 * (p - 1) * (q - 1)) := Nat.mul_lt_mul_of_pos_left hpq_lt hM_pos
            _ = B_f := by dsimp only [B_f]; ring
            _ < (partA n D T) ^ (2 ^ m) := hBf_lt
            _ < (2 ^ (2 ^ (2 * omega n - s))) ^ (2 ^ m) :=
                Nat.pow_lt_pow_left hA_lt (pow_pos (by decide) m).ne'
            _ = 2 ^ (2 ^ (2 * omega n - s) * 2 ^ m) := (pow_mul _ _ _).symm
            _ = 2 ^ (2 ^ (2 * omega n - s + m)) := by rw [← pow_add]
            _ = 2 ^ (2 ^ (2 * omega n - 2)) := by
                congr 2
                have : s ≤ omega n := by omega
                omega
        have ⟨_, _, h21⟩ := deng_two_component_estimate hodd hperf hp hq hpq ha1 he1 hM_p hM_q hn_eq
        rw [← hexp_10]
        exact lt_trans h21 (Nat.pow_lt_pow_left hMpq_lt (by decide))
      · rw [hwMid_eq, List.length_cons, List.length_cons] at hwMid_len; omega
    · rw [hwLast_eq, List.length_cons, List.length_cons, List.length_cons] at hwLast_len; omega

/-! ### Block 4 — Headline Bounds, Size-to-`ω(n)` Amplifications, & Anti-Spoof -/

/-- **Haowen Deng `5/6` Unconditional World Record (with Exact Sharp Constant `441 = 21^2`)**:
For every odd perfect number `n`:
1. `21 * n ^ 3 < 2 ^ (5 * 2 ^ (2 * omega n - 1))`,
2. `441 * n ^ 6 < 2 ^ (5 * 4 ^ omega n)`,
3. `n ^ 6 < 2 ^ (5 * 4 ^ omega n)`. -/
theorem deng_five_sixths_sharp_bound {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    21 * n ^ 3 < 2 ^ (5 * 2 ^ (2 * omega n - 1)) ∧
    441 * n ^ 6 < 2 ^ (5 * 4 ^ omega n) ∧
    n ^ 6 < 2 ^ (5 * 4 ^ omega n) := by
  have hω3 : 3 ≤ omega n := omega_ge_three_of_odd_perfect hodd hperf
  have h1 : 21 * n ^ 3 < 2 ^ (5 * 2 ^ (2 * omega n - 1)) := deng_cube_sharp_bound hodd hperf
  have h2 : 441 * n ^ 6 < 2 ^ (5 * 4 ^ omega n) := by
    have hsq : (21 * n ^ 3) ^ 2 < (2 ^ (5 * 2 ^ (2 * omega n - 1))) ^ 2 :=
      Nat.pow_lt_pow_left h1 (by decide)
    have h4 : (2 ^ (5 * 2 ^ (2 * omega n - 1))) ^ 2 = 2 ^ (5 * 4 ^ omega n) := by
      rw [← pow_mul]
      congr 1
      have h2w : 2 * omega n = (2 * omega n - 1) + 1 := by omega
      have h4eq : 4 ^ omega n = 2 ^ (2 * omega n) := by rw [pow_mul]; norm_num
      conv_rhs => rw [h4eq, h2w, pow_succ']
      ring
    rw [h4] at hsq
    calc
      441 * n ^ 6 = (21 * n ^ 3) ^ 2 := by ring
      _ < 2 ^ (5 * 4 ^ omega n) := hsq
  have h3 : n ^ 6 < 2 ^ (5 * 4 ^ omega n) := by
    have : n ^ 6 ≤ 441 * n ^ 6 := Nat.le_mul_of_pos_left (n ^ 6) (by decide)
    omega
  exact ⟨h1, h2, h3⟩

/-- Headline standalone form of Haowen Deng's `5/6` unconditional bound. -/
theorem odd_perfect_pow_six_lt_two_pow_five_mul_four_pow_omega
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    n ^ 6 < 2 ^ (5 * 4 ^ omega n) :=
  (deng_five_sixths_sharp_bound hodd hperf).2.2

/-- Corollaries: Bradley Taylor's `7/8` bound and Pace Nielsen's `2 ^ (4 ^ ω(n))` bound. -/
theorem taylor_seven_eighths_and_nielsen_of_deng {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    n ^ 8 < 2 ^ (7 * 4 ^ omega n) ∧ n < 2 ^ (4 ^ omega n) := by
  have h56 : n ^ 6 < 2 ^ (5 * 4 ^ omega n) :=
    odd_perfect_pow_six_lt_two_pow_five_mul_four_pow_omega n hodd hperf
  have htaylor : n ^ 8 < 2 ^ (7 * 4 ^ omega n) := by
    refine lt_of_pow_lt_pow_nat (k := 3) ?_
    calc
      (n ^ 8) ^ 3 = (n ^ 6) ^ 4 := by ring
      _ < (2 ^ (5 * 4 ^ omega n)) ^ 4 := Nat.pow_lt_pow_left h56 (by decide)
      _ = 2 ^ (20 * 4 ^ omega n) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (21 * 4 ^ omega n) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))
      _ = (2 ^ (7 * 4 ^ omega n)) ^ 3 := by rw [← pow_mul]; congr 1; ring
  have hnielsen : n < 2 ^ (4 ^ omega n) := by
    refine lt_of_pow_lt_pow_nat (k := 6) ?_
    calc
      n ^ 6 < 2 ^ (5 * 4 ^ omega n) := h56
      _ ≤ 2 ^ (6 * 4 ^ omega n) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))
      _ = (2 ^ (4 ^ omega n)) ^ 6 := by rw [← pow_mul, mul_comm]
  exact ⟨htaylor, hnielsen⟩

private theorem two_pow_lt_ten_pow_of_mul_le {a b : ℕ} (ha : 0 < a) (h : 28 * a ≤ 93 * b) :
    2 ^ a < 10 ^ b := by
  refine lt_of_pow_lt_pow_nat (k := 93) ?_
  have h93 : 2 ^ 93 < 10 ^ 28 := by norm_num
  calc
    (2 ^ a) ^ 93 = (2 ^ 93) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ < (10 ^ 28) ^ a := Nat.pow_lt_pow_left h93 ha.ne'
    _ = 10 ^ (28 * a) := by rw [← pow_mul]
    _ ≤ 10 ^ (93 * b) := Nat.pow_le_pow_right (by decide) h
    _ = (10 ^ b) ^ 93 := by rw [← pow_mul, mul_comm]

private theorem omega_ge_of_ten_pow_lt {k E n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hbig : 10 ^ E < n)
    (hexp : 28 * (5 * 4 ^ k) ≤ 93 * (E * 6)) :
    k + 1 ≤ omega n := by
  by_contra hlt
  have hlek : omega n ≤ k := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  have hup : n ^ 6 < 2 ^ (5 * 4 ^ k) := by
    calc
      n ^ 6 < 2 ^ (5 * 4 ^ omega n) :=
        odd_perfect_pow_six_lt_two_pow_five_mul_four_pow_omega n hodd hperf
      _ ≤ 2 ^ (5 * 4 ^ k) :=
        Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) hlek))
  have hlo : 10 ^ (E * 6) < n ^ 6 := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hbig (by decide)
  have hcmp : 2 ^ (5 * 4 ^ k) < 10 ^ (E * 6) :=
    two_pow_lt_ten_pow_of_mul_le (Nat.mul_pos (by decide) (pow_pos (by decide) k)) hexp
  exact lt_asymm hlo (lt_trans hup hcmp)

/-- Direct size-to-`ω(n)` amplifications from Deng `5/6`:
1. Brent–Cohen–te Riele `10 ^ 300 < n ⇒ 6 ≤ omega n` (strictly impossible from Nielsen 2003!),
2. `10 ^ 1028 < n ⇒ 7 ≤ omega n` (hence Ochem–Rao `10^1500` & `10^2200` ⇒ `7 ≤ omega n`),
3. Ochem–Zelinsky `10 ^ (503 * 10 ^ 9) < n ⇒ 21 ≤ omega n`,
4. Effective Dickson finiteness ceiling: `omega n ≤ k → n ^ 6 < 2 ^ (5 * 4 ^ k)`. -/
theorem deng_five_sixths_omega_amplifications :
    (∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 300 < n → 6 ≤ omega n) ∧
    (∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 1028 < n → 7 ≤ omega n) ∧
    (OchemRaoLowerBoundStmt → ∀ n : ℕ, Odd n → Nat.Perfect n → 7 ≤ omega n) ∧
    (OchemRaoUpdatedLowerBoundStmt → ∀ n : ℕ, Odd n → Nat.Perfect n → 7 ≤ omega n) ∧
    (∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ (503 * 10 ^ 9) < n → 21 ≤ omega n) ∧
    (∀ k n : ℕ, Odd n → Nat.Perfect n → omega n ≤ k → n ^ 6 < 2 ^ (5 * 4 ^ k)) := by
  have hce : ∀ k n : ℕ, Odd n → Nat.Perfect n → omega n ≤ k → n ^ 6 < 2 ^ (5 * 4 ^ k) := by
    intro k n hodd hperf hle
    calc
      n ^ 6 < 2 ^ (5 * 4 ^ omega n) :=
        odd_perfect_pow_six_lt_two_pow_five_mul_four_pow_omega n hodd hperf
      _ ≤ 2 ^ (5 * 4 ^ k) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) hle))
  have h6 : ∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 300 < n → 6 ≤ omega n :=
    fun _ hodd hperf hbig ↦ omega_ge_of_ten_pow_lt (k := 5) hodd hperf hbig (by norm_num)
  have h7 : ∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 1028 < n → 7 ≤ omega n :=
    fun _ hodd hperf hbig ↦ omega_ge_of_ten_pow_lt (k := 6) hodd hperf hbig (by norm_num)
  have hor1 : OchemRaoLowerBoundStmt → ∀ n : ℕ, Odd n → Nat.Perfect n → 7 ≤ omega n :=
    fun hOR n hodd hperf ↦
      omega_ge_of_ten_pow_lt (k := 6) hodd hperf (hOR n hodd hperf).1 (by norm_num)
  have hor2 : OchemRaoUpdatedLowerBoundStmt → ∀ n : ℕ, Odd n → Nat.Perfect n → 7 ≤ omega n :=
    fun hOR n hodd hperf ↦
      omega_ge_of_ten_pow_lt (k := 6) hodd hperf (hOR n hodd hperf).1 (by norm_num)
  have h21 : ∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ (503 * 10 ^ 9) < n → 21 ≤ omega n :=
    fun _ hodd hperf hbig ↦ omega_ge_of_ten_pow_lt (k := 20) hodd hperf hbig (by norm_num)
  exact ⟨h6, h7, hor1, hor2, h21, hce⟩

/-- Anti-spoof filter on Descartes' spoof `N = 198585576189 = 3^2·7^2·11^2·13^2·22021`
plus exact sharpness certificate `21 * 512 * 1024 ≤ 15 ^ 6 < 22 * 512 * 1024`. -/
theorem descartesSpoof_deng_five_sixths_filter :
    let N : ℕ := 198585576189
    ¬ Nat.Perfect N ∧ 22021 = 19 ^ 2 * 61 ∧
    21 * 512 * 1024 ≤ 15 ^ 6 ∧ 15 ^ 6 < 22 * 512 * 1024 ∧
    441 * N ^ 6 < 2 ^ (5 * 4 ^ 5) := by
  dsimp only
  have hnot_perf : ¬ Nat.Perfect 198585576189 := by
    intro hperf
    have hσ := sigma_one_eq_two_mul_of_perfect hperf
    have hfac : (198585576189 : ℕ) = 3 ^ 2 * (7 ^ 2 * (11 ^ 2 * (13 ^ 2 * (19 ^ 2 * 61 ^ 1)))) := by
      norm_num
    have hσ_val : σ 1 198585576189 =
        σ 1 (3 ^ 2) * (σ 1 (7 ^ 2) * (σ 1 (11 ^ 2) * (σ 1 (13 ^ 2) * (σ 1 (19 ^ 2) * σ 1 (61 ^ 1))))) := by
      conv_lhs => rw [hfac]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide)]
    rw [hσ_val,
      Assumptions.Proofs.sigma_one_prime_pow (by norm_num),
      Assumptions.Proofs.sigma_one_prime_pow (by norm_num),
      Assumptions.Proofs.sigma_one_prime_pow (by norm_num),
      Assumptions.Proofs.sigma_one_prime_pow (by norm_num),
      Assumptions.Proofs.sigma_one_prime_pow (by norm_num),
      Assumptions.Proofs.sigma_one_prime_pow (by norm_num)] at hσ
    norm_num [Finset.sum_range_succ] at hσ
  have hbound : 441 * 198585576189 ^ 6 < 2 ^ (5 * 4 ^ 5) := by
    have h1 : (198585576189 : ℕ) < 2 ^ 38 := by norm_num
    have h2 : (441 : ℕ) < 2 ^ 9 := by norm_num
    calc
      441 * 198585576189 ^ 6 < 2 ^ 9 * (2 ^ 38) ^ 6 :=
        Nat.mul_lt_mul'' h2 (Nat.pow_lt_pow_left h1 (by decide))
      _ = 2 ^ 237 := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ (5 * 4 ^ 5) := Nat.pow_lt_pow_right (by decide) (by norm_num)
  exact ⟨hnot_perf, by norm_num, by norm_num, by norm_num, hbound⟩

end Strategy.Proofs
