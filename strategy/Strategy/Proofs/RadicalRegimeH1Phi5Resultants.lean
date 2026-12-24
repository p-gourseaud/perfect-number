module

public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.RadicalRegimeCore
public import Strategy.Proofs.RadicalRegimeSub73Resultants
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Branch `H1` (`e_q ≥ 2`) Breakthrough to `15/26` via 4 All-Positive `Φ₅`-Resultants

Formalizes Blueprint #5 (100% unconditional, pure `ℕ`/`ℤ`, zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global `instance`, standard axioms only):

* **Block 1 — All 4 All-Positive `ℕ`-Polynomial `Φ₅`-Modular Resultants (`m = 1, 2, 3, 4`)**:
  For `Φ₅(q) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p` and `r ^ 2 + r + 1 = c * q ^ m`:
  - `phi5Res0_m{1..4}` and `phi5Res1_m{1..4}` (explicit all-positive `ℕ` polynomials);
  - `phi5_resultant_mod_r_m{1..4}` (`r ∣ R₀(c, k)`, proved by `ring`) and
    `phi5_resultant_mod_r_sq_m{1..4}` (`r ^ 2 ∣ R₀(c, k) + r * R₁(c, k)`, proved by `ring`);
  - Quantitative bounds `p ^ m < 31 ^ m * r ^ 7` (mod `r`, with tight constants `31, 72, 125, 388`),
    two-branch mod-`r ^ 2` disjunctions, and the unified mod-`r ^ 2` bound
    `p ^ (3 * m) ≤ 4000000 ^ m * r ^ 20`.
* **Block 2 — `q = 3` Exclusion, `f_q ≥ 3` Impossibility, `f_q = 2` Tier C, & `f_q ≥ 1` (`11/20`)**:
  - `no_odd_perfect_H1_e2_q_eq_three` (`Φ₅(3) = 121 = 11 ^ 2` has no prime factor `≡ 1 [MOD 4]`);
  - `no_odd_perfect_H1_e2_fq_ge_three` (`f_q ≥ 3` impossible);
  - `odd_perfect_H1_e2_fq_eq_two_tier_C` (`9 * (radical n) ^ 2 < 2 * n`, strict Tier C);
  - `odd_perfect_branch_H1_f_ge_one_radical_pow_20_lt_pow_11`
    (`(Assumptions.radical n) ^ 20 < n ^ 11` unconditionally for every `e ≥ 2, f_q ≥ 1`).
* **Block 3 — Complete `f_q = 0` Dispatch (`b₂ ≥ 1`, All-`V₁`, `M₀ ≥ 1`, `M₁ ≥ 2`, `M₁ = 1 ∧ M₂ = 3`)**:
  Crushes every leaf to strict constant-`1` `(Assumptions.radical n) ^ 26 < n ^ 15`.
* **Block 4 — Headline Theorems**:
  - `odd_perfect_branch_H1_radical_pow_26_lt_pow_15`: `(Assumptions.radical n) ^ 26 < n ^ 15`;
  - `odd_perfect_branch_H1_radical_pow_26_lt_const_mul_pow_15`:
    `(Assumptions.radical n) ^ 26 < 2 ^ 36 * n ^ 15`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — All 4 All-Positive `ℕ`-Polynomial `Φ₅`-Modular Resultants (`m = 1, 2, 3, 4`) -/

/-- All-positive `ℕ` resultant `R₀(c, k) = Res_q(Φ₅(q) + k, c * q - 1)` for `m = 1` (6 terms). -/
@[expose] def phi5Res0_m1 (c k : ℕ) : ℕ :=
  c ^ 4 * k + c ^ 4 + c ^ 3 + c ^ 2 + c + 1

/-- All-positive linear `r`-coefficient `R₁(c, k)` of `Res_q(Φ₅(q) + k, c * q - (r + 1))` for `m = 1`. -/
@[expose] def phi5Res1_m1 (c _k : ℕ) : ℕ :=
  c ^ 3 + 2 * c ^ 2 + 3 * c + 4

/-- All-positive `ℕ` resultant `R₀(c, k) = Res_q(Φ₅(q) + k, c * q ^ 2 - 1)` for `m = 2` (9 terms). -/
@[expose] def phi5Res0_m2 (c k : ℕ) : ℕ :=
  c ^ 4 * k ^ 2 + 2 * c ^ 4 * k + c ^ 4 + 2 * c ^ 3 * k + c ^ 3 +
    2 * c ^ 2 * k + c ^ 2 + c + 1

/-- All-positive linear `r`-coefficient `R₁(c, k)` of `Res_q(Φ₅(q) + k, c * q ^ 2 - (r + 1))` for `m = 2`. -/
@[expose] def phi5Res1_m2 (c k : ℕ) : ℕ :=
  2 * c ^ 3 * k + c ^ 3 + 4 * c ^ 2 * k + 2 * c ^ 2 + 3 * c + 4

/-- All-positive `ℕ` resultant `R₀(c, k) = Res_q(Φ₅(q) + k, c * q ^ 3 - 1)` for `m = 3` (10 terms). -/
@[expose] def phi5Res0_m3 (c k : ℕ) : ℕ :=
  c ^ 4 * k ^ 3 + 3 * c ^ 4 * k ^ 2 + 3 * c ^ 4 * k + c ^ 4 +
    3 * c ^ 3 * k ^ 2 + 3 * c ^ 3 * k + c ^ 3 + c ^ 2 + c + 1

/-- All-positive linear `r`-coefficient `R₁(c, k)` of `Res_q(Φ₅(q) + k, c * q ^ 3 - (r + 1))` for `m = 3`. -/
@[expose] def phi5Res1_m3 (c k : ℕ) : ℕ :=
  3 * c ^ 3 * k ^ 2 + 3 * c ^ 3 * k + c ^ 3 + 2 * c ^ 2 + 3 * c + 4

/-- All-positive `ℕ` resultant `R₀(c, k) = Res_q(Φ₅(q) + k, c * q ^ 4 - 1)` for `m = 4` (15 terms). -/
@[expose] def phi5Res0_m4 (c k : ℕ) : ℕ :=
  c ^ 4 * k ^ 4 + 4 * c ^ 4 * k ^ 3 + 6 * c ^ 4 * k ^ 2 + 4 * c ^ 4 * k + c ^ 4 +
    4 * c ^ 3 * k ^ 3 + 6 * c ^ 3 * k ^ 2 + 4 * c ^ 3 * k + c ^ 3 +
    6 * c ^ 2 * k ^ 2 + 4 * c ^ 2 * k + c ^ 2 + 4 * c * k + c + 1

/-- All-positive linear `r`-coefficient `R₁(c, k)` of `Res_q(Φ₅(q) + k, c * q ^ 4 - (r + 1))` for `m = 4`. -/
@[expose] def phi5Res1_m4 (c k : ℕ) : ℕ :=
  4 * c ^ 3 * k ^ 3 + 6 * c ^ 3 * k ^ 2 + 4 * c ^ 3 * k + c ^ 3 +
    12 * c ^ 2 * k ^ 2 + 8 * c ^ 2 * k + 2 * c ^ 2 + 12 * c * k + 3 * c + 4

private theorem monomial_le_h1phi5 {c k a b A B : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k)
    (ha : a ≤ A) (hb : b ≤ B) : c ^ a * k ^ b ≤ c ^ A * k ^ B :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hc ha) (Nat.pow_le_pow_right hk hb)

private theorem phi5_div_setup {p q r k c m : ℕ}
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ m) :
    ((q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) =
      (k : ℤ) * ((p : ℤ) + 1)) ∧
    ((c : ℤ) * (q : ℤ) ^ m - 1 = (r : ℤ) * ((r : ℤ) + 1)) ∧
    ((c : ℤ) * (q : ℤ) ^ m - ((r : ℤ) + 1) = (r : ℤ) ^ 2) := by
  have hkz : (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by
    exact_mod_cast hk
  have hcz : (r : ℤ) ^ 2 + (r : ℤ) + 1 = (c : ℤ) * (q : ℤ) ^ m := by
    exact_mod_cast hc
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **`Φ₅`-resultant `m = 1` (mod `r`)**: all-positive `ℕ` divisibility `r ∣ phi5Res0_m1 c k`
and explicit bound `phi5Res0_m1 c k ≤ 6 * c ^ 4 * k`. -/
theorem phi5_resultant_mod_r_m1 {p q r k c : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q)
    (hr : r ∣ p + 1) :
    r ∣ phi5Res0_m1 c k ∧ 0 < phi5Res0_m1 c k ∧ phi5Res0_m1 c k ≤ 6 * c ^ 4 * k := by
  have hdvd : r ∣ phi5Res0_m1 c k := by
    suffices hZ : (r : ℤ) ∣ (phi5Res0_m1 c k : ℤ) by exact_mod_cast hZ
    obtain ⟨hP, hG, _⟩ := phi5_div_setup (m := 1) hk (by simpa only [pow_one] using hc)
    have hrz : (r : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hr
    have hPd : (r : ℤ) ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
      rw [hP]; exact dvd_mul_of_dvd_right hrz _
    have hGd : (r : ℤ) ∣ (c : ℤ) * (q : ℤ) - 1 := by
      have : (c : ℤ) * (q : ℤ) ^ 1 - 1 = (c : ℤ) * (q : ℤ) - 1 := by ring
      rw [← this, hG]; exact dvd_mul_right _ _
    set Q : ℤ := (q : ℤ); set C : ℤ := (c : ℤ); set K : ℤ := (k : ℤ)
    have hid : (phi5Res0_m1 c k : ℤ) =
        C ^ 4 * (Q ^ 4 + Q ^ 3 + Q ^ 2 + Q + (K + 1)) +
        (-C ^ 3 * Q ^ 3 - C ^ 3 * Q ^ 2 - C ^ 3 * Q - C ^ 3 - C ^ 2 * Q ^ 2 -
          C ^ 2 * Q - C ^ 2 - C * Q - C - 1) * (C * Q - 1) := by
      unfold phi5Res0_m1; dsimp only [Q, C, K]; push_cast; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hPd _) (dvd_mul_of_dvd_right hGd _)
  have hle : phi5Res0_m1 c k ≤ 6 * c ^ 4 * k := by
    unfold phi5Res0_m1
    have h40 : c ^ 4 ≤ c ^ 4 * k := by
      simpa only [pow_zero, mul_one, pow_one] using
        monomial_le_h1phi5 hc1 hk1 (le_refl 4) (Nat.zero_le 1)
    have h30 : c ^ 3 ≤ c ^ 4 * k := by
      simpa only [pow_zero, mul_one, pow_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 3 ≤ 4) (Nat.zero_le 1)
    have h20 : c ^ 2 ≤ c ^ 4 * k := by
      simpa only [pow_zero, mul_one, pow_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 4) (Nat.zero_le 1)
    have h10 : c ≤ c ^ 4 * k := by
      simpa only [pow_one, pow_zero, mul_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 1 ≤ 4) (Nat.zero_le 1)
    have h00 : 1 ≤ c ^ 4 * k := by
      simpa only [pow_zero, mul_one, pow_one] using
        monomial_le_h1phi5 hc1 hk1 (Nat.zero_le 4) (Nat.zero_le 1)
    linarith
  exact ⟨hdvd, by unfold phi5Res0_m1; positivity, hle⟩

/-- **`Φ₅`-resultant `m = 1` (mod `r ^ 2`)**: all-positive `ℕ` divisibility
`r ^ 2 ∣ phi5Res0_m1 c k + r * phi5Res1_m1 c k` and explicit bound `phi5Res1_m1 c k ≤ 10 * c ^ 3`. -/
theorem phi5_resultant_mod_r_sq_m1 {p q r k c : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q)
    (hr2 : r ^ 2 ∣ p + 1) :
    r ^ 2 ∣ phi5Res0_m1 c k + r * phi5Res1_m1 c k ∧
    0 < phi5Res1_m1 c k ∧ phi5Res1_m1 c k ≤ 10 * c ^ 3 := by
  have hdvd : r ^ 2 ∣ phi5Res0_m1 c k + r * phi5Res1_m1 c k := by
    suffices hZ : ((r : ℤ) ^ 2) ∣ ((phi5Res0_m1 c k : ℤ) + (r : ℤ) * (phi5Res1_m1 c k : ℤ)) by
      exact_mod_cast hZ
    obtain ⟨hP, _, hG2⟩ := phi5_div_setup (m := 1) hk (by simpa only [pow_one] using hc)
    have hr2z : (r : ℤ) ^ 2 ∣ (p : ℤ) + 1 := by exact_mod_cast hr2
    have hPd : (r : ℤ) ^ 2 ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
      rw [hP]; exact dvd_mul_of_dvd_right hr2z _
    have hGd : (r : ℤ) ^ 2 ∣ (c : ℤ) * (q : ℤ) - ((r : ℤ) + 1) := by
      have : (c : ℤ) * (q : ℤ) ^ 1 - ((r : ℤ) + 1) = (c : ℤ) * (q : ℤ) - ((r : ℤ) + 1) := by ring
      rw [← this, hG2]
    set Q : ℤ := (q : ℤ); set C : ℤ := (c : ℤ); set K : ℤ := (k : ℤ); set R : ℤ := (r : ℤ)
    have hid : (phi5Res0_m1 c k : ℤ) + R * (phi5Res1_m1 c k : ℤ) =
        C ^ 4 * (Q ^ 4 + Q ^ 3 + Q ^ 2 + Q + (K + 1)) +
        (-C ^ 3 * Q ^ 3 - C ^ 3 * Q ^ 2 - C ^ 3 * Q - C ^ 3 - C ^ 2 * Q ^ 2 * R -
          C ^ 2 * Q ^ 2 - C ^ 2 * Q * R - C ^ 2 * Q - C ^ 2 * R - C ^ 2 - 2 * C * Q * R -
          C * Q - 2 * C * R - C - 3 * R - 1) * (C * Q - (R + 1)) +
        R ^ 2 * (-C ^ 2 * Q ^ 2 - C ^ 2 * Q - C ^ 2 - 2 * C * Q - 2 * C - 3) := by
      unfold phi5Res0_m1 phi5Res1_m1; dsimp only [Q, C, K, R]; push_cast; ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hPd _) (dvd_mul_of_dvd_right hGd _))
      (dvd_mul_right _ _)
  have hle : phi5Res1_m1 c k ≤ 10 * c ^ 3 := by
    unfold phi5Res1_m1
    have h2 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right hc1 (by decide)
    have h1 : c ≤ c ^ 3 := by simpa only [pow_one] using Nat.pow_le_pow_right hc1 (by decide : 1 ≤ 3)
    have h0 : 1 ≤ c ^ 3 := Nat.one_le_pow 3 c hc1
    linarith
  have _ := hk1
  exact ⟨hdvd, by unfold phi5Res1_m1; positivity, hle⟩

/-- **`Φ₅`-resultant `m = 2` (mod `r`)**: all-positive `ℕ` divisibility `r ∣ phi5Res0_m2 c k`
and explicit bound `phi5Res0_m2 c k ≤ 12 * c ^ 4 * k ^ 2`. -/
theorem phi5_resultant_mod_r_m2 {p q r k c : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ 2)
    (hr : r ∣ p + 1) :
    r ∣ phi5Res0_m2 c k ∧ 0 < phi5Res0_m2 c k ∧ phi5Res0_m2 c k ≤ 12 * c ^ 4 * k ^ 2 := by
  have hdvd : r ∣ phi5Res0_m2 c k := by
    suffices hZ : (r : ℤ) ∣ (phi5Res0_m2 c k : ℤ) by exact_mod_cast hZ
    obtain ⟨hP, hG, _⟩ := phi5_div_setup (m := 2) hk hc
    have hrz : (r : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hr
    have hPd : (r : ℤ) ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
      rw [hP]; exact dvd_mul_of_dvd_right hrz _
    have hGd : (r : ℤ) ∣ (c : ℤ) * (q : ℤ) ^ 2 - 1 := by
      rw [hG]; exact dvd_mul_right _ _
    set Q : ℤ := (q : ℤ); set C : ℤ := (c : ℤ); set K : ℤ := (k : ℤ)
    have hid : (phi5Res0_m2 c k : ℤ) =
        (C ^ 4 * K - C ^ 4 * Q + C ^ 4 - C ^ 3 * Q + C ^ 3 + C ^ 2) *
          (Q ^ 4 + Q ^ 3 + Q ^ 2 + Q + (K + 1)) +
        (-C ^ 3 * K * Q ^ 2 - C ^ 3 * K * Q - C ^ 3 * K + C ^ 3 * Q ^ 3 - C ^ 2 * K +
          C ^ 2 * Q ^ 3 + C ^ 2 * Q - C * Q ^ 2 - C - 1) * (C * Q ^ 2 - 1) := by
      unfold phi5Res0_m2; dsimp only [Q, C, K]; push_cast; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hPd _) (dvd_mul_of_dvd_right hGd _)
  have hle : phi5Res0_m2 c k ≤ 12 * c ^ 4 * k ^ 2 := by
    unfold phi5Res0_m2
    have h41 : c ^ 4 * k ≤ c ^ 4 * k ^ 2 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 4) (by decide : 1 ≤ 2)
    have h40 : c ^ 4 ≤ c ^ 4 * k ^ 2 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 4) (Nat.zero_le 2)
    have h31 : c ^ 3 * k ≤ c ^ 4 * k ^ 2 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 3 ≤ 4) (by decide : 1 ≤ 2)
    have h30 : c ^ 3 ≤ c ^ 4 * k ^ 2 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 3 ≤ 4) (Nat.zero_le 2)
    have h21 : c ^ 2 * k ≤ c ^ 4 * k ^ 2 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 4) (by decide : 1 ≤ 2)
    have h20 : c ^ 2 ≤ c ^ 4 * k ^ 2 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 4) (Nat.zero_le 2)
    have h10 : c ≤ c ^ 4 * k ^ 2 := by
      simpa only [pow_one, pow_zero, mul_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 1 ≤ 4) (Nat.zero_le 2)
    have h00 : 1 ≤ c ^ 4 * k ^ 2 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (Nat.zero_le 4) (Nat.zero_le 2)
    linarith
  exact ⟨hdvd, by unfold phi5Res0_m2; positivity, hle⟩

/-- **`Φ₅`-resultant `m = 2` (mod `r ^ 2`)**: all-positive `ℕ` divisibility
`r ^ 2 ∣ phi5Res0_m2 c k + r * phi5Res1_m2 c k` and explicit bound `phi5Res1_m2 c k ≤ 16 * c ^ 3 * k`. -/
theorem phi5_resultant_mod_r_sq_m2 {p q r k c : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ 2)
    (hr2 : r ^ 2 ∣ p + 1) :
    r ^ 2 ∣ phi5Res0_m2 c k + r * phi5Res1_m2 c k ∧
    0 < phi5Res1_m2 c k ∧ phi5Res1_m2 c k ≤ 16 * c ^ 3 * k := by
  have hdvd : r ^ 2 ∣ phi5Res0_m2 c k + r * phi5Res1_m2 c k := by
    suffices hZ : ((r : ℤ) ^ 2) ∣ ((phi5Res0_m2 c k : ℤ) + (r : ℤ) * (phi5Res1_m2 c k : ℤ)) by
      exact_mod_cast hZ
    obtain ⟨hP, _, hG2⟩ := phi5_div_setup (m := 2) hk hc
    have hr2z : (r : ℤ) ^ 2 ∣ (p : ℤ) + 1 := by exact_mod_cast hr2
    have hPd : (r : ℤ) ^ 2 ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
      rw [hP]; exact dvd_mul_of_dvd_right hr2z _
    have hGd : (r : ℤ) ^ 2 ∣ (c : ℤ) * (q : ℤ) ^ 2 - ((r : ℤ) + 1) := by rw [hG2]
    set Q : ℤ := (q : ℤ); set C : ℤ := (c : ℤ); set K : ℤ := (k : ℤ); set R : ℤ := (r : ℤ)
    have hid : (phi5Res0_m2 c k : ℤ) + R * (phi5Res1_m2 c k : ℤ) =
        (C ^ 4 * K - C ^ 4 * Q + C ^ 4 - C ^ 3 * Q * R - C ^ 3 * Q + C ^ 3 * R +
          C ^ 3 + 2 * C ^ 2 * R + C ^ 2) * (Q ^ 4 + Q ^ 3 + Q ^ 2 + Q + (K + 1)) +
        (-C ^ 3 * K * Q ^ 2 - C ^ 3 * K * Q - C ^ 3 * K + C ^ 3 * Q ^ 3 - C ^ 2 * K * R -
          C ^ 2 * K + C ^ 2 * Q ^ 3 * R + C ^ 2 * Q ^ 3 + C ^ 2 * Q * R + C ^ 2 * Q -
          2 * C * Q ^ 2 * R - C * Q ^ 2 - 2 * C * R - C - 3 * R - 1) * (C * Q ^ 2 - (R + 1)) +
        R ^ 2 * (-C ^ 2 * K + C ^ 2 * Q ^ 3 + C ^ 2 * Q - 2 * C * Q ^ 2 - 2 * C - 3) := by
      unfold phi5Res0_m2 phi5Res1_m2; dsimp only [Q, C, K, R]; push_cast; ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hPd _) (dvd_mul_of_dvd_right hGd _))
      (dvd_mul_right _ _)
  have hle : phi5Res1_m2 c k ≤ 16 * c ^ 3 * k := by
    unfold phi5Res1_m2
    have h30 : c ^ 3 ≤ c ^ 3 * k := by
      simpa only [pow_zero, mul_one, pow_one] using
        monomial_le_h1phi5 hc1 hk1 (le_refl 3) (Nat.zero_le 1)
    have h21 : c ^ 2 * k ≤ c ^ 3 * k := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 3) (le_refl 1)
    have h20 : c ^ 2 ≤ c ^ 3 * k := by
      simpa only [pow_zero, mul_one, pow_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 3) (Nat.zero_le 1)
    have h10 : c ≤ c ^ 3 * k := by
      simpa only [pow_one, pow_zero, mul_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 1 ≤ 3) (Nat.zero_le 1)
    have h00 : 1 ≤ c ^ 3 * k := by
      simpa only [pow_zero, mul_one, pow_one] using
        monomial_le_h1phi5 hc1 hk1 (Nat.zero_le 3) (Nat.zero_le 1)
    linarith
  exact ⟨hdvd, by unfold phi5Res1_m2; positivity, hle⟩

/-- **`Φ₅`-resultant `m = 3` (mod `r`)**: all-positive `ℕ` divisibility `r ∣ phi5Res0_m3 c k`
and explicit bound `phi5Res0_m3 c k ≤ 18 * c ^ 4 * k ^ 3`. -/
theorem phi5_resultant_mod_r_m3 {p q r k c : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ 3)
    (hr : r ∣ p + 1) :
    r ∣ phi5Res0_m3 c k ∧ 0 < phi5Res0_m3 c k ∧ phi5Res0_m3 c k ≤ 18 * c ^ 4 * k ^ 3 := by
  have hdvd : r ∣ phi5Res0_m3 c k := by
    suffices hZ : (r : ℤ) ∣ (phi5Res0_m3 c k : ℤ) by exact_mod_cast hZ
    obtain ⟨hP, hG, _⟩ := phi5_div_setup (m := 3) hk hc
    have hrz : (r : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hr
    have hPd : (r : ℤ) ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
      rw [hP]; exact dvd_mul_of_dvd_right hrz _
    have hGd : (r : ℤ) ∣ (c : ℤ) * (q : ℤ) ^ 3 - 1 := by
      rw [hG]; exact dvd_mul_right _ _
    set Q : ℤ := (q : ℤ); set C : ℤ := (c : ℤ); set K : ℤ := (k : ℤ)
    have hid : (phi5Res0_m3 c k : ℤ) =
        (C ^ 4 * K ^ 2 - C ^ 4 * K * Q ^ 2 - C ^ 4 * K * Q + 2 * C ^ 4 * K - C ^ 4 * Q +
          C ^ 4 - C ^ 3 * K * Q + 2 * C ^ 3 * K + C ^ 3 * Q ^ 2 - C ^ 3 * Q + C ^ 3 +
          C ^ 2 * Q ^ 2 - C ^ 2 * Q) * (Q ^ 4 + Q ^ 3 + Q ^ 2 + Q + (K + 1)) +
        (-C ^ 3 * K ^ 2 * Q - C ^ 3 * K ^ 2 + C ^ 3 * K * Q ^ 3 + 2 * C ^ 3 * K * Q ^ 2 +
          C ^ 3 * Q ^ 2 + C ^ 2 * K * Q ^ 2 - C ^ 2 * K * Q - C ^ 2 * Q ^ 3 - C ^ 2 * Q -
          C ^ 2 - C * Q ^ 3 - C - 1) * (C * Q ^ 3 - 1) := by
      unfold phi5Res0_m3; dsimp only [Q, C, K]; push_cast; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hPd _) (dvd_mul_of_dvd_right hGd _)
  have hle : phi5Res0_m3 c k ≤ 18 * c ^ 4 * k ^ 3 := by
    unfold phi5Res0_m3
    have h42 : c ^ 4 * k ^ 2 ≤ c ^ 4 * k ^ 3 := monomial_le_h1phi5 hc1 hk1 (le_refl 4) (by decide)
    have h41 : c ^ 4 * k ≤ c ^ 4 * k ^ 3 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 4) (by decide : 1 ≤ 3)
    have h40 : c ^ 4 ≤ c ^ 4 * k ^ 3 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 4) (Nat.zero_le 3)
    have h32 : c ^ 3 * k ^ 2 ≤ c ^ 4 * k ^ 3 :=
      monomial_le_h1phi5 hc1 hk1 (by decide) (by decide)
    have h31 : c ^ 3 * k ≤ c ^ 4 * k ^ 3 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 3 ≤ 4) (by decide : 1 ≤ 3)
    have h30 : c ^ 3 ≤ c ^ 4 * k ^ 3 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 3 ≤ 4) (Nat.zero_le 3)
    have h20 : c ^ 2 ≤ c ^ 4 * k ^ 3 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 4) (Nat.zero_le 3)
    have h10 : c ≤ c ^ 4 * k ^ 3 := by
      simpa only [pow_one, pow_zero, mul_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 1 ≤ 4) (Nat.zero_le 3)
    have h00 : 1 ≤ c ^ 4 * k ^ 3 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (Nat.zero_le 4) (Nat.zero_le 3)
    linarith
  exact ⟨hdvd, by unfold phi5Res0_m3; positivity, hle⟩

/-- **`Φ₅`-resultant `m = 3` (mod `r ^ 2`)**: all-positive `ℕ` divisibility
`r ^ 2 ∣ phi5Res0_m3 c k + r * phi5Res1_m3 c k` and explicit bound `phi5Res1_m3 c k ≤ 16 * c ^ 3 * k ^ 2`. -/
theorem phi5_resultant_mod_r_sq_m3 {p q r k c : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ 3)
    (hr2 : r ^ 2 ∣ p + 1) :
    r ^ 2 ∣ phi5Res0_m3 c k + r * phi5Res1_m3 c k ∧
    0 < phi5Res1_m3 c k ∧ phi5Res1_m3 c k ≤ 16 * c ^ 3 * k ^ 2 := by
  have hdvd : r ^ 2 ∣ phi5Res0_m3 c k + r * phi5Res1_m3 c k := by
    suffices hZ : ((r : ℤ) ^ 2) ∣ ((phi5Res0_m3 c k : ℤ) + (r : ℤ) * (phi5Res1_m3 c k : ℤ)) by
      exact_mod_cast hZ
    obtain ⟨hP, _, hG2⟩ := phi5_div_setup (m := 3) hk hc
    have hr2z : (r : ℤ) ^ 2 ∣ (p : ℤ) + 1 := by exact_mod_cast hr2
    have hPd : (r : ℤ) ^ 2 ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
      rw [hP]; exact dvd_mul_of_dvd_right hr2z _
    have hGd : (r : ℤ) ^ 2 ∣ (c : ℤ) * (q : ℤ) ^ 3 - ((r : ℤ) + 1) := by rw [hG2]
    set Q : ℤ := (q : ℤ); set C : ℤ := (c : ℤ); set K : ℤ := (k : ℤ); set R : ℤ := (r : ℤ)
    have hid : (phi5Res0_m3 c k : ℤ) + R * (phi5Res1_m3 c k : ℤ) =
        (C ^ 4 * K ^ 2 - C ^ 4 * K * Q ^ 2 - C ^ 4 * K * Q + 2 * C ^ 4 * K - C ^ 4 * Q +
          C ^ 4 - C ^ 3 * K * Q * R - C ^ 3 * K * Q + 2 * C ^ 3 * K * R + 2 * C ^ 3 * K +
          C ^ 3 * Q ^ 2 * R + C ^ 3 * Q ^ 2 - C ^ 3 * Q * R - C ^ 3 * Q + C ^ 3 * R +
          C ^ 3 + 2 * C ^ 2 * Q ^ 2 * R + C ^ 2 * Q ^ 2 - 2 * C ^ 2 * Q * R - C ^ 2 * Q) *
            (Q ^ 4 + Q ^ 3 + Q ^ 2 + Q + (K + 1)) +
        (-C ^ 3 * K ^ 2 * Q - C ^ 3 * K ^ 2 + C ^ 3 * K * Q ^ 3 + 2 * C ^ 3 * K * Q ^ 2 +
          C ^ 3 * Q ^ 2 + C ^ 2 * K * Q ^ 2 * R + C ^ 2 * K * Q ^ 2 - C ^ 2 * K * Q * R -
          C ^ 2 * K * Q - C ^ 2 * Q ^ 3 * R - C ^ 2 * Q ^ 3 - C ^ 2 * Q * R - C ^ 2 * Q -
          C ^ 2 * R - C ^ 2 - 2 * C * Q ^ 3 * R - C * Q ^ 3 - 2 * C * R - C - 3 * R - 1) *
            (C * Q ^ 3 - (R + 1)) +
        R ^ 2 * (C ^ 2 * K * Q ^ 2 - C ^ 2 * K * Q - C ^ 2 * Q ^ 3 - C ^ 2 * Q -
          C ^ 2 - 2 * C * Q ^ 3 - 2 * C - 3) := by
      unfold phi5Res0_m3 phi5Res1_m3; dsimp only [Q, C, K, R]; push_cast; ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hPd _) (dvd_mul_of_dvd_right hGd _))
      (dvd_mul_right _ _)
  have hle : phi5Res1_m3 c k ≤ 16 * c ^ 3 * k ^ 2 := by
    unfold phi5Res1_m3
    have h31 : c ^ 3 * k ≤ c ^ 3 * k ^ 2 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 3) (by decide : 1 ≤ 2)
    have h30 : c ^ 3 ≤ c ^ 3 * k ^ 2 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 3) (Nat.zero_le 2)
    have h20 : c ^ 2 ≤ c ^ 3 * k ^ 2 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 3) (Nat.zero_le 2)
    have h10 : c ≤ c ^ 3 * k ^ 2 := by
      simpa only [pow_one, pow_zero, mul_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 1 ≤ 3) (Nat.zero_le 2)
    have h00 : 1 ≤ c ^ 3 * k ^ 2 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (Nat.zero_le 3) (Nat.zero_le 2)
    linarith
  exact ⟨hdvd, by unfold phi5Res1_m3; positivity, hle⟩

/-- **`Φ₅`-resultant `m = 4` (mod `r`)**: all-positive `ℕ` divisibility `r ∣ phi5Res0_m4 c k`
and explicit bound `phi5Res0_m4 c k ≤ 48 * c ^ 4 * k ^ 4`. -/
theorem phi5_resultant_mod_r_m4 {p q r k c : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ 4)
    (hr : r ∣ p + 1) :
    r ∣ phi5Res0_m4 c k ∧ 0 < phi5Res0_m4 c k ∧ phi5Res0_m4 c k ≤ 48 * c ^ 4 * k ^ 4 := by
  have hdvd : r ∣ phi5Res0_m4 c k := by
    suffices hZ : (r : ℤ) ∣ (phi5Res0_m4 c k : ℤ) by exact_mod_cast hZ
    obtain ⟨hP, hG, _⟩ := phi5_div_setup (m := 4) hk hc
    have hrz : (r : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr hr
    have hPd : (r : ℤ) ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
      rw [hP]; exact dvd_mul_of_dvd_right hrz _
    have hGd : (r : ℤ) ∣ (c : ℤ) * (q : ℤ) ^ 4 - 1 := by
      rw [hG]; exact dvd_mul_right _ _
    set Q : ℤ := (q : ℤ); set C : ℤ := (c : ℤ); set K : ℤ := (k : ℤ)
    have hid : (phi5Res0_m4 c k : ℤ) =
        (C ^ 4 * K ^ 3 - C ^ 4 * K ^ 2 * Q ^ 3 - C ^ 4 * K ^ 2 * Q ^ 2 - C ^ 4 * K ^ 2 * Q +
          3 * C ^ 4 * K ^ 2 - C ^ 4 * K * Q ^ 2 - 2 * C ^ 4 * K * Q + 3 * C ^ 4 * K -
          C ^ 4 * Q + C ^ 4 + 3 * C ^ 3 * K ^ 2 - 2 * C ^ 3 * K * Q ^ 3 - C ^ 3 * K * Q ^ 2 +
          3 * C ^ 3 * K - C ^ 3 * Q ^ 2 + C ^ 3 + 3 * C ^ 2 * K - C ^ 2 * Q ^ 3 +
          C ^ 2 + C) * (Q ^ 4 + Q ^ 3 + Q ^ 2 + Q + (K + 1)) +
        (-C ^ 3 * K ^ 3 + C ^ 3 * K ^ 2 * Q ^ 3 + 2 * C ^ 3 * K ^ 2 * Q ^ 2 +
          3 * C ^ 3 * K ^ 2 * Q + C ^ 3 * K * Q ^ 2 + 3 * C ^ 3 * K * Q + C ^ 3 * Q -
          3 * C ^ 2 * K ^ 2 + 2 * C ^ 2 * K * Q ^ 3 + 3 * C ^ 2 * K * Q ^ 2 +
          3 * C ^ 2 * K * Q + C ^ 2 * Q ^ 2 + C ^ 2 * Q - 3 * C * K + C * Q ^ 3 +
          C * Q ^ 2 + C * Q - 1) * (C * Q ^ 4 - 1) := by
      unfold phi5Res0_m4; dsimp only [Q, C, K]; push_cast; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hPd _) (dvd_mul_of_dvd_right hGd _)
  have hle : phi5Res0_m4 c k ≤ 48 * c ^ 4 * k ^ 4 := by
    unfold phi5Res0_m4
    have h43 : c ^ 4 * k ^ 3 ≤ c ^ 4 * k ^ 4 := monomial_le_h1phi5 hc1 hk1 (le_refl 4) (by decide)
    have h42 : c ^ 4 * k ^ 2 ≤ c ^ 4 * k ^ 4 := monomial_le_h1phi5 hc1 hk1 (le_refl 4) (by decide)
    have h41 : c ^ 4 * k ≤ c ^ 4 * k ^ 4 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 4) (by decide : 1 ≤ 4)
    have h40 : c ^ 4 ≤ c ^ 4 * k ^ 4 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 4) (Nat.zero_le 4)
    have h33 : c ^ 3 * k ^ 3 ≤ c ^ 4 * k ^ 4 := monomial_le_h1phi5 hc1 hk1 (by decide) (by decide)
    have h32 : c ^ 3 * k ^ 2 ≤ c ^ 4 * k ^ 4 := monomial_le_h1phi5 hc1 hk1 (by decide) (by decide)
    have h31 : c ^ 3 * k ≤ c ^ 4 * k ^ 4 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 3 ≤ 4) (by decide : 1 ≤ 4)
    have h30 : c ^ 3 ≤ c ^ 4 * k ^ 4 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 3 ≤ 4) (Nat.zero_le 4)
    have h22 : c ^ 2 * k ^ 2 ≤ c ^ 4 * k ^ 4 := monomial_le_h1phi5 hc1 hk1 (by decide) (by decide)
    have h21 : c ^ 2 * k ≤ c ^ 4 * k ^ 4 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 4) (by decide : 1 ≤ 4)
    have h20 : c ^ 2 ≤ c ^ 4 * k ^ 4 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 4) (Nat.zero_le 4)
    have h11 : c * k ≤ c ^ 4 * k ^ 4 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 1 ≤ 4) (by decide : 1 ≤ 4)
    have h10 : c ≤ c ^ 4 * k ^ 4 := by
      simpa only [pow_one, pow_zero, mul_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 1 ≤ 4) (Nat.zero_le 4)
    have h00 : 1 ≤ c ^ 4 * k ^ 4 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (Nat.zero_le 4) (Nat.zero_le 4)
    linarith
  exact ⟨hdvd, by unfold phi5Res0_m4; positivity, hle⟩

/-- **`Φ₅`-resultant `m = 4` (mod `r ^ 2`)**: all-positive `ℕ` divisibility
`r ^ 2 ∣ phi5Res0_m4 c k + r * phi5Res1_m4 c k` and explicit bound `phi5Res1_m4 c k ≤ 56 * c ^ 3 * k ^ 3`. -/
theorem phi5_resultant_mod_r_sq_m4 {p q r k c : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ 4)
    (hr2 : r ^ 2 ∣ p + 1) :
    r ^ 2 ∣ phi5Res0_m4 c k + r * phi5Res1_m4 c k ∧
    0 < phi5Res1_m4 c k ∧ phi5Res1_m4 c k ≤ 56 * c ^ 3 * k ^ 3 := by
  have hdvd : r ^ 2 ∣ phi5Res0_m4 c k + r * phi5Res1_m4 c k := by
    suffices hZ : ((r : ℤ) ^ 2) ∣ ((phi5Res0_m4 c k : ℤ) + (r : ℤ) * (phi5Res1_m4 c k : ℤ)) by
      exact_mod_cast hZ
    obtain ⟨hP, _, hG2⟩ := phi5_div_setup (m := 4) hk hc
    have hr2z : (r : ℤ) ^ 2 ∣ (p : ℤ) + 1 := by exact_mod_cast hr2
    have hPd : (r : ℤ) ^ 2 ∣ (q : ℤ) ^ 4 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
      rw [hP]; exact dvd_mul_of_dvd_right hr2z _
    have hGd : (r : ℤ) ^ 2 ∣ (c : ℤ) * (q : ℤ) ^ 4 - ((r : ℤ) + 1) := by rw [hG2]
    set Q : ℤ := (q : ℤ); set C : ℤ := (c : ℤ); set K : ℤ := (k : ℤ); set R : ℤ := (r : ℤ)
    have hid : (phi5Res0_m4 c k : ℤ) + R * (phi5Res1_m4 c k : ℤ) =
        (C ^ 4 * K ^ 3 - C ^ 4 * K ^ 2 * Q ^ 3 - C ^ 4 * K ^ 2 * Q ^ 2 - C ^ 4 * K ^ 2 * Q +
          3 * C ^ 4 * K ^ 2 - C ^ 4 * K * Q ^ 2 - 2 * C ^ 4 * K * Q + 3 * C ^ 4 * K -
          C ^ 4 * Q + C ^ 4 + 3 * C ^ 3 * K ^ 2 * R + 3 * C ^ 3 * K ^ 2 -
          2 * C ^ 3 * K * Q ^ 3 * R - 2 * C ^ 3 * K * Q ^ 3 - C ^ 3 * K * Q ^ 2 * R -
          C ^ 3 * K * Q ^ 2 + 3 * C ^ 3 * K * R + 3 * C ^ 3 * K - C ^ 3 * Q ^ 2 * R -
          C ^ 3 * Q ^ 2 + C ^ 3 * R + C ^ 3 + 6 * C ^ 2 * K * R + 3 * C ^ 2 * K -
          2 * C ^ 2 * Q ^ 3 * R - C ^ 2 * Q ^ 3 + 2 * C ^ 2 * R + C ^ 2 + 3 * C * R + C) *
            (Q ^ 4 + Q ^ 3 + Q ^ 2 + Q + (K + 1)) +
        (-C ^ 3 * K ^ 3 + C ^ 3 * K ^ 2 * Q ^ 3 + 2 * C ^ 3 * K ^ 2 * Q ^ 2 +
          3 * C ^ 3 * K ^ 2 * Q + C ^ 3 * K * Q ^ 2 + 3 * C ^ 3 * K * Q + C ^ 3 * Q -
          3 * C ^ 2 * K ^ 2 * R - 3 * C ^ 2 * K ^ 2 + 2 * C ^ 2 * K * Q ^ 3 * R +
          2 * C ^ 2 * K * Q ^ 3 + 3 * C ^ 2 * K * Q ^ 2 * R + 3 * C ^ 2 * K * Q ^ 2 +
          3 * C ^ 2 * K * Q * R + 3 * C ^ 2 * K * Q + C ^ 2 * Q ^ 2 * R + C ^ 2 * Q ^ 2 +
          C ^ 2 * Q * R + C ^ 2 * Q - 6 * C * K * R - 3 * C * K + 2 * C * Q ^ 3 * R +
          C * Q ^ 3 + 2 * C * Q ^ 2 * R + C * Q ^ 2 + 2 * C * Q * R + C * Q - 3 * R - 1) *
            (C * Q ^ 4 - (R + 1)) +
        R ^ 2 * (-3 * C ^ 2 * K ^ 2 + 2 * C ^ 2 * K * Q ^ 3 + 3 * C ^ 2 * K * Q ^ 2 +
          3 * C ^ 2 * K * Q + C ^ 2 * Q ^ 2 + C ^ 2 * Q - 6 * C * K + 2 * C * Q ^ 3 +
          2 * C * Q ^ 2 + 2 * C * Q - 3) := by
      unfold phi5Res0_m4 phi5Res1_m4; dsimp only [Q, C, K, R]; push_cast; ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hPd _) (dvd_mul_of_dvd_right hGd _))
      (dvd_mul_right _ _)
  have hle : phi5Res1_m4 c k ≤ 56 * c ^ 3 * k ^ 3 := by
    unfold phi5Res1_m4
    have h32 : c ^ 3 * k ^ 2 ≤ c ^ 3 * k ^ 3 := monomial_le_h1phi5 hc1 hk1 (le_refl 3) (by decide)
    have h31 : c ^ 3 * k ≤ c ^ 3 * k ^ 3 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 3) (by decide : 1 ≤ 3)
    have h30 : c ^ 3 ≤ c ^ 3 * k ^ 3 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (le_refl 3) (Nat.zero_le 3)
    have h22 : c ^ 2 * k ^ 2 ≤ c ^ 3 * k ^ 3 := monomial_le_h1phi5 hc1 hk1 (by decide) (by decide)
    have h21 : c ^ 2 * k ≤ c ^ 3 * k ^ 3 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 3) (by decide : 1 ≤ 3)
    have h20 : c ^ 2 ≤ c ^ 3 * k ^ 3 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 2 ≤ 3) (Nat.zero_le 3)
    have h11 : c * k ≤ c ^ 3 * k ^ 3 := by
      simpa only [pow_one] using monomial_le_h1phi5 hc1 hk1 (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)
    have h10 : c ≤ c ^ 3 * k ^ 3 := by
      simpa only [pow_one, pow_zero, mul_one] using
        monomial_le_h1phi5 hc1 hk1 (by decide : 1 ≤ 3) (Nat.zero_le 3)
    have h00 : 1 ≤ c ^ 3 * k ^ 3 := by
      simpa only [pow_zero, mul_one] using monomial_le_h1phi5 hc1 hk1 (Nat.zero_le 3) (Nat.zero_le 3)
    linarith
  exact ⟨hdvd, by unfold phi5Res1_m4; positivity, hle⟩

private theorem six_mul_phi5_lt_seven_mul_pow4 {q : ℕ} (hq7 : 7 ≤ q) :
    6 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) < 7 * q ^ 4 := by
  have h2 : 7 * q ≤ q ^ 2 := by nlinarith
  have h3 : 7 * q ^ 2 ≤ q ^ 3 := by nlinarith
  have h4 : 7 * q ^ 3 ≤ q ^ 4 := by nlinarith
  nlinarith

private theorem phi5_mod_r_of_le {p q r k c m S0 C_r : ℕ}
    (hq7 : 7 ≤ q) (hr3 : 3 ≤ r) (hm1 : 1 ≤ m)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ m)
    (hr_le : r ≤ S0 * c ^ 4 * k ^ m)
    (hcoef : S0 * 13 ^ 4 * 7 ^ m ≤ C_r * 9 ^ 4 * 6 ^ m) :
    p ^ m < C_r * r ^ 7 := by
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have h6kp : 6 * (k * p) < 7 * q ^ 4 := by rw [← hk]; exact six_mul_phi5_lt_seven_mul_pow4 hq7
  have h9cq : 9 * (c * q ^ m) ≤ 13 * r ^ 2 := by rw [← hc]; nlinarith only [hr3]
  have hpow_c := Nat.pow_le_pow_left h9cq 4
  have hpow_k : (6 * (k * p)) ^ m < (7 * q ^ 4) ^ m := Nat.pow_lt_pow_left h6kp (by omega)
  have hS0_pos : 0 < S0 := by
    by_contra h0
    have : S0 = 0 := by omega
    rw [this, zero_mul, zero_mul] at hr_le; omega
  have hmul : (9 ^ 4 * 6 ^ m * q ^ (4 * m) * r) * p ^ m <
      (9 ^ 4 * 6 ^ m * q ^ (4 * m) * r) * (C_r * r ^ 7) := by
    calc
      (9 ^ 4 * 6 ^ m * q ^ (4 * m) * r) * p ^ m
        = 9 ^ 4 * 6 ^ m * q ^ (4 * m) * p ^ m * r := by ring
      _ ≤ 9 ^ 4 * 6 ^ m * q ^ (4 * m) * p ^ m * (S0 * c ^ 4 * k ^ m) :=
          Nat.mul_le_mul_left _ hr_le
      _ = S0 * (9 * (c * q ^ m)) ^ 4 * (6 * (k * p)) ^ m := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm m 4]; ring
      _ ≤ S0 * (13 * r ^ 2) ^ 4 * (6 * (k * p)) ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left S0 hpow_c)
      _ < S0 * (13 * r ^ 2) ^ 4 * (7 * q ^ 4) ^ m :=
          Nat.mul_lt_mul_of_pos_left hpow_k (by positivity)
      _ = (S0 * 13 ^ 4 * 7 ^ m) * q ^ (4 * m) * r ^ 8 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ (C_r * 9 ^ 4 * 6 ^ m) * q ^ (4 * m) * r ^ 8 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
      _ = (9 ^ 4 * 6 ^ m * q ^ (4 * m) * r) * (C_r * r ^ 7) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem phi5_mod_r_sq_of_le {p q r k c m S0 S1 C_b0 C_b1 C_u : ℕ}
    (hq7 : 7 ≤ q) (hr3 : 3 ≤ r) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ m)
    (hr2_le : r ^ 2 ≤ S0 * c ^ 4 * k ^ m + r * (S1 * c ^ 3 * k ^ (m - 1)))
    (hcoef0 : 5 * S0 * 13 ^ 4 * 7 ^ m ≤ C_b0 * 9 ^ 4 * 6 ^ m)
    (hcoef1 : 5 * S1 * 13 ^ 3 * 7 ^ (m - 1) ≤ 4 * C_b1 * 9 ^ 3 * 6 ^ (m - 1))
    (hu0 : C_b0 ^ 3 ≤ C_u)
    (hu1 : 7 ^ (4 - m) * C_b1 ^ 4 ≤ 6 ^ (4 - m) * C_u) :
    (p ^ m < C_b0 * r ^ 6 ∨ q ^ (4 - m) * p ^ (m - 1) ≤ C_b1 * r ^ 5) ∧
    p ^ (3 * m) ≤ C_u * r ^ 20 := by
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have h6kp : 6 * (k * p) < 7 * q ^ 4 := by rw [← hk]; exact six_mul_phi5_lt_seven_mul_pow4 hq7
  have h6p : 6 * p < 7 * q ^ 4 := by
    have : p ≤ k * p := Nat.le_mul_of_pos_left p hk1
    omega
  have h9cq : 9 * (c * q ^ m) ≤ 13 * r ^ 2 := by rw [← hc]; nlinarith only [hr3]
  by_cases hbr : r * (S1 * c ^ 3 * k ^ (m - 1)) ≤ 4 * (S0 * c ^ 4 * k ^ m)
  · have hr2_b0 : r ^ 2 ≤ 5 * S0 * c ^ 4 * k ^ m := by linarith
    have hS0_pos : 0 < S0 := by
      by_contra h0; have : S0 = 0 := by omega
      rw [this, mul_zero, zero_mul, zero_mul] at hr2_b0; nlinarith
    have hpow_c := Nat.pow_le_pow_left h9cq 4
    have hpow_k : (6 * (k * p)) ^ m < (7 * q ^ 4) ^ m := Nat.pow_lt_pow_left h6kp (by omega)
    have hpm : p ^ m < C_b0 * r ^ 6 := by
      have hmul : (9 ^ 4 * 6 ^ m * q ^ (4 * m) * r ^ 2) * p ^ m <
          (9 ^ 4 * 6 ^ m * q ^ (4 * m) * r ^ 2) * (C_b0 * r ^ 6) := by
        calc
          (9 ^ 4 * 6 ^ m * q ^ (4 * m) * r ^ 2) * p ^ m
            = 9 ^ 4 * 6 ^ m * q ^ (4 * m) * p ^ m * r ^ 2 := by ring
          _ ≤ 9 ^ 4 * 6 ^ m * q ^ (4 * m) * p ^ m * (5 * S0 * c ^ 4 * k ^ m) :=
              Nat.mul_le_mul_left _ hr2_b0
          _ = 5 * S0 * (9 * (c * q ^ m)) ^ 4 * (6 * (k * p)) ^ m := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm m 4]; ring
          _ ≤ 5 * S0 * (13 * r ^ 2) ^ 4 * (6 * (k * p)) ^ m :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (5 * S0) hpow_c)
          _ < 5 * S0 * (13 * r ^ 2) ^ 4 * (7 * q ^ 4) ^ m :=
              Nat.mul_lt_mul_of_pos_left hpow_k (by positivity)
          _ = (5 * S0 * 13 ^ 4 * 7 ^ m) * q ^ (4 * m) * r ^ 8 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
          _ ≤ (C_b0 * 9 ^ 4 * 6 ^ m) * q ^ (4 * m) * r ^ 8 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef0)
          _ = (9 ^ 4 * 6 ^ m * q ^ (4 * m) * r ^ 2) * (C_b0 * r ^ 6) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hunif : p ^ (3 * m) ≤ C_u * r ^ 20 := by
      have hcube : (p ^ m) ^ 3 ≤ (C_b0 * r ^ 6) ^ 3 := Nat.pow_le_pow_left hpm.le 3
      have hr18 : r ^ 18 ≤ r ^ 20 := Nat.pow_le_pow_right hr_pos (by decide)
      calc
        p ^ (3 * m) = (p ^ m) ^ 3 := by rw [← pow_mul, mul_comm m 3]
        _ ≤ (C_b0 * r ^ 6) ^ 3 := hcube
        _ = C_b0 ^ 3 * r ^ 18 := by ring
        _ ≤ C_u * r ^ 20 := Nat.mul_le_mul hu0 hr18
    exact ⟨Or.inl hpm, hunif⟩
  · have h4r : 4 * r ≤ 5 * S1 * c ^ 3 * k ^ (m - 1) := by
      have h1 : 4 * r ^ 2 ≤ 5 * r * (S1 * c ^ 3 * k ^ (m - 1)) := by linarith
      have h2 : r * (4 * r) ≤ r * (5 * S1 * c ^ 3 * k ^ (m - 1)) := by linarith
      exact Nat.le_of_mul_le_mul_left h2 hr_pos
    have hpow_c := Nat.pow_le_pow_left h9cq 3
    have hpow_k : (6 * (k * p)) ^ (m - 1) ≤ (7 * q ^ 4) ^ (m - 1) :=
      Nat.pow_le_pow_left h6kp.le (m - 1)
    have hq_exp : 4 * (m - 1) + (4 - m) = 3 * m := by omega
    have hbr1 : q ^ (4 - m) * p ^ (m - 1) ≤ C_b1 * r ^ 5 := by
      have hmul : (4 * 9 ^ 3 * 6 ^ (m - 1) * q ^ (3 * m) * r) * (q ^ (4 - m) * p ^ (m - 1)) ≤
          (4 * 9 ^ 3 * 6 ^ (m - 1) * q ^ (3 * m) * r) * (C_b1 * r ^ 5) := by
        calc
          (4 * 9 ^ 3 * 6 ^ (m - 1) * q ^ (3 * m) * r) * (q ^ (4 - m) * p ^ (m - 1))
            = 9 ^ 3 * 6 ^ (m - 1) * q ^ (3 * m) * q ^ (4 - m) * p ^ (m - 1) * (4 * r) := by ring
          _ ≤ 9 ^ 3 * 6 ^ (m - 1) * q ^ (3 * m) * q ^ (4 - m) * p ^ (m - 1) *
                (5 * S1 * c ^ 3 * k ^ (m - 1)) := Nat.mul_le_mul_left _ h4r
          _ = 5 * S1 * (9 * (c * q ^ m)) ^ 3 * (6 * (k * p)) ^ (m - 1) * q ^ (4 - m) := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm m 3]; ring
          _ ≤ 5 * S1 * (13 * r ^ 2) ^ 3 * (7 * q ^ 4) ^ (m - 1) * q ^ (4 - m) :=
              Nat.mul_le_mul_right _
                (Nat.mul_le_mul (Nat.mul_le_mul_left (5 * S1) hpow_c) hpow_k)
          _ = (5 * S1 * 13 ^ 3 * 7 ^ (m - 1)) * (q ^ (4 * (m - 1)) * q ^ (4 - m)) * r ^ 6 := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring
          _ = (5 * S1 * 13 ^ 3 * 7 ^ (m - 1)) * q ^ (3 * m) * r ^ 6 := by
              rw [← pow_add, hq_exp]
          _ ≤ (4 * C_b1 * 9 ^ 3 * 6 ^ (m - 1)) * q ^ (3 * m) * r ^ 6 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef1)
          _ = (4 * 9 ^ 3 * 6 ^ (m - 1) * q ^ (3 * m) * r) * (C_b1 * r ^ 5) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hunif : p ^ (3 * m) ≤ C_u * r ^ 20 := by
      have hpow4 := Nat.pow_le_pow_left hbr1 4
      have h6p_pow : (6 * p) ^ (4 - m) ≤ (7 * q ^ 4) ^ (4 - m) :=
        Nat.pow_le_pow_left h6p.le (4 - m)
      have hp_exp : (4 - m) + 4 * (m - 1) = 3 * m := by omega
      have hmul : (6 ^ (4 - m) * q ^ (4 * (4 - m))) * p ^ (3 * m) ≤
          (6 ^ (4 - m) * q ^ (4 * (4 - m))) * (C_u * r ^ 20) := by
        calc
          (6 ^ (4 - m) * q ^ (4 * (4 - m))) * p ^ (3 * m)
            = (6 * p) ^ (4 - m) * (q ^ (4 - m) * p ^ (m - 1)) ^ 4 := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (4 - m) 4,
                  mul_comm (m - 1) 4]
                rw [show p ^ (3 * m) = p ^ (4 - m) * p ^ (4 * (m - 1)) by rw [← pow_add, hp_exp]]
                ring
          _ ≤ (7 * q ^ 4) ^ (4 - m) * (C_b1 * r ^ 5) ^ 4 := Nat.mul_le_mul h6p_pow hpow4
          _ = (7 ^ (4 - m) * C_b1 ^ 4) * q ^ (4 * (4 - m)) * r ^ 20 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
          _ ≤ (6 ^ (4 - m) * C_u) * q ^ (4 * (4 - m)) * r ^ 20 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu1)
          _ = (6 ^ (4 - m) * q ^ (4 * (4 - m))) * (C_u * r ^ 20) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    exact ⟨Or.inr hbr1, hunif⟩

/-- **Unified `Φ₅`-resultant bound mod `r` (`m ∈ {1, 2, 3, 4}`)**:
for every `1 ≤ m ≤ 4`, `7 ≤ q`, `3 ≤ r`, `1 ≤ k`, `1 ≤ c`,
`q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p`, `r ^ 2 + r + 1 = c * q ^ m`, and `r ∣ p + 1`,
we have `p ^ m < 31 ^ m * r ^ 7`. -/
theorem phi5_resultant_bound_mod_r {p q r k c m : ℕ}
    (hq7 : 7 ≤ q) (hr3 : 3 ≤ r) (hk1 : 1 ≤ k) (hc1 : 1 ≤ c) (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ m)
    (hr : r ∣ p + 1) :
    p ^ m < 31 ^ m * r ^ 7 := by
  interval_cases m
  · obtain ⟨hdvd, hpos, hle⟩ := phi5_resultant_mod_r_m1 hc1 hk1 hk (by simpa only [pow_one] using hc) hr
    have hle' : r ≤ 6 * c ^ 4 * k ^ 1 := by
      simpa only [pow_one] using le_trans (Nat.le_of_dvd hpos hdvd) hle
    exact phi5_mod_r_of_le hq7 hr3 (by decide) hk hc hle' (by norm_num)
  · obtain ⟨hdvd, hpos, hle⟩ := phi5_resultant_mod_r_m2 hc1 hk1 hk hc hr
    exact phi5_mod_r_of_le hq7 hr3 (by decide) hk hc (le_trans (Nat.le_of_dvd hpos hdvd) hle) (by norm_num)
  · obtain ⟨hdvd, hpos, hle⟩ := phi5_resultant_mod_r_m3 hc1 hk1 hk hc hr
    exact phi5_mod_r_of_le hq7 hr3 (by decide) hk hc (le_trans (Nat.le_of_dvd hpos hdvd) hle) (by norm_num)
  · obtain ⟨hdvd, hpos, hle⟩ := phi5_resultant_mod_r_m4 hc1 hk1 hk hc hr
    exact phi5_mod_r_of_le hq7 hr3 (by decide) hk hc (le_trans (Nat.le_of_dvd hpos hdvd) hle) (by norm_num)

/-- **Unified `Φ₅`-resultant bound mod `r ^ 2` (`m ∈ {1, 2, 3, 4}`)**:
for every `1 ≤ m ≤ 4`, `7 ≤ q`, `3 ≤ r`, `1 ≤ k`, `1 ≤ c`,
`q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p`, `r ^ 2 + r + 1 = c * q ^ m`, and `r ^ 2 ∣ p + 1`,
combining both mod-`r ^ 2` branches yields `p ^ (3 * m) ≤ 4000000 ^ m * r ^ 20`. -/
theorem phi5_resultant_bound_mod_r_sq_unified {p q r k c m : ℕ}
    (hq7 : 7 ≤ q) (hr3 : 3 ≤ r) (hk1 : 1 ≤ k) (hc1 : 1 ≤ c) (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (hk : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = k * p) (hc : r ^ 2 + r + 1 = c * q ^ m)
    (hr2 : r ^ 2 ∣ p + 1) :
    p ^ (3 * m) ≤ 4000000 ^ m * r ^ 20 := by
  have hr_pos : 0 < r := by omega
  interval_cases m
  · have hc' : r ^ 2 + r + 1 = c * q := by simpa only [pow_one] using hc
    have hR0 := (phi5_resultant_mod_r_m1 hc1 hk1 hk hc' (dvd_trans (dvd_pow_self r (by decide)) hr2)).2.2
    obtain ⟨hdvd, hpos1, hR1⟩ := phi5_resultant_mod_r_sq_m1 hc1 hk1 hk hc' hr2
    have hsum_pos : 0 < phi5Res0_m1 c k + r * phi5Res1_m1 c k := by positivity
    have hr2_le : r ^ 2 ≤ 6 * c ^ 4 * k ^ 1 + r * (10 * c ^ 3 * k ^ 0) := by
      have h := Nat.le_of_dvd hsum_pos hdvd
      have hmul := Nat.mul_le_mul_left r hR1
      simpa only [pow_one, pow_zero, mul_one] using le_trans h (Nat.add_le_add hR0 hmul)
    exact (phi5_mod_r_sq_of_le (C_b0 := 153) (C_b1 := 38) (C_u := 4000000 ^ 1)
      hq7 hr3 hk1 (by decide) (by decide) hk hc hr2_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · have hR0 := (phi5_resultant_mod_r_m2 hc1 hk1 hk hc (dvd_trans (dvd_pow_self r (by decide)) hr2)).2.2
    obtain ⟨hdvd, hpos1, hR1⟩ := phi5_resultant_mod_r_sq_m2 hc1 hk1 hk hc hr2
    have hsum_pos : 0 < phi5Res0_m2 c k + r * phi5Res1_m2 c k := by positivity
    have hr2_le : r ^ 2 ≤ 12 * c ^ 4 * k ^ 2 + r * (16 * c ^ 3 * k ^ 1) := by
      have h := Nat.le_of_dvd hsum_pos hdvd
      have hmul := Nat.mul_le_mul_left r hR1
      simpa only [pow_one] using le_trans h (Nat.add_le_add hR0 hmul)
    exact (phi5_mod_r_sq_of_le (C_b0 := 356) (C_b1 := 71) (C_u := 4000000 ^ 2)
      hq7 hr3 hk1 (by decide) (by decide) hk hc hr2_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · have hR0 := (phi5_resultant_mod_r_m3 hc1 hk1 hk hc (dvd_trans (dvd_pow_self r (by decide)) hr2)).2.2
    obtain ⟨hdvd, hpos1, hR1⟩ := phi5_resultant_mod_r_sq_m3 hc1 hk1 hk hc hr2
    have hsum_pos : 0 < phi5Res0_m3 c k + r * phi5Res1_m3 c k := by positivity
    have hr2_le : r ^ 2 ≤ 18 * c ^ 4 * k ^ 3 + r * (16 * c ^ 3 * k ^ 2) :=
      le_trans (Nat.le_of_dvd hsum_pos hdvd) (Nat.add_le_add hR0 (Nat.mul_le_mul_left r hR1))
    exact (phi5_mod_r_sq_of_le (C_b0 := 623) (C_b1 := 83) (C_u := 4000000 ^ 3)
      hq7 hr3 hk1 (by decide) (by decide) hk hc hr2_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · have hR0 := (phi5_resultant_mod_r_m4 hc1 hk1 hk hc (dvd_trans (dvd_pow_self r (by decide)) hr2)).2.2
    obtain ⟨hdvd, hpos1, hR1⟩ := phi5_resultant_mod_r_sq_m4 hc1 hk1 hk hc hr2
    have hsum_pos : 0 < phi5Res0_m4 c k + r * phi5Res1_m4 c k := by positivity
    have hr2_le : r ^ 2 ≤ 48 * c ^ 4 * k ^ 4 + r * (56 * c ^ 3 * k ^ 3) :=
      le_trans (Nat.le_of_dvd hsum_pos hdvd) (Nat.add_le_add hR0 (Nat.mul_le_mul_left r hR1))
    exact (phi5_mod_r_sq_of_le (C_b0 := 1936) (C_b1 := 335) (C_u := 4000000 ^ 4)
      hq7 hr3 hk1 (by decide) (by decide) hk hc hr2_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

/-! ### Block 2 — Shared Helpers, `q = 3` Exclusion, `f_q ≥ 2` Tier C, & `f_q ≥ 1` (`11/20`) -/

private theorem exists_params_of_alpha_one_phi5 {n p m : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn_eq : n = p * m ^ 2) :
    ∃ P : OddPerfectParams n, P.p = p ∧ P.α = 1 ∧ P.m = m := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : m ≠ 0 := by
    intro hm
    rw [hm, zero_pow (by decide), mul_zero] at hn_eq
    exact hn0 hn_eq
  have hPm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hfact_n : ∀ r : ℕ, n.factorization r = p.factorization r + 2 * m.factorization r := by
    intro r
    rw [hn_eq, Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hm0), Nat.factorization_pow]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hfact_Pp : n.factorization P.p = P.α := by
    have hPα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
    have hPm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hPm_pos.ne'
    have h1 : n.factorization = (P.p ^ P.α * P.m ^ 2).factorization :=
      congrArg Nat.factorization P.hn_eq
    rw [h1, Nat.factorization_mul hPα0 hPm20, Nat.factorization_pow, Nat.factorization_pow]
    simp only [add_apply, smul_apply, smul_eq_mul, P.hp_prime.factorization_self, mul_one]
    have hndvd : ¬ (P.p ∣ P.m) := P.hp_prime.coprime_iff_not_dvd.mp P.hcop
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero, add_zero]
  have hPp_eq : P.p = p := by
    by_contra hne
    have hpf0 : p.factorization P.p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hne ((Nat.prime_dvd_prime_iff_eq P.hp_prime hp).mp h)
    have h1 := hfact_n P.p
    rw [hfact_Pp, hpf0, zero_add] at h1
    have := P.hα4
    omega
  have hPα_eq : P.α = 1 := by
    have h1 := hfact_n p
    rw [← hPp_eq, hfact_Pp, hPp_eq, hp.factorization_self] at h1
    have hndvd : ¬ (p ∣ m) := hp.coprime_iff_not_dvd.mp hcop
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero, add_zero] at h1
    exact h1
  have hPm_eq : P.m = m := by
    have hmul : p * P.m ^ 2 = p * m ^ 2 := by
      calc
        p * P.m ^ 2 = P.p ^ P.α * P.m ^ 2 := by rw [hPp_eq, hPα_eq, pow_one]
        _ = n := P.hn_eq.symm
        _ = p * m ^ 2 := hn_eq
    have hsq : P.m ^ 2 = m ^ 2 := Nat.mul_left_cancel hp.pos hmul
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  exact ⟨P, hPp_eq, hPα_eq, hPm_eq⟩

private theorem odd_of_dvd_odd_phi5 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_one_prime_sq_phi5 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_one_prime_four_phi5 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_prime_pow_pos_phi5 {q : ℕ} (hq : q.Prime) (t : ℕ) : 0 < σ 1 (q ^ t) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩

private theorem two_mul_sigma_lt_three_mul_phi5 {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (t : ℕ) :
    2 * σ 1 (q ^ t) < 3 * q ^ t := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq t
  have hpred : (q - 1) * σ 1 (q ^ t) < q * q ^ t := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * q ≤ 3 * (q - 1) := by omega
  have hmul : (q - 1) * (2 * σ 1 (q ^ t)) < (q - 1) * (3 * q ^ t) := by
    calc
      (q - 1) * (2 * σ 1 (q ^ t)) = 2 * ((q - 1) * σ 1 (q ^ t)) := by ring
      _ < 2 * (q * q ^ t) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * q) * q ^ t := by ring
      _ ≤ (3 * (q - 1)) * q ^ t := Nat.mul_le_mul_right _ hle
      _ = (q - 1) * (3 * q ^ t) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem alpha_one_eqs_phi5 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index ∧
    2 * n = P.p * (P.p + 1) * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]; dsimp only [OddPerfectParams.index]; ring
  have h2n : 2 * n = P.p * (P.p + 1) * P.index := by
    calc
      2 * n = 2 * (P.p * P.m ^ 2) := congrArg (2 * ·) hn1
      _ = P.p * (2 * (P.s * P.v ^ 2)) * P.index := by rw [hm2]; ring
      _ = P.p * (P.p + 1) * P.index := by rw [← hp1]
  exact ⟨hn1, hp1, hm2, hσm, h2n⟩

private theorem brauer_three_mul_q_rad_le_phi5 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he2 : P.m.factorization q = 2) :
    3 * q * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set K : ℕ := P.m / radical P.m
  have hm_eq : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hm_eq; omega
    · exact hp
  have hrad_fact : ∀ r : ℕ, (radical P.m).factorization r = if r ∈ P.m.primeFactors then 1 else 0 := by
    intro r
    unfold radical
    rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
    have hsum : ∑ s ∈ P.m.primeFactors, s.factorization r =
        ∑ s ∈ P.m.primeFactors, if r = s then 1 else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hfact : ∀ r ∈ P.m.primeFactors, P.m.factorization r = K.factorization r + 1 := by
    intro r hr
    rw [← hm_eq, Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply, hrad_fact r]
    simp only [hr, ↓reduceIte]
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hK_dvd_n : K ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have hq_dvd_K : q ∣ K := by
    have : q ^ 1 ∣ K :=
      (hq_prime.pow_dvd_iff_le_factorization hK_pos.ne').mpr (by have := hfact q hq_mem; omega)
    simpa only [pow_one] using this
  obtain ⟨t, ht⟩ := hq_dvd_K
  have ht_odd : Odd t := odd_of_dvd_odd_phi5 hodd (dvd_trans ⟨q, by rw [ht, mul_comm]⟩ hK_dvd_n)
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
  have ht_ne1 : t ≠ 1 := fun h1 ↦ by
    have hK_eq_q : K = q := by rw [ht, h1, mul_one]
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := fun r hr hrq ↦ by
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hKr : K.factorization r = 0 := by
        rw [hK_eq_q, Nat.factorization_eq_zero_iff]
        right; left; intro hdvd; exact hrq ((Nat.prime_dvd_prime_iff_eq hr_p hq_prime).mp hdvd)
      rw [hfact r hr, hKr, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hq_mem he2 hrest
  have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3q : 3 * q ≤ K := by rw [ht, mul_comm q t]; exact Nat.mul_le_mul_right q ht_ge3
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  calc
    3 * q * radical n = P.p * ((3 * q) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (K * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q)
    _ = P.p * P.m := by rw [hm_eq]

private theorem brauer_nine_mul_q_sq_rad_sq_le_phi5 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he2 : P.m.factorization q = 2) :
    9 * q ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
  have h3q := brauer_three_mul_q_rad_le_phi5 hodd hperf P hq_mem he2
  have hn1 := (alpha_one_eqs_phi5 P hα1).1
  have hsq : (3 * q * radical n) ^ 2 ≤ (P.p * P.m) ^ 2 := Nat.pow_le_pow_left h3q 2
  have hmul : P.p * (9 * q ^ 2 * (radical n) ^ 2) ≤ P.p * (P.p * n) := by
    calc
      P.p * (9 * q ^ 2 * (radical n) ^ 2) = P.p * (3 * q * radical n) ^ 2 := by ring
      _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
      _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
      _ = P.p * (P.p * n) := by rw [← hn1]
  exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos

/-- **Clean `q = 3` exclusion in `H1 (e = 2)`**:
`σ 1 (3 ^ 4) = 121 = 11 ^ 2` has no prime factor `p ≡ 1 [MOD 4]`. -/
theorem no_odd_perfect_H1_e2_q_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hdvd : p ∣ σ 1 (3 ^ 4)) : False := by
  have h121 : σ 1 (3 ^ 4) = 11 ^ 2 := by
    rw [sigma_one_prime_four_phi5 (by norm_num)]; norm_num
  rw [h121] at hdvd
  have hp11 : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hdvd)
  omega

/-- **Impossibility of `f_q ≥ 3` (`q ^ 3 ∣ (p + 1) / 2`) in `H1 (e = 2)`**:
`q ^ 3 ∣ h` forces both `k ≥ q ^ 3 - q ^ 2 - q - 1` and `p ≥ 2 * q ^ 3 - 1`, contradicting
`k * p = q ^ 4 + q ^ 3 + q ^ 2 + q + 1`. -/
theorem no_odd_perfect_H1_e2_fq_ge_three {p q h : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp1 : p + 1 = 2 * h) (hdvd : p ∣ σ 1 (q ^ 4)) (hq3_h : q ^ 3 ∣ h) : False := by
  set k : ℕ := σ 1 (q ^ 4) / p
  have hk_eq : k * p = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [← sigma_one_prime_four_phi5 hq]; exact Nat.div_mul_cancel hdvd
  have hh_pos : 0 < h := by
    by_contra h0; have : h = 0 := by omega
    rw [this] at hp1; omega
  have h2q3_le : 2 * q ^ 3 ≤ p + 1 := by
    have := Nat.le_of_dvd hh_pos hq3_h; omega
  have hq3_dvd_sum : q ^ 3 ∣ q ^ 2 + q + 1 + k := by
    have h1 : q ^ 3 ∣ k * (p + 1) := dvd_mul_of_dvd_right (hp1.symm ▸ dvd_mul_of_dvd_right hq3_h 2) k
    have h2 : k * (p + 1) = q ^ 3 * (q + 1) + (q ^ 2 + q + 1 + k) := by linarith only [hk_eq]
    rw [h2] at h1
    exact (Nat.dvd_add_right (dvd_mul_right (q ^ 3) (q + 1))).mp h1
  have hq3_le : q ^ 3 ≤ q ^ 2 + q + 1 + k := Nat.le_of_dvd (by positivity) hq3_dvd_sum
  have hk_ge_q2 : q ^ 2 ≤ k := by
    have hq_sq : 3 * q ≤ q ^ 2 := by nlinarith only [hq3]
    have hq_cb : 3 * q ^ 2 ≤ q ^ 3 := by nlinarith only [hq3, hq_sq]
    nlinarith only [hq3_le, hq_sq, hq_cb, hq3]
  have hp_ge_q3 : q ^ 3 ≤ p := by
    have : 1 ≤ q ^ 3 := pow_pos hq.pos 3
    omega
  have hprod_ge : q ^ 5 ≤ k * p := by
    calc
      q ^ 5 = q ^ 2 * q ^ 3 := by ring
      _ ≤ k * p := Nat.mul_le_mul hk_ge_q2 hp_ge_q3
  have hphi_lt : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 < q ^ 5 := by
    have h2 : 3 * q ≤ q ^ 2 := by nlinarith only [hq3]
    have h3 : 3 * q ^ 2 ≤ q ^ 3 := by nlinarith only [hq3, h2]
    have h4 : 3 * q ^ 3 ≤ q ^ 4 := by nlinarith only [hq3, h3]
    have h5 : 3 * q ^ 4 ≤ q ^ 5 := by nlinarith only [hq3, h4]
    nlinarith only [h2, h3, h4, h5, hq3]
  omega

/-- **Exact Tier C for `f_q = 2` (`q ^ 2 ∣ h`) in `H1 (e = 2)`**:
`k ≥ q ^ 2 - q - 1` and `q ≥ 5` force `p < 2 * q ^ 2`, which combines with Brauer
`9 * q ^ 2 * (radical n) ^ 2 ≤ p * n` to give `9 * (radical n) ^ 2 < 2 * n`
(hence both `(radical n) ^ 2 < n` and `(radical n) ^ 2 < 2 * n`). -/
theorem odd_perfect_H1_e2_fq_eq_two_tier_C {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he2 : P.m.factorization q = 2) (hp_dvd : P.p ∣ σ 1 (q ^ 4))
    (hq2_h : q ^ 2 ∣ P.s * P.v ^ 2) :
    9 * (radical n) ^ 2 < 2 * n ∧ (radical n) ^ 2 < n ∧ (radical n) ^ 2 < 2 * n := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) _
  have hq_odd : Odd q := odd_of_dvd_odd_phi5 hodd hq_dvd_n
  have hq_ne3 : q ≠ 3 := fun h3 ↦
    no_odd_perfect_H1_e2_q_eq_three P.hp_prime P.hp4 (h3 ▸ hp_dvd)
  have hq5 : 5 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp1 := (alpha_one_eqs_phi5 P hα1).2.1
  set k : ℕ := σ 1 (q ^ 4) / P.p
  have hk_eq : k * P.p = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [← sigma_one_prime_four_phi5 hq_prime]; exact Nat.div_mul_cancel hp_dvd
  have hq2_dvd_sum : q ^ 2 ∣ q + 1 + k := by
    have h1 : q ^ 2 ∣ k * (P.p + 1) :=
      dvd_mul_of_dvd_right (hp1.symm ▸ dvd_mul_of_dvd_right hq2_h 2) k
    have h2 : k * (P.p + 1) = q ^ 2 * (q ^ 2 + q + 1) + (q + 1 + k) := by linarith only [hk_eq]
    rw [h2] at h1
    exact (Nat.dvd_add_right (dvd_mul_right (q ^ 2) (q ^ 2 + q + 1))).mp h1
  have hq2_le : q ^ 2 ≤ q + 1 + k := Nat.le_of_dvd (by positivity) hq2_dvd_sum
  have hp_lt_2q2 : P.p < 2 * q ^ 2 := by
    by_contra hge
    have hp_ge : 2 * q ^ 2 ≤ P.p := Nat.le_of_not_lt hge
    have hq_sq : 5 * q ≤ q ^ 2 := by nlinarith only [hq5]
    have hq_cb : 5 * q ^ 2 ≤ q ^ 3 := by nlinarith only [hq5, hq_sq]
    have hq_4 : 5 * q ^ 3 ≤ q ^ 4 := by nlinarith only [hq5, hq_cb]
    have h1 : q ^ 2 * (2 * q ^ 2) ≤ (q + 1 + k) * (2 * q ^ 2) := Nat.mul_le_mul_right _ hq2_le
    have h2 : k * (2 * q ^ 2) ≤ k * P.p := Nat.mul_le_mul_left k hp_ge
    nlinarith only [h1, h2, hk_eq, hq5, hq_sq, hq_cb, hq_4]
  have h9 := brauer_nine_mul_q_sq_rad_sq_le_phi5 hodd hperf P hα1 hq_mem he2
  have h9lt : 9 * (radical n) ^ 2 < 2 * n := by
    have hmul : q ^ 2 * (9 * (radical n) ^ 2) < q ^ 2 * (2 * n) := by
      calc
        q ^ 2 * (9 * (radical n) ^ 2) = 9 * q ^ 2 * (radical n) ^ 2 := by ring
        _ ≤ P.p * n := h9
        _ < (2 * q ^ 2) * n := Nat.mul_lt_mul_of_pos_right hp_lt_2q2 hperf.2
        _ = q ^ 2 * (2 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨h9lt, by omega, by omega⟩

/-- **Unconditional `11/20` (`(radical n) ^ 20 < n ^ 11`, constant `1`!) for `e = 2, f_q = 1`**:
From `4 * p < 3 * q ^ 3`, `p * q ^ 7 < 2 * n`, and Brauer `1296 * (radical n) ^ 6 < p * n ^ 3`. -/
theorem odd_perfect_H1_e2_fq_eq_one_radical_pow_20_lt_pow_11 {n q : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he2 : P.m.factorization q = 2)
    (hp_dvd : P.p ∣ σ 1 (q ^ 4)) (hf1 : (P.s * P.v ^ 2).factorization q = 1) :
    (radical n) ^ 20 < n ^ 11 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) _
  have hq_odd : Odd q := odd_of_dvd_odd_phi5 hodd hq_dvd_n
  have hq_ne3 : q ≠ 3 := fun h3 ↦
    no_odd_perfect_H1_e2_q_eq_three P.hp_prime P.hp4 (h3 ▸ hp_dvd)
  have hq5 : 5 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  obtain ⟨hn1, hp1, hm2, hσm, h2n⟩ := alpha_one_eqs_phi5 P hα1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_dvd_h : q ∣ P.s * P.v ^ 2 :=
    (hq_prime.dvd_iff_one_le_factorization hh_pos.ne').mpr (by omega)
  set k : ℕ := σ 1 (q ^ 4) / P.p
  have hk_eq : k * P.p = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [← sigma_one_prime_four_phi5 hq_prime]; exact Nat.div_mul_cancel hp_dvd
  have hk_odd : Odd k := by
    have hσ_odd : Odd (σ 1 (q ^ 4)) := by
      rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_prime hq_odd]
      exact Nat.not_odd_iff_even.mpr (by decide)
    rw [sigma_one_prime_four_phi5 hq_prime] at hσ_odd
    exact odd_of_dvd_odd_phi5 hσ_odd ⟨P.p, hk_eq.symm⟩
  have hq_dvd_k1 : q ∣ k + 1 := by
    have h1 : q ∣ k * (P.p + 1) :=
      dvd_mul_of_dvd_right (hp1.symm ▸ dvd_mul_of_dvd_right hq_dvd_h 2) k
    have h2 : k * (P.p + 1) = q * (q ^ 3 + q ^ 2 + q + 1) + (k + 1) := by linarith only [hk_eq]
    rw [h2] at h1
    exact (Nat.dvd_add_right (dvd_mul_right q _)).mp h1
  have h2_dvd_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le_k1 : 2 * q ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k) (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1)
  have h4p_lt : 4 * P.p < 3 * q ^ 3 := by
    have hq_sq : 5 * q ≤ q ^ 2 := by nlinarith only [hq5]
    have hq_cb : 5 * q ^ 2 ≤ q ^ 3 := by nlinarith only [hq5, hq_sq]
    have hq_4 : 5 * q ^ 3 ≤ q ^ 4 := by nlinarith only [hq5, hq_cb]
    have hmul : (2 * q - 1) * (4 * P.p) < (2 * q - 1) * (3 * q ^ 3) := by
      calc
        (2 * q - 1) * (4 * P.p) ≤ k * (4 * P.p) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * (k * P.p) := by ring
        _ = 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by rw [hk_eq]
        _ < (2 * q - 1) * (3 * q ^ 3) := by
            zify [show 1 ≤ 2 * q by omega]
            nlinarith only [hq5, hq_sq, hq_cb, hq_4]
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- `q ^ 3 ∣ P.index / k` yields `P.p * q ^ 7 < 2 * n`
  have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hidx_fact : P.index.factorization q = 3 := by
    have h1 : (P.m ^ 2).factorization q =
        (P.s * P.v ^ 2).factorization q + P.index.factorization q := by
      rw [hm2, Nat.factorization_mul hh_pos.ne' hidx_pos.ne', add_apply]
    have h2 : (P.m ^ 2).factorization q = 4 := by
      rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, he2]
    omega
  have hq3_dvd_idx : q ^ 3 ∣ P.index :=
    (hq_prime.pow_dvd_iff_le_factorization hidx_pos.ne').mpr (by omega)
  have hk_dvd_idx : k ∣ P.index := by
    have hσq_dvd : σ 1 (q ^ 4) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
        Nat.primeFactors_pow P.m (by decide)]
      have hmem := Finset.dvd_prod_of_mem (fun r ↦ σ 1 (r ^ (P.m ^ 2).factorization r)) hq_mem
      have hfq : (P.m ^ 2).factorization q = 4 := by
        rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, he2]
      rwa [hfq] at hmem
    rw [hσm, sigma_one_prime_four_phi5 hq_prime, ← hk_eq, mul_comm k P.p] at hσq_dvd
    exact (mul_dvd_mul_iff_left P.hp_prime.ne_zero).mp hσq_dvd
  have hcop_qk : Nat.Coprime (q ^ 3) k := by
    have hcop_qσ := coprime_prime_sigma_one_prime_pow hq_prime 4
    rw [sigma_one_prime_four_phi5 hq_prime, ← hk_eq] at hcop_qσ
    exact (hcop_qσ.coprime_dvd_right (dvd_mul_right k P.p)).pow_left 3
  have hq3k_le_idx : q ^ 3 * k ≤ P.index :=
    Nat.le_of_dvd hidx_pos (hcop_qk.mul_dvd_of_dvd_of_dvd hq3_dvd_idx hk_dvd_idx)
  have hpq7_lt : P.p * q ^ 7 < 2 * n := by
    have hq4_lt_kp : q ^ 4 < k * P.p := by omega
    calc
      P.p * q ^ 7 = P.p * q ^ 4 * q ^ 3 := by ring
      _ < P.p * (k * P.p) * q ^ 3 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq4_lt_kp P.hp_prime.pos)
            (pow_pos hq_prime.pos 3)
      _ = P.p * P.p * (q ^ 3 * k) := by ring
      _ < P.p * (P.p + 1) * (q ^ 3 * k) :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) P.hp_prime.pos)
            (Nat.mul_pos (pow_pos hq_prime.pos 3) (by omega))
      _ ≤ P.p * (P.p + 1) * P.index := Nat.mul_le_mul_left _ hq3k_le_idx
      _ = 2 * n := h2n.symm
  -- Combine `4 * p < 3 * q ^ 3` and `p * q ^ 7 < 2 * n` to get `4 ^ 7 * p ^ 10 < 3 ^ 7 * 8 * n ^ 3`
  have hp10_lt : 4 ^ 7 * P.p ^ 10 < 3 ^ 7 * 8 * n ^ 3 := by
    have h7 := Nat.pow_lt_pow_left h4p_lt (by decide : 7 ≠ 0)
    have h3 := Nat.pow_lt_pow_left hpq7_lt (by decide : 3 ≠ 0)
    have hmul : q ^ 21 * (4 ^ 7 * P.p ^ 10) < q ^ 21 * (3 ^ 7 * 8 * n ^ 3) := by
      calc
        q ^ 21 * (4 ^ 7 * P.p ^ 10) = (4 * P.p) ^ 7 * (P.p * q ^ 7) ^ 3 := by ring
        _ < (3 * q ^ 3) ^ 7 * (2 * n) ^ 3 := Nat.mul_lt_mul_of_lt_of_lt h7 h3
        _ = q ^ 21 * (3 ^ 7 * 8 * n ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Combine Brauer `9 * q ^ 2 * rad^2 ≤ p * n` with `4 * p < 3 * q ^ 3` → `1296 * rad^6 < p * n^3`
  have hrad6_lt : 1296 * (radical n) ^ 6 < P.p * n ^ 3 := by
    have h9 := brauer_nine_mul_q_sq_rad_sq_le_phi5 hodd hperf P hα1 hq_mem he2
    have h9cube := Nat.pow_le_pow_left h9 3
    have h4sq := Nat.pow_lt_pow_left h4p_lt (by decide : 2 ≠ 0)
    have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
    have hmul : (9 * P.p ^ 2 * q ^ 6) * (1296 * (radical n) ^ 6) <
        (9 * P.p ^ 2 * q ^ 6) * (P.p * n ^ 3) := by
      calc
        (9 * P.p ^ 2 * q ^ 6) * (1296 * (radical n) ^ 6)
          = (4 * P.p) ^ 2 * (729 * q ^ 6 * (radical n) ^ 6) := by ring
        _ < (3 * q ^ 3) ^ 2 * (729 * q ^ 6 * (radical n) ^ 6) :=
            Nat.mul_lt_mul_of_pos_right h4sq (by positivity)
        _ = 9 * q ^ 6 * (9 * q ^ 2 * (radical n) ^ 2) ^ 3 := by ring
        _ ≤ 9 * q ^ 6 * (P.p * n) ^ 3 := Nat.mul_le_mul_left _ h9cube
        _ = (9 * P.p ^ 2 * q ^ 6) * (P.p * n ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Raise `1296 * rad^6 < p * n^3` to 10 and cancel `4^7 * 1296^10 > 3^7 * 8`
  have h60 : ((radical n) ^ 20) ^ 3 < (n ^ 11) ^ 3 := by
    have h10 := Nat.pow_lt_pow_left hrad6_lt (by decide : 10 ≠ 0)
    have hcoef : 3 ^ 7 * 8 ≤ 4 ^ 7 * 1296 ^ 10 := by
      calc 3 ^ 7 * 8 ≤ 4 ^ 7 * 2 := by norm_num
        _ ≤ 4 ^ 7 * 1296 ^ 10 := Nat.mul_le_mul_left _ (by
            calc 2 ≤ 1296 := by decide
              _ = 1296 ^ 1 := by ring
              _ ≤ 1296 ^ 10 := Nat.pow_le_pow_right (by decide) (by decide))
    have hmul : (4 ^ 7 * 1296 ^ 10) * ((radical n) ^ 20) ^ 3 <
        (4 ^ 7 * 1296 ^ 10) * (n ^ 11) ^ 3 := by
      calc
        (4 ^ 7 * 1296 ^ 10) * ((radical n) ^ 20) ^ 3
          = 4 ^ 7 * (1296 * (radical n) ^ 6) ^ 10 := by ring
        _ < 4 ^ 7 * (P.p * n ^ 3) ^ 10 := Nat.mul_lt_mul_of_pos_left h10 (by positivity)
        _ = (4 ^ 7 * P.p ^ 10) * n ^ 30 := by ring
        _ < (3 ^ 7 * 8 * n ^ 3) * n ^ 30 := Nat.mul_lt_mul_of_pos_right hp10_lt (pow_pos hperf.2 30)
        _ = (3 ^ 7 * 8) * (n ^ 11) ^ 3 := by ring
        _ ≤ (4 ^ 7 * 1296 ^ 10) * (n ^ 11) ^ 3 := Nat.mul_le_mul_right _ hcoef
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h60

/-- **Unconditional `11/20` (`(Assumptions.radical n) ^ 20 < n ^ 11`) for ALL `e ≥ 2` and `q ∣ (p + 1) / 2`**:
Covers `e = 2` (`f_q = 1`, `f_q = 2` Tier C, `f_q ≥ 3` impossible) and `e ≥ 3`
(`f_q ≥ 2` gives `rad^2 < 3*n`, `f_q = 1` gives `rad^(12e-6) < 2*n^(6e-2)`). -/
theorem odd_perfect_branch_H1_f_ge_one_radical_pow_20_lt_pow_11
    (n p m q : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hq_mem : q ∈ m.primeFactors) (he2 : 2 ≤ m.factorization q)
    (hp_dvd : p ∣ σ 1 (q ^ (2 * m.factorization q)))
    (hq_dvd_h : q ∣ (p + 1) / 2) :
    (Assumptions.radical n) ^ 20 < n ^ 11 := by
  obtain ⟨P, hPp, hPα, hPm⟩ := exists_params_of_alpha_one_phi5 hodd hperf hp hcop hn
  have hqP : q ∈ P.m.primeFactors := hPm.symm ▸ hq_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqP
  have hq_dvd_n : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqP) (by decide)) _
  have hq_odd : Odd q := odd_of_dvd_odd_phi5 hodd hq_dvd_n
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp1 := (alpha_one_eqs_phi5 P hPα).2.1
  have hh_eq : (p + 1) / 2 = P.s * P.v ^ 2 := by omega
  have hq_h : q ∣ P.s * P.v ^ 2 := hh_eq ▸ hq_dvd_h
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  set f : ℕ := (P.s * P.v ^ 2).factorization q
  have hf1 : 1 ≤ f := (hq_prime.dvd_iff_one_le_factorization hh_pos.ne').mp hq_h
  set e : ℕ := P.m.factorization q
  have he_ge2 : 2 ≤ e := by dsimp only [e]; rw [hPm]; exact he2
  have hp_dvdP : P.p ∣ σ 1 (q ^ (2 * e)) := by
    dsimp only [e]; rw [hPp, hPm]; exact hp_dvd
  by_cases he_eq2 : e = 2
  · have hp_dvd4 : P.p ∣ σ 1 (q ^ 4) := by simpa only [he_eq2] using hp_dvdP
    by_cases hf3 : 3 ≤ f
    · exfalso
      have hq3_h : q ^ 3 ∣ P.s * P.v ^ 2 :=
        (hq_prime.pow_dvd_iff_le_factorization hh_pos.ne').mpr hf3
      exact no_odd_perfect_H1_e2_fq_ge_three hq_prime hq3 hp1 hp_dvd4 hq3_h
    · by_cases hf2 : f = 2
      · have hq2_h : q ^ 2 ∣ P.s * P.v ^ 2 :=
          (hq_prime.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
        have hlt := (odd_perfect_H1_e2_fq_eq_two_tier_C hodd hperf P hPα hqP he_eq2 hp_dvd4 hq2_h).2.1
        have h10 := Nat.pow_lt_pow_left hlt (by decide : 10 ≠ 0)
        have hn10 : n ^ 10 ≤ n ^ 11 := Nat.pow_le_pow_right hperf.2 (by decide)
        calc
          (radical n) ^ 20 = ((radical n) ^ 2) ^ 10 := by ring
          _ < n ^ 10 := h10
          _ ≤ n ^ 11 := hn10
      · have hf_eq1 : f = 1 := by omega
        exact odd_perfect_H1_e2_fq_eq_one_radical_pow_20_lt_pow_11 hodd hperf P hPα hqP he_eq2
          hp_dvd4 hf_eq1
  · have he3 : 3 ≤ e := by omega
    have hn17 : 10 ^ 17 ≤ n := by
      by_contra hlt; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
      have h1 : q ^ (e - 1) * radical P.m ≤ P.m := by
        have hdvd : q ^ (e - 1) * radical P.m ∣ P.m := by
          unfold radical
          rw [← Finset.mul_prod_erase P.m.primeFactors (fun r ↦ r) hqP]
          conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
          rw [Finsupp.prod, Nat.support_factorization,
            ← Finset.mul_prod_erase P.m.primeFactors (fun r ↦ r ^ P.m.factorization r) hqP, ← mul_assoc]
          refine mul_dvd_mul ?_ ?_
          · rw [← pow_succ, show e - 1 + 1 = P.m.factorization q by omega]
          · refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
            have hr_in : r ∈ P.m.primeFactors := Finset.mem_of_mem_erase hr
            have hne : P.m.factorization r ≠ 0 := by
              rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hr_in
            exact dvd_pow_self r hne
        exact Nat.le_of_dvd hm_pos hdvd
      have hrad_eq := (omega_and_radical_eq_of_params n P).2.2.2
      calc
        q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
    have hq2e2_rad : q ^ (2 * e - 2) * (radical n) ^ 2 ≤ P.p * n := by
      have hn1 := (alpha_one_eqs_phi5 P hPα).1
      have hsq := Nat.pow_le_pow_left hq_rad 2
      have hexp : 2 * (e - 1) = 2 * e - 2 := by omega
      have hmul : P.p * (q ^ (2 * e - 2) * (radical n) ^ 2) ≤ P.p * (P.p * n) := by
        calc
          P.p * (q ^ (2 * e - 2) * (radical n) ^ 2)
            = P.p * ((q ^ (e - 1)) ^ 2 * (radical n) ^ 2) := by
                rw [← pow_mul, mul_comm (e - 1) 2, hexp]
          _ = P.p * (q ^ (e - 1) * radical n) ^ 2 := by ring
          _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
          _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
          _ = P.p * (P.p * n) := by rw [← hn1]
      exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos
    set k : ℕ := σ 1 (q ^ (2 * e)) / P.p
    have hk_eq : k * P.p = σ 1 (q ^ (2 * e)) := Nat.div_mul_cancel hp_dvdP
    have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos_phi5 hq_prime (2 * e)
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | hkp
      · rw [h0, zero_mul] at hk_eq; omega
      · exact hkp
    have hgeom : 1 + (q - 1) * (k * P.p) = q ^ (2 * e + 1) := by
      rw [hk_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
    have hqk_ge2 : 2 ≤ (q - 1) * k := Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos
    have hadd : q ^ (2 * e + 1) + ((q - 1) * k - 1) = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by
      have h1 : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
      calc
        q ^ (2 * e + 1) + ((q - 1) * k - 1)
          = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
        _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
        _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [h1]
        _ = (q - 1) * k * (P.p + 1) := by ring
        _ = (q - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
        _ = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by ring
    by_cases hf2 : 2 ≤ f
    · have hq2_h : q ^ 2 ∣ P.s * P.v ^ 2 :=
        (hq_prime.pow_dvd_iff_le_factorization hh_pos.ne').mpr hf2
      have hq2_sub : q ^ 2 ∣ (q - 1) * k - 1 := by
        have hq2_pow : q ^ 2 ∣ q ^ (2 * e + 1) := Nat.pow_dvd_pow q (by omega)
        exact (Nat.dvd_add_right hq2_pow).mp (hadd.symm ▸ dvd_mul_of_dvd_right hq2_h _)
      have hq2_id : ((q - 1) * k - 1) + q ^ 2 = (q - 1) * (k + q + 1) := by
        zify [show 1 ≤ (q - 1) * k by omega, hq_prime.one_le]; ring
      have hcop_q : Nat.Coprime (q ^ 2) (q - 1) := by
        have h1 : Nat.Coprime q (q - 1) := by
          have : (q - 1) + 1 = q := by omega
          rw [← this]; exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q - 1))).symm
        exact h1.pow_left 2
      have hq2_le : q ^ 2 ≤ k + q + 1 :=
        Nat.le_of_dvd (by omega) (hcop_q.dvd_of_dvd_mul_left (hq2_id ▸ dvd_add hq2_sub dvd_rfl))
      have hq2_2k : q ^ 2 ≤ 2 * k := by nlinarith only [hq2_le, hq3]
      have hp_lt : P.p < 3 * q ^ (2 * e - 2) := by
        have h2σ : 2 * (k * P.p) < 3 * q ^ (2 * e) := by
          rw [hk_eq]; exact two_mul_sigma_lt_three_mul_phi5 hq_prime hq3 (2 * e)
        have hsp : q ^ (2 * e) = q ^ 2 * q ^ (2 * e - 2) := by
          rw [← pow_add, show 2 + (2 * e - 2) = 2 * e by omega]
        have hmul : q ^ 2 * P.p < q ^ 2 * (3 * q ^ (2 * e - 2)) := by
          calc
            q ^ 2 * P.p ≤ (2 * k) * P.p := Nat.mul_le_mul_right P.p hq2_2k
            _ = 2 * (k * P.p) := by ring
            _ < 3 * q ^ (2 * e) := h2σ
            _ = q ^ 2 * (3 * q ^ (2 * e - 2)) := by rw [hsp]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hrad2 : (radical n) ^ 2 < 3 * n := by
        have hmul : q ^ (2 * e - 2) * (radical n) ^ 2 < q ^ (2 * e - 2) * (3 * n) := by
          calc
            q ^ (2 * e - 2) * (radical n) ^ 2 ≤ P.p * n := hq2e2_rad
            _ < (3 * q ^ (2 * e - 2)) * n := Nat.mul_lt_mul_of_pos_right hp_lt hperf.2
            _ = q ^ (2 * e - 2) * (3 * n) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h10 := Nat.pow_lt_pow_left hrad2 (by decide : 10 ≠ 0)
      have h310 : 3 ^ 10 ≤ n := le_trans (by norm_num : 3 ^ 10 ≤ 10 ^ 17) hn17
      calc
        (radical n) ^ 20 = ((radical n) ^ 2) ^ 10 := by ring
        _ < (3 * n) ^ 10 := h10
        _ = 3 ^ 10 * n ^ 10 := by ring
        _ ≤ n * n ^ 10 := Nat.mul_le_mul_right _ h310
        _ = n ^ 11 := by ring
    · -- `e ≥ 3, f = 1`: `rad^(12e-6) < 2 * n^(6e-2)` gives `rad^20 < n^11`
      have hf_eq1 : f = 1 := by omega
      have hq_s_le : P.s.factorization q ≤ 1 := by
        by_contra hgt
        have hq2s : q ^ 2 ∣ P.s :=
          (hq_prime.pow_dvd_iff_le_factorization P.hs_squarefree.ne_zero).mpr (by omega)
        rw [sq] at hq2s; exact hq_prime.not_isUnit (P.hs_squarefree q hq2s)
      have hs_v : P.s.factorization q + 2 * P.v.factorization q = 1 := by
        have : f = P.s.factorization q + 2 * P.v.factorization q := by
          dsimp only [f]
          rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), Nat.factorization_pow]
          simp only [add_apply, smul_apply, smul_eq_mul]
        omega
      have hq_le_s : q ≤ P.s := Nat.le_of_dvd P.hs_pos
        ((hq_prime.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega))
      have hqu_le : q ^ (e - 1) ≤ P.u := by
        have hm_fact : e = P.s.factorization q + P.u.factorization q + P.v.factorization q := by
          change (P.s * P.u * P.v).factorization q = _
          rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne',
            Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne']
          simp only [add_apply]
        exact Nat.le_of_dvd P.hu_pos
          ((hq_prime.pow_dvd_iff_le_factorization P.hu_pos.ne').mpr (by omega))
      have h2n_gt : P.p ^ 2 * q ^ (2 * e - 1) < 2 * n := by
        have hn1 := (alpha_one_eqs_phi5 P hPα).1
        have hq_pow : (q ^ (e - 1)) ^ 2 * q = q ^ (2 * e - 1) := by
          rw [← pow_mul, ← pow_succ]; congr 1; omega
        have hm_ge : q ^ (e - 1) * (P.s * P.v) ≤ P.m := by
          calc
            q ^ (e - 1) * (P.s * P.v) = P.s * q ^ (e - 1) * P.v := by ring
            _ ≤ P.s * P.u * P.v := Nat.mul_le_mul_right P.v (Nat.mul_le_mul_left P.s hqu_le)
        have h2m2 : q ^ (2 * e - 1) * P.p < 2 * P.m ^ 2 := by
          calc
            q ^ (2 * e - 1) * P.p = (q ^ (e - 1)) ^ 2 * q * P.p := by rw [hq_pow]
            _ < (q ^ (e - 1)) ^ 2 * q * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
            _ = (q ^ (e - 1)) ^ 2 * q * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
            _ ≤ (q ^ (e - 1)) ^ 2 * P.s * (2 * (P.s * P.v ^ 2)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq_le_s)
            _ = 2 * (q ^ (e - 1) * (P.s * P.v)) ^ 2 := by ring
            _ ≤ 2 * P.m ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm_ge 2)
        calc
          P.p ^ 2 * q ^ (2 * e - 1) = P.p * (q ^ (2 * e - 1) * P.p) := by ring
          _ < P.p * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h2m2 P.hp_prime.pos
          _ = 2 * (P.p * P.m ^ 2) := by ring
          _ = 2 * n := by rw [← hn1]
      have hk_odd : Odd k := by
        have hσ_odd : Odd (σ 1 (q ^ (2 * e))) := by
          rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_prime hq_odd]
          exact Nat.not_odd_iff_even.mpr (even_two_mul e)
        exact odd_of_dvd_odd_phi5 hσ_odd ⟨P.p, hk_eq.symm⟩
      have hq_sub : q ∣ (q - 1) * k - 1 :=
        (Nat.dvd_add_right (dvd_pow_self q (by omega))).mp (hadd.symm ▸ dvd_mul_of_dvd_right hq_h _)
      have hq_k1 : q ∣ k + 1 := by
        have hsum : ((q - 1) * k - 1) + (k + 1) = q * k := by
          zify [show 1 ≤ (q - 1) * k by omega, hq_prime.one_le]; ring
        exact (Nat.dvd_add_right hq_sub).mp (hsum.symm ▸ dvd_mul_right q k)
      have h2q_le_k1 : 2 * q ≤ k + 1 := by
        have h2_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
        exact Nat.le_of_dvd (Nat.succ_pos k)
          (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_k1 hq_k1)
      have hp_lt_q : P.p < q ^ (2 * e - 1) := by
        have h2σ : 2 * (k * P.p) < 3 * q ^ (2 * e) := by
          rw [hk_eq]; exact two_mul_sigma_lt_three_mul_phi5 hq_prime hq3 (2 * e)
        have hsp : q ^ (2 * e) = q * q ^ (2 * e - 1) := by
          rw [← pow_succ', show 2 * e - 1 + 1 = 2 * e by omega]
        have hmul : (10 * q) * P.p < (10 * q) * q ^ (2 * e - 1) := by
          calc
            (10 * q) * P.p = 2 * (5 * q) * P.p := by ring
            _ ≤ 2 * (3 * (2 * q - 1)) * P.p :=
                Nat.mul_le_mul_right P.p (Nat.mul_le_mul_left 2 (by omega))
            _ ≤ 2 * (3 * k) * P.p :=
                Nat.mul_le_mul_right P.p (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 3 (by omega)))
            _ = 3 * (2 * (k * P.p)) := by ring
            _ < 3 * (3 * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2σ (by decide)
            _ = (9 * q) * q ^ (2 * e - 1) := by rw [hsp]; ring
            _ < (10 * q) * q ^ (2 * e - 1) :=
                Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hq_prime.pos _)
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp_pow : P.p ^ (6 * e - 3) < 2 * n * q ^ ((6 * e - 3) * (2 * e - 2)) := by
        have hpow_p := Nat.pow_lt_pow_left hp_lt_q (by omega : 6 * e - 5 ≠ 0)
        have hexp_q : (2 * e - 1) * (6 * e - 5) = (2 * e - 1) + (6 * e - 3) * (2 * e - 2) := by
          zify [show 1 ≤ 2 * e by omega, show 2 ≤ 2 * e by omega, show 5 ≤ 6 * e by omega,
            show 3 ≤ 6 * e by omega]
          ring
        have hmul : q ^ (2 * e - 1) * P.p ^ (6 * e - 3) <
            q ^ (2 * e - 1) * (2 * n * q ^ ((6 * e - 3) * (2 * e - 2))) := by
          calc
            q ^ (2 * e - 1) * P.p ^ (6 * e - 3)
              = (P.p ^ 2 * q ^ (2 * e - 1)) * P.p ^ (6 * e - 5) := by
                  rw [show P.p ^ (6 * e - 3) = P.p ^ 2 * P.p ^ (6 * e - 5) by
                    rw [← pow_add, show 2 + (6 * e - 5) = 6 * e - 3 by omega]]
                  ring
            _ < (2 * n) * (q ^ (2 * e - 1)) ^ (6 * e - 5) :=
                Nat.mul_lt_mul_of_lt_of_lt h2n_gt hpow_p
            _ = 2 * n * q ^ ((2 * e - 1) * (6 * e - 5)) := by rw [← pow_mul]
            _ = 2 * n * (q ^ (2 * e - 1) * q ^ ((6 * e - 3) * (2 * e - 2))) := by
                rw [hexp_q, pow_add]
            _ = q ^ (2 * e - 1) * (2 * n * q ^ ((6 * e - 3) * (2 * e - 2))) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hrad_e : (radical n) ^ (12 * e - 6) < 2 * n ^ (6 * e - 2) := by
        have hrad_pow := Nat.pow_le_pow_left hq2e2_rad (6 * e - 3)
        have hmul : q ^ ((6 * e - 3) * (2 * e - 2)) * (radical n) ^ (12 * e - 6) <
            q ^ ((6 * e - 3) * (2 * e - 2)) * (2 * n ^ (6 * e - 2)) := by
          calc
            q ^ ((6 * e - 3) * (2 * e - 2)) * (radical n) ^ (12 * e - 6)
              = (q ^ (2 * e - 2) * (radical n) ^ 2) ^ (6 * e - 3) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * e - 2) (6 * e - 3),
                    show 2 * (6 * e - 3) = 12 * e - 6 by omega]
            _ ≤ (P.p * n) ^ (6 * e - 3) := hrad_pow
            _ = P.p ^ (6 * e - 3) * n ^ (6 * e - 3) := mul_pow _ _ _
            _ < (2 * n * q ^ ((6 * e - 3) * (2 * e - 2))) * n ^ (6 * e - 3) :=
                Nat.mul_lt_mul_of_pos_right hp_pow (pow_pos hperf.2 _)
            _ = q ^ ((6 * e - 3) * (2 * e - 2)) * (2 * (n * n ^ (6 * e - 3))) := by ring
            _ = q ^ ((6 * e - 3) * (2 * e - 2)) * (2 * n ^ (6 * e - 2)) := by
                rw [← pow_succ', show 6 * e - 3 + 1 = 6 * e - 2 by omega]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h20 := Nat.pow_lt_pow_left hrad_e (by decide : 20 ≠ 0)
      have hpow_cmp : ((radical n) ^ 20) ^ (12 * e - 6) < (n ^ 11) ^ (12 * e - 6) := by
        have h220 : 2 ^ 20 ≤ n ^ (12 * e - 26) := by
          have h4n : 4 ≤ n := by omega
          calc
            2 ^ 20 = 4 ^ 10 := by decide
            _ ≤ n ^ 10 := Nat.pow_le_pow_left h4n 10
            _ ≤ n ^ (12 * e - 26) := Nat.pow_le_pow_right hperf.2 (by omega)
        calc
          ((radical n) ^ 20) ^ (12 * e - 6) = ((radical n) ^ (12 * e - 6)) ^ 20 := by
              rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (2 * n ^ (6 * e - 2)) ^ 20 := h20
          _ = 2 ^ 20 * n ^ (20 * (6 * e - 2)) := by
              rw [mul_pow, ← pow_mul, mul_comm (6 * e - 2) 20]
          _ ≤ n ^ (12 * e - 26) * n ^ (20 * (6 * e - 2)) := Nat.mul_le_mul_right _ h220
          _ = n ^ ((12 * e - 26) + 20 * (6 * e - 2)) := by rw [← pow_add]
          _ = (n ^ 11) ^ (12 * e - 6) := by
              rw [← pow_mul]; congr 1; omega
      exact lt_of_pow_lt_pow_left₀ (12 * e - 6) (Nat.zero_le _) hpow_cmp

/-! ### Block 3 — Complete `f_q = 0` Dispatch (`b₂ ≥ 1`, All-`V₁`, `M₀ ≥ 1`, `M₁ ≥ 2`, `M₁ = 1 ∧ M₂ = 3`) -/

private theorem brauer_phi5_486_rad4_lt {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he2 : P.m.factorization q = 2) (hq7 : 7 ≤ q) (hp_dvd : P.p ∣ σ 1 (q ^ 4)) :
    486 * (radical n) ^ 4 < 7 * P.p * n ^ 2 := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have h9 := brauer_nine_mul_q_sq_rad_sq_le_phi5 hodd hperf P hα1 hq_mem he2
  have h9sq := Nat.pow_le_pow_left h9 2
  have hp_le_σ : P.p ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [← sigma_one_prime_four_phi5 hq_prime]
    exact Nat.le_of_dvd (sigma_prime_pow_pos_phi5 hq_prime 4) hp_dvd
  have h6p : 6 * P.p < 7 * q ^ 4 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 6 hp_le_σ) (six_mul_phi5_lt_seven_mul_pow4 hq7)
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hmul : (P.p * q ^ 4) * (486 * (radical n) ^ 4) < (P.p * q ^ 4) * (7 * P.p * n ^ 2) := by
    calc
      (P.p * q ^ 4) * (486 * (radical n) ^ 4) = (6 * P.p) * (81 * q ^ 4 * (radical n) ^ 4) := by ring
      _ < (7 * q ^ 4) * (81 * q ^ 4 * (radical n) ^ 4) :=
          Nat.mul_lt_mul_of_pos_right h6p (by positivity)
      _ = 7 * q ^ 4 * (9 * q ^ 2 * (radical n) ^ 2) ^ 2 := by ring
      _ ≤ 7 * q ^ 4 * (P.p * n) ^ 2 := Nat.mul_le_mul_left _ h9sq
      _ = (P.p * q ^ 4) * (7 * P.p * n ^ 2) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem rad26_of_rad9_lt_n5 {n : ℕ} (hn : 0 < n) (h : (radical n) ^ 9 < n ^ 5) :
    (radical n) ^ 26 < n ^ 15 := by
  have hpow := Nat.pow_lt_pow_left h (by decide : 26 ≠ 0)
  have h234 : ((radical n) ^ 26) ^ 9 < (n ^ 15) ^ 9 := by
    have hn_le : n ^ 130 ≤ n ^ 135 := Nat.pow_le_pow_right hn (by decide)
    calc
      ((radical n) ^ 26) ^ 9 = ((radical n) ^ 9) ^ 26 := by ring
      _ < (n ^ 5) ^ 26 := hpow
      _ = n ^ 130 := by ring
      _ ≤ n ^ 135 := hn_le
      _ = (n ^ 15) ^ 9 := by ring
  exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) h234

private theorem rad26_of_rad20_lt_n11 {n : ℕ} (hn : 0 < n) (h : (radical n) ^ 20 < n ^ 11) :
    (radical n) ^ 26 < n ^ 15 := by
  have hpow := Nat.pow_lt_pow_left h (by decide : 13 ≠ 0)
  have h260 : ((radical n) ^ 26) ^ 10 < (n ^ 15) ^ 10 := by
    have hn_le : n ^ 143 ≤ n ^ 150 := Nat.pow_le_pow_right hn (by decide)
    calc
      ((radical n) ^ 26) ^ 10 = ((radical n) ^ 20) ^ 13 := by ring
      _ < (n ^ 11) ^ 13 := hpow
      _ = n ^ 143 := by ring
      _ ≤ n ^ 150 := hn_le
      _ = (n ^ 15) ^ 10 := by ring
  exact lt_of_pow_lt_pow_left₀ 10 (Nat.zero_le _) h260

/-- **Subcase `b₂ ≥ 1`**: If any prime `s ≠ q` with `2 ≤ v_s(m)` satisfies `q ∣ σ(s^(2e_s))`,
then `512 * (radical n) ^ 16 < 59049 * n ^ 9` (`9/16`) and hence `(radical n) ^ 26 < n ^ 15`. -/
private theorem h1_e2_b2_ge_one_rad26_lt_n15 {n q s : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he2 : P.m.factorization q = 2) (hp_dvd : P.p ∣ σ 1 (q ^ 4))
    (hs_mem : s ∈ P.m.primeFactors) (hs_ne : s ≠ q) (hes2 : 2 ≤ P.m.factorization s)
    (hq_dvd_s : q ∣ σ 1 (s ^ (2 * P.m.factorization s))) :
    512 * (radical n) ^ 16 < 59049 * n ^ 9 ∧ (radical n) ^ 26 < n ^ 15 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hn1 := (alpha_one_eqs_phi5 P hα1).1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hs_prime : s.Prime := Nat.prime_of_mem_primeFactors hs_mem
  have hq_odd : Odd q := odd_of_dvd_odd_phi5 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) _)
  have hs_odd : Odd s := odd_of_dvd_odd_phi5 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hs_mem) (by decide)) _)
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hs3 : 3 ≤ s := by have := hs_prime.two_le; have := Nat.odd_iff.mp hs_odd; omega
  set es : ℕ := P.m.factorization s
  have h2q_lt : 2 * q < 3 * (s ^ (es - 1)) ^ 4 := by
    have hq_le : q ≤ σ 1 (s ^ (2 * es)) :=
      Nat.le_of_dvd (sigma_prime_pow_pos_phi5 hs_prime (2 * es)) hq_dvd_s
    have h2σ := two_mul_sigma_lt_three_mul_phi5 hs_prime hs3 (2 * es)
    have hpow_le : s ^ (2 * es) ≤ (s ^ (es - 1)) ^ 4 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hs_prime.pos (by omega)
    calc
      2 * q ≤ 2 * σ 1 (s ^ (2 * es)) := Nat.mul_le_mul_left 2 hq_le
      _ < 3 * s ^ (2 * es) := h2σ
      _ ≤ 3 * (s ^ (es - 1)) ^ 4 := Nat.mul_le_mul_left 3 hpow_le
  have h2p_lt : 2 * P.p < 3 * q ^ 4 := by
    have hp_le : P.p ≤ σ 1 (q ^ 4) := Nat.le_of_dvd (sigma_prime_pow_pos_phi5 hq_prime 4) hp_dvd
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le)
      (two_mul_sigma_lt_three_mul_phi5 hq_prime hq3 4)
  -- `q * s ^ (es - 1) * radical P.m ≤ P.m`
  have hqs_rad_le : q * s ^ (es - 1) * radical n ≤ P.p * P.m := by
    have hs_er : s ∈ P.m.primeFactors.erase q := Finset.mem_erase.mpr ⟨hs_ne, hs_mem⟩
    have hdvd : q * s ^ (es - 1) * radical P.m ∣ P.m := by
      unfold radical
      rw [← Finset.mul_prod_erase P.m.primeFactors (fun r ↦ r) hq_mem,
        ← Finset.mul_prod_erase (P.m.primeFactors.erase q) (fun r ↦ r) hs_er]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
      rw [Finsupp.prod, Nat.support_factorization,
        ← Finset.mul_prod_erase P.m.primeFactors (fun r ↦ r ^ P.m.factorization r) hq_mem,
        ← Finset.mul_prod_erase (P.m.primeFactors.erase q) (fun r ↦ r ^ P.m.factorization r) hs_er]
      have hrearr : q * s ^ (es - 1) * (q * (s * ∏ x ∈ (P.m.primeFactors.erase q).erase s, x)) =
          q ^ P.m.factorization q *
            (s ^ P.m.factorization s * ∏ x ∈ (P.m.primeFactors.erase q).erase s, x) := by
        rw [he2, show s ^ P.m.factorization s = s ^ (es - 1) * s by
          dsimp only [es]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        ring
      rw [hrearr]
      refine mul_dvd_mul dvd_rfl (mul_dvd_mul dvd_rfl ?_)
      refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
      have hr_in : r ∈ P.m.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
      have hne : P.m.factorization r ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hr_in
      exact dvd_pow_self r hne
    have hrad_eq := (omega_and_radical_eq_of_params n P).2.2.2
    calc
      q * s ^ (es - 1) * radical n = P.p * (q * s ^ (es - 1) * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p (Nat.le_of_dvd hm_pos hdvd)
  have hrad_sq : q ^ 2 * (s ^ (es - 1)) ^ 2 * (radical n) ^ 2 ≤ P.p * n := by
    have hsq := Nat.pow_le_pow_left hqs_rad_le 2
    have hmul : P.p * (q ^ 2 * (s ^ (es - 1)) ^ 2 * (radical n) ^ 2) ≤ P.p * (P.p * n) := by
      calc
        P.p * (q ^ 2 * (s ^ (es - 1)) ^ 2 * (radical n) ^ 2)
          = P.p * (q * s ^ (es - 1) * radical n) ^ 2 := by ring
        _ ≤ P.p * (P.p * P.m) ^ 2 := Nat.mul_le_mul_left P.p hsq
        _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
        _ = P.p * (P.p * n) := by rw [← hn1]
    exact Nat.le_of_mul_le_mul_left hmul P.hp_prime.pos
  have hrad4 : 2 * q ^ 5 * (radical n) ^ 4 < 3 * P.p ^ 2 * n ^ 2 := by
    have hsq2 := Nat.pow_le_pow_left hrad_sq 2
    have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
    calc
      2 * q ^ 5 * (radical n) ^ 4 = (2 * q) * (q ^ 4 * (radical n) ^ 4) := by ring
      _ < (3 * (s ^ (es - 1)) ^ 4) * (q ^ 4 * (radical n) ^ 4) :=
          Nat.mul_lt_mul_of_pos_right h2q_lt (by positivity)
      _ = 3 * (q ^ 2 * (s ^ (es - 1)) ^ 2 * (radical n) ^ 2) ^ 2 := by ring
      _ ≤ 3 * (P.p * n) ^ 2 := Nat.mul_le_mul_left 3 hsq2
      _ = 3 * P.p ^ 2 * n ^ 2 := by ring
  have hrad16 : 512 * (radical n) ^ 16 < 59049 * n ^ 9 := by
    have h4 := Nat.pow_lt_pow_left hrad4 (by decide : 4 ≠ 0)
    have h5 := Nat.pow_lt_pow_left h2p_lt (by decide : 5 ≠ 0)
    have hp3 : P.p ^ 3 < 3 * n := by
      have hp_mem : P.p ∈ n.primeFactors := by
        rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_self _ _
      exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem
    have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
    have hmul : (P.p ^ 5 * q ^ 20) * (512 * (radical n) ^ 16) <
        (P.p ^ 5 * q ^ 20) * (59049 * n ^ 9) := by
      calc
        (P.p ^ 5 * q ^ 20) * (512 * (radical n) ^ 16)
          = (2 * P.p) ^ 5 * (2 * q ^ 5 * (radical n) ^ 4) ^ 4 := by ring
        _ < (3 * q ^ 4) ^ 5 * (3 * P.p ^ 2 * n ^ 2) ^ 4 := Nat.mul_lt_mul_of_lt_of_lt h5 h4
        _ = 19683 * P.p ^ 5 * q ^ 20 * P.p ^ 3 * n ^ 8 := by ring
        _ < 19683 * P.p ^ 5 * q ^ 20 * (3 * n) * n ^ 8 :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left hp3
                (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos P.hp_prime.pos 5))
                  (pow_pos hq_prime.pos 20))) (pow_pos hperf.2 8)
        _ = (P.p ^ 5 * q ^ 20) * (59049 * n ^ 9) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hn17 : 10 ^ 17 ≤ n := by
    by_contra hlt; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
  have hrad26 : (radical n) ^ 26 < n ^ 15 := by
    have h13 := Nat.pow_lt_pow_left hrad16 (by decide : 13 ≠ 0)
    have hcoef : 59049 ^ 13 ≤ 512 ^ 13 * n ^ 3 := by
      have h1 : 59049 ≤ 512 * 10 ^ 3 := by decide
      have h2 := Nat.pow_le_pow_left h1 13
      have h3 : (10 ^ 3) ^ 13 ≤ (10 ^ 17) ^ 3 := by
        rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
      calc
        59049 ^ 13 ≤ (512 * 10 ^ 3) ^ 13 := h2
        _ = 512 ^ 13 * (10 ^ 3) ^ 13 := mul_pow _ _ _
        _ ≤ 512 ^ 13 * (10 ^ 17) ^ 3 := Nat.mul_le_mul_left _ h3
        _ ≤ 512 ^ 13 * n ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn17 3)
    have hpow8 : ((radical n) ^ 26) ^ 8 < (n ^ 15) ^ 8 := by
      have hmul : 512 ^ 13 * ((radical n) ^ 26) ^ 8 < 512 ^ 13 * (n ^ 15) ^ 8 := by
        calc
          512 ^ 13 * ((radical n) ^ 26) ^ 8 = (512 * (radical n) ^ 16) ^ 13 := by ring
          _ < (59049 * n ^ 9) ^ 13 := h13
          _ = 59049 ^ 13 * n ^ 117 := by ring
          _ ≤ (512 ^ 13 * n ^ 3) * n ^ 117 := Nat.mul_le_mul_right _ hcoef
          _ = 512 ^ 13 * (n ^ 15) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _) hpow8
  exact ⟨hrad16, hrad26⟩

private theorem prod_phi3_le_pow_mul_sq_phi5 {U : Finset ℕ} {a b k : ℕ}
    (hab : a ≤ b) (hcard : U.card ≤ k)
    (hU : ∀ r ∈ U, a * (r ^ 2 + r + 1) ≤ b * r ^ 2) :
    a ^ k * (∏ r ∈ U, (r ^ 2 + r + 1)) ≤ b ^ k * (∏ r ∈ U, r) ^ 2 := by
  have h1 : ∏ r ∈ U, (a * (r ^ 2 + r + 1)) ≤ ∏ r ∈ U, (b * r ^ 2) :=
    Finset.prod_le_prod fun r hr ↦ hU r hr
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.prod_pow] at h1
  have hdiff : a ^ (k - U.card) ≤ b ^ (k - U.card) := Nat.pow_le_pow_left hab _
  have h2 := Nat.mul_le_mul hdiff h1
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hcard] at h2

/-- **Elimination of the all-`V₁` case (`M₂ = 4`)**:
No set `T` of `≤ 4` distinct odd primes can simultaneously satisfy `q ∣ r ^ 2 + r + 1` for all
`r ∈ T`, `q ^ 4 ∣ ∏ r ∈ T, (r ^ 2 + r + 1)`, and `2 * (∏ r ∈ T, r) ^ 2 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 2`
for any prime `q ≥ 7`. -/
theorem h1_e2_all_V1_contra {q : ℕ} {T : Finset ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hT_card : T.card ≤ 4)
    (hT_pr : ∀ r ∈ T, r.Prime ∧ Odd r ∧ q ∣ r ^ 2 + r + 1)
    (hq4_dvd : q ^ 4 ∣ ∏ r ∈ T, (r ^ 2 + r + 1))
    (h2R2_le : 2 * (∏ r ∈ T, r) ^ 2 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 2) : False := by
  have hprod_pos : 0 < ∏ r ∈ T, (r ^ 2 + r + 1) :=
    Finset.prod_pos fun r _ ↦ by positivity
  have hq4_le : q ^ 4 ≤ ∏ r ∈ T, (r ^ 2 + r + 1) := Nat.le_of_dvd hprod_pos hq4_dvd
  by_cases h3 : 3 ∈ T
  · have hq13 : q = 13 :=
      (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hT_pr 3 h3).2.2
    have hU_card : (T.erase 3).card ≤ 3 := by
      have := Finset.card_erase_of_mem h3; omega
    have hU_ge17 : ∀ r ∈ T.erase 3, 289 * (r ^ 2 + r + 1) ≤ 307 * r ^ 2 := by
      intro r hr
      have hne3 : r ≠ 3 := (Finset.mem_erase.mp hr).1
      obtain ⟨hr_p, hr_odd, h13_dvd⟩ := hT_pr r (Finset.mem_of_mem_erase hr)
      rw [hq13] at h13_dvd
      have hr17 : 17 ≤ r := by
        by_contra hlt
        have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd
        have hcases : r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num at h13_dvd
        · norm_num at h13_dvd
        · norm_num at hr_p
        · norm_num at h13_dvd
        · norm_num at h13_dvd
        · norm_num at hr_p
      nlinarith only [hr17]
    have hU_bd := prod_phi3_le_pow_mul_sq_phi5 (by decide : 289 ≤ 307) hU_card hU_ge17
    have hprod_T : ∏ r ∈ T, (r ^ 2 + r + 1) = 13 * ∏ r ∈ T.erase 3, (r ^ 2 + r + 1) := by
      rw [← Finset.mul_prod_erase T (fun r ↦ r ^ 2 + r + 1) h3]; norm_num
    have hR_T : (∏ r ∈ T, r) ^ 2 = 9 * (∏ r ∈ T.erase 3, r) ^ 2 := by
      rw [← Finset.mul_prod_erase T (fun r ↦ r) h3]; ring
    rw [hq13] at hq4_le h2R2_le
    have hstep1 : 2 * 9 * 289 ^ 3 * 13 ^ 4 ≤ 13 * 307 ^ 3 * (2 * (∏ r ∈ T, r) ^ 2) := by
      calc
        2 * 9 * 289 ^ 3 * 13 ^ 4 ≤ 2 * 9 * 289 ^ 3 * ∏ r ∈ T, (r ^ 2 + r + 1) :=
            Nat.mul_le_mul_left _ hq4_le
        _ = 2 * 9 * 13 * (289 ^ 3 * ∏ r ∈ T.erase 3, (r ^ 2 + r + 1)) := by rw [hprod_T]; ring
        _ ≤ 2 * 9 * 13 * (307 ^ 3 * (∏ r ∈ T.erase 3, r) ^ 2) := Nat.mul_le_mul_left _ hU_bd
        _ = 13 * 307 ^ 3 * (2 * (9 * (∏ r ∈ T.erase 3, r) ^ 2)) := by ring
        _ = 13 * 307 ^ 3 * (2 * (∏ r ∈ T, r) ^ 2) := by rw [← hR_T]
    have hstep2 : 13 * 307 ^ 3 * (2 * (∏ r ∈ T, r) ^ 2) ≤
        13 * 307 ^ 3 * (13 ^ 4 + 13 ^ 3 + 13 ^ 2 + 13 + 2) := Nat.mul_le_mul_left _ h2R2_le
    have hcontra : 13 * 307 ^ 3 * (13 ^ 4 + 13 ^ 3 + 13 ^ 2 + 13 + 2) < 2 * 9 * 289 ^ 3 * 13 ^ 4 := by
      norm_num
    omega
  · by_cases h5 : 5 ∈ T
    · have hq31 : q = 31 :=
        (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp (hT_pr 5 h5).2.2
      have hU_card : (T.erase 5).card ≤ 3 := by
        have := Finset.card_erase_of_mem h5; omega
      have hU_ge11 : ∀ r ∈ T.erase 5, 121 * (r ^ 2 + r + 1) ≤ 133 * r ^ 2 := by
        intro r hr
        have hne5 : r ≠ 5 := (Finset.mem_erase.mp hr).1
        have hne3 : r ≠ 3 := fun h ↦ h3 (h ▸ Finset.mem_of_mem_erase hr)
        obtain ⟨hr_p, hr_odd, h31_dvd⟩ := hT_pr r (Finset.mem_of_mem_erase hr)
        rw [hq31] at h31_dvd
        have hr11 : 11 ≤ r := by
          by_contra hlt
          have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd
          have hr79 : r = 7 ∨ r = 9 := by omega
          rcases hr79 with rfl | rfl
          · norm_num at h31_dvd
          · norm_num at hr_p
        nlinarith only [hr11]
      have hU_bd := prod_phi3_le_pow_mul_sq_phi5 (by decide : 121 ≤ 133) hU_card hU_ge11
      have hprod_T : ∏ r ∈ T, (r ^ 2 + r + 1) = 31 * ∏ r ∈ T.erase 5, (r ^ 2 + r + 1) := by
        rw [← Finset.mul_prod_erase T (fun r ↦ r ^ 2 + r + 1) h5]; norm_num
      have hR_T : (∏ r ∈ T, r) ^ 2 = 25 * (∏ r ∈ T.erase 5, r) ^ 2 := by
        rw [← Finset.mul_prod_erase T (fun r ↦ r) h5]; ring
      rw [hq31] at hq4_le h2R2_le
      have hstep1 : 2 * 25 * 121 ^ 3 * 31 ^ 4 ≤ 31 * 133 ^ 3 * (2 * (∏ r ∈ T, r) ^ 2) := by
        calc
          2 * 25 * 121 ^ 3 * 31 ^ 4 ≤ 2 * 25 * 121 ^ 3 * ∏ r ∈ T, (r ^ 2 + r + 1) :=
              Nat.mul_le_mul_left _ hq4_le
          _ = 2 * 25 * 31 * (121 ^ 3 * ∏ r ∈ T.erase 5, (r ^ 2 + r + 1)) := by rw [hprod_T]; ring
          _ ≤ 2 * 25 * 31 * (133 ^ 3 * (∏ r ∈ T.erase 5, r) ^ 2) := Nat.mul_le_mul_left _ hU_bd
          _ = 31 * 133 ^ 3 * (2 * (25 * (∏ r ∈ T.erase 5, r) ^ 2)) := by ring
          _ = 31 * 133 ^ 3 * (2 * (∏ r ∈ T, r) ^ 2) := by rw [← hR_T]
      have hstep2 : 31 * 133 ^ 3 * (2 * (∏ r ∈ T, r) ^ 2) ≤
          31 * 133 ^ 3 * (31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 2) := Nat.mul_le_mul_left _ h2R2_le
      have hcontra : 31 * 133 ^ 3 * (31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 2) <
          2 * 25 * 121 ^ 3 * 31 ^ 4 := by norm_num
      omega
    · have hphi_le : 2401 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 2) ≤ 2802 * q ^ 4 := by
        have h2 : 7 * q ≤ q ^ 2 := by nlinarith only [hq7]
        have h3 : 7 * q ^ 2 ≤ q ^ 3 := by nlinarith only [hq7, h2]
        have h4 : 7 * q ^ 3 ≤ q ^ 4 := by nlinarith only [hq7, h3]
        nlinarith only [hq7, h2, h3, h4]
      by_cases h7 : 7 ∈ T
      · have hU_card : (T.erase 7).card ≤ 3 := by
          have := Finset.card_erase_of_mem h7; omega
        have hU_ge11 : ∀ r ∈ T.erase 7, 121 * (r ^ 2 + r + 1) ≤ 133 * r ^ 2 := by
          intro r hr
          have hne7 : r ≠ 7 := (Finset.mem_erase.mp hr).1
          have hne3 : r ≠ 3 := fun h ↦ h3 (h ▸ Finset.mem_of_mem_erase hr)
          have hne5 : r ≠ 5 := fun h ↦ h5 (h ▸ Finset.mem_of_mem_erase hr)
          obtain ⟨hr_p, hr_odd, _⟩ := hT_pr r (Finset.mem_of_mem_erase hr)
          have hr11 : 11 ≤ r := by
            have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd
            by_contra hlt; have hr9 : r = 9 := by omega
            exact absurd (hr9 ▸ hr_p) (by norm_num)
          nlinarith only [hr11]
        have hU_bd := prod_phi3_le_pow_mul_sq_phi5 (by decide : 121 ≤ 133) hU_card hU_ge11
        have hprod_T : ∏ r ∈ T, (r ^ 2 + r + 1) = 57 * ∏ r ∈ T.erase 7, (r ^ 2 + r + 1) := by
          rw [← Finset.mul_prod_erase T (fun r ↦ r ^ 2 + r + 1) h7]; norm_num
        have hR_T : (∏ r ∈ T, r) ^ 2 = 49 * (∏ r ∈ T.erase 7, r) ^ 2 := by
          rw [← Finset.mul_prod_erase T (fun r ↦ r) h7]; ring
        have hstep : (2 * 2401 * 49 * 121 ^ 3) * q ^ 4 ≤ (2802 * 57 * 133 ^ 3) * q ^ 4 := by
          calc
            (2 * 2401 * 49 * 121 ^ 3) * q ^ 4
              ≤ 2 * 2401 * 49 * 121 ^ 3 * ∏ r ∈ T, (r ^ 2 + r + 1) :=
                  Nat.mul_le_mul_left _ hq4_le
            _ = 2 * 2401 * 49 * 57 * (121 ^ 3 * ∏ r ∈ T.erase 7, (r ^ 2 + r + 1)) := by
                rw [hprod_T]; ring
            _ ≤ 2 * 2401 * 49 * 57 * (133 ^ 3 * (∏ r ∈ T.erase 7, r) ^ 2) :=
                Nat.mul_le_mul_left _ hU_bd
            _ = 57 * 133 ^ 3 * (2401 * (2 * (49 * (∏ r ∈ T.erase 7, r) ^ 2))) := by ring
            _ = 57 * 133 ^ 3 * (2401 * (2 * (∏ r ∈ T, r) ^ 2)) := by rw [← hR_T]
            _ ≤ 57 * 133 ^ 3 * (2401 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2401 h2R2_le)
            _ ≤ 57 * 133 ^ 3 * (2802 * q ^ 4) := Nat.mul_le_mul_left _ hphi_le
            _ = (2802 * 57 * 133 ^ 3) * q ^ 4 := by ring
        have hcoef : 2802 * 57 * 133 ^ 3 < 2 * 2401 * 49 * 121 ^ 3 := by norm_num
        have hq4_pos : 0 < q ^ 4 := pow_pos hq.pos 4
        nlinarith only [hstep, hcoef, hq4_pos]
      · have hT_ge11 : ∀ r ∈ T, 121 * (r ^ 2 + r + 1) ≤ 133 * r ^ 2 := by
          intro r hr
          have hne3 : r ≠ 3 := fun h ↦ h3 (h ▸ hr)
          have hne5 : r ≠ 5 := fun h ↦ h5 (h ▸ hr)
          have hne7 : r ≠ 7 := fun h ↦ h7 (h ▸ hr)
          obtain ⟨hr_p, hr_odd, _⟩ := hT_pr r hr
          have hr11 : 11 ≤ r := by
            have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd
            by_contra hlt; have hr9 : r = 9 := by omega
            exact absurd (hr9 ▸ hr_p) (by norm_num)
          nlinarith only [hr11]
        have hT_bd := prod_phi3_le_pow_mul_sq_phi5 (by decide : 121 ≤ 133) hT_card hT_ge11
        have hstep : (2 * 2401 * 121 ^ 4) * q ^ 4 ≤ (2802 * 133 ^ 4) * q ^ 4 := by
          calc
            (2 * 2401 * 121 ^ 4) * q ^ 4
              ≤ 2 * 2401 * (121 ^ 4 * ∏ r ∈ T, (r ^ 2 + r + 1)) := by
                  rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hq4_le
            _ ≤ 2 * 2401 * (133 ^ 4 * (∏ r ∈ T, r) ^ 2) := Nat.mul_le_mul_left _ hT_bd
            _ = 133 ^ 4 * (2401 * (2 * (∏ r ∈ T, r) ^ 2)) := by ring
            _ ≤ 133 ^ 4 * (2401 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2401 h2R2_le)
            _ ≤ 133 ^ 4 * (2802 * q ^ 4) := Nat.mul_le_mul_left _ hphi_le
            _ = (2802 * 133 ^ 4) * q ^ 4 := by ring
        have hcoef : 2802 * 133 ^ 4 < 2 * 2401 * 121 ^ 4 := by norm_num
        have hq4_pos : 0 < q ^ 4 := pow_pos hq.pos 4
        nlinarith only [hstep, hcoef, hq4_pos]

/-- **Subcase `M₀ ≥ 1`**: If any `r ∈ T` (`e_r = 1, q ∣ r ^ 2 + r + 1`) satisfies `¬ (r ∣ h)`,
then `p ^ 2 * q ^ 5 < 3 * n`, `32 * p ^ 13 < 19683 * n ^ 4`, and `(radical n) ^ 26 < n ^ 15`. -/
private theorem h1_e2_M0_ge_one_rad26_lt_n15 {n q r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he2 : P.m.factorization q = 2) (hp_dvd : P.p ∣ σ 1 (q ^ 4))
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2))
    (hr_mem : r ∈ P.m.primeFactors) (hr_ne : r ≠ q) (her1 : P.m.factorization r = 1)
    (hr_ndvd_h : ¬ (r ∣ P.s * P.v ^ 2)) (hq_dvd_r : q ∣ r ^ 2 + r + 1) :
    (radical n) ^ 26 < n ^ 15 := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hq_odd : Odd q := odd_of_dvd_odd_phi5 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) _)
  have hr_odd : Odd r := odd_of_dvd_odd_phi5 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hr_mem) (by decide)) _)
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  obtain ⟨_, _, hm2, _, h2n⟩ := alpha_one_eqs_phi5 P hα1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq4_dvd_idx : q ^ 4 ∣ P.index := by
    have hq4_m2 : q ^ 4 ∣ P.m ^ 2 := by
      have : q ^ 2 ∣ P.m := by rw [← he2]; exact Nat.ordProj_dvd P.m q
      simpa only [← pow_mul] using pow_dvd_pow_of_dvd this 2
    exact ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).pow_left 4).dvd_of_dvd_mul_left
      (hm2 ▸ hq4_m2)
  have hr2_dvd_idx : r ^ 2 ∣ P.index := by
    have hr2_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_mem) 2
    exact ((hr_prime.coprime_iff_not_dvd.mpr hr_ndvd_h).pow_left 2).dvd_of_dvd_mul_left
      (hm2 ▸ hr2_m2)
  have hq4r2_le : q ^ 4 * r ^ 2 ≤ P.index :=
    Nat.le_of_dvd hidx_pos
      ((((Nat.coprime_primes hq_prime hr_prime).mpr hr_ne.symm).pow 4 2).mul_dvd_of_dvd_of_dvd
        hq4_dvd_idx hr2_dvd_idx)
  have h2q_lt_3r2 : 2 * q < 3 * r ^ 2 := by
    have hle : q ≤ r ^ 2 + r + 1 := Nat.le_of_dvd (by positivity) hq_dvd_r
    nlinarith only [hle, hr3]
  have hp2q5_lt : P.p ^ 2 * q ^ 5 < 3 * n := by
    have hmul : 2 * (P.p ^ 2 * q ^ 5) < 2 * (3 * n) := by
      calc
        2 * (P.p ^ 2 * q ^ 5) = P.p ^ 2 * q ^ 4 * (2 * q) := by ring
        _ < P.p ^ 2 * q ^ 4 * (3 * r ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2q_lt_3r2
              (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hq_prime.pos 4))
        _ = 3 * (P.p * P.p) * (q ^ 4 * r ^ 2) := by ring
        _ < 3 * (P.p * (P.p + 1)) * (q ^ 4 * r ^ 2) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) P.hp_prime.pos) (by decide))
              (Nat.mul_pos (pow_pos hq_prime.pos 4) (pow_pos hr_prime.pos 2))
        _ ≤ 3 * (P.p * (P.p + 1)) * P.index := Nat.mul_le_mul_left _ hq4r2_le
        _ = 3 * (P.p * (P.p + 1) * P.index) := by ring
        _ = 3 * (2 * n) := by rw [← h2n]
        _ = 2 * (3 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2p_lt : 2 * P.p < 3 * q ^ 4 := by
    have hp_le : P.p ≤ σ 1 (q ^ 4) := Nat.le_of_dvd (sigma_prime_pow_pos_phi5 hq_prime 4) hp_dvd
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le)
      (two_mul_sigma_lt_three_mul_phi5 hq_prime hq3 4)
  have hp13_lt : 32 * P.p ^ 13 < 19683 * n ^ 4 := by
    have h4 := Nat.pow_lt_pow_left hp2q5_lt (by decide : 4 ≠ 0)
    have h5 := Nat.pow_lt_pow_left h2p_lt (by decide : 5 ≠ 0)
    have hmul : q ^ 20 * (32 * P.p ^ 13) < q ^ 20 * (19683 * n ^ 4) := by
      calc
        q ^ 20 * (32 * P.p ^ 13) = (2 * P.p) ^ 5 * (P.p ^ 2 * q ^ 5) ^ 4 := by ring
        _ < (3 * q ^ 4) ^ 5 * (3 * n) ^ 4 := Nat.mul_lt_mul_of_lt_of_lt h5 h4
        _ = q ^ 20 * (19683 * n ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h54_rad4 : 54 * (radical n) ^ 4 < P.p * n ^ 2 := by
    have h9 := brauer_nine_mul_q_sq_rad_sq_le_phi5 hodd hperf P hα1 hq_mem he2
    have h9sq := Nat.pow_le_pow_left h9 2
    have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
    have hmul : (3 * P.p * q ^ 4) * (54 * (radical n) ^ 4) <
        (3 * P.p * q ^ 4) * (P.p * n ^ 2) := by
      calc
        (3 * P.p * q ^ 4) * (54 * (radical n) ^ 4)
          = (2 * P.p) * (81 * q ^ 4 * (radical n) ^ 4) := by ring
        _ < (3 * q ^ 4) * (81 * q ^ 4 * (radical n) ^ 4) :=
            Nat.mul_lt_mul_of_pos_right h2p_lt (by positivity)
        _ = 3 * q ^ 4 * (9 * q ^ 2 * (radical n) ^ 2) ^ 2 := by ring
        _ ≤ 3 * q ^ 4 * (P.p * n) ^ 2 := Nat.mul_le_mul_left _ h9sq
        _ = (3 * P.p * q ^ 4) * (P.p * n ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h52 : ((radical n) ^ 26) ^ 2 < (n ^ 15) ^ 2 := by
    have h13 := Nat.pow_lt_pow_left h54_rad4 (by decide : 13 ≠ 0)
    have hcoef : 19683 ≤ 32 * 54 ^ 13 := by
      calc
        19683 ≤ 54 ^ 3 := by decide
        _ ≤ 54 ^ 13 := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ 32 * 54 ^ 13 := Nat.le_mul_of_pos_left _ (by decide)
    have hmul : (32 * 54 ^ 13) * ((radical n) ^ 26) ^ 2 < (32 * 54 ^ 13) * (n ^ 15) ^ 2 := by
      calc
        (32 * 54 ^ 13) * ((radical n) ^ 26) ^ 2 = 32 * (54 * (radical n) ^ 4) ^ 13 := by ring
        _ < 32 * (P.p * n ^ 2) ^ 13 := Nat.mul_lt_mul_of_pos_left h13 (by decide)
        _ = (32 * P.p ^ 13) * n ^ 26 := by ring
        _ < (19683 * n ^ 4) * n ^ 26 := Nat.mul_lt_mul_of_pos_right hp13_lt (pow_pos hperf.2 26)
        _ = 19683 * (n ^ 15) ^ 2 := by ring
        _ ≤ (32 * 54 ^ 13) * (n ^ 15) ^ 2 := Nat.mul_le_mul_right _ hcoef
    exact Nat.lt_of_mul_lt_mul_left hmul
  have _ := her1
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h52

/-- **Subcase `M₀ = 0, 2 ≤ M₁`**:
Multiplying the `mod r` `Φ₅`-resultants over `T₁` gives `p ^ 2 ≤ 31 ^ 4 * R₁ ^ 7`,
combining with `hbase` and Brauer to yield `(radical n) ^ 92 < n ^ 53` and `(radical n) ^ 26 < n ^ 15`. -/
private theorem h1_e2_M1_ge_two_rad26_lt_n15 {n q R₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he2 : P.m.factorization q = 2) (hq7 : 7 ≤ q) (hp_dvd : P.p ∣ σ 1 (q ^ 4))
    (hR1_pos : 0 < R₁) (hq4R1_le : q ^ 4 * R₁ ≤ P.index)
    (hp2_R1 : P.p ^ 2 ≤ 31 ^ 4 * R₁ ^ 7) :
    (radical n) ^ 26 < n ^ 15 := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have h2n := (alpha_one_eqs_phi5 P hα1).2.2.2.2
  have hp2q4R1 : P.p ^ 2 * q ^ 4 * R₁ < 2 * n := by
    calc
      P.p ^ 2 * q ^ 4 * R₁ = P.p * P.p * (q ^ 4 * R₁) := by ring
      _ < P.p * (P.p + 1) * (q ^ 4 * R₁) :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) P.hp_prime.pos) (by positivity)
      _ ≤ P.p * (P.p + 1) * P.index := Nat.mul_le_mul_left _ hq4R1_le
      _ = 2 * n := h2n.symm
  have h6p : 6 * P.p < 7 * q ^ 4 := by
    have hp_le : P.p ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
      rw [← sigma_one_prime_four_phi5 hq_prime]
      exact Nat.le_of_dvd (sigma_prime_pow_pos_phi5 hq_prime 4) hp_dvd
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 hp_le) (six_mul_phi5_lt_seven_mul_pow4 hq7)
  have hp23 : 6 ^ 7 * P.p ^ 23 < 7 ^ 7 * 31 ^ 4 * 2 ^ 7 * n ^ 7 := by
    have h7_p := Nat.pow_lt_pow_left h6p (by decide : 7 ≠ 0)
    have h7_n := Nat.pow_lt_pow_left hp2q4R1 (by decide : 7 ≠ 0)
    have hmul : (q ^ 28 * R₁ ^ 7) * (6 ^ 7 * P.p ^ 23) <
        (q ^ 28 * R₁ ^ 7) * (7 ^ 7 * 31 ^ 4 * 2 ^ 7 * n ^ 7) := by
      calc
        (q ^ 28 * R₁ ^ 7) * (6 ^ 7 * P.p ^ 23)
          = (6 * P.p) ^ 7 * (P.p ^ 2 * q ^ 4 * R₁) ^ 7 * P.p ^ 2 := by ring
        _ ≤ (6 * P.p) ^ 7 * (P.p ^ 2 * q ^ 4 * R₁) ^ 7 * (31 ^ 4 * R₁ ^ 7) :=
            Nat.mul_le_mul_left _ hp2_R1
        _ < (7 * q ^ 4) ^ 7 * (2 * n) ^ 7 * (31 ^ 4 * R₁ ^ 7) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h7_p h7_n) (by positivity)
        _ = (q ^ 28 * R₁ ^ 7) * (7 ^ 7 * 31 ^ 4 * 2 ^ 7 * n ^ 7) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h486 := brauer_phi5_486_rad4_lt hodd hperf P hα1 hq_mem he2 hq7 hp_dvd
  have hrad92 : (radical n) ^ 92 < n ^ 53 := by
    have h23 := Nat.pow_lt_pow_left h486 (by decide : 23 ≠ 0)
    -- Symbolic comparison: `7 ^ 30 * 31 ^ 4 * 2 ^ 7 ≤ 486 ^ 23 * 6 ^ 7` (no huge `norm_num`!)
    have hcoef : 7 ^ 23 * (7 ^ 7 * 31 ^ 4 * 2 ^ 7) ≤ 6 ^ 7 * 486 ^ 23 := by
      have h7_le : 7 ^ 30 ≤ 486 ^ 15 := by
        have h1 : 7 ^ 2 ≤ 486 := by decide
        calc
          7 ^ 30 = (7 ^ 2) ^ 15 := by ring
          _ ≤ 486 ^ 15 := Nat.pow_le_pow_left h1 15
      have h31_le : 31 ^ 4 ≤ 486 ^ 4 := Nat.pow_le_pow_left (by decide) 4
      have h2_le : 2 ^ 7 ≤ 6 ^ 7 := Nat.pow_le_pow_left (by decide) 7
      have h486_le : 486 ^ 19 ≤ 486 ^ 23 := Nat.pow_le_pow_right (by decide) (by decide)
      calc
        7 ^ 23 * (7 ^ 7 * 31 ^ 4 * 2 ^ 7) = 2 ^ 7 * (7 ^ 30 * 31 ^ 4) := by ring
        _ ≤ 6 ^ 7 * (486 ^ 15 * 486 ^ 4) :=
            Nat.mul_le_mul h2_le (Nat.mul_le_mul h7_le h31_le)
        _ = 6 ^ 7 * 486 ^ 19 := by ring
        _ ≤ 6 ^ 7 * 486 ^ 23 := Nat.mul_le_mul_left _ h486_le
    have hmul : (6 ^ 7 * 486 ^ 23) * (radical n) ^ 92 < (6 ^ 7 * 486 ^ 23) * n ^ 53 := by
      calc
        (6 ^ 7 * 486 ^ 23) * (radical n) ^ 92 = 6 ^ 7 * (486 * (radical n) ^ 4) ^ 23 := by ring
        _ < 6 ^ 7 * (7 * P.p * n ^ 2) ^ 23 := Nat.mul_lt_mul_of_pos_left h23 (by positivity)
        _ = 7 ^ 23 * (6 ^ 7 * P.p ^ 23) * n ^ 46 := by ring
        _ < 7 ^ 23 * (7 ^ 7 * 31 ^ 4 * 2 ^ 7 * n ^ 7) * n ^ 46 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp23 (by positivity))
              (pow_pos hperf.2 46)
        _ = (7 ^ 23 * (7 ^ 7 * 31 ^ 4 * 2 ^ 7)) * n ^ 53 := by ring
        _ ≤ (6 ^ 7 * 486 ^ 23) * n ^ 53 := Nat.mul_le_mul_right _ hcoef
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- `53 / 92 < 15 / 26` (`53 * 13 = 689 < 690 = 15 * 46`)
  have hpow : ((radical n) ^ 26) ^ 46 < (n ^ 15) ^ 46 := by
    have h13 := Nat.pow_lt_pow_left hrad92 (by decide : 13 ≠ 0)
    have hn_le : n ^ 689 ≤ n ^ 690 := pow_le_pow_right₀ hperf.2 (show 689 ≤ 690 by decide)
    calc
      ((radical n) ^ 26) ^ 46 = ((radical n) ^ 92) ^ 13 := by
          rw [← pow_mul, ← pow_mul]
      _ < (n ^ 53) ^ 13 := h13
      _ = n ^ 689 := by rw [← pow_mul]
      _ ≤ n ^ 690 := hn_le
      _ = (n ^ 15) ^ 46 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 46 (Nat.zero_le _) hpow

/-- Pure-`decide` symbolic comparison for Subcase `M₁ = 1, M₂ = 3` (zero huge `norm_num`). -/
private theorem symbolic_coef_M1_1_M2_3 :
    7 ^ 91 * (7 ^ 28 * 31 ^ 14 * 2 ^ 28 * 4000000 ^ 21 * 3 ^ 70) ≤
      6 ^ 28 * 5 ^ 70 * 486 ^ 91 := by
  have h7 : 7 ^ 119 ≤ 3 ^ 216 := by
    have h1 : 7 ^ 5 ≤ 3 ^ 9 := by decide
    have h2 : (7 ^ 5) ^ 24 ≤ (3 ^ 9) ^ 24 := Nat.pow_le_pow_left h1 24
    have h3 : 7 ^ 119 ≤ 7 ^ 120 := Nat.pow_le_pow_right (by decide) (by decide)
    calc 7 ^ 119 ≤ 7 ^ 120 := h3
      _ = (7 ^ 5) ^ 24 := by ring
      _ ≤ (3 ^ 9) ^ 24 := h2
      _ = 3 ^ 216 := by ring
  have h31 : 31 ^ 14 ≤ 3 ^ 49 := by
    have h1 : 31 ^ 2 ≤ 3 ^ 7 := by decide
    calc 31 ^ 14 = (31 ^ 2) ^ 7 := by ring
      _ ≤ (3 ^ 7) ^ 7 := Nat.pow_le_pow_left h1 7
      _ = 3 ^ 49 := by ring
  have h2 : 2 ^ 77 ≤ 3 ^ 52 := by
    have h1 : 2 ^ 3 ≤ 3 ^ 2 := by decide
    have h2' : 2 ^ 77 ≤ 2 ^ 78 := Nat.pow_le_pow_right (by decide) (by decide)
    calc 2 ^ 77 ≤ 2 ^ 78 := h2'
      _ = (2 ^ 3) ^ 26 := by ring
      _ ≤ (3 ^ 2) ^ 26 := Nat.pow_le_pow_left h1 26
      _ = 3 ^ 52 := by ring
  have h5 : 5 ^ 56 ≤ 3 ^ 84 := by
    have h1 : 5 ^ 2 ≤ 3 ^ 3 := by decide
    calc 5 ^ 56 = (5 ^ 2) ^ 28 := by ring
      _ ≤ (3 ^ 3) ^ 28 := Nat.pow_le_pow_left h1 28
      _ = 3 ^ 84 := by ring
  have hcore : 7 ^ 119 * 31 ^ 14 * 2 ^ 77 * 5 ^ 56 ≤ 3 ^ 413 := by
    calc
      7 ^ 119 * 31 ^ 14 * 2 ^ 77 * 5 ^ 56
        ≤ 3 ^ 216 * 3 ^ 49 * 3 ^ 52 * 3 ^ 84 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h7 h31) h2) h5
      _ = 3 ^ 401 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 3 ^ 413 := pow_le_pow_right₀ (by decide) (show 401 ≤ 413 by decide)
  have hfac_L : 7 ^ 91 * (7 ^ 28 * 31 ^ 14 * 2 ^ 28 * 4000000 ^ 21 * 3 ^ 70) =
      (2 ^ 119 * 5 ^ 70 * 3 ^ 70) * (7 ^ 119 * 31 ^ 14 * 2 ^ 77 * 5 ^ 56) := by
    have h4m : 4000000 ^ 21 = 2 ^ 168 * 5 ^ 126 := by
      have : 4000000 = 2 ^ 8 * 5 ^ 6 := by decide
      rw [this, mul_pow, ← pow_mul, ← pow_mul]
    rw [h4m]
    have h7s : 7 ^ 91 * 7 ^ 28 = 7 ^ 119 := by rw [← pow_add]
    have h2s : 2 ^ 28 * 2 ^ 168 = 2 ^ 119 * 2 ^ 77 := by rw [← pow_add, ← pow_add]
    have h5s : 5 ^ 126 = 5 ^ 70 * 5 ^ 56 := by rw [← pow_add]
    calc
      7 ^ 91 * (7 ^ 28 * 31 ^ 14 * 2 ^ 28 * (2 ^ 168 * 5 ^ 126) * 3 ^ 70)
        = (7 ^ 91 * 7 ^ 28) * 31 ^ 14 * (2 ^ 28 * 2 ^ 168) * 5 ^ 126 * 3 ^ 70 := by ring
      _ = 7 ^ 119 * 31 ^ 14 * (2 ^ 119 * 2 ^ 77) * (5 ^ 70 * 5 ^ 56) * 3 ^ 70 := by
          rw [h7s, h2s, h5s]
      _ = (2 ^ 119 * 5 ^ 70 * 3 ^ 70) * (7 ^ 119 * 31 ^ 14 * 2 ^ 77 * 5 ^ 56) := by ring
  have hfac_R : 6 ^ 28 * 5 ^ 70 * 486 ^ 91 = (2 ^ 119 * 5 ^ 70 * 3 ^ 70) * 3 ^ 413 := by
    have h486 : 486 ^ 91 = 2 ^ 91 * 3 ^ 455 := by
      have : 486 = 2 * 3 ^ 5 := by decide
      rw [this, mul_pow, ← pow_mul]
    have h6 : 6 ^ 28 = 2 ^ 28 * 3 ^ 28 := by
      have : 6 = 2 * 3 := by decide
      rw [this, mul_pow]
    have h2s : 2 ^ 28 * 2 ^ 91 = 2 ^ 119 := by rw [← pow_add]
    have h3s : 3 ^ 28 * 3 ^ 455 = 3 ^ 70 * 3 ^ 413 := by rw [← pow_add, ← pow_add]
    rw [h486, h6]
    generalize h3a : 3 ^ 455 = a at h3s ⊢
    generalize h3b : 3 ^ 413 = b at h3s ⊢
    calc
      2 ^ 28 * 3 ^ 28 * 5 ^ 70 * (2 ^ 91 * a)
        = (2 ^ 28 * 2 ^ 91) * 5 ^ 70 * (3 ^ 28 * a) := by ring
      _ = 2 ^ 119 * 5 ^ 70 * (3 ^ 70 * b) := by rw [h2s, h3s]
      _ = (2 ^ 119 * 5 ^ 70 * 3 ^ 70) * b := by ring
  rw [hfac_L, hfac_R]
  exact Nat.mul_le_mul_left _ hcore

/-- **Subcase `M₀ = 0, M₁ = 1, M₂ = 3`**:
Couples `p ≤ 31 * R₁ ^ 7`, `p ^ 9 ≤ 4000000 ^ 3 * R₂ ^ 20`, `5 * (R₁ * R₂ ^ 2) ≤ 3 * p`,
`hbase`, and Brauer `486 * (radical n) ^ 4 < 7 * p * n ^ 2` to yield `(radical n) ^ 26 < n ^ 15`
with constant `1`! -/
private theorem h1_e2_M1_eq_one_M2_eq_three_rad26_lt_n15 {n q R₁ R₂ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he2 : P.m.factorization q = 2) (hq7 : 7 ≤ q)
    (hp_dvd : P.p ∣ σ 1 (q ^ 4))
    (hR1_pos : 0 < R₁) (hq4R1_le : q ^ 4 * R₁ ≤ P.index)
    (hR1_bd : P.p ≤ 31 * R₁ ^ 7) (hR2_bd : P.p ^ 9 ≤ 4000000 ^ 3 * R₂ ^ 20)
    (hh_bd : 2 * (R₁ * R₂ ^ 2) ≤ P.p + 1) :
    (radical n) ^ 26 < n ^ 15 := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have h2n := (alpha_one_eqs_phi5 P hα1).2.2.2.2
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h5_bd : 5 * (R₁ * R₂ ^ 2) ≤ 3 * P.p := by omega
  -- Step 1: `5 ^ 70 * P.p ^ 3 ≤ 31 ^ 10 * 4000000 ^ 21 * 3 ^ 70`
  have hp3_bd : 5 ^ 70 * P.p ^ 3 ≤ 31 ^ 10 * 4000000 ^ 21 * 3 ^ 70 := by
    have h10 := Nat.pow_le_pow_left hR1_bd 10
    have h7 := Nat.pow_le_pow_left hR2_bd 7
    have h70 := Nat.pow_le_pow_left h5_bd 70
    have hmul : P.p ^ 70 * (5 ^ 70 * P.p ^ 3) ≤
        P.p ^ 70 * (31 ^ 10 * 4000000 ^ 21 * 3 ^ 70) := by
      calc
        P.p ^ 70 * (5 ^ 70 * P.p ^ 3) = 5 ^ 70 * (P.p ^ 10 * (P.p ^ 9) ^ 7) := by ring
        _ ≤ 5 ^ 70 * ((31 * R₁ ^ 7) ^ 10 * (4000000 ^ 3 * R₂ ^ 20) ^ 7) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h10 h7)
        _ = 31 ^ 10 * 4000000 ^ 21 * (5 * (R₁ * R₂ ^ 2)) ^ 70 := by ring
        _ ≤ 31 ^ 10 * 4000000 ^ 21 * (3 * P.p) ^ 70 := Nat.mul_le_mul_left _ h70
        _ = P.p ^ 70 * (31 ^ 10 * 4000000 ^ 21 * 3 ^ 70) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos P.hp_prime.pos 70)
  -- Step 2: `6 ^ 7 * P.p ^ 22 < 7 ^ 7 * 31 * 2 ^ 7 * n ^ 7`
  have hp22_lt : 6 ^ 7 * P.p ^ 22 < 7 ^ 7 * 31 * 2 ^ 7 * n ^ 7 := by
    have hp2q4R1 : P.p ^ 2 * q ^ 4 * R₁ < 2 * n := by
      calc
        P.p ^ 2 * q ^ 4 * R₁ = P.p * P.p * (q ^ 4 * R₁) := by ring
        _ < P.p * (P.p + 1) * (q ^ 4 * R₁) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) P.hp_prime.pos) (by positivity)
        _ ≤ P.p * (P.p + 1) * P.index := Nat.mul_le_mul_left _ hq4R1_le
        _ = 2 * n := h2n.symm
    have h6p : 6 * P.p < 7 * q ^ 4 := by
      have hp_le : P.p ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
        rw [← sigma_one_prime_four_phi5 hq_prime]
        exact Nat.le_of_dvd (sigma_prime_pow_pos_phi5 hq_prime 4) hp_dvd
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 hp_le) (six_mul_phi5_lt_seven_mul_pow4 hq7)
    have h7_p := Nat.pow_lt_pow_left h6p (by decide : 7 ≠ 0)
    have h7_n := Nat.pow_lt_pow_left hp2q4R1 (by decide : 7 ≠ 0)
    have hmul : (q ^ 28 * R₁ ^ 7) * (6 ^ 7 * P.p ^ 22) <
        (q ^ 28 * R₁ ^ 7) * (7 ^ 7 * 31 * 2 ^ 7 * n ^ 7) := by
      calc
        (q ^ 28 * R₁ ^ 7) * (6 ^ 7 * P.p ^ 22)
          = (6 * P.p) ^ 7 * (P.p ^ 2 * q ^ 4 * R₁) ^ 7 * P.p := by ring
        _ ≤ (6 * P.p) ^ 7 * (P.p ^ 2 * q ^ 4 * R₁) ^ 7 * (31 * R₁ ^ 7) :=
            Nat.mul_le_mul_left _ hR1_bd
        _ < (7 * q ^ 4) ^ 7 * (2 * n) ^ 7 * (31 * R₁ ^ 7) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h7_p h7_n) (by positivity)
        _ = (q ^ 28 * R₁ ^ 7) * (7 ^ 7 * 31 * 2 ^ 7 * n ^ 7) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Step 3: Combine `(p^22)^4 * p^3` with Brauer `(486 * rad^4 < 7 * p * n^2)^91`
  have hp91_lt : 6 ^ 28 * 5 ^ 70 * P.p ^ 91 <
      (7 ^ 28 * 31 ^ 14 * 2 ^ 28 * 4000000 ^ 21 * 3 ^ 70) * n ^ 28 := by
    have h4 := Nat.pow_lt_pow_left hp22_lt (by decide : 4 ≠ 0)
    calc
      6 ^ 28 * 5 ^ 70 * P.p ^ 91 = (6 ^ 7 * P.p ^ 22) ^ 4 * (5 ^ 70 * P.p ^ 3) := by ring
      _ ≤ (6 ^ 7 * P.p ^ 22) ^ 4 * (31 ^ 10 * 4000000 ^ 21 * 3 ^ 70) :=
          Nat.mul_le_mul_left _ hp3_bd
      _ < (7 ^ 7 * 31 * 2 ^ 7 * n ^ 7) ^ 4 * (31 ^ 10 * 4000000 ^ 21 * 3 ^ 70) :=
          Nat.mul_lt_mul_of_pos_right h4 (by positivity)
      _ = (7 ^ 28 * 31 ^ 14 * 2 ^ 28 * 4000000 ^ 21 * 3 ^ 70) * n ^ 28 := by ring
  have h486 := brauer_phi5_486_rad4_lt hodd hperf P hα1 hq_mem he2 hq7 hp_dvd
  have hpow14 : ((radical n) ^ 26) ^ 14 < (n ^ 15) ^ 14 := by
    have h91 := Nat.pow_lt_pow_left h486 (by decide : 91 ≠ 0)
    have hmul : (6 ^ 28 * 5 ^ 70 * 486 ^ 91) * ((radical n) ^ 26) ^ 14 <
        (6 ^ 28 * 5 ^ 70 * 486 ^ 91) * (n ^ 15) ^ 14 := by
      calc
        (6 ^ 28 * 5 ^ 70 * 486 ^ 91) * ((radical n) ^ 26) ^ 14
          = 6 ^ 28 * 5 ^ 70 * (486 * (radical n) ^ 4) ^ 91 := by ring
        _ < 6 ^ 28 * 5 ^ 70 * (7 * P.p * n ^ 2) ^ 91 :=
            Nat.mul_lt_mul_of_pos_left h91 (by positivity)
        _ = 7 ^ 91 * (6 ^ 28 * 5 ^ 70 * P.p ^ 91) * n ^ 182 := by ring
        _ < 7 ^ 91 * ((7 ^ 28 * 31 ^ 14 * 2 ^ 28 * 4000000 ^ 21 * 3 ^ 70) * n ^ 28) * n ^ 182 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp91_lt (by positivity))
              (pow_pos hperf.2 182)
        _ = (7 ^ 91 * (7 ^ 28 * 31 ^ 14 * 2 ^ 28 * 4000000 ^ 21 * 3 ^ 70)) * (n ^ 15) ^ 14 := by ring
        _ ≤ (6 ^ 28 * 5 ^ 70 * 486 ^ 91) * (n ^ 15) ^ 14 :=
            Nat.mul_le_mul_right _ symbolic_coef_M1_1_M2_3
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact lt_of_pow_lt_pow_left₀ 14 (Nat.zero_le _) hpow14

private theorem five_not_dvd_phi3 (r : ℕ) : ¬ (5 ∣ r ^ 2 + r + 1) := by
  intro h
  have hmod : (r ^ 2 + r + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
  have hrm : r % 5 < 5 := Nat.mod_lt r (by decide)
  have hcalc : (r ^ 2 + r + 1) % 5 = ((r % 5) ^ 2 + r % 5 + 1) % 5 := by
    have hsq : r ^ 2 % 5 = (r % 5) ^ 2 % 5 := Nat.pow_mod r 2 5
    calc
      (r ^ 2 + r + 1) % 5 = ((r ^ 2 + r) % 5 + 1 % 5) % 5 := Nat.add_mod _ _ _
      _ = ((r ^ 2 % 5 + r % 5) % 5 + 1 % 5) % 5 := by rw [Nat.add_mod (r ^ 2)]
      _ = (((r % 5) ^ 2 % 5 + (r % 5) % 5) % 5 + 1 % 5) % 5 := by rw [hsq, Nat.mod_eq_of_lt hrm]
      _ = (((r % 5) ^ 2 + r % 5) % 5 + 1 % 5) % 5 := by rw [← Nat.add_mod ((r % 5) ^ 2)]
      _ = ((r % 5) ^ 2 + r % 5 + 1) % 5 := (Nat.add_mod _ _ _).symm
  rw [hcalc] at hmod
  interval_cases h' : r % 5 <;> norm_num at hmod

private theorem finset_prime_pow_prod_dvd {U : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hpr : ∀ r ∈ U, r.Prime) (hdvd : ∀ r ∈ U, r ^ f r ∣ M) :
    (∏ r ∈ U, r ^ f r) ∣ M := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have ha_dvd : a ^ f a ∣ M := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ r ∈ s, r ^ f r) ∣ M :=
      ih (fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr))
        (fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr))
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : a ≠ r := fun heq ↦ ha (heq ▸ hr)
      exact ((Nat.coprime_primes ha_pr (hpr r (Finset.mem_insert_of_mem hr))).mpr hne).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-! ### Block 4 — Headline Theorems (`15/26` Constant `1` & Blueprint #5 Signature) -/

/-- **[Blueprint #5 — Constant-`1` Unconditional `H1 (e_q ≥ 2)` Breakthrough: `rad(n) ^ 26 < n ^ 15`]**:
For EVERY odd perfect number `n = p * m ^ 2` in branch `H1` (`q ∈ m.primeFactors`,
`2 ≤ m.factorization q`, `p ∣ σ 1 (q ^ (2 * m.factorization q))`), we unconditionally have
`(Assumptions.radical n) ^ 26 < n ^ 15` (crushing `7/12 = 0.5833` to `15/26 = 0.5769` with
strict constant `1`!). -/
theorem odd_perfect_branch_H1_radical_pow_26_lt_pow_15
    (n p m q : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hq_mem : q ∈ m.primeFactors)
    (hp_dvd : p ∣ σ 1 (q ^ (2 * m.factorization q)))
    (he2 : 2 ≤ m.factorization q) :
    (Assumptions.radical n) ^ 26 < n ^ 15 := by
  obtain ⟨P, hPp, hPα, hPm⟩ := exists_params_of_alpha_one_phi5 hodd hperf hp hcop hn
  have hqP : q ∈ P.m.primeFactors := hPm.symm ▸ hq_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqP
  have hq_odd : Odd q := odd_of_dvd_odd_phi5 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqP) (by decide)) _)
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  set e : ℕ := P.m.factorization q
  have he_ge2 : 2 ≤ e := by dsimp only [e]; rw [hPm]; exact he2
  have hp_dvdP : P.p ∣ σ 1 (q ^ (2 * e)) := by dsimp only [e]; rw [hPp, hPm]; exact hp_dvd
  -- Branch A: `e ≥ 3` → `(radical n) ^ 9 < n ^ 5` via `RadicalRegimeCore` → `rad^26 < n^15`
  by_cases he3 : 3 ≤ e
  · have h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q) := by
      have hp_le := Nat.le_of_dvd (sigma_prime_pow_pos_phi5 hq_prime (2 * e)) hp_dvdP
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le)
        (two_mul_sigma_lt_three_mul_phi5 hq_prime hq3 (2 * e))
    have hrad9 : (radical n) ^ 9 < n ^ 5 :=
      (odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two n hodd hperf P hPα hqP
        h2p_lt he_ge2).2 he3
    exact rad26_of_rad9_lt_n5 hperf.2 hrad9
  -- Branch B: `e = 2`
  have he_eq2 : e = 2 := by omega
  have hp_dvd4 : P.p ∣ σ 1 (q ^ 4) := by simpa only [he_eq2] using hp_dvdP
  have hq_ne3 : q ≠ 3 := fun h3 ↦
    no_odd_perfect_H1_e2_q_eq_three P.hp_prime P.hp4 (h3 ▸ hp_dvd4)
  have hq5 : 5 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  obtain ⟨hn1, hp1, hm2, hσm, h2n⟩ := alpha_one_eqs_phi5 P hPα
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  -- Subbranch B1: `f_q ≥ 1` (`q ∣ (p + 1) / 2`) → `11/20` → `15/26`
  by_cases hq_h : q ∣ P.s * P.v ^ 2
  · have hq_div2 : q ∣ (p + 1) / 2 := by
      have : (p + 1) / 2 = P.s * P.v ^ 2 := by omega
      rwa [this]
    have h20 := odd_perfect_branch_H1_f_ge_one_radical_pow_20_lt_pow_11 n p m q hodd hperf hp hcop
      hn hq_mem he2 hp_dvd hq_div2
    exact rad26_of_rad20_lt_n11 hperf.2 h20
  -- Subbranch B2: `f_q = 0` (`¬ (q ∣ h)`)
  set S : Finset ℕ := P.m.primeFactors.erase q
  -- Subbranch B2a: `b₂ ≥ 1` (some `s ∈ S` with `2 ≤ e_s` has `q ∣ σ(s^(2e_s))`)
  by_cases hb2 : ∃ s ∈ S, 2 ≤ P.m.factorization s ∧ q ∣ σ 1 (s ^ (2 * P.m.factorization s))
  · obtain ⟨s, hs_S, hes2, hq_dvd_s⟩ := hb2
    exact (h1_e2_b2_ge_one_rad26_lt_n15 hodd hperf P hPα hqP he_eq2 hp_dvd4
      (Finset.mem_of_mem_erase hs_S) (Finset.mem_erase.mp hs_S).1 hes2 hq_dvd_s).2
  -- Subbranch B2b: `b₂ = 0` (every `r ∈ S` with `q ∣ σ(r^(2e_r))` has `e_r = 1`)
  have hb2' : ∀ s ∈ S, 2 ≤ P.m.factorization s → ¬ (q ∣ σ 1 (s ^ (2 * P.m.factorization s))) :=
    fun s hs h2 hd ↦ hb2 ⟨s, hs, h2, hd⟩
  set T : Finset ℕ := S.filter (fun r ↦ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
  have hT_e1 : ∀ r ∈ T, P.m.factorization r = 1 := by
    intro r hr
    have hr_S : r ∈ S := (Finset.mem_filter.mp hr).1
    have hr_m : r ∈ P.m.primeFactors := Finset.mem_of_mem_erase hr_S
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hge1 : 1 ≤ P.m.factorization r :=
      (hr_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
    have : ¬ (2 ≤ P.m.factorization r) := fun h2 ↦ hb2' r hr_S h2 (Finset.mem_filter.mp hr).2
    omega
  have hT_props : ∀ r ∈ T, r ∈ P.m.primeFactors ∧ r ≠ q ∧ r.Prime ∧ Odd r ∧ 3 ≤ r ∧
      P.m.factorization r = 1 ∧ q ∣ r ^ 2 + r + 1 := by
    intro r hr
    have hr_S : r ∈ S := (Finset.mem_filter.mp hr).1
    have hr_m : r ∈ P.m.primeFactors := Finset.mem_of_mem_erase hr_S
    have hr_ne : r ≠ q := (Finset.mem_erase.mp hr_S).1
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hr_odd : Odd r := odd_of_dvd_odd_phi5 hodd (by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hr_m) (by decide)) _)
    have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have he1 : P.m.factorization r = 1 := hT_e1 r hr
    have hq_r : q ∣ r ^ 2 + r + 1 := by
      have h := (Finset.mem_filter.mp hr).2
      rwa [he1, mul_one, sigma_one_prime_sq_phi5 hr_p] at h
    exact ⟨hr_m, hr_ne, hr_p, hr_odd, hr3, he1, hq_r⟩
  -- Compute exact `q`-valuation sum: `∑ r ∈ T, (r ^ 2 + r + 1).factorization q = 4`
  set k : ℕ := σ 1 (q ^ 4) / P.p
  have hk_eq : k * P.p = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [← sigma_one_prime_four_phi5 hq_prime]; exact Nat.div_mul_cancel hp_dvd4
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hkp
    · rw [h0, zero_mul] at hk_eq; omega
    · exact hkp
  have hfq2 : P.m.factorization q = 2 := he_eq2
  have hidx_eq : P.index = k * ∏ s ∈ S, σ 1 (s ^ (2 * P.m.factorization s)) := by
    have hσm_prod : σ 1 (P.m ^ 2) =
        σ 1 (q ^ 4) * ∏ s ∈ S, σ 1 (s ^ (2 * P.m.factorization s)) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
        Nat.primeFactors_pow P.m (by decide)]
      have hcongr : ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (P.m ^ 2).factorization s) =
          ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) :=
        Finset.prod_congr rfl fun s _ ↦ by
          rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
      rw [hcongr, ← Finset.mul_prod_erase P.m.primeFactors
        (fun s ↦ σ 1 (s ^ (2 * P.m.factorization s))) hqP, hfq2]
    have hmul : P.p * P.index = P.p * (k * ∏ s ∈ S, σ 1 (s ^ (2 * P.m.factorization s))) := by
      calc
        P.p * P.index = σ 1 (P.m ^ 2) := hσm.symm
        _ = σ 1 (q ^ 4) * ∏ s ∈ S, σ 1 (s ^ (2 * P.m.factorization s)) := hσm_prod
        _ = (k * P.p) * ∏ s ∈ S, σ 1 (s ^ (2 * P.m.factorization s)) := by
            rw [sigma_one_prime_four_phi5 hq_prime, ← hk_eq]
        _ = P.p * (k * ∏ s ∈ S, σ 1 (s ^ (2 * P.m.factorization s))) := by ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hidx_fq : P.index.factorization q = 4 := by
    have h1 : (P.m ^ 2).factorization q =
        (P.s * P.v ^ 2).factorization q + P.index.factorization q := by
      rw [hm2, Nat.factorization_mul hh_pos.ne' hidx_pos.ne', add_apply]
    have h2 : (P.m ^ 2).factorization q = 4 := by
      rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hfq2]
    have h3 : (P.s * P.v ^ 2).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_h
    omega
  have hS_pos : ∀ s ∈ S, σ 1 (s ^ (2 * P.m.factorization s)) ≠ 0 := fun s hs ↦
    (sigma_prime_pow_pos_phi5 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hs)) _).ne'
  have hsum_T : ∑ r ∈ T, (r ^ 2 + r + 1).factorization q = 4 := by
    have hk_q0 : k.factorization q = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun hqk ↦ ?_
      have hcop_qσ := coprime_prime_sigma_one_prime_pow hq_prime 4
      rw [sigma_one_prime_four_phi5 hq_prime, ← hk_eq] at hcop_qσ
      exact hq_prime.not_dvd_one
        (by rw [← hcop_qσ.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_left hqk P.p))
    have hprod_ne0 : (∏ s ∈ S, σ 1 (s ^ (2 * P.m.factorization s))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hS_pos
    have h1 : 4 = ∑ s ∈ S, (σ 1 (s ^ (2 * P.m.factorization s))).factorization q := by
      rw [← hidx_fq, hidx_eq, Nat.factorization_mul (by omega) hprod_ne0, add_apply, hk_q0,
        zero_add, Nat.factorization_prod_apply hS_pos]
    have h2 : ∑ s ∈ S, (σ 1 (s ^ (2 * P.m.factorization s))).factorization q =
        ∑ r ∈ T, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S) fun s hsS hsT ↦ ?_
      have hndvd : ¬ (q ∣ σ 1 (s ^ (2 * P.m.factorization s))) := fun hd ↦
        hsT (Finset.mem_filter.mpr ⟨hsS, hd⟩)
      exact Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [h1, h2]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨_, _, hr_p, _, _, he1, _⟩ := hT_props r hr
    rw [he1, mul_one, sigma_one_prime_sq_phi5 hr_p]
  -- Deduce `7 ≤ q` since `T.Nonempty` and `5 ∤ r ^ 2 + r + 1`
  have hT_nonempty : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_T
    omega
  have hq7 : 7 ≤ q := by
    obtain ⟨r₀, hr₀⟩ := hT_nonempty
    have hq_r0 := (hT_props r₀ hr₀).2.2.2.2.2.2
    have hq_ne5 : q ≠ 5 := fun h5 ↦ five_not_dvd_phi3 r₀ (h5 ▸ hq_r0)
    have := Nat.odd_iff.mp hq_odd
    omega
  -- Partition `T` into `T₀, T₁, T₂` by `h.factorization r ∈ {0, 1, 2}`
  set T₀ : Finset ℕ := T.filter (fun r ↦ (P.s * P.v ^ 2).factorization r = 0)
  set T₁ : Finset ℕ := T.filter (fun r ↦ (P.s * P.v ^ 2).factorization r = 1)
  set T₂ : Finset ℕ := T.filter (fun r ↦ (P.s * P.v ^ 2).factorization r = 2)
  have hT_val_le2 : ∀ r ∈ T, (P.s * P.v ^ 2).factorization r ≤ 2 := by
    intro r hr
    obtain ⟨_, _, _, _, _, he1, _⟩ := hT_props r hr
    have hle : (P.s * P.v ^ 2).factorization r ≤ (P.m ^ 2).factorization r :=
      (Nat.factorization_le_iff_dvd hh_pos.ne' (pow_ne_zero 2 hm_pos.ne')).mpr
        ⟨P.index, hm2⟩ r
    rw [Nat.factorization_pow] at hle
    simp only [smul_apply, smul_eq_mul, he1, mul_one] at hle
    exact hle
  -- Subbranch B2b-i: `T₀.Nonempty` (`M₀ ≥ 1`) → `rad^26 < n^15`
  by_cases hT0 : T₀.Nonempty
  · obtain ⟨r, hr⟩ := hT0
    have hrT : r ∈ T := (Finset.mem_filter.mp hr).1
    have hval0 : (P.s * P.v ^ 2).factorization r = 0 := (Finset.mem_filter.mp hr).2
    obtain ⟨hr_m, hr_ne, hr_p, _, _, he1, hq_r⟩ := hT_props r hrT
    have hr_ndvd_h : ¬ (r ∣ P.s * P.v ^ 2) := fun hd ↦ by
      have := (hr_p.dvd_iff_one_le_factorization hh_pos.ne').mp hd; omega
    exact h1_e2_M0_ge_one_rad26_lt_n15 hodd hperf P hPα hqP he_eq2 hp_dvd4 hq_h
      hr_m hr_ne he1 hr_ndvd_h hq_r
  -- Now `T₀ = ∅`, so `T = T₁ ∪ T₂` disjointly, hence `M₁ + M₂ = 4`
  have hT0_emp : T₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT0
  have hdisj12 : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1 := (Finset.mem_filter.mp hr1).2
    have h2 := (Finset.mem_filter.mp hr2).2
    omega
  have hunion12 : T₁ ∪ T₂ = T := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, T₁, T₂]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      have hle2 := hT_val_le2 r hr
      have hne0 : (P.s * P.v ^ 2).factorization r ≠ 0 := fun h0 ↦ by
        have : r ∈ T₀ := Finset.mem_filter.mpr ⟨hr, h0⟩
        rw [hT0_emp] at this; exact Finset.notMem_empty r this
      have h12 : (P.s * P.v ^ 2).factorization r = 1 ∨ (P.s * P.v ^ 2).factorization r = 2 := by
        omega
      rcases h12 with h1 | h2
      · exact Or.inl ⟨hr, h1⟩
      · exact Or.inr ⟨hr, h2⟩
  set M₁ : ℕ := ∑ r ∈ T₁, (r ^ 2 + r + 1).factorization q
  set M₂ : ℕ := ∑ r ∈ T₂, (r ^ 2 + r + 1).factorization q
  have hM12 : M₁ + M₂ = 4 := by
    dsimp only [M₁, M₂]
    rw [← Finset.sum_union hdisj12, hunion12, hsum_T]
  -- Useful divisibilities for `R₁ = ∏ r ∈ T₁, r` and `R₂ = ∏ r ∈ T₂, r`
  set R₁ : ℕ := ∏ r ∈ T₁, r
  set R₂ : ℕ := ∏ r ∈ T₂, r
  have hR1_pos : 0 < R₁ := Finset.prod_pos fun r hr ↦
    (hT_props r (Finset.mem_filter.mp hr).1).2.2.1.pos
  have hR2_pos : 0 < R₂ := Finset.prod_pos fun r hr ↦
    (hT_props r (Finset.mem_filter.mp hr).1).2.2.1.pos
  have hq4R1_le : q ^ 4 * R₁ ≤ P.index := by
    have hq4_dvd : q ^ 4 ∣ P.index :=
      (hq_prime.pow_dvd_iff_le_factorization hidx_pos.ne').mpr (by omega)
    have hR1_dvd : R₁ ∣ P.index := by
      have h1 : (∏ r ∈ T₁, r ^ 1) ∣ P.index := by
        refine finset_prime_pow_prod_dvd
          (fun r hr ↦ (hT_props r (Finset.mem_filter.mp hr).1).2.2.1) fun r hr ↦ ?_
        have hrT := (Finset.mem_filter.mp hr).1
        have hval1 := (Finset.mem_filter.mp hr).2
        obtain ⟨_, _, hr_p, _, _, he1, _⟩ := hT_props r hrT
        have hidx_r : P.index.factorization r = 1 := by
          have ha : (P.m ^ 2).factorization r =
              (P.s * P.v ^ 2).factorization r + P.index.factorization r := by
            rw [hm2, Nat.factorization_mul hh_pos.ne' hidx_pos.ne', add_apply]
          have hb : (P.m ^ 2).factorization r = 2 := by
            rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, he1, mul_one]
          omega
        exact (hr_p.pow_dvd_iff_le_factorization hidx_pos.ne').mpr (by omega)
      simpa only [pow_one] using h1
    have hcop_qR1 : Nat.Coprime (q ^ 4) R₁ := by
      refine (Nat.Coprime.prod_right fun r hr ↦ ?_).pow_left 4
      obtain ⟨_, hr_ne, hr_p, _, _, _, _⟩ := hT_props r (Finset.mem_filter.mp hr).1
      exact (Nat.coprime_primes hq_prime hr_p).mpr hr_ne.symm
    exact Nat.le_of_dvd hidx_pos (hcop_qR1.mul_dvd_of_dvd_of_dvd hq4_dvd hR1_dvd)
  -- Product of `mod r` resultants over `T₁`: `P.p ^ M₁ ≤ 31 ^ M₁ * R₁ ^ 7`
  have hT1_res : P.p ^ M₁ ≤ 31 ^ M₁ * R₁ ^ 7 := by
    have hprod_le : ∏ r ∈ T₁, P.p ^ ((r ^ 2 + r + 1).factorization q) ≤
        ∏ r ∈ T₁, (31 ^ ((r ^ 2 + r + 1).factorization q) * r ^ 7) := by
      refine Finset.prod_le_prod fun r hr ↦ ?_
      have hrT := (Finset.mem_filter.mp hr).1
      have hval1 := (Finset.mem_filter.mp hr).2
      obtain ⟨_, _, hr_p, _, hr3, _, hq_r⟩ := hT_props r hrT
      set mr : ℕ := (r ^ 2 + r + 1).factorization q
      have hmr1 : 1 ≤ mr := (hq_prime.dvd_iff_one_le_factorization (by positivity)).mp hq_r
      have hmr4 : mr ≤ 4 := by
        have := Finset.single_le_sum (f := fun x ↦ (x ^ 2 + x + 1).factorization q)
          (fun _ _ ↦ Nat.zero_le _) hrT
        omega
      have hqmr_dvd : q ^ mr ∣ r ^ 2 + r + 1 := Nat.ordProj_dvd (r ^ 2 + r + 1) q
      set cr : ℕ := (r ^ 2 + r + 1) / q ^ mr
      have hcr_eq : r ^ 2 + r + 1 = cr * q ^ mr := (Nat.div_mul_cancel hqmr_dvd).symm
      have hcr1 : 1 ≤ cr := by
        rcases Nat.eq_zero_or_pos cr with h0 | hp'
        · rw [h0, zero_mul] at hcr_eq; omega
        · exact hp'
      have hr_dvd_p1 : r ∣ P.p + 1 := by
        have hr_h : r ∣ P.s * P.v ^ 2 :=
          (hr_p.dvd_iff_one_le_factorization hh_pos.ne').mpr (by omega)
        rw [hp1]; exact dvd_mul_of_dvd_right hr_h 2
      exact (phi5_resultant_bound_mod_r hq7 hr3 hk1 hcr1 hmr1 hmr4 hk_eq.symm hcr_eq hr_dvd_p1).le
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow] at hprod_le
    exact hprod_le
  -- Product of unified `mod r^2` resultants over `T₂`: `P.p ^ (3 * M₂) ≤ 4000000 ^ M₂ * R₂ ^ 20`
  have hT2_res : P.p ^ (3 * M₂) ≤ 4000000 ^ M₂ * R₂ ^ 20 := by
    have hprod_le : ∏ r ∈ T₂, P.p ^ (3 * (r ^ 2 + r + 1).factorization q) ≤
        ∏ r ∈ T₂, (4000000 ^ ((r ^ 2 + r + 1).factorization q) * r ^ 20) := by
      refine Finset.prod_le_prod fun r hr ↦ ?_
      have hrT := (Finset.mem_filter.mp hr).1
      have hval2 := (Finset.mem_filter.mp hr).2
      obtain ⟨_, _, hr_p, _, hr3, _, hq_r⟩ := hT_props r hrT
      set mr : ℕ := (r ^ 2 + r + 1).factorization q
      have hmr1 : 1 ≤ mr := (hq_prime.dvd_iff_one_le_factorization (by positivity)).mp hq_r
      have hmr4 : mr ≤ 4 := by
        have := Finset.single_le_sum (f := fun x ↦ (x ^ 2 + x + 1).factorization q)
          (fun _ _ ↦ Nat.zero_le _) hrT
        omega
      have hqmr_dvd : q ^ mr ∣ r ^ 2 + r + 1 := Nat.ordProj_dvd (r ^ 2 + r + 1) q
      set cr : ℕ := (r ^ 2 + r + 1) / q ^ mr
      have hcr_eq : r ^ 2 + r + 1 = cr * q ^ mr := (Nat.div_mul_cancel hqmr_dvd).symm
      have hcr1 : 1 ≤ cr := by
        rcases Nat.eq_zero_or_pos cr with h0 | hp'
        · rw [h0, zero_mul] at hcr_eq; omega
        · exact hp'
      have hr2_dvd_p1 : r ^ 2 ∣ P.p + 1 := by
        have hr2_h : r ^ 2 ∣ P.s * P.v ^ 2 :=
          (hr_p.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
        rw [hp1]; exact dvd_mul_of_dvd_right hr2_h 2
      exact phi5_resultant_bound_mod_r_sq_unified hq7 hr3 hk1 hcr1 hmr1 hmr4 hk_eq.symm
        hcr_eq hr2_dvd_p1
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow] at hprod_le
    exact hprod_le
  -- `h`-budget: `2 * (R₁ * R₂ ^ 2) ≤ P.p + 1`
  have hh_bd : 2 * (R₁ * R₂ ^ 2) ≤ P.p + 1 := by
    have hR1_dvd_h : R₁ ∣ P.s * P.v ^ 2 := by
      have h1 : (∏ r ∈ T₁, r ^ 1) ∣ P.s * P.v ^ 2 :=
        finset_prime_pow_prod_dvd
          (fun r hr ↦ (hT_props r (Finset.mem_filter.mp hr).1).2.2.1) fun r hr ↦ by
            have hr_p := (hT_props r (Finset.mem_filter.mp hr).1).2.2.1
            have hval1 := (Finset.mem_filter.mp hr).2
            exact (hr_p.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
      simpa only [pow_one] using h1
    have hR2_dvd_h : R₂ ^ 2 ∣ P.s * P.v ^ 2 := by
      have h1 : (∏ r ∈ T₂, r ^ 2) ∣ P.s * P.v ^ 2 :=
        finset_prime_pow_prod_dvd
          (fun r hr ↦ (hT_props r (Finset.mem_filter.mp hr).1).2.2.1) fun r hr ↦ by
            have hr_p := (hT_props r (Finset.mem_filter.mp hr).1).2.2.1
            have hval2 := (Finset.mem_filter.mp hr).2
            exact (hr_p.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
      rwa [Finset.prod_pow] at h1
    have hcop12 : Nat.Coprime R₁ (R₂ ^ 2) := by
      refine (Nat.Coprime.prod_left fun r₁ hr₁ ↦ Nat.Coprime.prod_right fun r₂ hr₂ ↦ ?_).pow_right 2
      have hne : r₁ ≠ r₂ := fun heq ↦ Finset.disjoint_left.mp hdisj12 hr₁ (heq ▸ hr₂)
      exact (Nat.coprime_primes (hT_props r₁ (Finset.mem_filter.mp hr₁).1).2.2.1
        (hT_props r₂ (Finset.mem_filter.mp hr₂).1).2.2.1).mpr hne
    have hle := Nat.le_of_dvd hh_pos (hcop12.mul_dvd_of_dvd_of_dvd hR1_dvd_h hR2_dvd_h)
    omega
  -- Final 3-way split on `M₁ ∈ {0, 1, ≥ 2}`!
  by_cases hM1_ge2 : 2 ≤ M₁
  · have hp2_R1 : P.p ^ 2 ≤ 31 ^ 4 * R₁ ^ 7 := by
      calc
        P.p ^ 2 ≤ P.p ^ M₁ := Nat.pow_le_pow_right P.hp_prime.pos hM1_ge2
        _ ≤ 31 ^ M₁ * R₁ ^ 7 := hT1_res
        _ ≤ 31 ^ 4 * R₁ ^ 7 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact h1_e2_M1_ge_two_rad26_lt_n15 hodd hperf P hPα hqP he_eq2 hq7 hp_dvd4 hR1_pos
      hq4R1_le hp2_R1
  · by_cases hM1_eq1 : M₁ = 1
    · have hM2_eq3 : M₂ = 3 := by omega
      have hR1_bd : P.p ≤ 31 * R₁ ^ 7 := by simpa only [hM1_eq1, pow_one] using hT1_res
      have hR2_bd : P.p ^ 9 ≤ 4000000 ^ 3 * R₂ ^ 20 := by simpa only [hM2_eq3] using hT2_res
      exact h1_e2_M1_eq_one_M2_eq_three_rad26_lt_n15 hodd hperf P hPα hqP he_eq2 hq7 hp_dvd4
        hR1_pos hq4R1_le hR1_bd hR2_bd hh_bd
    · -- `M₁ = 0, M₂ = 4` (All-`V₁`): impossible!
      exfalso
      have hM1_eq0 : M₁ = 0 := by omega
      have hT1_emp : T₁ = ∅ := by
        by_contra hne
        obtain ⟨r, hr⟩ := Finset.ne_empty_iff_nonempty.mp hne
        have hrT := (Finset.mem_filter.mp hr).1
        have hq_r := (hT_props r hrT).2.2.2.2.2.2
        have hpos : 1 ≤ (r ^ 2 + r + 1).factorization q :=
          (hq_prime.dvd_iff_one_le_factorization (by positivity)).mp hq_r
        have hle := Finset.single_le_sum (f := fun x ↦ (x ^ 2 + x + 1).factorization q)
          (fun _ _ ↦ Nat.zero_le _) hr
        omega
      have hT2_eq_T : T₂ = T := by rw [← hunion12, hT1_emp, Finset.empty_union]
      have hR1_eq1 : R₁ = 1 := by dsimp only [R₁]; rw [hT1_emp, Finset.prod_empty]
      have hR2_eq : R₂ = ∏ r ∈ T, r := by dsimp only [R₂]; rw [hT2_eq_T]
      have hT_card : T.card ≤ 4 := by
        have h1 : T.card ≤ ∑ r ∈ T, (r ^ 2 + r + 1).factorization q := by
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_le_sum fun r hr ↦ ?_
          exact (hq_prime.dvd_iff_one_le_factorization (by positivity)).mp
            (hT_props r hr).2.2.2.2.2.2
        omega
      have hq4_dvd_prod : q ^ 4 ∣ ∏ r ∈ T, (r ^ 2 + r + 1) := by
        have hprod_ne0 : (∏ r ∈ T, (r ^ 2 + r + 1)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r _ ↦ by positivity
        refine (hq_prime.pow_dvd_iff_le_factorization hprod_ne0).mpr ?_
        rw [Nat.factorization_prod_apply fun r _ ↦ by positivity, hsum_T]
      have hp_le_phi5 : P.p ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
        rw [← sigma_one_prime_four_phi5 hq_prime]
        exact Nat.le_of_dvd (sigma_prime_pow_pos_phi5 hq_prime 4) hp_dvd4
      have h2R2_le : 2 * (∏ r ∈ T, r) ^ 2 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 2 := by
        rw [← hR2_eq]
        rw [hR1_eq1, one_mul] at hh_bd
        omega
      exact h1_e2_all_V1_contra hq_prime hq7 hT_card
        (fun r hr ↦ let ⟨_, _, hp', hodd', _, _, hqr'⟩ := hT_props r hr; ⟨hp', hodd', hqr'⟩)
        hq4_dvd_prod h2R2_le

/-- **[Blueprint #5 — Headline Theorem (`rad(n) ^ 26 < 2 ^ 36 * n ^ 15`)]**:
Direct corollary of `odd_perfect_branch_H1_radical_pow_26_lt_pow_15` matching the Blueprint #5
signature with explicit constant `2 ^ 36` (in fact valid with constant `1`). -/
theorem odd_perfect_branch_H1_radical_pow_26_lt_const_mul_pow_15
    (n p m q : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hq_mem : q ∈ m.primeFactors)
    (hp_dvd : p ∣ σ 1 (q ^ (2 * m.factorization q)))
    (he2 : 2 ≤ m.factorization q) :
    (Assumptions.radical n) ^ 26 < 2 ^ 36 * n ^ 15 :=
  lt_of_lt_of_le
    (odd_perfect_branch_H1_radical_pow_26_lt_pow_15 n p m q hodd hperf hp hcop hn hq_mem hp_dvd he2)
    (Nat.le_mul_of_pos_left _ (by positivity))

end Strategy.Proofs
