module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Defs
public import Strategy.CanonicalForm

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.PrimalityAblation

/-!
# Lock B Palindromic Involution Splitting of `Φ₁₀` and `Φ₁₄` into Smooth Elliptic Curves

Pure-Mathlib (`v4.37.0`) unconditional formalization of the palindromic hyperelliptic involution
splitting in Residual Lock B (`5 ≤ P.α`) for an odd perfect number `n = p ^ α * m ^ 2`:
- **Block 1**: Exact involution splittings of `Φ₁₀` into a conic and `Φ₁₄` into `E_{14, s}^±`,
  cubic discriminant `49 = 7 ^ 2`, integral `WeierstrassCurve ℤ` models (`Δ = 38416 * s ^ 6`,
  `Δ = 784 * s ^ 6`), birational equivalences over `ℚ`, smoothness, and bad-prime support `∣ 2 * 7 * s`.
- **Block 2**: Subtraction-safe `phi10Nat` / `phi14Nat`, parity (`Odd`), GCD bounds `∣ 5` and `∣ 7`,
  and exact squarefree splittings of `Q ^ 5 + 1 = 2 * s_B * y ^ 2` and `Q ^ 7 + 1 = 2 * s_B * y ^ 2`.
- **Block 3**: Lock B OPN specializations for all `5 ∣ (P.α + 1) / 2` (`α = 9, 29, ...`) and all
  `7 ∣ (P.α + 1) / 2` (`α = 13, 41, ...`), yielding explicit nonsingular rational points on
  both smooth Weierstrass elliptic curves `E_{14, s₁}^+` and `E_{14, s₁}^-`.
- **Block 4**: Anti-spoof & witness certificate (`Q = 3`, prime `547`, Descartes, Voight).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset WeierstrassCurve
open scoped sigma

/-! ### Block 1 — Exact Palindromic Involution Splitting & Integral `WeierstrassCurve ℤ` Models -/

/-- `Φ₁₀(x) = x ^ 4 - x ^ 3 + x ^ 2 - x + 1` over `ℚ`. -/
@[expose] def phi10Rat (x : ℚ) : ℚ := x ^ 4 - x ^ 3 + x ^ 2 - x + 1

/-- `Φ₁₄(x) = x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1` over `ℚ`. -/
@[expose] def phi14Rat (x : ℚ) : ℚ := x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1

/-- Involution quotient cubic `u ^ 3 - u ^ 2 - 2 * u + 1` of `Φ₁₄(x) / x ^ 3` in `u = x + x⁻¹`. -/
@[expose] def phi14CubicFactor (u : ℚ) : ℚ := u ^ 3 - u ^ 2 - 2 * u + 1

/-- Integral `WeierstrassCurve ℤ` model `E_{14, s}^+ : Y ^ 2 = X ^ 3 + 14 s X ^ 2 + 49 s ^ 2 X + 49 s ^ 3`. -/
@[expose] def phi14WeierstrassPlus (s : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, 14 * s, 0, 49 * s ^ 2, 49 * s ^ 3⟩

/-- Integral `WeierstrassCurve ℤ` model `E_{14, s}^- : Y ^ 2 = X ^ 3 + 6 s X ^ 2 + 5 s ^ 2 X + s ^ 3`. -/
@[expose] def phi14WeierstrassMinus (s : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, 6 * s, 0, 5 * s ^ 2, s ^ 3⟩

/-- **Exact `Φ₁₀` involution conic**: on `s * y ^ 2 = Φ₁₀(x)` (`x ≠ 0`), setting `u = x + x⁻¹`
and `w = y / x` gives `s * w ^ 2 = u ^ 2 - u - 1`. -/
theorem phi10_involution_conic {s x y : ℚ} (hx : x ≠ 0) (hcurve : s * y ^ 2 = phi10Rat x) :
    let u := x + x⁻¹
    let w := y / x
    s * w ^ 2 = u ^ 2 - u - 1 := by
  dsimp only
  have hident : (x + x⁻¹) ^ 2 - (x + x⁻¹) - 1 = phi10Rat x / x ^ 2 := by
    unfold phi10Rat; field_simp [hx]; ring
  rw [hident, ← hcurve]; field_simp [hx]

/-- **Exact `Φ₁₄` elliptic involution splitting**: any rational point `(x, y)` (`x ≠ 0`) on
`s * y ^ 2 = Φ₁₄(x)` maps simultaneously to `(u, zPlus) ∈ E_{14, s}^+` and `(u, zMinus) ∈ E_{14, s}^-`. -/
theorem phi14_involution_elliptic_splitting {s x y : ℚ} (hx : x ≠ 0)
    (hcurve : s * y ^ 2 = phi14Rat x) :
    let u := x + x⁻¹
    let zPlus := (x + 1) * y / x ^ 2
    let zMinus := (x - 1) * y / x ^ 2
    s * zPlus ^ 2 = (u + 2) * phi14CubicFactor u ∧
    s * zMinus ^ 2 = (u - 2) * phi14CubicFactor u := by
  dsimp only
  have hplus : (x + x⁻¹ + 2) * phi14CubicFactor (x + x⁻¹) =
      (x + 1) ^ 2 * phi14Rat x / x ^ 4 := by
    unfold phi14CubicFactor phi14Rat; field_simp [hx]; ring
  have hminus : (x + x⁻¹ - 2) * phi14CubicFactor (x + x⁻¹) =
      (x - 1) ^ 2 * phi14Rat x / x ^ 4 := by
    unfold phi14CubicFactor phi14Rat; field_simp [hx]; ring
  exact ⟨by rw [hplus, ← hcurve]; field_simp [hx], by rw [hminus, ← hcurve]; field_simp [hx]⟩

/-- **Discriminant & boundary values**: `u ^ 3 - u ^ 2 - 2 u + 1` has discriminant `49 = 7 ^ 2`,
`phi14CubicFactor 2 = 1`, and `phi14CubicFactor (-2) = -7`. -/
theorem phi14CubicFactor_discriminant_49 :
    ((-1 : ℤ) ^ 2 * (-2) ^ 2 - 4 * (-1) ^ 3 * 1 - 4 * (-2) ^ 3 - 27 * 1 ^ 2 +
        18 * (-1) * (-2) * 1 = 49) ∧
    (49 : ℤ) = 7 ^ 2 ∧ phi14CubicFactor 2 = 1 ∧ phi14CubicFactor (-2) = -7 := by
  unfold phi14CubicFactor; norm_num

/-- Explicit affine cubic equations over `ℚ` of `phi14WeierstrassPlus s` and
`phi14WeierstrassMinus s`. -/
theorem phi14Weierstrass_equation_iff (s : ℤ) (X Y : ℚ) :
    (((phi14WeierstrassPlus s).baseChange ℚ).toAffine.Equation X Y ↔
      Y ^ 2 = X ^ 3 + 14 * (s : ℚ) * X ^ 2 + 49 * (s : ℚ) ^ 2 * X + 49 * (s : ℚ) ^ 3) ∧
    (((phi14WeierstrassMinus s).baseChange ℚ).toAffine.Equation X Y ↔
      Y ^ 2 = X ^ 3 + 6 * (s : ℚ) * X ^ 2 + 5 * (s : ℚ) ^ 2 * X + (s : ℚ) ^ 3) := by
  constructor <;>
  · rw [WeierstrassCurve.Affine.equation_iff]
    dsimp only [phi14WeierstrassPlus, phi14WeierstrassMinus, WeierstrassCurve.toAffine,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]
    simp only [eq_intCast, Int.cast_zero, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, zero_mul,
      add_zero]

/-- **Birational equivalence for `E_{14, s}^+`**: `X = -7 s / (u + 2)`,
`Y = 7 s ^ 2 z / (u + 2) ^ 2` (`s ≠ 0`, `u + 2 ≠ 0`). -/
theorem phi14_elliptic_plus_weierstrass_equiv {s : ℤ} {u z : ℚ} (hs : s ≠ 0) (hu : u + 2 ≠ 0) :
    (s : ℚ) * z ^ 2 = (u + 2) * phi14CubicFactor u ↔
    ((phi14WeierstrassPlus s).baseChange ℚ).toAffine.Equation
      (-7 * (s : ℚ) / (u + 2)) (7 * (s : ℚ) ^ 2 * z / (u + 2) ^ 2) := by
  rw [(phi14Weierstrass_equation_iff s _ _).1]; unfold phi14CubicFactor
  have hfac : 49 * (s : ℚ) ^ 3 / (u + 2) ^ 4 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (Int.cast_ne_zero.mpr hs))) (pow_ne_zero 4 hu)
  have hlhs : (7 * (s : ℚ) ^ 2 * z / (u + 2) ^ 2) ^ 2 =
      (49 * (s : ℚ) ^ 3 / (u + 2) ^ 4) * ((s : ℚ) * z ^ 2) := by field_simp [hu]; ring
  have hrhs : (-7 * (s : ℚ) / (u + 2)) ^ 3 + 14 * (s : ℚ) * (-7 * (s : ℚ) / (u + 2)) ^ 2 +
      49 * (s : ℚ) ^ 2 * (-7 * (s : ℚ) / (u + 2)) + 49 * (s : ℚ) ^ 3 =
      (49 * (s : ℚ) ^ 3 / (u + 2) ^ 4) * ((u + 2) * (u ^ 3 - u ^ 2 - 2 * u + 1)) := by
    field_simp [hu]; ring
  rw [hlhs, hrhs]; exact (mul_right_inj' hfac).symm

/-- **Birational equivalence for `E_{14, s}^-`**: `X = s / (u - 2)`,
`Y = s ^ 2 z / (u - 2) ^ 2` (`s ≠ 0`, `u - 2 ≠ 0`). -/
theorem phi14_elliptic_minus_weierstrass_equiv {s : ℤ} {u z : ℚ} (hs : s ≠ 0) (hu : u - 2 ≠ 0) :
    (s : ℚ) * z ^ 2 = (u - 2) * phi14CubicFactor u ↔
    ((phi14WeierstrassMinus s).baseChange ℚ).toAffine.Equation
      ((s : ℚ) / (u - 2)) ((s : ℚ) ^ 2 * z / (u - 2) ^ 2) := by
  rw [(phi14Weierstrass_equation_iff s _ _).2]; unfold phi14CubicFactor
  have hfac : (s : ℚ) ^ 3 / (u - 2) ^ 4 ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (Int.cast_ne_zero.mpr hs)) (pow_ne_zero 4 hu)
  have hlhs : ((s : ℚ) ^ 2 * z / (u - 2) ^ 2) ^ 2 =
      ((s : ℚ) ^ 3 / (u - 2) ^ 4) * ((s : ℚ) * z ^ 2) := by field_simp [hu]
  have hrhs : ((s : ℚ) / (u - 2)) ^ 3 + 6 * (s : ℚ) * ((s : ℚ) / (u - 2)) ^ 2 +
      5 * (s : ℚ) ^ 2 * ((s : ℚ) / (u - 2)) + (s : ℚ) ^ 3 =
      ((s : ℚ) ^ 3 / (u - 2) ^ 4) * ((u - 2) * (u ^ 3 - u ^ 2 - 2 * u + 1)) := by
    field_simp [hu]; ring
  rw [hlhs, hrhs]; exact (mul_right_inj' hfac).symm

/-- **Exact `WeierstrassCurve ℤ` discriminants, smoothness, and bad-prime audit**:
`Δ(E_{14, s}^+) = 38416 * s ^ 6 = 2 ^ 4 * 7 ^ 4 * s ^ 6`,
`Δ(E_{14, s}^-) = 784 * s ^ 6 = 2 ^ 4 * 7 ^ 2 * s ^ 6`, `IsElliptic` over `ℚ` for `s ≠ 0`,
and every bad prime dividing either discriminant divides `2 * 7 * s.natAbs`. -/
theorem phi14Weierstrass_discriminants_and_bad_primes (s : ℤ) :
    (phi14WeierstrassPlus s).Δ = 38416 * s ^ 6 ∧
    (phi14WeierstrassPlus s).Δ = 2 ^ 4 * 7 ^ 4 * s ^ 6 ∧
    (phi14WeierstrassMinus s).Δ = 784 * s ^ 6 ∧
    (phi14WeierstrassMinus s).Δ = 2 ^ 4 * 7 ^ 2 * s ^ 6 ∧
    (s ≠ 0 → ((phi14WeierstrassPlus s).baseChange ℚ).IsElliptic ∧
      ((phi14WeierstrassMinus s).baseChange ℚ).IsElliptic) ∧
    (∀ r : ℕ, r.Prime →
      (r ∣ (phi14WeierstrassPlus s).Δ.natAbs ∨ r ∣ (phi14WeierstrassMinus s).Δ.natAbs) →
      r ∣ 2 * 7 * s.natAbs) := by
  have hΔP : (phi14WeierstrassPlus s).Δ = 38416 * s ^ 6 := by
    dsimp only [phi14WeierstrassPlus, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hΔP_fac : (phi14WeierstrassPlus s).Δ = 2 ^ 4 * 7 ^ 4 * s ^ 6 := by rw [hΔP]; ring
  have hΔM : (phi14WeierstrassMinus s).Δ = 784 * s ^ 6 := by
    dsimp only [phi14WeierstrassMinus, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hΔM_fac : (phi14WeierstrassMinus s).Δ = 2 ^ 4 * 7 ^ 2 * s ^ 6 := by rw [hΔM]; ring
  have hell : s ≠ 0 → ((phi14WeierstrassPlus s).baseChange ℚ).IsElliptic ∧
      ((phi14WeierstrassMinus s).baseChange ℚ).IsElliptic := fun hs ↦ by
    constructor <;>
    · rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
        eq_intCast]
      refine isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr ?_)
      first | rw [hΔP] | rw [hΔM]
      exact mul_ne_zero (by decide) (pow_ne_zero 6 hs)
  have hbad : ∀ r : ℕ, r.Prime →
      (r ∣ (phi14WeierstrassPlus s).Δ.natAbs ∨ r ∣ (phi14WeierstrassMinus s).Δ.natAbs) →
      r ∣ 2 * 7 * s.natAbs := fun r hr hdvd ↦ by
    have hstep : ∀ k : ℕ, r ∣ 2 ^ 4 * 7 ^ k * s.natAbs ^ 6 → r ∣ 2 * 7 * s.natAbs := fun k hk ↦ by
      rcases hr.dvd_mul.mp hk with h27 | hs6
      · rcases hr.dvd_mul.mp h27 with h2 | h7
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h2) 7) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h7) 2) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hs6) (2 * 7)
    rcases hdvd with hP | hM
    · rw [hΔP_fac, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_pow] at hP; exact hstep 4 hP
    · rw [hΔM_fac, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_pow] at hM; exact hstep 2 hM
  exact ⟨hΔP, hΔP_fac, hΔM, hΔM_fac, hell, hbad⟩

private theorem phi14Weierstrass_nonsingular_of_eq {s : ℤ} (hs : s ≠ 0) {X Y : ℚ} :
    (((phi14WeierstrassPlus s).baseChange ℚ).toAffine.Equation X Y →
      ((phi14WeierstrassPlus s).baseChange ℚ).toAffine.Nonsingular X Y) ∧
    (((phi14WeierstrassMinus s).baseChange ℚ).toAffine.Equation X Y →
      ((phi14WeierstrassMinus s).baseChange ℚ).toAffine.Nonsingular X Y) := by
  obtain ⟨hΔP, _, hΔM, _, _, _⟩ := phi14Weierstrass_discriminants_and_bad_primes s
  constructor <;> intro hEq <;>
  · refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp hEq
    change (_ : WeierstrassCurve ℚ).Δ ≠ 0
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    first | rw [hΔP] | rw [hΔM]
    exact Int.cast_ne_zero.mpr (mul_ne_zero (by decide) (pow_ne_zero 6 hs))

/-! ### Block 2 — Exact Coprime & Squarefree Splitting of `Q ^ 5 + 1` and `Q ^ 7 + 1` (Pure `ℕ`) -/

/-- Subtraction-safe `ℕ` evaluation of `Φ₁₀(Q) = Q ^ 4 - Q ^ 3 + Q ^ 2 - Q + 1`. -/
@[expose] def phi10Nat (Q : ℕ) : ℕ := Q ^ 3 * (Q - 1) + Q * (Q - 1) + 1

/-- Subtraction-safe `ℕ` evaluation of `Φ₁₄(Q) = Q ^ 6 - Q ^ 5 + Q ^ 4 - Q ^ 3 + Q ^ 2 - Q + 1`. -/
@[expose] def phi14Nat (Q : ℕ) : ℕ := Q ^ 5 * (Q - 1) + Q ^ 3 * (Q - 1) + Q * (Q - 1) + 1

private theorem even_mul_pred_self (Q : ℕ) : Even (Q * (Q - 1)) := by
  rcases Q with _ | m
  · exact ⟨0, by decide⟩
  · change Even ((m + 1) * m); rw [mul_comm]; exact Nat.even_mul_succ_self m

/-- Positivity, odd parity, `(Q + 1) * phi10Nat Q = Q ^ 5 + 1`,
`(Q + 1) * phi14Nat Q = Q ^ 7 + 1`, and `ℚ`-cast compatibility for all `Q : ℕ`. -/
theorem phi10Nat_and_phi14Nat_identities (Q : ℕ) :
    0 < phi10Nat Q ∧ 0 < phi14Nat Q ∧ Odd (phi10Nat Q) ∧ Odd (phi14Nat Q) ∧
    (Q + 1) * phi10Nat Q = Q ^ 5 + 1 ∧ (Q + 1) * phi14Nat Q = Q ^ 7 + 1 ∧
    ((phi10Nat Q : ℕ) : ℚ) = phi10Rat (Q : ℚ) ∧ ((phi14Nat Q : ℕ) : ℚ) = phi14Rat (Q : ℚ) := by
  obtain ⟨t, ht⟩ := even_mul_pred_self Q
  have h10_odd : Odd (phi10Nat Q) := ⟨(Q ^ 2 + 1) * t, by
    unfold phi10Nat
    rw [show Q ^ 3 * (Q - 1) + Q * (Q - 1) = (Q ^ 2 + 1) * (Q * (Q - 1)) by ring, ht]; ring⟩
  have h14_odd : Odd (phi14Nat Q) := ⟨(Q ^ 4 + Q ^ 2 + 1) * t, by
    unfold phi14Nat
    rw [show Q ^ 5 * (Q - 1) + Q ^ 3 * (Q - 1) + Q * (Q - 1) =
      (Q ^ 4 + Q ^ 2 + 1) * (Q * (Q - 1)) by ring, ht]; ring⟩
  refine ⟨Nat.succ_pos _, Nat.succ_pos _, h10_odd, h14_odd, ?_, ?_, ?_, ?_⟩
  · rcases Q with _ | m; · decide
    · unfold phi10Nat; simp only [Nat.add_sub_cancel]; ring
  · rcases Q with _ | m; · decide
    · unfold phi14Nat; simp only [Nat.add_sub_cancel]; ring
  · rcases Q with _ | m; · unfold phi10Nat phi10Rat; norm_num
    · unfold phi10Nat phi10Rat; simp only [Nat.add_sub_cancel]; push_cast; ring
  · rcases Q with _ | m; · unfold phi14Nat phi14Rat; norm_num
    · unfold phi14Nat phi14Rat; simp only [Nat.add_sub_cancel]; push_cast; ring

/-- Exact GCD bound: `Nat.gcd (Q + 1) (phi10Nat Q) ∣ 5`. -/
theorem gcd_add_one_phi10Nat_dvd_five (Q : ℕ) : Nat.gcd (Q + 1) (phi10Nat Q) ∣ 5 := by
  have hcast : ((phi10Nat Q : ℕ) : ℤ) = (Q : ℤ) ^ 4 - (Q : ℤ) ^ 3 + (Q : ℤ) ^ 2 - (Q : ℤ) + 1 := by
    rcases Q with _ | m; · unfold phi10Nat; decide
    · unfold phi10Nat; simp only [Nat.add_sub_cancel]; push_cast; ring
  have hid : (5 : ℤ) = ((phi10Nat Q : ℕ) : ℤ) -
      ((Q + 1 : ℕ) : ℤ) * ((Q : ℤ) ^ 3 - 2 * (Q : ℤ) ^ 2 + 3 * (Q : ℤ) - 4) := by
    rw [hcast]; push_cast; ring
  refine Int.natCast_dvd_natCast.mp ?_
  rw [Nat.cast_ofNat, hid]
  exact dvd_sub (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)

/-- Exact GCD bound: `Nat.gcd (Q + 1) (phi14Nat Q) ∣ 7`. -/
theorem gcd_add_one_phi14Nat_dvd_seven (Q : ℕ) : Nat.gcd (Q + 1) (phi14Nat Q) ∣ 7 := by
  have hcast : ((phi14Nat Q : ℕ) : ℤ) =
      (Q : ℤ) ^ 6 - (Q : ℤ) ^ 5 + (Q : ℤ) ^ 4 - (Q : ℤ) ^ 3 + (Q : ℤ) ^ 2 - (Q : ℤ) + 1 := by
    rcases Q with _ | m; · unfold phi14Nat; decide
    · unfold phi14Nat; simp only [Nat.add_sub_cancel]; push_cast; ring
  have hid : (7 : ℤ) = ((phi14Nat Q : ℕ) : ℤ) -
      ((Q + 1 : ℕ) : ℤ) *
        ((Q : ℤ) ^ 5 - 2 * (Q : ℤ) ^ 4 + 3 * (Q : ℤ) ^ 3 - 4 * (Q : ℤ) ^ 2 + 5 * (Q : ℤ) - 6) := by
    rw [hcast]; push_cast; ring
  refine Int.natCast_dvd_natCast.mp ?_
  rw [Nat.cast_ofNat, hid]
  exact dvd_sub (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)

private theorem odd_of_dvd_odd_lb {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso; exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem eq_of_squarefree_mul_sq_eq_lb {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ := by
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have hle : ∀ {s : ℕ}, Squarefree s → s.factorization q ≤ 1 := fun {s} hs ↦ by
        by_contra h
        have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr (by omega)
        rw [sq] at hq2; exact hq.not_isUnit (hs q hq2)
      have h1 := hle hs₁; have h2 := hle hs₂
      have hL : (s₁ * w₁ ^ 2).factorization q = s₁.factorization q + 2 * w₁.factorization q := by
        rw [Nat.factorization_mul hs₁.ne_zero (pow_ne_zero 2 hw₁.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hR : (s₂ * w₂ ^ 2).factorization q = s₂.factorization q + 2 * w₂.factorization q := by
        rw [Nat.factorization_mul hs₂.ne_zero (pow_ne_zero 2 hw₂.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have heq_q : (s₁ * w₁ ^ 2).factorization q = (s₂ * w₂ ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq, Nat.factorization_eq_zero_of_not_prime s₂ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁.ne_zero,
    ← Nat.prod_factorization_pow_eq_self hs₂.ne_zero, hfact]

private theorem squarefree_mul_split_of_gcd_dvd {A B s_B y ℓ : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hB_odd : Odd B) (hs_sf : Squarefree s_B) (hy_pos : 0 < y)
    (hgcd : Nat.gcd A B ∣ ℓ) (hAB : A * B = s_B * y ^ 2) :
    ∃ s₀ s₁ y₀ z₁ : ℕ, 0 < s₀ ∧ 0 < s₁ ∧ 0 < y₀ ∧ 0 < z₁ ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Odd s₁ ∧ A = s₀ * y₀ ^ 2 ∧ B = s₁ * z₁ ^ 2 ∧
      Nat.gcd s₀ s₁ ∣ ℓ ∧ s_B * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁ ∧ s₁ ∣ ℓ * s_B := by
  obtain ⟨s₀, y₀, hs₀_pos, hy₀_pos, hA_raw, hs₀_sf⟩ := Nat.sq_mul_squarefree_of_pos hA
  obtain ⟨s₁, z₁, hs₁_pos, hz₁_pos, hB_raw, hs₁_sf⟩ := Nat.sq_mul_squarefree_of_pos hB
  have hA_eq : A = s₀ * y₀ ^ 2 := by rw [← hA_raw, mul_comm]
  have hB_eq : B = s₁ * z₁ ^ 2 := by rw [← hB_raw, mul_comm]
  have hs₁_odd : Odd s₁ := odd_of_dvd_odd_lb hB_odd ⟨z₁ ^ 2, hB_eq⟩
  set g : ℕ := Nat.gcd s₀ s₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s₁ hs₀_pos
  have hg_dvd_ℓ : g ∣ ℓ :=
    dvd_trans (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left s₀ s₁) ⟨y₀ ^ 2, hA_eq⟩)
      (dvd_trans (Nat.gcd_dvd_right s₀ s₁) ⟨z₁ ^ 2, hB_eq⟩)) hgcd
  set s₀' : ℕ := s₀ / g; set s₁' : ℕ := s₁ / g
  have hs₀_fac : s₀ = g * s₀' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s₀ s₁)).symm
  have hs₁_fac : s₁ = g * s₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right s₀ s₁)).symm
  have hprod_sf : Squarefree (s₀' * s₁') :=
    (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd hg_pos)).mpr
      ⟨hs₀_sf.squarefree_of_dvd ⟨g, hs₀_fac.trans (mul_comm g s₀')⟩,
       hs₁_sf.squarefree_of_dvd ⟨g, hs₁_fac.trans (mul_comm g s₁')⟩⟩
  have hmul_eq : (s₀' * s₁') * (g * y₀ * z₁) ^ 2 = s_B * y ^ 2 := by
    calc (s₀' * s₁') * (g * y₀ * z₁) ^ 2 = ((g * s₀') * y₀ ^ 2) * ((g * s₁') * z₁ ^ 2) := by ring
      _ = A * B := by rw [← hs₀_fac, ← hs₁_fac, ← hA_eq, ← hB_eq]
      _ = s_B * y ^ 2 := hAB
  have hsB_eq : s_B = s₀' * s₁' :=
    (eq_of_squarefree_mul_sq_eq_lb hprod_sf hs_sf
      (Nat.mul_pos (Nat.mul_pos hg_pos hy₀_pos) hz₁_pos) hy_pos hmul_eq).symm
  have hg2_eq : s_B * g ^ 2 = s₀ * s₁ := by
    rw [hsB_eq]; conv_rhs => rw [hs₀_fac, hs₁_fac]
    ring
  exact ⟨s₀, s₁, y₀, z₁, hs₀_pos, hs₁_pos, hy₀_pos, hz₁_pos, hs₀_sf, hs₁_sf, hs₁_odd,
    hA_eq, hB_eq, hg_dvd_ℓ, hg2_eq,
    by rw [hs₁_fac, hsB_eq]; exact mul_dvd_mul hg_dvd_ℓ ⟨s₀', mul_comm s₀' s₁'⟩⟩

private theorem pow_add_one_split_core {Q B s_B y ℓ : ℕ}
    (hQ_odd : Odd Q) (hQ3 : 3 ≤ Q) (hB_pos : 0 < B) (hB_odd : Odd B) (hs_sf : Squarefree s_B)
    (hy_pos : 0 < y) (hfac : (Q + 1) * B = 2 * s_B * y ^ 2) (hgcd_full : Nat.gcd (Q + 1) B ∣ ℓ) :
    ∃ s₀ s₁ y₀ z₁ : ℕ, 0 < s₀ ∧ 0 < s₁ ∧ 0 < y₀ ∧ 0 < z₁ ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Odd s₁ ∧ (Q + 1) / 2 = s₀ * y₀ ^ 2 ∧ B = s₁ * z₁ ^ 2 ∧
      Nat.gcd s₀ s₁ ∣ ℓ ∧ s_B * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁ ∧ s₁ ∣ ℓ * s_B := by
  have h2A : 2 * ((Q + 1) / 2) = Q + 1 := by have := Nat.odd_iff.mp hQ_odd; omega
  have hAB : (Q + 1) / 2 * B = s_B * y ^ 2 := by
    have h2 : 2 * ((Q + 1) / 2 * B) = 2 * (s_B * y ^ 2) := by
      calc 2 * ((Q + 1) / 2 * B) = (2 * ((Q + 1) / 2)) * B := by ring
        _ = (Q + 1) * B := by rw [h2A]
        _ = 2 * (s_B * y ^ 2) := by rw [hfac]; ring
    omega
  have hgcd : Nat.gcd ((Q + 1) / 2) B ∣ ℓ :=
    dvd_trans (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ⟨2, by omega⟩) (Nat.gcd_dvd_right _ _))
      hgcd_full
  exact squarefree_mul_split_of_gcd_dvd (by omega) hB_pos hB_odd hs_sf hy_pos hgcd hAB

/-- **Exact squarefree splitting of `Q ^ 5 + 1 = 2 * s_B * y ^ 2`** for every odd `Q ≥ 3`. -/
theorem pow_five_add_one_squarefree_splitting {Q s_B y : ℕ}
    (hQ_odd : Odd Q) (hQ3 : 3 ≤ Q) (hs_sf : Squarefree s_B) (hy_pos : 0 < y)
    (heq : Q ^ 5 + 1 = 2 * s_B * y ^ 2) :
    ∃ s₀ s₁ y₀ z₁ : ℕ, 0 < s₀ ∧ 0 < s₁ ∧ 0 < y₀ ∧ 0 < z₁ ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Odd s₁ ∧ (Q + 1) / 2 = s₀ * y₀ ^ 2 ∧
      phi10Nat Q = s₁ * z₁ ^ 2 ∧ Nat.gcd s₀ s₁ ∣ 5 ∧
      s_B * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁ ∧ s₁ ∣ 5 * s_B := by
  obtain ⟨h10_pos, _, h10_odd, _, h10_fac, _, _, _⟩ := phi10Nat_and_phi14Nat_identities Q
  exact pow_add_one_split_core hQ_odd hQ3 h10_pos h10_odd hs_sf hy_pos (h10_fac.trans heq)
    (gcd_add_one_phi10Nat_dvd_five Q)

/-- **Exact squarefree splitting of `Q ^ 7 + 1 = 2 * s_B * y ^ 2`** for every odd `Q ≥ 3`. -/
theorem pow_seven_add_one_squarefree_splitting {Q s_B y : ℕ}
    (hQ_odd : Odd Q) (hQ3 : 3 ≤ Q) (hs_sf : Squarefree s_B) (hy_pos : 0 < y)
    (heq : Q ^ 7 + 1 = 2 * s_B * y ^ 2) :
    ∃ s₀ s₁ y₀ z₁ : ℕ, 0 < s₀ ∧ 0 < s₁ ∧ 0 < y₀ ∧ 0 < z₁ ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Odd s₁ ∧ (Q + 1) / 2 = s₀ * y₀ ^ 2 ∧
      phi14Nat Q = s₁ * z₁ ^ 2 ∧ Nat.gcd s₀ s₁ ∣ 7 ∧
      s_B * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁ ∧ s₁ ∣ 7 * s_B := by
  obtain ⟨_, h14_pos, _, h14_odd, _, h14_fac, _, _⟩ := phi10Nat_and_phi14Nat_identities Q
  exact pow_add_one_split_core hQ_odd hQ3 h14_pos h14_odd hs_sf hy_pos (h14_fac.trans heq)
    (gcd_add_one_phi14Nat_dvd_seven Q)

/-! ### Block 3 — Lock B OPN Specializations (`5 ∣ (P.α + 1) / 2` and `7 ∣ (P.α + 1) / 2`) -/

private theorem two_lt_add_inv_of_gt_one {Q : ℕ} (hQ : 2 ≤ Q) :
    (2 : ℚ) < (Q : ℚ) + (Q : ℚ)⁻¹ := by
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast (by omega : 0 < Q)
  have hQm1 : (0 : ℚ) < (Q : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ
    linarith
  have hdiff : (Q : ℚ) + (Q : ℚ)⁻¹ - 2 = ((Q : ℚ) - 1) ^ 2 / (Q : ℚ) := by
    field_simp [hQ_pos.ne']; ring
  have hpos : (0 : ℚ) < ((Q : ℚ) - 1) ^ 2 / (Q : ℚ) := by positivity
  linarith

private theorem euler_pow_ge_five_and_odd {n : ℕ} (P : OddPerfectParams n) {t : ℕ} (ht : 1 ≤ t) :
    Odd (P.p ^ t) ∧ 5 ≤ P.p ^ t := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  exact ⟨hp_odd.pow, le_trans (by simpa only [pow_one] using hp5) (Nat.pow_le_pow_right (by omega) ht)⟩

/-- **Lock B `Φ₁₀` conic splitting for ALL `5 ∣ (P.α + 1) / 2` (including `P.α = 9`)**:
`Q := P.p ^ ((P.α + 1) / 10)` gives `s₁ ∣ 5 * P.s`, `phi10Nat Q = s₁ * z₁ ^ 2`, and rational point
`(Q + Q⁻¹, z₁ / Q)` on `s₁ * w ^ 2 = u ^ 2 - u - 1` (`u > 2`, `w > 0`). -/
theorem opn_lock_b_five_dvd_k_phi10_conic_splitting
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (h5 : 5 ∣ (P.α + 1) / 2) :
    let Q : ℕ := P.p ^ ((P.α + 1) / 10)
    Odd Q ∧ 5 ≤ Q ∧ Q ^ 5 = P.p ^ ((P.α + 1) / 2) ∧
    ∃ s₀ s₁ y₀ z₁ : ℕ, 0 < s₀ ∧ 0 < s₁ ∧ 0 < y₀ ∧ 0 < z₁ ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Odd s₁ ∧ s₁ ∣ 5 * P.s ∧
      (Q + 1) / 2 = s₀ * y₀ ^ 2 ∧ phi10Nat Q = s₁ * z₁ ^ 2 ∧ Nat.gcd s₀ s₁ ∣ 5 ∧
      let u : ℚ := (Q : ℚ) + (Q : ℚ)⁻¹
      let w : ℚ := (z₁ : ℚ) / (Q : ℚ)
      (s₁ : ℚ) * w ^ 2 = u ^ 2 - u - 1 ∧ 2 < u ∧ 0 < w := by
  intro Q
  obtain ⟨_, hk3, hk_eq, sA, sB, _, y, _, _, _, hy_pos, _, hsB_sf, _, _, _, _,
      hs_eq, _, _, hpk_eq, _, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  rcases h5 with ⟨t, ht⟩
  have hdiv10 : (P.α + 1) / 10 = t := by omega
  have hQ_pow : Q ^ 5 = P.p ^ ((P.α + 1) / 2) := by
    dsimp only [Q]; rw [hdiv10, ← pow_mul, ht, mul_comm]
  obtain ⟨hQ_odd, hQ5⟩ := euler_pow_ge_five_and_odd P (t := (P.α + 1) / 10) (by omega)
  obtain ⟨s₀, s₁, y₀, z₁, hs₀_pos, hs₁_pos, hy₀_pos, hz₁_pos, hs₀_sf, hs₁_sf, hs₁_odd,
      hQ1_eq, hphi_eq, hgcd5, _, hs₁_dvd_sB⟩ :=
    pow_five_add_one_squarefree_splitting hQ_odd (by omega) hsB_sf hy_pos (by rw [hQ_pow]; exact hpk_eq)
  have hs₁_dvd_s : s₁ ∣ 5 * P.s :=
    dvd_trans hs₁_dvd_sB (mul_dvd_mul_left 5 ⟨sA, by rw [hs_eq, mul_comm]⟩)
  have hQ_qpos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast (by omega : 0 < Q)
  have hz₁_qpos : (0 : ℚ) < (z₁ : ℚ) := by exact_mod_cast hz₁_pos
  have hcurve : (s₁ : ℚ) * (z₁ : ℚ) ^ 2 = phi10Rat (Q : ℚ) := by
    rw [← (phi10Nat_and_phi14Nat_identities Q).2.2.2.2.2.2.1]; exact_mod_cast hphi_eq.symm
  exact ⟨hQ_odd, hQ5, hQ_pow, s₀, s₁, y₀, z₁, hs₀_pos, hs₁_pos, hy₀_pos, hz₁_pos,
    hs₀_sf, hs₁_sf, hs₁_odd, hs₁_dvd_s, hQ1_eq, hphi_eq, hgcd5,
    phi10_involution_conic hQ_qpos.ne' hcurve, two_lt_add_inv_of_gt_one (by omega),
    div_pos hz₁_qpos hQ_qpos⟩

/-- **Lock B `Φ₁₄` elliptic-curve splitting for ALL `7 ∣ (P.α + 1) / 2` (including `P.α = 13`)**:
`Q := P.p ^ ((P.α + 1) / 14)` gives `s₁ ∣ 7 * P.s`, `phi14Nat Q = s₁ * z₁ ^ 2`, and explicit
nonsingular rational points on BOTH smooth integral Weierstrass elliptic curves `E_{14, s₁}^+`
(`Δ = 38416 * s₁ ^ 6`) and `E_{14, s₁}^-` (`Δ = 784 * s₁ ^ 6`), with bad primes dividing `2 * 7 * s₁`. -/
theorem opn_lock_b_seven_dvd_k_phi14_elliptic_splitting
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (h7 : 7 ∣ (P.α + 1) / 2) :
    let Q : ℕ := P.p ^ ((P.α + 1) / 14)
    Odd Q ∧ 5 ≤ Q ∧ Q ^ 7 = P.p ^ ((P.α + 1) / 2) ∧
    ∃ s₀ s₁ y₀ z₁ : ℕ, 0 < s₀ ∧ 0 < s₁ ∧ 0 < y₀ ∧ 0 < z₁ ∧
      Squarefree s₀ ∧ Squarefree s₁ ∧ Odd s₁ ∧ s₁ ∣ 7 * P.s ∧
      (Q + 1) / 2 = s₀ * y₀ ^ 2 ∧ phi14Nat Q = s₁ * z₁ ^ 2 ∧ Nat.gcd s₀ s₁ ∣ 7 ∧
      let EPlus := phi14WeierstrassPlus (s₁ : ℤ)
      let EMinus := phi14WeierstrassMinus (s₁ : ℤ)
      let u : ℚ := (Q : ℚ) + (Q : ℚ)⁻¹
      let zPlus : ℚ := ((Q : ℚ) + 1) * (z₁ : ℚ) / (Q : ℚ) ^ 2
      let zMinus : ℚ := ((Q : ℚ) - 1) * (z₁ : ℚ) / (Q : ℚ) ^ 2
      let XPlus : ℚ := -7 * (s₁ : ℚ) / (u + 2)
      let YPlus : ℚ := 7 * (s₁ : ℚ) ^ 2 * zPlus / (u + 2) ^ 2
      let XMinus : ℚ := (s₁ : ℚ) / (u - 2)
      let YMinus : ℚ := (s₁ : ℚ) ^ 2 * zMinus / (u - 2) ^ 2
      EPlus.Δ = 38416 * (s₁ : ℤ) ^ 6 ∧ EMinus.Δ = 784 * (s₁ : ℤ) ^ 6 ∧
      (EPlus.baseChange ℚ).IsElliptic ∧ (EMinus.baseChange ℚ).IsElliptic ∧
      (∀ r : ℕ, r.Prime → (r ∣ EPlus.Δ.natAbs ∨ r ∣ EMinus.Δ.natAbs) → r ∣ 2 * 7 * s₁) ∧
      (EPlus.baseChange ℚ).toAffine.Equation XPlus YPlus ∧
      (EPlus.baseChange ℚ).toAffine.Nonsingular XPlus YPlus ∧ XPlus < 0 ∧ 0 < YPlus ∧
      (EMinus.baseChange ℚ).toAffine.Equation XMinus YMinus ∧
      (EMinus.baseChange ℚ).toAffine.Nonsingular XMinus YMinus ∧ 0 < XMinus ∧ 0 < YMinus := by
  intro Q
  obtain ⟨_, hk3, hk_eq, sA, sB, _, y, _, _, _, hy_pos, _, hsB_sf, _, _, _, _,
      hs_eq, _, _, hpk_eq, _, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  rcases h7 with ⟨t, ht⟩
  have hdiv14 : (P.α + 1) / 14 = t := by omega
  have hQ_pow : Q ^ 7 = P.p ^ ((P.α + 1) / 2) := by
    dsimp only [Q]; rw [hdiv14, ← pow_mul, ht, mul_comm]
  obtain ⟨hQ_odd, hQ5⟩ := euler_pow_ge_five_and_odd P (t := (P.α + 1) / 14) (by omega)
  obtain ⟨s₀, s₁, y₀, z₁, hs₀_pos, hs₁_pos, hy₀_pos, hz₁_pos, hs₀_sf, hs₁_sf, hs₁_odd,
      hQ1_eq, hphi_eq, hgcd7, _, hs₁_dvd_sB⟩ :=
    pow_seven_add_one_squarefree_splitting hQ_odd (by omega) hsB_sf hy_pos (by rw [hQ_pow]; exact hpk_eq)
  have hs₁_dvd_s : s₁ ∣ 7 * P.s :=
    dvd_trans hs₁_dvd_sB (mul_dvd_mul_left 7 ⟨sA, by rw [hs_eq, mul_comm]⟩)
  have hQ_qpos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge5 : (5 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ5
  have hz₁_qpos : (0 : ℚ) < (z₁ : ℚ) := by exact_mod_cast hz₁_pos
  have hs₁_qpos : (0 : ℚ) < (s₁ : ℚ) := by exact_mod_cast hs₁_pos
  have hs₁_neZ : (s₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hs₁_pos.ne'
  have hcurve : (s₁ : ℚ) * (z₁ : ℚ) ^ 2 = phi14Rat (Q : ℚ) := by
    rw [← (phi10Nat_and_phi14Nat_identities Q).2.2.2.2.2.2.2]; exact_mod_cast hphi_eq.symm
  obtain ⟨hEPlus_q, hEMinus_q⟩ := phi14_involution_elliptic_splitting hQ_qpos.ne' hcurve
  obtain ⟨hΔP, _, hΔM, _, hell, hbad⟩ := phi14Weierstrass_discriminants_and_bad_primes (s₁ : ℤ)
  obtain ⟨hEllP, hEllM⟩ := hell hs₁_neZ
  set u : ℚ := (Q : ℚ) + (Q : ℚ)⁻¹
  have hu_gt2 : (2 : ℚ) < u := two_lt_add_inv_of_gt_one (by omega)
  have huP_pos : (0 : ℚ) < u + 2 := by linarith
  have huM_pos : (0 : ℚ) < u - 2 := by linarith
  have hEqP : ((phi14WeierstrassPlus (s₁ : ℤ)).baseChange ℚ).toAffine.Equation
      (-7 * (s₁ : ℚ) / (u + 2))
      (7 * (s₁ : ℚ) ^ 2 * (((Q : ℚ) + 1) * (z₁ : ℚ) / (Q : ℚ) ^ 2) / (u + 2) ^ 2) := by
    have h := (phi14_elliptic_plus_weierstrass_equiv hs₁_neZ huP_pos.ne').mp
      (by simpa only [Int.cast_natCast] using hEPlus_q)
    simpa only [Int.cast_natCast] using h
  have hEqM : ((phi14WeierstrassMinus (s₁ : ℤ)).baseChange ℚ).toAffine.Equation
      ((s₁ : ℚ) / (u - 2))
      ((s₁ : ℚ) ^ 2 * (((Q : ℚ) - 1) * (z₁ : ℚ) / (Q : ℚ) ^ 2) / (u - 2) ^ 2) := by
    have h := (phi14_elliptic_minus_weierstrass_equiv hs₁_neZ huM_pos.ne').mp
      (by simpa only [Int.cast_natCast] using hEMinus_q)
    simpa only [Int.cast_natCast] using h
  have hXP_neg : -7 * (s₁ : ℚ) / (u + 2) < 0 := by
    have hpos : (0 : ℚ) < 7 * (s₁ : ℚ) / (u + 2) := by positivity
    linarith [show -7 * (s₁ : ℚ) / (u + 2) = -(7 * (s₁ : ℚ) / (u + 2)) by ring]
  have hQm1 : (0 : ℚ) < (Q : ℚ) - 1 := by linarith
  exact ⟨hQ_odd, hQ5, hQ_pow, s₀, s₁, y₀, z₁, hs₀_pos, hs₁_pos, hy₀_pos, hz₁_pos,
    hs₀_sf, hs₁_sf, hs₁_odd, hs₁_dvd_s, hQ1_eq, hphi_eq, hgcd7, hΔP, hΔM, hEllP, hEllM,
    fun r hr hdvd ↦ by simpa only [Int.natAbs_natCast] using hbad r hr hdvd,
    hEqP, (phi14Weierstrass_nonsingular_of_eq hs₁_neZ).1 hEqP, hXP_neg, by positivity,
    hEqM, (phi14Weierstrass_nonsingular_of_eq hs₁_neZ).2 hEqM, by positivity, by positivity⟩

/-! ### Block 4 — Anti-Spoof & Concrete Witness Certificate -/

/-- **Anti-spoof & concrete witness certificate**:
certifies `Q = 3`, prime `phi14Nat 3 = 547`, prime `phi10Nat 3 = 61`, exact nonsingular
rational points `(-11487 / 16, 2094463 / 64) ∈ E_{14, 547}^+` and
`(1641 / 4, 299209 / 8) ∈ E_{14, 547}^-`, Descartes's spoof (`α = 1`, `¬ Nat.Prime 22021`),
and Voight's signed spoof (`(-127 : ℤ) + 1 < 0`). -/
theorem descartes_and_voight_lock_b_involution_filter :
    (phi14Nat 3 = 547 ∧ Nat.Prime 547 ∧ 3 ^ 7 + 1 = 4 * 547 ∧
      phi10Nat 3 = 61 ∧ Nat.Prime 61) ∧
    (((phi14WeierstrassPlus 547).baseChange ℚ).IsElliptic ∧
      ((phi14WeierstrassPlus 547).baseChange ℚ).toAffine.Equation (-11487 / 16) (2094463 / 64) ∧
      ((phi14WeierstrassPlus 547).baseChange ℚ).toAffine.Nonsingular (-11487 / 16) (2094463 / 64)) ∧
    (((phi14WeierstrassMinus 547).baseChange ℚ).IsElliptic ∧
      ((phi14WeierstrassMinus 547).baseChange ℚ).toAffine.Equation (1641 / 4) (299209 / 8) ∧
      ((phi14WeierstrassMinus 547).baseChange ℚ).toAffine.Nonsingular (1641 / 4) (299209 / 8)) ∧
    (IsSpoofPerfect descartesSpoof ∧ (22021, 1) ∈ descartesSpoof ∧ ¬ Nat.Prime 22021) ∧
    ((1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
        2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
      (-127 : ℤ) + 1 < 0 ∧ Nat.Prime 127) := by
  obtain ⟨_, _, _, _, hell, _⟩ := phi14Weierstrass_discriminants_and_bad_primes 547
  obtain ⟨hEllP, hEllM⟩ := hell (by decide)
  have hEqP : ((phi14WeierstrassPlus 547).baseChange ℚ).toAffine.Equation
      (-11487 / 16) (2094463 / 64) := by rw [(phi14Weierstrass_equation_iff 547 _ _).1]; norm_num
  have hEqM : ((phi14WeierstrassMinus 547).baseChange ℚ).toAffine.Equation
      (1641 / 4) (299209 / 8) := by rw [(phi14Weierstrass_equation_iff 547 _ _).2]; norm_num
  obtain ⟨hvoight, _, h127, _, _⟩ := voight_spoof
  exact ⟨⟨by unfold phi14Nat; decide, by norm_num, by decide,
      by unfold phi10Nat; decide, by norm_num⟩,
    ⟨hEllP, hEqP, (phi14Weierstrass_nonsingular_of_eq (by decide)).1 hEqP⟩,
    ⟨hEllM, hEqM, (phi14Weierstrass_nonsingular_of_eq (by decide)).2 hEqM⟩,
    ⟨descartesSpoof_isSpoofPerfect, by decide, fun hp ↦ by
      rcases hp.eq_one_or_self_of_dvd 19 ⟨1159, by norm_num⟩ with h | h <;> omega⟩,
    ⟨hvoight, by omega, h127⟩⟩

end Strategy.Proofs
