module

public import Mathlib.Data.Rat.Defs
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Assumptions.Proofs.Euler

/-!
# Palindromic Hyperelliptic Involution Splitting & Uniform Mordell Bounds for Odd Perfect Numbers

Pure-Mathlib (`v4.37.0`) formalization of the geometric involution splitting of the cyclotomic
hyperelliptic family `C_{e, d} : d * y ^ 2 = ∑_{j=0}^{2e} x ^ j` arising from prime-power
divisors `q ^ (2 * e) ‖ m ^ 2` of a hypothetical odd perfect number `n = p ^ α * m ^ 2`.

## Main Results

1. **Palindromic Symmetry & Involution Splitting (100% Unconditional)**:
   - `sigmaPolyRat_palindromic`: `x ^ (2 * e) * sigmaPolyRat e (1 / x) = sigmaPolyRat e x`
     for all `e : ℕ` and `x ≠ 0`.
   - `hyperelliptic_involution_preserves_curve`: the involutions
     `τ±(x, y) = (1 / x, ±y / x ^ e)` act on `C_{e, d}`.
   - `sigma_four_involution_splitting`: for `e = 2`, the quotient by `τ⁺` is the conic
     `d * (y / x) ^ 2 = u ^ 2 + u - 1` (`u = x + x⁻¹`).
   - `sigma_six_involution_elliptic_splitting`: for `e = 3` (genus `2`), the quotients by `τ⁺`
     and `τ⁻` split `C_{3, d}` into two explicit elliptic curves `E_{3, d}^+` and `E_{3, d}^-`:
     `d * zPlus ^ 2 = (u + 2) * (u ^ 3 + u ^ 2 - 2 * u - 1)` and
     `d * zMinus ^ 2 = (u - 2) * (u ^ 3 + u ^ 2 - 2 * u - 1)`.
2. **Discriminants & Explicit Integral Cubic Weierstrass Models (100% Unconditional)**:
   - `cubic_involution_factor_discriminant_49`: `f(u) = u ^ 3 + u ^ 2 - 2 * u - 1` has
     discriminant `49 = 7 ^ 2`, `f(2) = 7`, and `f(-2) = -1`.
   - `elliptic_twist_plus_weierstrass_equiv` & `elliptic_twist_minus_weierstrass_equiv`:
     explicit birational equivalences over `ℚ` to the integral Weierstrass cubics
     `Y ^ 2 = X ^ 3 - 7 * d ^ 2 * X + 7 * d ^ 3` (discriminant `2 ^ 4 * 7 ^ 2 * d ^ 6`) and
     `Y ^ 2 = X ^ 3 + 14 * d * X ^ 2 + 49 * d ^ 2 * X + 49 * d ^ 3` (discriminant
     `2 ^ 4 * 7 ^ 4 * d ^ 6`), certifying bad reduction exclusively at primes dividing `2 * 7 * d`.
3. **OPN Specialization (100% Unconditional)**:
   - `opn_exp_three_involution_elliptic_points` & `opn_exp_three_weierstrass_points`:
     every prime `q ∣ m` with `v_q(m) = 3` produces rational points with `u > 2` and positive
     coordinates on both `E_{3, d}^+` and `E_{3, d}^-` for a squarefree `d ∣ p * rad(index)`.
4. **Conditional Uniform Mordell–Lang Cardinality Bound**:
   - `opn_fixed_exp_prime_count_bound_of_uniform_mordell` and its `e = 3` specialization
     `opn_exp_three_prime_count_bound_of_uniform_mordell` from
     `Assumptions.UniformMordellHyperellipticTwistStmt`.
5. **Anti-Spoof & Sharpness Filter**:
   - `descartes_and_voight_involution_filter`: certifies exclusion of Descartes's and Voight's
     spoofs at `e = 3` together with concrete rational points at `x = 1` (`d = 7`),
     `x = 3` (`d = 1093`), and `d = 1` (`u = ±1`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Section 1 — Palindromic Symmetry & Hyperelliptic Involution Splitting -/

/-- Cyclotomic geometric-sum polynomial `σ(X ^ (2e)) = ∑_{j=0}^{2e} X ^ j` over `ℕ`. -/
@[expose] def sigmaPolyNat (e : ℕ) (x : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 * e + 1), x ^ j

/-- Cyclotomic geometric-sum polynomial `σ(X ^ (2e)) = ∑_{j=0}^{2e} X ^ j` over `ℚ`. -/
@[expose] def sigmaPolyRat (e : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (2 * e + 1), x ^ j

/-- Cast compatibility between `sigmaPolyRat` and `sigmaPolyNat`. -/
theorem sigmaPolyRat_natCast (e x : ℕ) :
    sigmaPolyRat e (x : ℚ) = (sigmaPolyNat e x : ℚ) := by
  unfold sigmaPolyRat sigmaPolyNat
  push_cast
  rfl

/-- For any prime `q`, `σ 1 (q ^ (2 * e)) = sigmaPolyNat e q`. -/
theorem sigma_one_prime_pow_even_eq_sigmaPolyNat {q : ℕ} (hq : q.Prime) (e : ℕ) :
    σ 1 (q ^ (2 * e)) = sigmaPolyNat e q := by
  rw [sigma_one_prime_pow hq, sigmaPolyNat]

/-- **Palindromic symmetry**: `x ^ (2 * e) * sigmaPolyRat e (1 / x) = sigmaPolyRat e x`
for every `e : ℕ` and nonzero `x : ℚ`. -/
theorem sigmaPolyRat_palindromic (e : ℕ) {x : ℚ} (hx : x ≠ 0) :
    x ^ (2 * e) * sigmaPolyRat e (1 / x) = sigmaPolyRat e x := by
  unfold sigmaPolyRat
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (2 * e + 1),
      x ^ (2 * e) * (1 / x) ^ j = x ^ (2 * e + 1 - 1 - j) := by
    intro j hj
    have hj_le : j ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : 2 * e + 1 - 1 - j = 2 * e - j := by omega
    rw [hsub, one_div, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero j hx), ← pow_add,
      Nat.sub_add_cancel hj_le]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_range_reflect (fun j ↦ x ^ j) (2 * e + 1)

/-- The hyperelliptic involutions `τ±(x, y) = (1 / x, ±y / x ^ e)` preserve the twist curve
`C_{e, d} : d * y ^ 2 = sigmaPolyRat e x`. -/
theorem hyperelliptic_involution_preserves_curve (e : ℕ) {d x y : ℚ} (hx : x ≠ 0)
    (hcurve : d * y ^ 2 = sigmaPolyRat e x) :
    d * (y / x ^ e) ^ 2 = sigmaPolyRat e (1 / x) ∧
    d * (-y / x ^ e) ^ 2 = sigmaPolyRat e (1 / x) := by
  have hpal := sigmaPolyRat_palindromic e hx
  have hxe : x ^ (2 * e) ≠ 0 := pow_ne_zero (2 * e) hx
  have hplus : d * (y / x ^ e) ^ 2 = sigmaPolyRat e (1 / x) := by
    apply mul_left_cancel₀ hxe
    rw [hpal, ← hcurve]
    have hsq : (x ^ e) ^ 2 = x ^ (2 * e) := by rw [← pow_mul, mul_comm]
    have hxe' : x ^ e ≠ 0 := pow_ne_zero e hx
    field_simp [hxe']
    rw [hsq]
    ring
  refine ⟨hplus, ?_⟩
  have hneg : (-y / x ^ e) ^ 2 = (y / x ^ e) ^ 2 := by ring
  rw [hneg]
  exact hplus

/-- Explicit expansion of `sigmaPolyRat 2`. -/
theorem sigmaPolyRat_two (x : ℚ) :
    sigmaPolyRat 2 x = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  unfold sigmaPolyRat
  change ∑ j ∈ Finset.range 5, x ^ j = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- **Exact `e = 2` involution conic**: on `d * y ^ 2 = x ^ 4 + x ^ 3 + x ^ 2 + x + 1`,
the invariant `u = x + x⁻¹` satisfies `d * (y / x) ^ 2 = u ^ 2 + u - 1`. -/
theorem sigma_four_involution_splitting {d x y : ℚ} (hx : x ≠ 0)
    (hcurve : d * y ^ 2 = sigmaPolyRat 2 x) :
    let u := x + x⁻¹
    d * (y / x) ^ 2 = u ^ 2 + u - 1 := by
  rw [sigmaPolyRat_two] at hcurve
  dsimp only
  have hident : (x + x⁻¹) ^ 2 + (x + x⁻¹) - 1 = (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) / x ^ 2 := by
    field_simp [hx]
    ring
  rw [hident, ← hcurve]
  field_simp [hx]

/-- Minimal polynomial `f(u) = u ^ 3 + u ^ 2 - 2 * u - 1` of `2 cos(2π / 7)`. -/
@[expose] def cubicInvolutionFactor (u : ℚ) : ℚ :=
  u ^ 3 + u ^ 2 - 2 * u - 1

/-- Upper elliptic-curve quotient `E_{3, d}^+ : d * z ^ 2 = (u + 2) * (u ^ 3 + u ^ 2 - 2 * u - 1)`. -/
@[expose] def OnEllipticTwistPlus (d u z : ℚ) : Prop :=
  d * z ^ 2 = (u + 2) * cubicInvolutionFactor u

/-- Lower elliptic-curve quotient `E_{3, d}^- : d * z ^ 2 = (u - 2) * (u ^ 3 + u ^ 2 - 2 * u - 1)`. -/
@[expose] def OnEllipticTwistMinus (d u z : ℚ) : Prop :=
  d * z ^ 2 = (u - 2) * cubicInvolutionFactor u

/-- Explicit expansion of `sigmaPolyRat 3`. -/
theorem sigmaPolyRat_three (x : ℚ) :
    sigmaPolyRat 3 x = x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  unfold sigmaPolyRat
  change ∑ j ∈ Finset.range 7, x ^ j = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- **Exact `e = 3` elliptic-curve involution splitting**: every rational point `(x, y)` (`x ≠ 0`)
on the genus-2 twist `C_{3, d} : d * y ^ 2 = x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1`
maps simultaneously to rational points `(u, zPlus) ∈ E_{3, d}^+` and `(u, zMinus) ∈ E_{3, d}^-`
under `u = x + x⁻¹`, `zPlus = (x + 1) * y / x ^ 2`, `zMinus = (x - 1) * y / x ^ 2`. -/
theorem sigma_six_involution_elliptic_splitting {d x y : ℚ} (hx : x ≠ 0)
    (hcurve : d * y ^ 2 = sigmaPolyRat 3 x) :
    let u := x + x⁻¹
    let zPlus := (x + 1) * y / x ^ 2
    let zMinus := (x - 1) * y / x ^ 2
    OnEllipticTwistPlus d u zPlus ∧ OnEllipticTwistMinus d u zMinus := by
  rw [sigmaPolyRat_three] at hcurve
  dsimp only [OnEllipticTwistPlus, OnEllipticTwistMinus, cubicInvolutionFactor]
  have hplus : ((x + x⁻¹) + 2) * ((x + x⁻¹) ^ 3 + (x + x⁻¹) ^ 2 - 2 * (x + x⁻¹) - 1) =
      (x + 1) ^ 2 * (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) / x ^ 4 := by
    field_simp [hx]
    ring
  have hminus : ((x + x⁻¹) - 2) * ((x + x⁻¹) ^ 3 + (x + x⁻¹) ^ 2 - 2 * (x + x⁻¹) - 1) =
      (x - 1) ^ 2 * (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) / x ^ 4 := by
    field_simp [hx]
    ring
  constructor
  · rw [hplus, ← hcurve]
    field_simp [hx]
  · rw [hminus, ← hcurve]
    field_simp [hx]

/-- Exact invariance of the quotient maps `(x, y) ↦ (u, zPlus)` under `τ⁺(x, y) = (x⁻¹, y / x ^ 3)`
and `(x, y) ↦ (u, zMinus)` under `τ⁻(x, y) = (x⁻¹, -y / x ^ 3)`. -/
theorem involution_quotient_invariance {x y : ℚ} (hx : x ≠ 0) :
    (x⁻¹ + (x⁻¹)⁻¹ = x + x⁻¹) ∧
    ((x⁻¹ + 1) * (y / x ^ 3) / (x⁻¹) ^ 2 = (x + 1) * y / x ^ 2) ∧
    ((x⁻¹ - 1) * (-y / x ^ 3) / (x⁻¹) ^ 2 = (x - 1) * y / x ^ 2) := by
  refine ⟨by rw [inv_inv, add_comm], ?_, ?_⟩
  · field_simp [hx]
    ring
  · field_simp [hx]
    ring

/-! ### Section 2 — Discriminants & Explicit Integral Cubic Weierstrass Models -/

/-- Discriminant `a^2 b^2 - 4 b^3 - 4 a^3 c - 27 c^2 + 18 a b c` of a monic cubic
`X ^ 3 + a * X ^ 2 + b * X + c`. -/
@[expose] def cubicDiscriminant (a b c : ℤ) : ℤ :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c

/-- **Discriminant & resultant audit**: `f(u) = u ^ 3 + u ^ 2 - 2 * u - 1` has discriminant
`49 = 7 ^ 2`, `f(2) = 7`, and `f(-2) = -1`, so the quartics `(u + 2) * f(u)` and `(u - 2) * f(u)`
have nonzero discriminants `7 ^ 2` and `7 ^ 4` respectively. -/
theorem cubic_involution_factor_discriminant_49 :
    cubicDiscriminant 1 (-2) (-1) = 49 ∧
    cubicInvolutionFactor 2 = 7 ∧
    cubicInvolutionFactor (-2) = -1 ∧
    cubicDiscriminant 1 (-2) (-1) * (-1 : ℤ) ^ 2 = 7 ^ 2 ∧
    cubicDiscriminant 1 (-2) (-1) * (7 : ℤ) ^ 2 = 7 ^ 4 := by
  unfold cubicDiscriminant cubicInvolutionFactor
  norm_num

/-- Integral short Weierstrass cubic model of `E_{3, d}^+`:
`Y ^ 2 = X ^ 3 - 7 * d ^ 2 * X + 7 * d ^ 3`. -/
@[expose] def OnWeierstrassTwistPlus (d X Y : ℚ) : Prop :=
  Y ^ 2 = X ^ 3 - 7 * d ^ 2 * X + 7 * d ^ 3

/-- Integral cubic Weierstrass model of `E_{3, d}^-`:
`Y ^ 2 = X ^ 3 + 14 * d * X ^ 2 + 49 * d ^ 2 * X + 49 * d ^ 3`. -/
@[expose] def OnWeierstrassTwistMinus (d X Y : ℚ) : Prop :=
  Y ^ 2 = X ^ 3 + 14 * d * X ^ 2 + 49 * d ^ 2 * X + 49 * d ^ 3

/-- Explicit birational equivalence between `E_{3, d}^+` (`u ≠ -2`) and the short Weierstrass
cubic `Y ^ 2 = X ^ 3 - 7 * d ^ 2 * X + 7 * d ^ 3` via `X = 2 * d - d / (u + 2)`,
`Y = d ^ 2 * z / (u + 2) ^ 2`. -/
theorem elliptic_twist_plus_weierstrass_equiv {d u z : ℚ} (hd : d ≠ 0) (hu : u + 2 ≠ 0) :
    OnEllipticTwistPlus d u z ↔
    OnWeierstrassTwistPlus d (2 * d - d / (u + 2)) (d ^ 2 * z / (u + 2) ^ 2) := by
  unfold OnEllipticTwistPlus OnWeierstrassTwistPlus cubicInvolutionFactor
  have hfac : d ^ 3 / (u + 2) ^ 4 ≠ 0 := div_ne_zero (pow_ne_zero 3 hd) (pow_ne_zero 4 hu)
  have hlhs : (d ^ 2 * z / (u + 2) ^ 2) ^ 2 = (d ^ 3 / (u + 2) ^ 4) * (d * z ^ 2) := by
    field_simp [hu]
  have hrhs : (2 * d - d / (u + 2)) ^ 3 - 7 * d ^ 2 * (2 * d - d / (u + 2)) + 7 * d ^ 3 =
      (d ^ 3 / (u + 2) ^ 4) * ((u + 2) * (u ^ 3 + u ^ 2 - 2 * u - 1)) := by
    field_simp [hu]
    ring
  rw [hlhs, hrhs]
  exact (mul_right_inj' hfac).symm

/-- Explicit birational equivalence between `E_{3, d}^-` (`u ≠ 2`) and the integral cubic
Weierstrass curve `Y ^ 2 = X ^ 3 + 14 * d * X ^ 2 + 49 * d ^ 2 * X + 49 * d ^ 3` via
`X = 7 * d / (u - 2)`, `Y = 7 * d ^ 2 * z / (u - 2) ^ 2`. -/
theorem elliptic_twist_minus_weierstrass_equiv {d u z : ℚ} (hd : d ≠ 0) (hu : u - 2 ≠ 0) :
    OnEllipticTwistMinus d u z ↔
    OnWeierstrassTwistMinus d (7 * d / (u - 2)) (7 * d ^ 2 * z / (u - 2) ^ 2) := by
  unfold OnEllipticTwistMinus OnWeierstrassTwistMinus cubicInvolutionFactor
  have hfac : 49 * d ^ 3 / (u - 2) ^ 4 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd)) (pow_ne_zero 4 hu)
  have hlhs : (7 * d ^ 2 * z / (u - 2) ^ 2) ^ 2 =
      (49 * d ^ 3 / (u - 2) ^ 4) * (d * z ^ 2) := by
    field_simp [hu]
    ring
  have hrhs : (7 * d / (u - 2)) ^ 3 + 14 * d * (7 * d / (u - 2)) ^ 2 +
      49 * d ^ 2 * (7 * d / (u - 2)) + 49 * d ^ 3 =
      (49 * d ^ 3 / (u - 2) ^ 4) * ((u - 2) * (u ^ 3 + u ^ 2 - 2 * u - 1)) := by
    field_simp [hu]
    ring
  rw [hlhs, hrhs]
  exact (mul_right_inj' hfac).symm

/-- Exact Weierstrass discriminants of the two integral models:
`Δ(E_{3, d}^+) = 2 ^ 4 * 7 ^ 2 * d ^ 6` and `Δ(E_{3, d}^-) = 2 ^ 4 * 7 ^ 4 * d ^ 6`. -/
theorem weierstrass_twists_discriminants (d : ℤ) :
    16 * cubicDiscriminant 0 (-7 * d ^ 2) (7 * d ^ 3) = 2 ^ 4 * 7 ^ 2 * d ^ 6 ∧
    16 * cubicDiscriminant (14 * d) (49 * d ^ 2) (49 * d ^ 3) = 2 ^ 4 * 7 ^ 4 * d ^ 6 := by
  unfold cubicDiscriminant
  constructor <;> ring

/-- **Bad-reduction primality audit**: any prime `r` dividing either Weierstrass discriminant
`2 ^ 4 * 7 ^ 2 * d ^ 6` or `2 ^ 4 * 7 ^ 4 * d ^ 6` divides `2 * 7 * d`. -/
theorem bad_reduction_primes_dvd_two_mul_seven_mul_d {r d : ℕ} (hr : r.Prime)
    (hdvd : r ∣ 2 ^ 4 * 7 ^ 2 * d ^ 6 ∨ r ∣ 2 ^ 4 * 7 ^ 4 * d ^ 6) :
    r ∣ 2 * 7 * d := by
  have hstep : ∀ k : ℕ, r ∣ 2 ^ 4 * 7 ^ k * d ^ 6 → r ∣ 2 * 7 * d := by
    intro k hk
    rcases hr.dvd_mul.mp hk with h27 | hd6
    · rcases hr.dvd_mul.mp h27 with h2 | h7
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h2) 7) d
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h7) 2) d
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hd6) (2 * 7)
  rcases hdvd with h1 | h2
  · exact hstep 2 h1
  · exact hstep 4 h2

/-! ### Section 3 — Specialization to Odd Perfect Numbers (`OddPerfectParams`) -/

private theorem radical_eq_self_of_squarefree {d : ℕ} (hd : Squarefree d) :
    radical d = d := by
  unfold radical
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd.ne_zero]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hge : 1 ≤ d.factorization r :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ hr))
  have hle : d.factorization r ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ d.factorization r := by omega
    have hr2 : r ^ 2 ∣ d := (hrp.pow_dvd_iff_le_factorization hd.ne_zero).mpr h2
    rw [sq] at hr2
    exact hrp.not_isUnit (hd r hr2)
  have heq : d.factorization r = 1 := by omega
  rw [heq, pow_one]

private theorem prod_primes_pos {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) :
    0 < ∏ r ∈ T, r :=
  Finset.prod_pos fun r hr ↦ (hT r hr).pos

private theorem primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) :
    (∏ r ∈ T, r).primeFactors = T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)
    rw [Nat.primeFactors_mul hap.ne_zero (prod_primes_pos hs).ne', hap.primeFactors, ih hs]
    rfl

private theorem squarefree_prod_primes {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) :
    Squarefree (∏ r ∈ T, r) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime a (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr ↦
        (Nat.coprime_primes hap (hs r hr)).mpr (fun heq ↦ ha (heq ▸ hr))
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, hap.squarefree, ih hs⟩

private theorem coprime_euler_prime_index {n : ℕ} (P : OddPerfectParams n) :
    Nat.Coprime P.p P.index := by
  have h1 : Nat.Coprime P.p (P.s * P.u) := (Nat.coprime_mul_iff_right.mp P.hcop).1
  have hs : Nat.Coprime P.p P.s := (Nat.coprime_mul_iff_right.mp h1).1
  have hu : Nat.Coprime P.p P.u := (Nat.coprime_mul_iff_right.mp h1).2
  exact hs.mul_right (hu.pow_right 2)

private theorem euler_prime_not_mem_index_primeFactors {n : ℕ} (P : OddPerfectParams n) :
    P.p ∉ P.index.primeFactors := by
  intro hp_mem
  have hdvd : P.p ∣ P.index := Nat.dvd_of_mem_primeFactors hp_mem
  have h1 : P.p ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl P.p) hdvd
    rwa [(coprime_euler_prime_index P).gcd_eq_one] at this
  exact P.hp_prime.not_dvd_one h1

/-- **General OPN squarefree decomposition**: for every prime `q ∈ P.m.primeFactors` with
`e = P.m.factorization q`, `σ(q ^ (2 * e)) = d * w ^ 2` where `d` is squarefree,
`d.primeFactors ⊆ insert P.p P.index.primeFactors`, and `d ∣ P.p * radical P.index`. -/
theorem opn_prime_factor_sigma_squarefree_decomp {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.m.primeFactors) :
    ∃ d w : ℕ, 0 < d ∧ 0 < w ∧ Squarefree d ∧
      d.primeFactors ⊆ insert P.p P.index.primeFactors ∧
      d ∣ P.p * radical P.index ∧
      d * w ^ 2 = sigmaPolyNat (P.m.factorization q) q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hσ_dvd : σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
    have hprod := sigma_one_eq_prod_primeFactors hm2_ne
    have hpf : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
    have hfac : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by
      rw [Nat.factorization_pow]
      simp
    have hdvd_m : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
      rw [hprod, ← hfac]
      exact Finset.dvd_prod_of_mem (fun r ↦ σ 1 (r ^ (P.m ^ 2).factorization r)) (hpf ▸ hq)
    have hσm : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
      rw [P.hsigma_m]
      dsimp only [OddPerfectParams.index]
      ring
    rwa [hσm] at hdvd_m
  have hσ_eq : σ 1 (q ^ (2 * P.m.factorization q)) = sigmaPolyNat (P.m.factorization q) q :=
    sigma_one_prime_pow_even_eq_sigmaPolyNat hqp (P.m.factorization q)
  have hσ_pos : 0 < sigmaPolyNat (P.m.factorization q) q := by
    unfold sigmaPolyNat
    exact Finset.sum_pos (fun j _ ↦ pow_pos hqp.pos j) ⟨0, by simp⟩
  obtain ⟨d, w, hd_pos, hw_pos, hw2d_eq, hd_sf⟩ := Nat.sq_mul_squarefree_of_pos hσ_pos
  have hdw_eq : d * w ^ 2 = sigmaPolyNat (P.m.factorization q) q := by
    rw [mul_comm, hw2d_eq]
  have hd_dvd_prod : d ∣ P.p ^ P.α * P.index := by
    refine dvd_trans ⟨w ^ 2, hdw_eq.symm⟩ ?_
    rwa [← hσ_eq]
  have hd_sub : d.primeFactors ⊆ insert P.p P.index.primeFactors := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ P.p ^ P.α * P.index := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hd_dvd_prod
    rcases hrp.dvd_mul.mp hrd with hrpα | hridx
    · have hrp' : r ∣ P.p := hrp.dvd_of_dvd_pow hrpα
      have hreq : r = P.p := (Nat.prime_dvd_prime_iff_eq hrp P.hp_prime).mp hrp'
      exact Finset.mem_insert.mpr (Or.inl hreq)
    · exact Finset.mem_insert.mpr
        (Or.inr (Nat.mem_primeFactors.mpr ⟨hrp, hridx, hidx_pos.ne'⟩))
  have hd_dvd_rad : d ∣ P.p * radical P.index := by
    have hprod_ins : ∏ r ∈ insert P.p P.index.primeFactors, r = P.p * radical P.index := by
      rw [Finset.prod_insert (euler_prime_not_mem_index_primeFactors P)]
      rfl
    rw [← radical_eq_self_of_squarefree hd_sf, ← hprod_ins]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hd_sub
  exact ⟨d, w, hd_pos, hw_pos, hd_sf, hd_sub, hd_dvd_rad, hdw_eq⟩

/-- **OPN `e = 3` involution elliptic-curve points**: every prime `q ∣ m` with `v_q(m) = 3`
produces simultaneous rational points `(u, zPlus) ∈ E_{3, d}^+` and `(u, zMinus) ∈ E_{3, d}^-`
with `d ∣ P.p * radical P.index` squarefree, `u = q + q⁻¹ > 2`, and `zPlus, zMinus > 0`. -/
theorem opn_exp_three_involution_elliptic_points {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.m.primeFactors) (he : P.m.factorization q = 3) :
    ∃ d w : ℕ, 0 < d ∧ 0 < w ∧ Squarefree d ∧ d ∣ P.p * radical P.index ∧
      d * w ^ 2 = σ 1 (q ^ 6) ∧
      let u : ℚ := (q : ℚ) + (q : ℚ)⁻¹
      let zPlus : ℚ := ((q : ℚ) + 1) * (w : ℚ) / (q : ℚ) ^ 2
      let zMinus : ℚ := ((q : ℚ) - 1) * (w : ℚ) / (q : ℚ) ^ 2
      OnEllipticTwistPlus (d : ℚ) u zPlus ∧
      OnEllipticTwistMinus (d : ℚ) u zMinus ∧
      2 < u ∧ 0 < zPlus ∧ 0 < zMinus := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  obtain ⟨d, w, hd_pos, hw_pos, hd_sf, _, hd_dvd, hdw_eq⟩ :=
    opn_prime_factor_sigma_squarefree_decomp P hq
  rw [he] at hdw_eq
  have hσ6 : d * w ^ 2 = σ 1 (q ^ 6) := by
    rw [hdw_eq, ← sigma_one_prime_pow_even_eq_sigmaPolyNat hqp 3]
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqp.pos
  have hq_two : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqp.two_le
  have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
  have hcurve : (d : ℚ) * (w : ℚ) ^ 2 = sigmaPolyRat 3 (q : ℚ) := by
    rw [sigmaPolyRat_natCast]
    exact_mod_cast hdw_eq
  have hsplit := sigma_six_involution_elliptic_splitting hq_ne hcurve
  have hu_gt : (2 : ℚ) < (q : ℚ) + (q : ℚ)⁻¹ := by
    have hdiff : (q : ℚ) + (q : ℚ)⁻¹ - 2 = ((q : ℚ) - 1) ^ 2 / (q : ℚ) := by
      field_simp [hq_ne]
      ring
    have hpos : (0 : ℚ) < ((q : ℚ) - 1) ^ 2 / (q : ℚ) := by
      have hqm1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      positivity
    linarith
  have hw_qpos : (0 : ℚ) < (w : ℚ) := by exact_mod_cast hw_pos
  have hzPlus_pos : (0 : ℚ) < ((q : ℚ) + 1) * (w : ℚ) / (q : ℚ) ^ 2 := by positivity
  have hzMinus_pos : (0 : ℚ) < ((q : ℚ) - 1) * (w : ℚ) / (q : ℚ) ^ 2 := by
    have hqm1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    positivity
  exact ⟨d, w, hd_pos, hw_pos, hd_sf, hd_dvd, hσ6, hsplit.1, hsplit.2,
    hu_gt, hzPlus_pos, hzMinus_pos⟩

/-- **OPN `e = 3` Weierstrass elliptic-curve points**: transfers the rational points of
`opn_exp_three_involution_elliptic_points` onto the integral cubic Weierstrass twists
`OnWeierstrassTwistPlus` and `OnWeierstrassTwistMinus`. -/
theorem opn_exp_three_weierstrass_points {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.m.primeFactors) (he : P.m.factorization q = 3) :
    ∃ d : ℕ, 0 < d ∧ Squarefree d ∧ d ∣ P.p * radical P.index ∧
      (∃ X Y : ℚ, OnWeierstrassTwistPlus (d : ℚ) X Y ∧ 0 < Y) ∧
      (∃ X Y : ℚ, OnWeierstrassTwistMinus (d : ℚ) X Y ∧ 0 < X ∧ 0 < Y) := by
  obtain ⟨d, w, hd_pos, _, hd_sf, hd_dvd, _, hplus, hminus, hu_gt, hzP_pos, hzM_pos⟩ :=
    opn_exp_three_involution_elliptic_points P hq he
  set u : ℚ := (q : ℚ) + (q : ℚ)⁻¹
  set zPlus : ℚ := ((q : ℚ) + 1) * (w : ℚ) / (q : ℚ) ^ 2
  set zMinus : ℚ := ((q : ℚ) - 1) * (w : ℚ) / (q : ℚ) ^ 2
  have hd_qpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
  have hd_ne : (d : ℚ) ≠ 0 := hd_qpos.ne'
  have huP_pos : (0 : ℚ) < u + 2 := by linarith
  have huM_pos : (0 : ℚ) < u - 2 := by linarith
  refine ⟨d, hd_pos, hd_sf, hd_dvd, ?_, ?_⟩
  · refine ⟨2 * (d : ℚ) - (d : ℚ) / (u + 2), (d : ℚ) ^ 2 * zPlus / (u + 2) ^ 2, ?_, ?_⟩
    · exact (elliptic_twist_plus_weierstrass_equiv hd_ne huP_pos.ne').mp hplus
    · positivity
  · refine ⟨7 * (d : ℚ) / (u - 2), 7 * (d : ℚ) ^ 2 * zMinus / (u - 2) ^ 2, ?_, ?_, ?_⟩
    · exact (elliptic_twist_minus_weierstrass_equiv hd_ne huM_pos.ne').mp hminus
    · positivity
    · positivity

/-! ### Section 4 — Conditional Uniform Mordell–Lang Cardinality Bound -/

/-- **Conditional Uniform Mordell–Lang cardinality bound on fixed-exponent OPN primes**:
for every fixed `e ≥ 3`, assuming `UniformMordellHyperellipticTwistStmt`, there exists
`c ≥ 2` depending only on `e` such that for every odd perfect number `n` with canonical
parametrization `P : OddPerfectParams n`, the number of primes `q ∣ m` with `v_q(m) = e`
satisfies
`#{q ∈ m.primeFactors | v_q(m) = e} ≤ 2 ^ (ω(index) + 1) * c ^ (1 + 2 * (e - 1) * (3 + ω(2e + 1) + ω(index) + 1))`. -/
theorem opn_fixed_exp_prime_count_bound_of_uniform_mordell
    (hUM : UniformMordellHyperellipticTwistStmt) {e : ℕ} (he : 3 ≤ e) :
    ∃ c : ℕ, 2 ≤ c ∧
      ∀ (n : ℕ) (P : OddPerfectParams n),
        (P.m.primeFactors.filter fun q ↦ P.m.factorization q = e).card ≤
          2 ^ (omega P.index + 1) *
            c ^ (1 + 2 * (e - 1) * (3 + omega (2 * e + 1) + omega P.index + 1)) := by
  classical
  obtain ⟨c, hc2, hcurve⟩ := hUM e he
  refine ⟨c, hc2, fun n P ↦ ?_⟩
  let Q : Finset ℕ := P.m.primeFactors.filter fun q ↦ P.m.factorization q = e
  let U : Finset ℕ := insert P.p P.index.primeFactors
  have hU_prime : ∀ r ∈ U, r.Prime := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_idx
    · exact P.hp_prime
    · exact Nat.prime_of_mem_primeFactors hr_idx
  have hU_card : U.card = omega P.index + 1 := by
    rw [Finset.card_insert_of_notMem (euler_prime_not_mem_index_primeFactors P)]
    rfl
  let M : ℕ := c ^ (1 + 2 * (e - 1) * (3 + omega (2 * e + 1) + omega P.index + 1))
  have hexS : ∀ T : Finset ℕ, T ∈ U.powerset →
      ∃ S : Finset ℕ,
        (∀ x : ℕ, 1 ≤ x →
          (∃ y : ℕ, (∏ r ∈ T, r) * y ^ 2 = ∑ j ∈ Finset.range (2 * e + 1), x ^ j) → x ∈ S) ∧
        S.card ≤ M := by
    intro T hT
    have hT_sub : T ⊆ U := Finset.mem_powerset.mp hT
    have hT_prime : ∀ r ∈ T, r.Prime := fun r hr ↦ hU_prime r (hT_sub hr)
    have hd_pos : 1 ≤ ∏ r ∈ T, r := prod_primes_pos hT_prime
    have hd_sf : Squarefree (∏ r ∈ T, r) := squarefree_prod_primes hT_prime
    obtain ⟨S, hS_mem, hS_card⟩ := hcurve (∏ r ∈ T, r) hd_pos hd_sf
    have hω_le : omega (∏ r ∈ T, r) ≤ omega P.index + 1 := by
      rw [← hU_card]
      unfold omega
      rw [primeFactors_prod_primes hT_prime]
      exact Finset.card_le_card hT_sub
    have hexp_le : 1 + 2 * (e - 1) * (3 + omega (2 * e + 1) + omega (∏ r ∈ T, r)) ≤
        1 + 2 * (e - 1) * (3 + omega (2 * e + 1) + omega P.index + 1) := by
      have hinner : 3 + omega (2 * e + 1) + omega (∏ r ∈ T, r) ≤
          3 + omega (2 * e + 1) + omega P.index + 1 := by omega
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (2 * (e - 1)) hinner) 1
    exact ⟨S, hS_mem, le_trans hS_card (Nat.pow_le_pow_right (by omega) hexp_le)⟩
  let Sfun : Finset ℕ → Finset ℕ := fun T ↦
    if h : T ∈ U.powerset then Classical.choose (hexS T h) else ∅
  have hQ_sub : Q ⊆ U.powerset.biUnion Sfun := by
    intro q hqQ
    have hq_mem : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hqQ).1
    have hq_exp : P.m.factorization q = e := (Finset.mem_filter.mp hqQ).2
    have hq_one : 1 ≤ q := (Nat.prime_of_mem_primeFactors hq_mem).one_le
    obtain ⟨d, w, _, _, hd_sf, hd_sub, _, hdw_eq⟩ :=
      opn_prime_factor_sigma_squarefree_decomp P hq_mem
    rw [hq_exp] at hdw_eq
    have hT_mem : d.primeFactors ∈ U.powerset := Finset.mem_powerset.mpr hd_sub
    refine Finset.mem_biUnion.mpr ⟨d.primeFactors, hT_mem, ?_⟩
    have hspec := Classical.choose_spec (hexS d.primeFactors hT_mem)
    have hd_prod : ∏ r ∈ d.primeFactors, r = d := radical_eq_self_of_squarefree hd_sf
    have hq_in : q ∈ Classical.choose (hexS d.primeFactors hT_mem) :=
      hspec.1 q hq_one ⟨w, by rw [hd_prod]; exact hdw_eq⟩
    dsimp only [Sfun]
    rw [dite_eq_left hT_mem]
    exact hq_in
  calc
    Q.card ≤ (U.powerset.biUnion Sfun).card := Finset.card_le_card hQ_sub
    _ ≤ ∑ T ∈ U.powerset, (Sfun T).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ U.powerset, M := by
      refine Finset.sum_le_sum fun T hT ↦ ?_
      dsimp only [Sfun]
      rw [dite_eq_left hT]
      exact (Classical.choose_spec (hexS T hT)).2
    _ = U.powerset.card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ U.card * M := by rw [Finset.card_powerset]
    _ = 2 ^ (omega P.index + 1) * M := by rw [hU_card]

/-- Exact `e = 3` specialization of `opn_fixed_exp_prime_count_bound_of_uniform_mordell`,
using `ω(7) = 1` to simplify the exponent to `21 + 4 * ω(index)`. -/
theorem opn_exp_three_prime_count_bound_of_uniform_mordell
    (hUM : UniformMordellHyperellipticTwistStmt) :
    ∃ c : ℕ, 2 ≤ c ∧
      ∀ (n : ℕ) (P : OddPerfectParams n),
        (P.m.primeFactors.filter fun q ↦ P.m.factorization q = 3).card ≤
          2 ^ (omega P.index + 1) * c ^ (21 + 4 * omega P.index) := by
  obtain ⟨c, hc2, hbound⟩ := opn_fixed_exp_prime_count_bound_of_uniform_mordell hUM (e := 3) (by decide)
  refine ⟨c, hc2, fun n P ↦ ?_⟩
  have hω7 : omega 7 = 1 := by
    unfold omega
    rw [(by norm_num : Nat.Prime 7).primeFactors]
    simp
  have h := hbound n P
  have hexp : 1 + 2 * (3 - 1) * (3 + omega (2 * 3 + 1) + omega P.index + 1) =
      21 + 4 * omega P.index := by
    change 1 + 2 * (3 - 1) * (3 + omega 7 + omega P.index + 1) = 21 + 4 * omega P.index
    rw [hω7]
    omega
  rwa [hexp] at h

/-! ### Section 5 — Anti-Spoof & Sharpness Filter -/

private theorem factorization_descartes_m_le_one (q : ℕ) :
    (3003 : ℕ).factorization q ≤ 1 := by
  have h3003 : (3003 : ℕ) = 3 * (7 * (11 * 13)) := by norm_num
  rw [h3003,
    Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide),
    (by norm_num : Nat.Prime 3).factorization,
    (by norm_num : Nat.Prime 7).factorization,
    (by norm_num : Nat.Prime 11).factorization,
    (by norm_num : Nat.Prime 13).factorization]
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

private theorem factorization_voight_m_le_two (q : ℕ) :
    (13167 : ℕ).factorization q ≤ 2 := by
  have h13167 : (13167 : ℕ) = 3 ^ 2 * (7 * (11 * 19)) := by norm_num
  rw [h13167,
    Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_pow,
    (by norm_num : Nat.Prime 3).factorization,
    (by norm_num : Nat.Prime 7).factorization,
    (by norm_num : Nat.Prime 11).factorization,
    (by norm_num : Nat.Prime 19).factorization]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  split_ifs <;> omega

/-- **Anti-spoof & sharpness filter**:
1. Excludes Descartes's spoof (`m = 3003 = 3 · 7 · 11 · 13`, all `e_q ≤ 1`) and Voight's spoof
   (`m = 13167 = 3² · 7 · 11 · 19`, all `e_q ≤ 2`) from the `e = 3` stratum.
2. Certifies concrete rational points on `E_{3, d}^±` at `x = 1` (`d = 7`), `x = 3` (`d = 1093`,
   first base-2 Wieferich prime), and `d = 1` (`u = ±1`). -/
theorem descartes_and_voight_involution_filter :
    IsSpoofPerfect descartesSpoof ∧
    ((3003 : ℕ).primeFactors.filter fun q ↦ (3003 : ℕ).factorization q = 3) = ∅ ∧
    (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧
    ((13167 : ℕ).primeFactors.filter fun q ↦ (13167 : ℕ).factorization q = 3) = ∅ ∧
    (∀ q : ℕ, (13167 : ℕ).factorization q ≤ 2) ∧
    (sigmaPolyNat 3 1 = 7 ∧ OnEllipticTwistPlus 7 2 2 ∧ OnEllipticTwistMinus 7 2 0) ∧
    (sigmaPolyNat 3 3 = 1093 ∧ Nat.Prime 1093 ∧
      OnEllipticTwistPlus 1093 (10 / 3) (4 / 9) ∧
      OnEllipticTwistMinus 1093 (10 / 3) (2 / 9)) ∧
    (OnEllipticTwistPlus 1 (-1) 1 ∧ OnEllipticTwistMinus 1 1 1) := by
  have hD_empty :
      ((3003 : ℕ).primeFactors.filter fun q ↦ (3003 : ℕ).factorization q = 3) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun q _ h ↦ by
      have := factorization_descartes_m_le_one q; omega
  have hV_empty :
      ((13167 : ℕ).primeFactors.filter fun q ↦ (13167 : ℕ).factorization q = 3) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun q _ h ↦ by
      have := factorization_voight_m_le_two q; omega
  refine ⟨descartesSpoof_isSpoofPerfect, hD_empty, factorization_descartes_m_le_one,
    hV_empty, factorization_voight_m_le_two, ?_, ?_, ?_⟩
  · refine ⟨by unfold sigmaPolyNat; decide, ?_, ?_⟩
    · unfold OnEllipticTwistPlus cubicInvolutionFactor; norm_num
    · unfold OnEllipticTwistMinus cubicInvolutionFactor; norm_num
  · refine ⟨by unfold sigmaPolyNat; decide, by norm_num, ?_, ?_⟩
    · unfold OnEllipticTwistPlus cubicInvolutionFactor; norm_num
    · unfold OnEllipticTwistMinus cubicInvolutionFactor; norm_num
  · constructor
    · unfold OnEllipticTwistPlus cubicInvolutionFactor; norm_num
    · unfold OnEllipticTwistMinus cubicInvolutionFactor; norm_num

end Strategy.Proofs
