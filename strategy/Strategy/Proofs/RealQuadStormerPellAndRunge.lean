module

public import Assumptions.Helpers
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.ImagQuadMinkowskiBounds
import Strategy.Proofs.ImagQuadUniversalDescentAndGenus
import Strategy.Proofs.NagellLjunggren

/-! # Generalized Pell Engine (Pure `ℤ`), Negative Nagell–Ljunggren, Effective Runge & `Φ₃/Φ₆` Duality -/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### Block 1 — Pure-`ℤ` Størmer–Ljunggren Generalized Pell Engine -/

/-- Minimal positive solution predicate for `a * X ^ 2 = 1 + b * Y ^ 2`. -/
@[expose] def IsMinGenPell (a b X₁ Y₁ : ℕ) : Prop :=
  a * X₁ ^ 2 = 1 + b * Y₁ ^ 2 ∧ ∀ X Y : ℕ, a * X ^ 2 = 1 + b * Y ^ 2 → X₁ ≤ X

/-- Orbit sequence generated from `(X₁, Y₁)` by `(2 * a * X₁ ^ 2 - 1, 2 * X₁ * Y₁)`. -/
@[expose] def genPellPair (a b X₁ Y₁ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (X₁, Y₁)
  | n + 1 => let (X, Y) := genPellPair a b X₁ Y₁ n
             ((2 * a * X₁ ^ 2 - 1) * X + 2 * b * X₁ * Y₁ * Y, 2 * a * X₁ * Y₁ * X + (2 * a * X₁ ^ 2 - 1) * Y)

private lemma genPell_sol_pos {a b X Y : ℕ} (ha : 2 ≤ a) (heq : a * X ^ 2 = 1 + b * Y ^ 2) : 1 ≤ X ∧ 1 ≤ Y := by
  have hX : 1 ≤ X := by by_contra h; rw [show X = 0 by omega, zero_pow (by decide), mul_zero] at heq; omega
  refine ⟨hX, ?_⟩; by_contra h; rw [show Y = 0 by omega, zero_pow (by decide), mul_zero, add_zero] at heq
  have := Nat.mul_le_mul ha (Nat.one_le_pow 2 X hX); omega

private lemma exists_minGenPell {a b : ℕ} (h : ∃ X Y : ℕ, a * X ^ 2 = 1 + b * Y ^ 2) : ∃ X₁ Y₁ : ℕ, IsMinGenPell a b X₁ Y₁ := by
  classical exact ⟨Nat.find h, (Nat.find_spec h).choose, (Nat.find_spec h).choose_spec, fun X Y hXY ↦ Nat.find_min' h ⟨Y, hXY⟩⟩

private lemma cast_pell {a b x y : ℕ} (h : a * x ^ 2 = 1 + b * y ^ 2) : (a : ℤ) * x ^ 2 - (b : ℤ) * y ^ 2 = 1 := by
  have : ((a * x ^ 2 : ℕ) : ℤ) = ((1 + b * y ^ 2 : ℕ) : ℤ) := congrArg Nat.cast h; push_cast at this; linarith

private lemma genPell_unit_eq {a b X Y : ℕ} (ha : 2 ≤ a) (heq : a * X ^ 2 = 1 + b * Y ^ 2) : (2 * a * X ^ 2 - 1) ^ 2 = 1 + a * b * (2 * X * Y) ^ 2 := by
  have h1 := cast_pell heq; refine Int.natCast_inj.mp ?_
  rw [Nat.cast_pow, Nat.cast_sub (Nat.mul_le_mul (by omega : 1 ≤ 2 * a) (Nat.one_le_pow 2 X (genPell_sol_pos ha heq).1))]; push_cast; linear_combination (4 * (a : ℤ) * (X : ℤ) ^ 2) * h1

private lemma genPellPair_fst_mod_two {a b X₁ Y₁ : ℕ} (ha : 2 ≤ a) (h1 : a * X₁ ^ 2 = 1 + b * Y₁ ^ 2) (n : ℕ) : (genPellPair a b X₁ Y₁ n).1 % 2 = X₁ % 2 := by
  have hU : (2 * a * X₁ ^ 2 - 1) % 2 = 1 := by have := Nat.mul_le_mul ha (Nat.one_le_pow 2 X₁ (genPell_sol_pos ha h1).1); rw [mul_assoc]; omega
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((2 * a * X₁ ^ 2 - 1) * (genPellPair a b X₁ Y₁ n).1 + 2 * b * X₁ * Y₁ * (genPellPair a b X₁ Y₁ n).2) % 2 = X₁ % 2
    have hV : (2 * b * X₁ * Y₁ * (genPellPair a b X₁ Y₁ n).2) % 2 = 0 := by rw [show 2 * b * X₁ * Y₁ * (genPellPair a b X₁ Y₁ n).2 = 2 * (b * X₁ * Y₁ * (genPellPair a b X₁ Y₁ n).2) by ring]; omega
    rw [Nat.add_mod, hV, add_zero, Nat.mod_mod, Nat.mul_mod, hU, one_mul, Nat.mod_mod, ih]

private lemma eq_of_sf_mul_sq {a b x y : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hx : 0 < x) (hy : 0 < y) (heq : a * x ^ 2 = b * y ^ 2) : a = b := by
  have hfac : a.factorization = b.factorization := by
    ext p; by_cases hp : p.Prime
    · have hle : ∀ {s : ℕ}, Squarefree s → s.factorization p ≤ 1 := fun {s} hs ↦ by by_contra h; exact hp.not_isUnit (hs p (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hs.ne_zero).mpr (by omega)))
      have hm : ∀ {s t : ℕ}, Squarefree s → 0 < t → (s * t ^ 2).factorization p = s.factorization p + 2 * t.factorization p := fun {s t} hs ht ↦ by rw [Nat.factorization_mul hs.ne_zero (pow_ne_zero 2 ht.ne'), add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul]
      have := hle ha; have := hle hb; have hL := hm ha hx; have := hm hb hy; rw [heq] at hL; omega
    · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]
  rw [← Nat.prod_factorization_pow_eq_self ha.ne_zero, ← Nat.prod_factorization_pow_eq_self hb.ne_zero, hfac]

/-- **Fundamental unit minimality (pure `ℤ`)**: minimal `(X₁, Y₁)` of `a * X ^ 2 = 1 + b * Y ^ 2` gives `2 * a * X₁ ^ 2 - 1 ≤ U`. -/
theorem genPell_fundamental_unit_min {a b X₁ Y₁ U V : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hmin : IsMinGenPell a b X₁ Y₁) (hV : 1 ≤ V) (hUV : U ^ 2 = 1 + a * b * V ^ 2) : 2 * a * X₁ ^ 2 - 1 ≤ U := by
  have ⟨hX₁, hY₁⟩ := genPell_sol_pos ha hmin.1; have h1Z := cast_pell hmin.1
  have hUVZ : (U : ℤ) ^ 2 - (a : ℤ) * b * V ^ 2 = 1 := by have := cast_pell (a := 1) (b := a * b) (by simpa only [one_mul] using hUV); push_cast at this; linarith
  set X₂ : ℤ := (U : ℤ) * X₁ - (b : ℤ) * V * Y₁; set Y₂ : ℤ := (U : ℤ) * Y₁ - (a : ℤ) * V * X₁
  have hEq₂ : (a : ℤ) * X₂ ^ 2 - (b : ℤ) * Y₂ ^ 2 = 1 := by rw [show (a : ℤ) * X₂ ^ 2 - (b : ℤ) * Y₂ ^ 2 = ((U : ℤ) ^ 2 - (a : ℤ) * b * V ^ 2) * ((a : ℤ) * X₁ ^ 2 - (b : ℤ) * Y₁ ^ 2) by dsimp only [X₂, Y₂]; ring, hUVZ, h1Z, one_mul]
  have hX₂_pos : 0 < X₂ := by
    have : ((U : ℤ) * X₁) ^ 2 - ((b : ℤ) * V * Y₁) ^ 2 = (X₁ : ℤ) ^ 2 + (b : ℤ) * V ^ 2 := by linear_combination (X₁ : ℤ) ^ 2 * hUVZ + (b : ℤ) * (V : ℤ) ^ 2 * h1Z
    have : (0 : ℤ) < (X₁ : ℤ) ^ 2 + (b : ℤ) * V ^ 2 := by positivity
    have := lt_of_pow_lt_pow_left₀ 2 (by positivity : (0 : ℤ) ≤ (U : ℤ) * X₁) (by linarith : ((b : ℤ) * V * Y₁) ^ 2 < ((U : ℤ) * X₁) ^ 2); dsimp only [X₂]; omega
  have hX₁_le : (X₁ : ℤ) ≤ X₂ := by have := hmin.2 X₂.natAbs Y₂.natAbs (Int.natCast_inj.mp (by push_cast; rw [sq_abs, sq_abs]; linarith)); have : (X₂.natAbs : ℤ) = X₂ := Int.natAbs_of_nonneg (le_of_lt hX₂_pos); omega
  have hU2 : 2 ≤ U := by have : 3 ≤ U ^ 2 := by have := Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.one_le_pow 2 V hV); omega
                         by_contra h; have := Nat.pow_le_pow_left (by omega : U ≤ 1) 2; omega
  have hineq : ((b : ℤ) * V * Y₁) ^ 2 ≤ (((U : ℤ) - 1) * X₁) ^ 2 := (sq_le_sq₀ (by positivity) (mul_nonneg (by omega) (by positivity))).mpr (by dsimp only [X₂] at hX₁_le; linarith)
  have hnn : 0 ≤ ((U : ℤ) - 1) * ((U : ℤ) + 1 - 2 * (a : ℤ) * X₁ ^ 2) := by
    rw [← show (a : ℤ) * (((U : ℤ) - 1) * X₁) ^ 2 - (a : ℤ) * ((b : ℤ) * V * Y₁) ^ 2 = ((U : ℤ) - 1) * ((U : ℤ) + 1 - 2 * (a : ℤ) * X₁ ^ 2) by linear_combination ((b : ℤ) * (Y₁ : ℤ) ^ 2) * hUVZ + ((U : ℤ) ^ 2 - 1) * h1Z]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hineq (by omega))
  exact Int.ofNat_le.mp (by rw [Nat.cast_sub (Nat.mul_le_mul (by omega : 1 ≤ 2 * a) (Nat.one_le_pow 2 X₁ hX₁))]; push_cast; linarith [nonneg_of_mul_nonneg_right hnn (by omega : (0 : ℤ) < (U : ℤ) - 1)])

/-- **Pure-`ℤ` Vieta descent** for `a * X ^ 2 = 1 + b * Y ^ 2` (`0` uses of `Real.sqrt`). -/
theorem genPell_vieta_descent_int {a b X₁ Y₁ X Y : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hmin : IsMinGenPell a b X₁ Y₁) (hEq : a * X ^ 2 = 1 + b * Y ^ 2) (hgt : X₁ < X) :
    let U₁ : ℤ := 2 * (a : ℤ) * X₁ ^ 2 - 1; let V₁ : ℤ := 2 * (X₁ : ℤ) * Y₁
    let X' : ℤ := U₁ * X - (b : ℤ) * V₁ * Y; let Y' : ℤ := U₁ * Y - (a : ℤ) * V₁ * X
    1 ≤ X' ∧ X' < (X : ℤ) ∧ 1 ≤ Y' ∧ (a : ℤ) * X' ^ 2 = 1 + (b : ℤ) * Y' ^ 2 ∧ (X : ℤ) = U₁ * X' + (b : ℤ) * V₁ * Y' ∧ (Y : ℤ) = (a : ℤ) * V₁ * X' + U₁ * Y' := by
  have ⟨hX₁, hY₁⟩ := genPell_sol_pos ha hmin.1; have ⟨hX, hY⟩ := genPell_sol_pos ha hEq; have h1Z := cast_pell hmin.1; have hEqZ := cast_pell hEq
  dsimp only; set U₁ : ℤ := 2 * (a : ℤ) * X₁ ^ 2 - 1; set V₁ : ℤ := 2 * (X₁ : ℤ) * Y₁
  set X' : ℤ := U₁ * X - (b : ℤ) * V₁ * Y; set Y' : ℤ := U₁ * Y - (a : ℤ) * V₁ * X
  have hU₁3 : 3 ≤ U₁ := by have : (2 : ℤ) ≤ (a : ℤ) * X₁ ^ 2 := by exact_mod_cast Nat.mul_le_mul ha (Nat.one_le_pow 2 X₁ hX₁)
                           dsimp only [U₁]; linarith
  have hUV₁ : U₁ ^ 2 - (a : ℤ) * b * V₁ ^ 2 = 1 := by dsimp only [U₁, V₁]; linear_combination (4 * (a : ℤ) * (X₁ : ℤ) ^ 2) * h1Z
  have hEq' : (a : ℤ) * X' ^ 2 = 1 + (b : ℤ) * Y' ^ 2 := by linarith [show (a : ℤ) * X' ^ 2 - (b : ℤ) * Y' ^ 2 = 1 by rw [show (a : ℤ) * X' ^ 2 - (b : ℤ) * Y' ^ 2 = (U₁ ^ 2 - (a : ℤ) * b * V₁ ^ 2) * ((a : ℤ) * X ^ 2 - (b : ℤ) * Y ^ 2) by dsimp only [X', Y']; ring, hUV₁, hEqZ, one_mul]]
  have hX'_ge1 : 1 ≤ X' := by
    have : (U₁ * X) ^ 2 - ((b : ℤ) * V₁ * Y) ^ 2 = (X : ℤ) ^ 2 + (b : ℤ) * V₁ ^ 2 := by linear_combination (X : ℤ) ^ 2 * hUV₁ + (b : ℤ) * V₁ ^ 2 * hEqZ
    have : (0 : ℤ) < (X : ℤ) ^ 2 + (b : ℤ) * V₁ ^ 2 := by positivity
    have := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by omega) (by positivity) : (0 : ℤ) ≤ U₁ * X) (by linarith : ((b : ℤ) * V₁ * Y) ^ 2 < (U₁ * X) ^ 2); dsimp only [X']; omega
  have hY'_ge1 : 1 ≤ Y' := by
    by_contra hle; push Not at hle
    have hY'ne : Y' ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide), mul_zero, add_zero] at hEq'; have := mul_le_mul (by omega : (2 : ℤ) ≤ a) (one_le_pow₀ (n := 2) hX'_ge1) (by decide) (by omega); linarith
    have hX₁_le : (X₁ : ℤ) ≤ X' := by have := hmin.2 X'.natAbs (-Y').natAbs (Int.natCast_inj.mp (by push_cast; rw [sq_abs, sq_abs]; linarith)); have : (X'.natAbs : ℤ) = X' := Int.natAbs_of_nonneg (by omega); omega
    have hY₁_le : (Y₁ : ℤ) ≤ -Y' := (sq_le_sq₀ (by positivity) (by omega)).mp (by have := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by omega)).mpr hX₁_le) (by omega : (0 : ℤ) ≤ a); linarith [nonneg_of_mul_nonneg_right (by linarith : (0 : ℤ) ≤ (b : ℤ) * ((-Y') ^ 2 - (Y₁ : ℤ) ^ 2)) (by omega : (0 : ℤ) < b)])
    have hY₁_lt : (Y₁ : ℤ) < Y := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by have := mul_lt_mul_of_pos_left ((sq_lt_sq₀ (by positivity) (by positivity)).mpr (by omega : (X₁ : ℤ) < X)) (by omega : (0 : ℤ) < a); linarith [pos_of_mul_pos_right (by linarith : (0 : ℤ) < (b : ℤ) * ((Y : ℤ) ^ 2 - (Y₁ : ℤ) ^ 2)) (by omega : (0 : ℤ) ≤ b)])
    have : X' * Y + (-Y') * X = 2 * (X₁ : ℤ) * Y₁ := by dsimp only [X', Y', V₁]; linear_combination (2 * (X₁ : ℤ) * Y₁) * hEqZ
    have := mul_lt_mul' hX₁_le hY₁_lt (by positivity) (by omega : (0 : ℤ) < X'); have := mul_lt_mul' hY₁_le (by omega : (X₁ : ℤ) < X) (by positivity) (by omega : (0 : ℤ) < -Y'); linarith
  have hX_inv : (X : ℤ) = U₁ * X' + (b : ℤ) * V₁ * Y' := by dsimp only [X', Y']; linear_combination -(X : ℤ) * hUV₁
  have hY_inv : (Y : ℤ) = (a : ℤ) * V₁ * X' + U₁ * Y' := by dsimp only [X', Y']; linear_combination -(Y : ℤ) * hUV₁
  exact ⟨hX'_ge1, by have := mul_le_mul_of_nonneg_right hU₁3 (by omega : 0 ≤ X'); have : (0 : ℤ) ≤ (b : ℤ) * V₁ * Y' := mul_nonneg (by positivity) (by omega); rw [hX_inv]; omega, hY'_ge1, hEq', hX_inv, hY_inv⟩

/-- **Orbit completeness**: every solution `(X, Y : ℕ)` of `a * X ^ 2 = 1 + b * Y ^ 2` lies in `genPellPair a b X₁ Y₁`. -/
theorem genPell_orbit_complete {a b X₁ Y₁ : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hmin : IsMinGenPell a b X₁ Y₁) :
    ∀ X Y : ℕ, a * X ^ 2 = 1 + b * Y ^ 2 → ∃ n : ℕ, (X, Y) = genPellPair a b X₁ Y₁ n := by
  have h1le := Nat.mul_le_mul (by omega : 1 ≤ 2 * a) (Nat.one_le_pow 2 X₁ (genPell_sol_pos ha hmin.1).1)
  intro X; induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro Y hEq; have := hmin.2 X Y hEq
    by_cases heqX : X = X₁
    · subst heqX; exact ⟨0, Prod.ext rfl (Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_left_cancel hb (by dsimp only [genPellPair]; linarith [hmin.1, hEq])))⟩
    · obtain ⟨hX'1, hX'lt, hY'1, hEq', hX_inv, hY_inv⟩ := genPell_vieta_descent_int ha hb hmin hEq (by omega)
      set U₁ : ℤ := 2 * (a : ℤ) * X₁ ^ 2 - 1; set V₁ : ℤ := 2 * (X₁ : ℤ) * Y₁; set X' : ℤ := U₁ * X - (b : ℤ) * V₁ * Y; set Y' : ℤ := U₁ * Y - (a : ℤ) * V₁ * X
      have : (X'.natAbs : ℤ) = X' := Int.natAbs_of_nonneg (by omega)
      obtain ⟨n, hpair⟩ := ih X'.natAbs (by omega) Y'.natAbs (Int.natCast_inj.mp (by push_cast; rw [sq_abs, sq_abs]; exact hEq'))
      have ⟨hXn, hYn⟩ := Prod.mk.inj hpair; have hU₁N : ((2 * a * X₁ ^ 2 - 1 : ℕ) : ℤ) = U₁ := by rw [Nat.cast_sub h1le]; push_cast; rfl
      refine ⟨n + 1, Prod.ext (Int.natCast_inj.mp ?_) (Int.natCast_inj.mp ?_)⟩
      · change (X : ℤ) = (((2 * a * X₁ ^ 2 - 1) * (genPellPair a b X₁ Y₁ n).1 + 2 * b * X₁ * Y₁ * (genPellPair a b X₁ Y₁ n).2 : ℕ) : ℤ); rw [← hXn, ← hYn]; push_cast [hU₁N]; rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; dsimp only [V₁] at hX_inv; linarith
      · change (Y : ℤ) = ((2 * a * X₁ * Y₁ * (genPellPair a b X₁ Y₁ n).1 + (2 * a * X₁ ^ 2 - 1) * (genPellPair a b X₁ Y₁ n).2 : ℕ) : ℤ); rw [← hXn, ← hYn]; push_cast [hU₁N]; rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; dsimp only [V₁] at hY_inv; linarith

private lemma quadAlg_pow_re_im_odd {D : ℤ} (u v : ℤ) (m : ℕ) :
    ((⟨u, v⟩ : QuadraticAlgebra ℤ D 0) ^ (2 * m + 1)).re = ∑ j ∈ range (m + 1), ((2 * m + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * j + 1) * v ^ (2 * (m - j)) * D ^ (m - j) ∧
    ((⟨u, v⟩ : QuadraticAlgebra ℤ D 0) ^ (2 * m + 1)).im = ∑ j ∈ range (m + 1), ((2 * m + 1).choose (2 * j + 1) : ℤ) * v ^ (2 * j + 1) * D ^ j * u ^ (2 * (m - j)) := by
  have h2m : ∀ (f : ℕ → ℤ) (n : ℕ), ∑ r ∈ range (2 * n), f r = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := fun f n ↦ by
    induction n with
    | zero => simp only [mul_zero, range_zero, sum_empty]
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]
  have hω2 : (QuadraticAlgebra.omega : QuadraticAlgebra ℤ D 0) ^ 2 = (D : QuadraticAlgebra ℤ D 0) := by ext <;> simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id] <;> ring
  have hωe : ∀ j : ℕ, (QuadraticAlgebra.omega : QuadraticAlgebra ℤ D 0) ^ (2 * j) = ((D ^ j : ℤ) : _) := fun j ↦ by rw [pow_mul, hω2, ← Int.cast_pow]
  have hωo : ∀ j : ℕ, (QuadraticAlgebra.omega : QuadraticAlgebra ℤ D 0) ^ (2 * j + 1) = ((D ^ j : ℤ) : QuadraticAlgebra ℤ D 0) * QuadraticAlgebra.omega := fun j ↦ by rw [pow_succ, hωe]
  have hre_sum : ∀ s (f : ℕ → QuadraticAlgebra ℤ D 0), (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := fun s f ↦ map_sum (AddMonoidHom.mk' (QuadraticAlgebra.re (R := ℤ) (a := D) (b := 0)) QuadraticAlgebra.re_add) f s
  have him_sum : ∀ s (f : ℕ → QuadraticAlgebra ℤ D 0), (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := fun s f ↦ map_sum (AddMonoidHom.mk' (QuadraticAlgebra.im (R := ℤ) (a := D) (b := 0)) QuadraticAlgebra.im_add) f s
  have hcast : ∀ k : ℕ, (k : QuadraticAlgebra ℤ D 0) = ((k : ℤ) : QuadraticAlgebra ℤ D 0) := fun k ↦ by push_cast; rfl
  have hsplit : (⟨u, v⟩ : QuadraticAlgebra ℤ D 0) = (u : QuadraticAlgebra ℤ D 0) + (v : QuadraticAlgebra ℤ D 0) * QuadraticAlgebra.omega := by ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Int.cast_id] <;> ring
  constructor
  · rw [hsplit, add_pow, hre_sum, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, h2m]; refine sum_congr rfl fun j hj ↦ ?_; have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h0 : ((u : QuadraticAlgebra ℤ D 0) ^ (2 * j) * ((v : QuadraticAlgebra ℤ D 0) * QuadraticAlgebra.omega) ^ (2 * m + 1 - 2 * j) * ((2 * m + 1).choose (2 * j) : QuadraticAlgebra ℤ D 0)).re = 0 := by rw [mul_pow, show 2 * m + 1 - 2 * j = 2 * (m - j) + 1 by omega, hωo, ← Int.cast_pow, ← Int.cast_pow, hcast]; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]; ring
    rw [h0, zero_add, mul_pow, show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega, hωe, ← Int.cast_pow, ← Int.cast_pow, hcast]; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]; ring
  · rw [hsplit, add_comm, add_pow, him_sum, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, h2m]; refine sum_congr rfl fun j hj ↦ ?_; have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h0 : (((v : QuadraticAlgebra ℤ D 0) * QuadraticAlgebra.omega) ^ (2 * j) * (u : QuadraticAlgebra ℤ D 0) ^ (2 * m + 1 - 2 * j) * ((2 * m + 1).choose (2 * j) : QuadraticAlgebra ℤ D 0)).im = 0 := by rw [mul_pow, hωe, ← Int.cast_pow, ← Int.cast_pow, hcast]; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; ring
    rw [h0, zero_add, mul_pow, show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega, hωo, ← Int.cast_pow, ← Int.cast_pow, hcast]; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Int.cast_id]; ring

/-- **Pure-`ℤ` binomial closed forms & dual strong divisibility** for `genPellPair a b X₁ Y₁`. -/
theorem genPell_binomial_and_strong_dvd {a b X₁ Y₁ k m N : ℕ} (ha : 2 ≤ a) (h1 : a * X₁ ^ 2 = 1 + b * Y₁ ^ 2) (hN : 2 * N + 1 = (2 * k + 1) * (2 * m + 1)) :
    let Xk := (genPellPair a b X₁ Y₁ k).1; let Yk := (genPellPair a b X₁ Y₁ k).2; let XN := (genPellPair a b X₁ Y₁ N).1; let YN := (genPellPair a b X₁ Y₁ N).2
    XN = ∑ j ∈ range (m + 1), (2 * m + 1).choose (2 * j + 1) * Xk ^ (2 * j + 1) * a ^ j * Yk ^ (2 * (m - j)) * b ^ (m - j) ∧
    YN = ∑ j ∈ range (m + 1), (2 * m + 1).choose (2 * j + 1) * Yk ^ (2 * j + 1) * b ^ j * Xk ^ (2 * (m - j)) * a ^ (m - j) ∧ Xk ∣ XN ∧ Yk ∣ YN := by
  have hX₁ := (genPell_sol_pos ha h1).1; set D : ℤ := ((a * b : ℕ) : ℤ); set U₁ : ℤ := 2 * (a : ℤ) * X₁ ^ 2 - 1; set V₁ : ℤ := 2 * (X₁ : ℤ) * Y₁
  have hU₁N : ((2 * a * X₁ ^ 2 - 1 : ℕ) : ℤ) = U₁ := by rw [Nat.cast_sub (Nat.mul_le_mul (by omega : 1 ≤ 2 * a) (Nat.one_le_pow 2 X₁ hX₁))]; push_cast; rfl
  let α : ℕ → QuadraticAlgebra ℤ D 0 := fun n ↦ ⟨(a : ℤ) * (genPellPair a b X₁ Y₁ n).1, (genPellPair a b X₁ Y₁ n).2⟩; let ε : QuadraticAlgebra ℤ D 0 := ⟨U₁, V₁⟩
  have hα_pow : ∀ n : ℕ, α n = α 0 * ε ^ n := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← ih]; ext
      · change (a : ℤ) * (((2 * a * X₁ ^ 2 - 1) * (genPellPair a b X₁ Y₁ n).1 + 2 * b * X₁ * Y₁ * (genPellPair a b X₁ Y₁ n).2 : ℕ) : ℤ) = _; simp only [α, ε, QuadraticAlgebra.re_mul, D, U₁, V₁]; push_cast [hU₁N]; dsimp only [U₁]; ring
      · change ((2 * a * X₁ * Y₁ * (genPellPair a b X₁ Y₁ n).1 + (2 * a * X₁ ^ 2 - 1) * (genPellPair a b X₁ Y₁ n).2 : ℕ) : ℤ) = _; simp only [α, ε, QuadraticAlgebra.im_mul, U₁, V₁]; push_cast [hU₁N]; dsimp only [U₁]; ring
  have hα0_sq : α 0 ^ 2 = ((a : ℤ) : QuadraticAlgebra ℤ D 0) * ε := by
    have h1Z := cast_pell h1; rw [sq]; ext
    · simp only [α, ε, genPellPair, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id, D, U₁, V₁]; push_cast; linear_combination -(a : ℤ) * h1Z
    · simp only [α, ε, genPellPair, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id, U₁, V₁]; ring
  have hpow_id : α k ^ (2 * m + 1) = ((a : ℤ) : QuadraticAlgebra ℤ D 0) ^ m * α N := by
    rw [hα_pow k, mul_pow, show α 0 ^ (2 * m + 1) = α 0 * (α 0 ^ 2) ^ m by rw [pow_succ', pow_mul], hα0_sq, mul_pow, ← pow_mul, hα_pow N, show N = m + k * (2 * m + 1) by nlinarith, pow_add]; ring
  have hre_im := quadAlg_pow_re_im_odd (D := D) ((a : ℤ) * (genPellPair a b X₁ Y₁ k).1) (genPellPair a b X₁ Y₁ k).2 m
  have hXN : (genPellPair a b X₁ Y₁ N).1 = ∑ j ∈ range (m + 1), (2 * m + 1).choose (2 * j + 1) * (genPellPair a b X₁ Y₁ k).1 ^ (2 * j + 1) * a ^ j * (genPellPair a b X₁ Y₁ k).2 ^ (2 * (m - j)) * b ^ (m - j) := by
    apply Int.natCast_inj.mp; apply mul_left_cancel₀ (pow_ne_zero (m + 1) (by omega : (a : ℤ) ≠ 0))
    have hre := congrArg QuadraticAlgebra.re hpow_id; rw [show (α k ^ (2 * m + 1)).re = _ from hre_im.1, show (((a : ℤ) : QuadraticAlgebra ℤ D 0) ^ m * α N).re = (a : ℤ) ^ (m + 1) * (genPellPair a b X₁ Y₁ N).1 by rw [← Int.cast_pow]; simp only [α, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id, pow_succ]; ring] at hre
    rw [← hre, Nat.cast_sum, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_; have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hexp : (a : ℤ) ^ (2 * j + 1) * (a : ℤ) ^ (m - j) = (a : ℤ) ^ (m + 1) * (a : ℤ) ^ j := by rw [← pow_add, ← pow_add]; congr 1; omega
    dsimp only [D]; push_cast; rw [mul_pow, mul_pow]; linear_combination ((2 * m + 1).choose (2 * j + 1) : ℤ) * ((genPellPair a b X₁ Y₁ k).1 : ℤ) ^ (2 * j + 1) * ((genPellPair a b X₁ Y₁ k).2 : ℤ) ^ (2 * (m - j)) * (b : ℤ) ^ (m - j) * hexp
  have hYN : (genPellPair a b X₁ Y₁ N).2 = ∑ j ∈ range (m + 1), (2 * m + 1).choose (2 * j + 1) * (genPellPair a b X₁ Y₁ k).2 ^ (2 * j + 1) * b ^ j * (genPellPair a b X₁ Y₁ k).1 ^ (2 * (m - j)) * a ^ (m - j) := by
    apply Int.natCast_inj.mp; apply mul_left_cancel₀ (pow_ne_zero m (by omega : (a : ℤ) ≠ 0))
    have him := congrArg QuadraticAlgebra.im hpow_id; rw [show (α k ^ (2 * m + 1)).im = _ from hre_im.2, show (((a : ℤ) : QuadraticAlgebra ℤ D 0) ^ m * α N).im = (a : ℤ) ^ m * (genPellPair a b X₁ Y₁ N).2 by rw [← Int.cast_pow]; simp only [α, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]; ring] at him
    rw [← him, Nat.cast_sum, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_; have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hexp : (a : ℤ) ^ j * (a : ℤ) ^ (2 * (m - j)) = (a : ℤ) ^ m * (a : ℤ) ^ (m - j) := by rw [← pow_add, ← pow_add]; congr 1; omega
    dsimp only [D]; push_cast; rw [mul_pow, mul_pow]; linear_combination ((2 * m + 1).choose (2 * j + 1) : ℤ) * ((genPellPair a b X₁ Y₁ k).2 : ℤ) ^ (2 * j + 1) * (b : ℤ) ^ j * ((genPellPair a b X₁ Y₁ k).1 : ℤ) ^ (2 * (m - j)) * hexp
  exact ⟨hXN, hYN, hXN ▸ dvd_sum fun _ _ ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _)) _) _) _) _,
    hYN ▸ dvd_sum fun _ _ ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _)) _) _) _) _⟩

/-- **Strong divisibility** on both coordinates of `genPellPair`. -/
theorem genPell_strong_dvd {a b X₁ Y₁ k N : ℕ} (ha : 2 ≤ a) (h1 : a * X₁ ^ 2 = 1 + b * Y₁ ^ 2) (hdvd : 2 * k + 1 ∣ 2 * N + 1) :
    (genPellPair a b X₁ Y₁ k).1 ∣ (genPellPair a b X₁ Y₁ N).1 ∧ (genPellPair a b X₁ Y₁ k).2 ∣ (genPellPair a b X₁ Y₁ N).2 := by
  rcases hdvd with ⟨q, hq⟩
  have : q % 2 = 1 := by
    by_contra h; have : ((2 * k + 1) * q) % 2 = 0 := by rw [Nat.mul_mod, show q % 2 = 0 by omega, mul_zero]; rfl
    omega
  have h := genPell_binomial_and_strong_dvd ha h1 (k := k) (m := q / 2) (N := N) (by rw [hq, show 2 * (q / 2) + 1 = q by omega]); exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Split rigidity**: for squarefree `a * b`, at most ONE factorization `a' * b' = a * b` (`2 ≤ a'`, `1 ≤ b'`) solves `a' * x ^ 2 = 1 + b' * y ^ 2`. -/
theorem genPell_split_rigidity {a b a' b' : ℕ} (hsq : Squarefree (a * b)) (ha : 2 ≤ a) (hb : 1 ≤ b) (ha' : 2 ≤ a') (hb' : 1 ≤ b')
    (hmul : a' * b' = a * b) (hsol : ∃ X Y : ℕ, a * X ^ 2 = 1 + b * Y ^ 2) (hsol' : ∃ x y : ℕ, a' * x ^ 2 = 1 + b' * y ^ 2) : a' = a ∧ b' = b := by
  obtain ⟨X₁, Y₁, hmin⟩ := exists_minGenPell hsol; obtain ⟨x, y, hmin'⟩ := exists_minGenPell hsol'
  have ⟨hX₁, hY₁⟩ := genPell_sol_pos ha hmin.1; have ⟨hx, hy⟩ := genPell_sol_pos ha' hmin'.1
  have := genPell_fundamental_unit_min ha hb hmin (Nat.mul_pos (Nat.mul_pos (by decide) hx) hy) (hmul ▸ genPell_unit_eq ha' hmin'.1)
  have := genPell_fundamental_unit_min ha' hb' hmin' (Nat.mul_pos (Nat.mul_pos (by decide) hX₁) hY₁) (hmul.symm ▸ genPell_unit_eq ha hmin.1)
  have := Nat.mul_le_mul (by omega : 1 ≤ 2 * a) (Nat.one_le_pow 2 X₁ hX₁); have := Nat.mul_le_mul (by omega : 1 ≤ 2 * a') (Nat.one_le_pow 2 x hx)
  have ha_eq := eq_of_sf_mul_sq (hsq.squarefree_of_dvd ⟨b', hmul.symm⟩) (hsq.squarefree_of_dvd ⟨b, rfl⟩) hx hX₁ (Nat.mul_left_cancel (by decide : 0 < 2) (by rw [← mul_assoc, ← mul_assoc]; omega))
  exact ⟨ha_eq, Nat.mul_left_cancel (by omega : 0 < a) (by rwa [ha_eq] at hmul)⟩

/-- **Negative Pell impossibility**: squarefree `a * b` (`2 ≤ a`, `2 ≤ b`) with solvable `(a, b, +1)` has no negative Pell solution. -/
theorem genPell_neg_pell_impossible {a b : ℕ} (hsq : Squarefree (a * b)) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hsol : ∃ X Y : ℕ, a * X ^ 2 = 1 + b * Y ^ 2) : ∀ u v : ℕ, u ^ 2 + 1 ≠ a * b * v ^ 2 := fun u v huv ↦ by
  have := genPell_split_rigidity hsq ha (by omega) (a' := a * b) (b' := 1) (Nat.mul_le_mul ha (by omega : 1 ≤ b)) (by decide) (mul_one _) hsol ⟨v, u, by rw [one_mul]; omega⟩; omega

/-- **Split-2 impossibility**: if `Odd (a * b)` (`2 ≤ a`, `1 ≤ b`) and `a * X ^ 2 = 1 + b * Y ^ 2` is solvable, then `a' * x ^ 2 ≠ 2 + b' * y ^ 2`. -/
theorem genPell_split_two_impossible {a b a' b' : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hodd : Odd (a * b)) (hmul : a' * b' = a * b)
    (hsol : ∃ X Y : ℕ, a * X ^ 2 = 1 + b * Y ^ 2) : ∀ x y : ℕ, a' * x ^ 2 ≠ 2 + b' * y ^ 2 := by
  obtain ⟨X₁, Y₁, hmin⟩ := exists_minGenPell hsol; have ⟨ha_odd, hb_odd⟩ := Nat.odd_mul.mp hodd; have ⟨ha'_odd, hb'_odd⟩ := Nat.odd_mul.mp (hmul.symm ▸ hodd)
  have hmod2 : ∀ c z : ℕ, Odd c → (c * z ^ 2) % 2 = z % 2 := fun c z hc ↦ by rw [Nat.mul_mod, Nat.odd_iff.mp hc, one_mul, Nat.mod_mod, Nat.pow_mod]; rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h | h <;> rw [h]
  intro x y hxy
  have hxodd : Odd x := by
    by_contra hx0; rcases Nat.not_odd_iff_even.mp hx0 with ⟨k, rfl⟩; have h4x : 4 ∣ a' * (k + k) ^ 2 := ⟨a' * k ^ 2, by ring⟩
    rcases Nat.even_or_odd y with ⟨l, rfl⟩ | hy1
    · have : 4 ∣ b' * (l + l) ^ 2 := ⟨b' * l ^ 2, by ring⟩; omega
    · have := Nat.odd_iff.mp (hb'_odd.mul (hy1.pow (n := 2))); have := Nat.even_iff.mp (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4x)); omega
  have hyodd : Odd y := by by_contra hy0; rcases Nat.not_odd_iff_even.mp hy0 with ⟨l, rfl⟩; have := Nat.odd_iff.mp (ha'_odd.mul (hxodd.pow (n := 2))); have : 2 ∣ b' * (l + l) ^ 2 := ⟨2 * b' * l ^ 2, by ring⟩; omega
  set U := b' * y ^ 2 + 1; set V := x * y; set X := U * X₁ + b * V * Y₁; set Y := U * Y₁ + a * V * X₁
  have hUV : U ^ 2 = 1 + a * b * V ^ 2 := by dsimp only [U, V]; rw [show (b' * y ^ 2 + 1) ^ 2 = 1 + (2 + b' * y ^ 2) * (b' * y ^ 2) by ring, ← hxy, ← hmul]; ring
  have hXY : a * X ^ 2 = 1 + b * Y ^ 2 := Int.natCast_inj.mp (by
    have h1Z := cast_pell hmin.1; have hUVZ : (U : ℤ) ^ 2 - (a : ℤ) * b * V ^ 2 = 1 := by have := cast_pell (a := 1) (b := a * b) (by simpa only [one_mul] using hUV); push_cast at this; linarith
    have hid : (a : ℤ) * (X : ℤ) ^ 2 - (b : ℤ) * (Y : ℤ) ^ 2 = ((U : ℤ) ^ 2 - (a : ℤ) * b * V ^ 2) * ((a : ℤ) * X₁ ^ 2 - (b : ℤ) * Y₁ ^ 2) := by dsimp only [X, Y]; push_cast; ring
    rw [hUVZ, h1Z, one_mul] at hid; push_cast; linarith)
  obtain ⟨n, hn⟩ := genPell_orbit_complete ha hb hmin X Y hXY
  have hXpar : X % 2 = X₁ % 2 := by rw [(Prod.mk.inj hn).1, genPellPair_fst_mod_two ha hmin.1 n]
  have hU_ev : U % 2 = 0 := by have := Nat.odd_iff.mp (hb'_odd.mul (hyodd.pow (n := 2))); dsimp only [U]; omega
  have hXpar2 : X % 2 = Y₁ % 2 := by dsimp only [X]; rw [Nat.add_mod, Nat.mul_mod, hU_ev, zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod, Nat.mul_mod, Nat.mul_mod b V, Nat.odd_iff.mp hb_odd, Nat.odd_iff.mp (hxodd.mul hyodd)]; omega
  have h1 := congrArg (· % 2) hmin.1; rw [hmod2 a X₁ ha_odd, Nat.add_mod, hmod2 b Y₁ hb_odd] at h1; omega

/-! ### Block 2 — Dual Minimality & Negative-Sign Nagell–Ljunggren -/

private lemma pell_binom_prime_pow_contra {p n e c M C : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    (hce : c ≤ e) (hC1 : 1 < C) (hcop : Nat.Coprime p C) (hpM : p ∣ M) (hp2_ch3 : p ^ 2 ∣ p.choose 3 * M)
    {f : ℕ → ℕ} (hf_eq : ∀ m : ℕ, f m = p ^ c * ∑ j ∈ range (m + 1), (2 * m + 1).choose (2 * j + 1) * M ^ j * C ^ (m - j))
    (hfn : f n = p ^ e) (hdvd_f : ∀ m : ℕ, 2 * m + 1 ∣ 2 * n + 1 → f m ∣ f n) : False := by
  have hsum : p ^ (e - c) = ∑ j ∈ range (n + 1), (2 * n + 1).choose (2 * j + 1) * M ^ j * C ^ (n - j) := Nat.mul_left_cancel (pow_pos hp.pos c) (by rw [← pow_add, Nat.add_sub_of_le hce, ← hfn, hf_eq n])
  have hdvd_sub : ∀ m : ℕ, 2 * m + 1 ∣ 2 * n + 1 → (∑ j ∈ range (m + 1), (2 * m + 1).choose (2 * j + 1) * M ^ j * C ^ (m - j)) ∣ p ^ (e - c) := fun m hm ↦ by
    have hd := hdvd_f m hm; rw [hf_eq m, hfn, show p ^ e = p ^ c * p ^ (e - c) by rw [← pow_add, Nat.add_sub_of_le hce]] at hd; exact (mul_dvd_mul_iff_left (pow_ne_zero c hp.ne_zero)).mp hd
  have hp_odd : Odd p := Nat.odd_iff.mpr (by rcases hp.eq_two_or_odd with rfl | h; omega; exact h)
  have hd_pos : 1 ≤ e - c := by by_contra h0; rw [show e - c = 0 by omega, pow_zero, sum_range_succ', mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at hsum; have := Nat.le_mul_of_pos_right (2 * n + 1) (Nat.one_le_pow n C (by omega)); omega
  have hp_dvd_odd : p ∣ 2 * n + 1 := by
    have hpd : p ∣ ∑ j ∈ range (n + 1), (2 * n + 1).choose (2 * j + 1) * M ^ j * C ^ (n - j) := hsum ▸ dvd_pow_self p (by omega); rw [sum_range_succ'] at hpd
    have htail : p ∣ ∑ j ∈ range n, (2 * n + 1).choose (2 * (j + 1) + 1) * M ^ (j + 1) * C ^ (n - (j + 1)) := dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hpM (dvd_pow_self M (Nat.succ_ne_zero j))) _) _
    have h0 := (Nat.dvd_add_right htail).mp hpd; rw [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at h0; exact (hcop.pow_right n).dvd_of_dvd_mul_right h0
  set m := (p - 1) / 2; have h2m : 2 * m + 1 = p := by rcases hp_odd with ⟨u, rfl⟩; omega
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp (hdvd_sub m (h2m.symm ▸ hp_dvd_odd)); simp_rw [h2m] at ht
  have ht2 : 2 ≤ t := by
    have hgt : p < p ^ t := by rw [← ht, sum_range_succ', mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero]; have := lt_mul_of_one_lt_right hp.pos (one_lt_pow₀ hC1 (by omega : m ≠ 0)); omega
    by_contra hlt; rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp only [pow_zero, pow_one] at hgt <;> omega
  have hp2 : p ^ 2 ∣ ∑ j ∈ range (m + 1), p.choose (2 * j + 1) * M ^ j * C ^ (m - j) := ht ▸ pow_dvd_pow p ht2; rw [sum_range_succ'] at hp2
  have htail2 : p ^ 2 ∣ ∑ j ∈ range m, p.choose (2 * (j + 1) + 1) * M ^ (j + 1) * C ^ (m - (j + 1)) := dvd_sum fun j _ ↦ by
    cases j with | zero => exact dvd_mul_of_dvd_left (by simpa only [zero_add, pow_one] using hp2_ch3) _ | succ j => exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd hpM 2) (pow_dvd_pow M (by omega))) _) _
  have h0 := (Nat.dvd_add_right htail2).mp hp2; rw [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero, sq] at h0
  exact hp.not_dvd_one ((hcop.pow_right m).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) ((mul_dvd_mul_iff_left hp.ne_zero).mp h0))

/-- **Dual Minimality I (`Q^(2e+1) = 1 + d₀ * w₀^2`)**: `(Q ^ e, w₀)` is the unique minimal solution of `Q * X ^ 2 = 1 + d₀ * Y ^ 2`. -/
theorem prime_pow_sub_one_pell_minimal_and_unique {Q e d₀ w₀ : ℕ} (hQ : Q.Prime) (hQ3 : 3 ≤ Q) (he : 1 ≤ e) (hne32 : ¬ (Q = 3 ∧ e = 2))
    (hsq : Squarefree d₀) (heq : Q ^ (2 * e + 1) = 1 + d₀ * w₀ ^ 2) :
    2 ≤ d₀ ∧ IsMinGenPell Q d₀ (Q ^ e) w₀ ∧ (∀ e' w' : ℕ, 1 ≤ e' → Q ^ (2 * e' + 1) = 1 + d₀ * w' ^ 2 → e' = e ∧ w' = w₀) ∧
    (∀ U V : ℕ, 1 ≤ V → U ^ 2 = 1 + Q * d₀ * V ^ 2 → 2 * Q ^ (2 * e + 1) - 1 ≤ U) ∧ (∀ u v : ℕ, u ^ 2 + 1 ≠ Q * d₀ * v ^ 2) := by
  have hQ_odd : Odd Q := Nat.odd_iff.mpr (by rcases hQ.eq_two_or_odd with rfl | h; omega; exact h)
  have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul, add_zero] at heq; have := Nat.pow_le_pow_right hQ.pos (show 1 ≤ 2 * e + 1 by omega); rw [pow_one] at this; omega
  have hd₀_ge2 : 2 ≤ d₀ := by
    by_contra hlt; have hd1 : d₀ = 1 := by omega
    have hdvd := (imagQuad_exact_order_and_k_dvd_classNumber_all_odd hQ3 hQ_odd ⟨e, rfl⟩ (by omega) Nat.one_pos (fun ⟨h1, h2⟩ ↦ hne32 ⟨h1, by omega⟩) (hd1 ▸ heq)).2.1
    obtain ⟨R, hR⟩ := imagQuad_classNumber_eq_two_pow_of_le_22 Nat.one_pos (by decide); rw [hR] at hdvd
    have h1 : 2 * e + 1 ∣ 1 := by have hg := Nat.dvd_gcd (dvd_refl (2 * e + 1)) hdvd; rwa [((Nat.coprime_two_right.mpr ⟨e, rfl⟩).pow_right R).gcd_eq_one] at hg
    have := Nat.le_of_dvd Nat.one_pos h1; omega
  have hPell0 : Q * (Q ^ e) ^ 2 = 1 + d₀ * w₀ ^ 2 := by rw [← pow_mul, mul_comm e 2, ← pow_succ']; exact heq
  have hmin_of : ∀ {e₁ w₁ : ℕ}, 1 ≤ e₁ → ¬ (Q = 3 ∧ e₁ = 2) → Q ^ (2 * e₁ + 1) = 1 + d₀ * w₁ ^ 2 → IsMinGenPell Q d₀ (Q ^ e₁) w₁ := by
    intro e₁ w₁ he₁ hne₁ heq₁; have hPell₁ : Q * (Q ^ e₁) ^ 2 = 1 + d₀ * w₁ ^ 2 := by rw [← pow_mul, mul_comm e₁ 2, ← pow_succ']; exact heq₁
    obtain ⟨X₁, Y₁, hmin⟩ := exists_minGenPell ⟨Q ^ e₁, w₁, hPell₁⟩; obtain ⟨n, hpair⟩ := genPell_orbit_complete hQ.two_le (by omega) hmin (Q ^ e₁) w₁ hPell₁
    have hn0 : n = 0 := by
      by_contra hn_ne; have hY₁_pos := (genPell_sol_pos hQ.two_le hmin.1).2; have hbin0 := genPell_binomial_and_strong_dvd hQ.two_le hmin.1 (k := 0) (m := n) (N := n) (by ring)
      have hX_eq : (genPellPair Q d₀ X₁ Y₁ n).1 = Q ^ e₁ := by rw [← hpair]
      obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow hQ).mp (hX_eq ▸ hbin0.2.2.1); dsimp only [genPellPair] at hc_eq
      by_cases hc0 : c = 0
      · rw [hc0, pow_zero] at hc_eq; rcases (show Y₁ ∣ w₁ by rw [show w₁ = (genPellPair Q d₀ X₁ Y₁ n).2 by rw [← hpair]]; exact hbin0.2.2.2) with ⟨z, hz⟩
        have hQsub : d₀ * Y₁ ^ 2 = Q - 1 := by have := hmin.1; rw [hc_eq, one_pow, mul_one] at this; omega
        have hsig : σ 1 (Q ^ (2 * e₁)) = z ^ 2 := by have h1 := one_add_pred_mul_sigma_one_prime_pow hQ (2 * e₁); rw [heq₁, hz, show d₀ * (Y₁ * z) ^ 2 = (d₀ * Y₁ ^ 2) * z ^ 2 by ring, hQsub] at h1; exact Nat.mul_left_cancel (by omega : 0 < Q - 1) (by omega)
        by_cases hQ5 : 5 ≤ Q
        · exact no_sq_sigma_prime_pow_even_of_prime_ge_five hQ hQ5 ⟨e₁, rfl⟩ (by omega) (by simpa only [Nat.add_sub_cancel] using hsig)
        · have hQ3' : Q = 3 := by rcases hQ_odd with ⟨u, hu⟩; omega
          subst hQ3'; rcases sq_sigma_three_pow_even_iff.mp hsig with ⟨h0, _⟩ | ⟨h2, _⟩; omega; exact hne₁ ⟨rfl, h2⟩
      · exact pell_binom_prime_pow_contra (M := Q * X₁ ^ 2) (C := d₀ * Y₁ ^ 2) hQ hQ3 (by omega) hc_le (by have := Nat.one_le_pow 2 Y₁ hY₁_pos; nlinarith)
          (Nat.coprime_of_dvd fun r hr hrQ hrd ↦ hr.not_dvd_one ((Nat.dvd_add_left hrd).mp (hmin.1 ▸ dvd_mul_of_dvd_left hrQ _))) (dvd_mul_right Q _)
          (dvd_mul_of_dvd_right (by rw [hc_eq, ← pow_mul, ← pow_succ']; exact pow_dvd_pow Q (by omega)) _) (f := fun m ↦ (genPellPair Q d₀ X₁ Y₁ m).1)
          (fun m ↦ by rw [(genPell_binomial_and_strong_dvd hQ.two_le hmin.1 (k := 0) (m := m) (N := m) (by ring)).1, ← hc_eq, mul_sum]; exact sum_congr rfl fun j _ ↦ by dsimp only [genPellPair]; rw [pow_succ', mul_pow, mul_pow, pow_mul]; ring)
          hX_eq (fun m hm ↦ (genPell_strong_dvd hQ.two_le hmin.1 hm).1)
    rw [hn0] at hpair; dsimp only [genPellPair] at hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact hmin
  have hmin0 := hmin_of he hne32 heq
  have hsq_Qd : Squarefree (Q * d₀) := (Nat.squarefree_mul (Nat.coprime_of_dvd fun r hr hrQ hrd ↦ hr.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hrd _)).mp (hPell0 ▸ dvd_mul_of_dvd_left hrQ _)))).mpr ⟨hQ.squarefree, hsq⟩
  refine ⟨hd₀_ge2, hmin0, ?_, fun U V hV hUV ↦ by have h := genPell_fundamental_unit_min hQ.two_le (by omega) hmin0 hV hUV; rw [mul_assoc, ← pow_mul, mul_comm e 2, ← pow_succ'] at h; exact h,
    genPell_neg_pell_impossible hsq_Qd hQ.two_le hd₀_ge2 ⟨Q ^ e, w₀, hPell0⟩⟩
  intro e' w' he' heq'
  by_cases h32 : Q = 3 ∧ e' = 2
  · exfalso; rcases h32 with ⟨rfl, rfl⟩
    have hd2 : d₀ = 2 := (eq_of_sf_mul_sq Nat.prime_two.squarefree hsq (by decide) (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at heq'; omega) (by omega : 2 * 11 ^ 2 = d₀ * w' ^ 2)).symm
    rw [hd2] at heq; have hsig : σ 1 (3 ^ (2 * e)) = w₀ ^ 2 := by have := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e); omega
    rcases sq_sigma_three_pow_even_iff.mp hsig with ⟨h0, _⟩ | ⟨h2, _⟩ <;> omega
  · have hXeq : Q ^ e' = Q ^ e := le_antisymm ((hmin_of he' h32 heq').2 (Q ^ e) w₀ hPell0) (hmin0.2 (Q ^ e') w' (by rw [← pow_mul, mul_comm e' 2, ← pow_succ']; exact heq'))
    have he_eq := Nat.pow_right_injective hQ.one_lt hXeq; subst he_eq; exact ⟨rfl, Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_left_cancel hd₀_pos (by linarith [heq, heq']))⟩

/-- **Dual Minimality II (`a * x ^ 2 = 1 + p * (p ^ r) ^ 2`, 0 exceptions for `5 ≤ p`)**. -/
theorem prime_pow_add_one_pell_minimal_and_unique {p a r x : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 2 ≤ a) (_hpa : ¬ p ∣ a) (hr : 1 ≤ r) (heq : a * x ^ 2 = 1 + p * (p ^ r) ^ 2) :
    IsMinGenPell a p x (p ^ r) ∧ (∀ r' x' : ℕ, a * x' ^ 2 = 1 + p * (p ^ r') ^ 2 → r' = r ∧ x' = x) ∧
    (∀ U V : ℕ, 1 ≤ V → U ^ 2 = 1 + a * p * V ^ 2 → 2 * a * x ^ 2 - 1 ≤ U) := by
  have hmin_of : ∀ {r₁ x₁ : ℕ}, 1 ≤ r₁ → a * x₁ ^ 2 = 1 + p * (p ^ r₁) ^ 2 → IsMinGenPell a p x₁ (p ^ r₁) := by
    intro r₁ x₁ hr₁ heq₁; obtain ⟨X₁, Y₁, hmin⟩ := exists_minGenPell ⟨x₁, p ^ r₁, heq₁⟩; obtain ⟨n, hpair⟩ := genPell_orbit_complete ha hp.pos hmin x₁ (p ^ r₁) heq₁
    have hn0 : n = 0 := by
      by_contra hn_ne; have hX₁_pos := (genPell_sol_pos ha hmin.1).1; have hbin0 := genPell_binomial_and_strong_dvd ha hmin.1 (k := 0) (m := n) (N := n) (by ring)
      have hY_eq : (genPellPair a p X₁ Y₁ n).2 = p ^ r₁ := by rw [← hpair]
      obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow hp).mp (hY_eq ▸ hbin0.2.2.2); dsimp only [genPellPair] at hc_eq
      exact pell_binom_prime_pow_contra (M := p * Y₁ ^ 2) (C := a * X₁ ^ 2) hp (by omega) (by omega) hc_le (by have := Nat.one_le_pow 2 X₁ hX₁_pos; nlinarith)
        (Nat.coprime_of_dvd fun q hq hqp hqa ↦ hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqp _)).mp (hmin.1 ▸ hqa))) (dvd_mul_right p _)
        (by rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left (mul_dvd_mul_right (hp.dvd_choose_self (by decide) (by omega)) p) _) (f := fun m ↦ (genPellPair a p X₁ Y₁ m).2)
        (fun m ↦ by rw [(genPell_binomial_and_strong_dvd ha hmin.1 (k := 0) (m := m) (N := m) (by ring)).2.1, ← hc_eq, mul_sum]; exact sum_congr rfl fun j _ ↦ by dsimp only [genPellPair]; rw [pow_succ', mul_pow, mul_pow, pow_mul]; ring)
        hY_eq (fun m hm ↦ (genPell_strong_dvd ha hmin.1 hm).2)
    rw [hn0] at hpair; dsimp only [genPellPair] at hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact hmin
  have hmin0 := hmin_of hr heq; refine ⟨hmin0, ?_, fun U V hV hUV ↦ genPell_fundamental_unit_min ha hp.pos hmin0 hV hUV⟩
  intro r' x' heq'; have hx_le := hmin0.2 x' (p ^ r') heq'
  have hr'_pos : 1 ≤ r' := by
    have hsq : (p ^ r) ^ 2 ≤ (p ^ r') ^ 2 := Nat.le_of_mul_le_mul_left (by have := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hx_le 2); omega) hp.pos
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq); omega
  have hx_eq : x' = x := le_antisymm ((hmin_of hr'_pos heq').2 x (p ^ r) heq) hx_le
  exact ⟨Nat.pow_right_injective hp.one_lt (Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_left_cancel hp.pos (by linarith [heq, heq', congrArg (fun t ↦ a * t ^ 2) hx_eq]))), hx_eq⟩

/-- **Negative-sign Nagell–Ljunggren Theorem (0 exceptions)**: `p ^ k + 1 ≠ (p + 1) * x ^ 2` for odd prime `p ≥ 3` and odd `k ≥ 3`. -/
theorem no_sq_alt_sigma_prime_pow_odd {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk_odd : Odd k) (hk3 : 3 ≤ k) : ∀ x : ℕ, p ^ k + 1 ≠ (p + 1) * x ^ 2 := by
  intro x hx; rcases hk_odd with ⟨r, hk⟩; have hk' : k = 2 * r + 1 := hk; subst hk'; have hr1 : 1 ≤ r := by omega
  by_cases hp5 : 5 ≤ p
  · have hPell : (p + 1) * x ^ 2 = 1 + p * (p ^ r) ^ 2 := by rw [← pow_mul, mul_comm r 2, ← pow_succ']; omega
    have hx1 : x ≤ 1 := (prime_pow_add_one_pell_minimal_and_unique hp hp5 (by omega) (fun hd ↦ hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hd)) hr1 hPell).1.2 1 1 (by ring)
    have hsq : (p ^ r) ^ 2 ≤ 1 := Nat.le_of_mul_le_mul_left (by have := Nat.mul_le_mul_left (p + 1) (Nat.pow_le_pow_left hx1 2); rw [one_pow, mul_one] at this; omega) hp.pos
    have : p ^ r ≤ 1 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (by rw [one_pow]; exact hsq)
    have := Nat.pow_le_pow_right hp.pos hr1; rw [pow_one] at this; omega
  · have hp_eq3 : p = 3 := by rcases hp.eq_two_or_odd with rfl | h <;> omega
    subst hp_eq3
    have hx1 : 1 ≤ x := by by_contra h; rw [show x = 0 by omega, zero_pow (by decide), mul_zero] at hx; exact Nat.succ_ne_zero _ hx
    have hfac : (2 * x - 1) * (2 * x + 1) = 3 ^ (2 * r + 1) := by have : (2 * x - 1) * (2 * x + 1) + 1 = 4 * x ^ 2 := Int.natCast_inj.mp (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * x)]; push_cast; ring); linarith
    have hcop : Nat.Coprime (2 * x - 1) (2 * x + 1) := Nat.coprime_of_dvd fun q hq h1 h2 ↦ by rcases (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((show 2 * x + 1 - (2 * x - 1) = 2 by omega) ▸ Nat.dvd_sub h2 h1) with rfl; omega
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ⟨2 * x + 1, hfac.symm⟩; obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ⟨2 * x - 1, by rw [mul_comm, hfac]⟩
    have ha0 : a = 0 := by by_contra ha1; have hb0 : b = 0 := by by_contra hb1; exact Nat.prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (ha ▸ dvd_pow_self 3 ha1) (hb ▸ dvd_pow_self 3 hb1))
                           rw [hb0, pow_zero] at hb; omega
    rw [ha0, pow_zero] at ha; rw [show x = 1 by omega] at hx; have : 3 ^ 3 ≤ 3 ^ (2 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega); linarith

/-- Alternating geometric divisibility and `ℤ`-evaluation for odd exponents. -/
theorem alt_geom_dvd_and_eval {q m : ℕ} (hm : Odd m) :
    q + 1 ∣ q ^ m + 1 ∧ (((q ^ m + 1) / (q + 1) : ℕ) : ℤ) = ∑ j ∈ range m, (-1 : ℤ) ^ j * (q : ℤ) ^ j := by
  have hdiv : q + 1 ∣ q ^ m + 1 := Int.natCast_dvd_natCast.mp (by have h1 := sub_dvd_pow_sub_pow (q : ℤ) (-1 : ℤ) m; rw [Odd.neg_pow hm, one_pow, sub_neg_eq_add, sub_neg_eq_add] at h1; push_cast; exact h1)
  refine ⟨hdiv, mul_left_cancel₀ (show ((q : ℤ) + 1) ≠ 0 by positivity) ?_⟩
  have h1 : ((q : ℤ) + 1) * (((q ^ m + 1) / (q + 1) : ℕ) : ℤ) = (q : ℤ) ^ m + 1 := by exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [h1]; have hgeom := geom_sum_mul (-(q : ℤ)) m
  have hneg : (-(q : ℤ)) ^ m = -((q : ℤ) ^ m) := by rw [show -(q : ℤ) = (-1 : ℤ) * q by ring, mul_pow, Odd.neg_pow hm, one_pow]; ring
  have hsum : ∑ j ∈ range m, (-(q : ℤ)) ^ j = ∑ j ∈ range m, (-1 : ℤ) ^ j * (q : ℤ) ^ j := sum_congr rfl fun j _ ↦ by rw [show -(q : ℤ) = (-1 : ℤ) * q by ring, mul_pow]
  rw [hsum, hneg] at hgeom; linarith

/-! ### Block 3 — Effective Pure-`ℕ` Runge Engine & Composite-Exponent Exclusion -/

private lemma ne_pow_of_sandwich {m N A : ℕ} (hlo : A ^ m < m ^ m * N) (hhi : m ^ m * N < (A + 1) ^ m) : ∀ y : ℕ, N ≠ y ^ m := fun y hy ↦ by
  rw [hy, ← mul_pow] at hlo hhi; have := lt_of_pow_lt_pow_left₀ m (Nat.zero_le _) hlo; have := lt_of_pow_lt_pow_left₀ m (Nat.zero_le _) hhi; omega

/-- **Effective Runge Sandwich I (`σ 1 (q ^ (2 * m)) ≠ y ^ m`)**: for prime `q ≥ 3` and `m ≥ 3`. -/
theorem runge_sigma_two_mul_not_pow {m q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hm3 : 3 ≤ m) :
    (m * q ^ 2 + q) ^ m < m ^ m * σ 1 (q ^ (2 * m)) ∧ m ^ m * σ 1 (q ^ (2 * m)) < (m * q ^ 2 + q + 1) ^ m ∧ ∀ y : ℕ, σ 1 (q ^ (2 * m)) ≠ y ^ m := by
  have hσ : σ 1 (q ^ (2 * m)) = ∑ i ∈ range (2 * m + 1), q ^ i := sigma_one_apply_prime_pow hq
  have hlo : (m * q ^ 2 + q) ^ m < m ^ m * σ 1 (q ^ (2 * m)) := by
    rw [hσ, add_comm (m * q ^ 2) q, add_pow]
    have hch : ∀ k : ℕ, m.choose k ≤ m ^ k := fun k ↦ le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)) (Nat.descFactorial_eq_factorial_mul_choose m k ▸ Nat.descFactorial_le_pow m k)
    have hle : ∑ k ∈ range (m + 1), q ^ k * (m * q ^ 2) ^ (m - k) * m.choose k ≤ m ^ m * ∑ k ∈ range (m + 1), q ^ (2 * m - k) := by
      rw [mul_sum]; refine sum_le_sum fun k hk ↦ ?_; have hkm := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [mul_pow, ← pow_mul, show q ^ k * (m ^ (m - k) * q ^ (2 * (m - k))) * m.choose k = (m ^ (m - k) * m.choose k) * q ^ (2 * m - k) by rw [show 2 * m - k = k + 2 * (m - k) by omega, pow_add]; ring]
      exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (hch k)) (by rw [← pow_add, Nat.sub_add_cancel hkm]))
    have hsub : ∑ k ∈ range (m + 1), q ^ (2 * m - k) < ∑ i ∈ range (2 * m + 1), q ^ i := by
      have hr : ∑ k ∈ range (m + 1), q ^ (2 * m - k) = ∑ k ∈ range (m + 1), q ^ (m + k) := by rw [← sum_range_reflect (fun k ↦ q ^ (m + k)) (m + 1)]; exact sum_congr rfl fun k hk ↦ by congr 1; have := mem_range.mp hk; omega
      conv_rhs => rw [show 2 * m + 1 = m + (m + 1) by omega, sum_range_add]
      rw [hr]; have : 0 < ∑ i ∈ range m, q ^ i := sum_pos (fun _ _ ↦ pow_pos hq.pos _) ⟨0, mem_range.mpr (by omega)⟩; omega
    exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left hsub (pow_pos (by omega) m))
  have hhi : m ^ m * σ 1 (q ^ (2 * m)) < (m * q ^ 2 + q + 1) ^ m := by
    have htop : σ 1 (q ^ (2 * m)) = (∑ i ∈ range (2 * m - 2), q ^ i) + q ^ (2 * m - 2) + q ^ (2 * m - 1) + q ^ (2 * m) := by rw [hσ, show 2 * m + 1 = (2 * m - 2) + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ, sum_range_succ]; congr 2 <;> congr 1 <;> omega
    have hbin3 : (m * q ^ 2) ^ m + (q + 1) * (m * q ^ 2) ^ (m - 1) * m + (q + 1) ^ 2 * (m * q ^ 2) ^ (m - 2) * m.choose 2 ≤ (m * q ^ 2 + q + 1) ^ m := by
      conv_rhs => rw [show m * q ^ 2 + q + 1 = (q + 1) + m * q ^ 2 by ring, add_pow]
      have hle := sum_le_sum_of_subset (f := fun k ↦ (q + 1) ^ k * (m * q ^ 2) ^ (m - k) * m.choose k) (show ({0, 1, 2} : Finset ℕ) ⊆ range (m + 1) from fun k hk ↦ by simp only [mem_insert, mem_singleton] at hk; rw [mem_range]; rcases hk with rfl | rfl | rfl <;> omega)
      simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)), sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right] at hle; linarith
    have hgeom : (q - 1) * ∑ i ∈ range (2 * m - 2), q ^ i < q ^ (2 * m - 2) := by have h1 := one_add_pred_mul_sigma_one_prime_pow hq (2 * m - 3); rw [sigma_one_apply_prime_pow hq, show 2 * m - 3 + 1 = 2 * m - 2 by omega] at h1; omega
    have hch2 : 2 * m.choose 2 = m * (m - 1) := by rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hqineq : 3 * q ^ 2 ≤ (q - 1) * (q + 1) ^ 2 := Int.ofNat_le.mp (by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; nlinarith)
    have hmid : m ^ m * ∑ i ∈ range (2 * m - 2), q ^ i < (q + 1) ^ 2 * (m * q ^ 2) ^ (m - 2) * m.choose 2 := by
      refine Nat.lt_of_mul_lt_mul_left (a := 2 * (q - 1)) (lt_of_lt_of_le (b := 2 * m ^ m * q ^ (2 * m - 2))
        (by rw [show 2 * (q - 1) * (m ^ m * ∑ i ∈ range (2 * m - 2), q ^ i) = 2 * m ^ m * ((q - 1) * ∑ i ∈ range (2 * m - 2), q ^ i) by ring]; exact Nat.mul_lt_mul_of_pos_left hgeom (by positivity)) ?_)
      rw [show 2 * (q - 1) * ((q + 1) ^ 2 * (m * q ^ 2) ^ (m - 2) * m.choose 2) = (2 * m.choose 2) * ((q - 1) * (q + 1) ^ 2) * (m * q ^ 2) ^ (m - 2) by ring, hch2, mul_pow, ← pow_mul,
        show m ^ m = m * (m * m ^ (m - 2)) by rw [← pow_succ', ← pow_succ']; congr 1; omega, show q ^ (2 * m - 2) = q ^ 2 * q ^ (2 * (m - 2)) by rw [← pow_add]; congr 1; omega]
      have hstep : (2 * m) * q ^ 2 ≤ (m - 1) * ((q - 1) * (q + 1) ^ 2) := le_trans (Nat.mul_le_mul_right _ (by omega : 2 * m ≤ 3 * (m - 1))) (by rw [show 3 * (m - 1) * q ^ 2 = (m - 1) * (3 * q ^ 2) by ring]; exact Nat.mul_le_mul_left _ hqineq)
      have := Nat.mul_le_mul_right (m * m ^ (m - 2) * q ^ (2 * (m - 2))) hstep; linarith
    have htop_eq : m ^ m * (q ^ (2 * m - 2) + q ^ (2 * m - 1) + q ^ (2 * m)) = (m * q ^ 2) ^ m + (q + 1) * (m * q ^ 2) ^ (m - 1) * m := by
      have hm1 : m ^ (m - 1) * m = m ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show q ^ (2 * (m - 1)) = q ^ (2 * m - 2) by congr 1; omega, show q ^ (2 * m - 1) = q * q ^ (2 * m - 2) by rw [← pow_succ']; congr 1; omega, ← hm1]; ring
    rw [htop, mul_add, mul_add, mul_add]; linarith
  exact ⟨hlo, hhi, ne_pow_of_sandwich hlo hhi⟩

/-- **Effective Runge Sandwich II (`p ^ (2 * m + 1) + 1 ≠ (p + 1) * y ^ m`)**: for all `m ≥ 2`, `p ≥ 3`. -/
theorem runge_alt_sigma_not_pow {m p : ℕ} (hm2 : 2 ≤ m) (hp3 : 3 ≤ p) :
    (m * p ^ 2 - p) ^ m < m ^ m * ((p ^ (2 * m + 1) + 1) / (p + 1)) ∧ m ^ m * ((p ^ (2 * m + 1) + 1) / (p + 1)) < (m * p ^ 2 - p + 1) ^ m ∧
    ∀ y : ℕ, p ^ (2 * m + 1) + 1 ≠ (p + 1) * y ^ m := by
  have hmul : (p + 1) * ((p ^ (2 * m + 1) + 1) / (p + 1)) = p ^ (2 * m + 1) + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval ⟨m, rfl⟩).1
  have hlo : (m * p ^ 2 - p) ^ m < m ^ m * ((p ^ (2 * m + 1) + 1) / (p + 1)) := by
    refine Nat.lt_of_mul_lt_mul_left (a := p + 1) ?_
    rw [show (p + 1) * (m ^ m * ((p ^ (2 * m + 1) + 1) / (p + 1))) = m ^ m * (p ^ (2 * m + 1) + 1) by rw [← mul_assoc, mul_comm (p + 1), mul_assoc, hmul]]
    have hbern : m ^ m * p ^ (m - 1) * (p + 1) ≤ (m * p + 1) ^ m := by
      conv_rhs => rw [add_comm (m * p) 1, add_pow]
      have hle := sum_le_sum_of_subset (f := fun k ↦ 1 ^ k * (m * p) ^ (m - k) * m.choose k) (show ({0, 1} : Finset ℕ) ⊆ range (m + 1) from fun k hk ↦ by simp only [mem_insert, mem_singleton] at hk; rw [mem_range]; rcases hk with rfl | rfl <;> omega)
      simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), sum_singleton, one_pow, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one, Nat.choose_one_right] at hle
      have hm1 : m ^ (m - 1) * m = m ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hp1 : p ^ (m - 1) * p = p ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      simpa only [one_pow, one_mul, Nat.cast_id] using (show (m * p) ^ m + (m * p) ^ (m - 1) * m = m ^ m * p ^ (m - 1) * (p + 1) by rw [mul_pow, mul_pow, ← hm1, ← hp1]; ring) ▸ hle
    have hdiff : (m * p - 1) * (m * p + 1) < (m * p) ^ 2 := by have : (m * p - 1) * (m * p + 1) + 1 = (m * p) ^ 2 := Int.natCast_inj.mp (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ m * p)]; push_cast; ring); omega
    have hlt_mp : (p + 1) * (m * p - 1) ^ m < m ^ m * p ^ (m + 1) := Nat.lt_of_mul_lt_mul_left (a := m ^ m * p ^ (m - 1)) (by
      calc m ^ m * p ^ (m - 1) * ((p + 1) * (m * p - 1) ^ m) = (m ^ m * p ^ (m - 1) * (p + 1)) * (m * p - 1) ^ m := by ring
        _ ≤ (m * p + 1) ^ m * (m * p - 1) ^ m := Nat.mul_le_mul_right _ hbern
        _ = ((m * p - 1) * (m * p + 1)) ^ m := by rw [← mul_pow, mul_comm]
        _ < ((m * p) ^ 2) ^ m := Nat.pow_lt_pow_left hdiff (by omega)
        _ = m ^ m * p ^ (m - 1) * (m ^ m * p ^ (m + 1)) := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show m ^ (2 * m) = m ^ m * m ^ m by rw [← pow_add, two_mul], show p ^ (2 * m) = p ^ (m - 1) * p ^ (m + 1) by rw [← pow_add]; congr 1; omega]; ring)
    rw [show m * p ^ 2 - p = p * (m * p - 1) by rw [Nat.mul_sub, mul_one]; ring_nf, mul_pow]
    have h1 := Nat.mul_lt_mul_of_pos_left hlt_mp (pow_pos (by omega : 0 < p) m)
    have h2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (p ^ (2 * m + 1))) (pow_pos (by omega : 0 < m) m)
    have h3 : p ^ (2 * m + 1) = p ^ m * p ^ (m + 1) := by rw [← pow_add]; congr 1; omega
    rw [h3] at h2 ⊢; linarith
  have hhi : m ^ m * ((p ^ (2 * m + 1) + 1) / (p + 1)) < (m * p ^ 2 - p + 1) ^ m := by
    refine Nat.lt_of_mul_lt_mul_left (a := p + 1) ?_
    rw [show (p + 1) * (m ^ m * ((p ^ (2 * m + 1) + 1) / (p + 1))) = m ^ m * (p ^ (2 * m + 1) + 1) by rw [← mul_assoc, mul_comm (p + 1), mul_assoc, hmul]]
    have hbernZ : ∀ (X Y : ℤ) (n : ℕ), 0 ≤ Y → Y ≤ X → 1 ≤ n → X ^ n - n * X ^ (n - 1) * Y ≤ (X - Y) ^ n := fun X Y n hY hYX hn ↦ by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simp only [zero_add, pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, le_refl]
        · have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) (by omega : 0 ≤ X - Y); have : (0 : ℤ) ≤ (n : ℤ) * X ^ (n - 1) * Y ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by omega) _)) (sq_nonneg Y)
          rw [← pow_succ', show (X - Y) * (X ^ n - n * X ^ (n - 1) * Y) = X ^ (n + 1) - ((n + 1 : ℕ) : ℤ) * X ^ n * Y + (n : ℤ) * X ^ (n - 1) * Y ^ 2 by rw [show X ^ (n + 1) = X * X ^ n by rw [pow_succ'], show X ^ n = X * X ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]]; push_cast; ring] at h1; rw [Nat.add_sub_cancel]; linarith
    have hb := hbernZ ((m : ℤ) * p ^ 2) ((p : ℤ) - 1) m (by omega) (by nlinarith) (by omega)
    have hZ : ((m ^ m * (p ^ (2 * m + 1) + 1) : ℕ) : ℤ) < (((p + 1) * (m * p ^ 2 - p + 1) ^ m : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, show ((m * p ^ 2 - p + 1 : ℕ) : ℤ) = (m : ℤ) * p ^ 2 - ((p : ℤ) - 1) by rw [Nat.cast_add, Nat.cast_sub (by nlinarith : p ≤ m * p ^ 2)]; push_cast; ring]
      have hmul_b := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℤ) ≤ (p : ℤ) + 1)
      rw [show ((p : ℤ) + 1) * (((m : ℤ) * p ^ 2) ^ m - (m : ℤ) * ((m : ℤ) * p ^ 2) ^ (m - 1) * ((p : ℤ) - 1)) = (m : ℤ) ^ m * ((p : ℤ) ^ (2 * m + 1) + (p : ℤ) ^ (2 * m - 2)) by
        have hm1 : (m : ℤ) ^ (m - 1) * (m : ℤ) = (m : ℤ) ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (p : ℤ) ^ (2 * (m - 1)) = (p : ℤ) ^ (2 * m - 2) by congr 1; omega, show (p : ℤ) ^ (2 * m) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * m - 2) by rw [← pow_add]; congr 1; omega, show (p : ℤ) ^ (2 * m + 1) = (p : ℤ) ^ 3 * (p : ℤ) ^ (2 * m - 2) by rw [← pow_add]; congr 1; omega, ← hm1]; ring] at hmul_b
      have : (1 : ℤ) < (p : ℤ) ^ (2 * m - 2) := one_lt_pow₀ (by omega : (1 : ℤ) < p) (by omega)
      have := mul_lt_mul_of_pos_left (by linarith : (p : ℤ) ^ (2 * m + 1) + 1 < (p : ℤ) ^ (2 * m + 1) + (p : ℤ) ^ (2 * m - 2)) (by positivity : (0 : ℤ) < (m : ℤ) ^ m); push_cast; linarith
    exact_mod_cast hZ
  exact ⟨hlo, hhi, fun y hy ↦ ne_pow_of_sandwich hlo hhi y (by rw [hy, Nat.mul_div_right _ (by omega)])⟩

private lemma geom_sum_nat {X n : ℕ} (hX : 1 ≤ X) : (X - 1) * ∑ j ∈ range n, X ^ j = X ^ n - 1 :=
  Int.natCast_inj.mp (by rw [Nat.cast_mul, Nat.cast_sub hX, Nat.cast_sub (Nat.one_le_pow n X hX)]; push_cast; linarith [geom_sum_mul (X : ℤ) n])

/-- **Composite-exponent prime-power exclusion**: `σ 1 (q ^ (k - 1)) ≠ p ^ a` for prime `q`, odd prime `p`, and composite `k ≥ 2`. -/
theorem sigma_prime_pow_composite_exp_ne_prime_pow {q p k a : ℕ} (hq : q.Prime) (hp : p.Prime) (hp_odd : Odd p) (hk_comp : ¬ k.Prime) (hk2 : 2 ≤ k) : σ 1 (q ^ (k - 1)) ≠ p ^ a := by
  intro hEq; set d := k.minFac; have hd_pr : d.Prime := Nat.minFac_prime (by omega); set e := k / d; have hde : d * e = k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
  have he2 : 2 ≤ e := by have he0 : e ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hde; omega
                         have he1 : e ≠ 1 := fun h1 ↦ hk_comp (by rw [← hde, h1, mul_one]; exact hd_pr)
                         have : 0 ≤ e := Nat.zero_le e; omega
  have hqd1 : 1 ≤ q ^ d := Nat.one_le_pow d q hq.pos; have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq.pos; set A := σ 1 (q ^ (d - 1)); set B := ∑ j ∈ range e, (q ^ d) ^ j
  have hA_mul : (q - 1) * A = q ^ d - 1 := by have := one_add_pred_mul_sigma_one_prime_pow hq (d - 1); rw [show d - 1 + 1 = d by have := hd_pr.two_le; omega] at this; dsimp only [A]; omega
  have hAB : A * B = p ^ a := by
    rw [← hEq]; refine Nat.mul_left_cancel (by have := hq.two_le; omega : 0 < q - 1) ?_
    have h1 : (q - 1) * σ 1 (q ^ (k - 1)) = q ^ k - 1 := by have := one_add_pred_mul_sigma_one_prime_pow hq (k - 1); rw [show k - 1 + 1 = k by omega] at this; omega
    rw [← mul_assoc, hA_mul, geom_sum_nat hqd1, ← pow_mul, hde, h1]
  have hgt1 : ∀ {X n : ℕ}, 2 ≤ X → 2 ≤ n → 1 < ∑ j ∈ range n, X ^ j := fun {X n} hX hn ↦ by rw [show n = (n - 1) + 1 by omega, sum_range_succ', pow_zero]; have := sum_pos (s := range (n - 1)) (f := fun j ↦ X ^ (j + 1)) (fun _ _ ↦ pow_pos (by omega) _) ⟨0, mem_range.mpr (by omega)⟩; omega
  have hp_dvd_of : ∀ {M : ℕ}, 1 < M → M ∣ p ^ a → p ∣ M := fun {M} hM hMd ↦ by
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow hp).mp hMd; have : 1 ≤ u := by by_contra h; rw [show u = 0 by omega, pow_zero] at hu; omega
    exact hu ▸ dvd_pow_self p (by omega)
  have hA_eq : A = ∑ i ∈ range d, q ^ i := by dsimp only [A]; rw [sigma_one_apply_prime_pow hq, show d - 1 + 1 = d by have := hd_pr.two_le; omega]
  have hp_dvd_A : p ∣ A := hp_dvd_of (hA_eq ▸ hgt1 hq.two_le hd_pr.two_le) ⟨B, hAB.symm⟩
  have hqd_mod : p ∣ q ^ d - 1 := dvd_trans hp_dvd_A ⟨q - 1, by rw [mul_comm, hA_mul]⟩
  have hqd2 : 2 ≤ q ^ d := le_trans hq.two_le (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hd_pr.pos)
  have hp_dvd_B : p ∣ B := hp_dvd_of (hgt1 hqd2 he2) ⟨A, by rw [mul_comm, hAB]⟩
  have hp_dvd_e : p ∣ e := by
    let : Fact p.Prime := ⟨hp⟩
    have hqd1Z : ((q ^ d : ℕ) : ZMod p) = 1 := sub_eq_zero.mp (by have h0 := (ZMod.natCast_eq_zero_iff (q ^ d - 1) p).mpr hqd_mod; rwa [Nat.cast_sub hqd1, Nat.cast_one] at h0)
    have hB0 : ((B : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff B p).mpr hp_dvd_B; rw [show B = ∑ j ∈ range e, (q ^ d) ^ j from rfl, Nat.cast_sum] at hB0
    exact (ZMod.natCast_eq_zero_iff e p).mp (by simpa only [Nat.cast_pow, hqd1Z, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using hB0)
  rcases hp_dvd_e with ⟨e', he'⟩; set C := ∑ j ∈ range p, (q ^ d) ^ j
  have hC_dvd_B : C ∣ B := ⟨∑ i ∈ range e', ((q ^ d) ^ p) ^ i, Nat.mul_left_cancel (by omega : 0 < q ^ d - 1) (by rw [geom_sum_nat hqd1, ← mul_assoc, geom_sum_nat hqd1, geom_sum_nat (Nat.one_le_pow _ _ hqd1), ← pow_mul, ← pow_mul, ← pow_mul, he'])⟩
  obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans hC_dvd_B ⟨A, by rw [mul_comm, hAB]⟩)
  have hC_gt_p : p < C := by simpa only [sum_const, card_range, smul_eq_mul, mul_one] using sum_lt_sum (s := range p) (f := fun _ ↦ 1) (g := fun j ↦ (q ^ d) ^ j) (fun j _ ↦ Nat.one_le_pow j _ hqd1) ⟨1, mem_range.mpr hp.one_lt, by rw [pow_one]; omega⟩
  have hp2_C : p ^ 2 ∣ C := by have hc2 : 2 ≤ c := by by_contra h; have := hp.two_le; rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rw [hc] at hC_gt_p <;> simp only [pow_zero, pow_one] at hC_gt_p <;> omega
                               exact hc ▸ pow_dvd_pow p hc2
  rcases hqd_mod with ⟨t, ht⟩; have ht_pos : 1 ≤ t := by by_contra h; rw [show t = 0 by omega, mul_zero] at ht; omega
  have hC_bin : C = ∑ j ∈ range p, p.choose (j + 1) * (p * t) ^ j := by
    apply Nat.mul_left_cancel (Nat.mul_pos hp.pos ht_pos)
    have h1 : (p * t) * C = (p * t + 1) ^ p - 1 := by rw [show p * t + 1 = q ^ d by omega, ← ht, geom_sum_nat hqd1]
    rw [h1, mul_sum, add_pow, sum_range_succ', pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_id, mul_one, Nat.add_sub_cancel]
    exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, Nat.cast_id, pow_succ']; ring
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨u, rfl⟩; have := hp.two_le; omega
  rw [hC_bin, show range p = range ((p - 1) + 1) by congr 1; omega, sum_range_succ', zero_add, Nat.choose_one_right, pow_zero, mul_one] at hp2_C
  have htail : p ^ 2 ∣ ∑ j ∈ range (p - 1), p.choose (j + 1 + 1) * (p * t) ^ (j + 1) := dvd_sum fun j _ ↦ by
    cases j with | zero => rw [show p.choose (0 + 1 + 1) * (p * t) ^ (0 + 1) = (p.choose 2 * p) * t by ring]; exact dvd_mul_of_dvd_left (by rw [sq]; exact mul_dvd_mul_right (hp.dvd_choose_self (by decide) (by omega)) p) _
                 | succ j => rw [mul_pow]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _) _
  have := Nat.le_of_dvd hp.pos ((Nat.dvd_add_right htail).mp hp2_C); nlinarith

/-! ### Block 4 — 2-Adic Brauer–Manin `Φ₃ / Φ₆` Duality & Anti-Spoof Filter -/

private lemma int_three_dvd_of_sq {z : ℤ} (h : (3 : ℤ) ∣ z ^ 2) : (3 : ℤ) ∣ z := by
  have hN : 3 ∣ z.natAbs ^ 2 := by rw [← Int.natAbs_pow]; exact Int.natCast_dvd.mp (show ((3 : ℕ) : ℤ) ∣ z ^ 2 from h)
  exact Int.natCast_dvd.mpr (Nat.prime_three.dvd_of_dvd_pow hN)

/-- **2-Adic Brauer–Manin parity invariant on `r * Y ^ 2 = 1 + 3 * u ^ 2`**: if an odd-`Y` solution exists, EVERY solution has odd `Y`. -/
theorem realQuad_pell_3r_no_even_odd {r : ℕ} (hr2 : 2 ≤ r) (hodd_sol : ∃ u₁ Y₁ : ℕ, Odd Y₁ ∧ r * Y₁ ^ 2 = 1 + 3 * u₁ ^ 2) : ∀ u Y : ℕ, r * Y ^ 2 = 1 + 3 * u ^ 2 → Odd Y := by
  obtain ⟨u₁, Y₁, hY₁_odd, hsol₁⟩ := hodd_sol; obtain ⟨Y₀, u₀, hmin⟩ := exists_minGenPell ⟨Y₁, u₁, hsol₁⟩; obtain ⟨n₁, hn₁⟩ := genPell_orbit_complete hr2 (by decide) hmin Y₁ u₁ hsol₁
  have hY₀_odd : Y₀ % 2 = 1 := by have := genPellPair_fst_mod_two hr2 hmin.1 n₁; rw [← (Prod.mk.inj hn₁).1, Nat.odd_iff.mp hY₁_odd] at this; exact this.symm
  intro u Y hsol; obtain ⟨n, hn⟩ := genPell_orbit_complete hr2 (by decide) hmin Y u hsol; exact Nat.odd_iff.mpr (by rw [(Prod.mk.inj hn).1, genPellPair_fst_mod_two hr2 hmin.1 n, hY₀_odd])

/-- **`Φ₃ / Φ₆` Parity Duality on `3 * r`** (including the infinite family `r = 12 * m ^ 2 + 1`, `Odd m`). -/
theorem phi3_phi6_parity_duality_3r {r : ℕ} (hr2 : 2 ≤ r) (hodd_sol : ∃ u₁ Y₁ : ℕ, Odd Y₁ ∧ r * Y₁ ^ 2 = 1 + 3 * u₁ ^ 2) :
    (∀ q x : ℤ, q ^ 2 + q + 1 ≠ 3 * (r : ℤ) * x ^ 2 ∧ q ^ 2 - q + 1 ≠ 3 * (r : ℤ) * x ^ 2) ∧
    (∀ m : ℕ, Odd m → (12 * m ^ 2 + 1) % 24 = 13 ∧ ∀ q x : ℤ, q ^ 2 + q + 1 ≠ 3 * ((12 * m ^ 2 + 1 : ℕ) : ℤ) * x ^ 2 ∧ q ^ 2 - q + 1 ≠ 3 * ((12 * m ^ 2 + 1 : ℕ) : ℤ) * x ^ 2) := by
  have hmain : ∀ {R : ℕ}, 2 ≤ R → (∃ u₁ Y₁ : ℕ, Odd Y₁ ∧ R * Y₁ ^ 2 = 1 + 3 * u₁ ^ 2) → ∀ q x : ℤ, q ^ 2 + q + 1 ≠ 3 * (R : ℤ) * x ^ 2 ∧ q ^ 2 - q + 1 ≠ 3 * (R : ℤ) * x ^ 2 := fun {R} hR hsol ↦ by
    have hplus : ∀ q x : ℤ, q ^ 2 + q + 1 ≠ 3 * (R : ℤ) * x ^ 2 := fun q x hq ↦ by
      have h4 : (2 * q + 1) ^ 2 + 3 = 12 * (R : ℤ) * x ^ 2 := by linear_combination 4 * hq
      rcases int_three_dvd_of_sq (z := 2 * q + 1) ⟨4 * (R : ℤ) * x ^ 2 - 1, by linarith⟩ with ⟨v, hv⟩
      have hPell : R * (2 * x.natAbs) ^ 2 = 1 + 3 * v.natAbs ^ 2 := Int.natCast_inj.mp (by rw [hv] at h4; push_cast; rw [mul_pow, sq_abs, sq_abs]; linarith)
      exact (Nat.not_even_iff_odd.mpr (realQuad_pell_3r_no_even_odd hR hsol v.natAbs (2 * x.natAbs) hPell)) ⟨x.natAbs, by ring⟩
    exact fun q x ↦ ⟨hplus q x, fun h ↦ hplus (-q) x (by linear_combination h)⟩
  refine ⟨hmain hr2 hodd_sol, fun m ⟨t, ht⟩ ↦ ?_⟩; have ht' : m = 2 * t + 1 := ht; subst ht'
  exact ⟨by rw [show 12 * (2 * t + 1) ^ 2 + 1 = 24 * (2 * t ^ 2 + 2 * t) + 13 by ring]; omega,
    hmain (by have := Nat.one_le_pow 2 (2 * t + 1) (by omega); omega) ⟨2 * (2 * t + 1), 1, ⟨0, rfl⟩, by ring⟩⟩

/-- **No odd-odd `±4` Pell solutions for `D = k ^ 2 + 1` (`Even k`, `4 ≤ k`)**: pure-`ℤ` infinite descent. -/
theorem no_odd_pell_four_of_sq_add_one {k : ℕ} (hk_ev : Even k) (hk4 : 4 ≤ k) :
    ∀ A B : ℤ, Odd A → Odd B → A ^ 2 - ((k ^ 2 + 1 : ℕ) : ℤ) * B ^ 2 ≠ 4 ∧ A ^ 2 - ((k ^ 2 + 1 : ℕ) : ℤ) * B ^ 2 ≠ -4 := by
  have hunion : ∀ N : ℕ, ∀ A B : ℤ, B.natAbs = N → Odd A → Odd B → A ^ 2 - ((k ^ 2 + 1 : ℕ) : ℤ) * B ^ 2 = 4 ∨ A ^ 2 - ((k ^ 2 + 1 : ℕ) : ℤ) * B ^ 2 = -4 → False := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro A B hBN hA hB hEq; set a : ℤ := |A|; set b : ℤ := |B|
      have ha_odd : Odd a := by dsimp only [a]; rcases abs_choice A with h | h <;> rw [h]; exact hA; exact hA.neg
      have hb_odd : Odd b := by dsimp only [b]; rcases abs_choice B with h | h <;> rw [h]; exact hB; exact hB.neg
      have hb1 : 1 ≤ b := by have h0 : b ≠ 0 := fun h ↦ by rw [h] at hb_odd; exact (Int.not_even_iff_odd.mpr hb_odd) ⟨0, rfl⟩
                             have := abs_nonneg B; omega
      have ha0 : 0 ≤ a := abs_nonneg A; have hEq_ab : a ^ 2 - ((k : ℤ) ^ 2 + 1) * b ^ 2 = 4 ∨ a ^ 2 - ((k : ℤ) ^ 2 + 1) * b ^ 2 = -4 := by simpa only [a, b, sq_abs, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hEq
      set A' : ℤ := (k : ℤ) * a - ((k : ℤ) ^ 2 + 1) * b; set B' : ℤ := a - (k : ℤ) * b
      have hk_evZ : Even (k : ℤ) := by rcases hk_ev with ⟨t, rfl⟩; exact ⟨(t : ℤ), by push_cast; ring⟩
      have hA'_odd : Odd A' := by dsimp only [A']; rcases hk_evZ with ⟨t, ht⟩; rcases hb_odd with ⟨s, hs⟩; exact ⟨t * a - (2 * t ^ 2 * (2 * s + 1) + s + 1), by rw [ht, hs]; ring⟩
      have hB'_odd : Odd B' := by dsimp only [B']; rcases hk_evZ with ⟨t, ht⟩; rcases ha_odd with ⟨s, hs⟩; exact ⟨s - t * b, by rw [ht, hs]; ring⟩
      have hEq' : A' ^ 2 - ((k ^ 2 + 1 : ℕ) : ℤ) * B' ^ 2 = 4 ∨ A' ^ 2 - ((k ^ 2 + 1 : ℕ) : ℤ) * B' ^ 2 = -4 := by
        have hid : A' ^ 2 - ((k : ℤ) ^ 2 + 1) * B' ^ 2 = -(a ^ 2 - ((k : ℤ) ^ 2 + 1) * b ^ 2) := by dsimp only [A', B']; ring
        push_cast; rcases hEq_ab with h | h; exact Or.inr (by linarith); exact Or.inl (by linarith)
      have hlt : B'.natAbs < N := by
        have hpos4 : 0 < 2 * (k : ℤ) * b ^ 2 - 4 := by nlinarith
        have hupper : a < ((k : ℤ) + 1) * b := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rcases hEq_ab with h | h <;> nlinarith)
        have hlower : ((k : ℤ) - 1) * b < a := lt_of_pow_lt_pow_left₀ 2 ha0 (by rcases hEq_ab with h | h <;> nlinarith)
        have : |B'| < b := abs_lt.mpr ⟨by dsimp only [B']; linarith, by dsimp only [B']; linarith⟩; have : b = (N : ℤ) := by dsimp only [b]; rw [← hBN, Int.natCast_natAbs]
        exact Int.ofNat_lt.mp (by rw [Int.natCast_natAbs]; linarith)
      exact ih B'.natAbs hlt A' B' rfl hA'_odd hB'_odd hEq'
  exact fun A B hA hB ↦ ⟨fun h ↦ hunion B.natAbs A B rfl hA hB (Or.inl h), fun h ↦ hunion B.natAbs A B rfl hA hB (Or.inr h)⟩

/-- **Brauer–Manin `37` exclusion on `Φ₃ / Φ₆`**: `q ^ 2 + q + 1 ≠ 37 * x ^ 2` and `q ^ 2 - q + 1 ≠ 37 * x ^ 2` for all `q, x : ℤ`. -/
theorem phi3_phi6_ne_37_mul_sq : ∀ q x : ℤ, q ^ 2 + q + 1 ≠ 37 * x ^ 2 ∧ q ^ 2 - q + 1 ≠ 37 * x ^ 2 := by
  have hplus : ∀ q x : ℤ, q ^ 2 + q + 1 ≠ 37 * x ^ 2 := fun q x hq ↦ by
    set X : ℤ := 2 * q + 1; set Y : ℤ := 2 * x; have hXY : X ^ 2 - 37 * Y ^ 2 = -3 := by dsimp only [X, Y]; linear_combination 4 * hq
    have hX3 : X % 3 ≠ 0 := fun h0 ↦ by
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨t, ht⟩; rcases int_three_dvd_of_sq (z := Y) ⟨3 * t ^ 2 - 12 * Y ^ 2 + 1, by rw [ht] at hXY; linarith⟩ with ⟨u, hu⟩
      have := Int.emod_eq_zero_of_dvd (⟨t ^ 2 - 37 * u ^ 2, by rw [ht, hu] at hXY; linarith⟩ : (9 : ℤ) ∣ -3); omega
    have hY3 : Y % 3 ≠ 0 := fun h0 ↦ by rcases Int.dvd_of_emod_eq_zero h0 with ⟨u, hu⟩; exact hX3 (Int.emod_eq_zero_of_dvd (int_three_dvd_of_sq (z := X) ⟨111 * u ^ 2 - 1, by rw [hu] at hXY; linarith⟩))
    have hkill : ∀ s : ℤ, s ^ 2 = 1 → (3 : ℤ) ∣ (7 * X - 37 * s * Y) → (3 : ℤ) ∣ (7 * Y - s * X) → False := fun s hs ⟨A, hA⟩ ⟨B, hB⟩ ↦ by
      have hAB : A ^ 2 - 37 * B ^ 2 = -4 := by
        have h9 : 9 * (A ^ 2 - 37 * B ^ 2) = (3 * A) ^ 2 - 37 * (3 * B) ^ 2 := by ring
        rw [← hA, ← hB] at h9
        have hid : (7 * X - 37 * s * Y) ^ 2 - 37 * (7 * Y - s * X) ^ 2 = 12 * (X ^ 2 - 37 * Y ^ 2) + (37 * X ^ 2 - 1369 * Y ^ 2) * (1 - s ^ 2) := by ring
        rw [hXY, hs] at hid; linarith
      have hs_pm := sq_eq_one_iff.mp hs
      have hA_odd : Odd A := Int.odd_iff.mpr (by have : (3 * A) % 2 = 1 := by rw [← hA]; dsimp only [X, Y]; rcases hs_pm with rfl | rfl <;> omega
                                                 omega)
      have hB_odd : Odd B := Int.odd_iff.mpr (by have : (3 * B) % 2 = 1 := by rw [← hB]; dsimp only [X, Y]; rcases hs_pm with rfl | rfl <;> omega
                                                 omega)
      exact (no_odd_pell_four_of_sq_add_one (k := 6) ⟨3, rfl⟩ (by decide) A B hA_odd hB_odd).2 (by simpa only [show ((6 ^ 2 + 1 : ℕ) : ℤ) = 37 by decide] using hAB)
    by_cases heq : X % 3 = Y % 3
    · rcases Int.dvd_of_emod_eq_zero (by omega : (X - Y) % 3 = 0) with ⟨k, hk⟩; exact hkill 1 (by decide) ⟨7 * k - 10 * Y, by linarith⟩ ⟨2 * Y - k, by linarith⟩
    · have hX12 : X % 3 = 1 ∨ X % 3 = 2 := by omega
      have hY12 : Y % 3 = 1 ∨ Y % 3 = 2 := by omega
      rcases Int.dvd_of_emod_eq_zero (by rcases hX12 with h1 | h1 <;> rcases hY12 with h2 | h2 <;> omega : (X + Y) % 3 = 0) with ⟨k, hk⟩
      exact hkill (-1) (by decide) ⟨7 * k + 10 * Y, by linarith⟩ ⟨k + 2 * Y, by linarith⟩
  exact fun q x ↦ ⟨hplus q x, fun h ↦ hplus (-q) x (by linear_combination h)⟩

/-- **Anti-Spoof & Sharpness Filter**: certifies `descartesSpoof`, `(3, 5)`, `23^3 + 1 = 2 * 78^2`,
`5^3 + 1 = 2 * 7 * 3^2`, `18^2 + 18 + 1 = 7^3`, and `10^2 + 10 + 1 = 3 * 37 * 1^2`. -/
theorem descartesSpoof_stormer_runge_filter :
    IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021 ∧
    (3 ^ 5 = 1 + 2 * 11 ^ 2 ∧ 3 ^ 1 = 1 + 2 * 1 ^ 2) ∧ 23 ^ 3 + 1 = 2 * 78 ^ 2 ∧ 5 ^ 3 + 1 = 2 * 7 * 3 ^ 2 ∧
    18 ^ 2 + 18 + 1 = 7 ^ 3 ∧ (10 ^ 2 + 10 + 1 = 3 * 37 * 1 ^ 2 ∧ 37 % 24 = 13 ∧ 37 * 2 ^ 2 = 1 + 3 * 7 ^ 2) ∧
    (13 * 1 ^ 2 = 1 + 3 * 2 ^ 2 ∧ ∀ q x : ℤ, q ^ 2 + q + 1 ≠ 39 * x ^ 2 ∧ q ^ 2 - q + 1 ≠ 39 * x ^ 2) := by
  have hval : (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 := by unfold descartesSpoof spoofValue; norm_num
  have h39 := (phi3_phi6_parity_duality_3r (r := 13) (by decide) ⟨2, 1, ⟨0, rfl⟩, by decide⟩).1
  refine ⟨descartesSpoof_isSpoofPerfect, hval, by norm_num, ⟨by decide, by decide⟩, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide⟩, by decide, fun q x ↦ by simpa only [show (3 : ℤ) * (13 : ℕ) = 39 by decide] using h39 q x⟩

end Strategy.Proofs
