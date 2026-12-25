module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.ClassGroup.Basic
public import Strategy.CanonicalForm

import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imaginary-Quadratic Class-Group Descent on `α ≥ 5` & All-`α` Odd Perfect Numbers

Pure-Mathlib (`v4.37.0`) formalization of the unconditional infinite-family imaginary-quadratic
class-group descent theorem:

Whenever `Q ^ k = 1 + d * w ^ 2` with `5 ≤ Q`, `Q % 4 = 1`, `Odd k`, `3 ≤ k`, and `0 < d`,
the ideal class group of `ℚ(√(-d))` contains an element of **exact order `k`**, hence
`k ∣ h(-d)`, `¬ Nat.Coprime k h(-d)`, `k ≤ h(-d)`, and `h(-d) ≠ 2 ^ r` for every `r : ℕ`.

## Main sections

1. **Core definitions & rings of integers**: `ImagQuadField`, `imagQuadClassNumber`,
   `imagQuad_isIntegralClosure_mod4_ne3`, `imagQuad_isIntegralClosure_mod4_eq3`,
   `imagQuad_ringOfIntegersEquiv_mod4_ne3`, `imagQuad_ringOfIntegersEquiv_mod4_eq3`,
   `classNumber_eq_of_ringEquiv`, `imagQuadClassNumber_mul_sq`.
2. **Ideal `k`-th power identity**: `ideal_pow_eq_span_of_coprime_sum_two` in an arbitrary
   `CommRing R` with zero Dedekind factorization machinery.
3. **Unit absorption & unified impossibility**: `quadAlg_units_absorb_odd_pow_mod4_ne3`,
   `quadAlg_units_absorb_odd_pow_mod4_eq3`, 2-adic binomial valuation domination, and
   6-line Lucas congruence `B ∣ lucasSeq a B n - a ^ n` (`n ≥ 1`).
4. **Headline OPN theorems**:
   - `imagQuad_exists_classGroup_orderOf_eq`
   - `imagQuad_exact_order_and_k_dvd_classNumber`
   - `opn_alpha_ge_five_k_dvd_classNumber_dA`
   - `opn_non_euler_mod4_eq1_dvd_classNumber`
-/

public section

namespace Strategy.Proofs

open NumberField QuadraticAlgebra Finset
open scoped nonZeroDivisors

/-! ### Section 1 — Core Definitions, Integral Closure, and Field-Isomorphism Invariance -/

/-- The imaginary quadratic field `ℚ(√(-d))` realized as `QuadraticAlgebra ℚ (-(d : ℚ)) 0`. -/
abbrev ImagQuadField (d : ℕ) := QuadraticAlgebra ℚ (-(d : ℚ)) 0

/-- For every `d > 0`, `-(d : ℚ)` is not a square in `ℚ`. -/
theorem not_isSquare_neg_natCast {d : ℕ} (hd : 0 < d) : ¬ IsSquare (-(d : ℚ)) := by
  rintro ⟨r, hr⟩
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  nlinarith [mul_self_nonneg r]

/-- Class number `h(-d)` of the imaginary quadratic field `ℚ(√(-d))`. -/
@[expose] noncomputable def imagQuadClassNumber (d : ℕ) (hd : 0 < d) : ℕ :=
  letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  NumberField.classNumber (ImagQuadField d)

theorem imagQuadClassNumber_pos {d : ℕ} (hd : 0 < d) : 0 < imagQuadClassNumber d hd := by
  dsimp only [imagQuadClassNumber]
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  exact NumberField.classNumber_pos (ImagQuadField d)

private lemma squarefree_neg_natCast_int {d : ℕ} (hsq : Squarefree d) :
    Squarefree (-(d : ℤ)) :=
  fun x hx ↦ (Int.squarefree_natCast.mpr hsq) x (dvd_neg.mp hx)

/-- Fundamental-discriminant criterion for `QuadraticAlgebra ℤ (-d) 0` when `d` is squarefree
and `d % 4 ∈ {1, 2}`. -/
theorem imagQuad_isFundamentalDiscr_mod4_ne3 {d : ℕ} (_hd : 0 < d) (hsq : Squarefree d)
    (hm : d % 4 = 1 ∨ d % 4 = 2) :
    Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-(d : ℤ)) 0) := by
  have hdiscr : QuadraticAlgebra.discr (-(d : ℤ)) 0 = 4 * (-(d : ℤ)) := by
    simp [QuadraticAlgebra.discr_def]
  rw [hdiscr, Int.isFundamentalDiscr_four_mul]
  refine ⟨squarefree_neg_natCast_int hsq, ?_⟩
  rcases hm with h1 | h2
  · right
    omega
  · left
    omega

/-- Fundamental-discriminant criterion for `QuadraticAlgebra ℤ (-c) 1` when `d` is squarefree,
`d % 4 = 3`, and `c = (d + 1) / 4`. -/
theorem imagQuad_isFundamentalDiscr_mod4_eq3 {d : ℕ} (_hd : 0 < d) (hsq : Squarefree d)
    (hm : d % 4 = 3) :
    Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-(((d + 1) / 4 : ℕ) : ℤ)) 1) := by
  set c : ℕ := (d + 1) / 4
  have hc4 : 4 * c = d + 1 := by omega
  have hdiscr : QuadraticAlgebra.discr (-(c : ℤ)) 1 = 4 * (-(c : ℤ)) + 1 := by
    rw [QuadraticAlgebra.discr_def]; ring
  have hdiscr_eq : 4 * (-(c : ℤ)) + 1 = -(d : ℤ) := by omega
  rw [hdiscr, Int.isFundamentalDiscr_four_mul_add_one, hdiscr_eq]
  exact squarefree_neg_natCast_int hsq

/-- Integral closure characterization for squarefree `d` with `d % 4 ∈ {1, 2}`. -/
theorem imagQuad_isIntegralClosure_mod4_ne3 {d : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    (hm : d % 4 = 1 ∨ d % 4 = 2) :
    IsIntegralClosure (QuadraticAlgebra ℤ (-(d : ℤ)) 0) ℤ
      (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) ((0 : ℤ) : ℚ)) :=
  QuadraticAlgebra.Int.isIntegralClosure_iff.mpr
    (imagQuad_isFundamentalDiscr_mod4_ne3 hd hsq hm)

/-- Integral closure characterization for squarefree `d` with `d % 4 = 3` and `c = (d + 1) / 4`. -/
theorem imagQuad_isIntegralClosure_mod4_eq3 {d : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    (hm : d % 4 = 3) :
    IsIntegralClosure (QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) ℤ
      (QuadraticAlgebra ℚ ((-(((d + 1) / 4 : ℕ) : ℤ) : ℤ) : ℚ) ((1 : ℤ) : ℚ)) :=
  QuadraticAlgebra.Int.isIntegralClosure_iff.mpr
    (imagQuad_isFundamentalDiscr_mod4_eq3 hd hsq hm)

/-- Explicit ring isomorphism `𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ (-d) 0` for squarefree
`d > 0` with `d % 4 ∈ {1, 2}`. -/
noncomputable def imagQuad_ringOfIntegersEquiv_mod4_ne3 {d : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    (hm : d % 4 = 1 ∨ d % 4 = 2) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ (-(d : ℤ)) 0 :=
  letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  have hdiscr_q : QuadraticAlgebra.discr (((-(d : ℤ) : ℤ) : ℚ)) ((0 : ℤ) : ℚ) =
      4 * (-(d : ℚ)) := by
    rw [QuadraticAlgebra.discr_def]; push_cast; ring
  letI : Fact (¬ IsSquare (QuadraticAlgebra.discr (((-(d : ℤ) : ℤ) : ℚ)) ((0 : ℤ) : ℚ))) :=
    ⟨by
      rw [hdiscr_q]
      rintro ⟨r, hr⟩
      have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
      nlinarith [mul_self_nonneg r]⟩
  let eK : QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) ((0 : ℤ) : ℚ) ≃ₐ[ℚ] ImagQuadField d :=
    QuadraticAlgebra.changeGeneratorEquiv (-(d : ℚ)) 0 1 0 (by simp) (by simp)
  let eO : QuadraticAlgebra ℤ (-(d : ℤ)) 0 ≃ₐ[ℤ]
      𝓞 (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) ((0 : ℤ) : ℚ)) :=
    QuadraticAlgebra.Int.algEquivIntegralClosure
      (imagQuad_isFundamentalDiscr_mod4_ne3 hd hsq hm)
  (eO.toRingEquiv.trans (RingOfIntegers.mapRingEquiv eK.toRingEquiv)).symm

/-- Explicit ring isomorphism `𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ (-((d + 1) / 4)) 1`
for squarefree `d > 0` with `d % 4 = 3`. -/
noncomputable def imagQuad_ringOfIntegersEquiv_mod4_eq3 {d : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    (hm : d % 4 = 3) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1 :=
  letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  let c : ℕ := (d + 1) / 4
  have hc4 : (4 : ℚ) * (c : ℚ) = (d : ℚ) + 1 := by
    have : 4 * c = d + 1 := by omega
    exact_mod_cast this
  have hdiscr_q : QuadraticAlgebra.discr (((-(c : ℤ) : ℤ) : ℚ)) ((1 : ℤ) : ℚ) = -(d : ℚ) := by
    rw [QuadraticAlgebra.discr_def]
    push_cast
    linarith
  letI : Fact (¬ IsSquare (QuadraticAlgebra.discr (((-(c : ℤ) : ℤ) : ℚ)) ((1 : ℤ) : ℚ))) :=
    ⟨by rw [hdiscr_q]; exact not_isSquare_neg_natCast hd⟩
  letI : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let eK₁ : QuadraticAlgebra ℚ (((-(c : ℤ) : ℤ) : ℚ)) ((1 : ℤ) : ℚ) ≃ₐ[ℚ]
      QuadraticAlgebra ℚ (QuadraticAlgebra.discr (((-(c : ℤ) : ℤ) : ℚ)) ((1 : ℤ) : ℚ)) 0 :=
    QuadraticAlgebra.algEquivDiscrZero (((-(c : ℤ) : ℤ) : ℚ)) ((1 : ℤ) : ℚ)
  let eK₂ : QuadraticAlgebra ℚ (QuadraticAlgebra.discr (((-(c : ℤ) : ℤ) : ℚ)) ((1 : ℤ) : ℚ)) 0 ≃ₐ[ℚ]
      ImagQuadField d :=
    QuadraticAlgebra.changeGeneratorEquiv (-(d : ℚ)) 0 1 0
      (by simpa [one_pow, mul_zero, sub_zero] using hdiscr_q) (by simp)
  let eO : QuadraticAlgebra ℤ (-(c : ℤ)) 1 ≃ₐ[ℤ]
      𝓞 (QuadraticAlgebra ℚ (((-(c : ℤ) : ℤ) : ℚ)) ((1 : ℤ) : ℚ)) :=
    QuadraticAlgebra.Int.algEquivIntegralClosure
      (imagQuad_isFundamentalDiscr_mod4_eq3 hd hsq hm)
  (eO.toRingEquiv.trans (RingOfIntegers.mapRingEquiv (eK₁.trans eK₂).toRingEquiv)).symm

/-- Isomorphic number fields have the same class number. -/
theorem classNumber_eq_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂) :
    NumberField.classNumber K₁ = NumberField.classNumber K₂ :=
  Fintype.card_congr (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e)).toEquiv

/-- Explicit `ℚ`-algebra isomorphism `ℚ(√(-(d₀ * f ^ 2))) ≃ₐ[ℚ] ℚ(√(-d₀))` for `0 < f`. -/
noncomputable def imagQuadField_mul_sq_algEquiv {d₀ f : ℕ} (hf : 0 < f) :
    ImagQuadField (d₀ * f ^ 2) ≃ₐ[ℚ] ImagQuadField d₀ :=
  QuadraticAlgebra.changeGeneratorEquiv (-(d₀ : ℚ)) 0
    (Units.mk0 (f : ℚ) (Nat.cast_ne_zero.mpr hf.ne')) 0
    (by
      simp only [Units.val_mk0, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Nat.cast_mul, Nat.cast_pow]
      ring)
    (by simp)

/-- Square-factor invariance of `imagQuadClassNumber`: `h(-(d₀ * f^2)) = h(-d₀)`. -/
theorem imagQuadClassNumber_mul_sq {d₀ f : ℕ} (hd₀ : 0 < d₀) (hf : 0 < f) :
    imagQuadClassNumber (d₀ * f ^ 2) (Nat.mul_pos hd₀ (pow_pos hf 2)) =
      imagQuadClassNumber d₀ hd₀ := by
  dsimp only [imagQuadClassNumber]
  let : Fact (¬ IsSquare (-((d₀ * f ^ 2 : ℕ) : ℚ))) :=
    ⟨not_isSquare_neg_natCast (Nat.mul_pos hd₀ (pow_pos hf 2))⟩
  let : Fact (¬ IsSquare (-(d₀ : ℚ))) := ⟨not_isSquare_neg_natCast hd₀⟩
  exact classNumber_eq_of_ringEquiv (imagQuadField_mul_sq_algEquiv (d₀ := d₀) hf).toRingEquiv

/-! ### Section 2 — Elementary Ideal `k`-th Power Identity (Zero Dedekind Factorization) -/

private lemma ideal_pow_mono_left {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (k : ℕ) :
    I ^ k ≤ J ^ k := by
  induction k with
  | zero => simp only [pow_zero, le_rfl]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

private lemma ideal_sup_pow_le_pow_sup {R : Type*} [CommRing R] (I K : Ideal R) (k : ℕ) :
    (I ⊔ K) ^ k ≤ I ^ k ⊔ K := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact le_sup_left
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc (I ⊔ K) ^ k * (I ⊔ K)
        ≤ (I ^ k ⊔ K) * (I ⊔ K) := Ideal.mul_mono ih le_rfl
      _ = (I ^ k * I ⊔ I ^ k * K) ⊔ (K * I ⊔ K * K) := by
          rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      _ ≤ I ^ k * I ⊔ K := by
          refine sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
            (sup_le (Ideal.mul_le_left.trans le_sup_right)
              (Ideal.mul_le_left.trans le_sup_right))

/-- In any commutative ring `R`, if `Odd Q`, `1 ≤ k`, `x * y = Q ^ k`, and `x + y = 2`, then
`(Ideal.span {Q, x}) ^ k = Ideal.span {x}`. -/
theorem ideal_pow_eq_span_of_coprime_sum_two {R : Type*} [CommRing R] {Q k : ℕ} {x y : R}
    (hQ_odd : Odd Q) (_hk : 1 ≤ k) (hxy : x * y = (Q : R) ^ k) (hsum : x + y = 2) :
    (Ideal.span {(Q : R), x}) ^ k = Ideal.span {x} := by
  set I : Ideal R := Ideal.span {(Q : R)}
  set Kx : Ideal R := Ideal.span {x}
  set Ky : Ideal R := Ideal.span {y}
  set J : Ideal R := Ideal.span {(Q : R), x}
  set J' : Ideal R := Ideal.span {(Q : R), y}
  have hJ_eq : J = I ⊔ Kx := by
    simp only [J, I, Kx, Ideal.span_insert]
  have hJ'_eq : J' = I ⊔ Ky := by
    simp only [J', I, Ky, Ideal.span_insert]
  have hIk : I ^ k = Ideal.span {(Q : R) ^ k} := Ideal.span_singleton_pow (Q : R) k
  have hIk_le_Jk : I ^ k ≤ J ^ k := by
    rw [hJ_eq]
    exact ideal_pow_mono_left le_sup_left k
  have hIk_le_Kx : I ^ k ≤ Kx := by
    rw [hIk, Ideal.span_singleton_le_iff_mem]
    dsimp only [Kx]
    rw [Ideal.mem_span_singleton]
    exact ⟨y, hxy.symm⟩
  -- Inclusion 1: `J ^ k ≤ Ideal.span {x}`.
  have hle : J ^ k ≤ Kx := by
    rw [hJ_eq]
    exact (ideal_sup_pow_le_pow_sup I Kx k).trans (sup_le hIk_le_Kx le_rfl)
  -- Coprimality: `J ⊔ J' = ⊤`, hence `J ^ k ⊔ J' ^ k = ⊤`.
  have hcop : IsCoprime J J' := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    rcases hQ_odd with ⟨t, rfl⟩
    have hQ_mem : ((2 * t + 1 : ℕ) : R) ∈ J ⊔ J' :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
    have hx_mem : x ∈ J ⊔ J' :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hy_mem : y ∈ J ⊔ J' :=
      Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have h2_mem : (2 : R) ∈ J ⊔ J' := hsum ▸ Submodule.add_mem _ hx_mem hy_mem
    have h2t_mem : (2 : R) * (t : R) ∈ J ⊔ J' := Ideal.mul_mem_right (t : R) _ h2_mem
    have h1_eq : (1 : R) = ((2 * t + 1 : ℕ) : R) - (2 : R) * (t : R) := by
      push_cast; ring
    rw [h1_eq]
    exact Submodule.sub_mem _ hQ_mem h2t_mem
  have hcop_pow : J ^ k ⊔ J' ^ k = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (hcop.pow (m := k) (n := k))
  -- Inclusion 2: `Ideal.span {x} ≤ J ^ k`.
  have hKxJ'_le : Kx * J' ^ k ≤ J ^ k := by
    have h1 : J' ^ k ≤ I ^ k ⊔ Ky := by
      rw [hJ'_eq]
      exact ideal_sup_pow_le_pow_sup I Ky k
    calc Kx * J' ^ k
        ≤ Kx * (I ^ k ⊔ Ky) := Ideal.mul_mono le_rfl h1
      _ = Kx * I ^ k ⊔ Kx * Ky := Ideal.mul_sup _ _ _
      _ ≤ J ^ k := by
          refine sup_le (Ideal.mul_le_right.trans hIk_le_Jk) ?_
          have hmul : Kx * Ky = Ideal.span {x * y} := Ideal.span_singleton_mul_span_singleton x y
          rw [hmul, hxy, ← hIk]
          exact hIk_le_Jk
  have hge : Kx ≤ J ^ k := by
    calc Kx = Kx * ⊤ := (Ideal.mul_top Kx).symm
      _ = Kx * (J ^ k ⊔ J' ^ k) := by rw [hcop_pow]
      _ = Kx * J ^ k ⊔ Kx * J' ^ k := Ideal.mul_sup _ _ _
      _ ≤ J ^ k := sup_le Ideal.mul_le_right hKxJ'_le
  exact le_antisymm hle hge

/-! ### Section 3 — Unit Absorption in Imaginary Quadratic Orders -/

private lemma quadAlg_norm_nonneg_mod4_ne3 {d : ℕ} (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) :
    0 ≤ QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hd : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma quadAlg_norm_nonneg_mod4_eq3 {c : ℕ} (hc : 0 < c)
    (z : QuadraticAlgebra ℤ (-(c : ℤ)) 1) :
    0 ≤ QuadraticAlgebra.norm z := by
  have h4 := QuadraticAlgebra.four_mul_norm_eq z
  rw [QuadraticAlgebra.discr_def, QuadraticAlgebra.trace_def] at h4
  have hc1 : (1 : ℤ) ≤ (c : ℤ) := by omega
  nlinarith [sq_nonneg (2 * z.re + 1 * z.im), sq_nonneg z.im]

/-- Unit absorption in `QuadraticAlgebra ℤ (-d) 0` for all `d > 0` and odd `m`:
if `γ₀ ^ m * u = ⟨1, w⟩` for a unit `u`, then `∃ γ, γ ^ m = ⟨1, w⟩`. -/
theorem quadAlg_units_absorb_odd_pow_mod4_ne3 {d m : ℕ} {w : ℤ}
    {γ₀ : QuadraticAlgebra ℤ (-(d : ℤ)) 0}
    {u : (QuadraticAlgebra ℤ (-(d : ℤ)) 0)ˣ}
    (hd : 0 < d) (hm_odd : Odd m)
    (hγu : γ₀ ^ m * (u : QuadraticAlgebra ℤ (-(d : ℤ)) 0) = ⟨1, w⟩) :
    ∃ γ : QuadraticAlgebra ℤ (-(d : ℤ)) 0, γ ^ m = ⟨1, w⟩ := by
  by_cases hd1 : d = 1
  · subst hd1
    have hu_norm1 : QuadraticAlgebra.norm (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0) = 1 := by
      have hu_unit := (QuadraticAlgebra.isUnit_iff_norm_isUnit).mp u.isUnit
      have hnn := quadAlg_norm_nonneg_mod4_ne3 (d := 1) (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0)
      rcases Int.isUnit_iff.mp hu_unit with h1 | hneg1
      · exact h1
      · omega
    rw [QuadraticAlgebra.norm_def] at hu_norm1
    have hu4 : (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0) ^ 4 = 1 := by
      have hsq : (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0).re ^ 2 +
          (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0).im ^ 2 = 1 := by
        simpa [sq] using hu_norm1
      set r := (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0).re
      set s := (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0).im
      have hr : r = 0 ∨ r = 1 ∨ r = -1 := by
        have : -1 ≤ r ∧ r ≤ 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
        omega
      have hs : s = 0 ∨ s = 1 ∨ s = -1 := by
        have : -1 ≤ s ∧ s ≤ 1 := ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩
        omega
      have hcases : (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0) = ⟨1, 0⟩ ∨
          (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0) = ⟨-1, 0⟩ ∨
          (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0) = ⟨0, 1⟩ ∨
          (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0) = ⟨0, -1⟩ := by
        rcases hr with hr0 | hr1 | hrn <;> rcases hs with hs0 | hs1 | hsn <;>
          first
          | (exfalso; nlinarith)
          | (left; exact QuadraticAlgebra.ext hr1 hs0)
          | (right; left; exact QuadraticAlgebra.ext hrn hs0)
          | (right; right; left; exact QuadraticAlgebra.ext hr0 hs1)
          | (right; right; right; exact QuadraticAlgebra.ext hr0 hsn)
      rcases hcases with hu | hu | hu | hu <;> rw [hu] <;>
        · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq, sq]
          ext <;> simp
    refine ⟨γ₀ * (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 0) ^ m, ?_⟩
    rw [mul_pow, ← pow_mul, ← hγu]
    congr 1
    rcases hm_odd with ⟨t, rfl⟩
    have hexp : (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 := by ring
    rw [hexp, pow_add, pow_mul, hu4, one_pow, one_mul, pow_one]
  · have hdiscr : QuadraticAlgebra.discr (-(d : ℤ)) 0 < -4 := by
      rw [QuadraticAlgebra.discr_def]
      omega
    have hu_pm1 := (QuadraticAlgebra.Int.isUnit_iff_eq_one_or_neg_one hdiscr).mp u.isUnit
    rcases hu_pm1 with h1 | hneg1
    · exact ⟨γ₀, by rw [← hγu, h1, mul_one]⟩
    · exact ⟨-γ₀, by rw [Odd.neg_pow hm_odd, ← hγu, hneg1, mul_neg_one]⟩

/-- Unit absorption in `QuadraticAlgebra ℤ (-c) 1` for all `c > 0`, odd `Q`, and odd `m ≥ 3`:
if `norm ⟨1 - w, 2 * w⟩ = Q ^ m` and `γ₀ ^ m * u = ⟨1 - w, 2 * w⟩`, then
`∃ γ, γ ^ m = ⟨1 - w, 2 * w⟩`. -/
theorem quadAlg_units_absorb_odd_pow_mod4_eq3 {c Q m : ℕ} {w : ℤ}
    {γ₀ : QuadraticAlgebra ℤ (-(c : ℤ)) 1}
    {u : (QuadraticAlgebra ℤ (-(c : ℤ)) 1)ˣ}
    (hc : 0 < c) (hQ_odd : Odd Q) (hm_odd : Odd m) (_hm3 : 3 ≤ m)
    (hnorm_x : QuadraticAlgebra.norm (⟨1 - w, 2 * w⟩ : QuadraticAlgebra ℤ (-(c : ℤ)) 1) =
      (Q : ℤ) ^ m)
    (hγu : γ₀ ^ m * (u : QuadraticAlgebra ℤ (-(c : ℤ)) 1) = ⟨1 - w, 2 * w⟩) :
    ∃ γ : QuadraticAlgebra ℤ (-(c : ℤ)) 1, γ ^ m = ⟨1 - w, 2 * w⟩ := by
  by_cases hc1 : c = 1
  · subst hc1
    set uval : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 1 := (u : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 1)
    have hu_norm1 : QuadraticAlgebra.norm uval = 1 := by
      have hu_unit := (QuadraticAlgebra.isUnit_iff_norm_isUnit).mp u.isUnit
      have hnn := quadAlg_norm_nonneg_mod4_eq3 (c := 1) Nat.one_pos uval
      rcases Int.isUnit_iff.mp hu_unit with h1 | hneg1
      · exact h1
      · linarith
    have hu4 : (2 * uval.re + uval.im) ^ 2 + 3 * uval.im ^ 2 = 4 := by
      have h := QuadraticAlgebra.four_mul_norm_eq uval
      rw [hu_norm1, QuadraticAlgebra.discr_def, QuadraticAlgebra.trace_def] at h
      simp only [Nat.cast_one] at h
      linarith
    have hu_six : uval = ⟨1, 0⟩ ∨ uval = ⟨-1, 0⟩ ∨ uval = ⟨0, 1⟩ ∨
        uval = ⟨0, -1⟩ ∨ uval = ⟨-1, 1⟩ ∨ uval = ⟨1, -1⟩ := by
      have him_bound : uval.im = -1 ∨ uval.im = 0 ∨ uval.im = 1 := by
        have : -1 ≤ uval.im ∧ uval.im ≤ 1 :=
          ⟨by nlinarith [sq_nonneg (2 * uval.re + uval.im)],
           by nlinarith [sq_nonneg (2 * uval.re + uval.im)]⟩
        omega
      rcases him_bound with him | him | him
      · have hre : uval.re = 0 ∨ uval.re = 1 := by
          rw [him] at hu4
          have : 0 ≤ uval.re ∧ uval.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          omega
        rcases hre with hr | hr
        · right; right; right; left; exact QuadraticAlgebra.ext hr him
        · right; right; right; right; right; exact QuadraticAlgebra.ext hr him
      · have hre : uval.re = 1 ∨ uval.re = -1 := by
          rw [him] at hu4
          have : -1 ≤ uval.re ∧ uval.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          have hne0 : uval.re ≠ 0 := by intro h0; rw [h0] at hu4; norm_num at hu4
          omega
        rcases hre with hr | hr
        · left; exact QuadraticAlgebra.ext hr him
        · right; left; exact QuadraticAlgebra.ext hr him
      · have hre : uval.re = 0 ∨ uval.re = -1 := by
          rw [him] at hu4
          have : -1 ≤ uval.re ∧ uval.re ≤ 0 := ⟨by nlinarith, by nlinarith⟩
          omega
        rcases hre with hr | hr
        · right; right; left; exact QuadraticAlgebra.ext hr him
        · right; right; right; right; left; exact QuadraticAlgebra.ext hr him
    by_cases h3m : 3 ∣ m
    · -- `3 ∣ m`: `O_K / 2 O_K` parity forces `u = ±1` since `x.im = 2 * w` is even.
      rcases h3m with ⟨t, rfl⟩
      set β : QuadraticAlgebra ℤ (-(1 : ℕ) : ℤ) 1 := γ₀ ^ t
      have hβ3u : β ^ 3 * uval = ⟨1 - w, 2 * w⟩ := by
        dsimp only [β, uval]
        rw [← pow_mul, mul_comm t 3]
        exact hγu
      have hβ_norm_odd : QuadraticAlgebra.norm β % 2 = 1 := by
        have hN : QuadraticAlgebra.norm β ^ 3 = (Q : ℤ) ^ (3 * t) := by
          have h1 := congrArg QuadraticAlgebra.norm hβ3u
          rw [map_mul, map_pow, hu_norm1, mul_one, hnorm_x] at h1
          exact h1
        have hQ_odd_Z : (Q : ℤ) % 2 = 1 := by
          rcases hQ_odd with ⟨s, rfl⟩
          omega
        by_contra hne1
        have h2dvd : (2 : ℤ) ∣ QuadraticAlgebra.norm β := by omega
        have h2pow : (2 : ℤ) ∣ (Q : ℤ) ^ (3 * t) := hN ▸ dvd_pow h2dvd (by decide)
        have h2nat : 2 ∣ Q ^ (3 * t) := Int.natCast_dvd_natCast.mp h2pow
        have h2Q : 2 ∣ Q := Nat.prime_two.dvd_of_dvd_pow h2nat
        omega
      have hβ3_re : (β ^ 3).re = β.re ^ 3 - 3 * β.re * β.im ^ 2 - β.im ^ 3 := by
        rw [show β ^ 3 = β * β * β by ring]
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Nat.cast_one]
        ring
      have hβ3_im : (β ^ 3).im = 3 * β.re * β.im * (β.re + β.im) := by
        rw [show β ^ 3 = β * β * β by ring]
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Nat.cast_one]
        ring
      have hβ3_im_even : (β ^ 3).im % 2 = 0 := by
        rw [hβ3_im]
        have hpar : (β.re * β.im * (β.re + β.im)) % 2 = 0 := by
          have h1 : β.re % 2 = 0 ∨ β.re % 2 = 1 := by omega
          have h2 : β.im % 2 = 0 ∨ β.im % 2 = 1 := by omega
          rcases h1 with hr | hr <;> rcases h2 with hi | hi <;>
            simp [Int.mul_emod, Int.add_emod, hr, hi]
        rw [show 3 * β.re * β.im * (β.re + β.im) = 3 * (β.re * β.im * (β.re + β.im)) by ring,
          Int.mul_emod, hpar]
        norm_num
      have hβ3_re_odd : (β ^ 3).re % 2 = 1 := by
        have hnorm_eq : QuadraticAlgebra.norm β = β.re ^ 2 + β.re * β.im + β.im ^ 2 := by
          rw [QuadraticAlgebra.norm_def]
          simp only [Nat.cast_one]
          ring
        rw [hnorm_eq] at hβ_norm_odd
        rw [hβ3_re]
        have h1 : β.re % 2 = 0 ∨ β.re % 2 = 1 := by omega
        have h2 : β.im % 2 = 0 ∨ β.im % 2 = 1 := by omega
        rcases h1 with hr | hr <;> rcases h2 with hi | hi
        · exfalso
          have : (β.re ^ 2 + β.re * β.im + β.im ^ 2) % 2 = 0 := by
            simp [Int.add_emod, Int.mul_emod, sq, hr, hi]
          omega
        · simp [Int.sub_emod, Int.mul_emod, pow_succ, hr, hi]
        · simp [Int.sub_emod, Int.mul_emod, pow_succ, hr, hi]
        · simp [Int.sub_emod, Int.mul_emod, pow_succ, hr, hi]
      have hu_pm1 : uval = ⟨1, 0⟩ ∨ uval = ⟨-1, 0⟩ := by
        rcases hu_six with hu | hu | hu | hu | hu | hu
        · exact Or.inl hu
        · exact Or.inr hu
        · exfalso
          have him := congrArg QuadraticAlgebra.im hβ3u
          rw [hu] at him
          simp only [QuadraticAlgebra.im_mul] at him
          omega
        · exfalso
          have him := congrArg QuadraticAlgebra.im hβ3u
          rw [hu] at him
          simp only [QuadraticAlgebra.im_mul] at him
          omega
        · exfalso
          have him := congrArg QuadraticAlgebra.im hβ3u
          rw [hu] at him
          simp only [QuadraticAlgebra.im_mul] at him
          omega
        · exfalso
          have him := congrArg QuadraticAlgebra.im hβ3u
          rw [hu] at him
          simp only [QuadraticAlgebra.im_mul] at him
          omega
      rcases hu_pm1 with hu1 | huneg1
      · refine ⟨γ₀, ?_⟩
        have h1 : uval = 1 := hu1
        rw [← hγu, h1, mul_one]
      · refine ⟨-γ₀, ?_⟩
        have h1 : uval = -1 := huneg1
        rw [Odd.neg_pow hm_odd, ← hγu, h1, mul_neg_one]
    · -- `¬ (3 ∣ m)` and `Odd m`: `u ^ 6 = 1` and `6 ∣ (m ^ 2 - 1)`, so `(γ₀ * u ^ m) ^ m = x`.
      have hu6 : uval ^ 6 = 1 := by
        rcases hu_six with hu | hu | hu | hu | hu | hu <;> rw [hu] <;>
          · rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, show (3 : ℕ) = 2 + 1 by decide,
              pow_succ, sq, sq]
            ext <;> simp
      refine ⟨γ₀ * uval ^ m, ?_⟩
      rw [mul_pow, ← pow_mul, ← hγu]
      congr 1
      have hm_mod6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
        omega
      have h6dvd : 6 ∣ (m * m - 1) := by
        rcases hm_mod6 with h1 | h5
        · have : (m * m) % 6 = 1 := by
            rw [Nat.mul_mod, h1]
          omega
        · have : (m * m) % 6 = 1 := by
            rw [Nat.mul_mod, h5]
          omega
      rcases h6dvd with ⟨q, hq⟩
      have hexp : m * m = 6 * q + 1 := by
        have hm1 : 1 ≤ m * m := by
          rcases hm_odd with ⟨s, rfl⟩
          nlinarith
        omega
      rw [hexp, pow_add, pow_mul, hu6, one_pow, one_mul, pow_one]
  · have hdiscr : QuadraticAlgebra.discr (-(c : ℤ)) 1 < -4 := by
      rw [QuadraticAlgebra.discr_def]
      omega
    have hu_pm1 := (QuadraticAlgebra.Int.isUnit_iff_eq_one_or_neg_one hdiscr).mp u.isUnit
    rcases hu_pm1 with h1 | hneg1
    · exact ⟨γ₀, by rw [← hγu, h1, mul_one]⟩
    · exact ⟨-γ₀, by rw [Odd.neg_pow hm_odd, ← hγu, hneg1, mul_neg_one]⟩

/-! ### Section 4 — 2-Adic Binomial Valuation Domination & 6-Line Lucas Impossibility -/

private lemma binomial_even_shift_identity_iq {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (hrm : r ≤ m) :
    r * (2 * r - 1) * Nat.choose (2 * m + 1) (2 * r) =
      Nat.choose (2 * m + 1) 2 * Nat.choose (2 * m - 1) (2 * r - 2) := by
  set D : ℕ := 2 * (2 * r - 2).factorial * (2 * m + 1 - 2 * r).factorial
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hfac_2r : (2 * r).factorial = 2 * r * (2 * r - 1) * (2 * r - 2).factorial := by
    have h1 : 2 * r = (2 * r - 2) + 2 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : 2 * r - 2 + 1 + 1 = 2 * r := by omega
    have h3 : 2 * r - 2 + 1 = 2 * r - 1 := by omega
    rw [h2, h3]
    ring
  have hL : r * (2 * r - 1) * Nat.choose (2 * m + 1) (2 * r) * D = (2 * m + 1).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 2 * m + 1 by omega)
    dsimp only [D]
    calc r * (2 * r - 1) * Nat.choose (2 * m + 1) (2 * r) *
            (2 * (2 * r - 2).factorial * (2 * m + 1 - 2 * r).factorial)
        = Nat.choose (2 * m + 1) (2 * r) *
            (2 * r * (2 * r - 1) * (2 * r - 2).factorial) * (2 * m + 1 - 2 * r).factorial := by
          ring
      _ = Nat.choose (2 * m + 1) (2 * r) * (2 * r).factorial * (2 * m + 1 - 2 * r).factorial := by
          rw [← hfac_2r]
      _ = (2 * m + 1).factorial := hc
  have hR : Nat.choose (2 * m + 1) 2 * Nat.choose (2 * m - 1) (2 * r - 2) * D =
      (2 * m + 1).factorial := by
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show 2 * r - 2 ≤ 2 * m - 1 by omega)
    have hsub1 : 2 * m - 1 - (2 * r - 2) = 2 * m + 1 - 2 * r := by omega
    rw [hsub1] at hc1
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ 2 * m + 1 by omega)
    have hsub2 : 2 * m + 1 - 2 = 2 * m - 1 := by omega
    have hfac2 : Nat.factorial 2 = 2 := by decide
    rw [hsub2, hfac2] at hc2
    dsimp only [D]
    calc Nat.choose (2 * m + 1) 2 * Nat.choose (2 * m - 1) (2 * r - 2) *
            (2 * (2 * r - 2).factorial * (2 * m + 1 - 2 * r).factorial)
        = Nat.choose (2 * m + 1) 2 * 2 *
            (Nat.choose (2 * m - 1) (2 * r - 2) * (2 * r - 2).factorial *
              (2 * m + 1 - 2 * r).factorial) := by ring
      _ = Nat.choose (2 * m + 1) 2 * 2 * (2 * m - 1).factorial := by rw [hc1]
      _ = (2 * m + 1).factorial := hc2
  exact Nat.mul_right_cancel hD_pos (hL.trans hR.symm)

private lemma lt_two_pow_two_mul_pred_iq {r : ℕ} (hr : 2 ≤ r) : r < 2 ^ (2 * (r - 1)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr2 : r < 2
    · have : r = 1 := by omega
      subst this
      norm_num
    · have hr_ge2 : 2 ≤ r := by omega
      have hprev := ih hr_ge2
      have hexp : 2 * (r + 1 - 1) = 2 * (r - 1) + 2 := by omega
      rw [hexp, pow_add]
      have h4 : 2 ^ 2 = 4 := by decide
      rw [h4]
      omega

private lemma two_adic_lt_two_mul_pred_iq {r : ℕ} (hr : 2 ≤ r) :
    r.factorization 2 + 1 ≤ 2 * (r - 1) := by
  have hdvd : 2 ^ r.factorization 2 ∣ r := Nat.ordProj_dvd r 2
  have hle : 2 ^ r.factorization 2 ≤ r := Nat.le_of_dvd (by omega) hdvd
  have hlt : 2 ^ r.factorization 2 < 2 ^ (2 * (r - 1)) :=
    lt_of_le_of_lt hle (lt_two_pow_two_mul_pred_iq hr)
  have hv_lt : r.factorization 2 < 2 * (r - 1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

private lemma odd_binom_alt_sum_ne_one_and_neg_one_iq {m : ℕ} (hm : 1 ≤ m) {X : ℤ}
    (hX0 : X ≠ 0) (hX4 : (4 : ℤ) ∣ X) :
    let S : ℤ :=
      ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j) : ℤ) * X ^ j
    S ≠ 1 ∧ S ≠ -1 := by
  dsimp only
  set S : ℤ :=
    ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j) : ℤ) * X ^ j
  have hsplit1 :
      S = (∑ j ∈ Finset.range m,
        (-1 : ℤ) ^ (j + 1) * (Nat.choose (2 * m + 1) (2 * (j + 1)) : ℤ) * X ^ (j + 1)) + 1 := by
    dsimp only [S]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  constructor
  · intro hS1
    have hsum0 :
        ∑ j ∈ Finset.range m,
          (-1 : ℤ) ^ (j + 1) * (Nat.choose (2 * m + 1) (2 * (j + 1)) : ℤ) * X ^ (j + 1) = 0 := by
      omega
    have hm_eq : m = (m - 1) + 1 := by omega
    conv at hsum0 =>
      lhs
      arg 1
      rw [hm_eq]
    rw [Finset.sum_range_succ'] at hsum0
    simp only [zero_add, pow_one, mul_one, neg_one_mul] at hsum0
    set T₁ : ℤ := (Nat.choose (2 * m + 1) 2 : ℤ) * X
    have hT₁_eq :
        T₁ = ∑ j ∈ Finset.range (m - 1),
          (-1 : ℤ) ^ (j + 2) * (Nat.choose (2 * m + 1) (2 * (j + 2)) : ℤ) * X ^ (j + 2) := by
      dsimp only [T₁]
      have hreidx :
          ∑ x ∈ Finset.range (m - 1),
              (-1 : ℤ) ^ (x + 1 + 1) * (Nat.choose (2 * m + 1) (2 * (x + 1 + 1)) : ℤ) *
                X ^ (x + 1 + 1) =
            ∑ j ∈ Finset.range (m - 1),
              (-1 : ℤ) ^ (j + 2) * (Nat.choose (2 * m + 1) (2 * (j + 2)) : ℤ) * X ^ (j + 2) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      linarith
    have hchoose2_pos : 0 < Nat.choose (2 * m + 1) 2 := Nat.choose_pos (by omega)
    have hXabs_pos : 0 < X.natAbs := Int.natAbs_pos.mpr hX0
    have hT₁abs_eq : T₁.natAbs = Nat.choose (2 * m + 1) 2 * X.natAbs := by
      dsimp only [T₁]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hT₁abs_ne : T₁.natAbs ≠ 0 := by
      rw [hT₁abs_eq]
      exact (Nat.mul_pos hchoose2_pos hXabs_pos).ne'
    set v : ℕ := T₁.natAbs.factorization 2
    have h2sq_dvd_X : 2 ^ 2 ∣ X.natAbs := by
      have h4_nat : (4 : ℕ) ∣ X.natAbs := Int.natCast_dvd.mp hX4
      simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using h4_nat
    have hvX_ge2 : 2 ≤ X.natAbs.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hXabs_pos.ne').mp h2sq_dvd_X
    have hdvd_term : ∀ j ∈ Finset.range (m - 1),
        ((2 ^ (v + 1) : ℕ) : ℤ) ∣
          (-1 : ℤ) ^ (j + 2) * (Nat.choose (2 * m + 1) (2 * (j + 2)) : ℤ) * X ^ (j + 2) := by
      intro j hj
      have hj_lt : j < m - 1 := Finset.mem_range.mp hj
      set r : ℕ := j + 2
      have hr2 : 2 ≤ r := by omega
      have hrm : r ≤ m := by omega
      set Tr : ℕ := Nat.choose (2 * m + 1) (2 * r) * X.natAbs ^ r
      have hTr_pos : 0 < Tr :=
        Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos hXabs_pos r)
      have hid := binomial_even_shift_identity_iq hm hr2 hrm
      have hmul_id : r * (2 * r - 1) * Tr =
          T₁.natAbs * Nat.choose (2 * m - 1) (2 * r - 2) * X.natAbs ^ (r - 1) := by
        have hXr : X.natAbs ^ r = X.natAbs * X.natAbs ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        dsimp only [Tr]
        rw [hT₁abs_eq, hXr]
        calc r * (2 * r - 1) * (Nat.choose (2 * m + 1) (2 * r) * (X.natAbs * X.natAbs ^ (r - 1)))
            = (r * (2 * r - 1) * Nat.choose (2 * m + 1) (2 * r)) *
                (X.natAbs * X.natAbs ^ (r - 1)) := by ring
          _ = (Nat.choose (2 * m + 1) 2 * Nat.choose (2 * m - 1) (2 * r - 2)) *
                (X.natAbs * X.natAbs ^ (r - 1)) := by rw [hid]
          _ = Nat.choose (2 * m + 1) 2 * X.natAbs * Nat.choose (2 * m - 1) (2 * r - 2) *
                X.natAbs ^ (r - 1) := by ring
      have hc_small_pos : 0 < Nat.choose (2 * m - 1) (2 * r - 2) := Nat.choose_pos (by omega)
      have hL_val : (r * (2 * r - 1) * Tr).factorization 2 =
          r.factorization 2 + (2 * r - 1).factorization 2 + Tr.factorization 2 := by
        rw [Nat.factorization_mul (Nat.mul_pos (by omega) (by omega)).ne' hTr_pos.ne',
          Nat.factorization_mul (by omega) (by omega)]
        simp only [FunLike.coe_add, Pi.add_apply]
      have hR_val :
          (T₁.natAbs * Nat.choose (2 * m - 1) (2 * r - 2) * X.natAbs ^ (r - 1)).factorization 2 =
          v + (Nat.choose (2 * m - 1) (2 * r - 2)).factorization 2 +
            (r - 1) * X.natAbs.factorization 2 := by
        rw [Nat.factorization_mul (Nat.mul_pos (Nat.pos_of_ne_zero hT₁abs_ne) hc_small_pos).ne'
            (pow_pos hXabs_pos (r - 1)).ne',
          Nat.factorization_mul hT₁abs_ne hc_small_pos.ne', Nat.factorization_pow]
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, v]
      have hodd_val : (2 * r - 1).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h2
        omega
      have hv_eq : r.factorization 2 + (2 * r - 1).factorization 2 + Tr.factorization 2 =
          v + (Nat.choose (2 * m - 1) (2 * r - 2)).factorization 2 +
            (r - 1) * X.natAbs.factorization 2 := by
        rw [← hL_val, ← hR_val, hmul_id]
      have hr_bound := two_adic_lt_two_mul_pred_iq hr2
      have hTr_val : v + 1 ≤ Tr.factorization 2 := by
        rw [hodd_val] at hv_eq
        nlinarith
      have h2_dvd_Tr : 2 ^ (v + 1) ∣ Tr :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hTr_pos.ne').mpr hTr_val
      have habs_eq :
          ((-1 : ℤ) ^ r * (Nat.choose (2 * m + 1) (2 * r) : ℤ) * X ^ r).natAbs = Tr := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
          one_pow, one_mul, Int.natAbs_natCast, Int.natAbs_pow]
      exact Int.natCast_dvd.mpr (habs_eq ▸ h2_dvd_Tr)
    have h2_dvd_T₁ : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ T₁ := by
      rw [hT₁_eq]
      exact Finset.dvd_sum hdvd_term
    have h2_dvd_T₁abs : 2 ^ (v + 1) ∣ T₁.natAbs := Int.natCast_dvd.mp h2_dvd_T₁
    have hv_le : v + 1 ≤ T₁.natAbs.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hT₁abs_ne).mp h2_dvd_T₁abs
    omega
  · intro hSneg1
    have hdvd4 : (4 : ℤ) ∣
        ∑ j ∈ Finset.range m,
          (-1 : ℤ) ^ (j + 1) * (Nat.choose (2 * m + 1) (2 * (j + 1)) : ℤ) * X ^ (j + 1) := by
      refine Finset.dvd_sum fun j _ ↦ ?_
      rw [show X ^ (j + 1) = X * X ^ j by rw [pow_succ']]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hX4 _) _
    have h4_neg2 : (4 : ℤ) ∣ -2 := by
      have hsub :
          ∑ j ∈ Finset.range m,
            (-1 : ℤ) ^ (j + 1) * (Nat.choose (2 * m + 1) (2 * (j + 1)) : ℤ) * X ^ (j + 1) =
          -2 := by omega
      rwa [hsub] at hdvd4
    omega

private lemma quadAlg_sum_re_iq {a b : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → QuadraticAlgebra ℤ a b) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, QuadraticAlgebra.re_add, ih]

private lemma sum_range_two_mul_int_iq (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

private lemma quadAlg_omega_pow_zero_b_iq {d : ℤ} (k : ℕ) :
    ((ω : QuadraticAlgebra ℤ (-d) 0) ^ (2 * k) = ⟨(-d) ^ k, 0⟩) ∧
    ((ω : QuadraticAlgebra ℤ (-d) 0) ^ (2 * k + 1) = ⟨0, (-d) ^ k⟩) := by
  induction k with
  | zero =>
    constructor <;> ext <;> simp
  | succ k ih =>
    have h2 : (ω : QuadraticAlgebra ℤ (-d) 0) ^ (2 * (k + 1)) = ⟨(-d) ^ (k + 1), 0⟩ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ih.2]
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
          pow_succ]
        ring
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
        ring
    have h21 : (ω : QuadraticAlgebra ℤ (-d) 0) ^ (2 * (k + 1) + 1) = ⟨0, (-d) ^ (k + 1)⟩ := by
      rw [pow_succ, h2]
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
        ring
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
        ring
    exact ⟨h2, h21⟩

private lemma quadAlg_pow_re_odd_iq {d : ℤ} (a b : ℤ) (m : ℕ) :
    ((⟨a, b⟩ : QuadraticAlgebra ℤ (-d) 0) ^ (2 * m + 1)).re =
      a * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j) : ℤ) * (a ^ 2) ^ (m - j) *
          (d * b ^ 2) ^ j := by
  have hdecomp : (⟨a, b⟩ : QuadraticAlgebra ℤ (-d) 0) =
      (b : QuadraticAlgebra ℤ (-d) 0) * ω + (a : QuadraticAlgebra ℤ (-d) 0) := by
    ext <;> simp
  rw [hdecomp, add_pow, quadAlg_sum_re_iq, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    sum_range_two_mul_int_iq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hodd_term :
      (((b : QuadraticAlgebra ℤ (-d) 0) * ω) ^ (2 * j + 1) *
        (a : QuadraticAlgebra ℤ (-d) 0) ^ (2 * m + 1 - (2 * j + 1)) *
        (Nat.choose (2 * m + 1) (2 * j + 1) : QuadraticAlgebra ℤ (-d) 0)).re = 0 := by
    rw [mul_pow, (quadAlg_omega_pow_zero_b_iq (d := d) j).2, ← Int.cast_pow, ← Int.cast_pow,
      show (Nat.choose (2 * m + 1) (2 * j + 1) : QuadraticAlgebra ℤ (-d) 0) =
        (((Nat.choose (2 * m + 1) (2 * j + 1) : ℕ) : ℤ) : QuadraticAlgebra ℤ (-d) 0) by
          push_cast; rfl]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast]
    ring
  have heven_term :
      (((b : QuadraticAlgebra ℤ (-d) 0) * ω) ^ (2 * j) *
        (a : QuadraticAlgebra ℤ (-d) 0) ^ (2 * m + 1 - 2 * j) *
        (Nat.choose (2 * m + 1) (2 * j) : QuadraticAlgebra ℤ (-d) 0)).re =
      a * ((-1 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j) : ℤ) * (a ^ 2) ^ (m - j) *
        (d * b ^ 2) ^ j) := by
    rw [mul_pow, (quadAlg_omega_pow_zero_b_iq (d := d) j).1, ← Int.cast_pow, ← Int.cast_pow,
      show (Nat.choose (2 * m + 1) (2 * j) : QuadraticAlgebra ℤ (-d) 0) =
        (((Nat.choose (2 * m + 1) (2 * j) : ℕ) : ℤ) : QuadraticAlgebra ℤ (-d) 0) by
          push_cast; rfl]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, Int.cast_id, mul_zero, add_zero]
    have ha_pow : a ^ (2 * m + 1 - 2 * j) = a * (a ^ 2) ^ (m - j) := by
      rw [show 2 * m + 1 - 2 * j = 2 * (m - j) + 1 by omega, pow_succ', pow_mul]
    have hb_pow : b ^ (2 * j) * (-d) ^ j = (-1 : ℤ) ^ j * (d * b ^ 2) ^ j := by
      rw [pow_mul, mul_pow, show (-d : ℤ) = (-1 : ℤ) * d by ring, mul_pow]
      ring
    rw [ha_pow]
    calc _ = (b ^ (2 * j) * (-d) ^ j) * (a * (a ^ 2) ^ (m - j)) *
            (Nat.choose (2 * m + 1) (2 * j) : ℤ) := by ring
      _ = ((-1 : ℤ) ^ j * (d * b ^ 2) ^ j) * (a * (a ^ 2) ^ (m - j)) *
            (Nat.choose (2 * m + 1) (2 * j) : ℤ) := by rw [hb_pow]
      _ = a * ((-1 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j) : ℤ) * (a ^ 2) ^ (m - j) *
            (d * b ^ 2) ^ j) := by ring
  rw [hodd_term, add_zero, heven_term]

/-- Universal impossibility in `QuadraticAlgebra ℤ (-d) 0` (2-adic binomial domination):
for any `d > 0`, `5 ≤ Q`, `Q % 4 = 1`, odd `m ≥ 3`, there is no `γ` with `norm γ = Q` and
`γ ^ m = ⟨1, w⟩`. -/
theorem quadAlg_odd_pow_eq_one_im_impossible_mod4_ne3 {d Q m : ℕ} {w : ℤ}
    {γ : QuadraticAlgebra ℤ (-(d : ℤ)) 0}
    (_hd : 0 < d) (hQ5 : 5 ≤ Q) (hQ4 : Q % 4 = 1) (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hnorm : QuadraticAlgebra.norm γ = (Q : ℤ)) (hpow : γ ^ m = ⟨1, w⟩) : False := by
  rcases hm_odd with ⟨s, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have hre_eq :
      γ.re * ∑ j ∈ Finset.range (s + 1),
        (-1 : ℤ) ^ j * (Nat.choose (2 * s + 1) (2 * j) : ℤ) * (γ.re ^ 2) ^ (s - j) *
          ((d : ℤ) * γ.im ^ 2) ^ j = 1 := by
    have h := congrArg QuadraticAlgebra.re hpow
    rw [show γ = ⟨γ.re, γ.im⟩ from rfl, quadAlg_pow_re_odd_iq γ.re γ.im s] at h
    exact h
  have ha_unit : γ.re = 1 ∨ γ.re = -1 := by
    have hdvd1 : γ.re ∣ 1 := ⟨_, hre_eq.symm⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1)
  have ha_sq : γ.re ^ 2 = 1 := by rcases ha_unit with h1 | h1 <;> rw [h1] <;> norm_num
  set X : ℤ := (d : ℤ) * γ.im ^ 2
  have hnorm_exp : γ.re ^ 2 + (d : ℤ) * γ.im ^ 2 = (Q : ℤ) := by
    rw [QuadraticAlgebra.norm_def] at hnorm
    linarith
  have hX_eq : X = (Q : ℤ) - 1 := by dsimp only [X]; linarith
  have hX0 : X ≠ 0 := by omega
  have hX4 : (4 : ℤ) ∣ X := by
    rw [hX_eq]
    have h4nat : 4 ∣ Q - 1 := by omega
    rcases h4nat with ⟨t, ht⟩
    exact ⟨(t : ℤ), by omega⟩
  have hsum_eq :
      γ.re * ∑ j ∈ Finset.range (s + 1),
        (-1 : ℤ) ^ j * (Nat.choose (2 * s + 1) (2 * j) : ℤ) * X ^ j = 1 := by
    have hcongr :
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℤ) ^ j * (Nat.choose (2 * s + 1) (2 * j) : ℤ) * (γ.re ^ 2) ^ (s - j) *
            ((d : ℤ) * γ.im ^ 2) ^ j =
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℤ) ^ j * (Nat.choose (2 * s + 1) (2 * j) : ℤ) * X ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ha_sq, one_pow, mul_one]
    rwa [hcongr] at hre_eq
  obtain ⟨hne1, hne_neg1⟩ := odd_binom_alt_sum_ne_one_and_neg_one_iq hs1 hX0 hX4
  rcases ha_unit with h1 | h1
  · rw [h1, one_mul] at hsum_eq
    exact hne1 hsum_eq
  · rw [h1, neg_one_mul] at hsum_eq
    exact hne_neg1 (by omega)

/-- Companion Lucas sequence `W_0 = 2`, `W_1 = a`, `W_{n+2} = a W_{n+1} - B W_n`. -/
private def lucasSeq (a B : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n + 2 => a * lucasSeq a B (n + 1) - B * lucasSeq a B n

private lemma quadAlg_pow_add_star_pow_eq_lucasSeq {a₀ b₀ : ℤ}
    (γ : QuadraticAlgebra ℤ a₀ b₀) (n : ℕ) :
    γ ^ n + (star γ) ^ n =
      algebraMap ℤ (QuadraticAlgebra ℤ a₀ b₀)
        (lucasSeq (QuadraticAlgebra.trace γ) (QuadraticAlgebra.norm γ) n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [pow_zero, lucasSeq, map_ofNat]
      ring
    | 1 =>
      simp only [pow_one, lucasSeq]
      exact (QuadraticAlgebra.algebraMap_trace_eq_add_star (z := γ)).symm
    | k + 2 =>
      have hid : γ ^ (k + 2) + (star γ) ^ (k + 2) =
          (γ + star γ) * (γ ^ (k + 1) + (star γ) ^ (k + 1)) -
            (γ * star γ) * (γ ^ k + (star γ) ^ k) := by ring
      rw [hid, ← QuadraticAlgebra.algebraMap_trace_eq_add_star,
        ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
        ih (k + 1) (by omega), ih k (by omega), lucasSeq, map_sub, map_mul, map_mul]

private lemma lucasSeq_odd_dvd (a B : ℤ) (s : ℕ) : a ∣ lucasSeq a B (2 * s + 1) := by
  induction s with
  | zero =>
    simp only [lucasSeq]
    exact dvd_refl a
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, lucasSeq]
    exact dvd_sub (dvd_mul_right a _) (dvd_mul_of_dvd_right ih B)

/-- 6-line Lucas congruence: for every `n ≥ 1`, `B ∣ lucasSeq a B n - a ^ n`. -/
private lemma lucasSeq_sub_pow_dvd (a B : ℤ) :
    ∀ k : ℕ, B ∣ lucasSeq a B (k + 1) - a ^ (k + 1)
  | 0 => by
    simp only [zero_add, lucasSeq, pow_one, sub_self, dvd_zero]
  | k + 1 => by
    have ih := lucasSeq_sub_pow_dvd a B k
    have hstep : lucasSeq a B (k + 2) - a ^ (k + 2) =
        a * (lucasSeq a B (k + 1) - a ^ (k + 1)) - B * lucasSeq a B k := by
      rw [lucasSeq, pow_succ']
      ring
    rw [hstep]
    exact dvd_sub (dvd_mul_of_dvd_right ih a) (dvd_mul_right B _)

/-- Universal impossibility in `QuadraticAlgebra ℤ (-((d + 1) / 4)) 1` (`d % 4 = 3`):
for any `d > 0`, `d % 4 = 3`, `5 ≤ Q`, `Q % 4 = 1`, odd `m ≥ 3`, there is no `γ` with
`norm γ = Q` and `γ ^ m = ⟨1 - w, 2 * w⟩`. -/
theorem quadAlg_odd_pow_eq_one_im_impossible_mod4_eq3 {d Q m : ℕ} {w : ℤ}
    {γ : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1}
    (hd : 0 < d) (hd3 : d % 4 = 3) (hQ5 : 5 ≤ Q) (hQ4 : Q % 4 = 1) (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hnorm : QuadraticAlgebra.norm γ = (Q : ℤ)) (hpow : γ ^ m = ⟨1 - w, 2 * w⟩) : False := by
  have hc4 : (4 : ℤ) * (((d + 1) / 4 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
  set a : ℤ := QuadraticAlgebra.trace γ
  have htrace_def : a = 2 * γ.re + γ.im := by
    dsimp only [a]
    rw [QuadraticAlgebra.trace_def]
    ring
  by_cases ha_odd : a % 2 = 1
  · -- Odd trace: `a ∣ lucasSeq a Q m = 2 ⇒ a = ±1`, and `Q ∣ lucasSeq a Q m - a^m = 2 - a ∈ {1, 3}`.
    have hLm_eq2 : lucasSeq a (Q : ℤ) m = 2 := by
      have h1 := quadAlg_pow_add_star_pow_eq_lucasSeq γ m
      rw [hnorm, hpow, ← star_pow, hpow] at h1
      have hsum2 :
          (⟨1 - w, 2 * w⟩ : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) +
            star (⟨1 - w, 2 * w⟩ : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) =
          algebraMap ℤ (QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) 2 := by
        ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star,
            Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one]
          ring
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_star,
            Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one]
          ring
      rw [hsum2] at h1
      exact (QuadraticAlgebra.algebraMap_injective h1).symm
    rcases hm_odd with ⟨s, rfl⟩
    have ha_dvd2 : a ∣ 2 := hLm_eq2 ▸ lucasSeq_odd_dvd a (Q : ℤ) s
    have ha_pm1 : a = 1 ∨ a = -1 := by
      have habs : a.natAbs ∣ 2 := by
        simpa using Int.natAbs_dvd_natAbs.mpr ha_dvd2
      have hle : a.natAbs ≤ 2 := Nat.le_of_dvd (by decide) habs
      omega
    have hQ_dvd : (Q : ℤ) ∣ 2 - a ^ (2 * s + 1) := by
      have h := lucasSeq_sub_pow_dvd a (Q : ℤ) (2 * s)
      rwa [hLm_eq2] at h
    rcases ha_pm1 with ha1 | haneg1
    · rw [ha1, one_pow] at hQ_dvd
      have h1 : Q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hQ_dvd)
      have hle : Q ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
      omega
    · rw [haneg1, Odd.neg_one_pow ⟨s, rfl⟩] at hQ_dvd
      have h3 : Q ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using hQ_dvd)
      have hle : Q ≤ 3 := Nat.le_of_dvd (by decide) h3
      omega
  · -- Even trace: `2 ∣ γ.im`, pull back via `changeGenerator` into `QuadraticAlgebra ℤ (-d) 0`.
    have him_even : γ.im % 2 = 0 := by omega
    set t : ℤ := γ.im / 2
    have him_eq : γ.im = 2 * t := by omega
    let φ : QuadraticAlgebra ℤ (-(d : ℤ)) 0 →ₐ[ℤ]
        QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1 :=
      QuadraticAlgebra.changeGenerator (-(((d + 1) / 4 : ℕ) : ℤ)) 1 2 (-1)
        (by linarith) (by ring)
    have hφ_inj : Function.Injective φ :=
      QuadraticAlgebra.changeGenerator_injective (-(((d + 1) / 4 : ℕ) : ℤ)) 1 2 (-1)
        (by linarith) (by ring) (IsRegular.of_ne_zero (by decide : (2 : ℤ) ≠ 0))
    have hφ_eval : ∀ z : QuadraticAlgebra ℤ (-(d : ℤ)) 0,
        (φ z).re = z.re - z.im ∧ (φ z).im = 2 * z.im := by
      intro z
      have hmk : z = z.re • 1 + z.im • ω := (QuadraticAlgebra.re_smul_add_im_smul z).symm
      have hmap : φ z = z.re • (1 : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) +
          z.im • ((2 : ℤ) • ω + algebraMap ℤ _ (-1 : ℤ)) := by
        conv_lhs => rw [hmk]
        rw [map_add, map_zsmul, map_zsmul, map_one, QuadraticAlgebra.changeGenerator_omega]
      rw [hmap]
      constructor
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
          QuadraticAlgebra.re_omega, Algebra.algebraMap_eq_smul_one]
        ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
          QuadraticAlgebra.im_omega, Algebra.algebraMap_eq_smul_one]
        ring
    set γ' : QuadraticAlgebra ℤ (-(d : ℤ)) 0 := ⟨γ.re + t, t⟩
    have hφ_γ' : φ γ' = γ := by
      obtain ⟨hre, him⟩ := hφ_eval γ'
      ext
      · rw [hre]; dsimp only [γ']; ring
      · rw [him]; dsimp only [γ']; omega
    have hφ_x : φ ⟨1, w⟩ = ⟨1 - w, 2 * w⟩ := by
      obtain ⟨hre, him⟩ := hφ_eval ⟨1, w⟩
      ext
      · rw [hre]
      · rw [him]
    have hγ'_pow : γ' ^ m = ⟨1, w⟩ := by
      apply hφ_inj
      rw [map_pow, hφ_γ', hpow, hφ_x]
    have hγ'_norm : QuadraticAlgebra.norm γ' = (Q : ℤ) := by
      have h := QuadraticAlgebra.norm_algHom φ hφ_inj γ'
      rw [hφ_γ', hnorm] at h
      exact h.symm
    exact quadAlg_odd_pow_eq_one_im_impossible_mod4_ne3 hd hQ5 hQ4 hm_odd hm3 hγ'_norm hγ'_pow

/-! ### Section 5 — Headline Exact-Order Class-Group Descent & OPN Theorems -/

private lemma imagQuad_exists_classGroup_orderOf_eq_squarefree {Q k d w : ℕ}
    (hQ5 : 5 ≤ Q) (hQ4 : Q % 4 = 1) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hd : 0 < d) (hsq : Squarefree d) (heq : Q ^ k = 1 + d * w ^ 2) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    ∃ C : ClassGroup (𝓞 (ImagQuadField d)), orderOf C = k := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  have hQ_odd : Odd Q := Nat.odd_iff.mpr (by omega)
  have hd_mod4 : (d % 4 = 1 ∨ d % 4 = 2) ∨ d % 4 = 3 := by
    by_contra h
    have h0 : d % 4 = 0 := by omega
    have h4dvd : 2 * 2 ∣ d := by omega
    exact Nat.prime_two.not_isUnit (hsq 2 h4dvd)
  rcases hd_mod4 with hm_ne3 | hm_eq3
  · -- Case `d % 4 ∈ {1, 2}`: construct `J` in `𝓞 (ImagQuadField d)` via `e.symm`.
    let e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ (-(d : ℤ)) 0 :=
      imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq hm_ne3
    let x : QuadraticAlgebra ℤ (-(d : ℤ)) 0 := ⟨1, (w : ℤ)⟩
    let y : QuadraticAlgebra ℤ (-(d : ℤ)) 0 := ⟨1, -(w : ℤ)⟩
    have hxy : x * y = (Q : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ^ k := by
      have hheq_Z : ((Q : ℤ) ^ k) = 1 + (d : ℤ) * (w : ℤ) ^ 2 := by exact_mod_cast heq
      have hpow_cast : (Q : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ^ k =
          (((Q : ℤ) ^ k : ℤ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) := by
        push_cast; rfl
      rw [hpow_cast]
      ext
      · simp only [x, y, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, Int.cast_id]
        linarith
      · simp only [x, y, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast]
        ring
    have hsum : x + y = 2 := by
      ext
      · simp only [x, y, QuadraticAlgebra.re_add, QuadraticAlgebra.re_ofNat]
        ring
      · simp only [x, y, QuadraticAlgebra.im_add, QuadraticAlgebra.im_ofNat]
        ring
    let xO : 𝓞 (ImagQuadField d) := e.symm x
    let yO : 𝓞 (ImagQuadField d) := e.symm y
    have hxyO : xO * yO = (Q : 𝓞 (ImagQuadField d)) ^ k := by
      apply e.injective
      simp only [xO, yO, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
      exact hxy
    have hsumO : xO + yO = 2 := by
      apply e.injective
      simp only [xO, yO, map_add, map_ofNat, RingEquiv.apply_symm_apply]
      exact hsum
    let J : Ideal (𝓞 (ImagQuadField d)) := Ideal.span {(Q : 𝓞 (ImagQuadField d)), xO}
    have hJk : J ^ k = Ideal.span {xO} :=
      ideal_pow_eq_span_of_coprime_sum_two hQ_odd (by omega) hxyO hsumO
    have hJ_ne0 : J ≠ 0 := by
      intro h0
      have hQ_mem : (Q : 𝓞 (ImagQuadField d)) ∈ (⊥ : Ideal (𝓞 (ImagQuadField d))) := by
        rw [← Ideal.zero_eq_bot, ← h0]
        exact Ideal.subset_span (Set.mem_insert _ _)
      rw [Submodule.mem_bot] at hQ_mem
      have hQ_zero : (Q : ℕ) = 0 := Nat.cast_eq_zero.mp hQ_mem
      omega
    let J0 : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ_ne0⟩
    let C : ClassGroup (𝓞 (ImagQuadField d)) := ClassGroup.mk0 J0
    have hC_pow_k : C ^ k = 1 := by
      change ClassGroup.mk0 J0 ^ k = 1
      rw [← map_pow, ClassGroup.mk0_eq_one_iff]
      refine ⟨xO, ?_⟩
      change J ^ k = Ideal.span {xO}
      exact hJk
    set r : ℕ := orderOf C
    have hr_dvd : r ∣ k := orderOf_dvd_of_pow_eq_one hC_pow_k
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
    have hr_eq_k : r = k := by
      by_contra hne
      rcases hr_dvd with ⟨m, hm_eq⟩
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with hm_ev | hm_od
        · exfalso
          exact (Nat.not_even_iff_odd.mpr hk_odd) (hm_eq ▸ hm_ev.mul_left r)
        · exact hm_od
      have hm3 : 3 ≤ m := by
        have hm_ne0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm_eq; omega
        have hm_ne1 : m ≠ 1 := by intro h1; rw [h1, mul_one] at hm_eq; exact hne hm_eq.symm
        rcases hm_odd with ⟨s, rfl⟩
        omega
      have hCr : C ^ r = 1 := pow_orderOf_eq_one C
      have hJr_princ : Submodule.IsPrincipal (J ^ r) := by
        have h1 : ClassGroup.mk0 (J0 ^ r) = 1 := by rwa [map_pow]
        exact (ClassGroup.mk0_eq_one_iff _).mp h1
      obtain ⟨γ₀O, hγ₀O⟩ := hJr_princ
      have hspan_eq : Ideal.span {γ₀O ^ m} = Ideal.span {xO} := by
        rw [← Ideal.span_singleton_pow]
        have hJr_eq : J ^ r = Ideal.span {γ₀O} := hγ₀O
        rw [← hJr_eq, ← pow_mul, ← hm_eq, hJk]
      have hassocO : Associated (γ₀O ^ m) xO := Ideal.span_singleton_eq_span_singleton.mp hspan_eq
      obtain ⟨uO, huO⟩ := hassocO
      have huR : (e γ₀O) ^ m * (Units.map e.toMonoidHom uO : QuadraticAlgebra ℤ (-(d : ℤ)) 0) =
          ⟨1, (w : ℤ)⟩ := by
        have h := congrArg e huO
        simp only [map_mul, map_pow, xO, RingEquiv.apply_symm_apply] at h
        exact h
      obtain ⟨γ, hγm⟩ := quadAlg_units_absorb_odd_pow_mod4_ne3 hd hm_odd huR
      set Q' : ℕ := Q ^ r
      have hQ'5 : 5 ≤ Q' := by
        have h1 : Q ≤ Q ^ r := by
          simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < Q) hr_pos
        exact le_trans hQ5 h1
      have hQ'4 : Q' % 4 = 1 := by
        dsimp only [Q']
        rw [Nat.pow_mod, hQ4, one_pow]
        decide
      have hnorm_x : QuadraticAlgebra.norm x = (Q' : ℤ) ^ m := by
        rw [QuadraticAlgebra.norm_def]
        have hheq_Z : ((Q : ℤ) ^ k) = 1 + (d : ℤ) * (w : ℤ) ^ 2 := by exact_mod_cast heq
        dsimp only [x, Q']
        rw [Nat.cast_pow, ← pow_mul, ← hm_eq]
        linarith
      have hnorm_γ : QuadraticAlgebra.norm γ = (Q' : ℤ) := by
        have hpow_norm : (QuadraticAlgebra.norm γ) ^ m = (Q' : ℤ) ^ m := by
          rw [← map_pow, hγm]
          exact hnorm_x
        have hnn := quadAlg_norm_nonneg_mod4_ne3 γ
        have habs : (QuadraticAlgebra.norm γ).natAbs ^ m = Q' ^ m := by
          have h := congrArg Int.natAbs hpow_norm
          rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at h
          exact h
        have heq_abs : (QuadraticAlgebra.norm γ).natAbs = Q' :=
          Nat.pow_left_injective (by omega : m ≠ 0) habs
        rw [← Int.natAbs_of_nonneg hnn, heq_abs]
      exact quadAlg_odd_pow_eq_one_im_impossible_mod4_ne3 hd hQ'5 hQ'4 hm_odd hm3 hnorm_γ hγm
    exact ⟨C, hr_eq_k⟩
  · -- Case `d % 4 = 3`: construct `J` in `𝓞 (ImagQuadField d)` via `e.symm`.
    let e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1 :=
      imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq hm_eq3
    have hc_pos : 0 < (d + 1) / 4 := by omega
    have hc4 : (4 : ℤ) * (((d + 1) / 4 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
    let x : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1 := ⟨1 - (w : ℤ), 2 * (w : ℤ)⟩
    let y : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1 := ⟨1 + (w : ℤ), -(2 * (w : ℤ))⟩
    have hnorm_x_k : QuadraticAlgebra.norm x = (Q : ℤ) ^ k := by
      rw [QuadraticAlgebra.norm_def]
      have hheq_Z : ((Q : ℤ) ^ k) = 1 + (d : ℤ) * (w : ℤ) ^ 2 := by exact_mod_cast heq
      dsimp only [x]
      have hcalc : (1 - (w : ℤ)) * (1 - (w : ℤ)) + 1 * (1 - (w : ℤ)) * (2 * (w : ℤ)) -
          -(((d + 1) / 4 : ℕ) : ℤ) * (2 * (w : ℤ)) * (2 * (w : ℤ)) =
          1 + (4 * (((d + 1) / 4 : ℕ) : ℤ) - 1) * (w : ℤ) ^ 2 := by ring
      rw [hcalc, hc4, ← hheq_Z]
    have hxy : x * y = (Q : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) ^ k := by
      have hy_star : y = star x := by
        ext
        · simp only [x, y, QuadraticAlgebra.re_star]; ring
        · simp only [x, y, QuadraticAlgebra.im_star]
      rw [hy_star, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm_x_k]
      simp only [map_pow, eq_intCast, Int.cast_natCast]
    have hsum : x + y = 2 := by
      ext
      · simp only [x, y, QuadraticAlgebra.re_add, QuadraticAlgebra.re_ofNat]; ring
      · simp only [x, y, QuadraticAlgebra.im_add, QuadraticAlgebra.im_ofNat]; ring
    let xO : 𝓞 (ImagQuadField d) := e.symm x
    let yO : 𝓞 (ImagQuadField d) := e.symm y
    have hxyO : xO * yO = (Q : 𝓞 (ImagQuadField d)) ^ k := by
      apply e.injective
      simp only [xO, yO, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
      exact hxy
    have hsumO : xO + yO = 2 := by
      apply e.injective
      simp only [xO, yO, map_add, map_ofNat, RingEquiv.apply_symm_apply]
      exact hsum
    let J : Ideal (𝓞 (ImagQuadField d)) := Ideal.span {(Q : 𝓞 (ImagQuadField d)), xO}
    have hJk : J ^ k = Ideal.span {xO} :=
      ideal_pow_eq_span_of_coprime_sum_two hQ_odd (by omega) hxyO hsumO
    have hJ_ne0 : J ≠ 0 := by
      intro h0
      have hQ_mem : (Q : 𝓞 (ImagQuadField d)) ∈ (⊥ : Ideal (𝓞 (ImagQuadField d))) := by
        rw [← Ideal.zero_eq_bot, ← h0]
        exact Ideal.subset_span (Set.mem_insert _ _)
      rw [Submodule.mem_bot] at hQ_mem
      have hQ_zero : (Q : ℕ) = 0 := Nat.cast_eq_zero.mp hQ_mem
      omega
    let J0 : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ_ne0⟩
    let C : ClassGroup (𝓞 (ImagQuadField d)) := ClassGroup.mk0 J0
    have hC_pow_k : C ^ k = 1 := by
      change ClassGroup.mk0 J0 ^ k = 1
      rw [← map_pow, ClassGroup.mk0_eq_one_iff]
      refine ⟨xO, ?_⟩
      change J ^ k = Ideal.span {xO}
      exact hJk
    set r : ℕ := orderOf C
    have hr_dvd : r ∣ k := orderOf_dvd_of_pow_eq_one hC_pow_k
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
    have hr_eq_k : r = k := by
      by_contra hne
      rcases hr_dvd with ⟨m, hm_eq⟩
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with hm_ev | hm_od
        · exfalso
          exact (Nat.not_even_iff_odd.mpr hk_odd) (hm_eq ▸ hm_ev.mul_left r)
        · exact hm_od
      have hm3 : 3 ≤ m := by
        have hm_ne0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm_eq; omega
        have hm_ne1 : m ≠ 1 := by intro h1; rw [h1, mul_one] at hm_eq; exact hne hm_eq.symm
        rcases hm_odd with ⟨s, rfl⟩
        omega
      have hCr : C ^ r = 1 := pow_orderOf_eq_one C
      have hJr_princ : Submodule.IsPrincipal (J ^ r) := by
        have h1 : ClassGroup.mk0 (J0 ^ r) = 1 := by rwa [map_pow]
        exact (ClassGroup.mk0_eq_one_iff _).mp h1
      obtain ⟨γ₀O, hγ₀O⟩ := hJr_princ
      have hspan_eq : Ideal.span {γ₀O ^ m} = Ideal.span {xO} := by
        rw [← Ideal.span_singleton_pow]
        have hJr_eq : J ^ r = Ideal.span {γ₀O} := hγ₀O
        rw [← hJr_eq, ← pow_mul, ← hm_eq, hJk]
      have hassocO : Associated (γ₀O ^ m) xO := Ideal.span_singleton_eq_span_singleton.mp hspan_eq
      obtain ⟨uO, huO⟩ := hassocO
      have huR : (e γ₀O) ^ m *
          (Units.map e.toMonoidHom uO : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) =
          ⟨1 - (w : ℤ), 2 * (w : ℤ)⟩ := by
        have h := congrArg e huO
        simp only [map_mul, map_pow, xO, RingEquiv.apply_symm_apply] at h
        exact h
      set Q' : ℕ := Q ^ r
      have hQ'5 : 5 ≤ Q' := by
        have h1 : Q ≤ Q ^ r := by
          simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < Q) hr_pos
        exact le_trans hQ5 h1
      have hQ'4 : Q' % 4 = 1 := by
        dsimp only [Q']
        rw [Nat.pow_mod, hQ4, one_pow]
        decide
      have hQ'_odd : Odd Q' := Nat.odd_iff.mpr (by omega)
      have hnorm_x : QuadraticAlgebra.norm x = (Q' : ℤ) ^ m := by
        dsimp only [Q']
        rw [Nat.cast_pow, ← pow_mul, ← hm_eq]
        exact hnorm_x_k
      obtain ⟨γ, hγm⟩ := quadAlg_units_absorb_odd_pow_mod4_eq3 hc_pos hQ'_odd hm_odd hm3
        hnorm_x huR
      have hnorm_γ : QuadraticAlgebra.norm γ = (Q' : ℤ) := by
        have hpow_norm : (QuadraticAlgebra.norm γ) ^ m = (Q' : ℤ) ^ m := by
          rw [← map_pow, hγm]
          exact hnorm_x
        have hnn := quadAlg_norm_nonneg_mod4_eq3 hc_pos γ
        have habs : (QuadraticAlgebra.norm γ).natAbs ^ m = Q' ^ m := by
          have h := congrArg Int.natAbs hpow_norm
          rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at h
          exact h
        have heq_abs : (QuadraticAlgebra.norm γ).natAbs = Q' :=
          Nat.pow_left_injective (by omega : m ≠ 0) habs
        rw [← Int.natAbs_of_nonneg hnn, heq_abs]
      exact quadAlg_odd_pow_eq_one_im_impossible_mod4_eq3 hd hm_eq3 hQ'5 hQ'4 hm_odd hm3
        hnorm_γ hγm
    exact ⟨C, hr_eq_k⟩

/-- **Exact-order ideal class theorem**: for ALL `Q, k, d, w : ℕ` (with `d` not necessarily
squarefree), if `5 ≤ Q`, `Q % 4 = 1`, `Odd k`, `3 ≤ k`, `0 < d`, and `Q ^ k = 1 + d * w ^ 2`,
then `ClassGroup (𝓞 (ImagQuadField d))` contains an element of exact order `k`. -/
theorem imagQuad_exists_classGroup_orderOf_eq {Q k d w : ℕ}
    (hQ5 : 5 ≤ Q) (hQ4 : Q % 4 = 1) (hk_odd : Odd k) (hk3 : 3 ≤ k) (hd : 0 < d)
    (heq : Q ^ k = 1 + d * w ^ 2) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    ∃ C : ClassGroup (𝓞 (ImagQuadField d)), orderOf C = k := by
  obtain ⟨d₀, f, hd₀, hf, hmul, hsq⟩ := Nat.sq_mul_squarefree_of_pos hd
  have hd_eq : d = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
  have heq₀ : Q ^ k = 1 + d₀ * (f * w) ^ 2 := by
    rw [heq, hd_eq]; ring
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  let : Fact (¬ IsSquare (-(d₀ : ℚ))) := ⟨not_isSquare_neg_natCast hd₀⟩
  obtain ⟨C₀, hC₀⟩ :=
    imagQuad_exists_classGroup_orderOf_eq_squarefree hQ5 hQ4 hk_odd hk3 hd₀ hsq heq₀
  let eK : ImagQuadField d ≃ₐ[ℚ] ImagQuadField d₀ :=
    (QuadraticAlgebra.changeGeneratorEquiv (-((d₀ * f ^ 2 : ℕ) : ℚ)) 0 1 0
      (by simp [hd_eq]) (by simp)).trans (imagQuadField_mul_sq_algEquiv (d₀ := d₀) hf)
  let eCG : ClassGroup (𝓞 (ImagQuadField d)) ≃* ClassGroup (𝓞 (ImagQuadField d₀)) :=
    ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv eK.toRingEquiv)
  refine ⟨eCG.symm C₀, ?_⟩
  rw [MulEquiv.orderOf_eq, hC₀]

/-- **Main class-number descent theorem**: for ALL `Q, k, d, w : ℕ`, if `5 ≤ Q`, `Q % 4 = 1`,
`Odd k`, `3 ≤ k`, `0 < d`, and `Q ^ k = 1 + d * w ^ 2`, then:
1. `ClassGroup (𝓞 (ImagQuadField d))` has an element of exact order `k`,
2. `k ∣ imagQuadClassNumber d hd`,
3. `¬ Nat.Coprime k (imagQuadClassNumber d hd)`,
4. `k ≤ imagQuadClassNumber d hd`. -/
theorem imagQuad_exact_order_and_k_dvd_classNumber {Q k d w : ℕ}
    (hQ5 : 5 ≤ Q) (hQ4 : Q % 4 = 1) (hk_odd : Odd k) (hk3 : 3 ≤ k) (hd : 0 < d)
    (heq : Q ^ k = 1 + d * w ^ 2) :
    (letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
      ∃ C : ClassGroup (𝓞 (ImagQuadField d)), orderOf C = k) ∧
    k ∣ imagQuadClassNumber d hd ∧
    ¬ Nat.Coprime k (imagQuadClassNumber d hd) ∧
    k ≤ imagQuadClassNumber d hd := by
  have hex := imagQuad_exists_classGroup_orderOf_eq hQ5 hQ4 hk_odd hk3 hd heq
  have hdvd : k ∣ imagQuadClassNumber d hd := by
    dsimp only [imagQuadClassNumber]
    let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    obtain ⟨C, hC⟩ := hex
    rw [← hC]
    exact orderOf_dvd_card
  have hnot_cop : ¬ Nat.Coprime k (imagQuadClassNumber d hd) := by
    intro hcop
    have hdvd1 : k ∣ 1 := by
      have hg : k ∣ Nat.gcd k (imagQuadClassNumber d hd) := Nat.dvd_gcd (dvd_refl k) hdvd
      rwa [hcop.gcd_eq_one] at hg
    have hle1 : k ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
    omega
  have hle : k ≤ imagQuadClassNumber d hd :=
    Nat.le_of_dvd (imagQuadClassNumber_pos hd) hdvd
  exact ⟨hex, hdvd, hnot_cop, hle⟩

/-- **Headline OPN Theorem I (`α ≥ 5` Euler-component class-group descent)**:
for every OPN `n` with `P : OddPerfectParams n`, `5 ≤ P.α`, `k := (P.α + 1) / 2`, and
`P.p ^ k - 1 = d_A * w ^ 2` (`0 < d_A`):
- `k ∣ h(-d_A)` and `k ≤ h(-d_A)`,
- `α = 5 → 3 ∣ h(-d_A)`, `α = 9 → 5 ∣ h(-d_A)`, `α = 13 → 7 ∣ h(-d_A)`, `α = 17 → 9 ∣ h(-d_A)`,
- `h(-d_A) ≠ 2 ^ r` for every `r : ℕ`. -/
theorem opn_alpha_ge_five_k_dvd_classNumber_dA {n d_A w : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hd_A : 0 < d_A)
    (heq : P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2) :
    let k := (P.α + 1) / 2
    k ∣ imagQuadClassNumber d_A hd_A ∧
    k ≤ imagQuadClassNumber d_A hd_A ∧
    (P.α = 5 → 3 ∣ imagQuadClassNumber d_A hd_A) ∧
    (P.α = 9 → 5 ∣ imagQuadClassNumber d_A hd_A) ∧
    (P.α = 13 → 7 ∣ imagQuadClassNumber d_A hd_A) ∧
    (P.α = 17 → 9 ∣ imagQuadClassNumber d_A hd_A) ∧
    (∀ r : ℕ, imagQuadClassNumber d_A hd_A ≠ 2 ^ r) := by
  dsimp only
  set k : ℕ := (P.α + 1) / 2
  have hp5 : 5 ≤ P.p := by
    have := P.hp_prime.two_le
    have := P.hp4
    omega
  have hk_odd : Odd k := by
    have := P.hα4
    refine ⟨(P.α - 1) / 4, ?_⟩
    omega
  have hk3 : 3 ≤ k := by omega
  have heq' : P.p ^ k = 1 + d_A * w ^ 2 := by
    have hpow_ge1 : 1 ≤ P.p ^ k := Nat.one_le_pow k P.p (by omega)
    omega
  obtain ⟨_, hdvd, _, hle⟩ :=
    imagQuad_exact_order_and_k_dvd_classNumber hp5 P.hp4 hk_odd hk3 hd_A heq'
  refine ⟨hdvd, hle, ?_, ?_, ?_, ?_, ?_⟩
  · intro h5
    have hk_eq : k = 3 := by omega
    rwa [← hk_eq]
  · intro h9
    have hk_eq : k = 5 := by omega
    rwa [← hk_eq]
  · intro h13
    have hk_eq : k = 7 := by omega
    rwa [← hk_eq]
  · intro h17
    have hk_eq : k = 9 := by omega
    rwa [← hk_eq]
  · intro r hr
    rw [hr] at hdvd
    have hcop : Nat.Coprime k (2 ^ r) := (Nat.coprime_two_right.mpr hk_odd).pow_right r
    have hdvd1 : k ∣ 1 := by
      have hg := Nat.dvd_gcd (dvd_refl k) hdvd
      rwa [hcop.gcd_eq_one] at hg
    have hle1 : k ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
    omega

/-- **Headline OPN Theorem II (All-`α` non-Euler `q ≡ 1 (mod 4)` class-group descent)**:
for every OPN `n` (all `α ≥ 1`, including `α = 1`), every prime `q ∈ P.m.primeFactors` with
`q % 4 = 1`, `e := P.m.factorization q`, and `q ^ (2 * e + 1) - 1 = d_q * w ^ 2` (`0 < d_q`),
we have `(2 * e + 1) ∣ imagQuadClassNumber d_q hd_q`. -/
theorem opn_non_euler_mod4_eq1_dvd_classNumber {n q d_q w : ℕ} (P : OddPerfectParams n)
    (hq_mem : q ∈ P.m.primeFactors) (hq4 : q % 4 = 1) (hd_q : 0 < d_q)
    (heq : q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w ^ 2) :
    (2 * P.m.factorization q + 1) ∣ imagQuadClassNumber d_q hd_q := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq5 : 5 ≤ q := by
    have := hq_prime.two_le
    omega
  have hm_ne0 : P.m ≠ 0 :=
    (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne'
  have he_pos : 0 < P.m.factorization q :=
    hq_prime.factorization_pos_of_dvd hm_ne0 (Nat.dvd_of_mem_primeFactors hq_mem)
  have hk_odd : Odd (2 * P.m.factorization q + 1) := ⟨P.m.factorization q, rfl⟩
  have hk3 : 3 ≤ 2 * P.m.factorization q + 1 := by omega
  have heq' : q ^ (2 * P.m.factorization q + 1) = 1 + d_q * w ^ 2 := by
    have hpow_ge1 : 1 ≤ q ^ (2 * P.m.factorization q + 1) :=
      Nat.one_le_pow _ q (by omega)
    omega
  exact (imagQuad_exact_order_and_k_dvd_classNumber hq5 hq4 hk_odd hk3 hd_q heq').2.1

end Strategy.Proofs
