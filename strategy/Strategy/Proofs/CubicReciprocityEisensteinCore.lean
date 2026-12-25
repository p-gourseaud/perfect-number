module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Pure-Mathlib Eisenstein Cubic Reciprocity Core (`CubicEis`, Williams 1976, Gauss–Jacobi `2` & `3`)

Pure-Mathlib, zero-`Complex`, zero-`Real`, zero-global-`instance` (`IMP-06`) formalization of
`CubicEis`, units, primary primes, `phiPi`, `4 p = L² + 27 M²`, `chiPi`, `cubicRes`,
`cubicJacobiSum π = +π`, Eisenstein cubic reciprocity (split & inert), Williams (1976), and Gauss–Jacobi `2`, `3`.
-/

public section

namespace Strategy.Proofs

open Finset

/-! ### Block 1 — Eisenstein ring `CubicEis`, units, and uniqueness of `4 p = L² + 27 M²` -/

/-- Eisenstein integer ring `ℤ[ω]` (`ω² = -1 - ω`, `norm ⟨a, b⟩ = a² - a b + b²`, `star ⟨a, b⟩ = ⟨a - b, -b⟩`). -/
abbrev CubicEis := QuadraticAlgebra ℤ (-1) (-1)
/-- `3`-primary Eisenstein integer: `3 ∤ z.re` and `3 ∣ z.im`. -/
@[expose] def isThreePrimary (z : CubicEis) : Prop := ¬ (3 ∣ z.re) ∧ 3 ∣ z.im
/-- Primary Eisenstein integer: `z ≡ -1 [MOD 3]` (`z.re % 3 = 2` and `3 ∣ z.im`). -/
@[expose] def isPrimary (z : CubicEis) : Prop := z.re % 3 = 2 ∧ 3 ∣ z.im
private theorem ω_sq : (QuadraticAlgebra.omega : CubicEis) ^ 2 = ⟨-1, -1⟩ := by ext <;> decide
/-- Explicit integer norm formula `N(a + b ω) = a² - a b + b²`. -/
theorem eis_norm_eq (z : CubicEis) : z.norm = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  dsimp only [QuadraticAlgebra.norm, MonoidHom.coe_mk, OneHom.coe_mk]; ring
/-- Quadratic identity `4 N(a + b ω) = (2 a - b)² + 3 b²`. -/
theorem four_mul_norm_eq (z : CubicEis) : 4 * z.norm = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by rw [eis_norm_eq]; ring
/-- Conjugation preserves primary Eisenstein integers. -/
theorem isPrimary_star {z : CubicEis} (h : isPrimary z) : isPrimary (star z) := by
  obtain ⟨hre, ⟨m, hm⟩⟩ := h; exact ⟨by simp only [QuadraticAlgebra.re_star, hm]; omega, ⟨-m, by simp only [QuadraticAlgebra.im_star, hm]; ring⟩⟩
/-- An Eisenstein integer is a unit iff its norm equals `1`. -/
theorem eis_isUnit_iff_norm_eq_one (u : CubicEis) : IsUnit u ↔ u.norm = 1 :=
  ⟨by rintro ⟨⟨u, v, huv, _⟩, rfl⟩; have h := congrArg QuadraticAlgebra.norm huv; rw [map_mul, map_one] at h
      exact Int.eq_one_of_mul_eq_one_right (by have := four_mul_norm_eq u; nlinarith [sq_nonneg (2 * u.re - u.im), sq_nonneg u.im]) h,
   fun h => isUnit_iff_exists_inv.mpr ⟨star u, by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one]⟩⟩
/-- Classification of the 6 units of `CubicEis` (`±1`, `±ω`, `±ω²`). -/
theorem eis_units_classification (u : CubicEis) :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = QuadraticAlgebra.omega ∨ u = -QuadraticAlgebra.omega ∨
      u = QuadraticAlgebra.omega ^ 2 ∨ u = -QuadraticAlgebra.omega ^ 2 := by
  rw [eis_isUnit_iff_norm_eq_one]; refine ⟨fun h => ?_, by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide⟩
  have h4 := four_mul_norm_eq u; rw [h, mul_one] at h4
  have him : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * u.re - u.im)], by nlinarith [sq_nonneg (2 * u.re - u.im)]⟩
  have h2 : -2 ≤ 2 * u.re - u.im ∧ 2 * u.re - u.im ≤ 2 := ⟨by nlinarith [sq_nonneg u.im], by nlinarith [sq_nonneg u.im]⟩
  rcases (by omega : u.re = -1 ∨ u.re = 0 ∨ u.re = 1) with hr | hr | hr <;> rcases (by omega : u.im = -1 ∨ u.im = 0 ∨ u.im = 1) with hi | hi | hi
  all_goals first | (rw [hr, hi] at h4; omega) | (rw [show u = ⟨_, _⟩ from QuadraticAlgebra.ext hr hi]; decide)

/-- **Uniqueness of `4 * p = L ^ 2 + 27 * M ^ 2`** for any prime `p` (`L, M : ℕ`). -/
theorem prime_four_mul_eq_sq_add_27_sq_unique {p L₁ M₁ L₂ M₂ : ℕ} (hp : p.Prime)
    (h1 : 4 * p = L₁ ^ 2 + 27 * M₁ ^ 2) (h2 : 4 * p = L₂ ^ 2 + 27 * M₂ ^ 2) : L₁ = L₂ ∧ M₁ = M₂ := by
  have hM_ne : ∀ {L M : ℕ}, 4 * p = L ^ 2 + 27 * M ^ 2 → M ≠ 0 := fun {L M} h h0 => by
    rw [h0, zero_pow two_ne_zero, mul_zero, add_zero] at h; obtain ⟨k, hk⟩ : 2 ∣ L := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * p, by omega⟩; exact hp.not_isSquare ⟨k, by rw [hk] at h; nlinarith⟩
  have hM1 := hM_ne h1; have hM2 := hM_ne h2; have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h1z : 4 * (p : ℤ) = (L₁ : ℤ) ^ 2 + 27 * (M₁ : ℤ) ^ 2 := by exact_mod_cast h1
  have h2z : 4 * (p : ℤ) = (L₂ : ℤ) ^ 2 + 27 * (M₂ : ℤ) ^ 2 := by exact_mod_cast h2
  have hk0 : ∀ {X k : ℤ}, X ^ 2 + 27 * ((p : ℤ) * k) ^ 2 = 16 * (p : ℤ) ^ 2 → k = 0 := fun {X k} h => by_contra fun hne => by
    have : 1 ≤ k ^ 2 := by rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with h' | h' <;> nlinarith
    nlinarith [sq_nonneg X, sq_pos_of_pos hpz]
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (⟨4 * ((M₂ : ℤ) ^ 2 - M₁ ^ 2), by nlinarith⟩ : (p : ℤ) ∣ ((L₁ : ℤ) * M₂ - M₁ * L₂) * ((L₁ : ℤ) * M₂ + M₁ * L₂)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk0 (X := (L₁ : ℤ) * L₂ + 27 * M₁ * M₂) (k := k) (by rw [← hk]; nlinarith), mul_zero] at hk
    have hMeqz : (M₂ : ℤ) ^ 2 = (M₁ : ℤ) ^ 2 := mul_left_cancel₀ (by positivity : (4 * (p : ℤ)) ≠ 0) (by linear_combination M₂ ^ 2 * h1z - M₁ ^ 2 * h2z + (L₁ * M₂ + M₁ * L₂) * hk)
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [hk0 (X := (L₁ : ℤ) * L₂ - 27 * M₁ * M₂) (k := k) (by rw [← hk]; nlinarith), mul_zero] at hk
    have hL1 : L₁ = 0 := by nlinarith [show (0 : ℤ) < M₂ by exact_mod_cast Nat.pos_of_ne_zero hM2]
    rw [hL1, zero_pow two_ne_zero, zero_add] at h1; rw [((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp ((Nat.prime_three.dvd_mul.mp (⟨9 * M₁ ^ 2, by linarith⟩ : 3 ∣ 4 * p)).resolve_left (by decide))).symm] at h1; omega
private theorem primary_four_mul_eq {p : ℕ} {π : CubicEis} (hπ : π.norm = (p : ℤ)) {m : ℤ} (hm : π.im = 3 * m) :
    4 * p = (2 * π.re - π.im).natAbs ^ 2 + 27 * m.natAbs ^ 2 := by have h4 := four_mul_norm_eq π; rw [hπ, hm] at h4; zify; rw [sq_abs, sq_abs, hm]; linarith
private theorem primary_norm_prime_eq_or_star {p : ℕ} (hp : p.Prime) {π₁ π₂ : CubicEis}
    (h1 : isPrimary π₁) (hn1 : π₁.norm = (p : ℤ)) (h2 : isPrimary π₂) (hn2 : π₂.norm = (p : ℤ)) : π₁ = π₂ ∨ π₁ = star π₂ := by
  obtain ⟨hr1, ⟨m₁, hm1⟩⟩ := h1; obtain ⟨hr2, ⟨m₂, hm2⟩⟩ := h2
  obtain ⟨hL, hM⟩ := prime_four_mul_eq_sq_add_27_sq_unique hp (primary_four_mul_eq hn1 hm1) (primary_four_mul_eq hn2 hm2)
  have hLeq : 2 * π₁.re - π₁.im = 2 * π₂.re - π₂.im := (Int.natAbs_eq_natAbs_iff.mp hL).resolve_right fun h => by omega
  rcases Int.natAbs_eq_natAbs_iff.mp hM with h | h <;> [exact Or.inl (by ext <;> omega); exact Or.inr (by ext <;> simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] <;> omega)]

/-! ### Block 2 — Cubic characters, Jacobi sums, `prime_exists_primary_eisenstein`, and `cubicJacobiSum π = +π` -/

/-- Root of `T² + T + 1 = 0` in `ZMod π.norm.toNat` attached to `π`: `w_π = -π.re * π.im⁻¹`. -/
@[expose] def omegaPi (π : CubicEis) : ZMod π.norm.toNat := -(π.re : ZMod π.norm.toNat) * (π.im : ZMod π.norm.toNat)⁻¹
/-- Reduction homomorphism `CubicEis → ZMod π.norm.toNat` modulo `π` sending `ω ↦ omegaPi π`. -/
@[expose] def phiPi (π θ : CubicEis) : ZMod π.norm.toNat := (θ.re : ZMod π.norm.toNat) + (θ.im : ZMod π.norm.toNat) * omegaPi π
/-- Canonical cubic character `χ_π : ZMod π.norm.toNat → CubicEis` with `phiPi π (chiPi π x) = x^((p-1)/3)`. -/
@[expose] def chiPi (π : CubicEis) (x : ZMod π.norm.toNat) : CubicEis :=
  if x = 0 then 0 else if x ^ ((π.norm.toNat - 1) / 3) = 1 then 1
  else if x ^ ((π.norm.toNat - 1) / 3) = omegaPi π then QuadraticAlgebra.omega else QuadraticAlgebra.omega ^ 2
/-- Eisenstein cubic residue symbol `(θ / π)₃ = chiPi π (phiPi π θ)`. -/
@[expose] def cubicRes (π θ : CubicEis) : CubicEis := chiPi π (phiPi π θ)
/-- Cubic Jacobi sum `J(χ_π, χ_π) = ∑_{x ∈ ZMod p} χ_π(x) * χ_π(1 - x)` in `CubicEis`. -/
@[expose] def cubicJacobiSum (π : CubicEis) : CubicEis :=
  ∑ k ∈ Finset.range π.norm.toNat, chiPi π (k : ZMod π.norm.toNat) * chiPi π (1 - (k : ZMod π.norm.toNat))

private def phiGen (p : ℕ) (w : ZMod p) (z : CubicEis) : ZMod p := (z.re : ZMod p) + (z.im : ZMod p) * w
private def chiGen (p : ℕ) (w : ZMod p) (x : ZMod p) : CubicEis :=
  if x = 0 then 0 else if x ^ ((p - 1) / 3) = 1 then 1 else if x ^ ((p - 1) / 3) = w then QuadraticAlgebra.omega else QuadraticAlgebra.omega ^ 2
private def jacobiSumGen (p : ℕ) (w : ZMod p) : CubicEis := ∑ k ∈ Finset.range p, chiGen p w (k : ZMod p) * chiGen p w (1 - (k : ZMod p))
private theorem zmod_prime_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : (q : ZMod p) ≠ 0 :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h))
private theorem norm_eq_mul_star {π : CubicEis} (hπ : 0 ≤ π.norm) : (π.norm.toNat : CubicEis) = π * star π := by
  have h := QuadraticAlgebra.algebraMap_norm_eq_mul_star π
  rwa [show algebraMap ℤ CubicEis π.norm = (π.norm.toNat : CubicEis) by rw [← Int.cast_natCast, Int.toNat_of_nonneg hπ]; rfl] at h
private theorem exists_prim_root {p : ℕ} (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩; ∃ g : (ZMod p)ˣ, orderOf g = p - 1 ∧ ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  exact ⟨g, by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units], hg⟩
private def phiGenHom {p : ℕ} {w : ZMod p} (hw : w ^ 2 + w + 1 = 0) : CubicEis →+* ZMod p where
  toFun := phiGen p w
  map_one' := by simp only [phiGen, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
  map_mul' z w' := by simp only [phiGen, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]; linear_combination -(z.im : ZMod p) * (w'.im : ZMod p) * hw
  map_zero' := by simp only [phiGen, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_zero, zero_mul, add_zero]
  map_add' z w' := by simp only [phiGen, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]; ring
private theorem isCubeRoot_chiGen {p : ℕ} {w x : ZMod p} (hx : x ≠ 0) :
    chiGen p w x = 1 ∨ chiGen p w x = QuadraticAlgebra.omega ∨ chiGen p w x = QuadraticAlgebra.omega ^ 2 := by
  unfold chiGen; simp only [hx, ↓reduceIte]; split_ifs <;> simp only [true_or, or_true]
private theorem phiGen_chiGen {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {w : ZMod p} (hw : w ^ 2 + w + 1 = 0) (x : ZMod p) :
    phiGen p w (chiGen p w x) = x ^ ((p - 1) / 3) := by
  have : Fact p.Prime := ⟨hp⟩; have hk_ne : (p - 1) / 3 ≠ 0 := by have := hp.two_le; omega
  have hω : phiGen p w QuadraticAlgebra.omega = w := by simp only [phiGen, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Int.cast_zero, Int.cast_one, zero_add, one_mul]
  by_cases hx : x = 0
  · subst hx; unfold chiGen; simp only [↓reduceIte, zero_pow hk_ne]; exact (phiGenHom hw).map_zero
  · have hcube : (x ^ ((p - 1) / 3)) ^ 3 = 1 := by rw [← pow_mul, show (p - 1) / 3 * 3 = p - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one hx
    have hfac : (x ^ ((p - 1) / 3) - 1) * (x ^ ((p - 1) / 3) - w) * (x ^ ((p - 1) / 3) - w ^ 2) = 0 := by linear_combination hcube + (x ^ ((p - 1) / 3) - 1) * (w - 1 - x ^ ((p - 1) / 3)) * hw
    have hω2 : phiGen p w (QuadraticAlgebra.omega ^ 2) = w ^ 2 := by change phiGenHom hw (_ ^ 2) = _; rw [map_pow]; exact congrArg (· ^ 2) hω
    unfold chiGen; simp only [hx, ↓reduceIte]; split_ifs with h1 h2
    · rw [h1]; exact (phiGenHom hw).map_one
    · rw [h2]; exact hω
    · rw [hω2]; rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1' | h2' <;> [exact absurd (sub_eq_zero.mp h1') h1; exact absurd (sub_eq_zero.mp h2') h2]
      · exact (sub_eq_zero.mp h3).symm
private theorem cubeRoot_inj_phiGen {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {w : ZMod p} (hw : w ^ 2 + w + 1 = 0)
    {u v : CubicEis} (hu : u = 1 ∨ u = QuadraticAlgebra.omega ∨ u = QuadraticAlgebra.omega ^ 2)
    (hv : v = 1 ∨ v = QuadraticAlgebra.omega ∨ v = QuadraticAlgebra.omega ^ 2) (heq : phiGen p w u = phiGen p w v) : u = v := by
  have : Fact p.Prime := ⟨hp⟩
  have h30 : (3 : ZMod p) ≠ 0 := by simpa only [Nat.cast_ofNat] using zmod_prime_ne_zero hp Nat.prime_three (by omega)
  have hw1 : w ≠ 1 := fun h => h30 (by rw [h] at hw; linear_combination hw)
  have hw2 : w ^ 2 ≠ 1 := fun h => hw1 (by linear_combination (w - 1) * hw - w * h)
  have hne : w ^ 2 ≠ w := fun h => hw1 (mul_right_cancel₀ (fun hz : w = 0 => by rw [hz, zero_pow two_ne_zero, add_zero, zero_add] at hw; exact one_ne_zero hw) (by linear_combination h))
  have h1 : phiGen p w 1 = 1 := (phiGenHom hw).map_one
  have hω : phiGen p w QuadraticAlgebra.omega = w := by simp only [phiGen, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Int.cast_zero, Int.cast_one, zero_add, one_mul]
  have hω2 : phiGen p w (QuadraticAlgebra.omega ^ 2) = w ^ 2 := by change phiGenHom hw (_ ^ 2) = _; rw [map_pow]; exact congrArg (· ^ 2) hω
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp only [h1, hω, hω2] at heq <;>
    first | rfl | exact absurd heq.symm hw1 | exact absurd heq hw1 | exact absurd heq.symm hw2 | exact absurd heq hw2 | exact absurd heq.symm hne | exact absurd heq hne
private theorem chiGen_zero {p : ℕ} {w : ZMod p} : chiGen p w 0 = 0 := by unfold chiGen; simp only [↓reduceIte]
private theorem chiGen_one {p : ℕ} (hp : p.Prime) {w : ZMod p} : chiGen p w 1 = 1 := by have : Fact p.Prime := ⟨hp⟩; unfold chiGen; simp only [one_ne_zero, one_pow, ↓reduceIte]
private theorem chiGen_neg_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {w : ZMod p} : chiGen p w (-1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩; have hev : Even ((p - 1) / 3) := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega); exact ⟨(p - 1) / 6, by omega⟩
  unfold chiGen; simp only [neg_ne_zero.mpr one_ne_zero, hev.neg_one_pow, ↓reduceIte]
private theorem chiGen_mul {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {w : ZMod p} (hw : w ^ 2 + w + 1 = 0) (x y : ZMod p) :
    chiGen p w (x * y) = chiGen p w x * chiGen p w y := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0; · rw [hx, zero_mul, chiGen_zero, zero_mul]
  by_cases hy : y = 0; · rw [hy, mul_zero, chiGen_zero, mul_zero]
  refine cubeRoot_inj_phiGen hp hp3 hw (isCubeRoot_chiGen (mul_ne_zero hx hy)) (by rcases isCubeRoot_chiGen hx with h1 | h1 | h1 <;> rcases isCubeRoot_chiGen hy with h2 | h2 | h2 <;> rw [h1, h2] <;> decide) ?_
  change phiGen p w (chiGen p w (x * y)) = phiGenHom hw (chiGen p w x * chiGen p w y); rw [map_mul]
  exact (phiGen_chiGen hp hp3 hw (x * y)).trans (by rw [mul_pow]; exact congrArg₂ (· * ·) (phiGen_chiGen hp hp3 hw x).symm (phiGen_chiGen hp hp3 hw y).symm)
private theorem chiGen_cube {p : ℕ} {w x : ZMod p} (hx : x ≠ 0) : chiGen p w x ^ 3 = 1 := by rcases isCubeRoot_chiGen hx with h | h | h <;> rw [h] <;> decide
private theorem star_chiGen {p : ℕ} {w : ZMod p} (x : ZMod p) : star (chiGen p w x) = chiGen p w x ^ 2 := by
  by_cases hx : x = 0; · rw [hx, chiGen_zero, star_zero, zero_pow two_ne_zero]
  rcases isCubeRoot_chiGen hx with h | h | h <;> rw [h] <;> decide
private theorem chiGen_mul_star {p : ℕ} {w x : ZMod p} (hx : x ≠ 0) : chiGen p w x * star (chiGen p w x) = 1 := by rw [star_chiGen, ← pow_succ', chiGen_cube hx]
private theorem chiGen_inv {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {w x : ZMod p} (hw : w ^ 2 + w + 1 = 0) (hx : x ≠ 0) :
    chiGen p w x⁻¹ = star (chiGen p w x) := by
  have : Fact p.Prime := ⟨hp⟩
  linear_combination star (chiGen p w x) * (by rw [← chiGen_mul hp hp3 hw, inv_mul_cancel₀ hx, chiGen_one hp] : chiGen p w x⁻¹ * chiGen p w x = 1) + chiGen p w x⁻¹ * (chiGen_mul_star hx).symm
private theorem exists_chiGen_ne_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {w : ZMod p} (hw : w ^ 2 + w + 1 = 0) :
    ∃ g : ZMod p, g ≠ 0 ∧ chiGen p w g ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨g, hord, -⟩ := exists_prim_root hp; refine ⟨g, g.ne_zero, fun h => ?_⟩
  have h1 := congrArg (phiGen p w) h; rw [phiGen_chiGen hp hp3 hw, show phiGen p w 1 = 1 from (phiGenHom hw).map_one] at h1
  have := Nat.le_of_dvd (by have := hp.two_le; omega) (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h1) : g ^ ((p - 1) / 3) = 1)); have := hp.two_le; omega
private theorem sum_zmod_eq_zero_of_mul {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {f : ZMod p → R} {g : ZMod p}
    (hg : g ≠ 0) (hmul : ∀ x, f (g * x) = f g * f x) (hinj : ∀ s : R, (f g - 1) * s = 0 → s = 0) : ∑ x : ZMod p, f x = 0 :=
  hinj _ (by rw [sub_mul, one_mul, show f g * ∑ x : ZMod p, f x = ∑ x : ZMod p, f x by
    rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun x _ => (hmul x).symm).trans (Fintype.sum_equiv (Equiv.mulLeft₀ g hg) _ _ fun _ => rfl), sub_self])
private theorem sum_pow_prime_of_cast_eq_zero {R ι : Type*} [CommRing R] {q : ℕ} (hq : q.Prime) (hq0 : (q : R) = 0) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, f i ^ q := by
  have hadd : ∀ x y : R, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
    have hq1 : q = (q - 1) + 1 := by have := hq.pos; omega
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, mul_one]
    conv_lhs => lhs; rw [hq1, Finset.sum_range_succ']
    rw [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, one_mul, ← hq1, Finset.sum_eq_zero fun k hk => by
      obtain ⟨t, ht⟩ := hq.dvd_choose_self (Nat.succ_ne_zero k) (by have := Finset.mem_range.mp hk; have := hq.pos; omega); rw [ht, Nat.cast_mul, hq0, zero_mul, mul_zero], zero_add, add_comm]
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow hq.ne_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
private theorem jacobiSumGen_eq_zmod_sum {p : ℕ} (hp : p.Prime) (w : ZMod p) :
    letI : Fact p.Prime := ⟨hp⟩; jacobiSumGen p w = ∑ x : ZMod p, chiGen p w x * chiGen p w (1 - x) := by
  have : Fact p.Prime := ⟨hp⟩; unfold jacobiSumGen
  exact Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod p)) (fun _ _ => Finset.mem_univ _)
    (fun _ hk₁ _ hk₂ h => by have h1 := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₁), ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₂)] at h1)
    (fun x _ => ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩) (fun _ _ => rfl)
private theorem sum_chiGen_pow {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {w : ZMod p} (hw : w ^ 2 + w + 1 = 0) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    letI : Fact p.Prime := ⟨hp⟩; ∑ x : ZMod p, chiGen p w x ^ k = 0 := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨g, hg0, hχg_ne1⟩ := exists_chiGen_ne_one hp hp3 hw
  refine sum_zmod_eq_zero_of_mul hg0 (fun x => by rw [chiGen_mul hp hp3 hw, mul_pow]) fun s hs => ?_
  have h3s : (3 : CubicEis) * s = 0 := by
    rcases (show chiGen p w g ^ k = QuadraticAlgebra.omega ∨ chiGen p w g ^ k = QuadraticAlgebra.omega ^ 2 by
      rcases isCubeRoot_chiGen hg0 with h | h | h
      · exact absurd h hχg_ne1
      · rcases hk with rfl | rfl <;> [exact Or.inl (by rw [h, pow_one]); exact Or.inr (by rw [h])]
      · rcases hk with rfl | rfl <;> [exact Or.inr (by rw [h, pow_one]); exact Or.inl (by rw [h]; decide)]) with h | h <;> rw [h] at hs
    · linear_combination (QuadraticAlgebra.omega ^ 2 - 1) * hs + s * (show (QuadraticAlgebra.omega ^ 2 - 1) * (QuadraticAlgebra.omega - 1) = (3 : CubicEis) by decide).symm
    · linear_combination (QuadraticAlgebra.omega - 1) * hs + s * (show (QuadraticAlgebra.omega - 1) * (QuadraticAlgebra.omega ^ 2 - 1) = (3 : CubicEis) by decide).symm
  have hre := congrArg QuadraticAlgebra.re h3s; have him := congrArg QuadraticAlgebra.im h3s
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hre him
  ext <;> simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] <;> omega
private theorem coeff_finset_sum {K ι M : Type*} [Semiring K] (s : Finset ι) (f : ι → AddMonoidAlgebra K M) (y : M) :
    (∑ i ∈ s, f i).coeff y = ∑ i ∈ s, (f i).coeff y := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, AddMonoidAlgebra.coeff_zero, zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, add_apply, ih]
private theorem coeff_sum_single {K : Type*} [Semiring K] {p : ℕ} [Fact p.Prime] (f : ZMod p → K) (y : ZMod p) :
    (∑ x : ZMod p, AddMonoidAlgebra.single x (f x)).coeff y = f y := by
  rw [coeff_finset_sum, Finset.sum_eq_single y (fun x _ h => by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h.symm]) (fun h => absurd (Finset.mem_univ y) h), AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

private theorem cubic_gauss_algebra {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {w : ZMod p} (hw : w ^ 2 + w + 1 = 0) :
    letI : Fact p.Prime := ⟨hp⟩
    let G : AddMonoidAlgebra CubicEis (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (chiGen p w x)
    let G' : AddMonoidAlgebra CubicEis (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (star (chiGen p w x))
    let U : AddMonoidAlgebra CubicEis (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (1 : CubicEis)
    jacobiSumGen p w * star (jacobiSumGen p w) = (p : CubicEis) ∧ G * G' = (p : CubicEis) • 1 - U ∧ G ^ 2 = jacobiSumGen p w • G' ∧
    G' ^ 2 = star (jacobiSumGen p w) • G ∧ U * G = 0 ∧ U * G' = 0 ∧ U ^ 2 = (p : CubicEis) • U ∧ ∀ m : ℕ, G ^ (3 * m + 1) = ((p : CubicEis) * jacobiSumGen p w) ^ m • G := by
  have : Fact p.Prime := ⟨hp⟩; set J := jacobiSumGen p w
  have hsum1 : ∑ x : ZMod p, chiGen p w x = 0 := by simpa only [pow_one] using sum_chiGen_pow hp hp3 hw (Or.inl rfl)
  have hsum2 : ∑ x : ZMod p, chiGen p w x ^ 2 = 0 := sum_chiGen_pow hp hp3 hw (Or.inr rfl)
  set G : AddMonoidAlgebra CubicEis (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (chiGen p w x)
  set G' : AddMonoidAlgebra CubicEis (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (star (chiGen p w x))
  set U : AddMonoidAlgebra CubicEis (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (1 : CubicEis)
  have hmul : ∀ f g : ZMod p → CubicEis, (∑ x : ZMod p, AddMonoidAlgebra.single x (f x)) * (∑ y : ZMod p, AddMonoidAlgebra.single y (g y)) = ∑ s : ZMod p, AddMonoidAlgebra.single s (∑ x : ZMod p, f x * g (s - x)) := fun f g => by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, show ∀ x : ZMod p, ∑ y : ZMod p, AddMonoidAlgebra.single x (f x) * AddMonoidAlgebra.single y (g y) = ∑ s : ZMod p, AddMonoidAlgebra.single s (f x * g (s - x)) from fun x =>
      Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => by rw [AddMonoidAlgebra.single_mul_single]; change AddMonoidAlgebra.single (x + y) (f x * g y) = AddMonoidAlgebra.single (x + y) (f x * g (x + y - x)); rw [add_sub_cancel_left]]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => (map_sum (AddMonoidAlgebra.singleAddHom s) _ _).symm
  have hneg : ∀ x : ZMod p, chiGen p w (-x) = chiGen p w x := fun x => by rw [show -x = (-1 : ZMod p) * x by ring, chiGen_mul hp hp3 hw, chiGen_neg_one hp hp3, one_mul]
  have hGG' : G * G' = (p : CubicEis) • 1 - U := by
    rw [hmul]
    have hcoeff : ∀ s : ZMod p, ∑ x : ZMod p, chiGen p w x * star (chiGen p w (s - x)) = (if s = 0 then (p : CubicEis) else 0) - 1 := fun s => by
      by_cases hs : s = 0
      · subst hs; simp only [↓reduceIte, zero_sub, hneg]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), chiGen_zero, zero_mul, zero_add,
          Finset.sum_congr rfl fun x hx => chiGen_mul_star (Finset.ne_of_mem_erase hx), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos, Nat.cast_one]
      · simp only [hs, ↓reduceIte, zero_sub]
        have hstep : ∑ x : ZMod p, chiGen p w x * star (chiGen p w (s - x)) = ∑ u ∈ Finset.univ.erase (0 : ZMod p), chiGen p w (1 + s * u⁻¹) := by
          rw [Fintype.sum_equiv (Equiv.subRight s) _ (fun u => chiGen p w (u + s) * star (chiGen p w (-u))) (fun x => by simp only [Equiv.subRight_apply]; ring_nf), ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), neg_zero, chiGen_zero, star_zero, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun u hu => by have hu0 := Finset.ne_of_mem_erase hu; rw [hneg, ← chiGen_inv hp hp3 hw hu0, ← chiGen_mul hp hp3 hw, add_mul, mul_inv_cancel₀ hu0]
        rw [hstep, Finset.sum_bij (fun (u : ZMod p) _ => 1 + s * u⁻¹) (fun u hu => Finset.mem_erase.mpr ⟨by rw [ne_eq, add_eq_left]; exact mul_ne_zero hs (inv_ne_zero (Finset.ne_of_mem_erase hu)), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => inv_injective (mul_left_cancel₀ hs (add_left_cancel h))) (fun v hv => have hv1 : v - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv); ⟨s * (v - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hs (inv_ne_zero hv1), Finset.mem_univ _⟩, by field_simp [hs, hv1]; ring⟩) (fun _ _ => rfl)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), chiGen_one hp] at hsum1; exact eq_neg_of_add_eq_zero_right hsum1
    simp_rw [hcoeff, AddMonoidAlgebra.single_sub, Finset.sum_sub_distrib]; change (∑ s : ZMod p, AddMonoidAlgebra.single s (if s = 0 then (p : CubicEis) else 0)) - U = _
    congr 1; rw [Finset.sum_eq_single (0 : ZMod p) (fun s _ hs => by simp only [hs, ↓reduceIte, AddMonoidAlgebra.single_zero]) (fun h => absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one]
  have hconv : ∀ s : ZMod p, ∑ x : ZMod p, chiGen p w x * chiGen p w (s - x) = star (chiGen p w s) * J := fun s => by
    by_cases hs : s = 0; · subst hs; rw [chiGen_zero, star_zero, zero_mul]; simpa only [zero_sub, hneg, ← sq] using hsum2
    exact (Fintype.sum_equiv (Equiv.mulLeft₀ s hs) _ _ fun _ => rfl).symm.trans <| (Finset.sum_congr rfl fun u _ => by simp only [Equiv.mulLeft₀_apply]; rw [show s - s * u = s * (1 - u) by ring, chiGen_mul hp hp3 hw, chiGen_mul hp hp3 hw, star_chiGen]; ring : _ = ∑ u : ZMod p, star (chiGen p w s) * (chiGen p w u * chiGen p w (1 - u))).trans (by rw [← Finset.mul_sum, ← jacobiSumGen_eq_zmod_sum hp])
  have hG2 : G ^ 2 = J • G' := by rw [sq, hmul, Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hconv s, mul_comm, AddMonoidAlgebra.smul_single']
  have hG'2 : G' ^ 2 = star J • G := by rw [sq, hmul, Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [AddMonoidAlgebra.smul_single', show ∑ x : ZMod p, star (chiGen p w x) * star (chiGen p w (s - x)) = star (∑ x : ZMod p, chiGen p w x * chiGen p w (s - x)) by rw [star_sum]; exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, ← star_mul], hconv s, star_mul, star_star]
  have hU2 : U ^ 2 = (p : CubicEis) • U := by rw [sq, hmul, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, AddMonoidAlgebra.smul_single', mul_one]
  have hUG : U * G = 0 := by rw [hmul]; exact Finset.sum_eq_zero fun s _ => by rw [show ∑ x : ZMod p, (1 : CubicEis) * chiGen p w (s - x) = 0 by simp only [one_mul]; exact (Fintype.sum_equiv (Equiv.subLeft s) _ _ fun _ => rfl).trans hsum1, AddMonoidAlgebra.single_zero]
  have hUG' : U * G' = 0 := by rw [hmul]; exact Finset.sum_eq_zero fun s _ => by rw [show ∑ x : ZMod p, (1 : CubicEis) * star (chiGen p w (s - x)) = 0 by simp only [one_mul, star_chiGen]; exact (Fintype.sum_equiv (Equiv.subLeft s) _ _ fun _ => rfl).trans hsum2, AddMonoidAlgebra.single_zero]
  have hJnorm : J * star J = (p : CubicEis) := by
    set E : AddMonoidAlgebra CubicEis (ZMod p) := (p : CubicEis) • 1 - U
    have hE : (J * star J) • E = (p : CubicEis) • E := (by rw [← hGG', mul_comm G G', ← smul_mul_smul_comm, ← hG2, ← hG'2]; ring : (J * star J) • E = (G * G') ^ 2).trans <| by simp only [E]; rw [hGG', sq, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc, one_mul, one_mul, mul_one, ← sq U, hU2, smul_sub, smul_smul]; abel
    have hc1 : E.coeff 1 = -1 := by simp only [E, AddMonoidAlgebra.coeff_sub, sub_apply, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne one_ne_zero, smul_zero, zero_sub]; rw [show U.coeff 1 = 1 from coeff_sum_single (fun _ => (1 : CubicEis)) 1]
    have h := congrArg (fun x : AddMonoidAlgebra CubicEis (ZMod p) => x.coeff 1) hE; simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hc1, mul_neg_one, neg_inj] at h; exact h
  have hG4 : G ^ 3 * G = ((p : CubicEis) * J) • G := by rw [show G ^ 3 * G = G ^ 2 * G * G by ring, hG2, smul_mul_assoc, mul_comm G' G, hGG', smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, hUG, sub_zero, smul_smul, mul_comm]
  refine ⟨hJnorm, hGG', hG2, hG'2, hUG, hUG', hU2, fun m => ?_⟩
  induction m with | zero => rw [mul_zero, zero_add, pow_one, pow_zero, one_smul] | succ m ih => rw [show 3 * (m + 1) + 1 = 3 + (3 * m + 1) by omega, pow_add, ih, mul_smul_comm, hG4, smul_smul, ← pow_succ]

private theorem jacobiSumGen_prim_and_norm {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {w : ZMod p} (hw : w ^ 2 + w + 1 = 0) :
    isPrimary (jacobiSumGen p w) ∧ (jacobiSumGen p w).norm = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hJnorm : (jacobiSumGen p w).norm = (p : ℤ) := by have h := congrArg QuadraticAlgebra.re (cubic_gauss_algebra hp hp3 hw).1; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_natCast] at h; rw [eis_norm_eq]; linarith
  have hsum1 : ∑ x : ZMod p, chiGen p w x = 0 := by simpa only [pow_one] using sum_chiGen_pow hp hp3 hw (Or.inl rfl)
  have hJp : jacobiSumGen p w + (p : CubicEis) = ∑ x : ZMod p, (chiGen p w x - 1) * (chiGen p w (1 - x) - 1) := by
    rw [jacobiSumGen_eq_zmod_sum hp]; simp_rw [sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [hsum1, show ∑ x : ZMod p, chiGen p w (1 - x) = 0 from (Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p)) _ _ fun _ => rfl).trans hsum1]; ring
  obtain ⟨⟨c₁, hc1⟩, ⟨c₂, hc2⟩⟩ : 3 ∣ (jacobiSumGen p w + (p : CubicEis)).re ∧ 3 ∣ (jacobiSumGen p w + (p : CubicEis)).im := by
    rw [hJp]; refine Finset.sum_induction _ (fun z : CubicEis => 3 ∣ z.re ∧ 3 ∣ z.im) (fun _ _ ⟨a1, a2⟩ ⟨b1, b2⟩ => ⟨by rw [QuadraticAlgebra.re_add]; exact dvd_add a1 b1, by rw [QuadraticAlgebra.im_add]; exact dvd_add a2 b2⟩) ⟨dvd_zero 3, dvd_zero 3⟩ fun x _ => ?_
    by_cases hx0 : x = 0; · subst hx0; rw [sub_zero, chiGen_one hp, sub_self, mul_zero]; exact ⟨dvd_zero 3, dvd_zero 3⟩
    by_cases hx1 : x = 1; · subst hx1; rw [chiGen_one hp, sub_self, zero_mul]; exact ⟨dvd_zero 3, dvd_zero 3⟩
    rcases isCubeRoot_chiGen hx0 with h1 | h1 | h1 <;> rcases isCubeRoot_chiGen (sub_ne_zero.mpr (Ne.symm hx1)) with h2 | h2 | h2 <;> rw [h1, h2] <;> decide
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, add_zero] at hc1 hc2; exact ⟨⟨by omega, ⟨c₂, hc2⟩⟩, hJnorm⟩

/-- Every prime `p ≡ 1 [MOD 3]` is the norm of a primary Eisenstein integer `π : CubicEis` (Cauchy–Jacobi construction). -/
theorem prime_exists_primary_eisenstein {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ π : CubicEis, isPrimary π ∧ π.norm = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨g, hord, -⟩ := exists_prim_root hp; set w : ZMod p := ((g ^ ((p - 1) / 3) : (ZMod p)ˣ) : ZMod p)
  have hw1 : w ≠ 1 := fun h => by have := Nat.le_of_dvd (by have := hp.two_le; omega) (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa only [Units.val_one] using h) : g ^ ((p - 1) / 3) = 1)); have := hp.two_le; omega
  have hw3 : w ^ 3 = 1 := by rw [show w ^ 3 = ((g ^ ((p - 1) / 3 * 3) : (ZMod p)ˣ) : ZMod p) by rw [pow_mul, Units.val_pow_eq_pow_val], show (p - 1) / 3 * 3 = p - 1 by omega, ← hord, pow_orderOf_eq_one, Units.val_one]
  exact ⟨jacobiSumGen p w, jacobiSumGen_prim_and_norm hp hp3 ((mul_eq_zero.mp (by linear_combination hw3 : (w - 1) * (w ^ 2 + w + 1) = 0)).resolve_left (sub_ne_zero.mpr hw1))⟩

private theorem π_im_ne_zero_zmod {π : CubicEis} (hp : π.norm.toNat.Prime) (hπ : 0 ≤ π.norm) : (π.im : ZMod π.norm.toNat) ≠ 0 := by
  have : Fact π.norm.toNat.Prime := ⟨hp⟩; intro h0; obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hnorm : π.re ^ 2 - π.re * π.im + π.im ^ 2 = (π.norm.toNat : ℤ) := by rw [← eis_norm_eq, Int.toNat_of_nonneg hπ]
  obtain ⟨j, hj⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2) (⟨1 + π.re * k - (π.norm.toNat : ℤ) * k ^ 2, by rw [hk] at hnorm; linear_combination hnorm⟩ : (π.norm.toNat : ℤ) ∣ π.re ^ 2)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨j ^ 2 - j * k + k ^ 2, (mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) (by rw [hj, hk] at hnorm; linear_combination hnorm : (π.norm.toNat : ℤ) * ((π.norm.toNat : ℤ) * (j ^ 2 - j * k + k ^ 2)) = (π.norm.toNat : ℤ) * 1)).symm⟩)
private theorem omegaPi_quad {π : CubicEis} (hp : π.norm.toNat.Prime) (hπ : 0 ≤ π.norm) : omegaPi π ^ 2 + omegaPi π + 1 = 0 := by
  have : Fact π.norm.toNat.Prime := ⟨hp⟩
  have hnorm0 : (π.re : ZMod π.norm.toNat) ^ 2 - π.re * π.im + π.im ^ 2 = 0 := by have h0 : ((π.re ^ 2 - π.re * π.im + π.im ^ 2 : ℤ) : ZMod π.norm.toNat) = 0 := by rw [← eis_norm_eq]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨1, by omega⟩
                                                                                  push_cast at h0; exact h0
  dsimp only [omegaPi]; field_simp [π_im_ne_zero_zmod hp hπ]; linear_combination hnorm0
/-- Multiplicativity of `phiPi π`. -/
theorem phiPi_mul {π : CubicEis} (hp : π.norm.toNat.Prime) (hπ : 0 ≤ π.norm) (z w : CubicEis) : phiPi π (z * w) = phiPi π z * phiPi π w := (phiGenHom (omegaPi_quad hp hπ)).map_mul z w
/-- Fundamental congruence `phiPi π (chiPi π x) = x ^ ((p - 1) / 3)`. -/
theorem phiPi_chiPi {π : CubicEis} (hp : π.norm.toNat.Prime) (hp3 : π.norm.toNat % 3 = 1) (hπ : 0 ≤ π.norm) (x : ZMod π.norm.toNat) : phiPi π (chiPi π x) = x ^ ((π.norm.toNat - 1) / 3) := phiGen_chiGen hp hp3 (omegaPi_quad hp hπ) x
/-- Multiplicativity of the canonical cubic character `chiPi π`. -/
theorem chiPi_mul {π : CubicEis} (hp : π.norm.toNat.Prime) (hp3 : π.norm.toNat % 3 = 1) (hπ : 0 ≤ π.norm) (x y : ZMod π.norm.toNat) : chiPi π (x * y) = chiPi π x * chiPi π y := chiGen_mul hp hp3 (omegaPi_quad hp hπ) x y
/-- Every nonzero value of `chiPi π` is a cube root of unity. -/
theorem chiPi_cube {π : CubicEis} {x : ZMod π.norm.toNat} (hx : x ≠ 0) : chiPi π x ^ 3 = 1 := chiGen_cube hx

/-- Kernel characterization of `phiPi π`: `phiPi π z = 0 ↔ π ∣ z`. -/
theorem phiPi_eq_zero_iff_dvd {p : ℕ} (hp : p.Prime) {π : CubicEis} (hπ : π.norm = (p : ℤ)) (z : CubicEis) : phiPi π z = 0 ↔ π ∣ z := by
  obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; have : Fact π.norm.toNat.Prime := ⟨hp⟩; have hb0 := π_im_ne_zero_zmod hp hπ0
  refine ⟨fun hu => ?_, fun ⟨w, hw⟩ => by rw [hw, phiPi_mul hp hπ0, show phiPi π π = 0 by simp only [phiPi, omegaPi]; field_simp [hb0]; ring, zero_mul]⟩
  have hrel : (z.re : ZMod π.norm.toNat) * π.im = z.im * π.re := by simp only [phiPi, omegaPi] at hu; field_simp [hb0] at hu; linear_combination hu
  have him : ((z * star π).im : ZMod π.norm.toNat) = 0 := by simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]; linear_combination -hrel
  have hre : ((z * star π).re : ZMod π.norm.toNat) = 0 := by
    have hnorm0 : (π.re : ZMod π.norm.toNat) ^ 2 - π.re * π.im + π.im ^ 2 = 0 := by have hq := omegaPi_quad hp hπ0; dsimp only [omegaPi] at hq; field_simp [hb0] at hq; linear_combination hq
    refine mul_left_cancel₀ hb0 ?_; simp only [mul_zero, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]; linear_combination (π.re - π.im : ZMod π.norm.toNat) * hrel + (z.im : ZMod π.norm.toNat) * hnorm0
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre; obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him
  refine ⟨⟨a, b⟩, ?_⟩; have hsp := norm_eq_mul_star hπ0; have hr0 : (π.norm.toNat : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmul := congrArg (· * π) (show z * star π = (π * ⟨a, b⟩) * star π by rw [mul_right_comm, ← hsp]; ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, ha, hb] <;> ring)
  rw [mul_assoc, mul_assoc, mul_comm (star π) π, ← hsp] at hmul
  exact QuadraticAlgebra.ext (mul_right_cancel₀ hr0 (by simpa only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, mul_zero, add_zero] using congrArg QuadraticAlgebra.re hmul))
    (mul_right_cancel₀ hr0 (by simpa only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, mul_zero, zero_add, add_zero] using congrArg QuadraticAlgebra.im hmul))

/-- Cubic residuacity criterion: for `x ≠ 0`, `chiPi π x = 1 ↔ ∃ y, y ^ 3 = x`. -/
theorem chiPi_eq_one_iff {π : CubicEis} (hp : π.norm.toNat.Prime) (hp3 : π.norm.toNat % 3 = 1)
    {x : ZMod π.norm.toNat} (hx : x ≠ 0) : chiPi π x = 1 ↔ ∃ y : ZMod π.norm.toNat, y ^ 3 = x := by
  have : Fact π.norm.toNat.Prime := ⟨hp⟩; have hp7 : 7 ≤ π.norm.toNat := by have := hp.two_le; have h4 : π.norm.toNat ≠ 4 := fun h => absurd (h ▸ hp) (by decide); omega
  have h1iff : chiPi π x = 1 ↔ x ^ ((π.norm.toNat - 1) / 3) = 1 := by
    unfold chiPi; simp only [hx, ↓reduceIte]; split_ifs with h1 h2 <;> [exact ⟨fun _ => h1, fun _ => rfl⟩; exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩; exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩]
  rw [h1iff]; refine ⟨fun h => ?_, fun ⟨y, hy⟩ => by rw [← hy, ← pow_mul, show 3 * ((π.norm.toNat - 1) / 3) = π.norm.toNat - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one fun h0 => hx (by rw [← hy, h0, zero_pow (by decide)])⟩
  obtain ⟨g, hord, hg⟩ := exists_prim_root hp; obtain ⟨e, he⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx)); dsimp only at he
  obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_right (by omega : (π.norm.toNat - 1) / 3 ≠ 0)).mp (show 3 * ((π.norm.toNat - 1) / 3) ∣ e * ((π.norm.toNat - 1) / 3) by
    rw [show 3 * ((π.norm.toNat - 1) / 3) = orderOf g by rw [hord]; omega]
    exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, he]; exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]; exact h)))
  exact ⟨((g ^ c : (ZMod π.norm.toNat)ˣ) : ZMod π.norm.toNat), by rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← hc, he]; rfl⟩

/-- **Norm of the cubic Jacobi sum**: `cubicJacobiSum π * star (cubicJacobiSum π) = p`. -/
theorem cubicJacobiSum_mul_star {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {π : CubicEis} (hπ : π.norm = (p : ℤ)) : cubicJacobiSum π * star (cubicJacobiSum π) = (p : CubicEis) := by
  obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; exact (cubic_gauss_algebra hp hp3 (omegaPi_quad hp hπ0)).1
/-- **Exact evaluation of the cubic Jacobi sum**: for primary `π` of prime norm `p ≡ 1 [MOD 3]`, `cubicJacobiSum π = +π`. -/
theorem cubicJacobiSum_eq_primary {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {π : CubicEis} (hπ : π.norm = (p : ℤ)) (hprim : isPrimary π) : cubicJacobiSum π = π := by
  obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; have : Fact π.norm.toNat.Prime := ⟨hp⟩; have hq := omegaPi_quad hp hπ0
  have hJ : isPrimary (cubicJacobiSum π) ∧ (cubicJacobiSum π).norm = (π.norm.toNat : ℤ) := jacobiSumGen_prim_and_norm hp hp3 hq
  have hp7 : 7 ≤ π.norm.toNat := by have := hp.two_le; have h4 : π.norm.toNat ≠ 4 := fun h => absurd (h ▸ hp) (by decide); omega
  have hsum_pow : ∀ d : ℕ, 0 < d → d < π.norm.toNat - 1 → ∑ x : ZMod π.norm.toNat, x ^ d = 0 := fun d hd0 hdlt => by
    obtain ⟨g, hord, -⟩ := exists_prim_root hp; exact sum_zmod_eq_zero_of_mul g.ne_zero (fun x => mul_pow _ x d) fun _ hs => (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr fun h => by have := Nat.le_of_dvd hd0 (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h) : g ^ d = 1)); omega)
  have hphiJ : phiPi π (cubicJacobiSum π) = 0 := by
    change phiGenHom hq (jacobiSumGen π.norm.toNat (omegaPi π)) = 0; rw [jacobiSumGen_eq_zmod_sum hp, map_sum]; set k := (π.norm.toNat - 1) / 3
    simp_rw [show ∀ x : ZMod π.norm.toNat, phiGenHom hq (chiGen π.norm.toNat (omegaPi π) x * chiGen π.norm.toNat (omegaPi π) (1 - x)) = x ^ k * (1 - x) ^ k from fun x => by rw [map_mul]; exact congrArg₂ (· * ·) (phiGen_chiGen hp hp3 hq x) (phiGen_chiGen hp hp3 hq (1 - x)),
      show ∀ x : ZMod π.norm.toNat, x ^ k * (1 - x) ^ k = ∑ j ∈ Finset.range (k + 1), ((-1 : ZMod π.norm.toNat) ^ j * (k.choose j : ZMod π.norm.toNat)) * x ^ (k + j) from fun x => by
        rw [show (1 - x : ZMod π.norm.toNat) = -x + 1 by ring, add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, show (-x : ZMod π.norm.toNat) ^ j = (-1 : ZMod π.norm.toNat) ^ j * x ^ j by rw [← mul_pow, neg_one_mul], pow_add]; ring]
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j hj => by rw [← Finset.mul_sum, hsum_pow (k + j) (by dsimp only [k]; omega) (by have := Finset.mem_range.mp hj; dsimp only [k] at *; omega), mul_zero]
  refine (primary_norm_prime_eq_or_star hp hJ.1 hJ.2 hprim hπ).resolve_right fun h => ?_
  rw [h, show phiPi π (star π) = ((2 * π.re - π.im : ℤ) : ZMod π.norm.toNat) by simp only [phiPi, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, omegaPi, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_one]; field_simp [π_im_ne_zero_zmod hp hπ0]; ring] at hphiJ; push_cast at hphiJ
  have h4 : (((2 * π.re - π.im) ^ 2 + 3 * π.im ^ 2 : ℤ) : ZMod π.norm.toNat) = 0 := by rw [← four_mul_norm_eq]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨4, by omega⟩
  push_cast at h4; rw [hphiJ, zero_pow two_ne_zero, zero_add] at h4; exact pow_ne_zero 2 (π_im_ne_zero_zmod hp hπ0) ((mul_eq_zero.mp h4).resolve_left (by simpa only [Nat.cast_ofNat] using zmod_prime_ne_zero hp Nat.prime_three (by omega)))

/-! ### Block 3 — Eisenstein cubic reciprocity (split & inert), Williams (1976), and Gauss–Jacobi `2` & `3` -/

private noncomputable def liftAlgHom {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} (f : A →+* B) : AddMonoidAlgebra A (ZMod p) →+* AddMonoidAlgebra B (ZMod p) :=
  AddMonoidAlgebra.liftNCRingHom ((AddMonoidAlgebra.singleZeroRingHom (R := B) (M := ZMod p)).comp f) (AddMonoidAlgebra.of B (ZMod p)) (fun _ _ => Commute.all _ _)
private theorem liftAlgHom_single {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} (f : A →+* B) (x : ZMod p) (a : A) : liftAlgHom f (AddMonoidAlgebra.single x a) = AddMonoidAlgebra.single x (f a) := by
  dsimp only [liftAlgHom]; rw [AddMonoidAlgebra.liftNCRingHom_single]; change AddMonoidAlgebra.single 0 (f a) * AddMonoidAlgebra.single x 1 = _; rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
private theorem liftAlgHom_smul {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} (f : A →+* B) (z : A) (g : AddMonoidAlgebra A (ZMod p)) : liftAlgHom f (z • g) = f z • liftAlgHom f g := by
  rw [show z • g = AddMonoidAlgebra.single (0 : ZMod p) z * g by conv_lhs => rw [← one_mul g, ← smul_mul_assoc, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one],
    map_mul, liftAlgHom_single, show AddMonoidAlgebra.single (0 : ZMod p) (f z) * liftAlgHom f g = f z • liftAlgHom f g by conv_rhs => rw [← one_mul (liftAlgHom f g), ← smul_mul_assoc, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one]]
private theorem liftAlgHom_coeff {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} [Fact p.Prime] (f : A →+* B) (g : AddMonoidAlgebra A (ZMod p)) (y : ZMod p) : (liftAlgHom f g).coeff y = f (g.coeff y) := by
  conv_lhs => rw [show g = ∑ x : ZMod p, AddMonoidAlgebra.single x (g.coeff x) from AddMonoidAlgebra.coeff_injective (Finsupp.ext fun z => (coeff_sum_single (fun x => g.coeff x) z).symm), map_sum]
  rw [Finset.sum_congr rfl fun x _ => liftAlgHom_single f x (g.coeff x), coeff_sum_single]
private theorem natCast_eq_zero_alg {B : Type*} [CommRing B] {p q : ℕ} (hq0 : (q : B) = 0) : (q : AddMonoidAlgebra B (ZMod p)) = 0 :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m => by rw [AddMonoidAlgebra.coeff_natCast, hq0, Finsupp.single_zero, AddMonoidAlgebra.coeff_zero])
private theorem sum_single_pow_prime_pow {B : Type*} [CommRing B] {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hq0 : (q : B) = 0) (c : ZMod p → B) :
    ∀ k : ℕ, (∑ x : ZMod p, AddMonoidAlgebra.single x (c x)) ^ (q ^ k) = ∑ x : ZMod p, AddMonoidAlgebra.single ((q : ZMod p) ^ k * x) (c x ^ (q ^ k))
  | 0 => by simp only [pow_zero, pow_one, one_mul]
  | k + 1 => by rw [pow_succ, pow_mul, sum_single_pow_prime_pow hq hq0 c k, sum_pow_prime_of_cast_eq_zero hq (natCast_eq_zero_alg hq0)]; exact Finset.sum_congr rfl fun x _ => by rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul, ← mul_assoc, mul_comm (q : ZMod p), ← pow_succ, ← pow_mul, ← pow_succ]

private theorem gauss_frob_identity {B : Type*} [CommRing B] {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p % 3 = 1) (hpq : p ≠ q)
    (hqk : q ^ k % 3 = 1) {π : CubicEis} (hπ : π.norm = (p : ℤ)) (hπp : isPrimary π) (f : CubicEis →+* B) (hq0 : (q : B) = 0)
    (hfrob : ∀ x : ZMod π.norm.toNat, f (chiPi π x) ^ (q ^ k) = f (chiPi π x)) :
    f (chiPi π ((q : ZMod π.norm.toNat) ^ k)⁻¹) = ((π.norm.toNat : B) * f π) ^ ((q ^ k - 1) / 3) := by
  obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; have : Fact π.norm.toNat.Prime := ⟨hp⟩; have hπq := omegaPi_quad hp hπ0
  set G : AddMonoidAlgebra B (ZMod π.norm.toNat) := ∑ x : ZMod π.norm.toNat, AddMonoidAlgebra.single x (f (chiPi π x))
  have hG_alg : G ^ (q ^ k) = ((π.norm.toNat : B) * f π) ^ ((q ^ k - 1) / 3) • G := by
    have h := congrArg (liftAlgHom f) ((cubic_gauss_algebra hp hp3 hπq).2.2.2.2.2.2.2 ((q ^ k - 1) / 3))
    rwa [map_pow, liftAlgHom_smul, show liftAlgHom f (∑ x : ZMod π.norm.toNat, AddMonoidAlgebra.single x (chiGen π.norm.toNat (omegaPi π) x)) = G by rw [map_sum]; exact Finset.sum_congr rfl fun x _ => liftAlgHom_single f x _,
      show 3 * ((q ^ k - 1) / 3) + 1 = q ^ k by omega, show jacobiSumGen π.norm.toNat (omegaPi π) = π from cubicJacobiSum_eq_primary hp hp3 hπ hπp, map_pow, map_mul, map_natCast] at h
  have hqk0 : (q : ZMod π.norm.toNat) ^ k ≠ 0 := pow_ne_zero k (zmod_prime_ne_zero hp hq hpq)
  have hG_frob : G ^ (q ^ k) = f (chiPi π ((q : ZMod π.norm.toNat) ^ k)⁻¹) • G :=
    ((sum_single_pow_prime_pow hq hq0 (fun x => f (chiPi π x)) k).trans (Finset.sum_congr rfl fun x _ => by rw [hfrob x])).trans <|
      (Fintype.sum_equiv (Equiv.mulLeft₀ _ hqk0) _ (fun y => AddMonoidAlgebra.single y (f (chiPi π (((q : ZMod π.norm.toNat) ^ k)⁻¹ * y)))) fun x => by simp only [Equiv.mulLeft₀_apply, inv_mul_cancel_left₀ hqk0]).trans
        (by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [chiPi_mul hp hp3 hπ0, map_mul, AddMonoidAlgebra.smul_single'])
  have h := congrArg (fun g : AddMonoidAlgebra B (ZMod π.norm.toNat) => g.coeff 1) (hG_frob.symm.trans hG_alg)
  change f _ * G.coeff 1 = _ * G.coeff 1 at h; rwa [coeff_sum_single (fun x => f (chiPi π x)) 1, show chiPi π 1 = 1 from chiGen_one hp, map_one, mul_one, mul_one] at h
private theorem reciprocity_half {π θ : CubicEis} (hp : π.norm.toNat.Prime) (hq : θ.norm.toNat.Prime) (hpq : π.norm.toNat ≠ θ.norm.toNat)
    (hp3 : π.norm.toNat % 3 = 1) (hq3 : θ.norm.toNat % 3 = 1) (hπ0 : 0 ≤ π.norm) (hθ0 : 0 ≤ θ.norm) (hπp : isPrimary π) :
    chiPi π (θ.norm.toNat : ZMod π.norm.toNat) = cubicRes θ π * star (cubicRes θ (star π)) := by
  have : Fact π.norm.toNat.Prime := ⟨hp⟩; have : Fact θ.norm.toNat.Prime := ⟨hq⟩; have hπq := omegaPi_quad hp hπ0; have hθq := omegaPi_quad hq hθ0
  let φ := phiGenHom hθq; have hq0_p := zmod_prime_ne_zero hp hq hpq; have hp0_q := zmod_prime_ne_zero hq hp hpq.symm
  have hscalar := gauss_frob_identity (k := 1) hp hq hp3 hpq (by simpa only [pow_one] using hq3) (Int.toNat_of_nonneg hπ0).symm hπp φ (ZMod.natCast_self _) (fun x => by rw [pow_one]; exact ZMod.pow_card _)
  rw [pow_one, pow_one, show chiPi π (θ.norm.toNat : ZMod π.norm.toNat)⁻¹ = star (chiPi π _) from chiGen_inv hp hp3 hπq hq0_p] at hscalar
  have hpq_eq : (π.norm.toNat : ZMod θ.norm.toNat) = φ π * φ (star π) := by have h1 := congrArg φ (norm_eq_mul_star hπ0); rwa [map_natCast, map_mul] at h1
  have hRHS : ((π.norm.toNat : ZMod θ.norm.toNat) * φ π) ^ ((θ.norm.toNat - 1) / 3) = φ (star (cubicRes θ π) * cubicRes θ (star π)) := by
    rw [hpq_eq, map_mul]; unfold cubicRes; rw [show star (chiPi θ (phiPi θ π)) = chiPi θ (phiPi θ π) ^ 2 from star_chiGen _, map_pow]
    change _ = (phiPi θ (chiPi θ (φ π))) ^ 2 * phiPi θ (chiPi θ (φ (star π))); rw [phiPi_chiPi hq hq3 hθ0, phiPi_chiPi hq hq3 hθ0]; ring
  have hstar_in : ∀ {u : CubicEis}, (u = 1 ∨ u = QuadraticAlgebra.omega ∨ u = QuadraticAlgebra.omega ^ 2) → star u = 1 ∨ star u = QuadraticAlgebra.omega ∨ star u = QuadraticAlgebra.omega ^ 2 := fun hu => by rcases hu with rfl | rfl | rfl <;> decide
  have hprod_in : ∀ {u v : CubicEis}, (u = 1 ∨ u = QuadraticAlgebra.omega ∨ u = QuadraticAlgebra.omega ^ 2) → (v = 1 ∨ v = QuadraticAlgebra.omega ∨ v = QuadraticAlgebra.omega ^ 2) → u * v = 1 ∨ u * v = QuadraticAlgebra.omega ∨ u * v = QuadraticAlgebra.omega ^ 2 := fun hu hv => by rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
  have hφπ0 : φ π ≠ 0 := fun h => hp0_q (by rw [hpq_eq, h, zero_mul]); have hφπs0 : φ (star π) ≠ 0 := fun h => hp0_q (by rw [hpq_eq, h, mul_zero])
  have hfinal := congrArg star (cubeRoot_inj_phiGen hq hq3 hθq (hstar_in (isCubeRoot_chiGen hq0_p)) (hprod_in (hstar_in (isCubeRoot_chiGen hφπ0)) (isCubeRoot_chiGen hφπs0)) (hscalar.trans hRHS))
  rwa [star_star, star_mul, star_star, mul_comm] at hfinal

/-- **Eisenstein's Cubic Reciprocity Law (split case)**: for primary Eisenstein primes `π, θ` of distinct rational prime norms `p, q ≡ 1 [MOD 3]`, `(θ / π)₃ = (π / θ)₃`. -/
theorem eisenstein_cubic_reciprocity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) {π θ : CubicEis} (hπ : π.norm = (p : ℤ)) (hθ : θ.norm = (q : ℤ)) (hπp : isPrimary π) (hθp : isPrimary θ) :
    cubicRes π θ = cubicRes θ π := by
  obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; obtain ⟨rfl, hθ0⟩ : q = θ.norm.toNat ∧ 0 ≤ θ.norm := ⟨by omega, by omega⟩
  have hsplit : ∀ {α β : CubicEis} (hα : α.norm.toNat.Prime) (hβ : β.norm.toNat.Prime) (hne : α.norm.toNat ≠ β.norm.toNat) (hα3 : α.norm.toNat % 3 = 1) (hα0 : 0 ≤ α.norm) (hβ0 : 0 ≤ β.norm),
      chiPi α (β.norm.toNat : ZMod α.norm.toNat) = cubicRes α β * cubicRes α (star β) ∧ phiPi α β ≠ 0 ∧ phiPi α (star β) ≠ 0 := fun {α β} hα hβ hne hα3 hα0 hβ0 => by
    have hφβ : (β.norm.toNat : ZMod α.norm.toNat) = phiPi α β * phiPi α (star β) := by have h1 := congrArg (phiGenHom (omegaPi_quad hα hα0)) (norm_eq_mul_star hβ0); rwa [map_natCast, map_mul] at h1
    have hβ0_α := zmod_prime_ne_zero hα hβ hne; exact ⟨by unfold cubicRes; rw [← chiPi_mul hα hα3 hα0, ← hφβ], fun h => hβ0_α (by rw [hφβ, h, zero_mul]), fun h => hβ0_α (by rw [hφβ, h, mul_zero])⟩
  obtain ⟨h1, hθ1, hθ2⟩ := hsplit hp hq hpq hp3 hπ0 hθ0; obtain ⟨h2, hπ1, hπ2⟩ := hsplit hq hp hpq.symm hq3 hθ0 hπ0
  have hE1 := h1.symm.trans (reciprocity_half hp hq hpq hp3 hq3 hπ0 hθ0 hπp); have hE2 := h2.symm.trans (reciprocity_half hq hp hpq.symm hq3 hp3 hθ0 hπ0 hθp)
  have hB : cubicRes π (star θ) * star (cubicRes π (star θ)) = 1 := chiGen_mul_star hθ2; have hD : cubicRes θ (star π) * star (cubicRes θ (star π)) = 1 := chiGen_mul_star hπ2
  have hA3 : cubicRes π θ ^ 3 = 1 := chiPi_cube hθ1; have hC3 : cubicRes θ π ^ 3 = 1 := chiPi_cube hπ1
  have hsq : cubicRes π θ ^ 2 = cubicRes θ π ^ 2 := by linear_combination congrArg₂ (· * ·) hE1 hE2.symm - cubicRes π θ ^ 2 * hB + cubicRes θ π ^ 2 * hD
  calc cubicRes π θ = (cubicRes π θ ^ 2) ^ 2 := by rw [show (cubicRes π θ ^ 2) ^ 2 = cubicRes π θ ^ 3 * cubicRes π θ by ring, hA3, one_mul]
    _ = cubicRes θ π := by rw [hsq, show (cubicRes θ π ^ 2) ^ 2 = cubicRes θ π ^ 3 * cubicRes θ π by ring, hC3, one_mul]

/-- **Williams's Rational Cubic Reciprocity Law (1976)**: for distinct primes `p, q ≡ 1 [MOD 3]` with `4 p = L₁² + 27 M₁²` and `4 q = L₂² + 27 M₂²`, `q` is a cube mod `p` iff `(L₁ M₂ - M₁ L₂) / (L₁ M₂ + M₁ L₂)` is a cube mod `q`. -/
theorem williams_rational_cubic_reciprocity {p q L₁ M₁ L₂ M₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (h1 : 4 * p = L₁ ^ 2 + 27 * M₁ ^ 2) (h2 : 4 * q = L₂ ^ 2 + 27 * M₂ ^ 2) :
    (∃ y : ZMod p, y ^ 3 = (q : ZMod p)) ↔ (∃ y : ZMod q, y ^ 3 * ((L₁ : ZMod q) * M₂ + (M₁ : ZMod q) * L₂) = (L₁ : ZMod q) * M₂ - (M₁ : ZMod q) * L₂) := by
  obtain ⟨π, hπp, hπn⟩ := prime_exists_primary_eisenstein hp hp3; obtain ⟨θ, hθp, hθn⟩ := prime_exists_primary_eisenstein hq hq3
  obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; obtain ⟨rfl, hθ0⟩ : q = θ.norm.toNat ∧ 0 ≤ θ.norm := ⟨by omega, by omega⟩
  have : Fact π.norm.toNat.Prime := ⟨hp⟩; have : Fact θ.norm.toNat.Prime := ⟨hq⟩; have hq0_p := zmod_prime_ne_zero hp hq hpq; have hp0_q := zmod_prime_ne_zero hq hp hpq.symm
  have hp_split : (π.norm.toNat : ZMod θ.norm.toNat) = phiPi θ π * phiPi θ (star π) := by have h' := congrArg (phiGenHom (omegaPi_quad hq hθ0)) (norm_eq_mul_star hπ0); rwa [map_natCast, map_mul] at h'
  have hφ1 : phiPi θ π ≠ 0 := fun h => hp0_q (by rw [hp_split, h, zero_mul]); have hφ2 : phiPi θ (star π) ≠ 0 := fun h => hp0_q (by rw [hp_split, h, mul_zero])
  have hstep1 : (∃ y : ZMod π.norm.toNat, y ^ 3 = (θ.norm.toNat : ZMod π.norm.toNat)) ↔ ∃ y : ZMod θ.norm.toNat, y ^ 3 * phiPi θ (star π) = phiPi θ π := by
    rw [← chiPi_eq_one_iff hp hp3 hq0_p, reciprocity_half hp hq hpq hp3 hq3 hπ0 hθ0 hπp,
      show cubicRes θ π * star (cubicRes θ (star π)) = 1 ↔ chiPi θ (phiPi θ π * (phiPi θ (star π))⁻¹) = 1 by rw [chiPi_mul hq hq3 hθ0, show chiPi θ (phiPi θ (star π))⁻¹ = star (chiPi θ _) from chiGen_inv hq hq3 (omegaPi_quad hq hθ0) hφ2]; rfl,
      chiPi_eq_one_iff hq hq3 (mul_ne_zero hφ1 (inv_ne_zero hφ2))]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [hy, mul_assoc, inv_mul_cancel₀ hφ2, mul_one]⟩, fun ⟨y, hy⟩ => ⟨y, by rw [← hy, mul_assoc, mul_inv_cancel₀ hφ2, mul_one]⟩⟩
  obtain ⟨m₁, hm1⟩ := hπp.2; obtain ⟨m₂, hm2⟩ := hθp.2; set l₁ : ℤ := 2 * π.re - π.im; set l₂ : ℤ := 2 * θ.re - θ.im
  obtain ⟨hL1, hM1⟩ := prime_four_mul_eq_sq_add_27_sq_unique hp h1 (primary_four_mul_eq hπn hm1); obtain ⟨hL2, hM2⟩ := prime_four_mul_eq_sq_add_27_sq_unique hq h2 (primary_four_mul_eq hθn hm2)
  have h20 : (2 : ZMod θ.norm.toNat) ≠ 0 := by simpa only [Nat.cast_ofNat] using zmod_prime_ne_zero hq Nat.prime_two (by omega)
  have h30 : (3 : ZMod θ.norm.toNat) ≠ 0 := by simpa only [Nat.cast_ofNat] using zmod_prime_ne_zero hq Nat.prime_three (by omega)
  have hm20 : (m₂ : ZMod θ.norm.toNat) ≠ 0 := fun h => π_im_ne_zero_zmod hq hθ0 (by rw [hm2, Int.cast_mul, h, mul_zero])
  have h2a1 : (2 * π.re : ZMod θ.norm.toNat) = l₁ + 3 * m₁ := by dsimp only [l₁]; rw [hm1]; push_cast; ring
  have h2a2 : (2 * θ.re : ZMod θ.norm.toNat) = l₂ + 3 * m₂ := by dsimp only [l₂]; rw [hm2]; push_cast; ring
  have hφ_sub : (2 : ZMod θ.norm.toNat) * m₂ * phiPi θ π = (l₁ : ZMod θ.norm.toNat) * m₂ - m₁ * l₂ := by simp only [phiPi, omegaPi, hm1, hm2, Int.cast_mul, Int.cast_ofNat]; field_simp [h30, hm20]; linear_combination (m₂ : ZMod θ.norm.toNat) * h2a1 - m₁ * h2a2
  have hφ_add : (2 : ZMod θ.norm.toNat) * m₂ * phiPi θ (star π) = (l₁ : ZMod θ.norm.toNat) * m₂ + m₁ * l₂ := by simp only [phiPi, omegaPi, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, hm1, hm2, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_one]; field_simp [h30, hm20]; linear_combination (m₂ : ZMod θ.norm.toNat) * h2a1 + m₁ * h2a2
  have h2m20 := mul_ne_zero h20 hm20
  rw [hstep1, show (∃ y : ZMod θ.norm.toNat, y ^ 3 * phiPi θ (star π) = phiPi θ π) ↔ ∃ y : ZMod θ.norm.toNat, y ^ 3 * ((l₁ : ZMod θ.norm.toNat) * m₂ + m₁ * l₂) = (l₁ : ZMod θ.norm.toNat) * m₂ - m₁ * l₂ from
    ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hφ_add, ← hφ_sub]; linear_combination (2 * (m₂ : ZMod θ.norm.toNat)) * hy⟩, fun ⟨y, hy⟩ => ⟨y, mul_left_cancel₀ h2m20 (by rw [hφ_sub, ← hy, ← hφ_add]; ring)⟩⟩]
  have hswap : ∀ {u v : ZMod θ.norm.toNat}, u ≠ 0 → v ≠ 0 → ((∃ y : ZMod θ.norm.toNat, y ^ 3 * u = v) ↔ ∃ y : ZMod θ.norm.toNat, y ^ 3 * v = u) := fun {u v} hu hv =>
    ⟨fun ⟨y, hy⟩ => ⟨y⁻¹, by have hy0 : y ≠ 0 := fun h0 => hv (by rw [← hy, h0, zero_pow (by decide), zero_mul]); rw [← hy, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hy0), one_mul]⟩,
     fun ⟨y, hy⟩ => ⟨y⁻¹, by have hy0 : y ≠ 0 := fun h0 => hu (by rw [← hy, h0, zero_pow (by decide), zero_mul]); rw [← hy, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hy0), one_mul]⟩⟩
  have hneg_eq : ∀ {u v : ZMod θ.norm.toNat}, (∃ y : ZMod θ.norm.toNat, y ^ 3 * (-u) = -v) ↔ ∃ y : ZMod θ.norm.toNat, y ^ 3 * u = v := fun {u v} => ⟨fun ⟨y, hy⟩ => ⟨y, neg_inj.mp (by linear_combination hy)⟩, fun ⟨y, hy⟩ => ⟨y, by linear_combination -hy⟩⟩
  have hu0 : (l₁ : ZMod θ.norm.toNat) * m₂ + m₁ * l₂ ≠ 0 := by rw [← hφ_add]; exact mul_ne_zero h2m20 hφ2
  have hv0 : (l₁ : ZMod θ.norm.toNat) * m₂ - m₁ * l₂ ≠ 0 := by rw [← hφ_sub]; exact mul_ne_zero h2m20 hφ1
  have hpm : ∀ (a b : ℤ) (A B : ℕ), A = a.natAbs → B = b.natAbs → (a : ZMod θ.norm.toNat) * b = (A : ZMod θ.norm.toNat) * B ∨ (a : ZMod θ.norm.toNat) * b = -((A : ZMod θ.norm.toNat) * B) := fun a b A B hA hB => by
    rcases Int.natAbs_eq (a * b) with h | h <;> [left; right] <;> (have hc := congrArg (Int.cast (R := ZMod θ.norm.toNat)) h; rw [Int.natAbs_mul, ← hA, ← hB] at hc; push_cast at hc; exact hc)
  rcases hpm l₁ m₂ L₁ M₂ hL1 hM2 with hX | hX <;> rcases hpm m₁ l₂ M₁ L₂ hM1 hL2 with hY | hY <;> rw [hX, hY] at hu0 hv0 ⊢
  · simp only [← sub_eq_add_neg, sub_neg_eq_add] at hu0 hv0 ⊢; exact hswap hu0 hv0
  · rw [show -((L₁ : ZMod θ.norm.toNat) * M₂) + (M₁ : ZMod θ.norm.toNat) * L₂ = -((L₁ : ZMod θ.norm.toNat) * M₂ - (M₁ : ZMod θ.norm.toNat) * L₂) by ring] at hu0 ⊢
    rw [show -((L₁ : ZMod θ.norm.toNat) * M₂) - (M₁ : ZMod θ.norm.toNat) * L₂ = -((L₁ : ZMod θ.norm.toNat) * M₂ + (M₁ : ZMod θ.norm.toNat) * L₂) by ring] at hv0 ⊢
    exact hneg_eq.trans (hswap (neg_ne_zero.mp hu0) (neg_ne_zero.mp hv0))
  · rw [show -((L₁ : ZMod θ.norm.toNat) * M₂) + -((M₁ : ZMod θ.norm.toNat) * L₂) = -((L₁ : ZMod θ.norm.toNat) * M₂ + (M₁ : ZMod θ.norm.toNat) * L₂) by ring,
      show -((L₁ : ZMod θ.norm.toNat) * M₂) - -((M₁ : ZMod θ.norm.toNat) * L₂) = -((L₁ : ZMod θ.norm.toNat) * M₂ - (M₁ : ZMod θ.norm.toNat) * L₂) by ring]; exact hneg_eq

/-- Reduction ring homomorphism `CubicEis →+* QuadraticAlgebra (ZMod q) (-1) (-1)`. -/
@[expose] def modQ (q : ℕ) : CubicEis →+* QuadraticAlgebra (ZMod q) (-1) (-1) where
  toFun z := ⟨(z.re : ZMod q), (z.im : ZMod q)⟩
  map_one' := by ext <;> simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, Int.cast_one, Int.cast_zero]
  map_mul' z w := by ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
  map_zero' := by ext <;> simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_zero]
  map_add' z w := by ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]
/-- **Eisenstein's Cubic Reciprocity Law (inert case `q % 3 = 2`, including `q = 2`)**. -/
theorem eisenstein_cubic_reciprocity_inert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p % 3 = 1) (hq3 : q % 3 = 2)
    {π : CubicEis} (hπ : π.norm = (p : ℤ)) (hπp : isPrimary π) : modQ q π ^ ((q ^ 2 - 1) / 3) = modQ q (chiPi π (q : ZMod π.norm.toNat)) := by
  obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; have : Fact π.norm.toNat.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩; have hπq := omegaPi_quad hp hπ0
  have hq2m : q ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hq3]
  have hq2_1 : 1 ≤ q ^ 2 := by have := hq.two_le; nlinarith
  have hq0_S : (q : QuadraticAlgebra (ZMod q) (-1) (-1)) = 0 := by ext <;> simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, ZMod.natCast_self, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  have hid := gauss_frob_identity (k := 2) hp hq hp3 (by omega) hq2m hπ hπp (modQ q) hq0_S fun x => by
    rw [← map_pow]; congr 1; by_cases hx : x = 0; · rw [hx, show chiPi π 0 = 0 from chiGen_zero, zero_pow (pow_ne_zero 2 hq.ne_zero)]
    rw [show q ^ 2 = 3 * ((q ^ 2 - 1) / 3) + 1 by omega, pow_succ, pow_mul, chiPi_cube hx, one_pow, one_mul]
  have hχq2 : chiPi π ((q : ZMod π.norm.toNat) ^ 2)⁻¹ = chiPi π (q : ZMod π.norm.toNat) := by change chiGen _ _ _ = _; rw [chiGen_inv hp hp3 hπq (pow_ne_zero 2 (zmod_prime_ne_zero hp hq (by omega))), sq, chiGen_mul hp hp3 hπq, ← sq, ← star_chiGen, star_star]; rfl
  have hp_pow : (π.norm.toNat : QuadraticAlgebra (ZMod q) (-1) (-1)) ^ ((q ^ 2 - 1) / 3) = 1 := by
    have hdiv : (q ^ 2 - 1) / 3 = (q - 1) * ((q + 1) / 3) := by
      have : q ^ 2 - 1 = (q - 1) * (q + 1) := by zify [hq.one_le, hq2_1]; ring
      obtain ⟨t, ht⟩ : 3 ∣ q + 1 := by omega
      rw [this, ht, show (q - 1) * (3 * t) = 3 * ((q - 1) * t) by ring, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    rw [← map_natCast (algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) (-1))), ← map_pow, hdiv, pow_mul, ZMod.pow_card_sub_one_eq_one (zmod_prime_ne_zero hq hp (by omega)), one_pow, map_one]
  rw [hχq2, mul_pow, hp_pow, one_mul] at hid; exact hid.symm

/-- **Gauss's cubic criterion for `2`**: for a prime `p ≡ 1 [MOD 3]` with `4 p = L² + 27 M²`, `2` is a cube mod `p` iff `Even M` iff `p = x² + 27 y²`. -/
theorem gauss_cubic_criterion_two {p L M : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hrep : 4 * p = L ^ 2 + 27 * M ^ 2) :
    ((∃ y : ZMod p, y ^ 3 = (2 : ZMod p)) ↔ Even M) ∧ (Even M ↔ ∃ x y : ℕ, p = x ^ 2 + 27 * y ^ 2) := by
  obtain ⟨π, hπp, hπn⟩ := prime_exists_primary_eisenstein hp hp3; obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; have : Fact π.norm.toNat.Prime := ⟨hp⟩
  have h20 : (2 : ZMod π.norm.toNat) ≠ 0 := by simpa only [Nat.cast_ofNat] using zmod_prime_ne_zero hp Nat.prime_two (by omega)
  have hinert := eisenstein_cubic_reciprocity_inert hp Nat.prime_two hp3 (by decide) hπn hπp; rw [show (2 ^ 2 - 1) / 3 = 1 by decide, pow_one, Nat.cast_ofNat] at hinert
  obtain ⟨m, hm⟩ := hπp.2; have hMm : M = m.natAbs := (prime_four_mul_eq_sq_add_27_sq_unique hp hrep (primary_four_mul_eq hπn hm)).2
  have hcube2 : (∃ y : ZMod π.norm.toNat, y ^ 3 = (2 : ZMod π.norm.toNat)) ↔ Even M := by
    rw [← chiPi_eq_one_iff hp hp3 h20, show chiPi π 2 = 1 ↔ modQ 2 π = 1 by
      rw [hinert]; refine ⟨fun h => by rw [h, map_one], fun h => ?_⟩
      rcases isCubeRoot_chiGen (w := omegaPi π) h20 with h1 | h1 | h1
      · exact h1
      all_goals exfalso; change modQ 2 (chiGen _ _ _) = 1 at h; rw [h1] at h; exact absurd (congrArg QuadraticAlgebra.im h) (by decide)]
    refine ⟨fun h => ?_, fun hM => ?_⟩
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd π.im 2).mp (by simpa only [modQ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QuadraticAlgebra.im_one] using congrArg QuadraticAlgebra.im h)
      rw [hMm, even_iff_two_dvd]; exact Int.natCast_dvd.mp ⟨k - m, by omega⟩
    · have h2m : (2 : ℤ) ∣ m := by obtain ⟨k, hk⟩ := hM; rw [hMm] at hk; rcases Int.natAbs_eq m with h | h <;> [exact ⟨k, by omega⟩; exact ⟨-k, by omega⟩]
      have hodd : ¬ (2 : ℤ) ∣ π.re := fun ⟨a, ha⟩ => by obtain ⟨b, hb⟩ := h2m; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Int.natCast_dvd_natCast.mp ⟨2 * a ^ 2 - 6 * a * b + 18 * b ^ 2, by rw [← hπn, eis_norm_eq, ha, hm, hb]; ring⟩); omega
      exact QuadraticAlgebra.ext ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (π.re : ZMod 2) |>.resolve_left fun h0 => hodd ((ZMod.intCast_zmod_eq_zero_iff_dvd π.re 2).mp h0)) ((ZMod.intCast_zmod_eq_zero_iff_dvd π.im 2).mpr (by rw [hm]; exact dvd_mul_of_dvd_right h2m 3))
  refine ⟨hcube2, ⟨fun ⟨y, hy⟩ => ?_, fun ⟨x, y, hxy⟩ => ⟨y, by have := (prime_four_mul_eq_sq_add_27_sq_unique hp hrep (by rw [hxy]; ring : 4 * π.norm.toNat = (2 * x) ^ 2 + 27 * (2 * y) ^ 2)).2; omega⟩⟩⟩
  obtain ⟨x, hx⟩ : 2 ∣ L := Nat.prime_two.dvd_of_dvd_pow (n := 2) ((Nat.dvd_add_left (⟨27 * 2 * y ^ 2, by rw [hy]; ring⟩ : 2 ∣ 27 * M ^ 2)).mp ⟨2 * π.norm.toNat, by linarith⟩)
  exact ⟨x, y, by rw [hx, hy] at hrep; nlinarith⟩

/-- Additive homomorphism `psi3 ⟨a, 3 m⟩ = (a * m : ZMod 3)` on `3`-primary Eisenstein integers. -/
@[expose] def psi3 (z : CubicEis) : ZMod 3 := ((z.re * (z.im / 3) : ℤ) : ZMod 3)
/-- On primary `π`, `psi3 π = (-(π.im / 3) : ZMod 3)`. -/
theorem psi3_of_isPrimary {π : CubicEis} (h : isPrimary π) : psi3 π = ((-(π.im / 3) : ℤ) : ZMod 3) := by
  unfold psi3; push_cast; have h0 : ((π.re + 1 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨(π.re + 1) / 3, by have := h.1; omega⟩
  push_cast at h0; rw [eq_neg_of_add_eq_zero_left h0, neg_one_mul]

/-- **Exact cubic character of `3`** (`i(3) ≡ -m [MOD 3]` for primary `π = a + 3 m ω`): `chiPi π 3 = ω ^ ((-(π.im / 3) : ZMod 3).val)`. -/
theorem chiPi_three_eq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {π : CubicEis} (hπ : π.norm = (p : ℤ)) (hπp : isPrimary π) :
    chiPi π (3 : ZMod π.norm.toNat) = QuadraticAlgebra.omega ^ ((-(π.im / 3) : ℤ) : ZMod 3).val := by
  obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; have : Fact π.norm.toNat.Prime := ⟨hp⟩; have hπq := omegaPi_quad hp hπ0
  obtain ⟨m, hm⟩ := hπp.2; have h30 : (3 : ZMod π.norm.toNat) ≠ 0 := by simpa only [Nat.cast_ofNat] using zmod_prime_ne_zero hp Nat.prime_three (by omega)
  set C₀ : Finset (ZMod π.norm.toNat) := Finset.univ.filter fun x => x ≠ 0 ∧ chiGen π.norm.toNat (omegaPi π) x = 1
  set η₀ : AddMonoidAlgebra ℤ (ZMod π.norm.toNat) := ∑ x ∈ C₀, AddMonoidAlgebra.single x (1 : ℤ)
  let ιE := liftAlgHom (p := π.norm.toNat) (Int.castRingHom CubicEis); let ι3 := liftAlgHom (p := π.norm.toNat) (Int.castRingHom (ZMod 3))
  obtain ⟨-, hGG', hG2, hG'2, hUG, hUG', hU2, -⟩ := cubic_gauss_algebra hp hp3 hπq; rw [show jacobiSumGen π.norm.toNat (omegaPi π) = π from cubicJacobiSum_eq_primary hp hp3 hπ hπp] at hG2 hG'2
  set G : AddMonoidAlgebra CubicEis (ZMod π.norm.toNat) := ∑ x : ZMod π.norm.toNat, AddMonoidAlgebra.single x (chiGen π.norm.toNat (omegaPi π) x)
  set G' : AddMonoidAlgebra CubicEis (ZMod π.norm.toNat) := ∑ x : ZMod π.norm.toNat, AddMonoidAlgebra.single x (star (chiGen π.norm.toNat (omegaPi π) x))
  set U : AddMonoidAlgebra CubicEis (ZMod π.norm.toNat) := ∑ x : ZMod π.norm.toNat, AddMonoidAlgebra.single x (1 : CubicEis)
  have h3η : (3 : CubicEis) • ιE η₀ = (G + G') + (U - 1) := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun x => ?_)
    have hη_c : (ιE η₀).coeff x = if x ≠ 0 ∧ chiGen π.norm.toNat (omegaPi π) x = 1 then 1 else 0 := by
      rw [show ιE η₀ = ∑ y : ZMod π.norm.toNat, AddMonoidAlgebra.single y (if y ≠ 0 ∧ chiGen π.norm.toNat (omegaPi π) y = 1 then (1 : CubicEis) else 0) by
        dsimp only [η₀, ιE]; rw [map_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> [rw [liftAlgHom_single, (Int.castRingHom CubicEis).map_one]; rw [AddMonoidAlgebra.single_zero]]]; exact coeff_sum_single _ x
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hη_c, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, add_apply, sub_apply, G, G', U, coeff_sum_single, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    by_cases hx : x = 0
    · subst hx; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero, chiGen_zero, star_zero, Finsupp.single_eq_same]; ring
    · simp only [hx, ne_eq, not_false_eq_true, true_and, Finsupp.single_eq_of_ne hx, sub_zero]; rcases isCubeRoot_chiGen (w := omegaPi π) hx with h | h | h <;> rw [h] <;> decide
  set A := G + G'; set B := U - 1; set E := (π.norm.toNat : CubicEis) • 1 - U
  have hGU : G * U = 0 := mul_comm U G ▸ hUG; have hG'U : G' * U = 0 := mul_comm U G' ▸ hUG'
  have hGB : G * B = -G := by dsimp only [B]; rw [mul_sub, mul_one, hGU, zero_sub]
  have hG'B : G' * B = -G' := by dsimp only [B]; rw [mul_sub, mul_one, hG'U, zero_sub]
  have hAB : A * B = -A := by dsimp only [A]; rw [add_mul, hGB, hG'B]; abel
  have hAB2 : A * B ^ 2 = A := by rw [show A * B ^ 2 = (A * B) * B by ring, hAB, neg_mul A B, hAB, neg_neg]
  have hA2B : A ^ 2 * B = -(π • G') - star π • G + (2 : CubicEis) • (E * B) := by
    rw [show A ^ 2 = π • G' + star π • G + (2 : CubicEis) • E by dsimp only [A, E]; rw [show (G + G') ^ 2 = G ^ 2 + G' ^ 2 + (2 : CubicEis) • (G * G') by rw [two_smul]; ring, hG2, hG'2, hGG'], add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, hG'B, hGB, smul_neg, smul_neg]; abel
  have hA3 : A ^ 3 = (3 * (π.norm.toNat : CubicEis)) • A + (π + star π) • E := by
    have hG3 : G ^ 3 = π • E := by rw [show G ^ 3 = G ^ 2 * G by ring, hG2, smul_mul_assoc, mul_comm G' G, hGG']
    have hG'3 : G' ^ 3 = star π • E := by rw [show G' ^ 3 = G' ^ 2 * G' by ring, hG'2, smul_mul_assoc, hGG']
    have hG2G' : G ^ 2 * G' = (π.norm.toNat : CubicEis) • G := by rw [show G ^ 2 * G' = G * (G * G') by ring, hGG', mul_sub, mul_smul_comm, mul_one, hGU, sub_zero]
    have hGG'2 : G * G' ^ 2 = (π.norm.toNat : CubicEis) • G' := by rw [show G * G' ^ 2 = (G * G') * G' by ring, hGG', sub_mul, smul_mul_assoc, one_mul, hUG', sub_zero]
    dsimp only [A]; rw [show (G + G') ^ 3 = G ^ 3 + G' ^ 3 + (3 : CubicEis) • (G ^ 2 * G' + G * G' ^ 2) by rw [show (3 : CubicEis) • (G ^ 2 * G' + G * G' ^ 2) = 3 * (G ^ 2 * G' + G * G' ^ 2) by simp only [ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]]; ring, hG3, hG'3, hG2G', hGG'2, ← smul_add, smul_smul, ← add_smul]; abel
  set C := (π + star π) • E + (6 : CubicEis) • (E * B) + B ^ 3
  have h27 : (27 : CubicEis) • ιE (η₀ ^ 3) = (3 * (π.norm.toNat : CubicEis) + 3) • A - (3 * π) • G' - (3 * star π) • G + C := by
    rw [show (27 : CubicEis) • ιE (η₀ ^ 3) = ((3 : CubicEis) • ιE η₀) ^ 3 by rw [smul_pow, map_pow]; congr 1, h3η, show (A + B) ^ 3 = A ^ 3 + (3 : CubicEis) • (A ^ 2 * B) + (3 : CubicEis) • (A * B ^ 2) + B ^ 3 by simp only [ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]; ring, hA3, hA2B, hAB2]; dsimp only [C]; simp only [smul_add, smul_sub, smul_neg, smul_smul, add_smul, show (3 : CubicEis) * 2 = 6 by decide]; abel
  have hC_eq : ∀ {t₁ t₂ : ZMod π.norm.toNat}, t₁ ≠ 0 → t₂ ≠ 0 → C.coeff t₁ = C.coeff t₂ := fun {t₁ t₂} ht1 ht2 => by
    have hEB : E * B = U - (π.norm.toNat : CubicEis) • 1 := by dsimp only [E, B]; rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul, mul_one, mul_one, ← sq U, hU2]; abel
    have hB3 : B ^ 3 = (((π.norm.toNat : CubicEis) - 2) * ((π.norm.toNat : CubicEis) - 1) + 1) • U - 1 := by
      rw [show B ^ 3 = B ^ 2 * B by ring, show B ^ 2 = ((π.norm.toNat : CubicEis) - 2) • U + 1 by dsimp only [B]; rw [sq, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, ← sq U, hU2, sub_smul, two_smul]; abel, add_mul, one_mul]; dsimp only [B]; rw [smul_mul_assoc, mul_sub, mul_one, ← sq U, hU2, smul_sub, smul_smul]; simp only [mul_sub, mul_one, add_smul, sub_smul, one_smul]; abel
    have hC : C = ((π + star π) * (π.norm.toNat : CubicEis) - 6 * (π.norm.toNat : CubicEis) - 1) • 1 + (-(π + star π) + 6 + (((π.norm.toNat : CubicEis) - 2) * ((π.norm.toNat : CubicEis) - 1) + 1)) • U := by dsimp only [C]; rw [hEB, hB3]; dsimp only [E]; simp only [smul_sub, smul_smul, add_smul, sub_smul, neg_smul, one_smul]; abel
    simp only [hC, AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne ht1, Finsupp.single_eq_of_ne ht2, U, coeff_sum_single]
  obtain ⟨t₁, ht1, ht1ω, t₂, ht2, ht2ω⟩ : ∃ t₁ : ZMod π.norm.toNat, t₁ ≠ 0 ∧ chiGen π.norm.toNat (omegaPi π) t₁ = QuadraticAlgebra.omega ∧ ∃ t₂ : ZMod π.norm.toNat, t₂ ≠ 0 ∧ chiGen π.norm.toNat (omegaPi π) t₂ = QuadraticAlgebra.omega ^ 2 := by
    obtain ⟨g, hg0, hne1⟩ := exists_chiGen_ne_one hp hp3 hπq; rcases isCubeRoot_chiGen (w := omegaPi π) hg0 with h | h | h
    · exact absurd h hne1
    · exact ⟨g, hg0, h, g ^ 2, pow_ne_zero 2 hg0, by rw [sq, chiGen_mul hp hp3 hπq, h, ← sq]⟩
    · exact ⟨g ^ 2, pow_ne_zero 2 hg0, by rw [sq, chiGen_mul hp hp3 hπq, h]; decide, g, hg0, h⟩
  have hη_diff : (η₀ ^ 3).coeff t₁ - (η₀ ^ 3).coeff t₂ = -m := by
    have h1 := congrArg (fun f : AddMonoidAlgebra CubicEis (ZMod π.norm.toNat) => f.coeff t₁ - f.coeff t₂) h27
    simp only [ιE, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, liftAlgHom_coeff, eq_intCast, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, add_apply, sub_apply, A, G, G', coeff_sum_single, ht1ω, ht2ω, hC_eq ht1 ht2] at h1
    have hre := congrArg QuadraticAlgebra.re h1; simp only [ω_sq, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, hm, Int.cast_id] at hre; ring_nf at hre; linarith
  have hcoeff3 : ∀ t : ZMod π.norm.toNat, t ≠ 0 → (ι3 (η₀ ^ 3)).coeff t = if chiGen π.norm.toNat (omegaPi π) t = chiGen π.norm.toNat (omegaPi π) 3 then 1 else 0 := fun t ht => by
    rw [show ι3 (η₀ ^ 3) = ∑ x ∈ C₀, AddMonoidAlgebra.single ((3 : ZMod π.norm.toNat) * x) (1 : ZMod 3) by rw [map_pow, map_sum, sum_pow_prime_of_cast_eq_zero Nat.prime_three (natCast_eq_zero_alg (by decide : ((3 : ℕ) : ZMod 3) = 0))]; exact Finset.sum_congr rfl fun x _ => by rw [liftAlgHom_single, (Int.castRingHom (ZMod 3)).map_one, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, Nat.cast_ofNat], coeff_finset_sum]
    have hmem : ∀ x ∈ C₀, (3 : ZMod π.norm.toNat) * x = t ↔ x = (3 : ZMod π.norm.toNat)⁻¹ * t := fun x _ => ⟨fun h => by rw [← h, inv_mul_cancel_left₀ h30], fun h => by rw [h, mul_inv_cancel_left₀ h30]⟩
    have hiff_in : ((3 : ZMod π.norm.toNat)⁻¹ * t) ∈ C₀ ↔ chiGen π.norm.toNat (omegaPi π) t = chiGen π.norm.toNat (omegaPi π) 3 := by
      simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, chiGen_mul hp hp3 hπq, chiGen_inv hp hp3 hπq h30, and_iff_right (mul_ne_zero (inv_ne_zero h30) ht)]
      exact ⟨fun h => by linear_combination chiGen π.norm.toNat (omegaPi π) 3 * h + chiGen π.norm.toNat (omegaPi π) t * (chiGen_mul_star (w := omegaPi π) h30).symm, fun h => by rw [h, mul_comm]; exact chiGen_mul_star h30⟩
    by_cases hct : chiGen π.norm.toNat (omegaPi π) t = chiGen π.norm.toNat (omegaPi π) 3
    · simp only [hct, ↓reduceIte]; rw [Finset.sum_eq_single ((3 : ZMod π.norm.toNat)⁻¹ * t) (fun x hx hne => by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne fun h => hne ((hmem x hx).mp h.symm)]) (fun h => absurd (hiff_in.mpr hct) h), mul_inv_cancel_left₀ h30, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · simp only [hct, ↓reduceIte]; exact Finset.sum_eq_zero fun x hx => by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne fun heq => hct (hiff_in.mp ((hmem x hx).mp heq.symm ▸ hx))]
  have hmod3 : ((-m : ℤ) : ZMod 3) = (if QuadraticAlgebra.omega = chiGen π.norm.toNat (omegaPi π) 3 then (1 : ZMod 3) else 0) - (if QuadraticAlgebra.omega ^ 2 = chiGen π.norm.toNat (omegaPi π) 3 then 1 else 0) := by
    rw [← hη_diff, Int.cast_sub, ← ht2ω, ← ht1ω, ← hcoeff3 t₁ ht1, ← hcoeff3 t₂ ht2, liftAlgHom_coeff, liftAlgHom_coeff]; rfl
  rw [hm, Int.mul_ediv_cancel_left _ (by decide), hmod3]; change chiGen _ _ _ = _; rcases isCubeRoot_chiGen (w := omegaPi π) h30 with h | h | h <;> rw [h] <;> decide

/-- **Gauss–Jacobi cubic criterion for `3`** (pure-algebra cubic periods in `AddMonoidAlgebra`, zero `Complex`/`Real`). -/
theorem gauss_cubic_criterion_three {p L M : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hrep : 4 * p = L ^ 2 + 27 * M ^ 2) :
    ((∃ y : ZMod p, y ^ 3 = (3 : ZMod p)) ↔ 3 ∣ M) ∧ (3 ∣ M ↔ ∃ L₀ M₀ : ℕ, 4 * p = L₀ ^ 2 + 243 * M₀ ^ 2) := by
  obtain ⟨π, hπp, hπn⟩ := prime_exists_primary_eisenstein hp hp3; obtain ⟨rfl, hπ0⟩ : p = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; have : Fact π.norm.toNat.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hπp.2; have hMm : M = m.natAbs := (prime_four_mul_eq_sq_add_27_sq_unique hp hrep (primary_four_mul_eq hπn hm)).2
  have h30 : (3 : ZMod π.norm.toNat) ≠ 0 := by simpa only [Nat.cast_ofNat] using zmod_prime_ne_zero hp Nat.prime_three (by omega)
  have hcube3 : (∃ y : ZMod π.norm.toNat, y ^ 3 = (3 : ZMod π.norm.toNat)) ↔ 3 ∣ M := by
    rw [← chiPi_eq_one_iff hp hp3 h30, chiPi_three_eq hp hp3 hπn hπp, hm, Int.mul_ediv_cancel_left _ (by decide),
      show 3 ∣ M ↔ ((-m : ℤ) : ZMod 3) = 0 by rw [hMm, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]; exact Int.natCast_dvd.symm]
    exact (by decide : ∀ u : ZMod 3, (QuadraticAlgebra.omega : CubicEis) ^ u.val = 1 ↔ u = 0) ((-m : ℤ) : ZMod 3)
  exact ⟨hcube3, ⟨fun ⟨M₀, hM₀⟩ => ⟨L, M₀, by rw [hrep, hM₀]; ring⟩, fun ⟨L₀, M₀, hLM⟩ => ⟨M₀, (prime_four_mul_eq_sq_add_27_sq_unique hp hrep (by rw [hLM]; ring : 4 * π.norm.toNat = L₀ ^ 2 + 27 * (3 * M₀) ^ 2)).2⟩⟩⟩

end Strategy.Proofs
