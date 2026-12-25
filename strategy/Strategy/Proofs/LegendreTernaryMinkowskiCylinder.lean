module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Legendre's Ternary Quadratic Form Theorem via Mordell's 3D Minkowski Cylinder

Pure-Mathlib, unconditional proof of Legendre's ternary quadratic form theorem via Mordell's
3D Minkowski elliptic-cylinder argument:
1. **Block 1** (`exists_ne_zero_in_sublattice_elliptic_cylinder`): 3D Minkowski theorem for an
   explicit full-rank `3 × 3` integer lattice matrix `B` and open elliptic cylinder
   `{(v 0 / α)² + (v 1 / β)² < 1 ∧ |v 2| < γ}` of volume `2 π α β γ`.
2. **Block 2** (`legendre_ternary_exists_primitive_sol`): Case 1 (`a x² + b y² = z²`) for odd
   coprime squarefree `a, b` with Legendre-symbol solvability, giving `Nat.Coprime (a * x) (b * y)`
   and `a % 4 = 1 → b % 4 = 1 → Odd z`.
3. **Block 3** (`legendre_two_sq_exists_primitive_sol`): Case 2 (`x² + d y² = 2 z²`) for
   squarefree `d ≡ 1 [4]` with all prime factors `≡ 1, 7 [8]`, giving odd `x, y, z` and
   `Nat.Coprime x (d * y)`.
4. **Block 4** (`exists_two_sq_of_prime_mod_eight_eq_one` and concrete calibrations).
-/

public section

namespace Strategy.Proofs

open MeasureTheory
open scoped Matrix

/-! ### Block 1: Reusable 3D Minkowski Elliptic-Cylinder Lemma -/

/-- The open symmetric elliptic cylinder `{(v 0 / α)^2 + (v 1 / β)^2 < 1 ∧ |v 2| < γ}` in `ℝ³`. -/
@[expose] def ellipticCylinder (α β γ : ℝ) : Set (Fin 3 → ℝ) :=
  { v | (v 0 / α) ^ 2 + (v 1 / β) ^ 2 < 1 ∧ |v 2| < γ }

private def unitCylinder : Set (Fin 3 → ℝ) := { v | v 0 ^ 2 + v 1 ^ 2 < 1 ∧ |v 2| < 1 }

private def projFin2Lp : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0, v 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private lemma mem_ball_fin2_iff (w : Fin 2 → ℝ) :
    WithLp.toLp 2 w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ w 0 ^ 2 + w 1 ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  constructor <;> intro h <;> nlinarith [norm_nonneg (WithLp.toLp 2 w)]

private lemma ellipticCylinder_eq_image_unitCylinder {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ellipticCylinder α β γ = (Matrix.diagonal ![α, β, γ]).mulVecLin '' unitCylinder := by
  have hdiag : ∀ u : Fin 3 → ℝ,
      (Matrix.diagonal ![α, β, γ]).mulVecLin u = ![α * u 0, β * u 1, γ * u 2] := fun u => by
    ext i; rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]; fin_cases i <;> rfl
  ext v; simp only [ellipticCylinder, unitCylinder, Set.mem_image, Set.mem_ofPred_eq, hdiag]
  constructor
  · rintro ⟨hxy, hz⟩
    refine ⟨![v 0 / α, v 1 / β, v 2 / γ], ⟨hxy, ?_⟩, ?_⟩
    · change |v 2 / γ| < 1; rw [abs_div, abs_of_pos hγ]; exact (div_lt_one hγ).mpr hz
    · ext i; fin_cases i
      · exact mul_div_cancel₀ _ hα.ne'
      · exact mul_div_cancel₀ _ hβ.ne'
      · exact mul_div_cancel₀ _ hγ.ne'
  · rintro ⟨u, ⟨hxy, hz⟩, rfl⟩
    exact ⟨by change (α * u 0 / α) ^ 2 + (β * u 1 / β) ^ 2 < 1
              rw [mul_div_cancel_left₀ _ hα.ne', mul_div_cancel_left₀ _ hβ.ne']; exact hxy,
      by change |γ * u 2| < γ; rw [abs_mul, abs_of_pos hγ]; nlinarith⟩

/-- The elliptic cylinder is centrally symmetric. -/
theorem ellipticCylinder_symm (α β γ : ℝ) :
    ∀ v ∈ ellipticCylinder α β γ, -v ∈ ellipticCylinder α β γ := by
  rintro v ⟨hxy, hz⟩
  exact ⟨by simpa only [Pi.neg_apply, neg_div, neg_sq] using hxy,
    by simpa only [Pi.neg_apply, abs_neg] using hz⟩

/-- For positive semi-axes `α, β, γ`, the elliptic cylinder is convex. -/
theorem ellipticCylinder_convex {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    Convex ℝ (ellipticCylinder α β γ) := by
  rw [ellipticCylinder_eq_image_unitCylinder hα hβ hγ]
  let proj2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have hEq : unitCylinder =
      (projFin2Lp ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩
      (proj2 ⁻¹' Set.Ioo (-1 : ℝ) 1) := by
    ext v
    simp only [unitCylinder, proj2, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      LinearMap.proj_apply, Set.mem_Ioo, ← abs_lt, projFin2Lp, LinearMap.coe_mk, AddHom.coe_mk,
      mem_ball_fin2_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (hEq ▸ ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_preimage projFin2Lp).inter
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage proj2)).linear_image _

/-- The Lebesgue measure of the elliptic cylinder is `2 * π * α * β * γ`. -/
theorem volume_ellipticCylinder {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    volume (ellipticCylinder α β γ) = ENNReal.ofReal (2 * Real.pi * α * β * γ) := by
  let D : Set (Fin 2 → ℝ) := { w | w 0 ^ 2 + w 1 ^ 2 < 1 }
  have hD_eq : D = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext w; simp only [D, Set.mem_ofPred_eq, Set.mem_preimage, mem_ball_fin2_iff]
  have hD_meas : MeasurableSet D := hD_eq ▸ Metric.isOpen_ball.measurableSet.preimage
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable
  have hD_vol : volume D = ENNReal.ofReal Real.pi := by
    rw [hD_eq, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet, EuclideanSpace.volume_ball_fin_two]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have hU_eq : unitCylinder =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ D) := by
    ext v
    simp only [unitCylinder, D, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Set.mem_Ioo, ← abs_lt, MeasurableEquiv.piFinSuccAbove_apply]
    change v 0 ^ 2 + v 1 ^ 2 < 1 ∧ |v 2| < 1 ↔
      |v 2| < 1 ∧ v (Fin.succAbove 2 0) ^ 2 + v (Fin.succAbove 2 1) ^ 2 < 1
    rw [show Fin.succAbove (2 : Fin 3) 0 = 0 by decide,
      show Fin.succAbove (2 : Fin 3) 1 = 1 by decide, and_comm]
  have hU_vol : volume unitCylinder = ENNReal.ofReal (2 * Real.pi) := by
    rw [hU_eq, (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).measure_preimage
      (measurableSet_Ioo.prod hD_meas).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, hD_vol, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 - -1)]
    norm_num
  have hdet : LinearMap.det (Matrix.diagonal ![α, β, γ]).mulVecLin = α * β * γ := by
    rw [Matrix.det_mulVecLin, Matrix.det_diagonal, Fin.prod_univ_three]; rfl
  rw [ellipticCylinder_eq_image_unitCylinder hα hβ hγ, Measure.addHaar_image_linearMap, hdet,
    abs_of_pos (by positivity), hU_vol, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- **Minkowski Elliptic-Cylinder Lemma**: for any full-rank `3 × 3` integer lattice matrix `B`
(`B.det ≠ 0`) and positive semi-axes `α, β, γ`, if `4 * |B.det| < π * α * β * γ`, then there
exists `c : Fin 3 → ℤ` with `B.mulVec c ≠ 0` inside `ellipticCylinder α β γ`. -/
theorem exists_ne_zero_in_sublattice_elliptic_cylinder
    (B : Matrix (Fin 3) (Fin 3) ℤ) (hdet : B.det ≠ 0)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hvol : 4 * (|B.det| : ℝ) < Real.pi * α * β * γ) :
    ∃ c : Fin 3 → ℤ,
      B.mulVec c ≠ 0 ∧
      ((B.mulVec c 0 : ℝ) / α) ^ 2 + ((B.mulVec c 1 : ℝ) / β) ^ 2 < 1 ∧
      |(B.mulVec c 2 : ℝ)| < γ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := B.map (Int.castRingHom ℝ)
  have hAdet_eq : A.det = (B.det : ℝ) := by
    simpa only [A, RingHom.mapMatrix_apply, Int.coe_castRingHom] using
      ((Int.castRingHom ℝ).map_det B).symm
  have hAdet : A.det ≠ 0 := by rw [hAdet_eq]; exact Int.cast_ne_zero.mpr hdet
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.mkOfDetNeZero A hAdet)).toLinearEquiv
  let b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := (Pi.basisFun ℝ (Fin 3)).map e
  have he_apply : ∀ w : Fin 3 → ℝ, e w = A.mulVec w := fun _ => rfl
  have hMat_b : Matrix.of b = Aᵀ := by
    ext i j
    simp only [Matrix.of_apply, b, Module.Basis.map_apply, Pi.basisFun_apply, he_apply,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.transpose_apply]
  have hcount : Countable ↥(Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable ↥(Submodule.span ℤ (Set.range b)); infer_instance
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) <
      volume (ellipticCylinder α β γ) := by
    rw [ZSpan.volume_fundamentalDomain, hMat_b, Matrix.det_transpose, hAdet_eq,
      volume_ellipticCylinder hα hβ hγ, Module.finrank_fin_fun,
      show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨x, hx_ne, hx_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' b volume)
      (ellipticCylinder_symm α β γ) (ellipticCylinder_convex hα hβ hγ) hlt
  have hrepr_int : ∀ i : Fin 3, ∃ k : ℤ, (k : ℝ) = b.repr (x : Fin 3 → ℝ) i := fun i => by
    simpa only [Set.mem_range, eq_intCast] using
      (b.mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp x.2 i
  choose c hc using hrepr_int
  have hx_eq : (x : Fin 3 → ℝ) = fun j => ((B.mulVec c j : ℤ) : ℝ) := by
    have h1 : (x : Fin 3 → ℝ) = e (∑ i : Fin 3, (c i : ℝ) • Pi.single i (1 : ℝ)) := by
      conv_lhs => rw [← b.sum_repr (x : Fin 3 → ℝ)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hc i, map_smul]; simp only [b, Module.Basis.map_apply, Pi.basisFun_apply]
    rw [h1, he_apply]; ext j
    have hvec : (∑ i : Fin 3, (c i : ℝ) • Pi.single i (1 : ℝ)) = fun i => (c i : ℝ) := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hvec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    simp only [A, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]
  rw [hx_eq] at hx_mem
  refine ⟨c, fun hzero => hx_ne (Subtype.ext ?_), hx_mem.1, hx_mem.2⟩
  change (x : Fin 3 → ℝ) = 0; rw [hx_eq, hzero]; ext j; simp only [Pi.zero_apply, Int.cast_zero]

/-! ### Block 2: CRT Square-Root Lifting, Shared Arithmetic Helpers, and Case 1 (`a x² + b y² = z²`) -/

private lemma four_lt_pi_mul_sqrt_two : (4 : ℝ) < Real.pi * √2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq2 : (1.4 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

private lemma nat_bezout {m n : ℕ} (hmn : m.Coprime n) :
    (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
  have h := Nat.gcd_eq_gcd_ab m n
  rw [hmn.gcd_eq_one, Nat.cast_one] at h; exact h.symm

private lemma int_crt {m n : ℕ} (hmn : m.Coprime n) (a b : ℤ) :
    ∃ u : ℤ, (m : ℤ) ∣ u - a ∧ (n : ℤ) ∣ u - b := by
  have hbez := nat_bezout hmn
  refine ⟨b * (m : ℤ) * Nat.gcdA m n + a * (n : ℤ) * Nat.gcdB m n,
    ⟨(b - a) * Nat.gcdA m n, by
      rw [mul_assoc a, show (n : ℤ) * Nat.gcdB m n = 1 - m * Nat.gcdA m n by linarith]; ring⟩,
    ⟨(a - b) * Nat.gcdB m n, by
      rw [mul_assoc b, show (m : ℤ) * Nat.gcdA m n = 1 - n * Nat.gcdB m n by linarith]; ring⟩⟩

private lemma int_crt_three {a b : ℕ} (hab : a.Coprime b) (h2 : (a * b).Coprime 2) (ra rb r2 : ℤ) :
    ∃ u : ℤ, (a : ℤ) ∣ u - ra ∧ (b : ℤ) ∣ u - rb ∧ (2 : ℤ) ∣ u - r2 := by
  obtain ⟨u₀, hu₀a, hu₀b⟩ := int_crt hab ra rb
  obtain ⟨u, hu_ab, hu2⟩ := int_crt h2 u₀ r2
  refine ⟨u, ?_, ?_, hu2⟩
  · rw [show u - ra = (u - u₀) + (u₀ - ra) by ring]
    exact dvd_add ((dvd_mul_right (a : ℤ) (b : ℤ)).trans (by simpa only [Nat.cast_mul] using hu_ab)) hu₀a
  · rw [show u - rb = (u - u₀) + (u₀ - rb) by ring]
    exact dvd_add ((dvd_mul_left (b : ℤ) (a : ℤ)).trans (by simpa only [Nat.cast_mul] using hu_ab)) hu₀b

private lemma int_dvd_mul_of_coprime {m n : ℕ} {k : ℤ} (hmn : m.Coprime n)
    (hm : (m : ℤ) ∣ k) (hn : (n : ℤ) ∣ k) : ((m * n : ℕ) : ℤ) ∣ k := by
  rcases hm with ⟨x, hx⟩; rcases hn with ⟨y, hy⟩
  refine ⟨y * Nat.gcdA m n + x * Nat.gcdB m n, ?_⟩
  push_cast
  calc k = k * ((m : ℤ) * Nat.gcdA m n) + k * ((n : ℤ) * Nat.gcdB m n) := by
        rw [← mul_add, nat_bezout hmn, mul_one]
    _ = ((n : ℤ) * y) * ((m : ℤ) * Nat.gcdA m n) + ((m : ℤ) * x) * ((n : ℤ) * Nat.gcdB m n) := by
        rw [← hy, ← hx]
    _ = _ := by ring

/-- **CRT Square-Root Lifting**: if `m` is squarefree and `c` is a quadratic residue modulo every
prime factor `p` of `m`, then there exists `r : ℤ` with `(m : ℤ) ∣ r ^ 2 - c`. -/
theorem exists_sq_modEq_of_forall_primeFactors_legendreSym_eq_one {m : ℕ} {c : ℤ}
    (hm : Squarefree m)
    (hleg : ∀ p ∈ m.primeFactors, ∀ [Fact p.Prime], legendreSym p c = 1) :
    ∃ r : ℤ, (m : ℤ) ∣ r ^ 2 - c := by
  have hfin : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∀ p ∈ s, ∀ [Fact p.Prime], legendreSym p c = 1) →
      ∃ r : ℤ, ((∏ p ∈ s, p : ℕ) : ℤ) ∣ r ^ 2 - c := by
    intro s; induction s using Finset.induction with
    | empty => intro _ _; exact ⟨0, by simp only [Finset.prod_empty, Nat.cast_one, one_dvd]⟩
    | @insert p s hp_not ih =>
      intro hpr hls
      have hp : p.Prime := hpr p (Finset.mem_insert_self p s)
      have : Fact p.Prime := ⟨hp⟩
      have hlegp : legendreSym p c = 1 := hls p (Finset.mem_insert_self p s)
      have hc0 : (c : ZMod p) ≠ 0 := fun h => by
        rw [(legendreSym.eq_zero_iff p c).mpr h] at hlegp; omega
      obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p hc0).mp hlegp
      have hr₀ : (p : ℤ) ∣ (x.val : ℤ) ^ 2 - c :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
          push_cast; rw [ZMod.natCast_zmod_val, sq, ← hx, sub_self])
      obtain ⟨r₁, hr₁⟩ := ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
        (fun q hq => hls q (Finset.mem_insert_of_mem hq))
      have hcop : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hpr q (Finset.mem_insert_of_mem hq))).mpr
          (fun heq => hp_not (heq ▸ hq))
      obtain ⟨r, hrp, hrs⟩ := int_crt hcop (x.val : ℤ) r₁
      refine ⟨r, ?_⟩
      rw [Finset.prod_insert hp_not]
      refine int_dvd_mul_of_coprime hcop ?_ ?_
      · rw [show r ^ 2 - c = (r - (x.val : ℤ)) * (r + (x.val : ℤ)) + ((x.val : ℤ) ^ 2 - c) by ring]
        exact dvd_add (dvd_mul_of_dvd_left hrp _) hr₀
      · rw [show r ^ 2 - c = (r - r₁) * (r + r₁) + (r₁ ^ 2 - c) by ring]
        exact dvd_add (dvd_mul_of_dvd_left hrs _) hr₁
  obtain ⟨r, hr⟩ := hfin m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) hleg
  rw [Nat.prod_primeFactors_of_squarefree hm] at hr
  exact ⟨r, hr⟩

private lemma ternary_eq_zero_of_elliptic_cylinder {a b c N : ℕ} {x₀ y₀ z₀ : ℤ} {α β γ : ℝ}
    (hc : 0 < c) (hN : 0 < N) (hα : 0 < α) (hβ : 0 < β)
    (hα2 : (a : ℝ) * α ^ 2 = N) (hβ2 : (b : ℝ) * β ^ 2 = N) (hγ2 : (c : ℝ) * γ ^ 2 = N)
    (hxy : ((x₀ : ℝ) / α) ^ 2 + ((y₀ : ℝ) / β) ^ 2 < 1) (hz : |(z₀ : ℝ)| < γ)
    (hdvd : (N : ℤ) ∣ (a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 - (c : ℤ) * z₀ ^ 2) :
    (a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 = (c : ℤ) * z₀ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hxy_lt : (a : ℝ) * (x₀ : ℝ) ^ 2 + (b : ℝ) * (y₀ : ℝ) ^ 2 < (N : ℝ) := by
    have h1 : (N : ℝ) * ((x₀ : ℝ) / α) ^ 2 = (a : ℝ) * (x₀ : ℝ) ^ 2 := by
      rw [← hα2]; field_simp [hα.ne']
    have h2 : (N : ℝ) * ((y₀ : ℝ) / β) ^ 2 = (b : ℝ) * (y₀ : ℝ) ^ 2 := by
      rw [← hβ2]; field_simp [hβ.ne']
    nlinarith
  have hz_lt : (c : ℝ) * (z₀ : ℝ) ^ 2 < (N : ℝ) := by
    have hsq : (z₀ : ℝ) ^ 2 < γ ^ 2 := by
      simpa only [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (z₀ : ℝ)]) hz
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    nlinarith
  refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd ?_)
  have habs : (|((a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 - (c : ℤ) * z₀ ^ 2 : ℤ)| : ℝ) < (N : ℝ) := by
    push_cast; rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (x₀ : ℝ), sq_nonneg (y₀ : ℝ), sq_nonneg (z₀ : ℝ)]
  exact_mod_cast habs

private lemma int_ternary_to_nat_primitive {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    {w : Fin 3 → ℤ} (hw_ne : w ≠ 0)
    (heq : (a : ℤ) * w 0 ^ 2 + (b : ℤ) * w 1 ^ 2 = (c : ℤ) * w 2 ^ 2) :
    ∃ x y z : ℕ, 0 < z ∧ a * x ^ 2 + b * y ^ 2 = c * z ^ 2 ∧
      Nat.gcd x (Nat.gcd y z) = 1 := by
  have hNat : a * (w 0).natAbs ^ 2 + b * (w 1).natAbs ^ 2 = c * (w 2).natAbs ^ 2 := by
    have hZ : ((a * (w 0).natAbs ^ 2 + b * (w 1).natAbs ^ 2 : ℕ) : ℤ) =
        ((c * (w 2).natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; simp only [sq_abs]; exact heq
    exact_mod_cast hZ
  have hZ_pos : 0 < (w 2).natAbs := by
    by_contra h0; have hZe : (w 2).natAbs = 0 := by omega
    rw [hZe, zero_pow two_ne_zero, mul_zero] at hNat
    have hX0 : (w 0).natAbs = 0 := by nlinarith
    have hY0 : (w 1).natAbs = 0 := by nlinarith
    exact hw_ne (funext fun i => by fin_cases i <;> exact Int.natAbs_eq_zero.mp ‹_›)
  let g := Nat.gcd (w 0).natAbs (Nat.gcd (w 1).natAbs (w 2).natAbs)
  have hgZ : g ∣ (w 2).natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgZ hZ_pos
  let x := (w 0).natAbs / g; let y := (w 1).natAbs / g; let z := (w 2).natAbs / g
  have hx : (w 0).natAbs = g * x := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hy : (w 1).natAbs = g * y :=
    (Nat.mul_div_cancel' ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))).symm
  have hz : (w 2).natAbs = g * z := (Nat.mul_div_cancel' hgZ).symm
  refine ⟨x, y, z, by nlinarith, Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) ?_,
    Nat.eq_of_mul_eq_mul_left hg_pos (by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hx, ← hy, ← hz, mul_one])⟩
  calc g ^ 2 * (a * x ^ 2 + b * y ^ 2) = a * (g * x) ^ 2 + b * (g * y) ^ 2 := by ring
    _ = c * (w 2).natAbs ^ 2 := by rw [← hx, ← hy, hNat]
    _ = g ^ 2 * (c * z ^ 2) := by rw [hz]; ring

private lemma prime_dvd_of_squarefree_dvd_mul_sq {p a x : ℕ} (hp : p.Prime)
    (ha : Squarefree a) (hpa : p ∣ a) (hdiv : p ^ 2 ∣ a * x ^ 2) : p ∣ x := by
  rcases hpa with ⟨k, rfl⟩
  have hpk : ¬ (p ∣ k) := fun ⟨m, hm⟩ => hp.not_isUnit (ha p ⟨m, by rw [hm]; ring⟩)
  have hdiv' : p ∣ k * x ^ 2 := by rcases hdiv with ⟨t, ht⟩; exact ⟨t, by nlinarith [hp.pos]⟩
  exact (hp.dvd_mul.mp hdiv').elim (fun h => absurd h hpk) hp.dvd_of_dvd_pow

private lemma two_dvd_sq_sub_self (t : ℤ) : (2 : ℤ) ∣ t ^ 2 - t := by
  rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨k * (2 * k + 1), by ring⟩

private lemma mod_four_lin_sq_sum_eq {a b x y : ℕ} (ha4 : a % 4 = 1) (hb4 : b % 4 = 1) :
    (a * x ^ 2 + b * y ^ 2) % 4 = ((x % 2) ^ 2 + (y % 2) ^ 2) % 4 := by
  rw [show (a * x ^ 2 + b * y ^ 2) % 4 = ((a % 4) * (x % 4) ^ 2 + (b % 4) * (y % 4) ^ 2) % 4 by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod],
    ha4, hb4, one_mul, one_mul,
    show x % 2 = (x % 4) % 2 by omega, show y % 2 = (y % 4) % 2 by omega]
  have hx : x % 4 < 4 := Nat.mod_lt x (by decide); have hy : y % 4 < 4 := Nat.mod_lt y (by decide)
  interval_cases (x % 4) <;> interval_cases (y % 4) <;> decide

private lemma even_and_even_of_sq_mod_four_eq_zero {x y : ℕ}
    (h : ((x % 2) ^ 2 + (y % 2) ^ 2) % 4 = 0) : 2 ∣ x ∧ 2 ∣ y := by
  have hx : x % 2 < 2 := Nat.mod_lt x two_pos; have hy : y % 2 < 2 := Nat.mod_lt y two_pos
  exact ⟨Nat.dvd_of_mod_eq_zero (by interval_cases (x % 2) <;> interval_cases (y % 2) <;> omega),
    Nat.dvd_of_mod_eq_zero (by interval_cases (x % 2) <;> interval_cases (y % 2) <;> omega)⟩

private lemma odd_and_odd_of_sq_mod_four_eq_two {x y : ℕ}
    (h : ((x % 2) ^ 2 + (y % 2) ^ 2) % 4 = 2) : Odd x ∧ Odd y := by
  have hx : x % 2 < 2 := Nat.mod_lt x two_pos; have hy : y % 2 < 2 := Nat.mod_lt y two_pos
  exact ⟨Nat.odd_iff.mpr (by interval_cases (x % 2) <;> interval_cases (y % 2) <;> omega),
    Nat.odd_iff.mpr (by interval_cases (x % 2) <;> interval_cases (y % 2) <;> omega)⟩

/-- **Legendre's Ternary Theorem (Case 1, congruence form)**: for odd coprime squarefree `a, b`
with `b` a square mod `a` and `a` a square mod `b`, Mordell's 3D Minkowski cylinder produces a
primitive solution `a * x ^ 2 + b * y ^ 2 = z ^ 2` with `0 < z`, `Nat.Coprime (a * x) (b * y)`,
and `Odd z` whenever `a ≡ b ≡ 1 [4]`. -/
theorem legendre_ternary_exists_primitive_sol_of_sq_modEq {a b : ℕ}
    (ha_odd : Odd a) (hb_odd : Odd b) (hab : Nat.Coprime a b)
    (ha_sqf : Squarefree a) (hb_sqf : Squarefree b)
    (hr : ∃ r : ℤ, (a : ℤ) ∣ r ^ 2 - b) (hs : ∃ s : ℤ, (b : ℤ) ∣ s ^ 2 - a) :
    ∃ x y z : ℕ, 0 < z ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 ∧
      Nat.Coprime (a * x) (b * y) ∧ (a % 4 = 1 → b % 4 = 1 → Odd z) := by
  rcases hr with ⟨r, hr⟩; rcases hs with ⟨s, hs⟩
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha_sqf.ne_zero
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb_sqf.ne_zero
  have h2_ab : Nat.Coprime (a * b) 2 := (ha_odd.mul hb_odd).coprime_two_right
  obtain ⟨u, hua', hub, hu2⟩ := int_crt_three hab h2_ab 0 s 1
  obtain ⟨v, hva, hvb', hv2⟩ := int_crt_three hab h2_ab r 0 1
  have hua : (a : ℤ) ∣ u := by simpa only [sub_zero] using hua'
  have hvb : (b : ℤ) ∣ v := by simpa only [sub_zero] using hvb'
  let B : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; u, v, (2 * a * b : ℤ)]
  have hBdet : B.det = (2 * a * b : ℤ) := by
    rw [Matrix.det_fin_three]
    change 1 * 1 * (2 * a * b) - 1 * 0 * v - 0 * 0 * (2 * a * b) + 0 * 0 * u +
      0 * 0 * v - 0 * 1 * u = _; ring
  let α : ℝ := √(2 * (b : ℝ)); let β : ℝ := √(2 * (a : ℝ)); let γ : ℝ := √(2 * (a : ℝ) * (b : ℝ))
  have hvol : 4 * (|B.det| : ℝ) < Real.pi * α * β * γ := by
    have hdet_abs : (|B.det| : ℝ) = 2 * (a : ℝ) * (b : ℝ) := by
      rw [hBdet]; push_cast; exact abs_of_pos (by positivity)
    have hprod : α * β * γ = √2 * (2 * (a : ℝ) * (b : ℝ)) := by
      dsimp only [α, β, γ]
      rw [← Real.sqrt_mul (by positivity), show 2 * (b : ℝ) * (2 * (a : ℝ)) = 2 * (2 * (a : ℝ) * (b : ℝ)) by ring,
        Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt (by positivity)]
    rw [hdet_abs, show Real.pi * α * β * γ = Real.pi * (α * β * γ) by ring, hprod]
    nlinarith [four_lt_pi_mul_sqrt_two, (by positivity : (0 : ℝ) < 2 * (a : ℝ) * (b : ℝ))]
  obtain ⟨c, hw_ne, hw_xy, hw_z⟩ := exists_ne_zero_in_sublattice_elliptic_cylinder B
    (by rw [hBdet]; positivity) (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)) hvol
  let x₀ : ℤ := B.mulVec c 0; let y₀ : ℤ := B.mulVec c 1; let z₀ : ℤ := B.mulVec c 2
  have hx₀ : x₀ = c 0 := by
    rw [show x₀ = B.mulVec c 0 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change 1 * c 0 + 0 * c 1 + 0 * c 2 = c 0; ring
  have hy₀ : y₀ = c 1 := by
    rw [show y₀ = B.mulVec c 1 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change 0 * c 0 + 1 * c 1 + 0 * c 2 = c 1; ring
  have hz₀ : z₀ = u * c 0 + v * c 1 + (2 * a * b : ℤ) * c 2 := by
    rw [show z₀ = B.mulVec c 2 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change u * c 0 + v * c 1 + (2 * a * b : ℤ) * c 2 = _; ring
  have hQ_dvd : ((2 * a * b : ℕ) : ℤ) ∣ (a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 - (1 : ℕ) * z₀ ^ 2 := by
    have hQa : (a : ℤ) ∣ (a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 - (1 : ℕ) * z₀ ^ 2 := by
      have hza : (a : ℤ) ∣ z₀ - r * y₀ := by
        rw [show z₀ - r * y₀ = u * c 0 + (v - r) * c 1 + (a : ℤ) * (2 * (b : ℤ) * c 2) by rw [hz₀, hy₀]; ring]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left hua _) (dvd_mul_of_dvd_left hva _)) (dvd_mul_right _ _)
      rw [show (a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 - (1 : ℕ) * z₀ ^ 2 =
          (a : ℤ) * x₀ ^ 2 - (r ^ 2 - (b : ℤ)) * y₀ ^ 2 - (z₀ - r * y₀) * (z₀ + r * y₀) by push_cast; ring]
      exact dvd_sub (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hr _)) (dvd_mul_of_dvd_left hza _)
    have hQb : (b : ℤ) ∣ (a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 - (1 : ℕ) * z₀ ^ 2 := by
      have hzb : (b : ℤ) ∣ z₀ - s * x₀ := by
        rw [show z₀ - s * x₀ = (u - s) * c 0 + v * c 1 + (b : ℤ) * (2 * (a : ℤ) * c 2) by rw [hz₀, hx₀]; ring]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left hub _) (dvd_mul_of_dvd_left hvb _)) (dvd_mul_right _ _)
      rw [show (a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 - (1 : ℕ) * z₀ ^ 2 =
          (b : ℤ) * y₀ ^ 2 - (s ^ 2 - (a : ℤ)) * x₀ ^ 2 - (z₀ - s * x₀) * (z₀ + s * x₀) by push_cast; ring]
      exact dvd_sub (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hs _)) (dvd_mul_of_dvd_left hzb _)
    have hQ2 : (2 : ℤ) ∣ (a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 - (1 : ℕ) * z₀ ^ 2 := by
      have ha1 : (2 : ℤ) ∣ (a : ℤ) - 1 := by rcases ha_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hb1 : (2 : ℤ) ∣ (b : ℤ) - 1 := by rcases hb_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hz2 : (2 : ℤ) ∣ z₀ - (x₀ + y₀) := by
        rw [show z₀ - (x₀ + y₀) = (u - 1) * c 0 + (v - 1) * c 1 + 2 * ((a : ℤ) * (b : ℤ) * c 2) by rw [hz₀, hx₀, hy₀]; ring]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left hu2 _) (dvd_mul_of_dvd_left hv2 _)) (dvd_mul_right _ _)
      rw [show (a : ℤ) * x₀ ^ 2 + (b : ℤ) * y₀ ^ 2 - (1 : ℕ) * z₀ ^ 2 =
          ((a : ℤ) - 1) * x₀ ^ 2 + ((b : ℤ) - 1) * y₀ ^ 2 + (x₀ ^ 2 - x₀) + (y₀ ^ 2 - y₀) -
          (z₀ ^ 2 - z₀) - (z₀ - (x₀ + y₀)) by push_cast; ring]
      exact dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left ha1 _) (dvd_mul_of_dvd_left hb1 _))
        (two_dvd_sq_sub_self x₀)) (two_dvd_sq_sub_self y₀)) (two_dvd_sq_sub_self z₀)) hz2
    have h := int_dvd_mul_of_coprime h2_ab (int_dvd_mul_of_coprime hab hQa hQb) hQ2
    rwa [show ((a * b * 2 : ℕ) : ℤ) = ((2 * a * b : ℕ) : ℤ) by push_cast; ring] at h
  have hInt_eq := ternary_eq_zero_of_elliptic_cylinder (c := 1) (N := 2 * a * b)
    (by decide) (by positivity) (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    (by rw [Real.sq_sqrt (by positivity)]; push_cast; ring)
    (by rw [Real.sq_sqrt (by positivity)]; push_cast; ring)
    (by rw [Real.sq_sqrt (by positivity)]; push_cast; ring)
    hw_xy hw_z hQ_dvd
  obtain ⟨x, y, z, hz_pos, heq1, hgcd⟩ := int_ternary_to_nat_primitive ha_pos hb_pos hw_ne hInt_eq
  have heq : a * x ^ 2 + b * y ^ 2 = z ^ 2 := by simpa only [one_mul] using heq1
  have hcop : Nat.Coprime (a * x) (b * y) := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hcontra : ∀ (hpx : p ∣ x) (hpy : p ∣ y), False := fun hpx hpy => by
      have hpz : p ∣ z := hp.dvd_of_dvd_pow (heq ▸ dvd_add
        (dvd_mul_of_dvd_right (dvd_pow hpx two_ne_zero) a)
        (dvd_mul_of_dvd_right (dvd_pow hpy two_ne_zero) b))
      exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd hpx (Nat.dvd_gcd hpy hpz))
    rcases hp.dvd_mul.mp (hpdvd.trans (Nat.gcd_dvd_left _ _)) with hpa | hpx <;>
      rcases hp.dvd_mul.mp (hpdvd.trans (Nat.gcd_dvd_right _ _)) with hpb | hpy
    · exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    · have hpz : p ∣ z := hp.dvd_of_dvd_pow (heq ▸ dvd_add (dvd_mul_of_dvd_left hpa _)
        (dvd_mul_of_dvd_right (dvd_pow hpy two_ne_zero) b))
      exact hcontra (prime_dvd_of_squarefree_dvd_mul_sq hp ha_sqf hpa
        ((Nat.dvd_add_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) b)).mp
          (heq ▸ pow_dvd_pow_of_dvd hpz 2))) hpy
    · have hpz : p ∣ z := hp.dvd_of_dvd_pow (heq ▸ dvd_add
        (dvd_mul_of_dvd_right (dvd_pow hpx two_ne_zero) a) (dvd_mul_of_dvd_left hpb _))
      exact hcontra hpx (prime_dvd_of_squarefree_dvd_mul_sq hp hb_sqf hpb
        ((Nat.dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpx 2) a)).mp
          (heq ▸ pow_dvd_pow_of_dvd hpz 2)))
    · exact hcontra hpx hpy
  have hodd_z : a % 4 = 1 → b % 4 = 1 → Odd z := by
    intro ha4 hb4; by_contra hz_not_odd
    rw [Nat.not_odd_iff_even] at hz_not_odd; rcases hz_not_odd with ⟨kz, hkz⟩
    have hz2_mod : z ^ 2 % 4 = 0 := by rw [show z ^ 2 = 4 * kz ^ 2 by rw [hkz]; ring]; omega
    obtain ⟨hx_even, hy_even⟩ := even_and_even_of_sq_mod_four_eq_zero
      (by rw [← mod_four_lin_sq_sum_eq ha4 hb4, heq]; exact hz2_mod)
    have h2g : 2 ∣ Nat.gcd x (Nat.gcd y z) := Nat.dvd_gcd hx_even (Nat.dvd_gcd hy_even ⟨kz, by omega⟩)
    rw [hgcd] at h2g; omega
  exact ⟨x, y, z, hz_pos, heq, hcop, hodd_z⟩

/-- **Legendre's Ternary Theorem (Case 1, Legendre symbol form)**: for odd coprime squarefree
`a, b` with `(b / p) = 1` for all `p ∣ a` and `(a / q) = 1` for all `q ∣ b`, there exists a
primitive positive solution `a * x ^ 2 + b * y ^ 2 = z ^ 2` with `Nat.Coprime (a * x) (b * y)` and
`Odd z` whenever `a ≡ b ≡ 1 [4]`. -/
theorem legendre_ternary_exists_primitive_sol {a b : ℕ}
    (ha_odd : Odd a) (hb_odd : Odd b) (hab : Nat.Coprime a b)
    (ha_sqf : Squarefree a) (hb_sqf : Squarefree b)
    (hba : ∀ p ∈ a.primeFactors, ∀ [Fact p.Prime], legendreSym p (b : ℤ) = 1)
    (hab_leg : ∀ q ∈ b.primeFactors, ∀ [Fact q.Prime], legendreSym q (a : ℤ) = 1) :
    ∃ x y z : ℕ, 0 < z ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 ∧
      Nat.Coprime (a * x) (b * y) ∧ (a % 4 = 1 → b % 4 = 1 → Odd z) :=
  legendre_ternary_exists_primitive_sol_of_sq_modEq ha_odd hb_odd hab ha_sqf hb_sqf
    (exists_sq_modEq_of_forall_primeFactors_legendreSym_eq_one ha_sqf hba)
    (exists_sq_modEq_of_forall_primeFactors_legendreSym_eq_one hb_sqf hab_leg)

/-! ### Block 3: Legendre's Theorem Case 2 (`x² + d y² = 2 z²`) -/

/-- **Legendre's Ternary Theorem (Case 2, congruence form)**: for squarefree `d ≡ 1 [4]` with
`2` a square mod `d`, Mordell's 3D Minkowski cylinder produces odd `x, y, z` with
`Nat.Coprime x (d * y)` and `x ^ 2 + d * y ^ 2 = 2 * z ^ 2`. -/
theorem legendre_two_sq_exists_primitive_sol_of_sq_modEq {d : ℕ}
    (hd4 : d % 4 = 1) (hd_sqf : Squarefree d)
    (hr : ∃ r : ℤ, (d : ℤ) ∣ r ^ 2 - 2) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ Nat.Coprime x (d * y) ∧
      x ^ 2 + d * y ^ 2 = 2 * z ^ 2 := by
  rcases hr with ⟨r, hr⟩
  have hd_pos : 0 < d := by omega
  have hd_cop2 : Nat.Coprime d 2 := (Nat.odd_iff.mpr (by omega)).coprime_two_right
  have hd_cop4 : Nat.Coprime d 4 := hd_cop2.pow_right 2
  obtain ⟨u, hud, hu2⟩ := int_crt hd_cop2 r 1
  let B : Matrix (Fin 3) (Fin 3) ℤ := !![(2 * d : ℤ), 0, u; 0, 2, 1; 0, 0, 1]
  have hBdet : B.det = (4 * d : ℤ) := by
    rw [Matrix.det_fin_three]
    change (2 * d : ℤ) * 2 * 1 - (2 * d : ℤ) * 1 * 0 - 0 * 0 * 1 + 0 * 1 * 0 +
      u * 0 * 0 - u * 2 * 0 = _; ring
  let α : ℝ := 2 * √(d : ℝ); let β : ℝ := 2; let γ : ℝ := √(2 * (d : ℝ))
  have hvol : 4 * (|B.det| : ℝ) < Real.pi * α * β * γ := by
    have hdet_abs : (|B.det| : ℝ) = 4 * (d : ℝ) := by
      rw [hBdet]; push_cast; exact abs_of_pos (by positivity)
    have hprod : α * β * γ = 4 * √2 * (d : ℝ) := by
      dsimp only [α, β, γ]
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
        show 2 * √(d : ℝ) * 2 * (√2 * √(d : ℝ)) = 4 * √2 * (√(d : ℝ) * √(d : ℝ)) by ring,
        Real.mul_self_sqrt (by positivity)]
    rw [hdet_abs, show Real.pi * α * β * γ = Real.pi * (α * β * γ) by ring, hprod]
    nlinarith [four_lt_pi_mul_sqrt_two, (Nat.cast_pos.mpr hd_pos : (0 : ℝ) < d)]
  obtain ⟨c, hw_ne, hw_xy, hw_z⟩ := exists_ne_zero_in_sublattice_elliptic_cylinder B
    (by rw [hBdet]; positivity) (by positivity) (by positivity) (by positivity) hvol
  let x₀ : ℤ := B.mulVec c 0; let y₀ : ℤ := B.mulVec c 1; let z₀ : ℤ := B.mulVec c 2
  have hx₀ : x₀ = 2 * (d : ℤ) * c 0 + u * c 2 := by
    rw [show x₀ = B.mulVec c 0 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change (2 * d : ℤ) * c 0 + 0 * c 1 + u * c 2 = _; ring
  have hy₀ : y₀ = 2 * c 1 + c 2 := by
    rw [show y₀ = B.mulVec c 1 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change 0 * c 0 + 2 * c 1 + 1 * c 2 = _; ring
  have hz₀ : z₀ = c 2 := by
    rw [show z₀ = B.mulVec c 2 from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change 0 * c 0 + 0 * c 1 + 1 * c 2 = _; ring
  have hQ_dvd : ((4 * d : ℕ) : ℤ) ∣ (1 : ℕ) * x₀ ^ 2 + (d : ℤ) * y₀ ^ 2 - (2 : ℕ) * z₀ ^ 2 := by
    have hQd : (d : ℤ) ∣ (1 : ℕ) * x₀ ^ 2 + (d : ℤ) * y₀ ^ 2 - (2 : ℕ) * z₀ ^ 2 := by
      have hxd : (d : ℤ) ∣ x₀ - r * z₀ := by
        rw [show x₀ - r * z₀ = (d : ℤ) * (2 * c 0) + (u - r) * c 2 by rw [hx₀, hz₀]; ring]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hud _)
      rw [show (1 : ℕ) * x₀ ^ 2 + (d : ℤ) * y₀ ^ 2 - (2 : ℕ) * z₀ ^ 2 =
          (x₀ - r * z₀) * (x₀ + r * z₀) + (r ^ 2 - 2) * z₀ ^ 2 + (d : ℤ) * y₀ ^ 2 by push_cast; ring]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left hxd _) (dvd_mul_of_dvd_left hr _)) (dvd_mul_right _ _)
    have hQ4 : (4 : ℤ) ∣ (1 : ℕ) * x₀ ^ 2 + (d : ℤ) * y₀ ^ 2 - (2 : ℕ) * z₀ ^ 2 := by
      have hxz2 : (2 : ℤ) ∣ x₀ - z₀ := by
        rw [show x₀ - z₀ = 2 * ((d : ℤ) * c 0) + (u - 1) * c 2 by rw [hx₀, hz₀]; ring]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hu2 _)
      have hxz4 : (4 : ℤ) ∣ x₀ ^ 2 - z₀ ^ 2 := by
        rcases hxz2 with ⟨m, hm⟩
        exact ⟨m * (z₀ + m), by rw [show x₀ = z₀ + 2 * m by linarith]; ring⟩
      have hyz4 : (4 : ℤ) ∣ y₀ ^ 2 - z₀ ^ 2 := ⟨c 1 * (z₀ + c 1), by rw [hy₀, hz₀]; ring⟩
      have hd1_4 : (4 : ℤ) ∣ (d : ℤ) - 1 := ⟨((d / 4 : ℕ) : ℤ), by omega⟩
      rw [show (1 : ℕ) * x₀ ^ 2 + (d : ℤ) * y₀ ^ 2 - (2 : ℕ) * z₀ ^ 2 =
          (x₀ ^ 2 - z₀ ^ 2) + (d : ℤ) * (y₀ ^ 2 - z₀ ^ 2) + ((d : ℤ) - 1) * z₀ ^ 2 by push_cast; ring]
      exact dvd_add (dvd_add hxz4 (dvd_mul_of_dvd_right hyz4 _)) (dvd_mul_of_dvd_left hd1_4 _)
    have h := int_dvd_mul_of_coprime hd_cop4 hQd hQ4
    rwa [show ((d * 4 : ℕ) : ℤ) = ((4 * d : ℕ) : ℤ) by push_cast; ring] at h
  have hInt_eq := ternary_eq_zero_of_elliptic_cylinder (a := 1) (b := d) (c := 2) (N := 4 * d)
    (by decide) (by positivity) (by positivity) (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring)
    (by push_cast; ring)
    (by rw [Real.sq_sqrt (by positivity)]; push_cast; ring)
    hw_xy hw_z hQ_dvd
  obtain ⟨x, y, z, _, heq1, hgcd⟩ := int_ternary_to_nat_primitive (by decide) hd_pos hw_ne hInt_eq
  have heq : x ^ 2 + d * y ^ 2 = 2 * z ^ 2 := by simpa only [one_mul] using heq1
  have hmod4 : ((x % 2) ^ 2 + (y % 2) ^ 2) % 4 = (2 * z ^ 2) % 4 := by
    have := mod_four_lin_sq_sum_eq (a := 1) (b := d) (x := x) (y := y) (by decide) hd4
    rw [one_mul, heq] at this; exact this.symm
  have hodd_z : Odd z := by
    by_contra hz_not_odd
    rw [Nat.not_odd_iff_even] at hz_not_odd; rcases hz_not_odd with ⟨kz, hkz⟩
    obtain ⟨hx_even, hy_even⟩ := even_and_even_of_sq_mod_four_eq_zero
      (hmod4.trans (by rw [show 2 * z ^ 2 = 4 * (2 * kz ^ 2) by rw [hkz]; ring]; omega))
    have h2g : 2 ∣ Nat.gcd x (Nat.gcd y z) := Nat.dvd_gcd hx_even (Nat.dvd_gcd hy_even ⟨kz, by omega⟩)
    rw [hgcd] at h2g; omega
  have hodd_xy : Odd x ∧ Odd y := by
    rcases hodd_z with ⟨kz, hkz⟩
    exact odd_and_odd_of_sq_mod_four_eq_two
      (hmod4.trans (by rw [show 2 * z ^ 2 = 4 * (2 * kz ^ 2 + 2 * kz) + 2 by rw [hkz]; ring]; omega))
  have hcop : Nat.Coprime x (d * y) := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpdy : p ∣ d * y := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hp2_ne : p ≠ 2 := by
      rintro rfl; rcases hodd_xy.1 with ⟨k, hk⟩; rcases hpx with ⟨m, hm⟩; omega
    have hpz : p ∣ z := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp (by
      rw [← heq]
      rcases hp.dvd_mul.mp hpdy with hpd | hpy
      · exact dvd_add (dvd_pow hpx two_ne_zero) (dvd_mul_of_dvd_left hpd _)
      · exact dvd_add (dvd_pow hpx two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hpy two_ne_zero) d))).resolve_left
      (fun h2 => hp2_ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)))
    have hpy : p ∣ y := (hp.dvd_mul.mp hpdy).elim
      (fun hpd => prime_dvd_of_squarefree_dvd_mul_sq hp hd_sqf hpd
        ((Nat.dvd_add_right (pow_dvd_pow_of_dvd hpx 2)).mp
          (heq ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpz 2) 2))) id
    exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd hpx (Nat.dvd_gcd hpy hpz))
  exact ⟨x, y, z, hodd_xy.1, hodd_xy.2, hodd_z, hcop, heq⟩

/-- **Legendre's Ternary Theorem (Case 2, mod-8 prime-factor form)**: for any squarefree `d ≡ 1 [4]`
whose prime factors are all `≡ 1` or `7 (mod 8)`, there exist odd `x, y, z : ℕ` with
`Nat.Coprime x (d * y)` and `x ^ 2 + d * y ^ 2 = 2 * z ^ 2`. -/
theorem legendre_two_sq_exists_primitive_sol {d : ℕ}
    (hd4 : d % 4 = 1) (hd_sqf : Squarefree d)
    (hd_qr : ∀ p ∈ d.primeFactors, p % 8 = 1 ∨ p % 8 = 7) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ Nat.Coprime x (d * y) ∧
      x ^ 2 + d * y ^ 2 = 2 * z ^ 2 := by
  refine legendre_two_sq_exists_primitive_sol_of_sq_modEq hd4 hd_sqf
    (exists_sq_modEq_of_forall_primeFactors_legendreSym_eq_one hd_sqf fun p hp _ => ?_)
  have hp8 : p % 8 = 1 ∨ p % 8 = 7 := hd_qr p hp
  have hp2 : p ≠ 2 := by omega
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := fun h0 => hp2
    ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0))
  exact (legendreSym.eq_one_iff p h2ne).mpr (by rw [Int.cast_ofNat]; exact (ZMod.exists_sq_eq_two_iff hp2).mpr hp8)

/-! ### Block 4: Prime `p ≡ 1 [8]` Corollary and Concrete Calibrations -/

/-- Every prime `p ≡ 1 [8]` admits a primitive odd representation `x ^ 2 + p * y ^ 2 = 2 * z ^ 2`
with `Nat.Coprime x (p * y)`. -/
theorem exists_two_sq_of_prime_mod_eight_eq_one {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ Nat.Coprime x (p * y) ∧
      x ^ 2 + p * y ^ 2 = 2 * z ^ 2 := by
  refine legendre_two_sq_exists_primitive_sol (by omega) hp.squarefree fun q hq => ?_
  rw [hp.primeFactors, Finset.mem_singleton] at hq
  exact Or.inl (hq ▸ hp8)

/-- Concrete calibration for Case 1: `(a, b) = (5, 29)` with `5 * 2 ^ 2 + 29 * 1 ^ 2 = 7 ^ 2`. -/
theorem calibration_legendre_5_29 :
    0 < 7 ∧ 5 * 2 ^ 2 + 29 * 1 ^ 2 = 7 ^ 2 ∧ Nat.Coprime (5 * 2) (29 * 1) ∧ Odd 7 :=
  ⟨by decide, by decide, by decide, ⟨3, by decide⟩⟩

/-- Concrete calibration for Case 2 / `p ≡ 1 [8]`: `p = 17` with `1 ^ 2 + 17 * 1 ^ 2 = 2 * 3 ^ 2`. -/
theorem calibration_two_sq_17 :
    Odd 1 ∧ Odd 1 ∧ Odd 3 ∧ Nat.Coprime 1 (17 * 1) ∧ 1 ^ 2 + 17 * 1 ^ 2 = 2 * 3 ^ 2 :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩

/-- Concrete calibration for Case 2 / `p ≡ 1 [8]`: `p = 89` with `3 ^ 2 + 89 * 1 ^ 2 = 2 * 7 ^ 2`. -/
theorem calibration_two_sq_89 :
    Odd 3 ∧ Odd 1 ∧ Odd 7 ∧ Nat.Coprime 3 (89 * 1) ∧ 3 ^ 2 + 89 * 1 ^ 2 = 2 * 7 ^ 2 :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, by decide, by decide⟩

end Strategy.Proofs
