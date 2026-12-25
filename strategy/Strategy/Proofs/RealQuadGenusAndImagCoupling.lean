module

public import Assumptions.Helpers
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent
public import Strategy.Proofs.ImagQuadUniversalDescentAndGenus
public import Strategy.Proofs.RealQuadStormerPellAndRunge

import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.ImagQuadHigherBoundsAndFermatCoupling

/-!
# Real-Quadratic Gauss Genus Theory, Simultaneous Real × Imaginary OPN Coupling & `s_B` Bounds

1. `RealQuadField D = ℚ(√D)`, `realQuadClassNumber D`, and `realQuad_genus_of_genPell` (`2^(t-2) ∣ h(D)`
   for `D % 4 = 2 ∨ D % 8 = 1`, `2^(t-1) ∣ h(D)` for `D % 4 = 3`) via generalized Pell split rigidity.
2. Breakthrough `no_alt_sigma_eq_ell_sq_of_odd_pow_ge_three` (`(p^(ℓ^a) + 1) / (p + 1) ≠ ℓ * w^2`)
   and OPN bounds `opn_alpha_ge_five_sB_lower_bound_and_composite_s` (`2 * ℓ + 1 ≤ s_B`, `2 ≤ ω(P.s)`).
3. Simultaneous Real × Imaginary OPN coupling `opn_simultaneous_imag_real_quad_coupling` and
   anti-spoof / sharpness filter `descartesSpoof_realQuad_genus_filter` (`2 ∣ h(70)`, `2 ∣ h(155)`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset NumberField
open scoped nonZeroDivisors sigma

/-! ### Section 1 — Real-Quadratic Field, Wide Class Number & Pure-Mathlib Gauss Genus Theory -/

/-- The real quadratic field `ℚ(√D)` realized as `QuadraticAlgebra ℚ (D : ℚ) 0`. -/
abbrev RealQuadField (D : ℕ) := QuadraticAlgebra ℚ (D : ℚ) 0

/-- For every squarefree `D > 1`, `(D : ℚ)` is not a square in `ℚ`. -/
theorem not_isSquare_natCast_of_squarefree {D : ℕ} (hD1 : 1 < D) (hsq : Squarefree D) : ¬ IsSquare (D : ℚ) := by
  rintro ⟨r, hr⟩
  have hmul : r.num.natAbs ^ 2 = D * r.den ^ 2 := Int.natCast_inj.mp (by
    have hq : (r.num : ℚ) ^ 2 = (D : ℚ) * (r.den : ℚ) ^ 2 := by rw [← Rat.mul_den_eq_num, sq]; linear_combination -(r.den : ℚ) ^ 2 * hr
    push_cast; rw [sq_abs]; exact_mod_cast hq)
  have hden1 : r.den = 1 := by
    have h1 : r.den ^ 2 ∣ 1 := by rw [← ((r.reduced.symm.pow_left 2).pow_right 2).gcd_eq_one, Nat.dvd_gcd_iff]; exact ⟨dvd_refl _, ⟨D, by rw [hmul, mul_comm]⟩⟩
    have := Nat.le_of_dvd Nat.one_pos h1; have := Nat.pos_of_ne_zero r.den_ne_zero; nlinarith
  rw [hden1, one_pow, mul_one] at hmul
  have : 1 < r.num.natAbs := by by_contra h; have := Nat.pow_le_pow_left (by omega : r.num.natAbs ≤ 1) 2; omega
  exact (Nat.isUnit_iff.not.mpr (by omega)) (hsq r.num.natAbs (by rw [← hmul, sq]))

/-- Wide class number `h(D)` of `ℚ(√D)` for non-square `D` (`1` for squares; zero global `instance`). -/
@[expose] noncomputable def realQuadClassNumber (D : ℕ) : ℕ :=
  open Classical in
  if h : ¬ IsSquare (D : ℚ) then letI : Fact (¬ IsSquare (D : ℚ)) := ⟨h⟩; NumberField.classNumber (RealQuadField D) else 1

theorem realQuadClassNumber_eq {D : ℕ} (hns : ¬ IsSquare (D : ℚ)) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨hns⟩; realQuadClassNumber D = NumberField.classNumber (RealQuadField D) := by
  classical dsimp only [realQuadClassNumber]; exact dite_eq_left hns

private noncomputable def realQuad_ringOfIntegersEquiv_mod4_ne1 {D : ℕ} (hD1 : 1 < D) (hsq : Squarefree D) (hm : D % 4 = 2 ∨ D % 4 = 3) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_natCast_of_squarefree hD1 hsq⟩
    𝓞 (RealQuadField D) ≃+* QuadraticAlgebra ℤ (D : ℤ) 0 :=
  letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_natCast_of_squarefree hD1 hsq⟩
  letI : Fact (¬ IsSquare (QuadraticAlgebra.discr (((D : ℤ) : ℚ)) ((0 : ℤ) : ℚ))) := ⟨by rw [QuadraticAlgebra.discr_def]; push_cast; rintro ⟨r, hr⟩; exact not_isSquare_natCast_of_squarefree hD1 hsq ⟨r / 2, by linarith⟩⟩
  have hfd : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (D : ℤ) 0) := by
    rw [show QuadraticAlgebra.discr (D : ℤ) 0 = 4 * (D : ℤ) by rw [QuadraticAlgebra.discr_def]; ring, Int.isFundamentalDiscr_four_mul]; exact ⟨Int.squarefree_natCast.mpr hsq, hm.imp (fun h ↦ by omega) (fun h ↦ by omega)⟩
  let eK : QuadraticAlgebra ℚ ((D : ℤ) : ℚ) ((0 : ℤ) : ℚ) ≃ₐ[ℚ] RealQuadField D := QuadraticAlgebra.changeGeneratorEquiv (D : ℚ) 0 1 0
    (by simp only [Units.val_one, one_pow, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), one_mul, Int.cast_natCast]) (by simp only [Units.val_one, mul_zero, add_zero, Int.cast_zero])
  ((QuadraticAlgebra.Int.algEquivIntegralClosure hfd).toRingEquiv.trans (RingOfIntegers.mapRingEquiv eK.toRingEquiv)).symm

private noncomputable def realQuad_ringOfIntegersEquiv_mod4_eq1 {D : ℕ} (hD1 : 1 < D) (hsq : Squarefree D) (hm : D % 4 = 1) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_natCast_of_squarefree hD1 hsq⟩
    𝓞 (RealQuadField D) ≃+* QuadraticAlgebra ℤ (((D - 1) / 4 : ℕ) : ℤ) 1 :=
  letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_natCast_of_squarefree hD1 hsq⟩
  let c : ℕ := (D - 1) / 4
  have hdiscr_q : QuadraticAlgebra.discr (((c : ℤ) : ℚ)) ((1 : ℤ) : ℚ) = (D : ℚ) := by
    rw [QuadraticAlgebra.discr_def]; push_cast; have hq : ((4 * c + 1 : ℕ) : ℚ) = (D : ℚ) := congrArg Nat.cast (by omega : 4 * c + 1 = D); push_cast at hq; linarith
  have hfd : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (c : ℤ) 1) := by
    rw [show QuadraticAlgebra.discr (c : ℤ) 1 = 4 * (c : ℤ) + 1 by rw [QuadraticAlgebra.discr_def]; ring, Int.isFundamentalDiscr_four_mul_add_one, show 4 * (c : ℤ) + 1 = (D : ℤ) by omega]; exact Int.squarefree_natCast.mpr hsq
  letI : Fact (¬ IsSquare (QuadraticAlgebra.discr (((c : ℤ) : ℚ)) ((1 : ℤ) : ℚ))) := ⟨by rw [hdiscr_q]; exact not_isSquare_natCast_of_squarefree hD1 hsq⟩
  letI : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let eK := (QuadraticAlgebra.algEquivDiscrZero (((c : ℤ) : ℚ)) ((1 : ℤ) : ℚ)).trans (QuadraticAlgebra.changeGeneratorEquiv (D : ℚ) 0 1 0
    (by simp only [Units.val_one, one_pow, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), one_mul]; exact hdiscr_q) (by simp only [Units.val_one, mul_zero, add_zero]))
  ((QuadraticAlgebra.Int.algEquivIntegralClosure hfd).toRingEquiv.trans (RingOfIntegers.mapRingEquiv eK.toRingEquiv)).symm

private lemma ideal_sq_le_span_of_mul_mem' {R : Type*} [CommRing R] {a b : R} (hb : b * b ∈ Ideal.span {a}) : (Ideal.span {a, b}) ^ 2 ≤ Ideal.span {a} := by
  rw [sq, Ideal.span_mul_span, Ideal.span_le]; rintro z ⟨x, hx, y, hy, rfl⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hx2
  · exact Ideal.mul_mem_right y _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Set.mem_singleton_iff.mp hx2]; rcases Set.mem_insert_iff.mp hy with rfl | hy2
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Set.mem_singleton_iff.mp hy2]; exact hb

private lemma ideal_sq_eq_span_of_sq_eq_pos_nat {R : Type*} [CommRing R] {D q : ℕ} (hsq : Squarefree D) (hq : q.Prime) (hqD : q ∣ D) {η : R}
    (hη : η * η = ((D : ℕ) : R)) : (Ideal.span {(q : R), η}) ^ 2 = Ideal.span {(q : R)} := by
  have hqD_eq : q * (D / q) = D := Nat.mul_div_cancel' hqD
  refine le_antisymm (ideal_sq_le_span_of_mul_mem' (by rw [hη, ← hqD_eq, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))) ?_
  rw [Ideal.span_singleton_le_iff_mem, sq]
  have hcop : Nat.Coprime q (D / q) := Nat.coprime_of_dvd fun r hr hrq hrd ↦ by rcases (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq with rfl; exact hq.not_isUnit (hsq r (hqD_eq ▸ mul_dvd_mul_left r hrd))
  have hq_eq : (q : R) = ((q : R) * (q : R)) * (Nat.gcdA q (D / q) : R) + (η * η) * (Nat.gcdB q (D / q) : R) := by
    have hb := Nat.gcd_eq_gcd_ab q (D / q); rw [hcop.gcd_eq_one, Nat.cast_one] at hb
    have h2 := congrArg ((q : R) * ·) (show (1 : R) = (q : R) * (Nat.gcdA q (D / q) : R) + ((D / q : ℕ) : R) * (Nat.gcdB q (D / q) : R) by simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := R)) hb)
    rwa [mul_one, mul_add, ← mul_assoc, ← mul_assoc, show (q : R) * ((D / q : ℕ) : R) = η * η by rw [← Nat.cast_mul, hqD_eq, hη]] at h2
  have hmem : ((q : R) * (q : R)) * (Nat.gcdA q (D / q) : R) + (η * η) * (Nat.gcdB q (D / q) : R) ∈ Ideal.span {(q : R), η} * Ideal.span {(q : R), η} :=
    Submodule.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (Set.mem_insert _ _))))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  rwa [← hq_eq] at hmem

private lemma ideal_sq_eq_span_two_pos_mod4_eq3 {D : ℕ} (hD3 : D % 4 = 3) :
    (Ideal.span {(2 : QuadraticAlgebra ℤ (D : ℤ) 0), 1 + QuadraticAlgebra.omega}) ^ 2 = Ideal.span {(2 : QuadraticAlgebra ℤ (D : ℤ) 0)} := by
  have h1ω_sq : ((1 : QuadraticAlgebra ℤ (D : ℤ) 0) + QuadraticAlgebra.omega) * (1 + QuadraticAlgebra.omega) = (2 : QuadraticAlgebra ℤ (D : ℤ) 0) * ⟨2 * ((D / 4 : ℕ) : ℤ) + 2, 1⟩ := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> omega
  refine le_antisymm (ideal_sq_le_span_of_mul_mem' (by rw [h1ω_sq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))) ?_
  rw [Ideal.span_singleton_le_iff_mem, sq]
  have h2_id : (2 : QuadraticAlgebra ℤ (D : ℤ) 0) = (1 + QuadraticAlgebra.omega) * (1 + QuadraticAlgebra.omega) - 2 * (1 + QuadraticAlgebra.omega) - ((D / 4 : ℕ) : QuadraticAlgebra ℤ (D : ℤ) 0) * (2 * 2) := by
    ext <;> simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] <;> omega
  have h2m : (2 : QuadraticAlgebra ℤ (D : ℤ) 0) ∈ Ideal.span {(2 : QuadraticAlgebra ℤ (D : ℤ) 0), 1 + QuadraticAlgebra.omega} := Ideal.subset_span (Set.mem_insert _ _)
  have h1m : (1 + QuadraticAlgebra.omega : QuadraticAlgebra ℤ (D : ℤ) 0) ∈ Ideal.span {(2 : QuadraticAlgebra ℤ (D : ℤ) 0), 1 + QuadraticAlgebra.omega} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmem : (1 + QuadraticAlgebra.omega) * (1 + QuadraticAlgebra.omega) - 2 * (1 + QuadraticAlgebra.omega) - ((D / 4 : ℕ) : QuadraticAlgebra ℤ (D : ℤ) 0) * (2 * 2) ∈
      Ideal.span {(2 : QuadraticAlgebra ℤ (D : ℤ) 0), 1 + QuadraticAlgebra.omega} * Ideal.span {(2 : QuadraticAlgebra ℤ (D : ℤ) 0), 1 + QuadraticAlgebra.omega} :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Ideal.mul_mem_mul h1m h1m) (Ideal.mul_mem_mul h2m h1m)) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2m h2m))
  rwa [← h2_id] at hmem

private lemma primeFactors_eq_of_prod_eq {A : Finset ℕ} {m : ℕ} (hpr : ∀ q ∈ A, q.Prime) (hprod : ∏ q ∈ A, q = m) : A = m.primeFactors := by
  ext q; rw [Nat.mem_primeFactors]; exact ⟨fun hqA ↦ ⟨hpr q hqA, hprod ▸ Finset.dvd_prod_of_mem id hqA, hprod ▸ (Finset.prod_pos fun r hr ↦ (hpr r hr).pos).ne'⟩,
    fun ⟨hq, hqm, _⟩ ↦ by obtain ⟨r, hrA, hqr⟩ := hq.prime.exists_mem_finset_dvd (hprod.symm ▸ hqm); rwa [(Nat.prime_dvd_prime_iff_eq hq (hpr r hrA)).mp hqr]⟩

private lemma realQuad_genus_reduce {D c : ℕ} {u v : ℤ} {A : Finset ℕ} (hsq : Squarefree D) (hsub : A ⊆ D.primeFactors)
    (heq : (u ^ 2 - (D : ℤ) * v ^ 2).natAbs = c * ∏ q ∈ A, q) :
    let mA := ∏ q ∈ A, q; let mB := ∏ q ∈ D.primeFactors \ A, q
    ∃ u₀ : ℕ, mA * mB = D ∧ (mA * u₀ ^ 2 = c + mB * v.natAbs ^ 2 ∨ mB * v.natAbs ^ 2 = c + mA * u₀ ^ 2) ∧ mA * u₀ = u.natAbs := by
  set mA := ∏ q ∈ A, q; set mB := ∏ q ∈ D.primeFactors \ A, q
  have hAB : mA * mB = D := by rw [mul_comm, Finset.prod_sdiff hsub, Nat.prod_primeFactors_of_squarefree hsq]
  have hmA_pos : 0 < mA := Nat.pos_of_ne_zero fun h0 ↦ hsq.ne_zero (by rw [← hAB, h0, zero_mul])
  have hmA_sq : Squarefree mA := hsq.squarefree_of_dvd ⟨mB, hAB.symm⟩; have hpm := Int.natAbs_eq_iff.mp heq
  have hmA_dvd_u2 : mA ∣ u.natAbs ^ 2 := Int.natCast_dvd_natCast.mp (by
    push_cast; rw [sq_abs]; have hD : (mA : ℤ) ∣ (D : ℤ) * v ^ 2 := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr ⟨mB, hAB.symm⟩) _
    exact hpm.elim (fun h ↦ (show u ^ 2 = (D : ℤ) * v ^ 2 + (c : ℤ) * mA by push_cast at h; linarith) ▸ dvd_add hD (dvd_mul_left _ _))
      (fun h ↦ (show u ^ 2 = (D : ℤ) * v ^ 2 - (c : ℤ) * mA by push_cast at h; linarith) ▸ dvd_sub hD (dvd_mul_left _ _)))
  have hmA_dvd_u : mA ∣ u.natAbs := by
    by_cases hu0 : u.natAbs = 0; · rw [hu0]; exact dvd_zero mA
    · rw [← Nat.factorization_le_iff_dvd hmA_sq.ne_zero hu0]; intro p; by_cases hp : p.Prime
      · have hle2 := (Nat.factorization_le_iff_dvd hmA_sq.ne_zero (pow_ne_zero 2 hu0)).mpr hmA_dvd_u2 p; rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hle2
        have : mA.factorization p ≤ 1 := by by_contra h2; exact hp.not_isUnit (hmA_sq p (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hmA_sq.ne_zero).mpr (by omega)))
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime mA hp]; exact Nat.zero_le _
  rcases hmA_dvd_u with ⟨u₀, hu₀⟩; refine ⟨u₀, hAB, ?_, hu₀.symm⟩
  have hu_sq : ((mA * (mA * u₀ ^ 2) : ℕ) : ℤ) = u ^ 2 := by rw [show mA * (mA * u₀ ^ 2) = (mA * u₀) ^ 2 by ring, ← hu₀, Nat.cast_pow, Int.natAbs_sq]
  refine hpm.imp (fun h ↦ Nat.mul_left_cancel hmA_pos (Int.natCast_inj.mp (by rw [hu_sq, show mA * (c + mB * v.natAbs ^ 2) = c * mA + D * v.natAbs ^ 2 by rw [← hAB]; ring]; push_cast at h ⊢; rw [sq_abs]; linarith)))
    (fun h ↦ Nat.mul_left_cancel hmA_pos (Int.natCast_inj.mp (by rw [show mA * (c + mA * u₀ ^ 2) = c * mA + mA * (mA * u₀ ^ 2) by ring, Nat.cast_add, hu_sq, show mA * (mB * v.natAbs ^ 2) = D * v.natAbs ^ 2 by rw [← mul_assoc, hAB]]; push_cast at h ⊢; rw [sq_abs]; linarith)))

private lemma realQuad_genus_classify_one {a b u₀ v : ℕ} {A : Finset ℕ} (hsq : Squarefree (a * b)) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hsol : ∃ X Y : ℕ, a * X ^ 2 = 1 + b * Y ^ 2) (hsub : A ⊆ (a * b).primeFactors)
    (heq : (∏ q ∈ A, q) * u₀ ^ 2 = 1 + (∏ q ∈ (a * b).primeFactors \ A, q) * v ^ 2 ∨ (∏ q ∈ (a * b).primeFactors \ A, q) * v ^ 2 = 1 + (∏ q ∈ A, q) * u₀ ^ 2) :
    A = ∅ ∨ A = (a * b).primeFactors ∨ A = a.primeFactors ∨ A = b.primeFactors := by
  set mA := ∏ q ∈ A, q; set mB := ∏ q ∈ (a * b).primeFactors \ A, q
  have hAB : mA * mB = a * b := by rw [mul_comm, Finset.prod_sdiff hsub, Nat.prod_primeFactors_of_squarefree hsq]
  have hmA_pos : 1 ≤ mA := Nat.pos_of_ne_zero fun h0 ↦ hsq.ne_zero (by rw [← hAB, h0, zero_mul])
  have hmB_pos : 1 ≤ mB := Nat.pos_of_ne_zero fun h0 ↦ hsq.ne_zero (by rw [← hAB, h0, mul_zero])
  have hprA : ∀ q ∈ A, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (hsub hq)
  rcases heq with h1 | h2
  · by_cases hmA1 : mA = 1
    · exact Or.inl (by by_contra hne; obtain ⟨q, hq⟩ := Finset.ne_empty_iff_nonempty.mp hne; exact (hprA q hq).not_dvd_one (hmA1 ▸ Finset.dvd_prod_of_mem id hq))
    · exact Or.inr <| Or.inr <| Or.inl <| primeFactors_eq_of_prod_eq hprA (genPell_split_rigidity hsq ha (by omega) (by omega : 2 ≤ mA) hmB_pos hAB hsol ⟨u₀, v, h1⟩).1
  · by_cases hmB1 : mB = 1
    · exact Or.inr <| Or.inl <| Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp (by by_contra hne; obtain ⟨q, hq⟩ := Finset.ne_empty_iff_nonempty.mp hne; exact (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq)).not_dvd_one (hmB1 ▸ Finset.dvd_prod_of_mem id hq)))
    · exact Or.inr <| Or.inr <| Or.inr <| primeFactors_eq_of_prod_eq hprA (genPell_split_rigidity hsq ha (by omega) (by omega : 2 ≤ mB) hmA_pos (by rw [mul_comm, hAB]) hsol ⟨v, u₀, h2⟩).2

private lemma realQuad_genus_core {a b : ℕ} {α₀ β₀ : ℤ} {S : Finset ℕ} (hD1 : 1 < a * b) (hsq : Squarefree (a * b)) (hSpr : ∀ q ∈ S, q.Prime)
    (e : letI : Fact (¬ IsSquare ((a * b : ℕ) : ℚ)) := ⟨not_isSquare_natCast_of_squarefree hD1 hsq⟩; 𝓞 (RealQuadField (a * b)) ≃+* QuadraticAlgebra ℤ α₀ β₀)
    (hJ : ∀ q : S, ∃ J : Ideal (QuadraticAlgebra ℤ α₀ β₀), J ^ 2 = Ideal.span {(q.1 : QuadraticAlgebra ℤ α₀ β₀)})
    (hcl : ∀ A ⊆ S, ∀ γ : QuadraticAlgebra ℤ α₀ β₀, (QuadraticAlgebra.norm γ).natAbs = ∏ q ∈ A, q → A = ∅ ∨ A = (a * b).primeFactors ∨ A = a.primeFactors ∨ A = b.primeFactors) :
    2 ^ (S.card - 2) ∣ realQuadClassNumber (a * b) := by
  classical
  set D := a * b; have hns := not_isSquare_natCast_of_squarefree hD1 hsq; let : Fact (¬ IsSquare (D : ℚ)) := ⟨hns⟩
  have h_absNorm_nat : ∀ q : ℕ, Ideal.absNorm (Ideal.span {(q : 𝓞 (RealQuadField D))}) = q ^ 2 := fun q ↦ by
    rw [Ideal.absNorm_span_singleton, show (q : 𝓞 (RealQuadField D)) = algebraMap ℤ _ (q : ℤ) by simp only [map_natCast], Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, QuadraticAlgebra.finrank_eq_two, Int.natAbs_pow, Int.natAbs_natCast]
  choose J hJsq using hJ; let I : ↥S → Ideal (𝓞 (RealQuadField D)) := fun q ↦ (J q).map e.symm.toRingHom
  have hI_sq : ∀ q : S, (I q) ^ 2 = Ideal.span {(q.1 : 𝓞 (RealQuadField D))} := fun q ↦ by dsimp only [I]; rw [← Ideal.map_pow, hJsq q, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast]
  have hI_ne0 : ∀ q : S, I q ≠ 0 := fun q h0 ↦ (pow_pos (hSpr q.1 q.2).pos 2).ne (by have hN := congrArg Ideal.absNorm (hI_sq q); rwa [h0, zero_pow (by decide), Ideal.zero_eq_bot, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl, h_absNorm_nat q.1] at hN)
  let I0 : ↥S → (Ideal (𝓞 (RealQuadField D)))⁰ := fun q ↦ ⟨I q, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_ne0 q)⟩; let emb : ↥S ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hC_sq : ∀ q : S, (ClassGroup.mk0 (I0 q)) ^ 2 = 1 := fun q ↦ by rw [← map_pow, ClassGroup.mk0_eq_one_iff]; exact ⟨(q.1 : 𝓞 _), hI_sq q⟩
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ (show z.val = 0 ∨ z.val = 1 by have := z.val_lt; omega).imp (ZMod.val_eq_zero z).mp fun h ↦ by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_one]
  let φ : (↥S → Multiplicative (ZMod 2)) →* ClassGroup (𝓞 (RealQuadField D)) :=
    { toFun := fun f ↦ ∏ q : S, (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q)).val
      map_one' := by simp only [Pi.one_apply, toAdd_one, ZMod.val_zero, pow_zero, Finset.prod_const_one]
      map_mul' := fun f g ↦ by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun q _ ↦ ?_; change (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q) + Multiplicative.toAdd (g q)).val = _
        rcases hz2 (Multiplicative.toAdd (f q)) with ha' | ha' <;> rcases hz2 (Multiplicative.toAdd (g q)) with hb' | hb' <;> rw [ha', hb']
        · simp only [add_zero, ZMod.val_zero, pow_zero, mul_one]
        · simp only [zero_add, ZMod.val_zero, pow_zero, one_mul]
        · simp only [add_zero, ZMod.val_zero, pow_zero, mul_one]
        · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp only [ZMod.val_zero, pow_zero, ZMod.val_one, pow_one, ← sq, hC_sq q] }
  let supp : (↥S → Multiplicative (ZMod 2)) → Finset ↥S := fun f ↦ Finset.univ.filter (fun q : S ↦ Multiplicative.toAdd (f q) = 1)
  have hker_supp : ∀ f ∈ φ.ker, (supp f).map emb = ∅ ∨ (supp f).map emb = D.primeFactors ∨ (supp f).map emb = a.primeFactors ∨ (supp f).map emb = b.primeFactors := fun f hf ↦ by
    have hφ_eq : φ f = ClassGroup.mk0 (∏ q ∈ supp f, I0 q) := by
      rw [map_prod]; change (∏ q : S, (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q)).val) = _
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : S ↦ Multiplicative.toAdd (f q) = 1), Finset.prod_eq_one (s := Finset.univ.filter (fun q : S ↦ ¬ Multiplicative.toAdd (f q) = 1)) (fun q hq ↦ by rw [(hz2 _).resolve_right (Finset.mem_filter.mp hq).2, ZMod.val_zero, pow_zero]), mul_one]
      exact Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2, ZMod.val_one, pow_one]
    have hp : Submodule.IsPrincipal (↑(∏ q ∈ supp f, I0 q) : Ideal (𝓞 (RealQuadField D))) := (ClassGroup.mk0_eq_one_iff _).mp (hφ_eq.symm.trans (MonoidHom.mem_ker.mp hf))
    rw [show (↑(∏ q ∈ supp f, I0 q) : Ideal (𝓞 (RealQuadField D))) = ∏ q ∈ supp f, I q from map_prod (Submonoid.subtype _) I0 (supp f)] at hp; obtain ⟨αO, hαO⟩ := hp
    have hN_lhs : Ideal.absNorm (Ideal.span {αO}) = (QuadraticAlgebra.norm (e αO)).natAbs := by rw [Ideal.absNorm_span_singleton, (Algebra.norm_eq_of_algEquiv e.toIntAlgEquiv αO).symm]; exact congrArg Int.natAbs (Algebra.norm_quadraticAlgebra_apply (e αO))
    have hN_rhs : Ideal.absNorm (∏ q ∈ supp f, I q) = ∏ q ∈ (supp f).map emb, q := by
      rw [map_prod, Finset.prod_congr rfl fun q _ ↦ (Nat.pow_left_injective (by decide : 2 ≠ 0) (by dsimp only; rw [← map_pow, hI_sq q, h_absNorm_nat q.1]) : Ideal.absNorm (I q) = q.1)]; exact (Finset.prod_map (supp f) emb id).symm
    exact hcl ((supp f).map emb) (fun x hx ↦ by rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩; exact q.2) (e αO) (by rw [← hN_lhs, ← (show (∏ q ∈ supp f, I q) = Ideal.span {αO} from hαO), hN_rhs])
  let T : Finset (Finset ℕ) := {∅, D.primeFactors, a.primeFactors, b.primeFactors}
  have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp only [Finset.card_singleton]; decide)))))
  let ψ : φ.ker → ↥T := fun x ↦ ⟨(supp x.1).map emb, by simp only [T, Finset.mem_insert, Finset.mem_singleton]; exact hker_supp x.1 x.2⟩
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ by
    apply Subtype.ext; ext q; apply Multiplicative.toAdd.injective
    have hm : ∀ z : φ.ker, q.1 ∈ (supp z.1).map emb ↔ Multiplicative.toAdd (z.1 q) = 1 := fun z ↦ by
      simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, supp, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun ⟨r, hr, heq⟩ ↦ by rcases Subtype.ext heq with rfl; exact hr, fun h ↦ ⟨q, h, rfl⟩⟩
    have hA_eq : (supp x.1).map emb = (supp y.1).map emb := congrArg Subtype.val hxy
    have hiff : Multiplicative.toAdd (x.1 q) = 1 ↔ Multiplicative.toAdd (y.1 q) = 1 := by rw [← hm x, ← hm y, hA_eq]
    rcases hz2 (Multiplicative.toAdd (x.1 q)) with hx0 | hx1 <;> rcases hz2 (Multiplicative.toAdd (y.1 q)) with hy0 | hy1
    all_goals first | rw [hx0, hy0] | rw [hx1, hy1] | exact absurd (hiff.mpr hy1) (by rw [hx0]; decide) | exact absurd (hiff.mp hx1) (by rw [hy0]; decide)
  have hker_le4 : Nat.card φ.ker ≤ 4 := le_trans (by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective ψ hψ_inj) hT4
  have hcard_eq : 2 ^ S.card = Nat.card φ.range * Nat.card φ.ker := by
    rw [← (show Nat.card (↥S → Multiplicative (ZMod 2)) = 2 ^ S.card by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_congr Multiplicative.toAdd, ZMod.card]),
      Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
  obtain ⟨e₂, he_le, he_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨Nat.card φ.range, by rw [mul_comm, hcard_eq]⟩
  have he2 : e₂ ≤ 2 := by by_contra h3; have : 2 ^ 3 ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hrange_eq : Nat.card φ.range = 2 ^ (S.card - e₂) := Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) e₂) (by rw [← he_eq, ← hcard_eq, he_eq, ← pow_add, Nat.sub_add_cancel he_le])
  rw [realQuadClassNumber_eq hns]; refine dvd_trans (hrange_eq ▸ Nat.pow_dvd_pow 2 (by omega : S.card - 2 ≤ S.card - e₂)) ?_
  unfold NumberField.classNumber; rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card φ.range

/-- **Real-Quadratic Gauss Genus Theorem via Generalized Pell Rigidity**: for squarefree `D = a * b`
(`2 ≤ a`, `2 ≤ b`) with `a * X ^ 2 = 1 + b * Y ^ 2` solvable, `2 ^ (ω(D) - 2) ∣ h(D)` when
`D % 4 = 2 ∨ D % 8 = 1`, and `2 ^ (ω(D) - 1) ∣ h(D)` when `D % 4 = 3`. -/
theorem realQuad_genus_of_genPell {a b : ℕ} (hsq : Squarefree (a * b)) (ha : 2 ≤ a) (hb : 2 ≤ b) (hsol : ∃ X Y : ℕ, a * X ^ 2 = 1 + b * Y ^ 2) :
    (((a * b) % 4 = 2 ∨ (a * b) % 8 = 1) → 2 ^ ((a * b).primeFactors.card - 2) ∣ realQuadClassNumber (a * b)) ∧
    ((a * b) % 4 = 3 → 2 ^ ((a * b).primeFactors.card - 1) ∣ realQuadClassNumber (a * b)) := by
  set D := a * b; have hD1 : 1 < D := lt_of_lt_of_le (by decide : 1 < 4) (Nat.mul_le_mul ha hb)
  have hω2 : (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (D : ℤ) 0) * QuadraticAlgebra.omega = ((D : ℕ) : QuadraticAlgebra ℤ (D : ℤ) 0) := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] <;> ring
  have hcl1 : ∀ A ⊆ D.primeFactors, ∀ γ : QuadraticAlgebra ℤ (D : ℤ) 0, (QuadraticAlgebra.norm γ).natAbs = ∏ q ∈ A, q →
      A = ∅ ∨ A = D.primeFactors ∨ A = a.primeFactors ∨ A = b.primeFactors := fun A hA γ hγ ↦ by
    obtain ⟨u₀, _, hred, _⟩ := realQuad_genus_reduce hsq hA (show (γ.re ^ 2 - (D : ℤ) * γ.im ^ 2).natAbs = 1 * ∏ q ∈ A, q by rw [one_mul, ← hγ]; congr 1; rw [QuadraticAlgebra.norm_def]; ring)
    exact realQuad_genus_classify_one hsq ha hb hsol hA hred
  constructor
  · rintro (hD2 | hD1_8)
    · exact realQuad_genus_core hD1 hsq (fun q hq ↦ Nat.prime_of_mem_primeFactors hq) (realQuad_ringOfIntegersEquiv_mod4_ne1 hD1 hsq (Or.inl hD2))
        (fun q ↦ ⟨_, ideal_sq_eq_span_of_sq_eq_pos_nat hsq (Nat.prime_of_mem_primeFactors q.2) (Nat.dvd_of_mem_primeFactors q.2) hω2⟩) hcl1
    · refine realQuad_genus_core hD1 hsq (fun q hq ↦ Nat.prime_of_mem_primeFactors hq) (realQuad_ringOfIntegersEquiv_mod4_eq1 hD1 hsq (by omega)) (fun q ↦ ?_) (fun A hA γ hγ ↦ ?_)
      · have hη2 : (⟨-1, 2⟩ : QuadraticAlgebra ℤ (((D - 1) / 4 : ℕ) : ℤ) 1) * ⟨-1, 2⟩ = ((D : ℕ) : QuadraticAlgebra ℤ (((D - 1) / 4 : ℕ) : ℤ) 1) := by
          ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] <;> omega
        exact ⟨_, ideal_sq_eq_span_of_sq_eq_pos_nat hsq (Nat.prime_of_mem_primeFactors q.2) (Nat.dvd_of_mem_primeFactors q.2) hη2⟩
      · have h4 := QuadraticAlgebra.four_mul_norm_eq γ; rw [QuadraticAlgebra.discr_def, QuadraticAlgebra.trace_def] at h4
        have hdiscr : (1 : ℤ) ^ 2 + 4 * (((D - 1) / 4 : ℕ) : ℤ) = (D : ℤ) := by omega
        have hne : ((2 * γ.re + γ.im) ^ 2 - (D : ℤ) * γ.im ^ 2).natAbs = 4 * ∏ q ∈ A, q := by
          rw [show (2 * γ.re + γ.im) ^ 2 - (D : ℤ) * γ.im ^ 2 = 4 * QuadraticAlgebra.norm γ by rw [hdiscr] at h4; linarith, Int.natAbs_mul, show (4 : ℤ).natAbs = 4 by decide, hγ]
        obtain ⟨u₀, hAB, hred, hu₀⟩ := realQuad_genus_reduce hsq hA hne; set mA := ∏ q ∈ A, q; set mB := ∏ q ∈ D.primeFactors \ A, q
        have hDodd : D % 2 = 1 := by omega
        have hmA_odd : mA % 2 = 1 := by rw [← hAB, Nat.mul_mod] at hDodd; rcases Nat.mod_two_eq_zero_or_one mA with h | h <;> rw [h] at hDodd <;> omega
        have hmB_odd : mB % 2 = 1 := by rw [← hAB, Nat.mul_mod] at hDodd; rcases Nat.mod_two_eq_zero_or_one mB with h | h <;> rw [h] at hDodd <;> omega
        have hu_par : u₀ % 2 = γ.im.natAbs % 2 := by
          have h1 : (mA * u₀) % 2 = (2 * γ.re + γ.im).natAbs % 2 := by rw [hu₀]
          have h2 : (2 * γ.re + γ.im).natAbs % 2 = γ.im.natAbs % 2 := by rcases Int.natAbs_eq (2 * γ.re + γ.im) with h | h <;> rcases Int.natAbs_eq γ.im with k | k <;> omega
          rw [Nat.mul_mod, hmA_odd, one_mul, Nat.mod_mod] at h1; omega
        have hu₀_ev : u₀ % 2 = 0 := by
          by_contra h1; have hmAB8 : mA % 8 = mB % 8 := by
            have h18 : (mA * mB) % 8 = 1 := by rw [hAB]; exact hD1_8
            rw [Nat.mul_mod] at h18; rcases (show mA % 8 = 1 ∨ mA % 8 = 3 ∨ mA % 8 = 5 ∨ mA % 8 = 7 by omega) with h | h | h | h <;>
            rcases (show mB % 8 = 1 ∨ mB % 8 = 3 ∨ mB % 8 = 5 ∨ mB % 8 = 7 by omega) with k | k | k | k <;> rw [h, k] at h18 <;> omega
          have hno4 : ∀ x y s t : ℕ, x % 8 = y % 8 → s % 2 = 1 → t % 2 = 1 → x * s ^ 2 ≠ 4 + y * t ^ 2 := fun x y s t hxy hs ht h ↦ by
            have hsq8 : ∀ z : ℕ, z % 2 = 1 → z ^ 2 % 8 = 1 := fun z hz ↦ by
              rw [show z = 2 * (z / 2) + 1 by omega, show (2 * (z / 2) + 1) ^ 2 = 4 * ((z / 2) * (z / 2 + 1)) + 1 by ring]; rcases (Nat.even_mul_succ_self (z / 2)).two_dvd with ⟨w, hw⟩; rw [hw]; omega
            have hL : (x * s ^ 2) % 8 = x % 8 := by rw [Nat.mul_mod, hsq8 s hs, mul_one, Nat.mod_mod]
            have hR : (4 + y * t ^ 2) % 8 = (4 + y) % 8 := by rw [Nat.add_mod, Nat.mul_mod y, hsq8 t ht, mul_one, Nat.mod_mod, ← Nat.add_mod]
            omega
          exact hred.elim (hno4 mA mB u₀ γ.im.natAbs hmAB8 (by omega) (by omega)) (hno4 mB mA γ.im.natAbs u₀ hmAB8.symm (by omega) (by omega))
        have hu2 : u₀ = 2 * (u₀ / 2) := (by omega); have hv2 : γ.im.natAbs = 2 * (γ.im.natAbs / 2) := (by omega)
        exact realQuad_genus_classify_one (u₀ := u₀ / 2) (v := γ.im.natAbs / 2) hsq ha hb hsol hA (hred.imp
          (fun h ↦ by change mA * (u₀ / 2) ^ 2 = 1 + mB * (γ.im.natAbs / 2) ^ 2; rw [hu2, hv2] at h; exact Nat.mul_left_cancel (by decide : 0 < 4) (by linarith))
          (fun h ↦ by change mB * (γ.im.natAbs / 2) ^ 2 = 1 + mA * (u₀ / 2) ^ 2; rw [hu2, hv2] at h; exact Nat.mul_left_cancel (by decide : 0 < 4) (by linarith)))
  · intro hD3; set S := insert 2 D.primeFactors
    rw [← show S.card - 2 = D.primeFactors.card - 1 by rw [Finset.card_insert_of_notMem fun h2 ↦ by have := Nat.dvd_of_mem_primeFactors h2; omega]; omega]
    refine realQuad_genus_core hD1 hsq (fun q hq ↦ (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ Nat.prime_two) Nat.prime_of_mem_primeFactors)
      (realQuad_ringOfIntegersEquiv_mod4_ne1 hD1 hsq (Or.inr hD3)) (fun q ↦ (Finset.mem_insert.mp q.2).elim
        (fun hq2 ↦ ⟨Ideal.span {2, 1 + QuadraticAlgebra.omega}, by rw [hq2]; exact ideal_sq_eq_span_two_pos_mod4_eq3 hD3⟩)
        (fun hpf ↦ ⟨_, ideal_sq_eq_span_of_sq_eq_pos_nat hsq (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf) hω2⟩)) (fun A hA γ hγ ↦ ?_)
    by_cases h2A : 2 ∈ A
    · exfalso; set A' := A.erase 2
      have hsub' : A' ⊆ D.primeFactors := fun q hq ↦ (Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hq))).resolve_left (Finset.ne_of_mem_erase hq)
      obtain ⟨u₀, hAB, hred, _⟩ := realQuad_genus_reduce hsq hsub' (show (γ.re ^ 2 - (D : ℤ) * γ.im ^ 2).natAbs = 2 * ∏ q ∈ A', q by dsimp only [A']; rw [Finset.mul_prod_erase A (fun q ↦ q) h2A, ← hγ]; congr 1; rw [QuadraticAlgebra.norm_def]; ring)
      exact hred.elim (genPell_split_two_impossible ha (by omega) (Nat.odd_iff.mpr (by omega)) hAB hsol u₀ γ.im.natAbs)
        (genPell_split_two_impossible ha (by omega) (Nat.odd_iff.mpr (by omega)) (by rw [mul_comm, hAB]) hsol γ.im.natAbs u₀)
    · exact hcl1 A (fun q hq ↦ (Finset.mem_insert.mp (hA hq)).resolve_left fun h2 ↦ h2A (h2 ▸ hq)) γ hγ

/-! ### Section 2 — Breakthrough `v_ℓ(k) ≥ 3` Exclusion & OPN `s_B` / `ω(P.s)` Lower Bounds -/

private lemma prime_dvd_add_one_of_dvd_pow_prime_pow {p ℓ a : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ p ^ (ℓ ^ a) + 1) : ℓ ∣ p + 1 := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have hmod0 : (p : ZMod ℓ) ^ (ℓ ^ a) = -1 := eq_neg_of_add_eq_zero_left (by have h1 := (ZMod.natCast_eq_zero_iff (p ^ (ℓ ^ a) + 1) ℓ).mpr hdvd; push_cast at h1; exact h1)
  have hF : ∀ b : ℕ, (p : ZMod ℓ) ^ (ℓ ^ b) = (p : ZMod ℓ) := fun b ↦ by induction b with | zero => simp only [pow_zero, pow_one] | succ b ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  rw [hF a] at hmod0; exact (ZMod.natCast_eq_zero_iff (p + 1) ℓ).mp (by push_cast; rw [hmod0]; ring)

private lemma prime_dvd_alt_geom_self {q m r : ℕ} (hm : Odd m) (hr : r.Prime) (hrq : r ∣ q + 1) (hrM : r ∣ (q ^ m + 1) / (q + 1)) : r ∣ m := by
  let : Fact r.Prime := ⟨hr⟩
  have hq1 : (q : ZMod r) = -1 := eq_neg_of_add_eq_zero_left (by simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff (q + 1) r).mpr hrq)
  have h0 : ((((q ^ m + 1) / (q + 1) : ℕ) : ℤ) : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd_natCast.mpr hrM)
  rw [(alt_geom_dvd_and_eval hm).2, Int.cast_sum] at h0
  exact (ZMod.natCast_eq_zero_iff m r).mp (by simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hq1, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h0)

private lemma eq_sq_of_even_factorization {N : ℕ} (hN : 0 < N) (hev : ∀ q : ℕ, Even (N.factorization q)) : N = (∏ q ∈ N.primeFactors, q ^ (N.factorization q / 2)) ^ 2 := by
  rw [← Finset.prod_pow]; (conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN.ne']); exact Finset.prod_congr rfl fun q _ ↦ by rw [← pow_mul]; rcases hev q with ⟨u, hu⟩; congr 1; omega

private lemma lte_alt_pow_prime {q ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hdvd : ℓ ∣ q + 1) : ((q ^ ℓ + 1) / (q + 1)).factorization ℓ = 1 := by
  have hℓ3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨u, rfl⟩; have := hℓ.two_le; omega
  rcases hdvd with ⟨t, ht⟩; have ht_pos : 1 ≤ t := by by_contra h; rw [show t = 0 by omega, mul_zero] at ht; omega
  set M := (q ^ ℓ + 1) / (q + 1); have hM_mul : (q + 1) * M = q ^ ℓ + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hℓ_odd).1
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM_mul; omega
  have hM_Z : (M : ℤ) = ∑ j ∈ Finset.range ℓ, (ℓ.choose (j + 1) : ℤ) * ((t : ℤ) * ℓ) ^ j * (-1 : ℤ) ^ (ℓ - (j + 1)) := by
    apply mul_left_cancel₀ (show (t : ℤ) * ℓ ≠ 0 by positivity)
    have hqZ : (q : ℤ) = (t : ℤ) * ℓ + (-1 : ℤ) := by have : ((q + 1 : ℕ) : ℤ) = ((ℓ * t : ℕ) : ℤ) := congrArg Nat.cast ht; push_cast at this; linarith
    have h1 : (t : ℤ) * ℓ * (M : ℤ) = (q : ℤ) ^ ℓ + 1 := by have : (((q + 1) * M : ℕ) : ℤ) = ((q ^ ℓ + 1 : ℕ) : ℤ) := congrArg Nat.cast hM_mul; rw [ht] at this; push_cast at this; linarith
    rw [h1, hqZ, add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, Odd.neg_pow hℓ_odd, one_pow, neg_add_cancel_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  rw [show Finset.range ℓ = Finset.range ((ℓ - 1) + 1) by congr 1; omega, Finset.sum_range_succ',
    show (ℓ.choose (0 + 1) : ℤ) * ((t : ℤ) * ℓ) ^ 0 * (-1 : ℤ) ^ (ℓ - (0 + 1)) = (ℓ : ℤ) by rw [zero_add, Nat.choose_one_right, pow_zero, mul_one, show (-1 : ℤ) ^ (ℓ - 1) = 1 by rcases hℓ_odd with ⟨u, rfl⟩; rw [Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow], mul_one]] at hM_Z
  have htail2 : ((ℓ ^ 2 : ℕ) : ℤ) ∣ ∑ j ∈ Finset.range (ℓ - 1), (ℓ.choose (j + 1 + 1) : ℤ) * ((t : ℤ) * ℓ) ^ (j + 1) * (-1 : ℤ) ^ (ℓ - (j + 1 + 1)) := Finset.dvd_sum fun j _ ↦ by
    cases j with
    | zero => rw [show (ℓ.choose (0 + 1 + 1) : ℤ) * ((t : ℤ) * ℓ) ^ (0 + 1) = ((ℓ.choose 2 : ℤ) * ℓ) * t by ring]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by push_cast; rw [sq]; exact mul_dvd_mul_right (Int.natCast_dvd_natCast.mpr (hℓ.dvd_choose_self (by decide) (by omega))) _) _) _
    | succ j => rw [mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by push_cast; exact pow_dvd_pow _ (by omega)) _) _) _
  have hge1 : 1 ≤ M.factorization ℓ := hℓ.factorization_pos_of_dvd hM_pos.ne' (Int.natCast_dvd_natCast.mp (hM_Z ▸ dvd_add (dvd_trans ⟨(ℓ : ℤ), by push_cast; ring⟩ htail2) (dvd_refl _)))
  have hlt2 : ¬ 2 ≤ M.factorization ℓ := fun h2 ↦ by have := Nat.le_of_dvd hℓ.pos (Int.natCast_dvd_natCast.mp ((dvd_add_right htail2).mp (hM_Z ▸ Int.natCast_dvd_natCast.mpr ((hℓ.pow_dvd_iff_le_factorization hM_pos.ne').mpr h2)))); nlinarith
  omega

private lemma no_alt_sigma_eq_ell_sq_of_ge_two {p ℓ a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hℓ : ℓ.Prime)
    (hℓ_odd : Odd ℓ) (ha2 : 2 ≤ a) : ∀ w : ℕ, (p ^ (ℓ ^ a) + 1) / (p + 1) ≠ ℓ * w ^ 2 := by
  intro w hw; have hℓ3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨u, rfl⟩; have := hℓ.two_le; omega
  set E := ℓ ^ a; set N := (p ^ E + 1) / (p + 1); set M₀ := (p ^ ℓ + 1) / (p + 1); set R := (p ^ E + 1) / (p ^ ℓ + 1)
  have hE_odd : Odd E := Odd.pow hℓ_odd; have hN_mul : (p + 1) * N = p ^ E + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hE_odd).1
  have hM₀_mul : (p + 1) * M₀ = p ^ ℓ + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hℓ_odd).1
  have hE_split : E = ℓ * ℓ ^ (a - 1) := by dsimp only [E]; conv_lhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
  have hN_eq : N = M₀ * R := Nat.mul_left_cancel (by omega : 0 < p + 1) (by rw [hN_mul, ← mul_assoc, hM₀_mul, Nat.mul_div_cancel' (by rw [hE_split, pow_mul]; exact (alt_geom_dvd_and_eval (Odd.pow hℓ_odd)).1)])
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN_mul; omega
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hN_eq; omega
  have hR_pos : 0 < R := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN_eq; omega
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_pow (by decide), mul_zero] at hw; omega
  have hℓp1 : ℓ ∣ p + 1 := prime_dvd_add_one_of_dvd_pow_prime_pow hℓ (dvd_trans ⟨w ^ 2, hw⟩ ⟨p + 1, by rw [mul_comm, hN_mul]⟩)
  have hval_ℓ : M₀.factorization ℓ = 1 := lte_alt_pow_prime hℓ hℓ_odd hℓp1
  set T := M₀ / ℓ; have hM₀_T : ℓ * T = M₀ := Nat.mul_div_cancel' (Nat.dvd_of_factorization_pos (by omega))
  have hT_pos : 0 < T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM₀_T; omega
  have hT_ev : ∀ q : ℕ, Even (T.factorization q) := fun q ↦ by
    by_cases hq : q.Prime
    · have hMT : M₀.factorization q = ℓ.factorization q + T.factorization q := by rw [← hM₀_T, Nat.factorization_mul hℓ.ne_zero hT_pos.ne', add_apply]
      by_cases hqℓ : q = ℓ; · subst hqℓ; rw [hval_ℓ, hℓ.factorization_self] at hMT; exact ⟨0, by omega⟩
      · have hℓ0 : ℓ.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hqℓ ((Nat.prime_dvd_prime_iff_eq hq hℓ).mp hd)
        by_cases hqM : q ∣ M₀
        · have hR0 : R.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hqR ↦ hqℓ ((Nat.prime_dvd_prime_iff_eq hq hℓ).mp (hq.dvd_of_dvd_pow
            (prime_dvd_alt_geom_self (q := p ^ ℓ) (Odd.pow hℓ_odd) hq (dvd_trans hqM ⟨p + 1, by rw [mul_comm, hM₀_mul]⟩) (by rwa [← pow_mul, ← hE_split]))))
          have hNR : N.factorization q = M₀.factorization q + R.factorization q := by rw [hN_eq, Nat.factorization_mul hM₀_pos.ne' hR_pos.ne', add_apply]
          have hNw : N.factorization q = ℓ.factorization q + 2 * w.factorization q := by rw [show N = ℓ * w ^ 2 from hw, Nat.factorization_mul hℓ.ne_zero (pow_ne_zero 2 hw_pos.ne'), add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul]
          exact ⟨w.factorization q, by omega⟩
        · rw [Nat.factorization_eq_zero_of_not_dvd hqM, hℓ0] at hMT; exact ⟨0, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_prime T hq]; exact ⟨0, rfl⟩
  set z₀ := ∏ q ∈ T.primeFactors, q ^ (T.factorization q / 2)
  have hPell1 : ((p + 1) * ℓ) * z₀ ^ 2 = 1 + p * (p ^ ((ℓ - 1) / 2)) ^ 2 := by
    rw [show ((p + 1) * ℓ) * z₀ ^ 2 = (p + 1) * (ℓ * T) by rw [eq_sq_of_even_factorization hT_pos hT_ev]; ring, hM₀_T, hM₀_mul, ← pow_mul, mul_comm _ 2, ← pow_succ', show 2 * ((ℓ - 1) / 2) + 1 = ℓ by rcases hℓ_odd with ⟨u, rfl⟩; omega, add_comm]
  have hPell2 : ((p + 1) * ℓ) * w ^ 2 = 1 + p * (p ^ ((E - 1) / 2)) ^ 2 := by
    rw [mul_assoc, show ℓ * w ^ 2 = N from hw.symm, hN_mul, ← pow_mul, mul_comm _ 2, ← pow_succ', show 2 * ((E - 1) / 2) + 1 = E by rcases hE_odd with ⟨u, hu⟩; omega, add_comm]
  have hp_ndvd : ¬ p ∣ (p + 1) * ℓ := fun hd ↦ (hp.dvd_mul.mp hd).elim (fun h ↦ hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h))
    (fun h ↦ hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h ▸ hℓp1)))
  have hr_eq := ((prime_pow_add_one_pell_minimal_and_unique hp hp5 (by nlinarith) hp_ndvd (by omega : 1 ≤ (ℓ - 1) / 2) hPell1).2.1 ((E - 1) / 2) w hPell2).1
  have hE_eq : E = ℓ := by rcases hℓ_odd with ⟨u, hu⟩; rcases hE_odd with ⟨v, hv⟩; omega
  have : ℓ < E := lt_of_lt_of_le (by nlinarith : ℓ < ℓ ^ 2) (Nat.pow_le_pow_right hℓ.pos ha2); omega

/-- **Breakthrough W5-3 (`v_ℓ(k) ≥ 3` odd exclusion)**: for prime `p ≥ 5`, odd prime `ℓ`, and odd `a ≥ 3`,
`(p ^ (ℓ ^ a) + 1) / (p + 1) ≠ ℓ * w ^ 2`. -/
theorem no_alt_sigma_eq_ell_sq_of_odd_pow_ge_three {p ℓ a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (_ha_odd : Odd a) (ha3 : 3 ≤ a) : ∀ w : ℕ, (p ^ (ℓ ^ a) + 1) / (p + 1) ≠ ℓ * w ^ 2 :=
  no_alt_sigma_eq_ell_sq_of_ge_two hp hp5 hℓ hℓ_odd (by omega)

/-- **OPN `s_B` lower bound & composite `P.s`** (`5 ≤ P.α`): `s_B* > 1`, `P.p % 8 = 5 → 3 ≤ s_B ∧ 2 ≤ ω(P.s)`,
and for `ℓ = P_max(k)` under `ℓ % 4 = 3 ∨ ¬ ℓ ∣ P.p + 1 ∨ k.factorization ℓ ≠ 1`,
`∃ r, r.Prime ∧ r % (2 * ℓ) = 1 ∧ r ∣ s_B ∧ 2 * ℓ + 1 ≤ s_B ∧ 2 ≤ ω(P.s)`. -/
theorem opn_alpha_ge_five_sB_lower_bound_and_composite_s {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    ∃ sA sB x y sBstar z : ℕ,
      Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧ Nat.Coprime sA sB ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      Squarefree sBstar ∧ (P.p ^ k + 1) / (P.p + 1) = sBstar * z ^ 2 ∧ 1 < sBstar ∧
      (P.p % 8 = 5 → 3 ≤ sB ∧ 2 ≤ Assumptions.omega P.s) ∧
      (∀ ℓ ∈ k.primeFactors, (∀ q ∈ k.primeFactors, q ≤ ℓ) → (ℓ % 4 = 3 ∨ ¬ ℓ ∣ P.p + 1 ∨ k.factorization ℓ ≠ 1) →
        ∃ r : ℕ, r.Prime ∧ r % (2 * ℓ) = 1 ∧ r ∣ sB ∧ 2 * ℓ + 1 ≤ sB ∧ 2 ≤ Assumptions.omega P.s) := by
  dsimp only
  obtain ⟨hk_odd, hk3, _, sA, sB, x, y, _, hsB_pos, _, hy_pos, hsA_sf, hsB_sf, _, _, hcop_s, _, hs_eq, hv_eq, hA_eq, hB_eq, _, hsA_ω, _, _, _, hmod8⟩ := alpha_ge_five_s_half_factorization n P hα5
  set k := (P.α + 1) / 2; have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  obtain ⟨sBstar, z, _, _, hmul_star, hsf_star⟩ := Nat.sq_mul_squarefree_of_pos (Nat.div_pos (Nat.le_of_dvd (by positivity) (alt_geom_dvd_and_eval hk_odd).1) (by omega : 0 < P.p + 1))
  have hstar_eq : (P.p ^ k + 1) / (P.p + 1) = sBstar * z ^ 2 := by rw [← hmul_star, mul_comm]
  have hsBstar_gt1 : 1 < sBstar := by
    by_contra hle; exact no_sq_alt_sigma_prime_pow_odd P.hp_prime (by omega) hk_odd hk3 z (by have := Nat.mul_div_cancel' (alt_geom_dvd_and_eval (q := P.p) hk_odd).1; rw [hstar_eq, show sBstar = 1 by have := hsf_star.ne_zero; omega, one_mul] at this; exact this.symm)
  refine ⟨sA, sB, x, y, sBstar, z, hsA_sf, hsB_sf, hs_eq, hv_eq, hcop_s, hA_eq, hB_eq, hsf_star, hstar_eq, hsBstar_gt1, fun h8 ↦ let ⟨h1, _, h2, _⟩ := hmod8 h8; ⟨h1, h2⟩, ?_⟩
  intro ℓ hℓ_mem hℓ_max hcond
  have hℓ := Nat.prime_of_mem_primeFactors hℓ_mem; have hℓ_dvd_k := Nat.dvd_of_mem_primeFactors hℓ_mem
  have hℓ_odd : Odd ℓ := (Nat.even_or_odd ℓ).resolve_left fun hev ↦ (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hℓ_dvd_k))
  have hℓ3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨u, rfl⟩; have := hℓ.two_le; omega
  set a := k.factorization ℓ; have ha1 : 1 ≤ a := hℓ.factorization_pos_of_dvd (by omega) hℓ_dvd_k
  set E := ℓ ^ a; have hE_dvd_k : E ∣ k := Nat.ordProj_dvd k ℓ; have hE_odd : Odd E := Odd.pow hℓ_odd
  have hE3 : 3 ≤ E := le_trans hℓ3 (by simpa only [pow_one] using Nat.pow_le_pow_right hℓ.pos ha1)
  set N := (P.p ^ E + 1) / (P.p + 1); have hN_mul : (P.p + 1) * N = P.p ^ E + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hE_odd).1
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN_mul; omega
  have hN_mod4 : N % 4 = 1 := by
    have hp8 : P.p ^ E % 8 = P.p % 8 := by rcases hE_odd with ⟨u, hu⟩; rw [hu, pow_succ', pow_mul, Nat.mul_mod, Nat.pow_mod, show P.p ^ 2 % 8 = 1 by have := P.hp4; rcases (show P.p % 8 = 1 ∨ P.p % 8 = 5 by omega) with h | h <;> rw [Nat.pow_mod, h], one_pow, Nat.one_mod, mul_one, Nat.mod_mod]
    have hprod4 : (((P.p + 1) / 2) * N) % 4 = ((P.p + 1) / 2) % 4 := by have : 2 * (((P.p + 1) / 2) * N) = P.p ^ E + 1 := by rw [← mul_assoc, show 2 * ((P.p + 1) / 2) = P.p + 1 by have := P.hp4; omega, hN_mul]
                                                                        omega
    rw [Nat.mul_mod] at hprod4; rcases (show ((P.p + 1) / 2) % 4 = 1 ∨ ((P.p + 1) / 2) % 4 = 3 by have := P.hp4; omega) with h | h <;> rw [h] at hprod4 <;> omega
  have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
  have hex_r : ∃ r : ℕ, r.Prime ∧ r ≠ ℓ ∧ Odd (N.factorization r) := by
    by_contra hno; push Not at hno
    have hℓ_odd_val : Odd (N.factorization ℓ) := by
      by_contra hℓ_ev
      have hall : ∀ r : ℕ, Even (N.factorization r) := fun r ↦ if hr : r.Prime then if hre : r = ℓ then hre ▸ Nat.not_odd_iff_even.mp hℓ_ev else hno r hr hre else by rw [Nat.factorization_eq_zero_of_not_prime N hr]; exact ⟨0, rfl⟩
      exact no_sq_alt_sigma_prime_pow_odd P.hp_prime (by omega) hE_odd hE3 _ (by rw [← hN_mul, ← eq_sq_of_even_factorization hN_pos hall])
    set T := N / ℓ; have hNT : ℓ * T = N := Nat.mul_div_cancel' (Nat.dvd_of_factorization_pos (by rcases hℓ_odd_val with ⟨t, ht⟩; omega))
    have hT_pos : 0 < T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hNT; omega
    have hT_ev : ∀ r : ℕ, Even (T.factorization r) := fun r ↦ by
      by_cases hr : r.Prime
      · have hNfac : N.factorization r = ℓ.factorization r + T.factorization r := by rw [← hNT, Nat.factorization_mul hℓ.ne_zero hT_pos.ne', add_apply]
        by_cases hre : r = ℓ; · subst hre; rw [hℓ.factorization_self] at hNfac; rcases hℓ_odd_val with ⟨t, ht⟩; exact ⟨t, by omega⟩
        · rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hre ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hd), zero_add] at hNfac; rw [← hNfac]; exact hno r hr hre
      · rw [Nat.factorization_eq_zero_of_not_prime T hr]; exact ⟨0, rfl⟩
    set wN := ∏ r ∈ T.primeFactors, r ^ (T.factorization r / 2); have hN_ell : N = ℓ * wN ^ 2 := by rw [← hNT, eq_sq_of_even_factorization hT_pos hT_ev]
    rcases hcond with hℓ4 | hndvd | ha_ne1
    · have hwN_odd : wN % 2 = 1 := by have h1 : (ℓ * wN ^ 2) % 2 = 1 := by rw [← hN_ell]; exact Nat.odd_iff.mp hN_odd
                                      by_contra h; rw [Nat.mul_mod, Nat.pow_mod, show wN % 2 = 0 by omega] at h1; omega
      have hsq4 : wN ^ 2 % 4 = 1 := by rw [show wN = 2 * (wN / 2) + 1 by omega, show (2 * (wN / 2) + 1) ^ 2 = 4 * ((wN / 2) * (wN / 2 + 1)) + 1 by ring]; omega
      have : N % 4 = ℓ % 4 := by rw [hN_ell, Nat.mul_mod, hsq4, mul_one, Nat.mod_mod]
      omega
    · exact hndvd (prime_dvd_add_one_of_dvd_pow_prime_pow hℓ (dvd_trans ⟨wN ^ 2, hN_ell⟩ ⟨P.p + 1, by rw [mul_comm, hN_mul]⟩))
    · exact no_alt_sigma_eq_ell_sq_of_ge_two P.hp_prime hp5 hℓ hℓ_odd (by omega) wN hN_ell
  obtain ⟨r, hr, hr_ne, hr_odd_val⟩ := hex_r
  have hr_dvd_N : r ∣ N := Nat.dvd_of_factorization_pos (by rcases hr_odd_val with ⟨t, ht⟩; omega)
  have hr_odd : Odd r := (Nat.even_or_odd r).resolve_left fun hev ↦ (Nat.not_even_iff_odd.mpr hN_odd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hr_dvd_N))
  have hr_ndvd_p1 : ¬ r ∣ P.p + 1 := fun hrp1 ↦ hr_ne ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp (hr.dvd_of_dvd_pow (prime_dvd_alt_geom_self hE_odd hr hrp1 hr_dvd_N)))
  have hr_mod : r % (2 * ℓ) = 1 := by
    let : Fact r.Prime := ⟨hr⟩
    have hr_pE : (P.p : ZMod r) ^ E = -1 := eq_neg_of_add_eq_zero_left (by have h0 := (ZMod.natCast_eq_zero_iff (P.p ^ E + 1) r).mpr (dvd_trans hr_dvd_N ⟨P.p + 1, by rw [mul_comm, hN_mul]⟩); push_cast at h0; exact h0)
    have hcop_pr : Nat.Coprime P.p r := P.hp_prime.coprime_iff_not_dvd.mpr fun hpr ↦ by rcases (Nat.prime_dvd_prime_iff_eq P.hp_prime hr).mp hpr with rfl; exact absurd (by rw [← hr_pE, ZMod.natCast_self, zero_pow (by omega)] : (0 : ZMod P.p) = -1).symm (neg_ne_zero.mpr one_ne_zero)
    set u : (ZMod r)ˣ := ZMod.unitOfCoprime P.p hcop_pr
    have hu_E : u ^ E = -1 := Units.ext (by simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_neg, Units.val_one]; exact hr_pE)
    have hord_dvd : orderOf u ∣ 2 * E := orderOf_dvd_of_pow_eq_one (by rw [mul_comm 2 E, pow_mul, hu_E, neg_one_sq])
    have h2ne0 : (2 : ZMod r) ≠ 0 := fun h2 ↦ by have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using h2)); have := hr.two_le; rcases hr_odd with ⟨t, rfl⟩; omega
    have hord_ndvd : ¬ orderOf u ∣ E := fun hd ↦ h2ne0 (by have h1 := congrArg Units.val (hu_E.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd)); simp only [Units.val_neg, Units.val_one] at h1; rw [← one_add_one_eq_two]; linear_combination -h1)
    rcases (show 2 ∣ orderOf u by by_contra h2n; exact hord_ndvd ((Nat.prime_two.coprime_iff_not_dvd.mpr h2n).symm.dvd_of_dvd_mul_left hord_dvd)) with ⟨d, hd⟩
    obtain ⟨b, _, hb_eq⟩ := (Nat.dvd_prime_pow hℓ).mp ((mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp (hd ▸ hord_dvd))
    have hb1 : 1 ≤ b := by
      by_contra hb0; have hord2 : orderOf u = 2 := by rw [hd, hb_eq, show b = 0 by omega, pow_zero, mul_one]
      have hp2 : (P.p : ZMod r) ^ 2 = 1 := by have h1 := congrArg Units.val (hord2 ▸ pow_orderOf_eq_one u); rw [Units.val_pow_eq_pow_val, Units.val_one] at h1; dsimp only [u] at h1; rwa [ZMod.coe_unitOfCoprime] at h1
      rcases mul_eq_zero.mp (show ((P.p : ZMod r) - 1) * ((P.p : ZMod r) + 1) = 0 by linear_combination hp2) with h1 | h2
      · rw [sub_eq_zero.mp h1, one_pow] at hr_pE; exact h2ne0 (by rw [← one_add_one_eq_two]; linear_combination hr_pE)
      · exact hr_ndvd_p1 ((ZMod.natCast_eq_zero_iff (P.p + 1) r).mp (by push_cast; exact h2))
    rcases dvd_trans (hd ▸ hb_eq ▸ mul_dvd_mul_left 2 (dvd_pow_self ℓ (by omega))) (by have := orderOf_dvd_card (x := u); rwa [ZMod.card_units r] at this : orderOf u ∣ r - 1) with ⟨t, ht⟩
    rw [show r = (2 * ℓ) * t + 1 by have := hr.two_le; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ)]
  have hr_ge : 2 * ℓ + 1 ≤ r := by
    have hdiv := Nat.div_add_mod r (2 * ℓ); rw [hr_mod] at hdiv
    have hq1 : 1 ≤ r / (2 * ℓ) := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero, zero_add] at hdiv; exact hr.ne_one hdiv.symm
    have := Nat.mul_le_mul_left (2 * ℓ) hq1; rw [mul_one] at this; linarith
  rcases hE_dvd_k with ⟨m, hm⟩; have hm_odd : Odd m := (Nat.even_or_odd m).resolve_left fun hev ↦ (Nat.not_even_iff_odd.mpr hk_odd) (hm ▸ hev.mul_left E)
  set C := (P.p ^ k + 1) / (P.p ^ E + 1); have hC_mul : (P.p ^ E + 1) * C = P.p ^ k + 1 := Nat.mul_div_cancel' (by rw [hm, pow_mul]; exact (alt_geom_dvd_and_eval hm_odd).1)
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hC_mul; omega
  have hr_ndvd_C : ¬ r ∣ C := fun hrC ↦ by have := hℓ_max r (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans (prime_dvd_alt_geom_self (q := P.p ^ E) hm_odd hr (dvd_trans hr_dvd_N ⟨P.p + 1, by rw [mul_comm, hN_mul]⟩) (by rwa [← pow_mul, ← hm])) ⟨E, by rw [hm, mul_comm]⟩, by omega⟩); omega
  have hr_dvd_sB : r ∣ sB := by
    have hpk : (P.p ^ k + 1).factorization r = N.factorization r := by
      rw [show P.p ^ k + 1 = (P.p + 1) * N * C by rw [hN_mul, hC_mul], Nat.factorization_mul (Nat.mul_pos (by omega) hN_pos).ne' hC_pos.ne', add_apply, Nat.factorization_mul (by omega) hN_pos.ne', add_apply, Nat.factorization_eq_zero_of_not_dvd hr_ndvd_p1, Nat.factorization_eq_zero_of_not_dvd hr_ndvd_C]; omega
    have hfac : (P.p ^ k + 1).factorization r = sB.factorization r + 2 * y.factorization r := by
      rw [hB_eq, Nat.factorization_mul (Nat.mul_pos (by decide) hsB_pos).ne' (pow_ne_zero 2 hy_pos.ne'), add_apply, Nat.factorization_mul (by decide) hsB_pos.ne', add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd (fun h2 ↦ by have := Nat.le_of_dvd (by decide) h2; have := hr.two_le; rcases hr_odd with ⟨t, rfl⟩; omega), zero_add]
    rw [hpk] at hfac; exact Nat.dvd_of_factorization_pos (by rcases hr_odd_val with ⟨t, ht⟩; omega)
  have hω_s : 2 ≤ Assumptions.omega P.s := by
    have hsB_ω : 1 ≤ Assumptions.omega sB := Finset.card_pos.mpr ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hr_dvd_sB, hsB_pos.ne'⟩⟩
    unfold Assumptions.omega at hsA_ω hsB_ω ⊢; rw [hs_eq, hcop_s.primeFactors_mul, Finset.card_union_of_disjoint hcop_s.disjoint_primeFactors]; omega
  exact ⟨r, hr, hr_mod, hr_dvd_sB, le_trans hr_ge (Nat.le_of_dvd hsB_pos hr_dvd_sB), hω_s⟩

/-! ### Section 3 — Simultaneous Real × Imaginary OPN Coupling & Anti-Spoof Filter -/

private lemma odd_m_of_params' {n : ℕ} (P : OddPerfectParams n) : Odd P.m := by
  have hsum_mod : ∀ (r k N : ℕ), r % k = 1 → (∑ i ∈ Finset.range N, r ^ i) % k = N % k := fun r k N hr ↦ by
    induction N with | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod] | succ N ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow, ← Nat.add_mod]
  have hσm : Odd (σ 1 (P.m ^ 2)) := Nat.recOnPosPrimePosCoprime (motive := fun m ↦ 0 < m → Odd (σ 1 (m ^ 2)))
    (fun r a hr _ _ ↦ by rw [← pow_mul, mul_comm a 2, sigma_one_apply_prime_pow hr]; rcases hr.eq_two_or_odd with rfl | hrodd
                         · rw [Finset.sum_range_succ', pow_zero]; rcases Finset.dvd_sum (fun i _ ↦ dvd_pow_self 2 (Nat.succ_ne_zero i)) (s := Finset.range (2 * a)) with ⟨k, hk⟩; exact ⟨k, by rw [hk]⟩
                         · exact Nat.odd_iff.mpr (by rw [hsum_mod r 2 _ hrodd]; omega))
    (fun h ↦ absurd h (by decide)) (fun _ ↦ by decide)
    (fun a b _ _ hcop iha ihb _ ↦ by rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 2).pow_right 2)]; exact (iha (by omega)).mul (ihb (by omega))) P.m (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos)
  rw [P.hsigma_m, Nat.odd_iff] at hσm
  have hs_odd : Odd P.s := Nat.odd_iff.mpr (by by_contra h; have : 2 ∣ P.p ^ P.α * P.s * P.u ^ 2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _; omega)
  have hu_odd : Odd P.u := Nat.odd_iff.mpr (by by_contra h; have : 2 ∣ P.p ^ P.α * P.s * P.u ^ 2 := dvd_mul_of_dvd_right (dvd_pow (by omega : 2 ∣ P.u) (by decide)) _; omega)
  have hv_odd : Odd P.v := Nat.odd_iff.mpr (by
    have hmod2 : (2 * P.s * P.v ^ 2) % 4 = 2 := by rw [← P.hsigma_p, sigma_one_apply_prime_pow P.hp_prime, hsum_mod P.p 4 _ P.hp4]; have := P.hα4; omega
    by_contra h; rcases (show 2 ∣ P.v by omega) with ⟨t, ht⟩; have : 4 ∣ 2 * P.s * P.v ^ 2 := ⟨2 * P.s * t ^ 2, by rw [ht]; ring⟩; omega)
  exact (hs_odd.mul hu_odd).mul hv_odd

private lemma simultaneous_imag_real_of_prime_pow {Q e d₀ w₀ : ℕ} (hQ : Q.Prime) (hQ3 : 3 ≤ Q) (he : 1 ≤ e) (hne32 : ¬ (Q = 3 ∧ e = 2))
    (hsq : Squarefree d₀) (heq : Q ^ (2 * e + 1) = 1 + d₀ * w₀ ^ 2) :
    ∃ hd₀ : 0 < d₀, 2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * (2 * e + 1) ∣ imagQuadClassNumber d₀ hd₀ ∧ 16 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * (2 * e + 1) ^ 4 < 69 * d₀ ^ 3 ∧
      IsMinGenPell Q d₀ (Q ^ e) w₀ ∧ (∀ U V : ℕ, 1 ≤ V → U ^ 2 = 1 + Q * d₀ * V ^ 2 → 2 * Q ^ (2 * e + 1) - 1 ≤ U) ∧ (∀ u v : ℕ, u ^ 2 + 1 ≠ Q * d₀ * v ^ 2) ∧
      (((Q * d₀) % 4 = 2 ∨ (Q * d₀) % 8 = 1) → 2 ^ (d₀.primeFactors.card - 1) ∣ realQuadClassNumber (Q * d₀)) ∧ ((Q * d₀) % 4 = 3 → 2 ^ d₀.primeFactors.card ∣ realQuadClassNumber (Q * d₀)) := by
  have hQ_odd : Odd Q := Nat.odd_iff.mpr (by rcases hQ.eq_two_or_odd with rfl | h; omega; exact h)
  obtain ⟨hd₀_ge2, hmin, _, hfund, hnoneg⟩ := prime_pow_sub_one_pell_minimal_and_unique hQ hQ3 he hne32 hsq heq; have hd₀ : 0 < d₀ := by omega
  have hcop_Qd : Nat.Coprime Q d₀ := Nat.coprime_of_dvd fun r hr hrQ hrd ↦ hr.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hrd _)).mp ((show Q * (Q ^ e) ^ 2 = 1 + d₀ * w₀ ^ 2 by rw [← pow_mul, mul_comm e 2, ← pow_succ']; exact heq) ▸ dvd_mul_of_dvd_left hrQ _))
  obtain ⟨hI1, hI2, _, _⟩ := imagQuad_genus_mul_k_dvd_classNumber_and_growth hQ3 hQ_odd ⟨e, rfl⟩ (by omega) hd₀ hsq (fun ⟨h1, h2⟩ ↦ hne32 ⟨h1, by omega⟩) heq
  have hcard : (Q * d₀).primeFactors.card = 1 + d₀.primeFactors.card := by rw [hcop_Qd.primeFactors_mul, Finset.card_union_of_disjoint hcop_Qd.disjoint_primeFactors, hQ.primeFactors, Finset.card_singleton]
  obtain ⟨hR1, hR2⟩ := realQuad_genus_of_genPell ((Nat.squarefree_mul hcop_Qd).mpr ⟨hQ.squarefree, hsq⟩) hQ.two_le hd₀_ge2 ⟨Q ^ e, w₀, hmin.1⟩
  rw [hcard, show 1 + d₀.primeFactors.card - 2 = d₀.primeFactors.card - 1 by omega] at hR1
  rw [hcard, show 1 + d₀.primeFactors.card - 1 = d₀.primeFactors.card by omega] at hR2
  exact ⟨hd₀, hI1, hI2, hmin, hfund, hnoneg, hR1, hR2⟩

/-- **Simultaneous Real × Imaginary Quadratic OPN Coupling**: couples imaginary-quadratic descent
(`2^(t_I-1) * k ∣ h(-d₀)`, `23 ≤ d₀`, `47 ≤ d₀`, `16^(t_I-1) * k^4 < 69 * d₀^3`) with real-quadratic
descent (exact fundamental units, no negative Pell, `2^ω(s_B) ∣ h(2*P.p*s_B)` and
`2^(ω(d₀)-1) ∣ h(q*d₀)` / `2^ω(d₀) ∣ h(q*d₀)`) on both Euler (`5 ≤ P.α`) and non-Euler OPN primes. -/
theorem opn_simultaneous_imag_real_quad_coupling {n : ℕ} (P : OddPerfectParams n) :
    (5 ≤ P.α → let k := (P.α + 1) / 2
      ∃ sA sB x y dA wA : ℕ, ∃ hdA : 0 < dA,
        Squarefree dA ∧ Squarefree sB ∧ Squarefree (2 * P.p * sB) ∧ P.s = sA * sB ∧ σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k = 1 + dA * wA ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
        2 ^ ((imagQuadRamifiedPrimes dA).card - 1) * k ∣ imagQuadClassNumber dA hdA ∧ k ∣ imagQuadClassNumber dA hdA ∧ 23 ≤ dA ∧ ((∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ k) → 47 ≤ dA) ∧
        16 ^ ((imagQuadRamifiedPrimes dA).card - 1) * k ^ 4 < 69 * dA ^ 3 ∧ IsMinGenPell (2 * sB) P.p y (P.p ^ ((k - 1) / 2)) ∧
        (∀ U V : ℕ, 1 ≤ V → U ^ 2 = 1 + 2 * P.p * sB * V ^ 2 → 2 * P.p ^ k + 1 ≤ U) ∧ (∀ u v : ℕ, u ^ 2 + 1 ≠ 2 * P.p * sB * v ^ 2) ∧ 2 ^ sB.primeFactors.card ∣ realQuadClassNumber (2 * P.p * sB)) ∧
    (∀ q ∈ P.m.primeFactors, ¬ (q = 3 ∧ P.m.factorization q = 2) → ∀ d₀ w₀ : ℕ, Squarefree d₀ → q ^ (2 * P.m.factorization q + 1) = 1 + d₀ * w₀ ^ 2 →
      let e := P.m.factorization q
      ∃ hd₀ : 0 < d₀, 2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * (2 * e + 1) ∣ imagQuadClassNumber d₀ hd₀ ∧ 23 ≤ d₀ ∧
        ((∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ 2 * e + 1) → 47 ≤ d₀ ∧ (q % 4 = 3 → 58 ≤ d₀)) ∧ 16 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * (2 * e + 1) ^ 4 < 69 * d₀ ^ 3 ∧
        IsMinGenPell q d₀ (q ^ e) w₀ ∧ (∀ U V : ℕ, 1 ≤ V → U ^ 2 = 1 + q * d₀ * V ^ 2 → 2 * q ^ (2 * e + 1) - 1 ≤ U) ∧ (∀ u v : ℕ, u ^ 2 + 1 ≠ q * d₀ * v ^ 2) ∧
        (((q * d₀) % 4 = 2 ∨ (q * d₀) % 8 = 1) → 2 ^ (d₀.primeFactors.card - 1) ∣ realQuadClassNumber (q * d₀)) ∧ ((q * d₀) % 4 = 3 → 2 ^ d₀.primeFactors.card ∣ realQuadClassNumber (q * d₀))) := by
  constructor
  · intro hα5; dsimp only
    obtain ⟨hk_odd, hk3, _, sA, sB, x, y, hsA_pos, _, _, _, _, hsB_sf, _, hsB_odd, _, _, hs_eq, _, hA_eq, hB_eq, _, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
    set k := (P.α + 1) / 2; set r := (k - 1) / 2; have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have hk_eq : 2 * r + 1 = k := by rcases hk_odd with ⟨u, hu⟩; omega
    have hpk_sub : P.p ^ k = 1 + (P.p - 1) * sA * x ^ 2 := by have h1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1); rw [show k - 1 + 1 = k by omega, hA_eq] at h1; linarith
    obtain ⟨dA, f, hdA_pos, _, hmulA, hdA_sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos (by omega : 0 < P.p - 1) hsA_pos)
    have hpk_dA : P.p ^ (2 * r + 1) = 1 + dA * (f * x) ^ 2 := by rw [hk_eq, hpk_sub, ← hmulA]; ring
    have hpk_dA' : P.p ^ k - 1 = dA * (f * x) ^ 2 := by have := Nat.one_le_pow k P.p P.hp_prime.pos; rw [hk_eq] at hpk_dA; omega
    have hcop_2sB : Nat.Coprime 2 sB := Nat.coprime_two_left.mpr hsB_odd
    have hcop_2sB_p : Nat.Coprime (2 * sB) P.p := (P.hp_prime.coprime_iff_not_dvd.mpr fun hd ↦ by have h1 : P.p ∣ 2 * sB * y ^ 2 := dvd_mul_of_dvd_left hd _; rw [← hB_eq] at h1; exact P.hp_prime.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self P.p (by omega))).mp h1)).symm
    have hsq_2sBp : Squarefree (2 * sB * P.p) := (Nat.squarefree_mul hcop_2sB_p).mpr ⟨(Nat.squarefree_mul hcop_2sB).mpr ⟨Nat.prime_two.squarefree, hsB_sf⟩, P.hp_prime.squarefree⟩
    have h2p_eq : 2 * P.p * sB = 2 * sB * P.p := by ring
    have hPellB : (2 * sB) * y ^ 2 = 1 + P.p * (P.p ^ r) ^ 2 := by rw [← pow_mul, mul_comm r 2, ← pow_succ', hk_eq]; linarith
    obtain ⟨hminB, _, hfundB⟩ := prime_pow_add_one_pell_minimal_and_unique P.hp_prime hp5 (by omega) (fun hd ↦ P.hp_prime.not_dvd_one (hcop_2sB_p.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl P.p))) (by omega : 1 ≤ r) hPellB
    have hmod4 : (2 * sB * P.p) % 4 = 2 := by have h1 : (sB * P.p) % 2 = 1 := by rw [Nat.mul_mod, Nat.odd_iff.mp hsB_odd, show P.p % 2 = 1 by have := P.hp4; omega]
                                              rw [show 2 * sB * P.p = 2 * (sB * P.p) by ring]; omega
    have hcardB : (2 * sB * P.p).primeFactors.card - 2 = sB.primeFactors.card := by
      rw [hcop_2sB_p.primeFactors_mul, Finset.card_union_of_disjoint hcop_2sB_p.disjoint_primeFactors, hcop_2sB.primeFactors_mul, Finset.card_union_of_disjoint hcop_2sB.disjoint_primeFactors, Nat.prime_two.primeFactors, P.hp_prime.primeFactors, Finset.card_singleton, Finset.card_singleton]; omega
    have hgenB : 2 ^ sB.primeFactors.card ∣ realQuadClassNumber (2 * P.p * sB) := by have h := (realQuad_genus_of_genPell hsq_2sBp (by omega) P.hp_prime.two_le ⟨y, P.p ^ r, hPellB⟩).1 (Or.inl hmod4); rw [hcardB] at h; rwa [h2p_eq]
    obtain ⟨_, hI1, hI2, _, _, _, _, _⟩ := simultaneous_imag_real_of_prime_pow P.hp_prime (by omega) (by omega : 1 ≤ r) (by omega) hdA_sf hpk_dA
    refine ⟨sA, sB, x, y, dA, f * x, hdA_pos, hdA_sf, hsB_sf, h2p_eq ▸ hsq_2sBp, hs_eq, hA_eq, hk_eq ▸ hpk_dA, hB_eq, hk_eq ▸ hI1, dvd_trans (dvd_mul_left k _) (hk_eq ▸ hI1),
      opn_alpha_ge_five_dA_ge_23_unconditional P hα5 hdA_pos hpk_dA', fun hℓ ↦ (opn_dA_ge_47_and_dq_ge_47_of_prime_ge_five_dvd P).1 dA (f * x) hα5 hdA_pos hℓ hpk_dA', hk_eq ▸ hI2, hminB,
      fun U V hV hUV ↦ by have h := hfundB U V hV (by rw [← h2p_eq]; exact hUV); rw [show 2 * (2 * sB) * y ^ 2 = 2 * (2 * sB * y ^ 2) by ring, ← hB_eq] at h; omega,
      fun u v ↦ by rw [h2p_eq]; exact genPell_neg_pell_impossible hsq_2sBp (by omega) P.hp_prime.two_le ⟨y, P.p ^ r, hPellB⟩ u v, hgenB⟩
  · intro q hq hne32 d₀ w₀ hsq heq; dsimp only
    have hq_pr := Nat.prime_of_mem_primeFactors hq; have he1 : 1 ≤ P.m.factorization q := hq_pr.factorization_pos_of_dvd (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne' (Nat.dvd_of_mem_primeFactors hq)
    have hq_odd : Odd q := (Nat.even_or_odd q).resolve_left fun hev ↦ by rcases Nat.dvd_of_mem_primeFactors hq with ⟨t, ht⟩; exact (Nat.not_even_iff_odd.mpr (odd_m_of_params' P)) (ht ▸ hev.mul_right t)
    obtain ⟨hd₀, hI1, hI2, hmin, hfund, hnoneg, hR1, hR2⟩ := simultaneous_imag_real_of_prime_pow hq_pr (by rcases hq_odd with ⟨u, rfl⟩; have := hq_pr.two_le; omega) he1 hne32 hsq heq
    have heq' : q ^ (2 * P.m.factorization q + 1) - 1 = d₀ * w₀ ^ 2 := by have := Nat.one_le_pow (2 * P.m.factorization q + 1) q hq_pr.pos; omega
    exact ⟨hd₀, hI1, (opn_non_euler_all_dvd_classNumber_and_bounds P hq hd₀ hne32 heq').2.1, fun hℓ ↦ (opn_dA_ge_47_and_dq_ge_47_of_prime_ge_five_dvd P).2 q d₀ w₀ hq hd₀ hne32 hℓ heq', hI2, hmin, hfund, hnoneg, hR1, hR2⟩

/-- **Anti-Spoof & Real-Quadratic Genus Sharpness Filter**: certifies `descartesSpoof`, sharp
`2 ∣ h(70)` via `5 ^ 3 + 1 = 2 * 7 * 3 ^ 2`, and sharp `2 ∣ h(155)` + `3 ∣ h(-31)` via `5 ^ 3 - 1 = 31 * 2 ^ 2`. -/
theorem descartesSpoof_realQuad_genus_filter :
    IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs = 198585576189 ∧ ¬ Nat.Prime 22021 ∧
    (5 ^ 3 + 1 = 2 * 7 * 3 ^ 2 ∧ 2 ∣ realQuadClassNumber 70 ∧ (∀ u v : ℕ, u ^ 2 + 1 ≠ 70 * v ^ 2)) ∧
    (5 ^ 3 - 1 = 31 * 2 ^ 2 ∧ 2 ∣ realQuadClassNumber 155 ∧ (∀ u v : ℕ, u ^ 2 + 1 ≠ 155 * v ^ 2) ∧ 3 ∣ imagQuadClassNumber 31 (by decide)) := by
  have hsq70 : Squarefree (14 * 5) := Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, (by decide : Nat.Prime 7).squarefree⟩, Nat.prime_five.squarefree⟩
  have hsq155 : Squarefree (5 * 31) := Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_five.squarefree, (by norm_num : Nat.Prime 31).squarefree⟩
  have hpf70 : (14 * 5 : ℕ).primeFactors.card = 3 := by
    rw [show (14 : ℕ) = 2 * 7 by decide, (by decide : Nat.Coprime (2 * 7) 5).primeFactors_mul, Finset.card_union_of_disjoint (by decide : Nat.Coprime (2 * 7) 5).disjoint_primeFactors,
      (by decide : Nat.Coprime 2 7).primeFactors_mul, Finset.card_union_of_disjoint (by decide : Nat.Coprime 2 7).disjoint_primeFactors, Nat.prime_two.primeFactors, (by decide : Nat.Prime 7).primeFactors, Nat.prime_five.primeFactors, Finset.card_singleton, Finset.card_singleton, Finset.card_singleton]
  have hpf155 : (5 * 31 : ℕ).primeFactors.card = 2 := by
    rw [(by decide : Nat.Coprime 5 31).primeFactors_mul, Finset.card_union_of_disjoint (by decide : Nat.Coprime 5 31).disjoint_primeFactors, Nat.prime_five.primeFactors, (by norm_num : Nat.Prime 31).primeFactors, Finset.card_singleton, Finset.card_singleton]
  have h70 := (realQuad_genus_of_genPell (a := 14) (b := 5) hsq70 (by decide) (by decide) ⟨3, 5, by decide⟩).1 (Or.inl (by decide))
  have h155 := (realQuad_genus_of_genPell (a := 5) (b := 31) hsq155 (by decide) (by decide) ⟨5, 2, by decide⟩).2 (by decide)
  rw [hpf70] at h70; rw [hpf155] at h155
  exact ⟨descartesSpoof_isSpoofPerfect, by unfold descartesSpoof spoofValue; norm_num, by norm_num,
    ⟨by decide, h70, genPell_neg_pell_impossible hsq70 (by decide) (by decide) ⟨3, 5, by decide⟩⟩,
    ⟨by decide, h155, genPell_neg_pell_impossible hsq155 (by decide) (by decide) ⟨5, 2, by decide⟩,
      (imagQuad_exact_order_and_k_dvd_classNumber (Q := 5) (k := 3) (d := 31) (w := 2) (by decide) (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)).2.1⟩⟩

end Strategy.Proofs
