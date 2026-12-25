module

public import Assumptions.Helpers
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent
public import Strategy.Proofs.ImagQuadMinkowskiBounds
public import Strategy.Proofs.ImagQuadUniversalDescentAndGenus

import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher Minkowski Bounds (`47 ≤ d_A, d_q`, `58 ≤ d_q`) & Fermat / `IsSquare (p - 1)` Coupling

1. **`minkowski_coprime_order_criterion`**: generalized Minkowski criterion for any exponent `M`.
2. **`imagQuad_classNumber_coprime_of_coprime_six_le_46`** & **`imagQuad_classNumber_coprime_six_at_61`**:
   16 exact Minkowski witnesses (`M = 24`) certifying `Nat.Coprime ℓ 6 → Nat.Coprime ℓ h(-d)` for `1 ≤ d ≤ 46` and `d = 61`.
3. **`opn_dA_ge_47_and_dq_ge_47_of_prime_ge_five_dvd`**: unconditional `47 ≤ d_A`, `47 ≤ d_q`, and free `58 ≤ d_q` (`q % 4 = 3`).
4. **`isSquare_fermat_prime_sub_one`**, **`sigma_prime_pow_mod4_and_prime_dvd_phi3_phi5`**, and
   **`opn_isSquare_p_sub_one_sA_bounds`**: Fermat / `IsSquare (P.p - 1)` coupling (`d_A = s_A`), sharp `31 ≤ s_A` (`α = 5`), `101 ≤ s_A` (`α = 9`).
5. **`descartesSpoof_imagQuad_higher_filter`**: sharpness & anti-spoof filter (`descartesSpoof`).
-/

public section

namespace Strategy.Proofs

open NumberField QuadraticAlgebra Finset ArithmeticFunction
open scoped nonZeroDivisors sigma Real

/-! ### Section 1 — Generalized Minkowski Coprime-Order Criterion & Ideal Tests -/

/-- **Minkowski Coprime-Order Criterion**: if every nonzero prime ideal `P` of `𝓞 K` with
`absNorm P ≤ ⌊minkowskiNormBound K⌋₊` has a principal power `P ^ e` (`e ∣ M`), then `C ^ M = 1`
for every `C : ClassGroup (𝓞 K)`, every prime divisor of `classNumber K` divides `M`, and
`Nat.Coprime ℓ M → Nat.Coprime ℓ (classNumber K)`. -/
theorem minkowski_coprime_order_criterion {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (hprime : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime →
      Ideal.absNorm P ≤ ⌊NumberField.minkowskiNormBound K⌋₊ → ∃ e : ℕ, e ∣ M ∧ Submodule.IsPrincipal (P ^ e)) :
    (∀ C : ClassGroup (𝓞 K), C ^ M = 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ NumberField.classNumber K → p ∣ M) ∧
    (∀ ℓ : ℕ, Nat.Coprime ℓ M → Nat.Coprime ℓ (NumberField.classNumber K)) := by
  have hPM : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime →
      Ideal.absNorm P ≤ ⌊NumberField.minkowskiNormBound K⌋₊ → Submodule.IsPrincipal (P ^ M) := fun P hP0 hP hPN ↦ by
    obtain ⟨e, ⟨t, rfl⟩, ⟨a, ha⟩⟩ := hprime P hP0 hP hPN
    exact ⟨a ^ t, by rw [pow_mul, show P ^ e = Ideal.span {a} from ha, Ideal.span_singleton_pow]⟩
  have hfact : ∀ s : Multiset (Ideal (𝓞 K)),
      (∀ P ∈ s, Submodule.IsPrincipal (P ^ M)) → Submodule.IsPrincipal (s.prod ^ M) := fun s hs ↦ by
    induction s using Multiset.induction_on with
    | empty => rw [Multiset.prod_zero, one_pow, Ideal.one_eq_top]; exact ⟨1, Ideal.span_singleton_one.symm⟩
    | cons P s ih =>
      rw [Multiset.prod_cons, mul_pow]
      obtain ⟨a, ha⟩ := hs P (Multiset.mem_cons_self P s); obtain ⟨b, hb⟩ := ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
      exact ⟨a * b, by rw [show P ^ M = Ideal.span {a} from ha, show s.prod ^ M = Ideal.span {b} from hb,
        Ideal.span_singleton_mul_span_singleton]⟩
  have hpowM : ∀ C : ClassGroup (𝓞 K), C ^ M = 1 := fun C ↦ by
    obtain ⟨I, rfl, hIN⟩ := NumberField.exists_ideal_in_class_of_norm_le C
    have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]; change Submodule.IsPrincipal ((I : Ideal (𝓞 K)) ^ M)
    rw [← Ideal.prod_normalizedFactors_eq_self hI0]
    refine hfact _ fun P hP ↦ ?_; have hm := (Ideal.mem_normalizedFactors_iff hI0).mp hP
    exact hPM P (fun hb ↦ hI0 (le_bot_iff.mp (hb ▸ hm.2))) hm.1
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I))
        (Ideal.absNorm_dvd_absNorm_of_le hm.2)).trans (Nat.le_floor hIN))
  have hpM : ∀ p : ℕ, p.Prime → p ∣ NumberField.classNumber K → p ∣ M := fun p hp hpH ↦ by
    let : Fact p.Prime := ⟨hp⟩; obtain ⟨C, hC⟩ := exists_prime_orderOf_dvd_card p hpH
    exact hC ▸ orderOf_dvd_of_pow_eq_one (hpowM C)
  exact ⟨hpowM, hpM, fun ℓ hcop ↦ Nat.coprime_of_dvd fun p hp hpℓ hpH ↦
    hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpℓ (hpM p hp hpH))⟩

private lemma imagQuad_absNorm_span_natCast'' {d : ℕ} (hd : 0 < d) (q : ℕ) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    Ideal.absNorm (Ideal.span {(q : 𝓞 (ImagQuadField d))}) = q ^ 2 := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  rw [Ideal.absNorm_span_singleton, show (q : 𝓞 (ImagQuadField d)) = algebraMap ℤ _ (q : ℤ) by simp only [map_natCast],
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, QuadraticAlgebra.finrank_eq_two, Int.natAbs_pow, Int.natAbs_natCast]

private lemma prime_mem_of_dvd_absNorm' {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP0 : P ≠ ⊥) (hP : P.IsPrime) {q : ℕ} (hq : q.Prime) (hdvd : q ∣ Ideal.absNorm P) : (q : 𝓞 K) ∈ P := by
  have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero
    (by rw [← Ideal.absNorm_eq_natCard]; exact (Ideal.absNorm_eq_zero_iff (I := P)).not.mpr hP0)
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _; let : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := 𝓞 K ⧸ P) q (by rwa [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard])
  have hx0 : x ≠ 0 := fun h0 ↦ hq.ne_one (by rw [h0, addOrderOf_zero] at hx; exact hx.symm)
  have hqx : (q : 𝓞 K ⧸ P) * x = 0 := by rw [← nsmul_eq_mul, ← hx]; exact addOrderOf_nsmul_eq_zero x
  rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa only [map_natCast] using (mul_eq_zero.mp hqx).resolve_right hx0

private lemma prime_ideal_absNorm_is_prime_pow' {d : ℕ} (hd : 0 < d) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    ∀ {P : Ideal (𝓞 (ImagQuadField d))}, P ≠ ⊥ → P.IsPrime →
      ∃ q : ℕ, q.Prime ∧ (q : 𝓞 (ImagQuadField d)) ∈ P ∧ (Ideal.absNorm P = q ∨ Ideal.absNorm P = q ^ 2) := fun {P} hP0 hP ↦ by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  have hN1 : Ideal.absNorm P ≠ 1 := (Ideal.absNorm_eq_one_iff (I := P)).not.mpr hP.ne_top
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hN1; have hqm := prime_mem_of_dvd_absNorm' hP0 hP hq hqd
  have hNd : Ideal.absNorm P ∣ q ^ 2 :=
    imagQuad_absNorm_span_natCast'' hd q ▸ Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hqm)
  obtain ⟨e, he, heq⟩ := (Nat.dvd_prime_pow hq).mp hNd
  interval_cases e
  · exact absurd (by simpa only [pow_zero] using heq) hN1
  · exact ⟨q, hq, hqm, Or.inl (by simpa only [pow_one] using heq)⟩
  · exact ⟨q, hq, hqm, Or.inr heq⟩

private lemma ideal_eq_of_le_of_absNorm_eq' {K : Type*} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI0 : I ≠ ⊥) (hle : I ≤ J) (hN : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
  have hJp : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := J)).not.mpr fun h0 ↦ hI0 (le_bot_iff.mp (h0 ▸ hle)))
  have hNL : Ideal.absNorm L = 1 := Nat.mul_left_cancel hJp (by rw [← map_mul, ← hL, hN, mul_one])
  rw [hL, (Ideal.absNorm_eq_one_iff (I := L)).mp hNL, Ideal.mul_top]

private lemma prime_ideal_norm_eq_prime_root {d : ℕ} {a b : ℤ} {q : ℕ}
    [Fact (¬ IsSquare (-(d : ℚ)))] (hq : q.Prime) (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    {P : Ideal (𝓞 (ImagQuadField d))} (hP0 : P ≠ ⊥) (hP : P.IsPrime) (hPN : Ideal.absNorm P = q) :
    ∃ t : ZMod q, t ^ 2 = (a : ZMod q) + (b : ZMod q) * t ∧
      ∀ z : QuadraticAlgebra ℤ a b, z ∈ P.map e.toRingHom ↔ (z.re : ZMod q) + (z.im : ZMod q) * t = 0 := by
  let P' := P.map e.toRingHom; have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  let : Field (𝓞 (ImagQuadField d) ⧸ P) := Ideal.Quotient.field P
  have hcard : Nat.card (QuadraticAlgebra ℤ a b ⧸ P') = q := by
    rw [← Nat.card_congr (Ideal.quotientEquiv P P' e rfl).toEquiv, ← Ideal.absNorm_eq_natCard, hPN]
  have : Finite (QuadraticAlgebra ℤ a b ⧸ P') := Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
  let : Fintype (QuadraticAlgebra ℤ a b ⧸ P') := Fintype.ofFinite _
  have hFc : Fintype.card (QuadraticAlgebra ℤ a b ⧸ P') = q := by rw [← Nat.card_eq_fintype_card, hcard]
  have hqm' : (q : QuadraticAlgebra ℤ a b) ∈ P' := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem e.toRingHom (prime_mem_of_dvd_absNorm' hP0 hP hq (hPN ▸ dvd_refl q))
  have : Nontrivial (QuadraticAlgebra ℤ a b ⧸ P') := Fintype.one_lt_card_iff_nontrivial.mp (hFc ▸ hq.one_lt)
  have hq0 : (q : QuadraticAlgebra ℤ a b ⧸ P') = 0 := by rw [← map_natCast (Ideal.Quotient.mk P'), Ideal.Quotient.eq_zero_iff_mem]; exact hqm'
  have : CharP (QuadraticAlgebra ℤ a b ⧸ P') q := ⟨fun n ↦ ⟨fun hn ↦ by
    by_contra hnd; have hb := Nat.gcd_eq_gcd_ab q n; rw [(hq.coprime_iff_not_dvd.mpr hnd).gcd_eq_one, Nat.cast_one] at hb
    have hc := congrArg (Int.cast (R := QuadraticAlgebra ℤ a b ⧸ P')) hb
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq0, hn, zero_mul, add_zero] at hc
    exact one_ne_zero hc, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hq0, zero_mul]⟩⟩
  let : Fact q.Prime := ⟨hq⟩; let φ : ZMod q →+* (QuadraticAlgebra ℤ a b ⧸ P') := ZMod.castHom (dvd_refl q) _
  let eφ := RingEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨RingHom.injective φ, by rw [ZMod.card, hFc]⟩)
  let ψ : QuadraticAlgebra ℤ a b →+* ZMod q := eφ.symm.toRingHom.comp (Ideal.Quotient.mk P')
  refine ⟨ψ ω, ?_, fun z ↦ ?_⟩
  · rw [← map_pow, QuadraticAlgebra.omega_pow_two_eq_add, map_add,
      show a • (1 : QuadraticAlgebra ℤ a b) = (a : _) by
        ext <;> simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one,
          QuadraticAlgebra.im_one, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id, smul_eq_mul, mul_one, mul_zero],
      show b • (ω : QuadraticAlgebra ℤ a b) = (b : QuadraticAlgebra ℤ a b) * ω by
        ext <;> simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_omega, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, Int.cast_id, smul_eq_mul, mul_zero, add_zero, zero_mul], map_mul, map_intCast, map_intCast]
  · have hψz : ψ z = (z.re : ZMod q) + (z.im : ZMod q) * ψ ω := by
      conv_lhs => rw [show z = (z.re : QuadraticAlgebra ℤ a b) + (z.im : QuadraticAlgebra ℤ a b) * ω by
        ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Int.cast_id] <;> ring]
      rw [map_add, map_mul, map_intCast, map_intCast]
    rw [← hψz]; change z ∈ P' ↔ eφ.symm (Ideal.Quotient.mk P' z) = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_eq_zero_iff eφ.symm eφ.symm.injective]

private lemma prime_ideal_pow_principal_24 {d q : ℕ} {a b : ℤ} [Fact (¬ IsSquare (-(d : ℚ)))]
    (hd : 0 < d) (hq : q.Prime) (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    (hcert : ((q : ℤ) ∣ QuadraticAlgebra.discr a b) ∨ (∀ t : ZMod q, t ^ 2 ≠ (a : ZMod q) + (b : ZMod q) * t) ∨
      (∃ (k : ℕ) (α : QuadraticAlgebra ℤ a b), k ∣ 24 ∧ QuadraticAlgebra.norm α = (q : ℤ) ^ k ∧ ¬ ((q : ℤ) ∣ α.re ∧ (q : ℤ) ∣ α.im)))
    {P : Ideal (𝓞 (ImagQuadField d))} (hP0 : P ≠ ⊥) (hP : P.IsPrime)
    (hqm : (q : 𝓞 (ImagQuadField d)) ∈ P) (hPN : Ideal.absNorm P = q ∨ Ideal.absNorm P = q ^ 2) :
    ∃ m : ℕ, m ∣ 24 ∧ Submodule.IsPrincipal (P ^ m) := by
  rcases hPN with hq1 | hq2
  · obtain ⟨J, hPJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hqm)
    have hJN : Ideal.absNorm J = q := Nat.mul_left_cancel hq.pos
      (by rw [← hq1, ← map_mul, ← hPJ, imagQuad_absNorm_span_natCast'' hd q, sq, hq1])
    have hJ0 : J ≠ ⊥ := fun h0 ↦ hq.ne_zero (by rw [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hJN; exact hJN.symm)
    have hJ_pr : J.IsPrime := by
      have hJnt : J ≠ ⊤ := fun ht ↦ hq.ne_one (by rw [(Ideal.absNorm_eq_one_iff (I := J)).mpr ht] at hJN; exact hJN.symm)
      obtain ⟨Q, hQ⟩ := Multiset.exists_mem_of_ne_zero (s := UniqueFactorizationMonoid.normalizedFactors J)
        fun h0 ↦ hJnt (by rw [← Ideal.prod_normalizedFactors_eq_self hJ0, h0, Multiset.prod_zero, Ideal.one_eq_top])
      have hm := (Ideal.mem_normalizedFactors_iff hJ0).mp hQ
      have hQN : Ideal.absNorm Q = q := ((Nat.dvd_prime hq).mp (hJN ▸ Ideal.absNorm_dvd_absNorm_of_le hm.2)).resolve_left
        ((Ideal.absNorm_eq_one_iff (I := Q)).not.mpr hm.1.ne_top)
      exact ideal_eq_of_le_of_absNorm_eq' hJ0 hm.2 (hJN.trans hQN.symm) ▸ hm.1
    rcases hcert with hram | hinert | ⟨k, α, hk24, hnorm_α, hprim_α⟩
    · obtain ⟨tP, htP, hPiff⟩ := prime_ideal_norm_eq_prime_root hq e hP0 hP hq1
      obtain ⟨tJ, htJ, hJiff⟩ := prime_ideal_norm_eq_prime_root hq e hJ0 hJ_pr hJN
      let : Fact q.Prime := ⟨hq⟩
      have hd0 : (b : ZMod q) ^ 2 + 4 * (a : ZMod q) = 0 := by
        have h0 : ((QuadraticAlgebra.discr a b : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hram
        rw [QuadraticAlgebra.discr_def] at h0; push_cast at h0; exact h0
      have ht_eq : tP = tJ := by
        by_cases hq2 : q = 2
        · subst hq2
          have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
          have hb0 : (b : ZMod 2) = 0 := sq_eq_zero_iff.mp (by
            have h4 : (4 : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff 4 2 |>.mpr (by decide)
            simpa only [h4, zero_mul, add_zero] using hd0)
          rw [hb0, zero_mul, add_zero] at htP htJ
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
            calc (tP - tJ) ^ 2 = tP ^ 2 - 2 * tP * tJ + tJ ^ 2 := by ring
              _ = 2 * (a : ZMod 2) - 2 * tP * tJ := by rw [htP, htJ]; ring
              _ = 0 := by rw [h2]; ring))
        · have h2ne : (2 : ZMod q) ≠ 0 := fun h0 ↦ by
            have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h0))
            have := hq.two_le; omega
          have h2t : ∀ t : ZMod q, t ^ 2 = (a : ZMod q) + (b : ZMod q) * t → 2 * t = (b : ZMod q) := fun t ht ↦
            sub_eq_zero.mp (sq_eq_zero_iff.mp (by
              calc (2 * t - (b : ZMod q)) ^ 2 = 4 * (t ^ 2 - (a : ZMod q) - (b : ZMod q) * t) + ((b : ZMod q) ^ 2 + 4 * (a : ZMod q)) := by ring
                _ = 0 := by rw [ht, hd0]; ring))
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ZMod q) * (tP - tJ) = 0 by rw [mul_sub, h2t tP htP, h2t tJ htJ, sub_self])).resolve_left h2ne)
      have hPeqJ : P = J := ideal_eq_of_le_of_absNorm_eq' hP0 (fun x hx ↦ by
        rcases (Ideal.mem_map_iff_of_surjective _ e.surjective).mp ((hJiff (e x)).mpr (ht_eq ▸ (hPiff (e x)).mp (Ideal.mem_map_of_mem e.toRingHom hx))) with ⟨y, hy, hyx⟩
        exact e.injective hyx ▸ hy) (hq1.trans hJN.symm)
      exact ⟨2, by decide, ⟨(q : 𝓞 (ImagQuadField d)), by change P ^ 2 = Ideal.span {(q : 𝓞 (ImagQuadField d))}; rw [sq, hPJ, ← hPeqJ]⟩⟩
    · obtain ⟨t, ht, _⟩ := prime_ideal_norm_eq_prime_root hq e hP0 hP hq1; exact absurd ht (hinert t)
    · by_cases hsame : P = J
      · exact ⟨2, by decide, ⟨(q : 𝓞 (ImagQuadField d)), by change P ^ 2 = Ideal.span {(q : 𝓞 (ImagQuadField d))}; rw [sq, hPJ, ← hsame]⟩⟩
      · let αO := e.symm α
        have hαN : Ideal.absNorm (Ideal.span {αO}) = q ^ k := by
          rw [Ideal.absNorm_span_singleton, (Algebra.norm_eq_of_algEquiv e.toIntAlgEquiv αO).symm,
            show e.toIntAlgEquiv αO = α from e.apply_symm_apply α, Algebra.norm_quadraticAlgebra_apply, hnorm_α, Int.natAbs_pow, Int.natAbs_natCast]
        have hα0 : Ideal.span {αO} ≠ ⊥ := fun h0 ↦ (pow_pos hq.pos k).ne (by rwa [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hαN)
        have hPm := Ring.DimensionLEOne.maximalOfPrime hP0 hP; have hJm := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ_pr
        have hF_PJ : ∀ R ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}), R = P ∨ R = J := fun R hR ↦ by
          have hm := (Ideal.mem_normalizedFactors_iff hα0).mp hR
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ((Ideal.absNorm_eq_one_iff (I := R)).not.mpr hm.1.ne_top)
          have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (dvd_trans hpd (hαN ▸ Ideal.absNorm_dvd_absNorm_of_le hm.2)))
          have hqR := prime_mem_of_dvd_absNorm' (fun hb ↦ hα0 (le_bot_iff.mp (hb ▸ hm.2))) hm.1 hq (hpq ▸ hpd)
          exact (hm.1.mul_le.mp (hPJ ▸ (Ideal.span_singleton_le_iff_mem R).mpr hqR)).imp
            (fun h ↦ (hPm.eq_of_le hm.1.ne_top h).symm) (fun h ↦ (hJm.eq_of_le hm.1.ne_top h).symm)
        have hnot_both : ¬ (P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}) ∧
            J ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})) := by
          rintro ⟨hPi, hJi⟩
          have hle : Ideal.span {αO} ≤ Ideal.span {(q : 𝓞 (ImagQuadField d))} := by
            rw [hPJ, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr (hPm.coprime_of_ne hJm hsame))]
            exact le_inf ((Ideal.mem_normalizedFactors_iff hα0).mp hPi).2 ((Ideal.mem_normalizedFactors_iff hα0).mp hJi).2
          rcases Ideal.mem_span_singleton.mp (hle (Ideal.subset_span (Set.mem_singleton αO))) with ⟨βO, hβO⟩
          have hβ : α = (q : QuadraticAlgebra ℤ a b) * e βO := by simpa only [αO, RingEquiv.apply_symm_apply, map_mul, map_natCast] using congrArg e hβO
          exact hprim_α ⟨⟨(e βO).re, by simpa only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero] using congrArg QuadraticAlgebra.re hβ⟩,
            ⟨(e βO).im, by simpa only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero] using congrArg QuadraticAlgebra.im hβ⟩⟩
        have hpow_all : ∀ R : Ideal (𝓞 (ImagQuadField d)), Ideal.absNorm R = q →
            (∀ T ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}), T = R) → Ideal.span {αO} = R ^ k := fun R hRN hall ↦ by
          set s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})).card
          have hprod : ∀ t : Multiset (Ideal (𝓞 (ImagQuadField d))), (∀ T ∈ t, T = R) → t.prod = R ^ t.card := fun t ht ↦ by
            induction t using Multiset.induction_on with
            | empty => simp only [Multiset.prod_zero, Multiset.card_zero, pow_zero]
            | cons T t ih => rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', ht T (Multiset.mem_cons_self T t), ih fun U hU ↦ ht U (Multiset.mem_cons_of_mem hU)]
          have hsp : Ideal.span {αO} = R ^ s := by rw [← Ideal.prod_normalizedFactors_eq_self hα0]; exact hprod _ hall
          have hs_eq : s = k := Nat.pow_right_injective hq.two_le (by dsimp only; rw [← hRN, ← map_pow, ← hsp, hαN, hRN])
          rwa [hs_eq] at hsp
        by_cases hPi : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})
        · exact ⟨k, hk24, ⟨αO, (hpow_all P hq1 fun R hR ↦ (hF_PJ R hR).resolve_right fun hRJ ↦ hnot_both ⟨hPi, hRJ ▸ hR⟩).symm⟩⟩
        · have hspJ := hpow_all J hJN fun R hR ↦ (hF_PJ R hR).resolve_left fun hRP ↦ hPi (hRP ▸ hR)
          let P0 : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩
          let J0 : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩
          have hPJ1 : ClassGroup.mk0 P0 * ClassGroup.mk0 J0 = 1 := by rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(q : 𝓞 (ImagQuadField d)), hPJ.symm⟩
          have hJk1 : (ClassGroup.mk0 J0) ^ k = 1 := by rw [← map_pow, ClassGroup.mk0_eq_one_iff]; exact ⟨αO, hspJ.symm⟩
          have hPk1 : ClassGroup.mk0 (P0 ^ k) = 1 := by
            rw [map_pow]; have hmul : (ClassGroup.mk0 P0) ^ k * (ClassGroup.mk0 J0) ^ k = 1 := by rw [← mul_pow, hPJ1, one_pow]
            rwa [hJk1, mul_one] at hmul
          exact ⟨k, hk24, (ClassGroup.mk0_eq_one_iff (P0 ^ k).2).mp hPk1⟩
  · have hq0 : Ideal.span {(q : 𝓞 (ImagQuadField d))} ≠ ⊥ := fun h0 ↦ (pow_pos hq.pos 2).ne
      (by have hN := imagQuad_absNorm_span_natCast'' hd q; rwa [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hN)
    have hEq := ideal_eq_of_le_of_absNorm_eq' hq0 ((Ideal.span_singleton_le_iff_mem P).mpr hqm) (by rw [imagQuad_absNorm_span_natCast'' hd q, hq2])
    exact ⟨1, one_dvd 24, ⟨(q : 𝓞 (ImagQuadField d)), by rw [pow_one]; exact hEq.symm⟩⟩

private lemma floor_mul_sqrt_lt_of_sq' {c d B : ℕ} (hsq : (c : ℝ) ^ 2 * (d : ℝ) < (B : ℝ) ^ 2 * 3.14 ^ 2) :
    ⌊((c : ℝ) / Real.pi) * Real.sqrt d⌋₊ < B := by
  have hpi := Real.pi_gt_d2
  have hBp : (0 : ℝ) < (B : ℝ) := by by_contra h0; push Not at h0; rw [le_antisymm h0 (Nat.cast_nonneg B)] at hsq; nlinarith [sq_nonneg (c : ℝ), Nat.cast_nonneg (α := ℝ) d]
  have h1 : (((c : ℝ) / Real.pi) * Real.sqrt d) ^ 2 < (B : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d), div_mul_eq_mul_div, div_lt_iff₀ (pow_pos Real.pi_pos 2)]
    have : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith [sq_nonneg (B : ℝ)]
  exact (Nat.floor_lt (by positivity)).mpr (by nlinarith [show 0 ≤ ((c : ℝ) / Real.pi) * Real.sqrt d by positivity])

private lemma prime_lt_10 {q : ℕ} (hq : q.Prime) (hlt : q < 10) : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  have := hq.two_le; have : q ≠ 4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hq)
  have : q ≠ 6 := fun h ↦ (by decide : ¬ Nat.Prime 6) (h ▸ hq)
  have : q ≠ 8 := fun h ↦ (by decide : ¬ Nat.Prime 8) (h ▸ hq); have : q ≠ 9 := fun h ↦ (by decide : ¬ Nat.Prime 9) (h ▸ hq); omega

private lemma imagQuad_coprime_six_of_primes_lt {d B : ℕ} {a b : ℤ} (hd : 0 < d)
    (e : letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    (hB : letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; ⌊NumberField.minkowskiNormBound (ImagQuadField d)⌋₊ < B)
    (hcert : ∀ q : ℕ, q.Prime → q < B → ((q : ℤ) ∣ QuadraticAlgebra.discr a b) ∨ (∀ t : ZMod q, t ^ 2 ≠ (a : ZMod q) + (b : ZMod q) * t) ∨
      (∃ (k : ℕ) (α : QuadraticAlgebra ℤ a b), k ∣ 24 ∧ QuadraticAlgebra.norm α = (q : ℤ) ^ k ∧ ¬ ((q : ℤ) ∣ α.re ∧ (q : ℤ) ∣ α.im))) :
    ∀ ℓ : ℕ, Nat.Coprime ℓ 6 → Nat.Coprime ℓ (imagQuadClassNumber d hd) := by
  dsimp only [imagQuadClassNumber]; let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  refine fun ℓ h ↦ (minkowski_coprime_order_criterion (M := 24) fun P hP0 hP hPN_le ↦ ?_).2.2 ℓ
    (((h.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right 3).mul_right (h.coprime_dvd_right (by decide : 3 ∣ 6)))
  obtain ⟨q, hq, hqm, hPN⟩ := prime_ideal_absNorm_is_prime_pow' hd hP0 hP
  have hqB : q < B := by rcases hPN with h1 | h2; · omega
                         · have := Nat.le_self_pow (by decide : 2 ≠ 0) q; omega
  exact prime_ideal_pow_principal_24 hd hq e (hcert q hq hqB) hP0 hP hqm hPN

private lemma cert24_ne3 {d B : ℕ} (hd : 0 < d) (hsq : Squarefree d) (hm : d % 4 = 1 ∨ d % 4 = 2)
    (hsqB : (4 : ℝ) ^ 2 * (d : ℝ) < (B : ℝ) ^ 2 * 3.14 ^ 2)
    (hcert : ∀ q : ℕ, q.Prime → q < B → ((q : ℤ) ∣ QuadraticAlgebra.discr (-(d : ℤ)) 0) ∨
      (∀ t : ZMod q, t ^ 2 ≠ ((-(d : ℤ) : ℤ) : ZMod q) + ((0 : ℤ) : ZMod q) * t) ∨
      (∃ (k : ℕ) (α : QuadraticAlgebra ℤ (-(d : ℤ)) 0), k ∣ 24 ∧ QuadraticAlgebra.norm α = (q : ℤ) ^ k ∧ ¬ ((q : ℤ) ∣ α.re ∧ (q : ℤ) ∣ α.im))) :
    ∀ ℓ : ℕ, Nat.Coprime ℓ 6 → Nat.Coprime ℓ (imagQuadClassNumber d hd) :=
  imagQuad_coprime_six_of_primes_lt hd (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq hm)
    (by let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; rw [((imagQuad_discr_and_minkowskiNormBound hd hsq).2.2.1 hm).2]; exact floor_mul_sqrt_lt_of_sq' hsqB) hcert

private lemma cert24_eq3 {d B : ℕ} (hd : 0 < d) (hsq : Squarefree d) (hm : d % 4 = 3)
    (hsqB : (2 : ℝ) ^ 2 * (d : ℝ) < (B : ℝ) ^ 2 * 3.14 ^ 2)
    (hcert : ∀ q : ℕ, q.Prime → q < B → ((q : ℤ) ∣ QuadraticAlgebra.discr (-(((d + 1) / 4 : ℕ) : ℤ)) 1) ∨
      (∀ t : ZMod q, t ^ 2 ≠ ((-(((d + 1) / 4 : ℕ) : ℤ) : ℤ) : ZMod q) + ((1 : ℤ) : ZMod q) * t) ∨
      (∃ (k : ℕ) (α : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1), k ∣ 24 ∧ QuadraticAlgebra.norm α = (q : ℤ) ^ k ∧ ¬ ((q : ℤ) ∣ α.re ∧ (q : ℤ) ∣ α.im))) :
    ∀ ℓ : ℕ, Nat.Coprime ℓ 6 → Nat.Coprime ℓ (imagQuadClassNumber d hd) :=
  imagQuad_coprime_six_of_primes_lt hd (imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq hm)
    (by let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; rw [((imagQuad_discr_and_minkowskiNormBound hd hsq).2.2.2.1 hm).2]; exact floor_mul_sqrt_lt_of_sq' hsqB) hcert

/-! ### Section 2 — 16 Exact Minkowski Witnesses (`23 ≤ d ≤ 46` & `d = 61`) -/

private lemma imagQuad_classNumber_coprime_six_squarefree_23_to_46 {d : ℕ}
    (hd : 0 < d) (hsq : Squarefree d) (hd23 : 23 ≤ d) (hd46 : d ≤ 46) :
    ∀ ℓ : ℕ, Nat.Coprime ℓ 6 → Nat.Coprime ℓ (imagQuadClassNumber d hd) := by
  have hcases : d = 23 ∨ d = 26 ∨ d = 29 ∨ d = 30 ∨ d = 31 ∨ d = 33 ∨ d = 34 ∨ d = 35 ∨
      d = 37 ∨ d = 38 ∨ d = 39 ∨ d = 41 ∨ d = 42 ∨ d = 43 ∨ d = 46 := by
    have : ¬ 4 ∣ d := fun h ↦ Nat.prime_two.not_isUnit (hsq 2 (by omega))
    have : ¬ 9 ∣ d := fun h ↦ Nat.prime_three.not_isUnit (hsq 3 (by omega))
    have : ¬ 25 ∣ d := fun h ↦ Nat.prime_five.not_isUnit (hsq 5 (by omega)); omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine cert24_eq3 hd hsq rfl (B := 4) (by norm_num) fun q hq hqB ↦ ?_
    rcases (show q = 2 ∨ q = 3 by have := prime_lt_10 hq (by omega); omega) with rfl | rfl
    · exact Or.inr <| Or.inr ⟨3, ⟨1, 1⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inr <| Or.inr ⟨3, ⟨1, 2⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
  · refine cert24_ne3 hd hsq (Or.inr rfl) (B := 7) (by norm_num) fun q hq hqB ↦ ?_
    rcases (show q = 2 ∨ q = 3 ∨ q = 5 by have := prime_lt_10 hq (by omega); omega) with rfl | rfl | rfl
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inr <| Or.inr ⟨3, ⟨1, 1⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inr <| Or.inr ⟨6, ⟨109, 12⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
  · refine cert24_ne3 hd hsq (Or.inl rfl) (B := 7) (by norm_num) fun q hq hqB ↦ ?_
    rcases (show q = 2 ∨ q = 3 ∨ q = 5 by have := prime_lt_10 hq (by omega); omega) with rfl | rfl | rfl
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inr <| Or.inr ⟨6, ⟨2, 5⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inr <| Or.inr ⟨3, ⟨3, 2⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
  · refine cert24_ne3 hd hsq (Or.inr rfl) (B := 7) (by norm_num) fun q hq hqB ↦ ?_
    rcases (show q = 2 ∨ q = 3 ∨ q = 5 by have := prime_lt_10 hq (by omega); omega) with rfl | rfl | rfl <;>
      exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
  · refine cert24_eq3 hd hsq rfl (B := 4) (by norm_num) fun q hq hqB ↦ ?_
    rcases (show q = 2 ∨ q = 3 by have := prime_lt_10 hq (by omega); omega) with rfl | rfl
    · exact Or.inr <| Or.inr ⟨3, ⟨0, 1⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inr <| Or.inl (by decide)
  · refine cert24_ne3 hd hsq (Or.inl rfl) (B := 8) (by norm_num) fun q hq hqB ↦ ?_
    rcases prime_lt_10 hq (by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inr <| Or.inl (by decide)
    · exact Or.inr <| Or.inr ⟨2, ⟨4, 1⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
  · refine cert24_ne3 hd hsq (Or.inr rfl) (B := 8) (by norm_num) fun q hq hqB ↦ ?_
    rcases prime_lt_10 hq (by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inr <| Or.inl (by decide)
    · exact Or.inr <| Or.inr ⟨4, ⟨9, 4⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inr <| Or.inr ⟨4, ⟨15, 8⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
  · refine cert24_eq3 hd hsq rfl (B := 4) (by norm_num) fun q hq hqB ↦ ?_
    rcases (show q = 2 ∨ q = 3 by have := prime_lt_10 hq (by omega); omega) with rfl | rfl
    · exact Or.inr <| Or.inl (by decide)
    · exact Or.inr <| Or.inr ⟨2, ⟨0, 1⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
  · refine cert24_ne3 hd hsq (Or.inl rfl) (B := 8) (by norm_num) fun q hq hqB ↦ ?_
    rcases prime_lt_10 hq (by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    all_goals exact Or.inr <| Or.inl (by decide)
  · refine cert24_ne3 hd hsq (Or.inr rfl) (B := 8) (by norm_num) fun q hq hqB ↦ ?_
    rcases prime_lt_10 hq (by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inr <| Or.inr ⟨6, ⟨11, 4⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inr <| Or.inl (by decide)
    · exact Or.inr <| Or.inr ⟨3, ⟨1, 3⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
  · refine cert24_eq3 hd hsq rfl (B := 4) (by norm_num) fun q hq hqB ↦ ?_
    rcases (show q = 2 ∨ q = 3 by have := prime_lt_10 hq (by omega); omega) with rfl | rfl
    · exact Or.inr <| Or.inr ⟨4, ⟨2, 1⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
  · refine cert24_ne3 hd hsq (Or.inl rfl) (B := 9) (by norm_num) fun q hq hqB ↦ ?_
    rcases prime_lt_10 hq (by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inr <| Or.inr ⟨8, ⟨40, 11⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inr <| Or.inr ⟨4, ⟨16, 3⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inr <| Or.inr ⟨8, ⟨2360, 69⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
  · refine cert24_ne3 hd hsq (Or.inr rfl) (B := 9) (by norm_num) fun q hq hqB ↦ ?_
    rcases prime_lt_10 hq (by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inr <| Or.inl (by decide)
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
  · refine cert24_eq3 hd hsq rfl (B := 5) (by norm_num) fun q hq hqB ↦ ?_
    rcases (show q = 2 ∨ q = 3 by have := prime_lt_10 hq (by omega); omega) with rfl | rfl <;> exact Or.inr <| Or.inl (by decide)
  · refine cert24_ne3 hd hsq (Or.inr rfl) (B := 9) (by norm_num) fun q hq hqB ↦ ?_
    rcases prime_lt_10 hq (by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
    · exact Or.inr <| Or.inl (by decide)
    · exact Or.inr <| Or.inr ⟨4, ⟨21, 2⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
    · exact Or.inr <| Or.inl (by decide)

/-- For EVERY `1 ≤ d ≤ 46` (squarefree or not), `Nat.Coprime ℓ 6 → Nat.Coprime ℓ h(-d)`. -/
theorem imagQuad_classNumber_coprime_of_coprime_six_le_46 {d : ℕ} (hd : 0 < d) (hd46 : d ≤ 46) :
    ∀ ℓ : ℕ, Nat.Coprime ℓ 6 → Nat.Coprime ℓ (imagQuadClassNumber d hd) := by
  obtain ⟨d₀, f, hd₀, hf, hmul, hsq₀⟩ := Nat.sq_mul_squarefree_of_pos hd
  have hd_eq : d = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
  have hd₀_le : d₀ ≤ 46 := by have := Nat.one_le_pow 2 f hf; nlinarith
  rw [show imagQuadClassNumber d hd = imagQuadClassNumber d₀ hd₀ by simpa only [← hd_eq] using imagQuadClassNumber_mul_sq hd₀ hf]
  by_cases h22 : d₀ ≤ 22
  · intro ℓ hcop; obtain ⟨R, hR⟩ := imagQuad_classNumber_eq_two_pow_of_le_22 hd₀ h22
    rw [hR]; exact (hcop.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right R
  · exact imagQuad_classNumber_coprime_six_squarefree_23_to_46 hd₀ hsq₀ (by omega) hd₀_le

/-- At `d = 61`, `h(-61)` is `{2, 3}`-smooth (`h(-61) = 6`): `Nat.Coprime ℓ 6 → Nat.Coprime ℓ h(-61)`. -/
theorem imagQuad_classNumber_coprime_six_at_61 :
    ∀ ℓ : ℕ, Nat.Coprime ℓ 6 → Nat.Coprime ℓ (imagQuadClassNumber 61 (by decide)) := by
  refine cert24_ne3 (d := 61) (by decide) ((by norm_num : Nat.Prime 61).squarefree) (Or.inl rfl) (B := 10) (by norm_num) fun q hq hqB ↦ ?_
  rcases prime_lt_10 hq hqB with rfl | rfl | rfl | rfl
  · exact Or.inl (by rw [QuadraticAlgebra.discr_def]; norm_num)
  · exact Or.inr <| Or.inl (by decide)
  · exact Or.inr <| Or.inr ⟨3, ⟨8, 1⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩
  · exact Or.inr <| Or.inr ⟨6, ⟨282, 25⟩, by decide, by rw [QuadraticAlgebra.norm_def]; norm_num, by norm_num⟩

/-! ### Section 3 — Unconditional `47 ≤ d_A`, `47 ≤ d_q`, and Free `58 ≤ d_q` (`q % 4 = 3`) -/

private lemma ge_47_of_prime_ge_five_dvd_classNumber {d ℓ : ℕ} (hd : 0 < d) (hℓ : ℓ.Prime)
    (hℓ5 : 5 ≤ ℓ) (hℓ_dvd : ℓ ∣ imagQuadClassNumber d hd) : 47 ≤ d := by
  by_contra hlt
  have hcop6 : Nat.Coprime ℓ 6 :=
    (hℓ.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega).mul_right
      (hℓ.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  exact hℓ.not_dvd_one ((imagQuad_classNumber_coprime_of_coprime_six_le_46 hd (by omega) ℓ hcop6).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl ℓ) hℓ_dvd)

/-- **Unconditional Higher Lower Bounds (`47 ≤ d_A`, `47 ≤ d_q`, and free `58 ≤ d_q` for `q % 4 = 3`)**. -/
theorem opn_dA_ge_47_and_dq_ge_47_of_prime_ge_five_dvd {n : ℕ} (P : OddPerfectParams n) :
    (∀ d_A w : ℕ, 5 ≤ P.α → 0 < d_A → (∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ (P.α + 1) / 2) →
      P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2 → 47 ≤ d_A) ∧
    (∀ q d_q w : ℕ, q ∈ P.m.primeFactors → 0 < d_q → ¬ (q = 3 ∧ P.m.factorization q = 2) →
      (∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ 2 * P.m.factorization q + 1) →
      q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w ^ 2 → 47 ≤ d_q ∧ (q % 4 = 3 → 58 ≤ d_q)) := by
  refine ⟨fun d_A w hα5 hd_A ⟨ℓ, hℓ, hℓ5, hℓk⟩ heq ↦ ge_47_of_prime_ge_five_dvd_classNumber hd_A hℓ hℓ5
      (dvd_trans hℓk (opn_alpha_ge_five_k_dvd_classNumber_dA P hα5 hd_A heq).1),
    fun q d_q w hq_mem hd_q hne32 ⟨ℓ, hℓ, hℓ5, hℓk⟩ heq ↦ ?_⟩
  have hkdvd := (opn_non_euler_all_dvd_classNumber_and_bounds P hq_mem hd_q hne32 heq).1
  refine ⟨ge_47_of_prime_ge_five_dvd_classNumber hd_q hℓ hℓ5 (dvd_trans hℓk hkdvd), fun hq4 ↦ ?_⟩
  obtain ⟨d₀, f, hd₀, hf, hmul, hsq₀⟩ := Nat.sq_mul_squarefree_of_pos hd_q
  have hd_eq : d_q = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
  have hd₀_le : d₀ ≤ d_q := by rw [hd_eq]; have := Nat.one_le_pow 2 f hf; nlinarith
  have h47₀ := ge_47_of_prime_ge_five_dvd_classNumber hd₀ hℓ hℓ5
    ((show imagQuadClassNumber d_q hd_q = imagQuadClassNumber d₀ hd₀ by simpa only [← hd_eq] using imagQuadClassNumber_mul_sq hd₀ hf) ▸ dvd_trans hℓk hkdvd)
  set k := 2 * P.m.factorization q + 1
  have hqk4 : q ^ k % 4 = 3 := by rw [show k = 2 * P.m.factorization q + 1 from rfl, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod q 2, hq4]; norm_num
  have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q (Nat.prime_of_mem_primeFactors hq_mem).pos
  have hdw4 : (d₀ * (f * w) ^ 2) % 4 = 2 := by have : d₀ * (f * w) ^ 2 = q ^ k - 1 := by rw [heq, hd_eq]; ring
                                               omega
  have hfw_odd : (f * w) % 2 = 1 := by
    by_contra h; rcases (show 2 ∣ f * w by omega) with ⟨t, ht⟩; have : 4 ∣ d₀ * (f * w) ^ 2 := ⟨d₀ * t ^ 2, by rw [ht]; ring⟩; omega
  have hfw2_4 : (f * w) ^ 2 % 4 = 1 := by
    rw [show f * w = 2 * ((f * w) / 2) + 1 by omega, show (2 * ((f * w) / 2) + 1) ^ 2 = 4 * (((f * w) / 2) * ((f * w) / 2 + 1)) + 1 by ring]; omega
  have hd₀4 : d₀ % 4 = 2 := by rwa [Nat.mul_mod, hfw2_4, mul_one, Nat.mod_mod] at hdw4
  have hne50 : d₀ ≠ 50 := fun h ↦ Nat.prime_five.not_isUnit (hsq₀ 5 (by rw [h]; decide))
  have hne54 : d₀ ≠ 54 := fun h ↦ Nat.prime_three.not_isUnit (hsq₀ 3 (by rw [h]; decide))
  exact le_trans (by omega : 58 ≤ d₀) hd₀_le

/-! ### Section 4 — Fermat / `IsSquare (p - 1)` Coupling, `31 ≤ s_A` (`α = 5`), `101 ≤ s_A` (`α = 9`) -/

/-- Every Fermat-form prime `p = 2 ^ n + 1 ≥ 5` has even exponent `n` and `IsSquare (p - 1)`. -/
theorem isSquare_fermat_prime_sub_one {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hF : p = 2 ^ n + 1) :
    Even n ∧ IsSquare (p - 1) := by
  have heven : Even n := (Nat.even_or_odd n).resolve_right fun ⟨j, hj⟩ ↦ by
    have hmod3 : p % 3 = 0 := by rw [hF, hj, pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hmod3); omega
  rcases heven with ⟨m, hm⟩
  exact ⟨⟨m, hm⟩, ⟨2 ^ m, by rw [hF, Nat.add_sub_cancel, hm, ← two_mul, mul_comm, pow_mul, sq]⟩⟩

/-- Mod-4 residue of `σ 1 (p ^ (k - 1))` (and its squarefree core `s`) when `p % 4 = 1`, together
with prime-divisor characterization for `σ 1 (p ^ (ℓ - 1))` (including `Φ₃(p)` and `Φ₅(p)`). -/
theorem sigma_prime_pow_mod4_and_prime_dvd_phi3_phi5 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∀ k : ℕ, 1 ≤ k → σ 1 (p ^ (k - 1)) % 4 = k % 4) ∧
    (∀ k s x : ℕ, Odd k → σ 1 (p ^ (k - 1)) = s * x ^ 2 → s % 4 = k % 4) ∧
    (∀ ℓ r : ℕ, ℓ.Prime → r.Prime → r ∣ σ 1 (p ^ (ℓ - 1)) → r = ℓ ∨ r % ℓ = 1) ∧
    (σ 1 (p ^ 2) = p ^ 2 + p + 1 ∧ ∀ r : ℕ, r.Prime → r ∣ σ 1 (p ^ 2) → r = 3 ∨ r % 3 = 1) ∧
    (σ 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 ∧ ∀ r : ℕ, r.Prime → r ∣ σ 1 (p ^ 4) → r = 5 ∨ r % 5 = 1) := by
  have hsum4 : ∀ N : ℕ, (∑ i ∈ Finset.range N, p ^ i) % 4 = N % 4 := fun N ↦ by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
    | succ N ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp4, one_pow, ← Nat.add_mod]
  have hmod4 : ∀ k : ℕ, 1 ≤ k → σ 1 (p ^ (k - 1)) % 4 = k % 4 := fun k hk ↦ by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.sub_add_cancel hk]; exact hsum4 k
  have hs4 : ∀ k s x : ℕ, Odd k → σ 1 (p ^ (k - 1)) = s * x ^ 2 → s % 4 = k % 4 := fun k s x hk hsx ↦ by
    have h4 := hmod4 k (by rcases hk with ⟨u, rfl⟩; omega); rw [hsx] at h4
    have hk_o4 : k % 4 = 1 ∨ k % 4 = 3 := by rcases hk with ⟨u, rfl⟩; omega
    have hx_o : x % 2 = 1 := by by_contra h; rcases (show 2 ∣ x by omega) with ⟨t, rfl⟩; have : 4 ∣ s * (2 * t) ^ 2 := ⟨s * t ^ 2, by ring⟩; omega
    have hx2 : x ^ 2 % 4 = 1 := by rw [show x = 2 * (x / 2) + 1 by omega, show (2 * (x / 2) + 1) ^ 2 = 4 * ((x / 2) * (x / 2 + 1)) + 1 by ring]; omega
    rwa [Nat.mul_mod, hx2, mul_one, Nat.mod_mod] at h4
  have hphi : ∀ ℓ r : ℕ, ℓ.Prime → r.Prime → r ∣ σ 1 (p ^ (ℓ - 1)) → r = ℓ ∨ r % ℓ = 1 := fun ℓ r hℓ hr hrd ↦ by
    have hℓ1 := hℓ.pos
    have hsig : σ 1 (p ^ (ℓ - 1)) = ∑ i ∈ Finset.range ℓ, p ^ i := by rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.sub_add_cancel hℓ1]
    have hgeom : (p - 1) * σ 1 (p ^ (ℓ - 1)) = p ^ ℓ - 1 := by
      rw [hsig, mul_comm]; have hp1 := hp.pos; have hpℓ1 := Nat.one_le_pow ℓ p hp.pos; zify [hp1, hpℓ1]; exact geom_sum_mul (p : ℤ) ℓ
    have hrnp : ¬ r ∣ p := fun hrp ↦ by
      have h1 : (∑ i ∈ Finset.range ℓ, p ^ i) % r = 1 := by
        rw [show ℓ = (ℓ - 1) + 1 by omega, Finset.sum_range_succ', pow_zero, Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun i _ ↦ dvd_trans hrp (dvd_pow_self p (Nat.succ_ne_zero i))),
          zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr.one_lt]
      rw [hsig] at hrd; have := Nat.mod_eq_zero_of_dvd hrd; omega
    let : Fact r.Prime := ⟨hr⟩
    let u : (ZMod r)ˣ := Units.mk0 (p : ZMod r) fun h0 ↦ hrnp ((ZMod.natCast_eq_zero_iff p r).mp h0)
    have hup : u ^ ℓ = 1 := by
      apply Units.ext; push_cast; change (p : ZMod r) ^ ℓ = 1
      have h0 : ((p ^ ℓ - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr (hgeom ▸ dvd_mul_of_dvd_right hrd (p - 1))
      rw [Nat.cast_sub (Nat.one_le_pow ℓ p hp.pos), Nat.cast_pow, Nat.cast_one] at h0; exact sub_eq_zero.mp h0
    rcases (Nat.dvd_prime hℓ).mp (orderOf_dvd_of_pow_eq_one hup) with h1 | hord
    · left; have hpz1 : (p : ZMod r) = 1 := congrArg Units.val (orderOf_eq_one_iff.mp h1)
      have hsz : ((σ 1 (p ^ (ℓ - 1)) : ℕ) : ZMod r) = (ℓ : ZMod r) := by
        rw [hsig, Nat.cast_sum]; simp only [Nat.cast_pow, hpz1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact (Nat.prime_dvd_prime_iff_eq hr hℓ).mp ((ZMod.natCast_eq_zero_iff ℓ r).mp (hsz.symm.trans ((ZMod.natCast_eq_zero_iff _ r).mpr hrd)))
    · right; have hℓd : ℓ ∣ r - 1 := by have h := orderOf_dvd_card (x := u); rwa [hord, ZMod.card_units r] at h
      rcases hℓd with ⟨m, hm⟩; have hr2 := hr.two_le; have hℓ2 := hℓ.two_le
      have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hm; omega
      rw [show r = ℓ * m + 1 by omega, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hℓ.one_lt
  exact ⟨hmod4, hs4, hphi,
    ⟨by rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]; ring,
      fun r hr hrd ↦ hphi 3 r Nat.prime_three hr hrd⟩,
    ⟨by rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]; ring,
      fun r hr hrd ↦ hphi 5 r Nat.prime_five hr hrd⟩⟩

private lemma no_phi5_cand_47_to_100 {n : ℕ} (h47 : 47 ≤ n) (h100 : n ≤ 100) (hm4 : n % 4 = 1)
    (hne61 : n ≠ 61) (hpf : ∀ r : ℕ, r.Prime → r ∣ n → r = 5 ∨ r % 5 = 1) : False := by
  have hkill : ∀ r, r.Prime → r ∣ n → r ≠ 5 → r % 5 ≠ 1 → False := fun r hr hrd h5 hm5 ↦
    (hpf r hr hrd).elim h5 hm5
  rcases (show (n = 57 ∨ n = 69 ∨ n = 81 ∨ n = 93) ∨ (n = 49 ∨ n = 77) ∨ n = 65 ∨ n = 85 ∨
      n = 53 ∨ n = 73 ∨ n = 89 ∨ n = 97 by omega) with h | h | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill 3 Nat.prime_three (by omega) (by decide) (by decide)
  · exact hkill 7 (by norm_num) (by omega) (by decide) (by decide)
  · exact hkill 13 (by norm_num) (by decide) (by decide) (by decide)
  · exact hkill 17 (by norm_num) (by decide) (by decide) (by decide)
  all_goals exact hkill _ (by norm_num) (dvd_refl _) (by decide) (by decide)

/-- **Fermat / `IsSquare (P.p - 1)` Coupling on `s_A`**: gives `d_A = s_A`, Gauss genus bounds,
`23 ≤ s_A`, sharp **`31 ≤ s_A`** at `P.α = 5`, **`101 ≤ s_A`** at `P.α = 9`, and `47 ≤ s_A`
whenever a prime `ℓ ≥ 5` divides `k = (P.α + 1) / 2`. -/
theorem opn_isSquare_p_sub_one_sA_bounds {n s_A x : ℕ} (P : OddPerfectParams n)
    (hsq_p : IsSquare (P.p - 1)) (hα5 : 5 ≤ P.α) (hs_A : 0 < s_A) (hsq_sA : Squarefree s_A)
    (hsA_eq : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = s_A * x ^ 2) :
    let k := (P.α + 1) / 2
    let t := (imagQuadRamifiedPrimes s_A).card
    (∃ w : ℕ, P.p ^ k - 1 = s_A * w ^ 2) ∧
    (2 ^ (t - 1) * k ∣ imagQuadClassNumber s_A hs_A ∧ 16 ^ (t - 1) * k ^ 4 < 69 * s_A ^ 3) ∧
    (s_A % 4 = k % 4 ∧ (P.α % 8 = 5 → s_A % 4 = 3 ∧ 16 ^ (t - 1) * k ^ 4 < 2 * s_A ^ 3) ∧
      (P.α % 8 = 1 → s_A % 4 = 1 ∧ 2 ^ s_A.primeFactors.card * k ∣ imagQuadClassNumber s_A hs_A)) ∧
    23 ≤ s_A ∧ (P.α = 5 → 31 ≤ s_A) ∧ (P.α = 9 → 101 ≤ s_A) ∧
    ((∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ k) → 47 ≤ s_A) := by
  dsimp only; set k := (P.α + 1) / 2
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hk_odd : Odd k := ⟨(P.α - 1) / 4, by have := P.hα4; omega⟩
  have hgeom : P.p ^ k - 1 = (P.p - 1) * σ 1 (P.p ^ (k - 1)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow P.hp_prime, Nat.sub_add_cancel (by omega : 1 ≤ k), mul_comm]
    have hp1 : 1 ≤ P.p := by omega
    have hpk1 := Nat.one_le_pow k P.p (by omega); zify [hp1, hpk1]; exact (geom_sum_mul (P.p : ℤ) k).symm
  rcases hsq_p with ⟨u, hu⟩
  have heq : P.p ^ k - 1 = s_A * (u * x) ^ 2 := by rw [hgeom, hu, hsA_eq]; ring
  have heq' : P.p ^ k = 1 + s_A * (u * x) ^ 2 := by have := Nat.one_le_pow k P.p (by omega); omega
  obtain ⟨hmul, hb69, hb2, _⟩ := imagQuad_genus_mul_k_dvd_classNumber_and_growth (w := u * x)
    (by omega) (Nat.odd_iff.mpr (by have := P.hp4; omega)) hk_odd (by omega) hs_A hsq_sA (by omega) heq'
  obtain ⟨_, hs4, _, ⟨_, hphi3⟩, ⟨_, hphi5⟩⟩ := sigma_prime_pow_mod4_and_prime_dvd_phi3_phi5 P.hp_prime P.hp4
  have hsA4 := hs4 k s_A x hk_odd hsA_eq
  have h47i : (∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ k) → 47 ≤ s_A := fun hℓ ↦
    (opn_dA_ge_47_and_dq_ge_47_of_prime_ge_five_dvd P).1 s_A (u * x) hα5 hs_A hℓ heq
  refine ⟨⟨u * x, heq⟩, ⟨hmul, hb69⟩, ⟨hsA4, fun hα8 ↦ ⟨by omega, hb2 (by omega)⟩, fun hα8 ↦ ?_⟩,
    opn_alpha_ge_five_dA_ge_23_unconditional P hα5 hs_A heq, fun hα_5 ↦ ?_, fun hα_9 ↦ ?_, h47i⟩
  · have hs1 : s_A % 4 = 1 := by omega
    have ht_eq : (imagQuadRamifiedPrimes s_A).card = s_A.primeFactors.card + 1 := by
      simp only [imagQuadRamifiedPrimes, hs1, ↓reduceIte]
      exact Finset.card_insert_of_notMem fun h2 ↦ by have := Nat.dvd_of_mem_primeFactors h2; omega
    rw [ht_eq, Nat.add_sub_cancel] at hmul; exact ⟨hs1, hmul⟩
  · have h23 := opn_alpha_ge_five_dA_ge_23_unconditional P hα5 hs_A heq
    by_contra hlt; rcases (show s_A = 23 ∨ s_A = 27 by omega) with h23e | h27e
    · rcases hphi3 23 (by norm_num) (by rw [show (2 : ℕ) = k - 1 by omega, hsA_eq, h23e]; exact dvd_mul_right 23 _) with h | h <;> omega
    · exact Nat.prime_three.not_isUnit (hsq_sA 3 (by rw [h27e]; decide))
  · have h47 := h47i ⟨5, Nat.prime_five, le_rfl, by omega⟩
    have hne61 : s_A ≠ 61 := fun h61 ↦ by
      have hk_dvd := (opn_alpha_ge_five_k_dvd_classNumber_dA P hα5 hs_A heq).1
      rw [show (P.α + 1) / 2 = 5 by omega] at hk_dvd
      have h5 : 5 ∣ imagQuadClassNumber 61 (by decide) := by simpa only [h61] using hk_dvd
      exact Nat.prime_five.not_dvd_one ((imagQuad_classNumber_coprime_six_at_61 5 (by decide)).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 5) h5)
    by_contra hlt
    exact no_phi5_cand_47_to_100 h47 (by omega) (by omega) hne61 fun r hr hrd ↦
      hphi5 r hr (by rw [show (4 : ℕ) = k - 1 by omega, hsA_eq]; exact dvd_mul_of_dvd_left hrd _)

/-! ### Section 5 — Sharpness & Anti-Spoof Filter (`descartesSpoof`) -/

/-- **Sharpness & Anti-Spoof Filter**: certifies sharp `p = 5, α = 5 ⇒ s_A = 31`, non-square
`p = 313 ⇒ 313^3 - 1 = 26 * 1086^2`, excluded `(q = 3, e = 2) ⇒ 3^5 - 1 = 2 * 11^2`, and
`Assumptions.descartesSpoof` (`198585576189`, `¬ Prime 22021`, `Nat.Coprime 5 h(-61)`). -/
theorem descartesSpoof_imagQuad_higher_filter :
    (Nat.Prime 5 ∧ IsSquare (5 - 1) ∧ σ 1 (5 ^ 2) = 31 * 1 ^ 2 ∧ 5 ^ 3 - 1 = 31 * 2 ^ 2 ∧ 3 ∣ imagQuadClassNumber 31 (by decide)) ∧
    (Nat.Prime 313 ∧ 313 ^ 3 - 1 = 26 * 1086 ^ 2 ∧ 3 ∣ imagQuadClassNumber 26 (by decide)) ∧
    (3 ^ 5 - 1 = 2 * 11 ^ 2 ∧ Nat.Coprime 5 (imagQuadClassNumber 2 (by decide))) ∧
    (Assumptions.IsSpoofPerfect Assumptions.descartesSpoof ∧ (Assumptions.spoofValue Assumptions.descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ Nat.Coprime 5 (imagQuadClassNumber 61 (by decide))) :=
  ⟨⟨Nat.prime_five, ⟨2, by decide⟩, by rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_five]; norm_num,
      by decide, (imagQuad_exact_order_and_k_dvd_classNumber (Q := 5) (k := 3) (d := 31) (w := 2)
        (by decide) (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)).2.1⟩,
    ⟨by norm_num, by norm_num, (imagQuad_exact_order_and_k_dvd_classNumber (Q := 313) (k := 3) (d := 26) (w := 1086)
        (by decide) (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by norm_num)).2.1⟩,
    ⟨by decide, imagQuad_classNumber_coprime_of_coprime_six_le_46 (d := 2) (by decide) (by decide) 5 (by decide)⟩,
    ⟨Assumptions.descartesSpoof_isSpoofPerfect, by unfold Assumptions.descartesSpoof Assumptions.spoofValue; norm_num,
      fun h ↦ by have := h.eq_one_or_self_of_dvd 19 (by norm_num); omega, imagQuad_classNumber_coprime_six_at_61 5 (by decide)⟩⟩

end Strategy.Proofs
