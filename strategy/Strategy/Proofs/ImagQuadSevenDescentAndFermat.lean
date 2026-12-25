module

public import Assumptions.Helpers
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent
public import Strategy.Proofs.ImagQuadHigherBoundsAndFermatCoupling

import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Strategy.Proofs.ImagQuadMinkowskiBounds
import Strategy.Proofs.ImagQuadUniversalDescentAndGenus

/-!
# Seven-Descent Minkowski Bounds (`71 ≤ d_A, d_q, s_A`, `74 ≤ d_q`) & Sharp `h(-71) = 7`

1. **`imagQuad_classNumber_47_eq_five`** (`h(-47) = 5`) and **`imagQuad_classNumber_71_eq_seven`**
   (`h(-71) = 7`), proved unconditionally via Minkowski witnesses + prime-order ideal classes over `2`.
2. **`imagQuad_classNumber_coprime_seven_le_70`**: 13 new Minkowski witnesses (`47 ≤ d ≤ 70`,
   combining with `≤ 46` and `d = 61`) certifying `Nat.Coprime ℓ 30 → Nat.Coprime ℓ h(-d)` for
   every `1 ≤ d ≤ 70` (squarefree or not), in particular `Nat.Coprime 7 h(-d)`.
3. **`opn_dA_ge_71_and_dq_ge_71_of_prime_ge_seven_dvd`**: unconditional `71 ≤ d_A`, `71 ≤ d_q`,
   and free `74 ≤ d_q` (`q % 4 = 3`) with zero `(q = 3, e = 2)` exclusion, plus explicit
   `P.α = 13`, `P.α % 28 = 13`, and `P.m.factorization q = 3` specializations.
4. **`opn_isSquare_p_sub_one_sA_ge_71_of_prime_ge_seven_dvd`**: Fermat / `IsSquare (P.p - 1)`
   coupling (`d_A = s_A`) yielding sharp `71 ≤ s_A` (and `Φ₇` / mod-4 constraints at `P.α = 13`).
5. **`descartesSpoof_imagQuad_seven_filter`**: sharp threshold `h(-71) = 7` & anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open NumberField QuadraticAlgebra Finset ArithmeticFunction
open scoped nonZeroDivisors sigma Real

/-! ### Section 1 — Parametric Minkowski Witnesses (`M : ℕ`) & Norm-2 Order Lemma -/

private abbrev PrimCert (M q : ℕ) (a b : ℤ) : Prop :=
  (2 ∣ M ∧ (q : ℤ) ∣ QuadraticAlgebra.discr a b) ∨
  (∀ t : ZMod q, t ^ 2 ≠ (a : ZMod q) + (b : ZMod q) * t) ∨
  (∃ (k : ℕ) (α : QuadraticAlgebra ℤ a b), k ∣ M ∧ QuadraticAlgebra.norm α = (q : ℤ) ^ k ∧
    ¬ ((q : ℤ) ∣ α.re ∧ (q : ℤ) ∣ α.im))

private lemma absNorm_span_nat7 {d : ℕ} (hd : 0 < d) (q : ℕ) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    Ideal.absNorm (Ideal.span {(q : 𝓞 (ImagQuadField d))}) = q ^ 2 := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  rw [Ideal.absNorm_span_singleton, show (q : 𝓞 (ImagQuadField d)) = algebraMap ℤ _ (q : ℤ) by simp only [map_natCast],
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, QuadraticAlgebra.finrank_eq_two, Int.natAbs_pow, Int.natAbs_natCast]

private lemma prime_mem_of_dvd_absNorm7 {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP0 : P ≠ ⊥) (hP : P.IsPrime) {q : ℕ} (hq : q.Prime) (hdvd : q ∣ Ideal.absNorm P) : (q : 𝓞 K) ∈ P := by
  have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact (Ideal.absNorm_eq_zero_iff (I := P)).not.mpr hP0)
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _; let : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := 𝓞 K ⧸ P) q (by rwa [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard])
  have hx0 : x ≠ 0 := fun h0 ↦ hq.ne_one (by rw [h0, addOrderOf_zero] at hx; exact hx.symm)
  have hqx : (q : 𝓞 K ⧸ P) * x = 0 := by rw [← nsmul_eq_mul, ← hx]; exact addOrderOf_nsmul_eq_zero x
  rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa only [map_natCast] using (mul_eq_zero.mp hqx).resolve_right hx0

private lemma ideal_eq_of_le_of_absNorm_eq7 {K : Type*} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI0 : I ≠ ⊥) (hle : I ≤ J) (hN : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
  have hJp : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := J)).not.mpr fun h0 ↦ hI0 (le_bot_iff.mp (h0 ▸ hle)))
  rw [hL, (Ideal.absNorm_eq_one_iff (I := L)).mp (Nat.mul_left_cancel hJp (by rw [← map_mul, ← hL, hN, mul_one])), Ideal.mul_top]

private lemma prime_ideal_absNorm_is_prime_pow7 {d : ℕ} (hd : 0 < d) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    ∀ {P : Ideal (𝓞 (ImagQuadField d))}, P ≠ ⊥ → P.IsPrime →
      ∃ q : ℕ, q.Prime ∧ (q : 𝓞 (ImagQuadField d)) ∈ P ∧ (Ideal.absNorm P = q ∨ Ideal.absNorm P = q ^ 2) := fun {P} hP0 hP ↦ by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  have hN1 : Ideal.absNorm P ≠ 1 := (Ideal.absNorm_eq_one_iff (I := P)).not.mpr hP.ne_top
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hN1; have hqm := prime_mem_of_dvd_absNorm7 hP0 hP hq hqd
  obtain ⟨e, he, heq⟩ := (Nat.dvd_prime_pow hq).mp (absNorm_span_nat7 hd q ▸ Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hqm))
  interval_cases e
  · exact absurd (by simpa only [pow_zero] using heq) hN1
  · exact ⟨q, hq, hqm, Or.inl (by simpa only [pow_one] using heq)⟩
  · exact ⟨q, hq, hqm, Or.inr heq⟩

private lemma split_conj_ideal7 {d q : ℕ} [Fact (¬ IsSquare (-(d : ℚ)))] (hd : 0 < d) (hq : q.Prime)
    {P : Ideal (𝓞 (ImagQuadField d))} (hqm : (q : 𝓞 (ImagQuadField d)) ∈ P) (hPN : Ideal.absNorm P = q) :
    ∃ J : Ideal (𝓞 (ImagQuadField d)), Ideal.span {(q : 𝓞 (ImagQuadField d))} = P * J ∧
      Ideal.absNorm J = q ∧ J ≠ ⊥ ∧ J.IsPrime := by
  obtain ⟨J, hPJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hqm)
  have hJN : Ideal.absNorm J = q := Nat.mul_left_cancel hq.pos (by rw [← hPN, ← map_mul, ← hPJ, absNorm_span_nat7 hd q, sq, hPN])
  have hJ0 : J ≠ ⊥ := fun h0 ↦ hq.ne_zero (by rw [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hJN; exact hJN.symm)
  have hJnt : J ≠ ⊤ := fun ht ↦ hq.ne_one (by rw [(Ideal.absNorm_eq_one_iff (I := J)).mpr ht] at hJN; exact hJN.symm)
  obtain ⟨Q, hQ⟩ := Multiset.exists_mem_of_ne_zero (s := UniqueFactorizationMonoid.normalizedFactors J)
    fun h0 ↦ hJnt (by rw [← Ideal.prod_normalizedFactors_eq_self hJ0, h0, Multiset.prod_zero, Ideal.one_eq_top])
  have hm := (Ideal.mem_normalizedFactors_iff hJ0).mp hQ
  have hQN : Ideal.absNorm Q = q := ((Nat.dvd_prime hq).mp (hJN ▸ Ideal.absNorm_dvd_absNorm_of_le hm.2)).resolve_left
    ((Ideal.absNorm_eq_one_iff (I := Q)).not.mpr hm.1.ne_top)
  exact ⟨J, hPJ, hJN, hJ0, ideal_eq_of_le_of_absNorm_eq7 hJ0 hm.2 (hJN.trans hQN.symm) ▸ hm.1⟩

private lemma split_norm_pow_factors7 {d q k : ℕ} {a b : ℤ} [Fact (¬ IsSquare (-(d : ℚ)))]
    (hq : q.Prime) (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    {P J : Ideal (𝓞 (ImagQuadField d))} (hP0 : P ≠ ⊥) (hP : P.IsPrime) (hJ0 : J ≠ ⊥) (hJ : J.IsPrime)
    (hPJ : Ideal.span {(q : 𝓞 (ImagQuadField d))} = P * J)
    {α : QuadraticAlgebra ℤ a b} (hnorm : QuadraticAlgebra.norm α = (q : ℤ) ^ k) :
    let αO := e.symm α
    Ideal.span {αO} ≠ ⊥ ∧
    (∀ R ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}), R = P ∨ R = J) ∧
    (∀ R : Ideal (𝓞 (ImagQuadField d)), Ideal.absNorm R = q →
      (∀ T ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}), T = R) → Ideal.span {αO} = R ^ k) := by
  dsimp only; let αO := e.symm α
  have hαN : Ideal.absNorm (Ideal.span {αO}) = q ^ k := by
    rw [Ideal.absNorm_span_singleton, (Algebra.norm_eq_of_algEquiv e.toIntAlgEquiv αO).symm,
      show e.toIntAlgEquiv αO = α from e.apply_symm_apply α, Algebra.norm_quadraticAlgebra_apply, hnorm, Int.natAbs_pow, Int.natAbs_natCast]
  have hα0 : Ideal.span {αO} ≠ ⊥ := fun h0 ↦ (pow_pos hq.pos k).ne (by rwa [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hαN)
  have hPm := Ring.DimensionLEOne.maximalOfPrime hP0 hP; have hJm := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ
  refine ⟨hα0, fun R hR ↦ ?_, fun R hRN hall ↦ ?_⟩
  · have hm := (Ideal.mem_normalizedFactors_iff hα0).mp hR
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ((Ideal.absNorm_eq_one_iff (I := R)).not.mpr hm.1.ne_top)
    have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (dvd_trans hpd (hαN ▸ Ideal.absNorm_dvd_absNorm_of_le hm.2)))
    have hqR := prime_mem_of_dvd_absNorm7 (fun hb ↦ hα0 (le_bot_iff.mp (hb ▸ hm.2))) hm.1 hq (hpq ▸ hpd)
    exact (hm.1.mul_le.mp (hPJ ▸ (Ideal.span_singleton_le_iff_mem R).mpr hqR)).imp
      (fun h ↦ (hPm.eq_of_le hm.1.ne_top h).symm) (fun h ↦ (hJm.eq_of_le hm.1.ne_top h).symm)
  · set s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})).card
    have hprod : ∀ t : Multiset (Ideal (𝓞 (ImagQuadField d))), (∀ T ∈ t, T = R) → t.prod = R ^ t.card := fun t ht ↦ by
      induction t using Multiset.induction_on with
      | empty => simp only [Multiset.prod_zero, Multiset.card_zero, pow_zero]
      | cons T t ih => rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', ht T (Multiset.mem_cons_self T t), ih fun U hU ↦ ht U (Multiset.mem_cons_of_mem hU)]
    have hsp : Ideal.span {αO} = R ^ s := by rw [← Ideal.prod_normalizedFactors_eq_self hα0]; exact hprod _ hall
    have hs_eq : s = k := Nat.pow_right_injective hq.two_le (by dsimp only; rw [← hRN, ← map_pow, ← hsp, hαN, hRN])
    rwa [hs_eq] at hsp

private lemma prime_ideal_norm_eq_prime_root7 {d : ℕ} {a b : ℤ} {q : ℕ}
    [Fact (¬ IsSquare (-(d : ℚ)))] (hq : q.Prime) (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    {P : Ideal (𝓞 (ImagQuadField d))} (hP0 : P ≠ ⊥) (hP : P.IsPrime) (hPN : Ideal.absNorm P = q) :
    ∃ t : ZMod q, t ^ 2 = (a : ZMod q) + (b : ZMod q) * t ∧
      ∀ z : QuadraticAlgebra ℤ a b, z ∈ P.map e.toRingHom ↔ (z.re : ZMod q) + (z.im : ZMod q) * t = 0 := by
  let P' := P.map e.toRingHom; have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  let : Field (𝓞 (ImagQuadField d) ⧸ P) := Ideal.Quotient.field P
  have hcard : Nat.card (QuadraticAlgebra ℤ a b ⧸ P') = q := by rw [← Nat.card_congr (Ideal.quotientEquiv P P' e rfl).toEquiv, ← Ideal.absNorm_eq_natCard, hPN]
  have : Finite (QuadraticAlgebra ℤ a b ⧸ P') := Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
  let : Fintype (QuadraticAlgebra ℤ a b ⧸ P') := Fintype.ofFinite _
  have hFc : Fintype.card (QuadraticAlgebra ℤ a b ⧸ P') = q := by rw [← Nat.card_eq_fintype_card, hcard]
  have : Nontrivial (QuadraticAlgebra ℤ a b ⧸ P') := Fintype.one_lt_card_iff_nontrivial.mp (hFc ▸ hq.one_lt)
  have hq0 : (q : QuadraticAlgebra ℤ a b ⧸ P') = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P'), Ideal.Quotient.eq_zero_iff_mem]
    simpa only [map_natCast] using Ideal.mem_map_of_mem e.toRingHom (prime_mem_of_dvd_absNorm7 hP0 hP hq (hPN ▸ dvd_refl q))
  have : CharP (QuadraticAlgebra ℤ a b ⧸ P') q := ⟨fun n ↦ ⟨fun hn ↦ by
    by_contra hnd; have hb := Nat.gcd_eq_gcd_ab q n; rw [(hq.coprime_iff_not_dvd.mpr hnd).gcd_eq_one, Nat.cast_one] at hb
    have hc := congrArg (Int.cast (R := QuadraticAlgebra ℤ a b ⧸ P')) hb
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq0, hn, zero_mul, add_zero] at hc; exact one_ne_zero hc,
    fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hq0, zero_mul]⟩⟩
  let : Fact q.Prime := ⟨hq⟩; let φ : ZMod q →+* (QuadraticAlgebra ℤ a b ⧸ P') := ZMod.castHom (dvd_refl q) _
  let eφ := RingEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨RingHom.injective φ, by rw [ZMod.card, hFc]⟩)
  let ψ : QuadraticAlgebra ℤ a b →+* ZMod q := eφ.symm.toRingHom.comp (Ideal.Quotient.mk P')
  refine ⟨ψ ω, ?_, fun z ↦ ?_⟩
  · rw [← map_pow, QuadraticAlgebra.omega_pow_two_eq_add, map_add,
      show a • (1 : QuadraticAlgebra ℤ a b) = (a : _) by ext <;> simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id, smul_eq_mul, mul_one, mul_zero],
      show b • (ω : QuadraticAlgebra ℤ a b) = (b : QuadraticAlgebra ℤ a b) * ω by ext <;> simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id, smul_eq_mul, mul_zero, add_zero, zero_mul], map_mul, map_intCast, map_intCast]
  · have hψz : ψ z = (z.re : ZMod q) + (z.im : ZMod q) * ψ ω := by
      conv_lhs => rw [show z = (z.re : QuadraticAlgebra ℤ a b) + (z.im : QuadraticAlgebra ℤ a b) * ω by ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Int.cast_id] <;> ring]
      rw [map_add, map_mul, map_intCast, map_intCast]
    rw [← hψz]; change z ∈ P' ↔ eφ.symm (Ideal.Quotient.mk P' z) = 0; rw [← Ideal.Quotient.eq_zero_iff_mem, map_eq_zero_iff eφ.symm eφ.symm.injective]

private lemma prime_ideal_pow_principal_M {M d q : ℕ} {a b : ℤ} [Fact (¬ IsSquare (-(d : ℚ)))]
    (hd : 0 < d) (hq : q.Prime) (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b) (hcert : PrimCert M q a b)
    {P : Ideal (𝓞 (ImagQuadField d))} (hP0 : P ≠ ⊥) (hP : P.IsPrime)
    (hqm : (q : 𝓞 (ImagQuadField d)) ∈ P) (hPN : Ideal.absNorm P = q ∨ Ideal.absNorm P = q ^ 2) :
    ∃ m : ℕ, m ∣ M ∧ Submodule.IsPrincipal (P ^ m) := by
  rcases hPN with hq1 | hq2
  · obtain ⟨J, hPJ, hJN, hJ0, hJ_pr⟩ := split_conj_ideal7 hd hq hqm hq1
    rcases hcert with ⟨h2M, hram⟩ | hinert | ⟨k, α, hkM, hnorm_α, hprim_α⟩
    · obtain ⟨tP, htP, hPiff⟩ := prime_ideal_norm_eq_prime_root7 hq e hP0 hP hq1
      obtain ⟨tJ, htJ, hJiff⟩ := prime_ideal_norm_eq_prime_root7 hq e hJ0 hJ_pr hJN
      let : Fact q.Prime := ⟨hq⟩
      have hd0 : (b : ZMod q) ^ 2 + 4 * (a : ZMod q) = 0 := by
        have h0 : ((QuadraticAlgebra.discr a b : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hram
        rw [QuadraticAlgebra.discr_def] at h0; push_cast at h0; exact h0
      have ht_eq : tP = tJ := by
        by_cases hq2 : q = 2
        · subst hq2; have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
          have hb0 : (b : ZMod 2) = 0 := sq_eq_zero_iff.mp (by have h4 : (4 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide); simpa only [h4, zero_mul, add_zero] using hd0)
          rw [hb0, zero_mul, add_zero] at htP htJ
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by calc (tP - tJ) ^ 2 = tP ^ 2 - 2 * tP * tJ + tJ ^ 2 := by ring
            _ = 2 * (a : ZMod 2) - 2 * tP * tJ := by rw [htP, htJ]; ring
            _ = 0 := by rw [h2]; ring))
        · have h2ne : (2 : ZMod q) ≠ 0 := fun h0 ↦ by have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h0)); have := hq.two_le; omega
          have h2t : ∀ t : ZMod q, t ^ 2 = (a : ZMod q) + (b : ZMod q) * t → 2 * t = (b : ZMod q) := fun t ht ↦
            sub_eq_zero.mp (sq_eq_zero_iff.mp (by calc (2 * t - (b : ZMod q)) ^ 2 = 4 * (t ^ 2 - (a : ZMod q) - (b : ZMod q) * t) + ((b : ZMod q) ^ 2 + 4 * (a : ZMod q)) := by ring
              _ = 0 := by rw [ht, hd0]; ring))
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ZMod q) * (tP - tJ) = 0 by rw [mul_sub, h2t tP htP, h2t tJ htJ, sub_self])).resolve_left h2ne)
      have hPeqJ : P = J := ideal_eq_of_le_of_absNorm_eq7 hP0 (fun x hx ↦ by
        rcases (Ideal.mem_map_iff_of_surjective _ e.surjective).mp ((hJiff (e x)).mpr (ht_eq ▸ (hPiff (e x)).mp (Ideal.mem_map_of_mem e.toRingHom hx))) with ⟨y, hy, hyx⟩; exact e.injective hyx ▸ hy) (hq1.trans hJN.symm)
      exact ⟨2, h2M, ⟨(q : 𝓞 (ImagQuadField d)), by change P ^ 2 = Ideal.span {(q : 𝓞 (ImagQuadField d))}; rw [sq, hPJ, ← hPeqJ]⟩⟩
    · obtain ⟨t, ht, _⟩ := prime_ideal_norm_eq_prime_root7 hq e hP0 hP hq1; exact absurd ht (hinert t)
    · obtain ⟨hα0, hF_PJ, hpow_all⟩ := split_norm_pow_factors7 hq e hP0 hP hJ0 hJ_pr hPJ hnorm_α; let αO := e.symm α
      by_cases hsame : P = J
      · exact ⟨k, hkM, ⟨αO, (hpow_all P hq1 fun R hR ↦ (hF_PJ R hR).elim id (fun h ↦ h.trans hsame.symm)).symm⟩⟩
      · have hPm := Ring.DimensionLEOne.maximalOfPrime hP0 hP; have hJm := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ_pr
        have hnot_both : ¬ (P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}) ∧ J ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})) := by
          rintro ⟨hPi, hJi⟩
          have hle : Ideal.span {αO} ≤ Ideal.span {(q : 𝓞 (ImagQuadField d))} := by
            rw [hPJ, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr (hPm.coprime_of_ne hJm hsame))]
            exact le_inf ((Ideal.mem_normalizedFactors_iff hα0).mp hPi).2 ((Ideal.mem_normalizedFactors_iff hα0).mp hJi).2
          rcases Ideal.mem_span_singleton.mp (hle (Ideal.subset_span (Set.mem_singleton αO))) with ⟨βO, hβO⟩
          have hβ : α = (q : QuadraticAlgebra ℤ a b) * e βO := by simpa only [αO, RingEquiv.apply_symm_apply, map_mul, map_natCast] using congrArg e hβO
          exact hprim_α ⟨⟨(e βO).re, by simpa only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero] using congrArg QuadraticAlgebra.re hβ⟩,
            ⟨(e βO).im, by simpa only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero] using congrArg QuadraticAlgebra.im hβ⟩⟩
        by_cases hPi : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})
        · exact ⟨k, hkM, ⟨αO, (hpow_all P hq1 fun R hR ↦ (hF_PJ R hR).resolve_right fun hRJ ↦ hnot_both ⟨hPi, hRJ ▸ hR⟩).symm⟩⟩
        · have hspJ := hpow_all J hJN fun R hR ↦ (hF_PJ R hR).resolve_left fun hRP ↦ hPi (hRP ▸ hR)
          let P0 : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩
          let J0 : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩
          have hPJ1 : ClassGroup.mk0 P0 * ClassGroup.mk0 J0 = 1 := by rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(q : 𝓞 (ImagQuadField d)), hPJ.symm⟩
          have hJk1 : (ClassGroup.mk0 J0) ^ k = 1 := by rw [← map_pow, ClassGroup.mk0_eq_one_iff]; exact ⟨αO, hspJ.symm⟩
          have hPk1 : ClassGroup.mk0 (P0 ^ k) = 1 := by
            rw [map_pow]; have hmul : (ClassGroup.mk0 P0) ^ k * (ClassGroup.mk0 J0) ^ k = 1 := by rw [← mul_pow, hPJ1, one_pow]
            rwa [hJk1, mul_one] at hmul
          exact ⟨k, hkM, (ClassGroup.mk0_eq_one_iff (P0 ^ k).2).mp hPk1⟩
  · have hq0 : Ideal.span {(q : 𝓞 (ImagQuadField d))} ≠ ⊥ := fun h0 ↦ (pow_pos hq.pos 2).ne (by have hN := absNorm_span_nat7 hd q; rwa [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hN)
    exact ⟨1, one_dvd M, ⟨(q : 𝓞 (ImagQuadField d)), by rw [pow_one]; exact (ideal_eq_of_le_of_absNorm_eq7 hq0 ((Ideal.span_singleton_le_iff_mem P).mpr hqm) (by rw [absNorm_span_nat7 hd q, hq2])).symm⟩⟩

private lemma mul_sqrt_lt_of_sq7 {c d B : ℕ} (hsq : (c : ℝ) ^ 2 * (d : ℝ) < (B : ℝ) ^ 2 * 3.14 ^ 2) :
    ((c : ℝ) / Real.pi) * Real.sqrt d < (B : ℝ) := by
  have hpi := Real.pi_gt_d2
  have hBp : (0 : ℝ) < (B : ℝ) := by by_contra h0; push Not at h0; rw [le_antisymm h0 (Nat.cast_nonneg B)] at hsq; nlinarith [sq_nonneg (c : ℝ), Nat.cast_nonneg (α := ℝ) d]
  have h1 : (((c : ℝ) / Real.pi) * Real.sqrt d) ^ 2 < (B : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d), div_mul_eq_mul_div, div_lt_iff₀ (pow_pos Real.pi_pos 2)]
    have : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith [sq_nonneg (B : ℝ)]
  nlinarith [show 0 ≤ ((c : ℝ) / Real.pi) * Real.sqrt d by positivity]

private lemma prime_lt_11 {q : ℕ} (hq : q.Prime) (hlt : q < 11) : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  have := hq.two_le; have : q ≠ 4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hq); have : q ≠ 6 := fun h ↦ (by decide : ¬ Nat.Prime 6) (h ▸ hq)
  have : q ≠ 8 := fun h ↦ (by decide : ¬ Nat.Prime 8) (h ▸ hq); have : q ≠ 9 := fun h ↦ (by decide : ¬ Nat.Prime 9) (h ▸ hq)
  have : q ≠ 10 := fun h ↦ (by decide : ¬ Nat.Prime 10) (h ▸ hq); omega

private lemma imagQuad_minkowski_M {M d B : ℕ} {a b : ℤ} (hd : 0 < d)
    (e : letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    (hB : letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; ⌊NumberField.minkowskiNormBound (ImagQuadField d)⌋₊ < B)
    (hcert : ∀ q : ℕ, q.Prime → q < B → PrimCert M q a b) :
    (∀ p : ℕ, p.Prime → p ∣ imagQuadClassNumber d hd → p ∣ M) ∧
    (∀ ℓ : ℕ, Nat.Coprime ℓ M → Nat.Coprime ℓ (imagQuadClassNumber d hd)) := by
  dsimp only [imagQuadClassNumber]; let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  refine (minkowski_coprime_order_criterion (M := M) fun P hP0 hP hPN_le ↦ ?_).2
  obtain ⟨q, hq, hqm, hPN⟩ := prime_ideal_absNorm_is_prime_pow7 hd hP0 hP
  have hqB : q < B := by rcases hPN with h1 | h2; · omega
                         · have := Nat.le_self_pow (by decide : 2 ≠ 0) q; omega
  exact prime_ideal_pow_principal_M hd hq e (hcert q hq hqB) hP0 hP hqm hPN

private lemma cert24_ne3_4 {d B : ℕ} (hd : 0 < d) (hsq : Squarefree d) (hm : d % 4 = 1 ∨ d % 4 = 2)
    (hB : B ≤ 11) (hsqB : (4 : ℝ) ^ 2 * (d : ℝ) < (B : ℝ) ^ 2 * 3.14 ^ 2)
    (h2 : PrimCert 24 2 (-(d : ℤ)) 0) (h3 : PrimCert 24 3 (-(d : ℤ)) 0)
    (h5 : PrimCert 24 5 (-(d : ℤ)) 0) (h7 : PrimCert 24 7 (-(d : ℤ)) 0) :
    ∀ ℓ : ℕ, Nat.Coprime ℓ 30 → Nat.Coprime ℓ (imagQuadClassNumber d hd) := fun ℓ hcop ↦
  (imagQuad_minkowski_M (M := 24) hd (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq hm)
    (by let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
        rw [((imagQuad_discr_and_minkowskiNormBound hd hsq).2.2.1 hm).2]; exact (Nat.floor_lt (by positivity)).mpr (mul_sqrt_lt_of_sq7 hsqB))
    fun q hq hqB ↦ by rcases prime_lt_11 hq (by omega) with rfl | rfl | rfl | rfl; exacts [h2, h3, h5, h7]).2 ℓ
    (((hcop.coprime_dvd_right (by decide : 2 ∣ 30)).pow_right 3).mul_right (hcop.coprime_dvd_right (by decide : 3 ∣ 30)))

private lemma certM_eq3_3 {M d B : ℕ} (hd : 0 < d) (hsq : Squarefree d) (hm : d % 4 = 3)
    (hB : B ≤ 6) (hsqB : (2 : ℝ) ^ 2 * (d : ℝ) < (B : ℝ) ^ 2 * 3.14 ^ 2)
    (h2 : PrimCert M 2 (-(((d + 1) / 4 : ℕ) : ℤ)) 1) (h3 : PrimCert M 3 (-(((d + 1) / 4 : ℕ) : ℤ)) 1)
    (h5 : 5 < B → PrimCert M 5 (-(((d + 1) / 4 : ℕ) : ℤ)) 1) :
    (∀ p : ℕ, p.Prime → p ∣ imagQuadClassNumber d hd → p ∣ M) ∧
    (∀ ℓ : ℕ, Nat.Coprime ℓ M → Nat.Coprime ℓ (imagQuadClassNumber d hd)) :=
  imagQuad_minkowski_M (M := M) hd (imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq hm)
    (by let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
        rw [((imagQuad_discr_and_minkowskiNormBound hd hsq).2.2.2.1 hm).2]; exact (Nat.floor_lt (by positivity)).mpr (mul_sqrt_lt_of_sq7 hsqB))
    fun q hq hqB ↦ by rcases (show q = 2 ∨ q = 3 ∨ q = 5 by have := prime_lt_11 hq (by omega); omega) with rfl | rfl | rfl; exacts [h2, h3, h5 hqB]

private lemma prime_dvd_imagQuadClassNumber_of_norm_two_pow {d ℓ : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    (hm8 : d % 8 = 7) (hd8 : 8 < d) (hℓ : ℓ.Prime) (α : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1)
    (hnorm : QuadraticAlgebra.norm α = ((2 : ℕ) : ℤ) ^ ℓ) (hre2 : (2 : ℤ) ∣ α.re) (him2 : ¬ (2 : ℤ) ∣ α.im) :
    ℓ ∣ imagQuadClassNumber d hd := by
  dsimp only [imagQuadClassNumber]; let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  let e := imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq (by omega : d % 4 = 3)
  have hc0 : ((-(((d + 1) / 4 : ℕ) : ℤ) : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (by omega)))
  let φ : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1 →+* ZMod 2 :=
    { toFun := fun z ↦ (z.re : ZMod 2), map_one' := by simp only [QuadraticAlgebra.re_one, Int.cast_one]
      map_mul' := fun x y ↦ by simp only [QuadraticAlgebra.re_mul, Int.cast_add, Int.cast_mul, hc0, zero_mul, add_zero]
      map_zero' := by simp only [QuadraticAlgebra.re_zero, Int.cast_zero], map_add' := fun x y ↦ by simp only [QuadraticAlgebra.re_add, Int.cast_add] }
  let ψ : 𝓞 (ImagQuadField d) →+* ZMod 2 := φ.comp e.toRingHom
  have hψ_surj : Function.Surjective ψ := fun t ↦ ⟨(t.val : 𝓞 (ImagQuadField d)), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let P : Ideal (𝓞 (ImagQuadField d)) := RingHom.ker ψ
  have hP_max : P.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hψ_surj
  have hPN : Ideal.absNorm P = 2 := by rw [Ideal.absNorm_eq_natCard, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hψ_surj).toEquiv, Nat.card_zmod]
  have hP0 : P ≠ ⊥ := fun h0 ↦ (by decide : 0 ≠ 2) (by rwa [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hPN)
  have h2m : ((2 : ℕ) : 𝓞 (ImagQuadField d)) ∈ P := by change ψ ((2 : ℕ) : _) = 0; rw [map_natCast]; decide
  obtain ⟨J, hPJ, _, hJ0, hJ_pr⟩ := split_conj_ideal7 hd Nat.prime_two h2m hPN
  have hJm : J.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ_pr
  have hPneJ : P ≠ J := fun hEq ↦ by
    have hωP : e.symm ω ∈ P := by change φ (e (e.symm ω)) = 0; rw [e.apply_symm_apply]; simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QuadraticAlgebra.re_omega, Int.cast_zero]
    rcases Ideal.mem_span_singleton.mp (show e.symm ω * e.symm ω ∈ Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField d))} by rw [hPJ, ← hEq]; exact Ideal.mul_mem_mul hωP hωP) with ⟨β, hβ⟩
    have him := congrArg QuadraticAlgebra.im (show (ω : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) * ω = (((2 : ℕ) : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1)) * e β by simpa only [map_mul, e.apply_symm_apply, map_natCast] using congrArg e hβ)
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Nat.cast_ofNat, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at him; omega
  obtain ⟨hα0, hF_PJ, hpow_all⟩ := split_norm_pow_factors7 Nat.prime_two e hP0 hP_max.isPrime hJ0 hJ_pr hPJ hnorm
  have hαP : e.symm α ∈ P := by change φ (e (e.symm α)) = 0; rw [e.apply_symm_apply]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd α.re 2).mpr hre2
  have hsp : Ideal.span {e.symm α} = P ^ ℓ := hpow_all P hPN fun R hR ↦ (hF_PJ R hR).resolve_right fun hRJ ↦ by
    have hle : Ideal.span {e.symm α} ≤ Ideal.span {((2 : ℕ) : 𝓞 (ImagQuadField d))} := by
      rw [hPJ, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr (hP_max.coprime_of_ne hJm hPneJ))]
      exact le_inf ((Ideal.span_singleton_le_iff_mem P).mpr hαP) (hRJ ▸ ((Ideal.mem_normalizedFactors_iff hα0).mp hR).2)
    rcases Ideal.mem_span_singleton.mp (hle (Ideal.subset_span (Set.mem_singleton (e.symm α)))) with ⟨βO, hβO⟩
    have him := congrArg QuadraticAlgebra.im (show α = (((2 : ℕ) : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1)) * e βO by simpa only [e.apply_symm_apply, map_mul, map_natCast] using congrArg e hβO)
    simp only [QuadraticAlgebra.im_mul, Nat.cast_ofNat, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at him; exact him2 ⟨(e βO).im, by linarith⟩
  let P0 : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩
  have hPℓ1 : (ClassGroup.mk0 P0) ^ ℓ = 1 := by rw [← map_pow, ClassGroup.mk0_eq_one_iff]; exact ⟨e.symm α, hsp.symm⟩
  have hPne1 : ClassGroup.mk0 P0 ≠ 1 := fun h1 ↦ by
    rcases (ClassGroup.mk0_eq_one_iff P0.2).mp h1 with ⟨βO, hβO⟩; let β := e βO
    have hβN : (QuadraticAlgebra.norm β).natAbs = 2 := by rw [← hPN, show P = Ideal.span {βO} from hβO, Ideal.absNorm_span_singleton, ← Algebra.norm_eq_of_algEquiv e.toIntAlgEquiv βO, show e.toIntAlgEquiv βO = β from rfl, Algebra.norm_quadraticAlgebra_apply]
    have h4 := QuadraticAlgebra.four_mul_norm_eq β; rw [QuadraticAlgebra.discr_def, QuadraticAlgebra.trace_def] at h4
    have hc4 : (4 : ℤ) * (((d + 1) / 4 : ℕ) : ℤ) = (d : ℤ) + 1 := by omega
    have h4d : (2 * β.re + β.im) ^ 2 + (d : ℤ) * β.im ^ 2 = 4 * QuadraticAlgebra.norm β := by nlinarith
    have hnn : 0 ≤ QuadraticAlgebra.norm β := by nlinarith [sq_nonneg (2 * β.re + β.im), sq_nonneg β.im, show (0 : ℤ) ≤ (d : ℤ) by omega]
    have hnorm2 : QuadraticAlgebra.norm β = 2 := by omega
    rw [hnorm2] at h4d
    by_cases him0 : β.im = 0
    · rw [him0] at h4d; rcases (show β.re ≤ -2 ∨ 2 ≤ β.re ∨ β.re = -1 ∨ β.re = 0 ∨ β.re = 1 by omega) with h | h | h | h | h <;> nlinarith
    · have him1 : 1 ≤ β.im ^ 2 := by rcases lt_or_gt_of_ne him0 with h | h <;> nlinarith
      nlinarith [sq_nonneg (2 * β.re + β.im), show (9 : ℤ) ≤ (d : ℤ) by omega]
  have hord : orderOf (ClassGroup.mk0 P0) = ℓ := ((Nat.dvd_prime hℓ).mp (orderOf_dvd_of_pow_eq_one hPℓ1)).resolve_left fun h1 ↦ hPne1 (orderOf_eq_one_iff.mp h1)
  have := orderOf_dvd_card (x := ClassGroup.mk0 P0); rwa [hord] at this

private lemma exact_prime_classNumber_eq {d p B : ℕ} (hd : 0 < d) (hsq : Squarefree d) (hm : d % 4 = 3)
    (hp : p.Prime) (hp_dvd : p ∣ imagQuadClassNumber d hd) (hall : ∀ r : ℕ, r.Prime → r ∣ imagQuadClassNumber d hd → r ∣ p)
    (hsqB : (2 : ℝ) ^ 2 * (d : ℝ) < (B : ℝ) ^ 2 * 3.14 ^ 2) (hBp : B ^ 2 ≤ p ^ 2) : imagQuadClassNumber d hd = p := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  have hM_lt : NumberField.minkowskiNormBound (ImagQuadField d) < (B : ℝ) := ((imagQuad_discr_and_minkowskiNormBound hd hsq).2.2.2.1 hm).2 ▸ mul_sqrt_lt_of_sq7 hsqB
  have hM_pos : 0 < NumberField.minkowskiNormBound (ImagQuadField d) := lt_trans zero_lt_one (imagQuad_discr_and_minkowskiNormBound hd hsq).2.2.2.2.2
  have hh_lt : imagQuadClassNumber d hd < p ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos hM_pos
    exact_mod_cast (calc (imagQuadClassNumber d hd : ℝ)
      ≤ NumberField.minkowskiNormBound (ImagQuadField d) * (1 + Real.log (NumberField.minkowskiNormBound (ImagQuadField d))) := (imagQuadClassNumber_le_minkowski_log hd hsq).2.2.2
      _ ≤ NumberField.minkowskiNormBound (ImagQuadField d) * NumberField.minkowskiNormBound (ImagQuadField d) := by nlinarith
      _ < ((B ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
      _ ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hBp)
  rcases hp_dvd with ⟨t, ht⟩; have ht0 : 0 < t := by have := imagQuadClassNumber_pos hd; nlinarith
  have ht1 : t = 1 := by
    by_contra hne; obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd hne
    have hpt : p ≤ t := Nat.le_of_dvd ht0 (((Nat.prime_dvd_prime_iff_eq hr hp).mp (hall r hr (ht ▸ dvd_mul_of_dvd_right hrt p))) ▸ hrt)
    nlinarith [sq p]
  rw [ht, ht1, mul_one]

/-! ### Section 2 — Exact `h(-47) = 5`, Exact `h(-71) = 7`, and 13 Witnesses (`47 ≤ d ≤ 70`) -/

private lemma pc_ram {M q : ℕ} {a b : ℤ} (h2 : 2 ∣ M) (h : (q : ℤ) ∣ b ^ 2 + 4 * a) : PrimCert M q a b :=
  Or.inl ⟨h2, by rwa [QuadraticAlgebra.discr_def]⟩
private lemma pc_in {M q : ℕ} {a b : ℤ} (h : ∀ t : ZMod q, t ^ 2 ≠ (a : ZMod q) + (b : ZMod q) * t) : PrimCert M q a b :=
  Or.inr (Or.inl h)
private lemma pc_sp {M q k : ℕ} {a b : ℤ} (α : QuadraticAlgebra ℤ a b) (hk : k ∣ M)
    (hn : α.re * α.re + b * α.re * α.im - a * α.im * α.im = (q : ℤ) ^ k) (hp : ¬ ((q : ℤ) ∣ α.re ∧ (q : ℤ) ∣ α.im)) :
    PrimCert M q a b := Or.inr <| Or.inr ⟨k, α, hk, by rw [QuadraticAlgebra.norm_def]; exact hn, hp⟩

/-- Exact class number **`h(-47) = 5`** (sharp boundary of the `ℓ ≥ 5` descent). -/
theorem imagQuad_classNumber_47_eq_five : imagQuadClassNumber 47 (by decide) = 5 := by
  have hsq : Squarefree 47 := (by norm_num : Nat.Prime 47).squarefree
  exact exact_prime_classNumber_eq (B := 5) (by decide) hsq rfl Nat.prime_five
    (prime_dvd_imagQuadClassNumber_of_norm_two_pow (by decide) hsq rfl (by decide) Nat.prime_five ⟨4, 1⟩
      (by rw [QuadraticAlgebra.norm_def]; norm_num) (by decide) (by decide))
    (certM_eq3_3 (M := 5) (B := 5) (by decide) hsq rfl (by decide) (by norm_num)
      (pc_sp ⟨4, 1⟩ (dvd_refl 5) (by norm_num) (by norm_num))
      (pc_sp ⟨13, 2⟩ (dvd_refl 5) (by norm_num) (by norm_num)) (by omega)).1 (by norm_num) (by decide)

/-- Exact class number **`h(-71) = 7`** (sharp boundary of the `ℓ ≥ 7` descent). -/
theorem imagQuad_classNumber_71_eq_seven : imagQuadClassNumber 71 (by decide) = 7 := by
  have hsq : Squarefree 71 := (by norm_num : Nat.Prime 71).squarefree; have hp7 : Nat.Prime 7 := by norm_num
  exact exact_prime_classNumber_eq (B := 6) (by decide) hsq rfl hp7
    (prime_dvd_imagQuadClassNumber_of_norm_two_pow (by decide) hsq rfl (by decide) hp7 ⟨10, 1⟩
      (by rw [QuadraticAlgebra.norm_def]; norm_num) (by decide) (by decide))
    (certM_eq3_3 (M := 7) (B := 6) (by decide) hsq rfl (by decide) (by norm_num)
      (pc_sp ⟨10, 1⟩ (dvd_refl 7) (by norm_num) (by norm_num))
      (pc_sp ⟨45, 2⟩ (dvd_refl 7) (by norm_num) (by norm_num))
      (fun _ ↦ pc_sp ⟨277, 4⟩ (dvd_refl 7) (by norm_num) (by norm_num))).1 (by norm_num) (by decide)

private lemma imagQuad_classNumber_coprime_seven_squarefree_47_to_70 {d : ℕ}
    (hd : 0 < d) (hsq : Squarefree d) (hd47 : 47 ≤ d) (hd70 : d ≤ 70) :
    ∀ ℓ : ℕ, Nat.Coprime ℓ 30 → Nat.Coprime ℓ (imagQuadClassNumber d hd) := by
  have hcases : d = 47 ∨ d = 51 ∨ d = 53 ∨ d = 55 ∨ d = 57 ∨ d = 58 ∨ d = 59 ∨
      d = 61 ∨ d = 62 ∨ d = 65 ∨ d = 66 ∨ d = 67 ∨ d = 69 ∨ d = 70 := by
    have : ¬ 4 ∣ d := fun h ↦ Nat.prime_two.not_isUnit (hsq 2 (by omega))
    have : ¬ 9 ∣ d := fun h ↦ Nat.prime_three.not_isUnit (hsq 3 (by omega))
    have : ¬ 25 ∣ d := fun h ↦ Nat.prime_five.not_isUnit (hsq 5 (by omega))
    have : ¬ 49 ∣ d := fun h ↦ (by norm_num : Nat.Prime 7).not_isUnit (hsq 7 (by omega)); omega
  have h24 : ∀ ℓ : ℕ, Nat.Coprime ℓ 30 → Nat.Coprime ℓ 24 := fun ℓ h ↦
    ((h.coprime_dvd_right (by decide : 2 ∣ 30)).pow_right 3).mul_right (h.coprime_dvd_right (by decide : 3 ∣ 30))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [imagQuad_classNumber_47_eq_five]; exact fun ℓ h ↦ h.coprime_dvd_right (by decide : 5 ∣ 30)
  · exact fun ℓ h ↦ (certM_eq3_3 (M := 24) (B := 5) hd hsq rfl (by decide) (by norm_num)
      (pc_in (by decide)) (pc_ram (by decide) (by norm_num)) (by omega)).2 ℓ (h24 ℓ h)
  · exact cert24_ne3_4 hd hsq (Or.inl rfl) (B := 10) (by decide) (by norm_num) (pc_ram (by decide) (by norm_num))
      (pc_sp (k := 6) ⟨26, 1⟩ (by decide) (by norm_num) (by norm_num)) (pc_in (by decide)) (pc_in (by decide))
  · exact fun ℓ h ↦ (certM_eq3_3 (M := 24) (B := 5) hd hsq rfl (by decide) (by norm_num)
      (pc_sp (k := 4) ⟨1, 1⟩ (by decide) (by norm_num) (by norm_num)) (pc_in (by decide)) (by omega)).2 ℓ (h24 ℓ h)
  · exact cert24_ne3_4 hd hsq (Or.inl rfl) (B := 10) (by decide) (by norm_num) (pc_ram (by decide) (by norm_num))
      (pc_ram (by decide) (by norm_num)) (pc_in (by decide)) (pc_in (by decide))
  · exact cert24_ne3_4 hd hsq (Or.inr rfl) (B := 10) (by decide) (by norm_num) (pc_ram (by decide) (by norm_num))
      (pc_in (by decide)) (pc_in (by decide)) (pc_in (by decide))
  · exact fun ℓ h ↦ (certM_eq3_3 (M := 24) (B := 5) hd hsq rfl (by decide) (by norm_num)
      (pc_in (by decide)) (pc_sp (k := 3) ⟨3, 1⟩ (by decide) (by norm_num) (by norm_num)) (by omega)).2 ℓ (h24 ℓ h)
  · exact fun ℓ h ↦ imagQuad_classNumber_coprime_six_at_61 ℓ (h.coprime_dvd_right (by decide : 6 ∣ 30))
  · exact cert24_ne3_4 hd hsq (Or.inr rfl) (B := 11) (by decide) (by norm_num) (pc_ram (by decide) (by norm_num))
      (pc_sp (k := 8) ⟨19, 10⟩ (by decide) (by norm_num) (by norm_num)) (pc_in (by decide))
      (pc_sp (k := 4) ⟨13, 6⟩ (by decide) (by norm_num) (by norm_num))
  · exact cert24_ne3_4 hd hsq (Or.inl rfl) (B := 11) (by decide) (by norm_num) (pc_ram (by decide) (by norm_num))
      (pc_sp (k := 4) ⟨4, 1⟩ (by decide) (by norm_num) (by norm_num)) (pc_ram (by decide) (by norm_num)) (pc_in (by decide))
  · exact cert24_ne3_4 hd hsq (Or.inr rfl) (B := 11) (by decide) (by norm_num) (pc_ram (by decide) (by norm_num))
      (pc_ram (by decide) (by norm_num)) (pc_sp (k := 4) ⟨19, 2⟩ (by decide) (by norm_num) (by norm_num))
      (pc_sp (k := 4) ⟨5, 6⟩ (by decide) (by norm_num) (by norm_num))
  · exact fun ℓ h ↦ (certM_eq3_3 (M := 24) (B := 6) hd hsq rfl (by decide) (by norm_num)
      (pc_in (by decide)) (pc_in (by decide)) (fun _ ↦ pc_in (by decide))).2 ℓ (h24 ℓ h)
  · exact cert24_ne3_4 hd hsq (Or.inl rfl) (B := 11) (by decide) (by norm_num) (pc_ram (by decide) (by norm_num))
      (pc_ram (by decide) (by norm_num)) (pc_sp (k := 4) ⟨2, 3⟩ (by decide) (by norm_num) (by norm_num))
      (pc_sp (k := 4) ⟨26, 5⟩ (by decide) (by norm_num) (by norm_num))
  · exact cert24_ne3_4 hd hsq (Or.inr rfl) (B := 11) (by decide) (by norm_num) (pc_ram (by decide) (by norm_num))
      (pc_in (by decide)) (pc_ram (by decide) (by norm_num)) (pc_ram (by decide) (by norm_num))

/-- For EVERY `1 ≤ d ≤ 70` (squarefree or not), `h(-d)` is `5`-smooth:
`Nat.Coprime ℓ 30 → Nat.Coprime ℓ (imagQuadClassNumber d hd)` (in particular `Nat.Coprime 7 h(-d)`). -/
theorem imagQuad_classNumber_coprime_seven_le_70 {d : ℕ} (hd : 0 < d) (hd70 : d ≤ 70) :
    ∀ ℓ : ℕ, Nat.Coprime ℓ 30 → Nat.Coprime ℓ (imagQuadClassNumber d hd) := by
  obtain ⟨d₀, f, hd₀, hf, hmul, hsq₀⟩ := Nat.sq_mul_squarefree_of_pos hd
  have hd_eq : d = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
  have hd₀_le : d₀ ≤ 70 := by have := Nat.one_le_pow 2 f hf; nlinarith
  rw [show imagQuadClassNumber d hd = imagQuadClassNumber d₀ hd₀ by simpa only [← hd_eq] using imagQuadClassNumber_mul_sq hd₀ hf]
  by_cases h46 : d₀ ≤ 46
  · exact fun ℓ h ↦ imagQuad_classNumber_coprime_of_coprime_six_le_46 hd₀ h46 ℓ (h.coprime_dvd_right (by decide : 6 ∣ 30))
  · exact imagQuad_classNumber_coprime_seven_squarefree_47_to_70 hd₀ hsq₀ (by omega) hd₀_le

/-! ### Section 3 — Unconditional `71 ≤ d_A`, `71 ≤ d_q`, and Free `74 ≤ d_q` (`q % 4 = 3`) -/

private lemma ge_71_of_prime_ge_seven_dvd_classNumber {d ℓ : ℕ} (hd : 0 < d) (hℓ : ℓ.Prime)
    (hℓ7 : 7 ≤ ℓ) (hℓ_dvd : ℓ ∣ imagQuadClassNumber d hd) : 71 ≤ d := by
  by_contra hlt
  have hcop30 : Nat.Coprime ℓ 30 :=
    ((hℓ.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega).mul_right
      (hℓ.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)).mul_right
      (hℓ.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  exact hℓ.not_dvd_one ((imagQuad_classNumber_coprime_seven_le_70 hd (by omega) ℓ hcop30).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl ℓ) hℓ_dvd)

/-- **Unconditional Seven-Descent Lower Bounds (`71 ≤ d_A`, `71 ≤ d_q`, and free `74 ≤ d_q` for `q % 4 = 3`)**:
with zero `(q = 3, e = 2)` exclusion since no prime `ℓ ≥ 7` divides `5`, plus explicit
`P.α = 13`, `P.α % 28 = 13`, and `P.m.factorization q = 3` specializations. -/
theorem opn_dA_ge_71_and_dq_ge_71_of_prime_ge_seven_dvd {n : ℕ} (P : OddPerfectParams n) :
    (∀ d_A w : ℕ, 5 ≤ P.α → 0 < d_A → (∃ ℓ : ℕ, ℓ.Prime ∧ 7 ≤ ℓ ∧ ℓ ∣ (P.α + 1) / 2) →
      P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2 → 71 ≤ d_A) ∧
    (∀ d_A w : ℕ, (P.α = 13 ∨ P.α % 28 = 13) → 0 < d_A →
      P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2 → 71 ≤ d_A) ∧
    (∀ q d_q w : ℕ, q ∈ P.m.primeFactors → 0 < d_q →
      (∃ ℓ : ℕ, ℓ.Prime ∧ 7 ≤ ℓ ∧ ℓ ∣ 2 * P.m.factorization q + 1) →
      q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w ^ 2 → 71 ≤ d_q ∧ (q % 4 = 3 → 74 ≤ d_q)) ∧
    (∀ q d_q w : ℕ, q ∈ P.m.primeFactors → P.m.factorization q = 3 → 0 < d_q →
      q ^ 7 - 1 = d_q * w ^ 2 → 71 ≤ d_q ∧ (q % 4 = 3 → 74 ≤ d_q)) := by
  have hdA : ∀ d_A w : ℕ, 5 ≤ P.α → 0 < d_A → (∃ ℓ : ℕ, ℓ.Prime ∧ 7 ≤ ℓ ∧ ℓ ∣ (P.α + 1) / 2) →
      P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2 → 71 ≤ d_A :=
    fun d_A w hα5 hd_A ⟨ℓ, hℓ, hℓ7, hℓk⟩ heq ↦ ge_71_of_prime_ge_seven_dvd_classNumber hd_A hℓ hℓ7
      (dvd_trans hℓk (opn_alpha_ge_five_k_dvd_classNumber_dA P hα5 hd_A heq).1)
  have hdq : ∀ q d_q w : ℕ, q ∈ P.m.primeFactors → 0 < d_q →
      (∃ ℓ : ℕ, ℓ.Prime ∧ 7 ≤ ℓ ∧ ℓ ∣ 2 * P.m.factorization q + 1) →
      q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w ^ 2 → 71 ≤ d_q ∧ (q % 4 = 3 → 74 ≤ d_q) := by
    intro q d_q w hq_mem hd_q ⟨ℓ, hℓ, hℓ7, hℓk⟩ heq
    have hne32 : ¬ (q = 3 ∧ P.m.factorization q = 2) := fun ⟨_, he2⟩ ↦ by rw [he2] at hℓk; have := Nat.le_of_dvd (by decide : 0 < 5) hℓk; omega
    have hkdvd := (opn_non_euler_all_dvd_classNumber_and_bounds P hq_mem hd_q hne32 heq).1
    refine ⟨ge_71_of_prime_ge_seven_dvd_classNumber hd_q hℓ hℓ7 (dvd_trans hℓk hkdvd), fun hq4 ↦ ?_⟩
    obtain ⟨d₀, f, hd₀, hf, hmul, _⟩ := Nat.sq_mul_squarefree_of_pos hd_q
    have hd_eq : d_q = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
    have hd₀_le : d₀ ≤ d_q := by rw [hd_eq]; have := Nat.one_le_pow 2 f hf; nlinarith
    have h71₀ := ge_71_of_prime_ge_seven_dvd_classNumber hd₀ hℓ hℓ7
      ((show imagQuadClassNumber d_q hd_q = imagQuadClassNumber d₀ hd₀ by simpa only [← hd_eq] using imagQuadClassNumber_mul_sq hd₀ hf) ▸ dvd_trans hℓk hkdvd)
    set k := 2 * P.m.factorization q + 1
    have hqk4 : q ^ k % 4 = 3 := by rw [show k = 2 * P.m.factorization q + 1 from rfl, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod q 2, hq4]; norm_num
    have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q (Nat.prime_of_mem_primeFactors hq_mem).pos
    have hdw4 : (d₀ * (f * w) ^ 2) % 4 = 2 := by have : d₀ * (f * w) ^ 2 = q ^ k - 1 := by rw [heq, hd_eq]; ring
                                                 omega
    have hfw_odd : (f * w) % 2 = 1 := by by_contra h; rcases (show 2 ∣ f * w by omega) with ⟨t, ht⟩; have : 4 ∣ d₀ * (f * w) ^ 2 := ⟨d₀ * t ^ 2, by rw [ht]; ring⟩; omega
    have hfw2_4 : (f * w) ^ 2 % 4 = 1 := by rw [show f * w = 2 * ((f * w) / 2) + 1 by omega, show (2 * ((f * w) / 2) + 1) ^ 2 = 4 * (((f * w) / 2) * ((f * w) / 2 + 1)) + 1 by ring]; omega
    have hd₀4 : d₀ % 4 = 2 := by rwa [Nat.mul_mod, hfw2_4, mul_one, Nat.mod_mod] at hdw4
    exact le_trans (by omega : 74 ≤ d₀) hd₀_le
  exact ⟨hdA, fun d_A w hα hd_A heq ↦ hdA d_A w (by omega) hd_A ⟨7, by norm_num, le_rfl, by omega⟩ heq,
    hdq, fun q d_q w hq_mem he3 hd_q heq ↦ hdq q d_q w hq_mem hd_q ⟨7, by norm_num, le_rfl, by omega⟩ (by rw [he3]; exact heq)⟩

/-! ### Section 4 — Fermat / `IsSquare (P.p - 1)` Coupling (`71 ≤ s_A`, Sharp at `α = 13`) -/

/-- **Fermat / `IsSquare (P.p - 1)` Seven-Descent Coupling on `s_A` (sharp at `h(-71) = 7`)**:
explicitly requires `hsq_p : IsSquare (P.p - 1)`; yields `d_A = s_A`, `71 ≤ s_A` whenever a prime
`ℓ ≥ 7` divides `(P.α + 1) / 2` (in particular `P.α % 28 = 13` or `P.α = 13`), plus the `Φ₇`
prime-divisor and mod-4 constraints at `P.α = 13`. -/
theorem opn_isSquare_p_sub_one_sA_ge_71_of_prime_ge_seven_dvd {n s_A x : ℕ} (P : OddPerfectParams n)
    (hsq_p : IsSquare (P.p - 1)) (hα5 : 5 ≤ P.α) (hs_A : 0 < s_A)
    (hsA_eq : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = s_A * x ^ 2) :
    let k := (P.α + 1) / 2
    (∃ w : ℕ, P.p ^ k - 1 = s_A * w ^ 2) ∧
    ((∃ ℓ : ℕ, ℓ.Prime ∧ 7 ≤ ℓ ∧ ℓ ∣ k) → 71 ≤ s_A) ∧
    (P.α % 28 = 13 → 71 ≤ s_A) ∧
    (P.α = 13 → 71 ≤ s_A ∧ s_A % 4 = 3 ∧ ∀ r : ℕ, r.Prime → r ∣ s_A → r = 7 ∨ r % 7 = 1) := by
  dsimp only; set k := (P.α + 1) / 2
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hgeom : P.p ^ k - 1 = (P.p - 1) * σ 1 (P.p ^ (k - 1)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow P.hp_prime, Nat.sub_add_cancel (by omega : 1 ≤ k), mul_comm]
    have hp1 : 1 ≤ P.p := by omega
    have hpk1 := Nat.one_le_pow k P.p (by omega); zify [hp1, hpk1]; exact (geom_sum_mul (P.p : ℤ) k).symm
  rcases hsq_p with ⟨u, hu⟩
  have heq : P.p ^ k - 1 = s_A * (u * x) ^ 2 := by rw [hgeom, hu, hsA_eq]; ring
  have h71 : (∃ ℓ : ℕ, ℓ.Prime ∧ 7 ≤ ℓ ∧ ℓ ∣ k) → 71 ≤ s_A := fun hℓ ↦
    (opn_dA_ge_71_and_dq_ge_71_of_prime_ge_seven_dvd P).1 s_A (u * x) hα5 hs_A hℓ heq
  obtain ⟨_, hs4, hphi, _, _⟩ := sigma_prime_pow_mod4_and_prime_dvd_phi3_phi5 P.hp_prime P.hp4
  refine ⟨⟨u * x, heq⟩, h71, fun hα28 ↦ h71 ⟨7, by norm_num, le_rfl, by omega⟩, fun hα13 ↦ ?_⟩
  have hk7 : k = 7 := by omega
  refine ⟨h71 ⟨7, by norm_num, le_rfl, by omega⟩, by have := hs4 7 s_A x ⟨3, rfl⟩ (hk7 ▸ hsA_eq); omega,
    fun r hr hrd ↦ hphi 7 r (by norm_num) hr (by rw [show (7 : ℕ) - 1 = k - 1 by omega, hsA_eq]; exact dvd_mul_of_dvd_left hrd _)⟩

/-! ### Section 5 — Sharpness (`h(-71) = 7`, `h(-47) = 5`) & Anti-Spoof Filter (`descartesSpoof`) -/

/-- **Sharpness & Anti-Spoof Filter**: certifies exact `h(-71) = 7` (`71 % 4 = 3`, `71 % 7 = 1`,
sharp boundary for `71 ≤ d_A, d_q, s_A`), exact `h(-47) = 5` (`5 ∣ h(-47)` yet `Coprime 7 h(-47)`),
`Coprime 7 h(-70)`, why `(q = 3, e = 2)` needs no exclusion (`3^5 - 1 = 2 * 11^2`, `¬ 7 ∣ 5`),
and `Assumptions.descartesSpoof` (`198585576189`, `¬ Prime 22021`, `Coprime 7 h(-61)`). -/
theorem descartesSpoof_imagQuad_seven_filter :
    (imagQuadClassNumber 71 (by decide) = 7 ∧ 7 ∣ imagQuadClassNumber 71 (by decide) ∧ 71 % 4 = 3 ∧ 71 % 7 = 1) ∧
    (imagQuadClassNumber 47 (by decide) = 5 ∧ 5 ∣ imagQuadClassNumber 47 (by decide) ∧ Nat.Coprime 7 (imagQuadClassNumber 47 (by decide))) ∧
    (Nat.Coprime 7 (imagQuadClassNumber 70 (by decide)) ∧ 3 ^ 5 - 1 = 2 * 11 ^ 2 ∧ ¬ (7 ∣ 5)) ∧
    (Assumptions.IsSpoofPerfect Assumptions.descartesSpoof ∧ (Assumptions.spoofValue Assumptions.descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ Nat.Coprime 7 (imagQuadClassNumber 61 (by decide))) :=
  ⟨⟨imagQuad_classNumber_71_eq_seven, by rw [imagQuad_classNumber_71_eq_seven], by decide, by decide⟩,
    ⟨imagQuad_classNumber_47_eq_five, by rw [imagQuad_classNumber_47_eq_five], by rw [imagQuad_classNumber_47_eq_five]; decide⟩,
    ⟨imagQuad_classNumber_coprime_seven_le_70 (d := 70) (by decide) (by decide) 7 (by decide), by decide, by decide⟩,
    ⟨Assumptions.descartesSpoof_isSpoofPerfect, by unfold Assumptions.descartesSpoof Assumptions.spoofValue; norm_num,
      fun h ↦ by have := h.eq_one_or_self_of_dvd 19 (by norm_num); omega,
      imagQuad_classNumber_coprime_seven_le_70 (d := 61) (by decide) (by decide) 7 (by decide)⟩⟩

end Strategy.Proofs
