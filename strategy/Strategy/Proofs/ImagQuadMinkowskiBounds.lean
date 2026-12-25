module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imaginary-Quadratic Minkowski Bounds, Analytic Growth, and Unconditional `d_A ≥ 23`

Pure-Mathlib (`v4.37.0`) companion to `ImagQuadClassGroupDescent.lean`.

## Main results

1. **`imagQuad_discr_and_minkowskiNormBound`**: for squarefree `d > 0`, `ImagQuadField d` is
   totally complex with `nrComplexPlaces = 1`, `discr = -4d` (when `d % 4 ∈ {1, 2}`) or `-d`
   (when `d % 4 = 3`), and `minkowskiNormBound = (4 / π) √d` or `(2 / π) √d`.
2. **`imagQuad_card_ideals_absNorm_eq_le_divisors`**: zero-ramification-theory bound proving
   that the number of integral ideals of norm `m ≥ 1` in `𝓞 (ImagQuadField d)` is at most
   `m.divisors.card`.
3. **`imagQuadClassNumber_le_minkowski_log`**: Dirichlet-hyperbola + harmonic-log bound
   `h(-d) ≤ B * (1 + log B)` with `B = ⌊M K⌋₊ ≤ (4 / π) √d` (and `≤ (2 / π) √d` for `d % 4 = 3`).
4. **`opn_alpha_ge_five_dA_growth_lower_bound`**: unconditional growth lower bounds on `d_A`
   (and `s_A`) for every OPN with `5 ≤ P.α`:
   - `k / (1 + log k) ≤ (4 / π) √d_A` (and `(2 / π) √d_A` when `d_A % 4 = 3`),
   - `(9 / 16) * (k / (1 + log k)) ^ 2 < d_A`,
   - Pure-`ℕ`: `k ^ 4 < 69 * d_A ^ 3` and `k ^ 4 < 90 * d_A ^ 3`,
   - Coupling with `σ 1 (P.p ^ (k - 1)) = s_A * x ^ 2`: `d_A ≤ (P.p - 1) * s_A`.
5. **`opn_alpha_ge_five_dA_ge_23_unconditional`** &
   **`opn_non_euler_mod4_eq1_dq_ge_23_unconditional`**: Minkowski 2-Group Criterion + universal
   inert/ramified/split-prime tests proving `∃ R, h(-d) = 2 ^ R` for all `1 ≤ d ≤ 22`, hence
   unconditionally **`23 ≤ d_A`** and **`23 ≤ d_q`**, plus sharpness/anti-spoof filter
   (`3^5 - 1 = 2 * 11^2`, `5^3 - 1 = 31 * 2^2`, `13^3 - 1 = 61 * 6^2`).
-/

public section

namespace Strategy.Proofs

open NumberField QuadraticAlgebra Finset
open scoped nonZeroDivisors ArithmeticFunction.sigma Real

/-! ### Section 1 — Discriminant, Total Complexity, and Minkowski Norm Bound -/

private lemma imagQuad_isTotallyComplex {d : ℕ} (hd : 0 < d) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    NumberField.IsTotallyComplex (ImagQuadField d) := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  refine ⟨fun v ↦ ?_⟩
  rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex, NumberField.InfinitePlace.isReal_iff,
    NumberField.ComplexEmbedding.isReal_iff]
  intro hconj
  let φ : ImagQuadField d →+* ℂ := v.embedding
  have hω_sq : (ω : ImagQuadField d) ^ 2 = -((d : ℕ) : ImagQuadField d) := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_natCast]
      ring
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
        QuadraticAlgebra.im_omega, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_natCast]
      ring
  have hφ_sq : (φ ω) ^ 2 = -((d : ℕ) : ℂ) := by
    have h := congrArg φ hω_sq
    simpa only [map_pow, map_neg, map_natCast] using h
  have hφ_real : star (φ ω) = φ ω := by
    have h := RingHom.congr_fun hconj ω
    simpa only [NumberField.ComplexEmbedding.conjugate_coe_eq, RCLike.star_def] using h
  have him0 : (φ ω).im = 0 := by
    have h := congrArg Complex.im hφ_real
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hre_sq : (φ ω).re ^ 2 = -(d : ℝ) := by
    have h := congrArg Complex.re hφ_sq
    simp only [sq, Complex.mul_re, him0, mul_zero, sub_zero, Complex.neg_re,
      Complex.natCast_re] at h
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  nlinarith [sq_nonneg (φ ω).re]

/-- Discriminant, total complexity, `nrComplexPlaces = 1`, and exact Minkowski norm bound
for `ImagQuadField d` (`Squarefree d`, `0 < d`). -/
theorem imagQuad_discr_and_minkowskiNormBound {d : ℕ} (hd : 0 < d) (hsq : Squarefree d) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    NumberField.IsTotallyComplex (ImagQuadField d) ∧
    NumberField.InfinitePlace.nrComplexPlaces (ImagQuadField d) = 1 ∧
    ((d % 4 = 1 ∨ d % 4 = 2) →
      NumberField.discr (ImagQuadField d) = -4 * (d : ℤ) ∧
      NumberField.minkowskiNormBound (ImagQuadField d) = (4 / Real.pi) * Real.sqrt d) ∧
    (d % 4 = 3 →
      NumberField.discr (ImagQuadField d) = -(d : ℤ) ∧
      NumberField.minkowskiNormBound (ImagQuadField d) = (2 / Real.pi) * Real.sqrt d) ∧
    NumberField.minkowskiNormBound (ImagQuadField d) ≤ (4 / Real.pi) * Real.sqrt d ∧
    1 < NumberField.minkowskiNormBound (ImagQuadField d) := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  have htc : NumberField.IsTotallyComplex (ImagQuadField d) := imagQuad_isTotallyComplex hd
  have hrank : Module.finrank ℚ (ImagQuadField d) = 2 :=
    QuadraticAlgebra.finrank_eq_two (-(d : ℚ)) 0
  have hr2 : NumberField.InfinitePlace.nrComplexPlaces (ImagQuadField d) = 1 := by
    have h := htc.finrank
    omega
  have hM_formula : NumberField.minkowskiNormBound (ImagQuadField d) =
      (2 / Real.pi) * Real.sqrt |(NumberField.discr (ImagQuadField d) : ℝ)| := by
    unfold NumberField.minkowskiNormBound
    rw [hr2, hrank]
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac2]
    ring
  have hne3 : (d % 4 = 1 ∨ d % 4 = 2) →
      NumberField.discr (ImagQuadField d) = -4 * (d : ℤ) ∧
      NumberField.minkowskiNormBound (ImagQuadField d) = (4 / Real.pi) * Real.sqrt d := by
    intro hm
    let e := imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq hm
    have hdiscr : NumberField.discr (ImagQuadField d) = -4 * (d : ℤ) := by
      rw [NumberField.QuadraticField.discr_eq_quadraticAlgebra_discr e, QuadraticAlgebra.discr_def]
      ring
    refine ⟨hdiscr, ?_⟩
    rw [hM_formula, hdiscr]
    have habs : |((-4 * (d : ℤ) : ℤ) : ℝ)| = 4 * (d : ℝ) := by
      push_cast
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) d])]
      ring
    rw [habs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have heq3 : d % 4 = 3 →
      NumberField.discr (ImagQuadField d) = -(d : ℤ) ∧
      NumberField.minkowskiNormBound (ImagQuadField d) = (2 / Real.pi) * Real.sqrt d := by
    intro hm
    let e := imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq hm
    have hc4 : (4 : ℤ) * (((d + 1) / 4 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
    have hdiscr : NumberField.discr (ImagQuadField d) = -(d : ℤ) := by
      rw [NumberField.QuadraticField.discr_eq_quadraticAlgebra_discr e, QuadraticAlgebra.discr_def]
      linarith
    refine ⟨hdiscr, ?_⟩
    rw [hM_formula, hdiscr]
    have habs : |((-(d : ℤ) : ℤ) : ℝ)| = (d : ℝ) := by
      push_cast
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [habs]
  have hd_mod4 : (d % 4 = 1 ∨ d % 4 = 2) ∨ d % 4 = 3 := by
    by_contra h
    have h4dvd : 2 * 2 ∣ d := by omega
    exact Nat.prime_two.not_isUnit (hsq 2 h4dvd)
  have hle_4pi : NumberField.minkowskiNormBound (ImagQuadField d) ≤ (4 / Real.pi) * Real.sqrt d := by
    rcases hd_mod4 with hm | hm
    · rw [(hne3 hm).2]
    · rw [(heq3 hm).2]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hsq_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
      have h24 : (2 / Real.pi : ℝ) ≤ 4 / Real.pi := by gcongr; norm_num
      exact mul_le_mul_of_nonneg_right h24 hsq_nn
  have hgt_1 : 1 < NumberField.minkowskiNormBound (ImagQuadField d) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    rcases hd_mod4 with hm | hm
    · rw [(hne3 hm).2]
      have h1 : (1 : ℝ) ≤ Real.sqrt d := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
      have h2 : (1 : ℝ) < 4 / Real.pi := by
        rw [one_lt_div hpi_pos]
        linarith
      nlinarith
    · rw [(heq3 hm).2]
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by
        have : 3 ≤ d := by omega
        exact_mod_cast this
      have hsqrt3 : Real.sqrt 3 ≤ Real.sqrt d := Real.sqrt_le_sqrt hd3
      have hpi_sq : Real.pi < 2 * Real.sqrt 3 := by
        have h1 : Real.pi ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          nlinarith
        nlinarith [Real.sqrt_nonneg 3]
      rw [div_mul_eq_mul_div, one_lt_div hpi_pos]
      nlinarith
  exact ⟨htc, hr2, hne3, heq3, hle_4pi, hgt_1⟩

/-! ### Section 2 — Zero-Ramification Bound on Ideals of Given Norm -/

private lemma imagQuad_absNorm_span_natCast {d : ℕ} (hd : 0 < d) (q : ℕ) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    Ideal.absNorm (Ideal.span {(q : 𝓞 (ImagQuadField d))}) = q ^ 2 := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  rw [Ideal.absNorm_span_singleton]
  have hcast : (q : 𝓞 (ImagQuadField d)) = algebraMap ℤ (𝓞 (ImagQuadField d)) (q : ℤ) := by
    simp only [map_natCast]
  rw [hcast, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank,
    QuadraticAlgebra.finrank_eq_two]
  rw [Int.natAbs_pow, Int.natAbs_natCast]

private lemma prime_mem_of_dvd_absNorm {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP0 : P ≠ ⊥) (hP : P.IsPrime) {q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ Ideal.absNorm P) : (q : 𝓞 K) ∈ P := by
  have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hcard_ne0 : Nat.card (𝓞 K ⧸ P) ≠ 0 := by
    rw [← Ideal.absNorm_eq_natCard]
    exact (Ideal.absNorm_eq_zero_iff (I := P)).not.mpr hP0
  have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero hcard_ne0
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  have hdvd_card : q ∣ Fintype.card (𝓞 K ⧸ P) := by
    rwa [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := 𝓞 K ⧸ P) q hdvd_card
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hx
    exact hq.ne_one hx.symm
  have hqx : (q : 𝓞 K ⧸ P) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx]
    exact addOrderOf_nsmul_eq_zero x
  have hq0 : (q : 𝓞 K ⧸ P) = 0 := (mul_eq_zero.mp hqx).resolve_right hx0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa only [map_natCast] using hq0

private lemma prime_ideal_absNorm_is_prime_pow {d : ℕ} (hd : 0 < d) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    ∀ {P : Ideal (𝓞 (ImagQuadField d))}, P ≠ ⊥ → P.IsPrime →
      ∃ q : ℕ, q.Prime ∧ (q : 𝓞 (ImagQuadField d)) ∈ P ∧
        (Ideal.absNorm P = q ∨ Ideal.absNorm P = q ^ 2) := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  intro P hP0 hP
  have hN_ne0 : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff (I := P)).not.mpr hP0
  have hN_ne1 : Ideal.absNorm P ≠ 1 := (Ideal.absNorm_eq_one_iff (I := P)).not.mpr hP.ne_top
  obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hN_ne1
  have hq_mem : (q : 𝓞 (ImagQuadField d)) ∈ P := prime_mem_of_dvd_absNorm hP0 hP hq hq_dvd
  have hspan_le : Ideal.span {(q : 𝓞 (ImagQuadField d))} ≤ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr hq_mem
  have hN_dvd_q2 : Ideal.absNorm P ∣ q ^ 2 := by
    rw [← imagQuad_absNorm_span_natCast hd q]
    exact Ideal.absNorm_dvd_absNorm_of_le hspan_le
  have hcases : Ideal.absNorm P = 1 ∨ Ideal.absNorm P = q ∨ Ideal.absNorm P = q ^ 2 := by
    rw [Nat.dvd_prime_pow hq] at hN_dvd_q2
    obtain ⟨e, he_le, he_eq⟩ := hN_dvd_q2
    interval_cases e
    · left; simpa using he_eq
    · right; left; simpa using he_eq
    · right; right; exact he_eq
  rcases hcases with h1 | hq1 | hq2
  · exact absurd h1 hN_ne1
  · exact ⟨q, hq, hq_mem, Or.inl hq1⟩
  · exact ⟨q, hq, hq_mem, Or.inr hq2⟩

private lemma multiset_prod_eq_pow_of_all_eq {M : Type*} [CommMonoid M]
    (s : Multiset M) (a : M) (h : ∀ x ∈ s, x = a) : s.prod = a ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx : x = a := h x (Multiset.mem_cons_self x s)
    have hs : ∀ y ∈ s, y = a := fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', hx, ih hs]

private lemma multiset_prod_eq_two_pows {M : Type*} [CommMonoid M] [DecidableEq M]
    (s : Multiset M) (a b : M) (h : ∀ x ∈ s, x = a ∨ x = b) :
    ∃ e₁ e₂ : ℕ, e₁ + e₂ = s.card ∧ s.prod = a ^ e₁ * b ^ e₂ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | cons x s ih =>
    obtain ⟨e₁, e₂, hcard, hprod⟩ := ih (fun y hy ↦ h y (Multiset.mem_cons_of_mem hy))
    rcases h x (Multiset.mem_cons_self x s) with rfl | rfl
    · refine ⟨e₁ + 1, e₂, by rw [Multiset.card_cons]; omega, ?_⟩
      rw [Multiset.prod_cons, hprod, pow_succ', mul_assoc]
    · refine ⟨e₁, e₂ + 1, by rw [Multiset.card_cons]; omega, ?_⟩
      rw [Multiset.prod_cons, hprod, pow_succ', mul_left_comm]

private lemma imagQuad_ideals_absNorm_prime_pow {d q a : ℕ} (hd : 0 < d) (hq : q.Prime) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    ∃ S : Finset (Ideal (𝓞 (ImagQuadField d))),
      (∀ I : Ideal (𝓞 (ImagQuadField d)), Ideal.absNorm I = q ^ a → I ∈ S) ∧
      S.card ≤ a + 1 := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  classical
  set qI : Ideal (𝓞 (ImagQuadField d)) := Ideal.span {(q : 𝓞 (ImagQuadField d))}
  have hqI_ne0 : qI ≠ ⊥ := by
    intro h0
    have hN := imagQuad_absNorm_span_natCast hd q
    change Ideal.absNorm qI = q ^ 2 at hN
    rw [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hN
    exact (pow_pos hq.pos 2).ne hN
  set F : Multiset (Ideal (𝓞 (ImagQuadField d))) :=
    UniqueFactorizationMonoid.normalizedFactors qI
  have hF_prod : F.prod = qI := Ideal.prod_normalizedFactors_eq_self hqI_ne0
  have hF_norm_prod : (F.map Ideal.absNorm).prod = q ^ 2 := by
    have h1 : Ideal.absNorm F.prod = (F.map Ideal.absNorm).prod := map_multiset_prod Ideal.absNorm F
    rw [← h1, hF_prod]
    exact imagQuad_absNorm_span_natCast hd q
  have hF_elem_ge : ∀ P ∈ F, q ≤ Ideal.absNorm P := by
    intro P hP
    have hmem := (Ideal.mem_normalizedFactors_iff hqI_ne0).mp hP
    have hP0 : P ≠ ⊥ := by
      intro hbot
      have h1 : qI ≤ ⊥ := hbot ▸ hmem.2
      exact hqI_ne0 (le_bot_iff.mp h1)
    obtain ⟨r, hr, hr_mem, hr_cases⟩ := prime_ideal_absNorm_is_prime_pow hd hP0 hmem.1
    have hN_dvd : Ideal.absNorm P ∣ q ^ 2 := by
      rw [← imagQuad_absNorm_span_natCast hd q]
      exact Ideal.absNorm_dvd_absNorm_of_le hmem.2
    have hr_dvd : r ∣ q ^ 2 := by
      rcases hr_cases with h1 | h2
      · rwa [← h1]
      · exact dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) (h2 ▸ hN_dvd)
    have hr_eq_q : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hr_dvd)
    rcases hr_cases with h1 | h2
    · omega
    · rw [h2, hr_eq_q]
      nlinarith [hq.two_le]
  have hF_card_le2 : F.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ F.card := by omega
    have hpow_le : q ^ F.card ≤ (F.map Ideal.absNorm).prod := by
      have h1 : ∀ s : Multiset (Ideal (𝓞 (ImagQuadField d))),
          (∀ P ∈ s, q ≤ Ideal.absNorm P) → q ^ s.card ≤ (s.map Ideal.absNorm).prod := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons P s ih =>
          rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
          exact Nat.mul_le_mul (hs P (Multiset.mem_cons_self P s))
            (ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ))
      exact h1 F hF_elem_ge
    rw [hF_norm_prod] at hpow_le
    have hlt : q ^ 2 < q ^ F.card := Nat.pow_lt_pow_right hq.one_lt (by omega)
    omega
  have hprime_in_F : ∀ {I P : Ideal (𝓞 (ImagQuadField d))},
      Ideal.absNorm I = q ^ a → I ≠ ⊥ → P ∈ UniqueFactorizationMonoid.normalizedFactors I →
      P ∈ F := by
    intro I P hIN hI0 hP
    have hmem := (Ideal.mem_normalizedFactors_iff hI0).mp hP
    have hP0 : P ≠ ⊥ := by
      intro hbot
      exact hI0 (le_bot_iff.mp (hbot ▸ hmem.2))
    have hPN_ne1 : Ideal.absNorm P ≠ 1 :=
      (Ideal.absNorm_eq_one_iff (I := P)).not.mpr hmem.1.ne_top
    have hPN_dvd : Ideal.absNorm P ∣ q ^ a := hIN ▸ Ideal.absNorm_dvd_absNorm_of_le hmem.2
    obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd hPN_ne1
    have hr_eq_q : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow (dvd_trans hr_dvd hPN_dvd))
    have hq_mem : (q : 𝓞 (ImagQuadField d)) ∈ P :=
      prime_mem_of_dvd_absNorm hP0 hmem.1 hq (hr_eq_q ▸ hr_dvd)
    exact (Ideal.mem_normalizedFactors_iff hqI_ne0).mpr
      ⟨hmem.1, (Ideal.span_singleton_le_iff_mem P).mpr hq_mem⟩
  -- Branch on `F.toFinset.card ≤ 2`.
  have hFt_le : F.toFinset.card ≤ 2 := le_trans (Multiset.toFinset_card_le F) hF_card_le2
  by_cases h0 : F.toFinset.card = 0
  · refine ⟨{⊤}, ?_, by simp⟩
    intro I hIN
    have hI0 : I ≠ ⊥ := by
      intro hbot
      rw [hbot, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hIN
      exact (pow_pos hq.pos a).ne hIN
    have hNF_empty : UniqueFactorizationMonoid.normalizedFactors I = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro P hP
      have hPF := hprime_in_F hIN hI0 hP
      have hmem : P ∈ F.toFinset := Multiset.mem_toFinset.mpr hPF
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact Finset.notMem_empty P hmem
    have hI_top : I = ⊤ := by
      rw [← Ideal.prod_normalizedFactors_eq_self hI0, hNF_empty, Multiset.prod_zero,
        Ideal.one_eq_top]
    simp [hI_top]
  · by_cases h1 : F.toFinset.card = 1
    · obtain ⟨P, hP_eq⟩ := Finset.card_eq_one.mp h1
      refine ⟨(Finset.range (a + 1)).image (fun b ↦ P ^ b), ?_,
        (Finset.card_image_le).trans (by simp)⟩
      intro I hIN
      have hI0 : I ≠ ⊥ := by
        intro hbot
        rw [hbot, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hIN
        exact (pow_pos hq.pos a).ne hIN
      have hall : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q = P := by
        intro Q hQ
        have hQF := Multiset.mem_toFinset.mpr (hprime_in_F hIN hI0 hQ)
        rw [hP_eq, Finset.mem_singleton] at hQF
        exact hQF
      set b : ℕ := (UniqueFactorizationMonoid.normalizedFactors I).card
      have hI_eq : I = P ^ b := by
        rw [← Ideal.prod_normalizedFactors_eq_self hI0]
        exact multiset_prod_eq_pow_of_all_eq _ P hall
      have hP_ge : q ≤ Ideal.absNorm P :=
        hF_elem_ge P (Multiset.mem_toFinset.mp (hP_eq ▸ Finset.mem_singleton_self P))
      have hb_le : b ≤ a := by
        have hpow : q ^ b ≤ q ^ a := by
          calc q ^ b ≤ (Ideal.absNorm P) ^ b := Nat.pow_le_pow_left hP_ge b
            _ = Ideal.absNorm (P ^ b) := (map_pow Ideal.absNorm P b).symm
            _ = Ideal.absNorm I := by rw [← hI_eq]
            _ = q ^ a := hIN
        exact (Nat.pow_le_pow_iff_right hq.one_lt).mp hpow
      exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), hI_eq.symm⟩
    · have h2 : F.toFinset.card = 2 := by omega
      obtain ⟨P₁, P₂, hne, hP12⟩ := Finset.card_eq_two.mp h2
      have hP₁_F : P₁ ∈ F := Multiset.mem_toFinset.mp (hP12 ▸ Finset.mem_insert_self P₁ {P₂})
      have hP₂_F : P₂ ∈ F := Multiset.mem_toFinset.mp
        (hP12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self P₂))
      have hF_eq : F = {P₁, P₂} := by
        have hcard2 : F.card = 2 := le_antisymm hF_card_le2
          (h2 ▸ Multiset.toFinset_card_le F)
        have hnodup : F.Nodup := by
          rw [← Multiset.toFinset_card_eq_card_iff_nodup, h2, hcard2]
        have hsub : F = F.toFinset.val := (Multiset.toFinset_val F).symm ▸ (Multiset.dedup_eq_self.mpr hnodup).symm
        rw [hsub, hP12]
        simp [Finset.insert_val_of_notMem (show P₁ ∉ ({P₂} : Finset _) by simpa using hne)]
      have hN12 : Ideal.absNorm P₁ * Ideal.absNorm P₂ = q ^ 2 := by
        have h := hF_norm_prod
        rw [hF_eq] at h
        simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.prod_cons, Multiset.prod_singleton] using h
      have hN1_eq : Ideal.absNorm P₁ = q := by
        have h1ge := hF_elem_ge P₁ hP₁_F
        have h2ge := hF_elem_ge P₂ hP₂_F
        nlinarith [hq.two_le]
      have hN2_eq : Ideal.absNorm P₂ = q := by
        have h1ge := hF_elem_ge P₁ hP₁_F
        have h2ge := hF_elem_ge P₂ hP₂_F
        nlinarith [hq.two_le]
      refine ⟨(Finset.range (a + 1)).image (fun b ↦ P₁ ^ b * P₂ ^ (a - b)), ?_,
        (Finset.card_image_le).trans (by simp)⟩
      intro I hIN
      have hI0 : I ≠ ⊥ := by
        intro hbot
        rw [hbot, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hIN
        exact (pow_pos hq.pos a).ne hIN
      have hall : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q = P₁ ∨ Q = P₂ := by
        intro Q hQ
        have hQF := Multiset.mem_toFinset.mpr (hprime_in_F hIN hI0 hQ)
        rw [hP12, Finset.mem_insert, Finset.mem_singleton] at hQF
        exact hQF
      obtain ⟨e₁, e₂, _, hprod⟩ :=
        multiset_prod_eq_two_pows (UniqueFactorizationMonoid.normalizedFactors I) P₁ P₂ hall
      have hI_eq : I = P₁ ^ e₁ * P₂ ^ e₂ := by
        rw [← Ideal.prod_normalizedFactors_eq_self hI0, hprod]
      have hsum_e : e₁ + e₂ = a := by
        have hN : q ^ (e₁ + e₂) = q ^ a := by
          calc q ^ (e₁ + e₂)
              = q ^ e₁ * q ^ e₂ := pow_add q e₁ e₂
            _ = Ideal.absNorm P₁ ^ e₁ * Ideal.absNorm P₂ ^ e₂ := by rw [hN1_eq, hN2_eq]
            _ = Ideal.absNorm (P₁ ^ e₁ * P₂ ^ e₂) := by rw [map_mul, map_pow, map_pow]
            _ = q ^ a := by rw [← hI_eq, hIN]
        exact Nat.pow_right_injective hq.two_le hN
      have he₂_eq : e₂ = a - e₁ := by omega
      refine Finset.mem_image.mpr ⟨e₁, Finset.mem_range.mpr (by omega), ?_⟩
      rw [← he₂_eq, ← hI_eq]

private lemma multiset_prod_coprime {s : Multiset ℕ} {m : ℕ}
    (h : ∀ n ∈ s, Nat.Coprime n m) : Nat.Coprime s.prod m := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    rw [Multiset.prod_cons]
    exact Nat.Coprime.mul_left (h n (Multiset.mem_cons_self n s))
      (ih fun k hk ↦ h k (Multiset.mem_cons_of_mem hk))

/-- **Zero-ramification-theory ideal count bound**: for every `d > 0` and `m ≥ 1`, there exists
a `Finset` containing every integral ideal of `𝓞 (ImagQuadField d)` of norm `m`, with
cardinality at most `m.divisors.card`. -/
theorem imagQuad_exists_finset_ideals_absNorm_eq_le_divisors {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    ∃ S : Finset (Ideal (𝓞 (ImagQuadField d))),
      (∀ I : Ideal (𝓞 (ImagQuadField d)), Ideal.absNorm I = m → I ∈ S) ∧
      S.card ≤ m.divisors.card := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨{⊤}, ?_, by simp⟩
      intro I hI
      rw [Finset.mem_singleton]
      exact (Ideal.absNorm_eq_one_iff (I := I)).mp hI
    · set q : ℕ := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm1
      set a : ℕ := m.factorization q
      have ha_pos : 0 < a := hq.factorization_pos_of_dvd hm.ne' (Nat.minFac_dvd m)
      have hqa_dvd : q ^ a ∣ m := Nat.ordProj_dvd m q
      set m₂ : ℕ := m / q ^ a
      have hm_eq : m = q ^ a * m₂ := (Nat.mul_div_cancel' hqa_dvd).symm
      have hm₂_pos : 0 < m₂ := by
        have hqa_pos : 0 < q ^ a := pow_pos hq.pos a
        exact Nat.div_pos (Nat.le_of_dvd hm hqa_dvd) hqa_pos
      have hm₂_lt : m₂ < m := by
        have hqa_gt1 : 1 < q ^ a := one_lt_pow₀ hq.one_lt ha_pos.ne'
        calc m₂ = 1 * m₂ := (one_mul m₂).symm
          _ < q ^ a * m₂ := Nat.mul_lt_mul_of_pos_right hqa_gt1 hm₂_pos
          _ = m := hm_eq.symm
      have hq_not_dvd_m₂ : ¬ q ∣ m₂ := by
        intro hq2
        have hqa1 : q ^ (a + 1) ∣ m := by
          rcases hq2 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [hm_eq, ht, pow_succ]
          ring
        have hle := (hq.pow_dvd_iff_le_factorization hm.ne').mp hqa1
        omega
      have hcop : Nat.Coprime (q ^ a) m₂ :=
        (hq.coprime_iff_not_dvd.mpr hq_not_dvd_m₂).pow_left a
      obtain ⟨S₁, hS₁_mem, hS₁_card⟩ := imagQuad_ideals_absNorm_prime_pow hd hq (a := a)
      obtain ⟨S₂, hS₂_mem, hS₂_card⟩ := ih m₂ hm₂_lt hm₂_pos
      refine ⟨(S₁ ×ˢ S₂).image (fun p ↦ p.1 * p.2), ?_, ?_⟩
      · intro I hIN
        have hI0 : I ≠ ⊥ := by
          intro hbot
          rw [hbot, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hIN
          omega
        set F := UniqueFactorizationMonoid.normalizedFactors I
        set F₁ := F.filter (fun P ↦ q ∣ Ideal.absNorm P)
        set F₂ := F.filter (fun P ↦ ¬ q ∣ Ideal.absNorm P)
        set I₁ : Ideal (𝓞 (ImagQuadField d)) := F₁.prod
        set I₂ : Ideal (𝓞 (ImagQuadField d)) := F₂.prod
        have hI_split : I₁ * I₂ = I := by
          rw [← Ideal.prod_normalizedFactors_eq_self hI0]
          dsimp only [I₁, I₂, F₁, F₂]
          rw [← Multiset.prod_add, Multiset.filter_add_not]
        have hN_split : Ideal.absNorm I₁ * Ideal.absNorm I₂ = q ^ a * m₂ := by
          rw [← map_mul, hI_split, hIN, hm_eq]
        have hN1_cop_m₂ : Nat.Coprime (Ideal.absNorm I₁) m₂ := by
          have h1 : Ideal.absNorm I₁ = (F₁.map Ideal.absNorm).prod := map_multiset_prod Ideal.absNorm F₁
          rw [h1]
          have hall_cop : ∀ n ∈ F₁.map Ideal.absNorm, Nat.Coprime n m₂ := by
            intro n hn
            rcases Multiset.mem_map.mp hn with ⟨P, hP, rfl⟩
            have hPF : P ∈ F := (Multiset.mem_filter.mp hP).1
            have hq_P : q ∣ Ideal.absNorm P := (Multiset.mem_filter.mp hP).2
            have hmem := (Ideal.mem_normalizedFactors_iff hI0).mp hPF
            have hP0 : P ≠ ⊥ := fun hbot ↦ hI0 (le_bot_iff.mp (hbot ▸ hmem.2))
            obtain ⟨r, hr, _, hr_cases⟩ := prime_ideal_absNorm_is_prime_pow hd hP0 hmem.1
            have hr_eq_q : r = q := by
              rcases hr_cases with h | h
              · exact (Nat.prime_dvd_prime_iff_eq hq hr).mp (h ▸ hq_P) |>.symm
              · exact (Nat.prime_dvd_prime_iff_eq hq hr).mp
                  (hq.dvd_of_dvd_pow (h ▸ hq_P)) |>.symm
            rcases hr_cases with h | h
            · rw [h, hr_eq_q]
              exact hq.coprime_iff_not_dvd.mpr hq_not_dvd_m₂
            · rw [h, hr_eq_q]
              exact (hq.coprime_iff_not_dvd.mpr hq_not_dvd_m₂).pow_left 2
          exact multiset_prod_coprime hall_cop
        have hN2_cop_qa : Nat.Coprime (Ideal.absNorm I₂) (q ^ a) := by
          have h1 : Ideal.absNorm I₂ = (F₂.map Ideal.absNorm).prod := map_multiset_prod Ideal.absNorm F₂
          rw [h1]
          have hall_cop : ∀ n ∈ F₂.map Ideal.absNorm, Nat.Coprime n (q ^ a) := by
            intro n hn
            rcases Multiset.mem_map.mp hn with ⟨P, hP, rfl⟩
            have hnotq : ¬ q ∣ Ideal.absNorm P := (Multiset.mem_filter.mp hP).2
            exact (hq.coprime_iff_not_dvd.mpr hnotq).symm.pow_right a
          exact multiset_prod_coprime hall_cop
        have hN1_dvd : Ideal.absNorm I₁ ∣ q ^ a :=
          hN1_cop_m₂.dvd_of_dvd_mul_right ⟨Ideal.absNorm I₂, hN_split.symm⟩
        have hN2_dvd : Ideal.absNorm I₂ ∣ m₂ :=
          hN2_cop_qa.dvd_of_dvd_mul_left ⟨Ideal.absNorm I₁, by linarith [hN_split]⟩
        have hN1_eq : Ideal.absNorm I₁ = q ^ a := by
          have h1 := Nat.le_of_dvd (pow_pos hq.pos a) hN1_dvd
          have h2 := Nat.le_of_dvd hm₂_pos hN2_dvd
          nlinarith [pow_pos hq.pos a, hm₂_pos]
        have hN2_eq : Ideal.absNorm I₂ = m₂ := by
          have h1 := Nat.le_of_dvd (pow_pos hq.pos a) hN1_dvd
          have h2 := Nat.le_of_dvd hm₂_pos hN2_dvd
          nlinarith [pow_pos hq.pos a, hm₂_pos]
        exact Finset.mem_image.mpr
          ⟨(I₁, I₂), Finset.mem_product.mpr ⟨hS₁_mem I₁ hN1_eq, hS₂_mem I₂ hN2_eq⟩, hI_split⟩
      · have hcard_qa : (q ^ a).divisors.card = a + 1 := by
          rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]
        calc ((S₁ ×ˢ S₂).image (fun p ↦ p.1 * p.2)).card
            ≤ (S₁ ×ˢ S₂).card := Finset.card_image_le
          _ = S₁.card * S₂.card := Finset.card_product S₁ S₂
          _ ≤ (a + 1) * m₂.divisors.card := Nat.mul_le_mul hS₁_card hS₂_card
          _ = (q ^ a).divisors.card * m₂.divisors.card := by rw [hcard_qa]
          _ = (q ^ a * m₂).divisors.card := (hcop.card_divisors_mul).symm
          _ = m.divisors.card := by rw [← hm_eq]

/-- Cardinality form of `imagQuad_exists_finset_ideals_absNorm_eq_le_divisors`. -/
theorem imagQuad_card_ideals_absNorm_eq_le_divisors {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    Nat.card {I : Ideal (𝓞 (ImagQuadField d)) // Ideal.absNorm I = m} ≤ m.divisors.card := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  obtain ⟨S, hS_mem, hS_card⟩ := imagQuad_exists_finset_ideals_absNorm_eq_le_divisors hd hm
  let f : {I : Ideal (𝓞 (ImagQuadField d)) // Ideal.absNorm I = m} → S :=
    fun I ↦ ⟨I.1, hS_mem I.1 I.2⟩
  have hf_inj : Function.Injective f := fun I₁ I₂ h ↦
    Subtype.ext (congrArg (fun x : S ↦ (x : Ideal (𝓞 (ImagQuadField d)))) h)
  have hle := Nat.card_le_card_of_injective f hf_inj
  have hcardS : Nat.card ↥S = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcardS] at hle
  exact hle.trans hS_card

/-! ### Section 3 — Dirichlet-Hyperbola + Harmonic-Log Class Number Upper Bound -/

private lemma sum_divisors_card_Icc (B : ℕ) :
    ∑ m ∈ Finset.Icc 1 B, m.divisors.card = ∑ j ∈ Finset.Icc 1 B, B / j := by
  have h1 : ∀ m ∈ Finset.Icc 1 B,
      m.divisors.card = ((Finset.Icc 1 B).filter (fun j ↦ j ∣ m)).card := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmB : m ≤ B := (Finset.mem_Icc.mp hm).2
    congr 1
    ext j
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans hmB⟩,
        hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  have h2 : ∀ j ∈ Finset.Icc 1 B,
      ((Finset.Icc 1 B).filter (fun m ↦ j ∣ m)).card = B / j := by
    intro j hj
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hbij : (Finset.Icc 1 B).filter (fun m ↦ j ∣ m) =
        (Finset.Icc 1 (B / j)).image (fun q ↦ j * q) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmB⟩, ⟨q, rfl⟩⟩
        have hq1 : 1 ≤ q := by
          by_contra h0
          have : q = 0 := by omega
          subst this
          omega
        have hqB : q ≤ B / j := (Nat.le_div_iff_mul_le hj_pos).mpr (by rw [mul_comm]; exact hmB)
        exact ⟨q, ⟨hq1, hqB⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hqB⟩, rfl⟩
        refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right j q⟩
        have := (Nat.le_div_iff_mul_le hj_pos).mp hqB
        linarith
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hj_pos.ne')]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  exact h2 j hj

private lemma harmonic_sum_le_one_add_log (B : ℕ) (hB : 1 ≤ B) :
    ∑ j ∈ Finset.Icc 1 B, (1 / (j : ℝ)) ≤ 1 + Real.log (B : ℝ) := by
  induction B with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
        Real.log_one, add_zero, le_rfl]
    · have hn1 : 1 ≤ n := by omega
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hprev := ih hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_step : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hle := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hle
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

/-- **Minkowski-log class number upper bound**: for squarefree `d > 0`, letting
`B = ⌊M (ImagQuadField d)⌋₊`:
- `h(-d) ≤ B * (1 + log B)`,
- `B ≤ (4 / π) √d` (and `≤ (2 / π) √d` when `d % 4 = 3`),
- `h(-d) ≤ M * (1 + log M)`. -/
theorem imagQuadClassNumber_le_minkowski_log {d : ℕ} (hd : 0 < d) (hsq : Squarefree d) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    let M : ℝ := NumberField.minkowskiNormBound (ImagQuadField d)
    let B : ℕ := ⌊M⌋₊
    (imagQuadClassNumber d hd : ℝ) ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) ∧
    (B : ℝ) ≤ (4 / Real.pi) * Real.sqrt d ∧
    (d % 4 = 3 → (B : ℝ) ≤ (2 / Real.pi) * Real.sqrt d) ∧
    (imagQuadClassNumber d hd : ℝ) ≤ M * (1 + Real.log M) := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  dsimp only
  set M : ℝ := NumberField.minkowskiNormBound (ImagQuadField d)
  set B : ℕ := ⌊M⌋₊
  obtain ⟨_, _, _, heq3, hM_le4, hM_gt1⟩ := imagQuad_discr_and_minkowskiNormBound hd hsq
  have hM_nn : 0 ≤ M := le_of_lt (lt_trans zero_lt_one hM_gt1)
  have hB_ge1 : 1 ≤ B := Nat.le_floor (by simpa using le_of_lt hM_gt1)
  have hB_le_M : (B : ℝ) ≤ M := Nat.floor_le hM_nn
  -- Step 1: `h(-d) ≤ ∑ m ∈ Icc 1 B, m.divisors.card`.
  have hh_le_sum : imagQuadClassNumber d hd ≤ ∑ m ∈ Finset.Icc 1 B, m.divisors.card := by
    classical
    choose S hS_mem hS_card using fun m (hm : 0 < m) ↦
      imagQuad_exists_finset_ideals_absNorm_eq_le_divisors hd hm
    let S' : ℕ → Finset (Ideal (𝓞 (ImagQuadField d))) :=
      fun m ↦ if hm : 0 < m then S m hm else ∅
    let T : Finset (Ideal (𝓞 (ImagQuadField d))) := (Finset.Icc 1 B).biUnion S'
    have hsurj : ∀ C : ClassGroup (𝓞 (ImagQuadField d)),
        ∃ I : T, ∃ hI0 : (I : Ideal (𝓞 (ImagQuadField d))) ≠ ⊥,
          ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩ = C := by
      intro C
      obtain ⟨I, hIC, hIN⟩ := NumberField.exists_ideal_in_class_of_norm_le C
      have hI0 : (I : Ideal (𝓞 (ImagQuadField d))) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
      have hm_pos : 0 < Ideal.absNorm (I : Ideal (𝓞 (ImagQuadField d))) :=
        Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
      have hm_leB : Ideal.absNorm (I : Ideal (𝓞 (ImagQuadField d))) ≤ B := Nat.le_floor hIN
      have hI_in_T : (I : Ideal (𝓞 (ImagQuadField d))) ∈ T := by
        refine Finset.mem_biUnion.mpr ⟨Ideal.absNorm (I : Ideal (𝓞 (ImagQuadField d))),
          Finset.mem_Icc.mpr ⟨hm_pos, hm_leB⟩, ?_⟩
        dsimp only [S']
        rw [dite_eq_left hm_pos]
        exact hS_mem _ hm_pos (I : Ideal (𝓞 (ImagQuadField d))) rfl
      refine ⟨⟨(I : Ideal (𝓞 (ImagQuadField d))), hI_in_T⟩, hI0, ?_⟩
      exact hIC
    choose g hg0 hgeq using hsurj
    have hg_inj : Function.Injective g := by
      intro C₁ C₂ h
      rw [← hgeq C₁, ← hgeq C₂]
      congr 1
      exact Subtype.ext (congrArg (fun x : T ↦ x.1) h)
    have hcard_le : Fintype.card (ClassGroup (𝓞 (ImagQuadField d))) ≤ T.card := by
      have h1 := Fintype.card_le_of_injective g hg_inj
      simpa only [Fintype.card_coe] using h1
    have hT_le : T.card ≤ ∑ m ∈ Finset.Icc 1 B, m.divisors.card := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      dsimp only [S']
      rw [dite_eq_left hm_pos]
      exact hS_card m hm_pos
    exact hcard_le.trans hT_le
  -- Step 2: Convert `∑ m ∈ Icc 1 B, m.divisors.card` into `B * (1 + log B)`.
  have hmain_B : (imagQuadClassNumber d hd : ℝ) ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) := by
    have h1 : (imagQuadClassNumber d hd : ℝ) ≤
        ((∑ m ∈ Finset.Icc 1 B, m.divisors.card : ℕ) : ℝ) := by exact_mod_cast hh_le_sum
    rw [sum_divisors_card_Icc, Nat.cast_sum] at h1
    have h2 : ∑ j ∈ Finset.Icc 1 B, ((B / j : ℕ) : ℝ) ≤
        (B : ℝ) * ∑ j ∈ Finset.Icc 1 B, (1 / (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
      rw [mul_one_div, le_div_iff₀ hj_pos]
      have hmul : B / j * j ≤ B := Nat.div_mul_le_self B j
      exact_mod_cast hmul
    have h3 := harmonic_sum_le_one_add_log B hB_ge1
    calc (imagQuadClassNumber d hd : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 B, ((B / j : ℕ) : ℝ) := h1
      _ ≤ (B : ℝ) * ∑ j ∈ Finset.Icc 1 B, (1 / (j : ℝ)) := h2
      _ ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg B)
  have hmain_M : (imagQuadClassNumber d hd : ℝ) ≤ M * (1 + Real.log M) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log (B : ℝ) ≤ Real.log M := Real.log_le_log hB_pos hB_le_M
    have h1log_nn : 0 ≤ 1 + Real.log (B : ℝ) := by
      have : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB_ge1)
      linarith
    have h1logM_nn : 0 ≤ 1 + Real.log M := by linarith
    calc (imagQuadClassNumber d hd : ℝ)
        ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) := hmain_B
      _ ≤ M * (1 + Real.log M) := mul_le_mul hB_le_M (by linarith) h1log_nn hM_nn
  refine ⟨hmain_B, hB_le_M.trans hM_le4, ?_, hmain_M⟩
  intro hd3
  rw [← (heq3 hd3).2]
  exact hB_le_M

/-! ### Section 4 — Unconditional Growth Lower Bounds on `d_A` and `s_A` (`α ≥ 5`) -/

private lemma squarefree_dvd_of_mul_sq_eq {a b w x : ℕ}
    (ha_sq : Squarefree a) (hb_pos : 0 < b) (hw_pos : 0 < w) (hx_pos : 0 < x)
    (heq : a * w ^ 2 = b * x ^ 2) : a ∣ b := by
  have ha_pos : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    subst this
    have : b * x ^ 2 = 0 := by simpa using heq.symm
    have hpos := Nat.mul_pos hb_pos (pow_pos hx_pos 2)
    omega
  rw [← Nat.factorization_le_iff_dvd ha_pos.ne' hb_pos.ne']
  intro q
  by_cases hq : q.Prime
  · have hfac := congrArg (fun n : ℕ ↦ n.factorization q) heq
    rw [Nat.factorization_mul ha_pos.ne' (pow_pos hw_pos 2).ne',
      Nat.factorization_mul hb_pos.ne' (pow_pos hx_pos 2).ne',
      Nat.factorization_pow, Nat.factorization_pow] at hfac
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
    have ha_le1 : a.factorization q ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ a.factorization q := by omega
      have hq2 : q ^ 2 ∣ a := (hq.pow_dvd_iff_le_factorization ha_pos.ne').mpr h2
      rw [sq] at hq2
      exact hq.not_isUnit (ha_sq q hq2)
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime a hq]
    exact Nat.zero_le _

/-- **Headline OPN Growth Theorem (`α ≥ 5`)**: for EVERY OPN `n` with `P : OddPerfectParams n`,
`5 ≤ P.α`, `k := (P.α + 1) / 2`, and `P.p ^ k - 1 = d_A * w ^ 2` (`0 < d_A`):
1. `k / (1 + log k) ≤ (4 / π) * √d_A`,
2. `d_A % 4 = 3 → k / (1 + log k) ≤ (2 / π) * √d_A`,
3. `(9 / 16) * (k / (1 + log k)) ^ 2 < d_A`,
4. Pure-`ℕ`: `k ^ 4 < 90 * d_A ^ 3` and `k ^ 4 < 69 * d_A ^ 3`,
5. Coupling with `s_A`: `P.p ^ k - 1 = (P.p - 1) * σ 1 (P.p ^ (k - 1))`, and if `Squarefree d_A`
   and `σ 1 (P.p ^ (k - 1)) = s_A * x ^ 2`, then `d_A ∣ (P.p - 1) * s_A`, `d_A ≤ (P.p - 1) * s_A`,
   and `(9 / 16) * (k / (1 + log k)) ^ 2 < (P.p - 1) * s_A`. -/
theorem opn_alpha_ge_five_dA_growth_lower_bound {n d_A w : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hd_A : 0 < d_A)
    (heq : P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2) :
    let k := (P.α + 1) / 2
    ((k : ℝ) / (1 + Real.log (k : ℝ)) ≤ (4 / Real.pi) * Real.sqrt d_A) ∧
    (d_A % 4 = 3 → (k : ℝ) / (1 + Real.log (k : ℝ)) ≤ (2 / Real.pi) * Real.sqrt d_A) ∧
    ((9 / 16 : ℝ) * ((k : ℝ) / (1 + Real.log (k : ℝ))) ^ 2 < (d_A : ℝ)) ∧
    k ^ 4 < 90 * d_A ^ 3 ∧
    k ^ 4 < 69 * d_A ^ 3 ∧
    P.p ^ k - 1 = (P.p - 1) * σ 1 (P.p ^ (k - 1)) ∧
    (∀ s_A x : ℕ, Squarefree d_A → σ 1 (P.p ^ (k - 1)) = s_A * x ^ 2 →
      d_A ∣ (P.p - 1) * s_A ∧ d_A ≤ (P.p - 1) * s_A ∧
      (9 / 16 : ℝ) * ((k : ℝ) / (1 + Real.log (k : ℝ))) ^ 2 < (((P.p - 1) * s_A : ℕ) : ℝ)) := by
  dsimp only
  set k : ℕ := (P.α + 1) / 2
  have hk3 : 3 ≤ k := by omega
  have hp5 : 5 ≤ P.p := by
    have := P.hp_prime.two_le
    have := P.hp4
    omega
  have hk_le_h : k ≤ imagQuadClassNumber d_A hd_A :=
    (opn_alpha_ge_five_k_dvd_classNumber_dA P hα5 hd_A heq).2.1
  -- Reduce `d_A` to its squarefree core `d₀`.
  obtain ⟨d₀, f, hd₀, hf, hmul, hsq₀⟩ := Nat.sq_mul_squarefree_of_pos hd_A
  have hd_eq : d_A = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
  have hd₀_le : d₀ ≤ d_A := by
    rw [hd_eq]
    have hf1 : 1 ≤ f ^ 2 := Nat.one_le_pow 2 f hf
    nlinarith
  have hh_eq : imagQuadClassNumber d_A hd_A = imagQuadClassNumber d₀ hd₀ := by
    have h1 := imagQuadClassNumber_mul_sq hd₀ hf
    simpa only [← hd_eq] using h1
  let : Fact (¬ IsSquare (-(d₀ : ℚ))) := ⟨not_isSquare_neg_natCast hd₀⟩
  set M : ℝ := NumberField.minkowskiNormBound (ImagQuadField d₀)
  obtain ⟨_, _, _, heq3₀, hM_le4₀, hM_gt1⟩ := imagQuad_discr_and_minkowskiNormBound hd₀ hsq₀
  obtain ⟨_, _, _, hh_le_M⟩ := imagQuadClassNumber_le_minkowski_log hd₀ hsq₀
  have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt1
  have hk_le_Mlog : (k : ℝ) ≤ M * (1 + Real.log M) := by
    have hk_le_h0 : (k : ℝ) ≤ (imagQuadClassNumber d₀ hd₀ : ℝ) := by
      rw [← hh_eq]
      exact_mod_cast hk_le_h
    exact hk_le_h0.trans hh_le_M
  have hlogk_pos : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have h1logk_pos : 0 < 1 + Real.log (k : ℝ) := by linarith
  have hk_div_le_M : (k : ℝ) / (1 + Real.log (k : ℝ)) ≤ M := by
    by_cases hkM : (k : ℝ) ≤ M
    · rw [div_le_iff₀ h1logk_pos]
      nlinarith
    · push Not at hkM
      have hlog_lt : Real.log M ≤ Real.log (k : ℝ) := Real.log_le_log hM_pos (le_of_lt hkM)
      rw [div_le_iff₀ h1logk_pos]
      calc (k : ℝ) ≤ M * (1 + Real.log M) := hk_le_Mlog
        _ ≤ M * (1 + Real.log (k : ℝ)) := by nlinarith
  have hsqrt_le : Real.sqrt d₀ ≤ Real.sqrt d_A := Real.sqrt_le_sqrt (by exact_mod_cast hd₀_le)
  have hM_le4 : M ≤ (4 / Real.pi) * Real.sqrt d_A :=
    hM_le4₀.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
  have hbound1 : (k : ℝ) / (1 + Real.log (k : ℝ)) ≤ (4 / Real.pi) * Real.sqrt d_A :=
    hk_div_le_M.trans hM_le4
  have hbound2 : d_A % 4 = 3 →
      (k : ℝ) / (1 + Real.log (k : ℝ)) ≤ (2 / Real.pi) * Real.sqrt d_A := by
    intro hd3
    have hd₀3 : d₀ % 4 = 3 := by
      have hf_odd : f % 2 = 1 := by
        by_contra hfev
        have h2f : 2 ∣ f := by omega
        have h4d : 4 ∣ d_A := by
          rw [hd_eq]
          rcases h2f with ⟨t, rfl⟩
          exact ⟨d₀ * t ^ 2, by ring⟩
        omega
      have hf2_mod4 : f ^ 2 % 4 = 1 := by
        have : f = 2 * (f / 2) + 1 := by omega
        rw [this]
        have : (2 * (f / 2) + 1) ^ 2 = 4 * ((f / 2) * (f / 2 + 1)) + 1 := by ring
        omega
      have hmul_mod := congrArg (· % 4) hd_eq
      rw [Nat.mul_mod, hf2_mod4, mul_one, Nat.mod_mod] at hmul_mod
      omega
    have hM_eq2 : M = (2 / Real.pi) * Real.sqrt d₀ := (heq3₀ hd₀3).2
    calc (k : ℝ) / (1 + Real.log (k : ℝ))
        ≤ M := hk_div_le_M
      _ = (2 / Real.pi) * Real.sqrt d₀ := hM_eq2
      _ ≤ (2 / Real.pi) * Real.sqrt d_A := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hbound3 : (9 / 16 : ℝ) * ((k : ℝ) / (1 + Real.log (k : ℝ))) ^ 2 < (d_A : ℝ) := by
    have hsq_le : ((k : ℝ) / (1 + Real.log (k : ℝ))) ^ 2 ≤
        ((4 / Real.pi) * Real.sqrt d_A) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hbound1 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d_A)] at hsq_le
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hpi_sq_pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have hfrac_lt : (9 / 16 : ℝ) * (4 / Real.pi) ^ 2 < 1 := by
      have heq_f : (9 / 16 : ℝ) * (4 / Real.pi) ^ 2 = 9 / Real.pi ^ 2 := by
        field_simp
        ring
      rw [heq_f, div_lt_one hpi_sq_pos]
      exact hpi_sq
    have hd_pos_R : (0 : ℝ) < (d_A : ℝ) := Nat.cast_pos.mpr hd_A
    calc (9 / 16 : ℝ) * ((k : ℝ) / (1 + Real.log (k : ℝ))) ^ 2
        ≤ (9 / 16 : ℝ) * ((4 / Real.pi) ^ 2 * (d_A : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      _ = ((9 / 16 : ℝ) * (4 / Real.pi) ^ 2) * (d_A : ℝ) := by ring
      _ < 1 * (d_A : ℝ) := mul_lt_mul_of_pos_right hfrac_lt hd_pos_R
      _ = (d_A : ℝ) := one_mul _
  -- Pure-`ℕ` bound: `k ^ 4 < 69 * d_A ^ 3` (and hence `< 90 * d_A ^ 3`).
  have hbound69 : k ^ 4 < 69 * d_A ^ 3 := by
    have hlog_sqrt : 1 + Real.log M < 2 * Real.sqrt M := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM_pos)
      rw [Real.log_sqrt (le_of_lt hM_pos)] at h1
      linarith
    have hk_lt : (k : ℝ) < 2 * M * Real.sqrt M := by
      calc (k : ℝ) ≤ M * (1 + Real.log M) := hk_le_Mlog
        _ < M * (2 * Real.sqrt M) := mul_lt_mul_of_pos_left hlog_sqrt hM_pos
        _ = 2 * M * Real.sqrt M := by ring
    have hk4_lt : (k : ℝ) ^ 4 < 16 * M ^ 6 := by
      have h1 : (k : ℝ) ^ 4 < (2 * M * Real.sqrt M) ^ 4 :=
        pow_lt_pow_left₀ hk_lt (Nat.cast_nonneg k) (by decide)
      have h2 : (2 * M * Real.sqrt M) ^ 4 = 16 * M ^ 6 := by
        have hs4 : (Real.sqrt M) ^ 4 = M ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (le_of_lt hM_pos)]
        rw [mul_pow, mul_pow, hs4]
        ring
      linarith
    have hM6_le : M ^ 6 ≤ (4 / Real.pi) ^ 6 * (d_A : ℝ) ^ 3 := by
      have h1 : M ^ 6 ≤ ((4 / Real.pi) * Real.sqrt d_A) ^ 6 :=
        pow_le_pow_left₀ (le_of_lt hM_pos) hM_le4 6
      have hs6 : (Real.sqrt d_A) ^ 6 = (d_A : ℝ) ^ 3 := by
        rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d_A)]
      rw [mul_pow, hs6] at h1
      exact h1
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have h4pi_lt : (4 / Real.pi : ℝ) < 4 / 3.14 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
    have h4pi6_lt : (4 / Real.pi : ℝ) ^ 6 < (4 / 3.14 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ h4pi_lt (by positivity) (by decide)
    have hconst : (16 : ℝ) * (4 / 3.14 : ℝ) ^ 6 < 69 := by norm_num
    have hd3_pos : (0 : ℝ) < (d_A : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hd_A) 3
    have hR : ((k ^ 4 : ℕ) : ℝ) < ((69 * d_A ^ 3 : ℕ) : ℝ) := by
      push_cast
      calc (k : ℝ) ^ 4 < 16 * M ^ 6 := hk4_lt
        _ ≤ 16 * ((4 / Real.pi) ^ 6 * (d_A : ℝ) ^ 3) := by linarith
        _ = (16 * (4 / Real.pi) ^ 6) * (d_A : ℝ) ^ 3 := by ring
        _ < (16 * (4 / 3.14 : ℝ) ^ 6) * (d_A : ℝ) ^ 3 := by
            exact mul_lt_mul_of_pos_right (by linarith) hd3_pos
        _ < 69 * (d_A : ℝ) ^ 3 := mul_lt_mul_of_pos_right hconst hd3_pos
    exact_mod_cast hR
  have hbound90 : k ^ 4 < 90 * d_A ^ 3 := by
    have : 0 < d_A ^ 3 := pow_pos hd_A 3
    omega
  -- Exact cyclotomic identity `P.p ^ k - 1 = (P.p - 1) * σ 1 (P.p ^ (k - 1))`.
  have hsigma_id : P.p ^ k - 1 = (P.p - 1) * σ 1 (P.p ^ (k - 1)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow P.hp_prime,
      show k - 1 + 1 = k by omega]
    have hgeom : (∑ i ∈ Finset.range k, P.p ^ i) * (P.p - 1) = P.p ^ k - 1 := by
      have hZ : ((∑ i ∈ Finset.range k, (P.p : ℤ) ^ i) * ((P.p : ℤ) - 1)) = (P.p : ℤ) ^ k - 1 :=
        geom_sum_mul (P.p : ℤ) k
      have hp1 : 1 ≤ P.p := by omega
      have hpk1 : 1 ≤ P.p ^ k := Nat.one_le_pow k P.p (by omega)
      zify [hp1, hpk1]
      exact hZ
    rw [mul_comm, hgeom]
  refine ⟨hbound1, hbound2, hbound3, hbound90, hbound69, hsigma_id, ?_⟩
  intro s_A x hsq_dA hsA_eq
  have hpow_gt1 : 1 < P.p ^ k := one_lt_pow₀ (by omega) (by omega)
  have hdw_pos : 0 < d_A * w ^ 2 := by omega
  have hw_pos : 0 < w := by
    by_contra h0
    have : w = 0 := by omega
    subst this
    simp at hdw_pos
  have hprod_eq : d_A * w ^ 2 = ((P.p - 1) * s_A) * x ^ 2 := by
    rw [← heq, hsigma_id, hsA_eq]
    ring
  have hsA_pos : 0 < (P.p - 1) * s_A := by
    by_contra h0
    have : (P.p - 1) * s_A = 0 := by omega
    rw [this, zero_mul] at hprod_eq
    omega
  have hx_pos : 0 < x := by
    by_contra h0
    have : x = 0 := by omega
    subst this
    rw [zero_pow (by decide), mul_zero] at hprod_eq
    omega
  have hdvd_sA : d_A ∣ (P.p - 1) * s_A :=
    squarefree_dvd_of_mul_sq_eq hsq_dA hsA_pos hw_pos hx_pos hprod_eq
  have hle_sA : d_A ≤ (P.p - 1) * s_A := Nat.le_of_dvd hsA_pos hdvd_sA
  refine ⟨hdvd_sA, hle_sA, lt_of_lt_of_le hbound3 (by exact_mod_cast hle_sA)⟩

/-! ### Section 5 — Minkowski 2-Group Criterion & Unconditional `23 ≤ d_A`, `23 ≤ d_q` -/

/-- **Minkowski 2-Group Criterion**: if every nonzero prime ideal `P` of `𝓞 K` with
`absNorm P ≤ ⌊M K⌋₊` has a `2^r`-th power that is principal, then `NumberField.classNumber K`
is a power of `2`. -/
theorem minkowski_two_group_criterion {K : Type*} [Field K] [NumberField K]
    (hprime : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime →
      Ideal.absNorm P ≤ ⌊NumberField.minkowskiNormBound K⌋₊ →
      ∃ r : ℕ, Submodule.IsPrincipal (P ^ (2 ^ r))) :
    ∃ R : ℕ, NumberField.classNumber K = 2 ^ R := by
  -- Step 1: Every element `C : ClassGroup (𝓞 K)` has 2-power order.
  have hpow2 : ∀ C : ClassGroup (𝓞 K), ∃ r : ℕ, C ^ (2 ^ r) = 1 := by
    intro C
    obtain ⟨I, rfl, hIN⟩ := NumberField.exists_ideal_in_class_of_norm_le C
    have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
    have hIB : Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ⌊NumberField.minkowskiNormBound K⌋₊ :=
      Nat.le_floor hIN
    have hfact : ∀ s : Multiset (Ideal (𝓞 K)),
        (∀ P ∈ s, P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P ≤ ⌊NumberField.minkowskiNormBound K⌋₊) →
        ∃ r : ℕ, Submodule.IsPrincipal (s.prod ^ (2 ^ r)) := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty =>
        refine ⟨0, ?_⟩
        rw [Multiset.prod_zero, pow_zero, pow_one, Ideal.one_eq_top]
        exact ⟨1, Ideal.span_singleton_one.symm⟩
      | cons P s ih =>
        obtain ⟨hP0, hP_pr, hP_le⟩ := hs P (Multiset.mem_cons_self P s)
        obtain ⟨r₁, hr₁⟩ := hprime P hP0 hP_pr hP_le
        obtain ⟨r₂, hr₂⟩ := ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
        refine ⟨max r₁ r₂, ?_⟩
        rw [Multiset.prod_cons, mul_pow]
        have hP_pow : Submodule.IsPrincipal (P ^ (2 ^ max r₁ r₂)) := by
          obtain ⟨a, ha⟩ := hr₁
          have hsub : 2 ^ max r₁ r₂ = 2 ^ r₁ * 2 ^ (max r₁ r₂ - r₁) := by
            rw [← pow_add, Nat.add_sub_of_le (le_max_left r₁ r₂)]
          rw [hsub, pow_mul]
          refine ⟨a ^ (2 ^ (max r₁ r₂ - r₁)), ?_⟩
          have ha' : P ^ (2 ^ r₁) = Ideal.span {a} := ha
          rw [ha', Ideal.span_singleton_pow]
        have hs_pow : Submodule.IsPrincipal (s.prod ^ (2 ^ max r₁ r₂)) := by
          obtain ⟨b, hb⟩ := hr₂
          have hsub : 2 ^ max r₁ r₂ = 2 ^ r₂ * 2 ^ (max r₁ r₂ - r₂) := by
            rw [← pow_add, Nat.add_sub_of_le (le_max_right r₁ r₂)]
          rw [hsub, pow_mul]
          refine ⟨b ^ (2 ^ (max r₁ r₂ - r₂)), ?_⟩
          have hb' : s.prod ^ (2 ^ r₂) = Ideal.span {b} := hb
          rw [hb', Ideal.span_singleton_pow]
        obtain ⟨a, ha⟩ := hP_pow
        obtain ⟨b, hb⟩ := hs_pow
        refine ⟨a * b, ?_⟩
        have ha' : P ^ (2 ^ max r₁ r₂) = Ideal.span {a} := ha
        have hb' : s.prod ^ (2 ^ max r₁ r₂) = Ideal.span {b} := hb
        rw [ha', hb', Ideal.span_singleton_mul_span_singleton]
    have hNF_ok : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K)),
        P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P ≤ ⌊NumberField.minkowskiNormBound K⌋₊ := by
      intro P hP
      have hmem := (Ideal.mem_normalizedFactors_iff hI0).mp hP
      have hP0 : P ≠ ⊥ := fun hbot ↦ hI0 (le_bot_iff.mp (hbot ▸ hmem.2))
      have hPN_le : Ideal.absNorm P ≤ Ideal.absNorm (I : Ideal (𝓞 K)) :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I))
          (Ideal.absNorm_dvd_absNorm_of_le hmem.2)
      exact ⟨hP0, hmem.1, hPN_le.trans hIB⟩
    obtain ⟨r, hr⟩ := hfact _ hNF_ok
    rw [Ideal.prod_normalizedFactors_eq_self hI0] at hr
    refine ⟨r, ?_⟩
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    exact hr
  -- Step 2: Cauchy's theorem implies every prime dividing `classNumber K` equals `2`.
  set N : ℕ := NumberField.classNumber K
  have hN_ne0 : N ≠ 0 := NumberField.classNumber_ne_zero K
  have hall2 : ∀ p ∈ N.primeFactors, p = 2 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ Fintype.card (ClassGroup (𝓞 K)) := Nat.dvd_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨C, hC⟩ := exists_prime_orderOf_dvd_card p hp_dvd
    obtain ⟨r, hr⟩ := hpow2 C
    have hp_dvd_2r : p ∣ 2 ^ r := hC ▸ orderOf_dvd_of_pow_eq_one hr
    exact (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow hp_dvd_2r)
  refine ⟨N.factorization 2, ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self hN_ne0
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  by_cases h2mem : 2 ∈ N.primeFactors
  · have hpf_eq : N.primeFactors = {2} := by
      ext p
      simp only [Finset.mem_singleton]
      exact ⟨hall2 p, fun h ↦ h ▸ h2mem⟩
    rw [hpf_eq, Finset.prod_singleton] at hprod
    exact hprod.symm
  · have hpf_empty : N.primeFactors = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      exact h2mem (hall2 p hp ▸ hp)
    rw [hpf_empty, Finset.prod_empty] at hprod
    have hfac2 : N.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [← hprod]; decide)
    rw [hfac2, pow_zero]
    exact hprod.symm

/-! #### Universal Inert, Ramified, and Split-Prime 2-Power Principal Tests -/

private lemma ideal_eq_of_le_of_absNorm_eq {K : Type*} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI0 : I ≠ ⊥) (hle : I ≤ J) (hN : Ideal.absNorm I = Ideal.absNorm J) :
    I = J := by
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ_pos : 0 < Ideal.absNorm J := by
    have hJ0 : J ≠ ⊥ := fun h0 ↦ hI0 (le_bot_iff.mp (h0 ▸ hle))
    exact Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := J)).not.mpr hJ0)
  have hNL : Ideal.absNorm L = 1 := by
    have h1 : Ideal.absNorm J * Ideal.absNorm L = Ideal.absNorm J * 1 := by
      rw [← map_mul, ← hL, hN, mul_one]
    exact Nat.mul_left_cancel hJ_pos h1
  have hLtop : L = ⊤ := (Ideal.absNorm_eq_one_iff (I := L)).mp hNL
  rw [hL, hLtop, Ideal.mul_top]

/-- For a prime ideal `P` of norm `q` in `𝓞 K ≃+* QuadraticAlgebra ℤ a b`, there is `t : ℤ`
with `t^2 - b*t - a ≡ 0 (mod q)` and `P.map e = Ideal.span {q, ω - t}`. -/
private lemma prime_ideal_norm_eq_prime_structure {d : ℕ} {a b : ℤ} {q : ℕ}
    [Fact (¬ IsSquare (-(d : ℚ)))] (hq : q.Prime)
    (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    {P : Ideal (𝓞 (ImagQuadField d))}
    (hP0 : P ≠ ⊥) (hP : P.IsPrime) (hPN : Ideal.absNorm P = q) :
    ∃ t : ℤ, (q : ℤ) ∣ t ^ 2 - b * t - a ∧
      ((t : ZMod q) ^ 2 = (a : ZMod q) + (b : ZMod q) * (t : ZMod q)) ∧
      P.map e.toRingHom =
        Ideal.span {(q : QuadraticAlgebra ℤ a b), ω - (t : QuadraticAlgebra ℤ a b)} := by
  let P' : Ideal (QuadraticAlgebra ℤ a b) := P.map e.toRingHom
  have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  let : Field (𝓞 (ImagQuadField d) ⧸ P) := Ideal.Quotient.field P
  let eQ : (𝓞 (ImagQuadField d) ⧸ P) ≃+* (QuadraticAlgebra ℤ a b ⧸ P') :=
    Ideal.quotientEquiv P P' e rfl
  have hcard_P' : Nat.card (QuadraticAlgebra ℤ a b ⧸ P') = q := by
    rw [← Nat.card_congr eQ.toEquiv, ← Ideal.absNorm_eq_natCard, hPN]
  have : Finite (QuadraticAlgebra ℤ a b ⧸ P') :=
    Nat.finite_of_card_ne_zero (hcard_P' ▸ hq.ne_zero)
  let : Fintype (QuadraticAlgebra ℤ a b ⧸ P') := Fintype.ofFinite _
  have hFcard : Fintype.card (QuadraticAlgebra ℤ a b ⧸ P') = q := by
    rw [← Nat.card_eq_fintype_card, hcard_P']
  have hq_mem : (q : 𝓞 (ImagQuadField d)) ∈ P :=
    prime_mem_of_dvd_absNorm hP0 hP hq (hPN ▸ dvd_refl q)
  have hq_mem' : (q : QuadraticAlgebra ℤ a b) ∈ P' := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem e.toRingHom hq_mem
  have : Nontrivial (QuadraticAlgebra ℤ a b ⧸ P') :=
    Fintype.one_lt_card_iff_nontrivial.mp (hFcard ▸ hq.one_lt)
  have hq_zero_quot : (q : QuadraticAlgebra ℤ a b ⧸ P') = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P'), Ideal.Quotient.eq_zero_iff_mem]
    exact hq_mem'
  have : CharP (QuadraticAlgebra ℤ a b ⧸ P') q := by
    refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
    · by_contra hndvd
      have hcop : Nat.Coprime q n := hq.coprime_iff_not_dvd.mpr hndvd
      have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q n + (n : ℤ) * Nat.gcdB q n := by
        have h := Nat.gcd_eq_gcd_ab q n
        rw [hcop.gcd_eq_one, Nat.cast_one] at h
        exact h
      have h10 : (1 : QuadraticAlgebra ℤ a b ⧸ P') = 0 := by
        have hcast := congrArg (Int.cast (R := QuadraticAlgebra ℤ a b ⧸ P')) hbez
        simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          hq_zero_quot, hn, zero_mul, add_zero] at hcast
        exact hcast
      exact one_ne_zero h10
    · rw [hk, Nat.cast_mul, hq_zero_quot, zero_mul]
  let : Fact q.Prime := ⟨hq⟩
  let φ : ZMod q →+* (QuadraticAlgebra ℤ a b ⧸ P') := ZMod.castHom (dvd_refl q) _
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [ZMod.card, hFcard]⟩
  obtain ⟨t₀, ht₀⟩ := hφ_bij.2 (Ideal.Quotient.mk P' ω)
  set t : ℤ := (t₀.val : ℤ)
  have ht_cast : (t : ZMod q) = t₀ := by
    dsimp only [t]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hω_sub_mem : ω - (t : QuadraticAlgebra ℤ a b) ∈ P' := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_intCast, sub_eq_zero]
    rw [← ht₀, ← ht_cast, map_intCast]
  have hroot_zmod : (t : ZMod q) ^ 2 = (a : ZMod q) + (b : ZMod q) * (t : ZMod q) := by
    apply hφ_inj
    rw [map_pow, map_add, map_mul, map_intCast, map_intCast, map_intCast]
    have hω_eq : (t : QuadraticAlgebra ℤ a b ⧸ P') = Ideal.Quotient.mk P' ω := by
      rw [← ht₀, ← ht_cast, map_intCast]
    rw [hω_eq, ← map_pow, ← map_intCast (Ideal.Quotient.mk P') a,
      ← map_intCast (Ideal.Quotient.mk P') b, ← map_mul, ← map_add]
    congr 1
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    ext <;> simp
  have hroot_dvd : (q : ℤ) ∣ t ^ 2 - b * t - a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hroot_zmod]
    ring
  refine ⟨t, hroot_dvd, hroot_zmod, le_antisymm ?_ ?_⟩
  · intro z hz
    have hdecomp : z = ((z.re + z.im * t : ℤ) : QuadraticAlgebra ℤ a b) +
        (z.im : QuadraticAlgebra ℤ a b) * (ω - (t : QuadraticAlgebra ℤ a b)) := by
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, Int.cast_id,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_omega]
        ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_intCast, Int.cast_id, QuadraticAlgebra.im_sub,
          QuadraticAlgebra.im_omega, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_omega]
        ring
    have hlin_mem : ((z.re + z.im * t : ℤ) : QuadraticAlgebra ℤ a b) ∈ P' := by
      have h1 : ((z.re + z.im * t : ℤ) : QuadraticAlgebra ℤ a b) =
          z - (z.im : QuadraticAlgebra ℤ a b) * (ω - (t : QuadraticAlgebra ℤ a b)) :=
        eq_sub_of_add_eq hdecomp.symm
      rw [h1]
      exact Submodule.sub_mem P' hz (Ideal.mul_mem_left P' _ hω_sub_mem)
    have hq_dvd_lin : (q : ℤ) ∣ z.re + z.im * t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      apply hφ_inj
      rw [map_zero, map_intCast, ← map_intCast (Ideal.Quotient.mk P'),
        Ideal.Quotient.eq_zero_iff_mem]
      exact hlin_mem
    rcases hq_dvd_lin with ⟨k, hk⟩
    rw [hdecomp, hk, Int.cast_mul, Int.cast_natCast]
    exact Submodule.add_mem _
      (Ideal.mul_mem_right (k : QuadraticAlgebra ℤ a b) _
        (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ (z.im : QuadraticAlgebra ℤ a b)
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx2
    · exact hq_mem'
    · rw [Set.mem_singleton_iff.mp hx2]
      exact hω_sub_mem

/-- **Test 1 (Inert prime)**: if `X^2 - b*X - a` has no root in `ZMod q`, then every nonzero
prime ideal `P` above `q` is already principal (`P ^ (2^0) = Ideal.span {q}`). -/
private lemma prime_ideal_isPrincipal_of_inert {d : ℕ} {a b : ℤ} {q : ℕ}
    [Fact (¬ IsSquare (-(d : ℚ)))] (hd : 0 < d) (hq : q.Prime)
    (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    (hinert : ∀ t : ZMod q, t ^ 2 ≠ (a : ZMod q) + (b : ZMod q) * t)
    {P : Ideal (𝓞 (ImagQuadField d))}
    (hP0 : P ≠ ⊥) (hP : P.IsPrime) (hq_mem : (q : 𝓞 (ImagQuadField d)) ∈ P)
    (hPN : Ideal.absNorm P = q ∨ Ideal.absNorm P = q ^ 2) :
    ∃ r : ℕ, Submodule.IsPrincipal (P ^ (2 ^ r)) := by
  rcases hPN with hq1 | hq2
  · exfalso
    obtain ⟨t, _, hroot, _⟩ := prime_ideal_norm_eq_prime_structure hq e hP0 hP hq1
    exact hinert (t : ZMod q) hroot
  · refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    have hq_ne0 : Ideal.span {(q : 𝓞 (ImagQuadField d))} ≠ ⊥ := by
      intro h0
      have hN := imagQuad_absNorm_span_natCast hd q
      rw [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hN
      exact (pow_pos hq.pos 2).ne hN
    have hEq : Ideal.span {(q : 𝓞 (ImagQuadField d))} = P :=
      ideal_eq_of_le_of_absNorm_eq hq_ne0 ((Ideal.span_singleton_le_iff_mem P).mpr hq_mem)
        (by rw [imagQuad_absNorm_span_natCast hd q, hq2])
    exact ⟨(q : 𝓞 (ImagQuadField d)), hEq.symm⟩

/-- **Test 2 (Ramified prime)**: if `(q : ℤ) ∣ QuadraticAlgebra.discr a b`, then every nonzero
prime ideal `P` above `q` satisfies `Submodule.IsPrincipal (P ^ (2 ^ r))` (`r ≤ 1`). -/
private lemma prime_ideal_isPrincipal_of_ramified {d : ℕ} {a b : ℤ} {q : ℕ}
    [Fact (¬ IsSquare (-(d : ℚ)))] (hd : 0 < d) (hq : q.Prime)
    (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    (hram : (q : ℤ) ∣ QuadraticAlgebra.discr a b)
    {P : Ideal (𝓞 (ImagQuadField d))}
    (hP0 : P ≠ ⊥) (hP : P.IsPrime) (hq_mem : (q : 𝓞 (ImagQuadField d)) ∈ P)
    (hPN : Ideal.absNorm P = q ∨ Ideal.absNorm P = q ^ 2) :
    ∃ r : ℕ, Submodule.IsPrincipal (P ^ (2 ^ r)) := by
  rcases hPN with hq1 | hq2
  · obtain ⟨t, hroot_dvd, _, hP'_eq⟩ := prime_ideal_norm_eq_prime_structure hq e hP0 hP hq1
    have h2tb_sq : (q : ℤ) ∣ (2 * t - b) ^ 2 := by
      have hid : (2 * t - b) ^ 2 = 4 * (t ^ 2 - b * t - a) + QuadraticAlgebra.discr a b := by
        rw [QuadraticAlgebra.discr_def]; ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hroot_dvd 4) hram
    have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have h2tb : (q : ℤ) ∣ 2 * t - b := hq_int_prime.dvd_of_dvd_pow h2tb_sq
    have hω_sq_mem : (ω - (t : QuadraticAlgebra ℤ a b)) * (ω - (t : QuadraticAlgebra ℤ a b)) ∈
        Ideal.span {(q : QuadraticAlgebra ℤ a b)} := by
      have hid : (ω - (t : QuadraticAlgebra ℤ a b)) * (ω - (t : QuadraticAlgebra ℤ a b)) =
          ((b - 2 * t : ℤ) : QuadraticAlgebra ℤ a b) * (ω - (t : QuadraticAlgebra ℤ a b)) -
            ((t ^ 2 - b * t - a : ℤ) : QuadraticAlgebra ℤ a b) := by
        ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_omega,
            QuadraticAlgebra.re_intCast, Int.cast_id, QuadraticAlgebra.im_sub,
            QuadraticAlgebra.im_omega, QuadraticAlgebra.im_intCast]
          ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_omega,
            QuadraticAlgebra.re_intCast, Int.cast_id, QuadraticAlgebra.im_sub,
            QuadraticAlgebra.im_omega, QuadraticAlgebra.im_intCast]
          ring
      rw [hid]
      rcases h2tb with ⟨k₁, hk₁⟩
      rcases hroot_dvd with ⟨k₂, hk₂⟩
      have h1 : ((b - 2 * t : ℤ) : QuadraticAlgebra ℤ a b) =
          (q : QuadraticAlgebra ℤ a b) * (-k₁ : QuadraticAlgebra ℤ a b) := by
        have hb2t : b - 2 * t = (q : ℤ) * (-k₁) := by linarith
        rw [hb2t, Int.cast_mul, Int.cast_natCast, Int.cast_neg]
      have h2 : ((t ^ 2 - b * t - a : ℤ) : QuadraticAlgebra ℤ a b) =
          (q : QuadraticAlgebra ℤ a b) * (k₂ : QuadraticAlgebra ℤ a b) := by
        rw [hk₂, Int.cast_mul, Int.cast_natCast]
      rw [h1, h2]
      exact Submodule.sub_mem _
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    have hP'2_le : (P.map e.toRingHom) ^ 2 ≤ Ideal.span {(q : QuadraticAlgebra ℤ a b)} := by
      rw [hP'_eq, sq, Ideal.span_mul_span]
      rw [Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · exact Ideal.mul_mem_right y _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [Set.mem_singleton_iff.mp hx2]
        rcases Set.mem_insert_iff.mp hy with rfl | hy2
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
        · rw [Set.mem_singleton_iff.mp hy2]
          exact hω_sq_mem
    have hP2_le : P ^ 2 ≤ Ideal.span {(q : 𝓞 (ImagQuadField d))} := by
      intro x hx
      have hx' : e x ∈ (P.map e.toRingHom) ^ 2 := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem e.toRingHom hx
      have hmem := hP'2_le hx'
      rw [Ideal.mem_span_singleton] at hmem ⊢
      rcases hmem with ⟨y, hy⟩
      refine ⟨e.symm y, ?_⟩
      apply e.injective
      simpa only [map_mul, map_natCast, RingEquiv.apply_symm_apply] using hy
    have hP2_ne0 : P ^ 2 ≠ ⊥ := pow_ne_zero 2 hP0
    have hEq : P ^ 2 = Ideal.span {(q : 𝓞 (ImagQuadField d))} :=
      ideal_eq_of_le_of_absNorm_eq hP2_ne0 hP2_le
        (by rw [map_pow, hq1, imagQuad_absNorm_span_natCast hd q])
    exact ⟨1, ⟨(q : 𝓞 (ImagQuadField d)), by simpa only [pow_one] using hEq⟩⟩
  · refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    have hq_ne0 : Ideal.span {(q : 𝓞 (ImagQuadField d))} ≠ ⊥ := by
      intro h0
      have hN := imagQuad_absNorm_span_natCast hd q
      rw [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hN
      exact (pow_pos hq.pos 2).ne hN
    have hEq : Ideal.span {(q : 𝓞 (ImagQuadField d))} = P :=
      ideal_eq_of_le_of_absNorm_eq hq_ne0 ((Ideal.span_singleton_le_iff_mem P).mpr hq_mem)
        (by rw [imagQuad_absNorm_span_natCast hd q, hq2])
    exact ⟨(q : 𝓞 (ImagQuadField d)), hEq.symm⟩

/-- **Test 3 (Universal split-prime witness)**: given a primitive witness `α : QuadraticAlgebra ℤ a b`
with `QuadraticAlgebra.norm α = (q : ℤ) ^ (2 ^ r)` (`1 ≤ r`) and `¬ ((q : ℤ) ∣ α.re ∧ (q : ℤ) ∣ α.im)`,
every nonzero prime ideal `P` above `q` satisfies `Submodule.IsPrincipal (P ^ (2 ^ r))`. -/
private lemma prime_ideal_isPrincipal_of_split_witness {d : ℕ} {a b : ℤ} {q r : ℕ}
    [Fact (¬ IsSquare (-(d : ℚ)))] (hd : 0 < d) (hq : q.Prime) (_hr1 : 1 ≤ r)
    (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b)
    (α : QuadraticAlgebra ℤ a b)
    (hnorm_α : QuadraticAlgebra.norm α = (q : ℤ) ^ (2 ^ r))
    (hprim_α : ¬ ((q : ℤ) ∣ α.re ∧ (q : ℤ) ∣ α.im))
    {P : Ideal (𝓞 (ImagQuadField d))}
    (hP0 : P ≠ ⊥) (hP : P.IsPrime) (hq_mem : (q : 𝓞 (ImagQuadField d)) ∈ P)
    (hPN : Ideal.absNorm P = q ∨ Ideal.absNorm P = q ^ 2) :
    ∃ r' : ℕ, Submodule.IsPrincipal (P ^ (2 ^ r')) := by
  rcases hPN with hq1 | hq2
  · obtain ⟨t, hroot_dvd, _, hP'_eq⟩ := prime_ideal_norm_eq_prime_structure hq e hP0 hP hq1
    -- Define the Galois conjugate automorphism `τ : 𝓞 K ≃+* 𝓞 K` and `Q := P.map τ`.
    let τR : QuadraticAlgebra ℤ a b ≃+* QuadraticAlgebra ℤ a b :=
      QuadraticAlgebra.starAlgEquiv.toRingEquiv
    let τ : 𝓞 (ImagQuadField d) ≃+* 𝓞 (ImagQuadField d) := (e.trans τR).trans e.symm
    let Q : Ideal (𝓞 (ImagQuadField d)) := P.map τ.toRingHom
    have hQ_norm : Ideal.absNorm Q = q := by
      let eQ : (𝓞 (ImagQuadField d) ⧸ P) ≃+* (𝓞 (ImagQuadField d) ⧸ Q) :=
        Ideal.quotientEquiv P Q τ rfl
      rw [Ideal.absNorm_eq_natCard, ← Nat.card_congr eQ.toEquiv, ← Ideal.absNorm_eq_natCard, hq1]
    have hQ_prime : Q.IsPrime := Ideal.map_isPrime_of_equiv τ
    have hQ0 : Q ≠ ⊥ := by
      intro h0
      rw [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hQ_norm
      exact hq.ne_zero hQ_norm.symm
    have hP'_mul_Q' : P.map e.toRingHom * Q.map e.toRingHom ≤
        Ideal.span {(q : QuadraticAlgebra ℤ a b)} := by
      have hQ'_eq : Q.map e.toRingHom =
          Ideal.span {(q : QuadraticAlgebra ℤ a b), star (ω - (t : QuadraticAlgebra ℤ a b))} := by
        have hcomp : Q.map e.toRingHom = (P.map e.toRingHom).map τR.toRingHom := by
          dsimp only [Q, τ]
          rw [Ideal.map_map, Ideal.map_map]
          congr 1
          exact RingHom.ext fun z ↦ by
            simp only [RingHom.coe_comp, RingEquiv.coe_toRingHom, Function.comp_apply,
              RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
        rw [hcomp, hP'_eq, Ideal.map_span]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, rfl | rfl, rfl⟩
          · left; exact map_natCast τR q
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨(q : QuadraticAlgebra ℤ a b), Or.inl rfl, map_natCast τR q⟩
          · exact ⟨ω - (t : QuadraticAlgebra ℤ a b), Or.inr rfl, rfl⟩
      rw [hP'_eq, hQ'_eq, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · exact Ideal.mul_mem_right y _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [Set.mem_singleton_iff.mp hx2]
        rcases Set.mem_insert_iff.mp hy with rfl | hy2
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
        · rw [Set.mem_singleton_iff.mp hy2]
          dsimp only
          rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
          have hnorm_ωt : QuadraticAlgebra.norm (ω - (t : QuadraticAlgebra ℤ a b)) =
              t ^ 2 - b * t - a := by
            rw [QuadraticAlgebra.norm_def]
            simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_omega,
              QuadraticAlgebra.re_intCast, Int.cast_id, QuadraticAlgebra.im_sub,
              QuadraticAlgebra.im_omega, QuadraticAlgebra.im_intCast]
            ring
          rw [hnorm_ωt]
          rcases hroot_dvd with ⟨k, hk⟩
          rw [hk, map_mul, map_natCast]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hPQ_le : P * Q ≤ Ideal.span {(q : 𝓞 (ImagQuadField d))} := by
      intro x hx
      have hx' : e x ∈ P.map e.toRingHom * Q.map e.toRingHom := by
        rw [← Ideal.map_mul]
        exact Ideal.mem_map_of_mem e.toRingHom hx
      have hmem := hP'_mul_Q' hx'
      rw [Ideal.mem_span_singleton] at hmem ⊢
      rcases hmem with ⟨y, hy⟩
      refine ⟨e.symm y, ?_⟩
      apply e.injective
      simpa only [map_mul, map_natCast, RingEquiv.apply_symm_apply] using hy
    have hPQ_eq : P * Q = Ideal.span {(q : 𝓞 (ImagQuadField d))} :=
      ideal_eq_of_le_of_absNorm_eq (mul_ne_zero hP0 hQ0) hPQ_le
        (by rw [map_mul, hq1, hQ_norm, imagQuad_absNorm_span_natCast hd q, sq])
    -- If `P = Q`, then `P ^ 2 = span {q}` is already principal (`r' = 1`).
    by_cases hPQ_same : P = Q
    · refine ⟨1, ⟨(q : 𝓞 (ImagQuadField d)), ?_⟩⟩
      rw [pow_one, sq]
      change P * P = Ideal.span {(q : 𝓞 (ImagQuadField d))}
      rw [← hPQ_eq, hPQ_same]
    · -- `P ≠ Q`: factor `Ideal.span {e.symm α}`.
      let αO : 𝓞 (ImagQuadField d) := e.symm α
      have hα_norm : Ideal.absNorm (Ideal.span {αO}) = q ^ (2 ^ r) := by
        rw [Ideal.absNorm_span_singleton]
        have h1 : Algebra.norm ℤ αO = Algebra.norm ℤ (e.toIntAlgEquiv αO) :=
          (Algebra.norm_eq_of_algEquiv e.toIntAlgEquiv αO).symm
        have h2 : e.toIntAlgEquiv αO = α := e.apply_symm_apply α
        rw [h1, h2, Algebra.norm_quadraticAlgebra_apply, hnorm_α,
          Int.natAbs_pow, Int.natAbs_natCast]
      have hαI_ne0 : Ideal.span {αO} ≠ ⊥ := by
        intro h0
        rw [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hα_norm
        exact (pow_pos hq.pos (2 ^ r)).ne hα_norm
      have hF_in_PQ : ∀ R ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}),
          R = P ∨ R = Q := by
        intro R hR
        have hmem := (Ideal.mem_normalizedFactors_iff hαI_ne0).mp hR
        have hR0 : R ≠ ⊥ := fun hbot ↦ hαI_ne0 (le_bot_iff.mp (hbot ▸ hmem.2))
        have hRN_ne1 : Ideal.absNorm R ≠ 1 :=
          (Ideal.absNorm_eq_one_iff (I := R)).not.mpr hmem.1.ne_top
        have hRN_dvd : Ideal.absNorm R ∣ q ^ (2 ^ r) :=
          hα_norm ▸ Ideal.absNorm_dvd_absNorm_of_le hmem.2
        obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hRN_ne1
        have hp_eq_q : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (dvd_trans hp_dvd hRN_dvd))
        have hqR : (q : 𝓞 (ImagQuadField d)) ∈ R :=
          prime_mem_of_dvd_absNorm hR0 hmem.1 hq (hp_eq_q ▸ hp_dvd)
        have hPQ_le_R : P * Q ≤ R := hPQ_eq.symm ▸ (Ideal.span_singleton_le_iff_mem R).mpr hqR
        rcases hmem.1.mul_le.mp hPQ_le_R with hPR | hQR
        · left
          have hPmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
          exact (hPmax.eq_of_le hmem.1.ne_top hPR).symm
        · right
          have hQmax : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ0 hQ_prime
          exact (hQmax.eq_of_le hmem.1.ne_top hQR).symm
      -- Not both `P` and `Q` can appear, else `q ∣ α` contradicts `hprim_α`.
      have hnot_both : ¬ (P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}) ∧
          Q ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})) := by
        rintro ⟨hPin, hQin⟩
        have hleP : Ideal.span {αO} ≤ P := ((Ideal.mem_normalizedFactors_iff hαI_ne0).mp hPin).2
        have hleQ : Ideal.span {αO} ≤ Q := ((Ideal.mem_normalizedFactors_iff hαI_ne0).mp hQin).2
        have hPmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
        have hQmax : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ0 hQ_prime
        have hcopPQ : IsCoprime P Q := by
          rw [Ideal.isCoprime_iff_sup_eq]
          exact hPmax.coprime_of_ne hQmax hPQ_same
        have hlePQ : Ideal.span {αO} ≤ Ideal.span {(q : 𝓞 (ImagQuadField d))} := by
          rw [← hPQ_eq, Ideal.mul_eq_inf_of_isCoprime hcopPQ]
          exact le_inf hleP hleQ
        have hmem_q : αO ∈ Ideal.span {(q : 𝓞 (ImagQuadField d))} :=
          hlePQ (Ideal.subset_span (Set.mem_singleton αO))
        rw [Ideal.mem_span_singleton] at hmem_q
        rcases hmem_q with ⟨βO, hβO⟩
        have hβ : α = (q : QuadraticAlgebra ℤ a b) * e βO := by
          have h := congrArg e hβO
          simpa only [αO, RingEquiv.apply_symm_apply, map_mul, map_natCast] using h
        refine hprim_α ⟨⟨(e βO).re, ?_⟩, ⟨(e βO).im, ?_⟩⟩
        · have hre := congrArg QuadraticAlgebra.re hβ
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
            QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero] at hre
          exact hre
        · have him := congrArg QuadraticAlgebra.im hβ
          simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
            QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero] at him
          exact him
      have hor_all : (∀ R ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}), R = P) ∨
          (∀ R ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO}), R = Q) := by
        by_cases hPin : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})
        · left
          intro R hR
          rcases hF_in_PQ R hR with rfl | rfl
          · rfl
          · exact absurd ⟨hPin, hR⟩ hnot_both
        · right
          intro R hR
          rcases hF_in_PQ R hR with rfl | rfl
          · exact absurd hR hPin
          · rfl
      refine ⟨r, ?_⟩
      rcases hor_all with hallP | hallQ
      · set s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})).card
        have hspan_eq : Ideal.span {αO} = P ^ s := by
          rw [← Ideal.prod_normalizedFactors_eq_self hαI_ne0]
          exact multiset_prod_eq_pow_of_all_eq _ P hallP
        have hs_eq : s = 2 ^ r := by
          have h1 : q ^ s = q ^ (2 ^ r) := by
            calc q ^ s = Ideal.absNorm P ^ s := by rw [hq1]
              _ = Ideal.absNorm (P ^ s) := (map_pow Ideal.absNorm P s).symm
              _ = q ^ (2 ^ r) := by rw [← hspan_eq, hα_norm]
          exact Nat.pow_right_injective hq.two_le h1
        refine ⟨αO, ?_⟩
        change P ^ (2 ^ r) = Ideal.span {αO}
        rw [← hs_eq, hspan_eq]
      · set s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {αO})).card
        have hspan_eq : Ideal.span {αO} = Q ^ s := by
          rw [← Ideal.prod_normalizedFactors_eq_self hαI_ne0]
          exact multiset_prod_eq_pow_of_all_eq _ Q hallQ
        have hs_eq : s = 2 ^ r := by
          have h1 : q ^ s = q ^ (2 ^ r) := by
            calc q ^ s = Ideal.absNorm Q ^ s := by rw [hQ_norm]
              _ = Ideal.absNorm (Q ^ s) := (map_pow Ideal.absNorm Q s).symm
              _ = q ^ (2 ^ r) := by rw [← hspan_eq, hα_norm]
          exact Nat.pow_right_injective hq.two_le h1
        have hτ_invol : ∀ x : 𝓞 (ImagQuadField d), τ (τ x) = x := by
          intro x
          dsimp only [τ, τR]
          simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
          change e.symm (star (star (e x))) = x
          rw [star_star, RingEquiv.symm_apply_apply]
        have hQ_map_τ : Q.map τ.toRingHom = P := by
          dsimp only [Q]
          rw [Ideal.map_map]
          have hcomp : τ.toRingHom.comp τ.toRingHom = RingHom.id _ := RingHom.ext hτ_invol
          rw [hcomp, Ideal.map_id]
        refine ⟨τ αO, ?_⟩
        change P ^ (2 ^ r) = Ideal.span {τ αO}
        have hmap := congrArg (Ideal.map τ.toRingHom) hspan_eq
        rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow, hQ_map_τ, hs_eq] at hmap
        exact hmap.symm
  · refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    have hq_ne0 : Ideal.span {(q : 𝓞 (ImagQuadField d))} ≠ ⊥ := by
      intro h0
      have hN := imagQuad_absNorm_span_natCast hd q
      rw [h0, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl] at hN
      exact (pow_pos hq.pos 2).ne hN
    have hEq : Ideal.span {(q : 𝓞 (ImagQuadField d))} = P :=
      ideal_eq_of_le_of_absNorm_eq hq_ne0 ((Ideal.span_singleton_le_iff_mem P).mpr hq_mem)
        (by rw [imagQuad_absNorm_span_natCast hd q, hq2])
    exact ⟨(q : 𝓞 (ImagQuadField d)), hEq.symm⟩

/-! #### Unified 2-Group Proof for ALL `1 ≤ d ≤ 22` -/

private lemma floor_mul_sqrt_lt_of_sq {c d B : ℕ} (hsq : (c : ℝ) ^ 2 * (d : ℝ) < (B : ℝ) ^ 2 * 3.14 ^ 2) :
    ⌊((c : ℝ) / Real.pi) * Real.sqrt d⌋₊ < B := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hlt : ((c : ℝ) / Real.pi) * Real.sqrt d < (B : ℝ) := by
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hB_pos : (0 : ℝ) < (B : ℝ) := by
      by_contra h0
      push Not at h0
      have : (B : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg B)
      rw [this] at hsq
      nlinarith [sq_nonneg (c : ℝ), Nat.cast_nonneg (α := ℝ) d]
    have h1 : (((c : ℝ) / Real.pi) * Real.sqrt d) ^ 2 < (B : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d), div_mul_eq_mul_div,
        div_lt_iff₀ (pow_pos hpi_pos 2)]
      have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
      nlinarith [sq_nonneg (B : ℝ)]
    have hnn : 0 ≤ ((c : ℝ) / Real.pi) * Real.sqrt d := by positivity
    nlinarith
  exact (Nat.floor_lt (by positivity)).mpr hlt

private lemma imagQuad_classNumber_eq_two_pow_squarefree_le_22 {d : ℕ}
    (hd : 0 < d) (hsq : Squarefree d) (hd22 : d ≤ 22) :
    ∃ R : ℕ, imagQuadClassNumber d hd = 2 ^ R := by
  dsimp only [imagQuadClassNumber]
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  obtain ⟨_, _, hne3, heq3, _, _⟩ := imagQuad_discr_and_minkowskiNormBound hd hsq
  -- Enumerate the 15 squarefree integers in `[1, 22]`.
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 11 ∨
      d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 17 ∨ d = 19 ∨ d = 21 ∨ d = 22 := by
    have hnot4 : ¬ 4 ∣ d := fun h ↦ Nat.prime_two.not_isUnit (hsq 2 (by omega))
    have hnot9 : ¬ 9 ∣ d := fun h ↦ (by decide : Nat.Prime 3).not_isUnit (hsq 3 (by omega))
    omega
  refine minkowski_two_group_criterion fun P hP0 hP hPN_le ↦ ?_
  obtain ⟨q, hq, hq_mem, hPN⟩ := prime_ideal_absNorm_is_prime_pow hd hP0 hP
  have hq_le_B : q ≤ ⌊NumberField.minkowskiNormBound (ImagQuadField d)⌋₊ := by
    rcases hPN with h1 | h2
    · omega
    · have : q ≤ q ^ 2 := by nlinarith [hq.two_le]
      omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 1: B < 2
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 1)⌋₊ < 2 := by
      rw [(hne3 (Or.inl rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 1) (B := 2) (by norm_num)
    exact absurd hq.two_le (by omega)
  · -- d = 2: B < 2
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 2)⌋₊ < 2 := by
      rw [(hne3 (Or.inr rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 2) (B := 2) (by norm_num)
    exact absurd hq.two_le (by omega)
  · -- d = 3: B < 2
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 3)⌋₊ < 2 := by
      rw [(heq3 rfl).2]; exact floor_mul_sqrt_lt_of_sq (c := 2) (d := 3) (B := 2) (by norm_num)
    exact absurd hq.two_le (by omega)
  · -- d = 5: B < 3, q = 2 (ramified)
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 5)⌋₊ < 3 := by
      rw [(hne3 (Or.inl rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 5) (B := 3) (by norm_num)
    have hq2 : q = 2 := by have := hq.two_le; omega
    subst hq2
    exact prime_ideal_isPrincipal_of_ramified hd hq
      (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inl rfl))
      (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
  · -- d = 6: B < 4, q ∈ {2, 3} (both ramified)
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 6)⌋₊ < 4 := by
      rw [(hne3 (Or.inr rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 6) (B := 4) (by norm_num)
    have hq23 : q = 2 ∨ q = 3 := by have := hq.two_le; omega
    rcases hq23 with rfl | rfl
    · exact prime_ideal_isPrincipal_of_ramified hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inr rfl))
        (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_ramified hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inr rfl))
        (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
  · -- d = 7: B < 2
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 7)⌋₊ < 2 := by
      rw [(heq3 rfl).2]; exact floor_mul_sqrt_lt_of_sq (c := 2) (d := 7) (B := 2) (by norm_num)
    exact absurd hq.two_le (by omega)
  · -- d = 10: B < 5, q ∈ {2 (ramified), 3 (inert)}
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 10)⌋₊ < 5 := by
      rw [(hne3 (Or.inr rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 10) (B := 5) (by norm_num)
    have hq23 : q = 2 ∨ q = 3 := by
      have h2 := hq.two_le
      have hnot4 : q ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hq
      omega
    rcases hq23 with rfl | rfl
    · exact prime_ideal_isPrincipal_of_ramified hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inr rfl))
        (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_inert hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inr rfl))
        (by decide) hP0 hP hq_mem hPN
  · -- d = 11: B < 3, q = 2 (inert)
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 11)⌋₊ < 3 := by
      rw [(heq3 rfl).2]; exact floor_mul_sqrt_lt_of_sq (c := 2) (d := 11) (B := 3) (by norm_num)
    have hq2 : q = 2 := by have := hq.two_le; omega
    subst hq2
    exact prime_ideal_isPrincipal_of_inert hd hq
      (imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq rfl)
      (by decide) hP0 hP hq_mem hPN
  · -- d = 13: B < 5, q ∈ {2 (ramified), 3 (inert)}
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 13)⌋₊ < 5 := by
      rw [(hne3 (Or.inl rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 13) (B := 5) (by norm_num)
    have hq23 : q = 2 ∨ q = 3 := by
      have h2 := hq.two_le
      have hnot4 : q ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hq
      omega
    rcases hq23 with rfl | rfl
    · exact prime_ideal_isPrincipal_of_ramified hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inl rfl))
        (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_inert hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inl rfl))
        (by decide) hP0 hP hq_mem hPN
  · -- d = 14: B < 5, q ∈ {2 (ramified), 3 (split witness `⟨-5, 2⟩`, r = 2)}
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 14)⌋₊ < 5 := by
      rw [(hne3 (Or.inr rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 14) (B := 5) (by norm_num)
    have hq23 : q = 2 ∨ q = 3 := by
      have h2 := hq.two_le
      have hnot4 : q ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hq
      omega
    rcases hq23 with rfl | rfl
    · exact prime_ideal_isPrincipal_of_ramified hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inr rfl))
        (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_split_witness (r := 2) hd hq (by decide)
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inr rfl))
        ⟨-5, 2⟩ (by rw [QuadraticAlgebra.norm_def]; decide) (by decide) hP0 hP hq_mem hPN
  · -- d = 15: B < 3, q = 2 (split witness `⟨0, 1⟩`, r = 1)
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 15)⌋₊ < 3 := by
      rw [(heq3 rfl).2]; exact floor_mul_sqrt_lt_of_sq (c := 2) (d := 15) (B := 3) (by norm_num)
    have hq2 : q = 2 := by have := hq.two_le; omega
    subst hq2
    exact prime_ideal_isPrincipal_of_split_witness (r := 1) hd hq (by decide)
      (imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq rfl)
      ⟨0, 1⟩ (by rw [QuadraticAlgebra.norm_def]; decide) (by decide) hP0 hP hq_mem hPN
  · -- d = 17: B < 6, q ∈ {2 (ramified), 3 (split witness `⟨-8, 1⟩`, r = 2), 5 (inert)}
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 17)⌋₊ < 6 := by
      rw [(hne3 (Or.inl rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 17) (B := 6) (by norm_num)
    have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by
      have h2 := hq.two_le
      have hnot4 : q ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hq
      omega
    rcases hq235 with rfl | rfl | rfl
    · exact prime_ideal_isPrincipal_of_ramified hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inl rfl))
        (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_split_witness (r := 2) hd hq (by decide)
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inl rfl))
        ⟨-8, 1⟩ (by rw [QuadraticAlgebra.norm_def]; decide) (by decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_inert hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inl rfl))
        (by decide) hP0 hP hq_mem hPN
  · -- d = 19: B < 3, q = 2 (inert)
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 19)⌋₊ < 3 := by
      rw [(heq3 rfl).2]; exact floor_mul_sqrt_lt_of_sq (c := 2) (d := 19) (B := 3) (by norm_num)
    have hq2 : q = 2 := by have := hq.two_le; omega
    subst hq2
    exact prime_ideal_isPrincipal_of_inert hd hq
      (imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq rfl)
      (by decide) hP0 hP hq_mem hPN
  · -- d = 21: B < 6, q ∈ {2 (ramified), 3 (ramified), 5 (split witness `⟨2, 1⟩`, r = 1)}
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 21)⌋₊ < 6 := by
      rw [(hne3 (Or.inl rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 21) (B := 6) (by norm_num)
    have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by
      have h2 := hq.two_le
      have hnot4 : q ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hq
      omega
    rcases hq235 with rfl | rfl | rfl
    · exact prime_ideal_isPrincipal_of_ramified hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inl rfl))
        (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_ramified hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inl rfl))
        (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_split_witness (r := 1) hd hq (by decide)
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inl rfl))
        ⟨2, 1⟩ (by rw [QuadraticAlgebra.norm_def]; decide) (by decide) hP0 hP hq_mem hPN
  · -- d = 22: B < 6, q ∈ {2 (ramified), 3 (inert), 5 (inert)}
    have hB : ⌊NumberField.minkowskiNormBound (ImagQuadField 22)⌋₊ < 6 := by
      rw [(hne3 (Or.inr rfl)).2]; exact floor_mul_sqrt_lt_of_sq (c := 4) (d := 22) (B := 6) (by norm_num)
    have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by
      have h2 := hq.two_le
      have hnot4 : q ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hq
      omega
    rcases hq235 with rfl | rfl | rfl
    · exact prime_ideal_isPrincipal_of_ramified hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inr rfl))
        (by rw [QuadraticAlgebra.discr_def]; decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_inert hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inr rfl))
        (by decide) hP0 hP hq_mem hPN
    · exact prime_ideal_isPrincipal_of_inert hd hq
        (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq (Or.inr rfl))
        (by decide) hP0 hP hq_mem hPN

/-- For EVERY integer `1 ≤ d ≤ 22` (squarefree or not!), `imagQuadClassNumber d hd` is a power
of `2`. -/
theorem imagQuad_classNumber_eq_two_pow_of_le_22 {d : ℕ} (hd : 0 < d) (hd22 : d ≤ 22) :
    ∃ R : ℕ, imagQuadClassNumber d hd = 2 ^ R := by
  obtain ⟨d₀, f, hd₀, hf, hmul, hsq₀⟩ := Nat.sq_mul_squarefree_of_pos hd
  have hd_eq : d = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
  have hd₀_le22 : d₀ ≤ 22 := by
    have hf1 : 1 ≤ f ^ 2 := Nat.one_le_pow 2 f hf
    nlinarith
  have hh_eq : imagQuadClassNumber d hd = imagQuadClassNumber d₀ hd₀ := by
    have h1 := imagQuadClassNumber_mul_sq hd₀ hf
    simpa only [← hd_eq] using h1
  rw [hh_eq]
  exact imagQuad_classNumber_eq_two_pow_squarefree_le_22 hd₀ hsq₀ hd₀_le22

/-- **Unconditional Landmark Theorem (`23 ≤ d_A`)**: for EVERY odd perfect number `n` with
`P : OddPerfectParams n`, `5 ≤ P.α`, and `P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2` (`0 < d_A`),
we have **`23 ≤ d_A`** (whether or not `d_A` is squarefree!). -/
theorem opn_alpha_ge_five_dA_ge_23_unconditional {n d_A w : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hd_A : 0 < d_A)
    (heq : P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2) :
    23 ≤ d_A := by
  by_contra hlt
  have hle22 : d_A ≤ 22 := by omega
  obtain ⟨R, hR⟩ := imagQuad_classNumber_eq_two_pow_of_le_22 hd_A hle22
  exact (opn_alpha_ge_five_k_dvd_classNumber_dA P hα5 hd_A heq).2.2.2.2.2.2 R hR

/-- **Unconditional All-`α` Non-Euler Theorem (`23 ≤ d_q`)**: for EVERY odd perfect number `n`
(all `α ≥ 1`, including `α = 1`), every prime `q ∈ P.m.primeFactors` with `q % 4 = 1`, and
`q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w ^ 2` (`0 < d_q`), we have **`23 ≤ d_q`**. -/
theorem opn_non_euler_mod4_eq1_dq_ge_23_unconditional {n q d_q w : ℕ} (P : OddPerfectParams n)
    (hq_mem : q ∈ P.m.primeFactors) (hq4 : q % 4 = 1) (hd_q : 0 < d_q)
    (heq : q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w ^ 2) :
    23 ≤ d_q := by
  by_contra hlt
  have hle22 : d_q ≤ 22 := by omega
  obtain ⟨R, hR⟩ := imagQuad_classNumber_eq_two_pow_of_le_22 hd_q hle22
  have hdvd := opn_non_euler_mod4_eq1_dvd_classNumber P hq_mem hq4 hd_q heq
  rw [hR] at hdvd
  have hk_odd : Odd (2 * P.m.factorization q + 1) := ⟨P.m.factorization q, rfl⟩
  have hcop : Nat.Coprime (2 * P.m.factorization q + 1) (2 ^ R) :=
    (Nat.coprime_two_right.mpr hk_odd).pow_right R
  have hdvd1 : 2 * P.m.factorization q + 1 ∣ 1 := by
    have hg := Nat.dvd_gcd (dvd_refl _) hdvd
    rwa [hcop.gcd_eq_one] at hg
  have hle1 : 2 * P.m.factorization q + 1 ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hm_ne0 : P.m ≠ 0 := (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne'
  have he_pos : 0 < P.m.factorization q :=
    hq_prime.factorization_pos_of_dvd hm_ne0 (Nat.dvd_of_mem_primeFactors hq_mem)
  omega

/-- **Sharpness & Anti-Spoof Filter**:
1. `3 ^ 5 - 1 = 2 * 11 ^ 2` (with `h(-2) = 2 ^ R`): proves `Q % 4 = 1` / `5 ≤ Q` is SHARP
   (dropping `Q % 4 = 1` allows `d = 2 < 23`).
2. `5 ^ 3 - 1 = 31 * 2 ^ 2` with `3 ∣ h(-31)` (realizes `d = 31 ≥ 23`).
3. `13 ^ 3 - 1 = 61 * 6 ^ 2` with `3 ∣ h(-61)` (realizes `d = 61 ≥ 23`). -/
theorem imagQuad_sharpness_and_anti_spoof_filter :
    3 ^ 5 - 1 = 2 * 11 ^ 2 ∧
    (∃ R : ℕ, imagQuadClassNumber 2 (by decide) = 2 ^ R) ∧
    5 ^ 3 - 1 = 31 * 2 ^ 2 ∧
    3 ∣ imagQuadClassNumber 31 (by decide) ∧
    13 ^ 3 - 1 = 61 * 6 ^ 2 ∧
    3 ∣ imagQuadClassNumber 61 (by decide) := by
  refine ⟨by decide, imagQuad_classNumber_eq_two_pow_of_le_22 (by decide) (by decide),
    by decide, ?_, by decide, ?_⟩
  · exact (imagQuad_exact_order_and_k_dvd_classNumber (Q := 5) (k := 3) (d := 31) (w := 2)
      (by decide) (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)).2.1
  · exact (imagQuad_exact_order_and_k_dvd_classNumber (Q := 13) (k := 3) (d := 61) (w := 6)
      (by decide) (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)).2.1

end Strategy.Proofs
