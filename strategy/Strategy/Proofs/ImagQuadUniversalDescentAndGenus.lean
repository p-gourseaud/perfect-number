module

public import Mathlib.Data.Finset.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent
public import Strategy.Proofs.ImagQuadMinkowskiBounds

import Mathlib.Algebra.QuadraticAlgebra.Discriminant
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.NagellLjunggren

/-!
# Universal Imaginary-Quadratic Descent (`Q ≡ 3 (mod 4)`) & Gauss Genus Theory

Universal odd-base descent (`¬ (Q = 3 ∧ k = 5)`), pure-Mathlib Gauss genus theory
`2 ^ (t - 1) ∣ h(-d)` for squarefree `d > 0`, coupled growth `16 ^ (t - 1) * k ^ 4 < 69 * d₀ ^ 3`
(`< 2 * d₀ ^ 3` when `d₀ % 4 = 3`), and universal OPN bounds on 100% of non-Euler primes.
-/

public section

namespace Strategy.Proofs

open NumberField QuadraticAlgebra Finset ArithmeticFunction
open scoped nonZeroDivisors sigma Real

/-! ### Section 1 — Compact Private Helpers -/

private lemma quadAlg_norm_nonneg_ne3 {d : ℕ} (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) : 0 ≤ QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]; have : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
private lemma quadAlg_norm_nonneg_eq3 {c : ℕ} (hc : 0 < c) (z : QuadraticAlgebra ℤ (-(c : ℤ)) 1) : 0 ≤ QuadraticAlgebra.norm z := by
  have h4 := QuadraticAlgebra.four_mul_norm_eq z; rw [QuadraticAlgebra.discr_def, QuadraticAlgebra.trace_def] at h4
  have : (1 : ℤ) ≤ (c : ℤ) := by omega
  nlinarith [sq_nonneg (2 * z.re + 1 * z.im), sq_nonneg z.im]
private lemma imagQuad_absNorm_span_natCast' {d : ℕ} (hd : 0 < d) (q : ℕ) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    Ideal.absNorm (Ideal.span {(q : 𝓞 (ImagQuadField d))}) = q ^ 2 := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  rw [Ideal.absNorm_span_singleton, show (q : 𝓞 (ImagQuadField d)) = algebraMap ℤ _ (q : ℤ) by simp only [map_natCast],
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, QuadraticAlgebra.finrank_eq_two, Int.natAbs_pow, Int.natAbs_natCast]
private lemma binomial_even_shift_identity' {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (hrm : r ≤ m) :
    r * (2 * r - 1) * Nat.choose (2 * m + 1) (2 * r) = Nat.choose (2 * m + 1) 2 * Nat.choose (2 * m - 1) (2 * r - 2) := by
  set D := 2 * (2 * r - 2).factorial * (2 * m + 1 - 2 * r).factorial
  have hfac : (2 * r).factorial = 2 * r * (2 * r - 1) * (2 * r - 2).factorial := by
    conv_lhs => rw [show 2 * r = (2 * r - 2) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [show 2 * r - 2 + 1 + 1 = 2 * r by omega, show 2 * r - 2 + 1 = 2 * r - 1 by omega]; ring
  have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 2 * m + 1 by omega)
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show 2 * r - 2 ≤ 2 * m - 1 by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ 2 * m + 1 by omega)
  rw [show 2 * m - 1 - (2 * r - 2) = 2 * m + 1 - 2 * r by omega] at hc1
  rw [show 2 * m + 1 - 2 = 2 * m - 1 by omega, show Nat.factorial 2 = 2 by decide] at hc2
  refine Nat.mul_right_cancel (m := D) (by positivity) ?_; dsimp only [D]
  calc _ = Nat.choose (2 * m + 1) (2 * r) * (2 * r * (2 * r - 1) * (2 * r - 2).factorial) * (2 * m + 1 - 2 * r).factorial := by ring
    _ = (2 * m + 1).factorial := by rw [← hfac]; exact hc
    _ = Nat.choose (2 * m + 1) 2 * 2 * (Nat.choose (2 * m - 1) (2 * r - 2) * (2 * r - 2).factorial * (2 * m + 1 - 2 * r).factorial) := by rw [hc1, hc2]
    _ = _ := by ring
private lemma quadAlg_pow_re_odd' {d : ℤ} (a b : ℤ) (m : ℕ) :
    ((⟨a, b⟩ : QuadraticAlgebra ℤ (-d) 0) ^ (2 * m + 1)).re =
      a * ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j) : ℤ) * (a ^ 2) ^ (m - j) * (d * b ^ 2) ^ j := by
  have hrange2 : ∀ (f : ℕ → ℤ) (n : ℕ), ∑ i ∈ Finset.range (2 * n), f i = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := fun f n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
  have hω2 : (ω : QuadraticAlgebra ℤ (-d) 0) ^ 2 = ((-d : ℤ) : QuadraticAlgebra ℤ (-d) 0) := by ext <;> simp [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  have hre_sum : ∀ s (f : ℕ → QuadraticAlgebra ℤ (-d) 0), (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := fun s f ↦
    map_sum (AddMonoidHom.mk' (QuadraticAlgebra.re (R := ℤ) (a := -d) (b := 0)) QuadraticAlgebra.re_add) f s
  rw [show (⟨a, b⟩ : QuadraticAlgebra ℤ (-d) 0) = (b : QuadraticAlgebra ℤ (-d) 0) * ω + (a : QuadraticAlgebra ℤ (-d) 0) by ext <;> simp,
    add_pow, hre_sum, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hrange2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hωe : (ω : QuadraticAlgebra ℤ (-d) 0) ^ (2 * j) = (((-d) ^ j : ℤ) : QuadraticAlgebra ℤ (-d) 0) := by rw [pow_mul, hω2, ← Int.cast_pow]
  have hcast : ∀ k : ℕ, (k : QuadraticAlgebra ℤ (-d) 0) = ((k : ℤ) : QuadraticAlgebra ℤ (-d) 0) := fun k ↦ by push_cast; rfl
  have hodd : (((b : QuadraticAlgebra ℤ (-d) 0) * ω) ^ (2 * j + 1) * (a : QuadraticAlgebra ℤ (-d) 0) ^ (2 * m + 1 - (2 * j + 1)) *
      (Nat.choose (2 * m + 1) (2 * j + 1) : QuadraticAlgebra ℤ (-d) 0)).re = 0 := by
    rw [mul_pow, show (ω : QuadraticAlgebra ℤ (-d) 0) ^ (2 * j + 1) = ω ^ (2 * j) * ω from pow_succ _ _, hωe, ← Int.cast_pow, ← Int.cast_pow, hcast]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]; ring
  rw [hodd, add_zero, mul_pow, hωe, ← Int.cast_pow, ← Int.cast_pow, hcast]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id, mul_zero, add_zero]
  rw [show a ^ (2 * m + 1 - 2 * j) = a * (a ^ 2) ^ (m - j) by rw [show 2 * m + 1 - 2 * j = 2 * (m - j) + 1 by omega, pow_succ', pow_mul],
    show b ^ (2 * j) * (-d) ^ j = (-1 : ℤ) ^ j * (d * b ^ 2) ^ j by rw [pow_mul, mul_pow, show (-d : ℤ) = (-1 : ℤ) * d by ring, mul_pow]; ring]; ring
private lemma mod4_eq2_of_pow_odd_mod4_eq3 {Q k d w : ℕ} (hQ4 : Q % 4 = 3) (hk_odd : Odd k) (heq : Q ^ k = 1 + d * w ^ 2) : d % 4 = 2 := by
  have hQk4 : Q ^ k % 4 = 3 := by rcases hk_odd with ⟨u, rfl⟩; rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod Q 2, hQ4]; norm_num
  have hdw4 : (d * w ^ 2) % 4 = 2 := by omega
  have hw_odd : w % 2 = 1 := by by_contra h; rcases (show 2 ∣ w by omega) with ⟨t, rfl⟩; have : 4 ∣ d * (2 * t) ^ 2 := ⟨d * t ^ 2, by ring⟩; omega
  have hw2_4 : w ^ 2 % 4 = 1 := by rw [show w = 2 * (w / 2) + 1 by omega, show (2 * (w / 2) + 1) ^ 2 = 4 * ((w / 2) * (w / 2 + 1)) + 1 by ring]; omega
  rw [Nat.mul_mod, hw2_4, mul_one, Nat.mod_mod] at hdw4; exact hdw4
private lemma ge_23_of_odd_dvd_classNumber {k d : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hd : 0 < d) (hk_dvd : k ∣ imagQuadClassNumber d hd) : 23 ≤ d := by
  by_contra hlt; obtain ⟨R, hR⟩ := imagQuad_classNumber_eq_two_pow_of_le_22 hd (by omega); rw [hR] at hk_dvd
  have h1 : k ∣ 1 := by have hg := Nat.dvd_gcd (dvd_refl k) hk_dvd; rwa [((Nat.coprime_two_right.mpr hk_odd).pow_right R).gcd_eq_one] at hg
  have := Nat.le_of_dvd Nat.one_pos h1; omega

/-! ### Section 2 — Universal Descent for `Q % 4 = 3` and All-Odd Theorem -/

private lemma alt_binom_sum_ne_one_of_prime_pow_ge_five {s X p : ℕ} (hs : 1 ≤ s) (hp : p.Prime)
    (hpa : 5 ≤ p ^ (X.factorization p)) :
    ∑ j ∈ Finset.range (s + 1), (-1 : ℤ) ^ j * (Nat.choose (2 * s + 1) (2 * j) : ℤ) * (X : ℤ) ^ j ≠ 1 := by
  intro hS1; have hX0 : X ≠ 0 := fun h ↦ by subst h; simp at hpa
  have hlt5 : ∀ r, 2 ≤ r → 2 * r - 1 < 5 ^ (r - 1) := fun r hr ↦ Nat.le_induction (by norm_num)
    (fun k hk ih ↦ by rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; omega) r hr
  let f : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ j * (Nat.choose (2 * s + 1) (2 * j) : ℤ) * (X : ℤ) ^ j
  change ∑ j ∈ Finset.range (s + 1), f j = 1 at hS1
  have hsplit : ∑ j ∈ Finset.range s, f (j + 1) = 0 := by
    have hf0 : f 0 = 1 := by simp [f]
    rw [Finset.sum_range_succ', hf0] at hS1; omega
  rw [show s = (s - 1) + 1 by omega, Finset.sum_range_succ'] at hsplit
  set T₁ := Nat.choose (2 * s + 1) 2 * X; have hT₁_pos : 0 < T₁ := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pos_of_ne_zero hX0)
  have hT₁_eq : (T₁ : ℤ) = ∑ j ∈ Finset.range (s - 1), f (j + 2) := by
    have hf1 : f 1 = -(T₁ : ℤ) := by simp only [f, T₁, pow_one, mul_one, neg_one_mul, Nat.cast_mul]; ring
    rw [zero_add, hf1] at hsplit; linarith
  set v := T₁.factorization p
  have hdvd : ∀ j ∈ Finset.range (s - 1), ((p ^ (v + 1) : ℕ) : ℤ) ∣ f (j + 2) := fun j hj ↦ by
    have hj_lt := Finset.mem_range.mp hj; set r := j + 2; set Tr := Nat.choose (2 * s + 1) (2 * r) * X ^ r
    have hTr_pos : 0 < Tr := Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos (Nat.pos_of_ne_zero hX0) r)
    have hmul_id : r * (2 * r - 1) * Tr = T₁ * Nat.choose (2 * s - 1) (2 * r - 2) * X ^ (r - 1) := by
      have hXr : X ^ r = X * X ^ (r - 1) := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      dsimp only [Tr, T₁]; rw [hXr, show r * (2 * r - 1) * (Nat.choose (2 * s + 1) (2 * r) * (X * X ^ (r - 1))) =
        (r * (2 * r - 1) * Nat.choose (2 * s + 1) (2 * r)) * (X * X ^ (r - 1)) by ring, binomial_even_shift_identity' hs (by omega) (by omega)]; ring
    have hv_eq : r.factorization p + (2 * r - 1).factorization p + Tr.factorization p =
        v + (Nat.choose (2 * s - 1) (2 * r - 2)).factorization p + (r - 1) * X.factorization p := by
      have h := congrArg (fun n : ℕ ↦ n.factorization p) hmul_id
      rw [Nat.factorization_mul (Nat.mul_pos (by omega) (by omega)).ne' hTr_pos.ne', Nat.factorization_mul (by omega) (by omega),
        Nat.factorization_mul (Nat.mul_pos hT₁_pos (Nat.choose_pos (by omega))).ne' (pow_pos (Nat.pos_of_ne_zero hX0) (r - 1)).ne',
        Nat.factorization_mul hT₁_pos.ne' (Nat.choose_pos (by omega)).ne', Nat.factorization_pow] at h
      simpa only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, v] using h
    have hpow_le : p ^ (r.factorization p + (2 * r - 1).factorization p) ≤ 2 * r - 1 := by
      have hcop : Nat.Coprime r (2 * r - 1) := Nat.coprime_of_dvd fun t ht htr ht2 ↦
        ht.not_dvd_one ((show 2 * r - (2 * r - 1) = 1 by omega) ▸ Nat.dvd_sub (dvd_mul_of_dvd_right htr 2) ht2)
      rcases (show r.factorization p = 0 ∨ (2 * r - 1).factorization p = 0 by
        by_contra h; push Not at h
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_factorization_pos h.1) (Nat.dvd_of_factorization_pos h.2))) with h | h
      · rw [h, zero_add]; exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (2 * r - 1) p)
      · rw [h, add_zero]; exact (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd r p)).trans (by omega)
    have hv_lt : r.factorization p + (2 * r - 1).factorization p < (r - 1) * X.factorization p :=
      (Nat.pow_lt_pow_iff_right hp.one_lt).mp (calc _ ≤ 2 * r - 1 := hpow_le
        _ < 5 ^ (r - 1) := hlt5 r (by omega)
        _ ≤ (p ^ X.factorization p) ^ (r - 1) := Nat.pow_le_pow_left hpa (r - 1)
        _ = p ^ ((r - 1) * X.factorization p) := by rw [← pow_mul, mul_comm])
    exact Int.natCast_dvd.mpr ((show (f r).natAbs = Tr by simp only [f, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast, Tr]) ▸
      (hp.pow_dvd_iff_le_factorization hTr_pos.ne').mpr (by omega))
  have hle : v + 1 ≤ T₁.factorization p := (hp.pow_dvd_iff_le_factorization hT₁_pos.ne').mp (Int.natCast_dvd_natCast.mp (hT₁_eq ▸ Finset.dvd_sum hdvd)); omega
private lemma eq_two_or_six_of_mod4_eq2_of_prime_pow_lt_five {X : ℕ} (hX4 : X % 4 = 2)
    (hlt : ∀ p : ℕ, p.Prime → p ^ (X.factorization p) < 5) : X = 2 ∨ X = 6 := by
  have hX0 : X ≠ 0 := (by omega)
  set Y := X / 2
  have hpY : ∀ p : ℕ, p.Prime → p ∣ Y → p = 3 := fun p hp hpY ↦ by
    have hge1 : 1 ≤ X.factorization p := hp.factorization_pos_of_dvd hX0 (dvd_trans hpY ⟨2, by omega⟩)
    have hlt5 : p < 5 := lt_of_le_of_lt (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hge1) (hlt p hp)
    have hne2 : p ≠ 2 := fun h2 ↦ by subst h2; omega
    have hne4 : p ≠ 4 := fun h4 ↦ (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
    have := hp.two_le; omega
  by_cases hY1 : Y = 1
  · left; omega
  · right; rcases (hpY Y.minFac (Nat.minFac_prime hY1) (Nat.minFac_dvd Y) ▸ Nat.minFac_dvd Y : 3 ∣ Y) with ⟨Z, hZ⟩
    have hZ1 : Z = 1 := by
      by_contra hne
      rcases (hpY Z.minFac (Nat.minFac_prime hne) (dvd_trans (Nat.minFac_dvd Z) ⟨3, by rw [hZ, mul_comm]⟩) ▸ Nat.minFac_dvd Z : 3 ∣ Z) with ⟨W, rfl⟩
      have : 3 ^ 2 ≤ 3 ^ X.factorization 3 := Nat.pow_le_pow_right (by decide) ((Nat.prime_three.pow_dvd_iff_le_factorization hX0).mp ⟨2 * W, by omega⟩)
      have := hlt 3 Nat.prime_three; omega
    omega
private lemma quadAlg_odd_prime_pow_impossible_mod4_eq3 {Q r' q d₀ w₀ : ℕ} {γ : QuadraticAlgebra ℤ (-(d₀ : ℤ)) 0}
    (hQ3 : 3 ≤ Q) (hQ4 : Q % 4 = 3) (hr'_odd : Odd r') (hq : q.Prime) (hq_odd : Odd q)
    (hd₀ : 0 < d₀) (hne35 : ¬ (Q = 3 ∧ r' * q = 5)) (heq : Q ^ (r' * q) = 1 + d₀ * w₀ ^ 2)
    (hnorm : QuadraticAlgebra.norm γ = ((Q ^ r' : ℕ) : ℤ)) (hpow : γ ^ q = ⟨1, (w₀ : ℤ)⟩) : False := by
  rcases hq_odd with ⟨s, hq_eq⟩; have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hs1 : 1 ≤ s := by omega
  have hre_eq : γ.re * ∑ j ∈ Finset.range (s + 1), (-1 : ℤ) ^ j * (Nat.choose (2 * s + 1) (2 * j) : ℤ) * (γ.re ^ 2) ^ (s - j) * ((d₀ : ℤ) * γ.im ^ 2) ^ j = 1 := by
    have h := congrArg QuadraticAlgebra.re hpow; rwa [hq_eq, show γ = ⟨γ.re, γ.im⟩ from rfl, quadAlg_pow_re_odd' γ.re γ.im s] at h
  have ha_unit : γ.re = 1 ∨ γ.re = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_, hre_eq.symm⟩)
  have ha_sq : γ.re ^ 2 = 1 := by rcases ha_unit with h | h <;> rw [h] <;> norm_num
  set Q' := Q ^ r'; have hr'_pos : 0 < r' := by rcases hr'_odd with ⟨u, rfl⟩; omega
  have hQ'3 : 3 ≤ Q' := le_trans hQ3 (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < Q) hr'_pos)
  have hQ'4 : Q' % 4 = 3 := by rcases hr'_odd with ⟨u, rfl⟩; dsimp only [Q']; rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod Q 2, hQ4]; norm_num
  set X := Q' - 1
  have hX_eq : (d₀ : ℤ) * γ.im ^ 2 = (X : ℤ) := by
    rw [QuadraticAlgebra.norm_def] at hnorm; have hXZ : (X : ℤ) = (Q' : ℤ) - 1 := by omega
    linarith
  let f : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ j * (Nat.choose (2 * s + 1) (2 * j) : ℤ) * (X : ℤ) ^ j
  have hsum_eq : γ.re * ∑ j ∈ Finset.range (s + 1), f j = 1 := by
    rwa [show ∑ j ∈ Finset.range (s + 1), (-1 : ℤ) ^ j * (Nat.choose (2 * s + 1) (2 * j) : ℤ) * (γ.re ^ 2) ^ (s - j) * ((d₀ : ℤ) * γ.im ^ 2) ^ j =
      ∑ j ∈ Finset.range (s + 1), f j from Finset.sum_congr rfl fun _ _ ↦ by dsimp only [f]; rw [ha_sq, one_pow, mul_one, hX_eq]] at hre_eq
  rcases ha_unit with hre1 | hren1
  · rw [hre1, one_mul] at hsum_eq
    by_cases hdom : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ^ (X.factorization p)
    · rcases hdom with ⟨p, hp, hpa⟩; exact alt_binom_sum_ne_one_of_prime_pow_ge_five hs1 hp hpa hsum_eq
    · push Not at hdom; have hX26 := eq_two_or_six_of_mod4_eq2_of_prime_pow_lt_five (by omega) hdom
      have hr'1 : r' = 1 := by by_contra hne; have := (Nat.pow_le_pow_left hQ3 2).trans (Nat.pow_le_pow_right (by omega : 0 < Q) (by omega : 2 ≤ r')); omega
      have hQ'eq : Q' = Q := by dsimp only [Q']; rw [hr'1, pow_one]
      have hQ_eq : Q = X + 1 := by omega
      have hd₀_eq : d₀ = X := by
        have hX_nat : d₀ * γ.im.natAbs ^ 2 = X := Int.natCast_inj.mp (by push_cast; rw [sq_abs]; exact hX_eq)
        have hX_le6 : X ≤ 6 := by omega
        have him1 : γ.im.natAbs = 1 := by
          have : γ.im.natAbs ≤ 2 := by nlinarith
          by_contra hne; rcases (show γ.im.natAbs = 0 ∨ γ.im.natAbs = 2 by omega) with h | h <;> rw [h] at hX_nat <;> omega
        rw [him1] at hX_nat; omega
      rcases hX26 with hX2 | hX6
      · rw [hQ_eq, hX2, hr'1, one_mul, hq_eq, hd₀_eq, hX2] at heq
        have hsig : σ 1 (3 ^ (2 * s)) = w₀ ^ 2 := by
          have h2 : 1 + 2 * σ 1 (3 ^ (2 * s)) = 1 + 2 * w₀ ^ 2 := by simpa only [← heq] using one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * s)
          omega
        rcases sq_sigma_three_pow_even_iff.mp hsig with ⟨hs0, _⟩ | ⟨hs2, _⟩
        · omega
        · exact hne35 ⟨by omega, by rw [hr'1, hq_eq, hs2]; rfl⟩
      · rw [hQ_eq, hX6, hr'1, one_mul, hd₀_eq, hX6] at heq
        have hsig : σ 1 (7 ^ (q - 1)) = w₀ ^ 2 := by
          have h1 := one_add_pred_mul_sigma_one_prime_pow (by decide : Nat.Prime 7) (q - 1); rw [show q - 1 + 1 = q by omega, heq] at h1; omega
        exact no_sq_sigma_prime_pow_even_of_prime_ge_five (by decide) (by decide) ⟨s, hq_eq⟩ hq3 hsig
  · have hf0 : f 0 = 1 := by simp [f]
    rw [hren1, neg_one_mul, Finset.sum_range_succ', hf0] at hsum_eq
    have hdvd : (q : ℤ) ∣ ∑ j ∈ Finset.range s, f (j + 1) := Finset.dvd_sum fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj; dsimp only [f]; rw [← hq_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hq.dvd_choose_self (by omega) (by omega))) _) _
    have hq_dvd2 : q ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mp ((show ∑ j ∈ Finset.range s, f (j + 1) = -2 by omega) ▸ hdvd))
    have := Nat.le_of_dvd (by decide) hq_dvd2; omega
private lemma imagQuad_exists_classGroup_orderOf_eq_mod4_eq3_squarefree {Q k d₀ w₀ : ℕ}
    (hQ3 : 3 ≤ Q) (hQ4 : Q % 4 = 3) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hd₀ : 0 < d₀) (hsq₀ : Squarefree d₀) (hne35 : ¬ (Q = 3 ∧ k = 5)) (heq : Q ^ k = 1 + d₀ * w₀ ^ 2) :
    letI : Fact (¬ IsSquare (-(d₀ : ℚ))) := ⟨not_isSquare_neg_natCast hd₀⟩
    ∃ C : ClassGroup (𝓞 (ImagQuadField d₀)), orderOf C = k := by
  let : Fact (¬ IsSquare (-(d₀ : ℚ))) := ⟨not_isSquare_neg_natCast hd₀⟩
  let e := imagQuad_ringOfIntegersEquiv_mod4_ne3 hd₀ hsq₀ (Or.inr (mod4_eq2_of_pow_odd_mod4_eq3 hQ4 hk_odd heq))
  let x : QuadraticAlgebra ℤ (-(d₀ : ℤ)) 0 := ⟨1, (w₀ : ℤ)⟩; let y : QuadraticAlgebra ℤ (-(d₀ : ℤ)) 0 := ⟨1, -(w₀ : ℤ)⟩
  have hxy : x * y = (Q : QuadraticAlgebra ℤ (-(d₀ : ℤ)) 0) ^ k := by
    have hZ : ((Q : ℤ) ^ k) = 1 + (d₀ : ℤ) * (w₀ : ℤ) ^ 2 := by exact_mod_cast heq
    rw [show (Q : QuadraticAlgebra ℤ (-(d₀ : ℤ)) 0) ^ k = (((Q : ℤ) ^ k : ℤ) : QuadraticAlgebra ℤ (-(d₀ : ℤ)) 0) by push_cast; rfl]
    ext
    · simp only [x, y, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, Int.cast_id]; linarith
    · simp only [x, y, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast]; ring
  let xO := e.symm x; let yO := e.symm y; let J : Ideal (𝓞 (ImagQuadField d₀)) := Ideal.span {(Q : 𝓞 (ImagQuadField d₀)), xO}
  have hJk : J ^ k = Ideal.span {xO} := ideal_pow_eq_span_of_coprime_sum_two (x := xO) (y := yO) (Nat.odd_iff.mpr (by omega)) (by omega)
    (e.injective (by simpa only [xO, yO, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply] using hxy))
    (e.injective (by simpa only [xO, yO, map_add, map_ofNat, RingEquiv.apply_symm_apply] using (show x + y = 2 by ext <;> simp [x, y])))
  have hJ0 : J ≠ 0 := fun h0 ↦ by
    have : Q = 0 := Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (show (Q : 𝓞 (ImagQuadField d₀)) ∈ (⊥ : Ideal (𝓞 (ImagQuadField d₀))) by
      rw [← Ideal.zero_eq_bot, ← h0]; exact Ideal.subset_span (Set.mem_insert _ _))); omega
  let J0 : (Ideal (𝓞 (ImagQuadField d₀)))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩; let C := ClassGroup.mk0 J0
  have hr_dvd : orderOf C ∣ k := orderOf_dvd_of_pow_eq_one (by change ClassGroup.mk0 J0 ^ k = 1; rw [← map_pow, ClassGroup.mk0_eq_one_iff]; exact ⟨xO, hJk⟩)
  refine ⟨C, ?_⟩; by_contra hne; rcases hr_dvd with ⟨m, hm_eq⟩; set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime fun h1 ↦ hne (by rw [h1, mul_one] at hm_eq; exact hm_eq.symm)
  rcases Nat.minFac_dvd m with ⟨t, ht_eq⟩; set r' := orderOf C * t
  have hk_split : k = r' * q := by dsimp only [r']; rw [hm_eq, ht_eq]; ring
  have hq_odd : Odd q := (Nat.even_or_odd q).resolve_left fun h ↦ (Nat.not_even_iff_odd.mpr hk_odd) (hk_split ▸ h.mul_left r')
  have hr'_odd : Odd r' := (Nat.even_or_odd r').resolve_left fun h ↦ (Nat.not_even_iff_odd.mpr hk_odd) (hk_split ▸ h.mul_right q)
  obtain ⟨γ₀O, hγ₀O⟩ := (ClassGroup.mk0_eq_one_iff _).mp (show ClassGroup.mk0 (J0 ^ r') = 1 by rw [map_pow]; change C ^ (orderOf C * t) = 1; rw [pow_mul, pow_orderOf_eq_one, one_pow])
  obtain ⟨uO, huO⟩ := Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {γ₀O ^ q} = Ideal.span {xO} by rw [← Ideal.span_singleton_pow]; have hJr : J ^ r' = Ideal.span {γ₀O} := hγ₀O; rw [← hJr, ← pow_mul, ← hk_split, hJk])
  obtain ⟨γ, hγq⟩ := quadAlg_units_absorb_odd_pow_mod4_ne3 hd₀ hq_odd
    (show (e γ₀O) ^ q * (Units.map e.toMonoidHom uO : QuadraticAlgebra ℤ (-(d₀ : ℤ)) 0) = ⟨1, (w₀ : ℤ)⟩ by
      have h := congrArg e huO; simp only [map_mul, map_pow, xO, RingEquiv.apply_symm_apply] at h; exact h)
  have hnorm_γ : QuadraticAlgebra.norm γ = ((Q ^ r' : ℕ) : ℤ) := by
    have hpow_norm : (QuadraticAlgebra.norm γ) ^ q = ((Q ^ r' : ℕ) : ℤ) ^ q := by
      rw [← map_pow, hγq, QuadraticAlgebra.norm_def]; have hZ : ((Q : ℤ) ^ k) = 1 + (d₀ : ℤ) * (w₀ : ℤ) ^ 2 := by exact_mod_cast heq
      rw [Nat.cast_pow, ← pow_mul, ← hk_split]; linarith
    have habs : (QuadraticAlgebra.norm γ).natAbs = Q ^ r' := Nat.pow_left_injective hq.ne_zero (by
      have h := congrArg Int.natAbs hpow_norm; rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at h; exact h)
    rw [← Int.natAbs_of_nonneg (quadAlg_norm_nonneg_ne3 γ), habs]
  exact quadAlg_odd_prime_pow_impossible_mod4_eq3 hQ3 hQ4 hr'_odd hq hq_odd hd₀ (by rwa [← hk_split]) (by rwa [← hk_split]) hnorm_γ hγq

/-- **Universal odd-base class-group descent**: for ALL odd `Q ≥ 3`, odd `k ≥ 3`, `d > 0`
with `¬ (Q = 3 ∧ k = 5)` and `Q ^ k = 1 + d * w ^ 2`, `ClassGroup (𝓞 (ImagQuadField d))` has an
element of exact order `k`, hence `k ∣ h(-d)`, `¬ Nat.Coprime k h(-d)`, and `k ≤ h(-d)`. -/
theorem imagQuad_exact_order_and_k_dvd_classNumber_all_odd {Q k d w : ℕ}
    (hQ3 : 3 ≤ Q) (hQ_odd : Odd Q) (hk_odd : Odd k) (hk3 : 3 ≤ k) (hd : 0 < d) (hne35 : ¬ (Q = 3 ∧ k = 5)) (heq : Q ^ k = 1 + d * w ^ 2) :
    (letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; ∃ C : ClassGroup (𝓞 (ImagQuadField d)), orderOf C = k) ∧
    k ∣ imagQuadClassNumber d hd ∧ ¬ Nat.Coprime k (imagQuadClassNumber d hd) ∧ k ≤ imagQuadClassNumber d hd := by
  rcases (show Q % 4 = 1 ∨ Q % 4 = 3 by rcases hQ_odd with ⟨u, rfl⟩; omega) with hQ1 | hQ3'
  · exact imagQuad_exact_order_and_k_dvd_classNumber (by omega) hQ1 hk_odd hk3 hd heq
  · have hex : letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; ∃ C : ClassGroup (𝓞 (ImagQuadField d)), orderOf C = k := by
      obtain ⟨d₀, f, hd₀, hf, hmul, hsq₀⟩ := Nat.sq_mul_squarefree_of_pos hd; have hd_eq : d = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
      let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; let : Fact (¬ IsSquare (-(d₀ : ℚ))) := ⟨not_isSquare_neg_natCast hd₀⟩
      obtain ⟨C₀, hC₀⟩ := imagQuad_exists_classGroup_orderOf_eq_mod4_eq3_squarefree (w₀ := f * w) hQ3 hQ3' hk_odd hk3 hd₀ hsq₀ hne35 (by rw [heq, hd_eq]; ring)
      let eK : ImagQuadField d ≃ₐ[ℚ] ImagQuadField d₀ := (QuadraticAlgebra.changeGeneratorEquiv (-((d₀ * f ^ 2 : ℕ) : ℚ)) 0 1 0 (by simp [hd_eq]) (by simp)).trans (imagQuadField_mul_sq_algEquiv (d₀ := d₀) hf)
      exact ⟨(ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv eK.toRingEquiv)).symm C₀, by rw [MulEquiv.orderOf_eq, hC₀]⟩
    have hdvd : k ∣ imagQuadClassNumber d hd := by
      dsimp only [imagQuadClassNumber]; let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
      obtain ⟨C, hC⟩ := hex; rw [← hC]; exact orderOf_dvd_card
    refine ⟨hex, hdvd, fun hcop ↦ ?_, Nat.le_of_dvd (imagQuadClassNumber_pos hd) hdvd⟩
    have h1 : k ∣ 1 := by have hg := Nat.dvd_gcd (dvd_refl k) hdvd; rwa [hcop.gcd_eq_one] at hg
    have := Nat.le_of_dvd Nat.one_pos h1; omega

/-! ### Section 3 — Pure-Mathlib Gauss Genus Theory (`2 ^ (t - 1) ∣ h(-d)`) -/

/-- The finite set of rational primes ramified in `ℚ(√(-d))` (for squarefree `d > 0`). -/
@[expose] def imagQuadRamifiedPrimes (d : ℕ) : Finset ℕ := if d % 4 = 1 then insert 2 d.primeFactors else d.primeFactors

private lemma ideal_sq_le_span_of_mul_mem {R : Type*} [CommRing R] {a b : R} (hb : b * b ∈ Ideal.span {a}) :
    (Ideal.span {a, b}) ^ 2 ≤ Ideal.span {a} := by
  rw [sq, Ideal.span_mul_span, Ideal.span_le]; rintro z ⟨x, hx, y, hy, rfl⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hx2
  · exact Ideal.mul_mem_right y _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Set.mem_singleton_iff.mp hx2]; rcases Set.mem_insert_iff.mp hy with rfl | hy2
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Set.mem_singleton_iff.mp hy2]; exact hb
private lemma ideal_sq_eq_span_of_sq_eq_neg_nat {R : Type*} [CommRing R] {d q : ℕ}
    (hsq : Squarefree d) (hq : q.Prime) (hqd : q ∣ d) {η : R} (hη : η * η = -((d : ℕ) : R)) :
    (Ideal.span {(q : R), η}) ^ 2 = Ideal.span {(q : R)} := by
  have hqd_eq : q * (d / q) = d := Nat.mul_div_cancel' hqd
  apply le_antisymm (ideal_sq_le_span_of_mul_mem (by rw [hη, ← hqd_eq, Nat.cast_mul, show -((q : R) * ((d / q : ℕ) : R)) = (q : R) * -((d / q : ℕ) : R) by ring]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
  rw [Ideal.span_singleton_le_iff_mem, sq]
  have hcop : Nat.Coprime q (d / q) := Nat.coprime_of_dvd fun r hr hrq hrd ↦ by
    rcases (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq with rfl; exact hq.not_isUnit (hsq r (hqd_eq ▸ mul_dvd_mul_left r hrd))
  have hq_eq : (q : R) = ((q : R) * (q : R)) * (Nat.gcdA q (d / q) : R) + (-(η * η)) * (Nat.gcdB q (d / q) : R) := by
    have hb := Nat.gcd_eq_gcd_ab q (d / q); rw [hcop.gcd_eq_one, Nat.cast_one] at hb
    have h2 := congrArg ((q : R) * ·) (show (1 : R) = (q : R) * (Nat.gcdA q (d / q) : R) + ((d / q : ℕ) : R) * (Nat.gcdB q (d / q) : R) by
      simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := R)) hb)
    rwa [mul_one, mul_add, ← mul_assoc, ← mul_assoc, show (q : R) * ((d / q : ℕ) : R) = -(η * η) by rw [← Nat.cast_mul, hqd_eq, hη, neg_neg]] at h2
  have hqm : (q : R) ∈ Ideal.span {(q : R), η} := Ideal.subset_span (Set.mem_insert _ _)
  have hηm : η ∈ Ideal.span {(q : R), η} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmem : ((q : R) * (q : R)) * (Nat.gcdA q (d / q) : R) + (-(η * η)) * (Nat.gcdB q (d / q) : R) ∈ Ideal.span {(q : R), η} * Ideal.span {(q : R), η} :=
    Submodule.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hqm hqm)) (Ideal.mul_mem_right _ _ (Submodule.neg_mem _ (Ideal.mul_mem_mul hηm hηm)))
  rwa [← hq_eq] at hmem
private lemma ideal_sq_eq_span_two_mod4_eq1 {d : ℕ} (hd4 : d % 4 = 1) :
    (Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω}) ^ 2 = Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0)} := by
  have h1ω_sq : ((1 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) + ω) * (1 + ω) = (2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * ⟨-2 * ((d / 4 : ℕ) : ℤ), 1⟩ := by
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; omega
    · simp [QuadraticAlgebra.im_mul]
  apply le_antisymm (ideal_sq_le_span_of_mul_mem (by rw [h1ω_sq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
  rw [Ideal.span_singleton_le_iff_mem, sq]
  have h2_id : (2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) = 2 * (1 + ω) - (1 + ω) * (1 + ω) - ((d / 4 : ℕ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (2 * 2) := by
    ext
    · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]; omega
    · simp [QuadraticAlgebra.im_mul]
  have h2m : (2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ∈ Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω} := Ideal.subset_span (Set.mem_insert _ _)
  have h1m : (1 + ω : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ∈ Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmem : (2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (1 + ω) - (1 + ω) * (1 + ω) - ((d / 4 : ℕ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (2 * 2) ∈
      Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω} * Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω} :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Ideal.mul_mem_mul h2m h1m) (Ideal.mul_mem_mul h1m h1m)) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2m h2m))
  rwa [← h2_id] at hmem
private lemma genus_reduce_mul_eq {d c u v : ℕ} {A : Finset ℕ} (hsq : Squarefree d)
    (hsub : A ⊆ d.primeFactors) (heq : u ^ 2 + d * v ^ 2 = c * ∏ q ∈ A, q) :
    ∃ u₀ : ℕ, (∏ q ∈ A, q) * u₀ ^ 2 + (∏ q ∈ d.primeFactors \ A, q) * v ^ 2 = c ∧
      (∏ q ∈ A, q) * (∏ q ∈ d.primeFactors \ A, q) = d ∧
      (d % 2 = 1 → (∏ q ∈ A, q) % 2 = 1 ∧ (∏ q ∈ d.primeFactors \ A, q) % 2 = 1) := by
  set mA := ∏ q ∈ A, q; set mB := ∏ q ∈ d.primeFactors \ A, q
  have hAB : mA * mB = d := by rw [mul_comm, Finset.prod_sdiff hsub, Nat.prod_primeFactors_of_squarefree hsq]
  have hmA_pos : 0 < mA := Nat.pos_of_ne_zero fun h0 ↦ hsq.ne_zero (by rw [← hAB, h0, zero_mul])
  have hmA_sq : Squarefree mA := hsq.squarefree_of_dvd ⟨mB, hAB.symm⟩
  have hmA_dvd_u2 : mA ∣ u ^ 2 := (Nat.dvd_add_iff_left (dvd_mul_right mA (mB * v ^ 2))).mpr
    (by rw [show u ^ 2 + mA * (mB * v ^ 2) = mA * c by rw [← mul_assoc, hAB]; linarith]; exact dvd_mul_right mA c)
  have hmA_dvd_u : mA ∣ u := by
    by_cases hu0 : u = 0
    · subst hu0; exact dvd_zero mA
    · rw [← Nat.factorization_le_iff_dvd hmA_sq.ne_zero hu0]; intro p; by_cases hp : p.Prime
      · have hle2 := (Nat.factorization_le_iff_dvd hmA_sq.ne_zero (pow_ne_zero 2 hu0)).mpr hmA_dvd_u2 p
        rw [Nat.factorization_pow] at hle2; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hle2
        have hm1 : mA.factorization p ≤ 1 := by by_contra h2; exact hp.not_isUnit (hmA_sq p (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hmA_sq.ne_zero).mpr (by omega)))
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime mA hp]; exact Nat.zero_le _
  rcases hmA_dvd_u with ⟨u₀, hu₀⟩
  refine ⟨u₀, Nat.mul_left_cancel hmA_pos (by calc _ = (mA * u₀) ^ 2 + (mA * mB) * v ^ 2 := by ring
    _ = mA * c := by rw [← hu₀, hAB, heq]; ring), hAB, fun hd2 ↦
    ⟨by by_contra h; have : 2 ∣ d := dvd_trans (by omega : 2 ∣ mA) ⟨mB, hAB.symm⟩; omega,
     by by_contra h; have : 2 ∣ d := dvd_trans (by omega : 2 ∣ mB) ⟨mA, by rw [mul_comm, hAB]⟩; omega⟩⟩
private lemma genus_eq_empty_or_all {d : ℕ} {A : Finset ℕ} (hsub : A ⊆ d.primeFactors)
    (h1 : ∏ q ∈ A, q = 1 ∨ ∏ q ∈ d.primeFactors \ A, q = 1) : A = ∅ ∨ A = d.primeFactors := by
  have hempty : ∀ B ⊆ d.primeFactors, ∏ q ∈ B, q = 1 → B = ∅ := fun B hB hB1 ↦ by
    by_contra hne; obtain ⟨q, hqB⟩ := Finset.ne_empty_iff_nonempty.mp hne
    exact (Nat.prime_of_mem_primeFactors (hB hqB)).not_dvd_one (hB1 ▸ Finset.dvd_prod_of_mem _ hqB)
  rcases h1 with hA | hB
  · exact Or.inl (hempty A hsub hA)
  · exact Or.inr (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp (hempty _ Finset.sdiff_subset hB)))
private lemma genus_kernel_norm_classification_ne3 {d : ℕ} {A : Finset ℕ} (hd1 : 1 < d) (hsq : Squarefree d)
    (hsub : A ⊆ imagQuadRamifiedPrimes d) (α : QuadraticAlgebra ℤ (-(d : ℤ)) 0)
    (hnorm : QuadraticAlgebra.norm α = ((∏ q ∈ A, q : ℕ) : ℤ)) : A = ∅ ∨ A = d.primeFactors := by
  have heq : α.re.natAbs ^ 2 + d * α.im.natAbs ^ 2 = ∏ q ∈ A, q := by
    rw [QuadraticAlgebra.norm_def] at hnorm
    exact Int.natCast_inj.mp (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]; linarith)
  by_cases hcase : d % 4 = 1 ∧ 2 ∈ A
  · exfalso; set A' := A.erase 2
    have hsub' : A' ⊆ d.primeFactors := fun q hq ↦ by
      have hmem := hsub (Finset.mem_of_mem_erase hq); simp only [imagQuadRamifiedPrimes, hcase.1, ↓reduceIte, Finset.mem_insert] at hmem
      exact hmem.resolve_left (Finset.ne_of_mem_erase hq)
    obtain ⟨x₀, hred, hAB, hodd'⟩ := genus_reduce_mul_eq (c := 2) hsq hsub' (by rw [heq, ← Finset.mul_prod_erase A (fun q ↦ q) hcase.2])
    have hodd := hodd' (by omega); set mA' := ∏ q ∈ A', q; set mB' := ∏ q ∈ d.primeFactors \ A', q
    have hno0 : ∀ a z : ℕ, a % 2 = 1 → a * z ^ 2 ≠ 2 := fun a z ha h ↦ by
      have ha1 : a = 1 := by have := Nat.le_of_dvd (by decide) ⟨z ^ 2, h.symm⟩; omega
      rw [ha1, one_mul] at h; rcases (show z ≤ 1 ∨ 2 ≤ z by omega) with hz | hz <;> have := Nat.pow_le_pow_left hz 2 <;> omega
    have hx1 : 1 ≤ x₀ ^ 2 := Nat.one_le_pow 2 x₀ (Nat.pos_of_ne_zero fun h0 ↦ hno0 mB' α.im.natAbs hodd.2 (by rw [h0] at hred; simpa using hred))
    have hy1 : 1 ≤ α.im.natAbs ^ 2 := Nat.one_le_pow 2 _ (Nat.pos_of_ne_zero fun h0 ↦ hno0 mA' x₀ hodd.1 (by rw [h0] at hred; simpa using hred))
    have hsum : mA' + mB' ≤ 2 := by nlinarith
    have : mA' = 1 ∧ mB' = 1 := by omega
    rw [this.1, this.2] at hAB; omega
  · have hsub' : A ⊆ d.primeFactors := fun q hq ↦ by
      have hmem := hsub hq; dsimp only [imagQuadRamifiedPrimes] at hmem; split_ifs at hmem with h1
      · exact (Finset.mem_insert.mp hmem).resolve_left fun h2 ↦ hcase ⟨h1, h2 ▸ hq⟩
      · exact hmem
    obtain ⟨x₀, hred, _, _⟩ := genus_reduce_mul_eq (c := 1) hsq hsub' (by rw [one_mul]; exact heq)
    exact genus_eq_empty_or_all hsub' (by
      rcases (show (∏ q ∈ A, q) * x₀ ^ 2 = 1 ∨ (∏ q ∈ d.primeFactors \ A, q) * α.im.natAbs ^ 2 = 1 by omega) with h | h
      · exact Or.inl (Nat.eq_one_of_mul_eq_one_right h)
      · exact Or.inr (Nat.eq_one_of_mul_eq_one_right h))
private lemma genus_kernel_norm_classification_eq3 {d : ℕ} {A : Finset ℕ} (hsq : Squarefree d)
    (hd3 : d % 4 = 3) (hsub : A ⊆ imagQuadRamifiedPrimes d) (α : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1)
    (hnorm : QuadraticAlgebra.norm α = ((∏ q ∈ A, q : ℕ) : ℤ)) : A = ∅ ∨ A = d.primeFactors := by
  have hsub' : A ⊆ d.primeFactors := by simpa only [imagQuadRamifiedPrimes, show ¬ d % 4 = 1 by omega, ↓reduceIte] using hsub
  have h4 := QuadraticAlgebra.four_mul_norm_eq α; rw [hnorm, QuadraticAlgebra.discr_def, QuadraticAlgebra.trace_def] at h4
  have hc4 : (4 : ℤ) * (((d + 1) / 4 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
  have heq4 : (2 * α.re + α.im).natAbs ^ 2 + d * α.im.natAbs ^ 2 = 4 * ∏ q ∈ A, q :=
    Int.natCast_inj.mp (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]; nlinarith)
  obtain ⟨u₀, hred, _, hodd'⟩ := genus_reduce_mul_eq (c := 4) hsq hsub' heq4
  have hodd := hodd' (by omega); set mA := ∏ q ∈ A, q; set mB := ∏ q ∈ d.primeFactors \ A, q
  refine genus_eq_empty_or_all hsub' ?_; by_contra h
  have h3A : 3 ≤ mA := (by omega); have h3B : 3 ≤ mB := (by omega)
  have hu_le : u₀ ≤ 1 := (by nlinarith); have hv_le : α.im.natAbs ≤ 1 := (by nlinarith)
  rcases (show u₀ = 0 ∨ u₀ = 1 by omega) with hu | hu <;> rcases (show α.im.natAbs = 0 ∨ α.im.natAbs = 1 by omega) with hv | hv <;> rw [hu, hv] at hred <;> omega
private lemma genus_lift_ramified_ideals {d : ℕ} {a b : ℤ} {S : Finset ℕ} (hd : 0 < d) [Fact (¬ IsSquare (-(d : ℚ)))]
    (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b) (hnn : ∀ z : QuadraticAlgebra ℤ a b, 0 ≤ QuadraticAlgebra.norm z)
    (hJ : ∀ q : S, ∃ J : Ideal (QuadraticAlgebra ℤ a b), J ^ 2 = Ideal.span {(q.1 : QuadraticAlgebra ℤ a b)})
    (hclass : ∀ A ⊆ S, ∀ α : QuadraticAlgebra ℤ a b, QuadraticAlgebra.norm α = ((∏ q ∈ A, q : ℕ) : ℤ) → A = ∅ ∨ A = d.primeFactors) :
    ∃ I : ↥S → Ideal (𝓞 (ImagQuadField d)), (∀ q : S, (I q) ^ 2 = Ideal.span {(q.1 : 𝓞 (ImagQuadField d))}) ∧
      ∀ F : Finset ↥S, Submodule.IsPrincipal (∏ q ∈ F, I q) →
        F.map ⟨Subtype.val, Subtype.val_injective⟩ = ∅ ∨ F.map ⟨Subtype.val, Subtype.val_injective⟩ = d.primeFactors := by
  choose J hJsq using hJ
  refine ⟨fun q ↦ (J q).map e.symm.toRingHom, fun q ↦ by
    rw [← Ideal.map_pow, hJsq q, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast], fun F ⟨αO, hαO⟩ ↦ ?_⟩
  set A := F.map ⟨Subtype.val, Subtype.val_injective⟩
  have hnorm_I : ∀ q : S, Ideal.absNorm ((J q).map e.symm.toRingHom) = q.1 := fun q ↦
    Nat.pow_left_injective (by decide : 2 ≠ 0) (by dsimp only; rw [← map_pow, ← Ideal.map_pow, hJsq q,
      Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast, imagQuad_absNorm_span_natCast' hd q.1])
  have hN_lhs : Ideal.absNorm (Ideal.span {αO}) = (QuadraticAlgebra.norm (e αO)).natAbs := by
    rw [Ideal.absNorm_span_singleton, (Algebra.norm_eq_of_algEquiv e.toIntAlgEquiv αO).symm]; exact congrArg Int.natAbs (Algebra.norm_quadraticAlgebra_apply (e αO))
  have hN_rhs : Ideal.absNorm (∏ q ∈ F, (J q).map e.symm.toRingHom) = ∏ q ∈ A, q := by
    rw [map_prod, Finset.prod_congr rfl fun q _ ↦ hnorm_I q]; exact (Finset.prod_map F ⟨Subtype.val, Subtype.val_injective⟩ id).symm
  exact hclass A (fun x hx ↦ by rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩; exact q.2) (e αO)
    (by rw [← Int.natAbs_of_nonneg (hnn (e αO)), ← hN_lhs, ← (show (∏ q ∈ F, (J q).map e.symm.toRingHom) = Ideal.span {αO} from hαO), hN_rhs])

/-- **Pure-Mathlib Gauss Genus Theorem**: for every squarefree `d > 0`,
`2 ^ ((imagQuadRamifiedPrimes d).card - 1) ∣ imagQuadClassNumber d hd`. -/
theorem imagQuad_genus_two_pow_dvd_classNumber {d : ℕ} (hd : 0 < d) (hsq : Squarefree d) :
    2 ^ ((imagQuadRamifiedPrimes d).card - 1) ∣ imagQuadClassNumber d hd := by
  by_cases hd1 : d = 1
  · subst hd1; simp [imagQuadRamifiedPrimes]
  · have hd_gt1 : 1 < d := by omega
    classical
    let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    set S := imagQuadRamifiedPrimes d; let emb : ↥S ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq ↦ by
      dsimp only [S, imagQuadRamifiedPrimes] at hq; split_ifs at hq
      · rcases Finset.mem_insert.mp hq with rfl | h; exacts [Nat.prime_two, Nat.prime_of_mem_primeFactors h]
      · exact Nat.prime_of_mem_primeFactors hq
    have hS_pos : 1 ≤ S.card := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩
      exact Finset.card_pos.mpr ⟨p, by dsimp only [S, imagQuadRamifiedPrimes]; split_ifs; exacts [Finset.mem_insert_of_mem hpf, hpf]⟩
    have hd_mod4 : (d % 4 = 1 ∨ d % 4 = 2) ∨ d % 4 = 3 := by by_contra h; exact Nat.prime_two.not_isUnit (hsq 2 (by omega))
    obtain ⟨I, hI_sq, hker_class⟩ : ∃ I : ↥S → Ideal (𝓞 (ImagQuadField d)),
        (∀ q : S, (I q) ^ 2 = Ideal.span {(q.1 : 𝓞 (ImagQuadField d))}) ∧
        ∀ F : Finset ↥S, Submodule.IsPrincipal (∏ q ∈ F, I q) → F.map emb = ∅ ∨ F.map emb = d.primeFactors := by
      rcases hd_mod4 with hm | hm
      · refine genus_lift_ramified_ideals hd (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq hm)
          quadAlg_norm_nonneg_ne3 (fun q ↦ ?_) (fun A hA α hα ↦ genus_kernel_norm_classification_ne3 hd_gt1 hsq hA α hα)
        have hω2 : (ω : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * ω = -((d : ℕ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
        have hmem : q.1 ∈ if d % 4 = 1 then insert 2 d.primeFactors else d.primeFactors := q.2
        rcases hm with hd1_4 | hd2_4
        · simp only [hd1_4, ↓reduceIte, Finset.mem_insert] at hmem
          rcases hmem with hq2 | hpf
          · exact ⟨Ideal.span {2, 1 + ω}, by rw [hq2]; exact ideal_sq_eq_span_two_mod4_eq1 hd1_4⟩
          · exact ⟨_, ideal_sq_eq_span_of_sq_eq_neg_nat hsq (hS_prime q.1 q.2) (Nat.dvd_of_mem_primeFactors hpf) hω2⟩
        · simp only [show ¬ d % 4 = 1 by omega, ↓reduceIte] at hmem; exact ⟨_, ideal_sq_eq_span_of_sq_eq_neg_nat hsq (hS_prime q.1 q.2) (Nat.dvd_of_mem_primeFactors hmem) hω2⟩
      · refine genus_lift_ramified_ideals hd (imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq hm)
          (quadAlg_norm_nonneg_eq3 (by omega)) (fun q ↦ ?_) (fun A hA α hα ↦ genus_kernel_norm_classification_eq3 hsq hm hA α hα)
        have hmem : q.1 ∈ d.primeFactors := by have h := q.2; simp only [S, imagQuadRamifiedPrimes, show ¬ d % 4 = 1 by omega, ↓reduceIte] at h; exact h
        have hη2 : (⟨-1, 2⟩ : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) * ⟨-1, 2⟩ = -((d : ℕ) : _) := by
          ext
          · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_natCast]; omega
          · simp [QuadraticAlgebra.im_mul]
        exact ⟨_, ideal_sq_eq_span_of_sq_eq_neg_nat hsq (hS_prime q.1 q.2) (Nat.dvd_of_mem_primeFactors hmem) hη2⟩
    have hI_ne0 : ∀ q : S, I q ≠ 0 := fun q h0 ↦ (pow_pos (hS_prime q.1 q.2).pos 2).ne (by
      have hN := congrArg Ideal.absNorm (hI_sq q)
      rwa [h0, zero_pow (by decide), Ideal.zero_eq_bot, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl, imagQuad_absNorm_span_natCast' hd q.1] at hN)
    let I0 : ↥S → (Ideal (𝓞 (ImagQuadField d)))⁰ := fun q ↦ ⟨I q, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_ne0 q)⟩
    have hC_sq : ∀ q : S, (ClassGroup.mk0 (I0 q)) ^ 2 = 1 := fun q ↦ by rw [← map_pow, ClassGroup.mk0_eq_one_iff]; exact ⟨(q.1 : 𝓞 _), hI_sq q⟩
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦
      (show z.val = 0 ∨ z.val = 1 by have := z.val_lt; omega).imp (ZMod.val_eq_zero z).mp fun h ↦ by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_one]
    let φ : (↥S → Multiplicative (ZMod 2)) →* ClassGroup (𝓞 (ImagQuadField d)) :=
      { toFun := fun f ↦ ∏ q : S, (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q)).val
        map_one' := by simp
        map_mul' := fun f g ↦ by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun q _ ↦ ?_
          change (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q) + Multiplicative.toAdd (g q)).val = _
          rcases hz2 (Multiplicative.toAdd (f q)) with ha | ha <;> rcases hz2 (Multiplicative.toAdd (g q)) with hb | hb <;> rw [ha, hb]
          all_goals first | simp | (rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp only [ZMod.val_zero, pow_zero, ZMod.val_one, pow_one, ← sq, hC_sq q]) }
    let supp : (↥S → Multiplicative (ZMod 2)) → Finset ↥S := fun f ↦ Finset.univ.filter (fun q : S ↦ Multiplicative.toAdd (f q) = 1)
    have hker_supp : ∀ f ∈ φ.ker, (supp f).map emb = ∅ ∨ (supp f).map emb = d.primeFactors := fun f hf ↦ by
      have hφ_eq : φ f = ClassGroup.mk0 (∏ q ∈ supp f, I0 q) := by
        rw [map_prod]; change (∏ q : S, (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q)).val) = _
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : S ↦ Multiplicative.toAdd (f q) = 1),
          Finset.prod_eq_one (s := Finset.univ.filter (fun q : S ↦ ¬ Multiplicative.toAdd (f q) = 1))
            (fun q hq ↦ by rw [(hz2 _).resolve_right (Finset.mem_filter.mp hq).2, ZMod.val_zero, pow_zero]), mul_one]
        exact Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2, ZMod.val_one, pow_one]
      have hp : Submodule.IsPrincipal (↑(∏ q ∈ supp f, I0 q) : Ideal (𝓞 (ImagQuadField d))) := (ClassGroup.mk0_eq_one_iff _).mp (hφ_eq.symm.trans (MonoidHom.mem_ker.mp hf))
      rw [show (↑(∏ q ∈ supp f, I0 q) : Ideal (𝓞 (ImagQuadField d))) = ∏ q ∈ supp f, I q from map_prod (Submonoid.subtype _) I0 (supp f)] at hp
      exact hker_class (supp f) hp
    let ψ : φ.ker → Bool := fun x ↦ decide ((supp x.1).map emb = ∅)
    have hψ_inj : Function.Injective ψ := fun x y hxy ↦ by
      have hpf_ne : d.primeFactors ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Nat.nonempty_primeFactors.mpr hd_gt1)
      have hA_eq : (supp x.1).map emb = (supp y.1).map emb := by
        rcases hker_supp x.1 x.2 with hx | hx <;> rcases hker_supp y.1 y.2 with hy | hy
        all_goals first | exact hx.trans hy.symm | (simp only [ψ, hx, hy, decide_true, decide_eq_false hpf_ne] at hxy; exact Bool.noConfusion hxy)
      apply Subtype.ext; ext q; apply Multiplicative.toAdd.injective
      have hm : ∀ z : φ.ker, q.1 ∈ (supp z.1).map emb ↔ Multiplicative.toAdd (z.1 q) = 1 := fun z ↦ by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, supp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨r, hr, heq⟩ ↦ by rcases Subtype.ext heq with rfl; exact hr, fun h ↦ ⟨q, h, rfl⟩⟩
      have hiff : Multiplicative.toAdd (x.1 q) = 1 ↔ Multiplicative.toAdd (y.1 q) = 1 := by rw [← hm x, ← hm y, hA_eq]
      rcases hz2 (Multiplicative.toAdd (x.1 q)) with hx0 | hx1 <;> rcases hz2 (Multiplicative.toAdd (y.1 q)) with hy0 | hy1
      all_goals first | rw [hx0, hy0] | rw [hx1, hy1] | exact absurd (hiff.mpr hy1) (by rw [hx0]; decide) | exact absurd (hiff.mp hx1) (by rw [hy0]; decide)
    have hker_le2 : Nat.card φ.ker ≤ 2 := by simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using Nat.card_le_card_of_injective ψ hψ_inj
    have hker_pos : 0 < Nat.card φ.ker := Nat.card_pos
    have hcard_eq : 2 ^ S.card = Nat.card φ.range * Nat.card φ.ker := by
      rw [← (show Nat.card (↥S → Multiplicative (ZMod 2)) = 2 ^ S.card by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_congr Multiplicative.toAdd, ZMod.card]),
        Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    refine dvd_trans ?_ (show Nat.card φ.range ∣ imagQuadClassNumber d hd by
      unfold imagQuadClassNumber NumberField.classNumber; rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card φ.range)
    rcases (show Nat.card φ.ker = 1 ∨ Nat.card φ.ker = 2 by omega) with h1 | h2
    · rw [h1, mul_one] at hcard_eq; rw [← hcard_eq]; exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _)
    · have hsplit : 2 ^ S.card = 2 ^ (S.card - 1) * 2 := by conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ]
      rw [h2, hsplit] at hcard_eq; exact ⟨1, by omega⟩

/-! ### Section 4 — Coupled Growth, Universal OPN Corollaries & Sharpness -/

private lemma minkowski_fourth_pow_lt {H d₀ C : ℕ} {c M : ℝ} (hd₀ : 0 < d₀) (hM1 : 1 < M)
    (hH : (H : ℝ) ≤ M * (1 + Real.log M)) (hM_le : M ≤ (c / Real.pi) * Real.sqrt d₀) (hc_pos : 0 < c)
    (hconst : (16 : ℝ) * (c / 3.14) ^ 6 < (C : ℝ)) : H ^ 4 < C * d₀ ^ 3 := by
  have hM_pos : 0 < M := lt_trans zero_lt_one hM1
  have hlog : 1 + Real.log M < 2 * Real.sqrt M := by have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM_pos); rw [Real.log_sqrt (le_of_lt hM_pos)] at h1; linarith
  have hH4 : (H : ℝ) ^ 4 < 16 * M ^ 6 := by
    have h1 := pow_lt_pow_left₀ (show (H : ℝ) < 2 * M * Real.sqrt M by nlinarith) (Nat.cast_nonneg H) (by decide : 4 ≠ 0)
    rw [mul_pow, mul_pow, show (Real.sqrt M) ^ 4 = M ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (le_of_lt hM_pos)]] at h1; linarith
  have hM6 : M ^ 6 ≤ (c / Real.pi) ^ 6 * (d₀ : ℝ) ^ 3 := by
    have h1 := pow_le_pow_left₀ (le_of_lt hM_pos) hM_le 6
    rwa [mul_pow, show (Real.sqrt d₀) ^ 6 = (d₀ : ℝ) ^ 3 by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d₀)]] at h1
  have hcpi6 : (c / Real.pi : ℝ) ^ 6 < (c / 3.14) ^ 6 := pow_lt_pow_left₀ (div_lt_div_of_pos_left hc_pos (by norm_num) Real.pi_gt_d2) (by positivity) (by decide)
  have hd3 : (0 : ℝ) < (d₀ : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hd₀) 3
  exact_mod_cast (calc ((H ^ 4 : ℕ) : ℝ) = (H : ℝ) ^ 4 := by push_cast; rfl
    _ < 16 * M ^ 6 := hH4
    _ ≤ (16 * (c / Real.pi) ^ 6) * (d₀ : ℝ) ^ 3 := by linarith
    _ < (16 * (c / 3.14) ^ 6) * (d₀ : ℝ) ^ 3 := mul_lt_mul_of_pos_right (by linarith) hd3
    _ < ((C * d₀ ^ 3 : ℕ) : ℝ) := by push_cast; exact mul_lt_mul_of_pos_right hconst hd3)

/-- **Coupled Genus-Descent Growth Theorem** for squarefree `d₀ > 0`. -/
theorem imagQuad_genus_mul_k_dvd_classNumber_and_growth {Q k d₀ w : ℕ}
    (hQ3 : 3 ≤ Q) (hQ_odd : Odd Q) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hd₀ : 0 < d₀) (hsq₀ : Squarefree d₀) (hne35 : ¬ (Q = 3 ∧ k = 5)) (heq : Q ^ k = 1 + d₀ * w ^ 2) :
    let t := (imagQuadRamifiedPrimes d₀).card
    2 ^ (t - 1) * k ∣ imagQuadClassNumber d₀ hd₀ ∧ 16 ^ (t - 1) * k ^ 4 < 69 * d₀ ^ 3 ∧
    (d₀ % 4 = 3 → 16 ^ (t - 1) * k ^ 4 < 2 * d₀ ^ 3) ∧ (Q % 4 = 3 → 2 * k ∣ imagQuadClassNumber d₀ hd₀ ∧ 26 ≤ d₀) := by
  dsimp only; set t := (imagQuadRamifiedPrimes d₀).card
  have hk_dvd := (imagQuad_exact_order_and_k_dvd_classNumber_all_odd hQ3 hQ_odd hk_odd hk3 hd₀ hne35 heq).2.1
  have hmul_dvd : 2 ^ (t - 1) * k ∣ imagQuadClassNumber d₀ hd₀ :=
    ((Nat.coprime_two_left.mpr hk_odd).pow_left (t - 1)).mul_dvd_of_dvd_of_dvd (imagQuad_genus_two_pow_dvd_classNumber hd₀ hsq₀) hk_dvd
  have hH4 : (2 ^ (t - 1) * k) ^ 4 = 16 ^ (t - 1) * k ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm (t - 1) 4, pow_mul]; norm_num
  let : Fact (¬ IsSquare (-(d₀ : ℚ))) := ⟨not_isSquare_neg_natCast hd₀⟩
  obtain ⟨_, _, _, heq3, hM_le4, hM_gt1⟩ := imagQuad_discr_and_minkowskiNormBound hd₀ hsq₀
  obtain ⟨_, _, _, hh_le_M⟩ := imagQuadClassNumber_le_minkowski_log hd₀ hsq₀
  have hH_M : ((2 ^ (t - 1) * k : ℕ) : ℝ) ≤ NumberField.minkowskiNormBound (ImagQuadField d₀) * (1 + Real.log (NumberField.minkowskiNormBound (ImagQuadField d₀))) :=
    (show ((2 ^ (t - 1) * k : ℕ) : ℝ) ≤ (imagQuadClassNumber d₀ hd₀ : ℝ) by exact_mod_cast Nat.le_of_dvd (imagQuadClassNumber_pos hd₀) hmul_dvd).trans hh_le_M
  refine ⟨hmul_dvd, hH4 ▸ minkowski_fourth_pow_lt hd₀ hM_gt1 hH_M hM_le4 (by norm_num) (by norm_num),
    fun hd3 ↦ hH4 ▸ minkowski_fourth_pow_lt hd₀ hM_gt1 hH_M (le_of_eq (heq3 hd3).2) (by norm_num) (by norm_num), fun hQ4 ↦ ?_⟩
  have hd23 := ge_23_of_odd_dvd_classNumber hk_odd hk3 hd₀ hk_dvd; have hd₀_4 := mod4_eq2_of_pow_odd_mod4_eq3 hQ4 hk_odd heq
  have ht2 : 2 ≤ t := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d₀ / 2 ≠ 1 by omega)
    have hp_ne2 : p ≠ 2 := fun h2 ↦ by subst h2; have := Nat.mul_div_cancel' (show 2 ∣ d₀ by omega); rcases hpd with ⟨u, hu⟩; omega
    have hmem : ∀ r, r.Prime → r ∣ d₀ → r ∈ imagQuadRamifiedPrimes d₀ := fun r hr hrd ↦ by
      simp only [imagQuadRamifiedPrimes, show ¬ d₀ % 4 = 1 by omega, ↓reduceIte]; exact Nat.mem_primeFactors.mpr ⟨hr, hrd, hd₀.ne'⟩
    have := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hmem 2 Nat.prime_two (by omega),
      Finset.singleton_subset_iff.mpr (hmem p hp (dvd_trans hpd (Nat.div_dvd_of_dvd (by omega))))⟩)
    rwa [Finset.card_pair hp_ne2.symm] at this
  exact ⟨dvd_trans (mul_dvd_mul_right (dvd_pow_self 2 (by omega)) k) hmul_dvd, by omega⟩

private lemma odd_m_of_params {n : ℕ} (P : OddPerfectParams n) : Odd P.m := by
  have hsum_mod : ∀ (r k N : ℕ), r % k = 1 → (∑ i ∈ Finset.range N, r ^ i) % k = N % k := fun r k N hr ↦ by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow, ← Nat.add_mod]
  have hσ_sq_odd : ∀ m : ℕ, 0 < m → Odd (σ 1 (m ^ 2)) := fun m ↦
    Nat.recOnPosPrimePosCoprime (motive := fun m ↦ 0 < m → Odd (σ 1 (m ^ 2)))
      (fun r a hr _ _ ↦ by
        rw [← pow_mul, mul_comm a 2, ArithmeticFunction.sigma_one_apply_prime_pow hr]
        rcases hr.eq_two_or_odd with rfl | hrodd
        · rw [Finset.sum_range_succ', pow_zero]; rcases Finset.dvd_sum (fun i _ ↦ dvd_pow_self 2 (Nat.succ_ne_zero i)) (s := Finset.range (2 * a)) with ⟨k, hk⟩; exact ⟨k, by rw [hk]⟩
        · exact Nat.odd_iff.mpr (by rw [hsum_mod r 2 _ hrodd]; omega))
      (fun h ↦ absurd h (by decide)) (fun _ ↦ by decide)
      (fun a b ha hb hcop iha ihb _ ↦ by rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 2).pow_right 2)]; exact (iha (by omega)).mul (ihb (by omega))) m
  have hσm := hσ_sq_odd P.m (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos); rw [P.hsigma_m, Nat.odd_iff] at hσm
  have hs_odd : Odd P.s := Nat.odd_iff.mpr (by by_contra h; have : 2 ∣ P.p ^ P.α * P.s * P.u ^ 2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _; omega)
  have hu_odd : Odd P.u := Nat.odd_iff.mpr (by by_contra h; have : 2 ∣ P.p ^ P.α * P.s * P.u ^ 2 := dvd_mul_of_dvd_right (dvd_pow (by omega : 2 ∣ P.u) (by decide)) _; omega)
  have hv_odd : Odd P.v := Nat.odd_iff.mpr (by
    have hσp := P.hsigma_p; rw [ArithmeticFunction.sigma_one_apply_prime_pow P.hp_prime] at hσp
    have hmod2 : (2 * P.s * P.v ^ 2) % 4 = 2 := by rw [← hσp, hsum_mod P.p 4 _ P.hp4]; have := P.hα4; omega
    by_contra h; rcases (show 2 ∣ P.v by omega) with ⟨t, ht⟩; have : 4 ∣ 2 * P.s * P.v ^ 2 := ⟨2 * P.s * t ^ 2, by rw [ht]; ring⟩; omega)
  exact (hs_odd.mul hu_odd).mul hv_odd

/-- **Universal Non-Euler OPN Class-Group Theorem** covering 100% of primes `q ∈ P.m.primeFactors`. -/
theorem opn_non_euler_all_dvd_classNumber_and_bounds {n q d_q w : ℕ} (P : OddPerfectParams n)
    (hq_mem : q ∈ P.m.primeFactors) (hd_q : 0 < d_q) (hne32 : ¬ (q = 3 ∧ P.m.factorization q = 2))
    (heq : q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w ^ 2) :
    let e := P.m.factorization q
    (2 * e + 1) ∣ imagQuadClassNumber d_q hd_q ∧ 23 ≤ d_q ∧ (2 * e + 1) ^ 4 < 69 * d_q ^ 3 ∧
    (q % 4 = 3 → 2 * (2 * e + 1) ∣ imagQuadClassNumber d_q hd_q ∧ 26 ≤ d_q) := by
  dsimp only; set e := P.m.factorization q; set k := 2 * e + 1; have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := (Nat.even_or_odd q).resolve_left fun h ↦ by
    rcases Nat.dvd_of_mem_primeFactors hq_mem with ⟨t, ht⟩; exact (Nat.not_even_iff_odd.mpr (odd_m_of_params P)) (ht ▸ h.mul_right t)
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨u, rfl⟩; omega
  have he_pos : 0 < e := hq_pr.factorization_pos_of_dvd (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne' (Nat.dvd_of_mem_primeFactors hq_mem)
  have hk_odd : Odd k := ⟨e, rfl⟩; have heq' : q ^ k = 1 + d_q * w ^ 2 := by have := Nat.one_le_pow k q (by omega); omega
  obtain ⟨d₀, f, hd₀, hf, hmul, hsq₀⟩ := Nat.sq_mul_squarefree_of_pos hd_q; have hd_eq : d_q = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
  have hd₀_le : d₀ ≤ d_q := by rw [hd_eq]; have := Nat.one_le_pow 2 f hf; nlinarith
  have hh_eq : imagQuadClassNumber d_q hd_q = imagQuadClassNumber d₀ hd₀ := by simpa only [← hd_eq] using imagQuadClassNumber_mul_sq hd₀ hf
  obtain ⟨hmul_dvd, hb69, _, hq3_imp⟩ := imagQuad_genus_mul_k_dvd_classNumber_and_growth (w := f * w) hq3 hq_odd
    hk_odd (by omega) hd₀ hsq₀ (fun ⟨h1, h2⟩ ↦ hne32 ⟨h1, by omega⟩) (by rw [heq', hd_eq]; ring)
  have hk_dvd : k ∣ imagQuadClassNumber d_q hd_q := hh_eq ▸ dvd_trans (dvd_mul_left k _) hmul_dvd
  have hk4_lt : k ^ 4 < 69 * d_q ^ 3 := calc k ^ 4 = 1 * k ^ 4 := (one_mul _).symm
    _ ≤ 16 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * k ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ 16 (by decide))
    _ < 69 * d₀ ^ 3 := hb69
    _ ≤ 69 * d_q ^ 3 := Nat.mul_le_mul_left 69 (Nat.pow_le_pow_left hd₀_le 3)
  exact ⟨hk_dvd, ge_23_of_odd_dvd_classNumber hk_odd (by omega) hd_q hk_dvd, hk4_lt,
    fun hq4 ↦ let ⟨h2k, hd26⟩ := hq3_imp hq4; ⟨hh_eq ▸ h2k, le_trans hd26 hd₀_le⟩⟩

/-- **Unconditional `e = 1` Non-Euler OPN Companion (ZERO exclusions, `q = 3` included)**. -/
theorem opn_non_euler_exp_one_dvd_classNumber {n q d_q w : ℕ} (P : OddPerfectParams n)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1) (hd_q : 0 < d_q) (heq : q ^ 3 - 1 = d_q * w ^ 2) :
    3 ∣ imagQuadClassNumber d_q hd_q ∧ 23 ≤ d_q ∧ (q % 4 = 3 → 6 ∣ imagQuadClassNumber d_q hd_q ∧ 26 ≤ d_q) := by
  obtain ⟨h3, h23, _, hq3⟩ := opn_non_euler_all_dvd_classNumber_and_bounds P hq_mem hd_q (by omega) (by rw [he1]; exact heq)
  rw [he1] at h3 hq3; exact ⟨h3, h23, hq3⟩

/-- **Sharpness & Descartes Spoof Filter**: `3^3 - 1 = 26 * 1^2` (`6 ∣ h(-26)`),
`7^3 - 1 = 38 * 3^2` (`6 ∣ h(-38)`), and `3^5 - 1 = 2 * 11^2` (`∃ R, h(-2) = 2 ^ R`). -/
theorem imagQuad_universal_sharpness_and_descartes_filter :
    3 ^ 3 - 1 = 26 * 1 ^ 2 ∧ 6 ∣ imagQuadClassNumber 26 (by decide) ∧
    7 ^ 3 - 1 = 38 * 3 ^ 2 ∧ 6 ∣ imagQuadClassNumber 38 (by decide) ∧
    3 ^ 5 - 1 = 2 * 11 ^ 2 ∧ ∃ R : ℕ, imagQuadClassNumber 2 (by decide) = 2 ^ R := by
  have hsq26 : Squarefree 26 := Nat.squarefree_mul_iff.mpr ⟨by decide, (by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 13).squarefree⟩
  have hsq38 : Squarefree 38 := Nat.squarefree_mul_iff.mpr ⟨by decide, (by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 19).squarefree⟩
  exact ⟨by decide, ((imagQuad_genus_mul_k_dvd_classNumber_and_growth (Q := 3) (k := 3) (d₀ := 26) (w := 1) (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩ (by decide) (by decide) hsq26 (by decide) (by decide)).2.2.2 (by decide)).1,
    by decide, ((imagQuad_genus_mul_k_dvd_classNumber_and_growth (Q := 7) (k := 3) (d₀ := 38) (w := 3) (by decide) ⟨3, rfl⟩ ⟨1, rfl⟩ (by decide) (by decide) hsq38 (by decide) (by decide)).2.2.2 (by decide)).1,
    by decide, imagQuad_classNumber_eq_two_pow_of_le_22 (by decide) (by decide)⟩

end Strategy.Proofs
