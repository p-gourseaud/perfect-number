module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Strategy.Proofs.SigmaPowerResidueOrientation
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Rational Biquadratic Reciprocity (Burde 1969) and the `σ`-Digraph (Front A2)

Pure-Mathlib, zero-`ℂ` proof of Burde's rational biquadratic reciprocity law (1969), Gauss–Lehmer
for `q = 5`, biquadratic 2-cycle obstructions, the `p ≡ 9 [MOD 16]` bridge (75% of Euler primes),
and the Descartes anti-spoof filter.
-/

public section
namespace Strategy.Proofs
open Assumptions Finset
open scoped ArithmeticFunction.sigma

/-! ### Block 1: `quarticSym`, quartic character `χ : ZMod p → ℤ√(-1)`, and Jacobi sum -/

/-- Rational quartic residue symbol `(a / q)₄ ∈ {1, -1}` for a prime `q ≡ 1 [MOD 4]`. -/
@[expose] def quarticSym (q a : ℕ) : ℤ := if (a : ZMod q) ^ ((q - 1) / 4) = 1 then 1 else -1

private theorem neg_one_ne_one_zmod_prime {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) : (-1 : ZMod q) ≠ 1 := fun h =>
  hq2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp <| by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]; exact (congrArg (· + 1) h.symm).trans (neg_add_cancel 1)))

/-- Cast of `quarticSym q a` to `ZMod q` equals `a ^ ((q - 1) / 4)` whenever `(a / q) = 1`. -/
theorem quarticSym_cast {q a : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1) (hleg : legendreSym q (a : ℤ) = 1) :
    ((quarticSym q a : ℤ) : ZMod q) = (a : ZMod q) ^ ((q - 1) / 4) := by
  have hsq : ((a : ZMod q) ^ ((q - 1) / 4)) ^ 2 = 1 := by
    rw [← pow_mul, show (q - 1) / 4 * 2 = q / 2 by omega]
    have h := legendreSym.eq_pow q (a : ℤ); rw [hleg, Int.cast_one, Int.cast_natCast] at h; exact h.symm
  unfold quarticSym; rcases sq_eq_one_iff.mp hsq with h | h
  · simp only [h, ↓reduceIte, Int.cast_one]
  · simp only [h, neg_one_ne_one_zmod_prime (by omega : q ≠ 2), ↓reduceIte, Int.cast_neg, Int.cast_one]

/-- For a prime `q ≡ 1 [MOD 4]` and `q ∤ a`, `quarticSym q a = 1` iff `a` is a 4th power mod `q`. -/
theorem quarticSym_eq_one_iff_exists_pow_four {q a : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1)
    (ha : (a : ZMod q) ≠ 0) : quarticSym q a = 1 ↔ ∃ y : ZMod q, y ^ 4 = (a : ZMod q) := by
  have hq5 : 5 ≤ q := by have := (Fact.out : q.Prime).two_le; omega
  refine ⟨fun h => ?_, fun ⟨y, hy⟩ => ?_⟩
  · have h1 : (a : ZMod q) ^ ((q - 1) / 4) = 1 := by unfold quarticSym at h; by_contra hne; simp only [hne, ↓reduceIte] at h; omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have hord : orderOf g = q - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    obtain ⟨e, he⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 (a : ZMod q) ha)); dsimp only at he
    obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_right (by omega : (q - 1) / 4 ≠ 0)).mp (show 4 * ((q - 1) / 4) ∣ e * ((q - 1) / 4) by
      rw [show 4 * ((q - 1) / 4) = orderOf g by omega]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, he]; exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]; exact h1)))
    exact ⟨((g ^ c : (ZMod q)ˣ) : ZMod q), by rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← hc, he]; rfl⟩
  · unfold quarticSym; rw [show (a : ZMod q) ^ ((q - 1) / 4) = 1 by
      rw [← hy, ← pow_mul, show 4 * ((q - 1) / 4) = q - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one (fun h0 => ha (by rw [← hy, h0, zero_pow (by decide)]))]
    simp only [↓reduceIte]

private noncomputable def zmodGen (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ := Classical.choose (IsCyclic.exists_generator (α := (ZMod p)ˣ))
private theorem zmodGen_spec (p : ℕ) [Fact p.Prime] : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers (zmodGen p) := Classical.choose_spec (IsCyclic.exists_generator (α := (ZMod p)ˣ))

/-- Primitive quartic character `χ : ZMod p → ℤ√(-1)` attached to a generator of `(ZMod p)ˣ`. -/
noncomputable def quarticChar (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℤ√(-1) :=
  if hx : x = 0 then 0 else (Zsqrtd.sqrtd : ℤ√(-1)) ^ Classical.choose (mem_powers_iff_mem_zpowers.mpr (zmodGen_spec p (Units.mk0 x hx)))

/-- Quartic Jacobi sum `J(χ, χ) = ∑ x : ZMod p, χ x * χ (1 - x)` in `ℤ√(-1)`. -/
noncomputable def jacobiSum (p : ℕ) [Fact p.Prime] : ℤ√(-1) := ∑ x : ZMod p, quarticChar p x * quarticChar p (1 - x)

private theorem sqrtd_sq : (Zsqrtd.sqrtd : ℤ√(-1)) ^ 2 = -1 := by ext <;> decide
private theorem sqrtd_pow_four : (Zsqrtd.sqrtd : ℤ√(-1)) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sqrtd_sq, neg_one_sq]
private theorem sqrtd_pow_mod_four (n : ℕ) : (Zsqrtd.sqrtd : ℤ√(-1)) ^ n = (Zsqrtd.sqrtd : ℤ√(-1)) ^ (n % 4) := by
  (conv_lhs => rw [← Nat.div_add_mod n 4]); rw [pow_add, pow_mul, sqrtd_pow_four, one_pow, one_mul]
private theorem quarticChar_pow_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {x : ZMod p} (hx : x ≠ 0) {k : ℕ}
    (hk : zmodGen p ^ k = Units.mk0 x hx) : quarticChar p x = (Zsqrtd.sqrtd : ℤ√(-1)) ^ k := by
  unfold quarticChar; simp only [hx, ↓reduceDIte]
  set e := Classical.choose (mem_powers_iff_mem_zpowers.mpr (zmodGen_spec p (Units.mk0 x hx)))
  have he : zmodGen p ^ e = Units.mk0 x hx := Classical.choose_spec (mem_powers_iff_mem_zpowers.mpr (zmodGen_spec p (Units.mk0 x hx)))
  have hord : orderOf (zmodGen p) = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers (zmodGen_spec p), Nat.card_eq_fintype_card, ZMod.card_units]
  have hmod : e ≡ k [MOD p - 1] := by rw [← hord]; exact pow_eq_pow_iff_modEq.mp (he.trans hk.symm)
  rw [sqrtd_pow_mod_four e, sqrtd_pow_mod_four k, hmod.of_dvd ⟨(p - 1) / 4, by omega⟩]
private theorem quarticChar_zero {p : ℕ} [Fact p.Prime] : quarticChar p 0 = 0 := by unfold quarticChar; simp only [↓reduceDIte]
private theorem quarticChar_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) : quarticChar p 1 = 1 :=
  (quarticChar_pow_eq hp4 one_ne_zero (k := 0) (by rw [pow_zero]; ext; rfl)).trans (pow_zero _)
private theorem quarticChar_mul {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (x y : ZMod p) :
    quarticChar p (x * y) = quarticChar p x * quarticChar p y := by
  by_cases hx : x = 0; · rw [hx, zero_mul, quarticChar_zero, zero_mul]
  by_cases hy : y = 0; · rw [hy, mul_zero, quarticChar_zero, mul_zero]
  obtain ⟨e₁, he₁⟩ := mem_powers_iff_mem_zpowers.mpr (zmodGen_spec p (Units.mk0 x hx))
  obtain ⟨e₂, he₂⟩ := mem_powers_iff_mem_zpowers.mpr (zmodGen_spec p (Units.mk0 y hy)); dsimp only at he₁ he₂
  rw [quarticChar_pow_eq hp4 (mul_ne_zero hx hy) (k := e₁ + e₂) (by rw [pow_add, he₁, he₂]; ext; rfl),
    quarticChar_pow_eq hp4 hx he₁, quarticChar_pow_eq hp4 hy he₂, pow_add]
private theorem quarticChar_pow_four {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) : quarticChar p x ^ 4 = 1 := by
  unfold quarticChar; simp only [hx, ↓reduceDIte]; rw [← pow_mul, mul_comm, pow_mul, sqrtd_pow_four, one_pow]
private theorem quarticChar_mul_star {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) : quarticChar p x * star (quarticChar p x) = 1 := by
  unfold quarticChar; simp only [hx, ↓reduceDIte]; rw [star_pow, ← mul_pow, show (Zsqrtd.sqrtd : ℤ√(-1)) * star Zsqrtd.sqrtd = 1 by ext <;> decide, one_pow]
private theorem sum_quarticChar_pow {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∑ x : ZMod p, quarticChar p x ^ k = 0 := by
  have hg0 : ((zmodGen p : (ZMod p)ˣ) : ZMod p) ≠ 0 := (zmodGen p).ne_zero
  have hχg : quarticChar p (zmodGen p : ZMod p) = Zsqrtd.sqrtd :=
    (quarticChar_pow_eq hp4 hg0 (k := 1) (by rw [pow_one]; ext; rfl)).trans (pow_one _)
  set S := ∑ x : ZMod p, quarticChar p x ^ k
  have hS : (Zsqrtd.sqrtd : ℤ√(-1)) ^ k * S = S :=
    (by rw [← hχg, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [quarticChar_mul hp4, mul_pow] :
      _ = ∑ x : ZMod p, quarticChar p ((zmodGen p : ZMod p) * x) ^ k).trans (Fintype.sum_equiv (Equiv.mulLeft₀ (zmodGen p : ZMod p) hg0) _ _ fun _ => rfl)
  rcases hk with rfl | rfl
  · rw [pow_one] at hS; have hre := congrArg Zsqrtd.re hS; have him := congrArg Zsqrtd.im hS
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd] at hre him; ext <;> simp only [Zsqrtd.re_zero, Zsqrtd.im_zero] <;> omega
  · rw [sqrtd_sq, neg_one_mul] at hS; have hre := congrArg Zsqrtd.re hS; have him := congrArg Zsqrtd.im hS
    simp only [Zsqrtd.re_neg, Zsqrtd.im_neg] at hre him; ext <;> simp only [Zsqrtd.re_zero, Zsqrtd.im_zero] <;> omega
private theorem quarticChar_eq_quarticSym {p q : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hq0 : (q : ZMod p) ≠ 0)
    (hsq : IsSquare (q : ZMod p)) : quarticChar p (q : ZMod p) = (quarticSym p q : ℤ√(-1)) := by
  have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨y, hy⟩ := hsq; have hy0 : y ≠ 0 := fun h0 => hq0 (by rw [hy, h0, mul_zero])
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (zmodGen_spec p (Units.mk0 y hy0)); dsimp only at hm
  have hq_pow : zmodGen p ^ (2 * m) = Units.mk0 (q : ZMod p) hq0 := by rw [two_mul, pow_add, hm]; ext; exact hy.symm
  have hg_half : ((zmodGen p : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have hord : orderOf (zmodGen p) = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers (zmodGen_spec p), Nat.card_eq_fintype_card, ZMod.card_units]
    have hsq1 : (((zmodGen p : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one (zmodGen p).ne_zero
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exfalso; have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h1) : zmodGen p ^ ((p - 1) / 2) = 1)); omega
    · exact hm1
  have hq4_val : (q : ZMod p) ^ ((p - 1) / 4) = (-1 : ZMod p) ^ m := by
    have hv := congrArg Units.val hq_pow; simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hv
    rw [← hv, ← pow_mul, show 2 * m * ((p - 1) / 4) = (p - 1) / 2 * m by rw [show (p - 1) / 2 = 2 * ((p - 1) / 4) by omega]; ring, pow_mul, hg_half]
  rw [quarticChar_pow_eq hp4 hq0 hq_pow, pow_mul, sqrtd_sq]; unfold quarticSym; rw [hq4_val]
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← two_mul, pow_mul, neg_one_sq, one_pow, pow_mul, neg_one_sq, one_pow]; simp only [↓reduceIte, Int.cast_one]
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    simp only [neg_one_ne_one_zmod_prime (by omega : p ≠ 2), ↓reduceIte, Int.cast_neg, Int.cast_one]
private theorem coeff_sum_single {K : Type*} [Semiring K] {p : ℕ} [Fact p.Prime] (f : ZMod p → K) (y : ZMod p) :
    (∑ x : ZMod p, AddMonoidAlgebra.single x (f x)).coeff y = f y := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, add_apply, Finsupp.single_eq_same,
    Finset.sum_induction _ (fun g : AddMonoidAlgebra K (ZMod p) => g.coeff y = 0) (fun _ _ ha hb => by rw [AddMonoidAlgebra.coeff_add, add_apply, ha, hb, add_zero])
      (by rw [AddMonoidAlgebra.coeff_zero, zero_apply]) (fun x hx => by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase hx))]), add_zero]

private theorem gauss_algebra_identities {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    let G : AddMonoidAlgebra (ℤ√(-1)) (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (quarticChar p x)
    jacobiSum p * star (jacobiSum p) = (p : ℤ√(-1)) ∧ ∀ m : ℕ, G ^ (4 * m + 1) = ((p : ℤ√(-1)) * jacobiSum p ^ 2) ^ m • G := by
  have hsum1 : ∑ x : ZMod p, quarticChar p x = 0 := by simpa only [pow_one] using sum_quarticChar_pow hp4 (Or.inl rfl)
  have hsum2 : ∑ x : ZMod p, quarticChar p x ^ 2 = 0 := sum_quarticChar_pow hp4 (Or.inr rfl)
  have hχm1 : quarticChar p (-1) ^ 2 = 1 := by rw [sq, ← quarticChar_mul hp4, neg_mul_neg, one_mul, quarticChar_one hp4]
  have hstar_sq : ∀ x : ZMod p, star (quarticChar p x ^ 2) = quarticChar p x ^ 2 := fun x => by
    by_cases hx : x = 0; · rw [hx, quarticChar_zero, zero_pow two_ne_zero, star_zero]
    unfold quarticChar; simp only [hx, ↓reduceDIte]; rw [← pow_mul, mul_comm, pow_mul, sqrtd_sq, star_pow, star_neg, star_one]
  set J := jacobiSum p; set G : AddMonoidAlgebra (ℤ√(-1)) (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (quarticChar p x)
  set G' : AddMonoidAlgebra (ℤ√(-1)) (ZMod p) := ∑ y : ZMod p, AddMonoidAlgebra.single y (star (quarticChar p (-y)))
  set G₂ : AddMonoidAlgebra (ℤ√(-1)) (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (quarticChar p x ^ 2)
  set U : AddMonoidAlgebra (ℤ√(-1)) (ZMod p) := ∑ x : ZMod p, AddMonoidAlgebra.single x (1 : ℤ√(-1))
  have hmul : ∀ f g : ZMod p → ℤ√(-1), (∑ x : ZMod p, AddMonoidAlgebra.single x (f x)) * (∑ y : ZMod p, AddMonoidAlgebra.single y (g y)) =
      ∑ s : ZMod p, AddMonoidAlgebra.single s (∑ x : ZMod p, f x * g (s - x)) := fun f g => by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, show ∀ x : ZMod p, ∑ y : ZMod p, AddMonoidAlgebra.single x (f x) * AddMonoidAlgebra.single y (g y) =
      ∑ s : ZMod p, AddMonoidAlgebra.single s (f x * g (s - x)) from fun x => Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => by rw [AddMonoidAlgebra.single_mul_single]; change AddMonoidAlgebra.single (x + y) (f x * g y) = AddMonoidAlgebra.single (x + y) (f x * g (x + y - x)); rw [add_sub_cancel_left]]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => (map_sum (AddMonoidAlgebra.singleAddHom s) _ _).symm
  have hchar_prod : ∀ f : ZMod p → ℤ√(-1), f 0 = 0 → f 1 = 1 → (∀ x y, f (x * y) = f x * f y) →
      (∀ {x}, x ≠ 0 → f x * star (f x) = 1) → ∑ x : ZMod p, f x = 0 →
      (∑ x : ZMod p, AddMonoidAlgebra.single x (f x)) * (∑ y : ZMod p, AddMonoidAlgebra.single y (star (f (-y)))) =
      (p : ℤ√(-1)) • (1 : AddMonoidAlgebra (ℤ√(-1)) (ZMod p)) - U := fun f hf0 hf1 hfmul hfstar hfsum => by
    rw [hmul]
    have hcoeff : ∀ s : ZMod p, ∑ x : ZMod p, f x * star (f (-(s - x))) = (if s = 0 then (p : ℤ√(-1)) else 0) - 1 := fun s => by
      by_cases hs : s = 0
      · subst hs; simp only [↓reduceIte, zero_sub, neg_neg]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hf0, zero_mul, zero_add, Finset.sum_congr rfl fun x hx => hfstar (Finset.ne_of_mem_erase hx),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
      · simp only [hs, ↓reduceIte, zero_sub]
        have hstep : ∑ x : ZMod p, f x * star (f (-(s - x))) = ∑ u ∈ Finset.univ.erase (0 : ZMod p), f (1 + s * u⁻¹) := by
          rw [Fintype.sum_equiv (Equiv.subRight s) _ (fun u => f (u + s) * star (f u)) (fun x => by simp only [Equiv.subRight_apply]; ring_nf),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hf0, star_zero, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu0 := Finset.ne_of_mem_erase hu; have h1 : f u * f u⁻¹ = 1 := by rw [← hfmul, mul_inv_cancel₀ hu0, hf1]
          rw [show star (f u) = f u⁻¹ by linear_combination star (f u) * h1.symm + hfstar hu0 * f u⁻¹, ← hfmul, add_mul, mul_inv_cancel₀ hu0]
        rw [hstep, Finset.sum_bij (fun (u : ZMod p) _ => 1 + s * u⁻¹)
          (fun u hu => Finset.mem_erase.mpr ⟨by rw [ne_eq, add_eq_left]; exact mul_ne_zero hs (inv_ne_zero (Finset.ne_of_mem_erase hu)), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => inv_injective (mul_left_cancel₀ hs (add_left_cancel h)))
          (fun v hv => have hv1 : v - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv)
            ⟨s * (v - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hs (inv_ne_zero hv1), Finset.mem_univ _⟩, by field_simp [hs, hv1]; ring⟩) (fun _ _ => rfl)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), hf1] at hfsum; exact eq_neg_of_add_eq_zero_right hfsum
    simp_rw [hcoeff, AddMonoidAlgebra.single_sub, Finset.sum_sub_distrib]
    change (∑ s : ZMod p, AddMonoidAlgebra.single s (if s = 0 then (p : ℤ√(-1)) else 0)) - U = _
    congr 1; rw [Finset.sum_eq_single (0 : ZMod p) (fun s _ hs => by simp only [hs, ↓reduceIte, AddMonoidAlgebra.single_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one]
  have hGG' : G * G' = (p : ℤ√(-1)) • 1 - U := hchar_prod (quarticChar p) quarticChar_zero (quarticChar_one hp4) (quarticChar_mul hp4) (fun hx => quarticChar_mul_star hx) hsum1
  have hG2sq : G₂ ^ 2 = (p : ℤ√(-1)) • 1 - U := by
    rw [sq]; (conv_lhs => rhs; rw [show G₂ = ∑ y : ZMod p, AddMonoidAlgebra.single y (star (quarticChar p (-y) ^ 2)) from
      Finset.sum_congr rfl fun y _ => by rw [hstar_sq, show -y = (-1 : ZMod p) * y by ring, quarticChar_mul hp4, mul_pow, hχm1, one_mul]])
    exact hchar_prod (fun x => quarticChar p x ^ 2) (by rw [quarticChar_zero, zero_pow two_ne_zero]) (by rw [quarticChar_one hp4, one_pow])
      (fun x y => by rw [quarticChar_mul hp4, mul_pow]) (fun hx => by rw [hstar_sq, ← pow_add, quarticChar_pow_four hx]) hsum2
  have hconv : ∀ s : ZMod p, ∑ x : ZMod p, quarticChar p x * quarticChar p (s - x) = quarticChar p s ^ 2 * J := fun s => by
    by_cases hs : s = 0
    · subst hs; rw [quarticChar_zero, zero_pow two_ne_zero, zero_mul, Finset.sum_congr rfl fun x _ => show quarticChar p x * quarticChar p (0 - x) = quarticChar p (-1) * quarticChar p x ^ 2 by
        rw [zero_sub, show -x = (-1 : ZMod p) * x by ring, quarticChar_mul hp4]; ring, ← Finset.mul_sum, hsum2, mul_zero]
    · calc ∑ x : ZMod p, quarticChar p x * quarticChar p (s - x) = ∑ u : ZMod p, quarticChar p (s * u) * quarticChar p (s - s * u) := (Fintype.sum_equiv (Equiv.mulLeft₀ s hs) _ _ fun _ => rfl).symm
        _ = ∑ u : ZMod p, quarticChar p s ^ 2 * (quarticChar p u * quarticChar p (1 - u)) := Finset.sum_congr rfl fun u _ => by rw [show s - s * u = s * (1 - u) by ring, quarticChar_mul hp4, quarticChar_mul hp4]; ring
        _ = quarticChar p s ^ 2 * J := by rw [← Finset.mul_sum]; rfl
  have hG2 : G ^ 2 = J • G₂ := by rw [sq, hmul, Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hconv s, mul_comm, AddMonoidAlgebra.smul_single']
  have hG'2 : G' ^ 2 = star J • G₂ := by
    rw [sq, hmul, Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ => by
      rw [AddMonoidAlgebra.smul_single', show ∑ x : ZMod p, star (quarticChar p (-x)) * star (quarticChar p (-(s - x))) =
        star (quarticChar p (-1) ^ 2 * ∑ x : ZMod p, quarticChar p x * quarticChar p (s - x)) by
          rw [Finset.mul_sum, star_sum]; exact Finset.sum_congr rfl fun x _ => by
            rw [show -x = (-1 : ZMod p) * x by ring, show -(s - x) = (-1 : ZMod p) * (s - x) by ring, quarticChar_mul hp4, quarticChar_mul hp4, ← star_mul]; congr 1; ring,
        hχm1, one_mul, hconv s, star_mul, hstar_sq]
  have hU2 : U ^ 2 = (p : ℤ√(-1)) • U := by rw [sq, hmul, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, AddMonoidAlgebra.smul_single', mul_one]
  have hUG : U * G = 0 := by
    rw [hmul]; exact Finset.sum_eq_zero fun s _ => by
      rw [show ∑ x : ZMod p, (1 : ℤ√(-1)) * quarticChar p (s - x) = 0 by simp only [one_mul]; exact (Fintype.sum_equiv (Equiv.subLeft s) _ _ fun _ => rfl).trans hsum1, AddMonoidAlgebra.single_zero]
  refine ⟨?_, fun m => ?_⟩
  · set E : AddMonoidAlgebra (ℤ√(-1)) (ZMod p) := (p : ℤ√(-1)) • 1 - U
    have hE : (J * star J) • E = (p : ℤ√(-1)) • E :=
      (by rw [smul_mul_smul_comm, ← sq, hG2sq] : (J * star J) • E = (J • G₂) * (star J • G₂)).trans <|
      (by rw [← hG2, ← hG'2]; ring : _ = (G * G') ^ 2).trans <| by
        simp only [E]; rw [hGG', sq, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc, one_mul, one_mul, mul_one, ← sq U, hU2, smul_sub, smul_smul]; abel
    have hc1 : E.coeff 1 = -1 := by
      simp only [E, AddMonoidAlgebra.coeff_sub, sub_apply, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne one_ne_zero, smul_zero, zero_sub]
      rw [show U.coeff 1 = 1 from coeff_sum_single (fun _ => (1 : ℤ√(-1))) 1]
    have h := congrArg (fun x : AddMonoidAlgebra (ℤ√(-1)) (ZMod p) => x.coeff 1) hE
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hc1, mul_neg_one, neg_inj] at h; exact h
  · have hG5 : G ^ 4 * G = ((p : ℤ√(-1)) * J ^ 2) • G := by
      rw [show G ^ 4 * G = (J • G₂) ^ 2 * G by rw [← hG2]; ring, smul_pow, smul_mul_assoc, hG2sq, sub_mul, smul_mul_assoc, one_mul, hUG, sub_zero, smul_smul, mul_comm]
    induction m with
    | zero => rw [mul_zero, zero_add, pow_one, pow_zero, one_smul]
    | succ m ih => rw [show 4 * (m + 1) + 1 = 4 + (4 * m + 1) by omega, pow_add, ih, mul_smul_comm, hG5, smul_smul, ← pow_succ]

/-- **Norm and parity of the quartic Jacobi sum**: `J.re ^ 2 + J.im ^ 2 = p`, `Odd J.re`, `Even J.im`. -/
theorem jacobi_norm_and_parity {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    (jacobiSum p).re ^ 2 + (jacobiSum p).im ^ 2 = (p : ℤ) ∧ Odd (jacobiSum p).re ∧ Even (jacobiSum p).im := by
  have hnorm : (jacobiSum p).re ^ 2 + (jacobiSum p).im ^ 2 = (p : ℤ) := by
    have h := congrArg Zsqrtd.re (gauss_algebra_identities hp4).1
    simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast] at h; linarith [sq (jacobiSum p).re, sq (jacobiSum p).im]
  have hsum1 : ∑ x : ZMod p, quarticChar p x = 0 := by simpa only [pow_one] using sum_quarticChar_pow hp4 (Or.inl rfl)
  have hsum_id : jacobiSum p + (p : ℤ√(-1)) = ∑ x : ZMod p, (quarticChar p x - 1) * (quarticChar p (1 - x) - 1) := by
    simp_rw [sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [hsum1, show ∑ x : ZMod p, quarticChar p (1 - x) = 0 from (Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p)) _ _ fun _ => rfl).trans hsum1]
    show jacobiSum p + (p : ℤ√(-1)) = jacobiSum p - 0 - (0 - (p : ℤ√(-1))); ring
  have hpow_par (n : ℕ) : Even (((Zsqrtd.sqrtd : ℤ√(-1)) ^ n).re + ((Zsqrtd.sqrtd : ℤ√(-1)) ^ n).im - 1) := by
    induction n with
    | zero => exact ⟨0, by decide⟩
    | succ n ih => obtain ⟨k, hk⟩ := ih; refine ⟨k - ((Zsqrtd.sqrtd : ℤ√(-1)) ^ n).im, ?_⟩; rw [pow_succ]; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]; omega
  have hsum_even : Even (jacobiSum p + (p : ℤ√(-1))).re ∧ Even (jacobiSum p + (p : ℤ√(-1))).im := by
    rw [hsum_id]; refine Finset.sum_induction _ (fun z : ℤ√(-1) => Even z.re ∧ Even z.im)
      (fun _ _ ⟨a1, a2⟩ ⟨b1, b2⟩ => ⟨by rw [Zsqrtd.re_add]; exact a1.add b1, by rw [Zsqrtd.im_add]; exact a2.add b2⟩)
      ⟨by rw [Zsqrtd.re_zero]; exact ⟨0, rfl⟩, by rw [Zsqrtd.im_zero]; exact ⟨0, rfl⟩⟩ fun x _ => ?_
    by_cases hx0 : x = 0; · subst hx0; rw [sub_zero, quarticChar_one hp4, sub_self, mul_zero, Zsqrtd.re_zero, Zsqrtd.im_zero]; exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
    by_cases hx1 : x = 1; · subst hx1; rw [quarticChar_one hp4, sub_self, zero_mul, Zsqrtd.re_zero, Zsqrtd.im_zero]; exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
    have hpar : ∀ {y : ZMod p}, y ≠ 0 → Even ((quarticChar p y - 1).re + (quarticChar p y - 1).im) := fun {y} hy => by
      unfold quarticChar; simp only [hy, ↓reduceDIte, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one, sub_zero]; simpa only [add_sub_right_comm] using hpow_par _
    obtain ⟨a, ha⟩ := hpar hx0; obtain ⟨b, hb⟩ := hpar (sub_ne_zero.mpr (Ne.symm hx1))
    set u := quarticChar p x - 1; set v := quarticChar p (1 - x) - 1
    exact ⟨⟨a * v.re + b * u.re - 2 * a * b, by simp only [Zsqrtd.re_mul, show u.im = 2 * a - u.re by omega, show v.im = 2 * b - v.re by omega]; ring⟩,
      ⟨b * u.re + a * v.re - u.re * v.re, by simp only [Zsqrtd.im_mul, show u.im = 2 * a - u.re by omega, show v.im = 2 * b - v.re by omega]; ring⟩⟩
  rw [Zsqrtd.re_add, Zsqrtd.re_natCast, Zsqrtd.im_add, Zsqrtd.im_natCast, add_zero] at hsum_even
  obtain ⟨k, hk⟩ := hsum_even.1; exact ⟨hnorm, ⟨k - (p / 2 : ℕ) - 1, by omega⟩, hsum_even.2⟩

/-- Uniqueness of `p = a ^ 2 + b ^ 2` (`Odd a`, `Even b`) for a prime `p`. -/
theorem eq_of_prime_eq_sq_add_sq {p a b x y : ℕ} (hp : p.Prime)
    (h1 : p = a ^ 2 + b ^ 2) (ha : Odd a) (_hb : Even b) (h2 : p = x ^ 2 + y ^ 2) (hx : Odd x) (hy : Even y) : a = x ∧ b = y := by
  have ha0 : a ≠ 0 := Nat.ne_of_gt (by obtain ⟨m, rfl⟩ := ha; omega); have hx0 : x ≠ 0 := Nat.ne_of_gt (by obtain ⟨m, rfl⟩ := hx; omega)
  have hb0 : b ≠ 0 := fun h0 => hp.not_isSquare ⟨a, by rw [h1, h0, zero_pow two_ne_zero, add_zero, sq]⟩
  have hprop : ∀ u v : ℕ, p = u ^ 2 + v ^ 2 → a * v = b * u → a = u := fun u v huv hrel => by
    have := Nat.eq_of_mul_eq_mul_left hp.pos (show p * a ^ 2 = p * u ^ 2 by rw [show p * a ^ 2 = a ^ 2 * u ^ 2 + (a * v) ^ 2 by rw [huv]; ring, hrel, h1]; ring); nlinarith
  have h1z : (p : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast h1
  have h2z : (p : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by exact_mod_cast h2
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (⟨(a : ℤ) ^ 2 - x ^ 2, by nlinarith⟩ : (p : ℤ) ∣ ((a : ℤ) * y - b * x) * ((a : ℤ) * y + b * x)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hbrah : ((a : ℤ) * x + b * y) ^ 2 + ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 := by rw [← hk]; nlinarith
    have hk0 : k = 0 := by_contra fun hkne => by
      have : 1 ≤ k ^ 2 := by rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with h | h <;> nlinarith
      nlinarith [sq_eq_zero_iff.mp (by nlinarith : ((a : ℤ) * x + b * y) ^ 2 = 0), show (0 : ℤ) < a * x by positivity, show (0 : ℤ) ≤ b * y by positivity]
    have hax := hprop x y h2 (by exact_mod_cast (by rw [hk0, mul_zero] at hk; linarith : (a : ℤ) * y = b * x)); exact ⟨hax, by nlinarith⟩
  · have hbrah : ((a : ℤ) * x - b * y) ^ 2 + ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 := by rw [← hk]; nlinarith
    have hkne : k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hk; nlinarith [show (0 : ℤ) < b * x by positivity, show (0 : ℤ) ≤ a * y by positivity]
    have : 1 ≤ k ^ 2 := by rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with h | h <;> nlinarith
    have hay := hprop y x (by rw [add_comm]; exact h2) (by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : ((a : ℤ) * x - b * y) ^ 2 = 0)))
    exact absurd hy (by rw [hay] at ha; exact Nat.not_even_iff_odd.mpr ha)

/-- Coordinates of `jacobiSum p` match `(a, b)` up to sign for `p = a ^ 2 + b ^ 2` (`Odd a`, `Even b`). -/
theorem jacobi_abs_eq_of_sq_add_sq {p a b : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hp_sq : p = a ^ 2 + b ^ 2) (ha : Odd a) (hb : Even b) :
    (jacobiSum p).re.natAbs = a ∧ (jacobiSum p).im.natAbs = b := by
  obtain ⟨hnorm, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := jacobi_norm_and_parity (p := p) hp4
  exact eq_of_prime_eq_sq_add_sq Fact.out (by zify; rw [sq_abs, sq_abs]; exact hnorm.symm)
    (Nat.odd_iff.mpr (by omega)) (even_iff_two_dvd.mpr ⟨(jacobiSum p).im.natAbs / 2, by omega⟩) hp_sq ha hb

/-! ### Block 2: Local Frobenius in `AddMonoidAlgebra (ZMod q) (ZMod p)` and Burde (1969) -/

/-- If `q = c ^ 2 + d ^ 2` is prime (`q ≡ 1 [MOD 4]`) and `Odd c`, then `(c / q) = 1`. -/
theorem legendreSym_odd_sum_two_sq_eq_one {q c d : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1) (hq : q = c ^ 2 + d ^ 2) (hc : Odd c) :
    legendreSym q (c : ℤ) = 1 := by
  have hcop : Nat.Coprime d c := by
    rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp (show (d.gcd c) ^ 2 ∣ q by rw [hq]; exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right d c) 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d c) 2)) with h1 | hqeq
    · exact Nat.coprime_iff_gcd_eq_one.mpr (by nlinarith)
    · exact absurd ⟨d.gcd c, by rw [← hqeq, sq]⟩ (Fact.out : q.Prime).not_isSquare
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.quadratic_reciprocity_one_mod_four' hc hq4,
    jacobiSym.mod_left' (by rw [hq]; push_cast; rw [show (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (d : ℤ) ^ 2 + (c : ℤ) * c by ring, Int.add_mul_emod_self_left] : ((q : ℤ) % c) = (((d : ℤ) ^ 2) % c)),
    jacobiSym.sq_one' (by exact_mod_cast hcop)]

private theorem int_eq_of_zmod_eq_pm_one {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {x y : ℤ}
    (hx : x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) (h : (x : ZMod q) = (y : ZMod q)) : x = y := by
  have hne1 := neg_one_ne_one_zmod_prime (q := q) hq2
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] at h <;>
    first | rfl | exact absurd h hne1 | exact absurd h.symm hne1 | exact absurd h one_ne_zero | exact absurd h (neg_ne_zero.mpr one_ne_zero)
private theorem legendreSym_eq_of_pow {p : ℕ} {a v : ℤ} (hp2 : p ≠ 2) (hv : v = 1 ∨ v = -1)
    (h : (a : ZMod p) ^ (p / 2) = (v : ZMod p)) [Fact p.Prime] : legendreSym p a = v := by
  rw [← legendreSym.eq_pow] at h
  exact (int_eq_of_zmod_eq_pm_one (q := p) hp2 hv (by rw [jacobiSym.legendreSym.to_jacobiSym]; exact jacobiSym.trichotomy _ _) h.symm).symm
private theorem legendreSym_sign_inv {p q a b c d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hq4 : q % 4 = 1) (hleg : legendreSym q (p : ℤ) = 1) (hp : p = a ^ 2 + b ^ 2) (hq : q = c ^ 2 + d ^ 2) (hc : Odd c)
    {x y : ℤ} (hx : x.natAbs = a) (hy : y.natAbs = b) : legendreSym q (x * c + y * d) = legendreSym q ((a * c + b * d : ℕ) : ℤ) := by
  have hm1 : legendreSym q (-1) = 1 := by rw [legendreSym.at_neg_one (by omega : q ≠ 2), ZMod.χ₄_nat_one_mod_four hq4]
  have hsub : legendreSym q ((a : ℤ) * c - b * d) = legendreSym q ((a : ℤ) * c + b * d) := by
    have hprod : ((a : ℤ) * c + b * d) * ((a : ℤ) * c - b * d) = (p : ℤ) * c ^ 2 + (-((b : ℤ) ^ 2)) * q := by
      have hpz : (p : ℤ) = a ^ 2 + b ^ 2 := by exact_mod_cast hp
      have hqz : (q : ℤ) = c ^ 2 + d ^ 2 := by exact_mod_cast hq
      nlinarith
    have h1 : legendreSym q ((a : ℤ) * c + b * d) * legendreSym q ((a : ℤ) * c - b * d) = 1 := by
      rw [← legendreSym.mul, hprod, legendreSym.mod, Int.add_mul_emod_self_right, ← legendreSym.mod, legendreSym.mul, hleg, one_mul, sq, legendreSym.mul, legendreSym_odd_sum_two_sq_eq_one hq4 hq hc]; norm_num
    rcases (by rw [jacobiSym.legendreSym.to_jacobiSym]; exact jacobiSym.trichotomy _ _ :
      legendreSym q ((a : ℤ) * c + b * d) = 0 ∨ legendreSym q ((a : ℤ) * c + b * d) = 1 ∨ legendreSym q ((a : ℤ) * c + b * d) = -1) with h | h | h <;> rw [h] at h1 ⊢ <;> omega
  push_cast; rcases (by rcases Int.natAbs_eq x with h | h <;> omega : x = a ∨ x = -(a : ℤ)) with rfl | rfl <;>
    rcases (by rcases Int.natAbs_eq y with h | h <;> omega : y = b ∨ y = -(b : ℤ)) with rfl | rfl
  · rfl
  · rw [show (a : ℤ) * c + -(b : ℤ) * d = (a : ℤ) * c - b * d by ring]; exact hsub
  · rw [show -(a : ℤ) * c + b * d = (-1) * ((a : ℤ) * c - b * d) by ring, legendreSym.mul, hm1, one_mul, hsub]
  · rw [show -(a : ℤ) * c + -(b : ℤ) * d = (-1) * ((a : ℤ) * c + b * d) by ring, legendreSym.mul, hm1, one_mul]

private theorem burde_one_side {p q a b c d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hleg : legendreSym q (p : ℤ) = 1)
    (hp : p = a ^ 2 + b ^ 2) (ha : Odd a) (hb : Even b) (hq : q = c ^ 2 + d ^ 2) (hc : Odd c) :
    quarticSym q p * quarticSym p q = legendreSym q ((a * c + b * d : ℕ) : ℤ) := by
  have hp_p : p.Prime := Fact.out; have hq_p : q.Prime := Fact.out; have hq5 : 5 ≤ q := by have := hq_p.two_le; omega
  have hc0 : (c : ZMod q) ≠ 0 := fun h0 => by obtain ⟨m, rfl⟩ := hc; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (2 * m + 1) q).mp h0); nlinarith
  set ω₄ : ZMod q := (d : ZMod q) * (c : ZMod q)⁻¹
  have hω₄ : ω₄ * ω₄ = ((-1 : ℤ) : ZMod q) := by
    have hd2 : (d : ZMod q) ^ 2 = -((c : ZMod q) ^ 2) := eq_neg_of_add_eq_zero_right (by have h0 : ((c ^ 2 + d ^ 2 : ℕ) : ZMod q) = 0 := (by rw [← hq, ZMod.natCast_self]); push_cast at h0; exact h0)
    simp only [ω₄, Int.cast_neg, Int.cast_one]
    rw [show (d : ZMod q) * (c : ZMod q)⁻¹ * ((d : ZMod q) * (c : ZMod q)⁻¹) = -(((c : ZMod q) * (c : ZMod q)⁻¹) ^ 2) by linear_combination ((c : ZMod q)⁻¹) ^ 2 * hd2, mul_inv_cancel₀ hc0, one_pow]
  set φ : ℤ√(-1) →+* ZMod q := Zsqrtd.lift ⟨ω₄, hω₄⟩; set ψ : ZMod p → ZMod q := fun x => φ (quarticChar p x)
  have hψ1 : ψ 1 = 1 := by simp only [ψ, quarticChar_one hp4, map_one]
  have hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y := fun x y => by simp only [ψ, quarticChar_mul hp4, map_mul]
  let R := AddMonoidAlgebra (ZMod q) (ZMod p)
  have : CharP R q := ⟨fun n => ⟨fun h => (ZMod.natCast_eq_zero_iff n q).mp (by have h0 := congrArg (fun f : R => f.coeff 0) h; rwa [AddMonoidAlgebra.coeff_natCast, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, zero_apply] at h0),
    fun hd => AddMonoidAlgebra.coeff_injective (by ext m; rw [AddMonoidAlgebra.coeff_natCast, (ZMod.natCast_eq_zero_iff n q).mpr hd, Finsupp.single_zero, AddMonoidAlgebra.coeff_zero])⟩⟩
  set G : R := ∑ x : ZMod p, AddMonoidAlgebra.single x (ψ x)
  let Φ : AddMonoidAlgebra (ℤ√(-1)) (ZMod p) →+* R :=
    AddMonoidAlgebra.liftNCRingHom ((AddMonoidAlgebra.singleZeroRingHom (R := ZMod q) (M := ZMod p)).comp φ) (AddMonoidAlgebra.of (ZMod q) (ZMod p)) (fun _ _ => Commute.all _ _)
  have hΦ_single : ∀ (x : ZMod p) (z : ℤ√(-1)), Φ (AddMonoidAlgebra.single x z) = AddMonoidAlgebra.single x (φ z) := fun x z => by
    simp only [Φ, AddMonoidAlgebra.liftNCRingHom_single]; change AddMonoidAlgebra.single 0 (φ z) * AddMonoidAlgebra.single x 1 = _; rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hGq_alg : G ^ q = ((p : ZMod q) * φ (jacobiSum p) ^ 2) ^ ((q - 1) / 4) • G := by
    have hΦ_smul : ∀ (z : ℤ√(-1)) (f : AddMonoidAlgebra (ℤ√(-1)) (ZMod p)), Φ (z • f) = φ z • Φ f := fun z f => by
      rw [show z • f = AddMonoidAlgebra.single (0 : ZMod p) z * f by conv_lhs => rw [← one_mul f, ← smul_mul_assoc, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one],
        map_mul, hΦ_single, show AddMonoidAlgebra.single (0 : ZMod p) (φ z) * Φ f = φ z • Φ f by conv_rhs => rw [← one_mul (Φ f), ← smul_mul_assoc, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one]]
    have h := congrArg Φ ((gauss_algebra_identities hp4).2 ((q - 1) / 4))
    rw [map_pow, hΦ_smul, show Φ (∑ x : ZMod p, AddMonoidAlgebra.single x (quarticChar p x)) = G by rw [map_sum]; exact Finset.sum_congr rfl fun x _ => hΦ_single x _,
      show 4 * ((q - 1) / 4) + 1 = q by omega, map_pow, map_mul, map_natCast, map_pow] at h; exact h
  have hq_ne0_p : (q : ZMod p) ≠ 0 := fun h0 => hpq ((Nat.prime_dvd_prime_iff_eq hp_p hq_p).mp ((ZMod.natCast_eq_zero_iff q p).mp h0))
  have hFrob : G ^ q = (ψ (q : ZMod p))⁻¹ • G := by
    have hψq_inv : ψ ((q : ZMod p)⁻¹) = (ψ (q : ZMod p))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hψmul, mul_inv_cancel₀ hq_ne0_p, hψ1])
    calc G ^ q = ∑ x : ZMod p, AddMonoidAlgebra.single ((q : ZMod p) * x) (ψ x) := (sum_pow_char q Finset.univ _).trans (Finset.sum_congr rfl fun x _ => by rw [AddMonoidAlgebra.single_pow, ZMod.pow_card, nsmul_eq_mul])
      _ = ∑ y : ZMod p, AddMonoidAlgebra.single y (ψ ((q : ZMod p)⁻¹ * y)) := Fintype.sum_equiv (Equiv.mulLeft₀ (q : ZMod p) hq_ne0_p) _ _ fun x => by simp only [Equiv.mulLeft₀_apply, inv_mul_cancel_left₀ hq_ne0_p]
      _ = (ψ (q : ZMod p))⁻¹ • G := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [hψmul, hψq_inv, AddMonoidAlgebra.smul_single']
  have hscalar : (ψ (q : ZMod p))⁻¹ = (p : ZMod q) ^ ((q - 1) / 4) * φ (jacobiSum p) ^ ((q - 1) / 2) := by
    have h := congrArg (fun f : R => f.coeff 1) (hFrob.symm.trans hGq_alg)
    change (ψ (q : ZMod p))⁻¹ * G.coeff 1 = ((p : ZMod q) * φ (jacobiSum p) ^ 2) ^ ((q - 1) / 4) * G.coeff 1 at h
    rw [coeff_sum_single ψ 1, hψ1, mul_one, mul_one, mul_pow, ← pow_mul, show 2 * ((q - 1) / 4) = (q - 1) / 2 by omega] at h; exact h
  have hψq_val : (ψ (q : ZMod p))⁻¹ = (quarticSym p q : ZMod q) := by
    have hleg_pq : legendreSym p (q : ℤ) = 1 := by rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := q) hp4 (by omega), hleg]
    have hq_sq : IsSquare (q : ZMod p) := by have hsq := (legendreSym.eq_one_iff p (by rw [Int.cast_natCast]; exact hq_ne0_p)).mp hleg_pq; rwa [Int.cast_natCast] at hsq
    rw [show ψ (q : ZMod p) = (quarticSym p q : ZMod q) by simp only [ψ, quarticChar_eq_quarticSym hp4 hq_ne0_p hq_sq, map_intCast]]
    unfold quarticSym; split_ifs <;> first | rw [Int.cast_one, inv_one] | rw [Int.cast_neg, Int.cast_one, inv_neg, inv_one]
  have hφ_eq : φ (jacobiSum p) = (c : ZMod q)⁻¹ * (((jacobiSum p).re * c + (jacobiSum p).im * d : ℤ) : ZMod q) := by
    simp only [φ, Zsqrtd.lift_apply_apply, ω₄, Int.cast_add, Int.cast_mul, Int.cast_natCast]; field_simp [hc0]
  have hc_pow : ((c : ZMod q)⁻¹) ^ ((q - 1) / 2) = 1 := by
    have h1 := legendreSym.eq_pow q (c : ℤ); rw [legendreSym_odd_sum_two_sq_eq_one hq4 hq hc, Int.cast_one, Int.cast_natCast, show q / 2 = (q - 1) / 2 by omega] at h1; rw [inv_pow, ← h1, inv_one]
  obtain ⟨habs_re, habs_im⟩ := jacobi_abs_eq_of_sq_add_sq (p := p) hp4 hp ha hb
  rw [hψq_val, ← quarticSym_cast hq4 hleg, hφ_eq, mul_pow, hc_pow, one_mul, show (q - 1) / 2 = q / 2 by omega, ← legendreSym.eq_pow,
    legendreSym_sign_inv hq4 hleg hp hq hc habs_re habs_im] at hscalar
  exact int_eq_of_zmod_eq_pm_one (q := q) (by omega) (by unfold quarticSym; split_ifs <;> norm_num) (by rw [jacobiSym.legendreSym.to_jacobiSym]; exact jacobiSym.trichotomy _ _) (by
    rw [Int.cast_mul, hscalar, ← mul_assoc, ← Int.cast_mul, show quarticSym q p * quarticSym q p = 1 by unfold quarticSym; split_ifs <;> norm_num, Int.cast_one, one_mul])

/-- **Burde's rational biquadratic reciprocity law (1969)**: for distinct primes `p, q ≡ 1 [MOD 4]`
with `(p / q) = 1`, `p = a^2 + b^2`, `q = c^2 + d^2` (`Odd a`, `Even b`, `Odd c`, `Even d`),
`(p / q)₄ · (q / p)₄ = ((a c + b d) / q) = ((a c + b d) / p)`. -/
theorem burde_biquadratic_reciprocity {p q a b c d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hleg : legendreSym q (p : ℤ) = 1)
    (hp : p = a ^ 2 + b ^ 2) (ha : Odd a) (hb : Even b) (hq : q = c ^ 2 + d ^ 2) (hc : Odd c) (hd : Even d) :
    quarticSym q p * quarticSym p q = legendreSym q ((a * c + b * d : ℕ) : ℤ) ∧
    quarticSym q p * quarticSym p q = legendreSym p ((a * c + b * d : ℕ) : ℤ) := by
  have h2 := burde_one_side hpq.symm hq4 hp4 (by rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := q) hp4 (by omega), hleg]) hq hc hd hp ha
  rw [mul_comm (quarticSym p q), show c * a + d * b = a * c + b * d by ring] at h2; exact ⟨burde_one_side hpq hp4 hq4 hleg hp ha hb hq hc, h2⟩

/-! ### Block 3: Biquadratic `σ`-digraph obstructions and Gauss–Lehmer for `q = 5` -/

private theorem sigma_euler_split' {p α : ℕ} (hp : p.Prime) (hα : α % 4 = 1) : σ 1 (p ^ α) = σ 1 (p ^ ((α + 1) / 2 - 1)) * (p ^ ((α + 1) / 2) + 1) := by
  set k := (α + 1) / 2
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp, show α + 1 = 2 * k by omega, sum_range_mul_eq, show k - 1 + 1 = k by omega, mul_comm]; congr 1; rw [sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm]
private theorem exists_sq_add_sq_odd_even {r : ℕ} (hr : r.Prime) (hr4 : r % 4 = 1) : ∃ c d : ℕ, r = c ^ 2 + d ^ 2 ∧ Odd c ∧ Even d := by
  have : Fact r.Prime := ⟨hr⟩; obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := r) (by omega)
  rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy
  · obtain ⟨k, hk⟩ := (hx.pow_of_ne_zero two_ne_zero).add (hy.pow_of_ne_zero two_ne_zero); omega
  · exact ⟨y, x, by omega, hy, hx⟩
  · exact ⟨x, y, hxy.symm, hx, hy⟩
  · obtain ⟨k, hk⟩ := (hx.pow (n := 2)).add_odd (hy.pow (n := 2)); omega
private theorem not_dvd_sigma_prime_pow {q a : ℕ} (hq : q.Prime) : ¬ (q ∣ σ 1 (q ^ a)) := fun hdvd => by
  have h := (hq.dvd_iff_one_le_factorization (ArithmeticFunction.sigma_pos _ _ (pow_ne_zero _ hq.ne_zero)).ne').mp hdvd; rw [valuation_sigma_self_pow hq] at h; omega
private theorem quarticSym_eq_one_of_even_sigma {q r a : ℕ} [Fact r.Prime] (hq : q.Prime) (hr4 : r % 4 = 1) (hqr : q ≠ r) (ha : Even a) (hdvd : r ∣ σ 1 (q ^ a)) : quarticSym r q = 1 :=
  (quarticSym_eq_one_iff_exists_pow_four hr4 (fun h => hqr ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp ((ZMod.natCast_eq_zero_iff q r).mp h)).symm)).mpr <| by
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using (non_euler_sigma_edge_power_residue hq Fact.out (by omega) ha hdvd).2.2.2 2
private theorem quarticSym_branch_B_five_mod_eight {p α r : ℕ} [Fact r.Prime] (hp : p.Prime) (hp4 : p % 4 = 1) (hα : α % 4 = 1)
    (hr8 : r % 8 = 5) (hrB : r ∣ p ^ ((α + 1) / 2) + 1) : quarticSym r p = -1 := by
  have hr : r.Prime := Fact.out; have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hno := (euler_sigma_edge_power_residue hp hp4 hα hr (by omega) (by rw [sigma_euler_split' hp hα]; exact dvd_mul_of_dvd_right hrB _)).2.2.2.2 hrB |>.2.2
  have ht2 : (r - 1).factorization 2 = 2 := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mp (⟨(r - 1) / 4, by omega⟩ : 2 ^ 2 ∣ r - 1)
    have : ¬ (3 ≤ (r - 1).factorization 2) := fun h3 => by have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mpr h3; omega
    omega
  rw [ht2, show (2 : ℕ) ^ 2 = 4 by decide] at hno
  unfold quarticSym; split_ifs with h
  · exact absurd ((quarticSym_eq_one_iff_exists_pow_four (by omega) fun h0 => hr.not_dvd_one ((Nat.dvd_add_right (((ZMod.natCast_eq_zero_iff p r).mp h0).trans (dvd_pow_self p (by omega)))).mp hrB)).mp (by unfold quarticSym; simp only [h, ↓reduceIte])) hno
  · rfl

/-- **Non-Euler biquadratic 2-cycle obstruction**: primes `q, r ≠ P.p` (`≡ 1 [MOD 4]`) with Burde
symbol `((a c + b d) / r) = -1` cannot form a 2-cycle `q ↔ r` in the `σ`-digraph. -/
theorem no_non_euler_two_cycle_one_mod_four_of_burde_neg {n q r a b c d : ℕ}
    (P : OddPerfectParams n) [Fact q.Prime] [Fact r.Prime] (hqp : q ≠ P.p) (hrp : r ≠ P.p)
    (hq4 : q % 4 = 1) (hr4 : r % 4 = 1) (hq : q = a ^ 2 + b ^ 2) (ha : Odd a) (hb : Even b)
    (hr : r = c ^ 2 + d ^ 2) (hc : Odd c) (hd : Even d) (hburde : legendreSym r ((a * c + b * d : ℕ) : ℤ) = -1) :
    ¬ (sigmaEdge n q r ∧ sigmaEdge n r q) := by
  rintro ⟨h1, h2⟩; have hq_p : q.Prime := Fact.out; have hr_p : r.Prime := Fact.out
  have hqr : q ≠ r := by rintro rfl; exact not_dvd_sigma_prime_pow hq_p h1.2.2
  have hqev := even_val_of_ne_euler P hq_p hqp; have ⟨e, he⟩ := hqev
  have hB := (burde_biquadratic_reciprocity hqr hq4 hr4 (legendreSym_eq_one_of_dvd_sigma_even (r := r) hq_p hqr (by have h1' := h1.2.2; rwa [he, ← two_mul] at h1')) hq ha hb hr hc hd).1
  rw [quarticSym_eq_one_of_even_sigma hq_p hr4 hqr hqev h1.2.2, quarticSym_eq_one_of_even_sigma hr_p hq4 hqr.symm (even_val_of_ne_euler P hr_p hrp) h2.2.2, hburde] at hB
  exact absurd hB (by decide)

/-- **Euler biquadratic 2-cycle obstruction** (sharp guard `r % 8 = 1` on Branch 1; Branch 2 forbids
return edges from Branch-B primes `r ≡ 5 [MOD 8]` with Burde symbol `+1`). -/
theorem no_euler_two_cycle_one_mod_four_burde {n r a b c d : ℕ}
    (P : OddPerfectParams n) [Fact P.p.Prime] [Fact r.Prime] (hr4 : r % 4 = 1)
    (hp : P.p = a ^ 2 + b ^ 2) (ha : Odd a) (hb : Even b) (hr : r = c ^ 2 + d ^ 2) (hc : Odd c) (hd : Even d) :
    (r % 8 = 1 → legendreSym r ((a * c + b * d : ℕ) : ℤ) = -1 → ¬ (sigmaEdge n P.p r ∧ sigmaEdge n r P.p)) ∧
    (r % 8 = 5 → r ∣ P.p ^ ((P.α + 1) / 2) + 1 → legendreSym r ((a * c + b * d : ℕ) : ℤ) = 1 → ¬ sigmaEdge n r P.p) := by
  have hr_p : r.Prime := Fact.out
  have hret : P.p ≠ r → sigmaEdge n r P.p → quarticSym r P.p = legendreSym r ((a * c + b * d : ℕ) : ℤ) := fun hne hrp => by
    have hrev := even_val_of_ne_euler P hr_p hne.symm; have ⟨e, he⟩ := hrev
    have hleg : legendreSym r (P.p : ℤ) = 1 := by
      rw [legendreSym.quadratic_reciprocity_one_mod_four (p := P.p) (q := r) P.hp4 (by omega)]
      exact legendreSym_eq_one_of_dvd_sigma_even (r := P.p) hr_p hne.symm (by have hrp' := hrp.2.2; rwa [he, ← two_mul] at hrp')
    have hB := (burde_biquadratic_reciprocity hne P.hp4 hr4 hleg hp ha hb hr hc hd).1
    rwa [quarticSym_eq_one_of_even_sigma hr_p P.hp4 hne.symm hrev hrp.2.2, mul_one] at hB
  refine ⟨fun hr8 hburde ⟨hpr, hrp⟩ => ?_, fun hr8 hrB hburde hrp => ?_⟩
  · have hsig : r ∣ σ 1 (P.p ^ P.α) := by have hpr' := hpr.2.2; rwa [factorization_euler_prime P] at hpr'
    have hne : P.p ≠ r := by rintro rfl; exact not_dvd_sigma_prime_pow P.hp_prime hsig
    have hq1 : quarticSym r P.p = 1 := (quarticSym_eq_one_iff_exists_pow_four hr4 (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr_p P.hp_prime).mp ((ZMod.natCast_eq_zero_iff P.p r).mp h)).symm)).mpr
      ((euler_sigma_edge_power_residue P.hp_prime P.hp4 P.hα4 hr_p (by omega) hsig).2.2.1 hr8)
    have hB := hret hne hrp; rw [hq1, hburde] at hB; exact absurd hB (by decide)
  · have hne : P.p ≠ r := by rintro rfl; exact P.hp_prime.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self P.p (by have := P.hα4; omega))).mp hrB)
    have hB := hret hne hrp; rw [quarticSym_branch_B_five_mod_eight P.hp_prime P.hp4 P.hα4 hr8 hrB, hburde] at hB; exact absurd hB (by decide)

/-- **Gauss–Lehmer criterion for `q = 5`** (mandatory guard `r ≠ 5`): for a prime `r ≠ 5`,
`r ≡ 1 [MOD 4]`, `r = c^2 + d^2` (`Odd c`, `Even d`), `5` is a 4th power mod `r` iff `5 ∣ d`. -/
theorem quarticSym_five_iff {r c d : ℕ} [Fact r.Prime] (hr5 : r ≠ 5) (hr4 : r % 4 = 1)
    (hr : r = c ^ 2 + d ^ 2) (hc : Odd c) (hd : Even d) : (∃ y : ZMod r, y ^ 4 = (5 : ZMod r)) ↔ 5 ∣ d := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have hr_p : r.Prime := Fact.out
  have h50 : (5 : ZMod r) ≠ 0 := fun h => hr5 ((Nat.prime_dvd_prime_iff_eq hr_p (by norm_num)).mp ((ZMod.natCast_eq_zero_iff 5 r).mp h))
  have hr5m : r % 5 ≠ 0 := fun h => hr5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hr_p).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hrm : r % 5 = (c % 5 * (c % 5) + d % 5 * (d % 5)) % 5 := by rw [hr, Nat.add_mod, sq, sq, Nat.mul_mod c c, Nat.mul_mod d d, Nat.mod_add_mod, Nat.add_mod_mod]
  have hl0 : legendreSym 5 0 = 0 := legendreSym.at_zero 5; have hl1 : legendreSym 5 1 = 1 := legendreSym.at_one 5
  have hl2 : legendreSym 5 2 = -1 := legendreSym_eq_of_pow (by decide) (Or.inr rfl) (by decide)
  have hl3 : legendreSym 5 3 = -1 := legendreSym_eq_of_pow (by decide) (Or.inr rfl) (by decide)
  have hl4 : legendreSym 5 4 = 1 := legendreSym_eq_of_pow (by decide) (Or.inl rfl) (by decide)
  have hq5_1 : quarticSym 5 1 = 1 := by unfold quarticSym; decide
  have hq5_4 : quarticSym 5 4 = -1 := by unfold quarticSym; decide
  have hBurde : legendreSym 5 (r : ℤ) = 1 → quarticSym r 5 * quarticSym 5 ((c % 5 * (c % 5) + d % 5 * (d % 5)) % 5) = legendreSym 5 (((c % 5 + 2 * (d % 5)) % 5 : ℕ) : ℤ) := fun hleg5 => by
    have hB := (burde_biquadratic_reciprocity hr5.symm (by decide) hr4 (by rw [legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := r) (by decide) (by omega), hleg5]) (by decide : 5 = 1 ^ 2 + 2 ^ 2) ⟨0, rfl⟩ ⟨1, rfl⟩ hr hc hd).2
    rw [show quarticSym 5 r = quarticSym 5 (r % 5) by unfold quarticSym; rw [ZMod.natCast_mod], legendreSym.mod 5, show ((1 * c + 2 * d : ℕ) : ℤ) % (5 : ℕ) = (((c % 5 + 2 * (d % 5)) % 5 : ℕ) : ℤ) by omega, hrm] at hB; exact hB
  have hcm : c % 5 < 5 := Nat.mod_lt c (by decide); have hdm : d % 5 < 5 := Nat.mod_lt d (by decide)
  refine ⟨fun ⟨y, hy⟩ => ?_, fun h5d => ?_⟩
  · have hleg_5r : legendreSym 5 (r : ℤ) = 1 := by
      rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := r) (by decide) (by omega)]
      exact (legendreSym.eq_one_iff r (by rw [Int.cast_natCast, Nat.cast_ofNat]; exact h50)).mpr ⟨y ^ 2, by rw [Int.cast_natCast, ← sq, ← pow_mul]; exact hy.symm⟩
    have hB := hBurde hleg_5r; rw [(quarticSym_eq_one_iff_exists_pow_four hr4 h50).mpr ⟨y, hy⟩, one_mul] at hB
    rw [legendreSym.mod 5, show ((r : ℤ) % (5 : ℕ)) = ((r % 5 : ℕ) : ℤ) by omega, hrm] at hleg_5r
    by_contra hndvd; have hd0 : d % 5 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    interval_cases c % 5 <;> interval_cases d % 5 <;> first | (norm_num at hd0; done) | (norm_num [hl0, hl1, hl2, hl3, hl4] at hleg_5r; done) | norm_num [hl0, hl1, hl2, hl3, hl4, hq5_1, hq5_4] at hB
  · have hdv : d % 5 = 0 := Nat.mod_eq_zero_of_dvd h5d; have hcv0 : c % 5 ≠ 0 := fun h => by rw [h, hdv] at hrm; omega
    have hB := hBurde (by rw [legendreSym.mod 5, show ((r : ℤ) % (5 : ℕ)) = ((r % 5 : ℕ) : ℤ) by omega, hrm, hdv]; interval_cases c % 5 <;> first | exact absurd rfl hcv0 | norm_num [hl1, hl4])
    rw [hdv] at hB; refine (quarticSym_eq_one_iff_exists_pow_four hr4 h50).mp ?_
    interval_cases c % 5 <;> first | exact absurd rfl hcv0 | (norm_num [hl1, hl2, hl3, hl4, hq5_1, hq5_4] at hB; linarith)

/-- Every prime `r ≡ 1 [MOD 4]` dividing `σ 1 (5 ^ (2 * e))` has the form `c^2 + 100 s^2` (`r ≥ 101`). -/
theorem sigma_five_even_prime_one_mod_four_form {r e : ℕ} (hr : r.Prime) (hr4 : r % 4 = 1) (hdvd : r ∣ σ 1 (5 ^ (2 * e))) :
    (∃ c s : ℕ, 1 ≤ c ∧ 1 ≤ s ∧ r = c ^ 2 + 100 * s ^ 2) ∧ 101 ≤ r := by
  have : Fact r.Prime := ⟨hr⟩; obtain ⟨c, d, hcd, hc, hd⟩ := exists_sq_add_sq_odd_even hr hr4
  have h5d : 5 ∣ d := (quarticSym_five_iff (by rintro rfl; exact not_dvd_sigma_prime_pow (by norm_num : Nat.Prime 5) hdvd) hr4 hcd hc hd).mp <| by
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide, Nat.cast_ofNat] using (non_euler_sigma_edge_power_residue (by norm_num) hr (by omega) ⟨e, by omega⟩ hdvd).2.2.2 2
  obtain ⟨k, rfl⟩ := hd; obtain ⟨s, rfl⟩ := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left (by rwa [← two_mul] at h5d)
  have hc1 : 1 ≤ c := by obtain ⟨m, rfl⟩ := hc; omega
  have hs1 : 1 ≤ s := by_contra fun h0 => hr.not_isSquare ⟨c, by nlinarith⟩
  exact ⟨⟨c, s, hc1, hs1, by nlinarith⟩, by nlinarith⟩

/-- Every prime `r ≡ 1 [MOD 8]` dividing `σ 1 (5 ^ a)` with `¬ 4 ∣ a + 1` has the form `c^2 + 400 t^2` (`r ≥ 401`). -/
theorem euler_five_sigma_prime_one_mod_eight_form {r a : ℕ} (hr : r.Prime) (hr8 : r % 8 = 1) (ha4 : ¬ 4 ∣ a + 1) (hdvd : r ∣ σ 1 (5 ^ a)) :
    (∃ c t : ℕ, 1 ≤ c ∧ 1 ≤ t ∧ r = c ^ 2 + 400 * t ^ 2) ∧ 401 ≤ r := by
  have : Fact r.Prime := ⟨hr⟩; obtain ⟨c, d, hcd, hc, hd⟩ := exists_sq_add_sq_odd_even hr (by omega)
  have h5d : 5 ∣ d := (quarticSym_five_iff (by omega) (by omega) hcd hc hd).mp <| by
    rcases (by rw [Nat.even_iff]; omega : Even a ∨ a % 4 = 1) with hev | ha1
    · simpa only [show (2 : ℕ) ^ 2 = 4 by decide, Nat.cast_ofNat] using (non_euler_sigma_edge_power_residue (by norm_num) hr (by omega) hev hdvd).2.2.2 2
    · simpa only [Nat.cast_ofNat] using (euler_sigma_edge_power_residue (by norm_num) (by decide) ha1 hr (by omega) hdvd).2.2.1 hr8
  have h4d : 4 ∣ d := by
    obtain ⟨m, rfl⟩ := hc; obtain ⟨k, rfl⟩ := hd; obtain ⟨u, hu⟩ := (Nat.even_mul_succ_self m).two_dvd
    have hsq : r = 8 * u + 1 + 4 * k ^ 2 := by rw [hcd]; linarith [show (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 by ring, show (k + k) ^ 2 = 4 * k ^ 2 by ring]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j, by omega⟩
    · have : (2 * j + 1) ^ 2 = 4 * j ^ 2 + 4 * j + 1 := by ring
      omega
  obtain ⟨t, rfl⟩ := (by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd h4d h5d
  have hc1 : 1 ≤ c := by obtain ⟨m, rfl⟩ := hc; omega
  have ht1 : 1 ≤ t := by_contra fun h0 => hr.not_isSquare ⟨c, by nlinarith⟩
  exact ⟨⟨c, t, hc1, ht1, by nlinarith⟩, by nlinarith⟩

/-! ### Block 4: Biquadratic bridge for `p ≡ 9 [MOD 16]` (75% of Euler primes) & anti-spoof -/

private theorem exists_prime_not_one_mod_eight_odd_val {M : ℕ} (hM : M % 8 = 5) :
    ∃ r ∈ M.primeFactors, (r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7) ∧ Odd (M.factorization r) := by
  by_contra h; push Not at h
  have hmod8 : ∀ a : ℕ, (a : ZMod 8) = ((a % 8 : ℕ) : ZMod 8) := fun a => by (conv_lhs => rw [← Nat.div_add_mod a 8]); push_cast; rw [show (8 : ZMod 8) = 0 by decide]; ring
  have hM1 : (M : ZMod 8) = 1 := by
    rw [show (M : ZMod 8) = ∏ r ∈ M.primeFactors, (r : ZMod 8) ^ M.factorization r by (conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : M ≠ 0)]); push_cast; rfl]
    refine Finset.prod_eq_one fun r hr => ?_
    have hr2 : r ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hr; omega
    rcases (by obtain ⟨m, hm⟩ := (Nat.prime_of_mem_primeFactors hr).odd_of_ne_two hr2; omega : r % 8 = 1 ∨ (r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7)) with h1 | h357
    · rw [hmod8 r, h1, Nat.cast_one, one_pow]
    · obtain ⟨j, hj⟩ := h r hr h357; rw [hmod8 r, hj, ← two_mul, pow_mul]
      rcases h357 with h3 | h5 | h7 <;> [rw [h3, show ((3 : ℕ) : ZMod 8) ^ 2 = 1 by decide]; rw [h5, show ((5 : ℕ) : ZMod 8) ^ 2 = 1 by decide]; rw [h7, show ((7 : ℕ) : ZMod 8) ^ 2 = 1 by decide]] <;> exact one_pow _
  rw [hmod8 M, hM] at hM1; exact absurd hM1 (by decide)

private theorem euler_prime_mem_factors {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n) : P.p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨P.hp_prime, by (conv_rhs => rw [P.hn_eq]); exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _, hperf.2.ne'⟩

private theorem quartic_escape_bridge {n r₀ : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hr₀ : r₀ ∈ n.primeFactors) (hno4 : ¬ ∃ y : ZMod P.p, y ^ 4 = (r₀ : ZMod P.p)) :
    ∃ w₁ ∈ n.primeFactors, ∃ q₁ ∈ n.primeFactors, w₁ ≠ P.p ∧ q₁ ≠ P.p ∧
      (¬ ∃ y : ZMod P.p, y ^ 4 = (w₁ : ZMod P.p)) ∧ (∃ y : ZMod P.p, y ^ 4 = (q₁ : ZMod P.p)) ∧ sigmaEdge n w₁ q₁ := by
  classical
  set C : Finset ℕ := n.primeFactors.filter fun w => ¬ ∃ y : ZMod P.p, y ^ 4 = (w : ZMod P.p)
  have hσ : σ 1 n = 2 * n := ArithmeticFunction.sigma_one_apply n ▸ (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hcut : ∃ w₁ ∈ C, ∃ q₁ ∈ n.primeFactors, q₁ ∉ C ∧ sigmaEdge n w₁ q₁ := by_contra fun h => by
    push Not at h
    have hEq : C = n.primeFactors := closed_eq_primeFactors hperf.2.ne' hσ (Finset.filter_subset _ _)
      ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, hno4⟩⟩ fun q hq r hr hdvd => by_contra fun hrC => h q hq r hr hrC ⟨Finset.filter_subset _ _ hq, hr, hdvd⟩
    have hpC : P.p ∈ C := hEq.symm ▸ euler_prime_mem_factors hperf P
    exact (Finset.mem_filter.mp hpC).2 ⟨0, by rw [zero_pow (by decide)]; exact (ZMod.natCast_self P.p).symm⟩
  obtain ⟨w₁, hw₁C, q₁, hq₁S, hq₁NotC, hedge⟩ := hcut; obtain ⟨hw₁S, hw₁No4⟩ := Finset.mem_filter.mp hw₁C
  have hw₁p : w₁ ≠ P.p := by rintro rfl; exact hw₁No4 ⟨0, by rw [zero_pow (by decide)]; exact (ZMod.natCast_self P.p).symm⟩
  refine ⟨w₁, hw₁S, q₁, hq₁S, hw₁p, ?_, hw₁No4, by_contra fun h => hq₁NotC (Finset.mem_filter.mpr ⟨hq₁S, h⟩), hedge⟩
  rintro rfl; exact hw₁No4 (by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using
    (non_euler_sigma_edge_power_residue (Nat.prime_of_mem_primeFactors hw₁S) P.hp_prime (by have := P.hp4; omega) (even_val_of_ne_euler P (Nat.prime_of_mem_primeFactors hw₁S) hw₁p) hedge.2.2).2.2.2 2)

/-- **Biquadratic bridge for Euler primes `p ≡ 9 [MOD 16]`** (pushing coverage with Front A1 to 75%
of Euler primes): forces a Branch-B prime `r₀ ∣ p^((α+1)/2) + 1` of odd valuation in `σ(p^α)`,
parity-cover edge `q₀ → r₀`, and for `r₀ ≡ 5 [MOD 8]` gives `quarticSym r₀ p = -1` and for Burde
symbol `+1` forbids `r₀ → p` and forces a quartic escape bridge `w₁ → q₁`. -/
theorem euler_nine_mod_sixteen_biquadratic_bridge {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hp16 : P.p % 16 = 9) :
    ∃ r₀ ∈ n.primeFactors, ∃ q₀ ∈ n.primeFactors, (r₀ % 8 = 3 ∨ r₀ % 8 = 5 ∨ r₀ % 8 = 7) ∧ r₀ ∣ P.p ^ ((P.α + 1) / 2) + 1 ∧
      Odd ((σ 1 (P.p ^ P.α)).factorization r₀) ∧ q₀ ≠ P.p ∧ q₀ ≠ r₀ ∧ sigmaEdge n q₀ r₀ ∧ Odd ((σ 1 (q₀ ^ n.factorization q₀)).factorization r₀) ∧
      (r₀ % 4 = 3 → ¬ sigmaEdge n r₀ P.p ∧ ∃ w₁ ∈ n.primeFactors, ∃ q₁ ∈ n.primeFactors, w₁ ≠ P.p ∧ q₁ ≠ P.p ∧
        (¬ ∃ y : ZMod P.p, y ^ 4 = (w₁ : ZMod P.p)) ∧ (∃ y : ZMod P.p, y ^ 4 = (q₁ : ZMod P.p)) ∧ sigmaEdge n w₁ q₁) ∧
      (r₀ % 8 = 5 → quarticSym r₀ P.p = -1 ∧ ∀ [Fact r₀.Prime] (a b c d : ℕ), P.p = a ^ 2 + b ^ 2 → Odd a → Even b →
        r₀ = c ^ 2 + d ^ 2 → Odd c → Even d → legendreSym r₀ ((a * c + b * d : ℕ) : ℤ) = 1 → ¬ sigmaEdge n r₀ P.p ∧
        ∃ w₁ ∈ n.primeFactors, ∃ q₁ ∈ n.primeFactors, w₁ ≠ P.p ∧ q₁ ≠ P.p ∧
          (¬ ∃ y : ZMod P.p, y ^ 4 = (w₁ : ZMod P.p)) ∧ (∃ y : ZMod P.p, y ^ 4 = (q₁ : ZMod P.p)) ∧ sigmaEdge n w₁ q₁) := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩; set k := (P.α + 1) / 2
  have hpk16 : P.p ^ k % 16 = 9 := by
    have hp2 : P.p ^ 2 % 16 = 1 := by rw [Nat.pow_mod, hp16]
    obtain ⟨m, hm⟩ : Odd k := ⟨(P.α - 1) / 4, by have := P.hα4; omega⟩; rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2, hp16]; norm_num
  set M := (P.p ^ k + 1) / 2; obtain ⟨r₀, hr₀M, hr₀8, hr₀_oddM⟩ := exists_prime_not_one_mod_eight_odd_val (by omega : M % 8 = 5)
  have hr₀_p : r₀.Prime := Nat.prime_of_mem_primeFactors hr₀M; have : Fact r₀.Prime := ⟨hr₀_p⟩; have hr₀2 : r₀ ≠ 2 := by omega
  have hr₀B : r₀ ∣ P.p ^ k + 1 := (Nat.dvd_of_mem_primeFactors hr₀M).trans ⟨2, by omega⟩
  have hr₀p : r₀ ≠ P.p := by rintro rfl; exact P.hp_prime.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self P.p (by have := P.hα4; omega))).mp hr₀B)
  have hr₀_sig : r₀ ∣ σ 1 (P.p ^ P.α) := by rw [sigma_euler_split' P.hp_prime P.hα4]; exact dvd_mul_of_dvd_right hr₀B _
  have hr₀_ndvd_A : ¬ (r₀ ∣ σ 1 (P.p ^ (k - 1))) := fun hrA =>
    have hspec := euler_sigma_edge_power_residue P.hp_prime P.hp4 P.hα4 hr₀_p hr₀2 hr₀_sig
    neg_one_ne_one_zmod_prime hr₀2 ((hspec.2.2.2.2 hr₀B).2.1.symm.trans (hspec.2.2.2.1 hrA).1)
  have hr₀_odd_sig : Odd ((σ 1 (P.p ^ P.α)).factorization r₀) := by
    have hA0 : σ 1 (P.p ^ (k - 1)) ≠ 0 := (ArithmeticFunction.sigma_pos _ _ (pow_ne_zero _ P.hp_prime.ne_zero)).ne'
    have hval : (σ 1 (P.p ^ P.α)).factorization r₀ = M.factorization r₀ := by
      rw [sigma_euler_split' P.hp_prime P.hα4, show P.p ^ k + 1 = 2 * M by omega, Nat.factorization_mul hA0 (mul_ne_zero two_ne_zero (by omega)), add_apply,
        Nat.factorization_mul two_ne_zero (by omega), add_apply, Nat.factorization_eq_zero_of_not_dvd hr₀_ndvd_A, Nat.prime_two.factorization, Finsupp.single_apply]; simp only [hr₀2, ↓reduceIte, zero_add]
    exact hval.symm ▸ hr₀_oddM
  have hp_mem := euler_prime_mem_factors hperf P
  have hr₀_mem : r₀ ∈ n.primeFactors := by
    have hσn : σ 1 n = 2 * n := ArithmeticFunction.sigma_one_apply n ▸ (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have hsig_dvd : σ 1 (P.p ^ P.α) ∣ 2 * n := by
      rw [← hσn, ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hperf.2.ne', ← factorization_euler_prime P]
      exact Finset.dvd_prod_of_mem (fun q => σ 1 (q ^ n.factorization q)) hp_mem
    rcases hr₀_p.dvd_mul.mp (hr₀_sig.trans hsig_dvd) with h2 | hn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr₀_p Nat.prime_two).mp h2) hr₀2
    · exact Nat.mem_primeFactors.mpr ⟨hr₀_p, hn, hperf.2.ne'⟩
  obtain ⟨q₀, hq₀_mem, hq₀p, hq₀_odd⟩ := parity_cover hodd hperf P hr₀_p hr₀2 hr₀p hp_mem (by rwa [factorization_euler_prime P])
  have hq₀_ne0 : (σ 1 (q₀ ^ n.factorization q₀)).factorization r₀ ≠ 0 := by obtain ⟨m, hm⟩ := hq₀_odd; omega
  refine ⟨r₀, hr₀_mem, q₀, hq₀_mem, hr₀8, hr₀B, hr₀_odd_sig, hq₀p, (by rintro rfl; exact hq₀_ne0 (valuation_sigma_self_pow hr₀_p _)),
    ⟨hq₀_mem, hr₀_mem, Nat.dvd_of_factorization_pos hq₀_ne0⟩, hq₀_odd, fun hr₀4 => ?_, fun hr₀5 => ?_⟩
  · have hleg := (euler_edge_legendre_neg_one_iff P.hp4 P.hα4 hr₀2 hr₀_sig).mpr ⟨hr₀4, hr₀B⟩
    exact ⟨no_euler_two_cycle_of_three_mod_four_dvd_B_half P hr₀_p hr₀4 hr₀B,
      quartic_escape_bridge hperf P hr₀_mem fun ⟨y, hy⟩ => (legendreSym.eq_neg_one_iff' P.p).mp hleg ⟨y ^ 2, by rw [← sq, ← pow_mul]; exact hy.symm⟩⟩
  · have hq_r₀p : quarticSym r₀ P.p = -1 := quarticSym_branch_B_five_mod_eight P.hp_prime P.hp4 P.hα4 hr₀5 hr₀B
    refine ⟨hq_r₀p, ?_⟩; intro _ a b c d hp_sq ha hb hr_sq hc hd hburde
    have hr₀0p : (r₀ : ZMod P.p) ≠ 0 := fun h => hr₀p ((Nat.prime_dvd_prime_iff_eq P.hp_prime hr₀_p).mp ((ZMod.natCast_eq_zero_iff r₀ P.p).mp h)).symm
    have hleg_pr₀ : legendreSym P.p (r₀ : ℤ) = 1 := (legendreSym.eq_one_or_neg_one P.p (a := (r₀ : ℤ)) (by rw [Int.cast_natCast]; exact hr₀0p)).resolve_right fun hm1 => by
      have := (euler_edge_legendre_neg_one_iff P.hp4 P.hα4 hr₀2 hr₀_sig).mp hm1; omega
    have hB := (burde_biquadratic_reciprocity hr₀p.symm P.hp4 (by omega)
      (by rw [legendreSym.quadratic_reciprocity_one_mod_four (p := P.p) (q := r₀) P.hp4 hr₀2, hleg_pr₀]) hp_sq ha hb hr_sq hc hd).1
    rw [hq_r₀p, hburde] at hB
    exact ⟨(no_euler_two_cycle_one_mod_four_burde P (by omega) hp_sq ha hb hr_sq hc hd).2 hr₀5 hr₀B hburde,
      quartic_escape_bridge hperf P hr₀_mem fun h => by have h1 := (quarticSym_eq_one_iff_exists_pow_four P.hp4 hr₀0p).mpr h; omega⟩

/-- **Concrete biquadratic & anti-spoof certificate**: witnesses `(13, 61)` (`Burde = +1`),
`(5, 61)` (`Burde = -1`), `(61, 97)` (`97 ∣ σ(61²)`, `97 ↛ 61`), `(89, 5)` (`89 ≡ 9 [16]`,
`5 ↛ 89`), `(73, 37)` (`73 ≡ 9 [16]`, sharp `r % 8 = 1` witness), and `¬ Nat.Perfect D`. -/
theorem descartes_biquadratic_sigma_filter :
    let D := (spoofValue descartesSpoof).natAbs
    haveI : Fact (Nat.Prime 61) := ⟨by norm_num⟩; haveI : Fact (Nat.Prime 97) := ⟨by norm_num⟩
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩; haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    IsSpoofPerfect descartesSpoof ∧ D = 198585576189 ∧ ¬ Nat.Perfect D ∧
    (quarticSym 61 13 = 1 ∧ quarticSym 13 61 = 1 ∧ legendreSym 61 (3 * 5 + 2 * 6) = 1) ∧
    (quarticSym 61 5 = -1 ∧ quarticSym 5 61 = 1 ∧ legendreSym 61 (1 * 5 + 2 * 6) = -1) ∧
    (97 ∣ σ 1 (61 ^ 2) ∧ legendreSym 97 (5 * 9 + 6 * 4) = -1 ∧ quarticSym 61 97 = -1 ∧ ∀ e : ℕ, ¬ (61 ∣ σ 1 (97 ^ (2 * e)))) ∧
    (89 % 16 = 9 ∧ 5 ∣ 89 + 1 ∧ quarticSym 5 89 = -1 ∧ legendreSym 5 (5 * 1 + 8 * 2) = 1 ∧ quarticSym 89 5 = -1 ∧ ∀ e : ℕ, ¬ (89 ∣ σ 1 (5 ^ (2 * e)))) ∧
    (73 % 16 = 9 ∧ 37 % 8 = 5 ∧ 37 ∣ σ 1 (73 ^ 1) ∧ 73 ∣ σ 1 (37 ^ 8) ∧ quarticSym 37 73 = -1 ∧ quarticSym 73 37 = 1 ∧ legendreSym 37 (3 * 1 + 8 * 6) = -1) := by
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩; have : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have : Fact (Nat.Prime 37) := ⟨by norm_num⟩; have : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  refine ⟨descartesSpoof_isSpoofPerfect, by unfold descartesSpoof spoofValue; norm_num, descartesSpoof_true_radical_eq_and_not_perfect.2,
    ⟨by unfold quarticSym; decide, by unfold quarticSym; decide, legendreSym_eq_of_pow (by decide) (Or.inl rfl) (by decide)⟩,
    ⟨by unfold quarticSym; decide, by unfold quarticSym; decide, legendreSym_eq_of_pow (by decide) (Or.inr rfl) (by decide)⟩,
    ⟨by rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]; norm_num [sum_range_succ],
      legendreSym_eq_of_pow (by decide) (Or.inr rfl) (by decide), by unfold quarticSym; decide,
      fun e hd => absurd (quarticSym_eq_one_of_even_sigma (by norm_num) (by decide) (by decide) ⟨e, by omega⟩ hd) (by unfold quarticSym; decide)⟩,
    ⟨by decide, by decide, by unfold quarticSym; decide, legendreSym_eq_of_pow (by decide) (Or.inl rfl) (by decide), by unfold quarticSym; decide,
      fun e hd => absurd (quarticSym_eq_one_of_even_sigma (by norm_num) (by decide) (by decide) ⟨e, by omega⟩ hd) (by unfold quarticSym; decide)⟩,
    ⟨by decide, by decide, by rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 73)]; norm_num [sum_range_succ],
      by rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 37)]; norm_num [sum_range_succ],
      by unfold quarticSym; decide, by unfold quarticSym; decide, legendreSym_eq_of_pow (by decide) (Or.inr rfl) (by decide)⟩⟩

end Strategy.Proofs
