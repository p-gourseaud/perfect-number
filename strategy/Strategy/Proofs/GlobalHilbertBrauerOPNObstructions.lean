module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockBAlphaFiveJointRadical

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Strategy.Proofs.SigmaQROrientation

/-!
# Global Hilbert Symbols, Brauer–Hasse–Noether Product Formula & OPN Conic Obstructions

100% unconditional pure-Mathlib formalization (`0 sorry`, `0 axiom`, `0 global instance`):
1. Local Hilbert symbols `hilbertSymInf`, `hilbertSymTwo`, `hilbertSymOdd` & `hilbert_product_formula`.
2. Local triviality at all places `v ∈ {∞, 2} ∪ odd primes` from nontrivial conic solutions.
3. Exact Brauer–Hilbert obstructions on Plus-1 (all `α ≥ 1`) & Minus-1 (`5 ≤ α`) OPN Euler conics.
4. Cohomological anti-Voight (`P = -127 < 0`) and anti-Descartes (`P = 22021`) separation.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset ZMod
open scoped sigma

/-! ### Block 1 — Global Hilbert Symbols & Hilbert–Brauer–Hasse–Noether Product Formula -/

/-- Archimedean Hilbert symbol `(a, b)_∞ ∈ {1, -1}` over `ℝ`. -/
@[expose] def hilbertSymInf (a b : ℤ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1
/-- Odd unit part `a / 2 ^ v₂(|a|)` of an integer `a : ℤ`. -/
@[expose] def oddUnitPart (a : ℤ) : ℤ := a / (2 : ℤ) ^ (a.natAbs.factorization 2)
/-- `2`-adic Hilbert symbol `(a, b)₂ ∈ {1, -1}` over `ℚ₂`. -/
@[expose] def hilbertSymTwo (a b : ℤ) : ℤ :=
  (-1 : ℤ) ^ ((if oddUnitPart a % 4 = 3 then 1 else 0) * (if oddUnitPart b % 4 = 3 then 1 else 0) +
    a.natAbs.factorization 2 * (if oddUnitPart b % 8 = 3 ∨ oddUnitPart b % 8 = 5 then 1 else 0) +
    b.natAbs.factorization 2 * (if oddUnitPart a % 8 = 3 ∨ oddUnitPart a % 8 = 5 then 1 else 0))
/-- Odd `p`-adic Hilbert symbol `(a, b)_p ∈ {1, -1}` over `ℚ_p` for prime `p`. -/
@[expose] def hilbertSymOdd (p : ℕ) [Fact p.Prime] (a b : ℤ) : ℤ :=
  (-1 : ℤ) ^ (a.natAbs.factorization p * b.natAbs.factorization p * ((p - 1) / 2)) *
    legendreSym p (a / (p : ℤ) ^ a.natAbs.factorization p) ^ b.natAbs.factorization p *
    legendreSym p (b / (p : ℤ) ^ b.natAbs.factorization p) ^ a.natAbs.factorization p
/-- Global Hilbert–Brauer product `∏_v (a, b)_v` over `∞`, `2`, and odd primes dividing `a * b`. -/
@[expose] def hilbertProd (a b : ℤ) : ℤ :=
  hilbertSymInf a b * hilbertSymTwo a b *
    ∏ p ∈ (a.natAbs.primeFactors ∪ b.natAbs.primeFactors).erase 2,
      if hp : p.Prime then @hilbertSymOdd p ⟨hp⟩ a b else 1

private def e4z (u : ZMod 8) : ℕ := if u = 3 ∨ u = 7 then 1 else 0
private def o8z (u : ZMod 8) : ℕ := if u = 3 ∨ u = 5 then 1 else 0
private def sq8 (i : Fin 3) : ZMod 8 := match i with | 0 => 0 | 1 => 1 | 2 => 4
private lemma zmod8_mul_chars : ∀ u₁ u₂ : ZMod 8, u₁.val % 2 = 1 → u₂.val % 2 = 1 →
    e4z (u₁ * u₂) % 2 = (e4z u₁ + e4z u₂) % 2 ∧ o8z (u₁ * u₂) % 2 = (o8z u₁ + o8z u₂) % 2 := by decide
private lemma int_zmod8_toNat (x : ℤ) : ((x % 8).toNat : ZMod 8) = (x : ZMod 8) := by
  rw [← ZMod.intCast_mod x 8, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))]; rfl
private lemma int_e4z (x : ℤ) : (if x % 4 = 3 then 1 else 0) = e4z (x : ZMod 8) := by
  have hm := (by decide : ∀ m : Fin 8, (if m.val % 4 = 3 then 1 else 0) = e4z (m.val : ZMod 8)) ⟨(x % 8).toNat, by omega⟩
  dsimp only at hm; rw [int_zmod8_toNat] at hm; rw [← hm]; split_ifs <;> omega
private lemma int_o8z (x : ℤ) : (if x % 8 = 3 ∨ x % 8 = 5 then 1 else 0) = o8z (x : ZMod 8) := by
  have hm := (by decide : ∀ m : Fin 8, (if m.val = 3 ∨ m.val = 5 then 1 else 0) = o8z (m.val : ZMod 8)) ⟨(x % 8).toNat, by omega⟩
  dsimp only at hm; rw [int_zmod8_toNat] at hm; rw [← hm]; split_ifs <;> omega
private lemma int_zmod8_odd (x : ℤ) : (x : ZMod 8).val % 2 = 1 ↔ x % 2 = 1 := by
  have hm := (by decide : ∀ m : Fin 8, ((m.val : ZMod 8).val % 2 = 1) ↔ m.val % 2 = 1) ⟨(x % 8).toNat, by omega⟩
  dsimp only at hm; rw [int_zmod8_toNat] at hm; rw [hm]; omega
private lemma hilbertSymTwo_eq_zmod8 (a b : ℤ) : hilbertSymTwo a b = (-1 : ℤ) ^ (e4z (oddUnitPart a : ZMod 8) * e4z (oddUnitPart b : ZMod 8) +
    a.natAbs.factorization 2 * o8z (oddUnitPart b : ZMod 8) + b.natAbs.factorization 2 * o8z (oddUnitPart a : ZMod 8)) := by
  unfold hilbertSymTwo; rw [int_e4z, int_e4z, int_o8z, int_o8z]
private lemma neg_one_pow_eq_of_mod_two {m n : ℕ} (h : m % 2 = n % 2) : (-1 : ℤ) ^ m = (-1 : ℤ) ^ n := by
  rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod n 2, h, pow_add, pow_add, pow_mul, pow_mul, neg_one_sq]; simp only [one_pow, one_mul]
private lemma prime_fac_eq_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : p.factorization q = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
private lemma pUnitPart_mul_pow (p : ℕ) (a : ℤ) :
    (p : ℤ) ^ (a.natAbs.factorization p) * (a / (p : ℤ) ^ (a.natAbs.factorization p)) = a :=
  Int.mul_ediv_cancel' (by rw [← Nat.cast_pow]; exact Int.natCast_dvd.mpr (Nat.ordProj_dvd a.natAbs p))
private lemma pUnitPart_mul {p : ℕ} (hp : p.Prime) {a₁ a₂ : ℤ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    (a₁ * a₂) / (p : ℤ) ^ ((a₁ * a₂).natAbs.factorization p) =
      (a₁ / (p : ℤ) ^ (a₁.natAbs.factorization p)) * (a₂ / (p : ℤ) ^ (a₂.natAbs.factorization p)) := by
  set α₁ := a₁.natAbs.factorization p; set α₂ := a₂.natAbs.factorization p
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha₁) (Int.natAbs_ne_zero.mpr ha₂), FunLike.coe_add, Pi.add_apply]
  have heq : a₁ * a₂ = (p : ℤ) ^ (α₁ + α₂) * ((a₁ / (p : ℤ) ^ α₁) * (a₂ / (p : ℤ) ^ α₂)) := by
    rw [pow_add]; linear_combination a₂ * (pUnitPart_mul_pow p a₁).symm + (p : ℤ) ^ α₁ * (a₁ / (p : ℤ) ^ α₁) * (pUnitPart_mul_pow p a₂).symm
  rw [heq, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))]
private lemma pUnitPart_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    ¬ ((p : ℤ) ∣ a / (p : ℤ) ^ (a.natAbs.factorization p)) := fun hdvd => by
  have hpow : (p : ℤ) ^ (a.natAbs.factorization p + 1) ∣ a := by
    have h1 := mul_dvd_mul_left ((p : ℤ) ^ a.natAbs.factorization p) hdvd; rwa [← pow_succ, pUnitPart_mul_pow] at h1
  rw [← Nat.cast_pow] at hpow; have := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)).mp (Int.natCast_dvd.mp hpow); omega
private lemma pUnitPart_zmod_ne_zero {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    ((a / (p : ℤ) ^ (a.natAbs.factorization p) : ℤ) : ZMod p) ≠ 0 :=
  fun h0 => pUnitPart_not_dvd hp ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
private lemma oddUnitPart_odd_zmod8 {a : ℤ} (ha : a ≠ 0) : (oddUnitPart a : ZMod 8).val % 2 = 1 := by
  have h : ¬ ((2 : ℤ) ∣ oddUnitPart a) := pUnitPart_not_dvd Nat.prime_two ha
  rw [Int.dvd_iff_emod_eq_zero] at h; exact (int_zmod8_odd _).mpr (by omega)
private lemma hilbertSymOdd_val_one_zero (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (ha : a.natAbs.factorization p = 1) (hb : b.natAbs.factorization p = 0) : hilbertSymOdd p a b = legendreSym p b := by
  unfold hilbertSymOdd; rw [ha, hb]; simp only [mul_zero, zero_mul, pow_zero, one_mul, Int.ediv_one, pow_one]
private lemma e4z_mul_chi4 {p : ℕ} (hp : p % 2 = 1) : (-1 : ℤ) ^ e4z (p : ZMod 8) * χ₄ p = 1 := by
  have hm := (by decide : ∀ m : Fin 8, m.val % 2 = 1 → (-1 : ℤ) ^ e4z (m.val : ZMod 8) * χ₄ m.val = 1) ⟨p % 8, by omega⟩ (by dsimp only; omega)
  dsimp only at hm; rwa [ZMod.natCast_mod p 8, χ₄_nat_mod_four, Nat.mod_mod_of_dvd p (by decide), ← χ₄_nat_mod_four] at hm
private lemma o8z_mul_chi8 {p : ℕ} (hp : p % 2 = 1) : (-1 : ℤ) ^ o8z (p : ZMod 8) * χ₈ p = 1 := by
  have hm := (by decide : ∀ m : Fin 8, m.val % 2 = 1 → (-1 : ℤ) ^ o8z (m.val : ZMod 8) * χ₈ m.val = 1) ⟨p % 8, by omega⟩ (by dsimp only; omega)
  dsimp only at hm; rwa [ZMod.natCast_mod p 8] at hm

/-- Symmetry of the Archimedean Hilbert symbol. -/
theorem hilbertSymInf_symm (a b : ℤ) : hilbertSymInf a b = hilbertSymInf b a := by simp only [hilbertSymInf, and_comm]
/-- Left multiplicativity (bilinearity) of the Archimedean Hilbert symbol. -/
theorem hilbertSymInf_mul_left {a₁ a₂ : ℤ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (b : ℤ) : hilbertSymInf (a₁ * a₂) b = hilbertSymInf a₁ b * hilbertSymInf a₂ b := by
  unfold hilbertSymInf; by_cases hb : b < 0
  · simp only [hb, and_true]; rcases lt_or_gt_of_ne ha₁ with h1 | h1 <;> rcases lt_or_gt_of_ne ha₂ with h2 | h2 <;> split_ifs <;> nlinarith
  · simp only [hb, and_false, ↓reduceIte, mul_one]
/-- Square invariance of the Archimedean Hilbert symbol. -/
theorem hilbertSymInf_sq_left (a : ℤ) {c : ℤ} (hc : c ≠ 0) (b : ℤ) : hilbertSymInf (a * c ^ 2) b = hilbertSymInf a b := by
  unfold hilbertSymInf; have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  simp only [mul_neg_iff.trans ⟨fun h => h.elim (fun h => absurd h.2 (not_lt.mpr hc2.le)) And.left, fun h => Or.inr ⟨h, hc2⟩⟩]
/-- Symmetry of the `2`-adic Hilbert symbol. -/
theorem hilbertSymTwo_symm (a b : ℤ) : hilbertSymTwo a b = hilbertSymTwo b a := by unfold hilbertSymTwo; congr 1; ring
/-- Every `2`-adic Hilbert symbol squares to `1`. -/
theorem hilbertSymTwo_sq (a b : ℤ) : hilbertSymTwo a b ^ 2 = 1 := by unfold hilbertSymTwo; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
/-- Left multiplicativity (bilinearity) of the `2`-adic Hilbert symbol. -/
theorem hilbertSymTwo_mul_left {a₁ a₂ b : ℤ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (_hb : b ≠ 0) : hilbertSymTwo (a₁ * a₂) b = hilbertSymTwo a₁ b * hilbertSymTwo a₂ b := by
  rw [hilbertSymTwo_eq_zmod8, hilbertSymTwo_eq_zmod8, hilbertSymTwo_eq_zmod8, ← pow_add,
    show oddUnitPart (a₁ * a₂) = oddUnitPart a₁ * oddUnitPart a₂ from pUnitPart_mul Nat.prime_two ha₁ ha₂,
    Int.cast_mul, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha₁) (Int.natAbs_ne_zero.mpr ha₂), FunLike.coe_add, Pi.add_apply]
  have ⟨he, ho⟩ := zmod8_mul_chars _ _ (oddUnitPart_odd_zmod8 ha₁) (oddUnitPart_odd_zmod8 ha₂); apply neg_one_pow_eq_of_mod_two
  set u1 : ZMod 8 := (oddUnitPart a₁ : ZMod 8); set u2 : ZMod 8 := (oddUnitPart a₂ : ZMod 8); set v : ZMod 8 := (oddUnitPart b : ZMod 8)
  have h1 : (e4z (u1 * u2) * e4z v) % 2 = ((e4z u1 + e4z u2) * e4z v) % 2 := by rw [Nat.mul_mod, he, ← Nat.mul_mod]
  have h2 : (b.natAbs.factorization 2 * o8z (u1 * u2)) % 2 = (b.natAbs.factorization 2 * (o8z u1 + o8z u2)) % 2 := by rw [Nat.mul_mod, ho, ← Nat.mul_mod]
  rw [show (e4z u1 * e4z v + a₁.natAbs.factorization 2 * o8z v + b.natAbs.factorization 2 * o8z u1) +
      (e4z u2 * e4z v + a₂.natAbs.factorization 2 * o8z v + b.natAbs.factorization 2 * o8z u2) =
      (e4z u1 + e4z u2) * e4z v + (a₁.natAbs.factorization 2 + a₂.natAbs.factorization 2) * o8z v + b.natAbs.factorization 2 * (o8z u1 + o8z u2) by ring]; omega
/-- Square invariance of the `2`-adic Hilbert symbol. -/
theorem hilbertSymTwo_sq_left {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : hilbertSymTwo (a * c ^ 2) b = hilbertSymTwo a b := by
  rw [sq, ← mul_assoc, hilbertSymTwo_mul_left (mul_ne_zero ha hc) hc hb, hilbertSymTwo_mul_left ha hc hb, mul_assoc, ← sq, hilbertSymTwo_sq, mul_one]
/-- Symmetry of the odd `p`-adic Hilbert symbol. -/
theorem hilbertSymOdd_symm (p : ℕ) [Fact p.Prime] (a b : ℤ) : hilbertSymOdd p a b = hilbertSymOdd p b a := by
  unfold hilbertSymOdd; rw [mul_comm (a.natAbs.factorization p) (b.natAbs.factorization p)]; ring
/-- Every odd `p`-adic Hilbert symbol of nonzero integers squares to `1`. -/
theorem hilbertSymOdd_sq (p : ℕ) [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : hilbertSymOdd p a b ^ 2 = 1 := by
  have hp : p.Prime := Fact.out; unfold hilbertSymOdd
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul,
    ← pow_mul, mul_comm _ 2, pow_mul, legendreSym.sq_one p (pUnitPart_zmod_ne_zero hp ha), one_pow, one_mul,
    ← pow_mul, mul_comm _ 2, pow_mul, legendreSym.sq_one p (pUnitPart_zmod_ne_zero hp hb), one_pow]
/-- Left multiplicativity (bilinearity) of the odd `p`-adic Hilbert symbol. -/
theorem hilbertSymOdd_mul_left (p : ℕ) [Fact p.Prime] {a₁ a₂ : ℤ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (b : ℤ) : hilbertSymOdd p (a₁ * a₂) b = hilbertSymOdd p a₁ b * hilbertSymOdd p a₂ b := by
  have hp : p.Prime := Fact.out; unfold hilbertSymOdd
  rw [pUnitPart_mul hp ha₁ ha₂, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha₁) (Int.natAbs_ne_zero.mpr ha₂),
    FunLike.coe_add, Pi.add_apply, add_mul, add_mul, pow_add, legendreSym.mul, mul_pow, pow_add]; ring
/-- Square invariance of the odd `p`-adic Hilbert symbol. -/
theorem hilbertSymOdd_sq_left (p : ℕ) [Fact p.Prime] {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : hilbertSymOdd p (a * c ^ 2) b = hilbertSymOdd p a b := by
  rw [sq, ← mul_assoc, hilbertSymOdd_mul_left p (mul_ne_zero ha hc) hc b, hilbertSymOdd_mul_left p ha hc b, mul_assoc, ← sq, hilbertSymOdd_sq p hc hb, mul_one]

private lemma hilbertProd_eq_of_subset {a b : ℤ} {T : Finset ℕ}
    (hS : (a.natAbs.primeFactors ∪ b.natAbs.primeFactors).erase 2 ⊆ T) (h2 : 2 ∉ T) :
    hilbertProd a b = hilbertSymInf a b * hilbertSymTwo a b * ∏ p ∈ T, if hp : p.Prime then @hilbertSymOdd p ⟨hp⟩ a b else 1 := by
  unfold hilbertProd; congr 1; refine Finset.prod_subset hS fun p hpT hpS => ?_; split_ifs with hp
  · have hnot : p ∉ a.natAbs.primeFactors ∪ b.natAbs.primeFactors := fun h => hpS (Finset.mem_erase.mpr ⟨fun h' => h2 (h' ▸ hpT), h⟩)
    have ha0 : a.natAbs.factorization p = 0 := by rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact fun h => hnot (Finset.mem_union_left _ h)
    have hb0 : b.natAbs.factorization p = 0 := by rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact fun h => hnot (Finset.mem_union_right _ h)
    have : Fact p.Prime := ⟨hp⟩; simp [hilbertSymOdd, ha0, hb0]
  · rfl
private lemma hilbertProd_symm (a b : ℤ) : hilbertProd a b = hilbertProd b a := by
  unfold hilbertProd; rw [Finset.union_comm, hilbertSymInf_symm, hilbertSymTwo_symm]; congr 1
  refine Finset.prod_congr rfl fun p _ => ?_; split_ifs with hp; exact @hilbertSymOdd_symm p ⟨hp⟩ a b; rfl
private lemma hilbertProd_mul_left {a₁ a₂ b : ℤ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) :
    hilbertProd (a₁ * a₂) b = hilbertProd a₁ b * hilbertProd a₂ b := by
  set T := (a₁.natAbs.primeFactors ∪ a₂.natAbs.primeFactors ∪ b.natAbs.primeFactors).erase 2
  have h2 : 2 ∉ T := Finset.notMem_erase 2 _
  rw [hilbertProd_eq_of_subset (by rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha₁) (Int.natAbs_ne_zero.mpr ha₂)]) h2,
    hilbertProd_eq_of_subset (Finset.erase_subset_erase _ (Finset.union_subset_union_left Finset.subset_union_left)) h2,
    hilbertProd_eq_of_subset (Finset.erase_subset_erase _ (Finset.union_subset_union_left Finset.subset_union_right)) h2,
    hilbertSymInf_mul_left ha₁ ha₂ b, hilbertSymTwo_mul_left ha₁ ha₂ hb]
  have hprod : (∏ p ∈ T, if hp : p.Prime then @hilbertSymOdd p ⟨hp⟩ (a₁ * a₂) b else 1) =
      (∏ p ∈ T, if hp : p.Prime then @hilbertSymOdd p ⟨hp⟩ a₁ b else 1) * (∏ p ∈ T, if hp : p.Prime then @hilbertSymOdd p ⟨hp⟩ a₂ b else 1) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ => ?_; split_ifs with hp; exact @hilbertSymOdd_mul_left p ⟨hp⟩ a₁ a₂ ha₁ ha₂ b; simp
  rw [hprod]; ring
private lemma hilbertProd_gen_gen {g₁ g₂ : ℤ}
    (h₁ : g₁ = -1 ∨ ∃ p : ℕ, p.Prime ∧ g₁ = (p : ℤ)) (h₂ : g₂ = -1 ∨ ∃ q : ℕ, q.Prime ∧ g₂ = (q : ℤ)) : hilbertProd g₁ g₂ = 1 := by
  have hneg_p : ∀ {p : ℕ}, p.Prime → hilbertProd (-1) (p : ℤ) = 1 := fun {p} hp => by
    by_cases hp2 : p = 2
    · subst hp2; rw [hilbertProd_eq_of_subset (T := ∅) (by simp [Nat.prime_two.primeFactors]) (by simp), Finset.prod_empty, mul_one]; simp [hilbertSymInf, hilbertSymTwo, oddUnitPart, Nat.prime_two.factorization]
    · have hpf2 := prime_fac_eq_zero hp Nat.prime_two hp2; have : Fact p.Prime := ⟨hp⟩
      rw [hilbertProd_eq_of_subset (T := {p}) (by simp [hp.primeFactors, Ne.symm hp2]) (by simp [Ne.symm hp2]), Finset.prod_singleton,
        dite_eq_left hp, hilbertSymTwo_eq_zmod8, show hilbertSymInf (-1) (p : ℤ) = 1 by simp [hilbertSymInf, show ¬ (p : ℤ) < 0 by omega],
        one_mul, show oddUnitPart (-1) = -1 by simp [oddUnitPart], show oddUnitPart (p : ℤ) = (p : ℤ) by simp [oddUnitPart, hpf2],
        hilbertSymOdd_symm, hilbertSymOdd_val_one_zero p (by simp [hp.factorization_self]) (by simp), legendreSym.at_neg_one hp2]
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply, Int.natAbs_natCast, hpf2,
        zero_mul, add_zero, Int.cast_neg, Int.cast_one, Int.cast_natCast, show e4z (-1 : ZMod 8) = 1 by decide, one_mul]
      exact e4z_mul_chi4 (hp.eq_two_or_odd.resolve_left hp2)
  have htwo_p : ∀ {p : ℕ}, p.Prime → hilbertProd 2 (p : ℤ) = 1 := fun {p} hp => by
    by_cases hp2 : p = 2
    · subst hp2; rw [hilbertProd_eq_of_subset (T := ∅) (by simp [Nat.prime_two.primeFactors]) (by simp), Finset.prod_empty, mul_one]; simp [hilbertSymInf, hilbertSymTwo, oddUnitPart, Nat.prime_two.factorization]
    · have hpf2 := prime_fac_eq_zero hp Nat.prime_two hp2; have : Fact p.Prime := ⟨hp⟩
      rw [hilbertProd_eq_of_subset (T := {p}) (by intro x hx; simp only [show (2 : ℤ).natAbs = 2 by rfl, Int.natAbs_natCast, Nat.prime_two.primeFactors,
            hp.primeFactors, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hx; exact Finset.mem_singleton.mpr (hx.2.resolve_left hx.1))
          (by simp [Ne.symm hp2]), Finset.prod_singleton, dite_eq_left hp, hilbertSymTwo_eq_zmod8, show hilbertSymInf 2 (p : ℤ) = 1 by simp [hilbertSymInf],
        one_mul, show oddUnitPart 2 = 1 by simp [oddUnitPart, Nat.prime_two.factorization], show oddUnitPart (p : ℤ) = (p : ℤ) by simp [oddUnitPart, hpf2],
        hilbertSymOdd_symm, hilbertSymOdd_val_one_zero p (by simp [hp.factorization_self])
          (by simpa only [show (2 : ℤ).natAbs = 2 by rfl] using prime_fac_eq_zero Nat.prime_two hp (Ne.symm hp2)), legendreSym.at_two hp2]
      simp only [show (2 : ℤ).natAbs = 2 by rfl, Nat.prime_two.factorization_self, Int.natAbs_natCast, hpf2,
        Int.cast_one, Int.cast_natCast, show e4z (1 : ZMod 8) = 0 by decide, zero_mul, zero_add, one_mul, add_zero]
      exact o8z_mul_chi8 (hp.eq_two_or_odd.resolve_left hp2)
  rcases h₁ with rfl | ⟨p, hp, rfl⟩ <;> rcases h₂ with rfl | ⟨q, hq, rfl⟩
  · rw [hilbertProd_eq_of_subset (T := ∅) (by simp) (by simp), Finset.prod_empty, mul_one]; simp [hilbertSymInf, hilbertSymTwo, oddUnitPart]
  · exact hneg_p hq
  · rw [hilbertProd_symm]; exact hneg_p hp
  · by_cases hp2 : p = 2; · subst hp2; exact htwo_p hq
    by_cases hq2 : q = 2; · subst hq2; rw [hilbertProd_symm]; exact htwo_p hp
    have hp_odd := hp.eq_two_or_odd.resolve_left hp2; have hq_odd := hq.eq_two_or_odd.resolve_left hq2
    have hinf : hilbertSymInf (p : ℤ) (q : ℤ) = 1 := by simp [hilbertSymInf, show ¬ (p : ℤ) < 0 by omega]
    have heps : ∀ r : ℕ, r % 2 = 1 → (if (r : ℤ) % 4 = 3 then 1 else 0) % 2 = (r / 2) % 2 := fun r hr => by split_ifs <;> omega
    have htwo : hilbertSymTwo (p : ℤ) (q : ℤ) = (-1 : ℤ) ^ (p / 2 * (q / 2)) := by
      rw [show hilbertSymTwo (p : ℤ) (q : ℤ) = (-1 : ℤ) ^ ((if (p : ℤ) % 4 = 3 then 1 else 0) * (if (q : ℤ) % 4 = 3 then 1 else 0)) by
        simp [hilbertSymTwo, oddUnitPart, prime_fac_eq_zero hp Nat.prime_two hp2, prime_fac_eq_zero hq Nat.prime_two hq2]]
      exact neg_one_pow_eq_of_mod_two (by rw [Nat.mul_mod, heps p hp_odd, heps q hq_odd, ← Nat.mul_mod])
    have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
    by_cases hpq : p = q
    · subst hpq; rw [hilbertProd_eq_of_subset (T := {p}) (by simp [hp.primeFactors, Ne.symm hp2]) (by simp [Ne.symm hp2]), Finset.prod_singleton, dite_eq_left hp, hinf, one_mul, htwo,
        show hilbertSymOdd p (p : ℤ) (p : ℤ) = (-1 : ℤ) ^ ((p - 1) / 2) by simp [hilbertSymOdd, hp.factorization_self, Int.ediv_self (Nat.cast_ne_zero.mpr hp.ne_zero), legendreSym.at_one],
        ← pow_add, neg_one_pow_eq_of_mod_two (n := 0) (by rw [show (p - 1) / 2 = p / 2 by omega, Nat.add_mod, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one (p / 2) with h | h <;> simp [h]), pow_zero]
    · rw [hilbertProd_eq_of_subset (T := {p, q}) (by intro x hx; simp only [Int.natAbs_natCast, hp.primeFactors, hq.primeFactors,
            Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢; exact hx.2) (by simp [Ne.symm hp2, Ne.symm hq2]),
        Finset.prod_pair hpq, dite_eq_left hp, dite_eq_left hq, hinf, one_mul, htwo,
        hilbertSymOdd_val_one_zero p (by simp [hp.factorization_self]) (by simpa only [Int.natAbs_natCast] using prime_fac_eq_zero hq hp (Ne.symm hpq)),
        hilbertSymOdd_symm q, hilbertSymOdd_val_one_zero q (by simp [hq.factorization_self]) (by simpa only [Int.natAbs_natCast] using prime_fac_eq_zero hp hq hpq),
        mul_comm (legendreSym p (q : ℤ)), legendreSym.quadratic_reciprocity hp2 hq2 hpq, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
private lemma hilbertProd_of_gen {b : ℤ} (hb : b ≠ 0)
    (hgen : ∀ g : ℤ, (g = -1 ∨ ∃ p : ℕ, p.Prime ∧ g = (p : ℤ)) → hilbertProd g b = 1) : ∀ a : ℤ, a ≠ 0 → hilbertProd a b = 1 := by
  have hnat : ∀ n : ℕ, n ≠ 0 → hilbertProd (n : ℤ) b = 1 := fun n => Nat.strongRecOn n fun n ih hn => by
    by_cases hn1 : n = 1
    · subst hn1; rw [Nat.cast_one]; unfold hilbertProd; rw [show hilbertSymInf 1 b = 1 by simp [hilbertSymInf],
        show hilbertSymTwo 1 b = 1 by simp [hilbertSymTwo, oddUnitPart], one_mul, one_mul, Finset.prod_eq_one]
      intro p _; split_ifs with hp; · have : Fact p.Prime := ⟨hp⟩; simp [hilbertSymOdd, legendreSym.at_one]
      · rfl
    · set p := n.minFac; have hp := Nat.minFac_prime hn1; have hnm : p * (n / p) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm0 : n / p ≠ 0 := fun h => hn (by rw [← hnm, h, mul_zero])
      rw [← hnm, Nat.cast_mul, hilbertProd_mul_left (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hm0) hb,
        hgen (p : ℤ) (Or.inr ⟨p, hp, rfl⟩), ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt) hm0, mul_one]
  intro a ha; rcases Int.natAbs_eq a with hpos | hneg
  · rw [hpos]; exact hnat _ (Int.natAbs_ne_zero.mpr ha)
  · rw [hneg, show -(a.natAbs : ℤ) = (-1) * (a.natAbs : ℤ) by ring, hilbertProd_mul_left (by norm_num) (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)) hb,
      hgen (-1) (Or.inl rfl), hnat _ (Int.natAbs_ne_zero.mpr ha), mul_one]

/-- **[Global Hilbert–Brauer–Hasse–Noether Product Formula (`Br₂(ℚ)`)]**:
for ALL nonzero `a, b : ℤ`, the product of local Hilbert symbols over `∞`, `2`, and odd primes dividing `a * b` equals `+1`. -/
theorem hilbert_product_formula {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSymInf a b * hilbertSymTwo a b *
      (∏ p ∈ (a.natAbs.primeFactors ∪ b.natAbs.primeFactors).erase 2, if hp : p.Prime then @hilbertSymOdd p ⟨hp⟩ a b else 1) = 1 := by
  change hilbertProd a b = 1
  refine hilbertProd_symm b a ▸ hilbertProd_of_gen ha (fun g hg => ?_) b hb
  have hg0 : g ≠ 0 := by rcases hg with rfl | ⟨q, hq, rfl⟩; norm_num; exact Nat.cast_ne_zero.mpr hq.ne_zero
  rw [hilbertProd_symm]; exact hilbertProd_of_gen hg0 (fun g' hg' => hilbertProd_gen_gen hg' hg) a ha

/-! ### Block 2 — Local Triviality from Conic Rational Points -/

private lemma prime_dvd_of_dvd_sq_int {p : ℕ} (hp : p.Prime) {w : ℤ} (h : (p : ℤ) ∣ w ^ 2) : (p : ℤ) ∣ w :=
  Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow (by simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp h))
private lemma prime_dvd_of_dvd_mul_sq_int {p : ℕ} (hp : p.Prime) {v w : ℤ} (hv : ¬ ((p : ℤ) ∣ v)) (h : (p : ℤ) ∣ v * w ^ 2) : (p : ℤ) ∣ w := by
  rcases hp.dvd_mul.mp (by simpa only [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp h) with h1 | h2
  · exact absurd (Int.natCast_dvd.mpr h1) hv
  · exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h2)
private lemma exists_reduced_primitive_conic_sol {p : ℕ} (hp : p.Prime) {a b x y z : ℤ}
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (heq : z ^ 2 = a * x ^ 2 + b * y ^ 2) :
    ∃ X Y Z : ℤ, ¬ ((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z) ∧
      Z ^ 2 = ((p : ℤ) ^ (a.natAbs.factorization p % 2) * (a / (p : ℤ) ^ a.natAbs.factorization p)) * X ^ 2 +
        ((p : ℤ) ^ (b.natAbs.factorization p % 2) * (b / (p : ℤ) ^ b.natAbs.factorization p)) * Y ^ 2 := by
  set x' := (p : ℤ) ^ (a.natAbs.factorization p / 2) * x; set y' := (p : ℤ) ^ (b.natAbs.factorization p / 2) * y
  have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsp : ∀ c w : ℤ, c * w ^ 2 = ((p : ℤ) ^ (c.natAbs.factorization p % 2) *
      (c / (p : ℤ) ^ c.natAbs.factorization p)) * ((p : ℤ) ^ (c.natAbs.factorization p / 2) * w) ^ 2 := fun c w => by
    set k := c.natAbs.factorization p
    have h1 : (p : ℤ) ^ k = (p : ℤ) ^ (k % 2) * ((p : ℤ) ^ (k / 2)) ^ 2 := by
      conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, mul_comm]
      rw [← pow_mul, mul_comm 2, pow_mul]
    linear_combination -w ^ 2 * pUnitPart_mul_pow p c + (c / (p : ℤ) ^ k) * w ^ 2 * h1
  have heq' : z ^ 2 = ((p : ℤ) ^ (a.natAbs.factorization p % 2) * (a / (p : ℤ) ^ a.natAbs.factorization p)) * x' ^ 2 +
      ((p : ℤ) ^ (b.natAbs.factorization p % 2) * (b / (p : ℤ) ^ b.natAbs.factorization p)) * y' ^ 2 := by rw [heq, hsp a x, hsp b y]
  set g : ℕ := Nat.gcd x'.natAbs (Nat.gcd y'.natAbs z.natAbs)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 => by
    have ⟨hx0, hyz0⟩ := Nat.gcd_eq_zero_iff.mp hg0; have ⟨hy0, hz0⟩ := Nat.gcd_eq_zero_iff.mp hyz0
    rcases hxyz with hx | hy | hz; · exact mul_ne_zero (pow_ne_zero _ hpz) hx (Int.natAbs_eq_zero.mp hx0)
    · exact mul_ne_zero (pow_ne_zero _ hpz) hy (Int.natAbs_eq_zero.mp hy0)
    · exact hz (Int.natAbs_eq_zero.mp hz0)
  have hgx : (g : ℤ) ∣ x' := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgy : (g : ℤ) ∣ y' := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hgz : (g : ℤ) ∣ z := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  refine ⟨x' / g, y' / g, z / g, fun ⟨⟨qx, hqx⟩, ⟨qy, hqy⟩, ⟨qz, hqz⟩⟩ => ?_,
    mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg_pos.ne')) ?_⟩
  · have hd : ∀ (w q : ℤ), (g : ℤ) ∣ w → w / g = (p : ℤ) * q → p * g ∣ w.natAbs := fun w q hgw hq =>
      Int.natCast_dvd.mp ⟨q, by rw [← Int.mul_ediv_cancel' hgw, hq]; push_cast; ring⟩
    have := Nat.le_of_dvd hg_pos (Nat.dvd_gcd (hd _ _ hgx hqx) (Nat.dvd_gcd (hd _ _ hgy hqy) (hd _ _ hgz hqz))); have := hp.two_le; nlinarith
  · rw [show (g : ℤ) ^ 2 * (z / g) ^ 2 = ((g : ℤ) * (z / g)) ^ 2 by ring, Int.mul_ediv_cancel' hgz, heq']
    conv_lhs => rw [← Int.mul_ediv_cancel' hgx, ← Int.mul_ediv_cancel' hgy]
    ring

/-- **Archimedean local triviality**: any nontrivial solution `z ^ 2 = a * x ^ 2 + b * y ^ 2` forces `hilbertSymInf a b = 1`. -/
theorem hilbertSymInf_eq_one_of_conic_sol {a b x y z : ℤ} (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (heq : z ^ 2 = a * x ^ 2 + b * y ^ 2) : hilbertSymInf a b = 1 := by
  unfold hilbertSymInf; by_cases h : a < 0 ∧ b < 0
  · exfalso; rcases hxyz with h0 | h0 | h0 <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_pos_of_ne_zero h0]
  · simp [h]

private lemma pow_eq_pow_mod_two_of_sq_eq_one {c : ℤ} (hc : c ^ 2 = 1) (k : ℕ) : c ^ k = c ^ (k % 2) := by
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, hc, one_pow, one_mul]
private lemma isSquare_of_zmod_conic {p : ℕ} [Fact p.Prime] {u v X Y : ZMod p} (hX : X ≠ 0)
    (h : u * X ^ 2 + v * Y ^ 2 = 0) : IsSquare (-(u * v)) :=
  ⟨v * Y * X⁻¹, by
    have h1 : v * Y ^ 2 = -(u * X ^ 2) := eq_neg_of_add_eq_zero_right h
    have h2 : -(u * v) = v * Y ^ 2 * v * (X ^ 2)⁻¹ := by
      rw [h1, show -(u * X ^ 2) * v * (X ^ 2)⁻¹ = -(u * v) * (X ^ 2 * (X ^ 2)⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero 2 hX), mul_one]
    rw [h2, ← inv_pow]; ring⟩
private lemma legendreSym_eq_one_of_odd_unit_conic {p : ℕ} [Fact p.Prime] {u v X Y Z : ℤ}
    (hu : ¬ ((p : ℤ) ∣ u)) (hv : ¬ ((p : ℤ) ∣ v)) (hprim : ¬ ((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z))
    (heq : Z ^ 2 = u * X ^ 2 + (p : ℤ) * v * Y ^ 2) : legendreSym p u = 1 := by
  have hp : p.Prime := Fact.out
  have hpX : ¬ ((p : ℤ) ∣ X) := fun ⟨x₁, hx₁⟩ => by
    obtain ⟨z₁, hz₁⟩ := prime_dvd_of_dvd_sq_int hp (by
      rw [heq, hx₁]; exact dvd_add (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right _ _) (by decide)) u) (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) v) _))
    exact hprim ⟨⟨x₁, hx₁⟩, prime_dvd_of_dvd_mul_sq_int hp hv ⟨z₁ ^ 2 - u * x₁ ^ 2,
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by rw [hx₁, hz₁] at heq; linarith)⟩, ⟨z₁, hz₁⟩⟩
  have hmod : (u : ZMod p) * (X : ZMod p) ^ 2 + (-1 : ZMod p) * (Z : ZMod p) ^ 2 = 0 := by
    have hc := congrArg (Int.cast (R := ZMod p)) heq; push_cast at hc; simp only [ZMod.natCast_self, zero_mul, add_zero] at hc; rw [hc]; ring
  rw [legendreSym.eq_one_iff p (fun h0 => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h0))]
  simpa only [mul_neg_one, neg_neg] using isSquare_of_zmod_conic (fun h0 => hpX ((ZMod.intCast_zmod_eq_zero_iff_dvd X p).mp h0)) hmod

/-- **Odd `p`-adic local triviality**: for EVERY odd prime `p` and nonzero `a, b : ℤ`, any
nontrivial integer solution `z ^ 2 = a * x ^ 2 + b * y ^ 2` forces `hilbertSymOdd p a b = 1`. -/
theorem hilbertSymOdd_eq_one_of_conic_sol (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {a b x y z : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (heq : z ^ 2 = a * x ^ 2 + b * y ^ 2) :
    hilbertSymOdd p a b = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨X, Y, Z, hprim, hred⟩ := exists_reduced_primitive_conic_sol hp hxyz heq
  set α := a.natAbs.factorization p; set β := b.natAbs.factorization p
  set u := a / (p : ℤ) ^ α; set v := b / (p : ℤ) ^ β
  have hu := pUnitPart_not_dvd hp ha; have hv := pUnitPart_not_dvd hp hb; unfold hilbertSymOdd
  rw [pow_eq_pow_mod_two_of_sq_eq_one (legendreSym.sq_one p (pUnitPart_zmod_ne_zero hp ha)) β,
    pow_eq_pow_mod_two_of_sq_eq_one (legendreSym.sq_one p (pUnitPart_zmod_ne_zero hp hb)) α]
  rcases Nat.mod_two_eq_zero_or_one α with hα | hα <;> rcases Nat.mod_two_eq_zero_or_one β with hβ | hβ
  · rw [hα, hβ, pow_zero, pow_zero, mul_one, mul_one, neg_one_pow_eq_of_mod_two (n := 0) (by rw [Nat.mul_mod, Nat.mul_mod α, hα]; simp), pow_zero]
  · rw [hα, hβ, pow_zero, pow_one, one_mul] at hred; rw [hα, hβ, pow_zero, pow_one, mul_one, neg_one_pow_eq_of_mod_two (n := 0) (by rw [Nat.mul_mod, Nat.mul_mod α, hα]; simp), pow_zero, one_mul]
    exact legendreSym_eq_one_of_odd_unit_conic hu hv hprim hred
  · rw [hα, hβ, pow_zero, pow_one, one_mul] at hred; rw [hα, hβ, pow_zero, pow_one, mul_one, neg_one_pow_eq_of_mod_two (n := 0) (by rw [Nat.mul_mod, Nat.mul_mod α, hβ]; simp), pow_zero, one_mul]
    exact legendreSym_eq_one_of_odd_unit_conic hv hu (fun ⟨hY, hX, hZ⟩ => hprim ⟨hX, hY, hZ⟩) (by rw [add_comm]; exact hred)
  · rw [hα, hβ, pow_one] at hred
    obtain ⟨Z₁, rfl⟩ : (p : ℤ) ∣ Z := prime_dvd_of_dvd_sq_int hp (by
      rw [hred]; exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) u) _) (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) v) _))
    have hdiv : (p : ℤ) * Z₁ ^ 2 = u * X ^ 2 + v * Y ^ 2 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by linarith)
    have hpX : ¬ ((p : ℤ) ∣ X) := fun hX => hprim ⟨hX, prime_dvd_of_dvd_mul_sq_int hp hv (by
      rw [show v * Y ^ 2 = (p : ℤ) * Z₁ ^ 2 - u * X ^ 2 by linarith]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_pow hX (by decide)) u)), ⟨Z₁, rfl⟩⟩
    have hmod : (u : ZMod p) * (X : ZMod p) ^ 2 + (v : ZMod p) * (Y : ZMod p) ^ 2 = 0 := by
      have hc := congrArg (Int.cast (R := ZMod p)) hdiv; push_cast at hc; simpa only [ZMod.natCast_self, zero_mul] using hc.symm
    have hleg : legendreSym p (-(u * v)) = 1 :=
      (legendreSym.eq_one_iff p (by push_cast; exact neg_ne_zero.mpr (mul_ne_zero (pUnitPart_zmod_ne_zero hp ha) (pUnitPart_zmod_ne_zero hp hb)))).mpr
        (by push_cast; exact isSquare_of_zmod_conic (fun h0 => hpX ((ZMod.intCast_zmod_eq_zero_iff_dvd X p).mp h0)) hmod)
    rw [show -(u * v) = (-1) * (u * v) by ring, legendreSym.mul, legendreSym.mul, legendreSym.at_neg_one hp2,
      χ₄_eq_neg_one_pow (hp.eq_two_or_odd.resolve_left hp2), show p / 2 = (p - 1) / 2 by have := hp.eq_two_or_odd.resolve_left hp2; omega] at hleg
    rw [hα, hβ, pow_one, pow_one, neg_one_pow_eq_of_mod_two (n := (p - 1) / 2) (by rw [Nat.mul_mod, Nat.mul_mod α, hα, hβ]; simp)]; linarith [hleg]

/-- **Legendre-symbol specialization**: if `p` is an odd prime with `p ∤ a` and odd `v_p(|b|)`,
any nontrivial solution `z ^ 2 = a * x ^ 2 + b * y ^ 2` forces `legendreSym p a = 1`. -/
theorem legendreSym_eq_one_of_conic_sol (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {a b x y z : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpa : ¬ ((p : ℤ) ∣ a)) (hβ : Odd (b.natAbs.factorization p))
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (heq : z ^ 2 = a * x ^ 2 + b * y ^ 2) : legendreSym p a = 1 := by
  have h1 := hilbertSymOdd_eq_one_of_conic_sol p hp2 ha hb hxyz heq
  have hα0 : a.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => hpa (Int.natCast_dvd.mpr h)
  have hu2 := legendreSym.sq_one p (show (a : ZMod p) ≠ 0 from fun h0 => hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0))
  unfold hilbertSymOdd at h1
  rw [hα0, zero_mul, zero_mul, pow_zero, one_mul, pow_zero, Int.ediv_one, pow_zero, mul_one,
    pow_eq_pow_mod_two_of_sq_eq_one hu2, Nat.odd_iff.mp hβ, pow_one] at h1; exact h1

private lemma zmod8_sq_cls : ∀ w : ZMod 8, ∃ i : Fin 3, w ^ 2 = sq8 i ∧ (i = 1 ↔ w.val % 2 = 1) := by decide
private lemma zmod8_c00 : ∀ u v : ZMod 8, ∀ ix iy iz : Fin 3, u.val % 2 = 1 → v.val % 2 = 1 →
    (ix = 1 ∨ iy = 1 ∨ iz = 1) → sq8 iz = u * sq8 ix + v * sq8 iy → (e4z u * e4z v) % 2 = 0 := by decide
private lemma zmod8_c01 : ∀ u v : ZMod 8, ∀ ix iy iz : Fin 3, u.val % 2 = 1 → v.val % 2 = 1 →
    (ix = 1 ∨ iy = 1 ∨ iz = 1) → sq8 iz = u * sq8 ix + 2 * v * sq8 iy → (e4z u * e4z v + o8z u) % 2 = 0 := by decide
private lemma zmod8_c11 : ∀ u v : ZMod 8, ∀ ix iy iz : Fin 3, u.val % 2 = 1 → v.val % 2 = 1 →
    (ix = 1 ∨ iy = 1) → 2 * sq8 iz = u * sq8 ix + v * sq8 iy → (e4z u * e4z v + o8z v + o8z u) % 2 = 0 := by decide

/-- **`2`-adic local triviality**: for ALL nonzero `a, b : ℤ`, any nontrivial integer solution
`z ^ 2 = a * x ^ 2 + b * y ^ 2` forces `hilbertSymTwo a b = 1`. -/
theorem hilbertSymTwo_eq_one_of_conic_sol {a b x y z : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (heq : z ^ 2 = a * x ^ 2 + b * y ^ 2) : hilbertSymTwo a b = 1 := by
  obtain ⟨X, Y, Z, hprim, hred⟩ := exists_reduced_primitive_conic_sol Nat.prime_two hxyz heq
  set α := a.natAbs.factorization 2; set β := b.natAbs.factorization 2
  change Z ^ 2 = (2 : ℤ) ^ (α % 2) * oddUnitPart a * X ^ 2 + (2 : ℤ) ^ (β % 2) * oddUnitPart b * Y ^ 2 at hred
  set u : ZMod 8 := (oddUnitPart a : ZMod 8); set v : ZMod 8 := (oddUnitPart b : ZMod 8)
  have hu := oddUnitPart_odd_zmod8 ha; have hv := oddUnitPart_odd_zmod8 hb
  obtain ⟨ix, hix, hix_o⟩ := zmod8_sq_cls (X : ZMod 8); obtain ⟨iy, hiy, hiy_o⟩ := zmod8_sq_cls (Y : ZMod 8)
  obtain ⟨iz, hiz, hiz_o⟩ := zmod8_sq_cls (Z : ZMod 8)
  have hprim_i : ix = 1 ∨ iy = 1 ∨ iz = 1 := by
    by_contra h; push Not at h
    exact hprim ⟨Int.dvd_of_emod_eq_zero (by have := (int_zmod8_odd X).not.mp (hix_o.not.mp h.1); omega),
      Int.dvd_of_emod_eq_zero (by have := (int_zmod8_odd Y).not.mp (hiy_o.not.mp h.2.1); omega),
      Int.dvd_of_emod_eq_zero (by have := (int_zmod8_odd Z).not.mp (hiz_o.not.mp h.2.2); omega)⟩
  rw [hilbertSymTwo_eq_zmod8]
  suffices hE : (e4z u * e4z v + α * o8z v + β * o8z u) % 2 = 0 by rw [neg_one_pow_eq_of_mod_two (n := 0) hE, pow_zero]
  have hαm : (α * o8z v) % 2 = (α % 2 * o8z v) % 2 := by rw [Nat.mul_mod]; conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
  have hβm : (β * o8z u) % 2 = (β % 2 * o8z u) % 2 := by rw [Nat.mul_mod]; conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
  rcases Nat.mod_two_eq_zero_or_one α with hα | hα <;> rcases Nat.mod_two_eq_zero_or_one β with hβ | hβ
  · rw [hα, hβ, pow_zero, one_mul, one_mul] at hred; have hz := congrArg (Int.cast (R := ZMod 8)) hred; push_cast at hz
    have hc := zmod8_c00 u v ix iy iz hu hv hprim_i (by simpa only [hix, hiy, hiz] using hz)
    rw [hα, zero_mul] at hαm; rw [hβ, zero_mul] at hβm; omega
  · rw [hα, hβ, pow_zero, pow_one, one_mul] at hred; have hz := congrArg (Int.cast (R := ZMod 8)) hred; push_cast at hz
    have hc := zmod8_c01 u v ix iy iz hu hv hprim_i (by simpa only [hix, hiy, hiz] using hz)
    rw [hα, zero_mul] at hαm; rw [hβ, one_mul] at hβm; omega
  · rw [hα, hβ, pow_zero, pow_one, one_mul] at hred; have hz := congrArg (Int.cast (R := ZMod 8)) hred; push_cast at hz
    have hc := zmod8_c01 v u iy ix iz hv hu (hprim_i.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
      (by rw [add_comm] at hz; simpa only [hix, hiy, hiz] using hz)
    rw [hα, one_mul] at hαm; rw [hβ, zero_mul] at hβm; rw [mul_comm (e4z u)]; omega
  · rw [hα, hβ, pow_one] at hred
    obtain ⟨Z₁, hZ₁⟩ : (2 : ℤ) ∣ Z := prime_dvd_of_dvd_sq_int Nat.prime_two (by
      rw [hred]; exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _))
    have hdiv : 2 * Z₁ ^ 2 = oddUnitPart a * X ^ 2 + oddUnitPart b * Y ^ 2 := by rw [hZ₁] at hred; linarith
    obtain ⟨iz₁, hiz₁, _⟩ := zmod8_sq_cls (Z₁ : ZMod 8); have hz := congrArg (Int.cast (R := ZMod 8)) hdiv; push_cast at hz
    have hxy : ix = 1 ∨ iy = 1 := hprim_i.imp_right fun h => h.resolve_right fun hiz1 => by
      have := (int_zmod8_odd Z).mp (hiz_o.mp hiz1); rw [hZ₁] at this; omega
    have hc := zmod8_c11 u v ix iy iz₁ hu hv hxy (by simpa only [hix, hiy, hiz₁] using hz)
    rw [hα, one_mul] at hαm; rw [hβ, one_mul] at hβm; omega

/-- **All-places local triviality** for `x ^ 2 - a * y ^ 2 = b * z ^ 2` (specializing directly to
`X^2 + d_A Y^2 = p Z^2 → hilbertSymTwo (-d_A) p = 1` and `X^2 + p Y^2 = 2 s_B Z^2 → hilbertSymTwo (-p) (2 s_B) = 1`). -/
theorem hilbertSym_eq_one_of_conic_sol {a b x y z : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (heq : x ^ 2 - a * y ^ 2 = b * z ^ 2) :
    hilbertSymInf a b = 1 ∧ hilbertSymTwo a b = 1 ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → hilbertSymOdd p a b = 1 := by
  have heq' : x ^ 2 = a * y ^ 2 + b * z ^ 2 := by linarith
  have hxyz' : y ≠ 0 ∨ z ≠ 0 ∨ x ≠ 0 := by tauto
  exact ⟨hilbertSymInf_eq_one_of_conic_sol hxyz' heq', hilbertSymTwo_eq_one_of_conic_sol ha hb hxyz' heq',
    fun p _ hp2 => hilbertSymOdd_eq_one_of_conic_sol p hp2 ha hb hxyz' heq'⟩

/-! ### Block 3 — Exact Brauer–Hilbert Obstructions on OPN Euler Conics -/

/-- Every Euler preimage `q ∈ eulerPreimages P` is a quadratic residue modulo `P.p`. -/
theorem legendreSym_eq_one_of_mem_eulerPreimages {n q : ℕ} (P : OddPerfectParams n) (hq : q ∈ eulerPreimages P) :
    have : Fact P.p.Prime := ⟨P.hp_prime⟩
    legendreSym P.p (q : ℤ) = 1 := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩; obtain ⟨hqm, hdvd⟩ := Finset.mem_filter.mp hq
  exact legendreSym_eq_one_of_dvd_sigma_even (Nat.prime_of_mem_primeFactors hqm)
    (fun h => P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ Nat.dvd_of_mem_primeFactors hqm))) hdvd

private lemma legendreSym_finset_prod {ι : Type*} (p : ℕ) [Fact p.Prime] (S : Finset ι) (f : ι → ℤ) : legendreSym p (∏ i ∈ S, f i) = ∏ i ∈ S, legendreSym p (f i) := by
  classical
  induction S using Finset.induction_on with | empty => simp [legendreSym.at_one] | insert a s ha ih => rw [Finset.prod_insert ha, legendreSym.mul, Finset.prod_insert ha, ih]
private lemma pow_odd_eq_mul_sq (p j : ℕ) : ((p ^ (2 * j + 1) : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) ^ j) ^ 2 := by
  push_cast; rw [pow_succ, pow_mul, ← pow_mul, ← pow_mul, mul_comm 2 j]; ring
private lemma fac_le_one_of_sqf {s q : ℕ} (hs : Squarefree s) (hq : q.Prime) : s.factorization q ≤ 1 := by
  by_contra h; exact hq.not_isUnit (hs q (sq q ▸ (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr (by omega)))

/-- **Plus-1 OPN Euler Conic Brauer–Hilbert Obstructions** (all `α ≥ 1`, including `α = 1` where
`s_B = P.s, y = P.v`): Archimedean, `2`-adic (`p % 8 = 1 → s_B % 4 = 1`, `p % 8 = 5 → s_B % 4 = 3`),
and `p`-adic (`legendreSym P.p (2 * s_B) = 1`) local triviality. -/
theorem opn_plus_one_brauer_hilbert_obstructions {n s_B y : ℕ} (P : OddPerfectParams n)
    (hB : P.p ^ ((P.α + 1) / 2) + 1 = 2 * s_B * y ^ 2) :
    have : Fact P.p.Prime := ⟨P.hp_prime⟩
    hilbertSymInf (-(P.p : ℤ)) (2 * (s_B : ℤ)) = 1 ∧ hilbertSymTwo (-(P.p : ℤ)) (2 * (s_B : ℤ)) = 1 ∧
    (P.p % 8 = 1 → s_B % 4 = 1) ∧ (P.p % 8 = 5 → s_B % 4 = 3) ∧
    hilbertSymOdd P.p (-(P.p : ℤ)) (2 * (s_B : ℤ)) = 1 ∧ legendreSym P.p (2 * (s_B : ℤ)) = 1 := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩; set k := (P.α + 1) / 2
  obtain ⟨j, hj⟩ : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hsB0 : s_B ≠ 0 := fun h0 => by rw [h0, mul_zero, zero_mul] at hB; omega
  have hpk4 : P.p ^ k % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; decide
  have hsB_odd : s_B % 2 = 1 := by by_contra he; obtain ⟨t, rfl⟩ : 2 ∣ s_B := (by omega); rw [show 2 * (2 * t) * y ^ 2 = 4 * (t * y ^ 2) by ring] at hB; omega
  have hconic : (1 : ℤ) ^ 2 - (-(P.p : ℤ)) * ((P.p : ℤ) ^ j) ^ 2 = (2 * (s_B : ℤ)) * (y : ℤ) ^ 2 := by
    have hz : ((P.p ^ (2 * j + 1) + 1 : ℕ) : ℤ) = ((2 * s_B * y ^ 2 : ℕ) : ℤ) := congrArg Nat.cast (hj ▸ hB)
    rw [Nat.cast_add, pow_odd_eq_mul_sq] at hz; push_cast at hz; linarith
  have hp2 : P.p ≠ 2 := by have := P.hp4; omega
  obtain ⟨hinf, htwo, hodd_all⟩ := hilbertSym_eq_one_of_conic_sol
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr P.hp_prime.ne_zero)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hsB0)) (Or.inl one_ne_zero) hconic
  have hodd := hodd_all P.p hp2; have hp_fac2 := prime_fac_eq_zero P.hp_prime Nat.prime_two hp2
  have hna2s : (2 * (s_B : ℤ)).natAbs = 2 * s_B := by rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl, Int.natAbs_natCast]
  have h2s_fac2 : (2 * s_B).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hsB0, FunLike.coe_add, Pi.add_apply, Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
  have htwo_mod : (P.p % 8 = 1 → s_B % 4 = 1) ∧ (P.p % 8 = 5 → s_B % 4 = 3) := by
    have htwo' := htwo; unfold hilbertSymTwo at htwo'
    rw [Int.natAbs_neg, Int.natAbs_natCast, hp_fac2, hna2s, h2s_fac2,
      show oddUnitPart (-(P.p : ℤ)) = -(P.p : ℤ) by simp [oddUnitPart, hp_fac2],
      show oddUnitPart (2 * (s_B : ℤ)) = (s_B : ℤ) by simp [oddUnitPart, hna2s, h2s_fac2],
      show -(P.p : ℤ) % 4 = 3 by have := P.hp4; omega] at htwo'
    refine ⟨fun hp8 => ?_, fun hp8 => ?_⟩
    · rw [show -(P.p : ℤ) % 8 = 7 by omega] at htwo'; rcases (by omega : s_B % 4 = 1 ∨ s_B % 4 = 3) with h | h; exact h; rw [show (s_B : ℤ) % 4 = 3 by omega] at htwo'; norm_num at htwo'
    · rw [show -(P.p : ℤ) % 8 = 3 by omega] at htwo'; rcases (by omega : s_B % 4 = 1 ∨ s_B % 4 = 3) with h | h; rw [show (s_B : ℤ) % 4 = 1 by omega] at htwo'; norm_num at htwo'; exact h
  have h2s_facp : (2 * s_B).factorization P.p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
    P.hp_prime.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self P.p (by omega : k ≠ 0))).mp (hB ▸ hd.trans ⟨y ^ 2, rfl⟩))
  exact ⟨hinf, htwo, htwo_mod.1, htwo_mod.2, hodd, (hilbertSymOdd_val_one_zero P.p (by simp [P.hp_prime.factorization_self]) (by rwa [hna2s])).symm.trans hodd⟩

/-- **Euler-Preimage Exclusion Theorem at `P.p % 8 = 5`** (ALL `α ≥ 1`, including `α = 1` where `s_B = P.s`):
`legendreSym P.p s_B = -1`, `s_B ≠ 1`, and `∃ r, r.Prime ∧ r ∣ s_B ∧ legendreSym P.p r = -1 ∧ r ∉ eulerPreimages P`. -/
theorem opn_p_mod_eight_eq_five_sB_has_non_preimage {n s_B y : ℕ} (P : OddPerfectParams n)
    (hp8 : P.p % 8 = 5) (hB : P.p ^ ((P.α + 1) / 2) + 1 = 2 * s_B * y ^ 2) :
    have : Fact P.p.Prime := ⟨P.hp_prime⟩
    legendreSym P.p (s_B : ℤ) = -1 ∧ s_B ≠ 1 ∧
      ∃ r : ℕ, r.Prime ∧ r ∣ s_B ∧ legendreSym P.p (r : ℤ) = -1 ∧ r ∉ eulerPreimages P := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  have hleg2s := (opn_plus_one_brauer_hilbert_obstructions P hB).2.2.2.2.2
  rw [legendreSym.mul, legendreSym.at_two (by omega), χ₈_nat_eq_if_mod_eight] at hleg2s
  have hlegsB : legendreSym P.p (s_B : ℤ) = -1 := by simp only [show P.p % 2 = 1 by omega, hp8] at hleg2s; norm_num at hleg2s; linarith
  have hsB0 : s_B ≠ 0 := fun h0 => by rw [h0, mul_zero, zero_mul] at hB; omega
  have hex : ∃ r ∈ s_B.primeFactors, legendreSym P.p (r : ℤ) = -1 := by
    by_contra hall; push Not at hall
    have hprod_eq : legendreSym P.p (s_B : ℤ) = ∏ r ∈ s_B.primeFactors, legendreSym P.p (r : ℤ) ^ s_B.factorization r := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hsB0]
      push_cast; rw [legendreSym_finset_prod]; exact Finset.prod_congr rfl fun r _ => by unfold legendreSym; rw [Int.cast_pow, map_pow]
    have h1 : ∀ r ∈ s_B.primeFactors, legendreSym P.p (r : ℤ) ^ s_B.factorization r = 1 := fun r hr => by
      have hne0 : ((r : ℤ) : ZMod P.p) ≠ 0 := by
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; intro hd
        have hpr := (Nat.prime_dvd_prime_iff_eq P.hp_prime (Nat.prime_of_mem_primeFactors hr)).mp hd
        exact P.hp_prime.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self P.p (n := (P.α + 1) / 2) (by have := P.hα4; omega))).mp
          (by rw [hB, hpr]; exact (Nat.dvd_of_mem_primeFactors hr).trans ⟨2 * y ^ 2, by ring⟩))
      rcases legendreSym.eq_one_or_neg_one P.p hne0 with h | h; · rw [h, one_pow]
      · exact absurd h (hall r hr)
    rw [Finset.prod_eq_one h1, hlegsB] at hprod_eq; norm_num at hprod_eq
  obtain ⟨r, hr_pf, hr_leg⟩ := hex
  refine ⟨hlegsB, fun h1 => by rw [h1] at hlegsB; simp [legendreSym.at_one] at hlegsB,
    r, Nat.prime_of_mem_primeFactors hr_pf, Nat.dvd_of_mem_primeFactors hr_pf, hr_leg, fun hmem => ?_⟩
  have h1 : legendreSym P.p (r : ℤ) = 1 := legendreSym_eq_one_of_mem_eulerPreimages P hmem; rw [hr_leg] at h1; norm_num at h1

/-- **Minus-1 OPN Euler Conic Brauer–Hilbert Obstructions** (`P.p ^ k - 1 = d_A * w ^ 2`):
Archimedean, `2`-adic (`P.p % 8 = 5 → Odd d_A`), `p`-adic (`legendreSym P.p d_A = 1`), and odd
prime-place (`legendreSym r P.p = 1 ∧ legendreSym P.p r = 1` for every odd prime `r ∣ d_A`). -/
theorem opn_minus_one_brauer_hilbert_obstructions {n d_A w : ℕ} (P : OddPerfectParams n)
    (hd_sf : Squarefree d_A) (hA : P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2) :
    have : Fact P.p.Prime := ⟨P.hp_prime⟩
    hilbertSymInf (-(d_A : ℤ)) (P.p : ℤ) = 1 ∧ hilbertSymTwo (-(d_A : ℤ)) (P.p : ℤ) = 1 ∧
    (P.p % 8 = 5 → Odd d_A) ∧ hilbertSymOdd P.p (-(d_A : ℤ)) (P.p : ℤ) = 1 ∧ legendreSym P.p (d_A : ℤ) = 1 ∧
    ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → r ∣ d_A →
      hilbertSymOdd r (-(d_A : ℤ)) (P.p : ℤ) = 1 ∧ legendreSym r (P.p : ℤ) = 1 ∧ legendreSym P.p (r : ℤ) = 1 := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩; set k := (P.α + 1) / 2
  obtain ⟨j, hj⟩ : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hd0 := hd_sf.ne_zero; have hp2 : P.p ≠ 2 := by have := P.hp4; omega
  have hpk1 : 1 ≤ P.p ^ k := Nat.one_le_pow k P.p P.hp_prime.pos
  have hconic : (1 : ℤ) ^ 2 - (-(d_A : ℤ)) * (w : ℤ) ^ 2 = (P.p : ℤ) * ((P.p : ℤ) ^ j) ^ 2 := by
    have hz : ((1 + d_A * w ^ 2 : ℕ) : ℤ) = ((P.p ^ (2 * j + 1) : ℕ) : ℤ) := congrArg Nat.cast (by rw [← hj]; omega)
    rw [pow_odd_eq_mul_sq] at hz; push_cast at hz; linarith
  obtain ⟨hinf, htwo, hodd_all⟩ := hilbertSym_eq_one_of_conic_sol
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd0)) (Nat.cast_ne_zero.mpr P.hp_prime.ne_zero) (Or.inl one_ne_zero) hconic
  have hodd_p := hodd_all P.p hp2; have hp_fac2 := prime_fac_eq_zero P.hp_prime Nat.prime_two hp2
  have hmod5 : P.p % 8 = 5 → Odd d_A := fun hp8 => by
    have htwo' := htwo; unfold hilbertSymTwo at htwo'
    rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, hp_fac2, show oddUnitPart (P.p : ℤ) = (P.p : ℤ) by simp [oddUnitPart, hp_fac2],
      show (P.p : ℤ) % 4 = 1 by omega, show (P.p : ℤ) % 8 = 5 by omega] at htwo'
    simp only [show ¬ ((1 : ℤ) = 3) by decide, ↓reduceIte, mul_zero, zero_add, zero_mul, add_zero] at htwo'
    have hle1 := fac_le_one_of_sqf hd_sf Nat.prime_two
    have hf0 : d_A.factorization 2 = 0 := by rcases (by omega : d_A.factorization 2 = 0 ∨ d_A.factorization 2 = 1) with h0 | h1; exact h0; rw [h1] at htwo'; norm_num at htwo'
    exact Nat.not_even_iff_odd.mp fun he => by have := Nat.prime_two.factorization_pos_of_dvd hd0 (even_iff_two_dvd.mp he); omega
  have hp_ndvd_dA : ¬ (P.p ∣ d_A) := fun hpd => P.hp_prime.not_dvd_one
    ((Nat.dvd_add_left (hpd.trans ⟨w ^ 2, rfl⟩)).mp (by rw [show 1 + d_A * w ^ 2 = P.p ^ k by omega]; exact dvd_pow_self P.p (by omega)))
  have hleg_dA : legendreSym P.p (d_A : ℤ) = 1 := by
    have h1 : legendreSym P.p (-(d_A : ℤ)) = 1 :=
      (hilbertSymOdd_symm P.p _ _ ▸ hilbertSymOdd_val_one_zero P.p (by simp [P.hp_prime.factorization_self])
        (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Nat.factorization_eq_zero_of_not_dvd hp_ndvd_dA)).symm.trans hodd_p
    rwa [legendreSym.at_neg hp2, χ₄_nat_one_mod_four P.hp4, one_mul] at h1
  refine ⟨hinf, htwo, hmod5, hodd_p, hleg_dA, fun r _ hr2 hrd => ?_⟩
  have hr : r.Prime := Fact.out; have hodd_r := hodd_all r hr2
  have hd_fac_r : d_A.factorization r = 1 := by have := hr.factorization_pos_of_dvd hd0 hrd; have := fac_le_one_of_sqf hd_sf hr; omega
  have hleg_rp : legendreSym r (P.p : ℤ) = 1 :=
    (hilbertSymOdd_val_one_zero r (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hd_fac_r)
      (by simpa only [Int.natAbs_natCast] using prime_fac_eq_zero P.hp_prime hr (fun h => hp_ndvd_dA (h ▸ hrd)))).symm.trans hodd_r
  exact ⟨hodd_r, hleg_rp, (legendreSym.quadratic_reciprocity_one_mod_four P.hp4 hr2).symm.trans hleg_rp⟩

/-- **Master OPN Brauer–Hilbert Obstructions**: unifies canonical Plus-1 conic triviality (all `α ≥ 1`,
with `s_B = P.s, y = P.v` when `α = 1`), Euler-preimage exclusion at `P.p % 8 = 5`, and canonical Minus-1 conic triviality (`5 ≤ P.α`). -/
theorem opn_brauer_hilbert_obstructions {n : ℕ} (P : OddPerfectParams n) :
    have : Fact P.p.Prime := ⟨P.hp_prime⟩
    (∃ s_B y : ℕ, Squarefree s_B ∧ Odd s_B ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * s_B * y ^ 2 ∧ (P.α = 1 → s_B = P.s ∧ y = P.v) ∧
      hilbertSymInf (-(P.p : ℤ)) (2 * (s_B : ℤ)) = 1 ∧ hilbertSymTwo (-(P.p : ℤ)) (2 * (s_B : ℤ)) = 1 ∧
      (P.p % 8 = 1 → s_B % 4 = 1) ∧ (P.p % 8 = 5 → s_B % 4 = 3) ∧
      hilbertSymOdd P.p (-(P.p : ℤ)) (2 * (s_B : ℤ)) = 1 ∧ legendreSym P.p (2 * (s_B : ℤ)) = 1 ∧
      (P.p % 8 = 5 → legendreSym P.p (s_B : ℤ) = -1 ∧ s_B ≠ 1 ∧
        ∃ r : ℕ, r.Prime ∧ r ∣ s_B ∧ legendreSym P.p (r : ℤ) = -1 ∧ r ∉ eulerPreimages P)) ∧
    (5 ≤ P.α → ∃ d_A w : ℕ, Squarefree d_A ∧ P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2 ∧
      hilbertSymInf (-(d_A : ℤ)) (P.p : ℤ) = 1 ∧ hilbertSymTwo (-(d_A : ℤ)) (P.p : ℤ) = 1 ∧ (P.p % 8 = 5 → Odd d_A) ∧
      ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → r ∣ d_A → legendreSym r (P.p : ℤ) = 1 ∧ legendreSym P.p (r : ℤ) = 1) := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩; set k := (P.α + 1) / 2; refine ⟨?_, fun hα5 => ?_⟩
  · have hpk4 : P.p ^ k % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; decide
    obtain ⟨s_B, y, hsB_pos, hy_pos, hy2sB, hsB_sf⟩ := Nat.sq_mul_squarefree_of_pos (by have := pow_pos P.hp_prime.pos k; omega : 0 < (P.p ^ k + 1) / 2)
    have hB : P.p ^ k + 1 = 2 * s_B * y ^ 2 := by rw [← (by omega : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1), ← hy2sB]; ring
    have hsB_odd : Odd s_B := Nat.not_even_iff_odd.mp fun he => by
      obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp he; rw [show 2 * (2 * t) * y ^ 2 = 4 * (t * y ^ 2) by ring] at hB; omega
    have hα1_eq : P.α = 1 → s_B = P.s ∧ y = P.v := fun hα1 => by
      have hσ := P.hsigma_p; rw [hα1, sigma_one_apply_prime_pow P.hp_prime] at hσ
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add, add_comm 1 P.p] at hσ
      have heq : s_B * y ^ 2 = P.s * P.v ^ 2 := by rw [show k = 1 by omega, pow_one] at hB; linarith
      have hfac : s_B.factorization = P.s.factorization := by
        ext q; by_cases hq : q.Prime
        · have h1 := fac_le_one_of_sqf hsB_sf hq; have h2 := fac_le_one_of_sqf P.hs_squarefree hq; have hfe := congrArg (fun m : ℕ => m.factorization q) heq
          rw [Nat.factorization_mul hsB_pos.ne' (pow_ne_zero 2 hy_pos.ne'), Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), Nat.factorization_pow, Nat.factorization_pow] at hfe
          simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hfe; omega
        · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
      have hs : s_B = P.s := by rw [← Nat.prod_factorization_pow_eq_self hsB_pos.ne', ← Nat.prod_factorization_pow_eq_self P.hs_pos.ne', hfac]
      exact ⟨hs, Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_left_cancel P.hs_pos (hs ▸ heq))⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := opn_plus_one_brauer_hilbert_obstructions P hB
    exact ⟨s_B, y, hsB_sf, hsB_odd, hB, hα1_eq, h1, h2, h3, h4, h5, h6, fun hp8 => opn_p_mod_eight_eq_five_sB_has_non_preimage P hp8 hB⟩
  · have hpos : 0 < P.p ^ k - 1 := by
      have := P.hp_prime.two_le; have := P.hp4; have : P.p ≤ P.p ^ k := (by simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos (by omega : 1 ≤ k)); omega
    obtain ⟨d_A, w, _, _, hw2d, hd_sf⟩ := Nat.sq_mul_squarefree_of_pos hpos
    have hA : P.p ^ k - 1 = d_A * w ^ 2 := by rw [← hw2d, mul_comm]
    obtain ⟨h1, h2, h3, _, _, h6⟩ := opn_minus_one_brauer_hilbert_obstructions P hd_sf hA
    exact ⟨d_A, w, hd_sf, hA, h1, h2, h3, fun r _ hr2 hrd => ⟨(h6 r hr2 hrd).2.1, (h6 r hr2 hrd).2.2⟩⟩

/-! ### Block 4 — Exact Cohomological Anti-Voight & Anti-Descartes Separation -/

/-- Voight's (2003) odd spoof perfect factorization `3⁴ · 7² · 11² · 19² · (-127)¹ = -22017975903`. -/
@[expose] def voightSpoof : SpoofFactorization := [(3, 4), (7, 2), (11, 2), (19, 2), (-127, 1)]

/-- **Cohomological Anti-Voight & Anti-Descartes Separation**: Voight's spoof (`P = -127 < 0`) violates
Archimedean triviality (`hilbertSymInf (-d) (-127) = -1` for `d > 0`) and satisfies `hilbertProd = 1`
on `(-3, -127)` and `(-1, -1)`; Descartes's spoof (`P = 22021 = 19 ^ 2 * 61`) fails `Nat.Prime 22021`. -/
theorem voight_and_descartes_brauer_hilbert_separation :
    IsSpoofPerfect voightSpoof ∧ (∀ d : ℕ, 0 < d → hilbertSymInf (-(d : ℤ)) (-127) = -1) ∧ (∀ a : ℤ, a ≠ 0 → hilbertSymTwo a (-127) = 1) ∧
    hilbertSymInf (-3) (-127) = -1 ∧ hilbertSymTwo (-3) (-127) = 1 ∧ @hilbertSymOdd 3 ⟨Nat.prime_three⟩ (-3) (-127) = -1 ∧
    @hilbertSymOdd 127 ⟨by norm_num⟩ (-3) (-127) = 1 ∧ hilbertProd (-3) (-127) = 1 ∧
    hilbertSymInf (-1) (-1) = -1 ∧ hilbertSymTwo (-1) (-1) = -1 ∧ hilbertProd (-1) (-1) = 1 ∧
    IsSpoofPerfect descartesSpoof ∧ 22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 := by
  have h127p : Nat.Prime 127 := (by norm_num); have h127_f2 := prime_fac_eq_zero h127p Nat.prime_two (by decide)
  have hvoight_two : ∀ a : ℤ, a ≠ 0 → hilbertSymTwo a (-127) = 1 := fun a _ => by
    unfold hilbertSymTwo; rw [show (-127 : ℤ).natAbs = 127 by rfl, h127_f2, show oddUnitPart (-127) = -127 by simp [oddUnitPart, h127_f2]]; norm_num
  have h3_odd : @hilbertSymOdd 3 ⟨Nat.prime_three⟩ (-3) (-127) = -1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [hilbertSymOdd_val_one_zero 3 (by simpa only [show (-3 : ℤ).natAbs = 3 by rfl] using Nat.prime_three.factorization_self)
      (by simpa only [show (-127 : ℤ).natAbs = 127 by rfl] using prime_fac_eq_zero h127p Nat.prime_three (by decide))]; norm_num
  have h127_odd : @hilbertSymOdd 127 ⟨h127p⟩ (-3) (-127) = 1 := by
    have : Fact (Nat.Prime 127) := ⟨h127p⟩
    rw [hilbertSymOdd_symm 127, hilbertSymOdd_val_one_zero 127 (by simpa only [show (-127 : ℤ).natAbs = 127 by rfl] using h127p.factorization_self)
      (by simpa only [show (-3 : ℤ).natAbs = 3 by rfl] using prime_fac_eq_zero Nat.prime_three h127p (by decide))]; norm_num
  refine ⟨by unfold IsSpoofPerfect voightSpoof; decide, fun d hd => by unfold hilbertSymInf; simp [hd.ne'],
    hvoight_two, by decide, hvoight_two (-3) (by decide), h3_odd, h127_odd, hilbert_product_formula (by decide) (by decide),
    by decide, by simp [hilbertSymTwo, oddUnitPart], hilbert_product_formula (by decide) (by decide),
    descartesSpoof_isSpoofPerfect, by norm_num, by norm_num⟩

end Strategy.Proofs
