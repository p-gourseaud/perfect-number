module

public import Assumptions.ExternalConjectures
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent
public import Strategy.Proofs.ImagQuadMinkowskiBounds
public import Strategy.Proofs.ImagQuadUniversalDescentAndGenus

import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rédei Matrix, 4-Rank Amplification, Ternary Norm Criteria, and GRH Littlewood Coupling

Pure-Mathlib (`v4.37.0`) Pillar 2: prime Kronecker symbol & Rédei matrix `R_D` over `ZMod 2`,
exact 4-torsion product `|T₄| = |T₂| * |S₂| ∣ |G|`, Gauss 2-torsion divisibility
`2 ^ (t - 1) ∣ |T₂|`, pure-`CommRing` ternary norm-equation criteria (`2 ^ t ∣ h(-d)`),
GRH Littlewood coupling on OPN Lock B & non-Euler primes, and concrete witness certificates.
-/

public section

namespace Strategy.Proofs

open NumberField QuadraticAlgebra Finset ArithmeticFunction
open scoped nonZeroDivisors sigma Real

/-! ### Block 1 — Exact Kronecker Symbol, Prime Discriminants, and Rédei Matrix `R_D` -/

/-- Prime Kronecker symbol `(a / p)` for `p = 2` and odd primes `p` (via Mathlib `legendreSym`). -/
@[expose] def kroneckerPrimeSym (a : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then if 2 ∣ a then 0 else if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1 else if hp : p.Prime then @legendreSym p ⟨hp⟩ a else 0
/-- Prime discriminant `p* = ±p ≡ 1 (mod 4)` for an odd prime `p`. -/
@[expose] def oddPrimeDisc (p : ℕ) : ℤ := if p % 4 = 1 then (p : ℤ) else -(p : ℤ)
/-- Fundamental discriminant `D` of `ℚ(√(-d))` for squarefree `d`. -/
@[expose] def fundDiscOfSqfree (d : ℕ) : ℤ := if d % 4 = 3 then -(d : ℤ) else -4 * (d : ℤ)
/-- Prime discriminant factor `D_p` for a ramified prime `p` of `ℚ(√(-d))`. -/
@[expose] def primeDiscOf (d p : ℕ) : ℤ :=
  if p = 2 then (if d % 4 = 1 then -4 else if (d / 2) % 4 = 1 then -8 else 8) else oddPrimeDisc p

private lemma prod_oddPrimeDisc_eq {S : Finset ℕ} (hodd : ∀ p ∈ S, p % 2 = 1) :
    ∏ p ∈ S, oddPrimeDisc p = if (∏ p ∈ S, p) % 4 = 1 then ((∏ p ∈ S, p : ℕ) : ℤ) else -((∏ p ∈ S, p : ℕ) : ℤ) := by
  have hinv : (∏ p ∈ S, oddPrimeDisc p) % 4 = 1 ∧
      ((∏ p ∈ S, oddPrimeDisc p) = ((∏ p ∈ S, p : ℕ) : ℤ) ∨ (∏ p ∈ S, oddPrimeDisc p) = -((∏ p ∈ S, p : ℕ) : ℤ)) := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨by decide, Or.inl rfl⟩
    | @insert p s hp ih =>
      have hp_odd : p % 2 = 1 := hodd p (Finset.mem_insert_self p s)
      obtain ⟨hs_mod, hs_sign⟩ := ih fun q hq ↦ hodd q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul]
      have hdm : oddPrimeDisc p % 4 = 1 := by dsimp only [oddPrimeDisc]; split_ifs <;> omega
      have hds : oddPrimeDisc p = (p : ℤ) ∨ oddPrimeDisc p = -(p : ℤ) := by dsimp only [oddPrimeDisc]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      refine ⟨by rw [Int.mul_emod, hdm, hs_mod]; decide, ?_⟩
      rcases hds with h1 | h1 <;> rcases hs_sign with h2 | h2 <;> rw [h1, h2]
      exacts [Or.inl rfl, Or.inr (by ring), Or.inr (by ring), Or.inl (by ring)]
  have hM_odd : (∏ p ∈ S, p) % 2 = 1 := by
    have h := Finset.prod_nat_mod S 2 (fun p ↦ p); rw [Finset.prod_congr rfl fun p hp ↦ hodd p hp, Finset.prod_const_one] at h; simpa using h
  split_ifs with hM1
  · exact hinv.2.resolve_right fun hneg ↦ by rw [hneg] at hinv; omega
  · exact hinv.2.resolve_left fun hpos ↦ by rw [hpos] at hinv; omega

/-- **Exact Prime-Discriminant Factorization**: for every squarefree `d ≥ 2`,
`∏ p ∈ imagQuadRamifiedPrimes d, primeDiscOf d p = fundDiscOfSqfree d`. -/
theorem prod_primeDiscOf_eq_fundDisc {d : ℕ} (_hd2 : 2 ≤ d) (hsq : Squarefree d) :
    ∏ p ∈ imagQuadRamifiedPrimes d, primeDiscOf d p = fundDiscOfSqfree d := by
  have hd_mod4 : d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by by_contra h; exact Nat.prime_two.not_isUnit (hsq 2 (by omega))
  have hpf : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  rcases hd_mod4 with hd1 | hd2' | hd3
  · have h2 : 2 ∉ d.primeFactors := fun h ↦ by have := Nat.dvd_of_mem_primeFactors h; omega
    have hodd : ∀ p ∈ d.primeFactors, p % 2 = 1 := fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left fun h ↦ h2 (h ▸ hp)
    simp only [imagQuadRamifiedPrimes, hd1, ↓reduceIte]
    rw [Finset.prod_insert h2, Finset.prod_congr rfl (g := oddPrimeDisc) fun p hp ↦ by simp only [primeDiscOf, show p ≠ 2 from fun h ↦ h2 (h ▸ hp), ↓reduceIte], prod_oddPrimeDisc_eq hodd, hpf]
    simp only [primeDiscOf, ↓reduceIte, hd1, fundDiscOfSqfree, show ¬ (1 : ℕ) = 3 by decide]
  · have h2 : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩
    have hodd : ∀ p ∈ d.primeFactors.erase 2, p % 2 = 1 := fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).eq_two_or_odd.resolve_left (Finset.ne_of_mem_erase hp)
    have hM : ∏ p ∈ d.primeFactors.erase 2, p = d / 2 := by have := Finset.mul_prod_erase d.primeFactors (fun p ↦ p) h2; rw [hpf] at this; omega
    simp only [imagQuadRamifiedPrimes, show ¬ d % 4 = 1 by omega, ↓reduceIte]
    rw [← Finset.mul_prod_erase _ (fun p ↦ primeDiscOf d p) h2, Finset.prod_congr rfl (g := oddPrimeDisc) fun p hp ↦ by simp only [primeDiscOf, Finset.ne_of_mem_erase hp, ↓reduceIte], prod_oddPrimeDisc_eq hodd, hM]
    simp only [primeDiscOf, ↓reduceIte, show ¬ d % 4 = 1 by omega, fundDiscOfSqfree, show ¬ d % 4 = 3 by omega]; split_ifs <;> omega
  · have h2 : 2 ∉ d.primeFactors := fun h ↦ by have := Nat.dvd_of_mem_primeFactors h; omega
    have hodd : ∀ p ∈ d.primeFactors, p % 2 = 1 := fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left fun h ↦ h2 (h ▸ hp)
    simp only [imagQuadRamifiedPrimes, show ¬ d % 4 = 1 by omega, ↓reduceIte]
    rw [Finset.prod_congr rfl (g := oddPrimeDisc) fun p hp ↦ by simp only [primeDiscOf, show p ≠ 2 from fun h ↦ h2 (h ▸ hp), ↓reduceIte], prod_oddPrimeDisc_eq hodd, hpf]
    simp only [fundDiscOfSqfree, hd3, show ¬ (3 : ℕ) = 1 by decide, ↓reduceIte]

/-- The Rédei matrix `R_D` over `ZMod 2` indexed by the ramified primes of `ℚ(√(-d))`. -/
@[expose] def redeiMatrix (d : ℕ) : Matrix (imagQuadRamifiedPrimes d) (imagQuadRamifiedPrimes d) (ZMod 2) :=
  fun i j ↦ if i ≠ j then (if kroneckerPrimeSym (primeDiscOf d i.1) j.1 = 1 then 0 else 1)
    else (if kroneckerPrimeSym (fundDiscOfSqfree d / primeDiscOf d i.1) i.1 = 1 then 0 else 1)

/-- The Rédei 4-rank `r_4(D) = t - 1 - rank_{𝔽_2}(R_D)`. -/
@[expose] noncomputable def redeiFourRank (d : ℕ) : ℕ :=
  (imagQuadRamifiedPrimes d).card - 1 - Matrix.rank (redeiMatrix d)

private lemma primeFactors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, Finset.singleton_union]
private lemma rank_vecMulVec_eq_one_zmod2 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (w : m → ZMod 2) (v : n → ZMod 2) (i : m) (j : n) (hne : Matrix.vecMulVec w v i j ≠ 0) : (Matrix.vecMulVec w v).rank = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : (Matrix.vecMulVec w v).rank ≤ 1 := Matrix.rank_vecMulVec_le w v
  have hpos : 0 < (Matrix.vecMulVec w v).rank := by
    rw [← Matrix.finrank_range_mulVecLin]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨(Matrix.vecMulVec w v).mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩, fun h0 ↦ by
      have hi := congrFun (congrArg Subtype.val h0) i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, ZeroMemClass.coe_zero, Pi.zero_apply] at hi; exact hne hi⟩
  omega
private lemma kronecker_prime_eval {a r : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : @legendreSym p ⟨hp⟩ a = r) : kroneckerPrimeSym a p = r := by simp only [kroneckerPrimeSym, hp2, ↓reduceIte, hp, ↓reduceDIte, h]
private lemma redeiFourRank_61_eq_zero : redeiFourRank 61 = 0 := by
  have hS : imagQuadRamifiedPrimes 61 = {2, 61} := by simp only [imagQuadRamifiedPrimes, ↓reduceIte, (by decide : Nat.Prime 61).primeFactors]
  have hcard : (imagQuadRamifiedPrimes 61).card = 2 := by rw [hS]; decide
  have hmem : ∀ i : imagQuadRamifiedPrimes 61, i.1 = 2 ∨ i.1 = 61 := fun i ↦ by have hi : i.1 ∈ ({2, 61} : Finset ℕ) := hS ▸ i.2; simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  have hk1 : kroneckerPrimeSym (-4) 61 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num)
  have hk2 : kroneckerPrimeSym 61 2 = -1 := by simp only [kroneckerPrimeSym, ↓reduceIte]; norm_num
  have hne : ∀ {a b : ℕ} {x y : imagQuadRamifiedPrimes 61}, x.1 = a → y.1 = b → a ≠ b → x ≠ y := fun hx hy hab h ↦ hab (hx.symm.trans ((congrArg Subtype.val h).trans hy))
  have hmat : redeiMatrix 61 = Matrix.vecMulVec (fun _ : imagQuadRamifiedPrimes 61 ↦ (1 : ZMod 2)) (fun j ↦ if j.1 = 2 then 1 else 0) := by
    ext i j; rcases hmem i with hi | hi <;> rcases hmem j with hj | hj
    · have hij : i = j := Subtype.ext (hi.trans hj.symm); simp only [redeiMatrix, hij, ne_eq, not_true_eq_false, ↓reduceIte, Matrix.vecMulVec_apply, hj, mul_one, fundDiscOfSqfree, primeDiscOf]; norm_num [hk2]
    · simp only [redeiMatrix, hne hi hj (by decide), ne_eq, not_false_eq_true, ↓reduceIte, Matrix.vecMulVec_apply, hi, hj, mul_zero, primeDiscOf, show (61 : ℕ) ≠ 2 by decide, hk1]
    · simp only [redeiMatrix, hne hi hj (by decide), ne_eq, not_false_eq_true, ↓reduceIte, Matrix.vecMulVec_apply, hi, hj, mul_one, primeDiscOf, oddPrimeDisc, show (61 : ℕ) ≠ 2 by decide]; norm_num [hk2]
    · have hij : i = j := Subtype.ext (hi.trans hj.symm); simp only [redeiMatrix, hij, ne_eq, not_true_eq_false, ↓reduceIte, Matrix.vecMulVec_apply, hj, mul_zero, fundDiscOfSqfree, primeDiscOf, oddPrimeDisc, show (61 : ℕ) ≠ 2 by decide]; norm_num [hk1]
  rw [redeiFourRank, hcard, hmat, rank_vecMulVec_eq_one_zmod2 _ _ ⟨2, hS ▸ by decide⟩ ⟨2, hS ▸ by decide⟩ (by simp only [Matrix.vecMulVec_apply, ↓reduceIte, mul_one]; decide)]
private lemma redeiFourRank_145_eq_one : redeiFourRank 145 = 1 := by
  have hS : imagQuadRamifiedPrimes 145 = {2, 5, 29} := by simp only [imagQuadRamifiedPrimes, ↓reduceIte]; rw [show (145 : ℕ) = 5 * 29 by decide, primeFactors_mul_primes (by decide) (by decide)]
  have hcard : (imagQuadRamifiedPrimes 145).card = 3 := by rw [hS]; decide
  have hmem : ∀ i : imagQuadRamifiedPrimes 145, i.1 = 2 ∨ i.1 = 5 ∨ i.1 = 29 := fun i ↦ by have hi : i.1 ∈ ({2, 5, 29} : Finset ℕ) := hS ▸ i.2; simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  have hk145 : kroneckerPrimeSym 145 2 = 1 := by simp only [kroneckerPrimeSym, ↓reduceIte]; norm_num
  have hk52 : kroneckerPrimeSym 5 2 = -1 := by simp only [kroneckerPrimeSym, ↓reduceIte]; norm_num
  have hk292 : kroneckerPrimeSym 29 2 = -1 := by simp only [kroneckerPrimeSym, ↓reduceIte]; norm_num
  have hk45 : kroneckerPrimeSym (-4) 5 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num); have hk429 : kroneckerPrimeSym (-4) 29 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num)
  have hk529 : kroneckerPrimeSym 5 29 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num); have hk295 : kroneckerPrimeSym 29 5 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num)
  have hk116 : kroneckerPrimeSym (-116) 5 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num); have hk20 : kroneckerPrimeSym (-20) 29 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num)
  have hne : ∀ {a b : ℕ} {x y : imagQuadRamifiedPrimes 145}, x.1 = a → y.1 = b → a ≠ b → x ≠ y := fun hx hy hab h ↦ hab (hx.symm.trans ((congrArg Subtype.val h).trans hy))
  have hmat : redeiMatrix 145 = Matrix.vecMulVec (fun i : imagQuadRamifiedPrimes 145 ↦ if i.1 = 2 then (0 : ZMod 2) else 1) (fun j ↦ if j.1 = 2 then 1 else 0) := by
    ext i j; rcases hmem i with hi | hi | hi <;> rcases hmem j with hj | hj | hj
    · have hij : i = j := Subtype.ext (hi.trans hj.symm); simp only [redeiMatrix, hij, ne_eq, not_true_eq_false, ↓reduceIte, Matrix.vecMulVec_apply, hj, zero_mul, fundDiscOfSqfree, primeDiscOf]; norm_num [hk145]
    · simp only [redeiMatrix, hne hi hj (by decide), ne_eq, not_false_eq_true, ↓reduceIte, Matrix.vecMulVec_apply, hi, hj, mul_zero, primeDiscOf, show (5 : ℕ) ≠ 2 by decide, hk45]
    · simp only [redeiMatrix, hne hi hj (by decide), ne_eq, not_false_eq_true, ↓reduceIte, Matrix.vecMulVec_apply, hi, hj, mul_zero, primeDiscOf, show (29 : ℕ) ≠ 2 by decide, hk429]
    · simp only [redeiMatrix, hne hi hj (by decide), ne_eq, not_false_eq_true, ↓reduceIte, Matrix.vecMulVec_apply, hi, hj, mul_one, primeDiscOf, oddPrimeDisc, show (5 : ℕ) ≠ 2 by decide]; norm_num [hk52]
    · have hij : i = j := Subtype.ext (hi.trans hj.symm); simp only [redeiMatrix, hij, ne_eq, not_true_eq_false, ↓reduceIte, Matrix.vecMulVec_apply, hj, mul_zero, fundDiscOfSqfree, primeDiscOf, oddPrimeDisc, show (5 : ℕ) ≠ 2 by decide]; norm_num [hk116]
    · simp only [redeiMatrix, hne hi hj (by decide), ne_eq, not_false_eq_true, ↓reduceIte, Matrix.vecMulVec_apply, hi, hj, mul_zero, primeDiscOf, oddPrimeDisc, show (5 : ℕ) ≠ 2 by decide, show (29 : ℕ) ≠ 2 by decide]; norm_num [hk529]
    · simp only [redeiMatrix, hne hi hj (by decide), ne_eq, not_false_eq_true, ↓reduceIte, Matrix.vecMulVec_apply, hi, hj, mul_one, primeDiscOf, oddPrimeDisc, show (29 : ℕ) ≠ 2 by decide]; norm_num [hk292]
    · simp only [redeiMatrix, hne hi hj (by decide), ne_eq, not_false_eq_true, ↓reduceIte, Matrix.vecMulVec_apply, hi, hj, mul_zero, primeDiscOf, oddPrimeDisc, show (29 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 2 by decide]; norm_num [hk295]
    · have hij : i = j := Subtype.ext (hi.trans hj.symm); simp only [redeiMatrix, hij, ne_eq, not_true_eq_false, ↓reduceIte, Matrix.vecMulVec_apply, hj, mul_zero, fundDiscOfSqfree, primeDiscOf, oddPrimeDisc, show (29 : ℕ) ≠ 2 by decide]; norm_num [hk20]
  rw [redeiFourRank, hcard, hmat, rank_vecMulVec_eq_one_zmod2 _ _ ⟨5, hS ▸ by decide⟩ ⟨2, hS ▸ by decide⟩ (by simp only [Matrix.vecMulVec_apply, show (5 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_one]; decide)]
private lemma redeiFourRank_pair_zero_mat {d q : ℕ} (hS : imagQuadRamifiedPrimes d = {2, q}) (hq2 : q ≠ 2)
    (h1 : kroneckerPrimeSym (primeDiscOf d 2) q = 1) (h2 : kroneckerPrimeSym (primeDiscOf d q) 2 = 1)
    (h3 : fundDiscOfSqfree d / primeDiscOf d 2 = primeDiscOf d q) (h4 : fundDiscOfSqfree d / primeDiscOf d q = primeDiscOf d 2) : redeiFourRank d = 1 := by
  have hcard : (imagQuadRamifiedPrimes d).card = 2 := by rw [hS, Finset.card_pair hq2.symm]
  have hzero : redeiMatrix d = 0 := by
    ext i j
    have hi : i.1 = 2 ∨ i.1 = q := by have hm : i.1 ∈ ({2, q} : Finset ℕ) := hS ▸ i.2; simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hj : j.1 = 2 ∨ j.1 = q := by have hm : j.1 ∈ ({2, q} : Finset ℕ) := hS ▸ j.2; simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have hij : i = j := Subtype.ext (hi.trans hj.symm); simp only [redeiMatrix, hij, ne_eq, not_true_eq_false, ↓reduceIte, hj, h3, h2, Matrix.zero_apply]
    · have hij : i ≠ j := fun h ↦ hq2 ((congrArg Subtype.val h).symm.trans hi |>.symm.trans hj).symm; simp only [redeiMatrix, hij, ne_eq, not_false_eq_true, ↓reduceIte, hi, hj, h1, Matrix.zero_apply]
    · have hij : i ≠ j := fun h ↦ hq2 ((congrArg Subtype.val h).trans hj |>.symm.trans hi).symm; simp only [redeiMatrix, hij, ne_eq, not_false_eq_true, ↓reduceIte, hi, hj, h2, Matrix.zero_apply]
    · have hij : i = j := Subtype.ext (hi.trans hj.symm); simp only [redeiMatrix, hij, ne_eq, not_true_eq_false, ↓reduceIte, hj, h4, h1, Matrix.zero_apply]
  rw [redeiFourRank, hcard, hzero, Matrix.rank_zero]

/-- **Phase-0 Spot Checks on Prime Discriminants, Kronecker Symbols, and Rédei 4-Ranks**
for `D ∈ {-580, -244, -56, -136, -356}` (`d ∈ {145, 61, 14, 34, 89}`). -/
theorem redei_spot_checks :
    (fundDiscOfSqfree 145 = -580 ∧ (∏ p ∈ imagQuadRamifiedPrimes 145, primeDiscOf 145 p) = -580 ∧ redeiFourRank 145 = 1) ∧
    (fundDiscOfSqfree 61 = -244 ∧ (∏ p ∈ imagQuadRamifiedPrimes 61, primeDiscOf 61 p) = -244 ∧ redeiFourRank 61 = 0) ∧
    (primeDiscOf 14 2 = 8 ∧ kroneckerPrimeSym 8 7 = 1 ∧ kroneckerPrimeSym (-7) 2 = 1 ∧ redeiFourRank 14 = 1) ∧
    (primeDiscOf 34 2 = -8 ∧ kroneckerPrimeSym (-8) 17 = 1 ∧ kroneckerPrimeSym 17 2 = 1 ∧ redeiFourRank 34 = 1) ∧
    (primeDiscOf 89 2 = -4 ∧ kroneckerPrimeSym (-4) 89 = 1 ∧ kroneckerPrimeSym 89 2 = 1 ∧ redeiFourRank 89 = 1) := by
  have hsq145 : Squarefree 145 := Nat.squarefree_mul_iff.mpr ⟨by decide, (by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 29).squarefree⟩
  have hk_8_7 : kroneckerPrimeSym 8 7 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num); have hk_n7_2 : kroneckerPrimeSym (-7) 2 = 1 := by simp only [kroneckerPrimeSym, ↓reduceIte]; norm_num
  have hk_n8_17 : kroneckerPrimeSym (-8) 17 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num); have hk_17_2 : kroneckerPrimeSym 17 2 = 1 := by simp only [kroneckerPrimeSym, ↓reduceIte]; norm_num
  have hk_n4_89 : kroneckerPrimeSym (-4) 89 = 1 := kronecker_prime_eval (by decide) (by decide) (by norm_num); have hk_89_2 : kroneckerPrimeSym 89 2 = 1 := by simp only [kroneckerPrimeSym, ↓reduceIte]; norm_num
  refine ⟨⟨by decide, (prod_primeDiscOf_eq_fundDisc (by decide) hsq145).trans (by decide), redeiFourRank_145_eq_one⟩,
    ⟨by decide, (prod_primeDiscOf_eq_fundDisc (by decide) (by decide : Nat.Prime 61).squarefree).trans (by decide), redeiFourRank_61_eq_zero⟩,
    ⟨by decide, hk_8_7, hk_n7_2, redeiFourRank_pair_zero_mat (by simp only [imagQuadRamifiedPrimes, show ¬ (14 : ℕ) % 4 = 1 by decide, ↓reduceIte]; rw [show (14 : ℕ) = 2 * 7 by decide, primeFactors_mul_primes (by decide) (by decide)]) (by decide) hk_8_7 hk_n7_2 (by decide) (by decide)⟩,
    ⟨by decide, hk_n8_17, hk_17_2, redeiFourRank_pair_zero_mat (by simp only [imagQuadRamifiedPrimes, show ¬ (34 : ℕ) % 4 = 1 by decide, ↓reduceIte]; rw [show (34 : ℕ) = 2 * 17 by decide, primeFactors_mul_primes (by decide) (by decide)]) (by decide) hk_n8_17 hk_17_2 (by decide) (by decide)⟩,
    ⟨by decide, hk_n4_89, hk_89_2, redeiFourRank_pair_zero_mat (by simp only [imagQuadRamifiedPrimes, ↓reduceIte, (by decide : Nat.Prime 89).primeFactors]) (by decide) hk_n4_89 hk_89_2 (by decide) (by decide)⟩⟩

/-! ### Block 2 — Unconditional 4-Torsion Class-Group Amplification -/

/-- The 2-torsion subgroup `G[2] = {x : G | x ^ 2 = 1}` of a commutative group `G`. -/
@[expose] def twoTorsionSubgroup (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {x : G | x ^ 2 = 1}; one_mem' := one_pow 2
  mul_mem' := fun {a b} ha hb ↦ by change (a * b) ^ 2 = 1; rw [mul_pow, ha, hb, one_mul]
  inv_mem' := fun {a} ha ↦ by change a⁻¹ ^ 2 = 1; rw [inv_pow, ha, inv_one]
/-- The 4-torsion subgroup `G[4] = {x : G | x ^ 4 = 1}` of a commutative group `G`. -/
@[expose] def fourTorsionSubgroup (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {x : G | x ^ 4 = 1}; one_mem' := one_pow 4
  mul_mem' := fun {a b} ha hb ↦ by change (a * b) ^ 4 = 1; rw [mul_pow, ha, hb, one_mul]
  inv_mem' := fun {a} ha ↦ by change a⁻¹ ^ 4 = 1; rw [inv_pow, ha, inv_one]
/-- The 2-torsion-squares subgroup `G[2] ∩ G^2 = {x : G | x ^ 2 = 1 ∧ ∃ c, c ^ 2 = x}`. -/
@[expose] def twoTorsionSquareSubgroup (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {x : G | x ^ 2 = 1 ∧ ∃ c : G, c ^ 2 = x}; one_mem' := ⟨one_pow 2, 1, one_pow 2⟩
  mul_mem' := fun {a b} ⟨ha, c₁, hc₁⟩ ⟨hb, c₂, hc₂⟩ ↦ ⟨by rw [mul_pow, ha, hb, one_mul], c₁ * c₂, by rw [mul_pow, hc₁, hc₂]⟩
  inv_mem' := fun {a} ⟨ha, c, hc⟩ ↦ ⟨by rw [inv_pow, ha, inv_one], c⁻¹, by rw [inv_pow, hc]⟩

/-- **Exact 4-Torsion Subgroup Product Theorem**: for every finite commutative group `G`,
`|G[4]| = |G[2]| * |G[2] ∩ G^2|` and `|G[2]| * |G[2] ∩ G^2| ∣ |G|`. -/
theorem card_fourTorsion_eq_twoTorsion_mul_sq_inter (G : Type*) [CommGroup G] [Finite G] :
    Nat.card (fourTorsionSubgroup G) = Nat.card (twoTorsionSubgroup G) * Nat.card (twoTorsionSquareSubgroup G) ∧
    Nat.card (twoTorsionSubgroup G) * Nat.card (twoTorsionSquareSubgroup G) ∣ Nat.card G := by
  let φ : fourTorsionSubgroup G →* twoTorsionSquareSubgroup G :=
    { toFun := fun x ↦ ⟨x.1 ^ 2, ⟨by rw [← pow_mul]; exact x.2, x.1, rfl⟩⟩, map_one' := Subtype.ext (one_pow 2), map_mul' := fun x y ↦ Subtype.ext (mul_pow x.1 y.1 2) }
  have hsurj : Function.Surjective φ := fun ⟨y, hy2, c, hc⟩ ↦ ⟨⟨c, show c ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hc]; exact hy2⟩, Subtype.ext hc⟩
  let eKer : φ.ker ≃ twoTorsionSubgroup G :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, congrArg Subtype.val (MonoidHom.mem_ker.mp hx)⟩,
      invFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, show y ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hy, one_pow]⟩, MonoidHom.mem_ker.mpr (Subtype.ext hy)⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : Nat.card (fourTorsionSubgroup G) = Nat.card (twoTorsionSubgroup G) * Nat.card (twoTorsionSquareSubgroup G) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, Nat.card_congr eKer, mul_comm]
  exact ⟨hcard, hcard ▸ Subgroup.card_subgroup_dvd_card (fourTorsionSubgroup G)⟩

private lemma quadAlg_norm_nonneg_ne3' {d : ℕ} (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) : 0 ≤ QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]; have : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
private lemma imagQuad_absNorm_span_natCast_local {d : ℕ} (hd : 0 < d) (q : ℕ) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩; Ideal.absNorm (Ideal.span {(q : 𝓞 (ImagQuadField d))}) = q ^ 2 := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  rw [Ideal.absNorm_span_singleton, show (q : 𝓞 (ImagQuadField d)) = algebraMap ℤ _ (q : ℤ) by simp only [map_natCast],
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, QuadraticAlgebra.finrank_eq_two, Int.natAbs_pow, Int.natAbs_natCast]
private lemma ideal_sq_le_span_of_mul_mem' {R : Type*} [CommRing R] {a b : R} (hb : b * b ∈ Ideal.span {a}) : (Ideal.span {a, b}) ^ 2 ≤ Ideal.span {a} := by
  rw [sq, Ideal.span_mul_span, Ideal.span_le]; rintro z ⟨x, hx, y, hy, rfl⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hx2
  · exact Ideal.mul_mem_right y _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Set.mem_singleton_iff.mp hx2]; rcases Set.mem_insert_iff.mp hy with rfl | hy2
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Set.mem_singleton_iff.mp hy2]; exact hb
private lemma ideal_sq_eq_span_of_mul_coprime {R : Type*} [CommRing R] {a b : ℕ} (hcop : Nat.Coprime a b) {η : R} (hη : η * η = -((a * b : ℕ) : R)) :
    (Ideal.span {(a : R), η}) ^ 2 = Ideal.span {(a : R)} := by
  apply le_antisymm (ideal_sq_le_span_of_mul_mem' (by rw [hη, Nat.cast_mul, show -((a : R) * (b : R)) = (a : R) * -(b : R) by ring]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
  rw [Ideal.span_singleton_le_iff_mem, sq]
  have ha_eq : (a : R) = ((a : R) * (a : R)) * (Nat.gcdA a b : R) + (-(η * η)) * (Nat.gcdB a b : R) := by
    have hb := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one, Nat.cast_one] at hb
    have h2 := congrArg ((a : R) * ·) (show (1 : R) = (a : R) * (Nat.gcdA a b : R) + (b : R) * (Nat.gcdB a b : R) by simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := R)) hb)
    rwa [mul_one, mul_add, ← mul_assoc, ← mul_assoc, show (a : R) * (b : R) = -(η * η) by rw [← Nat.cast_mul, hη, neg_neg]] at h2
  have ham : (a : R) ∈ Ideal.span {(a : R), η} := Ideal.subset_span (Set.mem_insert _ _)
  have hηm : η ∈ Ideal.span {(a : R), η} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmem : ((a : R) * (a : R)) * (Nat.gcdA a b : R) + (-(η * η)) * (Nat.gcdB a b : R) ∈ Ideal.span {(a : R), η} * Ideal.span {(a : R), η} :=
    Submodule.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ham ham)) (Ideal.mul_mem_right _ _ (Submodule.neg_mem _ (Ideal.mul_mem_mul hηm hηm)))
  rwa [← ha_eq] at hmem
private lemma ideal_sq_eq_span_two_mod4_eq1' {d : ℕ} (hd4 : d % 4 = 1) :
    (Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω}) ^ 2 = Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0)} := by
  have h1ω_sq : ((1 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) + ω) * (1 + ω) = (2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * ⟨-2 * ((d / 4 : ℕ) : ℤ), 1⟩ := by
    ext; · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; omega
    · simp [QuadraticAlgebra.im_mul]
  apply le_antisymm (ideal_sq_le_span_of_mul_mem' (by rw [h1ω_sq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
  rw [Ideal.span_singleton_le_iff_mem, sq]
  have h2_id : (2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) = 2 * (1 + ω) - (1 + ω) * (1 + ω) - ((d / 4 : ℕ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (2 * 2) := by
    ext; · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]; omega
    · simp [QuadraticAlgebra.im_mul]
  have h2m : (2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ∈ Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω} := Ideal.subset_span (Set.mem_insert _ _)
  have h1m : (1 + ω : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ∈ Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmem : (2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (1 + ω) - (1 + ω) * (1 + ω) - ((d / 4 : ℕ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (2 * 2) ∈ Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω} * Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω} := Submodule.sub_mem _ (Submodule.sub_mem _ (Ideal.mul_mem_mul h2m h1m) (Ideal.mul_mem_mul h1m h1m)) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2m h2m))
  rwa [← h2_id] at hmem
private lemma genus_reduce_mul_eq' {d c u v : ℕ} {A : Finset ℕ} (hsq : Squarefree d) (hsub : A ⊆ d.primeFactors) (heq : u ^ 2 + d * v ^ 2 = c * ∏ q ∈ A, q) :
    ∃ u₀ : ℕ, (∏ q ∈ A, q) * u₀ ^ 2 + (∏ q ∈ d.primeFactors \ A, q) * v ^ 2 = c ∧ (∏ q ∈ A, q) * (∏ q ∈ d.primeFactors \ A, q) = d ∧ (d % 2 = 1 → (∏ q ∈ A, q) % 2 = 1 ∧ (∏ q ∈ d.primeFactors \ A, q) % 2 = 1) := by
  set mA := ∏ q ∈ A, q; set mB := ∏ q ∈ d.primeFactors \ A, q
  have hAB : mA * mB = d := by rw [mul_comm, Finset.prod_sdiff hsub, Nat.prod_primeFactors_of_squarefree hsq]
  have hmA_pos : 0 < mA := Nat.pos_of_ne_zero fun h0 ↦ hsq.ne_zero (by rw [← hAB, h0, zero_mul])
  have hmA_sq : Squarefree mA := hsq.squarefree_of_dvd ⟨mB, hAB.symm⟩
  have hmA_dvd_u2 : mA ∣ u ^ 2 := (Nat.dvd_add_iff_left (dvd_mul_right mA (mB * v ^ 2))).mpr (by rw [show u ^ 2 + mA * (mB * v ^ 2) = mA * c by rw [← mul_assoc, hAB]; linarith]; exact dvd_mul_right mA c)
  have hmA_dvd_u : mA ∣ u := by
    by_cases hu0 : u = 0
    · subst hu0; exact dvd_zero mA
    · rw [← Nat.factorization_le_iff_dvd hmA_sq.ne_zero hu0]; intro p; by_cases hp : p.Prime
      · have hle2 := (Nat.factorization_le_iff_dvd hmA_sq.ne_zero (pow_ne_zero 2 hu0)).mpr hmA_dvd_u2 p; rw [Nat.factorization_pow] at hle2; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hle2
        have hm1 : mA.factorization p ≤ 1 := by by_contra h2; exact hp.not_isUnit (hmA_sq p (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hmA_sq.ne_zero).mpr (by omega)))
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime mA hp]; exact Nat.zero_le _
  rcases hmA_dvd_u with ⟨u₀, hu₀⟩
  refine ⟨u₀, Nat.mul_left_cancel hmA_pos (by calc _ = (mA * u₀) ^ 2 + (mA * mB) * v ^ 2 := by ring
    _ = mA * c := by rw [← hu₀, hAB, heq]; ring), hAB, fun hd2 ↦
    ⟨by by_contra h; have : 2 ∣ d := dvd_trans (by omega : 2 ∣ mA) ⟨mB, hAB.symm⟩; omega, by by_contra h; have : 2 ∣ d := dvd_trans (by omega : 2 ∣ mB) ⟨mA, by rw [mul_comm, hAB]⟩; omega⟩⟩
private lemma genus_eq_empty_or_all' {d : ℕ} {A : Finset ℕ} (hsub : A ⊆ d.primeFactors) (h1 : ∏ q ∈ A, q = 1 ∨ ∏ q ∈ d.primeFactors \ A, q = 1) : A = ∅ ∨ A = d.primeFactors := by
  have hempty : ∀ B ⊆ d.primeFactors, ∏ q ∈ B, q = 1 → B = ∅ := fun B hB hB1 ↦ by
    by_contra hne; obtain ⟨q, hqB⟩ := Finset.ne_empty_iff_nonempty.mp hne; exact (Nat.prime_of_mem_primeFactors (hB hqB)).not_dvd_one (hB1 ▸ Finset.dvd_prod_of_mem _ hqB)
  exact h1.elim (fun hA ↦ Or.inl (hempty A hsub hA)) (fun hB ↦ Or.inr (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp (hempty _ Finset.sdiff_subset hB))))
private lemma genus_kernel_norm_ne3' {d : ℕ} {A : Finset ℕ} (hd1 : 1 < d) (hsq : Squarefree d) (hsub : A ⊆ imagQuadRamifiedPrimes d)
    (α : QuadraticAlgebra ℤ (-(d : ℤ)) 0) (hnorm : QuadraticAlgebra.norm α = ((∏ q ∈ A, q : ℕ) : ℤ)) : A = ∅ ∨ A = d.primeFactors := by
  have heq : α.re.natAbs ^ 2 + d * α.im.natAbs ^ 2 = ∏ q ∈ A, q := by rw [QuadraticAlgebra.norm_def] at hnorm; exact Int.natCast_inj.mp (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]; linarith)
  by_cases hcase : d % 4 = 1 ∧ 2 ∈ A
  · exfalso; set A' := A.erase 2
    have hsub' : A' ⊆ d.primeFactors := fun q hq ↦ by have hmem := hsub (Finset.mem_of_mem_erase hq); simp only [imagQuadRamifiedPrimes, hcase.1, ↓reduceIte, Finset.mem_insert] at hmem; exact hmem.resolve_left (Finset.ne_of_mem_erase hq)
    obtain ⟨x₀, hred, hAB, hodd'⟩ := genus_reduce_mul_eq' (c := 2) hsq hsub' (by rw [heq, ← Finset.mul_prod_erase A (fun q ↦ q) hcase.2])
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
      exacts [(Finset.mem_insert.mp hmem).resolve_left fun h2 ↦ hcase ⟨h1, h2 ▸ hq⟩, hmem]
    obtain ⟨x₀, hred, _, _⟩ := genus_reduce_mul_eq' (c := 1) hsq hsub' (by rw [one_mul]; exact heq)
    exact genus_eq_empty_or_all' hsub' ((show (∏ q ∈ A, q) * x₀ ^ 2 = 1 ∨ (∏ q ∈ d.primeFactors \ A, q) * α.im.natAbs ^ 2 = 1 by omega).elim (fun h ↦ Or.inl (Nat.eq_one_of_mul_eq_one_right h)) (fun h ↦ Or.inr (Nat.eq_one_of_mul_eq_one_right h)))
private lemma genus_kernel_norm_eq3' {d : ℕ} {A : Finset ℕ} (hsq : Squarefree d) (hd3 : d % 4 = 3) (hsub : A ⊆ imagQuadRamifiedPrimes d)
    (α : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) (hnorm : QuadraticAlgebra.norm α = ((∏ q ∈ A, q : ℕ) : ℤ)) : A = ∅ ∨ A = d.primeFactors := by
  have hsub' : A ⊆ d.primeFactors := by simpa only [imagQuadRamifiedPrimes, show ¬ d % 4 = 1 by omega, ↓reduceIte] using hsub
  have h4 := QuadraticAlgebra.four_mul_norm_eq α; rw [hnorm, QuadraticAlgebra.discr_def, QuadraticAlgebra.trace_def] at h4
  have hc4 : (4 : ℤ) * (((d + 1) / 4 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
  have heq4 : (2 * α.re + α.im).natAbs ^ 2 + d * α.im.natAbs ^ 2 = 4 * ∏ q ∈ A, q := Int.natCast_inj.mp (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]; nlinarith)
  obtain ⟨u₀, hred, _, hodd'⟩ := genus_reduce_mul_eq' (c := 4) hsq hsub' heq4
  have hodd := hodd' (by omega); set mA := ∏ q ∈ A, q; set mB := ∏ q ∈ d.primeFactors \ A, q
  refine genus_eq_empty_or_all' hsub' ?_; by_contra h
  have h3A : 3 ≤ mA := (by omega); have h3B : 3 ≤ mB := (by omega); have hu_le : u₀ ≤ 1 := (by nlinarith); have hv_le : α.im.natAbs ≤ 1 := (by nlinarith)
  rcases (show u₀ = 0 ∨ u₀ = 1 by omega) with hu | hu <;> rcases (show α.im.natAbs = 0 ∨ α.im.natAbs = 1 by omega) with hv | hv <;> rw [hu, hv] at hred <;> omega
private lemma genus_lift_ramified_ideals' {d : ℕ} {a b : ℤ} {S : Finset ℕ} (hd : 0 < d) [Fact (¬ IsSquare (-(d : ℚ)))]
    (e : 𝓞 (ImagQuadField d) ≃+* QuadraticAlgebra ℤ a b) (hnn : ∀ z : QuadraticAlgebra ℤ a b, 0 ≤ QuadraticAlgebra.norm z)
    (hJ : ∀ q : S, ∃ J : Ideal (QuadraticAlgebra ℤ a b), J ^ 2 = Ideal.span {(q.1 : QuadraticAlgebra ℤ a b)})
    (hclass : ∀ A ⊆ S, ∀ α : QuadraticAlgebra ℤ a b, QuadraticAlgebra.norm α = ((∏ q ∈ A, q : ℕ) : ℤ) → A = ∅ ∨ A = d.primeFactors) :
    ∃ I : ↥S → Ideal (𝓞 (ImagQuadField d)), (∀ q : S, (I q) ^ 2 = Ideal.span {(q.1 : 𝓞 (ImagQuadField d))}) ∧
      ∀ F : Finset ↥S, Submodule.IsPrincipal (∏ q ∈ F, I q) → F.map ⟨Subtype.val, Subtype.val_injective⟩ = ∅ ∨ F.map ⟨Subtype.val, Subtype.val_injective⟩ = d.primeFactors := by
  choose J hJsq using hJ
  refine ⟨fun q ↦ (J q).map e.symm.toRingHom, fun q ↦ by rw [← Ideal.map_pow, hJsq q, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast], fun F ⟨αO, hαO⟩ ↦ ?_⟩
  set A := F.map ⟨Subtype.val, Subtype.val_injective⟩
  have hnorm_I : ∀ q : S, Ideal.absNorm ((J q).map e.symm.toRingHom) = q.1 := fun q ↦ Nat.pow_left_injective (by decide : 2 ≠ 0) (by dsimp only; rw [← map_pow, ← Ideal.map_pow, hJsq q, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast, imagQuad_absNorm_span_natCast_local hd q.1])
  have hN_lhs : Ideal.absNorm (Ideal.span {αO}) = (QuadraticAlgebra.norm (e αO)).natAbs := by rw [Ideal.absNorm_span_singleton, (Algebra.norm_eq_of_algEquiv e.toIntAlgEquiv αO).symm]; exact congrArg Int.natAbs (Algebra.norm_quadraticAlgebra_apply (e αO))
  have hN_rhs : Ideal.absNorm (∏ q ∈ F, (J q).map e.symm.toRingHom) = ∏ q ∈ A, q := by rw [map_prod, Finset.prod_congr rfl fun q _ ↦ hnorm_I q]; exact (Finset.prod_map F ⟨Subtype.val, Subtype.val_injective⟩ id).symm
  exact hclass A (fun x hx ↦ by rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩; exact q.2) (e αO) (by rw [← Int.natAbs_of_nonneg (hnn (e αO)), ← hN_lhs, ← (show (∏ q ∈ F, (J q).map e.symm.toRingHom) = Ideal.span {αO} from hαO), hN_rhs])

/-- **Pure-Mathlib Gauss 2-Torsion Divisibility**: for every squarefree `d > 0`,
`2 ^ ((imagQuadRamifiedPrimes d).card - 1) ∣ Nat.card (twoTorsionSubgroup (ClassGroup (𝓞 (ImagQuadField d))))`. -/
theorem imagQuad_genus_two_pow_dvd_twoTorsion {d : ℕ} (hd : 0 < d) (hsq : Squarefree d) :
    letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩;
    2 ^ ((imagQuadRamifiedPrimes d).card - 1) ∣ Nat.card (twoTorsionSubgroup (ClassGroup (𝓞 (ImagQuadField d)))) := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  by_cases hd1 : d = 1
  · subst hd1; simp [imagQuadRamifiedPrimes]
  · have hd_gt1 : 1 < d := (by omega); classical
    set S := imagQuadRamifiedPrimes d; let emb : ↥S ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq ↦ by
      dsimp only [S, imagQuadRamifiedPrimes] at hq; split_ifs at hq
      exacts [(Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ Nat.prime_two) Nat.prime_of_mem_primeFactors, Nat.prime_of_mem_primeFactors hq]
    have hS_pos : 1 ≤ S.card := by obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1); have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩; exact Finset.card_pos.mpr ⟨p, by dsimp only [S, imagQuadRamifiedPrimes]; split_ifs; exacts [Finset.mem_insert_of_mem hpf, hpf]⟩
    have hd_mod4 : (d % 4 = 1 ∨ d % 4 = 2) ∨ d % 4 = 3 := by by_contra h; exact Nat.prime_two.not_isUnit (hsq 2 (by omega))
    have hcop_div : ∀ q, q.Prime → q ∣ d → Nat.Coprime q (d / q) := fun q hq hqd ↦ Nat.coprime_of_dvd fun r hr hrq hrd ↦ by rcases (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq with rfl; exact hq.not_isUnit (hsq r (Nat.mul_div_cancel' hqd ▸ mul_dvd_mul_left r hrd))
    obtain ⟨I, hI_sq, hker_class⟩ : ∃ I : ↥S → Ideal (𝓞 (ImagQuadField d)), (∀ q : S, (I q) ^ 2 = Ideal.span {(q.1 : 𝓞 (ImagQuadField d))}) ∧
        ∀ F : Finset ↥S, Submodule.IsPrincipal (∏ q ∈ F, I q) → F.map emb = ∅ ∨ F.map emb = d.primeFactors := by
      rcases hd_mod4 with hm | hm
      · refine genus_lift_ramified_ideals' hd (imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq hm) quadAlg_norm_nonneg_ne3' (fun q ↦ ?_) (fun A hA α hα ↦ genus_kernel_norm_ne3' hd_gt1 hsq hA α hα)
        have hω2 : (ω : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * ω = -((d : ℕ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
        have hmem : q.1 ∈ if d % 4 = 1 then insert 2 d.primeFactors else d.primeFactors := q.2
        rcases hm with hd1_4 | hd2_4
        · simp only [hd1_4, ↓reduceIte, Finset.mem_insert] at hmem; rcases hmem with hq2 | hpf
          · exact ⟨Ideal.span {2, 1 + ω}, by rw [hq2]; exact ideal_sq_eq_span_two_mod4_eq1' hd1_4⟩
          · have hqd := Nat.dvd_of_mem_primeFactors hpf; exact ⟨_, ideal_sq_eq_span_of_mul_coprime (hcop_div q.1 (hS_prime q.1 q.2) hqd) (by rw [Nat.mul_div_cancel' hqd]; exact hω2)⟩
        · simp only [show ¬ d % 4 = 1 by omega, ↓reduceIte] at hmem; have hqd := Nat.dvd_of_mem_primeFactors hmem; exact ⟨_, ideal_sq_eq_span_of_mul_coprime (hcop_div q.1 (hS_prime q.1 q.2) hqd) (by rw [Nat.mul_div_cancel' hqd]; exact hω2)⟩
      · refine genus_lift_ramified_ideals' hd (imagQuad_ringOfIntegersEquiv_mod4_eq3 hd hsq hm)
          (fun z ↦ by have h4 := QuadraticAlgebra.four_mul_norm_eq z; rw [QuadraticAlgebra.discr_def, QuadraticAlgebra.trace_def] at h4; have : (1 : ℤ) ≤ (((d + 1) / 4 : ℕ) : ℤ) := by omega
                      nlinarith [sq_nonneg (2 * z.re + 1 * z.im), sq_nonneg z.im]) (fun q ↦ ?_) (fun A hA α hα ↦ genus_kernel_norm_eq3' hsq hm hA α hα)
        have hmem : q.1 ∈ d.primeFactors := by have h := q.2; simp only [S, imagQuadRamifiedPrimes, show ¬ d % 4 = 1 by omega, ↓reduceIte] at h; exact h
        have hη2 : (⟨-1, 2⟩ : QuadraticAlgebra ℤ (-(((d + 1) / 4 : ℕ) : ℤ)) 1) * ⟨-1, 2⟩ = -((d : ℕ) : _) := by
          ext; · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_natCast]; omega
          · simp [QuadraticAlgebra.im_mul]
        have hqd := Nat.dvd_of_mem_primeFactors hmem; exact ⟨_, ideal_sq_eq_span_of_mul_coprime (hcop_div q.1 (hS_prime q.1 q.2) hqd) (by rw [Nat.mul_div_cancel' hqd]; exact hη2)⟩
    have hI_ne0 : ∀ q : S, I q ≠ 0 := fun q h0 ↦ (pow_pos (hS_prime q.1 q.2).pos 2).ne (by have hN := congrArg Ideal.absNorm (hI_sq q); rwa [h0, zero_pow (by decide), Ideal.zero_eq_bot, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl, imagQuad_absNorm_span_natCast_local hd q.1] at hN)
    let I0 : ↥S → (Ideal (𝓞 (ImagQuadField d)))⁰ := fun q ↦ ⟨I q, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_ne0 q)⟩
    have hC_sq : ∀ q : S, (ClassGroup.mk0 (I0 q)) ^ 2 = 1 := fun q ↦ by rw [← map_pow, ClassGroup.mk0_eq_one_iff]; exact ⟨(q.1 : 𝓞 _), hI_sq q⟩
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ (show z.val = 0 ∨ z.val = 1 by have := z.val_lt; omega).imp (ZMod.val_eq_zero z).mp fun h ↦ by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_one]
    let φ : (↥S → Multiplicative (ZMod 2)) →* ClassGroup (𝓞 (ImagQuadField d)) :=
      { toFun := fun f ↦ ∏ q : S, (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q)).val, map_one' := by simp,
        map_mul' := fun f g ↦ by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun q _ ↦ ?_
          change (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q) + Multiplicative.toAdd (g q)).val = _
          rcases hz2 (Multiplicative.toAdd (f q)) with ha | ha <;> rcases hz2 (Multiplicative.toAdd (g q)) with hb | hb <;> rw [ha, hb]
          all_goals first | simp | (rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp only [ZMod.val_zero, pow_zero, ZMod.val_one, pow_one, ← sq, hC_sq q]) }
    have hrange_le : φ.range ≤ twoTorsionSubgroup (ClassGroup (𝓞 (ImagQuadField d))) := by
      rintro _ ⟨f, rfl⟩; change (∏ q : S, (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q)).val) ^ 2 = 1
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun q _ ↦ by rw [← pow_mul, mul_comm, pow_mul, hC_sq q, one_pow]
    let supp : (↥S → Multiplicative (ZMod 2)) → Finset ↥S := fun f ↦ Finset.univ.filter (fun q : S ↦ Multiplicative.toAdd (f q) = 1)
    have hker_supp : ∀ f ∈ φ.ker, (supp f).map emb = ∅ ∨ (supp f).map emb = d.primeFactors := fun f hf ↦ by
      have hφ_eq : φ f = ClassGroup.mk0 (∏ q ∈ supp f, I0 q) := by
        rw [map_prod]; change (∏ q : S, (ClassGroup.mk0 (I0 q)) ^ (Multiplicative.toAdd (f q)).val) = _
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : S ↦ Multiplicative.toAdd (f q) = 1), Finset.prod_eq_one (s := Finset.univ.filter (fun q : S ↦ ¬ Multiplicative.toAdd (f q) = 1)) (fun q hq ↦ by rw [(hz2 _).resolve_right (Finset.mem_filter.mp hq).2, ZMod.val_zero, pow_zero]), mul_one]
        exact Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2, ZMod.val_one, pow_one]
      have hp : Submodule.IsPrincipal (↑(∏ q ∈ supp f, I0 q) : Ideal (𝓞 (ImagQuadField d))) := (ClassGroup.mk0_eq_one_iff _).mp (hφ_eq.symm.trans (MonoidHom.mem_ker.mp hf))
      rw [show (↑(∏ q ∈ supp f, I0 q) : Ideal (𝓞 (ImagQuadField d))) = ∏ q ∈ supp f, I q from map_prod (Submonoid.subtype _) I0 (supp f)] at hp; exact hker_class (supp f) hp
    let ψ : φ.ker → Bool := fun x ↦ decide ((supp x.1).map emb = ∅)
    have hψ_inj : Function.Injective ψ := fun x y hxy ↦ by
      have hpf_ne : d.primeFactors ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Nat.nonempty_primeFactors.mpr hd_gt1)
      have hA_eq : (supp x.1).map emb = (supp y.1).map emb := by
        rcases hker_supp x.1 x.2 with hx | hx <;> rcases hker_supp y.1 y.2 with hy | hy
        all_goals first | exact hx.trans hy.symm | (simp only [ψ, hx, hy, decide_true, decide_eq_false hpf_ne] at hxy; exact Bool.noConfusion hxy)
      apply Subtype.ext; ext q; apply Multiplicative.toAdd.injective
      have hm : ∀ z : φ.ker, q.1 ∈ (supp z.1).map emb ↔ Multiplicative.toAdd (z.1 q) = 1 := fun z ↦ by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, supp, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun ⟨r, hr, heq⟩ ↦ by rcases Subtype.ext heq with rfl; exact hr, fun h ↦ ⟨q, h, rfl⟩⟩
      have hiff : Multiplicative.toAdd (x.1 q) = 1 ↔ Multiplicative.toAdd (y.1 q) = 1 := by rw [← hm x, ← hm y, hA_eq]
      rcases hz2 (Multiplicative.toAdd (x.1 q)) with hx0 | hx1 <;> rcases hz2 (Multiplicative.toAdd (y.1 q)) with hy0 | hy1
      all_goals first | rw [hx0, hy0] | rw [hx1, hy1] | exact absurd (hiff.mpr hy1) (by rw [hx0]; decide) | exact absurd (hiff.mp hx1) (by rw [hy0]; decide)
    have hker_le2 : Nat.card φ.ker ≤ 2 := by simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using Nat.card_le_card_of_injective ψ hψ_inj
    have hker_pos : 0 < Nat.card φ.ker := Nat.card_pos
    have hcard_eq : 2 ^ S.card = Nat.card φ.range * Nat.card φ.ker := by
      rw [← (show Nat.card (↥S → Multiplicative (ZMod 2)) = 2 ^ S.card by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_congr Multiplicative.toAdd, ZMod.card]), Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    refine dvd_trans ?_ (Subgroup.card_dvd_of_le hrange_le)
    rcases (show Nat.card φ.ker = 1 ∨ Nat.card φ.ker = 2 by omega) with h1 | h2
    · rw [h1, mul_one] at hcard_eq; rw [← hcard_eq]; exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _)
    · have hsplit : 2 ^ S.card = 2 ^ (S.card - 1) * 2 := by conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ]
      rw [h2, hsplit] at hcard_eq; exact ⟨1, by omega⟩

/-- **4-Rank Divisibility Amplification**: `2 ^ r ∣ |Cl(ℚ(√(-d)))[2] ∩ Cl^2| → 2 ^ (t - 1 + r) ∣ h(-d)`. -/
theorem imagQuad_four_rank_dvd_classNumber {d r : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    (hr : letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩;
      2 ^ r ∣ Nat.card (twoTorsionSquareSubgroup (ClassGroup (𝓞 (ImagQuadField d))))) :
    2 ^ ((imagQuadRamifiedPrimes d).card - 1 + r) ∣ imagQuadClassNumber d hd := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  rw [pow_add]; refine dvd_trans (mul_dvd_mul (imagQuad_genus_two_pow_dvd_twoTorsion hd hsq) hr) ?_
  unfold imagQuadClassNumber NumberField.classNumber; rw [← Nat.card_eq_fintype_card]; exact (card_fourTorsion_eq_twoTorsion_mul_sq_inter _).2

private lemma two_dvd_twoTorsionSquare_of_ambiguous_sq {G : Type*} [CommGroup G]
    (hamb : ∃ x : G, x ≠ 1 ∧ x ^ 2 = 1 ∧ ∃ c : G, c ^ 2 = x) : 2 ^ 1 ∣ Nat.card (twoTorsionSquareSubgroup G) := by
  obtain ⟨x, hx1, hx2, c, hc⟩ := hamb; let y : twoTorsionSquareSubgroup G := ⟨x, hx2, c, hc⟩
  have hy_ord : orderOf y = 2 := by
    have hdvd2 := orderOf_dvd_of_pow_eq_one (Subtype.ext hx2 : y ^ 2 = 1); have hpos : 0 < orderOf y := Nat.pos_of_dvd_of_pos hdvd2 (by decide)
    have hne1 : orderOf y ≠ 1 := fun h1 ↦ hx1 (congrArg Subtype.val (orderOf_eq_one_iff.mp h1)); have := Nat.le_of_dvd (by decide) hdvd2; omega
  rw [pow_one, ← hy_ord]; exact orderOf_dvd_natCard y

/-- **Single-Ambiguous-Square Amplification (`r₄ ≥ 1`)**: a nontrivial ambiguous square gives
`2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d hd`. -/
theorem imagQuad_two_pow_ramified_dvd_classNumber_of_ambiguous_sq {d : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    (hamb : letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩;
      ∃ x : ClassGroup (𝓞 (ImagQuadField d)), x ≠ 1 ∧ x ^ 2 = 1 ∧ ∃ c, c ^ 2 = x) :
    2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d hd := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  have hS_pos : 1 ≤ (imagQuadRamifiedPrimes d).card := by
    by_cases hd1 : d = 1
    · subst hd1; simp [imagQuadRamifiedPrimes]
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1; have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩
      exact Finset.card_pos.mpr ⟨p, by dsimp only [imagQuadRamifiedPrimes]; split_ifs; exacts [Finset.mem_insert_of_mem hpf, hpf]⟩
  have hamp := imagQuad_four_rank_dvd_classNumber hd hsq (two_dvd_twoTorsionSquare_of_ambiguous_sq hamb)
  rwa [show (imagQuadRamifiedPrimes d).card - 1 + 1 = (imagQuadRamifiedPrimes d).card by omega] at hamp

private lemma minkowski_fourth_pow_lt' {H d₀ C : ℕ} {c M : ℝ} (hd₀ : 0 < d₀) (hM1 : 1 < M) (hH : (H : ℝ) ≤ M * (1 + Real.log M))
    (hM_le : M ≤ (c / Real.pi) * Real.sqrt d₀) (hc_pos : 0 < c) (hconst : (16 : ℝ) * (c / 3.14) ^ 6 < (C : ℝ)) : H ^ 4 < C * d₀ ^ 3 := by
  have hM_pos : 0 < M := lt_trans zero_lt_one hM1
  have hlog : 1 + Real.log M < 2 * Real.sqrt M := by have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM_pos); rw [Real.log_sqrt (le_of_lt hM_pos)] at h1; linarith
  have hH4 : (H : ℝ) ^ 4 < 16 * M ^ 6 := by have h1 := pow_lt_pow_left₀ (show (H : ℝ) < 2 * M * Real.sqrt M by nlinarith) (Nat.cast_nonneg H) (by decide : 4 ≠ 0); rw [mul_pow, mul_pow, show (Real.sqrt M) ^ 4 = M ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (le_of_lt hM_pos)]] at h1; linarith
  have hM6 : M ^ 6 ≤ (c / Real.pi) ^ 6 * (d₀ : ℝ) ^ 3 := by have h1 := pow_le_pow_left₀ (le_of_lt hM_pos) hM_le 6; rwa [mul_pow, show (Real.sqrt d₀) ^ 6 = (d₀ : ℝ) ^ 3 by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d₀)]] at h1
  have hcpi6 : (c / Real.pi : ℝ) ^ 6 < (c / 3.14) ^ 6 := pow_lt_pow_left₀ (div_lt_div_of_pos_left hc_pos (by norm_num) Real.pi_gt_d2) (by positivity) (by decide)
  have hd3 : (0 : ℝ) < (d₀ : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hd₀) 3
  exact_mod_cast (calc ((H ^ 4 : ℕ) : ℝ) = (H : ℝ) ^ 4 := by push_cast; rfl
    _ < 16 * M ^ 6 := hH4
    _ ≤ (16 * (c / Real.pi) ^ 6) * (d₀ : ℝ) ^ 3 := by linarith
    _ < (16 * (c / 3.14) ^ 6) * (d₀ : ℝ) ^ 3 := mul_lt_mul_of_pos_right (by linarith) hd3
    _ < ((C * d₀ ^ 3 : ℕ) : ℝ) := by push_cast; exact mul_lt_mul_of_pos_right hconst hd3)

/-- **4-Rank-Amplified Class-Number & Minkowski Growth Theorem**: coupling `2 ^ r ∣ |S₂|` with
`Q ^ k = 1 + d * w ^ 2` gives `2 ^ (t - 1 + r) * k ∣ h(-d)` and `16 ^ (t - 1 + r) * k ^ 4 < 69 * d ^ 3`
(`< 2 * d ^ 3` if `d % 4 = 3`). -/
theorem imagQuad_four_rank_mul_k_dvd_classNumber {Q k d w r : ℕ}
    (hQ3 : 3 ≤ Q) (hQ_odd : Odd Q) (hk_odd : Odd k) (hk3 : 3 ≤ k) (hd : 0 < d) (hsq : Squarefree d)
    (hne35 : ¬ (Q = 3 ∧ k = 5)) (heq : Q ^ k = 1 + d * w ^ 2)
    (hr : letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩;
      2 ^ r ∣ Nat.card (twoTorsionSquareSubgroup (ClassGroup (𝓞 (ImagQuadField d))))) :
    let t := (imagQuadRamifiedPrimes d).card;
    2 ^ (t - 1 + r) * k ∣ imagQuadClassNumber d hd ∧ 16 ^ (t - 1 + r) * k ^ 4 < 69 * d ^ 3 ∧
    (d % 4 = 3 → 16 ^ (t - 1 + r) * k ^ 4 < 2 * d ^ 3) := by
  dsimp only; set t := (imagQuadRamifiedPrimes d).card
  have hk_dvd := (imagQuad_exact_order_and_k_dvd_classNumber_all_odd hQ3 hQ_odd hk_odd hk3 hd hne35 heq).2.1
  have hmul_dvd : 2 ^ (t - 1 + r) * k ∣ imagQuadClassNumber d hd := ((Nat.coprime_two_left.mpr hk_odd).pow_left (t - 1 + r)).mul_dvd_of_dvd_of_dvd (imagQuad_four_rank_dvd_classNumber hd hsq hr) hk_dvd
  have hH4 : (2 ^ (t - 1 + r) * k) ^ 4 = 16 ^ (t - 1 + r) * k ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm (t - 1 + r) 4, pow_mul]; norm_num
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  obtain ⟨_, _, _, heq3, hM_le4, hM_gt1⟩ := imagQuad_discr_and_minkowskiNormBound hd hsq; obtain ⟨_, _, _, hh_le_M⟩ := imagQuadClassNumber_le_minkowski_log hd hsq
  have hH_M : ((2 ^ (t - 1 + r) * k : ℕ) : ℝ) ≤ NumberField.minkowskiNormBound (ImagQuadField d) * (1 + Real.log (NumberField.minkowskiNormBound (ImagQuadField d))) :=
    (show ((2 ^ (t - 1 + r) * k : ℕ) : ℝ) ≤ (imagQuadClassNumber d hd : ℝ) by exact_mod_cast Nat.le_of_dvd (imagQuadClassNumber_pos hd) hmul_dvd).trans hh_le_M
  exact ⟨hmul_dvd, hH4 ▸ minkowski_fourth_pow_lt' hd hM_gt1 hH_M hM_le4 (by norm_num) (by norm_num),
    fun hd3 ↦ hH4 ▸ minkowski_fourth_pow_lt' hd hM_gt1 hH_M (le_of_eq (heq3 hd3).2) (by norm_num) (by norm_num)⟩

/-! ### Block 3 — Unconditional Ternary Norm-Equation Criteria -/

private lemma ideal_mul_sq_eq_span {R : Type*} [CommRing R] {I : Ideal R} {m c z : ℕ} {α α' g β : R}
    (hI : I = Ideal.span {(m : R), g}) (hα_mem : α ∈ I) (hprod : α * α' = (m : R) * (z : R) ^ 2)
    (hsum : α + α' = (c : R)) (hcop : Nat.Coprime c z) (hg : g * (z : R) ^ 2 = α * β) :
    I * (Ideal.span {(z : R), α}) ^ 2 = Ideal.span {α} := by
  set B : Ideal R := Ideal.span {(z : R), α}; set B' : Ideal R := Ideal.span {(z : R), α'}
  have hsup_sq : ∀ u v : R, (Ideal.span {u, v}) ^ 2 ≤ Ideal.span {u ^ 2} ⊔ Ideal.span {v} := fun u v ↦ by
    rw [Ideal.span_insert, sq, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← sq, Ideal.span_singleton_pow]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right)) (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))
  apply le_antisymm
  · refine ((Ideal.mul_mono le_rfl (hsup_sq _ _)).trans_eq (Ideal.mul_sup _ _ _)).trans (sup_le (by
      rw [hI, Ideal.span_mul_span, Ideal.span_le]; rintro w ⟨x, hx, y, hy, rfl⟩; rw [Set.mem_singleton_iff.mp hy]
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · exact Ideal.mem_span_singleton.mpr ⟨α', hprod.symm⟩
      · rw [Set.mem_singleton_iff.mp hx2]; exact Ideal.mem_span_singleton.mpr ⟨β, hg⟩) Ideal.mul_le_right)
  · have hcopB : IsCoprime B B' := by
      rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
      have hz_mem : (z : R) ∈ B ⊔ B' := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
      have hc_mem : (c : R) ∈ B ⊔ B' := hsum ▸ Submodule.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hb := Nat.gcd_eq_gcd_ab c z; rw [hcop.gcd_eq_one, Nat.cast_one] at hb
      rw [show (1 : R) = (c : R) * (Nat.gcdA c z : R) + (z : R) * (Nat.gcdB c z : R) by simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := R)) hb]
      exact Submodule.add_mem _ (Ideal.mul_mem_right _ _ hc_mem) (Ideal.mul_mem_right _ _ hz_mem)
    have hcop2 : B ^ 2 ⊔ B' ^ 2 = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (hcopB.pow (m := 2) (n := 2))
    have hα_le : Ideal.span {α} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hα_mem
    have hm_le : Ideal.span {(m : R)} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr (hI ▸ Ideal.subset_span (Set.mem_insert _ _))
    have hz2_le : Ideal.span {(z : R) ^ 2} ≤ B ^ 2 := by rw [Ideal.span_singleton_le_iff_mem, sq, sq]; have hzm : (z : R) ∈ B := Ideal.subset_span (Set.mem_insert _ _); exact Ideal.mul_mem_mul hzm hzm
    refine (show Ideal.span {α} = Ideal.span {α} * B ^ 2 ⊔ Ideal.span {α} * B' ^ 2 by rw [← Ideal.mul_sup, hcop2, Ideal.mul_top]).le.trans
      (sup_le (Ideal.mul_mono hα_le le_rfl) (((Ideal.mul_mono le_rfl (hsup_sq _ _)).trans_eq (Ideal.mul_sup _ _ _)).trans
        (sup_le (Ideal.mul_mono hα_le hz2_le) (by rw [Ideal.span_singleton_mul_span_singleton, hprod, ← Ideal.span_singleton_mul_span_singleton]; exact Ideal.mul_mono hm_le hz2_le))))

private lemma classGroup_ambiguous_sq_of_ideal_eq {d m z : ℕ} (hd : 0 < d) (hsq : Squarefree d) (hm : d % 4 = 1 ∨ d % 4 = 2)
    (hm_pos : 0 < m) (hz_pos : 0 < z) {I B : Ideal (QuadraticAlgebra ℤ (-(d : ℤ)) 0)} {α : QuadraticAlgebra ℤ (-(d : ℤ)) 0}
    (hI_sq : I ^ 2 = Ideal.span {(m : QuadraticAlgebra ℤ (-(d : ℤ)) 0)}) (hIB : I * B ^ 2 = Ideal.span {α})
    (hzB : (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ∈ B) (hnot_princ : ∀ γ : QuadraticAlgebra ℤ (-(d : ℤ)) 0, QuadraticAlgebra.norm γ ≠ (m : ℤ)) :
    (letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩;
      ∃ C : ClassGroup (𝓞 (ImagQuadField d)), C ≠ 1 ∧ C ^ 2 = 1 ∧ ∃ K, K ^ 2 = C) ∧
    2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d hd := by
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  let e := imagQuad_ringOfIntegersEquiv_mod4_ne3 hd hsq hm; set IO := I.map e.symm.toRingHom; set BO := B.map e.symm.toRingHom
  have hIO_sq : IO ^ 2 = Ideal.span {(m : 𝓞 (ImagQuadField d))} := by rw [← Ideal.map_pow, hI_sq, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_natCast]
  have hIO_ne0 : IO ≠ 0 := fun h0 ↦ (pow_pos hm_pos 2).ne (by have hN := congrArg Ideal.absNorm hIO_sq; rwa [h0, zero_pow (by decide), Ideal.zero_eq_bot, (Ideal.absNorm_eq_zero_iff (I := ⊥)).mpr rfl, imagQuad_absNorm_span_natCast_local hd m] at hN)
  have hBO_ne0 : BO ≠ 0 := fun h0 ↦ hz_pos.ne' ((Nat.cast_eq_zero (R := 𝓞 (ImagQuadField d))).mp (Ideal.mem_bot.mp (by
    have hz_mem : (z : 𝓞 (ImagQuadField d)) ∈ BO := by simpa only [map_natCast] using Ideal.mem_map_of_mem e.symm.toRingHom hzB
    rwa [← Ideal.zero_eq_bot, ← h0])))
  have hIO_norm : Ideal.absNorm IO = m := Nat.pow_left_injective (by decide : 2 ≠ 0) (by dsimp only; rw [← map_pow, hIO_sq, imagQuad_absNorm_span_natCast_local hd m])
  let I0 : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨IO, mem_nonZeroDivisors_iff_ne_zero.mpr hIO_ne0⟩; let B0 : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨BO, mem_nonZeroDivisors_iff_ne_zero.mpr hBO_ne0⟩
  have hC_ne1 : ClassGroup.mk0 I0 ≠ 1 := fun h1 ↦ by
    obtain ⟨γO, hγO⟩ := (ClassGroup.mk0_eq_one_iff _).mp h1
    have hN : (QuadraticAlgebra.norm (e γO)).natAbs = m := by
      have h1' : Ideal.absNorm (Ideal.span {γO}) = (QuadraticAlgebra.norm (e γO)).natAbs := by rw [Ideal.absNorm_span_singleton, (Algebra.norm_eq_of_algEquiv e.toIntAlgEquiv γO).symm]; exact congrArg Int.natAbs (Algebra.norm_quadraticAlgebra_apply (e γO))
      rw [← h1', ← (show IO = Ideal.span {γO} from hγO), hIO_norm]
    exact hnot_princ (e γO) (by rw [← Int.natAbs_of_nonneg (quadAlg_norm_nonneg_ne3' (e γO)), hN])
  have hC_sq : (ClassGroup.mk0 I0) ^ 2 = 1 := by rw [← map_pow, ClassGroup.mk0_eq_one_iff]; exact ⟨(m : 𝓞 _), hIO_sq⟩
  have hmul1 : ClassGroup.mk0 I0 * (ClassGroup.mk0 B0) ^ 2 = 1 := by
    rw [← map_pow, ← map_mul, ClassGroup.mk0_eq_one_iff]; refine ⟨e.symm α, ?_⟩; change IO * BO ^ 2 = Ideal.span {e.symm α}
    rw [← Ideal.map_pow, ← Ideal.map_mul, hIB, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  have hamb : ∃ C : ClassGroup (𝓞 (ImagQuadField d)), C ≠ 1 ∧ C ^ 2 = 1 ∧ ∃ K, K ^ 2 = C :=
    ⟨ClassGroup.mk0 I0, hC_ne1, hC_sq, (ClassGroup.mk0 B0)⁻¹, by rw [inv_pow]; exact inv_eq_of_mul_eq_one_left (mul_comm (ClassGroup.mk0 I0) _ ▸ hmul1)⟩
  exact ⟨hamb, imagQuad_two_pow_ramified_dvd_classNumber_of_ambiguous_sq hd hsq hamb⟩

/-- **Ternary Norm-Equation Criterion (Case A)**: `a * b = d` (`1 < a < d`, `d` squarefree,
`d % 4 ∈ {1, 2}`), `a * x ^ 2 + b * y ^ 2 = z ^ 2`, `Nat.Coprime (a * x) (b * y)`, `Odd z`
gives a nontrivial ambiguous square `[I_a] = ([B]⁻¹) ^ 2` and `2 ^ t ∣ h(-d)`. -/
theorem ambiguous_class_is_square_of_ternary_norm_eq {d a b x y z : ℕ}
    (hd1 : 1 < d) (hsq : Squarefree d) (hm : d % 4 = 1 ∨ d % 4 = 2) (hab : a * b = d) (ha1 : 1 < a) (had : a < d)
    (hcop : Nat.Coprime (a * x) (b * y)) (hz : Odd z) (heq : a * x ^ 2 + b * y ^ 2 = z ^ 2) :
    (letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast (by omega : 0 < d)⟩;
      ∃ C : ClassGroup (𝓞 (ImagQuadField d)), C ≠ 1 ∧ C ^ 2 = 1 ∧ ∃ B, B ^ 2 = C) ∧
    2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d (by omega) := by
  set I : Ideal (QuadraticAlgebra ℤ (-(d : ℤ)) 0) := Ideal.span {(a : QuadraticAlgebra ℤ (-(d : ℤ)) 0), ω}
  set α : QuadraticAlgebra ℤ (-(d : ℤ)) 0 := ⟨(a * x : ℤ), (y : ℤ)⟩; set α' : QuadraticAlgebra ℤ (-(d : ℤ)) 0 := ⟨(a * x : ℤ), -(y : ℤ)⟩
  have hcop_ax_z : Nat.Coprime (a * x) z := Nat.coprime_of_dvd fun p hp hpax hpz ↦ by
    have h1 : p ∣ a * x ^ 2 := dvd_trans hpax ⟨x, by ring⟩; have h2 : p ∣ z ^ 2 := dvd_trans hpz ⟨z, by ring⟩
    have hpdvd : p ∣ b * y ^ 2 := (Nat.dvd_add_iff_right h1).mpr (heq.symm ▸ h2)
    have hpby : p ∣ b * y := (hp.dvd_mul.mp hpdvd).elim (fun h ↦ dvd_mul_of_dvd_left h y) (fun h ↦ dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) b)
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpax hpby)
  have hI_sq : I ^ 2 = Ideal.span {(a : QuadraticAlgebra ℤ (-(d : ℤ)) 0)} := ideal_sq_eq_span_of_mul_coprime (Nat.squarefree_mul_iff.mp (hab.symm ▸ hsq)).1 (by rw [hab]; ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul])
  have hα_mem : α ∈ I := by
    have hα_eq : α = (a : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (x : QuadraticAlgebra ℤ (-(d : ℤ)) 0) + (y : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * ω := by ext <;> simp [α, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [hα_eq]; exact Submodule.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))) (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hZ : (a : ℤ) * (x : ℤ) ^ 2 + (b : ℤ) * (y : ℤ) ^ 2 = (z : ℤ) ^ 2 := by exact_mod_cast heq
  have habZ : (a : ℤ) * (b : ℤ) = (d : ℤ) := by exact_mod_cast hab
  have hprod : α * α' = (a : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ^ 2 := by ext <;> simp [α, α', sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> [nlinarith; ring]
  have hg : (ω : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ^ 2 = α * ⟨(b * y : ℤ), (x : ℤ)⟩ := by
    rw [show (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ^ 2 = (((z : ℤ) ^ 2 : ℤ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) by push_cast; rfl]
    ext; · simp only [α, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]; rw [← habZ]; ring
    · simp only [α, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]; linarith
  have hIB := ideal_mul_sq_eq_span (m := a) (c := 2 * (a * x)) (z := z) rfl hα_mem hprod (by ext <;> simp [α, α']; ring) ((Nat.coprime_two_left.mpr hz).mul_left hcop_ax_z) hg
  have hz_pos : 0 < z := by rcases hz with ⟨u, rfl⟩; omega
  exact classGroup_ambiguous_sq_of_ideal_eq (by omega) hsq hm (by omega) hz_pos hI_sq hIB (Ideal.subset_span (Set.mem_insert _ _)) fun γ hγ ↦ by
    rw [QuadraticAlgebra.norm_def] at hγ
    have hnat : γ.re.natAbs ^ 2 + d * γ.im.natAbs ^ 2 = a := Int.natCast_inj.mp (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]; linarith)
    have him0 : γ.im.natAbs = 0 := by by_contra h0; have := Nat.one_le_pow 2 _ (Nat.pos_of_ne_zero h0); nlinarith
    rw [him0, zero_pow (by decide), mul_zero, add_zero] at hnat
    have hu := Nat.isUnit_iff.mp ((hsq.squarefree_of_dvd ⟨b, hab.symm⟩) γ.re.natAbs (by rw [← sq, hnat])); rw [hu, one_pow] at hnat; omega

/-- **Ternary Norm-Equation Criterion (Case B, `d % 4 = 1`)**: `x ^ 2 + d * y ^ 2 = 2 * z ^ 2`
with `Odd x, Odd y, Odd z`, `Nat.Coprime x (d * y)` gives a nontrivial ambiguous square
`[I_2] = ([B]⁻¹) ^ 2` and `2 ^ t ∣ h(-d)`. -/
theorem ambiguous_class_is_square_of_two_mul_sq_norm_eq {d x y z : ℕ}
    (hd1 : 1 < d) (hsq : Squarefree d) (hd4 : d % 4 = 1) (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (hcop : Nat.Coprime x (d * y)) (heq : x ^ 2 + d * y ^ 2 = 2 * z ^ 2) :
    (letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast (by omega : 0 < d)⟩;
      ∃ C : ClassGroup (𝓞 (ImagQuadField d)), C ≠ 1 ∧ C ^ 2 = 1 ∧ ∃ B, B ^ 2 = C) ∧
    2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d (by omega) := by
  set I : Ideal (QuadraticAlgebra ℤ (-(d : ℤ)) 0) := Ideal.span {(2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0), 1 + ω}
  set α : QuadraticAlgebra ℤ (-(d : ℤ)) 0 := ⟨(x : ℤ), (y : ℤ)⟩; set α' : QuadraticAlgebra ℤ (-(d : ℤ)) 0 := ⟨(x : ℤ), -(y : ℤ)⟩
  have hcop_x_z : Nat.Coprime x z := Nat.coprime_of_dvd fun p hp hpx hpz ↦ by
    have h1 : p ∣ x ^ 2 := dvd_trans hpx ⟨x, by ring⟩; have h2 : p ∣ 2 * z ^ 2 := dvd_trans hpz ⟨2 * z, by ring⟩
    have hpdvd : p ∣ d * y ^ 2 := (Nat.dvd_add_iff_right h1).mpr (heq.symm ▸ h2)
    have hpdy : p ∣ d * y := (hp.dvd_mul.mp hpdvd).elim (fun h ↦ dvd_mul_of_dvd_left h y) (fun h ↦ dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) d)
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx hpdy)
  have hI_sq : I ^ 2 = Ideal.span {((2 : ℕ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0)} := by simpa only [Nat.cast_ofNat] using ideal_sq_eq_span_two_mod4_eq1' hd4
  rcases hx with ⟨u, hu⟩; rcases hy with ⟨v, hv⟩
  have hα_mem : α ∈ I := by
    have hα_eq : α = (2 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (((u : ℤ) - (v : ℤ) : ℤ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) + (y : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (1 + ω) := by ext <;> simp [α, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hu, hv]; ring
    rw [hα_eq]; exact Submodule.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))) (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hZ : (x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2 = 2 * (z : ℤ) ^ 2 := by exact_mod_cast heq
  have hprod : α * α' = ((2 : ℕ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) * (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ^ 2 := by ext <;> simp [α, α', sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> [linarith; ring]
  set q1 : ℤ := (u : ℤ) + (d : ℤ) * (v : ℤ) + ((d + 1) / 2 : ℕ); set q2 : ℤ := (u : ℤ) - (v : ℤ)
  have hxZ : (x : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
  have hyZ : (y : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
  have h2q1 : 2 * q1 = (x : ℤ) + (d : ℤ) * (y : ℤ) := by
    have hd_e : (2 : ℤ) * (((d + 1) / 2 : ℕ) : ℤ) = (d : ℤ) + 1 := by exact_mod_cast (show 2 * ((d + 1) / 2) = d + 1 by omega)
    dsimp only [q1]; rw [hxZ, hyZ]; linarith
  have h2q2 : 2 * q2 = (x : ℤ) - (y : ℤ) := by dsimp only [q2]; linarith
  have hg : ((1 : QuadraticAlgebra ℤ (-(d : ℤ)) 0) + ω) * (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ^ 2 = α * ⟨q1, q2⟩ := by
    rw [show (z : QuadraticAlgebra ℤ (-(d : ℤ)) 0) ^ 2 = (((z : ℤ) ^ 2 : ℤ) : QuadraticAlgebra ℤ (-(d : ℤ)) 0) by push_cast; rfl]
    ext
    · simp only [α, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]
      linarith [show 2 * ((x : ℤ) * q1 - (d : ℤ) * (y : ℤ) * q2) = (x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2 by linear_combination (x : ℤ) * h2q1 - (d : ℤ) * (y : ℤ) * h2q2]
    · simp only [α, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]
      linarith [show 2 * ((x : ℤ) * q2 + (y : ℤ) * q1) = (x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2 by linear_combination (x : ℤ) * h2q2 + (y : ℤ) * h2q1]
  have hIB := ideal_mul_sq_eq_span (m := 2) (c := 2 * x) (z := z) (by simp only [I, Nat.cast_ofNat]) hα_mem hprod (by ext <;> simp [α, α']; ring) ((Nat.coprime_two_left.mpr hz).mul_left hcop_x_z) hg
  have hz_pos : 0 < z := by rcases hz with ⟨t, rfl⟩; omega
  exact classGroup_ambiguous_sq_of_ideal_eq (by omega) hsq (Or.inl hd4) (by decide) hz_pos hI_sq hIB (Ideal.subset_span (Set.mem_insert _ _)) fun γ hγ ↦ by
    rw [QuadraticAlgebra.norm_def] at hγ
    have hnat : γ.re.natAbs ^ 2 + d * γ.im.natAbs ^ 2 = 2 := Int.natCast_inj.mp (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]; linarith)
    have hd5 : 5 ≤ d := by omega
    have him0 : γ.im.natAbs = 0 := by by_contra h0; have := Nat.one_le_pow 2 _ (Nat.pos_of_ne_zero h0); nlinarith
    rw [him0, zero_pow (by decide), mul_zero, add_zero] at hnat
    rcases (show γ.re.natAbs ≤ 1 ∨ 2 ≤ γ.re.natAbs by omega) with h | h <;> have := Nat.pow_le_pow_left h 2 <;> omega

/-- **Coupled Ternary-Norm & OPN Class-Number Amplification**: Case A + `Q ^ k = 1 + d * w ^ 2`
yields `2 ^ t * k ∣ h(-d)` and `16 ^ t * k ^ 4 < 69 * d ^ 3`. -/
theorem imagQuad_two_pow_ramified_mul_k_dvd_of_ternary_norm_eq {Q k d w a b x y z : ℕ}
    (hQ3 : 3 ≤ Q) (hQ_odd : Odd Q) (hk_odd : Odd k) (hk3 : 3 ≤ k) (hd1 : 1 < d) (hsq : Squarefree d)
    (hm : d % 4 = 1 ∨ d % 4 = 2) (hne35 : ¬ (Q = 3 ∧ k = 5)) (heq : Q ^ k = 1 + d * w ^ 2)
    (hab : a * b = d) (ha1 : 1 < a) (had : a < d) (hcop : Nat.Coprime (a * x) (b * y)) (hz : Odd z)
    (htern : a * x ^ 2 + b * y ^ 2 = z ^ 2) :
    let t := (imagQuadRamifiedPrimes d).card;
    2 ^ t * k ∣ imagQuadClassNumber d (by omega) ∧ 16 ^ t * k ^ 4 < 69 * d ^ 3 := by
  dsimp only; set t := (imagQuadRamifiedPrimes d).card; have hd : 0 < d := by omega
  let : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
  have hamb := (ambiguous_class_is_square_of_ternary_norm_eq hd1 hsq hm hab ha1 had hcop hz htern).1
  have ht1 : 1 ≤ t := by obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1); have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩; exact Finset.card_pos.mpr ⟨p, by dsimp only [t, imagQuadRamifiedPrimes]; split_ifs; exacts [Finset.mem_insert_of_mem hpf, hpf]⟩
  obtain ⟨hdvd, hlt, _⟩ := imagQuad_four_rank_mul_k_dvd_classNumber hQ3 hQ_odd hk_odd hk3 hd hsq hne35 heq (two_dvd_twoTorsionSquare_of_ambiguous_sq hamb)
  rw [show t - 1 + 1 = t by omega] at hdvd hlt; exact ⟨hdvd, hlt⟩

/-! ### Block 4 — GRH Littlewood Class-Number Coupling -/

private lemma odd_m_of_params' {n : ℕ} (P : OddPerfectParams n) : Odd P.m := by
  have hsum_mod : ∀ (r k N : ℕ), r % k = 1 → (∑ i ∈ Finset.range N, r ^ i) % k = N % k := fun r k N hr ↦ by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow, ← Nat.add_mod]
  have hσ_sq_odd : ∀ m : ℕ, 0 < m → Odd (σ 1 (m ^ 2)) := fun m ↦ Nat.recOnPosPrimePosCoprime (motive := fun m ↦ 0 < m → Odd (σ 1 (m ^ 2)))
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

/-- **GRH Littlewood Class-Number Coupling (General Form)**: linear and squared
`√d · log(log(4d+16))` upper bounds on `2 ^ (t - 1 + r) * k`. -/
theorem imagQuad_grh_littlewood_four_rank_mul_k_bound
    (hGRH : Assumptions.ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Q k d w r : ℕ}, 3 ≤ Q → Odd Q → Odd k → 3 ≤ k → ¬ (Q = 3 ∧ k = 5) → (hd3 : 3 ≤ d) → Squarefree d → Q ^ k = 1 + d * w ^ 2 →
        (letI : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast (by omega : 0 < d)⟩;
          2 ^ r ∣ Nat.card (twoTorsionSquareSubgroup (ClassGroup (𝓞 (ImagQuadField d))))) →
        let t := (imagQuadRamifiedPrimes d).card;
        ((2 ^ (t - 1 + r) * k : ℕ) : ℝ) ≤ C * Real.sqrt (d : ℝ) * Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)) ∧
        ((2 ^ (t - 1 + r) * k : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (d : ℝ) * (Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ))) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := hGRH; refine ⟨C, hC_pos, fun {Q k d w r} hQ3 hQ_odd hk_odd hk3 hne35 hd3 hsq heq hr ↦ ?_⟩
  have hd : 0 < d := by omega
  have hdvd := (imagQuad_four_rank_mul_k_dvd_classNumber hQ3 hQ_odd hk_odd hk3 hd hsq hne35 heq hr).1
  have hlin : ((2 ^ ((imagQuadRamifiedPrimes d).card - 1 + r) * k : ℕ) : ℝ) ≤ C * Real.sqrt (d : ℝ) * Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)) :=
    (show ((2 ^ ((imagQuadRamifiedPrimes d).card - 1 + r) * k : ℕ) : ℝ) ≤ (imagQuadClassNumber d hd : ℝ) by exact_mod_cast Nat.le_of_dvd (imagQuadClassNumber_pos hd) hdvd).trans (hC d hd hd3 hsq)
  have hsq_le := pow_le_pow_left₀ (Nat.cast_nonneg _) hlin 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq_le; exact ⟨hlin, hsq_le⟩

/-- **OPN GRH Littlewood Class-Group Bounds**: specializes GRH Littlewood + 4-rank amplification
to BOTH OPN Lock B (`5 ≤ P.α`, `k = (P.α + 1) / 2`, squarefree `d_A`) AND all non-Euler OPN
primes (`q ∈ P.m.primeFactors`, `k = 2 * P.m.factorization q + 1`, squarefree `d_q`, `¬(q=3 ∧ e=2)`). -/
theorem opn_grh_littlewood_class_group_bounds
    (hGRH : Assumptions.ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {n d_A w r : ℕ} (P : OddPerfectParams n), 5 ≤ P.α → (hd_A : 0 < d_A) → Squarefree d_A → P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2 →
        (letI : Fact (¬ IsSquare (-(d_A : ℚ))) := ⟨not_isSquare_neg_natCast hd_A⟩;
          2 ^ r ∣ Nat.card (twoTorsionSquareSubgroup (ClassGroup (𝓞 (ImagQuadField d_A))))) →
        let k := (P.α + 1) / 2; let t := (imagQuadRamifiedPrimes d_A).card;
        ((2 ^ (t - 1 + r) * k : ℕ) : ℝ) ≤ C * Real.sqrt (d_A : ℝ) * Real.log (Real.log ((4 * d_A + 16 : ℕ) : ℝ)) ∧
        ((2 ^ (t - 1 + r) * k : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (d_A : ℝ) * (Real.log (Real.log ((4 * d_A + 16 : ℕ) : ℝ))) ^ 2) ∧
      (∀ {n q d_q w r : ℕ} (P : OddPerfectParams n), q ∈ P.m.primeFactors → (hd_q : 0 < d_q) → Squarefree d_q →
        ¬ (q = 3 ∧ P.m.factorization q = 2) → q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w ^ 2 →
        (letI : Fact (¬ IsSquare (-(d_q : ℚ))) := ⟨not_isSquare_neg_natCast hd_q⟩;
          2 ^ r ∣ Nat.card (twoTorsionSquareSubgroup (ClassGroup (𝓞 (ImagQuadField d_q))))) →
        let k := 2 * P.m.factorization q + 1; let t := (imagQuadRamifiedPrimes d_q).card;
        ((2 ^ (t - 1 + r) * k : ℕ) : ℝ) ≤ C * Real.sqrt (d_q : ℝ) * Real.log (Real.log ((4 * d_q + 16 : ℕ) : ℝ)) ∧
        ((2 ^ (t - 1 + r) * k : ℕ) : ℝ) ^ 2 ≤ C ^ 2 * (d_q : ℝ) * (Real.log (Real.log ((4 * d_q + 16 : ℕ) : ℝ))) ^ 2) := by
  obtain ⟨C, hC_pos, hB⟩ := imagQuad_grh_littlewood_four_rank_mul_k_bound hGRH
  refine ⟨C, hC_pos, fun {n d_A w r} P hα5 hd_A hsq heq hr ↦ ?_, fun {n q d_q w r} P hq_mem hd_q hsq hne32 heq hr ↦ ?_⟩
  · have hp2 := P.hp_prime.two_le; have hp4 := P.hp4; have hα4 := P.hα4; have hd23 := opn_alpha_ge_five_dA_ge_23_unconditional P hα5 hd_A heq
    have heq' : P.p ^ ((P.α + 1) / 2) = 1 + d_A * w ^ 2 := by have := Nat.one_le_pow ((P.α + 1) / 2) P.p (by omega); omega
    exact hB (by omega) (Nat.odd_iff.mpr (by omega)) ⟨(P.α - 1) / 4, by omega⟩ (by omega) (by omega) (by omega) hsq heq' hr
  · have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
    have hq_odd : Odd q := (Nat.even_or_odd q).resolve_left fun h ↦ by rcases Nat.dvd_of_mem_primeFactors hq_mem with ⟨t, ht⟩; exact (Nat.not_even_iff_odd.mpr (odd_m_of_params' P)) (ht ▸ h.mul_right t)
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨u, rfl⟩; omega
    have he_pos : 0 < P.m.factorization q := hq_pr.factorization_pos_of_dvd (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne' (Nat.dvd_of_mem_primeFactors hq_mem)
    have hd23 := (opn_non_euler_all_dvd_classNumber_and_bounds P hq_mem hd_q hne32 heq).2.1
    have heq' : q ^ (2 * P.m.factorization q + 1) = 1 + d_q * w ^ 2 := by have := Nat.one_le_pow (2 * P.m.factorization q + 1) q (by omega); omega
    exact hB hq3 hq_odd ⟨P.m.factorization q, rfl⟩ (by omega) (fun ⟨h1, h2⟩ ↦ hne32 ⟨h1, by omega⟩) (by omega) hsq heq' hr

/-! ### Block 5 — Anti-Spoof & Concrete Witness Certificate -/

/-- **Concrete 4-Rank Witness & Descartes Anti-Spoof Certificate**: `8 ∣ h(-145)` (`5*2^2+29*1^2=7^2`),
`4 ∣ h(-17)` (`1^2+17*1^2=2*3^2`), `4 ∣ h(-89)` (`3^2+89*1^2=2*7^2`), and Descartes `d₁₃ = 61`
(`redeiFourRank 61 = 0`, `¬ Nat.Prime 22021`). -/
theorem descartes_and_redei_four_rank_filter :
    5 * 2 ^ 2 + 29 * 1 ^ 2 = 7 ^ 2 ∧ 8 ∣ imagQuadClassNumber 145 (by decide) ∧
    1 ^ 2 + 17 * 1 ^ 2 = 2 * 3 ^ 2 ∧ 4 ∣ imagQuadClassNumber 17 (by decide) ∧
    3 ^ 2 + 89 * 1 ^ 2 = 2 * 7 ^ 2 ∧ 4 ∣ imagQuadClassNumber 89 (by decide) ∧
    13 ^ 3 - 1 = 61 * 6 ^ 2 ∧ redeiFourRank 61 = 0 ∧ ¬ Nat.Prime 22021 := by
  have hsq145 : Squarefree 145 := Nat.squarefree_mul_iff.mpr ⟨by decide, (by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 29).squarefree⟩
  have hc145 : (imagQuadRamifiedPrimes 145).card = 3 := by simp only [imagQuadRamifiedPrimes, ↓reduceIte]; rw [show (145 : ℕ) = 5 * 29 by decide, primeFactors_mul_primes (by decide) (by decide)]; decide
  have hc17 : (imagQuadRamifiedPrimes 17).card = 2 := by simp only [imagQuadRamifiedPrimes, ↓reduceIte, (by decide : Nat.Prime 17).primeFactors]; decide
  have hc89 : (imagQuadRamifiedPrimes 89).card = 2 := by simp only [imagQuadRamifiedPrimes, ↓reduceIte, (by decide : Nat.Prime 89).primeFactors]; decide
  have h8 : 8 ∣ imagQuadClassNumber 145 (by decide) := by have h := (ambiguous_class_is_square_of_ternary_norm_eq (d := 145) (a := 5) (b := 29) (x := 2) (y := 1) (z := 7) (by decide) hsq145 (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) ⟨3, rfl⟩ (by decide)).2; rwa [hc145] at h
  have h4_17 : 4 ∣ imagQuadClassNumber 17 (by decide) := by have h := (ambiguous_class_is_square_of_two_mul_sq_norm_eq (d := 17) (x := 1) (y := 1) (z := 3) (by decide) (by decide : Nat.Prime 17).squarefree rfl ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ (by decide) (by decide)).2; rwa [hc17] at h
  have h4_89 : 4 ∣ imagQuadClassNumber 89 (by decide) := by have h := (ambiguous_class_is_square_of_two_mul_sq_norm_eq (d := 89) (x := 3) (y := 1) (z := 7) (by decide) (by decide : Nat.Prime 89).squarefree rfl ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨3, rfl⟩ (by decide) (by decide)).2; rwa [hc89] at h
  have h22021 : ¬ Nat.Prime 22021 := fun h ↦ by rcases h.eq_one_or_self_of_dvd 61 ⟨361, by decide⟩ with h1 | h1 <;> omega
  exact ⟨by decide, h8, by decide, h4_17, by decide, h4_89, by decide, redeiFourRank_61_eq_zero, h22021⟩

end Strategy.Proofs
