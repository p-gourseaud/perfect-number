module

public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Factorization.Basic
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LockBProductMiracleAndVoletA
public import Strategy.Proofs.LockBRecordTelescopingAndStaircaseKill
public import Strategy.Proofs.LockBTelescopingAndCofactorGraph
public import Strategy.Proofs.RadicalAndSpoof

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.JointRadicalCriticalTwoThirdsWall

/-!
# Zero-`Poly` Lock B via Schwartz–Zippel on `JointRadicalBoundStmt`

Pure Mathlib `v4.37.0` formalization (`0 sorry`, `0 axiom`, `0 native_decide`, `0 instance`
[`IMP-06`], strictly anti-`IMP-12`) eliminating EVERY `Poly = 0` exceptional-hypersurface
hypothesis from the Lock B `JointRadicalBoundStmt` bounds via specialization + Schwartz–Zippel:

1. **Block 1** (`mvPolynomial_eval_first_inv_ne_zero_of_gt`, pure algebra):
   for any nonzero `P : MvPolynomial (Fin (k + 1)) ℚ`, there exists `X₀ : ℕ` such that for all
   `X₀ < N`, `mvPolyEvalFirst ((N : ℚ)⁻¹) P ≠ 0` with `totalDegree ≤ P.totalDegree`.
2. **Block 2** (`lockB_euler_all_but_D_primes_zero_poly_jrb`, fixed `k = 2` `JRB` ONLY):
   for every `δ > 0`, all but at most `D` Euler preimage primes `q ∈ eulerPreimages P` satisfy
   `q^(2e) < p^(δ * α + K₀)` and `v_p(σ(q^(2e))) < δ * α + K₀ + 1` (ZERO `Poly`!).
3. **Block 3** (`lockB_kstar_radical_compression_pure_nat`, 100% pure `ℕ`):
   for `w ∈ S₁` and injective `r : Fin k → ℕ` in `lockBInNeighbors P {w}`,
   `2 ^ k * rad(∏ a_j b_j c_j) * p ^ (v_w + ∑ v_{r_i} - 1) < w ^ 4 * ∏ r_i ^ 3`.
4. **Block 4** (`lockB_kstar_zero_poly_jrb_and_high_indeg_collapse`, ZERO `Poly`!):
   - **(a)** `k`-star zero-`Poly` JRB on `T ⊆ lockBInNeighbors P {w}` (`D_k + k ≤ |T|`);
   - **(b)** global `k`-star collapse `2 * V(H_k) + (2 * k - 3) * |H_k| < 3 * α` (`η = 1 / 18`);
   - **(c)** 0-`Poly` bounded-valuation high-in-degree annihilation `V(H_D) < ε * α`;
   - **(d)** 0-`Poly` direct `→ False` kill for bounded-valuation × high-min-in-degree Lock B
     OPNs (general Lock B, `ResLockBNot3`, and `ResLockBAlphaGe17`).
5. **Block 5** (`lockB_k2_bad_edges_bounded_deg_zero_poly`, ZERO `Poly`!):
   bad `k = 2` cofactor edges have BOTH max in-degree `≤ D₂` AND max out-degree `≤ D₂`.
6. **Block 6** (`descartes_and_p1801_schwartz_zippel_lockB_filter`):
   anti-spoof (`descartesSpoof`, `p = 1801`) + concrete `k`-star & specialization witnesses.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Transparent Specialization Definition (`@[expose]`) & Private Helpers (`_lbzpsz`) -/

/-- Specialize the `0`-th variable of `P : MvPolynomial (Fin (k + 1)) ℚ` to `r : ℚ`. -/
@[expose] noncomputable def mvPolyEvalFirst {k : ℕ} (r : ℚ)
    (P : MvPolynomial (Fin (k + 1)) ℚ) : MvPolynomial (Fin k) ℚ :=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.C r) MvPolynomial.X) P

/-- Evaluating `mvPolyEvalFirst r P` at `y : Fin k → ℚ` equals evaluating `P` at `Fin.cons r y`. -/
theorem mvPolyEvalFirst_aeval {k : ℕ} (r : ℚ) (P : MvPolynomial (Fin (k + 1)) ℚ)
    (y : Fin k → ℚ) :
    MvPolynomial.aeval y (mvPolyEvalFirst r P) = MvPolynomial.aeval (Fin.cons r y) P := by
  change ((MvPolynomial.aeval y).comp
      (MvPolynomial.aeval (Fin.cons (MvPolynomial.C r) MvPolynomial.X))) P =
    MvPolynomial.aeval (Fin.cons r y) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Fin.cons_zero, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
  · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Fin.cons_succ]

private theorem mvPolyEvalFirst_eq_finSuccEquiv_lbzpsz {k : ℕ} (r : ℚ)
    (P : MvPolynomial (Fin (k + 1)) ℚ) :
    mvPolyEvalFirst r P =
      Polynomial.eval (MvPolynomial.C r) (MvPolynomial.finSuccEquiv ℚ k P) := by
  let Φ : MvPolynomial (Fin (k + 1)) ℚ →+* MvPolynomial (Fin k) ℚ :=
    (Polynomial.evalRingHom (MvPolynomial.C r)).comp (MvPolynomial.finSuccEquiv ℚ k).toRingHom
  change (MvPolynomial.aeval (Fin.cons (MvPolynomial.C r) MvPolynomial.X)).toRingHom P = Φ P
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.aeval (Fin.cons (MvPolynomial.C r) MvPolynomial.X) (MvPolynomial.C a) =
      Polynomial.eval (MvPolynomial.C r) (MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.C a))
    rw [MvPolynomial.aeval_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, Polynomial.eval_C]
    rfl
  · intro i
    change MvPolynomial.aeval (Fin.cons (MvPolynomial.C r) MvPolynomial.X) (MvPolynomial.X i) =
      Polynomial.eval (MvPolynomial.C r) (MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero, MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval_X]
    · rw [Fin.cons_succ, MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C]

private theorem totalDegree_sum_le_lbzpsz {ι τ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial τ ℚ) (D : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, MvPolynomial.totalDegree_zero, Nat.zero_le]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem card_le_totalDegree_of_aeval_zero_lbzpsz {P : MvPolynomial (Fin 1) ℚ} (hP : P ≠ 0)
    {S : Finset ℕ} {φ : ℕ → ℚ} (hφ : Set.InjOn φ (S : Set ℕ))
    (hzero : ∀ q ∈ S, MvPolynomial.aeval (fun _ : Fin 1 ↦ φ q) P = 0) :
    S.card ≤ P.totalDegree := by
  classical
  by_contra hgt
  push Not at hgt
  have hcard : P.totalDegree + 1 ≤ (S.image φ).card := by
    rw [Finset.card_image_of_injOn hφ]; omega
  obtain ⟨x, _, hx_mem, hx_ne0⟩ := exists_inj_mvPolynomial_aeval_ne_zero 1 P hP (S.image φ) hcard
  obtain ⟨q, hqS, hqφ⟩ := Finset.mem_image.mp (hx_mem 0)
  have hx_eq : x = (fun _ : Fin 1 ↦ φ q) := by
    funext i; fin_cases i; exact hqφ.symm
  exact hx_ne0 (hx_eq ▸ hzero q hqS)

private theorem p_ge_five_lbzpsz {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have := P.hp_prime.two_le; have := P.hp4; omega

private theorem sigma_sq_eq_phi3_lbzpsz {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sqfreeS_mem_props_lbzpsz {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimagesSqfreeS P) :
    q.Prime ∧ Odd q ∧ 3 ≤ q ∧ P.m.factorization q = 1 ∧
    P.p ∣ q ^ 2 + q + 1 ∧ 1 ≤ (q ^ 2 + q + 1).factorization P.p := by
  have hqS := Finset.mem_filter.mp hq
  have hqE := Finset.mem_filter.mp hqS.1
  have hqp := Nat.prime_of_mem_primeFactors hqE.1
  have hqn : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqE.1) (by decide : 2 ≠ 0)) _
  have hqo : Odd q := hqp.odd_of_ne_two fun h2 ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hqn))
  have hq3 : 3 ≤ q := by obtain ⟨t, ht⟩ := hqo; have := hqp.two_le; omega
  have hdvd : P.p ∣ q ^ 2 + q + 1 := by
    have h := hqE.2
    rwa [hqS.2.2, mul_one, sigma_sq_eq_phi3_lbzpsz hqp] at h
  have hv1 : 1 ≤ (q ^ 2 + q + 1).factorization P.p :=
    (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hdvd
  exact ⟨hqp, hqo, hq3, hqS.2.2, hdvd, hv1⟩

private theorem sqfreeS_val_sum_eq_lbzpsz {n : ℕ} (P : OddPerfectParams n)
    (T : Finset ℕ) (hT : T ⊆ eulerPreimagesSqfreeS P) :
    eulerPreimagesValSum P T = ∑ q ∈ T, (q ^ 2 + q + 1).factorization P.p ∧
    eulerPreimagesValSum P T ≤ P.α := by
  have hV : eulerPreimagesValSum P T = ∑ q ∈ T, (q ^ 2 + q + 1).factorization P.p := by
    unfold eulerPreimagesValSum
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqS := Finset.mem_filter.mp (hT hq)
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS.1).1
    rw [hqS.2.2, mul_one, sigma_sq_eq_phi3_lbzpsz hqp]
  have hle : eulerPreimagesValSum P T ≤ P.α := by
    have hsub : T ⊆ eulerPreimages P := Finset.Subset.trans hT (Finset.filter_subset _ _)
    calc eulerPreimagesValSum P T
        ≤ eulerPreimagesValSum P (eulerPreimages P) := Finset.sum_le_sum_of_subset hsub
      _ = P.α := (eulerPreimages_sum_factorization_and_card_bounds P).1
  exact ⟨hV, hle⟩

private theorem sqfreeS_prod_lt_p_pow_alpha_lbzpsz {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    (∏ q ∈ eulerPreimagesSqfreeS P, q) < P.p ^ P.α := by
  have hp5 := p_ge_five_lbzpsz P
  have hQ := sqfreeS_prod_mul_p_sq_sub_one_lt_pure_nat hodd P hα5
  have hp_le : P.p ≤ P.p ^ 2 - 1 := by
    have : 25 ≤ P.p ^ 2 := by nlinarith
    zify [show 1 ≤ P.p ^ 2 by omega]; nlinarith
  refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
  calc P.p * ∏ q ∈ eulerPreimagesSqfreeS P, q
      ≤ (P.p ^ 2 - 1) * ∏ q ∈ eulerPreimagesSqfreeS P, q := Nat.mul_le_mul_right _ hp_le
    _ < P.p ^ (P.α + 1) := hQ
    _ = P.p * P.p ^ P.α := by rw [pow_succ, mul_comm]

private theorem prime_dvd_finset_prod_exists_lbzpsz {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private theorem prod_primes_inj_dvd_lbzpsz {k M : ℕ} (r : Fin k → ℕ)
    (hr_inj : Function.Injective r) (hpr : ∀ i, (r i).Prime) (hdvd : ∀ i, r i ∣ M) :
    (∏ i : Fin k, r i) ∣ M := by
  classical
  have hS : ∀ (S : Finset (Fin k)), (∏ i ∈ S, r i) ∣ M := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, one_dvd]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime (r a) (∏ i ∈ s, r i) := Nat.Coprime.prod_right fun i hi ↦
        (Nat.coprime_primes (hpr a) (hpr i)).mpr fun heq ↦ ha (hr_inj heq ▸ hi)
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a) ih
  exact hS Finset.univ

private theorem gt_of_phi3_gt_lbzpsz {a b : ℕ} (h : a ^ 2 + a + 1 < b ^ 2 + b + 1) : a < b := by
  by_contra hle; push Not at hle; nlinarith

private theorem nat_le_five_pow_lbzpsz (m : ℕ) : m ≤ 5 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by decide)
    rw [pow_succ]; omega

private theorem inv_cube_injOn_primes_lbzpsz (S : Finset ℕ) (hpr : ∀ q ∈ S, q.Prime) :
    Set.InjOn (fun q : ℕ ↦ (1 : ℚ) / (q : ℚ) ^ 3) (S : Set ℕ) := by
  intro q₁ hq₁ q₂ hq₂ heq
  dsimp only at heq
  rw [one_div, one_div, inv_inj] at heq
  have hpow : q₁ ^ 3 = q₂ ^ 3 := by exact_mod_cast heq
  have hq1 := hpr q₁ hq₁
  have hq2 := hpr q₂ hq₂
  exact (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp
    (hq1.dvd_of_dvd_pow (hpow ▸ dvd_pow_self q₁ (by decide : 3 ≠ 0)))

private theorem mem_inNeighbors_singleton_iff_lbzpsz {n : ℕ} (P : OddPerfectParams n) (w r : ℕ) :
    r ∈ lockBInNeighbors P {w} ↔ r ∈ eulerPreimagesSqfreeS P ∧ r ∣ lockBCofactor P w := by
  simp only [lockBInNeighbors, Finset.mem_filter, Finset.mem_singleton, exists_eq_left]

/-! ### Block 1 — Pure Algebra: Specialization off Finitely Many `1 / N` Roots -/

/-- **Theorem 1 (`mvPolynomial_eval_first_inv_ne_zero_of_gt`, pure algebra)**:
For any `k : ℕ` and nonzero `P : MvPolynomial (Fin (k + 1)) ℚ`, there exists `X₀ : ℕ` such that
for every `N : ℕ` with `X₀ < N`, the specialized `k`-variable polynomial
`mvPolyEvalFirst ((N : ℚ)⁻¹) P : MvPolynomial (Fin k) ℚ` is nonzero and satisfies
`totalDegree ≤ P.totalDegree`. -/
theorem mvPolynomial_eval_first_inv_ne_zero_of_gt (k : ℕ)
    (P : MvPolynomial (Fin (k + 1)) ℚ) (hP : P ≠ 0) :
    ∃ X₀ : ℕ, ∀ N : ℕ, X₀ < N →
      mvPolyEvalFirst ((N : ℚ)⁻¹) P ≠ 0 ∧
      (mvPolyEvalFirst ((N : ℚ)⁻¹) P).totalDegree ≤ P.totalDegree := by
  classical
  let Q : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k P
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦
    hP ((MvPolynomial.finSuccEquiv ℚ k).injective (by rw [_root_.map_zero]; exact h0))
  let d : ℕ := Q.natDegree
  have hQd_ne0 : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0
  have hsupp_ne : (Q.coeff d).support.Nonempty := MvPolynomial.support_nonempty.mpr hQd_ne0
  obtain ⟨μ, hμ⟩ := hsupp_ne
  have hμ_ne0 : (Q.coeff d).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
  let f : Polynomial ℚ :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.C ((Q.coeff j).coeff μ) * Polynomial.X ^ j
  have hf_coeff : f.coeff d = (Q.coeff d).coeff μ := by
    dsimp only [f]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    · intro j _ hjd
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd h.symm hjd
      · rfl
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  have hf_ne0 : f ≠ 0 := fun h0 ↦ hμ_ne0 (by rw [← hf_coeff, h0, Polynomial.coeff_zero])
  have hcoeff_eval : ∀ r : ℚ, (mvPolyEvalFirst r P).coeff μ = Polynomial.eval r f := by
    intro r
    rw [mvPolyEvalFirst_eq_finSuccEquiv_lbzpsz, Polynomial.eval_eq_sum_range]
    change (∑ j ∈ Finset.range (d + 1), Q.coeff j * (MvPolynomial.C r) ^ j).coeff μ =
      Polynomial.evalRingHom r f
    rw [MvPolynomial.coeff_sum]
    dsimp only [f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (Q.coeff j * (MvPolynomial.C r) ^ j).coeff μ =
      Polynomial.eval r (Polynomial.C ((Q.coeff j).coeff μ) * Polynomial.X ^ j)
    rw [← map_pow MvPolynomial.C, mul_comm (Q.coeff j), MvPolynomial.coeff_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  let X₀ : ℕ := f.roots.toFinset.sup Rat.den
  refine ⟨X₀, fun N hN ↦ ⟨?_, ?_⟩⟩
  · intro hzero
    have heval0 : Polynomial.eval ((N : ℚ)⁻¹) f = 0 := by
      rw [← hcoeff_eval, hzero]; rfl
    have hmem : ((N : ℚ)⁻¹) ∈ f.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne0).mpr heval0)
    have hden_le : ((N : ℚ)⁻¹).den ≤ X₀ := Finset.le_sup (f := Rat.den) hmem
    set r : ℚ := (N : ℚ)⁻¹
    have hN_pos : 0 < N := by omega
    have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hr_ne : r ≠ 0 := inv_ne_zero hN_ne
    have hnum_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr hr_ne
    have hnum_ge1 : 1 ≤ r.num.natAbs := Int.natAbs_pos.mpr hnum_ne
    have hmul_q : (r.den : ℚ) = (N : ℚ) * (r.num : ℚ) := by
      have hnd := Rat.mul_den_eq_num r
      have h1 : (N : ℚ) * (r * (r.den : ℚ)) = (N : ℚ) * (r.num : ℚ) := congrArg (fun x ↦ (N : ℚ) * x) hnd
      rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at h1
      exact h1
    have hmul_z : (r.den : ℤ) = (N : ℤ) * r.num := by
      exact_mod_cast hmul_q
    have hden_eq : r.den = N * r.num.natAbs := by
      have h := congrArg Int.natAbs hmul_z
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using h
    have hN_le_den : N ≤ r.den := by
      calc N = N * 1 := (mul_one N).symm
        _ ≤ N * r.num.natAbs := Nat.mul_le_mul_left N hnum_ge1
        _ = r.den := hden_eq.symm
    omega
  · rw [mvPolyEvalFirst_eq_finSuccEquiv_lbzpsz, Polynomial.eval_eq_sum_range]
    refine totalDegree_sum_le_lbzpsz (Finset.range (d + 1)) _ P.totalDegree fun j _ ↦ ?_
    by_cases hcj : Q.coeff j = 0
    · rw [hcj, zero_mul, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    · rw [← map_pow MvPolynomial.C]
      have h1 := MvPolynomial.totalDegree_mul (Q.coeff j) (MvPolynomial.C (((N : ℚ)⁻¹) ^ j))
      rw [MvPolynomial.totalDegree_C, add_zero] at h1
      have h2 := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P j hcj
      exact le_trans h1 (le_trans (Nat.le_add_right _ j) h2)

/-! ### Block 2 — Fixed `k = 2` Zero-`Poly` Euler-Prime Bound (`JointRadicalBoundStmt`) -/

/-- **Theorem 2 (`lockB_euler_all_but_D_primes_zero_poly_jrb`, fixed `k = 2` `JRB`, ZERO `Poly`)**:
Under `JointRadicalBoundStmt`, for every `δ > 0`, there exist `D, K₀, B₀ : ℕ` such that for
every Lock B OPN (`P.m < P.p ^ P.α`, `B₀ ≤ n`), there exists `E_bad ⊆ eulerPreimages P` with
`E_bad.card ≤ D` such that every `q ∈ eulerPreimages P \ E_bad` satisfies
`(q : ℝ) ^ (2 * P.m.factorization q) < (P.p : ℝ) ^ (δ * P.α + K₀)` and
`((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p : ℝ) < δ * P.α + K₀ + 1`. -/
theorem lockB_euler_all_but_D_primes_zero_poly_jrb (hJ : JointRadicalBoundStmt)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ D K₀ B₀ : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.m < P.p ^ P.α → B₀ ≤ n →
      ∃ E_bad : Finset ℕ, E_bad ⊆ eulerPreimages P ∧ E_bad.card ≤ D ∧
        ∀ q ∈ eulerPreimages P \ E_bad,
          (q : ℝ) ^ (2 * P.m.factorization q) < (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₀ : ℝ)) ∧
          ((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p : ℝ) <
            δ * (P.α : ℝ) + (K₀ : ℝ) + 1 := by
  classical
  set η : ℝ := δ / (2 + 2 * δ)
  have hη_pos : 0 < η := by positivity
  have h1m2η : 1 - 2 * η = 1 / (1 + δ) := by dsimp only [η]; field_simp; ring
  have hmul_id : (1 - 2 * η) * (1 + δ) = 1 := by rw [h1m2η]; field_simp
  obtain ⟨Poly, C, hPoly, hC_pos, hk2⟩ := lockB_k2_euler_single_prime_jrb hJ η hη_pos
  obtain ⟨X₀, hX₀⟩ := mvPolynomial_eval_first_inv_ne_zero_of_gt 1 Poly hPoly
  let D : ℕ := Poly.totalDegree
  let K₁ : ℕ := Nat.ceil (C ^ (1 + δ))
  let K₂ : ℕ := Nat.ceil (1 + 3 * δ / 2)
  let K₀ : ℕ := K₁ + K₂
  let B₀ : ℕ := X₀ ^ 3
  refine ⟨D, K₀, B₀, fun n hodd hperf P hm_lt hB₀ ↦ ?_⟩
  have hp5 := p_ge_five_lbzpsz P
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_gt1 : (1 : ℝ) < (P.p : ℝ) := by exact_mod_cast (show 1 < P.p by omega)
  have hN_gt : X₀ < P.p ^ (P.α + 1) := by
    have hn_lt : n < (P.p ^ (P.α + 1)) ^ 3 := by
      have hm3 : n < (P.p ^ P.α) ^ 3 := calc
        n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos _)
        _ = (P.p ^ P.α) ^ 3 := by ring
      exact lt_of_lt_of_le hm3
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right P.hp_prime.pos (Nat.le_succ P.α)) 3)
    have hpow_lt : X₀ ^ 3 < (P.p ^ (P.α + 1)) ^ 3 := lt_of_le_of_lt hB₀ hn_lt
    by_contra hle; push Not at hle
    exact not_lt_of_ge (Nat.pow_le_pow_left hle 3) hpow_lt
  obtain ⟨hP1_ne0, hP1_deg⟩ := hX₀ (P.p ^ (P.α + 1)) hN_gt
  let P₁ : MvPolynomial (Fin 1) ℚ := mvPolyEvalFirst (((P.p ^ (P.α + 1) : ℕ) : ℚ)⁻¹) Poly
  let φ : ℕ → ℚ := fun q ↦ (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1)
  let E_bad : Finset ℕ := (eulerPreimages P).filter (fun q ↦
    MvPolynomial.aeval (fun _ : Fin 1 ↦ φ q) P₁ = 0)
  have hE_sub : E_bad ⊆ eulerPreimages P := Finset.filter_subset _ _
  have hφ_inj : Set.InjOn φ (E_bad : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq1_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hE_sub hq₁)).1
    have hq2_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hE_sub hq₂)).1
    dsimp only [φ] at heq
    rw [one_div, one_div, inv_inj] at heq
    have hpow : q₁ ^ (2 * P.m.factorization q₁ + 1) = q₂ ^ (2 * P.m.factorization q₂ + 1) := by
      exact_mod_cast heq
    exact (Nat.prime_dvd_prime_iff_eq hq1_p hq2_p).mp
      (hq1_p.dvd_of_dvd_pow (hpow ▸ dvd_pow_self q₁ (Nat.succ_ne_zero _)))
  have hE_card : E_bad.card ≤ D :=
    (card_le_totalDegree_of_aeval_zero_lbzpsz hP1_ne0 hφ_inj fun q hq ↦
      (Finset.mem_filter.mp hq).2).trans hP1_deg
  refine ⟨E_bad, hE_sub, hE_card, fun q hq ↦ ?_⟩
  obtain ⟨hqE, hq_not_bad⟩ := Finset.mem_sdiff.mp hq
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hqE).1
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq3 : 3 ≤ q := by
    have hqn : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide : 2 ≠ 0)) _
    have hqo : Odd q := hqp.odd_of_ne_two fun h2 ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hqn))
    obtain ⟨t, ht⟩ := hqo; have := hqp.two_le; omega
  have he1 : 1 ≤ P.m.factorization q :=
    (hqp.dvd_iff_one_le_factorization (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne').mp
      (Nat.dvd_of_mem_primeFactors hqm)
  set e := P.m.factorization q
  have hne_poly : MvPolynomial.aeval
      (fun idx : Fin 2 ↦ match idx with
        | 0 => (1 : ℚ) / (P.p : ℚ) ^ (P.α + 1)
        | 1 => (1 : ℚ) / (q : ℚ) ^ (2 * e + 1)) Poly ≠ 0 := by
    intro h0
    apply hq_not_bad
    refine Finset.mem_filter.mpr ⟨hqE, ?_⟩
    change MvPolynomial.aeval (fun _ : Fin 1 ↦ φ q)
        (mvPolyEvalFirst (((P.p ^ (P.α + 1) : ℕ) : ℚ)⁻¹) Poly) = 0
    rw [mvPolyEvalFirst_aeval]
    have hfun : Fin.cons (((P.p ^ (P.α + 1) : ℕ) : ℚ)⁻¹) (fun _ : Fin 1 ↦ φ q) =
        (fun idx : Fin 2 ↦ match idx with
          | 0 => (1 : ℚ) / (P.p : ℚ) ^ (P.α + 1)
          | 1 => (1 : ℚ) / (q : ℚ) ^ (2 * e + 1)) := by
      funext idx; refine Fin.cases ?_ (fun j ↦ ?_) idx
      · rw [Fin.cons_zero, Nat.cast_pow, one_div]
      · fin_cases j; rw [Fin.cons_succ]; rfl
    rwa [hfun]
  have hJ2 := (hk2 n hodd hperf P q hqE hne_poly).2 hm_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_le
  have hraw : (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (1 - η)) *
      (q : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * (1 - η)) < C * (P.p : ℝ) ^ (P.α + 2) * (q : ℝ) := by
    have h1 : ((P.p ^ (P.α + 1) : ℝ) * (q ^ (2 * e + 1) : ℝ)) ^ (1 - η) <
        C * (P.p : ℝ) ^ (P.α + 2) * (q : ℝ) := by
      have hpos : 0 < ((P.p ^ (P.α + 1) : ℝ) * (q ^ (2 * e + 1) : ℝ)) ^ (1 - η) := by positivity
      linarith
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (P.p : ℝ) (P.α + 1), ← Real.rpow_natCast (q : ℝ) (2 * e + 1),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hq_pos.le] at h1
    exact h1
  have hq_step : (q : ℝ) ^ ((2 * (e : ℝ)) * (1 - 2 * η)) <
      C * (P.p : ℝ) ^ (η * (P.α : ℝ) + 1 + η) := by
    have hexp_q : (2 * (e : ℝ)) * (1 - 2 * η) ≤ ((2 * e + 1 : ℕ) : ℝ) * (1 - η) - 1 := by
      have he1_r : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      push_cast; nlinarith
    have hexp_p : ((P.α + 2 : ℕ) : ℝ) - ((P.α + 1 : ℕ) : ℝ) * (1 - η) =
        η * (P.α : ℝ) + 1 + η := by push_cast; ring
    have hdiv : (q : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * (1 - η) - 1) <
        C * (P.p : ℝ) ^ (η * (P.α : ℝ) + 1 + η) := by
      refine lt_of_mul_lt_mul_left (a := (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (1 - η)) * (q : ℝ)) ?_
        (by positivity)
      have hL : (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (1 - η)) * (q : ℝ) *
          (q : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * (1 - η) - 1) =
          (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (1 - η)) *
          (q : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * (1 - η)) := by
        rw [mul_assoc, ← Real.rpow_one_add' hq_pos.le (by nlinarith [show (1 : ℝ) ≤ (e : ℝ) by exact_mod_cast he1])]
        · ring_nf
      have hR : (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (1 - η)) * (q : ℝ) *
          (C * (P.p : ℝ) ^ (η * (P.α : ℝ) + 1 + η)) =
          C * (P.p : ℝ) ^ (P.α + 2) * (q : ℝ) := by
        rw [show (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (1 - η)) * (q : ℝ) *
            (C * (P.p : ℝ) ^ (η * (P.α : ℝ) + 1 + η)) =
            C * ((P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (1 - η)) *
              (P.p : ℝ) ^ (η * (P.α : ℝ) + 1 + η)) * (q : ℝ) by ring,
          ← Real.rpow_add hp_pos, ← hexp_p, add_sub_cancel, Real.rpow_natCast]
      rw [hL, hR]; exact hraw
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_q) hdiv
  have hq2e_lt : (q : ℝ) ^ (2 * e) < (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₀ : ℝ)) := by
    have hpow := Real.rpow_lt_rpow (by positivity) hq_step (by positivity : (0 : ℝ) < 1 + δ)
    rw [← Real.rpow_mul hq_pos.le, mul_assoc, hmul_id, mul_one,
      show (2 * (e : ℝ)) = ((2 * e : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      Real.mul_rpow hC_pos.le (by positivity), ← Real.rpow_mul hp_pos.le] at hpow
    have hC_le : C ^ (1 + δ) ≤ (P.p : ℝ) ^ (K₁ : ℝ) := by
      have h1 : C ^ (1 + δ) ≤ (K₁ : ℝ) := Nat.le_ceil _
      have h2 : (K₁ : ℝ) ≤ (5 : ℝ) ^ K₁ := by exact_mod_cast nat_le_five_pow_lbzpsz K₁
      have h3 : (5 : ℝ) ^ K₁ ≤ (P.p : ℝ) ^ K₁ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp5) K₁
      rw [Real.rpow_natCast]; linarith
    have hexp_le : (η * (P.α : ℝ) + 1 + η) * (1 + δ) ≤ δ * (P.α : ℝ) + (K₂ : ℝ) := by
      have hK2 : 1 + 3 * δ / 2 ≤ (K₂ : ℝ) := Nat.le_ceil _
      have halg : (η * (P.α : ℝ) + 1 + η) * (1 + δ) = (δ / 2) * (P.α : ℝ) + (1 + 3 * δ / 2) := by
        dsimp only [η]; field_simp; ring
      rw [halg]; have hα_nn : (0 : ℝ) ≤ (P.α : ℝ) := Nat.cast_nonneg _; nlinarith
    have hp_le : (P.p : ℝ) ^ ((η * (P.α : ℝ) + 1 + η) * (1 + δ)) ≤
        (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₂ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp_gt1.le hexp_le
    refine lt_of_lt_of_le hpow ?_
    calc C ^ (1 + δ) * (P.p : ℝ) ^ ((η * (P.α : ℝ) + 1 + η) * (1 + δ))
        ≤ (P.p : ℝ) ^ (K₁ : ℝ) * (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₂ : ℝ)) :=
          mul_le_mul hC_le hp_le (by positivity) (by positivity)
      _ = (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₀ : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; congr 1; dsimp only [K₀]; push_cast; ring
  refine ⟨hq2e_lt, ?_⟩
  set vq := (σ 1 (q ^ (2 * e))).factorization P.p
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := by
    rw [sigma_one_prime_pow hqp]
    exact Finset.sum_pos (fun j _ ↦ pow_pos hqp.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hpv_le : P.p ^ vq ≤ σ 1 (q ^ (2 * e)) := Nat.le_of_dvd hσ_pos (Nat.ordProj_dvd _ P.p)
  have hσ_lt : σ 1 (q ^ (2 * e)) < 2 * q ^ (2 * e) := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hqp (2 * e)
    have h2 : q * σ 1 (q ^ (2 * e)) ≤ 2 * (q - 1) * σ 1 (q ^ (2 * e)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * ((q - 1) * σ 1 (q ^ (2 * e))) < 2 * q ^ (2 * e + 1) := by omega
    rw [pow_succ, show 2 * (q ^ (2 * e) * q) = q * (2 * q ^ (2 * e)) by ring] at h3
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (by simpa only [mul_assoc] using h2) h3)
  have hpv_lt : (P.p : ℝ) ^ (vq : ℝ) < (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₀ : ℝ) + 1) := by
    rw [Real.rpow_natCast, Real.rpow_add hp_pos, Real.rpow_one]
    calc ((P.p : ℝ) ^ vq) ≤ (σ 1 (q ^ (2 * e)) : ℝ) := by exact_mod_cast hpv_le
      _ < 2 * (q : ℝ) ^ (2 * e) := by exact_mod_cast hσ_lt
      _ < (P.p : ℝ) * (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₀ : ℝ)) := by
          have h2p : (2 : ℝ) < (P.p : ℝ) := by exact_mod_cast (show 2 < P.p by omega)
          calc 2 * (q : ℝ) ^ (2 * e)
              < 2 * (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₀ : ℝ)) := mul_lt_mul_of_pos_left hq2e_lt (by norm_num)
            _ < (P.p : ℝ) * (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₀ : ℝ)) :=
                mul_lt_mul_of_pos_right h2p (by positivity)
      _ = (P.p : ℝ) ^ (δ * (P.α : ℝ) + (K₀ : ℝ)) * (P.p : ℝ) := mul_comm _ _
  exact (Real.rpow_lt_rpow_left_iff hp_gt1).mp hpv_lt

/-! ### Block 3 — Pure-`ℕ` `k`-Star Radical Compression -/

/-- **Theorem 3 (`lockB_kstar_radical_compression_pure_nat`, 100% pure `ℕ`)**:
For `w ∈ eulerPreimagesSqfreeS P` and injective `r : Fin k → ℕ` with every
`r i ∈ eulerPreimagesSqfreeS P` and `r i ∣ lockBCofactor P w`, sharing the common prime `2`,
the Euler prime `P.p`, and all `k` primes `r i ∣ lockBCofactor P w` yields
`2 ^ k * radical (∏ j : Fin (k + 1), a j * b j * c j) * P.p ^ (v_w + ∑ i, v_{r i} - 1) < w ^ 4 * ∏ i, (r i) ^ 3`. -/
theorem lockB_kstar_radical_compression_pure_nat {k n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) {w : ℕ} (hw : w ∈ eulerPreimagesSqfreeS P)
    (r : Fin k → ℕ) (hr_inj : Function.Injective r)
    (hr : ∀ i, r i ∈ eulerPreimagesSqfreeS P ∧ r i ∣ lockBCofactor P w) :
    let a : Fin (k + 1) → ℕ := fun _ ↦ 1
    let b : Fin (k + 1) → ℕ :=
      Fin.cons ((w - 1) * (w ^ 2 + w + 1)) (fun i ↦ (r i - 1) * ((r i) ^ 2 + r i + 1))
    let c : Fin (k + 1) → ℕ := Fin.cons (w ^ 3) (fun i ↦ (r i) ^ 3)
    let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
    2 ^ k * radical (∏ j : Fin (k + 1), a j * b j * c j) *
        P.p ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
      w ^ 4 * ∏ i : Fin k, (r i) ^ 3 := by
  intro a b c v
  obtain ⟨hwp, hwo, hw3, _, _, hvw1⟩ := sqfreeS_mem_props_lbzpsz hodd P hw
  have hrp : ∀ i, (r i).Prime := fun i ↦ (sqfreeS_mem_props_lbzpsz hodd P (hr i).1).1
  have hro : ∀ i, Odd (r i) := fun i ↦ (sqfreeS_mem_props_lbzpsz hodd P (hr i).1).2.1
  have hr3 : ∀ i, 3 ≤ r i := fun i ↦ (sqfreeS_mem_props_lbzpsz hodd P (hr i).1).2.2.1
  have hw1 : w - 1 = 2 * ((w - 1) / 2) := by obtain ⟨t, ht⟩ := hwo; omega
  have hr1 : ∀ i, r i - 1 = 2 * ((r i - 1) / 2) := fun i ↦ by obtain ⟨t, ht⟩ := hro i; omega
  set t_w := lockBCofactor P w
  set t_r : Fin k → ℕ := fun i ↦ lockBCofactor P (r i)
  have htw_eq : P.p ^ v w * t_w = w ^ 2 + w + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  have htr_eq : ∀ i, P.p ^ v (r i) * t_r i = (r i) ^ 2 + r i + 1 :=
    fun i ↦ Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  have hprod_r_dvd : (∏ i : Fin k, r i) ∣ t_w :=
    prod_primes_inj_dvd_lbzpsz r hr_inj hrp (fun i ↦ (hr i).2)
  obtain ⟨t_w', htw'⟩ := hprod_r_dvd
  have htw'_pos : 0 < t_w' := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [htw', h0, mul_zero, mul_zero] at htw_eq; omega
  have htr_pos : ∀ i, 0 < t_r i := fun i ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    have := htr_eq i; rw [h0, mul_zero] at this; omega
  set R_joint := radical (∏ j : Fin (k + 1), a j * b j * c j)
  set M := 2 * ((w - 1) / 2) * (∏ i : Fin k, (r i - 1) / 2) * P.p * w *
    (∏ i : Fin k, r i) * t_w' * (∏ i : Fin k, t_r i)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
      (Finset.prod_pos fun i _ ↦ by have := hr3 i; omega)) P.hp_prime.pos) hwp.pos)
      (Finset.prod_pos fun i _ ↦ (hrp i).pos)) htw'_pos) (Finset.prod_pos fun i _ ↦ htr_pos i)
  have hR_le_M : R_joint ≤ M := radical_le_of_primeFactors_dvd hM_pos fun q hq ↦ by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rw [Fin.prod_univ_succ] at hqd
    dsimp only [a, b, c] at hqd
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul] at hqd
    have h2M : 2 ∣ M := ⟨((w - 1) / 2) * (∏ i : Fin k, (r i - 1) / 2) * P.p * w *
      (∏ i : Fin k, r i) * t_w' * (∏ i : Fin k, t_r i), by dsimp only [M]; ring⟩
    have hpM : P.p ∣ M := ⟨2 * ((w - 1) / 2) * (∏ i : Fin k, (r i - 1) / 2) * w *
      (∏ i : Fin k, r i) * t_w' * (∏ i : Fin k, t_r i), by dsimp only [M]; ring⟩
    have hwM : w ∣ M := ⟨2 * ((w - 1) / 2) * (∏ i : Fin k, (r i - 1) / 2) * P.p *
      (∏ i : Fin k, r i) * t_w' * (∏ i : Fin k, t_r i), by dsimp only [M]; ring⟩
    have hprM : (∏ i : Fin k, r i) ∣ M := ⟨2 * ((w - 1) / 2) * (∏ i : Fin k, (r i - 1) / 2) *
      P.p * w * t_w' * (∏ i : Fin k, t_r i), by dsimp only [M]; ring⟩
    have htw'M : t_w' ∣ M := ⟨2 * ((w - 1) / 2) * (∏ i : Fin k, (r i - 1) / 2) * P.p * w *
      (∏ i : Fin k, r i) * (∏ i : Fin k, t_r i), by dsimp only [M]; ring⟩
    have hhalfwM : ((w - 1) / 2) ∣ M := ⟨2 * (∏ i : Fin k, (r i - 1) / 2) * P.p * w *
      (∏ i : Fin k, r i) * t_w' * (∏ i : Fin k, t_r i), by dsimp only [M]; ring⟩
    have hhalfrM : (∏ i : Fin k, (r i - 1) / 2) ∣ M := ⟨2 * ((w - 1) / 2) * P.p * w *
      (∏ i : Fin k, r i) * t_w' * (∏ i : Fin k, t_r i), by dsimp only [M]; ring⟩
    have htrM : (∏ i : Fin k, t_r i) ∣ M := ⟨2 * ((w - 1) / 2) * (∏ i : Fin k, (r i - 1) / 2) *
      P.p * w * (∏ i : Fin k, r i) * t_w', by dsimp only [M]; ring⟩
    rcases hqp.dvd_mul.mp hqd with hw_part | hr_part
    · rcases hqp.dvd_mul.mp hw_part with hwb | hwc
      · rcases hqp.dvd_mul.mp hwb with hw1d | hphiw
        · rw [hw1] at hw1d
          rcases hqp.dvd_mul.mp hw1d with hd2 | hdh
          · exact dvd_trans hd2 h2M
          · exact dvd_trans hdh hhalfwM
        · rw [← htw_eq, htw'] at hphiw
          rcases hqp.dvd_mul.mp hphiw with hpv | hrt
          · exact dvd_trans (hqp.dvd_of_dvd_pow hpv) hpM
          · rcases hqp.dvd_mul.mp hrt with hpr' | htw''
            · exact dvd_trans hpr' hprM
            · exact dvd_trans htw'' htw'M
      · exact dvd_trans (hqp.dvd_of_dvd_pow hwc) hwM
    · obtain ⟨i, _, hi_dvd⟩ := prime_dvd_finset_prod_exists_lbzpsz Finset.univ _ hqp hr_part
      rcases hqp.dvd_mul.mp hi_dvd with hrb | hrc
      · rcases hqp.dvd_mul.mp hrb with hr1d | hphir
        · rw [hr1 i] at hr1d
          rcases hqp.dvd_mul.mp hr1d with hd2 | hdh
          · exact dvd_trans hd2 h2M
          · exact dvd_trans hdh
              (dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin k ↦ (r j - 1) / 2) (Finset.mem_univ i)) hhalfrM)
        · rw [← htr_eq i] at hphir
          rcases hqp.dvd_mul.mp hphir with hpv | htrd
          · exact dvd_trans (hqp.dvd_of_dvd_pow hpv) hpM
          · exact dvd_trans htrd
              (dvd_trans (Finset.dvd_prod_of_mem t_r (Finset.mem_univ i)) htrM)
      · exact dvd_trans (hqp.dvd_of_dvd_pow hrc)
          (dvd_trans (Finset.dvd_prod_of_mem r (Finset.mem_univ i)) hprM)
  have h2_prod : 2 ^ k * (∏ i : Fin k, (r i - 1) / 2) = ∏ i : Fin k, (r i - 1) := by
    rw [show (2 : ℕ) ^ k = ∏ _i : Fin k, 2 by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (hr1 i).symm
  have hp_mul : P.p * P.p ^ (v w + (∑ i : Fin k, v (r i)) - 1) =
      P.p ^ v w * ∏ i : Fin k, P.p ^ v (r i) := by
    have hvw1' : 1 ≤ v w := hvw1
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ v w + ∑ i : Fin k, v (r i)),
      pow_add, Finset.prod_pow_eq_pow_sum]
  have hM_eq : 2 ^ k * M * P.p ^ (v w + (∑ i : Fin k, v (r i)) - 1) =
      ((w - 1) * (w ^ 2 + w + 1)) * w * ∏ i : Fin k, ((r i - 1) * ((r i) ^ 2 + r i + 1)) := by
    calc 2 ^ k * M * P.p ^ (v w + (∑ i : Fin k, v (r i)) - 1)
        = (2 * ((w - 1) / 2)) * (2 ^ k * ∏ i : Fin k, (r i - 1) / 2) *
            (P.p * P.p ^ (v w + (∑ i : Fin k, v (r i)) - 1)) * w *
            ((∏ i : Fin k, r i) * t_w') * (∏ i : Fin k, t_r i) := by dsimp only [M]; ring
      _ = (w - 1) * (∏ i : Fin k, (r i - 1)) * (P.p ^ v w * ∏ i : Fin k, P.p ^ v (r i)) * w *
            t_w * (∏ i : Fin k, t_r i) := by rw [← hw1, h2_prod, hp_mul, ← htw']
      _ = ((w - 1) * (P.p ^ v w * t_w)) * w *
            ((∏ i : Fin k, (r i - 1)) * ((∏ i : Fin k, P.p ^ v (r i)) * (∏ i : Fin k, t_r i))) := by ring
      _ = ((w - 1) * (w ^ 2 + w + 1)) * w * ∏ i : Fin k, ((r i - 1) * ((r i) ^ 2 + r i + 1)) := by
          rw [htw_eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [htr_eq i]
  have hbw_lt : (w - 1) * (w ^ 2 + w + 1) < w ^ 3 := by
    have := one_add_pred_mul_sigma_one_prime_pow hwp 2
    rw [sigma_sq_eq_phi3_lbzpsz hwp, show (2 : ℕ) + 1 = 3 by rfl] at this; omega
  have hbr_le : ∏ i : Fin k, ((r i - 1) * ((r i) ^ 2 + r i + 1)) ≤ ∏ i : Fin k, (r i) ^ 3 :=
    Finset.prod_le_prod fun i _ ↦ by
      have := one_add_pred_mul_sigma_one_prime_pow (hrp i) 2
      rw [sigma_sq_eq_phi3_lbzpsz (hrp i), show (2 : ℕ) + 1 = 3 by rfl] at this; omega
  have hprod_pos : 0 < ∏ i : Fin k, (r i) ^ 3 := Finset.prod_pos fun i _ ↦ pow_pos (hrp i).pos 3
  calc 2 ^ k * R_joint * P.p ^ (v w + (∑ i : Fin k, v (r i)) - 1)
      ≤ 2 ^ k * M * P.p ^ (v w + (∑ i : Fin k, v (r i)) - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR_le_M)
    _ = ((w - 1) * (w ^ 2 + w + 1)) * w * ∏ i : Fin k, ((r i - 1) * ((r i) ^ 2 + r i + 1)) := hM_eq
    _ ≤ ((w - 1) * (w ^ 2 + w + 1)) * w * ∏ i : Fin k, (r i) ^ 3 := Nat.mul_le_mul_left _ hbr_le
    _ < w ^ 3 * w * ∏ i : Fin k, (r i) ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hbw_lt hwp.pos) hprod_pos
    _ = w ^ 4 * ∏ i : Fin k, (r i) ^ 3 := by ring

/-! ### Block 4 — Zero-`Poly` `k`-Star `JRB` & High-In-Degree Collapse -/

private theorem kstar_zero_poly_jrb_lbzpsz (hJ : JointRadicalBoundStmt)
    {k : ℕ} (_hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ D_k P_k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.m < P.p ^ P.α → P_k < P.p →
        ∀ w ∈ eulerPreimagesSqfreeS P,
          ∀ T : Finset ℕ, T ⊆ lockBInNeighbors P {w} → D_k + k ≤ T.card →
            ∃ r : Fin k → ℕ, Function.Injective r ∧ (∀ i, r i ∈ T) ∧
              let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
              (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
                C_k * (w : ℝ) ^ (1 + 3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η) ∧
              (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
                2 * C_k * (w : ℝ) ^ (1 + 9 * η) := by
  classical
  obtain ⟨Poly, C_k, hPoly, hC_pos, hbound⟩ := hJ (k + 1) η hη
  obtain ⟨W_k, hW_k⟩ := mvPolynomial_eval_first_inv_ne_zero_of_gt k Poly hPoly
  let D_k : ℕ := Poly.totalDegree
  let P_k : ℕ := W_k ^ 2 + W_k + 1
  refine ⟨D_k, P_k, C_k, hC_pos, fun n hodd P _ _ hp_gt w hw T hT hT_card ↦ ?_⟩
  obtain ⟨hwp, _, hw3, _, hp_dvd_w, hvw1⟩ := sqfreeS_mem_props_lbzpsz hodd P hw
  have hW_lt_w : W_k < w := gt_of_phi3_gt_lbzpsz
    (lt_of_lt_of_le hp_gt (Nat.le_of_dvd (by positivity) hp_dvd_w))
  have hW_lt_w3 : W_k < w ^ 3 := lt_of_lt_of_le hW_lt_w (Nat.le_self_pow (by decide : 3 ≠ 0) w)
  obtain ⟨hPw_ne0, hPw_deg⟩ := hW_k (w ^ 3) hW_lt_w3
  let P_w : MvPolynomial (Fin k) ℚ := mvPolyEvalFirst (((w ^ 3 : ℕ) : ℚ)⁻¹) Poly
  let φ : ℕ → ℚ := fun x ↦ (1 : ℚ) / (x : ℚ) ^ 3
  have hT_pr : ∀ x ∈ T, x.Prime := fun x hx ↦
    (sqfreeS_mem_props_lbzpsz hodd P ((mem_inNeighbors_singleton_iff_lbzpsz P w x).mp (hT hx)).1).1
  have hA_card : P_w.totalDegree + k ≤ (T.image φ).card := by
    rw [Finset.card_image_of_injOn (inv_cube_injOn_primes_lbzpsz T hT_pr)]
    exact le_trans (Nat.add_le_add_right hPw_deg k) hT_card
  obtain ⟨x, hx_inj, hx_mem, hx_ne0⟩ :=
    exists_inj_mvPolynomial_aeval_ne_zero k P_w hPw_ne0 (T.image φ) hA_card
  have hex_r : ∀ i : Fin k, ∃ q ∈ T, φ q = x i := fun i ↦ Finset.mem_image.mp (hx_mem i)
  let r : Fin k → ℕ := fun i ↦ Classical.choose (hex_r i)
  have hr_mem : ∀ i, r i ∈ T := fun i ↦ (Classical.choose_spec (hex_r i)).1
  have hr_φ : ∀ i, φ (r i) = x i := fun i ↦ (Classical.choose_spec (hex_r i)).2
  have hr_inj : Function.Injective r := fun i j hij ↦
    hx_inj (by rw [← hr_φ i, ← hr_φ j, hij])
  have hr_nb : ∀ i, r i ∈ eulerPreimagesSqfreeS P ∧ r i ∣ lockBCofactor P w :=
    fun i ↦ (mem_inNeighbors_singleton_iff_lbzpsz P w (r i)).mp (hT (hr_mem i))
  have hrp : ∀ i, (r i).Prime := fun i ↦ (sqfreeS_mem_props_lbzpsz hodd P (hr_nb i).1).1
  have hr3 : ∀ i, 3 ≤ r i := fun i ↦ (sqfreeS_mem_props_lbzpsz hodd P (hr_nb i).1).2.2.1
  let a : Fin (k + 1) → ℕ := fun _ ↦ 1
  let b : Fin (k + 1) → ℕ :=
    Fin.cons ((w - 1) * (w ^ 2 + w + 1)) (fun i ↦ (r i - 1) * ((r i) ^ 2 + r i + 1))
  let c : Fin (k + 1) → ℕ := Fin.cons (w ^ 3) (fun i ↦ (r i) ^ 3)
  have habc : ∀ j, a j + b j = c j := fun j ↦
    Fin.cases (by simpa only [a, b, c, Fin.cons_zero, sigma_sq_eq_phi3_lbzpsz hwp] using
        one_add_pred_mul_sigma_one_prime_pow hwp 2)
      (fun i ↦ by simpa only [a, b, c, Fin.cons_succ, sigma_sq_eq_phi3_lbzpsz (hrp i)] using
        one_add_pred_mul_sigma_one_prime_pow (hrp i) 2) j
  have hpt_ne0 : MvPolynomial.aeval (fun j : Fin (k + 1) ↦ (a j : ℚ) / (c j : ℚ)) Poly ≠ 0 := by
    have hfun : (fun j : Fin (k + 1) ↦ (a j : ℚ) / (c j : ℚ)) =
        Fin.cons (((w ^ 3 : ℕ) : ℚ)⁻¹) x := by
      funext j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp only [a, c, Fin.cons_zero, Nat.cast_one, one_div]
      · simp only [a, c, Fin.cons_succ, Nat.cast_one, Nat.cast_pow, ← hr_φ i, φ]
    rw [hfun, ← mvPolyEvalFirst_aeval]
    exact hx_ne0
  have hb_pos : ∀ j, 0 < b j := fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · dsimp only [b]; rw [Fin.cons_zero]; exact Nat.mul_pos (by omega) (by positivity)
    · dsimp only [b]; rw [Fin.cons_succ]; have := hr3 i; exact Nat.mul_pos (by omega) (by positivity)
  have hJ_ineq := hbound a b c (fun _ ↦ Nat.zero_lt_one) hb_pos
    habc (fun _ ↦ Nat.coprime_one_left _) hpt_ne0
  set R_joint := radical (∏ j : Fin (k + 1), a j * b j * c j)
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  have hcomp := lockB_kstar_radical_compression_pure_nat hodd P hw r hr_inj hr_nb
  set X : ℝ := (w : ℝ) ^ 3 * ∏ i : Fin k, (r i : ℝ) ^ 3
  have hX_pos : 0 < X := mul_pos (pow_pos (Nat.cast_pos.mpr hwp.pos) 3)
    (Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hrp i).pos) 3)
  have hJ_X : X ^ (1 - η) ≤ C_k * (R_joint : ℝ) := by
    have hprod_c : ∏ j : Fin (k + 1), (c j : ℝ) = X := by
      rw [Fin.prod_univ_succ]; dsimp only [c, X]; simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_pow]
    rwa [hprod_c] at hJ_ineq
  have hX_eta : X ^ η = (w : ℝ) ^ (3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η) := by
    dsimp only [X]
    rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity),
      Finset.prod_pow, ← Real.rpow_natCast (w : ℝ) 3, ← Real.rpow_natCast (∏ i : Fin k, (r i : ℝ)) 3,
      ← Real.rpow_mul (Nat.cast_nonneg w),
      ← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
    norm_num
  have h1 : (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
      C_k * (w : ℝ) ^ (1 + 3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η) := by
    refine lt_of_mul_lt_mul_right (a := X ^ (1 - η)) ?_ (Real.rpow_pos_of_pos hX_pos (1 - η)).le
    have hcomp_r : (2 : ℝ) ^ k * (R_joint : ℝ) * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
        (w : ℝ) ^ 4 * ∏ i : Fin k, (r i : ℝ) ^ 3 := by
      have hc : ((2 ^ k * R_joint * P.p ^ (v w + (∑ i : Fin k, v (r i)) - 1) : ℕ) : ℝ) <
          ((w ^ 4 * ∏ i : Fin k, (r i) ^ 3 : ℕ) : ℝ) := Nat.cast_lt.mpr hcomp
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat] using hc
    have hX_split : X = X ^ (1 - η) * X ^ η := by
      rw [← Real.rpow_add hX_pos]; ring_nf; exact (Real.rpow_one X).symm
    have hw_add : (w : ℝ) * (w : ℝ) ^ (3 * η) = (w : ℝ) ^ (1 + 3 * η) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (w : ℝ)]
      rw [← Real.rpow_add (Nat.cast_pos.mpr hwp.pos)]
    calc (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) * X ^ (1 - η)
        ≤ (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) * (C_k * (R_joint : ℝ)) :=
          mul_le_mul_of_nonneg_left hJ_X (by positivity)
      _ = C_k * ((2 : ℝ) ^ k * (R_joint : ℝ) * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1)) := by ring
      _ < C_k * ((w : ℝ) ^ 4 * ∏ i : Fin k, (r i : ℝ) ^ 3) := mul_lt_mul_of_pos_left hcomp_r hC_pos
      _ = C_k * ((w : ℝ) * (X ^ (1 - η) * X ^ η)) := by rw [← hX_split]; dsimp only [X]; ring
      _ = C_k * (((w : ℝ) * (w : ℝ) ^ (3 * η)) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η)) * X ^ (1 - η) := by
          rw [hX_eta]; ring
      _ = (C_k * (w : ℝ) ^ (1 + 3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η)) * X ^ (1 - η) := by
          rw [hw_add]; ring
  have hprod_lt_w2 : ∏ i : Fin k, r i < w ^ 2 := by
    have hp5 := p_ge_five_lbzpsz P
    have htw_eq : P.p ^ v w * lockBCofactor P w = w ^ 2 + w + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
    have htw_pos : 0 < lockBCofactor P w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at htw_eq; omega
    have hprod_le_tw : ∏ i : Fin k, r i ≤ lockBCofactor P w :=
      Nat.le_of_dvd htw_pos (prod_primes_inj_dvd_lbzpsz r hr_inj hrp (fun i ↦ (hr_nb i).2))
    have hvw1' : 1 ≤ v w := hvw1
    have h5le : 5 ≤ P.p ^ v w := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
    have h5prod : 5 * ∏ i : Fin k, r i ≤ w ^ 2 + w + 1 :=
      le_trans (Nat.mul_le_mul h5le hprod_le_tw) htw_eq.le
    nlinarith
  have h2 : (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
      2 * C_k * (w : ℝ) ^ (1 + 9 * η) := by
    have hprod_r : (∏ i : Fin k, (r i : ℝ)) ≤ (w : ℝ) ^ 2 := by
      rw [← Nat.cast_prod]; exact_mod_cast hprod_lt_w2.le
    have hrpow : (∏ i : Fin k, (r i : ℝ)) ^ (3 * η) ≤ (w : ℝ) ^ (6 * η) := by
      calc (∏ i : Fin k, (r i : ℝ)) ^ (3 * η)
          ≤ ((w : ℝ) ^ 2) ^ (3 * η) := Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            hprod_r (by positivity)
        _ = (w : ℝ) ^ (6 * η) := by
            rw [← Real.rpow_natCast (w : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg w)]
            congr 1; push_cast; ring
    have hCw : C_k * (w : ℝ) ^ (1 + 3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η) ≤
        C_k * (w : ℝ) ^ (1 + 9 * η) := by
      calc C_k * (w : ℝ) ^ (1 + 3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η)
          ≤ C_k * (w : ℝ) ^ (1 + 3 * η) * (w : ℝ) ^ (6 * η) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = C_k * ((w : ℝ) ^ (1 + 3 * η) * (w : ℝ) ^ (6 * η)) := by ring
        _ = C_k * (w : ℝ) ^ (1 + 9 * η) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hwp.pos)]; congr 2; ring
    have hpos : 0 < C_k * (w : ℝ) ^ (1 + 9 * η) := by positivity
    linarith
  exact ⟨r, hr_inj, hr_mem, h1, h2⟩

private theorem kstar_global_collapse_lbzpsz (hJ : JointRadicalBoundStmt)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ D_k P_k : ℕ,
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.m < P.p ^ P.α → P_k < P.p →
        let H_k := (eulerPreimagesSqfreeS P).filter
          (fun w ↦ D_k + k ≤ (lockBInNeighbors P {w}).card)
        2 * eulerPreimagesValSum P H_k + (2 * k - 3) * H_k.card < 3 * P.α := by
  classical
  obtain ⟨D_k, P_k0, C_k, hC_pos, hstar⟩ :=
    kstar_zero_poly_jrb_lbzpsz hJ (by omega : 1 ≤ k) (η := (1 : ℝ) / 18) (by norm_num)
  let P_k : ℕ := max P_k0 (Nat.ceil ((2 * C_k / (2 : ℝ) ^ k) ^ 2) + 1)
  refine ⟨D_k, P_k, fun n hodd P hα5 hm_lt hp_gt ↦ ?_⟩
  intro H_k
  have hp_gt0 : P_k0 < P.p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hC_lt_p : (2 * C_k / (2 : ℝ) ^ k) ^ 2 < (P.p : ℝ) := by
    have h1 : (2 * C_k / (2 : ℝ) ^ k) ^ 2 ≤ (Nat.ceil ((2 * C_k / (2 : ℝ) ^ k) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil ((2 * C_k / (2 : ℝ) ^ k) ^ 2) + 1 < P.p := lt_of_le_of_lt (le_max_right _ _) hp_gt
    have h3 : ((Nat.ceil ((2 * C_k / (2 : ℝ) ^ k) ^ 2) + 1 : ℕ) : ℝ) < (P.p : ℝ) := Nat.cast_lt.mpr h2
    rw [Nat.cast_add, Nat.cast_one] at h3; linarith
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  have hpoint : ∀ w ∈ H_k, P.p ^ (2 * v w + (2 * k - 3)) ≤ w ^ 3 := fun w hw ↦ by
    obtain ⟨hwS, hdeg⟩ := Finset.mem_filter.mp hw
    obtain ⟨r, _, hr_mem, _, hbound2⟩ :=
      hstar n hodd P hα5 hm_lt hp_gt0 w hwS (lockBInNeighbors P {w}) (Finset.Subset.refl _) hdeg
    have hsum_ge : k ≤ ∑ i : Fin k, v (r i) := by
      calc k = ∑ _i : Fin k, 1 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ ∑ i : Fin k, v (r i) := Finset.sum_le_sum fun i _ ↦
            (sqfreeS_mem_props_lbzpsz hodd P ((mem_inNeighbors_singleton_iff_lbzpsz P w (r i)).mp (hr_mem i)).1).2.2.2.2.2
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
    have hpow_le : (P.p : ℝ) ^ (v w + k - 1) ≤ (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) :=
      pow_le_pow_right₀ hp_ge1 (by omega)
    have hlt1 : (P.p : ℝ) ^ (v w + k - 1) < (2 * C_k / (2 : ℝ) ^ k) * (w : ℝ) ^ ((3 : ℝ) / 2) := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h9 : (1 : ℝ) + 9 * ((1 : ℝ) / 18) = (3 : ℝ) / 2 := by norm_num
      rw [h9] at hbound2
      have hdiv : (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
          (2 * C_k / (2 : ℝ) ^ k) * (w : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ h2k_pos]
        linarith
      exact lt_of_le_of_lt hpow_le hdiv
    have hsq := pow_lt_pow_left₀ hlt1 (by positivity) (by decide : 2 ≠ 0)
    rw [← pow_mul, mul_pow, ← Real.rpow_natCast ((w : ℝ) ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg w), show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast] at hsq
    have hexp_eq : (v w + k - 1) * 2 = (2 * v w + (2 * k - 3)) + 1 := by omega
    rw [hexp_eq, pow_succ] at hsq
    have hlt_real : (P.p : ℝ) ^ (2 * v w + (2 * k - 3)) * (P.p : ℝ) < (w : ℝ) ^ 3 * (P.p : ℝ) := by
      have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (sqfreeS_mem_props_lbzpsz hodd P hwS).1.pos
      exact lt_trans hsq (by rw [mul_comm ((w : ℝ) ^ 3)]; exact mul_lt_mul_of_pos_right hC_lt_p (pow_pos hw_pos 3))
    have hle_r : (P.p : ℝ) ^ (2 * v w + (2 * k - 3)) ≤ (w : ℝ) ^ 3 :=
      (lt_of_mul_lt_mul_right hlt_real (Nat.cast_nonneg P.p)).le
    exact_mod_cast hle_r
  have hprod_le : P.p ^ (2 * eulerPreimagesValSum P H_k + (2 * k - 3) * H_k.card) ≤
      (∏ w ∈ H_k, w) ^ 3 := by
    have hV_eq := (sqfreeS_val_sum_eq_lbzpsz P H_k (Finset.filter_subset _ _)).1
    have hsum_eq : ∑ w ∈ H_k, (2 * v w + (2 * k - 3)) =
        2 * eulerPreimagesValSum P H_k + (2 * k - 3) * H_k.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm, hV_eq]
      dsimp only [v]; ring
    rw [← hsum_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
    exact Finset.prod_le_prod hpoint
  have hQ_sub : (∏ w ∈ H_k, w) ≤ ∏ w ∈ eulerPreimagesSqfreeS P, w :=
    Nat.le_of_dvd (Finset.prod_pos fun q hq ↦ (sqfreeS_mem_props_lbzpsz hodd P hq).1.pos)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hpow_lt : P.p ^ (2 * eulerPreimagesValSum P H_k + (2 * k - 3) * H_k.card) <
      P.p ^ (3 * P.α) := calc
    P.p ^ (2 * eulerPreimagesValSum P H_k + (2 * k - 3) * H_k.card)
        ≤ (∏ w ∈ H_k, w) ^ 3 := hprod_le
    _ ≤ (∏ w ∈ eulerPreimagesSqfreeS P, w) ^ 3 := Nat.pow_le_pow_left hQ_sub 3
    _ < (P.p ^ P.α) ^ 3 := Nat.pow_lt_pow_left (sqfreeS_prod_lt_p_pow_alpha_lbzpsz hodd P hα5) (by decide)
    _ = P.p ^ (3 * P.α) := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp hpow_lt

private theorem bounded_val_high_indeg_annih_lbzpsz (hJ : JointRadicalBoundStmt)
    {M₀ : ℕ} (_hM₀ : 1 ≤ M₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ D P_exc : ℕ,
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.m < P.p ^ P.α → P_exc < P.p →
        (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
        (eulerPreimagesValSum P
          ((eulerPreimagesSqfreeS P).filter (fun w ↦ D ≤ (lockBInNeighbors P {w}).card)) : ℝ) <
          ε * (P.α : ℝ) := by
  let k : ℕ := max 3 (Nat.ceil (3 * (M₀ : ℝ) / ε) + 2)
  have hk2 : 2 ≤ k := by omega
  obtain ⟨D_k, P_k, hcol⟩ := kstar_global_collapse_lbzpsz hJ hk2
  refine ⟨D_k + k, P_k, fun n hodd P hα5 hm_lt hp_gt hM ↦ ?_⟩
  set H := (eulerPreimagesSqfreeS P).filter (fun w ↦ D_k + k ≤ (lockBInNeighbors P {w}).card)
  have hcol_H := hcol n hodd P hα5 hm_lt hp_gt
  change 2 * eulerPreimagesValSum P H + (2 * k - 3) * H.card < 3 * P.α at hcol_H
  have hVH_le : eulerPreimagesValSum P H ≤ M₀ * H.card := by
    rw [(sqfreeS_val_sum_eq_lbzpsz P H (Finset.filter_subset _ _)).1]
    have hsum_le : ∑ w ∈ H, (w ^ 2 + w + 1).factorization P.p ≤ ∑ _w ∈ H, M₀ :=
      Finset.sum_le_sum fun w hw ↦ hM w (Finset.mem_filter.mp hw).1
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum_le
  have hnat : (2 * k - 3) * eulerPreimagesValSum P H < 3 * M₀ * P.α := by
    have h1 : (2 * k - 3) * H.card < 3 * P.α := by omega
    calc (2 * k - 3) * eulerPreimagesValSum P H
        ≤ (2 * k - 3) * (M₀ * H.card) := Nat.mul_le_mul_left _ hVH_le
      _ = M₀ * ((2 * k - 3) * H.card) := by ring
      _ < M₀ * (3 * P.α) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = 3 * M₀ * P.α := by ring
  have hk_gt : 3 * (M₀ : ℝ) / ε < ((2 * k - 3 : ℕ) : ℝ) := by
    have h1 : 3 * (M₀ : ℝ) / ε ≤ (Nat.ceil (3 * (M₀ : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (3 * (M₀ : ℝ) / ε) + 2 ≤ 2 * k - 3 := by dsimp only [k]; omega
    have h3 : ((Nat.ceil (3 * (M₀ : ℝ) / ε) + 2 : ℕ) : ℝ) ≤ ((2 * k - 3 : ℕ) : ℝ) := Nat.cast_le.mpr h2
    rw [Nat.cast_add] at h3; push_cast at h3; linarith
  have h3M_lt : 3 * (M₀ : ℝ) < ε * ((2 * k - 3 : ℕ) : ℝ) := by
    rwa [div_lt_iff₀ hε, mul_comm _ ε] at hk_gt
  have hreal : ((2 * k - 3 : ℕ) : ℝ) * (eulerPreimagesValSum P H : ℝ) <
      ((2 * k - 3 : ℕ) : ℝ) * (ε * (P.α : ℝ)) := by
    have hnat_r : ((2 * k - 3 : ℕ) : ℝ) * (eulerPreimagesValSum P H : ℝ) <
        3 * (M₀ : ℝ) * (P.α : ℝ) := by exact_mod_cast hnat
    have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (show 0 < P.α by omega)
    calc ((2 * k - 3 : ℕ) : ℝ) * (eulerPreimagesValSum P H : ℝ)
        < (3 * (M₀ : ℝ)) * (P.α : ℝ) := hnat_r
      _ < (ε * ((2 * k - 3 : ℕ) : ℝ)) * (P.α : ℝ) := mul_lt_mul_of_pos_right h3M_lt hα_pos
      _ = ((2 * k - 3 : ℕ) : ℝ) * (ε * (P.α : ℝ)) := by ring
  exact lt_of_mul_lt_mul_left hreal (Nat.cast_nonneg _)

private theorem high_min_indeg_bounded_val_false_lbzpsz (hJ : JointRadicalBoundStmt)
    {M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    ∃ D_star : ℕ,
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.m < P.p ^ P.α →
        266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 →
        (eulerPreimagesSqfreeS P).Nonempty →
        (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
        (∀ w ∈ eulerPreimagesSqfreeS P, D_star ≤ (lockBInNeighbors P {w}).card) → False := by
  let k : ℕ := 2 * M₀ + 2
  have hk2 : 2 ≤ k := by omega
  obtain ⟨D_k, P_k, hcol⟩ := kstar_global_collapse_lbzpsz hJ hk2
  let P₀ : ℕ := max 5 P_k
  obtain ⟨α₁, _, hsmall⟩ := lockB_small_p_card_sublinear_pure_nat P₀ (le_max_left 5 P_k)
    (γ := 1 / (2 * (M₀ : ℝ))) (by positivity)
  let D_star : ℕ := max (D_k + k) (max α₁ 200)
  refine ⟨D_star, fun n hodd P hα5 hm_lt hdom hne hM hmin_deg ↦ ?_⟩
  set S1 := eulerPreimagesSqfreeS P
  set V := eulerPreimagesValSum P S1
  obtain ⟨hV_eq, hV_le_α⟩ := sqfreeS_val_sum_eq_lbzpsz P S1 (Finset.Subset.refl _)
  have hcard_le_V : S1.card ≤ V := by
    change S1.card ≤ eulerPreimagesValSum P S1
    rw [hV_eq]
    have hsum_le : ∑ _q ∈ S1, (1 : ℕ) ≤ ∑ q ∈ S1, (q ^ 2 + q + 1).factorization P.p :=
      Finset.sum_le_sum fun q hq ↦ (sqfreeS_mem_props_lbzpsz hodd P hq).2.2.2.2.2
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hsum_le
  have hD_le_card : D_star ≤ S1.card := by
    obtain ⟨w₀, hw₀⟩ := hne
    exact le_trans (hmin_deg w₀ hw₀) (Finset.card_le_card (Finset.filter_subset _ _))
  have hD_le_α : D_star ≤ P.α := le_trans (le_trans hD_le_card hcard_le_V) hV_le_α
  have hα200 : 200 ≤ P.α := le_trans (le_trans (le_max_right α₁ 200) (le_max_right _ _)) hD_le_α
  have hV_le_M : V ≤ M₀ * S1.card := by
    change eulerPreimagesValSum P S1 ≤ M₀ * S1.card
    rw [hV_eq]
    have hsum_le : ∑ q ∈ S1, (q ^ 2 + q + 1).factorization P.p ≤ ∑ _q ∈ S1, M₀ :=
      Finset.sum_le_sum fun q hq ↦ hM q hq
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum_le
  have h2V_lt_α : 2 * V < P.α := by
    by_cases hp_gt : P_k < P.p
    · have hcol_H := hcol n hodd P hα5 hm_lt hp_gt
      have hH_eq : S1.filter (fun w ↦ D_k + k ≤ (lockBInNeighbors P {w}).card) = S1 :=
        Finset.filter_true_of_mem fun w hw ↦ le_trans (le_max_left _ _) (hmin_deg w hw)
      change 2 * eulerPreimagesValSum P (S1.filter (fun w ↦ D_k + k ≤ (lockBInNeighbors P {w}).card)) +
        (2 * k - 3) * (S1.filter (fun w ↦ D_k + k ≤ (lockBInNeighbors P {w}).card)).card < 3 * P.α at hcol_H
      rw [hH_eq] at hcol_H
      have h2k3 : 2 * k - 3 = 4 * M₀ + 1 := by dsimp only [k]; omega
      rw [h2k3] at hcol_H
      have hmul : 6 * M₀ * V < 3 * M₀ * P.α := calc
        6 * M₀ * V = 2 * M₀ * V + 4 * M₀ * V := by ring
        _ ≤ 2 * M₀ * V + (4 * M₀ + 1) * V := Nat.add_le_add_left (Nat.mul_le_mul_right V (by omega)) _
        _ ≤ 2 * M₀ * V + (4 * M₀ + 1) * (M₀ * S1.card) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hV_le_M) _
        _ = M₀ * (2 * V + (4 * M₀ + 1) * S1.card) := by ring
        _ < M₀ * (3 * P.α) := Nat.mul_lt_mul_of_pos_left hcol_H (by omega)
        _ = 3 * M₀ * P.α := by ring
      exact Nat.lt_of_mul_lt_mul_left (a := 3 * M₀) (by linarith)
    · push Not at hp_gt
      have hα_ge1 : α₁ ≤ P.α := le_trans (le_trans (le_max_left α₁ 200) (le_max_right _ _)) hD_le_α
      have hsub := hsmall n hodd P (le_trans hp_gt (le_max_right 5 P_k)) hα_ge1
      have hM_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hV_r : (V : ℝ) ≤ (M₀ : ℝ) * (S1.card : ℝ) := by exact_mod_cast hV_le_M
      have h2V_r : 2 * (V : ℝ) < (P.α : ℝ) := by
        have h1 : (M₀ : ℝ) * (S1.card : ℝ) < (M₀ : ℝ) * ((1 / (2 * (M₀ : ℝ))) * (P.α : ℝ)) :=
          mul_lt_mul_of_pos_left hsub hM_pos
        have h2 : (M₀ : ℝ) * ((1 / (2 * (M₀ : ℝ))) * (P.α : ℝ)) = (P.α : ℝ) / 2 := by
          field_simp
        linarith
      exact_mod_cast h2V_r
  omega

/-- **Theorem 4 (`lockB_kstar_zero_poly_jrb_and_high_indeg_collapse`, `JointRadicalBoundStmt`, ZERO `Poly`!)**:
Master zero-`Poly` `k`-star theorem combining:
- **(a)** `k`-star zero-`Poly` JRB for every `k ≥ 1`, `η > 0`;
- **(b)** global `k`-star collapse `2 * V(H_k) + (2 * k - 3) * |H_k| < 3 * α` (`η = 1 / 18`);
- **(c)** 0-`Poly` bounded-valuation high-in-degree annihilation `V(H_D) < ε * α`;
- **(d)** 0-`Poly` direct `→ False` kill for bounded-valuation × high-min-in-degree Lock B OPNs
  (general Lock B, `ResLockBNot3`, and `ResLockBAlphaGe17`). -/
theorem lockB_kstar_zero_poly_jrb_and_high_indeg_collapse (hJ : JointRadicalBoundStmt) :
    (∀ (k : ℕ), 1 ≤ k → ∀ (η : ℝ), 0 < η →
      ∃ D_k P_k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
        ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
          5 ≤ P.α → P.m < P.p ^ P.α → P_k < P.p →
          ∀ w ∈ eulerPreimagesSqfreeS P,
            ∀ T : Finset ℕ, T ⊆ lockBInNeighbors P {w} → D_k + k ≤ T.card →
              ∃ r : Fin k → ℕ, Function.Injective r ∧ (∀ i, r i ∈ T) ∧
                let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
                (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
                  C_k * (w : ℝ) ^ (1 + 3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η) ∧
                (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
                  2 * C_k * (w : ℝ) ^ (1 + 9 * η)) ∧
    (∀ (k : ℕ), 2 ≤ k →
      ∃ D_k P_k : ℕ,
        ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
          5 ≤ P.α → P.m < P.p ^ P.α → P_k < P.p →
          let H_k := (eulerPreimagesSqfreeS P).filter
            (fun w ↦ D_k + k ≤ (lockBInNeighbors P {w}).card)
          2 * eulerPreimagesValSum P H_k + (2 * k - 3) * H_k.card < 3 * P.α) ∧
    (∀ (M₀ : ℕ), 1 ≤ M₀ → ∀ (ε : ℝ), 0 < ε →
      ∃ D P_exc : ℕ,
        ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
          5 ≤ P.α → P.m < P.p ^ P.α → P_exc < P.p →
          (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
          (eulerPreimagesValSum P
            ((eulerPreimagesSqfreeS P).filter (fun w ↦ D ≤ (lockBInNeighbors P {w}).card)) : ℝ) <
            ε * (P.α : ℝ)) ∧
    (∀ (M₀ : ℕ), 1 ≤ M₀ →
      ∃ D_star : ℕ,
        (∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
          5 ≤ P.α → P.m < P.p ^ P.α →
          266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 →
          (eulerPreimagesSqfreeS P).Nonempty →
          (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
          (∀ w ∈ eulerPreimagesSqfreeS P, D_star ≤ (lockBInNeighbors P {w}).card) → False) ∧
        (∀ {a b R S n : ℕ}, Odd n → ∀ (P : OddPerfectParams n),
          ResLockBNot3 a b R S n P →
          (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
          (∀ w ∈ eulerPreimagesSqfreeS P, D_star ≤ (lockBInNeighbors P {w}).card) → False) ∧
        (∀ {a b R S n : ℕ}, Odd n → ∀ (P : OddPerfectParams n),
          ResLockBAlphaGe17 a b R S n P →
          (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
          (∀ w ∈ eulerPreimagesSqfreeS P, D_star ≤ (lockBInNeighbors P {w}).card) → False)) := by
  refine ⟨fun k hk η hη ↦ kstar_zero_poly_jrb_lbzpsz hJ hk hη,
    fun k hk ↦ kstar_global_collapse_lbzpsz hJ hk,
    fun M₀ hM₀ ε hε ↦ bounded_val_high_indeg_annih_lbzpsz hJ hM₀ hε,
    fun M₀ hM₀ ↦ ?_⟩
  obtain ⟨D_star, hgen⟩ := high_min_indeg_bounded_val_false_lbzpsz hJ hM₀
  refine ⟨D_star, hgen, ?_, ?_⟩
  · intro _ _ _ _ n hodd P hB hM hdeg
    exact hgen n hodd P (by have := hB.hα9; omega) hB.hm_lt hB.hdom.2.1
      (Finset.card_pos.mp (by have := hB.hdom.2.2.2.1; omega)) hM hdeg
  · intro _ _ _ _ n hodd P hB hM hdeg
    exact hgen n hodd P (by have := hB.hα17; omega) hB.hm_lt hB.hp_mod12_dom.2.2.2.2.2.1
      (Finset.card_pos.mp (by have := hB.hp_mod12_dom.2.2.1; omega)) hM hdeg

/-! ### Block 5 — Zero-`Poly` `k = 2` Bad Cofactor Edges: Bounded In-Degree AND Out-Degree -/

/-- **Theorem 5 (`lockB_k2_bad_edges_bounded_deg_zero_poly`, `JointRadicalBoundStmt`, ZERO `Poly`!)**:
For every `η > 0`, there exist `D₂, P₂ : ℕ` and `C₂ > 0` such that for every Lock B OPN with
`P₂ < P.p`, the set of bad cofactor edges `(r, w) ∈ S₁ × S₁` (`r ∣ lockBCofactor P w`) violating
`2 * (P.p : ℝ) ^ (v w + v r - 1) < C₂ * (w : ℝ) ^ (1 + 3 * η) * (r : ℝ) ^ (3 * η)` has BOTH
max in-degree `≤ D₂` AND max out-degree `≤ D₂`. -/
theorem lockB_k2_bad_edges_bounded_deg_zero_poly (hJ : JointRadicalBoundStmt)
    {η : ℝ} (hη : 0 < η) :
    ∃ D₂ P₂ : ℕ, ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → P₂ < P.p →
        let S1 := eulerPreimagesSqfreeS P
        let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
        let E_bad : Finset (ℕ × ℕ) :=
          (S1 ×ˢ S1).filter (fun e ↦
            e.1 ∣ lockBCofactor P e.2 ∧
            ¬ (2 * (P.p : ℝ) ^ (v e.2 + v e.1 - 1) <
              C₂ * (e.2 : ℝ) ^ (1 + 3 * η) * (e.1 : ℝ) ^ (3 * η)))
        (∀ w ∈ S1, (S1.filter (fun r ↦ (r, w) ∈ E_bad)).card ≤ D₂) ∧
        (∀ r ∈ S1, (S1.filter (fun w ↦ (r, w) ∈ E_bad)).card ≤ D₂) := by
  classical
  obtain ⟨Poly, C₂, hPoly, hC₂, hk2⟩ := lockB_k2_edge_jrb hJ η hη
  let Poly_swap : MvPolynomial (Fin 2) ℚ := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) Poly
  have hPoly_swap_ne0 : Poly_swap ≠ 0 := by
    intro h0
    apply hPoly
    exact (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).injective
      (by rw [_root_.map_zero]; exact h0)
  have hPoly_swap_deg : Poly_swap.totalDegree ≤ Poly.totalDegree :=
    MvPolynomial.totalDegree_rename_le _ Poly
  obtain ⟨X_in, hX_in⟩ := mvPolynomial_eval_first_inv_ne_zero_of_gt 1 Poly hPoly
  obtain ⟨X_out, hX_out⟩ := mvPolynomial_eval_first_inv_ne_zero_of_gt 1 Poly_swap hPoly_swap_ne0
  let D₂ : ℕ := Poly.totalDegree
  let P₂ : ℕ := max (X_in ^ 2 + X_in + 1) (X_out ^ 2 + X_out + 1)
  refine ⟨D₂, P₂, C₂, hC₂, fun n hodd P _ hp_gt ↦ ?_⟩
  intro S1 v E_bad
  have hbad_zero : ∀ r w : ℕ, (r, w) ∈ E_bad →
      MvPolynomial.aeval
        (fun idx : Fin 2 ↦ match idx with
          | 0 => (1 : ℚ) / (w : ℚ) ^ 3
          | 1 => (1 : ℚ) / (r : ℚ) ^ 3) Poly = 0 := by
    intro r w hmem
    obtain ⟨hrw, hr_dvd, hviol⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hrS, hwS⟩ := Finset.mem_product.mp hrw
    have hne_rw : w ≠ r := by
      intro heq
      subst heq
      have hwp := (sqfreeS_mem_props_lbzpsz hodd P hwS).1
      have htw_eq : P.p ^ v w * lockBCofactor P w = w ^ 2 + w + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
      have hw_dvd_phi : w ∣ w ^ 2 + w + 1 := htw_eq ▸ dvd_mul_of_dvd_right hr_dvd _
      have hw_dvd_1 : w ∣ 1 := (Nat.dvd_add_right ⟨w + 1, by ring⟩).mp hw_dvd_phi
      exact hwp.not_dvd_one hw_dvd_1
    by_contra hne0
    have hbound := (hk2 n hodd P w r hwS hrS hne_rw hr_dvd hne0).1
    exact hviol (by linarith)
  constructor
  · intro w hwS
    have hwp_dvd := (sqfreeS_mem_props_lbzpsz hodd P hwS).2.2.2.2.1
    have hXin_lt : X_in < w ^ 3 := lt_of_lt_of_le
      (gt_of_phi3_gt_lbzpsz (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hp_gt)
        (Nat.le_of_dvd (by positivity) hwp_dvd)))
      (Nat.le_self_pow (by decide : 3 ≠ 0) w)
    obtain ⟨hPw_ne0, hPw_deg⟩ := hX_in (w ^ 3) hXin_lt
    let S_in := S1.filter (fun r ↦ (r, w) ∈ E_bad)
    have hpr_in : ∀ r ∈ S_in, r.Prime := fun r hr ↦
      (sqfreeS_mem_props_lbzpsz hodd P (Finset.mem_filter.mp hr).1).1
    refine (card_le_totalDegree_of_aeval_zero_lbzpsz hPw_ne0
      (inv_cube_injOn_primes_lbzpsz S_in hpr_in) fun r hr ↦ ?_).trans hPw_deg
    rw [mvPolyEvalFirst_aeval]
    have hfun : Fin.cons (((w ^ 3 : ℕ) : ℚ)⁻¹) (fun _ : Fin 1 ↦ (1 : ℚ) / (r : ℚ) ^ 3) =
        (fun idx : Fin 2 ↦ match idx with
          | 0 => (1 : ℚ) / (w : ℚ) ^ 3
          | 1 => (1 : ℚ) / (r : ℚ) ^ 3) := by
      funext idx; refine Fin.cases ?_ (fun j ↦ ?_) idx
      · rw [Fin.cons_zero, Nat.cast_pow, one_div]
      · fin_cases j; rw [Fin.cons_succ]; rfl
    rw [hfun]
    exact hbad_zero r w (Finset.mem_filter.mp hr).2
  · intro r hrS
    have hrp_dvd := (sqfreeS_mem_props_lbzpsz hodd P hrS).2.2.2.2.1
    have hXout_lt : X_out < r ^ 3 := lt_of_lt_of_le
      (gt_of_phi3_gt_lbzpsz (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hp_gt)
        (Nat.le_of_dvd (by positivity) hrp_dvd)))
      (Nat.le_self_pow (by decide : 3 ≠ 0) r)
    obtain ⟨hPr_ne0, hPr_deg⟩ := hX_out (r ^ 3) hXout_lt
    let S_out := S1.filter (fun w ↦ (r, w) ∈ E_bad)
    have hpr_out : ∀ w ∈ S_out, w.Prime := fun w hw ↦
      (sqfreeS_mem_props_lbzpsz hodd P (Finset.mem_filter.mp hw).1).1
    refine (card_le_totalDegree_of_aeval_zero_lbzpsz hPr_ne0
      (inv_cube_injOn_primes_lbzpsz S_out hpr_out) fun w hw ↦ ?_).trans (hPr_deg.trans hPoly_swap_deg)
    rw [mvPolyEvalFirst_aeval]
    dsimp only [Poly_swap]
    rw [MvPolynomial.aeval_rename]
    have hfun : (Fin.cons (((r ^ 3 : ℕ) : ℚ)⁻¹) (fun _ : Fin 1 ↦ (1 : ℚ) / (w : ℚ) ^ 3)) ∘
        Equiv.swap (0 : Fin 2) 1 =
        (fun idx : Fin 2 ↦ match idx with
          | 0 => (1 : ℚ) / (w : ℚ) ^ 3
          | 1 => (1 : ℚ) / (r : ℚ) ^ 3) := by
      funext idx; refine Fin.cases ?_ (fun j ↦ ?_) idx
      · simp only [Function.comp_apply, Equiv.swap_apply_left]; rfl
      · fin_cases j
        have h1 : ((⟨0, Nat.zero_lt_one⟩ : Fin 1).succ : Fin 2) = 1 := rfl
        simp only [Function.comp_apply]
        rw [h1, Equiv.swap_apply_right, Fin.cons_zero, Nat.cast_pow]
        exact (one_div ((r : ℚ) ^ 3)).symm
    rw [hfun]
    exact hbad_zero r w (Finset.mem_filter.mp hw).2

/-! ### Block 6 — Anti-Spoof & Concrete Schwartz–Zippel / `k`-Star Witness Certificate -/

/-- **Theorem 6 (`descartes_and_p1801_schwartz_zippel_lockB_filter`)**:
Anti-spoof (`descartesSpoof`, `p = 1801`), concrete `k = 1` star cofactor compression witness
`(p = 13, w = 61, r = 3)`, and concrete `mvPolyEvalFirst` non-vanishing witness. -/
theorem descartes_and_p1801_schwartz_zippel_lockB_filter :
    IsSpoofPerfect descartesSpoof ∧
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    (22021, 1) ∈ descartesSpoof ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    Nat.Prime 1801 ∧
    1801 % 12 = 1 ∧
    73 ^ 2 + 73 + 1 = 3 * 1801 ∧
    Nat.Prime 13 ∧
    13 % 12 = 1 ∧
    Nat.Prime 61 ∧
    Nat.Prime 3 ∧
    61 ^ 2 + 61 + 1 = 13 * 3 * 97 ∧
    3 ^ 2 + 3 + 1 = 13 ∧
    2 * radical ((61 - 1) * (61 ^ 2 + 61 + 1) * 61 ^ 3 * ((3 - 1) * (3 ^ 2 + 3 + 1) * 3 ^ 3)) * 13 <
      61 ^ 4 * 3 ^ 3 ∧
    mvPolyEvalFirst ((2 : ℚ)⁻¹)
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (1 : ℚ)) ≠ 0 := by
  have hrad_le :
      radical ((61 - 1) * (61 ^ 2 + 61 + 1) * 61 ^ 3 * ((3 - 1) * (3 ^ 2 + 3 + 1) * 3 ^ 3)) ≤
      2 * 3 * 5 * 13 * 61 * 97 := by
    have hfac : (61 - 1) * (61 ^ 2 + 61 + 1) * 61 ^ 3 * ((3 - 1) * (3 ^ 2 + 3 + 1) * 3 ^ 3) =
        2 ^ 3 * 3 ^ 5 * 5 * 13 ^ 2 * 61 ^ 3 * 97 := by norm_num
    rw [hfac]
    refine radical_le_of_primeFactors_dvd (by decide) fun q hq ↦ ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp hqd with h1 | h97
    · rcases hqp.dvd_mul.mp h1 with h2 | h61
      · rcases hqp.dvd_mul.mp h2 with h3 | h13
        · rcases hqp.dvd_mul.mp h3 with h4 | h5
          · rcases hqp.dvd_mul.mp h4 with h2p | h3p
            · exact dvd_trans (hqp.dvd_of_dvd_pow h2p) (by decide)
            · exact dvd_trans (hqp.dvd_of_dvd_pow h3p) (by decide)
          · exact dvd_trans h5 (by decide)
        · exact dvd_trans (hqp.dvd_of_dvd_pow h13) (by decide)
      · exact dvd_trans (hqp.dvd_of_dvd_pow h61) (by decide)
    · exact dvd_trans h97 (by decide)
  have hcomp :
      2 * radical ((61 - 1) * (61 ^ 2 + 61 + 1) * 61 ^ 3 * ((3 - 1) * (3 ^ 2 + 3 + 1) * 3 ^ 3)) * 13 <
      61 ^ 4 * 3 ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right 13 (Nat.mul_le_mul_left 2 hrad_le)) (by norm_num)
  have hspec : mvPolyEvalFirst ((2 : ℚ)⁻¹)
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (1 : ℚ)) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.aeval (fun _ : Fin 1 ↦ (0 : ℚ))) h0
    rw [mvPolyEvalFirst_aeval, _root_.map_zero, map_sub, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hev
    simp only [Fin.cons_zero, Algebra.algebraMap_self, RingHom.id_apply] at hev
    norm_num at hev
  exact ⟨descartesSpoof_isSpoofPerfect, by decide, by decide, by norm_num,
    descartesSpoof_true_radical_eq_and_not_perfect.2,
    by norm_num, by decide, by decide,
    by norm_num, by decide, by norm_num, by norm_num, by decide, by decide,
    hcomp, hspec⟩

end Strategy.Proofs
