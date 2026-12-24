module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockCJointRadical
public import Strategy.Proofs.LockCEoOneCore
public import Strategy.Proofs.LockCEoOneOmegaThreeB5Complete
public import Strategy.Proofs.LockCOmegaThreeEoFourAllQ0Complete
public import Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2
public import Strategy.Proofs.LockCOmegaGeThreeDeep
public import Strategy.Proofs.LockCOmegaGeThreeTight
public import Strategy.Proofs.SmallEulerPowerBounds

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lock C Dimension-3 Polynomial Vanishing (`Poly = 0`), White-Box No-Go, and Algebraic Classification

Formalizes the Horizon 2 breakthrough analyzing the exceptional hypersurface `Poly = 0` of
`Assumptions.JointRadicalBoundStmt` in dimension `k = 3` (`ω(P.index) = 3`):

- **Block 0**: multivariate zero criterion on reciprocal lattices (`{1 / r_i | r_i ≥ 2}`),
  geometric sum identities, and prime-power lower bounds.
- **Block 1 (`Theorems C1 & C2`)**: white-box forced vanishing no-go theorems showing that
  **every** valid witness `(P, C)` of `JointRadicalBoundStmt` MUST vanish on cyclotomic
  surfaces (`Φ₃`, `Φ₆`, `α = 5`), power/diagonal curves, `descartesSpoof` `(1/27, 1/343, 1/2197)`,
  and the cross-ratio surface `(x₀, x₁, (1 - x₀) / (1 - x₁))`, while all 8 flips of the cross-ratio
  surface are empty on distinct odd prime powers.
- **Block 2 (`Theorems B1, B2, B3`)**: complete classification of binomials (100% unconditional),
  trinomials (including `0 Poly` OPN closure of the elliptic cubic via `T17-B`), and affine
  hyperplanes (under `EffectiveABCConjectureStmt` alone, zero `FourTermABC`).
- **Block 3 (`Theorems A & D`)**: coordinate-fixing elimination (`0 Poly` for `e₀ ≠ 2 ∨ i = i₀`;
  `Fin 2` reduction for `e₀ = 2`), defeat of `jointRadicalBound_blackbox_adversarial_vanishing`,
  and complete `0 Poly` OPN closure of the forced `Φ₃` hypersurface under `EffectiveABC` alone.
- **Block 4**: `100% ℕ`/`ℤ` anti-spoof algebraic filter (`Q_{Φ₃}`, `Q_{SG}`, `Q_{twin}`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Algebraic & Arithmetic Helpers -/

/-- If a univariate polynomial `g ∈ ℚ[X]` vanishes on `{u m | m ≥ m₀}` for an injective
sequence `u : ℕ → ℚ`, then `g = 0`. -/
theorem polynomial_eq_zero_of_injective_roots (g : Polynomial ℚ) (u : ℕ → ℚ)
    (hu : Function.Injective u) (m₀ : ℕ) (hroot : ∀ m, m₀ ≤ m → g.eval (u m) = 0) :
    g = 0 := by
  classical
  by_contra hg
  let N : ℕ := g.roots.toFinset.card + 1
  let f : ℕ → ℚ := fun j ↦ u (m₀ + j)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have h1 : m₀ + a = m₀ + b := hu hab
    omega
  let S : Finset ℚ := (Finset.range N).image f
  have hS_sub : S ⊆ g.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr (hroot (m₀ + j) (by omega)))
  have hcard_le : S.card ≤ g.roots.toFinset.card := Finset.card_le_card hS_sub
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  omega

private theorem eval_map_finSuccEquiv_pvd {k : ℕ} (Q : MvPolynomial (Fin (k + 1)) ℚ)
    (t : ℚ) (x : Fin k → ℚ) :
    ((MvPolynomial.finSuccEquiv ℚ k Q).map (MvPolynomial.aeval x).toRingHom).eval t =
      MvPolynomial.aeval (Fin.cons t x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.finSuccEquiv_apply, Polynomial.eval_C]
  | add f g hf hg =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hf]
    congr 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

/-- **Reciprocal-lattice zero criterion**: if `Q : MvPolynomial (Fin k) ℚ` vanishes at
`fun i ↦ 1 / (r i : ℚ)` for all `r : Fin k → ℕ` with `∀ i, 2 ≤ r i`, then `Q = 0`. -/
theorem mvPolynomial_eq_zero_of_aeval_inv_nat_ge_two {k : ℕ}
    (Q : MvPolynomial (Fin k) ℚ)
    (hvan : ∀ r : Fin k → ℕ, (∀ i, 2 ≤ r i) →
      MvPolynomial.aeval (fun i ↦ (1 : ℚ) / (r i : ℚ)) Q = 0) :
    Q = 0 := by
  induction k with
  | zero =>
    have h0 := hvan (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    have hQ : MvPolynomial.C (Q.coeff 0) = Q := by
      simpa using (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).symm_apply_apply Q
    rw [← hQ] at h0 ⊢
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
    rw [h0, _root_.map_zero]
  | succ k ih =>
    let e := MvPolynomial.finSuccEquiv ℚ k
    let f : Polynomial (MvPolynomial (Fin k) ℚ) := e Q
    suffices hf0 : f = 0 by
      exact e.injective (by rw [_root_.map_zero]; exact hf0)
    refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun d ↦ ?_)
    have hd0 : (0 : Polynomial (MvPolynomial (Fin k) ℚ)).coeff d = 0 := Polynomial.coeff_zero d
    change f.coeff d = (0 : Polynomial (MvPolynomial (Fin k) ℚ)).coeff d
    rw [hd0]
    refine ih (f.coeff d) fun r hr ↦ ?_
    let x : Fin k → ℚ := fun i ↦ (1 : ℚ) / (r i : ℚ)
    let g : Polynomial ℚ := f.map (MvPolynomial.aeval x).toRingHom
    have hg0 : g = 0 := by
      refine polynomial_eq_zero_of_injective_roots g (fun m ↦ (1 : ℚ) / ((m + 2 : ℕ) : ℚ))
        (fun a b hab ↦ ?_) 0 (fun m _ ↦ ?_)
      · have ha : ((a + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have hb : ((b + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have h1 : ((a + 2 : ℕ) : ℚ) = ((b + 2 : ℕ) : ℚ) := by
          field_simp [ha, hb] at hab
          linarith
        have h2 : a + 2 = b + 2 := Nat.cast_injective h1
        omega
      · have heval : g.eval ((1 : ℚ) / ((m + 2 : ℕ) : ℚ)) =
            MvPolynomial.aeval (Fin.cons ((1 : ℚ) / ((m + 2 : ℕ) : ℚ)) x) Q :=
          eval_map_finSuccEquiv_pvd Q _ x
        rw [heval]
        let r' : Fin (k + 1) → ℕ := Fin.cons (m + 2) r
        have hr' : ∀ i : Fin (k + 1), 2 ≤ r' i := by
          intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp only [r', Fin.cons_zero]; omega
          · exact hr j
        have hfun : Fin.cons ((1 : ℚ) / ((m + 2 : ℕ) : ℚ)) x =
            fun i : Fin (k + 1) ↦ (1 : ℚ) / (r' i : ℚ) := by
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [r']
          · simp [r', x]
        rw [hfun]
        exact hvan r' hr'
    have hcoeff : g.coeff d = 0 := by rw [hg0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at hcoeff
    exact hcoeff

/-- Geometric sum identity in `ℕ` for `range a`: for `1 ≤ t`, `1 + (t - 1) * ∑_{s < a} t^s = t^a`. -/
theorem one_add_pred_mul_geom_sum_range {t : ℕ} (ht : 1 ≤ t) (a : ℕ) :
    1 + (t - 1) * ∑ s ∈ Finset.range a, t ^ s = t ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    zify [ht]
    ring

/-- Upper bound on a geometric sum in `ℕ`: for `2 ≤ t`, `∑_{s < a + 1} t^s < 2 * t^a`. -/
theorem geom_sum_lt_two_mul_pow {t : ℕ} (ht : 2 ≤ t) (a : ℕ) :
    ∑ s ∈ Finset.range (a + 1), t ^ s < 2 * t ^ a := by
  have h1 := one_add_pred_mul_geom_sum (by omega : 1 ≤ t) a
  have hmul : (t - 1) * ∑ s ∈ Finset.range (a + 1), t ^ s < (t - 1) * (2 * t ^ a) := by
    have hlt : (t - 1) * ∑ s ∈ Finset.range (a + 1), t ^ s < t ^ (a + 1) := by omega
    have ht_le : t ≤ (t - 1) * 2 := by omega
    calc
      (t - 1) * ∑ s ∈ Finset.range (a + 1), t ^ s < t ^ (a + 1) := hlt
      _ = t * t ^ a := pow_succ' t a
      _ ≤ ((t - 1) * 2) * t ^ a := Nat.mul_le_mul_right _ ht_le
      _ = (t - 1) * (2 * t ^ a) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Every odd prime power `q ^ (2 * e + 1)` with `1 ≤ e` is at least `27`. -/
theorem odd_prime_pow_ge_27 {q e : ℕ} (hq : q.Prime) (hq_odd : Odd q) (he : 1 ≤ e) :
    27 ≤ q ^ (2 * e + 1) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
  calc
    27 = 3 ^ 3 := by decide
    _ ≤ q ^ 3 := Nat.pow_le_pow_left hq3 3
    _ ≤ q ^ (2 * e + 1) := Nat.pow_le_pow_right hq.pos (by omega)

/-! ### Private helpers (`_pvd`) -/

private theorem radical_le_of_prime_dvd_pvd {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
        Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem prime_dvd_prod_iff_pvd {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem two_pow_rpow_gt_eventually_pvd {δ M : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → M < ((2 ^ m : ℕ) : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  set N : ℕ := max N₀ 1
  have hN_pos : 0 < N := by omega
  have h1N_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN_rpos]
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (M' ^ N)
  refine ⟨max m₁ 1, le_max_right _ _, fun m hm ↦ ?_⟩
  have hm_ge1 : 1 ≤ m := le_trans (le_max_right m₁ 1) hm
  have hm_ge_m1 : m₁ ≤ m := le_trans (le_max_left m₁ 1) hm
  have h2m_ge1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow m 2 (by decide)
  have h2m_gt_MN : M' ^ N < ((2 ^ m : ℕ) : ℝ) := by
    have hm_lt : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hm1_le : (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_m1
    linarith
  have hM'_lt : M' < ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
    refine lt_of_pow_lt_pow_left₀ N (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
    rw [← Real.rpow_natCast (((2 ^ m : ℕ) : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hcancel : (1 : ℝ) / (N : ℝ) * (N : ℕ) = 1 := by
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [hN_ne]
    rw [hcancel, Real.rpow_one]
    exact h2m_gt_MN
  have hmono : ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) ≤ ((2 ^ m : ℕ) : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le h2m_ge1 h1N_lt.le
  exact lt_of_le_of_lt (le_max_left M 1) (lt_of_lt_of_le hM'_lt hmono)

private theorem aeval_comp_pvd {k : ℕ} (f : Fin k → MvPolynomial (Fin k) ℚ)
    (y : Fin k → ℚ) (P : MvPolynomial (Fin k) ℚ) :
    MvPolynomial.aeval y (MvPolynomial.aeval f P) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval y (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private theorem eval_poly_aeval_pvd {k : ℕ} (f : Fin k → Polynomial ℚ) (t : ℚ)
    (P : MvPolynomial (Fin k) ℚ) :
    (MvPolynomial.aeval f P).eval t = MvPolynomial.aeval (fun i ↦ (f i).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private theorem two_pow_rat_injective_pvd : Function.Injective (fun m : ℕ ↦ ((2 ^ m : ℕ) : ℚ)) := by
  intro a b hab
  have hnat : 2 ^ a = 2 ^ b := Nat.cast_injective hab
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hnat

private theorem inv_two_pow_rat_injective_pvd :
    Function.Injective (fun m : ℕ ↦ (1 : ℚ) / ((2 ^ m : ℕ) : ℚ)) := by
  intro a b hab
  have ha : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : ((2 ^ b : ℕ) : ℚ) ≠ 0 := by positivity
  have h1 : ((2 ^ a : ℕ) : ℚ) = ((2 ^ b : ℕ) : ℚ) := by
    field_simp [ha, hb] at hab
    linarith
  exact two_pow_rat_injective_pvd h1

private theorem inv_three_pow_rat_injective_pvd :
    Function.Injective (fun n : ℕ ↦ (1 : ℚ) / ((3 ^ n : ℕ) : ℚ)) := by
  intro a b hab
  have ha : ((3 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : ((3 ^ b : ℕ) : ℚ) ≠ 0 := by positivity
  have h1 : ((3 ^ a : ℕ) : ℚ) = ((3 ^ b : ℕ) : ℚ) := by
    field_simp [ha, hb] at hab
    linarith
  have hnat : 3 ^ a = 3 ^ b := Nat.cast_injective h1
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) hnat

private theorem clear_two_denom_eval_pvd {k a b : ℕ}
    (P : MvPolynomial (Fin k) ℚ) {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (r : Fin k → ℕ) (Y : Polynomial ℚ)
    (D : ℕ) (hD : ∀ d ∈ P.support, d i₀ ≤ D ∧ d j₀ ≤ D) :
    let Φ : Polynomial ℚ :=
      ∑ d ∈ P.support,
        Polynomial.C
            (P.coeff d * ∏ l ∈ (Finset.univ.erase i₀).erase j₀, ((1 : ℚ) / (r l : ℚ)) ^ d l) *
          Polynomial.X ^ (a * (D - d i₀)) * Y ^ (b * (D - d j₀))
    ∀ t : ℚ, t ≠ 0 → Y.eval t ≠ 0 →
      let x : Fin k → ℚ := fun i ↦
        if i = i₀ then 1 / t ^ a else if i = j₀ then 1 / (Y.eval t) ^ b else 1 / (r i : ℚ)
      Φ.eval t = t ^ (a * D) * (Y.eval t) ^ (b * D) * MvPolynomial.aeval x P := by
  classical
  intro Φ t ht hy x
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  dsimp only [Φ]
  change Polynomial.evalRingHom t _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdi₀ : d i₀ ≤ D := (hD d hd).1
  have hdj₀ : d j₀ ≤ D := (hD d hd).2
  have hprod_split :
      ∏ i : Fin k, x i ^ d i =
        (1 / t ^ a) ^ d i₀ * (1 / (Y.eval t) ^ b) ^ d j₀ *
          ∏ l ∈ (Finset.univ.erase i₀).erase j₀, ((1 : ℚ) / (r l : ℚ)) ^ d l := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ d i) (Finset.mem_univ i₀)]
    have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ x i ^ d i) hj₀_mem]
    have hxi₀ : x i₀ = 1 / t ^ a := by simp [x]
    have hxj₀ : x j₀ = 1 / (Y.eval t) ^ b := by simp [x, hij.symm]
    rw [hxi₀, hxj₀, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hlj : l ≠ j₀ := (Finset.mem_erase.mp hl).1
    have hli : l ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    simp [x, hli, hlj]
  have ht_cancel : t ^ (a * D) * (1 / t ^ a) ^ d i₀ = t ^ (a * (D - d i₀)) := by
    rw [one_div, inv_pow, ← pow_mul]
    have hadd : a * (D - d i₀) + a * d i₀ = a * D := by
      rw [← mul_add, Nat.sub_add_cancel hdi₀]
    rw [← hadd, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
  have hy_cancel : (Y.eval t) ^ (b * D) * (1 / (Y.eval t) ^ b) ^ d j₀ =
      (Y.eval t) ^ (b * (D - d j₀)) := by
    rw [one_div, inv_pow, ← pow_mul]
    have hadd : b * (D - d j₀) + b * d j₀ = b * D := by
      rw [← mul_add, Nat.sub_add_cancel hdj₀]
    rw [← hadd, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy), mul_one]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hprod_split]
  calc
    P.coeff d * (∏ l ∈ (Finset.univ.erase i₀).erase j₀, ((1 : ℚ) / (r l : ℚ)) ^ d l) *
        t ^ (a * (D - d i₀)) * (Y.eval t) ^ (b * (D - d j₀))
        = (t ^ (a * (D - d i₀)) * (Y.eval t) ^ (b * (D - d j₀))) *
            (P.coeff d * ∏ l ∈ (Finset.univ.erase i₀).erase j₀, ((1 : ℚ) / (r l : ℚ)) ^ d l) := by
          ring
    _ = ((t ^ (a * D) * (1 / t ^ a) ^ d i₀) * ((Y.eval t) ^ (b * D) * (1 / (Y.eval t) ^ b) ^ d j₀)) *
          (P.coeff d * ∏ l ∈ (Finset.univ.erase i₀).erase j₀, ((1 : ℚ) / (r l : ℚ)) ^ d l) := by
          rw [ht_cancel, hy_cancel]
    _ = t ^ (a * D) * (Y.eval t) ^ (b * D) *
          (P.coeff d * ((1 / t ^ a) ^ d i₀ * (1 / (Y.eval t) ^ b) ^ d j₀ *
            ∏ l ∈ (Finset.univ.erase i₀).erase j₀, ((1 : ℚ) / (r l : ℚ)) ^ d l)) := by ring

private theorem lift_two_coords_from_inv_nat_pvd {k : ℕ}
    (P : MvPolynomial (Fin k) ℚ) {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (c₀ c₁ : ℚ)
    (hvan : ∀ r : Fin k → ℕ, (∀ i, 2 ≤ r i) →
      MvPolynomial.aeval
        (fun i ↦ if i = i₀ then c₀ else if i = j₀ then c₁ else (1 : ℚ) / (r i : ℚ)) P = 0)
    (x : Fin k → ℚ) (hx₀ : x i₀ = c₀) (hx₁ : x j₀ = c₁) :
    MvPolynomial.aeval x P = 0 := by
  let f : Fin k → MvPolynomial (Fin k) ℚ := fun i ↦
    if i = i₀ then MvPolynomial.C c₀ else if i = j₀ then MvPolynomial.C c₁ else MvPolynomial.X i
  let Q : MvPolynomial (Fin k) ℚ := MvPolynomial.aeval f P
  have hQ0 : Q = 0 := by
    refine mvPolynomial_eq_zero_of_aeval_inv_nat_ge_two Q fun r hr ↦ ?_
    dsimp only [Q]
    rw [aeval_comp_pvd]
    have hfun : (fun i ↦ MvPolynomial.aeval (fun l ↦ (1 : ℚ) / (r l : ℚ)) (f i)) =
        (fun i ↦ if i = i₀ then c₀ else if i = j₀ then c₁ else (1 : ℚ) / (r i : ℚ)) := by
      funext i
      dsimp only [f]
      split_ifs <;> simp
    rw [hfun]
    exact hvan r hr
  have hev : MvPolynomial.aeval x Q = 0 := by rw [hQ0, _root_.map_zero]
  dsimp only [Q] at hev
  rw [aeval_comp_pvd] at hev
  have hfunx : (fun i ↦ MvPolynomial.aeval x (f i)) = x := by
    funext i
    dsimp only [f]
    split_ifs with h1 h2
    · subst h1; simp [hx₀]
    · subst h2; simp [hx₁]
    · simp
  rwa [hfunx] at hev

/-! ### Block 1 — White-Box Forced Vanishing No-Go Theorems (`Theorems C1 & C2`) -/

/-- **[Theorem C1 — Forced cyclotomic vanishing]**:
For `2 ≤ k`, `2 ≤ a`, `2 ≤ b`, `0 < η < 1 / (a + b * (a - 1))`, EVERY valid witness `(P, C)` of
`JointRadicalBoundStmt` at `(k, η)` MUST vanish on the entire cyclotomic hypersurface
`x i₀ = 1 / t^a ∧ x j₀ = 1 / (∑_{s < a} t^s)^b` (`i₀ ≠ j₀`, `t ≠ 0`, `∑_{s < a} t^s ≠ 0`). -/
theorem jointRadicalBound_forced_cyclotomic_vanishing
    {k a b : ℕ} (_hk : 2 ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b)
    {η C : ℝ} (_hη0 : 0 < η) (hη_lt : η < 1 / ((a + b * (a - 1) : ℕ) : ℝ)) (hC : 0 < C)
    (P : MvPolynomial (Fin k) ℚ)
    (hbound : ∀ (A B c : Fin k → ℕ),
      (∀ i, 0 < A i) → (∀ i, 0 < B i) → (∀ i, A i + B i = c i) →
      (∀ i, Nat.Coprime (A i) (B i)) →
      MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P ≠ 0 →
      (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ))
    {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (x : Fin k → ℚ) (t : ℚ) (ht : t ≠ 0) (hy : ∑ s ∈ Finset.range a, t ^ s ≠ 0)
    (hx₀ : x i₀ = 1 / t ^ a) (hx₁ : x j₀ = 1 / (∑ s ∈ Finset.range a, t ^ s) ^ b) :
    MvPolynomial.aeval x P = 0 := by
  classical
  let Y : Polynomial ℚ := ∑ s ∈ Finset.range a, Polynomial.X ^ s
  have hY_eval : ∀ z : ℚ, Y.eval z = ∑ s ∈ Finset.range a, z ^ s := by
    intro z
    dsimp only [Y]
    change Polynomial.evalRingHom z _ = _
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
  refine lift_two_coords_from_inv_nat_pvd P hij (1 / t ^ a)
    (1 / (∑ s ∈ Finset.range a, t ^ s) ^ b) (fun r hr ↦ ?_) x hx₀ hx₁
  let D : ℕ := P.support.sup (fun d ↦ max (d i₀) (d j₀))
  have hD : ∀ d ∈ P.support, d i₀ ≤ D ∧ d j₀ ≤ D := fun d hd ↦ by
    have hle : max (d i₀) (d j₀) ≤ D := Finset.le_sup (f := fun d ↦ max (d i₀) (d j₀)) hd
    exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
  let Φ : Polynomial ℚ :=
    ∑ d ∈ P.support,
      Polynomial.C
          (P.coeff d * ∏ l ∈ (Finset.univ.erase i₀).erase j₀, ((1 : ℚ) / (r l : ℚ)) ^ d l) *
        Polynomial.X ^ (a * (D - d i₀)) * Y ^ (b * (D - d j₀))
  -- Fixed radical factor from coordinates outside `{i₀, j₀}`.
  let S_rest : Finset (Fin k) := (Finset.univ.erase i₀).erase j₀
  let R_fixed : ℕ := ∏ l ∈ S_rest, ((r l - 1) * r l)
  have hR_fixed_pos : 0 < R_fixed := Finset.prod_pos fun l _ ↦
    Nat.mul_pos (by have := hr l; omega) (by have := hr l; omega)
  let E : ℕ := a + b * (a - 1)
  have hE_ge4 : 4 ≤ E := by
    have h1 : 2 ≤ b * (a - 1) := by
      calc 2 = 2 * 1 := (mul_one 2).symm
        _ ≤ b * (a - 1) := Nat.mul_le_mul hb (by omega)
    dsimp only [E]; omega
  have hE_rpos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < (1 : ℝ) - (E : ℝ) * η := by
    have h1 : η * (E : ℝ) < 1 := (lt_div_iff₀ hE_rpos).mp hη_lt
    linarith
  have h1_sub_η_pos : 0 < 1 - η := by
    have h1 : (1 : ℝ) / (E : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ E)) hE_rpos.le
    linarith
  let K_const : ℝ := C * ((2 ^ (b + 3) * R_fixed : ℕ) : ℝ)
  obtain ⟨m₀, hm₀_ge1, hm₀_gt⟩ := two_pow_rpow_gt_eventually_pvd (M := K_const) hδ_pos
  have hΦ0 : Φ = 0 := by
    refine polynomial_eq_zero_of_injective_roots Φ (fun m ↦ ((2 ^ m : ℕ) : ℚ))
      two_pow_rat_injective_pvd m₀ fun m hm ↦ ?_
    have hm1 : 1 ≤ m := le_trans hm₀_ge1 hm
    set tm : ℕ := 2 ^ m
    have htm_ge2 : 2 ≤ tm := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
    set ym : ℕ := ∑ s ∈ Finset.range a, tm ^ s
    set wm : ℕ := ∑ s ∈ Finset.range (a - 1), tm ^ s
    set Zm : ℕ := ∑ s ∈ Finset.range b, ym ^ s
    have hym_eq : ym = 1 + tm * wm := by
      have ha1 : a = (a - 1) + 1 := by omega
      dsimp only [ym, wm]
      conv_lhs => rw [ha1, Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ pow_succ' tm s
    have hwm_pos : 0 < wm :=
      Finset.sum_pos (fun s _ ↦ pow_pos (by omega) s) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hym_ge2 : 2 ≤ ym := by rw [hym_eq]; nlinarith
    have hZm_pos : 0 < Zm :=
      Finset.sum_pos (fun s _ ↦ pow_pos (by omega) s) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hA_eq : 1 + (tm - 1) * ym = tm ^ a := one_add_pred_mul_geom_sum_range (by omega) a
    have hB_eq : 1 + (ym - 1) * Zm = ym ^ b := one_add_pred_mul_geom_sum_range (by omega) b
    let A : Fin k → ℕ := fun _ ↦ 1
    let B : Fin k → ℕ := fun i ↦
      if i = i₀ then (tm - 1) * ym else if i = j₀ then (ym - 1) * Zm else r i - 1
    let c : Fin k → ℕ := fun i ↦
      if i = i₀ then tm ^ a else if i = j₀ then ym ^ b else r i
    have hA_pos : ∀ i, 0 < A i := fun _ ↦ Nat.zero_lt_one
    have hB_pos : ∀ i, 0 < B i := fun i ↦ by
      dsimp only [B]
      split_ifs
      · exact Nat.mul_pos (by omega) (by omega)
      · exact Nat.mul_pos (by omega) hZm_pos
      · have := hr i; omega
    have hABc : ∀ i, A i + B i = c i := fun i ↦ by
      dsimp only [A, B, c]
      split_ifs
      · exact hA_eq
      · exact hB_eq
      · have := hr i; omega
    have hcop : ∀ i, Nat.Coprime (A i) (B i) := fun _ ↦ Nat.coprime_one_left _
    have hvan_m : MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P = 0 := by
      by_contra hne
      have hJ := hbound A B c hA_pos hB_pos hABc hcop hne
      -- Lower bound on `∏ c i`: `tm ^ E ≤ ∏ c i`.
      have hprod_c_ge : tm ^ E ≤ ∏ i : Fin k, c i := by
        rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i₀)]
        have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) c hj₀_mem]
        have hci₀ : c i₀ = tm ^ a := by simp [c]
        have hcj₀ : c j₀ = ym ^ b := by simp [c, hij.symm]
        have hrest_ge1 : 1 ≤ ∏ l ∈ S_rest, c l := Finset.one_le_prod fun l _ ↦ by
          dsimp only [c]; split_ifs
          · exact Nat.one_le_pow _ _ (by omega)
          · exact Nat.one_le_pow _ _ (by omega)
          · have := hr l; omega
        have hym_ge : tm ^ (a - 1) ≤ ym := by
          dsimp only [ym]
          have hmem : a - 1 ∈ Finset.range a := Finset.mem_range.mpr (by omega)
          exact Finset.single_le_sum (f := fun s ↦ tm ^ s) (fun _ _ ↦ Nat.zero_le _) hmem
        have hymb_ge : tm ^ (b * (a - 1)) ≤ ym ^ b := by
          rw [mul_comm, pow_mul]
          exact Nat.pow_le_pow_left hym_ge b
        rw [hci₀, hcj₀]
        calc
          tm ^ E = tm ^ a * tm ^ (b * (a - 1)) * 1 := by
              dsimp only [E]; rw [mul_one, pow_add]
          _ ≤ tm ^ a * ym ^ b * ∏ l ∈ S_rest, c l :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hymb_ge) hrest_ge1
          _ = tm ^ a * (ym ^ b * ∏ l ∈ S_rest, c l) := by ring
      -- Upper bound on `radical (∏ A i * B i * c i)`.
      let M_rad : ℕ := 2 * (tm - 1) * ym * wm * Zm * R_fixed
      have hM_rad_pos : 0 < M_rad :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
          (by omega)) hwm_pos) hZm_pos) hR_fixed_pos
      have hrad_le_M : radical (∏ i : Fin k, A i * B i * c i) ≤ M_rad := by
        refine radical_le_of_prime_dvd_pvd hM_rad_pos fun p hp hpdvd ↦ ?_
        obtain ⟨i, -, hp_i⟩ := (prime_dvd_prod_iff_pvd Finset.univ _ hp).mp hpdvd
        dsimp only [A, B, c] at hp_i
        rw [one_mul] at hp_i
        by_cases hi : i = i₀
        · simp only [hi, ↓reduceIte] at hp_i
          rcases hp.dvd_mul.mp hp_i with hpB | hpC
          · rcases hp.dvd_mul.mp hpB with hp1 | hp2
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1 2) ym) wm) Zm) R_fixed
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right hp2 _) wm) Zm) R_fixed
          · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (by rwa [← pow_mul] at hpC)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) ym) wm) Zm) R_fixed
        · by_cases hj : i = j₀
          · subst hj
            simp only [hij.symm, ↓reduceIte] at hp_i
            rcases hp.dvd_mul.mp hp_i with hpB | hpC
            · rcases hp.dvd_mul.mp hpB with hpy1 | hpZ
              · have hsub : ym - 1 = tm * wm := by omega
                rw [hsub] at hpy1
                rcases hp.dvd_mul.mp hpy1 with hptm | hpwm
                · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hptm
                  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) ym) wm) Zm) R_fixed
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpwm _) Zm) R_fixed
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpZ _) R_fixed
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpC) _) wm) Zm) R_fixed
          · simp only [hi, hj, ↓reduceIte] at hp_i
            have hi_mem : i ∈ S_rest :=
              Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
            exact dvd_mul_of_dvd_right
              (dvd_trans hp_i (Finset.dvd_prod_of_mem (fun l ↦ (r l - 1) * r l) hi_mem)) _
      have hM_rad_le : M_rad ≤ 2 ^ (b + 3) * R_fixed * tm ^ (E - 1) := by
        have hym_lt : ym < 2 * tm ^ (a - 1) := by
          have ha1 : (a - 1) + 1 = a := by omega
          simpa only [ha1] using geom_sum_lt_two_mul_pow htm_ge2 (a - 1)
        have hwm_lt : wm < 2 * tm ^ (a - 2) := by
          have ha2 : (a - 2) + 1 = a - 1 := by omega
          simpa only [ha2] using geom_sum_lt_two_mul_pow htm_ge2 (a - 2)
        have hZm_lt : Zm < 2 ^ b * tm ^ ((a - 1) * (b - 1)) := by
          have hb1 : (b - 1) + 1 = b := by omega
          have h1 : Zm < 2 * ym ^ (b - 1) := by
            simpa only [hb1] using geom_sum_lt_two_mul_pow hym_ge2 (b - 1)
          have h2 : ym ^ (b - 1) ≤ (2 * tm ^ (a - 1)) ^ (b - 1) :=
            Nat.pow_le_pow_left hym_lt.le (b - 1)
          have h3 : 2 * (2 * tm ^ (a - 1)) ^ (b - 1) = 2 ^ b * tm ^ ((a - 1) * (b - 1)) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ', show (b - 1) + 1 = b by omega]
          exact lt_of_lt_of_le h1 (h3 ▸ Nat.mul_le_mul_left 2 h2)
        have hexp_eq : 1 + (a - 1) + (a - 2) + (a - 1) * (b - 1) = E - 1 := by
          dsimp only [E]
          zify [show 1 ≤ a by omega, show 2 ≤ a by omega, show 1 ≤ b by omega,
            show 1 ≤ a + b * (a - 1) by omega]
          ring
        have htm1_le : tm - 1 ≤ tm := Nat.sub_le tm 1
        dsimp only [M_rad]
        calc
          2 * (tm - 1) * ym * wm * Zm * R_fixed
              ≤ 2 * tm * (2 * tm ^ (a - 1)) * (2 * tm ^ (a - 2)) *
                  (2 ^ b * tm ^ ((a - 1) * (b - 1))) * R_fixed := by
                refine Nat.mul_le_mul_right R_fixed ?_
                refine Nat.mul_le_mul ?_ hZm_lt.le
                refine Nat.mul_le_mul ?_ hwm_lt.le
                refine Nat.mul_le_mul ?_ hym_lt.le
                exact Nat.mul_le_mul_left 2 htm1_le
          _ = 2 ^ (b + 3) * R_fixed * tm ^ (1 + (a - 1) + (a - 2) + (a - 1) * (b - 1)) := by
                rw [show (2 : ℕ) ^ (b + 3) = 2 ^ b * 8 by rw [pow_add]; norm_num]
                rw [pow_add, pow_add, pow_add, pow_one]
                ring
          _ = 2 ^ (b + 3) * R_fixed * tm ^ (E - 1) := by rw [hexp_eq]
      have hLHS_ge : (tm : ℝ) ^ ((E : ℝ) * (1 - η)) ≤ (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) := by
        have h1 : ((tm ^ E : ℕ) : ℝ) ≤ ∏ i : Fin k, (c i : ℝ) := by
          have hc : ((tm ^ E : ℕ) : ℝ) ≤ ((∏ i : Fin k, c i : ℕ) : ℝ) := Nat.cast_le.mpr hprod_c_ge
          simpa only [Nat.cast_prod] using hc
        have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 h1_sub_η_pos.le
        rwa [Nat.cast_pow, ← Real.rpow_natCast (tm : ℝ) E, ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
      have hRHS_le : C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤
          K_const * (tm : ℝ) ^ (E - 1) := by
        have hrad_r : (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤
            ((2 ^ (b + 3) * R_fixed : ℕ) : ℝ) * (tm : ℝ) ^ (E - 1) := by
          have hnat := hrad_le_M.trans hM_rad_le
          have hcast : (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤
              ((2 ^ (b + 3) * R_fixed * tm ^ (E - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
        calc
          C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ)
              ≤ C * (((2 ^ (b + 3) * R_fixed : ℕ) : ℝ) * (tm : ℝ) ^ (E - 1)) :=
                mul_le_mul_of_nonneg_left hrad_r hC.le
          _ = K_const * (tm : ℝ) ^ (E - 1) := by dsimp only [K_const]; ring
      have hcomb : (tm : ℝ) ^ ((1 : ℝ) - (E : ℝ) * η) * (tm : ℝ) ^ (E - 1) ≤
          K_const * (tm : ℝ) ^ (E - 1) := by
        have htm_pos : (0 : ℝ) < (tm : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsplit : (tm : ℝ) ^ ((1 : ℝ) - (E : ℝ) * η) * (tm : ℝ) ^ (E - 1) =
            (tm : ℝ) ^ ((E : ℝ) * (1 - η)) := by
          rw [← Real.rpow_natCast (tm : ℝ) (E - 1), ← Real.rpow_add htm_pos]
          congr 1
          rw [Nat.cast_sub (by omega : 1 ≤ E), Nat.cast_one]
          ring
        rw [hsplit]
        exact (hLHS_ge.trans hJ).trans hRHS_le
      have htm_le : (tm : ℝ) ^ ((1 : ℝ) - (E : ℝ) * η) ≤ K_const :=
        le_of_mul_le_mul_right hcomb (pow_pos (Nat.cast_pos.mpr (by omega)) (E - 1))
      have hgt := hm₀_gt m hm
      linarith
    have htm_q_ne : ((tm : ℕ) : ℚ) ≠ 0 := by positivity
    have hym_q_eq : Y.eval ((tm : ℕ) : ℚ) = ((ym : ℕ) : ℚ) := by
      rw [hY_eval]
      dsimp only [ym]
      push_cast
      rfl
    have hym_q_ne : Y.eval ((tm : ℕ) : ℚ) ≠ 0 := by rw [hym_q_eq]; positivity
    have hclear := clear_two_denom_eval_pvd (a := a) (b := b) P hij r Y D hD
      ((tm : ℕ) : ℚ) htm_q_ne hym_q_ne
    have hpoint : (fun i ↦ if i = i₀ then 1 / ((tm : ℕ) : ℚ) ^ a
        else if i = j₀ then 1 / (Y.eval ((tm : ℕ) : ℚ)) ^ b else 1 / (r i : ℚ)) =
        (fun i ↦ (A i : ℚ) / (c i : ℚ)) := by
      funext i
      dsimp only [A, c]
      rw [hym_q_eq]
      split_ifs <;> simp
    change Φ.eval ((tm : ℕ) : ℚ) = _ at hclear
    rw [hpoint, hvan_m, mul_zero] at hclear
    exact hclear
  have hY_t_ne : Y.eval t ≠ 0 := by rwa [hY_eval]
  have hclear_t := clear_two_denom_eval_pvd (a := a) (b := b) P hij r Y D hD t ht hY_t_ne
  change Φ.eval t = _ at hclear_t
  rw [hΦ0, Polynomial.eval_zero] at hclear_t
  have hcoeff_ne : t ^ (a * D) * (Y.eval t) ^ (b * D) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hY_t_ne)
  have hzero : MvPolynomial.aeval
      (fun i ↦ if i = i₀ then 1 / t ^ a else if i = j₀ then 1 / (Y.eval t) ^ b else 1 / (r i : ℚ)) P = 0 :=
    (mul_eq_zero.mp hclear_t.symm).resolve_left hcoeff_ne
  simpa only [hY_eval] using hzero

/-- **Corollary (`k = 3`, `Φ₃`, `η < 1 / 9`)**: every valid witness `(P, C)` of
`JointRadicalBoundStmt` at `(3, η)` with `0 < η < 1 / 9` vanishes on `x i₀ = 1 / t^3 ∧
x j₀ = 1 / (t^2 + t + 1)^3`. -/
theorem jointRadicalBound_forced_phi3_vanishing_dim3
    {η C : ℝ} (hη0 : 0 < η) (hη_lt : η < 1 / 9) (hC : 0 < C)
    (P : MvPolynomial (Fin 3) ℚ)
    (hbound : ∀ (A B c : Fin 3 → ℕ),
      (∀ i, 0 < A i) → (∀ i, 0 < B i) → (∀ i, A i + B i = c i) →
      (∀ i, Nat.Coprime (A i) (B i)) →
      MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P ≠ 0 →
      (∏ i : Fin 3, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin 3, A i * B i * c i) : ℝ))
    {i₀ j₀ : Fin 3} (hij : i₀ ≠ j₀)
    (x : Fin 3 → ℚ) (t : ℚ) (ht : t ≠ 0) (hy : t ^ 2 + t + 1 ≠ 0)
    (hx₀ : x i₀ = 1 / t ^ 3) (hx₁ : x j₀ = 1 / (t ^ 2 + t + 1) ^ 3) :
    MvPolynomial.aeval x P = 0 := by
  have hsum : ∑ s ∈ Finset.range 3, t ^ s = t ^ 2 + t + 1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  refine jointRadicalBound_forced_cyclotomic_vanishing (k := 3) (a := 3) (b := 3)
    (by decide) (by decide) (by decide) hη0 (by norm_num; exact hη_lt) hC P hbound hij x t ht
    (by rwa [hsum]) hx₀ (by rwa [hsum])

/-- **Descartes spoof forced vanishing**: for EVERY valid witness `(P, C)` of
`JointRadicalBoundStmt` at `(3, η)` with `0 < η < 1 / 9`, `P` MUST vanish at the Descartes
spoof point `![1 / 27, 1 / 343, 1 / 2197]`. -/
theorem descartesSpoof_forced_vanishing_of_jointRadicalBound
    {η C : ℝ} (hη0 : 0 < η) (hη_lt : η < 1 / 9) (hC : 0 < C)
    (P : MvPolynomial (Fin 3) ℚ)
    (hbound : ∀ (A B c : Fin 3 → ℕ),
      (∀ i, 0 < A i) → (∀ i, 0 < B i) → (∀ i, A i + B i = c i) →
      (∀ i, Nat.Coprime (A i) (B i)) →
      MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P ≠ 0 →
      (∏ i : Fin 3, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin 3, A i * B i * c i) : ℝ)) :
    MvPolynomial.aeval (![1 / 27, 1 / 343, 1 / 2197] : Fin 3 → ℚ) P = 0 := by
  refine jointRadicalBound_forced_phi3_vanishing_dim3 hη0 hη_lt hC P hbound
    (i₀ := 0) (j₀ := 2) (by decide) ![1 / 27, 1 / 343, 1 / 2197] 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Forced `α = 5` cyclotomic vanishing (`Φ₃` and `Φ₆`, threshold `η < 1 / 6`)**:
For `2 ≤ k`, `0 < η < 1 / 6`, every valid witness `(P, C)` of `JointRadicalBoundStmt` at `(k, η)`
vanishes on BOTH `(1 / t^6, 1 / (t^2 + t + 1)^3)` AND `(1 / t^6, 1 / (t^2 - t + 1)^3)`. -/
theorem jointRadicalBound_forced_alpha5_phi3_phi6_vanishing
    {k : ℕ} (_hk : 2 ≤ k) {η C : ℝ} (hη0 : 0 < η) (hη_lt : η < 1 / 6) (hC : 0 < C)
    (P : MvPolynomial (Fin k) ℚ)
    (hbound : ∀ (A B c : Fin k → ℕ),
      (∀ i, 0 < A i) → (∀ i, 0 < B i) → (∀ i, A i + B i = c i) →
      (∀ i, Nat.Coprime (A i) (B i)) →
      MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P ≠ 0 →
      (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ))
    {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀) :
    (∀ (x : Fin k → ℚ) (t : ℚ), t ≠ 0 → t ^ 2 + t + 1 ≠ 0 →
      x i₀ = 1 / t ^ 6 → x j₀ = 1 / (t ^ 2 + t + 1) ^ 3 → MvPolynomial.aeval x P = 0) ∧
    (∀ (x : Fin k → ℚ) (t : ℚ), t ≠ 0 → t ^ 2 - t + 1 ≠ 0 →
      x i₀ = 1 / t ^ 6 → x j₀ = 1 / (t ^ 2 - t + 1) ^ 3 → MvPolynomial.aeval x P = 0) := by
  classical
  have h1_sub_η_pos : 0 < 1 - η := by linarith
  have hδ_pos : 0 < (2 : ℝ) - 12 * η := by linarith
  let S_rest : Finset (Fin k) := (Finset.univ.erase i₀).erase j₀
  let D : ℕ := P.support.sup (fun d ↦ max (d i₀) (d j₀))
  have hD : ∀ d ∈ P.support, d i₀ ≤ D ∧ d j₀ ≤ D := fun d hd ↦ by
    have hle : max (d i₀) (d j₀) ≤ D := Finset.le_sup (f := fun d ↦ max (d i₀) (d j₀)) hd
    exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
  constructor
  · -- Part 1: `Φ₃` (`y = t^2 + t + 1`)
    intro x t ht hy hx₀ hx₁
    let Y : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.X + 1
    have hY_eval : ∀ z : ℚ, Y.eval z = z ^ 2 + z + 1 := by
      intro z; simp [Y]
    refine lift_two_coords_from_inv_nat_pvd P hij (1 / t ^ 6) (1 / (t ^ 2 + t + 1) ^ 3)
      (fun r hr ↦ ?_) x hx₀ hx₁
    let R_fixed : ℕ := ∏ l ∈ S_rest, ((r l - 1) * r l)
    have hR_fixed_pos : 0 < R_fixed := Finset.prod_pos fun l _ ↦
      Nat.mul_pos (by have := hr l; omega) (by have := hr l; omega)
    let Φ : Polynomial ℚ :=
      ∑ d ∈ P.support,
        Polynomial.C
            (P.coeff d * ∏ l ∈ S_rest, ((1 : ℚ) / (r l : ℚ)) ^ d l) *
          Polynomial.X ^ (6 * (D - d i₀)) * Y ^ (3 * (D - d j₀))
    let K_const : ℝ := C * ((16 * R_fixed : ℕ) : ℝ)
    obtain ⟨m₀, hm₀_ge1, hm₀_gt⟩ := two_pow_rpow_gt_eventually_pvd (M := K_const) hδ_pos
    have hΦ0 : Φ = 0 := by
      refine polynomial_eq_zero_of_injective_roots Φ (fun m ↦ ((2 ^ m : ℕ) : ℚ))
        two_pow_rat_injective_pvd m₀ fun m hm ↦ ?_
      have hm1 : 1 ≤ m := le_trans hm₀_ge1 hm
      set tm : ℕ := 2 ^ m
      have htm_ge2 : 2 ≤ tm := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm1)
      set ym : ℕ := tm ^ 2 + tm + 1
      have hym_ge7 : 7 ≤ ym := by dsimp only [ym]; nlinarith
      let A : Fin k → ℕ := fun _ ↦ 1
      let B : Fin k → ℕ := fun i ↦
        if i = i₀ then tm ^ 6 - 1 else if i = j₀ then ym ^ 3 - 1 else r i - 1
      let c : Fin k → ℕ := fun i ↦
        if i = i₀ then tm ^ 6 else if i = j₀ then ym ^ 3 else r i
      have hA_pos : ∀ i, 0 < A i := fun _ ↦ Nat.zero_lt_one
      have hB_pos : ∀ i, 0 < B i := fun i ↦ by
        dsimp only [B]; split_ifs
        · have : 64 ≤ tm ^ 6 := le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_left htm_ge2 6)
          omega
        · have : 343 ≤ ym ^ 3 := le_trans (by decide : 343 ≤ 7 ^ 3) (Nat.pow_le_pow_left hym_ge7 3)
          omega
        · have := hr i; omega
      have hABc : ∀ i, A i + B i = c i := fun i ↦ by
        dsimp only [A, B, c]; split_ifs
        · have : 1 ≤ tm ^ 6 := Nat.one_le_pow _ _ (by omega); omega
        · have : 1 ≤ ym ^ 3 := Nat.one_le_pow _ _ (by omega); omega
        · have := hr i; omega
      have hcop : ∀ i, Nat.Coprime (A i) (B i) := fun _ ↦ Nat.coprime_one_left _
      have hvan_m : MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P = 0 := by
        by_contra hne
        have hJ := hbound A B c hA_pos hB_pos hABc hcop hne
        have hprod_c_ge : tm ^ 12 ≤ ∏ i : Fin k, c i := by
          rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i₀)]
          have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) c hj₀_mem]
          have hci₀ : c i₀ = tm ^ 6 := by simp [c]
          have hcj₀ : c j₀ = ym ^ 3 := by simp [c, hij.symm]
          have hrest_ge1 : 1 ≤ ∏ l ∈ S_rest, c l := Finset.one_le_prod fun l _ ↦ by
            dsimp only [c]; split_ifs
            · exact Nat.one_le_pow _ _ (by omega)
            · exact Nat.one_le_pow _ _ (by omega)
            · have := hr l; omega
          have hym3 : tm ^ 6 ≤ ym ^ 3 := by
            have : tm ^ 2 ≤ ym := by dsimp only [ym]; omega
            calc tm ^ 6 = (tm ^ 2) ^ 3 := by ring
              _ ≤ ym ^ 3 := Nat.pow_le_pow_left this 3
          rw [hci₀, hcj₀]
          calc
            tm ^ 12 = tm ^ 6 * tm ^ 6 * 1 := by ring
            _ ≤ tm ^ 6 * ym ^ 3 * ∏ l ∈ S_rest, c l :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hym3) hrest_ge1
            _ = tm ^ 6 * (ym ^ 3 * ∏ l ∈ S_rest, c l) := by ring
        -- Shared factors: `ym ∣ tm^6 - 1` and `tm + 1 ∣ tm^6 - 1`!
        have hym_dvd : ym ∣ tm ^ 6 - 1 := by
          refine ⟨(tm - 1) * (tm + 1) * (tm ^ 2 - tm + 1), ?_⟩
          have h1 : 1 ≤ tm := by omega
          have h2 : tm ≤ tm ^ 2 := by nlinarith
          have h3 : 1 ≤ tm ^ 6 := Nat.one_le_pow _ _ (by omega)
          dsimp only [ym]; zify [h1, h2, h3]; ring
        have htp1_dvd : tm + 1 ∣ tm ^ 6 - 1 := by
          refine ⟨(tm - 1) * ym * (tm ^ 2 - tm + 1), ?_⟩
          have h1 : 1 ≤ tm := by omega
          have h2 : tm ≤ tm ^ 2 := by nlinarith
          have h3 : 1 ≤ tm ^ 6 := Nat.one_le_pow _ _ (by omega)
          dsimp only [ym]; zify [h1, h2, h3]; ring
        have hym3_eq : ym ^ 3 - 1 = tm * (tm + 1) * (ym ^ 2 + ym + 1) := by
          have h1 : 1 ≤ ym ^ 3 := Nat.one_le_pow _ _ (by omega)
          zify [h1]; dsimp only [ym]; push_cast; ring
        let M_rad : ℕ := 2 * (tm ^ 6 - 1) * (ym ^ 2 + ym + 1) * R_fixed
        have hM_rad_pos : 0 < M_rad :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by
            have : 64 ≤ tm ^ 6 := le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_left htm_ge2 6)
            omega)) (by positivity)) hR_fixed_pos
        have hrad_le_M : radical (∏ i : Fin k, A i * B i * c i) ≤ M_rad := by
          refine radical_le_of_prime_dvd_pvd hM_rad_pos fun p hp hpdvd ↦ ?_
          obtain ⟨i, -, hp_i⟩ := (prime_dvd_prod_iff_pvd Finset.univ _ hp).mp hpdvd
          dsimp only [A, B, c] at hp_i; rw [one_mul] at hp_i
          by_cases hi : i = i₀
          · simp only [hi, ↓reduceIte] at hp_i
            rcases hp.dvd_mul.mp hp_i with hpB | hpC
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpB 2) _) R_fixed
            · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (by rwa [← pow_mul] at hpC)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _) R_fixed
          · by_cases hj : i = j₀
            · subst hj
              simp only [hij.symm, ↓reduceIte] at hp_i
              rcases hp.dvd_mul.mp hp_i with hpB | hpC
              · rw [hym3_eq] at hpB
                rcases hp.dvd_mul.mp hpB with hp1 | hp2
                · rcases hp.dvd_mul.mp hp1 with hptm | hptp1
                  · have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow hptm
                    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2' _) _) R_fixed
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                      (dvd_mul_of_dvd_right (dvd_trans hptp1 htp1_dvd) 2) _) R_fixed
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2 _) R_fixed
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right (dvd_trans (hp.dvd_of_dvd_pow hpC) hym_dvd) 2) _) R_fixed
            · simp only [hi, hj, ↓reduceIte] at hp_i
              have hi_mem : i ∈ S_rest :=
                Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
              exact dvd_mul_of_dvd_right
                (dvd_trans hp_i (Finset.dvd_prod_of_mem (fun l ↦ (r l - 1) * r l) hi_mem)) _
        have hM_rad_le : M_rad ≤ 16 * R_fixed * tm ^ 10 := by
          have hym_lt : ym < 2 * tm ^ 2 := by dsimp only [ym]; nlinarith
          have hy2_lt : ym ^ 2 + ym + 1 < 8 * tm ^ 4 := by
            have h1 : ym ^ 2 + ym + 1 < 2 * ym ^ 2 := by nlinarith
            have h2 : ym ^ 2 < 4 * tm ^ 4 := by
              calc ym ^ 2 < (2 * tm ^ 2) ^ 2 := Nat.pow_lt_pow_left hym_lt (by decide)
                _ = 4 * tm ^ 4 := by ring
            omega
          dsimp only [M_rad]
          calc
            2 * (tm ^ 6 - 1) * (ym ^ 2 + ym + 1) * R_fixed
                ≤ 2 * tm ^ 6 * (8 * tm ^ 4) * R_fixed :=
                  Nat.mul_le_mul_right R_fixed
                    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)) hy2_lt.le)
            _ = 16 * R_fixed * tm ^ 10 := by ring
        have hLHS_ge : (tm : ℝ) ^ ((12 : ℝ) * (1 - η)) ≤ (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) := by
          have h1 : ((tm ^ 12 : ℕ) : ℝ) ≤ ∏ i : Fin k, (c i : ℝ) := by
            have hc : ((tm ^ 12 : ℕ) : ℝ) ≤ ((∏ i : Fin k, c i : ℕ) : ℝ) := Nat.cast_le.mpr hprod_c_ge
            simpa only [Nat.cast_prod] using hc
          have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 h1_sub_η_pos.le
          rw [Nat.cast_pow, ← Real.rpow_natCast (tm : ℝ) 12, ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
          simpa only [Nat.cast_ofNat] using h2
        have hRHS_le : C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤ K_const * (tm : ℝ) ^ 10 := by
          have hrad_r : (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤
              ((16 * R_fixed : ℕ) : ℝ) * (tm : ℝ) ^ 10 := by
            have hcast : (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤
                ((16 * R_fixed * tm ^ 10 : ℕ) : ℝ) := Nat.cast_le.mpr (hrad_le_M.trans hM_rad_le)
            simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
          calc
            C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ)
                ≤ C * (((16 * R_fixed : ℕ) : ℝ) * (tm : ℝ) ^ 10) :=
                  mul_le_mul_of_nonneg_left hrad_r hC.le
            _ = K_const * (tm : ℝ) ^ 10 := by dsimp only [K_const]; ring
        have htm_pos : (0 : ℝ) < (tm : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcomb : (tm : ℝ) ^ ((2 : ℝ) - 12 * η) * (tm : ℝ) ^ 10 ≤ K_const * (tm : ℝ) ^ 10 := by
          have hsplit : (tm : ℝ) ^ ((2 : ℝ) - 12 * η) * (tm : ℝ) ^ 10 =
              (tm : ℝ) ^ ((12 : ℝ) * (1 - η)) := by
            rw [← Real.rpow_natCast (tm : ℝ) 10, ← Real.rpow_add htm_pos]
            congr 1; push_cast; ring
          rw [hsplit]
          exact (hLHS_ge.trans hJ).trans hRHS_le
        have htm_le : (tm : ℝ) ^ ((2 : ℝ) - 12 * η) ≤ K_const :=
          le_of_mul_le_mul_right hcomb (pow_pos htm_pos 10)
        linarith [hm₀_gt m hm]
      have htm_q_ne : ((tm : ℕ) : ℚ) ≠ 0 := by positivity
      have hym_q_eq : Y.eval ((tm : ℕ) : ℚ) = ((ym : ℕ) : ℚ) := by
        rw [hY_eval]; dsimp only [ym]; push_cast; ring
      have hym_q_ne : Y.eval ((tm : ℕ) : ℚ) ≠ 0 := by rw [hym_q_eq]; positivity
      have hclear := clear_two_denom_eval_pvd (a := 6) (b := 3) P hij r Y D hD
        ((tm : ℕ) : ℚ) htm_q_ne hym_q_ne
      have hpoint : (fun i ↦ if i = i₀ then 1 / ((tm : ℕ) : ℚ) ^ 6
          else if i = j₀ then 1 / (Y.eval ((tm : ℕ) : ℚ)) ^ 3 else 1 / (r i : ℚ)) =
          (fun i ↦ (A i : ℚ) / (c i : ℚ)) := by
        funext i; dsimp only [A, c]; rw [hym_q_eq]; split_ifs <;> simp
      change Φ.eval ((tm : ℕ) : ℚ) = _ at hclear
      rw [hpoint, hvan_m, mul_zero] at hclear
      exact hclear
    have hY_t_ne : Y.eval t ≠ 0 := by rwa [hY_eval]
    have hclear_t := clear_two_denom_eval_pvd (a := 6) (b := 3) P hij r Y D hD t ht hY_t_ne
    change Φ.eval t = _ at hclear_t
    rw [hΦ0, Polynomial.eval_zero] at hclear_t
    have hcoeff_ne : t ^ (6 * D) * (Y.eval t) ^ (3 * D) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hY_t_ne)
    have hzero := (mul_eq_zero.mp hclear_t.symm).resolve_left hcoeff_ne
    simpa only [hY_eval] using hzero
  · -- Part 2: `Φ₆` (`y = t^2 - t + 1`)
    intro x t ht hy hx₀ hx₁
    let Y : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.X + 1
    have hY_eval : ∀ z : ℚ, Y.eval z = z ^ 2 - z + 1 := by
      intro z; simp [Y]
    refine lift_two_coords_from_inv_nat_pvd P hij (1 / t ^ 6) (1 / (t ^ 2 - t + 1) ^ 3)
      (fun r hr ↦ ?_) x hx₀ hx₁
    let R_fixed : ℕ := ∏ l ∈ S_rest, ((r l - 1) * r l)
    have hR_fixed_pos : 0 < R_fixed := Finset.prod_pos fun l _ ↦
      Nat.mul_pos (by have := hr l; omega) (by have := hr l; omega)
    let Φ : Polynomial ℚ :=
      ∑ d ∈ P.support,
        Polynomial.C
            (P.coeff d * ∏ l ∈ S_rest, ((1 : ℚ) / (r l : ℚ)) ^ d l) *
          Polynomial.X ^ (6 * (D - d i₀)) * Y ^ (3 * (D - d j₀))
    let K_const : ℝ := 8 * C * ((4 * R_fixed : ℕ) : ℝ)
    obtain ⟨m₀, hm₀_ge1, hm₀_gt⟩ := two_pow_rpow_gt_eventually_pvd (M := K_const) hδ_pos
    have hΦ0 : Φ = 0 := by
      refine polynomial_eq_zero_of_injective_roots Φ (fun m ↦ ((2 ^ m : ℕ) : ℚ))
        two_pow_rat_injective_pvd (max m₀ 2) fun m hm ↦ ?_
      have hm2 : 2 ≤ m := le_trans (le_max_right m₀ 2) hm
      have hm_m0 : m₀ ≤ m := le_trans (le_max_left m₀ 2) hm
      set tm : ℕ := 2 ^ m
      have htm_ge4 : 4 ≤ tm := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hm2)
      set ym : ℕ := tm ^ 2 - tm + 1
      have hym_ge13 : 13 ≤ ym := by dsimp only [ym]; zify [show tm ≤ tm ^ 2 by nlinarith]; nlinarith
      let A : Fin k → ℕ := fun _ ↦ 1
      let B : Fin k → ℕ := fun i ↦
        if i = i₀ then tm ^ 6 - 1 else if i = j₀ then ym ^ 3 - 1 else r i - 1
      let c : Fin k → ℕ := fun i ↦
        if i = i₀ then tm ^ 6 else if i = j₀ then ym ^ 3 else r i
      have hA_pos : ∀ i, 0 < A i := fun _ ↦ Nat.zero_lt_one
      have hB_pos : ∀ i, 0 < B i := fun i ↦ by
        dsimp only [B]; split_ifs
        · have : 64 ≤ tm ^ 6 := le_trans (by decide : 64 ≤ 4 ^ 6) (Nat.pow_le_pow_left htm_ge4 6)
          omega
        · have : 13 ≤ ym ^ 3 := le_trans hym_ge13 (Nat.le_self_pow (by decide) ym)
          omega
        · have := hr i; omega
      have hABc : ∀ i, A i + B i = c i := fun i ↦ by
        dsimp only [A, B, c]; split_ifs
        · have : 1 ≤ tm ^ 6 := Nat.one_le_pow _ _ (by omega); omega
        · have : 1 ≤ ym ^ 3 := Nat.one_le_pow _ _ (by omega); omega
        · have := hr i; omega
      have hcop : ∀ i, Nat.Coprime (A i) (B i) := fun _ ↦ Nat.coprime_one_left _
      have hvan_m : MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P = 0 := by
        by_contra hne
        have hJ := hbound A B c hA_pos hB_pos hABc hcop hne
        have hprod_c_ge : tm ^ 12 ≤ 8 * ∏ i : Fin k, c i := by
          rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i₀)]
          have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) c hj₀_mem]
          have hci₀ : c i₀ = tm ^ 6 := by simp [c]
          have hcj₀ : c j₀ = ym ^ 3 := by simp [c, hij.symm]
          have hrest_ge1 : 1 ≤ ∏ l ∈ S_rest, c l := Finset.one_le_prod fun l _ ↦ by
            dsimp only [c]; split_ifs
            · exact Nat.one_le_pow _ _ (by omega)
            · exact Nat.one_le_pow _ _ (by omega)
            · have := hr l; omega
          have h2ym : tm ^ 2 ≤ 2 * ym := by
            dsimp only [ym]; zify [show tm ≤ tm ^ 2 by nlinarith]; nlinarith
          have hym3 : tm ^ 6 ≤ 8 * ym ^ 3 := by
            calc tm ^ 6 = (tm ^ 2) ^ 3 := by ring
              _ ≤ (2 * ym) ^ 3 := Nat.pow_le_pow_left h2ym 3
              _ = 8 * ym ^ 3 := by ring
          rw [hci₀, hcj₀]
          calc
            tm ^ 12 = tm ^ 6 * tm ^ 6 * 1 := by ring
            _ ≤ tm ^ 6 * (8 * ym ^ 3) * ∏ l ∈ S_rest, c l :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hym3) hrest_ge1
            _ = 8 * (tm ^ 6 * (ym ^ 3 * ∏ l ∈ S_rest, c l)) := by ring
        have hym_dvd : ym ∣ tm ^ 6 - 1 := by
          refine ⟨(tm - 1) * (tm + 1) * (tm ^ 2 + tm + 1), ?_⟩
          have h1 : 1 ≤ tm := by omega
          have h2 : tm ≤ tm ^ 2 := by nlinarith
          have h3 : 1 ≤ tm ^ 6 := Nat.one_le_pow _ _ (by omega)
          dsimp only [ym]; zify [h1, h2, h3]; ring
        have htm1_dvd : tm - 1 ∣ tm ^ 6 - 1 := by
          refine ⟨(tm + 1) * (tm ^ 2 + tm + 1) * ym, ?_⟩
          have h1 : 1 ≤ tm := by omega
          have h2 : tm ≤ tm ^ 2 := by nlinarith
          have h3 : 1 ≤ tm ^ 6 := Nat.one_le_pow _ _ (by omega)
          dsimp only [ym]; zify [h1, h2, h3]; ring
        have hym3_eq : ym ^ 3 - 1 = tm * (tm - 1) * (ym ^ 2 + ym + 1) := by
          have h1 : 1 ≤ tm := by omega
          have h2 : tm ≤ tm ^ 2 := by nlinarith
          have h3 : 1 ≤ ym ^ 3 := Nat.one_le_pow _ _ (by omega)
          zify [h1, h3]; dsimp only [ym]; zify [h2]; ring
        let M_rad : ℕ := 2 * (tm ^ 6 - 1) * (ym ^ 2 + ym + 1) * R_fixed
        have hM_rad_pos : 0 < M_rad :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by
            have : 64 ≤ tm ^ 6 := le_trans (by decide : 64 ≤ 4 ^ 6) (Nat.pow_le_pow_left htm_ge4 6)
            omega)) (by positivity)) hR_fixed_pos
        have hrad_le_M : radical (∏ i : Fin k, A i * B i * c i) ≤ M_rad := by
          refine radical_le_of_prime_dvd_pvd hM_rad_pos fun p hp hpdvd ↦ ?_
          obtain ⟨i, -, hp_i⟩ := (prime_dvd_prod_iff_pvd Finset.univ _ hp).mp hpdvd
          dsimp only [A, B, c] at hp_i; rw [one_mul] at hp_i
          by_cases hi : i = i₀
          · simp only [hi, ↓reduceIte] at hp_i
            rcases hp.dvd_mul.mp hp_i with hpB | hpC
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpB 2) _) R_fixed
            · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (by rwa [← pow_mul] at hpC)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _) R_fixed
          · by_cases hj : i = j₀
            · subst hj
              simp only [hij.symm, ↓reduceIte] at hp_i
              rcases hp.dvd_mul.mp hp_i with hpB | hpC
              · rw [hym3_eq] at hpB
                rcases hp.dvd_mul.mp hpB with hp1 | hp2
                · rcases hp.dvd_mul.mp hp1 with hptm | hptm1
                  · have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow hptm
                    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2' _) _) R_fixed
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                      (dvd_mul_of_dvd_right (dvd_trans hptm1 htm1_dvd) 2) _) R_fixed
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2 _) R_fixed
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right (dvd_trans (hp.dvd_of_dvd_pow hpC) hym_dvd) 2) _) R_fixed
            · simp only [hi, hj, ↓reduceIte] at hp_i
              have hi_mem : i ∈ S_rest :=
                Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
              exact dvd_mul_of_dvd_right
                (dvd_trans hp_i (Finset.dvd_prod_of_mem (fun l ↦ (r l - 1) * r l) hi_mem)) _
        have hM_rad_le : M_rad ≤ 4 * R_fixed * tm ^ 10 := by
          have hym_lt : ym < tm ^ 2 := by dsimp only [ym]; zify [show tm ≤ tm ^ 2 by nlinarith]; nlinarith
          have hy2_lt : ym ^ 2 + ym + 1 < 2 * tm ^ 4 := by
            have h1 : ym ^ 2 + ym + 1 < 2 * ym ^ 2 := by nlinarith
            have h2 : ym ^ 2 < tm ^ 4 := by
              calc ym ^ 2 < (tm ^ 2) ^ 2 := Nat.pow_lt_pow_left hym_lt (by decide)
                _ = tm ^ 4 := by ring
            omega
          dsimp only [M_rad]
          calc
            2 * (tm ^ 6 - 1) * (ym ^ 2 + ym + 1) * R_fixed
                ≤ 2 * tm ^ 6 * (2 * tm ^ 4) * R_fixed :=
                  Nat.mul_le_mul_right R_fixed
                    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)) hy2_lt.le)
            _ = 4 * R_fixed * tm ^ 10 := by ring
        have hLHS_ge : (tm : ℝ) ^ ((12 : ℝ) * (1 - η)) ≤ 8 * (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) := by
          have h1 : ((tm ^ 12 : ℕ) : ℝ) ≤ 8 * ∏ i : Fin k, (c i : ℝ) := by
            have hc : ((tm ^ 12 : ℕ) : ℝ) ≤ ((8 * ∏ i : Fin k, c i : ℕ) : ℝ) := Nat.cast_le.mpr hprod_c_ge
            simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod] using hc
          have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 h1_sub_η_pos.le
          rw [Nat.cast_pow, ← Real.rpow_natCast (tm : ℝ) 12, ← Real.rpow_mul (Nat.cast_nonneg _),
            Real.mul_rpow (by norm_num) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)] at h2
          have h8le : (8 : ℝ) ^ (1 - η) ≤ 8 := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by linarith : 1 - η ≤ 1)
          have h3 : (8 : ℝ) ^ (1 - η) * (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
              8 * (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) :=
            mul_le_mul_of_nonneg_right h8le (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)
          exact (by simpa only [Nat.cast_ofNat] using h2 : (tm : ℝ) ^ ((12 : ℝ) * (1 - η)) ≤ _).trans h3
        have hRHS_le : 8 * (C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ)) ≤
            K_const * (tm : ℝ) ^ 10 := by
          have hrad_r : (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤
              ((4 * R_fixed : ℕ) : ℝ) * (tm : ℝ) ^ 10 := by
            have hcast : (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤
                ((4 * R_fixed * tm ^ 10 : ℕ) : ℝ) := Nat.cast_le.mpr (hrad_le_M.trans hM_rad_le)
            simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
          calc
            8 * (C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ))
                ≤ 8 * (C * (((4 * R_fixed : ℕ) : ℝ) * (tm : ℝ) ^ 10)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_r hC.le) (by norm_num)
            _ = K_const * (tm : ℝ) ^ 10 := by dsimp only [K_const]; ring
        have htm_pos : (0 : ℝ) < (tm : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcomb : (tm : ℝ) ^ ((2 : ℝ) - 12 * η) * (tm : ℝ) ^ 10 ≤ K_const * (tm : ℝ) ^ 10 := by
          have hsplit : (tm : ℝ) ^ ((2 : ℝ) - 12 * η) * (tm : ℝ) ^ 10 =
              (tm : ℝ) ^ ((12 : ℝ) * (1 - η)) := by
            rw [← Real.rpow_natCast (tm : ℝ) 10, ← Real.rpow_add htm_pos]
            congr 1; push_cast; ring
          rw [hsplit]
          exact (hLHS_ge.trans (mul_le_mul_of_nonneg_left hJ (by norm_num))).trans hRHS_le
        have htm_le : (tm : ℝ) ^ ((2 : ℝ) - 12 * η) ≤ K_const :=
          le_of_mul_le_mul_right hcomb (pow_pos htm_pos 10)
        linarith [hm₀_gt m hm_m0]
      have htm_q_ne : ((tm : ℕ) : ℚ) ≠ 0 := by positivity
      have hym_q_eq : Y.eval ((tm : ℕ) : ℚ) = ((ym : ℕ) : ℚ) := by
        rw [hY_eval]; dsimp only [ym]
        rw [Nat.cast_add, Nat.cast_sub (show tm ≤ tm ^ 2 by nlinarith),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
      have hym_q_ne : Y.eval ((tm : ℕ) : ℚ) ≠ 0 := by rw [hym_q_eq]; positivity
      have hclear := clear_two_denom_eval_pvd (a := 6) (b := 3) P hij r Y D hD
        ((tm : ℕ) : ℚ) htm_q_ne hym_q_ne
      have hpoint : (fun i ↦ if i = i₀ then 1 / ((tm : ℕ) : ℚ) ^ 6
          else if i = j₀ then 1 / (Y.eval ((tm : ℕ) : ℚ)) ^ 3 else 1 / (r i : ℚ)) =
          (fun i ↦ (A i : ℚ) / (c i : ℚ)) := by
        funext i; dsimp only [A, c]; rw [hym_q_eq]; split_ifs <;> simp
      change Φ.eval ((tm : ℕ) : ℚ) = _ at hclear
      rw [hpoint, hvan_m, mul_zero] at hclear
      exact hclear
    have hY_t_ne : Y.eval t ≠ 0 := by rwa [hY_eval]
    have hclear_t := clear_two_denom_eval_pvd (a := 6) (b := 3) P hij r Y D hD t ht hY_t_ne
    change Φ.eval t = _ at hclear_t
    rw [hΦ0, Polynomial.eval_zero] at hclear_t
    have hcoeff_ne : t ^ (6 * D) * (Y.eval t) ^ (3 * D) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hY_t_ne)
    have hzero := (mul_eq_zero.mp hclear_t.symm).resolve_left hcoeff_ne
    simpa only [hY_eval] using hzero

/-- **Forced power & diagonal vanishing (`d ≥ 1`, `η < 1 / (d + 1)`)**:
For `2 ≤ k`, `1 ≤ d`, `0 < η < 1 / (d + 1)`, every valid witness `(P, C)` of
`JointRadicalBoundStmt` at `(k, η)` vanishes on `x j₀ = (x i₀) ^ d` (`i₀ ≠ j₀`, including the
diagonal `d = 1` for `η < 1 / 2`). -/
theorem jointRadicalBound_forced_power_and_diagonal_vanishing
    {k d : ℕ} (_hk : 2 ≤ k) (hd : 1 ≤ d)
    {η C : ℝ} (hη0 : 0 < η) (hη_lt : η < 1 / ((d + 1 : ℕ) : ℝ)) (hC : 0 < C)
    (P : MvPolynomial (Fin k) ℚ)
    (hbound : ∀ (A B c : Fin k → ℕ),
      (∀ i, 0 < A i) → (∀ i, 0 < B i) → (∀ i, A i + B i = c i) →
      (∀ i, Nat.Coprime (A i) (B i)) →
      MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P ≠ 0 →
      (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ))
    {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (x : Fin k → ℚ) (hpow : x j₀ = (x i₀) ^ d) :
    MvPolynomial.aeval x P = 0 := by
  classical
  refine lift_two_coords_from_inv_nat_pvd P hij (x i₀) ((x i₀) ^ d) (fun r hr ↦ ?_) x rfl hpow
  let S_rest : Finset (Fin k) := (Finset.univ.erase i₀).erase j₀
  let R_fixed : ℕ := ∏ l ∈ S_rest, ((r l - 1) * r l)
  have hR_fixed_pos : 0 < R_fixed := Finset.prod_pos fun l _ ↦
    Nat.mul_pos (by have := hr l; omega) (by have := hr l; omega)
  let Φ : Polynomial ℚ := MvPolynomial.aeval
    (fun i ↦ if i = i₀ then Polynomial.X else if i = j₀ then Polynomial.X ^ d
      else Polynomial.C ((1 : ℚ) / (r i : ℚ))) P
  have hδ_pos : 0 < (1 : ℝ) - ((d + 1 : ℕ) : ℝ) * η := by
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := (lt_div_iff₀ hd1_pos).mp hη_lt
    linarith
  have h1_sub_η_pos : 0 < 1 - η := by
    have hd1_ge2 : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 1)
    have h1 : (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hd1_ge2
    linarith
  let K_const : ℝ := C * ((2 * R_fixed : ℕ) : ℝ)
  obtain ⟨m₀, hm₀_ge1, hm₀_gt⟩ := two_pow_rpow_gt_eventually_pvd (M := K_const) hδ_pos
  have hΦ0 : Φ = 0 := by
    refine polynomial_eq_zero_of_injective_roots Φ (fun m ↦ (1 : ℚ) / ((2 ^ m : ℕ) : ℚ))
      inv_two_pow_rat_injective_pvd m₀ fun m hm ↦ ?_
    have hm1 : 1 ≤ m := le_trans hm₀_ge1 hm
    set tm : ℕ := 2 ^ m
    have htm_ge2 : 2 ≤ tm := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm1)
    let A : Fin k → ℕ := fun _ ↦ 1
    let B : Fin k → ℕ := fun i ↦
      if i = i₀ then tm - 1 else if i = j₀ then tm ^ d - 1 else r i - 1
    let c : Fin k → ℕ := fun i ↦
      if i = i₀ then tm else if i = j₀ then tm ^ d else r i
    have hA_pos : ∀ i, 0 < A i := fun _ ↦ Nat.zero_lt_one
    have hB_pos : ∀ i, 0 < B i := fun i ↦ by
      dsimp only [B]; split_ifs
      · omega
      · have : 2 ≤ tm ^ d := le_trans htm_ge2 (Nat.le_self_pow (by omega) tm); omega
      · have := hr i; omega
    have hABc : ∀ i, A i + B i = c i := fun i ↦ by
      dsimp only [A, B, c]; split_ifs
      · omega
      · have : 1 ≤ tm ^ d := Nat.one_le_pow _ _ (by omega); omega
      · have := hr i; omega
    have hcop : ∀ i, Nat.Coprime (A i) (B i) := fun _ ↦ Nat.coprime_one_left _
    have hvan_m : MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P = 0 := by
      by_contra hne
      have hJ := hbound A B c hA_pos hB_pos hABc hcop hne
      have hprod_c_ge : tm ^ (d + 1) ≤ ∏ i : Fin k, c i := by
        rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i₀)]
        have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) c hj₀_mem]
        have hci₀ : c i₀ = tm := by simp [c]
        have hcj₀ : c j₀ = tm ^ d := by simp [c, hij.symm]
        have hrest_ge1 : 1 ≤ ∏ l ∈ S_rest, c l := Finset.one_le_prod fun l _ ↦ by
          dsimp only [c]; split_ifs
          · omega
          · exact Nat.one_le_pow _ _ (by omega)
          · have := hr l; omega
        rw [hci₀, hcj₀]
        calc
          tm ^ (d + 1) = tm * tm ^ d * 1 := by rw [pow_succ', mul_one]
          _ ≤ tm * tm ^ d * ∏ l ∈ S_rest, c l := Nat.mul_le_mul_left _ hrest_ge1
          _ = tm * (tm ^ d * ∏ l ∈ S_rest, c l) := by ring
      have htm1_dvd : tm - 1 ∣ tm ^ d - 1 := by
        refine ⟨∑ s ∈ Finset.range d, tm ^ s, ?_⟩
        have h := one_add_pred_mul_geom_sum_range (by omega : 1 ≤ tm) d
        omega
      let M_rad : ℕ := 2 * (tm ^ d - 1) * R_fixed
      have hM_rad_pos : 0 < M_rad :=
        Nat.mul_pos (Nat.mul_pos (by decide) (by
          have : 2 ≤ tm ^ d := le_trans htm_ge2 (Nat.le_self_pow (by omega) tm); omega)) hR_fixed_pos
      have hrad_le_M : radical (∏ i : Fin k, A i * B i * c i) ≤ M_rad := by
        refine radical_le_of_prime_dvd_pvd hM_rad_pos fun p hp hpdvd ↦ ?_
        obtain ⟨i, -, hp_i⟩ := (prime_dvd_prod_iff_pvd Finset.univ _ hp).mp hpdvd
        dsimp only [A, B, c] at hp_i; rw [one_mul] at hp_i
        by_cases hi : i = i₀
        · simp only [hi, ↓reduceIte] at hp_i
          rcases hp.dvd_mul.mp hp_i with hpB | hpC
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hpB htm1_dvd) 2) R_fixed
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpC) _) R_fixed
        · by_cases hj : i = j₀
          · subst hj
            simp only [hij.symm, ↓reduceIte] at hp_i
            rcases hp.dvd_mul.mp hp_i with hpB | hpC
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpB 2) R_fixed
            · exact dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow (by rwa [← pow_mul] at hpC)) _) R_fixed
          · simp only [hi, hj, ↓reduceIte] at hp_i
            have hi_mem : i ∈ S_rest :=
              Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
            exact dvd_mul_of_dvd_right
              (dvd_trans hp_i (Finset.dvd_prod_of_mem (fun l ↦ (r l - 1) * r l) hi_mem)) _
      have hM_rad_le : M_rad ≤ 2 * R_fixed * tm ^ d := by
        dsimp only [M_rad]
        calc 2 * (tm ^ d - 1) * R_fixed ≤ 2 * tm ^ d * R_fixed :=
              Nat.mul_le_mul_right R_fixed (Nat.mul_le_mul_left 2 (Nat.sub_le _ 1))
          _ = 2 * R_fixed * tm ^ d := by ring
      have hLHS_ge : (tm : ℝ) ^ (((d + 1 : ℕ) : ℝ) * (1 - η)) ≤
          (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) := by
        have h1 : ((tm ^ (d + 1) : ℕ) : ℝ) ≤ ∏ i : Fin k, (c i : ℝ) := by
          have hc : ((tm ^ (d + 1) : ℕ) : ℝ) ≤ ((∏ i : Fin k, c i : ℕ) : ℝ) := Nat.cast_le.mpr hprod_c_ge
          simpa only [Nat.cast_prod] using hc
        have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 h1_sub_η_pos.le
        rwa [Nat.cast_pow, ← Real.rpow_natCast (tm : ℝ) (d + 1), ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
      have hRHS_le : C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤ K_const * (tm : ℝ) ^ d := by
        have hrad_r : (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤
            ((2 * R_fixed : ℕ) : ℝ) * (tm : ℝ) ^ d := by
          have hcast : (radical (∏ i : Fin k, A i * B i * c i) : ℝ) ≤
              ((2 * R_fixed * tm ^ d : ℕ) : ℝ) := Nat.cast_le.mpr (hrad_le_M.trans hM_rad_le)
          simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
        calc
          C * (radical (∏ i : Fin k, A i * B i * c i) : ℝ)
              ≤ C * (((2 * R_fixed : ℕ) : ℝ) * (tm : ℝ) ^ d) :=
                mul_le_mul_of_nonneg_left hrad_r hC.le
          _ = K_const * (tm : ℝ) ^ d := by dsimp only [K_const]; ring
      have htm_pos : (0 : ℝ) < (tm : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcomb : (tm : ℝ) ^ ((1 : ℝ) - ((d + 1 : ℕ) : ℝ) * η) * (tm : ℝ) ^ d ≤
          K_const * (tm : ℝ) ^ d := by
        have hsplit : (tm : ℝ) ^ ((1 : ℝ) - ((d + 1 : ℕ) : ℝ) * η) * (tm : ℝ) ^ d =
            (tm : ℝ) ^ (((d + 1 : ℕ) : ℝ) * (1 - η)) := by
          rw [← Real.rpow_natCast (tm : ℝ) d, ← Real.rpow_add htm_pos]
          congr 1; push_cast; ring
        rw [hsplit]
        exact (hLHS_ge.trans hJ).trans hRHS_le
      have htm_le : (tm : ℝ) ^ ((1 : ℝ) - ((d + 1 : ℕ) : ℝ) * η) ≤ K_const :=
        le_of_mul_le_mul_right hcomb (pow_pos htm_pos d)
      linarith [hm₀_gt m hm]
    dsimp only [Φ]
    rw [eval_poly_aeval_pvd]
    have hfun : (fun i ↦ Polynomial.eval ((1 : ℚ) / ((tm : ℕ) : ℚ))
        (if i = i₀ then Polynomial.X else if i = j₀ then Polynomial.X ^ d
          else Polynomial.C ((1 : ℚ) / (r i : ℚ)))) =
        (fun i ↦ (A i : ℚ) / (c i : ℚ)) := by
      funext i; dsimp only [A, c]
      split_ifs <;> simp [one_div, inv_pow]
    rw [hfun]
    exact hvan_m
  have hev : Φ.eval (x i₀) = 0 := by rw [hΦ0, Polynomial.eval_zero]
  dsimp only [Φ] at hev
  rw [eval_poly_aeval_pvd] at hev
  have hfun : (fun i ↦ Polynomial.eval (x i₀)
      (if i = i₀ then Polynomial.X else if i = j₀ then Polynomial.X ^ d
        else Polynomial.C ((1 : ℚ) / (r i : ℚ)))) =
      (fun i ↦ if i = i₀ then x i₀ else if i = j₀ then (x i₀) ^ d else (1 : ℚ) / (r i : ℚ)) := by
    funext i; split_ifs <;> simp
  rwa [hfun] at hev

/-- **[Theorem C2 — Forced cross-ratio surface vanishing in dim 3 (`η < 1 / 4`)]**:
For `0 < η < 1 / 4`, EVERY valid witness `(P, C)` of `JointRadicalBoundStmt` at `(3, η)` MUST
vanish identically on the cross-ratio surface `![x₀, x₁, (1 - x₀) / (1 - x₁)]` (`x₁ ≠ 1`). -/
theorem jointRadicalBound_forced_cross_surface_dim3
    {η C : ℝ} (hη0 : 0 < η) (hη_lt : η < 1 / 4) (hC : 0 < C)
    (P : MvPolynomial (Fin 3) ℚ)
    (hbound : ∀ (A B c : Fin 3 → ℕ),
      (∀ i, 0 < A i) → (∀ i, 0 < B i) → (∀ i, A i + B i = c i) →
      (∀ i, Nat.Coprime (A i) (B i)) →
      MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P ≠ 0 →
      (∏ i : Fin 3, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin 3, A i * B i * c i) : ℝ))
    (x₀ x₁ : ℚ) (hx₁ : x₁ ≠ 1) :
    MvPolynomial.aeval (![x₀, x₁, (1 - x₀) / (1 - x₁)] : Fin 3 → ℚ) P = 0 := by
  classical
  let D₁ : ℕ := P.support.sup (fun d ↦ d 1)
  let D₂ : ℕ := P.support.sup (fun d ↦ d 2)
  let K_deg : ℕ := D₁ + D₂
  have h1_sub_4η : 0 < (1 : ℝ) - 4 * η := by linarith
  have h1_sub_η : 0 < (1 : ℝ) - η := by linarith
  let K_const : ℝ := 6 * C * ((3 ^ (2 * (K_deg + 1)) : ℕ) : ℝ) ^ η
  obtain ⟨m₀, hm₀_ge1, hm₀_gt⟩ := two_pow_rpow_gt_eventually_pvd (M := K_const) h1_sub_4η
  -- For every `m ≥ m₀`, `P` vanishes on `![1 / 2^m, x₁, (1 - 1 / 2^m) / (1 - x₁)]`.
  have hvan_m : ∀ m : ℕ, m₀ ≤ m →
      MvPolynomial.aeval
        (![(1 : ℚ) / ((2 ^ m : ℕ) : ℚ), x₁,
          (1 - (1 : ℚ) / ((2 ^ m : ℕ) : ℚ)) / (1 - x₁)] : Fin 3 → ℚ) P = 0 := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hm₀_ge1 hm
    set u : ℕ := 2 ^ m
    have hu_ge2 : 2 ≤ u := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm1)
    let uq : ℚ := (1 : ℚ) / (u : ℚ)
    -- Clear denominators in `x₁` via `(1 - T) ^ D₂`.
    let Φ : Polynomial ℚ :=
      ∑ d ∈ P.support,
        Polynomial.C (P.coeff d * uq ^ d 0 * (1 - uq) ^ d 2) *
          Polynomial.X ^ d 1 * (1 - Polynomial.X) ^ (D₂ - d 2)
    have hΦ_eval : ∀ z : ℚ, z ≠ 1 →
        Φ.eval z = (1 - z) ^ D₂ *
          MvPolynomial.aeval (![uq, z, (1 - uq) / (1 - z)] : Fin 3 → ℚ) P := by
      intro z hz
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
      dsimp only [Φ]
      change Polynomial.evalRingHom z _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd2 : d 2 ≤ D₂ := Finset.le_sup (f := fun d ↦ d 2) hd
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
        Algebra.algebraMap_self, RingHom.id_apply, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      have hcancel : (1 - z) ^ D₂ * ((1 - uq) / (1 - z)) ^ d 2 =
          (1 - uq) ^ d 2 * (1 - z) ^ (D₂ - d 2) := by
        rw [div_pow]
        have hadd : (D₂ - d 2) + d 2 = D₂ := Nat.sub_add_cancel hd2
        conv_lhs => rw [← hadd]
        rw [pow_add]
        field_simp [h1z]
      calc
        P.coeff d * uq ^ d 0 * (1 - uq) ^ d 2 * z ^ d 1 * (1 - z) ^ (D₂ - d 2)
            = P.coeff d * uq ^ d 0 * z ^ d 1 * ((1 - uq) ^ d 2 * (1 - z) ^ (D₂ - d 2)) := by ring
        _ = P.coeff d * uq ^ d 0 * z ^ d 1 * ((1 - z) ^ D₂ * ((1 - uq) / (1 - z)) ^ d 2) := by
              rw [hcancel]
        _ = (1 - z) ^ D₂ * (P.coeff d * (uq ^ d 0 * z ^ d 1 * ((1 - uq) / (1 - z)) ^ d 2)) := by
              ring
    have hΦ_deg : Φ.natDegree ≤ K_deg := by
      refine Polynomial.natDegree_sum_le_of_forall_le P.support _ fun d hd ↦ ?_
      have hd1 : d 1 ≤ D₁ := Finset.le_sup (f := fun d ↦ d 1) hd
      have h1 : (Polynomial.C (P.coeff d * uq ^ d 0 * (1 - uq) ^ d 2) *
          Polynomial.X ^ d 1 * ((1 : Polynomial ℚ) - Polynomial.X) ^ (D₂ - d 2)).natDegree ≤
          (Polynomial.C (P.coeff d * uq ^ d 0 * (1 - uq) ^ d 2) * Polynomial.X ^ d 1).natDegree +
          (((1 : Polynomial ℚ) - Polynomial.X) ^ (D₂ - d 2)).natDegree := Polynomial.natDegree_mul_le
      have h2 : (Polynomial.C (P.coeff d * uq ^ d 0 * (1 - uq) ^ d 2) * Polynomial.X ^ d 1).natDegree ≤
          d 1 := by
        calc
          (Polynomial.C _ * Polynomial.X ^ d 1).natDegree
              ≤ (Polynomial.C (P.coeff d * uq ^ d 0 * (1 - uq) ^ d 2)).natDegree +
                (Polynomial.X ^ d 1).natDegree := Polynomial.natDegree_mul_le
          _ = 0 + d 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
          _ = d 1 := zero_add _
      have h3 : (((1 : Polynomial ℚ) - Polynomial.X) ^ (D₂ - d 2)).natDegree ≤ D₂ - d 2 := by
        calc
          (((1 : Polynomial ℚ) - Polynomial.X) ^ (D₂ - d 2)).natDegree
              ≤ (D₂ - d 2) * ((1 : Polynomial ℚ) - Polynomial.X).natDegree :=
                Polynomial.natDegree_pow_le
          _ ≤ (D₂ - d 2) * 1 := by
                refine Nat.mul_le_mul_left _ ?_
                calc ((1 : Polynomial ℚ) - Polynomial.X).natDegree
                    ≤ max (1 : Polynomial ℚ).natDegree (Polynomial.X : Polynomial ℚ).natDegree :=
                      Polynomial.natDegree_sub_le _ _
                  _ = 1 := by simp
          _ = D₂ - d 2 := mul_one _
      dsimp only [K_deg]; omega
    -- Show `Φ = 0` via `K_deg + 1` distinct roots `1 / 3 ^ (n₀ + j)`.
    have hΦ0 : Φ = 0 := by
      by_contra hΦ_ne
      set n₀ : ℕ := Nat.log 3 u + 1
      let rootFn : ℕ → ℚ := fun j ↦ (1 : ℚ) / ((3 ^ (n₀ + j) : ℕ) : ℚ)
      have hroot_inj : Function.Injective rootFn := fun a b hab ↦ by
        have h1 : n₀ + a = n₀ + b := inv_three_pow_rat_injective_pvd hab
        omega
      let S_roots : Finset ℚ := (Finset.range (K_deg + 1)).image rootFn
      have hS_sub : S_roots ⊆ Φ.roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
        have hj_le : j ≤ K_deg := by rw [Finset.mem_range] at hj; omega
        set v : ℕ := 3 ^ (n₀ + j)
        have hu_lt_v : u < v := by
          calc u < 3 ^ n₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 3) u
            _ ≤ 3 ^ (n₀ + j) := Nat.pow_le_pow_right (by decide) (by omega)
        have hv_ge3 : 3 ≤ v := by omega
        have hv_le : v ≤ 3 ^ (K_deg + 1) * u := by
          have hlog : 3 ^ Nat.log 3 u ≤ u := Nat.pow_log_le_self 3 (by omega)
          have hpow : v = 3 ^ (j + 1) * 3 ^ Nat.log 3 u := by
            dsimp only [v, n₀]; rw [← pow_add]; congr 1; omega
          have h3j : 3 ^ (j + 1) ≤ 3 ^ (K_deg + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          rw [hpow]
          exact Nat.mul_le_mul h3j hlog
        set g : ℕ := Nat.gcd (u - 1) (v - 1)
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (v - 1) (by omega)
        have hg_u : g ∣ u - 1 := Nat.gcd_dvd_left _ _
        have hg_v : g ∣ v - 1 := Nat.gcd_dvd_right _ _
        have hg_vu : g ∣ v - u := by
          have hsub : (v - 1) - (u - 1) = v - u := by omega
          rw [← hsub]; exact Nat.dvd_sub hg_v hg_u
        let A : Fin 3 → ℕ := ![1, 1, v * ((u - 1) / g)]
        let B : Fin 3 → ℕ := ![u - 1, v - 1, (v - u) / g]
        let c : Fin 3 → ℕ := ![u, v, u * ((v - 1) / g)]
        have hA_pos : ∀ i, 0 < A i := by
          intro i; fin_cases i
          · exact Nat.zero_lt_one
          · exact Nat.zero_lt_one
          · exact Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd (by omega) hg_u) hg_pos)
        have hB_pos : ∀ i, 0 < B i := by
          intro i; fin_cases i
          · change 0 < u - 1; omega
          · change 0 < v - 1; omega
          · change 0 < (v - u) / g
            exact Nat.div_pos (Nat.le_of_dvd (by omega) hg_vu) hg_pos
        have hABc : ∀ i, A i + B i = c i := by
          intro i; fin_cases i
          · change 1 + (u - 1) = u; omega
          · change 1 + (v - 1) = v; omega
          · change v * ((u - 1) / g) + (v - u) / g = u * ((v - 1) / g)
            refine Nat.eq_of_mul_eq_mul_left hg_pos ?_
            calc
              g * (v * ((u - 1) / g) + (v - u) / g)
                  = v * (g * ((u - 1) / g)) + g * ((v - u) / g) := by ring
              _ = v * (u - 1) + (v - u) := by
                  rw [Nat.mul_div_cancel' hg_u, Nat.mul_div_cancel' hg_vu]
              _ = u * (v - 1) := by
                  have h1 : 1 ≤ u := by omega
                  have h2 : u ≤ v := by omega
                  have h3 : 1 ≤ v := by omega
                  zify [h1, h2, h3]; ring
              _ = u * (g * ((v - 1) / g)) := by rw [Nat.mul_div_cancel' hg_v]
              _ = g * (u * ((v - 1) / g)) := by ring
        have hcop : ∀ i, Nat.Coprime (A i) (B i) := by
          intro i; fin_cases i
          · exact Nat.coprime_one_left _
          · exact Nat.coprime_one_left _
          · change Nat.Coprime (v * ((u - 1) / g)) ((v - u) / g)
            refine Nat.coprime_of_dvd fun p hp hpA hpB ↦ ?_
            have hpC : p ∣ u * ((v - 1) / g) := by
              have hsum : v * ((u - 1) / g) + (v - u) / g = u * ((v - 1) / g) := hABc 2
              rw [← hsum]; exact dvd_add hpA hpB
            rcases hp.dvd_mul.mp hpA with hpv | hpu1
            · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hpv)
              subst hp3
              have h3_vu : 3 ∣ v - u := dvd_trans hpB (Nat.div_dvd_of_dvd hg_vu)
              have h3_v : 3 ∣ v := dvd_pow_self 3 (by omega)
              have h3_u : 3 ∣ u := by
                have hadd : u + (v - u) = v := by omega
                exact (Nat.dvd_add_left h3_vu).mp (hadd.symm ▸ h3_v)
              have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_u
              exact (by decide : ¬ 3 ∣ 2) h32
            · have hp_ndvd_u : ¬ p ∣ u := fun hpu ↦ by
                have hp_u1 : p ∣ u - 1 := dvd_trans hpu1 (Nat.div_dvd_of_dvd hg_u)
                have h1 : p ∣ 1 := (Nat.dvd_add_right hp_u1).mp (by
                  have : (u - 1) + 1 = u := by omega
                  rwa [this])
                exact hp.not_dvd_one h1
              have hpv1 : p ∣ (v - 1) / g := (hp.dvd_mul.mp hpC).resolve_left hp_ndvd_u
              have hcop_div : Nat.Coprime ((u - 1) / g) ((v - 1) / g) :=
                Nat.coprime_div_gcd_div_gcd hg_pos
              exact hp.not_dvd_one (by rw [← hcop_div.gcd_eq_one]; exact Nat.dvd_gcd hpu1 hpv1)
        have hvan_j : MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) P = 0 := by
          by_contra hne
          have hJ := hbound A B c hA_pos hB_pos hABc hcop hne
          set W : ℕ := u * v * ((v - 1) / g)
          have hW_pos : 0 < W := Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
            (Nat.div_pos (Nat.le_of_dvd (by omega) hg_v) hg_pos)
          have hprod_c : ∏ i : Fin 3, c i = u * W := by
            rw [Fin.prod_univ_three]
            change u * v * (u * ((v - 1) / g)) = u * (u * v * ((v - 1) / g))
            ring
          let M_rad : ℕ := 6 * (u - 1) * ((v - 1) / g) * ((v - u) / g)
          have hM_rad_pos : 0 < M_rad :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
              (Nat.div_pos (Nat.le_of_dvd (by omega) hg_v) hg_pos))
              (Nat.div_pos (Nat.le_of_dvd (by omega) hg_vu) hg_pos)
          have hrad_le_M : radical (∏ i : Fin 3, A i * B i * c i) ≤ M_rad := by
            refine radical_le_of_prime_dvd_pvd hM_rad_pos fun p hp hpdvd ↦ ?_
            obtain ⟨i, -, hp_i⟩ := (prime_dvd_prod_iff_pvd Finset.univ _ hp).mp hpdvd
            have hp_u : p ∣ u → p ∣ M_rad := fun h ↦
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans (hp.dvd_of_dvd_pow h) (by decide : 2 ∣ 6)) _) _) _
            have hp_v : p ∣ v → p ∣ M_rad := fun h ↦
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans (hp.dvd_of_dvd_pow h) (by decide : 3 ∣ 6)) _) _) _
            have hp_u1 : p ∣ u - 1 → p ∣ M_rad := fun h ↦
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 6) _) _
            have hp_v1g : p ∣ (v - 1) / g → p ∣ M_rad := fun h ↦
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
            have hp_v1 : p ∣ v - 1 → p ∣ M_rad := fun h ↦ by
              rw [← Nat.mul_div_cancel' hg_v] at h
              rcases hp.dvd_mul.mp h with hpg | hpd
              · exact hp_u1 (dvd_trans hpg hg_u)
              · exact hp_v1g hpd
            fin_cases i
            · change p ∣ 1 * (u - 1) * u at hp_i; rw [one_mul] at hp_i
              rcases hp.dvd_mul.mp hp_i with h1 | h2
              · exact hp_u1 h1
              · exact hp_u h2
            · change p ∣ 1 * (v - 1) * v at hp_i; rw [one_mul] at hp_i
              rcases hp.dvd_mul.mp hp_i with h1 | h2
              · exact hp_v1 h1
              · exact hp_v h2
            · change p ∣ v * ((u - 1) / g) * ((v - u) / g) * (u * ((v - 1) / g)) at hp_i
              rcases hp.dvd_mul.mp hp_i with h1 | h2
              · rcases hp.dvd_mul.mp h1 with h1a | h1b
                · rcases hp.dvd_mul.mp h1a with hpv' | hpu1'
                  · exact hp_v hpv'
                  · exact hp_u1 (dvd_trans hpu1' (Nat.div_dvd_of_dvd hg_u))
                · exact dvd_mul_of_dvd_right h1b _
              · rcases hp.dvd_mul.mp h2 with hpu' | hpv1'
                · exact hp_u hpu'
                · exact hp_v1g hpv1'
          have hM_rad_le : M_rad ≤ 6 * W := by
            dsimp only [M_rad, W]
            have h1 : u - 1 ≤ u := Nat.sub_le u 1
            have h2 : (v - u) / g ≤ v := le_trans (Nat.div_le_self _ _) (Nat.sub_le v u)
            calc
              6 * (u - 1) * ((v - 1) / g) * ((v - u) / g)
                  = 6 * ((u - 1) * ((v - u) / g)) * ((v - 1) / g) := by ring
              _ ≤ 6 * (u * v) * ((v - 1) / g) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.mul_le_mul h1 h2))
              _ = 6 * (u * v * ((v - 1) / g)) := by ring
          have hW_le : W ≤ 3 ^ (2 * (K_deg + 1)) * u ^ 3 := by
            have hv1g : (v - 1) / g ≤ v := le_trans (Nat.div_le_self _ _) (Nat.sub_le v 1)
            calc
              W = u * v * ((v - 1) / g) := rfl
              _ ≤ u * v * v := Nat.mul_le_mul_left _ hv1g
              _ = u * v ^ 2 := by ring
              _ ≤ u * (3 ^ (K_deg + 1) * u) ^ 2 := Nat.mul_le_mul_left u (Nat.pow_le_pow_left hv_le 2)
              _ = 3 ^ (2 * (K_deg + 1)) * u ^ 3 := by
                  rw [mul_pow, ← pow_mul, mul_comm (K_deg + 1) 2]; ring
          have hu_rpos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
          have hW_rpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
          have hprod_r : (∏ i : Fin 3, (c i : ℝ)) = (u : ℝ) * (W : ℝ) := by
            have hc : ((∏ i : Fin 3, c i : ℕ) : ℝ) = ((u * W : ℕ) : ℝ) := by rw [hprod_c]
            simpa only [Nat.cast_prod, Nat.cast_mul] using hc
          rw [hprod_r, Real.mul_rpow hu_rpos.le hW_rpos.le] at hJ
          have hrad_r : (radical (∏ i : Fin 3, A i * B i * c i) : ℝ) ≤ 6 * (W : ℝ) := by
            have hc : (radical (∏ i : Fin 3, A i * B i * c i) : ℝ) ≤ ((6 * W : ℕ) : ℝ) :=
              Nat.cast_le.mpr (hrad_le_M.trans hM_rad_le)
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
          have hu1η_le : (u : ℝ) ^ (1 - η) ≤ 6 * C * (W : ℝ) ^ η := by
            have hmul : (u : ℝ) ^ (1 - η) * (W : ℝ) ^ (1 - η) ≤
                (6 * C * (W : ℝ) ^ η) * (W : ℝ) ^ (1 - η) := by
              have hW_split : (W : ℝ) ^ η * (W : ℝ) ^ (1 - η) = (W : ℝ) := by
                rw [← Real.rpow_add hW_rpos, add_sub_cancel, Real.rpow_one]
              calc
                (u : ℝ) ^ (1 - η) * (W : ℝ) ^ (1 - η)
                    ≤ C * (radical (∏ i : Fin 3, A i * B i * c i) : ℝ) := hJ
                _ ≤ C * (6 * (W : ℝ)) := mul_le_mul_of_nonneg_left hrad_r hC.le
                _ = (6 * C * (W : ℝ) ^ η) * (W : ℝ) ^ (1 - η) := by rw [mul_assoc, hW_split]; ring
            exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hW_rpos _)
          have hWη_le : (W : ℝ) ^ η ≤
              ((3 ^ (2 * (K_deg + 1)) : ℕ) : ℝ) ^ η * (u : ℝ) ^ (3 * η) := by
            have hWr : (W : ℝ) ≤ ((3 ^ (2 * (K_deg + 1)) : ℕ) : ℝ) * (u : ℝ) ^ 3 := by
              have hc : (W : ℝ) ≤ ((3 ^ (2 * (K_deg + 1)) * u ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hW_le
              simpa only [Nat.cast_mul, Nat.cast_pow] using hc
            have hr := Real.rpow_le_rpow hW_rpos.le hWr hη0.le
            rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hu_rpos.le 3),
              ← Real.rpow_natCast (u : ℝ) 3, ← Real.rpow_mul hu_rpos.le] at hr
            simpa only [Nat.cast_ofNat] using hr
          have hu4η_le : (u : ℝ) ^ (1 - 4 * η) ≤ K_const := by
            have hmul : (u : ℝ) ^ (1 - 4 * η) * (u : ℝ) ^ (3 * η) ≤
                K_const * (u : ℝ) ^ (3 * η) := by
              have hu_split : (u : ℝ) ^ (1 - 4 * η) * (u : ℝ) ^ (3 * η) = (u : ℝ) ^ (1 - η) := by
                rw [← Real.rpow_add hu_rpos]; congr 1; ring
              rw [hu_split]
              calc
                (u : ℝ) ^ (1 - η) ≤ 6 * C * (W : ℝ) ^ η := hu1η_le
                _ ≤ 6 * C * (((3 ^ (2 * (K_deg + 1)) : ℕ) : ℝ) ^ η * (u : ℝ) ^ (3 * η)) :=
                    mul_le_mul_of_nonneg_left hWη_le (by positivity)
                _ = K_const * (u : ℝ) ^ (3 * η) := by dsimp only [K_const]; ring
            exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hu_rpos _)
          linarith [hm₀_gt m hm]
        have hv_q_ne1 : rootFn j ≠ 1 := by
          dsimp only [rootFn]
          have hvq : (3 : ℚ) ≤ ((3 ^ (n₀ + j) : ℕ) : ℚ) := by exact_mod_cast hv_ge3
          intro h1
          have hv0 : ((3 ^ (n₀ + j) : ℕ) : ℚ) ≠ 0 := by linarith
          field_simp [hv0] at h1
          linarith
        have hev_j : Φ.eval (rootFn j) = 0 := by
          rw [hΦ_eval (rootFn j) hv_q_ne1]
          have hpt : (![uq, rootFn j, (1 - uq) / (1 - rootFn j)] : Fin 3 → ℚ) =
              (fun i ↦ (A i : ℚ) / (c i : ℚ)) := by
            funext i; fin_cases i
            · change uq = ((1 : ℕ) : ℚ) / (u : ℚ); simp [uq]
            · change rootFn j = ((1 : ℕ) : ℚ) / (v : ℚ); simp [rootFn, v]
            · have huq_ne : (u : ℚ) ≠ 0 := by positivity
              have hvq_ne : ((v : ℕ) : ℚ) ≠ 0 := by positivity
              have hgq_ne : (g : ℚ) ≠ 0 := by positivity
              have hv1_ne : ((v : ℕ) : ℚ) - 1 ≠ 0 := by
                have : (3 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv_ge3
                linarith
              have hgu_q : (g : ℚ) * (((u - 1) / g : ℕ) : ℚ) = (u : ℚ) - 1 := by
                have hnat : g * ((u - 1) / g) = u - 1 := Nat.mul_div_cancel' hg_u
                have hc : ((g * ((u - 1) / g) : ℕ) : ℚ) = ((u - 1 : ℕ) : ℚ) := by rw [hnat]
                rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one] at hc
                exact hc
              have hgv_q : (g : ℚ) * (((v - 1) / g : ℕ) : ℚ) = (v : ℚ) - 1 := by
                have hnat : g * ((v - 1) / g) = v - 1 := Nat.mul_div_cancel' hg_v
                have hc : ((g * ((v - 1) / g) : ℕ) : ℚ) = ((v - 1 : ℕ) : ℚ) := by rw [hnat]
                rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hc
                exact hc
              have hdiv_u : (((u - 1) / g : ℕ) : ℚ) = ((u : ℚ) - 1) / (g : ℚ) := by
                rw [eq_div_iff hgq_ne, mul_comm]; exact hgu_q
              have hdiv_v : (((v - 1) / g : ℕ) : ℚ) = ((v : ℚ) - 1) / (g : ℚ) := by
                rw [eq_div_iff hgq_ne, mul_comm]; exact hgv_q
              change (1 - 1 / (u : ℚ)) / (1 - 1 / (v : ℚ)) =
                ((v * ((u - 1) / g) : ℕ) : ℚ) / ((u * ((v - 1) / g) : ℕ) : ℚ)
              rw [Nat.cast_mul, Nat.cast_mul, hdiv_u, hdiv_v]
              field_simp [huq_ne, hvq_ne, hgq_ne, hv1_ne]
          rw [hpt, hvan_j, mul_zero]
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hΦ_ne).mpr hev_j)
      have hcard1 : S_roots.card = K_deg + 1 := by
        rw [Finset.card_image_of_injective _ hroot_inj, Finset.card_range]
      have hcard2 : Φ.roots.toFinset.card ≤ Φ.natDegree :=
        le_trans (Multiset.toFinset_card_le Φ.roots) (Polynomial.card_roots' Φ)
      have hcard3 : S_roots.card ≤ Φ.roots.toFinset.card := Finset.card_le_card hS_sub
      omega
    have hev := hΦ_eval x₁ hx₁
    rw [hΦ0, Polynomial.eval_zero] at hev
    have h1x₁ : (1 - x₁) ^ D₂ ≠ 0 := pow_ne_zero D₂ (sub_ne_zero.mpr hx₁.symm)
    exact (mul_eq_zero.mp hev.symm).resolve_left h1x₁
  -- Lift from `x₀ = 1 / 2^m` (`m ≥ m₀`) to all `x₀ : ℚ`.
  let Ψ : Polynomial ℚ := MvPolynomial.aeval
    (![Polynomial.X, Polynomial.C x₁, (1 - Polynomial.X) * Polynomial.C ((1 - x₁)⁻¹)] :
      Fin 3 → Polynomial ℚ) P
  have hΨ0 : Ψ = 0 := by
    refine polynomial_eq_zero_of_injective_roots Ψ (fun m ↦ (1 : ℚ) / ((2 ^ m : ℕ) : ℚ))
      inv_two_pow_rat_injective_pvd m₀ fun m hm ↦ ?_
    dsimp only [Ψ]
    rw [eval_poly_aeval_pvd]
    have hfun : (fun i : Fin 3 ↦ Polynomial.eval ((1 : ℚ) / ((2 ^ m : ℕ) : ℚ))
        (![Polynomial.X, Polynomial.C x₁, (1 - Polynomial.X) * Polynomial.C ((1 - x₁)⁻¹)] i)) =
        ![(1 : ℚ) / ((2 ^ m : ℕ) : ℚ), x₁,
          (1 - (1 : ℚ) / ((2 ^ m : ℕ) : ℚ)) / (1 - x₁)] := by
      funext i; fin_cases i
      · simp
      · simp
      · simp [div_eq_mul_inv]
    rw [hfun]
    exact hvan_m m hm
  have hev0 : Ψ.eval x₀ = 0 := by rw [hΨ0, Polynomial.eval_zero]
  dsimp only [Ψ] at hev0
  rw [eval_poly_aeval_pvd] at hev0
  have hfun0 : (fun i : Fin 3 ↦ Polynomial.eval x₀
      (![Polynomial.X, Polynomial.C x₁, (1 - Polynomial.X) * Polynomial.C ((1 - x₁)⁻¹)] i)) =
      ![x₀, x₁, (1 - x₀) / (1 - x₁)] := by
    funext i; fin_cases i
    · simp
    · simp
    · simp [div_eq_mul_inv]
  rwa [hfun0] at hev0

/-- **Emptiness of all 8 sign flips of the cross-ratio surface on distinct odd prime powers**:
For injective odd primes `q : Fin 3 → ℕ`, `∀ i, 1 ≤ e i`, and `x i = 1 / (q i)^(2 e i + 1)`,
NONE of the 8 equations `Y 0 = Y 1 * Y 2` with `Y i ∈ {x i, 1 - x i}` holds! -/
theorem cross_surface_all_eight_flips_empty_on_distinct_prime_pows
    (q e : Fin 3 → ℕ) (hq_inj : Function.Injective q)
    (hq_prime : ∀ i, (q i).Prime) (hq_odd : ∀ i, Odd (q i)) (he : ∀ i, 1 ≤ e i)
    (s : Fin 3 → Bool) :
    let x : Fin 3 → ℚ := fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))
    let Y : Fin 3 → ℚ := fun i ↦ if s i then 1 - x i else x i
    Y 0 ≠ Y 1 * Y 2 := by
  intro x Y heq
  let X : Fin 3 → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
  have hX27 : ∀ i : Fin 3, 27 ≤ X i := fun i ↦ odd_prime_pow_ge_27 (hq_prime i) (hq_odd i) (he i)
  have hXq_pos : ∀ i : Fin 3, (0 : ℚ) < (X i : ℚ) := fun i ↦ by
    have := hX27 i; positivity
  have hx_eq : ∀ i : Fin 3, x i = 1 / (X i : ℚ) := fun i ↦ by simp [x, X]
  have hx_le : ∀ i : Fin 3, x i ≤ 1 / 27 := fun i ↦ by
    rw [hx_eq i]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hX27 i)
  have hx_pos : ∀ i : Fin 3, 0 < x i := fun i ↦ by
    rw [hx_eq i]; exact one_div_pos.mpr (hXq_pos i)
  have hndvd_other : ∀ {i j : Fin 3}, i ≠ j → ¬ (q i ∣ X j) := by
    intro i j hij hd
    exact hij (hq_inj ((Nat.prime_dvd_prime_iff_eq (hq_prime i) (hq_prime j)).mp
      ((hq_prime i).dvd_of_dvd_pow hd)))
  have hndvd_pred : ∀ i : Fin 3, ¬ (q i ∣ X i - 1) := fun i hd ↦ by
    have hq_Xi : q i ∣ X i := dvd_pow_self (q i) (by omega)
    have h1 : q i ∣ 1 := (Nat.dvd_add_right hd).mp (by
      have : (X i - 1) + 1 = X i := by have := hX27 i; omega
      rwa [this])
    exact (hq_prime i).not_dvd_one h1
  have hq_dvd_X : ∀ i : Fin 3, q i ∣ X i := fun i ↦ dvd_pow_self (q i) (by omega)
  dsimp only [Y] at heq
  cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs2 : s 2 <;> simp only [hs0, hs1, hs2,
    Bool.false_eq_true, ↓reduceIte] at heq
  · -- (false, false, false): `1/X₀ = 1/(X₁*X₂) ⟹ X₁ * X₂ = X₀`
    rw [hx_eq 0, hx_eq 1, hx_eq 2] at heq
    have h1 : ((X 1 * X 2 : ℕ) : ℚ) = (X 0 : ℚ) := by
      rw [Nat.cast_mul]; field_simp [(hXq_pos 0).ne', (hXq_pos 1).ne', (hXq_pos 2).ne'] at heq; linarith
    have hnat : X 1 * X 2 = X 0 := Nat.cast_injective h1
    exact hndvd_other (i := 1) (j := 0) (by decide) (hnat ▸ dvd_mul_right (X 1) (X 2) |> dvd_trans (hq_dvd_X 1))
  · -- (false, false, true): `1/X₀ = (1/X₁)*(1 - 1/X₂) ⟹ X₁ * X₂ = X₀ * (X₂ - 1)`
    rw [hx_eq 0, hx_eq 1, hx_eq 2] at heq
    have h1 : ((X 1 * X 2 : ℕ) : ℚ) = ((X 0 * (X 2 - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by have := hX27 2; omega), Nat.cast_one]
      field_simp [(hXq_pos 0).ne', (hXq_pos 1).ne', (hXq_pos 2).ne'] at heq; linarith
    have hnat : X 1 * X 2 = X 0 * (X 2 - 1) := Nat.cast_injective h1
    have hq2_dvd : q 2 ∣ X 0 * (X 2 - 1) := hnat ▸ dvd_mul_of_dvd_right (hq_dvd_X 2) (X 1)
    rcases (hq_prime 2).dvd_mul.mp hq2_dvd with h0 | h2
    · exact hndvd_other (i := 2) (j := 0) (by decide) h0
    · exact hndvd_pred 2 h2
  · -- (false, true, false): `1/X₀ = (1 - 1/X₁)*(1/X₂) ⟹ X₁ * X₂ = X₀ * (X₁ - 1)`
    rw [hx_eq 0, hx_eq 1, hx_eq 2] at heq
    have h1 : ((X 1 * X 2 : ℕ) : ℚ) = ((X 0 * (X 1 - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by have := hX27 1; omega), Nat.cast_one]
      field_simp [(hXq_pos 0).ne', (hXq_pos 1).ne', (hXq_pos 2).ne'] at heq; linarith
    have hnat : X 1 * X 2 = X 0 * (X 1 - 1) := Nat.cast_injective h1
    have hq1_dvd : q 1 ∣ X 0 * (X 1 - 1) := hnat ▸ dvd_mul_of_dvd_left (hq_dvd_X 1) (X 2)
    rcases (hq_prime 1).dvd_mul.mp hq1_dvd with h0 | h1'
    · exact hndvd_other (i := 1) (j := 0) (by decide) h0
    · exact hndvd_pred 1 h1'
  · -- (false, true, true): size contradiction `x 0 ≤ 1/27 < (26/27)^2 ≤ (1 - x 1)(1 - x 2)`
    nlinarith [hx_le 0, hx_le 1, hx_le 2, hx_pos 1, hx_pos 2]
  · -- (true, false, false): size contradiction `26/27 ≤ 1 - x 0` vs `x 1 * x 2 ≤ 1/27^2`
    nlinarith [hx_le 0, hx_le 1, hx_le 2, hx_pos 1, hx_pos 2]
  · -- (true, false, true): size contradiction `26/27 ≤ 1 - x 0` vs `x 1 * (1 - x 2) ≤ 1/27`
    nlinarith [hx_le 0, hx_le 1, hx_le 2, hx_pos 1, hx_pos 2]
  · -- (true, true, false): size contradiction `26/27 ≤ 1 - x 0` vs `(1 - x 1) * x 2 ≤ 1/27`
    nlinarith [hx_le 0, hx_le 1, hx_le 2, hx_pos 1, hx_pos 2]
  · -- (true, true, true): `(X₀ - 1) * X₁ * X₂ = X₀ * (X₁ - 1) * (X₂ - 1) ⟹ q 0 ∣ (X₀ - 1) * X₁ * X₂`
    rw [hx_eq 0, hx_eq 1, hx_eq 2] at heq
    have h1 : (((X 0 - 1) * X 1 * X 2 : ℕ) : ℚ) = ((X 0 * (X 1 - 1) * (X 2 - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by have := hX27 0; omega), Nat.cast_sub (by have := hX27 1; omega),
        Nat.cast_sub (by have := hX27 2; omega), Nat.cast_one]
      field_simp [(hXq_pos 0).ne', (hXq_pos 1).ne', (hXq_pos 2).ne'] at heq; linarith
    have hnat : (X 0 - 1) * X 1 * X 2 = X 0 * (X 1 - 1) * (X 2 - 1) := Nat.cast_injective h1
    have hq0_dvd : q 0 ∣ (X 0 - 1) * X 1 * X 2 :=
      hnat ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hq_dvd_X 0) _) _
    rcases (hq_prime 0).dvd_mul.mp hq0_dvd with h01 | h2
    · rcases (hq_prime 0).dvd_mul.mp h01 with h0 | h1'
      · exact hndvd_pred 0 h0
      · exact hndvd_other (i := 0) (j := 1) (by decide) h1'
    · exact hndvd_other (i := 0) (j := 2) (by decide) h2

/-! ### Block 2 — Complete Classification of Binomials, Trinomials & Affine Hyperplanes -/

/-- Pure `ℚ` bound: `|r| ≤ (r.num.natAbs : ℚ)`. -/
private theorem rat_abs_le_num_natAbs_pvd (r : ℚ) : |r| ≤ (r.num.natAbs : ℚ) := by
  have h1 : |r| = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den r]
    rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h1]
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast r.pos)

/-- Pure `ℝ` integer-power elimination helper for *abc*-type inequalities:
from `T < C * P ^ (1 + 1/m)` and `P ^ a ≤ T ^ b` with `b * (m + 1) < a * m`,
deduce `T ^ (a * m - b * (m + 1)) < C ^ (a * m)`. -/
private theorem pow_bound_of_rpow_pvd {T C P : ℝ} {a b m : ℕ}
    (hT : 0 < T) (hC : 0 < C) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a)
    (h1 : T < C * P ^ (1 + (1 : ℝ) / (m : ℝ)))
    (h2 : P ^ a ≤ T ^ b)
    (hgap : b * (m + 1) < a * m) :
    T ^ (a * m - b * (m + 1)) < C ^ (a * m) := by
  have ham_pos : 0 < a * m := Nat.mul_pos ha hm
  have hpow : T ^ (a * m) < (C * P ^ (1 + (1 : ℝ) / (m : ℝ))) ^ (a * m) :=
    pow_lt_pow_left₀ h1 hT.le ham_pos.ne'
  have hP_simp : (P ^ (1 + (1 : ℝ) / (m : ℝ))) ^ (a * m) = P ^ (a * (m + 1)) := by
    rw [← Real.rpow_natCast (P ^ _), ← Real.rpow_mul hP.le]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hexp : (1 + (1 : ℝ) / (m : ℝ)) * ((a * m : ℕ) : ℝ) = ((a * (m + 1) : ℕ) : ℝ) := by
      push_cast; field_simp [hm_ne]
    rw [hexp, Real.rpow_natCast]
  have hP_le : P ^ (a * (m + 1)) ≤ T ^ (b * (m + 1)) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hP.le a) h2 (m + 1)
  have hcomb : T ^ (a * m) < C ^ (a * m) * T ^ (b * (m + 1)) := by
    calc
      T ^ (a * m) < C ^ (a * m) * (P ^ (1 + (1 : ℝ) / (m : ℝ))) ^ (a * m) := by
            rwa [mul_pow] at hpow
      _ = C ^ (a * m) * P ^ (a * (m + 1)) := by rw [hP_simp]
      _ ≤ C ^ (a * m) * T ^ (b * (m + 1)) :=
            mul_le_mul_of_nonneg_left hP_le (pow_nonneg hC.le _)
  have hsplit : T ^ (a * m - b * (m + 1)) * T ^ (b * (m + 1)) = T ^ (a * m) := by
    rw [← pow_add, Nat.sub_add_cancel hgap.le]
  rw [← hsplit] at hcomb
  exact lt_of_mul_lt_mul_right hcomb (pow_nonneg hT.le _)

/-- **[Theorem B1 — Unconditional Binomial Bound on Distinct Prime Powers]**:
100% unconditional in `ℕ`/`ℚ`: any vanishing binomial
`c₁ * ∏ (1 / q_i^(2e_i+1))^(a_i) + c₂ * ∏ (1 / q_i^(2e_i+1))^(b_i) = 0` (`c₁, c₂ ≠ 0`)
on distinct primes `q_i` with `1 ≤ e_i` unconditionally bounds every differing coordinate
`q_i^(2e_i+1) ≤ max (-c₁ / c₂).num.natAbs (-c₁ / c₂).den`, and forces `a = b` when `c₁ + c₂ = 0`. -/
theorem binomial_distinct_prime_pow_bound {k : ℕ}
    (c₁ c₂ : ℚ) (_hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (a b : Fin k → ℕ) (q e : Fin k → ℕ)
    (hq_prime : ∀ i, (q i).Prime) (hq_inj : Function.Injective q)
    (he : ∀ i, 1 ≤ e i)
    (hvan : c₁ * (∏ i : Fin k, ((1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) ^ a i) +
      c₂ * (∏ i : Fin k, ((1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) ^ b i) = 0) :
    (∀ i : Fin k, a i ≠ b i →
      q i ^ (2 * e i + 1) ≤ max (-c₁ / c₂).num.natAbs (-c₁ / c₂).den) ∧
    (c₁ + c₂ = 0 → a = b) := by
  let X : Fin k → ℕ := fun i ↦ q i ^ (2 * e i + 1)
  have hX_ge8 : ∀ i : Fin k, 8 ≤ X i := fun i ↦ by
    dsimp only [X]
    have hq2 : 2 ≤ q i := (hq_prime i).two_le
    have h3 : 3 ≤ 2 * e i + 1 := by have := he i; omega
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (2 * e i + 1) := Nat.pow_le_pow_right (by decide) h3
      _ ≤ q i ^ (2 * e i + 1) := Nat.pow_le_pow_left hq2 _
  have hX_pos : ∀ i : Fin k, 0 < X i := fun i ↦ by have := hX_ge8 i; omega
  have hXq_ne : ∀ i : Fin k, (X i : ℚ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hX_pos i).ne'
  let M : Fin k → ℕ := fun i ↦ max (a i) (b i)
  let N : ℕ := ∏ i : Fin k, X i ^ (a i - b i)
  let D : ℕ := ∏ i : Fin k, X i ^ (b i - a i)
  have hN_pos : 0 < N := Finset.prod_pos fun i _ ↦ pow_pos (hX_pos i) _
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ pow_pos (hX_pos i) _
  have hcop : Nat.Coprime N D := by
    refine Nat.coprime_of_dvd fun p hp hpN hpD ↦ ?_
    obtain ⟨i, -, hpi⟩ := (prime_dvd_prod_iff_pvd Finset.univ _ hp).mp hpN
    obtain ⟨j, -, hpj⟩ := (prime_dvd_prod_iff_pvd Finset.univ _ hp).mp hpD
    have hi_pos : 0 < a i - b i := by
      by_contra h0
      have hze : a i - b i = 0 := by omega
      rw [hze, pow_zero] at hpi
      exact hp.not_dvd_one hpi
    have hj_pos : 0 < b j - a j := by
      by_contra h0
      have hze : b j - a j = 0 := by omega
      rw [hze, pow_zero] at hpj
      exact hp.not_dvd_one hpj
    have hpi_q : p = q i :=
      (Nat.prime_dvd_prime_iff_eq hp (hq_prime i)).mp
        (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hpi))
    have hpj_q : p = q j :=
      (Nat.prime_dvd_prime_iff_eq hp (hq_prime j)).mp
        (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hpj))
    have hij : i = j := hq_inj (hpi_q.symm.trans hpj_q)
    subst hij
    omega
  -- Clear denominators by `∏ i, (X i : ℚ) ^ M i`.
  have hmul_a : (∏ i : Fin k, (X i : ℚ) ^ M i) *
      (∏ i : Fin k, ((1 : ℚ) / (X i : ℚ)) ^ a i) = (D : ℚ) := by
    rw [← Finset.prod_mul_distrib]
    dsimp only [D]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [one_div, inv_pow]
    have hsub : (b i - a i) + a i = M i := by dsimp only [M]; omega
    rw [← hsub, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hXq_ne i)), mul_one]
    conv_rhs => rw [Nat.cast_pow]
  have hmul_b : (∏ i : Fin k, (X i : ℚ) ^ M i) *
      (∏ i : Fin k, ((1 : ℚ) / (X i : ℚ)) ^ b i) = (N : ℚ) := by
    rw [← Finset.prod_mul_distrib]
    dsimp only [N]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [one_div, inv_pow]
    have hsub : (a i - b i) + b i = M i := by dsimp only [M]; omega
    rw [← hsub, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hXq_ne i)), mul_one]
    conv_rhs => rw [Nat.cast_pow]
  have hclear : c₁ * (D : ℚ) + c₂ * (N : ℚ) = 0 := by
    have hvan' : c₁ * (∏ i : Fin k, ((1 : ℚ) / (X i : ℚ)) ^ a i) +
        c₂ * (∏ i : Fin k, ((1 : ℚ) / (X i : ℚ)) ^ b i) = 0 := by
      simpa only [X, Nat.cast_pow] using hvan
    have h0 := congrArg (fun z ↦ (∏ i : Fin k, (X i : ℚ) ^ M i) * z) hvan'
    rw [mul_zero, mul_add] at h0
    have h1 : (∏ i : Fin k, (X i : ℚ) ^ M i) *
        (c₁ * ∏ i : Fin k, ((1 : ℚ) / (X i : ℚ)) ^ a i) = c₁ * (D : ℚ) := by
      rw [← mul_assoc, mul_comm _ c₁, mul_assoc, hmul_a]
    have h2 : (∏ i : Fin k, (X i : ℚ) ^ M i) *
        (c₂ * ∏ i : Fin k, ((1 : ℚ) / (X i : ℚ)) ^ b i) = c₂ * (N : ℚ) := by
      rw [← mul_assoc, mul_comm _ c₂, mul_assoc, hmul_b]
    rw [h1, h2] at h0
    exact h0
  set r : ℚ := -c₁ / c₂
  have hr_eq : r = (N : ℚ) / (D : ℚ) := by
    have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    dsimp only [r]
    field_simp [hc₂, hDq]
    linarith
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hcross_q : ((N * r.den : ℕ) : ℚ) = ((r.num.natAbs * D : ℕ) : ℚ) := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) = (N : ℚ) / (D : ℚ) := by
      rw [Rat.num_div_den, hr_eq]
    have hnum_eq : (r.num : ℚ) = (r.num.natAbs : ℚ) := by
      have h : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hr_num_pos.le
      conv_lhs => rw [← h]
      rw [Int.cast_natCast]
    rw [hnum_eq] at h1
    have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hrden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    push_cast
    field_simp [hDq, hrden] at h1
    linarith
  have hcross : N * r.den = r.num.natAbs * D := Nat.cast_injective hcross_q
  have hN_eq : N = r.num.natAbs := by
    have h1 : N ∣ r.num.natAbs := hcop.dvd_of_dvd_mul_right ⟨r.den, hcross.symm⟩
    have h2 : r.num.natAbs ∣ N :=
      r.reduced.dvd_of_dvd_mul_right ⟨D, by rw [hcross, mul_comm]⟩
    exact Nat.dvd_antisymm h1 h2
  have hD_eq : D = r.den := by
    have h1 : D ∣ r.den := hcop.symm.dvd_of_dvd_mul_left ⟨r.num.natAbs, by rw [hcross, mul_comm]⟩
    have h2 : r.den ∣ D := r.reduced.symm.dvd_of_dvd_mul_left ⟨N, by rw [← hcross, mul_comm]⟩
    exact Nat.dvd_antisymm h1 h2
  have hpart1 : ∀ i : Fin k, a i ≠ b i → X i ≤ max r.num.natAbs r.den := by
    intro i hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hdvd : X i ∣ D :=
        dvd_trans (dvd_pow_self (X i) (by omega))
          (Finset.dvd_prod_of_mem (fun j ↦ X j ^ (b j - a j)) (Finset.mem_univ i))
      rw [hD_eq] at hdvd
      exact le_trans (Nat.le_of_dvd r.pos hdvd) (le_max_right _ _)
    · have hdvd : X i ∣ N :=
        dvd_trans (dvd_pow_self (X i) (by omega))
          (Finset.dvd_prod_of_mem (fun j ↦ X j ^ (a j - b j)) (Finset.mem_univ i))
      rw [hN_eq] at hdvd
      exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hr_num_pos.ne') hdvd) (le_max_left _ _)
  refine ⟨hpart1, fun hsum ↦ ?_⟩
  funext i
  by_contra hne
  have hr1 : r = 1 := by
    dsimp only [r]
    have hneg : -c₁ = c₂ := by linarith
    rw [hneg, div_self hc₂]
  have hle := hpart1 i hne
  rw [hr1] at hle
  have h11 : max (1 : ℚ).num.natAbs (1 : ℚ).den = 1 := by decide
  rw [h11] at hle
  have := hX_ge8 i
  omega

/-- Pure `ℤ` sign-split lemma for a vanishing sum of three nonzero integers. -/
private theorem int_three_sum_zero_natAbs_pvd {t₁ t₂ t₃ : ℤ}
    (_h1 : t₁ ≠ 0) (_h2 : t₂ ≠ 0) (_h3 : t₃ ≠ 0) (hsum : t₁ + t₂ + t₃ = 0) :
    t₁.natAbs + t₂.natAbs = t₃.natAbs ∨
    t₁.natAbs + t₃.natAbs = t₂.natAbs ∨
    t₂.natAbs + t₃.natAbs = t₁.natAbs := by
  omega

/-- Helper: applying `EffectiveABCConjectureStmt` to three positive naturals with one equal to the
sum of the other two and common divisor `G`. -/
private theorem abc_of_three_nat_sum_pvd (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b = c ∨ a + c = b ∨ b + c = a)
    (hR : 0 < R) (hR_dvd : ∀ p : ℕ, p.Prime → p ∣ a * b * c → p ∣ R)
    {G : ℕ} (hG_pos : 0 < G) (hGa : G ∣ a) (hGb : G ∣ b) (hGc : G ∣ c)
    (hcop_ab : Nat.Coprime (a / G) (b / G))
    {ε : ℝ} (hε : 0 < ε) :
    ((max a (max b c) : ℕ) : ℝ) < (G : ℝ) * K ε * (R : ℝ) ^ (1 + ε) := by
  have hstep : ∀ {x y z : ℕ}, 0 < x → 0 < y → 0 < z →
      x + y = z → G ∣ x → G ∣ y → G ∣ z → Nat.Coprime (x / G) (y / G) →
      (∀ p : ℕ, p.Prime → p ∣ x * y * z → p ∣ R) →
      (z : ℝ) < (G : ℝ) * K ε * (R : ℝ) ^ (1 + ε) := by
    intro x y z hx hy hz hxyz hGx hGy hGz hcop_xy hR'
    have hx' : 0 < x / G := Nat.div_pos (Nat.le_of_dvd hx hGx) hG_pos
    have hy' : 0 < y / G := Nat.div_pos (Nat.le_of_dvd hy hGy) hG_pos
    have hz' : 0 < z / G := Nat.div_pos (Nat.le_of_dvd hz hGz) hG_pos
    have hsum' : x / G + y / G = z / G := by
      have h1 : G * (x / G + y / G) = G * (z / G) := by
        rw [mul_add, Nat.mul_div_cancel' hGx, Nat.mul_div_cancel' hGy, Nat.mul_div_cancel' hGz, hxyz]
      exact Nat.eq_of_mul_eq_mul_left hG_pos h1
    have hrad : radical (x / G * (y / G) * (z / G)) ≤ R := by
      refine radical_le_of_prime_dvd_pvd hR fun p hp hpd ↦ hR' p hp ?_
      have hd1 : x / G ∣ x := Nat.div_dvd_of_dvd hGx
      have hd2 : y / G ∣ y := Nat.div_dvd_of_dvd hGy
      have hd3 : z / G ∣ z := Nat.div_dvd_of_dvd hGz
      exact dvd_trans hpd (mul_dvd_mul (mul_dvd_mul hd1 hd2) hd3)
    have habc := (hABC ε hε).2 (x / G) (y / G) (z / G) hx' hy' hsum' hcop_xy
    have hK_pos : 0 < K ε := (hABC ε hε).1
    have hrad_r : (radical (x / G * (y / G) * (z / G)) : ℝ) ^ (1 + ε) ≤ (R : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad) (by linarith)
    have hz_eq : (z : ℝ) = (G : ℝ) * ((z / G : ℕ) : ℝ) := by
      have hnat : z = G * (z / G) := (Nat.mul_div_cancel' hGz).symm
      exact_mod_cast hnat
    rw [hz_eq]
    calc
      (G : ℝ) * ((z / G : ℕ) : ℝ)
          < (G : ℝ) * (K ε * (radical (x / G * (y / G) * (z / G)) : ℝ) ^ (1 + ε)) :=
            mul_lt_mul_of_pos_left habc (Nat.cast_pos.mpr hG_pos)
      _ ≤ (G : ℝ) * (K ε * (R : ℝ) ^ (1 + ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_r hK_pos.le) (Nat.cast_nonneg _)
      _ = (G : ℝ) * K ε * (R : ℝ) ^ (1 + ε) := by ring
  rcases hsum with h1 | h2 | h3
  · have hmax : max a (max b c) = c := by omega
    rw [hmax]
    exact hstep ha hb hc h1 hGa hGb hGc hcop_ab hR_dvd
  · have hmax : max a (max b c) = b := by omega
    rw [hmax]
    have hcop_ac : Nat.Coprime (a / G) (c / G) := by
      have hsum' : a / G + c / G = b / G := by
        have h : G * (a / G + c / G) = G * (b / G) := by
          rw [mul_add, Nat.mul_div_cancel' hGa, Nat.mul_div_cancel' hGc, Nat.mul_div_cancel' hGb, h2]
        exact Nat.eq_of_mul_eq_mul_left hG_pos h
      rw [← hsum'] at hcop_ab
      exact Nat.coprime_self_add_right.mp hcop_ab
    exact hstep ha hc hb h2 hGa hGc hGb hcop_ac fun p hp hpd ↦
      hR_dvd p hp (by convert hpd using 1; ring)
  · have hmax : max a (max b c) = a := by omega
    rw [hmax]
    have hcop_bc : Nat.Coprime (b / G) (c / G) := by
      have hsum' : b / G + c / G = a / G := by
        have h : G * (b / G + c / G) = G * (a / G) := by
          rw [mul_add, Nat.mul_div_cancel' hGb, Nat.mul_div_cancel' hGc, Nat.mul_div_cancel' hGa, h3]
        exact Nat.eq_of_mul_eq_mul_left hG_pos h
      rw [← hsum'] at hcop_ab
      exact Nat.coprime_self_add_right.mp hcop_ab.symm
    exact hstep hb hc ha h3 hGb hGc hGa hcop_bc fun p hp hpd ↦
      hR_dvd p hp (by convert hpd using 1; ring)

/-- **[Theorem B2 — Complete Classification of Dimension-3 Trinomials on Distinct Odd Prime Powers]**:
Under `EffectiveABCConjectureStmt K`, for any vanishing trinomial `c₁ m₁ + c₂ m₂ + c₃ m₃ = 0`
(`c₁, c₂, c₃ ≠ 0`, distinct exponent vectors `a₁, a₂, a₃ : Fin 3 → ℕ`) on distinct odd prime powers
`x_i = 1 / q_i^(2 e_i + 1)` (`1 ≤ e_i`), there exists an explicit `B : ℕ` such that EITHER every
active coordinate `i ∈ S` satisfies `q_i^(2 e_i + 1) < B`, OR the trinomial is the unique 3-variable
elliptic cubic (`S = Finset.univ`, `∑ d_r ≤ 1` for all `r`, and `e 0 = e 1 = e 2 = 1`). -/
theorem trinomial_dim3_distinct_prime_pow_classification
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (c₁ c₂ c₃ : ℚ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (a₁ a₂ a₃ : Fin 3 → ℕ)
    (_hdist : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) :
    let S : Finset (Fin 3) :=
      Finset.univ.filter fun i ↦ ¬ (a₁ i = a₂ i ∧ a₂ i = a₃ i)
    let M_exp : Fin 3 → ℕ := fun i ↦ max (a₁ i) (max (a₂ i) (a₃ i))
    let d₁ : Fin 3 → ℕ := fun i ↦ M_exp i - a₁ i
    let d₂ : Fin 3 → ℕ := fun i ↦ M_exp i - a₂ i
    let d₃ : Fin 3 → ℕ := fun i ↦ M_exp i - a₃ i
    ∃ B : ℕ, ∀ (q e : Fin 3 → ℕ),
      (∀ i, (q i).Prime) → (∀ i, Odd (q i)) → Function.Injective q →
      (∀ i, 1 ≤ e i) →
      c₁ * (∏ i : Fin 3, ((1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) ^ a₁ i) +
      c₂ * (∏ i : Fin 3, ((1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) ^ a₂ i) +
      c₃ * (∏ i : Fin 3, ((1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) ^ a₃ i) = 0 →
      (∀ i ∈ S, q i ^ (2 * e i + 1) < B) ∨
      (S = Finset.univ ∧
        (∑ i : Fin 3, d₁ i) ≤ 1 ∧ (∑ i : Fin 3, d₂ i) ≤ 1 ∧ (∑ i : Fin 3, d₃ i) ≤ 1 ∧
        e 0 = 1 ∧ e 1 = 1 ∧ e 2 = 1) := by
  intro S M_exp d₁ d₂ d₃
  let L : ℕ := c₁.den * c₂.den * c₃.den
  let C₁ : ℤ := c₁.num * ((c₂.den * c₃.den : ℕ) : ℤ)
  let C₂ : ℤ := c₂.num * ((c₁.den * c₃.den : ℕ) : ℤ)
  let C₃ : ℤ := c₃.num * ((c₁.den * c₂.den : ℕ) : ℤ)
  have hC₁ : C₁ ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hc₁)
    (Int.natCast_ne_zero.mpr (Nat.mul_ne_zero c₂.den_nz c₃.den_nz))
  have hC₂ : C₂ ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hc₂)
    (Int.natCast_ne_zero.mpr (Nat.mul_ne_zero c₁.den_nz c₃.den_nz))
  have hC₃ : C₃ ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hc₃)
    (Int.natCast_ne_zero.mpr (Nat.mul_ne_zero c₁.den_nz c₂.den_nz))
  have hLC₁ : (L : ℚ) * c₁ = (C₁ : ℚ) := by
    conv_lhs => arg 2; rw [← Rat.num_div_den c₁]
    dsimp only [L, C₁]
    have hd1 : (c₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₁.den_nz
    push_cast; field_simp [hd1]
  have hLC₂ : (L : ℚ) * c₂ = (C₂ : ℚ) := by
    conv_lhs => arg 2; rw [← Rat.num_div_den c₂]
    dsimp only [L, C₂]
    have hd2 : (c₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₂.den_nz
    push_cast; field_simp [hd2]
  have hLC₃ : (L : ℚ) * c₃ = (C₃ : ℚ) := by
    conv_lhs => arg 2; rw [← Rat.num_div_den c₃]
    dsimp only [L, C₃]
    have hd3 : (c₃.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₃.den_nz
    push_cast; field_simp [hd3]
  let H : ℕ := C₁.natAbs * C₂.natAbs * C₃.natAbs
  have hH_pos : 0 < H :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hC₁) (Int.natAbs_pos.mpr hC₂))
      (Int.natAbs_pos.mpr hC₃)
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
  have hK4_pos : 0 < K (1 / (4 : ℝ)) := (hABC (1 / 4) (by norm_num)).1
  have hK12_pos : 0 < K (1 / (12 : ℝ)) := (hABC (1 / 12) (by norm_num)).1
  have hK15_pos : 0 < K (1 / (15 : ℝ)) := (hABC (1 / 15) (by norm_num)).1
  obtain ⟨B₁, hB₁⟩ := exists_nat_gt (((H : ℝ) ^ 3 * K (1 / 4)) ^ 12)
  obtain ⟨B₂, hB₂⟩ := exists_nat_gt (((H : ℝ) ^ 3 * K (1 / 12)) ^ 72)
  obtain ⟨B₃, hB₃⟩ := exists_nat_gt (((H : ℝ) ^ 3 * K (1 / 15)) ^ 225)
  refine ⟨max (max B₁ B₂) B₃ + 1, fun q e hq_prime _hq_odd hq_inj he hvan ↦ ?_⟩
  let X : Fin 3 → ℕ := fun i ↦ q i ^ (2 * e i + 1)
  have hX_pos : ∀ i, 0 < X i := fun i ↦ pow_pos (hq_prime i).pos _
  have hXq_ne : ∀ i, (X i : ℚ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hX_pos i).ne'
  let u₁ : ℕ := ∏ i : Fin 3, X i ^ d₁ i
  let u₂ : ℕ := ∏ i : Fin 3, X i ^ d₂ i
  let u₃ : ℕ := ∏ i : Fin 3, X i ^ d₃ i
  have hu₁_pos : 0 < u₁ := Finset.prod_pos fun i _ ↦ pow_pos (hX_pos i) _
  have hu₂_pos : 0 < u₂ := Finset.prod_pos fun i _ ↦ pow_pos (hX_pos i) _
  have hu₃_pos : 0 < u₃ := Finset.prod_pos fun i _ ↦ pow_pos (hX_pos i) _
  -- Clear denominators to obtain `C₁ * u₁ + C₂ * u₂ + C₃ * u₃ = 0` in `ℤ`.
  have hclear_prod : ∀ (a : Fin 3 → ℕ), (∀ i, a i ≤ M_exp i) →
      (∏ i : Fin 3, (X i : ℚ) ^ M_exp i) * (∏ i : Fin 3, ((1 : ℚ) / (X i : ℚ)) ^ a i) =
        ((∏ i : Fin 3, X i ^ (M_exp i - a i) : ℕ) : ℚ) := by
    intro a ha
    rw [← Finset.prod_mul_distrib, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [one_div, inv_pow]
    have hsub : (M_exp i - a i) + a i = M_exp i := Nat.sub_add_cancel (ha i)
    conv_lhs => rw [← hsub]
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hXq_ne i)), mul_one]
    conv_rhs => rw [Nat.cast_pow]
  have hsum_int : C₁ * (u₁ : ℤ) + C₂ * (u₂ : ℤ) + C₃ * (u₃ : ℤ) = 0 := by
    have hvan' : c₁ * (∏ i : Fin 3, ((1 : ℚ) / (X i : ℚ)) ^ a₁ i) +
        c₂ * (∏ i : Fin 3, ((1 : ℚ) / (X i : ℚ)) ^ a₂ i) +
        c₃ * (∏ i : Fin 3, ((1 : ℚ) / (X i : ℚ)) ^ a₃ i) = 0 := by
      simpa only [X, Nat.cast_pow] using hvan
    have h0 := congrArg (fun z ↦ (L : ℚ) * (∏ i : Fin 3, (X i : ℚ) ^ M_exp i) * z) hvan'
    rw [mul_zero, mul_add, mul_add] at h0
    have hterm : ∀ (c : ℚ) (C : ℤ) (a : Fin 3 → ℕ),
        (L : ℚ) * c = (C : ℚ) → (∀ i, a i ≤ M_exp i) →
        (L : ℚ) * (∏ i : Fin 3, (X i : ℚ) ^ M_exp i) *
          (c * ∏ i : Fin 3, ((1 : ℚ) / (X i : ℚ)) ^ a i) =
          (C : ℚ) * ((∏ i : Fin 3, X i ^ (M_exp i - a i) : ℕ) : ℚ) := by
      intro c C a hLC ha
      calc
        (L : ℚ) * (∏ i : Fin 3, (X i : ℚ) ^ M_exp i) *
            (c * ∏ i : Fin 3, ((1 : ℚ) / (X i : ℚ)) ^ a i)
            = ((L : ℚ) * c) * ((∏ i : Fin 3, (X i : ℚ) ^ M_exp i) *
                (∏ i : Fin 3, ((1 : ℚ) / (X i : ℚ)) ^ a i)) := by ring
        _ = (C : ℚ) * ((∏ i : Fin 3, X i ^ (M_exp i - a i) : ℕ) : ℚ) := by
              rw [hLC, hclear_prod a ha]
    rw [hterm c₁ C₁ a₁ hLC₁ (fun i ↦ le_max_left _ _),
      hterm c₂ C₂ a₂ hLC₂ (fun i ↦ le_trans (le_max_left _ _) (le_max_right _ _)),
      hterm c₃ C₃ a₃ hLC₃ (fun i ↦ le_trans (le_max_right _ _) (le_max_right _ _))] at h0
    have hq : ((C₁ * (u₁ : ℤ) + C₂ * (u₂ : ℤ) + C₃ * (u₃ : ℤ) : ℤ) : ℚ) = 0 := by
      simpa only [u₁, u₂, u₃, d₁, d₂, d₃, Int.cast_add, Int.cast_mul, Int.cast_natCast] using h0
    exact Int.cast_injective hq
  let t₁ : ℤ := C₁ * (u₁ : ℤ)
  let t₂ : ℤ := C₂ * (u₂ : ℤ)
  let t₃ : ℤ := C₃ * (u₃ : ℤ)
  have ht₁ : t₁ ≠ 0 := mul_ne_zero hC₁ (Int.natCast_ne_zero.mpr hu₁_pos.ne')
  have ht₂ : t₂ ≠ 0 := mul_ne_zero hC₂ (Int.natCast_ne_zero.mpr hu₂_pos.ne')
  have ht₃ : t₃ ≠ 0 := mul_ne_zero hC₃ (Int.natCast_ne_zero.mpr hu₃_pos.ne')
  let an : ℕ := t₁.natAbs
  let bn : ℕ := t₂.natAbs
  let cn : ℕ := t₃.natAbs
  have han_eq : an = C₁.natAbs * u₁ := by dsimp only [an, t₁]; rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hbn_eq : bn = C₂.natAbs * u₂ := by dsimp only [bn, t₂]; rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hcn_eq : cn = C₃.natAbs * u₃ := by dsimp only [cn, t₃]; rw [Int.natAbs_mul, Int.natAbs_natCast]
  have han_pos : 0 < an := Int.natAbs_pos.mpr ht₁
  have hbn_pos : 0 < bn := Int.natAbs_pos.mpr ht₂
  have hcn_pos : 0 < cn := Int.natAbs_pos.mpr ht₃
  have hnat_sum : an + bn = cn ∨ an + cn = bn ∨ bn + cn = an :=
    int_three_sum_zero_natAbs_pvd ht₁ ht₂ ht₃ hsum_int
  let G : ℕ := Nat.gcd an bn
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left bn han_pos
  have hGa : G ∣ an := Nat.gcd_dvd_left an bn
  have hGb : G ∣ bn := Nat.gcd_dvd_right an bn
  have hGc : G ∣ cn := by
    rcases hnat_sum with h1 | h2 | h3
    · rw [← h1]; exact dvd_add hGa hGb
    · exact (Nat.dvd_add_right hGa).mp (h2.symm ▸ hGb)
    · exact (Nat.dvd_add_right hGb).mp (h3.symm ▸ hGa)
  have hcop_ab : Nat.Coprime (an / G) (bn / G) := Nat.coprime_div_gcd_div_gcd hG_pos
  -- Show `G ∣ H` by comparing prime factorizations (for each `i`, some `d_r i = 0`).
  have hG_dvd_H : G ∣ H := by
    rw [← Nat.factorization_le_iff_dvd hG_pos.ne' hH_pos.ne']
    intro p
    by_cases hp : p.Prime
    · have hndvd_u : ∀ (d : Fin 3 → ℕ), (∀ i, d i ≠ 0 → p ≠ q i) →
          ¬ (p ∣ ∏ i : Fin 3, X i ^ d i) := by
        intro d hd hpd
        obtain ⟨i, -, hpi⟩ := (prime_dvd_prod_iff_pvd Finset.univ _ hp).mp hpd
        have hdi : d i ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hpi; exact hp.not_dvd_one hpi
        have hpeq : p = q i :=
          (Nat.prime_dvd_prime_iff_eq hp (hq_prime i)).mp
            (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hpi))
        exact hd i hdi hpeq
      have hfac_le_C : ∀ {C : ℤ} {u : ℕ}, C ≠ 0 → 0 < u → G ∣ C.natAbs * u →
          ¬ (p ∣ u) → C.natAbs ∣ H → G.factorization p ≤ H.factorization p := by
        intro C u hC hu hGdvd hpnu hCH
        have h1 : G.factorization p ≤ (C.natAbs * u).factorization p :=
          (Nat.factorization_le_iff_dvd hG_pos.ne' (Nat.mul_pos (Int.natAbs_pos.mpr hC) hu).ne').mpr hGdvd p
        rw [Nat.factorization_mul (Int.natAbs_pos.mpr hC).ne' hu.ne', add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnu, add_zero] at h1
        exact le_trans h1 ((Nat.factorization_le_iff_dvd (Int.natAbs_pos.mpr hC).ne' hH_pos.ne').mpr hCH p)
      by_cases hex : ∃ i : Fin 3, p = q i
      · rcases hex with ⟨i, rfl⟩
        have hmin0 : d₁ i = 0 ∨ d₂ i = 0 ∨ d₃ i = 0 := by
          dsimp only [d₁, d₂, d₃, M_exp]; omega
        rcases hmin0 with h0 | h0 | h0
        · exact hfac_le_C hC₁ hu₁_pos (han_eq ▸ hGa)
            (hndvd_u d₁ fun j hdj heq ↦ hdj (by rw [← hq_inj heq]; exact h0))
            (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        · exact hfac_le_C hC₂ hu₂_pos (hbn_eq ▸ hGb)
            (hndvd_u d₂ fun j hdj heq ↦ hdj (by rw [← hq_inj heq]; exact h0))
            (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        · exact hfac_le_C hC₃ hu₃_pos (hcn_eq ▸ hGc)
            (hndvd_u d₃ fun j hdj heq ↦ hdj (by rw [← hq_inj heq]; exact h0))
            (dvd_mul_left _ _)
      · push Not at hex
        exact hfac_le_C hC₁ hu₁_pos (han_eq ▸ hGa)
          (hndvd_u d₁ fun j _ ↦ hex j) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    · rw [Nat.factorization_eq_zero_of_not_prime G hp]; exact Nat.zero_le _
  have hG_le_H : G ≤ H := Nat.le_of_dvd hH_pos hG_dvd_H
  -- Bound radical by `H * P_S` where `P_S := ∏ i ∈ S, q i`.
  let P_S : ℕ := ∏ i ∈ S, q i
  have hPS_pos : 0 < P_S := Finset.prod_pos fun i _ ↦ (hq_prime i).pos
  have hR_dvd : ∀ p : ℕ, p.Prime → p ∣ an * bn * cn → p ∣ H * P_S := by
    intro p hp hpd
    have hd_u : ∀ (d : Fin 3 → ℕ), (∀ i, i ∉ S → d i = 0) →
        p ∣ (∏ i : Fin 3, X i ^ d i) → p ∣ P_S := by
      intro d hd hpu
      obtain ⟨i, -, hpi⟩ := (prime_dvd_prod_iff_pvd Finset.univ _ hp).mp hpu
      have hdi : d i ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hpi; exact hp.not_dvd_one hpi
      have hiS : i ∈ S := by_contra fun hni ↦ hdi (hd i hni)
      have hpeq : p = q i :=
        (Nat.prime_dvd_prime_iff_eq hp (hq_prime i)).mp
          (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hpi))
      rw [hpeq]
      exact Finset.dvd_prod_of_mem q hiS
    have hd_zero_notS : ∀ i, i ∉ S → d₁ i = 0 ∧ d₂ i = 0 ∧ d₃ i = 0 := by
      intro i hni
      have heq : a₁ i = a₂ i ∧ a₂ i = a₃ i := by
        by_contra hne
        exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      dsimp only [d₁, d₂, d₃, M_exp]; omega
    rw [han_eq, hbn_eq, hcn_eq] at hpd
    have hrearr : C₁.natAbs * u₁ * (C₂.natAbs * u₂) * (C₃.natAbs * u₃) =
        H * (u₁ * u₂ * u₃) := by dsimp only [H]; ring
    rw [hrearr] at hpd
    rcases hp.dvd_mul.mp hpd with hpH | hpu
    · exact dvd_mul_of_dvd_left hpH P_S
    · refine dvd_mul_of_dvd_right ?_ H
      rcases hp.dvd_mul.mp hpu with h12 | h3
      · rcases hp.dvd_mul.mp h12 with h1 | h2
        · exact hd_u d₁ (fun i hi ↦ (hd_zero_notS i hi).1) h1
        · exact hd_u d₂ (fun i hi ↦ (hd_zero_notS i hi).2.1) h2
      · exact hd_u d₃ (fun i hi ↦ (hd_zero_notS i hi).2.2) h3
  -- Master bound on `T := max u₁ (max u₂ u₃)` at any `ε = 1 / m`.
  let T : ℕ := max u₁ (max u₂ u₃)
  have hT_pos : 0 < T := lt_of_lt_of_le hu₁_pos (le_max_left _ _)
  have hT_le_max : T ≤ max an (max bn cn) := by
    have h1 : u₁ ≤ an := by rw [han_eq]; exact Nat.le_mul_of_pos_left u₁ (Int.natAbs_pos.mpr hC₁)
    have h2 : u₂ ≤ bn := by rw [hbn_eq]; exact Nat.le_mul_of_pos_left u₂ (Int.natAbs_pos.mpr hC₂)
    have h3 : u₃ ≤ cn := by rw [hcn_eq]; exact Nat.le_mul_of_pos_left u₃ (Int.natAbs_pos.mpr hC₃)
    omega
  have hT_abc : ∀ (m : ℕ), 0 < m →
      (T : ℝ) < ((H : ℝ) ^ 3 * K (1 / (m : ℝ))) * (P_S : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ)) := by
    intro m hm
    have hε : 0 < (1 : ℝ) / (m : ℝ) := by positivity
    have habc := abc_of_three_nat_sum_pvd K hABC han_pos hbn_pos hcn_pos hnat_sum
      (Nat.mul_pos hH_pos hPS_pos) hR_dvd hG_pos hGa hGb hGc hcop_ab hε
    have hG_r : (G : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hG_le_H
    have hH_rpow : (H : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ)) ≤ (H : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hexp : 1 + (1 : ℝ) / (m : ℝ) ≤ 2 := by
        have : (1 : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
        linarith
      calc (H : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ)) ≤ (H : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hH_ge1 hexp
        _ = (H : ℝ) ^ 2 := by norm_cast
    have hK_pos : 0 < K (1 / (m : ℝ)) := (hABC _ hε).1
    calc
      (T : ℝ) ≤ ((max an (max bn cn) : ℕ) : ℝ) := Nat.cast_le.mpr hT_le_max
      _ < (G : ℝ) * K (1 / (m : ℝ)) * ((H * P_S : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ)) := habc
      _ = (G : ℝ) * K (1 / (m : ℝ)) *
            ((H : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ)) * (P_S : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ))) := by
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      _ ≤ (H : ℝ) * K (1 / (m : ℝ)) *
            ((H : ℝ) ^ 2 * (P_S : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hG_r hK_pos.le)
              (mul_le_mul_of_nonneg_right hH_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (by positivity) (by positivity)
      _ = ((H : ℝ) ^ 3 * K (1 / (m : ℝ))) * (P_S : ℝ) ^ (1 + (1 : ℝ) / (m : ℝ)) := by ring
  -- Every active coordinate satisfies `X i ≤ T`.
  have hXi_le_T : ∀ i ∈ S, X i ≤ T := by
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    have hpos_d : 1 ≤ d₁ i ∨ 1 ≤ d₂ i ∨ 1 ≤ d₃ i := by
      dsimp only [d₁, d₂, d₃, M_exp]; omega
    rcases hpos_d with hd | hd | hd
    · exact le_trans (Nat.le_of_dvd hu₁_pos (dvd_trans (dvd_pow_self (X i) (by omega))
        (Finset.dvd_prod_of_mem (fun j ↦ X j ^ d₁ j) (Finset.mem_univ i)))) (le_max_left _ _)
    · exact le_trans (Nat.le_of_dvd hu₂_pos (dvd_trans (dvd_pow_self (X i) (by omega))
        (Finset.dvd_prod_of_mem (fun j ↦ X j ^ d₂ j) (Finset.mem_univ i))))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (Nat.le_of_dvd hu₃_pos (dvd_trans (dvd_pow_self (X i) (by omega))
        (Finset.dvd_prod_of_mem (fun j ↦ X j ^ d₃ j) (Finset.mem_univ i))))
        (le_trans (le_max_right _ _) (le_max_right _ _))
  have hqi3_le_Xi : ∀ i : Fin 3, q i ^ 3 ≤ X i := fun i ↦
    Nat.pow_le_pow_right (hq_prime i).pos (by have := he i; omega)
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hPS_rpos : (0 : ℝ) < (P_S : ℝ) := Nat.cast_pos.mpr hPS_pos
  -- Case split on `S.card ≤ 2` vs `S = Finset.univ`.
  by_cases hScard : S.card ≤ 2
  · left
    have hPS3 : P_S ^ 3 ≤ T ^ 2 := by
      dsimp only [P_S]
      rw [← Finset.prod_pow]
      calc
        ∏ i ∈ S, q i ^ 3 ≤ ∏ i ∈ S, T :=
          Finset.prod_le_prod fun i hi ↦ le_trans (hqi3_le_Xi i) (hXi_le_T i hi)
        _ = T ^ S.card := Finset.prod_const T
        _ ≤ T ^ 2 := Nat.pow_le_pow_right hT_pos hScard
    have hpow := pow_bound_of_rpow_pvd (C := (H : ℝ) ^ 3 * K (1 / 4)) (a := 3) (b := 2) (m := 4)
      hT_rpos (by positivity) hPS_rpos (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using hT_abc 4 (by decide))
      (by exact_mod_cast hPS3) (by decide)
    have hT_lt : T < max (max B₁ B₂) B₃ + 1 := by
      have hT_le_sq : (T : ℝ) ≤ (T : ℝ) ^ (3 * 4 - 2 * (4 + 1)) := by
        simpa only [show 3 * 4 - 2 * (4 + 1) = 2 by decide] using
          (le_self_pow₀ (by exact_mod_cast hT_pos : (1 : ℝ) ≤ (T : ℝ)) (by decide : 2 ≠ 0))
      have hT_lt_B1 : (T : ℝ) < (B₁ : ℝ) := lt_trans (lt_of_le_of_lt hT_le_sq hpow) hB₁
      have hT_nat : T < B₁ := Nat.cast_lt.mp hT_lt_B1
      omega
    exact fun i hi ↦ lt_of_le_of_lt (hXi_le_T i hi) hT_lt
  · have hSuniv : S = Finset.univ := by
      have hcard3 : S.card = 3 := by
        have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
        omega
      exact Finset.eq_univ_of_card S (by simpa using hcard3)
    have hPS_eq : P_S = q 0 * q 1 * q 2 := by
      dsimp only [P_S]; rw [hSuniv, Fin.prod_univ_three]
    by_cases hell : (∑ i : Fin 3, d₁ i) ≤ 1 ∧ (∑ i : Fin 3, d₂ i) ≤ 1 ∧ (∑ i : Fin 3, d₃ i) ≤ 1
    · -- Elliptic case: either `e 0 = e 1 = e 2 = 1` or some `e i₀ ≥ 2`.
      by_cases hall1 : e 0 = 1 ∧ e 1 = 1 ∧ e 2 = 1
      · right
        exact ⟨hSuniv, hell.1, hell.2.1, hell.2.2, hall1.1, hall1.2.1, hall1.2.2⟩
      · left
        have hex2 : ∃ i₀ : Fin 3, 2 ≤ e i₀ := by
          by_contra hno
          push Not at hno
          have h0 : e 0 = 1 := by have := he 0; have := hno 0; omega
          have h1 : e 1 = 1 := by have := he 1; have := hno 1; omega
          have h2 : e 2 = 1 := by have := he 2; have := hno 2; omega
          exact hall1 ⟨h0, h1, h2⟩
        have hPS15 : P_S ^ 15 ≤ T ^ 13 := by
          have hq_T : ∀ j : Fin 3, q j ^ 3 ≤ T := fun j ↦
            le_trans (hqi3_le_Xi j) (hXi_le_T j (by rw [hSuniv]; exact Finset.mem_univ j))
          have hq5_T : ∀ i₀ : Fin 3, 2 ≤ e i₀ → q i₀ ^ 5 ≤ T := fun i₀ he2 ↦
            le_trans (Nat.pow_le_pow_right (hq_prime i₀).pos (by omega))
              (hXi_le_T i₀ (by rw [hSuniv]; exact Finset.mem_univ i₀))
          rw [hPS_eq]
          rcases hex2 with ⟨i₀, hi₀⟩
          fin_cases i₀
          · have h0 : (q 0 ^ 5) ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left (hq5_T 0 hi₀) 3
            have h1 : (q 1 ^ 3) ^ 5 ≤ T ^ 5 := Nat.pow_le_pow_left (hq_T 1) 5
            have h2 : (q 2 ^ 3) ^ 5 ≤ T ^ 5 := Nat.pow_le_pow_left (hq_T 2) 5
            calc (q 0 * q 1 * q 2) ^ 15 = (q 0 ^ 5) ^ 3 * (q 1 ^ 3) ^ 5 * (q 2 ^ 3) ^ 5 := by ring
              _ ≤ T ^ 3 * T ^ 5 * T ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
              _ = T ^ 13 := by ring
          · have h0 : (q 0 ^ 3) ^ 5 ≤ T ^ 5 := Nat.pow_le_pow_left (hq_T 0) 5
            have h1 : (q 1 ^ 5) ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left (hq5_T 1 hi₀) 3
            have h2 : (q 2 ^ 3) ^ 5 ≤ T ^ 5 := Nat.pow_le_pow_left (hq_T 2) 5
            calc (q 0 * q 1 * q 2) ^ 15 = (q 0 ^ 3) ^ 5 * (q 1 ^ 5) ^ 3 * (q 2 ^ 3) ^ 5 := by ring
              _ ≤ T ^ 5 * T ^ 3 * T ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
              _ = T ^ 13 := by ring
          · have h0 : (q 0 ^ 3) ^ 5 ≤ T ^ 5 := Nat.pow_le_pow_left (hq_T 0) 5
            have h1 : (q 1 ^ 3) ^ 5 ≤ T ^ 5 := Nat.pow_le_pow_left (hq_T 1) 5
            have h2 : (q 2 ^ 5) ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left (hq5_T 2 hi₀) 3
            calc (q 0 * q 1 * q 2) ^ 15 = (q 0 ^ 3) ^ 5 * (q 1 ^ 3) ^ 5 * (q 2 ^ 5) ^ 3 := by ring
              _ ≤ T ^ 5 * T ^ 5 * T ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
              _ = T ^ 13 := by ring
        have hpow := pow_bound_of_rpow_pvd (C := (H : ℝ) ^ 3 * K (1 / 15)) (a := 15) (b := 13) (m := 15)
          hT_rpos (by positivity) hPS_rpos (by decide) (by decide)
          (by simpa only [Nat.cast_ofNat] using hT_abc 15 (by decide))
          (by exact_mod_cast hPS15) (by decide)
        have hT_lt : T < max (max B₁ B₂) B₃ + 1 := by
          have hT_le : (T : ℝ) ≤ (T : ℝ) ^ (15 * 15 - 13 * (15 + 1)) := by
            simpa only [show 15 * 15 - 13 * (15 + 1) = 17 by decide] using
              (le_self_pow₀ (by exact_mod_cast hT_pos : (1 : ℝ) ≤ (T : ℝ)) (by decide : 17 ≠ 0))
          have hT_lt_B3 : (T : ℝ) < (B₃ : ℝ) :=
            lt_trans (lt_of_le_of_lt hT_le hpow) (by simpa only [show 15 * 15 = 225 by decide] using hB₃)
          have hT_nat : T < B₃ := Nat.cast_lt.mp hT_lt_B3
          omega
        exact fun i hi ↦ lt_of_le_of_lt (hXi_le_T i hi) hT_lt
    · -- Non-elliptic 3-variable trinomial: some `r` has `2 ≤ ∑ i, d_r i`, so `P_S ^ 6 ≤ T ^ 5`.
      left
      have hX2_le_T5 : (X 0 * X 1 * X 2) ^ 2 ≤ T ^ 5 := by
        have hX0 : X 0 ≤ T := hXi_le_T 0 (by rw [hSuniv]; exact Finset.mem_univ 0)
        have hX1 : X 1 ≤ T := hXi_le_T 1 (by rw [hSuniv]; exact Finset.mem_univ 1)
        have hX2 : X 2 ≤ T := hXi_le_T 2 (by rw [hSuniv]; exact Finset.mem_univ 2)
        have hfrom_d : ∀ (d : Fin 3 → ℕ), (∏ i : Fin 3, X i ^ d i) ≤ T →
            2 ≤ ∑ i : Fin 3, d i → (X 0 * X 1 * X 2) ^ 2 ≤ T ^ 5 := by
          intro d huT hsum2
          rw [Fin.sum_univ_three] at hsum2
          rw [Fin.prod_univ_three] at huT
          have h01 : 2 ≤ d 0 ∨ 2 ≤ d 1 ∨ 2 ≤ d 2 ∨
              (1 ≤ d 0 ∧ 1 ≤ d 1) ∨ (1 ≤ d 0 ∧ 1 ≤ d 2) ∨ (1 ≤ d 1 ∧ 1 ≤ d 2) := by omega
          rcases h01 with hd | hd | hd | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hsq : X 0 ^ 2 ≤ T := le_trans (Nat.pow_le_pow_right (hX_pos 0) hd)
              (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (hX_pos 1) _))
                (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (hX_pos 2) _)) huT))
            calc (X 0 * X 1 * X 2) ^ 2 = X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := by ring
              _ ≤ T * T ^ 2 * T ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hsq (Nat.pow_le_pow_left hX1 2))
                  (Nat.pow_le_pow_left hX2 2)
              _ = T ^ 5 := by ring
          · have hsq : X 1 ^ 2 ≤ T := le_trans (Nat.pow_le_pow_right (hX_pos 1) hd)
              (le_trans (Nat.le_mul_of_pos_left _ (pow_pos (hX_pos 0) _))
                (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (hX_pos 2) _)) huT))
            calc (X 0 * X 1 * X 2) ^ 2 = X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := by ring
              _ ≤ T ^ 2 * T * T ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hX0 2) hsq)
                  (Nat.pow_le_pow_left hX2 2)
              _ = T ^ 5 := by ring
          · have hsq : X 2 ^ 2 ≤ T := le_trans (Nat.pow_le_pow_right (hX_pos 2) hd)
              (le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos (hX_pos 0) _) (pow_pos (hX_pos 1) _))) huT)
            calc (X 0 * X 1 * X 2) ^ 2 = X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := by ring
              _ ≤ T ^ 2 * T ^ 2 * T := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hX0 2)
                  (Nat.pow_le_pow_left hX1 2)) hsq
              _ = T ^ 5 := by ring
          · have hprod : X 0 * X 1 ≤ T :=
              le_trans (Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _))
                (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (hX_pos 2) _)) huT)
            have h3 : X 0 * X 1 * X 2 ≤ T ^ 2 := by
              calc X 0 * X 1 * X 2 ≤ T * T := Nat.mul_le_mul hprod hX2
                _ = T ^ 2 := by ring
            calc (X 0 * X 1 * X 2) ^ 2 ≤ (T ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
              _ = T ^ 4 := by ring
              _ ≤ T ^ 5 := Nat.pow_le_pow_right hT_pos (by decide)
          · have hprod : X 0 * X 2 ≤ T := by
              have h1 : X 0 * X 2 ≤ X 0 ^ d 0 * X 2 ^ d 2 :=
                Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)
              have h2 : X 0 ^ d 0 * X 2 ^ d 2 ≤ X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 := by
                have := Nat.le_mul_of_pos_right (X 0 ^ d 0) (pow_pos (hX_pos 1) (d 1))
                exact Nat.mul_le_mul_right _ this
              exact le_trans (le_trans h1 h2) huT
            have h3 : X 0 * X 1 * X 2 ≤ T ^ 2 := by
              calc X 0 * X 1 * X 2 = (X 0 * X 2) * X 1 := by ring
                _ ≤ T * T := Nat.mul_le_mul hprod hX1
                _ = T ^ 2 := by ring
            calc (X 0 * X 1 * X 2) ^ 2 ≤ (T ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
              _ = T ^ 4 := by ring
              _ ≤ T ^ 5 := Nat.pow_le_pow_right hT_pos (by decide)
          · have hprod : X 1 * X 2 ≤ T := by
              have h1 : X 1 * X 2 ≤ X 1 ^ d 1 * X 2 ^ d 2 :=
                Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)
              have h2 : X 1 ^ d 1 * X 2 ^ d 2 ≤ X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 := by
                calc X 1 ^ d 1 * X 2 ^ d 2 = 1 * (X 1 ^ d 1 * X 2 ^ d 2) := (one_mul _).symm
                  _ ≤ X 0 ^ d 0 * (X 1 ^ d 1 * X 2 ^ d 2) :=
                      Nat.mul_le_mul_right _ (pow_pos (hX_pos 0) _)
                  _ = X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 := by ring
              exact le_trans (le_trans h1 h2) huT
            have h3 : X 0 * X 1 * X 2 ≤ T ^ 2 := by
              calc X 0 * X 1 * X 2 = X 0 * (X 1 * X 2) := by ring
                _ ≤ T * T := Nat.mul_le_mul hX0 hprod
                _ = T ^ 2 := by ring
            calc (X 0 * X 1 * X 2) ^ 2 ≤ (T ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
              _ = T ^ 4 := by ring
              _ ≤ T ^ 5 := Nat.pow_le_pow_right hT_pos (by decide)
        have hex2 : 2 ≤ (∑ i : Fin 3, d₁ i) ∨ 2 ≤ (∑ i : Fin 3, d₂ i) ∨ 2 ≤ (∑ i : Fin 3, d₃ i) := by
          omega
        rcases hex2 with h | h | h
        · exact hfrom_d d₁ (le_max_left _ _) h
        · exact hfrom_d d₂ (le_trans (le_max_left _ _) (le_max_right _ _)) h
        · exact hfrom_d d₃ (le_trans (le_max_right _ _) (le_max_right _ _)) h
      have hPS6 : P_S ^ 6 ≤ T ^ 5 := by
        rw [hPS_eq]
        have hqX : q 0 ^ 3 * q 1 ^ 3 * q 2 ^ 3 ≤ X 0 * X 1 * X 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (hqi3_le_Xi 0) (hqi3_le_Xi 1)) (hqi3_le_Xi 2)
        calc (q 0 * q 1 * q 2) ^ 6 = (q 0 ^ 3 * q 1 ^ 3 * q 2 ^ 3) ^ 2 := by ring
          _ ≤ (X 0 * X 1 * X 2) ^ 2 := Nat.pow_le_pow_left hqX 2
          _ ≤ T ^ 5 := hX2_le_T5
      have hpow := pow_bound_of_rpow_pvd (C := (H : ℝ) ^ 3 * K (1 / 12)) (a := 6) (b := 5) (m := 12)
        hT_rpos (by positivity) hPS_rpos (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat] using hT_abc 12 (by decide))
        (by exact_mod_cast hPS6) (by decide)
      have hT_lt : T < max (max B₁ B₂) B₃ + 1 := by
        have hT_le : (T : ℝ) ≤ (T : ℝ) ^ (6 * 12 - 5 * (12 + 1)) := by
          simpa only [show 6 * 12 - 5 * (12 + 1) = 7 by decide] using
            (le_self_pow₀ (by exact_mod_cast hT_pos : (1 : ℝ) ≤ (T : ℝ)) (by decide : 7 ≠ 0))
        have hT_lt_B2 : (T : ℝ) < (B₂ : ℝ) :=
          lt_trans (lt_of_le_of_lt hT_le hpow) (by simpa only [show 6 * 12 = 72 by decide] using hB₂)
        have hT_nat : T < B₂ := Nat.cast_lt.mp hT_lt_B2
        omega
      exact fun i hi ↦ lt_of_le_of_lt (hXi_le_T i hi) hT_lt

/-- **[Theorem B2 OPN Corollary — ALL 3-Variable Trinomials Closed (`0 Poly`)]**:
Under `EffectiveABCConjectureStmt K` alone (ZERO `Poly`), every odd perfect number with
`P.α = 1` and `P.index.primeFactors = {q 0, q 1, q 2}` whose prime-power vector satisfies ANY
3-variable trinomial (`all 3 variables active`, including the elliptic cubic via `T17-B`) is
explicitly bounded `n < B`. -/
theorem lock_c_omega_three_trinomial_all_three_vars_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (c₁ c₂ c₃ : ℚ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (a₁ a₂ a₃ : Fin 3 → ℕ)
    (hdist : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃)
    (hall : ∀ i : Fin 3, ¬ (a₁ i = a₂ i ∧ a₂ i = a₃ i)) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q : Fin 3 → ℕ),
        Function.Injective q →
        (∀ i, q i ∈ P.index.primeFactors) →
        P.index.primeFactors = {q 0, q 1, q 2} →
        c₁ * (∏ i : Fin 3, ((1 : ℚ) / (q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)) ^ a₁ i) +
        c₂ * (∏ i : Fin 3, ((1 : ℚ) / (q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)) ^ a₂ i) +
        c₃ * (∏ i : Fin 3, ((1 : ℚ) / (q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)) ^ a₃ i) = 0 →
        n < B := by
  obtain ⟨B₀, hB₀⟩ := trinomial_dim3_distinct_prime_pow_classification K hABC
    c₁ c₂ c₃ hc₁ hc₂ hc₃ a₁ a₂ a₃ hdist
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (B₀ ^ 3)
  refine ⟨max B_rad (2 ^ (4 ^ 8)), fun n hodd hperf P hα1 q hq_inj hq_mem hpf hvan ↦ ?_⟩
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have hq_odd : ∀ i, Odd (q i) := fun i ↦ by
    have hd_dvd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right hd_dvd_m2 _
    have hq_dvd_n : q i ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors (hq_mem i)) hd_dvd_n
    rcases Nat.even_or_odd (q i) with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hq_dvd_n))
    · exact hod
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦
    Nat.mem_primeFactors.mpr ⟨hq_prime i,
      (hq_prime i).dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_mem i)) hd_dvd_m2),
      hm_pos.ne'⟩
  have he_ge1 : ∀ i, 1 ≤ P.m.factorization (q i) := fun i ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization P.m ▸ hq_m i))
  have hS_univ : (Finset.univ.filter fun i : Fin 3 ↦ ¬ (a₁ i = a₂ i ∧ a₂ i = a₃ i)) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ hall i
  rcases hB₀ q (fun i ↦ P.m.factorization (q i)) hq_prime hq_odd hq_inj he_ge1 hvan with hbd | hell
  · -- Bounded radical branch → `bounded_radical_index_odd_perfect_effective_bound`.
    have hq_lt : ∀ i : Fin 3, q i < B₀ := fun i ↦ by
      have hi : q i ^ (2 * P.m.factorization (q i) + 1) < B₀ :=
        hbd i (by rw [hS_univ]; exact Finset.mem_univ i)
      exact lt_of_le_of_lt (Nat.le_self_pow (by omega) (q i)) hi
    have hrad_eq : radical P.index = q 0 * q 1 * q 2 := by
      unfold radical
      rw [hpf, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
      · ring
      · simp only [Finset.mem_singleton]
        exact fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hq_inj h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hq_inj h),
          fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hq_inj h)⟩
    have hrad_le : radical P.index ≤ B₀ ^ 3 := by
      rw [hrad_eq]
      calc q 0 * q 1 * q 2 ≤ B₀ * B₀ * B₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul (hq_lt 0).le (hq_lt 1).le) (hq_lt 2).le
        _ = B₀ ^ 3 := by ring
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) (le_max_left _ _)
  · -- Elliptic cubic branch `e 0 = e 1 = e 2 = 1` → unconditional `T17-B`!
    obtain ⟨q₀, hq₀_m, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    have ht17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
    have hsum_e : ∑ r ∈ P.index.primeFactors, P.m.factorization r = 3 := by
      rw [hpf, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · rw [hell.2.2.2.2.1, hell.2.2.2.2.2.1, hell.2.2.2.2.2.2]; norm_num
      · simp only [Finset.mem_singleton]
        exact fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hq_inj h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hq_inj h),
          fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hq_inj h)⟩
    have hΩ_le : bigOmega P.index ≤ 6 := by
      have := ht17.2.1
      rw [hsum_e] at this
      exact this
    have hn_lt : n < 2 ^ (4 ^ 8) :=
      lt_of_lt_of_le ht17.2.2
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    exact lt_of_lt_of_le hn_lt (le_max_right _ _)

/-- Unconditional 2-variable Egyptian-fraction helper for `Theorem B3`. -/
private theorem affine_line_dim2_prime_pow_bound_pvd
    (a b d : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ B : ℕ, ∀ (q₁ q₂ e₁ e₂ : ℕ),
      q₁.Prime → q₂.Prime → q₁ ≠ q₂ → 1 ≤ e₁ → 1 ≤ e₂ →
      a / (q₁ : ℚ) ^ (2 * e₁ + 1) + b / (q₂ : ℚ) ^ (2 * e₂ + 1) + d = 0 →
      q₁ ^ (2 * e₁ + 1) < B ∧ q₂ ^ (2 * e₂ + 1) < B := by
  by_cases hd : d = 0
  · refine ⟨max (-a / b).num.natAbs (-a / b).den + 1, fun q₁ q₂ e₁ e₂ hq₁ hq₂ hne he₁ he₂ heq ↦ ?_⟩
    rw [hd, add_zero] at heq
    have hvan : a * (∏ i : Fin 2, ((1 : ℚ) / (![q₁, q₂] i : ℚ) ^ (2 * ![e₁, e₂] i + 1)) ^ (![1, 0] i)) +
        b * (∏ i : Fin 2, ((1 : ℚ) / (![q₁, q₂] i : ℚ) ^ (2 * ![e₁, e₂] i + 1)) ^ (![0, 1] i)) = 0 := by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, pow_zero,
        mul_one, mul_one_div]
      exact heq
    have hq_p : ∀ i : Fin 2, (![q₁, q₂] i).Prime := fun i ↦ by fin_cases i <;> assumption
    have hq_inj : Function.Injective (![q₁, q₂] : Fin 2 → ℕ) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    have he' : ∀ i : Fin 2, 1 ≤ ![e₁, e₂] i := fun i ↦ by fin_cases i <;> assumption
    have hB1 := (binomial_distinct_prime_pow_bound a b ha hb ![1, 0] ![0, 1]
      ![q₁, q₂] ![e₁, e₂] hq_p hq_inj he' hvan).1
    have h0 := hB1 0 (by decide)
    have h1 := hB1 1 (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    omega
  · let M : ℕ := ((|a| + |b|) / |d|).num.natAbs
    let B₁ : ℕ := (Finset.Icc 1 M).sup fun u ↦ (b / (d + a / (u : ℚ))).num.natAbs
    let B₂ : ℕ := (Finset.Icc 1 M).sup fun u ↦ (a / (d + b / (u : ℚ))).num.natAbs
    refine ⟨max M (max B₁ B₂) + 1, fun q₁ q₂ e₁ e₂ hq₁ hq₂ _hne he₁ he₂ heq ↦ ?_⟩
    set X₁ : ℕ := q₁ ^ (2 * e₁ + 1)
    set X₂ : ℕ := q₂ ^ (2 * e₂ + 1)
    have hX₁_pos : 0 < X₁ := pow_pos hq₁.pos _
    have hX₂_pos : 0 < X₂ := pow_pos hq₂.pos _
    have hX₁q : (0 : ℚ) < (X₁ : ℚ) := Nat.cast_pos.mpr hX₁_pos
    have hX₂q : (0 : ℚ) < (X₂ : ℚ) := Nat.cast_pos.mpr hX₂_pos
    have heq' : a / (X₁ : ℚ) + b / (X₂ : ℚ) + d = 0 := by
      simpa only [X₁, X₂, Nat.cast_pow] using heq
    have hmin_le : min X₁ X₂ ≤ M := by
      have hd_eq : d = -(a / (X₁ : ℚ) + b / (X₂ : ℚ)) := by linarith
      have hd_abs : |d| ≤ (|a| + |b|) / ((min X₁ X₂ : ℕ) : ℚ) := by
        rw [hd_eq, abs_neg]
        have htri : |a / (X₁ : ℚ) + b / (X₂ : ℚ)| ≤ |a| / (X₁ : ℚ) + |b| / (X₂ : ℚ) := by
          calc |a / (X₁ : ℚ) + b / (X₂ : ℚ)| ≤ |a / (X₁ : ℚ)| + |b / (X₂ : ℚ)| := abs_add_le _ _
            _ = |a| / (X₁ : ℚ) + |b| / (X₂ : ℚ) := by
                  rw [abs_div, abs_div, abs_of_pos hX₁q, abs_of_pos hX₂q]
        have hm_pos : (0 : ℚ) < ((min X₁ X₂ : ℕ) : ℚ) := Nat.cast_pos.mpr (lt_min hX₁_pos hX₂_pos)
        have h1 : |a| / (X₁ : ℚ) ≤ |a| / ((min X₁ X₂ : ℕ) : ℚ) :=
          div_le_div_of_nonneg_left (abs_nonneg a) hm_pos (Nat.cast_le.mpr (min_le_left _ _))
        have h2 : |b| / (X₂ : ℚ) ≤ |b| / ((min X₁ X₂ : ℕ) : ℚ) :=
          div_le_div_of_nonneg_left (abs_nonneg b) hm_pos (Nat.cast_le.mpr (min_le_right _ _))
        linarith [add_div |a| |b| ((min X₁ X₂ : ℕ) : ℚ)]
      have hmin_q : ((min X₁ X₂ : ℕ) : ℚ) ≤ (|a| + |b|) / |d| := by
        have hm_pos : (0 : ℚ) < ((min X₁ X₂ : ℕ) : ℚ) := Nat.cast_pos.mpr (lt_min hX₁_pos hX₂_pos)
        have hd_pos : 0 < |d| := abs_pos.mpr hd
        rw [le_div_iff₀ hd_pos]
        exact (le_div_iff₀ hm_pos).mp hd_abs |> fun h ↦ by linarith
      have hM_ge : (|a| + |b|) / |d| ≤ (M : ℚ) := by
        have hnn : 0 ≤ (|a| + |b|) / |d| := by positivity
        simpa only [abs_of_nonneg hnn] using rat_abs_le_num_natAbs_pvd ((|a| + |b|) / |d|)
      exact Nat.cast_le.mp (hmin_q.trans hM_ge)
    rcases le_total X₁ X₂ with h12 | h21
    · have hX₁_le : X₁ ≤ M := by rwa [min_eq_left h12] at hmin_le
      have hmem : X₁ ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hX₁_pos, hX₁_le⟩
      have hden_ne : d + a / (X₁ : ℚ) ≠ 0 := by
        intro h0
        have : b / (X₂ : ℚ) = 0 := by linarith
        exact div_ne_zero hb hX₂q.ne' this
      have hX₂_eq : (X₂ : ℚ) = |b / (d + a / (X₁ : ℚ))| := by
        have h1 : -(b / (d + a / (X₁ : ℚ))) = (X₂ : ℚ) := by
          have hb_eq : b = -(d + a / (X₁ : ℚ)) * (X₂ : ℚ) := by
            have : b / (X₂ : ℚ) = -(d + a / (X₁ : ℚ)) := by linarith
            exact (div_eq_iff hX₂q.ne').mp this
          rw [neg_div', div_eq_iff hden_ne]
          linarith
        rw [← abs_neg, h1, abs_of_pos hX₂q]
      have hX₂_le : X₂ ≤ B₁ := by
        have h1 : (X₂ : ℚ) ≤ ((b / (d + a / (X₁ : ℚ))).num.natAbs : ℚ) := by
          rw [hX₂_eq]; exact rat_abs_le_num_natAbs_pvd _
        have h2 : X₂ ≤ (b / (d + a / (X₁ : ℚ))).num.natAbs := Nat.cast_le.mp h1
        exact le_trans h2 (Finset.le_sup (f := fun u : ℕ ↦ (b / (d + a / (u : ℚ))).num.natAbs) hmem)
      omega
    · have hX₂_le : X₂ ≤ M := by rwa [min_eq_right h21] at hmin_le
      have hmem : X₂ ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hX₂_pos, hX₂_le⟩
      have hden_ne : d + b / (X₂ : ℚ) ≠ 0 := by
        intro h0
        have : a / (X₁ : ℚ) = 0 := by linarith
        exact div_ne_zero ha hX₁q.ne' this
      have hX₁_eq : (X₁ : ℚ) = |a / (d + b / (X₂ : ℚ))| := by
        have h1 : -(a / (d + b / (X₂ : ℚ))) = (X₁ : ℚ) := by
          have ha_eq : a = -(d + b / (X₂ : ℚ)) * (X₁ : ℚ) := by
            have : a / (X₁ : ℚ) = -(d + b / (X₂ : ℚ)) := by linarith
            exact (div_eq_iff hX₁q.ne').mp this
          rw [neg_div', div_eq_iff hden_ne]
          linarith
        rw [← abs_neg, h1, abs_of_pos hX₁q]
      have hX₁_le : X₁ ≤ B₂ := by
        have h1 : (X₁ : ℚ) ≤ ((a / (d + b / (X₂ : ℚ))).num.natAbs : ℚ) := by
          rw [hX₁_eq]; exact rat_abs_le_num_natAbs_pvd _
        have h2 : X₁ ≤ (a / (d + b / (X₂ : ℚ))).num.natAbs := Nat.cast_le.mp h1
        exact le_trans h2 (Finset.le_sup (f := fun u : ℕ ↦ (a / (d + b / (u : ℚ))).num.natAbs) hmem)
      omega

/-- **[Theorem B3 — Dimension-3 Affine Hyperplane Bound (ZERO `FourTermABC`)]**:
Under `EffectiveABCConjectureStmt K` alone, for ANY `c₀ c₁ c₂ c₃ : ℚ` with `c₀, c₁, c₂ ≠ 0`,
there exists `B_H : ℕ` bounding `q_i^(2 e_i + 1) < B_H` for all `i : Fin 3` whenever
`c₀ / q₀^(2e₀+1) + c₁ / q₁^(2e₁+1) + c₂ / q₂^(2e₂+1) + c₃ = 0`.
(When `c₃ = 0`, reduces to a non-elliptic 3-var trinomial via Theorem B2; when `c₃ ≠ 0`,
100% unconditional Egyptian-fraction cascade!) -/
theorem affine_hyperplane_dim3_prime_pow_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (c₀ c₁ c₂ c₃ : ℚ) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∃ B_H : ℕ, ∀ (q e : Fin 3 → ℕ),
      (∀ i, (q i).Prime) → (∀ i, Odd (q i)) → Function.Injective q →
      (∀ i, 1 ≤ e i) →
      c₀ / (q 0 : ℚ) ^ (2 * e 0 + 1) +
      c₁ / (q 1 : ℚ) ^ (2 * e 1 + 1) +
      c₂ / (q 2 : ℚ) ^ (2 * e 2 + 1) + c₃ = 0 →
      ∀ i : Fin 3, q i ^ (2 * e i + 1) < B_H := by
  by_cases hc₃ : c₃ = 0
  · -- Homogeneous hyperplane `c₀/X₀ + c₁/X₁ + c₂/X₂ = 0`: non-elliptic 3-var trinomial (`∑ d₁ = 2`)!
    let a₁ : Fin 3 → ℕ := ![1, 0, 0]
    let a₂ : Fin 3 → ℕ := ![0, 1, 0]
    let a₃ : Fin 3 → ℕ := ![0, 0, 1]
    have hdist : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ := ⟨by decide, by decide, by decide⟩
    obtain ⟨B, hB⟩ := trinomial_dim3_distinct_prime_pow_classification K hABC
      c₀ c₁ c₂ hc₀ hc₁ hc₂ a₁ a₂ a₃ hdist
    refine ⟨B, fun q e hq_p hq_o hq_inj he heq ↦ ?_⟩
    rw [hc₃, add_zero] at heq
    have hvan : c₀ * (∏ i : Fin 3, ((1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) ^ a₁ i) +
        c₁ * (∏ i : Fin 3, ((1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) ^ a₂ i) +
        c₂ * (∏ i : Fin 3, ((1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) ^ a₃ i) = 0 := by
      have ha₁ : a₁ 0 = 1 ∧ a₁ 1 = 0 ∧ a₁ 2 = 0 := ⟨rfl, rfl, rfl⟩
      have ha₂ : a₂ 0 = 0 ∧ a₂ 1 = 1 ∧ a₂ 2 = 0 := ⟨rfl, rfl, rfl⟩
      have ha₃ : a₃ 0 = 0 ∧ a₃ 1 = 0 ∧ a₃ 2 = 1 := ⟨rfl, rfl, rfl⟩
      rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three,
        ha₁.1, ha₁.2.1, ha₁.2.2, ha₂.1, ha₂.2.1, ha₂.2.2, ha₃.1, ha₃.2.1, ha₃.2.2]
      simpa only [pow_one, pow_zero, mul_one, one_mul, mul_one_div] using heq
    rcases hB q e hq_p hq_o hq_inj he hvan with hbd | hell
    · intro i
      refine hbd i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      fin_cases i <;> decide
    · exfalso
      have hsum2 : (∑ i : Fin 3, (fun i ↦ (fun i ↦ max (a₁ i) (max (a₂ i) (a₃ i))) i - a₁ i) i) = 2 := by
        decide
      have := hell.2.1
      omega
  · -- Inhomogeneous hyperplane `c₃ ≠ 0`: 100% unconditional Egyptian-fraction cascade!
    let M₀ : ℕ := ((|c₀| + |c₁| + |c₂|) / |c₃|).num.natAbs
    let B₀_of : ℕ → ℕ := fun u ↦
      (affine_line_dim2_prime_pow_bound_pvd c₁ c₂ (c₃ + c₀ / (u : ℚ)) hc₁ hc₂).choose
    let B₁_of : ℕ → ℕ := fun u ↦
      (affine_line_dim2_prime_pow_bound_pvd c₀ c₂ (c₃ + c₁ / (u : ℚ)) hc₀ hc₂).choose
    let B₂_of : ℕ → ℕ := fun u ↦
      (affine_line_dim2_prime_pow_bound_pvd c₀ c₁ (c₃ + c₂ / (u : ℚ)) hc₀ hc₁).choose
    let B_H : ℕ := max (M₀ + 1) (max ((Finset.Icc 1 M₀).sup B₀_of)
      (max ((Finset.Icc 1 M₀).sup B₁_of) ((Finset.Icc 1 M₀).sup B₂_of)))
    refine ⟨B_H, fun q e hq_p _hq_o hq_inj he heq ↦ ?_⟩
    set X : Fin 3 → ℕ := fun i ↦ q i ^ (2 * e i + 1)
    have hX_pos : ∀ i, 0 < X i := fun i ↦ pow_pos (hq_p i).pos _
    have hXq_pos : ∀ i, (0 : ℚ) < (X i : ℚ) := fun i ↦ Nat.cast_pos.mpr (hX_pos i)
    have heq' : c₀ / (X 0 : ℚ) + c₁ / (X 1 : ℚ) + c₂ / (X 2 : ℚ) + c₃ = 0 := by
      simpa only [X, Nat.cast_pow] using heq
    set m : ℕ := min (X 0) (min (X 1) (X 2))
    have hm_pos : 0 < m := lt_min (hX_pos 0) (lt_min (hX_pos 1) (hX_pos 2))
    have hm_le : m ≤ M₀ := by
      have hc3_eq : c₃ = -(c₀ / (X 0 : ℚ) + c₁ / (X 1 : ℚ) + c₂ / (X 2 : ℚ)) := by linarith
      have hc3_abs : |c₃| ≤ (|c₀| + |c₁| + |c₂|) / (m : ℚ) := by
        rw [hc3_eq, abs_neg]
        have htri : |c₀ / (X 0 : ℚ) + c₁ / (X 1 : ℚ) + c₂ / (X 2 : ℚ)| ≤
            |c₀| / (X 0 : ℚ) + |c₁| / (X 1 : ℚ) + |c₂| / (X 2 : ℚ) := by
          have h1 := abs_add_le (c₀ / (X 0 : ℚ) + c₁ / (X 1 : ℚ)) (c₂ / (X 2 : ℚ))
          have h2 := abs_add_le (c₀ / (X 0 : ℚ)) (c₁ / (X 1 : ℚ))
          rw [abs_div, abs_of_pos (hXq_pos 2)] at h1
          rw [abs_div, abs_div, abs_of_pos (hXq_pos 0), abs_of_pos (hXq_pos 1)] at h2
          linarith
        have hmq : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
        have h0 : |c₀| / (X 0 : ℚ) ≤ |c₀| / (m : ℚ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hmq (Nat.cast_le.mpr (min_le_left _ _))
        have h1 : |c₁| / (X 1 : ℚ) ≤ |c₁| / (m : ℚ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hmq
            (Nat.cast_le.mpr (le_trans (min_le_right _ _) (min_le_left _ _)))
        have h2 : |c₂| / (X 2 : ℚ) ≤ |c₂| / (m : ℚ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hmq
            (Nat.cast_le.mpr (le_trans (min_le_right _ _) (min_le_right _ _)))
        have hsum : (|c₀| + |c₁| + |c₂|) / (m : ℚ) =
            |c₀| / (m : ℚ) + |c₁| / (m : ℚ) + |c₂| / (m : ℚ) := by ring
        linarith
      have hmq : (m : ℚ) ≤ (|c₀| + |c₁| + |c₂|) / |c₃| := by
        have hmp : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
        have hc3p : 0 < |c₃| := abs_pos.mpr hc₃
        rw [le_div_iff₀ hc3p]
        have := (le_div_iff₀ hmp).mp hc3_abs
        linarith
      have hM_ge : (|c₀| + |c₁| + |c₂|) / |c₃| ≤ (M₀ : ℚ) := by
        have hnn : 0 ≤ (|c₀| + |c₁| + |c₂|) / |c₃| := by positivity
        simpa only [abs_of_nonneg hnn] using rat_abs_le_num_natAbs_pvd ((|c₀| + |c₁| + |c₂|) / |c₃|)
      exact Nat.cast_le.mp (hmq.trans hM_ge)
    have hmin_cases : X 0 ≤ M₀ ∨ X 1 ≤ M₀ ∨ X 2 ≤ M₀ := by
      have : m = X 0 ∨ m = X 1 ∨ m = X 2 := by dsimp only [m]; omega
      omega
    rcases hmin_cases with h0 | h1 | h2
    · have hmem : X 0 ∈ Finset.Icc 1 M₀ := Finset.mem_Icc.mpr ⟨hX_pos 0, h0⟩
      have hspec := (affine_line_dim2_prime_pow_bound_pvd c₁ c₂ (c₃ + c₀ / (X 0 : ℚ)) hc₁ hc₂).choose_spec
        (q 1) (q 2) (e 1) (e 2) (hq_p 1) (hq_p 2)
        (fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hq_inj h)) (he 1) (he 2)
        (by simpa only [X, Nat.cast_pow] using (by linarith : c₁ / (X 1 : ℚ) + c₂ / (X 2 : ℚ) + (c₃ + c₀ / (X 0 : ℚ)) = 0))
      have hsup : B₀_of (X 0) ≤ B_H :=
        le_trans (Finset.le_sup (f := B₀_of) hmem) (le_trans (le_max_left _ _) (le_max_right _ _))
      intro i; fin_cases i
      · exact lt_of_lt_of_le (Nat.lt_succ_of_le h0) (le_max_left _ _)
      · exact lt_of_lt_of_le hspec.1 hsup
      · exact lt_of_lt_of_le hspec.2 hsup
    · have hmem : X 1 ∈ Finset.Icc 1 M₀ := Finset.mem_Icc.mpr ⟨hX_pos 1, h1⟩
      have hspec := (affine_line_dim2_prime_pow_bound_pvd c₀ c₂ (c₃ + c₁ / (X 1 : ℚ)) hc₀ hc₂).choose_spec
        (q 0) (q 2) (e 0) (e 2) (hq_p 0) (hq_p 2)
        (fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hq_inj h)) (he 0) (he 2)
        (by simpa only [X, Nat.cast_pow] using (by linarith : c₀ / (X 0 : ℚ) + c₂ / (X 2 : ℚ) + (c₃ + c₁ / (X 1 : ℚ)) = 0))
      have hsup : B₁_of (X 1) ≤ B_H :=
        le_trans (Finset.le_sup (f := B₁_of) hmem)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      intro i; fin_cases i
      · exact lt_of_lt_of_le hspec.1 hsup
      · exact lt_of_lt_of_le (Nat.lt_succ_of_le h1) (le_max_left _ _)
      · exact lt_of_lt_of_le hspec.2 hsup
    · have hmem : X 2 ∈ Finset.Icc 1 M₀ := Finset.mem_Icc.mpr ⟨hX_pos 2, h2⟩
      have hspec := (affine_line_dim2_prime_pow_bound_pvd c₀ c₁ (c₃ + c₂ / (X 2 : ℚ)) hc₀ hc₁).choose_spec
        (q 0) (q 1) (e 0) (e 1) (hq_p 0) (hq_p 1)
        (fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hq_inj h)) (he 0) (he 1)
        (by simpa only [X, Nat.cast_pow] using (by linarith : c₀ / (X 0 : ℚ) + c₁ / (X 1 : ℚ) + (c₃ + c₂ / (X 2 : ℚ)) = 0))
      have hsup : B₂_of (X 2) ≤ B_H :=
        le_trans (Finset.le_sup (f := B₂_of) hmem)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      intro i; fin_cases i
      · exact lt_of_lt_of_le hspec.1 hsup
      · exact lt_of_lt_of_le hspec.2 hsup
      · exact lt_of_lt_of_le (Nat.lt_succ_of_le h2) (le_max_left _ _)

/-! ### Block 3 — Coordinate-Fixing Elimination (`Theorem A`) & Forced `Φ₃` Escape (`Theorem D`) -/

/-- Helper: third index in `Fin 3` distinct from two distinct indices. -/
private theorem third_idx_fin3_pvd {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ x : Fin 3, x = i ∨ x = j ∨ x = k := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨2, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact ⟨1, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact ⟨2, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact absurd rfl hij
  · exact ⟨0, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact ⟨1, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact ⟨0, by decide, by decide, fun x ↦ by fin_cases x <;> simp⟩
  · exact absurd rfl hij

/-- Pure `ℕ` upper bound `σ 1 (q ^ (2 * e)) < 2 * q ^ (2 * e)` and `σ 1 (q ^ (2 * e)) < q ^ (2 * e + 1)`
for an odd prime `q`. -/
private theorem sigma_prime_pow_bounds_pvd {q e : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    σ 1 (q ^ (2 * e)) < 2 * q ^ (2 * e) ∧ σ 1 (q ^ (2 * e)) < q ^ (2 * e + 1) := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have hq2 : 2 ≤ q - 1 := by omega
  have hlt1 : (q - 1) * σ 1 (q ^ (2 * e)) < q ^ (2 * e + 1) := by omega
  have hlt2 : σ 1 (q ^ (2 * e)) < q ^ (2 * e + 1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < q - 1)) hlt1
  have hlt3 : σ 1 (q ^ (2 * e)) < 2 * q ^ (2 * e) := by
    have hmul : (q - 1) * σ 1 (q ^ (2 * e)) < (q - 1) * (2 * q ^ (2 * e)) := by
      have hq_le : q ≤ 2 * (q - 1) := by omega
      calc (q - 1) * σ 1 (q ^ (2 * e)) < q ^ (2 * e + 1) := hlt1
        _ = q * q ^ (2 * e) := by rw [pow_succ']
        _ ≤ (2 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hq_le
        _ = (q - 1) * (2 * q ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hlt3, hlt2⟩

/-- Pure `ℕ` lower bound `q ^ k < σ 1 (q ^ k)` for `1 ≤ k`. -/
private theorem pow_lt_sigma_pvd {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hs : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

/-- Pure `ℕ` congruence `σ 1 (q ^ k) % q = 1`. -/
private theorem sigma_prime_pow_mod_self_pvd {q k : ℕ} (hq : q.Prime) :
    σ 1 (q ^ k) % q = 1 := by
  have h1 : σ 1 (q ^ k) = 1 + q * ∑ i ∈ Finset.range k, q ^ i := by
    rw [sigma_one_prime_pow hq, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.one_lt]

/-- Factorization of a positive divisor `x ∣ P.index` avoiding a third prime `p₃` when
`P.index.primeFactors = {p₁, p₂, p₃}`. -/
private theorem dvd_index_avoid_prime_factor_pvd {n p₁ p₂ p₃ x : ℕ}
    (P : OddPerfectParams n) (hpf : P.index.primeFactors = {p₁, p₂, p₃})
    (h12 : p₁ ≠ p₂) (hx_pos : 0 < x) (hx_dvd : x ∣ P.index) (hndvd : ¬ p₃ ∣ x) :
    x = p₁ ^ x.factorization p₁ * p₂ ^ x.factorization p₂ ∧
      x.factorization p₁ ≤ 2 * P.m.factorization p₁ ∧
      x.factorization p₂ ≤ 2 * P.m.factorization p₂ := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hx_dvd_m2 : x ∣ P.m ^ 2 := dvd_trans hx_dvd hd_dvd_m2
  have hsub : x.primeFactors ⊆ ({p₁, p₂} : Finset ℕ) := by
    intro r hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
        dvd_trans (Nat.dvd_of_mem_primeFactors hr) hx_dvd, hd_pos.ne'⟩
    rw [hpf] at hr_d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d ⊢
    rcases hr_d with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Nat.dvd_of_mem_primeFactors hr) hndvd
  have hprod : x = p₁ ^ x.factorization p₁ * p₂ ^ x.factorization p₂ := by
    have hself := Nat.prod_factorization_pow_eq_self hx_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hself
    conv_lhs => rw [← hself]
    rw [Finset.prod_subset hsub]
    · rw [Finset.prod_pair h12]
    · intro r _ hr_not
      have h0 : x.factorization r = 0 := by
        by_contra hne
        exact hr_not (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hne)
      rw [h0, pow_zero]
  have hfac_le : ∀ r, x.factorization r ≤ 2 * P.m.factorization r := fun r ↦ by
    have h1 := (Nat.factorization_le_iff_dvd hx_pos.ne' (pow_ne_zero 2 hm_pos.ne')).mpr hx_dvd_m2 r
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at h1
    exact h1
  exact ⟨hprod, hfac_le p₁, hfac_le p₂⟩

/-- *abc* engine for `q ^ 2 + q + 1 = c * r ^ b` with `1 ≤ c ≤ M` and `3 ≤ b`:
gives `(q : ℝ) ^ 16 < K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75` via pure integer powers. -/
private theorem phi3_eq_c_mul_prime_pow_ge3_abc_pvd
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r c b M : ℕ} (hq : q.Prime) (hr : r.Prime) (hc : 1 ≤ c) (hcM : c ≤ M)
    (hb : 3 ≤ b) (heq : q ^ 2 + q + 1 = c * r ^ b) :
    (q : ℝ) ^ 16 < K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hsum : 1 + (q - 1) * (c * r ^ b) = q ^ 3 := by
    rw [← heq]
    zify [hq.one_le]
    ring
  have hB_pos : 0 < (q - 1) * (c * r ^ b) :=
    Nat.mul_pos (by omega) (Nat.mul_pos hc (pow_pos hr.pos b))
  have hcop : Nat.Coprime 1 ((q - 1) * (c * r ^ b)) := Nat.coprime_one_left _
  have habc := (hABC (1 / 24) (by norm_num)).2 1 ((q - 1) * (c * r ^ b)) (q ^ 3)
    Nat.one_pos hB_pos hsum hcop
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hR_pos : 0 < c * r * (q - 1) * q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc hr.pos) (by omega)) hq.pos
  have hrad_le : radical (1 * ((q - 1) * (c * r ^ b)) * q ^ 3) ≤ c * r * (q - 1) * q := by
    refine radical_le_of_prime_dvd_pvd hR_pos fun p hp hpd ↦ ?_
    rw [one_mul] at hpd
    rcases hp.dvd_mul.mp hpd with h1 | hq3
    · rcases hp.dvd_mul.mp h1 with hqm1 | hcrb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqm1 _) q
      · rcases hp.dvd_mul.mp hcrb with hpc | hprb
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc r) _) q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hprb) c) _) q
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq3) _
  have hr3_lt : r ^ 3 < 2 * q ^ 2 := by
    have h1 : r ^ 3 ≤ c * r ^ b :=
      le_trans (Nat.pow_le_pow_right hr.pos hb) (Nat.le_mul_of_pos_left _ hc)
    have h2 : q ^ 2 + q + 1 < 2 * q ^ 2 := by nlinarith
    omega
  have hR3_lt : (c * r * (q - 1) * q) ^ 3 < 2 * M ^ 3 * q ^ 8 := by
    have hqm1 : q - 1 ≤ q := Nat.sub_le q 1
    calc
      (c * r * (q - 1) * q) ^ 3 = c ^ 3 * r ^ 3 * (q - 1) ^ 3 * q ^ 3 := by ring
      _ < M ^ 3 * (2 * q ^ 2) * q ^ 3 * q ^ 3 := by
        have h1 : c ^ 3 * r ^ 3 < M ^ 3 * (2 * q ^ 2) :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hcM 3) hr3_lt (pow_pos (by omega : 0 < M) 3)
        have h2 : (q - 1) ^ 3 * q ^ 3 ≤ q ^ 3 * q ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqm1 3)
        have h3 : (c ^ 3 * r ^ 3) * ((q - 1) ^ 3 * q ^ 3) <
            (M ^ 3 * (2 * q ^ 2)) * (q ^ 3 * q ^ 3) :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
        linarith
      _ = 2 * M ^ 3 * q ^ 8 := by ring
  have hrad_r : (radical (1 * ((q - 1) * (c * r ^ b)) * q ^ 3) : ℝ) ^ (1 + (1 : ℝ) / 24) ≤
      ((c * r * (q - 1) * q : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le) (by norm_num)
  have hq3_lt : ((q ^ 3 : ℕ) : ℝ) < K (1 / 24) * ((c * r * (q - 1) * q : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24) :=
    lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrad_r hK_pos.le)
  have hpow72 : (((q ^ 3 : ℕ) : ℝ)) ^ 72 <
      (K (1 / 24) * ((c * r * (q - 1) * q : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 72 :=
    pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by decide)
  have hrpow72 : (((c * r * (q - 1) * q : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 72 =
      (((c * r * (q - 1) * q : ℕ) : ℝ) ^ 3) ^ 25 := by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      show (1 + (1 : ℝ) / 24) * (72 : ℕ) = (75 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  have hR3_r : ((c * r * (q - 1) * q : ℕ) : ℝ) ^ 3 < 2 * (M : ℝ) ^ 3 * (q : ℝ) ^ 8 := by
    exact_mod_cast hR3_lt
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hcomb : (q : ℝ) ^ 16 * (q : ℝ) ^ 200 <
      (K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75) * (q : ℝ) ^ 200 := by
    calc
      (q : ℝ) ^ 16 * (q : ℝ) ^ 200 = (((q ^ 3 : ℕ) : ℝ)) ^ 72 := by push_cast; ring
      _ < K (1 / 24) ^ 72 * (((c * r * (q - 1) * q : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 72 := by
            rwa [mul_pow] at hpow72
      _ = K (1 / 24) ^ 72 * (((c * r * (q - 1) * q : ℕ) : ℝ) ^ 3) ^ 25 := by rw [hrpow72]
      _ < K (1 / 24) ^ 72 * (2 * (M : ℝ) ^ 3 * (q : ℝ) ^ 8) ^ 25 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR3_r (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75) * (q : ℝ) ^ 200 := by ring
  exact lt_of_mul_lt_mul_right hcomb (pow_nonneg hq_rpos.le 200)

/-- Modular elimination when `q_o ∣ σ 1 (q₀ ^ (ℓ - 1))` (`ℓ` odd prime) and
`σ 1 (q_o ^ (2 * e_o)) = c * q₀ ^ b₀`: either `q_o ∣ c ^ ℓ - 1` (`2 ≤ c`), OR `c = 1 ∧ 3 ≤ b₀`,
OR `c = 1 ∧ q_o = ℓ`. -/
private theorem mod_cyclotomic_elim_pvd {q₀ q_o ℓ c b₀ e_o : ℕ}
    (hq₀ : q₀.Prime) (hqo : q_o.Prime) (hℓ_prime : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hc : 1 ≤ c) (he_o : 1 ≤ e_o)
    (hdvd : q_o ∣ σ 1 (q₀ ^ (ℓ - 1)))
    (hσ : σ 1 (q_o ^ (2 * e_o)) = c * q₀ ^ b₀) :
    (2 ≤ c ∧ q_o ≤ c ^ ℓ) ∨ (c = 1 ∧ 3 ≤ b₀) ∨ (c = 1 ∧ q_o = ℓ) := by
  have hℓ_ge3 : 3 ≤ ℓ := by
    rcases hℓ_odd with ⟨k, hk⟩
    have := hℓ_prime.two_le
    omega
  have hq0_pow : q₀ ^ ℓ ≡ 1 [MOD q_o] := by
    have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ (ℓ - 1)) = q₀ ^ ℓ := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq₀ (ℓ - 1)
      rwa [show ℓ - 1 + 1 = ℓ by omega] at h
    rcases hdvd with ⟨k, hk⟩
    rw [hk] at hgeom
    rw [Nat.ModEq, ← hgeom]
    have hre : 1 + (q₀ - 1) * (q_o * k) = 1 + q_o * ((q₀ - 1) * k) := by ring
    rw [hre, Nat.add_mul_mod_self_left]
  have hc_mod : c * q₀ ^ b₀ ≡ 1 [MOD q_o] := by
    rw [Nat.ModEq, ← hσ, sigma_prime_pow_mod_self_pvd hqo, Nat.mod_eq_of_lt hqo.one_lt]
  have hc_pow : c ^ ℓ ≡ 1 [MOD q_o] := by
    have h1 : (c * q₀ ^ b₀) ^ ℓ ≡ 1 ^ ℓ [MOD q_o] := hc_mod.pow ℓ
    rw [mul_pow, one_pow, ← pow_mul, mul_comm b₀ ℓ, pow_mul] at h1
    have h2 : (q₀ ^ ℓ) ^ b₀ ≡ 1 [MOD q_o] := by
      simpa only [one_pow] using hq0_pow.pow b₀
    have h3 : c ^ ℓ * (q₀ ^ ℓ) ^ b₀ ≡ c ^ ℓ * 1 [MOD q_o] :=
      Nat.ModEq.mul_left (c ^ ℓ) h2
    rw [mul_one] at h3
    exact h3.symm.trans h1
  by_cases hc2 : 2 ≤ c
  · left
    refine ⟨hc2, ?_⟩
    have hc_pow_ge2 : 2 ≤ c ^ ℓ := le_trans hc2 (Nat.le_self_pow (by omega) c)
    have hdvd_sub : q_o ∣ c ^ ℓ - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 : (c ^ ℓ - 1 + 1) % q_o = 1 % q_o := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ c ^ ℓ)]; exact hc_pow
      have hsub := Nat.ModEq.add_right_cancel' 1 (by
        rw [Nat.ModEq, Nat.sub_add_cancel (by omega : 1 ≤ c ^ ℓ), zero_add]
        exact hc_pow : (c ^ ℓ - 1) + 1 ≡ 0 + 1 [MOD q_o])
      exact hsub
    exact le_trans (Nat.le_of_dvd (by omega) hdvd_sub) (Nat.sub_le _ 1)
  · right
    have hc1 : c = 1 := by omega
    subst hc1
    rw [one_mul] at hc_mod hσ
    by_cases hb3 : 3 ≤ b₀
    · exact Or.inl ⟨rfl, hb3⟩
    · right
      refine ⟨rfl, ?_⟩
      have hb_pos : 1 ≤ b₀ := by
        by_contra h0
        have hb0 : b₀ = 0 := by omega
        rw [hb0, pow_zero] at hσ
        have hlt := pow_lt_sigma_pvd hqo (by omega : 1 ≤ 2 * e_o)
        have hpow_ge : 1 ≤ q_o ^ (2 * e_o) := Nat.one_le_pow _ _ hqo.pos
        omega
      have hq0_mod1 : q₀ ≡ 1 [MOD q_o] := by
        have hb12 : b₀ = 1 ∨ b₀ = 2 := by omega
        rcases hb12 with rfl | rfl
        · simpa only [pow_one] using hc_mod
        · rcases hℓ_odd with ⟨k, hk⟩
          have h2k : (q₀ ^ 2) ^ k ≡ 1 [MOD q_o] := by
            simpa only [one_pow] using hc_mod.pow k
          have hmul : q₀ * (q₀ ^ 2) ^ k ≡ q₀ * 1 [MOD q_o] := Nat.ModEq.mul_left q₀ h2k
          have hpow_eq : q₀ * (q₀ ^ 2) ^ k = q₀ ^ ℓ := by
            rw [hk, ← pow_mul, ← pow_succ', mul_comm 2 k]
          rw [hpow_eq, mul_one] at hmul
          exact hmul.symm.trans hq0_pow
      have hσ_mod : σ 1 (q₀ ^ (ℓ - 1)) ≡ ℓ [MOD q_o] := by
        rw [sigma_one_prime_pow hq₀, show ℓ - 1 + 1 = ℓ by omega]
        have hsum : ∑ i ∈ Finset.range ℓ, q₀ ^ i ≡ ∑ _i ∈ Finset.range ℓ, 1 [MOD q_o] := by
          clear hdvd hσ hc_mod hq0_pow hc_pow hℓ_prime hℓ_odd hℓ_ge3
          induction ℓ with
          | zero => simp [Nat.ModEq]
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            exact ih.add (by simpa only [one_pow] using hq0_mod1.pow m)
        simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] using hsum
      have hqo_dvd_ℓ : q_o ∣ ℓ := by
        rw [Nat.dvd_iff_mod_eq_zero]
        rw [Nat.ModEq] at hσ_mod
        rw [← hσ_mod, ← Nat.dvd_iff_mod_eq_zero]
        exact hdvd
      exact (Nat.prime_dvd_prime_iff_eq hqo hℓ_prime).mp hqo_dvd_ℓ

private theorem finset_triple_rot_pvd (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {b, c, a} := by
  ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
         fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

private theorem finset_triple_swap12_pvd (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {b, a, c} := by
  ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
         fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

private theorem finset_triple_swap23_pvd (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {a, c, b} := by
  ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
         fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

private theorem finset_triple_rot2_pvd (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {c, a, b} := by
  rw [finset_triple_rot_pvd, finset_triple_rot_pvd]

/-- Core radical bound for **Theorem A Part 1**: under `EffectiveABCConjectureStmt K`,
when `P.α = 1`, `ω(P.index) = 3`, `i_fix ≠ i₀`, `q i_fix ^ (2 * e_f + 1) ≤ M₀`, and `e₀ ≠ 2`,
`radical P.index` is uniformly bounded by an explicit `R_A : ℕ`. -/
private theorem lock_c_omega_three_coord_fixed_rad_part1_pvd
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (M₀ : ℕ) :
    ∃ R_A : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q : Fin 3 → ℕ),
        Function.Injective q →
        (∀ i, q i ∈ P.index.primeFactors) →
        P.index.primeFactors = {q 0, q 1, q 2} →
        ∀ (i₀ i_fix : Fin 3),
          i_fix ≠ i₀ →
          P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))) →
          q i_fix ^ (2 * P.m.factorization (q i_fix) + 1) ≤ M₀ →
          P.m.factorization (q i₀) ≠ 2 →
          radical P.index ≤ R_A := by
  let M : ℕ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK26_pos : 0 < K (1 / 26) := (hABC (1 / 26) (by norm_num)).1
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hK480_pos : 0 < K (1 / 480) := (hABC (1 / 480) (by norm_num)).1
  obtain ⟨B_real, hB_e1, hB_e4, hB_e5, hB_M3, hB_T12, hB_phi3, hB_e5b2, hB_e3g0, hB_e3c2, hB_e3nl, hB_e37⟩ :
      ∃ B_real : ℝ,
        K (1 / 480) ^ 317 ≤ B_real ∧
        max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169) ≤ B_real ∧
        (max (K (1 / 96)) 1) ^ 169 ≤ B_real ∧
        (M : ℝ) ^ 3 ≤ B_real ∧
        (max (K (1 / 24)) 1) ^ 18 ≤ B_real ∧
        (K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75) ^ 3 ≤ B_real ∧
        (M : ℝ) ^ 2 * (K (1 / 24) ^ 72 * (M : ℝ) ^ 150) ^ 2 ≤ B_real ∧
        (M : ℝ) ^ 2 * (K (1 / 26) ^ 52 * (M : ℝ) ^ 135) ^ 2 ≤ B_real ∧
        (M : ℝ) ^ 8 * (K (1 / 24) ^ 72 * ((M : ℝ) ^ 8) ^ 75) ≤ B_real ∧
        (M : ℝ) * K (1 / 24) ^ 9 ≤ B_real ∧
        (7 * (M : ℝ)) * (K (1 / 24) ^ 72 * (7 * (M : ℝ)) ^ 75) ≤ B_real := by
    refine ⟨max (K (1 / 480) ^ 317)
      (max (max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169))
        (max (max ((M : ℝ) ^ 3) ((max (K (1 / 24)) 1) ^ 18))
          (max ((K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75) ^ 3)
            (max ((M : ℝ) ^ 2 * (K (1 / 24) ^ 72 * (M : ℝ) ^ 150) ^ 2)
              (max ((M : ℝ) ^ 2 * (K (1 / 26) ^ 52 * (M : ℝ) ^ 135) ^ 2)
                (max ((M : ℝ) ^ 8 * (K (1 / 24) ^ 72 * ((M : ℝ) ^ 8) ^ 75))
                  (max ((M : ℝ) * K (1 / 24) ^ 9)
                    ((7 * (M : ℝ)) * (K (1 / 24) ^ 72 * (7 * (M : ℝ)) ^ 75))))))))), ?_⟩
    refine ⟨le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))))),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))))))⟩
  obtain ⟨R_A, hR_A⟩ := exists_nat_gt B_real
  refine ⟨R_A, fun n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i_fix hfix_ne hp_dvd hfix_le he0_ne2 ↦ ?_⟩
  suffices hrad_lt : (radical P.index : ℝ) < B_real by
    exact (Nat.cast_lt.mp (lt_trans hrad_lt hR_A)).le
  obtain ⟨i_o, hio_i0, hio_fix, hall_idx⟩ := third_idx_fin3_pvd hfix_ne.symm
  set q₀ : ℕ := q i₀
  set q_f : ℕ := q i_fix
  set q_o : ℕ := q i_o
  set e₀ : ℕ := P.m.factorization q₀
  set e_f : ℕ := P.m.factorization q_f
  set e_o : ℕ := P.m.factorization q_o
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have hq_odd : ∀ i, Odd (q i) := fun i ↦ by
    have hd_dvd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right hd_dvd_m2 _
    have hqd : q i ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors (hq_mem i)) hd_dvd_n
    rcases Nat.even_or_odd (q i) with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqd))
    · exact hod
  have hq_ge3 : ∀ i, 3 ≤ q i := fun i ↦ by
    have hp := (hq_prime i).two_le
    rcases hq_odd i with ⟨k, hk⟩
    omega
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦
    Nat.mem_primeFactors.mpr ⟨hq_prime i,
      (hq_prime i).dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_mem i)) hd_dvd_m2),
      hm_pos.ne'⟩
  have he_ge1 : ∀ i, 1 ≤ P.m.factorization (q i) := fun i ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization P.m ▸ hq_m i))
  have he0_ge1 : 1 ≤ e₀ := he_ge1 i₀
  have hef_ge1 : 1 ≤ e_f := he_ge1 i_fix
  have heo_ge1 : 1 ≤ e_o := he_ge1 i_o
  have hpf_set : P.index.primeFactors = {q₀, q_f, q_o} := by
    ext r; rw [hpf]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · rcases hall_idx 0 with h | h | h <;> [left; (right; left); (right; right)] <;> simp [q₀, q_f, q_o, h]
      · rcases hall_idx 1 with h | h | h <;> [left; (right; left); (right; right)] <;> simp [q₀, q_f, q_o, h]
      · rcases hall_idx 2 with h | h | h <;> [left; (right; left); (right; right)] <;> simp [q₀, q_f, q_o, h]
    · rintro (rfl | rfl | rfl)
      · fin_cases i₀ <;> simp [q₀]
      · fin_cases i_fix <;> simp [q_f]
      · fin_cases i_o <;> simp [q_o]
  have hne_0f : q₀ ≠ q_f := fun h ↦ hfix_ne.symm (hq_inj h)
  have hne_0o : q₀ ≠ q_o := fun h ↦ hio_i0.symm (hq_inj h)
  have hne_fo : q_f ≠ q_o := fun h ↦ hio_fix.symm (hq_inj h)
  have hω3 : omega P.index = 3 := by
    unfold omega
    rw [hpf_set, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_fo]
    · simp [hne_0f, hne_0o]
  have hrad_eq : radical P.index = q₀ * q_f * q_o := by
    unfold radical
    rw [hpf_set, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
    · ring
    · simp [hne_fo]
    · simp [hne_0f, hne_0o]
  have hqf_pow_le_M : q_f ^ (2 * e_f + 1) ≤ M := le_trans hfix_le (le_max_left _ _)
  have hqf_le_M : q_f ≤ M := le_trans (Nat.le_self_pow (by omega) q_f) hqf_pow_le_M
  have hqf_2ef_le_M : q_f ^ (2 * e_f) ≤ M :=
    le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos (by omega)) hqf_pow_le_M
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hg_pos : 0 < g := hstruct.1
  have hg_cop_q0 : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hg_dvd_σ0 : g ∣ σ 1 (q₀ ^ (2 * e₀)) := hstruct.2.2.2.2.2.2.1
  have hg_ndvd_q0 : ¬ q₀ ∣ g := fun h ↦
    (hq_prime i₀).not_dvd_one (by rw [← hg_cop_q0.gcd_eq_one]; exact Nat.dvd_gcd h dvd_rfl)
  have hg_fac := dvd_index_avoid_prime_factor_pvd (p₁ := q_f) (p₂ := q_o) (p₃ := q₀) P
    (hpf_set.trans (finset_triple_rot_pvd q₀ q_f q_o))
    hne_fo hg_pos hg_dvd_d hg_ndvd_q0
  have huniq := (alpha_one_unique_euler_generator n hodd hperf P hα1)
  have hσqo_dvd_d : σ 1 (q_o ^ (2 * e_o)) ∣ P.index := by
    obtain ⟨q₀', hq₀'_m, hp_dvd', hrest⟩ := huniq
    have heq0 : q₀ = q₀' := hrest.1 q₀ (hq_m i₀) hp_dvd
    rw [← heq0] at hrest
    exact hrest.2.2.2.1 q_o (hq_m i_o) hne_0o.symm
  have hσqo_pos : 0 < σ 1 (q_o ^ (2 * e_o)) :=
    lt_trans (pow_pos (hq_prime i_o).pos _) (pow_lt_sigma_pvd (hq_prime i_o) (by omega))
  have hσqo_ndvd_qo : ¬ q_o ∣ σ 1 (q_o ^ (2 * e_o)) := by
    intro h
    have h1 := Nat.dvd_iff_mod_eq_zero.mp h
    rw [sigma_prime_pow_mod_self_pvd (hq_prime i_o)] at h1
    omega
  have hσqo_fac := dvd_index_avoid_prime_factor_pvd (p₁ := q_f) (p₂ := q₀) (p₃ := q_o) P
    (hpf_set.trans (finset_triple_swap12_pvd q₀ q_f q_o))
    hne_0f.symm hσqo_pos hσqo_dvd_d hσqo_ndvd_qo
  -- Helper: bound `radical P.index < B_real` when `q_o = max(d.pf)` and `e_o ≥ 2` (via `T12.1`).
  have hT12_1 : q₀ < q_o → q_f < q_o → 2 ≤ e_o → (radical P.index : ℝ) < B_real := by
    intro h0o hfo heo2
    have hqm_max : ∀ r ∈ P.index.primeFactors, r ≤ q_o := by
      intro r hr; rw [hpf_set] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> omega
    have hres := (alpha_one_non_max_prime_large_exp_effective_abc K hABC n 3 hodd hperf P hα1
      (by decide) hω3 q₀ (hq_m i₀) hp_dvd q_o (hq_mem i_o) hqm_max hne_0o.symm (by omega)).2 rfl
    have hqo5 : (q_o : ℝ) < max (K (1 / 24)) 1 ^ 6 := by
      have h1 : (q_o : ℝ) ≤ (q_o : ℝ) ^ 5 :=
        le_self_pow₀ (by exact_mod_cast (hq_prime i_o).one_le) (by decide)
      calc (q_o : ℝ) ≤ (q_o : ℝ) ^ 5 := h1
        _ < K (1 / 24) ^ 6 := hres.1
        _ ≤ (max (K (1 / 24)) 1) ^ 6 := pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 6
    have hrad_lt_qo3 : radical P.index < q_o ^ 3 := by
      rw [hrad_eq]
      have h1 : q₀ * q_f < q_o * q_o := Nat.mul_lt_mul'' h0o hfo
      calc q₀ * q_f * q_o < q_o * q_o * q_o := Nat.mul_lt_mul_of_pos_right h1 (hq_prime i_o).pos
        _ = q_o ^ 3 := by ring
    have hrad_r : (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 18 := by
      calc (radical P.index : ℝ) < ((q_o ^ 3 : ℕ) : ℝ) := Nat.cast_lt.mpr hrad_lt_qo3
        _ = (q_o : ℝ) ^ 3 := by push_cast; ring
        _ < ((max (K (1 / 24)) 1) ^ 6) ^ 3 := pow_lt_pow_left₀ hqo5 (Nat.cast_nonneg _) (by decide)
        _ = (max (K (1 / 24)) 1) ^ 18 := by ring
    exact lt_of_lt_of_le hrad_r hB_T12
  -- Helper: bound `radical P.index < B_real` when `q_o = max(d.pf)`, `e_o = 1`, `b₀ ≥ 3`.
  have hphi3_ge3 : q₀ < q_o → q_f < q_o → e_o = 1 →
      3 ≤ (σ 1 (q_o ^ (2 * e_o))).factorization q₀ → (radical P.index : ℝ) < B_real := by
    intro h0o hfo heo1 hb3
    set c : ℕ := q_f ^ (σ 1 (q_o ^ (2 * e_o))).factorization q_f
    have hc_pos : 1 ≤ c := Nat.one_le_pow _ _ (hq_prime i_fix).pos
    have hc_le_M : c ≤ M :=
      le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hσqo_fac.2.1) hqf_2ef_le_M
    have heq_phi3 : q_o ^ 2 + q_o + 1 = c * q₀ ^ (σ 1 (q_o ^ (2 * e_o))).factorization q₀ := by
      have h1 : σ 1 (q_o ^ 2) = q_o ^ 2 + q_o + 1 := by
        rw [sigma_one_prime_pow (hq_prime i_o)]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        ring
      conv_lhs => rw [← h1, show (2 : ℕ) = 2 * e_o by omega]
      exact hσqo_fac.1
    have hqo16 := phi3_eq_c_mul_prime_pow_ge3_abc_pvd K hABC (hq_prime i_o) (hq_prime i₀)
      hc_pos hc_le_M hb3 heq_phi3
    have hqo_lt : (q_o : ℝ) < K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75 :=
      lt_of_le_of_lt (le_self_pow₀ (by exact_mod_cast (hq_prime i_o).one_le) (by decide)) hqo16
    have hrad_lt_qo3 : radical P.index < q_o ^ 3 := by
      rw [hrad_eq]
      have h1 : q₀ * q_f < q_o * q_o := Nat.mul_lt_mul'' h0o hfo
      calc q₀ * q_f * q_o < q_o * q_o * q_o := Nat.mul_lt_mul_of_pos_right h1 (hq_prime i_o).pos
        _ = q_o ^ 3 := by ring
    have hrad_r : (radical P.index : ℝ) < (K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75) ^ 3 := by
      calc (radical P.index : ℝ) < (q_o : ℝ) ^ 3 := by exact_mod_cast hrad_lt_qo3
        _ < (K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75) ^ 3 :=
              pow_lt_pow_left₀ hqo_lt (Nat.cast_nonneg _) (by decide)
    exact lt_of_lt_of_le hrad_r hB_phi3
  -- Now split on `e₀`: `e₀ = 1`, `e₀ = 4`, `5 ≤ e₀`, `e₀ = 3` (since `e₀ ≥ 1` and `e₀ ≠ 2`).
  have he0_cases : e₀ = 1 ∨ e₀ = 3 ∨ e₀ = 4 ∨ 5 ≤ e₀ := by
    have hne2 : e₀ ≠ 2 := he0_ne2
    clear * - he0_ge1 hne2
    omega
  rcases he0_cases with he1 | he3 | he4 | he5
  · -- Case `e₀ = 1`: `alpha_one_omega_three_e0_one_complete_all_g_n480_abc`.
    exact lt_of_lt_of_le
      (alpha_one_omega_three_e0_one_complete_all_g_n480_abc K hABC hodd hperf P hα1 hω3
        (hq_m i₀) hp_dvd he1) hB_e1
  · -- Case `e₀ = 3`.
    set gf : ℕ := g.factorization q_f
    set go : ℕ := g.factorization q_o
    have hqf_gf_le : q_f ^ gf ≤ M :=
      le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hg_fac.2.1) hqf_2ef_le_M
    by_cases hgo0 : go = 0
    · -- Subcase `go = 0`: `g = q_f ^ gf ≤ M`.
      have hg_le_M : g ≤ M := by
        have h1 := hg_fac.1
        rw [hgo0, pow_zero, mul_one] at h1
        rw [h1]; exact hqf_gf_le
      by_cases hqo_small : q_o < M * q₀
      · -- `q_o < M * q₀`: `Eq2` at `ε = 1 / 26` with `s₂ = gcd(P.s, q₀)`, `s₁ = P.s / s₂ ≤ M * q_o`.
        set s₂ : ℕ := Nat.gcd P.s q₀
        set s₁ : ℕ := P.s / s₂
        have hs_eq : P.s = s₁ * s₂ := (Nat.div_mul_cancel (Nat.gcd_dvd_left P.s q₀)).symm
        have hs₂_pos : 0 < s₂ := Nat.gcd_pos_of_pos_left q₀ P.hs_pos
        have hs₁_pos : 0 < s₁ := Nat.div_pos (Nat.le_of_dvd P.hs_pos (Nat.gcd_dvd_left _ _)) hs₂_pos
        have hs₂_sub : ∀ r ∈ s₂.primeFactors, r ∣ q₀ * g * (q₀ - 1) * P.v := by
          intro r hr
          have hr_q0 : r ∣ q₀ := dvd_trans (Nat.dvd_of_mem_primeFactors hr) (Nat.gcd_dvd_right _ _)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr_q0 g) _) P.v
        have hs₁_dvd : s₁ ∣ q_f * q_o := by
          have hs_sqf : Squarefree P.s := P.hs_squarefree
          have hs₁_sqf : Squarefree s₁ := hs_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
          have hs₁_ndvd_q0 : ¬ q₀ ∣ s₁ := by
            intro hq0_s1
            have hq0_s : q₀ ∣ P.s := dvd_trans hq0_s1 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
            have hq0_s2 : q₀ ∣ s₂ := Nat.dvd_gcd hq0_s dvd_rfl
            have hq0_sq : q₀ * q₀ ∣ P.s := hs_eq.symm ▸ mul_dvd_mul hq0_s1 hq0_s2
            exact (hq_prime i₀).not_isUnit (hs_sqf q₀ hq0_sq)
          have hs₁_dvd_d : s₁ ∣ P.index :=
            dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
              (dvd_mul_right P.s (P.u ^ 2))
          have hs₁_fac := dvd_index_avoid_prime_factor_pvd (p₁ := q_f) (p₂ := q_o) (p₃ := q₀) P
            (hpf_set.trans (finset_triple_rot_pvd q₀ q_f q_o))
            hne_fo hs₁_pos hs₁_dvd_d hs₁_ndvd_q0
          have hle1 : ∀ r : ℕ, r.Prime → s₁.factorization r ≤ 1 := fun r hr ↦ by
            by_contra hgt
            have h2 : 2 ≤ s₁.factorization r := by omega
            have hd2 : r ^ 2 ∣ s₁ :=
              dvd_trans (Nat.pow_dvd_pow r h2) (Nat.ordProj_dvd s₁ r)
            rw [sq] at hd2
            exact hr.not_isUnit (hs₁_sqf r hd2)
          have hf1 : s₁.factorization q_f ≤ 1 := hle1 q_f (hq_prime i_fix)
          have hf2 : s₁.factorization q_o ≤ 1 := hle1 q_o (hq_prime i_o)
          rw [hs₁_fac.1]
          exact mul_dvd_mul (Nat.pow_dvd_pow q_f hf1 |> fun h ↦ by simpa only [pow_one] using h)
            (Nat.pow_dvd_pow q_o hf2 |> fun h ↦ by simpa only [pow_one] using h)
        have hs₁_le : s₁ ≤ M * q_o :=
          le_trans (Nat.le_of_dvd (Nat.mul_pos (hq_prime i_fix).pos (hq_prime i_o).pos) hs₁_dvd)
            (Nat.mul_le_mul_right q_o hqf_le_M)
        have heq2 := (alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds K hABC).1
          n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd s₁ s₂ hs_eq hs₂_sub (1 / 26) (by norm_num)
        change (s₂ : ℝ) ^ (1 + (1 : ℝ) / 26) * (q₀ : ℝ) ^ (4 * e₀ + 2) <
          K (1 / 26) ^ 2 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 26) *
            (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + (1 : ℝ) / 26)) at heq2
        rw [he3] at heq2
        have hs₂_ge1 : (1 : ℝ) ≤ (s₂ : ℝ) ^ (1 + (1 : ℝ) / 26) :=
          Real.one_le_rpow (by exact_mod_cast hs₂_pos) (by norm_num)
        have hgs1_le : g ^ 3 * s₁ ≤ M ^ 5 * q₀ := by
          calc g ^ 3 * s₁ ≤ M ^ 3 * (M * q_o) := Nat.mul_le_mul (Nat.pow_le_pow_left hg_le_M 3) hs₁_le
            _ ≤ M ^ 3 * (M * (M * q₀)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqo_small.le)
            _ = M ^ 5 * q₀ := by ring
        have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (hq_prime i₀).pos
        have hlt_q0 : (q₀ : ℝ) ^ 14 <
            K (1 / 26) ^ 2 * ((M : ℝ) ^ 5 * (q₀ : ℝ)) ^ (1 + (1 : ℝ) / 26) *
              (q₀ : ℝ) ^ ((12 : ℝ) * (1 + (1 : ℝ) / 26)) := by
          have h1 : (q₀ : ℝ) ^ 14 ≤ (s₂ : ℝ) ^ (1 + (1 : ℝ) / 26) * (q₀ : ℝ) ^ (4 * 3 + 2) := by
            have := mul_le_mul_of_nonneg_right hs₂_ge1 (pow_nonneg hq0_rpos.le 14)
            simpa only [one_mul, show 4 * 3 + 2 = 14 by decide] using this
          have h2 : ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 26) ≤
              ((M : ℝ) ^ 5 * (q₀ : ℝ)) ^ (1 + (1 : ℝ) / 26) := by
            refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
            exact_mod_cast hgs1_le
          calc (q₀ : ℝ) ^ 14 ≤ (s₂ : ℝ) ^ (1 + (1 : ℝ) / 26) * (q₀ : ℝ) ^ (4 * 3 + 2) := h1
            _ < K (1 / 26) ^ 2 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 26) *
                  (q₀ : ℝ) ^ (((2 * 3 + 6 : ℕ) : ℝ) * (1 + (1 : ℝ) / 26)) := heq2
            _ ≤ K (1 / 26) ^ 2 * ((M : ℝ) ^ 5 * (q₀ : ℝ)) ^ (1 + (1 : ℝ) / 26) *
                  (q₀ : ℝ) ^ ((12 : ℝ) * (1 + (1 : ℝ) / 26)) := by
                  have h12 : ((2 * 3 + 6 : ℕ) : ℝ) = 12 := by norm_num
                  rw [h12]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h2 (by positivity))
                    (Real.rpow_nonneg hq0_rpos.le _)
        -- Raise to 26th power: `q₀ ^ 364 < K(1/26)^52 * M^135 * q₀ ^ 351 ⟹ q₀ ^ 13 < K(1/26)^52 * M^135`.
        have hpow26 := pow_lt_pow_left₀ hlt_q0 (by positivity) (by decide : 26 ≠ 0)
        have hq0_13 : (q₀ : ℝ) ^ 13 < K (1 / 26) ^ 52 * (M : ℝ) ^ 135 := by
          have hrhs : (K (1 / 26) ^ 2 * ((M : ℝ) ^ 5 * (q₀ : ℝ)) ^ (1 + (1 : ℝ) / 26) *
              (q₀ : ℝ) ^ ((12 : ℝ) * (1 + (1 : ℝ) / 26))) ^ 26 =
              (K (1 / 26) ^ 52 * (M : ℝ) ^ 135) * (q₀ : ℝ) ^ 351 := by
            rw [mul_pow, mul_pow,
              ← Real.rpow_natCast (((M : ℝ) ^ 5 * (q₀ : ℝ)) ^ _),
              ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast ((q₀ : ℝ) ^ _),
              ← Real.rpow_mul hq0_rpos.le,
              show (1 + (1 : ℝ) / 26) * (26 : ℕ) = (27 : ℕ) by norm_num,
              show (12 : ℝ) * (1 + (1 : ℝ) / 26) * (26 : ℕ) = (324 : ℕ) by norm_num,
              Real.rpow_natCast, Real.rpow_natCast]
            ring
          rw [hrhs] at hpow26
          have hlhs : ((q₀ : ℝ) ^ 14) ^ 26 = (q₀ : ℝ) ^ 13 * (q₀ : ℝ) ^ 351 := by ring
          rw [hlhs] at hpow26
          exact lt_of_mul_lt_mul_right hpow26 (pow_nonneg hq0_rpos.le 351)
        have hq0_lt : (q₀ : ℝ) < K (1 / 26) ^ 52 * (M : ℝ) ^ 135 :=
          lt_of_le_of_lt (le_self_pow₀ (by exact_mod_cast (hq_prime i₀).one_le) (by decide)) hq0_13
        have hrad_r : (radical P.index : ℝ) < (M : ℝ) ^ 2 * (K (1 / 26) ^ 52 * (M : ℝ) ^ 135) ^ 2 := by
          have hrad_nat : radical P.index < M ^ 2 * q₀ ^ 2 := by
            rw [hrad_eq]
            calc q₀ * q_f * q_o < q₀ * M * (M * q₀) :=
                  Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left q₀ hqf_le_M) hqo_small
                    (Nat.mul_pos (hq_prime i₀).pos hM_pos)
              _ = M ^ 2 * q₀ ^ 2 := by ring
          calc (radical P.index : ℝ) < (M : ℝ) ^ 2 * (q₀ : ℝ) ^ 2 := by exact_mod_cast hrad_nat
            _ < (M : ℝ) ^ 2 * (K (1 / 26) ^ 52 * (M : ℝ) ^ 135) ^ 2 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq0_lt hq0_rpos.le (by decide)) (by positivity)
        exact lt_of_lt_of_le hrad_r hB_e3g0
      · -- `M * q₀ ≤ q_o`: so `q_o = max(d.pf)`!
        have h0o : q₀ < q_o := by
          have h1 : q₀ ≤ M * q₀ := Nat.le_mul_of_pos_left q₀ hM_pos
          have h2 : M * q₀ ≤ q_o := by omega
          have hne := hne_0o
          omega
        have hfo : q_f < q_o := by
          have h1 : q_f ≤ M := hqf_le_M
          have h2 : M < M * q₀ := lt_mul_of_one_lt_right hM_pos (hq_prime i₀).one_lt
          omega
        by_cases heo2 : 2 ≤ e_o
        · exact hT12_1 h0o hfo heo2
        · have heo1 : e_o = 1 := by omega
          set c : ℕ := q_f ^ (σ 1 (q_o ^ (2 * e_o))).factorization q_f
          set b₀ : ℕ := (σ 1 (q_o ^ (2 * e_o))).factorization q₀
          have hc_le_M : c ≤ M :=
            le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hσqo_fac.2.1) hqf_2ef_le_M
          have heq_phi3 : q_o ^ 2 + q_o + 1 = c * q₀ ^ b₀ := by
            have h1 : σ 1 (q_o ^ 2) = q_o ^ 2 + q_o + 1 := by
              rw [sigma_one_prime_pow (hq_prime i_o)]
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
            conv_lhs => rw [← h1, show (2 : ℕ) = 2 * e_o by omega]
            exact hσqo_fac.1
          by_cases hb3 : 3 ≤ b₀
          · exact hphi3_ge3 h0o hfo heo1 hb3
          · exfalso
            have hb2 : b₀ ≤ 2 := by omega
            have h1 : q_o ^ 2 < c * q₀ ^ b₀ := by omega
            have h2 : c * q₀ ^ b₀ ≤ M * q₀ ^ 2 :=
              Nat.mul_le_mul hc_le_M (Nat.pow_le_pow_right (hq_prime i₀).pos hb2)
            have h3 : M * q₀ ^ 2 ≤ (M * q₀) ^ 2 := by
              have hMle : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
              calc M * q₀ ^ 2 ≤ M ^ 2 * q₀ ^ 2 := Nat.mul_le_mul_right _ hMle
                _ = (M * q₀) ^ 2 := by ring
            have h4 : (M * q₀) ^ 2 ≤ q_o ^ 2 := Nat.pow_le_pow_left (by omega) 2
            omega
    · -- Subcase `1 ≤ go`: `q_o ∣ g ∣ σ 1 (q₀ ^ 6)` ⇒ modular cyclotomic elimination (`ℓ = 7`).
      have hqo_dvd_g : q_o ∣ g := by
        rw [hg_fac.1]
        exact dvd_mul_of_dvd_right (dvd_pow_self q_o hgo0) _
      have hqo_dvd_σ0 : q_o ∣ σ 1 (q₀ ^ 6) := by
        have h : q_o ∣ σ 1 (q₀ ^ (2 * e₀)) := dvd_trans hqo_dvd_g hg_dvd_σ0
        rwa [he3] at h
      set c : ℕ := q_f ^ (σ 1 (q_o ^ (2 * e_o))).factorization q_f
      set b₀ : ℕ := (σ 1 (q_o ^ (2 * e_o))).factorization q₀
      have hc_pos : 1 ≤ c := Nat.one_le_pow _ _ (hq_prime i_fix).pos
      have hc_le_M : c ≤ M :=
        le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hσqo_fac.2.1) hqf_2ef_le_M
      have hmod := mod_cyclotomic_elim_pvd (ℓ := 7) (hq_prime i₀) (hq_prime i_o)
        (by decide : Nat.Prime 7) ⟨3, rfl⟩ hc_pos (he_ge1 i_o) hqo_dvd_σ0 hσqo_fac.1
      have hR'_eq : radical P.index / q₀ = q_f * q_o := by
        rw [hrad_eq, mul_assoc, Nat.mul_div_cancel_left _ (hq_prime i₀).pos]
      -- Helper: from `R' ≤ R_bound` (`1 ≤ R_bound`) and `e₀ = 3`, `elim_g` at `ε = 1 / 24` gives
      -- `(q₀ : ℝ) ^ 4 < K (1 / 24) ^ 72 * (R_bound : ℝ) ^ 75`.
      have helim_e3 : ∀ {R_b : ℕ}, 0 < R_b → q_f * q_o ≤ R_b →
          (q₀ : ℝ) ^ 4 < K (1 / 24) ^ 72 * (R_b : ℝ) ^ 75 := by
        intro R_b hRb hle_Rb
        have he := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ (hq_m i₀)
          hp_dvd (1 / 24) (by norm_num)
        change (q₀ : ℝ) ^ (4 * e₀ + 2) <
          K (1 / 24) ^ 3 * ((radical P.index / q₀ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 24)) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ((1 : ℝ) / 24)) at he
        rw [he3, hR'_eq] at he
        have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (hq_prime i₀).pos
        have hRb_r : ((q_f * q_o : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 24)) ≤
            (R_b : ℝ) ^ (3 + 3 * ((1 : ℝ) / 24)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle_Rb) (by norm_num)
        have hlt : (q₀ : ℝ) ^ 14 < K (1 / 24) ^ 3 * (R_b : ℝ) ^ (3 + 3 * ((1 : ℝ) / 24)) *
            (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * ((1 : ℝ) / 24)) := by
          have h13 : ((2 * 3 + 7 : ℕ) : ℝ) = 13 := by norm_num
          have h20 : ((4 * 3 + 8 : ℕ) : ℝ) = 20 := by norm_num
          rw [h13, h20] at he
          exact lt_of_lt_of_le (by simpa only [show 4 * 3 + 2 = 14 by decide] using he)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRb_r (by positivity))
              (Real.rpow_nonneg hq0_rpos.le _))
        have hpow24 := pow_lt_pow_left₀ hlt (by positivity) (by decide : 24 ≠ 0)
        have hrhs : (K (1 / 24) ^ 3 * (R_b : ℝ) ^ (3 + 3 * ((1 : ℝ) / 24)) *
            (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * ((1 : ℝ) / 24))) ^ 24 =
            (K (1 / 24) ^ 72 * (R_b : ℝ) ^ 75) * (q₀ : ℝ) ^ 332 := by
          rw [mul_pow, mul_pow,
            ← Real.rpow_natCast ((R_b : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_natCast ((q₀ : ℝ) ^ _), ← Real.rpow_mul hq0_rpos.le,
            show (3 + 3 * ((1 : ℝ) / 24)) * (24 : ℕ) = (75 : ℕ) by norm_num,
            show ((13 : ℝ) + (20 : ℝ) * ((1 : ℝ) / 24)) * (24 : ℕ) = (332 : ℕ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast]
          ring
        rw [hrhs] at hpow24
        have hlhs : ((q₀ : ℝ) ^ 14) ^ 24 = (q₀ : ℝ) ^ 4 * (q₀ : ℝ) ^ 332 := by ring
        rw [hlhs] at hpow24
        exact lt_of_mul_lt_mul_right hpow24 (pow_nonneg hq0_rpos.le 332)
      rcases hmod with ⟨_, hqo_le_c7⟩ | ⟨hc1, hb3⟩ | ⟨_, hqo7⟩
      · have hR'_le : q_f * q_o ≤ M ^ 8 := by
          calc q_f * q_o ≤ M * c ^ 7 := Nat.mul_le_mul hqf_le_M hqo_le_c7
            _ ≤ M * M ^ 7 := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hc_le_M 7)
            _ = M ^ 8 := by ring
        have hq0_4 := helim_e3 (pow_pos hM_pos 8) hR'_le
        have hq0_lt : (q₀ : ℝ) < K (1 / 24) ^ 72 * ((M : ℝ) ^ 8) ^ 75 := by
          have h1 := lt_of_le_of_lt (le_self_pow₀ (by exact_mod_cast (hq_prime i₀).one_le) (by decide)) hq0_4
          simpa only [Nat.cast_pow] using h1
        have hrad_r : (radical P.index : ℝ) < (M : ℝ) ^ 8 * (K (1 / 24) ^ 72 * ((M : ℝ) ^ 8) ^ 75) := by
          have h1 : radical P.index ≤ M ^ 8 * q₀ := by
            rw [hrad_eq]
            calc q₀ * q_f * q_o = (q_f * q_o) * q₀ := by ring
              _ ≤ M ^ 8 * q₀ := Nat.mul_le_mul_right q₀ hR'_le
          calc (radical P.index : ℝ) ≤ (M : ℝ) ^ 8 * (q₀ : ℝ) := by exact_mod_cast h1
            _ < (M : ℝ) ^ 8 * (K (1 / 24) ^ 72 * ((M : ℝ) ^ 8) ^ 75) :=
                  mul_lt_mul_of_pos_left hq0_lt (by positivity)
        exact lt_of_lt_of_le hrad_r hB_e3c2
      · -- `c = 1 ∧ 3 ≤ b₀`: Nagell–Ljunggren Part 3!
        have hσ_eq : σ 1 (q_o ^ (2 * e_o)) = q₀ ^ b₀ := by
          have h := hσqo_fac.1
          change σ 1 (q_o ^ (2 * e_o)) = c * q₀ ^ b₀ at h
          rw [hc1, one_mul] at h
          exact h
        have hnl := ((alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds K hABC).2.2
          q_o q₀ e_o b₀ (hq_prime i_o) (hq_odd i_o) (hq_prime i₀) (he_ge1 i_o) hb3 hσ_eq).2.2
        have hrad_r : (radical P.index : ℝ) < (M : ℝ) * K (1 / 24) ^ 9 := by
          have h1 : radical P.index ≤ M * (q_o * q₀) := by
            rw [hrad_eq]
            calc q₀ * q_f * q_o = q_f * (q_o * q₀) := by ring
              _ ≤ M * (q_o * q₀) := Nat.mul_le_mul_right _ hqf_le_M
          calc (radical P.index : ℝ) ≤ (M : ℝ) * ((q_o * q₀ : ℕ) : ℝ) := by exact_mod_cast h1
            _ < (M : ℝ) * K (1 / 24) ^ 9 := mul_lt_mul_of_pos_left hnl (by positivity)
        exact lt_of_lt_of_le hrad_r hB_e3nl
      · -- `q_o = 7`: `R' ≤ 7 * M`.
        have hR'_le : q_f * q_o ≤ 7 * M := by
          dsimp only [q_o]; rw [hqo7, mul_comm]; exact Nat.mul_le_mul_left 7 hqf_le_M
        have hq0_4 := helim_e3 (Nat.mul_pos (by decide) hM_pos) hR'_le
        have hq0_lt : (q₀ : ℝ) < K (1 / 24) ^ 72 * (7 * (M : ℝ)) ^ 75 := by
          have h1 := lt_of_le_of_lt (le_self_pow₀ (by exact_mod_cast (hq_prime i₀).one_le) (by decide)) hq0_4
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
        have hrad_r : (radical P.index : ℝ) < (7 * (M : ℝ)) * (K (1 / 24) ^ 72 * (7 * (M : ℝ)) ^ 75) := by
          have h1 : radical P.index ≤ (7 * M) * q₀ := by
            rw [hrad_eq]
            calc q₀ * q_f * q_o = (q_f * q_o) * q₀ := by ring
              _ ≤ (7 * M) * q₀ := Nat.mul_le_mul_right q₀ hR'_le
          calc (radical P.index : ℝ) ≤ (7 * (M : ℝ)) * (q₀ : ℝ) := by exact_mod_cast h1
            _ < (7 * (M : ℝ)) * (K (1 / 24) ^ 72 * (7 * (M : ℝ)) ^ 75) :=
                  mul_lt_mul_of_pos_left hq0_lt (by positivity)
        exact lt_of_lt_of_le hrad_r hB_e37
  · -- Case `e₀ = 4`: `alpha_one_omega_three_e0_four_all_q0_complete_abc`.
    exact lt_of_lt_of_le
      (alpha_one_omega_three_e0_four_all_q0_complete_abc K hABC hodd hperf P hα1 hω3
        (hq_m i₀) hp_dvd he4) hB_e4
  · -- Case `5 ≤ e₀`: compare `q₀`, `q_f`, `q_o`.
    by_cases hqf_max : q₀ ≤ q_f ∧ q_o ≤ q_f
    · have hlt0 : q₀ < q_f := lt_of_le_of_ne hqf_max.1 hne_0f
      have hlto : q_o < q_f := lt_of_le_of_ne hqf_max.2 hne_fo.symm
      have hrad_lt : radical P.index < M ^ 3 := by
        rw [hrad_eq]
        have h1 : q₀ * q_f * q_o < q_f * q_f * q_f := by
          calc q₀ * q_f * q_o < q_f * q_f * q_o :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hlt0 (hq_prime i_fix).pos) (hq_prime i_o).pos
            _ < q_f * q_f * q_f := Nat.mul_lt_mul_of_pos_left hlto (Nat.mul_pos (hq_prime i_fix).pos (hq_prime i_fix).pos)
        exact lt_of_lt_of_le h1 (by rw [show q_f * q_f * q_f = q_f ^ 3 by ring]; exact Nat.pow_le_pow_left hqf_le_M 3)
      have hrad_r' : (radical P.index : ℝ) < (M : ℝ) ^ 3 := by exact_mod_cast hrad_lt
      exact lt_of_lt_of_le hrad_r' hB_M3
    · by_cases hq0_max : q_f < q₀ ∧ q_o < q₀
      · -- `q₀ = max(d.pf)`: `alpha_one_omega_three_e0_ge_five_any_g_abc`!
        rcases lt_or_gt_of_ne hne_fo with hfo | hof
        · have hpf_ord : P.index.primeFactors = {q_f, q_o, q₀} :=
            hpf_set.trans (finset_triple_rot_pvd q₀ q_f q_o)
          have hres := (alpha_one_omega_three_e0_ge_five_any_g_abc K hABC n hodd hperf P hα1
            q_f q_o q₀ hfo hq0_max.2 hpf_ord (hq_m i₀) hp_dvd he5).2
          exact lt_of_lt_of_le hres hB_e5
        · have hpf_ord : P.index.primeFactors = {q_o, q_f, q₀} :=
            (hpf_set.trans (finset_triple_rot_pvd q₀ q_f q_o)).trans (finset_triple_swap12_pvd q_f q_o q₀)
          have hres := (alpha_one_omega_three_e0_ge_five_any_g_abc K hABC n hodd hperf P hα1
            q_o q_f q₀ hof hq0_max.1 hpf_ord (hq_m i₀) hp_dvd he5).2
          exact lt_of_lt_of_le hres hB_e5
      · -- `q_o = max(d.pf)`: `q₀ < q_o` and `q_f < q_o`.
        have h0o : q₀ < q_o := by
          rcases lt_or_gt_of_ne hne_0o with h | h
          · exact h
          · exfalso
            rcases lt_or_gt_of_ne hne_0f with h0f | hf0
            · exact hqf_max ⟨h0f.le, le_trans h.le h0f.le⟩
            · exact hq0_max ⟨hf0, h⟩
        have hfo : q_f < q_o := by
          rcases lt_or_gt_of_ne hne_fo with h | h
          · exact h
          · exfalso
            exact hqf_max ⟨le_trans h0o.le h.le, h.le⟩
        by_cases heo2 : 2 ≤ e_o
        · exact hT12_1 h0o hfo heo2
        · have heo1 : e_o = 1 := by omega
          set c : ℕ := q_f ^ (σ 1 (q_o ^ (2 * e_o))).factorization q_f
          set b₀ : ℕ := (σ 1 (q_o ^ (2 * e_o))).factorization q₀
          have hc_le_M : c ≤ M :=
            le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hσqo_fac.2.1) hqf_2ef_le_M
          have heq_phi3 : q_o ^ 2 + q_o + 1 = c * q₀ ^ b₀ := by
            have h1 : σ 1 (q_o ^ 2) = q_o ^ 2 + q_o + 1 := by
              rw [sigma_one_prime_pow (hq_prime i_o)]
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
            conv_lhs => rw [← h1, show (2 : ℕ) = 2 * e_o by omega]
            exact hσqo_fac.1
          by_cases hb3 : 3 ≤ b₀
          · exact hphi3_ge3 h0o hfo heo1 hb3
          · by_cases hb1 : b₀ ≤ 1
            · -- `b₀ ≤ 1` ⇒ `q_o < M` ⇒ `radical P.index < M ^ 3`.
              have hqo_lt_M : q_o < M := by
                have h1 : q_o ^ 2 < c * q₀ ^ b₀ := by clear * - heq_phi3; omega
                have h2 : c * q₀ ^ b₀ ≤ M * q_o := by
                  have hqb : q₀ ^ b₀ ≤ q_o := by
                    rcases (show b₀ = 0 ∨ b₀ = 1 by clear * - hb1; omega) with hb0 | hb0
                    · rw [hb0, pow_zero]; exact (hq_prime i_o).one_le
                    · rw [hb0, pow_one]; exact h0o.le
                  exact Nat.mul_le_mul hc_le_M hqb
                have h3 : q_o * q_o < M * q_o := by clear * - h1 h2; nlinarith
                exact Nat.lt_of_mul_lt_mul_right h3
              have hrad_lt : radical P.index < M ^ 3 := by
                rw [hrad_eq]
                have h1 : q₀ * q_f * q_o < q_o * q_o * q_o :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' h0o hfo) (hq_prime i_o).pos
                exact lt_of_lt_of_le h1 (by
                  rw [show q_o * q_o * q_o = q_o ^ 3 by ring]
                  exact Nat.pow_le_pow_left hqo_lt_M.le 3)
              have hrad_r : (radical P.index : ℝ) < (M : ℝ) ^ 3 := by exact_mod_cast hrad_lt
              exact lt_of_lt_of_le hrad_r hB_M3
            · -- `b₀ = 2` and `5 ≤ e₀`: `q_o < M * q₀` ⇒ `R' < M ^ 2 * q₀` ⇒ `elim_g` at `ε = 1 / 24`!
              have hb2 : b₀ = 2 := by clear * - hb3 hb1; omega
              have hqo_lt : q_o < M * q₀ := by
                have h1 : q_o ^ 2 < c * q₀ ^ 2 := by
                  conv_rhs => rw [← hb2]
                  clear * - heq_phi3; omega
                have h2 : c * q₀ ^ 2 ≤ (M * q₀) ^ 2 := by
                  have hM2 : c ≤ M ^ 2 := le_trans hc_le_M (Nat.le_self_pow (by decide) M)
                  calc c * q₀ ^ 2 ≤ M ^ 2 * q₀ ^ 2 := Nat.mul_le_mul_right _ hM2
                    _ = (M * q₀) ^ 2 := by ring
                by_contra hge
                have h3 : (M * q₀) ^ 2 ≤ q_o ^ 2 := Nat.pow_le_pow_left (by clear * - hge; omega) 2
                clear * - h1 h2 h3; omega
              have hR'_eq : radical P.index / q₀ = q_f * q_o := by
                rw [hrad_eq, mul_assoc, Nat.mul_div_cancel_left _ (hq_prime i₀).pos]
              have hR'_le : q_f * q_o ≤ M ^ 2 * q₀ := by
                calc q_f * q_o ≤ M * (M * q₀) := Nat.mul_le_mul hqf_le_M hqo_lt.le
                  _ = M ^ 2 * q₀ := by ring
              have he := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ (hq_m i₀)
                hp_dvd (1 / 24) (by norm_num)
              change (q₀ : ℝ) ^ (4 * e₀ + 2) <
                K (1 / 24) ^ 3 * ((radical P.index / q₀ : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 24)) *
                  (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ((1 : ℝ) / 24)) at he
              rw [hR'_eq] at he
              have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (hq_prime i₀).pos
              have hR'_r : ((q_f * q_o : ℕ) : ℝ) ^ (3 + 3 * ((1 : ℝ) / 24)) ≤
                  ((M : ℝ) ^ 2 * (q₀ : ℝ)) ^ (3 + 3 * ((1 : ℝ) / 24)) := by
                refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
                exact_mod_cast hR'_le
              have hlt : (q₀ : ℝ) ^ (4 * e₀ + 2) <
                  K (1 / 24) ^ 3 * ((M : ℝ) ^ 2 * (q₀ : ℝ)) ^ (3 + 3 * ((1 : ℝ) / 24)) *
                    (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ((1 : ℝ) / 24)) :=
                lt_of_lt_of_le he (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hR'_r (by positivity))
                  (Real.rpow_nonneg hq0_rpos.le _))
              have hpow24 := pow_lt_pow_left₀ hlt (by positivity) (by decide : 24 ≠ 0)
              have hrhs : (K (1 / 24) ^ 3 * ((M : ℝ) ^ 2 * (q₀ : ℝ)) ^ (3 + 3 * ((1 : ℝ) / 24)) *
                  (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ((1 : ℝ) / 24))) ^ 24 =
                  (K (1 / 24) ^ 72 * (M : ℝ) ^ 150) * (q₀ : ℝ) ^ (52 * e₀ + 251) := by
                rw [mul_pow, mul_pow,
                  ← Real.rpow_natCast (((M : ℝ) ^ 2 * (q₀ : ℝ)) ^ _),
                  ← Real.rpow_mul (by positivity),
                  ← Real.rpow_natCast ((q₀ : ℝ) ^ _),
                  ← Real.rpow_mul hq0_rpos.le,
                  show (3 + 3 * ((1 : ℝ) / 24)) * (24 : ℕ) = (75 : ℕ) by norm_num,
                  show (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ((1 : ℝ) / 24)) * (24 : ℕ) =
                    ((52 * e₀ + 176 : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_natCast, Real.rpow_natCast, mul_pow, ← pow_mul, ← pow_mul,
                  show (3 * 24 : ℕ) = 72 by decide, show (2 * 75 : ℕ) = 150 by decide]
                have hexp : 75 + (52 * e₀ + 176) = 52 * e₀ + 251 := by clear * -; omega
                rw [← hexp, pow_add]; ring
              rw [hrhs] at hpow24
              have hlhs : ((q₀ : ℝ) ^ (4 * e₀ + 2)) ^ 24 =
                  (q₀ : ℝ) ^ (44 * e₀ - 203) * (q₀ : ℝ) ^ (52 * e₀ + 251) := by
                have hexp : (4 * e₀ + 2) * 24 = (44 * e₀ - 203) + (52 * e₀ + 251) := by
                  clear * - he5; omega
                rw [← pow_mul, hexp, pow_add]
              rw [hlhs] at hpow24
              have hq0_gap : (q₀ : ℝ) ^ (44 * e₀ - 203) < K (1 / 24) ^ 72 * (M : ℝ) ^ 150 :=
                lt_of_mul_lt_mul_right hpow24 (pow_nonneg hq0_rpos.le _)
              have hq0_lt : (q₀ : ℝ) < K (1 / 24) ^ 72 * (M : ℝ) ^ 150 :=
                lt_of_le_of_lt (le_self_pow₀ (by exact_mod_cast (hq_prime i₀).one_le) (by clear * - he5; omega)) hq0_gap
              have hrad_r : (radical P.index : ℝ) < (M : ℝ) ^ 2 * (K (1 / 24) ^ 72 * (M : ℝ) ^ 150) ^ 2 := by
                have hrad_nat : radical P.index < M ^ 2 * q₀ ^ 2 := by
                  rw [hrad_eq]
                  calc q₀ * q_f * q_o < q₀ * M * (M * q₀) :=
                        Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left q₀ hqf_le_M) hqo_lt
                          (Nat.mul_pos (hq_prime i₀).pos hM_pos)
                    _ = M ^ 2 * q₀ ^ 2 := by ring
                calc (radical P.index : ℝ) < (M : ℝ) ^ 2 * (q₀ : ℝ) ^ 2 := by exact_mod_cast hrad_nat
                  _ < (M : ℝ) ^ 2 * (K (1 / 24) ^ 72 * (M : ℝ) ^ 150) ^ 2 :=
                        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq0_lt hq0_rpos.le (by decide)) (by positivity)
              exact lt_of_lt_of_le hrad_r hB_e5b2

/-- Core `Fin 2` JRB integer-power engine for **Theorem A Part 2 (`e₀ = 2`)**:
from the `Fin 2` witness `(Poly₂, C)` at `η = 1 / 50` evaluated at the mixed `(Eq2, w)` point,
derives the pure integer-power inequality
`(w : ℝ) ^ (196 * e_w + 98) ≤ (2 * C) ^ 100 * g ^ 50 * q₀ ^ 10 * q_f ^ 100 * Q_extra ^ 100 * W_extra ^ 100`. -/
private theorem e0_two_fin2_jrb_master_ineq_pvd
    {C : ℝ} (hC_pos : 0 < C)
    (Poly₂ : MvPolynomial (Fin 2) ℚ)
    (hJ2 : ∀ (A B c : Fin 2 → ℕ),
      (∀ i, 0 < A i) → (∀ i, 0 < B i) → (∀ i, A i + B i = c i) →
      (∀ i, Nat.Coprime (A i) (B i)) →
      MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) Poly₂ ≠ 0 →
      (∏ i : Fin 2, (c i : ℝ)) ^ (1 - (1 : ℝ) / 50) ≤
        C * (radical (∏ i : Fin 2, A i * B i * c i) : ℝ))
    {n q₀ q_f q_o w Q_extra W_extra : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hpf_set : P.index.primeFactors = {q₀, q_f, q_o})
    (hq₀_m : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 2)
    (hw_m : w ∈ P.m.primeFactors) (hw_ne : w ≠ q₀)
    (hQ_pos : 0 < Q_extra) (hW_pos : 0 < W_extra)
    (hQo_dvd : q_o ∣ Q_extra * W_extra * P.v)
    (hw_dvd : (w - 1) * w ∣ Q_extra * W_extra * P.v)
    (hnonvan : let g := eulerGeneratorCofactor P q₀
      let G := Nat.gcd (g * (q₀ - 1) - 1) (q₀ ^ 5)
      MvPolynomial.aeval
        ![(((g * (q₀ - 1) - 1) / G : ℕ) : ℚ) /
            (((2 * g * (q₀ - 1) * P.s * P.v ^ 2) / G : ℕ) : ℚ),
          (1 : ℚ) / (w : ℚ) ^ (2 * P.m.factorization w + 1)] Poly₂ ≠ 0) :
    let g := eulerGeneratorCofactor P q₀
    let e_w := P.m.factorization w
    (w : ℝ) ^ (196 * e_w + 98) ≤
      (2 * C) ^ 100 * (g : ℝ) ^ 50 * (q₀ : ℝ) ^ 10 * (q_f : ℝ) ^ 100 *
        (Q_extra : ℝ) ^ 100 * (W_extra : ℝ) ^ 100 := by
  intro g e_w
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_m
  have he_w_pos : 1 ≤ e_w :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization P.m ▸ hw_m))
  have hA0_raw_pos : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have heq2 : (g * (q₀ - 1) - 1) + q₀ ^ 5 = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.2.2.1
    rw [he0] at h
    exact h
  set G : ℕ := Nat.gcd (g * (q₀ - 1) - 1) (q₀ ^ 5)
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left _ (by omega)
  have hGA : G ∣ g * (q₀ - 1) - 1 := Nat.gcd_dvd_left _ _
  have hGB : G ∣ q₀ ^ 5 := Nat.gcd_dvd_right _ _
  have hGC : G ∣ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    rw [← heq2]; exact dvd_add hGA hGB
  set A₀ : ℕ := (g * (q₀ - 1) - 1) / G
  set B₀ : ℕ := q₀ ^ 5 / G
  set C₀ : ℕ := (2 * g * (q₀ - 1) * P.s * P.v ^ 2) / G
  set C₁ : ℕ := w ^ (2 * e_w + 1)
  have hC₁_ge8 : 8 ≤ C₁ := by
    dsimp only [C₁]
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (2 * e_w + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ w ^ (2 * e_w + 1) := Nat.pow_le_pow_left hw_p.two_le _
  let A : Fin 2 → ℕ := ![A₀, 1]
  let B : Fin 2 → ℕ := ![B₀, C₁ - 1]
  let c : Fin 2 → ℕ := ![C₀, C₁]
  have hA_pos : ∀ i, 0 < A i := fun i ↦ by
    fin_cases i
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hGA) hG_pos
    · exact Nat.one_pos
  have hB_pos : ∀ i, 0 < B i := fun i ↦ by
    fin_cases i
    · exact Nat.div_pos (Nat.le_of_dvd (pow_pos hq₀_p.pos 5) hGB) hG_pos
    · change 0 < C₁ - 1; omega
  have hABc : ∀ i, A i + B i = c i := fun i ↦ by
    fin_cases i
    · change A₀ + B₀ = C₀
      have h1 : G * (A₀ + B₀) = G * C₀ := by
        rw [mul_add, Nat.mul_div_cancel' hGA, Nat.mul_div_cancel' hGB, Nat.mul_div_cancel' hGC, heq2]
      exact Nat.eq_of_mul_eq_mul_left hG_pos h1
    · change 1 + (C₁ - 1) = C₁; omega
  have hcop : ∀ i, Nat.Coprime (A i) (B i) := fun i ↦ by
    fin_cases i
    · exact Nat.coprime_div_gcd_div_gcd hG_pos
    · exact Nat.coprime_one_left _
  have hpt_eq : (fun i : Fin 2 ↦ (A i : ℚ) / (c i : ℚ)) =
      ![((A₀ : ℕ) : ℚ) / ((C₀ : ℕ) : ℚ), (1 : ℚ) / (w : ℚ) ^ (2 * e_w + 1)] := by
    funext i; fin_cases i
    · rfl
    · change ((1 : ℕ) : ℚ) / ((w ^ (2 * e_w + 1) : ℕ) : ℚ) = (1 : ℚ) / (w : ℚ) ^ (2 * e_w + 1)
      push_cast; rfl
  have hne : MvPolynomial.aeval (fun i ↦ (A i : ℚ) / (c i : ℚ)) Poly₂ ≠ 0 := by
    rw [hpt_eq]; exact hnonvan
  have hJ := hJ2 A B c hA_pos hB_pos hABc hcop hne
  -- Bound the joint radical `radical (∏ i : Fin 2, A i * B i * c i)`.
  have hσw_dvd_d : σ 1 (w ^ (2 * e_w)) ∣ P.index := by
    obtain ⟨q₀', hq₀'_m, hp_dvd', hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    have heq0 : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
    rw [← heq0] at hrest
    exact hrest.2.2.2.1 w hw_m hw_ne
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hqf_pos : 0 < q_f := by
    have hmem : q_f ∈ P.index.primeFactors := by rw [hpf_set]; simp
    exact (Nat.prime_of_mem_primeFactors hmem).pos
  let M_rad : ℕ := 2 * A₀ * (q₀ - 1) * q₀ * q_f * Q_extra * W_extra * P.v
  have hM_rad_pos : 0 < M_rad :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (by decide) (hA_pos 0)) (by have := hq₀_p.two_le; omega)) hq₀_p.pos)
      hqf_pos) hQ_pos) hW_pos) P.hv_pos
  have hrad_le_M : radical (∏ i : Fin 2, A i * B i * c i) ≤ M_rad := by
    refine radical_le_of_prime_dvd_pvd hM_rad_pos fun p hp hpd ↦ ?_
    have hp_d : p ∣ P.index → p ∣ M_rad := fun h ↦ by
      have hmem : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, hd_pos.ne'⟩
      rw [hpf_set] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right dvd_rfl _) _) _) _
      · have hre : M_rad = (2 * A₀ * (q₀ - 1) * q₀ * q_f) * (Q_extra * W_extra * P.v) := by
          dsimp only [M_rad]; ring
        rw [hre]; exact dvd_mul_of_dvd_right hQo_dvd _
    rw [Fin.prod_univ_two] at hpd
    rcases hp.dvd_mul.mp hpd with h0 | h1
    · change p ∣ A₀ * B₀ * C₀ at h0
      rcases hp.dvd_mul.mp h0 with hAB | hC0
      · rcases hp.dvd_mul.mp hAB with hA0 | hB0
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right hA0 2) _) _) _) _) _) _
        · have hpq0 : p ∣ q₀ := hp.dvd_of_dvd_pow (dvd_trans hB0 (Nat.div_dvd_of_dvd hGB))
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpq0 _) _) _) _) _
      · have hpC : p ∣ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := dvd_trans hC0 (Nat.div_dvd_of_dvd hGC)
        rcases hp.dvd_mul.mp hpC with h1 | hv2
        · rcases hp.dvd_mul.mp h1 with h2 | hs
          · rcases hp.dvd_mul.mp h2 with h3 | hqm1
            · rcases hp.dvd_mul.mp h3 with hp2 | hpg
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                    (dvd_mul_of_dvd_left hp2 _) _) _) _) _) _) _
              · exact hp_d (dvd_trans hpg hstruct.2.2.2.2.2.1)
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqm1 _) _) _) _) _) _
          · exact hp_d (dvd_trans hs (dvd_mul_right P.s (P.u ^ 2)))
        · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hv2) _
    · change p ∣ 1 * (C₁ - 1) * C₁ at h1
      rw [one_mul] at h1
      have hre : M_rad = (2 * A₀ * (q₀ - 1) * q₀ * q_f) * (Q_extra * W_extra * P.v) := by
        dsimp only [M_rad]; ring
      rcases hp.dvd_mul.mp h1 with hB1 | hC1
      · have hB1_eq : C₁ - 1 = (w - 1) * σ 1 (w ^ (2 * e_w)) := by
          have hg := one_add_pred_mul_sigma_one_prime_pow hw_p (2 * e_w)
          dsimp only [C₁]; omega
        rw [hB1_eq] at hB1
        rcases hp.dvd_mul.mp hB1 with hwm1 | hσw
        · rw [hre]
          exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_of_dvd_left hwm1 w) hw_dvd) _
        · exact hp_d (dvd_trans hσw hσw_dvd_d)
      · have hpw : p ∣ w := hp.dvd_of_dvd_pow hC1
        rw [hre]
        exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_of_dvd_right hpw (w - 1)) hw_dvd) _
  -- Raise `hJ` to the 100th power (pure integer powers!) and multiply by `G ^ 98`.
  have hprod_c : (∏ i : Fin 2, (c i : ℝ)) = (C₀ : ℝ) * (C₁ : ℝ) := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod_c] at hJ
  have hpow100 := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hJ 100
  have hlhs_100 : (((C₀ : ℝ) * (C₁ : ℝ)) ^ (1 - (1 : ℝ) / 50)) ^ 100 =
      (C₀ : ℝ) ^ 98 * (C₁ : ℝ) ^ 98 := by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
      show (1 - (1 : ℝ) / 50) * (100 : ℕ) = (98 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  rw [hlhs_100] at hpow100
  have hGC0_eq : G * C₀ = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := Nat.mul_div_cancel' hGC
  have hGC0_ge1 : g * (q₀ - 1) * P.v ^ 2 ≤ G * C₀ := by
    rw [hGC0_eq]
    have h2s : 1 ≤ 2 * P.s := by have := P.hs_pos; omega
    calc g * (q₀ - 1) * P.v ^ 2 = 1 * (g * (q₀ - 1) * P.v ^ 2) := (one_mul _).symm
      _ ≤ (2 * P.s) * (g * (q₀ - 1) * P.v ^ 2) := Nat.mul_le_mul_right _ h2s
      _ = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by ring
  have hGC0_ge2 : q₀ ^ 5 ≤ G * C₀ := by
    rw [hGC0_eq, ← heq2]; exact Nat.le_add_left _ _
  have hGA0_le : G * A₀ ≤ g * q₀ := by
    rw [Nat.mul_div_cancel' hGA]
    exact le_trans (Nat.sub_le _ 1) (Nat.mul_le_mul_left g (Nat.sub_le q₀ 1))
  have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG_pos
  have hG98_le : (G : ℝ) ^ 98 ≤ (G : ℝ) ^ 100 :=
    pow_le_pow_right₀ hG_ge1 (by decide)
  have hM_rad_G : (G : ℝ) * (M_rad : ℝ) ≤
      2 * (g : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * (q₀ : ℝ) ^ 2 * (q_f : ℝ) *
        (Q_extra : ℝ) * (W_extra : ℝ) * (P.v : ℝ) := by
    have hnat : G * M_rad ≤ 2 * g * (q₀ - 1) * q₀ ^ 2 * q_f * Q_extra * W_extra * P.v := by
      dsimp only [M_rad]
      calc G * (2 * A₀ * (q₀ - 1) * q₀ * q_f * Q_extra * W_extra * P.v)
          = (G * A₀) * (2 * (q₀ - 1) * q₀ * q_f * Q_extra * W_extra * P.v) := by ring
        _ ≤ (g * q₀) * (2 * (q₀ - 1) * q₀ * q_f * Q_extra * W_extra * P.v) :=
            Nat.mul_le_mul_right _ hGA0_le
        _ = 2 * g * (q₀ - 1) * q₀ ^ 2 * q_f * Q_extra * W_extra * P.v := by ring
    exact_mod_cast hnat
  have hqm1_le : ((q₀ - 1 : ℕ) : ℝ) ≤ (q₀ : ℝ) := Nat.cast_le.mpr (Nat.sub_le q₀ 1)
  have hqm1_pos : (0 : ℝ) < ((q₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hq₀_p.two_le; omega)
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hg_rpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  have hv_rpos : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
  have hcomb :
      ((g : ℝ) ^ 50 * ((q₀ - 1 : ℕ) : ℝ) ^ 50 * (q₀ : ℝ) ^ 240 * (P.v : ℝ) ^ 100) *
        (w : ℝ) ^ (196 * e_w + 98) ≤
      ((g : ℝ) ^ 50 * ((q₀ - 1 : ℕ) : ℝ) ^ 50 * (q₀ : ℝ) ^ 240 * (P.v : ℝ) ^ 100) *
        ((2 * C) ^ 100 * (g : ℝ) ^ 50 * (q₀ : ℝ) ^ 10 * (q_f : ℝ) ^ 100 *
          (Q_extra : ℝ) ^ 100 * (W_extra : ℝ) ^ 100) := by
    have hLHS_le : ((g : ℝ) ^ 50 * ((q₀ - 1 : ℕ) : ℝ) ^ 50 * (q₀ : ℝ) ^ 240 * (P.v : ℝ) ^ 100) *
        (w : ℝ) ^ (196 * e_w + 98) ≤ (G : ℝ) ^ 98 * ((C₀ : ℝ) ^ 98 * (C₁ : ℝ) ^ 98) := by
      have h1 : ((g : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * (P.v : ℝ) ^ 2) ^ 50 ≤ ((G : ℝ) * (C₀ : ℝ)) ^ 50 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hGC0_ge1) 50
      have h2 : ((q₀ : ℝ) ^ 5) ^ 48 ≤ ((G : ℝ) * (C₀ : ℝ)) ^ 48 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hGC0_ge2) 48
      have hC1_eq : (C₁ : ℝ) ^ 98 = (w : ℝ) ^ (196 * e_w + 98) := by
        dsimp only [C₁]; rw [Nat.cast_pow, ← pow_mul]; congr 1; ring
      rw [hC1_eq]
      calc ((g : ℝ) ^ 50 * ((q₀ - 1 : ℕ) : ℝ) ^ 50 * (q₀ : ℝ) ^ 240 * (P.v : ℝ) ^ 100) *
            (w : ℝ) ^ (196 * e_w + 98)
          = (((g : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * (P.v : ℝ) ^ 2) ^ 50 * ((q₀ : ℝ) ^ 5) ^ 48) *
              (w : ℝ) ^ (196 * e_w + 98) := by ring
        _ ≤ (((G : ℝ) * (C₀ : ℝ)) ^ 50 * ((G : ℝ) * (C₀ : ℝ)) ^ 48) * (w : ℝ) ^ (196 * e_w + 98) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
        _ = (G : ℝ) ^ 98 * ((C₀ : ℝ) ^ 98 * (w : ℝ) ^ (196 * e_w + 98)) := by ring
    have hRHS_le : (G : ℝ) ^ 98 * (C * (radical (∏ i : Fin 2, A i * B i * c i) : ℝ)) ^ 100 ≤
        ((g : ℝ) ^ 50 * ((q₀ - 1 : ℕ) : ℝ) ^ 50 * (q₀ : ℝ) ^ 240 * (P.v : ℝ) ^ 100) *
          ((2 * C) ^ 100 * (g : ℝ) ^ 50 * (q₀ : ℝ) ^ 10 * (q_f : ℝ) ^ 100 *
            (Q_extra : ℝ) ^ 100 * (W_extra : ℝ) ^ 100) := by
      have hrad_r : (radical (∏ i : Fin 2, A i * B i * c i) : ℝ) ≤ (M_rad : ℝ) :=
        Nat.cast_le.mpr hrad_le_M
      have hqm1_50 : ((q₀ - 1 : ℕ) : ℝ) ^ 50 ≤ (q₀ : ℝ) ^ 50 :=
        pow_le_pow_left₀ hqm1_pos.le hqm1_le 50
      calc (G : ℝ) ^ 98 * (C * (radical (∏ i : Fin 2, A i * B i * c i) : ℝ)) ^ 100
          ≤ (G : ℝ) ^ 100 * (C * (M_rad : ℝ)) ^ 100 :=
            mul_le_mul hG98_le
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hrad_r hC_pos.le) 100)
              (by positivity) (by positivity)
        _ = C ^ 100 * ((G : ℝ) * (M_rad : ℝ)) ^ 100 := by ring
        _ ≤ C ^ 100 * (2 * (g : ℝ) * ((q₀ - 1 : ℕ) : ℝ) * (q₀ : ℝ) ^ 2 * (q_f : ℝ) *
              (Q_extra : ℝ) * (W_extra : ℝ) * (P.v : ℝ)) ^ 100 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM_rad_G 100) (by positivity)
        _ = ((2 * C) ^ 100 * (g : ℝ) ^ 100 * ((q₀ - 1 : ℕ) : ℝ) ^ 50 * (q₀ : ℝ) ^ 200 *
              (q_f : ℝ) ^ 100 * (Q_extra : ℝ) ^ 100 * (W_extra : ℝ) ^ 100 * (P.v : ℝ) ^ 100) *
              ((q₀ - 1 : ℕ) : ℝ) ^ 50 := by ring
        _ ≤ ((2 * C) ^ 100 * (g : ℝ) ^ 100 * ((q₀ - 1 : ℕ) : ℝ) ^ 50 * (q₀ : ℝ) ^ 200 *
              (q_f : ℝ) ^ 100 * (Q_extra : ℝ) ^ 100 * (W_extra : ℝ) ^ 100 * (P.v : ℝ) ^ 100) *
              (q₀ : ℝ) ^ 50 :=
            mul_le_mul_of_nonneg_left hqm1_50 (by positivity)
        _ = ((g : ℝ) ^ 50 * ((q₀ - 1 : ℕ) : ℝ) ^ 50 * (q₀ : ℝ) ^ 240 * (P.v : ℝ) ^ 100) *
              ((2 * C) ^ 100 * (g : ℝ) ^ 50 * (q₀ : ℝ) ^ 10 * (q_f : ℝ) ^ 100 *
                (Q_extra : ℝ) ^ 100 * (W_extra : ℝ) ^ 100) := by ring
    exact hLHS_le.trans ((mul_le_mul_of_nonneg_left hpow100 (by positivity)).trans hRHS_le)
  exact le_of_mul_le_mul_left hcomb (by positivity)

/-- **[Theorem A Part 1 — Coordinate-Fixing Elimination (`e₀ ≠ 2 ∨ i_fix = i₀`, `0 Poly`)]**:
Under `EffectiveABCConjectureStmt K` alone (ZERO `Poly`), fixing ANY coordinate
`q i_fix ^ (2 * e_f + 1) ≤ M₀` with `e₀ ≠ 2 ∨ i_fix = i₀` explicitly bounds `n < B₁`. -/
theorem lock_c_omega_three_coord_fixed_elim_part1
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (M₀ : ℕ) :
    ∃ B₁ : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q : Fin 3 → ℕ),
        Function.Injective q →
        (∀ i, q i ∈ P.index.primeFactors) →
        P.index.primeFactors = {q 0, q 1, q 2} →
        ∀ (i₀ i_fix : Fin 3),
          P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))) →
          q i_fix ^ (2 * P.m.factorization (q i_fix) + 1) ≤ M₀ →
          (P.m.factorization (q i₀) ≠ 2 ∨ i_fix = i₀) →
          n < B₁ := by
  obtain ⟨R_A, hR_A⟩ := lock_c_omega_three_coord_fixed_rad_part1_pvd K hABC M₀
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_A
  refine ⟨max B_rad (2 ^ (4 ^ (1 + 3 + Nat.log 9 (M₀ + 1)))),
    fun n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i_fix hp_dvd hfix_le hcond ↦ ?_⟩
  by_cases hsame : i_fix = i₀
  · -- `i_fix = i₀`: `P.p < q₀ ^ (2 e₀ + 1) ≤ M₀ < M₀ + 1` ⇒ unconditional Nielsen bridge!
    subst hsame
    have hq_p : (q i_fix).Prime := Nat.prime_of_mem_primeFactors (hq_mem i_fix)
    have hq_ge3 : 3 ≤ q i_fix := by
      have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
        dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
      have hd_dvd_n : P.index ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right hd_dvd_m2 _
      have hqd : q i_fix ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors (hq_mem i_fix)) hd_dvd_n
      have hodd_q : Odd (q i_fix) := by
        rcases Nat.even_or_odd (q i_fix) with hev | hod
        · exact absurd (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqd))
            (Nat.not_even_iff_odd.mpr hodd)
        · exact hod
      rcases hodd_q with ⟨k, hk⟩; have := hq_p.two_le; omega
    have hσ_lt : σ 1 (q i_fix ^ (2 * P.m.factorization (q i_fix))) <
        q i_fix ^ (2 * P.m.factorization (q i_fix) + 1) :=
      (sigma_prime_pow_bounds_pvd hq_p hq_ge3).2
    have hσ_pos : 0 < σ 1 (q i_fix ^ (2 * P.m.factorization (q i_fix))) := by
      rw [sigma_one_prime_pow hq_p]
      exact Finset.sum_pos (fun j _ ↦ pow_pos hq_p.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hp_lt : P.p ^ P.α < M₀ + 1 := by
      rw [hα1, pow_one]
      have h1 : P.p ≤ σ 1 (q i_fix ^ (2 * P.m.factorization (q i_fix))) :=
        Nat.le_of_dvd hσ_pos hp_dvd
      omega
    have hω_le : omega P.index ≤ 3 := by
      unfold omega; rw [hpf]
      calc ({q 0, q 1, q 2} : Finset ℕ).card ≤ 1 + ({q 1, q 2} : Finset ℕ).card := by
            have := Finset.card_insert_le (q 0) {q 1, q 2}; omega
        _ ≤ 1 + (1 + ({q 2} : Finset ℕ).card) := by
            have := Finset.card_insert_le (q 1) {q 2}; omega
        _ = 3 := by simp
    have hn_lt := ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2
      3 (M₀ + 1) hω_le hp_lt).2
    exact lt_of_lt_of_le hn_lt (le_max_right _ _)
  · have hne2 : P.m.factorization (q i₀) ≠ 2 := hcond.resolve_right hsame
    have hrad := hR_A n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i_fix hsame hp_dvd hfix_le hne2
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad) (le_max_left _ _)

/-- **[Theorem A — Complete Coordinate-Fixing Elimination (Part 1 `0 Poly` + Part 2 `Fin 2`)]**:
For OPNs with `P.α = 1`, `ω(P.index) = 3`, and `q i_fix ^ (2 * e_f + 1) ≤ M₀`:
- **Part 1 (`e₀ ≠ 2 ∨ i_fix = i₀`)**: under `EffectiveABCConjectureStmt K` alone (`0 Poly`), `n < B₁`;
- **Part 2 (ALL `e₀ ≥ 1`)**: under `JointRadicalBoundStmt`, `∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (B₂ : ℕ), Poly₂ ≠ 0`,
  closing the remaining `e₀ = 2` branch outside `Poly₂ = 0` on the mixed `(Eq2, w)` `Fin 2` curve! -/
theorem lock_c_omega_three_coord_fixed_elim
    (hJ : JointRadicalBoundStmt) (M₀ : ℕ) :
    (∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K ∧
      ∃ B₁ : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 →
        ∀ (q : Fin 3 → ℕ),
          Function.Injective q →
          (∀ i, q i ∈ P.index.primeFactors) →
          P.index.primeFactors = {q 0, q 1, q 2} →
          ∀ (i₀ i_fix : Fin 3),
            P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))) →
            q i_fix ^ (2 * P.m.factorization (q i_fix) + 1) ≤ M₀ →
            (P.m.factorization (q i₀) ≠ 2 ∨ i_fix = i₀) →
            n < B₁) ∧
    (∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (B₂ : ℕ), Poly₂ ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 →
        ∀ (q : Fin 3 → ℕ),
          Function.Injective q →
          (∀ i, q i ∈ P.index.primeFactors) →
          P.index.primeFactors = {q 0, q 1, q 2} →
          ∀ (i₀ i_fix : Fin 3),
            P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))) →
            q i_fix ^ (2 * P.m.factorization (q i_fix) + 1) ≤ M₀ →
            (∀ w ∈ P.m.primeFactors, w ≠ q i₀ →
              q i₀ ∣ σ 1 (w ^ (2 * P.m.factorization w)) →
              let e₀ := P.m.factorization (q i₀)
              let g := eulerGeneratorCofactor P (q i₀)
              let G := Nat.gcd (g * (q i₀ - 1) - 1) (q i₀ ^ (2 * e₀ + 1))
              MvPolynomial.aeval
                ![(((g * (q i₀ - 1) - 1) / G : ℕ) : ℚ) /
                    (((2 * g * (q i₀ - 1) * P.s * P.v ^ 2) / G : ℕ) : ℚ),
                  (1 : ℚ) / (w : ℚ) ^ (2 * P.m.factorization w + 1)] Poly₂ ≠ 0) →
            n < B₂) := by
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨B₁, hB₁⟩ := lock_c_omega_three_coord_fixed_elim_part1 K hABC M₀
  refine ⟨⟨K, hABC, B₁, hB₁⟩, ?_⟩
  obtain ⟨Poly₂, C, hPoly₂_ne, hC_pos, hJ2⟩ := hJ 2 (1 / 50) (by norm_num)
  let M : ℕ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  obtain ⟨C_big, hC_jrb, hC_phi3, hC_50, hC_M5⟩ :
      ∃ C_big : ℝ,
        2 ^ 110 * C ^ 100 * (M : ℝ) ^ 300 ≤ C_big ∧
        K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75 ≤ C_big ∧
        (50 : ℝ) ≤ C_big ∧
        (M : ℝ) ^ 5 ≤ C_big :=
    ⟨max (2 ^ 110 * C ^ 100 * (M : ℝ) ^ 300)
      (max (K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75) (max (50 : ℝ) ((M : ℝ) ^ 5))),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  obtain ⟨R_2, hR_2⟩ := exists_nat_gt (2 * (M : ℝ) ^ 2 * C_big ^ 3 + 1)
  obtain ⟨B_rad2, hB_rad2⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_2
  obtain ⟨B_niel, hB_niel⟩ : ∃ B_niel : ℕ, 2 ^ (4 ^ (1 + 3 + Nat.log 9 (M ^ 5 + 1))) ≤ B_niel :=
    ⟨_, le_rfl⟩
  refine ⟨Poly₂, max B₁ (max B_rad2 B_niel), hPoly₂_ne,
    fun n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i_fix hp_dvd hfix_le hnonvan ↦ ?_⟩
  by_cases hpart1 : P.m.factorization (q i₀) ≠ 2 ∨ i_fix = i₀
  · exact lt_of_lt_of_le (hB₁ n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i_fix hp_dvd hfix_le hpart1)
      (le_max_left _ _)
  · push Not at hpart1
    rcases hpart1 with ⟨he0_eq2, hfix_ne⟩
    obtain ⟨i_o, hio_i0, hio_fix, hall_idx⟩ := third_idx_fin3_pvd hfix_ne.symm
    set q₀ : ℕ := q i₀
    set q_f : ℕ := q i_fix
    set q_o : ℕ := q i_o
    set e_f : ℕ := P.m.factorization q_f
    set e_o : ℕ := P.m.factorization q_o
    have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
    have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
    have hq_ge3 : ∀ i, 3 ≤ q i := fun i ↦ by
      have hd_dvd_n : P.index ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right hd_dvd_m2 _
      have hqd : q i ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors (hq_mem i)) hd_dvd_n
      have hodd_q : Odd (q i) := by
        rcases Nat.even_or_odd (q i) with hev | hod
        · exact absurd (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqd))
            (Nat.not_even_iff_odd.mpr hodd)
        · exact hod
      rcases hodd_q with ⟨k, hk⟩; have := (hq_prime i).two_le; omega
    have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦
      Nat.mem_primeFactors.mpr ⟨hq_prime i,
        (hq_prime i).dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_mem i)) hd_dvd_m2),
        hm_pos.ne'⟩
    have he_ge1 : ∀ i, 1 ≤ P.m.factorization (q i) := fun i ↦
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization P.m ▸ hq_m i))
    have hef_ge1 : 1 ≤ e_f := he_ge1 i_fix
    have heo_ge1 : 1 ≤ e_o := he_ge1 i_o
    have hpf_set : P.index.primeFactors = {q₀, q_f, q_o} := by
      ext r; rw [hpf]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · rcases hall_idx 0 with h | h | h <;> [left; (right; left); (right; right)] <;> simp [q₀, q_f, q_o, h]
        · rcases hall_idx 1 with h | h | h <;> [left; (right; left); (right; right)] <;> simp [q₀, q_f, q_o, h]
        · rcases hall_idx 2 with h | h | h <;> [left; (right; left); (right; right)] <;> simp [q₀, q_f, q_o, h]
      · rintro (rfl | rfl | rfl)
        · fin_cases i₀ <;> simp [q₀]
        · fin_cases i_fix <;> simp [q_f]
        · fin_cases i_o <;> simp [q_o]
    have hne_0f : q₀ ≠ q_f := fun h ↦ hfix_ne.symm (hq_inj h)
    have hne_0o : q₀ ≠ q_o := fun h ↦ hio_i0.symm (hq_inj h)
    have hne_fo : q_f ≠ q_o := fun h ↦ hio_fix.symm (hq_inj h)
    have hrad_eq : radical P.index = q₀ * q_f * q_o := by
      unfold radical
      rw [hpf_set, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
      · ring
      · simp [hne_fo]
      · simp [hne_0f, hne_0o]
    have hqf_pow_le_M : q_f ^ (2 * e_f + 1) ≤ M := le_trans hfix_le (le_max_left _ _)
    have hqf_le_M : q_f ≤ M := le_trans (Nat.le_self_pow (by omega) q_f) hqf_pow_le_M
    have hqf_2ef_le_M : q_f ^ (2 * e_f) ≤ M :=
      le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos (by omega)) hqf_pow_le_M
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
    set g : ℕ := eulerGeneratorCofactor P q₀
    have hg_pos : 0 < g := hstruct.1
    have hg_cop_q0 : Nat.Coprime g q₀ := hstruct.2.2.2.1
    have hg_ndvd_q0 : ¬ q₀ ∣ g := fun h ↦
      (hq_prime i₀).not_dvd_one (by rw [← hg_cop_q0.gcd_eq_one]; exact Nat.dvd_gcd h dvd_rfl)
    have hg_fac := dvd_index_avoid_prime_factor_pvd (p₁ := q_f) (p₂ := q_o) (p₃ := q₀) P
      (hpf_set.trans (finset_triple_rot_pvd q₀ q_f q_o))
      hne_fo hg_pos hstruct.2.2.2.2.2.1 hg_ndvd_q0
    have hσqo_dvd_d : σ 1 (q_o ^ (2 * e_o)) ∣ P.index := by
      obtain ⟨q₀', hq₀'_m, hp_dvd', hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      have heq0 : q₀ = q₀' := hrest.1 q₀ (hq_m i₀) hp_dvd
      rw [← heq0] at hrest
      exact hrest.2.2.2.1 q_o (hq_m i_o) hne_0o.symm
    have hσqo_pos : 0 < σ 1 (q_o ^ (2 * e_o)) :=
      lt_trans (pow_pos (hq_prime i_o).pos _) (pow_lt_sigma_pvd (hq_prime i_o) (by omega))
    have hσqo_ndvd_qo : ¬ q_o ∣ σ 1 (q_o ^ (2 * e_o)) := fun h ↦ by
      have h1 := Nat.dvd_iff_mod_eq_zero.mp h
      rw [sigma_prime_pow_mod_self_pvd (hq_prime i_o)] at h1; omega
    have hσqo_fac := dvd_index_avoid_prime_factor_pvd (p₁ := q_f) (p₂ := q₀) (p₃ := q_o) P
      (hpf_set.trans (finset_triple_swap12_pvd q₀ q_f q_o))
      hne_0f.symm hσqo_pos hσqo_dvd_d hσqo_ndvd_qo
    have hC_big_ge1 : (1 : ℝ) ≤ C_big := le_trans (by norm_num : (1 : ℝ) ≤ 50) hC_50
    -- Split into the 3 cases for the prime `w` generating `q₀`.
    by_cases hqf_gen : q₀ ∣ σ 1 (q_f ^ (2 * e_f))
    · -- Case 2a (`q₀ ∣ σ(q_f^(2e_f))`): `q₀ < M`, `P.p < M^5` ⇒ Nielsen!
      have hσqf_pos : 0 < σ 1 (q_f ^ (2 * e_f)) :=
        lt_trans (pow_pos (hq_prime i_fix).pos _) (pow_lt_sigma_pvd (hq_prime i_fix) (by omega))
      have hq0_lt_M : q₀ < M :=
        lt_of_le_of_lt (Nat.le_of_dvd hσqf_pos hqf_gen)
          (lt_of_lt_of_le (sigma_prime_pow_bounds_pvd (hq_prime i_fix) (hq_ge3 i_fix)).2 hqf_pow_le_M)
      have hp_lt : P.p ^ P.α < M ^ 5 + 1 := by
        rw [hα1, pow_one]
        have h1 : P.p ≤ σ 1 (q₀ ^ 4) := by
          have hpg : P.p * g = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hstruct.2.1
          rw [he0_eq2] at hpg
          exact le_trans (Nat.le_mul_of_pos_right P.p hg_pos) (le_of_eq hpg)
        have h2 : σ 1 (q₀ ^ 4) < q₀ ^ 5 :=
          (sigma_prime_pow_bounds_pvd (hq_prime i₀) (hq_ge3 i₀) (e := 2)).2
        have h3 : q₀ ^ 5 ≤ M ^ 5 := Nat.pow_le_pow_left hq0_lt_M.le 5
        omega
      have hω_le : omega P.index ≤ 3 := by
        unfold omega; rw [hpf_set]
        have h1 := Finset.card_insert_le q₀ {q_f, q_o}
        have h2 := Finset.card_insert_le q_f {q_o}
        simp only [Finset.card_singleton] at h2; omega
      have hn_lt := ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2
        3 (M ^ 5 + 1) hω_le hp_lt).2
      exact lt_of_lt_of_le (lt_of_lt_of_le hn_lt hB_niel) (le_trans (le_max_right _ _) (le_max_right _ _))
    · -- Cases 2b & 2c: bound `radical P.index ≤ R_2`.
      suffices hrad_le : radical P.index ≤ R_2 by
        exact lt_of_lt_of_le (hB_rad2 n hodd hperf P hrad_le)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      suffices hrad_lt_r : (radical P.index : ℝ) < 2 * (M : ℝ) ^ 2 * C_big ^ 3 + 1 by
        exact (Nat.cast_lt.mp (lt_trans hrad_lt_r hR_2)).le
      by_cases hqo_gen : q₀ ∣ σ 1 (q_o ^ (2 * e_o))
      · -- Case 2b (`q₀ ∣ σ(q_o^(2e_o))`): `q₀ < 2 * q_o ^ (2 * e_o)`.
        have hq0_lt_qo : q₀ < 2 * q_o ^ (2 * e_o) :=
          lt_of_le_of_lt (Nat.le_of_dvd hσqo_pos hqo_gen)
            (sigma_prime_pow_bounds_pvd (hq_prime i_o) (hq_ge3 i_o)).1
        have hnv_qo := hnonvan q_o (hq_m i_o) hne_0o.symm hqo_gen
        rw [he0_eq2] at hnv_qo
        have hmaster := e0_two_fin2_jrb_master_ineq_pvd (Q_extra := 1) (W_extra := (q_o - 1) * q_o)
          hC_pos Poly₂ hJ2 hodd hperf P hα1
          hpf_set (hq_m i₀) hp_dvd he0_eq2 (hq_m i_o) hne_0o.symm
          Nat.one_pos (Nat.mul_pos (by have := (hq_prime i_o).two_le; omega) (hq_prime i_o).pos)
          (by rw [one_mul]; exact dvd_mul_of_dvd_left (dvd_mul_left q_o _) P.v)
          (by rw [one_mul]; exact dvd_mul_right _ P.v) hnv_qo
        have hW_le : (((q_o - 1) * q_o : ℕ) : ℝ) ≤ (q_o : ℝ) ^ 2 := by
          have h1 : (q_o - 1) * q_o ≤ q_o ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_right q_o (Nat.sub_le q_o 1)
          exact_mod_cast h1
        have hqf_r : (q_f : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hqf_le_M
        have hqo_rpos : (0 : ℝ) < (q_o : ℝ) := Nat.cast_pos.mpr (hq_prime i_o).pos
        have hqo_ge1 : (1 : ℝ) ≤ (q_o : ℝ) := by exact_mod_cast (hq_prime i_o).one_le
        have hrad_from_qoeo : (q_o : ℝ) ^ e_o ≤ C_big →
            (radical P.index : ℝ) < 2 * (M : ℝ) ^ 2 * C_big ^ 3 + 1 := by
          intro hqoeo
          have hqo_le : (q_o : ℝ) ≤ C_big :=
            le_trans (le_self_pow₀ hqo_ge1 (by omega)) hqoeo
          have hq0_le : (q₀ : ℝ) < 2 * C_big ^ 2 := by
            calc (q₀ : ℝ) < 2 * (q_o : ℝ) ^ (2 * e_o) := by exact_mod_cast hq0_lt_qo
              _ = 2 * ((q_o : ℝ) ^ e_o) ^ 2 := by rw [mul_comm 2 e_o, pow_mul]
              _ ≤ 2 * C_big ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqoeo 2) (by norm_num)
          have hM_le_M2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hM_pos) (by decide)
          calc (radical P.index : ℝ) = (q₀ : ℝ) * (q_f : ℝ) * (q_o : ℝ) := by rw [hrad_eq]; push_cast; ring
            _ ≤ (2 * C_big ^ 2) * (M : ℝ) * C_big :=
                  mul_le_mul (mul_le_mul hq0_le.le hqf_r (by positivity) (by positivity)) hqo_le
                    hqo_rpos.le (by positivity)
            _ = 2 * (M : ℝ) * C_big ^ 3 := by ring
            _ ≤ 2 * (M : ℝ) ^ 2 * C_big ^ 3 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le_M2 (by norm_num)) (by positivity)
            _ < 2 * (M : ℝ) ^ 2 * C_big ^ 3 + 1 := by linarith
        by_cases heo2 : 2 ≤ e_o
        · -- `2 ≤ e_o`: `q_o ^ (76 e_o - 102) ≤ 2^110 * C^100 * M^150`, and `25 * e_o ≤ 76 * e_o - 102`!
          have hg_le : g ≤ M * q_o ^ (2 * e_o) := by
            rw [hg_fac.1]
            exact Nat.mul_le_mul
              (le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hg_fac.2.1) hqf_2ef_le_M)
              (Nat.pow_le_pow_right (hq_prime i_o).pos hg_fac.2.2)
          have hcomb : (q_o : ℝ) ^ (76 * e_o - 102) * (q_o : ℝ) ^ (120 * e_o + 200) ≤
              (2 ^ 110 * C ^ 100 * (M : ℝ) ^ 150) * (q_o : ℝ) ^ (120 * e_o + 200) := by
            have hlhs : (q_o : ℝ) ^ (76 * e_o - 102) * (q_o : ℝ) ^ (120 * e_o + 200) =
                (q_o : ℝ) ^ (196 * e_o + 98) := by rw [← pow_add]; congr 1; omega
            rw [hlhs]
            have hg50 : (g : ℝ) ^ 50 ≤ ((M : ℝ) * (q_o : ℝ) ^ (2 * e_o)) ^ 50 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hg_le) 50
            have hq010 : (q₀ : ℝ) ^ 10 ≤ (2 * (q_o : ℝ) ^ (2 * e_o)) ^ 10 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hq0_lt_qo.le) 10
            have hW100 : (((q_o - 1) * q_o : ℕ) : ℝ) ^ 100 ≤ ((q_o : ℝ) ^ 2) ^ 100 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le 100
            have hqf100 : (q_f : ℝ) ^ 100 ≤ (M : ℝ) ^ 100 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hqf_r 100
            calc (q_o : ℝ) ^ (196 * e_o + 98)
                ≤ (2 * C) ^ 100 * (g : ℝ) ^ 50 * (q₀ : ℝ) ^ 10 * (q_f : ℝ) ^ 100 *
                    ((1 : ℕ) : ℝ) ^ 100 * (((q_o - 1) * q_o : ℕ) : ℝ) ^ 100 := hmaster
              _ ≤ (2 * C) ^ 100 * ((M : ℝ) * (q_o : ℝ) ^ (2 * e_o)) ^ 50 *
                    (2 * (q_o : ℝ) ^ (2 * e_o)) ^ 10 * (M : ℝ) ^ 100 * 1 * ((q_o : ℝ) ^ 2) ^ 100 := by
                  simp only [Nat.cast_one, one_pow]
                  refine mul_le_mul ?_ hW100 (by positivity) (by positivity)
                  refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                  refine mul_le_mul ?_ hqf100 (by positivity) (by positivity)
                  refine mul_le_mul ?_ hq010 (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_left hg50 (by positivity)
              _ = (2 ^ 110 * C ^ 100 * (M : ℝ) ^ 150) *
                    (((q_o : ℝ) ^ (2 * e_o)) ^ 50 * ((q_o : ℝ) ^ (2 * e_o)) ^ 10 * ((q_o : ℝ) ^ 2) ^ 100) := by
                  ring
              _ = (2 ^ 110 * C ^ 100 * (M : ℝ) ^ 150) * (q_o : ℝ) ^ (120 * e_o + 200) := by
                  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
                  congr 2; ring
          have hgap := le_of_mul_le_mul_right hcomb (pow_pos hqo_rpos _)
          have hM150_le : (M : ℝ) ^ 150 ≤ (M : ℝ) ^ 300 :=
            pow_le_pow_right₀ (by exact_mod_cast hM_pos) (by decide)
          have hqoeo_le : (q_o : ℝ) ^ e_o ≤ C_big := by
            calc (q_o : ℝ) ^ e_o ≤ (q_o : ℝ) ^ (76 * e_o - 102) :=
                  pow_le_pow_right₀ hqo_ge1 (by omega)
              _ ≤ 2 ^ 110 * C ^ 100 * (M : ℝ) ^ 150 := hgap
              _ ≤ 2 ^ 110 * C ^ 100 * (M : ℝ) ^ 300 :=
                  mul_le_mul_of_nonneg_left hM150_le (by positivity)
              _ ≤ C_big := hC_jrb
          exact hrad_from_qoeo hqoeo_le
        · -- `e_o = 1`: split on `b₀ ≥ 3`, `go ≥ 1`, or `go = 0`.
          have heo1 : e_o = 1 := by omega
          set c : ℕ := q_f ^ (σ 1 (q_o ^ (2 * e_o))).factorization q_f
          set b₀ : ℕ := (σ 1 (q_o ^ (2 * e_o))).factorization q₀
          have hc_pos : 1 ≤ c := Nat.one_le_pow _ _ (hq_prime i_fix).pos
          have hc_le_M : c ≤ M :=
            le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hσqo_fac.2.1) hqf_2ef_le_M
          have heq_phi3 : q_o ^ 2 + q_o + 1 = c * q₀ ^ b₀ := by
            have h1 : σ 1 (q_o ^ 2) = q_o ^ 2 + q_o + 1 := by
              rw [sigma_one_prime_pow (hq_prime i_o)]
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
            conv_lhs => rw [← h1, show (2 : ℕ) = 2 * e_o by omega]
            exact hσqo_fac.1
          by_cases hb3 : 3 ≤ b₀
          · have hqo16 := phi3_eq_c_mul_prime_pow_ge3_abc_pvd K hABC (hq_prime i_o) (hq_prime i₀)
              hc_pos hc_le_M hb3 heq_phi3
            have hqo_le : (q_o : ℝ) ^ e_o ≤ C_big := by
              rw [heo1, pow_one]
              calc (q_o : ℝ) ≤ (q_o : ℝ) ^ 16 := le_self_pow₀ hqo_ge1 (by decide)
                _ ≤ K (1 / 24) ^ 72 * 2 ^ 25 * (M : ℝ) ^ 75 := hqo16.le
                _ ≤ C_big := hC_phi3
            exact hrad_from_qoeo hqo_le
          · by_cases hgo0 : g.factorization q_o = 0
            · -- `e_o = 1, go = 0`: `g ≤ M`, use `hmaster` directly (`q_o ^ 74 ≤ 2^110 * C^100 * M^150`)!
              have hg_le_M : g ≤ M := by
                have h1 := hg_fac.1
                rw [hgo0, pow_zero, mul_one] at h1
                rw [h1]
                exact le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hg_fac.2.1) hqf_2ef_le_M
              have hcomb : (q_o : ℝ) ^ 74 * (q_o : ℝ) ^ 220 ≤
                  (2 ^ 110 * C ^ 100 * (M : ℝ) ^ 150) * (q_o : ℝ) ^ 220 := by
                have hlhs : (q_o : ℝ) ^ 74 * (q_o : ℝ) ^ 220 = (q_o : ℝ) ^ (196 * e_o + 98) := by
                  rw [heo1]; ring
                rw [hlhs]
                have hg50 : (g : ℝ) ^ 50 ≤ (M : ℝ) ^ 50 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hg_le_M) 50
                have hq010 : (q₀ : ℝ) ^ 10 ≤ (2 * (q_o : ℝ) ^ 2) ^ 10 := by
                  have hlt : q₀ ≤ 2 * q_o ^ 2 := by simpa only [heo1, mul_one] using hq0_lt_qo.le
                  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlt) 10
                have hW100 : (((q_o - 1) * q_o : ℕ) : ℝ) ^ 100 ≤ ((q_o : ℝ) ^ 2) ^ 100 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le 100
                have hqf100 : (q_f : ℝ) ^ 100 ≤ (M : ℝ) ^ 100 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hqf_r 100
                calc (q_o : ℝ) ^ (196 * e_o + 98)
                    ≤ (2 * C) ^ 100 * (g : ℝ) ^ 50 * (q₀ : ℝ) ^ 10 * (q_f : ℝ) ^ 100 *
                        ((1 : ℕ) : ℝ) ^ 100 * (((q_o - 1) * q_o : ℕ) : ℝ) ^ 100 := hmaster
                  _ ≤ (2 * C) ^ 100 * (M : ℝ) ^ 50 * (2 * (q_o : ℝ) ^ 2) ^ 10 * (M : ℝ) ^ 100 *
                        1 * ((q_o : ℝ) ^ 2) ^ 100 := by
                      simp only [Nat.cast_one, one_pow]
                      refine mul_le_mul ?_ hW100 (by positivity) (by positivity)
                      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                      refine mul_le_mul ?_ hqf100 (by positivity) (by positivity)
                      refine mul_le_mul ?_ hq010 (by positivity) (by positivity)
                      exact mul_le_mul_of_nonneg_left hg50 (by positivity)
                  _ = (2 ^ 110 * C ^ 100 * (M : ℝ) ^ 150) * (q_o : ℝ) ^ 220 := by ring
              have hgap := le_of_mul_le_mul_right hcomb (pow_pos hqo_rpos 220)
              have hM150_le : (M : ℝ) ^ 150 ≤ (M : ℝ) ^ 300 :=
                pow_le_pow_right₀ (by exact_mod_cast hM_pos) (by decide)
              have hqoeo_le : (q_o : ℝ) ^ e_o ≤ C_big := by
                rw [heo1, pow_one]
                calc (q_o : ℝ) ≤ (q_o : ℝ) ^ 74 := le_self_pow₀ hqo_ge1 (by decide)
                  _ ≤ 2 ^ 110 * C ^ 100 * (M : ℝ) ^ 150 := hgap
                  _ ≤ 2 ^ 110 * C ^ 100 * (M : ℝ) ^ 300 :=
                      mul_le_mul_of_nonneg_left hM150_le (by positivity)
                  _ ≤ C_big := hC_jrb
              exact hrad_from_qoeo hqoeo_le
            · -- `e_o = 1, 1 ≤ go`: `q_o ∣ σ 1 (q₀ ^ 4)` ⇒ modular elimination (`ℓ = 5`)!
              have hqo_dvd_g : q_o ∣ g := by
                rw [hg_fac.1]
                exact dvd_mul_of_dvd_right (dvd_pow_self q_o hgo0) _
              have hqo_dvd_σ0 : q_o ∣ σ 1 (q₀ ^ 4) := by
                have h : q_o ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
                  dvd_trans hqo_dvd_g hstruct.2.2.2.2.2.2.1
                rwa [he0_eq2] at h
              have hmod := mod_cyclotomic_elim_pvd (ℓ := 5) (hq_prime i₀) (hq_prime i_o)
                (by decide : Nat.Prime 5) ⟨2, rfl⟩ hc_pos (he_ge1 i_o) hqo_dvd_σ0 hσqo_fac.1
              have hqo_le : (q_o : ℝ) ^ e_o ≤ C_big := by
                rw [heo1, pow_one]
                rcases hmod with ⟨_, hqo_c5⟩ | ⟨_, hb3'⟩ | ⟨_, hqo5⟩
                · have h1 : q_o ≤ M ^ 5 := le_trans hqo_c5 (Nat.pow_le_pow_left hc_le_M 5)
                  exact le_trans (by exact_mod_cast h1) hC_M5
                · exact absurd hb3' hb3
                · dsimp only [q_o]; rw [hqo5]
                  exact le_trans (by norm_num : (5 : ℝ) ≤ 50) hC_50
              exact hrad_from_qoeo hqo_le
      · -- Case 2c (`¬ q₀ ∣ σ(q_f^(2e_f))` AND `¬ q₀ ∣ σ(q_o^(2e_o))`):
        -- `σ(q_o^(2e_o)) = q_f ^ bf ≤ M`, so `q_o ^ (2 e_o) < M`, `g ≤ M^2`,
        -- and `∃ w ∈ P.m.primeFactors, w ∉ {q₀, q_f, q_o}, w ∣ P.v, q₀ ∣ σ(w^(2 e_w))`!
        have hb0_zero : (σ 1 (q_o ^ (2 * e_o))).factorization q₀ = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hqo_gen
        have hqo_2eo_lt_M : q_o ^ (2 * e_o) < M := by
          have h1 := hσqo_fac.1
          rw [hb0_zero, pow_zero, mul_one] at h1
          have h2 : σ 1 (q_o ^ (2 * e_o)) ≤ M := by
            rw [h1]; exact le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hσqo_fac.2.1) hqf_2ef_le_M
          exact lt_of_lt_of_le (pow_lt_sigma_pvd (hq_prime i_o) (by omega)) h2
        have hqo_lt_M : q_o < M :=
          lt_of_le_of_lt (Nat.le_self_pow (by omega) q_o) hqo_2eo_lt_M
        have hg_le_M2 : g ≤ M ^ 2 := by
          rw [hg_fac.1]
          have h1 : q_f ^ g.factorization q_f ≤ M :=
            le_trans (Nat.pow_le_pow_right (hq_prime i_fix).pos hg_fac.2.1) hqf_2ef_le_M
          have h2 : q_o ^ g.factorization q_o ≤ M :=
            le_trans (Nat.pow_le_pow_right (hq_prime i_o).pos hg_fac.2.2) hqo_2eo_lt_M.le
          calc q_f ^ g.factorization q_f * q_o ^ g.factorization q_o ≤ M * M := Nat.mul_le_mul h1 h2
            _ = M ^ 2 := by ring
        -- Find `w ∈ P.m.primeFactors` with `w ≠ q₀` and `q₀ ∣ σ 1 (w ^ (2 * e_w))`.
        have hq0_dvd_σm0 : q₀ ∣ σ 1 (nonGeneratorPart P q₀ ^ 2) := by
          have h1 : q₀ ∣ g * σ 1 (nonGeneratorPart P q₀ ^ 2) := by
            rw [← hstruct.2.2.2.2.1]; exact Nat.dvd_of_mem_primeFactors (hq_mem i₀)
          exact hg_cop_q0.symm.dvd_of_dvd_mul_left h1
        set m₀ := nonGeneratorPart P q₀
        have hm0_pos : 0 < m₀ := by
          by_contra h0
          have hm0z : m₀ = 0 := by omega
          have h1 : P.index = 0 := by
            have hidx := hstruct.2.2.2.2.1
            change P.index = g * σ 1 (m₀ ^ 2) at hidx
            rw [hm0z, zero_pow (by decide), ArithmeticFunction.map_zero, mul_zero] at hidx
            exact hidx
          omega
        have hσm0_prod : σ 1 (m₀ ^ 2) = ∏ r ∈ m₀.primeFactors, σ 1 (r ^ (2 * m₀.factorization r)) := by
          rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm0_pos.ne'), Nat.primeFactors_pow m₀ (by decide)]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
        rw [hσm0_prod] at hq0_dvd_σm0
        obtain ⟨w, hw_m0, hq0_dvd_σw0⟩ := (prime_dvd_prod_iff_pvd m₀.primeFactors _ (hq_prime i₀)).mp hq0_dvd_σm0
        have hm0_eq : m₀ = P.m / q₀ ^ P.m.factorization q₀ := rfl
        have hm0_dvd : m₀ ∣ P.m := Nat.div_dvd_of_dvd (Nat.ordProj_dvd P.m q₀)
        have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_m0
        have hw_m : w ∈ P.m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hw_p, dvd_trans (Nat.dvd_of_mem_primeFactors hw_m0) hm0_dvd, hm_pos.ne'⟩
        have hw_ne_q0 : w ≠ q₀ := by
          intro h; subst h
          have hcop : Nat.Coprime m₀ q₀ := by
            have h1 := Nat.coprime_ordCompl (hq_prime i₀) hm_pos.ne'
            exact h1.symm
          exact (hq_prime i₀).not_dvd_one
            (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hw_m0) dvd_rfl)
        have hw_fac_eq : m₀.factorization w = P.m.factorization w := by
          have hm_split : P.m = q₀ ^ P.m.factorization q₀ * m₀ :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd P.m q₀)).symm
          have hfac := congrArg (fun x ↦ x.factorization w) hm_split
          have hndvd : ¬ w ∣ q₀ := fun hd ↦
            hw_ne_q0 ((Nat.prime_dvd_prime_iff_eq hw_p (hq_prime i₀)).mp hd)
          rw [Nat.factorization_mul (pow_ne_zero _ (hq_prime i₀).pos.ne') hm0_pos.ne', add_apply,
            Nat.factorization_pow, smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero, zero_add] at hfac
          exact hfac.symm
        rw [hw_fac_eq] at hq0_dvd_σw0
        have hw_ne_qf : w ≠ q_f := fun h ↦ hqf_gen (by subst h; exact hq0_dvd_σw0)
        have hw_ne_qo : w ≠ q_o := fun h ↦ hqo_gen (by subst h; exact hq0_dvd_σw0)
        have hw_dvd_v : w ∣ P.v := by
          have hw_ndvd_d : ¬ w ∣ P.index := fun hd ↦ by
            have hmem : w ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hw_p, hd, hd_pos.ne'⟩
            rw [hpf_set] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact hw_ne_q0 rfl
            · exact hw_ne_qf rfl
            · exact hw_ne_qo rfl
          have hw_dvd_m : w ∣ P.s * P.u * P.v := Nat.dvd_of_mem_primeFactors hw_m
          rcases hw_p.dvd_mul.mp hw_dvd_m with hsu | hv
          · exfalso
            rcases hw_p.dvd_mul.mp hsu with hs | hu
            · exact hw_ndvd_d (dvd_trans hs (dvd_mul_right P.s (P.u ^ 2)))
            · exact hw_ndvd_d (dvd_trans (dvd_pow hu (by decide : 2 ≠ 0)) (dvd_mul_left (P.u ^ 2) P.s))
          · exact hv
        set e_w : ℕ := P.m.factorization w
        have he_w_ge1 : 1 ≤ e_w :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization P.m ▸ hw_m))
        have hw_ge3 : 3 ≤ w := by
          have hw_dvd_n : w ∣ n := by
            conv_rhs => rw [P.hn_eq]
            exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hw_m) (by decide : 2 ≠ 0)) _
          have hodd_w : Odd w := by
            rcases Nat.even_or_odd w with hev | hod
            · exact absurd (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hw_dvd_n))
                (Nat.not_even_iff_odd.mpr hodd)
            · exact hod
          rcases hodd_w with ⟨k, hk⟩; have := hw_p.two_le; omega
        have hσw_pos : 0 < σ 1 (w ^ (2 * e_w)) :=
          lt_trans (pow_pos hw_p.pos _) (pow_lt_sigma_pvd hw_p (by omega))
        have hq0_lt_w : q₀ < 2 * w ^ (2 * e_w) :=
          lt_of_le_of_lt (Nat.le_of_dvd hσw_pos hq0_dvd_σw0)
            (sigma_prime_pow_bounds_pvd hw_p hw_ge3).1
        have hnv_w := hnonvan w hw_m hw_ne_q0 hq0_dvd_σw0
        rw [he0_eq2] at hnv_w
        have hmaster := e0_two_fin2_jrb_master_ineq_pvd hC_pos Poly₂ hJ2 hodd hperf P hα1
          hpf_set (hq_m i₀) hp_dvd he0_eq2 hw_m hw_ne_q0
          (hq_prime i_o).pos (by omega : 0 < w - 1)
          (dvd_mul_of_dvd_left (dvd_mul_right q_o _) P.v)
          (by
            have h1 : (w - 1) * w ∣ (w - 1) * P.v := Nat.mul_dvd_mul_left (w - 1) hw_dvd_v
            have h2 : (w - 1) * P.v ∣ q_o * (w - 1) * P.v := by
              rw [mul_assoc]; exact dvd_mul_left _ q_o
            exact dvd_trans h1 h2) hnv_w
        have hw_rpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_p.pos
        have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_p.one_le
        have hcomb : (w : ℝ) ^ (176 * e_w - 2) * (w : ℝ) ^ (20 * e_w + 100) ≤
            (2 ^ 110 * C ^ 100 * (M : ℝ) ^ 300) * (w : ℝ) ^ (20 * e_w + 100) := by
          have hlhs : (w : ℝ) ^ (176 * e_w - 2) * (w : ℝ) ^ (20 * e_w + 100) =
              (w : ℝ) ^ (196 * e_w + 98) := by rw [← pow_add]; congr 1; omega
          rw [hlhs]
          have hg50 : (g : ℝ) ^ 50 ≤ ((M : ℝ) ^ 2) ^ 50 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hg_le_M2) 50
          have hq010 : (q₀ : ℝ) ^ 10 ≤ (2 * (w : ℝ) ^ (2 * e_w)) ^ 10 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hq0_lt_w.le) 10
          have hqf100 : (q_f : ℝ) ^ 100 ≤ (M : ℝ) ^ 100 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hqf_le_M) 100
          have hqo100 : (q_o : ℝ) ^ 100 ≤ (M : ℝ) ^ 100 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hqo_lt_M.le) 100
          have hwm1_100 : ((w - 1 : ℕ) : ℝ) ^ 100 ≤ (w : ℝ) ^ 100 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le w 1)) 100
          calc (w : ℝ) ^ (196 * e_w + 98)
              ≤ (2 * C) ^ 100 * (g : ℝ) ^ 50 * (q₀ : ℝ) ^ 10 * (q_f : ℝ) ^ 100 *
                  (q_o : ℝ) ^ 100 * ((w - 1 : ℕ) : ℝ) ^ 100 := hmaster
            _ ≤ (2 * C) ^ 100 * ((M : ℝ) ^ 2) ^ 50 * (2 * (w : ℝ) ^ (2 * e_w)) ^ 10 *
                  (M : ℝ) ^ 100 * (M : ℝ) ^ 100 * (w : ℝ) ^ 100 := by
                refine mul_le_mul ?_ hwm1_100 (by positivity) (by positivity)
                refine mul_le_mul ?_ hqo100 (by positivity) (by positivity)
                refine mul_le_mul ?_ hqf100 (by positivity) (by positivity)
                refine mul_le_mul ?_ hq010 (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left hg50 (by positivity)
            _ = (2 ^ 110 * C ^ 100 * (M : ℝ) ^ 300) * (((w : ℝ) ^ (2 * e_w)) ^ 10 * (w : ℝ) ^ 100) := by
                  ring
            _ = (2 ^ 110 * C ^ 100 * (M : ℝ) ^ 300) * (w : ℝ) ^ (20 * e_w + 100) := by
                  rw [← pow_mul, ← pow_add]; congr 2; ring
        have hgap := le_of_mul_le_mul_right hcomb (pow_pos hw_rpos _)
        have hw_2ew_le : (w : ℝ) ^ (2 * e_w) ≤ C_big := by
          calc (w : ℝ) ^ (2 * e_w) ≤ (w : ℝ) ^ (176 * e_w - 2) :=
                pow_le_pow_right₀ hw_ge1 (by omega)
            _ ≤ 2 ^ 110 * C ^ 100 * (M : ℝ) ^ 300 := hgap
            _ ≤ C_big := hC_jrb
        have hq0_le : (q₀ : ℝ) < 2 * C_big := by
          calc (q₀ : ℝ) < 2 * (w : ℝ) ^ (2 * e_w) := by exact_mod_cast hq0_lt_w
            _ ≤ 2 * C_big := mul_le_mul_of_nonneg_left hw_2ew_le (by norm_num)
        have hC_le_C3 : C_big ≤ C_big ^ 3 := le_self_pow₀ hC_big_ge1 (by decide)
        calc (radical P.index : ℝ) = (q₀ : ℝ) * (q_f : ℝ) * (q_o : ℝ) := by rw [hrad_eq]; push_cast; ring
          _ ≤ (2 * C_big) * (M : ℝ) * (M : ℝ) :=
                mul_le_mul (mul_le_mul hq0_le.le (Nat.cast_le.mpr hqf_le_M) (by positivity) (by positivity))
                  (Nat.cast_le.mpr hqo_lt_M.le) (by positivity) (by positivity)
          _ = 2 * (M : ℝ) ^ 2 * C_big := by ring
          _ ≤ 2 * (M : ℝ) ^ 2 * C_big ^ 3 :=
                mul_le_mul_of_nonneg_left hC_le_C3 (by positivity)
          _ < 2 * (M : ℝ) ^ 2 * C_big ^ 3 + 1 := by linarith

/-- **[Theorem A Corollary — Defeat of Constant-Term & Univariate Obstructions]**:
Defeats `jointRadicalBound_blackbox_adversarial_vanishing` (`∏ i, (27 * X i - 1)`):
1. If `P₃ : MvPolynomial (Fin 3) ℚ` has `P₃.coeff 0 ≠ 0`, then any OPN vanishing point of `P₃`
   forces some coordinate `≤ Q₀`, hence is eliminated by `Theorem A` (`0 Poly` for `e₀ ≠ 2 ∨ i_fix = i₀`,
   `Fin 2` reduction for ALL `e₀ ≥ 1`).
2. If any univariate nonzero `f : Polynomial ℚ` vanishes at some coordinate `1 / q_i^(2e_i+1)`
   (in particular `27 * X_i - 1 = 0`, i.e., `1 / q_i^(2e_i+1) = 1 / 27` from
   `jointRadicalBound_blackbox_adversarial_vanishing`), then `q_i^(2e_i+1) ≤ f.roots.toFinset.sup Rat.den`,
   hence is eliminated by `Theorem A`! -/
theorem lock_c_omega_three_const_coeff_or_univariate_elim
    (hJ : JointRadicalBoundStmt)
    (P₃ : MvPolynomial (Fin 3) ℚ) (f : Polynomial ℚ) :
    (P₃.coeff 0 ≠ 0 →
      ∃ M₀ : ℕ,
        (∀ (q e : Fin 3 → ℕ), (∀ i, 0 < q i) →
          MvPolynomial.aeval (fun i ↦ (1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) P₃ = 0 →
          ∃ i : Fin 3, q i ^ (2 * e i + 1) ≤ M₀) ∧
        (∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (B₂ : ℕ), Poly₂ ≠ 0 ∧
          ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            P.α = 1 →
            ∀ (q : Fin 3 → ℕ),
              Function.Injective q →
              (∀ i, q i ∈ P.index.primeFactors) →
              P.index.primeFactors = {q 0, q 1, q 2} →
              ∀ (i₀ : Fin 3),
                P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))) →
                MvPolynomial.aeval
                  (fun i ↦ (1 : ℚ) / (q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)) P₃ = 0 →
                (∀ w ∈ P.m.primeFactors, w ≠ q i₀ →
                  q i₀ ∣ σ 1 (w ^ (2 * P.m.factorization w)) →
                  let e₀ := P.m.factorization (q i₀)
                  let g := eulerGeneratorCofactor P (q i₀)
                  let G := Nat.gcd (g * (q i₀ - 1) - 1) (q i₀ ^ (2 * e₀ + 1))
                  MvPolynomial.aeval
                    ![(((g * (q i₀ - 1) - 1) / G : ℕ) : ℚ) /
                        (((2 * g * (q i₀ - 1) * P.s * P.v ^ 2) / G : ℕ) : ℚ),
                      (1 : ℚ) / (w : ℚ) ^ (2 * P.m.factorization w + 1)] Poly₂ ≠ 0) →
                n < B₂)) ∧
    (f ≠ 0 →
      ∃ M_f : ℕ,
        (∀ (x_nat : ℕ), 0 < x_nat → f.eval ((1 : ℚ) / (x_nat : ℚ)) = 0 → x_nat ≤ M_f) ∧
        (∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (B₂ : ℕ), Poly₂ ≠ 0 ∧
          ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            P.α = 1 →
            ∀ (q : Fin 3 → ℕ),
              Function.Injective q →
              (∀ i, q i ∈ P.index.primeFactors) →
              P.index.primeFactors = {q 0, q 1, q 2} →
              ∀ (i₀ : Fin 3),
                P.p ∣ σ 1 (q i₀ ^ (2 * P.m.factorization (q i₀))) →
                (∃ i : Fin 3, f.eval ((1 : ℚ) / (q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)) = 0) →
                (∀ w ∈ P.m.primeFactors, w ≠ q i₀ →
                  q i₀ ∣ σ 1 (w ^ (2 * P.m.factorization w)) →
                  let e₀ := P.m.factorization (q i₀)
                  let g := eulerGeneratorCofactor P (q i₀)
                  let G := Nat.gcd (g * (q i₀ - 1) - 1) (q i₀ ^ (2 * e₀ + 1))
                  MvPolynomial.aeval
                    ![(((g * (q i₀ - 1) - 1) / G : ℕ) : ℚ) /
                        (((2 * g * (q i₀ - 1) * P.s * P.v ^ 2) / G : ℕ) : ℚ),
                      (1 : ℚ) / (w : ℚ) ^ (2 * P.m.factorization w + 1)] Poly₂ ≠ 0) →
                n < B₂)) := by
  classical
  constructor
  · intro h0
    obtain ⟨Q₀, hQ₀_ge1, hQ₀⟩ := mvPolynomial_aeval_ne_zero_of_constantCoeff_ne_zero P₃ h0
    have hcoord : ∀ (q e : Fin 3 → ℕ), (∀ i, 0 < q i) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) P₃ = 0 →
        ∃ i : Fin 3, q i ^ (2 * e i + 1) ≤ Q₀ := by
      intro q e hq_pos hvan
      by_contra hno
      push Not at hno
      refine hQ₀ (fun i ↦ (1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1)) (fun i ↦ ?_) hvan
      refine ⟨by positivity, ?_⟩
      have hQ0_pos : (0 : ℚ) < (Q₀ : ℚ) := Nat.cast_pos.mpr (by omega)
      have hle : (Q₀ : ℚ) ≤ (q i : ℚ) ^ (2 * e i + 1) := by
        have := (hno i).le
        exact_mod_cast this
      exact one_div_le_one_div_of_le hQ0_pos hle
    obtain ⟨Poly₂, B₂, hPoly₂_ne, hB₂⟩ := (lock_c_omega_three_coord_fixed_elim hJ Q₀).2
    refine ⟨Q₀, hcoord, Poly₂, B₂, hPoly₂_ne,
      fun n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ hp_dvd hvan hnv ↦ ?_⟩
    obtain ⟨i_fix, hfix⟩ := hcoord q (fun i ↦ P.m.factorization (q i))
      (fun i ↦ (Nat.prime_of_mem_primeFactors (hq_mem i)).pos) hvan
    exact hB₂ n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i_fix hp_dvd hfix hnv
  · intro hf_ne
    let M_f : ℕ := f.roots.toFinset.sup Rat.den
    have hroot_le : ∀ (x_nat : ℕ), 0 < x_nat → f.eval ((1 : ℚ) / (x_nat : ℚ)) = 0 → x_nat ≤ M_f := by
      intro x_nat hx hrt
      have hmem : ((1 : ℚ) / (x_nat : ℚ)) ∈ f.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr hrt)
      have hden : ((1 : ℚ) / (x_nat : ℚ)).den = x_nat := by
        have hx_ne : (x_nat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
        have h1 : ((1 : ℚ) / (x_nat : ℚ)).num / (((1 : ℚ) / (x_nat : ℚ)).den : ℚ) = 1 / (x_nat : ℚ) :=
          Rat.num_div_den _
        have hpos : 0 < ((1 : ℚ) / (x_nat : ℚ)) := by positivity
        have hnum_pos : 0 < ((1 : ℚ) / (x_nat : ℚ)).num := Rat.num_pos.mpr hpos
        have hcross_q : ((x_nat * ((1 : ℚ) / (x_nat : ℚ)).num.natAbs : ℕ) : ℚ) =
            ((((1 : ℚ) / (x_nat : ℚ)).den : ℕ) : ℚ) := by
          have hnum_eq : (((1 : ℚ) / (x_nat : ℚ)).num : ℚ) = (((1 : ℚ) / (x_nat : ℚ)).num.natAbs : ℚ) := by
            have h : (((1 : ℚ) / (x_nat : ℚ)).num.natAbs : ℤ) = ((1 : ℚ) / (x_nat : ℚ)).num :=
              Int.natAbs_of_nonneg hnum_pos.le
            conv_lhs => rw [← h]
            rw [Int.cast_natCast]
          rw [hnum_eq] at h1
          have hden_ne : (((1 : ℚ) / (x_nat : ℚ)).den : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr ((1 : ℚ) / (x_nat : ℚ)).den_nz
          push_cast; field_simp [hx_ne, hden_ne] at h1; linarith
        have hcross : x_nat * ((1 : ℚ) / (x_nat : ℚ)).num.natAbs = ((1 : ℚ) / (x_nat : ℚ)).den :=
          Nat.cast_injective hcross_q
        have hred := ((1 : ℚ) / (x_nat : ℚ)).reduced
        have hnum1 : ((1 : ℚ) / (x_nat : ℚ)).num.natAbs = 1 := by
          have hdvd : ((1 : ℚ) / (x_nat : ℚ)).num.natAbs ∣ ((1 : ℚ) / (x_nat : ℚ)).den :=
            ⟨x_nat, by rw [← hcross, mul_comm]⟩
          exact Nat.eq_one_of_dvd_one (by rw [← hred.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
        rw [hnum1, mul_one] at hcross
        exact hcross.symm
      rw [← hden]
      exact Finset.le_sup (f := Rat.den) hmem
    obtain ⟨Poly₂, B₂, hPoly₂_ne, hB₂⟩ := (lock_c_omega_three_coord_fixed_elim hJ M_f).2
    refine ⟨M_f, hroot_le, Poly₂, B₂, hPoly₂_ne,
      fun n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ hp_dvd hex hnv ↦ ?_⟩
    rcases hex with ⟨i_fix, hrt⟩
    have hX_pos : 0 < q i_fix ^ (2 * P.m.factorization (q i_fix) + 1) :=
      pow_pos (Nat.prime_of_mem_primeFactors (hq_mem i_fix)).pos _
    have hfix : q i_fix ^ (2 * P.m.factorization (q i_fix) + 1) ≤ M_f :=
      hroot_le _ hX_pos (by simpa only [Nat.cast_pow] using hrt)
    exact hB₂ n hodd hperf P hα1 q hq_inj hq_mem hpf i₀ i_fix hp_dvd hfix hnv

/-! ### Block 3B — Forced `Φ₃` Hypersurface Escape (`Theorem D`, `0 Poly`) -/

/-- Pure `ℕ` fact: `9 ∤ x ^ 2 + x + 1` for every `x : ℕ`. -/
private theorem not_nine_dvd_phi3_pvd (x : ℕ) : ¬ 9 ∣ x ^ 2 + x + 1 := by
  intro hd
  set r : ℕ := x % 9
  set k : ℕ := x / 9
  have hr : r < 9 := Nat.mod_lt x (by decide)
  have hx : x = 9 * k + r := (Nat.div_add_mod x 9).symm
  have hre : x ^ 2 + x + 1 = 9 * (9 * k ^ 2 + 2 * k * r + k) + (r ^ 2 + r + 1) := by
    rw [hx]; ring
  rw [hre] at hd
  have h9 : 9 ∣ r ^ 2 + r + 1 := (Nat.dvd_add_right (dvd_mul_right 9 _)).mp hd
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h <;> rw [h] at h9 <;> norm_num at h9

/-- Integrality and exponent descent on the `Φ₃` hypersurface:
from `1 / q_i^(2 e_i + 1) = 1 / t^3` and `1 / q_j^(2 e_j + 1) = 1 / (t^2 + t + 1)^3` (`0 < t`),
deduce `t = T ∈ ℕ`, `T = q_i ^ m` (`3 * m = 2 * e_i + 1`, `Odd m`), and `T ^ 2 + T + 1 = q_j ^ k`
(`3 * k = 2 * e_j + 1`, `Odd k`). -/
private theorem phi3_hypersurface_integrality_pvd {q_i q_j e_i e_j : ℕ}
    (hqi : q_i.Prime) (hqj : q_j.Prime) (_hei : 1 ≤ e_i) (_hej : 1 ≤ e_j)
    {t : ℚ} (ht : 0 < t)
    (heq1 : (1 : ℚ) / (q_i : ℚ) ^ (2 * e_i + 1) = 1 / t ^ 3)
    (heq2 : (1 : ℚ) / (q_j : ℚ) ^ (2 * e_j + 1) = 1 / (t ^ 2 + t + 1) ^ 3) :
    ∃ T m k : ℕ, 1 ≤ m ∧ Odd m ∧ 2 * e_i + 1 = 3 * m ∧ T = q_i ^ m ∧
      1 ≤ k ∧ Odd k ∧ 2 * e_j + 1 = 3 * k ∧ T ^ 2 + T + 1 = q_j ^ k := by
  have ht3_eq : t ^ 3 = ((q_i ^ (2 * e_i + 1) : ℕ) : ℚ) := by
    have hq_ne : ((q_i : ℚ) ^ (2 * e_i + 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hqi.pos.ne')
    have ht_ne : t ^ 3 ≠ 0 := pow_ne_zero 3 ht.ne'
    have h1 : t ^ 3 = (q_i : ℚ) ^ (2 * e_i + 1) := by
      field_simp [hq_ne, ht_ne] at heq1; linarith
    simpa only [Nat.cast_pow] using h1
  have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht
  have hnum_eq : (t.num : ℚ) = (t.num.natAbs : ℚ) := by
    have h : (t.num.natAbs : ℤ) = t.num := Int.natAbs_of_nonneg ht_num_pos.le
    conv_lhs => rw [← h]; rw [Int.cast_natCast]
  have hden_eq1 : t.den = 1 := by
    have h1 : ((t.num.natAbs ^ 3 : ℕ) : ℚ) = ((q_i ^ (2 * e_i + 1) * t.den ^ 3 : ℕ) : ℚ) := by
      have ht_nd : t = (t.num.natAbs : ℚ) / (t.den : ℚ) := by
        rw [← hnum_eq, Rat.num_div_den]
      rw [ht_nd, div_pow] at ht3_eq
      have hdn : (t.den : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr t.den_nz)
      push_cast at ht3_eq ⊢
      field_simp [hdn] at ht3_eq
      linarith
    have hnat : t.num.natAbs ^ 3 = q_i ^ (2 * e_i + 1) * t.den ^ 3 := Nat.cast_injective h1
    have hcop : Nat.Coprime (t.num.natAbs ^ 3) (t.den ^ 3) := t.reduced.pow 3 3
    have hdvd1 : t.den ^ 3 ∣ 1 := by
      have hd : t.den ^ 3 ∣ t.num.natAbs ^ 3 := ⟨q_i ^ (2 * e_i + 1), by rw [hnat, mul_comm]⟩
      rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hd dvd_rfl
    have hpow1 : t.den ^ 3 = 1 := Nat.eq_one_of_dvd_one hdvd1
    have hpos : 0 < t.den := t.pos
    by_contra hne
    have h2 : 2 ≤ t.den := by omega
    have : 8 ≤ t.den ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left h2 3)
    omega
  set T : ℕ := t.num.natAbs
  have ht_eq_T : t = (T : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den t]
    rw [hnum_eq, hden_eq1, Nat.cast_one, div_one]
  have hT3 : T ^ 3 = q_i ^ (2 * e_i + 1) := by
    have hq : ((T ^ 3 : ℕ) : ℚ) = ((q_i ^ (2 * e_i + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_pow, ← ht_eq_T, ht3_eq]
    exact Nat.cast_injective hq
  have hT2_3 : (T ^ 2 + T + 1) ^ 3 = q_j ^ (2 * e_j + 1) := by
    have hq_ne : ((q_j : ℚ) ^ (2 * e_j + 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hqj.pos.ne')
    have hy_pos : (0 : ℚ) < t ^ 2 + t + 1 := by nlinarith
    have hy_ne : (t ^ 2 + t + 1) ^ 3 ≠ 0 := pow_ne_zero 3 hy_pos.ne'
    have h1 : (t ^ 2 + t + 1) ^ 3 = (q_j : ℚ) ^ (2 * e_j + 1) := by
      field_simp [hq_ne, hy_ne] at heq2; linarith
    have hq : (((T ^ 2 + T + 1) ^ 3 : ℕ) : ℚ) = ((q_j ^ (2 * e_j + 1) : ℕ) : ℚ) := by
      push_cast; rwa [← ht_eq_T]
    exact Nat.cast_injective hq
  have hcube_inj : ∀ {a b : ℕ}, a ^ 3 = b ^ 3 → a = b := fun {a b} h ↦ by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd h (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd h.symm (Nat.pow_lt_pow_left hgt (by decide)).ne
  set m : ℕ := T.factorization q_i
  have hm_eq : 3 * m = 2 * e_i + 1 := by
    have hfac := congrArg (fun x ↦ x.factorization q_i) hT3
    rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, hqi.factorization_self, mul_one] at hfac
    exact hfac
  have hT_eq : T = q_i ^ m := by
    refine hcube_inj ?_
    rw [hT3, ← pow_mul, mul_comm m 3, hm_eq]
  set k : ℕ := (T ^ 2 + T + 1).factorization q_j
  have hk_eq : 3 * k = 2 * e_j + 1 := by
    have hfac := congrArg (fun x ↦ x.factorization q_j) hT2_3
    rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, hqj.factorization_self, mul_one] at hfac
    exact hfac
  have hT2_eq : T ^ 2 + T + 1 = q_j ^ k := by
    refine hcube_inj ?_
    rw [hT2_3, ← pow_mul, mul_comm k 3, hk_eq]
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | hod
    · omega
    · exact hod
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | hod
    · omega
    · exact hod
  exact ⟨T, m, k, by omega, hm_odd, hm_eq.symm, hT_eq, by omega, hk_odd, hk_eq.symm, hT2_eq⟩

/-- *abc* bound for Branch 1 (`3 ≤ k`) of Theorem D:
from `T = q_i ^ m` (`3 ≤ T`) and `T ^ 2 + T + 1 = q_j ^ k` (`3 ≤ k`),
deduce `(T : ℝ) ^ 16 < K (1 / 24) ^ 72 * 2 ^ 25`. -/
private theorem phi3_k_ge3_abc_bound_pvd (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q_i q_j T m k : ℕ} (hqi : q_i.Prime) (hqj : q_j.Prime) (hT3 : 3 ≤ T)
    (hT_eq : T = q_i ^ m) (hk3 : 3 ≤ k) (hT2 : T ^ 2 + T + 1 = q_j ^ k) :
    (T : ℝ) ^ 16 < K (1 / 24) ^ 72 * 2 ^ 25 := by
  have hsum : 1 + (T - 1) * q_j ^ k = T ^ 3 := by
    rw [← hT2]; zify [show 1 ≤ T by omega]; ring
  have hB_pos : 0 < (T - 1) * q_j ^ k := Nat.mul_pos (by omega) (pow_pos hqj.pos k)
  have habc := (hABC (1 / 24) (by norm_num)).2 1 ((T - 1) * q_j ^ k) (T ^ 3)
    Nat.one_pos hB_pos hsum (Nat.coprime_one_left _)
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hR_pos : 0 < q_i * (T - 1) * q_j := Nat.mul_pos (Nat.mul_pos hqi.pos (by omega)) hqj.pos
  have hrad_le : radical (1 * ((T - 1) * q_j ^ k) * T ^ 3) ≤ q_i * (T - 1) * q_j := by
    refine radical_le_of_prime_dvd_pvd hR_pos fun p hp hpd ↦ ?_
    rw [one_mul] at hpd
    rcases hp.dvd_mul.mp hpd with h1 | hT3'
    · rcases hp.dvd_mul.mp h1 with hTm1 | hqjk
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hTm1 q_i) q_j
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hqjk) _
    · have hpT : p ∣ T := hp.dvd_of_dvd_pow hT3'
      rw [hT_eq] at hpT
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpT) _) q_j
  have hqi_le_T : q_i ≤ T := by
    rw [hT_eq]
    have hm1 : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hT_eq; omega
    exact Nat.le_self_pow (by omega) q_i
  have hqj3_lt : q_j ^ 3 < 2 * T ^ 2 := by
    have h1 : q_j ^ 3 ≤ T ^ 2 + T + 1 := hT2 ▸ Nat.pow_le_pow_right hqj.pos hk3
    have h2 : T ^ 2 + T + 1 < 2 * T ^ 2 := by nlinarith
    omega
  have hR3_lt : (q_i * (T - 1) * q_j) ^ 3 < 2 * T ^ 8 := by
    have h1 : q_i * (T - 1) ≤ T ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hqi_le_T (Nat.sub_le T 1)
    calc (q_i * (T - 1) * q_j) ^ 3 = (q_i * (T - 1)) ^ 3 * q_j ^ 3 := by ring
      _ < (T ^ 2) ^ 3 * (2 * T ^ 2) :=
            Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left h1 3) hqj3_lt (pow_pos (by omega : 0 < T ^ 2) 3)
      _ = 2 * T ^ 8 := by ring
  have hrad_r : (radical (1 * ((T - 1) * q_j ^ k) * T ^ 3) : ℝ) ^ (1 + (1 : ℝ) / 24) ≤
      ((q_i * (T - 1) * q_j : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le) (by norm_num)
  have hT3_lt : ((T ^ 3 : ℕ) : ℝ) < K (1 / 24) * ((q_i * (T - 1) * q_j : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24) :=
    lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrad_r hK_pos.le)
  have hpow72 := pow_lt_pow_left₀ hT3_lt (Nat.cast_nonneg _) (by decide : 72 ≠ 0)
  have hrpow72 : (((q_i * (T - 1) * q_j : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 72 =
      (((q_i * (T - 1) * q_j : ℕ) : ℝ) ^ 3) ^ 25 := by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      show (1 + (1 : ℝ) / 24) * (72 : ℕ) = (75 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  have hR3_r : ((q_i * (T - 1) * q_j : ℕ) : ℝ) ^ 3 < 2 * (T : ℝ) ^ 8 := by exact_mod_cast hR3_lt
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomb : (T : ℝ) ^ 16 * (T : ℝ) ^ 200 < (K (1 / 24) ^ 72 * 2 ^ 25) * (T : ℝ) ^ 200 := by
    calc (T : ℝ) ^ 16 * (T : ℝ) ^ 200 = ((T ^ 3 : ℕ) : ℝ) ^ 72 := by push_cast; ring
      _ < K (1 / 24) ^ 72 * (((q_i * (T - 1) * q_j : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 72 := by
            rwa [mul_pow] at hpow72
      _ = K (1 / 24) ^ 72 * (((q_i * (T - 1) * q_j : ℕ) : ℝ) ^ 3) ^ 25 := by rw [hrpow72]
      _ < K (1 / 24) ^ 72 * (2 * (T : ℝ) ^ 8) ^ 25 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR3_r (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 24) ^ 72 * 2 ^ 25) * (T : ℝ) ^ 200 := by ring
  exact lt_of_mul_lt_mul_right hcomb (pow_nonneg hT_rpos.le 200)

/-- Shared `b = 1` radical bound for Theorem D (used in both `q₀ = q_i` and `q₀ ∉ d.primeFactors`):
when `q_j ^ 2 + q_j + 1 = q_i ^ a * q_l` (`a ≤ 1`, `a = 1 → q_i = 3`, `13 ≤ q_j`, `q_i < q_j`, `q_l ≠ q₀`),
`radical P.index` is bounded by `max (max (max (K (1 / 24)) 1 ^ 18) ((max (K (1 / 24)) 1 ^ 5) ^ 3)) 2380`. -/
private theorem phi3_b_eq1_ql_bound_pvd (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q_i q_j q_l q₀ a : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hpf_set : P.index.primeFactors = {q_i, q_j, q_l})
    (hij : q_i ≠ q_j) (hil : q_i ≠ q_l) (hjl : q_j ≠ q_l)
    (hqi_lt : q_i < q_j) (hqj_ge13 : 13 ≤ q_j)
    (ha_le1 : a ≤ 1) (ha1_qi3 : a = 1 → q_i = 3)
    (heq : q_j ^ 2 + q_j + 1 = q_i ^ a * q_l)
    (hq₀_m : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hql_ne_q0 : q_l ≠ q₀) :
    (radical P.index : ℝ) <
      max (max ((max (K (1 / 24)) 1) ^ 18) (((max (K (1 / 24)) 1) ^ 5) ^ 3)) 2380 := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
  have hqi_d : q_i ∈ P.index.primeFactors := by rw [hpf_set]; simp
  have hqj_d : q_j ∈ P.index.primeFactors := by rw [hpf_set]; simp
  have hql_d : q_l ∈ P.index.primeFactors := by rw [hpf_set]; simp
  have hqi_p : q_i.Prime := Nat.prime_of_mem_primeFactors hqi_d
  have hqj_p : q_j.Prime := Nat.prime_of_mem_primeFactors hqj_d
  have hql_p : q_l.Prime := Nat.prime_of_mem_primeFactors hql_d
  have hql_m : q_l ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hql_p, hql_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hql_d) hd_dvd_m2), hm_pos.ne'⟩
  have hel_ge1 : 1 ≤ P.m.factorization q_l :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization P.m ▸ hql_m))
  have hω3 : omega P.index = 3 := by
    unfold omega
    rw [hpf_set, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hjl]
    · simp [hij, hil]
  have hrad_eq : radical P.index = q_i * q_j * q_l := by
    unfold radical
    rw [hpf_set, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
    · ring
    · simp [hjl]
    · simp [hij, hil]
  have hqia_le3 : q_i ^ a ≤ 3 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · simp
    · rw [pow_one, ha1_qi3 rfl]
  have hqj_lt_ql : q_j < q_l := by
    have h1 : 3 * q_j < q_j ^ 2 + q_j + 1 := by nlinarith
    have h2 : q_i ^ a * q_l ≤ 3 * q_l := Nat.mul_le_mul_right q_l hqia_le3
    omega
  have hqi_lt_ql : q_i < q_l := lt_trans hqi_lt hqj_lt_ql
  have hrad_lt_ql3 : radical P.index < q_l ^ 3 := by
    rw [hrad_eq]
    have h1 : q_i * q_j < q_l * q_l := Nat.mul_lt_mul'' hqi_lt_ql hqj_lt_ql
    calc q_i * q_j * q_l < q_l * q_l * q_l := Nat.mul_lt_mul_of_pos_right h1 hql_p.pos
      _ = q_l ^ 3 := by ring
  by_cases hel2 : 2 ≤ P.m.factorization q_l
  · -- `2 ≤ e_l`: `T12.1` (`alpha_one_non_max_prime_large_exp_effective_abc`)!
    have hqm_max : ∀ r ∈ P.index.primeFactors, r ≤ q_l := by
      intro r hr; rw [hpf_set] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> omega
    have hres := (alpha_one_non_max_prime_large_exp_effective_abc K hABC n 3 hodd hperf P hα1
      (by decide) hω3 q₀ hq₀_m hp_dvd q_l hql_d hqm_max hql_ne_q0 (by omega)).2 rfl
    have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
    have hql_lt : (q_l : ℝ) < (max (K (1 / 24)) 1) ^ 6 := by
      calc (q_l : ℝ) ≤ (q_l : ℝ) ^ 5 := le_self_pow₀ (by exact_mod_cast hql_p.one_le) (by decide)
        _ < K (1 / 24) ^ 6 := hres.1
        _ ≤ (max (K (1 / 24)) 1) ^ 6 := pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 6
    have hrad_r : (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 18 := by
      calc (radical P.index : ℝ) < (q_l : ℝ) ^ 3 := by exact_mod_cast hrad_lt_ql3
        _ < ((max (K (1 / 24)) 1) ^ 6) ^ 3 := pow_lt_pow_left₀ hql_lt (Nat.cast_nonneg _) (by decide)
        _ = (max (K (1 / 24)) 1) ^ 18 := by ring
    exact lt_of_lt_of_le hrad_r (le_trans (le_max_left _ _) (le_max_left _ _))
  · -- `e_l = 1`: `q_l ^ 2 + q_l + 1 = σ 1 (q_l ^ 2) = q_i ^ ci * q_j ^ cj`.
    have hel1 : P.m.factorization q_l = 1 := by omega
    have hσql_dvd : σ 1 (q_l ^ 2) ∣ P.index := by
      obtain ⟨q₀', hq₀'_m, hp_dvd', hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      have heq0 : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
      rw [← heq0] at hrest
      have h := hrest.2.2.2.1 q_l hql_m hql_ne_q0
      rwa [hel1, mul_one] at h
    have hσql_eq : σ 1 (q_l ^ 2) = q_l ^ 2 + q_l + 1 := by
      rw [sigma_one_prime_pow hql_p]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
    have hσql_ndvd : ¬ q_l ∣ σ 1 (q_l ^ 2) := fun h ↦ by
      have h1 := Nat.dvd_iff_mod_eq_zero.mp h
      rw [sigma_prime_pow_mod_self_pvd hql_p] at h1; omega
    have hσql_fac := dvd_index_avoid_prime_factor_pvd (p₁ := q_i) (p₂ := q_j) (p₃ := q_l) P
      hpf_set hij (by rw [hσql_eq]; positivity) hσql_dvd hσql_ndvd
    rw [hσql_eq] at hσql_fac
    set ci : ℕ := (q_l ^ 2 + q_l + 1).factorization q_i
    set cj : ℕ := (q_l ^ 2 + q_l + 1).factorization q_j
    by_cases hcj0 : cj = 0
    · -- `cj = 0`: `q_l ^ 2 + q_l + 1 = q_i ^ ci` ⇒ `sector2_phi3_prime_pow_n24_abc`!
      have heq_l : q_l ^ 2 + q_l + 1 = q_i ^ ci := by
        have h := hσql_fac.1; rw [hcj0, pow_zero, mul_one] at h; exact h
      have hql_lt := sector2_phi3_prime_pow_n24_abc K hABC hql_p hqi_p hqi_lt_ql heq_l
      have hrad_r : (radical P.index : ℝ) < ((max (K (1 / 24)) 1) ^ 5) ^ 3 := by
        calc (radical P.index : ℝ) < (q_l : ℝ) ^ 3 := by exact_mod_cast hrad_lt_ql3
          _ < ((max (K (1 / 24)) 1) ^ 5) ^ 3 := pow_lt_pow_left₀ hql_lt (Nat.cast_nonneg _) (by decide)
      exact lt_of_lt_of_le hrad_r (le_trans (le_max_right _ _) (le_max_left _ _))
    · -- `1 ≤ cj`: `q_j ∣ q_l ^ 2 + q_l + 1`!
      have hqj_dvd : q_j ∣ q_l ^ 2 + q_l + 1 := by
        rw [hσql_fac.1]
        exact dvd_mul_of_dvd_right (dvd_pow_self q_j hcj0) _
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · -- `a = 0`: `q_l = q_j ^ 2 + q_j + 1` ⇒ `q_j ∣ 3`, impossible (`13 ≤ q_j`).
        rw [pow_zero, one_mul] at heq
        have hre : q_l ^ 2 + q_l + 1 = q_j * (q_j ^ 3 + 2 * q_j ^ 2 + 4 * q_j + 3) + 3 := by
          rw [← heq]; ring
        rw [hre] at hqj_dvd
        have h3 : q_j ∣ 3 := (Nat.dvd_add_right (dvd_mul_right q_j _)).mp hqj_dvd
        have := Nat.le_of_dvd (by decide) h3
        omega
      · -- `a = 1`: `q_i = 3`, `3 * q_l = q_j ^ 2 + q_j + 1` ⇒ `q_j ∣ 13` ⇒ `q_j = 13, q_l = 61, rad = 2379`.
        have hqi3 : q_i = 3 := ha1_qi3 rfl
        rw [hqi3, pow_one] at heq
        have hqj_dvd9 : q_j ∣ 9 * (q_l ^ 2 + q_l + 1) := dvd_mul_of_dvd_right hqj_dvd 9
        have hre : 9 * (q_l ^ 2 + q_l + 1) =
            q_j * (q_j ^ 3 + 2 * q_j ^ 2 + 6 * q_j + 5) + 13 := by
          have hsq : 9 * (q_l ^ 2 + q_l + 1) = (3 * q_l) ^ 2 + 3 * (3 * q_l) + 9 := by ring
          rw [hsq, ← heq]; ring
        rw [hre] at hqj_dvd9
        have h13 : q_j ∣ 13 := (Nat.dvd_add_right (dvd_mul_right q_j _)).mp hqj_dvd9
        have hqj13 : q_j = 13 := le_antisymm (Nat.le_of_dvd (by decide) h13) hqj_ge13
        have hql61 : q_l = 61 := by rw [hqj13] at heq; omega
        have hrad2379 : radical P.index = 2379 := by rw [hrad_eq, hqi3, hqj13, hql61]
        have hrad_r : (radical P.index : ℝ) < 2380 := by rw [hrad2379]; norm_num
        exact lt_of_lt_of_le hrad_r (le_max_right _ _)

/-- Helper for Theorem D Branch `q₀ = q_i = 3, 5 ≤ m, q_j ^ 2 + q_j + 1 = 3 * q_l ^ 2`:
deduces `1 + 3 ^ m = 4 * P.v ^ 2` and applies `EffectiveABC` at `ε = 1 / 4` to bound `radical P.index`. -/
private theorem phi3_k1_a1_b2_qi_gen_rad_pvd (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q_j q_l m : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hpf_set : P.index.primeFactors = {3, q_j, q_l})
    (h3_m : 3 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)))
    (hm5 : 5 ≤ m) (hei_eq : 2 * P.m.factorization 3 + 1 = 3 * m)
    (hqj_eq : (3 ^ m) ^ 2 + 3 ^ m + 1 = q_j)
    (hql_eq : q_j ^ 2 + q_j + 1 = 3 * q_l ^ 2) :
    (radical P.index : ℝ) < 3 * ((4 * (K (1 / 4) ^ 4 * 6 ^ 5) ^ 2) ^ 2 +
      4 * (K (1 / 4) ^ 4 * 6 ^ 5) ^ 2 + 1) ^ 2 := by
  set T : ℕ := 3 ^ m
  have hT_ge243 : 243 ≤ T := le_trans (by decide : 243 ≤ 3 ^ 5) (Nat.pow_le_pow_right (by decide) hm5)
  have hqj_gt_T : T < q_j := by rw [← hqj_eq]; nlinarith
  have hql_gt_T : T < q_l := by
    have h1 : 3 * T ^ 2 < 3 * q_l ^ 2 := by rw [← hql_eq, ← hqj_eq]; nlinarith
    have h2 : T ^ 2 < q_l ^ 2 := Nat.lt_of_mul_lt_mul_left h1
    nlinarith
  have hql_lt_qj : q_l < q_j := by
    have h1 : 3 * q_l ^ 2 < 3 * q_j ^ 2 := by rw [← hql_eq]; nlinarith
    have h2 : q_l ^ 2 < q_j ^ 2 := Nat.lt_of_mul_lt_mul_left h1
    nlinarith
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 3 h3_m hp_dvd
  set g : ℕ := eulerGeneratorCofactor P 3
  have hg_pos : 0 < g := hstruct.1
  have hpg_eq : P.p * g = σ 1 (3 ^ (2 * P.m.factorization 3)) := hstruct.2.1
  have hT_odd : Odd T := Odd.pow ⟨1, rfl⟩
  have h2_dvd_Tm1 : 2 ∣ T - 1 := by rcases hT_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hqj_T : T ^ 2 + T + 1 = q_j := hqj_eq
  have hσ3_eq : σ 1 (3 ^ (2 * P.m.factorization 3)) = ((T - 1) / 2) * q_j := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow (by decide : Nat.Prime 3) (2 * P.m.factorization 3)
    have hT3_eq : 3 ^ (2 * P.m.factorization 3 + 1) = T ^ 3 := by
      dsimp only [T]; rw [hei_eq, mul_comm 3 m, pow_mul]
    rw [hT3_eq] at hgeom
    have h1 : 2 * σ 1 (3 ^ (2 * P.m.factorization 3)) = T ^ 3 - 1 := by
      clear * - hgeom; omega
    have hT3_ge1 : 1 ≤ T ^ 3 := Nat.one_le_pow 3 T (by clear * - hT_ge243; omega)
    have h2 : T ^ 3 - 1 = (T - 1) * q_j := by
      rw [← hqj_T]
      zify [show 1 ≤ T by clear * - hT_ge243; omega, hT3_ge1]
      ring
    have h3 : 2 * (((T - 1) / 2) * q_j) = (T - 1) * q_j := by
      rw [← mul_assoc, Nat.mul_div_cancel' h2_dvd_Tm1]
    clear * - h1 h2 h3; omega
  rw [hσ3_eq] at hpg_eq
  -- Since `P.p` is coprime to `P.m` (`P.p ∤ q_j`), `P.p ∣ (T - 1) / 2`, so `(T - 1) / 2 = h * P.p` and `g = h * q_j`.
  have hp_ndvd_qj : ¬ P.p ∣ q_j := by
    intro hd
    have hqj_d : q_j ∈ P.index.primeFactors := by rw [hpf_set]; simp
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
    have hp_m : P.p ∣ P.m := P.hp_prime.dvd_of_dvd_pow (dvd_trans (dvd_trans hd (Nat.dvd_of_mem_primeFactors hqj_d)) hd_dvd_m2)
    exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_m)
  have hp_dvd_half : P.p ∣ (T - 1) / 2 :=
    (P.hp_prime.dvd_mul.mp ⟨g, hpg_eq.symm⟩).resolve_right hp_ndvd_qj
  rcases hp_dvd_half with ⟨h, hh⟩
  have hg_eq_hqj : g = h * q_j := by
    have h1 : P.p * g = P.p * (h * q_j) := by rw [hpg_eq, hh]; ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos h1
  have hh_eq1 : h = 1 := by
    by_contra hne1
    have hh_pos : 0 < h := by
      by_contra h0; have hz : h = 0 := by omega
      rw [hz, zero_mul] at hg_eq_hqj; omega
    have hh_ge2 : 2 ≤ h := by omega
    obtain ⟨r, hr_p, hr_dvd_h⟩ := Nat.exists_prime_and_dvd (by omega : h ≠ 1)
    have hr_dvd_g : r ∣ g := dvd_trans hr_dvd_h ⟨q_j, hg_eq_hqj⟩
    have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
    have hr_mem : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd_g hstruct.2.2.2.2.2.1, hd_pos.ne'⟩
    rw [hpf_set] at hr_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    have hr_le_h : r ≤ h := Nat.le_of_dvd hh_pos hr_dvd_h
    have hh_lt_T : h < T := by
      have h1 : h ≤ P.p * h := Nat.le_mul_of_pos_left h P.hp_prime.pos
      have h2 : (T - 1) / 2 < T := Nat.div_lt_of_lt_mul (by omega)
      omega
    rcases hr_mem with rfl | rfl | rfl
    · exact (by decide : ¬ (3 : ℕ) ∣ 1)
        (by rw [← hstruct.2.2.2.1.gcd_eq_one]; exact Nat.dvd_gcd hr_dvd_g dvd_rfl)
    · omega
    · omega
  have h2p_eq : 2 * P.p = T - 1 := by
    rw [hh_eq1, mul_one] at hh
    rw [← hh, Nat.mul_div_cancel' h2_dvd_Tm1]
  -- From `P.p + 1 = 2 * P.s * P.v ^ 2`, we get `1 + T = 4 * P.s * P.v ^ 2`, and `P.s = 1`.
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime 1] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add] at h
    omega
  have h1T_eq : 1 + T = 4 * P.s * P.v ^ 2 := by
    have h4 : 4 * P.s * P.v ^ 2 = 2 * (2 * P.s * P.v ^ 2) := by ring
    clear * - h2p_eq hp1_eq hT_ge243 h4; omega
  have hs_eq1 : P.s = 1 := by
    by_contra hne1
    obtain ⟨r, hr_p, hr_dvd_s⟩ := Nat.exists_prime_and_dvd hne1
    have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
    have hr_mem : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd_s (dvd_mul_right P.s (P.u ^ 2)), hd_pos.ne'⟩
    rw [hpf_set] at hr_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    have hr_dvd_1T : r ∣ 1 + T := dvd_trans hr_dvd_s ⟨4 * P.v ^ 2, by linarith⟩
    have hr_le : 4 * r ≤ 1 + T := by
      have h1 : 4 * r ≤ 4 * P.s := Nat.mul_le_mul_left 4 (Nat.le_of_dvd P.hs_pos hr_dvd_s)
      have h2 : 4 * P.s ≤ 4 * P.s * P.v ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos P.hv_pos 2)
      omega
    rcases hr_mem with rfl | rfl | rfl
    · have h3T : 3 ∣ T := dvd_pow_self 3 (by omega)
      have h31 : 3 ∣ 1 := (Nat.dvd_add_left h3T).mp hr_dvd_1T
      exact (by decide : ¬ 3 ∣ 1) h31
    · omega
    · omega
  rw [hs_eq1, mul_one] at h1T_eq
  -- Apply `EffectiveABC` at `ε = 1 / 4` on `1 + 3 ^ m = 4 * P.v ^ 2`!
  have habc := (hABC (1 / 4) (by norm_num)).2 1 T (4 * P.v ^ 2)
    Nat.one_pos (by omega) h1T_eq (Nat.coprime_one_left T)
  have hK_pos : 0 < K (1 / 4) := (hABC (1 / 4) (by norm_num)).1
  have hrad_le : radical (1 * T * (4 * P.v ^ 2)) ≤ 6 * P.v := by
    refine radical_le_of_prime_dvd_pvd (Nat.mul_pos (by decide) P.hv_pos) fun p hp hpd ↦ ?_
    rw [one_mul] at hpd
    rcases hp.dvd_mul.mp hpd with hpT | h4v2
    · exact dvd_mul_of_dvd_left (dvd_trans (hp.dvd_of_dvd_pow hpT) (by decide : 3 ∣ 6)) P.v
    · rcases hp.dvd_mul.mp h4v2 with hp4 | hpv2
      · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by exact hp4)
        exact dvd_mul_of_dvd_left (dvd_trans hp2 (by decide : 2 ∣ 6)) P.v
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpv2) 6
  have hrad_r : (radical (1 * T * (4 * P.v ^ 2)) : ℝ) ^ (1 + (1 : ℝ) / 4) ≤
      (6 * (P.v : ℝ)) ^ (1 + (1 : ℝ) / 4) := by
    have hc : (radical (1 * T * (4 * P.v ^ 2)) : ℝ) ≤ 6 * (P.v : ℝ) := by exact_mod_cast hrad_le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hc (by norm_num)
  have h4v2_lt : 4 * (P.v : ℝ) ^ 2 < K (1 / 4) * (6 * (P.v : ℝ)) ^ (1 + (1 : ℝ) / 4) := by
    have h1 := lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrad_r hK_pos.le)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using h1
  have hpow4 := pow_lt_pow_left₀ h4v2_lt (by positivity) (by decide : 4 ≠ 0)
  have hv_rpos : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
  have hv3_lt : (P.v : ℝ) ^ 3 < K (1 / 4) ^ 4 * 6 ^ 5 := by
    have hrhs : (K (1 / 4) * (6 * (P.v : ℝ)) ^ (1 + (1 : ℝ) / 4)) ^ 4 =
        (K (1 / 4) ^ 4 * 6 ^ 5) * (P.v : ℝ) ^ 5 := by
      rw [mul_pow, ← Real.rpow_natCast ((6 * (P.v : ℝ)) ^ _), ← Real.rpow_mul (by positivity),
        show (1 + (1 : ℝ) / 4) * (4 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    rw [hrhs] at hpow4
    have hlhs : (P.v : ℝ) ^ 3 * (P.v : ℝ) ^ 5 ≤ (4 * (P.v : ℝ) ^ 2) ^ 4 := by
      have : (4 * (P.v : ℝ) ^ 2) ^ 4 = 256 * ((P.v : ℝ) ^ 3 * (P.v : ℝ) ^ 5) := by ring
      rw [this]; nlinarith [pow_pos hv_rpos 3, pow_pos hv_rpos 5]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs hpow4) (pow_nonneg hv_rpos.le 5)
  have hv_lt : (P.v : ℝ) < K (1 / 4) ^ 4 * 6 ^ 5 :=
    lt_of_le_of_lt (le_self_pow₀ (by exact_mod_cast P.hv_pos) (by decide)) hv3_lt
  set C_v : ℝ := K (1 / 4) ^ 4 * 6 ^ 5
  have hT_lt : (T : ℝ) < 4 * C_v ^ 2 := by
    have h1 : (T : ℝ) < 4 * (P.v : ℝ) ^ 2 := by
      have : T < 4 * P.v ^ 2 := by omega
      exact_mod_cast this
    calc (T : ℝ) < 4 * (P.v : ℝ) ^ 2 := h1
      _ < 4 * C_v ^ 2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv_lt hv_rpos.le (by decide)) (by norm_num)
  have hqj_lt : (q_j : ℝ) < (4 * C_v ^ 2) ^ 2 + 4 * C_v ^ 2 + 1 := by
    have h1 : (q_j : ℝ) = (T : ℝ) ^ 2 + (T : ℝ) + 1 := by exact_mod_cast hqj_eq.symm
    rw [h1]
    have h2 : (T : ℝ) ^ 2 < (4 * C_v ^ 2) ^ 2 := pow_lt_pow_left₀ hT_lt (Nat.cast_nonneg _) (by decide)
    linarith
  have hrad_le_3qj2 : radical P.index < 3 * q_j ^ 2 := by
    have hrad_eq : radical P.index = 3 * q_j * q_l := by
      have h3j : (3 : ℕ) ≠ q_j := by clear * - hT_ge243 hqj_gt_T; omega
      have h3l : (3 : ℕ) ≠ q_l := by clear * - hT_ge243 hql_gt_T; omega
      unfold radical
      rw [hpf_set, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
      · ring
      · simp [hql_lt_qj.ne']
      · simp [h3j, h3l]
    rw [hrad_eq]
    calc 3 * q_j * q_l < 3 * q_j * q_j := Nat.mul_lt_mul_of_pos_left hql_lt_qj (by omega)
      _ = 3 * q_j ^ 2 := by ring
  calc (radical P.index : ℝ) < 3 * (q_j : ℝ) ^ 2 := by exact_mod_cast hrad_le_3qj2
    _ < 3 * ((4 * C_v ^ 2) ^ 2 + 4 * C_v ^ 2 + 1) ^ 2 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hqj_lt (Nat.cast_nonneg _) (by decide)) (by norm_num)

private theorem pow2_pow4_le_pvd {a b : ℕ} (h : a ≤ b) : 2 ^ (4 ^ a) ≤ 2 ^ (4 ^ b) :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

/-- **[Theorem D — Forced `Φ₃` Hypersurface Closed (`0 Poly`, `EffectiveABC` Alone)]**:
Under `EffectiveABCConjectureStmt K` alone (ZERO `Poly`!), there exists `B_Φ₃ : ℕ` such that
every odd perfect number `n` with `P.α = 1` and `P.index.primeFactors = {q 0, q 1, q 2}` whose
reciprocal prime-power point lies on the forced cyclotomic hypersurface
`1 / q_i^(2e_i+1) = 1 / t^3 ∧ 1 / q_j^(2e_j+1) = 1 / (t^2 + t + 1)^3` (`i ≠ j`, `0 < t`)
satisfies `n < B_Φ₃`! -/
theorem lock_c_omega_three_forced_phi3_hypersurface_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B_Φ₃ : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q : Fin 3 → ℕ),
        Function.Injective q →
        (∀ i, q i ∈ P.index.primeFactors) →
        P.index.primeFactors = {q 0, q 1, q 2} →
        ∀ (i j : Fin 3), i ≠ j →
        ∀ (t : ℚ), 0 < t →
          (1 : ℚ) / (q i : ℚ) ^ (2 * P.m.factorization (q i) + 1) = 1 / t ^ 3 →
          (1 : ℚ) / (q j : ℚ) ^ (2 * P.m.factorization (q j) + 1) = 1 / (t ^ 2 + t + 1) ^ 3 →
          n < B_Φ₃ := by
  obtain ⟨M_T, hM_T⟩ := exists_nat_gt (K (1 / 24) ^ 72 * 2 ^ 25)
  set M_big : ℕ := (M_T ^ 2 + M_T + 1) ^ 3
  obtain ⟨B_part1, hB_part1⟩ := lock_c_omega_three_coord_fixed_elim_part1 K hABC M_big
  obtain ⟨B_t17_k3, hB_t17_k3⟩ : ∃ B : ℕ, 2 ^ (4 ^ (2 * (M_T ^ 3 + M_big + 2) + 2)) ≤ B := ⟨_, le_rfl⟩
  obtain ⟨B_t17_e4, hB_t17_e4⟩ : ∃ B : ℕ, 2 ^ (4 ^ 14) ≤ B := ⟨_, le_rfl⟩
  -- Uniform radical bound covering all `EffectiveABC` radical branches in Theorem D.
  obtain ⟨R_D, hR_k3, hR_e1, hR_e4, hR_e5, hR_phi3, hR_b1, hR_b2⟩ :
      ∃ R_D : ℕ,
        M_T * (M_T ^ 2 + M_T + 1) * (M_T ^ 3 * M_big) ≤ R_D ∧
        K (1 / 480) ^ 317 < (R_D : ℝ) ∧
        max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169) < (R_D : ℝ) ∧
        (max (K (1 / 96)) 1) ^ 169 < (R_D : ℝ) ∧
        (K (1 / 24) ^ 72 * 2 ^ 25 * (3 : ℝ) ^ 75) ^ 3 < (R_D : ℝ) ∧
        max (max ((max (K (1 / 24)) 1) ^ 18) (((max (K (1 / 24)) 1) ^ 5) ^ 3)) 2380 < (R_D : ℝ) ∧
        3 * ((4 * (K (1 / 4) ^ 4 * 6 ^ 5) ^ 2) ^ 2 +
          4 * (K (1 / 4) ^ 4 * 6 ^ 5) ^ 2 + 1) ^ 2 < (R_D : ℝ) := by
    let B_r : ℝ :=
      max ((M_T * (M_T ^ 2 + M_T + 1) * (M_T ^ 3 * M_big) : ℕ) : ℝ)
        (max (K (1 / 480) ^ 317)
          (max (max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169))
            (max ((K (1 / 24) ^ 72 * 2 ^ 25 * (3 : ℝ) ^ 75) ^ 3)
              (max (max (max ((max (K (1 / 24)) 1) ^ 18) (((max (K (1 / 24)) 1) ^ 5) ^ 3)) 2380)
                (3 * ((4 * (K (1 / 4) ^ 4 * 6 ^ 5) ^ 2) ^ 2 +
                  4 * (K (1 / 4) ^ 4 * 6 ^ 5) ^ 2 + 1) ^ 2)))))
    obtain ⟨R_D, hR_D⟩ := exists_nat_gt B_r
    refine ⟨R_D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hR_D)).le
    · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hR_D
    · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR_D
    · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hR_D
    · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hR_D
    · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hR_D
    · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hR_D
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_D
  obtain ⟨B_out, hB_out1, hB_out2, hB_out3, hB_out4⟩ :
      ∃ B_out : ℕ, B_part1 ≤ B_out ∧ B_rad ≤ B_out ∧ B_t17_k3 ≤ B_out ∧ B_t17_e4 ≤ B_out :=
    ⟨max B_part1 (max B_rad (max B_t17_k3 B_t17_e4)),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  refine ⟨B_out, fun n hodd hperf P hα1 q hq_inj hq_mem hpf i j hij t ht heq1 heq2 ↦ ?_⟩
  obtain ⟨l, hli, hlj, hall_idx⟩ := third_idx_fin3_pvd hij
  set q_i : ℕ := q i
  set q_j : ℕ := q j
  set q_l : ℕ := q l
  set e_i : ℕ := P.m.factorization q_i
  set e_j : ℕ := P.m.factorization q_j
  set e_l : ℕ := P.m.factorization q_l
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
  have hq_prime : ∀ r, (q r).Prime := fun r ↦ Nat.prime_of_mem_primeFactors (hq_mem r)
  have hq_ge3 : ∀ r, 3 ≤ q r := fun r ↦ by
    have hd_dvd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right hd_dvd_m2 _
    have hqd : q r ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors (hq_mem r)) hd_dvd_n
    have hodd_q : Odd (q r) := by
      rcases Nat.even_or_odd (q r) with hev | hod
      · exact absurd (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqd))
          (Nat.not_even_iff_odd.mpr hodd)
      · exact hod
    rcases hodd_q with ⟨k', hk'⟩; have := (hq_prime r).two_le; omega
  have hq_m : ∀ r, q r ∈ P.m.primeFactors := fun r ↦
    Nat.mem_primeFactors.mpr ⟨hq_prime r,
      (hq_prime r).dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_mem r)) hd_dvd_m2),
      hm_pos.ne'⟩
  have he_ge1 : ∀ r, 1 ≤ P.m.factorization (q r) := fun r ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization P.m ▸ hq_m r))
  have hei_ge1 : 1 ≤ e_i := he_ge1 i
  have hej_ge1 : 1 ≤ e_j := he_ge1 j
  have hel_ge1 : 1 ≤ e_l := he_ge1 l
  have hpf_set : P.index.primeFactors = {q_i, q_j, q_l} := by
    ext r; rw [hpf]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · rcases hall_idx 0 with h | h | h <;> [left; (right; left); (right; right)] <;> simp [q_i, q_j, q_l, h]
      · rcases hall_idx 1 with h | h | h <;> [left; (right; left); (right; right)] <;> simp [q_i, q_j, q_l, h]
      · rcases hall_idx 2 with h | h | h <;> [left; (right; left); (right; right)] <;> simp [q_i, q_j, q_l, h]
    · rintro (rfl | rfl | rfl)
      · fin_cases i <;> simp [q_i]
      · fin_cases j <;> simp [q_j]
      · fin_cases l <;> simp [q_l]
  have hne_ij : q_i ≠ q_j := fun h ↦ hij (hq_inj h)
  have hne_il : q_i ≠ q_l := fun h ↦ hli.symm (hq_inj h)
  have hne_jl : q_j ≠ q_l := fun h ↦ hlj.symm (hq_inj h)
  have hω3 : omega P.index = 3 := by
    unfold omega
    rw [hpf_set, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_jl]
    · simp [hne_ij, hne_il]
  have hrad_eq : radical P.index = q_i * q_j * q_l := by
    unfold radical
    rw [hpf_set, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
    · ring
    · simp [hne_jl]
    · simp [hne_ij, hne_il]
  obtain ⟨T, m, k, hm_ge1, hm_odd, hei_3m, hT_eq, hk_ge1, hk_odd, hej_3k, hT2_eq⟩ :=
    phi3_hypersurface_integrality_pvd (hq_prime i) (hq_prime j) hei_ge1 hej_ge1 ht heq1 heq2
  have hT_ge3 : 3 ≤ T := by
    rw [hT_eq]; exact le_trans (hq_ge3 i) (Nat.le_self_pow (by omega) q_i)
  obtain ⟨q₀, hq₀_m, hp_dvd, huniq_rest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hfrom_rad : (radical P.index : ℝ) < (R_D : ℝ) → n < B_out := fun hr ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_lt.mp hr).le) hB_out2
  -- Branch 1: `3 ≤ k` vs Branch 2: `k = 1`.
  by_cases hk3 : 3 ≤ k
  · -- Branch 1 (`3 ≤ k`): *abc* bounds `T < M_T`, hence `q_i^(2e_i+1) ≤ M_T^3 ≤ M_big` and `q_j^(2e_j+1) ≤ M_big`.
    have hT16 := phi3_k_ge3_abc_bound_pvd K hABC (hq_prime i) (hq_prime j) hT_ge3 hT_eq hk3 hT2_eq
    have hT_lt_MT : T < M_T := by
      have h1 : (T : ℝ) < (M_T : ℝ) :=
        lt_trans (lt_of_le_of_lt (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ T)) (by decide)) hT16) hM_T
      exact Nat.cast_lt.mp h1
    have hqi_pow_eq : q_i ^ (2 * e_i + 1) = T ^ 3 := by
      dsimp only [q_i]; rw [hei_3m, hT_eq, ← pow_mul, mul_comm]
    have hqj_pow_eq : q_j ^ (2 * e_j + 1) = (T ^ 2 + T + 1) ^ 3 := by
      dsimp only [q_j]; rw [hej_3k, hT2_eq, ← pow_mul, mul_comm]
    have hqi_pow_le : q_i ^ (2 * e_i + 1) ≤ M_T ^ 3 :=
      hqi_pow_eq ▸ Nat.pow_le_pow_left hT_lt_MT.le 3
    have hqj_pow_le : q_j ^ (2 * e_j + 1) ≤ M_big := by
      rw [hqj_pow_eq]
      refine Nat.pow_le_pow_left ?_ 3
      have h1 : T ^ 2 ≤ M_T ^ 2 := Nat.pow_le_pow_left hT_lt_MT.le 2
      omega
    have hqi_pow_le_big : q_i ^ (2 * e_i + 1) ≤ M_big :=
      le_trans hqi_pow_le (Nat.pow_le_pow_left (by nlinarith) 3)
    by_cases hq0_i : q₀ = q_i
    · rw [hq0_i] at hp_dvd
      exact lt_of_lt_of_le (hB_part1 n hodd hperf P hα1 q hq_inj hq_mem hpf i i hp_dvd
        hqi_pow_le_big (Or.inr rfl)) hB_out1
    · by_cases hq0_j : q₀ = q_j
      · rw [hq0_j] at hp_dvd
        exact lt_of_lt_of_le (hB_part1 n hodd hperf P hα1 q hq_inj hq_mem hpf j j hp_dvd
          hqj_pow_le (Or.inr rfl)) hB_out1
      · by_cases hq0_l : q₀ = q_l
        · by_cases hel_ne2 : e_l ≠ 2
          · rw [hq0_l] at hp_dvd
            exact lt_of_lt_of_le (hB_part1 n hodd hperf P hα1 q hq_inj hq_mem hpf l i hp_dvd
              hqi_pow_le_big (Or.inl hel_ne2)) hB_out1
          · -- `q₀ = q_l ∧ e_l = 2`: `T17-B` (`alpha_one_omega_le_bigOmega_index_add_two`)!
            have hel2 : e_l = 2 := by clear * - hel_ne2; omega
            have ht17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
            have hei_le : e_i ≤ M_T ^ 3 := by
              have h2p : 2 * e_i + 1 < 2 ^ (2 * e_i + 1) := Nat.lt_two_pow_self
              have h3p : 2 ^ (2 * e_i + 1) ≤ q_i ^ (2 * e_i + 1) :=
                Nat.pow_le_pow_left (hq_prime i).two_le _
              omega
            have hej_le : e_j ≤ M_big := by
              have h2p : 2 * e_j + 1 < 2 ^ (2 * e_j + 1) := Nat.lt_two_pow_self
              have h3p : 2 ^ (2 * e_j + 1) ≤ q_j ^ (2 * e_j + 1) :=
                Nat.pow_le_pow_left (hq_prime j).two_le _
              omega
            have hsum_e : ∑ r ∈ P.index.primeFactors, P.m.factorization r = e_i + e_j + e_l := by
              rw [hpf_set, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
              · ring
              · simp [hne_jl]
              · simp [hne_ij, hne_il]
            have hΩ_le : bigOmega P.index ≤ 2 * (M_T ^ 3 + M_big + 2) := by
              have h := ht17.2.1; rw [hsum_e, hel2] at h; omega
            have hn_lt : n < B_t17_k3 :=
              lt_of_lt_of_le ht17.2.2
                (le_trans (pow2_pow4_le_pvd (a := bigOmega P.index + 2)
                  (b := 2 * (M_T ^ 3 + M_big + 2) + 2) (by clear * - hΩ_le; omega)) hB_t17_k3)
            exact lt_of_lt_of_le hn_lt hB_out3
        · -- `q₀ ∉ {q_i, q_j, q_l}`: `σ 1 (q_l ^ (2 e_l)) = q_i ^ a * q_j ^ b ≤ M_T ^ 3 * M_big`!
          have hσql_dvd : σ 1 (q_l ^ (2 * e_l)) ∣ P.index :=
            huniq_rest.2.2.2.1 q_l (hq_m l) (Ne.symm hq0_l)
          have hσql_pos : 0 < σ 1 (q_l ^ (2 * e_l)) :=
            lt_trans (pow_pos (hq_prime l).pos _) (pow_lt_sigma_pvd (hq_prime l) (by omega))
          have hσql_ndvd : ¬ q_l ∣ σ 1 (q_l ^ (2 * e_l)) := fun h ↦ by
            have h1 := Nat.dvd_iff_mod_eq_zero.mp h
            rw [sigma_prime_pow_mod_self_pvd (hq_prime l)] at h1; omega
          have hσql_fac := dvd_index_avoid_prime_factor_pvd (p₁ := q_i) (p₂ := q_j) (p₃ := q_l) P
            hpf_set hne_ij hσql_pos hσql_dvd hσql_ndvd
          have hql_le : q_l ≤ M_T ^ 3 * M_big := by
            have h1 : q_l < σ 1 (q_l ^ (2 * e_l)) :=
              lt_of_le_of_lt (Nat.le_self_pow (by omega) q_l) (pow_lt_sigma_pvd (hq_prime l) (by omega))
            have h2 : q_i ^ (σ 1 (q_l ^ (2 * e_l))).factorization q_i ≤ M_T ^ 3 :=
              le_trans (Nat.pow_le_pow_right (hq_prime i).pos (by have := hσql_fac.2.1; omega)) hqi_pow_le
            have h3 : q_j ^ (σ 1 (q_l ^ (2 * e_l))).factorization q_j ≤ M_big :=
              le_trans (Nat.pow_le_pow_right (hq_prime j).pos (by have := hσql_fac.2.2; omega)) hqj_pow_le
            rw [hσql_fac.1] at h1
            exact le_trans h1.le (Nat.mul_le_mul h2 h3)
          have hqi_le : q_i ≤ M_T := le_trans (by rw [hT_eq]; exact Nat.le_self_pow (by omega) q_i) hT_lt_MT.le
          have hqj_le : q_j ≤ M_T ^ 2 + M_T + 1 := by
            have h1 : q_j ≤ T ^ 2 + T + 1 := by rw [hT2_eq]; exact Nat.le_self_pow (by omega) q_j
            have h2 : T ^ 2 ≤ M_T ^ 2 := Nat.pow_le_pow_left hT_lt_MT.le 2
            omega
          have hrad_le : radical P.index ≤ R_D := by
            refine le_trans ?_ hR_k3
            rw [hrad_eq]
            exact Nat.mul_le_mul (Nat.mul_le_mul hqi_le hqj_le) hql_le
          exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) hB_out2
  · -- Branch 2 (`k = 1`): `e_j = 1`, `q_j = T ^ 2 + T + 1 ≥ 13`, `q_i < q_j`.
    have hk1 : k = 1 := by clear * - hk_ge1 hk3 hk_odd; rcases hk_odd with ⟨r, hr⟩; omega
    have hej1 : e_j = 1 := by clear * - hej_3k hk1; omega
    have hqj_eq : T ^ 2 + T + 1 = q_j := by rw [hT2_eq, hk1, pow_one]
    have hqj_ge13 : 13 ≤ q_j := by clear * - hT_ge3 hqj_eq; nlinarith
    have hqi_le_T : q_i ≤ T := by
      dsimp only [q_i]; rw [hT_eq]; exact Nat.le_self_pow (by clear * - hm_ge1; omega) (q i)
    have hqi_lt_qj : q_i < q_j := by clear * - hT_ge3 hqi_le_T hqj_eq; nlinarith
    -- First check `q₀ = q_j` (`e₀ = 1`).
    by_cases hq0_j : q₀ = q_j
    · have he0_1 : P.m.factorization q₀ = 1 := by rw [hq0_j]; exact hej1
      exact hfrom_rad (lt_trans
        (alpha_one_omega_three_e0_one_complete_all_g_n480_abc K hABC hodd hperf P hα1 hω3
          hq₀_m hp_dvd he0_1) hR_e1)
    · -- Now `q_j ≠ q₀`, so `q_j ^ 2 + q_j + 1 = σ 1 (q_j ^ 2) = q_i ^ a * q_l ^ b` with `a ≤ 1`, `a = 1 → q_i = 3`!
      have hσqj_dvd : σ 1 (q_j ^ 2) ∣ P.index := by
        have h : σ 1 (q_j ^ (2 * e_j)) ∣ P.index := huniq_rest.2.2.2.1 q_j (hq_m j) (Ne.symm hq0_j)
        rwa [hej1, mul_one] at h
      have hσqj_eq : σ 1 (q_j ^ 2) = q_j ^ 2 + q_j + 1 := by
        rw [sigma_one_prime_pow (hq_prime j)]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
      have hσqj_ndvd : ¬ q_j ∣ σ 1 (q_j ^ 2) := fun h ↦ by
        have h1 := Nat.dvd_iff_mod_eq_zero.mp h
        rw [sigma_prime_pow_mod_self_pvd (hq_prime j)] at h1; clear * - h1; omega
      have hσqj_fac := dvd_index_avoid_prime_factor_pvd (p₁ := q_i) (p₂ := q_l) (p₃ := q_j) P
        (hpf_set.trans (finset_triple_swap23_pvd q_i q_j q_l))
        hne_il (by rw [hσqj_eq]; positivity) hσqj_dvd hσqj_ndvd
      rw [hσqj_eq] at hσqj_fac
      set a : ℕ := (q_j ^ 2 + q_j + 1).factorization q_i
      set b : ℕ := (q_j ^ 2 + q_j + 1).factorization q_l
      have hqj_mod_qi : q_j ≡ 1 [MOD q_i] := by
        have hqi_dvd_T : q_i ∣ T := by
          dsimp only [q_i]; rw [hT_eq]; exact dvd_pow_self (q i) (by clear * - hm_ge1; omega)
        rcases hqi_dvd_T with ⟨u, hu⟩
        rw [Nat.ModEq, ← hqj_eq, hu]
        have hre : (q_i * u) ^ 2 + q_i * u + 1 = 1 + q_i * (q_i * u ^ 2 + u) := by ring
        rw [hre, Nat.add_mul_mod_self_left]
      have ha_qi3 : 1 ≤ a → q_i = 3 := fun ha1 ↦ by
        have hqi_dvd : q_i ∣ q_j ^ 2 + q_j + 1 := by
          rw [hσqj_fac.1]; exact dvd_mul_of_dvd_left (dvd_pow_self q_i (by clear * - ha1; omega)) _
        have hmod3 : q_j ^ 2 + q_j + 1 ≡ 3 [MOD q_i] := by
          have h1 : q_j ^ 2 ≡ 1 [MOD q_i] := by simpa only [one_pow] using hqj_mod_qi.pow 2
          simpa using (h1.add hqj_mod_qi).add_right 1
        have hqi_dvd3 : q_i ∣ 3 := by
          rw [Nat.dvd_iff_mod_eq_zero]
          rw [Nat.ModEq] at hmod3
          rw [← hmod3, ← Nat.dvd_iff_mod_eq_zero]
          exact hqi_dvd
        exact (Nat.prime_dvd_prime_iff_eq (hq_prime i) (by decide : Nat.Prime 3)).mp hqi_dvd3
      have ha_le1 : a ≤ 1 := by
        by_contra hgt
        have ha2 : 2 ≤ a := by clear * - hgt; omega
        have hqi3 : q_i = 3 := ha_qi3 (by clear * - ha2; omega)
        have h9 : 9 ∣ q_j ^ 2 + q_j + 1 := by
          rw [hσqj_fac.1, hqi3]
          exact dvd_mul_of_dvd_left (dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 ha2)) _
        exact not_nine_dvd_phi3_pvd q_j h9
      have hqia_pos : 1 ≤ q_i ^ a := Nat.one_le_pow _ _ (hq_prime i).pos
      have hqia_le3 : q_i ^ a ≤ 3 := by
        rcases (show a = 0 ∨ a = 1 by clear * - ha_le1; omega) with ha0 | ha1
        · rw [ha0, pow_zero]; decide
        · rw [ha1, pow_one, ha_qi3 (by clear * - ha1; omega)]
      have hb_pos : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by clear * - h0; omega
        have h := hσqj_fac.1; rw [hb0, pow_zero, mul_one] at h
        clear * - h hqj_ge13 hqia_le3; nlinarith
      -- Shared `b ≥ 3` closure via `phi3_eq_c_mul_prime_pow_ge3_abc_pvd`!
      have hclose_b_ge3 : 3 ≤ b → n < B_out := fun hb3 ↦ by
        have hqj16 := phi3_eq_c_mul_prime_pow_ge3_abc_pvd K hABC (hq_prime j) (hq_prime l)
          hqia_pos hqia_le3 hb3 hσqj_fac.1
        have hqj_lt : (q_j : ℝ) < K (1 / 24) ^ 72 * 2 ^ 25 * (3 : ℝ) ^ 75 :=
          lt_of_le_of_lt (le_self_pow₀ (by exact_mod_cast (hq_prime j).one_le) (by decide)) hqj16
        have hql_lt_qj : q_l < q_j := by
          have h1 : q_l ^ 3 ≤ q_j ^ 2 + q_j + 1 := by
            rw [hσqj_fac.1]
            exact le_trans (Nat.pow_le_pow_right (hq_prime l).pos hb3) (Nat.le_mul_of_pos_left _ hqia_pos)
          have h2 : q_j ^ 2 + q_j + 1 < q_j ^ 3 := by clear * - hqj_ge13; nlinarith
          have h3 : q_l ^ 3 < q_j ^ 3 := lt_of_le_of_lt h1 h2
          by_contra hge
          have h4 : q_j ^ 3 ≤ q_l ^ 3 := Nat.pow_le_pow_left (by clear * - hge; omega) 3
          clear * - h3 h4; omega
        have hrad_lt_qj3 : radical P.index < q_j ^ 3 := by
          rw [hrad_eq]
          have h1 : q_i * q_j * q_l < q_j * q_j * q_j := by
            calc q_i * q_j * q_l < q_j * q_j * q_l :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hqi_lt_qj (hq_prime j).pos) (hq_prime l).pos
              _ < q_j * q_j * q_j := Nat.mul_lt_mul_of_pos_left hql_lt_qj (Nat.mul_pos (hq_prime j).pos (hq_prime j).pos)
          simpa only [show q_j * q_j * q_j = q_j ^ 3 by ring] using h1
        have hrad_r : (radical P.index : ℝ) < (K (1 / 24) ^ 72 * 2 ^ 25 * (3 : ℝ) ^ 75) ^ 3 := by
          calc (radical P.index : ℝ) < (q_j : ℝ) ^ 3 := by exact_mod_cast hrad_lt_qj3
            _ < (K (1 / 24) ^ 72 * 2 ^ 25 * (3 : ℝ) ^ 75) ^ 3 :=
                  pow_lt_pow_left₀ hqj_lt (Nat.cast_nonneg _) (by decide)
        exact hfrom_rad (lt_trans hrad_r hR_phi3)
      by_cases hb3 : 3 ≤ b
      · exact hclose_b_ge3 hb3
      · -- Now `b ∈ {1, 2}`! Split on `q₀ = q_i`, `q₀ = q_l`, or `q₀ ∉ {q_i, q_j, q_l}`.
        by_cases hq0_l : q₀ = q_l
        · -- Subcase `q₀ = q_l`: split on `m = 1` vs `3 ≤ m`.
          by_cases hm1 : m = 1
          · have hei1 : e_i = 1 := by clear * - hei_3m hm1; omega
            by_cases hel4 : e_l ≤ 4
            · -- `e_i = 1, e_j = 1, e_l ≤ 4` ⇒ unconditional `T17-B`!
              have ht17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
              have hsum_e : ∑ r ∈ P.index.primeFactors, P.m.factorization r = e_i + e_j + e_l := by
                rw [hpf_set, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
                · ring
                · simp [hne_jl]
                · simp [hne_ij, hne_il]
              have hΩ_le : bigOmega P.index ≤ 12 := by
                have h := ht17.2.1; rw [hsum_e, hei1, hej1] at h; clear * - h hel4; omega
              have hn_lt : n < B_t17_e4 :=
                lt_of_lt_of_le ht17.2.2
                  (le_trans (pow2_pow4_le_pvd (a := bigOmega P.index + 2) (b := 14)
                    (by clear * - hΩ_le; omega)) hB_t17_e4)
              exact lt_of_lt_of_le hn_lt hB_out4
            · -- `5 ≤ e_l` and `b ∈ {1, 2}`: `b = 2` impossible, `b = 1` gives `q_l = max(d.pf)` ⇒ `e0_ge_five`!
              have hel5 : 5 ≤ P.m.factorization q₀ := by rw [hq0_l]; change 5 ≤ e_l; clear * - hel4; omega
              rcases (show b = 1 ∨ b = 2 by clear * - hb_pos hb3; omega) with hb1 | hb2
              · have heq_b1 : q_j ^ 2 + q_j + 1 = q_i ^ a * q_l := by
                  have h := hσqj_fac.1; rw [hb1, pow_one] at h; exact h
                have hqj_lt_ql : q_j < q_l := by
                  have h1 : 3 * q_j < q_j ^ 2 + q_j + 1 := by clear * - hqj_ge13; nlinarith
                  have h2 : q_i ^ a * q_l ≤ 3 * q_l := Nat.mul_le_mul_right q_l hqia_le3
                  clear * - h1 h2 heq_b1; omega
                have hpf_ord : P.index.primeFactors = {q_i, q_j, q₀} := by rw [hq0_l]; exact hpf_set
                have hrad_lt := (alpha_one_omega_three_e0_ge_five_any_g_abc K hABC n hodd hperf P hα1
                  q_i q_j q₀ hqi_lt_qj (hq0_l.symm ▸ hqj_lt_ql) hpf_ord hq₀_m hp_dvd hel5).2
                exact hfrom_rad (lt_trans hrad_lt hR_e5)
              · exfalso
                have heq_b2 : q_j ^ 2 + q_j + 1 = q_i ^ a * q_l ^ 2 := by
                  have h := hσqj_fac.1; rw [hb2] at h; exact h
                rcases (show a = 0 ∨ a = 1 by clear * - ha_le1; omega) with ha0 | ha1
                · rw [ha0, pow_zero, one_mul] at heq_b2
                  have h1 : q_j ^ 2 < q_l ^ 2 := by clear * - heq_b2; omega
                  have h2 : q_l ^ 2 < (q_j + 1) ^ 2 := by clear * - heq_b2 hqj_ge13; nlinarith
                  have hlt1 : q_j < q_l := by
                    by_contra hge; have := Nat.pow_le_pow_left (by clear * - hge; omega : q_l ≤ q_j) 2
                    clear * - h1 this; omega
                  have hlt2 : q_l < q_j + 1 := by
                    by_contra hge; have := Nat.pow_le_pow_left (by clear * - hge; omega : q_j + 1 ≤ q_l) 2
                    clear * - h2 this; omega
                  clear * - hlt1 hlt2; omega
                · have hqi3 : q_i = 3 := ha_qi3 (by clear * - ha1; omega)
                  have hT3 : T = 3 := by rw [hT_eq, ← show q_i = q i from rfl, hqi3, hm1, pow_one]
                  have hqj13 : q_j = 13 := by rw [← hqj_eq, hT3]; norm_num
                  rw [ha1, pow_one, hqi3, hqj13] at heq_b2
                  have hql2 : q_l ^ 2 = 61 := by clear * - heq_b2; omega
                  have : q_l ≤ 7 ∨ 8 ≤ q_l := by omega
                  rcases this with h | h <;> (clear * - h hql2; nlinarith)
          · -- `3 ≤ m`: `q_l = q₀ < T` forces `b ≥ 3`, contradicting `¬ 3 ≤ b`!
            exfalso
            have hm3 : 3 ≤ m := by clear * - hm_ge1 hm1 hm_odd; rcases hm_odd with ⟨r, hr⟩; omega
            have hT_ge27 : 27 ≤ T := by
              rw [hT_eq]; exact le_trans (by decide : 27 ≤ 3 ^ 3)
                (le_trans (Nat.pow_le_pow_right (by decide) hm3) (Nat.pow_le_pow_left (hq_ge3 i) m))
            have hσqi_dvd : σ 1 (q_i ^ (2 * e_i)) ∣ P.index :=
              huniq_rest.2.2.2.1 q_i (hq_m i) (fun h ↦ hne_il (h.trans hq0_l))
            -- `σ 1 (q_i ^ (3m - 1)) = σ 1 (q_i ^ (m - 1)) * q_j`.
            have hqi_p : q_i.Prime := hq_prime i
            set h_part : ℕ := σ 1 (q_i ^ (m - 1))
            have hh_eq : σ 1 (q_i ^ (2 * e_i)) = h_part * q_j := by
              have h1 := one_add_pred_mul_sigma_one_prime_pow hqi_p (2 * e_i)
              have h2 := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
              have hT3_eq : q_i ^ (2 * e_i + 1) = T ^ 3 := by
                dsimp only [q_i]; rw [hei_3m, mul_comm 3 m, pow_mul, ← hT_eq]
              have hTm_eq : q_i ^ (m - 1 + 1) = T := by
                dsimp only [q_i]; rw [show m - 1 + 1 = m by clear * - hm_ge1; omega, ← hT_eq]
              rw [hT3_eq] at h1
              rw [hTm_eq] at h2
              have hT3_ge1 : 1 ≤ T ^ 3 := Nat.one_le_pow 3 T (by clear * - hT_ge27; omega)
              have h3 : (q_i - 1) * σ 1 (q_i ^ (2 * e_i)) = (q_i - 1) * (h_part * q_j) := by
                have hT3_sub : T ^ 3 - 1 = (T - 1) * q_j := by
                  rw [← hqj_eq]; zify [show 1 ≤ T by clear * - hT_ge27; omega, hT3_ge1]; ring
                have hL : (q_i - 1) * σ 1 (q_i ^ (2 * e_i)) = T ^ 3 - 1 := by clear * - h1 hT3_ge1; omega
                have hR : (q_i - 1) * h_part = T - 1 := by
                  change 1 + (q_i - 1) * h_part = T at h2
                  clear * - h2 hT_ge27; omega
                rw [hL, hT3_sub, ← hR, mul_assoc]
              have hqim1_pos : 0 < q_i - 1 := by have := hqi_p.two_le; clear * - this; omega
              exact Nat.eq_of_mul_eq_mul_left hqim1_pos h3
            have hh_ge2 : 2 ≤ h_part := by
              have h1 : q_i ^ (m - 1) < h_part := pow_lt_sigma_pvd hqi_p (by clear * - hm3; omega : 1 ≤ m - 1)
              have h2 : 1 ≤ q_i ^ (m - 1) := Nat.one_le_pow _ _ hqi_p.pos
              clear * - h1 h2; omega
            have hh_lt_T : h_part < T := by
              have h2 := one_add_pred_mul_sigma_one_prime_pow hqi_p (m - 1)
              have hTm_eq : q_i ^ (m - 1 + 1) = T := by
                dsimp only [q_i]; rw [show m - 1 + 1 = m by clear * - hm_ge1; omega, ← hT_eq]
              rw [hTm_eq] at h2
              change 1 + (q_i - 1) * h_part = T at h2
              have hqi2 : 2 ≤ q_i - 1 := by have := hq_ge3 i; clear * - this; omega
              have hle : h_part ≤ (q_i - 1) * h_part := Nat.le_mul_of_pos_left _ (by clear * - hqi2; omega)
              clear * - h2 hle; omega
            obtain ⟨r, hr_p, hr_dvd_h⟩ := Nat.exists_prime_and_dvd (by clear * - hh_ge2; omega : h_part ≠ 1)
            have hr_dvd_d : r ∣ P.index := dvd_trans hr_dvd_h (dvd_trans ⟨q_j, hh_eq⟩ hσqi_dvd)
            have hr_mem : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_p, hr_dvd_d, hd_pos.ne'⟩
            rw [hpf_set] at hr_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
            have hr_le_h : r ≤ h_part := Nat.le_of_dvd (by clear * - hh_ge2; omega) hr_dvd_h
            have hql_lt_T : q_l < T := by
              rcases hr_mem with rfl | rfl | rfl
              · have h1 := Nat.dvd_iff_mod_eq_zero.mp hr_dvd_h
                rw [sigma_prime_pow_mod_self_pvd (hq_prime i)] at h1; clear * - h1; omega
              · have hTj : T < q_j := by clear * - hT_ge27 hqj_eq; nlinarith
                clear * - hr_le_h hh_lt_T hTj; omega
              · exact lt_of_le_of_lt hr_le_h hh_lt_T
            have hbig : q_i ^ a * q_l ^ b ≤ 3 * T ^ 2 := by
              have hb2 : b ≤ 2 := by clear * - hb3; omega
              have h1 : q_l ^ b ≤ T ^ 2 :=
                le_trans (Nat.pow_le_pow_right (hq_prime l).pos hb2) (Nat.pow_le_pow_left hql_lt_T.le 2)
              exact Nat.mul_le_mul hqia_le3 h1
            have hsmall : 3 * T ^ 2 < q_j ^ 2 + q_j + 1 := by clear * - hT_ge27 hqj_eq; nlinarith
            rw [← hσqj_fac.1] at hbig
            clear * - hbig hsmall; omega
        · -- Now `q_l ≠ q₀`: split on `b = 1` (handled by `phi3_b_eq1_ql_bound_pvd`!) vs `b = 2`!
          rcases (show b = 1 ∨ b = 2 by clear * - hb_pos hb3; omega) with hb1 | hb2
          · have heq_b1 : q_j ^ 2 + q_j + 1 = q_i ^ a * q_l := by
              have h := hσqj_fac.1; rw [hb1, pow_one] at h; exact h
            have hrad_lt := phi3_b_eq1_ql_bound_pvd K hABC hodd hperf P hα1 hpf_set
              hne_ij hne_il hne_jl hqi_lt_qj hqj_ge13 ha_le1 (fun h ↦ ha_qi3 (by clear * - h; omega))
              heq_b1 hq₀_m hp_dvd (Ne.symm hq0_l)
            exact hfrom_rad (lt_trans hrad_lt hR_b1)
          · -- `b = 2`: `a = 0` impossible (square squeeze), so `a = 1`, `q_i = 3`, `q_j ^ 2 + q_j + 1 = 3 * q_l ^ 2`.
            have heq_b2 : q_j ^ 2 + q_j + 1 = q_i ^ a * q_l ^ 2 := by
              have h := hσqj_fac.1; rw [hb2] at h; exact h
            have ha1 : a = 1 := by
              rcases (show a = 0 ∨ a = 1 by clear * - ha_le1; omega) with ha0 | ha1
              · exfalso
                rw [ha0, pow_zero, one_mul] at heq_b2
                have h1 : q_j ^ 2 < q_l ^ 2 := by clear * - heq_b2; omega
                have h2 : q_l ^ 2 < (q_j + 1) ^ 2 := by clear * - heq_b2 hqj_ge13; nlinarith
                have hlt1 : q_j < q_l := by
                  by_contra hge; have := Nat.pow_le_pow_left (by clear * - hge; omega : q_l ≤ q_j) 2
                  clear * - h1 this; omega
                have hlt2 : q_l < q_j + 1 := by
                  by_contra hge; have := Nat.pow_le_pow_left (by clear * - hge; omega : q_j + 1 ≤ q_l) 2
                  clear * - h2 this; omega
                clear * - hlt1 hlt2; omega
              · exact ha1
            have hqi3 : q_i = 3 := ha_qi3 (by clear * - ha1; omega)
            rw [ha1, pow_one, hqi3] at heq_b2
            by_cases hq0_i : q₀ = q_i
            · -- `q₀ = q_i = 3`: `m = 1` (`e₀ = 1`), `m = 3` (`e₀ = 4`), `5 ≤ m` (`phi3_k1_a1_b2_qi_gen_rad_pvd`)!
              have hm_cases : m = 1 ∨ m = 3 ∨ 5 ≤ m := by
                clear * - hm_ge1 hm_odd; rcases hm_odd with ⟨r, hr⟩; omega
              rcases hm_cases with hm1 | hm3 | hm5
              · have he0_1 : P.m.factorization q₀ = 1 := by rw [hq0_i]; change e_i = 1; clear * - hei_3m hm1; omega
                exact hfrom_rad (lt_trans
                  (alpha_one_omega_three_e0_one_complete_all_g_n480_abc K hABC hodd hperf P hα1 hω3
                    hq₀_m hp_dvd he0_1) hR_e1)
              · have he0_4 : P.m.factorization q₀ = 4 := by rw [hq0_i]; change e_i = 4; clear * - hei_3m hm3; omega
                exact hfrom_rad (lt_trans
                  (alpha_one_omega_three_e0_four_all_q0_complete_abc K hABC hodd hperf P hα1 hω3
                    hq₀_m hp_dvd he0_4) hR_e4)
              · have hpf3 : P.index.primeFactors = {3, q_j, q_l} := by rwa [hqi3] at hpf_set
                have h3_m : 3 ∈ P.m.primeFactors := by rw [← hqi3]; exact hq_m i
                have hp_dvd3 : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) := by
                  rwa [hq0_i, hqi3] at hp_dvd
                have hei3 : 2 * P.m.factorization 3 + 1 = 3 * m := by
                  conv_lhs => rw [← hqi3]
                  exact hei_3m
                have hqj3 : (3 ^ m) ^ 2 + 3 ^ m + 1 = q_j := by
                  have hT_3m : T = 3 ^ m := by rw [hT_eq, ← show q_i = q i from rfl, hqi3]
                  rwa [← hT_3m]
                have hrad_lt := phi3_k1_a1_b2_qi_gen_rad_pvd K hABC hodd hperf P hα1 hpf3
                  h3_m hp_dvd3 hm5 hei3 hqj3 heq_b2
                exact hfrom_rad (lt_trans hrad_lt hR_b2)
            · -- `q₀ ∉ {q_i, q_j, q_l}` (`q_i = 3 ≠ q₀`): impossible!
              exfalso
              by_cases hm1 : m = 1
              · have hT3 : T = 3 := by rw [hT_eq, ← show q_i = q i from rfl, hqi3, hm1, pow_one]
                have hqj13 : q_j = 13 := by rw [← hqj_eq, hT3]; norm_num
                rw [hqj13] at heq_b2
                have hql2 : q_l ^ 2 = 61 := by clear * - heq_b2; omega
                have : q_l ≤ 7 ∨ 8 ≤ q_l := by omega
                rcases this with h | h <;> (clear * - h hql2; nlinarith)
              · have hm3 : 3 ≤ m := by clear * - hm_ge1 hm1 hm_odd; rcases hm_odd with ⟨r, hr⟩; omega
                have hT_3m : T = 3 ^ m := by rw [hT_eq, ← show q_i = q i from rfl, hqi3]
                have hT_ge27 : 27 ≤ T := by
                  rw [hT_3m]; exact le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) hm3)
                have hσ3_dvd : σ 1 (3 ^ (2 * e_i)) ∣ P.index := by
                  have h : σ 1 (q_i ^ (2 * e_i)) ∣ P.index := huniq_rest.2.2.2.1 q_i (hq_m i) (Ne.symm hq0_i)
                  rwa [hqi3] at h
                have hT_odd : Odd T := by rw [hT_3m]; exact Odd.pow ⟨1, rfl⟩
                have h2_dvd_Tm1 : 2 ∣ T - 1 := by rcases hT_odd with ⟨r, hr⟩; exact ⟨r, by clear * - hr; omega⟩
                have hσ3_eq : σ 1 (3 ^ (2 * e_i)) = ((T - 1) / 2) * q_j := by
                  have hgeom := one_add_pred_mul_sigma_one_prime_pow (by decide : Nat.Prime 3) (2 * e_i)
                  have hT3_eq : 3 ^ (2 * e_i + 1) = T ^ 3 := by
                    rw [hei_3m, mul_comm 3 m, pow_mul, ← hT_3m]
                  rw [hT3_eq] at hgeom
                  have h1 : 2 * σ 1 (3 ^ (2 * e_i)) = T ^ 3 - 1 := by clear * - hgeom; omega
                  have hT3_ge1 : 1 ≤ T ^ 3 := Nat.one_le_pow 3 T (by clear * - hT_ge27; omega)
                  have h2 : T ^ 3 - 1 = (T - 1) * q_j := by
                    rw [← hqj_eq]; zify [show 1 ≤ T by clear * - hT_ge27; omega, hT3_ge1]; ring
                  have h3 : 2 * (((T - 1) / 2) * q_j) = (T - 1) * q_j := by
                    rw [← mul_assoc, Nat.mul_div_cancel' h2_dvd_Tm1]
                  clear * - h1 h2 h3; omega
                have hhalf_ge2 : 2 ≤ (T - 1) / 2 := by clear * - hT_ge27; omega
                obtain ⟨r, hr_p, hr_dvd⟩ := Nat.exists_prime_and_dvd (by clear * - hhalf_ge2; omega : (T - 1) / 2 ≠ 1)
                have hr_dvd_d : r ∣ P.index := dvd_trans hr_dvd (dvd_trans ⟨q_j, hσ3_eq⟩ hσ3_dvd)
                have hr_mem : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_p, hr_dvd_d, hd_pos.ne'⟩
                rw [hpf_set, hqi3] at hr_mem
                simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
                have hr_lt_T : r < T :=
                  lt_of_le_of_lt (Nat.le_of_dvd (by clear * - hhalf_ge2; omega) hr_dvd)
                    (Nat.div_lt_of_lt_mul (by clear * - hT_ge27; omega))
                have hqj_gt_T : T < q_j := by clear * - hT_ge27 hqj_eq; nlinarith
                have hql_gt_T : T < q_l := by
                  have h1 : 3 * T ^ 2 < 3 * q_l ^ 2 := by clear * - hT_ge27 heq_b2 hqj_eq; nlinarith
                  have h2 : T ^ 2 < q_l ^ 2 := Nat.lt_of_mul_lt_mul_left h1
                  by_contra hge; have := Nat.pow_le_pow_left (by clear * - hge; omega : q_l ≤ T) 2
                  clear * - h2 this; omega
                rcases hr_mem with rfl | rfl | rfl
                · have h3_dvd_Tm1 : 3 ∣ T - 1 := dvd_trans hr_dvd (Nat.div_dvd_of_dvd h2_dvd_Tm1)
                  have h3_dvd_T : 3 ∣ T := by rw [hT_3m]; exact dvd_pow_self 3 (by clear * - hm3; omega)
                  have h3_dvd1 : 3 ∣ 1 := (Nat.dvd_add_right h3_dvd_Tm1).mp (by
                    have : (T - 1) + 1 = T := by clear * - hT_ge27; omega
                    rwa [this])
                  exact (by decide : ¬ 3 ∣ 1) h3_dvd1
                · clear * - hr_lt_T hqj_gt_T; omega
                · clear * - hr_lt_T hql_gt_T; omega

/-! ### Block 4 — Anti-Spoof Algebraic Filter (`descartesSpoof`) -/

/-- Exact `Φ₃` resultant `Q_{Φ₃}(x, y) := A^3 + B^3 x + C^3 x^2 - 3 A B C x`
(`A = x^2 + 7 x + 1 - y`, `B = 6 x + 3`, `C = 3 x + 6`), vanishing identically on `(t^3, (t^2 + t + 1)^3)`. -/
@[expose] def phi3Resultant (x y : ℤ) : ℤ :=
  let A := x ^ 2 + 7 * x + 1 - y
  let B := 6 * x + 3
  let C := 3 * x + 6
  A ^ 3 + B ^ 3 * x + C ^ 3 * x ^ 2 - 3 * A * B * C * x

/-- Exact Sophie-Germain resultant `Q_{SG}(x, y)` (`A = 8 x + 1 - y`, `B = 6`, `C = 12`),
vanishing identically on `(t^3, (2 t + 1)^3)`. -/
@[expose] def sgResultant (x y : ℤ) : ℤ :=
  let A := 8 * x + 1 - y
  let B := 6
  let C := 12
  A ^ 3 + B ^ 3 * x + C ^ 3 * x ^ 2 - 3 * A * B * C * x

/-- Exact twin-prime resultant `Q_{twin}(x, y)` (`A = x + 8 - y`, `B = 12`, `C = 6`),
vanishing identically on `(t^3, (t + 2)^3)`. -/
@[expose] def twinResultant (x y : ℤ) : ℤ :=
  let A := x + 8 - y
  let B := 12
  let C := 6
  A ^ 3 + B ^ 3 * x + C ^ 3 * x ^ 2 - 3 * A * B * C * x

/-- **[Block 4 — Anti-Spoof Algebraic Filter on `descartesSpoof`]**:
`100% ℕ`/`ℤ`/`ℚ` symbolic verification showing full consistency with Descartes's spoof
`198585576189 = 22021 * (3 * 7 * 11 * 13)^2` (`d_spoof = 819 = 3^2 * 7 * 13`, prime-power vector
`(1/27, 1/343, 1/2197)`):
1. All three resultants `Q_{Φ₃}`, `Q_{SG}`, `Q_{twin}` vanish identically on their parametrized curves;
2. `descartesSpoof` simultaneously satisfies `27 * (1 / 27) - 1 = 0`, `Q_{Φ₃}(27, 2197) = 0`,
   `Q_{SG}(27, 343) = 0`, and `Q_{twin}(1331, 2197) = 0`;
3. `Q_{Φ₃}(27, 343) = 122692158 ≠ 0`, confirming `Q_{Φ₃}` is non-trivial;
4. `22021 = 19 ^ 2 * 61` and `¬ Nat.Prime 22021` (fails primality of the Euler factor). -/
theorem descartesSpoof_poly_vanishing_dim3_filter :
    -- 1. Universal polynomial identities on the parametrized curves
    (∀ t : ℤ, phi3Resultant (t ^ 3) ((t ^ 2 + t + 1) ^ 3) = 0) ∧
    (∀ t : ℤ, sgResultant (t ^ 3) ((2 * t + 1) ^ 3) = 0) ∧
    (∀ t : ℤ, twinResultant (t ^ 3) ((t + 2) ^ 3) = 0) ∧
    -- 2. Exact vanishing of `descartesSpoof` coordinates `(27, 343, 1331, 2197)`
    ((27 : ℚ) * (1 / 27) - 1 = 0 ∧
      phi3Resultant 27 2197 = 0 ∧
      sgResultant 27 343 = 0 ∧
      twinResultant 1331 2197 = 0) ∧
    -- 3. Non-vanishing separation & composite Euler spoof factor
    (phi3Resultant 27 343 = 122692158 ∧ phi3Resultant 27 343 ≠ 0 ∧
      198585576189 = 22021 * (3 * 7 * 11 * 13) ^ 2 ∧
      22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021) := by
  refine ⟨fun t ↦ by dsimp only [phi3Resultant]; ring,
    fun t ↦ by dsimp only [sgResultant]; ring,
    fun t ↦ by dsimp only [twinResultant]; ring,
    ⟨by norm_num, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by norm_num, by norm_num, ?_⟩⟩
  intro hprime
  have h19 : 19 ∣ 22021 := ⟨19 * 61, by norm_num⟩
  rcases hprime.eq_one_or_self_of_dvd 19 h19 with h | h <;> omega

end Strategy.Proofs
