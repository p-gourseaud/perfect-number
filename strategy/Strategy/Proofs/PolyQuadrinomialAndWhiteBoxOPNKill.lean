module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.Helpers
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.PolyDimThreeTrinomialAndRefutation

import Assumptions.Proofs.Euler
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.PrimalityAblation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Target B2 — All-Dimension Quadrinomial Elimination & White-Box OPN Annihilation

Self-contained module establishing:
1. **Block 1 — All-Dimension Quadrinomial Elimination (`FourTermABC` & `MinimalFourTermException`)**:
   - `int_sum_four_split_or_primitive`: pure `ℤ` dichotomy separating `2 + 2` splits from
     primitive non-degenerate 4-term sums (with full sublist non-vanishing).
   - `mvPolynomial_fink_card_four_elim_of_four_term_abc`: all-dimension `k : ℕ`, `card = 4`
     polynomial elimination under `FourTermABCConjectureStmt K4` whenever `∑ 1 / L_j < 1 / 3`.
   - `mvPolynomial_fin3_le_four_terms_elim_of_abc_and_four_term_abc`: unified `k = 3`,
     `card ≤ 4` elimination combining `binomial_poly_coord_bounded`, `EffectiveABC`, and
     `FourTermABC`.
   - `mvPolynomial_fink_card_four_codim2_dichotomy_of_minimal_four_term`: all-dimension `k : ℕ`,
     `card = 4` codimension-2 curve dichotomy under `MinimalFourTermExceptionStmt` whenever
     `∑ 1 / L_j < 1` (covering all Lock C `e₀ ≥ 2` triples including `(5, 3, 3)` and
     Structural Wall #2 `(7, 3, 3)`).
2. **Block 2 — Unconditional Diagonal Quadrinomial Finiteness & Exact Curve Equivalences**:
   - `diagonal_quadrinomial_unconditional_finite`: 100% unconditional finiteness of distinct prime
     triples on `c₀ / q₀^A + c₁ / q₁^B + c₂ / q₂^C + c₃ = 0` via 3 recursive Archimedean steps.
   - `gapPolyTwoVar_vanishes_iff_gap` & `threeAPPolyThreeVar_vanishes_iff_3AP`: exact vanishing
     equivalences over positive rationals.
3. **Block 3 — 100% Unconditional White-Box OPN Annihilation of Black-Box Obstructions**:
   - `gapPolyTwoVar_fixed_exp_sigma_edge_unconditional_bound`: pure `ℕ` fixed-exponent `σ`-edge
     bounds on prime gaps `q₁ = q₀ + d`.
   - `zhangPoly_unconditional_whitebox_kill_on_opn_omega3`: pure `ℕ` white-box kill of
     `zhangPoly H` on `ω(d) = 3` OPNs (any `e₀ ≥ 1`), forcing `q_a ≤ H² + H + 1` and
     `q_b ≤ (H + 1)²`.
   - `threeAPPolyThreeVar_unbounded_exp_midpoint_obstruction`: pure `ℕ` unbounded-exponent
     midpoint obstruction `¬ (q₁ ∣ σ 1 (q₀ ^ (2 * e₀)) ∧ q₁ ∣ σ 1 (q₂ ^ (2 * e₂)))` via
     `orderOf (q₀ : ZMod q₁)` parity contradiction.
   - `threeAPPolyThreeVar_impossible_on_opn_omega3_e1` &
     `sharpnessTrinomialThreeThreeThree_ne_zero_on_odd_primes`: complete zero-solution kills.
4. **Block 4 — Anti-Spoof (`descartesSpoof`, Voight `-127`) & `2 + 2` Split Sharpness Witness**:
   - `splitQuadrinomialWitness` and `descartes_and_voight_quadrinomial_whitebox_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset MvPolynomial
open scoped sigma

/-! ### Block 1 — Pure `ℤ` 4-Term Decomposition & All-Dimension Quadrinomial Elimination -/

private theorem sublist_four_sum_ne_zero_pq {x₀ x₁ x₂ x₃ : ℤ}
    (h0 : x₀ ≠ 0) (h1 : x₁ ≠ 0) (h2 : x₂ ≠ 0) (h3 : x₃ ≠ 0)
    (hsum : x₀ + x₁ + x₂ + x₃ = 0)
    (h01 : x₀ + x₁ ≠ 0) (h02 : x₀ + x₂ ≠ 0) (h03 : x₀ + x₃ ≠ 0)
    {S : List ℤ} (hsub : S.Sublist [x₀, x₁, x₂, x₃])
    (hne : S ≠ []) (hlen : S.length < 4) : S.sum ≠ 0 := by
  cases hsub with
  | cons _ hs1 =>
    cases hs1 with
    | cons _ hs2 =>
      cases hs2 with
      | cons _ hs3 =>
        cases hs3 with
        | cons _ hs4 =>
          cases hs4; exact (hne rfl).elim
        | cons_cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; exact h3
      | cons_cons _ hs3 =>
        cases hs3 with
        | cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; exact h2
        | cons_cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    | cons_cons _ hs2 =>
      cases hs2 with
      | cons _ hs3 =>
        cases hs3 with
        | cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; exact h1
        | cons_cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; omega
      | cons_cons _ hs3 =>
        cases hs3 with
        | cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; omega
        | cons_cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; omega
  | cons_cons _ hs1 =>
    cases hs1 with
    | cons _ hs2 =>
      cases hs2 with
      | cons _ hs3 =>
        cases hs3 with
        | cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; exact h0
        | cons_cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; exact h03
      | cons_cons _ hs3 =>
        cases hs3 with
        | cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; exact h02
        | cons_cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    | cons_cons _ hs2 =>
      cases hs2 with
      | cons _ hs3 =>
        cases hs3 with
        | cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; exact h01
        | cons_cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; omega
      | cons_cons _ hs3 =>
        cases hs3 with
        | cons _ hs4 =>
          cases hs4; simp only [List.sum_cons, List.sum_nil, add_zero]; omega
        | cons_cons _ hs4 =>
          cases hs4; simp only [List.length_cons, List.length_nil] at hlen; omega

/-- **Pure `ℤ` 4-Term Decomposition**:
for nonzero integers `T₀, T₁, T₂, T₃` summing to `0`, either a `2 + 2` split occurs
(`T₀ + T₁ = 0 ∨ T₀ + T₂ = 0 ∨ T₀ + T₃ = 0`), or dividing by the 4-fold `gcd` produces a
primitive non-degenerate 4-term sum `x₀ + x₁ + x₂ + x₃ = 0` with no nonempty proper sublist
summing to `0`. -/
theorem int_sum_four_split_or_primitive {T₀ T₁ T₂ T₃ : ℤ}
    (h0 : T₀ ≠ 0) (h1 : T₁ ≠ 0) (h2 : T₂ ≠ 0) (h3 : T₃ ≠ 0)
    (hsum : T₀ + T₁ + T₂ + T₃ = 0) :
    (T₀ + T₁ = 0 ∨ T₀ + T₂ = 0 ∨ T₀ + T₃ = 0) ∨
    (let g : ℕ := Nat.gcd T₀.natAbs (Nat.gcd T₁.natAbs (Nat.gcd T₂.natAbs T₃.natAbs))
     0 < g ∧ g ∣ T₀.natAbs ∧ g ∣ T₁.natAbs ∧ g ∣ T₂.natAbs ∧ g ∣ T₃.natAbs ∧
     ∃ x₀ x₁ x₂ x₃ : ℤ,
       T₀ = (g : ℤ) * x₀ ∧ T₁ = (g : ℤ) * x₁ ∧ T₂ = (g : ℤ) * x₂ ∧ T₃ = (g : ℤ) * x₃ ∧
       x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
       x₀ + x₁ + x₂ + x₃ = 0 ∧
       Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 ∧
       x₀ + x₁ ≠ 0 ∧ x₀ + x₂ ≠ 0 ∧ x₀ + x₃ ≠ 0 ∧
       ∀ S : List ℤ, S.Sublist [x₀, x₁, x₂, x₃] → S ≠ [] → S.length < 4 → S.sum ≠ 0) := by
  by_cases hsplit : T₀ + T₁ = 0 ∨ T₀ + T₂ = 0 ∨ T₀ + T₃ = 0
  · exact Or.inl hsplit
  · right
    push Not at hsplit
    obtain ⟨h01, h02, h03⟩ := hsplit
    dsimp only
    set g : ℕ := Nat.gcd T₀.natAbs (Nat.gcd T₁.natAbs (Nat.gcd T₂.natAbs T₃.natAbs))
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h0)
    have hg0 : g ∣ T₀.natAbs := Nat.gcd_dvd_left _ _
    have hg1 : g ∣ T₁.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg2 : g ∣ T₂.natAbs :=
      dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hg3 : g ∣ T₃.natAbs :=
      dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    obtain ⟨x₀, hx₀⟩ := Int.natCast_dvd.mpr hg0
    obtain ⟨x₁, hx₁⟩ := Int.natCast_dvd.mpr hg1
    obtain ⟨x₂, hx₂⟩ := Int.natCast_dvd.mpr hg2
    obtain ⟨x₃, hx₃⟩ := Int.natCast_dvd.mpr hg3
    have hgz_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
    have hx0_ne : x₀ ≠ 0 := fun h ↦ h0 (by rw [hx₀, h, mul_zero])
    have hx1_ne : x₁ ≠ 0 := fun h ↦ h1 (by rw [hx₁, h, mul_zero])
    have hx2_ne : x₂ ≠ 0 := fun h ↦ h2 (by rw [hx₂, h, mul_zero])
    have hx3_ne : x₃ ≠ 0 := fun h ↦ h3 (by rw [hx₃, h, mul_zero])
    have hx_sum : x₀ + x₁ + x₂ + x₃ = 0 := by
      have hmul : (g : ℤ) * (x₀ + x₁ + x₂ + x₃) = 0 := by
        calc (g : ℤ) * (x₀ + x₁ + x₂ + x₃)
            = (g : ℤ) * x₀ + (g : ℤ) * x₁ + (g : ℤ) * x₂ + (g : ℤ) * x₃ := by ring
          _ = T₀ + T₁ + T₂ + T₃ := by rw [← hx₀, ← hx₁, ← hx₂, ← hx₃]
          _ = 0 := hsum
      exact (mul_eq_zero.mp hmul).resolve_left hgz_ne
    have hgcd_x : Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 := by
      have hmul_gcd :
          g * Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = g * 1 := by
        rw [mul_one, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
        have ha0 : g * x₀.natAbs = T₀.natAbs := by
          rw [hx₀, Int.natAbs_mul, Int.natAbs_natCast]
        have ha1 : g * x₁.natAbs = T₁.natAbs := by
          rw [hx₁, Int.natAbs_mul, Int.natAbs_natCast]
        have ha2 : g * x₂.natAbs = T₂.natAbs := by
          rw [hx₂, Int.natAbs_mul, Int.natAbs_natCast]
        have ha3 : g * x₃.natAbs = T₃.natAbs := by
          rw [hx₃, Int.natAbs_mul, Int.natAbs_natCast]
        rw [ha0, ha1, ha2, ha3]
      exact Nat.mul_left_cancel hg_pos hmul_gcd
    have hx01 : x₀ + x₁ ≠ 0 := fun h ↦ h01 (by rw [hx₀, hx₁, ← mul_add, h, mul_zero])
    have hx02 : x₀ + x₂ ≠ 0 := fun h ↦ h02 (by rw [hx₀, hx₂, ← mul_add, h, mul_zero])
    have hx03 : x₀ + x₃ ≠ 0 := fun h ↦ h03 (by rw [hx₀, hx₃, ← mul_add, h, mul_zero])
    refine ⟨hg_pos, hg0, hg1, hg2, hg3, x₀, x₁, x₂, x₃, hx₀, hx₁, hx₂, hx₃,
      hx0_ne, hx1_ne, hx2_ne, hx3_ne, hx_sum, hgcd_x, hx01, hx02, hx03, ?_⟩
    intro S hsub hne hlen
    exact sublist_four_sum_ne_zero_pq hx0_ne hx1_ne hx2_ne hx3_ne hx_sum hx01 hx02 hx03 hsub hne hlen

private theorem radical_dvd_of_prime_dvd_pq {a M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ a → p ∣ M) : radical a ∣ M :=
  (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,
      h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hM.ne'⟩).trans
    (Nat.prod_primeFactors_dvd M)

private theorem cleared_denom_term_eq_pq {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (Q D : Fin k → ℕ) (hQ : ∀ j, 0 < Q j)
    {α : Fin k →₀ ℕ} (hDα : ∀ j, α j ≤ D j) :
    (∏ j : Fin k, (Q j : ℚ) ^ D j) *
      ((P.coeff α : ℚ) * ∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j) =
    ((P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) : ℤ) : ℚ) := by
  have hprod : (∏ j : Fin k, (Q j : ℚ) ^ D j) * (∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j) =
      ∏ j : Fin k, (Q j : ℚ) ^ (D j - α j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hne : (Q j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ j).ne'
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero (α j) hne), ← pow_add,
      Nat.sub_add_cancel (hDα j)]
  calc
    (∏ j : Fin k, (Q j : ℚ) ^ D j) *
        ((P.coeff α : ℚ) * ∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j)
      = (P.coeff α : ℚ) *
          ((∏ j : Fin k, (Q j : ℚ) ^ D j) * ∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j) := by ring
    _ = (P.coeff α : ℚ) * ∏ j : Fin k, (Q j : ℚ) ^ (D j - α j) := by rw [hprod]
    _ = ((P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) : ℤ) : ℚ) := by
          push_cast; rfl

private theorem cleared_denom_sum_eq_zero_pq {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (Q D : Fin k → ℕ) (hQ : ∀ j, 0 < Q j)
    (hD : ∀ α ∈ P.support, ∀ j, α j ≤ D j)
    (heval : MvPolynomial.aeval (fun j : Fin k ↦ ((Q j : ℚ)⁻¹)) P = 0) :
    ∑ α ∈ P.support, P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) = 0 := by
  have hmul : (∏ j : Fin k, ((Q j : ℚ) ^ D j)) *
      MvPolynomial.aeval (fun j : Fin k ↦ ((Q j : ℚ)⁻¹)) P = 0 := by
    rw [heval, mul_zero]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum] at hmul
  have hterm : ∀ α ∈ P.support,
      (∏ j : Fin k, (Q j : ℚ) ^ D j) *
        ((algebraMap ℤ ℚ) (P.coeff α) * ∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j) =
      ((P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) : ℤ) : ℚ) := fun α hα ↦ by
    simpa only [eq_intCast] using cleared_denom_term_eq_pq P Q D hQ (hD α hα)
  have hcast : ((∑ α ∈ P.support,
      P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) : ℤ) : ℚ) = 0 := by
    rw [Int.cast_sum]
    simpa only [Finset.sum_congr rfl hterm] using hmul
  exact_mod_cast hcast

private theorem pair_vanish_coord_bounded_pq {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (q L : Fin k → ℕ) (hq : ∀ j, (q j).Prime) (hinj : Function.Injective q)
    (hL : ∀ j, 1 ≤ L j) {α β : Fin k →₀ ℕ} (hα : α ∈ P.support) (hβ : β ∈ P.support)
    (hne : α ≠ β)
    (hpair : P.coeff α * ((∏ j : Fin k, (q j ^ L j) ^ (P.degreeOf j - α j) : ℕ) : ℤ) +
      P.coeff β * ((∏ j : Fin k, (q j ^ L j) ^ (P.degreeOf j - β j) : ℕ) : ℤ) = 0) :
    ∃ i : Fin k, q i ≤ polyHeight P := by
  set P₂ : MvPolynomial (Fin k) ℤ := monomial α (P.coeff α) + monomial β (P.coeff β)
  have hcα : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  have hcβ : P.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
  have hsupp₂ : P₂.support = {α, β} := by
    ext γ
    rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, add_apply,
      coeff_monomial, coeff_monomial]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hγα : γ = α
    · subst hγα; simp only [hne, ↓reduceIte, add_zero, true_or, iff_true]; exact hcα
    · by_cases hγβ : γ = β
      · subst hγβ; simp only [hne.symm, ↓reduceIte, zero_add, or_true, iff_true]; exact hcβ
      · simp only [hγα, hγβ, ↓reduceIte, add_zero, ne_eq, not_true_eq_false, or_self]
  have hcard₂ : P₂.support.card ≤ 2 := by
    rw [hsupp₂]; exact (Finset.card_eq_two.mpr ⟨α, β, hne, rfl⟩).le
  have hne₂ : P₂ ≠ 0 := by
    intro h0
    have := Finset.card_eq_two.mpr ⟨α, β, hne, rfl⟩
    rw [← hsupp₂, h0, support_zero, Finset.card_empty] at this
    omega
  set Q : Fin k → ℕ := fun j ↦ q j ^ L j
  set D : Fin k → ℕ := fun j ↦ P.degreeOf j
  have hQ_pos : ∀ j, 0 < Q j := fun j ↦ pow_pos (hq j).pos (L j)
  have hprod_ne : (∏ j : Fin k, (Q j : ℚ) ^ D j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (hQ_pos j).ne')
  have heval₂ : MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P₂ = 0 := by
    have hmul : (∏ j : Fin k, (Q j : ℚ) ^ D j) *
        MvPolynomial.aeval (fun j : Fin k ↦ ((Q j : ℚ)⁻¹)) P₂ = 0 := by
      have haev : MvPolynomial.aeval (fun j : Fin k ↦ ((Q j : ℚ)⁻¹)) P₂ =
          (P.coeff α : ℚ) * (∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j) +
          (P.coeff β : ℚ) * (∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ β j) := by
        simp only [P₂, map_add, aeval_monomial, eq_intCast]
        congr 1 <;> (congr 1; rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ ↦ pow_zero _)])
      rw [haev, mul_add,
        cleared_denom_term_eq_pq P Q D hQ_pos (MvPolynomial.le_degreeOf_of_mem_support · hα),
        cleared_denom_term_eq_pq P Q D hQ_pos (MvPolynomial.le_degreeOf_of_mem_support · hβ)]
      have hcastB : ∀ γ : Fin k →₀ ℕ,
          ∏ j : Fin k, ((Q j : ℤ) ^ (D j - γ j)) = ((∏ j : Fin k, (Q j) ^ (D j - γ j) : ℕ) : ℤ) :=
        fun _ ↦ by push_cast; rfl
      rw [hcastB α, hcastB β, ← Int.cast_add, hpair, Int.cast_zero]
    have h0 := (mul_eq_zero.mp hmul).resolve_left hprod_ne
    simpa only [Q, Nat.cast_pow] using h0
  obtain ⟨i, hi⟩ := binomial_poly_coord_bounded P₂ hne₂ hcard₂ q L hq hinj hL heval₂
  have hH_le : polyHeight P₂ ≤ polyHeight P := by
    unfold polyHeight
    refine Finset.sup_le fun γ hγ ↦ ?_
    rw [hsupp₂, Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with hγα | hγβ
    · rw [hγα]
      have hcoeff : P₂.coeff α = P.coeff α := by
        simp only [P₂, AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial, ↓reduceIte,
          hne, add_zero]
      rw [hcoeff]
      exact Finset.le_sup (f := fun δ ↦ (P.coeff δ).natAbs) hα
    · rw [hγβ]
      have hcoeff : P₂.coeff β = P.coeff β := by
        simp only [P₂, AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial, ↓reduceIte,
          hne.symm, zero_add]
      rw [hcoeff]
      exact Finset.le_sup (f := fun δ ↦ (P.coeff δ).natAbs) hβ
  exact ⟨i, (Nat.le_self_pow (by have := hL i; omega) (q i)).trans (hi.trans hH_le)⟩

private theorem prime_dvd_prod_Q_pow_pq {k : ℕ} {p : ℕ} (hp : p.Prime)
    (q L D : Fin k → ℕ) (hq : ∀ j, (q j).Prime) (α : Fin k →₀ ℕ)
    (hdvd : p ∣ ∏ j : Fin k, (q j ^ L j) ^ (D j - α j)) :
    ∃ j : Fin k, p = q j ∧ α j < D j := by
  classical
  have haux : ∀ S : Finset (Fin k), p ∣ ∏ j ∈ S, (q j ^ L j) ^ (D j - α j) →
      ∃ j ∈ S, p = q j ∧ α j < D j := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro h1; simp only [Finset.prod_empty] at h1; exact (hp.not_dvd_one h1).elim
    | insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha] at h
      rcases hp.dvd_mul.mp h with ha_dvd | hs_dvd
      · have hne0 : D a - α a ≠ 0 := by
          intro h0; rw [h0, pow_zero] at ha_dvd; exact hp.not_dvd_one ha_dvd
        have hpqa : p ∣ q a := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow ha_dvd)
        exact ⟨a, Finset.mem_insert_self a s,
          (Nat.prime_dvd_prime_iff_eq hp (hq a)).mp hpqa, by omega⟩
      · obtain ⟨j, hj, hres⟩ := ih hs_dvd
        exact ⟨j, Finset.mem_insert_of_mem hj, hres⟩
  obtain ⟨j, _, hres⟩ := haux Finset.univ hdvd
  exact ⟨j, hres⟩

private theorem quadrinomial_setup_pq {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hcard : P.support.card = 4) (L : Fin k → ℕ) (hL : ∀ j, 1 ≤ L j)
    (q : Fin k → ℕ) (hq : ∀ j, (q j).Prime) (hinj : Function.Injective q)
    (heval : MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P = 0) :
    (∃ i : Fin k, q i ≤ polyHeight P) ∨
    ∃ (α₀ α₁ α₂ α₃ : Fin k →₀ ℕ) (x₀ x₁ x₂ x₃ : ℤ) (A : Finset (Fin k)) (i₀ : Fin k),
      α₀ ∈ P.support ∧ α₁ ∈ P.support ∧ α₂ ∈ P.support ∧ α₃ ∈ P.support ∧
      α₀ ≠ α₁ ∧ α₀ ≠ α₂ ∧ α₁ ≠ α₂ ∧
      x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
      x₀ + x₁ + x₂ + x₃ = 0 ∧
      Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 ∧
      x₀ + x₁ ≠ 0 ∧ x₀ + x₂ ≠ 0 ∧ x₀ + x₃ ≠ 0 ∧
      (∀ S : List ℤ, S.Sublist [x₀, x₁, x₂, x₃] → S ≠ [] → S.length < 4 → S.sum ≠ 0) ∧
      i₀ ∈ A ∧
      (let C_prod : ℕ := ∏ α ∈ P.support, (P.coeff α).natAbs
       let Xmax : ℕ := max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs)
       (∀ j ∈ A, q j ^ L j ≤ C_prod * Xmax) ∧
       radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) ≤ C_prod * ∏ j ∈ A, q j ∧
       ((x₁ : ℚ) / (x₀ : ℚ) =
         ((P.coeff α₁ : ℚ) * ∏ j, ((q j ^ L j : ℚ)⁻¹) ^ α₁ j) /
         ((P.coeff α₀ : ℚ) * ∏ j, ((q j ^ L j : ℚ)⁻¹) ^ α₀ j)) ∧
       ((x₂ : ℚ) / (x₀ : ℚ) =
         ((P.coeff α₂ : ℚ) * ∏ j, ((q j ^ L j : ℚ)⁻¹) ^ α₂ j) /
         ((P.coeff α₀ : ℚ) * ∏ j, ((q j ^ L j : ℚ)⁻¹) ^ α₀ j))) := by
  obtain ⟨α₀, s, hα₀s, hsupp_ins, hscard⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨α₁, α₂, α₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hscard
  have hsupp : P.support = {α₀, α₁, α₂, α₃} := by rw [← hsupp_ins, hs_eq]
  have hnot0 : α₀ ∉ ({α₁, α₂, α₃} : Finset (Fin k →₀ ℕ)) := hs_eq ▸ hα₀s
  have h01 : α₀ ≠ α₁ := fun h ↦ hnot0 (h ▸ Finset.mem_insert_self _ _)
  have h02 : α₀ ≠ α₂ := fun h ↦ hnot0 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h03 : α₀ ≠ α₃ := fun h ↦
    hnot0 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hnot1 : α₁ ∉ ({α₂, α₃} : Finset (Fin k →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  have hnot2 : α₂ ∉ ({α₃} : Finset (Fin k →₀ ℕ)) := by
    simp only [Finset.mem_singleton]; exact h23
  have hα0_mem : α₀ ∈ P.support := hsupp.symm ▸ Finset.mem_insert_self _ _
  have hα1_mem : α₁ ∈ P.support :=
    hsupp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hα2_mem : α₂ ∈ P.support :=
    hsupp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hα3_mem : α₃ ∈ P.support :=
    hsupp.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  set Q : Fin k → ℕ := fun j ↦ q j ^ L j
  set D : Fin k → ℕ := fun j ↦ P.degreeOf j
  have hQ_pos : ∀ j, 0 < Q j := fun j ↦ pow_pos (hq j).pos (L j)
  have hevalQ : MvPolynomial.aeval (fun j : Fin k ↦ ((Q j : ℚ)⁻¹)) P = 0 := by
    simpa only [Q, Nat.cast_pow] using heval
  have hsum := cleared_denom_sum_eq_zero_pq P Q D hQ_pos
    (fun α hα j ↦ MvPolynomial.le_degreeOf_of_mem_support j hα) hevalQ
  set B₀ : ℕ := ∏ j : Fin k, (Q j) ^ (D j - α₀ j)
  set B₁ : ℕ := ∏ j : Fin k, (Q j) ^ (D j - α₁ j)
  set B₂ : ℕ := ∏ j : Fin k, (Q j) ^ (D j - α₂ j)
  set B₃ : ℕ := ∏ j : Fin k, (Q j) ^ (D j - α₃ j)
  set T₀ : ℤ := P.coeff α₀ * (B₀ : ℤ)
  set T₁ : ℤ := P.coeff α₁ * (B₁ : ℤ)
  set T₂ : ℤ := P.coeff α₂ * (B₂ : ℤ)
  set T₃ : ℤ := P.coeff α₃ * (B₃ : ℤ)
  have hB0_pos : 0 < B₀ := Finset.prod_pos fun j _ ↦ pow_pos (hQ_pos j) _
  have hB1_pos : 0 < B₁ := Finset.prod_pos fun j _ ↦ pow_pos (hQ_pos j) _
  have hB2_pos : 0 < B₂ := Finset.prod_pos fun j _ ↦ pow_pos (hQ_pos j) _
  have hB3_pos : 0 < B₃ := Finset.prod_pos fun j _ ↦ pow_pos (hQ_pos j) _
  have hT0_ne : T₀ ≠ 0 :=
    mul_ne_zero (MvPolynomial.mem_support_iff.mp hα0_mem) (Int.natCast_ne_zero.mpr hB0_pos.ne')
  have hT1_ne : T₁ ≠ 0 :=
    mul_ne_zero (MvPolynomial.mem_support_iff.mp hα1_mem) (Int.natCast_ne_zero.mpr hB1_pos.ne')
  have hT2_ne : T₂ ≠ 0 :=
    mul_ne_zero (MvPolynomial.mem_support_iff.mp hα2_mem) (Int.natCast_ne_zero.mpr hB2_pos.ne')
  have hT3_ne : T₃ ≠ 0 :=
    mul_ne_zero (MvPolynomial.mem_support_iff.mp hα3_mem) (Int.natCast_ne_zero.mpr hB3_pos.ne')
  have hT_sum : T₀ + T₁ + T₂ + T₃ = 0 := by
    rw [hsupp, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      Finset.sum_singleton] at hsum
    have hcastB : ∀ α : Fin k →₀ ℕ,
        ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) = ((∏ j : Fin k, (Q j) ^ (D j - α j) : ℕ) : ℤ) :=
      fun _ ↦ by push_cast; rfl
    simp only [hcastB] at hsum
    linarith
  rcases int_sum_four_split_or_primitive hT0_ne hT1_ne hT2_ne hT3_ne hT_sum with hsplit | hprim
  · rcases hsplit with h01s | h02s | h03s
    · exact Or.inl (pair_vanish_coord_bounded_pq P q L hq hinj hL hα0_mem hα1_mem h01 h01s)
    · exact Or.inl (pair_vanish_coord_bounded_pq P q L hq hinj hL hα0_mem hα2_mem h02 h02s)
    · exact Or.inl (pair_vanish_coord_bounded_pq P q L hq hinj hL hα0_mem hα3_mem h03 h03s)
  · right
    obtain ⟨hg_pos, hg0, hg1, hg2, hg3, x₀, x₁, x₂, x₃, hx₀, hx₁, hx₂, hx₃,
      hx0_ne, hx1_ne, hx2_ne, hx3_ne, hx_sum, hgcd_x, hx01, hx02, hx03, hsub⟩ := hprim
    set g : ℕ := Nat.gcd T₀.natAbs (Nat.gcd T₁.natAbs (Nat.gcd T₂.natAbs T₃.natAbs))
    set C_prod : ℕ := ∏ α ∈ P.support, (P.coeff α).natAbs
    have hC_pos : 0 < C_prod := Finset.prod_pos fun α hα ↦
      Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hα)
    have hC_eq : C_prod = (P.coeff α₀).natAbs *
        ((P.coeff α₁).natAbs * ((P.coeff α₂).natAbs * (P.coeff α₃).natAbs)) := by
      simp only [C_prod, hsupp, Finset.prod_insert hnot0, Finset.prod_insert hnot1,
        Finset.prod_insert hnot2, Finset.prod_singleton]
    have hT0_abs : T₀.natAbs = (P.coeff α₀).natAbs * B₀ := by
      simp only [T₀, Int.natAbs_mul, Int.natAbs_natCast]
    have hT1_abs : T₁.natAbs = (P.coeff α₁).natAbs * B₁ := by
      simp only [T₁, Int.natAbs_mul, Int.natAbs_natCast]
    have hT2_abs : T₂.natAbs = (P.coeff α₂).natAbs * B₂ := by
      simp only [T₂, Int.natAbs_mul, Int.natAbs_natCast]
    have hT3_abs : T₃.natAbs = (P.coeff α₃).natAbs * B₃ := by
      simp only [T₃, Int.natAbs_mul, Int.natAbs_natCast]
    have hg_dvd_C : g ∣ C_prod := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p m hp hpm
      have hcop_B : ∀ (α : Fin k →₀ ℕ), (∀ j : Fin k, p = q j → α j = D j) →
          Nat.Coprime (p ^ m) (∏ j : Fin k, (Q j) ^ (D j - α j)) := by
        intro α hαp
        refine Nat.Coprime.prod_right fun j _ ↦ ?_
        by_cases hpj : p = q j
        · rw [hαp j hpj, Nat.sub_self, pow_zero]; exact Nat.coprime_one_right _
        · exact (((Nat.coprime_primes hp (hq j)).mpr hpj).pow m (L j)).pow_right _
      by_cases hex_q : ∃ j : Fin k, p = q j
      · obtain ⟨j, rfl⟩ := hex_q
        have hD_eq : D j = max (α₀ j) (max (α₁ j) (max (α₂ j) (α₃ j))) := by
          simp only [D, MvPolynomial.degreeOf_eq_sup, hsupp, Finset.sup_insert, Finset.sup_singleton]
        have hmax_ex : α₀ j = D j ∨ α₁ j = D j ∨ α₂ j = D j ∨ α₃ j = D j := by omega
        rcases hmax_ex with hj0 | hj1 | hj2 | hj3
        · have hcop0 : Nat.Coprime (q j ^ m) B₀ :=
            hcop_B α₀ fun j' hjj' ↦ by rw [← hinj hjj']; exact hj0
          rw [hC_eq]
          exact dvd_mul_of_dvd_left (hcop0.dvd_of_dvd_mul_right (hT0_abs ▸ dvd_trans hpm hg0)) _
        · have hcop1 : Nat.Coprime (q j ^ m) B₁ :=
            hcop_B α₁ fun j' hjj' ↦ by rw [← hinj hjj']; exact hj1
          rw [hC_eq]
          exact dvd_mul_of_dvd_right
            (dvd_mul_of_dvd_left (hcop1.dvd_of_dvd_mul_right (hT1_abs ▸ dvd_trans hpm hg1)) _) _
        · have hcop2 : Nat.Coprime (q j ^ m) B₂ :=
            hcop_B α₂ fun j' hjj' ↦ by rw [← hinj hjj']; exact hj2
          rw [hC_eq]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
            (dvd_mul_of_dvd_left (hcop2.dvd_of_dvd_mul_right (hT2_abs ▸ dvd_trans hpm hg2)) _) _) _
        · have hcop3 : Nat.Coprime (q j ^ m) B₃ :=
            hcop_B α₃ fun j' hjj' ↦ by rw [← hinj hjj']; exact hj3
          rw [hC_eq]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
            (hcop3.dvd_of_dvd_mul_right (hT3_abs ▸ dvd_trans hpm hg3)) _) _) _
      · push Not at hex_q
        have hcop0 : Nat.Coprime (p ^ m) B₀ := hcop_B α₀ fun j hpj ↦ (hex_q j hpj).elim
        rw [hC_eq]
        exact dvd_mul_of_dvd_left (hcop0.dvd_of_dvd_mul_right (hT0_abs ▸ dvd_trans hpm hg0)) _
    have hg_le_C : g ≤ C_prod := Nat.le_of_dvd hC_pos hg_dvd_C
    set A : Finset (Fin k) :=
      Finset.univ.filter fun j ↦ α₀ j < D j ∨ α₁ j < D j ∨ α₂ j < D j ∨ α₃ j < D j
    have hex_i0 : ∃ i₀ : Fin k, i₀ ∈ A := by
      have hex_ne : ∃ i₀ : Fin k, α₀ i₀ ≠ α₁ i₀ := by
        by_contra hall; push Not at hall; exact h01 (Finsupp.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex_ne
      have hle0 : α₀ i₀ ≤ D i₀ := MvPolynomial.le_degreeOf_of_mem_support i₀ hα0_mem
      have hle1 : α₁ i₀ ≤ D i₀ := MvPolynomial.le_degreeOf_of_mem_support i₀ hα1_mem
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by omega⟩⟩
    obtain ⟨i₀, hi₀⟩ := hex_i0
    set Xmax : ℕ := max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs)
    have hQ_le : ∀ j ∈ A, Q j ≤ C_prod * Xmax := by
      intro j hj
      have hj_lt := (Finset.mem_filter.mp hj).2
      have hfac : ∀ α : Fin k →₀ ℕ, α j < D j → Q j ≤ ∏ j' : Fin k, (Q j') ^ (D j' - α j') := by
        intro α hlt
        exact Nat.le_of_dvd (Finset.prod_pos fun j' _ ↦ pow_pos (hQ_pos j') _)
          (dvd_trans (dvd_pow_self _ (Nat.sub_pos_of_lt hlt).ne')
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
      have hstep : ∀ {α : Fin k →₀ ℕ} {T x : ℤ},
          α ∈ P.support → T = P.coeff α * ((∏ j' : Fin k, (Q j') ^ (D j' - α j') : ℕ) : ℤ) →
          T = (g : ℤ) * x → x.natAbs ≤ Xmax → α j < D j → Q j ≤ C_prod * Xmax := by
        intro α T x hα_m hTeq hgx hxle hlt
        have hc1 : 1 ≤ (P.coeff α).natAbs := Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hα_m)
        have hTabs : T.natAbs = (P.coeff α).natAbs * ∏ j' : Fin k, (Q j') ^ (D j' - α j') := by
          rw [hTeq, Int.natAbs_mul, Int.natAbs_natCast]
        have hTx : T.natAbs = g * x.natAbs := by rw [hgx, Int.natAbs_mul, Int.natAbs_natCast]
        calc Q j ≤ 1 * ∏ j' : Fin k, (Q j') ^ (D j' - α j') := by
              simpa only [one_mul] using hfac α hlt
          _ ≤ (P.coeff α).natAbs * ∏ j' : Fin k, (Q j') ^ (D j' - α j') :=
              Nat.mul_le_mul_right _ hc1
          _ = T.natAbs := hTabs.symm
          _ = g * x.natAbs := hTx
          _ ≤ C_prod * Xmax := Nat.mul_le_mul hg_le_C hxle
      rcases hj_lt with hlt | hlt | hlt | hlt
      · exact hstep hα0_mem rfl hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)) hlt
      · exact hstep hα1_mem rfl hx₁ (le_trans (le_max_right _ _) (le_max_left _ _)) hlt
      · exact hstep hα2_mem rfl hx₂ (le_trans (le_max_left _ _) (le_max_right _ _)) hlt
      · exact hstep hα3_mem rfl hx₃ (le_trans (le_max_right _ _) (le_max_right _ _)) hlt
    have hrad_le : radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) ≤
        C_prod * ∏ j ∈ A, q j := by
      have hM_pos : 0 < C_prod * ∏ j ∈ A, q j :=
        Nat.mul_pos hC_pos (Finset.prod_pos fun j _ ↦ (hq j).pos)
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_pq hM_pos fun p hp hp_dvd ↦ ?_)
      have hx_dvd_T : x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs ∣
          T₀.natAbs * T₁.natAbs * T₂.natAbs * T₃.natAbs := by
        have h0' : x₀.natAbs ∣ T₀.natAbs := ⟨g, by rw [hx₀, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
        have h1' : x₁.natAbs ∣ T₁.natAbs := ⟨g, by rw [hx₁, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
        have h2' : x₂.natAbs ∣ T₂.natAbs := ⟨g, by rw [hx₂, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
        have h3' : x₃.natAbs ∣ T₃.natAbs := ⟨g, by rw [hx₃, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
        exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h0' h1') h2') h3'
      have hp_CB : p ∣ C_prod * (B₀ * B₁ * B₂ * B₃) := by
        have h := dvd_trans hp_dvd hx_dvd_T
        rw [hT0_abs, hT1_abs, hT2_abs, hT3_abs] at h
        have heq : (P.coeff α₀).natAbs * B₀ * ((P.coeff α₁).natAbs * B₁) *
            ((P.coeff α₂).natAbs * B₂) * ((P.coeff α₃).natAbs * B₃) =
            C_prod * (B₀ * B₁ * B₂ * B₃) := by rw [hC_eq]; ring
        rwa [heq] at h
      rcases hp.dvd_mul.mp hp_CB with hpC | hpB
      · exact dvd_mul_of_dvd_left hpC _
      · have hex_j : ∃ j ∈ A, p = q j := by
          rcases hp.dvd_mul.mp hpB with hp012 | hp3
          · rcases hp.dvd_mul.mp hp012 with hp01 | hp2
            · rcases hp.dvd_mul.mp hp01 with hp0 | hp1
              · obtain ⟨j, rfl, hlt⟩ := prime_dvd_prod_Q_pow_pq hp q L D hq α₀ hp0
                exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hlt⟩, rfl⟩
              · obtain ⟨j, rfl, hlt⟩ := prime_dvd_prod_Q_pow_pq hp q L D hq α₁ hp1
                exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr (Or.inl hlt)⟩, rfl⟩
            · obtain ⟨j, rfl, hlt⟩ := prime_dvd_prod_Q_pow_pq hp q L D hq α₂ hp2
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr (Or.inr (Or.inl hlt))⟩, rfl⟩
          · obtain ⟨j, rfl, hlt⟩ := prime_dvd_prod_Q_pow_pq hp q L D hq α₃ hp3
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr (Or.inr (Or.inr hlt))⟩, rfl⟩
        obtain ⟨j, hjA, rfl⟩ := hex_j
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hjA) _
    have hratio : ∀ {α : Fin k →₀ ℕ} {T x : ℤ},
        α ∈ P.support → T = P.coeff α * ((∏ j : Fin k, (Q j) ^ (D j - α j) : ℕ) : ℤ) →
        T = (g : ℤ) * x →
        (x : ℚ) / (x₀ : ℚ) =
          ((P.coeff α : ℚ) * ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j) /
          ((P.coeff α₀ : ℚ) * ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α₀ j) := by
      intro α T x hα_m hTeq hgx
      have hgq_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hP_ne : (∏ j : Fin k, (Q j : ℚ) ^ D j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (hQ_pos j).ne')
      have hcastB : ∀ γ : Fin k →₀ ℕ,
          ∏ j : Fin k, ((Q j : ℤ) ^ (D j - γ j)) = ((∏ j : Fin k, (Q j) ^ (D j - γ j) : ℕ) : ℤ) :=
        fun _ ↦ by push_cast; rfl
      have hnum : (∏ j : Fin k, (Q j : ℚ) ^ D j) *
          ((P.coeff α : ℚ) * ∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j) = (g : ℚ) * (x : ℚ) := by
        rw [cleared_denom_term_eq_pq P Q D hQ_pos (MvPolynomial.le_degreeOf_of_mem_support · hα_m),
          hcastB α, ← hTeq, hgx, Int.cast_mul, Int.cast_natCast]
      have hden : (∏ j : Fin k, (Q j : ℚ) ^ D j) *
          ((P.coeff α₀ : ℚ) * ∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α₀ j) = (g : ℚ) * (x₀ : ℚ) := by
        rw [cleared_denom_term_eq_pq P Q D hQ_pos (MvPolynomial.le_degreeOf_of_mem_support · hα0_mem),
          hcastB α₀, ← show T₀ = P.coeff α₀ * ((B₀ : ℕ) : ℤ) from rfl, hx₀,
          Int.cast_mul, Int.cast_natCast]
      have hstep1 : (x : ℚ) / (x₀ : ℚ) = ((g : ℚ) * (x : ℚ)) / ((g : ℚ) * (x₀ : ℚ)) :=
        (mul_div_mul_left (x : ℚ) (x₀ : ℚ) hgq_ne).symm
      rw [hstep1, ← hnum, ← hden, mul_div_mul_left _ _ hP_ne]
      simp only [Q, Nat.cast_pow]
    exact ⟨α₀, α₁, α₂, α₃, x₀, x₁, x₂, x₃, A, i₀,
      hα0_mem, hα1_mem, hα2_mem, hα3_mem, h01, h02, h12,
      hx0_ne, hx1_ne, hx2_ne, hx3_ne, hx_sum, hgcd_x, hx01, hx02, hx03, hsub, hi₀,
      hQ_le, hrad_le, hratio hα1_mem rfl hx₁, hratio hα2_mem rfl hx₂⟩

private theorem prod_active_primes_rpow_bound_pq {k : ℕ}
    (q L : Fin k → ℕ) (hL : ∀ j, 1 ≤ L j)
    (A : Finset (Fin k)) {U : ℕ} (hU : 1 ≤ U) (hQ_le : ∀ j ∈ A, q j ^ L j ≤ U) :
    (∏ j ∈ A, (q j : ℝ)) ≤ (U : ℝ) ^ (∑ j : Fin k, (1 : ℝ) / (L j : ℝ)) := by
  have hL_rpos : ∀ j : Fin k, (0 : ℝ) < (L j : ℝ) := fun j ↦ Nat.cast_pos.mpr (by have := hL j; omega)
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
  have h1 : ∀ j ∈ A, (q j : ℝ) ≤ (U : ℝ) ^ ((1 : ℝ) / (L j : ℝ)) := by
    intro j hj
    have hle_r : (q j : ℝ) ^ (L j : ℝ) ≤ (U : ℝ) := by
      have hcast : ((q j ^ L j : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast hQ_le j hj
      rwa [Nat.cast_pow, ← Real.rpow_natCast] at hcast
    have hpow := Real.rpow_le_rpow (by positivity) hle_r
      (show (0 : ℝ) ≤ 1 / (L j : ℝ) by have := hL_rpos j; positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (hL_rpos j).ne', Real.rpow_one] at hpow
    exact hpow
  have h2 : (∏ j ∈ A, (q j : ℝ)) ≤ ∏ j ∈ A, (U : ℝ) ^ ((1 : ℝ) / (L j : ℝ)) :=
    Finset.prod_le_prod₀ (fun j _ ↦ by positivity) h1
  rw [← Real.rpow_sum_of_pos hU_pos] at h2
  have hsum_le : ∑ j ∈ A, (1 : ℝ) / (L j : ℝ) ≤ ∑ j : Fin k, (1 : ℝ) / (L j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun j _ _ ↦ by have := hL_rpos j; positivity)
  exact h2.trans (Real.rpow_le_rpow_of_exponent_le hU_ge1 hsum_le)

private theorem inv_sum_pos_of_card_four_pq {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hcard : P.support.card = 4) (L : Fin k → ℕ) (hL : ∀ j, 1 ≤ L j) :
    0 < ∑ j : Fin k, (1 : ℝ) / (L j : ℝ) := by
  obtain ⟨α₀, s, hα₀s, _, hscard⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨α₁, _, _, _, _, _, hs_eq⟩ := Finset.card_eq_three.mp hscard
  have h01 : α₀ ≠ α₁ := fun h ↦ (hs_eq ▸ hα₀s) (h ▸ Finset.mem_insert_self _ _)
  have hex : ∃ j₀ : Fin k, α₀ j₀ ≠ α₁ j₀ := by
    by_contra hall; push Not at hall; exact h01 (Finsupp.ext hall)
  obtain ⟨j₀, _⟩ := hex
  have hj₀_pos : (0 : ℝ) < (1 : ℝ) / (L j₀ : ℝ) := by
    have : (0 : ℝ) < (L j₀ : ℝ) := Nat.cast_pos.mpr (by have := hL j₀; omega)
    positivity
  exact lt_of_lt_of_le hj₀_pos
    (Finset.single_le_sum (f := fun j : Fin k ↦ (1 : ℝ) / (L j : ℝ))
      (fun j _ ↦ by have : (0 : ℝ) < (L j : ℝ) := Nat.cast_pos.mpr (by have := hL j; omega); positivity)
      (Finset.mem_univ j₀))

private theorem rpow_collapse_bound_pq {X C_r B S c δ : ℝ}
    (hX : 0 < X) (hC : 0 < C_r) (hδ : 0 < δ)
    (hδ_eq : δ = 1 - c * S)
    (hle : X ≤ B * (C_r * (C_r * X) ^ S) ^ c) :
    X ≤ (B * C_r ^ (c * (1 + S))) ^ (1 / δ) := by
  have hCX_pos : 0 < C_r * X := mul_pos hC hX
  have hpow_eq : (C_r * (C_r * X) ^ S) ^ c = C_r ^ (c * (1 + S)) * X ^ (c * S) := by
    calc (C_r * (C_r * X) ^ S) ^ c
        = C_r ^ c * ((C_r * X) ^ S) ^ c := Real.mul_rpow hC.le (by positivity)
      _ = C_r ^ c * (C_r * X) ^ (S * c) := by rw [← Real.rpow_mul hCX_pos.le]
      _ = C_r ^ c * (C_r ^ (S * c) * X ^ (S * c)) := by rw [Real.mul_rpow hC.le hX.le]
      _ = (C_r ^ c * C_r ^ (c * S)) * X ^ (c * S) := by rw [mul_comm S c]; ring
      _ = C_r ^ (c * (1 + S)) * X ^ (c * S) := by
          rw [← Real.rpow_add hC]; congr 2; ring
  rw [hpow_eq] at hle
  have hXδ : X ^ δ ≤ B * C_r ^ (c * (1 + S)) := by
    have hmul : X ^ δ * X ^ (c * S) = X := by
      rw [← Real.rpow_add hX, hδ_eq, sub_add_cancel, Real.rpow_one]
    have hpos : 0 < X ^ (c * S) := Real.rpow_pos_of_pos hX _
    have hle' : X ^ δ * X ^ (c * S) ≤ (B * C_r ^ (c * (1 + S))) * X ^ (c * S) := by
      rw [hmul]; linarith
    exact le_of_mul_le_mul_right hle' hpos
  have hpow := Real.rpow_le_rpow (by positivity) hXδ (show (0 : ℝ) ≤ 1 / δ by positivity)
  rw [← Real.rpow_mul hX.le, mul_one_div_cancel hδ.ne', Real.rpow_one] at hpow
  exact hpow

/-- **All-Dimension Quadrinomial (`card = 4`) `Poly = 0` Elimination under `FourTermABC` ALONE**:
for ANY `k : ℕ`, ANY `P : MvPolynomial (Fin k) ℤ` with `P.support.card = 4`, and ANY exponent
tuple `L : Fin k → ℕ` with `∀ j, 1 ≤ L j` and `∑ j, 1 / L j < 1 / 3`, there exists `M` such that
every pairwise distinct prime tuple vanishing on `P(1/q₀^{L₀}, …, 1/q_{k-1}^{L_{k-1}}) = 0`
satisfies `∃ i : Fin k, q i ≤ M`. -/
theorem mvPolynomial_fink_card_four_elim_of_four_term_abc
    (K4 : ℝ → ℝ) (h4ABC : FourTermABCConjectureStmt K4)
    {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (hcard : P.support.card = 4)
    (L : Fin k → ℕ) (hL : ∀ j, 1 ≤ L j)
    (hinv : ∑ j : Fin k, (1 : ℝ) / (L j : ℝ) < 1 / 3) :
    ∃ M : ℕ, ∀ q : Fin k → ℕ, (∀ i, (q i).Prime) → Function.Injective q →
      MvPolynomial.aeval (fun i : Fin k ↦ ((q i ^ L i : ℚ)⁻¹)) P = 0 →
      ∃ i : Fin k, q i ≤ M := by
  set C_prod : ℕ := ∏ α ∈ P.support, (P.coeff α).natAbs
  have hC_pos : 0 < C_prod := Finset.prod_pos fun α hα ↦
    Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hα)
  have hC_rpos : (0 : ℝ) < (C_prod : ℝ) := Nat.cast_pos.mpr hC_pos
  set S : ℝ := ∑ j : Fin k, (1 : ℝ) / (L j : ℝ)
  have hS_pos : 0 < S := inv_sum_pos_of_card_four_pq P hcard L hL
  set ε : ℝ := (1 - 3 * S) / (2 * S)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  set c : ℝ := 3 + ε
  set δ : ℝ := 1 - c * S
  have hδ_pos : 0 < δ := by
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hδ_eq : δ = (1 - 3 * S) / 2 := by simp only [δ, c, ε]; field_simp; ring
    rw [hδ_eq]; linarith
  obtain ⟨hK_pos, h4bound⟩ := h4ABC ε hε_pos
  set B_real : ℝ := K4 ε * (C_prod : ℝ) ^ (c * (1 + S))
  refine ⟨max (polyHeight P) (Nat.ceil ((C_prod : ℝ) * B_real ^ (1 / δ))), ?_⟩
  intro q hq hinj heval
  rcases quadrinomial_setup_pq P hcard L hL q hq hinj heval with ⟨i, hi⟩ | hprim
  · exact ⟨i, hi.trans (le_max_left _ _)⟩
  · obtain ⟨α₀, α₁, α₂, α₃, x₀, x₁, x₂, x₃, A, i₀,
      _, _, _, _, _, _, _, hx0_ne, hx1_ne, hx2_ne, hx3_ne, hx_sum, hgcd_x,
      _, _, _, hsub, hi₀, hQ_le, hrad_le, _, _⟩ := hprim
    set Xmax : ℕ := max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs)
    have hX_pos : 0 < Xmax :=
      lt_of_lt_of_le (Int.natAbs_pos.mpr hx0_ne) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hX_rpos : (0 : ℝ) < (Xmax : ℝ) := Nat.cast_pos.mpr hX_pos
    set L_list : List ℤ := [x₀, x₁, x₂, x₃]
    have hL_len : L_list.length = 4 := rfl
    have hL_ne : ∀ x ∈ L_list, x ≠ 0 := by
      intro x hx
      simp only [L_list, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hL_gcd : L_list.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 := by
      simpa only [L_list, List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right] using hgcd_x
    have hL_sum : L_list.sum = 0 := by
      simp only [L_list, List.sum_cons, List.sum_nil, add_zero]; linarith
    have hL_prod : (L_list.map Int.natAbs).prod =
        x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs := by
      simp only [L_list, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ring
    have hX_lt : (Xmax : ℝ) <
        K4 ε * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c := by
      have hterm : ∀ x ∈ L_list,
          (x.natAbs : ℝ) < K4 ε * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c := by
        intro x hx
        have h := h4bound L_list hL_len hL_ne hL_gcd hL_sum hsub x hx
        rwa [hL_prod] at h
      have h0 := hterm x₀ (by simp only [L_list, List.mem_cons, true_or])
      have h1 := hterm x₁ (by simp only [L_list, List.mem_cons, true_or, or_true])
      have h2 := hterm x₂ (by simp only [L_list, List.mem_cons, true_or, or_true])
      have h3 := hterm x₃ (by simp only [L_list, List.mem_cons, true_or, or_true])
      have hmax_cast : (Xmax : ℝ) = max (max (x₀.natAbs : ℝ) (x₁.natAbs : ℝ))
          (max (x₂.natAbs : ℝ) (x₃.natAbs : ℝ)) := by
        simp only [Xmax, Nat.cast_max]
      rw [hmax_cast]
      exact max_lt (max_lt h0 h1) (max_lt h2 h3)
    have hprod_q := prod_active_primes_rpow_bound_pq q L hL A
      (Nat.mul_pos hC_pos hX_pos) hQ_le
    have hrad_rle : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ≤
        (C_prod : ℝ) * ((C_prod : ℝ) * (Xmax : ℝ)) ^ S := by
      have hcast : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ≤
          (C_prod : ℝ) * ∏ j ∈ A, (q j : ℝ) := by
        have h : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ≤
            ((C_prod * ∏ j ∈ A, q j : ℕ) : ℝ) := by exact_mod_cast hrad_le
        simpa only [Nat.cast_mul, Nat.cast_prod] using h
      have hprod' : ∏ j ∈ A, (q j : ℝ) ≤ ((C_prod : ℝ) * (Xmax : ℝ)) ^ S := by
        simpa only [S, Nat.cast_mul] using hprod_q
      exact hcast.trans (mul_le_mul_of_nonneg_left hprod' hC_rpos.le)
    have hX_le_main : (Xmax : ℝ) ≤
        K4 ε * ((C_prod : ℝ) * ((C_prod : ℝ) * (Xmax : ℝ)) ^ S) ^ c :=
      hX_lt.le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hrad_rle (by dsimp only [c]; linarith)) hK_pos.le)
    have hX_le_B : (Xmax : ℝ) ≤ B_real ^ (1 / δ) :=
      rpow_collapse_bound_pq hX_rpos hC_rpos hδ_pos rfl hX_le_main
    have hqi0_le : q i₀ ≤ C_prod * Xmax :=
      (Nat.le_self_pow (by have := hL i₀; omega) (q i₀)).trans (hQ_le i₀ hi₀)
    have hqi0_rle : (q i₀ : ℝ) ≤ (C_prod : ℝ) * B_real ^ (1 / δ) := by
      calc (q i₀ : ℝ) ≤ ((C_prod * Xmax : ℕ) : ℝ) := by exact_mod_cast hqi0_le
        _ = (C_prod : ℝ) * (Xmax : ℝ) := by push_cast; rfl
        _ ≤ (C_prod : ℝ) * B_real ^ (1 / δ) := mul_le_mul_of_nonneg_left hX_le_B hC_rpos.le
    exact ⟨i₀, (Nat.cast_le.mp (hqi0_rle.trans (Nat.le_ceil _))).trans (le_max_right _ _)⟩

/-- **Unified `k = 3`, `card ≤ 4` Elimination under `EffectiveABC` + `FourTermABC`**:
combines unconditional `binomial_poly_coord_bounded` (`card ≤ 2`),
`mvPolynomial_fin3_le_three_terms_elim_of_effective_abc` (`card = 3`), and
`mvPolynomial_fink_card_four_elim_of_four_term_abc` (`card = 4`) whenever
`3 * (L 1 * L 2 + L 0 * L 2 + L 0 * L 1) < L 0 * L 1 * L 2`. -/
theorem mvPolynomial_fin3_le_four_terms_elim_of_abc_and_four_term_abc
    (K K4 : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (h4ABC : FourTermABCConjectureStmt K4)
    (P : MvPolynomial (Fin 3) ℤ) (hP : P ≠ 0) (hcard : P.support.card ≤ 4)
    (L : Fin 3 → ℕ) (hL : ∀ i, 1 ≤ L i)
    (hinv3 : 3 * (L 1 * L 2 + L 0 * L 2 + L 0 * L 1) < L 0 * L 1 * L 2) :
    ∃ M : ℕ, ∀ q : Fin 3 → ℕ, (∀ i, (q i).Prime) → Function.Injective q →
      MvPolynomial.aeval (fun i : Fin 3 ↦ ((q i ^ L i : ℚ)⁻¹)) P = 0 →
      ∃ i : Fin 3, q i ≤ M := by
  by_cases hcard2 : P.support.card ≤ 2
  · refine ⟨polyHeight P, fun q hq hinj heval ↦ ?_⟩
    obtain ⟨i, hi⟩ := binomial_poly_coord_bounded P hP hcard2 q L hq hinj hL heval
    exact ⟨i, (Nat.le_self_pow (by have := hL i; omega) (q i)).trans hi⟩
  · by_cases hcard3 : P.support.card ≤ 3
    · have hL3 : ∀ i : Fin 3, 3 ≤ L i := by
        have hL0 : 1 ≤ L 0 := hL 0
        have hL1 : 1 ≤ L 1 := hL 1
        have hL2 : 1 ≤ L 2 := hL 2
        intro i; fin_cases i
        · change 3 ≤ L 0
          by_contra hlt
          have hge : L 0 * (L 1 * L 2) ≤ 3 * (L 1 * L 2) := Nat.mul_le_mul_right _ (by omega)
          have hpos : 0 < L 0 * L 2 + L 0 * L 1 := by nlinarith
          nlinarith
        · change 3 ≤ L 1
          by_contra hlt
          have hge : L 1 * (L 0 * L 2) ≤ 3 * (L 0 * L 2) := Nat.mul_le_mul_right _ (by omega)
          have hpos : 0 < L 1 * L 2 + L 0 * L 1 := by nlinarith
          nlinarith
        · change 3 ≤ L 2
          by_contra hlt
          have hge : L 2 * (L 0 * L 1) ≤ 3 * (L 0 * L 1) := Nat.mul_le_mul_right _ (by omega)
          have hpos : 0 < L 1 * L 2 + L 0 * L 2 := by nlinarith
          nlinarith
      have hinv1 : L 1 * L 2 + L 0 * L 2 + L 0 * L 1 < L 0 * L 1 * L 2 := by omega
      exact mvPolynomial_fin3_le_three_terms_elim_of_effective_abc K hABC P hP hcard3 L hL3 hinv1
    · have hcard4 : P.support.card = 4 := by omega
      have hL_rpos : ∀ i : Fin 3, (0 : ℝ) < (L i : ℝ) :=
        fun i ↦ Nat.cast_pos.mpr (by have := hL i; omega)
      have hinv_r : ∑ j : Fin 3, (1 : ℝ) / (L j : ℝ) < 1 / 3 := by
        rw [Fin.sum_univ_three]
        have h0 := (hL_rpos 0).ne'
        have h1 := (hL_rpos 1).ne'
        have h2 := (hL_rpos 2).ne'
        have hden : (0 : ℝ) < 3 * ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ)) := by
          have := hL_rpos 0; have := hL_rpos 1; have := hL_rpos 2; positivity
        have heq : (1 : ℝ) / (L 0 : ℝ) + 1 / (L 1 : ℝ) + 1 / (L 2 : ℝ) =
            (3 * ((L 1 : ℝ) * (L 2 : ℝ) + (L 0 : ℝ) * (L 2 : ℝ) + (L 0 : ℝ) * (L 1 : ℝ))) /
              (3 * ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ))) := by
          field_simp
        have h13 : (1 : ℝ) / 3 = ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ)) /
            (3 * ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ))) := by field_simp
        rw [heq, h13, div_lt_div_iff_of_pos_right hden]
        exact_mod_cast hinv3
      exact mvPolynomial_fink_card_four_elim_of_four_term_abc K4 h4ABC P hcard4 L hL hinv_r

/-- **All-Dimension Quadrinomial Codimension-2 Curve Dichotomy under `MinimalFourTermException`**:
for ANY `k : ℕ`, `P : MvPolynomial (Fin k) ℤ` with `P.support.card = 4`, and `L : Fin k → ℕ`
with `∀ j, 1 ≤ L j` and `∑ j, 1 / L j < 1` (covering ALL Lock C `e₀ ≥ 2` triples including
`(5, 3, 3)` and Structural Wall #2 `(7, 3, 3)`), every pairwise distinct prime tuple vanishing on
`P(1/q₀^{L₀}, …, 1/q_{k-1}^{L_{k-1}}) = 0` either has a bounded prime `q i ≤ M` or lies on a
fixed nonzero exceptional projective-plane curve `P_exc(t₁ / t₀, t₂ / t₀) = 0`. -/
theorem mvPolynomial_fink_card_four_codim2_dichotomy_of_minimal_four_term
    (hM4 : MinimalFourTermExceptionStmt)
    {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (hcard : P.support.card = 4)
    (L : Fin k → ℕ) (hL : ∀ j, 1 ≤ L j)
    (hinv : ∑ j : Fin k, (1 : ℝ) / (L j : ℝ) < 1) :
    ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (M : ℕ), P_exc ≠ 0 ∧
      ∀ q : Fin k → ℕ, (∀ i, (q i).Prime) → Function.Injective q →
        MvPolynomial.aeval (fun i : Fin k ↦ ((q i ^ L i : ℚ)⁻¹)) P = 0 →
        (∃ i : Fin k, q i ≤ M) ∨
        ∃ α₀ α₁ α₂ : Fin k →₀ ℕ,
          α₀ ∈ P.support ∧ α₁ ∈ P.support ∧ α₂ ∈ P.support ∧
          α₀ ≠ α₁ ∧ α₀ ≠ α₂ ∧ α₁ ≠ α₂ ∧
          MvPolynomial.aeval (fun j : Fin 2 ↦
            if j = 0 then
              ((P.coeff α₁ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₁ i) /
              ((P.coeff α₀ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₀ i)
            else
              ((P.coeff α₂ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₂ i) /
              ((P.coeff α₀ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₀ i)) P_exc = 0 := by
  set C_prod : ℕ := ∏ α ∈ P.support, (P.coeff α).natAbs
  have hC_pos : 0 < C_prod := Finset.prod_pos fun α hα ↦
    Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hα)
  have hC_rpos : (0 : ℝ) < (C_prod : ℝ) := Nat.cast_pos.mpr hC_pos
  set S : ℝ := ∑ j : Fin k, (1 : ℝ) / (L j : ℝ)
  have hS_pos : 0 < S := inv_sum_pos_of_card_four_pq P hcard L hL
  set c : ℝ := (1 + S) / (2 * S)
  have hc_gt1 : 1 < c := by
    rw [show c = (1 + S) / (2 * S) from rfl, one_lt_div (by linarith)]
    linarith
  set δ : ℝ := 1 - c * S
  have hδ_pos : 0 < δ := by
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hδ_eq : δ = (1 - S) / 2 := by simp only [δ, c]; field_simp; ring
    rw [hδ_eq]; linarith
  obtain ⟨P_exc, C_exc, hP_exc, hC_exc_pos, hbound⟩ := hM4 c hc_gt1
  set B_real : ℝ := C_exc * (C_prod : ℝ) ^ (c * (1 + S))
  refine ⟨P_exc, max (polyHeight P) (Nat.ceil ((C_prod : ℝ) * B_real ^ (1 / δ))), hP_exc, ?_⟩
  intro q hq hinj heval
  rcases quadrinomial_setup_pq P hcard L hL q hq hinj heval with ⟨i, hi⟩ | hprim
  · exact Or.inl ⟨i, hi.trans (le_max_left _ _)⟩
  · obtain ⟨α₀, α₁, α₂, α₃, x₀, x₁, x₂, x₃, A, i₀,
      hα0, hα1, hα2, _, h01, h02, h12,
      hx0_ne, hx1_ne, hx2_ne, hx3_ne, hx_sum, hgcd_x, hx01, hx02, hx03, _, hi₀,
      hQ_le, hrad_le, hrat1, hrat2⟩ := hprim
    by_cases hzero : MvPolynomial.aeval (fun j : Fin 2 ↦
        if j = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) P_exc = 0
    · right
      refine ⟨α₀, α₁, α₂, hα0, hα1, hα2, h01, h02, h12, ?_⟩
      have hfun : (fun j : Fin 2 ↦
          if j = 0 then
            ((P.coeff α₁ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₁ i) /
            ((P.coeff α₀ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₀ i)
          else
            ((P.coeff α₂ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₂ i) /
            ((P.coeff α₀ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₀ i)) =
          (fun j : Fin 2 ↦ if j = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) := by
        funext j; fin_cases j
        · exact hrat1.symm
        · exact hrat2.symm
      rw [hfun]
      exact hzero
    · left
      set Xmax : ℕ := max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs)
      have hX_pos : 0 < Xmax :=
        lt_of_lt_of_le (Int.natAbs_pos.mpr hx0_ne) (le_trans (le_max_left _ _) (le_max_left _ _))
      have hX_rpos : (0 : ℝ) < (Xmax : ℝ) := Nat.cast_pos.mpr hX_pos
      have hX_le_exc : (Xmax : ℝ) ≤
          C_exc * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c := by
        simpa only [Xmax, Nat.cast_max] using
          hbound x₀ x₁ x₂ x₃ hx0_ne hx1_ne hx2_ne hx3_ne hgcd_x hx_sum hx01 hx02 hx03 hzero
      have hprod_q := prod_active_primes_rpow_bound_pq q L hL A
        (Nat.mul_pos hC_pos hX_pos) hQ_le
      have hrad_rle : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ≤
          (C_prod : ℝ) * ((C_prod : ℝ) * (Xmax : ℝ)) ^ S := by
        have hcast : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ≤
            (C_prod : ℝ) * ∏ j ∈ A, (q j : ℝ) := by
          have h : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ≤
              ((C_prod * ∏ j ∈ A, q j : ℕ) : ℝ) := by exact_mod_cast hrad_le
          simpa only [Nat.cast_mul, Nat.cast_prod] using h
        have hprod' : ∏ j ∈ A, (q j : ℝ) ≤ ((C_prod : ℝ) * (Xmax : ℝ)) ^ S := by
          simpa only [S, Nat.cast_mul] using hprod_q
        exact hcast.trans (mul_le_mul_of_nonneg_left hprod' hC_rpos.le)
      have hX_le_main : (Xmax : ℝ) ≤
          C_exc * ((C_prod : ℝ) * ((C_prod : ℝ) * (Xmax : ℝ)) ^ S) ^ c :=
        hX_le_exc.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hrad_rle (by linarith)) hC_exc_pos.le)
      have hX_le_B : (Xmax : ℝ) ≤ B_real ^ (1 / δ) :=
        rpow_collapse_bound_pq hX_rpos hC_rpos hδ_pos rfl hX_le_main
      have hqi0_le : q i₀ ≤ C_prod * Xmax :=
        (Nat.le_self_pow (by have := hL i₀; omega) (q i₀)).trans (hQ_le i₀ hi₀)
      have hqi0_rle : (q i₀ : ℝ) ≤ (C_prod : ℝ) * B_real ^ (1 / δ) := by
        calc (q i₀ : ℝ) ≤ ((C_prod * Xmax : ℕ) : ℝ) := by exact_mod_cast hqi0_le
          _ = (C_prod : ℝ) * (Xmax : ℝ) := by push_cast; rfl
          _ ≤ (C_prod : ℝ) * B_real ^ (1 / δ) := mul_le_mul_of_nonneg_left hX_le_B hC_rpos.le
      exact ⟨i₀, (Nat.cast_le.mp (hqi0_rle.trans (Nat.le_ceil _))).trans (le_max_right _ _)⟩

/-! ### Block 2 — Unconditional Diagonal Quadrinomial Finiteness & Exact Curve Equivalences -/

private theorem inv_bound_of_int_linear_eq_pq {a b : ℤ} {N : ℕ}
    (hb : b ≠ 0) (hN : 0 < N) (heq : (a : ℚ) * ((N : ℚ)⁻¹) + (b : ℚ) = 0) :
    N ≤ a.natAbs := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul : (a : ℚ) + (b : ℚ) * (N : ℚ) = 0 := by
    have h := congrArg (· * (N : ℚ)) heq
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hNq, mul_one] at h
    exact h
  have hz : a + b * (N : ℤ) = 0 := by exact_mod_cast hmul
  have habs : a.natAbs = b.natAbs * N := by
    have h1 : a = -(b * (N : ℤ)) := by linarith
    rw [h1, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  calc N = 1 * N := (one_mul N).symm
    _ ≤ b.natAbs * N := Nat.mul_le_mul_right N hb1
    _ = a.natAbs := habs.symm

private theorem diagonal_two_var_unconditional_bound_pq
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (heq : (a : ℚ) * ((p ^ A : ℚ)⁻¹) + (b : ℚ) * ((q ^ B : ℚ)⁻¹) + (c : ℚ) = 0) :
    p ≤ (a.natAbs + b.natAbs) ^ 2 ∧ q ≤ (a.natAbs + b.natAbs) ^ 2 := by
  have hpA_pos : 0 < p ^ A := pow_pos hp.pos A
  have hqB_pos : 0 < q ^ B := pow_pos hq.pos B
  have hpAq : (p ^ A : ℚ) ≠ 0 := pow_ne_zero A (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hqBq : (q ^ B : ℚ) ≠ 0 := pow_ne_zero B (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hclear_q : (a : ℚ) * (q ^ B : ℚ) + (b : ℚ) * (p ^ A : ℚ) +
      (c : ℚ) * ((p ^ A : ℚ) * (q ^ B : ℚ)) = 0 := by
    have h := congrArg (· * ((p ^ A : ℚ) * (q ^ B : ℚ))) heq
    rw [zero_mul] at h
    have hsimp : ((a : ℚ) * ((p ^ A : ℚ)⁻¹) + (b : ℚ) * ((q ^ B : ℚ)⁻¹) + (c : ℚ)) *
        ((p ^ A : ℚ) * (q ^ B : ℚ)) =
        (a : ℚ) * (q ^ B : ℚ) + (b : ℚ) * (p ^ A : ℚ) +
          (c : ℚ) * ((p ^ A : ℚ) * (q ^ B : ℚ)) := by
      field_simp
    rwa [hsimp] at h
  have hclear : a * ((q ^ B : ℕ) : ℤ) + b * ((p ^ A : ℕ) : ℤ) +
      c * ((p ^ A * q ^ B : ℕ) : ℤ) = 0 := by
    have hcast : ((a * ((q ^ B : ℕ) : ℤ) + b * ((p ^ A : ℕ) : ℤ) +
        c * ((p ^ A * q ^ B : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast; exact hclear_q
    exact_mod_cast hcast
  have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  have hM_le_sq : a.natAbs + b.natAbs ≤ (a.natAbs + b.natAbs) ^ 2 := by nlinarith
  by_cases hc : c = 0
  · rw [hc, zero_mul, add_zero] at hclear
    have habs : a.natAbs * q ^ B = b.natAbs * p ^ A := by
      have h1 : a * ((q ^ B : ℕ) : ℤ) = -(b * ((p ^ A : ℕ) : ℤ)) := by linarith
      have h2 := congrArg Int.natAbs h1
      simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using h2
    have hcop : Nat.Coprime (p ^ A) (q ^ B) :=
      ((Nat.coprime_primes hp hq).mpr hne).pow A B
    have hpA_dvd : p ^ A ∣ a.natAbs := hcop.dvd_of_dvd_mul_right ⟨b.natAbs, by rw [habs, mul_comm]⟩
    have hqB_dvd : q ^ B ∣ b.natAbs :=
      hcop.symm.dvd_of_dvd_mul_right ⟨a.natAbs, by rw [← habs, mul_comm]⟩
    have hp_le : p ≤ a.natAbs :=
      (Nat.le_self_pow (by omega) p).trans (Nat.le_of_dvd ha1 hpA_dvd)
    have hq_le : q ≤ b.natAbs :=
      (Nat.le_self_pow (by omega) q).trans (Nat.le_of_dvd hb1 hqB_dvd)
    exact ⟨by omega, by omega⟩
  · set M : ℕ := a.natAbs + b.natAbs
    have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
    have hnat_ineq : p ^ A * q ^ B ≤ a.natAbs * q ^ B + b.natAbs * p ^ A := by
      have h1 : c * ((p ^ A * q ^ B : ℕ) : ℤ) =
          -(a * ((q ^ B : ℕ) : ℤ) + b * ((p ^ A : ℕ) : ℤ)) := by linarith
      have h2 : c.natAbs * (p ^ A * q ^ B) =
          (a * ((q ^ B : ℕ) : ℤ) + b * ((p ^ A : ℕ) : ℤ)).natAbs := by
        have := congrArg Int.natAbs h1
        simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using this
      have h3 : (a * ((q ^ B : ℕ) : ℤ) + b * ((p ^ A : ℕ) : ℤ)).natAbs ≤
          a.natAbs * q ^ B + b.natAbs * p ^ A := by
        have htri := Int.natAbs_add_le (a * ((q ^ B : ℕ) : ℤ)) (b * ((p ^ A : ℕ) : ℤ))
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using htri
      calc p ^ A * q ^ B = 1 * (p ^ A * q ^ B) := (one_mul _).symm
        _ ≤ c.natAbs * (p ^ A * q ^ B) := Nat.mul_le_mul_right _ hc1
        _ ≤ a.natAbs * q ^ B + b.natAbs * p ^ A := h2.symm ▸ h3
    have hmin_le : p ^ A ≤ M ∨ q ^ B ≤ M := by
      by_contra hno
      push Not at hno
      have hlt1 : a.natAbs * (M * q ^ B) < a.natAbs * (p ^ A * q ^ B) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hno.1 hqB_pos) ha1
      have hlt2 : b.natAbs * (M * p ^ A) < b.natAbs * (p ^ A * q ^ B) := by
        rw [mul_comm (p ^ A) (q ^ B)]
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hno.2 hpA_pos) hb1
      have hM_mul : M * (a.natAbs * q ^ B + b.natAbs * p ^ A) < M * (p ^ A * q ^ B) := by
        have hL : M * (a.natAbs * q ^ B + b.natAbs * p ^ A) =
            a.natAbs * (M * q ^ B) + b.natAbs * (M * p ^ A) := by ring
        have hR : M * (p ^ A * q ^ B) =
            a.natAbs * (p ^ A * q ^ B) + b.natAbs * (p ^ A * q ^ B) := by dsimp only [M]; ring
        omega
      have hM_ge : M * (p ^ A * q ^ B) ≤ M * (a.natAbs * q ^ B + b.natAbs * p ^ A) :=
        Nat.mul_le_mul_left M hnat_ineq
      omega
    rcases hmin_le with hpA_le | hqB_le
    · have hp_le : p ≤ M ^ 2 :=
        ((Nat.le_self_pow (by omega) p).trans hpA_le).trans hM_le_sq
      have hlin : ((b * ((p ^ A : ℕ) : ℤ) : ℤ) : ℚ) * ((q ^ B : ℕ) : ℚ)⁻¹ +
          ((c * ((p ^ A : ℕ) : ℤ) + a : ℤ) : ℚ) = 0 := by
        have h := congrArg (· * (p ^ A : ℚ)) heq
        rw [zero_mul] at h
        push_cast
        have hrew : ((a : ℚ) * ((p ^ A : ℚ)⁻¹) + (b : ℚ) * ((q ^ B : ℚ)⁻¹) + (c : ℚ)) *
            (p ^ A : ℚ) =
            (b : ℚ) * (p ^ A : ℚ) * ((q ^ B : ℚ)⁻¹) + ((c : ℚ) * (p ^ A : ℚ) + (a : ℚ)) := by
          field_simp; ring
        rwa [hrew] at h
      have hconst_ne : c * ((p ^ A : ℕ) : ℤ) + a ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero, add_zero] at hlin
        have hne_lhs : ((b * ((p ^ A : ℕ) : ℤ) : ℤ) : ℚ) * ((q ^ B : ℕ) : ℚ)⁻¹ ≠ 0 := by
          push_cast
          exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hb) hpAq) (inv_ne_zero hqBq)
        exact hne_lhs hlin
      have hqB_le' : q ^ B ≤ (b * ((p ^ A : ℕ) : ℤ)).natAbs :=
        inv_bound_of_int_linear_eq_pq hconst_ne hqB_pos hlin
      have hq_le : q ≤ M ^ 2 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hqB_le'
        calc q ≤ q ^ B := Nat.le_self_pow (by omega) q
          _ ≤ b.natAbs * p ^ A := hqB_le'
          _ ≤ M * M := Nat.mul_le_mul (by omega) hpA_le
          _ = M ^ 2 := by ring
      exact ⟨hp_le, hq_le⟩
    · have hq_le : q ≤ M ^ 2 :=
        ((Nat.le_self_pow (by omega) q).trans hqB_le).trans hM_le_sq
      have hlin : ((a * ((q ^ B : ℕ) : ℤ) : ℤ) : ℚ) * ((p ^ A : ℕ) : ℚ)⁻¹ +
          ((c * ((q ^ B : ℕ) : ℤ) + b : ℤ) : ℚ) = 0 := by
        have h := congrArg (· * (q ^ B : ℚ)) heq
        rw [zero_mul] at h
        push_cast
        have hrew : ((a : ℚ) * ((p ^ A : ℚ)⁻¹) + (b : ℚ) * ((q ^ B : ℚ)⁻¹) + (c : ℚ)) *
            (q ^ B : ℚ) =
            (a : ℚ) * (q ^ B : ℚ) * ((p ^ A : ℚ)⁻¹) + ((c : ℚ) * (q ^ B : ℚ) + (b : ℚ)) := by
          field_simp; ring
        rwa [hrew] at h
      have hconst_ne : c * ((q ^ B : ℕ) : ℤ) + b ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero, add_zero] at hlin
        have hne_lhs : ((a * ((q ^ B : ℕ) : ℤ) : ℤ) : ℚ) * ((p ^ A : ℕ) : ℚ)⁻¹ ≠ 0 := by
          push_cast
          exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ha) hqBq) (inv_ne_zero hpAq)
        exact hne_lhs hlin
      have hpA_le' : p ^ A ≤ (a * ((q ^ B : ℕ) : ℤ)).natAbs :=
        inv_bound_of_int_linear_eq_pq hconst_ne hpA_pos hlin
      have hp_le : p ≤ M ^ 2 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hpA_le'
        calc p ≤ p ^ A := Nat.le_self_pow (by omega) p
          _ ≤ a.natAbs * q ^ B := hpA_le'
          _ ≤ M * M := Nat.mul_le_mul (by omega) hqB_le
          _ = M ^ 2 := by ring
      exact ⟨hp_le, hq_le⟩

/-- **100% Unconditional Diagonal Quadrinomial Finiteness (ZERO Conjectures)**:
for any nonzero `c₀, c₁, c₂, c₃ : ℤ` and any exponents `A, B, C ≥ 1`, every pairwise distinct
prime triple `(q₀, q₁, q₂)` satisfying `c₀ / q₀^A + c₁ / q₁^B + c₂ / q₂^C + c₃ = 0` is
uniformly bounded by `M = (|c₀| + |c₁| + |c₂|) ^ 4` in ALL THREE coordinates. -/
theorem diagonal_quadrinomial_unconditional_finite
    (c₀ c₁ c₂ c₃ : ℤ) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (A B C : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ∃ M : ℕ, ∀ q₀ q₁ q₂ : ℕ, q₀.Prime → q₁.Prime → q₂.Prime →
      q₀ ≠ q₁ → q₀ ≠ q₂ → q₁ ≠ q₂ →
      (c₀ : ℚ) * ((q₀ ^ A : ℚ)⁻¹) + (c₁ : ℚ) * ((q₁ ^ B : ℚ)⁻¹) +
        (c₂ : ℚ) * ((q₂ ^ C : ℚ)⁻¹) + (c₃ : ℚ) = 0 →
      q₀ ≤ M ∧ q₁ ≤ M ∧ q₂ ≤ M := by
  set M₁ : ℕ := c₀.natAbs + c₁.natAbs + c₂.natAbs
  have ha0 : 1 ≤ c₀.natAbs := Int.natAbs_pos.mpr hc₀
  have ha1 : 1 ≤ c₁.natAbs := Int.natAbs_pos.mpr hc₁
  have ha2 : 1 ≤ c₂.natAbs := Int.natAbs_pos.mpr hc₂
  have ha3 : 1 ≤ c₃.natAbs := Int.natAbs_pos.mpr hc₃
  have hM1_le_pow4 : M₁ ≤ M₁ ^ 4 := Nat.le_self_pow (by decide) M₁
  refine ⟨M₁ ^ 4, fun q₀ q₁ q₂ hq₀ hq₁ hq₂ h01 h02 h12 heq ↦ ?_⟩
  set X : ℕ := q₀ ^ A
  set Y : ℕ := q₁ ^ B
  set Z : ℕ := q₂ ^ C
  have hX_pos : 0 < X := pow_pos hq₀.pos A
  have hY_pos : 0 < Y := pow_pos hq₁.pos B
  have hZ_pos : 0 < Z := pow_pos hq₂.pos C
  have hXq : (X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hX_pos.ne'
  have hYq : (Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hY_pos.ne'
  have hZq : (Z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hZ_pos.ne'
  have heq' : (c₀ : ℚ) * ((X : ℚ)⁻¹) + (c₁ : ℚ) * ((Y : ℚ)⁻¹) +
      (c₂ : ℚ) * ((Z : ℚ)⁻¹) + (c₃ : ℚ) = 0 := by
    simpa only [X, Y, Z, Nat.cast_pow] using heq
  have hclear_q : (c₀ : ℚ) * ((Y : ℚ) * (Z : ℚ)) + (c₁ : ℚ) * ((X : ℚ) * (Z : ℚ)) +
      (c₂ : ℚ) * ((X : ℚ) * (Y : ℚ)) + (c₃ : ℚ) * ((X : ℚ) * (Y : ℚ) * (Z : ℚ)) = 0 := by
    have h := congrArg (· * ((X : ℚ) * (Y : ℚ) * (Z : ℚ))) heq'
    rw [zero_mul] at h
    have hrew : ((c₀ : ℚ) * ((X : ℚ)⁻¹) + (c₁ : ℚ) * ((Y : ℚ)⁻¹) +
        (c₂ : ℚ) * ((Z : ℚ)⁻¹) + (c₃ : ℚ)) * ((X : ℚ) * (Y : ℚ) * (Z : ℚ)) =
        (c₀ : ℚ) * ((Y : ℚ) * (Z : ℚ)) + (c₁ : ℚ) * ((X : ℚ) * (Z : ℚ)) +
          (c₂ : ℚ) * ((X : ℚ) * (Y : ℚ)) + (c₃ : ℚ) * ((X : ℚ) * (Y : ℚ) * (Z : ℚ)) := by
      field_simp
    rwa [hrew] at h
  have hclear : c₀ * ((Y * Z : ℕ) : ℤ) + c₁ * ((X * Z : ℕ) : ℤ) +
      c₂ * ((X * Y : ℕ) : ℤ) + c₃ * ((X * Y * Z : ℕ) : ℤ) = 0 := by
    have hcast : ((c₀ * ((Y * Z : ℕ) : ℤ) + c₁ * ((X * Z : ℕ) : ℤ) +
        c₂ * ((X * Y : ℕ) : ℤ) + c₃ * ((X * Y * Z : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast; exact hclear_q
    exact_mod_cast hcast
  have hnat_ineq : X * Y * Z ≤
      c₀.natAbs * (Y * Z) + c₁.natAbs * (X * Z) + c₂.natAbs * (X * Y) := by
    have h1 : c₃ * ((X * Y * Z : ℕ) : ℤ) =
        -(c₀ * ((Y * Z : ℕ) : ℤ) + c₁ * ((X * Z : ℕ) : ℤ) + c₂ * ((X * Y : ℕ) : ℤ)) := by
      linarith
    have h2 : c₃.natAbs * (X * Y * Z) =
        (c₀ * ((Y * Z : ℕ) : ℤ) + c₁ * ((X * Z : ℕ) : ℤ) + c₂ * ((X * Y : ℕ) : ℤ)).natAbs := by
      have := congrArg Int.natAbs h1
      simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using this
    have h3 : (c₀ * ((Y * Z : ℕ) : ℤ) + c₁ * ((X * Z : ℕ) : ℤ) + c₂ * ((X * Y : ℕ) : ℤ)).natAbs ≤
        c₀.natAbs * (Y * Z) + c₁.natAbs * (X * Z) + c₂.natAbs * (X * Y) := by
      have htri1 := Int.natAbs_add_le
        (c₀ * ((Y * Z : ℕ) : ℤ) + c₁ * ((X * Z : ℕ) : ℤ)) (c₂ * ((X * Y : ℕ) : ℤ))
      have htri2 := Int.natAbs_add_le (c₀ * ((Y * Z : ℕ) : ℤ)) (c₁ * ((X * Z : ℕ) : ℤ))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri1 htri2
      omega
    calc X * Y * Z = 1 * (X * Y * Z) := (one_mul _).symm
      _ ≤ c₃.natAbs * (X * Y * Z) := Nat.mul_le_mul_right _ ha3
      _ ≤ c₀.natAbs * (Y * Z) + c₁.natAbs * (X * Z) + c₂.natAbs * (X * Y) := h2.symm ▸ h3
  have hmin_le : X ≤ M₁ ∨ Y ≤ M₁ ∨ Z ≤ M₁ := by
    by_contra hno
    push Not at hno
    obtain ⟨hX_gt, hY_gt, hZ_gt⟩ := hno
    have hlt0 : c₀.natAbs * (M₁ * (Y * Z)) < c₀.natAbs * (X * Y * Z) := by
      rw [show X * Y * Z = X * (Y * Z) by ring]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hX_gt (Nat.mul_pos hY_pos hZ_pos)) ha0
    have hlt1 : c₁.natAbs * (M₁ * (X * Z)) < c₁.natAbs * (X * Y * Z) := by
      rw [show X * Y * Z = Y * (X * Z) by ring]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hY_gt (Nat.mul_pos hX_pos hZ_pos)) ha1
    have hlt2 : c₂.natAbs * (M₁ * (X * Y)) < c₂.natAbs * (X * Y * Z) := by
      rw [show X * Y * Z = Z * (X * Y) by ring]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hZ_gt (Nat.mul_pos hX_pos hY_pos)) ha2
    have hM_mul : M₁ * (c₀.natAbs * (Y * Z) + c₁.natAbs * (X * Z) + c₂.natAbs * (X * Y)) <
        M₁ * (X * Y * Z) := by
      have hL : M₁ * (c₀.natAbs * (Y * Z) + c₁.natAbs * (X * Z) + c₂.natAbs * (X * Y)) =
          c₀.natAbs * (M₁ * (Y * Z)) + c₁.natAbs * (M₁ * (X * Z)) +
            c₂.natAbs * (M₁ * (X * Y)) := by ring
      have hR : M₁ * (X * Y * Z) =
          c₀.natAbs * (X * Y * Z) + c₁.natAbs * (X * Y * Z) + c₂.natAbs * (X * Y * Z) := by
        dsimp only [M₁]; ring
      omega
    have hM_ge : M₁ * (X * Y * Z) ≤
        M₁ * (c₀.natAbs * (Y * Z) + c₁.natAbs * (X * Z) + c₂.natAbs * (X * Y)) :=
      Nat.mul_le_mul_left M₁ hnat_ineq
    omega
  rcases hmin_le with hX_le | hY_le | hZ_le
  · have hq0_le : q₀ ≤ M₁ ^ 4 := ((Nat.le_self_pow (by omega) q₀).trans hX_le).trans hM1_le_pow4
    have h2 : ((c₁ * (X : ℤ) : ℤ) : ℚ) * ((q₁ ^ B : ℚ)⁻¹) +
        ((c₂ * (X : ℤ) : ℤ) : ℚ) * ((q₂ ^ C : ℚ)⁻¹) + ((c₃ * (X : ℤ) + c₀ : ℤ) : ℚ) = 0 := by
      have h := congrArg (· * (X : ℚ)) heq'
      rw [zero_mul] at h
      have hrew : ((c₀ : ℚ) * ((X : ℚ)⁻¹) + (c₁ : ℚ) * ((Y : ℚ)⁻¹) +
          (c₂ : ℚ) * ((Z : ℚ)⁻¹) + (c₃ : ℚ)) * (X : ℚ) =
          ((c₁ * (X : ℤ) : ℤ) : ℚ) * ((q₁ ^ B : ℚ)⁻¹) +
            ((c₂ * (X : ℤ) : ℤ) : ℚ) * ((q₂ ^ C : ℚ)⁻¹) + ((c₃ * (X : ℤ) + c₀ : ℤ) : ℚ) := by
        simp only [Y, Z]; push_cast; field_simp; ring
      rwa [hrew] at h
    obtain ⟨hq1_b, hq2_b⟩ := diagonal_two_var_unconditional_bound_pq
      (mul_ne_zero hc₁ (Int.natCast_ne_zero.mpr hX_pos.ne'))
      (mul_ne_zero hc₂ (Int.natCast_ne_zero.mpr hX_pos.ne')) hB hC hq₁ hq₂ h12 h2
    have hsq_le : ((c₁ * (X : ℤ)).natAbs + (c₂ * (X : ℤ)).natAbs) ^ 2 ≤ M₁ ^ 4 := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      have hbase : c₁.natAbs * X + c₂.natAbs * X ≤ M₁ ^ 2 := by
        calc c₁.natAbs * X + c₂.natAbs * X = (c₁.natAbs + c₂.natAbs) * X := by ring
          _ ≤ M₁ * M₁ := Nat.mul_le_mul (by omega) hX_le
          _ = M₁ ^ 2 := by ring
      calc (c₁.natAbs * X + c₂.natAbs * X) ^ 2 ≤ (M₁ ^ 2) ^ 2 := Nat.pow_le_pow_left hbase 2
        _ = M₁ ^ 4 := by ring
    exact ⟨hq0_le, hq1_b.trans hsq_le, hq2_b.trans hsq_le⟩
  · have hq1_le : q₁ ≤ M₁ ^ 4 := ((Nat.le_self_pow (by omega) q₁).trans hY_le).trans hM1_le_pow4
    have h2 : ((c₀ * (Y : ℤ) : ℤ) : ℚ) * ((q₀ ^ A : ℚ)⁻¹) +
        ((c₂ * (Y : ℤ) : ℤ) : ℚ) * ((q₂ ^ C : ℚ)⁻¹) + ((c₃ * (Y : ℤ) + c₁ : ℤ) : ℚ) = 0 := by
      have h := congrArg (· * (Y : ℚ)) heq'
      rw [zero_mul] at h
      have hrew : ((c₀ : ℚ) * ((X : ℚ)⁻¹) + (c₁ : ℚ) * ((Y : ℚ)⁻¹) +
          (c₂ : ℚ) * ((Z : ℚ)⁻¹) + (c₃ : ℚ)) * (Y : ℚ) =
          ((c₀ * (Y : ℤ) : ℤ) : ℚ) * ((q₀ ^ A : ℚ)⁻¹) +
            ((c₂ * (Y : ℤ) : ℤ) : ℚ) * ((q₂ ^ C : ℚ)⁻¹) + ((c₃ * (Y : ℤ) + c₁ : ℤ) : ℚ) := by
        simp only [X, Z]; push_cast; field_simp; ring
      rwa [hrew] at h
    obtain ⟨hq0_b, hq2_b⟩ := diagonal_two_var_unconditional_bound_pq
      (mul_ne_zero hc₀ (Int.natCast_ne_zero.mpr hY_pos.ne'))
      (mul_ne_zero hc₂ (Int.natCast_ne_zero.mpr hY_pos.ne')) hA hC hq₀ hq₂ h02 h2
    have hsq_le : ((c₀ * (Y : ℤ)).natAbs + (c₂ * (Y : ℤ)).natAbs) ^ 2 ≤ M₁ ^ 4 := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      have hbase : c₀.natAbs * Y + c₂.natAbs * Y ≤ M₁ ^ 2 := by
        calc c₀.natAbs * Y + c₂.natAbs * Y = (c₀.natAbs + c₂.natAbs) * Y := by ring
          _ ≤ M₁ * M₁ := Nat.mul_le_mul (by omega) hY_le
          _ = M₁ ^ 2 := by ring
      calc (c₀.natAbs * Y + c₂.natAbs * Y) ^ 2 ≤ (M₁ ^ 2) ^ 2 := Nat.pow_le_pow_left hbase 2
        _ = M₁ ^ 4 := by ring
    exact ⟨hq0_b.trans hsq_le, hq1_le, hq2_b.trans hsq_le⟩
  · have hq2_le : q₂ ≤ M₁ ^ 4 := ((Nat.le_self_pow (by omega) q₂).trans hZ_le).trans hM1_le_pow4
    have h2 : ((c₀ * (Z : ℤ) : ℤ) : ℚ) * ((q₀ ^ A : ℚ)⁻¹) +
        ((c₁ * (Z : ℤ) : ℤ) : ℚ) * ((q₁ ^ B : ℚ)⁻¹) + ((c₃ * (Z : ℤ) + c₂ : ℤ) : ℚ) = 0 := by
      have h := congrArg (· * (Z : ℚ)) heq'
      rw [zero_mul] at h
      have hrew : ((c₀ : ℚ) * ((X : ℚ)⁻¹) + (c₁ : ℚ) * ((Y : ℚ)⁻¹) +
          (c₂ : ℚ) * ((Z : ℚ)⁻¹) + (c₃ : ℚ)) * (Z : ℚ) =
          ((c₀ * (Z : ℤ) : ℤ) : ℚ) * ((q₀ ^ A : ℚ)⁻¹) +
            ((c₁ * (Z : ℤ) : ℤ) : ℚ) * ((q₁ ^ B : ℚ)⁻¹) + ((c₃ * (Z : ℤ) + c₂ : ℤ) : ℚ) := by
        simp only [X, Y]; push_cast; field_simp; ring
      rwa [hrew] at h
    obtain ⟨hq0_b, hq1_b⟩ := diagonal_two_var_unconditional_bound_pq
      (mul_ne_zero hc₀ (Int.natCast_ne_zero.mpr hZ_pos.ne'))
      (mul_ne_zero hc₁ (Int.natCast_ne_zero.mpr hZ_pos.ne')) hA hB hq₀ hq₁ h01 h2
    have hsq_le : ((c₀ * (Z : ℤ)).natAbs + (c₁ * (Z : ℤ)).natAbs) ^ 2 ≤ M₁ ^ 4 := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      have hbase : c₀.natAbs * Z + c₁.natAbs * Z ≤ M₁ ^ 2 := by
        calc c₀.natAbs * Z + c₁.natAbs * Z = (c₀.natAbs + c₁.natAbs) * Z := by ring
          _ ≤ M₁ * M₁ := Nat.mul_le_mul (by omega) hZ_le
          _ = M₁ ^ 2 := by ring
      calc (c₀.natAbs * Z + c₁.natAbs * Z) ^ 2 ≤ (M₁ ^ 2) ^ 2 := Nat.pow_le_pow_left hbase 2
        _ = M₁ ^ 4 := by ring
    exact ⟨hq0_b.trans hsq_le, hq1_b.trans hsq_le, hq2_le⟩

private theorem eq_of_cube_eq_rat_pq {x y : ℚ} (h : x ^ 3 = y ^ 3) : x = y := by
  have hfac : (x - y) * ((2 * x + y) ^ 2 + 3 * y ^ 2) = 0 := by
    have : (x - y) * ((2 * x + y) ^ 2 + 3 * y ^ 2) = 4 * (x ^ 3 - y ^ 3) := by ring
    rw [this, h, sub_self, mul_zero]
  rcases mul_eq_zero.mp hfac with hxy | hquad
  · linarith
  · have hy0 : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hx0 : 2 * x + y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    linarith

/-- **Exact Vanishing Equivalence for `gapPolyTwoVar d`**:
for all positive `u, v, d : ℕ`, `gapPolyTwoVar d` vanishes at `(u⁻³, v⁻³)` if and only if
`v = u + d`. -/
theorem gapPolyTwoVar_vanishes_iff_gap {u v d : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    MvPolynomial.aeval
      (fun i : Fin 2 ↦ if i = 0 then ((u ^ 3 : ℚ)⁻¹) else ((v ^ 3 : ℚ)⁻¹))
      (gapPolyTwoVar d) = 0 ↔ v = u + d := by
  constructor
  · intro hev
    have huq : (0 : ℚ) < (u : ℚ) := Nat.cast_pos.mpr hu
    have hvq : (0 : ℚ) < (v : ℚ) := Nat.cast_pos.mpr hv
    have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
    simp only [gapPolyTwoVar, map_sub, map_pow, map_mul, aeval_X, aeval_C] at hev
    simp only [eq_intCast, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hev
    push_cast at hev
    have hmul := congrArg (· * ((u : ℚ) ^ 9 * (v : ℚ) ^ 9)) hev
    rw [zero_mul] at hmul
    have hclear : (((v : ℚ) ^ 3 - (u : ℚ) ^ 3 - (d : ℚ) ^ 3) ^ 3 -
        (3 * (d : ℚ) * (u : ℚ) * (v : ℚ)) ^ 3) = 0 := by
      have hrew : ((((u : ℚ) ^ 3)⁻¹ - ((v : ℚ) ^ 3)⁻¹ -
          (d : ℚ) ^ 3 * ((u : ℚ) ^ 3)⁻¹ * ((v : ℚ) ^ 3)⁻¹) ^ 3 -
          27 * (d : ℚ) ^ 3 * (((u : ℚ) ^ 3)⁻¹) ^ 2 * (((v : ℚ) ^ 3)⁻¹) ^ 2) *
          ((u : ℚ) ^ 9 * (v : ℚ) ^ 9) =
          ((v : ℚ) ^ 3 - (u : ℚ) ^ 3 - (d : ℚ) ^ 3) ^ 3 -
            (3 * (d : ℚ) * (u : ℚ) * (v : ℚ)) ^ 3 := by
        field_simp; ring
      rwa [hrew] at hmul
    have hcube : (v : ℚ) ^ 3 - (u : ℚ) ^ 3 - (d : ℚ) ^ 3 = 3 * (d : ℚ) * (u : ℚ) * (v : ℚ) :=
      eq_of_cube_eq_rat_pq (sub_eq_zero.mp hclear)
    have hprod : ((v : ℚ) - (u : ℚ) - (d : ℚ)) *
        (((v : ℚ) + (u : ℚ)) ^ 2 + ((v : ℚ) + (d : ℚ)) ^ 2 + ((u : ℚ) - (d : ℚ)) ^ 2) = 0 := by
      have hid : ((v : ℚ) - (u : ℚ) - (d : ℚ)) *
          (((v : ℚ) + (u : ℚ)) ^ 2 + ((v : ℚ) + (d : ℚ)) ^ 2 + ((u : ℚ) - (d : ℚ)) ^ 2) =
          2 * ((v : ℚ) ^ 3 - (u : ℚ) ^ 3 - (d : ℚ) ^ 3 - 3 * (d : ℚ) * (u : ℚ) * (v : ℚ)) := by
        ring
      rw [hid, hcube, sub_self, mul_zero]
    have hpos_fac : (0 : ℚ) <
        ((v : ℚ) + (u : ℚ)) ^ 2 + ((v : ℚ) + (d : ℚ)) ^ 2 + ((u : ℚ) - (d : ℚ)) ^ 2 := by
      have h1 : (0 : ℚ) < ((v : ℚ) + (u : ℚ)) ^ 2 := by positivity
      have h2 : (0 : ℚ) ≤ ((v : ℚ) + (d : ℚ)) ^ 2 := sq_nonneg _
      have h3 : (0 : ℚ) ≤ ((u : ℚ) - (d : ℚ)) ^ 2 := sq_nonneg _
      linarith
    have hlin : (v : ℚ) = (u : ℚ) + (d : ℚ) := by
      have h0 := (mul_eq_zero.mp hprod).resolve_right hpos_fac.ne'
      linarith
    exact_mod_cast hlin
  · rintro rfl
    exact gapPolyTwoVar_vanishes_on_cube_gap d u hu

/-- **Exact Vanishing Equivalence for `threeAPPolyThreeVar`**:
for all positive `q₀, q₁, q₂ : ℕ`, `threeAPPolyThreeVar` vanishes at `(q₀⁻³, q₁⁻³, q₂⁻³)` if and
only if `q₀ + q₂ = 2 * q₁`. -/
theorem threeAPPolyThreeVar_vanishes_iff_3AP {q₀ q₁ q₂ : ℕ}
    (h0 : 0 < q₀) (h1 : 0 < q₁) (h2 : 0 < q₂) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ ((![q₀, q₁, q₂] i ^ 3 : ℚ)⁻¹)) threeAPPolyThreeVar = 0 ↔
      q₀ + q₂ = 2 * q₁ := by
  constructor
  · intro hev
    have hq0 : (0 : ℚ) < (q₀ : ℚ) := Nat.cast_pos.mpr h0
    have hq1 : (0 : ℚ) < (q₁ : ℚ) := Nat.cast_pos.mpr h1
    have hq2 : (0 : ℚ) < (q₂ : ℚ) := Nat.cast_pos.mpr h2
    simp only [threeAPPolyThreeVar, map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
    have hmul := congrArg (· * ((q₀ : ℚ) ^ 9 * (q₁ : ℚ) ^ 9 * (q₂ : ℚ) ^ 9)) hev
    rw [zero_mul] at hmul
    have hclear : ((q₀ : ℚ) ^ 3 + (q₂ : ℚ) ^ 3 - 8 * (q₁ : ℚ) ^ 3) ^ 3 =
        (-6 * (q₀ : ℚ) * (q₁ : ℚ) * (q₂ : ℚ)) ^ 3 := by
      have hrew : ((((q₁ : ℚ) ^ 3)⁻¹ * ((q₂ : ℚ) ^ 3)⁻¹ + ((q₀ : ℚ) ^ 3)⁻¹ * ((q₁ : ℚ) ^ 3)⁻¹ -
          8 * ((q₀ : ℚ) ^ 3)⁻¹ * ((q₂ : ℚ) ^ 3)⁻¹) ^ 3 +
          216 * (((q₀ : ℚ) ^ 3)⁻¹) ^ 2 * (((q₁ : ℚ) ^ 3)⁻¹) ^ 2 * (((q₂ : ℚ) ^ 3)⁻¹) ^ 2) *
          ((q₀ : ℚ) ^ 9 * (q₁ : ℚ) ^ 9 * (q₂ : ℚ) ^ 9) =
          ((q₀ : ℚ) ^ 3 + (q₂ : ℚ) ^ 3 - 8 * (q₁ : ℚ) ^ 3) ^ 3 -
            (-6 * (q₀ : ℚ) * (q₁ : ℚ) * (q₂ : ℚ)) ^ 3 := by
        field_simp; ring
      rw [hrew] at hmul
      linarith
    have hcube : (q₀ : ℚ) ^ 3 + (q₂ : ℚ) ^ 3 - 8 * (q₁ : ℚ) ^ 3 =
        -6 * (q₀ : ℚ) * (q₁ : ℚ) * (q₂ : ℚ) := eq_of_cube_eq_rat_pq hclear
    have hprod : ((q₀ : ℚ) + (q₂ : ℚ) - 2 * (q₁ : ℚ)) *
        (((q₀ : ℚ) - (q₂ : ℚ)) ^ 2 + ((q₀ : ℚ) + 2 * (q₁ : ℚ)) ^ 2 +
          ((q₂ : ℚ) + 2 * (q₁ : ℚ)) ^ 2) = 0 := by
      have hid : ((q₀ : ℚ) + (q₂ : ℚ) - 2 * (q₁ : ℚ)) *
          (((q₀ : ℚ) - (q₂ : ℚ)) ^ 2 + ((q₀ : ℚ) + 2 * (q₁ : ℚ)) ^ 2 +
            ((q₂ : ℚ) + 2 * (q₁ : ℚ)) ^ 2) =
          2 * ((q₀ : ℚ) ^ 3 + (q₂ : ℚ) ^ 3 - 8 * (q₁ : ℚ) ^ 3 +
            6 * (q₀ : ℚ) * (q₁ : ℚ) * (q₂ : ℚ)) := by ring
      rw [hid, hcube]; ring
    have hpos_fac : (0 : ℚ) <
        ((q₀ : ℚ) - (q₂ : ℚ)) ^ 2 + ((q₀ : ℚ) + 2 * (q₁ : ℚ)) ^ 2 +
          ((q₂ : ℚ) + 2 * (q₁ : ℚ)) ^ 2 := by
      have h1' : (0 : ℚ) ≤ ((q₀ : ℚ) - (q₂ : ℚ)) ^ 2 := sq_nonneg _
      have h2' : (0 : ℚ) < ((q₀ : ℚ) + 2 * (q₁ : ℚ)) ^ 2 := by positivity
      have h3' : (0 : ℚ) ≤ ((q₂ : ℚ) + 2 * (q₁ : ℚ)) ^ 2 := sq_nonneg _
      linarith
    have hlin : (q₀ : ℚ) + (q₂ : ℚ) = 2 * (q₁ : ℚ) := by
      have h0' := (mul_eq_zero.mp hprod).resolve_right hpos_fac.ne'
      linarith
    exact_mod_cast hlin
  · exact threeAPPolyThreeVar_vanishes_on_cube_3AP q₀ q₁ q₂ h0 h1 h2

/-! ### Block 3 — 100% Unconditional White-Box OPN Annihilation of Obstruction Curves -/

private theorem sigma_one_sq_eq_pq {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

private theorem eq_prime_pow_of_primeFactors_subset_singleton_pq {N r : ℕ}
    (hN : 0 < N) (hsub : N.primeFactors ⊆ {r}) :
    N = r ^ (N.factorization r) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  by_cases hr : r ∈ N.primeFactors
  · have heq : N.primeFactors = {r} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hr)
    rw [heq, Finset.prod_singleton]
  · have hemp : N.primeFactors = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        hr ((Finset.mem_singleton.mp (hsub hp)) ▸ hp)
    have hf0 : N.factorization r = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [hemp, Finset.prod_empty, hf0, pow_zero]

private theorem quad_gap_bound_pq {a d H : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ H)
    (h3 : 3 * (a ^ 2 + a + 1) ≤ (a + d) ^ 2 + (a + d) + 1) :
    a ≤ H ^ 2 + H + 1 ∧ a + d ≤ (H + 1) ^ 2 := by
  have ha : a < 2 * d := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private theorem pos3_bezout_seven_pq {q₀ q₁ q₂ : ℕ} (hap : q₀ + q₂ = 2 * q₁)
    (hd1 : q₀ ∣ q₁ ^ 2 + q₁ + 1) (hd2 : q₀ ∣ q₂ ^ 2 + q₂ + 1) : q₀ ∣ 7 := by
  have hz1 : (q₀ : ℤ) ∣ ((q₁ : ℤ) ^ 2 + (q₁ : ℤ) + 1) := by
    have := Int.natCast_dvd_natCast.mpr hd1; push_cast at this; exact this
  have hz2 : (q₀ : ℤ) ∣ ((q₂ : ℤ) ^ 2 + (q₂ : ℤ) + 1) := by
    have := Int.natCast_dvd_natCast.mpr hd2; push_cast at this; exact this
  have hq2_z : (q₂ : ℤ) = 2 * (q₁ : ℤ) - (q₀ : ℤ) := by omega
  have hbez : (7 : ℤ) =
      (2 * (q₁ : ℤ) - 1) * ((q₂ : ℤ) ^ 2 + (q₂ : ℤ) + 1) -
      (8 * (q₁ : ℤ) - 8) * ((q₁ : ℤ) ^ 2 + (q₁ : ℤ) + 1) +
      (q₀ : ℤ) * ((2 * (q₁ : ℤ) - 1) * (4 * (q₁ : ℤ) - (q₀ : ℤ) + 1)) := by
    rw [hq2_z]; ring
  have hz7 : (q₀ : ℤ) ∣ (7 : ℤ) := by
    rw [hbez]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hz2 _) (dvd_mul_of_dvd_right hz1 _))
      (dvd_mul_right (q₀ : ℤ) _)
  exact Int.natCast_dvd_natCast.mp hz7

private theorem odd_sq_double_ne_pq {q₀ q₁ : ℕ} (h0 : Odd q₀) (h1 : Odd q₁)
    (heq : 2 * q₁ = (q₀ + 1) ^ 2) : False := by
  obtain ⟨u, rfl⟩ := h0
  obtain ⟨v, rfl⟩ := h1
  have h4 : 4 * v + 2 = 4 * (u + 1) ^ 2 := by linarith
  omega

private theorem opn_m_pos_pq {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem opn_index_pos_pq {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem opn_index_dvd_m_sq_pq {n : ℕ} (P : OddPerfectParams n) :
    P.index ∣ P.m ^ 2 :=
  ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring⟩

private theorem opn_index_primeFactors_subset_m_pq {n : ℕ} (P : OddPerfectParams n) :
    P.index.primeFactors ⊆ P.m.primeFactors := by
  intro r hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrd : r ∣ P.m := hrp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hr)
    (opn_index_dvd_m_sq_pq P))
  exact Nat.mem_primeFactors.mpr ⟨hrp, hrd, (opn_m_pos_pq P).ne'⟩

private theorem opn_sigma_prod_three_dvd_pq {n q_a q_b q_c : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1)
    (ha : q_a ∈ P.m.primeFactors) (hb : q_b ∈ P.m.primeFactors) (hc : q_c ∈ P.m.primeFactors)
    (hab : q_a ≠ q_b) (hac : q_a ≠ q_c) (hbc : q_b ≠ q_c) :
    σ 1 (q_a ^ (2 * P.m.factorization q_a)) *
      σ 1 (q_b ^ (2 * P.m.factorization q_b)) *
      σ 1 (q_c ^ (2 * P.m.factorization q_c)) ∣ P.p * P.index := by
  have hm_pos : 0 < P.m := opn_m_pos_pq P
  have hσ_eq : σ 1 (P.m ^ 2) =
      ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
      Nat.primeFactors_pow P.m (by decide)]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hsub : ({q_a, q_b, q_c} : Finset ℕ) ⊆ P.m.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hdvd : (∏ r ∈ ({q_a, q_b, q_c} : Finset ℕ), σ 1 (r ^ (2 * P.m.factorization r))) ∣
      σ 1 (P.m ^ 2) := by
    rw [hσ_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hnot_a : q_a ∉ ({q_b, q_c} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩
  have hnot_b : q_b ∉ ({q_c} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; exact hbc
  rw [Finset.prod_insert hnot_a, Finset.prod_insert hnot_b, Finset.prod_singleton,
    ← mul_assoc] at hdvd
  have htarget : σ 1 (P.m ^ 2) = P.p * P.index := by
    rw [P.hsigma_m, hα1, pow_one]; dsimp only [OddPerfectParams.index]; ring
  rwa [htarget] at hdvd

/-- **100% Unconditional Fixed-Exponent `σ`-Edge Bounds on `gapPolyTwoVar` Prime Gaps**:
for odd primes `q₀, q₁` with `q₁ = q₀ + d` (`1 ≤ d`) and any exponent `e ≥ 1`:
- `q₁ ∣ σ 1 (q₀ ^ (2 * e)) → q₁ ≤ d ^ (2 * e + 1) + 1`,
- `q₀ ∣ σ 1 (q₁ ^ (2 * e)) → q₀ ≤ d ^ (2 * e + 1) - 1`. -/
theorem gapPolyTwoVar_fixed_exp_sigma_edge_unconditional_bound
    {q₀ q₁ d e : ℕ} (hq₀ : q₀.Prime) (hq₁ : q₁.Prime)
    (hq₀_odd : Odd q₀) (hq₁_odd : Odd q₁)
    (hd : 1 ≤ d) (hgap : q₁ = q₀ + d) (he : 1 ≤ e) :
    (q₁ ∣ σ 1 (q₀ ^ (2 * e)) → q₁ ≤ d ^ (2 * e + 1) + 1) ∧
    (q₀ ∣ σ 1 (q₁ ^ (2 * e)) → q₀ ≤ d ^ (2 * e + 1) - 1) := by
  constructor
  · intro hdvd
    have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ (2 * e)) = q₀ ^ (2 * e + 1) :=
      one_add_pred_mul_sigma_one_prime_pow hq₀ (2 * e)
    have hσ0 : (σ 1 (q₀ ^ (2 * e)) : ZMod q₁) = 0 := (ZMod.natCast_eq_zero_iff _ q₁).mpr hdvd
    have hpow1 : (q₀ : ZMod q₁) ^ (2 * e + 1) = 1 := by
      have hcast := congrArg (Nat.cast (R := ZMod q₁)) hgeom
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, hσ0, mul_zero,
        add_zero] at hcast
      exact hcast.symm
    have hq0_eq : (q₀ : ZMod q₁) = -(d : ZMod q₁) := by
      have hsum : (q₀ : ZMod q₁) + (d : ZMod q₁) = 0 := by
        rw [← Nat.cast_add, ← hgap, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum
    have hd_pow : ((d ^ (2 * e + 1) + 1 : ℕ) : ZMod q₁) = 0 := by
      rw [hq0_eq, Odd.neg_pow ⟨e, rfl⟩] at hpow1
      push_cast
      have h1 : (d : ZMod q₁) ^ (2 * e + 1) = -1 := neg_eq_iff_eq_neg.mp hpow1
      rw [h1, neg_add_cancel]
    exact Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ q₁).mp hd_pow)
  · intro hdvd
    have hd2 : 2 ≤ d := by
      obtain ⟨a, ha⟩ := hq₀_odd
      obtain ⟨b, hb⟩ := hq₁_odd
      omega
    have hdpow_gt1 : 1 < d ^ (2 * e + 1) := by
      have h1 : 2 ^ 3 ≤ d ^ (2 * e + 1) :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ 2 * e + 1))
          (Nat.pow_le_pow_left hd2 (2 * e + 1))
      omega
    have hgeom : 1 + (q₁ - 1) * σ 1 (q₁ ^ (2 * e)) = q₁ ^ (2 * e + 1) :=
      one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e)
    have hσ0 : (σ 1 (q₁ ^ (2 * e)) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ q₀).mpr hdvd
    have hpow1 : (q₁ : ZMod q₀) ^ (2 * e + 1) = 1 := by
      have hcast := congrArg (Nat.cast (R := ZMod q₀)) hgeom
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, hσ0, mul_zero,
        add_zero] at hcast
      exact hcast.symm
    have hq1_eq : (q₁ : ZMod q₀) = (d : ZMod q₀) := by
      rw [hgap, Nat.cast_add, ZMod.natCast_self, zero_add]
    have hd_sub : ((d ^ (2 * e + 1) - 1 : ℕ) : ZMod q₀) = 0 := by
      rw [hq1_eq] at hpow1
      have hadd : ((d ^ (2 * e + 1) - 1 : ℕ) : ZMod q₀) + ((1 : ℕ) : ZMod q₀) = 1 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hdpow_gt1.le, Nat.cast_pow, hpow1]
      rw [Nat.cast_one] at hadd
      exact add_right_cancel (by simpa only [zero_add] using hadd)
    exact Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ q₀).mp hd_sub)

/-- **100% Unconditional White-Box Kill of `zhangPoly H` on `ω(d) = 3` OPNs (ALL `e₀ ≥ 1`)**:
for any `H ≥ 1` and any `α = 1`, `ω(d) = 3` OPN with `P.index.primeFactors = {q_a, q_b, q₀}`
(`q_a < q_b`, `q_a ≠ q₀`, `q_b ≠ q₀`), generator `P.p ∣ σ 1 (q₀ ^ (2 * e₀))` (ANY `e₀ ≥ 1`),
and `v_{q_a}(m) = v_{q_b}(m) = 1`, vanishing of `zhangPoly H` at `(q_a⁻³, q_b⁻³)` forces
`q_a ≤ H ^ 2 + H + 1` and `q_b ≤ (H + 1) ^ 2`. -/
theorem zhangPoly_unconditional_whitebox_kill_on_opn_omega3
    {H n q_a q_b q₀ : ℕ} (hH : 1 ≤ H) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hidx : P.index.primeFactors = {q_a, q_b, q₀})
    (hab : q_a < q_b) (ha0 : q_a ≠ q₀) (hb0 : q_b ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hea : P.m.factorization q_a = 1) (heb : P.m.factorization q_b = 1)
    (hvan : MvPolynomial.aeval
      (fun i : Fin 2 ↦ if i = 0 then ((q_a ^ 3 : ℚ)⁻¹) else ((q_b ^ 3 : ℚ)⁻¹))
      (zhangPoly H) = 0) :
    q_a ≤ H ^ 2 + H + 1 ∧ q_b ≤ (H + 1) ^ 2 := by
  have hqa_idx : q_a ∈ P.index.primeFactors := hidx.symm ▸ Finset.mem_insert_self _ _
  have hqb_idx : q_b ∈ P.index.primeFactors :=
    hidx.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hq0_idx : q₀ ∈ P.index.primeFactors :=
    hidx.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hqa_p : q_a.Prime := Nat.prime_of_mem_primeFactors hqa_idx
  have hqb_p : q_b.Prime := Nat.prime_of_mem_primeFactors hqb_idx
  have hq0_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq0_idx
  rw [zhangPoly, map_prod, Finset.prod_eq_zero_iff] at hvan
  obtain ⟨d, hd_mem, hd_van⟩ := hvan
  obtain ⟨hd1, hdH⟩ := Finset.mem_Icc.mp hd_mem
  have hgap : q_b = q_a + d :=
    (gapPolyTwoVar_vanishes_iff_gap hqa_p.pos hqb_p.pos (by omega)).mp hd_van
  have hqa_m : q_a ∈ P.m.primeFactors := opn_index_primeFactors_subset_m_pq P hqa_idx
  have hqb_m : q_b ∈ P.m.primeFactors := opn_index_primeFactors_subset_m_pq P hqb_idx
  have hq0_m : q₀ ∈ P.m.primeFactors := opn_index_primeFactors_subset_m_pq P hq0_idx
  have hprod_dvd := opn_sigma_prod_three_dvd_pq P hα1 hqa_m hqb_m hq0_m hab.ne ha0 hb0
  rw [hea, heb, mul_one] at hprod_dvd
  obtain ⟨g, hg⟩ := hp_dvd
  rw [hg] at hprod_dvd
  have hprod_idx : σ 1 (q_a ^ 2) * σ 1 (q_b ^ 2) * g ∣ P.index := by
    have h1 : P.p * (σ 1 (q_a ^ 2) * σ 1 (q_b ^ 2) * g) ∣ P.p * P.index := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod_dvd
    exact (mul_dvd_mul_iff_left P.hp_prime.ne_zero).mp h1
  have hσa_dvd : σ 1 (q_a ^ 2) ∣ P.index :=
    dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hprod_idx)
  have hσb_dvd : σ 1 (q_b ^ 2) ∣ P.index :=
    dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) hprod_idx)
  have hσa_eq : σ 1 (q_a ^ 2) = q_a ^ 2 + q_a + 1 := sigma_one_sq_eq_pq hqa_p
  have hσb_eq : σ 1 (q_b ^ 2) = q_b ^ 2 + q_b + 1 := sigma_one_sq_eq_pq hqb_p
  have hidx_pos : 0 < P.index := opn_index_pos_pq P
  by_cases hqa_dvd_b : q_a ∣ σ 1 (q_b ^ 2)
  · rw [hσb_eq, hgap] at hqa_dvd_b
    have hid : (q_a + d) ^ 2 + (q_a + d) + 1 = q_a * (q_a + 2 * d + 1) + (d ^ 2 + d + 1) := by ring
    rw [hid] at hqa_dvd_b
    have hqa_dvd_d : q_a ∣ d ^ 2 + d + 1 := (Nat.dvd_add_right (dvd_mul_right q_a _)).mp hqa_dvd_b
    have hqa_le : q_a ≤ d ^ 2 + d + 1 := Nat.le_of_dvd (by positivity) hqa_dvd_d
    have hd2_le : d ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hdH 2
    exact ⟨by nlinarith, by nlinarith⟩
  · by_cases hqb_dvd_a : q_b ∣ σ 1 (q_a ^ 2)
    · rw [hσa_eq] at hqb_dvd_a
      have hid_z : ((q_a ^ 2 + q_a + 1 : ℕ) : ℤ) =
          (q_b : ℤ) * ((q_b : ℤ) - 2 * (d : ℤ) + 1) + ((d * (d - 1) + 1 : ℕ) : ℤ) := by
        have hqz : (q_a : ℤ) = (q_b : ℤ) - (d : ℤ) := by omega
        have hdm1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
        push_cast; rw [hqz, hdm1]; ring
      have hqb_z : (q_b : ℤ) ∣ ((q_a ^ 2 + q_a + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hqb_dvd_a
      rw [hid_z] at hqb_z
      have hqb_d : q_b ∣ d * (d - 1) + 1 :=
        Int.natCast_dvd_natCast.mp ((dvd_add_right (dvd_mul_right (q_b : ℤ) _)).mp hqb_z)
      have hqb_le : q_b ≤ d * (d - 1) + 1 := Nat.le_of_dvd (by omega) hqb_d
      have hdm : d * (d - 1) ≤ H * H := Nat.mul_le_mul hdH (by omega)
      have hqb_H : q_b ≤ H ^ 2 + 1 := by nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    · have hsub_a : (σ 1 (q_a ^ 2)).primeFactors ⊆ {q₀} := by
        intro r hr
        have hr_idx : r ∈ P.index.primeFactors :=
          Nat.primeFactors_mono hσa_dvd hidx_pos.ne' hr
        rw [hidx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_idx
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_d : r ∣ σ 1 (q_a ^ 2) := Nat.dvd_of_mem_primeFactors hr
        rcases hr_idx with hr_eq | hr_eq | hr_eq
        · rw [hr_eq] at hr_d hr_p
          exact absurd (Nat.dvd_gcd dvd_rfl hr_d)
            (by rw [(coprime_prime_sigma_one_prime_pow hqa_p 2).gcd_eq_one]; exact hr_p.not_dvd_one)
        · rw [hr_eq] at hr_d; exact (hqb_dvd_a hr_d).elim
        · exact Finset.mem_singleton.mpr hr_eq
      have hsub_b : (σ 1 (q_b ^ 2)).primeFactors ⊆ {q₀} := by
        intro r hr
        have hr_idx : r ∈ P.index.primeFactors :=
          Nat.primeFactors_mono hσb_dvd hidx_pos.ne' hr
        rw [hidx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_idx
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_d : r ∣ σ 1 (q_b ^ 2) := Nat.dvd_of_mem_primeFactors hr
        rcases hr_idx with hr_eq | hr_eq | hr_eq
        · rw [hr_eq] at hr_d; exact (hqa_dvd_b hr_d).elim
        · rw [hr_eq] at hr_d hr_p
          exact absurd (Nat.dvd_gcd dvd_rfl hr_d)
            (by rw [(coprime_prime_sigma_one_prime_pow hqb_p 2).gcd_eq_one]; exact hr_p.not_dvd_one)
        · exact Finset.mem_singleton.mpr hr_eq
      have hσa_pos : 0 < σ 1 (q_a ^ 2) := by rw [hσa_eq]; positivity
      have hσb_pos : 0 < σ 1 (q_b ^ 2) := by rw [hσb_eq]; positivity
      set k := (σ 1 (q_a ^ 2)).factorization q₀
      set l := (σ 1 (q_b ^ 2)).factorization q₀
      have hpow_a : σ 1 (q_a ^ 2) = q₀ ^ k :=
        eq_prime_pow_of_primeFactors_subset_singleton_pq hσa_pos hsub_a
      have hpow_b : σ 1 (q_b ^ 2) = q₀ ^ l :=
        eq_prime_pow_of_primeFactors_subset_singleton_pq hσb_pos hsub_b
      have hqa2 : 2 ≤ q_a := hqa_p.two_le
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        rw [hk', pow_zero, hσa_eq] at hpow_a
        have hgt1 : 1 < q_a ^ 2 + q_a + 1 := by
          have := Nat.pow_le_pow_left hqa2 2; omega
        omega
      have hq0_ge3 : 3 ≤ q₀ := by
        have hq0_dvd_a : q₀ ∣ q_a ^ 2 + q_a + 1 := by
          rw [← hσa_eq, hpow_a]; exact dvd_pow_self q₀ (by omega)
        have hne2 : q₀ ≠ 2 := by
          intro h2
          rw [h2] at hq0_dvd_a
          obtain ⟨t, ht⟩ := Nat.even_mul_succ_self q_a
          have hodd : q_a ^ 2 + q_a + 1 = 2 * t + 1 := by
            have hmul : q_a * (q_a + 1) = q_a ^ 2 + q_a := by ring
            omega
          obtain ⟨u, hu⟩ := hq0_dvd_a
          omega
        have := hq0_p.two_le
        omega
      have hlt_ab : q₀ ^ k < q₀ ^ l := by
        rw [← hpow_a, ← hpow_b, hσa_eq, hσb_eq]
        exact Nat.add_lt_add_right
          (Nat.add_lt_add (Nat.pow_lt_pow_left hab (by decide)) hab) 1
      have hkl : k + 1 ≤ l := by
        by_contra hge
        have := Nat.pow_le_pow_right hq0_p.pos (by omega : l ≤ k)
        omega
      have h3mul : 3 * (q_a ^ 2 + q_a + 1) ≤ (q_a + d) ^ 2 + (q_a + d) + 1 := by
        rw [← hgap]
        calc 3 * (q_a ^ 2 + q_a + 1)
            ≤ q₀ * (q_a ^ 2 + q_a + 1) := Nat.mul_le_mul_right _ hq0_ge3
          _ = q₀ ^ (k + 1) := by rw [← hσa_eq, hpow_a, pow_succ']
          _ ≤ q₀ ^ l := Nat.pow_le_pow_right hq0_p.pos hkl
          _ = q_b ^ 2 + q_b + 1 := by rw [← hpow_b, hσb_eq]
      rw [hgap]
      exact quad_gap_bound_pq hd1 hdH h3mul

/-- **100% Unconditional Unbounded-Exponent Midpoint Obstruction on `threeAPPolyThreeVar`**:
for ANY odd primes `q₀ < q₁ < q₂` in 3-AP (`q₀ + q₂ = 2 * q₁`) and ANY exponents `e₀, e₂ ≥ 1`
(arbitrarily large!), `q₁` can NEVER divide both `σ 1 (q₀ ^ (2 * e₀))` and `σ 1 (q₂ ^ (2 * e₂))`. -/
theorem threeAPPolyThreeVar_unbounded_exp_midpoint_obstruction
    {q₀ q₁ q₂ e₀ e₂ : ℕ} (hq₀ : q₀.Prime) (_hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h01 : q₀ < q₁) (_h12 : q₁ < q₂) (hap : q₀ + q₂ = 2 * q₁)
    (_he₀ : 1 ≤ e₀) (_he₂ : 1 ≤ e₂) :
    ¬ (q₁ ∣ σ 1 (q₀ ^ (2 * e₀)) ∧ q₁ ∣ σ 1 (q₂ ^ (2 * e₂))) := by
  rintro ⟨hd0, hd2⟩
  set a : ZMod q₁ := (q₀ : ZMod q₁)
  have hq2_neg : (q₂ : ZMod q₁) = -a := by
    have hsum : a + (q₂ : ZMod q₁) = 0 := by
      dsimp only [a]
      rw [← Nat.cast_add, hap, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    exact eq_neg_of_add_eq_zero_right hsum
  have ha_pow0 : a ^ (2 * e₀ + 1) = 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀ (2 * e₀)
    have hσ0 : (σ 1 (q₀ ^ (2 * e₀)) : ZMod q₁) = 0 := (ZMod.natCast_eq_zero_iff _ q₁).mpr hd0
    have hcast := congrArg (Nat.cast (R := ZMod q₁)) hgeom
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, hσ0, mul_zero,
      add_zero] at hcast
    exact hcast.symm
  have ha_pow2 : a ^ (2 * e₂ + 1) = -1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂ (2 * e₂)
    have hσ2 : (σ 1 (q₂ ^ (2 * e₂)) : ZMod q₁) = 0 := (ZMod.natCast_eq_zero_iff _ q₁).mpr hd2
    have hcast := congrArg (Nat.cast (R := ZMod q₁)) hgeom
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, hσ2, mul_zero,
      add_zero, hq2_neg, Odd.neg_pow ⟨e₂, rfl⟩] at hcast
    exact neg_eq_iff_eq_neg.mp hcast.symm
  have hord_dvd0 : orderOf a ∣ 2 * e₀ + 1 := orderOf_dvd_of_pow_eq_one ha_pow0
  have hord_cop2 : Nat.Coprime (orderOf a) 2 := by
    refine Nat.coprime_two_right.mpr ?_
    rw [Nat.odd_iff]
    by_contra hne1
    have h2d : 2 ∣ orderOf a := by omega
    have h2odd : 2 ∣ 2 * e₀ + 1 := dvd_trans h2d hord_dvd0
    omega
  have hord_dvd2mul : orderOf a ∣ 2 * (2 * e₂ + 1) := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [mul_comm, pow_mul, ha_pow2]
    norm_num
  have hord_dvd2 : orderOf a ∣ 2 * e₂ + 1 := hord_cop2.dvd_of_dvd_mul_left hord_dvd2mul
  have ha_pow2_eq1 : a ^ (2 * e₂ + 1) = 1 := by
    obtain ⟨m, hm⟩ := hord_dvd2
    rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]
  have h2zero : ((2 : ℕ) : ZMod q₁) = 0 := by
    have h1eq : (1 : ZMod q₁) = -1 := ha_pow2_eq1.symm.trans ha_pow2
    have hsum : (1 : ZMod q₁) + 1 = 0 := by
      calc (1 : ZMod q₁) + 1 = 1 + -1 := congrArg (1 + ·) h1eq
        _ = 0 := add_neg_cancel 1
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using hsum
  have hq1_dvd2 : q₁ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q₁).mp h2zero
  have hq1_ge3 : 3 ≤ q₁ := lt_of_le_of_lt hq₀.two_le h01
  have hq1_le2 : q₁ ≤ 2 := Nat.le_of_dvd (by decide) hq1_dvd2
  omega

/-- **100% Unconditional Complete Zero-Solution Kill of `threeAPPolyThreeVar` on `ω(d) = 3, e = 1`
OPNs (Across ALL 3 Positions of the Generator Prime)**:
no `α = 1`, `ω(d) = 3` OPN with `P.index.primeFactors = {q₀, q₁, q₂}` (`q₀ < q₁ < q₂`) and
`v_{q₀}(m) = v_{q₁}(m) = v_{q₂}(m) = 1` can satisfy `threeAPPolyThreeVar(q₀⁻³, q₁⁻³, q₂⁻³) = 0`. -/
theorem threeAPPolyThreeVar_impossible_on_opn_omega3_e1
    {n q₀ q₁ q₂ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h01 : q₀ < q₁) (h12 : q₁ < q₂)
    (hidx : P.index.primeFactors = {q₀, q₁, q₂})
    (he₀ : P.m.factorization q₀ = 1)
    (he₁ : P.m.factorization q₁ = 1)
    (he₂ : P.m.factorization q₂ = 1) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ ((![q₀, q₁, q₂] i ^ 3 : ℚ)⁻¹))
      threeAPPolyThreeVar ≠ 0 := by
  intro hvan
  have hq0_idx : q₀ ∈ P.index.primeFactors := hidx.symm ▸ Finset.mem_insert_self _ _
  have hq1_idx : q₁ ∈ P.index.primeFactors :=
    hidx.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hq2_idx : q₂ ∈ P.index.primeFactors :=
    hidx.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hq0_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq0_idx
  have hq1_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq1_idx
  have hq2_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq2_idx
  have hap : q₀ + q₂ = 2 * q₁ :=
    (threeAPPolyThreeVar_vanishes_iff_3AP hq0_p.pos hq1_p.pos hq2_p.pos).mp hvan
  have hq0_odd : Odd q₀ := by
    refine hq0_p.odd_of_ne_two fun h2 ↦ ?_
    have h2d : 2 ∣ q₂ := by omega
    have hq2_eq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq2_p).mp h2d
    omega
  have hq1_odd : Odd q₁ := hq1_p.odd_of_ne_two (by have := hq0_p.two_le; omega)
  have hq0_ge3 : 3 ≤ q₀ := by obtain ⟨k, hk⟩ := hq0_odd; have := hq0_p.two_le; omega
  have hq1_ge5 : 5 ≤ q₁ := by
    have hne4 : q₁ ≠ 4 := fun h4 ↦ by rw [h4] at hq1_p; exact absurd hq1_p (by decide)
    omega
  have hq0_m : q₀ ∈ P.m.primeFactors := opn_index_primeFactors_subset_m_pq P hq0_idx
  have hq1_m : q₁ ∈ P.m.primeFactors := opn_index_primeFactors_subset_m_pq P hq1_idx
  have hq2_m : q₂ ∈ P.m.primeFactors := opn_index_primeFactors_subset_m_pq P hq2_idx
  have hprod_dvd := opn_sigma_prod_three_dvd_pq P hα1 hq0_m hq1_m hq2_m
    h01.ne (lt_trans h01 h12).ne h12.ne
  rw [he₀, he₁, he₂, mul_one] at hprod_dvd
  have hcop_p_idx : Nat.Coprime P.p P.index :=
    (P.hcop.pow_right 2).coprime_dvd_right (opn_index_dvd_m_sq_pq P)
  have hdvd_idx_of_not_p : ∀ {A : ℕ}, A ∣ P.p * P.index → ¬ P.p ∣ A → A ∣ P.index :=
    fun hA hnp ↦ (P.hp_prime.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left hA
  have hnot_both_p : ∀ {A B : ℕ}, A * B ∣ P.p * P.index → ¬ (P.p ∣ A ∧ P.p ∣ B) := by
    rintro A B hAB ⟨hpA, hpB⟩
    have hp2 : P.p * P.p ∣ P.p * P.index := dvd_trans (mul_dvd_mul hpA hpB) hAB
    have hp_idx : P.p ∣ P.index := (mul_dvd_mul_iff_left P.hp_prime.ne_zero).mp hp2
    exact P.hp_prime.not_dvd_one (hcop_p_idx.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_idx)
  have h01_dvd : σ 1 (q₀ ^ 2) * σ 1 (q₁ ^ 2) ∣ P.p * P.index :=
    dvd_trans (dvd_mul_right _ _) hprod_dvd
  have h02_dvd : σ 1 (q₀ ^ 2) * σ 1 (q₂ ^ 2) ∣ P.p * P.index :=
    dvd_trans ⟨σ 1 (q₁ ^ 2), by ring⟩ hprod_dvd
  have h12_dvd : σ 1 (q₁ ^ 2) * σ 1 (q₂ ^ 2) ∣ P.p * P.index :=
    dvd_trans ⟨σ 1 (q₀ ^ 2), by ring⟩ hprod_dvd
  have htwo_idx :
      (σ 1 (q₀ ^ 2) ∣ P.index ∧ σ 1 (q₂ ^ 2) ∣ P.index) ∨
      (σ 1 (q₀ ^ 2) ∣ P.index ∧ σ 1 (q₁ ^ 2) ∣ P.index) ∨
      (σ 1 (q₁ ^ 2) ∣ P.index ∧ σ 1 (q₂ ^ 2) ∣ P.index) := by
    by_cases hp0 : P.p ∣ σ 1 (q₀ ^ 2)
    · right; right
      have hnp1 : ¬ P.p ∣ σ 1 (q₁ ^ 2) := fun hp1 ↦ hnot_both_p h01_dvd ⟨hp0, hp1⟩
      have hnp2 : ¬ P.p ∣ σ 1 (q₂ ^ 2) := fun hp2 ↦ hnot_both_p h02_dvd ⟨hp0, hp2⟩
      exact ⟨hdvd_idx_of_not_p (dvd_trans (dvd_mul_left _ _) h01_dvd) hnp1,
        hdvd_idx_of_not_p (dvd_trans (dvd_mul_left _ _) h12_dvd) hnp2⟩
    · have h0_idx : σ 1 (q₀ ^ 2) ∣ P.index :=
        hdvd_idx_of_not_p (dvd_trans (dvd_mul_right _ _) h01_dvd) hp0
      by_cases hp1 : P.p ∣ σ 1 (q₁ ^ 2)
      · left
        have hnp2 : ¬ P.p ∣ σ 1 (q₂ ^ 2) := fun hp2 ↦ hnot_both_p h12_dvd ⟨hp1, hp2⟩
        exact ⟨h0_idx, hdvd_idx_of_not_p (dvd_trans (dvd_mul_left _ _) h12_dvd) hnp2⟩
      · right; left
        exact ⟨h0_idx, hdvd_idx_of_not_p (dvd_trans (dvd_mul_left _ _) h01_dvd) hp1⟩
  have hσ0_eq : σ 1 (q₀ ^ 2) = q₀ ^ 2 + q₀ + 1 := sigma_one_sq_eq_pq hq0_p
  have hσ1_eq : σ 1 (q₁ ^ 2) = q₁ ^ 2 + q₁ + 1 := sigma_one_sq_eq_pq hq1_p
  have hσ2_eq : σ 1 (q₂ ^ 2) = q₂ ^ 2 + q₂ + 1 := sigma_one_sq_eq_pq hq2_p
  have hidx_pos : 0 < P.index := opn_index_pos_pq P
  -- Helper: if `σ 1 (q₀^2) ∣ P.index`, then `q₁ = q₀^2 + q₀ + 1`.
  have hq1_of_σ0 : σ 1 (q₀ ^ 2) ∣ P.index → q₁ = q₀ ^ 2 + q₀ + 1 := by
    intro hσ0_idx
    have hσ0_gt1 : 1 < σ 1 (q₀ ^ 2) := by rw [hσ0_eq]; nlinarith
    obtain ⟨r, hr_p, hr_dvd⟩ := Nat.exists_prime_and_dvd hσ0_gt1.ne'
    have hr_in : r = q₁ ∨ r = q₂ := by
      have hr_idx : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd hσ0_idx, hidx_pos.ne'⟩
      rw [hidx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_idx
      rcases hr_idx with rfl | rfl | rfl
      · exact absurd (Nat.dvd_gcd dvd_rfl hr_dvd)
          (by rw [(coprime_prime_sigma_one_prime_pow hq0_p 2).gcd_eq_one]; exact hr_p.not_dvd_one)
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨t, ht⟩ := hr_dvd
    have ht1 : t = 1 := by
      by_contra htne
      have ht_gt1 : 1 < t := by
        have hpos : 0 < σ 1 (q₀ ^ 2) := by omega
        have : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
        omega
      obtain ⟨s, hs_p, hs_dvd⟩ := Nat.exists_prime_and_dvd ht_gt1.ne'
      have hs_dvd0 : s ∣ σ 1 (q₀ ^ 2) := dvd_trans hs_dvd ⟨r, by rw [ht, mul_comm]⟩
      have hs_in : s = q₁ ∨ s = q₂ := by
        have hs_idx : s ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hs_p, dvd_trans hs_dvd0 hσ0_idx, hidx_pos.ne'⟩
        rw [hidx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs_idx
        rcases hs_idx with rfl | rfl | rfl
        · exact absurd (Nat.dvd_gcd dvd_rfl hs_dvd0)
            (by rw [(coprime_prime_sigma_one_prime_pow hq0_p 2).gcd_eq_one]; exact hs_p.not_dvd_one)
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hr_ge : q₁ ≤ r := by rcases hr_in with rfl | rfl <;> omega
      have hs_ge : q₁ ≤ s := by rcases hs_in with rfl | rfl <;> omega
      have ht_ge : q₁ ≤ t := le_trans hs_ge (Nat.le_of_dvd (by omega) hs_dvd)
      have hmul_ge : q₁ * q₁ ≤ r * t := Nat.mul_le_mul hr_ge ht_ge
      rw [← ht, hσ0_eq] at hmul_ge
      nlinarith
    rw [ht1, mul_one, hσ0_eq] at ht
    rcases hr_in with hr_eq | hr_eq
    · rw [hr_eq] at ht; exact ht.symm
    · rw [hr_eq] at ht
      have h2q1 : 2 * q₁ = (q₀ + 1) ^ 2 := by
        calc 2 * q₁ = q₀ + q₂ := hap.symm
          _ = q₀ + (q₀ ^ 2 + q₀ + 1) := by rw [← ht]
          _ = (q₀ + 1) ^ 2 := by ring
      exact (odd_sq_double_ne_pq hq0_odd hq1_odd h2q1).elim
  -- Helper: `σ 1 (q₁ ^ 2)` cannot be a pure power of `q₂`.
  have hq0_dvd_σ1 : σ 1 (q₁ ^ 2) ∣ P.index → q₀ ∣ σ 1 (q₁ ^ 2) := by
    intro hσ1_idx
    by_contra hndvd
    have hsub : (σ 1 (q₁ ^ 2)).primeFactors ⊆ {q₂} := by
      intro r hr
      have hr_idx := Nat.primeFactors_mono hσ1_idx hidx_pos.ne' hr
      rw [hidx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_idx
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_d : r ∣ σ 1 (q₁ ^ 2) := Nat.dvd_of_mem_primeFactors hr
      rcases hr_idx with hr_eq | hr_eq | hr_eq
      · rw [hr_eq] at hr_d; exact (hndvd hr_d).elim
      · rw [hr_eq] at hr_d hr_p
        exact absurd (Nat.dvd_gcd dvd_rfl hr_d)
          (by rw [(coprime_prime_sigma_one_prime_pow hq1_p 2).gcd_eq_one]; exact hr_p.not_dvd_one)
      · exact Finset.mem_singleton.mpr hr_eq
    have hpow := eq_prime_pow_of_primeFactors_subset_singleton_pq
      (by rw [hσ1_eq]; positivity) hsub
    set k := (σ 1 (q₁ ^ 2)).factorization q₂
    have hk_lt2 : k < 2 := by
      by_contra hge2
      have h1 : q₂ ^ 2 ≤ q₂ ^ k := Nat.pow_le_pow_right hq2_p.pos (by omega)
      rw [← hpow, hσ1_eq] at h1
      have h2 : (q₁ + 1) ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left h12 2
      have h3 : q₁ ^ 2 + q₁ + 1 < (q₁ + 1) ^ 2 := by nlinarith
      omega
    have hk1 : k = 1 := by
      by_contra hne1
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, hσ1_eq] at hpow; nlinarith
    rw [hk1, pow_one, hσ1_eq] at hpow
    have hq2_lt : q₂ < 2 * q₁ := by omega
    have hge : 2 * q₁ < q₁ ^ 2 + q₁ + 1 := by nlinarith
    omega
  rcases htwo_idx with ⟨hσ0_idx, hσ2_idx⟩ | ⟨hσ0_idx, hσ1_idx⟩ | ⟨hσ1_idx, hσ2_idx⟩
  · -- Position 1: generator at midpoint `q₁`, both `σ(q₀²)` and `σ(q₂²)` divide `P.index`.
    have hq1_val : q₁ = q₀ ^ 2 + q₀ + 1 := hq1_of_σ0 hσ0_idx
    have hq1_dvd_σ0 : q₁ ∣ σ 1 (q₀ ^ 2) := by rw [hσ0_eq, hq1_val]
    have hnq1_dvd_σ2 : ¬ q₁ ∣ σ 1 (q₂ ^ 2) := fun h ↦
      threeAPPolyThreeVar_unbounded_exp_midpoint_obstruction hq0_p hq1_p hq2_p h01 h12 hap
        le_rfl le_rfl ⟨hq1_dvd_σ0, h⟩
    have hsub2 : (σ 1 (q₂ ^ 2)).primeFactors ⊆ {q₀} := by
      intro r hr
      have hr_idx := Nat.primeFactors_mono hσ2_idx hidx_pos.ne' hr
      rw [hidx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_idx
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_d : r ∣ σ 1 (q₂ ^ 2) := Nat.dvd_of_mem_primeFactors hr
      rcases hr_idx with hr_eq | hr_eq | hr_eq
      · exact Finset.mem_singleton.mpr hr_eq
      · rw [hr_eq] at hr_d; exact (hnq1_dvd_σ2 hr_d).elim
      · rw [hr_eq] at hr_d hr_p
        exact absurd (Nat.dvd_gcd dvd_rfl hr_d)
          (by rw [(coprime_prime_sigma_one_prime_pow hq2_p 2).gcd_eq_one]; exact hr_p.not_dvd_one)
    have hσ2_gt1 : 1 < σ 1 (q₂ ^ 2) := by rw [hσ2_eq]; nlinarith
    obtain ⟨r, hr_p, hr_dvd⟩ := Nat.exists_prime_and_dvd hσ2_gt1.ne'
    have hr_eq : r = q₀ := Finset.mem_singleton.mp
      (hsub2 (Nat.mem_primeFactors.mpr ⟨hr_p, hr_dvd, by omega⟩))
    rw [hr_eq, hσ2_eq] at hr_dvd
    have hq2_val : q₂ = 2 * q₀ ^ 2 + q₀ + 2 := by omega
    have hid : q₂ ^ 2 + q₂ + 1 = q₀ * (4 * q₀ ^ 3 + 4 * q₀ ^ 2 + 11 * q₀ + 5) + 7 := by
      rw [hq2_val]; ring
    rw [hid] at hr_dvd
    have hq0_dvd7 : q₀ ∣ 7 := (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp hr_dvd
    have hq0_eq7 : q₀ = 7 := (Nat.prime_dvd_prime_iff_eq hq0_p (by norm_num)).mp hq0_dvd7
    rw [hq0_eq7] at hq1_val
    norm_num at hq1_val
    rw [hq1_val] at hq1_p
    exact absurd hq1_p (by decide)
  · -- Position 2: generator at top `q₂`, both `σ(q₀²)` and `σ(q₁²)` divide `P.index`.
    have hq1_val : q₁ = q₀ ^ 2 + q₀ + 1 := hq1_of_σ0 hσ0_idx
    have hq0_d1 : q₀ ∣ σ 1 (q₁ ^ 2) := hq0_dvd_σ1 hσ1_idx
    rw [hσ1_eq] at hq0_d1
    have hid : q₁ ^ 2 + q₁ + 1 = q₀ * (q₀ ^ 3 + 2 * q₀ ^ 2 + 4 * q₀ + 3) + 3 := by
      rw [hq1_val]; ring
    rw [hid] at hq0_d1
    have hq0_dvd3 : q₀ ∣ 3 := (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp hq0_d1
    have hq0_eq3 : q₀ = 3 := (Nat.prime_dvd_prime_iff_eq hq0_p Nat.prime_three).mp hq0_dvd3
    have hq1_eq13 : q₁ = 13 := by rw [hq1_val, hq0_eq3]; norm_num
    have hq2_eq23 : q₂ = 23 := by omega
    have h61_dvd : 61 ∣ P.index := by
      have h1 : 61 ∣ σ 1 (q₁ ^ 2) := by rw [hσ1_eq, hq1_eq13]; exact ⟨3, by norm_num⟩
      exact dvd_trans h1 hσ1_idx
    have h61_mem : 61 ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, h61_dvd, hidx_pos.ne'⟩
    rw [hidx, hq0_eq3, hq1_eq13, hq2_eq23] at h61_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h61_mem
    omega
  · -- Position 3: generator at bottom `q₀`, both `σ(q₁²)` and `σ(q₂²)` divide `P.index`.
    have hq0_d1 : q₀ ∣ σ 1 (q₁ ^ 2) := hq0_dvd_σ1 hσ1_idx
    have hq0_d2 : q₀ ∣ σ 1 (q₂ ^ 2) := by
      by_contra hndvd
      have hsub : (σ 1 (q₂ ^ 2)).primeFactors ⊆ {q₁} := by
        intro r hr
        have hr_idx := Nat.primeFactors_mono hσ2_idx hidx_pos.ne' hr
        rw [hidx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_idx
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_d : r ∣ σ 1 (q₂ ^ 2) := Nat.dvd_of_mem_primeFactors hr
        rcases hr_idx with hr_eq | hr_eq | hr_eq
        · rw [hr_eq] at hr_d; exact (hndvd hr_d).elim
        · exact Finset.mem_singleton.mpr hr_eq
        · rw [hr_eq] at hr_d hr_p
          exact absurd (Nat.dvd_gcd dvd_rfl hr_d)
            (by rw [(coprime_prime_sigma_one_prime_pow hq2_p 2).gcd_eq_one]; exact hr_p.not_dvd_one)
      have hpow := eq_prime_pow_of_primeFactors_subset_singleton_pq
        (by rw [hσ2_eq]; positivity) hsub
      set d := (σ 1 (q₂ ^ 2)).factorization q₁
      have hd_gt2 : 2 < d := by
        by_contra hle2
        have h1 : q₁ ^ d ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq1_p.pos (by omega)
        rw [← hpow, hσ2_eq] at h1
        have h2 : q₁ ^ 2 < q₂ ^ 2 := Nat.pow_lt_pow_left h12 (by decide)
        omega
      have h1 : q₁ ^ 3 ≤ q₁ ^ d := Nat.pow_le_pow_right hq1_p.pos (by omega)
      rw [← hpow, hσ2_eq] at h1
      have hq2_lt : q₂ < 2 * q₁ := by omega
      have hq2_sq : q₂ ^ 2 < (2 * q₁) ^ 2 := Nat.pow_lt_pow_left hq2_lt (by decide)
      have h5 : 5 * q₁ ^ 2 ≤ q₁ ^ 3 := by
        calc 5 * q₁ ^ 2 ≤ q₁ * q₁ ^ 2 := Nat.mul_le_mul_right _ hq1_ge5
          _ = q₁ ^ 3 := by ring
      have h4 : (2 * q₁) ^ 2 + 2 * q₁ + 1 ≤ 5 * q₁ ^ 2 := by
        have hq1_2 : 2 * q₁ + 1 ≤ q₁ ^ 2 := by
          have := Nat.mul_le_mul_right q₁ hq1_ge5
          have hsq : q₁ * q₁ = q₁ ^ 2 := (sq q₁).symm
          omega
        have hsq2 : (2 * q₁) ^ 2 = 4 * q₁ ^ 2 := by ring
        omega
      omega
    have hq0_dvd7 : q₀ ∣ 7 := pos3_bezout_seven_pq hap (hσ1_eq ▸ hq0_d1) (hσ2_eq ▸ hq0_d2)
    have hq0_eq7 : q₀ = 7 := (Nat.prime_dvd_prime_iff_eq hq0_p (by norm_num)).mp hq0_dvd7
    by_cases hq2_d1 : q₂ ∣ σ 1 (q₁ ^ 2)
    · rw [hσ1_eq] at hq2_d1
      have h4 : q₂ ∣ 4 * (q₁ ^ 2 + q₁ + 1) := dvd_mul_of_dvd_right hq2_d1 4
      have hid : 4 * (q₁ ^ 2 + q₁ + 1) = q₂ * (q₂ + 16) + 67 := by
        have h2q1 : 2 * q₁ = 7 + q₂ := by omega
        calc 4 * (q₁ ^ 2 + q₁ + 1) = (2 * q₁) ^ 2 + 2 * (2 * q₁) + 4 := by ring
          _ = (7 + q₂) ^ 2 + 2 * (7 + q₂) + 4 := by rw [h2q1]
          _ = q₂ * (q₂ + 16) + 67 := by ring
      rw [hid] at h4
      have hq2_dvd67 : q₂ ∣ 67 := (Nat.dvd_add_right (dvd_mul_right q₂ _)).mp h4
      have hq2_eq67 : q₂ = 67 := (Nat.prime_dvd_prime_iff_eq hq2_p (by norm_num)).mp hq2_dvd67
      have hq1_eq37 : q₁ = 37 := by omega
      have h3_dvd : 3 ∣ P.index := by
        have h1 : 3 ∣ σ 1 (q₁ ^ 2) := by rw [hσ1_eq, hq1_eq37]; exact ⟨469, by norm_num⟩
        exact dvd_trans h1 hσ1_idx
      have h3_mem : 3 ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hidx_pos.ne'⟩
      rw [hidx, hq0_eq7, hq1_eq37, hq2_eq67] at h3_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3_mem
      omega
    · by_cases hq1_d2 : q₁ ∣ σ 1 (q₂ ^ 2)
      · rw [hσ2_eq] at hq1_d2
        have hq2_z : (q₂ : ℤ) = 2 * (q₁ : ℤ) - 7 := by omega
        have hid_z : ((q₂ ^ 2 + q₂ + 1 : ℕ) : ℤ) =
            (q₁ : ℤ) * (4 * (q₁ : ℤ) - 26) + 43 := by
          push_cast; rw [hq2_z]; ring
        have hz : (q₁ : ℤ) ∣ ((q₂ ^ 2 + q₂ + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hq1_d2
        rw [hid_z] at hz
        have hq1_dvd43 : q₁ ∣ 43 :=
          Int.natCast_dvd_natCast.mp ((dvd_add_right (dvd_mul_right (q₁ : ℤ) _)).mp hz)
        have hq1_eq43 : q₁ = 43 := (Nat.prime_dvd_prime_iff_eq hq1_p (by norm_num)).mp hq1_dvd43
        have hq2_eq79 : q₂ = 79 := by omega
        have h3_dvd : 3 ∣ P.index := by
          have h1 : 3 ∣ σ 1 (q₁ ^ 2) := by rw [hσ1_eq, hq1_eq43]; exact ⟨631, by norm_num⟩
          exact dvd_trans h1 hσ1_idx
        have h3_mem : 3 ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hidx_pos.ne'⟩
        rw [hidx, hq0_eq7, hq1_eq43, hq2_eq79] at h3_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3_mem
        omega
      · have hsub1 : (σ 1 (q₁ ^ 2)).primeFactors ⊆ {7} := by
          intro r hr
          have hr_idx := Nat.primeFactors_mono hσ1_idx hidx_pos.ne' hr
          rw [hidx, hq0_eq7, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_idx
          have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
          have hr_d : r ∣ σ 1 (q₁ ^ 2) := Nat.dvd_of_mem_primeFactors hr
          rcases hr_idx with hr_eq | hr_eq | hr_eq
          · exact Finset.mem_singleton.mpr hr_eq
          · rw [hr_eq] at hr_d hr_p
            exact absurd (Nat.dvd_gcd dvd_rfl hr_d)
              (by rw [(coprime_prime_sigma_one_prime_pow hq1_p 2).gcd_eq_one]; exact hr_p.not_dvd_one)
          · rw [hr_eq] at hr_d; exact (hq2_d1 hr_d).elim
        have hsub2 : (σ 1 (q₂ ^ 2)).primeFactors ⊆ {7} := by
          intro r hr
          have hr_idx := Nat.primeFactors_mono hσ2_idx hidx_pos.ne' hr
          rw [hidx, hq0_eq7, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_idx
          have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
          have hr_d : r ∣ σ 1 (q₂ ^ 2) := Nat.dvd_of_mem_primeFactors hr
          rcases hr_idx with hr_eq | hr_eq | hr_eq
          · exact Finset.mem_singleton.mpr hr_eq
          · rw [hr_eq] at hr_d; exact (hq1_d2 hr_d).elim
          · rw [hr_eq] at hr_d hr_p
            exact absurd (Nat.dvd_gcd dvd_rfl hr_d)
              (by rw [(coprime_prime_sigma_one_prime_pow hq2_p 2).gcd_eq_one]; exact hr_p.not_dvd_one)
        set a := (σ 1 (q₁ ^ 2)).factorization 7
        set c := (σ 1 (q₂ ^ 2)).factorization 7
        have hpow1 := eq_prime_pow_of_primeFactors_subset_singleton_pq
          (by rw [hσ1_eq]; positivity) hsub1
        have hpow2 := eq_prime_pow_of_primeFactors_subset_singleton_pq
          (by rw [hσ2_eq]; positivity) hsub2
        have hlt_pow : 7 ^ a < 7 ^ c := by
          rw [← hpow1, ← hpow2, hσ1_eq, hσ2_eq]
          exact Nat.add_lt_add_right
            (Nat.add_lt_add (Nat.pow_lt_pow_left h12 (by decide)) h12) 1
        have hac : a + 1 ≤ c := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : c ≤ a)
          omega
        have h7mul : 7 * (q₁ ^ 2 + q₁ + 1) ≤ q₂ ^ 2 + q₂ + 1 := by
          calc 7 * (q₁ ^ 2 + q₁ + 1) = 7 * 7 ^ a := by rw [← hσ1_eq, hpow1]
            _ = 7 ^ (a + 1) := (pow_succ' 7 a).symm
            _ ≤ 7 ^ c := Nat.pow_le_pow_right (by decide : 0 < 7) hac
            _ = q₂ ^ 2 + q₂ + 1 := by rw [← hpow2, hσ2_eq]
        have hq2_lt : q₂ < 2 * q₁ := by omega
        have hq2_sq : q₂ ^ 2 < (2 * q₁) ^ 2 := Nat.pow_lt_pow_left hq2_lt (by decide)
        have h4 : (2 * q₁) ^ 2 = 4 * q₁ ^ 2 := by ring
        omega

/-- **100% Unconditional Parity Kill of `sharpnessTrinomialThreeThreeThree` on ALL Odd Primes**:
`X₁ X₂ + X₀ X₁ - 9 X₀ X₂` NEVER vanishes at `(q₀⁻³, q₁⁻³, q₂⁻³)` for ANY odd primes
`q₀, q₁, q₂` (since `q₀³ + q₂³` is even while `9 q₁³` is odd). -/
theorem sharpnessTrinomialThreeThreeThree_ne_zero_on_odd_primes
    {q₀ q₁ q₂ : ℕ} (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (ho₀ : Odd q₀) (ho₁ : Odd q₁) (ho₂ : Odd q₂) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ ((![q₀, q₁, q₂] i ^ 3 : ℚ)⁻¹))
      sharpnessTrinomialThreeThreeThree ≠ 0 := by
  intro hvan
  have hq0_ne : (q₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀.ne_zero
  have hq1_ne : (q₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne_zero
  have hq2_ne : (q₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne_zero
  simp only [sharpnessTrinomialThreeThreeThree, map_sub, map_add, map_mul, map_ofNat, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hvan
  have hmul := congrArg (· * ((q₀ : ℚ) ^ 3 * (q₁ : ℚ) ^ 3 * (q₂ : ℚ) ^ 3)) hvan
  rw [zero_mul] at hmul
  have hclear_q : (q₀ : ℚ) ^ 3 + (q₂ : ℚ) ^ 3 = 9 * (q₁ : ℚ) ^ 3 := by
    have hrew : (((q₁ : ℚ) ^ 3)⁻¹ * ((q₂ : ℚ) ^ 3)⁻¹ + ((q₀ : ℚ) ^ 3)⁻¹ * ((q₁ : ℚ) ^ 3)⁻¹ -
        9 * ((q₀ : ℚ) ^ 3)⁻¹ * ((q₂ : ℚ) ^ 3)⁻¹) *
        ((q₀ : ℚ) ^ 3 * (q₁ : ℚ) ^ 3 * (q₂ : ℚ) ^ 3) =
        (q₀ : ℚ) ^ 3 + (q₂ : ℚ) ^ 3 - 9 * (q₁ : ℚ) ^ 3 := by
      field_simp
    rw [hrew] at hmul
    linarith
  have hclear : q₀ ^ 3 + q₂ ^ 3 = 9 * q₁ ^ 3 := by exact_mod_cast hclear_q
  have hev : Even (q₀ ^ 3 + q₂ ^ 3) := (ho₀.pow).add_odd (ho₂.pow)
  have hodd : Odd (9 * q₁ ^ 3) := (by decide : Odd 9).mul (ho₁.pow)
  rw [hclear] at hev
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-! ### Block 4 — Anti-Spoof (`descartesSpoof`, Voight `-127`) & `2 + 2` Split Sharpness Witness -/

/-- Exact `2 + 2` split quadrinomial witness `(X₀ - 1/3^7) * (X₁ - 1/5^7)` scaled to `ℤ[X₀, X₁]`:
has `support.card = 4` and vanishes on infinitely many distinct prime pairs `(3, q₁)` at
`L = (7, 7)` (`1/7 + 1/7 = 2/7 < 1/3`), showing that `∃ i, q i ≤ M` in
`mvPolynomial_fink_card_four_elim_of_four_term_abc` is sharp. -/
@[expose] noncomputable def splitQuadrinomialWitness : MvPolynomial (Fin 2) ℤ :=
  (C (3 ^ 7 : ℤ) * X 0 - 1) * (C (5 ^ 7 : ℤ) * X 1 - 1)

/-- **Anti-Spoof (`descartesSpoof`, Voight `-127`) & `2 + 2` Split Quadrinomial Filter**:
certifies Descartes's spoof (`¬ Prime 22021`, `22021 = 19² · 61`), Voight's signed spoof
(`-127 < 0`, `Prime 127`), and the exact 4-term `2 + 2` split witness `splitQuadrinomialWitness`
vanishing at `(3⁻⁷, q₁⁻⁷)` for every prime `q₁`. -/
theorem descartes_and_voight_quadrinomial_whitebox_filter :
    (IsSpoofPerfect descartesSpoof ∧ (22021, 1) ∈ descartesSpoof ∧
      22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021) ∧
    ((1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
        2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
      (-127 : ℤ) < 0 ∧ Nat.Prime 127) ∧
    (splitQuadrinomialWitness ≠ 0 ∧
      splitQuadrinomialWitness.support.card = 4 ∧
      ∀ q₁ : ℕ, q₁.Prime →
        MvPolynomial.aeval
          (fun i : Fin 2 ↦ if i = 0 then ((3 ^ 7 : ℚ)⁻¹) else ((q₁ ^ 7 : ℚ)⁻¹))
          splitQuadrinomialWitness = 0) := by
  set α₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  set α₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set α₂ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  set α₃ : Fin 2 →₀ ℕ := 0
  have h01 : α₀ ≠ α₁ := fun h ↦ by
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    simp only [α₀, α₁, add_apply, Finsupp.single_apply] at h1; norm_num at h1
  have h02 : α₀ ≠ α₂ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp only [α₀, α₂, add_apply, Finsupp.single_apply] at h0; norm_num at h0
  have h03 : α₀ ≠ α₃ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp only [α₀, α₃, add_apply, Finsupp.single_apply, zero_apply] at h0; norm_num at h0
  have h12 : α₁ ≠ α₂ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp only [α₁, α₂, Finsupp.single_apply] at h0; norm_num at h0
  have h13 : α₁ ≠ α₃ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp only [α₁, α₃, Finsupp.single_apply, zero_apply] at h0; norm_num at h0
  have h23 : α₂ ≠ α₃ := fun h ↦ by
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    simp only [α₂, α₃, Finsupp.single_apply, zero_apply] at h1; norm_num at h1
  have hform : splitQuadrinomialWitness =
      monomial α₀ (3 ^ 7 * 5 ^ 7) + monomial α₁ (-(3 ^ 7)) +
      monomial α₂ (-(5 ^ 7)) + monomial α₃ 1 := by
    have h1 : C (3 ^ 7 : ℤ) * X (0 : Fin 2) = monomial α₁ (3 ^ 7) := by
      rw [X, C_mul_monomial, mul_one]
    have h2 : C (5 ^ 7 : ℤ) * X (1 : Fin 2) = monomial α₂ (5 ^ 7) := by
      rw [X, C_mul_monomial, mul_one]
    have h3 : (1 : MvPolynomial (Fin 2) ℤ) = monomial α₃ 1 := rfl
    rw [splitQuadrinomialWitness, h1, h2]
    have hexp : (monomial α₁ (3 ^ 7 : ℤ) - 1) * (monomial α₂ (5 ^ 7 : ℤ) - 1) =
        monomial α₁ (3 ^ 7 : ℤ) * monomial α₂ (5 ^ 7 : ℤ) -
        monomial α₁ (3 ^ 7 : ℤ) - monomial α₂ (5 ^ 7 : ℤ) + 1 := by ring
    rw [hexp, monomial_mul_monomial, h3]
    simp only [α₀, α₁, α₂, sub_eq_add_neg, ← map_neg]
  have hsupp : splitQuadrinomialWitness.support = {α₀, α₁, α₂, α₃} := by
    ext β
    rw [MvPolynomial.mem_support_iff, hform, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      add_apply, add_apply, add_apply,
      coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hb0 : β = α₀
    · subst hb0; simp only [h01, h02, h03, ↓reduceIte, true_or, iff_true]; norm_num
    · by_cases hb1 : β = α₁
      · subst hb1; simp only [h01.symm, h12, h13, ↓reduceIte, true_or, or_true, iff_true]; norm_num
      · by_cases hb2 : β = α₂
        · subst hb2; simp only [h02.symm, h12.symm, h23, ↓reduceIte, true_or, or_true, iff_true]
          norm_num
        · by_cases hb3 : β = α₃
          · subst hb3
            simp only [h03.symm, h13.symm, h23.symm, ↓reduceIte, or_true, iff_true]; norm_num
          · simp only [hb0, hb1, hb2, hb3, ↓reduceIte, or_self, iff_false]; norm_num
  have hcard4 : splitQuadrinomialWitness.support.card = 4 := by
    rw [hsupp]
    have hnot0 : α₀ ∉ ({α₁, α₂, α₃} : Finset (Fin 2 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02, h03⟩
    rw [Finset.card_insert_of_notMem hnot0,
      Finset.card_eq_three.mpr ⟨α₁, α₂, α₃, h12, h13, h23, rfl⟩]
  have hne : splitQuadrinomialWitness ≠ 0 := by
    intro h0; rw [h0, support_zero, Finset.card_empty] at hcard4; omega
  have hvan : ∀ q₁ : ℕ, q₁.Prime →
      MvPolynomial.aeval
        (fun i : Fin 2 ↦ if i = 0 then ((3 ^ 7 : ℚ)⁻¹) else ((q₁ ^ 7 : ℚ)⁻¹))
        splitQuadrinomialWitness = 0 := by
    intro q₁ _
    simp only [splitQuadrinomialWitness, map_mul, map_sub, map_one, aeval_X, aeval_C]
    simp only [eq_intCast, ite_true]
    norm_num
  obtain ⟨hvoight, _, h127, hneg127, _⟩ := voight_spoof
  exact ⟨⟨descartesSpoof_isSpoofPerfect, by decide, by norm_num, by norm_num⟩,
    ⟨hvoight, hneg127, h127⟩,
    ⟨hne, hcard4, hvan⟩⟩

end Strategy.Proofs
