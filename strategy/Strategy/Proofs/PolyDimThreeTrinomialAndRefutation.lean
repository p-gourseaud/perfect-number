module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.Helpers
public import Assumptions.ExternalConjectures

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Front 2 Module C — `k = 2, 3` Trinomial `Poly = 0` Elimination & Unconditional Refutations

Self-contained module establishing:
1. **Block 1** — Unconditional `q_i`-adic Pattern-A divisibility & Archimedean constant-term
   bounds for `MvPolynomial (Fin k) ℤ` evaluated at inverse prime powers `(q_i ^ L_i)⁻¹`
   (for all `k` and `L_i ≥ 1`), yielding immediate unconditional elimination of monomials,
   binomials, degree-1 active coordinates, and degree-2 pure squares.
2. **Block 2** — Complete `k = 2` and `k = 3` trinomial (`P.support.card ≤ 3`) elimination under
   `EffectiveABCConjectureStmt` alone whenever `∑ 1 / L_i < 1`, covering all Lock C `ω(d) = 3`
   triples with `e₀ ≥ 2` (including Structural Wall #2 `(7, 3, 3)`), plus the sharp `(3, 3, 3)`
   witness `X₁ X₂ + X₀ X₁ - 9 X₀ X₂`.
3. **Block 3** — Unconditional obstructions to black-box `k = 2, 3` `Poly = 0` elimination
   (`gapPolyTwoVar` / `zhangPoly` for bounded prime gaps & twin primes, `threeAPPolyThreeVar` for
   van der Corput 3-APs of primes, and the CE-5 smooth-shifted cyclotomic chain defeating
   poly-free `k = 2` `JointRadicalBound` at `η = 1 / 18`).
4. **Block 4** — Concrete prime witnesses and Descartes's anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open Assumptions Finset MvPolynomial

/-! ### Block 1 — Unconditional `q_i`-Adic Pattern-A & Archimedean Constant-Term Miracles -/

/-- Height `H(P) = max_{α ∈ supp P} |c_α|` of an integer multivariate polynomial. -/
@[expose] def polyHeight {k : ℕ} (P : MvPolynomial (Fin k) ℤ) : ℕ :=
  P.support.sup fun α ↦ (P.coeff α).natAbs

private theorem coeff_natAbs_le_polyHeight {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    {α : Fin k →₀ ℕ} (hα : α ∈ P.support) :
    (P.coeff α).natAbs ≤ polyHeight P :=
  Finset.le_sup (f := fun β ↦ (P.coeff β).natAbs) hα

private theorem cleared_denom_sum_eq_zero {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (Q D : Fin k → ℕ) (hQ : ∀ j, 0 < Q j)
    (hD : ∀ α ∈ P.support, ∀ j, α j ≤ D j)
    (heval : MvPolynomial.aeval (fun j : Fin k ↦ ((Q j : ℚ)⁻¹)) P = 0) :
    ∑ α ∈ P.support, P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) = 0 := by
  have hq0 : ∀ j : Fin k, (Q j : ℚ) ≠ 0 := fun j ↦ Nat.cast_ne_zero.mpr (hQ j).ne'
  have hmul : (∏ j : Fin k, ((Q j : ℚ) ^ D j)) *
      MvPolynomial.aeval (fun j : Fin k ↦ ((Q j : ℚ)⁻¹)) P = 0 := by
    rw [heval, mul_zero]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum] at hmul
  have hterm : ∀ α ∈ P.support,
      (∏ j : Fin k, (Q j : ℚ) ^ D j) *
        ((algebraMap ℤ ℚ) (P.coeff α) * ∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j) =
      ((P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) : ℤ) : ℚ) := by
    intro α hα
    have hprod : (∏ j : Fin k, (Q j : ℚ) ^ D j) * (∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j) =
        ∏ j : Fin k, (Q j : ℚ) ^ (D j - α j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hle : α j ≤ D j := hD α hα j
      have hne : (Q j : ℚ) ≠ 0 := hq0 j
      rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero (α j) hne), ← pow_add,
        Nat.sub_add_cancel hle]
    calc
      (∏ j : Fin k, (Q j : ℚ) ^ D j) *
          ((algebraMap ℤ ℚ) (P.coeff α) * ∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j)
        = (P.coeff α : ℚ) *
            ((∏ j : Fin k, (Q j : ℚ) ^ D j) * ∏ j : Fin k, ((Q j : ℚ)⁻¹) ^ α j) := by
            rw [eq_intCast]; ring
      _ = (P.coeff α : ℚ) * ∏ j : Fin k, (Q j : ℚ) ^ (D j - α j) := by rw [hprod]
      _ = ((P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) : ℤ) : ℚ) := by
            push_cast; rfl
  have hcast : ((∑ α ∈ P.support,
      P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) : ℤ) : ℚ) = 0 := by
    rw [Int.cast_sum]
    simpa only [Finset.sum_congr rfl hterm] using hmul
  exact_mod_cast hcast

/-- **Unconditional `q_i`-adic Pattern-A Miracle (all `k`, all `L_i ≥ 1`)**:
if `P(1/q₀^{L₀}, …, 1/q_{k-1}^{L_{k-1}}) = 0` for pairwise distinct primes `q_j` and coordinate `i`
has a unique monomial `α* ∈ P.support` attaining `P.degreeOf i`, then
`q_i ^ L_i ∣ |P.coeff α*|` and `q_i ^ L_i ≤ |P.coeff α*|`. -/
theorem pattern_A_q_adic_bound {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (q L : Fin k → ℕ) (hq : ∀ j, (q j).Prime) (hinj : Function.Injective q)
    (_hL : ∀ j, 1 ≤ L j)
    (heval : MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P = 0)
    (i : Fin k) (αs : Fin k →₀ ℕ) (hαs : αs ∈ P.support)
    (hmax : αs i = P.degreeOf i)
    (huniq : ∀ β ∈ P.support, β ≠ αs → β i < P.degreeOf i) :
    q i ^ L i ∣ (P.coeff αs).natAbs ∧ q i ^ L i ≤ (P.coeff αs).natAbs := by
  set Q : Fin k → ℕ := fun j ↦ q j ^ L j
  set D : Fin k → ℕ := fun j ↦ P.degreeOf j
  have hQ_pos : ∀ j, 0 < Q j := fun j ↦ pow_pos (hq j).pos (L j)
  have hevalQ : MvPolynomial.aeval (fun j : Fin k ↦ ((Q j : ℚ)⁻¹)) P = 0 := by
    simpa only [Q, Nat.cast_pow] using heval
  have hsum : ∑ α ∈ P.support, P.coeff α * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - α j)) = 0 :=
    cleared_denom_sum_eq_zero P Q D hQ_pos (fun α hα j ↦ MvPolynomial.le_degreeOf_of_mem_support j hα)
      hevalQ
  rw [← Finset.add_sum_erase _ _ hαs] at hsum
  have hdvd_rest : (Q i : ℤ) ∣
      ∑ β ∈ P.support.erase αs, P.coeff β * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - β j)) := by
    refine Finset.dvd_sum fun β hβ ↦ ?_
    have hβ_supp : β ∈ P.support := Finset.mem_of_mem_erase hβ
    have hβ_ne : β ≠ αs := Finset.ne_of_mem_erase hβ
    have hpos_exp : 0 < D i - β i := Nat.sub_pos_of_lt (huniq β hβ_supp hβ_ne)
    have hdvd_fac : (Q i : ℤ) ∣ ((Q i : ℤ) ^ (D i - β i)) := dvd_pow_self _ hpos_exp.ne'
    have hdvd_prod : (Q i : ℤ) ∣ ∏ j : Fin k, ((Q j : ℤ) ^ (D j - β j)) :=
      dvd_trans hdvd_fac (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact dvd_mul_of_dvd_right hdvd_prod _
  have hdvd_lead : (Q i : ℤ) ∣ P.coeff αs * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - αs j)) := by
    have heq : P.coeff αs * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - αs j)) =
        -(∑ β ∈ P.support.erase αs, P.coeff β * ∏ j : Fin k, ((Q j : ℤ) ^ (D j - β j))) := by
      linarith
    rw [heq]
    exact dvd_neg.mpr hdvd_rest
  have hdvd_nat : Q i ∣ (P.coeff αs).natAbs * ∏ j : Fin k, (Q j) ^ (D j - αs j) := by
    have hnat := Int.natAbs_dvd_natAbs.mpr hdvd_lead
    have hprod_nat : (∏ j : Fin k, ((Q j : ℤ) ^ (D j - αs j))).natAbs =
        ∏ j : Fin k, (Q j) ^ (D j - αs j) := by
      have hcast : ∏ j : Fin k, ((Q j : ℤ) ^ (D j - αs j)) =
          ((∏ j : Fin k, (Q j) ^ (D j - αs j) : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, Int.natAbs_natCast]
    rw [Int.natAbs_natCast, Int.natAbs_mul, hprod_nat] at hnat
    exact hnat
  have hcop : Nat.Coprime (Q i) (∏ j : Fin k, (Q j) ^ (D j - αs j)) := by
    refine Nat.Coprime.prod_right fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [D, hmax, Nat.sub_self, pow_zero]
      exact Nat.coprime_one_right _
    · have hcop_q : Nat.Coprime (q i) (q j) :=
        (Nat.coprime_primes (hq i) (hq j)).mpr (fun h ↦ hji (hinj h.symm))
      exact (hcop_q.pow (L i) (L j)).pow_right (D j - αs j)
  have hdvd : Q i ∣ (P.coeff αs).natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
  have hc_pos : 0 < (P.coeff αs).natAbs :=
    Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hαs)
  exact ⟨hdvd, Nat.le_of_dvd hc_pos hdvd⟩

/-- A single-monomial polynomial (`P.support.card = 1`) never vanishes at inverse prime powers. -/
theorem monomial_prime_power_ne_zero {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hcard : P.support.card = 1) (q L : Fin k → ℕ) (hq : ∀ j, (q j).Prime) :
    MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P ≠ 0 := by
  obtain ⟨α, hα⟩ := Finset.card_eq_one.mp hcard
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', hα, Finset.sum_singleton]
  have hc_ne : P.coeff α ≠ 0 :=
    MvPolynomial.mem_support_iff.mp (hα.symm ▸ Finset.mem_singleton_self α)
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  · rw [eq_intCast]
    exact Int.cast_ne_zero.mpr hc_ne
  · exact pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hq j).ne_zero)))

/-- Any vanishing nonzero polynomial with at most `2` terms (`binomial`) unconditionally bounds
at least one prime power `q_i ^ L_i ≤ polyHeight P`. -/
theorem binomial_poly_coord_bounded {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hP : P ≠ 0) (hcard : P.support.card ≤ 2)
    (q L : Fin k → ℕ) (hq : ∀ j, (q j).Prime) (hinj : Function.Injective q)
    (hL : ∀ j, 1 ≤ L j)
    (heval : MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P = 0) :
    ∃ i : Fin k, q i ^ L i ≤ polyHeight P := by
  have hne0 : P.support.card ≠ 0 := by
    intro h0
    exact hP (MvPolynomial.support_eq_empty.mp (Finset.card_eq_zero.mp h0))
  have hne1 : P.support.card ≠ 1 := fun h1 ↦ monomial_prime_power_ne_zero P h1 q L hq heval
  have hcard2 : P.support.card = 2 := by omega
  obtain ⟨α, β, hαβ, hsupp⟩ := Finset.card_eq_two.mp hcard2
  have hex : ∃ i : Fin k, α i ≠ β i := by
    by_contra hall
    push Not at hall
    exact hαβ (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  have hα_mem : α ∈ P.support := hsupp.symm ▸ Finset.mem_insert_self α {β}
  have hβ_mem : β ∈ P.support := hsupp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self β)
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hdeg : β i = P.degreeOf i := by
      refine le_antisymm (MvPolynomial.le_degreeOf_of_mem_support i hβ_mem) ?_
      rw [MvPolynomial.degreeOf_eq_sup, hsupp]
      simp only [Finset.sup_insert, Finset.sup_singleton, sup_le_iff]
      exact ⟨hlt.le, le_rfl⟩
    have huniq : ∀ γ ∈ P.support, γ ≠ β → γ i < P.degreeOf i := by
      intro γ hγ hne
      rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hγ
      rcases hγ with rfl | rfl
      · rwa [← hdeg]
      · exact (hne rfl).elim
    exact ⟨i, (pattern_A_q_adic_bound P q L hq hinj hL heval i β hβ_mem hdeg huniq).2.trans
      (coeff_natAbs_le_polyHeight P hβ_mem)⟩
  · have hdeg : α i = P.degreeOf i := by
      refine le_antisymm (MvPolynomial.le_degreeOf_of_mem_support i hα_mem) ?_
      rw [MvPolynomial.degreeOf_eq_sup, hsupp]
      simp only [Finset.sup_insert, Finset.sup_singleton, sup_le_iff]
      exact ⟨le_rfl, hgt.le⟩
    have huniq : ∀ γ ∈ P.support, γ ≠ α → γ i < P.degreeOf i := by
      intro γ hγ hne
      rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hγ
      rcases hγ with rfl | rfl
      · exact (hne rfl).elim
      · rwa [← hdeg]
    exact ⟨i, (pattern_A_q_adic_bound P q L hq hinj hL heval i α hα_mem hdeg huniq).2.trans
      (coeff_natAbs_le_polyHeight P hα_mem)⟩

private theorem finsupp_eq_single_of_sum_le {k : ℕ} {α : Fin k →₀ ℕ} {i : Fin k} {m : ℕ}
    (hsum : α.sum (fun _ e ↦ e) ≤ m) (hge : m ≤ α i) :
    α = Finsupp.single i m := by
  have hle_sum : α i ≤ α.sum (fun _ e ↦ e) := by
    by_cases hi : i ∈ α.support
    · exact Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
  have hαi : α i = m := le_antisymm (hle_sum.trans hsum) hge
  ext j
  by_cases hji : j = i
  · subst hji; rw [hαi, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hji]
    by_contra hj0
    have hj_mem : j ∈ α.support := Finsupp.mem_support_iff.mpr hj0
    by_cases hm0 : m = 0
    · have hj_le : α j ≤ α.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun x ↦ α x) (fun _ _ ↦ Nat.zero_le _) hj_mem
      omega
    · have hi_mem : i ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
      have hpair : α i + α j ≤ α.sum (fun _ e ↦ e) := by
        have hsub : ({i, j} : Finset (Fin k)) ⊆ α.support := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc α i + α j = ∑ x ∈ ({i, j} : Finset (Fin k)), α x := by
              rw [Finset.sum_pair (Ne.symm hji)]
          _ ≤ α.sum (fun _ e ↦ e) := Finset.sum_le_sum_of_subset hsub
      omega

/-- Every active coordinate (`0 < P.degreeOf i`) of a vanishing total-degree `≤ 1` polynomial is
unconditionally Pattern-A bounded: `q_i ^ L_i ∣ |c_{e_i}|` and `q_i ^ L_i ≤ polyHeight P`. -/
theorem deg_one_poly_all_active_coords_bounded {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hdeg : P.totalDegree ≤ 1)
    (q L : Fin k → ℕ) (hq : ∀ j, (q j).Prime) (hinj : Function.Injective q)
    (hL : ∀ j, 1 ≤ L j)
    (heval : MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P = 0)
    (i : Fin k) (hact : 0 < P.degreeOf i) :
    q i ^ L i ∣ (P.coeff (Finsupp.single i 1)).natAbs ∧ q i ^ L i ≤ polyHeight P := by
  have hdeg_le1 : P.degreeOf i ≤ 1 := (P.degreeOf_le_totalDegree i).trans hdeg
  have hdeg_eq1 : P.degreeOf i = 1 := by omega
  have hex : ∃ α ∈ P.support, 1 ≤ α i := by
    rw [MvPolynomial.degreeOf_eq_sup] at hact
    obtain ⟨α, hα, hαi⟩ := Finset.lt_sup_iff.mp hact
    exact ⟨α, hα, hαi⟩
  obtain ⟨α, hα, hαi⟩ := hex
  have hα_eq : α = Finsupp.single i 1 :=
    finsupp_eq_single_of_sum_le ((MvPolynomial.le_totalDegree hα).trans hdeg) hαi
  have hs_mem : Finsupp.single i 1 ∈ P.support := hα_eq ▸ hα
  have hmax : (Finsupp.single i 1 : Fin k →₀ ℕ) i = P.degreeOf i := by
    rw [Finsupp.single_eq_same, hdeg_eq1]
  have huniq : ∀ β ∈ P.support, β ≠ Finsupp.single i 1 → β i < P.degreeOf i := by
    intro β hβ hne
    rw [hdeg_eq1]
    by_contra hge
    exact hne (finsupp_eq_single_of_sum_le ((MvPolynomial.le_totalDegree hβ).trans hdeg) (by omega))
  have hpat := pattern_A_q_adic_bound P q L hq hinj hL heval i (Finsupp.single i 1) hs_mem hmax huniq
  exact ⟨hpat.1, hpat.2.trans (coeff_natAbs_le_polyHeight P hs_mem)⟩

/-- Any coordinate with a nonzero pure square `X_i^2` in a vanishing total-degree `≤ 2` polynomial
is unconditionally Pattern-A bounded: `q_i ^ L_i ∣ |c_{2 e_i}|` and `q_i ^ L_i ≤ |c_{2 e_i}|`. -/
theorem deg_two_with_pure_square_bounded {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hdeg : P.totalDegree ≤ 2)
    (q L : Fin k → ℕ) (hq : ∀ j, (q j).Prime) (hinj : Function.Injective q)
    (hL : ∀ j, 1 ≤ L j)
    (heval : MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P = 0)
    (i : Fin k) (hsq : P.coeff (Finsupp.single i 2) ≠ 0) :
    q i ^ L i ∣ (P.coeff (Finsupp.single i 2)).natAbs ∧
      q i ^ L i ≤ (P.coeff (Finsupp.single i 2)).natAbs := by
  have hs_mem : Finsupp.single i 2 ∈ P.support := MvPolynomial.mem_support_iff.mpr hsq
  have hdeg_le2 : P.degreeOf i ≤ 2 := (P.degreeOf_le_totalDegree i).trans hdeg
  have h2_le : 2 ≤ P.degreeOf i := by
    have h := MvPolynomial.le_degreeOf_of_mem_support i hs_mem
    rwa [Finsupp.single_eq_same] at h
  have hdeg_eq2 : P.degreeOf i = 2 := by omega
  have hmax : (Finsupp.single i 2 : Fin k →₀ ℕ) i = P.degreeOf i := by
    rw [Finsupp.single_eq_same, hdeg_eq2]
  have huniq : ∀ β ∈ P.support, β ≠ Finsupp.single i 2 → β i < P.degreeOf i := by
    intro β hβ hne
    rw [hdeg_eq2]
    by_contra hge
    exact hne (finsupp_eq_single_of_sum_le ((MvPolynomial.le_totalDegree hβ).trans hdeg) (by omega))
  exact pattern_A_q_adic_bound P q L hq hinj hL heval i (Finsupp.single i 2) hs_mem hmax huniq

/-- **Archimedean Constant-Term Miracle (all `k`, all `L_i`)**:
if `P.coeff 0 ≠ 0` and `P(1/q₀^{L₀}, …, 1/q_{k-1}^{L_{k-1}}) = 0`, then the minimum coordinate
satisfies `q_i ^ L_i ≤ ∑_{α ∈ supp P \ {0}} |P.coeff α|`. -/
theorem nonzero_const_term_min_coord_bounded {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hc0 : P.coeff 0 ≠ 0)
    (q L : Fin k → ℕ) (hq : ∀ j, (q j).Prime)
    (heval : MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P = 0) :
    ∃ i : Fin k, q i ^ L i ≤ ∑ α ∈ P.support.erase 0, (P.coeff α).natAbs := by
  set M : ℕ := ∑ α ∈ P.support.erase 0, (P.coeff α).natAbs
  by_contra hall
  push Not at hall
  have h0_mem : (0 : Fin k →₀ ℕ) ∈ P.support := MvPolynomial.mem_support_iff.mpr hc0
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← Finset.add_sum_erase _ _ h0_mem] at heval
  have h0_term : (algebraMap ℤ ℚ) (P.coeff 0) *
      ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ ((0 : Fin k →₀ ℕ) j) = (P.coeff 0 : ℚ) := by
    simp only [eq_intCast, FunLike.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      mul_one]
  rw [h0_term] at heval
  have habs_eq : |(P.coeff 0 : ℚ)| =
      |∑ α ∈ P.support.erase 0,
        (P.coeff α : ℚ) * ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j| := by
    have hneg : (P.coeff 0 : ℚ) = -(∑ α ∈ P.support.erase 0,
        (P.coeff α : ℚ) * ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j) := by
      simpa only [eq_intCast] using eq_neg_of_add_eq_zero_left heval
    rw [hneg, abs_neg]
  have hc0_ge1 : (1 : ℚ) ≤ |(P.coeff 0 : ℚ)| := by
    have h1 : (1 : ℕ) ≤ (P.coeff 0).natAbs := Int.natAbs_pos.mpr hc0
    have h1q : (1 : ℚ) ≤ ((P.coeff 0).natAbs : ℚ) := by exact_mod_cast h1
    have habs0 : |(P.coeff 0 : ℚ)| = ((P.coeff 0).natAbs : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rwa [habs0]
  rcases (P.support.erase 0).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty, abs_zero] at habs_eq
    linarith
  · have hM_pos : 0 < M := by
      obtain ⟨α₀, hα₀⟩ := hne
      have hα₀_pos : 0 < (P.coeff α₀).natAbs :=
        Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hα₀))
      exact lt_of_lt_of_le hα₀_pos
        (Finset.single_le_sum (f := fun α ↦ (P.coeff α).natAbs) (fun _ _ ↦ Nat.zero_le _) hα₀)
    have hM_qpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
    have hterm_lt : ∀ α ∈ P.support.erase 0,
        |(P.coeff α : ℚ) * ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j| <
          ((P.coeff α).natAbs : ℚ) * (M : ℚ)⁻¹ := by
      intro α hα
      have hα_ne0 : α ≠ 0 := Finset.ne_of_mem_erase hα
      have hex_j : ∃ j₀ : Fin k, 1 ≤ α j₀ := by
        by_contra hno
        push Not at hno
        exact hα_ne0 (Finsupp.ext fun j ↦ Nat.lt_one_iff.mp (hno j))
      obtain ⟨j₀, hj₀⟩ := hex_j
      have hfac_le1 : ∀ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j ≤ 1 := by
        intro j
        have hq1 : (1 : ℚ) ≤ (q j ^ L j : ℚ) := by
          exact_mod_cast Nat.one_le_pow (L j) (q j) (hq j).pos
        have hinv_le1 : ((q j ^ L j : ℚ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hq1
        exact pow_le_one₀ (by positivity) hinv_le1
      have hprod_le : ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j ≤ (q j₀ ^ L j₀ : ℚ)⁻¹ := by
        have h1 : ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j ≤ ((q j₀ ^ L j₀ : ℚ)⁻¹) ^ α j₀ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
          have hrest : ∏ j ∈ Finset.univ.erase j₀, ((q j ^ L j : ℚ)⁻¹) ^ α j ≤ 1 :=
            Finset.prod_le_one₀ (fun j _ ↦ by positivity) (fun j _ ↦ hfac_le1 j)
          exact mul_le_of_le_one_right (by positivity) hrest
        have hq1 : (1 : ℚ) ≤ (q j₀ ^ L j₀ : ℚ) := by
          exact_mod_cast Nat.one_le_pow (L j₀) (q j₀) (hq j₀).pos
        have h2 : ((q j₀ ^ L j₀ : ℚ)⁻¹) ^ α j₀ ≤ ((q j₀ ^ L j₀ : ℚ)⁻¹) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq1) hj₀
        simpa only [pow_one] using h1.trans h2
      have hinv_lt : (q j₀ ^ L j₀ : ℚ)⁻¹ < (M : ℚ)⁻¹ := by
        have hM_lt : (M : ℚ) < (q j₀ ^ L j₀ : ℚ) := by exact_mod_cast hall j₀
        exact inv_strictAnti₀ hM_qpos hM_lt
      have hc_pos : (0 : ℚ) < ((P.coeff α).natAbs : ℚ) :=
        Nat.cast_pos.mpr (Int.natAbs_pos.mpr
          (MvPolynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hα)))
      have hprod_nn : 0 ≤ ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j :=
        Finset.prod_nonneg fun j _ ↦ by positivity
      have habs_c : |(P.coeff α : ℚ)| = ((P.coeff α).natAbs : ℚ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [abs_mul, habs_c, abs_of_nonneg hprod_nn]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hprod_le hinv_lt) hc_pos
    have hsum_lt : |∑ α ∈ P.support.erase 0,
        (P.coeff α : ℚ) * ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j| < 1 := by
      calc
        |∑ α ∈ P.support.erase 0,
            (P.coeff α : ℚ) * ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j|
          ≤ ∑ α ∈ P.support.erase 0,
              |(P.coeff α : ℚ) * ∏ j : Fin k, ((q j ^ L j : ℚ)⁻¹) ^ α j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ α ∈ P.support.erase 0, ((P.coeff α).natAbs : ℚ) * (M : ℚ)⁻¹ :=
            Finset.sum_lt_sum_of_nonempty hne hterm_lt
        _ = (∑ α ∈ P.support.erase 0, ((P.coeff α).natAbs : ℚ)) * (M : ℚ)⁻¹ := by
            rw [Finset.sum_mul]
        _ = (M : ℚ) * (M : ℚ)⁻¹ := by
            have hcastM : (∑ α ∈ P.support.erase 0, ((P.coeff α).natAbs : ℚ)) = (M : ℚ) := by
              simp only [M, Nat.cast_sum]
            rw [hcastM]
        _ = 1 := mul_inv_cancel₀ hM_qpos.ne'
    linarith

/-! ### Block 2 — Complete `k = 2` & `k = 3` Trinomial (`card ≤ 3`) Elimination under `EffectiveABC` -/

private theorem radical_dvd_of_prime_dvd_pt {a M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ a → p ∣ M) : radical a ∣ M :=
  (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,
      h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hM.ne'⟩).trans
    (Nat.prod_primeFactors_dvd M)

private theorem radical_prime_pow_pt {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    radical (p ^ m) = p := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine radical_dvd_of_prime_dvd_pt hp.pos fun r hr hrd ↦ ?_
    rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrd)]
  · exact Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_pow_self p hm.ne', (pow_pos hp.pos m).ne'⟩)

private theorem int_sum_three_abc_triple {T₀ T₁ T₂ : ℤ}
    (h0 : T₀ ≠ 0) (h1 : T₁ ≠ 0) (h2 : T₂ ≠ 0) (hsum : T₀ + T₁ + T₂ = 0) :
    let g := Nat.gcd T₀.natAbs T₁.natAbs
    g ∣ T₀.natAbs ∧ g ∣ T₁.natAbs ∧ g ∣ T₂.natAbs ∧
      ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
        a * b * c = (T₀.natAbs / g) * (T₁.natAbs / g) * (T₂.natAbs / g) ∧
        T₀.natAbs ≤ g * c ∧ T₁.natAbs ≤ g * c ∧ T₂.natAbs ≤ g * c := by
  dsimp only
  set g : ℕ := Nat.gcd T₀.natAbs T₁.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h0)
  have hg0 : g ∣ T₀.natAbs := Nat.gcd_dvd_left _ _
  have hg1 : g ∣ T₁.natAbs := Nat.gcd_dvd_right _ _
  have hg2 : g ∣ T₂.natAbs := by
    have h0z : (g : ℤ) ∣ T₀ := Int.natCast_dvd.mpr hg0
    have h1z : (g : ℤ) ∣ T₁ := Int.natCast_dvd.mpr hg1
    have h2z : (g : ℤ) ∣ T₂ := by
      have heq : T₂ = -(T₀ + T₁) := by linarith
      rw [heq]
      exact dvd_neg.mpr (dvd_add h0z h1z)
    exact Int.natCast_dvd.mp h2z
  set u₀ : ℕ := T₀.natAbs / g
  set u₁ : ℕ := T₁.natAbs / g
  set u₂ : ℕ := T₂.natAbs / g
  have hu0_pos : 0 < u₀ := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) hg0) hg_pos
  have hu1_pos : 0 < u₁ := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr h1) hg1) hg_pos
  have hu2_pos : 0 < u₂ := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr h2) hg2) hg_pos
  have hcop01 : Nat.Coprime u₀ u₁ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul0 : g * u₀ = T₀.natAbs := Nat.mul_div_cancel' hg0
  have hmul1 : g * u₁ = T₁.natAbs := Nat.mul_div_cancel' hg1
  have hmul2 : g * u₂ = T₂.natAbs := Nat.mul_div_cancel' hg2
  have htri : u₀ + u₁ = u₂ ∨ u₀ + u₂ = u₁ ∨ u₁ + u₂ = u₀ := by
    have hT : T₀.natAbs + T₁.natAbs = T₂.natAbs ∨
        T₀.natAbs + T₂.natAbs = T₁.natAbs ∨ T₁.natAbs + T₂.natAbs = T₀.natAbs := by omega
    rcases hT with hT | hT | hT
    · left; nlinarith
    · right; left; nlinarith
    · right; right; nlinarith
  refine ⟨hg0, hg1, hg2, ?_⟩
  rcases htri with h | h | h
  · exact ⟨u₀, u₁, u₂, hu0_pos, hu1_pos, h, hcop01, rfl,
      by nlinarith, by nlinarith, by nlinarith⟩
  · have hcop02 : Nat.Coprime u₀ u₂ := by
      have h1' : Nat.Coprime u₀ (u₂ + u₀) := by rw [add_comm, h]; exact hcop01
      exact Nat.coprime_add_self_right.mp h1'
    exact ⟨u₀, u₂, u₁, hu0_pos, hu2_pos, h, hcop02, by ring,
      by nlinarith, by nlinarith, by nlinarith⟩
  · have hcop12 : Nat.Coprime u₁ u₂ := by
      have h1' : Nat.Coprime u₁ (u₂ + u₁) := by rw [add_comm, h]; exact hcop01.symm
      exact Nat.coprime_add_self_right.mp h1'
    exact ⟨u₁, u₂, u₀, hu1_pos, hu2_pos, h, hcop12, by ring,
      by nlinarith, by nlinarith, by nlinarith⟩

/-- Core `EffectiveABC` engine for 3-term polynomials in `Fin 3`: when `P.support.card = 3` and
`1/L₀ + 1/L₁ + 1/L₂ < 1`, EVERY genuinely active coordinate (`∃ α β ∈ supp P, α i ≠ β i`) is
uniformly bounded by a constant `M` depending only on `K`, `P`, and `L`. -/
theorem mvPolynomial_fin3_trinomial_all_active_coords_bounded_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (P : MvPolynomial (Fin 3) ℤ) (hcard : P.support.card = 3)
    (L : Fin 3 → ℕ) (hL : ∀ i, 1 ≤ L i)
    (hinv : L 1 * L 2 + L 0 * L 2 + L 0 * L 1 < L 0 * L 1 * L 2) :
    ∃ M : ℕ, ∀ q : Fin 3 → ℕ, (∀ i, (q i).Prime) → Function.Injective q →
      MvPolynomial.aeval (fun i : Fin 3 ↦ ((q i ^ L i : ℚ)⁻¹)) P = 0 →
      ∀ i : Fin 3, (∃ α ∈ P.support, ∃ β ∈ P.support, α i ≠ β i) → q i ≤ M := by
  set C_prod : ℕ := ∏ α ∈ P.support, (P.coeff α).natAbs
  have hC_pos : 0 < C_prod := Finset.prod_pos fun α hα ↦
    Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hα)
  have hC_rpos : (0 : ℝ) < (C_prod : ℝ) := Nat.cast_pos.mpr hC_pos
  have hL_rpos : ∀ i : Fin 3, (0 : ℝ) < (L i : ℝ) := fun i ↦ Nat.cast_pos.mpr (by have := hL i; omega)
  set S : ℝ := (1 : ℝ) / (L 0 : ℝ) + (1 : ℝ) / (L 1 : ℝ) + (1 : ℝ) / (L 2 : ℝ)
  have hS_pos : 0 < S := by
    have h0 := hL_rpos 0; have h1 := hL_rpos 1; have h2 := hL_rpos 2; positivity
  have hS_lt1 : S < 1 := by
    have h0 := (hL_rpos 0).ne'; have h1 := (hL_rpos 1).ne'; have h2 := (hL_rpos 2).ne'
    have hden_pos : (0 : ℝ) < (L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ) := by
      have := hL_rpos 0; have := hL_rpos 1; have := hL_rpos 2; positivity
    have hS_eq : S = ((L 1 : ℝ) * (L 2 : ℝ) + (L 0 : ℝ) * (L 2 : ℝ) + (L 0 : ℝ) * (L 1 : ℝ)) /
        ((L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ)) := by
      simp only [S]; field_simp
    rw [hS_eq, div_lt_one hden_pos]
    exact_mod_cast hinv
  set ε : ℝ := (1 - S) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  set δ : ℝ := 1 - (1 + ε) * S
  have hδ_pos : 0 < δ := by
    have hδ_eq : δ = (1 - S) * (2 - S) / 2 := by simp only [δ, ε]; ring
    rw [hδ_eq]
    nlinarith
  obtain ⟨hK_pos, hABC_bound⟩ := hABC ε hε_pos
  set B_real : ℝ := K ε * (C_prod : ℝ) ^ ((1 + ε) * (1 + S))
  have hB_pos : 0 < B_real := by positivity
  refine ⟨Nat.ceil ((C_prod : ℝ) * B_real ^ (1 / δ)), ?_⟩
  intro q hq hinj heval i_act ⟨α_a, hα_a, β_a, hβ_a, hne_a⟩
  obtain ⟨α₀, α₁, α₂, h01, h02, h12, hsupp⟩ := Finset.card_eq_three.mp hcard
  have hα0_mem : α₀ ∈ P.support := hsupp.symm ▸ Finset.mem_insert_self _ _
  have hα1_mem : α₁ ∈ P.support :=
    hsupp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hα2_mem : α₂ ∈ P.support :=
    hsupp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  set Q : Fin 3 → ℕ := fun j ↦ q j ^ L j
  set D : Fin 3 → ℕ := fun j ↦ P.degreeOf j
  have hQ_pos : ∀ j, 0 < Q j := fun j ↦ pow_pos (hq j).pos (L j)
  have hevalQ : MvPolynomial.aeval (fun j : Fin 3 ↦ ((Q j : ℚ)⁻¹)) P = 0 := by
    simpa only [Q, Nat.cast_pow] using heval
  have hsum := cleared_denom_sum_eq_zero P Q D hQ_pos
    (fun α hα j ↦ MvPolynomial.le_degreeOf_of_mem_support j hα) hevalQ
  set B₀ : ℕ := ∏ j : Fin 3, (Q j) ^ (D j - α₀ j)
  set B₁ : ℕ := ∏ j : Fin 3, (Q j) ^ (D j - α₁ j)
  set B₂ : ℕ := ∏ j : Fin 3, (Q j) ^ (D j - α₂ j)
  set T₀ : ℤ := P.coeff α₀ * (B₀ : ℤ)
  set T₁ : ℤ := P.coeff α₁ * (B₁ : ℤ)
  set T₂ : ℤ := P.coeff α₂ * (B₂ : ℤ)
  have hB0_pos : 0 < B₀ := Finset.prod_pos fun j _ ↦ pow_pos (hQ_pos j) _
  have hB1_pos : 0 < B₁ := Finset.prod_pos fun j _ ↦ pow_pos (hQ_pos j) _
  have hB2_pos : 0 < B₂ := Finset.prod_pos fun j _ ↦ pow_pos (hQ_pos j) _
  have hT0_ne : T₀ ≠ 0 := mul_ne_zero (MvPolynomial.mem_support_iff.mp hα0_mem)
    (Int.natCast_ne_zero.mpr hB0_pos.ne')
  have hT1_ne : T₁ ≠ 0 := mul_ne_zero (MvPolynomial.mem_support_iff.mp hα1_mem)
    (Int.natCast_ne_zero.mpr hB1_pos.ne')
  have hT2_ne : T₂ ≠ 0 := mul_ne_zero (MvPolynomial.mem_support_iff.mp hα2_mem)
    (Int.natCast_ne_zero.mpr hB2_pos.ne')
  have hT_sum : T₀ + T₁ + T₂ = 0 := by
    have hnot0 : α₀ ∉ ({α₁, α₂} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
    have hnot1 : α₁ ∉ ({α₂} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_singleton]; exact h12
    rw [hsupp, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton] at hsum
    have hcastB : ∀ α : Fin 3 →₀ ℕ,
        ∏ j : Fin 3, ((Q j : ℤ) ^ (D j - α j)) = ((∏ j : Fin 3, (Q j) ^ (D j - α j) : ℕ) : ℤ) := by
      intro α; push_cast; rfl
    simp only [hcastB] at hsum
    linarith
  have hC_eq : C_prod = (P.coeff α₀).natAbs * ((P.coeff α₁).natAbs * (P.coeff α₂).natAbs) := by
    have hnot0 : α₀ ∉ ({α₁, α₂} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
    have hnot1 : α₁ ∉ ({α₂} : Finset (Fin 3 →₀ ℕ)) := by
      simp only [Finset.mem_singleton]; exact h12
    simp only [C_prod, hsupp, Finset.prod_insert hnot0, Finset.prod_insert hnot1,
      Finset.prod_singleton]
  obtain ⟨hg0, hg1, hg2, a, b, c, ha_pos, hb_pos, habc, hcop, habc_prod, hT0_le, hT1_le, hT2_le⟩ :=
    int_sum_three_abc_triple hT0_ne hT1_ne hT2_ne hT_sum
  set g : ℕ := Nat.gcd T₀.natAbs T₁.natAbs
  have hT0_abs : T₀.natAbs = (P.coeff α₀).natAbs * B₀ := by
    simp only [T₀, Int.natAbs_mul, Int.natAbs_natCast]
  have hT1_abs : T₁.natAbs = (P.coeff α₁).natAbs * B₁ := by
    simp only [T₁, Int.natAbs_mul, Int.natAbs_natCast]
  have hT2_abs : T₂.natAbs = (P.coeff α₂).natAbs * B₂ := by
    simp only [T₂, Int.natAbs_mul, Int.natAbs_natCast]
  -- Every prime power dividing `g` divides `C_prod`, hence `g ≤ C_prod`.
  have hg_dvd_C : g ∣ C_prod := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p m hp hpm
    have hcop_B : ∀ (α : Fin 3 →₀ ℕ), (∀ j : Fin 3, p = q j → α j = D j) →
        Nat.Coprime (p ^ m) (∏ j : Fin 3, (Q j) ^ (D j - α j)) := by
      intro α hαp
      refine Nat.Coprime.prod_right fun j _ ↦ ?_
      by_cases hpj : p = q j
      · rw [hαp j hpj, Nat.sub_self, pow_zero]; exact Nat.coprime_one_right _
      · exact (((Nat.coprime_primes hp (hq j)).mpr hpj).pow m (L j)).pow_right _
    by_cases hex_q : ∃ j : Fin 3, p = q j
    · obtain ⟨j, rfl⟩ := hex_q
      have hmax_ex : α₀ j = D j ∨ α₁ j = D j ∨ α₂ j = D j := by
        have hD_eq : D j = max (α₀ j) (max (α₁ j) (α₂ j)) := by
          simp only [D, MvPolynomial.degreeOf_eq_sup, hsupp, Finset.sup_insert, Finset.sup_singleton]
        omega
      rcases hmax_ex with hj0 | hj1 | hj2
      · have hcop0 : Nat.Coprime (q j ^ m) B₀ :=
          hcop_B α₀ fun j' hjj' ↦ by rw [← hinj hjj']; exact hj0
        have hdvd0 : q j ^ m ∣ (P.coeff α₀).natAbs :=
          hcop0.dvd_of_dvd_mul_right (hT0_abs ▸ dvd_trans hpm hg0)
        rw [hC_eq]; exact dvd_mul_of_dvd_left hdvd0 _
      · have hcop1 : Nat.Coprime (q j ^ m) B₁ :=
          hcop_B α₁ fun j' hjj' ↦ by rw [← hinj hjj']; exact hj1
        have hdvd1 : q j ^ m ∣ (P.coeff α₁).natAbs :=
          hcop1.dvd_of_dvd_mul_right (hT1_abs ▸ dvd_trans hpm hg1)
        rw [hC_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd1 _) _
      · have hcop2 : Nat.Coprime (q j ^ m) B₂ :=
          hcop_B α₂ fun j' hjj' ↦ by rw [← hinj hjj']; exact hj2
        have hdvd2 : q j ^ m ∣ (P.coeff α₂).natAbs :=
          hcop2.dvd_of_dvd_mul_right (hT2_abs ▸ dvd_trans hpm hg2)
        rw [hC_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd2 _) _
    · push Not at hex_q
      have hcop0 : Nat.Coprime (p ^ m) B₀ := hcop_B α₀ fun j hpj ↦ (hex_q j hpj).elim
      have hdvd0 : p ^ m ∣ (P.coeff α₀).natAbs :=
        hcop0.dvd_of_dvd_mul_right (hT0_abs ▸ dvd_trans hpm hg0)
      rw [hC_eq]; exact dvd_mul_of_dvd_left hdvd0 _
  have hg_le_C : g ≤ C_prod := Nat.le_of_dvd hC_pos hg_dvd_C
  -- Active coordinates `A`: those where `D j` is not attained by all three monomials.
  set A : Finset (Fin 3) :=
    Finset.univ.filter fun j ↦ α₀ j < D j ∨ α₁ j < D j ∨ α₂ j < D j
  have hQ_le_Cc : ∀ j ∈ A, Q j ≤ C_prod * c := by
    intro j hj
    have hj_lt : α₀ j < D j ∨ α₁ j < D j ∨ α₂ j < D j := (Finset.mem_filter.mp hj).2
    have hfac : ∀ α : Fin 3 →₀ ℕ, α j < D j → Q j ≤ ∏ j' : Fin 3, (Q j') ^ (D j' - α j') := by
      intro α hlt
      have h1 : Q j ∣ (Q j) ^ (D j - α j) := dvd_pow_self _ (Nat.sub_pos_of_lt hlt).ne'
      have h2 : (Q j) ^ (D j - α j) ∣ ∏ j' : Fin 3, (Q j') ^ (D j' - α j') :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      exact Nat.le_of_dvd (Finset.prod_pos fun j' _ ↦ pow_pos (hQ_pos j') _) (dvd_trans h1 h2)
    rcases hj_lt with hlt | hlt | hlt
    · have h1 : Q j ≤ B₀ := hfac α₀ hlt
      have hc0 : 1 ≤ (P.coeff α₀).natAbs := Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hα0_mem)
      calc Q j ≤ 1 * B₀ := by omega
        _ ≤ (P.coeff α₀).natAbs * B₀ := Nat.mul_le_mul_right B₀ hc0
        _ = T₀.natAbs := hT0_abs.symm
        _ ≤ g * c := hT0_le
        _ ≤ C_prod * c := Nat.mul_le_mul_right c hg_le_C
    · have h1 : Q j ≤ B₁ := hfac α₁ hlt
      have hc1 : 1 ≤ (P.coeff α₁).natAbs := Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hα1_mem)
      calc Q j ≤ 1 * B₁ := by omega
        _ ≤ (P.coeff α₁).natAbs * B₁ := Nat.mul_le_mul_right B₁ hc1
        _ = T₁.natAbs := hT1_abs.symm
        _ ≤ g * c := hT1_le
        _ ≤ C_prod * c := Nat.mul_le_mul_right c hg_le_C
    · have h1 : Q j ≤ B₂ := hfac α₂ hlt
      have hc2 : 1 ≤ (P.coeff α₂).natAbs := Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hα2_mem)
      calc Q j ≤ 1 * B₂ := by omega
        _ ≤ (P.coeff α₂).natAbs * B₂ := Nat.mul_le_mul_right B₂ hc2
        _ = T₂.natAbs := hT2_abs.symm
        _ ≤ g * c := hT2_le
        _ ≤ C_prod * c := Nat.mul_le_mul_right c hg_le_C
  -- Radical bound: `radical (a * b * c) ≤ C_prod * ∏ j ∈ A, q j`.
  have hrad_le : radical (a * b * c) ≤ C_prod * ∏ j ∈ A, q j := by
    have hM_pos : 0 < C_prod * ∏ j ∈ A, q j :=
      Nat.mul_pos hC_pos (Finset.prod_pos fun j _ ↦ (hq j).pos)
    refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_pt hM_pos fun p hp hp_dvd ↦ ?_)
    have habc_dvd_T : a * b * c ∣ T₀.natAbs * T₁.natAbs * T₂.natAbs := by
      rw [habc_prod]
      exact mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hg0) (Nat.div_dvd_of_dvd hg1))
        (Nat.div_dvd_of_dvd hg2)
    have hp_T : p ∣ C_prod * (B₀ * B₁ * B₂) := by
      have h := dvd_trans hp_dvd habc_dvd_T
      rw [hT0_abs, hT1_abs, hT2_abs] at h
      have heq : (P.coeff α₀).natAbs * B₀ * ((P.coeff α₁).natAbs * B₁) *
          ((P.coeff α₂).natAbs * B₂) = C_prod * (B₀ * B₁ * B₂) := by
        rw [hC_eq]; ring
      rwa [heq] at h
    rcases hp.dvd_mul.mp hp_T with hpC | hpB
    · exact dvd_mul_of_dvd_left hpC _
    · have hp_in_B : ∀ α : Fin 3 →₀ ℕ, p ∣ ∏ j : Fin 3, (Q j) ^ (D j - α j) →
          ∃ j : Fin 3, p = q j ∧ α j < D j := by
        intro α hpα
        rw [Fin.prod_univ_three] at hpα
        have hstep : ∀ j : Fin 3, p ∣ (Q j) ^ (D j - α j) → p = q j ∧ α j < D j := by
          intro j hpj
          have hne0 : D j - α j ≠ 0 := by
            intro h0; rw [h0, pow_zero] at hpj; exact hp.not_dvd_one hpj
          have hpqj : p ∣ q j := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hpj)
          exact ⟨(Nat.prime_dvd_prime_iff_eq hp (hq j)).mp hpqj, by omega⟩
        rcases hp.dvd_mul.mp hpα with h01' | h2'
        · rcases hp.dvd_mul.mp h01' with h0' | h1'
          · exact ⟨0, hstep 0 h0'⟩
          · exact ⟨1, hstep 1 h1'⟩
        · exact ⟨2, hstep 2 h2'⟩
      have hex_j : ∃ j ∈ A, p = q j := by
        rcases hp.dvd_mul.mp hpB with hp01 | hp2
        · rcases hp.dvd_mul.mp hp01 with hp0 | hp1
          · obtain ⟨j, rfl, hlt⟩ := hp_in_B α₀ hp0
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hlt⟩, rfl⟩
          · obtain ⟨j, rfl, hlt⟩ := hp_in_B α₁ hp1
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr (Or.inl hlt)⟩, rfl⟩
        · obtain ⟨j, rfl, hlt⟩ := hp_in_B α₂ hp2
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr (Or.inr hlt)⟩, rfl⟩
      obtain ⟨j, hjA, rfl⟩ := hex_j
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hjA) _
  -- Product of active primes bounded by `(C_prod * c) ^ S`.
  have hc_pos : 0 < c := by omega
  have hCc_ge1 : (1 : ℝ) ≤ (C_prod : ℝ) * (c : ℝ) := by
    have : 1 ≤ C_prod * c := Nat.mul_pos hC_pos hc_pos
    exact_mod_cast this
  have hCc_pos : (0 : ℝ) < (C_prod : ℝ) * (c : ℝ) := by linarith
  have hprod_q_le : (∏ j ∈ A, (q j : ℝ)) ≤ ((C_prod : ℝ) * (c : ℝ)) ^ S := by
    have h1 : ∀ j ∈ A, (q j : ℝ) ≤ ((C_prod : ℝ) * (c : ℝ)) ^ ((1 : ℝ) / (L j : ℝ)) := by
      intro j hj
      have hle_r : (q j : ℝ) ^ (L j : ℝ) ≤ (C_prod : ℝ) * (c : ℝ) := by
        have hnat : q j ^ L j ≤ C_prod * c := hQ_le_Cc j hj
        have hcast : ((q j ^ L j : ℕ) : ℝ) ≤ ((C_prod * c : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast] at hcast
      have hpow := Real.rpow_le_rpow (by positivity) hle_r
        (show (0 : ℝ) ≤ 1 / (L j : ℝ) by have := hL_rpos j; positivity)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (hL_rpos j).ne', Real.rpow_one] at hpow
      exact hpow
    have h2 : (∏ j ∈ A, (q j : ℝ)) ≤ ∏ j ∈ A, ((C_prod : ℝ) * (c : ℝ)) ^ ((1 : ℝ) / (L j : ℝ)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ by positivity) h1
    rw [← Real.rpow_sum_of_pos hCc_pos] at h2
    have hsum_le : ∑ j ∈ A, (1 : ℝ) / (L j : ℝ) ≤ S := by
      have hsub : ∑ j ∈ A, (1 : ℝ) / (L j : ℝ) ≤ ∑ j : Fin 3, (1 : ℝ) / (L j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun j _ _ ↦ by have := hL_rpos j; positivity)
      simpa only [S, Fin.sum_univ_three] using hsub
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hCc_ge1 hsum_le)
  -- Apply `EffectiveABC` to `(a, b, c)` at `ε`.
  have hc_lt_abc : (c : ℝ) < K ε * (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    hABC_bound a b c ha_pos hb_pos habc hcop
  have hc_rpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have hrad_rle : (radical (a * b * c) : ℝ) ≤ (C_prod : ℝ) * ∏ j ∈ A, (q j : ℝ) := by
    have hcast : (radical (a * b * c) : ℝ) ≤ ((C_prod * ∏ j ∈ A, q j : ℕ) : ℝ) := by
      exact_mod_cast hrad_le
    simpa only [Nat.cast_mul, Nat.cast_prod] using hcast
  have hrad_pow_le : (radical (a * b * c) : ℝ) ^ (1 + ε) ≤
      (C_prod : ℝ) ^ ((1 + ε) * (1 + S)) * (c : ℝ) ^ ((1 + ε) * S) := by
    have h1 : (radical (a * b * c) : ℝ) ^ (1 + ε) ≤
        ((C_prod : ℝ) * ((C_prod : ℝ) * (c : ℝ)) ^ S) ^ (1 + ε) :=
      Real.rpow_le_rpow (by positivity)
        (hrad_rle.trans (mul_le_mul_of_nonneg_left hprod_q_le hC_rpos.le)) (by linarith)
    calc (radical (a * b * c) : ℝ) ^ (1 + ε)
        ≤ ((C_prod : ℝ) * ((C_prod : ℝ) * (c : ℝ)) ^ S) ^ (1 + ε) := h1
      _ = (C_prod : ℝ) ^ (1 + ε) * (((C_prod : ℝ) * (c : ℝ)) ^ S) ^ (1 + ε) :=
          Real.mul_rpow hC_rpos.le (by positivity)
      _ = (C_prod : ℝ) ^ (1 + ε) * ((C_prod : ℝ) * (c : ℝ)) ^ (S * (1 + ε)) := by
          rw [← Real.rpow_mul hCc_pos.le]
      _ = (C_prod : ℝ) ^ (1 + ε) * ((C_prod : ℝ) ^ (S * (1 + ε)) * (c : ℝ) ^ (S * (1 + ε))) := by
          rw [Real.mul_rpow hC_rpos.le hc_rpos.le]
      _ = ((C_prod : ℝ) ^ (1 + ε) * (C_prod : ℝ) ^ (S * (1 + ε))) * (c : ℝ) ^ ((1 + ε) * S) := by
          rw [mul_comm S (1 + ε)]; ring
      _ = (C_prod : ℝ) ^ ((1 + ε) * (1 + S)) * (c : ℝ) ^ ((1 + ε) * S) := by
          rw [← Real.rpow_add hC_rpos]
          congr 2; ring
  have hc_lt_B : (c : ℝ) < B_real * (c : ℝ) ^ ((1 + ε) * S) := by
    have hmul := mul_le_mul_of_nonneg_left hrad_pow_le hK_pos.le
    calc (c : ℝ) < K ε * (radical (a * b * c) : ℝ) ^ (1 + ε) := hc_lt_abc
      _ ≤ K ε * ((C_prod : ℝ) ^ ((1 + ε) * (1 + S)) * (c : ℝ) ^ ((1 + ε) * S)) := hmul
      _ = B_real * (c : ℝ) ^ ((1 + ε) * S) := by simp only [B_real]; ring
  have hc_delta_lt : (c : ℝ) ^ δ < B_real := by
    have hpos : (0 : ℝ) < (c : ℝ) ^ ((1 + ε) * S) := Real.rpow_pos_of_pos hc_rpos _
    have hmul : (c : ℝ) ^ δ * (c : ℝ) ^ ((1 + ε) * S) = (c : ℝ) := by
      rw [← Real.rpow_add hc_rpos]
      simp only [δ, sub_add_cancel, Real.rpow_one]
    nlinarith
  have hc_le_Bpow : (c : ℝ) ≤ B_real ^ (1 / δ) := by
    have h := Real.rpow_le_rpow (by positivity) hc_delta_lt.le (show (0 : ℝ) ≤ 1 / δ by positivity)
    rw [← Real.rpow_mul hc_rpos.le, mul_one_div_cancel hδ_pos.ne', Real.rpow_one] at h
    exact h
  have hi_mem_A : i_act ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i_act, ?_⟩
    by_contra hno
    push Not at hno
    have h0eq : α₀ i_act = D i_act :=
      le_antisymm (MvPolynomial.le_degreeOf_of_mem_support i_act hα0_mem) hno.1
    have h1eq : α₁ i_act = D i_act :=
      le_antisymm (MvPolynomial.le_degreeOf_of_mem_support i_act hα1_mem) hno.2.1
    have h2eq : α₂ i_act = D i_act :=
      le_antisymm (MvPolynomial.le_degreeOf_of_mem_support i_act hα2_mem) hno.2.2
    rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hα_a hβ_a
    rcases hα_a with rfl | rfl | rfl <;> rcases hβ_a with rfl | rfl | rfl <;> omega
  have hqi_le_Cc : q i_act ≤ C_prod * c := by
    have h1 : q i_act ≤ q i_act ^ L i_act :=
      Nat.le_self_pow (by have := hL i_act; omega) (q i_act)
    exact h1.trans (hQ_le_Cc i_act hi_mem_A)
  have hqi_rle : (q i_act : ℝ) ≤ (C_prod : ℝ) * B_real ^ (1 / δ) := by
    calc (q i_act : ℝ) ≤ ((C_prod * c : ℕ) : ℝ) := by exact_mod_cast hqi_le_Cc
      _ = (C_prod : ℝ) * (c : ℝ) := by push_cast; rfl
      _ ≤ (C_prod : ℝ) * B_real ^ (1 / δ) := mul_le_mul_of_nonneg_left hc_le_Bpow hC_rpos.le
  exact Nat.cast_le.mp (hqi_rle.trans (Nat.le_ceil _))

/-- **Complete `k = 3` Trinomial (`card ≤ 3`) `Poly = 0` Elimination under `EffectiveABC` ALONE**:
for any nonzero `P : MvPolynomial (Fin 3) ℤ` with `P.support.card ≤ 3` and exponents `L i ≥ 3`
satisfying `1/L₀ + 1/L₁ + 1/L₂ < 1`, there exists `M` such that every pairwise distinct prime
triple vanishing on `P(1/q₀^{L₀}, 1/q₁^{L₁}, 1/q₂^{L₂}) = 0` satisfies `∃ i : Fin 3, q i ≤ M`. -/
theorem mvPolynomial_fin3_le_three_terms_elim_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (P : MvPolynomial (Fin 3) ℤ) (hP : P ≠ 0) (hcard : P.support.card ≤ 3)
    (L : Fin 3 → ℕ) (hL3 : ∀ i, 3 ≤ L i)
    (hinv : L 1 * L 2 + L 0 * L 2 + L 0 * L 1 < L 0 * L 1 * L 2) :
    ∃ M : ℕ, ∀ q : Fin 3 → ℕ, (∀ i, (q i).Prime) → Function.Injective q →
      MvPolynomial.aeval (fun i : Fin 3 ↦ ((q i ^ L i : ℚ)⁻¹)) P = 0 →
      ∃ i : Fin 3, q i ≤ M := by
  have hL1 : ∀ i, 1 ≤ L i := fun i ↦ by have := hL3 i; omega
  by_cases hle2 : P.support.card ≤ 2
  · refine ⟨polyHeight P, fun q hq hinj heval ↦ ?_⟩
    obtain ⟨i, hi⟩ := binomial_poly_coord_bounded P hP hle2 q L hq hinj hL1 heval
    exact ⟨i, (Nat.le_self_pow (by have := hL3 i; omega) (q i)).trans hi⟩
  · have hcard3 : P.support.card = 3 := by omega
    obtain ⟨M, hM⟩ := mvPolynomial_fin3_trinomial_all_active_coords_bounded_of_effective_abc
      K hABC P hcard3 L hL1 hinv
    refine ⟨M, fun q hq hinj heval ↦ ?_⟩
    obtain ⟨α₀, α₁, α₂, h01, _, _, hsupp⟩ := Finset.card_eq_three.mp hcard3
    have hex : ∃ i : Fin 3, α₀ i ≠ α₁ i := by
      by_contra hall
      push Not at hall
      exact h01 (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex
    have hα0_mem : α₀ ∈ P.support := hsupp.symm ▸ Finset.mem_insert_self _ _
    have hα1_mem : α₁ ∈ P.support :=
      hsupp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    exact ⟨i, hM q hq hinj heval i ⟨α₀, hα0_mem, α₁, hα1_mem, hi⟩⟩

private theorem vec3_inj_pt {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective ![x, y, z] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact (hxy h).elim
    | exact (hxy h.symm).elim
    | exact (hxz h).elim
    | exact (hxz h.symm).elim
    | exact (hyz h).elim
    | exact (hyz h.symm).elim

/-- **Complete `k = 2` Trinomial (`card ≤ 3`) `Poly = 0` Elimination under `EffectiveABC` ALONE**:
for all `a, b ≥ 3` (`1/a + 1/b ≤ 2/3 < 1`) and any nonzero `P : MvPolynomial (Fin 2) ℤ` with
`P.support.card ≤ 3`, every distinct prime pair `(q₀, q₁)` vanishing on `P(1/q₀^a, 1/q₁^b) = 0`
satisfies `q₀ ≤ M ∨ q₁ ≤ M`. -/
theorem mvPolynomial_fin2_le_three_terms_elim_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (P : MvPolynomial (Fin 2) ℤ) (hP : P ≠ 0) (hcard : P.support.card ≤ 3)
    (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ∃ M : ℕ, ∀ q₀ q₁ : ℕ, q₀.Prime → q₁.Prime → q₀ ≠ q₁ →
      MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then ((q₀ ^ a : ℚ)⁻¹) else ((q₁ ^ b : ℚ)⁻¹)) P = 0 →
      q₀ ≤ M ∨ q₁ ≤ M := by
  set Q : MvPolynomial (Fin 3) ℤ := MvPolynomial.rename Fin.castSucc P
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hP
    exact MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 2)
      (by rw [map_zero]; exact h0)
  have hQ_card : Q.support.card ≤ 3 := by
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 2)]
    exact Finset.card_image_le.trans hcard
  set L : Fin 3 → ℕ := ![a, b, 4]
  have hL3 : ∀ i : Fin 3, 3 ≤ L i := by
    intro i; fin_cases i
    · exact ha
    · exact hb
    · exact (by decide : 3 ≤ 4)
  have hinv : L 1 * L 2 + L 0 * L 2 + L 0 * L 1 < L 0 * L 1 * L 2 := by
    change b * 4 + a * 4 + a * b < a * b * 4
    nlinarith
  obtain ⟨M, hM⟩ := mvPolynomial_fin3_le_three_terms_elim_of_effective_abc K hABC Q hQ_ne hQ_card L hL3 hinv
  refine ⟨M, fun q₀ q₁ hq₀ hq₁ hne heval ↦ ?_⟩
  obtain ⟨q₂, hq₂_ge, hq₂_prime⟩ := Nat.exists_infinite_primes (max (max q₀ q₁) M + 1)
  have hq₂_gt0 : q₀ < q₂ := by omega
  have hq₂_gt1 : q₁ < q₂ := by omega
  have hq₂_gtM : M < q₂ := by omega
  set q : Fin 3 → ℕ := ![q₀, q₁, q₂]
  have hq_prime : ∀ i : Fin 3, (q i).Prime := by
    intro i; fin_cases i
    · exact hq₀
    · exact hq₁
    · exact hq₂_prime
  have hq_inj : Function.Injective q := vec3_inj_pt hne hq₂_gt0.ne hq₂_gt1.ne
  have hQ_eval : MvPolynomial.aeval (fun i : Fin 3 ↦ ((q i ^ L i : ℚ)⁻¹)) Q = 0 := by
    rw [MvPolynomial.aeval_rename]
    have hfun : (fun i : Fin 3 ↦ ((q i ^ L i : ℚ)⁻¹)) ∘ Fin.castSucc =
        fun i : Fin 2 ↦ if i = 0 then ((q₀ ^ a : ℚ)⁻¹) else ((q₁ ^ b : ℚ)⁻¹) := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact heval
  obtain ⟨i, hi⟩ := hM q hq_prime hq_inj hQ_eval
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi
  · change q₂ ≤ M at hi; omega

/-- **Lock C `ω(d) = 3` Trinomial `Poly = 0` Elimination (`e₀ ≥ 2`, `e₁, e₂ ≥ 1`)**:
covers EVERY Lock C `ω(d) = 3` exponent triple `(2e₀ + 1, 2e₁ + 1, 2e₂ + 1)` with `e₀ ≥ 2`
(including `e₀ = 2 ⇒ (5, 3, 3)` and Structural Wall #2 `e₀ = 3 ⇒ (7, 3, 3)`). -/
theorem lock_c_omega_three_trinomial_poly_elim_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (P : MvPolynomial (Fin 3) ℤ) (hP : P ≠ 0) (hcard : P.support.card ≤ 3)
    (e₀ e₁ e₂ : ℕ) (he₀ : 2 ≤ e₀) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) :
    ∃ M : ℕ, ∀ q : Fin 3 → ℕ, (∀ i, (q i).Prime) → Function.Injective q →
      MvPolynomial.aeval
        (fun i : Fin 3 ↦ ((q i ^ (![2 * e₀ + 1, 2 * e₁ + 1, 2 * e₂ + 1] i) : ℚ)⁻¹)) P = 0 →
      ∃ i : Fin 3, q i ≤ M := by
  set L : Fin 3 → ℕ := ![2 * e₀ + 1, 2 * e₁ + 1, 2 * e₂ + 1]
  have hL3 : ∀ i : Fin 3, 3 ≤ L i := by
    intro i; fin_cases i
    · change 3 ≤ 2 * e₀ + 1; omega
    · change 3 ≤ 2 * e₁ + 1; omega
    · change 3 ≤ 2 * e₂ + 1; omega
  have hinv : L 1 * L 2 + L 0 * L 2 + L 0 * L 1 < L 0 * L 1 * L 2 := by
    change (2 * e₁ + 1) * (2 * e₂ + 1) + (2 * e₀ + 1) * (2 * e₂ + 1) +
        (2 * e₀ + 1) * (2 * e₁ + 1) < (2 * e₀ + 1) * (2 * e₁ + 1) * (2 * e₂ + 1)
    set x := 2 * e₀ + 1
    set y := 2 * e₁ + 1
    set z := 2 * e₂ + 1
    have hx : 5 ≤ x := by omega
    have hy : 3 ≤ y := by omega
    have hz : 3 ≤ z := by omega
    have h1 : 15 * (y * z) ≤ 3 * (x * y * z) := by
      calc 15 * (y * z) = 3 * 5 * (y * z) := by ring
        _ ≤ 3 * x * (y * z) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hx)
        _ = 3 * (x * y * z) := by ring
    have h2 : 15 * (x * z) ≤ 5 * (x * y * z) := by
      calc 15 * (x * z) = 5 * 3 * (x * z) := by ring
        _ ≤ 5 * y * (x * z) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hy)
        _ = 5 * (x * y * z) := by ring
    have h3 : 15 * (x * y) ≤ 5 * (x * y * z) := by
      calc 15 * (x * y) = 5 * 3 * (x * y) := by ring
        _ ≤ 5 * z * (x * y) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hz)
        _ = 5 * (x * y * z) := by ring
    have hpos : 0 < x * y * z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  exact mvPolynomial_fin3_le_three_terms_elim_of_effective_abc K hABC P hP hcard L hL3 hinv

/-- Sharpness witness trinomial at the `(3, 3, 3)` boundary (`1/3 + 1/3 + 1/3 = 1`):
`X₁ X₂ + X₀ X₁ - 9 X₀ X₂`, corresponding to `u³ + w³ = 9 v³` (`2³ + 1³ = 9 · 1³`). -/
@[expose] noncomputable def sharpnessTrinomialThreeThreeThree : MvPolynomial (Fin 3) ℤ :=
  X 1 * X 2 + X 0 * X 1 - 9 * X 0 * X 2

theorem sharpnessTrinomialThreeThreeThree_witness :
    sharpnessTrinomialThreeThreeThree ≠ 0 ∧
      sharpnessTrinomialThreeThreeThree.support.card = 3 ∧
      3 * 3 + 3 * 3 + 3 * 3 = 3 * 3 * 3 ∧
      MvPolynomial.aeval
        (fun i : Fin 3 ↦ if i = 0 then ((2 ^ 3 : ℚ)⁻¹) else ((1 ^ 3 : ℚ)⁻¹))
        sharpnessTrinomialThreeThreeThree = 0 := by
  set α₀ : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  set α₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  set α₂ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  have h01 : α₀ ≠ α₁ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
    simp only [α₀, α₁, add_apply, Finsupp.single_apply] at h0
    norm_num at h0
  have h02 : α₀ ≠ α₂ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
    simp only [α₀, α₂, add_apply, Finsupp.single_apply] at h0
    norm_num at h0
  have h12 : α₁ ≠ α₂ := fun h ↦ by
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    simp only [α₁, α₂, add_apply, Finsupp.single_apply] at h1
    norm_num at h1
  have hform : sharpnessTrinomialThreeThreeThree =
      monomial α₀ 1 + monomial α₁ 1 + monomial α₂ (-9) := by
    simp only [sharpnessTrinomialThreeThreeThree, α₀, α₁, α₂, X, monomial_mul_monomial,
      one_mul, sub_eq_add_neg]
    have h9 : -((9 : MvPolynomial (Fin 3) ℤ) * monomial (Finsupp.single 0 1) 1 *
        monomial (Finsupp.single 2 1) 1) =
        monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (-9) := by
      have hc : (9 : MvPolynomial (Fin 3) ℤ) = C 9 := by simp only [map_ofNat]
      rw [hc, C_mul_monomial, mul_one, monomial_mul_monomial, mul_one, ← map_neg]
    rw [h9]
  have hsupp : sharpnessTrinomialThreeThreeThree.support = {α₀, α₁, α₂} := by
    ext β
    rw [MvPolynomial.mem_support_iff, hform, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      add_apply, add_apply, coeff_monomial, coeff_monomial, coeff_monomial]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hβ0 : β = α₀
    · subst hβ0
      simp only [h01, h02, ↓reduceIte, true_or, iff_true]
      norm_num
    · by_cases hβ1 : β = α₁
      · subst hβ1
        simp only [h01.symm, h12, ↓reduceIte, true_or, or_true, iff_true]
        norm_num
      · by_cases hβ2 : β = α₂
        · subst hβ2
          simp only [h02.symm, h12.symm, ↓reduceIte, or_true, iff_true]
          norm_num
        · simp only [hβ0, hβ1, hβ2, ↓reduceIte, or_self, iff_false]
          norm_num
  have hcard3 : sharpnessTrinomialThreeThreeThree.support.card = 3 := by
    rw [hsupp]
    exact Finset.card_eq_three.mpr ⟨α₀, α₁, α₂, h01, h02, h12, rfl⟩
  have hne : sharpnessTrinomialThreeThreeThree ≠ 0 := by
    intro h0; rw [h0, support_zero, Finset.card_empty] at hcard3; omega
  have heval : MvPolynomial.aeval
      (fun i : Fin 3 ↦ if i = 0 then ((2 ^ 3 : ℚ)⁻¹) else ((1 ^ 3 : ℚ)⁻¹))
      sharpnessTrinomialThreeThreeThree = 0 := by
    simp only [sharpnessTrinomialThreeThreeThree, map_sub, map_add, map_mul, map_ofNat, aeval_X]
    norm_num
  exact ⟨hne, hcard3, by norm_num, heval⟩

/-! ### Block 3 — Unconditional Obstructions to Black-Box `k = 2, 3` `Poly = 0` Elimination -/

/-- Exact degree-6 polynomial in `ℤ[X₀, X₁]` vanishing identically at `(u⁻³, (u + d)⁻³)`:
`((u+d)³ - u³ - d³)³ = (3 d u (u+d))³ = 27 d³ u³ (u+d)³`. -/
@[expose] noncomputable def gapPolyTwoVar (d : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (X 0 - X 1 - C ((d : ℤ) ^ 3) * X 0 * X 1) ^ 3 - C (27 * (d : ℤ) ^ 3) * X 0 ^ 2 * X 1 ^ 2

theorem gapPolyTwoVar_ne_zero (d : ℕ) : gapPolyTwoVar d ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 0)) h0
  simp only [gapPolyTwoVar, map_sub, map_pow, map_mul, map_zero, eval_X, eval_C, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false] at hev
  norm_num at hev

theorem gapPolyTwoVar_vanishes_on_cube_gap (d u : ℕ) (hu : 0 < u) :
    MvPolynomial.aeval
      (fun i : Fin 2 ↦ if i = 0 then ((u ^ 3 : ℚ)⁻¹) else ((((u + d : ℕ) : ℚ) ^ 3)⁻¹))
      (gapPolyTwoVar d) = 0 := by
  have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have hud0 : ((u : ℚ) + (d : ℚ)) ≠ 0 := by positivity
  simp only [gapPolyTwoVar, map_sub, map_pow, map_mul, aeval_X, aeval_C]
  simp only [eq_intCast, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  push_cast
  field_simp
  ring

/-- Product polynomial `∏_{d = 1}^H gapPolyTwoVar d` vanishing on every bounded prime gap
`(p, p + d)` with `1 ≤ d ≤ H`. -/
@[expose] noncomputable def zhangPoly (H : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∏ d ∈ Finset.Icc 1 H, gapPolyTwoVar d

theorem zhangPoly_ne_zero (H : ℕ) : zhangPoly H ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 0)) h0
  rw [zhangPoly, map_prod, map_zero] at hev
  have h1 : ∀ d ∈ Finset.Icc 1 H,
      MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 0) (gapPolyTwoVar d) = 1 := by
    intro d _
    simp only [gapPolyTwoVar, map_sub, map_pow, map_mul, eval_X, eval_C, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]
    ring
  rw [Finset.prod_eq_one h1] at hev
  norm_num at hev

/-- **Zhang–Maynard–Tao Obstruction**: bounded prime gaps refute black-box `k = 2`
`Poly(1/q₀³, 1/q₁³) = 0` finiteness (even with the weak conclusion `q₀ ≤ M ∨ q₁ ≤ M`). -/
theorem blackbox_two_var_poly_elim_refuted_by_bounded_prime_gaps
    (hGap : ∃ H : ℕ, Set.Infinite {p : ℕ | p.Prime ∧ ∃ d ∈ Finset.Icc 1 H, (p + d).Prime}) :
    ¬ (∀ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 →
      ∃ M : ℕ, ∀ q₀ q₁ : ℕ, q₀.Prime → q₁.Prime → q₀ ≠ q₁ →
        MvPolynomial.aeval
          (fun i : Fin 2 ↦ if i = 0 then ((q₀ ^ 3 : ℚ)⁻¹) else ((q₁ ^ 3 : ℚ)⁻¹)) P = 0 →
        q₀ ≤ M ∨ q₁ ≤ M) := by
  intro hBB
  obtain ⟨H, hInf⟩ := hGap
  obtain ⟨M, hM⟩ := hBB (zhangPoly H) (zhangPoly_ne_zero H)
  have hsub : {p : ℕ | p.Prime ∧ ∃ d ∈ Finset.Icc 1 H, (p + d).Prime} ⊆ Set.Iic M := by
    intro p ⟨hp, d, hd_mem, hpd⟩
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd_mem).1
    have hvan : MvPolynomial.aeval
        (fun i : Fin 2 ↦ if i = 0 then ((p ^ 3 : ℚ)⁻¹) else ((((p + d : ℕ) : ℚ) ^ 3)⁻¹))
        (zhangPoly H) = 0 := by
      rw [zhangPoly, map_prod]
      exact Finset.prod_eq_zero hd_mem (gapPolyTwoVar_vanishes_on_cube_gap d p hp.pos)
    have hle := hM p (p + d) hp hpd (by omega) hvan
    change p ≤ M
    omega
  exact hInf ((Set.finite_Iic M).subset hsub)

/-- Unconditional twin-prime corollary: black-box `k = 2` `Poly(1/q₀³, 1/q₁³) = 0` finiteness
implies that twin primes are finite. -/
theorem blackbox_two_var_poly_elim_imp_finite_twin_primes
    (hBB : ∀ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 →
      ∃ M : ℕ, ∀ q₀ q₁ : ℕ, q₀.Prime → q₁.Prime → q₀ ≠ q₁ →
        MvPolynomial.aeval
          (fun i : Fin 2 ↦ if i = 0 then ((q₀ ^ 3 : ℚ)⁻¹) else ((q₁ ^ 3 : ℚ)⁻¹)) P = 0 →
        q₀ ≤ M ∨ q₁ ≤ M) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Finite := by
  obtain ⟨M, hM⟩ := hBB (gapPolyTwoVar 2) (gapPolyTwoVar_ne_zero 2)
  refine (Set.finite_Iic M).subset fun p ⟨hp, hp2⟩ ↦ ?_
  have hvan := gapPolyTwoVar_vanishes_on_cube_gap 2 p hp.pos
  have hle := hM p (p + 2) hp hp2 (by omega) hvan
  change p ≤ M
  omega

/-- Exact degree-6 polynomial in `ℤ[X₀, X₁, X₂]` vanishing identically at `(q₀⁻³, q₁⁻³, q₂⁻³)`
for every 3-term arithmetic progression `q₀ + q₂ = 2 * q₁`:
`(q₀³ + q₂³ - 8 q₁³)³ = (-6 q₀ q₁ q₂)³ = -216 q₀³ q₁³ q₂³`. -/
@[expose] noncomputable def threeAPPolyThreeVar : MvPolynomial (Fin 3) ℤ :=
  (X 1 * X 2 + X 0 * X 1 - 8 * X 0 * X 2) ^ 3 + 216 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2

theorem threeAPPolyThreeVar_ne_zero : threeAPPolyThreeVar ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 3 ↦ if i = 0 then (0 : ℤ) else 1)) h0
  simp only [threeAPPolyThreeVar, map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero,
    eval_X, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    ite_false] at hev
  norm_num at hev

theorem threeAPPolyThreeVar_vanishes_on_cube_3AP
    (q₀ q₁ q₂ : ℕ) (h0 : 0 < q₀) (h1 : 0 < q₁) (h2 : 0 < q₂) (hap : q₀ + q₂ = 2 * q₁) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ ((![q₀, q₁, q₂] i ^ 3 : ℚ)⁻¹)) threeAPPolyThreeVar = 0 := by
  have hq0 : (q₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  have hq1 : (q₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  have hq2 : (q₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h2.ne'
  have hap_q : (q₀ : ℚ) + (q₂ : ℚ) = 2 * (q₁ : ℚ) := by exact_mod_cast hap
  have hq2_eq : (q₂ : ℚ) = 2 * (q₁ : ℚ) - (q₀ : ℚ) := by linarith
  simp only [threeAPPolyThreeVar, map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  rw [hq2_eq]
  ring

/-- **van der Corput (1939) Obstruction**: arbitrarily large 3-term arithmetic progressions of
primes refute black-box `k = 3` `Poly(1/q₀³, 1/q₁³, 1/q₂³) = 0` finiteness. -/
theorem blackbox_three_var_poly_elim_refuted_by_van_der_corput
    (hvdC : ∀ M : ℕ, ∃ q₀ q₁ q₂ : ℕ, M < q₀ ∧ q₀ < q₁ ∧ q₁ < q₂ ∧
      q₀.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ q₀ + q₂ = 2 * q₁) :
    ¬ (∀ P : MvPolynomial (Fin 3) ℤ, P ≠ 0 →
      ∃ M : ℕ, ∀ q : Fin 3 → ℕ, (∀ i, (q i).Prime) → Function.Injective q →
        MvPolynomial.aeval (fun i : Fin 3 ↦ ((q i ^ 3 : ℚ)⁻¹)) P = 0 →
        ∃ i : Fin 3, q i ≤ M) := by
  intro hBB
  obtain ⟨M, hM⟩ := hBB threeAPPolyThreeVar threeAPPolyThreeVar_ne_zero
  obtain ⟨q₀, q₁, q₂, hMlt, h01, h12, hp0, hp1, hp2, hap⟩ := hvdC M
  set q : Fin 3 → ℕ := ![q₀, q₁, q₂]
  have hq_prime : ∀ i : Fin 3, (q i).Prime := by
    intro i; fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  have hq_inj : Function.Injective q := vec3_inj_pt h01.ne (lt_trans h01 h12).ne h12.ne
  have hvan : MvPolynomial.aeval (fun i : Fin 3 ↦ ((q i ^ 3 : ℚ)⁻¹)) threeAPPolyThreeVar = 0 :=
    threeAPPolyThreeVar_vanishes_on_cube_3AP q₀ q₁ q₂ hp0.pos hp1.pos hp2.pos hap
  obtain ⟨i, hi⟩ := hM q hq_prime hq_inj hvan
  fin_cases i
  · change q₀ ≤ M at hi; omega
  · change q₁ ≤ M at hi; omega
  · change q₂ ≤ M at hi; omega

private theorem cube_geom_identity_pt (n : ℕ) (hn : 1 ≤ n) :
    1 + (n - 1) * (n ^ 2 + n + 1) = n ^ 3 := by
  zify [hn]; ring

private theorem ce5_poly_bound_pt (q₀ : ℕ) (hq : 2 ≤ q₀) :
    let q₁ := q₀ ^ 2 + q₀ + 1
    q₀ * (q₀ + 1) * q₁ * (q₁ ^ 2 + q₁ + 1) ≤ 32 * q₀ ^ 8 := by
  dsimp only
  have h1 : q₀ + 1 ≤ 2 * q₀ := by omega
  have h2 : q₀ ^ 2 + q₀ + 1 ≤ 2 * q₀ ^ 2 := by nlinarith
  set q₁ : ℕ := q₀ ^ 2 + q₀ + 1
  have hq1_ge2 : 2 ≤ q₁ := by dsimp only [q₁]; nlinarith
  have h3 : q₁ ^ 2 + q₁ + 1 ≤ 2 * q₁ ^ 2 := by nlinarith
  have h4 : q₁ ^ 2 + q₁ + 1 ≤ 8 * q₀ ^ 4 := by
    calc q₁ ^ 2 + q₁ + 1 ≤ 2 * q₁ ^ 2 := h3
      _ ≤ 2 * (2 * q₀ ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 2)
      _ = 8 * q₀ ^ 4 := by ring
  calc q₀ * (q₀ + 1) * q₁ * (q₁ ^ 2 + q₁ + 1)
      ≤ q₀ * (2 * q₀) * (2 * q₀ ^ 2) * (8 * q₀ ^ 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left q₀ h1) h2) h4
    _ = 32 * q₀ ^ 8 := by ring

/-- **CE-5 Smooth-Shifted Cyclotomic Chain Defeats Poly-Free `k = 2` `JointRadicalBound` at
`η = 1 / 18`**: for any `C > 0` and smoothness bound `R`, every sufficiently large `q₀` with
`radical (q₀ - 1) ≤ R` and `q₁ = q₀² + q₀ + 1` yields two primitive triples `(1, (q_i-1)(q_i²+q_i+1), q_i³)`
with `(c₀ c₁)^{1 - 1/18} > q₀^{17/2} > 32 C R q₀^8 ≥ C · rad(∏ a_i b_i c_i)`. -/
theorem ce5_smooth_shifted_cyclotomic_chain_defeats_poly_free_jrb
    (C : ℝ) (hC : 0 < C) (R : ℕ) :
    ∃ Q₀ : ℕ, ∀ q₀ : ℕ, Q₀ ≤ q₀ → radical (q₀ - 1) ≤ R →
      let q₁ := q₀ ^ 2 + q₀ + 1
      let a : Fin 2 → ℕ := fun _ ↦ 1
      let b : Fin 2 → ℕ := ![(q₀ - 1) * q₁, (q₁ - 1) * (q₁ ^ 2 + q₁ + 1)]
      let c : Fin 2 → ℕ := ![q₀ ^ 3, q₁ ^ 3]
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ (∀ i, a i + b i = c i) ∧
        (∀ i, Nat.Coprime (a i) (b i)) ∧
        C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) <
          (∏ i : Fin 2, (c i : ℝ)) ^ (1 - (1 / 18 : ℝ)) := by
  refine ⟨Nat.ceil ((32 * C * (R : ℝ)) ^ 2) + 2, ?_⟩
  intro q₀ hq₀_ge hrad_le
  dsimp only
  set q₁ : ℕ := q₀ ^ 2 + q₀ + 1
  set a : Fin 2 → ℕ := fun _ ↦ 1
  set b : Fin 2 → ℕ := ![(q₀ - 1) * q₁, (q₁ - 1) * (q₁ ^ 2 + q₁ + 1)]
  set c : Fin 2 → ℕ := ![q₀ ^ 3, q₁ ^ 3]
  have hq₀_ge2 : 2 ≤ q₀ := by omega
  have hq₁_gt : q₀ ^ 2 < q₁ := by omega
  have hq₁_ge2 : 2 ≤ q₁ := by nlinarith
  have hq₁_sub : q₁ - 1 = q₀ * (q₀ + 1) := by
    have : q₀ ^ 2 + q₀ + 1 - 1 = q₀ ^ 2 + q₀ := Nat.add_sub_cancel _ 1
    rw [show q₁ - 1 = q₀ ^ 2 + q₀ + 1 - 1 from rfl, this]; ring
  have ha : ∀ i, 0 < a i := fun _ ↦ Nat.one_pos
  have hb : ∀ i, 0 < b i := by
    intro i; fin_cases i
    · exact Nat.mul_pos (by omega) (by omega)
    · exact Nat.mul_pos (by omega) (by nlinarith)
  have hab : ∀ i, a i + b i = c i := by
    intro i; fin_cases i
    · exact cube_geom_identity_pt q₀ (by omega)
    · exact cube_geom_identity_pt q₁ (by omega)
  have hcop : ∀ i, Nat.Coprime (a i) (b i) := fun _ ↦ Nat.coprime_one_left _
  -- Radical upper bound: every prime factor divides `rad(q₀ - 1) * q₀ * (q₀ + 1) * q₁ * (q₁² + q₁ + 1)`.
  set Mrad : ℕ := radical (q₀ - 1) * (q₀ * (q₀ + 1) * q₁ * (q₁ ^ 2 + q₁ + 1))
  have hrad_q0_pos : 0 < radical (q₀ - 1) :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hMrad_pos : 0 < Mrad :=
    Nat.mul_pos hrad_q0_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by nlinarith))
  have hrad_dvd : radical (∏ i : Fin 2, a i * b i * c i) ∣ Mrad := by
    refine radical_dvd_of_prime_dvd_pt hMrad_pos fun p hp hpdvd ↦ ?_
    rw [Fin.prod_univ_two] at hpdvd
    simp only [a, b, c, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hpdvd
    rcases hp.dvd_mul.mp hpdvd with h0 | h1
    · rcases hp.dvd_mul.mp h0 with hb0 | hc0
      · rcases hp.dvd_mul.mp hb0 with hqm | hq1p
        · have hp_rad : p ∣ radical (q₀ - 1) :=
            Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hqm, by omega⟩)
          exact dvd_mul_of_dvd_left hp_rad _
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1p _) _) _
      · have hpq0 : p ∣ q₀ := hp.dvd_of_dvd_pow hc0
        exact dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpq0 _) _) _) _
    · rcases hp.dvd_mul.mp h1 with hb1 | hc1
      · rcases hp.dvd_mul.mp hb1 with hq1m | hphi
        · rw [hq₁_sub] at hq1m
          rcases hp.dvd_mul.mp hq1m with hpq0 | hpq0p1
          · exact dvd_mul_of_dvd_right
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpq0 _) _) _) _
          · exact dvd_mul_of_dvd_right
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpq0p1 _) _) _) _
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hphi _) _
      · have hpq1 : p ∣ q₁ := hp.dvd_of_dvd_pow hc1
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpq1 _) _) _
  have hrad_nat_le : radical (∏ i : Fin 2, a i * b i * c i) ≤ 32 * R * q₀ ^ 8 := by
    calc radical (∏ i : Fin 2, a i * b i * c i)
        ≤ Mrad := Nat.le_of_dvd hMrad_pos hrad_dvd
      _ ≤ R * (32 * q₀ ^ 8) := Nat.mul_le_mul hrad_le (ce5_poly_bound_pt q₀ hq₀_ge2)
      _ = 32 * R * q₀ ^ 8 := by ring
  have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hsq_lt : (32 * C * (R : ℝ)) ^ 2 < (q₀ : ℝ) := by
    have h1 : (Nat.ceil ((32 * C * (R : ℝ)) ^ 2) : ℝ) + 2 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_ge
    linarith [Nat.le_ceil ((32 * C * (R : ℝ)) ^ 2)]
  have hcoef_lt : 32 * C * (R : ℝ) < (q₀ : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.lt_sqrt_of_sq_lt hsq_lt
  have hprod_c_gt : (q₀ : ℝ) ^ (9 : ℝ) < ∏ i : Fin 2, (c i : ℝ) := by
    rw [Fin.prod_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnat_lt : q₀ ^ 9 < q₀ ^ 3 * q₁ ^ 3 := by
      have hpow : (q₀ ^ 2) ^ 3 < q₁ ^ 3 := Nat.pow_lt_pow_left hq₁_gt (by decide)
      calc q₀ ^ 9 = q₀ ^ 3 * (q₀ ^ 2) ^ 3 := by ring
        _ < q₀ ^ 3 * q₁ ^ 3 := Nat.mul_lt_mul_of_pos_left hpow (pow_pos (by omega) 3)
    have hcast : ((q₀ ^ 9 : ℕ) : ℝ) < ((q₀ ^ 3 * q₁ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat_lt
    rw [Nat.cast_pow, Nat.cast_mul] at hcast
    rwa [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hineq : C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) <
      (∏ i : Fin 2, (c i : ℝ)) ^ (1 - (1 / 18 : ℝ)) := by
    have hrad_rle : (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) ≤ 32 * (R : ℝ) * (q₀ : ℝ) ^ 8 := by
      have hcast : (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) ≤ ((32 * R * q₀ ^ 8 : ℕ) : ℝ) := by
        exact_mod_cast hrad_nat_le
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    calc C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ)
        ≤ C * (32 * (R : ℝ) * (q₀ : ℝ) ^ 8) := mul_le_mul_of_nonneg_left hrad_rle hC.le
      _ = (32 * C * (R : ℝ)) * (q₀ : ℝ) ^ 8 := by ring
      _ < (q₀ : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ 8 :=
          mul_lt_mul_of_pos_right hcoef_lt (pow_pos hq0_rpos 8)
      _ = (q₀ : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (8 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ = (q₀ : ℝ) ^ ((1 / 2 : ℝ) + 8) := by rw [← Real.rpow_add hq0_rpos]
      _ = ((q₀ : ℝ) ^ (9 : ℝ)) ^ (1 - (1 / 18 : ℝ)) := by
          rw [← Real.rpow_mul hq0_rpos.le]; congr 1; norm_num
      _ < (∏ i : Fin 2, (c i : ℝ)) ^ (1 - (1 / 18 : ℝ)) :=
          Real.rpow_lt_rpow (by positivity) hprod_c_gt (by norm_num)
  exact ⟨ha, hb, hab, hcop, hineq⟩

/-- **Unconditional Refutation of Poly-Free `k = 2` `JointRadicalBound` at `η = 1 / 18`**:
instantiating CE-5 at `q₀ = 2 ^ m + 1` (`radical (q₀ - 1) = radical (2 ^ m) = 2`) proves that
the polynomial exceptional locus `P ≠ 0` in `JointRadicalBoundStmt` is unconditionally necessary. -/
theorem not_poly_free_jrb_dim2_at_one_eighteenth :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : Fin 2 → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        (∏ i : Fin 2, (c i : ℝ)) ^ (1 - (1 / 18 : ℝ)) ≤
          C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) := by
  rintro ⟨C, hC, hJRB⟩
  obtain ⟨Q₀, hCE5⟩ := ce5_smooth_shifted_cyclotomic_chain_defeats_poly_free_jrb C hC 2
  set m : ℕ := Q₀ + 1
  set q₀ : ℕ := 2 ^ m + 1
  have hq₀_ge : Q₀ ≤ q₀ := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  have hrad_eq : radical (q₀ - 1) = 2 := by
    rw [show q₀ - 1 = 2 ^ m from Nat.add_sub_cancel _ 1]
    exact radical_prime_pow_pt Nat.prime_two (by omega)
  obtain ⟨ha, hb, hab, hcop, hlt⟩ := hCE5 q₀ hq₀_ge hrad_eq.le
  exact not_lt_of_ge (hJRB _ _ _ ha hb hab hcop) hlt

/-! ### Block 4 — Concrete Prime Witnesses & Descartes Anti-Spoof Filter -/

/-- Concrete verified witnesses across all obstructions (`3-AP` `(3, 5, 7)` on `threeAPPolyThreeVar`,
twin primes `(3, 5)` on `gapPolyTwoVar 2`, smooth-shifted CE-5 prime pairs `(5, 31)` and `(17, 307)`
with `rad(q₀ - 1) = 2`), paired with Descartes's spoof factorization anti-spoof check. -/
theorem concrete_witnesses_and_descartes_anti_spoof_filter :
    (Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ 3 + 7 = 2 * 5 ∧
      MvPolynomial.aeval (fun i : Fin 3 ↦ ((![(3 : ℕ), 5, 7] i ^ 3 : ℚ)⁻¹)) threeAPPolyThreeVar = 0) ∧
    (MvPolynomial.aeval
      (fun i : Fin 2 ↦ if i = 0 then ((3 ^ 3 : ℚ)⁻¹) else ((5 ^ 3 : ℚ)⁻¹))
      (gapPolyTwoVar 2) = 0) ∧
    (Nat.Prime 5 ∧ Nat.Prime 31 ∧ 31 = 5 ^ 2 + 5 + 1 ∧ radical 4 = 2) ∧
    (Nat.Prime 17 ∧ Nat.Prime 307 ∧ 307 = 17 ^ 2 + 17 + 1 ∧ radical 16 = 2) ∧
    (IsSpoofPerfect descartesSpoof ∧ 22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩, ?_,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨descartesSpoof_isSpoofPerfect, by norm_num, by norm_num⟩⟩
  · exact threeAPPolyThreeVar_vanishes_on_cube_3AP 3 5 7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · have h := gapPolyTwoVar_vanishes_on_cube_gap 2 3 (by norm_num)
    convert h using 2
  · exact radical_prime_pow_pt Nat.prime_two (m := 2) (by norm_num)
  · exact radical_prime_pow_pt Nat.prime_two (m := 4) (by norm_num)

end Strategy.Proofs
