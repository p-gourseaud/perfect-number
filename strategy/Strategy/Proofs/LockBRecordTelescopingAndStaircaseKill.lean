module

public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LockBGeneralDrisJointRadical
public import Strategy.Proofs.LockBProductMiracleAndVoletA
public import Strategy.Proofs.LockBTelescopingAndCofactorGraph
public import Strategy.Proofs.RadicalAndSpoof

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.LockCEoThreeFourTight

/-!
# Lock B Record-Telescoping, 0-`Poly` No-Length-`L`-Walk Annihilation & Fixed-`k = 2, 3` `JRB` Closure

Pure Mathlib `v4.37.0` formalization (`0 sorry`, `0 axiom`, `0 native_decide`, `0 instance`
[`IMP-06`], strictly anti-`IMP-12`) covering five blocks:
1. **Block 1** (100% unconditional pure `ℕ`): coprime `(p² - 1) Q < p^{α + 1}`, flat `v_q = 1`
   full-`S₁` kill via two-branch direct `single_branch_telescoping_factorial_bound`, and
   out-closed / sinkless closure (`72 p^{V + V_W + 2} < 625 p^{2α}`);
2. **Block 2** (`EffectiveABC` alone, 0 `Poly`, 0 `JRB`): single-prime `Φ₃` *abc* lower bound,
   pure-`ℕ` single-branch record telescoping (`phi3RecordSet`), master record-telescoping *abc*
   inequality, and small-`p` sublinear cardinality bound;
3. **Block 3** (`EffectiveABC` alone, 0 `Poly`, 0 `JRB`): complete 0-`Poly` annihilation of
   no-length-2-path (`α ≥ 401`) and general no-length-`L`-walk (`L ≥ 2`) Lock B cofactor graphs;
4. **Block 4** (fixed `k = 2, 3` `JointRadicalBoundStmt`): `k = 2` 2-cycle zero-`q` bound,
   small-valuation closure of all directed cycles of any length `ℓ ≥ 2` and of all 2-cycles,
   unconditional functional-graph covers, and complete closure of bounded-valuation (`v_q ≤ M₀`)
   and bounded-in-degree (`inDeg ≤ D₀`, including *Doubling Staircases*) Lock B OPNs (with
   specializations to `ResLockBNot3` and `ResLockBAlphaGe17`);
5. **Block 5** (100% pure `ℕ`): anti-spoof filter (`descartesSpoof`, `7, 11, 13 ∣ (22021 + 1)/2`,
   `p = 1801`, `(18, 7, 3)`, `(22, 13, 2)`) and pure-`ℕ` certificates.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Transparent Definitions (`@[expose]`) & Private Helpers (`_lbrtsk`) -/

/-- Strict left-to-right valuation records on a subset `B` for `q ↦ v_p(q² + q + 1)`. -/
@[expose] def phi3RecordSet (p : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.filter (fun q ↦ ∀ q' ∈ B, q' < q →
    (q' ^ 2 + q' + 1).factorization p < (q ^ 2 + q + 1).factorization p)

/-- In-neighbors of a subset `A ⊆ eulerPreimagesSqfreeS P` in the Lock B cofactor graph. -/
@[expose] def lockBInNeighbors {n : ℕ} (P : OddPerfectParams n) (A : Finset ℕ) : Finset ℕ :=
  (eulerPreimagesSqfreeS P).filter (fun r ↦ ∃ w ∈ A, r ∣ lockBCofactor P w)

/-- Out-sinks `S_out` of the Lock B cofactor graph on `eulerPreimagesSqfreeS P`. -/
@[expose] def lockBCofactorSOut {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  (eulerPreimagesSqfreeS P).filter
    (fun q ↦ ¬ (q ∣ ∏ w ∈ eulerPreimagesSqfreeS P, lockBCofactor P w))

/-- Vertices of `eulerPreimagesSqfreeS P` lying on at least one directed 2-cycle. -/
@[expose] def lockBCofactorSCyc2 {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  (eulerPreimagesSqfreeS P).filter
    (fun q ↦ ∃ r ∈ eulerPreimagesSqfreeS P,
      r ≠ q ∧ q ∣ lockBCofactor P r ∧ r ∣ lockBCofactor P q)

/-- Vertices of `eulerPreimagesSqfreeS P` with in-degree `≥ 2` in the cofactor graph. -/
@[expose] def lockBCofactorSHigh {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  (eulerPreimagesSqfreeS P).filter
    (fun j ↦ 2 ≤ ((eulerPreimagesSqfreeS P).filter (fun r ↦ r ∣ lockBCofactor P j)).card)

/-- Bad vertices `S_bad := S_out ∪ S_high` for the 5-way functional-graph cover. -/
@[expose] def lockBCofactorSBad {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  lockBCofactorSOut P ∪ lockBCofactorSHigh P

private theorem p_ge_five_lbrtsk {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have := P.hp_prime.two_le; have := P.hp4; omega

private theorem sigma_sq_eq_phi3_lbrtsk {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem odd_prime_of_mem_m_lbrtsk {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hqm : q ∈ P.m.primeFactors) : q.Prime ∧ Odd q ∧ 3 ≤ q := by
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqn : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide : 2 ≠ 0)) _
  have hqodd : Odd q := hqp.odd_of_ne_two fun h2 ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hqn))
  have hq3 : 3 ≤ q := by obtain ⟨t, ht⟩ := hqodd; have := hqp.two_le; omega
  exact ⟨hqp, hqodd, hq3⟩

private theorem prod_primes_dvd_of_dvd_lbrtsk {M : ℕ} (T : Finset ℕ)
    (hpr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ∣ M) : (∏ q ∈ T, q) ∣ M := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes (hpr a (Finset.mem_insert_self a s))
        (hpr q (Finset.mem_insert_of_mem hq))).mpr fun h ↦ ha (h ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)))

private theorem sq_half_add_factorial_le_mul_factorial_lbrtsk (x y : ℕ) :
    ((x + y) / 2).factorial ^ 2 ≤ x.factorial * y.factorial := by
  suffices h : ∀ d x y : ℕ, x ≤ y → y - x = d →
      ((x + y) / 2).factorial ^ 2 ≤ x.factorial * y.factorial by
    rcases le_total x y with hxy | hyx
    · exact h (y - x) x y hxy rfl
    · rw [add_comm x y, mul_comm x.factorial y.factorial]; exact h (x - y) y x hyx rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x y hxy hd
    match d with
    | 0 =>
      have : x = y := by omega
      subst this; rw [show (x + x) / 2 = x by omega, sq]
    | 1 =>
      have : y = x + 1 := by omega
      subst this; rw [show (x + (x + 1)) / 2 = x by omega, sq]
      exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
    | t + 2 =>
      have hih := ih t (by omega) (x + 1) (y - 1) (by omega) (by omega)
      rw [show (x + 1) + (y - 1) = x + y by omega] at hih
      refine le_trans hih ?_
      have hy_eq : y = (y - 1) + 1 := by omega
      calc (x + 1).factorial * (y - 1).factorial
          = (x + 1) * (x.factorial * (y - 1).factorial) := by rw [Nat.factorial_succ]; ring
        _ ≤ y * (x.factorial * (y - 1).factorial) := Nat.mul_le_mul_right _ (by omega)
        _ = x.factorial * (y * (y - 1).factorial) := by ring
        _ = x.factorial * y.factorial := by conv_rhs => rw [hy_eq, Nat.factorial_succ, ← hy_eq]

private theorem phi3_roots_mod_prime_lbrtsk {p q₁ q₂ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd₁ : p ∣ q₁ ^ 2 + q₁ + 1) (hd₂ : p ∣ q₂ ^ 2 + q₂ + 1) :
    q₁ % p ≠ p / 2 ∧ (q₁ % p = q₂ % p ∨ q₁ % p + q₂ % p = p - 1) := by
  have hp_pos : 0 < p := hp.pos
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set x₁ := q₁ % p; set x₂ := q₂ % p
  have hx₁_lt : x₁ < p := Nat.mod_lt q₁ hp_pos
  have hx₂_lt : x₂ < p := Nat.mod_lt q₂ hp_pos
  have hx₁_dvd : p ∣ x₁ ^ 2 + x₁ + 1 := Nat.dvd_of_mod_eq_zero (by
    have h : (x₁ ^ 2 + x₁ + 1) % p = (q₁ ^ 2 + q₁ + 1) % p := by
      dsimp only [x₁]; simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    exact h.trans (Nat.mod_eq_zero_of_dvd hd₁))
  have hx₂_dvd : p ∣ x₂ ^ 2 + x₂ + 1 := Nat.dvd_of_mod_eq_zero (by
    have h : (x₂ ^ 2 + x₂ + 1) % p = (q₂ ^ 2 + q₂ + 1) % p := by
      dsimp only [x₂]; simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    exact h.trans (Nat.mod_eq_zero_of_dvd hd₂))
  have hne_half : x₁ ≠ p / 2 := by
    intro h
    have h2x1 : 2 * x₁ + 1 = p := by obtain ⟨k, hk⟩ := hp_odd; omega
    have h4 : p ∣ 4 * (x₁ ^ 2 + x₁ + 1) := dvd_mul_of_dvd_right hx₁_dvd 4
    rw [show 4 * (x₁ ^ 2 + x₁ + 1) = (2 * x₁ + 1) ^ 2 + 3 by ring, h2x1] at h4
    have hp3 : p ∣ 3 := (Nat.dvd_add_right (dvd_pow_self p (by decide : 2 ≠ 0))).mp h4
    have := Nat.le_of_dvd (by decide) hp3; omega
  refine ⟨hne_half, ?_⟩
  have hprodZ : (p : ℤ) ∣ ((x₂ : ℤ) - (x₁ : ℤ)) * ((x₂ : ℤ) + (x₁ : ℤ) + 1) := by
    have h1 : (p : ℤ) ∣ ((x₁ : ℤ) ^ 2 + (x₁ : ℤ) + 1) := by exact_mod_cast hx₁_dvd
    have h2 : (p : ℤ) ∣ ((x₂ : ℤ) ^ 2 + (x₂ : ℤ) + 1) := by exact_mod_cast hx₂_dvd
    rw [show ((x₂ : ℤ) - (x₁ : ℤ)) * ((x₂ : ℤ) + (x₁ : ℤ) + 1) =
        ((x₂ : ℤ) ^ 2 + (x₂ : ℤ) + 1) - ((x₁ : ℤ) ^ 2 + (x₁ : ℤ) + 1) by ring]
    exact dvd_sub h2 h1
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprodZ with hsub | hadd
  · left
    obtain ⟨k, hk⟩ := hsub
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · right
    obtain ⟨k, hk⟩ := hadd
    have hx1_pos : 1 ≤ x₁ := by
      by_contra h0; have : x₁ = 0 := by omega
      rw [this] at hx₁_dvd; have := Nat.le_of_dvd (by decide) hx₁_dvd; omega
    have hx2_pos : 1 ≤ x₂ := by
      by_contra h0; have : x₂ = 0 := by omega
      rw [this] at hx₂_dvd; have := Nat.le_of_dvd (by decide) hx₂_dvd; omega
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk; omega

private theorem sqfreeS_subset_m_lbrtsk {n : ℕ} (P : OddPerfectParams n) :
    eulerPreimagesSqfreeS P ⊆ P.m.primeFactors :=
  Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem sqfreeS_mem_props_lbrtsk {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimagesSqfreeS P) :
    q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q ∣ P.s ∧ P.m.factorization q = 1 ∧
    P.p ∣ q ^ 2 + q + 1 ∧ 1 ≤ (q ^ 2 + q + 1).factorization P.p := by
  have hqS := Finset.mem_filter.mp hq
  have hqE := Finset.mem_filter.mp hqS.1
  obtain ⟨hqp, hqodd, hq3⟩ := odd_prime_of_mem_m_lbrtsk hodd P hqE.1
  have hdiv : P.p ∣ q ^ 2 + q + 1 := by
    have h := hqE.2
    rwa [hqS.2.2, mul_one, sigma_sq_eq_phi3_lbrtsk hqp] at h
  have hv1 : 1 ≤ (q ^ 2 + q + 1).factorization P.p :=
    (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hdiv
  exact ⟨hqp, hqodd, hq3, hqS.2.1, hqS.2.2, hdiv, hv1⟩

private theorem sqfreeS_val_sum_eq_lbrtsk {n : ℕ} (P : OddPerfectParams n)
    (T : Finset ℕ) (hT : T ⊆ eulerPreimagesSqfreeS P) :
    (∏ q ∈ T, q ^ P.m.factorization q) = (∏ q ∈ T, q) ∧
    (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) =
      P.p ^ eulerPreimagesValSum P T * (∏ q ∈ T, lockBCofactor P q) ∧
    eulerPreimagesValSum P T = ∑ q ∈ T, (q ^ 2 + q + 1).factorization P.p ∧
    eulerPreimagesValSum P T ≤ P.α := by
  have hmem : ∀ q ∈ T, q.Prime ∧ P.m.factorization q = 1 := fun q hq ↦ by
    have hqS := Finset.mem_filter.mp (hT hq)
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS.1).1, hqS.2.2⟩
  have hQ : (∏ q ∈ T, q ^ P.m.factorization q) = ∏ q ∈ T, q :=
    Finset.prod_congr rfl fun q hq ↦ by rw [(hmem q hq).2, pow_one]
  have hV : eulerPreimagesValSum P T = ∑ q ∈ T, (q ^ 2 + q + 1).factorization P.p := by
    unfold eulerPreimagesValSum
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [(hmem q hq).2, mul_one, sigma_sq_eq_phi3_lbrtsk (hmem q hq).1]
  have hprod : (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) =
      P.p ^ eulerPreimagesValSum P T * (∏ q ∈ T, lockBCofactor P q) := by
    rw [hV, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [(hmem q hq).2, mul_one, sigma_sq_eq_phi3_lbrtsk (hmem q hq).1]
    exact (Nat.mul_div_cancel' (Nat.ordProj_dvd (q ^ 2 + q + 1) P.p)).symm
  have hV_le : eulerPreimagesValSum P T ≤ P.α := by
    have hsub : T ⊆ eulerPreimages P := Finset.Subset.trans hT (Finset.filter_subset _ _)
    calc eulerPreimagesValSum P T
        ≤ eulerPreimagesValSum P (eulerPreimages P) := by
          unfold eulerPreimagesValSum
          exact Finset.sum_le_sum_of_subset hsub
      _ = P.α := (eulerPreimages_sum_factorization_and_card_bounds P).1
  exact ⟨hQ, hprod, hV, hV_le⟩

private theorem branch_same_mod_lbrtsk {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (A : Finset ℕ) (hdvd : ∀ q ∈ A, p ∣ q ^ 2 + q + 1) :
    (∀ q₁ ∈ phi3BranchLo p A, ∀ q₂ ∈ phi3BranchLo p A, q₁ % p = q₂ % p) ∧
    (∀ q₁ ∈ phi3BranchHi p A, ∀ q₂ ∈ phi3BranchHi p A, q₁ % p = q₂ % p) ∧
    Disjoint (phi3BranchLo p A) (phi3BranchHi p A) ∧
    phi3BranchLo p A ∪ phi3BranchHi p A = A := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  refine ⟨fun q₁ h1 q₂ h2 ↦ ?_, fun q₁ h1 q₂ h2 ↦ ?_, ?_, ?_⟩
  · have hroots := phi3_roots_mod_prime_lbrtsk hp hp5
      (hdvd q₁ (Finset.mem_filter.mp h1).1) (hdvd q₂ (Finset.mem_filter.mp h2).1)
    have hlt1 : q₁ % p < p / 2 := (Finset.mem_filter.mp h1).2
    have hlt2 : q₂ % p < p / 2 := (Finset.mem_filter.mp h2).2
    rcases hroots.2 with heq | hsum
    · exact heq
    · obtain ⟨k, hk⟩ := hp_odd; omega
  · have hroots := phi3_roots_mod_prime_lbrtsk hp hp5
      (hdvd q₁ (Finset.mem_filter.mp h1).1) (hdvd q₂ (Finset.mem_filter.mp h2).1)
    have hge1 : p / 2 ≤ q₁ % p := (Finset.mem_filter.mp h1).2
    have hge2 : p / 2 ≤ q₂ % p := (Finset.mem_filter.mp h2).2
    rcases hroots.2 with heq | hsum
    · exact heq
    · obtain ⟨k, hk⟩ := hp_odd; omega
  · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  · ext q; simp only [phi3BranchLo, phi3BranchHi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hq; rcases lt_or_ge (q % p) (p / 2) with h | h
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, h⟩

/-! ### Block 1 — Unconditional Pure-`ℕ` Bounds (`(p² - 1) Q < p^{α + 1}`, Flat `v_q = 1`, Out-Closed) -/

/-- **Block 1 — Thm 1.1 (Unconditional coprime `(p² - 1) Q < p^{α + 1}`, `100% ℕ`)**:
Since every `q ∈ eulerPreimagesSqfreeS P` is an odd prime dividing `P.s` with `P.p ∣ q² + q + 1`,
`not_dvd_half_add_one_of_dvd_phi3_odd_primes` forces `Nat.Coprime Q ((P.p + 1) / 2)`.
Both divide `P.s * P.v ^ 2`, so multiplying by `2 * (P.p - 1)` yields
`(P.p ^ 2 - 1) * (∏ q ∈ eulerPreimagesSqfreeS P, q) < P.p ^ (P.α + 1)`. -/
theorem sqfreeS_prod_mul_p_sq_sub_one_lt_pure_nat {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (_hα5 : 5 ≤ P.α) :
    (P.p ^ 2 - 1) * (∏ q ∈ eulerPreimagesSqfreeS P, q) < P.p ^ (P.α + 1) := by
  have hp5 := p_ge_five_lbrtsk P
  have hp_odd : Odd P.p := P.hp_prime.odd_of_ne_two (by omega)
  set S1 := eulerPreimagesSqfreeS P
  set Q := ∏ q ∈ S1, q
  have hQ_dvd_sv2 : Q ∣ P.s * P.v ^ 2 :=
    dvd_mul_of_dvd_left (prod_primes_dvd_of_dvd_lbrtsk S1
      (fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).1)
      (fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).2.2.2.1)) (P.v ^ 2)
  have hhalf_dvd_sv2 : (P.p + 1) / 2 ∣ P.s * P.v ^ 2 := by
    have hk_eq : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
    have hg := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    have hp2_dvd : P.p ^ 2 - 1 ∣ P.p ^ (P.α + 1) - 1 := by
      have hpow : P.p ^ (P.α + 1) = (P.p ^ 2) ^ ((P.α + 1) / 2) := by
        rw [← pow_mul, hk_eq]
      rw [hpow]
      have hd : ((P.p ^ 2 : ℤ) - 1) ∣ ((P.p ^ 2 : ℤ) ^ ((P.α + 1) / 2) - 1) := by
        simpa only [one_pow] using sub_dvd_pow_sub_pow (P.p ^ 2 : ℤ) 1 ((P.α + 1) / 2)
      refine Int.natCast_dvd_natCast.mp ?_
      have h1 : 1 ≤ P.p ^ 2 := by nlinarith
      have h2 : 1 ≤ (P.p ^ 2) ^ ((P.α + 1) / 2) := Nat.one_le_pow _ _ h1
      simpa only [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_one] using hd
    have hmul_eq : (P.p - 1) * (P.p + 1) = P.p ^ 2 - 1 := by zify [show 1 ≤ P.p by omega, show 1 ≤ P.p ^ 2 by nlinarith]; ring
    have hsub_eq : (P.p - 1) * σ 1 (P.p ^ P.α) = P.p ^ (P.α + 1) - 1 := by omega
    rw [← hmul_eq, ← hsub_eq] at hp2_dvd
    have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
      (Nat.mul_dvd_mul_iff_left (by omega : 0 < P.p - 1)).mp hp2_dvd
    have h2p : 2 * ((P.p + 1) / 2) = P.p + 1 := by obtain ⟨t, ht⟩ := hp_odd; omega
    rw [P.hsigma_p, ← h2p, show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring] at hp1_dvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hp1_dvd
  have hcop : Nat.Coprime Q ((P.p + 1) / 2) := Nat.Coprime.prod_left fun q hq ↦ by
    obtain ⟨hqp, hqo, _, _, _, hdvd, _⟩ := sqfreeS_mem_props_lbrtsk hodd P hq
    exact hqp.coprime_iff_not_dvd.mpr
      (not_dvd_half_add_one_of_dvd_phi3_odd_primes P.hp_prime hqp hp_odd hqo hdvd)
  have hprod_le : Q * ((P.p + 1) / 2) ≤ P.s * P.v ^ 2 :=
    Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2))
      (hcop.mul_dvd_of_dvd_of_dvd hQ_dvd_sv2 hhalf_dvd_sv2)
  have h2p : 2 * ((P.p + 1) / 2) = P.p + 1 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hg := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  rw [P.hsigma_p] at hg
  have hmul := Nat.mul_le_mul_left (2 * (P.p - 1)) hprod_le
  have hL : 2 * (P.p - 1) * (Q * ((P.p + 1) / 2)) = (P.p ^ 2 - 1) * Q := by
    have hmul_eq : (P.p - 1) * (P.p + 1) = P.p ^ 2 - 1 := by
      zify [show 1 ≤ P.p by omega, show 1 ≤ P.p ^ 2 by nlinarith]; ring
    calc 2 * (P.p - 1) * (Q * ((P.p + 1) / 2))
        = (P.p - 1) * (2 * ((P.p + 1) / 2)) * Q := by ring
      _ = (P.p - 1) * (P.p + 1) * Q := by rw [h2p]
      _ = (P.p ^ 2 - 1) * Q := by rw [hmul_eq]
  have hR : 2 * (P.p - 1) * (P.s * P.v ^ 2) = (P.p - 1) * (2 * P.s * P.v ^ 2) := by ring
  rw [hL, hR] at hmul
  omega

/-- **Block 1 — Thm 1.2 (Unconditional flat `v_q = 1` full-`S₁` kill, `100% ℕ`)**:
Calling `single_branch_telescoping_factorial_bound` directly on `(phi3BranchLo, phi3BranchHi)`
(avoiding the factor-of-`p` loss of `two_branch_telescoping_factorial_bound`) gives
`9 * 4 ^ V * ((V - 2) / 2)! ^ 4 < 625 * P.p ^ (2 * (P.α - V))` whenever every
`q ∈ eulerPreimagesSqfreeS P` has `(q ^ 2 + q + 1).factorization P.p = 1`; in particular,
`V = P.α` is impossible for ALL `5 ≤ P.α`. -/
theorem lockB_flat_val_one_full_sqfreeS_impossible_pure_nat {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hflat : ∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p = 1) :
    let V := eulerPreimagesValSum P (eulerPreimagesSqfreeS P)
    9 * 4 ^ V * ((V - 2) / 2).factorial ^ 4 < 625 * P.p ^ (2 * (P.α - V)) ∧
    (V = P.α → False) := by
  classical
  intro V
  have hp5 := p_ge_five_lbrtsk P
  set S1 := eulerPreimagesSqfreeS P
  set Q := ∏ q ∈ S1, q
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  obtain ⟨_, _, hV_eq, hV_le⟩ := sqfreeS_val_sum_eq_lbrtsk P S1 (Finset.Subset.refl _)
  have hV_card : V = S1.card := by
    change eulerPreimagesValSum P S1 = S1.card
    rw [hV_eq, Finset.sum_congr rfl fun q hq ↦ hflat q hq, Finset.sum_const, smul_eq_mul, mul_one]
  have hmain : 9 * 4 ^ V * ((V - 2) / 2).factorial ^ 4 < 625 * P.p ^ (2 * (P.α - V)) := by
    by_cases hne : S1.Nonempty
    · have hodd_S1 : ∀ q ∈ S1, Odd q := fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).2.1
      have hdvd_S1 : ∀ q ∈ S1, P.p ∣ q ^ 2 + q + 1 :=
        fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).2.2.2.2.2.1
      have hval_S1 : ∀ q ∈ S1, 1 ≤ v q := fun q hq ↦ by dsimp only [v]; rw [hflat q hq]
      set B_lo := phi3BranchLo P.p S1
      set B_hi := phi3BranchHi P.p S1
      obtain ⟨hsame_lo, hsame_hi, hdisj, hunion⟩ := branch_same_mod_lbrtsk P.hp_prime hp5 S1 hdvd_S1
      have hlo_sub : B_lo ⊆ S1 := Finset.filter_subset _ _
      have hhi_sub : B_hi ⊆ S1 := Finset.filter_subset _ _
      have hbranch_flat : ∀ B : Finset ℕ, B ⊆ S1 → B.Nonempty →
          (∀ q₁ ∈ B, ∀ q₂ ∈ B, q₁ % P.p = q₂ % P.p) →
          4 ^ B.card * (B.card - 1).factorial ^ 2 * P.p ^ (2 * B.card + 1) <
            8 * (∏ q ∈ B, q) ^ 2 * P.p ^ 2 := by
        intro B hB_sub hB_ne hB_same
        have ht := single_branch_telescoping_factorial_bound P.hp_prime hp5 B hB_ne
          (fun q hq ↦ hodd_S1 q (hB_sub hq)) (fun q hq ↦ hval_S1 q (hB_sub hq)) hB_same
        dsimp only at ht
        have hsum_B : ∑ q ∈ B, v q = B.card := by
          rw [Finset.sum_congr rfl fun q hq ↦ hflat q (hB_sub hq), Finset.sum_const, smul_eq_mul, mul_one]
        have hsup_B : B.sup v = 1 := le_antisymm
          (Finset.sup_le fun q hq ↦ (hflat q (hB_sub hq)).le)
          (by obtain ⟨q₀, hq₀⟩ := hB_ne; exact (hflat q₀ (hB_sub hq₀)).ge.trans (Finset.le_sup (f := v) hq₀))
        have himg_B : B.image v = {1} := by
          ext t; simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨q, hq, rfl⟩; exact hflat q (hB_sub hq)
          · rintro rfl; obtain ⟨q₀, hq₀⟩ := hB_ne; exact ⟨q₀, hq₀, hflat q₀ (hB_sub hq₀)⟩
        have hfil_B : B.filter (fun q ↦ v q = 1) = B :=
          Finset.filter_true_of_mem fun q hq ↦ hflat q (hB_sub hq)
        change 4 ^ B.card * (∏ t ∈ B.image v, ((B.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
            P.p ^ (2 * (∑ q ∈ B, v q) + 1) < 8 * (∏ q ∈ B, q) ^ 2 * P.p ^ (2 * B.sup v) at ht
        rwa [hsum_B, hsup_B, himg_B, Finset.prod_singleton, hfil_B, mul_one] at ht
      have hfac_single : ((V - 2) / 2).factorial ^ 4 ≤ (V - 1).factorial ^ 2 := by
        have h0 := sq_half_add_factorial_le_mul_factorial_lbrtsk 0 (V - 2)
        rw [zero_add, Nat.factorial_zero, one_mul] at h0
        have h1 : ((V - 2) / 2).factorial ^ 2 ≤ (V - 1).factorial :=
          le_trans h0 (Nat.factorial_le (by omega))
        simpa only [← pow_mul] using Nat.pow_le_pow_left h1 2
      have hcore : 4 ^ V * ((V - 2) / 2).factorial ^ 4 * P.p ^ (2 * V) < 64 * Q ^ 2 * P.p ^ 2 := by
        by_cases hlo : B_lo.Nonempty
        · by_cases hhi : B_hi.Nonempty
          · have hb_lo := hbranch_flat B_lo hlo_sub hlo hsame_lo
            have hb_hi := hbranch_flat B_hi hhi_sub hhi hsame_hi
            have hcard_eq : B_lo.card + B_hi.card = V := by
              rw [← Finset.card_union_of_disjoint hdisj, hunion, ← hV_card]
            have hprod_eq : (∏ q ∈ B_lo, q) * (∏ q ∈ B_hi, q) = Q := by
              rw [← Finset.prod_union hdisj, hunion]
            have hlo1 : 1 ≤ B_lo.card := hlo.card_pos
            have hhi1 : 1 ≤ B_hi.card := hhi.card_pos
            have hfac_le : ((V - 2) / 2).factorial ^ 4 ≤
                (B_lo.card - 1).factorial ^ 2 * (B_hi.card - 1).factorial ^ 2 := by
              have hsq := sq_half_add_factorial_le_mul_factorial_lbrtsk (B_lo.card - 1) (B_hi.card - 1)
              rw [show (B_lo.card - 1) + (B_hi.card - 1) = V - 2 by omega] at hsq
              simpa only [← pow_mul, mul_pow] using Nat.pow_le_pow_left hsq 2
            have hmul := Nat.mul_lt_mul'' hb_lo hb_hi
            refine Nat.lt_of_mul_lt_mul_right (a := P.p ^ 2) ?_
            have hL : (4 ^ V * ((V - 2) / 2).factorial ^ 4 * P.p ^ (2 * V)) * P.p ^ 2 ≤
                (4 ^ B_lo.card * (B_lo.card - 1).factorial ^ 2 * P.p ^ (2 * B_lo.card + 1)) *
                (4 ^ B_hi.card * (B_hi.card - 1).factorial ^ 2 * P.p ^ (2 * B_hi.card + 1)) := by
              have hpow : P.p ^ (2 * V) * P.p ^ 2 = P.p ^ (2 * B_lo.card + 1) * P.p ^ (2 * B_hi.card + 1) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              have h4 : 4 ^ V = 4 ^ B_lo.card * 4 ^ B_hi.card := by rw [← hcard_eq, pow_add]
              calc (4 ^ V * ((V - 2) / 2).factorial ^ 4 * P.p ^ (2 * V)) * P.p ^ 2
                  = 4 ^ V * ((V - 2) / 2).factorial ^ 4 * (P.p ^ (2 * V) * P.p ^ 2) := by ring
                _ ≤ 4 ^ V * ((B_lo.card - 1).factorial ^ 2 * (B_hi.card - 1).factorial ^ 2) *
                      (P.p ^ (2 * V) * P.p ^ 2) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac_le)
                _ = (4 ^ B_lo.card * (B_lo.card - 1).factorial ^ 2 * P.p ^ (2 * B_lo.card + 1)) *
                      (4 ^ B_hi.card * (B_hi.card - 1).factorial ^ 2 * P.p ^ (2 * B_hi.card + 1)) := by
                    rw [h4, hpow]; ring
            have hR : (8 * (∏ q ∈ B_lo, q) ^ 2 * P.p ^ 2) * (8 * (∏ q ∈ B_hi, q) ^ 2 * P.p ^ 2) =
                (64 * Q ^ 2 * P.p ^ 2) * P.p ^ 2 := by
              rw [← hprod_eq, mul_pow]; ring
            exact lt_of_le_of_lt hL (hR ▸ hmul)
          · have hhi_e : B_hi = ∅ := Finset.not_nonempty_iff_eq_empty.mp hhi
            have hlo_eq : B_lo = S1 := by rw [← hunion]; change B_lo = B_lo ∪ B_hi; rw [hhi_e, Finset.union_empty]
            have hb := hbranch_flat S1 (Finset.Subset.refl _) hne (hlo_eq ▸ hsame_lo)
            rw [← hV_card] at hb
            calc 4 ^ V * ((V - 2) / 2).factorial ^ 4 * P.p ^ (2 * V)
                ≤ 4 ^ V * (V - 1).factorial ^ 2 * P.p ^ (2 * V + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ hfac_single)
                    (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
              _ < 8 * Q ^ 2 * P.p ^ 2 := hb
              _ ≤ 64 * Q ^ 2 * P.p ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        · have hlo_e : B_lo = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlo
          have hhi_eq : B_hi = S1 := by rw [← hunion]; change B_hi = B_lo ∪ B_hi; rw [hlo_e, Finset.empty_union]
          have hb := hbranch_flat S1 (Finset.Subset.refl _) hne (hhi_eq ▸ hsame_hi)
          rw [← hV_card] at hb
          calc 4 ^ V * ((V - 2) / 2).factorial ^ 4 * P.p ^ (2 * V)
              ≤ 4 ^ V * (V - 1).factorial ^ 2 * P.p ^ (2 * V + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hfac_single)
                  (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
            _ < 8 * Q ^ 2 * P.p ^ 2 := hb
            _ ≤ 64 * Q ^ 2 * P.p ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hQ_ub := sqfreeS_prod_mul_p_sq_sub_one_lt_pure_nat hodd P hα5
      have hQ_sq : (P.p ^ 2 - 1) ^ 2 * Q ^ 2 < P.p ^ (2 * P.α + 2) := by
        have hsq := Nat.pow_lt_pow_left hQ_ub (by decide : 2 ≠ 0)
        rwa [mul_pow, ← pow_mul, show (P.α + 1) * 2 = 2 * P.α + 2 by ring] at hsq
      have h576 : 576 * P.p ^ 4 ≤ 625 * (P.p ^ 2 - 1) ^ 2 := by
        have h24 : 24 * P.p ^ 2 ≤ 25 * (P.p ^ 2 - 1) := by
          have : 25 ≤ P.p ^ 2 := by nlinarith
          zify [show 1 ≤ P.p ^ 2 by omega]; linarith
        have hsq := Nat.pow_le_pow_left h24 2
        simpa only [mul_pow, ← pow_mul, show (24 : ℕ) ^ 2 = 576 by decide,
          show (25 : ℕ) ^ 2 = 625 by decide] using hsq
      refine Nat.lt_of_mul_lt_mul_right (a := 64 * P.p ^ (2 * V + 4)) ?_
      have hL_eq : (9 * 4 ^ V * ((V - 2) / 2).factorial ^ 4) * (64 * P.p ^ (2 * V + 4)) =
          (576 * P.p ^ 4) * (4 ^ V * ((V - 2) / 2).factorial ^ 4 * P.p ^ (2 * V)) := by
        rw [show 2 * V + 4 = 4 + 2 * V by ring, pow_add]; ring
      have hR_eq : (625 * P.p ^ (2 * (P.α - V))) * (64 * P.p ^ (2 * V + 4)) =
          64 * 625 * P.p ^ (2 * P.α + 2) * P.p ^ 2 := by
        rw [show 64 * 625 * P.p ^ (2 * P.α + 2) * P.p ^ 2 = 625 * 64 * (P.p ^ (2 * P.α + 2) * P.p ^ 2) by ring,
          ← pow_add, ← mul_assoc, mul_assoc 625, mul_comm (P.p ^ (2 * (P.α - V))) 64,
          ← mul_assoc 625, mul_assoc (625 * 64), ← pow_add]
        congr 2; have hVle' : V ≤ P.α := hV_le; omega
      rw [hL_eq, hR_eq]
      have hp2m1_pos : 0 < P.p ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
      calc (576 * P.p ^ 4) * (4 ^ V * ((V - 2) / 2).factorial ^ 4 * P.p ^ (2 * V))
          ≤ (625 * (P.p ^ 2 - 1) ^ 2) * (4 ^ V * ((V - 2) / 2).factorial ^ 4 * P.p ^ (2 * V)) :=
            Nat.mul_le_mul_right _ h576
        _ < (625 * (P.p ^ 2 - 1) ^ 2) * (64 * Q ^ 2 * P.p ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hcore (Nat.mul_pos (by decide) (pow_pos hp2m1_pos 2))
        _ = 64 * 625 * ((P.p ^ 2 - 1) ^ 2 * Q ^ 2) * P.p ^ 2 := by ring
        _ < 64 * 625 * P.p ^ (2 * P.α + 2) * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hQ_sq (by decide)) (pow_pos P.hp_prime.pos 2)
    · have hempty : S1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hV0 : V = 0 := by rw [hV_card, hempty, Finset.card_empty]
      rw [hV0, pow_zero, Nat.zero_sub, Nat.zero_div, Nat.factorial_zero, one_pow, mul_one, mul_one,
        Nat.sub_zero]
      have h1 : 1 ≤ P.p ^ (2 * P.α) := Nat.one_le_pow _ _ P.hp_prime.one_le
      omega
  refine ⟨hmain, fun hVα ↦ ?_⟩
  rw [hVα, Nat.sub_self, pow_zero, mul_one] at hmain
  have h4ge : 4 ^ 5 ≤ 4 ^ P.α := Nat.pow_le_pow_right (by decide) hα5
  have hfac1 : 1 ≤ ((P.α - 2) / 2).factorial ^ 4 := pow_pos (Nat.factorial_pos _) 4
  have hlb : 9 * 4 ^ 5 ≤ 9 * 4 ^ P.α * ((P.α - 2) / 2).factorial ^ 4 := by
    calc 9 * 4 ^ 5 ≤ 9 * 4 ^ P.α := Nat.mul_le_mul_left 9 h4ge
      _ = (9 * 4 ^ P.α) * 1 := (mul_one _).symm
      _ ≤ 9 * 4 ^ P.α * ((P.α - 2) / 2).factorial ^ 4 := Nat.mul_le_mul_left _ hfac1
  omega

/-- **Block 1 — Thm 1.3 (Out-closed & sinkless cofactor-graph closure, `100% ℕ`)**:
For any out-closed subset `W ⊆ eulerPreimagesSqfreeS P`
(`∀ q ∈ W, q ∣ ∏ w ∈ W, lockBCofactor P w`):
1. `P.p ^ V_W < 2 * ∏ q ∈ W, q`;
2. `72 * P.p ^ (V + V_W + 2) < 625 * P.p ^ (2 * P.α)`, hence `V + V_W ≤ 2 * P.α - 1`
   (and `V + V_W ≤ 2 * P.α - 2` whenever `13 ≤ P.p`);
3. If `S_out = ∅` (`∀ q ∈ S₁, q ∣ ∏ w ∈ S₁, lockBCofactor P w`), then `V ≤ P.α - 1`. -/
theorem lockB_sinkless_and_cycle_closure_pure_nat {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (W : Finset ℕ) (hW : W ⊆ eulerPreimagesSqfreeS P)
    (hclosed : ∀ q ∈ W, q ∣ ∏ w ∈ W, lockBCofactor P w) :
    let S1 := eulerPreimagesSqfreeS P
    let V := eulerPreimagesValSum P S1
    let V_W := eulerPreimagesValSum P W
    P.p ^ V_W < 2 * (∏ q ∈ W, q) ∧
    72 * P.p ^ (V + V_W + 2) < 625 * P.p ^ (2 * P.α) ∧
    V + V_W ≤ 2 * P.α - 1 ∧
    (13 ≤ P.p → V + V_W ≤ 2 * P.α - 2) ∧
    ((∀ q ∈ S1, q ∣ ∏ w ∈ S1, lockBCofactor P w) → V ≤ P.α - 1) := by
  classical
  intro S1 V V_W
  have hp5 := p_ge_five_lbrtsk P
  have hW_sub_m : W ⊆ P.m.primeFactors := Finset.Subset.trans hW (sqfreeS_subset_m_lbrtsk P)
  set Q_W := ∏ q ∈ W, q
  set T_W := ∏ w ∈ W, lockBCofactor P w
  have hQW_pos : 0 < Q_W := Finset.prod_pos fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hW hq)).1.pos
  have hTW_pos : 0 < T_W := Finset.prod_pos fun q hq ↦ by
    have hmul : P.p ^ (q ^ 2 + q + 1).factorization P.p * lockBCofactor P q = q ^ 2 + q + 1 :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hQW_le_TW : Q_W ≤ T_W := Nat.le_of_dvd hTW_pos
    (prod_primes_dvd_of_dvd_lbrtsk W (fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hW hq)).1) hclosed)
  obtain ⟨hQW_eq, hW_prod, _, _⟩ := sqfreeS_val_sum_eq_lbrtsk P W hW
  have hmir_W := (eulerPreimages_product_miracle_pure_nat P W hW_sub_m).1
  rw [hQW_eq, hW_prod] at hmir_W
  have h1 : P.p ^ V_W < 2 * Q_W := Nat.lt_of_mul_lt_mul_right (a := Q_W) (calc
    P.p ^ V_W * Q_W ≤ P.p ^ V_W * T_W := Nat.mul_le_mul_left _ hQW_le_TW
    _ < 2 * Q_W ^ 2 := hmir_W
    _ = (2 * Q_W) * Q_W := by ring)
  -- Helper proving `72 * P.p ^ (V + V_U + 2) < 625 * P.p ^ (2 * P.α)` from `P.p ^ V_U < 2 * Q_U`.
  have h72_of : ∀ (U : Finset ℕ) (hU : U ⊆ S1), P.p ^ eulerPreimagesValSum P U < 2 * (∏ q ∈ U, q) →
      72 * P.p ^ (V + eulerPreimagesValSum P U + 2) < 625 * P.p ^ (2 * P.α) := by
    intro U hU hU_lt
    set R := S1 \ U
    have hR_sub : R ⊆ S1 := Finset.sdiff_subset
    have hR_m : R ⊆ P.m.primeFactors := Finset.Subset.trans hR_sub (sqfreeS_subset_m_lbrtsk P)
    have hdisj : Disjoint U R := Finset.disjoint_sdiff
    have hunion : U ∪ R = S1 := Finset.union_sdiff_of_subset hU
    have hV_split : eulerPreimagesValSum P U + eulerPreimagesValSum P R = V := by
      dsimp only [V]; unfold eulerPreimagesValSum; rw [← Finset.sum_union hdisj, hunion]
    have hQ_split : (∏ q ∈ U, q) * (∏ q ∈ R, q) = ∏ q ∈ S1, q := by
      rw [← Finset.prod_union hdisj, hunion]
    obtain ⟨hQR_eq, _, _, _⟩ := sqfreeS_val_sum_eq_lbrtsk P R hR_sub
    have hmir_R := (eulerPreimages_product_miracle_pure_nat P R hR_m).2
    rw [hQR_eq] at hmir_R
    have hU_sq : P.p ^ (2 * eulerPreimagesValSum P U) < 4 * (∏ q ∈ U, q) ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hU_lt (by decide : 2 ≠ 0)
      simpa only [← pow_mul, mul_comm _ 2, mul_pow, show (2 : ℕ) ^ 2 = 4 by decide] using hsq
    have h8Q2 : P.p ^ (V + eulerPreimagesValSum P U) < 8 * (∏ q ∈ S1, q) ^ 2 := by
      have hmul := Nat.mul_lt_mul'' hU_sq hmir_R
      rw [← pow_add, show 2 * eulerPreimagesValSum P U + eulerPreimagesValSum P R =
        V + eulerPreimagesValSum P U by omega] at hmul
      exact lt_of_lt_of_eq hmul (by rw [← hQ_split, mul_pow]; ring)
    have hQ_ub := sqfreeS_prod_mul_p_sq_sub_one_lt_pure_nat hodd P hα5
    have hQ_sq : (P.p ^ 2 - 1) ^ 2 * (∏ q ∈ S1, q) ^ 2 < P.p ^ (2 * P.α + 2) := by
      have hsq := Nat.pow_lt_pow_left hQ_ub (by decide : 2 ≠ 0)
      rwa [mul_pow, ← pow_mul, show (P.α + 1) * 2 = 2 * P.α + 2 by ring] at hsq
    have h576 : 576 * P.p ^ 4 ≤ 625 * (P.p ^ 2 - 1) ^ 2 := by
      have h24 : 24 * P.p ^ 2 ≤ 25 * (P.p ^ 2 - 1) := by
        have : 25 ≤ P.p ^ 2 := by nlinarith
        zify [show 1 ≤ P.p ^ 2 by omega]; linarith
      have hsq := Nat.pow_le_pow_left h24 2
      simpa only [mul_pow, ← pow_mul, show (24 : ℕ) ^ 2 = 576 by decide,
        show (25 : ℕ) ^ 2 = 625 by decide] using hsq
    refine Nat.lt_of_mul_lt_mul_right (a := 8 * P.p ^ 2) ?_
    have hL_eq : 72 * P.p ^ (V + eulerPreimagesValSum P U + 2) * (8 * P.p ^ 2) =
        (576 * P.p ^ 4) * P.p ^ (V + eulerPreimagesValSum P U) := by
      rw [show V + eulerPreimagesValSum P U + 2 = (V + eulerPreimagesValSum P U) + 2 by ring,
        pow_add, show (4 : ℕ) = 2 + 2 by decide, pow_add]; ring
    have hR_eq : 625 * P.p ^ (2 * P.α) * (8 * P.p ^ 2) = 8 * 625 * P.p ^ (2 * P.α + 2) := by
      rw [pow_add]; ring
    rw [hL_eq, hR_eq]
    have hp2m1_pos : 0 < P.p ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
    calc (576 * P.p ^ 4) * P.p ^ (V + eulerPreimagesValSum P U)
        ≤ (625 * (P.p ^ 2 - 1) ^ 2) * P.p ^ (V + eulerPreimagesValSum P U) := Nat.mul_le_mul_right _ h576
      _ < (625 * (P.p ^ 2 - 1) ^ 2) * (8 * (∏ q ∈ S1, q) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left h8Q2 (Nat.mul_pos (by decide) (pow_pos hp2m1_pos 2))
      _ = 8 * 625 * ((P.p ^ 2 - 1) ^ 2 * (∏ q ∈ S1, q) ^ 2) := by ring
      _ < 8 * 625 * P.p ^ (2 * P.α + 2) := Nat.mul_lt_mul_of_pos_left hQ_sq (by decide)
  have h2 : 72 * P.p ^ (V + V_W + 2) < 625 * P.p ^ (2 * P.α) := h72_of W hW h1
  have h3 : V + V_W ≤ 2 * P.α - 1 := by
    by_contra hgt
    have hge : 2 * P.α + 2 ≤ V + V_W + 2 := by omega
    have hpow : P.p ^ (2 * P.α + 2) ≤ P.p ^ (V + V_W + 2) := Nat.pow_le_pow_right P.hp_prime.pos hge
    have h1800 : 625 * P.p ^ (2 * P.α) < 72 * P.p ^ (2 * P.α + 2) := by
      rw [pow_add]
      have : 25 ≤ P.p ^ 2 := by nlinarith
      have hpos : 0 < P.p ^ (2 * P.α) := pow_pos P.hp_prime.pos _
      nlinarith
    have := Nat.mul_le_mul_left 72 hpow
    omega
  have h4 : 13 ≤ P.p → V + V_W ≤ 2 * P.α - 2 := by
    intro hp13
    by_contra hgt
    have hge : 2 * P.α + 1 ≤ V + V_W + 2 := by omega
    have hpow : P.p ^ (2 * P.α + 1) ≤ P.p ^ (V + V_W + 2) := Nat.pow_le_pow_right P.hp_prime.pos hge
    have h936 : 625 * P.p ^ (2 * P.α) < 72 * P.p ^ (2 * P.α + 1) := by
      rw [pow_succ]
      have hpos : 0 < P.p ^ (2 * P.α) := pow_pos P.hp_prime.pos _
      nlinarith
    have := Nat.mul_le_mul_left 72 hpow
    omega
  have h5 : (∀ q ∈ S1, q ∣ ∏ w ∈ S1, lockBCofactor P w) → V ≤ P.α - 1 := by
    intro hall
    have hS1_m := sqfreeS_subset_m_lbrtsk P
    have hQ1_pos : 0 < ∏ q ∈ S1, q := Finset.prod_pos fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).1.pos
    have hT1_pos : 0 < ∏ w ∈ S1, lockBCofactor P w := Finset.prod_pos fun q _ ↦ by
      have hmul : P.p ^ (q ^ 2 + q + 1).factorization P.p * lockBCofactor P q = q ^ 2 + q + 1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
      exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
    have hQ1_le : (∏ q ∈ S1, q) ≤ ∏ w ∈ S1, lockBCofactor P w := Nat.le_of_dvd hT1_pos
      (prod_primes_dvd_of_dvd_lbrtsk S1 (fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).1) hall)
    obtain ⟨hQ1_eq, hS1_prod, _, _⟩ := sqfreeS_val_sum_eq_lbrtsk P S1 (Finset.Subset.refl _)
    have hmir_1 := (eulerPreimages_product_miracle_pure_nat P S1 hS1_m).1
    rw [hQ1_eq, hS1_prod] at hmir_1
    have hS1_lt : P.p ^ V < 2 * (∏ q ∈ S1, q) := Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ S1, q) (calc
      P.p ^ V * (∏ q ∈ S1, q) ≤ P.p ^ V * (∏ w ∈ S1, lockBCofactor P w) := Nat.mul_le_mul_left _ hQ1_le
      _ < 2 * (∏ q ∈ S1, q) ^ 2 := hmir_1
      _ = (2 * (∏ q ∈ S1, q)) * (∏ q ∈ S1, q) := by ring)
    have h72 : 72 * P.p ^ (V + V + 2) < 625 * P.p ^ (2 * P.α) := h72_of S1 (Finset.Subset.refl _) hS1_lt
    by_contra hgt
    have hge : 2 * P.α + 2 ≤ V + V + 2 := by omega
    have hpow : P.p ^ (2 * P.α + 2) ≤ P.p ^ (V + V + 2) := Nat.pow_le_pow_right P.hp_prime.pos hge
    have h1800 : 625 * P.p ^ (2 * P.α) < 72 * P.p ^ (2 * P.α + 2) := by
      rw [pow_add]
      have : 25 ≤ P.p ^ 2 := by nlinarith
      have hpos : 0 < P.p ^ (2 * P.α) := pow_pos P.hp_prime.pos _
      nlinarith
    have := Nat.mul_le_mul_left 72 hpow
    omega
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Block 2 — `EffectiveABC` Alone (0 `Poly`, 0 `JRB`): Single-Prime `Φ₃`, Record Telescoping & Small-`p` Sublinear Card -/

private theorem ten_lt_K_96_lbrtsk (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (10 : ℝ) < K (1 / 96) := by
  simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)

private theorem C96_lt_K96_pow156_lbrtsk (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    6 * K (1 / 96) ^ 96 * ((7 : ℝ) / 2) ^ 97 < K (1 / 96) ^ 156 := by
  have h10 := ten_lt_K_96_lbrtsk K hABC
  have hK_pos : 0 < K (1 / 96) := by linarith
  have h6lt : (6 : ℝ) * ((7 : ℝ) / 2) ^ 97 < K (1 / 96) ^ 60 := by
    calc (6 : ℝ) * ((7 : ℝ) / 2) ^ 97
        < ((7 : ℝ) / 2) ^ 3 * ((7 : ℝ) / 2) ^ 97 :=
          mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = (((7 : ℝ) / 2) ^ 5) ^ 20 := by rw [← pow_add, ← pow_mul]
      _ < ((10 : ℝ) ^ 3) ^ 20 := pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
      _ = (10 : ℝ) ^ 60 := by rw [← pow_mul]
      _ < K (1 / 96) ^ 60 := pow_lt_pow_left₀ h10 (by positivity) (by decide)
  calc 6 * K (1 / 96) ^ 96 * ((7 : ℝ) / 2) ^ 97
      = K (1 / 96) ^ 96 * (6 * ((7 : ℝ) / 2) ^ 97) := by ring
    _ < K (1 / 96) ^ 96 * K (1 / 96) ^ 60 := mul_lt_mul_of_pos_left h6lt (pow_pos hK_pos 96)
    _ = K (1 / 96) ^ 156 := by rw [← pow_add]

private theorem rad_3_sq_4_pow_le_lbrtsk {A B p a : ℕ} (hA : 0 < A) (hB : 0 < B) (hp : p.Prime) :
    radical (3 * A ^ 2 * (4 * B * p ^ a)) ≤ 6 * A * B * p :=
  radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA) hB) hp.pos)
    fun r hr ↦ by
      have hrp := Nat.prime_of_mem_primeFactors hr
      exact (hrp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr)).elim
        (fun h1 ↦ (hrp.dvd_mul.mp h1).elim
          (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h (by decide)) A) B) p)
          (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow h) 6) B) p))
        (fun h2 ↦ (hrp.dvd_mul.mp h2).elim
          (fun h3 ↦ (hrp.dvd_mul.mp h3).elim
            (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_trans (hrp.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using h)) (by decide)) A) B) p)
            (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h (6 * A)) p))
          (fun h ↦ dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow h) (6 * A * B)))

/-- **Block 2 — Thm 2.1 (Single-prime `Φ₃` *abc* lower bound, `0` `Poly`, `0` `JRB`)**:
Under `EffectiveABCConjectureStmt K`, for every `1 ≤ N`, prime `p ≥ 5`, `3 ≤ q`, and
`1 ≤ v_p(q² + q + 1)`:
`(p : ℝ) ^ ((N + 1) * (v_p(q² + q + 1) - 1)) < 6 * K (1 / N) ^ N * (7 / 2) ^ (N + 1) * q ^ (N + 3)`. -/
theorem single_prime_phi3_abc_lower (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {N p q : ℕ} (hN1 : 1 ≤ N) (hp : p.Prime) (hp5 : 5 ≤ p) (hq3 : 3 ≤ q)
    (hv1 : 1 ≤ (q ^ 2 + q + 1).factorization p) :
    (p : ℝ) ^ ((N + 1) * ((q ^ 2 + q + 1).factorization p - 1)) <
      6 * K (1 / (N : ℝ)) ^ N * ((7 : ℝ) / 2) ^ (N + 1) * (q : ℝ) ^ (N + 3) := by
  set v := (q ^ 2 + q + 1).factorization p
  set t := (q ^ 2 + q + 1) / p ^ v
  have ht_eq : p ^ v * t = q ^ 2 + q + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht_eq; omega
  have heq : 3 + (2 * q + 1) ^ 2 = 4 * t * p ^ v := by
    rw [show 3 + (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q + 1) by ring, ← ht_eq]; ring
  have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hK⟩ := hABC (1 / (N : ℝ)) hε
  have hstep : ((4 * t * p ^ v : ℕ) : ℝ) <
      K (1 / (N : ℝ)) * ((6 * (2 * q + 1) * t * p : ℕ) : ℝ) ^ (1 + 1 / (N : ℝ)) := by
    by_cases h3 : 3 ∣ 2 * q + 1
    · obtain ⟨W, hW⟩ := h3
      have hW_pos : 0 < W := by omega
      have h3_ndvd_p : ¬ (3 ∣ p) := fun h ↦ by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
      obtain ⟨t', ht'⟩ : 3 ∣ t := ((by decide : Nat.Coprime 3 4).mul_right
        ((Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_p).pow_right v)).dvd_of_dvd_mul_left
        (by simpa only [mul_comm, mul_left_comm, mul_assoc] using
          (show 3 ∣ 4 * t * p ^ v by rw [← heq, hW]; exact ⟨1 + 3 * W ^ 2, by ring⟩))
      have ht'_pos : 0 < t' := by omega
      have heq' : 1 + 3 * W ^ 2 = 4 * t' * p ^ v := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        (by rw [show 3 * (1 + 3 * W ^ 2) = 3 + (3 * W) ^ 2 by ring, ← hW, heq, ht']; ring)
      have habc := hK 1 (3 * W ^ 2) (4 * t' * p ^ v) Nat.zero_lt_one (by positivity) heq'
        (Nat.coprime_one_left _)
      have h3R' : 3 * radical (1 * (3 * W ^ 2) * (4 * t' * p ^ v)) ≤ 6 * (2 * q + 1) * t * p := by
        have hR' : radical (1 * (3 * W ^ 2) * (4 * t' * p ^ v)) ≤ 6 * W * t' * p := by
          simpa only [one_mul] using rad_3_sq_4_pow_le_lbrtsk hW_pos ht'_pos hp (a := v)
        have hmul_eq : 3 * (6 * W * t' * p) = 2 * (2 * q + 1) * t * p := by rw [hW, ht']; ring
        nlinarith only [hR', hmul_eq]
      have h3le : (3 : ℝ) ≤ (3 : ℝ) ^ (1 + 1 / (N : ℝ)) :=
        (Real.rpow_one 3).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      rw [show ((4 * t * p ^ v : ℕ) : ℝ) = 3 * ((4 * t' * p ^ v : ℕ) : ℝ) by rw [ht']; push_cast; ring]
      calc 3 * ((4 * t' * p ^ v : ℕ) : ℝ)
          < K (1 / (N : ℝ)) * (3 * (radical (1 * (3 * W ^ 2) * (4 * t' * p ^ v)) : ℝ) ^ (1 + 1 / (N : ℝ))) := by
              linarith [mul_lt_mul_of_pos_left habc (by norm_num : (0 : ℝ) < 3)]
        _ ≤ K (1 / (N : ℝ)) * ((3 : ℝ) ^ (1 + 1 / (N : ℝ)) *
              (radical (1 * (3 * W ^ 2) * (4 * t' * p ^ v)) : ℝ) ^ (1 + 1 / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3le (by positivity)) hK_pos.le
        _ ≤ K (1 / (N : ℝ)) * ((6 * (2 * q + 1) * t * p : ℕ) : ℝ) ^ (1 + 1 / (N : ℝ)) := by
            rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
              (by exact_mod_cast h3R') (by positivity)) hK_pos.le
    · exact lt_of_lt_of_le
        (hK 3 ((2 * q + 1) ^ 2) (4 * t * p ^ v) (by decide) (by positivity) heq
          ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right 2))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast rad_3_sq_4_pow_le_lbrtsk (by positivity) ht_pos hp (a := v))
          (by positivity)) hK_pos.le)
  have hpowN : ((4 * t * p ^ v : ℕ) : ℝ) ^ N <
      K (1 / (N : ℝ)) ^ N * ((6 * (2 * q + 1) * t * p : ℕ) : ℝ) ^ (N + 1) := by
    have h := pow_lt_pow_left₀ hstep (by positivity) (show N ≠ 0 by omega)
    rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 + 1 / (N : ℝ))) N, ← Real.rpow_mul (by positivity)] at h
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    rwa [hexp, Real.rpow_natCast] at h
  have h6q : 6 * (2 * (q : ℝ) + 1) ≤ 4 * ((7 : ℝ) / 2 * (q : ℝ)) := by
    have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have h4phi : 4 * ((q : ℝ) ^ 2 + (q : ℝ) + 1) ≤ 6 * (q : ℝ) ^ 2 := by
    have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    nlinarith
  have htp_eq : (t : ℝ) * (p : ℝ) ^ v = (q : ℝ) ^ 2 + (q : ℝ) + 1 := by
    have hcast : ((p ^ v * t : ℕ) : ℝ) = ((q ^ 2 + q + 1 : ℕ) : ℝ) := by exact_mod_cast ht_eq
    push_cast at hcast; linarith
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by positivity
  refine lt_of_mul_lt_mul_left (a := (4 : ℝ) ^ N * (t : ℝ) ^ N * (p : ℝ) ^ (N + 1)) ?_ (by positivity)
  have hL : ((4 : ℝ) ^ N * (t : ℝ) ^ N * (p : ℝ) ^ (N + 1)) * (p : ℝ) ^ ((N + 1) * (v - 1)) =
      ((4 * t * p ^ v : ℕ) : ℝ) ^ N * (p : ℝ) ^ v := by
    push_cast
    rw [mul_pow, mul_pow, ← pow_mul, mul_assoc ((4 : ℝ) ^ N * (t : ℝ) ^ N), ← pow_add,
      show N + 1 + (N + 1) * (v - 1) = v * N + v by zify [hv1]; ring,
      pow_add]
    ring
  rw [hL]
  calc ((4 * t * p ^ v : ℕ) : ℝ) ^ N * (p : ℝ) ^ v
      < (K (1 / (N : ℝ)) ^ N * ((6 * (2 * q + 1) * t * p : ℕ) : ℝ) ^ (N + 1)) * (p : ℝ) ^ v :=
        mul_lt_mul_of_pos_right hpowN (by positivity)
    _ = K (1 / (N : ℝ)) ^ N * (6 * (2 * (q : ℝ) + 1)) ^ (N + 1) * (t : ℝ) ^ N *
          ((t : ℝ) * (p : ℝ) ^ v) * (p : ℝ) ^ (N + 1) := by
        push_cast; rw [mul_pow, mul_pow, mul_pow, pow_succ (t : ℝ) N]; ring
    _ ≤ K (1 / (N : ℝ)) ^ N * (4 * ((7 : ℝ) / 2 * (q : ℝ))) ^ (N + 1) * (t : ℝ) ^ N *
          ((q : ℝ) ^ 2 + (q : ℝ) + 1) * (p : ℝ) ^ (N + 1) := by
        rw [htp_eq]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h6q _) (by positivity))
          (by positivity)) (by positivity)) (by positivity)
    _ = ((4 : ℝ) ^ N * (t : ℝ) ^ N * (p : ℝ) ^ (N + 1)) *
          (K (1 / (N : ℝ)) ^ N * ((7 : ℝ) / 2) ^ (N + 1) * (q : ℝ) ^ (N + 1) *
            (4 * ((q : ℝ) ^ 2 + (q : ℝ) + 1))) := by
        rw [mul_pow, mul_pow, pow_succ (4 : ℝ) N]; ring
    _ ≤ ((4 : ℝ) ^ N * (t : ℝ) ^ N * (p : ℝ) ^ (N + 1)) *
          (6 * K (1 / (N : ℝ)) ^ N * ((7 : ℝ) / 2) ^ (N + 1) * (q : ℝ) ^ (N + 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : K (1 / (N : ℝ)) ^ N * ((7 : ℝ) / 2) ^ (N + 1) * (q : ℝ) ^ (N + 1) *
            (4 * ((q : ℝ) ^ 2 + (q : ℝ) + 1)) ≤
            K (1 / (N : ℝ)) ^ N * ((7 : ℝ) / 2) ^ (N + 1) * (q : ℝ) ^ (N + 1) * (6 * (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h4phi (by positivity)
        exact le_trans h1 (le_of_eq (by
          rw [show (q : ℝ) ^ (N + 3) = (q : ℝ) ^ (N + 1) * (q : ℝ) ^ 2 by rw [← pow_add]]; ring))

private theorem sum_pos_finset_ge_tri_lbrtsk (S : Finset ℕ) (hpos : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  classical
  suffices h : ∀ k (S : Finset ℕ), S.card = k → (∀ x ∈ S, 1 ≤ x) →
      S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x from h S.card S rfl hpos
  intro k
  induction k with
  | zero => intro S h0 _; rw [h0]; omega
  | succ k ih =>
    intro S hcard hpos
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    set S' := S.erase m
    have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hS'_sub : S' ⊆ Finset.Ico 1 m := fun x hx ↦ Finset.mem_Ico.mpr
      ⟨hpos x (Finset.mem_of_mem_erase hx),
       lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)⟩
    have hk_le : k ≤ m - 1 := by
      have := Finset.card_le_card hS'_sub
      rw [hS'_card, Nat.card_Ico] at this; exact this
    have hm_ge : k + 1 ≤ m := by have := hpos m hm_mem; omega
    have hih := ih S' hS'_card (fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx))
    have hsum : ∑ x ∈ S, x = m + ∑ x ∈ S', x := (Finset.add_sum_erase S (fun x ↦ x) hm_mem).symm
    rw [hS'_card] at hih
    rw [hcard, hsum]
    nlinarith

private theorem finset_spaced_max_ge_lbrtsk {a M : ℕ} :
    ∀ (k : ℕ) (C : Finset ℕ) (hne : C.Nonempty), C.card = k + 1 →
      (∀ q ∈ C, a ≤ q) →
      (∀ q₁ ∈ C, ∀ q₂ ∈ C, q₁ < q₂ → q₁ + 2 * M ≤ q₂) →
      a + k * (2 * M) ≤ C.max' hne := by
  intro k
  induction k with
  | zero =>
    intro C hne _ hge _
    simpa only [zero_mul, add_zero] using hge (C.max' hne) (Finset.max'_mem C hne)
  | succ k ih =>
    intro C hne hcard hge hsp
    set qmax := C.max' hne
    have hqmax_mem : qmax ∈ C := Finset.max'_mem C hne
    set C' := C.erase qmax
    have hC'_card : C'.card = k + 1 := by rw [Finset.card_erase_of_mem hqmax_mem, hcard]; omega
    have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
    set q' := C'.max' hC'_ne
    have hq'_mem' : q' ∈ C' := Finset.max'_mem C' hC'_ne
    have hq'_mem : q' ∈ C := Finset.mem_of_mem_erase hq'_mem'
    have hq'_lt : q' < qmax :=
      lt_of_le_of_ne (Finset.le_max' C q' hq'_mem) (Finset.ne_of_mem_erase hq'_mem')
    have hih := ih C' hC'_ne hC'_card (fun q hq ↦ hge q (Finset.mem_of_mem_erase hq))
      (fun q₁ hq₁ q₂ hq₂ hlt ↦
        hsp q₁ (Finset.mem_of_mem_erase hq₁) q₂ (Finset.mem_of_mem_erase hq₂) hlt)
    have hgap := hsp q' hq'_mem qmax hqmax_mem hq'_lt
    calc a + (k + 1) * (2 * M) = (a + k * (2 * M)) + 2 * M := by ring
      _ ≤ q' + 2 * M := Nat.add_le_add_right hih (2 * M)
      _ ≤ qmax := hgap

/-- **Block 2 — Thm 2.2 (Single-branch record telescoping + factorial product bound, `100% ℕ`)**:
For ANY single-branch finite set `B` (including `|B| ≤ 1`) of odd integers with
`1 ≤ v_p(q² + q + 1)`, splitting off the left-to-right valuation records `R = phi3RecordSet p B`:
1. `t_B * (t_B + 1) ≤ 2 * V_rec` and `t_B * (t_B + 1) ≤ 2 * V_B`;
2. `t_B ≤ B.card`, `t_B ≤ V_rec`, and `V_rec ≤ V_B`;
3. `2 ^ (B.card - t_B) * (∏ w ∈ B.image v, ((B.filter (v · = w)).card - 1)!) * p ^ (V_B - V_rec) ≤ ∏ q ∈ B \ R, q`. -/
theorem single_branch_record_telescoping_pure_nat {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (B : Finset ℕ) (hodd : ∀ q ∈ B, Odd q)
    (hval : ∀ q ∈ B, 1 ≤ (q ^ 2 + q + 1).factorization p)
    (hsame : ∀ q₁ ∈ B, ∀ q₂ ∈ B, q₁ % p = q₂ % p) :
    let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization p
    let R : Finset ℕ := phi3RecordSet p B
    let t_B : ℕ := R.card
    let V_B : ℕ := ∑ q ∈ B, v q
    let V_rec : ℕ := ∑ q ∈ R, v q
    t_B * (t_B + 1) ≤ 2 * V_rec ∧
    t_B * (t_B + 1) ≤ 2 * V_B ∧
    t_B ≤ B.card ∧ t_B ≤ V_rec ∧ V_rec ≤ V_B ∧
    2 ^ (B.card - t_B) * (∏ w ∈ B.image v, ((B.filter (fun q ↦ v q = w)).card - 1).factorial) *
        p ^ (V_B - V_rec) ≤ ∏ q ∈ B \ R, q := by
  classical
  intro v R t_B V_B V_rec
  have hR_sub : R ⊆ B := Finset.filter_subset _ _
  have ht_le_card : t_B ≤ B.card := Finset.card_le_card hR_sub
  have hVrec_le : V_rec ≤ V_B := Finset.sum_le_sum_of_subset hR_sub
  have ht_le_Vrec : t_B ≤ V_rec := by
    dsimp only [t_B, V_rec]
    calc R.card = ∑ _q ∈ R, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ q ∈ R, v q := Finset.sum_le_sum fun q hq ↦ hval q (hR_sub hq)
  have hv_inj_R : Set.InjOn v (R : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · have h := (Finset.mem_filter.mp hq₂).2 q₁ (hR_sub hq₁) hlt; change v q₁ < v q₂ at h; omega
    · rfl
    · have h := (Finset.mem_filter.mp hq₁).2 q₂ (hR_sub hq₂) hgt; change v q₂ < v q₁ at h; omega
  have htri_rec : t_B * (t_B + 1) ≤ 2 * V_rec := by
    have hcard_img : (R.image v).card = t_B := Finset.card_image_of_injOn hv_inj_R
    have hsum_img : ∑ w ∈ R.image v, w = V_rec := Finset.sum_image fun a ha b hb h ↦ hv_inj_R ha hb h
    have hpos_img : ∀ w ∈ R.image v, 1 ≤ w := by
      intro w hw; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw; exact hval q (hR_sub hq)
    have htri := sum_pos_finset_ge_tri_lbrtsk (R.image v) hpos_img
    rwa [hcard_img, hsum_img] at htri
  have htri_B : t_B * (t_B + 1) ≤ 2 * V_B := le_trans htri_rec (Nat.mul_le_mul_left 2 hVrec_le)
  have hprod_bound : ∀ (k : ℕ) (B : Finset ℕ), B.card = k →
      (∀ q ∈ B, Odd q) →
      (∀ q ∈ B, 1 ≤ (q ^ 2 + q + 1).factorization p) →
      (∀ q₁ ∈ B, ∀ q₂ ∈ B, q₁ % p = q₂ % p) →
      2 ^ (B.card - (phi3RecordSet p B).card) *
        (∏ w ∈ B.image v, ((B.filter (fun q ↦ v q = w)).card - 1).factorial) *
        p ^ ((∑ q ∈ B, v q) - (∑ q ∈ phi3RecordSet p B, v q)) ≤
        ∏ q ∈ B \ phi3RecordSet p B, q := by
    intro k
    induction k with
    | zero =>
      intro B h0 _ _ _
      rw [Finset.card_eq_zero.mp h0]
      simp only [phi3RecordSet, Finset.filter_empty, Finset.card_empty, Nat.sub_self, pow_zero,
        Finset.image_empty, Finset.prod_empty, Finset.sum_empty, mul_one, Finset.sdiff_empty, le_refl]
    | succ k ih =>
      intro B hcard hoddB hvalB hsameB
      have hne : B.Nonempty := Finset.card_pos.mp (by omega)
      set qmax := B.max' hne
      have hqmax_mem : qmax ∈ B := Finset.max'_mem B hne
      set B' := B.erase qmax
      have hB'_card : B'.card = k := by rw [Finset.card_erase_of_mem hqmax_mem, hcard]; omega
      have hB'_sub : B' ⊆ B := Finset.erase_subset qmax B
      have hih := ih B' hB'_card (fun q hq ↦ hoddB q (hB'_sub hq))
        (fun q hq ↦ hvalB q (hB'_sub hq))
        (fun q₁ hq₁ q₂ hq₂ ↦ hsameB q₁ (hB'_sub hq₁) q₂ (hB'_sub hq₂))
      have hlt_qmax : ∀ q ∈ B', q < qmax := fun q hq ↦
        lt_of_le_of_ne (Finset.le_max' B q (hB'_sub hq)) (Finset.ne_of_mem_erase hq)
      have hrec_iff : ∀ q ∈ B', q ∈ phi3RecordSet p B ↔ q ∈ phi3RecordSet p B' := fun q hq ↦ by
        simp only [phi3RecordSet, Finset.mem_filter]
        refine ⟨fun ⟨_, h⟩ ↦ ⟨hq, fun q' hq' hlt ↦ h q' (hB'_sub hq') hlt⟩,
          fun ⟨_, h⟩ ↦ ⟨hB'_sub hq, fun q' hq' hlt ↦ ?_⟩⟩
        have hq'ne : q' ≠ qmax := by have := hlt_qmax q hq; omega
        exact h q' (Finset.mem_erase.mpr ⟨hq'ne, hq'⟩) hlt
      have hsum_B : ∑ q ∈ B, v q = v qmax + ∑ q ∈ B', v q := (Finset.add_sum_erase B v hqmax_mem).symm
      have hR'_sub : phi3RecordSet p B' ⊆ B' := Finset.filter_subset _ _
      have hR'_card_le : (phi3RecordSet p B').card ≤ B'.card := Finset.card_le_card hR'_sub
      have hR'_sum_le : ∑ q ∈ phi3RecordSet p B', v q ≤ ∑ q ∈ B', v q :=
        Finset.sum_le_sum_of_subset hR'_sub
      have hfil_ne : ∀ w, w ≠ v qmax →
          (B.filter (fun q ↦ v q = w)).card = (B'.filter (fun q ↦ v q = w)).card := fun w hw ↦ by
        congr 1; ext q; simp only [Finset.mem_filter, B', Finset.mem_erase]
        exact ⟨fun ⟨hqB, hqw⟩ ↦ ⟨⟨fun h ↦ hw (hqw ▸ h ▸ rfl), hqB⟩, hqw⟩,
          fun ⟨⟨_, hqB⟩, hqw⟩ ↦ ⟨hqB, hqw⟩⟩
      set c := (B'.filter (fun q ↦ v q = v qmax)).card
      have hfil_eq : (B.filter (fun q ↦ v q = v qmax)).card = c + 1 := by
        have heq : B.filter (fun q ↦ v q = v qmax) = insert qmax (B'.filter (fun q ↦ v q = v qmax)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert, B', Finset.mem_erase]
          constructor
          · rintro ⟨hqB, hqv⟩; by_cases h : q = qmax
            · exact Or.inl h
            · exact Or.inr ⟨⟨h, hqB⟩, hqv⟩
          · rintro (rfl | ⟨⟨_, hqB⟩, hqv⟩)
            · exact ⟨hqmax_mem, rfl⟩
            · exact ⟨hqB, hqv⟩
        rw [heq, Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase qmax B (Finset.mem_filter.mp h).1)]
      have hfac_prod :
          ∏ w ∈ B.image v, ((B.filter (fun q ↦ v q = w)).card - 1).factorial =
          max 1 c * ∏ w ∈ B'.image v, ((B'.filter (fun q ↦ v q = w)).card - 1).factorial := by
        have himg : B.image v = insert (v qmax) (B'.image v) := by
          conv_lhs => rw [← Finset.insert_erase hqmax_mem]
          exact Finset.image_insert v qmax B'
        by_cases hmem : v qmax ∈ B'.image v
        · have himg_eq : B.image v = B'.image v := by rw [himg, Finset.insert_eq_of_mem hmem]
          have hc1 : 1 ≤ c := by
            obtain ⟨q₀, hq₀, hv₀⟩ := Finset.mem_image.mp hmem
            exact Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, hv₀⟩⟩
          rw [himg_eq, ← Finset.mul_prod_erase (B'.image v) _ hmem,
            ← Finset.mul_prod_erase (B'.image v) _ hmem, hfil_eq, Nat.add_sub_cancel, max_eq_right hc1]
          have hrest :
              ∏ w ∈ (B'.image v).erase (v qmax), ((B.filter (fun q ↦ v q = w)).card - 1).factorial =
              ∏ w ∈ (B'.image v).erase (v qmax), ((B'.filter (fun q ↦ v q = w)).card - 1).factorial :=
            Finset.prod_congr rfl fun w hw ↦ by rw [hfil_ne w (Finset.ne_of_mem_erase hw)]
          rw [hrest, ← mul_assoc, Nat.mul_factorial_pred (by omega)]
        · have hc0 : c = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
            fun q hq hvq ↦ hmem (Finset.mem_image.mpr ⟨q, hq, hvq⟩))
          rw [himg, Finset.prod_insert hmem, hfil_eq, hc0, zero_add, Nat.sub_self,
            Nat.factorial_zero, show max 1 0 = 1 by decide, one_mul, one_mul]
          exact Finset.prod_congr rfl fun w hw ↦ by rw [hfil_ne w (fun h ↦ hmem (h ▸ hw))]
      by_cases hrec : qmax ∈ phi3RecordSet p B
      · -- Subcase A: `qmax` is a record (`∀ q' ∈ B', v q' < v qmax`).
        have hR_eq : phi3RecordSet p B = insert qmax (phi3RecordSet p B') := by
          ext q; simp only [Finset.mem_insert]
          constructor
          · intro hq
            by_cases h : q = qmax
            · exact Or.inl h
            · exact Or.inr ((hrec_iff q (Finset.mem_erase.mpr ⟨h, (Finset.mem_filter.mp hq).1⟩)).mp hq)
          · rintro (rfl | hq)
            · exact hrec
            · exact (hrec_iff q (hR'_sub hq)).mpr hq
        have hqmax_not_R' : qmax ∉ phi3RecordSet p B' := fun h ↦ Finset.notMem_erase qmax B (hR'_sub h)
        have hR_card : (phi3RecordSet p B).card = (phi3RecordSet p B').card + 1 := by
          rw [hR_eq, Finset.card_insert_of_notMem hqmax_not_R']
        have hR_sum : ∑ q ∈ phi3RecordSet p B, v q = v qmax + ∑ q ∈ phi3RecordSet p B', v q := by
          rw [hR_eq, Finset.sum_insert hqmax_not_R']
        have hsdiff_eq : B \ phi3RecordSet p B = B' \ phi3RecordSet p B' := by
          ext q; simp only [Finset.mem_sdiff, hR_eq, Finset.mem_insert, B', Finset.mem_erase]
          tauto
        have hc0 : c = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q hq hvq ↦ by
          have hlt := (Finset.mem_filter.mp hrec).2 q (hB'_sub hq) (hlt_qmax q hq)
          change v q < v qmax at hlt; omega)
        rw [hR_card, hcard, ← hB'_card, Nat.add_sub_add_right, hfac_prod, hc0,
          show max 1 0 = 1 by decide, one_mul, hsum_B, hR_sum, Nat.add_sub_add_left, hsdiff_eq]
        exact hih
      · -- Subcase B: `qmax` is NOT a record (`∃ q₀ ∈ B', v qmax ≤ v q₀`).
        have hR_eq : phi3RecordSet p B = phi3RecordSet p B' := by
          ext q; constructor
          · intro hq
            have hne_q : q ≠ qmax := fun h ↦ hrec (h ▸ hq)
            exact (hrec_iff q (Finset.mem_erase.mpr ⟨hne_q, (Finset.mem_filter.mp hq).1⟩)).mp hq
          · intro hq; exact (hrec_iff q (hR'_sub hq)).mpr hq
        have hsdiff_eq : B \ phi3RecordSet p B = insert qmax (B' \ phi3RecordSet p B') := by
          ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, hR_eq, B', Finset.mem_erase]
          constructor
          · rintro ⟨hqB, hqR⟩; by_cases h : q = qmax
            · exact Or.inl h
            · exact Or.inr ⟨⟨h, hqB⟩, hqR⟩
          · rintro (rfl | ⟨⟨_, hqB⟩, hqR⟩)
            · exact ⟨hqmax_mem, hR_eq ▸ hrec⟩
            · exact ⟨hqB, hqR⟩
        have hqmax_not_sd : qmax ∉ B' \ phi3RecordSet p B' := fun h ↦
          Finset.notMem_erase qmax B (Finset.mem_sdiff.mp h).1
        have hex_ge : ∃ q₀ ∈ B', v qmax ≤ v q₀ := by
          have hnot : ¬ ∀ q' ∈ B, q' < qmax → v q' < v qmax := fun h ↦
            hrec (Finset.mem_filter.mpr ⟨hqmax_mem, h⟩)
          push Not at hnot
          obtain ⟨q₀, hq₀B, hq₀lt, hle⟩ := hnot
          exact ⟨q₀, Finset.mem_erase.mpr ⟨hq₀lt.ne, hq₀B⟩, hle⟩
        set C := B'.filter (fun q ↦ v qmax ≤ v q)
        have hC_ge_f : max 1 c ≤ C.card := by
          apply max_le
          · obtain ⟨q₀, hq₀, hle⟩ := hex_ge
            exact Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, hle⟩⟩
          · exact Finset.card_le_card fun q hq ↦ by
              have := Finset.mem_filter.mp hq; exact Finset.mem_filter.mpr ⟨this.1, this.2.ge⟩
        set D := insert qmax C
        have hqmax_not_C : qmax ∉ C := fun h ↦ Finset.notMem_erase qmax B (Finset.mem_filter.mp h).1
        have hD_card : D.card = C.card + 1 := Finset.card_insert_of_notMem hqmax_not_C
        have hD_ne : D.Nonempty := ⟨qmax, Finset.mem_insert_self qmax C⟩
        have hD_sub : D ⊆ B :=
          Finset.insert_subset hqmax_mem (Finset.Subset.trans (Finset.filter_subset _ _) hB'_sub)
        have hD_max : D.max' hD_ne = qmax := le_antisymm
          (Finset.max'_le D hD_ne qmax fun q hq ↦ Finset.le_max' B q (hD_sub hq))
          (Finset.le_max' D qmax (Finset.mem_insert_self qmax C))
        have hD_ge1 : ∀ q ∈ D, 1 ≤ q := fun q hq ↦ by obtain ⟨t, ht⟩ := hoddB q (hD_sub hq); omega
        have hD_sp : ∀ q₁ ∈ D, ∀ q₂ ∈ D, q₁ < q₂ → q₁ + 2 * p ^ v qmax ≤ q₂ := by
          intro q₁ hq₁ q₂ hq₂ hlt
          have hv1 : v qmax ≤ v q₁ := by
            rcases Finset.mem_insert.mp hq₁ with rfl | hC1
            · exact le_rfl
            · exact (Finset.mem_filter.mp hC1).2
          have hv2 : v qmax ≤ v q₂ := by
            rcases Finset.mem_insert.mp hq₂ with rfl | hC2
            · exact le_rfl
            · exact (Finset.mem_filter.mp hC2).2
          have hdvd := same_branch_two_pow_dvd_sub hp hp5 (hoddB q₁ (hD_sub hq₁)) (hoddB q₂ (hD_sub hq₂))
            hlt.le (hsameB q₁ (hD_sub hq₁) q₂ (hD_sub hq₂))
            (Nat.ordProj_dvd _ p) (Nat.ordProj_dvd _ p)
          have hdvd' : 2 * p ^ v qmax ∣ q₂ - q₁ :=
            dvd_trans (Nat.mul_dvd_mul_left 2 (pow_dvd_pow p (le_min hv1 hv2))) hdvd
          have := Nat.le_of_dvd (by omega) hdvd'; omega
        have hqmax_lb : 1 + C.card * (2 * p ^ v qmax) ≤ qmax := by
          have h := finset_spaced_max_ge_lbrtsk C.card D hD_ne hD_card hD_ge1 hD_sp
          rwa [hD_max] at h
        have hstep_le : 2 * max 1 c * p ^ v qmax ≤ qmax := by
          have hmul : max 1 c * (2 * p ^ v qmax) ≤ C.card * (2 * p ^ v qmax) :=
            Nat.mul_le_mul_right _ hC_ge_f
          calc 2 * max 1 c * p ^ v qmax = max 1 c * (2 * p ^ v qmax) := by ring
            _ ≤ C.card * (2 * p ^ v qmax) := hmul
            _ ≤ qmax := by omega
        rw [hsdiff_eq, hR_eq, Finset.prod_insert hqmax_not_sd, hcard, ← hB'_card,
          show B'.card + 1 - (phi3RecordSet p B').card = (B'.card - (phi3RecordSet p B').card) + 1 by omega,
          pow_succ, hfac_prod, hsum_B,
          show v qmax + ∑ q ∈ B', v q - ∑ q ∈ phi3RecordSet p B', v q =
            ((∑ q ∈ B', v q) - ∑ q ∈ phi3RecordSet p B', v q) + v qmax by omega,
          pow_add]
        calc 2 ^ (B'.card - (phi3RecordSet p B').card) * 2 *
              (max 1 c * ∏ w ∈ B'.image v, ((B'.filter (fun q ↦ v q = w)).card - 1).factorial) *
              (p ^ ((∑ q ∈ B', v q) - ∑ q ∈ phi3RecordSet p B', v q) * p ^ v qmax)
            = (2 * max 1 c * p ^ v qmax) *
              (2 ^ (B'.card - (phi3RecordSet p B').card) *
                (∏ w ∈ B'.image v, ((B'.filter (fun q ↦ v q = w)).card - 1).factorial) *
                p ^ ((∑ q ∈ B', v q) - ∑ q ∈ phi3RecordSet p B', v q)) := by ring
          _ ≤ qmax * ∏ q ∈ B' \ phi3RecordSet p B', q := Nat.mul_le_mul hstep_le hih
  exact ⟨htri_rec, htri_B, ht_le_card, ht_le_Vrec, hVrec_le, hprod_bound B.card B rfl hodd hval hsame⟩

private theorem two_branch_record_telescoping_pure_nat_lbrtsk {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (A : Finset ℕ) (hA : A ⊆ eulerPreimagesSqfreeS P) :
    let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
    let R_A : Finset ℕ :=
      phi3RecordSet P.p (phi3BranchLo P.p A) ∪ phi3RecordSet P.p (phi3BranchHi P.p A)
    let t_A : ℕ := R_A.card
    let V_A : ℕ := eulerPreimagesValSum P A
    let V_rec : ℕ := ∑ q ∈ R_A, v q
    let F_A : ℕ := ∏ w ∈ A.image v, (((A.filter (fun q ↦ v q = w)).card - 2) / 2).factorial ^ 2
    R_A ⊆ A ∧
    t_A ≤ A.card ∧ t_A ≤ V_rec ∧ V_rec ≤ V_A ∧
    t_A ^ 2 + 2 * t_A ≤ 4 * V_A ∧
    2 ^ (A.card - t_A) * F_A * P.p ^ (V_A - V_rec) ≤ ∏ q ∈ A \ R_A, q := by
  classical
  intro v R_A t_A V_A V_rec F_A
  have hp5 := p_ge_five_lbrtsk P
  have hodd_A : ∀ q ∈ A, Odd q := fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hA hq)).2.1
  have hdvd_A : ∀ q ∈ A, P.p ∣ q ^ 2 + q + 1 :=
    fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hA hq)).2.2.2.2.2.1
  have hval_A : ∀ q ∈ A, 1 ≤ v q := fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hA hq)).2.2.2.2.2.2
  set B_lo := phi3BranchLo P.p A
  set B_hi := phi3BranchHi P.p A
  set R_lo := phi3RecordSet P.p B_lo
  set R_hi := phi3RecordSet P.p B_hi
  obtain ⟨hsame_lo, hsame_hi, hdisj, hunion⟩ := branch_same_mod_lbrtsk P.hp_prime hp5 A hdvd_A
  have hlo_sub : B_lo ⊆ A := Finset.filter_subset _ _
  have hhi_sub : B_hi ⊆ A := Finset.filter_subset _ _
  have hRlo_sub : R_lo ⊆ B_lo := Finset.filter_subset _ _
  have hRhi_sub : R_hi ⊆ B_hi := Finset.filter_subset _ _
  have hRA_sub : R_A ⊆ A := Finset.union_subset (Finset.Subset.trans hRlo_sub hlo_sub)
    (Finset.Subset.trans hRhi_sub hhi_sub)
  have hdisj_R : Disjoint R_lo R_hi := Disjoint.mono hRlo_sub hRhi_sub hdisj
  have ht_split : R_lo.card + R_hi.card = t_A := (Finset.card_union_of_disjoint hdisj_R).symm
  have hcard_split : B_lo.card + B_hi.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hVA_eq : V_A = ∑ q ∈ A, v q := (sqfreeS_val_sum_eq_lbrtsk P A hA).2.2.1
  have hV_split : (∑ q ∈ B_lo, v q) + (∑ q ∈ B_hi, v q) = V_A := by
    rw [hVA_eq, ← Finset.sum_union hdisj, hunion]
  have hVrec_split : (∑ q ∈ R_lo, v q) + (∑ q ∈ R_hi, v q) = V_rec :=
    (Finset.sum_union hdisj_R).symm
  have hsb_lo := single_branch_record_telescoping_pure_nat P.hp_prime hp5 B_lo
    (fun q hq ↦ hodd_A q (hlo_sub hq)) (fun q hq ↦ hval_A q (hlo_sub hq)) hsame_lo
  have hsb_hi := single_branch_record_telescoping_pure_nat P.hp_prime hp5 B_hi
    (fun q hq ↦ hodd_A q (hhi_sub hq)) (fun q hq ↦ hval_A q (hhi_sub hq)) hsame_hi
  dsimp only at hsb_lo hsb_hi
  obtain ⟨_, htri_lo, hclo, htvlo, hvrlo, hprod_lo⟩ := hsb_lo
  obtain ⟨_, htri_hi, hchi, htvhi, hvrhi, hprod_hi⟩ := hsb_hi
  change R_lo.card * (R_lo.card + 1) ≤ 2 * ∑ q ∈ B_lo, v q at htri_lo
  change R_hi.card * (R_hi.card + 1) ≤ 2 * ∑ q ∈ B_hi, v q at htri_hi
  change R_lo.card ≤ B_lo.card at hclo
  change R_hi.card ≤ B_hi.card at hchi
  change R_lo.card ≤ ∑ q ∈ R_lo, v q at htvlo
  change R_hi.card ≤ ∑ q ∈ R_hi, v q at htvhi
  change ∑ q ∈ R_lo, v q ≤ ∑ q ∈ B_lo, v q at hvrlo
  change ∑ q ∈ R_hi, v q ≤ ∑ q ∈ B_hi, v q at hvrhi
  have ht_quad : t_A ^ 2 + 2 * t_A ≤ 4 * V_A := by
    have hsq : t_A ^ 2 ≤ 2 * (R_lo.card ^ 2 + R_hi.card ^ 2) := by
      rw [← ht_split]
      have h1 : 0 ≤ ((R_lo.card : ℤ) - (R_hi.card : ℤ)) ^ 2 := sq_nonneg _
      zify; nlinarith only [h1]
    have hlo' : R_lo.card ^ 2 + R_lo.card ≤ 2 * ∑ q ∈ B_lo, v q := by
      have : R_lo.card * (R_lo.card + 1) = R_lo.card ^ 2 + R_lo.card := by ring
      omega
    have hhi' : R_hi.card ^ 2 + R_hi.card ≤ 2 * ∑ q ∈ B_hi, v q := by
      have : R_hi.card * (R_hi.card + 1) = R_hi.card ^ 2 + R_hi.card := by ring
      omega
    omega
  have hF_le : F_A ≤
      (∏ w ∈ B_lo.image v, ((B_lo.filter (fun q ↦ v q = w)).card - 1).factorial) *
      (∏ w ∈ B_hi.image v, ((B_hi.filter (fun q ↦ v q = w)).card - 1).factorial) := by
    have hlo_ext :
        ∏ w ∈ B_lo.image v, ((B_lo.filter (fun q ↦ v q = w)).card - 1).factorial =
        ∏ w ∈ A.image v, ((B_lo.filter (fun q ↦ v q = w)).card - 1).factorial := by
      refine Finset.prod_subset (Finset.image_subset_image hlo_sub) fun w _ hw ↦ ?_
      have h0 : (B_lo.filter (fun q ↦ v q = w)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q hq hvq ↦
          hw (Finset.mem_image.mpr ⟨q, hq, hvq⟩))
      rw [h0]; rfl
    have hhi_ext :
        ∏ w ∈ B_hi.image v, ((B_hi.filter (fun q ↦ v q = w)).card - 1).factorial =
        ∏ w ∈ A.image v, ((B_hi.filter (fun q ↦ v q = w)).card - 1).factorial := by
      refine Finset.prod_subset (Finset.image_subset_image hhi_sub) fun w _ hw ↦ ?_
      have h0 : (B_hi.filter (fun q ↦ v q = w)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q hq hvq ↦
          hw (Finset.mem_image.mpr ⟨q, hq, hvq⟩))
      rw [h0]; rfl
    rw [hlo_ext, hhi_ext, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun w _ ↦ ?_
    set r1 := (B_lo.filter (fun q ↦ v q = w)).card
    set r2 := (B_hi.filter (fun q ↦ v q = w)).card
    set rA := (A.filter (fun q ↦ v q = w)).card
    have hr_sum : r1 + r2 = rA := by
      have hd : Disjoint (B_lo.filter (fun q ↦ v q = w)) (B_hi.filter (fun q ↦ v q = w)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
      rw [← Finset.card_union_of_disjoint hd, ← Finset.filter_union, hunion]
    by_cases hr1 : r1 = 0
    · rw [hr1, Nat.zero_sub, Nat.factorial_zero, one_mul, ← hr_sum, hr1, zero_add]
      have h0 := sq_half_add_factorial_le_mul_factorial_lbrtsk 0 (r2 - 2)
      rw [zero_add, Nat.factorial_zero, one_mul] at h0
      exact le_trans h0 (Nat.factorial_le (by omega))
    · by_cases hr2 : r2 = 0
      · rw [hr2, Nat.zero_sub, Nat.factorial_zero, mul_one, ← hr_sum, hr2, add_zero]
        have h0 := sq_half_add_factorial_le_mul_factorial_lbrtsk 0 (r1 - 2)
        rw [zero_add, Nat.factorial_zero, one_mul] at h0
        exact le_trans h0 (Nat.factorial_le (by omega))
      · have heq : (r1 - 1) + (r2 - 1) = rA - 2 := by omega
        rw [← heq]
        exact sq_half_add_factorial_le_mul_factorial_lbrtsk (r1 - 1) (r2 - 1)
  have hsdiff_union : (B_lo \ R_lo) ∪ (B_hi \ R_hi) = A \ R_A := by
    ext q; simp only [Finset.mem_union, Finset.mem_sdiff, R_A]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨hlo_sub h1, fun h ↦ h.elim h2 fun hhi' ↦ Finset.disjoint_left.mp hdisj h1 (hRhi_sub hhi')⟩
      · exact ⟨hhi_sub h1, fun h ↦ h.elim (fun hlo' ↦ Finset.disjoint_right.mp hdisj h1 (hRlo_sub hlo')) h2⟩
    · rintro ⟨hqA, hqnot⟩
      rcases Finset.mem_union.mp (hunion.symm ▸ hqA) with hlo | hhi
      · exact Or.inl ⟨hlo, fun h ↦ hqnot (Or.inl h)⟩
      · exact Or.inr ⟨hhi, fun h ↦ hqnot (Or.inr h)⟩
  have hsdiff_disj : Disjoint (B_lo \ R_lo) (B_hi \ R_hi) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
  have hprod_sdiff : (∏ q ∈ B_lo \ R_lo, q) * (∏ q ∈ B_hi \ R_hi, q) = ∏ q ∈ A \ R_A, q := by
    rw [← Finset.prod_union hsdiff_disj, hsdiff_union]
  have hmul := Nat.mul_le_mul hprod_lo hprod_hi
  rw [hprod_sdiff] at hmul
  have hmain : 2 ^ (A.card - t_A) * F_A * P.p ^ (V_A - V_rec) ≤ ∏ q ∈ A \ R_A, q := by
    refine le_trans ?_ hmul
    have h2eq : 2 ^ (A.card - t_A) = 2 ^ (B_lo.card - R_lo.card) * 2 ^ (B_hi.card - R_hi.card) := by
      rw [← pow_add]; congr 1; omega
    have hpeq : P.p ^ (V_A - V_rec) =
        P.p ^ ((∑ q ∈ B_lo, v q) - ∑ q ∈ R_lo, v q) *
        P.p ^ ((∑ q ∈ B_hi, v q) - ∑ q ∈ R_hi, v q) := by
      rw [← pow_add]; congr 1; omega
    calc 2 ^ (A.card - t_A) * F_A * P.p ^ (V_A - V_rec)
        ≤ 2 ^ (A.card - t_A) *
            ((∏ w ∈ B_lo.image v, ((B_lo.filter (fun q ↦ v q = w)).card - 1).factorial) *
             (∏ w ∈ B_hi.image v, ((B_hi.filter (fun q ↦ v q = w)).card - 1).factorial)) *
            P.p ^ (V_A - V_rec) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF_le)
      _ = (2 ^ (B_lo.card - R_lo.card) *
            (∏ w ∈ B_lo.image v, ((B_lo.filter (fun q ↦ v q = w)).card - 1).factorial) *
            P.p ^ ((∑ q ∈ B_lo, v q) - ∑ q ∈ R_lo, v q)) *
          (2 ^ (B_hi.card - R_hi.card) *
            (∏ w ∈ B_hi.image v, ((B_hi.filter (fun q ↦ v q = w)).card - 1).factorial) *
            P.p ^ ((∑ q ∈ B_hi, v q) - ∑ q ∈ R_hi, v q)) := by rw [h2eq, hpeq]; ring
  exact ⟨hRA_sub, by omega, by omega, by omega, ht_quad, hmain⟩

/-- **Block 2 — Thm 2.3 (Master Record-Telescoping *abc* Inequality, `0` `Poly`, `0` `JRB`)**:
Under `EffectiveABCConjectureStmt K`, for every `1 ≤ N` and every subset `A ⊆ eulerPreimagesSqfreeS P`:
with `R_A = phi3RecordSet P.p (phi3BranchLo P.p A) ∪ phi3RecordSet P.p (phi3BranchHi P.p A)`,
`t_A = R_A.card`, `V_A = eulerPreimagesValSum P A`,
`F_A = ∏ w ∈ A.image v, (((A.filter (v · = w)).card - 2) / 2)! ^ 2`, and
`C_N = 6 * K (1 / N) ^ N * (7 / 2) ^ (N + 1)`:
`t_A ≤ A.card`, `t_A ≤ V_A`, `t_A ^ 2 + 2 * t_A ≤ 4 * V_A`, and
`((2 ^ (A.card - t_A) * F_A : ℕ) : ℝ) ^ (N + 3) * (P.p : ℝ) ^ ((N + 1) * (V_A - t_A)) ≤ C_N ^ t_A * (∏ q ∈ A, (q : ℝ)) ^ (N + 3)`. -/
theorem record_telescoping_abc_master (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {N n : ℕ} (hN1 : 1 ≤ N) (hodd : Odd n) (P : OddPerfectParams n)
    (A : Finset ℕ) (hA : A ⊆ eulerPreimagesSqfreeS P) :
    let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
    let R_A : Finset ℕ :=
      phi3RecordSet P.p (phi3BranchLo P.p A) ∪ phi3RecordSet P.p (phi3BranchHi P.p A)
    let t_A : ℕ := R_A.card
    let V_A : ℕ := eulerPreimagesValSum P A
    let F_A : ℕ := ∏ w ∈ A.image v, (((A.filter (fun q ↦ v q = w)).card - 2) / 2).factorial ^ 2
    let C_N : ℝ := 6 * K (1 / (N : ℝ)) ^ N * ((7 : ℝ) / 2) ^ (N + 1)
    t_A ≤ A.card ∧ t_A ≤ V_A ∧ t_A ^ 2 + 2 * t_A ≤ 4 * V_A ∧
    ((2 ^ (A.card - t_A) * F_A : ℕ) : ℝ) ^ (N + 3) * (P.p : ℝ) ^ ((N + 1) * (V_A - t_A)) ≤
      C_N ^ t_A * (∏ q ∈ A, (q : ℝ)) ^ (N + 3) := by
  classical
  intro v R_A t_A V_A F_A C_N
  have hp5 := p_ge_five_lbrtsk P
  obtain ⟨hRA_sub, ht_card, ht_Vrec, hVrec_VA, ht_quad, hnonrec_nat⟩ :=
    two_branch_record_telescoping_pure_nat_lbrtsk hodd P A hA
  set V_rec : ℕ := ∑ q ∈ R_A, v q
  have hnonrec_real : ((2 ^ (A.card - t_A) * F_A : ℕ) : ℝ) * (P.p : ℝ) ^ (V_A - V_rec) ≤
      ∏ q ∈ A \ R_A, (q : ℝ) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_prod]
    exact Nat.cast_le.mpr hnonrec_nat
  have hnonrec_pow : ((2 ^ (A.card - t_A) * F_A : ℕ) : ℝ) ^ (N + 3) *
      (P.p : ℝ) ^ ((N + 1) * (V_A - V_rec)) ≤ (∏ q ∈ A \ R_A, (q : ℝ)) ^ (N + 3) := by
    have hpow := pow_le_pow_left₀ (by positivity) hnonrec_real (N + 3)
    rw [mul_pow, ← pow_mul, mul_comm (V_A - V_rec) (N + 3)] at hpow
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp_ge1 (Nat.mul_le_mul_right _ (by omega : N + 1 ≤ N + 3))) (by positivity)) hpow
  have hrec_prod : (P.p : ℝ) ^ ((N + 1) * (V_rec - t_A)) ≤
      C_N ^ t_A * (∏ q ∈ R_A, (q : ℝ)) ^ (N + 3) := by
    have hterm : ∀ q ∈ R_A, (P.p : ℝ) ^ ((N + 1) * (v q - 1)) ≤ C_N * (q : ℝ) ^ (N + 3) := fun q hq ↦ by
      obtain ⟨_, _, hq3, _, _, _, hv1⟩ := sqfreeS_mem_props_lbrtsk hodd P (hA (hRA_sub hq))
      exact (single_prime_phi3_abc_lower K hABC hN1 P.hp_prime hp5 hq3 hv1).le
    have hprod := Finset.prod_le_prod₀ (fun q _ ↦ by positivity) hterm
    have hL : ∏ q ∈ R_A, (P.p : ℝ) ^ ((N + 1) * (v q - 1)) = (P.p : ℝ) ^ ((N + 1) * (V_rec - t_A)) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      congr 2
      have hsub : ∑ q ∈ R_A, (v q - 1) + t_A = V_rec := by
        calc ∑ q ∈ R_A, (v q - 1) + t_A
            = ∑ q ∈ R_A, (v q - 1) + ∑ _q ∈ R_A, 1 := by dsimp only [t_A]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ q ∈ R_A, ((v q - 1) + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ q ∈ R_A, v q := Finset.sum_congr rfl fun q hq ↦
                Nat.sub_add_cancel (sqfreeS_mem_props_lbrtsk hodd P (hA (hRA_sub hq))).2.2.2.2.2.2
      omega
    have hR : ∏ q ∈ R_A, (C_N * (q : ℝ) ^ (N + 3)) = C_N ^ t_A * (∏ q ∈ R_A, (q : ℝ)) ^ (N + 3) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
    rwa [hL, hR] at hprod
  have hmul := mul_le_mul hnonrec_pow hrec_prod (by positivity) (by positivity)
  have hL_eq :
      ((2 ^ (A.card - t_A) * F_A : ℕ) : ℝ) ^ (N + 3) * (P.p : ℝ) ^ ((N + 1) * (V_A - V_rec)) *
        (P.p : ℝ) ^ ((N + 1) * (V_rec - t_A)) =
      ((2 ^ (A.card - t_A) * F_A : ℕ) : ℝ) ^ (N + 3) * (P.p : ℝ) ^ ((N + 1) * (V_A - t_A)) := by
    change t_A ≤ V_rec at ht_Vrec
    change V_rec ≤ V_A at hVrec_VA
    rw [mul_assoc, ← pow_add, ← mul_add, show V_A - V_rec + (V_rec - t_A) = V_A - t_A by omega]
  have hR_eq :
      (∏ q ∈ A \ R_A, (q : ℝ)) ^ (N + 3) * (C_N ^ t_A * (∏ q ∈ R_A, (q : ℝ)) ^ (N + 3)) =
      C_N ^ t_A * (∏ q ∈ A, (q : ℝ)) ^ (N + 3) := by
    have hprod_A : (∏ q ∈ A \ R_A, (q : ℝ)) * (∏ q ∈ R_A, (q : ℝ)) = ∏ q ∈ A, (q : ℝ) := by
      rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hRA_sub]
    calc (∏ q ∈ A \ R_A, (q : ℝ)) ^ (N + 3) * (C_N ^ t_A * (∏ q ∈ R_A, (q : ℝ)) ^ (N + 3))
        = C_N ^ t_A * ((∏ q ∈ A \ R_A, (q : ℝ)) * (∏ q ∈ R_A, (q : ℝ))) ^ (N + 3) := by rw [mul_pow]; ring
      _ = C_N ^ t_A * (∏ q ∈ A, (q : ℝ)) ^ (N + 3) := by rw [hprod_A]
  rw [hL_eq, hR_eq] at hmul
  exact ⟨ht_card, le_trans ht_Vrec hVrec_VA, ht_quad, hmul⟩

private theorem pow_sub_le_factorial_lbrtsk (m x : ℕ) : m ^ (x - m) ≤ x.factorial := by
  by_cases h : x ≤ m
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]; exact Nat.factorial_pos x
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ x by omega)
    clear h
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => rw [pow_zero, add_zero]; exact Nat.factorial_pos m
    | succ d ih =>
      rw [pow_succ, ← add_assoc, Nat.factorial_succ]
      calc m ^ d * m ≤ (m + d).factorial * m := Nat.mul_le_mul_right m ih
        _ = m * (m + d).factorial := mul_comm _ _
        _ ≤ (m + d + 1) * (m + d).factorial := Nat.mul_le_mul_right _ (by omega)

/-- **Block 2 — Thm 2.4a (Unconditional Small-`p` Sublinear Cardinality Bound, `100% ℕ`/`ℝ`)**:
For every `P₀ ≥ 5` and `γ > 0`, there exists `α₁ : ℕ` such that every OPN with `P.p ≤ P₀` and
`α₁ ≤ P.α` satisfies `((eulerPreimagesSqfreeS P).card : ℝ) < γ * (P.α : ℝ)` (pure factorial
growth of `two_branch_record_telescoping_pure_nat_lbrtsk` vs `Q < P.p ^ P.α ≤ P₀ ^ P.α`,
zero `abc` needed!). -/
theorem lockB_small_p_card_sublinear_pure_nat (P₀ : ℕ) (hP₀ : 5 ≤ P₀) {γ : ℝ} (hγ : 0 < γ) :
    ∃ α₁ : ℕ, 5 ≤ α₁ ∧ ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
      P.p ≤ P₀ → α₁ ≤ P.α → ((eulerPreimagesSqfreeS P).card : ℝ) < γ * (P.α : ℝ) := by
  classical
  set s : ℕ := Nat.ceil (4 / γ) + 1
  set m : ℕ := P₀ ^ s
  set α₁ : ℕ := max 5 (Nat.ceil (16 * ((2 * m + 3 : ℕ) : ℝ) ^ 2 / γ ^ 2) + 1)
  have hα₁5 : 5 ≤ α₁ := le_max_left _ _
  refine ⟨α₁, hα₁5, fun n hodd P hp_le hα_ge ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  set S1 := eulerPreimagesSqfreeS P
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  set L := S1.image v
  set k_L := L.card
  obtain ⟨_, _, hVA_eq, hVA_le⟩ := sqfreeS_val_sum_eq_lbrtsk P S1 (Finset.Subset.refl _)
  have hpos_L : ∀ w ∈ L, 1 ≤ w := by
    intro w hw; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    exact (sqfreeS_mem_props_lbrtsk hodd P hq).2.2.2.2.2.2
  have hsum_L_le : ∑ w ∈ L, w ≤ P.α := by
    have hfib : ∑ q ∈ S1, v q = ∑ w ∈ L, ∑ q ∈ S1.filter (fun x ↦ v x = w), v q :=
      (Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem v hq) v).symm
    have hle1 : ∑ w ∈ L, w ≤ ∑ w ∈ L, ∑ q ∈ S1.filter (fun x ↦ v x = w), v q := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      obtain ⟨q₀, hq₀, hv₀⟩ := Finset.mem_image.mp hw
      have hmem : q₀ ∈ S1.filter (fun x ↦ v x = w) := Finset.mem_filter.mpr ⟨hq₀, hv₀⟩
      calc w = v q₀ := hv₀.symm
        _ ≤ ∑ q ∈ S1.filter (fun x ↦ v x = w), v q := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    have hsum_le : ∑ q ∈ S1, v q ≤ P.α := by rw [← hVA_eq]; exact hVA_le
    omega
  have hkL_sq : k_L ^ 2 ≤ 2 * P.α := by
    have htri := sum_pos_finset_ge_tri_lbrtsk L hpos_L
    change k_L * (k_L + 1) ≤ 2 * ∑ w ∈ L, w at htri
    have : k_L ^ 2 ≤ k_L * (k_L + 1) := by nlinarith
    omega
  have hcard_fib : S1.card = ∑ w ∈ L, (S1.filter (fun q ↦ v q = w)).card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := S1) (t := L) (g := v)
      (fun q hq ↦ Finset.mem_image_of_mem v hq) (fun _ ↦ (1 : ℕ))
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h.symm
  set F_A : ℕ := ∏ w ∈ L, (((S1.filter (fun q ↦ v q = w)).card - 2) / 2).factorial ^ 2
  have hF_lb : m ^ (S1.card - (2 * m + 3) * k_L) ≤ F_A := by
    have hsum_ge : S1.card - (2 * m + 3) * k_L ≤
        ∑ w ∈ L, ((S1.filter (fun q ↦ v q = w)).card - (2 * m + 3)) := by
      have hadd : S1.card ≤ (∑ w ∈ L, ((S1.filter (fun q ↦ v q = w)).card - (2 * m + 3))) +
          (2 * m + 3) * k_L := by
        rw [hcard_fib, show (2 * m + 3) * k_L = ∑ _w ∈ L, (2 * m + 3) by
          dsimp only [k_L]; simp only [Finset.sum_const, smul_eq_mul, mul_comm], ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun w _ ↦ by omega
      omega
    have hm1 : 1 ≤ m := Nat.one_le_pow s P₀ (by omega)
    calc m ^ (S1.card - (2 * m + 3) * k_L)
        ≤ m ^ (∑ w ∈ L, ((S1.filter (fun q ↦ v q = w)).card - (2 * m + 3))) :=
          Nat.pow_le_pow_right hm1 hsum_ge
      _ = ∏ w ∈ L, m ^ ((S1.filter (fun q ↦ v q = w)).card - (2 * m + 3)) :=
          (Finset.prod_pow_eq_pow_sum L _ _).symm
      _ ≤ F_A := by
          refine Finset.prod_le_prod fun w _ ↦ ?_
          set r := (S1.filter (fun q ↦ v q = w)).card
          have hexp : r - (2 * m + 3) ≤ 2 * ((r - 2) / 2 - m) := by omega
          calc m ^ (r - (2 * m + 3))
              ≤ m ^ (2 * ((r - 2) / 2 - m)) := Nat.pow_le_pow_right hm1 hexp
            _ = (m ^ ((r - 2) / 2 - m)) ^ 2 := by rw [mul_comm 2, pow_mul]
            _ ≤ ((r - 2) / 2).factorial ^ 2 := Nat.pow_le_pow_left (pow_sub_le_factorial_lbrtsk m _) 2
  have hF_ub : F_A < P₀ ^ P.α := by
    obtain ⟨hRA_sub, _, _, _, _, htel⟩ :=
      two_branch_record_telescoping_pure_nat_lbrtsk hodd P S1 (Finset.Subset.refl _)
    have hF_le_prod : F_A ≤ ∏ q ∈ S1 \ (phi3RecordSet P.p (phi3BranchLo P.p S1) ∪
        phi3RecordSet P.p (phi3BranchHi P.p S1)), q := by
      have h2pos : 1 ≤ 2 ^ (S1.card - (phi3RecordSet P.p (phi3BranchLo P.p S1) ∪
          phi3RecordSet P.p (phi3BranchHi P.p S1)).card) := Nat.one_le_pow _ _ (by decide)
      have hppos : 1 ≤ P.p ^ (eulerPreimagesValSum P S1 -
          ∑ q ∈ phi3RecordSet P.p (phi3BranchLo P.p S1) ∪ phi3RecordSet P.p (phi3BranchHi P.p S1), v q) :=
        Nat.one_le_pow _ _ P.hp_prime.one_le
      calc F_A = 1 * F_A * 1 := by ring
        _ ≤ 2 ^ (S1.card - (phi3RecordSet P.p (phi3BranchLo P.p S1) ∪
              phi3RecordSet P.p (phi3BranchHi P.p S1)).card) * F_A *
            P.p ^ (eulerPreimagesValSum P S1 -
              ∑ q ∈ phi3RecordSet P.p (phi3BranchLo P.p S1) ∪ phi3RecordSet P.p (phi3BranchHi P.p S1), v q) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right F_A h2pos) hppos
        _ ≤ _ := htel
    have hprod_le_Q : (∏ q ∈ S1 \ (phi3RecordSet P.p (phi3BranchLo P.p S1) ∪
        phi3RecordSet P.p (phi3BranchHi P.p S1)), q) ≤ ∏ q ∈ S1, q :=
      Nat.le_of_dvd (Finset.prod_pos fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).1.pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset)
    have hQ_lt : (∏ q ∈ S1, q) < P.p ^ P.α := by
      have hQ1 := sqfreeS_prod_mul_p_sq_sub_one_lt_pure_nat hodd P (le_trans hα₁5 hα_ge)
      have hp5 := p_ge_five_lbrtsk P
      have hp_lt_p2 : P.p ≤ P.p ^ 2 - 1 := by
        have : 25 ≤ P.p ^ 2 := by nlinarith
        zify [show 1 ≤ P.p ^ 2 by omega]; nlinarith
      refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
      calc P.p * ∏ q ∈ S1, q ≤ (P.p ^ 2 - 1) * ∏ q ∈ S1, q := Nat.mul_le_mul_right _ hp_lt_p2
        _ < P.p ^ (P.α + 1) := hQ1
        _ = P.p * P.p ^ P.α := by rw [pow_succ, mul_comm]
    calc F_A ≤ ∏ q ∈ S1, q := le_trans hF_le_prod hprod_le_Q
      _ < P.p ^ P.α := hQ_lt
      _ ≤ P₀ ^ P.α := Nat.pow_le_pow_left hp_le P.α
  have hsmall_k : (((2 * m + 3) * k_L : ℕ) : ℝ) < (γ / 2) * (P.α : ℝ) := by
    set M_r : ℝ := 16 * ((2 * m + 3 : ℕ) : ℝ) ^ 2 / γ ^ 2
    have hα_big : M_r < (P.α : ℝ) := by
      have h1 : M_r ≤ (Nat.ceil M_r : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil M_r + 1 ≤ P.α := le_trans (le_max_right 5 _) hα_ge
      have h3 : ((Nat.ceil M_r + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2
      rw [Nat.cast_add, Nat.cast_one] at h3; linarith
    have hsq_lt : (((2 * m + 3) * k_L : ℕ) : ℝ) ^ 2 < ((γ / 2) * (P.α : ℝ)) ^ 2 := by
      have hk_r : (k_L : ℝ) ^ 2 ≤ 2 * (P.α : ℝ) := by exact_mod_cast hkL_sq
      have h16 : 16 * ((2 * m + 3 : ℕ) : ℝ) ^ 2 < (P.α : ℝ) * γ ^ 2 :=
        (div_lt_iff₀ (show (0 : ℝ) < γ ^ 2 by positivity)).mp hα_big
      have hα_pos : (0 : ℝ) < (P.α : ℝ) := by
        have : 5 ≤ P.α := le_trans hα₁5 hα_ge; positivity
      push_cast
      calc ((2 * (m : ℝ) + 3) * (k_L : ℝ)) ^ 2
          = (2 * (m : ℝ) + 3) ^ 2 * (k_L : ℝ) ^ 2 := by ring
        _ ≤ (2 * (m : ℝ) + 3) ^ 2 * (2 * (P.α : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_r (by positivity)
        _ < ((P.α : ℝ) * γ ^ 2) * (P.α : ℝ) / 4 := by
            have hcast : ((2 * m + 3 : ℕ) : ℝ) = 2 * (m : ℝ) + 3 := by push_cast; ring
            rw [hcast] at h16; nlinarith
        _ = ((γ / 2) * (P.α : ℝ)) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hdiff_ge : (γ / 2) * (P.α : ℝ) ≤ ((S1.card - (2 * m + 3) * k_L : ℕ) : ℝ) := by
    have hle : (2 * m + 3) * k_L ≤ S1.card := by
      have : (((2 * m + 3) * k_L : ℕ) : ℝ) ≤ (S1.card : ℝ) := by linarith
      exact Nat.cast_le.mp this
    rw [Nat.cast_sub hle]; linarith
  have hs_gt : 4 / γ < (s : ℝ) := by
    have h1 : 4 / γ ≤ (Nat.ceil (4 / γ) : ℝ) := Nat.le_ceil _
    dsimp only [s]; push_cast; linarith
  have hs_mul : P.α ≤ s * (S1.card - (2 * m + 3) * k_L) := by
    have hreal : (P.α : ℝ) ≤ ((s * (S1.card - (2 * m + 3) * k_L) : ℕ) : ℝ) := by
      have h4 : 4 < (s : ℝ) * γ := (div_lt_iff₀ hγ).mp hs_gt
      have hα_nn : (0 : ℝ) ≤ (P.α : ℝ) := Nat.cast_nonneg _
      push_cast
      calc (P.α : ℝ) ≤ 2 * (P.α : ℝ) := by linarith
        _ = (4 / 2) * (P.α : ℝ) := by ring
        _ ≤ ((s : ℝ) * γ / 2) * (P.α : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hα_nn
        _ = (s : ℝ) * ((γ / 2) * (P.α : ℝ)) := by ring
        _ ≤ (s : ℝ) * ((S1.card - (2 * m + 3) * k_L : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hdiff_ge (Nat.cast_nonneg s)
    exact Nat.cast_le.mp hreal
  have hcontra : P₀ ^ P.α ≤ F_A := calc
    P₀ ^ P.α ≤ P₀ ^ (s * (S1.card - (2 * m + 3) * k_L)) := Nat.pow_le_pow_right (by omega) hs_mul
    _ = m ^ (S1.card - (2 * m + 3) * k_L) := by dsimp only [m]; rw [pow_mul]
    _ ≤ F_A := hF_lb
  omega

/-- **Block 2 — Thm 2.4b (Small-`p` Sublinear Cardinality Bound under `EffectiveABC`, `0` `Poly`)**:
Wrapper exposing `lockB_small_p_card_sublinear_pure_nat` in the Lock B `EffectiveABC` interface. -/
theorem lockB_small_p_card_sublinear_abc (_K : ℝ → ℝ) (_hABC : EffectiveABCConjectureStmt _K)
    (P₀ : ℕ) (hP₀ : 5 ≤ P₀) {γ : ℝ} (hγ : 0 < γ) :
    ∃ α₁ : ℕ, 5 ≤ α₁ ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.m < P.p ^ P.α → P.p ≤ P₀ → α₁ ≤ P.α →
      ((eulerPreimagesSqfreeS P).card : ℝ) < γ * (P.α : ℝ) := by
  obtain ⟨α₁, hα₁5, hbound⟩ := lockB_small_p_card_sublinear_pure_nat P₀ hP₀ hγ
  exact ⟨α₁, hα₁5, fun n hodd _ P _ hp_le hα_ge ↦ hbound n hodd P hp_le hα_ge⟩

/-! ### Block 3 — `EffectiveABC` Alone (0 `Poly`, 0 `JRB`): No-Length-2-Path & No-Length-`L`-Walk Kill -/

private theorem pow_five_gt_lbrtsk (k : ℕ) : k < 5 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem n_lt_p_pow_three_alpha_lbrtsk {n : ℕ} (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) : n < P.p ^ (3 * P.α) := by
  calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos _)
    _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring

private theorem prime_dvd_finset_prod_iff_lbrtsk {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, hr.not_dvd_one, Finset.notMem_empty, false_and, exists_false]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- **Block 3 — Thm 3.1 (0-`Poly` Annihilation of No-Length-2-Path Lock B OPNs, `α ≥ 401`)**:
Under `EffectiveABCConjectureStmt K` ALONE (ZERO `Poly`, ZERO `JRB`!), there exists `B : ℕ`
such that every Lock B OPN (`P.m < P.p ^ P.α`, `401 ≤ P.α`, `266 * P.α < 291 * V + 2352`)
whose cofactor graph on `eulerPreimagesSqfreeS P` has no directed path of length `2` satisfies
`n < B`. -/
theorem lockB_no_length_two_path_closed_zero_poly_abc (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.m < P.p ^ P.α → 401 ≤ P.α →
      266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 →
      (∀ q_a ∈ eulerPreimagesSqfreeS P, ∀ q_b ∈ eulerPreimagesSqfreeS P,
        ∀ q_c ∈ eulerPreimagesSqfreeS P,
        ¬ (q_a ∣ lockBCofactor P q_b ∧ q_b ∣ lockBCofactor P q_c)) →
      n < B := by
  classical
  have h10 := ten_lt_K_96_lbrtsk K hABC
  have hK_pos : 0 < K (1 / 96) := by linarith
  set L : ℕ := Nat.ceil (K (1 / 96)) + 1
  have hK_lt_L : K (1 / 96) < (L : ℝ) := by
    have h1 : K (1 / 96) ≤ (Nat.ceil (K (1 / 96)) : ℝ) := Nat.le_ceil _
    dsimp only [L]; push_cast; linarith
  have hL11 : 11 ≤ L := by
    have : (10 : ℝ) < (L : ℝ) := lt_trans h10 hK_lt_L
    have : 10 < L := Nat.cast_lt.mp this; omega
  set α_max : ℕ := 40000 * L ^ 2
  set B : ℕ := L ^ (156 * α_max + 198) + 1
  refine ⟨B, fun n hodd _ P hm_lt hα401 h266 hno_path ↦ ?_⟩
  have hp5 := p_ge_five_lbrtsk P
  set S1 := eulerPreimagesSqfreeS P
  set V := eulerPreimagesValSum P S1
  set Q := ∏ q ∈ S1, q
  set T_prod := ∏ q ∈ S1, lockBCofactor P q
  set S_in := S1.filter (fun q ↦ q ∣ T_prod)
  set S_out := S1.filter (fun q ↦ ¬ (q ∣ T_prod))
  set D_in := ∏ q ∈ S_in, q
  set V_in := eulerPreimagesValSum P S_in
  set V_out := eulerPreimagesValSum P S_out
  have hS1_ne : S1.Nonempty := by
    by_contra he
    have hempty : S1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hV0 : V = 0 := by dsimp only [V, eulerPreimagesValSum]; rw [hempty, Finset.sum_empty]
    omega
  have hdisj : Disjoint S_in S_out := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : S_in ∪ S_out = S1 := by
    ext q; simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ by by_cases hd : q ∣ T_prod <;> [exact Or.inl ⟨h, hd⟩; exact Or.inr ⟨h, hd⟩]⟩
  have hV_split : V_in + V_out = V := by
    dsimp only [V_in, V_out, V]; unfold eulerPreimagesValSum
    rw [← Finset.sum_union hdisj, hunion]
  have hV_le_α : V ≤ P.α := (sqfreeS_val_sum_eq_lbrtsk P S1 (Finset.Subset.refl _)).2.2.2
  have hob := (lockB_no_length_two_path_obstruction_pure_nat hodd P hm_lt hS1_ne hno_path).2.1
  change (P.p - 1) ^ 2 * P.p ^ V_out * Q ^ 4 * D_in < 8 * P.p ^ (2 * P.α + 2 * V + 2) at hob
  have h2_25 : 2 * P.p ^ V_out * Q ^ 4 * D_in < 25 * P.p ^ (2 * P.α + 2 * V) := by
    have h16 : 16 * P.p ^ 2 ≤ 25 * (P.p - 1) ^ 2 := by
      have h4 : 4 * P.p ≤ 5 * (P.p - 1) := by omega
      have hsq := Nat.pow_le_pow_left h4 2
      simpa only [mul_pow, show (4 : ℕ) ^ 2 = 16 by decide, show (5 : ℕ) ^ 2 = 25 by decide] using hsq
    refine Nat.lt_of_mul_lt_mul_right (a := 8 * P.p ^ 2) ?_
    calc 2 * P.p ^ V_out * Q ^ 4 * D_in * (8 * P.p ^ 2)
        = (16 * P.p ^ 2) * (P.p ^ V_out * Q ^ 4 * D_in) := by ring
      _ ≤ (25 * (P.p - 1) ^ 2) * (P.p ^ V_out * Q ^ 4 * D_in) := Nat.mul_le_mul_right _ h16
      _ = 25 * ((P.p - 1) ^ 2 * P.p ^ V_out * Q ^ 4 * D_in) := by ring
      _ < 25 * (8 * P.p ^ (2 * P.α + 2 * V + 2)) := Nat.mul_lt_mul_of_pos_left hob (by decide)
      _ = 25 * P.p ^ (2 * P.α + 2 * V) * (8 * P.p ^ 2) := by rw [pow_add]; ring
  have h2_25_r : (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (99 * V_out) * (Q : ℝ) ^ 396 * (D_in : ℝ) ^ 99 <
      (25 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V) := by
    have hcast : (2 : ℝ) * (P.p : ℝ) ^ V_out * (Q : ℝ) ^ 4 * (D_in : ℝ) <
        (25 : ℝ) * (P.p : ℝ) ^ (2 * P.α + 2 * V) := by exact_mod_cast h2_25
    have hpow := pow_lt_pow_left₀ hcast (by positivity) (by decide : 99 ≠ 0)
    have hL : ((2 : ℝ) * (P.p : ℝ) ^ V_out * (Q : ℝ) ^ 4 * (D_in : ℝ)) ^ 99 =
        (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (99 * V_out) * (Q : ℝ) ^ 396 * (D_in : ℝ) ^ 99 := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm V_out 99]
    have hR : ((25 : ℝ) * (P.p : ℝ) ^ (2 * P.α + 2 * V)) ^ 99 =
        (25 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V) := by
      rw [mul_pow, ← pow_mul, show (2 * P.α + 2 * V) * 99 = 198 * P.α + 198 * V by ring]
    rwa [hL, hR] at hpow
  -- Apply `record_telescoping_abc_master` at `N = 96` to `S1` and `S_in`.
  set C96 : ℝ := 6 * K (1 / 96) ^ 96 * ((7 : ℝ) / 2) ^ 97
  have hC96_lt : C96 < K (1 / 96) ^ 156 := C96_lt_K96_pow156_lbrtsk K hABC
  have hrt1 := record_telescoping_abc_master K hABC (N := 96) (by decide) hodd P S1 (Finset.Subset.refl _)
  have hrt2 := record_telescoping_abc_master K hABC (N := 96) (by decide) hodd P S_in (Finset.filter_subset _ _)
  dsimp only at hrt1 hrt2
  set t₁ := (phi3RecordSet P.p (phi3BranchLo P.p S1) ∪ phi3RecordSet P.p (phi3BranchHi P.p S1)).card
  set t₂ := (phi3RecordSet P.p (phi3BranchLo P.p S_in) ∪ phi3RecordSet P.p (phi3BranchHi P.p S_in)).card
  obtain ⟨_, ht1_V, ht1_q, htel1⟩ := hrt1
  obtain ⟨_, ht2_Vin, ht2_q, htel2⟩ := hrt2
  change t₁ ≤ V at ht1_V; change t₁ ^ 2 + 2 * t₁ ≤ 4 * V at ht1_q
  change t₂ ≤ V_in at ht2_Vin; change t₂ ^ 2 + 2 * t₂ ≤ 4 * V_in at ht2_q
  have hp_tel1 : (P.p : ℝ) ^ (97 * (V - t₁)) ≤ C96 ^ t₁ * (Q : ℝ) ^ 99 := by
    have hfac1 : (1 : ℝ) ≤ ((2 ^ (S1.card - t₁) *
        ∏ w ∈ S1.image (fun q ↦ (q ^ 2 + q + 1).factorization P.p),
          (((S1.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = w)).card - 2) / 2).factorial ^ 2 : ℕ) : ℝ) ^ 99 := by
      refine one_le_pow₀ ?_
      exact_mod_cast Nat.mul_pos (pow_pos (by decide) _)
        (Finset.prod_pos fun _ _ ↦ pow_pos (Nat.factorial_pos _) 2)
    have hQ_cast : (∏ q ∈ S1, (q : ℝ)) = (Q : ℝ) := by dsimp only [Q]; rw [Nat.cast_prod]
    have h96 : ((96 : ℕ) : ℝ) = 96 := by norm_num
    rw [hQ_cast, h96] at htel1
    calc (P.p : ℝ) ^ (97 * (V - t₁))
        = 1 * (P.p : ℝ) ^ (97 * (V - t₁)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hfac1 (by positivity)
      _ ≤ C96 ^ t₁ * (Q : ℝ) ^ 99 := htel1
  have hp_tel1_4 : (P.p : ℝ) ^ (388 * (V - t₁)) ≤ C96 ^ (4 * t₁) * (Q : ℝ) ^ 396 := by
    have h4 := pow_le_pow_left₀ (by positivity) hp_tel1 4
    rwa [← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
      show 97 * (V - t₁) * 4 = 388 * (V - t₁) by ring, mul_comm t₁ 4] at h4
  have hp_tel2 : (P.p : ℝ) ^ (97 * (V_in - t₂)) ≤ C96 ^ t₂ * (D_in : ℝ) ^ 99 := by
    have hfac1 : (1 : ℝ) ≤ ((2 ^ (S_in.card - t₂) *
        ∏ w ∈ S_in.image (fun q ↦ (q ^ 2 + q + 1).factorization P.p),
          (((S_in.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = w)).card - 2) / 2).factorial ^ 2 : ℕ) : ℝ) ^ 99 := by
      refine one_le_pow₀ ?_
      exact_mod_cast Nat.mul_pos (pow_pos (by decide) _)
        (Finset.prod_pos fun _ _ ↦ pow_pos (Nat.factorial_pos _) 2)
    have hD_cast : (∏ q ∈ S_in, (q : ℝ)) = (D_in : ℝ) := by dsimp only [D_in]; rw [Nat.cast_prod]
    have h96 : ((96 : ℕ) : ℝ) = 96 := by norm_num
    rw [hD_cast, h96] at htel2
    calc (P.p : ℝ) ^ (97 * (V_in - t₂))
        = 1 * (P.p : ℝ) ^ (97 * (V_in - t₂)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hfac1 (by positivity)
      _ ≤ C96 ^ t₂ * (D_in : ℝ) ^ 99 := htel2
  set T := 4 * t₁ + t₂
  have hT_sq : T ^ 2 ≤ 100 * P.α := by
    have h1 : t₁ ^ 2 ≤ 4 * P.α := by omega
    have h2 : t₂ ^ 2 ≤ 4 * P.α := by omega
    have h12 : t₁ * t₂ ≤ 4 * P.α := by
      have hsq : (t₁ * t₂) ^ 2 ≤ (4 * P.α) ^ 2 := by
        rw [mul_pow, sq (4 * P.α)]; exact Nat.mul_le_mul h1 h2
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
    calc T ^ 2 = 16 * t₁ ^ 2 + 8 * (t₁ * t₂) + t₂ ^ 2 := by dsimp only [T]; ring
      _ ≤ 16 * (4 * P.α) + 8 * (4 * P.α) + 4 * P.α := by omega
      _ = 100 * P.α := by ring
  have h2T_le : 2 * T ≤ P.α := by
    have hsq : (2 * T) ^ 2 ≤ P.α ^ 2 := by
      rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide]
      have : 400 * P.α ≤ P.α ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right P.α (by omega)
      omega
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
  have hexp_margin : 10 * P.α + (198 * P.α + 198 * V) ≤
      388 * (V - t₁) + 97 * (V_in - t₂) + 99 * V_out := by
    have h287 : 208 * P.α + 97 * T < 287 * V := by
      have h1 : 2 * (28227 * T) ≤ 28227 * P.α := by omega
      have h2 : 28227 * P.α < 31628 * P.α - 1350048 := by omega
      have h3 : 28227 * T < 15814 * P.α - 675024 := by omega
      have h4 : 291 * (208 * P.α + 97 * T) < 287 * (291 * V) := by omega
      omega
    have hsum_eq : 388 * (V - t₁) + 97 * (V_in - t₂) + 99 * V_out =
        485 * V - 97 * T + 2 * V_out := by
      dsimp only [T]; omega
    omega
  have hp_10α : (P.p : ℝ) ^ (10 * P.α) < K (1 / 96) ^ (156 * T + 198) := by
    have hprod_tel := mul_le_mul hp_tel1_4 hp_tel2 (by positivity) (by positivity)
    have hmul_pos : (0 : ℝ) < (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (99 * V_out) := by positivity
    have hcomb : (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (388 * (V - t₁) + 97 * (V_in - t₂) + 99 * V_out) <
        C96 ^ T * ((25 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V)) := by
      have hL : (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (388 * (V - t₁) + 97 * (V_in - t₂) + 99 * V_out) =
          ((2 : ℝ) ^ 99 * (P.p : ℝ) ^ (99 * V_out)) *
            ((P.p : ℝ) ^ (388 * (V - t₁)) * (P.p : ℝ) ^ (97 * (V_in - t₂))) := by
        rw [pow_add, pow_add]; ring
      have hR : ((2 : ℝ) ^ 99 * (P.p : ℝ) ^ (99 * V_out)) *
            ((C96 ^ (4 * t₁) * (Q : ℝ) ^ 396) * (C96 ^ t₂ * (D_in : ℝ) ^ 99)) =
          C96 ^ T * ((2 : ℝ) ^ 99 * (P.p : ℝ) ^ (99 * V_out) * (Q : ℝ) ^ 396 * (D_in : ℝ) ^ 99) := by
        dsimp only [T]; rw [pow_add]; ring
      calc (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (388 * (V - t₁) + 97 * (V_in - t₂) + 99 * V_out)
          ≤ ((2 : ℝ) ^ 99 * (P.p : ℝ) ^ (99 * V_out)) *
              ((C96 ^ (4 * t₁) * (Q : ℝ) ^ 396) * (C96 ^ t₂ * (D_in : ℝ) ^ 99)) := by
            rw [hL]; exact mul_le_mul_of_nonneg_left hprod_tel hmul_pos.le
        _ < C96 ^ T * ((25 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V)) := by
            rw [hR]; exact mul_lt_mul_of_pos_left h2_25_r (by positivity)
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
    have h25_2 : ((25 : ℝ) / 2) ^ 99 < K (1 / 96) ^ 198 := by
      calc ((25 : ℝ) / 2) ^ 99 < ((10 : ℝ) ^ 2) ^ 99 := pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
        _ = (10 : ℝ) ^ 198 := by rw [← pow_mul]
        _ < K (1 / 96) ^ 198 := pow_lt_pow_left₀ h10 (by positivity) (by decide)
    have hC96_T : C96 ^ T ≤ K (1 / 96) ^ (156 * T) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hC96_lt.le T
    refine lt_of_mul_lt_mul_right (a := (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V)) ?_ (by positivity)
    calc (P.p : ℝ) ^ (10 * P.α) * ((2 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V))
        = (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (10 * P.α + (198 * P.α + 198 * V)) := by rw [pow_add]; ring
      _ ≤ (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (388 * (V - t₁) + 97 * (V_in - t₂) + 99 * V_out) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp_ge1 hexp_margin) (by positivity)
      _ < C96 ^ T * ((25 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V)) := hcomb
      _ = (C96 ^ T * ((25 : ℝ) / 2) ^ 99) * ((2 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V)) := by
          rw [div_pow]; field_simp
      _ < (K (1 / 96) ^ (156 * T) * K (1 / 96) ^ 198) *
            ((2 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V)) :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right hC96_T (by positivity))
            (mul_lt_mul_of_pos_left h25_2 (by positivity))) (by positivity)
      _ = K (1 / 96) ^ (156 * T + 198) * ((2 : ℝ) ^ 99 * (P.p : ℝ) ^ (198 * P.α + 198 * V)) := by
          rw [← pow_add]
  have hα_lt : P.α < α_max := by
    have hK_lt_pL : K (1 / 96) < (P.p : ℝ) ^ L := by
      have h5 : L < P.p ^ L := lt_of_lt_of_le (pow_five_gt_lbrtsk L) (Nat.pow_le_pow_left hp5 L)
      exact lt_trans hK_lt_L (by exact_mod_cast h5)
    have hpow_nat : P.p ^ (10 * P.α) < P.p ^ (L * (156 * T + 198)) := by
      have hr : (P.p : ℝ) ^ (10 * P.α) < (P.p : ℝ) ^ (L * (156 * T + 198)) := calc
        (P.p : ℝ) ^ (10 * P.α) < K (1 / 96) ^ (156 * T + 198) := hp_10α
        _ < ((P.p : ℝ) ^ L) ^ (156 * T + 198) := pow_lt_pow_left₀ hK_lt_pL hK_pos.le (by omega)
        _ = (P.p : ℝ) ^ (L * (156 * T + 198)) := by rw [← pow_mul]
      exact_mod_cast hr
    have hexp := (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp hpow_nat
    by_contra hge
    have hα_ge : 40000 * L ^ 2 ≤ P.α := by omega
    have h198 : 198 * L ≤ P.α := by nlinarith
    have h156_lt : 156 * L * T < 9 * P.α := by
      have hsq : (156 * L * T) ^ 2 < (9 * P.α) ^ 2 := by
        calc (156 * L * T) ^ 2 = 24336 * L ^ 2 * T ^ 2 := by ring
          _ ≤ 24336 * L ^ 2 * (100 * P.α) := Nat.mul_le_mul_left _ hT_sq
          _ = 2433600 * L ^ 2 * P.α := by ring
          _ < 81 * (40000 * L ^ 2) * P.α := by nlinarith
          _ ≤ 81 * P.α * P.α := Nat.mul_le_mul_right P.α (Nat.mul_le_mul_left 81 hα_ge)
          _ = (9 * P.α) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
    have hmul_eq : L * (156 * T + 198) = 156 * L * T + 198 * L := by ring
    omega
  have hn_lt : (n : ℝ) < (B : ℝ) := by
    have hn_p : (n : ℝ) < (P.p : ℝ) ^ (10 * P.α) := by
      have h1 := n_lt_p_pow_three_alpha_lbrtsk P hm_lt
      have h2 : P.p ^ (3 * P.α) ≤ P.p ^ (10 * P.α) := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    calc (n : ℝ) < (P.p : ℝ) ^ (10 * P.α) := hn_p
      _ < K (1 / 96) ^ (156 * T + 198) := hp_10α
      _ < (L : ℝ) ^ (156 * T + 198) := pow_lt_pow_left₀ hK_lt_L hK_pos.le (by omega)
      _ ≤ (L : ℝ) ^ (156 * α_max + 198) := pow_le_pow_right₀ hL_ge1 (by omega)
      _ < (B : ℝ) := by dsimp only [B]; push_cast; linarith
  exact Nat.cast_lt.mp hn_lt

private def walkLayerReach {n : ℕ} (P : OddPerfectParams n) : ℕ → Finset ℕ
  | 0 => eulerPreimagesSqfreeS P
  | k + 1 => (eulerPreimagesSqfreeS P).filter
      (fun q ↦ q ∣ ∏ r ∈ walkLayerReach P k, lockBCofactor P r)

private theorem walkLayerReach_subset_lbrtsk {n : ℕ} (P : OddPerfectParams n) (k : ℕ) :
    walkLayerReach P k ⊆ eulerPreimagesSqfreeS P := by
  cases k with
  | zero => exact Finset.Subset.refl _
  | succ k => exact Finset.filter_subset _ _

private theorem walkLayerReach_anti_lbrtsk {n : ℕ} (P : OddPerfectParams n) :
    ∀ k, walkLayerReach P (k + 1) ⊆ walkLayerReach P k
  | 0 => Finset.filter_subset _ _
  | k + 1 => fun q hq ↦ by
      have h1 := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨h1.1,
        dvd_trans h1.2 (Finset.prod_dvd_prod_of_subset _ _ _ (walkLayerReach_anti_lbrtsk P k))⟩

private theorem mem_walkLayerReach_iff_walk_lbrtsk {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) :
    ∀ k q, q ∈ walkLayerReach P k ↔
      ∃ w : Fin (k + 1) → ℕ, w 0 = q ∧
        (∀ i, w i ∈ eulerPreimagesSqfreeS P) ∧
        (∀ i : Fin k, w i.castSucc ∣ lockBCofactor P (w i.succ))
  | 0, q => by
      simp only [walkLayerReach]
      constructor
      · intro hq; exact ⟨fun _ ↦ q, rfl, fun _ ↦ hq, fun i ↦ Fin.elim0 i⟩
      · rintro ⟨w, h0, hmem, _⟩; exact h0 ▸ hmem 0
  | k + 1, q => by
      simp only [walkLayerReach, Finset.mem_filter]
      constructor
      · rintro ⟨hqS, hqdvd⟩
        have hqp := (sqfreeS_mem_props_lbrtsk hodd P hqS).1
        obtain ⟨r, hrR, hqr⟩ := (prime_dvd_finset_prod_iff_lbrtsk _ _ hqp).mp hqdvd
        obtain ⟨w', hw'0, hw'mem, hw'edge⟩ := (mem_walkLayerReach_iff_walk_lbrtsk hodd P k r).mp hrR
        refine ⟨Fin.cons q w', rfl, fun i ↦ Fin.cases hqS hw'mem i, fun i ↦ ?_⟩
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hw'0]; exact hqr
        · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hw'edge j
      · rintro ⟨w, h0, hmem, hedge⟩
        refine ⟨h0 ▸ hmem 0, ?_⟩
        have hrR : w 1 ∈ walkLayerReach P k :=
          (mem_walkLayerReach_iff_walk_lbrtsk hodd P k (w 1)).mpr
            ⟨fun j ↦ w j.succ, rfl, fun j ↦ hmem j.succ, fun j ↦ by
              simpa only [Fin.castSucc_succ] using hedge j.succ⟩
        have hq_r : q ∣ lockBCofactor P (w 1) := by
          simpa only [h0, Fin.castSucc_zero, Fin.succ_zero_eq_one] using hedge 0
        exact dvd_trans hq_r (Finset.dvd_prod_of_mem (fun x ↦ lockBCofactor P x) hrR)

private theorem no_walk_alpha_lt_lbrtsk {a d m t : ℕ} (hm2 : 2 ≤ m) (hd2 : 2 ≤ d)
    (ht : t ^ 2 ≤ 4 * (2 * m + 1) ^ 2 * a) (hlt : m * a < d * (t + 1)) :
    a < 16 * d ^ 2 * (2 * m + 1) ^ 2 + 4 * d + 1 := by
  by_contra hge
  have ha_big : 16 * d ^ 2 * (2 * m + 1) ^ 2 + 4 * d ≤ a := by omega
  have hdt_lt : d * t < a := by
    have hsq : (d * t) ^ 2 < a ^ 2 := by
      have h1 : 4 * d ^ 2 * (2 * m + 1) ^ 2 < a := by
        have hpos : 0 < d ^ 2 * (2 * m + 1) ^ 2 :=
          Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) 2)
        have h16 : 4 * (d ^ 2 * (2 * m + 1) ^ 2) < 16 * (d ^ 2 * (2 * m + 1) ^ 2) := by omega
        linarith [show 4 * d ^ 2 * (2 * m + 1) ^ 2 = 4 * (d ^ 2 * (2 * m + 1) ^ 2) by ring,
          show 16 * d ^ 2 * (2 * m + 1) ^ 2 = 16 * (d ^ 2 * (2 * m + 1) ^ 2) by ring]
      calc (d * t) ^ 2 = d ^ 2 * t ^ 2 := mul_pow d t 2
        _ ≤ d ^ 2 * (4 * (2 * m + 1) ^ 2 * a) := Nat.mul_le_mul_left _ ht
        _ = (4 * d ^ 2 * (2 * m + 1) ^ 2) * a := by ring
        _ < a * a := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        _ = a ^ 2 := (sq a).symm
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  have hd_lt_a : d < a := by omega
  have h2a : 2 * a ≤ m * a := Nat.mul_le_mul_right a hm2
  have hmul_eq : d * (t + 1) = d * t + d := by ring
  omega

private theorem no_length_L_walk_layer_bound_lbrtsk {n L : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hL2 : 2 ≤ L) (hm_lt : P.m < P.p ^ P.α)
    (hno_walk : ∀ w : Fin (L + 1) → ℕ, (∀ i, w i ∈ eulerPreimagesSqfreeS P) →
      ¬ (∀ i : Fin L, w i.castSucc ∣ lockBCofactor P (w i.succ))) :
    let M := 2 ^ (L - 1)
    let S1 := eulerPreimagesSqfreeS P
    let V := eulerPreimagesValSum P S1
    let Q := ∏ q ∈ S1, q
    ∃ (A_last : Finset ℕ) (W_top : ℕ),
      A_last ⊆ S1 ∧
      eulerPreimagesValSum P A_last ≤ V ∧
      V - eulerPreimagesValSum P A_last ≤ W_top ∧
      P.p ^ W_top * (∏ q ∈ A_last, q) * Q ^ (2 * M) < 5 ^ M * P.p ^ (M * (P.α + V)) := by
  classical
  intro M S1 V Q
  have hp5 := p_ge_five_lbrtsk P
  have hM2 : 2 ≤ M := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  set T_all := ∏ q ∈ S1, lockBCofactor P q
  set U_out := (P.s * P.u ^ 2) / T_all
  have hRL_empty : walkLayerReach P L = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨w, _, hmem, hedge⟩ := (mem_walkLayerReach_iff_walk_lbrtsk hodd P L q).mp hq
    exact hno_walk w hmem hedge
  let lay : ℕ → Finset ℕ := fun k ↦ walkLayerReach P k \ walkLayerReach P (k + 1)
  have hlay_sub : ∀ k, lay k ⊆ S1 := fun k ↦
    Finset.Subset.trans Finset.sdiff_subset (walkLayerReach_subset_lbrtsk P k)
  have hlay_sum : ∀ m, (∑ j ∈ Finset.range m, eulerPreimagesValSum P (lay j)) +
      eulerPreimagesValSum P (walkLayerReach P m) = V := by
    intro m
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, walkLayerReach]; rfl
    | succ m ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hsplit : eulerPreimagesValSum P (lay m) + eulerPreimagesValSum P (walkLayerReach P (m + 1)) =
          eulerPreimagesValSum P (walkLayerReach P m) := by
        dsimp only [lay, eulerPreimagesValSum]
        exact Finset.sum_sdiff (walkLayerReach_anti_lbrtsk P m)
      rw [hsplit, ih]
  have hV_sum_L : ∑ j ∈ Finset.range L, eulerPreimagesValSum P (lay j) = V := by
    have h := hlay_sum L
    rw [hRL_empty, show eulerPreimagesValSum P ∅ = 0 from Finset.sum_empty, add_zero] at h
    exact h
  obtain ⟨hT_dvd, hU_ub, _⟩ := lockB_cofactor_Uout_master_pure_nat P hm_lt
  have hTU_eq : T_all * U_out = P.s * P.u ^ 2 := Nat.mul_div_cancel' hT_dvd
  have hU_pos : 0 < U_out := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hTU_eq; have := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2); omega
  have hD0_le_U : (∏ q ∈ lay 0, q) ≤ U_out := Nat.le_of_dvd hU_pos
    (prod_primes_dvd_of_dvd_lbrtsk (lay 0)
      (fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hlay_sub 0 hq)).1)
      fun q hq ↦ by
        have hq0 := Finset.mem_sdiff.mp hq
        have hqS : q ∈ S1 := hq0.1
        have hq_not_T : ¬ (q ∣ T_all) := fun hd ↦ hq0.2 (Finset.mem_filter.mpr ⟨hqS, hd⟩)
        have hqp := (sqfreeS_mem_props_lbrtsk hodd P hqS).1
        have hq_TU : q ∣ T_all * U_out :=
          hTU_eq.symm ▸ dvd_mul_of_dvd_left (sqfreeS_mem_props_lbrtsk hodd P hqS).2.2.2.1 _
        exact (hqp.dvd_mul.mp hq_TU).resolve_left hq_not_T)
  have hlayer_step : ∀ k, P.p ^ eulerPreimagesValSum P (lay k) * (∏ q ∈ lay (k + 1), q) <
      2 * (∏ q ∈ lay k, q) ^ 2 := by
    intro k
    set T_k := ∏ r ∈ lay k, lockBCofactor P r
    have hTk_pos : 0 < T_k := Finset.prod_pos fun r _ ↦ by
      have hmul : P.p ^ (r ^ 2 + r + 1).factorization P.p * lockBCofactor P r = r ^ 2 + r + 1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
      exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
    have hD_dvd_Tk : (∏ q ∈ lay (k + 1), q) ∣ T_k :=
      prod_primes_dvd_of_dvd_lbrtsk (lay (k + 1))
        (fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hlay_sub (k + 1) hq)).1)
        fun q hq ↦ by
          have hsd := Finset.mem_sdiff.mp hq
          have hq1 := Finset.mem_filter.mp hsd.1
          have hqS : q ∈ S1 := hq1.1
          have hqp := (sqfreeS_mem_props_lbrtsk hodd P hqS).1
          have hq_not2 : ¬ (q ∣ ∏ r ∈ walkLayerReach P (k + 1), lockBCofactor P r) :=
            fun hd ↦ hsd.2 (Finset.mem_filter.mpr ⟨hqS, hd⟩)
          have hprod_split :
              (∏ r ∈ lay k, lockBCofactor P r) * (∏ r ∈ walkLayerReach P (k + 1), lockBCofactor P r) =
              ∏ r ∈ walkLayerReach P k, lockBCofactor P r :=
            Finset.prod_sdiff (walkLayerReach_anti_lbrtsk P k)
          rw [← hprod_split] at hq1
          exact (hqp.dvd_mul.mp hq1.2).resolve_right hq_not2
    obtain ⟨hQk_eq, hSk_prod, _, _⟩ := sqfreeS_val_sum_eq_lbrtsk P (lay k) (hlay_sub k)
    have hmir := (eulerPreimages_product_miracle_pure_nat P (lay k)
      (Finset.Subset.trans (hlay_sub k) (sqfreeS_subset_m_lbrtsk P))).1
    rw [hQk_eq, hSk_prod] at hmir
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd hTk_pos hD_dvd_Tk)) hmir
  have hlayer_ind : ∀ m,
      P.p ^ (∑ j ∈ Finset.range m, 2 ^ (m - 1 - j) * eulerPreimagesValSum P (lay j)) *
        (∏ q ∈ lay m, q) ≤ 2 ^ (2 ^ m - 1) * U_out ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, Nat.sub_self, pow_one] using hD0_le_U
    | succ m ih =>
      set W_m := ∑ j ∈ Finset.range m, 2 ^ (m - 1 - j) * eulerPreimagesValSum P (lay j)
      have hW_next : ∑ j ∈ Finset.range (m + 1), 2 ^ (m - j) * eulerPreimagesValSum P (lay j) =
          2 * W_m + eulerPreimagesValSum P (lay m) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ]; ring
      have hsq := Nat.pow_le_pow_left ih 2
      rw [mul_pow, ← pow_mul, mul_comm W_m 2, mul_pow, ← pow_mul, ← pow_mul] at hsq
      have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have hexp2 : (2 ^ m - 1) * 2 + 1 = 2 ^ (m + 1) - 1 := by rw [pow_succ]; omega
      have hstep := (hlayer_step m).le
      rw [show m + 1 - 1 = m by omega, hW_next, pow_add]
      calc P.p ^ (2 * W_m) * P.p ^ eulerPreimagesValSum P (lay m) * (∏ q ∈ lay (m + 1), q)
          = P.p ^ (2 * W_m) * (P.p ^ eulerPreimagesValSum P (lay m) * (∏ q ∈ lay (m + 1), q)) := by ring
        _ ≤ P.p ^ (2 * W_m) * (2 * (∏ q ∈ lay m, q) ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (P.p ^ (2 * W_m) * (∏ q ∈ lay m, q) ^ 2) := by ring
        _ ≤ 2 * (2 ^ ((2 ^ m - 1) * 2) * U_out ^ (2 ^ m * 2)) := Nat.mul_le_mul_left 2 hsq
        _ = 2 ^ (2 ^ (m + 1) - 1) * U_out ^ (2 ^ (m + 1)) := by
            rw [← mul_assoc, mul_comm 2, ← pow_succ, hexp2, pow_succ 2 m]
  set W_top := ∑ j ∈ Finset.range (L - 1), 2 ^ (L - 2 - j) * eulerPreimagesValSum P (lay j)
  have htop : P.p ^ W_top * (∏ q ∈ lay (L - 1), q) ≤ 2 ^ (M - 1) * U_out ^ M := by
    simpa only [W_top, M, show L - 1 - 1 = L - 2 by omega] using hlayer_ind (L - 1)
  have hU_52 : 2 * U_out * Q ^ 2 < 5 * P.p ^ (P.α + V) := by
    have h4 : 4 * P.p ≤ 5 * (P.p - 1) := by omega
    refine Nat.lt_of_mul_lt_mul_right (a := 2 * P.p) ?_
    calc 2 * U_out * Q ^ 2 * (2 * P.p) = (4 * P.p) * (U_out * Q ^ 2) := by ring
      _ ≤ (5 * (P.p - 1)) * (U_out * Q ^ 2) := Nat.mul_le_mul_right _ h4
      _ = 5 * ((P.p - 1) * U_out * Q ^ 2) := by ring
      _ < 5 * (2 * P.p ^ (P.α + V + 1)) := Nat.mul_lt_mul_of_pos_left hU_ub (by decide)
      _ = 5 * P.p ^ (P.α + V) * (2 * P.p) := by rw [pow_succ]; ring
  have hcomb_nat : P.p ^ W_top * (∏ q ∈ lay (L - 1), q) * Q ^ (2 * M) <
      5 ^ M * P.p ^ (M * (P.α + V)) := by
    have hU_M := Nat.pow_lt_pow_left hU_52 (show M ≠ 0 by omega)
    rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul, mul_comm (P.α + V) M] at hU_M
    have h2M_le : 2 ^ (M - 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
    calc P.p ^ W_top * (∏ q ∈ lay (L - 1), q) * Q ^ (2 * M)
        ≤ (2 ^ (M - 1) * U_out ^ M) * Q ^ (2 * M) := Nat.mul_le_mul_right _ htop
      _ ≤ (2 ^ M * U_out ^ M) * Q ^ (2 * M) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2M_le)
      _ = 2 ^ M * U_out ^ M * Q ^ (2 * M) := rfl
      _ < 5 ^ M * P.p ^ (M * (P.α + V)) := hU_M
  have hVlast_le_V : eulerPreimagesValSum P (lay (L - 1)) ≤ V := by
    rw [← hV_sum_L]
    exact Finset.single_le_sum (f := fun j ↦ eulerPreimagesValSum P (lay j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hWtop_ge : V - eulerPreimagesValSum P (lay (L - 1)) ≤ W_top := by
    have hsplit : (∑ j ∈ Finset.range (L - 1), eulerPreimagesValSum P (lay j)) +
        eulerPreimagesValSum P (lay (L - 1)) = V := by
      have hL_eq : L = (L - 1) + 1 := by omega
      rw [← hV_sum_L]; conv_rhs => rw [hL_eq, Finset.sum_range_succ]
    have hle : ∑ j ∈ Finset.range (L - 1), eulerPreimagesValSum P (lay j) ≤ W_top :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    omega
  exact ⟨lay (L - 1), W_top, hlay_sub (L - 1), hVlast_le_V, hWtop_ge, hcomb_nat⟩

/-- **Block 3 — Thm 3.2 (0-`Poly` Annihilation of No-Length-`L`-Walk Lock B OPNs for ALL `L ≥ 2`)**:
Under `EffectiveABCConjectureStmt K` ALONE (ZERO `Poly`, ZERO `JRB`!), for EVERY fixed `L ≥ 2`,
there exist `α₀ B : ℕ` such that every Lock B OPN (`P.m < P.p ^ P.α`, `α₀ ≤ P.α`) whose cofactor
graph on `eulerPreimagesSqfreeS P` has no directed walk of length `L` satisfies `n < B`. -/
theorem lockB_no_length_L_walk_closed_zero_poly_abc (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (L : ℕ) (hL2 : 2 ≤ L) :
    ∃ α₀ B : ℕ, 5 ≤ α₀ ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.m < P.p ^ P.α → α₀ ≤ P.α →
      (∀ w : Fin (L + 1) → ℕ, (∀ i, w i ∈ eulerPreimagesSqfreeS P) →
        ¬ (∀ i : Fin L, w i.castSucc ∣ lockBCofactor P (w i.succ))) →
      n < B := by
  classical
  set M : ℕ := 2 ^ (L - 1)
  have hM2 : 2 ≤ M := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  set N : ℕ := 8 * M
  have hN1 : 1 ≤ N := by omega
  set ε : ℝ := 1 / (8 * (M : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨B_hdom, _hBhdom_pos, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC hε
  set C_N : ℝ := 6 * K (1 / (N : ℝ)) ^ N * ((7 : ℝ) / 2) ^ (N + 1)
  set M_N : ℝ := max 1 C_N
  have hMN1 : 1 ≤ M_N := le_max_left _ _
  have hCN_le : C_N ≤ M_N := le_max_right _ _
  obtain ⟨D, hD2, h5_lt_D, hMN_lt_D⟩ : ∃ D : ℕ, 2 ≤ D ∧
      (5 : ℝ) ^ (M * (N + 3)) < (D : ℝ) ∧ M_N < (D : ℝ) := by
    refine ⟨max (5 ^ (M * (N + 3))) (Nat.ceil M_N + 1) + 1, ?_, ?_, ?_⟩
    · have : 1 ≤ max (5 ^ (M * (N + 3))) (Nat.ceil M_N + 1) := le_trans (by omega) (le_max_right _ _)
      omega
    · have hlt : 5 ^ (M * (N + 3)) < max (5 ^ (M * (N + 3))) (Nat.ceil M_N + 1) + 1 :=
        Nat.lt_succ_of_le (le_max_left _ _)
      exact_mod_cast hlt
    · have h1 : M_N ≤ (Nat.ceil M_N : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil M_N + 1 < max (5 ^ (M * (N + 3))) (Nat.ceil M_N + 1) + 1 :=
        Nat.lt_succ_of_le (le_max_right _ _)
      have h3 : ((Nat.ceil M_N + 1 : ℕ) : ℝ) <
          ((max (5 ^ (M * (N + 3))) (Nat.ceil M_N + 1) + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr h2
      rw [Nat.cast_add, Nat.cast_one] at h3; linarith
  set α₀ : ℕ := max 5 (max (7 * (8 * M ^ 2 + 7 * M + 1)) (4 * (N + 1) ^ 2 * (2 * M + 1) ^ 2))
  have hα₀5 : 5 ≤ α₀ := le_max_left _ _
  let α_max : ℕ := 16 * D ^ 2 * (2 * M + 1) ^ 2 + 4 * D + 1
  let B : ℕ := max (Nat.ceil B_hdom + 1) (D ^ (3 * (2 * (2 * M + 1) * α_max + 1)) + 1)
  refine ⟨α₀, B, hα₀5, fun n hodd _ P hm_lt hα_ge hno_walk ↦ ?_⟩
  by_contra hnot_lt
  have hBn : B ≤ n := Nat.le_of_not_lt hnot_lt
  have hα5 : 5 ≤ P.α := le_trans hα₀5 hα_ge
  have hp5 := p_ge_five_lbrtsk P
  have hBhdom_le_n : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil B_hdom + 1 ≤ n := le_trans (le_max_left _ _) hBn
    have h3 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h2
    rw [Nat.cast_add, Nat.cast_one] at h3; linarith
  have hV_dom := (hhdom n P hα5 hm_lt hBhdom_le_n).2
  set S1 := eulerPreimagesSqfreeS P
  set V := eulerPreimagesValSum P S1
  set Q := ∏ q ∈ S1, q
  obtain ⟨A_last, W_top, hAlast_sub, hVlast_le_V, hWtop_ge, hcomb_nat⟩ :=
    no_length_L_walk_layer_bound_lbrtsk hodd P hL2 hm_lt hno_walk
  -- Combine with `record_telescoping_abc_master` at `N = 8 * M` on `S1` and `A_last`.
  have hrt1 := record_telescoping_abc_master K hABC hN1 hodd P S1 (Finset.Subset.refl _)
  have hrt2 := record_telescoping_abc_master K hABC hN1 hodd P A_last hAlast_sub
  dsimp only at hrt1 hrt2
  set t₁ := (phi3RecordSet P.p (phi3BranchLo P.p S1) ∪ phi3RecordSet P.p (phi3BranchHi P.p S1)).card
  set t₂ := (phi3RecordSet P.p (phi3BranchLo P.p A_last) ∪
      phi3RecordSet P.p (phi3BranchHi P.p A_last)).card
  set V_last := eulerPreimagesValSum P A_last
  change V_last ≤ V at hVlast_le_V
  change V - V_last ≤ W_top at hWtop_ge
  obtain ⟨_, ht1_V, ht1_q, htel1⟩ := hrt1
  obtain ⟨_, ht2_V, ht2_q, htel2⟩ := hrt2
  change t₁ ≤ V at ht1_V; change t₁ ^ 2 + 2 * t₁ ≤ 4 * V at ht1_q
  change t₂ ≤ V_last at ht2_V; change t₂ ^ 2 + 2 * t₂ ≤ 4 * V_last at ht2_q
  have hV_le_α : V ≤ P.α := (sqfreeS_val_sum_eq_lbrtsk P S1 (Finset.Subset.refl _)).2.2.2
  have hp_tel1 : (P.p : ℝ) ^ ((N + 1) * (V - t₁)) ≤ M_N ^ t₁ * (Q : ℝ) ^ (N + 3) := by
    have hfac1 : (1 : ℝ) ≤ ((2 ^ (S1.card - t₁) *
        ∏ w ∈ S1.image (fun q ↦ (q ^ 2 + q + 1).factorization P.p),
          (((S1.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = w)).card - 2) / 2).factorial ^ 2 : ℕ) : ℝ) ^ (N + 3) := by
      refine one_le_pow₀ ?_
      exact_mod_cast Nat.mul_pos (pow_pos (by decide) _)
        (Finset.prod_pos fun _ _ ↦ pow_pos (Nat.factorial_pos _) 2)
    have hQ_cast : (∏ q ∈ S1, (q : ℝ)) = (Q : ℝ) := by dsimp only [Q]; rw [Nat.cast_prod]
    rw [hQ_cast] at htel1
    have hK_pos := (hABC (1 / (N : ℝ)) (by positivity)).1
    exact le_trans (le_trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac1 (by positivity)) htel1)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCN_le t₁) (by positivity))
  have hp_tel1_2M : (P.p : ℝ) ^ (2 * M * (N + 1) * (V - t₁)) ≤ M_N ^ (2 * M * t₁) * (Q : ℝ) ^ (2 * M * (N + 3)) := by
    have h := pow_le_pow_left₀ (by positivity) hp_tel1 (2 * M)
    rwa [← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
      show (N + 1) * (V - t₁) * (2 * M) = 2 * M * (N + 1) * (V - t₁) by ring,
      mul_comm t₁ (2 * M), mul_comm (N + 3) (2 * M)] at h
  have hp_tel2 : (P.p : ℝ) ^ ((N + 1) * (V_last - t₂)) ≤ M_N ^ t₂ * ((∏ q ∈ A_last, q : ℕ) : ℝ) ^ (N + 3) := by
    have hfac1 : (1 : ℝ) ≤ ((2 ^ (A_last.card - t₂) *
        ∏ w ∈ A_last.image (fun q ↦ (q ^ 2 + q + 1).factorization P.p),
          (((A_last.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = w)).card - 2) / 2).factorial ^ 2 : ℕ) : ℝ) ^ (N + 3) := by
      refine one_le_pow₀ ?_
      exact_mod_cast Nat.mul_pos (pow_pos (by decide) _)
        (Finset.prod_pos fun _ _ ↦ pow_pos (Nat.factorial_pos _) 2)
    have hD_cast : (∏ q ∈ A_last, (q : ℝ)) = ((∏ q ∈ A_last, q : ℕ) : ℝ) := by rw [Nat.cast_prod]
    rw [hD_cast] at htel2
    have hK_pos := (hABC (1 / (N : ℝ)) (by positivity)).1
    exact le_trans (le_trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac1 (by positivity)) htel2)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCN_le t₂) (by positivity))
  set T := 2 * M * t₁ + t₂
  have hT_sq : T ^ 2 ≤ 4 * (2 * M + 1) ^ 2 * P.α := by
    have h1 : t₁ ^ 2 ≤ 4 * P.α := by omega
    have h2 : t₂ ^ 2 ≤ 4 * P.α := by omega
    have h12 : t₁ * t₂ ≤ 4 * P.α := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
      (by rw [mul_pow, sq (4 * P.α)]; exact Nat.mul_le_mul h1 h2)
    calc T ^ 2 = 4 * M ^ 2 * t₁ ^ 2 + 4 * M * (t₁ * t₂) + t₂ ^ 2 := by dsimp only [T]; ring
      _ ≤ 4 * M ^ 2 * (4 * P.α) + 4 * M * (4 * P.α) + 4 * P.α :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h12)) h2
      _ = 4 * (2 * M + 1) ^ 2 * P.α := by ring
  have hNT_le : (N + 1) * T ≤ M * P.α := by
    have hα_big : 4 * (N + 1) ^ 2 * (2 * M + 1) ^ 2 ≤ P.α :=
      le_trans (le_max_right _ _) (le_trans (le_max_right 5 _) hα_ge)
    have hsq : ((N + 1) * T) ^ 2 ≤ (M * P.α) ^ 2 := by
      have hM1 : 1 ≤ M ^ 2 := by nlinarith
      calc ((N + 1) * T) ^ 2 = (N + 1) ^ 2 * T ^ 2 := mul_pow _ _ _
        _ ≤ (N + 1) ^ 2 * (4 * (2 * M + 1) ^ 2 * P.α) := Nat.mul_le_mul_left _ hT_sq
        _ = (4 * (N + 1) ^ 2 * (2 * M + 1) ^ 2) * P.α := by ring
        _ ≤ P.α * P.α := Nat.mul_le_mul_right P.α hα_big
        _ ≤ M ^ 2 * (P.α * P.α) := Nat.le_mul_of_pos_left _ (by omega)
        _ = (M * P.α) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
  have hexp_margin : M * P.α + M * (N + 3) * (P.α + V) ≤
      (N + 3) * W_top + 2 * M * (N + 1) * (V - t₁) + (N + 1) * (V_last - t₂) := by
    have hV_nat : (8 * M - 1) * P.α ≤ 8 * M * V + 56 * M := by
      have hreal : ((8 * M - 1 : ℕ) : ℝ) * (P.α : ℝ) ≤ (8 * (M : ℝ)) * (V : ℝ) + 56 * (M : ℝ) := by
        have hM_pos : (0 : ℝ) < 8 * (M : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hV_dom hM_pos.le
        have h1 : 8 * (M : ℝ) * ((1 - ε) * (P.α : ℝ) - 7) =
            (8 * (M : ℝ) - 1) * (P.α : ℝ) - 56 * (M : ℝ) := by
          dsimp only [ε]; field_simp; ring
        rw [h1] at hmul
        have hcast : ((8 * M - 1 : ℕ) : ℝ) = 8 * (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]; linarith
      exact_mod_cast (show (((8 * M - 1) * P.α : ℕ) : ℝ) ≤ ((8 * M * V + 56 * M : ℕ) : ℝ) by
        push_cast; linarith)
    have h7_le : 7 * (8 * M ^ 2 + 7 * M + 1) ≤ M * P.α := by
      have h1 : 7 * (8 * M ^ 2 + 7 * M + 1) ≤ P.α :=
        le_trans (le_max_left _ _) (le_trans (le_max_right 5 _) hα_ge)
      exact le_trans h1 (Nat.le_mul_of_pos_left P.α (by omega))
    have h8M_margin : 8 * M * (M * P.α + M * (N + 3) * P.α + (N + 1) * T) ≤
        8 * M * ((8 * M ^ 2 + 7 * M + 1) * V) := by
      have h1 : (8 * M ^ 2 + 7 * M + 1) * ((8 * M - 1) * P.α) ≤
          (8 * M ^ 2 + 7 * M + 1) * (8 * M * V + 56 * M) := Nat.mul_le_mul_left _ hV_nat
      have hcoeff : (8 * M ^ 2 + 7 * M + 1) * (8 * M - 1) =
          8 * M * (8 * M ^ 2 + 6 * M) + M - 1 := by
        zify [show 1 ≤ 8 * M by omega, show 1 ≤ 8 * M * (8 * M ^ 2 + 6 * M) + M by omega]; ring
      have hsub1 : 8 * M * (8 * M ^ 2 + 6 * M) ≤ (8 * M ^ 2 + 7 * M + 1) * (8 * M - 1) := by omega
      have h2 : 8 * M * (8 * M ^ 2 + 6 * M) * P.α ≤
          8 * M * ((8 * M ^ 2 + 7 * M + 1) * V) + 8 * M * (7 * (8 * M ^ 2 + 7 * M + 1)) := by
        calc 8 * M * (8 * M ^ 2 + 6 * M) * P.α
            ≤ (8 * M ^ 2 + 7 * M + 1) * (8 * M - 1) * P.α := Nat.mul_le_mul_right P.α hsub1
          _ = (8 * M ^ 2 + 7 * M + 1) * ((8 * M - 1) * P.α) := by ring
          _ ≤ (8 * M ^ 2 + 7 * M + 1) * (8 * M * V + 56 * M) := h1
          _ = 8 * M * ((8 * M ^ 2 + 7 * M + 1) * V) + 8 * M * (7 * (8 * M ^ 2 + 7 * M + 1)) := by ring
      have hN_eq : M * (N + 3) = 8 * M ^ 2 + 3 * M := by dsimp only [N]; ring
      rw [hN_eq]
      have h3 : 8 * M * (M * P.α + (8 * M ^ 2 + 3 * M) * P.α + (N + 1) * T) +
            8 * M * (7 * (8 * M ^ 2 + 7 * M + 1)) ≤ 8 * M * (8 * M ^ 2 + 6 * M) * P.α := by
        have hNT' : 8 * M * ((N + 1) * T) ≤ 8 * M * (M * P.α) := Nat.mul_le_mul_left _ hNT_le
        have h7' : 8 * M * (7 * (8 * M ^ 2 + 7 * M + 1)) ≤ 8 * M * (M * P.α) := Nat.mul_le_mul_left _ h7_le
        linarith
      omega
    have hmain_V : M * P.α + M * (N + 3) * P.α + (N + 1) * T ≤ (8 * M ^ 2 + 7 * M + 1) * V :=
      Nat.le_of_mul_le_mul_left h8M_margin (by omega)
    have hW_step : (N + 1) * (V - V_last) ≤ (N + 3) * W_top :=
      Nat.mul_le_mul (by omega) hWtop_ge
    have hLHS_id : (N + 1) * (V - V_last) + 2 * M * (N + 1) * (V - t₁) + (N + 1) * (V_last - t₂) +
        (N + 1) * T = (2 * M + 1) * (N + 1) * V := by
      have h1 : (N + 1) * (V - V_last) + (N + 1) * (V_last - t₂) + (N + 1) * t₂ = (N + 1) * V := by
        rw [← mul_add, ← mul_add, add_assoc (V - V_last), Nat.sub_add_cancel ht2_V,
          Nat.sub_add_cancel hVlast_le_V]
      have h2 : 2 * M * (N + 1) * (V - t₁) + (N + 1) * (2 * M * t₁) = 2 * M * (N + 1) * V := by
        rw [show (N + 1) * (2 * M * t₁) = 2 * M * (N + 1) * t₁ by ring, ← mul_add,
          Nat.sub_add_cancel ht1_V]
      dsimp only [T]; rw [mul_add]; linarith
    have hcoeff_V : (2 * M + 1) * (N + 1) = M * (N + 3) + (8 * M ^ 2 + 7 * M + 1) := by
      dsimp only [N]; ring
    linarith [show M * (N + 3) * (P.α + V) = M * (N + 3) * P.α + M * (N + 3) * V by ring,
      show (2 * M + 1) * (N + 1) * V = M * (N + 3) * V + (8 * M ^ 2 + 7 * M + 1) * V by
        rw [hcoeff_V]; ring]
  have hp_Mα : (P.p : ℝ) ^ (M * P.α) < (D : ℝ) ^ (T + 1) := by
    have hcomb_r : (P.p : ℝ) ^ ((N + 3) * W_top) * ((∏ q ∈ A_last, q : ℕ) : ℝ) ^ (N + 3) *
        (Q : ℝ) ^ (2 * M * (N + 3)) <
        (5 : ℝ) ^ (M * (N + 3)) * (P.p : ℝ) ^ (M * (N + 3) * (P.α + V)) := by
      have hcast : (P.p : ℝ) ^ W_top * ((∏ q ∈ A_last, q : ℕ) : ℝ) * (Q : ℝ) ^ (2 * M) <
          (5 : ℝ) ^ M * (P.p : ℝ) ^ (M * (P.α + V)) := by exact_mod_cast hcomb_nat
      have hpow := pow_lt_pow_left₀ hcast (by positivity) (by omega : N + 3 ≠ 0)
      have hL : ((P.p : ℝ) ^ W_top * ((∏ q ∈ A_last, q : ℕ) : ℝ) * (Q : ℝ) ^ (2 * M)) ^ (N + 3) =
          (P.p : ℝ) ^ ((N + 3) * W_top) * ((∏ q ∈ A_last, q : ℕ) : ℝ) ^ (N + 3) *
            (Q : ℝ) ^ (2 * M * (N + 3)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm W_top (N + 3)]
      have hR : ((5 : ℝ) ^ M * (P.p : ℝ) ^ (M * (P.α + V))) ^ (N + 3) =
          (5 : ℝ) ^ (M * (N + 3)) * (P.p : ℝ) ^ (M * (N + 3) * (P.α + V)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show M * (P.α + V) * (N + 3) = M * (N + 3) * (P.α + V) by ring]
      rwa [hL, hR] at hpow
    have hprod_tel := mul_le_mul hp_tel1_2M hp_tel2 (by positivity) (by positivity)
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
    refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ (M * (N + 3) * (P.α + V))) ?_ (by positivity)
    have hMN_T : M_N ^ T ≤ (D : ℝ) ^ T := pow_le_pow_left₀ (by positivity) hMN_lt_D.le T
    calc (P.p : ℝ) ^ (M * P.α) * (P.p : ℝ) ^ (M * (N + 3) * (P.α + V))
        = (P.p : ℝ) ^ (M * P.α + M * (N + 3) * (P.α + V)) := (pow_add _ _ _).symm
      _ ≤ (P.p : ℝ) ^ ((N + 3) * W_top + 2 * M * (N + 1) * (V - t₁) + (N + 1) * (V_last - t₂)) :=
          pow_le_pow_right₀ hp_ge1 hexp_margin
      _ = (P.p : ℝ) ^ ((N + 3) * W_top) *
            ((P.p : ℝ) ^ (2 * M * (N + 1) * (V - t₁)) * (P.p : ℝ) ^ ((N + 1) * (V_last - t₂))) := by
          rw [pow_add, pow_add]; ring
      _ ≤ (P.p : ℝ) ^ ((N + 3) * W_top) *
            ((M_N ^ (2 * M * t₁) * (Q : ℝ) ^ (2 * M * (N + 3))) *
             (M_N ^ t₂ * ((∏ q ∈ A_last, q : ℕ) : ℝ) ^ (N + 3))) :=
          mul_le_mul_of_nonneg_left hprod_tel (by positivity)
      _ = M_N ^ T * ((P.p : ℝ) ^ ((N + 3) * W_top) * ((∏ q ∈ A_last, q : ℕ) : ℝ) ^ (N + 3) *
            (Q : ℝ) ^ (2 * M * (N + 3))) := by dsimp only [T]; rw [pow_add]; ring
      _ < M_N ^ T * ((5 : ℝ) ^ (M * (N + 3)) * (P.p : ℝ) ^ (M * (N + 3) * (P.α + V))) :=
          mul_lt_mul_of_pos_left hcomb_r (by positivity)
      _ = (M_N ^ T * (5 : ℝ) ^ (M * (N + 3))) * (P.p : ℝ) ^ (M * (N + 3) * (P.α + V)) := by ring
      _ < ((D : ℝ) ^ T * (D : ℝ)) * (P.p : ℝ) ^ (M * (N + 3) * (P.α + V)) :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN_T (by positivity))
            (mul_lt_mul_of_pos_left h5_lt_D (by positivity))) (by positivity)
      _ = (D : ℝ) ^ (T + 1) * (P.p : ℝ) ^ (M * (N + 3) * (P.α + V)) := by rw [← pow_succ]
  have hα_lt : P.α < α_max := by
    have hD_lt_pD : D < P.p ^ D := lt_of_lt_of_le (pow_five_gt_lbrtsk D) (Nat.pow_le_pow_left hp5 D)
    have hpow_nat : P.p ^ (M * P.α) < P.p ^ (D * (T + 1)) := by
      have hD_r : (D : ℝ) < (P.p : ℝ) ^ D := by
        have hcast : (D : ℝ) < ((P.p ^ D : ℕ) : ℝ) := Nat.cast_lt.mpr hD_lt_pD
        rwa [Nat.cast_pow] at hcast
      have hr : (P.p : ℝ) ^ (M * P.α) < (P.p : ℝ) ^ (D * (T + 1)) := calc
        (P.p : ℝ) ^ (M * P.α) < (D : ℝ) ^ (T + 1) := hp_Mα
        _ < ((P.p : ℝ) ^ D) ^ (T + 1) :=
            pow_lt_pow_left₀ hD_r (Nat.cast_nonneg D) (Nat.succ_ne_zero T)
        _ = (P.p : ℝ) ^ (D * (T + 1)) := by rw [← pow_mul]
      exact (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_pow, Nat.cast_pow]; exact hr)
    have hexp : M * P.α < D * (T + 1) := (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp hpow_nat
    exact no_walk_alpha_lt_lbrtsk hM2 hD2 hT_sq hexp
  have hT_le : T ≤ 2 * (2 * M + 1) * α_max := by
    have hα_pos : 1 ≤ α_max := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hα_lt)
    have hsq : T ^ 2 ≤ (2 * (2 * M + 1) * α_max) ^ 2 := by
      calc T ^ 2 ≤ 4 * (2 * M + 1) ^ 2 * P.α := hT_sq
        _ ≤ 4 * (2 * M + 1) ^ 2 * α_max := Nat.mul_le_mul_left _ hα_lt.le
        _ ≤ 4 * (2 * M + 1) ^ 2 * (α_max * α_max) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left α_max hα_pos)
        _ = (2 * (2 * M + 1) * α_max) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
  have hn_lt_B : n < B := by
    have hM_ne : M ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hM2)
    have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hD2)
    have hn_M : (n : ℝ) ^ M < ((D ^ (3 * (2 * (2 * M + 1) * α_max + 1)) : ℕ) : ℝ) ^ M := by
      have hn3 : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by exact_mod_cast n_lt_p_pow_three_alpha_lbrtsk P hm_lt
      have h3T : 3 * (T + 1) ≤ 3 * (2 * (2 * M + 1) * α_max + 1) :=
        Nat.mul_le_mul_left 3 (Nat.add_le_add_right hT_le 1)
      calc (n : ℝ) ^ M < ((P.p : ℝ) ^ (3 * P.α)) ^ M := pow_lt_pow_left₀ hn3 (Nat.cast_nonneg _) hM_ne
        _ = ((P.p : ℝ) ^ (M * P.α)) ^ 3 := by rw [← pow_mul, ← pow_mul, show 3 * P.α * M = M * P.α * 3 by ring]
        _ < ((D : ℝ) ^ (T + 1)) ^ 3 := pow_lt_pow_left₀ hp_Mα (by positivity) (by decide)
        _ = (D : ℝ) ^ (3 * (T + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ (D : ℝ) ^ (3 * (2 * (2 * M + 1) * α_max + 1)) := pow_le_pow_right₀ hD_ge1 h3T
        _ ≤ ((D : ℝ) ^ (3 * (2 * (2 * M + 1) * α_max + 1))) ^ M :=
            le_self_pow₀ (one_le_pow₀ hD_ge1) hM_ne
        _ = ((D ^ (3 * (2 * (2 * M + 1) * α_max + 1)) : ℕ) : ℝ) ^ M := by push_cast; rfl
    have hn_lt_D : n < D ^ (3 * (2 * (2 * M + 1) * α_max + 1)) :=
      Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ M (by positivity) hn_M)
    have hD_le_B : D ^ (3 * (2 * (2 * M + 1) * α_max + 1)) + 1 ≤ B := le_max_right _ _
    exact lt_of_lt_of_le (Nat.lt_succ_of_lt hn_lt_D) hD_le_B
  exact hnot_lt hn_lt_B

/-! ### Block 4 — Fixed `k = 2, 3` `JointRadicalBoundStmt`: All Dominant Cycles, Covers, Bounded `v_max` & Bounded In-Degree -/

private theorem not_dvd_own_cofactor_lbrtsk {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimagesSqfreeS P) : ¬ (q ∣ lockBCofactor P q) := by
  intro hdvd
  obtain ⟨hqp, _, hq3, _, _, _, _⟩ := sqfreeS_mem_props_lbrtsk hodd P hq
  have hq_phi : q ∣ q ^ 2 + q + 1 :=
    dvd_trans hdvd ⟨P.p ^ (q ^ 2 + q + 1).factorization P.p, by
      rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)).symm⟩
  have hq_q2 : q ∣ q ^ 2 + q := ⟨q + 1, by ring⟩
  have hq1 : q ∣ 1 := (Nat.dvd_add_right hq_q2).mp hq_phi
  have := Nat.le_of_dvd (by decide) hq1; omega

/-- **Block 4 — Thm 4.1 (`k = 2` Two-Cycle Zero-`q` `JRB`, Independent of `|S_p|`)**:
Under `JointRadicalBoundStmt`, for every `η > 0`, there exist fixed `Poly ≠ 0` (`Fin 2`) and
`C > 0` such that for any distinct `q₁, q₂ ∈ eulerPreimagesSqfreeS P` forming a 2-cycle
(`q₁ ∣ lockBCofactor P q₂ ∧ q₂ ∣ lockBCofactor P q₁`), off `Poly(1 / q₁³, 1 / q₂³) = 0`:
`(P.p : ℝ) ^ (v₁ + v₂ - 1) < (C / 2) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * η)` (ZERO `q` factor on RHS!). -/
theorem lockB_k2_two_cycle_jrb (hJ : JointRadicalBoundStmt) (η : ℝ) (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin 2) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n) (q₁ q₂ : ℕ),
        q₁ ∈ eulerPreimagesSqfreeS P → q₂ ∈ eulerPreimagesSqfreeS P → q₁ ≠ q₂ →
        q₁ ∣ lockBCofactor P q₂ → q₂ ∣ lockBCofactor P q₁ →
        MvPolynomial.aeval
          (fun idx : Fin 2 ↦ match idx with
            | 0 => (1 : ℚ) / (q₁ : ℚ) ^ 3
            | 1 => (1 : ℚ) / (q₂ : ℚ) ^ 3) Poly ≠ 0 →
        let v₁ := (q₁ ^ 2 + q₁ + 1).factorization P.p
        let v₂ := (q₂ ^ 2 + q₂ + 1).factorization P.p
        (P.p : ℝ) ^ (v₁ + v₂ - 1) < (C / 2) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * η) := by
  obtain ⟨Poly, C, hPoly, hC, hbound⟩ := hJ 2 η hη
  refine ⟨Poly, C, hPoly, hC, ?_⟩
  intro n hodd P q₁ q₂ hq₁ hq₂ _ hq₁_dvd hq₂_dvd hne_poly v₁ v₂
  obtain ⟨hq₁_p, hq₁_o, hq₁3, _, _, _, hv₁1⟩ := sqfreeS_mem_props_lbrtsk hodd P hq₁
  obtain ⟨hq₂_p, hq₂_o, hq₂3, _, _, _, hv₂1⟩ := sqfreeS_mem_props_lbrtsk hodd P hq₂
  have hq₁1 : q₁ - 1 = 2 * ((q₁ - 1) / 2) := by obtain ⟨t, ht⟩ := hq₁_o; omega
  have hq₂1 : q₂ - 1 = 2 * ((q₂ - 1) / 2) := by obtain ⟨t, ht⟩ := hq₂_o; omega
  set t₁ := lockBCofactor P q₁
  set t₂ := lockBCofactor P q₂
  have ht₁_eq : P.p ^ v₁ * t₁ = q₁ ^ 2 + q₁ + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  have ht₂_eq : P.p ^ v₂ * t₂ = q₂ ^ 2 + q₂ + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  obtain ⟨t₁', ht₁'⟩ := hq₂_dvd
  obtain ⟨t₂', ht₂'⟩ := hq₁_dvd
  have ht₁'_pos : 0 < t₁' := Nat.pos_of_ne_zero fun h0 ↦ by rw [ht₁', h0, mul_zero, mul_zero] at ht₁_eq; omega
  have ht₂'_pos : 0 < t₂' := Nat.pos_of_ne_zero fun h0 ↦ by rw [ht₂', h0, mul_zero, mul_zero] at ht₂_eq; omega
  let a : Fin 2 → ℕ := fun _ ↦ 1
  let b : Fin 2 → ℕ := fun idx ↦ match idx with
    | 0 => (q₁ - 1) * (q₁ ^ 2 + q₁ + 1)
    | 1 => (q₂ - 1) * (q₂ ^ 2 + q₂ + 1)
  let c : Fin 2 → ℕ := fun idx ↦ match idx with
    | 0 => q₁ ^ 3
    | 1 => q₂ ^ 3
  have habc : ∀ idx, a idx + b idx = c idx := fun idx ↦ by
    fin_cases idx
    · simpa only [a, b, c, sigma_sq_eq_phi3_lbrtsk hq₁_p] using one_add_pred_mul_sigma_one_prime_pow hq₁_p 2
    · simpa only [a, b, c, sigma_sq_eq_phi3_lbrtsk hq₂_p] using one_add_pred_mul_sigma_one_prime_pow hq₂_p 2
  have hpt : (fun idx : Fin 2 ↦ (a idx : ℚ) / (c idx : ℚ)) =
      (fun idx : Fin 2 ↦ match idx with
        | 0 => (1 : ℚ) / (q₁ : ℚ) ^ 3
        | 1 => (1 : ℚ) / (q₂ : ℚ) ^ 3) := by
    funext idx; fin_cases idx <;> simp [a, c]
  have hJ_ineq := hbound a b c (fun _ ↦ Nat.zero_lt_one)
    (fun idx ↦ by fin_cases idx <;> exact Nat.mul_pos (by omega) (by positivity))
    habc (fun _ ↦ Nat.coprime_one_left _) (hpt ▸ hne_poly)
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hJ_ineq
  dsimp only [a, b, c] at hJ_ineq
  set R_joint := radical ((1 * ((q₁ - 1) * (q₁ ^ 2 + q₁ + 1)) * q₁ ^ 3) *
    (1 * ((q₂ - 1) * (q₂ ^ 2 + q₂ + 1)) * q₂ ^ 3))
  set M := 2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₁ * q₂ * t₁' * t₂'
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) P.hp_prime.pos) hq₁_p.pos)
    hq₂_p.pos) ht₁'_pos) ht₂'_pos
  have hR_le_M : R_joint ≤ M := radical_le_of_primeFactors_dvd hM_pos fun r hr ↦ by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rw [one_mul, one_mul] at hrd
    have h2M : 2 ∣ M := ⟨((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₁ * q₂ * t₁' * t₂', by dsimp [M]; ring⟩
    have hpM : P.p ∣ M := ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * q₁ * q₂ * t₁' * t₂', by dsimp [M]; ring⟩
    have hq₁M : q₁ ∣ M := ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₂ * t₁' * t₂', by dsimp [M]; ring⟩
    have hq₂M : q₂ ∣ M := ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₁ * t₁' * t₂', by dsimp [M]; ring⟩
    rcases hrp.dvd_mul.mp hrd with h0 | h1
    · rcases hrp.dvd_mul.mp h0 with h0b | h0c
      · rcases hrp.dvd_mul.mp h0b with hq1 | hphi
        · rw [hq₁1] at hq1
          rcases hrp.dvd_mul.mp hq1 with h2 | hh
          · exact dvd_trans h2 h2M
          · exact dvd_trans hh ⟨2 * ((q₂ - 1) / 2) * P.p * q₁ * q₂ * t₁' * t₂', by dsimp [M]; ring⟩
        · rw [← ht₁_eq, ht₁'] at hphi
          rcases hrp.dvd_mul.mp hphi with hpv | hqt
          · exact dvd_trans (hrp.dvd_of_dvd_pow hpv) hpM
          · rcases hrp.dvd_mul.mp hqt with hq₂d | ht'
            · exact dvd_trans hq₂d hq₂M
            · exact dvd_trans ht' ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₁ * q₂ * t₂', by dsimp [M]; ring⟩
      · exact dvd_trans (hrp.dvd_of_dvd_pow h0c) hq₁M
    · rcases hrp.dvd_mul.mp h1 with h1b | h1c
      · rcases hrp.dvd_mul.mp h1b with hq1 | hphi
        · rw [hq₂1] at hq1
          rcases hrp.dvd_mul.mp hq1 with h2 | hh
          · exact dvd_trans h2 h2M
          · exact dvd_trans hh ⟨2 * ((q₁ - 1) / 2) * P.p * q₁ * q₂ * t₁' * t₂', by dsimp [M]; ring⟩
        · rw [← ht₂_eq, ht₂'] at hphi
          rcases hrp.dvd_mul.mp hphi with hpv | hqt
          · exact dvd_trans (hrp.dvd_of_dvd_pow hpv) hpM
          · rcases hrp.dvd_mul.mp hqt with hq₁d | ht'
            · exact dvd_trans hq₁d hq₁M
            · exact dvd_trans ht' ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₁ * q₂ * t₁', by dsimp [M]; ring⟩
      · exact dvd_trans (hrp.dvd_of_dvd_pow h1c) hq₂M
  have h2R_lt : 2 * R_joint * P.p ^ (v₁ + v₂ - 1) < (q₁ * q₂) ^ 3 := by
    have hp_mul : P.p * P.p ^ (v₁ + v₂ - 1) = P.p ^ v₁ * P.p ^ v₂ := by
      rw [← pow_succ', show v₁ + v₂ - 1 + 1 = v₁ + v₂ by omega, pow_add]
    have hM_eq : 2 * M * P.p ^ (v₁ + v₂ - 1) =
        ((q₁ - 1) * (q₁ ^ 2 + q₁ + 1)) * ((q₂ - 1) * (q₂ ^ 2 + q₂ + 1)) := by
      calc 2 * M * P.p ^ (v₁ + v₂ - 1)
          = (2 * ((q₁ - 1) / 2)) * (2 * ((q₂ - 1) / 2)) *
              (P.p * P.p ^ (v₁ + v₂ - 1)) * (q₂ * t₁') * (q₁ * t₂') := by dsimp only [M]; ring
        _ = (q₁ - 1) * (q₂ - 1) * (P.p ^ v₁ * P.p ^ v₂) * t₁ * t₂ := by
            rw [← hq₁1, ← hq₂1, hp_mul, ← ht₁', ← ht₂']
        _ = ((q₁ - 1) * (P.p ^ v₁ * t₁)) * ((q₂ - 1) * (P.p ^ v₂ * t₂)) := by ring
        _ = ((q₁ - 1) * (q₁ ^ 2 + q₁ + 1)) * ((q₂ - 1) * (q₂ ^ 2 + q₂ + 1)) := by rw [ht₁_eq, ht₂_eq]
    have hb₁_lt : (q₁ - 1) * (q₁ ^ 2 + q₁ + 1) < q₁ ^ 3 := by have := habc 0; dsimp [a, b, c] at this; omega
    have hb₂_lt : (q₂ - 1) * (q₂ ^ 2 + q₂ + 1) < q₂ ^ 3 := by have := habc 1; dsimp [a, b, c] at this; omega
    calc 2 * R_joint * P.p ^ (v₁ + v₂ - 1)
        ≤ 2 * M * P.p ^ (v₁ + v₂ - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hR_le_M)
      _ = ((q₁ - 1) * (q₁ ^ 2 + q₁ + 1)) * ((q₂ - 1) * (q₂ ^ 2 + q₂ + 1)) := hM_eq
      _ < q₁ ^ 3 * q₂ ^ 3 := Nat.mul_lt_mul'' hb₁_lt hb₂_lt
      _ = (q₁ * q₂) ^ 3 := by ring
  set X : ℝ := ((q₁ * q₂ : ℕ) : ℝ) ^ 3
  have hX_pos : 0 < X := by positivity
  have hJ_X : X ^ (1 - η) ≤ C * (R_joint : ℝ) := by
    have hX_eq : ((q₁ ^ 3 : ℕ) : ℝ) * ((q₂ ^ 3 : ℕ) : ℝ) = X := by dsimp only [X]; push_cast; ring
    rwa [← hX_eq]
  have hX_split : X = X ^ (1 - η) * X ^ η := by
    rw [← Real.rpow_add hX_pos]; ring_nf; exact (Real.rpow_one X).symm
  have hX_eta : X ^ η = ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * η) := by
    dsimp only [X]
    rw [← Real.rpow_natCast ((q₁ * q₂ : ℕ) : ℝ) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2p_lt : 2 * (P.p : ℝ) ^ (v₁ + v₂ - 1) < C * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * η) := by
    refine lt_of_mul_lt_mul_right (a := X ^ (1 - η)) ?_ (Real.rpow_pos_of_pos hX_pos (1 - η)).le
    have hR_real : 2 * (R_joint : ℝ) * (P.p : ℝ) ^ (v₁ + v₂ - 1) < X := by
      dsimp only [X]; exact_mod_cast h2R_lt
    calc 2 * (P.p : ℝ) ^ (v₁ + v₂ - 1) * X ^ (1 - η)
        ≤ 2 * (P.p : ℝ) ^ (v₁ + v₂ - 1) * (C * (R_joint : ℝ)) := mul_le_mul_of_nonneg_left hJ_X (by positivity)
      _ = C * (2 * (R_joint : ℝ) * (P.p : ℝ) ^ (v₁ + v₂ - 1)) := by ring
      _ < C * X := mul_lt_mul_of_pos_left hR_real hC
      _ = C * (X ^ (1 - η) * X ^ η) := by rw [← hX_split]
      _ = (C * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * η)) * X ^ (1 - η) := by rw [hX_eta]; ring
  linarith

/-! #### Reusable Block 4 Engine (Master Complement Bounds, `N⁻` Monotonicity, `S_out`, `k = 2` & `k = 3` Fiber Bounds) -/

private theorem sqfreeS_prod_lt_p_pow_alpha_lbrtsk {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    (∏ q ∈ eulerPreimagesSqfreeS P, q) < P.p ^ P.α := by
  have hQ1 := sqfreeS_prod_mul_p_sq_sub_one_lt_pure_nat hodd P hα5
  have hp5 := p_ge_five_lbrtsk P
  have hp_le : P.p ≤ P.p ^ 2 - 1 := by
    have : 25 ≤ P.p ^ 2 := by nlinarith
    zify [show 1 ≤ P.p ^ 2 by omega]; nlinarith
  refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
  calc P.p * ∏ q ∈ eulerPreimagesSqfreeS P, q
      ≤ (P.p ^ 2 - 1) * ∏ q ∈ eulerPreimagesSqfreeS P, q := Nat.mul_le_mul_right _ hp_le
    _ < P.p ^ (P.α + 1) := hQ1
    _ = P.p * P.p ^ P.α := by rw [pow_succ, mul_comm]

private theorem master_Q_lower_and_upper_abc_lbrtsk (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {N : ℕ} (hN1 : 1 ≤ N) :
    ∃ L_N : ℕ, 1 ≤ L_N ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
        ∀ A ⊆ eulerPreimagesSqfreeS P,
          (∃ t : ℕ, t ^ 2 ≤ 4 * P.α ∧
            (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P A) ≤
              (P.p : ℝ) ^ ((N + 1 + L_N) * t) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3)) ∧
          (∃ t : ℕ, t ^ 2 ≤ 4 * P.α ∧
            (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) *
                ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3) ≤
              (P.p : ℝ) ^ ((N + 3) * P.α + (N + 1) * eulerPreimagesValSum P A +
                (N + 1 + L_N) * t)) := by
  classical
  set C_N : ℝ := 6 * K (1 / (N : ℝ)) ^ N * ((7 : ℝ) / 2) ^ (N + 1)
  set M_N : ℝ := max 1 C_N
  obtain ⟨L_N, hLN1, hMN_le⟩ : ∃ L_N : ℕ, 1 ≤ L_N ∧ M_N ≤ (5 : ℝ) ^ L_N := by
    refine ⟨Nat.ceil M_N + 1, by omega, ?_⟩
    have h1 : M_N ≤ (Nat.ceil M_N : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil M_N : ℝ) < ((Nat.ceil M_N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : ((Nat.ceil M_N + 1 : ℕ) : ℝ) < (5 : ℝ) ^ (Nat.ceil M_N + 1) := by
      exact_mod_cast pow_five_gt_lbrtsk (Nat.ceil M_N + 1)
    linarith
  refine ⟨L_N, hLN1, fun {n} hodd P hα5 A hA ↦ ?_⟩
  have hp5 := p_ge_five_lbrtsk P
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
  have hCN_le : C_N ≤ M_N := le_max_right _ _
  have hMN_le_p : M_N ≤ (P.p : ℝ) ^ L_N :=
    le_trans hMN_le (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp5) L_N)
  have hlower : ∀ U ⊆ eulerPreimagesSqfreeS P,
      ∃ t : ℕ, t ^ 2 ≤ 4 * P.α ∧
        (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P U) ≤
          (P.p : ℝ) ^ ((N + 1 + L_N) * t) * ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3) := by
    intro U hU
    have hrt := record_telescoping_abc_master K hABC hN1 hodd P U hU
    dsimp only at hrt
    set t := (phi3RecordSet P.p (phi3BranchLo P.p U) ∪ phi3RecordSet P.p (phi3BranchHi P.p U)).card
    obtain ⟨_, ht_V, ht_q, htel⟩ := hrt
    change t ≤ eulerPreimagesValSum P U at ht_V
    change t ^ 2 + 2 * t ≤ 4 * eulerPreimagesValSum P U at ht_q
    have hVU_le : eulerPreimagesValSum P U ≤ P.α := (sqfreeS_val_sum_eq_lbrtsk P U hU).2.2.2
    refine ⟨t, by omega, ?_⟩
    have hfac1 : (1 : ℝ) ≤ ((2 ^ (U.card - t) *
        ∏ w ∈ U.image (fun q ↦ (q ^ 2 + q + 1).factorization P.p),
          (((U.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = w)).card - 2) / 2).factorial ^ 2 : ℕ) : ℝ) ^ (N + 3) := by
      refine one_le_pow₀ ?_
      exact_mod_cast Nat.mul_pos (pow_pos (by decide) _)
        (Finset.prod_pos fun _ _ ↦ pow_pos (Nat.factorial_pos _) 2)
    have hQ_cast : (∏ q ∈ U, (q : ℝ)) = ((∏ q ∈ U, q : ℕ) : ℝ) := by rw [Nat.cast_prod]
    rw [hQ_cast] at htel
    have h1 : (P.p : ℝ) ^ ((N + 1) * (eulerPreimagesValSum P U - t)) ≤
        (P.p : ℝ) ^ (L_N * t) * ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3) := by
      have hCN_p : C_N ^ t ≤ (P.p : ℝ) ^ (L_N * t) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (le_trans hCN_le hMN_le_p) t
      calc (P.p : ℝ) ^ ((N + 1) * (eulerPreimagesValSum P U - t))
          = 1 * (P.p : ℝ) ^ ((N + 1) * (eulerPreimagesValSum P U - t)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hfac1 (by positivity)
        _ ≤ C_N ^ t * ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3) := htel
        _ ≤ (P.p : ℝ) ^ (L_N * t) * ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3) :=
            mul_le_mul_of_nonneg_right hCN_p (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (P.p : ℝ) ^ ((N + 1) * t))
    have hL_eq : (P.p : ℝ) ^ ((N + 1) * t) * (P.p : ℝ) ^ ((N + 1) * (eulerPreimagesValSum P U - t)) =
        (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P U) := by
      rw [← pow_add, ← mul_add, add_comm t, Nat.sub_add_cancel ht_V]
    have hR_eq : (P.p : ℝ) ^ ((N + 1) * t) * ((P.p : ℝ) ^ (L_N * t) * ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3)) =
        (P.p : ℝ) ^ ((N + 1 + L_N) * t) * ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3) := by
      rw [← mul_assoc, ← pow_add, ← add_mul]
    rwa [hL_eq, hR_eq] at hmul
  refine ⟨hlower A hA, ?_⟩
  obtain ⟨t, ht_sq, hlow_comp⟩ := hlower (eulerPreimagesSqfreeS P \ A) Finset.sdiff_subset
  refine ⟨t, ht_sq, ?_⟩
  have hV_split : eulerPreimagesValSum P (eulerPreimagesSqfreeS P \ A) + eulerPreimagesValSum P A =
      eulerPreimagesValSum P (eulerPreimagesSqfreeS P) := by
    unfold eulerPreimagesValSum; exact Finset.sum_sdiff hA
  have hQ_split : (∏ q ∈ eulerPreimagesSqfreeS P \ A, q) * (∏ q ∈ A, q) =
      ∏ q ∈ eulerPreimagesSqfreeS P, q := Finset.prod_sdiff hA
  have hQ_lt : ((∏ q ∈ eulerPreimagesSqfreeS P, q : ℕ) : ℝ) ≤ (P.p : ℝ) ^ P.α := by
    exact_mod_cast (sqfreeS_prod_lt_p_pow_alpha_lbrtsk hodd P hα5).le
  calc (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) *
          ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3)
      = (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P A) *
          ((P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesSqfreeS P \ A)) *
            ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3)) := by
          rw [← hV_split, mul_add, pow_add]; ring
    _ ≤ (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P A) *
          (((P.p : ℝ) ^ ((N + 1 + L_N) * t) *
              ((∏ q ∈ eulerPreimagesSqfreeS P \ A, q : ℕ) : ℝ) ^ (N + 3)) *
            ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlow_comp (by positivity)) (by positivity)
    _ = (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P A + (N + 1 + L_N) * t) *
          ((∏ q ∈ eulerPreimagesSqfreeS P, q : ℕ) : ℝ) ^ (N + 3) := by
          rw [pow_add, ← hQ_split, Nat.cast_mul, mul_pow]; ring
    _ ≤ (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P A + (N + 1 + L_N) * t) *
          ((P.p : ℝ) ^ P.α) ^ (N + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQ_lt _) (by positivity)
    _ = (P.p : ℝ) ^ ((N + 3) * P.α + (N + 1) * eulerPreimagesValSum P A + (N + 1 + L_N) * t) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring

private theorem valuation_preimage_le_image_abc_lbrtsk (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {N : ℕ} (hN1 : 1 ≤ N) :
    ∃ L_N : ℕ, 1 ≤ L_N ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
        ∀ U W, U ⊆ eulerPreimagesSqfreeS P → W ⊆ eulerPreimagesSqfreeS P →
          (∀ u ∈ U, ∃ w ∈ W, u ∣ lockBCofactor P w) →
          ∃ T : ℕ, T ^ 2 ≤ 36 * P.α ∧
            (N + 1) * eulerPreimagesValSum P U +
              2 * (N + 1) * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ≤
            (N + 1) * eulerPreimagesValSum P W + 2 * (N + 3) * P.α +
              (N + 1 + L_N) * T + (N + 3) := by
  obtain ⟨L_N, hLN1, hmaster⟩ := master_Q_lower_and_upper_abc_lbrtsk K hABC hN1
  refine ⟨L_N, hLN1, fun {n} hodd P hα5 U W hU hW hpre ↦ ?_⟩
  have hp5 := p_ge_five_lbrtsk P
  set V := eulerPreimagesValSum P (eulerPreimagesSqfreeS P)
  set V_U := eulerPreimagesValSum P U
  set V_W := eulerPreimagesValSum P W
  set Q_U := ∏ q ∈ U, q
  set Q_W := ∏ q ∈ W, q
  set T_W := ∏ w ∈ W, lockBCofactor P w
  have hTW_pos : 0 < T_W := Finset.prod_pos fun w _ ↦ by
    have hmul : P.p ^ (w ^ 2 + w + 1).factorization P.p * lockBCofactor P w = w ^ 2 + w + 1 :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hQU_le_TW : Q_U ≤ T_W := Nat.le_of_dvd hTW_pos
    (prod_primes_dvd_of_dvd_lbrtsk U (fun u hu ↦ (sqfreeS_mem_props_lbrtsk hodd P (hU hu)).1)
      fun u hu ↦ by
        obtain ⟨w, hw, huw⟩ := hpre u hu
        exact dvd_trans huw (Finset.dvd_prod_of_mem (fun x ↦ lockBCofactor P x) hw))
  obtain ⟨hQW_eq, hW_prod, _, _⟩ := sqfreeS_val_sum_eq_lbrtsk P W hW
  have hmir := (eulerPreimages_product_miracle_pure_nat P W
    (Finset.Subset.trans hW (sqfreeS_subset_m_lbrtsk P))).1
  rw [hQW_eq, hW_prod] at hmir
  have hmir_nat : P.p ^ V_W * Q_U < P.p * Q_W ^ 2 := calc
    P.p ^ V_W * Q_U ≤ P.p ^ V_W * T_W := Nat.mul_le_mul_left _ hQU_le_TW
    _ < 2 * Q_W ^ 2 := hmir
    _ ≤ P.p * Q_W ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hmir_pow : (P.p : ℝ) ^ ((N + 1) * V_W) * (Q_U : ℝ) ^ (N + 3) ≤
      (P.p : ℝ) ^ (N + 3) * ((Q_W : ℝ) ^ (N + 3)) ^ 2 := by
    have hcast : (P.p : ℝ) ^ V_W * (Q_U : ℝ) ≤ (P.p : ℝ) * (Q_W : ℝ) ^ 2 := by exact_mod_cast hmir_nat.le
    have hpow := pow_le_pow_left₀ (by positivity) hcast (N + 3)
    have hL : ((P.p : ℝ) ^ V_W * (Q_U : ℝ)) ^ (N + 3) = (P.p : ℝ) ^ ((N + 3) * V_W) * (Q_U : ℝ) ^ (N + 3) := by
      rw [mul_pow, ← pow_mul, mul_comm V_W (N + 3)]
    have hR : ((P.p : ℝ) * (Q_W : ℝ) ^ 2) ^ (N + 3) = (P.p : ℝ) ^ (N + 3) * ((Q_W : ℝ) ^ (N + 3)) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm 2 (N + 3), pow_mul]
    rw [hL, hR] at hpow
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp_ge1
      (Nat.mul_le_mul_right V_W (by omega : N + 1 ≤ N + 3))) (by positivity)) hpow
  obtain ⟨t₁, ht₁_sq, hlow_U⟩ := (hmaster hodd P hα5 U hU).1
  obtain ⟨t₂, ht₂_sq, hup_W⟩ := (hmaster hodd P hα5 W hW).2
  set T := t₁ + 2 * t₂
  have hT_sq : T ^ 2 ≤ 36 * P.α := by
    have h12 : t₁ * t₂ ≤ 4 * P.α := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
      (by rw [mul_pow, sq (4 * P.α)]; exact Nat.mul_le_mul ht₁_sq ht₂_sq)
    calc T ^ 2 = t₁ ^ 2 + 4 * (t₁ * t₂) + 4 * t₂ ^ 2 := by dsimp only [T]; ring
      _ ≤ 4 * P.α + 4 * (4 * P.α) + 4 * (4 * P.α) := by omega
      _ = 36 * P.α := by ring
  refine ⟨T, hT_sq, ?_⟩
  have hup_W2 : (P.p : ℝ) ^ ((N + 1) * V * 2) * ((Q_W : ℝ) ^ (N + 3)) ^ 2 ≤
      (P.p : ℝ) ^ (((N + 3) * P.α + (N + 1) * V_W + (N + 1 + L_N) * t₂) * 2) := by
    have h := pow_le_pow_left₀ (by positivity) hup_W 2
    rw [mul_pow, ← pow_mul (P.p : ℝ), ← pow_mul (P.p : ℝ)] at h
    exact h
  have hp_ineq : (P.p : ℝ) ^ ((N + 1) * V_U + (N + 1) * V_W + 2 * (N + 1) * V) ≤
      (P.p : ℝ) ^ ((N + 1) * V_W + ((N + 1) * V_W + 2 * (N + 3) * P.α + (N + 1 + L_N) * T + (N + 3))) := by
    calc (P.p : ℝ) ^ ((N + 1) * V_U + (N + 1) * V_W + 2 * (N + 1) * V)
        = (P.p : ℝ) ^ ((N + 1) * V_U) *
            ((P.p : ℝ) ^ ((N + 1) * V_W) * (P.p : ℝ) ^ ((N + 1) * V * 2)) := by
            rw [pow_add, pow_add, mul_comm ((N + 1) * V) 2, mul_assoc 2, mul_assoc]
      _ ≤ ((P.p : ℝ) ^ ((N + 1 + L_N) * t₁) * (Q_U : ℝ) ^ (N + 3)) *
            ((P.p : ℝ) ^ ((N + 1) * V_W) * (P.p : ℝ) ^ ((N + 1) * V * 2)) :=
            mul_le_mul_of_nonneg_right hlow_U (by positivity)
      _ = (P.p : ℝ) ^ ((N + 1 + L_N) * t₁) * (P.p : ℝ) ^ ((N + 1) * V * 2) *
            ((P.p : ℝ) ^ ((N + 1) * V_W) * (Q_U : ℝ) ^ (N + 3)) := by ring
      _ ≤ (P.p : ℝ) ^ ((N + 1 + L_N) * t₁) * (P.p : ℝ) ^ ((N + 1) * V * 2) *
            ((P.p : ℝ) ^ (N + 3) * ((Q_W : ℝ) ^ (N + 3)) ^ 2) :=
            mul_le_mul_of_nonneg_left hmir_pow (by positivity)
      _ = (P.p : ℝ) ^ ((N + 1 + L_N) * t₁) * (P.p : ℝ) ^ (N + 3) *
            ((P.p : ℝ) ^ ((N + 1) * V * 2) * ((Q_W : ℝ) ^ (N + 3)) ^ 2) := by ring
      _ ≤ (P.p : ℝ) ^ ((N + 1 + L_N) * t₁) * (P.p : ℝ) ^ (N + 3) *
            (P.p : ℝ) ^ (((N + 3) * P.α + (N + 1) * V_W + (N + 1 + L_N) * t₂) * 2) :=
            mul_le_mul_of_nonneg_left hup_W2 (by positivity)
      _ = (P.p : ℝ) ^ ((N + 1) * V_W + ((N + 1) * V_W + 2 * (N + 3) * P.α + (N + 1 + L_N) * T + (N + 3))) := by
            rw [← pow_add, ← pow_add]; congr 1; dsimp only [T]; ring
  have hnat : P.p ^ ((N + 1) * V_U + (N + 1) * V_W + 2 * (N + 1) * V) ≤
      P.p ^ ((N + 1) * V_W + ((N + 1) * V_W + 2 * (N + 3) * P.α + (N + 1 + L_N) * T + (N + 3))) :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow, Nat.cast_pow]; exact hp_ineq)
  have hexp := (Nat.pow_le_pow_iff_right P.hp_prime.one_lt).mp hnat
  omega

private theorem s_out_val_bound_abc_lbrtsk (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {N : ℕ} (hN1 : 1 ≤ N) :
    ∃ L_N : ℕ, 1 ≤ L_N ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), 5 ≤ P.α → P.m < P.p ^ P.α →
        ∃ T : ℕ, T ^ 2 ≤ 36 * P.α ∧
          (N + 1) * eulerPreimagesValSum P (lockBCofactorSOut P) +
            2 * (N + 1) * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ≤
          (N + 3) * (P.α + eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 1) +
            (N + 1 + L_N) * T := by
  obtain ⟨L_N, hLN1, hmaster⟩ := master_Q_lower_and_upper_abc_lbrtsk K hABC hN1
  refine ⟨L_N, hLN1, fun {n} hodd P hα5 hm_lt ↦ ?_⟩
  have hp5 := p_ge_five_lbrtsk P
  set S1 := eulerPreimagesSqfreeS P
  set S_out := lockBCofactorSOut P
  set V := eulerPreimagesValSum P S1
  set V_out := eulerPreimagesValSum P S_out
  set Q := ∏ q ∈ S1, q
  set Q_out := ∏ q ∈ S_out, q
  set T_all := ∏ w ∈ S1, lockBCofactor P w
  set U_out := (P.s * P.u ^ 2) / T_all
  obtain ⟨hT_dvd, hU_ub, _⟩ := lockB_cofactor_Uout_master_pure_nat P hm_lt
  have hTU_eq : T_all * U_out = P.s * P.u ^ 2 := Nat.mul_div_cancel' hT_dvd
  have hU_pos : 0 < U_out := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hTU_eq; have := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2); omega
  have hQout_le_U : Q_out ≤ U_out := Nat.le_of_dvd hU_pos
    (prod_primes_dvd_of_dvd_lbrtsk S_out
      (fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (Finset.filter_subset _ _ hq)).1)
      fun q hq ↦ by
        have hqS := (Finset.mem_filter.mp hq).1
        have hq_not_T := (Finset.mem_filter.mp hq).2
        have hqp := (sqfreeS_mem_props_lbrtsk hodd P hqS).1
        have hq_TU : q ∣ T_all * U_out :=
          hTU_eq.symm ▸ dvd_mul_of_dvd_left (sqfreeS_mem_props_lbrtsk hodd P hqS).2.2.2.1 _
        exact (hqp.dvd_mul.mp hq_TU).resolve_left hq_not_T)
  have hQout_Q2 : Q_out * Q ^ 2 < P.p ^ (P.α + V + 1) := by
    have h4 : 4 * P.p ≤ 5 * (P.p - 1) := by omega
    refine Nat.lt_of_mul_lt_mul_right (a := 4 * P.p) ?_
    calc Q_out * Q ^ 2 * (4 * P.p) = (4 * P.p) * (Q_out * Q ^ 2) := by ring
      _ ≤ (5 * (P.p - 1)) * (U_out * Q ^ 2) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ hQout_le_U)
      _ = 5 * ((P.p - 1) * U_out * Q ^ 2) := by ring
      _ < 5 * (2 * P.p ^ (P.α + V + 1)) := Nat.mul_lt_mul_of_pos_left hU_ub (by decide)
      _ = 10 * P.p ^ (P.α + V + 1) := by ring
      _ ≤ (4 * P.p) * P.p ^ (P.α + V + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = P.p ^ (P.α + V + 1) * (4 * P.p) := by ring
  obtain ⟨t₁, ht₁_sq, hlow_out⟩ := (hmaster hodd P hα5 S_out (Finset.filter_subset _ _)).1
  obtain ⟨t₂, ht₂_sq, hlow_S1⟩ := (hmaster hodd P hα5 S1 (Finset.Subset.refl _)).1
  set T := t₁ + 2 * t₂
  have hT_sq : T ^ 2 ≤ 36 * P.α := by
    have h12 : t₁ * t₂ ≤ 4 * P.α := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
      (by rw [mul_pow, sq (4 * P.α)]; exact Nat.mul_le_mul ht₁_sq ht₂_sq)
    calc T ^ 2 = t₁ ^ 2 + 4 * (t₁ * t₂) + 4 * t₂ ^ 2 := by dsimp only [T]; ring
      _ ≤ 4 * P.α + 4 * (4 * P.α) + 4 * (4 * P.α) := by omega
      _ = 36 * P.α := by ring
  refine ⟨T, hT_sq, ?_⟩
  have hlow_S1_2 := pow_le_pow_left₀ (by positivity) hlow_S1 2
  rw [mul_pow, ← pow_mul, ← pow_mul] at hlow_S1_2
  have hQ_pow : (Q_out : ℝ) ^ (N + 3) * ((Q : ℝ) ^ (N + 3)) ^ 2 ≤
      (P.p : ℝ) ^ ((N + 3) * (P.α + V + 1)) := by
    have hcast : (Q_out : ℝ) * (Q : ℝ) ^ 2 ≤ (P.p : ℝ) ^ (P.α + V + 1) := by exact_mod_cast hQout_Q2.le
    have hpow := pow_le_pow_left₀ (by positivity) hcast (N + 3)
    have hL : ((Q_out : ℝ) * (Q : ℝ) ^ 2) ^ (N + 3) = (Q_out : ℝ) ^ (N + 3) * ((Q : ℝ) ^ (N + 3)) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm 2 (N + 3), pow_mul]
    have hR : ((P.p : ℝ) ^ (P.α + V + 1)) ^ (N + 3) = (P.p : ℝ) ^ ((N + 3) * (P.α + V + 1)) := by
      rw [← pow_mul, mul_comm]
    rwa [hL, hR] at hpow
  have hp_ineq : (P.p : ℝ) ^ ((N + 1) * V_out + 2 * (N + 1) * V) ≤
      (P.p : ℝ) ^ ((N + 3) * (P.α + V + 1) + (N + 1 + L_N) * T) := by
    calc (P.p : ℝ) ^ ((N + 1) * V_out + 2 * (N + 1) * V)
        = (P.p : ℝ) ^ ((N + 1) * V_out) * (P.p : ℝ) ^ ((N + 1) * V * 2) := by
            rw [pow_add, mul_comm ((N + 1) * V) 2, mul_assoc 2]
      _ ≤ ((P.p : ℝ) ^ ((N + 1 + L_N) * t₁) * (Q_out : ℝ) ^ (N + 3)) *
            ((P.p : ℝ) ^ ((N + 1 + L_N) * t₂ * 2) * ((Q : ℝ) ^ (N + 3)) ^ 2) :=
            mul_le_mul hlow_out hlow_S1_2 (by positivity) (by positivity)
      _ = (P.p : ℝ) ^ ((N + 1 + L_N) * T) * ((Q_out : ℝ) ^ (N + 3) * ((Q : ℝ) ^ (N + 3)) ^ 2) := by
            dsimp only [T]; rw [mul_add, pow_add]; ring_nf
      _ ≤ (P.p : ℝ) ^ ((N + 1 + L_N) * T) * (P.p : ℝ) ^ ((N + 3) * (P.α + V + 1)) :=
            mul_le_mul_of_nonneg_left hQ_pow (by positivity)
      _ = (P.p : ℝ) ^ ((N + 3) * (P.α + V + 1) + (N + 1 + L_N) * T) := by rw [← pow_add, add_comm]
  have hnat : P.p ^ ((N + 1) * V_out + 2 * (N + 1) * V) ≤
      P.p ^ ((N + 3) * (P.α + V + 1) + (N + 1 + L_N) * T) :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow, Nat.cast_pow]; exact hp_ineq)
  exact (Nat.pow_le_pow_iff_right P.hp_prime.one_lt).mp hnat

private theorem const_pow_card_le_p_pow_alpha_lbrtsk {C : ℝ} (hC1 : 1 ≤ C) {R : ℕ} (hR1 : 1 ≤ R) :
    ∃ α₁ : ℕ, 5 ≤ α₁ ∧ ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), α₁ ≤ P.α →
      ∀ A ⊆ eulerPreimagesSqfreeS P, (C ^ A.card) ^ R ≤ (P.p : ℝ) ^ P.α := by
  set L_c : ℕ := Nat.ceil C + 1
  have hLc1 : 1 ≤ L_c := by omega
  have hC_lt_Lc : C < (L_c : ℝ) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil _
    dsimp only [L_c]; push_cast; linarith
  set P₀ : ℕ := max 5 (L_c ^ R + 1)
  have hP₀5 : 5 ≤ P₀ := le_max_left _ _
  set γ : ℝ := 1 / ((R * L_c : ℕ) : ℝ)
  have hγ : 0 < γ := by positivity
  obtain ⟨α₁, hα₁5, hsublin⟩ := lockB_small_p_card_sublinear_pure_nat P₀ hP₀5 hγ
  refine ⟨α₁, hα₁5, fun {n} hodd P hα_ge A hA ↦ ?_⟩
  have hA_card_le_α : A.card ≤ P.α := by
    have h1 : A.card ≤ eulerPreimagesValSum P A := by
      rw [(sqfreeS_val_sum_eq_lbrtsk P A hA).2.2.1,
        show A.card = ∑ _q ∈ A, 1 by simp only [Finset.sum_const, smul_eq_mul, mul_one]]
      exact Finset.sum_le_sum fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hA hq)).2.2.2.2.2.2
    exact le_trans h1 (sqfreeS_val_sum_eq_lbrtsk P A hA).2.2.2
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  by_cases hp_le : P.p ≤ P₀
  · have hcard_lt := hsublin n hodd P hp_le hα_ge
    have hA_le_S1 : (A.card : ℝ) ≤ ((eulerPreimagesSqfreeS P).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hA)
    have hRLA_le : R * L_c * A.card ≤ P.α := by
      have hlt : (A.card : ℝ) < (P.α : ℝ) / ((R * L_c : ℕ) : ℝ) := by
        dsimp only [γ] at hcard_lt
        have : 1 / ((R * L_c : ℕ) : ℝ) * (P.α : ℝ) = (P.α : ℝ) / ((R * L_c : ℕ) : ℝ) := by ring
        linarith
      have hmul : ((R * L_c * A.card : ℕ) : ℝ) < (P.α : ℝ) := by
        have hpos : (0 : ℝ) < ((R * L_c : ℕ) : ℝ) := by positivity
        have h1 := (lt_div_iff₀ hpos).mp hlt
        rw [Nat.cast_mul]; linarith
      exact (Nat.cast_lt.mp hmul).le
    have hC_le_pLc : C ≤ (P.p : ℝ) ^ L_c := by
      have hp5 := p_ge_five_lbrtsk P
      have h5 : L_c < P.p ^ L_c := lt_of_lt_of_le (pow_five_gt_lbrtsk L_c) (Nat.pow_le_pow_left hp5 L_c)
      exact le_trans hC_lt_Lc.le (by exact_mod_cast h5.le)
    calc (C ^ A.card) ^ R = C ^ (A.card * R) := (pow_mul C A.card R).symm
      _ ≤ ((P.p : ℝ) ^ L_c) ^ (A.card * R) := pow_le_pow_left₀ (by linarith) hC_le_pLc _
      _ = (P.p : ℝ) ^ (R * L_c * A.card) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (P.p : ℝ) ^ P.α := pow_le_pow_right₀ hp_ge1 hRLA_le
  · have hCR_le_p : C ^ R ≤ (P.p : ℝ) := by
      have h1 : L_c ^ R < P.p := by
        have h2 : L_c ^ R + 1 ≤ P₀ := le_max_right 5 _
        omega
      have h2 : C ^ R < (L_c : ℝ) ^ R := pow_lt_pow_left₀ hC_lt_Lc (by linarith) (by omega)
      have h3 : (L_c : ℝ) ^ R < (P.p : ℝ) := by exact_mod_cast h1
      linarith
    calc (C ^ A.card) ^ R = (C ^ R) ^ A.card := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (P.p : ℝ) ^ A.card := pow_le_pow_left₀ (by positivity) hCR_le_p _
      _ ≤ (P.p : ℝ) ^ P.α := pow_le_pow_right₀ hp_ge1 hA_card_le_α

private theorem finset_prod_rpow_lbrtsk {α : Type*} (s : Finset α) (f : α → ℝ) (y : ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∏ x ∈ s, f x) ^ y = ∏ x ∈ s, (f x) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Real.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

private theorem k2_involution_small_val_jrb_lbrtsk (hJ : JointRadicalBoundStmt)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (α₁ : ℕ), Poly₂ ≠ 0 ∧ 5 ≤ α₁ ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), α₁ ≤ P.α →
        (∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
          MvPolynomial.aeval
            (fun idx : Fin 2 ↦ match idx with
              | 0 => (1 : ℚ) / (q₁ : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q₂ : ℚ) ^ 3) Poly₂ ≠ 0) →
        ∀ U ⊆ eulerPreimagesSqfreeS P,
          (∃ g : ℕ → ℕ, ∀ q ∈ U, g q ∈ U ∧ g (g q) = q ∧ g q ≠ q ∧ q ∣ lockBCofactor P (g q)) →
          (eulerPreimagesValSum P U : ℝ) < ε * (P.α : ℝ) := by
  set S : ℕ := Nat.ceil (12 / ε) + 1
  set R : ℕ := Nat.ceil (2 / ε) + 1
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  obtain ⟨Poly₂, C₂, hPoly₂, hC₂, h2cyc⟩ := lockB_k2_two_cycle_jrb hJ (1 / (S : ℝ)) (by positivity)
  set C₂' : ℝ := max 1 (C₂ / 2)
  obtain ⟨α₁, hα₁5, hconst⟩ := const_pow_card_le_p_pow_alpha_lbrtsk (le_max_left 1 (C₂ / 2)) hR1
  refine ⟨Poly₂, α₁, hPoly₂, hα₁5, fun {n} hodd P hα_ge hne₂ U hU ⟨g, hg⟩ ↦ ?_⟩
  have hα5 : 5 ≤ P.α := le_trans hα₁5 hα_ge
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  set V_U := eulerPreimagesValSum P U
  have hVU_eq : V_U = ∑ q ∈ U, v q := (sqfreeS_val_sum_eq_lbrtsk P U hU).2.2.1
  have hg_bij_sum : ∑ q ∈ U, v (g q) = ∑ q ∈ U, v q :=
    Finset.sum_bij (fun q _ ↦ g q) (fun q hq ↦ (hg q hq).1)
      (fun a ha b hb hab ↦ by rw [← (hg a ha).2.1, ← (hg b hb).2.1, hab])
      (fun b hb ↦ ⟨g b, (hg b hb).1, (hg b hb).2.1⟩) (fun _ _ ↦ rfl)
  have hg_bij_prod : ∏ q ∈ U, g q = ∏ q ∈ U, q :=
    Finset.prod_bij (fun q _ ↦ g q) (fun q hq ↦ (hg q hq).1)
      (fun a ha b hb hab ↦ by rw [← (hg a ha).2.1, ← (hg b hb).2.1, hab])
      (fun b hb ↦ ⟨g b, (hg b hb).1, (hg b hb).2.1⟩) (fun _ _ ↦ rfl)
  have hterm : ∀ q ∈ U, (P.p : ℝ) ^ (v q + v (g q) - 1) ≤
      C₂' * ((q * g q : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ))) := fun q hq ↦ by
    have hqS := hU hq
    have hgqS := hU (hg q hq).1
    have hg_dvd_q : g q ∣ lockBCofactor P q := by
      have h := (hg (g q) (hg q hq).1).2.2.2
      rwa [(hg q hq).2.1] at h
    have hbound := h2cyc n hodd P q (g q) hqS hgqS (hg q hq).2.2.1.symm (hg q hq).2.2.2 hg_dvd_q
      (hne₂ q hqS (g q) hgqS (hg q hq).2.2.1.symm)
    exact le_trans hbound.le (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
  have hprod := Finset.prod_le_prod₀ (fun q _ ↦ by positivity) hterm
  have hL_ge : (P.p : ℝ) ^ V_U ≤ ∏ q ∈ U, (P.p : ℝ) ^ (v q + v (g q) - 1) := by
    rw [Finset.prod_pow_eq_pow_sum]
    have hexp_ge : V_U ≤ ∑ q ∈ U, (v q + v (g q) - 1) := by
      have hcard_le : U.card ≤ V_U := by
        rw [hVU_eq]
        calc U.card = ∑ _q ∈ U, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ q ∈ U, v q := Finset.sum_le_sum fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hU hq)).2.2.2.2.2.2
      have hadd : (∑ q ∈ U, (v q + v (g q) - 1)) + U.card = 2 * V_U := by
        calc (∑ q ∈ U, (v q + v (g q) - 1)) + U.card
            = ∑ q ∈ U, ((v q + v (g q) - 1) + 1) := by
                rw [show U.card = ∑ _q ∈ U, 1 by simp only [Finset.sum_const, smul_eq_mul, mul_one],
                  ← Finset.sum_add_distrib]
          _ = ∑ q ∈ U, (v q + v (g q)) := Finset.sum_congr rfl fun q hq ↦
                Nat.sub_add_cancel (by
                  have h1 : 1 ≤ v q := (sqfreeS_mem_props_lbrtsk hodd P (hU hq)).2.2.2.2.2.2
                  omega)
          _ = (∑ q ∈ U, v q) + (∑ q ∈ U, v (g q)) := Finset.sum_add_distrib
          _ = 2 * V_U := by rw [hg_bij_sum, ← hVU_eq]; ring
      omega
    exact pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_le) hexp_ge
  have hR_eq : ∏ q ∈ U, (C₂' * ((q * g q : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ)))) =
      C₂' ^ U.card * (((∏ q ∈ U, q) ^ 2 : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      ← finset_prod_rpow_lbrtsk U (fun q ↦ ((q * g q : ℕ) : ℝ)) _ (fun q _ ↦ by positivity),
      ← Nat.cast_prod, Finset.prod_mul_distrib, hg_bij_prod, ← sq]
  rw [hR_eq] at hprod
  have hcomb : (P.p : ℝ) ^ V_U ≤ C₂' ^ U.card * (((∏ q ∈ U, q) ^ 2 : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ))) :=
    le_trans hL_ge hprod
  have hpowRS := pow_le_pow_left₀ (by positivity) hcomb (R * S)
  rw [← pow_mul, mul_pow, pow_mul (C₂' ^ U.card) R S] at hpowRS
  have hQU_le : (∏ q ∈ U, q) ≤ P.p ^ P.α := le_trans
    (Nat.le_of_dvd (Finset.prod_pos fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).1.pos)
      (Finset.prod_dvd_prod_of_subset _ _ _ hU))
    (sqfreeS_prod_lt_p_pow_alpha_lbrtsk hodd P hα5).le
  have hQU_rpow : ((((∏ q ∈ U, q) ^ 2 : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ)))) ^ (R * S) ≤
      (P.p : ℝ) ^ (6 * R * P.α) := by
    rw [← Real.rpow_natCast (_ ^ (3 * (1 / (S : ℝ)))) (R * S), ← Real.rpow_mul (by positivity)]
    have hexp : 3 * (1 / (S : ℝ)) * ((R * S : ℕ) : ℝ) = ((3 * R : ℕ) : ℝ) := by
      have hS_ne : (S : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    rw [hexp, Real.rpow_natCast, Nat.cast_pow, ← pow_mul, show 2 * (3 * R) = 6 * R by ring]
    calc ((∏ q ∈ U, q : ℕ) : ℝ) ^ (6 * R)
        ≤ ((P.p : ℝ) ^ P.α) ^ (6 * R) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hQU_le) _
      _ = (P.p : ℝ) ^ (6 * R * P.α) := by rw [← pow_mul, mul_comm]
  have hC_RS : ((C₂' ^ U.card) ^ R) ^ S ≤ (P.p : ℝ) ^ (S * P.α) := by
    calc ((C₂' ^ U.card) ^ R) ^ S ≤ ((P.p : ℝ) ^ P.α) ^ S :=
          pow_le_pow_left₀ (by positivity) (hconst hodd P hα_ge U hU) S
      _ = (P.p : ℝ) ^ (S * P.α) := by rw [← pow_mul, mul_comm]
  have hp_RS : (P.p : ℝ) ^ (V_U * (R * S)) ≤ (P.p : ℝ) ^ ((S + 6 * R) * P.α) := calc
    (P.p : ℝ) ^ (V_U * (R * S)) ≤ ((C₂' ^ U.card) ^ R) ^ S *
        ((((∏ q ∈ U, q) ^ 2 : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ)))) ^ (R * S) := hpowRS
    _ ≤ (P.p : ℝ) ^ (S * P.α) * (P.p : ℝ) ^ (6 * R * P.α) :=
        mul_le_mul hC_RS hQU_rpow (by positivity) (by positivity)
    _ = (P.p : ℝ) ^ ((S + 6 * R) * P.α) := by rw [← pow_add, ← add_mul]
  have hnat : V_U * (R * S) ≤ (S + 6 * R) * P.α :=
    (Nat.pow_le_pow_iff_right P.hp_prime.one_lt).mp
      ((Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow, Nat.cast_pow]; exact hp_RS))
  have hR_gt : 2 / ε < (R : ℝ) := by
    have : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    dsimp only [R]; push_cast; linarith
  have hS_gt : 12 / ε < (S : ℝ) := by
    have : 12 / ε ≤ (Nat.ceil (12 / ε) : ℝ) := Nat.le_ceil _
    dsimp only [S]; push_cast; linarith
  have h2R : 2 < (R : ℝ) * ε := (div_lt_iff₀ hε).mp hR_gt
  have h12S : 12 < (S : ℝ) * ε := (div_lt_iff₀ hε).mp hS_gt
  have hstrict : ((S + 6 * R : ℕ) : ℝ) < ε * ((R * S : ℕ) : ℝ) := by
    push_cast
    have h1 : (S : ℝ) < (R : ℝ) * (S : ℝ) * (ε / 2) := by
      have : (0 : ℝ) < (S : ℝ) := by positivity
      nlinarith
    have h2 : 6 * (R : ℝ) < (R : ℝ) * (S : ℝ) * (ε / 2) := by
      have : (0 : ℝ) < (R : ℝ) := by positivity
      nlinarith
    linarith
  have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (show 0 < P.α by omega)
  have hRS_pos : (0 : ℝ) < ((R * S : ℕ) : ℝ) := by positivity
  have hreal_nat : (V_U : ℝ) * ((R * S : ℕ) : ℝ) ≤ ((S + 6 * R : ℕ) : ℝ) * (P.α : ℝ) := by
    exact_mod_cast hnat
  have hmul_lt : (V_U : ℝ) * ((R * S : ℕ) : ℝ) < (ε * (P.α : ℝ)) * ((R * S : ℕ) : ℝ) := calc
    (V_U : ℝ) * ((R * S : ℕ) : ℝ) ≤ ((S + 6 * R : ℕ) : ℝ) * (P.α : ℝ) := hreal_nat
    _ < (ε * ((R * S : ℕ) : ℝ)) * (P.α : ℝ) := mul_lt_mul_of_pos_right hstrict hα_pos
    _ = (ε * (P.α : ℝ)) * ((R * S : ℕ) : ℝ) := by ring
  exact lt_of_mul_lt_mul_right hmul_lt hRS_pos.le

private theorem k2_full_scyc2_small_val_jrb_lbrtsk (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (hJ : JointRadicalBoundStmt)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (α₀ B : ℕ), Poly₂ ≠ 0 ∧ 5 ≤ α₀ ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n →
        (∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
          MvPolynomial.aeval
            (fun idx : Fin 2 ↦ match idx with
              | 0 => (1 : ℚ) / (q₁ : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q₂ : ℚ) ^ 3) Poly₂ ≠ 0) →
        (eulerPreimagesValSum P (lockBCofactorSCyc2 P) : ℝ) < ε * (P.α : ℝ) := by
  classical
  obtain ⟨Poly₂, α₁, hPoly₂, hα₁5, hinv⟩ := k2_involution_small_val_jrb_lbrtsk hJ (ε := ε / 4) (by positivity)
  set N : ℕ := Nat.ceil (32 / ε) + 4
  have hN1 : 1 ≤ N := by omega
  obtain ⟨L_N, hLN1, hpre_abc⟩ := valuation_preimage_le_image_abc_lbrtsk K hABC hN1
  obtain ⟨B_hdom, _hBpos, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC (ε := ε / 16) (by positivity)
  set C_sqrt : ℕ := 6 * (N + 1 + L_N)
  set α₀ : ℕ := max α₁ (max (Nat.ceil (16 * (C_sqrt : ℝ) / ε) ^ 2 + 1)
    (Nat.ceil ((224 + 16 * ((N + 3 : ℕ) : ℝ)) / ε) + 1))
  set B : ℕ := Nat.ceil B_hdom + 1
  have hα₀5 : 5 ≤ α₀ := le_trans hα₁5 (le_max_left _ _)
  refine ⟨Poly₂, α₀, B, hPoly₂, hα₀5, fun {n} hodd P hm_lt hα_ge hBn hne₂ ↦ ?_⟩
  have hα5 : 5 ≤ P.α := le_trans hα₀5 hα_ge
  have hα₁_le : α₁ ≤ P.α := le_trans (le_max_left _ _) hα_ge
  set S1 := eulerPreimagesSqfreeS P
  set S_cyc2 := lockBCofactorSCyc2 P
  have hScyc2_sub : S_cyc2 ⊆ S1 := Finset.filter_subset _ _
  -- Maximal vertex-disjoint 2-cycle matching `U ⊆ S_cyc2`.
  let Good : Finset ℕ → Prop := fun U ↦ U ⊆ S_cyc2 ∧
    ∃ g : ℕ → ℕ, ∀ q ∈ U, g q ∈ U ∧ g (g q) = q ∧ g q ≠ q ∧ q ∣ lockBCofactor P (g q)
  set S_good := S_cyc2.powerset.filter (fun U ↦ Good U)
  have hne_good : S_good.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, ⟨id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩⟩
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image S_good Finset.card hne_good
  obtain ⟨hU_sub_cyc, g, hg⟩ := (Finset.mem_filter.mp hU_mem).2
  have hU_sub : U ⊆ S1 := Finset.Subset.trans hU_sub_cyc hScyc2_sub
  set I := S_cyc2 \ U
  have hI_sub : I ⊆ S1 := Finset.Subset.trans Finset.sdiff_subset hScyc2_sub
  have hI_pre : ∀ q ∈ I, ∃ r ∈ U, q ∣ lockBCofactor P r := by
    intro q hq
    have hq_cyc := (Finset.mem_sdiff.mp hq).1
    have hq_notU := (Finset.mem_sdiff.mp hq).2
    obtain ⟨r, hrS1, hrne, hqr, hrq⟩ := (Finset.mem_filter.mp hq_cyc).2
    have hr_cyc : r ∈ S_cyc2 := Finset.mem_filter.mpr ⟨hrS1, ⟨q, (Finset.mem_filter.mp hq_cyc).1, hrne.symm, hrq, hqr⟩⟩
    by_cases hrU : r ∈ U
    · exact ⟨r, hrU, hqr⟩
    · exfalso
      set U' := insert q (insert r U)
      let g' : ℕ → ℕ := fun x ↦ if x = q then r else if x = r then q else g x
      have hU'_good : Good U' := by
        refine ⟨Finset.insert_subset hq_cyc (Finset.insert_subset hr_cyc hU_sub_cyc), g', fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · dsimp only [g', U']
          simp only [↓reduceIte, hrne]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self r U), trivial, hrne, hqr⟩
        · rcases Finset.mem_insert.mp hx1 with rfl | hxU
          · dsimp only [g', U']
            simp only [hrne, ↓reduceIte]
            exact ⟨Finset.mem_insert_self q _, trivial, hrne.symm, hrq⟩
          · have hxq : x ≠ q := fun h ↦ hq_notU (h ▸ hxU)
            have hxr : x ≠ r := fun h ↦ hrU (h ▸ hxU)
            have hgxU : g x ∈ U := (hg x hxU).1
            have hgxq : g x ≠ q := fun h ↦ hq_notU (h ▸ hgxU)
            have hgxr : g x ≠ r := fun h ↦ hrU (h ▸ hgxU)
            dsimp only [g', U']
            simp only [hxq, hxr, hgxq, hgxr, ↓reduceIte]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hgxU),
              (hg x hxU).2.1, (hg x hxU).2.2.1, (hg x hxU).2.2.2⟩
      have hU'_mem : U' ∈ S_good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU'_good.1, hU'_good⟩
      have hcard_lt : U.card < U'.card := by
        have hq_not_rU : q ∉ insert r U := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hrne.symm, hq_notU⟩
        rw [Finset.card_insert_of_notMem hq_not_rU, Finset.card_insert_of_notMem hrU]; omega
      have hle := hU_max U' hU'_mem
      omega
  have hVU_lt : (eulerPreimagesValSum P U : ℝ) < (ε / 4) * (P.α : ℝ) :=
    hinv hodd P hα₁_le hne₂ U hU_sub ⟨g, hg⟩
  obtain ⟨T, hT_sq, hpre_nat⟩ := hpre_abc hodd P hα5 I U hI_sub hU_sub hI_pre
  have hBhdom_le : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hBn
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hV_dom := (hhdom n P hα5 hm_lt hBhdom_le).2
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (show 0 < P.α by omega)
  have hVI_lt : (eulerPreimagesValSum P I : ℝ) < (3 * ε / 4) * (P.α : ℝ) := by
    have hpre_r : ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P I : ℝ) +
        2 * ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P S1 : ℝ) ≤
        ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P U : ℝ) +
          2 * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) +
          ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) + ((N + 3 : ℕ) : ℝ) := by
      exact_mod_cast hpre_nat
    have h1 : 4 * (P.α : ℝ) < (ε / 8) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
      have hN_gt : 32 / ε < ((N + 1 : ℕ) : ℝ) := by
        have : 32 / ε ≤ (Nat.ceil (32 / ε) : ℝ) := Nat.le_ceil _
        dsimp only [N]; push_cast; linarith
      have : 32 < ε * ((N + 1 : ℕ) : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN_gt]
      nlinarith
    have h2 : ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) < (ε / 16) * (P.α : ℝ) * ((N + 1 : ℕ) : ℝ) := by
      have hC_lt : 16 * (C_sqrt : ℝ) / ε < Real.sqrt (P.α : ℝ) := by
        have h1' : 16 * (C_sqrt : ℝ) / ε ≤ (Nat.ceil (16 * (C_sqrt : ℝ) / ε) : ℝ) := Nat.le_ceil _
        have h2' : Nat.ceil (16 * (C_sqrt : ℝ) / ε) ^ 2 + 1 ≤ P.α :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hα_ge)
        have h3' : ((Nat.ceil (16 * (C_sqrt : ℝ) / ε) : ℝ)) ^ 2 < (P.α : ℝ) := by
          have : ((Nat.ceil (16 * (C_sqrt : ℝ) / ε) ^ 2 + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2'
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this; linarith
        exact lt_of_le_of_lt h1' ((Real.lt_sqrt (Nat.cast_nonneg _)).mpr h3')
      have hT_le : (T : ℝ) ≤ 6 * Real.sqrt (P.α : ℝ) := by
        have hsq : (T : ℝ) ^ 2 ≤ (6 * Real.sqrt (P.α : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have : (T : ℝ) ^ 2 ≤ 36 * (P.α : ℝ) := by exact_mod_cast hT_sq
          linarith
        exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
      have hmul_sq : 16 * (C_sqrt : ℝ) * Real.sqrt (P.α : ℝ) < ε * (P.α : ℝ) := by
        have h0 := (div_lt_iff₀ hε).mp hC_lt
        have hsq_pos : 0 < Real.sqrt (P.α : ℝ) := Real.sqrt_pos.mpr hα_pos
        have hmul := mul_lt_mul_of_pos_right h0 hsq_pos
        have hR : Real.sqrt (P.α : ℝ) * ε * Real.sqrt (P.α : ℝ) = ε * (P.α : ℝ) := by
          calc Real.sqrt (P.α : ℝ) * ε * Real.sqrt (P.α : ℝ)
              = ε * (Real.sqrt (P.α : ℝ) * Real.sqrt (P.α : ℝ)) := by ring
            _ = ε * (P.α : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        linarith
      have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
      calc ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ)
          ≤ ((N + 1 + L_N : ℕ) : ℝ) * (6 * Real.sqrt (P.α : ℝ)) :=
            mul_le_mul_of_nonneg_left hT_le (by positivity)
        _ = (C_sqrt : ℝ) * Real.sqrt (P.α : ℝ) := by dsimp only [C_sqrt]; push_cast; ring
        _ < (ε / 16) * (P.α : ℝ) := by linarith
        _ ≤ (ε / 16) * (P.α : ℝ) * ((N + 1 : ℕ) : ℝ) := le_mul_of_one_le_right (by positivity) hN1_ge1
    have h3 : 14 * ((N + 1 : ℕ) : ℝ) + ((N + 3 : ℕ) : ℝ) < (ε / 16) * (P.α : ℝ) * ((N + 1 : ℕ) : ℝ) := by
      have hα_big : (224 + 16 * ((N + 3 : ℕ) : ℝ)) / ε < (P.α : ℝ) := by
        have h1' : (224 + 16 * ((N + 3 : ℕ) : ℝ)) / ε ≤
            (Nat.ceil ((224 + 16 * ((N + 3 : ℕ) : ℝ)) / ε) : ℝ) := Nat.le_ceil _
        have h2' : Nat.ceil ((224 + 16 * ((N + 3 : ℕ) : ℝ)) / ε) + 1 ≤ P.α :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hα_ge)
        have h3' : ((Nat.ceil ((224 + 16 * ((N + 3 : ℕ) : ℝ)) / ε) + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) :=
          Nat.cast_le.mpr h2'
        rw [Nat.cast_add, Nat.cast_one] at h3'; linarith
      have hmul := (div_lt_iff₀ hε).mp hα_big
      have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
      have h14 : 14 * ((N + 1 : ℕ) : ℝ) + ((N + 3 : ℕ) : ℝ) ≤
          (14 + ((N + 3 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) := by nlinarith
      nlinarith
    have h2V : 2 * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) -
        (ε / 8) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) - 14 * ((N + 1 : ℕ) : ℝ) ≤
        2 * ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P S1 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hV_dom (by positivity : (0 : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ))
      linarith
    have hN3_mul : 2 * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) =
        2 * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) + 4 * (P.α : ℝ) := by
      have hN3_eq : 2 * ((N + 3 : ℕ) : ℝ) = 2 * ((N + 1 : ℕ) : ℝ) + 4 := by push_cast; ring
      rw [hN3_eq]; ring
    have hfinal : ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P I : ℝ) <
        ((N + 1 : ℕ) : ℝ) * ((3 * ε / 4) * (P.α : ℝ)) := by
      have hU_mul : ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P U : ℝ) <
          (ε / 4) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
        have h := mul_lt_mul_of_pos_left hVU_lt hN1_pos
        linarith
      have h2' : ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) < (ε / 16) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
        linarith
      have h3' : 14 * ((N + 1 : ℕ) : ℝ) + ((N + 3 : ℕ) : ℝ) <
          (ε / 16) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
        linarith
      have hgoal_eq : ((N + 1 : ℕ) : ℝ) * ((3 * ε / 4) * (P.α : ℝ)) =
          (3 * ε / 4) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by ring
      linarith
    exact lt_of_mul_lt_mul_left hfinal hN1_pos.le
  have hsplit_cyc : eulerPreimagesValSum P I + eulerPreimagesValSum P U =
      eulerPreimagesValSum P S_cyc2 := by
    dsimp only [I, eulerPreimagesValSum]; exact Finset.sum_sdiff hU_sub_cyc
  have hsplit_r : (eulerPreimagesValSum P I : ℝ) + (eulerPreimagesValSum P U : ℝ) =
      (eulerPreimagesValSum P S_cyc2 : ℝ) := by exact_mod_cast hsplit_cyc
  linarith

private theorem val_preimage_small_of_image_small_abc_lbrtsk (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ α₀ B : ℕ, 5 ≤ α₀ ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n →
        ∀ U W : Finset ℕ, U ⊆ eulerPreimagesSqfreeS P → W ⊆ eulerPreimagesSqfreeS P →
          (∀ u ∈ U, ∃ w ∈ W, u ∣ lockBCofactor P w) →
          (eulerPreimagesValSum P U : ℝ) < (eulerPreimagesValSum P W : ℝ) + δ * (P.α : ℝ) := by
  set N : ℕ := Nat.ceil (16 / δ) + 4
  have hN1 : 1 ≤ N := by omega
  obtain ⟨L_N, hLN1, hpre_abc⟩ := valuation_preimage_le_image_abc_lbrtsk K hABC hN1
  obtain ⟨B_hdom, _hBpos, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC (ε := δ / 8) (by positivity)
  set C_sqrt : ℕ := 6 * (N + 1 + L_N)
  set α₀ : ℕ := max 5 (max (Nat.ceil (8 * (C_sqrt : ℝ) / δ) ^ 2 + 1)
    (Nat.ceil ((112 + 8 * ((N + 3 : ℕ) : ℝ)) / δ) + 1))
  set B : ℕ := Nat.ceil B_hdom + 1
  have hα₀5 : 5 ≤ α₀ := le_max_left _ _
  refine ⟨α₀, B, hα₀5, fun {n} hodd P hm_lt hα_ge hBn U W hU hW hpre ↦ ?_⟩
  have hα5 : 5 ≤ P.α := le_trans hα₀5 hα_ge
  obtain ⟨T, hT_sq, hpre_nat⟩ := hpre_abc hodd P hα5 U W hU hW hpre
  have hBhdom_le : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hBn
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hV_dom := (hhdom n P hα5 hm_lt hBhdom_le).2
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (show 0 < P.α by omega)
  have hpre_r : ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P U : ℝ) +
      2 * ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P (eulerPreimagesSqfreeS P) : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P W : ℝ) +
        2 * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) +
        ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) + ((N + 3 : ℕ) : ℝ) := by
    exact_mod_cast hpre_nat
  have h1 : 4 * (P.α : ℝ) < (δ / 4) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
    have hN_gt : 16 / δ < ((N + 1 : ℕ) : ℝ) := by
      have : 16 / δ ≤ (Nat.ceil (16 / δ) : ℝ) := Nat.le_ceil _
      dsimp only [N]; push_cast; linarith
    have : 16 < δ * ((N + 1 : ℕ) : ℝ) := by linarith [(div_lt_iff₀ hδ).mp hN_gt]
    nlinarith
  have h2 : ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) < (δ / 8) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
    have hC_lt : 8 * (C_sqrt : ℝ) / δ < Real.sqrt (P.α : ℝ) := by
      have h1' : 8 * (C_sqrt : ℝ) / δ ≤ (Nat.ceil (8 * (C_sqrt : ℝ) / δ) : ℝ) := Nat.le_ceil _
      have h2' : Nat.ceil (8 * (C_sqrt : ℝ) / δ) ^ 2 + 1 ≤ P.α :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hα_ge)
      have h3' : ((Nat.ceil (8 * (C_sqrt : ℝ) / δ) : ℝ)) ^ 2 < (P.α : ℝ) := by
        have : ((Nat.ceil (8 * (C_sqrt : ℝ) / δ) ^ 2 + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2'
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this; linarith
      exact lt_of_le_of_lt h1' ((Real.lt_sqrt (Nat.cast_nonneg _)).mpr h3')
    have hT_le : (T : ℝ) ≤ 6 * Real.sqrt (P.α : ℝ) := by
      have hsq : (T : ℝ) ^ 2 ≤ (6 * Real.sqrt (P.α : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have : (T : ℝ) ^ 2 ≤ 36 * (P.α : ℝ) := by exact_mod_cast hT_sq
        linarith
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
    have hmul_sq : 8 * (C_sqrt : ℝ) * Real.sqrt (P.α : ℝ) < δ * (P.α : ℝ) := by
      have h0 := (div_lt_iff₀ hδ).mp hC_lt
      have hsq_pos : 0 < Real.sqrt (P.α : ℝ) := Real.sqrt_pos.mpr hα_pos
      have hmul := mul_lt_mul_of_pos_right h0 hsq_pos
      have hR : Real.sqrt (P.α : ℝ) * δ * Real.sqrt (P.α : ℝ) = δ * (P.α : ℝ) := by
        calc Real.sqrt (P.α : ℝ) * δ * Real.sqrt (P.α : ℝ)
            = δ * (Real.sqrt (P.α : ℝ) * Real.sqrt (P.α : ℝ)) := by ring
          _ = δ * (P.α : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      linarith
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
    have hlt : ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) < (δ / 8) * (P.α : ℝ) * ((N + 1 : ℕ) : ℝ) := calc
      ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) ≤ ((N + 1 + L_N : ℕ) : ℝ) * (6 * Real.sqrt (P.α : ℝ)) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = (C_sqrt : ℝ) * Real.sqrt (P.α : ℝ) := by dsimp only [C_sqrt]; push_cast; ring
      _ < (δ / 8) * (P.α : ℝ) := by linarith
      _ ≤ (δ / 8) * (P.α : ℝ) * ((N + 1 : ℕ) : ℝ) := le_mul_of_one_le_right (by positivity) hN1_ge1
    linarith
  have h3 : 14 * ((N + 1 : ℕ) : ℝ) + ((N + 3 : ℕ) : ℝ) < (δ / 8) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
    have hα_big : (112 + 8 * ((N + 3 : ℕ) : ℝ)) / δ < (P.α : ℝ) := by
      have h1' : (112 + 8 * ((N + 3 : ℕ) : ℝ)) / δ ≤
          (Nat.ceil ((112 + 8 * ((N + 3 : ℕ) : ℝ)) / δ) : ℝ) := Nat.le_ceil _
      have h2' : Nat.ceil ((112 + 8 * ((N + 3 : ℕ) : ℝ)) / δ) + 1 ≤ P.α :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hα_ge)
      have h3' : ((Nat.ceil ((112 + 8 * ((N + 3 : ℕ) : ℝ)) / δ) + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) :=
        Nat.cast_le.mpr h2'
      rw [Nat.cast_add, Nat.cast_one] at h3'; linarith
    have hmul := (div_lt_iff₀ hδ).mp hα_big
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
    have h14 : 14 * ((N + 1 : ℕ) : ℝ) + ((N + 3 : ℕ) : ℝ) ≤
        (14 + ((N + 3 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) := by nlinarith
    nlinarith
  have h2V : 2 * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) -
      (δ / 4) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) - 14 * ((N + 1 : ℕ) : ℝ) ≤
      2 * ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P (eulerPreimagesSqfreeS P) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hV_dom (by positivity : (0 : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ))
    linarith
  have hN3_mul : 2 * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) =
      2 * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) + 4 * (P.α : ℝ) := by
    have hN3_eq : 2 * ((N + 3 : ℕ) : ℝ) = 2 * ((N + 1 : ℕ) : ℝ) + 4 := by push_cast; ring
    rw [hN3_eq]; ring
  have hfinal : ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P U : ℝ) <
      ((N + 1 : ℕ) : ℝ) * ((eulerPreimagesValSum P W : ℝ) + δ * (P.α : ℝ)) := by
    have hgoal_eq : ((N + 1 : ℕ) : ℝ) * ((eulerPreimagesValSum P W : ℝ) + δ * (P.α : ℝ)) =
        ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P W : ℝ) +
          δ * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by ring
    linarith
  exact lt_of_mul_lt_mul_left hfinal hN1_pos.le

private theorem s_out_small_val_abc_lbrtsk (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ α₀ B : ℕ, 5 ≤ α₀ ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n →
        (eulerPreimagesValSum P (lockBCofactorSOut P) : ℝ) < δ * (P.α : ℝ) := by
  set N : ℕ := Nat.ceil (16 / δ) + 4
  have hN1 : 1 ≤ N := by omega
  obtain ⟨L_N, hLN1, hsout_abc⟩ := s_out_val_bound_abc_lbrtsk K hABC hN1
  obtain ⟨B_hdom, _hBpos, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC (ε := δ / 4) (by positivity)
  set C_sqrt : ℕ := 6 * (N + 1 + L_N)
  set α₀ : ℕ := max 5 (max (Nat.ceil (8 * (C_sqrt : ℝ) / δ) ^ 2 + 1)
    (Nat.ceil ((56 + 8 * ((N + 3 : ℕ) : ℝ)) / δ) + 1))
  set B : ℕ := Nat.ceil B_hdom + 1
  have hα₀5 : 5 ≤ α₀ := le_max_left _ _
  refine ⟨α₀, B, hα₀5, fun {n} hodd P hm_lt hα_ge hBn ↦ ?_⟩
  have hα5 : 5 ≤ P.α := le_trans hα₀5 hα_ge
  obtain ⟨T, hT_sq, hsout_nat⟩ := hsout_abc hodd P hα5 hm_lt
  have hBhdom_le : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hBn
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hV_dom := (hhdom n P hα5 hm_lt hBhdom_le).2
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (show 0 < P.α by omega)
  set V := eulerPreimagesValSum P (eulerPreimagesSqfreeS P)
  have hsout_r : ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P (lockBCofactorSOut P) : ℝ) +
      2 * ((N + 1 : ℕ) : ℝ) * (V : ℝ) ≤
      ((N + 3 : ℕ) : ℝ) * ((P.α : ℝ) + (V : ℝ) + 1) +
        ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) := by
    have hcast : (((N + 1) * eulerPreimagesValSum P (lockBCofactorSOut P) + 2 * (N + 1) * V : ℕ) : ℝ) ≤
        (((N + 3) * (P.α + V + 1) + (N + 1 + L_N) * T : ℕ) : ℝ) := Nat.cast_le.mpr hsout_nat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast
  have hV_mul : ((N - 1 : ℕ) : ℝ) * ((1 - δ / 4) * (P.α : ℝ) - 7) ≤
      ((N - 1 : ℕ) : ℝ) * (V : ℝ) := mul_le_mul_of_nonneg_left hV_dom (by positivity)
  have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show N - 1 ≤ N + 1 by omega)
  have hNm1_eq : 2 * ((N + 1 : ℕ) : ℝ) - ((N + 3 : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) := by
    have hnat : 2 * (N + 1) = (N + 3) + (N - 1) := by omega
    have hcast : ((2 * (N + 1) : ℕ) : ℝ) = (((N + 3) + (N - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul 2 (N + 1), Nat.cast_ofNat, Nat.cast_add (N + 3) (N - 1)] at hcast
    linarith
  have h1 : 4 * (P.α : ℝ) < (δ / 4) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
    have hN_gt : 16 / δ < ((N + 1 : ℕ) : ℝ) := by
      have : 16 / δ ≤ (Nat.ceil (16 / δ) : ℝ) := Nat.le_ceil _
      dsimp only [N]; push_cast; linarith
    have : 16 < δ * ((N + 1 : ℕ) : ℝ) := by linarith [(div_lt_iff₀ hδ).mp hN_gt]
    nlinarith
  have h2 : ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) < (δ / 8) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
    have hC_lt : 8 * (C_sqrt : ℝ) / δ < Real.sqrt (P.α : ℝ) := by
      have h1' : 8 * (C_sqrt : ℝ) / δ ≤ (Nat.ceil (8 * (C_sqrt : ℝ) / δ) : ℝ) := Nat.le_ceil _
      have h2' : Nat.ceil (8 * (C_sqrt : ℝ) / δ) ^ 2 + 1 ≤ P.α :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hα_ge)
      have h3' : ((Nat.ceil (8 * (C_sqrt : ℝ) / δ) : ℝ)) ^ 2 < (P.α : ℝ) := by
        have : ((Nat.ceil (8 * (C_sqrt : ℝ) / δ) ^ 2 + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2'
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this; linarith
      exact lt_of_le_of_lt h1' ((Real.lt_sqrt (Nat.cast_nonneg _)).mpr h3')
    have hT_le : (T : ℝ) ≤ 6 * Real.sqrt (P.α : ℝ) := by
      have hsq : (T : ℝ) ^ 2 ≤ (6 * Real.sqrt (P.α : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have : (T : ℝ) ^ 2 ≤ 36 * (P.α : ℝ) := by exact_mod_cast hT_sq
        linarith
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
    have hmul_sq : 8 * (C_sqrt : ℝ) * Real.sqrt (P.α : ℝ) < δ * (P.α : ℝ) := by
      have h0 := (div_lt_iff₀ hδ).mp hC_lt
      have hsq_pos : 0 < Real.sqrt (P.α : ℝ) := Real.sqrt_pos.mpr hα_pos
      have hmul := mul_lt_mul_of_pos_right h0 hsq_pos
      have hR : Real.sqrt (P.α : ℝ) * δ * Real.sqrt (P.α : ℝ) = δ * (P.α : ℝ) := by
        calc Real.sqrt (P.α : ℝ) * δ * Real.sqrt (P.α : ℝ)
            = δ * (Real.sqrt (P.α : ℝ) * Real.sqrt (P.α : ℝ)) := by ring
          _ = δ * (P.α : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      linarith
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
    have hlt : ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) < (δ / 8) * (P.α : ℝ) * ((N + 1 : ℕ) : ℝ) := calc
      ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) ≤ ((N + 1 + L_N : ℕ) : ℝ) * (6 * Real.sqrt (P.α : ℝ)) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = (C_sqrt : ℝ) * Real.sqrt (P.α : ℝ) := by dsimp only [C_sqrt]; push_cast; ring
      _ < (δ / 8) * (P.α : ℝ) := by linarith
      _ ≤ (δ / 8) * (P.α : ℝ) * ((N + 1 : ℕ) : ℝ) := le_mul_of_one_le_right (by positivity) hN1_ge1
    linarith
  have h3 : 7 * ((N + 1 : ℕ) : ℝ) + ((N + 3 : ℕ) : ℝ) < (δ / 8) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
    have hα_big : (56 + 8 * ((N + 3 : ℕ) : ℝ)) / δ < (P.α : ℝ) := by
      have h1' : (56 + 8 * ((N + 3 : ℕ) : ℝ)) / δ ≤
          (Nat.ceil ((56 + 8 * ((N + 3 : ℕ) : ℝ)) / δ) : ℝ) := Nat.le_ceil _
      have h2' : Nat.ceil ((56 + 8 * ((N + 3 : ℕ) : ℝ)) / δ) + 1 ≤ P.α :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hα_ge)
      have h3' : ((Nat.ceil ((56 + 8 * ((N + 3 : ℕ) : ℝ)) / δ) + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) :=
        Nat.cast_le.mpr h2'
      rw [Nat.cast_add, Nat.cast_one] at h3'; linarith
    have hmul := (div_lt_iff₀ hδ).mp hα_big
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
    have h7 : 7 * ((N + 1 : ℕ) : ℝ) + ((N + 3 : ℕ) : ℝ) ≤
        (7 + ((N + 3 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) := by nlinarith
    nlinarith
  have hdiff : ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) - ((N - 1 : ℕ) : ℝ) * (P.α : ℝ) = 4 * (P.α : ℝ) := by
    have : (N + 3) = (N - 1) + 4 := by omega
    have hcast : ((N + 3 : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) + 4 := by exact_mod_cast this
    rw [hcast]; ring
  have hNm1_δ : ((N - 1 : ℕ) : ℝ) * (δ / 4) * (P.α : ℝ) ≤ (δ / 4) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
    nlinarith
  have hNm1_7 : 7 * ((N - 1 : ℕ) : ℝ) ≤ 7 * ((N + 1 : ℕ) : ℝ) := by linarith
  have hfinal : ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P (lockBCofactorSOut P) : ℝ) <
      ((N + 1 : ℕ) : ℝ) * (δ * (P.α : ℝ)) := by
    have hmul_V : ((N - 1 : ℕ) : ℝ) * (V : ℝ) =
        2 * ((N + 1 : ℕ) : ℝ) * (V : ℝ) - ((N + 3 : ℕ) : ℝ) * (V : ℝ) := by
      rw [← hNm1_eq]; ring
    have hgoal_eq : ((N + 1 : ℕ) : ℝ) * (δ * (P.α : ℝ)) =
        δ * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by ring
    linarith
  exact lt_of_mul_lt_mul_left hfinal hN1_pos.le

private theorem fiber_layer_sum_prod_lbrtsk (S : Finset ℕ) (d v : ℕ → ℕ) (D : ℕ)
    (hd : ∀ u ∈ S, d u ≤ D) :
    (∑ k ∈ Finset.range D, ∑ u ∈ S.filter (fun u ↦ k + 1 ≤ d u), v u) = ∑ u ∈ S, d u * v u ∧
    (∏ k ∈ Finset.range D, ∏ u ∈ S.filter (fun u ↦ k + 1 ≤ d u), u) = ∏ u ∈ S, u ^ d u := by
  have hcard_range : ∀ u ∈ S, ((Finset.range D).filter (fun k ↦ k + 1 ≤ d u)).card = d u := fun u hu ↦ by
    have heq : (Finset.range D).filter (fun k ↦ k + 1 ≤ d u) = Finset.range (d u) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := hd u hu; omega
    rw [heq, Finset.card_range]
  constructor
  · calc (∑ k ∈ Finset.range D, ∑ u ∈ S.filter (fun u ↦ k + 1 ≤ d u), v u)
        = ∑ k ∈ Finset.range D, ∑ u ∈ S, (if k + 1 ≤ d u then v u else 0) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_filter _ _
      _ = ∑ u ∈ S, ∑ k ∈ Finset.range D, (if k + 1 ≤ d u then v u else 0) := Finset.sum_comm
      _ = ∑ u ∈ S, d u * v u := Finset.sum_congr rfl fun u hu ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, hcard_range u hu, smul_eq_mul]
  · calc (∏ k ∈ Finset.range D, ∏ u ∈ S.filter (fun u ↦ k + 1 ≤ d u), u)
        = ∏ k ∈ Finset.range D, ∏ u ∈ S, (if k + 1 ≤ d u then u else 1) :=
            Finset.prod_congr rfl fun k _ ↦ Finset.prod_filter _ _
      _ = ∏ u ∈ S, ∏ k ∈ Finset.range D, (if k + 1 ≤ d u then u else 1) := Finset.prod_comm
      _ = ∏ u ∈ S, u ^ d u := Finset.prod_congr rfl fun u hu ↦ by
            rw [← Finset.prod_filter, Finset.prod_const, hcard_range u hu]

private theorem k3_val_img_lt_of_nat_bound_lbrtsk {D₁ D₂ S R N L_N α V V_img T_tot : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hD₂ : 1 ≤ D₂) (hS1 : 1 ≤ S) (hR1 : 1 ≤ R) (hα_pos_nat : 0 < α)
    (hnat_noW2 : (D₂ * ((N + 1) * V) + V_img * (N + 3)) * (R * S) ≤
      (D₂ * ((N + 3) * α) + (N + 1 + L_N) * T_tot) * (R * S) +
        (N + 3) * S * α + 3 * (1 + D₁ + D₂) * (N + 3) * R * α)
    (hV_dom : (1 - ε / (32 * (D₂ : ℝ))) * (α : ℝ) - 7 ≤ (V : ℝ))
    (hT_tot_r : (T_tot : ℝ) ≤ 2 * (D₂ : ℝ) * Real.sqrt (α : ℝ))
    (hN_gt : 32 * (D₂ : ℝ) / ε < ((N + 3 : ℕ) : ℝ))
    (hR_gt : 32 / ε < (R : ℝ))
    (hS_gt : 96 * ((1 + D₁ + D₂ : ℕ) : ℝ) / ε < (S : ℝ))
    (hα_big : 224 * (D₂ : ℝ) / ε < (α : ℝ))
    (hC_lt : 32 * ((2 * D₂ * (N + 1 + L_N) : ℕ) : ℝ) / ε < Real.sqrt (α : ℝ)) :
    (V_img : ℝ) < (ε / 4) * (α : ℝ) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr hα_pos_nat
  have hD2_pos : (0 : ℝ) < (D₂ : ℝ) := by positivity
  have hRS_pos : (0 : ℝ) < ((R * S : ℕ) : ℝ) := by positivity
  have hN3_pos : (0 : ℝ) < ((N + 3 : ℕ) : ℝ) := by positivity
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hreal : ((D₂ : ℝ) * (((N + 1 : ℕ) : ℝ) * (V : ℝ)) + (V_img : ℝ) * ((N + 3 : ℕ) : ℝ)) *
        ((R * S : ℕ) : ℝ) ≤
      ((D₂ : ℝ) * (((N + 3 : ℕ) : ℝ) * (α : ℝ)) + ((N + 1 + L_N : ℕ) : ℝ) * (T_tot : ℝ)) *
        ((R * S : ℕ) : ℝ) +
      ((N + 3 : ℕ) : ℝ) * (S : ℝ) * (α : ℝ) +
      3 * ((1 + D₁ + D₂ : ℕ) : ℝ) * ((N + 3 : ℕ) : ℝ) * (R : ℝ) * (α : ℝ) := by
    have hc : (((D₂ * ((N + 1) * V) + V_img * (N + 3)) * (R * S) : ℕ) : ℝ) ≤
        (((D₂ * ((N + 3) * α) + (N + 1 + L_N) * T_tot) * (R * S) +
          (N + 3) * S * α + 3 * (1 + D₁ + D₂) * (N + 3) * R * α : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_noW2
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
  have hterm1 : 2 * (D₂ : ℝ) * (α : ℝ) < (ε / 16) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) := by
    have h0 : 32 * (D₂ : ℝ) < ((N + 3 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    nlinarith
  have hterm2 : (D₂ : ℝ) * ((N + 1 : ℕ) : ℝ) * ((α : ℝ) - (V : ℝ)) ≤
      (ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) + 7 * (D₂ : ℝ) * ((N + 3 : ℕ) : ℝ) := by
    have hdiff : (α : ℝ) - (V : ℝ) ≤ (ε / (32 * (D₂ : ℝ))) * (α : ℝ) + 7 := by linarith
    have h1 : (D₂ : ℝ) * ((α : ℝ) - (V : ℝ)) ≤ (ε / 32) * (α : ℝ) + 7 * (D₂ : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hdiff hD2_pos.le
      have hsimp : (D₂ : ℝ) * (ε / (32 * (D₂ : ℝ)) * (α : ℝ) + 7) =
          (ε / 32) * (α : ℝ) + 7 * (D₂ : ℝ) := by field_simp
      linarith
    have hN1_le_N3 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 3 : ℕ) : ℝ) := by exact_mod_cast (show N + 1 ≤ N + 3 by omega)
    calc (D₂ : ℝ) * ((N + 1 : ℕ) : ℝ) * ((α : ℝ) - (V : ℝ))
        = ((N + 1 : ℕ) : ℝ) * ((D₂ : ℝ) * ((α : ℝ) - (V : ℝ))) := by ring
      _ ≤ ((N + 1 : ℕ) : ℝ) * ((ε / 32) * (α : ℝ) + 7 * (D₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((N + 3 : ℕ) : ℝ) * ((ε / 32) * (α : ℝ) + 7 * (D₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hN1_le_N3 (by positivity)
      _ = (ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) + 7 * (D₂ : ℝ) * ((N + 3 : ℕ) : ℝ) := by ring
  have hterm3 : 7 * (D₂ : ℝ) * ((N + 3 : ℕ) : ℝ) < (ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) := by
    have h0 : 224 * (D₂ : ℝ) < (α : ℝ) * ε := (div_lt_iff₀ hε).mp hα_big
    nlinarith
  have hterm4 : ((N + 1 + L_N : ℕ) : ℝ) * (T_tot : ℝ) < (ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) := by
    have hmul_sq : 32 * ((2 * D₂ * (N + 1 + L_N) : ℕ) : ℝ) * Real.sqrt (α : ℝ) < ε * (α : ℝ) := by
      have h0 := (div_lt_iff₀ hε).mp hC_lt
      have hsq_pos : 0 < Real.sqrt (α : ℝ) := Real.sqrt_pos.mpr hα_pos
      have hmul := mul_lt_mul_of_pos_right h0 hsq_pos
      have hR : Real.sqrt (α : ℝ) * ε * Real.sqrt (α : ℝ) = ε * (α : ℝ) := by
        calc Real.sqrt (α : ℝ) * ε * Real.sqrt (α : ℝ)
            = ε * (Real.sqrt (α : ℝ) * Real.sqrt (α : ℝ)) := by ring
          _ = ε * (α : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      linarith
    have hN3_ge1 : (1 : ℝ) ≤ ((N + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 3 by omega)
    have hlt : ((N + 1 + L_N : ℕ) : ℝ) * (T_tot : ℝ) < (ε / 32) * (α : ℝ) * ((N + 3 : ℕ) : ℝ) := calc
      ((N + 1 + L_N : ℕ) : ℝ) * (T_tot : ℝ)
          ≤ ((N + 1 + L_N : ℕ) : ℝ) * (2 * (D₂ : ℝ) * Real.sqrt (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hT_tot_r (by positivity)
      _ = ((2 * D₂ * (N + 1 + L_N) : ℕ) : ℝ) * Real.sqrt (α : ℝ) := by push_cast; ring
      _ < (ε / 32) * (α : ℝ) := by linarith
      _ ≤ (ε / 32) * (α : ℝ) * ((N + 3 : ℕ) : ℝ) := le_mul_of_one_le_right (by positivity) hN3_ge1
    linarith
  have hterm5 : ((N + 3 : ℕ) : ℝ) * (S : ℝ) * (α : ℝ) <
      (ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) * ((R * S : ℕ) : ℝ) := by
    have h0 : 32 < (R : ℝ) * ε := (div_lt_iff₀ hε).mp hR_gt
    rw [Nat.cast_mul]
    have hmul := mul_lt_mul_of_pos_right h0 (show (0 : ℝ) < ((N + 3 : ℕ) : ℝ) * (S : ℝ) * (α : ℝ) by positivity)
    linarith
  have hterm6 : 3 * ((1 + D₁ + D₂ : ℕ) : ℝ) * ((N + 3 : ℕ) : ℝ) * (R : ℝ) * (α : ℝ) <
      (ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) * ((R * S : ℕ) : ℝ) := by
    have h0 : 96 * ((1 + D₁ + D₂ : ℕ) : ℝ) < (S : ℝ) * ε := (div_lt_iff₀ hε).mp hS_gt
    rw [Nat.cast_mul]
    have hmul := mul_lt_mul_of_pos_right h0 (show (0 : ℝ) < ((N + 3 : ℕ) : ℝ) * (R : ℝ) * (α : ℝ) by positivity)
    linarith
  have hdiff_N : (D₂ : ℝ) * (((N + 3 : ℕ) : ℝ) * (α : ℝ)) -
      (D₂ : ℝ) * (((N + 1 : ℕ) : ℝ) * (V : ℝ)) =
      2 * (D₂ : ℝ) * (α : ℝ) + (D₂ : ℝ) * ((N + 1 : ℕ) : ℝ) * ((α : ℝ) - (V : ℝ)) := by
    have hN3_eq : ((N + 3 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [hN3_eq]; ring
  have hsum14 : (D₂ : ℝ) * (((N + 3 : ℕ) : ℝ) * (α : ℝ)) -
      (D₂ : ℝ) * (((N + 1 : ℕ) : ℝ) * (V : ℝ)) + ((N + 1 + L_N : ℕ) : ℝ) * (T_tot : ℝ) <
      (5 * ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) := by linarith
  have hsum14_RS : ((D₂ : ℝ) * (((N + 3 : ℕ) : ℝ) * (α : ℝ)) -
      (D₂ : ℝ) * (((N + 1 : ℕ) : ℝ) * (V : ℝ)) + ((N + 1 + L_N : ℕ) : ℝ) * (T_tot : ℝ)) *
      ((R * S : ℕ) : ℝ) < (5 * ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) * ((R * S : ℕ) : ℝ) :=
    mul_lt_mul_of_pos_right hsum14 hRS_pos
  have hfinal : (V_img : ℝ) * (((N + 3 : ℕ) : ℝ) * ((R * S : ℕ) : ℝ)) <
      ((ε / 4) * (α : ℝ)) * (((N + 3 : ℕ) : ℝ) * ((R * S : ℕ) : ℝ)) := by
    have hL : (V_img : ℝ) * (((N + 3 : ℕ) : ℝ) * ((R * S : ℕ) : ℝ)) =
        (V_img : ℝ) * ((N + 3 : ℕ) : ℝ) * ((R * S : ℕ) : ℝ) := by ring
    have hR : ((ε / 4) * (α : ℝ)) * (((N + 3 : ℕ) : ℝ) * ((R * S : ℕ) : ℝ)) =
        (8 * ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) * ((R * S : ℕ) : ℝ) := by ring
    have hε_nn : (0 : ℝ) ≤ (ε / 32) * ((N + 3 : ℕ) : ℝ) * (α : ℝ) * ((R * S : ℕ) : ℝ) := by positivity
    have hexpand : ((D₂ : ℝ) * (((N + 3 : ℕ) : ℝ) * (α : ℝ)) -
        (D₂ : ℝ) * (((N + 1 : ℕ) : ℝ) * (V : ℝ)) + ((N + 1 + L_N : ℕ) : ℝ) * (T_tot : ℝ)) *
        ((R * S : ℕ) : ℝ) =
        ((D₂ : ℝ) * (((N + 3 : ℕ) : ℝ) * (α : ℝ)) + ((N + 1 + L_N : ℕ) : ℝ) * (T_tot : ℝ)) *
          ((R * S : ℕ) : ℝ) -
        (D₂ : ℝ) * (((N + 1 : ℕ) : ℝ) * (V : ℝ)) * ((R * S : ℕ) : ℝ) := by ring
    have hreal_exp : (D₂ : ℝ) * (((N + 1 : ℕ) : ℝ) * (V : ℝ)) * ((R * S : ℕ) : ℝ) +
        (V_img : ℝ) * ((N + 3 : ℕ) : ℝ) * ((R * S : ℕ) : ℝ) ≤
        ((D₂ : ℝ) * (((N + 3 : ℕ) : ℝ) * (α : ℝ)) + ((N + 1 + L_N : ℕ) : ℝ) * (T_tot : ℝ)) *
          ((R * S : ℕ) : ℝ) +
        ((N + 3 : ℕ) : ℝ) * (S : ℝ) * (α : ℝ) +
        3 * ((1 + D₁ + D₂ : ℕ) : ℝ) * ((N + 3 : ℕ) : ℝ) * (R : ℝ) * (α : ℝ) := by
      linarith
    linarith
  exact lt_of_mul_lt_mul_right hfinal (by positivity)

private theorem k3_bounded_fiber_path2_small_val_jrb_lbrtsk (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (hJ : JointRadicalBoundStmt)
    {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Poly₃ : MvPolynomial (Fin 3) ℚ) (α₀ B : ℕ), Poly₃ ≠ 0 ∧ 5 ≤ α₀ ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n →
        (∀ q_a ∈ eulerPreimagesSqfreeS P, ∀ q_b ∈ eulerPreimagesSqfreeS P, ∀ q_c ∈ eulerPreimagesSqfreeS P,
          q_a ≠ q_b → q_b ≠ q_c → q_a ≠ q_c →
          MvPolynomial.aeval
            (fun idx : Fin 3 ↦ match idx with
              | 0 => (1 : ℚ) / (q_a : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q_b : ℚ) ^ 3
              | 2 => (1 : ℚ) / (q_c : ℚ) ^ 3) Poly₃ ≠ 0) →
        ∀ (A : Finset ℕ) (f : ℕ → ℕ), A ⊆ eulerPreimagesSqfreeS P →
          (∀ w ∈ A, f w ∈ eulerPreimagesSqfreeS P ∧ f (f w) ∈ eulerPreimagesSqfreeS P ∧
            w ≠ f w ∧ f w ≠ f (f w) ∧ w ≠ f (f w) ∧
            w ∣ lockBCofactor P (f w) ∧ f w ∣ lockBCofactor P (f (f w))) →
          (∀ u ∈ eulerPreimagesSqfreeS P, (A.filter (fun w ↦ f w = u)).card ≤ D₁) →
          (∀ u ∈ eulerPreimagesSqfreeS P, (A.filter (fun w ↦ f (f w) = u)).card ≤ D₂) →
          (eulerPreimagesValSum P A : ℝ) < ε * (P.α : ℝ) := by
  classical
  set S : ℕ := Nat.ceil (96 * ((1 + D₁ + D₂ : ℕ) : ℝ) / ε) + 1
  set R : ℕ := Nat.ceil (32 / ε) + 1
  set N : ℕ := Nat.ceil (32 * (D₂ : ℝ) / ε) + 4
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Poly₃, C₃, hPoly₃, hC₃, hk3⟩ := lockB_k3_path_jrb hJ (1 / (S : ℝ)) (by positivity)
  set C₃' : ℝ := max 1 (C₃ / 2)
  obtain ⟨α₁, hα₁5, hconst⟩ := const_pow_card_le_p_pow_alpha_lbrtsk (le_max_left 1 (C₃ / 2)) hR1
  obtain ⟨L_N, hLN1, hmaster⟩ := master_Q_lower_and_upper_abc_lbrtsk K hABC hN1
  obtain ⟨B_hdom, _hBpos, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC
      (ε := ε / (32 * (D₂ : ℝ))) (by positivity)
  obtain ⟨α_pre, B_pre, hαpre5, hpre_small⟩ :=
    val_preimage_small_of_image_small_abc_lbrtsk K hABC (δ := 3 * ε / 4) (by positivity)
  set C_sqrt : ℕ := 2 * D₂ * (N + 1 + L_N)
  set α₀ : ℕ := max (max α₁ α_pre) (max (Nat.ceil (32 * (C_sqrt : ℝ) / ε) ^ 2 + 1)
    (Nat.ceil (224 * (D₂ : ℝ) / ε) + 1))
  set B : ℕ := max B_pre (Nat.ceil B_hdom + 1)
  have hα₀5 : 5 ≤ α₀ := le_trans hα₁5 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨Poly₃, α₀, B, hPoly₃, hα₀5, fun {n} hodd P hm_lt hα_ge hBn hne₃ A f hA hf hd₁ hd₂ ↦ ?_⟩
  have hα5 : 5 ≤ P.α := le_trans hα₀5 hα_ge
  have hα₁_le : α₁ ≤ P.α := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hα_ge
  have hαpre_le : α_pre ≤ P.α := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hα_ge
  have hBpre_le : B_pre ≤ n := le_trans (le_max_left _ _) hBn
  set S1 := eulerPreimagesSqfreeS P
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  set V := eulerPreimagesValSum P S1
  set d₁ : ℕ → ℕ := fun u ↦ (A.filter (fun w ↦ f w = u)).card
  set d₂ : ℕ → ℕ := fun u ↦ (A.filter (fun w ↦ f (f w) = u)).card
  set V_img := eulerPreimagesValSum P (A.image f)
  set W₂ : ℕ := ∑ u ∈ S1, d₂ u * v u
  have hImg_sub : A.image f ⊆ S1 := by
    intro u hu; obtain ⟨w, hwA, rfl⟩ := Finset.mem_image.mp hu; exact (hf w hwA).1
  have hVimg_le : V_img ≤ ∑ w ∈ A, v (f w) := by
    dsimp only [V_img]
    rw [(sqfreeS_val_sum_eq_lbrtsk P (A.image f) hImg_sub).2.2.1]
    have hfib : ∑ w ∈ A, v (f w) = ∑ u ∈ S1, d₁ u * v u := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun w hw ↦ (hf w hw).1)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2],
        Finset.sum_const, smul_eq_mul]
    rw [hfib]
    calc ∑ u ∈ A.image f, v u ≤ ∑ u ∈ A.image f, d₁ u * v u :=
          Finset.sum_le_sum fun u hu ↦ by
            obtain ⟨w, hwA, hwu⟩ := Finset.mem_image.mp hu
            have hd1_pos : 1 ≤ d₁ u := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwA, hwu⟩⟩
            exact Nat.le_mul_of_pos_left (v u) hd1_pos
      _ ≤ ∑ u ∈ S1, d₁ u * v u := Finset.sum_le_sum_of_subset hImg_sub
  have hW₂_eq : ∑ w ∈ A, v (f (f w)) = W₂ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w ↦ f (f w)) (fun w hw ↦ (hf w hw).2.1)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2],
      Finset.sum_const, smul_eq_mul]
  have hP₁_eq : ∏ w ∈ A, f w = ∏ u ∈ S1, u ^ d₁ u := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun w hw ↦ (hf w hw).1)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2, Finset.prod_const]
  have hP₂_eq : ∏ w ∈ A, f (f w) = ∏ u ∈ S1, u ^ d₂ u := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun w ↦ f (f w)) (fun w hw ↦ (hf w hw).2.1)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2, Finset.prod_const]
  have hterm : ∀ w ∈ A, (P.p : ℝ) ^ (v w + v (f w) + v (f (f w)) - 1) ≤
      C₃' * (f (f w) : ℝ) * ((w * f w * f (f w) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ))) := fun w hw ↦ by
    obtain ⟨hfwS, hffwS, hne1, hne2, hne3, hdvd1, hdvd2⟩ := hf w hw
    have hbound := hk3 n hodd P w (f w) (f (f w)) (hA hw) hfwS hffwS hne1 hne2 hne3 hdvd1 hdvd2
      (hne₃ w (hA hw) (f w) hfwS (f (f w)) hffwS hne1 hne2 hne3)
    have hle : C₃ / 2 ≤ C₃' := le_max_right 1 _
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (f (f w))))
      (by positivity : (0 : ℝ) ≤ ((w * f w * f (f w) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ))))
    linarith
  have hprod := Finset.prod_le_prod₀ (fun w _ ↦ by positivity) hterm
  have hL_ge : (P.p : ℝ) ^ (V_img + W₂) ≤ ∏ w ∈ A, (P.p : ℝ) ^ (v w + v (f w) + v (f (f w)) - 1) := by
    rw [Finset.prod_pow_eq_pow_sum]
    have hexp_ge : V_img + W₂ ≤ ∑ w ∈ A, (v w + v (f w) + v (f (f w)) - 1) := by
      calc V_img + W₂ ≤ (∑ w ∈ A, v (f w)) + (∑ w ∈ A, v (f (f w))) := by rw [hW₂_eq]; omega
        _ = ∑ w ∈ A, (v (f w) + v (f (f w))) := Finset.sum_add_distrib.symm
        _ ≤ ∑ w ∈ A, (v w + v (f w) + v (f (f w)) - 1) := Finset.sum_le_sum fun w hw ↦ by
              have hvw1 : 1 ≤ v w := (sqfreeS_mem_props_lbrtsk hodd P (hA hw)).2.2.2.2.2.2
              omega
    exact pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_le) hexp_ge
  have hQ_all_le : (∏ w ∈ A, (w * f w * f (f w))) ≤ (P.p ^ P.α) ^ (1 + D₁ + D₂) := by
    have hQS1_le : (∏ u ∈ S1, u) ≤ P.p ^ P.α := (sqfreeS_prod_lt_p_pow_alpha_lbrtsk hodd P hα5).le
    have hQA_le : (∏ w ∈ A, w) ≤ P.p ^ P.α := le_trans
      (Nat.le_of_dvd (Finset.prod_pos fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).1.pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ hA)) hQS1_le
    have hP1_le : (∏ w ∈ A, f w) ≤ (P.p ^ P.α) ^ D₁ := by
      rw [hP₁_eq]
      calc ∏ u ∈ S1, u ^ d₁ u ≤ ∏ u ∈ S1, u ^ D₁ :=
            Finset.prod_le_prod fun u hu ↦
              Nat.pow_le_pow_right (sqfreeS_mem_props_lbrtsk hodd P hu).1.pos (hd₁ u hu)
        _ = (∏ u ∈ S1, u) ^ D₁ := Finset.prod_pow S1 D₁ (fun u ↦ u)
        _ ≤ (P.p ^ P.α) ^ D₁ := Nat.pow_le_pow_left hQS1_le D₁
    have hP2_le : (∏ w ∈ A, f (f w)) ≤ (P.p ^ P.α) ^ D₂ := by
      rw [hP₂_eq]
      calc ∏ u ∈ S1, u ^ d₂ u ≤ ∏ u ∈ S1, u ^ D₂ :=
            Finset.prod_le_prod fun u hu ↦
              Nat.pow_le_pow_right (sqfreeS_mem_props_lbrtsk hodd P hu).1.pos (hd₂ u hu)
        _ = (∏ u ∈ S1, u) ^ D₂ := Finset.prod_pow S1 D₂ (fun u ↦ u)
        _ ≤ (P.p ^ P.α) ^ D₂ := Nat.pow_le_pow_left hQS1_le D₂
    calc ∏ w ∈ A, (w * f w * f (f w))
        = (∏ w ∈ A, w) * (∏ w ∈ A, f w) * (∏ w ∈ A, f (f w)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ ≤ (P.p ^ P.α) * (P.p ^ P.α) ^ D₁ * (P.p ^ P.α) ^ D₂ :=
            Nat.mul_le_mul (Nat.mul_le_mul hQA_le hP1_le) hP2_le
      _ = (P.p ^ P.α) ^ (1 + D₁ + D₂) := by rw [pow_add, pow_add, pow_one]
  set P₂ : ℕ := ∏ u ∈ S1, u ^ d₂ u
  have hcomb : (P.p : ℝ) ^ (V_img + W₂) ≤
      C₃' ^ A.card * (P₂ : ℝ) * (((P.p ^ P.α) ^ (1 + D₁ + D₂) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ))) := by
    have hR_eq : ∏ w ∈ A, (C₃' * (f (f w) : ℝ) * ((w * f w * f (f w) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ)))) =
        C₃' ^ A.card * (P₂ : ℝ) * ((∏ w ∈ A, (w * f w * f (f w)) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        ← Nat.cast_prod, hP₂_eq,
        ← finset_prod_rpow_lbrtsk A (fun w ↦ ((w * f w * f (f w) : ℕ) : ℝ)) _ (fun _ _ ↦ by positivity),
        ← Nat.cast_prod]
    rw [hR_eq] at hprod
    refine le_trans (le_trans hL_ge hprod) ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ_all_le) (by positivity)) (by positivity)
  -- Layer-decompose `P₂ ^ (N + 3)` using `master_Q_lower_and_upper_abc_lbrtsk` on `U k` (`k < D₂`)
  let U : ℕ → Finset ℕ := fun k ↦ S1.filter (fun u ↦ k + 1 ≤ d₂ u)
  have hlayer_choice : ∀ k ∈ Finset.range D₂, ∃ t : ℕ, t ^ 2 ≤ 4 * P.α ∧
      (P.p : ℝ) ^ ((N + 1) * V) * ((∏ u ∈ U k, u : ℕ) : ℝ) ^ (N + 3) ≤
        (P.p : ℝ) ^ ((N + 3) * P.α + (N + 1) * eulerPreimagesValSum P (U k) + (N + 1 + L_N) * t) :=
    fun k _ ↦ (hmaster hodd P hα5 (U k) (Finset.filter_subset _ _)).2
  choose t_fn ht_fn using hlayer_choice
  let t_all : ℕ → ℕ := fun k ↦ if hk : k ∈ Finset.range D₂ then t_fn k hk else 0
  set T_tot : ℕ := ∑ k ∈ Finset.range D₂, t_all k
  have hT_tot_r : (T_tot : ℝ) ≤ 2 * (D₂ : ℝ) * Real.sqrt (P.α : ℝ) := by
    calc (T_tot : ℝ) = ∑ k ∈ Finset.range D₂, (t_all k : ℝ) := by dsimp only [T_tot]; push_cast; rfl
      _ ≤ ∑ _k ∈ Finset.range D₂, (2 * Real.sqrt (P.α : ℝ)) := Finset.sum_le_sum fun k hk ↦ by
            have hsq : (t_all k : ℝ) ^ 2 ≤ (2 * Real.sqrt (P.α : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              have hnat : (t_all k) ^ 2 ≤ 4 * P.α := by
                simp only [t_all, hk, ↓reduceDIte]; exact (ht_fn k hk).1
              have : ((t_all k : ℝ)) ^ 2 ≤ 4 * (P.α : ℝ) := by exact_mod_cast hnat
              linarith
            exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
      _ = 2 * (D₂ : ℝ) * Real.sqrt (P.α : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hlayer_sp := fiber_layer_sum_prod_lbrtsk S1 d₂ v D₂ hd₂
  have hP₂_upper : (P.p : ℝ) ^ (D₂ * ((N + 1) * V)) * (P₂ : ℝ) ^ (N + 3) ≤
      (P.p : ℝ) ^ (D₂ * ((N + 3) * P.α) + (N + 1) * W₂ + (N + 1 + L_N) * T_tot) := by
    have hprod_k :
        (∏ k ∈ Finset.range D₂, ((P.p : ℝ) ^ ((N + 1) * V) * ((∏ u ∈ U k, u : ℕ) : ℝ) ^ (N + 3))) ≤
        ∏ k ∈ Finset.range D₂,
          (P.p : ℝ) ^ ((N + 3) * P.α + (N + 1) * eulerPreimagesValSum P (U k) + (N + 1 + L_N) * t_all k) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ by
        have h := (ht_fn k hk).2
        have ht_eq : t_fn k hk = t_all k := by simp only [t_all, hk, ↓reduceDIte]
        rw [ht_eq] at h
        exact h
    have hL_eq : ∏ k ∈ Finset.range D₂, ((P.p : ℝ) ^ ((N + 1) * V) * ((∏ u ∈ U k, u : ℕ) : ℝ) ^ (N + 3)) =
        (P.p : ℝ) ^ (D₂ * ((N + 1) * V)) * (P₂ : ℝ) ^ (N + 3) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm ((N + 1) * V) D₂,
        Finset.prod_pow (Finset.range D₂) (N + 3) (fun k ↦ ((∏ u ∈ U k, u : ℕ) : ℝ)),
        ← Nat.cast_prod, hlayer_sp.2]
    have hR_eq : ∏ k ∈ Finset.range D₂,
        (P.p : ℝ) ^ ((N + 3) * P.α + (N + 1) * eulerPreimagesValSum P (U k) + (N + 1 + L_N) * t_all k) =
        (P.p : ℝ) ^ (D₂ * ((N + 3) * P.α) + (N + 1) * W₂ + (N + 1 + L_N) * T_tot) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      have hVU_sum : ∑ k ∈ Finset.range D₂, eulerPreimagesValSum P (U k) = W₂ := by
        rw [Finset.sum_congr rfl fun k _ ↦ (sqfreeS_val_sum_eq_lbrtsk P (U k) (Finset.filter_subset _ _)).2.2.1]
        exact hlayer_sp.1
      rw [hVU_sum]
    rwa [hL_eq, hR_eq] at hprod_k
  -- Raise `hcomb` to `N + 3`, multiply by `P.p ^ (D₂ * (N + 1) * V)`, plug in `hP₂_upper`, raise to `R * S`
  have hcomb_N3 := pow_le_pow_left₀ (by positivity) hcomb (N + 3)
  rw [← pow_mul, mul_pow, mul_pow] at hcomb_N3
  have hmid : (P.p : ℝ) ^ (D₂ * ((N + 1) * V) + (V_img + W₂) * (N + 3)) ≤
      (C₃' ^ A.card) ^ (N + 3) *
        (P.p : ℝ) ^ (D₂ * ((N + 3) * P.α) + (N + 1) * W₂ + (N + 1 + L_N) * T_tot) *
        ((((P.p ^ P.α) ^ (1 + D₁ + D₂) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ)))) ^ (N + 3) := by
    calc (P.p : ℝ) ^ (D₂ * ((N + 1) * V) + (V_img + W₂) * (N + 3))
        = (P.p : ℝ) ^ (D₂ * ((N + 1) * V)) * (P.p : ℝ) ^ ((V_img + W₂) * (N + 3)) := pow_add _ _ _
      _ ≤ (P.p : ℝ) ^ (D₂ * ((N + 1) * V)) *
            ((C₃' ^ A.card) ^ (N + 3) * (P₂ : ℝ) ^ (N + 3) *
              ((((P.p ^ P.α) ^ (1 + D₁ + D₂) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ)))) ^ (N + 3)) :=
            mul_le_mul_of_nonneg_left hcomb_N3 (by positivity)
      _ = (C₃' ^ A.card) ^ (N + 3) *
            ((P.p : ℝ) ^ (D₂ * ((N + 1) * V)) * (P₂ : ℝ) ^ (N + 3)) *
            ((((P.p ^ P.α) ^ (1 + D₁ + D₂) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ)))) ^ (N + 3) := by ring
      _ ≤ (C₃' ^ A.card) ^ (N + 3) *
            (P.p : ℝ) ^ (D₂ * ((N + 3) * P.α) + (N + 1) * W₂ + (N + 1 + L_N) * T_tot) *
            ((((P.p ^ P.α) ^ (1 + D₁ + D₂) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ)))) ^ (N + 3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP₂_upper (by positivity)) (by positivity)
  have hmid_RS := pow_le_pow_left₀ (by positivity) hmid (R * S)
  rw [← pow_mul, mul_pow, mul_pow] at hmid_RS
  have hC_RS : ((C₃' ^ A.card) ^ (N + 3)) ^ (R * S) ≤ (P.p : ℝ) ^ ((N + 3) * S * P.α) := by
    have hre : ((C₃' ^ A.card) ^ (N + 3)) ^ (R * S) = ((C₃' ^ A.card) ^ R) ^ ((N + 3) * S) := by
      rw [← pow_mul (C₃' ^ A.card), ← pow_mul (C₃' ^ A.card)]; congr 1; ring
    rw [hre]
    calc ((C₃' ^ A.card) ^ R) ^ ((N + 3) * S) ≤ ((P.p : ℝ) ^ P.α) ^ ((N + 3) * S) :=
          pow_le_pow_left₀ (by positivity) (hconst hodd P hα₁_le A hA) _
      _ = (P.p : ℝ) ^ ((N + 3) * S * P.α) := by rw [← pow_mul, mul_comm]
  have hrpow_RS : (((((P.p ^ P.α) ^ (1 + D₁ + D₂) : ℕ) : ℝ) ^ (3 * (1 / (S : ℝ)))) ^ (N + 3)) ^ (R * S) =
      (P.p : ℝ) ^ (3 * (1 + D₁ + D₂) * (N + 3) * R * P.α) := by
    rw [← pow_mul, ← Real.rpow_natCast (_ ^ (3 * (1 / (S : ℝ)))) ((N + 3) * (R * S)),
      ← Real.rpow_mul (by positivity)]
    have hexp : 3 * (1 / (S : ℝ)) * (((N + 3) * (R * S) : ℕ) : ℝ) = ((3 * (N + 3) * R : ℕ) : ℝ) := by
      have hS_ne : (S : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul]
    congr 1; ring
  have hp_RS : (P.p : ℝ) ^ ((D₂ * ((N + 1) * V) + (V_img + W₂) * (N + 3)) * (R * S)) ≤
      (P.p : ℝ) ^ ((D₂ * ((N + 3) * P.α) + (N + 1) * W₂ + (N + 1 + L_N) * T_tot) * (R * S) +
        (N + 3) * S * P.α + 3 * (1 + D₁ + D₂) * (N + 3) * R * P.α) := by
    have hmid_p := le_trans hmid_RS (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_RS (by positivity)) (by positivity))
    rw [hrpow_RS, ← pow_mul (P.p : ℝ), ← pow_add, ← pow_add] at hmid_p
    convert hmid_p using 2; ring
  have hnat_RS : (D₂ * ((N + 1) * V) + (V_img + W₂) * (N + 3)) * (R * S) ≤
      (D₂ * ((N + 3) * P.α) + (N + 1) * W₂ + (N + 1 + L_N) * T_tot) * (R * S) +
        (N + 3) * S * P.α + 3 * (1 + D₁ + D₂) * (N + 3) * R * P.α :=
    (Nat.pow_le_pow_iff_right P.hp_prime.one_lt).mp
      ((Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow, Nat.cast_pow]; exact hp_RS))
  -- Drop `W₂` (`(N + 1) * W₂ ≤ (N + 3) * W₂`) and conclude `V_img < (ε / 4) * P.α`
  have hnat_noW2 : (D₂ * ((N + 1) * V) + V_img * (N + 3)) * (R * S) ≤
      (D₂ * ((N + 3) * P.α) + (N + 1 + L_N) * T_tot) * (R * S) +
        (N + 3) * S * P.α + 3 * (1 + D₁ + D₂) * (N + 3) * R * P.α := by
    have hW_le : (N + 1) * W₂ * (R * S) ≤ W₂ * (N + 3) * (R * S) :=
      Nat.mul_le_mul_right _ (by rw [mul_comm W₂]; exact Nat.mul_le_mul_right W₂ (by omega))
    have hL : (D₂ * ((N + 1) * V) + (V_img + W₂) * (N + 3)) * (R * S) =
        (D₂ * ((N + 1) * V) + V_img * (N + 3)) * (R * S) + W₂ * (N + 3) * (R * S) := by ring
    have hR : (D₂ * ((N + 3) * P.α) + (N + 1) * W₂ + (N + 1 + L_N) * T_tot) * (R * S) =
        (D₂ * ((N + 3) * P.α) + (N + 1 + L_N) * T_tot) * (R * S) + (N + 1) * W₂ * (R * S) := by ring
    omega
  have hBhdom_le : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hBn)
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hV_dom := (hhdom n P hα5 hm_lt hBhdom_le).2
  have hN_gt : 32 * (D₂ : ℝ) / ε < ((N + 3 : ℕ) : ℝ) := by
    have : 32 * (D₂ : ℝ) / ε ≤ (Nat.ceil (32 * (D₂ : ℝ) / ε) : ℝ) := Nat.le_ceil _
    dsimp only [N]; push_cast; linarith
  have hR_gt : 32 / ε < (R : ℝ) := by
    have : 32 / ε ≤ (Nat.ceil (32 / ε) : ℝ) := Nat.le_ceil _
    dsimp only [R]; push_cast; linarith
  have hS_gt : 96 * ((1 + D₁ + D₂ : ℕ) : ℝ) / ε < (S : ℝ) := by
    have h1 : 96 * ((1 + D₁ + D₂ : ℕ) : ℝ) / ε ≤
        (Nat.ceil (96 * ((1 + D₁ + D₂ : ℕ) : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (S : ℝ) = (Nat.ceil (96 * ((1 + D₁ + D₂ : ℕ) : ℝ) / ε) : ℝ) + 1 := by
      dsimp only [S]; rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hα_big : 224 * (D₂ : ℝ) / ε < (P.α : ℝ) := by
    have h1' : 224 * (D₂ : ℝ) / ε ≤ (Nat.ceil (224 * (D₂ : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2' : Nat.ceil (224 * (D₂ : ℝ) / ε) + 1 ≤ P.α :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hα_ge)
    have h3' : ((Nat.ceil (224 * (D₂ : ℝ) / ε) + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2'
    rw [Nat.cast_add, Nat.cast_one] at h3'; linarith
  have hC_lt : 32 * ((2 * D₂ * (N + 1 + L_N) : ℕ) : ℝ) / ε < Real.sqrt (P.α : ℝ) := by
    have h1' : 32 * (C_sqrt : ℝ) / ε ≤ (Nat.ceil (32 * (C_sqrt : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2' : Nat.ceil (32 * (C_sqrt : ℝ) / ε) ^ 2 + 1 ≤ P.α :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hα_ge)
    have h3' : ((Nat.ceil (32 * (C_sqrt : ℝ) / ε) : ℝ)) ^ 2 < (P.α : ℝ) := by
      have : ((Nat.ceil (32 * (C_sqrt : ℝ) / ε) ^ 2 + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2'
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this; linarith
    exact lt_of_le_of_lt h1' ((Real.lt_sqrt (Nat.cast_nonneg _)).mpr h3')
  have hVimg_lt : (V_img : ℝ) < (ε / 4) * (P.α : ℝ) :=
    k3_val_img_lt_of_nat_bound_lbrtsk hε hD₂ hS1 hR1 (by omega) hnat_noW2 hV_dom hT_tot_r
      hN_gt hR_gt hS_gt hα_big hC_lt
  have hVA_lt := hpre_small hodd P hm_lt hαpre_le hBpre_le A (A.image f) hA hImg_sub
    fun w hw ↦ ⟨f w, Finset.mem_image_of_mem f hw, (hf w hw).2.2.2.2.2.1⟩
  linarith

private theorem small_alpha_no_outclosed_jrb_lbrtsk (hJ : JointRadicalBoundStmt)
    {α₀ : ℕ} (hα₀5 : 5 ≤ α₀) :
    ∃ (Poly_E : MvPolynomial (Fin 2) ℚ) (B_E : ℕ), Poly_E ≠ 0 ∧
      ∀ {n : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.α < α₀ → P.m < P.p ^ P.α → B_E ≤ n →
        (∀ q ∈ eulerPreimagesSqfreeS P,
          MvPolynomial.aeval
            (fun idx : Fin 2 ↦ match idx with
              | 0 => (1 : ℚ) / (P.p : ℚ) ^ (P.α + 1)
              | 1 => (1 : ℚ) / (q : ℚ) ^ 3) Poly_E ≠ 0) →
        ∀ W ⊆ eulerPreimagesSqfreeS P, W.Nonempty →
          (∀ q ∈ W, q ∣ ∏ w ∈ W, lockBCofactor P w) → False := by
  set M : ℕ := 8 * α₀
  have hM40 : 40 ≤ M := by omega
  obtain ⟨Poly_E, C_E, hPolyE, hCE, heuler⟩ := lockB_k2_euler_single_prime_jrb hJ (1 / (M : ℝ)) (by positivity)
  set C_E' : ℝ := max 1 C_E
  set B_E : ℕ := Nat.ceil (C_E' ^ M) + 1
  refine ⟨Poly_E, B_E, hPolyE, fun {n} hodd hperf P hα5 hα_lt hm_lt hBn hneE W hW hWne hout ↦ ?_⟩
  have hVW_lt := (lockB_sinkless_and_cycle_closure_pure_nat hodd P hα5 W hW hout).1
  have hWcard_le : W.card ≤ eulerPreimagesValSum P W := by
    rw [(sqfreeS_val_sum_eq_lbrtsk P W hW).2.2.1,
      show W.card = ∑ _q ∈ W, 1 by simp only [Finset.sum_const, smul_eq_mul, mul_one]]
    exact Finset.sum_le_sum fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P (hW hq)).2.2.2.2.2.2
  obtain ⟨q_max, hq_mem, hq_max⟩ := Finset.exists_max_image W id hWne
  have hWcard_pos : 1 ≤ W.card := Finset.card_pos.mpr hWne
  have hp_lt_2q : P.p < 2 * q_max := by
    have hprod_le : ∏ q ∈ W, q ≤ q_max ^ W.card := by
      calc ∏ q ∈ W, q ≤ ∏ _q ∈ W, q_max := Finset.prod_le_prod fun q hq ↦ hq_max q hq
        _ = q_max ^ W.card := Finset.prod_const q_max
    have h2_le : 2 ≤ 2 ^ W.card := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ W.card := Nat.pow_le_pow_right (by decide) hWcard_pos
    have hpow_lt : P.p ^ W.card < (2 * q_max) ^ W.card := calc
      P.p ^ W.card ≤ P.p ^ eulerPreimagesValSum P W := Nat.pow_le_pow_right P.hp_prime.pos hWcard_le
      _ < 2 * ∏ q ∈ W, q := hVW_lt
      _ ≤ 2 ^ W.card * q_max ^ W.card := Nat.mul_le_mul h2_le hprod_le
      _ = (2 * q_max) ^ W.card := (mul_pow 2 q_max W.card).symm
    exact lt_of_pow_lt_pow_left₀ W.card (Nat.zero_le _) hpow_lt
  have hqS : q_max ∈ eulerPreimagesSqfreeS P := hW hq_mem
  have hqE : q_max ∈ eulerPreimages P := (Finset.mem_filter.mp hqS).1
  have he1 : P.m.factorization q_max = 1 := (Finset.mem_filter.mp hqS).2.2
  have hJ_q := (heuler n hodd hperf P q_max hqE (by rw [he1]; exact hneE q_max hqS)).2 hm_lt
  rw [he1] at hJ_q
  have hJ_M := pow_lt_pow_left₀ hJ_q (by positivity) (by omega : M ≠ 0)
  have hL_eq : (60 * ((P.p ^ (P.α + 1) : ℝ) * (q_max ^ (2 * 1 + 1) : ℝ)) ^ (1 - 1 / (M : ℝ))) ^ M =
      (60 : ℝ) ^ M * (P.p : ℝ) ^ ((P.α + 1) * (M - 1)) * (q_max : ℝ) ^ (3 * (M - 1)) := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 - 1 / (M : ℝ))) M, ← Real.rpow_mul (by positivity)]
    have hexp : (1 - 1 / (M : ℝ)) * (M : ℝ) = ((M - 1 : ℕ) : ℝ) := by
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      rw [hsub]; field_simp
    rw [hexp, Real.rpow_natCast, mul_pow, ← pow_mul, ← pow_mul, show 2 * 1 + 1 = 3 by decide, mul_assoc]
  have hR_eq : (C_E * (P.p : ℝ) ^ (P.α + 2) * (q_max : ℝ)) ^ M =
      C_E ^ M * (P.p : ℝ) ^ ((P.α + 2) * M) * (q_max : ℝ) ^ M := by
    rw [mul_pow, mul_pow, ← pow_mul]
  rw [hL_eq, hR_eq] at hJ_M
  have hq_pos : (0 : ℝ) < (q_max : ℝ) := Nat.cast_pos.mpr (sqfreeS_mem_props_lbrtsk hodd P hqS).1.pos
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_cancel : (60 : ℝ) ^ M * (q_max : ℝ) ^ (2 * M - 3) < C_E ^ M * (P.p : ℝ) ^ (M + P.α + 1) := by
    refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ ((P.α + 1) * (M - 1)) * (q_max : ℝ) ^ M) ?_ (by positivity)
    have hL : (60 : ℝ) ^ M * (q_max : ℝ) ^ (2 * M - 3) *
        ((P.p : ℝ) ^ ((P.α + 1) * (M - 1)) * (q_max : ℝ) ^ M) =
        (60 : ℝ) ^ M * (P.p : ℝ) ^ ((P.α + 1) * (M - 1)) * (q_max : ℝ) ^ (3 * (M - 1)) := by
      have : (2 * M - 3) + M = 3 * (M - 1) := by omega
      calc (60 : ℝ) ^ M * (q_max : ℝ) ^ (2 * M - 3) *
            ((P.p : ℝ) ^ ((P.α + 1) * (M - 1)) * (q_max : ℝ) ^ M)
          = (60 : ℝ) ^ M * (P.p : ℝ) ^ ((P.α + 1) * (M - 1)) *
              ((q_max : ℝ) ^ (2 * M - 3) * (q_max : ℝ) ^ M) := by ring
        _ = (60 : ℝ) ^ M * (P.p : ℝ) ^ ((P.α + 1) * (M - 1)) * (q_max : ℝ) ^ (3 * (M - 1)) := by
              rw [← pow_add, this]
    have hR : C_E ^ M * (P.p : ℝ) ^ (M + P.α + 1) *
        ((P.p : ℝ) ^ ((P.α + 1) * (M - 1)) * (q_max : ℝ) ^ M) =
        C_E ^ M * (P.p : ℝ) ^ ((P.α + 2) * M) * (q_max : ℝ) ^ M := by
      have : (M + P.α + 1) + (P.α + 1) * (M - 1) = (P.α + 2) * M := by
        zify [show 1 ≤ M by omega]; ring
      calc C_E ^ M * (P.p : ℝ) ^ (M + P.α + 1) *
            ((P.p : ℝ) ^ ((P.α + 1) * (M - 1)) * (q_max : ℝ) ^ M)
          = C_E ^ M * ((P.p : ℝ) ^ (M + P.α + 1) * (P.p : ℝ) ^ ((P.α + 1) * (M - 1))) * (q_max : ℝ) ^ M := by ring
        _ = C_E ^ M * (P.p : ℝ) ^ ((P.α + 2) * M) * (q_max : ℝ) ^ M := by rw [← pow_add, this]
    rwa [hL, hR]
  have hp_2M3 : (P.p : ℝ) ^ (2 * M - 3) < (60 : ℝ) ^ M * (q_max : ℝ) ^ (2 * M - 3) := by
    have h2 : (2 : ℝ) ^ (2 * M - 3) ≤ (60 : ℝ) ^ M := calc
      (2 : ℝ) ^ (2 * M - 3) ≤ (2 : ℝ) ^ (2 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (4 : ℝ) ^ M := by rw [pow_mul]; norm_num
      _ ≤ (60 : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
    calc (P.p : ℝ) ^ (2 * M - 3) < (2 * (q_max : ℝ)) ^ (2 * M - 3) :=
          pow_lt_pow_left₀ (by exact_mod_cast hp_lt_2q) hp_pos.le (by omega)
      _ = (2 : ℝ) ^ (2 * M - 3) * (q_max : ℝ) ^ (2 * M - 3) := mul_pow _ _ _
      _ ≤ (60 : ℝ) ^ M * (q_max : ℝ) ^ (2 * M - 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hp_3α₀ : (P.p : ℝ) ^ (3 * α₀) < C_E' ^ M := by
    have hexp_ge : 3 * α₀ + (M + P.α + 1) ≤ 2 * M - 3 := by omega
    have h1 : (P.p : ℝ) ^ (3 * α₀) * (P.p : ℝ) ^ (M + P.α + 1) < C_E ^ M * (P.p : ℝ) ^ (M + P.α + 1) := calc
      (P.p : ℝ) ^ (3 * α₀) * (P.p : ℝ) ^ (M + P.α + 1)
          = (P.p : ℝ) ^ (3 * α₀ + (M + P.α + 1)) := (pow_add _ _ _).symm
      _ ≤ (P.p : ℝ) ^ (2 * M - 3) := pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_le) hexp_ge
      _ < C_E ^ M * (P.p : ℝ) ^ (M + P.α + 1) := lt_trans hp_2M3 hp_cancel
    have h2 : (P.p : ℝ) ^ (3 * α₀) < C_E ^ M := lt_of_mul_lt_mul_right h1 (by positivity)
    exact lt_of_lt_of_le h2 (pow_le_pow_left₀ hCE.le (le_max_right 1 C_E) M)
  have hn_lt : (n : ℝ) < (P.p : ℝ) ^ (3 * α₀) := by
    have hn_nat : n < P.p ^ (3 * α₀) := by
      have hm2 : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ P.p ^ (3 * α₀) := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
    exact_mod_cast hn_nat
  have hB_le : C_E' ^ M < (n : ℝ) := by
    have h1 : C_E' ^ M ≤ (Nat.ceil (C_E' ^ M) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (C_E' ^ M) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hBn
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  linarith

/-- **Block 4 — Theorem 11 (Fixed-`k = 2, 3` `JRB` Closure of ALL Directed Cycles of ANY Length `ℓ ≥ 2` and ALL 2-Cycles)**:
Under `EffectiveABCConjectureStmt K` + `JointRadicalBoundStmt`, for every `ε₀ > 0`, there exist
fixed nonzero polynomials `Poly₂ : MvPolynomial (Fin 2) ℚ`, `Poly₃ : MvPolynomial (Fin 3) ℚ`
(100% independent of `|S₁|, α, p`) and a threshold `B : ℕ` such that every Lock B OPN
(`5 ≤ P.α`, `P.m < P.p ^ P.α`, `B ≤ n`) avoiding `Poly₂ = 0` and `Poly₃ = 0` satisfies:
1. The FULL union `lockBCofactorSCyc2 P` of all 2-cycles (even overlapping) has valuation `< ε₀ * P.α`;
2. Every vertex-disjoint union `C ⊆ eulerPreimagesSqfreeS P` of directed cycles of arbitrary lengths
   `ℓ ≥ 2` has total valuation `< ε₀ * P.α`;
3. Every directed cycle `f : Fin ℓ → ℕ` of ANY length `ℓ ≥ 2` has total valuation `< ε₀ * P.α`. -/
theorem lockB_all_cycles_small_valuation_jrb (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (hJ : JointRadicalBoundStmt)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (Poly₃ : MvPolynomial (Fin 3) ℚ) (B : ℕ),
      Poly₂ ≠ 0 ∧ Poly₃ ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.m < P.p ^ P.α → B ≤ n →
        (∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
          MvPolynomial.aeval
            (fun idx : Fin 2 ↦ match idx with
              | 0 => (1 : ℚ) / (q₁ : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q₂ : ℚ) ^ 3) Poly₂ ≠ 0) →
        (∀ q ∈ eulerPreimagesSqfreeS P,
          MvPolynomial.aeval
            (fun idx : Fin 2 ↦ match idx with
              | 0 => (1 : ℚ) / (P.p : ℚ) ^ (P.α + 1)
              | 1 => (1 : ℚ) / (q : ℚ) ^ 3) Poly₂ ≠ 0) →
        (∀ q_a ∈ eulerPreimagesSqfreeS P, ∀ q_b ∈ eulerPreimagesSqfreeS P, ∀ q_c ∈ eulerPreimagesSqfreeS P,
          q_a ≠ q_b → q_b ≠ q_c → q_a ≠ q_c →
          MvPolynomial.aeval
            (fun idx : Fin 3 ↦ match idx with
              | 0 => (1 : ℚ) / (q_a : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q_b : ℚ) ^ 3
              | 2 => (1 : ℚ) / (q_c : ℚ) ^ 3) Poly₃ ≠ 0) →
        (eulerPreimagesValSum P (lockBCofactorSCyc2 P) : ℝ) < ε₀ * (P.α : ℝ) ∧
        (∀ C ⊆ eulerPreimagesSqfreeS P,
          (∃ g : ℕ → ℕ, Set.BijOn g C C ∧ ∀ q ∈ C, q ∣ lockBCofactor P (g q)) →
          (eulerPreimagesValSum P C : ℝ) < ε₀ * (P.α : ℝ)) ∧
        (∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (f : Fin ℓ → ℕ), Function.Injective f →
          (∀ i : Fin ℓ, f i ∈ eulerPreimagesSqfreeS P ∧
            f i ∣ lockBCofactor P (f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)) →
          (eulerPreimagesValSum P (Finset.univ.image f) : ℝ) < ε₀ * (P.α : ℝ)) := by
  classical
  obtain ⟨Poly₂_c, α₂, B₂, hPoly₂c, hα₂5, hcyc2⟩ :=
    k2_full_scyc2_small_val_jrb_lbrtsk K hABC hJ (ε := ε₀ / 2) (by positivity)
  obtain ⟨Poly₃, α₃, B₃, hPoly₃, hα₃5, hpath3⟩ :=
    k3_bounded_fiber_path2_small_val_jrb_lbrtsk K hABC hJ (D₁ := 1) (D₂ := 1) (by decide) (by decide)
      (ε := ε₀ / 2) (by positivity)
  set α₀ : ℕ := max α₂ α₃
  have hα₀5 : 5 ≤ α₀ := le_trans hα₂5 (le_max_left _ _)
  obtain ⟨Poly_E, B_E, hPolyE, hsmall⟩ := small_alpha_no_outclosed_jrb_lbrtsk hJ hα₀5
  set Poly₂ : MvPolynomial (Fin 2) ℚ := Poly₂_c * Poly_E
  have hPoly₂ : Poly₂ ≠ 0 := mul_ne_zero hPoly₂c hPolyE
  set B : ℕ := max B_E (max B₂ B₃)
  refine ⟨Poly₂, Poly₃, B, hPoly₂, hPoly₃, fun n hodd hperf P hα5 hm_lt hBn hne₂_pair hne₂_e hne₃ ↦ ?_⟩
  have hne₂c : ∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
      MvPolynomial.aeval
        (fun idx : Fin 2 ↦ match idx with
          | 0 => (1 : ℚ) / (q₁ : ℚ) ^ 3
          | 1 => (1 : ℚ) / (q₂ : ℚ) ^ 3) Poly₂_c ≠ 0 := fun q₁ h1 q₂ h2 hne ↦ by
    have h := hne₂_pair q₁ h1 q₂ h2 hne
    dsimp only [Poly₂] at h; rw [map_mul] at h; exact left_ne_zero_of_mul h
  have hneE : ∀ q ∈ eulerPreimagesSqfreeS P,
      MvPolynomial.aeval
        (fun idx : Fin 2 ↦ match idx with
          | 0 => (1 : ℚ) / (P.p : ℚ) ^ (P.α + 1)
          | 1 => (1 : ℚ) / (q : ℚ) ^ 3) Poly_E ≠ 0 := fun q hq ↦ by
    have h := hne₂_e q hq
    dsimp only [Poly₂] at h; rw [map_mul] at h; exact right_ne_zero_of_mul h
  have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (show 0 < P.α by omega)
  have hcyc_main : (eulerPreimagesValSum P (lockBCofactorSCyc2 P) : ℝ) < ε₀ * (P.α : ℝ) ∧
      (∀ C ⊆ eulerPreimagesSqfreeS P,
        (∃ g : ℕ → ℕ, Set.BijOn g C C ∧ ∀ q ∈ C, q ∣ lockBCofactor P (g q)) →
        (eulerPreimagesValSum P C : ℝ) < ε₀ * (P.α : ℝ)) := by
    by_cases hα_ge : α₀ ≤ P.α
    · have hScyc2_lt : (eulerPreimagesValSum P (lockBCofactorSCyc2 P) : ℝ) < (ε₀ / 2) * (P.α : ℝ) :=
        hcyc2 hodd P hm_lt (le_trans (le_max_left _ _) hα_ge)
          (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBn) hne₂c
      refine ⟨by linarith, fun C hC ⟨g, hbij, hdvd⟩ ↦ ?_⟩
      set C₂ := C.filter (fun q ↦ g (g q) = q)
      set C₃ := C.filter (fun q ↦ g (g q) ≠ q)
      have hC₂_sub : C₂ ⊆ lockBCofactorSCyc2 P := fun q hq ↦ by
        have hqC := (Finset.mem_filter.mp hq).1
        have hgg := (Finset.mem_filter.mp hq).2
        have hgC : g q ∈ C := hbij.mapsTo hqC
        have hne : g q ≠ q := fun h ↦ by
          have hd := hdvd q hqC; rw [h] at hd
          exact not_dvd_own_cofactor_lbrtsk hodd P (hC hqC) hd
        have hgdvd : g q ∣ lockBCofactor P q := by
          have hd := hdvd (g q) hgC; rwa [hgg] at hd
        exact Finset.mem_filter.mpr ⟨hC hqC, ⟨g q, hC hgC, hne, hdvd q hqC, hgdvd⟩⟩
      have hVC₂_lt : (eulerPreimagesValSum P C₂ : ℝ) < (ε₀ / 2) * (P.α : ℝ) := by
        have hle : eulerPreimagesValSum P C₂ ≤ eulerPreimagesValSum P (lockBCofactorSCyc2 P) :=
          Finset.sum_le_sum_of_subset hC₂_sub
        have hle_r : (eulerPreimagesValSum P C₂ : ℝ) ≤ (eulerPreimagesValSum P (lockBCofactorSCyc2 P) : ℝ) :=
          Nat.cast_le.mpr hle
        linarith
      have hC₃_sub : C₃ ⊆ eulerPreimagesSqfreeS P := Finset.Subset.trans (Finset.filter_subset _ _) hC
      have hVC₃_lt : (eulerPreimagesValSum P C₃ : ℝ) < (ε₀ / 2) * (P.α : ℝ) := by
        refine hpath3 hodd P hm_lt (le_trans (le_max_right _ _) hα_ge)
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hBn) hne₃ C₃ g hC₃_sub ?_ ?_ ?_
        · intro w hw
          have hwC := (Finset.mem_filter.mp hw).1
          have hgg := (Finset.mem_filter.mp hw).2
          have hgwC : g w ∈ C := hbij.mapsTo hwC
          have hggwC : g (g w) ∈ C := hbij.mapsTo hgwC
          have hne1 : w ≠ g w := fun h ↦ by
            have hd := hdvd w hwC; rw [← h] at hd
            exact not_dvd_own_cofactor_lbrtsk hodd P (hC hwC) hd
          have hne2 : g w ≠ g (g w) := fun h ↦ by
            have hd := hdvd (g w) hgwC; rw [← h] at hd
            exact not_dvd_own_cofactor_lbrtsk hodd P (hC hgwC) hd
          exact ⟨hC hgwC, hC hggwC, hne1, hne2, hgg.symm, hdvd w hwC, hdvd (g w) hgwC⟩
        · intro u _
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          have haC := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
          have hbC := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
          exact hbij.injOn haC hbC ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        · intro u _
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          have haC := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
          have hbC := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
          have hgab : g a = g b := hbij.injOn (hbij.mapsTo haC) (hbij.mapsTo hbC)
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          exact hbij.injOn haC hbC hgab
      have hsplit : eulerPreimagesValSum P C₂ + eulerPreimagesValSum P C₃ = eulerPreimagesValSum P C := by
        dsimp only [C₂, C₃, eulerPreimagesValSum]
        exact Finset.sum_filter_add_sum_filter_not C (fun q ↦ g (g q) = q) _
      have hsplit_r : (eulerPreimagesValSum P C₂ : ℝ) + (eulerPreimagesValSum P C₃ : ℝ) =
          (eulerPreimagesValSum P C : ℝ) := by exact_mod_cast hsplit
      linarith
    · push Not at hα_ge
      have hBE_le : B_E ≤ n := le_trans (le_max_left _ _) hBn
      have hno_oc := hsmall hodd hperf P hα5 hα_ge hm_lt hBE_le hneE
      have hScyc2_empty : lockBCofactorSCyc2 P = ∅ := by
        by_contra hne
        have hne' := Finset.ne_empty_iff_nonempty.mp hne
        refine hno_oc (lockBCofactorSCyc2 P) (Finset.filter_subset _ _) hne' fun q hq ↦ ?_
        obtain ⟨r, hrS1, hrne, hqr, hrq⟩ := (Finset.mem_filter.mp hq).2
        have hr_cyc : r ∈ lockBCofactorSCyc2 P :=
          Finset.mem_filter.mpr ⟨hrS1, ⟨q, (Finset.mem_filter.mp hq).1, hrne.symm, hrq, hqr⟩⟩
        exact dvd_trans hqr (Finset.dvd_prod_of_mem _ hr_cyc)
      refine ⟨by rw [hScyc2_empty]; simp only [eulerPreimagesValSum, Finset.sum_empty, Nat.cast_zero]; positivity,
        fun C hC ⟨g, hbij, hdvd⟩ ↦ ?_⟩
      have hC_empty : C = ∅ := by
        by_contra hne
        exact hno_oc C hC (Finset.ne_empty_iff_nonempty.mp hne) fun q hq ↦
          dvd_trans (hdvd q hq) (Finset.dvd_prod_of_mem _ (hbij.mapsTo hq))
      rw [hC_empty]; simp only [eulerPreimagesValSum, Finset.sum_empty, Nat.cast_zero]; positivity
  refine ⟨hcyc_main.1, hcyc_main.2, fun ℓ hℓ f hfinj hf ↦ ?_⟩
  set C := Finset.univ.image f
  have hC_sub : C ⊆ eulerPreimagesSqfreeS P := by
    intro q hq; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact (hf i).1
  let step : Fin ℓ → Fin ℓ := fun i ↦ ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  let g : ℕ → ℕ := fun q ↦ if h : ∃ i : Fin ℓ, f i = q then f (step (Classical.choose h)) else q
  have hg_f : ∀ i : Fin ℓ, g (f i) = f (step i) := fun i ↦ by
    have hex : ∃ j : Fin ℓ, f j = f i := ⟨i, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    have hch : Classical.choose hex = i := hfinj (Classical.choose_spec hex)
    rw [hch]
  have hbij : Set.BijOn g C C := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      rw [hg_f i]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ _))
    · intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      rw [hg_f i, hg_f j] at hab
      have hst : step i = step j := hfinj hab
      have hval : (i.val + 1) % ℓ = (j.val + 1) % ℓ := congrArg Fin.val hst
      have hij : i = j := Fin.ext (by
        have hi := i.isLt; have hj := j.isLt
        by_cases hi1 : i.val + 1 < ℓ <;> by_cases hj1 : j.val + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
        · have : j.val + 1 = ℓ := by omega
          rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at hval; omega
        · have : i.val + 1 = ℓ := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
        · omega)
      rw [hij]
    · intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      let i : Fin ℓ := ⟨(j.val + ℓ - 1) % ℓ, Nat.mod_lt _ (by omega)⟩
      refine ⟨f i, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ _)), ?_⟩
      rw [hg_f i]; congr 1
      apply Fin.ext
      dsimp only [step, i]
      have hj := j.isLt
      by_cases hj0 : j.val = 0
      · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ),
          show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
      · have hmod : (j.val + ℓ - 1) % ℓ = j.val - 1 := by
          have : j.val + ℓ - 1 = (j.val - 1) + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
  exact hcyc_main.2 C hC_sub ⟨g, hbij, fun q hq ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    rw [hg_f i]; exact (hf i).2⟩

private theorem prime_dvd_finset_prod_lbrtsk {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {g : ℕ → ℕ}
    (hdvd : p ∣ ∏ w ∈ s, g w) : ∃ w ∈ s, p ∣ g w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨w, hw, hpw⟩ := ih h2
      exact ⟨w, Finset.mem_insert_of_mem hw, hpw⟩

/-- **Block 4 — Theorem 12 (100% Unconditional Pure-`Finset` Functional-Graph 4-Way & 5-Way Covers)**:
For every odd `n` and `P : OddPerfectParams n`, setting `S₁ := eulerPreimagesSqfreeS P`,
`S_out := lockBCofactorSOut P`, `S_cyc2 := lockBCofactorSCyc2 P`, `S_high := lockBCofactorSHigh P`,
and `S_bad := lockBCofactorSBad P = S_out ∪ S_high` (Prober Fix #3):
1. There exists a successor map `f : ℕ → ℕ` on `S₁ \ S_out` with `f q ∈ S₁`, `f q ≠ q`, and
   `q ∣ lockBCofactor P (f q)`;
2. **Cover 1 (4-way)**: `S₁ ⊆ S_out ∪ N^-(S_out) ∪ S_cyc2 ∪ N^-(M)`, where `M` is the set of
   middle vertices of distinct length-2 directed paths in `S₁`;
3. **Cover 2 (5-way)**: `S₁ ⊆ S_out ∪ S_cyc2 ∪ S_path2_ne ∪ N^-(S_bad) ∪ N^-(N^-(S_bad))`, where
   `S_path2_ne := (S₁ \ S_out).filter (fun w ↦ f w ∉ S_bad ∧ f (f w) ∉ S_bad ∧ f (f w) ≠ w)`;
4. On `S_path2_ne`, every `w` gives a distinct length-2 path `w → f w → f (f w)` in `S₁`, and
   BOTH `w ↦ f w` and `w ↦ f (f w)` are injective (`Set.InjOn f S_path2_ne ∧ Set.InjOn (f ∘ f) S_path2_ne`). -/
theorem lockB_functional_graph_four_way_cover_pure_nat {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) :
    let S₁ := eulerPreimagesSqfreeS P
    let S_out := lockBCofactorSOut P
    let S_cyc2 := lockBCofactorSCyc2 P
    let S_bad := lockBCofactorSBad P
    let M := (S₁ \ S_out).filter (fun j ↦ ∃ a ∈ S₁, ∃ c ∈ S₁,
      a ≠ j ∧ j ≠ c ∧ a ≠ c ∧ a ∣ lockBCofactor P j ∧ j ∣ lockBCofactor P c)
    ∃ f : ℕ → ℕ,
      let S_path2_ne := (S₁ \ S_out).filter (fun w ↦ f w ∉ S_bad ∧ f (f w) ∉ S_bad ∧ f (f w) ≠ w)
      (∀ q ∈ S₁ \ S_out, f q ∈ S₁ ∧ f q ≠ q ∧ q ∣ lockBCofactor P (f q)) ∧
      S₁ ⊆ S_out ∪ lockBInNeighbors P S_out ∪ S_cyc2 ∪ lockBInNeighbors P M ∧
      S₁ ⊆ S_out ∪ S_cyc2 ∪ S_path2_ne ∪ lockBInNeighbors P S_bad ∪
        lockBInNeighbors P (lockBInNeighbors P S_bad) ∧
      (∀ w ∈ S_path2_ne, f w ∈ S₁ ∧ f (f w) ∈ S₁ ∧
        w ≠ f w ∧ f w ≠ f (f w) ∧ w ≠ f (f w) ∧
        w ∣ lockBCofactor P (f w) ∧ f w ∣ lockBCofactor P (f (f w))) ∧
      Set.InjOn f S_path2_ne ∧ Set.InjOn (f ∘ f) S_path2_ne := by
  classical
  intro S₁ S_out S_cyc2 S_bad M
  have hex_succ : ∀ q ∈ S₁ \ S_out, ∃ w ∈ S₁, q ∣ lockBCofactor P w := fun q hq ↦ by
    have hqS := (Finset.mem_sdiff.mp hq).1
    have hq_not_out := (Finset.mem_sdiff.mp hq).2
    have hqp := (sqfreeS_mem_props_lbrtsk hodd P hqS).1
    have hdvd_prod : q ∣ ∏ w ∈ S₁, lockBCofactor P w := by
      by_contra hnd; exact hq_not_out (Finset.mem_filter.mpr ⟨hqS, hnd⟩)
    exact prime_dvd_finset_prod_lbrtsk hqp hdvd_prod
  let f : ℕ → ℕ := fun q ↦ if h : ∃ w ∈ S₁, q ∣ lockBCofactor P w then Classical.choose h else q
  have hf_prop : ∀ q ∈ S₁ \ S_out, f q ∈ S₁ ∧ f q ≠ q ∧ q ∣ lockBCofactor P (f q) := fun q hq ↦ by
    have hex := hex_succ q hq
    have hspec := Classical.choose_spec hex
    have hfeq : f q = Classical.choose hex := by simp only [f, hex, ↓reduceDIte]
    rw [hfeq]
    have hne : Classical.choose hex ≠ q := fun heq ↦ by
      have hd := hspec.2; rw [heq] at hd
      exact not_dvd_own_cofactor_lbrtsk hodd P (Finset.mem_sdiff.mp hq).1 hd
    exact ⟨hspec.1, hne, hspec.2⟩
  refine ⟨f, ?_⟩
  intro S_path2_ne
  have hcov1 : S₁ ⊆ S_out ∪ lockBInNeighbors P S_out ∪ S_cyc2 ∪ lockBInNeighbors P M := by
    intro q hq
    by_cases hq_out : q ∈ S_out
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq_out))
    · have hq_in : q ∈ S₁ \ S_out := Finset.mem_sdiff.mpr ⟨hq, hq_out⟩
      obtain ⟨hjqS, hjne, hq_dvd_j⟩ := hf_prop q hq_in
      by_cases hj_out : f q ∈ S_out
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hq, ⟨f q, hj_out, hq_dvd_j⟩⟩)))
      · have hj_in : f q ∈ S₁ \ S_out := Finset.mem_sdiff.mpr ⟨hjqS, hj_out⟩
        obtain ⟨hkS, hkne, hj_dvd_k⟩ := hf_prop (f q) hj_in
        by_cases hkq : f (f q) = q
        · have hjdvdq : f q ∣ lockBCofactor P q := by rwa [hkq] at hj_dvd_k
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hq, ⟨f q, hjqS, hjne, hq_dvd_j, hjdvdq⟩⟩))
        · have hjM : f q ∈ M := Finset.mem_filter.mpr
            ⟨hj_in, ⟨q, hq, f (f q), hkS, hjne.symm, hkne.symm, Ne.symm hkq, hq_dvd_j, hj_dvd_k⟩⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, ⟨f q, hjM, hq_dvd_j⟩⟩)
  have hcov2 : S₁ ⊆ S_out ∪ S_cyc2 ∪ S_path2_ne ∪ lockBInNeighbors P S_bad ∪
      lockBInNeighbors P (lockBInNeighbors P S_bad) := by
    intro w hw
    by_cases hw_out : w ∈ S_out
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hw_out)))
    · have hw_in : w ∈ S₁ \ S_out := Finset.mem_sdiff.mpr ⟨hw, hw_out⟩
      obtain ⟨hfwS, hfw_ne, hw_dvd⟩ := hf_prop w hw_in
      by_cases hfw_bad : f w ∈ S_bad
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hw, ⟨f w, hfw_bad, hw_dvd⟩⟩))
      · have hfw_not_out : f w ∉ S_out := fun h ↦ hfw_bad (Finset.mem_union_left _ h)
        have hfw_in : f w ∈ S₁ \ S_out := Finset.mem_sdiff.mpr ⟨hfwS, hfw_not_out⟩
        obtain ⟨hffwS, hffw_ne, hfw_dvd⟩ := hf_prop (f w) hfw_in
        by_cases hffw_bad : f (f w) ∈ S_bad
        · have hfw_nb : f w ∈ lockBInNeighbors P S_bad :=
            Finset.mem_filter.mpr ⟨hfwS, ⟨f (f w), hffw_bad, hfw_dvd⟩⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, ⟨f w, hfw_nb, hw_dvd⟩⟩)
        · by_cases hffw_eq : f (f w) = w
          · have hfwdvdw : f w ∣ lockBCofactor P w := by rwa [hffw_eq] at hfw_dvd
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hw, ⟨f w, hfwS, hfw_ne, hw_dvd, hfwdvdw⟩⟩))))
          · have hw_p2 : w ∈ S_path2_ne :=
              Finset.mem_filter.mpr ⟨hw_in, hfw_bad, hffw_bad, hffw_eq⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw_p2))
  have hp2_props : ∀ w ∈ S_path2_ne, f w ∈ S₁ ∧ f (f w) ∈ S₁ ∧
      w ≠ f w ∧ f w ≠ f (f w) ∧ w ≠ f (f w) ∧
      w ∣ lockBCofactor P (f w) ∧ f w ∣ lockBCofactor P (f (f w)) := fun w hw ↦ by
    obtain ⟨hw_in, hfw_nbad, _, hffw_ne_w⟩ := Finset.mem_filter.mp hw
    obtain ⟨hfwS, hfw_ne, hw_dvd⟩ := hf_prop w hw_in
    have hfw_in : f w ∈ S₁ \ S_out := Finset.mem_sdiff.mpr ⟨hfwS, fun h ↦ hfw_nbad (Finset.mem_union_left _ h)⟩
    obtain ⟨hffwS, hffw_ne, hfw_dvd⟩ := hf_prop (f w) hfw_in
    exact ⟨hfwS, hffwS, hfw_ne.symm, hffw_ne.symm, hffw_ne_w.symm, hw_dvd, hfw_dvd⟩
  have hInj_f : Set.InjOn f S_path2_ne := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    have hw₁' := Finset.mem_coe.mp hw₁
    have hw₂' := Finset.mem_coe.mp hw₂
    obtain ⟨hw₁_in, hfw₁_nbad, _, _⟩ := Finset.mem_filter.mp hw₁'
    have hfw₁_not_high : f w₁ ∉ lockBCofactorSHigh P := fun h ↦ hfw₁_nbad (Finset.mem_union_right _ h)
    have hfw₁S := (hp2_props w₁ hw₁').1
    have hcard_le1 : (S₁.filter (fun r ↦ r ∣ lockBCofactor P (f w₁))).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact hfw₁_not_high (Finset.mem_filter.mpr ⟨hfw₁S, by dsimp only [S₁] at hgt; omega⟩)
    have hw₁_mem : w₁ ∈ S₁.filter (fun r ↦ r ∣ lockBCofactor P (f w₁)) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw₁_in).1, (hp2_props w₁ hw₁').2.2.2.2.2.1⟩
    have hw₂_mem : w₂ ∈ S₁.filter (fun r ↦ r ∣ lockBCofactor P (f w₁)) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₂').1).1,
        hfeq ▸ (hp2_props w₂ hw₂').2.2.2.2.2.1⟩
    exact Finset.card_le_one.mp hcard_le1 w₁ hw₁_mem w₂ hw₂_mem
  have hInj_ff : Set.InjOn (f ∘ f) S_path2_ne := by
    intro w₁ hw₁ w₂ hw₂ hffeq
    have hw₁' := Finset.mem_coe.mp hw₁
    have hw₂' := Finset.mem_coe.mp hw₂
    obtain ⟨_, _, hffw₁_nbad, _⟩ := Finset.mem_filter.mp hw₁'
    have hffw₁_not_high : f (f w₁) ∉ lockBCofactorSHigh P := fun h ↦ hffw₁_nbad (Finset.mem_union_right _ h)
    have hffw₁S := (hp2_props w₁ hw₁').2.1
    have hcard_le1 : (S₁.filter (fun r ↦ r ∣ lockBCofactor P (f (f w₁)))).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact hffw₁_not_high (Finset.mem_filter.mpr ⟨hffw₁S, by dsimp only [S₁] at hgt; omega⟩)
    have hfw₁_mem : f w₁ ∈ S₁.filter (fun r ↦ r ∣ lockBCofactor P (f (f w₁))) :=
      Finset.mem_filter.mpr ⟨(hp2_props w₁ hw₁').1, (hp2_props w₁ hw₁').2.2.2.2.2.2⟩
    have hfw₂_mem : f w₂ ∈ S₁.filter (fun r ↦ r ∣ lockBCofactor P (f (f w₁))) :=
      Finset.mem_filter.mpr ⟨(hp2_props w₂ hw₂').1,
        (show f (f w₁) = f (f w₂) from hffeq) ▸ (hp2_props w₂ hw₂').2.2.2.2.2.2⟩
    have hfeq : f w₁ = f w₂ := Finset.card_le_one.mp hcard_le1 (f w₁) hfw₁_mem (f w₂) hfw₂_mem
    exact hInj_f hw₁ hw₂ hfeq
  exact ⟨hf_prop, hcov1, hcov2, hp2_props, hInj_f, hInj_ff⟩

private theorem val_sum_union_le_lbrtsk {n : ℕ} (P : OddPerfectParams n) (A B : Finset ℕ) :
    eulerPreimagesValSum P (A ∪ B) ≤ eulerPreimagesValSum P A + eulerPreimagesValSum P B := by
  classical
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun q ↦ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)
  change eulerPreimagesValSum P (A ∪ B) + eulerPreimagesValSum P (A ∩ B) =
    eulerPreimagesValSum P A + eulerPreimagesValSum P B at h
  omega

private theorem card_double_fiber_le_sq_lbrtsk {n : ℕ} (P : OddPerfectParams n)
    (A B_exc : Finset ℕ) (f : ℕ → ℕ) (D : ℕ)
    (hA : A ⊆ eulerPreimagesSqfreeS P)
    (hf : ∀ w ∈ A, f w ∈ eulerPreimagesSqfreeS P ∧ f w ∉ B_exc ∧
      f (f w) ∈ eulerPreimagesSqfreeS P ∧ f (f w) ∉ B_exc ∧
      w ∣ lockBCofactor P (f w) ∧ f w ∣ lockBCofactor P (f (f w)))
    (hdeg : ∀ z ∈ eulerPreimagesSqfreeS P, z ∉ B_exc →
      ((eulerPreimagesSqfreeS P).filter (fun r ↦ r ∣ lockBCofactor P z)).card ≤ D) :
    (∀ u ∈ eulerPreimagesSqfreeS P, (A.filter (fun w ↦ f w = u)).card ≤ D) ∧
    (∀ u ∈ eulerPreimagesSqfreeS P, (A.filter (fun w ↦ f (f w) = u)).card ≤ D ^ 2) := by
  classical
  set S1 := eulerPreimagesSqfreeS P
  constructor
  · intro u hu
    by_cases hem : (A.filter (fun w ↦ f w = u)) = ∅
    · rw [hem, Finset.card_empty]; exact Nat.zero_le D
    · obtain ⟨w₀, hw₀⟩ := Finset.ne_empty_iff_nonempty.mp hem
      have hu_nexc : u ∉ B_exc := (Finset.mem_filter.mp hw₀).2 ▸ (hf w₀ (Finset.mem_filter.mp hw₀).1).2.1
      have hsub : A.filter (fun w ↦ f w = u) ⊆ S1.filter (fun r ↦ r ∣ lockBCofactor P u) := by
        intro w hw
        have hwA := (Finset.mem_filter.mp hw).1
        have hwu := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨hA hwA, hwu ▸ (hf w hwA).2.2.2.2.1⟩
      exact le_trans (Finset.card_le_card hsub) (hdeg u hu hu_nexc)
  · intro u hu
    by_cases hem : (A.filter (fun w ↦ f (f w) = u)) = ∅
    · rw [hem, Finset.card_empty]; exact Nat.zero_le (D ^ 2)
    · obtain ⟨w₀, hw₀⟩ := Finset.ne_empty_iff_nonempty.mp hem
      have hu_nexc : u ∉ B_exc := (Finset.mem_filter.mp hw₀).2 ▸ (hf w₀ (Finset.mem_filter.mp hw₀).1).2.2.2.1
      set Y := (S1.filter (fun r ↦ r ∣ lockBCofactor P u)).filter (fun y ↦ y ∉ B_exc)
      have hsub : A.filter (fun w ↦ f (f w) = u) ⊆
          Y.biUnion (fun y ↦ S1.filter (fun r ↦ r ∣ lockBCofactor P y)) := by
        intro w hw
        have hwA := (Finset.mem_filter.mp hw).1
        have hffwu := (Finset.mem_filter.mp hw).2
        obtain ⟨hfwS, hfw_nexc, _, _, hw_dvd, hfw_dvd⟩ := hf w hwA
        refine Finset.mem_biUnion.mpr ⟨f w, ?_, Finset.mem_filter.mpr ⟨hA hwA, hw_dvd⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfwS, hffwu ▸ hfw_dvd⟩, hfw_nexc⟩
      have hY_le : Y.card ≤ D := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (hdeg u hu hu_nexc)
      calc (A.filter (fun w ↦ f (f w) = u)).card
          ≤ (Y.biUnion (fun y ↦ S1.filter (fun r ↦ r ∣ lockBCofactor P y))).card := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ Y, (S1.filter (fun r ↦ r ∣ lockBCofactor P y)).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ Y, D := Finset.sum_le_sum fun y hy ↦
              hdeg y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1 (Finset.mem_filter.mp hy).2
        _ = Y.card * D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ D * D := Nat.mul_le_mul_right D hY_le
        _ = D ^ 2 := (sq D).symm

private theorem high_indeg_val_small_of_bounded_val_abc_lbrtsk (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    ∃ α_vh B_vh : ℕ, 5 ≤ α_vh ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), P.m < P.p ^ P.α → α_vh ≤ P.α → B_vh ≤ n →
        (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
        (eulerPreimagesValSum P
          ((eulerPreimagesSqfreeS P).filter (fun z ↦
            4 * M₀ < ((eulerPreimagesSqfreeS P).filter (fun r ↦ r ∣ lockBCofactor P z)).card)) : ℝ) <
          (1 / 40 : ℝ) * (P.α : ℝ) := by
  classical
  obtain ⟨L_N, hLN1, hmaster⟩ := master_Q_lower_and_upper_abc_lbrtsk K hABC (N := 500) (by decide)
  obtain ⟨B_hdom, _hBpos, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC (ε := 1 / 200) (by norm_num)
  set α_vh : ℕ := max 8000 ((4 * (501 + L_N)) ^ 2 + 1)
  set B_vh : ℕ := Nat.ceil B_hdom + 1
  have hαvh5 : 5 ≤ α_vh := le_trans (by decide : 5 ≤ 8000) (le_max_left _ _)
  refine ⟨α_vh, B_vh, hαvh5, fun {n} hodd P hm_lt hα_ge hBn hv_le ↦ ?_⟩
  have hα5 : 5 ≤ P.α := le_trans hαvh5 hα_ge
  have hp5 := p_ge_five_lbrtsk P
  set S1 := eulerPreimagesSqfreeS P
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  set V := eulerPreimagesValSum P S1
  set S_vh := S1.filter (fun z ↦ 4 * M₀ < (S1.filter (fun r ↦ r ∣ lockBCofactor P z)).card)
  have hSvh_sub : S_vh ⊆ S1 := Finset.filter_subset _ _
  -- Partition `S1` into two Hensel branches `B_lo, B_hi` and bound records `|R| ≤ 2 * M₀`
  set B_lo := phi3BranchLo P.p S1
  set B_hi := phi3BranchHi P.p S1
  obtain ⟨hsame_lo, hsame_hi, _hdisj, hunion⟩ :=
    branch_same_mod_lbrtsk P.hp_prime hp5 S1
      (fun q hq ↦ (sqfreeS_mem_props_lbrtsk hodd P hq).2.2.2.2.2.1)
  have hlo_sub : B_lo ⊆ S1 := Finset.filter_subset _ _
  have hhi_sub : B_hi ⊆ S1 := Finset.filter_subset _ _
  set R_lo := phi3RecordSet P.p B_lo
  set R_hi := phi3RecordSet P.p B_hi
  set R := R_lo ∪ R_hi
  have hrec_card : ∀ B : Finset ℕ, B ⊆ S1 → (phi3RecordSet P.p B).card ≤ M₀ := fun B hB ↦ by
    have hinj : Set.InjOn v (phi3RecordSet P.p B) := by
      intro a ha b hb hab
      have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have := hb'.2 a ha'.1 hlt; dsimp only [v] at hab; omega
      · rfl
      · have := ha'.2 b hb'.1 hgt; dsimp only [v] at hab; omega
    have hmaps : Set.MapsTo v (phi3RecordSet P.p B) (Finset.Icc 1 M₀) := by
      intro q hq
      have hqS := hB (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨(sqfreeS_mem_props_lbrtsk hodd P hqS).2.2.2.2.2.2, hv_le q hqS⟩)
    calc (phi3RecordSet P.p B).card ≤ (Finset.Icc 1 M₀).card := Finset.card_le_card_of_injOn v hmaps hinj
      _ = M₀ := by rw [Nat.card_Icc]; omega
  have hR_card : R.card ≤ 2 * M₀ := by
    calc R.card ≤ R_lo.card + R_hi.card := Finset.card_union_le _ _
      _ ≤ M₀ + M₀ := Nat.add_le_add (hrec_card B_lo hlo_sub) (hrec_card B_hi hhi_sub)
      _ = 2 * M₀ := by ring
  have hnonrec_gt : ∀ r ∈ S1 \ R, 2 * P.p < r := fun r hr ↦ by
    have hrS := (Finset.mem_sdiff.mp hr).1
    have hr_notR := (Finset.mem_sdiff.mp hr).2
    have hstep : ∀ (B : Finset ℕ), B ⊆ S1 →
        (∀ q₁ ∈ B, ∀ q₂ ∈ B, q₁ % P.p = q₂ % P.p) →
        r ∈ B → r ∉ phi3RecordSet P.p B → 2 * P.p < r := fun B hB hsame hrB hr_nrec ↦ by
      have hex : ∃ r' ∈ B, r' < r ∧ v r ≤ v r' := by
        by_contra hno; push Not at hno
        exact hr_nrec (Finset.mem_filter.mpr ⟨hrB, fun q' hq' hlt ↦ hno q' hq' hlt⟩)
      obtain ⟨r', hr'B, hlt, hvr_le⟩ := hex
      have hr'S := hB hr'B
      have hvr1 : 1 ≤ v r := (sqfreeS_mem_props_lbrtsk hodd P hrS).2.2.2.2.2.2
      have h1_dvd : P.p ^ 1 ∣ r ^ 2 + r + 1 :=
        (P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr hvr1
      have h2_dvd : P.p ^ 1 ∣ r' ^ 2 + r' + 1 :=
        (P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (le_trans hvr1 hvr_le)
      have h2p := same_branch_two_pow_dvd_sub P.hp_prime hp5
        (sqfreeS_mem_props_lbrtsk hodd P hr'S).2.1 (sqfreeS_mem_props_lbrtsk hodd P hrS).2.1
        hlt.le (hsame r' hr'B r hrB) h2_dvd h1_dvd
      have hpos : 0 < r - r' := by omega
      have hle : 2 * P.p ≤ r - r' := by simpa only [min_self, pow_one] using Nat.le_of_dvd hpos h2p
      have hr'pos : 0 < r' := (sqfreeS_mem_props_lbrtsk hodd P hr'S).1.pos
      omega
    rcases Finset.mem_union.mp (hunion.symm ▸ hrS) with hlo | hhi
    · exact hstep B_lo hlo_sub hsame_lo hlo fun h ↦ hr_notR (Finset.mem_union_left _ h)
    · exact hstep B_hi hhi_sub hsame_hi hhi fun h ↦ hr_notR (Finset.mem_union_right _ h)
  -- For every `z ∈ S_vh`, `P.p ^ (3 * v z) < z ^ 2`
  have hz_ineq : ∀ z ∈ S_vh, P.p ^ (3 * v z) < z ^ 2 := fun z hz ↦ by
    have hzS := (Finset.mem_filter.mp hz).1
    have hdeg_gt := (Finset.mem_filter.mp hz).2
    set I_z := (S1.filter (fun r ↦ r ∣ lockBCofactor P z)) \ R
    have hIz_card : 2 * v z + 1 ≤ I_z.card := by
      have hle : (S1.filter (fun r ↦ r ∣ lockBCofactor P z)).card ≤ I_z.card + R.card := by
        have hsub : S1.filter (fun r ↦ r ∣ lockBCofactor P z) ⊆ I_z ∪ R := fun r hr ↦ by
          by_cases hrR : r ∈ R
          · exact Finset.mem_union_right _ hrR
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr, hrR⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hvz_le : v z ≤ M₀ := hv_le z hzS
      omega
    have hIz_sub_sdiff : I_z ⊆ S1 \ R := fun r hr ↦
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1, (Finset.mem_sdiff.mp hr).2⟩
    have htz_eq : P.p ^ v z * lockBCofactor P z = z ^ 2 + z + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
    have htz_pos : 0 < lockBCofactor P z := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at htz_eq; omega
    have hprod_le_tz : (∏ r ∈ I_z, r) ≤ lockBCofactor P z := Nat.le_of_dvd htz_pos
      (prod_primes_dvd_of_dvd_lbrtsk I_z
        (fun r hr ↦ (sqfreeS_mem_props_lbrtsk hodd P (Finset.mem_sdiff.mp (hIz_sub_sdiff hr)).1).1)
        (fun r hr ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2))
    have hpow_le_prod : (2 * P.p) ^ I_z.card ≤ ∏ r ∈ I_z, r := by
      calc (2 * P.p) ^ I_z.card = ∏ _r ∈ I_z, (2 * P.p) := (Finset.prod_const _).symm
        _ ≤ ∏ r ∈ I_z, r := Finset.prod_le_prod fun r hr ↦ (hnonrec_gt r (hIz_sub_sdiff hr)).le
    have hz3 := (sqfreeS_mem_props_lbrtsk hodd P hzS).2.2.1
    have h2lt : 2 * P.p ^ (3 * v z) < 2 * z ^ 2 := by
      have h2_le : 2 ≤ 2 ^ (2 * v z + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (2 * v z + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp_le : P.p ^ (2 * v z) ≤ P.p ^ (2 * v z + 1) :=
        Nat.pow_le_pow_right P.hp_prime.pos (by omega)
      calc 2 * P.p ^ (3 * v z) = P.p ^ v z * (2 * P.p ^ (2 * v z)) := by
            rw [show 3 * v z = v z + 2 * v z by ring, pow_add]; ring
        _ ≤ P.p ^ v z * (2 ^ (2 * v z + 1) * P.p ^ (2 * v z + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2_le hp_le)
        _ = P.p ^ v z * (2 * P.p) ^ (2 * v z + 1) := by rw [mul_pow]
        _ ≤ P.p ^ v z * (2 * P.p) ^ I_z.card :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hIz_card)
        _ ≤ P.p ^ v z * ∏ r ∈ I_z, r := Nat.mul_le_mul_left _ hpow_le_prod
        _ ≤ P.p ^ v z * lockBCofactor P z := Nat.mul_le_mul_left _ hprod_le_tz
        _ = z ^ 2 + z + 1 := htz_eq
        _ < 2 * z ^ 2 := by nlinarith only [hz3]
    omega
  set V_vh := eulerPreimagesValSum P S_vh
  set Q_vh := ∏ z ∈ S_vh, z
  have hp3V_le : P.p ^ (3 * V_vh) ≤ Q_vh ^ 2 := by
    have hVvh_eq : V_vh = ∑ z ∈ S_vh, v z := (sqfreeS_val_sum_eq_lbrtsk P S_vh hSvh_sub).2.2.1
    calc P.p ^ (3 * V_vh) = P.p ^ (∑ z ∈ S_vh, 3 * v z) := by rw [hVvh_eq, ← Finset.mul_sum]
      _ = ∏ z ∈ S_vh, P.p ^ (3 * v z) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ z ∈ S_vh, z ^ 2 := Finset.prod_le_prod fun z hz ↦ (hz_ineq z hz).le
      _ = Q_vh ^ 2 := Finset.prod_pow S_vh 2 (fun z ↦ z)
  obtain ⟨t, ht_sq, hup⟩ := (hmaster hodd P hα5 S_vh hSvh_sub).2
  have hup2 : (P.p : ℝ) ^ (1002 * V + 1509 * V_vh) ≤
      (P.p : ℝ) ^ (1006 * P.α + 1002 * V_vh + 2 * (501 + L_N) * t) := by
    have hsq := pow_le_pow_left₀ (by positivity) hup 2
    rw [mul_pow, ← pow_mul (P.p : ℝ), ← pow_mul (P.p : ℝ)] at hsq
    have hQ2_ge : (P.p : ℝ) ^ (1509 * V_vh) ≤ ((Q_vh : ℝ) ^ 503) ^ 2 := by
      have h1 : (P.p : ℝ) ^ (3 * V_vh) ≤ (Q_vh : ℝ) ^ 2 := by exact_mod_cast hp3V_le
      have h2 := pow_le_pow_left₀ (by positivity) h1 503
      rw [← pow_mul (P.p : ℝ), show 3 * V_vh * 503 = 1509 * V_vh by ring,
        ← pow_mul (Q_vh : ℝ), mul_comm 2 503, pow_mul (Q_vh : ℝ)] at h2
      exact h2
    calc (P.p : ℝ) ^ (1002 * V + 1509 * V_vh)
        = (P.p : ℝ) ^ ((500 + 1) * V * 2) * (P.p : ℝ) ^ (1509 * V_vh) := by
            rw [← pow_add]; congr 1; ring
      _ ≤ (P.p : ℝ) ^ ((500 + 1) * V * 2) * ((Q_vh : ℝ) ^ 503) ^ 2 :=
            mul_le_mul_of_nonneg_left hQ2_ge (by positivity)
      _ ≤ (P.p : ℝ) ^ (((500 + 3) * P.α + (500 + 1) * V_vh + (500 + 1 + L_N) * t) * 2) := hsq
      _ = (P.p : ℝ) ^ (1006 * P.α + 1002 * V_vh + 2 * (501 + L_N) * t) := by congr 1; ring
  have hnat : 1002 * V + 1509 * V_vh ≤ 1006 * P.α + 1002 * V_vh + 2 * (501 + L_N) * t :=
    (Nat.pow_le_pow_iff_right P.hp_prime.one_lt).mp
      ((Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow, Nat.cast_pow]; exact hup2))
  have h507 : 507 * V_vh + 1002 * V ≤ 1006 * P.α + 2 * (501 + L_N) * t := by omega
  have hBhdom_le : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hBn
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hV_dom := (hhdom n P hα5 hm_lt hBhdom_le).2
  have hα_ge_8000 : (8000 : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hα_ge
  have hsqrt_gt : (4 * (501 + L_N) : ℝ) < Real.sqrt (P.α : ℝ) := by
    have h1 : (4 * (501 + L_N)) ^ 2 + 1 ≤ P.α := le_trans (le_max_right _ _) hα_ge
    have h2 : ((4 * (501 + L_N) : ℕ) : ℝ) ^ 2 < (P.α : ℝ) := by
      have : (((4 * (501 + L_N)) ^ 2 + 1 : ℕ) : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this; linarith
    have hlt := (Real.lt_sqrt (by positivity)).mpr h2
    push_cast at hlt; exact hlt
  have ht_le : (t : ℝ) ≤ 2 * Real.sqrt (P.α : ℝ) := by
    have hsq : (t : ℝ) ^ 2 ≤ (2 * Real.sqrt (P.α : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have : (t : ℝ) ^ 2 ≤ 4 * (P.α : ℝ) := by exact_mod_cast ht_sq
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have ht_term : 2 * ((501 + L_N : ℕ) : ℝ) * (t : ℝ) < (P.α : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (P.α : ℝ) := Real.sqrt_pos.mpr (by linarith)
    calc 2 * ((501 + L_N : ℕ) : ℝ) * (t : ℝ)
        ≤ 2 * ((501 + L_N : ℕ) : ℝ) * (2 * Real.sqrt (P.α : ℝ)) := mul_le_mul_of_nonneg_left ht_le (by positivity)
      _ = (4 * (501 + L_N : ℝ)) * Real.sqrt (P.α : ℝ) := by push_cast; ring
      _ < Real.sqrt (P.α : ℝ) * Real.sqrt (P.α : ℝ) := mul_lt_mul_of_pos_right hsqrt_gt hsq_pos
      _ = (P.α : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h507_r : 507 * (V_vh : ℝ) + 1002 * (V : ℝ) ≤
      1006 * (P.α : ℝ) + 2 * ((501 + L_N : ℕ) : ℝ) * (t : ℝ) := by exact_mod_cast h507
  linarith

/-- **Block 4 — Theorem 13 (Fixed-`k = 2, 3` `JRB` Closure of ALL Bounded-Valuation & ALL
Bounded-In-Degree Lock B OPNs — Including Flat `v_q = 1` Chains & *Doubling Staircases*)**:
Under `EffectiveABCConjectureStmt K` + `JointRadicalBoundStmt`, for every `M₀ ≥ 1` and `D₀ ≥ 1`,
there exist SINGLE fixed nonzero polynomials `Poly₂ : MvPolynomial (Fin 2) ℚ` and
`Poly₃ : MvPolynomial (Fin 3) ℚ` (100% independent of `|S₁|, α, p`) and thresholds `α₀, B : ℕ`
such that every Lock B OPN (`P.m < P.p ^ P.α`, `α₀ ≤ P.α`, `B ≤ n`) avoiding `Poly₂ = 0` and
`Poly₃ = 0` satisfies SIMULTANEOUSLY:
1. `∃ q ∈ eulerPreimagesSqfreeS P, M₀ < (q ^ 2 + q + 1).factorization P.p` (kills ALL bounded-valuation
   Lock B OPNs, including ALL flat `v_q = 1` chains);
2. `∃ w ∈ eulerPreimagesSqfreeS P, D₀ < ((eulerPreimagesSqfreeS P).filter (fun r ↦ r ∣ lockBCofactor P w)).card`
   (kills ALL bounded-in-degree Lock B OPNs, including ALL *Doubling Staircases* `v_i = 2^i`). -/
theorem lockB_bounded_val_or_bounded_indeg_finite_jrb (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (hJ : JointRadicalBoundStmt)
    {M₀ D₀ : ℕ} (hM₀ : 1 ≤ M₀) (hD₀ : 1 ≤ D₀) :
    ∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (Poly₃ : MvPolynomial (Fin 3) ℚ) (α₀ B : ℕ),
      Poly₂ ≠ 0 ∧ Poly₃ ≠ 0 ∧ 5 ≤ α₀ ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n →
        (∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
          MvPolynomial.aeval
            (fun idx : Fin 2 ↦ match idx with
              | 0 => (1 : ℚ) / (q₁ : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q₂ : ℚ) ^ 3) Poly₂ ≠ 0) →
        (∀ q_a ∈ eulerPreimagesSqfreeS P, ∀ q_b ∈ eulerPreimagesSqfreeS P, ∀ q_c ∈ eulerPreimagesSqfreeS P,
          q_a ≠ q_b → q_b ≠ q_c → q_a ≠ q_c →
          MvPolynomial.aeval
            (fun idx : Fin 3 ↦ match idx with
              | 0 => (1 : ℚ) / (q_a : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q_b : ℚ) ^ 3
              | 2 => (1 : ℚ) / (q_c : ℚ) ^ 3) Poly₃ ≠ 0) →
        (∃ q ∈ eulerPreimagesSqfreeS P, M₀ < (q ^ 2 + q + 1).factorization P.p) ∧
        (∃ w ∈ eulerPreimagesSqfreeS P,
          D₀ < ((eulerPreimagesSqfreeS P).filter (fun r ↦ r ∣ lockBCofactor P w)).card) := by
  classical
  set D : ℕ := max D₀ (4 * M₀)
  have hD1 : 1 ≤ D := le_trans hD₀ (le_max_left _ _)
  have hD2_1 : 1 ≤ D ^ 2 := by nlinarith
  obtain ⟨Poly₂, α_cyc, B_cyc, hPoly₂, hαcyc5, hcyc2⟩ :=
    k2_full_scyc2_small_val_jrb_lbrtsk K hABC hJ (ε := 1 / 20) (by norm_num)
  obtain ⟨Poly₃, α_k3, B_k3, hPoly₃, _hαk35, hk3_fib⟩ :=
    k3_bounded_fiber_path2_small_val_jrb_lbrtsk K hABC hJ (D₁ := D) (D₂ := D ^ 2) hD1 hD2_1
      (ε := 1 / 20) (by norm_num)
  obtain ⟨α_out, B_out, _hαout5, hsout_small⟩ :=
    s_out_small_val_abc_lbrtsk K hABC (δ := 1 / 40) (by norm_num)
  obtain ⟨α_pre, B_pre, _hαpre5, hpre_small⟩ :=
    val_preimage_small_of_image_small_abc_lbrtsk K hABC (δ := 1 / 40) (by norm_num)
  obtain ⟨α_vh, B_vh, _hαvh5, hvh_small⟩ :=
    high_indeg_val_small_of_bounded_val_abc_lbrtsk K hABC hM₀
  obtain ⟨B_hdom, _hBpos, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC (ε := 1 / 80) (by norm_num)
  set α₀ : ℕ := max (max (max α_cyc α_k3) (max α_out α_pre)) (max α_vh 1000)
  set B : ℕ := max (max (max B_cyc B_k3) (max B_out B_pre)) (max B_vh (Nat.ceil B_hdom + 1))
  have hα₀5 : 5 ≤ α₀ := le_trans (by decide : 5 ≤ 1000) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Poly₂, Poly₃, α₀, B, hPoly₂, hPoly₃, hα₀5, fun n hodd P hm_lt hα_ge hBn hne₂ hne₃ ↦ ?_⟩
  have hα5 : 5 ≤ P.α := le_trans hα₀5 hα_ge
  have hα_1000 : 1000 ≤ P.α := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hα_ge
  have hα_cyc_le : α_cyc ≤ P.α := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hα_ge
  have hα_k3_le : α_k3 ≤ P.α := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hα_ge
  have hα_out_le : α_out ≤ P.α := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hα_ge
  have hα_pre_le : α_pre ≤ P.α := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hα_ge
  have hα_vh_le : α_vh ≤ P.α := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hα_ge
  have hB_cyc_le : B_cyc ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hBn
  have hB_k3_le : B_k3 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hBn
  have hB_out_le : B_out ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hBn
  have hB_pre_le : B_pre ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hBn
  have hB_vh_le : B_vh ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBn
  have hBhdom_le : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil B_hdom + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hBn
    have h3 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h2
    rw [Nat.cast_add, Nat.cast_one] at h3; linarith
  set S1 := eulerPreimagesSqfreeS P
  set S_out := lockBCofactorSOut P
  set S_cyc2 := lockBCofactorSCyc2 P
  have hV_large : (3 / 4 : ℝ) * (P.α : ℝ) < (eulerPreimagesValSum P S1 : ℝ) := by
    have hdom := (hhdom n P hα5 hm_lt hBhdom_le).2
    have hα_r : (1000 : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast hα_1000
    linarith
  have hV_out_lt : (eulerPreimagesValSum P S_out : ℝ) < (1 / 40 : ℝ) * (P.α : ℝ) :=
    hsout_small hodd P hm_lt hα_out_le hB_out_le
  have hV_cyc2_lt : (eulerPreimagesValSum P S_cyc2 : ℝ) < (1 / 20 : ℝ) * (P.α : ℝ) :=
    hcyc2 hodd P hm_lt hα_cyc_le hB_cyc_le hne₂
  obtain ⟨f, hf_prop, _, _, _, _, _⟩ := lockB_functional_graph_four_way_cover_pure_nat hodd P
  constructor
  · -- Part 1: `∃ q ∈ S1, M₀ < v_p(q² + q + 1)`
    by_contra hno; push Not at hno
    set S_vh := S1.filter (fun z ↦ 4 * M₀ < (S1.filter (fun r ↦ r ∣ lockBCofactor P z)).card)
    set B_exc := S_out ∪ S_vh
    have hBexc_sub : B_exc ⊆ S1 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hV_vh_lt : (eulerPreimagesValSum P S_vh : ℝ) < (1 / 40 : ℝ) * (P.α : ℝ) :=
      hvh_small hodd P hm_lt hα_vh_le hB_vh_le hno
    have hV_Bexc_lt : (eulerPreimagesValSum P B_exc : ℝ) < (1 / 20 : ℝ) * (P.α : ℝ) := by
      have hle : (eulerPreimagesValSum P B_exc : ℝ) ≤
          (eulerPreimagesValSum P S_out : ℝ) + (eulerPreimagesValSum P S_vh : ℝ) := by
        exact_mod_cast val_sum_union_le_lbrtsk P S_out S_vh
      linarith
    set N1 := lockBInNeighbors P B_exc
    set N2 := lockBInNeighbors P N1
    have hN1_sub : N1 ⊆ S1 := Finset.filter_subset _ _
    have hN2_sub : N2 ⊆ S1 := Finset.filter_subset _ _
    have hV_N1_lt : (eulerPreimagesValSum P N1 : ℝ) < (3 / 40 : ℝ) * (P.α : ℝ) := by
      have h := hpre_small hodd P hm_lt hα_pre_le hB_pre_le N1 B_exc hN1_sub hBexc_sub
        fun u hu ↦ (Finset.mem_filter.mp hu).2
      linarith
    have hV_N2_lt : (eulerPreimagesValSum P N2 : ℝ) < (1 / 10 : ℝ) * (P.α : ℝ) := by
      have h := hpre_small hodd P hm_lt hα_pre_le hB_pre_le N2 N1 hN2_sub hN1_sub
        fun u hu ↦ (Finset.mem_filter.mp hu).2
      linarith
    set A_good := (S1 \ S_out).filter (fun w ↦ f w ∉ B_exc ∧ f (f w) ∉ B_exc ∧ f (f w) ≠ w)
    have hAg_sub : A_good ⊆ S1 := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
    have hAg_props : ∀ w ∈ A_good, f w ∈ S1 ∧ f w ∉ B_exc ∧ f (f w) ∈ S1 ∧ f (f w) ∉ B_exc ∧
        w ∣ lockBCofactor P (f w) ∧ f w ∣ lockBCofactor P (f (f w)) := fun w hw ↦ by
      obtain ⟨hw_in, hfw_nb, hffw_nb, _⟩ := Finset.mem_filter.mp hw
      obtain ⟨hfwS, _, hw_dvd⟩ := hf_prop w hw_in
      have hfw_in : f w ∈ S1 \ S_out := Finset.mem_sdiff.mpr ⟨hfwS, fun h ↦ hfw_nb (Finset.mem_union_left _ h)⟩
      obtain ⟨hffwS, _, hfw_dvd⟩ := hf_prop (f w) hfw_in
      exact ⟨hfwS, hfw_nb, hffwS, hffw_nb, hw_dvd, hfw_dvd⟩
    have hdeg_Bexc : ∀ z ∈ S1, z ∉ B_exc → (S1.filter (fun r ↦ r ∣ lockBCofactor P z)).card ≤ D :=
      fun z hz hz_nb ↦ by
        have hz_nvh : z ∉ S_vh := fun h ↦ hz_nb (Finset.mem_union_right _ h)
        have hle4 : (S1.filter (fun r ↦ r ∣ lockBCofactor P z)).card ≤ 4 * M₀ := by
          by_contra hgt; push Not at hgt; exact hz_nvh (Finset.mem_filter.mpr ⟨hz, hgt⟩)
        exact le_trans hle4 (le_max_right D₀ (4 * M₀))
    obtain ⟨hd₁, hd₂⟩ := card_double_fiber_le_sq_lbrtsk P A_good B_exc f D hAg_sub hAg_props hdeg_Bexc
    have hV_Ag_lt : (eulerPreimagesValSum P A_good : ℝ) < (1 / 20 : ℝ) * (P.α : ℝ) := by
      refine hk3_fib hodd P hm_lt hα_k3_le hB_k3_le hne₃ A_good f hAg_sub ?_ hd₁ hd₂
      intro w hw
      obtain ⟨hw_in, hfw_nb, _, hffw_ne_w⟩ := Finset.mem_filter.mp hw
      obtain ⟨hfwS, hfw_ne, hw_dvd⟩ := hf_prop w hw_in
      have hfw_in : f w ∈ S1 \ S_out := Finset.mem_sdiff.mpr ⟨hfwS, fun h ↦ hfw_nb (Finset.mem_union_left _ h)⟩
      obtain ⟨hffwS, hffw_ne, hfw_dvd⟩ := hf_prop (f w) hfw_in
      exact ⟨hfwS, hffwS, hfw_ne.symm, hffw_ne.symm, hffw_ne_w.symm, hw_dvd, hfw_dvd⟩
    have hcov : S1 ⊆ S_out ∪ S_cyc2 ∪ A_good ∪ N1 ∪ N2 := by
      intro w hw
      by_cases hw_out : w ∈ S_out
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hw_out)))
      · have hw_in : w ∈ S1 \ S_out := Finset.mem_sdiff.mpr ⟨hw, hw_out⟩
        obtain ⟨hfwS, hfw_ne, hw_dvd⟩ := hf_prop w hw_in
        by_cases hfw_b : f w ∈ B_exc
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hw, ⟨f w, hfw_b, hw_dvd⟩⟩))
        · have hfw_in : f w ∈ S1 \ S_out := Finset.mem_sdiff.mpr ⟨hfwS, fun h ↦ hfw_b (Finset.mem_union_left _ h)⟩
          obtain ⟨hffwS, _, hfw_dvd⟩ := hf_prop (f w) hfw_in
          by_cases hffw_b : f (f w) ∈ B_exc
          · have hfw_N1 : f w ∈ N1 := Finset.mem_filter.mpr ⟨hfwS, ⟨f (f w), hffw_b, hfw_dvd⟩⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, ⟨f w, hfw_N1, hw_dvd⟩⟩)
          · by_cases hffw_eq : f (f w) = w
            · have hfwdvdw : f w ∣ lockBCofactor P w := by rwa [hffw_eq] at hfw_dvd
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, ⟨f w, hfwS, hfw_ne, hw_dvd, hfwdvdw⟩⟩))))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hw_in, hfw_b, hffw_b, hffw_eq⟩)))
    have hV_le_sum : eulerPreimagesValSum P S1 ≤ eulerPreimagesValSum P S_out +
        eulerPreimagesValSum P S_cyc2 + eulerPreimagesValSum P A_good +
        eulerPreimagesValSum P N1 + eulerPreimagesValSum P N2 := by
      have h1 : eulerPreimagesValSum P S1 ≤ eulerPreimagesValSum P (S_out ∪ S_cyc2 ∪ A_good ∪ N1 ∪ N2) :=
        Finset.sum_le_sum_of_subset hcov
      have h2 := val_sum_union_le_lbrtsk P (S_out ∪ S_cyc2 ∪ A_good ∪ N1) N2
      have h3 := val_sum_union_le_lbrtsk P (S_out ∪ S_cyc2 ∪ A_good) N1
      have h4 := val_sum_union_le_lbrtsk P (S_out ∪ S_cyc2) A_good
      have h5 := val_sum_union_le_lbrtsk P S_out S_cyc2
      omega
    have hV_le_r : (eulerPreimagesValSum P S1 : ℝ) ≤ (eulerPreimagesValSum P S_out : ℝ) +
        (eulerPreimagesValSum P S_cyc2 : ℝ) + (eulerPreimagesValSum P A_good : ℝ) +
        (eulerPreimagesValSum P N1 : ℝ) + (eulerPreimagesValSum P N2 : ℝ) := by exact_mod_cast hV_le_sum
    linarith
  · -- Part 2: `∃ w ∈ S1, D₀ < inDeg(w)`
    by_contra hno; push Not at hno
    set N1 := lockBInNeighbors P S_out
    have hN1_sub : N1 ⊆ S1 := Finset.filter_subset _ _
    have hV_N1_lt : (eulerPreimagesValSum P N1 : ℝ) < (1 / 20 : ℝ) * (P.α : ℝ) := by
      have h := hpre_small hodd P hm_lt hα_pre_le hB_pre_le N1 S_out hN1_sub (Finset.filter_subset _ _)
        fun u hu ↦ (Finset.mem_filter.mp hu).2
      linarith
    set N2 := lockBInNeighbors P N1
    have hN2_sub : N2 ⊆ S1 := Finset.filter_subset _ _
    have hV_N2_lt : (eulerPreimagesValSum P N2 : ℝ) < (3 / 40 : ℝ) * (P.α : ℝ) := by
      have h := hpre_small hodd P hm_lt hα_pre_le hB_pre_le N2 N1 hN2_sub hN1_sub
        fun u hu ↦ (Finset.mem_filter.mp hu).2
      linarith
    set A_good := (S1 \ S_out).filter (fun w ↦ f w ∉ S_out ∧ f (f w) ∉ S_out ∧ f (f w) ≠ w)
    have hAg_sub : A_good ⊆ S1 := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
    have hAg_props : ∀ w ∈ A_good, f w ∈ S1 ∧ f w ∉ S_out ∧ f (f w) ∈ S1 ∧ f (f w) ∉ S_out ∧
        w ∣ lockBCofactor P (f w) ∧ f w ∣ lockBCofactor P (f (f w)) := fun w hw ↦ by
      obtain ⟨hw_in, hfw_no, hffw_no, _⟩ := Finset.mem_filter.mp hw
      obtain ⟨hfwS, _, hw_dvd⟩ := hf_prop w hw_in
      obtain ⟨hffwS, _, hfw_dvd⟩ := hf_prop (f w) (Finset.mem_sdiff.mpr ⟨hfwS, hfw_no⟩)
      exact ⟨hfwS, hfw_no, hffwS, hffw_no, hw_dvd, hfw_dvd⟩
    have hdeg_all : ∀ z ∈ S1, z ∉ S_out → (S1.filter (fun r ↦ r ∣ lockBCofactor P z)).card ≤ D :=
      fun z hz _ ↦ le_trans (hno z hz) (le_max_left D₀ (4 * M₀))
    obtain ⟨hd₁, hd₂⟩ := card_double_fiber_le_sq_lbrtsk P A_good S_out f D hAg_sub hAg_props hdeg_all
    have hV_Ag_lt : (eulerPreimagesValSum P A_good : ℝ) < (1 / 20 : ℝ) * (P.α : ℝ) := by
      refine hk3_fib hodd P hm_lt hα_k3_le hB_k3_le hne₃ A_good f hAg_sub ?_ hd₁ hd₂
      intro w hw
      obtain ⟨hw_in, hfw_no, _, hffw_ne_w⟩ := Finset.mem_filter.mp hw
      obtain ⟨hfwS, hfw_ne, hw_dvd⟩ := hf_prop w hw_in
      obtain ⟨hffwS, hffw_ne, hfw_dvd⟩ := hf_prop (f w) (Finset.mem_sdiff.mpr ⟨hfwS, hfw_no⟩)
      exact ⟨hfwS, hffwS, hfw_ne.symm, hffw_ne.symm, hffw_ne_w.symm, hw_dvd, hfw_dvd⟩
    have hcov : S1 ⊆ S_out ∪ S_cyc2 ∪ A_good ∪ N1 ∪ N2 := by
      intro w hw
      by_cases hw_out : w ∈ S_out
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hw_out)))
      · have hw_in : w ∈ S1 \ S_out := Finset.mem_sdiff.mpr ⟨hw, hw_out⟩
        obtain ⟨hfwS, hfw_ne, hw_dvd⟩ := hf_prop w hw_in
        by_cases hfw_out : f w ∈ S_out
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hw, ⟨f w, hfw_out, hw_dvd⟩⟩))
        · obtain ⟨hffwS, _, hfw_dvd⟩ := hf_prop (f w) (Finset.mem_sdiff.mpr ⟨hfwS, hfw_out⟩)
          by_cases hffw_out : f (f w) ∈ S_out
          · have hfw_N1 : f w ∈ N1 := Finset.mem_filter.mpr ⟨hfwS, ⟨f (f w), hffw_out, hfw_dvd⟩⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, ⟨f w, hfw_N1, hw_dvd⟩⟩)
          · by_cases hffw_eq : f (f w) = w
            · have hfwdvdw : f w ∣ lockBCofactor P w := by rwa [hffw_eq] at hfw_dvd
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, ⟨f w, hfwS, hfw_ne, hw_dvd, hfwdvdw⟩⟩))))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hw_in, hfw_out, hffw_out, hffw_eq⟩)))
    have hV_le_sum : eulerPreimagesValSum P S1 ≤ eulerPreimagesValSum P S_out +
        eulerPreimagesValSum P S_cyc2 + eulerPreimagesValSum P A_good +
        eulerPreimagesValSum P N1 + eulerPreimagesValSum P N2 := by
      have h1 : eulerPreimagesValSum P S1 ≤ eulerPreimagesValSum P (S_out ∪ S_cyc2 ∪ A_good ∪ N1 ∪ N2) :=
        Finset.sum_le_sum_of_subset hcov
      have h2 := val_sum_union_le_lbrtsk P (S_out ∪ S_cyc2 ∪ A_good ∪ N1) N2
      have h3 := val_sum_union_le_lbrtsk P (S_out ∪ S_cyc2 ∪ A_good) N1
      have h4 := val_sum_union_le_lbrtsk P (S_out ∪ S_cyc2) A_good
      have h5 := val_sum_union_le_lbrtsk P S_out S_cyc2
      omega
    have hV_le_r : (eulerPreimagesValSum P S1 : ℝ) ≤ (eulerPreimagesValSum P S_out : ℝ) +
        (eulerPreimagesValSum P S_cyc2 : ℝ) + (eulerPreimagesValSum P A_good : ℝ) +
        (eulerPreimagesValSum P N1 : ℝ) + (eulerPreimagesValSum P N2 : ℝ) := by exact_mod_cast hV_le_sum
    linarith

/-- **Specialization of Theorem 13 to `ResLockBNot3` (`9 ≤ α, ¬ 3 ∣ (α + 1) / 2, m < p ^ α`)**. -/
theorem resLockBNot3_bounded_val_or_bounded_indeg_finite_jrb (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (hJ : JointRadicalBoundStmt)
    {M₀ D₀ : ℕ} (hM₀ : 1 ≤ M₀) (hD₀ : 1 ≤ D₀) :
    ∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (Poly₃ : MvPolynomial (Fin 3) ℚ) (α₀ B : ℕ),
      Poly₂ ≠ 0 ∧ Poly₃ ≠ 0 ∧ 5 ≤ α₀ ∧
      ∀ {a b R S n : ℕ}, Odd n → ∀ (P : OddPerfectParams n),
        ResLockBNot3 a b R S n P → α₀ ≤ P.α → B ≤ n →
        (∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
          MvPolynomial.aeval
            (fun idx : Fin 2 ↦ match idx with
              | 0 => (1 : ℚ) / (q₁ : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q₂ : ℚ) ^ 3) Poly₂ ≠ 0) →
        (∀ q_a ∈ eulerPreimagesSqfreeS P, ∀ q_b ∈ eulerPreimagesSqfreeS P, ∀ q_c ∈ eulerPreimagesSqfreeS P,
          q_a ≠ q_b → q_b ≠ q_c → q_a ≠ q_c →
          MvPolynomial.aeval
            (fun idx : Fin 3 ↦ match idx with
              | 0 => (1 : ℚ) / (q_a : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q_b : ℚ) ^ 3
              | 2 => (1 : ℚ) / (q_c : ℚ) ^ 3) Poly₃ ≠ 0) →
        (∃ q ∈ eulerPreimagesSqfreeS P, M₀ < (q ^ 2 + q + 1).factorization P.p) ∧
        (∃ w ∈ eulerPreimagesSqfreeS P,
          D₀ < ((eulerPreimagesSqfreeS P).filter (fun r ↦ r ∣ lockBCofactor P w)).card) := by
  obtain ⟨Poly₂, Poly₃, α₀, B, hPoly₂, hPoly₃, hα₀5, hmain⟩ :=
    lockB_bounded_val_or_bounded_indeg_finite_jrb K hABC hJ hM₀ hD₀
  exact ⟨Poly₂, Poly₃, α₀, B, hPoly₂, hPoly₃, hα₀5,
    fun hodd P hB hα hBn hne₂ hne₃ ↦ hmain _ hodd P hB.hm_lt hα hBn hne₂ hne₃⟩

/-- **Specialization of Theorem 13 to `ResLockBAlphaGe17` (`17 ≤ α, 3 ∣ (α + 1) / 2, m < p ^ α`)**. -/
theorem resLockBAlphaGe17_bounded_val_or_bounded_indeg_finite_jrb (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (hJ : JointRadicalBoundStmt)
    {M₀ D₀ : ℕ} (hM₀ : 1 ≤ M₀) (hD₀ : 1 ≤ D₀) :
    ∃ (Poly₂ : MvPolynomial (Fin 2) ℚ) (Poly₃ : MvPolynomial (Fin 3) ℚ) (α₀ B : ℕ),
      Poly₂ ≠ 0 ∧ Poly₃ ≠ 0 ∧ 5 ≤ α₀ ∧
      ∀ {a b R S n : ℕ}, Odd n → ∀ (P : OddPerfectParams n),
        ResLockBAlphaGe17 a b R S n P → α₀ ≤ P.α → B ≤ n →
        (∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
          MvPolynomial.aeval
            (fun idx : Fin 2 ↦ match idx with
              | 0 => (1 : ℚ) / (q₁ : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q₂ : ℚ) ^ 3) Poly₂ ≠ 0) →
        (∀ q_a ∈ eulerPreimagesSqfreeS P, ∀ q_b ∈ eulerPreimagesSqfreeS P, ∀ q_c ∈ eulerPreimagesSqfreeS P,
          q_a ≠ q_b → q_b ≠ q_c → q_a ≠ q_c →
          MvPolynomial.aeval
            (fun idx : Fin 3 ↦ match idx with
              | 0 => (1 : ℚ) / (q_a : ℚ) ^ 3
              | 1 => (1 : ℚ) / (q_b : ℚ) ^ 3
              | 2 => (1 : ℚ) / (q_c : ℚ) ^ 3) Poly₃ ≠ 0) →
        (∃ q ∈ eulerPreimagesSqfreeS P, M₀ < (q ^ 2 + q + 1).factorization P.p) ∧
        (∃ w ∈ eulerPreimagesSqfreeS P,
          D₀ < ((eulerPreimagesSqfreeS P).filter (fun r ↦ r ∣ lockBCofactor P w)).card) := by
  obtain ⟨Poly₂, Poly₃, α₀, B, hPoly₂, hPoly₃, hα₀5, hmain⟩ :=
    lockB_bounded_val_or_bounded_indeg_finite_jrb K hABC hJ hM₀ hD₀
  exact ⟨Poly₂, Poly₃, α₀, B, hPoly₂, hPoly₃, hα₀5,
    fun hodd P hB hα hBn hne₂ hne₃ ↦ hmain _ hodd P hB.hm_lt hα hBn hne₂ hne₃⟩

/-! ### Block 5 — Anti-Spoof, Record-Boundary Witnesses & Pure-`ℕ` Certificates (`100% ℕ`) -/

/-- **Block 5 — Theorem 14 (Anti-Spoof Filter, `p = 1801` & Record Witnesses, and Pure-`ℕ` Certificates)**:
100% pure-`ℕ` certificate combining:
- Descartes' spoof (`IsSpoofPerfect descartesSpoof`, `198585576189`, `¬ Nat.Prime 22021`,
  `¬ Nat.Perfect 198585576189`, and `7, 11, 13 ∣ (22021 + 1) / 2` — failing Theorem 1's coprimality
  because `22021` is composite!);
- Small-digit `p = 1801 ≡ 1 [MOD 12]` witness (`73² + 73 + 1 = 3 * 1801`);
- Record-telescoping boundary witnesses `(18, 7, 3)` (`18² + 18 + 1 = 7³`, `18 < 7²`) and
  `(22, 13, 2)` (`22² + 22 + 1 = 3 * 13²`, `22 < 2 * 13`);
- Pure-`ℕ` Block 2 & Block 3 arithmetic certificates `10 ^ 96 * 210 ^ 97 < 4375 ^ 96` and
  `28227 * 200 < 15814 * 400 - 675024`. -/
theorem descartes_and_p1801_record_telescoping_filter :
    IsSpoofPerfect descartesSpoof ∧
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    (22021, 1) ∈ descartesSpoof ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    7 ∣ (22021 + 1) / 2 ∧
    11 ∣ (22021 + 1) / 2 ∧
    13 ∣ (22021 + 1) / 2 ∧
    Nat.Prime 1801 ∧
    1801 % 12 = 1 ∧
    73 ^ 2 + 73 + 1 = 3 * 1801 ∧
    (18 ^ 2 + 18 + 1 = 7 ^ 3 ∧ 18 < 7 ^ 2) ∧
    (22 ^ 2 + 22 + 1 = 3 * 13 ^ 2 ∧ 22 < 2 * 13) ∧
    10 ^ 96 * 210 ^ 97 < 4375 ^ 96 ∧
    28227 * 200 < 15814 * 400 - 675024 := by
  have hcert1 : 10 ^ 96 * 210 ^ 97 < 4375 ^ 96 := by
    have h1 : 210 * 12 ^ 8 < 25 ^ 8 := by norm_num
    have h2 : 12 ^ 88 ≤ 25 ^ 88 := Nat.pow_le_pow_left (by decide) 88
    have h3 : 210 * 12 ^ 96 < 25 ^ 96 := by
      calc 210 * 12 ^ 96 = (210 * 12 ^ 8) * 12 ^ 88 := by
            rw [mul_assoc, ← pow_add]
        _ < 25 ^ 8 * 25 ^ 88 := Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)
        _ = 25 ^ 96 := (pow_add 25 8 88).symm
    calc 10 ^ 96 * 210 ^ 97 = (210 * 12 ^ 96) * 175 ^ 96 := by
          rw [pow_succ 210 96, show 10 ^ 96 * (210 ^ 96 * 210) = 210 * (10 * 210) ^ 96 by rw [mul_pow]; ring,
            show 10 * 210 = 12 * 175 by decide, mul_pow]; ring
      _ < 25 ^ 96 * 175 ^ 96 := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
      _ = 4375 ^ 96 := by rw [← mul_pow]; rfl
  exact ⟨descartesSpoof_isSpoofPerfect, by decide, by decide, by norm_num,
    descartesSpoof_true_radical_eq_and_not_perfect.2,
    by decide, by decide, by decide,
    by norm_num, by decide, by decide,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    hcert1, by decide⟩

end Strategy.Proofs
