module

public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Mathlib.Algebra.MvPolynomial.Basic
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LockBProductMiracleAndVoletA
public import Strategy.Proofs.LockBRecordTelescopingAndStaircaseKill
public import Strategy.Proofs.LockBTelescopingAndCofactorGraph
public import Strategy.Proofs.RadicalAndSpoof

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.JointRadicalCriticalTwoThirdsWall
import Strategy.Proofs.LockBGeneralDrisJointRadical
import Strategy.Proofs.LockBZeroPolySchwartzZippelJRB

/-!
# Zero-`Poly` Lock B Inter-Wall Synergy (`EffectiveABC` × Fixed-`k = 2, 3` `JointRadicalBoundAt`)

Pure Mathlib `v4.37.0` formalization (completely proved, standard Lean foundations only, no new
global typeclass instances [`IMP-06`], strictly anti-`IMP-12`) combining record-telescoping *abc*
cancellation with zero-`Poly` Schwartz–Zippel specialization on FIXED-dimension `JointRadicalBoundAt k`:

0. **Block 0 (`JointRadicalBoundAt`)**: transparent `abbrev` fixed-`k` slice of
   `JointRadicalBoundStmt`, so Lean's typechecker certifies exact dimension usage (`k = 2` vs `k = 3`);
1. **Block 1 (`B1`)**: private record-telescoping *abc* upper/lower engine and valuation-excess
   cancellation (`V_W` cancels cleanly against `(N + 3) V_W - (N + 1) V_W = 2 V_W ≥ 0`);
2. **Block 2 (`B2`, `lockB_good_edge_val_collapse_zero_poly_k2`)**: `EffectiveABC` +
   **`JointRadicalBoundAt 2` ONLY**, `0` `Poly`, unbounded `v_q` — good-edge valuation-excess
   collapse, zero-`E_bad` high-`v ≥ 2`-in-degree corollary, and bounded-in-degree good `v ≥ 2`
   annihilation;
3. **Block 3 (`B3`, `lockB_fixed_k3_high_indeg_annih_and_kill_zero_poly`)**: `EffectiveABC` +
   **`JointRadicalBoundAt 3` ONLY**, `0` `Poly` — unbounded-valuation high-in-degree cardinality
   annihilation `|H_D| < ε α`, bounded-valuation `V(H_D) < ε α`, and direct `→ False` kill
   (general Lock B, `ResLockBNot3`, and `ResLockBAlphaGe17`, ZERO `B ≤ n` / `P_exc < p`);
4. **Block 4 (`B4`, `lockB_good_twocycles_zero_poly_annihilation_k2`)**: `EffectiveABC` +
   **`JointRadicalBoundAt 2` ONLY**, `0` `Poly` — zero-`Poly` annihilation of all good 2-cycles;
5. **Block 5 (`B5`, `descartes_and_p1801_interwall_synergy_filter`)**: pure-`ℕ` anti-spoof filter
   (`descartesSpoof`, `p = 1801`) + global minimal `k = 2`-star witness `(13, 1069, 3, 139)`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Transparent Fixed-`k` Slice (`JointRadicalBoundAt`) & Private Helpers (`_lbzpiw`) -/

/-- Fixed-`k` slice of `JointRadicalBoundStmt`: applies the joint radical bound ONLY at dimension `k`. -/
abbrev JointRadicalBoundAt (k : ℕ) : Prop :=
  ∀ (η : ℝ), 0 < η →
    ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ (a b c : Fin k → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
        (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
          C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ)

/-- Every fixed-`k` slice `JointRadicalBoundAt k` is immediate from `JointRadicalBoundStmt`. -/
theorem jointRadicalBoundAt_of_stmt (hJ : JointRadicalBoundStmt) (k : ℕ) :
    JointRadicalBoundAt k := hJ k

private theorem p_ge_five_lbzpiw {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have := P.hp_prime.two_le; have := P.hp4; omega

private theorem sigma_sq_eq_phi3_lbzpiw {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sqfreeS_mem_props_lbzpiw {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimagesSqfreeS P) :
    q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q ∣ P.s ∧ P.m.factorization q = 1 ∧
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
    rwa [hqS.2.2, mul_one, sigma_sq_eq_phi3_lbzpiw hqp] at h
  have hv1 : 1 ≤ (q ^ 2 + q + 1).factorization P.p :=
    (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hdvd
  exact ⟨hqp, hqo, hq3, hqS.2.1, hqS.2.2, hdvd, hv1⟩

private theorem sqfreeS_val_sum_eq_lbzpiw {n : ℕ} (P : OddPerfectParams n)
    (T : Finset ℕ) (hT : T ⊆ eulerPreimagesSqfreeS P) :
    (∏ q ∈ T, q ^ P.m.factorization q) = ∏ q ∈ T, q ∧
    (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) =
      P.p ^ eulerPreimagesValSum P T * ∏ q ∈ T, lockBCofactor P q ∧
    eulerPreimagesValSum P T = ∑ q ∈ T, (q ^ 2 + q + 1).factorization P.p ∧
    eulerPreimagesValSum P T ≤ P.α := by
  have hQ : (∏ q ∈ T, q ^ P.m.factorization q) = ∏ q ∈ T, q :=
    Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp (hT hq)).2.2, pow_one]
  have hV : eulerPreimagesValSum P T = ∑ q ∈ T, (q ^ 2 + q + 1).factorization P.p := by
    unfold eulerPreimagesValSum
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqS := Finset.mem_filter.mp (hT hq)
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS.1).1
    rw [hqS.2.2, mul_one, sigma_sq_eq_phi3_lbzpiw hqp]
  have hprod : (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) =
      P.p ^ eulerPreimagesValSum P T * ∏ q ∈ T, lockBCofactor P q := by
    rw [hV, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqS := Finset.mem_filter.mp (hT hq)
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS.1).1
    rw [hqS.2.2, mul_one, sigma_sq_eq_phi3_lbzpiw hqp]
    exact (Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)).symm
  have hle : eulerPreimagesValSum P T ≤ P.α := by
    have hsub : T ⊆ eulerPreimages P := Finset.Subset.trans hT (Finset.filter_subset _ _)
    calc eulerPreimagesValSum P T
        ≤ eulerPreimagesValSum P (eulerPreimages P) := Finset.sum_le_sum_of_subset hsub
      _ = P.α := (eulerPreimages_sum_factorization_and_card_bounds P).1
  exact ⟨hQ, hprod, hV, hle⟩

private theorem sqfreeS_prod_lt_p_pow_alpha_lbzpiw {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    (∏ q ∈ eulerPreimagesSqfreeS P, q) < P.p ^ P.α := by
  have hp5 := p_ge_five_lbzpiw P
  have hQ := sqfreeS_prod_mul_p_sq_sub_one_lt_pure_nat hodd P hα5
  have hp_le : P.p ≤ P.p ^ 2 - 1 := by
    have : 25 ≤ P.p ^ 2 := by nlinarith
    zify [show 1 ≤ P.p ^ 2 by omega]; nlinarith
  refine Nat.lt_of_mul_lt_mul_left (a := P.p) ?_
  calc P.p * ∏ q ∈ eulerPreimagesSqfreeS P, q
      ≤ (P.p ^ 2 - 1) * ∏ q ∈ eulerPreimagesSqfreeS P, q := Nat.mul_le_mul_right _ hp_le
    _ < P.p ^ (P.α + 1) := hQ
    _ = P.p * P.p ^ P.α := by rw [pow_succ, mul_comm]

private theorem pow_five_gt_lbzpiw (m : ℕ) : m < 5 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by decide)
    rw [pow_succ]; omega

private theorem gt_of_phi3_gt_lbzpiw {a b : ℕ} (h : a ^ 2 + a + 1 < b ^ 2 + b + 1) : a < b := by
  by_contra hle; push Not at hle; nlinarith

private theorem inv_cube_injOn_primes_lbzpiw (S : Finset ℕ) (hpr : ∀ q ∈ S, q.Prime) :
    Set.InjOn (fun q : ℕ ↦ (1 : ℚ) / (q : ℚ) ^ 3) (S : Set ℕ) := by
  intro q₁ hq₁ q₂ hq₂ heq
  dsimp only at heq
  rw [one_div, one_div, inv_inj] at heq
  have hpow : q₁ ^ 3 = q₂ ^ 3 := by exact_mod_cast heq
  exact (Nat.prime_dvd_prime_iff_eq (hpr q₁ hq₁) (hpr q₂ hq₂)).mp
    ((hpr q₁ hq₁).dvd_of_dvd_pow (hpow ▸ dvd_pow_self q₁ (by decide : 3 ≠ 0)))

private theorem card_le_totalDegree_of_aeval_zero_lbzpiw {P : MvPolynomial (Fin 1) ℚ} (hP : P ≠ 0)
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
  have hx_eq : x = (fun _ : Fin 1 ↦ φ q) := by funext i; fin_cases i; exact hqφ.symm
  exact hx_ne0 (hx_eq ▸ hzero q hqS)

private theorem prod_primes_dvd_of_dvd_lbzpiw {M : ℕ} (T : Finset ℕ)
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

private theorem prod_primes_inj_dvd_lbzpiw {k M : ℕ} (r : Fin k → ℕ)
    (hr_inj : Function.Injective r) (hpr : ∀ i, (r i).Prime) (hdvd : ∀ i, r i ∣ M) :
    (∏ i : Fin k, r i) ∣ M := by
  classical
  have hS : ∀ (S : Finset (Fin k)), (∏ i ∈ S, r i) ∣ M := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, one_dvd]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime (r a) (∏ i ∈ s, r i) := Nat.Coprime.prod_right fun i hi ↦
        (Nat.coprime_primes (hpr a) (hpr i)).mpr fun heq ↦ ha (hr_inj heq ▸ hi)
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a) ih
  exact hS Finset.univ

private theorem finset_prod_rpow_lbzpiw {α : Type*} (s : Finset α) (f : α → ℝ) (y : ℝ)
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

private theorem const_pow_card_le_p_pow_alpha_lbzpiw {C : ℝ} (hC1 : 1 ≤ C)
    {R : ℕ} (hR1 : 1 ≤ R) :
    ∃ α₁ : ℕ, 5 ≤ α₁ ∧ ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), α₁ ≤ P.α →
      ∀ A ⊆ eulerPreimagesSqfreeS P,
        (C ^ A.card) ^ R ≤ (P.p : ℝ) ^ P.α ∧
        C ^ A.card ≤ (P.p : ℝ) ^ ((P.α : ℝ) / (R : ℝ)) := by
  set L_c : ℕ := Nat.ceil C + 1
  have hC_lt_Lc : C < (L_c : ℝ) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil _
    dsimp only [L_c]; push_cast; linarith
  set P₀ : ℕ := max 5 (L_c ^ R + 1)
  obtain ⟨α₁, hα₁5, hsublin⟩ := lockB_small_p_card_sublinear_pure_nat P₀ (le_max_left 5 _)
    (γ := 1 / ((R * L_c : ℕ) : ℝ)) (by positivity)
  refine ⟨α₁, hα₁5, fun {n} hodd P hα_ge A hA ↦ ?_⟩
  have hA_card_le_α : A.card ≤ P.α := by
    have h1 : A.card ≤ eulerPreimagesValSum P A := by
      rw [(sqfreeS_val_sum_eq_lbzpiw P A hA).2.2.1,
        show A.card = ∑ _q ∈ A, 1 by simp only [Finset.sum_const, smul_eq_mul, mul_one]]
      exact Finset.sum_le_sum fun q hq ↦ (sqfreeS_mem_props_lbzpiw hodd P (hA hq)).2.2.2.2.2.2
    exact le_trans h1 (sqfreeS_val_sum_eq_lbzpiw P A hA).2.2.2
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hpowR : (C ^ A.card) ^ R ≤ (P.p : ℝ) ^ P.α := by
    by_cases hp_le : P.p ≤ P₀
    · have hcard_lt := hsublin n hodd P hp_le hα_ge
      have hA_le_S1 : (A.card : ℝ) ≤ ((eulerPreimagesSqfreeS P).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hA)
      have hRLA_le : R * L_c * A.card ≤ P.α := by
        have hpos : (0 : ℝ) < ((R * L_c : ℕ) : ℝ) := by positivity
        have hlt : (A.card : ℝ) < (P.α : ℝ) / ((R * L_c : ℕ) : ℝ) := by
          have : 1 / ((R * L_c : ℕ) : ℝ) * (P.α : ℝ) = (P.α : ℝ) / ((R * L_c : ℕ) : ℝ) := by ring
          linarith
        have hmul : ((R * L_c * A.card : ℕ) : ℝ) < (P.α : ℝ) := by
          have h1 := (lt_div_iff₀ hpos).mp hlt
          rw [Nat.cast_mul]; linarith
        exact (Nat.cast_lt.mp hmul).le
      have hC_le_pLc : C ≤ (P.p : ℝ) ^ L_c := by
        have h5 : L_c < P.p ^ L_c :=
          lt_of_lt_of_le (pow_five_gt_lbzpiw L_c) (Nat.pow_le_pow_left (p_ge_five_lbzpiw P) L_c)
        exact le_trans hC_lt_Lc.le (by exact_mod_cast h5.le)
      calc (C ^ A.card) ^ R = C ^ (A.card * R) := (pow_mul C A.card R).symm
        _ ≤ ((P.p : ℝ) ^ L_c) ^ (A.card * R) := pow_le_pow_left₀ (by linarith) hC_le_pLc _
        _ = (P.p : ℝ) ^ (R * L_c * A.card) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (P.p : ℝ) ^ P.α := pow_le_pow_right₀ hp_ge1 hRLA_le
    · have hCR_le_p : C ^ R ≤ (P.p : ℝ) := by
        have h1 : L_c ^ R < P.p := by have := le_max_right 5 (L_c ^ R + 1); omega
        have h2 : C ^ R < (L_c : ℝ) ^ R := pow_lt_pow_left₀ hC_lt_Lc (by linarith) (by omega)
        have h3 : (L_c : ℝ) ^ R < (P.p : ℝ) := by exact_mod_cast h1
        linarith
      calc (C ^ A.card) ^ R = (C ^ R) ^ A.card := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (P.p : ℝ) ^ A.card := pow_le_pow_left₀ (by positivity) hCR_le_p _
        _ ≤ (P.p : ℝ) ^ P.α := pow_le_pow_right₀ hp_ge1 hA_card_le_α
  refine ⟨hpowR, ?_⟩
  have hrpow := Real.rpow_le_rpow (by positivity) hpowR (by positivity : (0 : ℝ) ≤ 1 / (R : ℝ))
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast (C ^ A.card) R, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hR_ne, Real.rpow_one,
    ← Real.rpow_natCast (P.p : ℝ) P.α, ← Real.rpow_mul (by positivity),
    mul_one_div] at hrpow
  exact hrpow

/-! ### Block 1 (`B1`) — Private Record-Telescoping *abc* Cancellation Engine -/

/-- `B1a`: Record-telescoping *abc* lower and upper bounds on `(∏ q ∈ U, q) ^ (N + 3)`. -/
private theorem master_Q_lower_and_upper_of_record_abc_lbzpiw (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {N : ℕ} (hN1 : 1 ≤ N) :
    ∃ L_N : ℕ, 1 ≤ L_N ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
        ∀ U ⊆ eulerPreimagesSqfreeS P,
          (∃ t : ℕ, t ^ 2 ≤ 4 * P.α ∧
            (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P U) ≤
              (P.p : ℝ) ^ ((N + 1 + L_N) * t) * ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3)) ∧
          (∃ t : ℕ, t ^ 2 ≤ 4 * P.α ∧
            (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) *
                ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3) ≤
              (P.p : ℝ) ^ ((N + 3) * P.α + (N + 1) * eulerPreimagesValSum P U +
                (N + 1 + L_N) * t)) := by
  classical
  set C_N : ℝ := 6 * K (1 / (N : ℝ)) ^ N * ((7 : ℝ) / 2) ^ (N + 1)
  set M_N : ℝ := max 1 C_N
  set L_N : ℕ := Nat.ceil M_N + 1
  have hMN_le : M_N ≤ (5 : ℝ) ^ L_N := by
    have h1 : M_N ≤ (Nat.ceil M_N : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil M_N : ℝ) < (L_N : ℝ) := by dsimp only [L_N]; push_cast; linarith
    have h3 : (L_N : ℝ) < (5 : ℝ) ^ L_N := by exact_mod_cast pow_five_gt_lbzpiw L_N
    linarith
  refine ⟨L_N, by omega, fun {n} hodd P hα5 U hU ↦ ?_⟩
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
  have hMN_le_p : M_N ≤ (P.p : ℝ) ^ L_N :=
    le_trans hMN_le (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast p_ge_five_lbzpiw P) L_N)
  have hlower : ∀ A ⊆ eulerPreimagesSqfreeS P,
      ∃ t : ℕ, t ^ 2 ≤ 4 * P.α ∧
        (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P A) ≤
          (P.p : ℝ) ^ ((N + 1 + L_N) * t) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3) := by
    intro A hA
    have hrt := record_telescoping_abc_master K hABC hN1 hodd P A hA
    dsimp only at hrt
    set t := (phi3RecordSet P.p (phi3BranchLo P.p A) ∪ phi3RecordSet P.p (phi3BranchHi P.p A)).card
    obtain ⟨_, ht_V, ht_q, htel⟩ := hrt
    change t ≤ eulerPreimagesValSum P A at ht_V
    change t ^ 2 + 2 * t ≤ 4 * eulerPreimagesValSum P A at ht_q
    have hVA_le : eulerPreimagesValSum P A ≤ P.α := (sqfreeS_val_sum_eq_lbzpiw P A hA).2.2.2
    refine ⟨t, by omega, ?_⟩
    have hfac1 : (1 : ℝ) ≤ ((2 ^ (A.card - t) *
        ∏ w ∈ A.image (fun q ↦ (q ^ 2 + q + 1).factorization P.p),
          (((A.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = w)).card - 2) / 2).factorial ^ 2 : ℕ) : ℝ) ^ (N + 3) :=
      one_le_pow₀ (by
        exact_mod_cast Nat.mul_pos (pow_pos (by decide) _)
          (Finset.prod_pos fun _ _ ↦ pow_pos (Nat.factorial_pos _) 2))
    rw [show (∏ q ∈ A, (q : ℝ)) = ((∏ q ∈ A, q : ℕ) : ℝ) by rw [Nat.cast_prod]] at htel
    have h1 : (P.p : ℝ) ^ ((N + 1) * (eulerPreimagesValSum P A - t)) ≤
        (P.p : ℝ) ^ (L_N * t) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3) := by
      have hCN_p : C_N ^ t ≤ (P.p : ℝ) ^ (L_N * t) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (le_trans (le_max_right 1 C_N) hMN_le_p) t
      calc (P.p : ℝ) ^ ((N + 1) * (eulerPreimagesValSum P A - t))
          = 1 * (P.p : ℝ) ^ ((N + 1) * (eulerPreimagesValSum P A - t)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hfac1 (by positivity)
        _ ≤ C_N ^ t * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3) := htel
        _ ≤ (P.p : ℝ) ^ (L_N * t) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3) :=
            mul_le_mul_of_nonneg_right hCN_p (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (P.p : ℝ) ^ ((N + 1) * t))
    have hL_eq : (P.p : ℝ) ^ ((N + 1) * t) * (P.p : ℝ) ^ ((N + 1) * (eulerPreimagesValSum P A - t)) =
        (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P A) := by
      rw [← pow_add, ← mul_add, add_comm t, Nat.sub_add_cancel ht_V]
    have hR_eq : (P.p : ℝ) ^ ((N + 1) * t) * ((P.p : ℝ) ^ (L_N * t) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3)) =
        (P.p : ℝ) ^ ((N + 1 + L_N) * t) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (N + 3) := by
      rw [← mul_assoc, ← pow_add, ← add_mul]
    rwa [hL_eq, hR_eq] at hmul
  refine ⟨hlower U hU, ?_⟩
  obtain ⟨t, ht_sq, hlow_comp⟩ := hlower (eulerPreimagesSqfreeS P \ U) Finset.sdiff_subset
  refine ⟨t, ht_sq, ?_⟩
  have hV_split : eulerPreimagesValSum P (eulerPreimagesSqfreeS P \ U) + eulerPreimagesValSum P U =
      eulerPreimagesValSum P (eulerPreimagesSqfreeS P) := by
    unfold eulerPreimagesValSum; exact Finset.sum_sdiff hU
  have hQ_split : (∏ q ∈ eulerPreimagesSqfreeS P \ U, q) * (∏ q ∈ U, q) =
      ∏ q ∈ eulerPreimagesSqfreeS P, q := Finset.prod_sdiff hU
  have hQ_le : ((∏ q ∈ eulerPreimagesSqfreeS P, q : ℕ) : ℝ) ≤ (P.p : ℝ) ^ P.α := by
    exact_mod_cast (sqfreeS_prod_lt_p_pow_alpha_lbzpiw hodd P hα5).le
  calc (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) *
          ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3)
      = (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P U) *
          ((P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P (eulerPreimagesSqfreeS P \ U)) *
            ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3)) := by
          rw [← hV_split, mul_add, pow_add]; ring
    _ ≤ (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P U) *
          (((P.p : ℝ) ^ ((N + 1 + L_N) * t) *
              ((∏ q ∈ eulerPreimagesSqfreeS P \ U, q : ℕ) : ℝ) ^ (N + 3)) *
            ((∏ q ∈ U, q : ℕ) : ℝ) ^ (N + 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlow_comp (by positivity)) (by positivity)
    _ = (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P U + (N + 1 + L_N) * t) *
          ((∏ q ∈ eulerPreimagesSqfreeS P, q : ℕ) : ℝ) ^ (N + 3) := by
          rw [pow_add, ← hQ_split, Nat.cast_mul, mul_pow]; ring
    _ ≤ (P.p : ℝ) ^ ((N + 1) * eulerPreimagesValSum P U + (N + 1 + L_N) * t) *
          ((P.p : ℝ) ^ P.α) ^ (N + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQ_le _) (by positivity)
    _ = (P.p : ℝ) ^ ((N + 3) * P.α + (N + 1) * eulerPreimagesValSum P U + (N + 1 + L_N) * t) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring

/-- `B1b` (**Core Cancellation Engine**): peels off `Q_W ^ (1 / S) ≤ p ^ (α / S)` and
`C ^ |W| ≤ p ^ (α / R)` FIRST, THEN raises to `N + 3` and substitutes `B1a`, canceling
`(N + 3) V_W - (N + 1) V_W = 2 V_W ≥ 0` with zero `ℕ`-subtraction hazard. -/
private theorem abc_master_cancel_val_excess_lbzpiw (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {ε : ℝ} (hε : 0 < ε)
    {S : ℕ} (hS_gt : 8 / ε < (S : ℝ)) {C : ℝ} (hC1 : 1 ≤ C) :
    ∃ α₀ B : ℕ, 5 ≤ α₀ ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n →
        ∀ W ⊆ eulerPreimagesSqfreeS P, ∀ X : ℕ,
          (P.p : ℝ) ^ (eulerPreimagesValSum P W + X) ≤
            C ^ W.card * ((∏ w ∈ W, w : ℕ) : ℝ) ^ (1 + 1 / (S : ℝ)) →
          (X : ℝ) < ε * (P.α : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := lt_trans (by positivity) hS_gt
  set N : ℕ := Nat.ceil (32 / ε) + 4
  set R : ℕ := Nat.ceil (8 / ε) + 1
  have hN1 : 1 ≤ N := by omega
  have hR1 : 1 ≤ R := by omega
  obtain ⟨L_N, _, hmaster⟩ := master_Q_lower_and_upper_of_record_abc_lbzpiw K hABC hN1
  obtain ⟨α₁, hα₁5, hconst⟩ := const_pow_card_le_p_pow_alpha_lbzpiw hC1 hR1
  obtain ⟨B_hdom, _, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC (ε := ε / 8) (by positivity)
  set α_lin : ℕ := Nat.ceil (56 / ε) + 1
  set α_sqrt : ℕ := Nat.ceil (256 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 / ε ^ 2) + 1
  set α₀ : ℕ := max α₁ (max α_lin α_sqrt)
  set B : ℕ := Nat.ceil B_hdom + 1
  have hα₀5 : 5 ≤ α₀ := le_trans hα₁5 (le_max_left _ _)
  refine ⟨α₀, B, hα₀5, fun {n} hodd P hm_lt hα_ge hBn W hW X hX_bound ↦ ?_⟩
  have hα5 : 5 ≤ P.α := le_trans hα₀5 hα_ge
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_gt1 : (1 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_lt
  set S1 := eulerPreimagesSqfreeS P
  set V := eulerPreimagesValSum P S1
  set V_W := eulerPreimagesValSum P W
  set Q_W := ∏ w ∈ W, w
  have hQW_pos : (0 : ℝ) < (Q_W : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun q hq ↦ (sqfreeS_mem_props_lbzpiw hodd P (hW hq)).1.pos)
  have hQW_le_pα : (Q_W : ℝ) ≤ (P.p : ℝ) ^ P.α := by
    have hsub : Q_W ≤ ∏ q ∈ S1, q :=
      Nat.le_of_dvd (Finset.prod_pos fun q hq ↦ (sqfreeS_mem_props_lbzpiw hodd P hq).1.pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ hW)
    exact_mod_cast le_trans hsub (sqfreeS_prod_lt_p_pow_alpha_lbzpiw hodd P hα5).le
  -- Step 1: Peel off `C ^ W.card ≤ p ^ (α / R)` and `Q_W ^ (1 / S) ≤ p ^ (α / S)` FIRST.
  have hC_rpow : C ^ W.card ≤ (P.p : ℝ) ^ ((P.α : ℝ) / (R : ℝ)) :=
    (hconst hodd P (le_trans (le_max_left _ _) hα_ge) W hW).2
  have hQW_rpow : (Q_W : ℝ) ^ (1 / (S : ℝ)) ≤ (P.p : ℝ) ^ ((P.α : ℝ) / (S : ℝ)) := by
    calc (Q_W : ℝ) ^ (1 / (S : ℝ))
        ≤ ((P.p : ℝ) ^ P.α) ^ (1 / (S : ℝ)) := Real.rpow_le_rpow hQW_pos.le hQW_le_pα (by positivity)
      _ = (P.p : ℝ) ^ ((P.α : ℝ) / (S : ℝ)) := by
          rw [← Real.rpow_natCast (P.p : ℝ) P.α, ← Real.rpow_mul hp_pos.le, mul_one_div]
  have hpeeled : (P.p : ℝ) ^ (V_W + X) ≤
      (P.p : ℝ) ^ ((P.α : ℝ) / (R : ℝ) + (P.α : ℝ) / (S : ℝ)) * (Q_W : ℝ) := by
    have hsplit : (Q_W : ℝ) ^ (1 + 1 / (S : ℝ)) = (Q_W : ℝ) * (Q_W : ℝ) ^ (1 / (S : ℝ)) := by
      rw [Real.rpow_add hQW_pos, Real.rpow_one]
    calc (P.p : ℝ) ^ (V_W + X)
        ≤ C ^ W.card * ((Q_W : ℝ) * (Q_W : ℝ) ^ (1 / (S : ℝ))) := by rwa [← hsplit]
      _ = (C ^ W.card * (Q_W : ℝ) ^ (1 / (S : ℝ))) * (Q_W : ℝ) := by ring
      _ ≤ ((P.p : ℝ) ^ ((P.α : ℝ) / (R : ℝ)) * (P.p : ℝ) ^ ((P.α : ℝ) / (S : ℝ))) * (Q_W : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC_rpow hQW_rpow (by positivity) (by positivity)) hQW_pos.le
      _ = (P.p : ℝ) ^ ((P.α : ℝ) / (R : ℝ) + (P.α : ℝ) / (S : ℝ)) * (Q_W : ℝ) := by
          rw [← Real.rpow_add hp_pos]
  -- Step 2 & 3: Raise to `N + 3`, multiply by `p ^ ((N + 1) * V)`, and substitute `B1a`.
  obtain ⟨t, ht_sq, hup⟩ := (hmaster hodd P hα5 W hW).2
  have hpowN3 := pow_le_pow_left₀ (by positivity) hpeeled (N + 3)
  rw [← pow_mul, mul_pow, ← Real.rpow_natCast ((P.p : ℝ) ^ _) (N + 3),
    ← Real.rpow_mul hp_pos.le] at hpowN3
  have hcomb : (P.p : ℝ) ^ (((N + 3) * (V_W + X) + (N + 1) * V : ℕ) : ℝ) ≤
      (P.p : ℝ) ^ ((((P.α : ℝ) / (R : ℝ) + (P.α : ℝ) / (S : ℝ)) * ((N + 3 : ℕ) : ℝ)) +
        (((N + 3) * P.α + (N + 1) * V_W + (N + 1 + L_N) * t : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_add hp_pos, Real.rpow_natCast]
    calc (P.p : ℝ) ^ ((N + 3) * (V_W + X) + (N + 1) * V)
        = (P.p : ℝ) ^ ((V_W + X) * (N + 3)) * (P.p : ℝ) ^ ((N + 1) * V) := by
            rw [pow_add, mul_comm (N + 3)]
      _ ≤ ((P.p : ℝ) ^ (((P.α : ℝ) / (R : ℝ) + (P.α : ℝ) / (S : ℝ)) * ((N + 3 : ℕ) : ℝ)) *
            (Q_W : ℝ) ^ (N + 3)) * (P.p : ℝ) ^ ((N + 1) * V) :=
            mul_le_mul_of_nonneg_right hpowN3 (by positivity)
      _ = (P.p : ℝ) ^ (((P.α : ℝ) / (R : ℝ) + (P.α : ℝ) / (S : ℝ)) * ((N + 3 : ℕ) : ℝ)) *
            ((P.p : ℝ) ^ ((N + 1) * V) * (Q_W : ℝ) ^ (N + 3)) := by ring
      _ ≤ (P.p : ℝ) ^ (((P.α : ℝ) / (R : ℝ) + (P.α : ℝ) / (S : ℝ)) * ((N + 3 : ℕ) : ℝ)) *
            (P.p : ℝ) ^ ((N + 3) * P.α + (N + 1) * V_W + (N + 1 + L_N) * t) :=
            mul_le_mul_of_nonneg_left hup (by positivity)
  have hexp := (Real.rpow_le_rpow_left_iff hp_gt1).mp hcomb
  push_cast at hexp
  -- Step 4: Cancel `2 * V_W ≥ 0` and sum the 6 error terms `< (3/4) * ε * (N + 3) * α`.
  have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (show 0 < P.α by omega)
  have hN3_pos : (0 : ℝ) < ((N + 3 : ℕ) : ℝ) := by positivity
  have hBhdom_le : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hBn
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hV_dom := (hhdom n P hα5 hm_lt hBhdom_le).2
  have hterm1 : (P.α : ℝ) / (R : ℝ) < (ε / 8) * (P.α : ℝ) := by
    have hR_gt : 8 / ε < (R : ℝ) := by
      have : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      dsimp only [R]; push_cast; linarith
    have h1 : 1 / (R : ℝ) < ε / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [(div_lt_iff₀ hε).mp hR_gt]
    calc (P.α : ℝ) / (R : ℝ) = (1 / (R : ℝ)) * (P.α : ℝ) := by ring
      _ < (ε / 8) * (P.α : ℝ) := mul_lt_mul_of_pos_right h1 hα_pos
  have hterm2 : (P.α : ℝ) / (S : ℝ) < (ε / 8) * (P.α : ℝ) := by
    have h1 : 1 / (S : ℝ) < ε / 8 := by
      rw [div_lt_div_iff₀ hS_pos (by norm_num)]
      linarith [(div_lt_iff₀ hε).mp hS_gt]
    calc (P.α : ℝ) / (S : ℝ) = (1 / (S : ℝ)) * (P.α : ℝ) := by ring
      _ < (ε / 8) * (P.α : ℝ) := mul_lt_mul_of_pos_right h1 hα_pos
  have hterm3 : 2 * (P.α : ℝ) < (ε / 8) * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) := by
    have hN_gt : 32 / ε < ((N + 3 : ℕ) : ℝ) := by
      have : 32 / ε ≤ (Nat.ceil (32 / ε) : ℝ) := Nat.le_ceil _
      dsimp only [N]; push_cast; linarith
    have h2 : 2 < (ε / 8) * ((N + 3 : ℕ) : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN_gt]
    exact mul_lt_mul_of_pos_right h2 hα_pos
  have hterm5 : (7 : ℝ) < (ε / 8) * (P.α : ℝ) := by
    have hα_gt : 56 / ε < (P.α : ℝ) := by
      have h1 : 56 / ε ≤ (Nat.ceil (56 / ε) : ℝ) := Nat.le_ceil _
      have h2 : α_lin ≤ P.α := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hα_ge
      have h3 : (α_lin : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2
      dsimp only [α_lin] at h3; push_cast at h3; linarith
    linarith [(div_lt_iff₀ hε).mp hα_gt]
  have hterm6 : ((N + 1 + L_N : ℕ) : ℝ) * (t : ℝ) < (ε / 8) * (P.α : ℝ) := by
    have hα_gt : 256 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 / ε ^ 2 < (P.α : ℝ) := by
      have h1 : 256 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 / ε ^ 2 ≤ (Nat.ceil _ : ℝ) := Nat.le_ceil _
      have h2 : α_sqrt ≤ P.α := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hα_ge
      have h3 : (α_sqrt : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2
      dsimp only [α_sqrt] at h3; rw [Nat.cast_add, Nat.cast_one] at h3; linarith
    have hsq_lt : (((N + 1 + L_N : ℕ) : ℝ) * (t : ℝ)) ^ 2 < ((ε / 8) * (P.α : ℝ)) ^ 2 := by
      have ht_r : (t : ℝ) ^ 2 ≤ 4 * (P.α : ℝ) := by exact_mod_cast ht_sq
      have hmul : 256 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 < (P.α : ℝ) * ε ^ 2 :=
        (div_lt_iff₀ (by positivity)).mp hα_gt
      have h4 : 4 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 < (ε / 8) ^ 2 * (P.α : ℝ) := by linarith
      calc (((N + 1 + L_N : ℕ) : ℝ) * (t : ℝ)) ^ 2
          = ((N + 1 + L_N : ℕ) : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
        _ ≤ ((N + 1 + L_N : ℕ) : ℝ) ^ 2 * (4 * (P.α : ℝ)) :=
            mul_le_mul_of_nonneg_left ht_r (by positivity)
        _ = (4 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2) * (P.α : ℝ) := by ring
        _ < ((ε / 8) ^ 2 * (P.α : ℝ)) * (P.α : ℝ) := mul_lt_mul_of_pos_right h4 hα_pos
        _ = ((ε / 8) * (P.α : ℝ)) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hVW_nn : (0 : ℝ) ≤ (V_W : ℝ) := Nat.cast_nonneg _
  have hN1_le_N3 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 3 : ℕ) : ℝ) := by exact_mod_cast (show N + 1 ≤ N + 3 by omega)
  have h1_le_N3 : (1 : ℝ) ≤ ((N + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 3 by omega)
  have hX_mul : ((N + 3 : ℕ) : ℝ) * (X : ℝ) < ((N + 3 : ℕ) : ℝ) * (ε * (P.α : ℝ)) := by
    have hV_diff : ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) - ((N + 1 : ℕ) : ℝ) * (V : ℝ) ≤
        2 * (P.α : ℝ) + ((N + 1 : ℕ) : ℝ) * ((ε / 8) * (P.α : ℝ) + 7) := by
      have h1 : (P.α : ℝ) - (V : ℝ) ≤ (ε / 8) * (P.α : ℝ) + 7 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))
      push_cast at h2 ⊢; linarith
    have hterm45 : ((N + 1 : ℕ) : ℝ) * ((ε / 8) * (P.α : ℝ) + 7) <
        2 * (ε / 8) * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) := by
      have h45 : (ε / 8) * (P.α : ℝ) + 7 < 2 * (ε / 8) * (P.α : ℝ) := by linarith
      calc ((N + 1 : ℕ) : ℝ) * ((ε / 8) * (P.α : ℝ) + 7)
          < ((N + 1 : ℕ) : ℝ) * (2 * (ε / 8) * (P.α : ℝ)) :=
            mul_lt_mul_of_pos_left h45 (by positivity)
        _ ≤ ((N + 3 : ℕ) : ℝ) * (2 * (ε / 8) * (P.α : ℝ)) :=
            mul_le_mul_of_nonneg_right hN1_le_N3 (by positivity)
        _ = 2 * (ε / 8) * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) := by ring
    have hterm12 : ((P.α : ℝ) / (R : ℝ) + (P.α : ℝ) / (S : ℝ)) * ((N + 3 : ℕ) : ℝ) <
        2 * (ε / 8) * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) := by
      have h12 : (P.α : ℝ) / (R : ℝ) + (P.α : ℝ) / (S : ℝ) < 2 * (ε / 8) * (P.α : ℝ) := by linarith
      have hm := mul_lt_mul_of_pos_right h12 hN3_pos
      linarith
    have hterm6' : ((N + 1 + L_N : ℕ) : ℝ) * (t : ℝ) < (ε / 8) * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) := by
      calc ((N + 1 + L_N : ℕ) : ℝ) * (t : ℝ)
          < (ε / 8) * (P.α : ℝ) := hterm6
        _ = (ε / 8) * 1 * (P.α : ℝ) := by ring
        _ ≤ (ε / 8) * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) := by
            nlinarith [mul_pos hε hα_pos]
    push_cast at hexp hV_diff hterm3 hterm45 hterm12 hterm6' ⊢
    nlinarith
  exact lt_of_mul_lt_mul_left hX_mul hN3_pos.le

/-- Helper: an edgeless cofactor graph on `eulerPreimagesSqfreeS P` is impossible for large `α, n`
under `EffectiveABC` (discharges the `D₀ = 0` boundary case of `B2(e)` cleanly). -/
private theorem lockB_no_edges_impossible_abc_lbzpiw (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) :
    ∃ α_ne B_ne : ℕ, 5 ≤ α_ne ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → α_ne ≤ P.α → B_ne ≤ n →
        (∀ w ∈ eulerPreimagesSqfreeS P, (lockBInNeighbors P {w}).card = 0) → False := by
  obtain ⟨L_10, _, hmaster⟩ := master_Q_lower_and_upper_of_record_abc_lbzpiw K hABC (N := 10) (by decide)
  obtain ⟨B_hdom, _, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC (ε := (1 : ℝ) / 10) (by norm_num)
  set α_ne : ℕ := max 100 (4 * (3 * (11 + L_10)) ^ 2 + 1)
  set B_ne : ℕ := Nat.ceil B_hdom + 1
  refine ⟨α_ne, B_ne, by omega, fun {n} hodd P hm_lt hα_ge hBn hno_edges ↦ ?_⟩
  have hα5 : 5 ≤ P.α := by omega
  have hp5 := p_ge_five_lbzpiw P
  set S1 := eulerPreimagesSqfreeS P
  set V := eulerPreimagesValSum P S1
  set Q := ∏ q ∈ S1, q
  set T_all := ∏ w ∈ S1, lockBCofactor P w
  set U_out := (P.s * P.u ^ 2) / T_all
  obtain ⟨hT_dvd, hU_ub, _⟩ := lockB_cofactor_Uout_master_pure_nat P hm_lt
  have hTU_eq : T_all * U_out = P.s * P.u ^ 2 := Nat.mul_div_cancel' hT_dvd
  have hU_pos : 0 < U_out := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hTU_eq; have := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2); omega
  have hQ_le_U : Q ≤ U_out := Nat.le_of_dvd hU_pos
    (prod_primes_dvd_of_dvd_lbzpiw S1 (fun q hq ↦ (sqfreeS_mem_props_lbzpiw hodd P hq).1)
      fun q hq ↦ by
        have hqp := (sqfreeS_mem_props_lbzpiw hodd P hq).1
        have hq_TU : q ∣ T_all * U_out :=
          hTU_eq.symm ▸ dvd_mul_of_dvd_left (sqfreeS_mem_props_lbzpiw hodd P hq).2.2.2.1 _
        refine (hqp.dvd_mul.mp hq_TU).resolve_left fun hq_T ↦ ?_
        have hmem_ex : ∃ w ∈ S1, q ∣ lockBCofactor P w := by
          have hS : ∀ (F : Finset ℕ), q ∣ ∏ w ∈ F, lockBCofactor P w → ∃ w ∈ F, q ∣ lockBCofactor P w := by
            intro F
            induction F using Finset.induction_on with
            | empty => intro h; exact absurd h hqp.not_dvd_one
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              intro hd
              rcases hqp.dvd_mul.mp hd with h1 | h2
              · exact ⟨a, Finset.mem_insert_self a s, h1⟩
              · obtain ⟨w, hw, hqw⟩ := ih h2; exact ⟨w, Finset.mem_insert_of_mem hw, hqw⟩
          exact hS S1 hq_T
        obtain ⟨w, hw, hqw⟩ := hmem_ex
        have hq_in : q ∈ lockBInNeighbors P {w} :=
          Finset.mem_filter.mpr ⟨hq, ⟨w, Finset.mem_singleton_self w, hqw⟩⟩
        have h0 := hno_edges w hw
        exact absurd (Finset.card_eq_zero.mp h0 ▸ hq_in) (Finset.notMem_empty q))
  have hQ3_lt : Q ^ 3 < P.p ^ (P.α + V + 1) := by
    have h4 : 4 * P.p ≤ 5 * (P.p - 1) := by omega
    refine Nat.lt_of_mul_lt_mul_right (a := 4 * P.p) ?_
    calc Q ^ 3 * (4 * P.p) = (4 * P.p) * (Q * Q ^ 2) := by ring
      _ ≤ (5 * (P.p - 1)) * (U_out * Q ^ 2) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ hQ_le_U)
      _ = 5 * ((P.p - 1) * U_out * Q ^ 2) := by ring
      _ < 5 * (2 * P.p ^ (P.α + V + 1)) := Nat.mul_lt_mul_of_pos_left hU_ub (by decide)
      _ = 10 * P.p ^ (P.α + V + 1) := by ring
      _ ≤ (4 * P.p) * P.p ^ (P.α + V + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = P.p ^ (P.α + V + 1) * (4 * P.p) := by ring
  obtain ⟨t, ht_sq, hlow⟩ := (hmaster hodd P hα5 S1 (Finset.Subset.refl _)).1
  have hpow3 : (P.p : ℝ) ^ ((10 + 1) * V * 3) ≤
      (P.p : ℝ) ^ ((10 + 1 + L_10) * t * 3) * ((Q : ℝ) ^ 3) ^ (10 + 3) := by
    calc (P.p : ℝ) ^ ((10 + 1) * V * 3) = ((P.p : ℝ) ^ ((10 + 1) * V)) ^ 3 := pow_mul _ _ 3
      _ ≤ ((P.p : ℝ) ^ ((10 + 1 + L_10) * t) * (Q : ℝ) ^ (10 + 3)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hlow 3
      _ = (P.p : ℝ) ^ ((10 + 1 + L_10) * t * 3) * ((Q : ℝ) ^ 3) ^ (10 + 3) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have hQ3_r : ((Q : ℝ) ^ 3) ^ 13 ≤ (P.p : ℝ) ^ (13 * (P.α + V + 1)) := by
    have h1 : (Q : ℝ) ^ 3 ≤ (P.p : ℝ) ^ (P.α + V + 1) := by exact_mod_cast hQ3_lt.le
    calc ((Q : ℝ) ^ 3) ^ 13 ≤ ((P.p : ℝ) ^ (P.α + V + 1)) ^ 13 := pow_le_pow_left₀ (by positivity) h1 13
      _ = (P.p : ℝ) ^ (13 * (P.α + V + 1)) := by rw [← pow_mul, mul_comm]
  have hp_ineq : (P.p : ℝ) ^ (33 * V) ≤ (P.p : ℝ) ^ (3 * (11 + L_10) * t + 13 * (P.α + V + 1)) := by
    calc (P.p : ℝ) ^ (33 * V) = (P.p : ℝ) ^ ((10 + 1) * V * 3) := by congr 1; ring
      _ ≤ (P.p : ℝ) ^ ((10 + 1 + L_10) * t * 3) * ((Q : ℝ) ^ 3) ^ (10 + 3) := hpow3
      _ ≤ (P.p : ℝ) ^ ((10 + 1 + L_10) * t * 3) * (P.p : ℝ) ^ (13 * (P.α + V + 1)) :=
          mul_le_mul_of_nonneg_left hQ3_r (by positivity)
      _ = (P.p : ℝ) ^ (3 * (11 + L_10) * t + 13 * (P.α + V + 1)) := by rw [← pow_add]; congr 1; ring
  have hnat_exp : 33 * V ≤ 3 * (11 + L_10) * t + 13 * (P.α + V + 1) :=
    (Nat.pow_le_pow_iff_right P.hp_prime.one_lt).mp
      ((Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow, Nat.cast_pow]; exact hp_ineq))
  have hBhdom_le : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hBn
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hV_dom := (hhdom n P hα5 hm_lt hBhdom_le).2
  have ht_lt_α : 3 * (11 + L_10) * t < P.α := by
    have hsq : (3 * (11 + L_10) * t) ^ 2 < P.α ^ 2 := by
      have hα_big : 4 * (3 * (11 + L_10)) ^ 2 < P.α := by
        have := le_trans (le_max_right 100 _) hα_ge; omega
      calc (3 * (11 + L_10) * t) ^ 2 = (3 * (11 + L_10)) ^ 2 * t ^ 2 := by ring
        _ ≤ (3 * (11 + L_10)) ^ 2 * (4 * P.α) := Nat.mul_le_mul_left _ ht_sq
        _ = (4 * (3 * (11 + L_10)) ^ 2) * P.α := by ring
        _ < P.α * P.α := Nat.mul_lt_mul_of_pos_right hα_big (by omega)
        _ = P.α ^ 2 := (sq P.α).symm
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  have hV_r : (18 : ℝ) * (P.α : ℝ) - 140 ≤ 20 * (V : ℝ) := by linarith
  have hnat_r : 20 * (V : ℝ) ≤ 13 * (P.α : ℝ) + 13 + (3 * (11 + L_10) * t : ℕ) := by
    exact_mod_cast (show 20 * V ≤ 13 * P.α + 13 + 3 * (11 + L_10) * t by omega)
  have ht_r : ((3 * (11 + L_10) * t : ℕ) : ℝ) < (P.α : ℝ) := Nat.cast_lt.mpr ht_lt_α
  have hα100 : (100 : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast le_trans (le_max_left 100 _) hα_ge
  linarith

/-! ### Shared Fixed-`(k + 1)` Star `JRB` Helper (`JointRadicalBoundAt (k + 1)` ONLY) -/

private theorem kstar_at_succ_jrb_lbzpiw {k : ℕ} (hJ : JointRadicalBoundAt (k + 1))
    {η : ℝ} (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin (k + 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n) {w : ℕ},
        w ∈ eulerPreimagesSqfreeS P →
        ∀ (r : Fin k → ℕ), Function.Injective r →
          (∀ i, r i ∈ eulerPreimagesSqfreeS P ∧ r i ∣ lockBCofactor P w) →
          MvPolynomial.aeval
            (Fin.cons (((w ^ 3 : ℕ) : ℚ)⁻¹) (fun i : Fin k ↦ (1 : ℚ) / (r i : ℚ) ^ 3)) Poly ≠ 0 →
          let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
          (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) <
            C * (w : ℝ) ^ (1 + 9 * η) := by
  obtain ⟨Poly, C, hPoly, hC, hbound⟩ := hJ η hη
  refine ⟨Poly, C, hPoly, hC, fun {n} hodd P {w} hw r hr_inj hr hne_poly ↦ ?_⟩
  intro v
  obtain ⟨hwp, _, hw3, _, _, _, hvw1⟩ := sqfreeS_mem_props_lbzpiw hodd P hw
  have hrp : ∀ i, (r i).Prime := fun i ↦ (sqfreeS_mem_props_lbzpiw hodd P (hr i).1).1
  have hr3 : ∀ i, 3 ≤ r i := fun i ↦ (sqfreeS_mem_props_lbzpiw hodd P (hr i).1).2.2.1
  let a : Fin (k + 1) → ℕ := fun _ ↦ 1
  let b : Fin (k + 1) → ℕ :=
    Fin.cons ((w - 1) * (w ^ 2 + w + 1)) (fun i ↦ (r i - 1) * ((r i) ^ 2 + r i + 1))
  let c : Fin (k + 1) → ℕ := Fin.cons (w ^ 3) (fun i ↦ (r i) ^ 3)
  have habc : ∀ j, a j + b j = c j := fun j ↦
    Fin.cases (by simpa only [a, b, c, Fin.cons_zero, sigma_sq_eq_phi3_lbzpiw hwp] using
        one_add_pred_mul_sigma_one_prime_pow hwp 2)
      (fun i ↦ by simpa only [a, b, c, Fin.cons_succ, sigma_sq_eq_phi3_lbzpiw (hrp i)] using
        one_add_pred_mul_sigma_one_prime_pow (hrp i) 2) j
  have hpt : (fun j : Fin (k + 1) ↦ (a j : ℚ) / (c j : ℚ)) =
      Fin.cons (((w ^ 3 : ℕ) : ℚ)⁻¹) (fun i : Fin k ↦ (1 : ℚ) / (r i : ℚ) ^ 3) := by
    funext j; refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, c, Fin.cons_zero, Nat.cast_one, one_div]
    · simp only [a, c, Fin.cons_succ, Nat.cast_one, Nat.cast_pow]
  have hb_pos : ∀ j, 0 < b j := fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · dsimp only [b]; rw [Fin.cons_zero]; exact Nat.mul_pos (by omega) (by positivity)
    · dsimp only [b]; rw [Fin.cons_succ]; have := hr3 i; exact Nat.mul_pos (by omega) (by positivity)
  have hJ_ineq := hbound a b c (fun _ ↦ Nat.zero_lt_one) hb_pos habc
    (fun _ ↦ Nat.coprime_one_left _) (hpt ▸ hne_poly)
  set R_joint := radical (∏ j : Fin (k + 1), a j * b j * c j)
  have hcomp := lockB_kstar_radical_compression_pure_nat hodd P hw r hr_inj hr
  set X : ℝ := (w : ℝ) ^ 3 * ∏ i : Fin k, (r i : ℝ) ^ 3
  have hX_pos : 0 < X := mul_pos (pow_pos (Nat.cast_pos.mpr hwp.pos) 3)
    (Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hrp i).pos) 3)
  have hJ_X : X ^ (1 - η) ≤ C * (R_joint : ℝ) := by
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
      C * (w : ℝ) ^ (1 + 3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η) := by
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
        ≤ (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1) * (C * (R_joint : ℝ)) :=
          mul_le_mul_of_nonneg_left hJ_X (by positivity)
      _ = C * ((2 : ℝ) ^ k * (R_joint : ℝ) * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1)) := by ring
      _ < C * ((w : ℝ) ^ 4 * ∏ i : Fin k, (r i : ℝ) ^ 3) := mul_lt_mul_of_pos_left hcomp_r hC
      _ = C * ((w : ℝ) * (X ^ (1 - η) * X ^ η)) := by rw [← hX_split]; dsimp only [X]; ring
      _ = C * (((w : ℝ) * (w : ℝ) ^ (3 * η)) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η)) * X ^ (1 - η) := by
          rw [hX_eta]; ring
      _ = (C * (w : ℝ) ^ (1 + 3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η)) * X ^ (1 - η) := by
          rw [hw_add]; ring
  have hprod_lt_w2 : ∏ i : Fin k, r i < w ^ 2 := by
    have htw_eq : P.p ^ v w * lockBCofactor P w = w ^ 2 + w + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
    have htw_pos : 0 < lockBCofactor P w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at htw_eq; omega
    have hprod_le_tw : ∏ i : Fin k, r i ≤ lockBCofactor P w :=
      Nat.le_of_dvd htw_pos (prod_primes_inj_dvd_lbzpiw r hr_inj hrp (fun i ↦ (hr i).2))
    have hvw1' : 1 ≤ v w := hvw1
    have h5le : 5 ≤ P.p ^ v w := le_trans (p_ge_five_lbzpiw P) (Nat.le_self_pow (by omega) P.p)
    have h5prod : 5 * ∏ i : Fin k, r i ≤ w ^ 2 + w + 1 :=
      le_trans (Nat.mul_le_mul h5le hprod_le_tw) htw_eq.le
    nlinarith
  have hprod_rpow : (∏ i : Fin k, (r i : ℝ)) ^ (3 * η) ≤ (w : ℝ) ^ (6 * η) := by
    have hprod_r : (∏ i : Fin k, (r i : ℝ)) ≤ (w : ℝ) ^ 2 := by
      rw [← Nat.cast_prod]; exact_mod_cast hprod_lt_w2.le
    calc (∏ i : Fin k, (r i : ℝ)) ^ (3 * η)
        ≤ ((w : ℝ) ^ 2) ^ (3 * η) :=
          Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hprod_r (by positivity)
      _ = (w : ℝ) ^ (6 * η) := by
          rw [← Real.rpow_natCast (w : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg w)]
          congr 1; push_cast; ring
  calc (2 : ℝ) ^ k * (P.p : ℝ) ^ (v w + (∑ i : Fin k, v (r i)) - 1)
      < C * (w : ℝ) ^ (1 + 3 * η) * (∏ i : Fin k, (r i : ℝ)) ^ (3 * η) := h1
    _ ≤ C * (w : ℝ) ^ (1 + 3 * η) * (w : ℝ) ^ (6 * η) :=
        mul_le_mul_of_nonneg_left hprod_rpow (by positivity)
    _ = C * ((w : ℝ) ^ (1 + 3 * η) * (w : ℝ) ^ (6 * η)) := by ring
    _ = C * (w : ℝ) ^ (1 + 9 * η) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr hwp.pos)]; congr 2; ring

/-! ### Block 2 (`B2`) — Zero-`Poly` Good-Edge Valuation Collapse (`JointRadicalBoundAt 2` ONLY) -/

private theorem list_sum_map_eq_range_sum_lbzpiw (L : List ℕ) (f : ℕ → ℕ) :
    (L.map f).sum = ∑ j ∈ Finset.range L.length, f (L.getD j 0) := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Finset.range_zero, Finset.sum_empty]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private theorem finset_sum_eq_fin_sum_getD_lbzpiw {D₀ : ℕ} (F : Finset ℕ) (hcard : F.card ≤ D₀)
    (f : ℕ → ℕ) :
    ∑ r ∈ F, f r = ∑ j : Fin D₀, if j.val < F.toList.length then f (F.toList.getD j.val 0) else 0 := by
  classical
  have hlen : F.toList.length = F.card := Finset.length_toList F
  have htoList : ∑ r ∈ F, f r = (F.toList.map f).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [htoList, list_sum_map_eq_range_sum_lbzpiw]
  symm
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < F.toList.length then f (F.toList.getD j 0) else 0) D₀,
    ← Finset.sum_filter]
  have hfilt : (Finset.range D₀).filter (fun j ↦ j < F.toList.length) = Finset.range F.toList.length := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

/-- **Theorem B2 (`lockB_good_edge_val_collapse_zero_poly_k2`, `EffectiveABC` + `JointRadicalBoundAt 2` ONLY, ZERO `Poly`, UNBOUNDED `v_q`)**:
For every `ε > 0`, there exist `D₂, P₂, α₀, B : ℕ` (`5 ≤ α₀`) such that for every Lock B OPN
(`P.m < P.p ^ P.α`, `α₀ ≤ P.α`, `B ≤ n`, `P₂ < P.p`), there exists `E_bad ⊆ S₁ ×ˢ S₁` with:
- **(a)** max bad in-degree `≤ D₂` AND max bad out-degree `≤ D₂`;
- **(b)** for EVERY `W ⊆ S₁` and EVERY `φ : ℕ → ℕ` choosing a good in-neighbor `(φ w, w) ∉ E_bad`,
  `((∑ w ∈ W, (v (φ w) - 1) : ℕ) : ℝ) < ε * (P.α : ℝ)`;
- **(c)** `((S₁.filter (fun w ↦ ∃ r ∈ S₁, 2 ≤ v r ∧ r ∣ t_w ∧ (r, w) ∉ E_bad)).card : ℝ) < ε * (P.α : ℝ)`;
- **(d)** zero-`E_bad` corollary:
  `((S₁.filter (fun w ↦ D₂ + 1 ≤ (S₁.filter (fun r ↦ 2 ≤ v r ∧ r ∣ t_w)).card)).card : ℝ) < ε * (P.α : ℝ)`;
- **(e)** bounded-in-degree good `v ≥ 2` annihilation: if `∀ w ∈ S₁, (lockBInNeighbors P {w}).card ≤ D₀`,
  then `(eulerPreimagesValSum P (S₁.filter (fun r ↦ 2 ≤ v r ∧ ∃ w ∈ S₁, r ∣ t_w ∧ (r, w) ∉ E_bad)) : ℝ) < 2 * (D₀ : ℝ) * ε * (P.α : ℝ)`. -/
theorem lockB_good_edge_val_collapse_zero_poly_k2
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hJ2 : JointRadicalBoundAt 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D₂ P₂ α₀ B : ℕ, 5 ≤ α₀ ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n → P₂ < P.p →
        let S1 := eulerPreimagesSqfreeS P
        let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
        ∃ E_bad : Finset (ℕ × ℕ),
          E_bad ⊆ S1 ×ˢ S1 ∧
          (∀ w ∈ S1, (S1.filter (fun r ↦ (r, w) ∈ E_bad)).card ≤ D₂) ∧
          (∀ r ∈ S1, (S1.filter (fun w ↦ (r, w) ∈ E_bad)).card ≤ D₂) ∧
          (∀ W ⊆ S1, ∀ φ : ℕ → ℕ,
            (∀ w ∈ W, φ w ∈ S1 ∧ φ w ∣ lockBCofactor P w ∧ (φ w, w) ∉ E_bad) →
            ((∑ w ∈ W, (v (φ w) - 1) : ℕ) : ℝ) < ε * (P.α : ℝ)) ∧
          (((S1.filter (fun w ↦ ∃ r ∈ S1, 2 ≤ v r ∧ r ∣ lockBCofactor P w ∧ (r, w) ∉ E_bad)).card : ℕ) : ℝ) <
            ε * (P.α : ℝ) ∧
          (((S1.filter (fun w ↦ D₂ + 1 ≤ (S1.filter (fun r ↦ 2 ≤ v r ∧ r ∣ lockBCofactor P w)).card)).card : ℕ) : ℝ) <
            ε * (P.α : ℝ) ∧
          (∀ D₀ : ℕ, (∀ w ∈ S1, (lockBInNeighbors P {w}).card ≤ D₀) →
            (eulerPreimagesValSum P
              (S1.filter (fun r ↦ 2 ≤ v r ∧ ∃ w ∈ S1, r ∣ lockBCofactor P w ∧ (r, w) ∉ E_bad)) : ℝ) <
              2 * (D₀ : ℝ) * ε * (P.α : ℝ)) := by
  classical
  set S : ℕ := Nat.ceil (8 / ε) + 1
  have hS_gt : 8 / ε < (S : ℝ) := by
    have : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
    dsimp only [S]; push_cast; linarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := lt_trans (by positivity) hS_gt
  set η : ℝ := 1 / (9 * (S : ℝ))
  have hη : 0 < η := by positivity
  have h9η : 9 * η = 1 / (S : ℝ) := by dsimp only [η]; field_simp
  obtain ⟨Poly, C₂, hPoly, _, hk2⟩ := kstar_at_succ_jrb_lbzpiw (k := 1) hJ2 hη
  let Poly_swap : MvPolynomial (Fin 2) ℚ := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) Poly
  have hPoly_swap_ne0 : Poly_swap ≠ 0 := fun h0 ↦ hPoly <|
    (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).injective (by rw [_root_.map_zero]; exact h0)
  have hPoly_swap_deg : Poly_swap.totalDegree ≤ Poly.totalDegree := MvPolynomial.totalDegree_rename_le _ Poly
  obtain ⟨X_in, hX_in⟩ := mvPolynomial_eval_first_inv_ne_zero_of_gt 1 Poly hPoly
  obtain ⟨X_out, hX_out⟩ := mvPolynomial_eval_first_inv_ne_zero_of_gt 1 Poly_swap hPoly_swap_ne0
  set C₂' : ℝ := max 1 (C₂ / 2)
  obtain ⟨α₁, B₁, hα₁5, hcancel⟩ := abc_master_cancel_val_excess_lbzpiw K hABC hε hS_gt (le_max_left 1 (C₂ / 2))
  obtain ⟨α_ne, B_ne, _, hno_edges⟩ := lockB_no_edges_impossible_abc_lbzpiw K hABC
  let D₂ : ℕ := Poly.totalDegree
  let P₂ : ℕ := max (X_in ^ 2 + X_in + 1) (X_out ^ 2 + X_out + 1)
  let α₀ : ℕ := max α₁ α_ne
  let B : ℕ := max B₁ B_ne
  refine ⟨D₂, P₂, α₀, B, le_trans hα₁5 (le_max_left _ _), fun n hodd P hm_lt hα_ge hBn hp_gt ↦ ?_⟩
  intro S1 v
  let E_bad : Finset (ℕ × ℕ) :=
    (S1 ×ˢ S1).filter (fun e ↦
      e.1 ∣ lockBCofactor P e.2 ∧
      ¬ ((P.p : ℝ) ^ (v e.2 + (v e.1 - 1)) ≤ C₂' * (e.2 : ℝ) ^ (1 + 1 / (S : ℝ))))
  have hE_sub : E_bad ⊆ S1 ×ˢ S1 := Finset.filter_subset _ _
  have hbad_zero : ∀ r w : ℕ, (r, w) ∈ E_bad →
      MvPolynomial.aeval
        (Fin.cons (((w ^ 3 : ℕ) : ℚ)⁻¹) (fun _ : Fin 1 ↦ (1 : ℚ) / (r : ℚ) ^ 3)) Poly = 0 := by
    intro r w hmem
    obtain ⟨hrw, hr_dvd, hviol⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hrS, hwS⟩ := Finset.mem_product.mp hrw
    by_contra hne0
    have hvr1 : 1 ≤ v r := (sqfreeS_mem_props_lbzpiw hodd P hrS).2.2.2.2.2.2
    have hbound := hk2 hodd P hwS (fun _ : Fin 1 ↦ r) (fun i j _ ↦ Subsingleton.elim i j)
      (fun _ ↦ ⟨hrS, hr_dvd⟩) hne0
    simp only [pow_one, Fin.sum_univ_one] at hbound
    rw [h9η, show v w + v r - 1 = v w + (v r - 1) by omega] at hbound
    have hC_le : C₂ / 2 ≤ C₂' := le_max_right 1 (C₂ / 2)
    have hle : (P.p : ℝ) ^ (v w + (v r - 1)) ≤ C₂' * (w : ℝ) ^ (1 + 1 / (S : ℝ)) := by
      have h1 : (P.p : ℝ) ^ (v w + (v r - 1)) < (C₂ / 2) * (w : ℝ) ^ (1 + 1 / (S : ℝ)) := by linarith
      exact le_trans h1.le (mul_le_mul_of_nonneg_right hC_le (by positivity))
    exact hviol hle
  -- Part (a): max bad in-degree ≤ D₂ and max bad out-degree ≤ D₂
  have hin_deg : ∀ w ∈ S1, (S1.filter (fun r ↦ (r, w) ∈ E_bad)).card ≤ D₂ := by
    intro w hwS
    have hwp_dvd := (sqfreeS_mem_props_lbzpiw hodd P hwS).2.2.2.2.2.1
    have hXin_lt : X_in < w ^ 3 := lt_of_lt_of_le
      (gt_of_phi3_gt_lbzpiw (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hp_gt)
        (Nat.le_of_dvd (by positivity) hwp_dvd)))
      (Nat.le_self_pow (by decide : 3 ≠ 0) w)
    obtain ⟨hPw_ne0, hPw_deg⟩ := hX_in (w ^ 3) hXin_lt
    let S_in := S1.filter (fun r ↦ (r, w) ∈ E_bad)
    have hpr_in : ∀ r ∈ S_in, r.Prime := fun r hr ↦ (sqfreeS_mem_props_lbzpiw hodd P (Finset.mem_filter.mp hr).1).1
    refine (card_le_totalDegree_of_aeval_zero_lbzpiw hPw_ne0
      (inv_cube_injOn_primes_lbzpiw S_in hpr_in) fun r hr ↦ ?_).trans hPw_deg
    rw [mvPolyEvalFirst_aeval]
    exact hbad_zero r w (Finset.mem_filter.mp hr).2
  have hout_deg : ∀ r ∈ S1, (S1.filter (fun w ↦ (r, w) ∈ E_bad)).card ≤ D₂ := by
    intro r hrS
    have hrp_dvd := (sqfreeS_mem_props_lbzpiw hodd P hrS).2.2.2.2.2.1
    have hXout_lt : X_out < r ^ 3 := lt_of_lt_of_le
      (gt_of_phi3_gt_lbzpiw (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hp_gt)
        (Nat.le_of_dvd (by positivity) hrp_dvd)))
      (Nat.le_self_pow (by decide : 3 ≠ 0) r)
    obtain ⟨hPr_ne0, hPr_deg⟩ := hX_out (r ^ 3) hXout_lt
    let S_out := S1.filter (fun w ↦ (r, w) ∈ E_bad)
    have hpr_out : ∀ w ∈ S_out, w.Prime := fun w hw ↦ (sqfreeS_mem_props_lbzpiw hodd P (Finset.mem_filter.mp hw).1).1
    refine (card_le_totalDegree_of_aeval_zero_lbzpiw hPr_ne0
      (inv_cube_injOn_primes_lbzpiw S_out hpr_out) fun w hw ↦ ?_).trans (hPr_deg.trans hPoly_swap_deg)
    rw [mvPolyEvalFirst_aeval]
    dsimp only [Poly_swap]
    rw [MvPolynomial.aeval_rename]
    have hfun : (Fin.cons (((r ^ 3 : ℕ) : ℚ)⁻¹) (fun _ : Fin 1 ↦ (1 : ℚ) / (w : ℚ) ^ 3)) ∘
        Equiv.swap (0 : Fin 2) 1 =
        Fin.cons (((w ^ 3 : ℕ) : ℚ)⁻¹) (fun _ : Fin 1 ↦ (1 : ℚ) / (r : ℚ) ^ 3) := by
      funext idx; refine Fin.cases ?_ (fun j ↦ ?_) idx
      · simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_zero, Nat.cast_pow]
        change (1 : ℚ) / (w : ℚ) ^ 3 = ((w : ℚ) ^ 3)⁻¹; rw [one_div]
      · fin_cases j
        have h1 : ((⟨0, Nat.zero_lt_one⟩ : Fin 1).succ : Fin 2) = 1 := rfl
        simp only [Function.comp_apply]
        rw [h1, Equiv.swap_apply_right, Fin.cons_zero, ← h1, Fin.cons_succ, Nat.cast_pow, one_div]
    rw [hfun]
    exact hbad_zero r w (Finset.mem_filter.mp hw).2
  -- Part (b): Good-edge valuation-excess collapse via B1b
  have hgood_collapse : ∀ W ⊆ S1, ∀ φ : ℕ → ℕ,
      (∀ w ∈ W, φ w ∈ S1 ∧ φ w ∣ lockBCofactor P w ∧ (φ w, w) ∉ E_bad) →
      ((∑ w ∈ W, (v (φ w) - 1) : ℕ) : ℝ) < ε * (P.α : ℝ) := by
    intro W hW φ hφ
    have hterm : ∀ w ∈ W, (P.p : ℝ) ^ (v w + (v (φ w) - 1)) ≤ C₂' * (w : ℝ) ^ (1 + 1 / (S : ℝ)) := by
      intro w hw
      obtain ⟨hφS, hφ_dvd, hφ_good⟩ := hφ w hw
      by_contra hnot
      exact hφ_good (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hφS, hW hw⟩, hφ_dvd, hnot⟩)
    have hprod := Finset.prod_le_prod₀ (fun w _ ↦ by positivity) hterm
    have hL : ∏ w ∈ W, (P.p : ℝ) ^ (v w + (v (φ w) - 1)) =
        (P.p : ℝ) ^ (eulerPreimagesValSum P W + ∑ w ∈ W, (v (φ w) - 1)) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, (sqfreeS_val_sum_eq_lbzpiw P W hW).2.2.1]
    have hR : ∏ w ∈ W, (C₂' * (w : ℝ) ^ (1 + 1 / (S : ℝ))) =
        C₂' ^ W.card * ((∏ w ∈ W, w : ℕ) : ℝ) ^ (1 + 1 / (S : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        ← finset_prod_rpow_lbzpiw W (fun w ↦ (w : ℝ)) _ (fun _ _ ↦ Nat.cast_nonneg _), Nat.cast_prod]
    rw [hL, hR] at hprod
    exact hcancel hodd P hm_lt (le_trans (le_max_left _ _) hα_ge) (le_trans (le_max_left _ _) hBn)
      W hW (∑ w ∈ W, (v (φ w) - 1)) hprod
  -- Part (c): Good `v ≥ 2` in-neighbor vertices cardinality `< ε * α`
  set W_good := S1.filter (fun w ↦ ∃ r ∈ S1, 2 ≤ v r ∧ r ∣ lockBCofactor P w ∧ (r, w) ∉ E_bad)
  have hW_good_card : (W_good.card : ℝ) < ε * (P.α : ℝ) := by
    let φ : ℕ → ℕ := fun w ↦
      if h : ∃ r ∈ S1, 2 ≤ v r ∧ r ∣ lockBCofactor P w ∧ (r, w) ∉ E_bad then Classical.choose h else 0
    have hφ_prop : ∀ w ∈ W_good, φ w ∈ S1 ∧ 2 ≤ v (φ w) ∧ φ w ∣ lockBCofactor P w ∧ (φ w, w) ∉ E_bad := by
      intro w hw
      have hex := (Finset.mem_filter.mp hw).2
      dsimp only [φ]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact Classical.choose_spec hex
    have hcard_le : W_good.card ≤ ∑ w ∈ W_good, (v (φ w) - 1) := by
      calc W_good.card = ∑ _w ∈ W_good, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ w ∈ W_good, (v (φ w) - 1) := Finset.sum_le_sum fun w hw ↦ by
            have := (hφ_prop w hw).2.1; omega
    exact lt_of_le_of_lt (Nat.cast_le.mpr hcard_le)
      (hgood_collapse W_good (Finset.filter_subset _ _) φ fun w hw ↦
        ⟨(hφ_prop w hw).1, (hφ_prop w hw).2.2.1, (hφ_prop w hw).2.2.2⟩)
  -- Part (d): Zero-`E_bad` corollary
  have hzero_Ebad : (((S1.filter (fun w ↦
      D₂ + 1 ≤ (S1.filter (fun r ↦ 2 ≤ v r ∧ r ∣ lockBCofactor P w)).card)).card : ℕ) : ℝ) <
      ε * (P.α : ℝ) := by
    have hsub : S1.filter (fun w ↦ D₂ + 1 ≤ (S1.filter (fun r ↦ 2 ≤ v r ∧ r ∣ lockBCofactor P w)).card) ⊆
        W_good := by
      intro w hw
      obtain ⟨hwS, hcard⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hwS, ?_⟩
      by_contra hnone
      push Not at hnone
      have hsub_bad : S1.filter (fun r ↦ 2 ≤ v r ∧ r ∣ lockBCofactor P w) ⊆
          S1.filter (fun r ↦ (r, w) ∈ E_bad) := fun r hr ↦ by
        obtain ⟨hrS, hvr2, hrdvd⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨hrS, hnone r hrS hvr2 hrdvd⟩
      have hle := le_trans (Finset.card_le_card hsub_bad) (hin_deg w hwS)
      omega
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) hW_good_card
  -- Part (e): Bounded-in-degree good `v ≥ 2` annihilation
  have hbounded_indeg : ∀ D₀ : ℕ, (∀ w ∈ S1, (lockBInNeighbors P {w}).card ≤ D₀) →
      (eulerPreimagesValSum P
        (S1.filter (fun r ↦ 2 ≤ v r ∧ ∃ w ∈ S1, r ∣ lockBCofactor P w ∧ (r, w) ∉ E_bad)) : ℝ) <
        2 * (D₀ : ℝ) * ε * (P.α : ℝ) := by
    intro D₀ hD₀
    by_cases hD0 : D₀ = 0
    · exfalso
      exact hno_edges hodd P hm_lt (le_trans (le_max_right _ _) hα_ge)
        (le_trans (le_max_right _ _) hBn) fun w hw ↦ by have := hD₀ w hw; omega
    · have hD₀_pos : 0 < D₀ := Nat.pos_of_ne_zero hD0
      set R_good := S1.filter (fun r ↦ 2 ≤ v r ∧ ∃ w ∈ S1, r ∣ lockBCofactor P w ∧ (r, w) ∉ E_bad)
      let ψ : ℕ → ℕ := fun r ↦
        if h : ∃ w ∈ S1, r ∣ lockBCofactor P w ∧ (r, w) ∉ E_bad then Classical.choose h else 0
      have hψ_prop : ∀ r ∈ R_good, ψ r ∈ S1 ∧ r ∣ lockBCofactor P (ψ r) ∧ (r, ψ r) ∉ E_bad := by
        intro r hr
        have hex := (Finset.mem_filter.mp hr).2.2
        dsimp only [ψ]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact Classical.choose_spec hex
      let F : ℕ → Finset ℕ := fun w ↦ R_good.filter (fun r ↦ ψ r = w)
      have hF_card : ∀ w ∈ S1, (F w).card ≤ D₀ := fun w hw ↦ by
        have hsub : F w ⊆ lockBInNeighbors P {w} := fun r hr ↦ by
          obtain ⟨hrR, hψw⟩ := Finset.mem_filter.mp hr
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hrR).1, ⟨w, Finset.mem_singleton_self w, ?_⟩⟩
          rw [← hψw]; exact (hψ_prop r hrR).2.1
        exact le_trans (Finset.card_le_card hsub) (hD₀ w hw)
      have hsum_decomp : ∑ r ∈ R_good, (v r - 1) =
          ∑ j : Fin D₀, ∑ w ∈ S1.filter (fun w ↦ j.val < (F w).toList.length),
            (v ((F w).toList.getD j.val 0) - 1) := by
        calc ∑ r ∈ R_good, (v r - 1)
            = ∑ w ∈ S1, ∑ r ∈ F w, (v r - 1) :=
                (Finset.sum_fiberwise_of_maps_to (fun r hr ↦ (hψ_prop r hr).1) _).symm
          _ = ∑ w ∈ S1, ∑ j : Fin D₀,
                if j.val < (F w).toList.length then v ((F w).toList.getD j.val 0) - 1 else 0 :=
                Finset.sum_congr rfl fun w hw ↦ finset_sum_eq_fin_sum_getD_lbzpiw (F w) (hF_card w hw) _
          _ = ∑ j : Fin D₀, ∑ w ∈ S1,
                if j.val < (F w).toList.length then v ((F w).toList.getD j.val 0) - 1 else 0 :=
                Finset.sum_comm
          _ = ∑ j : Fin D₀, ∑ w ∈ S1.filter (fun w ↦ j.val < (F w).toList.length),
                (v ((F w).toList.getD j.val 0) - 1) :=
                Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
      have hlayer : ∀ j : Fin D₀,
          ((∑ w ∈ S1.filter (fun w ↦ j.val < (F w).toList.length),
            (v ((F w).toList.getD j.val 0) - 1) : ℕ) : ℝ) < ε * (P.α : ℝ) := by
        intro j
        refine hgood_collapse _ (Finset.filter_subset _ _) (fun w ↦ (F w).toList.getD j.val 0) fun w hw ↦ ?_
        have hjlt : j.val < (F w).toList.length := (Finset.mem_filter.mp hw).2
        have hmem_L : (F w).toList.getD j.val 0 ∈ (F w).toList := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          exact List.getElem_mem hjlt
        have hmem_F : (F w).toList.getD j.val 0 ∈ F w := (Finset.mem_toList).mp hmem_L
        obtain ⟨hrR, hψw⟩ := Finset.mem_filter.mp hmem_F
        refine ⟨(Finset.mem_filter.mp hrR).1, ?_, ?_⟩
        · have h1 := (hψ_prop _ hrR).2.1; rw [hψw] at h1; exact h1
        · have h2 := (hψ_prop _ hrR).2.2; rw [hψw] at h2; exact h2
      have hsum_lt : ((∑ r ∈ R_good, (v r - 1) : ℕ) : ℝ) < (D₀ : ℝ) * (ε * (P.α : ℝ)) := by
        rw [hsum_decomp, Nat.cast_sum]
        have hne_fin : (Finset.univ : Finset (Fin D₀)).Nonempty := ⟨⟨0, hD₀_pos⟩, Finset.mem_univ _⟩
        calc ∑ j : Fin D₀, ((∑ w ∈ S1.filter (fun w ↦ j.val < (F w).toList.length),
                (v ((F w).toList.getD j.val 0) - 1) : ℕ) : ℝ)
            < ∑ _j : Fin D₀, (ε * (P.α : ℝ)) := Finset.sum_lt_sum_of_nonempty hne_fin fun j _ ↦ hlayer j
          _ = (D₀ : ℝ) * (ε * (P.α : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hV_le : eulerPreimagesValSum P R_good ≤ 2 * ∑ r ∈ R_good, (v r - 1) := by
        rw [(sqfreeS_val_sum_eq_lbzpiw P R_good (Finset.filter_subset _ _)).2.2.1, Finset.mul_sum]
        exact Finset.sum_le_sum fun r hr ↦ by
          have hvr2 : 2 ≤ v r := (Finset.mem_filter.mp hr).2.1
          dsimp only [v] at hvr2 ⊢; omega
      have hV_r : (eulerPreimagesValSum P R_good : ℝ) ≤ 2 * ((∑ r ∈ R_good, (v r - 1) : ℕ) : ℝ) := by
        exact_mod_cast hV_le
      linarith
  exact ⟨E_bad, hE_sub, hin_deg, hout_deg, hgood_collapse, hW_good_card, hzero_Ebad, hbounded_indeg⟩

/-! ### Block 3 (`B3`) — Fixed `k = 3` (`JointRadicalBoundAt 3` ONLY) Zero-`Poly` High-In-Degree Annihilation & Kill -/

private theorem fixed_k3_high_indeg_card_annih_lbzpiw
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hJ3 : JointRadicalBoundAt 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D P_exc α₀ B : ℕ, 5 ≤ α₀ ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n → P_exc < P.p →
        (((eulerPreimagesSqfreeS P).filter
          (fun w ↦ D ≤ (lockBInNeighbors P {w}).card)).card : ℝ) < ε * (P.α : ℝ) := by
  classical
  set S : ℕ := Nat.ceil (8 / ε) + 1
  have hS_gt : 8 / ε < (S : ℝ) := by
    have : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
    dsimp only [S]; push_cast; linarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := lt_trans (by positivity) hS_gt
  set η : ℝ := 1 / (9 * (S : ℝ))
  have hη : 0 < η := by positivity
  have h9η : 9 * η = 1 / (S : ℝ) := by dsimp only [η]; field_simp
  obtain ⟨Poly, C₃, hPoly, _, hk3⟩ := kstar_at_succ_jrb_lbzpiw (k := 2) hJ3 hη
  obtain ⟨W₀, hW₀⟩ := mvPolynomial_eval_first_inv_ne_zero_of_gt 2 Poly hPoly
  set C₃' : ℝ := max 1 (C₃ / 4)
  obtain ⟨α₀, B, hα₀5, hcancel⟩ := abc_master_cancel_val_excess_lbzpiw K hABC hε hS_gt (le_max_left 1 (C₃ / 4))
  refine ⟨Poly.totalDegree + 2, W₀ ^ 2 + W₀ + 1, α₀, B, hα₀5,
    fun n hodd P hm_lt hα_ge hBn hp_gt ↦ ?_⟩
  set S1 := eulerPreimagesSqfreeS P
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  set H_D := S1.filter (fun w ↦ Poly.totalDegree + 2 ≤ (lockBInNeighbors P {w}).card)
  have hH_sub : H_D ⊆ S1 := Finset.filter_subset _ _
  have hterm : ∀ w ∈ H_D, (P.p : ℝ) ^ (v w + 1) ≤ C₃' * (w : ℝ) ^ (1 + 1 / (S : ℝ)) := by
    intro w hw
    obtain ⟨hwS, hdeg⟩ := Finset.mem_filter.mp hw
    have hwp_dvd := (sqfreeS_mem_props_lbzpiw hodd P hwS).2.2.2.2.2.1
    have hW₀_lt : W₀ < w ^ 3 := lt_of_lt_of_le
      (gt_of_phi3_gt_lbzpiw (lt_of_lt_of_le hp_gt (Nat.le_of_dvd (by positivity) hwp_dvd)))
      (Nat.le_self_pow (by decide : 3 ≠ 0) w)
    obtain ⟨hPw_ne0, hPw_deg⟩ := hW₀ (w ^ 3) hW₀_lt
    let P_w : MvPolynomial (Fin 2) ℚ := mvPolyEvalFirst (((w ^ 3 : ℕ) : ℚ)⁻¹) Poly
    let T := lockBInNeighbors P {w}
    let φ : ℕ → ℚ := fun x ↦ (1 : ℚ) / (x : ℚ) ^ 3
    have hT_pr : ∀ x ∈ T, x.Prime := fun x hx ↦
      (sqfreeS_mem_props_lbzpiw hodd P (Finset.mem_filter.mp hx).1).1
    have hA_card : P_w.totalDegree + 2 ≤ (T.image φ).card := by
      rw [Finset.card_image_of_injOn (inv_cube_injOn_primes_lbzpiw T hT_pr)]
      exact le_trans (Nat.add_le_add_right hPw_deg 2) hdeg
    obtain ⟨x, hx_inj, hx_mem, hx_ne0⟩ :=
      exists_inj_mvPolynomial_aeval_ne_zero 2 P_w hPw_ne0 (T.image φ) hA_card
    have hex_r : ∀ i : Fin 2, ∃ q ∈ T, φ q = x i := fun i ↦ Finset.mem_image.mp (hx_mem i)
    let r : Fin 2 → ℕ := fun i ↦ Classical.choose (hex_r i)
    have hr_mem : ∀ i, r i ∈ T := fun i ↦ (Classical.choose_spec (hex_r i)).1
    have hr_φ : ∀ i, φ (r i) = x i := fun i ↦ (Classical.choose_spec (hex_r i)).2
    have hr_inj : Function.Injective r := fun i j hij ↦ hx_inj (by rw [← hr_φ i, ← hr_φ j, hij])
    have hr_nb : ∀ i, r i ∈ S1 ∧ r i ∣ lockBCofactor P w := fun i ↦ by
      have h := Finset.mem_filter.mp (hr_mem i)
      obtain ⟨u, hu, hru⟩ := h.2
      exact ⟨h.1, Finset.mem_singleton.mp hu ▸ hru⟩
    have hne_poly : MvPolynomial.aeval
        (Fin.cons (((w ^ 3 : ℕ) : ℚ)⁻¹) (fun i : Fin 2 ↦ (1 : ℚ) / (r i : ℚ) ^ 3)) Poly ≠ 0 := by
      have hfx : (fun i : Fin 2 ↦ (1 : ℚ) / (r i : ℚ) ^ 3) = x := funext hr_φ
      rw [hfx, ← mvPolyEvalFirst_aeval]
      exact hx_ne0
    have hbound := hk3 hodd P hwS r hr_inj hr_nb hne_poly
    rw [h9η] at hbound
    have hsum_ge2 : 2 ≤ ∑ i : Fin 2, v (r i) := by
      rw [Fin.sum_univ_two]
      have h0 : 1 ≤ v (r 0) := (sqfreeS_mem_props_lbzpiw hodd P (hr_nb 0).1).2.2.2.2.2.2
      have h1 : 1 ≤ v (r 1) := (sqfreeS_mem_props_lbzpiw hodd P (hr_nb 1).1).2.2.2.2.2.2
      omega
    have hexp_le : v w + 1 ≤ v w + (∑ i : Fin 2, v (r i)) - 1 := by omega
    have hpow_le : (P.p : ℝ) ^ (v w + 1) ≤ (P.p : ℝ) ^ (v w + (∑ i : Fin 2, v (r i)) - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_le) hexp_le
    have hdiv : (P.p : ℝ) ^ (v w + (∑ i : Fin 2, v (r i)) - 1) < (C₃ / 4) * (w : ℝ) ^ (1 + 1 / (S : ℝ)) := by
      have : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
      linarith
    exact le_trans (le_trans hpow_le hdiv.le)
      (mul_le_mul_of_nonneg_right (le_max_right 1 (C₃ / 4)) (by positivity))
  have hprod := Finset.prod_le_prod₀ (fun w _ ↦ by positivity) hterm
  have hL : ∏ w ∈ H_D, (P.p : ℝ) ^ (v w + 1) = (P.p : ℝ) ^ (eulerPreimagesValSum P H_D + H_D.card) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, (sqfreeS_val_sum_eq_lbzpiw P H_D hH_sub).2.2.1,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hR : ∏ w ∈ H_D, (C₃' * (w : ℝ) ^ (1 + 1 / (S : ℝ))) =
      C₃' ^ H_D.card * ((∏ w ∈ H_D, w : ℕ) : ℝ) ^ (1 + 1 / (S : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      ← finset_prod_rpow_lbzpiw H_D (fun w ↦ (w : ℝ)) _ (fun _ _ ↦ Nat.cast_nonneg _), Nat.cast_prod]
  rw [hL, hR] at hprod
  exact hcancel hodd P hm_lt hα_ge hBn H_D hH_sub H_D.card hprod

private theorem fixed_k3_high_indeg_val_annih_lbzpiw
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hJ3 : JointRadicalBoundAt 3)
    {M₀ : ℕ} (hM₀ : 1 ≤ M₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ D P_exc α₀ B : ℕ, 5 ≤ α₀ ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n → P_exc < P.p →
        (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
        (eulerPreimagesValSum P
          ((eulerPreimagesSqfreeS P).filter (fun w ↦ D ≤ (lockBInNeighbors P {w}).card)) : ℝ) <
          ε * (P.α : ℝ) := by
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨D, P_exc, α₀, B, hα₀5, hcard⟩ :=
    fixed_k3_high_indeg_card_annih_lbzpiw K hABC hJ3 (ε := ε / (M₀ : ℝ)) (by positivity)
  refine ⟨D, P_exc, α₀, B, hα₀5, fun n hodd P hm_lt hα_ge hBn hp_gt hM ↦ ?_⟩
  set H_D := (eulerPreimagesSqfreeS P).filter (fun w ↦ D ≤ (lockBInNeighbors P {w}).card)
  have hVH_le : eulerPreimagesValSum P H_D ≤ M₀ * H_D.card := by
    rw [(sqfreeS_val_sum_eq_lbzpiw P H_D (Finset.filter_subset _ _)).2.2.1]
    have hsum : ∑ w ∈ H_D, (w ^ 2 + w + 1).factorization P.p ≤ ∑ _w ∈ H_D, M₀ :=
      Finset.sum_le_sum fun w hw ↦ hM w (Finset.mem_filter.mp hw).1
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
  have hlt := hcard n hodd P hm_lt hα_ge hBn hp_gt
  calc (eulerPreimagesValSum P H_D : ℝ) ≤ (M₀ : ℝ) * (H_D.card : ℝ) := by exact_mod_cast hVH_le
    _ < (M₀ : ℝ) * (ε / (M₀ : ℝ) * (P.α : ℝ)) := mul_lt_mul_of_pos_left hlt hM₀_pos
    _ = ε * (P.α : ℝ) := by field_simp

private theorem fixed_k3_high_min_indeg_false_lbzpiw
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hJ3 : JointRadicalBoundAt 3)
    {M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    ∃ D_star : ℕ,
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.m < P.p ^ P.α →
        266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 →
        (eulerPreimagesSqfreeS P).Nonempty →
        (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
        (∀ w ∈ eulerPreimagesSqfreeS P, D_star ≤ (lockBInNeighbors P {w}).card) → False := by
  obtain ⟨D, P_exc, α₀, B, _, hval⟩ :=
    fixed_k3_high_indeg_val_annih_lbzpiw K hABC hJ3 hM₀ (ε := (1 : ℝ) / 2) (by norm_num)
  obtain ⟨α₁, _, hsmall⟩ := lockB_small_p_card_sublinear_pure_nat (max 5 P_exc) (le_max_left 5 P_exc)
    (γ := 1 / (2 * (M₀ : ℝ))) (by positivity)
  let D_star : ℕ := max D (max α₀ (max B (max α₁ 200)))
  refine ⟨D_star, fun n hodd P _ hm_lt hdom hne hM hmin_deg ↦ ?_⟩
  set S1 := eulerPreimagesSqfreeS P
  set V := eulerPreimagesValSum P S1
  obtain ⟨_, _, hV_eq, hV_le_α⟩ := sqfreeS_val_sum_eq_lbzpiw P S1 (Finset.Subset.refl _)
  have hcard_le_V : S1.card ≤ V := by
    change S1.card ≤ eulerPreimagesValSum P S1
    rw [hV_eq]
    have hsum : ∑ _q ∈ S1, (1 : ℕ) ≤ ∑ q ∈ S1, (q ^ 2 + q + 1).factorization P.p :=
      Finset.sum_le_sum fun q hq ↦ (sqfreeS_mem_props_lbzpiw hodd P hq).2.2.2.2.2.2
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hsum
  have hD_le_card : D_star ≤ S1.card := by
    obtain ⟨w₀, hw₀⟩ := hne
    exact le_trans (hmin_deg w₀ hw₀) (Finset.card_le_card (Finset.filter_subset _ _))
  have hD_le_α : D_star ≤ P.α := le_trans (le_trans hD_le_card hcard_le_V) hV_le_α
  have hα200 : 200 ≤ P.α := le_trans (by dsimp only [D_star]; omega) hD_le_α
  have hBn : B ≤ n := by
    have hm1 : 1 ≤ P.m ^ 2 := pow_pos (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos) 2
    have hpα_le_n : P.p ^ P.α ≤ n := by
      conv_rhs => rw [P.hn_eq]
      exact Nat.le_mul_of_pos_right _ hm1
    have hB_le_α : B ≤ P.α := le_trans (by dsimp only [D_star]; omega) hD_le_α
    have hα_le_pα : P.α ≤ P.p ^ P.α :=
      le_trans (pow_five_gt_lbzpiw P.α).le (Nat.pow_le_pow_left (p_ge_five_lbzpiw P) P.α)
    exact le_trans hB_le_α (le_trans hα_le_pα hpα_le_n)
  have h2V_lt_α : 2 * V < P.α := by
    by_cases hp_gt : P_exc < P.p
    · have hH_eq : S1.filter (fun w ↦ D ≤ (lockBInNeighbors P {w}).card) = S1 :=
        Finset.filter_true_of_mem fun w hw ↦ le_trans (le_max_left _ _) (hmin_deg w hw)
      have hα₀_le : α₀ ≤ P.α := le_trans (by dsimp only [D_star]; omega) hD_le_α
      have hlt := hval n hodd P hm_lt hα₀_le hBn hp_gt hM
      change (eulerPreimagesValSum P (S1.filter (fun w ↦ D ≤ (lockBInNeighbors P {w}).card)) : ℝ) <
        (1 : ℝ) / 2 * (P.α : ℝ) at hlt
      rw [hH_eq] at hlt
      have h2r : (2 * V : ℝ) < (P.α : ℝ) := by linarith
      exact_mod_cast h2r
    · push Not at hp_gt
      have hα₁_le : α₁ ≤ P.α := le_trans (by dsimp only [D_star]; omega) hD_le_α
      have hsub := hsmall n hodd P (le_trans hp_gt (le_max_right 5 P_exc)) hα₁_le
      have hV_le_M : V ≤ M₀ * S1.card := by
        change eulerPreimagesValSum P S1 ≤ M₀ * S1.card
        rw [hV_eq]
        have hsum : ∑ q ∈ S1, (q ^ 2 + q + 1).factorization P.p ≤ ∑ _q ∈ S1, M₀ :=
          Finset.sum_le_sum fun q hq ↦ hM q hq
        simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
      have hM_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hV_r : (V : ℝ) ≤ (M₀ : ℝ) * (S1.card : ℝ) := by exact_mod_cast hV_le_M
      have h2V_r : 2 * (V : ℝ) < (P.α : ℝ) := by
        have h1 : (M₀ : ℝ) * (S1.card : ℝ) < (M₀ : ℝ) * (1 / (2 * (M₀ : ℝ)) * (P.α : ℝ)) :=
          mul_lt_mul_of_pos_left hsub hM_pos
        have h2 : (M₀ : ℝ) * (1 / (2 * (M₀ : ℝ)) * (P.α : ℝ)) = (P.α : ℝ) / 2 := by field_simp
        linarith
      exact_mod_cast h2V_r
  omega

/-- **Theorem B3 (`lockB_fixed_k3_high_indeg_annih_and_kill_zero_poly`, `EffectiveABC` + `JointRadicalBoundAt 3` ONLY, ZERO `Poly`)**:
- **(a)** Unbounded-valuation high-in-degree cardinality annihilation `|H_D| < ε * α`;
- **(b)** Bounded-valuation high-in-degree valuation annihilation `V(H_D) < ε * α`;
- **(c)** Direct `→ False` kill (ZERO `Poly`, ZERO `B ≤ n`, ZERO `P_exc < P.p`, FIXED `k = 3` ONLY)
  for bounded-valuation × high-min-in-degree Lock B OPNs (general, `ResLockBNot3`, and `ResLockBAlphaGe17`). -/
theorem lockB_fixed_k3_high_indeg_annih_and_kill_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hJ3 : JointRadicalBoundAt 3) :
    (∀ (ε : ℝ), 0 < ε →
      ∃ D P_exc α₀ B : ℕ, 5 ≤ α₀ ∧
        ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
          P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n → P_exc < P.p →
          (((eulerPreimagesSqfreeS P).filter
            (fun w ↦ D ≤ (lockBInNeighbors P {w}).card)).card : ℝ) < ε * (P.α : ℝ)) ∧
    (∀ (M₀ : ℕ), 1 ≤ M₀ → ∀ (ε : ℝ), 0 < ε →
      ∃ D P_exc α₀ B : ℕ, 5 ≤ α₀ ∧
        ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
          P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n → P_exc < P.p →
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
  refine ⟨fun ε hε ↦ fixed_k3_high_indeg_card_annih_lbzpiw K hABC hJ3 hε,
    fun M₀ hM₀ ε hε ↦ fixed_k3_high_indeg_val_annih_lbzpiw K hABC hJ3 hM₀ hε,
    fun M₀ hM₀ ↦ ?_⟩
  obtain ⟨D_star, hgen⟩ := fixed_k3_high_min_indeg_false_lbzpiw K hABC hJ3 hM₀
  refine ⟨D_star, hgen, ?_, ?_⟩
  · intro _ _ _ _ n hodd P hB hM hdeg
    exact hgen n hodd P (by have := hB.hα9; omega) hB.hm_lt hB.hdom.2.1
      (Finset.card_pos.mp (by have := hB.hdom.2.2.2.1; omega)) hM hdeg
  · intro _ _ _ _ n hodd P hB hM hdeg
    exact hgen n hodd P (by have := hB.hα17; omega) hB.hm_lt hB.hp_mod12_dom.2.2.2.2.2.1
      (Finset.card_pos.mp (by have := hB.hp_mod12_dom.2.2.1; omega)) hM hdeg

/-! ### Block 4 (`B4`) — Fixed `k = 2` Zero-`Poly` Good Two-Cycle Annihilation (`JointRadicalBoundAt 2` ONLY) -/

/-- Local fixed-`k = 2` two-cycle `JRB` helper using STRICTLY `JointRadicalBoundAt 2`. -/
private theorem k2_two_cycle_jrb_at2_lbzpiw (hJ2 : JointRadicalBoundAt 2) {η : ℝ} (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin 2) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n) (q₁ q₂ : ℕ),
        q₁ ∈ eulerPreimagesSqfreeS P → q₂ ∈ eulerPreimagesSqfreeS P → q₁ ≠ q₂ →
        q₁ ∣ lockBCofactor P q₂ → q₂ ∣ lockBCofactor P q₁ →
        MvPolynomial.aeval
          (Fin.cons (((q₁ ^ 3 : ℕ) : ℚ)⁻¹) (fun _ : Fin 1 ↦ (1 : ℚ) / (q₂ : ℚ) ^ 3)) Poly ≠ 0 →
        let v₁ := (q₁ ^ 2 + q₁ + 1).factorization P.p
        let v₂ := (q₂ ^ 2 + q₂ + 1).factorization P.p
        (P.p : ℝ) ^ (v₁ + v₂ - 1) < (C / 2) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * η) := by
  obtain ⟨Poly, C, hPoly, hC, hbound⟩ := hJ2 η hη
  refine ⟨Poly, C, hPoly, hC, fun {n} hodd P q₁ q₂ hq₁ hq₂ _ hq₁_dvd hq₂_dvd hne_poly ↦ ?_⟩
  intro v₁ v₂
  obtain ⟨hq₁_p, hq₁_o, hq₁3, _, _, _, hv₁1⟩ := sqfreeS_mem_props_lbzpiw hodd P hq₁
  obtain ⟨hq₂_p, hq₂_o, hq₂3, _, _, _, hv₂1⟩ := sqfreeS_mem_props_lbzpiw hodd P hq₂
  have hq₁1 : q₁ - 1 = 2 * ((q₁ - 1) / 2) := by obtain ⟨t, ht⟩ := hq₁_o; omega
  have hq₂1 : q₂ - 1 = 2 * ((q₂ - 1) / 2) := by obtain ⟨t, ht⟩ := hq₂_o; omega
  set t₁ := lockBCofactor P q₁; set t₂ := lockBCofactor P q₂
  have ht₁_eq : P.p ^ v₁ * t₁ = q₁ ^ 2 + q₁ + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  have ht₂_eq : P.p ^ v₂ * t₂ = q₂ ^ 2 + q₂ + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  obtain ⟨t₁', ht₁'⟩ := hq₂_dvd; obtain ⟨t₂', ht₂'⟩ := hq₁_dvd
  have ht₁'_pos : 0 < t₁' := Nat.pos_of_ne_zero fun h0 ↦ by rw [ht₁', h0, mul_zero, mul_zero] at ht₁_eq; omega
  have ht₂'_pos : 0 < t₂' := Nat.pos_of_ne_zero fun h0 ↦ by rw [ht₂', h0, mul_zero, mul_zero] at ht₂_eq; omega
  let a : Fin 2 → ℕ := fun _ ↦ 1
  let b : Fin 2 → ℕ := Fin.cons ((q₁ - 1) * (q₁ ^ 2 + q₁ + 1)) (fun _ ↦ (q₂ - 1) * (q₂ ^ 2 + q₂ + 1))
  let c : Fin 2 → ℕ := Fin.cons (q₁ ^ 3) (fun _ ↦ q₂ ^ 3)
  have habc : ∀ idx, a idx + b idx = c idx := fun idx ↦
    Fin.cases (by simpa only [a, b, c, Fin.cons_zero, sigma_sq_eq_phi3_lbzpiw hq₁_p] using
        one_add_pred_mul_sigma_one_prime_pow hq₁_p 2)
      (fun _ ↦ by simpa only [a, b, c, Fin.cons_succ, sigma_sq_eq_phi3_lbzpiw hq₂_p] using
        one_add_pred_mul_sigma_one_prime_pow hq₂_p 2) idx
  have hpt : (fun idx : Fin 2 ↦ (a idx : ℚ) / (c idx : ℚ)) =
      Fin.cons (((q₁ ^ 3 : ℕ) : ℚ)⁻¹) (fun _ : Fin 1 ↦ (1 : ℚ) / (q₂ : ℚ) ^ 3) := by
    funext idx; refine Fin.cases ?_ (fun j ↦ ?_) idx
    · simp only [a, c, Fin.cons_zero, Nat.cast_one, one_div]
    · simp only [a, c, Fin.cons_succ, Nat.cast_one, Nat.cast_pow]
  have hb_pos : ∀ idx, 0 < b idx := fun idx ↦ by
    refine Fin.cases ?_ (fun _ ↦ ?_) idx
    · dsimp only [b]; rw [Fin.cons_zero]; exact Nat.mul_pos (by omega) (by positivity)
    · dsimp only [b]; rw [Fin.cons_succ]; exact Nat.mul_pos (by omega) (by positivity)
  have hJ_ineq := hbound a b c (fun _ ↦ Nat.zero_lt_one) hb_pos habc
    (fun _ ↦ Nat.coprime_one_left _) (hpt ▸ hne_poly)
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hJ_ineq
  dsimp only [a, b, c] at hJ_ineq
  have h1s : ((⟨0, Nat.zero_lt_one⟩ : Fin 1).succ : Fin 2) = 1 := rfl
  simp only [Fin.cons_zero, ← h1s, Fin.cons_succ] at hJ_ineq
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
    have h2M : 2 ∣ M := ⟨((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₁ * q₂ * t₁' * t₂', by dsimp only [M]; ring⟩
    have hpM : P.p ∣ M := ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * q₁ * q₂ * t₁' * t₂', by dsimp only [M]; ring⟩
    have hq₁M : q₁ ∣ M := ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₂ * t₁' * t₂', by dsimp only [M]; ring⟩
    have hq₂M : q₂ ∣ M := ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₁ * t₁' * t₂', by dsimp only [M]; ring⟩
    rcases hrp.dvd_mul.mp hrd with h0 | h1
    · rcases hrp.dvd_mul.mp h0 with h0b | h0c
      · rcases hrp.dvd_mul.mp h0b with hq1 | hphi
        · rw [hq₁1] at hq1
          rcases hrp.dvd_mul.mp hq1 with h2 | hh
          · exact dvd_trans h2 h2M
          · exact dvd_trans hh ⟨2 * ((q₂ - 1) / 2) * P.p * q₁ * q₂ * t₁' * t₂', by dsimp only [M]; ring⟩
        · rw [← ht₁_eq, ht₁'] at hphi
          rcases hrp.dvd_mul.mp hphi with hpv | hqt
          · exact dvd_trans (hrp.dvd_of_dvd_pow hpv) hpM
          · rcases hrp.dvd_mul.mp hqt with hq₂d | ht'
            · exact dvd_trans hq₂d hq₂M
            · exact dvd_trans ht' ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₁ * q₂ * t₂', by dsimp only [M]; ring⟩
      · exact dvd_trans (hrp.dvd_of_dvd_pow h0c) hq₁M
    · rcases hrp.dvd_mul.mp h1 with h1b | h1c
      · rcases hrp.dvd_mul.mp h1b with hq1 | hphi
        · rw [hq₂1] at hq1
          rcases hrp.dvd_mul.mp hq1 with h2 | hh
          · exact dvd_trans h2 h2M
          · exact dvd_trans hh ⟨2 * ((q₁ - 1) / 2) * P.p * q₁ * q₂ * t₁' * t₂', by dsimp only [M]; ring⟩
        · rw [← ht₂_eq, ht₂'] at hphi
          rcases hrp.dvd_mul.mp hphi with hpv | hqt
          · exact dvd_trans (hrp.dvd_of_dvd_pow hpv) hpM
          · rcases hrp.dvd_mul.mp hqt with hq₁d | ht'
            · exact dvd_trans hq₁d hq₁M
            · exact dvd_trans ht' ⟨2 * ((q₁ - 1) / 2) * ((q₂ - 1) / 2) * P.p * q₁ * q₂ * t₁', by dsimp only [M]; ring⟩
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
    have hb₁_lt : (q₁ - 1) * (q₁ ^ 2 + q₁ + 1) < q₁ ^ 3 := by
      have h0 := habc 0; dsimp only [a, b, c] at h0; rw [Fin.cons_zero, Fin.cons_zero] at h0; omega
    have hb₂_lt : (q₂ - 1) * (q₂ ^ 2 + q₂ + 1) < q₂ ^ 3 := by
      have h1 := habc 1; dsimp only [a, b, c] at h1; rw [← h1s, Fin.cons_succ, Fin.cons_succ] at h1; omega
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
  have h2p_lt : 2 * (P.p : ℝ) ^ (v₁ + v₂ - 1) < C * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * η) := by
    refine lt_of_mul_lt_mul_right (a := X ^ (1 - η)) ?_ (Real.rpow_pos_of_pos hX_pos (1 - η)).le
    have hR_real : 2 * (R_joint : ℝ) * (P.p : ℝ) ^ (v₁ + v₂ - 1) < X := by
      dsimp only [X]; exact_mod_cast h2R_lt
    have hX_split : X = X ^ (1 - η) * X ^ η := by
      rw [← Real.rpow_add hX_pos]; ring_nf; exact (Real.rpow_one X).symm
    have hX_eta : X ^ η = ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * η) := by
      dsimp only [X]; rw [← Real.rpow_natCast ((q₁ * q₂ : ℕ) : ℝ) 3, ← Real.rpow_mul (by positivity)]; norm_num
    calc 2 * (P.p : ℝ) ^ (v₁ + v₂ - 1) * X ^ (1 - η)
        ≤ 2 * (P.p : ℝ) ^ (v₁ + v₂ - 1) * (C * (R_joint : ℝ)) := mul_le_mul_of_nonneg_left hJ_X (by positivity)
      _ = C * (2 * (R_joint : ℝ) * (P.p : ℝ) ^ (v₁ + v₂ - 1)) := by ring
      _ < C * X := mul_lt_mul_of_pos_left hR_real hC
      _ = C * (X ^ (1 - η) * X ^ η) := by rw [← hX_split]
      _ = (C * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * η)) * X ^ (1 - η) := by rw [hX_eta]; ring
  linarith

private theorem valuation_preimage_le_image_abc_lbzpiw (K : ℝ → ℝ)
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
  obtain ⟨L_N, hLN1, hmaster⟩ := master_Q_lower_and_upper_of_record_abc_lbzpiw K hABC hN1
  refine ⟨L_N, hLN1, fun {n} hodd P hα5 U W hU hW hpre ↦ ?_⟩
  have hp5 := p_ge_five_lbzpiw P
  set V := eulerPreimagesValSum P (eulerPreimagesSqfreeS P)
  set V_U := eulerPreimagesValSum P U; set V_W := eulerPreimagesValSum P W
  set Q_U := ∏ q ∈ U, q; set Q_W := ∏ q ∈ W, q
  set T_W := ∏ w ∈ W, lockBCofactor P w
  have hTW_pos : 0 < T_W := Finset.prod_pos fun w _ ↦ by
    have hmul : P.p ^ (w ^ 2 + w + 1).factorization P.p * lockBCofactor P w = w ^ 2 + w + 1 :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hQU_le_TW : Q_U ≤ T_W := Nat.le_of_dvd hTW_pos
    (prod_primes_dvd_of_dvd_lbzpiw U (fun u hu ↦ (sqfreeS_mem_props_lbzpiw hodd P (hU hu)).1)
      fun u hu ↦ by
        obtain ⟨w, hw, huw⟩ := hpre u hu
        exact dvd_trans huw (Finset.dvd_prod_of_mem (fun x ↦ lockBCofactor P x) hw))
  obtain ⟨hQW_eq, hW_prod, _, _⟩ := sqfreeS_val_sum_eq_lbzpiw P W hW
  have hmir := (eulerPreimages_product_miracle_pure_nat P W
    (Finset.Subset.trans hW (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)))).1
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
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_le)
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
        = (P.p : ℝ) ^ ((N + 1) * V_U) * ((P.p : ℝ) ^ ((N + 1) * V_W) * (P.p : ℝ) ^ ((N + 1) * V * 2)) := by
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

/-- **Theorem B4 (`lockB_good_twocycles_zero_poly_annihilation_k2`, `EffectiveABC` + `JointRadicalBoundAt 2` ONLY, ZERO `Poly`)**:
For every `ε > 0`, there exist `D₂, P₂, α₀, B : ℕ` (`5 ≤ α₀`) such that for every Lock B OPN
(`P.m < P.p ^ P.α`, `α₀ ≤ P.α`, `B ≤ n`, `P₂ < P.p`), there exists a bad-edge set
`E_bad2 ⊆ S₁ ×ˢ S₁` of max in-degree `≤ D₂` and max out-degree `≤ D₂` such that the good 2-cycle
locus `S_cyc2_good := S₁.filter (fun q ↦ ∃ r ∈ S₁, r ≠ q ∧ q ∣ t_r ∧ r ∣ t_q ∧ (q, r) ∉ E_bad2)`
satisfies `(eulerPreimagesValSum P S_cyc2_good : ℝ) < ε * (P.α : ℝ)`. -/
theorem lockB_good_twocycles_zero_poly_annihilation_k2
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hJ2 : JointRadicalBoundAt 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D₂ P₂ α₀ B : ℕ, 5 ≤ α₀ ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n → P₂ < P.p →
        let S1 := eulerPreimagesSqfreeS P
        ∃ E_bad2 : Finset (ℕ × ℕ),
          E_bad2 ⊆ S1 ×ˢ S1 ∧
          (∀ w ∈ S1, (S1.filter (fun r ↦ (r, w) ∈ E_bad2)).card ≤ D₂) ∧
          (∀ r ∈ S1, (S1.filter (fun w ↦ (r, w) ∈ E_bad2)).card ≤ D₂) ∧
          (eulerPreimagesValSum P
            (S1.filter (fun q ↦ ∃ r ∈ S1,
              r ≠ q ∧ q ∣ lockBCofactor P r ∧ r ∣ lockBCofactor P q ∧ (q, r) ∉ E_bad2)) : ℝ) <
            ε * (P.α : ℝ) := by
  classical
  set S : ℕ := Nat.ceil (48 / ε) + 1
  set R : ℕ := Nat.ceil (8 / ε) + 1
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  set η : ℝ := 1 / (S : ℝ)
  obtain ⟨Poly₂, C₂, hPoly₂, _, h2cyc⟩ := k2_two_cycle_jrb_at2_lbzpiw hJ2 (η := η) (by positivity)
  obtain ⟨X₀, hX₀⟩ := mvPolynomial_eval_first_inv_ne_zero_of_gt 1 Poly₂ hPoly₂
  set C₂' : ℝ := max 1 (C₂ / 2)
  obtain ⟨α₁, hα₁5, hconst⟩ := const_pow_card_le_p_pow_alpha_lbzpiw (le_max_left 1 (C₂ / 2)) hR1
  set N : ℕ := Nat.ceil (32 / ε) + 4
  have hN1 : 1 ≤ N := by omega
  obtain ⟨L_N, _, hpre_abc⟩ := valuation_preimage_le_image_abc_lbzpiw K hABC hN1
  obtain ⟨B_hdom, _, hhdom⟩ :=
    lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC (ε := ε / 16) (by positivity)
  set α_lin : ℕ := Nat.ceil (128 / ε) + 1
  set α_sqrt : ℕ := Nat.ceil (2304 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 / ε ^ 2) + 1
  set α₀ : ℕ := max α₁ (max α_lin α_sqrt)
  set B : ℕ := Nat.ceil B_hdom + 1
  have hα₀5 : 5 ≤ α₀ := le_trans hα₁5 (le_max_left _ _)
  refine ⟨Poly₂.totalDegree, X₀ ^ 2 + X₀ + 1, α₀, B, hα₀5,
    fun n hodd P hm_lt hα_ge hBn hp_gt ↦ ?_⟩
  have hα5 : 5 ≤ P.α := le_trans hα₀5 hα_ge
  intro S1
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  let E_bad2 : Finset (ℕ × ℕ) :=
    (S1 ×ˢ S1).filter (fun e ↦
      e.1 ≠ e.2 ∧ e.1 ∣ lockBCofactor P e.2 ∧ e.2 ∣ lockBCofactor P e.1 ∧
      ¬ ((P.p : ℝ) ^ (v e.1 + v e.2 - 1) ≤ C₂' * ((e.1 * e.2 : ℕ) : ℝ) ^ (3 * η)))
  have hE2_sub : E_bad2 ⊆ S1 ×ˢ S1 := Finset.filter_subset _ _
  have hE2_symm : ∀ a b : ℕ, (a, b) ∈ E_bad2 ↔ (b, a) ∈ E_bad2 := by
    intro a b
    simp only [E_bad2, Finset.mem_filter, Finset.mem_product]
    constructor <;> rintro ⟨⟨ha, hb⟩, hne, hab, hba, hviol⟩
    · refine ⟨⟨hb, ha⟩, hne.symm, hba, hab, ?_⟩
      rwa [add_comm (v b) (v a), mul_comm b a]
    · refine ⟨⟨hb, ha⟩, hne.symm, hba, hab, ?_⟩
      rwa [add_comm (v a) (v b), mul_comm a b]
  have hout_deg : ∀ r ∈ S1, (S1.filter (fun w ↦ (r, w) ∈ E_bad2)).card ≤ Poly₂.totalDegree := by
    intro r hrS
    have hrp_dvd := (sqfreeS_mem_props_lbzpiw hodd P hrS).2.2.2.2.2.1
    have hX₀_lt : X₀ < r ^ 3 := lt_of_lt_of_le
      (gt_of_phi3_gt_lbzpiw (lt_of_lt_of_le hp_gt (Nat.le_of_dvd (by positivity) hrp_dvd)))
      (Nat.le_self_pow (by decide : 3 ≠ 0) r)
    obtain ⟨hPr_ne0, hPr_deg⟩ := hX₀ (r ^ 3) hX₀_lt
    let S_out := S1.filter (fun w ↦ (r, w) ∈ E_bad2)
    have hpr_out : ∀ w ∈ S_out, w.Prime := fun w hw ↦ (sqfreeS_mem_props_lbzpiw hodd P (Finset.mem_filter.mp hw).1).1
    refine (card_le_totalDegree_of_aeval_zero_lbzpiw hPr_ne0
      (inv_cube_injOn_primes_lbzpiw S_out hpr_out) fun w hw ↦ ?_).trans hPr_deg
    rw [mvPolyEvalFirst_aeval]
    obtain ⟨hwS, hmem_bad⟩ := Finset.mem_filter.mp hw
    obtain ⟨_, hne, hrw, hwr, hviol⟩ := Finset.mem_filter.mp hmem_bad
    by_contra hne0
    have hbound := h2cyc hodd P r w hrS hwS hne hrw hwr hne0
    exact hviol (le_trans hbound.le (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)))
  have hin_deg : ∀ w ∈ S1, (S1.filter (fun r ↦ (r, w) ∈ E_bad2)).card ≤ Poly₂.totalDegree := by
    intro w hwS
    have heq : S1.filter (fun r ↦ (r, w) ∈ E_bad2) = S1.filter (fun r ↦ (w, r) ∈ E_bad2) := by
      ext r; simp only [Finset.mem_filter, hE2_symm]
    rw [heq]; exact hout_deg w hwS
  -- Annihilation of `S_cyc2_good`: maximal good 2-cycle matching `U` + complement `I`
  set S_cyc2_good := S1.filter (fun q ↦ ∃ r ∈ S1,
    r ≠ q ∧ q ∣ lockBCofactor P r ∧ r ∣ lockBCofactor P q ∧ (q, r) ∉ E_bad2)
  have hScyc_sub : S_cyc2_good ⊆ S1 := Finset.filter_subset _ _
  let Good : Finset ℕ → Prop := fun U ↦ U ⊆ S_cyc2_good ∧
    ∃ g : ℕ → ℕ, ∀ q ∈ U, g q ∈ U ∧ g (g q) = q ∧ g q ≠ q ∧
      q ∣ lockBCofactor P (g q) ∧ (q, g q) ∉ E_bad2
  set S_good := S_cyc2_good.powerset.filter Good
  have hne_good : S_good.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _,
      ⟨id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩⟩
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image S_good Finset.card hne_good
  obtain ⟨hU_sub_cyc, g, hg⟩ := (Finset.mem_filter.mp hU_mem).2
  have hU_sub : U ⊆ S1 := Finset.Subset.trans hU_sub_cyc hScyc_sub
  set I := S_cyc2_good \ U
  have hI_sub : I ⊆ S1 := Finset.Subset.trans Finset.sdiff_subset hScyc_sub
  have hI_pre : ∀ q ∈ I, ∃ r ∈ U, q ∣ lockBCofactor P r := by
    intro q hq
    obtain ⟨hq_cyc, hq_notU⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqS1, r, hrS1, hrne, hqr, hrq, hqr_good⟩ := Finset.mem_filter.mp hq_cyc
    have hrq_good : (r, q) ∉ E_bad2 := fun h ↦ hqr_good ((hE2_symm q r).mpr h)
    have hr_cyc : r ∈ S_cyc2_good :=
      Finset.mem_filter.mpr ⟨hrS1, ⟨q, hqS1, hrne.symm, hrq, hqr, hrq_good⟩⟩
    by_cases hrU : r ∈ U
    · exact ⟨r, hrU, hqr⟩
    · exfalso
      set U' := insert q (insert r U)
      let g' : ℕ → ℕ := fun x ↦ if x = q then r else if x = r then q else g x
      have hU'_good : Good U' := by
        refine ⟨Finset.insert_subset hq_cyc (Finset.insert_subset hr_cyc hU_sub_cyc), g', fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · dsimp only [g', U']; simp only [↓reduceIte, hrne]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self r U), trivial, hrne, hqr, hqr_good⟩
        · rcases Finset.mem_insert.mp hx1 with rfl | hxU
          · dsimp only [g', U']; simp only [hrne, ↓reduceIte]
            exact ⟨Finset.mem_insert_self q _, trivial, hrne.symm, hrq, hrq_good⟩
          · have hxq : x ≠ q := fun h ↦ hq_notU (h ▸ hxU)
            have hxr : x ≠ r := fun h ↦ hrU (h ▸ hxU)
            have hgxU : g x ∈ U := (hg x hxU).1
            have hgxq : g x ≠ q := fun h ↦ hq_notU (h ▸ hgxU)
            have hgxr : g x ≠ r := fun h ↦ hrU (h ▸ hgxU)
            dsimp only [g', U']; simp only [hxq, hxr, hgxq, hgxr, ↓reduceIte]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hgxU),
              (hg x hxU).2.1, (hg x hxU).2.2.1, (hg x hxU).2.2.2.1, (hg x hxU).2.2.2.2⟩
      have hcard_lt : U.card < U'.card := by
        have hq_not_rU : q ∉ insert r U := by simp only [Finset.mem_insert, not_or]; exact ⟨hrne.symm, hq_notU⟩
        rw [Finset.card_insert_of_notMem hq_not_rU, Finset.card_insert_of_notMem hrU]; omega
      have hle := hU_max U' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU'_good.1, hU'_good⟩)
      omega
  -- Step 1: Bound `V(U) < (ε / 4) * P.α` from the good involution `g` on `U`
  have hVU_lt : (eulerPreimagesValSum P U : ℝ) < (ε / 4) * (P.α : ℝ) := by
    set V_U := eulerPreimagesValSum P U
    have hVU_eq : V_U = ∑ q ∈ U, v q := (sqfreeS_val_sum_eq_lbzpiw P U hU_sub).2.2.1
    have hg_bij_sum : ∑ q ∈ U, v (g q) = ∑ q ∈ U, v q :=
      Finset.sum_bij (fun q _ ↦ g q) (fun q hq ↦ (hg q hq).1)
        (fun a ha b hb hab ↦ by rw [← (hg a ha).2.1, ← (hg b hb).2.1, hab])
        (fun b hb ↦ ⟨g b, (hg b hb).1, (hg b hb).2.1⟩) (fun _ _ ↦ rfl)
    have hg_bij_prod : ∏ q ∈ U, g q = ∏ q ∈ U, q :=
      Finset.prod_bij (fun q _ ↦ g q) (fun q hq ↦ (hg q hq).1)
        (fun a ha b hb hab ↦ by rw [← (hg a ha).2.1, ← (hg b hb).2.1, hab])
        (fun b hb ↦ ⟨g b, (hg b hb).1, (hg b hb).2.1⟩) (fun _ _ ↦ rfl)
    have hterm : ∀ q ∈ U, (P.p : ℝ) ^ (v q + v (g q) - 1) ≤
        C₂' * ((q * g q : ℕ) : ℝ) ^ (3 * η) := fun q hq ↦ by
      have hg_dvd_q : g q ∣ lockBCofactor P q := by
        have h := (hg (g q) (hg q hq).1).2.2.2.1; rwa [(hg q hq).2.1] at h
      by_contra hnot
      exact (hg q hq).2.2.2.2 (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hU_sub hq, hU_sub (hg q hq).1⟩,
          (hg q hq).2.2.1.symm, (hg q hq).2.2.2.1, hg_dvd_q, hnot⟩)
    have hprod := Finset.prod_le_prod₀ (fun q _ ↦ by positivity) hterm
    have hL_ge : (P.p : ℝ) ^ V_U ≤ ∏ q ∈ U, (P.p : ℝ) ^ (v q + v (g q) - 1) := by
      rw [Finset.prod_pow_eq_pow_sum]
      have hexp_ge : V_U ≤ ∑ q ∈ U, (v q + v (g q) - 1) := by
        have hcard_le : U.card ≤ V_U := by
          rw [hVU_eq]
          calc U.card = ∑ _q ∈ U, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ q ∈ U, v q := Finset.sum_le_sum fun q hq ↦ (sqfreeS_mem_props_lbzpiw hodd P (hU_sub hq)).2.2.2.2.2.2
        have hadd : (∑ q ∈ U, (v q + v (g q) - 1)) + U.card = 2 * V_U := by
          calc (∑ q ∈ U, (v q + v (g q) - 1)) + U.card
              = ∑ q ∈ U, ((v q + v (g q) - 1) + 1) := by
                  rw [show U.card = ∑ _q ∈ U, 1 by simp only [Finset.sum_const, smul_eq_mul, mul_one],
                    ← Finset.sum_add_distrib]
            _ = ∑ q ∈ U, (v q + v (g q)) := Finset.sum_congr rfl fun q hq ↦
                  Nat.sub_add_cancel (by
                    have h1 : 1 ≤ v q := (sqfreeS_mem_props_lbzpiw hodd P (hU_sub hq)).2.2.2.2.2.2; omega)
            _ = (∑ q ∈ U, v q) + (∑ q ∈ U, v (g q)) := Finset.sum_add_distrib
            _ = 2 * V_U := by rw [hg_bij_sum, ← hVU_eq]; ring
        omega
      exact pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_le) hexp_ge
    have hR_eq : ∏ q ∈ U, (C₂' * ((q * g q : ℕ) : ℝ) ^ (3 * η)) =
        C₂' ^ U.card * (((∏ q ∈ U, q) ^ 2 : ℕ) : ℝ) ^ (3 * η) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        ← finset_prod_rpow_lbzpiw U (fun q ↦ ((q * g q : ℕ) : ℝ)) _ (fun _ _ ↦ by positivity),
        ← Nat.cast_prod, Finset.prod_mul_distrib, hg_bij_prod, ← sq]
    rw [hR_eq] at hprod
    have hpowRS := pow_le_pow_left₀ (by positivity) (le_trans hL_ge hprod) (R * S)
    rw [← pow_mul, mul_pow, pow_mul (C₂' ^ U.card) R S] at hpowRS
    have hQU_le : (∏ q ∈ U, q) ≤ P.p ^ P.α := le_trans
      (Nat.le_of_dvd (Finset.prod_pos fun q hq ↦ (sqfreeS_mem_props_lbzpiw hodd P hq).1.pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ hU_sub))
      (sqfreeS_prod_lt_p_pow_alpha_lbzpiw hodd P hα5).le
    have hQU_rpow : ((((∏ q ∈ U, q) ^ 2 : ℕ) : ℝ) ^ (3 * η)) ^ (R * S) ≤ (P.p : ℝ) ^ (6 * R * P.α) := by
      rw [← Real.rpow_natCast (_ ^ (3 * η)) (R * S), ← Real.rpow_mul (by positivity)]
      have hexp : 3 * η * ((R * S : ℕ) : ℝ) = ((3 * R : ℕ) : ℝ) := by
        have hS_ne : (S : ℝ) ≠ 0 := by positivity
        dsimp only [η]; push_cast; field_simp
      rw [hexp, Real.rpow_natCast, Nat.cast_pow, ← pow_mul, show 2 * (3 * R) = 6 * R by ring]
      calc ((∏ q ∈ U, q : ℕ) : ℝ) ^ (6 * R)
          ≤ ((P.p : ℝ) ^ P.α) ^ (6 * R) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hQU_le) _
        _ = (P.p : ℝ) ^ (6 * R * P.α) := by rw [← pow_mul, mul_comm]
    have hC_RS : ((C₂' ^ U.card) ^ R) ^ S ≤ (P.p : ℝ) ^ (S * P.α) := by
      calc ((C₂' ^ U.card) ^ R) ^ S ≤ ((P.p : ℝ) ^ P.α) ^ S :=
            pow_le_pow_left₀ (by positivity) (hconst hodd P (le_trans (le_max_left _ _) hα_ge) U hU_sub).1 S
        _ = (P.p : ℝ) ^ (S * P.α) := by rw [← pow_mul, mul_comm]
    have hp_RS : (P.p : ℝ) ^ (V_U * (R * S)) ≤ (P.p : ℝ) ^ ((S + 6 * R) * P.α) := calc
      (P.p : ℝ) ^ (V_U * (R * S)) ≤ ((C₂' ^ U.card) ^ R) ^ S *
          ((((∏ q ∈ U, q) ^ 2 : ℕ) : ℝ) ^ (3 * η)) ^ (R * S) := hpowRS
      _ ≤ (P.p : ℝ) ^ (S * P.α) * (P.p : ℝ) ^ (6 * R * P.α) :=
          mul_le_mul hC_RS hQU_rpow (by positivity) (by positivity)
      _ = (P.p : ℝ) ^ ((S + 6 * R) * P.α) := by rw [← pow_add, ← add_mul]
    have hnat : V_U * (R * S) ≤ (S + 6 * R) * P.α :=
      (Nat.pow_le_pow_iff_right P.hp_prime.one_lt).mp
        ((Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow, Nat.cast_pow]; exact hp_RS))
    have hR_gt : 8 / ε < (R : ℝ) := by
      have : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      dsimp only [R]; push_cast; linarith
    have hS_gt : 48 / ε < (S : ℝ) := by
      have : 48 / ε ≤ (Nat.ceil (48 / ε) : ℝ) := Nat.le_ceil _
      dsimp only [S]; push_cast; linarith
    have h8R : 8 < (R : ℝ) * ε := (div_lt_iff₀ hε).mp hR_gt
    have h48S : 48 < (S : ℝ) * ε := (div_lt_iff₀ hε).mp hS_gt
    have hstrict : ((S + 6 * R : ℕ) : ℝ) < (ε / 4) * ((R * S : ℕ) : ℝ) := by
      push_cast
      have h1 : (S : ℝ) < (R : ℝ) * (S : ℝ) * (ε / 8) := by
        have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
        nlinarith
      have h2 : 6 * (R : ℝ) < (R : ℝ) * (S : ℝ) * (ε / 8) := by
        have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
        nlinarith
      linarith
    have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (show 0 < P.α by omega)
    have hRS_pos : (0 : ℝ) < ((R * S : ℕ) : ℝ) := by positivity
    have hreal_nat : (V_U : ℝ) * ((R * S : ℕ) : ℝ) ≤ ((S + 6 * R : ℕ) : ℝ) * (P.α : ℝ) := by
      exact_mod_cast hnat
    have hmul_lt : (V_U : ℝ) * ((R * S : ℕ) : ℝ) < ((ε / 4) * (P.α : ℝ)) * ((R * S : ℕ) : ℝ) := calc
      (V_U : ℝ) * ((R * S : ℕ) : ℝ) ≤ ((S + 6 * R : ℕ) : ℝ) * (P.α : ℝ) := hreal_nat
      _ < ((ε / 4) * ((R * S : ℕ) : ℝ)) * (P.α : ℝ) := mul_lt_mul_of_pos_right hstrict hα_pos
      _ = ((ε / 4) * (P.α : ℝ)) * ((R * S : ℕ) : ℝ) := by ring
    exact lt_of_mul_lt_mul_right hmul_lt hRS_pos.le
  -- Step 2: Bound `V(I) < (3 * ε / 4) * P.α` via `valuation_preimage_le_image_abc_lbzpiw`
  obtain ⟨T, hT_sq, hpre_nat⟩ := hpre_abc hodd P hα5 I U hI_sub hU_sub hI_pre
  have hBhdom_le : B_hdom ≤ (n : ℝ) := by
    have h1 : B_hdom ≤ (Nat.ceil B_hdom : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil B_hdom + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hBn
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hV_dom := (hhdom n P hα5 hm_lt hBhdom_le).2
  have hα_pos : (0 : ℝ) < (P.α : ℝ) := by exact_mod_cast (show 0 < P.α by omega)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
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
    have h2 : 16 * ((N + 1 : ℕ) : ℝ) < (ε / 8) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
      have hα_gt : 128 / ε < (P.α : ℝ) := by
        have h1' : 128 / ε ≤ (Nat.ceil (128 / ε) : ℝ) := Nat.le_ceil _
        have h2' : α_lin ≤ P.α := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hα_ge
        have h3' : (α_lin : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2'
        dsimp only [α_lin] at h3'; rw [Nat.cast_add, Nat.cast_one] at h3'; linarith
      have h128 : 128 < ε * (P.α : ℝ) := by linarith [(div_lt_iff₀ hε).mp hα_gt]
      nlinarith
    have h3 : ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) < (ε / 8) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) := by
      have hα_gt : 2304 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 / ε ^ 2 < (P.α : ℝ) := by
        have h1' : 2304 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 / ε ^ 2 ≤ (Nat.ceil _ : ℝ) := Nat.le_ceil _
        have h2' : α_sqrt ≤ P.α := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hα_ge
        have h3' : (α_sqrt : ℝ) ≤ (P.α : ℝ) := Nat.cast_le.mpr h2'
        dsimp only [α_sqrt] at h3'; rw [Nat.cast_add, Nat.cast_one] at h3'; linarith
      have hsq : (((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ)) ^ 2 < ((ε / 8) * (P.α : ℝ)) ^ 2 := by
        have hT_r : (T : ℝ) ^ 2 ≤ 36 * (P.α : ℝ) := by exact_mod_cast hT_sq
        have hmul : 2304 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 < (P.α : ℝ) * ε ^ 2 :=
          (div_lt_iff₀ (by positivity)).mp hα_gt
        have h36 : 36 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2 < (ε / 8) ^ 2 * (P.α : ℝ) := by linarith
        calc (((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ)) ^ 2
            = ((N + 1 + L_N : ℕ) : ℝ) ^ 2 * (T : ℝ) ^ 2 := by ring
          _ ≤ ((N + 1 + L_N : ℕ) : ℝ) ^ 2 * (36 * (P.α : ℝ)) :=
              mul_le_mul_of_nonneg_left hT_r (by positivity)
          _ = (36 * ((N + 1 + L_N : ℕ) : ℝ) ^ 2) * (P.α : ℝ) := by ring
          _ < ((ε / 8) ^ 2 * (P.α : ℝ)) * (P.α : ℝ) := mul_lt_mul_of_pos_right h36 hα_pos
          _ = ((ε / 8) * (P.α : ℝ)) ^ 2 := by ring
      have hlt' : ((N + 1 + L_N : ℕ) : ℝ) * (T : ℝ) < (ε / 8) * (P.α : ℝ) :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have h1_le_N1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
      nlinarith [mul_pos hε hα_pos]
    have hV_diff : 2 * ((N + 3 : ℕ) : ℝ) * (P.α : ℝ) - 2 * ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P S1 : ℝ) ≤
        4 * (P.α : ℝ) + (ε / 8) * ((N + 1 : ℕ) : ℝ) * (P.α : ℝ) + 14 * ((N + 1 : ℕ) : ℝ) := by
      have hsub : (P.α : ℝ) - (eulerPreimagesValSum P S1 : ℝ) ≤ (ε / 16) * (P.α : ℝ) + 7 := by linarith
      have hm := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ))
      push_cast at hm ⊢; linarith
    have hN3_le : ((N + 3 : ℕ) : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N + 3 ≤ 2 * (N + 1) by omega)
    have hVI_mul : ((N + 1 : ℕ) : ℝ) * (eulerPreimagesValSum P I : ℝ) <
        ((N + 1 : ℕ) : ℝ) * ((3 * ε / 4) * (P.α : ℝ)) := by
      have hVU_mul := mul_lt_mul_of_pos_left hVU_lt hN1_pos
      linarith
    exact lt_of_mul_lt_mul_left hVI_mul hN1_pos.le
  have hsum_eq : eulerPreimagesValSum P I + eulerPreimagesValSum P U = eulerPreimagesValSum P S_cyc2_good := by
    unfold eulerPreimagesValSum; exact Finset.sum_sdiff hU_sub_cyc
  have hsum_r : (eulerPreimagesValSum P S_cyc2_good : ℝ) =
      (eulerPreimagesValSum P I : ℝ) + (eulerPreimagesValSum P U : ℝ) := by exact_mod_cast hsum_eq.symm
  exact ⟨E_bad2, hE2_sub, hin_deg, hout_deg, by linarith⟩

/-! ### Block 5 (`B5`) — Anti-Spoof & Global Minimal `k = 2`-Star Witness Certificate -/

/-- **Theorem B5 (`descartes_and_p1801_interwall_synergy_filter`, 100% pure `ℕ`)**:
Certifies the anti-spoof filter (`descartesSpoof`, `p = 1801`) together with the global minimal
concrete `k = 2`-star prime witness `(p = 13, w = 1069, r₁ = 3, r₂ = 139)` for `JointRadicalBoundAt 3`. -/
theorem descartes_and_p1801_interwall_synergy_filter :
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
    Nat.Prime 1069 ∧
    Nat.Prime 3 ∧
    Nat.Prime 139 ∧
    1069 ^ 2 + 1069 + 1 = 13 * 3 * 139 * 211 ∧
    3 ^ 2 + 3 + 1 = 13 ∧
    139 ^ 2 + 139 + 1 = 13 * 3 * 499 ∧
    4 * (2 * 3 * 13 * 23 * 89 * 139 * 211 * 499 * 1069) * 13 ^ 2 < 1069 ^ 4 * 3 ^ 3 * 139 ^ 3 ∧
    4 * radical (((1069 - 1) * (1069 ^ 2 + 1069 + 1) * 1069 ^ 3) *
      ((3 - 1) * (3 ^ 2 + 3 + 1) * 3 ^ 3) *
      ((139 - 1) * (139 ^ 2 + 139 + 1) * 139 ^ 3)) * 13 ^ 2 <
      1069 ^ 4 * 3 ^ 3 * 139 ^ 3 := by
  set M : ℕ := 2 * 3 * 13 * 23 * 89 * 139 * 211 * 499 * 1069
  have hrad_le : radical (((1069 - 1) * (1069 ^ 2 + 1069 + 1) * 1069 ^ 3) *
      ((3 - 1) * (3 ^ 2 + 3 + 1) * 3 ^ 3) *
      ((139 - 1) * (139 ^ 2 + 139 + 1) * 139 ^ 3)) ≤ M := by
    have hfac : ((1069 - 1) * (1069 ^ 2 + 1069 + 1) * 1069 ^ 3) *
        ((3 - 1) * (3 ^ 2 + 3 + 1) * 3 ^ 3) *
        ((139 - 1) * (139 ^ 2 + 139 + 1) * 139 ^ 3) =
        2 ^ 4 * 3 ^ 7 * 13 ^ 3 * 23 * 89 * 139 ^ 4 * 211 * 499 * 1069 ^ 3 := by norm_num
    rw [hfac]
    refine radical_le_of_primeFactors_dvd (by positivity) fun q hq ↦ ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp hqd with h1 | h1069
    · rcases hqp.dvd_mul.mp h1 with h2 | h499
      · rcases hqp.dvd_mul.mp h2 with h3 | h211
        · rcases hqp.dvd_mul.mp h3 with h4 | h139
          · rcases hqp.dvd_mul.mp h4 with h5 | h89
            · rcases hqp.dvd_mul.mp h5 with h6 | h23
              · rcases hqp.dvd_mul.mp h6 with h7 | h13
                · rcases hqp.dvd_mul.mp h7 with h2p | h3p
                  · exact dvd_trans (hqp.dvd_of_dvd_pow h2p) ⟨3 * 13 * 23 * 89 * 139 * 211 * 499 * 1069, by dsimp only [M]; ring⟩
                  · exact dvd_trans (hqp.dvd_of_dvd_pow h3p) ⟨2 * 13 * 23 * 89 * 139 * 211 * 499 * 1069, by dsimp only [M]; ring⟩
                · exact dvd_trans (hqp.dvd_of_dvd_pow h13) ⟨2 * 3 * 23 * 89 * 139 * 211 * 499 * 1069, by dsimp only [M]; ring⟩
              · exact dvd_trans h23 ⟨2 * 3 * 13 * 89 * 139 * 211 * 499 * 1069, by dsimp only [M]; ring⟩
            · exact dvd_trans h89 ⟨2 * 3 * 13 * 23 * 139 * 211 * 499 * 1069, by dsimp only [M]; ring⟩
          · exact dvd_trans (hqp.dvd_of_dvd_pow h139) ⟨2 * 3 * 13 * 23 * 89 * 211 * 499 * 1069, by dsimp only [M]; ring⟩
        · exact dvd_trans h211 ⟨2 * 3 * 13 * 23 * 89 * 139 * 499 * 1069, by dsimp only [M]; ring⟩
      · exact dvd_trans h499 ⟨2 * 3 * 13 * 23 * 89 * 139 * 211 * 1069, by dsimp only [M]; ring⟩
    · exact dvd_trans (hqp.dvd_of_dvd_pow h1069) ⟨2 * 3 * 13 * 23 * 89 * 139 * 211 * 499, by dsimp only [M]; ring⟩
  have hM_lt : 4 * M * 13 ^ 2 < 1069 ^ 4 * 3 ^ 3 * 139 ^ 3 := by dsimp only [M]; norm_num
  have hrad_lt : 4 * radical (((1069 - 1) * (1069 ^ 2 + 1069 + 1) * 1069 ^ 3) *
      ((3 - 1) * (3 ^ 2 + 3 + 1) * 3 ^ 3) *
      ((139 - 1) * (139 ^ 2 + 139 + 1) * 139 ^ 3)) * 13 ^ 2 < 1069 ^ 4 * 3 ^ 3 * 139 ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hrad_le)) hM_lt
  exact ⟨descartesSpoof_isSpoofPerfect, by decide, by decide, by norm_num,
    descartesSpoof_true_radical_eq_and_not_perfect.2,
    by norm_num, by decide, by decide,
    by norm_num, by decide, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, hM_lt, hrad_lt⟩

end Strategy.Proofs
