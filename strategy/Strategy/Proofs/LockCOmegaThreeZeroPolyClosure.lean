module

public import Assumptions.ExternalConjectures
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockCMinimalExceptionDim3
public import Strategy.Proofs.RadicalAndSpoof

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCEoThreeQmaxTight
import Strategy.Proofs.LockCOmegaThreeEoFourComplete
import Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2
import Strategy.Proofs.SmallEulerPowerBounds

/-!
# Lock C (`P.α = 1`, `ω(d) = 3`) — Zero-`Poly` Closures, Belyi–Granville Annihilation, and Wall-2 Geometry

Formalizes in Lean `v4.37.0` + Mathlib `v4.37.0` (complete proofs depending only on standard
foundational axioms, zero new global typeclass instances [`IMP-06`], zero warnings):

1. **Block 1 (Anti-`IMP-12` Refutation)**: `not_minimalJointRadicalException2_and_3` and
   `chebyshev_unit_square_counterexample_not_minimal2` — elementary refutations of
   `MinimalJointRadicalException2Stmt` and `MinimalJointRadicalException3Stmt`.
2. **Block 2 (Belyi–Granville & 0-`Poly` Closure of `e₀ = 2, g = 1, q₀ = q_max`)**:
   pure-`Polynomial ℚ` `CritIn`, `granville_rad_phi5_add_one_of_effective_abc`,
   `lock_c_omega_three_e0_two_g1_qmax_closed_of_effective_abc`, and
   `odd_perfect_h1_e0_two_g1_radical_four_sevenths_zero_poly`.
3. **Block 3 (Pure `Polynomial ℚ` Wall-2 Geometry)**:
   `sigma_add_const_isCoprime_derivative`, `hirzebruch_F2e0_poly_param_square_degree_bound`,
   `InVojtaBox`, `opn_curve_W_ek_zero_vojta_excess`, `opn_chain_dim3_vojta_excess_dichotomy`,
   and `MinimalVojtaBelyiDim2Stmt`.
4. **Block 4 (Lock C `ω(d) = 3, e₀ = 3, q₀ = q_max` at 0 `Poly`)**:
   `e0_three_qmax_a2_pos_closed_of_effective_abc`,
   `e0_three_qmax_a2_zero_not_q1_dvd_g_pure_nat`, and
   `e0_three_qmax_a2_zero_divergent_and_e2_two_tight_abc`.
5. **Block 5 (Anti-*spoof* Filter)**:
   `descartesSpoof_lockC_omega3_zero_poly_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Private Helpers (`_zpc`) -/

private theorem radical_le_of_prime_dvd_zpc {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    exact Nat.prod_primeFactors_dvd M
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem coprime_of_add_eq_zpc {a b c : ℕ} (hab : a + b = c) (hcop : Nat.Coprime a b) :
    Nat.Coprime a c ∧ Nat.Coprime b c := by
  have h1 : Nat.Coprime a c := by
    rw [← hab]
    exact Nat.coprime_self_add_right.mpr hcop
  have h2 : Nat.Coprime b c := by
    rw [← hab, add_comm]
    exact Nat.coprime_self_add_right.mpr hcop.symm
  exact ⟨h1, h2⟩

private theorem rat_div_num_den_of_coprime_zpc {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ((a : ℚ) / (c : ℚ)).num.natAbs = a ∧ ((a : ℚ) / (c : ℚ)).den = c := by
  set q : ℚ := (a : ℚ) / (c : ℚ)
  have hq_nn : (0 : ℚ) ≤ q := by positivity
  have hnum_nn : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hq_nn
  have hden_pos : 0 < q.den := q.den_pos
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (c : ℚ) := Rat.num_div_den q
  have hmul_q : (q.num : ℚ) * (c : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr hden_pos.ne') (Nat.cast_ne_zero.mpr hc.ne')).mp hq_eq
  have hnum_eq : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
  have hmul_nat : q.num.natAbs * c = a * q.den := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_mul, Nat.cast_mul, hnum_eq]
    exact hmul_q
  have hc_dvd : c ∣ q.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [← hmul_nat, mul_comm]⟩
  have hd_dvd : q.den ∣ c :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a, by rw [hmul_nat, mul_comm]⟩
  have hden : q.den = c := Nat.dvd_antisymm hd_dvd hc_dvd
  rw [hden] at hmul_nat
  have hnum : q.num.natAbs = a := Nat.eq_of_mul_eq_mul_right hc hmul_nat
  exact ⟨hnum, hden⟩

private theorem rat_eq_inv_pow_num_den_zpc {y w : ℚ} {r : ℕ} (hy : 0 < y) (hr : 1 ≤ r)
    (heq : y = 1 / w ^ r) :
    y.num.natAbs = w.den ^ r ∧ y.den = w.num.natAbs ^ r := by
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), div_zero] at heq
    linarith
  set u : ℕ := w.num.natAbs
  set v : ℕ := w.den
  have hu_pos : 0 < u := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hw_ne)
  have hv_pos : 0 < v := w.den_pos
  have habs_w : |w| = (u : ℚ) / (v : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den w]
    rw [abs_div, show |(v : ℚ)| = (v : ℚ) from abs_of_pos (Nat.cast_pos.mpr hv_pos)]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hy_eq : y = ((v ^ r : ℕ) : ℚ) / ((u ^ r : ℕ) : ℚ) := by
    have h1 : y = |y| := (abs_of_pos hy).symm
    rw [h1, heq, abs_div, abs_one, abs_pow, habs_w, div_pow, one_div_div,
      Nat.cast_pow, Nat.cast_pow]
  have hcop : Nat.Coprime (v ^ r) (u ^ r) := (w.reduced.symm.pow_left r).pow_right r
  rw [hy_eq]
  exact rat_div_num_den_of_coprime_zpc (pow_pos hu_pos r) hcop

private theorem pow2_six_mul_add_one_mod9_zpc (j : ℕ) : (2 ^ (6 * j + 1) + 1) % 9 = 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h1 : 2 ^ (6 * (j + 1) + 1) + 1 = 64 * (2 ^ (6 * j + 1) + 1) - 63 := by
      have hpow : 2 ^ (6 * (j + 1) + 1) = 64 * 2 ^ (6 * j + 1) := by
        rw [show 6 * (j + 1) + 1 = 6 + (6 * j + 1) by omega, pow_add]; norm_num
      have hge : 63 ≤ 64 * (2 ^ (6 * j + 1) + 1) := by omega
      omega
    omega

private theorem pow2_six_mul_add_four_sub_one_mod9_zpc (j : ℕ) :
    (2 ^ (2 * (3 * j + 2)) - 1) % 9 = 6 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hpow : 2 ^ (2 * (3 * (j + 1) + 2)) = 64 * 2 ^ (2 * (3 * j + 2)) := by
      rw [show 2 * (3 * (j + 1) + 2) = 6 + 2 * (3 * j + 2) by omega, pow_add]; norm_num
    have hge : 1 ≤ 2 ^ (2 * (3 * j + 2)) := Nat.one_le_pow _ _ (by decide)
    have h1 : 2 ^ (2 * (3 * (j + 1) + 2)) - 1 = 64 * (2 ^ (2 * (3 * j + 2)) - 1) + 63 := by
      omega
    omega

private theorem not_pow_of_mod9_eq_three_or_six_zpc {n r : ℕ} (hr : 2 ≤ r)
    (h : n % 9 = 3 ∨ n % 9 = 6) : ¬ ∃ u : ℕ, n = u ^ r := by
  rintro ⟨u, rfl⟩
  have h3_dvd_pow : 3 ∣ u ^ r := by omega
  have h3_dvd_u : 3 ∣ u := Nat.prime_three.dvd_of_dvd_pow h3_dvd_pow
  have h9_dvd : 9 ∣ u ^ r := by
    have h1 : 3 ^ 2 ∣ u ^ 2 := pow_dvd_pow_of_dvd h3_dvd_u 2
    have h2 : u ^ 2 ∣ u ^ r := pow_dvd_pow u hr
    exact dvd_trans (by norm_num : 9 ∣ 3 ^ 2) (dvd_trans h1 h2)
  omega

private theorem rat_coord_complement_eq_zpc {a b c : ℕ} (hc : 0 < c) (hab : a + b = c)
    (s : Bool) :
    minimalCoordOrComplement ((a : ℚ) / (c : ℚ)) s =
      if s then (b : ℚ) / (c : ℚ) else (a : ℚ) / (c : ℚ) := by
  cases s <;> simp only [minimalCoordOrComplement, Bool.false_eq_true, ↓reduceIte]
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, add_comm, hab,
    div_self (Nat.cast_ne_zero.mpr hc.ne')]

private theorem rat_coord_den_eq_zpc {a b c : ℕ} (hc : 0 < c) (hab : a + b = c)
    (hcop : Nat.Coprime a b) (s : Bool) :
    (minimalCoordOrComplement ((a : ℚ) / (c : ℚ)) s).den = c := by
  rw [rat_coord_complement_eq_zpc hc hab s]
  obtain ⟨hcop_ac, hcop_bc⟩ := coprime_of_add_eq_zpc hab hcop
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (rat_div_num_den_of_coprime_zpc hc hcop_ac).2
  · simp only [↓reduceIte]
    exact (rat_div_num_den_of_coprime_zpc hc hcop_bc).2

private theorem rat_coord_pow_den_eq_zpc {a b c k : ℕ} (hc : 0 < c) (hab : a + b = c)
    (hcop : Nat.Coprime a b) (s : Bool) :
    (minimalCoordOrComplement ((a : ℚ) / (c : ℚ)) s ^ k).den = c ^ k := by
  rw [rat_coord_complement_eq_zpc hc hab s]
  obtain ⟨hcop_ac, hcop_bc⟩ := coprime_of_add_eq_zpc hab hcop
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow]
    exact (rat_div_num_den_of_coprime_zpc (pow_pos hc k) ((hcop_ac.pow_left k).pow_right k)).2
  · simp only [↓reduceIte]
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow]
    exact (rat_div_num_den_of_coprime_zpc (pow_pos hc k) ((hcop_bc.pow_left k).pow_right k)).2

private theorem rat_inv_pow_eq_inv_nat_forces_int_zpc {N a : ℕ} {t : ℚ} (hN : 0 < N)
    (ha : 1 ≤ a) (heq : (1 : ℚ) / (N : ℚ) = 1 / t ^ a) :
    ∃ z : ℤ, t = (z : ℚ) ∧ z ^ a = (N : ℤ) := by
  have h1 : (1 : ℚ) / (N : ℚ) > 0 := by positivity
  have hnd := rat_eq_inv_pow_num_den_zpc h1 ha heq
  have hnum1 : ((1 : ℚ) / (N : ℚ)).num.natAbs = 1 :=
    (rat_div_num_den_of_coprime_zpc hN (Nat.coprime_one_left N)).1
  rw [hnum1] at hnd
  have ht_den1 : t.den = 1 := by
    by_contra hne
    have h2 : 2 ≤ t.den := by have := t.den_pos; omega
    have hgt : 1 < t.den ^ a := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) t.den)
    omega
  refine ⟨t.num, ?_, ?_⟩
  · conv_lhs => rw [← Rat.num_div_den t]
    rw [ht_den1, Nat.cast_one, div_one]
  · have htq : t = (t.num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den t]
      rw [ht_den1, Nat.cast_one, div_one]
    rw [htq] at heq
    have hinv := congrArg (fun z : ℚ ↦ z⁻¹) heq
    simp only [one_div, inv_inv] at hinv
    have hcast : ((t.num ^ a : ℤ) : ℚ) = ((N : ℤ) : ℚ) := by
      push_cast; exact hinv.symm
    exact Int.cast_injective hcast

private theorem chebyshev_d3_i0_contradiction_zpc {X a' b' : ℕ} {t : ℚ}
    (hX : 16 ≤ X) (ha' : 2 ≤ a') (hb' : 2 ≤ b')
    (hi : (1 : ℚ) / (X : ℚ) = 1 / t ^ a')
    (hj : (1 : ℚ) / (((2 * X - 1) ^ 2 : ℕ) : ℚ) = 1 / (∑ s ∈ Finset.range a', t ^ s) ^ b') :
    False := by
  obtain ⟨z, rfl, hz_pow⟩ := rat_inv_pow_eq_inv_nat_forces_int_zpc (by omega : 0 < X)
    (by omega) hi
  have hS_pow_q : ((∑ s ∈ Finset.range a', z ^ s) ^ b' : ℚ) = (((2 * X - 1) ^ 2 : ℕ) : ℚ) := by
    have hinv := congrArg (fun q : ℚ ↦ q⁻¹) hj
    simp only [one_div, inv_inv] at hinv
    push_cast at hinv ⊢; exact hinv.symm
  have hS_pow_z : (∑ s ∈ Finset.range a', z ^ s) ^ b' = (((2 * X - 1) ^ 2 : ℕ) : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    simpa only [Int.cast_pow, Int.cast_sum, Int.cast_natCast] using hS_pow_q
  set S_z : ℤ := ∑ s ∈ Finset.range a', z ^ s
  have hgeom : (z - 1) * S_z = z ^ a' - 1 := by
    dsimp only [S_z]
    have h1 := geom_sum_mul z a'
    linarith
  rw [hz_pow] at hgeom
  have hS_dvd_Xm1 : S_z.natAbs ∣ X - 1 := by
    have h1 : S_z ∣ (X : ℤ) - 1 := ⟨z - 1, by linarith⟩
    have h2 : S_z.natAbs ∣ ((X : ℤ) - 1).natAbs := Int.natAbs_dvd_natAbs.mpr h1
    have h3 : ((X : ℤ) - 1).natAbs = X - 1 := by omega
    rwa [h3] at h2
  have hS_pow_nat : S_z.natAbs ^ b' = (2 * X - 1) ^ 2 := by
    have h1 := congrArg Int.natAbs hS_pow_z
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact h1
  have hS_dvd_2Xm1 : S_z.natAbs ∣ (2 * X - 1) ^ 2 :=
    hS_pow_nat ▸ dvd_pow_self _ (by omega)
  have hcop_X : Nat.Coprime (X - 1) (2 * X - 1) := by
    have h1 : 2 * X - 1 = 1 + 2 * (X - 1) := by omega
    rw [h1, Nat.coprime_comm]
    rw [Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hS_eq1 : S_z.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (by
      rw [← (hcop_X.pow_right 2).gcd_eq_one]
      exact Nat.dvd_gcd hS_dvd_Xm1 hS_dvd_2Xm1)
  rw [hS_eq1, one_pow] at hS_pow_nat
  have h2X_ge : 2 ≤ 2 * X - 1 := by omega
  nlinarith

private theorem chebyshev_d3_i1_contradiction_zpc {X a' b' : ℕ} {t : ℚ}
    (hX : 16 ≤ X) (ha' : 2 ≤ a') (hb' : 2 ≤ b')
    (hi : (1 : ℚ) / (((2 * X - 1) ^ 2 : ℕ) : ℚ) = 1 / t ^ a')
    (hj : (1 : ℚ) / (X : ℚ) = 1 / (∑ s ∈ Finset.range a', t ^ s) ^ b') :
    False := by
  obtain ⟨z, rfl, hz_pow⟩ := rat_inv_pow_eq_inv_nat_forces_int_zpc
    (pow_pos (by omega : 0 < 2 * X - 1) 2) (by omega) hi
  have hS_pow_q : ((∑ s ∈ Finset.range a', z ^ s) ^ b' : ℚ) = (X : ℚ) := by
    have hinv := congrArg (fun q : ℚ ↦ q⁻¹) hj
    simp only [one_div, inv_inv] at hinv
    push_cast at hinv ⊢; exact hinv.symm
  have hS_pow_z : (∑ s ∈ Finset.range a', z ^ s) ^ b' = (X : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    simpa only [Int.cast_pow, Int.cast_sum, Int.cast_natCast] using hS_pow_q
  set S_z : ℤ := ∑ s ∈ Finset.range a', z ^ s
  have hS_pow_nat : S_z.natAbs ^ b' = X := by
    have h1 := congrArg Int.natAbs hS_pow_z
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact h1
  have hgeom : (z - 1) * S_z = ((4 * X * (X - 1) : ℕ) : ℤ) := by
    dsimp only [S_z]
    have h1 := geom_sum_mul z a'
    have h2 : z ^ a' - 1 = ((4 * X * (X - 1) : ℕ) : ℤ) := by
      rw [hz_pow]; zify [show 1 ≤ X by omega, show 1 ≤ 2 * X by omega]; ring
    linarith
  have hS_dvd_X : S_z.natAbs ∣ X := hS_pow_nat ▸ dvd_pow_self _ (by omega)
  have hcop_X : Nat.Coprime X (X - 1) := by
    have h1 : X = (X - 1) + 1 := by omega
    rw [h1, Nat.coprime_comm]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_SX : Nat.Coprime S_z.natAbs (X - 1) := hcop_X.coprime_dvd_left hS_dvd_X
  have hXm1_dvd : X - 1 ∣ (z - 1).natAbs := by
    have h1 : (z - 1).natAbs * S_z.natAbs = 4 * X * (X - 1) := by
      have h2 := congrArg Int.natAbs hgeom
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact h2
    exact hcop_SX.symm.dvd_of_dvd_mul_right ⟨4 * X, by rw [h1]; ring⟩
  have hz_ne1 : z ≠ 1 := by
    intro h1; rw [h1, one_pow] at hz_pow
    have hsq1 : (1 : ℕ) = (2 * X - 1) ^ 2 := by exact_mod_cast hz_pow
    have h2X_ge : 2 ≤ 2 * X - 1 := by omega
    nlinarith
  have hXm1_le : X - 1 ≤ (z - 1).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hz_ne1)) hXm1_dvd
  have hz_ge : X - 2 ≤ z.natAbs := by omega
  have hz_pow_nat : z.natAbs ^ a' = (2 * X - 1) ^ 2 := by
    have h1 := congrArg Int.natAbs hz_pow
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact h1
  rcases (by omega : a' = 2 ∨ 3 ≤ a') with rfl | ha3
  · have hz_abs_eq : z.natAbs = 2 * X - 1 := by nlinarith
    have hz_cases : z = (2 * X - 1 : ℤ) ∨ z = -((2 * X - 1 : ℤ)) := by omega
    have hS_eval : S_z = 1 + z := by
      simp only [S_z, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, pow_zero, pow_one]
    rcases hz_cases with rfl | rfl
    · have hS_eq : S_z.natAbs = 2 * X := by omega
      rw [hS_eq] at hS_pow_nat
      have hgt : X < (2 * X) ^ b' :=
        lt_of_lt_of_le (by omega : X < 2 * X) (Nat.le_self_pow (by omega) (2 * X))
      omega
    · have hS_eq : S_z.natAbs = 2 * (X - 1) := by omega
      have hXm1_dvd_S : X - 1 ∣ S_z.natAbs := by rw [hS_eq]; exact dvd_mul_left _ 2
      have hXm1_dvd_1 : X - 1 ∣ 1 := by
        simpa only [hcop_SX.gcd_eq_one] using Nat.dvd_gcd hXm1_dvd_S dvd_rfl
      have := Nat.le_of_dvd Nat.one_pos hXm1_dvd_1
      omega
  · have hcube_lt : (2 * X - 1) ^ 2 < (X - 2) ^ 3 := by
      zify [show 1 ≤ 2 * X by omega, show 2 ≤ X by omega]
      nlinarith
    have hpow_ge : (X - 2) ^ 3 ≤ z.natAbs ^ a' :=
      le_trans (Nat.pow_le_pow_left hz_ge 3) (Nat.pow_le_pow_right (by omega) ha3)
    omega

/-! ### Block 1 (`F4C-1`, AIRTIGHT) — Formal Anti-`IMP-12` Refutation of `MinimalJointRadicalException{2,3}Stmt` -/

/-- Counterexample 1 (`η = 1/6`, `m = 6j + 1`):
`(1, 2^(2m) - 1, 2^(2m))` and `(1, 2^m, 2^m + 1)` defeat `IsMinimalExceptional2 M`
(`v₃(2^(6j+1) + 1) = 1` kills D3/D4; `v₂` kills D2; denominators `> M` kill D1) while violating
`JointRadicalBound` at `η = 1/6`. Chaining `minimalJointRadicalException3_imp_dim2_and_effective_abc`
refutes both dimension-2 and dimension-3 statements. -/
theorem not_minimalJointRadicalException2_and_3 :
    ¬ MinimalJointRadicalException2Stmt ∧ ¬ MinimalJointRadicalException3Stmt := by
  have hnot2 : ¬ MinimalJointRadicalException2Stmt := by
    intro hMin2
    obtain ⟨M, C, hC_pos, hbound⟩ := hMin2 (1 / 6 : ℝ) (by norm_num)
    obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (C ^ 6 * 64)
    set j : ℕ := max M J₁ + 1
    set m : ℕ := 6 * j + 1
    have hm_pos : 1 ≤ m := by omega
    have h2m_gt_M : M < 2 ^ m := lt_of_lt_of_le (by omega : M < m) (Nat.lt_two_pow_self.le)
    have h22m_gt_M : M < 2 ^ (2 * m) :=
      lt_of_lt_of_le h2m_gt_M (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow2m_ge2 : 2 ≤ 2 ^ (2 * m) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    let a : Fin 2 → ℕ := fun _ ↦ 1
    let b : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 ^ (2 * m) - 1 else 2 ^ m
    let c : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 ^ (2 * m) else 2 ^ m + 1
    have ha : ∀ i, 0 < a i := fun _ ↦ Nat.one_pos
    have hb : ∀ i, 0 < b i := fun i ↦ by
      fin_cases i
      · show 0 < 2 ^ (2 * m) - 1; omega
      · show 0 < 2 ^ m; exact pow_pos (by decide) m
    have hab : ∀ i, a i + b i = c i := fun i ↦ by
      fin_cases i
      · show 1 + (2 ^ (2 * m) - 1) = 2 ^ (2 * m); omega
      · show 1 + 2 ^ m = 2 ^ m + 1; omega
    have hcop : ∀ i, Nat.Coprime (a i) (b i) := fun i ↦ Nat.coprime_one_left (b i)
    have hc_pos : ∀ i, 0 < c i := fun i ↦ by have := ha i; have := hab i; omega
    set x : Fin 2 → ℚ := fun i ↦ (a i : ℚ) / (c i : ℚ)
    have hden : ∀ (i : Fin 2) (s : Bool), (minimalCoordOrComplement (x i) s).den = c i :=
      fun i s ↦ rat_coord_den_eq_zpc (hc_pos i) (hab i) (hcop i) s
    have hnotEx : ¬ IsMinimalExceptional2 M x := by
      rintro (hD1 | hD2 | hD3 | hD4)
      · rcases hD1 with ⟨i, hi⟩
        have hd := hden i false
        simp only [minimalCoordOrComplement, Bool.false_eq_true, ↓reduceIte] at hd
        rw [hd] at hi
        fin_cases i
        · change 2 ^ (2 * m) ≤ M at hi; omega
        · change 2 ^ m + 1 ≤ M at hi; omega
      · rcases hD2 with ⟨i, j', si, sj, a', b', hne, ha'1, _, hb'1, _, heq⟩
        have hden_eq := congrArg Rat.den heq
        rw [rat_coord_pow_den_eq_zpc (hc_pos i) (hab i) (hcop i) si,
          rat_coord_pow_den_eq_zpc (hc_pos j') (hab j') (hcop j') sj] at hden_eq
        have heven_odd : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → (2 ^ (2 * m)) ^ k₁ = (2 ^ m + 1) ^ k₂ → False := by
          intro k₁ k₂ hk₁ he
          have h2dvd : 2 ∣ (2 ^ (2 * m)) ^ k₁ :=
            dvd_trans (dvd_pow_self 2 (by omega : 2 * m ≠ 0)) (dvd_pow_self _ (by omega))
          rw [he] at h2dvd
          have h2dvd_base : 2 ∣ 2 ^ m + 1 := Nat.prime_two.dvd_of_dvd_pow h2dvd
          have h2dvd_pow : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
          have h2dvd_1 : 2 ∣ 1 := (Nat.dvd_add_right h2dvd_pow).mp h2dvd_base
          omega
        fin_cases i <;> fin_cases j'
        · exact hne rfl
        · exact heven_odd a' b' ha'1 hden_eq
        · exact heven_odd b' a' hb'1 hden_eq.symm
        · exact hne rfl
      · rcases hD3 with ⟨i, j', si, sj, a', b', t, hne, ha'2, _, hb'2, _, _, hi_eq, hj_eq⟩
        have hpos1 : ∀ s : Bool, 0 < minimalCoordOrComplement (x 1) s := fun s ↦ by
          rw [rat_coord_complement_eq_zpc (hc_pos 1) (hab 1) s]
          cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact div_pos (Nat.cast_pos.mpr (ha 1)) (Nat.cast_pos.mpr (hc_pos 1))
          · exact div_pos (Nat.cast_pos.mpr (hb 1)) (Nat.cast_pos.mpr (hc_pos 1))
        have hmod9 : (2 ^ m + 1) % 9 = 3 := pow2_six_mul_add_one_mod9_zpc j
        fin_cases i <;> fin_cases j'
        · exact hne rfl
        · have hnd := rat_eq_inv_pow_num_den_zpc (hpos1 sj) (by omega) hj_eq
          rw [hden 1 sj] at hnd
          exact not_pow_of_mod9_eq_three_or_six_zpc hb'2 (Or.inl hmod9) ⟨_, hnd.2⟩
        · have hnd := rat_eq_inv_pow_num_den_zpc (hpos1 si) (by omega) hi_eq
          rw [hden 1 si] at hnd
          exact not_pow_of_mod9_eq_three_or_six_zpc ha'2 (Or.inl hmod9) ⟨_, hnd.2⟩
        · exact hne rfl
      · rcases hD4 with ⟨i, j', si, sj, t, hne, _, hi_eq, hj_eq⟩
        have hpos1 : ∀ s : Bool, 0 < minimalCoordOrComplement (x 1) s := fun s ↦ by
          rw [rat_coord_complement_eq_zpc (hc_pos 1) (hab 1) s]
          cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact div_pos (Nat.cast_pos.mpr (ha 1)) (Nat.cast_pos.mpr (hc_pos 1))
          · exact div_pos (Nat.cast_pos.mpr (hb 1)) (Nat.cast_pos.mpr (hc_pos 1))
        have hmod9 : (2 ^ m + 1) % 9 = 3 := pow2_six_mul_add_one_mod9_zpc j
        fin_cases i <;> fin_cases j'
        · exact hne rfl
        · have hnd := rat_eq_inv_pow_num_den_zpc (hpos1 sj) (by decide) hj_eq
          rw [hden 1 sj] at hnd
          exact not_pow_of_mod9_eq_three_or_six_zpc (by decide : 2 ≤ 3) (Or.inl hmod9) ⟨_, hnd.2⟩
        · have hnd := rat_eq_inv_pow_num_den_zpc (hpos1 si) (by decide) hi_eq
          rw [hden 1 si] at hnd
          exact not_pow_of_mod9_eq_three_or_six_zpc (by decide : 2 ≤ 6) (Or.inl hmod9) ⟨_, hnd.2⟩
        · exact hne rfl
    have hle := hbound a b c ha hb hab hcop hnotEx
    have hfac_diff : 2 ^ m + 1 ∣ 2 ^ (2 * m) - 1 := by
      refine ⟨2 ^ m - 1, ?_⟩
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
      rw [h2]
      have hsq1 : 1 ≤ 2 ^ m * 2 ^ m := Nat.mul_pos h1 h1
      zify [h1, hsq1]; ring
    have hrad_le : radical (∏ i : Fin 2, a i * b i * c i) ≤ 2 * (2 ^ (2 * m) - 1) := by
      refine radical_le_of_prime_dvd_zpc (by omega) fun r hr hpd ↦ ?_
      rw [Fin.prod_univ_two] at hpd
      change r ∣ 1 * (2 ^ (2 * m) - 1) * 2 ^ (2 * m) * (1 * 2 ^ m * (2 ^ m + 1)) at hpd
      rw [one_mul, one_mul] at hpd
      rcases hr.dvd_mul.mp hpd with h0 | h1
      · rcases hr.dvd_mul.mp h0 with hb0 | hc0
        · exact dvd_mul_of_dvd_right hb0 2
        · exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hc0) _
      · rcases hr.dvd_mul.mp h1 with hb1 | hc1
        · exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hb1) _
        · exact dvd_mul_of_dvd_right (dvd_trans hc1 hfac_diff) 2
    have hrad_lt : radical (∏ i : Fin 2, a i * b i * c i) < 2 ^ (2 * m + 1) := by
      have h1 : 2 * (2 ^ (2 * m) - 1) < 2 ^ (2 * m + 1) := by rw [pow_succ']; omega
      exact lt_of_le_of_lt hrad_le h1
    have hprod_gt : (2 : ℝ) ^ (3 * m) < ∏ i : Fin 2, (c i : ℝ) := by
      rw [Fin.prod_univ_two]
      change (2 : ℝ) ^ (3 * m) < ((2 ^ (2 * m) : ℕ) : ℝ) * ((2 ^ m + 1 : ℕ) : ℝ)
      push_cast
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
      calc (2 : ℝ) ^ (3 * m) = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ m := by
            rw [← pow_add, show 2 * m + m = 3 * m by omega]
        _ < (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ m + 1) :=
            mul_lt_mul_of_pos_left (by linarith) hpos2
    have hpow6_L : (2 : ℝ) ^ (15 * m) < ((∏ i : Fin 2, (c i : ℝ)) ^ (1 - (1 / 6 : ℝ))) ^ 6 := by
      have hnn : (0 : ℝ) ≤ ∏ i : Fin 2, (c i : ℝ) := by positivity
      rw [← Real.rpow_natCast ((∏ i : Fin 2, (c i : ℝ)) ^ (1 - (1 / 6 : ℝ))) 6,
        ← Real.rpow_mul hnn]
      have hexp : (1 - (1 / 6 : ℝ)) * (6 : ℕ) = (5 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      calc (2 : ℝ) ^ (15 * m) = ((2 : ℝ) ^ (3 * m)) ^ 5 := by
            rw [← pow_mul, show 3 * m * 5 = 15 * m by omega]
        _ < (∏ i : Fin 2, (c i : ℝ)) ^ 5 := pow_lt_pow_left₀ hprod_gt (by positivity) (by decide)
    have hpow6_R : (C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ)) ^ 6 <
        (2 : ℝ) ^ (15 * m) := by
      have hrad_r : (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) < (2 : ℝ) ^ (2 * m + 1) := by
        exact_mod_cast hrad_lt
      have hC6_lt : C ^ 6 * 64 < (2 : ℝ) ^ (3 * m) := by
        have hnat : J₁ < 2 ^ (3 * m) :=
          lt_of_lt_of_le (by omega : J₁ < 3 * m) Nat.lt_two_pow_self.le
        exact lt_trans hJ₁ (by exact_mod_cast hnat)
      calc (C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ)) ^ 6
          < (C * (2 : ℝ) ^ (2 * m + 1)) ^ 6 :=
            pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hrad_r hC_pos) (by positivity) (by decide)
        _ = (C ^ 6 * 64) * (2 : ℝ) ^ (12 * m) := by
            rw [mul_pow, ← pow_mul, show (2 * m + 1) * 6 = 6 + 12 * m by omega, pow_add]
            norm_num; ring
        _ < (2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ (12 * m) :=
            mul_lt_mul_of_pos_right hC6_lt (by positivity)
        _ = (2 : ℝ) ^ (15 * m) := by rw [← pow_add, show 3 * m + 12 * m = 15 * m by omega]
    have hpow6_le := pow_le_pow_left₀ (by positivity) hle 6
    linarith
  exact ⟨hnot2, fun hMin3 ↦ hnot2 (minimalJointRadicalException3_imp_dim2_and_effective_abc hMin3).1⟩

/-- Counterexample 3 (All-unit-numerator, all-perfect-square Chebyshev curve `C_B`):
for `m = 3j + 2`, `(1, 2^(2m) - 1, 2^(2m))` and `(1, 2^(2m+2)*(2^(2m)-1), (2^(2m+1)-1)^2)`
defeat even broadened D1–D4 (`b ≥ 1`) while achieving Vojta ratio `2/3` (`η = 1/6`). -/
theorem chebyshev_unit_square_counterexample_not_minimal2
    (M : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ (a b c : Fin 2 → ℕ),
      (∀ i, 0 < a i ∧ a i = 1) ∧ (∀ i, 0 < b i) ∧ (∀ i, a i + b i = c i) ∧
      (∀ i, Nat.Coprime (a i) (b i)) ∧ (∀ i, ∃ u : ℕ, c i = u ^ 2) ∧
      ¬ IsMinimalExceptional2 M (fun i ↦ (a i : ℚ) / (c i : ℚ)) ∧
      C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) <
        (∏ i : Fin 2, (c i : ℝ)) ^ (5 / 6 : ℝ) := by
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (C ^ 6 * 4096)
  set j : ℕ := max M J₁ + 1
  set m : ℕ := 3 * j + 2
  generalize hX_def : 2 ^ (2 * m) = X
  have hX_ge16 : 16 ≤ X := by
    rw [← hX_def]
    exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
  have hX_gt_M : M < X := by
    rw [← hX_def]
    exact lt_of_lt_of_le (by omega : M < 2 * m) Nat.lt_two_pow_self.le
  have hX_gt_J1 : J₁ < X := by
    rw [← hX_def]
    exact lt_of_lt_of_le (by omega : J₁ < 2 * m) Nat.lt_two_pow_self.le
  let a : Fin 2 → ℕ := fun _ ↦ 1
  let b : Fin 2 → ℕ := fun i ↦ if i = 0 then X - 1 else 4 * X * (X - 1)
  let c : Fin 2 → ℕ := fun i ↦ if i = 0 then X else (2 * X - 1) ^ 2
  have ha : ∀ i, 0 < a i ∧ a i = 1 := fun _ ↦ ⟨Nat.one_pos, rfl⟩
  have hb : ∀ i, 0 < b i := fun i ↦ by
    fin_cases i
    · show 0 < X - 1; omega
    · show 0 < 4 * X * (X - 1); exact Nat.mul_pos (by omega) (by omega)
  have hab : ∀ i, a i + b i = c i := fun i ↦ by
    fin_cases i
    · show 1 + (X - 1) = X; omega
    · show 1 + 4 * X * (X - 1) = (2 * X - 1) ^ 2
      zify [show 1 ≤ X by omega, show 1 ≤ 2 * X by omega]; ring
  have hcop : ∀ i, Nat.Coprime (a i) (b i) := fun i ↦ Nat.coprime_one_left (b i)
  have hsq : ∀ i, ∃ u : ℕ, c i = u ^ 2 := fun i ↦ by
    fin_cases i
    · exact ⟨2 ^ m, by show X = (2 ^ m) ^ 2; rw [← hX_def, ← pow_mul, mul_comm]⟩
    · exact ⟨2 * X - 1, rfl⟩
  have hc_pos : ∀ i, 0 < c i := fun i ↦ by have := (ha i).1; have := hab i; omega
  set x : Fin 2 → ℚ := fun i ↦ (a i : ℚ) / (c i : ℚ)
  have hXm1_mod9 : (X - 1) % 9 = 6 := by
    rw [← hX_def]; exact pow2_six_mul_add_four_sub_one_mod9_zpc j
  have h4X_mod9 : (4 * X * (X - 1)) % 9 = 6 := by
    rw [Nat.mul_mod, Nat.mul_mod 4 X, hXm1_mod9, show X % 9 = 7 by omega]
  have hpos_Y : ∀ (i : Fin 2) (s : Bool), 0 < minimalCoordOrComplement (x i) s := fun i s ↦ by
    rw [rat_coord_complement_eq_zpc (hc_pos i) (hab i) s]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact div_pos (Nat.cast_pos.mpr (ha i).1) (Nat.cast_pos.mpr (hc_pos i))
    · exact div_pos (Nat.cast_pos.mpr (hb i)) (Nat.cast_pos.mpr (hc_pos i))
  have hno_true_pow : ∀ (i : Fin 2) (w : ℚ) (r : ℕ), 2 ≤ r →
      minimalCoordOrComplement (x i) true ≠ 1 / w ^ r := by
    intro i w r hr heq
    have hnd := rat_eq_inv_pow_num_den_zpc (hpos_Y i true) (by omega) heq
    rw [rat_coord_complement_eq_zpc (hc_pos i) (hab i) true] at hnd
    simp only [↓reduceIte] at hnd
    have hcop_bc := (coprime_of_add_eq_zpc (hab i) (hcop i)).2
    have hnum := (rat_div_num_den_of_coprime_zpc (hc_pos i) hcop_bc).1
    rw [hnum] at hnd
    fin_cases i
    · exact not_pow_of_mod9_eq_three_or_six_zpc hr (Or.inr hXm1_mod9) ⟨_, hnd.1⟩
    · exact not_pow_of_mod9_eq_three_or_six_zpc hr (Or.inr h4X_mod9) ⟨_, hnd.1⟩
  have hnotEx : ¬ IsMinimalExceptional2 M x := by
    rintro (hD1 | hD2 | hD3 | hD4)
    · rcases hD1 with ⟨i, hi⟩
      have hd := rat_coord_den_eq_zpc (hc_pos i) (hab i) (hcop i) false
      simp only [minimalCoordOrComplement, Bool.false_eq_true, ↓reduceIte] at hd
      rw [hd] at hi
      fin_cases i
      · change X ≤ M at hi; omega
      · change (2 * X - 1) ^ 2 ≤ M at hi
        have hlt : X < (2 * X - 1) ^ 2 := by
          have : X ≤ 2 * X - 1 := by omega
          nlinarith
        omega
    · rcases hD2 with ⟨i, j', si, sj, a', b', hne, ha'1, _, hb'1, _, heq⟩
      have hden_eq := congrArg Rat.den heq
      rw [rat_coord_pow_den_eq_zpc (hc_pos i) (hab i) (hcop i) si,
        rat_coord_pow_den_eq_zpc (hc_pos j') (hab j') (hcop j') sj] at hden_eq
      have heven_odd : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → X ^ k₁ = ((2 * X - 1) ^ 2) ^ k₂ → False := by
        intro k₁ k₂ hk₁ he
        have h2dvd : 2 ∣ X ^ k₁ := by
          rw [← hX_def]
          exact dvd_trans (dvd_pow_self 2 (by omega : 2 * m ≠ 0)) (dvd_pow_self _ (by omega))
        rw [he] at h2dvd
        have h2dvd_base : 2 ∣ 2 * X - 1 :=
          Nat.prime_two.dvd_of_dvd_pow (Nat.prime_two.dvd_of_dvd_pow h2dvd)
        omega
      fin_cases i <;> fin_cases j'
      · exact hne rfl
      · exact heven_odd a' b' ha'1 hden_eq
      · exact heven_odd b' a' hb'1 hden_eq.symm
      · exact hne rfl
    · rcases hD3 with ⟨i, j', si, sj, a', b', t, hne, ha'2, _, hb'2, _, _, hi_eq, hj_eq⟩
      cases si
      · cases sj
        · simp only [minimalCoordOrComplement, Bool.false_eq_true, ↓reduceIte] at hi_eq hj_eq
          fin_cases i <;> fin_cases j'
          · exact hne rfl
          · exact chebyshev_d3_i0_contradiction_zpc hX_ge16 ha'2 hb'2 hi_eq hj_eq
          · exact chebyshev_d3_i1_contradiction_zpc hX_ge16 ha'2 hb'2 hi_eq hj_eq
          · exact hne rfl
        · exact hno_true_pow j' _ b' hb'2 hj_eq
      · exact hno_true_pow i t a' ha'2 hi_eq
    · rcases hD4 with ⟨i, j', si, sj, t, hne, _, hi_eq, hj_eq⟩
      cases si
      · cases sj
        · simp only [minimalCoordOrComplement, Bool.false_eq_true, ↓reduceIte] at hi_eq hj_eq
          fin_cases i <;> fin_cases j'
          · exact hne rfl
          · obtain ⟨z, rfl, hz_pow⟩ := rat_inv_pow_eq_inv_nat_forces_int_zpc (by omega : 0 < X)
              (by decide) hi_eq
            have hnat : z.natAbs ^ 6 = 2 ^ (2 * m) := by
              have h1 := congrArg Int.natAbs hz_pow
              rw [Int.natAbs_pow, Int.natAbs_natCast, ← hX_def] at h1; exact h1
            have hf := congrArg (fun k : ℕ ↦ k.factorization 2) hnat
            rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
              smul_eq_mul, smul_eq_mul, Nat.prime_two.factorization_self, mul_one] at hf
            omega
          · obtain ⟨z, rfl, _⟩ := rat_inv_pow_eq_inv_nat_forces_int_zpc
              (pow_pos (by omega : 0 < 2 * X - 1) 2) (by decide) hi_eq
            have hcube_q : (((z ^ 2 - z + 1) ^ 3 : ℤ) : ℚ) = (X : ℚ) := by
              change (1 : ℚ) / (X : ℚ) = 1 / ((z : ℚ) ^ 2 - (z : ℚ) + 1) ^ 3 at hj_eq
              have hinv := congrArg (fun q : ℚ ↦ q⁻¹) hj_eq
              simp only [one_div, inv_inv] at hinv
              push_cast at hinv ⊢; exact hinv.symm
            have hcube_z : (z ^ 2 - z + 1) ^ 3 = (X : ℤ) := Int.cast_injective hcube_q
            have hodd_quad : (z ^ 2 - z + 1) % 2 = 1 := by
              rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · have h1 : (k + k) ^ 2 - (k + k) + 1 = 2 * (2 * k ^ 2 - k) + 1 := by ring
                rw [h1]; omega
              · have h1 : (2 * k + 1) ^ 2 - (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + k) + 1 := by ring
                rw [h1]; omega
            have h2dvd_X : (2 : ℤ) ∣ (X : ℤ) := by
              rw [← hX_def]
              exact_mod_cast dvd_pow_self 2 (by omega : 2 * m ≠ 0)
            rw [← hcube_z] at h2dvd_X
            have h2dvd_q : (2 : ℤ) ∣ z ^ 2 - z + 1 := Int.prime_two.dvd_of_dvd_pow h2dvd_X
            omega
          · exact hne rfl
        · exact hno_true_pow j' _ 3 (by decide) hj_eq
      · exact hno_true_pow i t 6 (by decide) hi_eq
  have hrad_le : radical (∏ i : Fin 2, a i * b i * c i) ≤ 2 * (X - 1) * (2 * X - 1) := by
    refine radical_le_of_prime_dvd_zpc (Nat.mul_pos (by omega) (by omega)) fun r hr hpd ↦ ?_
    rw [Fin.prod_univ_two] at hpd
    change r ∣ 1 * (X - 1) * X * (1 * (4 * X * (X - 1)) * (2 * X - 1) ^ 2) at hpd
    rw [one_mul, one_mul] at hpd
    have h4X : 4 * X = 2 ^ (2 * m + 2) := by
      rw [← hX_def, pow_add]; norm_num; ring
    rcases hr.dvd_mul.mp hpd with h0 | h1
    · rcases hr.dvd_mul.mp h0 with hb0 | hc0
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb0 2) _
      · rw [← hX_def] at hc0
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hc0) _) _
    · rcases hr.dvd_mul.mp h1 with hb1 | hc1
      · rcases hr.dvd_mul.mp hb1 with h4x | hxm1
        · rw [h4X] at h4x
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h4x) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxm1 2) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hc1) _
  have hrad_lt : radical (∏ i : Fin 2, a i * b i * c i) < 4 * X ^ 2 := by
    have h1 : 2 * (X - 1) * (2 * X - 1) < 4 * X ^ 2 := by
      zify [show 1 ≤ X by omega, show 1 ≤ 2 * X by omega]; nlinarith
    exact lt_of_le_of_lt hrad_le h1
  have hprod_gt : (X : ℝ) ^ 3 < ∏ i : Fin 2, (c i : ℝ) := by
    rw [Fin.prod_univ_two]
    change (X : ℝ) ^ 3 < (X : ℝ) * (((2 * X - 1) ^ 2 : ℕ) : ℝ)
    rw [Nat.cast_pow]
    have h2X_gt : (X : ℝ) < ((2 * X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : X < 2 * X - 1)
    calc (X : ℝ) ^ 3 = (X : ℝ) * (X : ℝ) ^ 2 := by ring
      _ < (X : ℝ) * ((2 * X - 1 : ℕ) : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h2X_gt (by positivity) (by decide)) (by positivity)
  have hstrict : C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) <
      (∏ i : Fin 2, (c i : ℝ)) ^ (5 / 6 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 6 (by positivity) ?_
    have hnn : (0 : ℝ) ≤ ∏ i : Fin 2, (c i : ℝ) := by positivity
    rw [← Real.rpow_natCast ((∏ i : Fin 2, (c i : ℝ)) ^ (5 / 6 : ℝ)) 6, ← Real.rpow_mul hnn]
    have hexp : (5 / 6 : ℝ) * (6 : ℕ) = (5 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have hrad_r : (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) < 4 * (X : ℝ) ^ 2 := by
      exact_mod_cast hrad_lt
    have hC6_lt : C ^ 6 * 4096 < (X : ℝ) ^ 3 := by
      have hnat : J₁ < X ^ 3 := lt_of_lt_of_le hX_gt_J1 (Nat.le_self_pow (by decide) X)
      exact lt_trans hJ₁ (by exact_mod_cast hnat)
    calc (C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ)) ^ 6
        < (C * (4 * (X : ℝ) ^ 2)) ^ 6 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hrad_r hC) (by positivity) (by decide)
      _ = (C ^ 6 * 4096) * (X : ℝ) ^ 12 := by ring
      _ < (X : ℝ) ^ 3 * (X : ℝ) ^ 12 := mul_lt_mul_of_pos_right hC6_lt (by positivity)
      _ = ((X : ℝ) ^ 3) ^ 5 := by ring
      _ < (∏ i : Fin 2, (c i : ℝ)) ^ 5 := pow_lt_pow_left₀ hprod_gt (by positivity) (by decide)
  exact ⟨a, b, c, ha, hb, hab, hcop, hsq, hnotEx, hstrict⟩

/-! ### Block 3 (`F4C-2`, ORACLE-2-FIXED) — Pure `Polynomial ℚ` Trinomial Separability, Hirzebruch `𝔽_{2e₀}`, & Vojta–Belyi Geometry -/

private theorem isCoprime_X_sub_C_of_eval_ne_zero_zpc {f : Polynomial ℚ} {r : ℚ}
    (h : f.eval r ≠ 0) : IsCoprime f (Polynomial.X - Polynomial.C r) := by
  have hdvd : Polynomial.X - Polynomial.C r ∣ f - Polynomial.C (f.eval r) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨Polynomial.C (f.eval r)⁻¹, -Polynomial.C (f.eval r)⁻¹ * Q, ?_⟩
  have h1 : f - (Polynomial.X - Polynomial.C r) * Q = Polynomial.C (f.eval r) := by
    rw [← hQ]; ring
  calc Polynomial.C (f.eval r)⁻¹ * f + (-Polynomial.C (f.eval r)⁻¹ * Q) * (Polynomial.X - Polynomial.C r)
      = Polynomial.C (f.eval r)⁻¹ * (f - (Polynomial.X - Polynomial.C r) * Q) := by ring
    _ = Polynomial.C (f.eval r)⁻¹ * Polynomial.C (f.eval r) := by rw [h1]
    _ = Polynomial.C ((f.eval r)⁻¹ * f.eval r) := (map_mul Polynomial.C _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ h, map_one]

private theorem isCoprime_mul_derivative_zpc {f g : Polynomial ℚ}
    (hf : IsCoprime f (Polynomial.derivative f))
    (hg : IsCoprime g (Polynomial.derivative g))
    (hfg : IsCoprime f g) :
    IsCoprime (f * g) (Polynomial.derivative (f * g)) := by
  rw [Polynomial.derivative_mul]
  refine IsCoprime.mul_left ?_ ?_
  · have h1 : IsCoprime f (Polynomial.derivative f * g) := hf.mul_right hfg
    rcases h1 with ⟨A, B, hAB⟩
    exact ⟨A - B * Polynomial.derivative g, B, by linear_combination hAB⟩
  · have h1 : IsCoprime g (f * Polynomial.derivative g) := hfg.symm.mul_right hg
    rcases h1 with ⟨A, B, hAB⟩
    exact ⟨A - B * Polynomial.derivative f, B, by linear_combination hAB⟩

private theorem squarefree_of_isCoprime_derivative_zpc {f : Polynomial ℚ}
    (h : IsCoprime f (Polynomial.derivative f)) : Squarefree f := by
  intro u hu
  rcases hu with ⟨w, hw⟩
  rcases h with ⟨A, B, hAB⟩
  have hu_f : u ∣ f := ⟨u * w, by rw [hw]; ring⟩
  have hu_f' : u ∣ Polynomial.derivative f := by
    rw [hw, Polynomial.derivative_mul, Polynomial.derivative_mul]
    exact ⟨2 * Polynomial.derivative u * w + u * Polynomial.derivative w, by ring⟩
  have hu_one : u ∣ 1 := by
    rw [← hAB]
    exact dvd_add (dvd_mul_of_dvd_right hu_f A) (dvd_mul_of_dvd_right hu_f' B)
  exact isUnit_of_dvd_one hu_one

private theorem sigma_poly_spec_zpc (e : ℕ) :
    let σP : Polynomial ℚ := ∑ i ∈ Finset.range (2 * e + 1), Polynomial.X ^ i
    (Polynomial.X - 1) * σP = Polynomial.X ^ (2 * e + 1) - 1 ∧
    σP.eval 0 = 1 ∧
    σP.eval 1 = (2 * e + 1 : ℚ) ∧
    σP.natDegree = 2 * e ∧
    σP.leadingCoeff = 1 := by
  intro σP
  have hmul : (Polynomial.X - 1) * σP = Polynomial.X ^ (2 * e + 1) - 1 := by
    dsimp only [σP]
    have h := geom_sum_mul (Polynomial.X : Polynomial ℚ) (2 * e + 1)
    linear_combination h
  have hev0 : σP.eval 0 = 1 := by
    dsimp only [σP]
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_range_succ']
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, pow_zero, zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, zero_add]
  have hev1 : σP.eval 1 = (2 * e + 1 : ℚ) := by
    dsimp only [σP]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
  have hmonic : σP.Monic ∧ σP.natDegree = 2 * e := by
    have hsplit : σP = Polynomial.X ^ (2 * e) + ∑ i ∈ Finset.range (2 * e), Polynomial.X ^ i := by
      dsimp only [σP]; rw [Finset.sum_range_succ, add_comm]
    have hlt_deg : (∑ i ∈ Finset.range (2 * e), (Polynomial.X : Polynomial ℚ) ^ i).degree <
        ((Polynomial.X : Polynomial ℚ) ^ (2 * e)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
    have hmon_X : ((Polynomial.X : Polynomial ℚ) ^ (2 * e)).Monic := Polynomial.monic_X_pow (2 * e)
    have hmon : σP.Monic := by
      rw [hsplit]
      exact hmon_X.add_of_left hlt_deg
    have hdeg : σP.natDegree = 2 * e := by
      rw [hsplit, Polynomial.natDegree_add_eq_left_of_degree_lt hlt_deg, Polynomial.natDegree_X_pow]
    exact ⟨hmon, hdeg⟩
  exact ⟨hmul, hev0, hev1, hmonic.2, hmonic.1.leadingCoeff⟩

/-- Universal pure-`ℚ[X]` trinomial separability for ALL `e ≥ 1` and ALL `k > 0`:
`F_{e,k}(X) = (∑_{i ≤ 2e} X^i) + C k` is coprime to its derivative `F_{e,k}'` and to `X, X - 1, σ_{2e}(X)`. -/
theorem sigma_add_const_isCoprime_derivative (e : ℕ) (he : 1 ≤ e) (k : ℚ) (hk : 0 < k) :
    let σP : Polynomial ℚ := ∑ i ∈ Finset.range (2 * e + 1), Polynomial.X ^ i
    let F : Polynomial ℚ := σP + Polynomial.C k
    IsCoprime F (Polynomial.derivative F) ∧
    IsCoprime F Polynomial.X ∧ IsCoprime F (Polynomial.X - 1) ∧ IsCoprime F σP := by
  intro σP F
  obtain ⟨hmul, hev0, hev1, _, _⟩ := sigma_poly_spec_zpc e
  set P : Polynomial ℚ := (Polynomial.X - 1) * F
  have hP_eq : P = Polynomial.X ^ (2 * e + 1) + Polynomial.C k * Polynomial.X -
      Polynomial.C (k + 1) := by
    dsimp only [P, F]
    rw [mul_add, hmul, map_add, map_one]
    ring
  have hP'_eq : Polynomial.derivative P =
      Polynomial.C ((2 * e + 1 : ℚ)) * Polynomial.X ^ (2 * e) + Polynomial.C k := by
    rw [hP_eq, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_C, sub_zero]
    push_cast; ring
  set a : ℚ := (2 * e : ℚ) * k
  set b : ℚ := (2 * e + 1 : ℚ) * (k + 1)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  set r : ℚ := b / a
  have hr_pos : 0 < r := div_pos hb_pos ha_pos
  have hlin : Polynomial.C ((2 * e + 1 : ℚ)) * P - Polynomial.X * Polynomial.derivative P =
      Polynomial.C a * (Polynomial.X - Polynomial.C r) := by
    rw [hP'_eq, hP_eq]
    have har : a * r = b := mul_div_cancel₀ b ha_pos.ne'
    have hCa : Polynomial.C a * Polynomial.C r = Polynomial.C b := by
      rw [← map_mul, har]
    have hmul_c : Polynomial.C a = Polynomial.C (2 * e + 1 : ℚ) * Polynomial.C k - Polynomial.C k := by
      rw [← map_mul, ← map_sub]; congr 1; dsimp only [a]; ring
    have hCb : Polynomial.C b = Polynomial.C (2 * e + 1 : ℚ) * Polynomial.C (k + 1) := by
      rw [← map_mul]
    rw [mul_sub (Polynomial.C a : Polynomial ℚ), hCa, hmul_c, hCb]
    have hXpow : (Polynomial.X : Polynomial ℚ) * Polynomial.X ^ (2 * e) = Polynomial.X ^ (2 * e + 1) := by
      rw [pow_succ']
    linear_combination -Polynomial.C (2 * e + 1 : ℚ) * hXpow
  have hP'_r_ne : (Polynomial.derivative P).eval r ≠ 0 := by
    rw [hP'_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hpos : 0 < (2 * (e : ℚ) + 1) * r ^ (2 * e) + k := by positivity
    exact hpos.ne'
  have hcop_P'L : IsCoprime (Polynomial.derivative P) (Polynomial.X - Polynomial.C r) :=
    isCoprime_X_sub_C_of_eval_ne_zero_zpc hP'_r_ne
  have hcop_PP' : IsCoprime P (Polynomial.derivative P) := by
    rcases hcop_P'L with ⟨A, B, hAB⟩
    have hXsub : Polynomial.X - Polynomial.C r =
        Polynomial.C a⁻¹ * (Polynomial.C (2 * e + 1 : ℚ) * P - Polynomial.X * Polynomial.derivative P) := by
      rw [hlin, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha_pos.ne', map_one, one_mul]
    rw [hXsub] at hAB
    refine ⟨B * Polynomial.C a⁻¹ * Polynomial.C (2 * e + 1 : ℚ),
      A - B * Polynomial.C a⁻¹ * Polynomial.X, ?_⟩
    linear_combination hAB
  have hcop_FF' : IsCoprime F (Polynomial.derivative F) := by
    rcases hcop_PP' with ⟨A, B, hAB⟩
    have hP'_mul : Polynomial.derivative P = F + (Polynomial.X - 1) * Polynomial.derivative F := by
      dsimp only [P]
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_one, sub_zero, one_mul]
    rw [hP'_mul] at hAB
    dsimp only [P] at hAB
    exact ⟨A * (Polynomial.X - 1) + B, B * (Polynomial.X - 1), by linear_combination hAB⟩
  have hcop_FX : IsCoprime F Polynomial.X := by
    have h1 := isCoprime_X_sub_C_of_eval_ne_zero_zpc (f := F) (r := 0) (by
      dsimp only [F]; rw [Polynomial.eval_add, Polynomial.eval_C]; dsimp only [σP]; rw [hev0]; linarith)
    simpa only [Polynomial.C_0, sub_zero] using h1
  have hcop_FX1 : IsCoprime F (Polynomial.X - 1) := by
    have h1 := isCoprime_X_sub_C_of_eval_ne_zero_zpc (f := F) (r := 1) (by
      dsimp only [F]; rw [Polynomial.eval_add, Polynomial.eval_C]; dsimp only [σP]; rw [hev1]
      have hpos : (0 : ℚ) < 2 * (e : ℚ) + 1 + k := by positivity
      exact hpos.ne')
    simpa only [Polynomial.C_1] using h1
  have hcop_Fσ : IsCoprime F σP := by
    refine ⟨Polynomial.C k⁻¹, -Polynomial.C k⁻¹, ?_⟩
    calc Polynomial.C k⁻¹ * F + -Polynomial.C k⁻¹ * σP
        = Polynomial.C k⁻¹ * (F - σP) := by ring
      _ = Polynomial.C k⁻¹ * Polynomial.C k := by dsimp only [F]; congr 1; ring
      _ = Polynomial.C (k⁻¹ * k) := (map_mul Polynomial.C _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hk.ne', map_one]
  exact ⟨hcop_FF', hcop_FX, hcop_FX1, hcop_Fσ⟩

/-- 5-line pure-`Polynomial ℚ` Hirzebruch `𝔽_{2e₀}` constant-`k` curve exclusion for ALL `e₀ ≥ 1, k₀ > 0`:
`F_{e₀, k₀}(q(t)) = C c * s(t) * v(t)^2 → v ∣ q' ∧ v.natDegree ≤ q.natDegree - 1`. -/
theorem hirzebruch_F2e0_poly_param_square_degree_bound
    (e₀ : ℕ) (he₀ : 1 ≤ e₀) (k₀ c : ℚ) (hk₀ : 0 < k₀) (hc : c ≠ 0)
    (q s v : Polynomial ℚ) (hq : 1 ≤ q.natDegree) (hv : v ≠ 0)
    (heq : ((∑ i ∈ Finset.range (2 * e₀ + 1), Polynomial.X ^ i) + Polynomial.C k₀).comp q =
      Polynomial.C c * s * v ^ 2) :
    v ∣ Polynomial.derivative q ∧ v.natDegree ≤ q.natDegree - 1 := by
  set F : Polynomial ℚ := (∑ i ∈ Finset.range (2 * e₀ + 1), Polynomial.X ^ i) + Polynomial.C k₀
  obtain ⟨A, B, hAB⟩ := (sigma_add_const_isCoprime_derivative e₀ he₀ k₀ hk₀).1
  have hcop_comp : IsCoprime (F.comp q) ((Polynomial.derivative F).comp q) := by
    refine ⟨A.comp q, B.comp q, ?_⟩
    have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp q) hAB
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.one_comp] at hcomp
    exact hcomp
  have hv_dvd_Fq : v ∣ F.comp q := ⟨Polynomial.C c * s * v, by rw [heq]; ring⟩
  have hv_cop : IsCoprime v ((Polynomial.derivative F).comp q) := by
    rcases hcop_comp with ⟨A', B', hAB'⟩
    rcases hv_dvd_Fq with ⟨w, hw⟩
    exact ⟨A' * w, B', by linear_combination hAB' - A' * hw⟩
  have hv_dvd_deriv : v ∣ (Polynomial.derivative F).comp q * Polynomial.derivative q := by
    rw [mul_comm, ← Polynomial.derivative_comp, heq, Polynomial.derivative_mul,
      Polynomial.derivative_pow]
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_right ⟨v, sq v⟩ _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _) _
  have hv_dvd_q' : v ∣ Polynomial.derivative q := hv_cop.dvd_of_dvd_mul_left hv_dvd_deriv
  have hq'_ne : Polynomial.derivative q ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff (q.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hq] at hcoeff
    have hlc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hq0; rw [hq0, Polynomial.natDegree_zero] at hq; omega)
    have hdeg_ne : ((q.natDegree : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hlc hdeg_ne (by simpa only [Nat.cast_sub hq, Nat.cast_one, sub_add_cancel] using hcoeff)
  have hdeg_le : v.natDegree ≤ q.natDegree - 1 :=
    le_trans (Polynomial.natDegree_le_of_dvd hv_dvd_q' hq'_ne) (Polynomial.natDegree_derivative_le q)
  have _ := hc; have _ := hv
  exact ⟨hv_dvd_q', hdeg_le⟩

/-- Pure algebraic-geometric Vojta–Belyi box predicate on `(ℙ¹)^m` (zero OPN / `σ` mention). -/
@[expose] def InVojtaBox (η : ℝ) (dTot g r : ℕ) : Prop :=
  (1 - η) * (dTot : ℝ) ≥ (2 * (g : ℝ) - 2 + (r : ℝ))

/-- Exact zero Vojta excess on every OPN curve `W_{e, k} ⊂ (ℙ¹)^2` (`d₀ + d₁ = 4e + 1 = 2g - 2 + r`). -/
theorem opn_curve_W_ek_zero_vojta_excess (e : ℕ) (he : 1 ≤ e) (k : ℚ) (hk : 0 < k) :
    (let σP : Polynomial ℚ := ∑ i ∈ Finset.range (2 * e + 1), Polynomial.X ^ i
     let B : Polynomial ℚ := Polynomial.X * (Polynomial.X - 1) * σP * (σP + Polynomial.C k)
     Squarefree B ∧ B.natDegree = 4 * e + 2) ∧
    ∀ η : ℝ, 0 < η → ¬ InVojtaBox η (4 * e + 1) 0 (4 * e + 3) := by
  constructor
  · intro σP B
    set F : Polynomial ℚ := σP + Polynomial.C k
    obtain ⟨hmul, hev0, hev1, hdeg_σ, hlc_σ⟩ := sigma_poly_spec_zpc e
    obtain ⟨hcop_FF', hcop_FX, hcop_FX1, hcop_Fσ⟩ := sigma_add_const_isCoprime_derivative e he k hk
    -- Separability of `σP`: from `(X - 1) * σP = X ^ (2*e + 1) - 1`.
    have hcop_σσ' : IsCoprime σP (Polynomial.derivative σP) := by
      set Q : Polynomial ℚ := Polynomial.X ^ (2 * e + 1) - 1
      have hQ' : Polynomial.derivative Q = Polynomial.C ((2 * e + 1 : ℚ)) * Polynomial.X ^ (2 * e) := by
        dsimp only [Q]
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero]
        push_cast; ring
      have hcop_QQ' : IsCoprime Q (Polynomial.derivative Q) := by
        have hne : (2 * (e : ℚ) + 1) ≠ 0 := by positivity
        refine ⟨-1, Polynomial.C (2 * (e : ℚ) + 1)⁻¹ * Polynomial.X, ?_⟩
        rw [hQ']
        have hXpow : (Polynomial.X : Polynomial ℚ) * Polynomial.X ^ (2 * e) = Polynomial.X ^ (2 * e + 1) := by
          rw [pow_succ']
        have hinv : Polynomial.C (2 * (e : ℚ) + 1)⁻¹ * Polynomial.C (2 * (e : ℚ) + 1) = 1 := by
          rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), inv_mul_cancel₀ hne, Polynomial.C_1]
        dsimp only [Q]
        calc -1 * (Polynomial.X ^ (2 * e + 1) - 1) +
              Polynomial.C (2 * (e : ℚ) + 1)⁻¹ * Polynomial.X *
                (Polynomial.C (2 * (e : ℚ) + 1) * Polynomial.X ^ (2 * e))
            = -(Polynomial.X ^ (2 * e + 1) - 1) +
              (Polynomial.C (2 * (e : ℚ) + 1)⁻¹ * Polynomial.C (2 * (e : ℚ) + 1)) *
                (Polynomial.X * Polynomial.X ^ (2 * e)) := by ring
          _ = 1 := by rw [hinv, one_mul, hXpow]; ring
      rcases hcop_QQ' with ⟨A, B', hAB⟩
      have hQ_eq : Q = (Polynomial.X - 1) * σP := hmul.symm
      have hQ'_mul : Polynomial.derivative Q = σP + (Polynomial.X - 1) * Polynomial.derivative σP := by
        rw [hQ_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_one, sub_zero, one_mul]
      rw [hQ'_mul, hQ_eq] at hAB
      exact ⟨A * (Polynomial.X - 1) + B', B' * (Polynomial.X - 1), by linear_combination hAB⟩
    have hcop_X_X1 : IsCoprime (Polynomial.X : Polynomial ℚ) (Polynomial.X - 1) :=
      ⟨1, -1, by ring⟩
    have hcop_σX : IsCoprime σP Polynomial.X := by
      have h1 := isCoprime_X_sub_C_of_eval_ne_zero_zpc (f := σP) (r := 0) (by
        dsimp only [σP]; rw [hev0]; norm_num)
      simpa only [Polynomial.C_0, sub_zero] using h1
    have hcop_σX1 : IsCoprime σP (Polynomial.X - 1) := by
      have h1 := isCoprime_X_sub_C_of_eval_ne_zero_zpc (f := σP) (r := 1) (by
        dsimp only [σP]; rw [hev1]; positivity)
      simpa only [Polynomial.C_1] using h1
    have hsep_X : IsCoprime (Polynomial.X : Polynomial ℚ) (Polynomial.derivative Polynomial.X) := by
      rw [Polynomial.derivative_X]; exact ⟨0, 1, by ring⟩
    have hsep_X1 : IsCoprime (Polynomial.X - 1 : Polynomial ℚ)
        (Polynomial.derivative (Polynomial.X - 1)) := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero]
      exact ⟨0, 1, by ring⟩
    have hsep_XX1 : IsCoprime (Polynomial.X * (Polynomial.X - 1) : Polynomial ℚ)
        (Polynomial.derivative (Polynomial.X * (Polynomial.X - 1))) :=
      isCoprime_mul_derivative_zpc hsep_X hsep_X1 hcop_X_X1
    have hsep_XX1σ : IsCoprime (Polynomial.X * (Polynomial.X - 1) * σP)
        (Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) * σP)) :=
      isCoprime_mul_derivative_zpc hsep_XX1 hcop_σσ' (hcop_σX.symm.mul_left hcop_σX1.symm)
    have hsep_B : IsCoprime B (Polynomial.derivative B) :=
      isCoprime_mul_derivative_zpc hsep_XX1σ hcop_FF'
        ((hcop_FX.symm.mul_left hcop_FX1.symm).mul_left hcop_Fσ.symm)
    have hsq_B : Squarefree B := squarefree_of_isCoprime_derivative_zpc hsep_B
    -- Compute `B.natDegree = 1 + 1 + 2*e + 2*e = 4*e + 2`.
    have hσ_ne : σP ≠ 0 := by
      intro h0
      have h0' : (∑ i ∈ Finset.range (2 * e + 1), (Polynomial.X : Polynomial ℚ) ^ i) = 0 := h0
      rw [h0', Polynomial.eval_zero] at hev0; norm_num at hev0
    have hF_deg : F.natDegree = 2 * e := by
      dsimp only [F]
      have hlt : (Polynomial.C k).degree < σP.degree := by
        rw [Polynomial.degree_eq_natDegree hσ_ne, hdeg_σ]
        exact lt_of_le_of_lt Polynomial.degree_C_le
          (WithBot.coe_lt_coe.mpr (show 0 < 2 * e by omega))
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hdeg_σ]
    have hF_ne : F ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
    have hX_ne : (Polynomial.X : Polynomial ℚ) ≠ 0 := Polynomial.X_ne_zero
    have hX1_ne : (Polynomial.X - 1 : Polynomial ℚ) ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
    have hX1_deg : (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C 1
    have hdeg_B : B.natDegree = 4 * e + 2 := by
      dsimp only [B]
      rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hX_ne hX1_ne) hσ_ne) hF_ne,
        Polynomial.natDegree_mul (mul_ne_zero hX_ne hX1_ne) hσ_ne,
        Polynomial.natDegree_mul hX_ne hX1_ne,
        Polynomial.natDegree_X, hX1_deg, hdeg_σ, hF_deg]
      omega
    exact ⟨hsq_B, hdeg_B⟩
  · intro η hη hbox
    unfold InVojtaBox at hbox
    have hD_pos : (0 : ℝ) < ((4 * e + 1 : ℕ) : ℝ) := by positivity
    push_cast at hbox
    nlinarith

/-- Dim-3 OPN chain Vojta excess dichotomy (**ORACLE 2 FIX**: strictly integer `c₁ : ℕ, 1 ≤ c₁`
with explicit composite-boundary separability): excess is `0` iff `c₁ ∉ {1, 2*e₁ + 1}`,
and exact excess `+1` at `c₁ = 1` or `c₁ = 2*e₁ + 1` (collision of `x₂(0)=1` or `x₂(1)=1`). -/
theorem opn_chain_dim3_vojta_excess_dichotomy (e₁ e₀ c₁ : ℕ) (he₁ : 1 ≤ e₁) (he₀ : 1 ≤ e₀)
    (hc₁ : 1 ≤ c₁) :
    let σ₁ : Polynomial ℚ := ∑ i ∈ Finset.range (2 * e₁ + 1), Polynomial.X ^ i
    (σ₁.eval 0 = (c₁ : ℚ) ↔ c₁ = 1) ∧
    (σ₁.eval 1 = (c₁ : ℚ) ↔ c₁ = 2 * e₁ + 1) ∧
    (c₁ ≠ 1 → c₁ ≠ 2 * e₁ + 1 →
      ∀ η : ℝ, 0 < η → ¬ InVojtaBox η (8 * e₁ * e₀ + 4 * e₁ + 1) 0 (8 * e₁ * e₀ + 4 * e₁ + 3)) ∧
    ((c₁ = 1 ∨ c₁ = 2 * e₁ + 1) →
      ∀ η : ℝ, 0 < η → η ≤ 1 / (8 * e₁ * e₀ + 4 * e₁ + 1 : ℝ) →
        InVojtaBox η (8 * e₁ * e₀ + 4 * e₁ + 1) 0 (8 * e₁ * e₀ + 4 * e₁ + 2)) := by
  intro σ₁
  obtain ⟨_, hev0, hev1, _, _⟩ := sigma_poly_spec_zpc e₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hev0]; constructor
    · intro h; exact Nat.cast_injective (R := ℚ) h.symm
    · rintro rfl; simp
  · rw [hev1]
    have hcast : (2 * (e₁ : ℚ) + 1) = ((2 * e₁ + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]
    constructor
    · intro h; exact Nat.cast_injective (R := ℚ) h.symm
    · rintro rfl; rfl
  · intro _ _ η hη hbox
    unfold InVojtaBox at hbox
    have hD_pos : (0 : ℝ) < (8 * (e₁ : ℝ) * (e₀ : ℝ) + 4 * (e₁ : ℝ) + 1) := by positivity
    push_cast at hbox
    nlinarith
  · intro _ η _ hη_le
    unfold InVojtaBox
    have hD_pos : (0 : ℝ) < (8 * (e₁ : ℝ) * (e₀ : ℝ) + 4 * (e₁ : ℝ) + 1) := by positivity
    have hmul : η * (8 * (e₁ : ℝ) * (e₀ : ℝ) + 4 * (e₁ : ℝ) + 1) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hη_le hD_pos.le
      rwa [one_div_mul_cancel hD_pos.ne'] at h1
    push_cast
    linarith

/-- True geometric Wall-2 dim-2 minimal-exception statement (replacing the refuted
`MinimalJointRadicalException2Stmt`): finite curve family in `Box_{JRB,2}(η)` (`g ∈ {0, 1}`). -/
@[expose] def MinimalVojtaBelyiDim2Stmt : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ (C : ℝ) (M : ℕ) (curves : Finset (MvPolynomial (Fin 2) ℚ)),
      0 < C ∧ (∀ F ∈ curves, F ≠ 0) ∧
      ∀ (a b c : Fin 2 → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        (∀ i, M < c i) →
        (∀ F ∈ curves, MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) F ≠ 0) →
        (∏ i : Fin 2, (c i : ℝ)) ^ (1 - η) ≤
          C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ)

/-! ### Block 2 (`F4B-1`, AIRTIGHT — PRIORITY #1 HEADLINE!) — Pure-`Polynomial ℚ` Belyi–Granville & 0-`Poly` Closure of `ω(d) = 3, e₀ = 2, g = 1, q₀ = q_max` -/

/-- Pure algebraic critical-value containment predicate over `ℚ[X]`:
`Φ'` divides a power of `∏ s ∈ S, (Φ - C s)`. -/
@[expose] def CritIn (Φ : Polynomial ℚ) (S : Finset ℚ) : Prop :=
  ∃ m : ℕ, Polynomial.derivative Φ ∣ (∏ s ∈ S, (Φ - Polynomial.C s)) ^ m

private theorem critIn_mono_zpc {Φ : Polynomial ℚ} {S T : Finset ℚ} (hST : S ⊆ T)
    (h : CritIn Φ S) : CritIn Φ T := by
  rcases h with ⟨m, hm⟩
  refine ⟨m, dvd_trans hm (pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset S T _ hST) m)⟩

private theorem critIn_comp_affine_zpc {Φ : Polynomial ℚ} {S : Finset ℚ} {a b : ℚ}
    (ha : a ≠ 0) (h : CritIn Φ S) :
    let L : Polynomial ℚ := Polynomial.C a * Polynomial.X + Polynomial.C b
    CritIn (L.comp Φ) (S.image (fun s ↦ a * s + b)) ∧
    (L.comp Φ).natDegree = Φ.natDegree ∧
    ∀ s : ℚ, L.comp Φ - Polynomial.C (a * s + b) = Polynomial.C a * (Φ - Polynomial.C s) := by
  intro L
  have hL_comp : L.comp Φ = Polynomial.C a * Φ + Polynomial.C b := by
    dsimp only [L]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  have hL_sub : ∀ s : ℚ, L.comp Φ - Polynomial.C (a * s + b) =
      Polynomial.C a * (Φ - Polynomial.C s) := by
    intro s
    rw [hL_comp, map_add, map_mul]; ring
  have hL_deriv : Polynomial.derivative (L.comp Φ) = Polynomial.C a * Polynomial.derivative Φ := by
    rw [hL_comp, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_C, add_zero]
  have hL_deg : (L.comp Φ).natDegree = Φ.natDegree := by
    rw [hL_comp]
    by_cases hΦ0 : Φ.natDegree = 0
    · have hΦc : Φ = Polynomial.C (Φ.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hΦ0
      rw [hΦ0]
      rw [hΦc, ← map_mul, ← map_add, Polynomial.natDegree_C]
    · have hΦne : Φ ≠ 0 := fun h0 ↦ hΦ0 (by rw [h0, Polynomial.natDegree_zero])
      have hmul_deg : (Polynomial.C a * Φ).natDegree = Φ.natDegree :=
        Polynomial.natDegree_C_mul ha
      have hmul_ne : Polynomial.C a * Φ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr ha) hΦne
      have hlt : (Polynomial.C b).degree < (Polynomial.C a * Φ).degree := by
        rw [Polynomial.degree_eq_natDegree hmul_ne, hmul_deg]
        exact lt_of_le_of_lt Polynomial.degree_C_le
          (WithBot.coe_lt_coe.mpr (show 0 < Φ.natDegree by omega))
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hmul_deg]
  have hinj : Function.Injective (fun s : ℚ ↦ a * s + b) := fun x y hxy ↦
    mul_left_cancel₀ ha (by linarith)
  have hprod : ∏ t ∈ S.image (fun s ↦ a * s + b), (L.comp Φ - Polynomial.C t) =
      Polynomial.C (a ^ S.card) * ∏ s ∈ S, (Φ - Polynomial.C s) := by
    rw [Finset.prod_image (fun x _ y _ hxy ↦ hinj hxy)]
    calc ∏ s ∈ S, (L.comp Φ - Polynomial.C (a * s + b))
        = ∏ s ∈ S, (Polynomial.C a * (Φ - Polynomial.C s)) :=
          Finset.prod_congr rfl fun s _ ↦ hL_sub s
      _ = (∏ _s ∈ S, Polynomial.C a) * ∏ s ∈ S, (Φ - Polynomial.C s) := Finset.prod_mul_distrib
      _ = Polynomial.C (a ^ S.card) * ∏ s ∈ S, (Φ - Polynomial.C s) := by
          rw [Finset.prod_const, map_pow]
  have hcrit : CritIn (L.comp Φ) (S.image (fun s ↦ a * s + b)) := by
    rcases h with ⟨m, q, hq⟩
    refine ⟨m, Polynomial.C (a ^ (S.card * m) * a⁻¹) * q, ?_⟩
    rw [hprod, mul_pow, ← map_pow, ← pow_mul, hq, hL_deriv]
    have hinv : Polynomial.C a * Polynomial.C (a ^ (S.card * m) * a⁻¹) =
        Polynomial.C (a ^ (S.card * m)) := by
      rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
      congr 1; field_simp [ha]
    calc Polynomial.C (a ^ (S.card * m)) * (Polynomial.derivative Φ * q)
        = (Polynomial.C a * Polynomial.C (a ^ (S.card * m) * a⁻¹)) * (Polynomial.derivative Φ * q) := by
          rw [hinv]
      _ = Polynomial.C a * Polynomial.derivative Φ * (Polynomial.C (a ^ (S.card * m) * a⁻¹) * q) := by
          ring
  exact ⟨hcrit, hL_deg, hL_sub⟩

private theorem poly_sub_eval_dvd_comp_zpc (B Ψ : Polynomial ℚ) (s : ℚ) :
    Ψ - Polynomial.C s ∣ B.comp Ψ - Polynomial.C (B.eval s) := by
  have hdvd : Polynomial.X - Polynomial.C s ∣ B - Polynomial.C (B.eval s) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨Q.comp Ψ, ?_⟩
  have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp Ψ) hQ
  simpa only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp]
    using hcomp

private theorem critIn_belyi_step_zpc {Ψ : Polynomial ℚ} {S : Finset ℚ} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h0 : (0 : ℚ) ∈ S) (h1 : (1 : ℚ) ∈ S)
    (hr : ((a : ℚ) / ((a + b : ℚ))) ∈ S) (hΨ : CritIn Ψ S) :
    let c : ℚ := ((a + b : ℚ) ^ (a + b)) / ((a : ℚ) ^ a * (b : ℚ) ^ b)
    let B : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ a * (1 - Polynomial.X) ^ b
    CritIn (B.comp Ψ) (S.image B.eval) ∧
    (S.image B.eval).card ≤ S.card - 1 ∧
    (B.comp Ψ).natDegree = (a + b) * Ψ.natDegree ∧
    ∀ s : ℚ, Ψ - Polynomial.C s ∣ B.comp Ψ - Polynomial.C (B.eval s) := by
  intro c B
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hab_pos : (0 : ℚ) < (a + b : ℚ) := by positivity
  have hc_pos : 0 < c := by positivity
  set r : ℚ := (a : ℚ) / (a + b : ℚ)
  have hB_eval0 : B.eval 0 = 0 := by
    dsimp only [B]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, zero_pow (by omega : a ≠ 0), mul_zero, zero_mul]
  have hB_eval1 : B.eval 1 = 0 := by
    dsimp only [B]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, sub_self, zero_pow (by omega : b ≠ 0), mul_zero]
  have hB_evalr : B.eval r = 1 := by
    dsimp only [B, c, r]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one]
    have h1mr : 1 - (a : ℚ) / (a + b : ℚ) = (b : ℚ) / (a + b : ℚ) := by
      field_simp [hab_pos.ne']; ring
    rw [h1mr, div_pow, div_pow, pow_add]
    field_simp [ha_pos.ne', hb_pos.ne', hab_pos.ne']
  have hB_deg : B.natDegree = a + b := by
    have h1mX_deg : (1 - Polynomial.X : Polynomial ℚ).natDegree = 1 := by
      have h1 : (1 - Polynomial.X : Polynomial ℚ) = -(Polynomial.X - Polynomial.C 1) := by
        rw [Polynomial.C_1]; ring
      rw [h1, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    have h1mX_ne : (1 - Polynomial.X : Polynomial ℚ) ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
    dsimp only [B]
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_pos.ne')
          (pow_ne_zero a Polynomial.X_ne_zero)) (pow_ne_zero b h1mX_ne),
      Polynomial.natDegree_C_mul hc_pos.ne', Polynomial.natDegree_X_pow,
      Polynomial.natDegree_pow, h1mX_deg, mul_one]
  have hcomp_deg : (B.comp Ψ).natDegree = (a + b) * Ψ.natDegree := by
    rw [Polynomial.natDegree_comp, hB_deg]
  have hcard : (S.image B.eval).card ≤ S.card - 1 := by
    have hsub : S.image B.eval ⊆ (S.erase 1).image B.eval := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      by_cases hs1 : s = 1
      · subst hs1
        exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨by norm_num, h0⟩, by rw [hB_eval0, hB_eval1]⟩
      · exact Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hs1, hs⟩, rfl⟩
    calc (S.image B.eval).card ≤ ((S.erase 1).image B.eval).card := Finset.card_le_card hsub
      _ ≤ (S.erase 1).card := Finset.card_image_le
      _ = S.card - 1 := Finset.card_erase_of_mem h1
  -- Derivative identity: `B' = C c * X^(a-1) * (1 - X)^(b-1) * (C a - C (a+b) * X)`.
  have hB'_eq : Polynomial.derivative B =
      Polynomial.C c * Polynomial.X ^ (a - 1) * (1 - Polynomial.X) ^ (b - 1) *
        (Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Polynomial.X) := by
    dsimp only [B]
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
    have hXa : (Polynomial.X : Polynomial ℚ) ^ a = Polynomial.X ^ (a - 1) * Polynomial.X := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    have h1Xb : (1 - Polynomial.X : Polynomial ℚ) ^ b =
        (1 - Polynomial.X) ^ (b - 1) * (1 - Polynomial.X) := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    have hCab : Polynomial.C (a + b : ℚ) = Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) := map_add _ _ _
    rw [hCab]
    conv_lhs => rw [h1Xb, hXa]
    ring
  -- Check `CritIn (B.comp Ψ) (S.image B.eval)`.
  set T : Finset ℚ := S.image B.eval
  set P_T : Polynomial ℚ := ∏ t ∈ T, (B.comp Ψ - Polynomial.C t)
  have h0_mem_T : (0 : ℚ) ∈ T := Finset.mem_image.mpr ⟨0, h0, hB_eval0⟩
  have h1_mem_T : (1 : ℚ) ∈ T := Finset.mem_image.mpr ⟨r, hr, hB_evalr⟩
  have hBΨ_dvd_PT : B.comp Ψ ∣ P_T := by
    have h := Finset.dvd_prod_of_mem (fun t ↦ B.comp Ψ - Polynomial.C t) h0_mem_T
    simpa only [Polynomial.C_0, sub_zero] using h
  have hBΨ1_dvd_PT : B.comp Ψ - 1 ∣ P_T := by
    have h := Finset.dvd_prod_of_mem (fun t ↦ B.comp Ψ - Polynomial.C t) h1_mem_T
    simpa only [Polynomial.C_1] using h
  have hBΨ_eq : B.comp Ψ = Polynomial.C c * Ψ ^ a * (1 - Ψ) ^ b := by
    dsimp only [B]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp]
  have hΨ_dvd_BΨ : Ψ ∣ B.comp Ψ := by
    rw [hBΨ_eq]
    have h1 : Ψ ∣ Ψ ^ a := dvd_pow_self Ψ (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
  have h1Ψ_dvd_BΨ : 1 - Ψ ∣ B.comp Ψ := by
    rw [hBΨ_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self (1 - Ψ) (by omega)) _
  have hlin_dvd_BΨ1 : Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ ∣ B.comp Ψ - 1 := by
    have hd := poly_sub_eval_dvd_comp_zpc B Ψ r
    rw [hB_evalr, Polynomial.C_1] at hd
    have hlin_eq : Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ =
        -Polynomial.C (a + b : ℚ) * (Ψ - Polynomial.C r) := by
      have har : (a + b : ℚ) * r = (a : ℚ) := mul_div_cancel₀ (a : ℚ) hab_pos.ne'
      have hC : Polynomial.C (a + b : ℚ) * Polynomial.C r = Polynomial.C (a : ℚ) := by
        rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), har]
      rw [mul_sub]
      linear_combination -hC
    rw [hlin_eq]
    have hunit : IsUnit (-Polynomial.C (a + b : ℚ)) := by
      refine isUnit_iff_exists_inv.mpr ⟨-Polynomial.C (a + b : ℚ)⁻¹, ?_⟩
      rw [neg_mul_neg, ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ),
        mul_inv_cancel₀ hab_pos.ne', Polynomial.C_1]
    exact hunit.mul_left_dvd.mpr hd
  have hB'comp_dvd : (Polynomial.derivative B).comp Ψ ∣ P_T ^ (a + b) := by
    rw [hB'_eq]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp]
    have h1 : Ψ ^ (a - 1) ∣ P_T ^ (a - 1) := pow_dvd_pow_of_dvd (dvd_trans hΨ_dvd_BΨ hBΨ_dvd_PT) _
    have h2 : (1 - Ψ) ^ (b - 1) ∣ P_T ^ (b - 1) :=
      pow_dvd_pow_of_dvd (dvd_trans h1Ψ_dvd_BΨ hBΨ_dvd_PT) _
    have h3 : Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ ∣ P_T :=
      dvd_trans hlin_dvd_BΨ1 hBΨ1_dvd_PT
    have hunit : IsUnit (Polynomial.C c) :=
      isUnit_iff_exists_inv.mpr ⟨Polynomial.C c⁻¹, by
        rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_inv_cancel₀ hc_pos.ne', Polynomial.C_1]⟩
    have hprod_dvd : Ψ ^ (a - 1) * (1 - Ψ) ^ (b - 1) *
        (Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ) ∣ P_T ^ (a - 1 + (b - 1) + 1) := by
      rw [pow_add, pow_add, pow_one]
      exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
    have hexp_le : a - 1 + (b - 1) + 1 ≤ a + b := by omega
    have hcomb := dvd_trans hprod_dvd (pow_dvd_pow P_T hexp_le)
    rw [mul_assoc (Polynomial.C c), mul_assoc (Polynomial.C c)]
    exact hunit.mul_left_dvd.mpr hcomb
  have hΨ'_dvd : ∃ k : ℕ, Polynomial.derivative Ψ ∣ P_T ^ k := by
    rcases hΨ with ⟨m, hm⟩
    have hprod_S : ∏ s ∈ S, (Ψ - Polynomial.C s) ∣ P_T ^ S.card := by
      have h1 : ∏ s ∈ S, (Ψ - Polynomial.C s) ∣ ∏ _s ∈ S, P_T := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_
        have hd1 := poly_sub_eval_dvd_comp_zpc B Ψ s
        have hd2 : B.comp Ψ - Polynomial.C (B.eval s) ∣ P_T :=
          Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem B.eval hs)
        exact dvd_trans hd1 hd2
      rwa [Finset.prod_const] at h1
    exact ⟨S.card * m, dvd_trans hm (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hprod_S m)⟩
  have hcrit : CritIn (B.comp Ψ) T := by
    rcases hΨ'_dvd with ⟨k, hk⟩
    refine ⟨a + b + k, ?_⟩
    rw [Polynomial.derivative_comp, pow_add, mul_comm]
    exact mul_dvd_mul hB'comp_dvd hk
  exact ⟨hcrit, hcard, hcomp_deg, poly_sub_eval_dvd_comp_zpc B Ψ⟩

private theorem critIn_reduce_by_one_zpc {Ψ F : Polynomial ℚ} {S : Finset ℚ} {s₀ : ℚ}
    (hS3 : 3 ≤ S.card) (hs₀ : s₀ ∈ S) (hF : F ∣ Ψ - Polynomial.C s₀) (hΨ : CritIn Ψ S) :
    ∃ (Ψ₁ : Polynomial ℚ) (S₁ : Finset ℚ) (s₁ : ℚ),
      CritIn Ψ₁ S₁ ∧ S₁.card ≤ S.card - 1 ∧ Ψ.natDegree ≤ Ψ₁.natDegree ∧
      s₁ ∈ S₁ ∧ F ∣ Ψ₁ - Polynomial.C s₁ := by
  -- Extract 3 distinct elements from `S` and sort them `x < y < z`.
  have h3 : ∃ x y z : ℚ, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x < y ∧ y < z := by
    have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne1
    have hne2 : (S.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega)
    obtain ⟨v, hv⟩ := hne2
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
    have hne3 : ((S.erase u).erase v).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega)
    obtain ⟨w, hw⟩ := hne3
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    rcases lt_or_gt_of_ne hvu with h1 | h1 <;>
      rcases lt_or_gt_of_ne hwu with h2 | h2 <;>
      rcases lt_or_gt_of_ne hwv with h3 | h3
    · exact ⟨w, v, u, hwS, hvS, hu, h3, h1⟩
    · exact ⟨v, w, u, hvS, hwS, hu, h3, h2⟩
    · exact ⟨v, u, w, hvS, hu, hwS, h1, h2⟩
    · exact ⟨v, u, w, hvS, hu, hwS, h1, h2⟩
    · exact ⟨w, u, v, hwS, hu, hvS, h2, h1⟩
    · exact ⟨w, u, v, hwS, hu, hvS, h2, h1⟩
    · exact ⟨u, w, v, hu, hwS, hvS, h2, h3⟩
    · exact ⟨u, v, w, hu, hvS, hwS, h1, h3⟩
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ := h3
  set d : ℚ := (z - x)⁻¹
  have hzx_pos : 0 < z - x := by linarith
  have hd_ne : d ≠ 0 := inv_ne_zero hzx_pos.ne'
  set b_aff : ℚ := -x * d
  obtain ⟨hcritL, hdegL, hsubL⟩ := critIn_comp_affine_zpc (a := d) (b := b_aff) hd_ne hΨ
  set L : Polynomial ℚ := Polynomial.C d * Polynomial.X + Polynomial.C b_aff
  set ΨL : Polynomial ℚ := L.comp Ψ
  set SL : Finset ℚ := S.image (fun s ↦ d * s + b_aff)
  have hSL_card : SL.card = S.card :=
    Finset.card_image_of_injective S fun u v huv ↦ mul_left_cancel₀ hd_ne (by linarith)
  have h0_SL : (0 : ℚ) ∈ SL := Finset.mem_image.mpr ⟨x, hx, by dsimp only [b_aff]; ring⟩
  have h1_SL : (1 : ℚ) ∈ SL := Finset.mem_image.mpr ⟨z, hz, by
    dsimp only [d, b_aff]; field_simp [hzx_pos.ne']; ring⟩
  set r : ℚ := d * y + b_aff
  have hr_SL : r ∈ SL := Finset.mem_image.mpr ⟨y, hy, rfl⟩
  have hr_pos : 0 < r := by
    have h1 : r = (y - x) / (z - x) := by dsimp only [r, d, b_aff]; field_simp [hzx_pos.ne']; ring
    rw [h1]; exact div_pos (by linarith) hzx_pos
  have hr_lt1 : r < 1 := by
    have h1 : r = (y - x) / (z - x) := by dsimp only [r, d, b_aff]; field_simp [hzx_pos.ne']; ring
    rw [h1, div_lt_one hzx_pos]; linarith
  set aN : ℕ := r.num.natAbs
  set bN : ℕ := r.den - r.num.natAbs
  have haN_pos : 1 ≤ aN := Int.natAbs_pos.mpr (Rat.num_pos.mpr hr_pos).ne'
  have hr_num_lt_den : r.num < (r.den : ℤ) := by
    have h1 := hr_lt1
    rw [← Rat.num_div_den r, div_lt_one (Nat.cast_pos.mpr r.den_pos)] at h1
    exact_mod_cast h1
  have hr_num_nn : 0 ≤ r.num := (Rat.num_pos.mpr hr_pos).le
  have hbN_pos : 1 ≤ bN := by omega
  have hr_eq_ab : r = (aN : ℚ) / ((aN + bN : ℚ)) := by
    conv_lhs => rw [← Rat.num_div_den r]
    have hnum : (aN : ℚ) = (r.num : ℚ) := by
      dsimp only [aN]; rw [← Int.cast_natCast, Int.natAbs_of_nonneg hr_num_nn]
    have hden : (aN : ℚ) + (bN : ℚ) = (r.den : ℚ) := by
      have : aN + bN = r.den := by omega
      exact_mod_cast this
    rw [← hden, hnum]
  rw [hr_eq_ab] at hr_SL
  obtain ⟨hcritB, hcardB, hdegB, hdvdB⟩ :=
    critIn_belyi_step_zpc haN_pos hbN_pos h0_SL h1_SL hr_SL hcritL
  set c : ℚ := ((aN + bN : ℚ) ^ (aN + bN)) / ((aN : ℚ) ^ aN * (bN : ℚ) ^ bN)
  set B : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ aN * (1 - Polynomial.X) ^ bN
  refine ⟨B.comp ΨL, SL.image B.eval, B.eval (d * s₀ + b_aff), hcritB, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hdegB, hdegL]; exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Finset.mem_image_of_mem B.eval (Finset.mem_image_of_mem _ hs₀)
  · have hF_L : F ∣ ΨL - Polynomial.C (d * s₀ + b_aff) := by
      rw [hsubL s₀]; exact dvd_mul_of_dvd_right hF _
    exact dvd_trans hF_L (hdvdB (d * s₀ + b_aff))

private theorem belyi_tower_phi5_add_one_zpc :
    let F : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 2
    ∃ Φ : Polynomial ℚ,
      24 ≤ Φ.natDegree ∧ CritIn Φ {0, 1} ∧ F ∣ Φ * (1 - Φ) := by
  intro F
  set C₁ : Polynomial ℚ :=
    Polynomial.C (-256 : ℚ) * Polynomial.X ^ 3 + Polynomial.C 1333 * Polynomial.X ^ 2 -
      Polynomial.C 2348 * Polynomial.X + Polynomial.C 1396
  set C₂ : Polynomial ℚ :=
    Polynomial.C (-442368 : ℚ) * Polynomial.X ^ 2 - Polynomial.C 1941875 * Polynomial.X -
      Polynomial.C 12500000
  set G₀ : Polynomial ℚ := C₂.comp (C₁.comp F)
  -- Degrees: `deg F = 4, deg C₁ = 3, deg C₂ = 2`, hence `deg G₀ = 24`.
  have hdeg_F : F.natDegree = 4 := by
    have h := (sigma_poly_spec_zpc 2).2.2.2.1
    have hFeq : F = (∑ i ∈ Finset.range 5, (Polynomial.X : Polynomial ℚ) ^ i) + Polynomial.C 1 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Polynomial.C_1, F]; ring
    rw [hFeq]
    have hσne : (∑ i ∈ Finset.range 5, (Polynomial.X : Polynomial ℚ) ^ i) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at h; omega
    have hlt : (Polynomial.C (1 : ℚ)).degree <
        (∑ i ∈ Finset.range 5, (Polynomial.X : Polynomial ℚ) ^ i).degree := by
      rw [Polynomial.degree_eq_natDegree hσne, h]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, h]
  have hdeg_C1 : C₁.natDegree = 3 := by
    have hlt : (Polynomial.C (1333 : ℚ) * Polynomial.X ^ 2 - Polynomial.C 2348 * Polynomial.X +
        Polynomial.C 1396).degree < (Polynomial.C (-256 : ℚ) * Polynomial.X ^ 3).degree := by
      rw [Polynomial.degree_C_mul_X_pow 3 (by norm_num : (-256 : ℚ) ≠ 0)]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · rw [Polynomial.degree_C_mul_X_pow 2 (by norm_num : (1333 : ℚ) ≠ 0)]; decide
        · rw [show Polynomial.C (2348 : ℚ) * Polynomial.X =
            Polynomial.C (2348 : ℚ) * Polynomial.X ^ 1 by simp,
            Polynomial.degree_C_mul_X_pow 1 (by norm_num : (2348 : ℚ) ≠ 0)]; decide
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hC1_eq : C₁ = Polynomial.C (-256 : ℚ) * Polynomial.X ^ 3 +
        (Polynomial.C 1333 * Polynomial.X ^ 2 - Polynomial.C 2348 * Polynomial.X + Polynomial.C 1396) := by
      dsimp only [C₁]; ring
    rw [hC1_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
      Polynomial.natDegree_C_mul_X_pow 3 (-256 : ℚ) (by norm_num)]
  have hdeg_C2 : C₂.natDegree = 2 := by
    have hlt : (-Polynomial.C (1941875 : ℚ) * Polynomial.X - Polynomial.C 12500000).degree <
        (Polynomial.C (-442368 : ℚ) * Polynomial.X ^ 2).degree := by
      rw [Polynomial.degree_C_mul_X_pow 2 (by norm_num : (-442368 : ℚ) ≠ 0)]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · rw [show -Polynomial.C (1941875 : ℚ) * Polynomial.X =
            -(Polynomial.C (1941875 : ℚ) * Polynomial.X ^ 1) by ring,
          Polynomial.degree_neg,
          Polynomial.degree_C_mul_X_pow 1 (by norm_num : (1941875 : ℚ) ≠ 0)]; decide
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hC2_eq : C₂ = Polynomial.C (-442368 : ℚ) * Polynomial.X ^ 2 +
        (-Polynomial.C 1941875 * Polynomial.X - Polynomial.C 12500000) := by
      dsimp only [C₂]; ring
    rw [hC2_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
      Polynomial.natDegree_C_mul_X_pow 2 (-442368 : ℚ) (by norm_num)]
  have hdeg_G0 : G₀.natDegree = 24 := by
    dsimp only [G₀]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_comp, hdeg_C2, hdeg_C1, hdeg_F]
  -- Exact polynomial identities (1)–(4).
  have hF'_eq : Polynomial.derivative F =
      Polynomial.C (4 : ℚ) * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2 +
        Polynomial.C 2 * Polynomial.X + 1 := by
    dsimp only [F]
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_ofNat, mul_one, add_zero, Nat.cast_ofNat, map_ofNat]
    ring
  have hC1'_eq : Polynomial.derivative C₁ =
      Polynomial.C (-768 : ℚ) * Polynomial.X ^ 2 + Polynomial.C 2666 * Polynomial.X -
        Polynomial.C 2348 := by
    dsimp only [C₁]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, mul_one, map_neg, map_ofNat,
      Polynomial.derivative_ofNat, Nat.cast_ofNat]
    ring
  have hC2'_eq : Polynomial.derivative C₂ =
      Polynomial.C (-884736 : ℚ) * Polynomial.X - Polynomial.C 1941875 := by
    dsimp only [C₂]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, mul_one, map_neg, map_ofNat,
      Polynomial.derivative_ofNat, Nat.cast_ofNat]
    ring
  -- Identity 1: `F' ∣ C₁.comp F`, hence `F' ∣ G₀ - C (-12500000)`.
  have hId1 : C₁.comp F = (Polynomial.derivative F) ^ 2 *
      (Polynomial.C (-16 : ℚ) * Polynomial.X ^ 6 - Polynomial.C 24 * Polynomial.X ^ 5 -
        Polynomial.C 35 * Polynomial.X ^ 4 - Polynomial.C 50 * Polynomial.X ^ 3 -
        Polynomial.C 35 * Polynomial.X ^ 2 - Polynomial.C 24 * Polynomial.X -
        Polynomial.C 16) := by
    dsimp only [C₁]
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    rw [hF'_eq]
    dsimp only [F]
    simp only [map_neg, map_ofNat]
    ring
  have hF'_dvd : Polynomial.derivative F ∣ G₀ - Polynomial.C (-12500000 : ℚ) := by
    have h1 : Polynomial.derivative F ∣ C₁.comp F :=
      dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) ⟨_, hId1⟩
    have h2 := poly_sub_eval_dvd_comp_zpc C₂ (C₁.comp F) 0
    have hC2_0 : C₂.eval 0 = -12500000 := by
      dsimp only [C₂]; simp
    rw [Polynomial.C_0, sub_zero, hC2_0] at h2
    exact dvd_trans h1 h2
  -- Identity 2: `C₁' ∣ C₂.comp C₁`, hence `C₁'.comp F ∣ G₀ - C 0`.
  have hId2 : (4 : Polynomial ℚ) * C₂.comp C₁ = (Polynomial.derivative C₁) ^ 2 *
      (-(Polynomial.C (196608 : ℚ) * Polynomial.X ^ 2 - Polynomial.C 682496 * Polynomial.X +
        Polynomial.C 627463)) := by
    dsimp only [C₂]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    rw [hC1'_eq]
    dsimp only [C₁]
    simp only [map_neg, map_ofNat]
    ring
  have hC1'_dvd : (Polynomial.derivative C₁).comp F ∣ G₀ - Polynomial.C (0 : ℚ) := by
    rw [Polynomial.C_0, sub_zero]
    have h1 : Polynomial.derivative C₁ ∣ C₂.comp C₁ := by
      have h4 : (Polynomial.C (1 / 4 : ℚ)) * (4 : Polynomial ℚ) = 1 := by
        rw [show (4 : Polynomial ℚ) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm,
          ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
        norm_num
      have hdiv : (Polynomial.derivative C₁) ^ 2 ∣ C₂.comp C₁ :=
        ⟨Polynomial.C (1 / 4 : ℚ) *
          (-(Polynomial.C (196608 : ℚ) * Polynomial.X ^ 2 - Polynomial.C 682496 * Polynomial.X +
            Polynomial.C 627463)), by
          calc C₂.comp C₁ = (Polynomial.C (1 / 4 : ℚ) * 4) * C₂.comp C₁ := by rw [h4, one_mul]
            _ = Polynomial.C (1 / 4 : ℚ) * (4 * C₂.comp C₁) := by ring
            _ = _ := by rw [hId2]; ring⟩
      exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hdiv
    rcases h1 with ⟨Q, hQ⟩
    refine ⟨Q.comp F, ?_⟩
    have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp F) hQ
    rw [Polynomial.comp_assoc, Polynomial.mul_comp] at hcomp
    exact hcomp
  -- Identity 3: `C₂' ∣ C₂ - C (-18347521484375 / 1769472)`, hence `C₂'.comp (C₁.comp F) ∣ G₀ - C v_crit`.
  set v_crit : ℚ := -18347521484375 / 1769472
  have hId3 : (1769472 : Polynomial ℚ) * (C₂ - Polynomial.C v_crit) =
      -(Polynomial.derivative C₂) ^ 2 := by
    have hCv : (1769472 : Polynomial ℚ) * Polynomial.C v_crit =
        Polynomial.C (-18347521484375 : ℚ) := by
      rw [show (1769472 : Polynomial ℚ) = Polynomial.C 1769472 from
          (map_ofNat Polynomial.C 1769472).symm,
        ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
      dsimp only [v_crit]; congr 1; norm_num
    rw [mul_sub, hCv, hC2'_eq]
    dsimp only [C₂]
    simp only [map_neg, map_ofNat]
    ring
  have hC2'_dvd : (Polynomial.derivative C₂).comp (C₁.comp F) ∣ G₀ - Polynomial.C v_crit := by
    have h1 : Polynomial.derivative C₂ ∣ C₂ - Polynomial.C v_crit := by
      have hinv : Polynomial.C (1 / 1769472 : ℚ) * (1769472 : Polynomial ℚ) = 1 := by
        rw [show (1769472 : Polynomial ℚ) = Polynomial.C 1769472 from
            (map_ofNat Polynomial.C 1769472).symm,
          ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
        norm_num
      have hdiv : (Polynomial.derivative C₂) ^ 2 ∣ C₂ - Polynomial.C v_crit :=
        ⟨-Polynomial.C (1 / 1769472 : ℚ), by
          calc C₂ - Polynomial.C v_crit
              = (Polynomial.C (1 / 1769472 : ℚ) * 1769472) * (C₂ - Polynomial.C v_crit) := by
                rw [hinv, one_mul]
            _ = Polynomial.C (1 / 1769472 : ℚ) * ((1769472 : Polynomial ℚ) * (C₂ - Polynomial.C v_crit)) := by
                ring
            _ = _ := by rw [hId3]; ring⟩
      exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hdiv
    rcases h1 with ⟨Q, hQ⟩
    refine ⟨Q.comp (C₁.comp F), ?_⟩
    have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp (C₁.comp F)) hQ
    simpa only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp] using hcomp
  -- Identity 4: `F ∣ G₀ - C (-864817193788)`.
  set v_F : ℚ := -864817193788
  have hF_dvd_G0 : F ∣ G₀ - Polynomial.C v_F := by
    have h0 := poly_sub_eval_dvd_comp_zpc (C₂.comp C₁) F 0
    have hev : (C₂.comp C₁).eval 0 = v_F := by
      rw [Polynomial.eval_comp]
      dsimp only [C₁, C₂, v_F]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      norm_num
    rw [Polynomial.C_0, sub_zero, hev, Polynomial.comp_assoc] at h0
    exact h0
  -- Combine into `CritIn G₀ S₀` with `S₀.card = 4`.
  set S₀ : Finset ℚ := {0, -12500000, v_crit, v_F}
  have hS₀_card : S₀.card = 4 := by
    dsimp only [S₀, v_crit, v_F]
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hcrit_G0 : CritIn G₀ S₀ := by
    refine ⟨3, ?_⟩
    have hG0' : Polynomial.derivative G₀ =
        Polynomial.derivative F * (Polynomial.derivative C₁).comp F *
          (Polynomial.derivative C₂).comp (C₁.comp F) := by
      dsimp only [G₀]
      rw [Polynomial.derivative_comp, Polynomial.derivative_comp]
    rw [hG0', pow_succ, pow_succ, pow_one]
    have hd1 : G₀ - Polynomial.C (-12500000 : ℚ) ∣ ∏ s ∈ S₀, (G₀ - Polynomial.C s) :=
      Finset.dvd_prod_of_mem _ (by simp [S₀])
    have hd2 : G₀ - Polynomial.C (0 : ℚ) ∣ ∏ s ∈ S₀, (G₀ - Polynomial.C s) :=
      Finset.dvd_prod_of_mem _ (by simp [S₀])
    have hd3 : G₀ - Polynomial.C v_crit ∣ ∏ s ∈ S₀, (G₀ - Polynomial.C s) :=
      Finset.dvd_prod_of_mem _ (by simp [S₀])
    exact mul_dvd_mul (mul_dvd_mul (dvd_trans hF'_dvd hd1) (dvd_trans hC1'_dvd hd2))
      (dvd_trans hC2'_dvd hd3)
  -- Two symbolic Belyi steps (`4 → 3 → 2`), followed by affine normalization to `{0, 1}`!
  have hvF_mem : v_F ∈ S₀ := by simp [S₀]
  obtain ⟨G₁, S₁, s₁, hcrit1, hcard1, hdeg1, hs₁, hF1⟩ :=
    critIn_reduce_by_one_zpc (by omega : 3 ≤ S₀.card) hvF_mem hF_dvd_G0 hcrit_G0
  -- If `S₁.card = 3`, reduce once more; otherwise already `S₁.card ≤ 2`.
  have hcard_le2 : ∃ (G₂ : Polynomial ℚ) (S₂ : Finset ℚ) (s₂ : ℚ),
      CritIn G₂ S₂ ∧ S₂.card ≤ 2 ∧ 24 ≤ G₂.natDegree ∧ s₂ ∈ S₂ ∧ F ∣ G₂ - Polynomial.C s₂ := by
    by_cases h3 : 3 ≤ S₁.card
    · obtain ⟨G₂, S₂, s₂, hcrit2, hcard2, hdeg2, hs₂, hF2⟩ :=
        critIn_reduce_by_one_zpc h3 hs₁ hF1 hcrit1
      exact ⟨G₂, S₂, s₂, hcrit2, by omega, by omega, hs₂, hF2⟩
    · exact ⟨G₁, S₁, s₁, hcrit1, by omega, by omega, hs₁, hF1⟩
  obtain ⟨G₂, S₂, s₂, hcrit2, hcard2, hdeg2, hs₂, hF2⟩ := hcard_le2
  -- Pick `s₃ ≠ s₂` so `S₂ ⊆ {s₂, s₃}`, then map `s₂ ↦ 0, s₃ ↦ 1`!
  have hex_s3 : ∃ s₃ : ℚ, s₃ ≠ s₂ ∧ S₂ ⊆ {s₂, s₃} := by
    by_cases h1 : (S₂.erase s₂).Nonempty
    · obtain ⟨s₃, hs₃⟩ := h1
      refine ⟨s₃, (Finset.mem_erase.mp hs₃).1, fun x hx ↦ ?_⟩
      by_cases hx2 : x = s₂
      · simp [hx2]
      · have hcard_e : (S₂.erase s₂).card = 1 := by
          have := Finset.card_erase_of_mem hs₂
          have := Finset.card_pos.mpr ⟨s₃, hs₃⟩
          omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard_e
        have hx_e : x ∈ S₂.erase s₂ := Finset.mem_erase.mpr ⟨hx2, hx⟩
        rw [hy, Finset.mem_singleton] at hx_e hs₃
        simp [hx_e, hs₃]
    · refine ⟨s₂ + 1, by linarith, fun x hx ↦ ?_⟩
      by_cases hx2 : x = s₂
      · simp [hx2]
      · exfalso; exact Finset.not_nonempty_iff_eq_empty.mp h1 ▸
          Finset.mem_erase.mpr ⟨hx2, hx⟩ |> Finset.notMem_empty x
  obtain ⟨s₃, hs3_ne, hS2_sub⟩ := hex_s3
  have hcrit2' : CritIn G₂ {s₂, s₃} := critIn_mono_zpc hS2_sub hcrit2
  set d : ℚ := (s₃ - s₂)⁻¹
  have hd_ne : d ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hs3_ne)
  set b_aff : ℚ := -s₂ * d
  obtain ⟨hcritΦ, hdegΦ, hsubΦ⟩ := critIn_comp_affine_zpc (a := d) (b := b_aff) hd_ne hcrit2'
  set L : Polynomial ℚ := Polynomial.C d * Polynomial.X + Polynomial.C b_aff
  refine ⟨L.comp G₂, by omega, ?_, ?_⟩
  · have himg : ({s₂, s₃} : Finset ℚ).image (fun s ↦ d * s + b_aff) = {0, 1} := by
      ext y; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl, rfl⟩
        · left; dsimp only [b_aff]; ring
        · right; dsimp only [d, b_aff]; field_simp [sub_ne_zero.mpr hs3_ne]; ring
      · rintro (rfl | rfl)
        · exact ⟨s₂, Or.inl rfl, by dsimp only [b_aff]; ring⟩
        · exact ⟨s₃, Or.inr rfl, by dsimp only [d, b_aff]; field_simp [sub_ne_zero.mpr hs3_ne]; ring⟩
    rwa [himg] at hcritΦ
  · have h0 : L.comp G₂ - Polynomial.C (d * s₂ + b_aff) = L.comp G₂ := by
      have : d * s₂ + b_aff = 0 := by dsimp only [b_aff]; ring
      rw [this, Polynomial.C_0, sub_zero]
    have hF_dvd_Φ : F ∣ L.comp G₂ := by
      rw [← h0, hsubΦ s₂]; exact dvd_mul_of_dvd_right hF2 _
    exact dvd_mul_of_dvd_left hF_dvd_Φ _

private theorem poly_derivative_ne_zero_of_pos_deg_zpc {p : Polynomial ℚ} (hp : 1 ≤ p.natDegree) :
    Polynomial.derivative p ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun f : Polynomial ℚ ↦ f.coeff (p.natDegree - 1)) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hp] at hcoeff
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hp0; rw [hp0, Polynomial.natDegree_zero] at hp; omega)
  have hdeg_ne : ((p.natDegree : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hlc hdeg_ne
    (by simpa only [Nat.cast_sub hp, Nat.cast_one, sub_add_cancel] using hcoeff)

private theorem poly_isUnit_of_natDegree_zero_zpc {p : Polynomial ℚ} (hp : p ≠ 0)
    (hd : p.natDegree = 0) : IsUnit p := by
  set c0 : ℚ := p.coeff 0
  have heq : p = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc : c0 ≠ 0 := fun h0 ↦ hp (by rw [heq, h0, Polynomial.C_0])
  refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C c0⁻¹, ?_⟩
  rw [heq, ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_inv_cancel₀ hc, Polynomial.C_1]

private theorem poly_gcd_isCoprime_quotients_zpc {a b : Polynomial ℚ} (ha : a ≠ 0) :
    let g := EuclideanDomain.gcd a b
    ∃ r s : Polynomial ℚ, g ≠ 0 ∧ a = g * r ∧ b = g * s ∧ IsCoprime r s := by
  intro g
  have hg_ne : g ≠ 0 := fun h0 ↦
    ha ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨s, hs⟩ := EuclideanDomain.gcd_dvd_right a b
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  have hcop : IsCoprime r s := by
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
    have hmul : g * (EuclideanDomain.gcdA a b * r + EuclideanDomain.gcdB a b * s) = g * 1 := by
      calc g * (EuclideanDomain.gcdA a b * r + EuclideanDomain.gcdB a b * s)
          = (g * r) * EuclideanDomain.gcdA a b + (g * s) * EuclideanDomain.gcdB a b := by ring
        _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [← hr, ← hs]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  exact ⟨r, s, hg_ne, hr, hs, hcop⟩

private theorem poly_dvd_pow_of_dvd_deriv_mul_zpc :
    ∀ (n : ℕ) (g R : Polynomial ℚ), g ≠ 0 → g.natDegree ≤ n →
      g ∣ Polynomial.derivative g * R → g ∣ R ^ n := by
  intro n
  induction n with
  | zero =>
    intro g R hg hdeg _
    have hu : IsUnit g := poly_isUnit_of_natDegree_zero_zpc hg (by omega)
    exact hu.dvd
  | succ n ih =>
    intro g R hg hdeg hdvd
    by_cases hg0 : g.natDegree = 0
    · exact (poly_isUnit_of_natDegree_zero_zpc hg hg0).dvd
    · have hg'_ne : Polynomial.derivative g ≠ 0 :=
        poly_derivative_ne_zero_of_pos_deg_zpc (by omega)
      obtain ⟨r, s, hd_ne, hgr, hg's, hcop_rs⟩ :=
        poly_gcd_isCoprime_quotients_zpc (b := Polynomial.derivative g) hg
      set d := EuclideanDomain.gcd g (Polynomial.derivative g)
      have hr_dvd_R : r ∣ R := by
        have h1 : d * r ∣ d * (s * R) := by
          rw [← mul_assoc, ← hg's, ← hgr]; exact hdvd
        rcases h1 with ⟨w, hw⟩
        have h2 : r ∣ s * R := ⟨w, mul_left_cancel₀ hd_ne (by linear_combination hw)⟩
        exact hcop_rs.dvd_of_dvd_mul_left h2
      have hd_dvd_d'R : d ∣ Polynomial.derivative d * R := by
        have hd_g' : d ∣ Polynomial.derivative g := ⟨s, hg's⟩
        have hg'_exp : Polynomial.derivative g =
            Polynomial.derivative d * r + d * Polynomial.derivative r := by
          rw [hgr, Polynomial.derivative_mul]
        rw [hg'_exp] at hd_g'
        have hd_d'r : d ∣ Polynomial.derivative d * r :=
          (dvd_add_left (dvd_mul_right d _)).mp hd_g'
        exact dvd_trans hd_d'r (mul_dvd_mul_left _ hr_dvd_R)
      have hd_deg : d.natDegree ≤ n := by
        have h1 : d.natDegree ≤ (Polynomial.derivative g).natDegree :=
          Polynomial.natDegree_le_of_dvd ⟨s, hg's⟩ hg'_ne
        have h2 := Polynomial.natDegree_derivative_le g
        omega
      have hd_pow : d ∣ R ^ n := ih d R hd_ne hd_deg hd_dvd_d'R
      rw [hgr, pow_succ]
      exact mul_dvd_mul hd_pow hr_dvd_R

private theorem poly_squarefree_dvd_of_dvd_pow_zpc {F Q : Polynomial ℚ} {k : ℕ}
    (hsq : Squarefree F) (hF : F ≠ 0) (hdvd : F ∣ Q ^ k) : F ∣ Q := by
  obtain ⟨F₁, Q₁, hg_ne, hFg, hQg, hcop_FQ⟩ := poly_gcd_isCoprime_quotients_zpc (b := Q) hF
  set g := EuclideanDomain.gcd F Q
  have hF1_dvd_gpow : F₁ ∣ g ^ k := by
    have h1 : F₁ ∣ Q ^ k := dvd_trans ⟨g, by rw [hFg, mul_comm]⟩ hdvd
    rw [hQg, mul_pow] at h1
    exact (hcop_FQ.pow_right (n := k)).dvd_of_dvd_mul_right h1
  have hF1_ne : F₁ ≠ 0 := fun h0 ↦ hF (by rw [hFg, h0, mul_zero])
  have hcop_F1g : IsCoprime F₁ g := by
    obtain ⟨u, v, _, hF1d, hgd, _⟩ := poly_gcd_isCoprime_quotients_zpc (b := g) hF1_ne
    set d := EuclideanDomain.gcd F₁ g
    have hd2 : d * d ∣ F := by
      rw [hFg, hF1d, hgd]; exact ⟨v * u, by ring⟩
    have hdu : IsUnit d := hsq d hd2
    rcases hdu.exists_left_inv with ⟨inv, hinv⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab F₁ g
    refine ⟨inv * EuclideanDomain.gcdA F₁ g, inv * EuclideanDomain.gcdB F₁ g, ?_⟩
    calc inv * EuclideanDomain.gcdA F₁ g * F₁ + inv * EuclideanDomain.gcdB F₁ g * g
        = inv * (F₁ * EuclideanDomain.gcdA F₁ g + g * EuclideanDomain.gcdB F₁ g) := by ring
      _ = inv * d := by rw [← hbez]
      _ = 1 := hinv
  have hF1_unit : IsUnit F₁ :=
    isUnit_of_dvd_one
      ((hcop_F1g.pow_right (n := k)).dvd_of_dvd_mul_left (by simpa only [mul_one] using hF1_dvd_gpow))
  rcases hF1_unit.exists_right_inv with ⟨inv, hinv⟩
  refine ⟨inv * Q₁, ?_⟩
  calc Q = g * Q₁ := hQg
    _ = g * (F₁ * inv) * Q₁ := by rw [hinv, mul_one]
    _ = (g * F₁) * (inv * Q₁) := by ring
    _ = F * (inv * Q₁) := by rw [← hFg]

private theorem poly_rad_deg_bound_of_critIn_zero_one_zpc
    {Φ F : Polynomial ℚ} (hdegΦ : 4 ≤ Φ.natDegree) (hcrit : CritIn Φ {0, 1})
    (hF_deg : F.natDegree = 4) (hF_sq : Squarefree F) (hF_dvd : F ∣ Φ * (1 - Φ)) :
    let M := Φ.natDegree
    ∃ R₀ R₁ H : Polynomial ℚ,
      R₀ ≠ 0 ∧ R₁ ≠ 0 ∧ H ≠ 0 ∧
      Φ ∣ R₀ ^ (M + 1) ∧ (1 - Φ) ∣ R₁ ^ (M + 1) ∧
      R₀ * R₁ = F * H ∧ H.natDegree ≤ M - 3 := by
  intro M
  have hΦ_ne : Φ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdegΦ; omega
  have h1Φ_deg : (1 - Φ).natDegree = M := by
    have hlt : (1 : Polynomial ℚ).degree < (-Φ).degree := by
      rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hΦ_ne]
      exact lt_of_le_of_lt Polynomial.degree_one_le
        (WithBot.coe_lt_coe.mpr (show 0 < M by omega))
    have h1 : (1 - Φ : Polynomial ℚ) = -Φ + 1 := by ring
    rw [h1, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_neg]
  have h1Φ_ne : (1 - Φ : Polynomial ℚ) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at h1Φ_deg; omega
  have hΦ'_ne : Polynomial.derivative Φ ≠ 0 := poly_derivative_ne_zero_of_pos_deg_zpc (by omega)
  have hΦ'_deg : (Polynomial.derivative Φ).natDegree = M - 1 := by
    have hle := Polynomial.natDegree_derivative_le Φ
    have hge : M - 1 ≤ (Polynomial.derivative Φ).natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ M)]
      have hlc : Φ.coeff M ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hΦ_ne
      have hM_ne : (((M - 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      exact mul_ne_zero hlc hM_ne
    omega
  obtain ⟨R₀, S₀, hg0_ne, hΦ_eq, hΦ'0_eq, hcop_R0S0⟩ :=
    poly_gcd_isCoprime_quotients_zpc (b := Polynomial.derivative Φ) hΦ_ne
  set g₀ := EuclideanDomain.gcd Φ (Polynomial.derivative Φ)
  have h1Φ'_eq : Polynomial.derivative (1 - Φ) = -Polynomial.derivative Φ := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub]
  obtain ⟨R₁, S₁, hg1_ne, h1Φ_eq, h1Φ'_eq', hcop_R1S1⟩ :=
    poly_gcd_isCoprime_quotients_zpc (b := Polynomial.derivative (1 - Φ)) h1Φ_ne
  set g₁ := EuclideanDomain.gcd (1 - Φ) (Polynomial.derivative (1 - Φ))
  have hR0_ne : R₀ ≠ 0 := fun h0 ↦ hΦ_ne (by rw [hΦ_eq, h0, mul_zero])
  have hR1_ne : R₁ ≠ 0 := fun h0 ↦ h1Φ_ne (by rw [h1Φ_eq, h0, mul_zero])
  -- Prove `g₀ ∣ R₀ ^ g₀.natDegree` and `g₁ ∣ R₁ ^ g₁.natDegree`.
  have hg0_pow : g₀ ∣ R₀ ^ g₀.natDegree := by
    refine poly_dvd_pow_of_dvd_deriv_mul_zpc g₀.natDegree g₀ R₀ hg0_ne le_rfl ?_
    have hd : g₀ ∣ Polynomial.derivative Φ := ⟨S₀, hΦ'0_eq⟩
    rw [hΦ_eq, Polynomial.derivative_mul] at hd
    exact (dvd_add_left (dvd_mul_right g₀ _)).mp hd
  have hg1_pow : g₁ ∣ R₁ ^ g₁.natDegree := by
    refine poly_dvd_pow_of_dvd_deriv_mul_zpc g₁.natDegree g₁ R₁ hg1_ne le_rfl ?_
    have hd : g₁ ∣ Polynomial.derivative (1 - Φ) := ⟨S₁, h1Φ'_eq'⟩
    rw [h1Φ_eq, Polynomial.derivative_mul] at hd
    exact (dvd_add_left (dvd_mul_right g₁ _)).mp hd
  have hg0_deg_le : g₀.natDegree ≤ M := Polynomial.natDegree_le_of_dvd ⟨R₀, hΦ_eq⟩ hΦ_ne
  have hg1_deg_le : g₁.natDegree ≤ M :=
    h1Φ_deg ▸ Polynomial.natDegree_le_of_dvd ⟨R₁, h1Φ_eq⟩ h1Φ_ne
  have hΦ_dvd_R0pow : Φ ∣ R₀ ^ (M + 1) := by
    rw [hΦ_eq]
    exact dvd_trans (mul_dvd_mul hg0_pow dvd_rfl)
      (by rw [← pow_succ]; exact pow_dvd_pow R₀ (by omega))
  have h1Φ_dvd_R1pow : 1 - Φ ∣ R₁ ^ (M + 1) := by
    rw [h1Φ_eq]
    exact dvd_trans (mul_dvd_mul hg1_pow dvd_rfl)
      (by rw [← pow_succ]; exact pow_dvd_pow R₁ (by omega))
  -- Prove `Φ' ∣ g₀ * g₁` from `CritIn Φ {0, 1}`.
  have hΦ'_dvd_g0g1 : Polynomial.derivative Φ ∣ g₀ * g₁ := by
    rcases hcrit with ⟨m, hm⟩
    have hprod01 : (∏ s ∈ ({0, 1} : Finset ℚ), (Φ - Polynomial.C s)) = -(Φ * (1 - Φ)) := by
      rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Polynomial.C_0, Polynomial.C_1,
        sub_zero]
      ring
    rw [hprod01, neg_pow, mul_pow] at hm
    have hΦ'_dvd_mul : Polynomial.derivative Φ ∣ Φ ^ m * (1 - Φ) ^ m := by
      rcases hm with ⟨w, hw⟩
      exact ⟨(-1) ^ m * w, by
        have h1 : (-1 : Polynomial ℚ) ^ m * (-1) ^ m = 1 := by
          rw [← mul_pow]; norm_num
        calc Φ ^ m * (1 - Φ) ^ m = ((-1) ^ m * (-1) ^ m) * (Φ ^ m * (1 - Φ) ^ m) := by
              rw [h1, one_mul]
          _ = (-1) ^ m * ((-1) ^ m * (Φ ^ m * (1 - Φ) ^ m)) := by ring
          _ = (-1) ^ m * (Polynomial.derivative Φ * w) := by rw [hw]
          _ = Polynomial.derivative Φ * ((-1) ^ m * w) := by ring⟩
    obtain ⟨d₁, a₁, hd0_ne, hΦ'd0, hΦmd0, hcop_d1a1⟩ :=
      poly_gcd_isCoprime_quotients_zpc (b := Φ ^ m) hΦ'_ne
    set d₀ := EuclideanDomain.gcd (Polynomial.derivative Φ) (Φ ^ m)
    have hd1_dvd_1Φm : d₁ ∣ (1 - Φ) ^ m := by
      have h1 : d₀ * d₁ ∣ d₀ * (a₁ * (1 - Φ) ^ m) := by
        rw [← mul_assoc, ← hΦmd0, ← hΦ'd0]; exact hΦ'_dvd_mul
      rcases h1 with ⟨w, hw⟩
      have h2 : d₁ ∣ a₁ * (1 - Φ) ^ m := ⟨w, mul_left_cancel₀ hd0_ne (by linear_combination hw)⟩
      exact hcop_d1a1.dvd_of_dvd_mul_left h2
    have hd0_dvd_g0 : d₀ ∣ g₀ := by
      have hd0_Φ' : d₀ ∣ g₀ * S₀ := hΦ'0_eq ▸ ⟨d₁, hΦ'd0⟩
      have hd0_R0 : d₀ ∣ R₀ ^ ((M + 1) * m) := by
        rw [pow_mul]
        exact dvd_trans ⟨a₁, hΦmd0⟩ (pow_dvd_pow_of_dvd hΦ_dvd_R0pow m)
      have hcop_d0S0 : IsCoprime d₀ S₀ := by
        rcases hcop_R0S0.pow_left (m := (M + 1) * m) with ⟨u, v, huv⟩
        rcases hd0_R0 with ⟨w, hw⟩
        exact ⟨u * w, v, by linear_combination huv - u * hw⟩
      exact hcop_d0S0.dvd_of_dvd_mul_right hd0_Φ'
    have hd1_dvd_g1 : d₁ ∣ g₁ := by
      have hd1_1Φ' : d₁ ∣ g₁ * S₁ := by
        rw [← h1Φ'_eq', h1Φ'_eq]
        exact ⟨-d₀, by rw [hΦ'd0]; ring⟩
      have hd1_R1 : d₁ ∣ R₁ ^ ((M + 1) * m) := by
        rw [pow_mul]
        exact dvd_trans hd1_dvd_1Φm (pow_dvd_pow_of_dvd h1Φ_dvd_R1pow m)
      have hcop_d1S1 : IsCoprime d₁ S₁ := by
        rcases hcop_R1S1.pow_left (m := (M + 1) * m) with ⟨u, v, huv⟩
        rcases hd1_R1 with ⟨w, hw⟩
        exact ⟨u * w, v, by linear_combination huv - u * hw⟩
      exact hcop_d1S1.dvd_of_dvd_mul_right hd1_1Φ'
    rw [hΦ'd0]
    exact mul_dvd_mul hd0_dvd_g0 hd1_dvd_g1
  -- Degree bound: `(R₀ * R₁).natDegree ≤ M + 1`.
  have hg_deg_sum : M - 1 ≤ g₀.natDegree + g₁.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hΦ'_dvd_g0g1 (mul_ne_zero hg0_ne hg1_ne)
    rw [hΦ'_deg, Polynomial.natDegree_mul hg0_ne hg1_ne] at h1
    exact h1
  have hR01_deg : (R₀ * R₁).natDegree ≤ M + 1 := by
    have h0 : g₀.natDegree + R₀.natDegree = M := by
      rw [← Polynomial.natDegree_mul hg0_ne hR0_ne, ← hΦ_eq]
    have h1 : g₁.natDegree + R₁.natDegree = M := by
      rw [← Polynomial.natDegree_mul hg1_ne hR1_ne, ← h1Φ_eq, h1Φ_deg]
    rw [Polynomial.natDegree_mul hR0_ne hR1_ne]
    omega
  -- `F ∣ R₀ * R₁` since `F` is squarefree and `F ∣ (R₀ * R₁) ^ (M + 1)`.
  have hF_ne : F ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hF_dvd_R01 : F ∣ R₀ * R₁ := by
    refine poly_squarefree_dvd_of_dvd_pow_zpc hF_sq hF_ne (k := M + 1) ?_
    rw [mul_pow]
    exact dvd_trans hF_dvd (mul_dvd_mul hΦ_dvd_R0pow h1Φ_dvd_R1pow)
  rcases hF_dvd_R01 with ⟨H, hH⟩
  have hH_ne : H ≠ 0 := fun h0 ↦ mul_ne_zero hR0_ne hR1_ne (by rw [hH, h0, mul_zero])
  have hH_deg : H.natDegree ≤ M - 3 := by
    have h1 : F.natDegree + H.natDegree = (R₀ * R₁).natDegree := by
      rw [← Polynomial.natDegree_mul hF_ne hH_ne, ← hH]
    omega
  exact ⟨R₀, R₁, H, hR0_ne, hR1_ne, hH_ne, hΦ_dvd_R0pow, h1Φ_dvd_R1pow, hH, hH_deg⟩

private theorem poly_clear_denoms_zpc (P : Polynomial ℚ) :
    ∃ (D : ℕ) (PZ : Polynomial ℤ), 0 < D ∧
      PZ.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P := by
  classical
  set D : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (P.coeff i).den_pos
  set PZ : Polynomial ℤ :=
    ∑ i ∈ P.support, Polynomial.monomial i (((D / (P.coeff i).den : ℕ) : ℤ) * (P.coeff i).num)
  refine ⟨D, PZ, hD_pos, ?_⟩
  dsimp only [PZ]
  rw [Polynomial.map_sum]
  conv_rhs => rw [P.as_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
  congr 1
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
  have hdvd : (P.coeff i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (P.coeff j).den) hi
  have hmul : (D / (P.coeff i).den) * (P.coeff i).den = D := Nat.div_mul_cancel hdvd
  have hden_pos : (0 : ℚ) < ((P.coeff i).den : ℚ) := Nat.cast_pos.mpr (P.coeff i).den_pos
  conv_rhs => rw [← Rat.num_div_den (P.coeff i)]
  have hD_cast : (D : ℚ) = ((D / (P.coeff i).den : ℕ) : ℚ) * ((P.coeff i).den : ℚ) := by
    exact_mod_cast hmul.symm
  rw [hD_cast]
  field_simp [hden_pos.ne']

private theorem int_natAbs_finset_sum_le_zpc {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private theorem poly_int_eval_upper_bound_zpc (P : Polynomial ℤ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → (P.eval (q : ℤ)).natAbs ≤ C * q ^ P.natDegree := by
  set C : ℕ := (∑ i ∈ P.support, (P.coeff i).natAbs) + 1
  refine ⟨C, by omega, fun q hq ↦ ?_⟩
  have hev : P.eval (q : ℤ) = ∑ i ∈ P.support, P.coeff i * (q : ℤ) ^ i := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hev]
  calc (∑ i ∈ P.support, P.coeff i * (q : ℤ) ^ i).natAbs
      ≤ ∑ i ∈ P.support, (P.coeff i * (q : ℤ) ^ i).natAbs := int_natAbs_finset_sum_le_zpc _ _
    _ = ∑ i ∈ P.support, (P.coeff i).natAbs * q ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    _ ≤ ∑ i ∈ P.support, (P.coeff i).natAbs * q ^ P.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
        exact Nat.pow_le_pow_right hq (Polynomial.le_natDegree_of_mem_supp i hi)
    _ = (∑ i ∈ P.support, (P.coeff i).natAbs) * q ^ P.natDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ C * q ^ P.natDegree := Nat.mul_le_mul_right _ (by omega)

private theorem poly_int_eval_lower_bound_zpc (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (B : ℕ) :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      q ^ P.natDegree ≤ 2 * (P.eval (q : ℤ)).natAbs ∧ B < (P.eval (q : ℤ)).natAbs := by
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hd; omega
  have hlc_pos : 1 ≤ P.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  obtain ⟨Ce, hCe1, hCe⟩ := poly_int_eval_upper_bound_zpc P.eraseLead
  have herase_deg : P.eraseLead.natDegree ≤ P.natDegree - 1 := by
    by_cases he0 : P.eraseLead = 0
    · rw [he0, Polynomial.natDegree_zero]; omega
    · have hlt := Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P
      rcases hlt with h | h
      · omega
      · exact absurd h he0
  set Q : ℕ := max (2 * Ce + 1) (2 * B + 3)
  refine ⟨Q, by omega, fun q hq ↦ ?_⟩
  have hsplit : P.eval (q : ℤ) = P.leadingCoeff * (q : ℤ) ^ P.natDegree + P.eraseLead.eval (q : ℤ) := by
    conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow P]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, add_comm]
  have hlead_ge : q ^ P.natDegree ≤ (P.leadingCoeff * (q : ℤ) ^ P.natDegree).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ hlc_pos
  have herase_le : (P.eraseLead.eval (q : ℤ)).natAbs ≤ Ce * q ^ (P.natDegree - 1) :=
    le_trans (hCe q (by omega)) (Nat.mul_le_mul_left Ce (Nat.pow_le_pow_right (by omega) herase_deg))
  have h2erase_le : 2 * (P.eraseLead.eval (q : ℤ)).natAbs ≤ q ^ P.natDegree := by
    calc 2 * (P.eraseLead.eval (q : ℤ)).natAbs
        ≤ 2 * (Ce * q ^ (P.natDegree - 1)) := Nat.mul_le_mul_left 2 herase_le
      _ = (2 * Ce) * q ^ (P.natDegree - 1) := by ring
      _ ≤ q * q ^ (P.natDegree - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = q ^ P.natDegree := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have htri : (P.leadingCoeff * (q : ℤ) ^ P.natDegree).natAbs ≤
      (P.eval (q : ℤ)).natAbs + (P.eraseLead.eval (q : ℤ)).natAbs := by
    have hsub : P.leadingCoeff * (q : ℤ) ^ P.natDegree = P.eval (q : ℤ) + (-P.eraseLead.eval (q : ℤ)) := by
      linarith
    rw [hsub]
    simpa only [Int.natAbs_neg] using Int.natAbs_add_le (P.eval (q : ℤ)) (-P.eraseLead.eval (q : ℤ))
  have hq_le_pow : q ≤ q ^ P.natDegree := Nat.le_self_pow (by omega) q
  constructor
  · omega
  · omega

private theorem poly_int_eval_ne_zero_large_zpc (P : Polynomial ℤ) (hP : P ≠ 0) :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → P.eval (q : ℤ) ≠ 0 := by
  by_cases hd : P.natDegree = 0
  · refine ⟨3, le_rfl, fun q _ ↦ ?_⟩
    have hPc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by rw [hPc, h0, Polynomial.C_0])
    rw [hPc, Polynomial.eval_C]; exact hc
  · obtain ⟨Q, hQ3, hQ⟩ := poly_int_eval_lower_bound_zpc P (by omega) 0
    exact ⟨Q, hQ3, fun q hq h0 ↦ by have := (hQ q hq).2; rw [h0] at this; simp at this⟩

/-- Pure `Polynomial ℚ` Belyi–Granville radical lower bound for `F(q) = q^4 + q^3 + q^2 + q + 2`
under `EffectiveABCConjectureStmt K` alone (ZERO `Poly = 0`, ZERO `ℂ`, ZERO Riemann–Hurwitz!). -/
theorem granville_rad_phi5_add_one_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 3 ≤ q →
      (q : ℝ) ^ (3 - δ) < C * (radical (q ^ 4 + q ^ 3 + q ^ 2 + q + 2) : ℝ) := by
  set F : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 2
  have hF_eq_σ : F = (∑ i ∈ Finset.range 5, (Polynomial.X : Polynomial ℚ) ^ i) + Polynomial.C 1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Polynomial.C_1, F]; ring
  have hF_sq : Squarefree F := by
    rw [hF_eq_σ]
    exact squarefree_of_isCoprime_derivative_zpc
      (sigma_add_const_isCoprime_derivative 2 (by decide) 1 (by norm_num)).1
  have hF_deg : F.natDegree = 4 := by
    have h := (sigma_poly_spec_zpc 2).2.2.2.1
    rw [hF_eq_σ]
    have hσne : (∑ i ∈ Finset.range 5, (Polynomial.X : Polynomial ℚ) ^ i) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at h; omega
    have hlt : (Polynomial.C (1 : ℚ)).degree <
        (∑ i ∈ Finset.range 5, (Polynomial.X : Polynomial ℚ) ^ i).degree := by
      rw [Polynomial.degree_eq_natDegree hσne, h]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, h]
  obtain ⟨Φ, hdegΦ24, hcritΦ, hF_dvd_Φ⟩ := belyi_tower_phi5_add_one_zpc
  set M : ℕ := Φ.natDegree
  obtain ⟨R₀, R₁, H, hR0_ne, hR1_ne, hH_ne, hΦ_R0, h1Φ_R1, hR01_eq, hH_deg⟩ :=
    poly_rad_deg_bound_of_critIn_zero_one_zpc (by omega : 4 ≤ Φ.natDegree) hcritΦ hF_deg hF_sq hF_dvd_Φ
  rcases hΦ_R0 with ⟨Q₀, hQ₀⟩
  rcases h1Φ_R1 with ⟨Q₁, hQ₁⟩
  -- Clear denominators into `Polynomial ℤ`.
  obtain ⟨D_Φ, A, hDΦ_pos, hA_map⟩ := poly_clear_denoms_zpc Φ
  set B : Polynomial ℤ := Polynomial.C (D_Φ : ℤ) - A
  obtain ⟨D_R0, R₀Z, hDR0_pos, hR0_map⟩ := poly_clear_denoms_zpc R₀
  obtain ⟨D_R1, R₁Z, hDR1_pos, hR1_map⟩ := poly_clear_denoms_zpc R₁
  obtain ⟨D_H, HZ, hDH_pos, hH_map⟩ := poly_clear_denoms_zpc H
  obtain ⟨D_Q0, Q₀Z, hDQ0_pos, hQ0_map⟩ := poly_clear_denoms_zpc Q₀
  obtain ⟨D_Q1, Q₁Z, hDQ1_pos, hQ1_map⟩ := poly_clear_denoms_zpc Q₁
  set FZ : Polynomial ℤ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 2
  have hFZ_map : FZ.map (Int.castRingHom ℚ) = F := by
    dsimp only [FZ, F]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hB_map : B.map (Int.castRingHom ℚ) = Polynomial.C (D_Φ : ℚ) * (1 - Φ) := by
    dsimp only [B]
    rw [Polynomial.map_sub, Polynomial.map_C, hA_map]
    simp only [Int.coe_castRingHom, Int.cast_natCast]; ring
  have hmap_inj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hid_R01 : Polynomial.C (D_H : ℤ) * R₀Z * R₁Z =
      Polynomial.C ((D_R0 * D_R1 : ℕ) : ℤ) * FZ * HZ := by
    apply hmap_inj
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast,
      hR0_map, hR1_map, hFZ_map, hH_map]
    rw [Nat.cast_mul, map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
    calc Polynomial.C (D_H : ℚ) * (Polynomial.C (D_R0 : ℚ) * R₀) * (Polynomial.C (D_R1 : ℚ) * R₁)
        = Polynomial.C (D_R0 : ℚ) * Polynomial.C (D_R1 : ℚ) * Polynomial.C (D_H : ℚ) * (R₀ * R₁) := by ring
      _ = Polynomial.C (D_R0 : ℚ) * Polynomial.C (D_R1 : ℚ) * Polynomial.C (D_H : ℚ) * (F * H) := by
          rw [hR01_eq]
      _ = Polynomial.C (D_R0 : ℚ) * Polynomial.C (D_R1 : ℚ) * F * (Polynomial.C (D_H : ℚ) * H) := by ring
  have hid_A : Polynomial.C ((D_R0 ^ (M + 1) : ℕ) : ℤ) * A * Q₀Z =
      Polynomial.C ((D_Φ * D_Q0 : ℕ) : ℤ) * R₀Z ^ (M + 1) := by
    apply hmap_inj
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_natCast, hA_map, hQ0_map, hR0_map]
    rw [Nat.cast_pow, Nat.cast_mul, map_pow (Polynomial.C : ℚ →+* Polynomial ℚ),
      map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_pow]
    calc Polynomial.C (D_R0 : ℚ) ^ (M + 1) * (Polynomial.C (D_Φ : ℚ) * Φ) * (Polynomial.C (D_Q0 : ℚ) * Q₀)
        = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q0 : ℚ) * Polynomial.C (D_R0 : ℚ) ^ (M + 1) * (Φ * Q₀) := by ring
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q0 : ℚ) * Polynomial.C (D_R0 : ℚ) ^ (M + 1) * R₀ ^ (M + 1) := by
          rw [← hQ₀]
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q0 : ℚ) * (Polynomial.C (D_R0 : ℚ) ^ (M + 1) * R₀ ^ (M + 1)) := by ring
  have hid_B : Polynomial.C ((D_R1 ^ (M + 1) : ℕ) : ℤ) * B * Q₁Z =
      Polynomial.C ((D_Φ * D_Q1 : ℕ) : ℤ) * R₁Z ^ (M + 1) := by
    apply hmap_inj
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_natCast, hB_map, hQ1_map, hR1_map]
    rw [Nat.cast_pow, Nat.cast_mul, map_pow (Polynomial.C : ℚ →+* Polynomial ℚ),
      map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_pow]
    calc Polynomial.C (D_R1 : ℚ) ^ (M + 1) * (Polynomial.C (D_Φ : ℚ) * (1 - Φ)) * (Polynomial.C (D_Q1 : ℚ) * Q₁)
        = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q1 : ℚ) * Polynomial.C (D_R1 : ℚ) ^ (M + 1) * ((1 - Φ) * Q₁) := by ring
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q1 : ℚ) * Polynomial.C (D_R1 : ℚ) ^ (M + 1) * R₁ ^ (M + 1) := by
          rw [← hQ₁]
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q1 : ℚ) * (Polynomial.C (D_R1 : ℚ) ^ (M + 1) * R₁ ^ (M + 1)) := by ring
  have hA_deg : A.natDegree = M := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective A,
      hA_map, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hDΦ_pos.ne')]
  have hHZ_ne : HZ ≠ 0 := by
    intro h0
    have h1 : Polynomial.C (D_H : ℚ) * H = 0 := by rw [← hH_map, h0, Polynomial.map_zero]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hDH_pos.ne')) hH_ne h1
  have hHZ_deg : HZ.natDegree ≤ M - 3 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective HZ,
      hH_map, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hDH_pos.ne')]
    exact hH_deg
  obtain ⟨CH, hCH1, hCH⟩ := poly_int_eval_upper_bound_zpc HZ
  obtain ⟨Q_A, hQA3, hQA⟩ := poly_int_eval_lower_bound_zpc A (by omega : 1 ≤ A.natDegree) (2 * D_Φ)
  obtain ⟨Q_H, hQH3, hQH⟩ := poly_int_eval_ne_zero_large_zpc HZ hHZ_ne
  set Q_max : ℕ := max Q_A Q_H
  set K_const : ℕ := D_Φ * D_Q0 * D_Q1 * D_R0 * D_R1
  have hKconst_pos : 0 < K_const :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hDΦ_pos hDQ0_pos) hDQ1_pos) hDR0_pos) hDR1_pos
  set ε : ℝ := δ / (M : ℝ)
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := div_pos hδ hM_rpos
  have hKε_pos : 0 < K ε := (hABC ε hε_pos).1
  set C₁ : ℝ := ((K_const * CH : ℕ) : ℝ)
  have hC1_pos : 0 < C₁ := Nat.cast_pos.mpr (Nat.mul_pos hKconst_pos hCH1)
  set C₂ : ℝ := (2 * (D_Φ : ℝ) * K ε * C₁ ^ (1 + ε)) ^ ((1 : ℝ) / (1 + ε))
  have hC2_pos : 0 < C₂ := by positivity
  set C : ℝ := max C₂ ((Q_max : ℝ) ^ 3 + 1)
  refine ⟨C, lt_of_lt_of_le hC2_pos (le_max_left _ _), fun q hq3 ↦ ?_⟩
  set Fq : ℕ := q ^ 4 + q ^ 3 + q ^ 2 + q + 2
  have hFq_pos : 0 < Fq := by positivity
  have hrad_Fq_pos : 0 < radical Fq := by
    unfold radical; exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  by_cases hq_large : Q_max ≤ q
  · have hq_QA : Q_A ≤ q := le_trans (le_max_left _ _) hq_large
    have hq_QH : Q_H ≤ q := le_trans (le_max_right _ _) hq_large
    set aZ : ℤ := A.eval (q : ℤ)
    set bZ : ℤ := B.eval (q : ℤ)
    have habZ : aZ + bZ = (D_Φ : ℤ) := by
      dsimp only [aZ, bZ, B]; rw [Polynomial.eval_sub, Polynomial.eval_C]; ring
    have ha_bounds := hQA q hq_QA
    rw [hA_deg] at ha_bounds
    have hHZ_q_ne : HZ.eval (q : ℤ) ≠ 0 := hQH q hq_QH
    set aN : ℕ := aZ.natAbs
    set bN : ℕ := bZ.natAbs
    set g : ℕ := Nat.gcd aN bN
    have haN_gt_D : D_Φ < aN := by omega
    have hbN_pos : 0 < bN := by
      by_contra h0
      have hb0 : bZ = 0 := Int.natAbs_eq_zero.mp (by omega)
      rw [hb0, add_zero] at habZ
      have : aN = D_Φ := by dsimp only [aN]; rw [habZ]; exact Int.natAbs_natCast D_Φ
      omega
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left bN (by omega)
    have hg_dvd_D : g ∣ D_Φ := by
      have hga : (g : ℤ) ∣ aZ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left aN bN)
      have hgb : (g : ℤ) ∣ bZ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right aN bN)
      have hgd : (g : ℤ) ∣ (D_Φ : ℤ) := by rw [← habZ]; exact dvd_add hga hgb
      exact Int.natCast_dvd_natCast.mp hgd
    have hg_le_D : g ≤ D_Φ := Nat.le_of_dvd hDΦ_pos hg_dvd_D
    -- Bound `radical (aN * bN * D_Φ)`.
    have hrad_bound : radical (aN * bN * D_Φ) ≤ K_const * CH * radical Fq * q ^ (M - 3) := by
      have hHZ_pos : 0 < (HZ.eval (q : ℤ)).natAbs := Int.natAbs_pos.mpr hHZ_q_ne
      have hR_target_pos : 0 < K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs :=
        Nat.mul_pos (Nat.mul_pos hKconst_pos hrad_Fq_pos) hHZ_pos
      have hrad_step : radical (aN * bN * D_Φ) ≤ K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs := by
        refine radical_le_of_prime_dvd_zpc hR_target_pos fun r hr hpd ↦ ?_
        have hFZ_eval : (FZ.eval (q : ℤ)).natAbs = Fq := by
          dsimp only [FZ, Fq]
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
          norm_cast
        have hR01_eval := congrArg (Polynomial.eval (q : ℤ)) hid_R01
        simp only [Polynomial.eval_mul, Polynomial.eval_C] at hR01_eval
        have hA_eval := congrArg (Polynomial.eval (q : ℤ)) hid_A
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at hA_eval
        have hB_eval := congrArg (Polynomial.eval (q : ℤ)) hid_B
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at hB_eval
        have hr_of_R01 : r ∣ (R₀Z.eval (q : ℤ)).natAbs ∨ r ∣ (R₁Z.eval (q : ℤ)).natAbs →
            r ∣ K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs := by
          intro hR01_r
          have hr_lhs : (r : ℤ) ∣ (D_H : ℤ) * R₀Z.eval (q : ℤ) * R₁Z.eval (q : ℤ) := by
            rcases hR01_r with h0 | h1
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h0) _) _
            · exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h1) _
          rw [hR01_eval] at hr_lhs
          have hr_rhs : r ∣ D_R0 * D_R1 * Fq * (HZ.eval (q : ℤ)).natAbs := by
            have h1 := Int.natAbs_dvd_natAbs.mpr hr_lhs
            rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
              hFZ_eval] at h1
            exact h1
          rcases hr.dvd_mul.mp hr_rhs with h1 | hH_r
          · rcases hr.dvd_mul.mp h1 with hDR | hFq_r
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans hDR ⟨D_Φ * D_Q0 * D_Q1, by dsimp only [K_const]; ring⟩) _) _
            · have hr_rad : r ∣ radical Fq := by
                unfold radical
                exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hr, hFq_r, hFq_pos.ne'⟩)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_rad _) _
          · exact dvd_mul_of_dvd_right hH_r _
        rcases hr.dvd_mul.mp hpd with hab | hD
        · rcases hr.dvd_mul.mp hab with ha_r | hb_r
          · have hr_lhs : (r : ℤ) ∣ ((D_R0 ^ (M + 1) : ℕ) : ℤ) * aZ * Q₀Z.eval (q : ℤ) :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr ha_r) _) _
            rw [hA_eval] at hr_lhs
            have hr_rhs : r ∣ D_Φ * D_Q0 * (R₀Z.eval (q : ℤ)).natAbs ^ (M + 1) := by
              have h1 := Int.natAbs_dvd_natAbs.mpr hr_lhs
              rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h1
              exact h1
            rcases hr.dvd_mul.mp hr_rhs with hDQ | hR0p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans hDQ ⟨D_Q1 * D_R0 * D_R1, by dsimp only [K_const]; ring⟩) _) _
            · exact hr_of_R01 (Or.inl (hr.dvd_of_dvd_pow hR0p))
          · have hr_lhs : (r : ℤ) ∣ ((D_R1 ^ (M + 1) : ℕ) : ℤ) * bZ * Q₁Z.eval (q : ℤ) :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hb_r) _) _
            rw [hB_eval] at hr_lhs
            have hr_rhs : r ∣ D_Φ * D_Q1 * (R₁Z.eval (q : ℤ)).natAbs ^ (M + 1) := by
              have h1 := Int.natAbs_dvd_natAbs.mpr hr_lhs
              rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h1
              exact h1
            rcases hr.dvd_mul.mp hr_rhs with hDQ | hR1p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans hDQ ⟨D_Q0 * D_R0 * D_R1, by dsimp only [K_const]; ring⟩) _) _
            · exact hr_of_R01 (Or.inr (hr.dvd_of_dvd_pow hR1p))
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans hD ⟨D_Q0 * D_Q1 * D_R0 * D_R1, by dsimp only [K_const]; ring⟩) _) _
      have hHZ_ub : (HZ.eval (q : ℤ)).natAbs ≤ CH * q ^ (M - 3) :=
        le_trans (hCH q (by omega)) (Nat.mul_le_mul_left CH (Nat.pow_le_pow_right (by omega) hHZ_deg))
      calc radical (aN * bN * D_Φ)
          ≤ K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs := hrad_step
        _ ≤ K_const * radical Fq * (CH * q ^ (M - 3)) := Nat.mul_le_mul_left _ hHZ_ub
        _ = K_const * CH * radical Fq * q ^ (M - 3) := by ring
    -- Apply `EffectiveABC` at `ε = δ / M` by splitting on the sign of `aZ`.
    have habc_ineq : (q : ℝ) ^ M / (2 * (D_Φ : ℝ)) <
        K ε * (C₁ * (radical Fq : ℝ) * (q : ℝ) ^ (M - 3)) ^ (1 + ε) := by
      have hrad_sub : ∀ x y z : ℕ, x * y * z ∣ aN * bN * D_Φ →
          radical (x * y * z) ≤ K_const * CH * radical Fq * q ^ (M - 3) := fun x y z hd ↦
        le_trans (radical_le_of_prime_dvd_zpc (by
          unfold radical; exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
          fun r hr hpr ↦ by
            unfold radical
            exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr
              ⟨hr, dvd_trans hpr hd, Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) hDΦ_pos.ne'⟩))
          hrad_bound
      have hrad_cast : ∀ R : ℕ, R ≤ K_const * CH * radical Fq * q ^ (M - 3) →
          (R : ℝ) ^ (1 + ε) ≤ (C₁ * (radical Fq : ℝ) * (q : ℝ) ^ (M - 3)) ^ (1 + ε) := fun R hR ↦ by
        refine Real.rpow_le_rpow (Nat.cast_nonneg R) ?_ (by positivity)
        have hR' : (R : ℝ) ≤ ((K_const * CH * radical Fq * q ^ (M - 3) : ℕ) : ℝ) := by exact_mod_cast hR
        simpa only [C₁, Nat.cast_mul, Nat.cast_pow] using hR'
      have haN_div_ge : (q : ℝ) ^ M / (2 * (D_Φ : ℝ)) ≤ ((aN / g : ℕ) : ℝ) := by
        have hmul : aN / g * g = aN := Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)
        have h1 : q ^ M ≤ 2 * (aN / g * D_Φ) := by
          calc q ^ M ≤ 2 * aN := ha_bounds.1
            _ = 2 * (aN / g * g) := by rw [hmul]
            _ ≤ 2 * (aN / g * D_Φ) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hg_le_D)
        have h2 : (q : ℝ) ^ M ≤ ((aN / g : ℕ) : ℝ) * (2 * (D_Φ : ℝ)) := by
          have h1r : ((q ^ M : ℕ) : ℝ) ≤ ((2 * (aN / g * D_Φ) : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at h1r; linarith
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (D_Φ : ℝ))).mpr h2
      rcases le_or_gt 0 aZ with ha_nn | ha_neg
      · -- `aZ > D_Φ`: triple `(D_Φ / g) + (bN / g) = (aN / g)`.
        have haN_eq : (aN : ℤ) = aZ := Int.natAbs_of_nonneg ha_nn
        have hb_neg : bZ < 0 := by omega
        have hbN_eq : (bN : ℤ) = -bZ := by dsimp only [bN]; omega
        have hsum_nat : D_Φ + bN = aN := by omega
        have hsum_div : D_Φ / g + bN / g = aN / g := by
          apply Nat.eq_of_mul_eq_mul_right hg_pos
          rw [add_mul, Nat.div_mul_cancel hg_dvd_D, Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN),
            Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)]
          exact hsum_nat
        have hgcd_Db : Nat.gcd D_Φ bN = g := by
          dsimp only [g]; rw [← hsum_nat, Nat.gcd_add_self_left]
        have hcop_div : Nat.Coprime (D_Φ / g) (bN / g) := by
          rw [← hgcd_Db]; exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd_Db]; exact hg_pos)
        have habc_r := (hABC ε hε_pos).2 (D_Φ / g) (bN / g) (aN / g)
          (Nat.div_pos hg_le_D hg_pos) (Nat.div_pos (Nat.le_of_dvd hbN_pos (Nat.gcd_dvd_right aN bN)) hg_pos)
          hsum_div hcop_div
        have hdvd_prod : (D_Φ / g) * (bN / g) * (aN / g) ∣ aN * bN * D_Φ := by
          refine ⟨g ^ 3, ?_⟩
          have h1 := Nat.div_mul_cancel hg_dvd_D
          have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN)
          have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)
          calc aN * bN * D_Φ = (aN / g * g) * (bN / g * g) * (D_Φ / g * g) := by rw [h1, h2, h3]
            _ = (D_Φ / g) * (bN / g) * (aN / g) * g ^ 3 := by ring
        exact lt_of_le_of_lt haN_div_ge
          (lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left (hrad_cast _ (hrad_sub _ _ _ hdvd_prod)) hKε_pos.le))
      · -- `aZ < 0`: triple `(aN / g) + (D_Φ / g) = (bN / g)`.
        have haN_eq : (aN : ℤ) = -aZ := by dsimp only [aN]; omega
        have hb_pos : 0 < bZ := by omega
        have hbN_eq : (bN : ℤ) = bZ := Int.natAbs_of_nonneg hb_pos.le
        have hsum_nat : aN + D_Φ = bN := by omega
        have hsum_div : aN / g + D_Φ / g = bN / g := by
          apply Nat.eq_of_mul_eq_mul_right hg_pos
          rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN), Nat.div_mul_cancel hg_dvd_D,
            Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN)]
          exact hsum_nat
        have hgcd_aD : Nat.gcd aN D_Φ = g := by
          dsimp only [g]; rw [← hsum_nat, Nat.gcd_self_add_right]
        have hcop_div : Nat.Coprime (aN / g) (D_Φ / g) := by
          rw [← hgcd_aD]; exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd_aD]; exact hg_pos)
        have habc_r := (hABC ε hε_pos).2 (aN / g) (D_Φ / g) (bN / g)
          (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left aN bN)) hg_pos)
          (Nat.div_pos hg_le_D hg_pos) hsum_div hcop_div
        have hdvd_prod : (aN / g) * (D_Φ / g) * (bN / g) ∣ aN * bN * D_Φ := by
          refine ⟨g ^ 3, ?_⟩
          have h1 := Nat.div_mul_cancel hg_dvd_D
          have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN)
          have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)
          calc aN * bN * D_Φ = (aN / g * g) * (bN / g * g) * (D_Φ / g * g) := by rw [h1, h2, h3]
            _ = (aN / g) * (D_Φ / g) * (bN / g) * g ^ 3 := by ring
        have haN_le_bN : ((aN / g : ℕ) : ℝ) ≤ ((bN / g : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_le_div_right (by omega : aN ≤ bN)
        exact lt_of_le_of_lt (le_trans haN_div_ge haN_le_bN)
          (lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left (hrad_cast _ (hrad_sub _ _ _ hdvd_prod)) hKε_pos.le))
    -- Take `(1 + ε)`-th roots to get `(q : ℝ) ^ (3 - δ) < C₂ * radical Fq ≤ C * radical Fq`.
    have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (by omega)
    have hstep1 : (q : ℝ) ^ ((3 : ℝ) - ((M - 3 : ℕ) : ℝ) * ε) <
        (2 * (D_Φ : ℝ) * K ε * C₁ ^ (1 + ε)) * (radical Fq : ℝ) ^ (1 + ε) := by
      have hmul := mul_lt_mul_of_pos_right habc_ineq (by positivity : (0 : ℝ) < 2 * (D_Φ : ℝ))
      rw [div_mul_cancel₀ _ (by positivity : (2 * (D_Φ : ℝ)) ≠ 0)] at hmul
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (q : ℝ) (M - 3), ← Real.rpow_mul hq_rpos.le] at hmul
      have hdiv_pos : (0 : ℝ) < (q : ℝ) ^ (((M - 3 : ℕ) : ℝ) * (1 + ε)) := by positivity
      have hq_split : (q : ℝ) ^ M =
          (q : ℝ) ^ ((3 : ℝ) - ((M - 3 : ℕ) : ℝ) * ε) * (q : ℝ) ^ (((M - 3 : ℕ) : ℝ) * (1 + ε)) := by
        rw [← Real.rpow_natCast (q : ℝ) M, ← Real.rpow_add hq_rpos]
        congr 1
        have hM3 : ((M - 3 : ℕ) : ℝ) = (M : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hM3]; ring
      rw [hq_split] at hmul
      have hmul' : (q : ℝ) ^ ((3 : ℝ) - ((M - 3 : ℕ) : ℝ) * ε) *
            (q : ℝ) ^ (((M - 3 : ℕ) : ℝ) * (1 + ε)) <
          ((2 * (D_Φ : ℝ) * K ε * C₁ ^ (1 + ε)) * (radical Fq : ℝ) ^ (1 + ε)) *
            (q : ℝ) ^ (((M - 3 : ℕ) : ℝ) * (1 + ε)) := by
        linarith
      exact lt_of_mul_lt_mul_right hmul' hdiv_pos.le
    have hroot := Real.rpow_lt_rpow (by positivity) hstep1 (by positivity : (0 : ℝ) < 1 / (1 + ε))
    rw [← Real.rpow_mul hq_rpos.le,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel (by positivity : (1 + ε : ℝ) ≠ 0), Real.rpow_one] at hroot
    have hexp_gt : 3 - δ < (3 - ((M - 3 : ℕ) : ℝ) * ε) * (1 / (1 + ε)) := by
      have hM3 : ((M - 3 : ℕ) : ℝ) = (M : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hMε : (M : ℝ) * ε = δ := mul_div_cancel₀ δ hM_rpos.ne'
      have hsimp : (3 - ((M - 3 : ℕ) : ℝ) * ε) * (1 / (1 + ε)) = 3 - δ / (1 + ε) := by
        rw [hM3]
        have h1 : 3 - ((M : ℝ) - 3) * ε = 3 * (1 + ε) - (M : ℝ) * ε := by ring
        rw [h1, hMε]; field_simp [show (1 + ε : ℝ) ≠ 0 by positivity]
      rw [hsimp]
      have hlt : δ / (1 + ε) < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + ε)).mpr (by nlinarith)
      linarith
    have hq_lt : (q : ℝ) ^ (3 - δ) < C₂ * (radical Fq : ℝ) :=
      lt_trans (Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hexp_gt) hroot
    exact lt_of_lt_of_le hq_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · -- Small `3 ≤ q < Q_max`: absorbed into `C ≥ Q_max^3 + 1`.
    have hq_lt_Q : (q : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast (by omega : q ≤ Q_max)
    have h1 : (q : ℝ) ^ (3 - δ) ≤ (q : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by linarith)
    have h2 : (q : ℝ) ^ (3 : ℝ) ≤ (Q_max : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg q) hq_lt_Q 3
    have h3 : (Q_max : ℝ) ^ 3 < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hrad_ge1 : (1 : ℝ) ≤ (radical Fq : ℝ) := Nat.one_le_cast.mpr hrad_Fq_pos
    calc (q : ℝ) ^ (3 - δ) ≤ (Q_max : ℝ) ^ 3 := le_trans h1 h2
      _ < C := h3
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (radical Fq : ℝ) := mul_le_mul_of_nonneg_left hrad_ge1 (lt_of_lt_of_le hC2_pos (le_max_left _ _)).le

/-! ### Private `EffectiveABC` & Odd-Perfect Helpers for Block 2 & Block 4 (`_zpc`) -/

private theorem m_pos_zpc {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_zpc {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_zpc {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_zpc {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
  exact odd_of_dvd_odd_zpc hodd hd_dvd_n

private theorem prime_ge3_of_mem_index_zpc {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqo : Odd q := odd_of_dvd_odd_zpc (index_odd_zpc hodd P) (Nat.dvd_of_mem_primeFactors hq)
  rcases hqo with ⟨k, hk⟩
  have := hqp.two_le
  omega

private theorem prime_mem_m_of_mem_index_zpc {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_zpc P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_zpc P).ne').mp hqm⟩

private theorem radical_pos_zpc (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem abc_nat_pow_zpc (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_zpc (a * b * c)) hrad
  have hrad_r : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hrad
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by positivity)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg c) hN.ne'
  have hrpow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN_rpos.ne']; push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, hrpow] at hpow
  exact hpow

private theorem rad_eq_prod_zpc {n q₁ q₂ q₀ : ℕ} (P : OddPerfectParams n)
    (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀) (hpf_d : P.index.primeFactors = {q₁, q₂, q₀}) :
    radical P.index = q₁ * q₂ * q₀ := by
  unfold radical
  rw [hpf_d,
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.prod_singleton, mul_assoc]

private theorem rad_lt_q0_cube_zpc {n q₁ q₂ q₀ : ℕ} (P : OddPerfectParams n)
    (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀) (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀_pos : 0 < q₀) :
    radical P.index < q₀ ^ 3 := by
  rw [rad_eq_prod_zpc P hq₁₂ hq₂₀ hpf_d]
  have h12 : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀
  calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right h12 hq₀_pos
    _ = q₀ ^ 3 := by ring

private def nielBound_zpc (k : ℕ) : ℕ := 2 ^ (4 ^ k)

private theorem lt_nielBound_of_le_zpc {n m k : ℕ} (h1 : n < 2 ^ (4 ^ m)) (h2 : m ≤ k) :
    n < nielBound_zpc k := by
  unfold nielBound_zpc
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h2))

/-- **HEADLINE #1 (0-`Poly` Annihilation of the Unique `e₀ = 2, g = 1, q₀ = q_max` Survivor)**:
Under `EffectiveABCConjectureStmt K` alone, there exists `B : ℕ` such that every odd perfect
number `n` with `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`),
`P.m.factorization q₀ = 2`, `eulerGeneratorCofactor P q₀ = 1` (`P.p = σ(q₀^4)`), satisfies `n < B`. -/
theorem lock_c_omega_three_e0_two_g1_qmax_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 2 →
        eulerGeneratorCofactor P q₀ = 1 →
        n < B := by
  obtain ⟨C, hC_pos, hGran⟩ :=
    granville_rad_phi5_add_one_of_effective_abc K hABC (1 / 24 : ℝ) (by norm_num)
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  set M₀ : ℝ := max ((8 * C ^ 2) ^ 12) ((8 * C ^ 2) ^ 120 * K (1 / 24) ^ 24)
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M₀
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 3)
  refine ⟨max B_rad (nielBound_zpc 10) + 1,
    fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he0_2 hg1 ↦ ?_⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₀_d : q₀ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₀_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_index_zpc hodd P hq₀_d
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hpg1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hg1
  have hp_eq : P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    have h1 := hpg1.1
    rw [he0_2, show 2 * 2 = 4 by decide, sigma_one_prime_pow hq₀_p] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one] at h1
    linarith
  have hp1_eq : 2 * P.s * P.v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by
    have h1 := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one] at h1
    linarith
  have hq₀_ns : ¬ (q₀ ∣ P.s) := hpg1.2.2.1
  -- Granville lower bound at `δ = 1 / 24`: `q₀ ^ (23 / 12) < 8 * C ^ 2 * P.s`.
  have hrad_2sv2 : radical (2 * P.s * P.v ^ 2) ≤ 2 * P.s * P.v := by
    refine radical_le_of_prime_dvd_zpc (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos)
      fun r hr hpd ↦ ?_
    rcases hr.dvd_mul.mp hpd with h2s | hv2
    · exact dvd_mul_of_dvd_left h2s P.v
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have h2sv2_lt : (2 * P.s * P.v ^ 2 : ℝ) < 2 * (q₀ : ℝ) ^ 4 := by
    have hnat : 2 * P.s * P.v ^ 2 < 2 * q₀ ^ 4 := by
      rw [hp1_eq]
      have h1 : q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < q₀ ^ 4 := by
        have h3 : 3 ≤ q₀ := hq₀_ge3
        nlinarith [sq_nonneg q₀, sq_nonneg (q₀ - 3)]
      omega
    exact_mod_cast hnat
  have hv_lt : (P.v : ℝ) < 2 * C * (q₀ : ℝ) ^ (25 / 24 : ℝ) := by
    have hg := hGran q₀ hq₀_ge3
    rw [← hp1_eq] at hg
    have hrad_r : (radical (2 * P.s * P.v ^ 2) : ℝ) ≤ (2 * P.s * P.v : ℝ) := by exact_mod_cast hrad_2sv2
    have hmul : (q₀ : ℝ) ^ (3 - (1 / 24 : ℝ)) * (P.v : ℝ) < C * (2 * (q₀ : ℝ) ^ 4) := by
      calc (q₀ : ℝ) ^ (3 - (1 / 24 : ℝ)) * (P.v : ℝ)
          < (C * (radical (2 * P.s * P.v ^ 2) : ℝ)) * (P.v : ℝ) :=
            mul_lt_mul_of_pos_right hg (Nat.cast_pos.mpr P.hv_pos)
        _ ≤ C * (2 * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa using hrad_r) hC_pos.le)
              (Nat.cast_nonneg _)
        _ = C * (2 * (P.s : ℝ) * (P.v : ℝ) ^ 2) := by ring
        _ < C * (2 * (q₀ : ℝ) ^ 4) := mul_lt_mul_of_pos_left h2sv2_lt hC_pos
    have hq4_split : (q₀ : ℝ) ^ 4 = (q₀ : ℝ) ^ (3 - (1 / 24 : ℝ)) * (q₀ : ℝ) ^ (25 / 24 : ℝ) := by
      rw [← Real.rpow_natCast (q₀ : ℝ) 4, ← Real.rpow_add hq₀_rpos]; congr 1; norm_num
    rw [hq4_split] at hmul
    have hmul' : (P.v : ℝ) * (q₀ : ℝ) ^ (3 - (1 / 24 : ℝ)) <
        (2 * C * (q₀ : ℝ) ^ (25 / 24 : ℝ)) * (q₀ : ℝ) ^ (3 - (1 / 24 : ℝ)) := by linarith
    exact lt_of_mul_lt_mul_right hmul' (by positivity)
  have hs_lb : (q₀ : ℝ) ^ (23 / 12 : ℝ) < 8 * C ^ 2 * (P.s : ℝ) := by
    have hq4_lt : (q₀ : ℝ) ^ 4 < 2 * (P.s : ℝ) * (P.v : ℝ) ^ 2 := by
      have hnat : q₀ ^ 4 < 2 * P.s * P.v ^ 2 := by rw [hp1_eq]; omega
      exact_mod_cast hnat
    have hv2_lt : (P.v : ℝ) ^ 2 < 4 * C ^ 2 * (q₀ : ℝ) ^ (25 / 12 : ℝ) := by
      have h1 := pow_lt_pow_left₀ hv_lt (Nat.cast_nonneg P.v) (by decide : 2 ≠ 0)
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ (25 / 24 : ℝ)) 2,
        ← Real.rpow_mul hq₀_rpos.le] at h1
      have hexp : (25 / 24 : ℝ) * (2 : ℕ) = 25 / 12 := by norm_num
      rw [hexp] at h1; linarith
    have hcomb : (q₀ : ℝ) ^ 4 < (8 * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (25 / 12 : ℝ) := by
      calc (q₀ : ℝ) ^ 4 < 2 * (P.s : ℝ) * (P.v : ℝ) ^ 2 := hq4_lt
        _ < 2 * (P.s : ℝ) * (4 * C ^ 2 * (q₀ : ℝ) ^ (25 / 12 : ℝ)) :=
            mul_lt_mul_of_pos_left hv2_lt (mul_pos (by norm_num) (Nat.cast_pos.mpr P.hs_pos))
        _ = (8 * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (25 / 12 : ℝ) := by ring
    have hq4_split : (q₀ : ℝ) ^ 4 = (q₀ : ℝ) ^ (23 / 12 : ℝ) * (q₀ : ℝ) ^ (25 / 12 : ℝ) := by
      rw [← Real.rpow_natCast (q₀ : ℝ) 4, ← Real.rpow_add hq₀_rpos]; congr 1; norm_num
    rw [hq4_split] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- `P.s ∣ q₁ * q₂` (since `P.s` is squarefree, `P.s ∣ P.index`, and `q₀ ∤ P.s`).
  have hs_dvd_q1q2 : P.s ∣ q₁ * q₂ := by
    have hrad_s_eq : radical P.s = P.s := by
      unfold radical
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self P.hs_pos.ne']
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have h1 : 1 ≤ P.s.factorization r :=
        (hrp.dvd_iff_one_le_factorization P.hs_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
      have h2 : ¬ 2 ≤ P.s.factorization r := fun hge ↦ by
        have hd2 : r * r ∣ P.s := by
          rw [← sq]; exact (hrp.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr hge
        exact hrp.not_isUnit (P.hs_squarefree r hd2)
      have : P.s.factorization r = 1 := by omega
      rw [this, pow_one]
    rw [← hrad_s_eq]
    unfold radical
    have hsub : P.s.primeFactors ⊆ {q₁, q₂} := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrs := Nat.dvd_of_mem_primeFactors hr
      have hrd : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrs ⟨P.u ^ 2, rfl⟩, (index_pos_zpc P).ne'⟩
      rw [hpf_d] at hrd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrd ⊢
      rcases hrd with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hrs hq₀_ns
    have hprod_eq : ∏ r ∈ ({q₁, q₂} : Finset ℕ), r = q₁ * q₂ := by
      rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]
    rw [← hprod_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  -- Helper: bounding `q₀ ≤ Q_bd` closes `n < B_rad < max B_rad ... + 1`.
  have hclose_of_q0_le : (q₀ : ℝ) < M₀ → n < max B_rad (nielBound_zpc 10) + 1 := by
    intro hlt
    have hq0_lt_Q : q₀ < Q_bd := Nat.cast_lt.mp (lt_trans hlt hQ_bd)
    have hrad_le : radical P.index ≤ Q_bd ^ 3 :=
      le_trans (rad_lt_q0_cube_zpc P hq₁₂ hq₂₀ hpf_d hq₀_p.pos).le
        (Nat.pow_le_pow_left hq0_lt_Q.le 3)
    have hn := hB_rad n hodd hperf P hrad_le
    exact lt_of_lt_of_le hn (le_trans (le_max_left _ _) (Nat.le_succ _))
  by_cases hs_lt : P.s < q₁ * q₂
  · -- `P.s < q₁ * q₂` forces `P.s ≤ q₂ < q₀`, bounding `q₀`.
    have hs_le_q2 : P.s ≤ q₂ := by
      by_cases h1 : q₁ ∣ P.s
      · rcases h1 with ⟨t, ht⟩
        have ht_dvd_q2 : t ∣ q₂ := by
          rcases hs_dvd_q1q2 with ⟨w, hw⟩
          exact ⟨w, Nat.eq_of_mul_eq_mul_left hq₁_p.pos (by rw [← mul_assoc, ← ht]; exact hw)⟩
        rcases hq₂_p.eq_one_or_self_of_dvd t ht_dvd_q2 with rfl | rfl
        · omega
        · omega
      · have hcop1 : Nat.Coprime P.s q₁ := (hq₁_p.coprime_iff_not_dvd.mpr h1).symm
        exact Nat.le_of_dvd hq₂_p.pos (hcop1.dvd_of_dvd_mul_left hs_dvd_q1q2)
    have hs_lt_q0 : (P.s : ℝ) < (q₀ : ℝ) := by exact_mod_cast lt_of_le_of_lt hs_le_q2 hq₂₀
    have hq11 : (q₀ : ℝ) ^ (11 / 12 : ℝ) < 8 * C ^ 2 := by
      have h1 : (q₀ : ℝ) ^ (23 / 12 : ℝ) < 8 * C ^ 2 * (q₀ : ℝ) :=
        lt_trans hs_lb (mul_lt_mul_of_pos_left hs_lt_q0 (by positivity))
      have hsplit : (q₀ : ℝ) ^ (23 / 12 : ℝ) = (q₀ : ℝ) ^ (11 / 12 : ℝ) * (q₀ : ℝ) := by
        conv_rhs => arg 2; rw [← Real.rpow_one (q₀ : ℝ)]
        rw [← Real.rpow_add hq₀_rpos]; congr 1; norm_num
      rw [hsplit] at h1
      exact lt_of_mul_lt_mul_right h1 hq₀_rpos.le
    have hq_pow11 : (q₀ : ℝ) ^ 11 < (8 * C ^ 2) ^ 12 := by
      have h1 := pow_lt_pow_left₀ hq11 (by positivity) (by decide : 12 ≠ 0)
      rw [← Real.rpow_natCast ((q₀ : ℝ) ^ (11 / 12 : ℝ)) 12, ← Real.rpow_mul hq₀_rpos.le] at h1
      have hexp : (11 / 12 : ℝ) * (12 : ℕ) = (11 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast] at h1; exact h1
    have hq_lt_M0 : (q₀ : ℝ) < M₀ := by
      have hle : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 11 := by
        exact_mod_cast Nat.le_self_pow (by decide : 11 ≠ 0) q₀
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hq_pow11 (le_max_left _ _))
    exact hclose_of_q0_le hq_lt_M0
  · -- `P.s = q₁ * q₂`: `q₀^11 < (8*C^2)^12 * q₁^12` (and same for `q₂`).
    have hs_eq : P.s = q₁ * q₂ :=
      le_antisymm (Nat.le_of_dvd (Nat.mul_pos hq₁_p.pos hq₂_p.pos) hs_dvd_q1q2) (by omega)
    have hq1_lb : (q₀ : ℝ) ^ 11 < (8 * C ^ 2) ^ 12 * (q₁ : ℝ) ^ 12 := by
      have hq2_lt : (q₂ : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₂₀
      have h1 : (q₀ : ℝ) ^ (23 / 12 : ℝ) < (8 * C ^ 2 * (q₁ : ℝ)) * (q₀ : ℝ) := by
        calc (q₀ : ℝ) ^ (23 / 12 : ℝ) < 8 * C ^ 2 * ((q₁ * q₂ : ℕ) : ℝ) := by rw [← hs_eq]; exact hs_lb
          _ = 8 * C ^ 2 * (q₁ : ℝ) * (q₂ : ℝ) := by push_cast; ring
          _ < 8 * C ^ 2 * (q₁ : ℝ) * (q₀ : ℝ) :=
              mul_lt_mul_of_pos_left hq2_lt (mul_pos (by positivity) (Nat.cast_pos.mpr hq₁_p.pos))
      have hsplit : (q₀ : ℝ) ^ (23 / 12 : ℝ) = (q₀ : ℝ) ^ (11 / 12 : ℝ) * (q₀ : ℝ) := by
        conv_rhs => arg 2; rw [← Real.rpow_one (q₀ : ℝ)]
        rw [← Real.rpow_add hq₀_rpos]; congr 1; norm_num
      rw [hsplit] at h1
      have h2 := lt_of_mul_lt_mul_right h1 hq₀_rpos.le
      have h3 := pow_lt_pow_left₀ h2 (by positivity) (by decide : 12 ≠ 0)
      rw [← Real.rpow_natCast ((q₀ : ℝ) ^ (11 / 12 : ℝ)) 12, ← Real.rpow_mul hq₀_rpos.le,
        mul_pow] at h3
      have hexp : (11 / 12 : ℝ) * (12 : ℕ) = (11 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast] at h3; exact h3
    -- Helper: any `qi ∈ {q₁, q₂}` with `2 ≤ e_i` closes via `EffectiveABC(1/24)`!
    have hclose_of_e_ge2 : ∀ qi : ℕ, qi ∈ P.index.primeFactors → qi < q₀ →
        (q₀ : ℝ) ^ 11 < (8 * C ^ 2) ^ 12 * (qi : ℝ) ^ 12 → 2 ≤ P.m.factorization qi →
        n < max B_rad (nielBound_zpc 10) + 1 := by
      intro qi hqi_d hqi_lt hqi_lb hei_ge2
      have hqi_p : qi.Prime := Nat.prime_of_mem_primeFactors hqi_d
      set ei := P.m.factorization qi
      have hσi_dvd_d : σ 1 (qi ^ (2 * ei)) ∣ P.index := by
        obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
        have heq_q0 : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
        rw [← heq_q0] at hrest
        exact hrest.2.2.2.1 qi (prime_mem_m_of_mem_index_zpc P hqi_d).1 hqi_lt.ne
      have hrad_abc : radical (1 * ((qi - 1) * σ 1 (qi ^ (2 * ei))) * qi ^ (2 * ei + 1)) ≤ q₀ ^ 4 := by
        have hle_prod : radical (1 * ((qi - 1) * σ 1 (qi ^ (2 * ei))) * qi ^ (2 * ei + 1)) ≤
            (qi - 1) * radical P.index := by
          refine radical_le_of_prime_dvd_zpc
            (Nat.mul_pos (by have := hqi_p.two_le; omega) (radical_pos_zpc P.index)) fun r hr hpd ↦ ?_
          rw [one_mul] at hpd
          rcases hr.dvd_mul.mp hpd with h1 | hpow
          · rcases hr.dvd_mul.mp h1 with hqm1 | hσi
            · exact dvd_mul_of_dvd_left hqm1 _
            · exact dvd_mul_of_dvd_right (by
                unfold radical
                exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr
                  ⟨hr, dvd_trans hσi hσi_dvd_d, (index_pos_zpc P).ne'⟩)) _
          · have hr_eq : r = qi := (Nat.prime_dvd_prime_iff_eq hr hqi_p).mp (hr.dvd_of_dvd_pow hpow)
            rw [hr_eq]
            exact dvd_mul_of_dvd_right (by unfold radical; exact Finset.dvd_prod_of_mem _ hqi_d) _
        have h1 : (qi - 1) * radical P.index < q₀ * q₀ ^ 3 :=
          Nat.mul_lt_mul'' (by omega) (rad_lt_q0_cube_zpc P hq₁₂ hq₂₀ hpf_d hq₀_p.pos)
        calc radical (1 * ((qi - 1) * σ 1 (qi ^ (2 * ei))) * qi ^ (2 * ei + 1))
            ≤ (qi - 1) * radical P.index := hle_prod
          _ ≤ q₀ ^ 4 := by rw [show q₀ ^ 4 = q₀ * q₀ ^ 3 by ring]; exact h1.le
      have hσi_pos : 0 < σ 1 (qi ^ (2 * ei)) := by
        rw [sigma_one_prime_pow hqi_p]
        exact Finset.sum_pos (fun j _ ↦ pow_pos hqi_p.pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
      have habc := abc_nat_pow_zpc K hABC 24 Nat.one_pos
        (Nat.mul_pos (by have := hqi_p.two_le; omega) hσi_pos)
        (one_add_pred_mul_sigma_one_prime_pow hqi_p (2 * ei))
        (Nat.coprime_one_left _) hrad_abc (by decide)
      rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at habc
      have hqi120 : (qi : ℝ) ^ 120 < K (1 / 24) ^ 24 * (q₀ : ℝ) ^ 100 := by
        have hpow_le : qi ^ 5 ≤ qi ^ (2 * ei + 1) := Nat.pow_le_pow_right hqi_p.pos (by omega)
        calc (qi : ℝ) ^ 120 = ((qi ^ 5 : ℕ) : ℝ) ^ 24 := by rw [Nat.cast_pow, ← pow_mul]
          _ ≤ ((qi ^ (2 * ei + 1) : ℕ) : ℝ) ^ 24 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpow_le) 24
          _ < K (1 / 24) ^ 24 * ((q₀ ^ 4 : ℕ) : ℝ) ^ 25 := habc
          _ = K (1 / 24) ^ 24 * (q₀ : ℝ) ^ 100 := by rw [Nat.cast_pow, ← pow_mul]
      have hq10 : (q₀ : ℝ) ^ 10 < (8 * C ^ 2) ^ 120 * K (1 / 24) ^ 24 := by
        have h10 := pow_lt_pow_left₀ hqi_lb (by positivity) (by decide : 10 ≠ 0)
        have hcomb : (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 100 <
            ((8 * C ^ 2) ^ 120 * K (1 / 24) ^ 24) * (q₀ : ℝ) ^ 100 := by
          calc (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 100 = ((q₀ : ℝ) ^ 11) ^ 10 := by
                rw [← pow_add, ← pow_mul]
            _ < ((8 * C ^ 2) ^ 12 * (qi : ℝ) ^ 12) ^ 10 := h10
            _ = (8 * C ^ 2) ^ 120 * (qi : ℝ) ^ 120 := by rw [mul_pow, ← pow_mul, ← pow_mul]
            _ < (8 * C ^ 2) ^ 120 * (K (1 / 24) ^ 24 * (q₀ : ℝ) ^ 100) :=
                mul_lt_mul_of_pos_left hqi120 (by positivity)
            _ = ((8 * C ^ 2) ^ 120 * K (1 / 24) ^ 24) * (q₀ : ℝ) ^ 100 := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq_lt_M0 : (q₀ : ℝ) < M₀ := by
        have hle : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 10 := by
          exact_mod_cast Nat.le_self_pow (by decide : 10 ≠ 0) q₀
        exact lt_of_le_of_lt hle (lt_of_lt_of_le hq10 (le_max_right _ _))
      exact hclose_of_q0_le hq_lt_M0
    by_cases he1_ge2 : 2 ≤ P.m.factorization q₁
    · exact hclose_of_e_ge2 q₁ hq₁_d (lt_trans hq₁₂ hq₂₀) hq1_lb he1_ge2
    · by_cases he2_ge2 : 2 ≤ P.m.factorization q₂
      · have hq2_lb : (q₀ : ℝ) ^ 11 < (8 * C ^ 2) ^ 12 * (q₂ : ℝ) ^ 12 :=
          lt_trans hq1_lb (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ (by exact_mod_cast hq₁₂) (Nat.cast_nonneg q₁) (by decide)) (by positivity))
        exact hclose_of_e_ge2 q₂ hq₂_d hq₂₀ hq2_lb he2_ge2
      · -- `e₁ = 1 ∧ e₂ = 1 ∧ e₀ = 2`: `Ω(P.index) ≤ 8`, closed unconditionally by `T17-B`!
        obtain ⟨_, hΩ_le, hn_lt⟩ :=
          alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
        have hsum_le : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 4 := by
          rw [hpf_d,
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
            Finset.sum_singleton]
          omega
        have hΩ8 : bigOmega P.index ≤ 8 := by omega
        have hn_lt10 : n < nielBound_zpc 10 := lt_nielBound_of_le_zpc hn_lt (by omega)
        exact lt_of_lt_of_le hn_lt10 (le_trans (le_max_right _ _) (Nat.le_succ _))

/-- **BONUS HEADLINE (0-`Poly` `4/7 + δ` Radical Bound on `H1 (e₀ = 2, g = 1)`)**:
Under `EffectiveABCConjectureStmt K` alone (ZERO `Poly = 0`!), for every `δ > 0`, there exists
`A > 0` such that every odd perfect number with `P.α = 1`, `e₀ = 2`, `g = 1` satisfies
`(radical n : ℝ) ≤ A * (n : ℝ) ^ (4 / 7 + δ)`. -/
theorem odd_perfect_h1_e0_two_g1_radical_four_sevenths_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 2 →
        eulerGeneratorCofactor P q₀ = 1 →
        (radical n : ℝ) ≤ A * (n : ℝ) ^ (4 / 7 + δ) := by
  set δ' : ℝ := min (δ / 4) (1 / 8)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by norm_num)
  have hδ'_le : δ' ≤ 1 / 8 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ / 4 := min_le_left _ _
  obtain ⟨C, hC_pos, hGran⟩ := granville_rad_phi5_add_one_of_effective_abc K hABC δ' hδ'_pos
  set denom : ℝ := 14 - 2 * δ'
  have hdenom_ge13 : 13 ≤ denom := by dsimp only [denom]; linarith
  have hdenom_pos : 0 < denom := by linarith
  set A : ℝ := (2 * (16 * C ^ 2) ^ (2 / denom)) ^ (1 / 2 : ℝ)
  refine ⟨A, by positivity, fun n hodd hperf P hα1 q₀ hq₀_m hp_dvd he0_2 hg1 ↦ ?_⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := by
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    exact odd_of_dvd_odd_zpc hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hpg1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hg1
  have hp_eq : P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    have h1 := hpg1.1
    rw [he0_2, show 2 * 2 = 4 by decide, sigma_one_prime_pow hq₀_p] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one] at h1
    linarith
  have hp1_eq : 2 * P.s * P.v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by
    have h1 := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one] at h1
    linarith
  have hq₀_ns : ¬ (q₀ ∣ P.s) := hpg1.2.2.1
  have hq₀_nv : ¬ (q₀ ∣ P.v) := hpg1.2.2.2.1
  -- Step 1: Granville bound gives `(q₀ : ℝ) ^ (2 - 2 * δ') < 8 * C ^ 2 * P.s`.
  have hrad_2sv2 : radical (2 * P.s * P.v ^ 2) ≤ 2 * P.s * P.v := by
    refine radical_le_of_prime_dvd_zpc (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos)
      fun r hr hpd ↦ ?_
    rcases hr.dvd_mul.mp hpd with h2s | hv2
    · exact dvd_mul_of_dvd_left h2s P.v
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
  have h2sv2_lt : (2 * P.s * P.v ^ 2 : ℝ) < 2 * (q₀ : ℝ) ^ 4 := by
    have hnat : 2 * P.s * P.v ^ 2 < 2 * q₀ ^ 4 := by
      rw [hp1_eq]; nlinarith [sq_nonneg q₀, sq_nonneg (q₀ - 3)]
    exact_mod_cast hnat
  have hv_lt : (P.v : ℝ) < 2 * C * (q₀ : ℝ) ^ (1 + δ') := by
    have hg := hGran q₀ hq₀_ge3
    rw [← hp1_eq] at hg
    have hrad_r : (radical (2 * P.s * P.v ^ 2) : ℝ) ≤ (2 * P.s * P.v : ℝ) := by exact_mod_cast hrad_2sv2
    have hmul : (q₀ : ℝ) ^ (3 - δ') * (P.v : ℝ) < C * (2 * (q₀ : ℝ) ^ 4) := by
      calc (q₀ : ℝ) ^ (3 - δ') * (P.v : ℝ)
          < (C * (radical (2 * P.s * P.v ^ 2) : ℝ)) * (P.v : ℝ) :=
            mul_lt_mul_of_pos_right hg (Nat.cast_pos.mpr P.hv_pos)
        _ ≤ C * (2 * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa using hrad_r) hC_pos.le)
              (Nat.cast_nonneg _)
        _ = C * (2 * (P.s : ℝ) * (P.v : ℝ) ^ 2) := by ring
        _ < C * (2 * (q₀ : ℝ) ^ 4) := mul_lt_mul_of_pos_left h2sv2_lt hC_pos
    have hq4_split : (q₀ : ℝ) ^ 4 = (q₀ : ℝ) ^ (3 - δ') * (q₀ : ℝ) ^ (1 + δ') := by
      rw [← Real.rpow_natCast (q₀ : ℝ) 4, ← Real.rpow_add hq₀_rpos]; congr 1; ring
    rw [hq4_split] at hmul
    have hmul' : (P.v : ℝ) * (q₀ : ℝ) ^ (3 - δ') <
        (2 * C * (q₀ : ℝ) ^ (1 + δ')) * (q₀ : ℝ) ^ (3 - δ') := by linarith
    exact lt_of_mul_lt_mul_right hmul' (by positivity)
  have hs_lb : (q₀ : ℝ) ^ (2 - 2 * δ') < 8 * C ^ 2 * (P.s : ℝ) := by
    have hq4_lt : (q₀ : ℝ) ^ 4 < 2 * (P.s : ℝ) * (P.v : ℝ) ^ 2 := by
      have hnat : q₀ ^ 4 < 2 * P.s * P.v ^ 2 := by rw [hp1_eq]; omega
      exact_mod_cast hnat
    have hv2_lt : (P.v : ℝ) ^ 2 < 4 * C ^ 2 * (q₀ : ℝ) ^ (2 + 2 * δ') := by
      have h1 := pow_lt_pow_left₀ hv_lt (Nat.cast_nonneg P.v) (by decide : 2 ≠ 0)
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ (1 + δ')) 2,
        ← Real.rpow_mul hq₀_rpos.le] at h1
      have hexp : (1 + δ') * (2 : ℕ) = 2 + 2 * δ' := by push_cast; ring
      rw [hexp] at h1; linarith
    have hcomb : (q₀ : ℝ) ^ 4 < (8 * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (2 + 2 * δ') := by
      calc (q₀ : ℝ) ^ 4 < 2 * (P.s : ℝ) * (P.v : ℝ) ^ 2 := hq4_lt
        _ < 2 * (P.s : ℝ) * (4 * C ^ 2 * (q₀ : ℝ) ^ (2 + 2 * δ')) :=
            mul_lt_mul_of_pos_left hv2_lt (mul_pos (by norm_num) (Nat.cast_pos.mpr P.hs_pos))
        _ = (8 * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (2 + 2 * δ') := by ring
    have hq4_split : (q₀ : ℝ) ^ 4 = (q₀ : ℝ) ^ (2 - 2 * δ') * (q₀ : ℝ) ^ (2 + 2 * δ') := by
      rw [← Real.rpow_natCast (q₀ : ℝ) 4, ← Real.rpow_add hq₀_rpos]; congr 1; ring
    rw [hq4_split] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- Step 2: `q₀^2 ∣ P.u` ⇒ `q₀^4 ≤ P.u^2` ⇒ `q₀ ^ (14 - 2*δ') < 16 * C^2 * n`.
  have hu_fact : P.u.factorization q₀ = 2 := by
    have hvs0 : P.s.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq₀_ns
    have hvv0 : P.v.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq₀_nv
    have hvm : P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ = 2 := by
      have h := he0_2; dsimp only [OddPerfectParams.m] at h
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at h; exact h
    omega
  have hq0_sq_dvd_u : q₀ ^ 2 ∣ P.u :=
    (hq₀_p.pow_dvd_iff_le_factorization P.hu_pos.ne').mpr (by omega)
  have hq0_4_le_u2 : q₀ ^ 4 ≤ P.u ^ 2 := by
    have h1 := Nat.le_of_dvd P.hu_pos hq0_sq_dvd_u
    calc q₀ ^ 4 = (q₀ ^ 2) ^ 2 := by ring
      _ ≤ P.u ^ 2 := Nat.pow_le_pow_left h1 2
  have h2n_ge : q₀ ^ 12 * P.s < 2 * n := by
    have hn_eq2 : 2 * n = P.p * (P.s * P.u ^ 2) * (2 * P.s * P.v ^ 2) := by
      conv_lhs => rw [P.hn_eq, hα1, pow_one]
      ring
    have hp_gt : q₀ ^ 4 < P.p := by rw [hp_eq]; omega
    have h2sv2_gt : q₀ ^ 4 < 2 * P.s * P.v ^ 2 := by rw [hp1_eq]; omega
    rw [hn_eq2]
    calc q₀ ^ 12 * P.s = q₀ ^ 4 * (P.s * q₀ ^ 4) * q₀ ^ 4 := by ring
      _ ≤ q₀ ^ 4 * (P.s * P.u ^ 2) * q₀ ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq0_4_le_u2))
      _ < P.p * (P.s * P.u ^ 2) * (2 * P.s * P.v ^ 2) :=
          Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_right hp_gt (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)))
            h2sv2_gt
  have hq_denom_lt : (q₀ : ℝ) ^ denom < 16 * C ^ 2 * (n : ℝ) := by
    have h2n_r : (q₀ : ℝ) ^ 12 * (P.s : ℝ) < 2 * (n : ℝ) := by exact_mod_cast h2n_ge
    have hsplit : (q₀ : ℝ) ^ denom = (q₀ : ℝ) ^ (2 - 2 * δ') * (q₀ : ℝ) ^ 12 := by
      rw [← Real.rpow_natCast (q₀ : ℝ) 12, ← Real.rpow_add hq₀_rpos]; congr 1; dsimp only [denom]; ring
    rw [hsplit]
    calc (q₀ : ℝ) ^ (2 - 2 * δ') * (q₀ : ℝ) ^ 12
        < (8 * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ 12 :=
          mul_lt_mul_of_pos_right hs_lb (by positivity)
      _ = 8 * C ^ 2 * ((q₀ : ℝ) ^ 12 * (P.s : ℝ)) := by ring
      _ < 8 * C ^ 2 * (2 * (n : ℝ)) := mul_lt_mul_of_pos_left h2n_r (by positivity)
      _ = 16 * C ^ 2 * (n : ℝ) := by ring
  -- Step 3: `q₀ * rad(m) ∣ m` ⇒ `(rad n)^2 < 2 * q₀^2 * n` ⇒ `rad n ≤ A * n^(4/7 + δ)`.
  have hq0_radm_dvd : q₀ * radical P.m ∣ P.m := by
    unfold radical
    rw [← Finset.mul_prod_erase P.m.primeFactors (fun p ↦ p) hq₀_m]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (m_pos_zpc P).ne']
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.mul_prod_erase P.m.primeFactors (fun q ↦ q ^ P.m.factorization q) hq₀_m, ← mul_assoc]
    refine mul_dvd_mul (by rw [← sq, he0_2]) (Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_)
    have hq_in := Finset.mem_of_mem_erase hq
    have hne : P.m.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hq_in
    exact dvd_pow_self q hne
  have hrad2_lt : (radical n : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := by
    have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hle_m : q₀ * radical P.m ≤ P.m := Nat.le_of_dvd (m_pos_zpc P) hq0_radm_dvd
    have hp_lt_2q4 : P.p < 2 * q₀ ^ 4 := by
      rw [hp_eq]; nlinarith [sq_nonneg q₀, sq_nonneg (q₀ - 3)]
    have hnat : q₀ ^ 2 * (radical n) ^ 2 < q₀ ^ 2 * (2 * q₀ ^ 2 * n) := by
      have hn_eq1 : n = P.p * P.m ^ 2 := by simpa only [hα1, pow_one] using P.hn_eq
      calc q₀ ^ 2 * (radical n) ^ 2 = P.p ^ 2 * (q₀ * radical P.m) ^ 2 := by rw [hrad_n]; ring
        _ ≤ P.p ^ 2 * P.m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle_m 2)
        _ = P.p * (P.p * P.m ^ 2) := by ring
        _ = P.p * n := congrArg (P.p * ·) hn_eq1.symm
        _ < (2 * q₀ ^ 4) * n := Nat.mul_lt_mul_of_pos_right hp_lt_2q4 hperf.2
        _ = q₀ ^ 2 * (2 * q₀ ^ 2 * n) := by ring
    exact_mod_cast Nat.lt_of_mul_lt_mul_left hnat
  have hq0_sq_lt : (q₀ : ℝ) ^ 2 < (16 * C ^ 2) ^ (2 / denom) * (n : ℝ) ^ (2 / denom) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hq_denom_lt (by positivity : 0 < 2 / denom)
    rw [← Real.rpow_mul hq₀_rpos.le, mul_div_cancel₀ 2 hdenom_pos.ne',
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg n)] at h1
    exact h1
  have hrad2_bound : (radical n : ℝ) ^ 2 < A ^ 2 * (n : ℝ) ^ (1 + 2 / denom) := by
    have hA2 : A ^ 2 = 2 * (16 * C ^ 2) ^ (2 / denom) := by
      dsimp only [A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hA2, Real.rpow_add (Nat.cast_pos.mpr hperf.2), Real.rpow_one]
    calc (radical n : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := hrad2_lt
      _ < 2 * ((16 * C ^ 2) ^ (2 / denom) * (n : ℝ) ^ (2 / denom)) * (n : ℝ) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq0_sq_lt (by norm_num))
            (Nat.cast_pos.mpr hperf.2)
      _ = 2 * (16 * C ^ 2) ^ (2 / denom) * ((n : ℝ) * (n : ℝ) ^ (2 / denom)) := by ring
  have hrad_le_step : (radical n : ℝ) ≤ A * (n : ℝ) ^ ((1 + 2 / denom) / 2) := by
    have hsqrt := Real.rpow_le_rpow (by positivity) hrad2_bound.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (radical n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast A 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at hsqrt
    have h2half : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h2half, Real.rpow_one, Real.rpow_one, mul_one_div] at hsqrt
    exact hsqrt
  have hexp_le : (1 + 2 / denom) / 2 ≤ 4 / 7 + δ := by
    have hdiff : (1 + 2 / denom) / 2 - 4 / 7 = 2 * δ' / (14 * denom) := by
      dsimp only [denom]
      have hne : (14 - 2 * δ' : ℝ) ≠ 0 := by linarith
      field_simp [hne]; ring
    have hsmall : 2 * δ' / (14 * denom) ≤ δ := by
      rw [div_le_iff₀ (by positivity : 0 < 14 * denom)]
      nlinarith
    linarith
  exact le_trans hrad_le_step (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hperf.2) hexp_le) (by positivity))

/-! ### Block 4 (`F4A-1`, ORACLE-2-FIXED) — Lock C `ω(d) = 3, e₀ = 3, q₀ = q_max` at 0 `Poly` -/

private theorem geom_sum_mul_split_zpc (x a b : ℕ) :
    ∑ s ∈ Finset.range (a * b), x ^ s =
      (∑ j ∈ Finset.range b, (x ^ a) ^ j) * ∑ r ∈ Finset.range a, x ^ r := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, add_mul, ih]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add, ← pow_mul]

private theorem pow_lt_sigma_zpc {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hs : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_lt_two_mul_pow_zpc {q k : ℕ} (hq : q.Prime) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq k
  have hq2 : 2 ≤ q := hq.two_le
  have h1 : (q - 1) * σ 1 (q ^ k) < q * q ^ k := by rw [← pow_succ']; omega
  have h2 : q ≤ 2 * (q - 1) := by omega
  have h3 : (q - 1) * σ 1 (q ^ k) < (q - 1) * (2 * q ^ k) :=
    calc (q - 1) * σ 1 (q ^ k) < q * q ^ k := h1
      _ ≤ (2 * (q - 1)) * q ^ k := Nat.mul_le_mul_right _ h2
      _ = (q - 1) * (2 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

private theorem geom_sum_mod_self_zpc {x k : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range k, x ^ i) % x = 1 := by
  cases k with
  | zero => omega
  | succ m =>
    have h1 : ∑ i ∈ Finset.range (m + 1), x ^ i = 1 + x * ∑ i ∈ Finset.range m, x ^ i := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ pow_succ' x i
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **0-`Poly` Closure of ALL `a₂ ≥ 1` (`e₂ ∈ {1, 2}`)** in `LockCEoThreeQmaxTight`
(incorporating Oracle 2's 15-line `a₂ ≥ 2` closure via `a2_eq_two_two_mul_e1_add_b1_ge_pure_nat` +
`EffectiveABC(1/48)` and `EffectiveABC(1/8)`, plus semiprime LTE + `Φ₇(3)=1093, Φ₇(5)=19531` prime). -/
theorem e0_three_qmax_a2_pos_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        1 ≤ (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ →
        n < B := by
  obtain ⟨B_master, hB_master⟩ := lock_c_omega_three_e0_three_qmax_master_reduction_abc K hABC
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  set Q_bd_r : ℝ :=
    max (max (2 * K (1 / 8) ^ 8) ((2 : ℝ) ^ 57 * K (1 / 48) ^ 336)) (19532 : ℝ)
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt Q_bd_r
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (2 * Q_bd ^ 6)
  refine ⟨max B_master (max B_rad (nielBound_zpc 18)) + 1,
    fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he3 ha2_pos ↦ ?_⟩
  rcases hB_master n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he3 with
    hn_lt | ⟨hq2_g, _, he2_le, ha0, hb0, hb1, hgcd⟩
  · exact lt_of_lt_of_le hn_lt (le_trans (le_max_left _ _) (Nat.le_succ _))
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_zpc (index_odd_zpc hodd P) (Nat.dvd_of_mem_primeFactors hq₁_d)
  have hq₂_odd : Odd q₂ := odd_of_dvd_odd_zpc (index_odd_zpc hodd P) (Nat.dvd_of_mem_primeFactors hq₂_d)
  have hq₁_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_index_zpc hodd P hq₁_d
  have hq₂_ge3 : 3 ≤ q₂ := prime_ge3_of_mem_index_zpc hodd P hq₂_d
  have he₁_pos : 1 ≤ P.m.factorization q₁ := (prime_mem_m_of_mem_index_zpc P hq₁_d).2
  have he₂_pos : 1 ≤ P.m.factorization q₂ := (prime_mem_m_of_mem_index_zpc P hq₂_d).2
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set a₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
  set b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
  set g := eulerGeneratorCofactor P q₀
  have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
    hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd
  dsimp only at hmir
  have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ := by
    have h := hmir.2.1; rw [ha0, pow_one] at h; exact h
  have hσ2_eq : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀ := by
    have h := hmir.2.2.1; rw [hb0, pow_one] at h; exact h
  have hg_pos : 0 < g :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd).1
  have hg2_pos : 1 ≤ g.factorization q₂ := (hq₂_p.dvd_iff_one_le_factorization hg_pos.ne').mp hq2_g
  have hg2_a2_le : g.factorization q₂ + a₂ ≤ 2 * e₂ := hmir.2.2.2.2.1
  have hq0_lt_2q2_4 : q₀ < 2 * q₂ ^ 4 := by
    have h1 : q₀ ≤ σ 1 (q₂ ^ (2 * e₂)) := by
      rw [hσ2_eq]; exact Nat.le_mul_of_pos_left q₀ (pow_pos hq₁_p.pos b₁)
    have h2 : σ 1 (q₂ ^ (2 * e₂)) < 2 * q₂ ^ (2 * e₂) := sigma_lt_two_mul_pow_zpc hq₂_p
    have h3 : q₂ ^ (2 * e₂) ≤ q₂ ^ 4 := Nat.pow_le_pow_right hq₂_p.pos (by omega)
    omega
  have hclose_of_q2_lt : (q₂ : ℝ) < Q_bd_r → n < max B_master (max B_rad (nielBound_zpc 18)) + 1 := by
    intro hlt
    have hq2_lt : q₂ < Q_bd := Nat.cast_lt.mp (lt_trans hlt hQ_bd)
    have hrad_le : radical P.index ≤ 2 * Q_bd ^ 6 := by
      rw [rad_eq_prod_zpc P hq₁₂ hq₂₀ hpf_d]
      calc q₁ * q₂ * q₀ ≤ q₂ * q₂ * (2 * q₂ ^ 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right q₂ hq₁₂.le) hq0_lt_2q2_4.le
        _ = 2 * q₂ ^ 6 := by ring
        _ ≤ 2 * Q_bd ^ 6 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq2_lt.le 6)
    have hn := hB_rad n hodd hperf P hrad_le
    exact lt_of_lt_of_le hn (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (Nat.le_succ _)))
  -- Helper: `EffectiveABC(1/N)` on `1 + (q₁ - 1) * q₂^a₂ * q₀ = q₁^(2e₁ + 1)`.
  have habc_q1 : ∀ N : ℕ, 0 < N →
      ((q₁ - 1 : ℕ) : ℝ) ^ N * (q₂ : ℝ) ^ (a₂ * N) * (q₀ : ℝ) ^ N <
        K (1 / (N : ℝ)) ^ N *
          (((q₁ - 1 : ℕ) : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ (N + 1) *
            (q₂ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1)) := by
    intro N hN
    have hσ1_pos : 0 < σ 1 (q₁ ^ (2 * e₁)) := by
      rw [hσ1_eq]; exact Nat.mul_pos (pow_pos hq₂_p.pos a₂) hq₀_p.pos
    have hrad : radical (1 * ((q₁ - 1) * σ 1 (q₁ ^ (2 * e₁))) * q₁ ^ (2 * e₁ + 1)) ≤
        (q₁ - 1) * q₁ * q₂ * q₀ := by
      refine radical_le_of_prime_dvd_zpc
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq₁_p.pos) hq₂_p.pos) hq₀_p.pos)
        fun r hr hpd ↦ ?_
      rw [one_mul, hσ1_eq] at hpd
      rcases hr.dvd_mul.mp hpd with h1 | hpow
      · rcases hr.dvd_mul.mp h1 with hqm1 | hq20
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 _) _) _
        · rcases hr.dvd_mul.mp hq20 with hq2p | hq0p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq2p) _) _
          · exact dvd_mul_of_dvd_right hq0p _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpow) _) _) _
    have habc := abc_nat_pow_zpc K hABC N Nat.one_pos
      (Nat.mul_pos (by omega) hσ1_pos)
      (one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁))
      (Nat.coprime_one_left _) hrad hN
    have hlt_c : (q₁ - 1) * q₂ ^ a₂ * q₀ < q₁ ^ (2 * e₁ + 1) := by
      have h1 := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
      rw [hσ1_eq] at h1; rw [mul_assoc]; omega
    have hL : ((q₁ - 1 : ℕ) : ℝ) ^ N * (q₂ : ℝ) ^ (a₂ * N) * (q₀ : ℝ) ^ N <
        ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ N := by
      have h1 : (((q₁ - 1) * q₂ ^ a₂ * q₀ : ℕ) : ℝ) ^ N < ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ N :=
        pow_lt_pow_left₀ (by exact_mod_cast hlt_c) (by positivity) hN.ne'
      simpa only [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul] using h1
    have hR : (((q₁ - 1) * q₁ * q₂ * q₀ : ℕ) : ℝ) ^ (N + 1) =
        ((q₁ - 1 : ℕ) : ℝ) ^ (N + 1) * (q₁ : ℝ) ^ (N + 1) *
          (q₂ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) := by
      simp only [Nat.cast_mul, mul_pow]
    rw [hR] at habc
    exact lt_trans hL habc
  rcases (by omega : a₂ = 1 ∨ 2 ≤ a₂) with ha2_1 | ha2_ge2
  · -- Case `a₂ = 1`.
    by_cases hprime_e1 : (2 * e₁ + 1).Prime
    · by_cases h7 : 2 * e₁ + 1 = 7
      · -- `e₁ = 3, e₂ ≤ 2, e₀ = 3` ⇒ `Ω(d) ≤ 16`, closed unconditionally by `T17-B`!
        obtain ⟨_, hΩ_le, hn_lt⟩ :=
          alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
        have hsum_le : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 8 := by
          rw [hpf_d,
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
            Finset.sum_singleton]
          omega
        have hn18 : n < nielBound_zpc 18 := lt_nielBound_of_le_zpc hn_lt (by omega)
        exact lt_of_lt_of_le hn18
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (Nat.le_succ _)))
      · -- `(2 * e₁ + 1).Prime ∧ 2 * e₁ + 1 ≠ 7` kills `a₂` unconditionally!
        have ha2_0 := e0_three_q2_dvd_g_prime_exp_kills_a2 hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
          hq₀_m hp_dvd he3 hq2_g hprime_e1 h7
        change a₂ = 0 at ha2_0
        omega
    · -- `2 * e₁ + 1` is composite: semiprime split forces `q₂ ≡ 1 [MOD q₁]`, LTE forces `(q₁, b₁) ∈ {(3,1),(5,1)}`,
      -- `gcd(2e₁+1, 7) > 1` forces `7 ∣ 2e₁+1`, hence `Φ₇(q₁) ∈ {1093, 19531}` prime divides `q₂ * q₀`!
      set u : ℕ := (2 * e₁ + 1).minFac
      have hu_p : u.Prime := Nat.minFac_prime (by omega)
      have hu_dvd : u ∣ 2 * e₁ + 1 := Nat.minFac_dvd (2 * e₁ + 1)
      have hu_ne_self : u ≠ 2 * e₁ + 1 := fun h ↦ hprime_e1 (h ▸ hu_p)
      rcases hu_dvd with ⟨v, hv⟩
      have hu_ge3 : 3 ≤ u := by
        have hne2 : u ≠ 2 := fun h2 ↦ by rw [h2] at hv; omega
        have := hu_p.two_le; omega
      have hv_ge3 : 3 ≤ v := by
        have hv_ne0 : v ≠ 0 := by rintro rfl; omega
        have hv_ne1 : v ≠ 1 := by rintro rfl; simp only [mul_one] at hv; exact hu_ne_self hv.symm
        have hv_ne2 : v ≠ 2 := by rintro rfl; omega
        omega
      set A : ℕ := ∑ r ∈ Finset.range u, q₁ ^ r
      set B : ℕ := ∑ j ∈ Finset.range v, (q₁ ^ u) ^ j
      have hAB_eq : B * A = q₂ * q₀ := by
        have h1 := geom_sum_mul_split_zpc q₁ u v
        rw [← hv, ← sigma_one_prime_pow hq₁_p, hσ1_eq, ha2_1, pow_one] at h1
        exact h1.symm
      have hA_gt1 : 1 < A := by
        dsimp only [A]
        calc 1 < 1 + q₁ := by omega
          _ = ∑ r ∈ Finset.range 2, q₁ ^ r := by simp [Finset.sum_range_succ]
          _ ≤ ∑ r ∈ Finset.range u, q₁ ^ r := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hB_gt1 : 1 < B := by
        dsimp only [B]
        calc 1 < 1 + q₁ ^ u := by have := pow_pos hq₁_p.pos u; omega
          _ = ∑ j ∈ Finset.range 2, (q₁ ^ u) ^ j := by simp [Finset.sum_range_succ]
          _ ≤ ∑ j ∈ Finset.range v, (q₁ ^ u) ^ j :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hA_mod : A % q₁ = 1 := geom_sum_mod_self_zpc hq₁_p.two_le (by omega)
      have hB_mod : B % q₁ = 1 := by
        have h1 : B = 1 + q₁ * (q₁ ^ (u - 1) * ∑ j ∈ Finset.range (v - 1), (q₁ ^ u) ^ j) := by
          dsimp only [B]
          rw [show v = (v - 1) + 1 by omega, Finset.sum_range_succ', pow_zero, add_comm,
            Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ', ← mul_assoc]
          congr 1
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ u)]
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq₁_p.one_lt]
      have hq2_eq_AB : q₂ = A ∨ q₂ = B := by
        have hq2_dvd : q₂ ∣ B * A := ⟨q₀, hAB_eq⟩
        rcases hq₂_p.dvd_mul.mp hq2_dvd with hq2_B | hq2_A
        · rcases hq2_B with ⟨t, ht⟩
          have htA : t * A = q₀ := Nat.eq_of_mul_eq_mul_left hq₂_p.pos (by
            calc q₂ * (t * A) = (q₂ * t) * A := by ring
              _ = B * A := by rw [← ht]
              _ = q₂ * q₀ := hAB_eq)
          rcases hq₀_p.eq_one_or_self_of_dvd A ⟨t, by rw [mul_comm, htA]⟩ with h1 | hA0
          · omega
          · have ht1 : t = 1 := Nat.eq_of_mul_eq_mul_right hq₀_p.pos (by
              rw [hA0] at htA; rw [one_mul]; exact htA)
            rw [ht1, mul_one] at ht; exact Or.inr ht.symm
        · rcases hq2_A with ⟨t, ht⟩
          have hBt : B * t = q₀ := Nat.eq_of_mul_eq_mul_left hq₂_p.pos (by
            calc q₂ * (B * t) = B * (q₂ * t) := by ring
              _ = B * A := by rw [← ht]
              _ = q₂ * q₀ := hAB_eq)
          rcases hq₀_p.eq_one_or_self_of_dvd B ⟨t, hBt.symm⟩ with h1 | hB0
          · omega
          · have ht1 : t = 1 := Nat.eq_of_mul_eq_mul_left hq₀_p.pos (by
              rw [hB0] at hBt; rw [mul_one]; exact hBt)
            rw [ht1, mul_one] at ht; exact Or.inl ht.symm
      have hq2_mod_q1 : q₂ ≡ 1 [MOD q₁] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hq₁_p.one_lt]
        rcases hq2_eq_AB with rfl | rfl
        · exact hA_mod
        · exact hB_mod
      -- Pure-`ℕ` LTE on `σ 1 (q₂ ^ (2 * e₂))`: `q₁ ^ b₁ ∣ 2 * e₂ + 1 ∈ {3, 5}`!
      have hlte := odd_prime_geom_sum_factorization_eq_of_mod_eq_one hq₁_p hq₁_ge3 hq2_mod_q1
        (by omega : 1 ≤ 2 * e₂ + 1)
      rw [← sigma_one_prime_pow hq₂_p] at hlte
      have hq1_pow_dvd : q₁ ^ b₁ ∣ 2 * e₂ + 1 := hlte.2
      have hq1_b1_cases : (q₁ = 3 ∨ q₁ = 5) ∧ b₁ = 1 := by
        rcases he2_le with he2_1 | he2_2
        · rw [he2_1] at hq1_pow_dvd
          have hq1_dvd3 : q₁ ∣ 3 := dvd_trans (dvd_pow_self q₁ (by omega)) hq1_pow_dvd
          have hq1_3 : q₁ = 3 := (Nat.prime_three.eq_one_or_self_of_dvd q₁ hq1_dvd3).resolve_left hq₁_p.ne_one
          rw [hq1_3] at hq1_pow_dvd
          have hb1_le1 : b₁ ≤ 1 := by
            by_contra h2; have : 9 ≤ 3 ^ b₁ := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
            have := Nat.le_of_dvd (by decide) hq1_pow_dvd; omega
          exact ⟨Or.inl hq1_3, by omega⟩
        · rw [he2_2] at hq1_pow_dvd
          have hq1_dvd5 : q₁ ∣ 5 := dvd_trans (dvd_pow_self q₁ (by omega)) hq1_pow_dvd
          have hq1_5 : q₁ = 5 := ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd q₁ hq1_dvd5).resolve_left hq₁_p.ne_one
          rw [hq1_5] at hq1_pow_dvd
          have hb1_le1 : b₁ ≤ 1 := by
            by_contra h2; have : 25 ≤ 5 ^ b₁ := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
            have := Nat.le_of_dvd (by decide) hq1_pow_dvd; omega
          exact ⟨Or.inr hq1_5, by omega⟩
      have hgcd7 : 1 < Nat.gcd (2 * e₁ + 1) 7 := by
        have h := hgcd ha2_pos
        change 1 < Nat.gcd (2 * e₁ + 1) (7 * b₁) at h
        rw [hq1_b1_cases.2, mul_one] at h; exact h
      have h7_dvd : 7 ∣ 2 * e₁ + 1 := by
        have h7eq : Nat.gcd (2 * e₁ + 1) 7 = 7 :=
          ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right _ _)).resolve_left (by omega)
        exact h7eq ▸ Nat.gcd_dvd_left _ _
      rcases h7_dvd with ⟨w, hw⟩
      have hphi7_dvd : (∑ r ∈ Finset.range 7, q₁ ^ r) ∣ q₂ * q₀ := by
        have h1 := geom_sum_mul_split_zpc q₁ 7 w
        rw [← hw, ← sigma_one_prime_pow hq₁_p, hσ1_eq, ha2_1, pow_one] at h1
        exact ⟨∑ j ∈ Finset.range w, (q₁ ^ 7) ^ j, by rw [h1, mul_comm]⟩
      have hq2_le : q₂ ≤ 19531 := by
        rcases hq1_b1_cases.1 with hq1_3 | hq1_5
        · rw [hq1_3, show ∑ r ∈ Finset.range 7, 3 ^ r = 1093 by decide] at hphi7_dvd
          have hp1093 : Nat.Prime 1093 := by norm_num
          rcases hp1093.dvd_mul.mp hphi7_dvd with h2 | h0
          · have := Nat.le_of_dvd hq₂_p.pos h2
            have heq := (Nat.prime_dvd_prime_iff_eq hp1093 hq₂_p).mp h2; omega
          · have heq := (Nat.prime_dvd_prime_iff_eq hp1093 hq₀_p).mp h0; omega
        · rw [hq1_5, show ∑ r ∈ Finset.range 7, 5 ^ r = 19531 by decide] at hphi7_dvd
          have hp19531 : Nat.Prime 19531 := by norm_num
          rcases hp19531.dvd_mul.mp hphi7_dvd with h2 | h0
          · have heq := (Nat.prime_dvd_prime_iff_eq hp19531 hq₂_p).mp h2; omega
          · have heq := (Nat.prime_dvd_prime_iff_eq hp19531 hq₀_p).mp h0; omega
      exact hclose_of_q2_lt (lt_of_lt_of_le (by exact_mod_cast (by omega : q₂ < 19532)) (le_max_right _ _))
  · -- Case `2 ≤ a₂` (Oracle 2 15-line closure!).
    have he2_eq2 : e₂ = 2 := by omega
    have ha2_23 : a₂ = 2 ∨ a₂ = 3 := by omega
    have hqm1_rpos : (0 : ℝ) < ((q₁ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq₁_rpos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
    have hq₂_rpos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_p.pos
    have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
    have hqm1_le : ((q₁ - 1 : ℕ) : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.sub_le q₁ 1
    have hq0_lt_r : (q₀ : ℝ) < 2 * (q₂ : ℝ) ^ 4 := by exact_mod_cast hq0_lt_2q2_4
    rcases ha2_23 with ha2_2 | ha2_3
    · -- Subcase `a₂ = 2`: `q₁^7 < 2 * q₂^6` + `EffectiveABC(1/48)` ⇒ `q₂ < 2^57 * K(1/48)^336`!
      have hpure := a2_eq_two_two_mul_e1_add_b1_ge_pure_nat hq₁_p hq₂_p hq₁_odd hq₂_odd hq₁₂
        he₁_pos he₂_pos (by simpa only [ha2_2] using hσ1_eq) hσ2_eq
      rw [he2_eq2] at hpure
      have hq1_7 : (q₁ : ℝ) ^ 7 < 2 * (q₂ : ℝ) ^ 6 := by exact_mod_cast hpure.2
      have h48 := habc_q1 48 (by decide)
      rw [ha2_2, show ((48 : ℕ) : ℝ) = 48 by norm_num] at h48
      have hq2_47 : (q₂ : ℝ) ^ 47 < K (1 / 48) ^ 48 * (q₁ : ℝ) ^ 50 * (q₀ : ℝ) := by
        have hcomb : (q₂ : ℝ) ^ 47 * (((q₁ - 1 : ℕ) : ℝ) ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 48) <
            (K (1 / 48) ^ 48 * (q₁ : ℝ) ^ 50 * (q₀ : ℝ)) *
              (((q₁ - 1 : ℕ) : ℝ) ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 48) := by
          calc (q₂ : ℝ) ^ 47 * (((q₁ - 1 : ℕ) : ℝ) ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 48)
              = ((q₁ - 1 : ℕ) : ℝ) ^ 48 * (q₂ : ℝ) ^ (2 * 48) * (q₀ : ℝ) ^ 48 := by ring
            _ < K (1 / 48) ^ 48 * (((q₁ - 1 : ℕ) : ℝ) ^ 49 * (q₁ : ℝ) ^ 49 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49) := h48
            _ ≤ K (1 / 48) ^ 48 * (((q₁ - 1 : ℕ) : ℝ) ^ 48 * (q₁ : ℝ) * (q₁ : ℝ) ^ 49 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 49) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hsplit : ((q₁ - 1 : ℕ) : ℝ) ^ 49 = ((q₁ - 1 : ℕ) : ℝ) ^ 48 * ((q₁ - 1 : ℕ) : ℝ) := by
                  rw [pow_succ]
                rw [hsplit]
                gcongr
            _ = (K (1 / 48) ^ 48 * (q₁ : ℝ) ^ 50 * (q₀ : ℝ)) *
                  (((q₁ - 1 : ℕ) : ℝ) ^ 48 * (q₂ : ℝ) ^ 49 * (q₀ : ℝ) ^ 48) := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq2_43 : (q₂ : ℝ) ^ 43 < 2 * K (1 / 48) ^ 48 * (q₁ : ℝ) ^ 50 := by
        have hcomb : (q₂ : ℝ) ^ 43 * (q₂ : ℝ) ^ 4 < (2 * K (1 / 48) ^ 48 * (q₁ : ℝ) ^ 50) * (q₂ : ℝ) ^ 4 := by
          calc (q₂ : ℝ) ^ 43 * (q₂ : ℝ) ^ 4 = (q₂ : ℝ) ^ 47 := by ring
            _ < K (1 / 48) ^ 48 * (q₁ : ℝ) ^ 50 * (q₀ : ℝ) := hq2_47
            _ < K (1 / 48) ^ 48 * (q₁ : ℝ) ^ 50 * (2 * (q₂ : ℝ) ^ 4) :=
                mul_lt_mul_of_pos_left hq0_lt_r (by positivity)
            _ = (2 * K (1 / 48) ^ 48 * (q₁ : ℝ) ^ 50) * (q₂ : ℝ) ^ 4 := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq2_lt : (q₂ : ℝ) < (2 : ℝ) ^ 57 * K (1 / 48) ^ 336 := by
        have h7 := pow_lt_pow_left₀ hq2_43 (by positivity) (by decide : 7 ≠ 0)
        have hcomb : (q₂ : ℝ) * (q₂ : ℝ) ^ 300 < ((2 : ℝ) ^ 57 * K (1 / 48) ^ 336) * (q₂ : ℝ) ^ 300 := by
          calc (q₂ : ℝ) * (q₂ : ℝ) ^ 300 = ((q₂ : ℝ) ^ 43) ^ 7 := by ring
            _ < (2 * K (1 / 48) ^ 48 * (q₁ : ℝ) ^ 50) ^ 7 := h7
            _ = (2 : ℝ) ^ 7 * K (1 / 48) ^ 336 * ((q₁ : ℝ) ^ 7) ^ 50 := by ring
            _ < (2 : ℝ) ^ 7 * K (1 / 48) ^ 336 * (2 * (q₂ : ℝ) ^ 6) ^ 50 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_7 (by positivity) (by decide)) (by positivity)
            _ = ((2 : ℝ) ^ 57 * K (1 / 48) ^ 336) * (q₂ : ℝ) ^ 300 := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      exact hclose_of_q2_lt (lt_of_lt_of_le hq2_lt (le_trans (le_max_right _ _) (le_max_left _ _)))
    · -- Subcase `a₂ = 3`: `EffectiveABC(1/8)` ⇒ `q₂ < 2 * K(1/8)^8`!
      have h8 := habc_q1 8 (by decide)
      rw [ha2_3, show ((8 : ℕ) : ℝ) = 8 by norm_num] at h8
      have hq1_lt_q2 : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₁₂
      have hq2_lt : (q₂ : ℝ) < 2 * K (1 / 8) ^ 8 := by
        have hcomb : (q₂ : ℝ) * (((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₂ : ℝ) ^ 23 * (q₀ : ℝ) ^ 8) <
            (2 * K (1 / 8) ^ 8) * (((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₂ : ℝ) ^ 23 * (q₀ : ℝ) ^ 8) := by
          calc (q₂ : ℝ) * (((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₂ : ℝ) ^ 23 * (q₀ : ℝ) ^ 8)
              = ((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₂ : ℝ) ^ (3 * 8) * (q₀ : ℝ) ^ 8 := by ring
            _ < K (1 / 8) ^ 8 * (((q₁ - 1 : ℕ) : ℝ) ^ 9 * (q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9 * (q₀ : ℝ) ^ 9) := h8
            _ ≤ K (1 / 8) ^ 8 * (((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₁ : ℝ) ^ 10 * (q₂ : ℝ) ^ 9 * (q₀ : ℝ) ^ 9) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hsplit : ((q₁ - 1 : ℕ) : ℝ) ^ 9 = ((q₁ - 1 : ℕ) : ℝ) ^ 8 * ((q₁ - 1 : ℕ) : ℝ) := by
                  rw [pow_succ]
                rw [hsplit]
                calc ((q₁ - 1 : ℕ) : ℝ) ^ 8 * ((q₁ - 1 : ℕ) : ℝ) * (q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9 * (q₀ : ℝ) ^ 9
                    ≤ ((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₁ : ℝ) * (q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9 * (q₀ : ℝ) ^ 9 := by gcongr
                  _ = ((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₁ : ℝ) ^ 10 * (q₂ : ℝ) ^ 9 * (q₀ : ℝ) ^ 9 := by ring
            _ < K (1 / 8) ^ 8 * (((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₂ : ℝ) ^ 10 * (q₂ : ℝ) ^ 9 *
                  ((2 * (q₂ : ℝ) ^ 4) * (q₀ : ℝ) ^ 8)) := by
                refine mul_lt_mul_of_pos_left ?_ (by positivity)
                have hq0_split : (q₀ : ℝ) ^ 9 = (q₀ : ℝ) * (q₀ : ℝ) ^ 8 := by ring
                rw [hq0_split]
                have h1 : (q₁ : ℝ) ^ 10 < (q₂ : ℝ) ^ 10 :=
                  pow_lt_pow_left₀ hq1_lt_q2 (by positivity) (by decide)
                have h2 : (q₀ : ℝ) * (q₀ : ℝ) ^ 8 < (2 * (q₂ : ℝ) ^ 4) * (q₀ : ℝ) ^ 8 :=
                  mul_lt_mul_of_pos_right hq0_lt_r (by positivity)
                calc ((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₁ : ℝ) ^ 10 * (q₂ : ℝ) ^ 9 * ((q₀ : ℝ) * (q₀ : ℝ) ^ 8)
                    < ((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₂ : ℝ) ^ 10 * (q₂ : ℝ) ^ 9 * ((q₀ : ℝ) * (q₀ : ℝ) ^ 8) := by gcongr
                  _ < ((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₂ : ℝ) ^ 10 * (q₂ : ℝ) ^ 9 * ((2 * (q₂ : ℝ) ^ 4) * (q₀ : ℝ) ^ 8) := by gcongr
            _ = (2 * K (1 / 8) ^ 8) * (((q₁ - 1 : ℕ) : ℝ) ^ 8 * (q₂ : ℝ) ^ 23 * (q₀ : ℝ) ^ 8) := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      exact hclose_of_q2_lt (lt_of_lt_of_le hq2_lt (le_trans (le_max_left _ _) (le_max_left _ _)))

/-- Pure-`ℕ` elimination of `a₂ = 0 ∧ q₁ ∣ g`: forces `¬(q₁ ∣ g)`, `(2*e₁ + 1).Prime`, and `g = q₂^c₂`. -/
theorem e0_three_qmax_a2_zero_not_q1_dvd_g_pure_nat
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hq₂_g : q₂ ∣ eulerGeneratorCofactor P q₀)
    (hq₂_mod7 : q₂ % 7 = 1)
    (he₂_le : P.m.factorization q₂ = 1 ∨ P.m.factorization q₂ = 2)
    (ha₀ : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1)
    (ha₂ : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0)
    (hb₁ : 1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁) :
    ¬ (q₁ ∣ eulerGeneratorCofactor P q₀) ∧
    (2 * P.m.factorization q₁ + 1).Prime ∧
    ∃ c₂ : ℕ, 1 ≤ c₂ ∧ c₂ ≤ 2 * P.m.factorization q₂ ∧
      eulerGeneratorCofactor P q₀ = q₂ ^ c₂ := by
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have he₁_pos : 1 ≤ P.m.factorization q₁ := (prime_mem_m_of_mem_index_zpc P hq₁_d).2
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set g := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
    hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd
  dsimp only at hmir
  have hσ1_eq_q0 : σ 1 (q₁ ^ (2 * e₁)) = q₀ := by
    have h := hmir.2.1; rw [ha₂, ha₀, pow_zero, one_mul, pow_one] at h; exact h
  have hprime_e1 : (2 * e₁ + 1).Prime := by
    by_contra hnotp
    set u : ℕ := (2 * e₁ + 1).minFac
    have hu_p : u.Prime := Nat.minFac_prime (by omega)
    have hu_dvd : u ∣ 2 * e₁ + 1 := Nat.minFac_dvd (2 * e₁ + 1)
    have hu_ne : u ≠ 2 * e₁ + 1 := fun h ↦ hnotp (h ▸ hu_p)
    rcases hu_dvd with ⟨v, hv⟩
    have hu_ge2 : 2 ≤ u := hu_p.two_le
    have hv_ge2 : 2 ≤ v := by
      have hv0 : v ≠ 0 := by rintro rfl; omega
      have hv1 : v ≠ 1 := by rintro rfl; simp only [mul_one] at hv; exact hu_ne hv.symm
      omega
    have hsplit := geom_sum_mul_split_zpc q₁ u v
    rw [← hv, ← sigma_one_prime_pow hq₁_p, hσ1_eq_q0] at hsplit
    have hA_gt1 : 1 < ∑ r ∈ Finset.range u, q₁ ^ r := by
      calc 1 < 1 + q₁ := by have := hq₁_p.two_le; omega
        _ = ∑ r ∈ Finset.range 2, q₁ ^ r := by simp [Finset.sum_range_succ]
        _ ≤ ∑ r ∈ Finset.range u, q₁ ^ r := Finset.sum_le_sum_of_subset (Finset.range_mono hu_ge2)
    have hB_gt1 : 1 < ∑ j ∈ Finset.range v, (q₁ ^ u) ^ j := by
      calc 1 < 1 + q₁ ^ u := by have := pow_pos hq₁_p.pos u; omega
        _ = ∑ j ∈ Finset.range 2, (q₁ ^ u) ^ j := by simp [Finset.sum_range_succ]
        _ ≤ ∑ j ∈ Finset.range v, (q₁ ^ u) ^ j := Finset.sum_le_sum_of_subset (Finset.range_mono hv_ge2)
    rcases hq₀_p.eq_one_or_self_of_dvd (∑ j ∈ Finset.range v, (q₁ ^ u) ^ j)
      ⟨∑ r ∈ Finset.range u, q₁ ^ r, hsplit⟩ with hB1 | hBq0
    · omega
    · rw [hBq0] at hsplit
      have hA1 : ∑ r ∈ Finset.range u, q₁ ^ r = 1 :=
        Nat.eq_of_mul_eq_mul_left hq₀_p.pos (by rw [mul_one]; exact hsplit.symm)
      omega
  have hnot_q1_g : ¬ (q₁ ∣ g) := by
    intro hq1_g
    have hq1_σ0 : q₁ ∣ σ 1 (q₀ ^ 6) := by
      have h := dvd_trans hq1_g hstruct.2.2.2.2.2.2.1; rwa [he3] at h
    have hq0_mod_q1 : q₀ % q₁ = 1 := by
      rw [← hσ1_eq_q0, sigma_one_prime_pow hq₁_p]
      exact geom_sum_mod_self_zpc hq₁_p.two_le (by omega)
    have : Fact q₁.Prime := ⟨hq₁_p⟩
    have hq0_z1 : (q₀ : ZMod q₁) = 1 := by
      have h1 : q₀ % q₁ = 1 % q₁ := by rw [hq0_mod_q1, Nat.mod_eq_of_lt hq₁_p.one_lt]
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' q₀ 1 q₁).mpr h1
    have h7_zero : (7 : ZMod q₁) = 0 := by
      have hz : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₁) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq1_σ0
      rw [sigma_one_prime_pow hq₀_p, Nat.cast_sum] at hz
      simpa only [Nat.cast_pow, hq0_z1, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, show (6 + 1 : ℕ) = 7 by decide, Nat.cast_ofNat] using hz
    have hq1_dvd7 : q₁ ∣ 7 := (ZMod.natCast_eq_zero_iff 7 q₁).mp h7_zero
    have hq1_7 : q₁ = 7 := (Nat.prime_dvd_prime_iff_eq hq₁_p (by decide : Nat.Prime 7)).mp hq1_dvd7
    have hq2_mod7' : q₂ ≡ 1 [MOD 7] := by rw [Nat.ModEq, hq₂_mod7]
    have hlte := odd_prime_geom_sum_factorization_eq_of_mod_eq_one
      (by decide : Nat.Prime 7) (by decide : 3 ≤ 7) hq2_mod7' (by omega : 1 ≤ 2 * e₂ + 1)
    rw [← sigma_one_prime_pow hq₂_p] at hlte
    rw [hq1_7] at hb₁
    have h7_dvd_e2 : 7 ∣ 2 * e₂ + 1 := dvd_trans (dvd_pow_self 7 (by omega)) hlte.2
    rcases he₂_le with h1 | h2
    · rw [h1] at h7_dvd_e2; omega
    · rw [h2] at h7_dvd_e2; omega
  have hg1_zero : g.factorization q₁ = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_q1_g
  have hg_eq : g = q₂ ^ g.factorization q₂ := by
    have h := hmir.1; rw [hg1_zero, pow_zero, one_mul] at h; exact h
  have hg2_pos : 1 ≤ g.factorization q₂ := (hq₂_p.dvd_iff_one_le_factorization hg_pos.ne').mp hq₂_g
  have hg2_le : g.factorization q₂ ≤ 2 * e₂ := by
    have h := hmir.2.2.2.2.1
    change g.factorization q₂ + (σ 1 (q₁ ^ (2 * e₁))).factorization q₂ ≤ 2 * e₂ at h
    omega
  exact ⟨hnot_q1_g, hprime_e1, g.factorization q₂, hg2_pos, hg2_le, hg_eq⟩

private theorem cyclotomic_unit_circle_coprimality_zpc {b₁ d r : ℕ}
    (hb₁ : 1 ≤ b₁) (hd_dvd : d ∣ 7 * b₁) (h7_dvd : 7 ∣ d) (hndvd : ¬ (d ∣ b₁))
    (hr1 : 1 ≤ r) (hr_lt : r < d) (hne14 : ¬ (d = 14 ∧ r = 13)) :
    IsCoprime (Polynomial.cyclotomic d ℚ)
      (Polynomial.X ^ b₁ * (Polynomial.X ^ r - 1) - (Polynomial.X - 1)) := by
  have hd_pos : 0 < d := by
    rcases h7_dvd with ⟨k, rfl⟩
    have hk : k ≠ 0 := by rintro rfl; simp at hr_lt
    omega
  have hd_gt1 : 1 < d := by have := Nat.le_of_dvd hd_pos h7_dvd; omega
  have hirr : Irreducible (Polynomial.cyclotomic d ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hd_pos
  rw [hirr.coprime_iff_not_dvd]
  intro hdvd
  set ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hprim : IsPrimitiveRoot ξ d := Complex.isPrimitiveRoot_exp d hd_pos.ne'
  have hξ_ne0 : ξ ≠ 0 := Complex.exp_ne_zero _
  have hξ_ne1 : ξ ≠ 1 := hprim.ne_one hd_gt1
  have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd_pos.ne'⟩
  have hcyc_zero : Polynomial.aeval ξ (Polynomial.cyclotomic d ℚ) = 0 := by
    have h1 : Polynomial.IsRoot (Polynomial.cyclotomic d ℂ) ξ :=
      (Polynomial.isRoot_cyclotomic_iff (n := d) (R := ℂ)).mpr hprim
    have hmap : (Polynomial.cyclotomic d ℚ).map (algebraMap ℚ ℂ) = Polynomial.cyclotomic d ℂ :=
      Polynomial.map_cyclotomic d (algebraMap ℚ ℂ)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap]
    exact h1
  have hf_zero : ξ ^ b₁ * (ξ ^ r - 1) - (ξ - 1) = 0 := by
    rcases hdvd with ⟨Q, hQ⟩
    have h1 := congrArg (Polynomial.aeval ξ) hQ
    rw [map_mul, hcyc_zero, zero_mul] at h1
    simpa only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X] using h1
  have h1 : ξ ^ b₁ * (ξ ^ r - 1) = ξ - 1 := sub_eq_zero.mp hf_zero
  -- Complex conjugation: `starRingEnd ℂ ξ = ξ⁻¹`.
  have hconj : starRingEnd ℂ ξ = ξ⁻¹ := by
    dsimp only [ξ]
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  have h2 : (ξ⁻¹) ^ b₁ * ((ξ⁻¹) ^ r - 1) = ξ⁻¹ - 1 := by
    have hc := congrArg (starRingEnd ℂ) h1
    simpa only [map_mul, map_sub, map_pow, map_one, hconj] using hc
  have hprod : (ξ ^ r - 1) * ((ξ⁻¹) ^ r - 1) = (ξ - 1) * (ξ⁻¹ - 1) := by
    have hmul := congrArg₂ (· * ·) h1 h2
    have hcancel : ξ ^ b₁ * (ξ⁻¹) ^ b₁ = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hξ_ne0, one_pow]
    calc (ξ ^ r - 1) * ((ξ⁻¹) ^ r - 1)
        = (ξ ^ b₁ * (ξ⁻¹) ^ b₁) * ((ξ ^ r - 1) * ((ξ⁻¹) ^ r - 1)) := by rw [hcancel, one_mul]
      _ = (ξ ^ b₁ * (ξ ^ r - 1)) * ((ξ⁻¹) ^ b₁ * ((ξ⁻¹) ^ r - 1)) := by ring
      _ = (ξ - 1) * (ξ⁻¹ - 1) := hmul
  have hsum : ξ ^ r + (ξ⁻¹) ^ r = ξ + ξ⁻¹ := by
    have hr_cancel : ξ ^ r * (ξ⁻¹) ^ r = 1 := by rw [← mul_pow, mul_inv_cancel₀ hξ_ne0, one_pow]
    have h1_cancel : ξ * ξ⁻¹ = 1 := mul_inv_cancel₀ hξ_ne0
    linear_combination -hprod + hr_cancel - h1_cancel
  have hfac : (ξ ^ r - ξ) * (ξ * ξ ^ r - 1) = 0 := by
    have hmul := congrArg (fun z : ℂ ↦ (ξ * ξ ^ r) * z) hsum
    have hr_cancel : ξ ^ r * (ξ⁻¹) ^ r = 1 := by rw [← mul_pow, mul_inv_cancel₀ hξ_ne0, one_pow]
    have h1_cancel : ξ * ξ⁻¹ = 1 := mul_inv_cancel₀ hξ_ne0
    linear_combination hmul - ξ * hr_cancel + ξ ^ r * h1_cancel
  rcases mul_eq_zero.mp hfac with hcase1 | hcase2
  · have hξr_eq : ξ ^ r = ξ := sub_eq_zero.mp hcase1
    rw [hξr_eq] at h1
    have h0 : (ξ ^ b₁ - 1) * (ξ - 1) = 0 := by linear_combination h1
    have hξb1 : ξ ^ b₁ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hξ_ne1))
    exact hndvd (hprim.dvd_of_pow_eq_one b₁ hξb1)
  · have hξ_prod : ξ * ξ ^ r = 1 := sub_eq_zero.mp hcase2
    have hξb_neg : ξ ^ b₁ = -ξ := by
      have hm := congrArg (fun z : ℂ ↦ ξ * z) h1
      have h0 : (ξ ^ b₁ + ξ) * (1 - ξ) = 0 := by
        linear_combination hm - ξ ^ b₁ * hξ_prod
      have h1mξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ_ne1.symm
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_right h1mξ)
    have hξbm1 : ξ ^ (b₁ - 1) = -1 := by
      have hsplit : ξ ^ b₁ = ξ * ξ ^ (b₁ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb₁]
      rw [hsplit] at hξb_neg
      exact mul_left_cancel₀ hξ_ne0 (by linear_combination hξb_neg)
    have hξ_2bm1 : ξ ^ (2 * (b₁ - 1)) = 1 := by
      rw [mul_comm, pow_mul, hξbm1]; norm_num
    have hd_dvd_2bm1 : d ∣ 2 * (b₁ - 1) := hprim.dvd_of_pow_eq_one _ hξ_2bm1
    have hd_dvd_14 : d ∣ 14 := by
      have h14 : 2 * (7 * b₁) = 7 * (2 * (b₁ - 1)) + 14 := by omega
      have hL : d ∣ 2 * (7 * b₁) := dvd_mul_of_dvd_right hd_dvd 2
      have hR : d ∣ 7 * (2 * (b₁ - 1)) := dvd_mul_of_dvd_right hd_dvd_2bm1 7
      rw [h14] at hL
      exact (Nat.dvd_add_right hR).mp hL
    have hd_7_or_14 : d = 7 ∨ d = 14 := by
      rcases h7_dvd with ⟨k, rfl⟩
      have hk_dvd : k ∣ 2 := by
        rcases hd_dvd_14 with ⟨t, ht⟩
        exact ⟨t, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (by rw [← mul_assoc]; exact ht)⟩
      have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk_dvd
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at hr_lt
        · exact h
      omega
    rcases hd_7_or_14 with rfl | rfl
    · have hpow7 : ((-1 : ℂ)) ^ 7 = 1 := by
        rw [← hξbm1, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      norm_num at hpow7
    · have hpow14 : ξ ^ (r + 1) = 1 := by rw [pow_succ', hξ_prod]
      have h14_dvd : 14 ∣ r + 1 := hprim.dvd_of_pow_eq_one _ hpow14
      have hle : 14 ≤ r + 1 := Nat.le_of_dvd (by omega) h14_dvd
      exact hne14 ⟨rfl, by omega⟩

private theorem cyclotomic_unit_circle_bezout_nat_zpc {b₁ d r : ℕ}
    (hb₁ : 1 ≤ b₁) (hd_dvd : d ∣ 7 * b₁) (h7_dvd : 7 ∣ d) (hndvd : ¬ (d ∣ b₁))
    (hr1 : 1 ≤ r) (hr_lt : r < d) (hne14 : ¬ (d = 14 ∧ r = 13)) :
    ∃ N : ℕ, 0 < N ∧ ∀ (q₁ q₂ : ℕ), q₂.Prime →
      orderOf (q₁ : ZMod q₂) = d →
      (q₁ : ZMod q₂) ^ b₁ * ((q₁ : ZMod q₂) ^ r - 1) - ((q₁ : ZMod q₂) - 1) = 0 →
      q₂ ∣ N := by
  have hcop := cyclotomic_unit_circle_coprimality_zpc hb₁ hd_dvd h7_dvd hndvd hr1 hr_lt hne14
  rcases hcop with ⟨A, B, hAB⟩
  obtain ⟨DA, AZ, hDA_pos, hA_map⟩ := poly_clear_denoms_zpc A
  obtain ⟨DB, BZ, hDB_pos, hB_map⟩ := poly_clear_denoms_zpc B
  set N : ℕ := DA * DB
  have hN_pos : 0 < N := Nat.mul_pos hDA_pos hDB_pos
  set fZ : Polynomial ℤ := Polynomial.X ^ b₁ * (Polynomial.X ^ r - 1) - (Polynomial.X - 1)
  have hf_map : fZ.map (Int.castRingHom ℚ) =
      Polynomial.X ^ b₁ * (Polynomial.X ^ r - 1) - (Polynomial.X - 1) := by
    dsimp only [fZ]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
  have hbezZ : Polynomial.C (DB : ℤ) * AZ * Polynomial.cyclotomic d ℤ +
      Polynomial.C (DA : ℤ) * BZ * fZ = Polynomial.C (N : ℤ) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_natCast, hA_map, hB_map, hf_map, Polynomial.map_cyclotomic_int]
    rw [show (N : ℚ) = (DA : ℚ) * (DB : ℚ) by dsimp only [N]; push_cast; ring,
      map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
    calc Polynomial.C (DB : ℚ) * (Polynomial.C (DA : ℚ) * A) * Polynomial.cyclotomic d ℚ +
          Polynomial.C (DA : ℚ) * (Polynomial.C (DB : ℚ) * B) *
            (Polynomial.X ^ b₁ * (Polynomial.X ^ r - 1) - (Polynomial.X - 1))
        = Polynomial.C (DA : ℚ) * Polynomial.C (DB : ℚ) *
            (A * Polynomial.cyclotomic d ℚ +
              B * (Polynomial.X ^ b₁ * (Polynomial.X ^ r - 1) - (Polynomial.X - 1))) := by ring
      _ = Polynomial.C (DA : ℚ) * Polynomial.C (DB : ℚ) * 1 := by rw [hAB]
      _ = Polynomial.C (DA : ℚ) * Polynomial.C (DB : ℚ) := mul_one _
  refine ⟨N, hN_pos, fun q₁ q₂ hq₂_p hord hf0 ↦ ?_⟩
  have : Fact q₂.Prime := ⟨hq₂_p⟩
  have hd_pos : 0 < d := by
    rcases h7_dvd with ⟨k, rfl⟩
    have hk : k ≠ 0 := by rintro rfl; simp at hr_lt
    omega
  have hq1_ne0 : (q₁ : ZMod q₂) ≠ 0 := by
    intro h0
    have h1 := pow_orderOf_eq_one (q₁ : ZMod q₂)
    rw [hord, h0, zero_pow hd_pos.ne'] at h1
    exact zero_ne_one h1
  have hd_dvd_q2m1 : d ∣ q₂ - 1 :=
    hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq1_ne0)
  have hd_lt_q2 : d < q₂ := by
    have := Nat.le_of_dvd (by have := hq₂_p.two_le; omega) hd_dvd_q2m1; omega
  have : NeZero (d : ZMod q₂) := ⟨fun h0 ↦ by
    have hdvd := (ZMod.natCast_eq_zero_iff d q₂).mp h0
    have := Nat.le_of_dvd hd_pos hdvd; omega⟩
  have hprim_zmod : IsPrimitiveRoot (q₁ : ZMod q₂) d :=
    ⟨by rw [← hord]; exact pow_orderOf_eq_one _, fun l hl ↦ hord ▸ orderOf_dvd_of_pow_eq_one hl⟩
  have hcyc_zmod : (((Polynomial.cyclotomic d ℤ).eval (q₁ : ℤ) : ℤ) : ZMod q₂) = 0 := by
    have h1 : Polynomial.IsRoot (Polynomial.cyclotomic d (ZMod q₂)) (q₁ : ZMod q₂) :=
      (Polynomial.isRoot_cyclotomic_iff (n := d) (R := ZMod q₂)).mpr hprim_zmod
    have h2 := Polynomial.eval_map_apply (p := Polynomial.cyclotomic d ℤ)
      (f := Int.castRingHom (ZMod q₂)) (q₁ : ℤ)
    rw [Polynomial.map_cyclotomic_int] at h2
    simp only [Int.coe_castRingHom, Int.cast_natCast] at h2
    rw [← h2]; exact h1
  have hf_zmod : ((fZ.eval (q₁ : ℤ) : ℤ) : ZMod q₂) = 0 := by
    dsimp only [fZ]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one]
    exact hf0
  have hev_z := congrArg (fun p : Polynomial ℤ ↦ ((p.eval (q₁ : ℤ) : ℤ) : ZMod q₂)) hbezZ
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, hcyc_zmod, hf_zmod, mul_zero, add_zero] at hev_z
  exact (ZMod.natCast_eq_zero_iff N q₂).mp hev_z.symm

private def validTriple_zpc (t : ℕ × ℕ × ℕ) : Prop :=
  1 ≤ t.1 ∧ t.2.1 ∣ 7 * t.1 ∧ 7 ∣ t.2.1 ∧ ¬ (t.2.1 ∣ t.1) ∧
    1 ≤ t.2.2 ∧ t.2.2 < t.2.1 ∧ ¬ (t.2.1 = 14 ∧ t.2.2 = 13)

private noncomputable def bezNat_zpc (t : ℕ × ℕ × ℕ) : ℕ := by
  classical
  exact if h : validTriple_zpc t then
    (cyclotomic_unit_circle_bezout_nat_zpc h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2).choose
  else 1

private theorem e0_three_qmax_a2_zero_b1_bound_zpc (B₀' : ℕ) :
    ∃ N_bez : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        q₂ ∣ eulerGeneratorCofactor P q₀ →
        q₂ % 7 = 1 →
        P.m.factorization q₂ ≤ 2 →
        σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ →
        σ 1 (q₂ ^ (2 * P.m.factorization q₂)) =
          q₁ ^ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ * q₀ →
        1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ →
        (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ ≤ B₀' →
        n < nielBound_zpc 42 ∨ radical P.index ≤ 2 * N_bez ^ 6 := by
  classical
  let box : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 B₀') ×ˢ ((Finset.Icc 1 (7 * B₀')) ×ˢ (Finset.Icc 1 (7 * B₀')))
  refine ⟨box.sup bezNat_zpc + 1, fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀_m
      hp_dvd he3 hq2_g hq2_mod7 he2_le hσ1_eq hσ2_eq hb1 hb1_le ↦ ?_⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_index_zpc hodd P hq₁_d
  have he₁_pos : 1 ≤ P.m.factorization q₁ := (prime_mem_m_of_mem_index_zpc P hq₁_d).2
  have he₂_pos : 1 ≤ P.m.factorization q₂ := (prime_mem_m_of_mem_index_zpc P hq₂_d).2
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
  have hq0_lt_2q2_4 : q₀ < 2 * q₂ ^ 4 := by
    have h1 : q₀ ≤ σ 1 (q₂ ^ (2 * e₂)) := by
      rw [hσ2_eq]; exact Nat.le_mul_of_pos_left q₀ (pow_pos hq₁_p.pos b₁)
    have h2 : σ 1 (q₂ ^ (2 * e₂)) < 2 * q₂ ^ (2 * e₂) := sigma_lt_two_mul_pow_zpc hq₂_p
    have h3 : q₂ ^ (2 * e₂) ≤ q₂ ^ 4 := Nat.pow_le_pow_right hq₂_p.pos (by omega)
    omega
  have : Fact q₂.Prime := ⟨hq₂_p⟩
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hq2_σ0 : q₂ ∣ σ 1 (q₀ ^ 6) := by
    have h := dvd_trans hq2_g hstruct.2.2.2.2.2.2.1; rwa [he3] at h
  have hq0_pow7 : (q₀ : ZMod q₂) ^ 7 = 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
    have hcast := congrArg (Nat.cast (R := ZMod q₂)) hgeom
    push_cast at hcast
    have hz : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₂) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq2_σ0
    rw [hz, mul_zero, add_zero] at hcast
    exact hcast.symm
  have hq0_ne1 : (q₀ : ZMod q₂) ≠ 1 := by
    intro h1
    have hz : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₂) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq2_σ0
    rw [sigma_one_prime_pow hq₀_p, Nat.cast_sum] at hz
    simp only [Nat.cast_pow, h1, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, show (6 + 1 : ℕ) = 7 by decide, Nat.cast_ofNat] at hz
    have hd7 : q₂ ∣ 7 := (ZMod.natCast_eq_zero_iff 7 q₂).mp hz
    have hq2_7 : q₂ = 7 := (Nat.prime_dvd_prime_iff_eq hq₂_p (by decide : Nat.Prime 7)).mp hd7
    omega
  have hσ2_mod1 : (q₁ : ZMod q₂) ^ b₁ * (q₀ : ZMod q₂) = 1 := by
    have h1 : q₁ ^ b₁ * q₀ % q₂ = 1 % q₂ := by
      rw [← hσ2_eq, sigma_one_prime_pow hq₂_p, geom_sum_mod_self_zpc hq₂_p.two_le (by omega),
        Nat.mod_eq_of_lt hq₂_p.one_lt]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' _ _ q₂).mpr h1
  set d : ℕ := orderOf (q₁ : ZMod q₂)
  have hq1_pow_7b1 : (q₁ : ZMod q₂) ^ (7 * b₁) = 1 := by
    have h7 := congrArg (· ^ 7) hσ2_mod1
    rw [mul_pow, ← pow_mul, hq0_pow7, mul_one, one_pow, mul_comm b₁ 7] at h7
    exact h7
  have hd_dvd : d ∣ 7 * b₁ := orderOf_dvd_of_pow_eq_one hq1_pow_7b1
  have hndvd : ¬ (d ∣ b₁) := by
    intro hd_b1
    have hq1_b1 : (q₁ : ZMod q₂) ^ b₁ = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_b1
    rw [hq1_b1, one_mul] at hσ2_mod1
    exact hq0_ne1 hσ2_mod1
  have h7_dvd : 7 ∣ d := by
    by_contra hnot7
    have hcop7 : Nat.Coprime d 7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hnot7).symm
    exact hndvd (hcop7.dvd_of_dvd_mul_left hd_dvd)
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    rw [hd0] at hd_dvd; have := zero_dvd_iff.mp hd_dvd; omega
  set r : ℕ := (2 * e₁ + 1) % d
  have hq1_r_eq : (q₁ : ZMod q₂) ^ (2 * e₁ + 1) = (q₁ : ZMod q₂) ^ r := by
    have hdm : 2 * e₁ + 1 = d * ((2 * e₁ + 1) / d) + r := (Nat.div_add_mod _ _).symm
    conv_lhs => rw [hdm]
    rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  have hf0 : (q₁ : ZMod q₂) ^ b₁ * ((q₁ : ZMod q₂) ^ r - 1) - ((q₁ : ZMod q₂) - 1) = 0 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσ1_eq] at hgeom
    have hcast : ((1 + (q₁ - 1) * q₀ : ℕ) : ZMod q₂) = ((q₁ ^ (2 * e₁ + 1) : ℕ) : ZMod q₂) :=
      congrArg Nat.cast hgeom
    push_cast [hq₁_p.one_le] at hcast
    rw [hq1_r_eq] at hcast
    have hsub : ((q₁ : ZMod q₂) - 1) * (q₀ : ZMod q₂) = (q₁ : ZMod q₂) ^ r - 1 := by
      linear_combination hcast
    have hmul := congrArg (fun z : ZMod q₂ ↦ (q₁ : ZMod q₂) ^ b₁ * z) hsub
    linear_combination -hmul + ((q₁ : ZMod q₂) - 1) * hσ2_mod1
  have hr_lt : r < d := Nat.mod_lt _ hd_pos
  have hr1 : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0, pow_zero, sub_self, mul_zero, zero_sub, neg_eq_zero, sub_eq_zero] at hf0
    have hmod := (ZMod.natCast_eq_natCast_iff' q₁ 1 q₂).mp (by simpa only [Nat.cast_one] using hf0)
    rw [Nat.mod_eq_of_lt hq₁₂, Nat.mod_eq_of_lt hq₂_p.one_lt] at hmod
    omega
  by_cases h14 : d = 14 ∧ r = 13
  · left
    have hd14 : orderOf (q₁ : ZMod q₂) = 14 := h14.1
    have hpow14 : (q₁ : ZMod q₂) ^ 14 = 1 := hd14 ▸ pow_orderOf_eq_one _
    have hne1 : (q₁ : ZMod q₂) ^ 7 ≠ 1 := fun h7 ↦ by
      have := orderOf_dvd_of_pow_eq_one h7; rw [hd14] at this
      have := Nat.le_of_dvd (by decide) this; omega
    have hfac14 : ((q₁ : ZMod q₂) ^ 7 - 1) * ((q₁ : ZMod q₂) ^ 7 + 1) = 0 := by
      linear_combination hpow14
    have hq1_7 : ((q₁ ^ 7 + 1 : ℕ) : ZMod q₂) = 0 := by
      push_cast
      exact (mul_eq_zero.mp hfac14).resolve_left (sub_ne_zero.mpr hne1)
    have hq2_dvd_7 : q₂ ∣ q₁ ^ 7 + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hq1_7
    have hq2_lt : q₂ < 2 * q₁ ^ 7 := by
      have h1 : q₂ ≤ q₁ ^ 7 + 1 := Nat.le_of_dvd (by positivity) hq2_dvd_7
      have h2 : 1 < q₁ ^ 7 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) q₁)
      omega
    have hq0_lt_32 : q₀ < q₁ ^ 32 := by
      have h32_lt : 32 < q₁ ^ 4 := by
        have : 3 ^ 4 ≤ q₁ ^ 4 := Nat.pow_le_pow_left hq₁_ge3 4; omega
      calc q₀ < 2 * q₂ ^ 4 := hq0_lt_2q2_4
        _ < 2 * (2 * q₁ ^ 7) ^ 4 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq2_lt (by decide)) (by decide)
        _ = 32 * q₁ ^ 28 := by ring
        _ < q₁ ^ 4 * q₁ ^ 28 := Nat.mul_lt_mul_of_pos_right h32_lt (pow_pos hq₁_p.pos 28)
        _ = q₁ ^ 32 := by rw [← pow_add]
    have hq1_2e1_lt : q₁ ^ (2 * e₁) < q₁ ^ 32 :=
      lt_trans (hσ1_eq ▸ pow_lt_sigma_zpc hq₁_p (by omega)) hq0_lt_32
    have he1_le15 : e₁ ≤ 15 := by
      by_contra h16
      have : q₁ ^ 32 ≤ q₁ ^ (2 * e₁) := Nat.pow_le_pow_right hq₁_p.pos (by omega)
      omega
    obtain ⟨_, hΩ_le, hn_lt⟩ :=
      alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
    have hsum_le : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ 20 := by
      rw [hpf_d,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.sum_singleton]
      omega
    exact lt_nielBound_of_le_zpc hn_lt (by omega)
  · right
    have hv : validTriple_zpc (b₁, d, r) := ⟨hb1, hd_dvd, h7_dvd, hndvd, hr1, hr_lt, h14⟩
    have hd_le : d ≤ 7 * B₀' := le_trans (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
    have hmem_box : (b₁, d, r) ∈ box := by
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hb1, hb1_le⟩, ⟨hd_pos, hd_le⟩, ⟨hr1, le_trans hr_lt.le hd_le⟩⟩
    have hspec :=
      (cyclotomic_unit_circle_bezout_nat_zpc hb1 hd_dvd h7_dvd hndvd hr1 hr_lt h14).choose_spec
    have hdef : bezNat_zpc (b₁, d, r) =
        (cyclotomic_unit_circle_bezout_nat_zpc hb1 hd_dvd h7_dvd hndvd hr1 hr_lt h14).choose := by
      unfold bezNat_zpc; split_ifs; rfl
    have hq2_dvd_N : q₂ ∣ bezNat_zpc (b₁, d, r) := by
      rw [hdef]; exact hspec.2 q₁ q₂ hq₂_p rfl hf0
    have hq2_le_Nbez : q₂ ≤ box.sup bezNat_zpc + 1 := by
      have hpos : 0 < bezNat_zpc (b₁, d, r) := by rw [hdef]; exact hspec.1
      have h1 : q₂ ≤ bezNat_zpc (b₁, d, r) := Nat.le_of_dvd hpos hq2_dvd_N
      have h2 : bezNat_zpc (b₁, d, r) ≤ box.sup bezNat_zpc :=
        Finset.le_sup (f := bezNat_zpc) hmem_box
      omega
    rw [rad_eq_prod_zpc P hq₁₂ hq₂₀ hpf_d]
    calc q₁ * q₂ * q₀ ≤ q₂ * q₂ * (2 * q₂ ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right q₂ hq₁₂.le) hq0_lt_2q2_4.le
      _ = 2 * q₂ ^ 6 := by ring
      _ ≤ 2 * (box.sup bezNat_zpc + 1) ^ 6 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq2_le_Nbez 6)

private theorem e0_three_qmax_a2_zero_e2_two_rpow_bounds_zpc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ q₂ q₀ e₁ b₁ : ℕ} (hq₁_p : q₁.Prime) (hq₂_p : q₂.Prime) (hq₀_p : q₀.Prime)
    (he1_ge10 : 10 ≤ e₁) (hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₀)
    (hσ2_eq : σ 1 (q₂ ^ 4) = q₁ ^ b₁ * q₀) :
    (q₁ : ℝ) < (q₀ : ℝ) ^ (1 / 20 : ℝ) ∧
    (q₂ : ℝ) < K (1 / 200) ^ (200 / 598 : ℝ) * (q₀ : ℝ) ^ (9 / 25 : ℝ) := by
  have hK200_pos : 0 < K (1 / 200) := (hABC (1 / 200) (by norm_num)).1
  have hq₁_rpos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hq₂_rpos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_p.pos
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_p.one_le
  have hq₂m1_pos : 0 < q₂ - 1 := by have := hq₂_p.two_le; omega
  have hq1_rpow : (q₁ : ℝ) < (q₀ : ℝ) ^ (1 / 20 : ℝ) := by
    have hq1_20 : q₁ ^ 20 < q₀ :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega))
        (hσ1_eq ▸ pow_lt_sigma_zpc hq₁_p (by omega))
    have h1 := Real.rpow_lt_rpow (by positivity)
      (by exact_mod_cast hq1_20 : (q₁ : ℝ) ^ 20 < (q₀ : ℝ)) (by norm_num : (0 : ℝ) < 1 / 20)
    rw [← Real.rpow_natCast (q₁ : ℝ) 20, ← Real.rpow_mul hq₁_rpos.le] at h1
    have h20 : ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
    rw [h20, Real.rpow_one] at h1
    exact h1
  refine ⟨hq1_rpow, ?_⟩
  have hσ2_pos : 0 < σ 1 (q₂ ^ 4) := by
    rw [hσ2_eq]; exact Nat.mul_pos (pow_pos hq₁_p.pos b₁) hq₀_p.pos
  have hrad_q2 : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ 4)) * q₂ ^ 5) ≤ q₂ ^ 2 * q₁ * q₀ := by
    have hstep : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ 4)) * q₂ ^ 5) ≤ (q₂ - 1) * q₂ * q₁ * q₀ := by
      refine radical_le_of_prime_dvd_zpc
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₂m1_pos hq₂_p.pos) hq₁_p.pos) hq₀_p.pos)
        fun r hr hpd ↦ ?_
      rw [one_mul, hσ2_eq] at hpd
      rcases hr.dvd_mul.mp hpd with h1 | hpow
      · rcases hr.dvd_mul.mp h1 with hqm1 | hq10
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 _) _) _
        · rcases hr.dvd_mul.mp hq10 with hq1p | hq0p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _) _
          · exact dvd_mul_of_dvd_right hq0p _
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpow) _) _) _
    refine le_trans hstep ?_
    have hle : (q₂ - 1) * q₂ ≤ q₂ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q₂ (Nat.sub_le q₂ 1)
    exact Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right q₁ hle)
  have habc := abc_nat_pow_zpc K hABC 200 Nat.one_pos (Nat.mul_pos hq₂m1_pos hσ2_pos)
    (one_add_pred_mul_sigma_one_prime_pow hq₂_p 4) (Nat.coprime_one_left _) hrad_q2 (by decide)
  rw [show ((200 : ℕ) : ℝ) = 200 by norm_num] at habc
  have hq2_598 : (q₂ : ℝ) ^ 598 < K (1 / 200) ^ 200 * (q₁ : ℝ) ^ 201 * (q₀ : ℝ) ^ 201 := by
    have hcomb : (q₂ : ℝ) ^ 598 * (q₂ : ℝ) ^ 402 <
        (K (1 / 200) ^ 200 * (q₁ : ℝ) ^ 201 * (q₀ : ℝ) ^ 201) * (q₂ : ℝ) ^ 402 := by
      calc (q₂ : ℝ) ^ 598 * (q₂ : ℝ) ^ 402 = ((q₂ ^ 5 : ℕ) : ℝ) ^ 200 := by
            rw [Nat.cast_pow, ← pow_mul, ← pow_add]
        _ < K (1 / 200) ^ 200 * ((q₂ ^ 2 * q₁ * q₀ : ℕ) : ℝ) ^ 201 := habc
        _ = (K (1 / 200) ^ 200 * (q₁ : ℝ) ^ 201 * (q₀ : ℝ) ^ 201) * (q₂ : ℝ) ^ 402 := by
            push_cast; ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hq2_598_q0 : (q₂ : ℝ) ^ 598 < K (1 / 200) ^ 200 * (q₀ : ℝ) ^ (4221 / 20 : ℝ) := by
    have hq1_201 : (q₁ : ℝ) ^ 201 < (q₀ : ℝ) ^ (201 / 20 : ℝ) := by
      have h1 := pow_lt_pow_left₀ hq1_rpow hq₁_rpos.le (by decide : 201 ≠ 0)
      rw [← Real.rpow_natCast ((q₀ : ℝ) ^ (1 / 20 : ℝ)) 201, ← Real.rpow_mul hq₀_rpos.le] at h1
      have hexp : (1 / 20 : ℝ) * (201 : ℕ) = 201 / 20 := by norm_num
      rwa [hexp] at h1
    have hq0_split : (q₀ : ℝ) ^ (4221 / 20 : ℝ) = (q₀ : ℝ) ^ (201 / 20 : ℝ) * (q₀ : ℝ) ^ 201 := by
      rw [← Real.rpow_natCast (q₀ : ℝ) 201, ← Real.rpow_add hq₀_rpos]; congr 1; norm_num
    calc (q₂ : ℝ) ^ 598 < K (1 / 200) ^ 200 * (q₁ : ℝ) ^ 201 * (q₀ : ℝ) ^ 201 := hq2_598
      _ < K (1 / 200) ^ 200 * (q₀ : ℝ) ^ (201 / 20 : ℝ) * (q₀ : ℝ) ^ 201 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq1_201 (by positivity)) (by positivity)
      _ = K (1 / 200) ^ 200 * ((q₀ : ℝ) ^ (201 / 20 : ℝ) * (q₀ : ℝ) ^ 201) := by ring
      _ = K (1 / 200) ^ 200 * (q₀ : ℝ) ^ (4221 / 20 : ℝ) := by rw [← hq0_split]
  have hroot := Real.rpow_lt_rpow (by positivity) hq2_598_q0 (by norm_num : (0 : ℝ) < 1 / 598)
  rw [← Real.rpow_natCast (q₂ : ℝ) 598, ← Real.rpow_mul hq₂_rpos.le,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (K (1 / 200)) 200, ← Real.rpow_mul hK200_pos.le,
    ← Real.rpow_mul hq₀_rpos.le] at hroot
  have h598 : ((598 : ℕ) : ℝ) * (1 / 598 : ℝ) = 1 := by norm_num
  have h200 : ((200 : ℕ) : ℝ) * (1 / 598 : ℝ) = 200 / 598 := by norm_num
  have h4221 : (4221 / 20 : ℝ) * (1 / 598 : ℝ) = 4221 / 11960 := by norm_num
  rw [h598, Real.rpow_one, h200, h4221] at hroot
  have hle_exp : (4221 / 11960 : ℝ) ≤ 9 / 25 := by norm_num
  exact lt_of_lt_of_le hroot (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hle_exp) (by positivity))

private theorem sq_lt_two_mul_sq_sub_sub_zpc {q : ℕ} (hq : 5 ≤ q) :
    q ^ 2 < 2 * (q ^ 2 - q - 1) := by
  have hsq : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq
  omega

private theorem e0_three_qmax_c2_four_residual_zpc
    {n q₁ q₂ q₀ : ℕ} (P : OddPerfectParams n)
    (hq₁_p : q₁.Prime) (hq₂_p : q₂.Prime) (hq₀_p : q₀.Prime)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (he2_2 : P.m.factorization q₂ = 2)
    (hg_pos : 0 < eulerGeneratorCofactor P q₀)
    (hg_dvd_d : eulerGeneratorCofactor P q₀ ∣ P.index)
    (hg_eq : eulerGeneratorCofactor P q₀ = q₂ ^ 4)
    (hq0_s : ¬ (q₀ ∣ P.s)) (hq0_v : ¬ (q₀ ∣ P.v)) :
    ¬ (q₀ ∣ P.s * P.v ^ 2) ∧ ¬ (q₂ ∣ P.s * P.v ^ 2) ∧ (P.s = 1 ∨ P.s = q₁) := by
  have hq0_nh : ¬ (q₀ ∣ P.s * P.v ^ 2) := fun hd ↦ by
    rcases hq₀_p.dvd_mul.mp hd with hs | hv
    · exact hq0_s hs
    · exact hq0_v (hq₀_p.dvd_of_dvd_pow hv)
  have hq2_ns_nv : ¬ (q₂ ∣ P.s) ∧ ¬ (q₂ ∣ P.v) := by
    have hd_f : P.index.factorization q₂ = P.s.factorization q₂ + 2 * P.u.factorization q₂ := by
      dsimp only [OddPerfectParams.index]
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hm_f : P.s.factorization q₂ + P.u.factorization q₂ + P.v.factorization q₂ = 2 := by
      have h := he2_2; dsimp only [OddPerfectParams.m] at h
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at h; exact h
    have h4_le : 4 ≤ P.index.factorization q₂ := by
      have hle := (Nat.factorization_le_iff_dvd hg_pos.ne' (index_pos_zpc P).ne').mpr hg_dvd_d q₂
      rw [hg_eq, Nat.factorization_pow, smul_apply, smul_eq_mul,
        hq₂_p.factorization_self, mul_one] at hle
      exact hle
    have hs_le1 : P.s.factorization q₂ ≤ 1 := by
      by_contra h2
      have hd2 : q₂ * q₂ ∣ P.s := by
        rw [← sq]; exact (hq₂_p.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
      exact hq₂_p.not_isUnit (P.hs_squarefree q₂ hd2)
    have hs0 : P.s.factorization q₂ = 0 := by omega
    have hv0 : P.v.factorization q₂ = 0 := by omega
    exact ⟨fun h ↦ by have := (hq₂_p.dvd_iff_one_le_factorization P.hs_pos.ne').mp h; omega,
           fun h ↦ by have := (hq₂_p.dvd_iff_one_le_factorization P.hv_pos.ne').mp h; omega⟩
  have hq2_nh : ¬ (q₂ ∣ P.s * P.v ^ 2) := fun hd ↦ by
    rcases hq₂_p.dvd_mul.mp hd with hs | hv
    · exact hq2_ns_nv.1 hs
    · exact hq2_ns_nv.2 (hq₂_p.dvd_of_dvd_pow hv)
  have hs_1_q1 : P.s = 1 ∨ P.s = q₁ := by
    have hrad_s : radical P.s = P.s := by
      unfold radical
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self P.hs_pos.ne']
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have h1 : 1 ≤ P.s.factorization r :=
        (hrp.dvd_iff_one_le_factorization P.hs_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
      have h2 : ¬ 2 ≤ P.s.factorization r := fun hge ↦ by
        have hd2 : r * r ∣ P.s := by
          rw [← sq]; exact (hrp.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr hge
        exact hrp.not_isUnit (P.hs_squarefree r hd2)
      have : P.s.factorization r = 1 := by omega
      rw [this, pow_one]
    have hs_dvd_q1 : P.s ∣ q₁ := by
      rw [← hrad_s]; unfold radical
      have hsub : P.s.primeFactors ⊆ {q₁} := by
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrs := Nat.dvd_of_mem_primeFactors hr
        have hrd : r ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrs ⟨P.u ^ 2, rfl⟩, (index_pos_zpc P).ne'⟩
        rw [hpf_d] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd ⊢
        rcases hrd with rfl | rfl | rfl
        · rfl
        · exact absurd hrs hq2_ns_nv.1
        · exact absurd hrs hq0_s
      simpa only [Finset.prod_singleton] using Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact hq₁_p.eq_one_or_self_of_dvd P.s hs_dvd_q1
  exact ⟨hq0_nh, hq2_nh, hs_1_q1⟩

private theorem e0_three_qmax_a2_zero_e2_two_tight_zpc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ Q0_bd : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ c₂ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        P.m.factorization q₂ = 2 →
        10 ≤ P.m.factorization q₁ →
        σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ →
        σ 1 (q₂ ^ 4) = q₁ ^ (σ 1 (q₂ ^ 4)).factorization q₁ * q₀ →
        1 ≤ c₂ → c₂ ≤ 4 →
        eulerGeneratorCofactor P q₀ = q₂ ^ c₂ →
        (q₀ ∣ P.v → eulerGeneratorCofactor P q₀ = q₀ ^ 2 - q₀ - 1) →
        radical P.index ≤ Q0_bd ^ 3 ∨
          (eulerGeneratorCofactor P q₀ = q₂ ^ 4 ∧
            ¬ (q₀ ∣ P.s * P.v ^ 2) ∧ ¬ (q₂ ∣ P.s * P.v ^ 2) ∧ (P.s = 1 ∨ P.s = q₁)) := by
  have hK200_pos : 0 < K (1 / 200) := (hABC (1 / 200) (by norm_num)).1
  set C₂₀₀ : ℝ := K (1 / 200) ^ (200 / 598 : ℝ)
  have hC200_pos : 0 < C₂₀₀ := by positivity
  set Q0_bd_r : ℝ := max
    (max ((K (1 / 200) ^ 400 * C₂₀₀ ^ 1005) ^ (10 / 61 : ℝ))
         ((K (1 / 200) ^ 400 * C₂₀₀ ^ 1206) ^ (100 / 13474 : ℝ)))
    ((2 * C₂₀₀ ^ 4) ^ (25 / 14 : ℝ))
  obtain ⟨Q0_bd, hQ0_bd⟩ := exists_nat_gt Q0_bd_r
  refine ⟨Q0_bd, fun n hodd hperf P hα1 q₁ q₂ q₀ c₂ hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he3 he2_2
      he1_ge10 hσ1_eq hσ2_eq hc2_pos hc2_le hg_eq hg_q0v_imp ↦ ?_⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₀_d : q₀ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_zpc (index_odd_zpc hodd P) (Nat.dvd_of_mem_primeFactors hq₀_d)
  have hq₁_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_index_zpc hodd P hq₁_d
  have hq₀_ge5 : 5 ≤ q₀ :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_le_of_lt hq₁_ge3 hq₁₂)) hq₂₀)
  have hq₁_pos : 0 < q₁ := hq₁_p.pos
  have hq₂_pos : 0 < q₂ := hq₂_p.pos
  have hq₀_pos : 0 < q₀ := hq₀_p.pos
  have hq₀m1_pos : 0 < q₀ - 1 := Nat.sub_pos_of_lt hq₀_p.one_lt
  have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by
    rcases hq₀_odd with ⟨t, ht⟩
    exact ⟨t, Nat.sub_eq_of_eq_add ht⟩
  have hq₁_rpos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hq₂_rpos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_p.pos
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  obtain ⟨hq1_rpow, hq2_rpow⟩ := e0_three_qmax_a2_zero_e2_two_rpow_bounds_zpc K hABC
    hq₁_p hq₂_p hq₀_p he1_ge10 hσ1_eq hσ2_eq
  have hclose_q0 : (q₀ : ℝ) < Q0_bd_r → radical P.index ≤ Q0_bd ^ 3 := fun hlt ↦ by
    have hq0_lt : q₀ < Q0_bd := Nat.cast_lt.mp (lt_trans hlt hQ0_bd)
    exact le_trans (rad_lt_q0_cube_zpc P hq₁₂ hq₂₀ hpf_d hq₀_p.pos).le
      (Nat.pow_le_pow_left hq0_lt.le 3)
  set g := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ 6 := by have h := hstruct.2.2.2.2.2.2.2.1; rw [he3] at h; exact h
  have hA₀_pos : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have heq2 : (g * (q₀ - 1) - 1) + q₀ ^ 7 = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.2.2.1; rw [he3] at h; exact h
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀_e : ℕ := q₀ ^ 7
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  set G : ℕ := Nat.gcd A₀ B₀_e
  set A₀' : ℕ := A₀ / G
  set B₀_e' : ℕ := B₀_e / G
  set C₀' : ℕ := C₀ / G
  have hB0_pos : 0 < B₀_e := pow_pos hq₀_p.pos 7
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀_e hA₀_pos
  have hG_dvd_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀_e
  have hG_dvd_B : G ∣ B₀_e := Nat.gcd_dvd_right A₀ B₀_e
  have hG_dvd_C : G ∣ C₀ := by rw [← heq2]; exact dvd_add hG_dvd_A hG_dvd_B
  have hA_eq : G * A₀' = A₀ := Nat.mul_div_cancel' hG_dvd_A
  have hB_eq : G * B₀_e' = B₀_e := Nat.mul_div_cancel' hG_dvd_B
  have hC_eq : G * C₀' = C₀ := Nat.mul_div_cancel' hG_dvd_C
  have hA'_pos : 0 < A₀' := Nat.div_pos (Nat.le_of_dvd hA₀_pos hG_dvd_A) hG_pos
  have hB'_pos : 0 < B₀_e' := Nat.div_pos (Nat.le_of_dvd hB0_pos hG_dvd_B) hG_pos
  have hsum' : A₀' + B₀_e' = C₀' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact heq2)
  have hcop' : Nat.Coprime A₀' B₀_e' := Nat.coprime_div_gcd_div_gcd hG_pos
  have hA₀_lt : A₀ < g * (q₀ - 1) := Nat.sub_lt (Nat.mul_pos hg_pos hq₀m1_pos) Nat.one_pos
  have hgv2_s_lt : g * (q₀ - 1) * P.s * P.v ^ 2 < q₀ ^ 7 := by
    have hA_lt_B : A₀ < B₀_e := by
      have h1 : g * (q₀ - 1) < g * q₀ :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hq₀_p.pos Nat.one_pos) hg_pos
      have hg_lt_q06 : g < q₀ ^ 6 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left g (by decide : 0 < 3)) h3g_lt
      have h2 : g * q₀ < q₀ ^ 7 := by
        rw [show q₀ ^ 7 = q₀ ^ 6 * q₀ by ring]
        exact Nat.mul_lt_mul_of_pos_right hg_lt_q06 hq₀_p.pos
      exact lt_trans hA₀_lt (lt_trans h1 h2)
    have hC_lt : 2 * (g * (q₀ - 1) * P.s * P.v ^ 2) < 2 * q₀ ^ 7 := by
      rw [show 2 * (g * (q₀ - 1) * P.s * P.v ^ 2) = C₀ by dsimp only [C₀]; ring,
        ← heq2, two_mul]
      exact Nat.add_lt_add_right hA_lt_B B₀_e
    exact Nat.lt_of_mul_lt_mul_left hC_lt
  set R_eq2 : ℕ := A₀' * (q₀ - 1) * q₀ * q₁ * q₂ * P.v
  have hrad_eq2 : radical (A₀' * B₀_e' * C₀') ≤ R_eq2 := by
    refine radical_le_of_prime_dvd_zpc
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA'_pos hq₀m1_pos)
        hq₀_p.pos) hq₁_p.pos) hq₂_p.pos) P.hv_pos) fun r hr hpd ↦ ?_
    have hdvd_d : ∀ x, r ∣ x → x ∣ P.index → r ∣ R_eq2 := fun x hrx hxd ↦ by
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrx hxd, (index_pos_zpc P).ne'⟩
      rw [hpf_d] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
      rcases hr_d with h1 | h2 | h3
      · rw [h1]; exact ⟨A₀' * (q₀ - 1) * q₀ * q₂ * P.v, by dsimp only [R_eq2]; ring⟩
      · rw [h2]; exact ⟨A₀' * (q₀ - 1) * q₀ * q₁ * P.v, by dsimp only [R_eq2]; ring⟩
      · rw [h3]; exact ⟨A₀' * (q₀ - 1) * q₁ * q₂ * P.v, by dsimp only [R_eq2]; ring⟩
    rcases hr.dvd_mul.mp hpd with hab | hc'
    · rcases hr.dvd_mul.mp hab with ha' | hb'
      · exact dvd_trans ha' ⟨(q₀ - 1) * q₀ * q₁ * q₂ * P.v, by dsimp only [R_eq2]; ring⟩
      · have hrb : r ∣ q₀ ^ 7 := dvd_trans hb' ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
        exact dvd_trans (hr.dvd_of_dvd_pow hrb) ⟨A₀' * (q₀ - 1) * q₁ * q₂ * P.v, by dsimp only [R_eq2]; ring⟩
    · have hrc : r ∣ C₀ := dvd_trans hc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
      dsimp only [C₀] at hrc
      rcases hr.dvd_mul.mp hrc with h1 | hv2
      · rcases hr.dvd_mul.mp h1 with h2 | hs
        · rcases hr.dvd_mul.mp h2 with h3 | hqm1
          · rcases hr.dvd_mul.mp h3 with hr2 | hrg
            · exact dvd_trans (dvd_trans hr2 h2_dvd_qm1) ⟨A₀' * q₀ * q₁ * q₂ * P.v, by dsimp only [R_eq2]; ring⟩
            · exact hdvd_d g hrg hg_dvd_d
          · exact dvd_trans hqm1 ⟨A₀' * q₀ * q₁ * q₂ * P.v, by dsimp only [R_eq2]; ring⟩
        · exact hdvd_d P.s hs ⟨P.u ^ 2, rfl⟩
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
  have heq2_abc : (q₀ : ℝ) ^ 2800 < K (1 / 200) ^ 400 * ((G ^ 2 * R_eq2 ^ 2 : ℕ) : ℝ) ^ 201 := by
    have habc := abc_nat_pow_zpc K hABC 200 hA'_pos hB'_pos hsum' hcop' hrad_eq2 (by decide)
    rw [show ((200 : ℕ) : ℝ) = 200 by norm_num] at habc
    have h2 := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
    have hG400_le : ((G : ℝ) ^ 400) ≤ ((G : ℝ) ^ 402) :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by decide)
    have hB_lt_C : B₀_e < C₀ := by rw [← heq2]; exact Nat.lt_add_of_pos_left hA₀_pos
    calc (q₀ : ℝ) ^ 2800 = ((B₀_e : ℕ) : ℝ) ^ 400 := by
          dsimp only [B₀_e]; rw [Nat.cast_pow, ← pow_mul]
      _ < ((C₀ : ℕ) : ℝ) ^ 400 :=
          pow_lt_pow_left₀ (by exact_mod_cast hB_lt_C) (by positivity) (by decide)
      _ = (G : ℝ) ^ 400 * ((C₀' : ℝ) ^ 200) ^ 2 := by
          rw [← hC_eq, Nat.cast_mul, mul_pow, ← pow_mul]
      _ < (G : ℝ) ^ 400 * (K (1 / 200) ^ 200 * (R_eq2 : ℝ) ^ 201) ^ 2 :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = K (1 / 200) ^ 400 * ((G : ℝ) ^ 400 * (R_eq2 : ℝ) ^ 402) := by ring
      _ ≤ K (1 / 200) ^ 400 * ((G : ℝ) ^ 402 * (R_eq2 : ℝ) ^ 402) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG400_le (by positivity)) (by positivity)
      _ = K (1 / 200) ^ 400 * ((G ^ 2 * R_eq2 ^ 2 : ℕ) : ℝ) ^ 201 := by push_cast; ring
  have hGA_sq : G ^ 2 * A₀' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
    rw [show G ^ 2 * A₀' ^ 2 = (G * A₀') ^ 2 by ring, hA_eq, ← mul_pow]
    exact Nat.pow_lt_pow_left hA₀_lt (by decide)
  have hfactor_pos : 0 < (q₀ - 1) ^ 2 * q₀ ^ 2 * q₁ ^ 2 * q₂ ^ 2 * P.v ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos hq₀m1_pos 2) (pow_pos hq₀_p.pos 2))
      (pow_pos hq₁_p.pos 2)) (pow_pos hq₂_p.pos 2)) (pow_pos P.hv_pos 2)
  have hq1_402 : (q₁ : ℝ) ^ 402 < (q₀ : ℝ) ^ (402 * (1 / 20 : ℝ)) := by
    have h1 := pow_lt_pow_left₀ hq1_rpow hq₁_rpos.le (by decide : 402 ≠ 0)
    rw [← Real.rpow_natCast ((q₀ : ℝ) ^ (1 / 20 : ℝ)) 402, ← Real.rpow_mul hq₀_rpos.le] at h1
    have hexp : (1 / 20 : ℝ) * (402 : ℕ) = 402 * (1 / 20 : ℝ) := by norm_num
    rwa [hexp] at h1
  by_cases hc2_le3 : c₂ ≤ 3
  · left
    have hGR_lt : G ^ 2 * R_eq2 ^ 2 < q₂ ^ 5 * q₁ ^ 2 * q₀ ^ 12 := by
      have hgv2_lt : g * (q₀ - 1) * P.v ^ 2 < q₀ ^ 7 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ P.hs_pos)) hgv2_s_lt
      have hg_q2 : g * q₂ ^ 2 ≤ q₂ ^ 5 := by
        rw [hg_eq, ← pow_add]; exact Nat.pow_le_pow_right hq₂_p.pos (Nat.add_le_add_right hc2_le3 2)
      calc G ^ 2 * R_eq2 ^ 2
          = (G ^ 2 * A₀' ^ 2) * ((q₀ - 1) ^ 2 * q₀ ^ 2 * q₁ ^ 2 * q₂ ^ 2 * P.v ^ 2) := by
            dsimp only [R_eq2]; ring
        _ < (g ^ 2 * (q₀ - 1) ^ 2) * ((q₀ - 1) ^ 2 * q₀ ^ 2 * q₁ ^ 2 * q₂ ^ 2 * P.v ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hGA_sq hfactor_pos
        _ = (g * q₂ ^ 2) * q₁ ^ 2 * (q₀ - 1) ^ 3 * q₀ ^ 2 * (g * (q₀ - 1) * P.v ^ 2) := by ring
        _ < (g * q₂ ^ 2) * q₁ ^ 2 * (q₀ - 1) ^ 3 * q₀ ^ 2 * q₀ ^ 7 :=
            Nat.mul_lt_mul_of_pos_left hgv2_lt (by positivity)
        _ ≤ q₂ ^ 5 * q₁ ^ 2 * q₀ ^ 3 * q₀ ^ 2 * q₀ ^ 7 := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hg_q2)
              (Nat.pow_le_pow_left (Nat.sub_le q₀ 1) 3)
        _ = q₂ ^ 5 * q₁ ^ 2 * q₀ ^ 12 := by ring
    have hq0_388 : (q₀ : ℝ) ^ 388 < K (1 / 200) ^ 400 * (q₂ : ℝ) ^ 1005 * (q₁ : ℝ) ^ 402 := by
      have hcomb : (q₀ : ℝ) ^ 388 * (q₀ : ℝ) ^ 2412 <
          (K (1 / 200) ^ 400 * (q₂ : ℝ) ^ 1005 * (q₁ : ℝ) ^ 402) * (q₀ : ℝ) ^ 2412 := by
        calc (q₀ : ℝ) ^ 388 * (q₀ : ℝ) ^ 2412 = (q₀ : ℝ) ^ 2800 := by ring
          _ < K (1 / 200) ^ 400 * ((G ^ 2 * R_eq2 ^ 2 : ℕ) : ℝ) ^ 201 := heq2_abc
          _ < K (1 / 200) ^ 400 * ((q₂ ^ 5 * q₁ ^ 2 * q₀ ^ 12 : ℕ) : ℝ) ^ 201 :=
              mul_lt_mul_of_pos_left
                (pow_lt_pow_left₀ (by exact_mod_cast hGR_lt) (by positivity) (by decide))
                (by positivity)
          _ = (K (1 / 200) ^ 400 * (q₂ : ℝ) ^ 1005 * (q₁ : ℝ) ^ 402) * (q₀ : ℝ) ^ 2412 := by
              push_cast; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq2_1005 : (q₂ : ℝ) ^ 1005 < C₂₀₀ ^ 1005 * (q₀ : ℝ) ^ (1005 * (9 / 25 : ℝ)) := by
      have h1 := pow_lt_pow_left₀ hq2_rpow hq₂_rpos.le (by decide : 1005 ≠ 0)
      rw [mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ (9 / 25 : ℝ)) 1005, ← Real.rpow_mul hq₀_rpos.le] at h1
      have hexp : (9 / 25 : ℝ) * (1005 : ℕ) = 1005 * (9 / 25 : ℝ) := by norm_num
      rwa [hexp] at h1
    have hq0_pow : (q₀ : ℝ) ^ (61 / 10 : ℝ) < K (1 / 200) ^ 400 * C₂₀₀ ^ 1005 := by
      have hcomb : (q₀ : ℝ) ^ (61 / 10 : ℝ) * (q₀ : ℝ) ^ (3819 / 10 : ℝ) <
          (K (1 / 200) ^ 400 * C₂₀₀ ^ 1005) * (q₀ : ℝ) ^ (3819 / 10 : ℝ) := by
        have hL : (q₀ : ℝ) ^ (61 / 10 : ℝ) * (q₀ : ℝ) ^ (3819 / 10 : ℝ) = (q₀ : ℝ) ^ 388 := by
          rw [← Real.rpow_add hq₀_rpos,
            show (61 / 10 : ℝ) + 3819 / 10 = ((388 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hR : (q₀ : ℝ) ^ (1005 * (9 / 25 : ℝ)) * (q₀ : ℝ) ^ (402 * (1 / 20 : ℝ)) =
            (q₀ : ℝ) ^ (3819 / 10 : ℝ) := by
          rw [← Real.rpow_add hq₀_rpos]; congr 1; norm_num
        rw [hL]
        calc (q₀ : ℝ) ^ 388 < K (1 / 200) ^ 400 * (q₂ : ℝ) ^ 1005 * (q₁ : ℝ) ^ 402 := hq0_388
          _ < K (1 / 200) ^ 400 * (C₂₀₀ ^ 1005 * (q₀ : ℝ) ^ (1005 * (9 / 25 : ℝ))) *
                (q₁ : ℝ) ^ 402 :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq2_1005 (by positivity)) (by positivity)
          _ < K (1 / 200) ^ 400 * (C₂₀₀ ^ 1005 * (q₀ : ℝ) ^ (1005 * (9 / 25 : ℝ))) *
                (q₀ : ℝ) ^ (402 * (1 / 20 : ℝ)) :=
              mul_lt_mul_of_pos_left hq1_402 (by positivity)
          _ = (K (1 / 200) ^ 400 * C₂₀₀ ^ 1005) *
                ((q₀ : ℝ) ^ (1005 * (9 / 25 : ℝ)) * (q₀ : ℝ) ^ (402 * (1 / 20 : ℝ))) := by ring
          _ = (K (1 / 200) ^ 400 * C₂₀₀ ^ 1005) * (q₀ : ℝ) ^ (3819 / 10 : ℝ) := by rw [hR]
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq0_lt_bd : (q₀ : ℝ) < Q0_bd_r := by
      have h1 := Real.rpow_lt_rpow (by positivity) hq0_pow (by norm_num : (0 : ℝ) < 10 / 61)
      rw [← Real.rpow_mul hq₀_rpos.le, show (61 / 10 : ℝ) * (10 / 61 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h1
      exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_left _ _))
    exact hclose_q0 hq0_lt_bd
  · have hc2_eq4 : c₂ = 4 := Nat.le_antisymm hc2_le (Nat.lt_of_not_ge hc2_le3)
    rw [hc2_eq4] at hg_eq
    by_cases hq0_s : q₀ ∣ P.s
    · left
      have hGR_lt : G ^ 2 * R_eq2 ^ 2 < q₂ ^ 6 * q₁ ^ 2 * q₀ ^ 11 := by
        have hq0_le_s : q₀ ≤ P.s := Nat.le_of_dvd P.hs_pos hq0_s
        have hgv2_lt : g * (q₀ - 1) * P.v ^ 2 < q₀ ^ 6 := by
          have hmul : q₀ * (g * (q₀ - 1) * P.v ^ 2) < q₀ * q₀ ^ 6 := by
            rw [show q₀ * q₀ ^ 6 = q₀ ^ 7 by ring]
            calc q₀ * (g * (q₀ - 1) * P.v ^ 2) = g * (q₀ - 1) * q₀ * P.v ^ 2 := by ring
              _ ≤ g * (q₀ - 1) * P.s * P.v ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq0_le_s)
              _ < q₀ ^ 7 := hgv2_s_lt
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hg_q2 : g * q₂ ^ 2 = q₂ ^ 6 := by rw [hg_eq]; ring
        calc G ^ 2 * R_eq2 ^ 2
            = (G ^ 2 * A₀' ^ 2) * ((q₀ - 1) ^ 2 * q₀ ^ 2 * q₁ ^ 2 * q₂ ^ 2 * P.v ^ 2) := by
              dsimp only [R_eq2]; ring
          _ < (g ^ 2 * (q₀ - 1) ^ 2) * ((q₀ - 1) ^ 2 * q₀ ^ 2 * q₁ ^ 2 * q₂ ^ 2 * P.v ^ 2) :=
              Nat.mul_lt_mul_of_pos_right hGA_sq hfactor_pos
          _ = (g * q₂ ^ 2) * q₁ ^ 2 * (q₀ - 1) ^ 3 * q₀ ^ 2 * (g * (q₀ - 1) * P.v ^ 2) := by ring
          _ < q₂ ^ 6 * q₁ ^ 2 * (q₀ - 1) ^ 3 * q₀ ^ 2 * q₀ ^ 6 := by
              rw [hg_q2]; exact Nat.mul_lt_mul_of_pos_left hgv2_lt (by positivity)
          _ ≤ q₂ ^ 6 * q₁ ^ 2 * q₀ ^ 3 * q₀ ^ 2 * q₀ ^ 6 := by
              refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le q₀ 1) 3)
          _ = q₂ ^ 6 * q₁ ^ 2 * q₀ ^ 11 := by ring
      have hq0_589 : (q₀ : ℝ) ^ 589 < K (1 / 200) ^ 400 * (q₂ : ℝ) ^ 1206 * (q₁ : ℝ) ^ 402 := by
        have hcomb : (q₀ : ℝ) ^ 589 * (q₀ : ℝ) ^ 2211 <
            (K (1 / 200) ^ 400 * (q₂ : ℝ) ^ 1206 * (q₁ : ℝ) ^ 402) * (q₀ : ℝ) ^ 2211 := by
          calc (q₀ : ℝ) ^ 589 * (q₀ : ℝ) ^ 2211 = (q₀ : ℝ) ^ 2800 := by ring
            _ < K (1 / 200) ^ 400 * ((G ^ 2 * R_eq2 ^ 2 : ℕ) : ℝ) ^ 201 := heq2_abc
            _ < K (1 / 200) ^ 400 * ((q₂ ^ 6 * q₁ ^ 2 * q₀ ^ 11 : ℕ) : ℝ) ^ 201 :=
                mul_lt_mul_of_pos_left
                  (pow_lt_pow_left₀ (by exact_mod_cast hGR_lt) (by positivity) (by decide))
                  (by positivity)
            _ = (K (1 / 200) ^ 400 * (q₂ : ℝ) ^ 1206 * (q₁ : ℝ) ^ 402) * (q₀ : ℝ) ^ 2211 := by
                push_cast; ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq2_1206 : (q₂ : ℝ) ^ 1206 < C₂₀₀ ^ 1206 * (q₀ : ℝ) ^ (1206 * (9 / 25 : ℝ)) := by
        have h1 := pow_lt_pow_left₀ hq2_rpow hq₂_rpos.le (by decide : 1206 ≠ 0)
        rw [mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ (9 / 25 : ℝ)) 1206, ← Real.rpow_mul hq₀_rpos.le] at h1
        have hexp : (9 / 25 : ℝ) * (1206 : ℕ) = 1206 * (9 / 25 : ℝ) := by norm_num
        rwa [hexp] at h1
      have hq0_pow : (q₀ : ℝ) ^ (13474 / 100 : ℝ) < K (1 / 200) ^ 400 * C₂₀₀ ^ 1206 := by
        have hcomb : (q₀ : ℝ) ^ (13474 / 100 : ℝ) * (q₀ : ℝ) ^ (45426 / 100 : ℝ) <
            (K (1 / 200) ^ 400 * C₂₀₀ ^ 1206) * (q₀ : ℝ) ^ (45426 / 100 : ℝ) := by
          have hL : (q₀ : ℝ) ^ (13474 / 100 : ℝ) * (q₀ : ℝ) ^ (45426 / 100 : ℝ) = (q₀ : ℝ) ^ 589 := by
            rw [← Real.rpow_add hq₀_rpos,
              show (13474 / 100 : ℝ) + 45426 / 100 = ((589 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hR : (q₀ : ℝ) ^ (1206 * (9 / 25 : ℝ)) * (q₀ : ℝ) ^ (402 * (1 / 20 : ℝ)) =
              (q₀ : ℝ) ^ (45426 / 100 : ℝ) := by
            rw [← Real.rpow_add hq₀_rpos]; congr 1; norm_num
          rw [hL]
          calc (q₀ : ℝ) ^ 589 < K (1 / 200) ^ 400 * (q₂ : ℝ) ^ 1206 * (q₁ : ℝ) ^ 402 := hq0_589
            _ < K (1 / 200) ^ 400 * (C₂₀₀ ^ 1206 * (q₀ : ℝ) ^ (1206 * (9 / 25 : ℝ))) *
                  (q₁ : ℝ) ^ 402 :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq2_1206 (by positivity)) (by positivity)
            _ < K (1 / 200) ^ 400 * (C₂₀₀ ^ 1206 * (q₀ : ℝ) ^ (1206 * (9 / 25 : ℝ))) *
                  (q₀ : ℝ) ^ (402 * (1 / 20 : ℝ)) :=
                mul_lt_mul_of_pos_left hq1_402 (by positivity)
            _ = (K (1 / 200) ^ 400 * C₂₀₀ ^ 1206) *
                  ((q₀ : ℝ) ^ (1206 * (9 / 25 : ℝ)) * (q₀ : ℝ) ^ (402 * (1 / 20 : ℝ))) := by ring
            _ = (K (1 / 200) ^ 400 * C₂₀₀ ^ 1206) * (q₀ : ℝ) ^ (45426 / 100 : ℝ) := by rw [hR]
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq0_lt_bd : (q₀ : ℝ) < Q0_bd_r := by
        have h1 := Real.rpow_lt_rpow (by positivity) hq0_pow (by norm_num : (0 : ℝ) < 100 / 13474)
        rw [← Real.rpow_mul hq₀_rpos.le,
          show (13474 / 100 : ℝ) * (100 / 13474 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        exact lt_of_lt_of_le h1 (le_trans (le_max_right _ _) (le_max_left _ _))
      exact hclose_q0 hq0_lt_bd
    · by_cases hq0_v : q₀ ∣ P.v
      · left
        have hg_q0sq : g = q₀ ^ 2 - q₀ - 1 := hg_q0v_imp hq0_v
        have hq0_sq_lt : q₀ ^ 2 < 2 * q₂ ^ 4 := by
          have h1 := sq_lt_two_mul_sq_sub_sub_zpc hq₀_ge5
          rwa [← hg_q0sq, hg_eq] at h1
        have hq2_4 : (q₂ : ℝ) ^ 4 < C₂₀₀ ^ 4 * (q₀ : ℝ) ^ (36 / 25 : ℝ) := by
          have h1 := pow_lt_pow_left₀ hq2_rpow hq₂_rpos.le (by decide : 4 ≠ 0)
          rw [mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ (9 / 25 : ℝ)) 4, ← Real.rpow_mul hq₀_rpos.le] at h1
          have hexp : (9 / 25 : ℝ) * (4 : ℕ) = 36 / 25 := by norm_num
          rwa [hexp] at h1
        have hq0_pow : (q₀ : ℝ) ^ (14 / 25 : ℝ) < 2 * C₂₀₀ ^ 4 := by
          have hcomb : (q₀ : ℝ) ^ (14 / 25 : ℝ) * (q₀ : ℝ) ^ (36 / 25 : ℝ) <
              (2 * C₂₀₀ ^ 4) * (q₀ : ℝ) ^ (36 / 25 : ℝ) := by
            have hL : (q₀ : ℝ) ^ (14 / 25 : ℝ) * (q₀ : ℝ) ^ (36 / 25 : ℝ) = (q₀ : ℝ) ^ 2 := by
              rw [← Real.rpow_add hq₀_rpos,
                show (14 / 25 : ℝ) + 36 / 25 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [hL]
            calc (q₀ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ 4 := by exact_mod_cast hq0_sq_lt
              _ < 2 * (C₂₀₀ ^ 4 * (q₀ : ℝ) ^ (36 / 25 : ℝ)) :=
                  mul_lt_mul_of_pos_left hq2_4 (by norm_num)
              _ = (2 * C₂₀₀ ^ 4) * (q₀ : ℝ) ^ (36 / 25 : ℝ) := by ring
          exact lt_of_mul_lt_mul_right hcomb (by positivity)
        have hq0_lt_bd : (q₀ : ℝ) < Q0_bd_r := by
          have h1 := Real.rpow_lt_rpow (by positivity) hq0_pow (by norm_num : (0 : ℝ) < 25 / 14)
          rw [← Real.rpow_mul hq₀_rpos.le,
            show (14 / 25 : ℝ) * (25 / 14 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
          exact lt_of_lt_of_le h1 (le_max_right _ _)
        exact hclose_q0 hq0_lt_bd
      · right
        exact ⟨hg_eq, e0_three_qmax_c2_four_residual_zpc P hq₁_p hq₂_p hq₀_p hpf_d he2_2
          hg_pos hg_dvd_d hg_eq hq0_s hq0_v⟩

private theorem nielBound_mono_zpc {a b : ℕ} (h : a ≤ b) :
    nielBound_zpc a ≤ nielBound_zpc b := by
  unfold nielBound_zpc
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

/-- **0-`Poly` Divergence `b₁ > B₀ ∧ e₁ > B₀` & Complete Closure of `e₂ = 2, c₂ ∈ {1, 2, 3}`**
(plus `c₂ = 4 → ¬(q₀ ∣ P.s * P.v^2) ∧ ¬(q₂ ∣ P.s * P.v^2) ∧ (P.s = 1 ∨ P.s = q₁)`). -/
theorem e0_three_qmax_a2_zero_divergent_and_e2_two_tight_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (B₀ : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        n < B ∨
          (B₀ < (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ ∧
           B₀ < P.m.factorization q₁ ∧
           (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0 ∧
           (2 * P.m.factorization q₁ + 1).Prime ∧
           ((P.m.factorization q₂ = 1 ∧
              (eulerGeneratorCofactor P q₀ = q₂ ∨ eulerGeneratorCofactor P q₀ = q₂ ^ 2)) ∨
            (P.m.factorization q₂ = 2 ∧
              eulerGeneratorCofactor P q₀ = q₂ ^ 4 ∧
              ¬ (q₀ ∣ P.s * P.v ^ 2) ∧ ¬ (q₂ ∣ P.s * P.v ^ 2) ∧ (P.s = 1 ∨ P.s = q₁)))) := by
  obtain ⟨B_master, hB_master⟩ := lock_c_omega_three_e0_three_qmax_master_reduction_abc K hABC
  obtain ⟨B_a2pos, hB_a2pos⟩ := e0_three_qmax_a2_pos_closed_of_effective_abc K hABC
  obtain ⟨N_bez, hN_bez⟩ := e0_three_qmax_a2_zero_b1_bound_zpc (max B₀ 7)
  obtain ⟨Q0_bd, hQ0_bd⟩ := e0_three_qmax_a2_zero_e2_two_tight_zpc K hABC
  set R_bd : ℕ := max (2 * N_bez ^ 6) (Q0_bd ^ 3)
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_bd
  set B_niel : ℕ := nielBound_zpc (max (2 * max B₀ 9 + 12) 42)
  set B_all : ℕ := max B_master (max B_a2pos (max B_rad B_niel)) + 1
  refine ⟨B_all, fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he3 ↦ ?_⟩
  rcases hB_master n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he3 with
    hn_m | ⟨hq2_g, hq2_mod7, he2_le, ha0, hb0, hb1, _⟩
  · left; exact lt_of_lt_of_le hn_m (le_trans (le_max_left _ _) (Nat.le_succ _))
  by_cases ha2_pos : 1 ≤ (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂
  · left
    have hn_a2 := hB_a2pos n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he3 ha2_pos
    exact lt_of_lt_of_le hn_a2
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (Nat.le_succ _)))
  have ha2_0 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0 := by omega
  obtain ⟨_, hprime_e1, c₂, hc2_pos, hc2_le, hg_eq⟩ :=
    e0_three_qmax_a2_zero_not_q1_dvd_g_pure_nat hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he3
      hq2_g hq2_mod7 he2_le ha0 ha2_0 hb1
  have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
    hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd
  dsimp only at hmir
  have hσ1_eq : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ := by
    have h := hmir.2.1; rw [ha2_0, ha0, pow_zero, one_mul, pow_one] at h; exact h
  have hσ2_eq : σ 1 (q₂ ^ (2 * P.m.factorization q₂)) =
      q₁ ^ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ * q₀ := by
    have h := hmir.2.2.1; rw [hb0, pow_one] at h; exact h
  have hclose_rad : radical P.index ≤ R_bd → n < B_all := fun hrad ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P hrad)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (Nat.le_succ _))))
  have hclose_niel : ∀ m : ℕ, m ≤ max (2 * max B₀ 9 + 12) 42 → n < 2 ^ (4 ^ m) → n < B_all :=
    fun m hm hlt ↦
      lt_of_lt_of_le (lt_nielBound_of_le_zpc hlt hm)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (Nat.le_succ _))))
  by_cases he1_le : P.m.factorization q₁ ≤ max B₀ 9
  · left
    obtain ⟨_, hΩ_le, hn_lt⟩ :=
      alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
    have hsum_le : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ max B₀ 9 + 5 := by
      rw [hpf_d,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.sum_singleton]
      omega
    exact hclose_niel (bigOmega P.index + 2) (by omega) hn_lt
  have he1_gt_B0 : B₀ < P.m.factorization q₁ := by omega
  have he1_ge10 : 10 ≤ P.m.factorization q₁ := by omega
  by_cases hb1_le : (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ ≤ max B₀ 7
  · left
    rcases hN_bez n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he3
      hq2_g hq2_mod7 (by omega) hσ1_eq hσ2_eq hb1 hb1_le with hn42 | hrad
    · exact lt_of_lt_of_le (lt_of_lt_of_le hn42 (nielBound_mono_zpc (le_max_right _ _)))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (Nat.le_succ _))))
    · exact hclose_rad (le_trans hrad (le_max_left _ _))
  have hb1_gt_B0 : B₀ < (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ := by omega
  rcases he2_le with he2_1 | he2_2
  · right
    refine ⟨hb1_gt_B0, he1_gt_B0, ha2_0, hprime_e1, Or.inl ⟨he2_1, ?_⟩⟩
    have hc2_12 : c₂ = 1 ∨ c₂ = 2 := by omega
    rcases hc2_12 with rfl | rfl
    · left; rw [hg_eq, pow_one]
    · right; exact hg_eq
  · have hσ2_eq4 : σ 1 (q₂ ^ 4) = q₁ ^ (σ 1 (q₂ ^ 4)).factorization q₁ * q₀ := by
      have h := hσ2_eq; rwa [he2_2] at h
    have hg_q0v_imp : q₀ ∣ P.v → eulerGeneratorCofactor P q₀ = q₀ ^ 2 - q₀ - 1 :=
      (hmir.2.2.2.2.2.2.2 (by omega)).2
    rcases hQ0_bd n hodd hperf P hα1 q₁ q₂ q₀ c₂ hq₁₂ hq₂₀ hpf_d hq₀_m hp_dvd he3 he2_2
      he1_ge10 hσ1_eq hσ2_eq4 hc2_pos (by omega) hg_eq hg_q0v_imp with hrad | hres
    · left; exact hclose_rad (le_trans hrad (le_max_right _ _))
    · right
      exact ⟨hb1_gt_B0, he1_gt_B0, ha2_0, hprime_e1, Or.inr ⟨he2_2, hres⟩⟩

/-! ### Block 5 — Anti-Spoof Filter (`descartesSpoof`) -/

/-- Anti-*spoof* filter certifying Descartes' spoof (`198585576189 = 3²·7²·11²·13²·22021`),
primality of `Φ₇(3) = 1093` and `Φ₇(5) = 19531`, and the `mod 9` invariant powering
`not_minimalJointRadicalException2_and_3`. -/
theorem descartesSpoof_lockC_omega3_zero_poly_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (Nat.Prime 1093 ∧ 1093 = ∑ i ∈ Finset.range 7, 3 ^ i) ∧
    (Nat.Prime 19531 ∧ 19531 = ∑ i ∈ Finset.range 7, 5 ^ i) ∧
    (∀ m : ℕ, (2 ^ (6 * m + 1) + 1) % 9 = 3) := by
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue; norm_num
  have h22021 : ¬ Nat.Prime 22021 := by
    intro hp
    have h61 : 61 ∣ 22021 := ⟨361, by decide⟩
    rcases hp.eq_one_or_self_of_dvd 61 h61 with h | h <;> omega
  exact ⟨⟨hval, h22021, descartesSpoof_true_radical_eq_and_not_perfect.2⟩,
    ⟨by norm_num, by decide⟩,
    ⟨by norm_num, by decide⟩,
    pow2_six_mul_add_one_mod9_zpc⟩

end Strategy.Proofs

end
