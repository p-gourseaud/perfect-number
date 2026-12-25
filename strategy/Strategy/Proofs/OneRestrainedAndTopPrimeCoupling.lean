module

public import Strategy.Proofs.GrandCouplingSmoothnessSelberg
public import Strategy.Proofs.OneRestrainedCompleteAttack
public import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
public import Strategy.Proofs.LockBGeneralDrisJointRadical
public import Strategy.Proofs.TopPrimeSubCubicUnconditionalAndABC
public import Strategy.Proofs.Voie5BakerOchemImpossibilities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Front `1`-Restrained × Top-Prime `P₁(N)` Grand Atlas & Coupling

Cross-front synthesis coupling six Phase 3A modules:
- `GrandCouplingSmoothnessSelberg` (W1)
- `OneRestrainedCompleteAttack` (W3)
- `LockBAlphaFiveCompleteZeroPoly` (W4)
- `LockBGeneralDrisJointRadical` (W5)
- `TopPrimeSubCubicUnconditionalAndABC` (W8)
- `Voie5BakerOchemImpossibilities` (W9)

Delivering five cross-front theorems impossible inside any individual module:
1. **Block 1 (`W3 × W1`)**: 100% unconditional Fermat-`q₀ = 3` Euler-prime sub-polynomial bound
   `(P.p : ℝ) ≤ C * n ^ δ` and unconditional Tier D criterion for `1`-restrained `α = 1` OPNs
   with Euler generator `q₀ = 3`, plus its `JointRadicalBoundStmt` full `P₁(n)` smoothness upgrade.
2. **Block 2 (`W3 × W4 × W5 × W9`)**:
   - Brand-new pure-`ℕ` theorem `one_restrained_alpha_five_no_preimage_dvd_v`: in ANY `1`-restrained
     OPN with `P.α = 5`, ZERO Euler preimages divide `P.v` (`Nat.Coprime (∏ q ∈ S_p, q) P.v`)!
   - W4 × W9 upgrade `lock_b_all_alpha_mod3_eq2_ochem_rao_impossible`: ALL Lock B OPNs (`5 ≤ P.α`)
     with `P.p % 3 = 2` are impossible under Ochem–Rao whenever `K (1 / 96) ≤ 10 ^ 27`.
   - Complete unconditional, `EffectiveABC`, and `JointRadicalBound + EffectiveABC` master
     couplings for `1`-restrained Lock B OPNs.
3. **Block 3 (`W8 × W1`)**: Complete Top-Prime `P₁(N)` sub-cubic regime atlas (unconditional +
   0-`Poly` `EffectiveABC`) and the exact 0-`Poly` residual boundary isolation theorem at `9/29`.
4. **Block 4 (`W1 × W3 × W8`)**: Complete `JointRadicalBoundStmt` master combining universal
   `P₁(m) ≤ A * n ^ δ`, universal `P₁(n) ≤ A * n ^ (1 / 4 + δ)`, and ALL FIVE sufficient regimes
   for full `P₁(n) ≤ A * n ^ δ` smoothness under a single unified non-zero polynomial family.
5. **Block 5**: Pure-`ℕ` anti-spoof & sharpness witness bundle on `descartesSpoof = 198585576189`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Helpers (`_ortp`) -/

private theorem m_pos_ortp {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem factorization_m_eq_half_n_ortp {n q : ℕ} (P : OddPerfectParams n)
    (hq_ne : q ≠ P.p) : n.factorization q = 2 * P.m.factorization q := by
  have hm0 : P.m ≠ 0 := (m_pos_ortp P).ne'
  have hp0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  conv_lhs => rw [P.hn_eq]
  rw [Nat.factorization_mul hp0 (pow_ne_zero 2 hm0), add_apply,
    Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, P.hp_prime.factorization,
    Finsupp.single_eq_of_ne hq_ne, mul_zero, zero_add]

private theorem prime_pow_pred_dvd_div_radical_ortp {m q : ℕ} (hm : 0 < m)
    (hq : q.Prime) (he : 1 ≤ m.factorization q) :
    q ^ (m.factorization q - 1) ∣ m / radical m := by
  set e := m.factorization q
  have hq_mem : q ∈ m.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hm.ne').mpr
      ⟨hq, (hq.dvd_iff_one_le_factorization hm.ne').mpr he⟩
  have hrad_split : radical m = q * ∏ r ∈ m.primeFactors.erase q, r := by
    unfold radical
    exact (Finset.mul_prod_erase m.primeFactors id hq_mem).symm
  have hqe_dvd_m : q ^ e ∣ m :=
    (hq.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl
  have hm_eq : m / radical m * radical m = m :=
    Nat.div_mul_cancel (radical_dvd_self hm.ne').1
  have hqe_split : q ^ e = q * q ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he]
    rw [pow_succ']
  have hmul_dvd : q * q ^ (e - 1) ∣ q * (m / radical m * ∏ r ∈ m.primeFactors.erase q, r) := by
    have hrhs : q * (m / radical m * ∏ r ∈ m.primeFactors.erase q, r) = m := by
      calc q * (m / radical m * ∏ r ∈ m.primeFactors.erase q, r)
          = m / radical m * (q * ∏ r ∈ m.primeFactors.erase q, r) := by ring
        _ = m / radical m * radical m := by rw [← hrad_split]
        _ = m := hm_eq
    rw [← hqe_split, hrhs]
    exact hqe_dvd_m
  have hdvd_prod : q ^ (e - 1) ∣ m / radical m * ∏ r ∈ m.primeFactors.erase q, r :=
    Nat.dvd_of_mul_dvd_mul_left hq.pos hmul_dvd
  have hcop : Nat.Coprime (q ^ (e - 1)) (∏ r ∈ m.primeFactors.erase q, r) := by
    refine Nat.Coprime.pow_left (e - 1) ?_
    refine Nat.Coprime.prod_right fun r hr ↦ ?_
    have hr_ne : r ≠ q := (Finset.mem_erase.mp hr).1
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
    exact (Nat.coprime_primes hq hr_pr).mpr hr_ne.symm
  exact hcop.dvd_of_dvd_mul_right hdvd_prod

private noncomputable def mergePoly_ortp (R₁ R₂ : ℕ)
    (P₁ P₂ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) :
    ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ :=
  fun r ↦ (if r ≤ R₁ then P₁ r else 1) * (if r ≤ R₂ then P₂ r else 1)

private lemma merge_poly_families_ortp
    {R₁ R₂ : ℕ}
    {P₁ P₂ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ}
    (hP₁ : ∀ r, 1 ≤ r → r ≤ R₁ → P₁ r ≠ 0)
    (hP₂ : ∀ r, 1 ≤ r → r ≤ R₂ → P₂ r ≠ 0) :
    (∀ r, 1 ≤ r → r ≤ max R₁ R₂ → mergePoly_ortp R₁ R₂ P₁ P₂ r ≠ 0) ∧
    (∀ {n : ℕ} (P : OddPerfectParams n),
      (∃ (r : ℕ), 1 ≤ r ∧ r ≤ R₁ ∧
        ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
          (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
          MvPolynomial.aeval
            (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
              (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
            (P₁ r) = 0) →
      ∃ (r : ℕ), 1 ≤ r ∧ r ≤ max R₁ R₂ ∧
        ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
          (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
          MvPolynomial.aeval
            (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
              (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
            (mergePoly_ortp R₁ R₂ P₁ P₂ r) = 0) ∧
    (∀ {n : ℕ} (P : OddPerfectParams n),
      (∃ (r : ℕ), 1 ≤ r ∧ r ≤ R₂ ∧
        ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
          (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
          MvPolynomial.aeval
            (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
              (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
            (P₂ r) = 0) →
      ∃ (r : ℕ), 1 ≤ r ∧ r ≤ max R₁ R₂ ∧
        ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
          (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
          MvPolynomial.aeval
            (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
              (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
            (mergePoly_ortp R₁ R₂ P₁ P₂ r) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr1 _
    unfold mergePoly_ortp
    refine mul_ne_zero ?_ ?_
    · split_ifs with h
      · exact hP₁ r hr1 h
      · exact one_ne_zero
    · split_ifs with h
      · exact hP₂ r hr1 h
      · exact one_ne_zero
  · rintro n P ⟨r, hr1, hrR₁, q, hq_inj, hq_mem, hq_ex, hzero⟩
    refine ⟨r, hr1, le_trans hrR₁ (le_max_left R₁ R₂), q, hq_inj, hq_mem, hq_ex, ?_⟩
    unfold mergePoly_ortp
    simp only [map_mul, hrR₁, ↓reduceIte, hzero, zero_mul]
  · rintro n P ⟨r, hr1, hrR₂, q, hq_inj, hq_mem, hq_ex, hzero⟩
    refine ⟨r, hr1, le_trans hrR₂ (le_max_right R₁ R₂), q, hq_inj, hq_mem, hq_ex, ?_⟩
    unfold mergePoly_ortp
    simp only [map_mul, hrR₂, ↓reduceIte, hzero, mul_zero]

private theorem alpha_ge_five_unconditional_bounds_ortp
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) :
    P.p ^ 5 < n ∧ (radical n) ^ 2 < n ∧
    (nthLargestPrimeFactor n 1 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hp5 : 5 ≤ P.p := by
    have := P.hp_prime.two_le
    have := P.hp4
    omega
  have hm_ge2 : 2 ≤ P.m := by
    have hσ_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
      rw [sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
      have h0 : 0 < ∑ i ∈ Finset.range P.α, P.p ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
      omega
    rw [P.hsigma_p] at hσ_gt
    have hpα_ge5 : 5 ≤ P.p ^ P.α :=
      le_trans hp5 (le_self_pow₀ P.hp_prime.one_le (by omega))
    have h2sv_eq : 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) := by ring
    have hsv_ge3 : 3 ≤ P.s * P.v ^ 2 := by omega
    by_contra hlt
    have hm_pos := m_pos_ortp P
    have hm1 : P.m = 1 := by omega
    have hsu1 : P.s * P.u = 1 := by
      have : (P.s * P.u) * P.v = 1 := hm1
      exact Nat.eq_one_of_mul_eq_one_right this
    have hv1 : P.v = 1 := by
      have : (P.s * P.u) * P.v = 1 := hm1
      exact Nat.eq_one_of_mul_eq_one_left this
    have hs1 : P.s = 1 := Nat.eq_one_of_mul_eq_one_right hsu1
    rw [hs1, hv1] at hsv_ge3
    omega
  have hp5_lt_n : P.p ^ 5 < n := by
    have h1 : P.p ^ 5 ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos hα5
    have h4 : 4 ≤ P.m ^ 2 := by nlinarith
    have hp5_pos : 0 < P.p ^ 5 := pow_pos P.hp_prime.pos 5
    conv_rhs => rw [P.hn_eq]
    calc P.p ^ 5 < P.p ^ 5 * 4 := by omega
      _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul h1 h4
  have hrad2 : (radical n) ^ 2 < n :=
    (radical_sq_lt_iff_alpha_one_p_lt_K_sq P).mpr (by omega)
  have hP1_lt : (nthLargestPrimeFactor n 1 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hn_ne : n.primeFactors.Nonempty := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact ⟨P.p, Finset.mem_insert_self _ _⟩
    set r₁ := nthLargestPrimeFactor n 1
    have hr₁_mem : r₁ ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hn_ne
    have hr₁_pow4 : r₁ ^ 4 < n := by
      by_cases hr₁_p : r₁ = P.p
      · rw [hr₁_p]
        have hp4_lt_p5 : P.p ^ 4 < P.p ^ 5 := by
          have hp2 : 2 ≤ P.p := P.hp_prime.two_le
          have h4pos : 0 < P.p ^ 4 := pow_pos P.hp_prime.pos 4
          rw [pow_succ]; nlinarith
        exact lt_trans hp4_lt_p5 hp5_lt_n
      · exact non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hr₁_mem hr₁_p
    have hr₁_r4 : (r₁ : ℝ) ^ (4 : ℝ) < (n : ℝ) := by
      have hc : ((r₁ ^ 4 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hr₁_pow4
      simpa only [Nat.cast_pow, Real.rpow_ofNat] using hc
    have hroot := Real.rpow_lt_rpow (by positivity) hr₁_r4 (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_mul (Nat.cast_nonneg _)] at hroot
    norm_num at hroot
    exact hroot
  exact ⟨hp5_lt_n, hrad2, hP1_lt⟩

/-! ### Block 1 (`W3 × W1`) — Unconditional Fermat-`q₀ = 3` `1`-Restrained Sub-Polynomial Bound -/

/-- **100% UNCONDITIONAL Fermat-`q₀ = 3` `1`-Restrained Euler-Prime Sub-Polynomial Bound (`W3 × W1`)**:
Combining `one_restrained_alpha_one_three_structure` (W3) with `opn_fermat_q0_euler_prime_subpoly_unconditional`
(W1, instantiated at the Fermat prime `q₀ = 3 = 2 ^ 1 + 1`):
for EVERY `δ > 0`, there exists `C > 0` (ZERO conjectures!) such that EVERY `1`-restrained OPN with
`P.α = 1` and Euler generator `q₀ = 3` satisfies simultaneously:
- `(P.p : ℝ) ≤ C * (n : ℝ) ^ δ` (UNCONDITIONAL sub-polynomial Euler prime bound!);
- `2 ≤ e₃`, `P.p % 12 = 1`, `¬ (3 ∣ P.s)`, `¬ (3 ∣ P.v)`, `3 ^ e₃ ∣ P.u`,
  `3 ^ (e₃ - 1) ∣ P.m / radical P.m`, `|M₁^(1)| = 2 * e₃`, and `2 * e₃ + 2 ≤ omega n`. -/
theorem one_restrained_q0_three_euler_prime_subpoly_unconditional (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → IsOneRestrained n → ∀ (P : OddPerfectParams n),
        P.α = 1 → P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        let e₃ := P.m.factorization 3
        (P.p : ℝ) ≤ C * (n : ℝ) ^ δ ∧
        2 ≤ e₃ ∧ P.p % 12 = 1 ∧
        ¬ (3 ∣ P.s) ∧ ¬ (3 ∣ P.v) ∧ 3 ^ e₃ ∣ P.u ∧
        3 ^ (e₃ - 1) ∣ P.m / radical P.m ∧
        (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 2 * e₃ ∧
        2 * e₃ + 2 ≤ omega n := by
  obtain ⟨C, hC_pos, hferm⟩ := opn_fermat_q0_euler_prime_subpoly_unconditional δ hδ
  refine ⟨C, hC_pos, fun n hodd hperf h1 P hα1 hp_dvd ↦ ?_⟩
  obtain ⟨he₃, hp12, h3s, h3v, h3u, _, hM11, homega⟩ :=
    one_restrained_alpha_one_three_structure n P hodd hperf h1 hα1
  have hm_pos : 0 < P.m := m_pos_ortp P
  have h3_mem_m : 3 ∈ P.m.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
      ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
  have hp_sub : (P.p : ℝ) ≤ C * (n : ℝ) ^ δ :=
    hferm n hodd hperf P hα1 3 h3_mem_m hp_dvd 1 (by decide)
  have h3_dvd_K : 3 ^ (P.m.factorization 3 - 1) ∣ P.m / radical P.m :=
    prime_pow_pred_dvd_div_radical_ortp hm_pos Nat.prime_three (by omega)
  exact ⟨hp_sub, he₃, hp12, h3s, h3v, h3u, h3_dvd_K, hM11, homega⟩

/-- **100% UNCONDITIONAL Tier D Criterion for `1`-Restrained `α = 1, q₀ = 3` OPNs (`W3 × W1`)**:
for every `δ > 0`, there exists `C > 0` (ZERO conjectures!) such that for every `1`-restrained OPN
with `P.α = 1` and `P.p ∣ σ 1 (3 ^ (2 * e₃))`, whenever `3 ^ (e₃ - 1) ≥ B * n ^ (γ + δ / 2)`
(`B > 0`), we obtain `(radical n : ℝ) ≤ (Real.sqrt C / B) * (n : ℝ) ^ (1 / 2 - γ)`! -/
theorem one_restrained_q0_three_unconditional_tier_D (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → IsOneRestrained n → ∀ (P : OddPerfectParams n),
        P.α = 1 → P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ δ ∧
        ∀ (B γ : ℝ), 0 < B →
          B * (n : ℝ) ^ (γ + δ / 2) ≤ (3 : ℝ) ^ (P.m.factorization 3 - 1) →
          (radical n : ℝ) ≤ (Real.sqrt C / B) * (n : ℝ) ^ (1 / 2 - γ) := by
  obtain ⟨C, hC_pos, hmain⟩ := one_restrained_q0_three_euler_prime_subpoly_unconditional δ hδ
  refine ⟨C, hC_pos, fun n hodd hperf h1 P hα1 hp_dvd ↦ ?_⟩
  obtain ⟨hp_sub, _, _, _, _, _, h3_dvd_K, _, _⟩ := hmain n hodd hperf h1 P hα1 hp_dvd
  refine ⟨hp_sub, fun B γ hB h3_lb ↦ ?_⟩
  have hm_pos : 0 < P.m := m_pos_ortp P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  have hK_pos : 0 < P.m / radical P.m := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have h3_le_K : (3 : ℝ) ^ (P.m.factorization 3 - 1) ≤ ((P.m / radical P.m : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hK_pos h3_dvd_K
  exact opn_tier_D_of_P1_subpoly_and_K_rpow P hα1 hC_pos hB hp_sub (le_trans h3_lb h3_le_K)

/-- **`JointRadicalBoundStmt` Upgrade for `1`-Restrained `α = 1, q₀ = 3` OPNs (`W3 × W1`)**:
combines full smoothness `(nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ` (from W1's
`opn_fermat_q0_P1_subpoly_of_joint_radical` at `q₀ = 3 = 2 ^ 1 + 1`) with W3's exact `3`-adic
structure and the Tier D radical bound `(radical n : ℝ) ≤ (Real.sqrt A / B) * n ^ (1 / 2 - γ)`. -/
theorem one_restrained_q0_three_jrb_smoothness_and_tier_D
    (hJ : JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → IsOneRestrained n → ∀ (P : OddPerfectParams n),
        P.α = 1 → P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        ((nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ ∧
          (P.p : ℝ) ≤ A * (n : ℝ) ^ δ ∧
          ∀ (B γ : ℝ), 0 < B →
            B * (n : ℝ) ^ (γ + δ / 2) ≤ (3 : ℝ) ^ (P.m.factorization 3 - 1) →
            (radical n : ℝ) ≤ (Real.sqrt A / B) * (n : ℝ) ^ (1 / 2 - γ)) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  obtain ⟨Rmax, Poly, A, hPoly_ne, hA_pos, hferm_jrb⟩ :=
    opn_fermat_q0_P1_subpoly_of_joint_radical hJ δ hδ
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf h1 P hα1 hp_dvd ↦ ?_⟩
  obtain ⟨he₃, _, _, _, _, _, _, _⟩ :=
    one_restrained_alpha_one_three_structure n P hodd hperf h1 hα1
  have hm_pos : 0 < P.m := m_pos_ortp P
  have h3_mem_m : 3 ∈ P.m.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
      ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
  rcases hferm_jrb n hodd hperf P hα1 3 h3_mem_m hp_dvd 1 (by decide) with hP1_le | hpoly
  · left
    have hp_mem_n : P.p ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact Finset.mem_insert_self _ _
    have hp_le_P1 : (P.p : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) :=
      Nat.cast_le.mpr (le_nthLargestPrimeFactor_one_of_mem hp_mem_n)
    have hp_le : (P.p : ℝ) ≤ A * (n : ℝ) ^ δ := le_trans hp_le_P1 hP1_le
    refine ⟨hP1_le, hp_le, fun B γ hB h3_lb ↦ ?_⟩
    have h3_dvd_K : 3 ^ (P.m.factorization 3 - 1) ∣ P.m / radical P.m :=
      prime_pow_pred_dvd_div_radical_ortp hm_pos Nat.prime_three (by omega)
    obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
    have hK_pos : 0 < P.m / radical P.m := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
    have h3_le_K : (3 : ℝ) ^ (P.m.factorization 3 - 1) ≤ ((P.m / radical P.m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hK_pos h3_dvd_K
    exact opn_tier_D_of_P1_subpoly_and_K_rpow P hα1 hA_pos hB hp_le (le_trans h3_lb h3_le_K)
  · exact Or.inr hpoly

/-! ### Block 2 (`W3 × W4 × W5 × W9`) — `1`-Restrained Lock B Structural & Conditional Coupling -/

/-- **BRAND-NEW PURE-`ℕ` UNCONDITIONAL THEOREM (`W3 × W4`)**:
In ANY `1`-restrained odd perfect number with `P.α = 5` (without even assuming Lock B `m < p^α`!):
1. **ZERO Euler preimages divide `P.v`**: `∀ q ∈ eulerPreimages P, ¬ (q ∣ P.v)`!
   (Proof: `q = 3` is excluded by W3 `one_restrained_three_not_dvd_v` since `¬ (9 ∣ 5 + 1)`;
   every `q ≠ 3` has `P.m.factorization q = 1` by `1`-restraint and is excluded by W4
   `alpha_five_e1_preimage_not_dvd_v`!)
2. Consequently `Nat.Coprime (∏ q ∈ eulerPreimages P, q) P.v`;
3. `P.p % 12 = 1`, `13 ≤ P.p`, `3 ∣ P.s`, `3 ∣ P.u`, `¬ (3 ∣ P.v)`,
   `Squarefree P.v`, `Nat.Coprime P.s P.v`, `Squarefree (P.s * P.v)`;
4. Every preimage `q ∈ eulerPreimages P` with `q ≠ 3` splits cleanly between `P.s` and `P.u`:
   `P.m.factorization q = 1 ∧ ((q ∣ P.s ∧ ¬ (q ∣ P.u)) ∨ (q ∣ P.u ∧ ¬ (q ∣ P.s)))`. -/
theorem one_restrained_alpha_five_no_preimage_dvd_v
    (n : ℕ) (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) (hα5 : P.α = 5) :
    (∀ q ∈ eulerPreimages P, ¬ (q ∣ P.v)) ∧
    Nat.Coprime (∏ q ∈ eulerPreimages P, q) P.v ∧
    P.p % 12 = 1 ∧ 13 ≤ P.p ∧
    3 ∣ P.s ∧ 3 ∣ P.u ∧ ¬ (3 ∣ P.v) ∧
    Squarefree P.v ∧ Nat.Coprime P.s P.v ∧ Squarefree (P.s * P.v) ∧
    (∀ q ∈ eulerPreimages P, q ≠ 3 →
      P.m.factorization q = 1 ∧
      ((q ∣ P.s ∧ ¬ (q ∣ P.u)) ∨ (q ∣ P.u ∧ ¬ (q ∣ P.s)))) := by
  have h9 : ¬ (9 ∣ P.α + 1) := by omega
  have h3_dvd_α1 : 3 ∣ P.α + 1 := by omega
  obtain ⟨_, hp12, hp13, h3u, _, _, _, _, _, _, _⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1
  obtain ⟨_, h3v, hsf_v, hcop_sv, hsf_sv, _, _, _, h3α, _, _, _⟩ :=
    one_restrained_three_not_dvd_v n P hodd hperf h1 h9
  have h3s : 3 ∣ P.s := (h3α h3_dvd_α1).2
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  have hq_e1 : ∀ q ∈ eulerPreimages P, q ≠ 3 → P.m.factorization q = 1 := by
    intro q hq hq3
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hqn : q ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact Finset.mem_insert_of_mem hqm
    have hqp : q ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hqm)
    have hv_n : n.factorization q = 2 := hrest_eq2 q hqn hqp hq3
    have hv_eq : n.factorization q = 2 * P.m.factorization q :=
      factorization_m_eq_half_n_ortp P hqp
    omega
  have hno_dvd : ∀ q ∈ eulerPreimages P, ¬ (q ∣ P.v) := by
    intro q hq
    by_cases hq3 : q = 3
    · exact hq3 ▸ h3v
    · exact alpha_five_e1_preimage_not_dvd_v hodd P hα5 hq (hq_e1 q hq hq3)
  have hcop_prod : Nat.Coprime (∏ q ∈ eulerPreimages P, q) P.v := by
    refine Nat.Coprime.prod_left fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact hq_pr.coprime_iff_not_dvd.mpr (hno_dvd q hq)
  have hsplit : ∀ q ∈ eulerPreimages P, q ≠ 3 →
      P.m.factorization q = 1 ∧
      ((q ∣ P.s ∧ ¬ (q ∣ P.u)) ∨ (q ∣ P.u ∧ ¬ (q ∣ P.s))) := by
    intro q hq hq3
    have he1 : P.m.factorization q = 1 := hq_e1 q hq hq3
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hqv0 : P.v.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (hno_dvd q hq)
    have hsum : P.s.factorization q + P.u.factorization q + P.v.factorization q = 1 := by
      change (P.s * P.u * P.v).factorization q = 1 at he1
      rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at he1
      exact he1
    refine ⟨he1, ?_⟩
    by_cases hqs : P.s.factorization q = 1
    · left
      have hqu0 : P.u.factorization q = 0 := by omega
      exact ⟨(hq_pr.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega),
        fun h ↦ by have := (hq_pr.dvd_iff_one_le_factorization P.hu_pos.ne').mp h; omega⟩
    · right
      have hqs0 : P.s.factorization q = 0 := by omega
      have hqu1 : P.u.factorization q = 1 := by omega
      exact ⟨(hq_pr.dvd_iff_one_le_factorization P.hu_pos.ne').mpr (by omega),
        fun h ↦ by have := (hq_pr.dvd_iff_one_le_factorization P.hs_pos.ne').mp h; omega⟩
  exact ⟨hno_dvd, hcop_prod, hp12, hp13, h3s, h3u, h3v, hsf_v, hcop_sv, hsf_sv, hsplit⟩

/-- **Cross-Front `W4 × W9` Upgrade**: ALL Lock B OPNs (`5 ≤ P.α ∧ P.m < P.p ^ P.α`) with
`P.p % 3 = 2` are IMPOSSIBLE under `EffectiveABC` + Ochem–Rao (`10^2200`) whenever
`K (1 / 96) ≤ 10 ^ 27` (`79 * 27 = 2133 ≤ 2200`), upgrading W9's `9 ≤ α, K(1/96) ≤ 10^1` row! -/
theorem lock_b_all_alpha_mod3_eq2_ochem_rao_impossible
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hOR : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) (hp32 : P.p % 3 = 2)
    (hK_le : K (1 / 96) ≤ (10 : ℝ) ^ 27) : False := by
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr (hOR n hodd hperf).1
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hn_lt : (n : ℝ) < K (1 / 96) ^ 79 :=
    (lock_b_all_alpha_mod3_eq2_closed_of_effective_abc K hABC P hα5 hm_lt hp32).2
  have hpow_le : K (1 / 96) ^ 79 ≤ (10 : ℝ) ^ 2200 := by
    calc K (1 / 96) ^ 79 ≤ ((10 : ℝ) ^ 27) ^ 79 := pow_le_pow_left₀ hK96_pos.le hK_le 79
      _ = (10 : ℝ) ^ (27 * 79) := by rw [← pow_mul]
      _ ≤ (10 : ℝ) ^ 2200 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact not_lt_of_ge hpow_le (lt_trans hn_gt hn_lt)

/-- **Unconditional `1`-Restrained Lock B Structural Bundle (`W3 × W4`)**:
for EVERY `1`-restrained Lock B OPN (`5 ≤ P.α ∧ P.m < P.p ^ P.α`), unconditionally:
- `P.p % 12 = 1 ∧ 13 ≤ P.p` (NO `p % 3 = 2` exists even without `EffectiveABC`!);
- `2 ≤ e₃ ∧ 3 ∣ P.u ∧ 9 ∣ P.index ∧ 3 * omega n ≤ 8 * e₃ + 4 * P.α + 5`;
- at `P.α = 5`: `∀ q ∈ eulerPreimages P, ¬ (q ∣ P.v)` and `Nat.Coprime (∏ q ∈ eulerPreimages P, q) P.v`;
- under Ochem–Zelinsky (`23 * 10 ^ 9 ≤ n.factorization 3`): `(10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ)`. -/
theorem one_restrained_lock_b_unconditional_structure
    (n : ℕ) (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) (_hα5 : 5 ≤ P.α) (_hm_lt : P.m < P.p ^ P.α) :
    let e₃ := P.m.factorization 3
    P.p % 12 = 1 ∧ 13 ≤ P.p ∧
    2 ≤ e₃ ∧ 3 ∣ P.u ∧ 9 ∣ P.index ∧
    3 * omega n ≤ 8 * e₃ + 4 * P.α + 5 ∧
    (P.α = 5 → (∀ q ∈ eulerPreimages P, ¬ (q ∣ P.v)) ∧
      Nat.Coprime (∏ q ∈ eulerPreimages P, q) P.v) ∧
    (23 * 10 ^ 9 ≤ n.factorization 3 → (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ)) := by
  intro e₃
  obtain ⟨he₃, hp12, hp13, h3u, h9idx, _, _, _, _, _, _⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1
  have hpinch := (one_restrained_omega_pinch_unconditional n P hodd hperf h1).1
  have hoz := (one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1).2.2
  refine ⟨hp12, hp13, he₃, h3u, h9idx, hpinch, fun hα5_eq ↦ ?_, fun hv3 ↦ (hoz hv3).1⟩
  have h5 := one_restrained_alpha_five_no_preimage_dvd_v n P hodd hperf h1 hα5_eq
  exact ⟨h5.1, h5.2.1⟩

/-- **`EffectiveABC` `1`-Restrained Lock B Coupling (`W3 × W4 × W9`)**:
combines W3's Lock B `3`-adic `abc` bound and all-`α` bounded-`v₃` finiteness, W4's 0-`Poly`
`ResLockBAlpha5` master + `one_restrained_alpha_five_no_preimage_dvd_v`, and W4 × W9's
Ochem–Rao `p % 3 = 2` impossibility upgrade. -/
theorem one_restrained_lock_b_effective_abc_coupling
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
      5 ≤ P.α → P.m < P.p ^ P.α →
      (3 : ℝ) ^ (97 * (P.m.factorization 3 - 1)) <
        (2 : ℝ) ^ 97 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98)) ∧
    (∀ V : ℕ,
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧ n.factorization 3 ≤ V}.Finite) ∧
    (∀ (a b R S n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
      ResLockBAlpha5 a b R S n P → K (1 / 96) ^ 209 ≤ (n : ℝ) →
      P.p % 12 = 1 ∧ 4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5 ∧
      (∀ q ∈ eulerPreimages P,
        eulerPreimageOrderQuot P q = 1 ∧ eulerPreimageLiftVal P q = 0 ∧ ¬ (q ∣ P.v)) ∧
      1 ≤ (eulerPreimagesSqfreeS P).card) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n →
        5 ≤ P.α → P.m < P.p ^ P.α → P.p % 3 = 2 → K (1 / 96) ≤ (10 : ℝ) ^ 27 → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n P hodd hperf h1 hα5 hm_lt
    exact (one_restrained_lock_b_abc_bound K hABC P hodd hperf h1 hα5 hm_lt).2
  · intro V
    exact one_restrained_bounded_v3_all_alpha_finite_of_effective_abc K hABC V
  · intro a b R S n P hodd hperf h1 hB hn209
    obtain ⟨hp12, hcard4, hcard5, hall_q, hS1, _⟩ :=
      resLockBAlpha5_complete_zero_poly_master K hABC hodd hB hn209
    have hno_v := (one_restrained_alpha_five_no_preimage_dvd_v n P hodd hperf h1 hB.hα5).1
    refine ⟨hp12, hcard4, hcard5, fun q hq ↦ ?_, hS1⟩
    exact ⟨(hall_q q hq).1, (hall_q q hq).2.1, hno_v q hq⟩
  · intro hOR n P hodd hperf hα5 hm_lt hp32 hK_le
    exact lock_b_all_alpha_mod3_eq2_ochem_rao_impossible K hABC hOR hodd hperf P hα5 hm_lt hp32 hK_le

/-- **Master `1`-Restrained Lock B Coupling (`W3 × W4 × W5 × W1`)**:
Under `JointRadicalBoundStmt` + `EffectiveABCConjectureStmt K`, for every `K₀ : ℕ` and `δ > 0`,
there exist a SINGLE fixed non-zero polynomial family `(Rmax, Poly)`, threshold `B : ℕ`, and
constant `A > 0` such that every `1`-restrained Lock B OPN (`5 ≤ P.α ∧ P.m < P.p ^ P.α`) with
`B ≤ n`, off `Poly r = 0`, satisfies ALL of:
1. Unconditional `1`-restrained Lock B structure (`P.p % 12 = 1`, `3 ∣ P.u`, `9 ∣ P.index`,
   `2 ≤ e₃`, `3 * omega n ≤ 8 * e₃ + 4 * P.α + 5`, and `P.α = 5 → ∀ q ∈ S_p, ¬(q ∣ P.v)`);
2. W3's `EffectiveABC` `3`-adic Lock B bound;
3. W5's uniform Dris escape (`K₀ < P.α`, `K₀ < |S_1^s|`, `K₀ < omega P.s`,
   `∀ q ∈ S_1^s, v_p(σ(q^2)) < P.α / max (2 * K₀) 200`);
4. W1's smoothness bounds (`P.v ≤ A * n^δ`, `∀ r ∈ P.m.primeFactors, r ≤ A * n^δ`,
   and `P.p ≤ A * n^(1 / (3 * P.α) + δ)`). -/
theorem one_restrained_lock_b_master_coupling
    (hJ : JointRadicalBoundStmt) (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (K₀ : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B : ℕ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → IsOneRestrained n → B ≤ n →
        ∀ (P : OddPerfectParams n), 5 ≤ P.α → P.m < P.p ^ P.α →
        (P.p % 12 = 1 ∧ 13 ≤ P.p ∧ 2 ≤ P.m.factorization 3 ∧ 3 ∣ P.u ∧ 9 ∣ P.index ∧
          3 * omega n ≤ 8 * P.m.factorization 3 + 4 * P.α + 5 ∧
          (P.α = 5 → (∀ q ∈ eulerPreimages P, ¬ (q ∣ P.v)) ∧
            Nat.Coprime (∏ q ∈ eulerPreimages P, q) P.v) ∧
          (3 : ℝ) ^ (97 * (P.m.factorization 3 - 1)) <
            (2 : ℝ) ^ 97 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) ∧
          K₀ < P.α ∧
          K₀ < (eulerPreimagesSqfreeS P).card ∧
          K₀ < omega P.s ∧
          (∀ q ∈ eulerPreimagesSqfreeS P,
            ((σ 1 (q ^ 2)).factorization P.p : ℝ) <
              (P.α : ℝ) / ((max (2 * K₀) 200 : ℕ) : ℝ)) ∧
          (P.v : ℝ) ≤ A * (n : ℝ) ^ δ ∧
          (∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
          (P.p : ℝ) ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ)) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  obtain ⟨R₁, P₁, B, hP₁_ne, hdris⟩ :=
    lock_b_dris_uniform_escape_of_joint_radical hJ K hABC K₀
  obtain ⟨R₂, P₂, A₂, hP₂_ne, hA₂_pos, hvm⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ δ hδ
  obtain ⟨R₃, P₃, A₃, hP₃_ne, hA₃_pos, hα5_p⟩ :=
    opn_alpha_ge_five_euler_prime_bound_of_joint_radical hJ δ hδ
  obtain ⟨hP12_ne, hP12_l, hP12_r⟩ := merge_poly_families_ortp hP₁_ne hP₂_ne
  obtain ⟨hP123_ne, hP123_l, hP123_r⟩ := merge_poly_families_ortp hP12_ne hP₃_ne
  set Rmax := max (max R₁ R₂) R₃
  let Poly := mergePoly_ortp (max R₁ R₂) R₃ (mergePoly_ortp R₁ R₂ P₁ P₂) P₃
  set A : ℝ := max A₂ A₃
  have hA_pos : 0 < A := lt_of_lt_of_le hA₂_pos (le_max_left A₂ A₃)
  refine ⟨Rmax, Poly, B, A, hP123_ne, hA_pos, fun n hodd hperf h1 hBn P hα5 hm_lt ↦ ?_⟩
  refine or_iff_not_imp_right.mpr fun hno_poly ↦ ?_
  have hno₁ := fun h ↦ hno_poly (hP123_l P (hP12_l P h))
  have hno₂ := fun h ↦ hno_poly (hP123_l P (hP12_r P h))
  have hno₃ := fun h ↦ hno_poly (hP123_r P h)
  obtain ⟨hp12, hp13, he₃, h3u, h9idx, hpinch, hα5_nov, _⟩ :=
    one_restrained_lock_b_unconditional_structure n P hodd hperf h1 hα5 hm_lt
  have habc_3 := (one_restrained_lock_b_abc_bound K hABC P hodd hperf h1 hα5 hm_lt).2
  obtain ⟨hKα, hKS1, hKωs, hvq_lt⟩ := (hdris n hodd hperf hBn P hα5 hm_lt).resolve_right hno₁
  obtain ⟨hv_le, hm_le⟩ := (hvm n hodd hperf P).resolve_right hno₂
  obtain ⟨hp_le, _⟩ := (hα5_p n hodd hperf P hα5).resolve_right hno₃
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨hp12, hp13, he₃, h3u, h9idx, hpinch, hα5_nov, habc_3, hKα, hKS1, hKωs, hvq_lt, ?_, ?_, ?_⟩
  · exact hv_le.trans (mul_le_mul_of_nonneg_right (le_max_left A₂ A₃) (Real.rpow_nonneg hn_nn _))
  · intro r hr
    exact (hm_le r hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left A₂ A₃) (Real.rpow_nonneg hn_nn _))
  · exact hp_le.trans (mul_le_mul_of_nonneg_right (le_max_right A₂ A₃) (Real.rpow_nonneg hn_nn _))

/-! ### Block 3 (`W8 × W1`) — Complete Top-Prime `P₁(N)` Sub-Cubic Regime Atlas & Residual Isolation -/

/-- **Unconditional Top-Prime `P₁(N)` Sub-Cubic Atlas (ZERO conjectures!)**:
1. **Regime A (`5 ≤ P.α`)**: `P.p ^ 5 < n`, `(radical n) ^ 2 < n`, and
   `(nthLargestPrimeFactor n 1 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ)`;
2. **Regime B (`P.α = 1, q₀ % 3 = 2`)**:
   - `e₀ = 1 → P.p ^ 13 < 6561 * n ^ 4` (`4 / 13 < 1 / 3`);
   - `3 ≤ e₀ ∨ (e₀ = 2 ∧ 1 ≤ v_{q₀}((P.p + 1) / 2)) → (radical n) ^ 2 < n` (Exact Tier C!);
3. **Regime C (Fermat `q₀ = 2 ^ s + 1`)**: `∀ δ > 0, ∃ C > 0, (P.p : ℝ) ≤ C * n ^ δ`. -/
theorem top_prime_sub_cubic_unconditional_atlas :
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α →
      P.p ^ 5 < n ∧ (radical n) ^ 2 < n ∧
      (nthLargestPrimeFactor n 1 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ)) ∧
    (∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
      (P.m.factorization q₀ = 1 → P.p ^ 13 < 6561 * n ^ 4) ∧
      (3 ≤ P.m.factorization q₀ ∨
        (P.m.factorization q₀ = 2 ∧ 1 ≤ ((P.p + 1) / 2).factorization q₀) →
        (radical n) ^ 2 < n)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ s : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ - 1 = 2 ^ s →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hodd hperf P hα5
    exact alpha_ge_five_unconditional_bounds_ortp hodd hperf P hα5
  · intro n q₀ hodd hperf P hα1 hq₀_m hp_dvd hmod2
    refine ⟨fun he1 ↦ alpha_one_e1_q0_mod3_eq2_four_thirteenths hodd hperf P hα1 hq₀_m he1 hp_dvd hmod2,
      fun hcond ↦ ?_⟩
    have hrad := alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀_m hp_dvd hmod2
    rcases hcond with he3 | ⟨he2, hf1⟩
    · exact hrad.2.1 he3
    · exact (hrad.2.2.1 he2).2.1 hf1
  · intro δ hδ
    obtain ⟨C, hC_pos, hferm⟩ := opn_fermat_q0_euler_prime_subpoly_unconditional δ hδ
    exact ⟨C, hC_pos, fun n q₀ s hodd hperf P hα1 hq₀_m hp_dvd hs ↦
      hferm n hodd hperf P hα1 q₀ hq₀_m hp_dvd s hs⟩

/-- **Complete Top-Prime `P₁(N)` Sub-Cubic Regime Atlas (Unconditional + 0-`Poly` `EffectiveABC`)**:
Synthesizes EVERY unconditional and 0-`Poly` `EffectiveABC` sub-cubic bound across ALL OPNs,
strictly respecting Oracle 1's Pell adversary guardrail (`< 1 / 4` exponents `2/9 + O(ε)` and
`1/6 + δ` apply strictly to the Euler prime `P.p`, never `P₁(n)`!):
- **Regimes A–C (Unconditional)**: `5 ≤ P.α` (`p^5 < n`, `rad^2 < n`, `P₁ < n^(1/4)`),
  `α = 1, q₀ % 3 = 2` (`e₀ = 1 ⇒ 4/13`, `e₀ ≥ 3 ∨ (e₀ = 2 ∧ f ≥ 1) ⇒ rad^2 < n`),
  and Fermat `q₀ = 2^s + 1` (`P.p ≤ C * n^δ`).
- **Regime D (0-`Poly` `EffectiveABC`)**:
  1. Uniform ALL `q₀`, `3 ≤ e₀`: `P₁(n) ≤ C * n ^ (9 / 29)`;
  2. Uniform ALL `q₀ % 3 = 2`, `e₀ = 2`: `P₁(n) ≤ C' * n ^ (47 / 157)`;
  3. Uniform ALL `q₀ % 3 = 2`, ALL `e₀ ≥ 1`: `P₁(n) ≤ C8 * n ^ (8 / 25)`;
  4. `q₀ = 7` (ALL `e₀ ≥ 1`): `P.p ^ 10 < C7 * n ^ 3` (`3 / 10`);
  5. Fixed `q₀ ≤ Q₀`, `0 < ε < 1`: `P.p` and `P₁(n)` `< C * n ^ ((1 + ε) / (4 + 2 * ε))`, and for
     `q₀ % 3 = 2` strictly Euler prime `P.p < C' * n ^ ((2 + 2 * ε) / (9 + 5 * ε))`;
  6. Fixed prime `q₀` (`q₀ % 3 = 2`), `0 < δ < 1`: strictly Euler prime `P.p ^ (6 - δ) < C * n`. -/
theorem top_prime_sub_cubic_effective_abc_and_unconditional_atlas
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    -- Regimes A–C (Unconditional):
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α →
      P.p ^ 5 < n ∧ (radical n) ^ 2 < n ∧
      (nthLargestPrimeFactor n 1 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ)) ∧
    (∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
      (P.m.factorization q₀ = 1 → P.p ^ 13 < 6561 * n ^ 4) ∧
      (3 ≤ P.m.factorization q₀ ∨
        (P.m.factorization q₀ = 2 ∧ 1 ≤ ((P.p + 1) / 2).factorization q₀) →
        (radical n) ^ 2 < n)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ s : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ - 1 = 2 ^ s →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ δ) ∧
    -- Regime D (0-`Poly` `EffectiveABC`):
    (∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      3 ≤ P.m.factorization q₀ →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ)) ∧
    (∃ C' : ℝ, 0 < C' ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      q₀ % 3 = 2 → P.m.factorization q₀ = 2 →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C' * (n : ℝ) ^ (47 / 157 : ℝ)) ∧
    (∃ C8 : ℝ, 0 < C8 ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      q₀ % 3 = 2 →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C8 * (n : ℝ) ^ (8 / 25 : ℝ)) ∧
    (∃ C7 : ℕ, 0 < C7 ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → 7 ∈ P.m.primeFactors →
      P.p ∣ σ 1 (7 ^ (2 * P.m.factorization 7)) →
      P.p ^ 10 < C7 * n ^ 3) ∧
    (∀ (Q₀ : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
      (∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        q₀ ≤ Q₀ →
        (P.p : ℝ) < C * (n : ℝ) ^ ((1 + ε) / (4 + 2 * ε)) ∧
        (nthLargestPrimeFactor n 1 : ℝ) < C * (n : ℝ) ^ ((1 + ε) / (4 + 2 * ε))) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        q₀ ≤ Q₀ → q₀ % 3 = 2 →
        (P.p : ℝ) < C' * (n : ℝ) ^ ((2 + 2 * ε) / (9 + 5 * ε)))) ∧
    (∀ (q₀ : ℕ), q₀.Prime → q₀ % 3 = 2 → ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        (P.p : ℝ) ^ (6 - δ) < C * (n : ℝ)) := by
  obtain ⟨hA, hB, hC⟩ := top_prime_sub_cubic_unconditional_atlas
  obtain ⟨hD1, hD2, _, hD3⟩ := abc_uniform_global_rupture_e_ge_three_and_mod3_eq2 K hABC
  have hD4 := pell7_breaks_one_third_three_tenths_of_effective_abc K hABC
  exact ⟨hA, hB, hC, hD1, hD2, hD3, hD4,
    fun Q₀ ε hε hε1 ↦ abc_fixed_q0_breaks_to_quarter_and_mod3_euler_prime K hABC Q₀ ε hε hε1,
    fun q₀ hq₀ hmod δ hδ hδ1 ↦ abc_fixed_q0_mod3_eq2_euler_prime_sixth K hABC q₀ hq₀ hmod δ hδ hδ1⟩

/-- **Exact 0-`Poly` Residual Boundary Isolation Theorem (`9 / 29 < 1 / 3`)**:
Under `EffectiveABCConjectureStmt K` ALONE (ZERO `Poly = 0`!), for EVERY cutoff `Q₀ : ℕ`
(in particular `Q₀ = 7`), there exists `C > 0` such that EVERY odd perfect number `n` satisfies:
- **EITHER** the uniform sub-cubic bound `(nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29)`
  (subsuming `1/5`, `1/4`, `47/157`, `3/10`, `4/13`, and `9/29`),
- **OR** `n` lies in the razor-thin residual locus:
  `nthLargestPrimeFactor n 1 = P.p ∧ P.α = 1 ∧ (eulerPreimages P).Nonempty` AND EVERY Euler
  generator `q₀ ∈ eulerPreimages P` satisfies:
  `Q₀ < q₀ ∧ q₀ % 3 = 1 ∧ q₀ ≠ 7 ∧ (∀ s : ℕ, q₀ - 1 ≠ 2 ^ s) ∧ (e_{q₀} = 1 ∨ e_{q₀} = 2)`! -/
theorem top_prime_sub_cubic_zero_poly_residual_isolation
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (Q₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) ∨
        (nthLargestPrimeFactor n 1 = P.p ∧
          P.α = 1 ∧
          (eulerPreimages P).Nonempty ∧
          ∀ q₀ ∈ eulerPreimages P,
            Q₀ < q₀ ∧ q₀ % 3 = 1 ∧ q₀ ≠ 7 ∧
            (∀ s : ℕ, q₀ - 1 ≠ 2 ^ s) ∧
            (P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2)) := by
  obtain ⟨C_ferm, _hC_ferm_pos, hferm⟩ :=
    opn_fermat_q0_euler_prime_subpoly_unconditional (1 / 4) (by norm_num)
  obtain ⟨⟨C_e3, _hC_e3_pos, he3_bd⟩, ⟨C_m2e2, _hC_m2e2_pos, hm2e2_bd⟩, _, _⟩ :=
    abc_uniform_global_rupture_e_ge_three_and_mod3_eq2 K hABC
  obtain ⟨⟨C_Q, _hC_Q_pos, hQ_bd⟩, _⟩ :=
    abc_fixed_q0_breaks_to_quarter_and_mod3_euler_prime K hABC (max Q₀ 7) (1 / 2)
      (by norm_num) (by norm_num)
  set C : ℝ := max 2 (max C_ferm (max C_e3 (max C_m2e2 C_Q)))
  have h2_le_C : (2 : ℝ) ≤ C := le_max_left _ _
  have h1_le_C : (1 : ℝ) ≤ C := by linarith
  have hC_pos : 0 < C := by linarith
  have hCferm_le : C_ferm ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCe3_le : C_e3 ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCm2e2_le : C_m2e2 ≤ C :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hCQ_le : C_Q ≤ C :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨C, hC_pos, fun n hodd hperf P ↦ ?_⟩
  refine or_iff_not_imp_left.mpr fun hnot_le ↦ ?_
  have hgt : C * (n : ℝ) ^ (9 / 29 : ℝ) < (nthLargestPrimeFactor n 1 : ℝ) := lt_of_not_ge hnot_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hperf.2
  have hrpow_nn : ∀ e : ℝ, (0 : ℝ) ≤ (n : ℝ) ^ e := fun e ↦ Real.rpow_nonneg hn_pos.le e
  have hr1_eq_p : nthLargestPrimeFactor n 1 = P.p := by
    by_contra hne
    have hn_ne : n.primeFactors.Nonempty := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact ⟨P.p, Finset.mem_insert_self _ _⟩
    have hr1_mem := nthLargestPrimeFactor_one_mem_primeFactors hn_ne
    have hpow4 : (nthLargestPrimeFactor n 1) ^ 4 < n :=
      non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hr1_mem hne
    have hr4 : (nthLargestPrimeFactor n 1 : ℝ) ^ (4 : ℝ) < (n : ℝ) := by
      have hc : (((nthLargestPrimeFactor n 1) ^ 4 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hpow4
      simpa only [Nat.cast_pow, Real.rpow_ofNat] using hc
    have hlt_q : (nthLargestPrimeFactor n 1 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_lt_rpow (by positivity) hr4 (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_mul (Nat.cast_nonneg _)] at h
      norm_num at h
      exact h
    have hle_C : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) := by
      calc (nthLargestPrimeFactor n 1 : ℝ) ≤ 1 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [one_mul]; exact hlt_q.le
        _ ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) :=
            mul_le_mul h1_le_C
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
              (hrpow_nn _) hC_pos.le
    exact not_lt_of_ge hle_C hgt
  have hα1 : P.α = 1 := by
    by_contra hne1
    have hα5 : 5 ≤ P.α := by have := P.hα4; omega
    have hlt_q := (alpha_ge_five_unconditional_bounds_ortp hodd hperf P hα5).2.2
    have hle_C : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) := by
      calc (nthLargestPrimeFactor n 1 : ℝ) ≤ 1 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [one_mul]; exact hlt_q.le
        _ ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) :=
            mul_le_mul h1_le_C
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
              (hrpow_nn _) hC_pos.le
    exact not_lt_of_ge hle_C hgt
  have hSp_ne : (eulerPreimages P).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one
      (eulerPreimages_sum_factorization_and_card_bounds P).2.1)
  refine ⟨hr1_eq_p, hα1, hSp_ne, fun q₀ hq₀ ↦ ?_⟩
  have hq₀_m : q₀ ∈ P.m.primeFactors := (Finset.mem_filter.mp hq₀).1
  have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := (Finset.mem_filter.mp hq₀).2
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have he₀_pos : 1 ≤ P.m.factorization q₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization (m_pos_ortp P).ne').mp
      (Nat.dvd_of_mem_primeFactors hq₀_m)
  have hq₀_gt_max : max Q₀ 7 < q₀ := by
    by_contra hle
    push Not at hle
    have hlt := (hQ_bd n q₀ hodd hperf P hα1 hq₀_m hp_dvd hle).2
    have hexp : (1 + (1 / 2 : ℝ)) / (4 + 2 * (1 / 2 : ℝ)) = 3 / 10 := by norm_num
    rw [hexp] at hlt
    have hle_C : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) :=
      le_trans hlt.le (mul_le_mul hCQ_le
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
        (hrpow_nn _) hC_pos.le)
    exact not_lt_of_ge hle_C hgt
  have hQ₀_lt : Q₀ < q₀ := lt_of_le_of_lt (le_max_left Q₀ 7) hq₀_gt_max
  have h7_lt : 7 < q₀ := lt_of_le_of_lt (le_max_right Q₀ 7) hq₀_gt_max
  have he₀_12 : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 := by
    by_contra hnot
    have he3 : 3 ≤ P.m.factorization q₀ := by omega
    have hle := he3_bd n q₀ hodd hperf P hα1 hq₀_m hp_dvd he3
    have hle_C : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) :=
      le_trans hle (mul_le_mul_of_nonneg_right hCe3_le (hrpow_nn _))
    exact not_lt_of_ge hle_C hgt
  have hmod1 : q₀ % 3 = 1 := by
    have hne0 : q₀ % 3 ≠ 0 := by
      intro h0
      have h3q : 3 ∣ q₀ := Nat.dvd_of_mod_eq_zero h0
      have h3eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_pr).mp h3q
      omega
    have hne2 : q₀ % 3 ≠ 2 := by
      intro hmod2
      rcases he₀_12 with he1 | he2
      · have hp13 := alpha_one_e1_q0_mod3_eq2_four_thirteenths
          hodd hperf P hα1 hq₀_m he1 hp_dvd hmod2
        have hp13_2 : P.p ^ 13 < 2 ^ 13 * n ^ 4 := by
          have hn4_pos : 0 < n ^ 4 := pow_pos hperf.2 4
          have h6561 : 6561 < 2 ^ 13 := by decide
          exact lt_trans hp13 (Nat.mul_lt_mul_of_pos_right h6561 hn4_pos)
        have hp13_r : (P.p : ℝ) ^ (13 : ℝ) < (2 : ℝ) ^ (13 : ℝ) * (n : ℝ) ^ (4 : ℝ) := by
          have hc : ((P.p ^ 13 : ℕ) : ℝ) < ((2 ^ 13 * n ^ 4 : ℕ) : ℝ) := Nat.cast_lt.mpr hp13_2
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_ofNat] using hc
        have hroot := Real.rpow_lt_rpow (by positivity) hp13_r (by norm_num : (0 : ℝ) < 1 / 13)
        rw [← Real.rpow_mul (Nat.cast_nonneg _),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul hn_pos.le] at hroot
        norm_num at hroot
        have hle_C : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) := by
          rw [hr1_eq_p]
          exact le_trans hroot.le (mul_le_mul h2_le_C
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
            (hrpow_nn _) hC_pos.le)
        exact not_lt_of_ge hle_C hgt
      · have hle := hm2e2_bd n q₀ hodd hperf P hα1 hq₀_m hp_dvd hmod2 he2
        have hle_C : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) :=
          le_trans hle (mul_le_mul hCm2e2_le
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
            (hrpow_nn _) hC_pos.le)
        exact not_lt_of_ge hle_C hgt
    omega
  have hnot_ferm : ∀ s : ℕ, q₀ - 1 ≠ 2 ^ s := by
    intro s hs
    have hle := hferm n hodd hperf P hα1 q₀ hq₀_m hp_dvd s hs
    have hle_C : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) := by
      rw [hr1_eq_p]
      exact le_trans hle (mul_le_mul hCferm_le
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
        (hrpow_nn _) hC_pos.le)
    exact not_lt_of_ge hle_C hgt
  exact ⟨hQ₀_lt, hmod1, by omega, hnot_ferm, he₀_12⟩

/-! ### Block 4 (`W1 × W3 × W8`) — Complete `JointRadicalBound` Smoothness & `1/4 + δ` Master -/

/-- **Complete `JointRadicalBoundStmt` Smoothness & `1/4 + δ` Master (`W1 × W3 × W8`)**:
Under `JointRadicalBoundStmt`, for every `E₀ ≥ 1`, `K₀ ≥ 1`, and `δ > 0`, there exist a SINGLE
unified non-zero polynomial family `(Rmax, Poly)` and constant `A > 0` such that EVERY OPN `n`
off `Poly r = 0` (`1 ≤ r ≤ Rmax`) satisfies simultaneously:
- **Universal `P.v` & `P₁(m)` smoothness** (ALL `α, e₀`):
  `(P.v : ℝ) ≤ A * n ^ δ` and `∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A * n ^ δ`;
- **Universal `P₁(n)` `1/4 + δ` bound** (ALL `α, e₀`):
  `(nthLargestPrimeFactor n 1 : ℝ) ≤ A * n ^ (1 / 4 + δ)` and
  `∀ r ∈ n.primeFactors, (r : ℝ) ≤ A * n ^ (1 / 4 + δ)`;
- **ALL FIVE sufficient regimes for full `P₁(n) ≤ A * n ^ δ` smoothness**:
  1. High Euler exponent `5 ≤ P.α` with `1 ≤ 3 * (P.α : ℝ) * (δ / 2)`;
  2. Bounded generator exponent `P.α = 1 ∧ P.m.factorization q₀ ≤ E₀`;
  3. Bounded `q₀`-preimage count `P.α = 1 ∧ |T(q₀)| ≤ K₀`;
  4. Fermat generator `P.α = 1 ∧ q₀ - 1 = 2 ^ s`;
  5. `1`-Restrained `P.α = 1` OPNs! -/
theorem top_prime_jrb_quarter_and_five_smoothness_regimes_master
    (hJ : JointRadicalBoundStmt) (E₀ : ℕ) (hE₀ : 1 ≤ E₀) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        ((P.v : ℝ) ≤ A * (n : ℝ) ^ δ ∧
          (∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
          (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ (1 / 4 + δ) ∧
          (∀ r ∈ n.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ (1 / 4 + δ)) ∧
          -- Regime 1: High Euler exponent `5 ≤ P.α`
          (5 ≤ P.α →
            (P.p : ℝ) ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ) ∧
            (1 ≤ 3 * (P.α : ℝ) * (δ / 2) →
              (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ)) ∧
          -- Regime 2: Bounded generator exponent `e₀ ≤ E₀`
          (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
            P.m.factorization q₀ ≤ E₀ →
            (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
          -- Regime 3: Bounded `q₀`-preimage count `|T(q₀)| ≤ K₀`
          (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
            (P.m.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))).card ≤ K₀ →
            (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
          -- Regime 4: Fermat generator `q₀ - 1 = 2 ^ s`
          (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
            ∀ s : ℕ, q₀ - 1 = 2 ^ s →
            (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
          -- Regime 5: `1`-Restrained `α = 1` OPNs
          (IsOneRestrained n → P.α = 1 →
            (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ)) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  obtain ⟨R₁, P₁, A₁, hP₁_ne, hA₁_pos, h1_vm⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ δ hδ
  obtain ⟨R₂, P₂, A₂, hP₂_ne, _hA₂_pos, h2_qtr⟩ :=
    odd_perfect_largest_prime_quarter_plus_delta_of_jrb hJ δ hδ
  obtain ⟨R₃, P₃, A₃, hP₃_ne, _hA₃_pos, h3_α5⟩ :=
    opn_alpha_ge_five_euler_prime_bound_of_joint_radical hJ δ hδ
  obtain ⟨R₄, P₄, A₄, hP₄_ne, _hA₄_pos, h4_e0⟩ :=
    opn_alpha_one_bounded_e0_P1_subpoly hJ E₀ hE₀ δ hδ
  obtain ⟨R₅, P₅, A₅, hP₅_ne, _hA₅_pos, h5_Tq0⟩ :=
    opn_alpha_one_bounded_T_q0_P1_subpoly hJ K₀ hK₀ δ hδ
  obtain ⟨R₆, P₆, A₆, hP₆_ne, _hA₆_pos, h6_ferm⟩ :=
    opn_fermat_q0_P1_subpoly_of_joint_radical hJ δ hδ
  obtain ⟨R₇, P₇, A₇, hP₇_ne, _hA₇_pos, h7_1r⟩ :=
    one_restrained_alpha_one_P1_subpoly_of_jrb hJ δ hδ
  -- Balanced depth-3 merge of all 7 non-zero polynomial families
  obtain ⟨hQ12_ne, hQ12_l, hQ12_r⟩ := merge_poly_families_ortp hP₁_ne hP₂_ne
  obtain ⟨hQ34_ne, hQ34_l, hQ34_r⟩ := merge_poly_families_ortp hP₃_ne hP₄_ne
  obtain ⟨hQ56_ne, hQ56_l, hQ56_r⟩ := merge_poly_families_ortp hP₅_ne hP₆_ne
  obtain ⟨hQ14_ne, hQ14_l, hQ14_r⟩ := merge_poly_families_ortp hQ12_ne hQ34_ne
  obtain ⟨hQ57_ne, hQ57_l, hQ57_r⟩ := merge_poly_families_ortp hQ56_ne hP₇_ne
  obtain ⟨hPoly_ne, hPoly_l, hPoly_r⟩ := merge_poly_families_ortp hQ14_ne hQ57_ne
  set Rmax := max (max (max R₁ R₂) (max R₃ R₄)) (max (max R₅ R₆) R₇)
  let Poly :=
    mergePoly_ortp (max (max R₁ R₂) (max R₃ R₄)) (max (max R₅ R₆) R₇)
      (mergePoly_ortp (max R₁ R₂) (max R₃ R₄)
        (mergePoly_ortp R₁ R₂ P₁ P₂) (mergePoly_ortp R₃ R₄ P₃ P₄))
      (mergePoly_ortp (max R₅ R₆) R₇
        (mergePoly_ortp R₅ R₆ P₅ P₆) P₇)
  set A : ℝ := max (max (max A₁ A₂) (max A₃ A₄)) (max (max A₅ A₆) A₇)
  have hA₁_le : A₁ ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hA₂_le : A₂ ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hA₃_le : A₃ ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hA₄_le : A₄ ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hA₅_le : A₅ ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hA₆_le : A₆ ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hA₇_le : A₇ ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA_pos : 0 < A := lt_of_lt_of_le hA₁_pos hA₁_le
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf P ↦ ?_⟩
  refine or_iff_not_imp_right.mpr fun hno_poly ↦ ?_
  have hno₁ := fun h ↦ hno_poly (hPoly_l P (hQ14_l P (hQ12_l P h)))
  have hno₂ := fun h ↦ hno_poly (hPoly_l P (hQ14_l P (hQ12_r P h)))
  have hno₃ := fun h ↦ hno_poly (hPoly_l P (hQ14_r P (hQ34_l P h)))
  have hno₄ := fun h ↦ hno_poly (hPoly_l P (hQ14_r P (hQ34_r P h)))
  have hno₅ := fun h ↦ hno_poly (hPoly_r P (hQ57_l P (hQ56_l P h)))
  have hno₆ := fun h ↦ hno_poly (hPoly_r P (hQ57_l P (hQ56_r P h)))
  have hno₇ := fun h ↦ hno_poly (hPoly_r P (hQ57_r P h))
  have hrpow_nn : ∀ e : ℝ, (0 : ℝ) ≤ (n : ℝ) ^ e := fun e ↦ Real.rpow_nonneg (Nat.cast_nonneg n) e
  obtain ⟨hv_le, hm_le⟩ := (h1_vm n hodd hperf P).resolve_right hno₁
  have hqtr_le : (nthLargestPrimeFactor n 1 : ℝ) ≤ A₂ * (n : ℝ) ^ (1 / 4 + δ) :=
    (h2_qtr n hodd hperf P.p P.α P.m P.hp_prime P.hcop P.hp4 P.hα4 P.hn_eq).resolve_right hno₂
  have hqtr_A : (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ (1 / 4 + δ) :=
    hqtr_le.trans (mul_le_mul_of_nonneg_right hA₂_le (hrpow_nn _))
  refine ⟨hv_le.trans (mul_le_mul_of_nonneg_right hA₁_le (hrpow_nn _)),
    fun r hr ↦ (hm_le r hr).trans (mul_le_mul_of_nonneg_right hA₁_le (hrpow_nn _)),
    hqtr_A,
    fun r hr ↦ le_trans (Nat.cast_le.mpr (le_nthLargestPrimeFactor_one_of_mem hr)) hqtr_A,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro hα5
    obtain ⟨hp_le, hP1_imp⟩ := (h3_α5 n hodd hperf P hα5).resolve_right hno₃
    exact ⟨hp_le.trans (mul_le_mul_of_nonneg_right hA₃_le (hrpow_nn _)),
      fun hcond ↦ (hP1_imp hcond).trans (mul_le_mul_of_nonneg_right hA₃_le (hrpow_nn _))⟩
  · intro hα1 q₀ hq₀_m hp_dvd he₀_le
    exact ((h4_e0 n hodd hperf P hα1 q₀ hq₀_m hp_dvd he₀_le).resolve_right hno₄).trans
      (mul_le_mul_of_nonneg_right hA₄_le (hrpow_nn _))
  · intro hα1 q₀ hq₀_m hp_dvd hT_le
    exact ((h5_Tq0 n hodd hperf P hα1 q₀ hq₀_m hp_dvd hT_le).resolve_right hno₅).trans
      (mul_le_mul_of_nonneg_right hA₅_le (hrpow_nn _))
  · intro hα1 q₀ hq₀_m hp_dvd s hs
    exact ((h6_ferm n hodd hperf P hα1 q₀ hq₀_m hp_dvd s hs).resolve_right hno₆).trans
      (mul_le_mul_of_nonneg_right hA₆_le (hrpow_nn _))
  · intro h1 hα1
    exact ((h7_1r n hodd hperf h1 P hα1).resolve_right hno₇).trans
      (mul_le_mul_of_nonneg_right hA₇_le (hrpow_nn _))

/-! ### Block 5 — Mandatory Anti-Spoof & Adversary Witness Filter (`100% ℕ`) -/

/-- Pure-`ℕ` cross-front anti-spoof & sharpness witness bundle (`descartesSpoof = 198585576189`):
1. `descartesSpoof` is spoof-perfect with value `198585576189`, composite `22021 = 19^2 * 61`,
   not perfect, true radical `3480477`, violates Tier C (`198585576189 < 3480477 ^ 2`),
   violates Acquaah–Konyagin on `22021` (`3 * 198585576189 < 22021 ^ 3`), `minFac = 3`,
   `v₃ = 2`, and `|M₁^(1)| = 3`;
2. `Φ₅(3) = 11^2` and `Φ₅(7) = 2801` (prime) witness the Front 6 `e₀ ≥ 2, q₀ % 3 = 2` barrier;
3. Prime `R = 313` satisfies `313^2 + 313 + 1 = 3 * 181^2` (Oracle 1 Pell adversary capping
   `P₁(N)` at `1/4` under `EffectiveABC` alone);
4. Prime `19 ≡ 3 (mod 4)` satisfies `19 ∣ 7^2 + 7 + 1` and `7^2 ∣ σ 1 (19^5)` (witnessing
   sharpness of `p % 4 = 1` in `alpha_five_e1_preimage_not_dvd_v`). -/
theorem descartesSpoof_one_restrained_top_prime_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect 198585576189 ∧
    radical 198585576189 = 3480477 ∧
    198585576189 < 3480477 ^ 2 ∧
    3 * 198585576189 < 22021 ^ 3 ∧
    (198585576189 : ℕ).minFac = 3 ∧
    (198585576189 : ℕ).factorization 3 = 2 ∧
    ((198585576189 : ℕ).primeFactors.filter fun r ↦ r ≠ 61 ∧ r % 3 = 1).card = 3 ∧
    (3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 ∧ Nat.Prime 2801 ∧
      7 ^ 4 + 7 ^ 3 + 7 ^ 2 + 7 + 1 = 2801) ∧
    (Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) ∧
    (Nat.Prime 19 ∧ 19 % 4 = 3 ∧ 19 ∣ 7 ^ 2 + 7 + 1 ∧ 7 ^ 2 ∣ σ 1 (19 ^ 5)) := by
  obtain ⟨hsp, hval, h22, hnp, hrad, hrad2, hak, hmin⟩ := descartesSpoof_grand_coupling_filter
  obtain ⟨_, _, _, _, _, hv3, hM11⟩ := descartesSpoof_one_restrained_attack_filter
  obtain ⟨_, _, _, h19, _, _, _, _⟩ := descartesSpoof_lockB_alpha5_complete_zero_poly_filter
  obtain ⟨_, hphi5, hpell⟩ := descartesSpoof_front6_filter
  exact ⟨hsp, hval, h22, hnp, hrad, hrad2, hak, hmin, hv3, hM11, hphi5, hpell, h19⟩

end Strategy.Proofs
