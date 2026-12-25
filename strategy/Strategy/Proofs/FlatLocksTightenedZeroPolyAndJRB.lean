module

public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.GrandCouplingSmoothnessSelberg
public import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
public import Strategy.Proofs.LockBGeneralDrisJointRadical
public import Strategy.Proofs.LockCOmegaThreeZeroPolyClosure
public import Strategy.Proofs.TopPrimeSubCubicUnconditionalAndABC
public import Strategy.Proofs.Voie5BakerOchemImpossibilities
import Strategy.Proofs.SmallEulerPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Front Tightening of Flat Residual Locks (0-`Poly` `EffectiveABC`, `JRB`, & Ochem–Rao)

Cross-front synthesis module tightening the flat residual locks of `AssemblyStatus` using the
compiled Wave-3A breakthroughs across Fronts 1, 3, 4, 6, and 7 (zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global typeclass instances [`IMP-06`], strictly anti-`IMP-12`):

1. **Block 1 (Ochem–Rao `10^2200` + `EffectiveABC` Lock B Impossibilities)**:
   - `lock_b_all_alpha_mod3_eq2_impossible_of_ochem_rao_abc`: kills ALL Lock B OPNs
     (`5 ≤ P.α ∧ P.m < P.p ^ P.α`) with `P.p % 3 = 2` whenever `K (1 / 96) ≤ 10 ^ 27`
     (`79 * 27 = 2133 ≤ 2200`);
   - `resLockBAlpha5_surplus_and_card4_impossible_of_ochem_rao_abc`: kills every `ResLockBAlpha5`
     surplus preimage (`r_q ≥ 3`) at `K (1 / 96) ≤ 10 ^ 43` (`51 * 43 = 2193 ≤ 2200`), every
     `ResLockBAlpha5` weighted-bound violation at `K (1 / 96) ≤ 10 ^ 27`, every `|S_p| = 4`
     deviation from the tight `p % 12 = 1` collapse at `K (1 / 96) ≤ 10 ^ 10`
     (`209 * 10 = 2090 ≤ 2200`), and bundles Voie-5 Ochem–Rao impossibilities;
   - `resLockBAlpha5_full_zero_poly_struct_of_ochem_rao_abc`: unconditionally collapses every
     `ResLockBAlpha5` OPN under `OchemRaoUpdatedLowerBoundStmt` and `K (1 / 96) ≤ 10 ^ 10`.
2. **Block 2 (0-`Poly` Lock B Master Tightening)**:
   - `lock_b_tightened_zero_poly_master`: unifies universal `p % 3 = 2` elimination across all
     `α ≥ 5`, complete 0-`Poly` shrinking of `ResLockBAlpha5`, asymptotic `1 - ε` `hdom` upgrade,
     and fixed-`α` surplus elimination.
3. **Block 3 (0-`Poly` Lock C `ω(d) = 3` Tightening)**:
   - `resLockC_g1_omega_three_not_qmax_of_effective_abc`: 100% eliminates `ω(d) = 3 ∧ q₀ = q_max`
     inside `ResLockCOmegaGe3G1` at 0 `Poly = 0` via Belyi–Granville;
   - `resLockC_gt1_omega_three_qmax_e0_three_collapse_of_effective_abc`: collapses
     `ResLockCOmegaGe3GGt1 ∧ ω(d) = 3 ∧ q₀ = q_max ∧ e₀ = 3` to `a₂ = 0 ∧ ¬(q₁ ∣ g)` with
     diverging `b₁, e₁`, prime `2 * e₁ + 1`, and `e₂ = 1` or tight `e₂ = 2, g = q₂ ^ 4`;
   - `lock_c_omega_three_tightened_zero_poly_master`: bundles both lock tightenings with the
     0-`Poly` `4/7 + δ` radical bound on `H1 (e₀ = 2, g = 1)`.
4. **Block 4 (Grand Unified `EffectiveABC + JointRadicalBound` Master)**:
   - `odd_perfect_grand_jrb_abc_structural_master`: unifies `P.v ≤ A n^δ`, `P₁(m) ≤ A n^δ`,
     `α ≥ 5 ⇒ P.p ≤ A n^(1/(3α) + δ)`, uniform `P₁(n) ≤ A n^(1/4 + δ)`, and uniform Lock B
     Dris escape (`K₀ < α, |S₁^s|, ω(s)`, `v_q < α / max(2 K₀, 200)`) off ONE single fixed
     nonzero polynomial family `Poly r`, together with the formal refutation
     `¬ MinimalJointRadicalException2Stmt ∧ ¬ MinimalJointRadicalException3Stmt`.
5. **Block 5 (Anti-Spoof Filter)**:
   - `descartesSpoof_flat_locks_tightened_filter`: pure-`ℕ` certification on `descartesSpoof`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Private Structural Helpers (`_ftzj`) -/

private theorem ochem_rao_cast_gt_ftzj
    (hOR : OchemRaoUpdatedLowerBoundStmt) {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    (10 : ℝ) ^ 2200 < (n : ℝ) := by
  have h := (Nat.cast_lt (α := ℝ)).mpr (hOR n hodd hperf).1
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

private theorem kill_of_n_lt_pow_ochem_rao_ftzj
    (hOR : OchemRaoUpdatedLowerBoundStmt) {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    {X : ℝ} {e k : ℕ} (hX : 0 < X) (hn_lt : (n : ℝ) < X ^ e)
    (hX_le : X ≤ (10 : ℝ) ^ k) (hek : e * k ≤ 2200) : False := by
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := ochem_rao_cast_gt_ftzj hOR hodd hperf
  have hle : X ^ e ≤ (10 : ℝ) ^ 2200 := by
    calc X ^ e ≤ ((10 : ℝ) ^ k) ^ e := pow_le_pow_left₀ hX.le hX_le e
      _ = (10 : ℝ) ^ (k * e) := by rw [← pow_mul]
      _ ≤ (10 : ℝ) ^ 2200 := pow_le_pow_right₀ (by norm_num) (by rw [mul_comm]; exact hek)
  exact not_lt_of_ge hle (lt_trans hn_gt hn_lt)

private theorem pow_le_n_of_ochem_rao_ftzj
    (hOR : OchemRaoUpdatedLowerBoundStmt) {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    {X : ℝ} {e k : ℕ} (hX : 0 < X) (hX_le : X ≤ (10 : ℝ) ^ k) (hek : e * k ≤ 2200) :
    X ^ e ≤ (n : ℝ) := by
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := ochem_rao_cast_gt_ftzj hOR hodd hperf
  have hle : X ^ e ≤ (10 : ℝ) ^ 2200 := by
    calc X ^ e ≤ ((10 : ℝ) ^ k) ^ e := pow_le_pow_left₀ hX.le hX_le e
      _ = (10 : ℝ) ^ (k * e) := by rw [← pow_mul]
      _ ≤ (10 : ℝ) ^ 2200 := pow_le_pow_right₀ (by norm_num) (by rw [mul_comm]; exact hek)
  exact le_trans hle hn_gt.le

private theorem omega_three_q0_max_pair_ftzj
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hω3 : omega P.index = 3)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hmax : ∀ q ∈ P.index.primeFactors, q ≤ q₀) :
    ∃ q₁ q₂ : ℕ, q₁ < q₂ ∧ q₂ < q₀ ∧ P.index.primeFactors = {q₁, q₂, q₀} := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq₀_d : q₀ ∈ P.index.primeFactors := by
    have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀
      hq₀_m hp_dvd).2.2.1
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd, hd_pos.ne'⟩
  have herase_card : (P.index.primeFactors.erase q₀).card = 2 := by
    rw [Finset.card_erase_of_mem hq₀_d]; unfold omega at hω3; omega
  obtain ⟨a, b, hab_ne, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have ha_mem : a ∈ P.index.primeFactors.erase q₀ := herase_eq.symm ▸ Finset.mem_insert_self a {b}
  have hb_mem : b ∈ P.index.primeFactors.erase q₀ :=
    herase_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have ha_lt : a < q₀ :=
    lt_of_le_of_ne (hmax a (Finset.mem_of_mem_erase ha_mem)) (Finset.ne_of_mem_erase ha_mem)
  have hb_lt : b < q₀ :=
    lt_of_le_of_ne (hmax b (Finset.mem_of_mem_erase hb_mem)) (Finset.ne_of_mem_erase hb_mem)
  have hpf_ab : P.index.primeFactors = {a, b, q₀} := by
    rw [← Finset.insert_erase hq₀_d, herase_eq]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · exact ⟨a, b, hlt, hb_lt, hpf_ab⟩
  · refine ⟨b, a, hgt, ha_lt, ?_⟩
    rw [hpf_ab]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem unify_four_poly_families_ftzj
    (R₁ : ℕ) (P₁ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (hP₁ : ∀ r, 1 ≤ r → r ≤ R₁ → P₁ r ≠ 0)
    (R₂ : ℕ) (P₂ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (hP₂ : ∀ r, 1 ≤ r → r ≤ R₂ → P₂ r ≠ 0)
    (R₃ : ℕ) (P₃ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (hP₃ : ∀ r, 1 ≤ r → r ≤ R₃ → P₃ r ≠ 0)
    (R₄ : ℕ) (P₄ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (hP₄ : ∀ r, 1 ≤ r → r ≤ R₄ → P₄ r ≠ 0) :
    let Rmax : ℕ := max (max R₁ R₂) (max R₃ R₄)
    let Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ :=
      fun r ↦
        (if r ≤ R₁ then P₁ r else 1) * (if r ≤ R₂ then P₂ r else 1) *
        ((if r ≤ R₃ then P₃ r else 1) * (if r ≤ R₄ then P₄ r else 1))
    (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
    (∀ (r : ℕ) (x : Fin (r + 1) → ℚ), MvPolynomial.aeval x (Poly r) ≠ 0 →
      (r ≤ R₁ → MvPolynomial.aeval x (P₁ r) ≠ 0) ∧
      (r ≤ R₂ → MvPolynomial.aeval x (P₂ r) ≠ 0) ∧
      (r ≤ R₃ → MvPolynomial.aeval x (P₃ r) ≠ 0) ∧
      (r ≤ R₄ → MvPolynomial.aeval x (P₄ r) ≠ 0)) := by
  intro Rmax Poly
  refine ⟨fun r hr1 _ ↦ ?_, fun r x hne ↦ ?_⟩
  · dsimp only [Poly]
    have h1 : (if r ≤ R₁ then P₁ r else 1) ≠ 0 := by
      split_ifs with h
      · exact hP₁ r hr1 h
      · exact one_ne_zero
    have h2 : (if r ≤ R₂ then P₂ r else 1) ≠ 0 := by
      split_ifs with h
      · exact hP₂ r hr1 h
      · exact one_ne_zero
    have h3 : (if r ≤ R₃ then P₃ r else 1) ≠ 0 := by
      split_ifs with h
      · exact hP₃ r hr1 h
      · exact one_ne_zero
    have h4 : (if r ≤ R₄ then P₄ r else 1) ≠ 0 := by
      split_ifs with h
      · exact hP₄ r hr1 h
      · exact one_ne_zero
    exact mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)
  · dsimp only [Poly] at hne
    rw [map_mul, map_mul, map_mul] at hne
    have h12 : MvPolynomial.aeval x (if r ≤ R₁ then P₁ r else 1) *
        MvPolynomial.aeval x (if r ≤ R₂ then P₂ r else 1) ≠ 0 := left_ne_zero_of_mul hne
    have h34 : MvPolynomial.aeval x (if r ≤ R₃ then P₃ r else 1) *
        MvPolynomial.aeval x (if r ≤ R₄ then P₄ r else 1) ≠ 0 := right_ne_zero_of_mul hne
    have h1 : MvPolynomial.aeval x (if r ≤ R₁ then P₁ r else 1) ≠ 0 := left_ne_zero_of_mul h12
    have h2 : MvPolynomial.aeval x (if r ≤ R₂ then P₂ r else 1) ≠ 0 := right_ne_zero_of_mul h12
    have h3 : MvPolynomial.aeval x (if r ≤ R₃ then P₃ r else 1) ≠ 0 := left_ne_zero_of_mul h34
    have h4 : MvPolynomial.aeval x (if r ≤ R₄ then P₄ r else 1) ≠ 0 := right_ne_zero_of_mul h34
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_⟩
    · simpa only [hr, ↓reduceIte] using h1
    · simpa only [hr, ↓reduceIte] using h2
    · simpa only [hr, ↓reduceIte] using h3
    · simpa only [hr, ↓reduceIte] using h4

/-! ### Block 1 — Direct Ochem–Rao (`10^2200`) + `EffectiveABC` Lock B Impossibilities (`False`) -/

/-- **Universal Lock B `p % 3 = 2` Impossibility (`False`) under Ochem–Rao (`10^2200`) +
`EffectiveABC`**:
whenever `K (1 / 96) ≤ 10 ^ 27`, EVERY Lock B odd perfect number (`5 ≤ P.α ∧ P.m < P.p ^ P.α`,
simultaneously covering `ResLockBAlpha5`, `ResLockBNot3`, and `ResLockBAlphaGe17`) with
`P.p % 3 = 2` is impossible (`79 * 27 = 2133 ≤ 2200`). -/
theorem lock_b_all_alpha_mod3_eq2_impossible_of_ochem_rao_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hOR : OchemRaoUpdatedLowerBoundStmt)
    (hK : K (1 / 96) ≤ (10 : ℝ) ^ 27) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      5 ≤ P.α → P.m < P.p ^ P.α → P.p % 3 = 2 → False := by
  intro n hodd hperf P hα5 hm_lt hp32
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hn_lt : (n : ℝ) < K (1 / 96) ^ 79 :=
    (lock_b_all_alpha_mod3_eq2_closed_of_effective_abc K hABC P hα5 hm_lt hp32).2
  exact kill_of_n_lt_pow_ochem_rao_ftzj hOR hodd hperf hK96_pos hn_lt hK (by decide)

/-- **Comprehensive `ResLockBAlpha5` & Lock B Ochem–Rao (`10^2200`) Impossibility Bundle**:
under `EffectiveABCConjectureStmt K` and `OchemRaoUpdatedLowerBoundStmt`:
1. Any `ResLockBAlpha5` surplus preimage (`3 ≤ r_q`) is impossible at `K (1 / 96) ≤ 10 ^ 43`
   (`51 * 43 = 2193 ≤ 2200`);
2. Any `ResLockBAlpha5` with `P.p % 3 = 2`, `|S_1^s| = 0`, or `2 * A(S_{u,1}) + A(S_{≥2}) ≥ 5` is
   impossible at `K (1 / 96) ≤ 10 ^ 27` (`79 * 27 = 2133 ≤ 2200`);
3. At `K (1 / 96) ≤ 10 ^ 10` (`209 * 10 = 2090 ≤ 2200`), every `ResLockBAlpha5` OPN with
   `|S_p| = 4` must lie in the tight `p % 12 = 1` structural collapse (any deviation is `False`);
4. Bundles the Voie-5 Ochem–Rao impossibilities (`|S_p| = 3` at `10^32`, `gcd(p - 1, 105) = 1` at
   `10^7`, `17 ≤ α, p % 3 = 2` at `K(1/24) ≤ 10^18`, `13 ≤ α, p % 3 = 2` at `K(1/48) ≤ 10^19`). -/
theorem resLockBAlpha5_surplus_and_card4_impossible_of_ochem_rao_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hOR : OchemRaoUpdatedLowerBoundStmt)
    {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockBAlpha5 a b R S n P →
      (∃ q ∈ eulerPreimages P, 3 ≤ eulerPreimageOrderQuot P q) →
      K (1 / 96) ≤ (10 : ℝ) ^ 43 → False) ∧
    (ResLockBAlpha5 a b R S n P → P.p % 3 = 2 → K (1 / 96) ≤ (10 : ℝ) ^ 27 → False) ∧
    (ResLockBAlpha5 a b R S n P → K (1 / 96) ≤ (10 : ℝ) ^ 27 →
      (5 ≤ 2 * eulerPreimagesValSum P
            ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u)) +
          eulerPreimagesValSum P
            ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) ∨
        (eulerPreimagesSqfreeS P).card = 0) → False) ∧
    (ResLockBAlpha5 a b R S n P → (eulerPreimages P).card = 4 → K (1 / 96) ≤ (10 : ℝ) ^ 10 →
      (¬ (P.p % 12 = 1 ∧
        ∃ q₁ ∈ eulerPreimages P,
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 ∧
          q₁ ∣ P.u ∧ (P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2) ∧
          ∀ q ∈ (eulerPreimages P).erase q₁,
            (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 ∧
            P.m.factorization q = 1 ∧ q ∣ P.s ∧ ¬ (q ∣ P.u) ∧ ¬ (q ∣ P.v))) → False) ∧
    (ResLockBAlpha5 a b R S n P → (eulerPreimages P).card = 3 → K (1 / 96) ≤ (10 : ℝ) ^ 32 → False) ∧
    (ResLockBAlpha5 a b R S n P → Nat.Coprime (P.p - 1) 105 → K (1 / 96) ≤ (10 : ℝ) ^ 7 → False) ∧
    (P.m < P.p ^ P.α → 17 ≤ P.α → P.p % 3 = 2 → K (1 / 24) ≤ (10 : ℝ) ^ 18 → False) ∧
    (P.m < P.p ^ P.α → 13 ≤ P.α → P.p % 3 = 2 → K (1 / 48) ≤ (10 : ℝ) ^ 19 → False) := by
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hv5 := effective_abc_lock_b_and_reslockb5_impossible_of_ochem_rao K hABC hOR (a := a)
    (b := b) (R := R) (S := S) hodd hperf P
  refine ⟨?_, ?_, ?_, ?_, hv5.1, hv5.2.2.1, hv5.2.2.2.1, hv5.2.2.2.2.1⟩
  · rintro hB ⟨q, hq, hr3⟩ hK43
    have hn_lt := (resLockBAlpha5_surplus_preimage_closed_of_effective_abc K hABC hodd hB hq hr3).2
    exact kill_of_n_lt_pow_ochem_rao_ftzj hOR hodd hperf hK96_pos hn_lt hK43 (by decide)
  · intro hB hp32 hK27
    have hn_lt := (resLockBAlpha5_mod3_eq2_all_closed_of_effective_abc K hABC hB hp32).2
    exact kill_of_n_lt_pow_ochem_rao_ftzj hOR hodd hperf hK96_pos hn_lt hK27 (by decide)
  · intro hB hK27 hbad
    have hn79 : K (1 / 96) ^ 79 ≤ (n : ℝ) :=
      pow_le_n_of_ochem_rao_ftzj hOR hodd hperf hK96_pos hK27 (by decide)
    have hok := resLockBAlpha5_card5_weighted_bound_abc K hABC hodd hB hn79
    rcases hbad with hge5 | hcard0 <;> omega
  · intro hB hcard4 hK10 hnot
    have hn209 : K (1 / 96) ^ 209 ≤ (n : ℝ) :=
      pow_le_n_of_ochem_rao_ftzj hOR hodd hperf hK96_pos hK10 (by decide)
    have hp12 : P.p % 12 = 1 :=
      (resLockBAlpha5_complete_zero_poly_master K hABC hodd hB hn209).1
    have hcoll := resLockBAlpha5_card4_structural_collapse_abc K hABC hodd hB hcard4 hn209
    exact hnot ⟨hp12, hcoll⟩

/-- **Direct Ochem–Rao (`10^2200`) Tightening of `ResLockBAlpha5`**:
under `EffectiveABCConjectureStmt K`, `OchemRaoUpdatedLowerBoundStmt`, and `K (1 / 96) ≤ 10 ^ 10`,
EVERY `ResLockBAlpha5` odd perfect number satisfies the entire 0-`Poly` structural collapse
(`p % 12 = 1`, `4 ≤ |S_p| ≤ 5`, `∀ q ∈ S_p, r_q = 1 ∧ b_q = 0 ∧ (e_q = 1 → ¬(q ∣ P.v))`,
`1 ≤ |S_1^s|`, `2 * A(S_{u,1}) + A(S_{≥2}) ≤ 4`, and the exact `|S_p| = 4` `q₁`-collapse). -/
theorem resLockBAlpha5_full_zero_poly_struct_of_ochem_rao_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hOR : OchemRaoUpdatedLowerBoundStmt)
    (hK10 : K (1 / 96) ≤ (10 : ℝ) ^ 10)
    {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hB : ResLockBAlpha5 a b R S n P) :
    P.p % 12 = 1 ∧
    4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5 ∧
    (∀ q ∈ eulerPreimages P,
      eulerPreimageOrderQuot P q = 1 ∧ eulerPreimageLiftVal P q = 0 ∧
      (P.m.factorization q = 1 → ¬ (q ∣ P.v))) ∧
    1 ≤ (eulerPreimagesSqfreeS P).card ∧
    (2 * eulerPreimagesValSum P
          ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u)) +
        eulerPreimagesValSum P
          ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) ≤ 4) ∧
    ((eulerPreimages P).card = 4 →
      ∃ q₁ ∈ eulerPreimages P,
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 ∧
        q₁ ∣ P.u ∧ (P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2) ∧
        ∀ q ∈ (eulerPreimages P).erase q₁,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 ∧
          P.m.factorization q = 1 ∧ q ∣ P.s ∧ ¬ (q ∣ P.u) ∧ ¬ (q ∣ P.v)) := by
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hn209 : K (1 / 96) ^ 209 ≤ (n : ℝ) :=
    pow_le_n_of_ochem_rao_ftzj hOR hodd hperf hK96_pos hK10 (by decide)
  have hm := resLockBAlpha5_complete_zero_poly_master K hABC hodd hB hn209
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2,
    fun hcard4 ↦ resLockBAlpha5_card4_structural_collapse_abc K hABC hodd hB hcard4 hn209⟩

/-! ### Block 2 — Tightened 0-`Poly` Lock B Master (`lock_b_tightened_zero_poly_master`) -/

/-- **Tightened 0-`Poly` Lock B Master (`EffectiveABC` ALONE, ALL `α ≥ 5`)**:
Simultaneously bundles across every Lock B OPN (`5 ≤ P.α ∧ P.m < P.p ^ P.α`):
1. Universal 0-`Poly` elimination of `P.p % 3 = 2` (`(P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384`
   and `(n : ℝ) < K (1 / 96) ^ 79`, uniform across ALL `5 ≤ P.α`);
2. Complete 0-`Poly` shrinking of `ResLockBAlpha5` above `K (1 / 96) ^ 209`:
   `P.p % 12 = 1`, `4 ≤ |S_p| ≤ 5`, `∀ q ∈ S_p, r_q = 1 ∧ b_q = 0 ∧ (e_q = 1 → ¬(q ∣ P.v))`,
   `1 ≤ |S_1^s|`, `2 * A(S_{u,1}) + A(S_{≥2}) ≤ 4`, plus exact `|S_p| = 4` collapse;
3. Asymptotic `1 - ε` upgrade of `hdom` (`266 / 291 → 1 - ε`) for general `α ≥ 5`;
4. Fixed-`α₀ ≥ 5` elimination of all surplus preimages (`eulerPreimagesSurplus P = ∅`). -/
theorem lock_b_tightened_zero_poly_master
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (∀ (n : ℕ) (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → P.p % 3 = 2 →
      (P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384 ∧ (n : ℝ) < K (1 / 96) ^ 79) ∧
    (∀ (a b R S n : ℕ) (P : OddPerfectParams n),
      Odd n → ResLockBAlpha5 a b R S n P → K (1 / 96) ^ 209 ≤ (n : ℝ) →
      P.p % 12 = 1 ∧
      4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5 ∧
      (∀ q ∈ eulerPreimages P,
        eulerPreimageOrderQuot P q = 1 ∧ eulerPreimageLiftVal P q = 0 ∧
        (P.m.factorization q = 1 → ¬ (q ∣ P.v))) ∧
      1 ≤ (eulerPreimagesSqfreeS P).card ∧
      (2 * eulerPreimagesValSum P
            ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u)) +
          eulerPreimagesValSum P
            ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) ≤ 4) ∧
      ((eulerPreimages P).card = 4 →
        ∃ q₁ ∈ eulerPreimages P,
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 ∧
          q₁ ∣ P.u ∧ (P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2) ∧
          ∀ q ∈ (eulerPreimages P).erase q₁,
            (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 ∧
            P.m.factorization q = 1 ∧ q ∣ P.s ∧ ¬ (q ∣ P.u) ∧ ¬ (q ∣ P.v))) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ B : ℝ, 0 < B ∧
        ∀ (n : ℕ) (P : OddPerfectParams n),
          5 ≤ P.α → P.m < P.p ^ P.α → B ≤ (n : ℝ) →
          (eulerPreimagesValSum P (eulerPreimages P \ eulerPreimagesSqfreeS P) : ℝ) ≤
            ε * (P.α : ℝ) + 7 ∧
          (1 - ε) * (P.α : ℝ) - 7 ≤
            (eulerPreimagesValSum P (eulerPreimagesSqfreeS P) : ℝ)) ∧
    (∀ α₀ : ℕ, 5 ≤ α₀ →
      ∃ B : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n),
        Odd n → P.α = α₀ → P.m < P.p ^ P.α → B ≤ n →
        eulerPreimagesSurplus P = ∅) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n P hα5 hm_lt hp32
    exact lock_b_all_alpha_mod3_eq2_closed_of_effective_abc K hABC P hα5 hm_lt hp32
  · intro a b R S n P hodd hB hn209
    have hm := resLockBAlpha5_complete_zero_poly_master K hABC hodd hB hn209
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2,
      fun hcard4 ↦ resLockBAlpha5_card4_structural_collapse_abc K hABC hodd hB hcard4 hn209⟩
  · intro ε hε
    exact lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc K hABC hε
  · intro α₀ hα₀
    exact lock_b_fixed_alpha_surplus_preimages_empty_of_effective_abc K hABC α₀ hα₀

/-! ### Block 3 — Tightened 0-`Poly` Lock C `ω(d) = 3` Master -/

/-- **0-`Poly` Elimination of `ω(d) = 3 ∧ q₀ = q_max` inside `ResLockCOmegaGe3G1`**:
in `AssemblyStatus`, `ResLockCOmegaGe3G1` had narrowed `ω(d) = 3 ∧ q₀ = q_max` to `e₀ = 2`
(`hRes.hω3_qmax_eq2`). Chaining with Belyi–Granville
(`lock_c_omega_three_e0_two_g1_qmax_closed_of_effective_abc`) proves that above an explicit
`EffectiveABC` threshold `B`, EVERY surviving `ResLockCOmegaGe3G1` OPN with `ω(d) = 3` MUST
satisfy `∃ q ∈ P.index.primeFactors, q₀ < q` (i.e. `q₀ ≠ q_max`!). -/
theorem resLockC_g1_omega_three_not_qmax_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (R K_d M n : ℕ), Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        ResLockCOmegaGe3G1 R K_d M n P q₀ →
        omega P.index = 3 →
        B ≤ n →
        ∃ q ∈ P.index.primeFactors, q₀ < q := by
  obtain ⟨B, hB⟩ := lock_c_omega_three_e0_two_g1_qmax_closed_of_effective_abc K hABC
  refine ⟨B, fun R K_d M n hodd hperf P q₀ hRes hω3 hBn ↦ ?_⟩
  by_contra hno
  push Not at hno
  have he0_2 : P.m.factorization q₀ = 2 := hRes.hω3_qmax_eq2 hω3 hno
  obtain ⟨q₁, q₂, hq₁₂, hq₂₀, hpf_d⟩ :=
    omega_three_q0_max_pair_ftzj hodd hperf P hRes.hα1 hω3 hRes.hq₀_m hRes.hp_dvd hno
  have hn_lt : n < B :=
    hB n hodd hperf P hRes.hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hRes.hq₀_m hRes.hp_dvd he0_2 hRes.hg1
  omega

/-- **0-`Poly` Tight Collapse of `ResLockCOmegaGe3GGt1 ∧ ω(d) = 3 ∧ q₀ = q_max ∧ e₀ = 3`**:
for every `B₀ : ℕ`, above an explicit `EffectiveABC` threshold `B`, every surviving
`ResLockCOmegaGe3GGt1` OPN with `ω(d) = 3`, `q₀ = q_max`, and `e₀ = 3` has
`P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`) with `a₂ = 0`, `¬ (q₁ ∣ g)`,
`(2 * e₁ + 1).Prime`, diverging `B₀ < b₁ ∧ B₀ < e₁`, and either `e₂ = 1, g ∈ {q₂, q₂ ^ 2}` or
`e₂ = 2, g = q₂ ^ 4 ∧ ¬(q₀ ∣ P.s * P.v ^ 2) ∧ ¬(q₂ ∣ P.s * P.v ^ 2) ∧ (P.s = 1 ∨ P.s = q₁)`. -/
theorem resLockC_gt1_omega_three_qmax_e0_three_collapse_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (B₀ : ℕ) :
    ∃ B : ℕ, ∀ (R K_d M n : ℕ), Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        ResLockCOmegaGe3GGt1 R K_d M n P q₀ →
        omega P.index = 3 →
        (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
        P.m.factorization q₀ = 3 →
        B ≤ n →
        ∃ q₁ q₂ : ℕ, q₁ < q₂ ∧ q₂ < q₀ ∧ P.index.primeFactors = {q₁, q₂, q₀} ∧
          B₀ < (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ ∧
          B₀ < P.m.factorization q₁ ∧
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0 ∧
          ¬ (q₁ ∣ eulerGeneratorCofactor P q₀) ∧
          (2 * P.m.factorization q₁ + 1).Prime ∧
          ((P.m.factorization q₂ = 1 ∧
              (eulerGeneratorCofactor P q₀ = q₂ ∨ eulerGeneratorCofactor P q₀ = q₂ ^ 2)) ∨
           (P.m.factorization q₂ = 2 ∧
              eulerGeneratorCofactor P q₀ = q₂ ^ 4 ∧
              ¬ (q₀ ∣ P.s * P.v ^ 2) ∧ ¬ (q₂ ∣ P.s * P.v ^ 2) ∧ (P.s = 1 ∨ P.s = q₁))) := by
  obtain ⟨B, hB⟩ := e0_three_qmax_a2_zero_divergent_and_e2_two_tight_abc K hABC B₀
  refine ⟨B, fun R K_d M n hodd hperf P q₀ hRes hω3 hmax he3 hBn ↦ ?_⟩
  obtain ⟨q₁, q₂, hq₁₂, hq₂₀, hpf_d⟩ :=
    omega_three_q0_max_pair_ftzj hodd hperf P hRes.hα1 hω3 hRes.hq₀_m hRes.hp_dvd hmax
  rcases hB n hodd hperf P hRes.hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hRes.hq₀_m hRes.hp_dvd he3 with
    hn_lt | ⟨hb1, he1, ha2, hpr, hcases⟩
  · omega
  · have hq₁_p : q₁.Prime :=
      Nat.prime_of_mem_primeFactors (by rw [hpf_d]; exact Finset.mem_insert_self q₁ _)
    have hq₂_p : q₂.Prime :=
      Nat.prime_of_mem_primeFactors
        (by rw [hpf_d]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self q₂ _))
    have hnot_q1_q2pow : ∀ k : ℕ, ¬ (q₁ ∣ q₂ ^ k) := fun k hdvd ↦ by
      have h12 : q₁ ∣ q₂ := hq₁_p.dvd_of_dvd_pow hdvd
      have heq : q₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hq₁_p hq₂_p).mp h12
      omega
    have hnot_q1_g : ¬ (q₁ ∣ eulerGeneratorCofactor P q₀) := by
      rcases hcases with ⟨_, hg1 | hg2⟩ | ⟨_, hg4, _, _, _⟩
      · rw [hg1]; exact fun h ↦ hnot_q1_q2pow 1 (by simpa only [pow_one] using h)
      · rw [hg2]; exact hnot_q1_q2pow 2
      · rw [hg4]; exact hnot_q1_q2pow 4
    exact ⟨q₁, q₂, hq₁₂, hq₂₀, hpf_d, hb1, he1, ha2, hnot_q1_g, hpr, hcases⟩

/-- **Tightened 0-`Poly` Lock C `ω(d) = 3` Master (`EffectiveABC` ALONE)**:
Bundles:
1. Complete 0-`Poly` elimination of `ω(d) = 3 ∧ q₀ = q_max` in `ResLockCOmegaGe3G1`;
2. Complete 0-`Poly` `4/7 + δ` radical bound on `H1 (e₀ = 2, g = 1)`;
3. Complete 0-`Poly` elimination of `a₂ ≥ 1` for `ω(d) = 3, e₀ = 3, q₀ = q_max`;
4. Unconditional pure-`ℕ` elimination of `a₂ = 0 ∧ q₁ ∣ g` (`¬(q₁ ∣ g)`, `(2*e₁ + 1).Prime`,
   `g = q₂ ^ c₂`);
5. Complete 0-`Poly` collapse of `ResLockCOmegaGe3GGt1 ∧ ω(d) = 3 ∧ q₀ = q_max ∧ e₀ = 3`
   with diverging `b₁, e₁`, `a₂ = 0`, `¬ (q₁ ∣ g)`, prime `2 * e₁ + 1`, and tight `e₂ ∈ {1, 2}`. -/
theorem lock_c_omega_three_tightened_zero_poly_master
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (∃ B : ℕ, ∀ (R K_d M n : ℕ), Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        ResLockCOmegaGe3G1 R K_d M n P q₀ →
        omega P.index = 3 →
        B ≤ n →
        ∃ q ∈ P.index.primeFactors, q₀ < q) ∧
    (∀ δ : ℝ, 0 < δ →
      ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          P.m.factorization q₀ = 2 →
          eulerGeneratorCofactor P q₀ = 1 →
          (radical n : ℝ) ≤ A * (n : ℝ) ^ (4 / 7 + δ)) ∧
    (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        1 ≤ (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ →
        n < B) ∧
    (∀ (n q₁ q₂ q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₁ < q₂ → q₂ < q₀ →
      P.index.primeFactors = {q₁, q₂, q₀} →
      q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      P.m.factorization q₀ = 3 →
      q₂ ∣ eulerGeneratorCofactor P q₀ →
      q₂ % 7 = 1 →
      (P.m.factorization q₂ = 1 ∨ P.m.factorization q₂ = 2) →
      (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 →
      (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0 →
      1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ →
      ¬ (q₁ ∣ eulerGeneratorCofactor P q₀) ∧
      (2 * P.m.factorization q₁ + 1).Prime ∧
      ∃ c₂ : ℕ, 1 ≤ c₂ ∧ c₂ ≤ 2 * P.m.factorization q₂ ∧
        eulerGeneratorCofactor P q₀ = q₂ ^ c₂) ∧
    (∀ B₀ : ℕ, ∃ B : ℕ, ∀ (R K_d M n : ℕ), Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        ResLockCOmegaGe3GGt1 R K_d M n P q₀ →
        omega P.index = 3 →
        (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
        P.m.factorization q₀ = 3 →
        B ≤ n →
        ∃ q₁ q₂ : ℕ, q₁ < q₂ ∧ q₂ < q₀ ∧ P.index.primeFactors = {q₁, q₂, q₀} ∧
          B₀ < (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ ∧
          B₀ < P.m.factorization q₁ ∧
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0 ∧
          ¬ (q₁ ∣ eulerGeneratorCofactor P q₀) ∧
          (2 * P.m.factorization q₁ + 1).Prime ∧
          ((P.m.factorization q₂ = 1 ∧
              (eulerGeneratorCofactor P q₀ = q₂ ∨ eulerGeneratorCofactor P q₀ = q₂ ^ 2)) ∨
           (P.m.factorization q₂ = 2 ∧
              eulerGeneratorCofactor P q₀ = q₂ ^ 4 ∧
              ¬ (q₀ ∣ P.s * P.v ^ 2) ∧ ¬ (q₂ ∣ P.s * P.v ^ 2) ∧ (P.s = 1 ∨ P.s = q₁)))) :=
  ⟨resLockC_g1_omega_three_not_qmax_of_effective_abc K hABC,
   fun δ hδ ↦ odd_perfect_h1_e0_two_g1_radical_four_sevenths_zero_poly K hABC δ hδ,
   e0_three_qmax_a2_pos_closed_of_effective_abc K hABC,
   fun _ _ _ _ hodd hperf P hα1 hq₁₂ hq₂₀ hpf hq₀ hp_dvd he3 hq₂g hq₂7 he₂ ha₀ ha₂ hb₁ ↦
     e0_three_qmax_a2_zero_not_q1_dvd_g_pure_nat hodd hperf P hα1 hq₁₂ hq₂₀ hpf hq₀ hp_dvd
       he3 hq₂g hq₂7 he₂ ha₀ ha₂ hb₁,
   fun B₀ ↦ resLockC_gt1_omega_three_qmax_e0_three_collapse_of_effective_abc K hABC B₀⟩

/-! ### Block 4 — Grand Unified `EffectiveABC + JointRadicalBound` Master Reduction -/

/-- **Grand Unified `EffectiveABC + JointRadicalBound` Structural Master**:
Under `JointRadicalBoundStmt` and `EffectiveABCConjectureStmt K`, for EVERY `δ > 0` and EVERY
`K₀ : ℕ`:
1. Formal anti-`IMP-12` refutation of naive Wall-2 shortcuts:
   `¬ MinimalJointRadicalException2Stmt ∧ ¬ MinimalJointRadicalException3Stmt`;
2. There exist ONE single `Rmax`, ONE single fixed family of nonzero polynomials `Poly r`
   (`1 ≤ r ≤ Rmax`, 100% independent of `ω(n), α, p, e₀, q₀`), ONE constant `A > 0`, and ONE
   threshold `B : ℕ` such that EVERY odd perfect number `n` off `Poly r = 0` satisfies
   simultaneously:
   - Universal smoothness: `(P.v : ℝ) ≤ A * n ^ δ` and `∀ r ∈ P.m.primeFactors, r ≤ A * n ^ δ`;
   - `α ≥ 5` Euler-prime bound: `(P.p : ℝ) ≤ A * n ^ (1 / (3 * P.α) + δ)` (and `P₁(n) ≤ A * n ^ δ`
     whenever `1 ≤ 3 * P.α * (δ / 2)`);
   - Universal quarter-power bound: `(nthLargestPrimeFactor n 1 : ℝ) ≤ A * n ^ (1 / 4 + δ)`;
   - Universal Lock B Dris escape (`B ≤ n ∧ 5 ≤ P.α ∧ P.m < P.p ^ P.α`):
     `K₀ < P.α`, `K₀ < |S₁^s|`, `K₀ < ω(P.s)`, and
     `∀ q ∈ S₁^s, v_p(σ(q²)) < P.α / max(2 * K₀, 200)`. -/
theorem odd_perfect_grand_jrb_abc_structural_master
    (hJ : JointRadicalBoundStmt) (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (δ : ℝ) (hδ : 0 < δ) (K₀ : ℕ) :
    (¬ MinimalJointRadicalException2Stmt ∧ ¬ MinimalJointRadicalException3Stmt) ∧
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ) (B : ℕ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        (((P.v : ℝ) ≤ A * (n : ℝ) ^ δ ∧
            ∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
          (5 ≤ P.α →
            (P.p : ℝ) ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ) ∧
            (1 ≤ 3 * (P.α : ℝ) * (δ / 2) →
              (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ)) ∧
          ((nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ (1 / 4 + δ)) ∧
          (B ≤ n → 5 ≤ P.α → P.m < P.p ^ P.α →
            K₀ < P.α ∧
            K₀ < (eulerPreimagesSqfreeS P).card ∧
            K₀ < omega P.s ∧
            ∀ q ∈ eulerPreimagesSqfreeS P,
              ((σ 1 (q ^ 2)).factorization P.p : ℝ) <
                (P.α : ℝ) / ((max (2 * K₀) 200 : ℕ) : ℝ))) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  refine ⟨not_minimalJointRadicalException2_and_3, ?_⟩
  obtain ⟨R₁, P₁, A₁, hP₁, hA₁, hvm⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ δ hδ
  obtain ⟨R₂, P₂, A₂, hP₂, hA₂, hp5⟩ :=
    opn_alpha_ge_five_euler_prime_bound_of_joint_radical hJ δ hδ
  obtain ⟨R₃, P₃, A₃, hP₃, hA₃, hqtr⟩ :=
    odd_perfect_largest_prime_quarter_plus_delta_of_jrb hJ δ hδ
  obtain ⟨R₄, P₄, B, hP₄, hdris⟩ :=
    lock_b_dris_uniform_escape_of_joint_radical hJ K hABC K₀
  set Rmax : ℕ := max (max R₁ R₂) (max R₃ R₄)
  let Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ :=
    fun r ↦
      (if r ≤ R₁ then P₁ r else 1) * (if r ≤ R₂ then P₂ r else 1) *
      ((if r ≤ R₃ then P₃ r else 1) * (if r ≤ R₄ then P₄ r else 1))
  obtain ⟨hPoly_ne, hPoly_split⟩ :=
    unify_four_poly_families_ftzj R₁ P₁ hP₁ R₂ P₂ hP₂ R₃ P₃ hP₃ R₄ P₄ hP₄
  set A : ℝ := max (max A₁ A₂) A₃
  have hA₁_le : A₁ ≤ A := le_trans (le_max_left A₁ A₂) (le_max_left _ A₃)
  have hA₂_le : A₂ ≤ A := le_trans (le_max_right A₁ A₂) (le_max_left _ A₃)
  have hA₃_le : A₃ ≤ A := le_max_right _ A₃
  have hA_pos : 0 < A := lt_of_lt_of_le hA₁ hA₁_le
  refine ⟨Rmax, Poly, A, B, hPoly_ne, hA_pos, fun n hodd hperf P ↦ ?_⟩
  refine or_iff_not_imp_right.mpr fun hno_poly_all ↦ ?_
  have hno_poly : ∀ (r : ℕ), 1 ≤ r → r ≤ Rmax →
      ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly r) ≠ 0 := fun r hr1 hr_le q hq_inj hq_mem hq_ex hzero ↦
    hno_poly_all ⟨r, hr1, hr_le, q, hq_inj, hq_mem, hq_ex, hzero⟩
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpart1 : (P.v : ℝ) ≤ A * (n : ℝ) ^ δ ∧
      ∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ δ := by
    rcases hvm n hodd hperf P with ⟨hv, hm⟩ | ⟨r, hr1, hrR, q, hq_inj, hq_mem, hq_ex, hzero⟩
    · refine ⟨le_trans hv (mul_le_mul_of_nonneg_right hA₁_le (Real.rpow_nonneg hn_nn _)),
        fun r hr ↦ le_trans (hm r hr) (mul_le_mul_of_nonneg_right hA₁_le (Real.rpow_nonneg hn_nn _))⟩
    · exfalso
      have hrM : r ≤ Rmax := le_trans hrR (le_trans (le_max_left R₁ R₂) (le_max_left _ _))
      exact (hPoly_split r _ (hno_poly r hr1 hrM q hq_inj hq_mem hq_ex)).1 hrR hzero
  have hpart2 : 5 ≤ P.α →
      (P.p : ℝ) ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ) ∧
      (1 ≤ 3 * (P.α : ℝ) * (δ / 2) → (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ) := by
    intro hα5
    rcases hp5 n hodd hperf P hα5 with ⟨hp_le, hP1⟩ | ⟨r, hr1, hrR, q, hq_inj, hq_mem, hq_ex, hzero⟩
    · refine ⟨le_trans hp_le (mul_le_mul_of_nonneg_right hA₂_le (Real.rpow_nonneg hn_nn _)),
        fun hcond ↦ le_trans (hP1 hcond)
          (mul_le_mul_of_nonneg_right hA₂_le (Real.rpow_nonneg hn_nn _))⟩
    · exfalso
      have hrM : r ≤ Rmax := le_trans hrR (le_trans (le_max_right R₁ R₂) (le_max_left _ _))
      exact (hPoly_split r _ (hno_poly r hr1 hrM q hq_inj hq_mem hq_ex)).2.1 hrR hzero
  have hpart3 : (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ (1 / 4 + δ) := by
    rcases hqtr n hodd hperf P.p P.α P.m P.hp_prime P.hcop P.hp4 P.hα4 P.hn_eq with
      hP1 | ⟨r, hr1, hrR, q, hq_inj, hq_mem, hq_ex, hzero⟩
    · exact le_trans hP1 (mul_le_mul_of_nonneg_right hA₃_le (Real.rpow_nonneg hn_nn _))
    · exfalso
      have hrM : r ≤ Rmax := le_trans hrR (le_trans (le_max_left R₃ R₄) (le_max_right _ _))
      exact (hPoly_split r _ (hno_poly r hr1 hrM q hq_inj hq_mem hq_ex)).2.2.1 hrR hzero
  have hpart4 : B ≤ n → 5 ≤ P.α → P.m < P.p ^ P.α →
      K₀ < P.α ∧
      K₀ < (eulerPreimagesSqfreeS P).card ∧
      K₀ < omega P.s ∧
      ∀ q ∈ eulerPreimagesSqfreeS P,
        ((σ 1 (q ^ 2)).factorization P.p : ℝ) <
          (P.α : ℝ) / ((max (2 * K₀) 200 : ℕ) : ℝ) := by
    intro hBn hα5 hm_lt
    rcases hdris n hodd hperf hBn P hα5 hm_lt with
      hok | ⟨r, hr1, hrR, q, hq_inj, hq_mem, hq_ex, hzero⟩
    · exact hok
    · exfalso
      have hrM : r ≤ Rmax := le_trans hrR (le_trans (le_max_right R₃ R₄) (le_max_right _ _))
      exact (hPoly_split r _ (hno_poly r hr1 hrM q hq_inj hq_mem hq_ex)).2.2.2 hrR hzero
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Block 5 — Anti-Spoof Filter (`descartesSpoof_flat_locks_tightened_filter`) -/

/-- **Pure-`ℕ` Anti-Spoof Filter for `FlatLocksTightenedZeroPolyAndJRB`**:
Certifies Descartes' spoof `N = 198585576189 = 22021 * 3003^2` (`radical N = 3480477`,
`22021` composite, `N < 10^12 < 10^2200`) together with the exact Ochem–Rao threshold products
(`79 * 27 = 2133 ≤ 2200`, `51 * 43 = 2193 ≤ 2200`, `209 * 10 = 2090 ≤ 2200`) and the upstream
anti-spoof certificates of `LockBAlphaFiveCompleteZeroPoly`, `LockCOmegaThreeZeroPolyClosure`,
`LockBGeneralDrisJointRadical`, and `AssemblyStatus`. -/
theorem descartesSpoof_flat_locks_tightened_filter :
    let N := (spoofValue descartesSpoof).natAbs
    (IsSpoofPerfect descartesSpoof ∧
      N = 198585576189 ∧ radical N = 3480477 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N) ∧
    (N < 10 ^ 12 ∧ 10 ^ 12 < 10 ^ 2200) ∧
    (79 * 27 ≤ 2200 ∧ 51 * 43 ≤ 2200 ∧ 209 * 10 ≤ 2200) ∧
    (Nat.Prime 19 ∧ 19 % 4 = 3 ∧ 19 ∣ 7 ^ 2 + 7 + 1 ∧ 7 ^ 2 ∣ σ 1 (19 ^ 5)) ∧
    (Nat.Prime 1093 ∧ 1093 = ∑ i ∈ Finset.range 7, 3 ^ i) ∧
    (Nat.Prime 19531 ∧ 19531 = ∑ i ∈ Finset.range 7, 5 ^ i) ∧
    (∀ m : ℕ, (2 ^ (6 * m + 1) + 1) % 9 = 3) ∧
    (3 ^ (5 - 3) < 5 ^ 3 ∧ 13 ^ 3 < 3 ^ (13 - 3)) := by
  have hN_eq : (spoofValue descartesSpoof).natAbs = 198585576189 :=
    descartesSpoof_assembly_status_filter.1.1
  have hN_lt12 : (spoofValue descartesSpoof).natAbs < 10 ^ 12 := by
    rw [hN_eq]; norm_num
  have h12_lt2200 : 10 ^ 12 < 10 ^ 2200 :=
    pow_lt_pow_right₀ (by decide : 1 < 10) (by decide : 12 < 2200)
  exact ⟨⟨descartesSpoof_lockB_alpha5_complete_zero_poly_filter.1,
      hN_eq,
      descartesSpoof_assembly_status_filter.1.2.2.2,
      descartesSpoof_assembly_status_filter.1.2.1,
      descartesSpoof_assembly_status_filter.1.2.2.1⟩,
    ⟨hN_lt12, h12_lt2200⟩,
    ⟨by decide, by decide, by decide⟩,
    descartesSpoof_lockB_alpha5_complete_zero_poly_filter.2.2.2.1,
    descartesSpoof_lockC_omega3_zero_poly_filter.2.1,
    descartesSpoof_lockC_omega3_zero_poly_filter.2.2.1,
    descartesSpoof_lockC_omega3_zero_poly_filter.2.2.2,
    descartesSpoof_lockB_general_dris_filter.2.2.2.1⟩

end Strategy.Proofs

end
