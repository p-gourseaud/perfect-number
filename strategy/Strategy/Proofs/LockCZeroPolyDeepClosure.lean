module

public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LockCOmegaThreeZeroPolyClosure
public import Strategy.Proofs.LockCEoThreeQmaxTight
public import Strategy.Proofs.LockCOmegaThreeEoFourAllQ0Complete
public import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10
public import Strategy.Proofs.FlatLocksTightenedZeroPolyAndJRB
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.CanonicalForm
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCOmegaThreeEoFourComplete
import Strategy.Proofs.MultiComponentABC
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds

/-!
# Lock C (`ω(d) = 3`) — Zero-`Poly` Deep Closure, Universal Granville–Belyi, `H1` Atlas, & Dim-2 Vojta

Formalizes in Lean `v4.37.0` + Mathlib `v4.37.0` (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global typeclass instances [`IMP-06`], strictly anti-`IMP-12`, zero warnings):

1. **Block 1 (`UNIVERSAL-BELYI-1`)**: `granville_rad_sigma_add_const_of_effective_abc` —
   1-line universal Granville–Belyi theorem via `G_{d,g}(X) = (X^d + g X)^(d - 1)` (`d = 2*e + 1`)
   yielding `q^(2e - δ) < C rad((q - 1)(σ(q^(2e)) + g))` and `q^(2e - 1 - δ) < C rad(σ(q^(2e)) + g)`
   for ALL `e ≥ 1, g ≥ 1` at 0 `Poly` (`EffectiveABC` alone).
2. **Block 2 (`L6-Sector2Eb1Ab1PureNat`)**: `lock_c_sector2_eb1_e31_mutual_phi3_impossible_pure_nat` —
   100% pure-`ℕ` Reciprocal-`Φ₃` Vieta-jumping kill of Sector 2 (`u ≥ 0, a₀ ≥ 1, b ∈ {1, 2}`).
3. **Block 3 (`V5S-4C(iii)` Unconditional Promotion)**:
   `lock_c_e0_three_qmax_q0_dvd_v_even_pow_impossible_unconditional` — 3-line pure-`ℕ` elimination
   of `q₀^2 - q₀ - 1 = q₂^(2*k)` (`q₀ ≥ 5, q₂ ≥ 3, k ≥ 1`).
4. **Block 4 (`L8` — Total 0-`Poly` Closure of `ω(d) = 3`)**:
   `lock_c_omega_three_g1_total_zero_poly_closure` (closes ALL `ω(d) = 3` in `ResLockCOmegaGe3G1`)
   and `lock_c_omega_three_bounded_g_total_zero_poly_closure` (closes ALL bounded `g ≤ G₀` in
   `ResLockCOmegaGe3GGt1 ∧ ω(d) = 3`).
5. **Block 5 (`H1-UNIVERSAL-RADICAL-ATLAS`)**:
   `odd_perfect_h1_fixed_e_bounded_g_radical_and_top_prime_atlas_zero_poly` — universal 0-`Poly`
   `H1 (e₀ = e ≥ 2, g ≤ G₀)` radical (`2e/(4e - 1) + δ`) and top-prime (`e/(4e - 1) + δ`) atlas.
6. **Block 6 (`L9-LockCEo3Dim2Vojta`)**:
   `lock_c_omega_three_e0_three_qmax_dim2_vojta_closure` — dimension-2 `MinimalVojtaBelyiDim2Stmt`
   closure of ALL `ω(d) = 3, e₀ = 3, q₀ = q_max` (`g > 1`) off the fixed finite curve family.
7. **Block 7 (Anti-Spoof Filter)**: `descartesSpoof_lockC_deep_closure_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Block 0 — Private Arithmetic & Polynomial Helpers (`_lcdc`) -/

private theorem radical_pos_lcdc (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_lcdc {a M : ℕ} (hM : 0 < M)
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

private theorem radical_mul_le_left_mul_radical_lcdc {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    radical (a * b) ≤ a * radical b := by
  refine radical_le_of_prime_dvd_lcdc (Nat.mul_pos ha (radical_pos_lcdc b)) fun r hr hpd ↦ ?_
  rcases hr.dvd_mul.mp hpd with hra | hrb
  · exact dvd_mul_of_dvd_left hra _
  · refine dvd_mul_of_dvd_right ?_ _
    unfold radical
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hr, hrb, hb.ne'⟩)

private theorem isCoprime_mul_derivative_lcdc {f g : Polynomial ℚ}
    (hf : IsCoprime f (Polynomial.derivative f))
    (hg : IsCoprime g (Polynomial.derivative g))
    (hfg : IsCoprime f g) :
    IsCoprime (f * g) (Polynomial.derivative (f * g)) := by
  rw [Polynomial.derivative_mul]
  refine IsCoprime.mul_left ?_ ?_
  · rcases hf.mul_right hfg with ⟨A, B, hAB⟩
    exact ⟨A - B * Polynomial.derivative g, B, by linear_combination hAB⟩
  · rcases hfg.symm.mul_right hg with ⟨A, B, hAB⟩
    exact ⟨A - B * Polynomial.derivative f, B, by linear_combination hAB⟩

private theorem squarefree_of_isCoprime_derivative_lcdc {f : Polynomial ℚ}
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

private theorem critIn_mono_lcdc {Φ : Polynomial ℚ} {S T : Finset ℚ} (hST : S ⊆ T)
    (h : CritIn Φ S) : CritIn Φ T := by
  rcases h with ⟨m, hm⟩
  exact ⟨m, dvd_trans hm (pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset S T _ hST) m)⟩

private theorem critIn_comp_affine_lcdc {Φ : Polynomial ℚ} {S : Finset ℚ} {a b : ℚ}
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
      Polynomial.C a * (Φ - Polynomial.C s) := fun s ↦ by
    rw [hL_comp, map_add, map_mul]; ring
  have hL_deriv : Polynomial.derivative (L.comp Φ) = Polynomial.C a * Polynomial.derivative Φ := by
    rw [hL_comp, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_C, add_zero]
  have hL_deg : (L.comp Φ).natDegree = Φ.natDegree := by
    rw [hL_comp]
    by_cases hΦ0 : Φ.natDegree = 0
    · have hΦc : Φ = Polynomial.C (Φ.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hΦ0
      rw [hΦ0, hΦc, ← map_mul, ← map_add, Polynomial.natDegree_C]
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

private theorem poly_sub_eval_dvd_comp_lcdc (B Ψ : Polynomial ℚ) (s : ℚ) :
    Ψ - Polynomial.C s ∣ B.comp Ψ - Polynomial.C (B.eval s) := by
  have hdvd : Polynomial.X - Polynomial.C s ∣ B - Polynomial.C (B.eval s) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨Q.comp Ψ, ?_⟩
  have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp Ψ) hQ
  simpa only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp]
    using hcomp

private theorem critIn_belyi_step_lcdc {Ψ : Polynomial ℚ} {S : Finset ℚ} {a b : ℕ}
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
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self Ψ (by omega)) _) _
  have h1Ψ_dvd_BΨ : 1 - Ψ ∣ B.comp Ψ := by
    rw [hBΨ_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self (1 - Ψ) (by omega)) _
  have hlin_dvd_BΨ1 : Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ ∣ B.comp Ψ - 1 := by
    have hd := poly_sub_eval_dvd_comp_lcdc B Ψ r
    rw [hB_evalr, Polynomial.C_1] at hd
    have hlin_eq : Polynomial.C (a : ℚ) - Polynomial.C (a + b : ℚ) * Ψ =
        -Polynomial.C (a + b : ℚ) * (Ψ - Polynomial.C r) := by
      have har : (a + b : ℚ) * r = (a : ℚ) := mul_div_cancel₀ (a : ℚ) hab_pos.ne'
      have hC : Polynomial.C (a + b : ℚ) * Polynomial.C r = Polynomial.C (a : ℚ) := by
        rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), har]
      rw [mul_sub]
      linear_combination -hC
    rw [hlin_eq]
    have hunit : IsUnit (-Polynomial.C (a + b : ℚ)) :=
      isUnit_iff_exists_inv.mpr ⟨-Polynomial.C (a + b : ℚ)⁻¹, by
        rw [neg_mul_neg, ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ),
          mul_inv_cancel₀ hab_pos.ne', Polynomial.C_1]⟩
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
    have hcomb := dvd_trans hprod_dvd (pow_dvd_pow P_T (by omega : a - 1 + (b - 1) + 1 ≤ a + b))
    rw [mul_assoc (Polynomial.C c), mul_assoc (Polynomial.C c)]
    exact hunit.mul_left_dvd.mpr hcomb
  have hΨ'_dvd : ∃ k : ℕ, Polynomial.derivative Ψ ∣ P_T ^ k := by
    rcases hΨ with ⟨m, hm⟩
    have hprod_S : ∏ s ∈ S, (Ψ - Polynomial.C s) ∣ P_T ^ S.card := by
      have h1 : ∏ s ∈ S, (Ψ - Polynomial.C s) ∣ ∏ _s ∈ S, P_T := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun s hs ↦ ?_
        exact dvd_trans (poly_sub_eval_dvd_comp_lcdc B Ψ s)
          (Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem B.eval hs))
      rwa [Finset.prod_const] at h1
    exact ⟨S.card * m, dvd_trans hm (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hprod_S m)⟩
  have hcrit : CritIn (B.comp Ψ) T := by
    rcases hΨ'_dvd with ⟨k, hk⟩
    refine ⟨a + b + k, ?_⟩
    rw [Polynomial.derivative_comp, pow_add, mul_comm]
    exact mul_dvd_mul hB'comp_dvd hk
  exact ⟨hcrit, hcard, hcomp_deg, poly_sub_eval_dvd_comp_lcdc B Ψ⟩

private theorem critIn_reduce_by_one_lcdc {Ψ F : Polynomial ℚ} {S : Finset ℚ} {s₀ : ℚ}
    (hS3 : 3 ≤ S.card) (hs₀ : s₀ ∈ S) (hF : F ∣ Ψ - Polynomial.C s₀) (hΨ : CritIn Ψ S) :
    ∃ (Ψ₁ : Polynomial ℚ) (S₁ : Finset ℚ) (s₁ : ℚ),
      CritIn Ψ₁ S₁ ∧ S₁.card ≤ S.card - 1 ∧ Ψ.natDegree ≤ Ψ₁.natDegree ∧
      s₁ ∈ S₁ ∧ F ∣ Ψ₁ - Polynomial.C s₁ := by
  have h3 : ∃ x y z : ℚ, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x < y ∧ y < z := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega)
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega)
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
  obtain ⟨hcritL, hdegL, hsubL⟩ := critIn_comp_affine_lcdc (a := d) (b := b_aff) hd_ne hΨ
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
    critIn_belyi_step_lcdc haN_pos hbN_pos h0_SL h1_SL hr_SL hcritL
  set c : ℚ := ((aN + bN : ℚ) ^ (aN + bN)) / ((aN : ℚ) ^ aN * (bN : ℚ) ^ bN)
  set B : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ aN * (1 - Polynomial.X) ^ bN
  refine ⟨B.comp ΨL, SL.image B.eval, B.eval (d * s₀ + b_aff), hcritB, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hdegB, hdegL]; exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Finset.mem_image_of_mem B.eval (Finset.mem_image_of_mem _ hs₀)
  · have hF_L : F ∣ ΨL - Polynomial.C (d * s₀ + b_aff) := by
      rw [hsubL s₀]; exact dvd_mul_of_dvd_right hF _
    exact dvd_trans hF_L (hdvdB (d * s₀ + b_aff))

private theorem poly_derivative_ne_zero_of_pos_deg_lcdc {p : Polynomial ℚ} (hp : 1 ≤ p.natDegree) :
    Polynomial.derivative p ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun f : Polynomial ℚ ↦ f.coeff (p.natDegree - 1)) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hp] at hcoeff
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hp0; rw [hp0, Polynomial.natDegree_zero] at hp; omega)
  have hdeg_ne : ((p.natDegree : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hlc hdeg_ne
    (by simpa only [Nat.cast_sub hp, Nat.cast_one, sub_add_cancel] using hcoeff)

private theorem poly_isUnit_of_natDegree_zero_lcdc {p : Polynomial ℚ} (hp : p ≠ 0)
    (hd : p.natDegree = 0) : IsUnit p := by
  set c0 : ℚ := p.coeff 0
  have heq : p = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc : c0 ≠ 0 := fun h0 ↦ hp (by rw [heq, h0, Polynomial.C_0])
  refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C c0⁻¹, ?_⟩
  rw [heq, ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_inv_cancel₀ hc, Polynomial.C_1]

private theorem poly_gcd_isCoprime_quotients_lcdc {a b : Polynomial ℚ} (ha : a ≠ 0) :
    let g := EuclideanDomain.gcd a b
    ∃ r s : Polynomial ℚ, g ≠ 0 ∧ a = g * r ∧ b = g * s ∧ IsCoprime r s := by
  intro g
  have hg_ne : g ≠ 0 := fun h0 ↦ ha ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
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

private theorem poly_dvd_pow_of_dvd_deriv_mul_lcdc :
    ∀ (n : ℕ) (g R : Polynomial ℚ), g ≠ 0 → g.natDegree ≤ n →
      g ∣ Polynomial.derivative g * R → g ∣ R ^ n := by
  intro n
  induction n with
  | zero =>
    intro g R hg hdeg _
    exact (poly_isUnit_of_natDegree_zero_lcdc hg (by omega)).dvd
  | succ n ih =>
    intro g R hg hdeg hdvd
    by_cases hg0 : g.natDegree = 0
    · exact (poly_isUnit_of_natDegree_zero_lcdc hg hg0).dvd
    · have hg'_ne : Polynomial.derivative g ≠ 0 :=
        poly_derivative_ne_zero_of_pos_deg_lcdc (by omega)
      obtain ⟨r, s, hd_ne, hgr, hg's, hcop_rs⟩ :=
        poly_gcd_isCoprime_quotients_lcdc (b := Polynomial.derivative g) hg
      set d := EuclideanDomain.gcd g (Polynomial.derivative g)
      have hr_dvd_R : r ∣ R := by
        have h1 : d * r ∣ d * (s * R) := by rw [← mul_assoc, ← hg's, ← hgr]; exact hdvd
        rcases h1 with ⟨w, hw⟩
        exact hcop_rs.dvd_of_dvd_mul_left ⟨w, mul_left_cancel₀ hd_ne (by linear_combination hw)⟩
      have hd_dvd_d'R : d ∣ Polynomial.derivative d * R := by
        have hd_g' : d ∣ Polynomial.derivative g := ⟨s, hg's⟩
        rw [hgr, Polynomial.derivative_mul] at hd_g'
        exact dvd_trans ((dvd_add_left (dvd_mul_right d _)).mp hd_g') (mul_dvd_mul_left _ hr_dvd_R)
      have hd_deg : d.natDegree ≤ n := by
        have h1 := Polynomial.natDegree_le_of_dvd ⟨s, hg's⟩ hg'_ne
        have h2 := Polynomial.natDegree_derivative_le g
        omega
      rw [hgr, pow_succ]
      exact mul_dvd_mul (ih d R hd_ne hd_deg hd_dvd_d'R) hr_dvd_R

private theorem poly_squarefree_dvd_of_dvd_pow_lcdc {F Q : Polynomial ℚ} {k : ℕ}
    (hsq : Squarefree F) (hF : F ≠ 0) (hdvd : F ∣ Q ^ k) : F ∣ Q := by
  obtain ⟨F₁, Q₁, _, hFg, hQg, hcop_FQ⟩ := poly_gcd_isCoprime_quotients_lcdc (b := Q) hF
  set g := EuclideanDomain.gcd F Q
  have hF1_dvd_gpow : F₁ ∣ g ^ k := by
    have h1 : F₁ ∣ Q ^ k := dvd_trans ⟨g, by rw [hFg, mul_comm]⟩ hdvd
    rw [hQg, mul_pow] at h1
    exact (hcop_FQ.pow_right (n := k)).dvd_of_dvd_mul_right h1
  have hF1_ne : F₁ ≠ 0 := fun h0 ↦ hF (by rw [hFg, h0, mul_zero])
  have hcop_F1g : IsCoprime F₁ g := by
    obtain ⟨u, v, _, hF1d, hgd, _⟩ := poly_gcd_isCoprime_quotients_lcdc (b := g) hF1_ne
    set d := EuclideanDomain.gcd F₁ g
    have hdu : IsUnit d := hsq d (by rw [hFg, hF1d, hgd]; exact ⟨v * u, by ring⟩)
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

private theorem poly_rad_deg_bound_of_critIn_zero_one_gen_lcdc
    {Φ F : Polynomial ℚ} {d : ℕ} (hd2 : 2 ≤ d) (hdegΦ : d ≤ Φ.natDegree)
    (hcrit : CritIn Φ {0, 1}) (hF_deg : F.natDegree = d)
    (hF_sq : Squarefree F) (hF_dvd : F ∣ Φ * (1 - Φ)) :
    let M := Φ.natDegree
    ∃ R₀ R₁ H : Polynomial ℚ,
      R₀ ≠ 0 ∧ R₁ ≠ 0 ∧ H ≠ 0 ∧
      Φ ∣ R₀ ^ (M + 1) ∧ (1 - Φ) ∣ R₁ ^ (M + 1) ∧
      R₀ * R₁ = F * H ∧ H.natDegree ≤ M + 1 - d := by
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
  have hΦ'_ne : Polynomial.derivative Φ ≠ 0 := poly_derivative_ne_zero_of_pos_deg_lcdc (by omega)
  have hΦ'_deg : (Polynomial.derivative Φ).natDegree = M - 1 := by
    have hle := Polynomial.natDegree_derivative_le Φ
    have hge : M - 1 ≤ (Polynomial.derivative Φ).natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ M)]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hΦ_ne) (by positivity)
    omega
  obtain ⟨R₀, S₀, hg0_ne, hΦ_eq, hΦ'0_eq, hcop_R0S0⟩ :=
    poly_gcd_isCoprime_quotients_lcdc (b := Polynomial.derivative Φ) hΦ_ne
  set g₀ := EuclideanDomain.gcd Φ (Polynomial.derivative Φ)
  have h1Φ'_eq : Polynomial.derivative (1 - Φ) = -Polynomial.derivative Φ := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub]
  obtain ⟨R₁, S₁, hg1_ne, h1Φ_eq, h1Φ'_eq', hcop_R1S1⟩ :=
    poly_gcd_isCoprime_quotients_lcdc (b := Polynomial.derivative (1 - Φ)) h1Φ_ne
  set g₁ := EuclideanDomain.gcd (1 - Φ) (Polynomial.derivative (1 - Φ))
  have hR0_ne : R₀ ≠ 0 := fun h0 ↦ hΦ_ne (by rw [hΦ_eq, h0, mul_zero])
  have hR1_ne : R₁ ≠ 0 := fun h0 ↦ h1Φ_ne (by rw [h1Φ_eq, h0, mul_zero])
  have hg0_pow : g₀ ∣ R₀ ^ g₀.natDegree := by
    refine poly_dvd_pow_of_dvd_deriv_mul_lcdc g₀.natDegree g₀ R₀ hg0_ne le_rfl ?_
    have hd : g₀ ∣ Polynomial.derivative Φ := ⟨S₀, hΦ'0_eq⟩
    rw [hΦ_eq, Polynomial.derivative_mul] at hd
    exact (dvd_add_left (dvd_mul_right g₀ _)).mp hd
  have hg1_pow : g₁ ∣ R₁ ^ g₁.natDegree := by
    refine poly_dvd_pow_of_dvd_deriv_mul_lcdc g₁.natDegree g₁ R₁ hg1_ne le_rfl ?_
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
  have hΦ'_dvd_g0g1 : Polynomial.derivative Φ ∣ g₀ * g₁ := by
    rcases hcrit with ⟨m, hm⟩
    have hprod01 : (∏ s ∈ ({0, 1} : Finset ℚ), (Φ - Polynomial.C s)) = -(Φ * (1 - Φ)) := by
      rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, Polynomial.C_0, Polynomial.C_1,
        sub_zero]; ring
    rw [hprod01, neg_pow, mul_pow] at hm
    have hΦ'_dvd_mul : Polynomial.derivative Φ ∣ Φ ^ m * (1 - Φ) ^ m := by
      rcases hm with ⟨w, hw⟩
      exact ⟨(-1) ^ m * w, by
        have h1 : (-1 : Polynomial ℚ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
        calc Φ ^ m * (1 - Φ) ^ m = ((-1) ^ m * (-1) ^ m) * (Φ ^ m * (1 - Φ) ^ m) := by rw [h1, one_mul]
          _ = (-1) ^ m * ((-1) ^ m * (Φ ^ m * (1 - Φ) ^ m)) := by ring
          _ = (-1) ^ m * (Polynomial.derivative Φ * w) := by rw [hw]
          _ = Polynomial.derivative Φ * ((-1) ^ m * w) := by ring⟩
    obtain ⟨d₁, a₁, hd0_ne, hΦ'd0, hΦmd0, hcop_d1a1⟩ :=
      poly_gcd_isCoprime_quotients_lcdc (b := Φ ^ m) hΦ'_ne
    set d₀ := EuclideanDomain.gcd (Polynomial.derivative Φ) (Φ ^ m)
    have hd1_dvd_1Φm : d₁ ∣ (1 - Φ) ^ m := by
      have h1 : d₀ * d₁ ∣ d₀ * (a₁ * (1 - Φ) ^ m) := by
        rw [← mul_assoc, ← hΦmd0, ← hΦ'd0]; exact hΦ'_dvd_mul
      rcases h1 with ⟨w, hw⟩
      exact hcop_d1a1.dvd_of_dvd_mul_left ⟨w, mul_left_cancel₀ hd0_ne (by linear_combination hw)⟩
    have hd0_dvd_g0 : d₀ ∣ g₀ := by
      have hd0_Φ' : d₀ ∣ g₀ * S₀ := hΦ'0_eq ▸ ⟨d₁, hΦ'd0⟩
      have hd0_R0 : d₀ ∣ R₀ ^ ((M + 1) * m) := by
        rw [pow_mul]; exact dvd_trans ⟨a₁, hΦmd0⟩ (pow_dvd_pow_of_dvd hΦ_dvd_R0pow m)
      have hcop_d0S0 : IsCoprime d₀ S₀ := by
        rcases hcop_R0S0.pow_left (m := (M + 1) * m) with ⟨u, v, huv⟩
        rcases hd0_R0 with ⟨w, hw⟩
        exact ⟨u * w, v, by linear_combination huv - u * hw⟩
      exact hcop_d0S0.dvd_of_dvd_mul_right hd0_Φ'
    have hd1_dvd_g1 : d₁ ∣ g₁ := by
      have hd1_1Φ' : d₁ ∣ g₁ * S₁ := by
        rw [← h1Φ'_eq', h1Φ'_eq]; exact ⟨-d₀, by rw [hΦ'd0]; ring⟩
      have hd1_R1 : d₁ ∣ R₁ ^ ((M + 1) * m) := by
        rw [pow_mul]; exact dvd_trans hd1_dvd_1Φm (pow_dvd_pow_of_dvd h1Φ_dvd_R1pow m)
      have hcop_d1S1 : IsCoprime d₁ S₁ := by
        rcases hcop_R1S1.pow_left (m := (M + 1) * m) with ⟨u, v, huv⟩
        rcases hd1_R1 with ⟨w, hw⟩
        exact ⟨u * w, v, by linear_combination huv - u * hw⟩
      exact hcop_d1S1.dvd_of_dvd_mul_right hd1_1Φ'
    rw [hΦ'd0]
    exact mul_dvd_mul hd0_dvd_g0 hd1_dvd_g1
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
  have hF_ne : F ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hF_dvd_R01 : F ∣ R₀ * R₁ := by
    refine poly_squarefree_dvd_of_dvd_pow_lcdc hF_sq hF_ne (k := M + 1) ?_
    rw [mul_pow]
    exact dvd_trans hF_dvd (mul_dvd_mul hΦ_dvd_R0pow h1Φ_dvd_R1pow)
  rcases hF_dvd_R01 with ⟨H, hH⟩
  have hH_ne : H ≠ 0 := fun h0 ↦ mul_ne_zero hR0_ne hR1_ne (by rw [hH, h0, mul_zero])
  have hH_deg : H.natDegree ≤ M + 1 - d := by
    have h1 : F.natDegree + H.natDegree = (R₀ * R₁).natDegree := by
      rw [← Polynomial.natDegree_mul hF_ne hH_ne, ← hH]
    omega
  exact ⟨R₀, R₁, H, hR0_ne, hR1_ne, hH_ne, hΦ_dvd_R0pow, h1Φ_dvd_R1pow, hH, hH_deg⟩

private theorem poly_clear_denoms_lcdc (P : Polynomial ℚ) :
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

private theorem int_natAbs_finset_sum_le_lcdc {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private theorem poly_int_eval_upper_bound_lcdc (P : Polynomial ℤ) :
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
      ≤ ∑ i ∈ P.support, (P.coeff i * (q : ℤ) ^ i).natAbs := int_natAbs_finset_sum_le_lcdc _ _
    _ = ∑ i ∈ P.support, (P.coeff i).natAbs * q ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    _ ≤ ∑ i ∈ P.support, (P.coeff i).natAbs * q ^ P.natDegree :=
        Finset.sum_le_sum fun i hi ↦
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (Polynomial.le_natDegree_of_mem_supp i hi))
    _ = (∑ i ∈ P.support, (P.coeff i).natAbs) * q ^ P.natDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ C * q ^ P.natDegree := Nat.mul_le_mul_right _ (by omega)

private theorem poly_int_eval_lower_bound_lcdc (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (B : ℕ) :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      q ^ P.natDegree ≤ 2 * (P.eval (q : ℤ)).natAbs ∧ B < (P.eval (q : ℤ)).natAbs := by
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hd; omega
  have hlc_pos : 1 ≤ P.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  obtain ⟨Ce, _, hCe⟩ := poly_int_eval_upper_bound_lcdc P.eraseLead
  have herase_deg : P.eraseLead.natDegree ≤ P.natDegree - 1 := by
    by_cases he0 : P.eraseLead = 0
    · rw [he0, Polynomial.natDegree_zero]; omega
    · rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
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
  exact ⟨by omega, by omega⟩

private theorem poly_int_eval_ne_zero_large_lcdc (P : Polynomial ℤ) (hP : P ≠ 0) :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → P.eval (q : ℤ) ≠ 0 := by
  by_cases hd : P.natDegree = 0
  · refine ⟨3, le_rfl, fun q _ ↦ ?_⟩
    have hPc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by rw [hPc, h0, Polynomial.C_0])
    rw [hPc, Polynomial.eval_C]; exact hc
  · obtain ⟨Q, hQ3, hQ⟩ := poly_int_eval_lower_bound_lcdc P (by omega) 0
    exact ⟨Q, hQ3, fun q hq h0 ↦ by have := (hQ q hq).2; rw [h0] at this; simp at this⟩

/-! ### Block 1 (`UNIVERSAL-BELYI-1`) — 1-Line Universal Granville–Belyi for ALL `e ≥ 1, g ≥ 1` -/

private theorem universal_belyi_tower_lcdc (e g : ℕ) (he : 1 ≤ e) (hg : 1 ≤ g) :
    let d : ℕ := 2 * e + 1
    let F : Polynomial ℚ :=
      Polynomial.X ^ d + Polynomial.C (g : ℚ) * Polynomial.X - Polynomial.C ((g + 1 : ℚ))
    ∃ Φ : Polynomial ℚ,
      d ≤ Φ.natDegree ∧ CritIn Φ {0, 1} ∧ F ∣ Φ * (1 - Φ) := by
  intro d F
  have hd3 : 3 ≤ d := by omega
  have hdm1 : 2 ≤ d - 1 := by omega
  have hdm2 : 1 ≤ d - 2 := by omega
  have hg_pos : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have hdm1_pos : (0 : ℚ) < ((d - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  set U : Polynomial ℚ := Polynomial.X ^ d + Polynomial.C (g : ℚ) * Polynomial.X
  set G : Polynomial ℚ := U ^ (d - 1)
  have hU_lt : (Polynomial.C (g : ℚ) * Polynomial.X).degree <
      ((Polynomial.X : Polynomial ℚ) ^ d).degree := by
    rw [Polynomial.degree_X_pow,
      show Polynomial.C (g : ℚ) * Polynomial.X = Polynomial.C (g : ℚ) * Polynomial.X ^ 1 by simp,
      Polynomial.degree_C_mul_X_pow 1 hg_pos.ne']
    exact WithBot.coe_lt_coe.mpr (show 1 < d by omega)
  have hU_deg : U.natDegree = d := by
    dsimp only [U]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hU_lt, Polynomial.natDegree_X_pow]
  have hU_monic : U.Monic := (Polynomial.monic_X_pow d).add_of_left hU_lt
  have hG_deg : G.natDegree = (d - 1) * d := by
    dsimp only [G]; rw [hU_monic.natDegree_pow, hU_deg]
  have hG_deg_ge : d ≤ G.natDegree := by
    rw [hG_deg]; exact Nat.le_mul_of_pos_left d (by omega)
  -- Derivative identity: `G' = C (d - 1) * U^(d - 2) * (C d * X^(d - 1) + C g)`.
  have hG'_eq : Polynomial.derivative G =
      Polynomial.C ((d - 1 : ℕ) : ℚ) * U ^ (d - 2) *
        (Polynomial.C (d : ℚ) * Polynomial.X ^ (d - 1) + Polynomial.C (g : ℚ)) := by
    have hU' : Polynomial.derivative U =
        Polynomial.C (d : ℚ) * Polynomial.X ^ (d - 1) + Polynomial.C (g : ℚ) := by
      dsimp only [U]
      rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
        Polynomial.C_eq_natCast]
    dsimp only [G]
    rw [Polynomial.derivative_pow, hU', show d - 1 - 1 = d - 2 by omega, Polynomial.C_eq_natCast]
  -- Critical value 1 (`0`): `U^(d - 2) ∣ G - C 0`.
  have hU_dvd_G0 : U ^ (d - 2) ∣ G - Polynomial.C (0 : ℚ) := by
    rw [Polynomial.C_0, sub_zero]
    exact pow_dvd_pow U (by omega : d - 2 ≤ d - 1)
  -- Critical value 2 (`v_crit = - g^d * (d - 1)^(d - 1) / d^d`): via `P(T) = T * (T + g)^(d - 1)`.
  set v_crit : ℚ := -((g : ℚ) ^ d * ((d - 1 : ℕ) : ℚ) ^ (d - 1)) / ((d : ℚ) ^ d)
  have hvcrit_neg : v_crit < 0 := by
    dsimp only [v_crit]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  set P : Polynomial ℚ := Polynomial.X * (Polynomial.X + Polynomial.C (g : ℚ)) ^ (d - 1)
  have hP_comp : P.comp (Polynomial.X ^ (d - 1)) = G := by
    dsimp only [P, G, U]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    rw [← mul_pow, mul_add, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d),
      mul_comm Polynomial.X (Polynomial.C (g : ℚ))]
  have hP_root : (P - Polynomial.C v_crit).eval (-(g : ℚ) / (d : ℚ)) = 0 := by
    dsimp only [P, v_crit]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    have hadd : -(g : ℚ) / (d : ℚ) + (g : ℚ) = (g : ℚ) * ((d - 1 : ℕ) : ℚ) / (d : ℚ) := by
      have hd1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hd1]; field_simp [hd_pos.ne']; ring
    have hgd : (g : ℚ) ^ d = (g : ℚ) * (g : ℚ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hdd : (d : ℚ) ^ d = (d : ℚ) * (d : ℚ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hadd, div_pow, mul_pow, div_mul_div_comm, hgd, hdd]
    ring
  have hlin_dvd_G : Polynomial.C (d : ℚ) * Polynomial.X ^ (d - 1) + Polynomial.C (g : ℚ) ∣
      G - Polynomial.C v_crit := by
    have hdvd_P : Polynomial.X - Polynomial.C (-(g : ℚ) / (d : ℚ)) ∣ P - Polynomial.C v_crit :=
      Polynomial.dvd_iff_isRoot.mpr hP_root
    have hlin_eq : Polynomial.C (d : ℚ) * Polynomial.X + Polynomial.C (g : ℚ) =
        Polynomial.C (d : ℚ) * (Polynomial.X - Polynomial.C (-(g : ℚ) / (d : ℚ))) := by
      rw [mul_sub, ← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ)]
      have : (d : ℚ) * (-(g : ℚ) / (d : ℚ)) = -(g : ℚ) := by field_simp [hd_pos.ne']
      rw [this, map_neg]; ring
    have hunit : IsUnit (Polynomial.C (d : ℚ)) :=
      isUnit_iff_exists_inv.mpr ⟨Polynomial.C (d : ℚ)⁻¹, by
        rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_inv_cancel₀ hd_pos.ne', Polynomial.C_1]⟩
    have hdvd_P' : Polynomial.C (d : ℚ) * Polynomial.X + Polynomial.C (g : ℚ) ∣
        P - Polynomial.C v_crit := by
      rw [hlin_eq]; exact hunit.mul_left_dvd.mpr hdvd_P
    rcases hdvd_P' with ⟨Q, hQ⟩
    refine ⟨Q.comp (Polynomial.X ^ (d - 1)), ?_⟩
    have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp (Polynomial.X ^ (d - 1))) hQ
    simpa only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp,
      Polynomial.X_comp, hP_comp] using hcomp
  -- Target divisibility: `F = U - C (g + 1) ∣ G - C ((g + 1) ^ (d - 1))`.
  set v_F : ℚ := ((g + 1 : ℚ)) ^ (d - 1)
  have hvF_pos : 0 < v_F := by positivity
  have hF_dvd_G : F ∣ G - Polynomial.C v_F := by
    have hF_eq : F = U - Polynomial.C (g + 1 : ℚ) := rfl
    have hCvF : Polynomial.C v_F = (Polynomial.C (g + 1 : ℚ)) ^ (d - 1) := by
      dsimp only [v_F]; rw [map_pow]
    rw [hF_eq, hCvF]
    exact sub_dvd_pow_sub_pow U (Polynomial.C (g + 1 : ℚ)) (d - 1)
  -- `S₀ = {v_crit, 0, v_F}` has card 3 and `CritIn G S₀`.
  set S₀ : Finset ℚ := {v_crit, 0, v_F}
  have hS₀_card : S₀.card = 3 := by
    have hnot1 : v_crit ∉ ({0, v_F} : Finset ℚ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h1 | h2) <;> linarith
    have hnot2 : (0 : ℚ) ∉ ({v_F} : Finset ℚ) := by
      simp only [Finset.mem_singleton]; linarith
    dsimp only [S₀]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_singleton]
  have hcrit_G : CritIn G S₀ := by
    refine ⟨2, ?_⟩
    rw [hG'_eq, pow_two]
    have hunit : IsUnit (Polynomial.C ((d - 1 : ℕ) : ℚ)) :=
      isUnit_iff_exists_inv.mpr ⟨Polynomial.C ((d - 1 : ℕ) : ℚ)⁻¹, by
        rw [← map_mul (Polynomial.C : ℚ →+* Polynomial ℚ), mul_inv_cancel₀ hdm1_pos.ne', Polynomial.C_1]⟩
    have hd0 : G - Polynomial.C (0 : ℚ) ∣ ∏ s ∈ S₀, (G - Polynomial.C s) :=
      Finset.dvd_prod_of_mem _ (by simp [S₀])
    have hdc : G - Polynomial.C v_crit ∣ ∏ s ∈ S₀, (G - Polynomial.C s) :=
      Finset.dvd_prod_of_mem _ (by simp [S₀])
    rw [mul_assoc]
    exact hunit.mul_left_dvd.mpr
      (mul_dvd_mul (dvd_trans hU_dvd_G0 hd0) (dvd_trans hlin_dvd_G hdc))
  -- 1 Belyi reduction step: `S₀.card = 3 → S₁.card ≤ 2`.
  obtain ⟨G₁, S₁, s₁, hcrit1, hcard1, hdeg1, hs₁, hF1⟩ :=
    critIn_reduce_by_one_lcdc (by omega) (by simp [S₀]) hF_dvd_G hcrit_G
  -- Map `S₁ ⊆ {s₁, s₂}` affinely to `{0, 1}` with `s₁ ↦ 0, s₂ ↦ 1`.
  have hex_s2 : ∃ s₂ : ℚ, s₂ ≠ s₁ ∧ S₁ ⊆ {s₁, s₂} := by
    by_cases h1 : (S₁.erase s₁).Nonempty
    · obtain ⟨s₂, hs₂⟩ := h1
      refine ⟨s₂, (Finset.mem_erase.mp hs₂).1, fun x hx ↦ ?_⟩
      by_cases hx1 : x = s₁
      · simp [hx1]
      · have hcard_e : (S₁.erase s₁).card = 1 := by
          have := Finset.card_erase_of_mem hs₁
          have := Finset.card_pos.mpr ⟨s₂, hs₂⟩
          omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard_e
        have hx_e : x ∈ S₁.erase s₁ := Finset.mem_erase.mpr ⟨hx1, hx⟩
        rw [hy, Finset.mem_singleton] at hx_e hs₂
        simp [hx_e, hs₂]
    · refine ⟨s₁ + 1, by linarith, fun x hx ↦ ?_⟩
      by_cases hx1 : x = s₁
      · simp [hx1]
      · exfalso
        exact Finset.notMem_empty x
          (Finset.not_nonempty_iff_eq_empty.mp h1 ▸ Finset.mem_erase.mpr ⟨hx1, hx⟩)
  obtain ⟨s₂, hs2_ne, hS1_sub⟩ := hex_s2
  have hcrit1' : CritIn G₁ {s₁, s₂} := critIn_mono_lcdc hS1_sub hcrit1
  set a_aff : ℚ := (s₂ - s₁)⁻¹
  have ha_ne : a_aff ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hs2_ne)
  set b_aff : ℚ := -s₁ * a_aff
  obtain ⟨hcritΦ, hdegΦ, hsubΦ⟩ := critIn_comp_affine_lcdc (a := a_aff) (b := b_aff) ha_ne hcrit1'
  set L : Polynomial ℚ := Polynomial.C a_aff * Polynomial.X + Polynomial.C b_aff
  refine ⟨L.comp G₁, by omega, ?_, ?_⟩
  · have himg : ({s₁, s₂} : Finset ℚ).image (fun s ↦ a_aff * s + b_aff) = {0, 1} := by
      ext y; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl, rfl⟩
        · left; dsimp only [b_aff]; ring
        · right; dsimp only [a_aff, b_aff]; field_simp [sub_ne_zero.mpr hs2_ne]; ring
      · rintro (rfl | rfl)
        · exact ⟨s₁, Or.inl rfl, by dsimp only [b_aff]; ring⟩
        · exact ⟨s₂, Or.inr rfl, by dsimp only [a_aff, b_aff]; field_simp [sub_ne_zero.mpr hs2_ne]; ring⟩
    rwa [himg] at hcritΦ
  · have h0 : L.comp G₁ - Polynomial.C (a_aff * s₁ + b_aff) = L.comp G₁ := by
      have : a_aff * s₁ + b_aff = 0 := by dsimp only [b_aff]; ring
      rw [this, Polynomial.C_0, sub_zero]
    have hF_dvd_Φ : F ∣ L.comp G₁ := by
      rw [← h0, hsubΦ s₁]; exact dvd_mul_of_dvd_right hF1 _
    exact dvd_mul_of_dvd_left hF_dvd_Φ _

/-- **Block 1 (`UNIVERSAL-BELYI-1`)**: 1-line universal Granville–Belyi theorem for ALL
`e ≥ 1` (`d = 2 * e + 1`) and ALL `g ≥ 1` at 0 `Poly` (`EffectiveABC` alone) via
`G_{d,g}(X) = (X ^ d + g * X) ^ (d - 1)`. Covers `Φ₅ + g`, `Φ₇ + g`, `Φ₉ + g`, `Φ₁₁ + g`, all `e, g`! -/
theorem granville_rad_sigma_add_const_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (e g : ℕ) (he : 1 ≤ e) (hg : 1 ≤ g) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 3 ≤ q →
      (q : ℝ) ^ (2 * (e : ℝ) - δ) <
        C * (radical ((q - 1) * ((∑ i ∈ Finset.range (2 * e + 1), q ^ i) + g)) : ℝ) ∧
      (q : ℝ) ^ (2 * (e : ℝ) - 1 - δ) <
        C * (radical ((∑ i ∈ Finset.range (2 * e + 1), q ^ i) + g) : ℝ) := by
  set d : ℕ := 2 * e + 1
  have hd3 : 3 ≤ d := by omega
  have hg_qpos : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg
  set σP : Polynomial ℚ := ∑ i ∈ Finset.range d, Polynomial.X ^ i
  set F₀ : Polynomial ℚ := σP + Polynomial.C (g : ℚ)
  set F : Polynomial ℚ :=
    Polynomial.X ^ d + Polynomial.C (g : ℚ) * Polynomial.X - Polynomial.C ((g + 1 : ℚ))
  have hF_fac : F = (Polynomial.X - 1) * F₀ := by
    have hgeom : (Polynomial.X - 1) * σP = Polynomial.X ^ d - 1 := by
      dsimp only [σP]
      linear_combination geom_sum_mul (Polynomial.X : Polynomial ℚ) d
    dsimp only [F, F₀]
    rw [mul_add, hgeom, map_add, map_one]; ring
  have hF_sq : Squarefree F := by
    rw [hF_fac]
    have hsep := sigma_add_const_isCoprime_derivative e he (g : ℚ) hg_qpos
    have hsep_X1 : IsCoprime (Polynomial.X - 1 : Polynomial ℚ)
        (Polynomial.derivative (Polynomial.X - 1)) := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero]
      exact ⟨0, 1, by ring⟩
    exact squarefree_of_isCoprime_derivative_lcdc
      (isCoprime_mul_derivative_lcdc hsep_X1 hsep.1 hsep.2.2.1.symm)
  have hF_deg : F.natDegree = d := by
    have hlt : (Polynomial.C (g : ℚ) * Polynomial.X - Polynomial.C ((g + 1 : ℚ))).degree <
        ((Polynomial.X : Polynomial ℚ) ^ d).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · rw [show Polynomial.C (g : ℚ) * Polynomial.X = Polynomial.C (g : ℚ) * Polynomial.X ^ 1 by simp,
          Polynomial.degree_C_mul_X_pow 1 hg_qpos.ne']
        exact WithBot.coe_lt_coe.mpr (show 1 < d by omega)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (show 0 < d by omega))
    have hFeq : F = Polynomial.X ^ d + (Polynomial.C (g : ℚ) * Polynomial.X - Polynomial.C ((g + 1 : ℚ))) := by
      dsimp only [F]; ring
    rw [hFeq, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  obtain ⟨Φ, hdegΦ, hcritΦ, hF_dvd_Φ⟩ := universal_belyi_tower_lcdc e g he hg
  set M : ℕ := Φ.natDegree
  obtain ⟨R₀, R₁, H, _, _, hH_ne, hΦ_R0, h1Φ_R1, hR01_eq, hH_deg⟩ :=
    poly_rad_deg_bound_of_critIn_zero_one_gen_lcdc (by omega : 2 ≤ d) hdegΦ hcritΦ hF_deg hF_sq hF_dvd_Φ
  have hH_deg' : H.natDegree ≤ M - 2 * e := by
    have : M + 1 - d = M - 2 * e := by omega
    rwa [← this]
  rcases hΦ_R0 with ⟨Q₀, hQ₀⟩
  rcases h1Φ_R1 with ⟨Q₁, hQ₁⟩
  obtain ⟨D_Φ, A, hDΦ_pos, hA_map⟩ := poly_clear_denoms_lcdc Φ
  set B : Polynomial ℤ := Polynomial.C (D_Φ : ℤ) - A
  obtain ⟨D_R0, R₀Z, hDR0_pos, hR0_map⟩ := poly_clear_denoms_lcdc R₀
  obtain ⟨D_R1, R₁Z, hDR1_pos, hR1_map⟩ := poly_clear_denoms_lcdc R₁
  obtain ⟨D_H, HZ, hDH_pos, hH_map⟩ := poly_clear_denoms_lcdc H
  obtain ⟨D_Q0, Q₀Z, hDQ0_pos, hQ0_map⟩ := poly_clear_denoms_lcdc Q₀
  obtain ⟨D_Q1, Q₁Z, hDQ1_pos, hQ1_map⟩ := poly_clear_denoms_lcdc Q₁
  set FZ : Polynomial ℤ :=
    Polynomial.X ^ d + Polynomial.C (g : ℤ) * Polynomial.X - Polynomial.C ((g + 1 : ℤ))
  have hFZ_map : FZ.map (Int.castRingHom ℚ) = F := by
    dsimp only [FZ, F]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_add, Int.cast_natCast,
      Int.cast_one]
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
      _ = Polynomial.C (D_R0 : ℚ) * Polynomial.C (D_R1 : ℚ) * Polynomial.C (D_H : ℚ) * (F * H) := by rw [hR01_eq]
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
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q0 : ℚ) * Polynomial.C (D_R0 : ℚ) ^ (M + 1) * R₀ ^ (M + 1) := by rw [← hQ₀]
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
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q1 : ℚ) * Polynomial.C (D_R1 : ℚ) ^ (M + 1) * R₁ ^ (M + 1) := by rw [← hQ₁]
      _ = Polynomial.C (D_Φ : ℚ) * Polynomial.C (D_Q1 : ℚ) * (Polynomial.C (D_R1 : ℚ) ^ (M + 1) * R₁ ^ (M + 1)) := by ring
  have hA_deg : A.natDegree = M := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective A,
      hA_map, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hDΦ_pos.ne')]
  have hHZ_ne : HZ ≠ 0 := by
    intro h0
    have h1 : Polynomial.C (D_H : ℚ) * H = 0 := by rw [← hH_map, h0, Polynomial.map_zero]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hDH_pos.ne')) hH_ne h1
  have hHZ_deg : HZ.natDegree ≤ M - 2 * e := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective HZ,
      hH_map, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hDH_pos.ne')]
    exact hH_deg'
  obtain ⟨CH, hCH1, hCH⟩ := poly_int_eval_upper_bound_lcdc HZ
  obtain ⟨Q_A, _, hQA⟩ := poly_int_eval_lower_bound_lcdc A (by omega : 1 ≤ A.natDegree) (2 * D_Φ)
  obtain ⟨Q_H, _, hQH⟩ := poly_int_eval_ne_zero_large_lcdc HZ hHZ_ne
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
  set C : ℝ := max C₂ ((Q_max : ℝ) ^ (2 * e) + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC2_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun q hq3 ↦ ?_⟩
  set S_q : ℕ := (∑ i ∈ Finset.range d, q ^ i) + g
  set Fq : ℕ := (q - 1) * S_q
  have hSq_pos : 0 < S_q := by dsimp only [S_q]; omega
  have hFq_pos : 0 < Fq := Nat.mul_pos (by omega) hSq_pos
  have hfirst : (q : ℝ) ^ (2 * (e : ℝ) - δ) < C * (radical Fq : ℝ) := by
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
      set gc : ℕ := Nat.gcd aN bN
      have haN_gt_D : D_Φ < aN := by omega
      have hbN_pos : 0 < bN := by
        by_contra h0
        have hb0 : bZ = 0 := Int.natAbs_eq_zero.mp (by omega)
        rw [hb0, add_zero] at habZ
        have : aN = D_Φ := by dsimp only [aN]; rw [habZ]; exact Int.natAbs_natCast D_Φ
        omega
      have hgc_pos : 0 < gc := Nat.gcd_pos_of_pos_left bN (by omega)
      have hgc_dvd_D : gc ∣ D_Φ := by
        have hga : (gc : ℤ) ∣ aZ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left aN bN)
        have hgb : (gc : ℤ) ∣ bZ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right aN bN)
        exact Int.natCast_dvd_natCast.mp (habZ ▸ dvd_add hga hgb)
      have hgc_le_D : gc ≤ D_Φ := Nat.le_of_dvd hDΦ_pos hgc_dvd_D
      have hFZ_eval : (FZ.eval (q : ℤ)).natAbs = Fq := by
        have hgeom : ((q : ℤ) - 1) * (∑ i ∈ Finset.range d, (q : ℤ) ^ i) = (q : ℤ) ^ d - 1 := by
          linear_combination geom_sum_mul (q : ℤ) d
        have hval : FZ.eval (q : ℤ) = (Fq : ℤ) := by
          dsimp only [FZ, Fq, S_q]
          simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          push_cast [show 1 ≤ q by omega]
          linear_combination -hgeom
        rw [hval, Int.natAbs_natCast]
      have hrad_bound : radical (aN * bN * D_Φ) ≤ K_const * CH * radical Fq * q ^ (M - 2 * e) := by
        have hHZ_pos : 0 < (HZ.eval (q : ℤ)).natAbs := Int.natAbs_pos.mpr hHZ_q_ne
        have hrad_step : radical (aN * bN * D_Φ) ≤ K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs := by
          refine radical_le_of_prime_dvd_lcdc
            (Nat.mul_pos (Nat.mul_pos hKconst_pos (radical_pos_lcdc Fq)) hHZ_pos) fun r hr hpd ↦ ?_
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
        have hHZ_ub : (HZ.eval (q : ℤ)).natAbs ≤ CH * q ^ (M - 2 * e) :=
          le_trans (hCH q (by omega)) (Nat.mul_le_mul_left CH (Nat.pow_le_pow_right (by omega) hHZ_deg))
        calc radical (aN * bN * D_Φ)
            ≤ K_const * radical Fq * (HZ.eval (q : ℤ)).natAbs := hrad_step
          _ ≤ K_const * radical Fq * (CH * q ^ (M - 2 * e)) := Nat.mul_le_mul_left _ hHZ_ub
          _ = K_const * CH * radical Fq * q ^ (M - 2 * e) := by ring
      have habc_ineq : (q : ℝ) ^ M / (2 * (D_Φ : ℝ)) <
          K ε * (C₁ * (radical Fq : ℝ) * (q : ℝ) ^ (M - 2 * e)) ^ (1 + ε) := by
        have hrad_sub : ∀ x y z : ℕ, x * y * z ∣ aN * bN * D_Φ →
            radical (x * y * z) ≤ K_const * CH * radical Fq * q ^ (M - 2 * e) := fun x y z hd ↦
          le_trans (radical_le_of_prime_dvd_lcdc (radical_pos_lcdc _) fun r hr hpr ↦ by
            unfold radical
            exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr
              ⟨hr, dvd_trans hpr hd, Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) hDΦ_pos.ne'⟩))
            hrad_bound
        have hrad_cast : ∀ R : ℕ, R ≤ K_const * CH * radical Fq * q ^ (M - 2 * e) →
            (R : ℝ) ^ (1 + ε) ≤ (C₁ * (radical Fq : ℝ) * (q : ℝ) ^ (M - 2 * e)) ^ (1 + ε) := fun R hR ↦ by
          refine Real.rpow_le_rpow (Nat.cast_nonneg R) ?_ (by positivity)
          have hR' : (R : ℝ) ≤ ((K_const * CH * radical Fq * q ^ (M - 2 * e) : ℕ) : ℝ) := by exact_mod_cast hR
          simpa only [C₁, Nat.cast_mul, Nat.cast_pow] using hR'
        have haN_div_ge : (q : ℝ) ^ M / (2 * (D_Φ : ℝ)) ≤ ((aN / gc : ℕ) : ℝ) := by
          have hmul : aN / gc * gc = aN := Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)
          have h1 : q ^ M ≤ 2 * (aN / gc * D_Φ) := by
            calc q ^ M ≤ 2 * aN := ha_bounds.1
              _ = 2 * (aN / gc * gc) := by rw [hmul]
              _ ≤ 2 * (aN / gc * D_Φ) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hgc_le_D)
          have h2 : (q : ℝ) ^ M ≤ ((aN / gc : ℕ) : ℝ) * (2 * (D_Φ : ℝ)) := by
            have h1r : ((q ^ M : ℕ) : ℝ) ≤ ((2 * (aN / gc * D_Φ) : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at h1r; linarith
          exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (D_Φ : ℝ))).mpr h2
        rcases le_or_gt 0 aZ with ha_nn | ha_neg
        · have haN_eq : (aN : ℤ) = aZ := Int.natAbs_of_nonneg ha_nn
          have hb_neg : bZ < 0 := by omega
          have hbN_eq : (bN : ℤ) = -bZ := by dsimp only [bN]; omega
          have hsum_nat : D_Φ + bN = aN := by omega
          have hsum_div : D_Φ / gc + bN / gc = aN / gc := by
            apply Nat.eq_of_mul_eq_mul_right hgc_pos
            rw [add_mul, Nat.div_mul_cancel hgc_dvd_D, Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN),
              Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)]
            exact hsum_nat
          have hgcd_Db : Nat.gcd D_Φ bN = gc := by
            dsimp only [gc]; rw [← hsum_nat, Nat.gcd_add_self_left]
          have hcop_div : Nat.Coprime (D_Φ / gc) (bN / gc) := by
            rw [← hgcd_Db]; exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd_Db]; exact hgc_pos)
          have habc_r := (hABC ε hε_pos).2 (D_Φ / gc) (bN / gc) (aN / gc)
            (Nat.div_pos hgc_le_D hgc_pos) (Nat.div_pos (Nat.le_of_dvd hbN_pos (Nat.gcd_dvd_right aN bN)) hgc_pos)
            hsum_div hcop_div
          have hdvd_prod : (D_Φ / gc) * (bN / gc) * (aN / gc) ∣ aN * bN * D_Φ := by
            refine ⟨gc ^ 3, ?_⟩
            have h1 := Nat.div_mul_cancel hgc_dvd_D
            have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN)
            have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)
            calc aN * bN * D_Φ = (aN / gc * gc) * (bN / gc * gc) * (D_Φ / gc * gc) := by rw [h1, h2, h3]
              _ = (D_Φ / gc) * (bN / gc) * (aN / gc) * gc ^ 3 := by ring
          exact lt_of_le_of_lt haN_div_ge
            (lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left (hrad_cast _ (hrad_sub _ _ _ hdvd_prod)) hKε_pos.le))
        · have haN_eq : (aN : ℤ) = -aZ := by dsimp only [aN]; omega
          have hb_pos : 0 < bZ := by omega
          have hbN_eq : (bN : ℤ) = bZ := Int.natAbs_of_nonneg hb_pos.le
          have hsum_nat : aN + D_Φ = bN := by omega
          have hsum_div : aN / gc + D_Φ / gc = bN / gc := by
            apply Nat.eq_of_mul_eq_mul_right hgc_pos
            rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN), Nat.div_mul_cancel hgc_dvd_D,
              Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN)]
            exact hsum_nat
          have hgcd_aD : Nat.gcd aN D_Φ = gc := by
            dsimp only [gc]; rw [← hsum_nat, Nat.gcd_self_add_right]
          have hcop_div : Nat.Coprime (aN / gc) (D_Φ / gc) := by
            rw [← hgcd_aD]; exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd_aD]; exact hgc_pos)
          have habc_r := (hABC ε hε_pos).2 (aN / gc) (D_Φ / gc) (bN / gc)
            (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left aN bN)) hgc_pos)
            (Nat.div_pos hgc_le_D hgc_pos) hsum_div hcop_div
          have hdvd_prod : (aN / gc) * (D_Φ / gc) * (bN / gc) ∣ aN * bN * D_Φ := by
            refine ⟨gc ^ 3, ?_⟩
            have h1 := Nat.div_mul_cancel hgc_dvd_D
            have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right aN bN)
            have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_left aN bN)
            calc aN * bN * D_Φ = (aN / gc * gc) * (bN / gc * gc) * (D_Φ / gc * gc) := by rw [h1, h2, h3]
              _ = (aN / gc) * (D_Φ / gc) * (bN / gc) * gc ^ 3 := by ring
          have haN_le_bN : ((aN / gc : ℕ) : ℝ) ≤ ((bN / gc : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_le_div_right (by omega : aN ≤ bN)
          exact lt_of_le_of_lt (le_trans haN_div_ge haN_le_bN)
            (lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left (hrad_cast _ (hrad_sub _ _ _ hdvd_prod)) hKε_pos.le))
      have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (by omega)
      have hstep1 : (q : ℝ) ^ (2 * (e : ℝ) - ((M - 2 * e : ℕ) : ℝ) * ε) <
          (2 * (D_Φ : ℝ) * K ε * C₁ ^ (1 + ε)) * (radical Fq : ℝ) ^ (1 + ε) := by
        have hmul := mul_lt_mul_of_pos_right habc_ineq (by positivity : (0 : ℝ) < 2 * (D_Φ : ℝ))
        rw [div_mul_cancel₀ _ (by positivity : (2 * (D_Φ : ℝ)) ≠ 0)] at hmul
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (q : ℝ) (M - 2 * e), ← Real.rpow_mul hq_rpos.le] at hmul
        have hq_split : (q : ℝ) ^ M =
            (q : ℝ) ^ (2 * (e : ℝ) - ((M - 2 * e : ℕ) : ℝ) * ε) *
              (q : ℝ) ^ (((M - 2 * e : ℕ) : ℝ) * (1 + ε)) := by
          rw [← Real.rpow_natCast (q : ℝ) M, ← Real.rpow_add hq_rpos]
          congr 1
          have hMe : ((M - 2 * e : ℕ) : ℝ) = (M : ℝ) - 2 * (e : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
          rw [hMe]; ring
        rw [hq_split] at hmul
        have hmul' : (q : ℝ) ^ (2 * (e : ℝ) - ((M - 2 * e : ℕ) : ℝ) * ε) *
              (q : ℝ) ^ (((M - 2 * e : ℕ) : ℝ) * (1 + ε)) <
            ((2 * (D_Φ : ℝ) * K ε * C₁ ^ (1 + ε)) * (radical Fq : ℝ) ^ (1 + ε)) *
              (q : ℝ) ^ (((M - 2 * e : ℕ) : ℝ) * (1 + ε)) := by linarith
        exact lt_of_mul_lt_mul_right hmul' (by positivity)
      have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hq_rpos.le _) hstep1
        (by positivity : (0 : ℝ) < 1 / (1 + ε))
      rw [← Real.rpow_mul hq_rpos.le,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel (by positivity : (1 + ε : ℝ) ≠ 0), Real.rpow_one] at hroot
      have hexp_gt : 2 * (e : ℝ) - δ < (2 * (e : ℝ) - ((M - 2 * e : ℕ) : ℝ) * ε) * (1 / (1 + ε)) := by
        have hMe : ((M - 2 * e : ℕ) : ℝ) = (M : ℝ) - 2 * (e : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
        have hMε : (M : ℝ) * ε = δ := mul_div_cancel₀ δ hM_rpos.ne'
        have hsimp : (2 * (e : ℝ) - ((M - 2 * e : ℕ) : ℝ) * ε) * (1 / (1 + ε)) =
            2 * (e : ℝ) - δ / (1 + ε) := by
          rw [hMe]
          have h1 : 2 * (e : ℝ) - ((M : ℝ) - 2 * (e : ℝ)) * ε = 2 * (e : ℝ) * (1 + ε) - (M : ℝ) * ε := by ring
          rw [h1, hMε]; field_simp [show (1 + ε : ℝ) ≠ 0 by positivity]
        rw [hsimp]
        have hlt : δ / (1 + ε) < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + ε)).mpr (by nlinarith)
        linarith
      have hq_lt : (q : ℝ) ^ (2 * (e : ℝ) - δ) < C₂ * (radical Fq : ℝ) :=
        lt_trans (Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hexp_gt) hroot
      exact lt_of_lt_of_le hq_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    · have hq_lt_Q : (q : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast (by omega : q ≤ Q_max)
      have h1 : (q : ℝ) ^ (2 * (e : ℝ) - δ) ≤ (q : ℝ) ^ (2 * (e : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by linarith)
      have h2 : (q : ℝ) ^ (2 * (e : ℝ)) ≤ (Q_max : ℝ) ^ (2 * e) := by
        rw [show 2 * (e : ℝ) = ((2 * e : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg q) hq_lt_Q (2 * e)
      have h3 : (Q_max : ℝ) ^ (2 * e) < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hrad_ge1 : (1 : ℝ) ≤ (radical Fq : ℝ) := Nat.one_le_cast.mpr (radical_pos_lcdc Fq)
      calc (q : ℝ) ^ (2 * (e : ℝ) - δ) ≤ (Q_max : ℝ) ^ (2 * e) := le_trans h1 h2
        _ < C := h3
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (radical Fq : ℝ) := mul_le_mul_of_nonneg_left hrad_ge1 hC_pos.le
  refine ⟨hfirst, ?_⟩
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad_le : radical Fq ≤ (q - 1) * radical S_q :=
    radical_mul_le_left_mul_radical_lcdc (by omega) hSq_pos
  have hrad_lt_r : (radical Fq : ℝ) < (q : ℝ) * (radical S_q : ℝ) := by
    have h1 : (radical Fq : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (radical S_q : ℝ) := by
      exact_mod_cast hrad_le
    have h2 : ((q - 1 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : q - 1 < q)
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right h2 (Nat.cast_pos.mpr (radical_pos_lcdc S_q)))
  have hmul : (q : ℝ) ^ (2 * (e : ℝ) - 1 - δ) * (q : ℝ) < (C * (radical S_q : ℝ)) * (q : ℝ) := by
    have hsplit : (q : ℝ) ^ (2 * (e : ℝ) - 1 - δ) * (q : ℝ) = (q : ℝ) ^ (2 * (e : ℝ) - δ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq_rpos]; congr 1; ring
    rw [hsplit]
    calc (q : ℝ) ^ (2 * (e : ℝ) - δ) < C * (radical Fq : ℝ) := hfirst
      _ < C * ((q : ℝ) * (radical S_q : ℝ)) := mul_lt_mul_of_pos_left hrad_lt_r hC_pos
      _ = (C * (radical S_q : ℝ)) * (q : ℝ) := by ring
  exact lt_of_mul_lt_mul_right hmul hq_rpos.le

/-! ### Block 2 (`L6-Sector2Eb1Ab1PureNat`) — 100% Pure-`ℕ` Sector-2 Mutual-`Φ₃` Kill (`u ≥ 0, b ∈ {1, 2}`) -/

private theorem vieta_phi3_plus_pure_nat_lcdc :
    ∀ S : ℕ, ∀ x y : ℕ, x + y ≤ S → 1 ≤ x → 1 ≤ y → Nat.Coprime x y →
      x ∣ y ^ 2 + y + 1 → y ∣ x ^ 2 + x + 1 →
      x ^ 2 + y ^ 2 + x + y + 1 = 5 * x * y := by
  intro S
  induction S with
  | zero => intro x y hS hx; omega
  | succ S ih =>
    intro x y hS hx hy hcop hxy hyx
    have hmul_dvd : x * y ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
      have hx_dvd : x ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
        have h1 : x ∣ x ^ 2 + x := ⟨x + 1, by ring⟩
        have h2 : x ^ 2 + y ^ 2 + x + y + 1 = (x ^ 2 + x) + (y ^ 2 + y + 1) := by ring
        rw [h2]; exact dvd_add h1 hxy
      have hy_dvd : y ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
        have h1 : y ∣ y ^ 2 + y := ⟨y + 1, by ring⟩
        have h2 : x ^ 2 + y ^ 2 + x + y + 1 = (y ^ 2 + y) + (x ^ 2 + x + 1) := by ring
        rw [h2]; exact dvd_add h1 hyx
      exact hcop.mul_dvd_of_dvd_of_dvd hx_dvd hy_dvd
    rcases hmul_dvd with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hstep : ∀ a b : ℕ, a + b ≤ S + 1 → 1 ≤ b → b < a →
        a ∣ b ^ 2 + b + 1 → a ^ 2 + b ^ 2 + a + b + 1 = k * (a * b) → k = 5 := by
      intro a b hab hb1 hba hab_dvd hkeq
      set a' : ℕ := (b ^ 2 + b + 1) / a
      have haa' : a * a' = b ^ 2 + b + 1 := Nat.mul_div_cancel' hab_dvd
      have ha'_pos : 1 ≤ a' :=
        Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at haa'; omega
      have ha'_lt : a' < a := by
        have hlt : a * a' < a * a := by rw [haa']; nlinarith
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hsum_a : a + a' + 1 = k * b := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < a)
        calc a * (a + a' + 1) = a ^ 2 + a * a' + a := by ring
          _ = a ^ 2 + b ^ 2 + a + b + 1 := by rw [haa']; ring
          _ = k * (a * b) := hkeq
          _ = a * (k * b) := by ring
      have ha'_eq : a' ^ 2 + b ^ 2 + a' + b + 1 = k * a' * b := by
        zify
        have h1 : (a : ℤ) * (a' : ℤ) = (b : ℤ) ^ 2 + (b : ℤ) + 1 := by exact_mod_cast haa'
        have h2 : (a : ℤ) + (a' : ℤ) + 1 = (k : ℤ) * (b : ℤ) := by exact_mod_cast hsum_a
        linear_combination (a' : ℤ) * h2 - h1
      have ha'_dvd : a' ∣ b ^ 2 + b + 1 := ⟨a, by rw [mul_comm, haa']⟩
      have hb_dvd : b ∣ a' ^ 2 + a' + 1 := by
        have h1 : b ∣ a' ^ 2 + b ^ 2 + a' + b + 1 := by
          rw [ha'_eq]; exact dvd_mul_left b (k * a')
        have h2 : b ∣ b ^ 2 + b := ⟨b + 1, by ring⟩
        have h3 : a' ^ 2 + b ^ 2 + a' + b + 1 = (b ^ 2 + b) + (a' ^ 2 + a' + 1) := by ring
        rw [h3] at h1
        exact (Nat.dvd_add_right h2).mp h1
      have hcop' : Nat.Coprime a' b := by
        refine Nat.coprime_of_dvd fun p hp hpa' hpb ↦ ?_
        have h1 : p ∣ b ^ 2 + b + 1 := dvd_trans hpa' ha'_dvd
        have h2 : p ∣ b ^ 2 + b := dvd_trans hpb ⟨b + 1, by ring⟩
        exact hp.not_dvd_one ((Nat.dvd_add_right h2).mp h1)
      have hih := ih a' b (by omega) ha'_pos hb1 hcop' ha'_dvd hb_dvd
      rw [ha'_eq] at hih
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha'_pos hb1) (by linarith)
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hk5 := hstep y x (by omega) hx hlt hyx (by linarith)
      rw [hk5] at hk; linarith
    · have hx1 : x = 1 := by simpa only [Nat.coprime_self] using hcop
      subst hx1; norm_num
    · have hk5 := hstep x y hS hy hgt hxy (by linarith)
      rw [hk5] at hk; linarith

/-- **Block 2 (`L6-Sector2Eb1Ab1PureNat` + `b = 2` + `u = 0` Oracle-1 Repair)**:
100% pure-`ℕ` (0 `abc`, all `e₀`, all `g ≥ 1`) annihilation of Sector 2 (`q₀ < q_b < q₃`,
`e_b = 1, e₃ = 1, a₃ = 1, b ∈ {1, 2}`): `q_b^2 + q_b + 1 = q₀^u * q₃` and
`q₃^2 + q₃ + 1 = q₀^a₀ * q_b^b` is IMPOSSIBLE for ALL `u ≥ 0`, `a₀ ≥ 1`, `b ∈ {1, 2}`! -/
theorem lock_c_sector2_eb1_e31_mutual_phi3_impossible_pure_nat
    {q₀ q_b q₃ u a₀ b : ℕ} (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
    (hodd₀ : Odd q₀) (hord1 : q₀ < q_b) (hord2 : q_b < q₃)
    (ha₀ : 1 ≤ a₀) (hb : b = 1 ∨ b = 2)
    (heq1 : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
    (heq2 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ b) : False := by
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀.two_le; have := Nat.odd_iff.mp hodd₀; omega
  have _ := ha₀
  have hb_pos : 1 ≤ b := by rcases hb with rfl | rfl <;> omega
  by_cases hu0 : u = 0
  · subst hu0
    rw [pow_zero, one_mul] at heq1
    have hqb_dvd : q_b ∣ q₃ ^ 2 + q₃ + 1 := by
      rw [heq2]; exact dvd_mul_of_dvd_right (dvd_pow_self q_b (by omega)) _
    have hid : q₃ ^ 2 + q₃ + 1 = q_b * (q_b ^ 3 + 2 * q_b ^ 2 + 4 * q_b + 3) + 3 := by
      rw [← heq1]; ring
    rw [hid] at hqb_dvd
    have hqb_dvd3 : q_b ∣ 3 := (Nat.dvd_add_right (dvd_mul_right q_b _)).mp hqb_dvd
    have hle3 : q_b ≤ 3 := Nat.le_of_dvd (by decide) hqb_dvd3
    omega
  · have hu1 : 1 ≤ u := by omega
    set X : ℕ := q₀ ^ u
    have hX_ge3 : 3 ≤ X := le_trans hq₀_ge3 (Nat.le_self_pow hu0 q₀)
    have hcop_Xqb : Nat.Coprime X q_b :=
      ((hq₀.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hq₀ hqb).mp hd; omega).pow_left u)
    have hX_dvd : X ∣ q_b ^ 2 + q_b + 1 := ⟨q₃, heq1⟩
    have hqb_dvd_X : q_b ∣ X ^ 2 + X + 1 := by
      have hid : X ^ 2 * (q₀ ^ a₀ * q_b ^ b) =
          q_b * (q_b ^ 3 + 2 * q_b ^ 2 + 3 * q_b + 2 + X * q_b + X) + (X ^ 2 + X + 1) := by
        calc X ^ 2 * (q₀ ^ a₀ * q_b ^ b) = X ^ 2 * (q₃ ^ 2 + q₃ + 1) := by rw [heq2]
          _ = (X * q₃) ^ 2 + X * (X * q₃) + X ^ 2 := by ring
          _ = (q_b ^ 2 + q_b + 1) ^ 2 + X * (q_b ^ 2 + q_b + 1) + X ^ 2 := by rw [← heq1]
          _ = q_b * (q_b ^ 3 + 2 * q_b ^ 2 + 3 * q_b + 2 + X * q_b + X) + (X ^ 2 + X + 1) := by ring
      have h1 : q_b ∣ X ^ 2 * (q₀ ^ a₀ * q_b ^ b) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q_b (by omega)) _) _
      rw [hid] at h1
      exact (Nat.dvd_add_right (dvd_mul_right q_b _)).mp h1
    have hvieta : X ^ 2 + q_b ^ 2 + X + q_b + 1 = 5 * X * q_b :=
      vieta_phi3_plus_pure_nat_lcdc (X + q_b) X q_b le_rfl (by omega) hqb.one_le
        hcop_Xqb hX_dvd hqb_dvd_X
    have hq3_lin : q₃ + X + 1 = 5 * q_b := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < X)
      calc X * (q₃ + X + 1) = X ^ 2 + X * q₃ + X := by ring
        _ = X ^ 2 + q_b ^ 2 + X + q_b + 1 := by rw [← heq1]; ring
        _ = 5 * X * q_b := hvieta
        _ = X * (5 * q_b) := by ring
    have hlin_b : q₀ ^ a₀ * q_b ^ (b - 1) + 5 * X + 6 = 24 * q_b := by
      apply Nat.eq_of_mul_eq_mul_right hqb.pos
      have hqb_b : q_b ^ (b - 1) * q_b = q_b ^ b := by rw [← pow_succ, Nat.sub_add_cancel hb_pos]
      have hsub_z : ((q₀ ^ a₀ * q_b ^ (b - 1) + 5 * X + 6) * q_b : ℤ) = ((24 * q_b * q_b : ℕ) : ℤ) := by
        have h1 : (q₀ ^ a₀ * q_b ^ (b - 1) : ℕ) * q_b = q₃ ^ 2 + q₃ + 1 := by
          rw [mul_assoc, hqb_b, ← heq2]
        have h1z : ((q₀ ^ a₀ * q_b ^ (b - 1) * q_b : ℕ) : ℤ) = (q₃ : ℤ) ^ 2 + (q₃ : ℤ) + 1 := by
          exact_mod_cast h1
        have h2z : (q₃ : ℤ) + (X : ℤ) + 1 = 5 * (q_b : ℤ) := by exact_mod_cast hq3_lin
        have h3z : (X : ℤ) ^ 2 + (q_b : ℤ) ^ 2 + (X : ℤ) + (q_b : ℤ) + 1 = 5 * (X : ℤ) * (q_b : ℤ) := by
          exact_mod_cast hvieta
        push_cast at h1z ⊢
        linear_combination h1z + ((q₃ : ℤ) - (X : ℤ) + 5 * (q_b : ℤ)) * h2z + h3z
      exact_mod_cast hsub_z
    rcases hb with rfl | rfl
    · -- Case `b = 1`: `q₀^a₀ + 5*X + 6 = 24*q_b` ⇒ `u ≤ a₀` ⇒ `X ∣ 756` ⇒ `X ∈ {3, 7, 9, 27}` → False!
      simp only [Nat.sub_self, pow_zero, mul_one] at hlin_b
      have hu_le_a0 : u ≤ a₀ := by
        by_contra hgt
        have ha0_lt : a₀ < u := by omega
        have hpow_lt : q₀ ^ a₀ < X := Nat.pow_lt_pow_right hq₀.one_lt ha0_lt
        omega
      have hX_dvd_qa : X ∣ q₀ ^ a₀ := pow_dvd_pow q₀ hu_le_a0
      have hX_dvd_24 : (X : ℤ) ∣ 24 * (q_b : ℤ) - 6 := by
        have h1 : (q₀ ^ a₀ : ℤ) + 5 * (X : ℤ) = 24 * (q_b : ℤ) - 6 := by
          have hz : ((q₀ ^ a₀ + 5 * X + 6 : ℕ) : ℤ) = ((24 * q_b : ℕ) : ℤ) := by exact_mod_cast hlin_b
          push_cast at hz; linarith
        rw [← h1]
        exact dvd_add (Int.natCast_dvd_natCast.mpr hX_dvd_qa) (dvd_mul_left (X : ℤ) 5)
      have hX_dvd_756 : X ∣ 756 := by
        have hid : (576 : ℤ) * ((q_b : ℤ) ^ 2 + (q_b : ℤ) + 1) =
            (24 * (q_b : ℤ) - 6) * (24 * (q_b : ℤ) + 30) + 756 := by ring
        have hL : (X : ℤ) ∣ 576 * ((q_b : ℤ) ^ 2 + (q_b : ℤ) + 1) :=
          dvd_mul_of_dvd_right (by exact_mod_cast hX_dvd) 576
        rw [hid] at hL
        have h756z : (X : ℤ) ∣ 756 := (dvd_add_right (dvd_mul_of_dvd_left hX_dvd_24 _)).mp hL
        exact Int.natCast_dvd_natCast.mp h756z
      have hq0_dvd_756 : q₀ ∣ 756 := dvd_trans (dvd_pow_self q₀ hu0) hX_dvd_756
      have hq0_37 : q₀ = 3 ∨ q₀ = 7 := by
        have hfac : 756 = 2 ^ 2 * 3 ^ 3 * 7 := by decide
        rw [hfac] at hq0_dvd_756
        rcases hq₀.dvd_mul.mp hq0_dvd_756 with h23 | h7
        · rcases hq₀.dvd_mul.mp h23 with h2 | h3
          · have := (Nat.prime_dvd_prime_iff_eq hq₀ Nat.prime_two).mp (hq₀.dvd_of_dvd_pow h2); omega
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq₀ Nat.prime_three).mp (hq₀.dvd_of_dvd_pow h3))
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq₀ (by decide : Nat.Prime 7)).mp h7)
      have hsq_eq : (2 * (q_b : ℤ) - (5 * (X : ℤ) - 1)) ^ 2 = 21 * (X : ℤ) ^ 2 - 14 * (X : ℤ) - 3 := by
        have hvz : (X : ℤ) ^ 2 + (q_b : ℤ) ^ 2 + (X : ℤ) + (q_b : ℤ) + 1 = 5 * (X : ℤ) * (q_b : ℤ) := by
          exact_mod_cast hvieta
        linear_combination 4 * hvz
      rcases hq0_37 with rfl | rfl
      · have hu_le3 : u ≤ 3 := by
          by_contra h4
          have h81 : 81 ∣ 756 := dvd_trans (pow_dvd_pow 3 (by omega : 4 ≤ u)) hX_dvd_756
          omega
        have hu_cases : u = 1 ∨ u = 2 ∨ u = 3 := by omega
        rcases hu_cases with rfl | rfl | rfl
        · have hX3 : (X : ℤ) = 3 := by dsimp only [X]; norm_num
          rw [hX3] at hsq_eq
          have hqb13 : q_b = 13 := by
            have h1 : (2 * (q_b : ℤ) - 14) ^ 2 = 12 ^ 2 := by linarith
            have h2 : 2 * (q_b : ℤ) - 14 = 12 ∨ 2 * (q_b : ℤ) - 14 = -12 := sq_eq_sq_iff_eq_or_eq_neg.mp h1
            omega
          rw [hqb13] at hlin_b
          have h3a : 3 ^ a₀ = 291 := by dsimp only [X] at hlin_b; omega
          rcases (by omega : a₀ ≤ 5 ∨ 6 ≤ a₀) with hle5 | hge6
          · have : 3 ^ a₀ ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) hle5
            norm_num at this; omega
          · have : 3 ^ 6 ≤ 3 ^ a₀ := Nat.pow_le_pow_right (by decide) hge6
            norm_num at this; omega
        · have hX9 : (X : ℤ) = 9 := by dsimp only [X]; norm_num
          rw [hX9] at hsq_eq
          set z : ℤ := 2 * (q_b : ℤ) - 44
          have hz : z ^ 2 = 1572 := by dsimp only [z]; linarith
          rcases le_or_gt z 39 with h1 | h2
          · rcases le_or_gt (-39) z with h3 | h4 <;> nlinarith
          · nlinarith
        · have hX27 : (X : ℤ) = 27 := by dsimp only [X]; norm_num
          rw [hX27] at hsq_eq
          set z : ℤ := 2 * (q_b : ℤ) - 134
          have hz : z ^ 2 = 14928 := by dsimp only [z]; linarith
          rcases le_or_gt z 122 with h1 | h2
          · rcases le_or_gt (-122) z with h3 | h4 <;> nlinarith
          · nlinarith
      · have hu1_eq : u = 1 := by
          by_contra hne
          have h49 : 49 ∣ 756 := dvd_trans (pow_dvd_pow 7 (by omega : 2 ≤ u)) hX_dvd_756
          omega
        subst hu1_eq
        have hX7 : (X : ℤ) = 7 := by dsimp only [X]; norm_num
        rw [hX7] at hsq_eq
        set z : ℤ := 2 * (q_b : ℤ) - 34
        have hz : z ^ 2 = 928 := by dsimp only [z]; linarith
        rcases le_or_gt z 30 with h1 | h2
        · rcases le_or_gt (-30) z with h3 | h4 <;> nlinarith
        · nlinarith
    · -- Case `b = 2`: `q₀^a₀ * q_b + 5*X + 6 = 24*q_b` ⇒ `q_b ∣ 31` ⇒ `q_b = 31, q₃ = 331`, contradiction!
      simp only [show 2 - 1 = 1 by decide, pow_one] at hlin_b
      have hqb_dvd_5X6 : q_b ∣ 5 * X + 6 := by
        have h1 : q_b ∣ q₀ ^ a₀ * q_b + (5 * X + 6) := by
          rw [show q₀ ^ a₀ * q_b + (5 * X + 6) = 24 * q_b by omega]
          exact dvd_mul_left q_b 24
        exact (Nat.dvd_add_right (dvd_mul_left q_b _)).mp h1
      have hqb_dvd_31 : q_b ∣ 31 := by
        have hid : 25 * (X ^ 2 + X + 1) = (5 * X + 6) * (5 * X - 1) + 31 := by
          zify [show 1 ≤ 5 * X by omega]; ring
        have h1 : q_b ∣ 25 * (X ^ 2 + X + 1) := dvd_mul_of_dvd_right hqb_dvd_X 25
        rw [hid] at h1
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hqb_dvd_5X6 _)).mp h1
      have hqb31 : q_b = 31 := (Nat.prime_dvd_prime_iff_eq hqb (by norm_num : Nat.Prime 31)).mp hqb_dvd_31
      subst hqb31
      have h993 : 3 * 331 = X * q₃ := by linarith
      have hp331 : Nat.Prime 331 := by norm_num
      have hq3_dvd : q₃ ∣ 3 * 331 := ⟨X, by rw [h993, mul_comm]⟩
      have hq3_331 : q₃ = 331 := by
        rcases hq₃.dvd_mul.mp hq3_dvd with h3 | h331
        · have heq3 : q₃ = 3 := (Nat.prime_dvd_prime_iff_eq hq₃ Nat.prime_three).mp h3
          linarith
        · exact (Nat.prime_dvd_prime_iff_eq hq₃ hp331).mp h331
      subst hq3_331
      have hdiv : 961 ∣ 109893 := ⟨q₀ ^ a₀, by linarith⟩
      norm_num at hdiv

/-! ### Block 3 (`V5S-4C(iii)` Unconditional Promotion) — Pure-`ℕ` Kill of `q₀^2 - q₀ - 1 = q₂^(2*k)` -/

/-- **Block 3 (`V5S-4C(iii)` Oracle-3 Anti-`IMP-12` Unconditional Promotion)**:
3-line 100% unconditional pure-`ℕ` kill of `q₀ ∣ P.v` with `g = q₂ ^ (2 * k)` (in particular
`c₂ = 4`, `g = q₂ ^ 4`): `(2 * q₀ - 1 - 2 * q₂ ^ k) * (2 * q₀ - 1 + 2 * q₂ ^ k) = 5 → False`! -/
theorem lock_c_e0_three_qmax_q0_dvd_v_even_pow_impossible_unconditional
    {q₀ q₂ k : ℕ} (hq₀ : 5 ≤ q₀) (hq₂ : 3 ≤ q₂) (hk : 1 ≤ k)
    (hg_eq : q₀ ^ 2 - q₀ - 1 = q₂ ^ (2 * k)) : False := by
  have hq2k_ge3 : 3 ≤ q₂ ^ k := le_trans hq₂ (Nat.le_self_pow (by omega) q₂)
  have hsq_ge : q₀ + 1 ≤ q₀ ^ 2 := by nlinarith
  have hzeq : (q₀ : ℤ) ^ 2 - (q₀ : ℤ) - 1 = ((q₂ ^ k : ℕ) : ℤ) ^ 2 := by
    have h1 : (q₀ ^ 2 - q₀ - 1 : ℕ) = (q₂ ^ k) ^ 2 := by rw [hg_eq, ← pow_mul, mul_comm]
    have h2 : ((q₀ ^ 2 - q₀ - 1 : ℕ) : ℤ) = (((q₂ ^ k) ^ 2 : ℕ) : ℤ) := by exact_mod_cast h1
    zify [show q₀ ≤ q₀ ^ 2 by omega, show 1 ≤ q₀ ^ 2 - q₀ by omega] at h2
    exact_mod_cast h2
  have hfac : ((2 * (q₀ : ℤ) - 1) - 2 * ((q₂ ^ k : ℕ) : ℤ)) *
      ((2 * (q₀ : ℤ) - 1) + 2 * ((q₂ ^ k : ℕ) : ℤ)) = 5 := by
    linear_combination 4 * hzeq
  have hsum_ge : 15 ≤ (2 * (q₀ : ℤ) - 1) + 2 * ((q₂ ^ k : ℕ) : ℤ) := by
    have : (3 : ℤ) ≤ ((q₂ ^ k : ℕ) : ℤ) := by exact_mod_cast hq2k_ge3
    omega
  have hdiff_pos : 1 ≤ (2 * (q₀ : ℤ) - 1) - 2 * ((q₂ ^ k : ℕ) : ℤ) := by nlinarith
  nlinarith

/-! ### Block 4 (`L8`) — Total 0-`Poly` Closure of ALL `ω(d) = 3` (`g = 1` & Bounded `g ≤ G₀`) -/

private theorem m_pos_lcdc {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lcdc {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_lcdc {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_lcdc {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right
      ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
  exact odd_of_dvd_odd_lcdc hodd hd_dvd_n

private theorem prime_ge3_of_mem_m_lcdc {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hqo : Odd q := odd_of_dvd_odd_lcdc hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hm_n)
  have := hqp.two_le; have := Nat.odd_iff.mp hqo; omega

private theorem prime_mem_m_of_mem_index_lcdc {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_lcdc P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_lcdc P).ne').mp hqm⟩

private theorem prime_ge3_of_mem_index_lcdc {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : 3 ≤ q :=
  prime_ge3_of_mem_m_lcdc hodd P (prime_mem_m_of_mem_index_lcdc P hq).1

private theorem pow_lt_sigma_lcdc {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hs : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_lt_two_mul_pow_lcdc {q k : ℕ} (hq : q.Prime) :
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

private theorem granville_rad_sigma_add_bounded_g_lcdc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (e G₀ : ℕ) (he : 1 ≤ e) (hG₀ : 1 ≤ G₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → g ≤ G₀ → ∀ q : ℕ, 3 ≤ q →
      (q : ℝ) ^ (2 * (e : ℝ) - δ) <
        C * (radical ((q - 1) * ((∑ i ∈ Finset.range (2 * e + 1), q ^ i) + g)) : ℝ) ∧
      (q : ℝ) ^ (2 * (e : ℝ) - 1 - δ) <
        C * (radical ((∑ i ∈ Finset.range (2 * e + 1), q ^ i) + g) : ℝ) := by
  induction G₀ with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      obtain ⟨C, hC_pos, hC⟩ := granville_rad_sigma_add_const_of_effective_abc K hABC e 1 he le_rfl δ hδ
      exact ⟨C, hC_pos, fun g hg1 hgk q hq3 ↦ by
        have hg_eq : g = 1 := by omega
        subst hg_eq; exact hC q hq3⟩
    · obtain ⟨C₁, hC1_pos, hC1⟩ := ih (by omega)
      obtain ⟨C₂, hC2_pos, hC2⟩ :=
        granville_rad_sigma_add_const_of_effective_abc K hABC e (k + 1) he (by omega) δ hδ
      refine ⟨max C₁ C₂, lt_of_lt_of_le hC1_pos (le_max_left _ _), fun g hg1 hgk q hq3 ↦ ?_⟩
      by_cases hglt : g ≤ k
      · have h := hC1 g hg1 hglt q hq3
        exact ⟨lt_of_lt_of_le h.1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)),
               lt_of_lt_of_le h.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))⟩
      · have hg_eq : g = k + 1 := by omega
        subst hg_eq
        have h := hC2 q hq3
        exact ⟨lt_of_lt_of_le h.1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)),
               lt_of_lt_of_le h.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))⟩

private theorem abc_nat_pow_lcdc (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_lcdc (a * b * c)) hrad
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

private theorem real_le_pow_lcdc {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [pow_one] using pow_le_pow_right₀ hx hk

private def nielBound_lcdc (k : ℕ) : ℕ := 2 ^ (4 ^ k)

private theorem abc_sigma_prime_pow_rad_lcdc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 2 ≤ N)
    (q e M_rad : ℕ) (hq : q.Prime) (he : 1 ≤ e) (hM : 0 < M_rad)
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (2 * e)) → r ∣ M_rad) :
    (q : ℝ) ^ ((2 * e - 1) * N - 2) < K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1) := by
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hqm1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hrad_le : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ q ^ 2 * M_rad := by
    have hstep : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤
        (q - 1) * q * M_rad := by
      refine radical_le_of_prime_dvd_lcdc (Nat.mul_pos (Nat.mul_pos hqm1_pos hq.pos) hM)
        fun r hr hpd ↦ ?_
      rw [one_mul] at hpd
      rcases hr.dvd_mul.mp hpd with h1 | hpow
      · rcases hr.dvd_mul.mp h1 with hqm1 | hσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 _) _
        · exact dvd_mul_of_dvd_right (hdiv r hr hσ) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpow) _) _
    refine le_trans hstep (Nat.mul_le_mul_right M_rad ?_)
    rw [sq]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1)
  have habc := abc_nat_pow_lcdc K hABC N Nat.one_pos (Nat.mul_pos hqm1_pos hσ_pos)
    (one_add_pred_mul_sigma_one_prime_pow hq (2 * e)) (Nat.coprime_one_left _) hrad_le (by omega)
  have hcomb : (q : ℝ) ^ ((2 * e - 1) * N - 2) * (q : ℝ) ^ (2 * N + 2) <
      (K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1)) * (q : ℝ) ^ (2 * N + 2) := by
    have hL : (q : ℝ) ^ ((2 * e - 1) * N - 2) * (q : ℝ) ^ (2 * N + 2) =
        ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ N := by
      rw [← pow_add, Nat.cast_pow, ← pow_mul]
      congr 1
      have hge2 : 2 ≤ (2 * e - 1) * N := le_trans (by omega : 2 ≤ 1 * N) (Nat.mul_le_mul_right N (by omega))
      have hmul : (2 * e - 1) * N + 2 * N = (2 * e + 1) * N := by
        zify [show 1 ≤ 2 * e by omega]; ring
      omega
    have hR : ((q ^ 2 * M_rad : ℕ) : ℝ) ^ (N + 1) = (M_rad : ℝ) ^ (N + 1) * (q : ℝ) ^ (2 * N + 2) := by
      push_cast; rw [mul_pow, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring, mul_comm]
    calc (q : ℝ) ^ ((2 * e - 1) * N - 2) * (q : ℝ) ^ (2 * N + 2)
        = ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ N := hL
      _ < K (1 / (N : ℝ)) ^ N * ((q ^ 2 * M_rad : ℕ) : ℝ) ^ (N + 1) := habc
      _ = K (1 / (N : ℝ)) ^ N * ((M_rad : ℝ) ^ (N + 1) * (q : ℝ) ^ (2 * N + 2)) := by rw [hR]
      _ = (K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1)) * (q : ℝ) ^ (2 * N + 2) := by ring
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

private theorem eq2_s_lower_bound_48_lcdc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (G₀ : ℕ) (hG₀ : 1 ≤ G₀)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : 3 ≤ P.m.factorization q₀) (hg_le : eulerGeneratorCofactor P q₀ ≤ G₀) :
    (q₀ : ℝ) ^ (94 * P.m.factorization q₀ - 198) <
      (K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * (P.s : ℝ) ^ 49 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_m_lcdc hodd P hq₀_m
  have hq₀m1_pos : 0 < q₀ - 1 := by omega
  set e₀ : ℕ := P.m.factorization q₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 1 ≤ g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := hstruct.2.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have hA_pos : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have heq2 : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hstruct.2.2.2.2.2.2.2.2.2.1
  set A : ℕ := g * (q₀ - 1) - 1
  set B : ℕ := q₀ ^ (2 * e₀ + 1)
  set C : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  set G : ℕ := Nat.gcd A B
  have hB_pos : 0 < B := pow_pos hq₀_p.pos _
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
  have hG_A : G ∣ A := Nat.gcd_dvd_left A B
  have hG_B : G ∣ B := Nat.gcd_dvd_right A B
  have hG_C : G ∣ C := by rw [← heq2]; exact dvd_add hG_A hG_B
  set A' : ℕ := A / G
  set B' : ℕ := B / G
  set C' : ℕ := C / G
  have hA_eq : G * A' = A := Nat.mul_div_cancel' hG_A
  have hB_eq : G * B' = B := Nat.mul_div_cancel' hG_B
  have hC_eq : G * C' = C := Nat.mul_div_cancel' hG_C
  have hA'_pos : 0 < A' := Nat.div_pos (Nat.le_of_dvd hA_pos hG_A) hG_pos
  have hB'_pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd hB_pos hG_B) hG_pos
  have hsum' : A' + B' = C' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact heq2)
  have hcop' : Nat.Coprime A' B' := Nat.coprime_div_gcd_div_gcd hG_pos
  set R' : ℕ := A' * q₀ * (2 * g * (q₀ - 1) * P.s * P.v)
  have hrad_le : radical (A' * B' * C') ≤ R' := by
    refine radical_le_of_prime_dvd_lcdc
      (Nat.mul_pos (Nat.mul_pos hA'_pos hq₀_p.pos)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hg_pos) hq₀m1_pos) P.hs_pos) P.hv_pos))
      fun r hr hpd ↦ ?_
    rcases hr.dvd_mul.mp hpd with hab | hc'
    · rcases hr.dvd_mul.mp hab with ha' | hb'
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha' _) _
      · have hrb : r ∣ q₀ ^ (2 * e₀ + 1) :=
          dvd_trans hb' ⟨G, by rw [mul_comm B' G]; exact hB_eq.symm⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrb) _) _
    · have hrc : r ∣ C := dvd_trans hc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
      dsimp only [C] at hrc
      rcases hr.dvd_mul.mp hrc with h1 | hv2
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h1 _) _
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _) _
  have hGR'_lt : G * R' < 2 * G₀ ^ 2 * q₀ ^ 3 * (P.s * P.v) := by
    have hA_lt : A < G₀ * q₀ := by
      calc A < g * (q₀ - 1) := Nat.sub_lt (Nat.mul_pos hg_pos hq₀m1_pos) Nat.one_pos
        _ < g * q₀ := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hq₀_p.pos Nat.one_pos) hg_pos
        _ ≤ G₀ * q₀ := Nat.mul_le_mul_right q₀ hg_le
    have hqm1_lt : q₀ - 1 < q₀ := Nat.sub_lt hq₀_p.pos Nat.one_pos
    calc G * R' = (G * A') * q₀ * (2 * g * (q₀ - 1) * P.s * P.v) := by dsimp only [R']; ring
      _ = A * q₀ * (2 * g * (q₀ - 1) * P.s * P.v) := by rw [hA_eq]
      _ < (G₀ * q₀) * q₀ * (2 * G₀ * q₀ * P.s * P.v) := by
          have h1 : A * q₀ < G₀ * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right hA_lt hq₀_p.pos
          have h2 : 2 * g * (q₀ - 1) * P.s * P.v < 2 * G₀ * q₀ * P.s * P.v := by
            have h2a : 2 * g * (q₀ - 1) < 2 * G₀ * q₀ :=
              calc 2 * g * (q₀ - 1) ≤ 2 * G₀ * (q₀ - 1) := by gcongr
                _ < 2 * G₀ * q₀ := Nat.mul_lt_mul_of_pos_left hqm1_lt (by omega)
            exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h2a P.hs_pos) P.hv_pos
          exact Nat.mul_lt_mul'' h1 h2
      _ = 2 * G₀ ^ 2 * q₀ ^ 3 * (P.s * P.v) := by ring
  have hsv2_lt : (P.s * P.v) ^ 2 < 3 * P.s * q₀ ^ (2 * e₀) := by
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p
      rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one] at h
      linarith
    have h2g : 2 * g * P.s * P.v ^ 2 < 3 * q₀ ^ (2 * e₀) := by
      have heq : 2 * g * P.s * P.v ^ 2 = σ 1 (q₀ ^ (2 * e₀)) + g := by
        rw [← hpg]; calc 2 * g * P.s * P.v ^ 2 = g * (2 * P.s * P.v ^ 2) := by ring
          _ = g * (P.p + 1) := by rw [hp1]
          _ = P.p * g + g := by ring
      rw [heq]; have := sigma_lt_two_mul_pow_lcdc (k := 2 * e₀) hq₀_p; omega
    have hsv2 : P.s * P.v ^ 2 < 3 * q₀ ^ (2 * e₀) := by
      have : P.s * P.v ^ 2 ≤ 2 * g * P.s * P.v ^ 2 := by
        have h1 : 1 ≤ 2 * g := by omega
        calc P.s * P.v ^ 2 = 1 * (P.s * P.v ^ 2) := (one_mul _).symm
          _ ≤ (2 * g) * (P.s * P.v ^ 2) := Nat.mul_le_mul_right _ h1
          _ = 2 * g * P.s * P.v ^ 2 := by ring
      omega
    calc (P.s * P.v) ^ 2 = P.s * (P.s * P.v ^ 2) := by ring
      _ < P.s * (3 * q₀ ^ (2 * e₀)) := Nat.mul_lt_mul_of_pos_left hsv2 P.hs_pos
      _ = 3 * P.s * q₀ ^ (2 * e₀) := by ring
  have habc := abc_nat_pow_lcdc K hABC 48 hA'_pos hB'_pos hsum' hcop' hrad_le (by decide)
  rw [show ((48 : ℕ) : ℝ) = 48 by norm_num] at habc
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hB_lt_C : B < C := by rw [← heq2]; exact Nat.lt_add_of_pos_left hA_pos
  have hstep1 : ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ 48 <
      K (1 / 48) ^ 48 * (2 * (G₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 3 * ((P.s : ℝ) * (P.v : ℝ))) ^ 49 := by
    have hG48_le : (G : ℝ) ^ 48 ≤ (G : ℝ) ^ 49 :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by decide)
    have hGR'_r : (G : ℝ) * (R' : ℝ) < 2 * (G₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 3 * ((P.s : ℝ) * (P.v : ℝ)) := by
      exact_mod_cast hGR'_lt
    calc ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ 48 = (B : ℝ) ^ 48 := rfl
      _ < (C : ℝ) ^ 48 := pow_lt_pow_left₀ (by exact_mod_cast hB_lt_C) (by positivity) (by decide)
      _ = (G : ℝ) ^ 48 * (C' : ℝ) ^ 48 := by rw [← hC_eq, Nat.cast_mul, mul_pow]
      _ < (G : ℝ) ^ 48 * (K (1 / 48) ^ 48 * (R' : ℝ) ^ 49) :=
          mul_lt_mul_of_pos_left habc (by positivity)
      _ = K (1 / 48) ^ 48 * ((G : ℝ) ^ 48 * (R' : ℝ) ^ 49) := by ring
      _ ≤ K (1 / 48) ^ 48 * ((G : ℝ) ^ 49 * (R' : ℝ) ^ 49) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG48_le (by positivity)) (by positivity)
      _ = K (1 / 48) ^ 48 * ((G : ℝ) * (R' : ℝ)) ^ 49 := by rw [mul_pow]
      _ < K (1 / 48) ^ 48 * (2 * (G₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 3 * ((P.s : ℝ) * (P.v : ℝ))) ^ 49 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hGR'_r (by positivity) (by decide)) (by positivity)
  have hsq := pow_lt_pow_left₀ hstep1 (by positivity) (by decide : 2 ≠ 0)
  have hsv2_r : ((P.s : ℝ) * (P.v : ℝ)) ^ 2 < 3 * (P.s : ℝ) * (q₀ : ℝ) ^ (2 * e₀) := by
    exact_mod_cast hsv2_lt
  have hcomb : (q₀ : ℝ) ^ (94 * e₀ - 198) * (q₀ : ℝ) ^ (98 * e₀ + 294) <
      ((K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * (P.s : ℝ) ^ 49) *
        (q₀ : ℝ) ^ (98 * e₀ + 294) := by
    have hL : (q₀ : ℝ) ^ (94 * e₀ - 198) * (q₀ : ℝ) ^ (98 * e₀ + 294) =
        (((q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ 48) ^ 2 := by
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
      exact congrArg (fun k ↦ (q₀ : ℝ) ^ k) (by clear * - he3; omega)
    have hR1 : (K (1 / 48) ^ 48 * (2 * (G₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 3 * ((P.s : ℝ) * (P.v : ℝ))) ^ 49) ^ 2 =
        K (1 / 48) ^ 96 * (4 * (G₀ : ℝ) ^ 4) ^ 49 * (q₀ : ℝ) ^ 294 * (((P.s : ℝ) * (P.v : ℝ)) ^ 2) ^ 49 := by
      have hbase : (2 * (G₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 3 * ((P.s : ℝ) * (P.v : ℝ))) ^ 2 =
          (4 * (G₀ : ℝ) ^ 4) * (q₀ : ℝ) ^ 6 * ((P.s : ℝ) * (P.v : ℝ)) ^ 2 := by ring
      have h49 : ((2 * (G₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 3 * ((P.s : ℝ) * (P.v : ℝ))) ^ 49) ^ 2 =
          (4 * (G₀ : ℝ) ^ 4) ^ 49 * (q₀ : ℝ) ^ 294 * (((P.s : ℝ) * (P.v : ℝ)) ^ 2) ^ 49 := by
        rw [← pow_mul, mul_comm 49 2, pow_mul, hbase, mul_pow, mul_pow, ← pow_mul]
      rw [mul_pow, ← pow_mul, show 48 * 2 = 96 by decide, h49]
      simp only [mul_assoc]
    have hR2 : K (1 / 48) ^ 96 * (4 * (G₀ : ℝ) ^ 4) ^ 49 * (q₀ : ℝ) ^ 294 *
          (3 * (P.s : ℝ) * (q₀ : ℝ) ^ (2 * e₀)) ^ 49 =
        ((K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * (P.s : ℝ) ^ 49) *
          (q₀ : ℝ) ^ (98 * e₀ + 294) := by
      have hmul49 : (4 * (G₀ : ℝ) ^ 4) ^ 49 * (3 : ℝ) ^ 49 = (12 * (G₀ : ℝ) ^ 4) ^ 49 := by
        rw [← mul_pow]; exact congrArg (· ^ 49) (by ring)
      have hpow : ((q₀ : ℝ) ^ (2 * e₀)) ^ 49 * (q₀ : ℝ) ^ 294 = (q₀ : ℝ) ^ (98 * e₀ + 294) := by
        rw [← pow_mul, ← pow_add]; exact congrArg (fun k ↦ (q₀ : ℝ) ^ k) (by ring)
      have hsplit : (3 * (P.s : ℝ) * (q₀ : ℝ) ^ (2 * e₀)) ^ 49 =
          (3 : ℝ) ^ 49 * (P.s : ℝ) ^ 49 * ((q₀ : ℝ) ^ (2 * e₀)) ^ 49 := by
        rw [mul_pow, mul_pow]
      rw [hsplit]
      set t1 := K (1 / 48) ^ 96
      set t2 := (4 * (G₀ : ℝ) ^ 4) ^ 49
      set t3 := (q₀ : ℝ) ^ 294
      set t4 := (3 : ℝ) ^ 49
      set t5 := (P.s : ℝ) ^ 49
      set t6 := ((q₀ : ℝ) ^ (2 * e₀)) ^ 49
      calc t1 * t2 * t3 * (t4 * t5 * t6)
          = (t1 * (t2 * t4) * t5) * (t6 * t3) := by ring
        _ = ((t1 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * t5) * (q₀ : ℝ) ^ (98 * e₀ + 294) := by
            rw [hmul49, hpow]
    rw [hL]
    calc (((q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ 48) ^ 2
        < (K (1 / 48) ^ 48 * (2 * (G₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 3 * ((P.s : ℝ) * (P.v : ℝ))) ^ 49) ^ 2 := hsq
      _ = K (1 / 48) ^ 96 * (4 * (G₀ : ℝ) ^ 4) ^ 49 * (q₀ : ℝ) ^ 294 * (((P.s : ℝ) * (P.v : ℝ)) ^ 2) ^ 49 := hR1
      _ < K (1 / 48) ^ 96 * (4 * (G₀ : ℝ) ^ 4) ^ 49 * (q₀ : ℝ) ^ 294 *
            (3 * (P.s : ℝ) * (q₀ : ℝ) ^ (2 * e₀)) ^ 49 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsv2_r (by positivity) (by decide))
            (mul_pos (mul_pos (pow_pos hK48_pos 96) (pow_pos (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr hG₀) 4)) 49))
              (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 294))
      _ = ((K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * (P.s : ℝ) ^ 49) *
            (q₀ : ℝ) ^ (98 * e₀ + 294) := hR2
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

private theorem granville_s_lower_bound_pow_lcdc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (e G₀ N : ℕ)
    (he : 2 ≤ e) (hG₀ : 1 ≤ G₀) (hN : 1 ≤ N) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n), P.α = 1 →
      q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e →
      P.p ∣ σ 1 (q₀ ^ (2 * e)) → eulerGeneratorCofactor P q₀ ≤ G₀ →
      (q₀ : ℝ) ^ ((2 * e - 2) * N - 1) < C_s * (P.s : ℝ) ^ N := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hG0_rpos : (0 : ℝ) < (G₀ : ℝ) := Nat.cast_pos.mpr hG₀
  set δ' : ℝ := 1 / (2 * (N : ℝ))
  have hδ'_pos : 0 < δ' := by positivity
  obtain ⟨C, hC_pos, hGran⟩ :=
    granville_rad_sigma_add_bounded_g_lcdc K hABC e G₀ (by omega) hG₀ δ' hδ'_pos
  refine ⟨(18 * (G₀ : ℝ) * C ^ 2) ^ N, by positivity,
    fun n q₀ hodd hperf P hα1 hq₀_m he0 hp_dvd hg_le ↦ ?_⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_m_lcdc hodd P hq₀_m
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he0]
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd'
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hg_pos : 1 ≤ g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e)) := by have h := hstruct.2.1; rwa [he0] at h
  have h3g_lt : 3 * g < q₀ ^ (2 * e) := by have h := hstruct.2.2.2.2.2.2.2.1; rwa [he0] at h
  have h2gsv2_eq : 2 * g * P.s * P.v ^ 2 = (∑ i ∈ Finset.range (2 * e + 1), q₀ ^ i) + g := by
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p
      rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one] at h
      linarith
    rw [← sigma_one_prime_pow hq₀_p, ← hpg]
    calc 2 * g * P.s * P.v ^ 2 = g * (2 * P.s * P.v ^ 2) := by ring
      _ = g * (P.p + 1) := by rw [hp1]
      _ = P.p * g + g := by ring
  have h2gsv2_lt : (2 * g * P.s * P.v ^ 2 : ℝ) < 3 * (q₀ : ℝ) ^ (2 * e) := by
    have hnat : 2 * g * P.s * P.v ^ 2 < 3 * q₀ ^ (2 * e) := by
      rw [h2gsv2_eq, ← sigma_one_prime_pow hq₀_p]
      have := sigma_lt_two_mul_pow_lcdc (k := 2 * e) hq₀_p; omega
    exact_mod_cast hnat
  have hrad_2gsv2 : radical (2 * g * P.s * P.v ^ 2) ≤ 2 * g * P.s * P.v := by
    refine radical_le_of_prime_dvd_lcdc
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hg_pos) P.hs_pos) P.hv_pos) fun r hr hpd ↦ ?_
    rcases hr.dvd_mul.mp hpd with h1 | hv2
    · exact dvd_mul_of_dvd_left h1 P.v
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
  have hv_lt : (P.v : ℝ) < 3 * C * (q₀ : ℝ) ^ (1 + δ') := by
    have hg_bd := (hGran g hg_pos hg_le q₀ hq₀_ge3).2
    rw [← h2gsv2_eq] at hg_bd
    have hrad_r : (radical (2 * g * P.s * P.v ^ 2) : ℝ) ≤ (2 * g * P.s * P.v : ℝ) := by
      exact_mod_cast hrad_2gsv2
    have hmul : (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') * (P.v : ℝ) < C * (3 * (q₀ : ℝ) ^ (2 * e)) := by
      calc (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') * (P.v : ℝ)
          < (C * (radical (2 * g * P.s * P.v ^ 2) : ℝ)) * (P.v : ℝ) :=
            mul_lt_mul_of_pos_right hg_bd (Nat.cast_pos.mpr P.hv_pos)
        _ ≤ C * (2 * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by simpa using hrad_r) hC_pos.le) (Nat.cast_nonneg _)
        _ = C * (2 * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2) := by ring
        _ < C * (3 * (q₀ : ℝ) ^ (2 * e)) := mul_lt_mul_of_pos_left h2gsv2_lt hC_pos
    have hq_split : (q₀ : ℝ) ^ (2 * e) =
        (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') * (q₀ : ℝ) ^ (1 + δ') := by
      rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e), ← Real.rpow_add hq₀_rpos]
      congr 1; push_cast; ring
    rw [hq_split] at hmul
    have hmul' : (P.v : ℝ) * (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') <
        (3 * C * (q₀ : ℝ) ^ (1 + δ')) * (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') := by linarith
    exact lt_of_mul_lt_mul_right hmul' (by positivity)
  have hs_lb : (q₀ : ℝ) ^ (2 * (e : ℝ) - 2 - 2 * δ') < 18 * (G₀ : ℝ) * C ^ 2 * (P.s : ℝ) := by
    have hq2e_lt : (q₀ : ℝ) ^ (2 * e) < 2 * (G₀ : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2 := by
      have hnat : q₀ ^ (2 * e) < 2 * G₀ * P.s * P.v ^ 2 := by
        have h1 : q₀ ^ (2 * e) < 2 * g * P.s * P.v ^ 2 := by
          rw [h2gsv2_eq, ← sigma_one_prime_pow hq₀_p]
          have := pow_lt_sigma_lcdc hq₀_p (by omega : 1 ≤ 2 * e); omega
        have h2 : 2 * g * P.s * P.v ^ 2 ≤ 2 * G₀ * P.s * P.v ^ 2 := by gcongr
        omega
      exact_mod_cast hnat
    have hv2_lt : (P.v : ℝ) ^ 2 < 9 * C ^ 2 * (q₀ : ℝ) ^ (2 + 2 * δ') := by
      have h1 := pow_lt_pow_left₀ hv_lt (Nat.cast_nonneg P.v) (by decide : 2 ≠ 0)
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ (1 + δ')) 2,
        ← Real.rpow_mul hq₀_rpos.le] at h1
      have hexp : (1 + δ') * (2 : ℕ) = 2 + 2 * δ' := by push_cast; ring
      rw [hexp] at h1; linarith
    have hcomb : (q₀ : ℝ) ^ (2 * e) <
        (18 * (G₀ : ℝ) * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (2 + 2 * δ') := by
      calc (q₀ : ℝ) ^ (2 * e) < 2 * (G₀ : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2 := hq2e_lt
        _ < 2 * (G₀ : ℝ) * (P.s : ℝ) * (9 * C ^ 2 * (q₀ : ℝ) ^ (2 + 2 * δ')) :=
            mul_lt_mul_of_pos_left hv2_lt
              (mul_pos (mul_pos (by norm_num) hG0_rpos) (Nat.cast_pos.mpr P.hs_pos))
        _ = (18 * (G₀ : ℝ) * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (2 + 2 * δ') := by ring
    have hq_split : (q₀ : ℝ) ^ (2 * e) =
        (q₀ : ℝ) ^ (2 * (e : ℝ) - 2 - 2 * δ') * (q₀ : ℝ) ^ (2 + 2 * δ') := by
      rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e), ← Real.rpow_add hq₀_rpos]
      congr 1; push_cast; ring
    rw [hq_split] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hpow := pow_lt_pow_left₀ hs_lb (Real.rpow_nonneg hq₀_rpos.le _) (by omega : N ≠ 0)
  rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) N, ← Real.rpow_mul hq₀_rpos.le, mul_pow] at hpow
  have hexp : (2 * (e : ℝ) - 2 - 2 * δ') * (N : ℝ) = (((2 * e - 2) * N - 1 : ℕ) : ℝ) := by
    have h2δ : 2 * δ' * (N : ℝ) = 1 := by dsimp only [δ']; field_simp [hN_rpos.ne']
    have hge1 : 1 ≤ (2 * e - 2) * N := Nat.mul_pos (by omega) hN
    rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * e),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linear_combination -h2δ
  rwa [hexp, Real.rpow_natCast] at hpow

private theorem omega_three_sorted_primes_lcdc {n : ℕ} (P : OddPerfectParams n)
    (hω3 : omega P.index = 3) :
    ∃ q₁ q₂ q₃ : ℕ, q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} := by
  unfold omega at hω3
  obtain ⟨a, b, c, hab, hac, hbc, hpf⟩ := Finset.card_eq_three.mp hω3
  have hsort : ∀ x y z : ℕ, x ≠ y → x ≠ z → y ≠ z →
      ∃ u v w : ℕ, u < v ∧ v < w ∧ ({x, y, z} : Finset ℕ) = {u, v, w} := by
    intro x y z hxy hxz hyz
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hyz with h3 | h3
    · exact ⟨x, y, z, h1, h3, rfl⟩
    · exact ⟨x, z, y, h2, h3, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · omega
    · exact ⟨z, x, y, h2, h1, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨y, x, z, h1, h2, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · omega
    · exact ⟨y, z, x, h3, h2, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨z, y, x, h3, h1, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  obtain ⟨q₁, q₂, q₃, h12, h23, heq⟩ := hsort a b c hab hac hbc
  exact ⟨q₁, q₂, q₃, h12, h23, hpf.trans heq⟩

private theorem sigma_prime_pow_dvd_index_of_ne_lcdc
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_d : q ∈ P.index.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have heq : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
  rw [← heq] at hrest
  exact hrest.2.2.2.1 q (prime_mem_m_of_mem_index_lcdc P hq_d).1 hne

private theorem rad_index_lt_cube_lcdc {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hpf : P.index.primeFactors = {q₁, q₂, q₃})
    (hq₃_pos : 0 < q₃) :
    radical P.index < q₃ ^ 3 := by
  have hrad_eq : radical P.index = q₁ * q₂ * q₃ := by
    unfold radical
    rw [hpf,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, mul_assoc]
  rw [hrad_eq]
  have h1 : q₁ * q₂ < q₃ * q₃ := Nat.mul_lt_mul'' (lt_trans h12 h23) h23
  calc q₁ * q₂ * q₃ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right h1 hq₃_pos
    _ = q₃ ^ 3 := by ring

private theorem s_le_G0_mul_other_lcdc {n q₀ qa qb G₀ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hG₀ : 1 ≤ G₀) (hg_le : eulerGeneratorCofactor P q₀ ≤ G₀)
    (hqa_pos : 0 < qa) (hqb_pos : 0 < qb) (hqa_ne_qb : qa ≠ qb)
    (hsub : P.index.primeFactors ⊆ {q₀, qa, qb}) :
    P.s ≤ G₀ * qa * qb := by
  have hrad_s : radical P.s = P.s := by
    unfold radical
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self P.hs_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h1 : 1 ≤ P.s.factorization r :=
      (hrp.dvd_iff_one_le_factorization P.hs_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    have h2 : ¬ 2 ≤ P.s.factorization r := fun hge ↦
      hrp.not_isUnit (P.hs_squarefree r (by
        rw [← sq]; exact (hrp.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr hge))
    have : P.s.factorization r = 1 := by omega
    rw [this, pow_one]
  have hs_sub : P.s.primeFactors ⊆ P.index.primeFactors := fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      dvd_trans (Nat.dvd_of_mem_primeFactors hr) ⟨P.u ^ 2, rfl⟩, (index_pos_lcdc P).ne'⟩
  by_cases hq0_s : q₀ ∣ P.s
  · have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
    have h2q0 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hq0_s)
    have hq0_le_G0 : q₀ ≤ G₀ := by have := Nat.le_of_dvd (by omega) h2q0; omega
    have hprod_le : ∏ r ∈ ({q₀, qa, qb} : Finset ℕ), r ≤ q₀ * qa * qb := by
      by_cases h1 : q₀ ∈ ({qa, qb} : Finset ℕ)
      · rw [Finset.insert_eq_of_mem h1, Finset.prod_insert (by simp [hqa_ne_qb]), Finset.prod_singleton]
        calc qa * qb = 1 * (qa * qb) := (one_mul _).symm
          _ ≤ q₀ * (qa * qb) := Nat.mul_le_mul_right _ (Nat.prime_of_mem_primeFactors hq₀_m).one_le
          _ = q₀ * qa * qb := by ring
      · rw [Finset.prod_insert h1, Finset.prod_insert (by simp [hqa_ne_qb]), Finset.prod_singleton]
        ring_nf; exact le_rfl
    have hs_dvd : P.s ∣ ∏ r ∈ ({q₀, qa, qb} : Finset ℕ), r := by
      rw [← hrad_s]; unfold radical
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Subset.trans hs_sub hsub)
    have hpos_prod : 0 < ∏ r ∈ ({q₀, qa, qb} : Finset ℕ), r := by
      refine Finset.prod_pos fun r hr ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact (Nat.prime_of_mem_primeFactors hq₀_m).pos
      · exact hqa_pos
      · exact hqb_pos
    calc P.s ≤ ∏ r ∈ ({q₀, qa, qb} : Finset ℕ), r := Nat.le_of_dvd hpos_prod hs_dvd
      _ ≤ q₀ * qa * qb := hprod_le
      _ ≤ G₀ * qa * qb := Nat.mul_le_mul_right qb (Nat.mul_le_mul_right qa hq0_le_G0)
  · have hs_sub2 : P.s.primeFactors ⊆ {qa, qb} := by
      intro r hr
      have hmem := hsub (hs_sub hr)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | h2 | h3
      · exact absurd (Nat.dvd_of_mem_primeFactors hr) hq0_s
      · exact Or.inl h2
      · exact Or.inr h3
    have hs_dvd : P.s ∣ qa * qb := by
      rw [← hrad_s]; unfold radical
      have hprod : ∏ r ∈ ({qa, qb} : Finset ℕ), r = qa * qb := by
        rw [Finset.prod_insert (by simp [hqa_ne_qb]), Finset.prod_singleton]
      rw [← hprod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hs_sub2
    calc P.s ≤ qa * qb := Nat.le_of_dvd (Nat.mul_pos hqa_pos hqb_pos) hs_dvd
      _ = 1 * qa * qb := by ring
      _ ≤ G₀ * qa * qb := Nat.mul_le_mul_right qb (Nat.mul_le_mul_right qa hG₀)

private theorem niel_bound_omega_three_lcdc
    {n q₀ q₁ q₂ q₃ E : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hpf : P.index.primeFactors = {q₁, q₂, q₃})
    (hsum : P.m.factorization q₁ + P.m.factorization q₂ + P.m.factorization q₃ ≤ E) :
    n < nielBound_lcdc (2 * E + 2) := by
  unfold nielBound_lcdc
  obtain ⟨_, hΩ_le, hn_lt⟩ :=
    alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
  have hsum_pf : ∑ q ∈ P.index.primeFactors, P.m.factorization q =
      P.m.factorization q₁ + P.m.factorization q₂ + P.m.factorization q₃ := by
    rw [hpf,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.sum_singleton, add_assoc]
  have hΩ_bd : bigOmega P.index + 2 ≤ 2 * E + 2 := by omega
  exact lt_of_lt_of_le hn_lt
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hΩ_bd))

private theorem prime_pow_factorization_eq_lcdc {m p q : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hsupp : ∀ r ∈ m.primeFactors, r ∣ p * q) :
    m = p ^ m.factorization p * q ^ m.factorization q := by
  refine Nat.eq_of_factorization_eq hm.ne' (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne' fun r ↦ ?_
  rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne', add_apply,
    hp.factorization_pow, hq.factorization_pow, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hrp : p = r
  · subst hrp; simp only [↓reduceIte, hne, add_zero]
  · by_cases hrq : q = r
    · subst hrq; simp only [Ne.symm hne, ↓reduceIte, zero_add]
    · simp only [Ne.symm hrp, Ne.symm hrq, ↓reduceIte, add_zero]
      by_contra hne0
      have hr_mem : r ∈ m.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne0
      have hr_prime := Nat.prime_of_mem_primeFactors hr_mem
      rcases hr_prime.dvd_mul.mp (hsupp r hr_mem) with h1 | h2
      · exact hrp ((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp h1).symm
      · exact hrq ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp h2).symm

private theorem lock_c_omega3_qmax_bounded_g_lcdc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (G₀ : ℕ) (hG₀ : 1 ≤ G₀) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₂ q₀ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₀ →
      P.index.primeFactors = {q₁, q₂, q₀} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      2 ≤ P.m.factorization q₀ → P.m.factorization q₀ ≠ 4 →
      eulerGeneratorCofactor P q₀ ≤ G₀ → n < B := by
  obtain ⟨C₂, hC2_pos, hG2⟩ := granville_s_lower_bound_pow_lcdc K hABC 2 G₀ 12 (by decide) hG₀ (by decide)
  obtain ⟨C₃, hC3_pos, hG3⟩ := granville_s_lower_bound_pow_lcdc K hABC 3 G₀ 2 (by decide) hG₀ (by decide)
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hG0_rpos : (0 : ℝ) < (G₀ : ℝ) := Nat.cast_pos.mpr hG₀
  set C_eq2 : ℝ := K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49 * (G₀ : ℝ) ^ 49
  set M_q0 : ℝ := max (max (C_eq2 + 1) (C₃ * (G₀ : ℝ) ^ 2 + 1))
    ((C₂ * (G₀ : ℝ) ^ 12) ^ 35 * K (1 / 24) ^ 144 + 1)
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M_q0
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 3)
  refine ⟨max B_rad (nielBound_lcdc 10) + 1,
    fun n hodd hperf P q₁ q₂ q₀ hα1 h12 h20 hpf hq₀_m hp_dvd he0_ge2 he0_ne4 hg_le ↦ ?_⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hs_le : P.s ≤ G₀ * q₁ * q₂ :=
    s_le_G0_mul_other_lcdc hodd hperf P hα1 hq₀_m hp_dvd hG₀ hg_le hq₁_p.pos hq₂_p.pos h12.ne
      (by rw [hpf]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  have hclose_q0 : (q₀ : ℝ) < M_q0 → n < max B_rad (nielBound_lcdc 10) + 1 := fun hlt ↦ by
    have hq0_lt : q₀ < Q_bd := Nat.cast_lt.mp (lt_trans hlt hQ_bd)
    have hrad : radical P.index ≤ Q_bd ^ 3 :=
      le_trans (rad_index_lt_cube_lcdc P h12 h20 hpf hq₀_p.pos).le (Nat.pow_le_pow_left hq0_lt.le 3)
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad) (le_trans (le_max_left _ _) (Nat.le_succ _))
  have hs_rle : (P.s : ℝ) ≤ (G₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hs_le
  have hs_lt_q02 : (P.s : ℝ) < (G₀ : ℝ) * (q₀ : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) * (q₂ : ℝ) < (q₀ : ℝ) ^ 2 := by
      have hnat : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans h12 h20) h20
      simpa only [sq, Nat.cast_mul] using (Nat.cast_lt (α := ℝ)).mpr hnat
    calc (P.s : ℝ) ≤ (G₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by linarith
      _ < (G₀ : ℝ) * (q₀ : ℝ) ^ 2 := mul_lt_mul_of_pos_left h1 hG0_rpos
  rcases (by omega : P.m.factorization q₀ = 2 ∨ P.m.factorization q₀ = 3 ∨ 5 ≤ P.m.factorization q₀) with
    he0_2 | he0_3 | he0_5
  · -- `e₀ = 2`: Granville `G_{5,g}` gives `q₀^11 < C₂ * G₀^12 * q_i^12` for both `q₁, q₂`.
    have hgran := hG2 n q₀ hodd hperf P hα1 hq₀_m he0_2 (he0_2 ▸ hp_dvd) hg_le
    rw [show (2 * 2 - 2) * 12 - 1 = 23 by decide] at hgran
    have hq1_lb : (q₀ : ℝ) ^ 11 < (C₂ * (G₀ : ℝ) ^ 12) * (q₁ : ℝ) ^ 12 := by
      have hq2_lt : (q₂ : ℝ) < (q₀ : ℝ) := by exact_mod_cast h20
      have hcomb : (q₀ : ℝ) ^ 11 * (q₀ : ℝ) ^ 12 < ((C₂ * (G₀ : ℝ) ^ 12) * (q₁ : ℝ) ^ 12) * (q₀ : ℝ) ^ 12 := by
        calc (q₀ : ℝ) ^ 11 * (q₀ : ℝ) ^ 12 = (q₀ : ℝ) ^ 23 := by ring
          _ < C₂ * (P.s : ℝ) ^ 12 := hgran
          _ ≤ C₂ * ((G₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ^ 12 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rle 12) hC2_pos.le
          _ < C₂ * ((G₀ : ℝ) * (q₁ : ℝ) * (q₀ : ℝ)) ^ 12 := by
              refine mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ?_ (by positivity) (by decide)) hC2_pos
              exact mul_lt_mul_of_pos_left hq2_lt (mul_pos hG0_rpos (Nat.cast_pos.mpr hq₁_p.pos))
          _ = ((C₂ * (G₀ : ℝ) ^ 12) * (q₁ : ℝ) ^ 12) * (q₀ : ℝ) ^ 12 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hclose_pair : ∀ qi qj : ℕ, qi ∈ P.index.primeFactors → qj ∈ P.index.primeFactors →
        qi < q₀ → qj < q₀ → qi ≠ qj →
        (∀ r ∈ P.index.primeFactors, r = qi ∨ r = qj ∨ r = q₀) →
        (q₀ : ℝ) ^ 11 < (C₂ * (G₀ : ℝ) ^ 12) * (qi : ℝ) ^ 12 → 2 ≤ P.m.factorization qi →
        n < max B_rad (nielBound_lcdc 10) + 1 := by
      intro qi qj hqi_d hqj_d hqi_lt hqj_lt _ hmem hqi_lb hei2
      have hqi_p : qi.Prime := Nat.prime_of_mem_primeFactors hqi_d
      have hqj_p : qj.Prime := Nat.prime_of_mem_primeFactors hqj_d
      have hσ_dvd := sigma_prime_pow_dvd_index_of_ne_lcdc hodd hperf P hα1 hq₀_m hp_dvd hqi_d hqi_lt.ne
      have habc := abc_sigma_prime_pow_rad_lcdc K hABC 24 (by decide) qi (P.m.factorization qi)
        (qj * q₀) hqi_p (by omega) (Nat.mul_pos hqj_p.pos hq₀_p.pos) fun r hr hrσ ↦ by
          have hcop : Nat.Coprime qi (σ 1 (qi ^ (2 * P.m.factorization qi))) :=
            coprime_prime_sigma_one_prime_pow hqi_p _
          have hr_ne : r ≠ qi := fun h ↦ by
            subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
          have hrd : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ_dvd, (index_pos_lcdc P).ne'⟩
          rcases hmem r hrd with rfl | rfl | rfl
          · exact absurd rfl hr_ne
          · exact dvd_mul_right r q₀
          · exact dvd_mul_left r qj
      rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at habc
      have hqi70 : (qi : ℝ) ^ 70 < K (1 / 24) ^ 24 * (q₀ : ℝ) ^ 50 := by
        have hle70 : 70 ≤ (2 * P.m.factorization qi - 1) * 24 - 2 := by omega
        have h1 : (qi : ℝ) ^ 70 ≤ (qi : ℝ) ^ ((2 * P.m.factorization qi - 1) * 24 - 2) :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hqi_p.one_le) hle70
        have h2 : ((qj * q₀ : ℕ) : ℝ) < (q₀ : ℝ) ^ 2 := by
          have : qj * q₀ < q₀ * q₀ := Nat.mul_lt_mul_of_pos_right hqj_lt hq₀_p.pos
          simpa only [sq, Nat.cast_mul] using (Nat.cast_lt (α := ℝ)).mpr this
        calc (qi : ℝ) ^ 70 ≤ (qi : ℝ) ^ ((2 * P.m.factorization qi - 1) * 24 - 2) := h1
          _ < K (1 / 24) ^ 24 * ((qj * q₀ : ℕ) : ℝ) ^ 25 := habc
          _ < K (1 / 24) ^ 24 * ((q₀ : ℝ) ^ 2) ^ 25 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h2 (by positivity) (by decide)) (by positivity)
          _ = K (1 / 24) ^ 24 * (q₀ : ℝ) ^ 50 := by rw [← pow_mul]
      have hq85 : (q₀ : ℝ) ^ 85 < (C₂ * (G₀ : ℝ) ^ 12) ^ 35 * K (1 / 24) ^ 144 := by
        have h35 := pow_lt_pow_left₀ hqi_lb (by positivity) (by decide : 35 ≠ 0)
        have h6 := pow_lt_pow_left₀ hqi70 (by positivity) (by decide : 6 ≠ 0)
        have hcomb : (q₀ : ℝ) ^ 85 * (q₀ : ℝ) ^ 300 <
            ((C₂ * (G₀ : ℝ) ^ 12) ^ 35 * K (1 / 24) ^ 144) * (q₀ : ℝ) ^ 300 := by
          calc (q₀ : ℝ) ^ 85 * (q₀ : ℝ) ^ 300 = ((q₀ : ℝ) ^ 11) ^ 35 := by ring
            _ < ((C₂ * (G₀ : ℝ) ^ 12) * (qi : ℝ) ^ 12) ^ 35 := h35
            _ = (C₂ * (G₀ : ℝ) ^ 12) ^ 35 * ((qi : ℝ) ^ 70) ^ 6 := by ring
            _ < (C₂ * (G₀ : ℝ) ^ 12) ^ 35 * (K (1 / 24) ^ 24 * (q₀ : ℝ) ^ 50) ^ 6 :=
                mul_lt_mul_of_pos_left h6 (by positivity)
            _ = ((C₂ * (G₀ : ℝ) ^ 12) ^ 35 * K (1 / 24) ^ 144) * (q₀ : ℝ) ^ 300 := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq_le : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 85 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
      exact hclose_q0 (lt_of_le_of_lt hq_le (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
    by_cases he1 : 2 ≤ P.m.factorization q₁
    · exact hclose_pair q₁ q₂ hq₁_d hq₂_d (lt_trans h12 h20) h20 h12.ne
        (fun r hr ↦ by rw [hpf] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; exact hr)
        hq1_lb he1
    · by_cases he2 : 2 ≤ P.m.factorization q₂
      · have hq2_lb : (q₀ : ℝ) ^ 11 < (C₂ * (G₀ : ℝ) ^ 12) * (q₂ : ℝ) ^ 12 :=
          lt_trans hq1_lb (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ (by exact_mod_cast h12) (Nat.cast_nonneg q₁) (by decide)) (by positivity))
        exact hclose_pair q₂ q₁ hq₂_d hq₁_d h20 (lt_trans h12 h20) h12.ne'
          (fun r hr ↦ by rw [hpf] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; tauto)
          hq2_lb he2
      · have hn10 := niel_bound_omega_three_lcdc hodd hperf P hα1 hq₀_m hp_dvd h12 h20 hpf
          (E := 4) (by omega)
        exact lt_of_lt_of_le hn10 (le_trans (le_max_right _ _) (Nat.le_succ _))
  · -- `e₀ = 3`: Granville `G_{7,g}` gives `q₀^7 < C₃ * P.s^2 < C₃ * G₀^2 * q₀^4 ⇒ q₀^3 < C₃ * G₀^2`.
    have hgran := hG3 n q₀ hodd hperf P hα1 hq₀_m he0_3 (he0_3 ▸ hp_dvd) hg_le
    rw [show (2 * 3 - 2) * 2 - 1 = 7 by decide] at hgran
    have hq3 : (q₀ : ℝ) ^ 3 < C₃ * (G₀ : ℝ) ^ 2 := by
      have hcomb : (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 4 < (C₃ * (G₀ : ℝ) ^ 2) * (q₀ : ℝ) ^ 4 := by
        calc (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 4 = (q₀ : ℝ) ^ 7 := by ring
          _ < C₃ * (P.s : ℝ) ^ 2 := hgran
          _ < C₃ * ((G₀ : ℝ) * (q₀ : ℝ) ^ 2) ^ 2 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt_q02 (Nat.cast_nonneg _) (by decide)) hC3_pos
          _ = (C₃ * (G₀ : ℝ) ^ 2) * (q₀ : ℝ) ^ 4 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq_le : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 3 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
    exact hclose_q0 (lt_of_le_of_lt hq_le (lt_of_lt_of_le (by linarith)
      (le_trans (le_max_right _ _) (le_max_left _ _))))
  · -- `5 ≤ e₀`: uniform `Eq2(1/48)` gives `q₀^272 < C_eq2 * q₀^98 ⇒ q₀^174 < C_eq2`.
    have heq2 := eq2_s_lower_bound_48_lcdc K hABC G₀ hG₀ hodd hperf P hα1 hq₀_m hp_dvd (by omega) hg_le
    have hq174 : (q₀ : ℝ) ^ 174 < C_eq2 := by
      have h272 : 272 ≤ 94 * P.m.factorization q₀ - 198 := by omega
      have hcomb : (q₀ : ℝ) ^ 174 * (q₀ : ℝ) ^ 98 < C_eq2 * (q₀ : ℝ) ^ 98 := by
        calc (q₀ : ℝ) ^ 174 * (q₀ : ℝ) ^ 98 = (q₀ : ℝ) ^ 272 := by ring
          _ ≤ (q₀ : ℝ) ^ (94 * P.m.factorization q₀ - 198) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) h272
          _ < (K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * (P.s : ℝ) ^ 49 := heq2
          _ < (K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * ((G₀ : ℝ) * (q₀ : ℝ) ^ 2) ^ 49 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt_q02 (Nat.cast_nonneg _) (by decide))
                (mul_pos (pow_pos hK48_pos 96) (pow_pos (mul_pos (by norm_num) (pow_pos hG0_rpos 4)) 49))
          _ = C_eq2 * (q₀ : ℝ) ^ 98 := by dsimp only [C_eq2]; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq_le : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 174 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
    exact hclose_q0 (lt_of_le_of_lt hq_le (lt_of_lt_of_le (by linarith)
      (le_trans (le_max_left _ _) (le_max_left _ _))))

private theorem lock_c_omega3_emax_ge2_bound_lcdc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h12 : q₁ < q₂) (h23 : q₂ < q₃)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃})
    (hq₀_m : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq0_lt3 : q₀ < q₃) (he3_ge2 : 2 ≤ P.m.factorization q₃) :
    (q₃ : ℝ) < K (1 / 8) ^ 8 := by
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hσ_dvd := sigma_prime_pow_dvd_index_of_ne_lcdc hodd hperf P hα1 hq₀_m hp_dvd hq₃_d hq0_lt3.ne'
  have habc := abc_sigma_prime_pow_rad_lcdc K hABC 8 (by decide) q₃ (P.m.factorization q₃) (q₁ * q₂)
    hq₃_p (by omega) (Nat.mul_pos hq₁_p.pos hq₂_p.pos) fun r hr hrσ ↦ by
      have hcop := coprime_prime_sigma_one_prime_pow hq₃_p (2 * P.m.factorization q₃)
      have hr_ne : r ≠ q₃ := fun h ↦ by
        subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
      have hrd : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ_dvd, (index_pos_lcdc P).ne'⟩
      rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
      rcases hrd with rfl | rfl | rfl
      · exact dvd_mul_right r q₂
      · exact dvd_mul_left r q₁
      · exact absurd rfl hr_ne
  rw [show ((8 : ℕ) : ℝ) = 8 by norm_num] at habc
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
  have hq3_4 : (q₃ : ℝ) ^ 4 < K (1 / 8) ^ 8 := by
    have h22 : 22 ≤ (2 * P.m.factorization q₃ - 1) * 8 - 2 := by omega
    have h12_lt : ((q₁ * q₂ : ℕ) : ℝ) < (q₃ : ℝ) ^ 2 := by
      have : q₁ * q₂ < q₃ * q₃ := Nat.mul_lt_mul'' (lt_trans h12 h23) h23
      simpa only [sq, Nat.cast_mul] using (Nat.cast_lt (α := ℝ)).mpr this
    have hcomb : (q₃ : ℝ) ^ 4 * (q₃ : ℝ) ^ 18 < K (1 / 8) ^ 8 * (q₃ : ℝ) ^ 18 := by
      calc (q₃ : ℝ) ^ 4 * (q₃ : ℝ) ^ 18 = (q₃ : ℝ) ^ 22 := by ring
        _ ≤ (q₃ : ℝ) ^ ((2 * P.m.factorization q₃ - 1) * 8 - 2) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) h22
        _ < K (1 / 8) ^ 8 * ((q₁ * q₂ : ℕ) : ℝ) ^ 9 := habc
        _ < K (1 / 8) ^ 8 * ((q₃ : ℝ) ^ 2) ^ 9 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12_lt (by positivity) (by decide)) (pow_pos hK8_pos 8)
        _ = K (1 / 8) ^ 8 * (q₃ : ℝ) ^ 18 := by rw [← pow_mul]
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hle : (q₃ : ℝ) ≤ (q₃ : ℝ) ^ 4 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₃_p.one_le) (by decide)
  exact lt_of_le_of_lt hle hq3_4

private theorem lock_c_omega3_ordA_bounded_g_lcdc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (G₀ : ℕ) (hG₀ : 1 ≤ G₀) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₀ q₃ : ℕ),
      P.α = 1 → q₁ < q₀ → q₀ < q₃ →
      P.index.primeFactors = {q₁, q₀, q₃} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      2 ≤ P.m.factorization q₀ → P.m.factorization q₀ ≠ 4 →
      eulerGeneratorCofactor P q₀ ≤ G₀ → n < B := by
  obtain ⟨C₂, hC2_pos, hG2⟩ := granville_s_lower_bound_pow_lcdc K hABC 2 G₀ 48 (by decide) hG₀ (by decide)
  obtain ⟨C₃, hC3_pos, hG3⟩ := granville_s_lower_bound_pow_lcdc K hABC 3 G₀ 48 (by decide) hG₀ (by decide)
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hG0_rpos : (0 : ℝ) < (G₀ : ℝ) := Nat.cast_pos.mpr hG₀
  set C_eq2 : ℝ := K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49 * (G₀ : ℝ) ^ 49
  set M_2 : ℝ := K (1 / 96) ^ (96 * 36) * (C₂ * (G₀ : ℝ) ^ 48) ^ 38
  set M_3 : ℝ := K (1 / 96) ^ (96 * 34) * (C₃ * (G₀ : ℝ) ^ 48) ^ 18
  set M_5 : ℝ := K (1 / 48) ^ (48 * 223) * C_eq2 ^ 98
  set M_q3 : ℝ := max (max (K (1 / 8) ^ 8 + 1) (M_2 + 1)) (max (M_3 + 1) (M_5 + 1))
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M_q3
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 3)
  refine ⟨max B_rad (nielBound_lcdc 14) + 1,
    fun n hodd hperf P q₁ q₀ q₃ hα1 h10 h03 hpf hq₀_m hp_dvd he0_ge2 he0_ne4 hg_le ↦ ?_⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hclose_q3 : (q₃ : ℝ) < M_q3 → n < max B_rad (nielBound_lcdc 14) + 1 := fun hlt ↦ by
    have hq3_lt : q₃ < Q_bd := Nat.cast_lt.mp (lt_trans hlt hQ_bd)
    have hrad : radical P.index ≤ Q_bd ^ 3 :=
      le_trans (rad_index_lt_cube_lcdc P h10 h03 hpf hq₃_p.pos).le (Nat.pow_le_pow_left hq3_lt.le 3)
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad) (le_trans (le_max_left _ _) (Nat.le_succ _))
  by_cases he3_ge2 : 2 ≤ P.m.factorization q₃
  · have hq3 := lock_c_omega3_emax_ge2_bound_lcdc K hABC hodd hperf P hα1 h10 h03 hpf hq₀_m hp_dvd h03 he3_ge2
    exact hclose_q3 (lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have he3_1 : P.m.factorization q₃ = 1 := by
    have := (prime_mem_m_of_mem_index_lcdc P hq₃_d).2; omega
  have hs_le : P.s ≤ G₀ * q₁ * q₃ :=
    s_le_G0_mul_other_lcdc hodd hperf P hα1 hq₀_m hp_dvd hG₀ hg_le hq₁_p.pos hq₃_p.pos (lt_trans h10 h03).ne
      (by rw [hpf]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  have hs_rle : (P.s : ℝ) ≤ (G₀ : ℝ) * (q₁ : ℝ) * (q₃ : ℝ) := by exact_mod_cast hs_le
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_lcdc hodd hperf P hα1 hq₀_m hp_dvd hq₁_d h10.ne
  have hσ3_dvd := sigma_prime_pow_dvd_index_of_ne_lcdc hodd hperf P hα1 hq₀_m hp_dvd hq₃_d h03.ne'
  have hdiv_q1 : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) → r ∣ q₀ * q₃ := fun r hr hrσ ↦ by
    have hcop := coprime_prime_sigma_one_prime_pow hq₁_p (2 * P.m.factorization q₁)
    have hr_ne : r ≠ q₁ := fun h ↦ by
      subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
    have hrd : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ1_dvd, (index_pos_lcdc P).ne'⟩
    rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
    rcases hrd with rfl | rfl | rfl
    · exact absurd rfl hr_ne
    · exact dvd_mul_right r q₃
    · exact dvd_mul_left r q₀
  have hdiv_q3 : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) → r ∣ q₁ * q₀ := fun r hr hrσ ↦ by
    have hcop := coprime_prime_sigma_one_prime_pow hq₃_p (2 * P.m.factorization q₃)
    have hr_ne : r ≠ q₃ := fun h ↦ by
      subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
    have hrd : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ3_dvd, (index_pos_lcdc P).ne'⟩
    rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
    rcases hrd with rfl | rfl | rfl
    · exact dvd_mul_right r q₀
    · exact dvd_mul_left r q₁
    · exact absurd rfl hr_ne
  rcases (by omega : P.m.factorization q₀ = 2 ∨ P.m.factorization q₀ = 3 ∨ 5 ≤ P.m.factorization q₀) with
    he0_2 | he0_3 | he0_5
  · -- `e₀ = 2`: `e₁ ≤ 3 ⇒ Nielsen(14)`; `4 ≤ e₁ ⇒` exact dual `(7, 38, 29)` at `N = 96`!
    by_cases he1_le3 : P.m.factorization q₁ ≤ 3
    · have hn14 := niel_bound_omega_three_lcdc hodd hperf P hα1 hq₀_m hp_dvd h10 h03 hpf (E := 6) (by omega)
      exact lt_of_lt_of_le hn14 (le_trans (le_max_right _ _) (Nat.le_succ _))
    · have h1 := abc_sigma_prime_pow_rad_lcdc K hABC 96 (by decide) q₁ (P.m.factorization q₁) (q₀ * q₃)
        hq₁_p (by omega) (Nat.mul_pos hq₀_p.pos hq₃_p.pos) hdiv_q1
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at h1
      have h1' : (q₁ : ℝ) ^ 670 < K (1 / 96) ^ 96 * ((q₀ : ℝ) * (q₃ : ℝ)) ^ 97 := by
        have h670 : 670 ≤ (2 * P.m.factorization q₁ - 1) * 96 - 2 := by omega
        calc (q₁ : ℝ) ^ 670 ≤ (q₁ : ℝ) ^ ((2 * P.m.factorization q₁ - 1) * 96 - 2) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) h670
          _ < K (1 / 96) ^ 96 * ((q₀ * q₃ : ℕ) : ℝ) ^ 97 := h1
          _ = K (1 / 96) ^ 96 * ((q₀ : ℝ) * (q₃ : ℝ)) ^ 97 := by push_cast; ring
      have h2 := hG2 n q₀ hodd hperf P hα1 hq₀_m he0_2 (he0_2 ▸ hp_dvd) hg_le
      rw [show (2 * 2 - 2) * 48 - 1 = 95 by decide] at h2
      have h2' : (q₀ : ℝ) ^ 95 < (C₂ * (G₀ : ℝ) ^ 48) * ((q₁ : ℝ) * (q₃ : ℝ)) ^ 48 := by
        calc (q₀ : ℝ) ^ 95 < C₂ * (P.s : ℝ) ^ 48 := h2
          _ ≤ C₂ * ((G₀ : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 48 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rle 48) hC2_pos.le
          _ = (C₂ * (G₀ : ℝ) ^ 48) * ((q₁ : ℝ) * (q₃ : ℝ)) ^ 48 := by ring
      have h3 := abc_sigma_prime_pow_rad_lcdc K hABC 96 (by decide) q₃ (P.m.factorization q₃) (q₁ * q₀)
        hq₃_p (by omega) (Nat.mul_pos hq₁_p.pos hq₀_p.pos) hdiv_q3
      rw [he3_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num] at h3
      have h3' : (q₃ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₀ : ℝ)) ^ 97 := by
        simpa only [Nat.cast_mul] using h3
      -- Dual `(7, 38, 29)`: `q₁^53 * q₀^118 * q₃^223 < M_2`.
      have hprod : (q₁ : ℝ) ^ 53 * (q₀ : ℝ) ^ 118 * (q₃ : ℝ) ^ 223 < M_2 := by
        have hcomb : ((q₁ : ℝ) ^ 53 * (q₀ : ℝ) ^ 118 * (q₃ : ℝ) ^ 223) *
              ((q₁ : ℝ) ^ 4637 * (q₀ : ℝ) ^ 3492 * (q₃ : ℝ) ^ 2503) <
            M_2 * ((q₁ : ℝ) ^ 4637 * (q₀ : ℝ) ^ 3492 * (q₃ : ℝ) ^ 2503) := by
          have hp1 := pow_lt_pow_left₀ h1' (by positivity) (by decide : 7 ≠ 0)
          have hp2 := pow_lt_pow_left₀ h2' (by positivity) (by decide : 38 ≠ 0)
          have hp3 := pow_lt_pow_left₀ h3' (by positivity) (by decide : 29 ≠ 0)
          calc ((q₁ : ℝ) ^ 53 * (q₀ : ℝ) ^ 118 * (q₃ : ℝ) ^ 223) *
                ((q₁ : ℝ) ^ 4637 * (q₀ : ℝ) ^ 3492 * (q₃ : ℝ) ^ 2503)
              = ((q₁ : ℝ) ^ 670) ^ 7 * ((q₀ : ℝ) ^ 95) ^ 38 * ((q₃ : ℝ) ^ 94) ^ 29 := by ring
            _ < (K (1 / 96) ^ 96 * ((q₀ : ℝ) * (q₃ : ℝ)) ^ 97) ^ 7 *
                ((C₂ * (G₀ : ℝ) ^ 48) * ((q₁ : ℝ) * (q₃ : ℝ)) ^ 48) ^ 38 *
                (K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₀ : ℝ)) ^ 97) ^ 29 :=
                mul_lt_mul'' (mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)) hp3
                  (by positivity) (by positivity)
            _ = M_2 * ((q₁ : ℝ) ^ 4637 * (q₀ : ℝ) ^ 3492 * (q₃ : ℝ) ^ 2503) := by
                dsimp only [M_2]; ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq3_le : (q₃ : ℝ) ≤ (q₁ : ℝ) ^ 53 * (q₀ : ℝ) ^ 118 * (q₃ : ℝ) ^ 223 := by
        have h1 : (1 : ℝ) ≤ (q₁ : ℝ) ^ 53 := one_le_pow₀ (Nat.one_le_cast.mpr hq₁_p.one_le)
        have h2 : (1 : ℝ) ≤ (q₀ : ℝ) ^ 118 := one_le_pow₀ (Nat.one_le_cast.mpr hq₀_p.one_le)
        have h3 : (q₃ : ℝ) ≤ (q₃ : ℝ) ^ 223 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₃_p.one_le) (by decide)
        calc (q₃ : ℝ) = 1 * 1 * (q₃ : ℝ) := by ring
          _ ≤ (q₁ : ℝ) ^ 53 * (q₀ : ℝ) ^ 118 * (q₃ : ℝ) ^ 223 := by gcongr
      exact hclose_q3 (lt_of_le_of_lt hq3_le (lt_of_lt_of_le (by linarith)
        (le_trans (le_max_right _ _) (le_max_left _ _))))
  · -- `e₀ = 3`: `e₁ = 1 ⇒ Nielsen(14)`; `2 ≤ e₁ ⇒` exact dual `(11, 18, 23)` at `N = 96`!
    by_cases he1_le1 : P.m.factorization q₁ ≤ 1
    · have hn14 := niel_bound_omega_three_lcdc hodd hperf P hα1 hq₀_m hp_dvd h10 h03 hpf (E := 6) (by omega)
      exact lt_of_lt_of_le hn14 (le_trans (le_max_right _ _) (Nat.le_succ _))
    · have h1 := abc_sigma_prime_pow_rad_lcdc K hABC 96 (by decide) q₁ (P.m.factorization q₁) (q₀ * q₃)
        hq₁_p (by omega) (Nat.mul_pos hq₀_p.pos hq₃_p.pos) hdiv_q1
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at h1
      have h1' : (q₁ : ℝ) ^ 286 < K (1 / 96) ^ 96 * ((q₀ : ℝ) * (q₃ : ℝ)) ^ 97 := by
        have h286 : 286 ≤ (2 * P.m.factorization q₁ - 1) * 96 - 2 := by omega
        calc (q₁ : ℝ) ^ 286 ≤ (q₁ : ℝ) ^ ((2 * P.m.factorization q₁ - 1) * 96 - 2) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) h286
          _ < K (1 / 96) ^ 96 * ((q₀ * q₃ : ℕ) : ℝ) ^ 97 := h1
          _ = K (1 / 96) ^ 96 * ((q₀ : ℝ) * (q₃ : ℝ)) ^ 97 := by push_cast; ring
      have h2 := hG3 n q₀ hodd hperf P hα1 hq₀_m he0_3 (he0_3 ▸ hp_dvd) hg_le
      rw [show (2 * 3 - 2) * 48 - 1 = 191 by decide] at h2
      have h2' : (q₀ : ℝ) ^ 191 < (C₃ * (G₀ : ℝ) ^ 48) * ((q₁ : ℝ) * (q₃ : ℝ)) ^ 48 := by
        calc (q₀ : ℝ) ^ 191 < C₃ * (P.s : ℝ) ^ 48 := h2
          _ ≤ C₃ * ((G₀ : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 48 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rle 48) hC3_pos.le
          _ = (C₃ * (G₀ : ℝ) ^ 48) * ((q₁ : ℝ) * (q₃ : ℝ)) ^ 48 := by ring
      have h3 := abc_sigma_prime_pow_rad_lcdc K hABC 96 (by decide) q₃ (P.m.factorization q₃) (q₁ * q₀)
        hq₃_p (by omega) (Nat.mul_pos hq₁_p.pos hq₀_p.pos) hdiv_q3
      rw [he3_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num] at h3
      have h3' : (q₃ : ℝ) ^ 94 < K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₀ : ℝ)) ^ 97 := by
        simpa only [Nat.cast_mul] using h3
      -- Dual `(11, 18, 23)`: `q₁^51 * q₀^140 * q₃^231 < M_3`.
      have hprod : (q₁ : ℝ) ^ 51 * (q₀ : ℝ) ^ 140 * (q₃ : ℝ) ^ 231 < M_3 := by
        have hcomb : ((q₁ : ℝ) ^ 51 * (q₀ : ℝ) ^ 140 * (q₃ : ℝ) ^ 231) *
              ((q₁ : ℝ) ^ 3095 * (q₀ : ℝ) ^ 3298 * (q₃ : ℝ) ^ 1931) <
            M_3 * ((q₁ : ℝ) ^ 3095 * (q₀ : ℝ) ^ 3298 * (q₃ : ℝ) ^ 1931) := by
          have hp1 := pow_lt_pow_left₀ h1' (by positivity) (by decide : 11 ≠ 0)
          have hp2 := pow_lt_pow_left₀ h2' (by positivity) (by decide : 18 ≠ 0)
          have hp3 := pow_lt_pow_left₀ h3' (by positivity) (by decide : 23 ≠ 0)
          calc ((q₁ : ℝ) ^ 51 * (q₀ : ℝ) ^ 140 * (q₃ : ℝ) ^ 231) *
                ((q₁ : ℝ) ^ 3095 * (q₀ : ℝ) ^ 3298 * (q₃ : ℝ) ^ 1931)
              = ((q₁ : ℝ) ^ 286) ^ 11 * ((q₀ : ℝ) ^ 191) ^ 18 * ((q₃ : ℝ) ^ 94) ^ 23 := by ring
            _ < (K (1 / 96) ^ 96 * ((q₀ : ℝ) * (q₃ : ℝ)) ^ 97) ^ 11 *
                ((C₃ * (G₀ : ℝ) ^ 48) * ((q₁ : ℝ) * (q₃ : ℝ)) ^ 48) ^ 18 *
                (K (1 / 96) ^ 96 * ((q₁ : ℝ) * (q₀ : ℝ)) ^ 97) ^ 23 :=
                mul_lt_mul'' (mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)) hp3
                  (by positivity) (by positivity)
            _ = M_3 * ((q₁ : ℝ) ^ 3095 * (q₀ : ℝ) ^ 3298 * (q₃ : ℝ) ^ 1931) := by
                dsimp only [M_3]; ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq3_le : (q₃ : ℝ) ≤ (q₁ : ℝ) ^ 51 * (q₀ : ℝ) ^ 140 * (q₃ : ℝ) ^ 231 := by
        have h1 : (1 : ℝ) ≤ (q₁ : ℝ) ^ 51 := one_le_pow₀ (Nat.one_le_cast.mpr hq₁_p.one_le)
        have h2 : (1 : ℝ) ≤ (q₀ : ℝ) ^ 140 := one_le_pow₀ (Nat.one_le_cast.mpr hq₀_p.one_le)
        have h3 : (q₃ : ℝ) ≤ (q₃ : ℝ) ^ 231 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₃_p.one_le) (by decide)
        calc (q₃ : ℝ) = 1 * 1 * (q₃ : ℝ) := by ring
          _ ≤ (q₁ : ℝ) ^ 51 * (q₀ : ℝ) ^ 140 * (q₃ : ℝ) ^ 231 := by gcongr
      exact hclose_q3 (lt_of_le_of_lt hq3_le (lt_of_lt_of_le (by linarith)
        (le_trans (le_max_left _ _) (le_max_right _ _))))
  · -- `5 ≤ e₀`: uniform `Eq2(1/48)` (`q₀^223 < C_eq2 * q₃^49`) + `q₃` (`q₃^46 < K^48 * q₀^98`) ⇒ `q₃^5456 < M_5`!
    have heq2 := eq2_s_lower_bound_48_lcdc K hABC G₀ hG₀ hodd hperf P hα1 hq₀_m hp_dvd (by omega) hg_le
    have hq0_223 : (q₀ : ℝ) ^ 223 < C_eq2 * (q₃ : ℝ) ^ 49 := by
      have h272 : 272 ≤ 94 * P.m.factorization q₀ - 198 := by omega
      have hq1_lt : (q₁ : ℝ) < (q₀ : ℝ) := by exact_mod_cast h10
      have hcomb : (q₀ : ℝ) ^ 223 * (q₀ : ℝ) ^ 49 < (C_eq2 * (q₃ : ℝ) ^ 49) * (q₀ : ℝ) ^ 49 := by
        calc (q₀ : ℝ) ^ 223 * (q₀ : ℝ) ^ 49 = (q₀ : ℝ) ^ 272 := by ring
          _ ≤ (q₀ : ℝ) ^ (94 * P.m.factorization q₀ - 198) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) h272
          _ < (K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * (P.s : ℝ) ^ 49 := heq2
          _ ≤ (K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * ((G₀ : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 49 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rle 49)
                (mul_nonneg (pow_nonneg hK48_pos.le 96) (pow_nonneg (by positivity) 49))
          _ < (K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * ((G₀ : ℝ) * (q₀ : ℝ) * (q₃ : ℝ)) ^ 49 := by
              refine mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ?_ (by positivity) (by decide))
                (mul_pos (pow_pos hK48_pos 96) (pow_pos (mul_pos (by norm_num) (pow_pos hG0_rpos 4)) 49))
              exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq1_lt hG0_rpos)
                (Nat.cast_pos.mpr hq₃_p.pos)
          _ = (C_eq2 * (q₃ : ℝ) ^ 49) * (q₀ : ℝ) ^ 49 := by dsimp only [C_eq2]; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq3_46 : (q₃ : ℝ) ^ 46 < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 98 := by
      have h3 := abc_sigma_prime_pow_rad_lcdc K hABC 48 (by decide) q₃ (P.m.factorization q₃) (q₁ * q₀)
        hq₃_p (by omega) (Nat.mul_pos hq₁_p.pos hq₀_p.pos) hdiv_q3
      rw [he3_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at h3
      have h10_sq : ((q₁ * q₀ : ℕ) : ℝ) < (q₀ : ℝ) ^ 2 := by
        have : q₁ * q₀ < q₀ * q₀ := Nat.mul_lt_mul_of_pos_right h10 hq₀_p.pos
        simpa only [sq, Nat.cast_mul] using (Nat.cast_lt (α := ℝ)).mpr this
      calc (q₃ : ℝ) ^ 46 < K (1 / 48) ^ 48 * ((q₁ * q₀ : ℕ) : ℝ) ^ 49 := h3
        _ < K (1 / 48) ^ 48 * ((q₀ : ℝ) ^ 2) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h10_sq (by positivity) (by decide)) (pow_pos hK48_pos 48)
        _ = K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 98 := by rw [← pow_mul]
    have hq3_5456 : (q₃ : ℝ) ^ 5456 < M_5 := by
      have h223 := pow_lt_pow_left₀ hq3_46 (by positivity) (by decide : 223 ≠ 0)
      have h98 := pow_lt_pow_left₀ hq0_223 (by positivity) (by decide : 98 ≠ 0)
      have hcomb : (q₃ : ℝ) ^ 5456 * (q₃ : ℝ) ^ 4802 < M_5 * (q₃ : ℝ) ^ 4802 := by
        calc (q₃ : ℝ) ^ 5456 * (q₃ : ℝ) ^ 4802 = ((q₃ : ℝ) ^ 46) ^ 223 := by ring
          _ < (K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 98) ^ 223 := h223
          _ = K (1 / 48) ^ (48 * 223) * ((q₀ : ℝ) ^ 223) ^ 98 := by ring
          _ < K (1 / 48) ^ (48 * 223) * (C_eq2 * (q₃ : ℝ) ^ 49) ^ 98 :=
              mul_lt_mul_of_pos_left h98 (pow_pos hK48_pos _)
          _ = M_5 * (q₃ : ℝ) ^ 4802 := by dsimp only [M_5]; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hle : (q₃ : ℝ) ≤ (q₃ : ℝ) ^ 5456 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₃_p.one_le) (by decide)
    exact hclose_q3 (lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

private theorem lock_c_omega3_ordB_bounded_g_lcdc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (G₀ : ℕ) (hG₀ : 1 ≤ G₀) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ q₂ q₃ : ℕ),
      P.α = 1 → q₀ < q₂ → q₂ < q₃ →
      P.index.primeFactors = {q₀, q₂, q₃} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      2 ≤ P.m.factorization q₀ → P.m.factorization q₀ ≠ 4 →
      eulerGeneratorCofactor P q₀ ≤ G₀ → n < B := by
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hG0_rpos : (0 : ℝ) < (G₀ : ℝ) := Nat.cast_pos.mpr hG₀
  set C_eq2 : ℝ := K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49 * (G₀ : ℝ) ^ 49
  set M_e2_ge3 : ℝ := K (1 / 24) ^ 3432
  set M_e2_2 : ℝ := C_eq2 ^ 3 * K (1 / 48) ^ (48 * 14)
  set M_a3_1 : ℝ := K (1 / 48) ^ 48 * (C_eq2 ^ 23 * K (1 / 48) ^ (48 * 49) + 1) ^ 49
  set M_a3_0 : ℝ := C_eq2 ^ 2 * K (1 / 48) ^ (48 * 9)
  set M_q3 : ℝ := max (max (K (1 / 8) ^ 8 + 1) (M_e2_ge3 + 1))
    (max (M_e2_2 + 1) (max (M_a3_1 + 1) (M_a3_0 + 1)))
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M_q3
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 3)
  refine ⟨max B_rad (nielBound_lcdc 14) + 1,
    fun n hodd hperf P q₀ q₂ q₃ hα1 h02 h23 hpf hq₀_m hp_dvd he0_ge2 he0_ne4 hg_le ↦ ?_⟩
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lcdc (index_odd_lcdc hodd P) (by
    have hmem : q₀ ∈ P.index.primeFactors := by rw [hpf]; simp
    exact Nat.dvd_of_mem_primeFactors hmem)
  have hclose_q3 : (q₃ : ℝ) < M_q3 → n < max B_rad (nielBound_lcdc 14) + 1 := fun hlt ↦ by
    have hq3_lt : q₃ < Q_bd := Nat.cast_lt.mp (lt_trans hlt hQ_bd)
    have hrad : radical P.index ≤ Q_bd ^ 3 :=
      le_trans (rad_index_lt_cube_lcdc P h02 h23 hpf hq₃_p.pos).le (Nat.pow_le_pow_left hq3_lt.le 3)
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad) (le_trans (le_max_left _ _) (Nat.le_succ _))
  by_cases he3_ge2 : 2 ≤ P.m.factorization q₃
  · have hq3 := lock_c_omega3_emax_ge2_bound_lcdc K hABC hodd hperf P hα1 h02 h23 hpf hq₀_m hp_dvd
      (lt_trans h02 h23) he3_ge2
    exact hclose_q3 (lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have he3_1 : P.m.factorization q₃ = 1 := by
    have := (prime_mem_m_of_mem_index_lcdc P hq₃_d).2; omega
  have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_lcdc hodd hperf P hα1 hq₀_m hp_dvd hq₂_d h02.ne'
  have hσ3_dvd := sigma_prime_pow_dvd_index_of_ne_lcdc hodd hperf P hα1 hq₀_m hp_dvd hq₃_d (lt_trans h02 h23).ne'
  have hdiv_q2 : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) → r ∣ q₀ * q₃ := fun r hr hrσ ↦ by
    have hcop := coprime_prime_sigma_one_prime_pow hq₂_p (2 * P.m.factorization q₂)
    have hr_ne : r ≠ q₂ := fun h ↦ by
      subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
    have hrd : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ2_dvd, (index_pos_lcdc P).ne'⟩
    rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
    rcases hrd with rfl | rfl | rfl
    · exact dvd_mul_right r q₃
    · exact absurd rfl hr_ne
    · exact dvd_mul_left r q₀
  have hdiv_q3 : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) → r ∣ q₀ * q₂ := fun r hr hrσ ↦ by
    have hcop := coprime_prime_sigma_one_prime_pow hq₃_p (2 * P.m.factorization q₃)
    have hr_ne : r ≠ q₃ := fun h ↦ by
      subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
    have hrd : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ3_dvd, (index_pos_lcdc P).ne'⟩
    rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
    rcases hrd with rfl | rfl | rfl
    · exact dvd_mul_right r q₂
    · exact dvd_mul_left r q₀
    · exact absurd rfl hr_ne
  -- Uniform `e₂ ≤ 2` via `EffectiveABC(1/24)`!
  by_cases he2_ge3 : 3 ≤ P.m.factorization q₂
  · have h1 := abc_sigma_prime_pow_rad_lcdc K hABC 24 (by decide) q₂ (P.m.factorization q₂) (q₀ * q₃)
      hq₂_p (by omega) (Nat.mul_pos hq₀_p.pos hq₃_p.pos) hdiv_q2
    rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at h1
    have hq2_93 : (q₂ : ℝ) ^ 93 < K (1 / 24) ^ 24 * (q₃ : ℝ) ^ 25 := by
      have h118 : 118 ≤ (2 * P.m.factorization q₂ - 1) * 24 - 2 := by omega
      have hq0_lt : (q₀ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h02
      have hcomb : (q₂ : ℝ) ^ 93 * (q₂ : ℝ) ^ 25 < (K (1 / 24) ^ 24 * (q₃ : ℝ) ^ 25) * (q₂ : ℝ) ^ 25 := by
        calc (q₂ : ℝ) ^ 93 * (q₂ : ℝ) ^ 25 = (q₂ : ℝ) ^ 118 := by ring
          _ ≤ (q₂ : ℝ) ^ ((2 * P.m.factorization q₂ - 1) * 24 - 2) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) h118
          _ < K (1 / 24) ^ 24 * ((q₀ * q₃ : ℕ) : ℝ) ^ 25 := h1
          _ < K (1 / 24) ^ 24 * ((q₂ : ℝ) * (q₃ : ℝ)) ^ 25 := by
              rw [Nat.cast_mul]
              exact mul_lt_mul_of_pos_left
                (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hq0_lt (Nat.cast_pos.mpr hq₃_p.pos))
                  (by positivity) (by decide)) (pow_pos hK24_pos 24)
          _ = (K (1 / 24) ^ 24 * (q₃ : ℝ) ^ 25) * (q₂ : ℝ) ^ 25 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have h2 := abc_sigma_prime_pow_rad_lcdc K hABC 24 (by decide) q₃ (P.m.factorization q₃) (q₀ * q₂)
      hq₃_p (by omega) (Nat.mul_pos hq₀_p.pos hq₂_p.pos) hdiv_q3
    rw [he3_1, show (2 * 1 - 1) * 24 - 2 = 22 by decide, show ((24 : ℕ) : ℝ) = 24 by norm_num] at h2
    have hq3_22 : (q₃ : ℝ) ^ 22 < K (1 / 24) ^ 24 * (q₂ : ℝ) ^ 50 := by
      have h02_sq : ((q₀ * q₂ : ℕ) : ℝ) < (q₂ : ℝ) ^ 2 := by
        have : q₀ * q₂ < q₂ * q₂ := Nat.mul_lt_mul_of_pos_right h02 hq₂_p.pos
        simpa only [sq, Nat.cast_mul] using (Nat.cast_lt (α := ℝ)).mpr this
      calc (q₃ : ℝ) ^ 22 < K (1 / 24) ^ 24 * ((q₀ * q₂ : ℕ) : ℝ) ^ 25 := h2
        _ < K (1 / 24) ^ 24 * ((q₂ : ℝ) ^ 2) ^ 25 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h02_sq (by positivity) (by decide)) (pow_pos hK24_pos 24)
        _ = K (1 / 24) ^ 24 * (q₂ : ℝ) ^ 50 := by rw [← pow_mul]
    have hq3_796 : (q₃ : ℝ) ^ 796 < M_e2_ge3 := by
      have h93 := pow_lt_pow_left₀ hq3_22 (by positivity) (by decide : 93 ≠ 0)
      have h50 := pow_lt_pow_left₀ hq2_93 (by positivity) (by decide : 50 ≠ 0)
      have hcomb : (q₃ : ℝ) ^ 796 * (q₃ : ℝ) ^ 1250 < M_e2_ge3 * (q₃ : ℝ) ^ 1250 := by
        calc (q₃ : ℝ) ^ 796 * (q₃ : ℝ) ^ 1250 = ((q₃ : ℝ) ^ 22) ^ 93 := by ring
          _ < (K (1 / 24) ^ 24 * (q₂ : ℝ) ^ 50) ^ 93 := h93
          _ = K (1 / 24) ^ (24 * 93) * ((q₂ : ℝ) ^ 93) ^ 50 := by ring
          _ < K (1 / 24) ^ (24 * 93) * (K (1 / 24) ^ 24 * (q₃ : ℝ) ^ 25) ^ 50 :=
              mul_lt_mul_of_pos_left h50 (pow_pos hK24_pos _)
          _ = M_e2_ge3 * (q₃ : ℝ) ^ 1250 := by dsimp only [M_e2_ge3]; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hle : (q₃ : ℝ) ≤ (q₃ : ℝ) ^ 796 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₃_p.one_le) (by decide)
    exact hclose_q3 (lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith)
      (le_trans (le_max_right _ _) (le_max_left _ _))))
  have he2_12 : P.m.factorization q₂ = 1 ∨ P.m.factorization q₂ = 2 := by
    have := (prime_mem_m_of_mem_index_lcdc P hq₂_d).2; omega
  -- If `e₀ ∈ {2, 3}`: `e₀ + e₂ + e₃ ≤ 6 ⇒ Nielsen(14)`.
  by_cases he0_le3 : P.m.factorization q₀ ≤ 3
  · have hn14 := niel_bound_omega_three_lcdc hodd hperf P hα1 hq₀_m hp_dvd h02 h23 hpf (E := 6) (by omega)
    exact lt_of_lt_of_le hn14 (le_trans (le_max_right _ _) (Nat.le_succ _))
  -- Now `5 ≤ e₀`!
  have he0_5 : 5 ≤ P.m.factorization q₀ := by omega
  have hs_le : P.s ≤ G₀ * q₂ * q₃ :=
    s_le_G0_mul_other_lcdc hodd hperf P hα1 hq₀_m hp_dvd hG₀ hg_le hq₂_p.pos hq₃_p.pos h23.ne
      (by rw [hpf])
  have hs_rle : (P.s : ℝ) ≤ (G₀ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) := by exact_mod_cast hs_le
  have heq2_272 : (q₀ : ℝ) ^ 272 < C_eq2 * ((q₂ : ℝ) * (q₃ : ℝ)) ^ 49 := by
    have heq2 := eq2_s_lower_bound_48_lcdc K hABC G₀ hG₀ hodd hperf P hα1 hq₀_m hp_dvd (by omega) hg_le
    have h272 : 272 ≤ 94 * P.m.factorization q₀ - 198 := by omega
    calc (q₀ : ℝ) ^ 272 ≤ (q₀ : ℝ) ^ (94 * P.m.factorization q₀ - 198) :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) h272
      _ < (K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * (P.s : ℝ) ^ 49 := heq2
      _ ≤ (K (1 / 48) ^ 96 * (12 * (G₀ : ℝ) ^ 4) ^ 49) * ((G₀ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 49 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rle 49)
            (mul_nonneg (pow_nonneg hK48_pos.le 96) (pow_nonneg (by positivity) 49))
      _ = C_eq2 * ((q₂ : ℝ) * (q₃ : ℝ)) ^ 49 := by dsimp only [C_eq2]; ring
  rcases he2_12 with he2_1 | he2_2
  · -- Subcase `e₂ = 1, e₃ = 1, 5 ≤ e₀`: exact `Φ₃` factorizations + Block 2 pure-`ℕ` kill!
    have hσ2_eq_phi : σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₂ ^ 2 + q₂ + 1 := by
      rw [he2_1, show 2 * 1 = 2 by decide, sigma_one_prime_pow hq₂_p]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
    have hσ3_eq_phi : σ 1 (q₃ ^ (2 * P.m.factorization q₃)) = q₃ ^ 2 + q₃ + 1 := by
      rw [he3_1, show 2 * 1 = 2 by decide, sigma_one_prime_pow hq₃_p]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
    have hphi2_fac : q₂ ^ 2 + q₂ + 1 =
        q₀ ^ (q₂ ^ 2 + q₂ + 1).factorization q₀ * q₃ ^ (q₂ ^ 2 + q₂ + 1).factorization q₃ := by
      refine prime_pow_factorization_eq_lcdc (by positivity) hq₀_p hq₃_p (lt_trans h02 h23).ne fun r hr ↦ ?_
      exact hdiv_q2 r (Nat.prime_of_mem_primeFactors hr) (hσ2_eq_phi ▸ Nat.dvd_of_mem_primeFactors hr)
    have hphi3_fac : q₃ ^ 2 + q₃ + 1 =
        q₀ ^ (q₃ ^ 2 + q₃ + 1).factorization q₀ * q₂ ^ (q₃ ^ 2 + q₃ + 1).factorization q₂ := by
      refine prime_pow_factorization_eq_lcdc (by positivity) hq₀_p hq₂_p h02.ne fun r hr ↦ ?_
      exact hdiv_q3 r (Nat.prime_of_mem_primeFactors hr) (hσ3_eq_phi ▸ Nat.dvd_of_mem_primeFactors hr)
    set u := (q₂ ^ 2 + q₂ + 1).factorization q₀
    set a₃ := (q₂ ^ 2 + q₂ + 1).factorization q₃
    set a₀ := (q₃ ^ 2 + q₃ + 1).factorization q₀
    set b := (q₃ ^ 2 + q₃ + 1).factorization q₂
    have ha3_01 : a₃ = 0 ∨ a₃ = 1 := by
      by_contra h2
      have hge2 : 2 ≤ a₃ := by omega
      have h1 : q₃ ^ 2 ≤ q₃ ^ a₃ := Nat.pow_le_pow_right hq₃_p.pos hge2
      have h2' : q₃ ^ a₃ ≤ q₀ ^ u * q₃ ^ a₃ := Nat.le_mul_of_pos_left _ (pow_pos hq₀_p.pos u)
      have h3 : q₂ ^ 2 + q₂ + 1 < q₃ ^ 2 := by nlinarith
      omega
    have hb_le2 : b ≤ 2 := by
      have hd_m2 : P.index ∣ P.m ^ 2 :=
        ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
      have hdvd : q₃ ^ 2 + q₃ + 1 ∣ P.m ^ 2 := dvd_trans (hσ3_eq_phi ▸ hσ3_dvd) hd_m2
      have hle := (Nat.factorization_le_iff_dvd (by positivity) (pow_ne_zero 2 (m_pos_lcdc P).ne')).mpr hdvd q₂
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he2_1] at hle
      exact hle
    have ha0_pos : 1 ≤ a₀ := by
      by_contra h0
      have ha0 : a₀ = 0 := by omega
      rw [ha0, pow_zero, one_mul] at hphi3_fac
      have h1 : q₂ ^ b ≤ q₂ ^ 2 := Nat.pow_le_pow_right hq₂_p.pos hb_le2
      have h2 : q₂ ^ 2 < q₃ ^ 2 := Nat.pow_lt_pow_left h23 (by decide)
      omega
    rcases ha3_01 with ha3_0 | ha3_1
    · -- `a₃ = 0`: `q₂^2 + q₂ + 1 = q₀^u` ⇒ dual `(6, 3, 2)` at `N = 48` gives `q₀^103 * q₂^31 * q₃^40 < M_a3_0`!
      rw [ha3_0, pow_zero, mul_one] at hphi2_fac
      have hq2_46 : (q₂ : ℝ) ^ 46 < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 49 := by
        have h := abc_sigma_prime_pow_rad_lcdc K hABC 48 (by decide) q₂ (P.m.factorization q₂) q₀
          hq₂_p (by omega) hq₀_p.pos fun r hr hrσ ↦ by
            rw [hσ2_eq_phi, hphi2_fac] at hrσ
            exact hr.dvd_of_dvd_pow hrσ
        rw [he2_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at h
        exact h
      have hq3_46 : (q₃ : ℝ) ^ 46 < K (1 / 48) ^ 48 * ((q₀ : ℝ) * (q₂ : ℝ)) ^ 49 := by
        have h := abc_sigma_prime_pow_rad_lcdc K hABC 48 (by decide) q₃ (P.m.factorization q₃) (q₀ * q₂)
          hq₃_p (by omega) (Nat.mul_pos hq₀_p.pos hq₂_p.pos) hdiv_q3
        rw [he3_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at h
        simpa only [Nat.cast_mul] using h
      have hprod : (q₀ : ℝ) ^ 103 * (q₂ : ℝ) ^ 31 * (q₃ : ℝ) ^ 40 < M_a3_0 := by
        have hcomb : ((q₀ : ℝ) ^ 103 * (q₂ : ℝ) ^ 31 * (q₃ : ℝ) ^ 40) *
              ((q₀ : ℝ) ^ 441 * (q₂ : ℝ) ^ 245 * (q₃ : ℝ) ^ 98) <
            M_a3_0 * ((q₀ : ℝ) ^ 441 * (q₂ : ℝ) ^ 245 * (q₃ : ℝ) ^ 98) := by
          have hp1 := pow_lt_pow_left₀ hq2_46 (by positivity) (by decide : 6 ≠ 0)
          have hp2 := pow_lt_pow_left₀ hq3_46 (by positivity) (by decide : 3 ≠ 0)
          have hp3 := pow_lt_pow_left₀ heq2_272 (by positivity) (by decide : 2 ≠ 0)
          calc ((q₀ : ℝ) ^ 103 * (q₂ : ℝ) ^ 31 * (q₃ : ℝ) ^ 40) *
                ((q₀ : ℝ) ^ 441 * (q₂ : ℝ) ^ 245 * (q₃ : ℝ) ^ 98)
              = ((q₂ : ℝ) ^ 46) ^ 6 * ((q₃ : ℝ) ^ 46) ^ 3 * ((q₀ : ℝ) ^ 272) ^ 2 := by ring
            _ < (K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 49) ^ 6 *
                (K (1 / 48) ^ 48 * ((q₀ : ℝ) * (q₂ : ℝ)) ^ 49) ^ 3 *
                (C_eq2 * ((q₂ : ℝ) * (q₃ : ℝ)) ^ 49) ^ 2 :=
                mul_lt_mul'' (mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)) hp3
                  (by positivity) (by positivity)
            _ = M_a3_0 * ((q₀ : ℝ) ^ 441 * (q₂ : ℝ) ^ 245 * (q₃ : ℝ) ^ 98) := by
                dsimp only [M_a3_0]; ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq3_le : (q₃ : ℝ) ≤ (q₀ : ℝ) ^ 103 * (q₂ : ℝ) ^ 31 * (q₃ : ℝ) ^ 40 := by
        have h1 : (1 : ℝ) ≤ (q₀ : ℝ) ^ 103 := one_le_pow₀ (Nat.one_le_cast.mpr hq₀_p.one_le)
        have h2 : (1 : ℝ) ≤ (q₂ : ℝ) ^ 31 := one_le_pow₀ (Nat.one_le_cast.mpr hq₂_p.one_le)
        have h3 : (q₃ : ℝ) ≤ (q₃ : ℝ) ^ 40 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₃_p.one_le) (by decide)
        calc (q₃ : ℝ) = 1 * 1 * (q₃ : ℝ) := by ring
          _ ≤ (q₀ : ℝ) ^ 103 * (q₂ : ℝ) ^ 31 * (q₃ : ℝ) ^ 40 := by gcongr
      exact hclose_q3 (lt_of_le_of_lt hq3_le (lt_of_lt_of_le (by linarith)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    · -- `a₃ = 1`: `b ∈ {1, 2}` killed 100% pure-`ℕ` by Block 2; `b = 0` gives `q₃^46 < K^48 * q₀^49`!
      rw [ha3_1, pow_one] at hphi2_fac
      rcases (by omega : b = 0 ∨ (b = 1 ∨ b = 2)) with hb0 | hb12
      · rw [hb0, pow_zero, mul_one] at hphi3_fac
        have hq3_46 : (q₃ : ℝ) ^ 46 < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 49 := by
          have h := abc_sigma_prime_pow_rad_lcdc K hABC 48 (by decide) q₃ (P.m.factorization q₃) q₀
            hq₃_p (by omega) hq₀_p.pos fun r hr hrσ ↦ by
              rw [hσ3_eq_phi, hphi3_fac] at hrσ
              exact hr.dvd_of_dvd_pow hrσ
          rw [he3_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at h
          exact h
        have hq0_3855 : (q₀ : ℝ) ^ 3855 < C_eq2 ^ 23 * K (1 / 48) ^ (48 * 49) := by
          have hq2_lt : (q₂ : ℝ) < (q₃ : ℝ) := by exact_mod_cast h23
          have heq2' : (q₀ : ℝ) ^ 272 < C_eq2 * (q₃ : ℝ) ^ 98 := by
            calc (q₀ : ℝ) ^ 272 < C_eq2 * ((q₂ : ℝ) * (q₃ : ℝ)) ^ 49 := heq2_272
              _ < C_eq2 * ((q₃ : ℝ) * (q₃ : ℝ)) ^ 49 := by
                  refine mul_lt_mul_of_pos_left
                    (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hq2_lt (Nat.cast_pos.mpr hq₃_p.pos))
                      (by positivity) (by decide)) (by positivity)
              _ = C_eq2 * (q₃ : ℝ) ^ 98 := by ring
          have h23p := pow_lt_pow_left₀ heq2' (by positivity) (by decide : 23 ≠ 0)
          have h49p := pow_lt_pow_left₀ hq3_46 (by positivity) (by decide : 49 ≠ 0)
          have hcomb : (q₀ : ℝ) ^ 3855 * (q₀ : ℝ) ^ 2401 <
              (C_eq2 ^ 23 * K (1 / 48) ^ (48 * 49)) * (q₀ : ℝ) ^ 2401 := by
            calc (q₀ : ℝ) ^ 3855 * (q₀ : ℝ) ^ 2401 = ((q₀ : ℝ) ^ 272) ^ 23 := by ring
              _ < (C_eq2 * (q₃ : ℝ) ^ 98) ^ 23 := h23p
              _ = C_eq2 ^ 23 * ((q₃ : ℝ) ^ 46) ^ 49 := by ring
              _ < C_eq2 ^ 23 * (K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 49) ^ 49 :=
                  mul_lt_mul_of_pos_left h49p (by positivity)
              _ = (C_eq2 ^ 23 * K (1 / 48) ^ (48 * 49)) * (q₀ : ℝ) ^ 2401 := by ring
          exact lt_of_mul_lt_mul_right hcomb (by positivity)
        have hq0_lt : (q₀ : ℝ) < C_eq2 ^ 23 * K (1 / 48) ^ (48 * 49) + 1 := by
          have hle : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 3855 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
          linarith
        have hq3_lt : (q₃ : ℝ) < M_a3_1 := by
          have hle : (q₃ : ℝ) ≤ (q₃ : ℝ) ^ 46 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₃_p.one_le) (by decide)
          calc (q₃ : ℝ) ≤ (q₃ : ℝ) ^ 46 := hle
            _ < K (1 / 48) ^ 48 * (q₀ : ℝ) ^ 49 := hq3_46
            _ < K (1 / 48) ^ 48 * (C_eq2 ^ 23 * K (1 / 48) ^ (48 * 49) + 1) ^ 49 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq0_lt (Nat.cast_nonneg _) (by decide))
                  (pow_pos hK48_pos 48)
        exact hclose_q3 (lt_of_lt_of_le (by linarith)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      · exfalso
        exact lock_c_sector2_eb1_e31_mutual_phi3_impossible_pure_nat hq₀_p hq₂_p hq₃_p
          hq₀_odd h02 h23 ha0_pos hb12 hphi2_fac hphi3_fac
  · -- Subcase `e₂ = 2, e₃ = 1, 5 ≤ e₀`: exact dual `(3, 5, 9)` at `N = 48` gives `q₀^130 * q₂^122 * q₃^22 < M_e2_2`!
    have hq2_142 : (q₂ : ℝ) ^ 142 < K (1 / 48) ^ 48 * ((q₀ : ℝ) * (q₃ : ℝ)) ^ 49 := by
      have h := abc_sigma_prime_pow_rad_lcdc K hABC 48 (by decide) q₂ (P.m.factorization q₂) (q₀ * q₃)
        hq₂_p (by omega) (Nat.mul_pos hq₀_p.pos hq₃_p.pos) hdiv_q2
      rw [he2_2, show (2 * 2 - 1) * 48 - 2 = 142 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at h
      simpa only [Nat.cast_mul] using h
    have hq3_46 : (q₃ : ℝ) ^ 46 < K (1 / 48) ^ 48 * ((q₀ : ℝ) * (q₂ : ℝ)) ^ 49 := by
      have h := abc_sigma_prime_pow_rad_lcdc K hABC 48 (by decide) q₃ (P.m.factorization q₃) (q₀ * q₂)
        hq₃_p (by omega) (Nat.mul_pos hq₀_p.pos hq₂_p.pos) hdiv_q3
      rw [he3_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num] at h
      simpa only [Nat.cast_mul] using h
    have hprod : (q₀ : ℝ) ^ 130 * (q₂ : ℝ) ^ 122 * (q₃ : ℝ) ^ 22 < M_e2_2 := by
      have hcomb : ((q₀ : ℝ) ^ 130 * (q₂ : ℝ) ^ 122 * (q₃ : ℝ) ^ 22) *
            ((q₀ : ℝ) ^ 686 * (q₂ : ℝ) ^ 588 * (q₃ : ℝ) ^ 392) <
          M_e2_2 * ((q₀ : ℝ) ^ 686 * (q₂ : ℝ) ^ 588 * (q₃ : ℝ) ^ 392) := by
        have hp1 := pow_lt_pow_left₀ heq2_272 (by positivity) (by decide : 3 ≠ 0)
        have hp2 := pow_lt_pow_left₀ hq2_142 (by positivity) (by decide : 5 ≠ 0)
        have hp3 := pow_lt_pow_left₀ hq3_46 (by positivity) (by decide : 9 ≠ 0)
        calc ((q₀ : ℝ) ^ 130 * (q₂ : ℝ) ^ 122 * (q₃ : ℝ) ^ 22) *
              ((q₀ : ℝ) ^ 686 * (q₂ : ℝ) ^ 588 * (q₃ : ℝ) ^ 392)
            = ((q₀ : ℝ) ^ 272) ^ 3 * ((q₂ : ℝ) ^ 142) ^ 5 * ((q₃ : ℝ) ^ 46) ^ 9 := by ring
          _ < (C_eq2 * ((q₂ : ℝ) * (q₃ : ℝ)) ^ 49) ^ 3 *
              (K (1 / 48) ^ 48 * ((q₀ : ℝ) * (q₃ : ℝ)) ^ 49) ^ 5 *
              (K (1 / 48) ^ 48 * ((q₀ : ℝ) * (q₂ : ℝ)) ^ 49) ^ 9 :=
              mul_lt_mul'' (mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)) hp3
                (by positivity) (by positivity)
          _ = M_e2_2 * ((q₀ : ℝ) ^ 686 * (q₂ : ℝ) ^ 588 * (q₃ : ℝ) ^ 392) := by
              dsimp only [M_e2_2]; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq3_le : (q₃ : ℝ) ≤ (q₀ : ℝ) ^ 130 * (q₂ : ℝ) ^ 122 * (q₃ : ℝ) ^ 22 := by
      have h1 : (1 : ℝ) ≤ (q₀ : ℝ) ^ 130 := one_le_pow₀ (Nat.one_le_cast.mpr hq₀_p.one_le)
      have h2 : (1 : ℝ) ≤ (q₂ : ℝ) ^ 122 := one_le_pow₀ (Nat.one_le_cast.mpr hq₂_p.one_le)
      have h3 : (q₃ : ℝ) ≤ (q₃ : ℝ) ^ 22 := real_le_pow_lcdc (Nat.one_le_cast.mpr hq₃_p.one_le) (by decide)
      calc (q₃ : ℝ) = 1 * 1 * (q₃ : ℝ) := by ring
        _ ≤ (q₀ : ℝ) ^ 130 * (q₂ : ℝ) ^ 122 * (q₃ : ℝ) ^ 22 := by gcongr
    exact hclose_q3 (lt_of_le_of_lt hq3_le (lt_of_lt_of_le (by linarith)
      (le_trans (le_max_left _ _) (le_max_right _ _))))

private theorem lock_c_omega_three_bounded_g_core_lcdc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (G₀ : ℕ) (hG₀ : 1 ≤ G₀) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = 3 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      2 ≤ P.m.factorization q₀ → P.m.factorization q₀ ≠ 4 →
      eulerGeneratorCofactor P q₀ ≤ G₀ → n < B := by
  obtain ⟨B₁, hB₁⟩ := lock_c_omega3_qmax_bounded_g_lcdc K hABC G₀ hG₀
  obtain ⟨B₂, hB₂⟩ := lock_c_omega3_ordA_bounded_g_lcdc K hABC G₀ hG₀
  obtain ⟨B₃, hB₃⟩ := lock_c_omega3_ordB_bounded_g_lcdc K hABC G₀ hG₀
  refine ⟨max B₁ (max B₂ B₃), fun n hodd hperf P q₀ hα1 hω3 hq₀_m hp_dvd he2 hne4 hg_le ↦ ?_⟩
  obtain ⟨q₁, q₂, q₃, h12, h23, hpf⟩ := omega_three_sorted_primes_lcdc P hω3
  have hq0_d : q₀ ∈ P.index.primeFactors := by
    have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd, (index_pos_lcdc P).ne'⟩
  rw [hpf] at hq0_d
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq0_d
  rcases hq0_d with rfl | rfl | rfl
  · exact lt_of_lt_of_le (hB₃ n hodd hperf P q₀ q₂ q₃ hα1 h12 h23 hpf hq₀_m hp_dvd he2 hne4 hg_le)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact lt_of_lt_of_le (hB₂ n hodd hperf P q₁ q₀ q₃ hα1 h12 h23 hpf hq₀_m hp_dvd he2 hne4 hg_le)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact lt_of_lt_of_le (hB₁ n hodd hperf P q₁ q₂ q₀ hα1 h12 h23 hpf hq₀_m hp_dvd he2 hne4 hg_le)
      (le_max_left _ _)

/-- **Block 4 (`L8` — HEADLINE 0-`Poly` CLOSURE!)**:
TOTAL 0-`Poly` closure of ALL `ω(d) = 3` in `ResLockCOmegaGe3G1` (ALL `q₀`, ALL `e₀`):
forces `4 ≤ omega P.index` on ALL of `ResLockCOmegaGe3G1` under `EffectiveABC` alone! -/
theorem lock_c_omega_three_g1_total_zero_poly_closure
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R K_d M : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      ResLockCOmegaGe3G1 R K_d M n P q₀ →
      omega P.index = 3 → n < B := by
  obtain ⟨B, hB⟩ := lock_c_omega_three_bounded_g_core_lcdc K hABC 1 le_rfl
  refine ⟨B, fun n hodd hperf P q₀ hRes hω3 ↦ ?_⟩
  exact hB n hodd hperf P q₀ hRes.hα1 hω3 hRes.hq₀_m hRes.hp_dvd
    (hRes.hω3_ge2 hω3) (hRes.hω3_ne4 hω3) hRes.hg1.le

/-- **Block 4 (`L8` — Bounded-`g` 0-`Poly` Closure!)**:
TOTAL 0-`Poly` closure of ALL bounded `g ≤ G₀` on `ResLockCOmegaGe3GGt1 ∧ ω(d) = 3`
(eliminating `g = 5` and forcing `g → ∞` under `EffectiveABC` alone!). -/
theorem lock_c_omega_three_bounded_g_total_zero_poly_closure
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R K_d M G₀ : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      ResLockCOmegaGe3GGt1 R K_d M n P q₀ →
      omega P.index = 3 → eulerGeneratorCofactor P q₀ ≤ G₀ → n < B := by
  obtain ⟨B, hB⟩ := lock_c_omega_three_bounded_g_core_lcdc K hABC (max G₀ 1) (le_max_right _ _)
  refine ⟨B, fun n hodd hperf P q₀ hRes hω3 hg_le ↦ ?_⟩
  exact hB n hodd hperf P q₀ hRes.hα1 hω3 hRes.hq₀_m hRes.hp_dvd
    (hRes.hω3_ge2 hω3) (hRes.hω3_ne4 hω3) (le_trans hg_le (le_max_left _ _))

/-! ### Block 5 (`H1-UNIVERSAL-RADICAL-ATLAS`) — 0-`Poly` Universal `H1 (e₀ = e ≥ 2, g ≤ G₀)` Atlas -/

/-- **Block 5 (`H1-UNIVERSAL-RADICAL-ATLAS`)**:
New 0-`Poly` infinite `H1 (e₀ = e ≥ 2, g ≤ G₀)` radical & top-prime world-record atlas:
`rad(n) ≤ A * n ^ (2 * e / (4 * e - 1) + δ)` (`e = 3: 6/11`, `e = 5: 10/19`, `→ 1/2 + δ`)
and `P.p ≤ A * n ^ (e / (4 * e - 1) + δ)` (`2/7`, `3/11`, `5/19`, `→ 1/4 + δ`)! -/
theorem odd_perfect_h1_fixed_e_bounded_g_radical_and_top_prime_atlas_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (e G₀ : ℕ) (he : 2 ≤ e) (hG₀ : 1 ≤ G₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n), P.α = 1 →
      q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e →
      P.p ∣ σ 1 (q₀ ^ (2 * e)) →
      eulerGeneratorCofactor P q₀ ≤ G₀ →
      (radical n : ℝ) ≤ A * (n : ℝ) ^ ((2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ) ∧
      (P.p : ℝ) ≤ A * (n : ℝ) ^ ((e : ℝ) / (4 * (e : ℝ) - 1) + δ) := by
  set δ' : ℝ := min (δ / 4) (1 / 8)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by norm_num)
  have hδ'_le : δ' ≤ 1 / 8 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ / 4 := min_le_left _ _
  obtain ⟨C, hC_pos, hGran⟩ :=
    granville_rad_sigma_add_bounded_g_lcdc K hABC e G₀ (by omega) hG₀ δ' hδ'_pos
  set denom : ℝ := 8 * (e : ℝ) - 2 - 2 * δ'
  have he_r : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hdenom_ge13 : 13 ≤ denom := by dsimp only [denom]; linarith
  have hdenom_pos : 0 < denom := by linarith
  have hG0_rpos : (0 : ℝ) < (G₀ : ℝ) := Nat.cast_pos.mpr hG₀
  set K₀ : ℝ := 36 * (G₀ : ℝ) ^ 3 * C ^ 2
  have hK0_pos : 0 < K₀ := by positivity
  set A_rad : ℝ := (2 * K₀ ^ (2 / denom)) ^ (1 / 2 : ℝ)
  set A_p : ℝ := 2 * K₀ ^ ((2 * (e : ℝ)) / denom)
  set A_small : ℝ := max (2 * (G₀ : ℝ) ^ (2 * e)) (2 * (G₀ : ℝ))
  set A : ℝ := max (max A_rad A_p) A_small
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity : 0 < A_rad)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨A, hA_pos, fun n q₀ hodd hperf P hα1 hq₀_m he0 hp_dvd hg_le ↦ ?_⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_m_lcdc hodd P hq₀_m
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hperf.2
  have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he0]
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd'
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hg_pos : 1 ≤ g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e)) := by have h := hstruct.2.1; rwa [he0] at h
  have h3g_lt : 3 * g < q₀ ^ (2 * e) := by have h := hstruct.2.2.2.2.2.2.2.1; rwa [he0] at h
  have hp_lt_2q2e : P.p < 2 * q₀ ^ (2 * e) := by
    have h1 : P.p ≤ σ 1 (q₀ ^ (2 * e)) := by rw [← hpg]; exact Nat.le_mul_of_pos_right P.p hg_pos
    exact lt_of_le_of_lt h1 (sigma_lt_two_mul_pow_lcdc hq₀_p)
  -- Always: `(radical n)^2 < 2 * q₀^2 * n`.
  have hrad2_lt : (radical n : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := by
    have hq0_radm_dvd : q₀ ^ (e - 1) * radical P.m ∣ P.m := by
      unfold radical
      rw [← Finset.mul_prod_erase P.m.primeFactors (fun p ↦ p) hq₀_m]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (m_pos_lcdc P).ne']
      rw [Finsupp.prod, Nat.support_factorization,
        ← Finset.mul_prod_erase P.m.primeFactors (fun q ↦ q ^ P.m.factorization q) hq₀_m, ← mul_assoc]
      refine mul_dvd_mul ?_ (Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_)
      · rw [he0, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
      · have hne : P.m.factorization q ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact Finset.mem_of_mem_erase hq
        exact dvd_pow_self q hne
    have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hle_m : q₀ ^ (e - 1) * radical P.m ≤ P.m := Nat.le_of_dvd (m_pos_lcdc P) hq0_radm_dvd
    have hn_eq1 : n = P.p * P.m ^ 2 := by simpa only [hα1, pow_one] using P.hn_eq
    have hq_exp : q₀ ^ (2 * (e - 1)) * q₀ ^ 2 = q₀ ^ (2 * e) := by
      rw [← pow_add]; congr 1; omega
    have hnat : q₀ ^ (2 * (e - 1)) * (radical n) ^ 2 < q₀ ^ (2 * (e - 1)) * (2 * q₀ ^ 2 * n) := by
      calc q₀ ^ (2 * (e - 1)) * (radical n) ^ 2
          = P.p ^ 2 * (q₀ ^ (e - 1) * radical P.m) ^ 2 := by
            rw [hrad_n, mul_pow, mul_pow, ← pow_mul, mul_comm (e - 1) 2]; ring
        _ ≤ P.p ^ 2 * P.m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle_m 2)
        _ = P.p * (P.p * P.m ^ 2) := by ring
        _ = P.p * n := congrArg (P.p * ·) hn_eq1.symm
        _ < (2 * q₀ ^ (2 * e)) * n := Nat.mul_lt_mul_of_pos_right hp_lt_2q2e hperf.2
        _ = q₀ ^ (2 * (e - 1)) * (2 * q₀ ^ 2 * n) := by rw [← hq_exp]; ring
    exact_mod_cast Nat.lt_of_mul_lt_mul_left hnat
  -- Split on whether `q₀ ∣ P.s ∨ q₀ ∣ P.v` (forces `q₀ ≤ G₀`!) or `¬(q₀ ∣ P.s) ∧ ¬(q₀ ∣ P.v)`.
  by_cases hq0_sv : q₀ ∣ P.s ∨ q₀ ∣ P.v
  · have h2q0_dvd : 2 * q₀ ∣ g + 1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hq0_sv
    have hq0_le_G0 : q₀ ≤ G₀ := by
      have := Nat.le_of_dvd (by omega) h2q0_dvd; omega
    have hq0_rle : (q₀ : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hq0_le_G0
    constructor
    · have hrad_le_2G : (radical n : ℝ) ≤ 2 * (G₀ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : (radical n : ℝ) ^ 2 ≤ (2 * (G₀ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul hn_pos.le]
          have h12 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
          rw [h12, Real.rpow_one]
          calc (radical n : ℝ) ^ 2 ≤ 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := hrad2_lt.le
            _ ≤ 2 * (G₀ : ℝ) ^ 2 * (n : ℝ) := by gcongr
            _ ≤ 4 * (G₀ : ℝ) ^ 2 * (n : ℝ) := by nlinarith
            _ = (2 : ℝ) ^ 2 * (G₀ : ℝ) ^ 2 * (n : ℝ) := by ring
        nlinarith [sq_nonneg ((2 * (G₀ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) - (radical n : ℝ)),
          show (0 : ℝ) ≤ (radical n : ℝ) from Nat.cast_nonneg _,
          show (0 : ℝ) ≤ 2 * (G₀ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) by positivity]
      have hexp : (1 / 2 : ℝ) ≤ (2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ := by
        have h1 : (1 / 2 : ℝ) ≤ (2 * (e : ℝ)) / (4 * (e : ℝ) - 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith : (0 : ℝ) < 4 * (e : ℝ) - 1)]; linarith
        linarith
      calc (radical n : ℝ) ≤ 2 * (G₀ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := hrad_le_2G
        _ ≤ A * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity)
        _ ≤ A * (n : ℝ) ^ ((2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp) hA_pos.le
    · have hp_le_G : (P.p : ℝ) ≤ 2 * (G₀ : ℝ) ^ (2 * e) := by
        have h1 : (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * e) := by exact_mod_cast hp_lt_2q2e.le
        exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀_rpos.le hq0_rle _) (by norm_num))
      have hn_pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((e : ℝ) / (4 * (e : ℝ) - 1) + δ) := by
        conv_lhs => rw [← Real.rpow_zero (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
          have : (0 : ℝ) < (e : ℝ) / (4 * (e : ℝ) - 1) := div_pos (by linarith) (by linarith)
          linarith)
      calc (P.p : ℝ) ≤ 2 * (G₀ : ℝ) ^ (2 * e) := hp_le_G
        _ ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
        _ = A * 1 := (mul_one A).symm
        _ ≤ A * (n : ℝ) ^ ((e : ℝ) / (4 * (e : ℝ) - 1) + δ) :=
            mul_le_mul_of_nonneg_left hn_pow_ge1 hA_pos.le
  · push Not at hq0_sv
    -- `¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)` ⇒ `q₀^e ∣ P.u` and Granville–Belyi applies!
    have h2gsv2_eq : 2 * g * P.s * P.v ^ 2 = (∑ i ∈ Finset.range (2 * e + 1), q₀ ^ i) + g := by
      have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
        have h := P.hsigma_p
        rw [hα1, sigma_one_prime_pow P.hp_prime] at h
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, pow_one] at h
        linarith
      rw [← sigma_one_prime_pow hq₀_p, ← hpg]
      calc 2 * g * P.s * P.v ^ 2 = g * (2 * P.s * P.v ^ 2) := by ring
        _ = g * (P.p + 1) := by rw [hp1]
        _ = P.p * g + g := by ring
    have h2gsv2_lt : (2 * g * P.s * P.v ^ 2 : ℝ) < 3 * (q₀ : ℝ) ^ (2 * e) := by
      have hnat : 2 * g * P.s * P.v ^ 2 < 3 * q₀ ^ (2 * e) := by
        rw [h2gsv2_eq, ← sigma_one_prime_pow hq₀_p]
        have h1 := sigma_lt_two_mul_pow_lcdc (k := 2 * e) hq₀_p
        omega
      exact_mod_cast hnat
    have hrad_2gsv2 : radical (2 * g * P.s * P.v ^ 2) ≤ 2 * g * P.s * P.v := by
      refine radical_le_of_prime_dvd_lcdc
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hg_pos) P.hs_pos) P.hv_pos) fun r hr hpd ↦ ?_
      rcases hr.dvd_mul.mp hpd with h1 | hv2
      · exact dvd_mul_of_dvd_left h1 P.v
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
    have hv_lt : (P.v : ℝ) < 3 * C * (q₀ : ℝ) ^ (1 + δ') := by
      have hg_bd := (hGran g hg_pos hg_le q₀ hq₀_ge3).2
      rw [← h2gsv2_eq] at hg_bd
      have hrad_r : (radical (2 * g * P.s * P.v ^ 2) : ℝ) ≤ (2 * g * P.s * P.v : ℝ) := by
        exact_mod_cast hrad_2gsv2
      have hmul : (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') * (P.v : ℝ) < C * (3 * (q₀ : ℝ) ^ (2 * e)) := by
        calc (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') * (P.v : ℝ)
            < (C * (radical (2 * g * P.s * P.v ^ 2) : ℝ)) * (P.v : ℝ) :=
              mul_lt_mul_of_pos_right hg_bd (Nat.cast_pos.mpr P.hv_pos)
          _ ≤ C * (2 * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by simpa using hrad_r) hC_pos.le) (Nat.cast_nonneg _)
          _ = C * (2 * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2) := by ring
          _ < C * (3 * (q₀ : ℝ) ^ (2 * e)) := mul_lt_mul_of_pos_left h2gsv2_lt hC_pos
      have hq_split : (q₀ : ℝ) ^ (2 * e) =
          (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') * (q₀ : ℝ) ^ (1 + δ') := by
        rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e), ← Real.rpow_add hq₀_rpos]
        congr 1; push_cast; ring
      rw [hq_split] at hmul
      have hmul' : (P.v : ℝ) * (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') <
          (3 * C * (q₀ : ℝ) ^ (1 + δ')) * (q₀ : ℝ) ^ (2 * (e : ℝ) - 1 - δ') := by linarith
      exact lt_of_mul_lt_mul_right hmul' (by positivity)
    have hs_lb : (q₀ : ℝ) ^ (2 * (e : ℝ) - 2 - 2 * δ') < 18 * (G₀ : ℝ) * C ^ 2 * (P.s : ℝ) := by
      have hq2e_lt : (q₀ : ℝ) ^ (2 * e) < 2 * (G₀ : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2 := by
        have hnat : q₀ ^ (2 * e) < 2 * G₀ * P.s * P.v ^ 2 := by
          have h1 : q₀ ^ (2 * e) < 2 * g * P.s * P.v ^ 2 := by
            rw [h2gsv2_eq, ← sigma_one_prime_pow hq₀_p]
            have := pow_lt_sigma_lcdc hq₀_p (by omega : 1 ≤ 2 * e)
            omega
          have h2 : 2 * g * P.s * P.v ^ 2 ≤ 2 * G₀ * P.s * P.v ^ 2 := by gcongr
          omega
        exact_mod_cast hnat
      have hv2_lt : (P.v : ℝ) ^ 2 < 9 * C ^ 2 * (q₀ : ℝ) ^ (2 + 2 * δ') := by
        have h1 := pow_lt_pow_left₀ hv_lt (Nat.cast_nonneg P.v) (by decide : 2 ≠ 0)
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ (1 + δ')) 2,
          ← Real.rpow_mul hq₀_rpos.le] at h1
        have hexp : (1 + δ') * (2 : ℕ) = 2 + 2 * δ' := by push_cast; ring
        rw [hexp] at h1; linarith
      have hcomb : (q₀ : ℝ) ^ (2 * e) <
          (18 * (G₀ : ℝ) * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (2 + 2 * δ') := by
        calc (q₀ : ℝ) ^ (2 * e) < 2 * (G₀ : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2 := hq2e_lt
          _ < 2 * (G₀ : ℝ) * (P.s : ℝ) * (9 * C ^ 2 * (q₀ : ℝ) ^ (2 + 2 * δ')) :=
              mul_lt_mul_of_pos_left hv2_lt
                (mul_pos (mul_pos (by norm_num) hG0_rpos) (Nat.cast_pos.mpr P.hs_pos))
          _ = (18 * (G₀ : ℝ) * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (2 + 2 * δ') := by ring
      have hq_split : (q₀ : ℝ) ^ (2 * e) =
          (q₀ : ℝ) ^ (2 * (e : ℝ) - 2 - 2 * δ') * (q₀ : ℝ) ^ (2 + 2 * δ') := by
        rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e), ← Real.rpow_add hq₀_rpos]
        congr 1; push_cast; ring
      rw [hq_split] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    -- `q₀^e ∣ P.u` ⇒ `q₀^(6e) * P.s < 2 * G₀^2 * n` ⇒ `q₀^denom < K₀ * n`.
    have hu_fact : P.u.factorization q₀ = e := by
      have hvs0 : P.s.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq0_sv.1
      have hvv0 : P.v.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq0_sv.2
      have hvm : P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ = e := by
        have h := he0; dsimp only [OddPerfectParams.m] at h
        rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
          Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at h; exact h
      omega
    have hq0_2e_le_u2 : q₀ ^ (2 * e) ≤ P.u ^ 2 := by
      have h1 : q₀ ^ e ≤ P.u := Nat.le_of_dvd P.hu_pos
        ((hq₀_p.pow_dvd_iff_le_factorization P.hu_pos.ne').mpr (by omega))
      calc q₀ ^ (2 * e) = (q₀ ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ P.u ^ 2 := Nat.pow_le_pow_left h1 2
    have h2g2n_gt : q₀ ^ (6 * e) * P.s < 2 * G₀ ^ 2 * n := by
      have hn_eq2 : 2 * g ^ 2 * n = (P.p * g) * (P.s * P.u ^ 2) * (2 * g * P.s * P.v ^ 2) := by
        conv_lhs => rw [P.hn_eq, hα1, pow_one]
        ring
      have hpg_gt : q₀ ^ (2 * e) < P.p * g := by
        rw [hpg]; exact pow_lt_sigma_lcdc hq₀_p (by omega)
      have h2gsv2_gt : q₀ ^ (2 * e) < 2 * g * P.s * P.v ^ 2 := by
        rw [h2gsv2_eq, ← sigma_one_prime_pow hq₀_p]
        have := pow_lt_sigma_lcdc hq₀_p (by omega : 1 ≤ 2 * e); omega
      have hle_g2 : 2 * g ^ 2 * n ≤ 2 * G₀ ^ 2 * n := by gcongr
      have hlt_g2 : q₀ ^ (6 * e) * P.s < 2 * g ^ 2 * n := by
        rw [hn_eq2]
        calc q₀ ^ (6 * e) * P.s = q₀ ^ (2 * e) * (P.s * q₀ ^ (2 * e)) * q₀ ^ (2 * e) := by
              have : q₀ ^ (6 * e) = q₀ ^ (2 * e) * q₀ ^ (2 * e) * q₀ ^ (2 * e) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              rw [this]; ring
          _ ≤ q₀ ^ (2 * e) * (P.s * P.u ^ 2) * q₀ ^ (2 * e) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq0_2e_le_u2))
          _ < (P.p * g) * (P.s * P.u ^ 2) * (2 * g * P.s * P.v ^ 2) :=
              Nat.mul_lt_mul''
                (Nat.mul_lt_mul_of_pos_right hpg_gt (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)))
                h2gsv2_gt
      exact lt_of_lt_of_le hlt_g2 hle_g2
    have hq_denom_lt : (q₀ : ℝ) ^ denom < K₀ * (n : ℝ) := by
      have h2n_r : (q₀ : ℝ) ^ (6 * e) * (P.s : ℝ) < 2 * (G₀ : ℝ) ^ 2 * (n : ℝ) := by
        exact_mod_cast h2g2n_gt
      have hsplit : (q₀ : ℝ) ^ denom = (q₀ : ℝ) ^ (2 * (e : ℝ) - 2 - 2 * δ') * (q₀ : ℝ) ^ (6 * e) := by
        rw [← Real.rpow_natCast (q₀ : ℝ) (6 * e), ← Real.rpow_add hq₀_rpos]
        congr 1; dsimp only [denom]; push_cast; ring
      rw [hsplit]
      calc (q₀ : ℝ) ^ (2 * (e : ℝ) - 2 - 2 * δ') * (q₀ : ℝ) ^ (6 * e)
          < (18 * (G₀ : ℝ) * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (6 * e) :=
            mul_lt_mul_of_pos_right hs_lb (by positivity)
        _ = 18 * (G₀ : ℝ) * C ^ 2 * ((q₀ : ℝ) ^ (6 * e) * (P.s : ℝ)) := by ring
        _ < 18 * (G₀ : ℝ) * C ^ 2 * (2 * (G₀ : ℝ) ^ 2 * (n : ℝ)) :=
            mul_lt_mul_of_pos_left h2n_r (by positivity)
        _ = K₀ * (n : ℝ) := by dsimp only [K₀]; ring
    constructor
    · -- Radical bound: `(radical n : ℝ) ≤ A_rad * n ^ ((1 + 2 / denom) / 2) ≤ A * n ^ (2e/(4e-1) + δ)`.
      have hq0_sq_lt : (q₀ : ℝ) ^ 2 < K₀ ^ (2 / denom) * (n : ℝ) ^ (2 / denom) := by
        have h1 := Real.rpow_lt_rpow (by positivity) hq_denom_lt (by positivity : 0 < 2 / denom)
        rw [← Real.rpow_mul hq₀_rpos.le, mul_div_cancel₀ 2 hdenom_pos.ne',
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.mul_rpow hK0_pos.le hn_pos.le] at h1
        exact h1
      have hrad2_bd : (radical n : ℝ) ^ 2 < A_rad ^ 2 * (n : ℝ) ^ (1 + 2 / denom) := by
        have hA2 : A_rad ^ 2 = 2 * K₀ ^ (2 / denom) := by
          dsimp only [A_rad]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [hA2, Real.rpow_add hn_pos, Real.rpow_one]
        calc (radical n : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := hrad2_lt
          _ < 2 * (K₀ ^ (2 / denom) * (n : ℝ) ^ (2 / denom)) * (n : ℝ) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq0_sq_lt (by norm_num)) hn_pos
          _ = 2 * K₀ ^ (2 / denom) * ((n : ℝ) * (n : ℝ) ^ (2 / denom)) := by ring
      have hrad_step : (radical n : ℝ) ≤ A_rad * (n : ℝ) ^ ((1 + 2 / denom) / 2) := by
        have hsqrt := Real.rpow_le_rpow (by positivity) hrad2_bd.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (radical n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast A_rad 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul hn_pos.le] at hsqrt
        have h2half : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h2half, Real.rpow_one, Real.rpow_one, mul_one_div] at hsqrt
        exact hsqrt
      have hexp_le : (1 + 2 / denom) / 2 ≤ (2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ := by
        have h4e_pos : (0 : ℝ) < 4 * (e : ℝ) - 1 := by linarith
        have hdiff : (1 + 2 / denom) / 2 - (2 * (e : ℝ)) / (4 * (e : ℝ) - 1) =
            δ' / ((4 * (e : ℝ) - 1) * denom) := by
          apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h4e_pos.ne' hdenom_pos.ne') (by norm_num : (2 : ℝ) ≠ 0))
          have h1 : (1 + 2 / denom) / 2 * ((4 * (e : ℝ) - 1) * denom * 2) =
              (denom + 2) * (4 * (e : ℝ) - 1) := by
            have hden : (1 + 2 / denom) * denom = denom + 2 := by
              rw [add_mul, one_mul, div_mul_cancel₀ 2 hdenom_pos.ne']
            calc (1 + 2 / denom) / 2 * ((4 * (e : ℝ) - 1) * denom * 2)
                = ((1 + 2 / denom) * denom) * (4 * (e : ℝ) - 1) := by ring
              _ = (denom + 2) * (4 * (e : ℝ) - 1) := by rw [hden]
          have h2 : (2 * (e : ℝ)) / (4 * (e : ℝ) - 1) * ((4 * (e : ℝ) - 1) * denom * 2) =
              4 * (e : ℝ) * denom := by
            calc (2 * (e : ℝ)) / (4 * (e : ℝ) - 1) * ((4 * (e : ℝ) - 1) * denom * 2)
                = ((2 * (e : ℝ)) / (4 * (e : ℝ) - 1) * (4 * (e : ℝ) - 1)) * (2 * denom) := by ring
              _ = 2 * (e : ℝ) * (2 * denom) := by rw [div_mul_cancel₀ _ h4e_pos.ne']
              _ = 4 * (e : ℝ) * denom := by ring
          have h3 : δ' / ((4 * (e : ℝ) - 1) * denom) * ((4 * (e : ℝ) - 1) * denom * 2) = 2 * δ' := by
            calc δ' / ((4 * (e : ℝ) - 1) * denom) * ((4 * (e : ℝ) - 1) * denom * 2)
                = (δ' / ((4 * (e : ℝ) - 1) * denom) * ((4 * (e : ℝ) - 1) * denom)) * 2 := by ring
              _ = 2 * δ' := by rw [div_mul_cancel₀ _ (mul_ne_zero h4e_pos.ne' hdenom_pos.ne')]; ring
          rw [sub_mul, h1, h2, h3]
          dsimp only [denom]; ring
        have hsmall : δ' / ((4 * (e : ℝ) - 1) * denom) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (1 : ℝ) ≤ (4 * (e : ℝ) - 1) * denom := by
            calc (1 : ℝ) ≤ 7 * 13 := by norm_num
              _ ≤ (4 * (e : ℝ) - 1) * denom := mul_le_mul (by linarith) hdenom_ge13 (by norm_num) (by linarith)
          calc δ' ≤ δ := by linarith
            _ = δ * 1 := (mul_one δ).symm
            _ ≤ δ * ((4 * (e : ℝ) - 1) * denom) := mul_le_mul_of_nonneg_left h1 hδ.le
        linarith
      calc (radical n : ℝ) ≤ A_rad * (n : ℝ) ^ ((1 + 2 / denom) / 2) := hrad_step
        _ ≤ A * (n : ℝ) ^ ((1 + 2 / denom) / 2) :=
            mul_le_mul_of_nonneg_right
              (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)
        _ ≤ A * (n : ℝ) ^ ((2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) hA_pos.le
    · -- Top-prime bound: `(P.p : ℝ) < 2 * q₀^(2e) < A_p * n ^ (2e / denom) ≤ A * n ^ (e/(4e-1) + δ)`.
      have hq2e_lt : (q₀ : ℝ) ^ (2 * e) < K₀ ^ ((2 * (e : ℝ)) / denom) * (n : ℝ) ^ ((2 * (e : ℝ)) / denom) := by
        have h1 := Real.rpow_lt_rpow (by positivity) hq_denom_lt (by positivity : 0 < (2 * (e : ℝ)) / denom)
        have hexp_eq : denom * ((2 * (e : ℝ)) / denom) = ((2 * e : ℕ) : ℝ) := by
          field_simp [hdenom_pos.ne']; push_cast; ring
        rw [← Real.rpow_mul hq₀_rpos.le, hexp_eq, Real.rpow_natCast,
          Real.mul_rpow hK0_pos.le hn_pos.le] at h1
        exact h1
      have hp_step : (P.p : ℝ) < A_p * (n : ℝ) ^ ((2 * (e : ℝ)) / denom) := by
        have hp_r : (P.p : ℝ) < 2 * (q₀ : ℝ) ^ (2 * e) := by exact_mod_cast hp_lt_2q2e
        calc (P.p : ℝ) < 2 * (q₀ : ℝ) ^ (2 * e) := hp_r
          _ < 2 * (K₀ ^ ((2 * (e : ℝ)) / denom) * (n : ℝ) ^ ((2 * (e : ℝ)) / denom)) :=
              mul_lt_mul_of_pos_left hq2e_lt (by norm_num)
          _ = A_p * (n : ℝ) ^ ((2 * (e : ℝ)) / denom) := by dsimp only [A_p]; ring
      have hexp_le : (2 * (e : ℝ)) / denom ≤ (e : ℝ) / (4 * (e : ℝ) - 1) + δ := by
        have h4e_pos : (0 : ℝ) < 4 * (e : ℝ) - 1 := by linarith
        have hdiff : (2 * (e : ℝ)) / denom - (e : ℝ) / (4 * (e : ℝ) - 1) =
            2 * (e : ℝ) * δ' / ((4 * (e : ℝ) - 1) * denom) := by
          apply mul_right_cancel₀ (mul_ne_zero h4e_pos.ne' hdenom_pos.ne')
          have h1 : (2 * (e : ℝ)) / denom * ((4 * (e : ℝ) - 1) * denom) =
              2 * (e : ℝ) * (4 * (e : ℝ) - 1) := by
            calc (2 * (e : ℝ)) / denom * ((4 * (e : ℝ) - 1) * denom)
                = ((2 * (e : ℝ)) / denom * denom) * (4 * (e : ℝ) - 1) := by ring
              _ = 2 * (e : ℝ) * (4 * (e : ℝ) - 1) := by rw [div_mul_cancel₀ _ hdenom_pos.ne']
          have h2 : (e : ℝ) / (4 * (e : ℝ) - 1) * ((4 * (e : ℝ) - 1) * denom) = (e : ℝ) * denom := by
            calc (e : ℝ) / (4 * (e : ℝ) - 1) * ((4 * (e : ℝ) - 1) * denom)
                = ((e : ℝ) / (4 * (e : ℝ) - 1) * (4 * (e : ℝ) - 1)) * denom := by ring
              _ = (e : ℝ) * denom := by rw [div_mul_cancel₀ _ h4e_pos.ne']
          rw [sub_mul, h1, h2, div_mul_cancel₀ _ (mul_ne_zero h4e_pos.ne' hdenom_pos.ne')]
          dsimp only [denom]; ring
        have hsmall : 2 * (e : ℝ) * δ' / ((4 * (e : ℝ) - 1) * denom) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h2e_le : 2 * (e : ℝ) ≤ 4 * (e : ℝ) - 1 := by linarith
          calc 2 * (e : ℝ) * δ' ≤ (4 * (e : ℝ) - 1) * δ :=
                mul_le_mul h2e_le (by linarith) hδ'_pos.le h4e_pos.le
            _ = δ * (4 * (e : ℝ) - 1) * 1 := by ring
            _ ≤ δ * (4 * (e : ℝ) - 1) * denom :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = δ * ((4 * (e : ℝ) - 1) * denom) := by ring
        linarith
      calc (P.p : ℝ) ≤ A_p * (n : ℝ) ^ ((2 * (e : ℝ)) / denom) := hp_step.le
        _ ≤ A * (n : ℝ) ^ ((2 * (e : ℝ)) / denom) :=
            mul_le_mul_of_nonneg_right
              (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)
        _ ≤ A * (n : ℝ) ^ ((e : ℝ) / (4 * (e : ℝ) - 1) + δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) hA_pos.le

/-! ### Block 6 (`L9-LockCEo3Dim2Vojta`) — Dimension-2 `MinimalVojtaBelyiDim2Stmt` Closure of `e₀ = 3, q₀ = q_max` -/

/-- **Block 6 (`L9-LockCEo3Dim2Vojta`)**:
Dimension-2 `MinimalVojtaBelyiDim2Stmt` closure of ALL `ω(d) = 3, e₀ = 3, q₀ = q_max`
(`g > 1`, ALL `(C-IIa)` & `(C-IIb)` subcases, ZERO `Fin 3`, ZERO `Fin 4`!) off the fixed
finite dim-2 curve family `curves`. -/
theorem lock_c_omega_three_e0_three_qmax_dim2_vojta_closure
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hMV2 : MinimalVojtaBelyiDim2Stmt) (R K_d M : ℕ) :
    ∃ (B : ℕ) (curves : Finset (MvPolynomial (Fin 2) ℚ)),
      (∀ F ∈ curves, F ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        ResLockCOmegaGe3GGt1 R K_d M n P q₀ →
        omega P.index = 3 → P.m.factorization q₀ = 3 →
        (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
        B ≤ n →
        ∃ (a b c : Fin 2 → ℕ), ∃ F ∈ curves,
          (∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) ∧
          MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) F = 0 := by
  obtain ⟨C_v, M_v, curves, hCv_pos, hcurves_ne, hmv2⟩ := hMV2 (1 / 12 : ℝ) (by norm_num)
  obtain ⟨B_coll, hB_coll⟩ :=
    resLockC_gt1_omega_three_qmax_e0_three_collapse_of_effective_abc K hABC 40
  obtain ⟨B_mast, hB_mast⟩ := lock_c_omega_three_e0_three_qmax_master_reduction_abc K hABC
  set M_q0 : ℝ := max (64 * C_v ^ 12 + 1) ((M_v : ℝ) + 2)
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M_q0
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 3)
  set B_all : ℕ := max (max B_coll B_mast) B_rad + 1
  refine ⟨B_all, curves, hcurves_ne, fun n hodd hperf P q₀ hRes hω3 he0_3 hmax hBn ↦ ?_⟩
  have hn_ge_coll : B_coll ≤ n := by omega
  have hn_ge_mast : B_mast ≤ n := by omega
  have hn_ge_rad : B_rad ≤ n := by omega
  obtain ⟨q₁, q₂, h12, h20, hpf, hb1_40, he1_40, ha2_0, _, _, hcases⟩ :=
    hB_coll R K_d M n hodd hperf P q₀ hRes hω3 hmax he0_3 hn_ge_coll
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₀_d : q₀ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₂_ge3 : 3 ≤ q₂ := prime_ge3_of_mem_index_lcdc hodd P hq₂_d
  have hq₀_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_index_lcdc hodd P hq₀_d
  have hq₀m1_pos : 0 < q₀ - 1 := Nat.sub_pos_of_lt hq₀_p.one_lt
  have hq₂m1_pos : 0 < q₂ - 1 := Nat.sub_pos_of_lt hq₂_p.one_lt
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lcdc (index_odd_lcdc hodd P) (Nat.dvd_of_mem_primeFactors hq₀_d)
  have h2_dvd_q0m1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hmast_r : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 ∧
      (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀ = 1 := by
    rcases hB_mast n hodd hperf P hRes.hα1 q₁ q₂ q₀ h12 h20 hpf hRes.hq₀_m hRes.hp_dvd he0_3 with
      hlt | ⟨_, _, _, ha0, hb0, _, _⟩
    · omega
    · exact ⟨ha0, hb0⟩
  have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
    hodd hperf P hRes.hα1 h12 h20 hpf hRes.hq₀_m hRes.hp_dvd
  dsimp only at hmir
  set e₁ : ℕ := P.m.factorization q₁
  set e₂ : ℕ := P.m.factorization q₂
  set b₁ : ℕ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₀ := by
    have h := hmir.2.1; rw [ha2_0, hmast_r.1, pow_zero, one_mul, pow_one] at h; exact h
  have hσ2_eq : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀ := by
    have h := hmir.2.2.1; rw [hmast_r.2, pow_one] at h; exact h
  have hq1_12_lt_q0 : q₁ ^ 12 < q₀ := by
    calc q₁ ^ 12 ≤ q₁ ^ (2 * e₁) := Nat.pow_le_pow_right hq₁_p.pos (by omega)
      _ < σ 1 (q₁ ^ (2 * e₁)) := pow_lt_sigma_lcdc hq₁_p (by omega)
      _ = q₀ := hσ1_eq
  have hq0_lt_c1 : q₀ < q₂ ^ (2 * e₂ + 1) := by
    calc q₀ ≤ q₁ ^ b₁ * q₀ := Nat.le_mul_of_pos_left q₀ (pow_pos hq₁_p.pos b₁)
      _ = σ 1 (q₂ ^ (2 * e₂)) := hσ2_eq.symm
      _ < 2 * q₂ ^ (2 * e₂) := sigma_lt_two_mul_pow_lcdc hq₂_p
      _ < q₂ * q₂ ^ (2 * e₂) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hq₂_p.pos _)
      _ = q₂ ^ (2 * e₂ + 1) := (pow_succ' q₂ (2 * e₂)).symm
  -- From `B_rad ≤ n`, `q₀ ≥ Q_bd > M_q0`, so `M_v < q₀` and `64 * C_v ^ 12 < q₀`!
  have hq0_ge_Q : Q_bd ≤ q₀ := by
    by_contra hlt
    have hrad : radical P.index ≤ Q_bd ^ 3 :=
      le_trans (rad_index_lt_cube_lcdc P h12 h20 hpf hq₀_p.pos).le (Nat.pow_le_pow_left (by omega) 3)
    have hn_lt := hB_rad n hodd hperf P hrad
    omega
  have hq0_gt_Mq0 : M_q0 < (q₀ : ℝ) := lt_of_lt_of_le hQ_bd (by exact_mod_cast hq0_ge_Q)
  have hMv_lt_q0 : M_v < q₀ := by
    have h1 : (M_v : ℝ) < (q₀ : ℝ) := by
      have : (M_v : ℝ) + 2 ≤ M_q0 := le_max_right _ _
      linarith
    exact Nat.cast_lt.mp h1
  have hCv_lt_q0 : 64 * C_v ^ 12 < (q₀ : ℝ) := by
    have : 64 * C_v ^ 12 + 1 ≤ M_q0 := le_max_left _ _
    linarith
  -- Construct the exact 2-tuple `(a, b, c)` from `Eq2` reduced by `G` and the `q₂` triple.
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hRes.hα1 q₀
    hRes.hq₀_m hRes.hp_dvd
  have hg_pos : 1 ≤ g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ 6) := by have h := hstruct.2.1; rwa [he0_3] at h
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ 6 := by have h := hstruct.2.2.2.2.2.2.2.1; rwa [he0_3] at h
  have hA0_pos : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have heq2 : (g * (q₀ - 1) - 1) + q₀ ^ 7 = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.2.2.1; rwa [he0_3] at h
  have hq0_p1_iff : q₀ ∣ P.p + 1 ↔ q₀ ∣ g + 1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hRes.hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one] at h
    clear * - h; linarith
  clear hstruct hmir hB_coll hB_mast hB_rad
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀ : ℕ := q₀ ^ 7
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  set G : ℕ := Nat.gcd A₀ B₀
  have hB0_pos : 0 < B₀ := pow_pos hq₀_p.pos 7
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀ hA0_pos
  have hG_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀
  have hG_B : G ∣ B₀ := Nat.gcd_dvd_right A₀ B₀
  have hG_C : G ∣ C₀ := by rw [← heq2]; exact dvd_add hG_A hG_B
  have hA_eq : G * (A₀ / G) = A₀ := Nat.mul_div_cancel' hG_A
  have hB_eq : G * (B₀ / G) = B₀ := Nat.mul_div_cancel' hG_B
  have hC_eq : G * (C₀ / G) = C₀ := Nat.mul_div_cancel' hG_C
  have hσ2_pos : 0 < σ 1 (q₂ ^ (2 * e₂)) := by
    rw [hσ2_eq]; exact Nat.mul_pos (pow_pos hq₁_p.pos b₁) hq₀_p.pos
  let a : Fin 2 → ℕ := fun i ↦ if i = 0 then A₀ / G else 1
  let b : Fin 2 → ℕ := fun i ↦ if i = 0 then B₀ / G else (q₂ - 1) * σ 1 (q₂ ^ (2 * e₂))
  let c : Fin 2 → ℕ := fun i ↦ if i = 0 then C₀ / G else q₂ ^ (2 * e₂ + 1)
  have hvalid : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := fun i ↦ by
    fin_cases i
    · refine ⟨Nat.div_pos (Nat.le_of_dvd hA0_pos hG_A) hG_pos,
        Nat.div_pos (Nat.le_of_dvd hB0_pos hG_B) hG_pos, ?_,
        Nat.coprime_div_gcd_div_gcd hG_pos⟩
      show A₀ / G + B₀ / G = C₀ / G
      exact Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact heq2)
    · exact ⟨Nat.one_pos, Nat.mul_pos hq₂m1_pos hσ2_pos,
        one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂), Nat.coprime_one_left _⟩
  have hB0_lt_C0 : q₀ ^ 7 < C₀ := by rw [← heq2]; exact Nat.lt_add_of_pos_left hA0_pos
  have hA0_lt_gq0 : A₀ < g * q₀ := by
    calc A₀ < g * (q₀ - 1) := Nat.sub_lt (Nat.mul_pos hg_pos hq₀m1_pos) Nat.one_pos
      _ < g * q₀ := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hq₀_p.pos Nat.one_pos) hg_pos
  have hMv_lt_c : ∀ i, M_v < c i := fun i ↦ by
    fin_cases i
    · show M_v < C₀ / G
      rcases hcases with ⟨_, hg12⟩ | ⟨_, _, hq0_nsv, _, _⟩
      · have hg_le_q2sq : g ≤ q₂ ^ 2 := by
          rcases hg12 with h1 | h2
          · rw [h1]; exact Nat.le_self_pow (by decide) q₂
          · exact h2.le
        have hG_lt_q03 : G < q₀ ^ 3 := by
          calc G ≤ A₀ := Nat.le_of_dvd hA0_pos hG_A
            _ < g * q₀ := hA0_lt_gq0
            _ ≤ q₂ ^ 2 * q₀ := Nat.mul_le_mul_right q₀ hg_le_q2sq
            _ < q₀ ^ 2 * q₀ := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h20 (by decide)) hq₀_p.pos
            _ = q₀ ^ 3 := by ring
        have hq04_lt : q₀ ^ 4 < C₀ / G := by
          have hmul : q₀ ^ 3 * q₀ ^ 4 < q₀ ^ 3 * (C₀ / G) := by
            calc q₀ ^ 3 * q₀ ^ 4 = q₀ ^ 7 := by ring
              _ < C₀ := hB0_lt_C0
              _ = G * (C₀ / G) := hC_eq.symm
              _ < q₀ ^ 3 * (C₀ / G) :=
                  Nat.mul_lt_mul_of_pos_right hG_lt_q03
                    (Nat.div_pos (Nat.le_of_dvd (lt_trans hB0_pos hB0_lt_C0) hG_C) hG_pos)
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_trans hMv_lt_q0 (lt_of_le_of_lt (Nat.le_self_pow (by decide) q₀) hq04_lt)
      · -- In `(C-IIb)`, `¬ (q₀ ∣ P.s * P.v ^ 2)` forces `G = 1`!
        have hG1 : G = 1 := by
          by_contra hne1
          have hq0_G : q₀ ∣ G := by
            set r := G.minFac
            have hrp : r.Prime := Nat.minFac_prime hne1
            have hrG : r ∣ G := Nat.minFac_dvd G
            have hrB : r ∣ q₀ ^ 7 := dvd_trans hrG hG_B
            have hreq : r = q₀ := (Nat.prime_dvd_prime_iff_eq hrp hq₀_p).mp (hrp.dvd_of_dvd_pow hrB)
            rwa [← hreq]
          have hq0_A : q₀ ∣ A₀ := dvd_trans hq0_G hG_A
          have hq0_g1 : q₀ ∣ g + 1 := by
            have hsum : A₀ + (g + 1) = g * q₀ := by
              calc A₀ + (g + 1) = (A₀ + 1) + g := by ring
                _ = g * (q₀ - 1) + g := by
                    rw [Nat.sub_add_cancel (Nat.mul_pos hg_pos hq₀m1_pos)]
                _ = g * (q₀ - 1 + 1) := by ring
                _ = g * q₀ := by rw [Nat.sub_add_cancel hq₀_p.one_le]
            have h1 : q₀ ∣ A₀ + (g + 1) := hsum ▸ dvd_mul_left q₀ g
            exact (Nat.dvd_add_right hq0_A).mp h1
          have hq0_p1 : q₀ ∣ P.p + 1 := hq0_p1_iff.mpr hq0_g1
          rw [hp1] at hq0_p1
          have hcop2 : Nat.Coprime q₀ 2 :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
              rcases hq₀_odd with ⟨k, hk⟩; rcases h2 with ⟨m, hm⟩; clear * - hk hm; omega).symm
          exact hq0_nsv (hcop2.dvd_of_dvd_mul_left hq0_p1)
        rw [hG1, Nat.div_one]
        exact lt_trans hMv_lt_q0 (lt_of_le_of_lt (Nat.le_self_pow (by decide) q₀) hB0_lt_C0)
    · show M_v < q₂ ^ (2 * e₂ + 1)
      exact lt_trans hMv_lt_q0 hq0_lt_c1
  refine ⟨a, b, c, ?_⟩
  by_contra hno
  push Not at hno
  have hnot_zero : ∀ F ∈ curves, MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) F ≠ 0 :=
    fun F hF h0 ↦ hno F hF hvalid h0
  have hbd := hmv2 a b c (fun i ↦ (hvalid i).1) (fun i ↦ (hvalid i).2.1) (fun i ↦ (hvalid i).2.2.1)
    (fun i ↦ (hvalid i).2.2.2) hMv_lt_c hnot_zero
  -- Raise `hbd` to 12th power and clear `G` via `G ^ 11 ≤ G ^ 12`.
  set R_j : ℕ := radical (∏ i : Fin 2, a i * b i * c i)
  have hpow12 : ((c 0 : ℝ) * (c 1 : ℝ)) ^ 11 ≤ C_v ^ 12 * (R_j : ℝ) ^ 12 := by
    have h1 := pow_le_pow_left₀ (by positivity) hbd 12
    rw [Fin.prod_univ_two, ← Real.rpow_natCast (((c 0 : ℝ) * (c 1 : ℝ)) ^ _) 12,
      ← Real.rpow_mul (by positivity),
      show (1 - (1 / 12 : ℝ)) * (12 : ℕ) = ((11 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_pow C_v] at h1
    exact h1
  have hG_pow12 : ((C₀ * c 1 : ℕ) : ℝ) ^ 11 ≤ C_v ^ 12 * ((G * R_j : ℕ) : ℝ) ^ 12 := by
    have hG11 : (G : ℝ) ^ 11 ≤ (G : ℝ) ^ 12 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by decide)
    have hmul := mul_le_mul_of_nonneg_left hpow12 (pow_nonneg (Nat.cast_nonneg G) 11)
    calc ((C₀ * c 1 : ℕ) : ℝ) ^ 11 = (G : ℝ) ^ 11 * ((c 0 : ℝ) * (c 1 : ℝ)) ^ 11 := by
          have : C₀ = G * c 0 := hC_eq.symm
          rw [this]; push_cast; ring
      _ ≤ (G : ℝ) ^ 11 * (C_v ^ 12 * (R_j : ℝ) ^ 12) := hmul
      _ = C_v ^ 12 * ((G : ℝ) ^ 11 * (R_j : ℝ) ^ 12) := by ring
      _ ≤ C_v ^ 12 * ((G : ℝ) ^ 12 * (R_j : ℝ) ^ 12) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG11 (by positivity)) (by positivity)
      _ = C_v ^ 12 * ((G * R_j : ℕ) : ℝ) ^ 12 := by push_cast; ring
  -- Joint radical upper bound: `R_j ≤ (A₀ / G) * (q₀ - 1) * q₀ * (q₂ - 1) * q₂ * q₁ * P.v`.
  have hRj_le : R_j ≤ (A₀ / G) * (q₀ - 1) * q₀ * (q₂ - 1) * q₂ * q₁ * P.v := by
    set M_R : ℕ := (A₀ / G) * (q₀ - 1) * q₀ * (q₂ - 1) * q₂ * q₁ * P.v
    have hMR_pos : 0 < M_R :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (hvalid 0).1 hq₀m1_pos) hq₀_p.pos) hq₂m1_pos) hq₂_p.pos) hq₁_p.pos) P.hv_pos
    refine radical_le_of_prime_dvd_lcdc hMR_pos fun r hr hpd ↦ ?_
    have hr_of_d : ∀ x : ℕ, r ∣ x → x ∣ P.index → r ∣ M_R := fun x hrx hxd ↦ by
      have hrd : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrx hxd, (index_pos_lcdc P).ne'⟩
      rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
      rcases hrd with hr_eq | hr_eq | hr_eq
      · rw [hr_eq]; exact ⟨(A₀ / G) * (q₀ - 1) * q₀ * (q₂ - 1) * q₂ * P.v, by dsimp only [M_R]; ring⟩
      · rw [hr_eq]; exact ⟨(A₀ / G) * (q₀ - 1) * q₀ * (q₂ - 1) * q₁ * P.v, by dsimp only [M_R]; ring⟩
      · rw [hr_eq]; exact ⟨(A₀ / G) * (q₀ - 1) * (q₂ - 1) * q₂ * q₁ * P.v, by dsimp only [M_R]; ring⟩
    rw [Fin.prod_univ_two] at hpd
    rcases hr.dvd_mul.mp hpd with h0 | h1
    · change r ∣ (A₀ / G) * (B₀ / G) * (C₀ / G) at h0
      rcases hr.dvd_mul.mp h0 with hab | hc0
      · rcases hr.dvd_mul.mp hab with ha0 | hb0
        · exact dvd_trans ha0 ⟨(q₀ - 1) * q₀ * (q₂ - 1) * q₂ * q₁ * P.v, by dsimp only [M_R]; ring⟩
        · have hrB : r ∣ q₀ ^ 7 := dvd_trans hb0 ⟨G, by dsimp only [B₀] at hB_eq; rw [mul_comm, hB_eq]⟩
          exact dvd_trans (hr.dvd_of_dvd_pow hrB)
            ⟨(A₀ / G) * (q₀ - 1) * (q₂ - 1) * q₂ * q₁ * P.v, by dsimp only [M_R]; ring⟩
      · have hrC : r ∣ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
          dvd_trans hc0 ⟨G, by rw [mul_comm (C₀ / G) G]; exact hC_eq.symm⟩
        rcases hr.dvd_mul.mp hrC with h1' | hv2
        · rcases hr.dvd_mul.mp h1' with h2' | hs
          · rcases hr.dvd_mul.mp h2' with h3' | hqm1
            · rcases hr.dvd_mul.mp h3' with h2 | hg
              · exact dvd_trans (dvd_trans h2 h2_dvd_q0m1)
                  ⟨(A₀ / G) * q₀ * (q₂ - 1) * q₂ * q₁ * P.v, by dsimp only [M_R]; ring⟩
              · exact hr_of_d g hg hg_dvd_d
            · exact dvd_trans hqm1 ⟨(A₀ / G) * q₀ * (q₂ - 1) * q₂ * q₁ * P.v, by dsimp only [M_R]; ring⟩
          · exact hr_of_d P.s hs ⟨P.u ^ 2, rfl⟩
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
    · change r ∣ 1 * ((q₂ - 1) * σ 1 (q₂ ^ (2 * e₂))) * q₂ ^ (2 * e₂ + 1) at h1
      rw [one_mul, hσ2_eq] at h1
      rcases hr.dvd_mul.mp h1 with h1' | hq2p
      · rcases hr.dvd_mul.mp h1' with hqm1 | hq10
        · exact dvd_trans hqm1 ⟨(A₀ / G) * (q₀ - 1) * q₀ * q₂ * q₁ * P.v, by dsimp only [M_R]; ring⟩
        · rcases hr.dvd_mul.mp hq10 with hq1p | hq0
          · exact dvd_trans (hr.dvd_of_dvd_pow hq1p)
              ⟨(A₀ / G) * (q₀ - 1) * q₀ * (q₂ - 1) * q₂ * P.v, by dsimp only [M_R]; ring⟩
          · exact dvd_trans hq0 ⟨(A₀ / G) * (q₀ - 1) * (q₂ - 1) * q₂ * q₁ * P.v, by dsimp only [M_R]; ring⟩
      · exact dvd_trans (hr.dvd_of_dvd_pow hq2p)
          ⟨(A₀ / G) * (q₀ - 1) * q₀ * (q₂ - 1) * q₁ * P.v, by dsimp only [M_R]; ring⟩
  -- Bound `(G * R_j)^2 < 2 * g * q₀^12 * q₂^4 * q₁^2`.
  have hGRj_sq : (G * R_j) ^ 2 < 2 * g * q₀ ^ 12 * q₂ ^ 4 * q₁ ^ 2 := by
    have hgv2_lt : g * P.v ^ 2 < 2 * q₀ ^ 6 := by
      have h2gsv2 : 2 * g * P.s * P.v ^ 2 = σ 1 (q₀ ^ 6) + g := by
        rw [← hpg]
        calc 2 * g * P.s * P.v ^ 2 = g * (2 * (P.s * P.v ^ 2)) := by ring
          _ = g * (P.p + 1) := by rw [hp1]
          _ = P.p * g + g := by ring
      have h2gv2 : 2 * (g * P.v ^ 2) ≤ 2 * g * P.s * P.v ^ 2 := by
        have h1 : 1 ≤ P.s := P.hs_pos
        calc 2 * (g * P.v ^ 2) = 2 * g * 1 * P.v ^ 2 := by ring
          _ ≤ 2 * g * P.s * P.v ^ 2 := by gcongr
      have hσ_lt := sigma_lt_two_mul_pow_lcdc (k := 6) hq₀_p
      clear * - h2gsv2 h2gv2 hσ_lt h3g_lt; omega
    have hGA_lt : G * (A₀ / G) < g * q₀ := by rw [hA_eq]; exact hA0_lt_gq0
    have hGR_le : G * R_j < g * q₀ ^ 3 * q₂ ^ 2 * q₁ * P.v := by
      calc G * R_j ≤ G * ((A₀ / G) * (q₀ - 1) * q₀ * (q₂ - 1) * q₂ * q₁ * P.v) :=
            Nat.mul_le_mul_left G hRj_le
        _ = (G * (A₀ / G)) * ((q₀ - 1) * q₀ * (q₂ - 1) * q₂ * q₁ * P.v) := by ring
        _ < (g * q₀) * ((q₀ - 1) * q₀ * (q₂ - 1) * q₂ * q₁ * P.v) :=
            Nat.mul_lt_mul_of_pos_right hGA_lt
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀m1_pos hq₀_p.pos)
                hq₂m1_pos) hq₂_p.pos) hq₁_p.pos) P.hv_pos)
        _ ≤ (g * q₀) * (q₀ * q₀ * q₂ * q₂ * q₁ * P.v) := by
            have h1 : q₀ - 1 ≤ q₀ := Nat.sub_le q₀ 1
            have h2 : q₂ - 1 ≤ q₂ := Nat.sub_le q₂ 1
            gcongr
        _ = g * q₀ ^ 3 * q₂ ^ 2 * q₁ * P.v := by ring
    calc (G * R_j) ^ 2 < (g * q₀ ^ 3 * q₂ ^ 2 * q₁ * P.v) ^ 2 := Nat.pow_lt_pow_left hGR_le (by decide)
      _ = g * (g * P.v ^ 2) * q₀ ^ 6 * q₂ ^ 4 * q₁ ^ 2 := by ring
      _ < g * (2 * q₀ ^ 6) * q₀ ^ 6 * q₂ ^ 4 * q₁ ^ 2 := by
          have hpos : 0 < q₀ ^ 6 * q₂ ^ 4 * q₁ ^ 2 :=
            Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_p.pos 6) (pow_pos hq₂_p.pos 4)) (pow_pos hq₁_p.pos 2)
          have h1 : g * (g * P.v ^ 2) < g * (2 * q₀ ^ 6) := Nat.mul_lt_mul_of_pos_left hgv2_lt hg_pos
          calc g * (g * P.v ^ 2) * q₀ ^ 6 * q₂ ^ 4 * q₁ ^ 2
              = (g * (g * P.v ^ 2)) * (q₀ ^ 6 * q₂ ^ 4 * q₁ ^ 2) := by ring
            _ < (g * (2 * q₀ ^ 6)) * (q₀ ^ 6 * q₂ ^ 4 * q₁ ^ 2) := Nat.mul_lt_mul_of_pos_right h1 hpos
            _ = g * (2 * q₀ ^ 6) * q₀ ^ 6 * q₂ ^ 4 * q₁ ^ 2 := by ring
      _ = 2 * g * q₀ ^ 12 * q₂ ^ 4 * q₁ ^ 2 := by ring
  -- Close both `(C-IIa)` and `(C-IIb)` with `(q₀ : ℝ) < 64 * C_v ^ 12`, contradicting `hCv_lt_q0`!
  rcases hcases with ⟨he2_1, hg12⟩ | ⟨he2_2, hg4, _, _, _⟩
  · have hg_le_q2sq : g ≤ q₂ ^ 2 := by
      rcases hg12 with h1 | h2
      · rw [h1]; exact Nat.le_self_pow (by decide) q₂
      · exact h2.le
    have hc1_eq : c 1 = q₂ ^ 3 := by
      show q₂ ^ (2 * e₂ + 1) = q₂ ^ 3; rw [he2_1]
    have hGR_sq' : ((G * R_j : ℕ) : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ 12 * (q₂ : ℝ) ^ 6 * (q₁ : ℝ) ^ 2 := by
      have hnat : (G * R_j) ^ 2 < 2 * q₀ ^ 12 * q₂ ^ 6 * q₁ ^ 2 := by
        calc (G * R_j) ^ 2 < 2 * g * q₀ ^ 12 * q₂ ^ 4 * q₁ ^ 2 := hGRj_sq
          _ ≤ 2 * q₂ ^ 2 * q₀ ^ 12 * q₂ ^ 4 * q₁ ^ 2 := by gcongr
          _ = 2 * q₀ ^ 12 * q₂ ^ 6 * q₁ ^ 2 := by ring
      exact_mod_cast hnat
    have hstep : (q₀ : ℝ) ^ 77 * (q₂ : ℝ) ^ 33 <
        64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 36 * (q₁ : ℝ) ^ 12 := by
      have hL : (q₀ : ℝ) ^ 77 * (q₂ : ℝ) ^ 33 < ((C₀ * c 1 : ℕ) : ℝ) ^ 11 := by
        have hnat : q₀ ^ 7 * q₂ ^ 3 < C₀ * c 1 := by
          rw [hc1_eq]; exact Nat.mul_lt_mul_of_pos_right hB0_lt_C0 (pow_pos hq₂_p.pos 3)
        have h1 := pow_lt_pow_left₀ (by exact_mod_cast hnat : ((q₀ ^ 7 * q₂ ^ 3 : ℕ) : ℝ) < ((C₀ * c 1 : ℕ) : ℝ))
          (by positivity) (by decide : 11 ≠ 0)
        simpa only [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul] using h1
      have hR : C_v ^ 12 * ((G * R_j : ℕ) : ℝ) ^ 12 <
          64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 36 * (q₁ : ℝ) ^ 12 := by
        have h6 := pow_lt_pow_left₀ hGR_sq' (by positivity) (by decide : 6 ≠ 0)
        calc C_v ^ 12 * ((G * R_j : ℕ) : ℝ) ^ 12
            = C_v ^ 12 * (((G * R_j : ℕ) : ℝ) ^ 2) ^ 6 := by rw [← pow_mul]
          _ < C_v ^ 12 * (2 * (q₀ : ℝ) ^ 12 * (q₂ : ℝ) ^ 6 * (q₁ : ℝ) ^ 2) ^ 6 :=
              mul_lt_mul_of_pos_left h6 (pow_pos hCv_pos 12)
          _ = 64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 36 * (q₁ : ℝ) ^ 12 := by ring
      exact lt_trans (lt_of_lt_of_le hL hG_pow12) hR
    have hq0_lt : (q₀ : ℝ) < 64 * C_v ^ 12 := by
      have hq2_lt : (q₂ : ℝ) < (q₀ : ℝ) := by exact_mod_cast h20
      have hq1_12_r : (q₁ : ℝ) ^ 12 < (q₀ : ℝ) := by exact_mod_cast hq1_12_lt_q0
      have hcomb : (q₀ : ℝ) * ((q₀ : ℝ) ^ 76 * (q₂ : ℝ) ^ 33) <
          (64 * C_v ^ 12) * ((q₀ : ℝ) ^ 76 * (q₂ : ℝ) ^ 33) := by
        calc (q₀ : ℝ) * ((q₀ : ℝ) ^ 76 * (q₂ : ℝ) ^ 33) = (q₀ : ℝ) ^ 77 * (q₂ : ℝ) ^ 33 := by ring
          _ < 64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 36 * (q₁ : ℝ) ^ 12 := hstep
          _ = (64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 33) * ((q₂ : ℝ) ^ 3 * (q₁ : ℝ) ^ 12) := by ring
          _ < (64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 33) * ((q₀ : ℝ) ^ 3 * (q₀ : ℝ)) := by
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              exact mul_lt_mul'' (pow_lt_pow_left₀ hq2_lt (Nat.cast_nonneg q₂) (by decide)) hq1_12_r
                (by positivity) (by positivity)
          _ = (64 * C_v ^ 12) * ((q₀ : ℝ) ^ 76 * (q₂ : ℝ) ^ 33) := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    exact absurd hCv_lt_q0 (not_lt_of_ge hq0_lt.le)
  · have hc1_eq : c 1 = q₂ ^ 5 := by
      show q₂ ^ (2 * e₂ + 1) = q₂ ^ 5; rw [he2_2]
    have hGR_sq' : ((G * R_j : ℕ) : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ 12 * (q₂ : ℝ) ^ 8 * (q₁ : ℝ) ^ 2 := by
      have hnat : (G * R_j) ^ 2 < 2 * q₀ ^ 12 * q₂ ^ 8 * q₁ ^ 2 := by
        calc (G * R_j) ^ 2 < 2 * g * q₀ ^ 12 * q₂ ^ 4 * q₁ ^ 2 := hGRj_sq
          _ = 2 * q₂ ^ 4 * q₀ ^ 12 * q₂ ^ 4 * q₁ ^ 2 := by rw [hg4]
          _ = 2 * q₀ ^ 12 * q₂ ^ 8 * q₁ ^ 2 := by ring
      exact_mod_cast hnat
    have hstep : (q₀ : ℝ) ^ 77 * (q₂ : ℝ) ^ 55 <
        64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 48 * (q₁ : ℝ) ^ 12 := by
      have hL : (q₀ : ℝ) ^ 77 * (q₂ : ℝ) ^ 55 < ((C₀ * c 1 : ℕ) : ℝ) ^ 11 := by
        have hnat : q₀ ^ 7 * q₂ ^ 5 < C₀ * c 1 := by
          rw [hc1_eq]; exact Nat.mul_lt_mul_of_pos_right hB0_lt_C0 (pow_pos hq₂_p.pos 5)
        have h1 := pow_lt_pow_left₀ (by exact_mod_cast hnat : ((q₀ ^ 7 * q₂ ^ 5 : ℕ) : ℝ) < ((C₀ * c 1 : ℕ) : ℝ))
          (by positivity) (by decide : 11 ≠ 0)
        simpa only [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul] using h1
      have hR : C_v ^ 12 * ((G * R_j : ℕ) : ℝ) ^ 12 <
          64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 48 * (q₁ : ℝ) ^ 12 := by
        have h6 := pow_lt_pow_left₀ hGR_sq' (by positivity) (by decide : 6 ≠ 0)
        calc C_v ^ 12 * ((G * R_j : ℕ) : ℝ) ^ 12
            = C_v ^ 12 * (((G * R_j : ℕ) : ℝ) ^ 2) ^ 6 := by rw [← pow_mul]
          _ < C_v ^ 12 * (2 * (q₀ : ℝ) ^ 12 * (q₂ : ℝ) ^ 8 * (q₁ : ℝ) ^ 2) ^ 6 :=
              mul_lt_mul_of_pos_left h6 (pow_pos hCv_pos 12)
          _ = 64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 48 * (q₁ : ℝ) ^ 12 := by ring
      exact lt_trans (lt_of_lt_of_le hL hG_pow12) hR
    have hq0_4_lt : (q₀ : ℝ) ^ 4 < 64 * C_v ^ 12 := by
      have hq1_12_r : (q₁ : ℝ) ^ 12 < (q₀ : ℝ) := by exact_mod_cast hq1_12_lt_q0
      have hq2_7_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) ^ 7 := one_le_pow₀ (Nat.one_le_cast.mpr hq₂_p.one_le)
      have hcomb : (q₀ : ℝ) ^ 4 * ((q₀ : ℝ) ^ 73 * (q₂ : ℝ) ^ 48) <
          (64 * C_v ^ 12) * ((q₀ : ℝ) ^ 73 * (q₂ : ℝ) ^ 48) := by
        calc (q₀ : ℝ) ^ 4 * ((q₀ : ℝ) ^ 73 * (q₂ : ℝ) ^ 48)
            = ((q₀ : ℝ) ^ 77 * (q₂ : ℝ) ^ 48) * 1 := by ring
          _ ≤ ((q₀ : ℝ) ^ 77 * (q₂ : ℝ) ^ 48) * (q₂ : ℝ) ^ 7 :=
              mul_le_mul_of_nonneg_left hq2_7_ge1 (by positivity)
          _ = (q₀ : ℝ) ^ 77 * (q₂ : ℝ) ^ 55 := by ring
          _ < 64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 48 * (q₁ : ℝ) ^ 12 := hstep
          _ < 64 * C_v ^ 12 * (q₀ : ℝ) ^ 72 * (q₂ : ℝ) ^ 48 * (q₀ : ℝ) :=
              mul_lt_mul_of_pos_left hq1_12_r (by positivity)
          _ = (64 * C_v ^ 12) * ((q₀ : ℝ) ^ 73 * (q₂ : ℝ) ^ 48) := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq0_lt : (q₀ : ℝ) < 64 * C_v ^ 12 :=
      lt_of_le_of_lt (real_le_pow_lcdc (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)) hq0_4_lt
    exact absurd hCv_lt_q0 (not_lt_of_ge hq0_lt.le)

/-! ### Block 7 — Anti-Spoof Filter (`descartesSpoof`) -/

/-- Anti-spoof filter on Descartes' spoof `N = 198585576189`. -/
theorem descartesSpoof_lockC_deep_closure_filter :
    let N : ℕ := 198585576189
    ¬ Nat.Perfect N ∧ 22021 = 19 ^ 2 * 61 ∧
    (3 ^ 6 + 3 ^ 5 + 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 + 1 = 1094) := by
  intro N
  have hval : (spoofValue descartesSpoof).natAbs = N := by
    dsimp only [N]; unfold descartesSpoof spoofValue; norm_num
  refine ⟨?_, by decide, by decide⟩
  rw [← hval]
  exact descartesSpoof_true_radical_eq_and_not_perfect.2

end Strategy.Proofs

end
