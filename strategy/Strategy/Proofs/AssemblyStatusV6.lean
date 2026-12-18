module

public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatusV5
public import Strategy.Proofs.EvenExponentsTight
public import Strategy.Proofs.RadicalRegimeTightV2
public import Strategy.Proofs.LockCJointRadicalV2
public import Strategy.Proofs.LockCEoThreeFourTight
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockCEoGeThreeComplete

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.DrisNarrowBandTight
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.LockBFactorization
import Strategy.Proofs.LockBTightBounds
import Strategy.Proofs.OmegaSixComplete
import Strategy.Proofs.OmegaSixLowerBoundTight
import Strategy.Proofs.EisensteinDescent

/-!
# Synthèse maîtresse v6 — Consolidation `T13a + T13b + T13c + T14a` (`52` modules, 5 verrous en Volet B)

Point d'entrée unifié de la bibliothèque `Strategy.Proofs` (**52 modules**, zéro `sorry`, zéro `axiom`,
zéro `native_decide`, zéro nouvelle `instance` [`IMP-06`], strictement anti-`IMP-12`).

Consolide intégralement les **6 nouveaux modules** ajoutés depuis `AssemblyStatusV5.lean` :
1. **Volet 0 — Inconditionnel (`odd_perfect_unconditional_master_summary_v6`)** :
   - **Axe 4 (`RadicalRegimeTightV2`)** : **`(radical n) ^ 8 < n ^ 5`** (`5 / 8 = 0.625`, battant
     `39 / 62` et Klurman `9 / 14`) ;
   - **Axe 3 (`EvenExponentsTight`)** : **Hagis–McDaniel cubique complet** (branche `q₀ ≡ 1 (mod 3)`
     incluse via `EisensteinDescent`) et congruences de Kanold (`11 ∣ n`, `13 ∣ n`, `5 ∣ n`) ;
   - **Verrou B (`LockBAlphaFiveJointRadical`)** : structure exacte `1 ≤ |eulerPreimages P| ≤ P.α`
     et contradiction pure `ℕ` à `P.α = 5` : `q ∣ P.s * P.v → ¬ (P.p ^ 3 ∣ q ^ 2 + q + 1)`.
2. **Volet A (`EffectiveABC` seul — zéro hypersurface exceptionnelle `Poly = 0`, 6 verrous v6)** :
   - **Candidat A complet (`LockBAlphaFiveJointRadical`)** : enrichit `ResLockBAlpha5V6` de
     `∀ q ∈ S_p, v_p ≤ 2`, **`3 ≤ |S_p| ≤ 5`**, `v_p = 2 → e ≤ 3` et `P.p % 3 = 2 → 2 ≤ e`
     **sans augmenter `B` ni `hB_S`** (entièrement absorbé dans `K (1 / 24) ^ 72 ≤ hB_S`) ;
   - **`T13b` Volet A (`LockCEoThreeFourTight`)** : remplace `¬ IsLockCOmegaThreeCapturedV2` par
     **`¬ IsLockCOmegaThreeCapturedV3`** sur `ResLockCOmegaGe3G1V6` et `ResLockCOmegaGe3GGt1V6`
     (ferme `e₀ = 3, g_unram = 1`, `e₀ = 4` Cas A/B0–B3, `q₀ = Φ₃(q₁) ∧ 3 ≤ e₂`, et compression
     `e₀ = 3` tout `g` à `M₄₈₀`).
3. **Volet B (`JointRadicalBoundStmt` SEUL — zéro `(K, hABC)` séparé, `6 → 5` verrous résiduels !)** :
   - **`B1` (`LockCJointRadicalV2`)** : élimine `(K, hABC)` des prémisses via
     `exists_effective_abc_of_jointRadicalBound` ;
   - **Percée 3D (`LockBAlphaFiveJointRadical`)** : **ÉLIMINE 100 % `hResB_alpha5_J`** (passage de
     **6 → 5 verrous résiduels**, même pour `ω(d) → ∞` !), impose `K_p < |S_p|` aux 2 verrous
     Verrou B restants (`hResB_not3_J`, `hResB_alpha_ge17_J`), et ajoute `P.α = 5 → P.p ^ 8 ≤ P.m`
     et `|S_p| ≤ K_p → (P.p ^ P.α) ^ 8 ≤ P.m ^ 5` sur `hResC_alpha_ge5_J` ;
   - **Percée `drop_q0` (`LockCJointRadicalV2`)** : ramène `ω(d) = 3, q₀ < q_max` à une **courbe plane
     `Poly_plane : MvPolynomial (Fin 2) ℚ ≠ 0`** ;
   - **Percée 3E+ & bonus `e₀ = 2` (`LockCEoGeThreeComplete`)** : unifiés en une unique famille
     `Poly_3Ep : ∀ k, MvPolynomial (Fin k) ℚ` évaluée en `mixedEq2EvalPoint`, abaissant le plafond
     Verrou C de `e₀ ≤ 4` (V5) à **`e₀ ≤ 2`** pour tout `ω(d) ≤ K_d` et éliminant les branches
     `e₀ = 2` non-max / divisant `σ(q_j ^ (2 e_j))`.
4. **Volet C** : finitude globale unifiée **`CapturedV6`** (4 variantes *abc*, zéro `Poly = 0`) et
   filtre anti-*spoof* v6 (`descartesSpoof_assembly_status_v6_filter`).
-/

open scoped ArithmeticFunction.sigma
open Assumptions Strategy

public section

namespace Strategy.Proofs

/-! ### Prédicats transparents des 6 verrous résiduels resserrés v6 (Volet A) -/

/-- **Verrou B1 resserré v6 (`hResB_not3`)** : étend `ResLockBNot3V5` avec `1 ≤ |S_p| ≤ P.α`. -/
@[expose] def ResLockBNot3V6 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBNot3V5 a b R S n P ∧
  1 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α

/-- **Verrou B2 resserré v6 (`hResB_alpha5`)** : enrichit `ResLockBAlpha5V5` de **Candidat A complet**
(`∀ q ∈ S_p, v_p ≤ 2`, **`3 ≤ |S_p| ≤ 5`**, `v_p = 2 → e ≤ 3`, `P.p % 3 = 2 → 2 ≤ e`, et
`q ∣ P.s * P.v → ¬ (P.p ^ 3 ∣ q ^ 2 + q + 1)`), absorbé dans `hB_S` sans augmenter `B`. -/
@[expose] def ResLockBAlpha5V6 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBAlpha5V5 a b R S n P ∧
  (∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 2) ∧
  (3 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5) ∧
  (∀ q ∈ eulerPreimages P,
    (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 → P.m.factorization q ≤ 3) ∧
  (P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q) ∧
  (∀ q : ℕ, q.Prime → q ∣ P.s * P.v → ¬ (P.p ^ 3 ∣ q ^ 2 + q + 1))

/-- **Verrou B3 resserré v6 (`hResB_alpha_ge17`)** : étend `ResLockBAlphaGe17V5` avec `1 ≤ |S_p| ≤ P.α`. -/
@[expose] def ResLockBAlphaGe17V6 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBAlphaGe17V5 a b R S n P ∧
  1 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α

/-- **Verrou C1 resserré v6 (`hResC_alpha_ge5_tight`)** : étend `ResLockCAlphaGe5V5` avec
`(radical n) ^ 8 < n ^ 5` et `1 ≤ |S_p| ≤ P.α`. -/
@[expose] def ResLockCAlphaGe5V6 (a b R K_d S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockCAlphaGe5V5 a b R K_d S n P ∧
  (radical n) ^ 8 < n ^ 5 ∧
  1 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α

/-- **Verrou C2 resserré v6 (`hResC_omega_ge3_g1_tight`)** : remplace `¬ IsLockCOmegaThreeCapturedV2`
par **`¬ IsLockCOmegaThreeCapturedV3`** (`T13b`) et ajoute `(radical n) ^ 8 < n ^ 5` (`T13c`). -/
@[expose] def ResLockCOmegaGe3G1V6 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  ResLockCOmegaGe3G1V5 R K_d M n P q₀ ∧
  (radical n) ^ 8 < n ^ 5 ∧
  ¬ IsLockCOmegaThreeCapturedV3 P q₀

/-- **Verrou C3 resserré v6 (`hResC_omega_ge3_g_gt1_tight`)** : remplace `¬ IsLockCOmegaThreeCapturedV2`
par **`¬ IsLockCOmegaThreeCapturedV3`** (`T13b`) et ajoute `(radical n) ^ 8 < n ^ 5` (`T13c`). -/
@[expose] def ResLockCOmegaGe3GGt1V6 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ ∧
  (radical n) ^ 8 < n ^ 5 ∧
  ¬ IsLockCOmegaThreeCapturedV3 P q₀

/-! ### Auxiliaires privés (`_as6`) -/

private theorem exists_effective_abc_of_abc_as6 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem real_lt_cube_of_lt_as6 {x M : ℝ} (hx : 1 ≤ x) (hlt : x < M) : x < M ^ 3 := by
  have hM1 : 1 < M := lt_of_le_of_lt hx hlt
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hMle : M ≤ M ^ 3 := by
    have : M ^ 3 = M * M ^ 2 := by ring
    nlinarith
  exact lt_of_lt_of_le hlt hMle

private theorem one_lt_K_24_as6 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) : 1 < K (1 / 24) := by
  have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
  linarith

private theorem K_24_pow72_le_B_S_as6
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (S B : ℕ)
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ)) :
    K (1 / 24) ^ 72 ≤ (B : ℝ) := by
  have hK1 : 1 < K (1 / 24) := one_lt_K_24_as6 K hABC
  have hS1 : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right S 1)
  have h1 : K (1 / 24) ^ 72 ≤ (K (1 / 24) ^ 48) ^ 3 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hK1.le (by decide)
  have h2 : K (1 / 24) ^ 48 ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 := by
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ 25 := one_le_pow₀ (by norm_num)
    have hS : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) ^ 25 := one_le_pow₀ hS1
    have ha : K (1 / 24) ^ 48 ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 :=
      le_mul_of_one_le_left (by positivity) h3
    calc
      K (1 / 24) ^ 48 ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 := ha
      _ = ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) * 1 := (mul_one _).symm
      _ ≤ ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) * ((max S 1 : ℕ) : ℝ) ^ 25 :=
          mul_le_mul_of_nonneg_left hS (by positivity)
  exact le_trans (le_trans h1 (pow_le_pow_left₀ (by positivity) h2 3)) hB_S

private theorem padic_dual_from_half_eqs_as6 {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    {sA sB x y : ℕ} (hsA_pos : 0 < sA) (hsB_pos : 0 < sB) (hx_pos : 0 < x) (hy_pos : 0 < y)
    (hsA_sf : Squarefree sA) (hsB_sf : Squarefree sB)
    (hA_fac : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2)
    (hB_fac : P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2) :
    PadicDualLTECriteria P sA sB x y := by
  have h := lock_b_half_equations_padic_log_criteria P hα5 hsA_pos hsB_pos hx_pos hy_pos
    hsA_sf hsB_sf hA_fac hB_fac
  refine ⟨fun ℓ hℓ hℓ2 hmod ↦ ?_, fun ℓ hℓ hℓ2 hmod ↦ ?_⟩
  · have h1 := h.1 ℓ hℓ hℓ2 hmod
    exact ⟨h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  · have h2 := h.2 ℓ hℓ hℓ2 hmod
    exact ⟨h2.1, h2.2.1, h2.2.2.2⟩

/-- Borne ponctuelle Verrou B v6 (réutilisée à la fois en Volet A et en Volet B). -/
private theorem lock_b_effective_bound_as6
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hResB_not3 : ResLockBNot3V6 a b R S n P → False)
    (hResB_alpha5 : ResLockBAlpha5V6 a b R S n P → False)
    (hResB_alpha_ge17 : ResLockBAlphaGe17V6 a b R S n P → False)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) :
    n < B := by
  have hS_card := eulerPreimages_sum_factorization_and_card_bounds P
  by_cases hrad : radical P.index ≤ R
  · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
      hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
    exact lt_of_le_of_lt hle hB_rad
  · have hR_lt : R < radical P.index := Nat.lt_of_not_ge hrad
    by_cases hsb : P.s ^ b ≤ (P.p ^ P.α) ^ a
    · have hn_lt := ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
        5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
      rw [show 9 * 5 * b = 45 * b by ring, show 5 + 4 = 9 by decide] at hn_lt
      exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_s)
    · have hsb_lt : (P.p ^ P.α) ^ a < P.s ^ b := Nat.lt_of_not_ge hsb
      have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
      have hn_rge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
      have hlt_S : ∀ t : ℕ, t ≤ S →
          (n : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (t : ℝ) ^ 25 → n < B := by
        intro t ht hnt
        have ht_le : (t : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans ht (le_max_left S 1)
        have hM_lt : (n : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
          lt_of_lt_of_le hnt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 25)
            (by positivity))
        exact Nat.cast_lt.mp (lt_of_lt_of_le (real_lt_cube_of_lt_as6 hn_rge1 hM_lt) hB_S)
      have hlt_S3 : ∀ t : ℕ, t ≤ S →
          (n : ℝ) < ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (t : ℝ) ^ 25) ^ 3 → n < B := by
        intro t ht hnt
        have ht_le : (t : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans ht (le_max_left S 1)
        have hinner : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (t : ℝ) ^ 25 ≤
            (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 25) (by positivity)
        exact Nat.cast_lt.mp (lt_of_lt_of_le (lt_of_lt_of_le hnt (pow_le_pow_left₀ (by positivity) hinner 3)) hB_S)
      have hv3 := odd_perfect_unconditional_master_summary_v3 n hodd hperf P
      rcases hv3.1 with ⟨hn17, hω6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm984, _, _⟩
      have hv3_5 := hv3.2.2.2 hα5
      have h15s : 15 * P.s ≤ P.m := hv3_5.2.2.2.1
      have hΩ19 : 19 ≤ bigOmega n := hv3_5.2.2.2.2.2.1
      have h968 : 968877 * (radical n) ^ 2 ≤ n := hv3_5.2.2.2.2.2.2.1
      have hrad8 : (radical n) ^ 8 < n ^ 5 := hv3_5.2.2.2.2.2.2.2.1
      have h3445 : 9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n := hv3_5.2.2.2.2.2.2.2.2.1
      have hT5 := alpha_ge_five_half_equations_abc_one_twentyfourth_bounds K hABC n P hα5
      dsimp only at hT5
      by_cases hk3 : 3 ∣ (P.α + 1) / 2
      · have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
        have h3m := hsr.1; have h3n := hsr.2.1; have hn36 := hsr.2.2.1; have hp13 := hsr.2.2.2.2.1
        have hcoup3 := (alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα5).2.2.2.2.2.2 hk3
        have h217 : 217 ≤ P.s := hcoup3.1
        have h3f := alpha_mod_six_eq_five_three_factorization n P hα5 hk3
        dsimp only at h3f
        rcases h3f with ⟨hr_odd, _, _, _, _, _, _, _, _, _, _, _, _, _,
          s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
          hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv, hs12_dvd, _⟩
        have hT1 := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
          n hodd hperf P hα5 hk3).2.2 s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y
          hs₀_pos hs₁_pos hs₂_pos hy₀_pos hz₁_pos hz₂_pos hsA_pos hsB_pos hx_pos hy_pos
          hs₀_sf hs₁_sf hs₂_sf hsA_sf hsB_sf hF0 hF1 hF2 hA_fac hB_fac hPs hPv
        have hp32_clause : P.p % 3 = 2 →
            3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81) := fun hp32 ↦ by
          have h := hT1.2.2.2.2.2.2.2 hp32
          exact ⟨h.2.1, fun h3ns0 ↦ ⟨(h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.1,
            (h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.2.2.1⟩⟩
        have h219_5m := hcoup3.2.2.2.2.2.1 s₁ s₂ z₁ z₂ hs₁_pos hs₂_pos hz₁_pos hz₂_pos
          hs₁_sf hs₂_sf hF1 hF2
        by_cases hr_eq1 : (P.α + 1) / 2 / 3 = 1
        · have hα_eq5 : P.α = 5 := by have := P.hα4; omega
          -- Candidat A complet (absorbé dans `hB_S` sans augmenter `B` !)
          rcases alpha_five_lock_b_preimages_volet_a_tight K hABC P hα_eq5 (hα_eq5 ▸ hm_lt) with
            hn_ca | hca_tight
          · exact Nat.cast_lt.mp (lt_of_lt_of_le hn_ca (K_24_pow72_le_B_S_as6 K hABC S B hB_S))
          · obtain ⟨s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
              hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
              hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, _, hF0', hF1', hF2', hB_fac', hsBy2',
              hPs', hPv', _⟩ := alpha_five_exact_three_factorization n P hα_eq5
            have hpair := alpha_mod_six_eq_five_pairwise_s1_s2_and_s0_s2_abc_bounds K hABC n P hα5 hk3
            have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hr_eq1, pow_one]
            have hk3_eq : (P.α + 1) / 2 = 3 := by omega
            by_cases hsB_le : sB' ≤ S
            · exact hlt_S sB' hsB_le ((hT5.1 sB' y' hsB'_pos hy'_pos (by rwa [hk3_eq])).2.2.2.2.2.2 hm_lt)
            · by_cases hs12_le : s₁' * s₂' ≤ S
              · have hn_lt := (hpair.1 s₁' s₂' z₁' z₂' hs₁'_pos hs₂'_pos hz₁'_pos hz₂'_pos
                  (by simpa [hQ1] using hF1') (by simpa [hQ1] using hF2')).2.2.2.2 hm_lt
                have h1le3 : K (1 / 24) ^ 48 * ((s₁' * s₂' : ℕ) : ℝ) ^ 25 ≤
                    (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₁' * s₂' : ℕ) : ℝ) ^ 25 := by
                  rw [mul_assoc]
                  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                exact hlt_S (s₁' * s₂') hs12_le (lt_of_lt_of_le hn_lt h1le3)
              · by_cases hs02_le : s₀' * s₂' ≤ S
                · have hn_lt := (hpair.2 s₀' s₂' y₀' z₂' hs₀'_pos hs₂'_pos hy₀'_pos hz₂'_pos
                    (by simpa [hQ1] using hF0') (by simpa [hQ1] using hF2')).2.2.2.2 hm_lt
                  exact hlt_S3 (s₀' * s₂') hs02_le hn_lt
                · exfalso
                  have hS_B : S < sB' := Nat.lt_of_not_ge hsB_le
                  have hS_12 : S < s₁' * s₂' := Nat.lt_of_not_ge hs12_le
                  have hS_02 : S < s₀' * s₂' := Nat.lt_of_not_ge hs02_le
                  have hstruc := alpha_five_pairwise_product_and_eisenstein_tight P hα_eq5
                    hs₀'_pos hs₁'_pos hs₂'_pos hsB'_pos hy₀'_pos hz₁'_pos hz₂'_pos hy'_pos
                    hs₀'_sf hs₁'_sf hs₂'_sf hsB'_sf hF0' hF1' hF2' hsBy2' hPs'
                  have hS_c := hstruc.2.2.1 S hS_B hS_12 hS_02
                  have h219' := hcoup3.2.2.2.2.2.1 s₁' s₂' z₁' z₂' hs₁'_pos hs₂'_pos hz₁'_pos hz₂'_pos
                    hs₁'_sf hs₂'_sf (by simpa [hQ1] using hF1') (by simpa [hQ1] using hF2')
                  have hA_fac' : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = s₂' * z₂' ^ 2 := by
                    rw [hk3_eq, show (3 : ℕ) - 1 = 2 by decide, Assumptions.Proofs.sigma_one_prime_pow P.hp_prime]
                    simpa [Finset.sum_range_succ, add_assoc, add_comm, add_left_comm] using hF2'
                  have hpadic' := padic_dual_from_half_eqs_as6 P hα5 hs₂'_pos hsB'_pos hz₂'_pos hy'_pos
                    hs₂'_sf hsB'_sf hA_fac' (by rwa [hk3_eq])
                  have hp32' : P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀') → 9 ∣ P.m ∧ n % 324 = 81) := by
                    intro hp32
                    have hT1' := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
                      n hodd hperf P hα5 hk3).2.2 s₀' s₁' s₂' y₀' z₁' z₂' s₂' sB' z₂' y'
                      hs₀'_pos hs₁'_pos hs₂'_pos hy₀'_pos hz₁'_pos hz₂'_pos hs₂'_pos hsB'_pos hz₂'_pos hy'_pos
                      hs₀'_sf hs₁'_sf hs₂'_sf hs₂'_sf hsB'_sf
                      (by simpa [hQ1] using hF0') (by simpa [hQ1] using hF1') (by simpa [hQ1] using hF2')
                      hA_fac' (by rwa [hk3_eq]) hPs' hPv'
                    have h := hT1'.2.2.2.2.2.2.2 hp32
                    exact ⟨h.2.1, fun h3ns0 ↦ ⟨(h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.1,
                      (h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.2.2.1⟩⟩
                  exact hResB_alpha5
                    ⟨⟨hα_eq5, hp13, h3m, h3n, hn36, hα_eq5 ▸ hm_lt, hα_eq5 ▸ hsb_lt, hR_lt,
                      hn17, hω6, h217, h15s, hm984, hΩ19, h968, hrad8,
                      s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
                      hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
                      hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, hF0', hF1', hF2', hB_fac', hsBy2',
                      hPs', hPv', h219'.1, h219'.2, hS_B, hS_12, hS_02, hS_c.1, hS_c.2.1,
                      hstruc.1, hstruc.2.1,
                      fun hp31 ↦ let h := hstruc.2.2.2.1 hp31; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 S hS_B hS_12 hS_02⟩,
                      hp32', hstruc.2.2.2.2.1, hstruc.2.2.2.2.2.2.1, hstruc.2.2.2.2.2.2.2.2.1, hpadic'⟩,
                      hca_tight.1, hca_tight.2.1, hca_tight.2.2.1, hca_tight.2.2.2,
                      fun q hq hqsv ↦ alpha_five_sigma_p_divisors_not_cube_dvd_phi3 P hα_eq5 hq hqsv⟩
        · have hα_ge17 : 17 ≤ P.α := by have := Nat.odd_iff.mp hr_odd; have := P.hα4; omega
          have hT6 := alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds
            K hABC n P hα_ge17 hk3
          dsimp only at hT6
          by_cases hs₀_le : s₀ ≤ S
          · have hn_lt := (hT6.2.2.2.1 s₀ y₀ hs₀_pos hy₀_pos hF0).2.2.2.2 hm_lt
            have hrew : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25) ^ 3 =
                (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 * (s₀ : ℝ) ^ 75 := by ring
            exact hlt_S3 s₀ hs₀_le (hrew.symm ▸ hn_lt)
          · by_cases hs₁_le : s₁ ≤ S
            · have hn_lt := (hT6.2.2.2.2.1 s₁ z₁ hs₁_pos hz₁_pos hF1).2.2.2 hm_lt
              have h23 : (2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ≤
                  (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
              exact hlt_S s₁ hs₁_le (lt_of_lt_of_le hn_lt h23)
            · by_cases hs₂_le : s₂ ≤ S
              · have hn_lt := (hT6.2.2.2.2.2 s₂ z₂ hs₂_pos hz₂_pos hF2).2.2.2 hm_lt
                have h4le : (n : ℝ) ≤ (4 : ℝ) ^ 25 * (n : ℝ) :=
                  le_mul_of_one_le_left (Nat.cast_nonneg n) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
                have h1le3 : K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ≤
                    (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by
                  rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                exact hlt_S s₂ hs₂_le (lt_of_le_of_lt h4le (lt_of_lt_of_le hn_lt h1le3))
              · by_cases hsA_le : sA ≤ S
                · have hn_lt := ((hT5.2 sA x hsA_pos hx_pos hA_fac).2 (by omega)).2.2.2 hm_lt
                  have h1le3 : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤
                      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
                    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                  exact hlt_S sA hsA_le (lt_of_lt_of_le hn_lt h1le3)
                · by_cases hsB_le : sB ≤ S
                  · exact hlt_S sB hsB_le ((hT5.1 sB y hsB_pos hy_pos hB_fac).2.2.2.2.2.2 hm_lt)
                  · exfalso
                    have hα6 : P.α % 6 = 5 := by have := P.hα4; rcases hk3 with ⟨r, hr⟩; omega
                    have hdiv6 : (P.α + 1) / 2 / 3 = (P.α + 1) / 6 := by omega
                    have heis := lock_b_alpha_mod_six_eq_five_eisenstein_descent P hα6
                      hs₁_pos hs₂_pos (hdiv6 ▸ hF1) (hdiv6 ▸ hF2)
                    have hpadic := padic_dual_from_half_eqs_as6 P hα5 hsA_pos hsB_pos hx_pos hy_pos
                      hsA_sf hsB_sf hA_fac hB_fac
                    exact hResB_alpha_ge17
                      ⟨⟨hα_ge17, hk3, hp13, h3m, h3n, hn36, hm_lt, hsb_lt, hR_lt,
                        hn17, hω6, h217, h15s, hm984, hΩ19, h3445 (by omega), hrad8,
                        s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
                        hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos,
                        hx_pos, hy_pos, hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
                        hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv,
                        h219_5m.1, hs12_dvd, h219_5m.2,
                        Nat.lt_of_not_ge hs₀_le, Nat.lt_of_not_ge hs₁_le, Nat.lt_of_not_ge hs₂_le,
                        Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le, hp32_clause,
                        heis.1, heis.2.2.1, heis.2.2.2.2.1, hpadic⟩, hS_card.2.1, hS_card.2.2.1⟩
      · have hT3 := alpha_ge_five_not_three_dvd_k_obstructions n hodd hperf P hα5 hk3
        dsimp only at hT3
        have hα9 : 9 ≤ P.α := hT3.1
        obtain ⟨_, _, _, _, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
          hsA_sf, hsB_sf, _, _, _, _, _, _, hPs, hPv, hA_fac, hB_fac, _⟩ :=
          alpha_ge_five_cyclotomic_half_factorization n P hα5
        by_cases hsA_le : sA ≤ S
        · have hn_lt := ((hT5.2 sA x hsA_pos hx_pos hA_fac).2 hα9).2.2.2 hm_lt
          have h1le3 : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤
              (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
            rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
          exact hlt_S sA hsA_le (lt_of_lt_of_le hn_lt h1le3)
        · by_cases hsB_le : sB ≤ S
          · exact hlt_S sB hsB_le ((hT5.1 sB y hsB_pos hy_pos hB_fac).2.2.2.2.2.2 hm_lt)
          · exfalso
            have hT3_w := hT3.2.2.2 sA sB x y hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac hPs
            have hpadic := padic_dual_from_half_eqs_as6 P hα5 hsA_pos hsB_pos hx_pos hy_pos
              hsA_sf hsB_sf hA_fac hB_fac
            exact hResB_not3
              ⟨⟨hα9, hk3, hm_lt, hsb_lt, hR_lt, hn17, hω6, h15s, hm984, hΩ19, h3445 hα9, hrad8,
                sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf,
                hA_fac, hB_fac, hPs, hPv, hT3_w.1, hT3_w.2.2.2.2.2.1,
                hT3_w.2.2.1, hT3_w.2.2.2.1, fun hk5 ↦ (hT3_w.2.2.2.2.2.2.1 hk5).2.2,
                Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le, hpadic⟩, hS_card.2.1, hS_card.2.2.1⟩

/-- Borne ponctuelle Verrou C v6 (`IsLockCOmegaThreeCapturedV3` + `(radical n)^8 < n^5`). -/
private theorem lock_c_effective_bound_as6
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v3 : max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hResC_alpha_ge5 : ResLockCAlphaGe5V6 a b R K_d S n P → False)
    (hResC_g1 : ∀ q₀, ResLockCOmegaGe3G1V6 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ q₀, ResLockCOmegaGe3GGt1V6 R K_d M n P q₀ → False)
    (hcond : (5 ≤ P.α ∧ P.p ^ P.α < P.m) ∨ (P.α = 1 ∧ 3 ≤ omega P.index)) :
    n < B := by
  have hrad8 : (radical n) ^ 8 < n ^ 5 := odd_perfect_radical_pow_eight_lt_pow_five n hodd hperf
  have hS_card := eulerPreimages_sum_factorization_and_card_bounds P
  by_cases hrad : radical P.index ≤ R
  · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
      hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
    exact lt_of_le_of_lt hle hB_rad
  · have hrad_gt : R < radical P.index := by omega
    have hn17 : 10 ^ 17 ≤ n := by
      by_contra hlt; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
    have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
    have hm_ge : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
    have hT1 := nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P
    rcases hcond with ⟨hα5, hp_lt⟩ | ⟨hα1, hω3⟩
    · have hd_ge : 1575289 ≤ P.index := (hT1.2.1 hα5 hp_lt).2
      by_cases hKd : omega P.index ≤ K_d
      · by_cases hs : P.s ^ b ≤ (P.p ^ P.α) ^ a
        · have hn_lt := (hT1.2.2 K hABC |>.1 a b K_d X_s hα5 hb_pos hab hKd hXs hs).2
          exact lt_of_lt_of_le hn_lt (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hB_niel))
        · by_cases hhalf :
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
              (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
                ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
                 (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                    s₁ ≤ S) ∨
                 (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                    s₂ ≤ S)))
          · have hn_lt := (hT1.2.2 K hABC |>.2.1 K_d S X_S hα5 hKd hXS hhalf).2
            exact lt_of_lt_of_le hn_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hB_niel))
          · by_cases hpair5 : P.α = 5 ∧
                ((∃ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
                    P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
                    s₁ * s₂ ≤ S) ∨
                 (∃ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₂ ∧
                    (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
                    s₀ * s₂ ≤ S))
            · have hn_lt := ((alpha_five_pairwise_nielsen_and_finite_of_abc K_d S).1
                K hABC X_S hXS n hodd hperf P hpair5.1 hKd hpair5.2).2
              exact lt_of_lt_of_le hn_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hB_niel))
            · exfalso
              refine hResC_alpha_ge5 ⟨⟨hα5, hp_lt, hrad_gt, hn17, hω6, hm_ge, hd_ge,
                Or.inr ⟨by omega, ?_, ?_, ?_, ?_⟩⟩, hrad8, hS_card.2.1, hS_card.2.2.1⟩
              · intro sB y hsB hy hB_eq; by_contra hle
                exact hhalf (Or.inl ⟨sB, y, hsB, hy, hB_eq, by omega⟩)
              · intro hα_eq5
                refine ⟨fun s₁ s₂ z₁ z₂ hs₁ hs₂ hz₁ hz₂ hF1 hF2 ↦ ?_,
                  fun s₀ s₂ y₀ z₂ hs₀ hs₂ hy₀ hz₂ hF0 hF2 ↦ ?_⟩
                · by_contra hle; exact hpair5 ⟨hα_eq5, Or.inl ⟨s₁, s₂, z₁, z₂, hs₁, hs₂, hz₁, hz₂, hF1, hF2, by omega⟩⟩
                · by_contra hle; exact hpair5 ⟨hα_eq5, Or.inr ⟨s₀, s₂, y₀, z₂, hs₀, hs₂, hy₀, hz₂, hF0, hF2, by omega⟩⟩
              · intro hα9 sA x hsA hx hA_eq; by_contra hle
                exact hhalf (Or.inr (Or.inl ⟨hα9, sA, x, hsA, hx, hA_eq, by omega⟩))
              · intro hα17 hk3
                refine ⟨fun s₀ y₀ hs₀ hy₀ h0_eq ↦ ?_, fun s₁ z₁ hs₁ hz₁ h1_eq ↦ ?_,
                  fun s₂ z₂ hs₂ hz₂ h2_eq ↦ ?_⟩
                · by_contra hle; exact hhalf (Or.inr (Or.inr ⟨hα17, hk3, Or.inl ⟨s₀, y₀, hs₀, hy₀, h0_eq, by omega⟩⟩))
                · by_contra hle; exact hhalf (Or.inr (Or.inr ⟨hα17, hk3, Or.inr (Or.inl ⟨s₁, z₁, hs₁, hz₁, h1_eq, by omega⟩)⟩))
                · by_contra hle; exact hhalf (Or.inr (Or.inr ⟨hα17, hk3, Or.inr (Or.inr ⟨s₂, z₂, hs₂, hz₂, h2_eq, by omega⟩)⟩))
      · exfalso
        exact hResC_alpha_ge5 ⟨⟨hα5, hp_lt, hrad_gt, hn17, hω6, hm_ge, hd_ge, Or.inl (by omega)⟩,
          hrad8, hS_card.2.1, hS_card.2.2.1⟩
    · have hp_lt : P.p < P.m :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mpr (by omega)
      obtain ⟨q₀, hq₀, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      by_cases hcap3 : IsLockCOmegaThreeCapturedV3 P q₀
      · exfalso
        have hrad_v3 := lock_c_omega_three_captured_v3_explicit_rad_bound
          K hABC M₀ M₉₆ M₄₈₀ hM₀ hM₉₆ hM₄₈₀ n hodd hperf P q₀ hcap3
        exact absurd (le_trans (le_of_lt hrad_v3) hR_v3) hrad
      · have hcap2 : ¬ IsLockCOmegaThreeCapturedV2 P q₀ := fun h2 ↦ hcap3 (Or.inl h2)
        by_cases hsm : omega P.index ≤ K_d ∧ 3 ≤ P.m.factorization q₀ ∧
              eulerGeneratorCofactor P q₀ * P.s ≤ M
        · have hn_lt := (hT1.2.2 K hABC |>.2.2 K_d M V hα1 hsm.1 hV q₀ hq₀ hp_dvd hsm.2.1 hsm.2.2).2
          exact lt_of_lt_of_le hn_lt (le_trans (le_max_right _ _) hB_niel)
        · exfalso
          have hT2 := alpha_one_universal_m0_and_omega_ge_three_radical_bounds
            n hodd hperf P hα1 q₀ hq₀ hp_dvd
          dsimp only at hT2
          have hT3 := alpha_one_cofactor_lte_decomposition_and_small_rigidity
            n hodd hperf P hα1 q₀ hq₀ hp_dvd
          dsimp only at hT3
          have hg_pos : 0 < eulerGeneratorCofactor P q₀ :=
            (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
          have h345 : 345 ≤ radical P.index := (hT2.2.2.2.2.2.1 hω3).1
          have hm₀_3315 : 3315 ≤ nonGeneratorPart P q₀ := hT2.1.2.2.1
          have hd_univ : 10989227 ≤ P.index := hT2.1.2.2.2.2.1
          have he1_T2 : P.m.factorization q₀ = 1 →
              49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index := fun he1 ↦
            ⟨(hT2.2.2.2.1 he1).1, (hT2.2.2.2.1 he1).2.2.1⟩
          have he2_T2 : P.m.factorization q₀ = 2 →
              9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index := fun he2 ↦
            ⟨(hT2.2.2.2.2.1 he2).1, (hT2.2.2.2.2.1 he2).2.2.1⟩
          by_cases hg1 : eulerGeneratorCofactor P q₀ = 1
          · refine hResC_g1 q₀ ⟨⟨hα1, hp_lt, hrad_gt, hω3, h345, hn17, hω6, hm_ge, hq₀, hp_dvd, hg1,
                hm₀_3315, hd_univ, he1_T2, he2_T2, hcap2, ?_⟩, hrad8, hcap3⟩
            intro hKd he3; by_contra hle; exact hsm ⟨hKd, he3, by rw [hg1, one_mul]; omega⟩
          · have hg_gt1 : 1 < eulerGeneratorCofactor P q₀ := by omega
            refine hResC_gt1 q₀ ⟨⟨hα1, hp_lt, hrad_gt, hω3, h345, hn17, hω6, hm_ge, hq₀, hp_dvd, hg_gt1,
                hm₀_3315, (hT2.2.2.1 hg_gt1).1, ?_, ?_, ?_, ?_, hcap2, ?_⟩, hrad8, hcap3⟩
            · intro he1; have h1 := hT2.2.2.2.1 he1; have hobs := hT3.2.1 he1
              exact ⟨h1.1, h1.2.2.2 hg_gt1, hobs.2.1, hobs.2.2⟩
            · intro he2; have h2 := hT2.2.2.2.2.1 he2; exact ⟨h2.1, h2.2.2.2 hg_gt1⟩
            · intro hg3; have h3 := hT3.2.2.2.1 hg3; exact ⟨h3.1, h3.2.1, h3.2.2.2.1⟩
            · intro hg5; have h5 := hT3.2.2.2.2 hg5; exact ⟨h5.1, h5.2.1, h5.2.2.2.1⟩
            · intro hKd he3; by_contra hle; exact hsm ⟨hKd, he3, by omega⟩

/-! ### Volet 0 — Synthèse inconditionnelle maîtresse v6 -/

/-- **[Volet 0 — Thm 1 : Synthèse inconditionnelle maîtresse v6 (0 *abc*, 0 `Poly = 0`)]** :
Agrège l'ensemble des bornes et obstructions **inconditionnelles** prouvées en Lean 4 :
`10^17 ≤ n`, `6 ≤ ω`, `15 ≤ Ω`, `984555 ≤ P.m`, **`(radical n) ^ 8 < n ^ 5`** (`T13c`),
**Hagis–McDaniel cubique complet** & congruences de Kanold `11 ∣ n, 13 ∣ n, 5 ∣ n` (`T13a`),
`1 ≤ |S_p| ≤ P.α` et `P.α = 5 → q ∣ P.s * P.v → ¬ (P.p ^ 3 ∣ q ^ 2 + q + 1)` (`T14a`). -/
theorem odd_perfect_unconditional_master_summary_v6
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 15 ≤ bigOmega n ∧ 984555 ≤ P.m ∧ (radical n) ^ 8 < n ^ 5) ∧
    (∀ q₀ ∈ P.m.primeFactors, P.m.factorization q₀ = 3 →
      (∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1) → False) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 11 = 5) → 11 ∣ n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 13 = 6) → 13 ∣ n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 5 = 2) → 5 ∣ n) ∧
    (1 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α) ∧
    (P.α = 5 → ∀ q : ℕ, q.Prime → q ∣ P.s * P.v → ¬ (P.p ^ 3 ∣ q ^ 2 + q + 1)) := by
  have hv4 := (odd_perfect_unconditional_master_summary_v4 n hodd hperf P).1
  have hS := eulerPreimages_sum_factorization_and_card_bounds P
  refine ⟨⟨hv4.1, hv4.2.1, hv4.2.2.1, hv4.2.2.2.1,
      odd_perfect_radical_pow_eight_lt_pow_five n hodd hperf⟩,
    fun q₀ hq₀ he3 hrest ↦ no_odd_perfect_hagis_mcdaniel_cubic n hodd hperf P q₀ hq₀ he3 hrest,
    eleven_dvd_of_all_m_factorization_mod_eleven_eq_five n hodd hperf P,
    thirteen_dvd_of_all_m_factorization_mod_thirteen_eq_six n hodd hperf P,
    five_dvd_of_all_m_factorization_mod_five_eq_two n hodd hperf P,
    ⟨hS.2.1, hS.2.2.1⟩,
    fun hα5 q hq hq_sv ↦ alpha_five_sigma_p_divisors_not_cube_dvd_phi3 P hα5 hq hq_sv⟩

/-! ### Volet A — Réductions maîtresses v6 sous `EffectiveABC` seul (zéro `Poly = 0`, anti-`IMP-12`) -/

/-- **[Volet A — Thm 2 : Borne explicite v6 sous `EffectiveABC` seul (0 `Poly = 0`)]** :
Si les **6 verrous résiduels v6** (resserrés par Candidat A complet sans hausser `B`,
`IsLockCOmegaThreeCapturedV3`, et `(radical n)^8 < n^5`) sont exclus, alors **tout** nombre
parfait impair vérifie `n < B`. -/
theorem odd_perfect_lt_bound_of_effective_abc_and_locks_v6
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v3 : max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V6 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V6 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V6 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V6 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V6 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V6 R K_d M n P q₀ → False) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
  intro n hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · have hp_lt_m : P.p < P.m := by rwa [hα1, pow_one] at hp_lt
      have hω2_ge : 2 ≤ omega P.index :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt_m
      rcases (by omega : omega P.index = 2 ∨ 3 ≤ omega P.index) with hω2 | hω3
      · have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans (hABC (1 / 24) (by norm_num)).1 hM₀)
        have hR_M₀ : M₀ ^ 9 ≤ R := by
          have h1 : M₀ ^ 9 ≤ 9 ^ 21 * M₀ ^ 17 := by
            calc
              M₀ ^ 9 = 1 * M₀ ^ 9 := (one_mul _).symm
              _ ≤ 9 ^ 21 * M₀ ^ 17 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hM₀_ge1 (by decide))
          exact le_trans h1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR_v3))
        rcases alpha_one_omega_two_radical_bound_or_s1_s2 K hABC M₀ hM₀ n hodd hperf P hα1 hω2 with
          hrad_lt | hsurv
        · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
            hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P (le_trans (le_of_lt hrad_lt) hR_M₀)
          exact lt_of_le_of_lt hle hB_rad
        · exact lt_of_lt_of_le
            (s1_s2_unified_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉ n hodd hperf P hα1 hω2 hsurv)
            hB_s1s2
      · exact lock_c_effective_bound_as6 K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₄₈₀
          X_s X_S V B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₄₈₀ hR_v3 hXs hXS hV hB_rad hB_niel
          n hodd hperf P (hResC_alpha_ge5 n hodd hperf P) (hResC_g1 n hodd hperf P)
          (hResC_gt1 n hodd hperf P) (Or.inr ⟨hα1, hω3⟩)
    · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
      obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
        dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
      exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_A)
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · exact lock_c_effective_bound_as6 K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₄₈₀
        X_s X_S V B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₄₈₀ hR_v3 hXs hXS hV hB_rad hB_niel
        n hodd hperf P (hResC_alpha_ge5 n hodd hperf P) (hResC_g1 n hodd hperf P)
        (hResC_gt1 n hodd hperf P) (Or.inl ⟨hα5, hp_lt⟩)
    · exact lock_b_effective_bound_as6 K hABC a b hb_pos hab R S B₁ B_p B₂ B
        hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_s hB_S hB_rad n hodd hperf P
        (hResB_not3 n hodd hperf P) (hResB_alpha5 n hodd hperf P) (hResB_alpha_ge17 n hodd hperf P)
        hα5 hm_lt

/-- **[Volet A — Thm 3 : Réduction maîtresse v6 sous `EffectiveABC` seul (anti-`IMP-12`, 0 `Poly = 0`)]** :
Sous `EffectiveABCConjectureStmt K` et une **unique** vérification finie `GoalNoOddPerfectBelowStmt B`,
réduit `OddPerfectTarget` aux 6 verrous v6. -/
theorem no_odd_perfect_of_effective_abc_and_locks_v6
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v3 : max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V6 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V6 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V6 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V6 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V6 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V6 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  fun n hodd hperf ↦ hBelow n
    (odd_perfect_lt_bound_of_effective_abc_and_locks_v6 K hABC a b hb_pos hab
      R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ M₄₈₀ X_s X_S V B
      hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₂₃₉ hM₄₈₀ hR_v3 hXs hXS hV
      hB_A hB_s hB_S hB_rad hB_niel hB_s1s2
      hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1 n hodd hperf)
    hodd hperf

/-- **[Volet A — Thm 4 : Variante `NTermABC` v6 (anti-`IMP-12`, 0 `Poly = 0`)]** :
Spécialise `no_odd_perfect_of_effective_abc_and_locks_v6` via `effective_abc_of_nterm_abc`. -/
theorem no_odd_perfect_of_nterm_abc_and_locks_v6
    (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K 3 (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K 3 (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K 3 (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K 3 (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K 3 (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₂₃₉ : K 3 (1 / 239) < (M₂₃₉ : ℝ))
    (hM₄₈₀ : max (K 3 (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v3 : max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hXs : K 3 (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K 3 (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K 3 (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K 3 (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K 3 (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K 3 (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V6 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V6 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V6 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V6 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V6 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V6 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  no_odd_perfect_of_effective_abc_and_locks_v6 (K 3) (effective_abc_of_nterm_abc K hNT)
    a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₂₃₉ hM₄₈₀ hR_v3 hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1

/-- **[Volet A — Thm 5 : Majoration uniforme et finitude v6 sous Baker (0 `Poly = 0`)]** :
Sous `BakerExplicitABCStmt`, si les 6 verrous v6 sont exclus au-delà d'un seuil `R₀` quelconque,
il existe une borne uniforme `B` et l'ensemble des nombres parfaits impairs est fini. -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v6
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d S M : ℕ)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V6 a b R₀ S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V6 a b R₀ S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V6 a b R₀ S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V6 a b R₀ K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V6 R₀ K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V6 R₀ K_d M n P q₀ → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨K, hABC⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239))
  obtain ⟨M₄₈₀, hM₄₈₀⟩ := exists_nat_gt (max (K (1 / 480)) 1)
  set R : ℕ := max R₀ (max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745))
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR_v3 : max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R := le_max_right _ _
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  obtain ⟨X_s, hXs₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b))
  obtain ⟨X_S, hXS₀⟩ :=
    exists_nat_gt ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25)
  obtain ⟨V, hV₀⟩ := exists_nat_gt (K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39)
  obtain ⟨B_A, hB_A₀⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B_s, hB_s₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b))
  obtain ⟨B_S, hB_S₀⟩ :=
    exists_nat_gt (((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3)
  set B_rad : ℕ := max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1
  set B_niel : ℕ := max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
    (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V)))
  set B_s1s2 : ℕ := 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13
  set B : ℕ := max (max (max B_A B_s) (max B_S B_rad)) (max B_niel B_s1s2)
  have hBA_le : B_A ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBs_le : B_s ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBS_le : B_S ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hbound := odd_perfect_lt_bound_of_effective_abc_and_locks_v6 K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ M₄₈₀ X_s X_S V B
    (le_max_right _ _) (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _) (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    hM₀ hM₉₆.le hM₂₃₉ hM₄₈₀.le hR_v3 hXs₀.le hXS₀.le hV₀.le
    (le_trans hB_A₀.le (by exact_mod_cast hBA_le))
    (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
    (le_trans hB_S₀.le (by exact_mod_cast hBS_le))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
    (fun n ho hp P h ↦ hResB_not3 n ho hp P ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
      lt_of_le_of_lt hR₀_le h.1.2.2.2.2.1, h.1.2.2.2.2.2⟩, h.2⟩)
    (fun n ho hp P h ↦ hResB_alpha5 n ho hp P ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1,
      h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, lt_of_le_of_lt hR₀_le h.1.2.2.2.2.2.2.2.1,
      h.1.2.2.2.2.2.2.2.2⟩, h.2⟩)
    (fun n ho hp P h ↦ hResB_alpha_ge17 n ho hp P ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
      h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt hR₀_le h.1.2.2.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.2.2⟩, h.2⟩)
    (fun n ho hp P h ↦ hResC_alpha_ge5 n ho hp P ⟨⟨h.1.1, h.1.2.1, lt_of_le_of_lt hR₀_le h.1.2.2.1,
      h.1.2.2.2⟩, h.2⟩)
    (fun n ho hp P q₀ h ↦ hResC_g1 n ho hp P q₀ ⟨⟨h.1.1, h.1.2.1, lt_of_le_of_lt hR₀_le h.1.2.2.1,
      h.1.2.2.2⟩, h.2⟩)
    (fun n ho hp P q₀ h ↦ hResC_gt1 n ho hp P q₀ ⟨⟨h.1.1, h.1.2.1, lt_of_le_of_lt hR₀_le h.1.2.2.1,
      h.1.2.2.2⟩, h.2⟩)
  exact ⟨⟨B, hbound⟩, (Set.finite_lt_nat B).subset fun n ⟨ho, hp⟩ ↦ hbound n ho hp⟩

/-! ### Volet B — Assemblage maître v6 sous `JointRadicalBoundStmt` SEUL (6 → 5 verrous résiduels !) -/

/-- **[Volet B — Thm 6 : Assemblage maître v6 sous `JointRadicalBoundStmt` SEUL & `5` verrous résiduels]** :
Sous l'**UNIQUE** hypothèse `hJ : JointRadicalBoundStmt` (sans `(K, hABC)` séparé, via `B1`),
il existe :
- `Poly_3A : ∀ k, MvPolynomial (Fin (k + 1)) ℚ` (**Percée 3A**, `5 ≤ P.α ∧ k ≤ K_d`),
- `Poly_3D : ∀ r, MvPolynomial (Fin (r + 1)) ℚ` (**Percée 3D**, `5 ≤ P.α ∧ (P.α = 5 ∨ |S_p| ≤ K_p)`),
- `Poly_plane : MvPolynomial (Fin 2) ℚ` (**courbe plane `drop_q0`**, `ω(d) = 3 ∧ q₀ < q_max`),
- `Poly_3Ep : ∀ k, MvPolynomial (Fin k) ℚ` (**Percée 3E+ & bonus `e₀ = 2`** unifiés en `mixedEq2EvalPoint`),
- et une borne uniforme `B : ℕ`,
tels que si les **5 verrous résiduels Volet B** (où **`hResB_alpha5_J` est 100 % ÉLIMINÉ**,
`hResB_not3_J` et `hResB_alpha_ge17_J` gagnent `K_p < |S_p|`, `hResC_alpha_ge5_J` gagne
`P.α = 5 → P.p ^ 8 ≤ P.m` et `|S_p| ≤ K_p → (P.p ^ P.α) ^ 8 ≤ P.m ^ 5`, et `hResC_g1_J` /
`hResC_gt1_J` voient le plafond abaissé à **`e₀ ≤ 2`** + coupes `e₀ = 2` + `q₀ = q_max` à `ω(d) = 3`)
sont exclus, alors tout nombre parfait impair échappant aux hypersurfaces propres vérifie `n < B`. -/
theorem odd_perfect_bounded_of_joint_radical_and_five_locks_v6
    (hJ : JointRadicalBoundStmt)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d K_p S M : ℕ)
    (hResB_not3_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBNot3V6 a b R₀ S n P → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
    (hResB_alpha_ge17_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBAlphaGe17V6 a b R₀ S n P → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
    (hResC_alpha_ge5_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      5 ≤ P.α → P.p ^ P.α < P.m → R₀ < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m → 1575289 ≤ P.index →
      K_d < omega P.index →
      (P.α = 5 → P.p ^ 8 ≤ P.m) →
      ((eulerPreimages P).card ≤ K_p → (P.p ^ P.α) ^ 8 ≤ P.m ^ 5) → False)
    (hResC_g1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3G1V6 R₀ K_d M n P q₀ →
      (omega P.index = 3 → ∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      (omega P.index ≤ K_d → P.m.factorization q₀ ≤ 2) →
      (omega P.index ≤ K_d → P.m.factorization q₀ = 2 →
        ∀ q ∈ P.index.primeFactors, q ≠ q₀ →
          q ≤ q₀ ∧ ¬ (q₀ ∣ σ 1 (q ^ (2 * P.m.factorization q)))) → False)
    (hResC_gt1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3GGt1V6 R₀ K_d M n P q₀ →
      (omega P.index = 3 → ∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      (omega P.index ≤ K_d → P.m.factorization q₀ ≤ 2) →
      (omega P.index ≤ K_d → P.m.factorization q₀ = 2 →
        ∀ q ∈ P.index.primeFactors, q ≠ q₀ → 2 ≤ P.m.factorization q →
          q ≤ q₀ ∧ ¬ (q₀ ∣ σ 1 (q ^ (2 * P.m.factorization q)))) → False) :
    ∃ (Poly_3A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_3D : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ)
      (Poly_plane : MvPolynomial (Fin 2) ℚ)
      (Poly_3Ep : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (B : ℕ),
      (∀ k, Poly_3A k ≠ 0) ∧ (∀ r, Poly_3D r ≠ 0) ∧ Poly_plane ≠ 0 ∧ (∀ k, Poly_3Ep k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ),
          Function.Injective q →
          Finset.image q Finset.univ = P.index.primeFactors →
          (5 ≤ P.α → k ≤ K_d →
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly_3A k) ≠ 0) →
          (5 ≤ P.α → (P.α = 5 ∨ (eulerPreimages P).card ≤ K_p) →
            MvPolynomial.aeval (eulerPreimagesPoint P) (Poly_3D (eulerPreimages P).card) ≠ 0) →
          (P.α = 1 → ∀ (hk3 : k = 3) (i₀ : Fin 3),
            P.p ∣ σ 1 ((q (Fin.cast hk3.symm i₀)) ^ (2 * P.m.factorization (q (Fin.cast hk3.symm i₀)))) →
            MvPolynomial.aeval
              (fun j : Fin 2 ↦ (1 : ℚ) / ((q (Fin.cast hk3.symm (i₀.succAbove j)) : ℚ) ^
                (2 * P.m.factorization (q (Fin.cast hk3.symm (i₀.succAbove j))) + 1)))
              Poly_plane ≠ 0) →
          (P.α = 1 → k ≤ K_d → ∀ (i₀ : Fin k),
            P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
            MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_3Ep k) ≠ 0) →
          n < B := by
  classical
  -- `B1` : dériver `EffectiveABCConjectureStmt K` depuis `hJ` seul
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  -- Percée 3A (`5 ≤ α ∧ k ≤ K_d`)
  obtain ⟨Poly_3A, B_3A, hP3A_ne, h3A⟩ := lock_c_alpha_ge_five_bounded_omega_d_bound hJ K_d
  -- Percée 3D (`5 ≤ α ∧ |S_p| ≤ max K_p 5`, couvrant 100 % `P.α = 5` ET `|S_p| ≤ K_p`)
  obtain ⟨Poly_3D, B_3D_B, B_3D_C1, hP3D_ne, h3D⟩ :=
    lock_b_alpha_ge_five_bounded_preimages_joint_radical_bound hJ (max K_p 5)
  set B_3D : ℕ := max B_3D_B B_3D_C1
  -- Courbe plane `drop_q0` (`Fin 2`, `ω(d) = 3 ∧ q₀ < q_max`)
  obtain ⟨Poly_plane, _, B_plane, hPplane_ne, hplane⟩ :=
    lock_c_omega_three_non_max_plane_curve_of_joint_radical hJ
  -- Percée 3E+ & bonus `e₀ = 2` (unifiés en `Poly_3Ep k = P_3E * P_e2_all * P_e2_g1 ≠ 0`)
  let P_3E : ∀ k : ℕ, MvPolynomial (Fin k) ℚ := fun k ↦
    (lock_c_any_k_e0_ge_three_of_joint_radical hJ k).choose
  let B_3E_fn : ℕ → ℕ := fun k ↦
    (lock_c_any_k_e0_ge_three_of_joint_radical hJ k).choose_spec.choose_spec.choose
  have h3E_spec : ∀ k, P_3E k ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        3 ≤ P.m.factorization (q i₀) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_3E k) ≠ 0 → n < B_3E_fn k := fun k ↦
    let h := (lock_c_any_k_e0_ge_three_of_joint_radical hJ k).choose_spec.choose_spec.choose_spec
    ⟨h.1, fun n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he3 hne ↦
      (h.2.2 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he3 hne).2.2.2⟩
  let P_e2_all : ∀ k : ℕ, MvPolynomial (Fin k) ℚ := fun k ↦
    (lock_c_any_k_e0_two_sigma_or_gt_ge_two_of_joint_radical hJ k).choose
  let B_e2_all_fn : ℕ → ℕ := fun k ↦
    (lock_c_any_k_e0_two_sigma_or_gt_ge_two_of_joint_radical hJ k).choose_spec.choose_spec.choose
  have he2_all_spec : ∀ k, P_e2_all k ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 2 →
        (∃ j : Fin k, j ≠ i₀ ∧ 2 ≤ P.m.factorization (q j) ∧
          (q i₀ < q j ∨ q i₀ ∣ σ 1 ((q j) ^ (2 * P.m.factorization (q j))))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_e2_all k) ≠ 0 → n < B_e2_all_fn k := fun k ↦
    let h := (lock_c_any_k_e0_two_sigma_or_gt_ge_two_of_joint_radical hJ k).choose_spec.choose_spec.choose_spec
    ⟨h.1, fun n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he2 hex hne ↦
      (h.2.2 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he2 hex hne).2⟩
  let P_e2_g1 : ∀ k : ℕ, MvPolynomial (Fin k) ℚ := fun k ↦
    (lock_c_any_k_e0_two_g1_non_max_or_sigma_of_joint_radical hJ k).choose
  let B_e2_g1_fn : ℕ → ℕ := fun k ↦
    (lock_c_any_k_e0_two_g1_non_max_or_sigma_of_joint_radical hJ k).choose_spec.choose_spec.choose
  have he2_g1_spec : ∀ k, P_e2_g1 k ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 2 →
        eulerGeneratorCofactor P (q i₀) = 1 →
        (∃ j : Fin k, j ≠ i₀ ∧ (q i₀ < q j ∨ q i₀ ∣ σ 1 ((q j) ^ (2 * P.m.factorization (q j))))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_e2_g1 k) ≠ 0 → n < B_e2_g1_fn k := fun k ↦
    let h := (lock_c_any_k_e0_two_g1_non_max_or_sigma_of_joint_radical hJ k).choose_spec.choose_spec.choose_spec
    ⟨h.1, fun n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he2 hg1 hex hne ↦
      (h.2.2 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he2 hg1 hex hne).2⟩
  let Poly_3Ep : ∀ k : ℕ, MvPolynomial (Fin k) ℚ := fun k ↦ P_3E k * P_e2_all k * P_e2_g1 k
  have hP3Ep_ne : ∀ k, Poly_3Ep k ≠ 0 := fun k ↦
    mul_ne_zero (mul_ne_zero (h3E_spec k).1 (he2_all_spec k).1) (he2_g1_spec k).1
  set B_3Ep : ℕ :=
    max ((Finset.range (K_d + 1)).sup B_3E_fn)
      (max ((Finset.range (K_d + 1)).sup B_e2_all_fn) ((Finset.range (K_d + 1)).sup B_e2_g1_fn))
  -- Paramètres Volet A pour `EffectiveABC`
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239))
  obtain ⟨M₄₈₀, hM₄₈₀⟩ := exists_nat_gt (max (K (1 / 480)) 1)
  set R : ℕ := max R₀ (max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745))
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR_v3 : max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R := le_max_right _ _
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  obtain ⟨X_s, hXs₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b))
  obtain ⟨X_S, hXS₀⟩ :=
    exists_nat_gt ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25)
  obtain ⟨V, hV₀⟩ := exists_nat_gt (K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39)
  obtain ⟨B_A, hB_A₀⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B_s, hB_s₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b))
  obtain ⟨B_S, hB_S₀⟩ :=
    exists_nat_gt (((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3)
  set B_rad : ℕ := max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1
  set B_niel : ℕ := max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
    (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V)))
  set B_s1s2 : ℕ := 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13
  set B_volA : ℕ := max (max (max B_A B_s) (max B_S B_rad)) (max B_niel B_s1s2)
  set B : ℕ := max B_volA (max (max B_3A B_3D) (max B_plane B_3Ep))
  have hB_volA_le : B_volA ≤ B := le_max_left _ _
  have hB_3A_le : B_3A ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hB_3D_le : B_3D ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hB_plane_le : B_plane ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hB_3Ep_le : B_3Ep ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Poly_3A, Poly_3D, Poly_plane, Poly_3Ep, B, hP3A_ne, hP3D_ne, hPplane_ne, hP3Ep_ne,
    fun n hodd hperf P k q hq_inj hq_img hne_3A hne_3D hne_plane hne_3Ep ↦ ?_⟩
  have hω_eq : omega P.index = k := by
    unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  by_cases hlt : n < B
  · exact hlt
  · exfalso
    have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans (hABC (1 / 24) (by norm_num)).1 hM₀)
    have hR_M₀ : M₀ ^ 9 ≤ R := by
      have h1 : M₀ ^ 9 ≤ 9 ^ 21 * M₀ ^ 17 := by
        calc
          M₀ ^ 9 = 1 * M₀ ^ 9 := (one_mul _).symm
          _ ≤ 9 ^ 21 * M₀ ^ 17 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hM₀_ge1 (by decide))
      exact le_trans h1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR_v3))
    have hBA_le : B_A ≤ B_volA := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hBs_le : B_s ≤ B_volA := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hBS_le : B_S ≤ B_volA := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hB_rad_lt : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B_volA :=
      lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hB_niel_le : B_niel ≤ B_volA := le_trans (le_max_left _ _) (le_max_right _ _)
    have hB_s1s2_le : B_s1s2 ≤ B_volA := le_trans (le_max_right _ _) (le_max_right _ _)
    have hB₁_lt : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ) :=
      lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1)
    have hBp_lt : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ) :=
      lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1)
    have hB₂_lt : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ) :=
      lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1)
    rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
    · -- `P.α = 1`
      rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
      · have hp_lt_m : P.p < P.m := by rwa [hα1, pow_one] at hp_lt
        have hω2_ge : 2 ≤ omega P.index :=
          (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt_m
        rcases (by omega : omega P.index = 2 ∨ 3 ≤ omega P.index) with hω2 | hω3
        · rcases alpha_one_omega_two_radical_bound_or_s1_s2 K hABC M₀ hM₀ n hodd hperf P hα1 hω2 with
            hrad_lt | hsurv
          · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
              (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt n hodd hperf P
              (le_trans (le_of_lt hrad_lt) hR_M₀)
            exact hlt (lt_of_lt_of_le (lt_of_le_of_lt hle hB_rad_lt) hB_volA_le)
          · have hn1 := s1_s2_unified_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉ n hodd hperf P hα1 hω2 hsurv
            exact hlt (lt_of_lt_of_le (lt_of_lt_of_le hn1 hB_s1s2_le) hB_volA_le)
        · -- `P.α = 1 ∧ 3 ≤ ω(d)` : déléguer à `lock_c_effective_bound_as6` + couper par `Poly_plane` & `Poly_3Ep`
          have hvolA_lt : n < B_volA := lock_c_effective_bound_as6 K hABC a b hb_pos hab R K_d S M
            B₁ B_p B₂ M₀ M₉₆ M₄₈₀ X_s X_S V B_volA (le_max_right _ _) hB₁_lt hBp_lt
            (le_max_right _ _) hB₂_lt hM₀ hM₉₆.le hM₄₈₀.le hR_v3 hXs₀.le hXS₀.le hV₀.le
            hB_rad_lt hB_niel_le n hodd hperf P
            (fun hC1 ↦ by have := hC1.1.1; omega)
            (fun q₀ hG1 ↦ by
              have hq₀_m : q₀ ∈ P.m.primeFactors := hG1.1.2.2.2.2.2.2.2.2.1
              have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hG1.1.2.2.2.2.2.2.2.2.2.1
              have hg1 : eulerGeneratorCofactor P q₀ = 1 := hG1.1.2.2.2.2.2.2.2.2.2.2.1
              have hq₀_d : q₀ ∈ P.index.primeFactors := by
                have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
                exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd,
                  (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩
              obtain ⟨i₀, -, hi₀_eq⟩ := Finset.mem_image.mp (hq_img.symm ▸ hq₀_d)
              have hmax3 : omega P.index = 3 → ∀ r ∈ P.index.primeFactors, r ≤ q₀ := by
                intro hω3_eq r hr; by_contra hgt
                have hk3 : k = 3 := hω_eq.symm.trans hω3_eq
                let q3 : Fin 3 → ℕ := fun i ↦ q (Fin.cast hk3.symm i)
                have hq3_inj : Function.Injective q3 := fun x y hxy ↦ (Fin.cast_injective hk3.symm) (hq_inj hxy)
                have hq3_img : Finset.image q3 Finset.univ = P.index.primeFactors := by
                  rw [← hq_img]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, q3]
                  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk3.symm i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk3 i, by simpa using hi⟩⟩
                let i₀' : Fin 3 := Fin.cast hk3 i₀
                have hi₀'_eq : q3 i₀' = q₀ := by dsimp only [q3, i₀']; simpa using hi₀_eq
                obtain ⟨j_gt, -, hj_eq⟩ := Finset.mem_image.mp (hq3_img.symm ▸ hr)
                have hn_pl := (hplane n hodd hperf P q3 i₀' hα1 hq3_inj hq3_img
                  (by dsimp only; rwa [hi₀'_eq]) ⟨j_gt, by omega⟩
                  (hne_plane hα1 hk3 i₀'
                    (by change P.p ∣ σ 1 (q3 i₀' ^ (2 * P.m.factorization (q3 i₀'))); rwa [hi₀'_eq]))).2
                exact hlt (lt_of_lt_of_le hn_pl hB_plane_le)
              have hne_split : k ≤ K_d →
                  MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_3E k) ≠ 0 ∧
                  MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_e2_all k) ≠ 0 ∧
                  MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_e2_g1 k) ≠ 0 := by
                intro hk_le
                have hne_all := hne_3Ep hα1 hk_le i₀ (hi₀_eq.symm ▸ hp_dvd)
                dsimp only [Poly_3Ep] at hne_all
                rw [map_mul, map_mul] at hne_all
                have h12 := mul_ne_zero_iff.mp hne_all
                have h1 := mul_ne_zero_iff.mp h12.1
                exact ⟨h1.1, h1.2, h12.2⟩
              have he0_le2 : omega P.index ≤ K_d → P.m.factorization q₀ ≤ 2 := by
                intro hKd; by_contra h3
                have hk_le : k ≤ K_d := hω_eq ▸ hKd
                have hn3E := (h3E_spec k).2 n hodd hperf P q i₀ hα1 hq_inj hq_img
                  (hi₀_eq.symm ▸ hp_dvd) (by rw [hi₀_eq]; omega) (hne_split hk_le).1
                have hle_B : B_3E_fn k ≤ B_3Ep :=
                  le_trans (Finset.le_sup (f := B_3E_fn) (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
                exact hlt (lt_of_lt_of_le (lt_of_lt_of_le hn3E hle_B) hB_3Ep_le)
              have he2_cut : omega P.index ≤ K_d → P.m.factorization q₀ = 2 →
                  ∀ r ∈ P.index.primeFactors, r ≠ q₀ →
                    r ≤ q₀ ∧ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))) := by
                intro hKd he2 r hr hr_ne
                have hk_le : k ≤ K_d := hω_eq ▸ hKd
                obtain ⟨j, -, hj_eq⟩ := Finset.mem_image.mp (hq_img.symm ▸ hr)
                have hj_ne : j ≠ i₀ := fun heq ↦ hr_ne (hj_eq.symm.trans (by rw [heq, hi₀_eq]))
                by_contra hbad
                have hcond : q i₀ < q j ∨ q i₀ ∣ σ 1 ((q j) ^ (2 * P.m.factorization (q j))) := by
                  rw [hi₀_eq, hj_eq]; by_cases hlt_r : q₀ < r
                  · exact Or.inl hlt_r
                  · right; by_contra hnd; exact hbad ⟨by omega, hnd⟩
                have hn_e2 := (he2_g1_spec k).2 n hodd hperf P q i₀ hα1 hq_inj hq_img
                  (hi₀_eq.symm ▸ hp_dvd) (by rw [hi₀_eq]; exact he2) (by rw [hi₀_eq]; exact hg1)
                  ⟨j, hj_ne, hcond⟩ (hne_split hk_le).2.2
                have hle_B : B_e2_g1_fn k ≤ B_3Ep :=
                  le_trans (Finset.le_sup (f := B_e2_g1_fn) (Finset.mem_range.mpr (by omega)))
                    (le_trans (le_max_right _ _) (le_max_right _ _))
                exact hlt (lt_of_lt_of_le (lt_of_lt_of_le hn_e2 hle_B) hB_3Ep_le)
              exact hResC_g1_J n hodd hperf P q₀
                ⟨⟨hG1.1.1, hG1.1.2.1, lt_of_le_of_lt hR₀_le hG1.1.2.2.1, hG1.1.2.2.2⟩, hG1.2⟩
                hmax3 he0_le2 he2_cut)
            (fun q₀ hGt1 ↦ by
              have hq₀_m : q₀ ∈ P.m.primeFactors := hGt1.1.2.2.2.2.2.2.2.2.1
              have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hGt1.1.2.2.2.2.2.2.2.2.2.1
              have hq₀_d : q₀ ∈ P.index.primeFactors := by
                have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
                exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd,
                  (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩
              obtain ⟨i₀, -, hi₀_eq⟩ := Finset.mem_image.mp (hq_img.symm ▸ hq₀_d)
              have hmax3 : omega P.index = 3 → ∀ r ∈ P.index.primeFactors, r ≤ q₀ := by
                intro hω3_eq r hr; by_contra hgt
                have hk3 : k = 3 := hω_eq.symm.trans hω3_eq
                let q3 : Fin 3 → ℕ := fun i ↦ q (Fin.cast hk3.symm i)
                have hq3_inj : Function.Injective q3 := fun x y hxy ↦ (Fin.cast_injective hk3.symm) (hq_inj hxy)
                have hq3_img : Finset.image q3 Finset.univ = P.index.primeFactors := by
                  rw [← hq_img]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, q3]
                  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk3.symm i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk3 i, by simpa using hi⟩⟩
                let i₀' : Fin 3 := Fin.cast hk3 i₀
                have hi₀'_eq : q3 i₀' = q₀ := by dsimp only [q3, i₀']; simpa using hi₀_eq
                obtain ⟨j_gt, -, hj_eq⟩ := Finset.mem_image.mp (hq3_img.symm ▸ hr)
                have hn_pl := (hplane n hodd hperf P q3 i₀' hα1 hq3_inj hq3_img
                  (by dsimp only; rwa [hi₀'_eq]) ⟨j_gt, by omega⟩
                  (hne_plane hα1 hk3 i₀'
                    (by change P.p ∣ σ 1 (q3 i₀' ^ (2 * P.m.factorization (q3 i₀'))); rwa [hi₀'_eq]))).2
                exact hlt (lt_of_lt_of_le hn_pl hB_plane_le)
              have hne_split : k ≤ K_d →
                  MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_3E k) ≠ 0 ∧
                  MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_e2_all k) ≠ 0 ∧
                  MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P_e2_g1 k) ≠ 0 := by
                intro hk_le
                have hne_all := hne_3Ep hα1 hk_le i₀ (hi₀_eq.symm ▸ hp_dvd)
                dsimp only [Poly_3Ep] at hne_all
                rw [map_mul, map_mul] at hne_all
                have h12 := mul_ne_zero_iff.mp hne_all
                have h1 := mul_ne_zero_iff.mp h12.1
                exact ⟨h1.1, h1.2, h12.2⟩
              have he0_le2 : omega P.index ≤ K_d → P.m.factorization q₀ ≤ 2 := by
                intro hKd; by_contra h3
                have hk_le : k ≤ K_d := hω_eq ▸ hKd
                have hn3E := (h3E_spec k).2 n hodd hperf P q i₀ hα1 hq_inj hq_img
                  (hi₀_eq.symm ▸ hp_dvd) (by rw [hi₀_eq]; omega) (hne_split hk_le).1
                have hle_B : B_3E_fn k ≤ B_3Ep :=
                  le_trans (Finset.le_sup (f := B_3E_fn) (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
                exact hlt (lt_of_lt_of_le (lt_of_lt_of_le hn3E hle_B) hB_3Ep_le)
              have he2_cut : omega P.index ≤ K_d → P.m.factorization q₀ = 2 →
                  ∀ r ∈ P.index.primeFactors, r ≠ q₀ → 2 ≤ P.m.factorization r →
                    r ≤ q₀ ∧ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))) := by
                intro hKd he2 r hr hr_ne her2
                have hk_le : k ≤ K_d := hω_eq ▸ hKd
                obtain ⟨j, -, hj_eq⟩ := Finset.mem_image.mp (hq_img.symm ▸ hr)
                have hj_ne : j ≠ i₀ := fun heq ↦ hr_ne (hj_eq.symm.trans (by rw [heq, hi₀_eq]))
                by_contra hbad
                have hcond : q i₀ < q j ∨ q i₀ ∣ σ 1 ((q j) ^ (2 * P.m.factorization (q j))) := by
                  rw [hi₀_eq, hj_eq]; by_cases hlt_r : q₀ < r
                  · exact Or.inl hlt_r
                  · right; by_contra hnd; exact hbad ⟨by omega, hnd⟩
                have hn_e2 := (he2_all_spec k).2 n hodd hperf P q i₀ hα1 hq_inj hq_img
                  (hi₀_eq.symm ▸ hp_dvd) (by rw [hi₀_eq]; exact he2)
                  ⟨j, hj_ne, by rw [hj_eq]; exact her2, hcond⟩ (hne_split hk_le).2.1
                have hle_B : B_e2_all_fn k ≤ B_3Ep :=
                  le_trans (Finset.le_sup (f := B_e2_all_fn) (Finset.mem_range.mpr (by omega)))
                    (le_trans (le_max_left _ _) (le_max_right _ _))
                exact hlt (lt_of_lt_of_le (lt_of_lt_of_le hn_e2 hle_B) hB_3Ep_le)
              exact hResC_gt1_J n hodd hperf P q₀
                ⟨⟨hGt1.1.1, hGt1.1.2.1, lt_of_le_of_lt hR₀_le hGt1.1.2.2.1, hGt1.1.2.2.2⟩, hGt1.2⟩
                hmax3 he0_le2 he2_cut)
            (Or.inr ⟨hα1, hω3⟩)
          exact hlt (lt_of_lt_of_le hvolA_lt hB_volA_le)
      · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
        obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
          dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
        have hn1 : n < B_volA :=
          Nat.cast_lt.mp (lt_of_lt_of_le hn_lt (le_trans hB_A₀.le (by exact_mod_cast hBA_le)))
        exact hlt (lt_of_lt_of_le hn1 hB_volA_le)
    · -- `5 ≤ P.α` : d'abord Percée 3A (`k ≤ K_d`) clôt immédiatement !
      by_cases hk_le : k ≤ K_d
      · have hn3A := h3A n hodd hperf P k q hα5 hk_le hq_inj hq_img (hne_3A hα5 hk_le)
        exact hlt (lt_of_lt_of_le hn3A hB_3A_le)
      · have hKd_lt : K_d < omega P.index := by omega
        rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
        · -- `5 ≤ P.α ∧ P.p ^ P.α < P.m` : Percée 3D coupe `P.α = 5 → P.p^8 ≤ P.m` & `|S_p| ≤ K_p → (p^α)^8 ≤ m^5` !
          by_cases hrad : radical P.index ≤ R
          · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
              (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt n hodd hperf P hrad
            exact hlt (lt_of_lt_of_le (lt_of_le_of_lt hle hB_rad_lt) hB_volA_le)
          · have hn17 : 10 ^ 17 ≤ n := by
              by_contra h; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
            have hT1 := nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P
            have hp8_if_5 : P.α = 5 → P.p ^ 8 ≤ P.m := by
              intro hα5_eq; by_contra hm8
              have hcard5 : (eulerPreimages P).card ≤ max K_p 5 := by
                have := (eulerPreimages_sum_factorization_and_card_bounds P).2.2.1
                exact le_trans (by omega : (eulerPreimages P).card ≤ 5) (le_max_right _ _)
              have hm5_lt : P.m ^ 5 < (P.p ^ P.α) ^ 8 := by
                have hpow5 : P.m ^ 5 < (P.p ^ 8) ^ 5 := Nat.pow_lt_pow_left (by omega) (by decide)
                rw [hα5_eq]; simpa only [← pow_mul, show 8 * 5 = 5 * 8 by decide] using hpow5
              have hn3D := (h3D n hodd hperf P hα5 hcard5 (hne_3D hα5 (Or.inl hα5_eq))).2 hm5_lt
              exact hlt (lt_of_lt_of_le (lt_of_lt_of_le hn3D (le_max_right _ _)) hB_3D_le)
            have hp85_if_Kp : (eulerPreimages P).card ≤ K_p → (P.p ^ P.α) ^ 8 ≤ P.m ^ 5 := by
              intro hcardKp; by_contra hm5
              have hn3D := (h3D n hodd hperf P hα5 (le_trans hcardKp (le_max_left _ _))
                (hne_3D hα5 (Or.inr hcardKp))).2 (by omega)
              exact hlt (lt_of_lt_of_le (lt_of_lt_of_le hn3D (le_max_right _ _)) hB_3D_le)
            exact hResC_alpha_ge5_J n hodd hperf P hα5 hp_lt (lt_of_le_of_lt hR₀_le (by omega))
              hn17 (kuhnel_omega_ge_six n hodd hperf) (m_ge_984555 n hodd hperf P)
              (hT1.2.1 hα5 hp_lt).2 hKd_lt hp8_if_5 hp85_if_Kp
        · -- `5 ≤ P.α ∧ P.m < P.p ^ P.α` : Percée 3D ÉLIMINE 100 % `P.α = 5` ET impose `K_p < |S_p|` !
          by_cases hSp_le : P.α = 5 ∨ (eulerPreimages P).card ≤ K_p
          · have hcard_max : (eulerPreimages P).card ≤ max K_p 5 := by
              rcases hSp_le with hα5_eq | hKp
              · have := (eulerPreimages_sum_factorization_and_card_bounds P).2.2.1
                exact le_trans (by omega : (eulerPreimages P).card ≤ 5) (le_max_right _ _)
              · exact le_trans hKp (le_max_left _ _)
            have hn3D := (h3D n hodd hperf P hα5 hcard_max (hne_3D hα5 hSp_le)).1 hm_lt
            exact hlt (lt_of_lt_of_le (lt_of_lt_of_le hn3D (le_max_left _ _)) hB_3D_le)
          · have hα_ne5 : P.α ≠ 5 := fun h ↦ hSp_le (Or.inl h)
            have hKp_lt : K_p < (eulerPreimages P).card := by
              by_contra hle; exact hSp_le (Or.inr (by omega))
            have hnB : n < B_volA := lock_b_effective_bound_as6 K hABC a b hb_pos hab R S B₁ B_p B₂ B_volA
              (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt
              (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
              (le_trans hB_S₀.le (by exact_mod_cast hBS_le)) hB_rad_lt n hodd hperf P
              (fun h ↦ hResB_not3_J n hodd hperf P ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
                lt_of_le_of_lt hR₀_le h.1.2.2.2.2.1, h.1.2.2.2.2.2⟩, h.2⟩ hKd_lt hKp_lt)
              (fun h ↦ hα_ne5 h.1.1)
              (fun h ↦ hResB_alpha_ge17_J n hodd hperf P ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
                h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.1,
                lt_of_le_of_lt hR₀_le h.1.2.2.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.2.2⟩, h.2⟩ hKd_lt hKp_lt)
              hα5 hm_lt
            exact hlt (lt_of_lt_of_le hnB hB_volA_le)

/-! ### Volet C — Finitude globale unifiée v6 (4 variantes *abc*, 0 `Poly = 0`) & Filtre anti-*spoof* -/

/-- **[Volet C — Thm 7 : Finitude globale unifiée v6 sous les 4 variantes *abc* (zéro `Poly = 0`)]** :
Étend strictement `CapturedV5` en ajoutant :
- **Candidat A** (`LockBAlphaFiveJointRadical`) : `P.α = 5 ∧ P.m < P.p ^ 5` avec
  `∃ q ∈ S_p, 3 ≤ v_p(σ(q^(2e))) ∨ (v_p = 2 ∧ 4 ≤ e)` ;
- **`T13b` Volet A** (`LockCEoThreeFourTight`) : `IsLockCOmegaThreeCapturedV3` + `e₀ = 4` Cas A (`k ≤ 5`). -/
theorem global_captured_odd_perfect_finite_v6_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (D M M₂ Q₁ Q R K_d S : ℕ) (S_p : Finset ℕ) :
    let CapturedV6 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        -- (1) Toute la strate `CapturedV5` (v4 + Lot 1 + Lot 2 `T12`)
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (3 ∣ (P.α + 1) / 2 ∧ P.s ≤ S) ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
            (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
              ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
               (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                  s₁ ≤ S) ∨
               (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                  s₂ ≤ S))))) ∨
        (P.α = 1 ∧ omega P.index = 2) ∨
        (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
        (P.α = 1 ∧ 2 ≤ omega P.index ∧ omega P.index ≤ K_d ∧
          ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            eulerGeneratorCofactor P q₀ ∣ 2 * P.m.factorization q₀ + 1 ∧
            (∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧
            omega P.index + 4 ≤ 2 * P.m.factorization q₀) ∨
        (P.α = 1 ∧ omega P.index ≤ K_d ∧
          ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            3 ≤ P.m.factorization q₀ ∧ eulerGeneratorCofactor P q₀ * P.s ≤ M) ∨
        (5 ≤ P.α ∧ omega P.index ≤ K_d ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
            (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
              ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
               (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                  s₁ ≤ S) ∨
               (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                  s₂ ≤ S))))) ∨
        (P.α = 5 ∧ (P.m < P.p ^ 5 ∨ omega P.index ≤ K_d) ∧
          ((∃ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
              P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ s₁ * s₂ ≤ S) ∨
           (∃ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₂ ∧
              (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ s₀ * s₂ ≤ S))) ∨
        -- (2) Nouvelles strates v6 (`T14a` Candidat A + `T13b` `CapturedV3` & `e₀ = 4` Cas A `k ≤ 5`)
        (P.α = 5 ∧ P.m < P.p ^ 5 ∧
          ∃ q ∈ eulerPreimages P,
            3 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∨
            ((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 ∧ 4 ≤ P.m.factorization q)) ∨
        (∃ q₀ : ℕ, IsLockCOmegaThreeCapturedV3 P q₀) ∨
        (P.α = 1 ∧ 2 ≤ omega P.index ∧ omega P.index ≤ K_d ∧
          ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            ((∃ q_max ∈ P.index.primeFactors,
                (∀ q ∈ P.index.primeFactors, q ≤ q_max) ∧
                q_max ≠ q₀ ∧ omega P.index + 1 ≤ 2 * P.m.factorization q_max) ∨
             ((∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧
                3 * omega P.index + 3 ≤ 2 * P.m.factorization q₀) ∨
             (omega P.index ≤ 5 ∧ P.m.factorization q₀ = 4 ∧
                (∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧ P.p ∣ q₀ ^ 2 + q₀ + 1)))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV6.Finite) ∧
    (ABCConjectureStmt → CapturedV6.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedV6.Finite) ∧
    (BakerExplicitABCStmt → CapturedV6.Finite) := by
  intro CapturedV6
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV6.Finite := by
    intro K hABC
    have hv5 := (global_captured_odd_perfect_finite_v5_of_abc
      a b hb_pos hab D M M₂ Q₁ Q R K_d S S_p).1 K hABC
    have hCA := alpha_five_lock_b_preimages_finite_of_abc.1 K hABC
    have hV3 := (lock_c_e0_three_four_captured_v3_finite_of_abc K_d).1 K hABC
    refine ((hv5.union hCA).union hV3).subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    rcases hcap with h1 | h2 | h3 | h4 | hω2 | hm0 | ht9_2 | ht9_3 | ht9_4 | hL1c | hCAc | hV3_1 | hV3_2
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inl h1⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inl h2)⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inl h3))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hω2))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm0)))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht9_2))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht9_3)))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht9_4))))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL1c)))))))))⟩)
    · exact Or.inl (Or.inr ⟨hodd, hperf, P, hCAc⟩)
    · exact Or.inr ⟨hodd, hperf, P, Or.inl hV3_1⟩
    · exact Or.inr ⟨hodd, hperf, P, Or.inr hV3_2⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as6 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Volet C — Thm 8 : Filtre anti-*spoof* v6 complet (`100 % ℕ`)]** :
Certifie symboliquement `descartesSpoof` et tous les témoins critiques de v5, `T13a` (Hagis–McDaniel
cubique), `T13c` (`rad^8 < n^5`, `496`), `T13b` (`4375`, `19/61` hors `819`), `T14a` (Pell `(181, 313)`,
`p = 21 / 25`, `19531` premier, `397` vs `444`). -/
theorem descartesSpoof_assembly_status_v6_filter :
    let N := (spoofValue descartesSpoof).natAbs
    (N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧ N < 10 ^ 17) ∧
    (Nat.Prime 181 ∧ Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) ∧
    (1 + 2 * 3 ^ 7 = 5 ^ 4 * 7 ∧ ¬ (19 ∣ 819) ∧ ¬ (61 ∣ 819)) ∧
    (Nat.Prime 19531 ∧ 3 ∣ 19531 ^ 2 + 19531 + 1 ∧ 19 * 394 * 314 < 15 * 398 * 406) ∧
    (N ^ 5 < (spoofFormalBaseProduct descartesSpoof) ^ 8) := by
  have hv5 := descartesSpoof_assembly_status_v5_filter
  have hrad := descartesSpoof_radical_regime_tight_v2_filter
  have h34 := descartesSpoof_and_e0_three_four_filter
  have hCA := descartesSpoof_and_lock_b_alpha5_joint_radical_filter
  have h3E := descartesSpoof_and_eo_ge_three_complete_filter
  exact ⟨hv5.1, ⟨hCA.2.2.1, hCA.2.2.2.1, hCA.2.2.2.2.2⟩, ⟨h34.1.1, h34.2.2.2.2.2.1, h34.2.2.2.2.2.2⟩,
    ⟨h3E.2.1.2.1, h3E.2.1.2.2, h3E.2.2.1⟩, hrad.1.1⟩

end Strategy.Proofs
