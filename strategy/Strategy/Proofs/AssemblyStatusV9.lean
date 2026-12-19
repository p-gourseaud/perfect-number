module

public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatusV8
public import Strategy.Proofs.LockBProductMiracleAndVoletA
public import Strategy.Proofs.KanoldUniformExponentsV2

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
# Synthèse maîtresse v9 — Consolidation `T22 + T23` (`AssemblyStatusV8` → `V9`)

Point d'entrée unifié de la bibliothèque `Strategy.Proofs` (zéro `sorry`, zéro `axiom`,
zéro `native_decide`, zéro nouvelle `instance` [`IMP-06`], strictement anti-`IMP-12`).

Consolide intégralement les nouvelles avancées depuis `AssemblyStatusV8.lean` :
1. **Volet 0 — Inconditionnel (`odd_perfect_unconditional_master_summary_v9`)** :
   - **`T22` (`LockBProductMiracleAndVoletA`, 100 % `ℕ`)** : Miracle Produit universel,
     bornes pures `ℕ` sur `S_u`, `S_{uv}`, `S_{≥E}`, score pondéré `W`, `P.p % 3 = 2`, et
     bornes sur `s₀, s₁, s₂` pour `3 ∣ (P.α + 1) / 2` et `P.α = 5` ;
   - **`T23` (`KanoldUniformExponentsV2`, 100 % `ℕ` / `ZMod`)** : trois classes infinies
     `mod 21`, `mod 33`, `mod 35` et quatre contradictions uniformes complètes
     `e_q ∈ {10, 12, 16, 17}` sans aucun branchement.
2. **Volet A (`EffectiveABC` seul — zéro `Poly = 0`, 6 verrous v9)** :
   - Enrichit les 6 prédicats résiduels `ResLock*V9` par `T22` + `T23` : élimination totale de
     `P.p % 3 = 2` dès `9 ≤ P.α`, dominance `S₁^s`, bornes exactes `W ≤ 24` et `∃ q ∈ S_p, e_q ≤ 5`
     à `P.α = 5`, et `e_q ∉ {10, 12, 16, 17}`.
3. **Volet B (`JointRadicalBoundStmt` SEUL — 5 verrous, zéro `Poly_plane`)** :
   - Enrichit les 5 verrous résiduels Volet B avec `T22` + `T23`.
4. **Volet C** : finitude globale unifiée **`CapturedV9`** (4 variantes *abc*, zéro `Poly = 0`) et
   filtre anti-*spoof* v9 (`descartesSpoof_assembly_status_v9_filter`).
-/

open scoped ArithmeticFunction.sigma
open Assumptions Strategy

public section

namespace Strategy.Proofs

/-! ### Prédicats transparents des 6 verrous résiduels resserrés v9 (Volet A) -/

/-- **Verrou B1 resserré v9 (`hResB_not3`)** : étend `ResLockBNot3V8` par les bornes pures `ℕ`
(`lock_b_product_miracle_v_bounds_pure_nat`), l'élimination totale `P.p % 3 = 2` (`P.p % 12 = 1`,
`¬ (3 ∣ P.s * P.v)`) pour tout `9 ≤ P.α`, et la dominance `S₁^s` à `N = 96`. -/
@[expose] def ResLockBNot3V9 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBNot3V8 a b R S n P ∧
  (P.u < 2 * P.v ∧ 15 < 2 * P.v ^ 2 ∧ 3 ≤ P.v) ∧
  (P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 ∧
    P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < 8 * P.v ^ 4 ∧
    (∀ E : ℕ, 2 ≤ E →
      P.p ^ ((E - 1) * eulerPreimagesValSum P
        ((eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q))) <
        2 ^ (3 * E - 1) * P.v ^ (4 * E)) ∧
    2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P < (4 * P.v) ^ 24 ∧
    eulerPreimagesValSum P (eulerPreimagesSqfreeS P) +
      eulerPreimagesValSum P (eulerPreimagesNotS P) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = P.α ∧
    3 * (P.α - eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) ≤ eulerPreimagesWeightedScore P) ∧
  (P.p % 12 = 1 ∧ ¬ (3 ∣ P.s * P.v)) ∧
  (97 * eulerPreimagesWeightedScore P < 25 * P.α + 2352 ∧
    266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 ∧
    1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧
    1 ≤ (eulerPreimagesSqfreeS P).card ∧
    (21 ≤ P.α → 2 ≤ (eulerPreimagesSqfreeS P).card))

/-- **Verrou B2 resserré v9 (`hResB_alpha5`)** : étend `ResLockBAlpha5V8` par `T22`
(`N = 24`, `N = 96` et upgrade `N = 192` : `W ≤ 24`, `∃ q ∈ S_p, e_q ≤ 5`, structure `P.p % 3 = 2`). -/
@[expose] def ResLockBAlpha5V9 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBAlpha5V8 a b R S n P ∧
  (P.u < 2 * P.v ∧ 15 < 2 * P.v ^ 2 ∧ 3 ≤ P.v) ∧
  (P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 ∧
    P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < 8 * P.v ^ 4 ∧
    2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P < (4 * P.v) ^ 24) ∧
  (eulerPreimagesValSum P (eulerPreimagesPureU P) ≤ 2 ∧
    (eulerPreimagesPureU P).card ≤ 2 ∧
    3 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s * P.v)) ∧
    ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧
      (σ 1 (q ^ 2)).factorization P.p = 2)).card ≤ 1 ∧
    ((∀ q ∈ eulerPreimages P, P.m.factorization q = 1) → 4 ≤ (eulerPreimages P).card)) ∧
  ((∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
    ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
    ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3) ∧
  (eulerPreimagesWeightedScore P ≤ 24 ∧
    eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 4 ∧
    (∃ q ∈ eulerPreimages P, q ∣ P.s) ∧
    (∃ q ∈ eulerPreimages P, P.m.factorization q ≤ 5) ∧
    (P.p % 3 = 2 →
      eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 3 ∧
      2 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) ∧
      (eulerPreimagesValSum P (eulerPreimagesNotS P) = 3 →
        eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) = 0 ∧
        eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = 2)))

/-- **Verrou B3 resserré v9 (`hResB_alpha_ge17`)** : étend `ResLockBAlphaGe17V8` par `T22`
(`N = 24`, `N = 96`, `2 ≤ |S₁^s|`, `29 ≤ α → 3 ≤ |S₁^s|`, et structure modulo `3` de `s₀, s₁, s₂, sB`). -/
@[expose] def ResLockBAlphaGe17V9 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBAlphaGe17V8 a b R S n P ∧
  (P.u < 2 * P.v ∧ 15 < 2 * P.v ^ 2 ∧ 3 ≤ P.v) ∧
  (P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 ∧
    P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < 8 * P.v ^ 4 ∧
    (∀ E : ℕ, 2 ≤ E →
      P.p ^ ((E - 1) * eulerPreimagesValSum P
        ((eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q))) <
        2 ^ (3 * E - 1) * P.v ^ (4 * E)) ∧
    2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P < (4 * P.v) ^ 24 ∧
    eulerPreimagesValSum P (eulerPreimagesSqfreeS P) +
      eulerPreimagesValSum P (eulerPreimagesNotS P) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = P.α ∧
    3 * (P.α - eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) ≤ eulerPreimagesWeightedScore P) ∧
  (P.p % 12 = 1 ∧
    1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧
    2 ≤ (eulerPreimagesSqfreeS P).card ∧
    (29 ≤ P.α → 3 ≤ (eulerPreimagesSqfreeS P).card) ∧
    97 * eulerPreimagesWeightedScore P < 25 * P.α + 2352 ∧
    266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 ∧
    eulerPreimagesValSum P
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2)) ≤
      (P.α - 2) / 3) ∧
  (∀ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
    0 < s₀ → 0 < s₁ → 0 < s₂ → 0 < y₀ → 0 < z₁ → 0 < z₂ →
    0 < sA → 0 < sB → 0 < x → 0 < y →
    Squarefree s₀ → Squarefree s₁ → Squarefree s₂ → Squarefree sA → Squarefree sB →
    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 →
    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
    σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
    P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 →
    P.s = sA * sB → P.v = x * y →
    Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ y = y₀ * z₁ ∧
    ¬ (3 ∣ s₀) ∧ ¬ (3 ∣ s₁) ∧ 3 ∣ s₂ ∧ ¬ (3 ∣ sB))

/-- **Verrou C1 resserré v9 (`hResC_alpha_ge5_tight`)** : étend `ResLockCAlphaGe5V8` par les
obstructions pures `ℕ` de `T22` (Miracle Produit et `S₁^(0)`) et `T23` (`e_q ∉ {10, 12, 16, 17}`). -/
@[expose] def ResLockCAlphaGe5V9 (a b R K_d S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockCAlphaGe5V8 a b R K_d S n P ∧
  P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 ∧
  (3 ∣ (P.α + 1) / 2 →
    eulerPreimagesValSum P
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2)) ≤
      (P.α - 2) / 3 ∧
    (P.α = 5 →
      (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3)) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False)

/-- **Verrou C2 resserré v9 (`hResC_omega_ge3_g1_tight`)** : étend `ResLockCOmegaGe3G1V8` par `T23`
(`e_q ∉ {10, 12, 16, 17}`). -/
@[expose] def ResLockCOmegaGe3G1V9 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  ResLockCOmegaGe3G1V8 R K_d M n P q₀ ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False)

/-- **Verrou C3 resserré v9 (`hResC_omega_ge3_g_gt1_tight`)** : étend `ResLockCOmegaGe3GGt1V8` par `T23`
(`e_q ∉ {10, 12, 16, 17}`). -/
@[expose] def ResLockCOmegaGe3GGt1V9 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  ResLockCOmegaGe3GGt1V8 R K_d M n P q₀ ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False)

/-! ### Auxiliaires privés (`_as9`) -/

private theorem exists_effective_abc_of_abc_as9 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem real_lt_cube_of_lt_as9 {x M : ℝ} (hx : 1 ≤ x) (hlt : x < M) : x < M ^ 3 := by
  have hM1 : 1 < M := lt_of_le_of_lt hx hlt
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hMle : M ≤ M ^ 3 := by
    have : M ^ 3 = M * M ^ 2 := by ring
    nlinarith
  exact lt_of_lt_of_le hlt hMle

private theorem one_lt_K_24_as9 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) : 1 < K (1 / 24) := by
  have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
  linarith

private theorem K_24_pow72_le_B_S_as9
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (S B : ℕ)
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ)) :
    K (1 / 24) ^ 72 ≤ (B : ℝ) := by
  have hK1 : 1 < K (1 / 24) := one_lt_K_24_as9 K hABC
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

private theorem K_24_pow3240_le_B_s1s2_as9
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (M₀ M₂₃₉ B : ℕ)
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B) :
    K (1 / 24) ^ 3240 ≤ (B : ℝ) := by
  have hK1 : 1 < K (1 / 24) := one_lt_K_24_as9 K hABC
  have hM₀_gt1 : (1 : ℝ) < (M₀ : ℝ) := lt_trans hK1 hM₀
  have hM₀_ge2 : 2 ≤ M₀ := by exact_mod_cast hM₀_gt1
  have hM₀_ge1 : 1 ≤ M₀ := by omega
  have hnat : ((M₀ ^ 9) ^ 40) ^ 9 ≤ B := by
    have h40 : 40 ≤ 4 * M₀ ^ 28 + 4 := by
      have h28 : 16 ≤ M₀ ^ 28 := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by decide)
          _ ≤ M₀ ^ 28 := Nat.pow_le_pow_left hM₀_ge2 28
      omega
    calc ((M₀ ^ 9) ^ 40) ^ 9
        ≤ ((M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) ^ 9 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (pow_pos hM₀_ge1 9) h40) 9
      _ ≤ ((M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) ^ 13 :=
          Nat.pow_le_pow_right (pow_pos (pow_pos hM₀_ge1 9) _) (by decide)
      _ ≤ (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) ^ 13 :=
          Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) 13
      _ ≤ (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 :=
          Nat.pow_le_pow_left (le_max_left _ _) 13
      _ ≤ 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 :=
          Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ B := hB_s1s2
  have hK_le_M : K (1 / 24) ^ 3240 ≤ ((((M₀ ^ 9) ^ 40) ^ 9 : ℕ) : ℝ) := by
    have hpow : K (1 / 24) ^ 3240 = ((K (1 / 24) ^ 9) ^ 40) ^ 9 := by
      rw [← pow_mul, ← pow_mul]
    rw [hpow]
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hM₀.le 9) 40) 9
  exact le_trans hK_le_M (by exact_mod_cast hnat)

private theorem K_96_pow6912_le_B_as9
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R B₁ M₉₆ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hR_M96 : M₉₆ ^ 169 ≤ R)
    (hB_rad1 : 10 * (B₁ ^ B₁) ^ 12 < B) :
    K (1 / 96) ^ 6912 ≤ (B : ℝ) := by
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hK96_le : K (1 / 96) ≤ (M₉₆ : ℝ) := le_trans (le_max_left _ _) hM₉₆
  have h1_le_M96 : (1 : ℝ) ≤ (M₉₆ : ℝ) := le_trans (le_max_right _ _) hM₉₆
  have hM96_ge1 : 1 ≤ M₉₆ := by exact_mod_cast h1_le_M96
  have hK6_gt1 : 1 < K (1 / 6) := by
    have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 6 (by decide)
    linarith
  have hR_le_B1 : (max R 1 : ℕ) ^ 7 < B₁ := by
    have hR1 : (1 : ℝ) ≤ (max R 1 : ℝ) := le_max_right (R : ℝ) 1
    have hK6_pow : (1 : ℝ) ≤ K (1 / 6) ^ 6 := one_le_pow₀ hK6_gt1.le
    have hle : (max R 1 : ℝ) ^ 7 ≤ K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 :=
      le_mul_of_one_le_left (by positivity) hK6_pow
    have hlt : (max R 1 : ℝ) ^ 7 < (B₁ : ℝ) := lt_of_le_of_lt hle hB₁
    have hcast : (((max R 1 : ℕ) ^ 7 : ℕ) : ℝ) = (max R 1 : ℝ) ^ 7 := by
      push_cast; rfl
    exact Nat.cast_lt.mp (hcast ▸ hlt)
  have hM96_nat : M₉₆ ^ 6912 ≤ B := by
    have hpow_le : M₉₆ ^ 6912 ≤ M₉₆ ^ 14196 :=
      pow_le_pow_right₀ hM96_ge1 (by omega : 6912 ≤ 14196)
    have h169_7 : (M₉₆ ^ 169) ^ 7 ≤ B₁ := by
      have h1 : M₉₆ ^ 169 ≤ max R 1 := le_trans hR_M96 (le_max_left R 1)
      exact le_trans (Nat.pow_le_pow_left h1 7) hR_le_B1.le
    have hB1_pow : B₁ ^ 12 ≤ (B₁ ^ B₁) ^ 12 :=
      Nat.pow_le_pow_left (Nat.le_self_pow (by omega : B₁ ≠ 0) B₁) 12
    calc M₉₆ ^ 6912 ≤ M₉₆ ^ 14196 := hpow_le
      _ = ((M₉₆ ^ 169) ^ 7) ^ 12 := by rw [← pow_mul, ← pow_mul]
      _ ≤ B₁ ^ 12 := Nat.pow_le_pow_left h169_7 12
      _ ≤ (B₁ ^ B₁) ^ 12 := hB1_pow
      _ ≤ 10 * (B₁ ^ B₁) ^ 12 := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ B := hB_rad1.le
  have hK_le_M : K (1 / 96) ^ 6912 ≤ ((M₉₆ ^ 6912 : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ hK96_pos.le hK96_le 6912
  exact le_trans hK_le_M (by exact_mod_cast hM96_nat)

private theorem padic_dual_from_half_eqs_as9 {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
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

/-- Borne ponctuelle Verrou B v9 (réutilisée à la fois en Volet A et en Volet B). -/
private theorem lock_b_effective_bound_as9
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₁₉₂ : K (1 / 192) < (M₁₉₂ : ℝ))
    (hR_v3 : max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hB_192 : M₁₉₂ ^ 1411 ≤ B)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hResB_not3 : ResLockBNot3V9 a b R S n P → False)
    (hResB_alpha5 : ResLockBAlpha5V9 a b R S n P → False)
    (hResB_alpha_ge17 : ResLockBAlphaGe17V9 a b R S n P → False)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) :
    n < B := by
  by_cases hlt : n < B
  · exact hlt
  · exfalso
    have hBn : B ≤ n := Nat.le_of_not_lt hlt
    have hS_card := eulerPreimages_sum_factorization_and_card_bounds P
    have hrad8_3072 : 3072 * (radical n) ^ 8 < n ^ 5 :=
      (odd_perfect_radical_pow_eight_tight_v3 n hodd hperf).1
    have hrad8_262 : 2621440 * (radical n) ^ 8 < n ^ 5 :=
      (odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1
    have hrad50_31 : (radical n) ^ 50 < n ^ 31 :=
      odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P (Or.inl hα5)
    have hbridge := assembly_v7_lock_b_general_alpha_bridge K hABC a b R S B hB_S n hodd hperf P hBn
    have hK96_le_B : K (1 / 96) ^ 6912 ≤ (B : ℝ) :=
      K_96_pow6912_le_B_as9 K hABC R B₁ M₉₆ B hB₁_pos hB₁ hM₉₆
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR_v3))
        (lt_of_le_of_lt (le_max_left _ _) hB_rad)
    have hK96_le_n : K (1 / 96) ^ 6912 ≤ (n : ℝ) := le_trans hK96_le_B (by exact_mod_cast hBn)
    have hK96_gt1 : 1 < K (1 / 96) := by
      have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 96 (by decide)
      linarith
    have hK192_le_n : K (1 / 192) ^ 1411 ≤ (n : ℝ) := by
      have hK192_pos : 0 < K (1 / 192) := (hABC (1 / 192) (by norm_num)).1
      have hK192_le_M : K (1 / 192) ^ 1411 ≤ (M₁₉₂ : ℝ) ^ 1411 :=
        pow_le_pow_left₀ hK192_pos.le hM₁₉₂.le 1411
      have hM_le_n : (M₁₉₂ : ℝ) ^ 1411 ≤ (n : ℝ) := by
        have hnat : ((M₁₉₂ ^ 1411 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hB_192 hBn
        simpa only [Nat.cast_pow] using hnat
      exact le_trans hK192_le_M hM_le_n
    have hK3240_not_lt : ¬ ((n : ℝ) < K (1 / 24) ^ 3240) := by
      have hle : K (1 / 24) ^ 3240 ≤ (n : ℝ) :=
        le_trans (K_24_pow3240_le_B_s1s2_as9 K hABC M₀ M₂₃₉ B hM₀ hB_s1s2) (by exact_mod_cast hBn)
      linarith
    by_cases hrad : radical P.index ≤ R
    · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
        hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
      exact hlt (lt_of_le_of_lt hle hB_rad)
    · have hR_lt : R < radical P.index := Nat.lt_of_not_ge hrad
      by_cases hsb : P.s ^ b ≤ (P.p ^ P.α) ^ a
      · have hn_lt := ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
          5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
        rw [show 9 * 5 * b = 45 * b by ring, show 5 + 4 = 9 by decide] at hn_lt
        exact hlt (Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_s))
      · have hsb_lt : (P.p ^ P.α) ^ a < P.s ^ b := Nat.lt_of_not_ge hsb
        have hn_rge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
        have hlt_S : ∀ t : ℕ, t ≤ S →
            (n : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (t : ℝ) ^ 25 → n < B := by
          intro t ht hnt
          have ht_le : (t : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans ht (le_max_left S 1)
          have hM_lt : (n : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
            lt_of_lt_of_le hnt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 25)
              (by positivity))
          exact Nat.cast_lt.mp (lt_of_lt_of_le (real_lt_cube_of_lt_as9 hn_rge1 hM_lt) hB_S)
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
        have hpm_v := lock_b_product_miracle_v_bounds_pure_nat hodd hperf P hm_lt
        have hpm_bridge := assembly_v7_lock_b_product_miracle_bridge K hABC a b R S B hB_S n hodd hperf P hBn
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
            rcases alpha_five_lock_b_preimages_volet_a_tight K hABC P hα_eq5 (hα_eq5 ▸ hm_lt) with
              hn_ca | hca_tight
            · exact hlt (Nat.cast_lt.mp (lt_of_lt_of_le hn_ca (K_24_pow72_le_B_S_as9 K hABC S B hB_S)))
            · obtain ⟨s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
                hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
                hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, _, hF0', hF1', hF2', hB_fac', hsBy2',
                hPs', hPv', _⟩ := alpha_five_exact_three_factorization n P hα_eq5
              have hpair := alpha_mod_six_eq_five_pairwise_s1_s2_and_s0_s2_abc_bounds K hABC n P hα5 hk3
              have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hr_eq1, pow_one]
              have hk3_eq : (P.α + 1) / 2 = 3 := by omega
              by_cases hsB_le : sB' ≤ S
              · exact hlt (hlt_S sB' hsB_le ((hT5.1 sB' y' hsB'_pos hy'_pos (by rwa [hk3_eq])).2.2.2.2.2.2 hm_lt))
              · by_cases hs12_le : s₁' * s₂' ≤ S
                · have hn_lt := (hpair.1 s₁' s₂' z₁' z₂' hs₁'_pos hs₂'_pos hz₁'_pos hz₂'_pos
                    (by simpa [hQ1] using hF1') (by simpa [hQ1] using hF2')).2.2.2.2 hm_lt
                  have h1le3 : K (1 / 24) ^ 48 * ((s₁' * s₂' : ℕ) : ℝ) ^ 25 ≤
                      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₁' * s₂' : ℕ) : ℝ) ^ 25 := by
                    rw [mul_assoc]
                    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                  exact hlt (hlt_S (s₁' * s₂') hs12_le (lt_of_lt_of_le hn_lt h1le3))
                · by_cases hs02_le : s₀' * s₂' ≤ S
                  · have hn_lt := (hpair.2 s₀' s₂' y₀' z₂' hs₀'_pos hs₂'_pos hy₀'_pos hz₂'_pos
                      (by simpa [hQ1] using hF0') (by simpa [hQ1] using hF2')).2.2.2.2 hm_lt
                    exact hlt (hlt_S3 (s₀' * s₂') hs02_le hn_lt)
                  · have hS_B : S < sB' := Nat.lt_of_not_ge hsB_le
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
                    have hpadic' := padic_dual_from_half_eqs_as9 P hα5 hs₂'_pos hsB'_pos hz₂'_pos hy'_pos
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
                    have hV7 : ResLockBAlpha5V7 a b R S n P :=
                      ⟨⟨⟨hα_eq5, hp13, h3m, h3n, hn36, hα_eq5 ▸ hm_lt, hα_eq5 ▸ hsb_lt, hR_lt,
                        hn17, hω6, h217, h15s, hm984, hΩ19, h968, hrad8,
                        s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
                        hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
                        hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, hF0', hF1', hF2', hB_fac', hsBy2',
                        hPs', hPv', h219'.1, h219'.2, hS_B, hS_12, hS_02, hS_c.1, hS_c.2.1,
                        hstruc.1, hstruc.2.1,
                        fun hp31 ↦ let h := hstruc.2.2.2.1 hp31; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 S hS_B hS_12 hS_02⟩,
                        hp32', hstruc.2.2.2.2.1, hstruc.2.2.2.2.2.2.1, hstruc.2.2.2.2.2.2.2.2.1, hpadic'⟩,
                        hca_tight.1, hca_tight.2.1, hca_tight.2.2.1, hca_tight.2.2.2,
                        fun q hq hqsv ↦ alpha_five_sigma_p_divisors_not_cube_dvd_phi3 P hα_eq5 hq hqsv⟩,
                        hrad8_3072⟩
                    have hT19 := hbridge.2.2 hV7
                    have hV8 : ResLockBAlpha5V8 a b R S n P :=
                      ⟨hV7, ⟨hrad8_262, hrad50_31⟩, hT19.1, hT19.2.1,
                        hT19.2.2.resolve_left (fun h ↦ hK3240_not_lt h.1)⟩
                    have hb5 := hpm_bridge.2.2 hV7
                    have hT7 := lock_b_alpha_five_product_miracle_tight_abc K hABC hodd hperf P hα_eq5 (hα_eq5 ▸ hm_lt)
                    have hK692_le_n : K (1 / 96) ^ 692 ≤ (n : ℝ) :=
                      le_trans (pow_le_pow_right₀ hK96_gt1.le (by decide)) hK96_le_n
                    obtain ⟨_, hp32_le3⟩ := hT7.2.2.2.1.resolve_left (by linarith)
                    obtain ⟨hW24, hex5, hp32_eq3⟩ := hT7.2.2.2.2.resolve_left (by linarith)
                    have hAuv_le4 : eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 4 := by
                      unfold eulerPreimagesWeightedScore at hW24; omega
                    have hq_s : ∃ q ∈ eulerPreimages P, q ∣ P.s := by
                      have htot5 : eulerPreimagesValSum P (eulerPreimages P) = 5 := hα_eq5 ▸ hS_card.1
                      have hsplit_s : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) +
                          eulerPreimagesValSum P (eulerPreimagesNotS P) = 5 := by
                        unfold eulerPreimagesValSum eulerPreimagesNotS
                        rw [Finset.sum_filter_add_sum_filter_not (eulerPreimages P) (fun q ↦ q ∣ P.s)]
                        exact htot5
                      have hne : ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)).Nonempty := by
                        by_contra hempty
                        rw [Finset.not_nonempty_iff_eq_empty] at hempty
                        have hz : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) = 0 := by
                          unfold eulerPreimagesValSum; rw [hempty, Finset.sum_empty]
                        omega
                      obtain ⟨q, hq⟩ := hne
                      exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
                    exact hResB_alpha5 ⟨hV8, ⟨hpm_v.1, hpm_v.2.1, hpm_v.2.2.1⟩,
                      ⟨hpm_v.2.2.2.1, hpm_v.2.2.2.2.1, hpm_v.2.2.2.2.2.2.1⟩,
                      ⟨hb5.1, hb5.2.1, hb5.2.2.1, hb5.2.2.2.1, hb5.2.2.2.2.1⟩,
                      ⟨hb5.2.2.2.2.2.1, hb5.2.2.2.2.2.2.1, hb5.2.2.2.2.2.2.2⟩,
                      ⟨hW24, hAuv_le4, hq_s, hex5, fun hp32 ↦ ⟨(hp32_le3 hp32).1, (hp32_le3 hp32).2, hp32_eq3 hp32⟩⟩⟩
          · have hα_ge17 : 17 ≤ P.α := by have := Nat.odd_iff.mp hr_odd; have := P.hα4; omega
            have hT6 := alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds
              K hABC n P hα_ge17 hk3
            dsimp only at hT6
            by_cases hs₀_le : s₀ ≤ S
            · have hn_lt := (hT6.2.2.2.1 s₀ y₀ hs₀_pos hy₀_pos hF0).2.2.2.2 hm_lt
              have hrew : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25) ^ 3 =
                  (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 * (s₀ : ℝ) ^ 75 := by ring
              exact hlt (hlt_S3 s₀ hs₀_le (hrew.symm ▸ hn_lt))
            · by_cases hs₁_le : s₁ ≤ S
              · have hn_lt := (hT6.2.2.2.2.1 s₁ z₁ hs₁_pos hz₁_pos hF1).2.2.2 hm_lt
                have h23 : (2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ≤
                    (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
                exact hlt (hlt_S s₁ hs₁_le (lt_of_lt_of_le hn_lt h23))
              · by_cases hs₂_le : s₂ ≤ S
                · have hn_lt := (hT6.2.2.2.2.2 s₂ z₂ hs₂_pos hz₂_pos hF2).2.2.2 hm_lt
                  have h4le : (n : ℝ) ≤ (4 : ℝ) ^ 25 * (n : ℝ) :=
                    le_mul_of_one_le_left (Nat.cast_nonneg n) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
                  have h1le3 : K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ≤
                      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by
                    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                  exact hlt (hlt_S s₂ hs₂_le (lt_of_le_of_lt h4le (lt_of_lt_of_le hn_lt h1le3)))
                · by_cases hsA_le : sA ≤ S
                  · have hn_lt := ((hT5.2 sA x hsA_pos hx_pos hA_fac).2 (by omega)).2.2.2 hm_lt
                    have h1le3 : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤
                        (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
                      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                    exact hlt (hlt_S sA hsA_le (lt_of_lt_of_le hn_lt h1le3))
                  · by_cases hsB_le : sB ≤ S
                    · exact hlt (hlt_S sB hsB_le ((hT5.1 sB y hsB_pos hy_pos hB_fac).2.2.2.2.2.2 hm_lt))
                    · have hα6 : P.α % 6 = 5 := by have := P.hα4; rcases hk3 with ⟨r, hr⟩; omega
                      have hdiv6 : (P.α + 1) / 2 / 3 = (P.α + 1) / 6 := by omega
                      have heis := lock_b_alpha_mod_six_eq_five_eisenstein_descent P hα6
                        hs₁_pos hs₂_pos (hdiv6 ▸ hF1) (hdiv6 ▸ hF2)
                      have hpadic := padic_dual_from_half_eqs_as9 P hα5 hsA_pos hsB_pos hx_pos hy_pos
                        hsA_sf hsB_sf hA_fac hB_fac
                      have hV7 : ResLockBAlphaGe17V7 a b R S n P :=
                        ⟨⟨⟨hα_ge17, hk3, hp13, h3m, h3n, hn36, hm_lt, hsb_lt, hR_lt,
                          hn17, hω6, h217, h15s, hm984, hΩ19, h3445 (by omega), hrad8,
                          s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
                          hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos,
                          hx_pos, hy_pos, hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
                          hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv,
                          h219_5m.1, hs12_dvd, h219_5m.2,
                          Nat.lt_of_not_ge hs₀_le, Nat.lt_of_not_ge hs₁_le, Nat.lt_of_not_ge hs₂_le,
                          Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le, hp32_clause,
                          heis.1, heis.2.2.1, heis.2.2.2.2.1, hpadic⟩, hS_card.2.1, hS_card.2.2.1⟩,
                          hrad8_3072⟩
                      have hT19 := hbridge.2.1 hV7
                      have hV8 : ResLockBAlphaGe17V8 a b R S n P :=
                        ⟨hV7, ⟨hrad8_262, hrad50_31⟩,
                          hT19.1, hT19.2.1, hT19.2.2.1, hT19.2.2.2.1, hT19.2.2.2.2⟩
                      have hb17 := hpm_bridge.1 hV7
                      have hdom := (lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P hα5 hm_lt).2
                      obtain ⟨h97W, h266a, _, _, _⟩ := hdom.resolve_left (by linarith)
                      obtain ⟨hc2, hc3⟩ := hb17.2.2.2.2.1 hK96_le_B
                      have hS0_le := (lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P hα5 hk3).1
                      exact hResB_alpha_ge17 ⟨hV8, ⟨hpm_v.1, hpm_v.2.1, hpm_v.2.2.1⟩,
                        ⟨hpm_v.2.2.2.1, hpm_v.2.2.2.2.1, hpm_v.2.2.2.2.2.1,
                          hpm_v.2.2.2.2.2.2.1, hpm_v.2.2.2.2.2.2.2.1⟩,
                        ⟨hb17.1, hb17.2.1, hc2, hc3, h97W, h266a, hS0_le⟩,
                        hb17.2.2.2.2.2⟩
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
            exact hlt (hlt_S sA hsA_le (lt_of_lt_of_le hn_lt h1le3))
          · by_cases hsB_le : sB ≤ S
            · exact hlt (hlt_S sB hsB_le ((hT5.1 sB y hsB_pos hy_pos hB_fac).2.2.2.2.2.2 hm_lt))
            · have hT3_w := hT3.2.2.2 sA sB x y hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac hPs
              have hpadic := padic_dual_from_half_eqs_as9 P hα5 hsA_pos hsB_pos hx_pos hy_pos
                hsA_sf hsB_sf hA_fac hB_fac
              have hV7 : ResLockBNot3V7 a b R S n P :=
                ⟨⟨⟨hα9, hk3, hm_lt, hsb_lt, hR_lt, hn17, hω6, h15s, hm984, hΩ19, h3445 hα9, hrad8,
                  sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf,
                  hA_fac, hB_fac, hPs, hPv, hT3_w.1, hT3_w.2.2.2.2.2.1,
                  hT3_w.2.2.1, hT3_w.2.2.2.1, fun hk5 ↦ (hT3_w.2.2.2.2.2.2.1 hk5).2.2,
                  Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le, hpadic⟩, hS_card.2.1, hS_card.2.2.1⟩,
                  hrad8_3072⟩
              have hT19 := hbridge.1 hV7
              have hV8 : ResLockBNot3V8 a b R S n P :=
                ⟨hV7, ⟨hrad8_262, hrad50_31⟩,
                  hT19.1, hT19.2.1, hT19.2.2.1, hT19.2.2.2.1, hT19.2.2.2.2.1, hT19.2.2.2.2.2⟩
              have hbn3 := hpm_bridge.2.1 hV7
              obtain ⟨hp12, hc1, h3nsv, hc2_21⟩ := hbn3.2.2 hK96_le_B
              have hdom := (lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P hα5 hm_lt).2
              obtain ⟨h97W, h266a, h9c, _, _⟩ := hdom.resolve_left (by linarith)
              exact hResB_not3 ⟨hV8, ⟨hpm_v.1, hpm_v.2.1, hpm_v.2.2.1⟩,
                ⟨hpm_v.2.2.2.1, hpm_v.2.2.2.2.1, hpm_v.2.2.2.2.2.1,
                  hpm_v.2.2.2.2.2.2.1, hpm_v.2.2.2.2.2.2.2.1⟩,
                ⟨hp12, h3nsv⟩, ⟨h97W, h266a, (h9c hα9).1, hc1, hc2_21⟩⟩

/-- Borne ponctuelle Verrou C v9 (`ResLockCAlphaGe5V9` / `ResLockCOmegaGe3G1V9` / `ResLockCOmegaGe3GGt1V9`). -/
private theorem lock_c_effective_bound_as9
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
    (hResC_alpha_ge5 : ResLockCAlphaGe5V9 a b R K_d S n P → False)
    (hResC_g1 : ∀ q₀, ResLockCOmegaGe3G1V9 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ q₀, ResLockCOmegaGe3GGt1V9 R K_d M n P q₀ → False)
    (hcond : (5 ≤ P.α ∧ P.p ^ P.α < P.m) ∨ (P.α = 1 ∧ 3 ≤ omega P.index)) :
    n < B := by
  have hrad8 : (radical n) ^ 8 < n ^ 5 := odd_perfect_radical_pow_eight_lt_pow_five n hodd hperf
  have hrad8_3072 : 3072 * (radical n) ^ 8 < n ^ 5 :=
    (odd_perfect_radical_pow_eight_tight_v3 n hodd hperf).1
  have hrad8_262 : 2621440 * (radical n) ^ 8 < n ^ 5 :=
    (odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1
  have hS_card := eulerPreimages_sum_factorization_and_card_bounds P
  have he10 : (∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) → False :=
    no_odd_perfect_all_m_factorization_eq_ten n hodd hperf P
  have he12 : (∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) → False :=
    no_odd_perfect_all_m_factorization_eq_twelve n hodd hperf P
  have he16 : (∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) → False :=
    no_odd_perfect_all_m_factorization_eq_sixteen n hodd hperf P
  have he17 : (∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False :=
    no_odd_perfect_all_m_factorization_eq_seventeen n hodd hperf P
  have hmir_full : P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 := by
    have hm := (eulerPreimages_product_miracle_pure_nat P (eulerPreimages P)
      (Finset.filter_subset _ _)).2
    have hA_eq : eulerPreimagesValSum P (eulerPreimages P) = P.α := hS_card.1
    rwa [hA_eq] at hm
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
      have hp_sq_le_m : P.p ^ 2 ≤ P.m :=
        le_trans (Nat.pow_le_pow_right P.hp_prime.pos (by omega : 2 ≤ P.α)) hp_lt.le
      have h35_rad : 759375 * (radical n) ^ 5 < n ^ 3 :=
        odd_perfect_radical_three_fifths_of_p_sq_le_m n hodd hperf P hp_sq_le_m
      have hrad50_31 : (radical n) ^ 50 < n ^ 31 :=
        odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P (Or.inl hα5)
      have hS0_clause : 3 ∣ (P.α + 1) / 2 →
          eulerPreimagesValSum P
            ((eulerPreimages P).filter
              (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2)) ≤
            (P.α - 2) / 3 ∧
          (P.α = 5 →
            (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
            ((eulerPreimages P).filter
              (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
            ((eulerPreimages P).filter
              (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3) :=
        fun hk3 ↦ lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P hα5 hk3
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
              have hV8 : ResLockCAlphaGe5V8 a b R K_d S n P := by
                refine ⟨⟨⟨⟨hα5, hp_lt, hrad_gt, hn17, hω6, hm_ge, hd_ge,
                  Or.inr ⟨by omega, ?_, ?_, ?_, ?_⟩⟩, hrad8, hS_card.2.1, hS_card.2.2.1⟩,
                  hrad8_3072, h35_rad⟩, ⟨hrad8_262, hrad50_31⟩,
                  fun q hq hqsv ↦ alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P hα5 hq hqsv⟩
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
              exact hResC_alpha_ge5 ⟨hV8, hmir_full, hS0_clause, he10, he12, he16, he17⟩
      · exfalso
        have hV8 : ResLockCAlphaGe5V8 a b R K_d S n P :=
          ⟨⟨⟨⟨hα5, hp_lt, hrad_gt, hn17, hω6, hm_ge, hd_ge, Or.inl (by omega)⟩,
            hrad8, hS_card.2.1, hS_card.2.2.1⟩, hrad8_3072, h35_rad⟩, ⟨hrad8_262, hrad50_31⟩,
            fun q hq hqsv ↦ alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P hα5 hq hqsv⟩
        exact hResC_alpha_ge5 ⟨hV8, hmir_full, hS0_clause, he10, he12, he16, he17⟩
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
          have hdich := odd_perfect_radical_master_dichotomy_v4 n hodd hperf P
          have hT17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀ hp_dvd
          have h345 : 345 ≤ radical P.index := (hT2.2.2.2.2.2.1 hω3).1
          have hm₀_3315 : 3315 ≤ nonGeneratorPart P q₀ := hT2.1.2.2.1
          have hd_univ : 10989227 ≤ P.index := hT2.1.2.2.2.2.1
          have he1_T2 : P.m.factorization q₀ = 1 →
              49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index := fun he1 ↦
            ⟨(hT2.2.2.2.1 he1).1, (hT2.2.2.2.1 he1).2.2.1⟩
          have he2_T2 : P.m.factorization q₀ = 2 →
              9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index := fun he2 ↦
            ⟨(hT2.2.2.2.2.1 he2).1, (hT2.2.2.2.2.1 he2).2.2.1⟩
          have he1_403 : P.m.factorization q₀ = 1 →
              403 * q₀ ^ 2 ≤ P.index ∧
              1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧
              1402843 * P.p ^ 3 < 7082 * n := fun he1 ↦
            let h := alpha_one_euler_gen_exp_one_index_and_ratio_bounds
              hodd hperf P hα1 hq₀ he1 hp_dvd
            ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
          have hm14 : P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q₀ :=
            (alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p
              hodd hperf P hα1 hq₀ hp_dvd).1
          by_cases hg1 : eulerGeneratorCofactor P q₀ = 1
          · have hV8 : ResLockCOmegaGe3G1V8 R K_d M n P q₀ := by
              refine ⟨⟨⟨⟨hα1, hp_lt, hrad_gt, hω3, h345, hn17, hω6, hm_ge, hq₀, hp_dvd, hg1,
                hm₀_3315, hd_univ, he1_T2, he2_T2, hcap2, ?_⟩, hrad8, hcap3⟩,
                hrad8_3072, he1_403, hm14⟩, ⟨hrad8_262, hdich⟩, hT17⟩
              intro hKd he3; by_contra hle; exact hsm ⟨hKd, he3, by rw [hg1, one_mul]; omega⟩
            exact hResC_g1 q₀ ⟨hV8, he10, he12, he16, he17⟩
          · have hg_pos : 0 < eulerGeneratorCofactor P q₀ :=
              (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
            have hg_gt1 : 1 < eulerGeneratorCofactor P q₀ := by omega
            have hV8 : ResLockCOmegaGe3GGt1V8 R K_d M n P q₀ := by
              refine ⟨⟨⟨⟨hα1, hp_lt, hrad_gt, hω3, h345, hn17, hω6, hm_ge, hq₀, hp_dvd, hg_gt1,
                hm₀_3315, (hT2.2.2.1 hg_gt1).1, ?_, ?_, ?_, ?_, hcap2, ?_⟩, hrad8, hcap3⟩,
                hrad8_3072, he1_403, hm14⟩, ⟨hrad8_262, hdich⟩, hT17⟩
              · intro he1; have h1 := hT2.2.2.2.1 he1; have hobs := hT3.2.1 he1
                exact ⟨h1.1, h1.2.2.2 hg_gt1, hobs.2.1, hobs.2.2⟩
              · intro he2; have h2 := hT2.2.2.2.2.1 he2; exact ⟨h2.1, h2.2.2.2 hg_gt1⟩
              · intro hg3; have h3 := hT3.2.2.2.1 hg3; exact ⟨h3.1, h3.2.1, h3.2.2.2.1⟩
              · intro hg5; have h5 := hT3.2.2.2.2 hg5; exact ⟨h5.1, h5.2.1, h5.2.2.2.1⟩
              · intro hKd he3; by_contra hle; exact hsm ⟨hKd, he3, by omega⟩
            exact hResC_gt1 q₀ ⟨hV8, he10, he12, he16, he17⟩

/-! ### Volet 0 — Synthèse inconditionnelle maîtresse v9 -/

/-- **[Volet 0 — Thm 1 : Synthèse inconditionnelle maîtresse v9 (0 *abc*, 0 `Poly = 0`)]** :
Agrège l'ensemble des bornes et obstructions **inconditionnelles** prouvées en Lean 4 :
- Toute la synthèse `odd_perfect_unconditional_master_summary_v8` (36 composantes exactes) ;
- **`T22` (`LockBProductMiracleAndVoletA`, 100 % `ℕ`)** : Miracle Produit universel,
  bornes structurelles pures `ℕ` en Verrou B, et bornes sur `S₁^(0)`, `S₁^(1)`, `S₁^(2)` ;
- **`T23` (`KanoldUniformExponentsV2`, 100 % `ℕ` / `ZMod`)** : 3 classes infinies (`mod 21`,
  `mod 33`, `mod 35`) et 4 contradictions uniformes complètes (`e_q ∈ {10, 12, 16, 17}`). -/
theorem odd_perfect_unconditional_master_summary_v9
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 15 ≤ bigOmega n ∧ 984555 ≤ P.m ∧
      2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5 ∧
      3072 * (radical n) ^ 8 < n ^ 5) ∧
    (∀ q₀ ∈ P.m.primeFactors, P.m.factorization q₀ = 3 →
      ((∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1) → False) ∧
      (P.m / radical P.m ≠ q₀ ^ 2 ∧ 3 * q₀ ^ 2 * radical n ≤ P.p * P.m)) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 11 = 5) → 11 ∣ n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 13 = 6) → 13 ∣ n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 5 = 2) → 5 ∣ n) ∧
    (1 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α) ∧
    (P.α = 5 → ∀ q : ℕ, q.Prime → q ∣ P.s * P.v → ¬ (P.p ^ 3 ∣ q ^ 2 + q + 1)) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 5) → False) ∧
    ((∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 5 ^ w) →
      5 ∣ n ∧ 5 ∈ P.m.primeFactors ∧ P.p ≠ 5) ∧
    ((∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 17 ^ w) →
      17 ∣ n ∧ 17 ∈ P.m.primeFactors ∧ P.p ≠ 17) ∧
    ((∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 29 ^ w) →
      29 ∣ n ∧ 29 ∈ P.m.primeFactors ∧ P.p ≠ 29) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 6) → 13 ∣ n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 8) →
      17 ∣ n ∧ 17 ∈ P.m.primeFactors ∧ P.p ≠ 17) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 9) → 19 ∣ n ∧ 19 ∈ P.m.primeFactors) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) →
      3 ∣ n ∧ 3 ∈ P.m.primeFactors ∧ 3 ^ 20 ∣ n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 11) → 23 ∣ n ∧ 23 ∈ P.m.primeFactors) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) →
      5 ∣ n ∧ 5 ∈ P.m.primeFactors ∧ P.p ≠ 5) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 14) →
      29 ∣ n ∧ 29 ∈ P.m.primeFactors ∧ P.p ≠ 29) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 15) → 31 ∣ n ∧ 31 ∈ P.m.primeFactors) ∧
    (P.α = 1 → ∀ q ∈ P.m.primeFactors, P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      403 * q ^ 2 ≤ P.index ∧ 403 * P.p ^ 2 < 3 * P.m ^ 2 ∧ 403 * P.p ^ 3 < 3 * n ∧
      116467 * P.p ^ 2 < 614 * P.m ^ 2 ∧ 116467 * P.p ^ 3 < 614 * n ∧
      1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧ 1402843 * P.p ^ 3 < 7082 * n) ∧
    (P.α = 1 → ∀ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      (P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q) ∧
      (2 * P.m ≤ 27 * P.p → 2 ≤ P.m.factorization q)) ∧
    (P.α = 1 → ∀ q ∈ P.m.primeFactors,
      2 * P.p < 3 * q ^ (2 * P.m.factorization q) → 2 ≤ P.m.factorization q →
      52488 * (radical n) ^ 12 < n ^ 7 ∧ (3 ≤ P.m.factorization q → (radical n) ^ 9 < n ^ 5)) ∧
    (P.α = 1 → ∀ q r : ℕ, q ∈ P.m.primeFactors → P.m.factorization q = 1 →
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) → r ∈ P.m.primeFactors →
      3 ≤ P.m.factorization r → q ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
      1020 * (radical n) ^ 18 < n ^ 11 ∧ 935 * (radical n) ^ 18 < n ^ 11 ∧
      469 * (radical n) ^ 18 < n ^ 11 ∧ 161 * (radical n) ^ 18 < n ^ 11) ∧
    (P.p ^ 2 ≤ P.m → 759375 * (radical n) ^ 5 < n ^ 3) ∧
    ((radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) ∧
    ((n ≤ (P.m / radical P.m) ^ 100 → (radical n) ^ 50 < n ^ 31) ∧
      (∀ A B : ℕ, 1 ≤ A → 4 * B < 5 * A → n ^ B ≤ (P.m / radical P.m) ^ A →
        (radical n) ^ 50 < n ^ 31 ∨ 327 ^ A * (radical n) ^ (8 * A) < n ^ (5 * A - 4 * B))) ∧
    ((5 ≤ P.α ∨
      (P.α = 1 ∧ ∃ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) ∧
        (2 ≤ P.m.factorization q ∨
          (P.m.factorization q = 1 ∧ ∃ r ∈ P.m.primeFactors, r ≠ q ∧
            2 ≤ P.m.factorization r ∧ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))))) →
      (radical n) ^ 50 < n ^ 31) ∧
    ((∀ k : ℕ, 17 ≤ k → Nat.Prime (2 ^ k - 1) →
        2097152 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 <
          (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
      (∀ n' : ℕ, Even n' → Nat.Perfect n' → 33550336 < n' →
        2097152 * (radical n') ^ 8 < n' ^ 5) ∧
      (∀ n' : ℕ, Nat.Perfect n' → 33550336 < n' →
        2097152 * (radical n') ^ 8 < n' ^ 5) ∧
      (Nat.Perfect 33550336 ∧ radical 33550336 = 16382 ∧
        8195 * (radical 33550336) ^ 8 < 33550336 ^ 5 ∧
        33550336 ^ 5 < 8196 * (radical 33550336) ^ 8) ∧
      (Nat.Perfect 8589869056 ∧ radical 8589869056 = 262142 ∧
        2097200 * (radical 8589869056) ^ 8 < 8589869056 ^ 5 ∧
        8589869056 ^ 5 < 2097201 * (radical 8589869056) ^ 8 ∧
        2097152 < 2097200 ∧ 2097201 < 4194304)) ∧
    ((∀ xp xq xr xt xrad : ℚ,
      let M0 := xp + 2 * xq + 4 * xr + 2 * xt
      let W2 := 2 * xrad + 2 * xr - xp
      let W3 := xp - 2 * xq
      let W4 := xq - 4 * xr
      let W4t := xq - 2 * xt
      (5 * M0 + 23 * W2 + 21 * W4 + 5 * W4t + 18 * (xp + xr - 2 * xq) = 46 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W4 ≤ 0 → W4t ≤ 0 → xp + xr - 2 * xq ≤ 0 → xrad ≤ 28 / 46)) ∧
      (6 * M0 + 25 * W2 + 19 * W3 + 20 * W4 + 6 * (xq + xr - 2 * xt) = 50 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W3 ≤ 0 → W4 ≤ 0 → xq + xr - 2 * xt ≤ 0 → xrad ≤ 31 / 50)) ∧
      (25 * W2 + 19 * W3 + 20 * W4 + 6 * W4t + 6 * (xp + 2 * xq + 5 * xr + 2 * xt) = 50 * xrad ∧
        (W2 ≤ 1 → W3 ≤ 0 → W4 ≤ 0 → W4t ≤ 0 → xp + 2 * xq + 5 * xr + 2 * xt ≤ 1 → xrad ≤ 31 / 50)) ∧
      (4 * M0 + 22 * W2 + 15 * W4 + 13 * W4t + 18 * (xp + xt - 2 * xq) = 44 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W4 ≤ 0 → W4t ≤ 0 → xp + xt - 2 * xq ≤ 0 → xrad ≤ 26 / 44)) ∧
      (5 * M0 + 26 * W2 + 21 * W3 + 14 * W4t + 18 * (xq + xt - 4 * xr) = 52 * xrad ∧
        (M0 ≤ 1 → W2 ≤ 1 → W3 ≤ 0 → W4t ≤ 0 → xq + xt - 4 * xr ≤ 0 → xrad ≤ 31 / 52)) ∧
      (26 * W2 + 20 * W3 + 19 * W4 + 9 * W4t + 6 * (xp + 2 * xq + 4 * xr + 3 * xt) = 52 * xrad ∧
        (W2 ≤ 1 → W3 ≤ 0 → W4 ≤ 0 → W4t ≤ 0 → xp + 2 * xq + 4 * xr + 3 * xt ≤ 1 → xrad ≤ 32 / 52))) ∧
    ((28 : ℚ) / 46 ≤ 31 / 50 ∧ (26 : ℚ) / 44 ≤ 31 / 50 ∧
      (31 : ℚ) / 52 ≤ 31 / 50 ∧ (32 : ℚ) / 52 ≤ 31 / 50) ∧
    ((∀ xp xq xr xrad : ℚ,
        2 * xrad - xp ≤ 1 → xp ≤ 2 * xq → xq ≤ xr → 2 * xq + 2 * xr + 2 * xp ≤ 1 →
        xrad ≤ 5 / 8) ∧
     (∃ xp xm xq xr xrad : ℚ,
        0 ≤ xp ∧ 0 ≤ xm ∧ 0 ≤ xq ∧ 0 ≤ xr ∧ 0 ≤ xrad ∧ xp + 2 * xm = 1 ∧
        2 * xrad - xp ≤ 1 ∧ xp ≤ 2 * xq ∧ xq ≤ xr ∧ 2 * xq + 2 * xr + 2 * xp ≤ 1 ∧
        3 * xp ≤ 1 ∧ xq + xr ≤ xm ∧ xp + xq + xr ≤ xrad ∧ xrad = 5 / 8) ∧
     (∀ xk xrad : ℚ, 4 * xk + 8 * xrad ≤ 5 → 1 / 100 ≤ xk → xrad ≤ 31 / 50) ∧
     (∀ xk xrad : ℚ, 4 * xk + 8 * xrad ≤ 5 → 1 / 50 ≤ xk → xrad ≤ 123 / 200) ∧
     (((4 : ℚ) * (49 / 50) + 1) / 8 = 123 / 200 ∧
      (123 : ℚ) / 200 < 31 / 50 ∧ (31 : ℚ) / 50 < 5 / 8))) ∧
    (∀ (Q q : ℕ), 2 ≤ Q → (q ∣ Q ^ 2 - Q + 1 ∨ q ∣ Q ^ 2 + Q + 1) → ¬ (Q ^ 2 ∣ q ^ 2 + q + 1)) ∧
    (5 ≤ P.α → ∀ {q : ℕ}, q.Prime → q ∣ P.s * P.v →
      let k := (P.α + 1) / 2
      (3 ∣ k → ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)) ∧
      (q ∣ (P.p ^ k + 1) / 2 → ¬ (P.p ^ k ∣ q ^ 2 + q + 1)) ∧
      (q ∣ σ 1 (P.p ^ (k - 1)) → (P.p ^ k ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = P.p ^ k)) ∧
      ¬ (P.p ^ (k + 1) ∣ q ^ 2 + q + 1)) ∧
    (∀ {q₀ : ℕ}, q₀.Prime → q₀ % 3 = 2 → ∀ r : ℕ, ¬ (q₀ ∣ r ^ 2 + r + 1)) ∧
    (P.α = 1 → ∀ {q₀ : ℕ}, q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (P.m.factorization q₀ = 1 →
        ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ P.index.factorization q₀ = 2 ∧
        2 * eulerGeneratorCofactor P q₀ * P.s * P.v ^ 2 =
          q₀ ^ 2 + q₀ + 1 + eulerGeneratorCofactor P q₀ ∧
        eulerGeneratorCofactor P q₀ * P.s * P.v ^ 2 < q₀ ^ 2) ∧
      (omega n + bigOmega (eulerGeneratorCofactor P q₀) ≤ bigOmega P.index + 2 ∧
        bigOmega P.index ≤ 2 * ∑ q ∈ P.index.primeFactors, P.m.factorization q ∧
        n < 2 ^ (4 ^ (bigOmega P.index + 2)))) ∧
    (∀ {q₀ q e a b D : ℕ}, q.Prime → 3 ≤ q → 2 ≤ q₀ → 1 ≤ e → (a = 1 ∨ a = 2) → 1 ≤ b →
      b ≤ 2 * e + 1 → D * q₀ ^ a = σ 1 (q ^ (2 * e)) → q ^ b ∣ q₀ ^ 2 + q₀ + 1 →
      let M := (q - 1) * D
      q ^ b ∣ M ^ 2 - M + 1 ∧ q ^ b * q₀ ^ (2 * a) < q ^ (4 * e + 2)) ∧
    (∀ {q₀ q e a D : ℕ}, q.Prime → 3 ≤ q → 1 ≤ e → (a = 1 ∨ a = 2) →
      D * q₀ ^ a = σ 1 (q ^ (2 * e)) → q ^ 2 ∣ q₀ ^ 2 + q₀ + 1 →
      q < D ∧ 2 * q₀ ^ a < 3 * q ^ (2 * e - 1)) ∧
    (∀ {q₀ q e a D g : ℕ}, q.Prime → 3 ≤ q → 1 ≤ e → 1 ≤ g → (a = 1 ∨ a = 2) →
      q ∣ q₀ ^ 2 + q₀ + 1 + g → D * q₀ ^ a = σ 1 (q ^ (2 * e)) →
      q₀ ^ (2 * a) < 4 * (g + 3) ^ a * q ^ (4 * e - 1)) ∧
    -- T22 (LockBProductMiracleAndVoletA, 100 % ℕ) :
    (∀ T : Finset ℕ, T ⊆ P.m.primeFactors →
      (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) <
        2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2 ∧
      P.p ^ eulerPreimagesValSum P T <
        2 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2) ∧
    (P.m < P.p ^ P.α →
      P.u < 2 * P.v ∧ 15 < 2 * P.v ^ 2 ∧ 3 ≤ P.v ∧
      P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 ∧
      P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < 8 * P.v ^ 4 ∧
      (∀ E : ℕ, 2 ≤ E →
        P.p ^ ((E - 1) * eulerPreimagesValSum P
          ((eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q))) <
          2 ^ (3 * E - 1) * P.v ^ (4 * E)) ∧
      2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P < (4 * P.v) ^ 24 ∧
      (eulerPreimagesValSum P (eulerPreimagesSqfreeS P) +
        eulerPreimagesValSum P (eulerPreimagesNotS P) +
        eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
        eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = P.α ∧
        3 * (P.α - eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) ≤ eulerPreimagesWeightedScore P) ∧
      (P.p % 3 = 2 → P.p ^ P.α < 32 * P.v ^ 8 ∧ P.s ^ 4 < 32 * P.p ^ (3 * P.α))) ∧
    (5 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
      let r := (P.α + 1) / 2 / 3
      let Q := P.p ^ r
      eulerPreimagesValSum P
        ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (Q + 1) / 2)) ≤
        (P.α - 2) / 3 ∧
      (P.α = 5 →
        (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
        ((eulerPreimages P).filter
          (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
        ((eulerPreimages P).filter
          (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3)) ∧
    -- T23 (KanoldUniformExponentsV2, 100 % ℕ / ZMod) :
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 21 = 10) →
      3 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 33 = 16) →
      3 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors ∧
      11 ∈ P.m.primeFactors ∧ 23 ∈ P.m.primeFactors) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17) →
      5 ∈ P.m.primeFactors ∧ P.p ≠ 5) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) → False) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) → False) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) → False) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False) := by
  rcases odd_perfect_unconditional_master_summary_v8 n hodd hperf P with
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
     c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36,
    fun T hT ↦ eulerPreimages_product_miracle_pure_nat P T hT,
    fun hm_lt ↦ lock_b_product_miracle_v_bounds_pure_nat hodd hperf P hm_lt,
    fun hα5 hk3 ↦ lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P hα5 hk3,
    fun hm ↦ three_and_seven_mem_m_of_all_mod_twentyone_eq_ten n hodd hperf P hm,
    fun hm ↦ three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen n hodd hperf P hm,
    fun hm ↦ five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen n hodd hperf P hm,
    fun hm ↦ no_odd_perfect_all_m_factorization_eq_ten n hodd hperf P hm,
    fun hm ↦ no_odd_perfect_all_m_factorization_eq_twelve n hodd hperf P hm,
    fun hm ↦ no_odd_perfect_all_m_factorization_eq_sixteen n hodd hperf P hm,
    fun hm ↦ no_odd_perfect_all_m_factorization_eq_seventeen n hodd hperf P hm⟩

/-! ### Volet A — Réductions maîtresses v9 sous `EffectiveABC` seul (zéro `Poly = 0`, anti-`IMP-12`) -/

/-- **[Volet A — Thm 2 : Borne explicite v9 sous `EffectiveABC` seul (0 `Poly = 0`)]** :
Si les **6 verrous résiduels v9** sont exclus, alors **tout** nombre parfait impair vérifie `n < B`. -/
theorem odd_perfect_lt_bound_of_effective_abc_and_locks_v9
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₁₉₂ : K (1 / 192) < (M₁₉₂ : ℝ))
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
    (hB_192 : M₁₉₂ ^ 1411 ≤ B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V9 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V9 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V9 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V9 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V9 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V9 R K_d M n P q₀ → False) :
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
      · exact lock_c_effective_bound_as9 K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₄₈₀
          X_s X_S V B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₄₈₀ hR_v3 hXs hXS hV hB_rad hB_niel
          n hodd hperf P (hResC_alpha_ge5 n hodd hperf P) (hResC_g1 n hodd hperf P)
          (hResC_gt1 n hodd hperf P) (Or.inr ⟨hα1, hω3⟩)
    · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
      obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
        dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
      exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_A)
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · exact lock_c_effective_bound_as9 K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₄₈₀
        X_s X_S V B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₄₈₀ hR_v3 hXs hXS hV hB_rad hB_niel
        n hodd hperf P (hResC_alpha_ge5 n hodd hperf P) (hResC_g1 n hodd hperf P)
        (hResC_gt1 n hodd hperf P) (Or.inl ⟨hα5, hp_lt⟩)
    · exact lock_b_effective_bound_as9 K hABC a b hb_pos hab R S B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ B
        hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hR_v3 hB_s hB_S hB_rad hB_s1s2 hB_192 n hodd hperf P
        (hResB_not3 n hodd hperf P) (hResB_alpha5 n hodd hperf P) (hResB_alpha_ge17 n hodd hperf P)
        hα5 hm_lt

/-- **[Volet A — Thm 3 : Réduction maîtresse v9 sous `EffectiveABC` seul (anti-`IMP-12`, 0 `Poly = 0`)]** :
Sous `EffectiveABCConjectureStmt K` et une **unique** vérification finie `GoalNoOddPerfectBelowStmt B`,
réduit `OddPerfectTarget` aux 6 verrous v9. -/
theorem no_odd_perfect_of_effective_abc_and_locks_v9
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₁₉₂ : K (1 / 192) < (M₁₉₂ : ℝ))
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
    (hB_192 : M₁₉₂ ^ 1411 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V9 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V9 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V9 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V9 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V9 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V9 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  fun n hodd hperf ↦ hBelow n
    (odd_perfect_lt_bound_of_effective_abc_and_locks_v9 K hABC a b hb_pos hab
      R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
      hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v3 hXs hXS hV
      hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192
      hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1 n hodd hperf)
    hodd hperf

/-- **[Volet A — Thm 4 : Variante `NTermABC` v9 (anti-`IMP-12`, 0 `Poly = 0`)]** :
Spécialise `no_odd_perfect_of_effective_abc_and_locks_v9` via `effective_abc_of_nterm_abc`. -/
theorem no_odd_perfect_of_nterm_abc_and_locks_v9
    (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K 3 (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K 3 (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K 3 (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K 3 (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K 3 (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₁₉₂ : K 3 (1 / 192) < (M₁₉₂ : ℝ))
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
    (hB_192 : M₁₉₂ ^ 1411 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V9 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V9 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V9 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V9 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V9 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V9 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  no_odd_perfect_of_effective_abc_and_locks_v9 (K 3) (effective_abc_of_nterm_abc K hNT)
    a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v3 hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192 hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1

/-- **[Volet A — Thm 5 : Majoration uniforme et finitude v9 sous Baker (0 `Poly = 0`)]** :
Sous `BakerExplicitABCStmt`, si les 6 verrous v9 sont exclus au-delà d'un seuil `R₀` quelconque,
il existe une borne uniforme `B` et l'ensemble des nombres parfaits impairs est fini. -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v9
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d S M : ℕ)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V9 a b R₀ S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V9 a b R₀ S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V9 a b R₀ S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V9 a b R₀ K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V9 R₀ K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V9 R₀ K_d M n P q₀ → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨K, hABC⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₁₉₂, hM₁₉₂⟩ := exists_nat_gt (K (1 / 192))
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
  set B_192 : ℕ := M₁₉₂ ^ 1411
  set B : ℕ := max (max (max B_A B_s) (max B_S B_rad)) (max B_niel (max B_s1s2 B_192))
  have hBA_le : B_A ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBs_le : B_s ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBS_le : B_S ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hbound := odd_perfect_lt_bound_of_effective_abc_and_locks_v9 K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    (le_max_right _ _) (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _) (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    hM₀ hM₉₆.le hM₁₉₂ hM₂₃₉ hM₄₈₀.le hR_v3 hXs₀.le hXS₀.le hV₀.le
    (le_trans hB_A₀.le (by exact_mod_cast hBA_le))
    (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
    (le_trans hB_S₀.le (by exact_mod_cast hBS_le))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (fun n ho hp P h ↦ hResB_not3 n ho hp P
      ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1, h.1.1.1.1.2.2.1, h.1.1.1.1.2.2.2.1,
        lt_of_le_of_lt hR₀_le h.1.1.1.1.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2⟩,
        h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩)
    (fun n ho hp P h ↦ hResB_alpha5 n ho hp P
      ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1, h.1.1.1.1.2.2.1, h.1.1.1.1.2.2.2.1,
        h.1.1.1.1.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2.2.1,
        lt_of_le_of_lt hR₀_le h.1.1.1.1.2.2.2.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2.2.2.2⟩,
        h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩)
    (fun n ho hp P h ↦ hResB_alpha_ge17 n ho hp P
      ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1, h.1.1.1.1.2.2.1, h.1.1.1.1.2.2.2.1,
        h.1.1.1.1.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2.2.1,
        h.1.1.1.1.2.2.2.2.2.2.2.1, lt_of_le_of_lt hR₀_le h.1.1.1.1.2.2.2.2.2.2.2.2.1,
        h.1.1.1.1.2.2.2.2.2.2.2.2.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩)
    (fun n ho hp P h ↦ hResC_alpha_ge5 n ho hp P
      ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1, lt_of_le_of_lt hR₀_le h.1.1.1.1.2.2.1,
        h.1.1.1.1.2.2.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩)
    (fun n ho hp P q₀ h ↦ hResC_g1 n ho hp P q₀
      ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1, lt_of_le_of_lt hR₀_le h.1.1.1.1.2.2.1,
        h.1.1.1.1.2.2.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩)
    (fun n ho hp P q₀ h ↦ hResC_gt1 n ho hp P q₀
      ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1, lt_of_le_of_lt hR₀_le h.1.1.1.1.2.2.1,
        h.1.1.1.1.2.2.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩)
  exact ⟨⟨B, hbound⟩, (Set.finite_lt_nat B).subset fun n ⟨ho, hp⟩ ↦ hbound n ho hp⟩

/-! ### Volet B — Assemblage maître v9 sous `JointRadicalBoundStmt` SEUL (`5` verrous, zéro `Poly_plane`) -/

/-- **[Volet B — Thm 6 : Assemblage maître v9 sous `JointRadicalBoundStmt` SEUL (zéro `Poly_plane`)]** :
Sous l'**UNIQUE** hypothèse `hJ : JointRadicalBoundStmt` (sans `(K, hABC)` séparé, via `B1`),
il existe 6 familles polynomiales (avec **zéro `Poly_plane`**) et une borne uniforme `B : ℕ`,
tels que si les **5 verrous résiduels Volet B v9** (enrichis par `T22` + `T23`) sont exclus,
alors tout nombre parfait impair échappant aux hypersurfaces propres vérifie `n < B`. -/
theorem odd_perfect_bounded_of_joint_radical_and_five_locks_v9
    (hJ : JointRadicalBoundStmt)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d K_p S M : ℕ)
    (hResB_not3_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBNot3V9 a b R₀ S n P → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
    (hResB_alpha_ge17_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBAlphaGe17V9 a b R₀ S n P → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
    (hResC_alpha_ge5_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      5 ≤ P.α → P.p ^ P.α < P.m → R₀ < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m → 1575289 ≤ P.index →
      2621440 * (radical n) ^ 8 < n ^ 5 →
      (radical n) ^ 50 < n ^ 31 →
      759375 * (radical n) ^ 5 < n ^ 3 →
      K_d < omega P.index →
      (P.α = 5 → P.p ^ 8 ≤ P.m) →
      ((eulerPreimages P).card ≤ K_p →
        (P.p ^ P.α) ^ 8 ≤ P.m ^ 5 ∧
        (9 ≤ P.α → (P.p ^ P.α) ^ 7 < P.m ^ 4) ∧
        (17 ≤ P.α → (P.p ^ P.α) ^ 11 < P.m ^ 6)) →
      P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 →
      (3 ∣ (P.α + 1) / 2 →
        eulerPreimagesValSum P
          ((eulerPreimages P).filter
            (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2)) ≤
          (P.α - 2) / 3 ∧
        (P.α = 5 →
          (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
          ((eulerPreimages P).filter
            (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
          ((eulerPreimages P).filter
            (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3)) →
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) → False) →
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) → False) →
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) → False) →
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False) → False)
    (hResC_g1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3G1V9 R₀ K_d M n P q₀ →
      4 ≤ omega P.index → K_d < omega P.index → False)
    (hResC_gt1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3GGt1V9 R₀ K_d M n P q₀ →
      4 ≤ omega P.index → K_d < omega P.index → False) :
    ∃ (Poly_3A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_3D : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ)
      (Poly_std : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_ext : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (B : ℕ),
      (∀ k, Poly_3A k ≠ 0) ∧ (∀ r, Poly_3D r ≠ 0) ∧
      (∀ k, Poly_std k ≠ 0) ∧ (∀ k, Poly_ext k ≠ 0) ∧
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ),
          Function.Injective q →
          Finset.image q Finset.univ = P.index.primeFactors →
          (5 ≤ P.α → k ≤ K_d →
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1))) (stdDPoint P q))
              (Poly_3A k) ≠ 0) →
          (5 ≤ P.α → (P.α = 5 ∨ (eulerPreimages P).card ≤ K_p) →
            MvPolynomial.aeval (eulerPreimagesPoint P) (Poly_3D (eulerPreimages P).card) ≠ 0) →
          (P.α = 1 → k ≤ K_d → MvPolynomial.aeval (stdDPoint P q) (Poly_std k) ≠ 0) →
          (P.α = 1 → k ≤ K_d → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            MvPolynomial.aeval (stdDExtraPoint P q r) (Poly_ext k) ≠ 0) →
          (P.α = 1 → k ≤ K_d → ∀ i₀ : Fin k, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
            MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0) →
          (P.α = 1 → k ≤ K_d → ∀ i₀ : Fin k, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
            ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
            MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
          (P.α = 1 → ∀ (hk3 : k = 3) (i₀ : Fin 3),
            P.p ∣ σ 1 ((q (Fin.cast hk3.symm i₀)) ^ (2 * P.m.factorization (q (Fin.cast hk3.symm i₀)))) →
            MvPolynomial.aeval (mixedEq2EvalPoint P (fun i ↦ q (Fin.cast hk3.symm i)) i₀) (Poly_B 3) ≠ 0) →
          (P.α = 1 → ∀ (hk3 : k = 3) (i₀ : Fin 3),
            P.p ∣ σ 1 ((q (Fin.cast hk3.symm i₀)) ^ (2 * P.m.factorization (q (Fin.cast hk3.symm i₀)))) →
            ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            MvPolynomial.aeval (mixedEq2ExtraEvalPoint P (fun i ↦ q (Fin.cast hk3.symm i)) i₀ r) (Poly_A 3) ≠ 0) →
          n < B := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly_3A, Poly_std, Poly_ext, PB_T21, PA_T21, B_T21,
    hP3A_ne, hPstd_ne, hPext_ne, hPB21_ne, hPA21_ne, hT21⟩ :=
    odd_perfect_bounded_omega_d_complete_of_joint_radical hJ K_d
  obtain ⟨PW3B, PW3A, B_W3, hPW3B_ne, hPW3A_ne, hW3⟩ :=
    lock_c_omega_three_complete_of_joint_radical hJ
  let Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ := fun k ↦
    if hk : k = 3 then hk ▸ (PB_T21 3 * PW3B) else PB_T21 k
  let Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ := fun k ↦
    if hk : k = 3 then hk ▸ (PA_T21 3 * PW3A) else PA_T21 k
  have hPB_ne : ∀ k, Poly_B k ≠ 0 := fun k ↦ by
    dsimp only [Poly_B]; split_ifs with hk
    · subst hk; exact mul_ne_zero (hPB21_ne 3) hPW3B_ne
    · exact hPB21_ne k
  have hPA_ne : ∀ k, Poly_A k ≠ 0 := fun k ↦ by
    dsimp only [Poly_A]; split_ifs with hk
    · subst hk; exact mul_ne_zero (hPA21_ne 3) hPW3A_ne
    · exact hPA21_ne k
  obtain ⟨Poly_3D_base, B_3D_B, B_3D_C1, hP3Db_ne, h3D⟩ :=
    lock_b_alpha_ge_five_bounded_preimages_joint_radical_bound hJ (max K_p 5)
  obtain ⟨Poly_T19, B_T19_JRB, hPT19_ne, hT19_JRB⟩ :=
    lock_b_alpha_ge_nine_and_seventeen_joint_radical_upgrade hJ K_p
  let Poly_3D : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ := fun r ↦ Poly_3D_base r * Poly_T19 r
  have hP3D_ne : ∀ r, Poly_3D r ≠ 0 := fun r ↦ mul_ne_zero (hP3Db_ne r) (hPT19_ne r)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₁₉₂, hM₁₉₂⟩ := exists_nat_gt (K (1 / 192))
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
  set B_192 : ℕ := M₁₉₂ ^ 1411
  set B_volA : ℕ := max (max (max B_A B_s) (max B_S B_rad)) (max B_niel (max B_s1s2 B_192))
  set B : ℕ := max B_volA (max B_T21 (max B_W3 (max (max B_3D_B B_3D_C1) B_T19_JRB)))
  have hB_volA_le : B_volA ≤ B := le_max_left _ _
  have hB_T21_le : B_T21 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_W3_le : B_W3 ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hB_3DB_le : B_3D_B ≤ B :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hB_3DC1_le : B_3D_C1 ≤ B :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hB_T19_le : B_T19_JRB ≤ B :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨Poly_3A, Poly_3D, Poly_std, Poly_ext, Poly_B, Poly_A, B,
    hP3A_ne, hP3D_ne, hPstd_ne, hPext_ne, hPB_ne, hPA_ne,
    fun n hodd hperf P k q hq_inj hq_img hne_3A hne_3D hne_std hne_ext hne_B hne_A hne_B3 hne_A3 ↦ ?_⟩
  have hω_eq : omega P.index = k := by
    unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  by_cases hlt : n < B
  · exact hlt
  · exfalso
    have hBn : B ≤ n := Nat.le_of_not_lt hlt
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
    have hB_s1s2_le : B_s1s2 ≤ B_volA :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hB_192_le : B_192 ≤ B_volA :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hB₁_lt : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ) :=
      lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1)
    have hBp_lt : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ) :=
      lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1)
    have hB₂_lt : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ) :=
      lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1)
    have hsplitB_T21 : k ≤ K_d → P.α = 1 → ∀ i₀ : Fin k,
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (PB_T21 k) ≠ 0 := by
      intro hk_le hα1 i₀ hp_dvd
      have h := hne_B hα1 hk_le i₀ hp_dvd
      dsimp only [Poly_B] at h
      split_ifs at h with hk3
      · subst hk3; simp only [map_mul, mul_ne_zero_iff] at h; exact h.1
      · exact h
    have hsplitA_T21 : k ≤ K_d → P.α = 1 → ∀ i₀ : Fin k,
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
        q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (PA_T21 k) ≠ 0 := by
      intro hk_le hα1 i₀ hp_dvd r hr_m hr_nd hdvd
      have h := hne_A hα1 hk_le i₀ hp_dvd r hr_m hr_nd hdvd
      dsimp only [Poly_A] at h
      split_ifs at h with hk3
      · subst hk3; simp only [map_mul, mul_ne_zero_iff] at h; exact h.1
      · exact h
    have hKd_lt_general : K_d < omega P.index := by
      by_contra hle; rw [hω_eq] at hle; push Not at hle
      have hn21 := hT21 n hodd hperf P k q hle hq_inj hq_img
        (fun hα5 ↦ hne_3A hα5 hle) (fun hα1 ↦ hne_std hα1 hle)
        (fun hα1 ↦ hne_ext hα1 hle) (fun hα1 ↦ hsplitB_T21 hle hα1)
        (fun hα1 ↦ hsplitA_T21 hle hα1)
      exact hlt (lt_of_lt_of_le hn21 hB_T21_le)
    rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
    · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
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
        · have hω4 : 4 ≤ omega P.index := by
            by_contra hlt4
            have hk3 : k = 3 := by omega
            obtain ⟨q₀, hq₀_m, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
            have hq₀_d : q₀ ∈ P.index.primeFactors := by
              have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma
                n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
              exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd,
                (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩
            let q3 : Fin 3 → ℕ := fun i ↦ q (Fin.cast hk3.symm i)
            have hq3_inj : Function.Injective q3 :=
              fun x y hxy ↦ (Fin.cast_injective hk3.symm) (hq_inj hxy)
            have hq3_img : Finset.image q3 Finset.univ = P.index.primeFactors := by
              rw [← hq_img]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, q3]
              exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk3.symm i, hi⟩,
                fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk3 i, by simpa using hi⟩⟩
            obtain ⟨i₀, -, hi₀_eq⟩ := Finset.mem_image.mp (hq3_img.symm ▸ hq₀_d)
            have hp_dvd3 : P.p ∣ σ 1 ((q3 i₀) ^ (2 * P.m.factorization (q3 i₀))) := by rwa [hi₀_eq]
            have hB3_split : MvPolynomial.aeval (mixedEq2EvalPoint P q3 i₀) PW3B ≠ 0 := by
              have h := hne_B3 hα1 hk3 i₀ hp_dvd3
              dsimp only [Poly_B] at h
              simp only [↓reduceDIte, map_mul, mul_ne_zero_iff] at h
              exact h.2
            have hA3_split : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
                MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q3 i₀ r) PW3A ≠ 0 := by
              intro r hr_m hr_nd
              have h := hne_A3 hα1 hk3 i₀ hp_dvd3 r hr_m hr_nd
              dsimp only [Poly_A] at h
              simp only [↓reduceDIte, map_mul, mul_ne_zero_iff] at h
              exact h.2
            have hnW3 := hW3 n hodd hperf P q3 i₀ hα1 hq3_inj hq3_img hp_dvd3 hB3_split hA3_split
            exact hlt (lt_of_lt_of_le hnW3 hB_W3_le)
          have hvolA_lt : n < B_volA := lock_c_effective_bound_as9 K hABC a b hb_pos hab R K_d S M
            B₁ B_p B₂ M₀ M₉₆ M₄₈₀ X_s X_S V B_volA (le_max_right _ _) hB₁_lt hBp_lt
            (le_max_right _ _) hB₂_lt hM₀ hM₉₆.le hM₄₈₀.le hR_v3 hXs₀.le hXS₀.le hV₀.le
            hB_rad_lt hB_niel_le n hodd hperf P
            (fun hC1 ↦ by have := hC1.1.1.1.1.1; omega)
            (fun q₀ hG1 ↦ hResC_g1_J n hodd hperf P q₀
              ⟨⟨⟨⟨⟨hG1.1.1.1.1.1, hG1.1.1.1.1.2.1, lt_of_le_of_lt hR₀_le hG1.1.1.1.1.2.2.1,
                hG1.1.1.1.1.2.2.2⟩, hG1.1.1.1.2⟩, hG1.1.1.2⟩, hG1.1.2⟩, hG1.2⟩
              hω4 hKd_lt_general)
            (fun q₀ hGt1 ↦ hResC_gt1_J n hodd hperf P q₀
              ⟨⟨⟨⟨⟨hGt1.1.1.1.1.1, hGt1.1.1.1.1.2.1, lt_of_le_of_lt hR₀_le hGt1.1.1.1.1.2.2.1,
                hGt1.1.1.1.1.2.2.2⟩, hGt1.1.1.1.2⟩, hGt1.1.1.2⟩, hGt1.1.2⟩, hGt1.2⟩
              hω4 hKd_lt_general)
            (Or.inr ⟨hα1, hω3⟩)
          exact hlt (lt_of_lt_of_le hvolA_lt hB_volA_le)
      · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
        obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
          dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
        have hn1 : n < B_volA :=
          Nat.cast_lt.mp (lt_of_lt_of_le hn_lt (le_trans hB_A₀.le (by exact_mod_cast hBA_le)))
        exact hlt (lt_of_lt_of_le hn1 hB_volA_le)
    · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
      · by_cases hrad : radical P.index ≤ R
        · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
            (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt n hodd hperf P hrad
          exact hlt (lt_of_lt_of_le (lt_of_le_of_lt hle hB_rad_lt) hB_volA_le)
        · have hn17 : 10 ^ 17 ≤ n := by
            by_contra h; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
          have hT1 := nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P
          have hrad8_262 : 2621440 * (radical n) ^ 8 < n ^ 5 :=
            (odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1
          have hrad50_31 : (radical n) ^ 50 < n ^ 31 :=
            odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P (Or.inl hα5)
          have hp_sq_le_m : P.p ^ 2 ≤ P.m :=
            le_trans (Nat.pow_le_pow_right P.hp_prime.pos (by omega : 2 ≤ P.α)) hp_lt.le
          have h35_rad : 759375 * (radical n) ^ 5 < n ^ 3 :=
            odd_perfect_radical_three_fifths_of_p_sq_le_m n hodd hperf P hp_sq_le_m
          have hmir_full : P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 := by
            have hm := (eulerPreimages_product_miracle_pure_nat P (eulerPreimages P)
              (Finset.filter_subset _ _)).2
            have hA_eq : eulerPreimagesValSum P (eulerPreimages P) = P.α :=
              (eulerPreimages_sum_factorization_and_card_bounds P).1
            rwa [hA_eq] at hm
          have hsplit3D : (P.α = 5 ∨ (eulerPreimages P).card ≤ K_p) →
              MvPolynomial.aeval (eulerPreimagesPoint P) (Poly_3D_base (eulerPreimages P).card) ≠ 0 ∧
              MvPolynomial.aeval (eulerPreimagesPoint P) (Poly_T19 (eulerPreimages P).card) ≠ 0 := by
            intro hcond
            have h := hne_3D hα5 hcond
            dsimp only [Poly_3D] at h
            rw [map_mul] at h
            exact mul_ne_zero_iff.mp h
          have hp8_if_5 : P.α = 5 → P.p ^ 8 ≤ P.m := by
            intro hα5_eq; by_contra hm8
            have hcard5 : (eulerPreimages P).card ≤ max K_p 5 := by
              have := (eulerPreimages_sum_factorization_and_card_bounds P).2.2.1
              exact le_trans (by omega : (eulerPreimages P).card ≤ 5) (le_max_right _ _)
            have hm5_lt : P.m ^ 5 < (P.p ^ P.α) ^ 8 := by
              have hpow5 : P.m ^ 5 < (P.p ^ 8) ^ 5 := Nat.pow_lt_pow_left (by omega) (by decide)
              rw [hα5_eq]; simpa only [← pow_mul, show 8 * 5 = 5 * 8 by decide] using hpow5
            have hn3D := (h3D n hodd hperf P hα5 hcard5 (hsplit3D (Or.inl hα5_eq)).1).2 hm5_lt
            exact hlt (lt_of_lt_of_le hn3D hB_3DC1_le)
          have hKp_clause : (eulerPreimages P).card ≤ K_p →
              (P.p ^ P.α) ^ 8 ≤ P.m ^ 5 ∧
              (9 ≤ P.α → (P.p ^ P.α) ^ 7 < P.m ^ 4) ∧
              (17 ≤ P.α → (P.p ^ P.α) ^ 11 < P.m ^ 6) := by
            intro hcardKp
            have hsp := hsplit3D (Or.inr hcardKp)
            have hp85 : (P.p ^ P.α) ^ 8 ≤ P.m ^ 5 := by
              by_contra hm5
              have hn3D := (h3D n hodd hperf P hα5 (le_trans hcardKp (le_max_left _ _)) hsp.1).2 (by omega)
              exact hlt (lt_of_lt_of_le hn3D hB_3DC1_le)
            have hT19_upg := hT19_JRB n hodd hperf P hcardKp hsp.2 (le_trans hB_T19_le hBn)
            exact ⟨hp85, hT19_upg.1, hT19_upg.2⟩
          exact hResC_alpha_ge5_J n hodd hperf P hα5 hp_lt (lt_of_le_of_lt hR₀_le (by omega))
            hn17 (kuhnel_omega_ge_six n hodd hperf) (m_ge_984555 n hodd hperf P)
            (hT1.2.1 hα5 hp_lt).2 hrad8_262 hrad50_31 h35_rad hKd_lt_general hp8_if_5 hKp_clause
            hmir_full (fun hk3 ↦ lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P hα5 hk3)
            (no_odd_perfect_all_m_factorization_eq_ten n hodd hperf P)
            (no_odd_perfect_all_m_factorization_eq_twelve n hodd hperf P)
            (no_odd_perfect_all_m_factorization_eq_sixteen n hodd hperf P)
            (no_odd_perfect_all_m_factorization_eq_seventeen n hodd hperf P)
      · by_cases hSp_le : P.α = 5 ∨ (eulerPreimages P).card ≤ K_p
        · have hcard_max : (eulerPreimages P).card ≤ max K_p 5 := by
            rcases hSp_le with hα5_eq | hKp
            · have := (eulerPreimages_sum_factorization_and_card_bounds P).2.2.1
              exact le_trans (by omega : (eulerPreimages P).card ≤ 5) (le_max_right _ _)
            · exact le_trans hKp (le_max_left _ _)
          have h3Db_ne : MvPolynomial.aeval (eulerPreimagesPoint P)
              (Poly_3D_base (eulerPreimages P).card) ≠ 0 := by
            have h := hne_3D hα5 hSp_le
            dsimp only [Poly_3D] at h
            rw [map_mul] at h
            exact (mul_ne_zero_iff.mp h).1
          have hn3D := (h3D n hodd hperf P hα5 hcard_max h3Db_ne).1 hm_lt
          exact hlt (lt_of_lt_of_le hn3D hB_3DB_le)
        · have hα_ne5 : P.α ≠ 5 := fun h ↦ hSp_le (Or.inl h)
          have hKp_lt : K_p < (eulerPreimages P).card := by
            by_contra hle; exact hSp_le (Or.inr (by omega))
          have hnB : n < B_volA := lock_b_effective_bound_as9 K hABC a b hb_pos hab R S B₁ B_p B₂ M₀
            M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ B_volA (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt
            hM₀ hM₉₆.le hM₁₉₂ hR_v3
            (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
            (le_trans hB_S₀.le (by exact_mod_cast hBS_le)) hB_rad_lt hB_s1s2_le hB_192_le n hodd hperf P
            (fun h ↦ hResB_not3_J n hodd hperf P
              ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1, h.1.1.1.1.2.2.1, h.1.1.1.1.2.2.2.1,
                lt_of_le_of_lt hR₀_le h.1.1.1.1.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2⟩,
                h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩ hKd_lt_general hKp_lt)
            (fun h ↦ hα_ne5 h.1.1.1.1.1)
            (fun h ↦ hResB_alpha_ge17_J n hodd hperf P
              ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1, h.1.1.1.1.2.2.1, h.1.1.1.1.2.2.2.1,
                h.1.1.1.1.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2.2.1,
                h.1.1.1.1.2.2.2.2.2.2.2.1, lt_of_le_of_lt hR₀_le h.1.1.1.1.2.2.2.2.2.2.2.2.1,
                h.1.1.1.1.2.2.2.2.2.2.2.2.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
              hKd_lt_general hKp_lt)
            hα5 hm_lt
          exact hlt (lt_of_lt_of_le hnB hB_volA_le)

/-! ### Volet C — Finitude globale unifiée v9 (4 variantes *abc*, 0 `Poly = 0`) & Filtre anti-*spoof* -/

/-- **[Volet C — Thm 7 : Finitude globale unifiée v9 sous les 4 variantes *abc* (zéro `Poly = 0`)]** :
Étend `CapturedV8` par la strate `CapturedPM` de `T22` (`lock_b_product_miracle_captured_finite_of_abc`)
et démontre la finitude de `CapturedV9` sous les 4 variantes d'*abc*. -/
theorem global_captured_odd_perfect_finite_v9_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (D M M₂ Q₁ Q R K_d S : ℕ) (S_p : Finset ℕ) :
    let CapturedV9 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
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
                (∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧ P.p ∣ q₀ ^ 2 + q₀ + 1))) ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          ((eulerPreimages P).card ≤ 2 ∨
           (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧ (eulerPreimages P).card = 3) ∨
           (P.α = 5 ∧ ∃ q ∈ eulerPreimages P,
             (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 ∧
             P.m.factorization q = 3) ∨
           (13 ≤ P.α ∧ P.p % 3 = 2 ∧ (eulerPreimages P).card ≤ 3) ∨
           (17 ≤ P.α ∧ P.p % 3 = 2 ∧ (eulerPreimages P).card ≤ 4) ∨
           (9 ≤ P.α ∧ ∃ q ∈ eulerPreimages P,
             29 * P.α + 77 ≤ 77 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p))) ∨
        (P.α = 1 ∧ omega P.index ≤ K_d ∧
          ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
            ∃ q ∈ P.index.primeFactors, ∃ c : ℕ, 1 ≤ c ∧
              σ 1 (r ^ (2 * P.m.factorization r)) = q ^ c) ∨
        (P.m < P.p ^ P.α ∧
          ((9 ≤ P.α ∧ P.p % 3 = 2) ∨
           (5 ≤ P.α ∧ 25 * P.α + 2352 ≤ 97 * eulerPreimagesWeightedScore P) ∨
           (P.α = 5 ∧ (3 ≤ eulerPreimagesValSum P (eulerPreimagesPureU P) ∨
                       5 ≤ eulerPreimagesValSum P (eulerPreimagesNotS P) ∨
                       25 ≤ eulerPreimagesWeightedScore P ∨
                       (∀ q ∈ eulerPreimages P, 6 ≤ P.m.factorization q)))))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV9.Finite) ∧
    (ABCConjectureStmt → CapturedV9.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedV9.Finite) ∧
    (BakerExplicitABCStmt → CapturedV9.Finite) := by
  intro CapturedV9
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV9.Finite := by
    intro K hABC
    have hv8 := (global_captured_odd_perfect_finite_v8_of_abc
      a b hb_pos hab D M M₂ Q₁ Q R K_d S S_p).1 K hABC
    have hPM := lock_b_product_miracle_captured_finite_of_abc.1 K hABC
    refine (hv8.union hPM).subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    rcases hcap with h1 | h2 | h3 | h4 | hω2 | hm0 | ht9_2 | ht9_3 | ht9_4 | hL1c |
        hCAc | hV3_1 | hV3_2 | hLB | hPP | hPM_c
    · exact Or.inl ⟨hodd, hperf, P, Or.inl h1⟩
    · exact Or.inl ⟨hodd, hperf, P, Or.inr (Or.inl h2)⟩
    · exact Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inl h3))⟩
    · exact Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
    · exact Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hω2))))⟩
    · exact Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm0)))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht9_2))))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht9_3)))))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht9_4))))))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL1c)))))))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCAc))))))))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hV3_1)))))))))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hV3_2))))))))))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hLB)))))))))))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hPP)))))))))))))⟩
    · exact Or.inr ⟨hodd, hperf, P, hPM_c⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as9 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Volet C — Thm 8 : Filtre anti-*spoof* v9 complet (`100 % ℕ`)]** :
Regroupe les filtres anti-*spoof* et témoins exacts de `AssemblyStatusV8`,
`LockBProductMiracleAndVoletA` (`T22`), et `KanoldUniformExponentsV2` (`T23`). -/
theorem descartesSpoof_assembly_status_v9_filter :
    (((let N := (spoofValue descartesSpoof).natAbs
       (N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧ N < 10 ^ 17) ∧
       (Nat.Prime 181 ∧ Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) ∧
       (1 + 2 * 3 ^ 7 = 5 ^ 4 * 7 ∧ ¬ (19 ∣ 819) ∧ ¬ (61 ∣ 819)) ∧
       (Nat.Prime 19531 ∧ 3 ∣ 19531 ^ 2 + 19531 + 1 ∧ 19 * 394 * 314 < 15 * 398 * 406) ∧
       (N ^ 5 < (spoofFormalBaseProduct descartesSpoof) ^ 8)) ∧
      ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
        ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
        ¬ Nat.Prime 22021 ∧
        ¬ (5 ∣ (spoofValue descartesSpoof).natAbs) ∧
        ¬ (17 ∣ (spoofValue descartesSpoof).natAbs) ∧
        ¬ (23 ∣ (spoofValue descartesSpoof).natAbs) ∧
        ¬ (29 ∣ (spoofValue descartesSpoof).natAbs) ∧
        ¬ (31 ∣ (spoofValue descartesSpoof).natAbs) ∧
        (∀ q ∈ ({3, 7, 11, 13, 19} : Finset ℕ),
          (spoofValue descartesSpoof).natAbs.factorization q = 2) ∧
        Nat.Prime 1806113 ∧
        Nat.Prime 211677855071 ∧
        211677855071 % 4 = 3 ∧
        σ 1 (11 ^ 10) = 15797 * 1806113) ∧
      (((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
          ¬ Nat.Prime 22021 ∧
          (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), (3003 : ℕ).factorization q = 1)) ∧
        (10 * 5 ^ 7 < 31 ^ 4 ∧ 31 ^ 4 < 32 * 5 ^ 7 ∧
          ¬ (25 ∣ 31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 1)) ∧
        (313 ^ 2 + 313 + 1 = 3 * 181 ^ 2 ∧ ¬ (313 ∣ 3 ^ 5 - 1)) ∧
        (21 * 336 = 42 * 168 ∧ 1008 + 42 * 352 = 48 * 329)) ∧
      (let N := (spoofValue descartesSpoof).natAbs
       let F := spoofFormalBaseProduct descartesSpoof
       (3 * 3003 ^ 2 < 403 * 22021 ^ 2 ∧
        614 * 3003 ^ 2 < 116467 * 22021 ^ 2 ∧
        7082 * 3003 ^ 2 < 1402843 * 22021 ^ 2) ∧
       (3072 * N ^ 5 < F ^ 8) ∧
       (N ^ 3 < 759375 * (radical N) ^ 5) ∧
       (radical N = 3480477 ∧ 3072 * (radical N) ^ 8 < N ^ 5 ∧ 1020 * (radical N) ^ 18 < N ^ 11))) ∧
     (((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021) ∧
       (819 = 3 ^ 2 * 7 * 13 ∧ 22021 + 1 = 2 * 91 * 11 ^ 2 ∧ (198585576189 : ℕ) < 2 ^ (4 ^ 6)) ∧
       (14 * 3578 - 1350 * 9 > 14 * 2708 ∧ 24 ^ 50 < (24 ^ 17) ^ 3)) ∧
     (let N := (spoofValue descartesSpoof).natAbs
      let F := spoofFormalBaseProduct descartesSpoof
      (1048576 * N ^ 5 < F ^ 8 ∧ N ^ 5 < 2097152 * F ^ 8 ∧ N ^ 31 < F ^ 50) ∧
      (radical N = 3480477 ∧ N ^ 5 < 16384 * (radical N) ^ 8 ∧
        146 * N ^ 5 < 2097152 * (radical N) ^ 8 ∧ N ^ 5 < 2621440 * (radical N) ^ 8) ∧
      ((radical N) ^ 50 < N ^ 31)) ∧
     ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
       ¬ Nat.Prime 22021 ∧
       ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
       (7 ∣ 3 ^ 2 - 3 + 1 ∧ 3 ∣ 7 ^ 2 + 7 + 1 ∧ ¬ (3 ^ 2 ∣ 7 ^ 2 + 7 + 1)) ∧
       (3 ∣ (13 - 1) / 4 ∧ 3 ^ 2 + 3 + 1 = 13) ∧
       (Nat.Prime 181 ∧ Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2)) ∧
     (((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
         ¬ Nat.Prime 22021 ∧
         ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
         ∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ q ^ 2 + q + 1)) ∧
       (Nat.Prime 13 ∧ Nat.Prime 61 ∧ 13 ^ 2 + 13 + 1 = 3 * 61 ∧
         3 ∣ 2 ^ 2 - 2 + 1 ∧ 13 ∣ 36 ^ 2 - 36 + 1) ∧
       (Nat.Prime 313 ∧ Nat.Prime 181 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2)) ∧
     (((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021) ∧
       (¬ (22021 ∣ 3 ^ 2 + 3 + 1) ∧ ¬ (22021 ∣ 7 ^ 2 + 7 + 1) ∧
         ¬ (22021 ∣ 11 ^ 2 + 11 + 1) ∧ ¬ (22021 ∣ 13 ^ 2 + 13 + 1)) ∧
       (13 ^ 2 + 13 + 1 = 3 * 61 ∧ 61 % 4 = 1 ∧ 61 + 1 = 2 * 31 * 1 ^ 2))) ∧
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
      (1 + 2 * 3 ^ 7 = 5 ^ 4 * 7 ∧ 7 ^ 5 * 210 ^ 6 ≤ 4375 ^ 5) ∧
      (Nat.Prime 181 ∧ Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) ∧
      (13 * 57 * 133 * 183 = 18035199 ∧ 18035199 < 2 * 3003 ^ 2) ∧
      (15 < 2 * 3 ^ 2 ∧ 2 * 1 ^ 2 ≤ 15 ∧ 1 * 3 * 5 * 7 = 105)) ∧
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
      ¬ Nat.Prime 22021 ∧
      ¬ (5 ∣ (spoofValue descartesSpoof).natAbs) ∧
      ¬ (23 ∣ (spoofValue descartesSpoof).natAbs) ∧
      (Nat.Prime 1093 ∧ Nat.Prime 368089 ∧ 1093 % 7 = 1 ∧ 368089 % 7 = 1) ∧
      (Nat.Prime 292661 ∧ Nat.Prime 307189 ∧ Nat.Prime 293459 ∧ Nat.Prime 299861)) :=
  ⟨descartesSpoof_assembly_status_v8_filter,
    descartesSpoof_and_lock_b_product_miracle_filter,
    descartesSpoof_kanold_uniform_exponents_v2_filter⟩

end Strategy.Proofs

end
