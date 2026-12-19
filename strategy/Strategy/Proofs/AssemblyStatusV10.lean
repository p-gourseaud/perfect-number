module

public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatusV9
public import Strategy.Proofs.LockCEoOneGOneVoletADeep
public import Strategy.Proofs.KanoldUniformExponentsV3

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
# Synthèse maîtresse v10 — Consolidation `T25a + T25b` (`AssemblyStatusV9` → `V10`)

Point d'entrée unifié de la bibliothèque `Strategy.Proofs` (zéro `sorry`, zéro `axiom`,
zéro `native_decide`, zéro nouvelle `instance` [`IMP-06`], strictement anti-`IMP-12`).

Consolide intégralement les nouvelles avancées depuis `AssemblyStatusV9.lean` :
1. **Volet 0 — Inconditionnel (`odd_perfect_unconditional_master_summary_v10`)** :
   - **`T25a` (`LockCEoOneGOneVoletADeep`, 100 % `ℕ`)** : pour `P.α = 1`, `e₀ = 1`, `g = 1`,
     `P.s ≠ 1` (`3 ≤ P.s`), `q₀ = 3 ∨ q₀ % 12 = 11`, somme des valuations `q₀`-adiques pur-`v`
     `≤ 1` (et `0` pour `q₀ ∈ {3, 11}`), et préimage forcée `q₁ ∈ P.index.primeFactors` ;
   - **`T25b` (`KanoldUniformExponentsV3`, 100 % `ℕ` / `ZMod`)** : trois classes infinies
     (`mod 35 = 17`, `mod 25 = 12` / `5^w`, `mod 51 = 25`) et cinq contradictions uniformes
     complètes zéro-branchement (`e_q ∈ {25, 31, 34, 49, 62}`).
2. **Volet A (`EffectiveABC` seul — zéro `Poly = 0`, 6 verrous v10)** :
   - Upgrade de `hR_v3` vers `hR_v10` (`M₀ ^ 33 ≤ 9 ^ 21 * M₀ ^ 33 ≤ R`, coût nul sur `B`) et
     resserrement des 6 prédicats résiduels `ResLock*V10` par `T25a` (`assembly_v9_e0_one_g_one_tight_bridge`)
     et `T25b` (`e_q ∉ {25, 31, 34, 49, 62}`).
3. **Volet B (`JointRadicalBoundStmt` SEUL — 5 verrous, zéro `Poly_plane`)** :
   - Enrichit les 5 verrous résiduels Volet B avec `T25a` (unconditionnel via `4 ≤ ω(d)`) et `T25b`.
4. **Volet C** : finitude globale unifiée **`CapturedV10`** (4 variantes *abc*, zéro `Poly = 0`) et
   filtre anti-*spoof* v10 (`descartesSpoof_assembly_status_v10_filter`).
-/

open scoped ArithmeticFunction.sigma
open Assumptions Strategy

public section

namespace Strategy.Proofs

/-! ### Prédicats transparents des 6 verrous résiduels resserrés v10 (Volet A) -/

/-- **Verrou B1 resserré v10 (`hResB_not3`)** : étend `ResLockBNot3V9` par les 5 exclusions
uniformes `T25b` (`e_q ∉ {25, 31, 34, 49, 62}`). -/
@[expose] def ResLockBNot3V10 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBNot3V9 a b R S n P ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False)

/-- **Verrou B2 resserré v10 (`hResB_alpha5`)** : étend `ResLockBAlpha5V9` par les 5 exclusions
uniformes `T25b` (`e_q ∉ {25, 31, 34, 49, 62}`). -/
@[expose] def ResLockBAlpha5V10 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBAlpha5V9 a b R S n P ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False)

/-- **Verrou B3 resserré v10 (`hResB_alpha_ge17`)** : étend `ResLockBAlphaGe17V9` par les 5 exclusions
uniformes `T25b` (`e_q ∉ {25, 31, 34, 49, 62}`). -/
@[expose] def ResLockBAlphaGe17V10 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBAlphaGe17V9 a b R S n P ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False)

/-- **Verrou C1 resserré v10 (`hResC_alpha_ge5_tight`)** : étend `ResLockCAlphaGe5V9` par les 5
exclusions uniformes `T25b` (`e_q ∉ {25, 31, 34, 49, 62}`). -/
@[expose] def ResLockCAlphaGe5V10 (a b R K_d S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockCAlphaGe5V9 a b R K_d S n P ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False)

/-- **Verrou C2 resserré v10 (`hResC_omega_ge3_g1_tight`)** : étend `ResLockCOmegaGe3G1V9` par
`T25a` (`assembly_v9_e0_one_g_one_tight_bridge.1` : `P.s ≠ 1`, `q₀ = 3 ∨ q₀ % 12 = 11`, somme pur-`v`
`≤ 1`, et scission `1 + 1` forcée à `ω(d) = 3`) et les 5 exclusions `T25b`. -/
@[expose] def ResLockCOmegaGe3G1V10 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  ResLockCOmegaGe3G1V9 R K_d M n P q₀ ∧
  (P.m.factorization q₀ = 1 →
    P.s ≠ 1 ∧ 3 ≤ P.s ∧ (q₀ = 3 ∨ q₀ % 12 = 11) ∧
    (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1 ∧
    (omega P.index = 3 →
      q₀ % 12 = 11 ∧
      (∀ q ∈ P.index.primeFactors, ¬ (q₀ ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)))) ∧
      ∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 ∧
        2 ≤ P.m.factorization q₁)) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False)

/-- **Verrou C3 resserré v10 (`hResC_omega_ge3_g_gt1_tight`)** : étend `ResLockCOmegaGe3GGt1V9` par
`T25a` (`assembly_v9_e0_one_g_one_tight_bridge.2`) et les 5 exclusions `T25b`. -/
@[expose] def ResLockCOmegaGe3GGt1V10 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  ResLockCOmegaGe3GGt1V9 R K_d M n P q₀ ∧
  (omega P.index = 3 → P.m.factorization q₀ = 1 →
    ∀ q ∈ P.index.primeFactors, 2 ≤ P.m.factorization q →
      ¬ (q₀ ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)))) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False)

/-! ### Auxiliaires privés (`_as10`) -/

private theorem exists_effective_abc_of_abc_as10 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem hR_v10_imp_v3_as10
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (M₀ M₉₆ M₄₈₀ R : ℕ)
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R) :
    max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := lt_trans hK_pos hM₀
  have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp hM₀_pos
  have hpow : M₀ ^ 17 ≤ M₀ ^ 33 := Nat.pow_le_pow_right hM₀_ge1 (by decide)
  have hmul : 9 ^ 21 * M₀ ^ 17 ≤ 9 ^ 21 * M₀ ^ 33 := Nat.mul_le_mul_left _ hpow
  have h1 : 9 ^ 21 * M₀ ^ 33 ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR_v10)
  have h2 : M₉₆ ^ 169 ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR_v10)
  have h3 : M₄₈₀ ^ 745 ≤ R := le_trans (le_max_right _ _) hR_v10
  exact max_le (max_le (le_trans hmul h1) h2) h3

private theorem hR_v10_imp_K24_pow33_as10
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (M₀ M₉₆ M₄₈₀ R : ℕ)
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R) :
    K (1 / 24) ^ 33 ≤ (R : ℝ) := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK_pow : K (1 / 24) ^ 33 ≤ (M₀ : ℝ) ^ 33 := pow_le_pow_left₀ hK_pos.le hM₀.le 33
  have hM_nat : M₀ ^ 33 ≤ R := by
    have h1 : M₀ ^ 33 ≤ 9 ^ 21 * M₀ ^ 33 := Nat.le_mul_of_pos_left _ (by decide)
    exact le_trans h1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR_v10))
  have hM_real : (M₀ : ℝ) ^ 33 ≤ (R : ℝ) := by exact_mod_cast hM_nat
  exact le_trans hK_pow hM_real

private theorem resLockBNot3V10_mono_R_as10 {a b R₀ R S n : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockBNot3V10 a b R S n P) : ResLockBNot3V10 a b R₀ S n P :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, h.1.1.1.1.1.2.2.1, h.1.1.1.1.1.2.2.2.1,
    lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2⟩,
    h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockBAlpha5V10_mono_R_as10 {a b R₀ R S n : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockBAlpha5V10 a b R S n P) : ResLockBAlpha5V10 a b R₀ S n P :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, h.1.1.1.1.1.2.2.1, h.1.1.1.1.1.2.2.2.1,
    h.1.1.1.1.1.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.2.1,
    lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.2.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.2.2.2⟩,
    h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockBAlphaGe17V10_mono_R_as10 {a b R₀ R S n : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockBAlphaGe17V10 a b R S n P) :
    ResLockBAlphaGe17V10 a b R₀ S n P :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, h.1.1.1.1.1.2.2.1, h.1.1.1.1.1.2.2.2.1,
    h.1.1.1.1.1.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.2.1,
    h.1.1.1.1.1.2.2.2.2.2.2.2.1, lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.2.2.2.2.2.2.1,
    h.1.1.1.1.1.2.2.2.2.2.2.2.2.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockCAlphaGe5V10_mono_R_as10 {a b R₀ R K_d S n : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockCAlphaGe5V10 a b R K_d S n P) :
    ResLockCAlphaGe5V10 a b R₀ K_d S n P :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.1,
    h.1.1.1.1.1.2.2.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockCOmegaGe3G1V10_mono_R_as10 {R₀ R K_d M n q₀ : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockCOmegaGe3G1V10 R K_d M n P q₀) :
    ResLockCOmegaGe3G1V10 R₀ K_d M n P q₀ :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.1,
    h.1.1.1.1.1.2.2.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockCOmegaGe3GGt1V10_mono_R_as10 {R₀ R K_d M n q₀ : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockCOmegaGe3GGt1V10 R K_d M n P q₀) :
    ResLockCOmegaGe3GGt1V10 R₀ K_d M n P q₀ :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.1,
    h.1.1.1.1.1.2.2.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-! ### Volet 0 — Synthèse inconditionnelle maîtresse v10 -/

/-- **[Volet 0 — Thm 1 : Synthèse inconditionnelle maîtresse v10 (0 *abc*, 0 `Poly = 0`)]** :
Agrège l'ensemble des bornes et obstructions **inconditionnelles** prouvées en Lean 4 :
- Toute la synthèse `odd_perfect_unconditional_master_summary_v9` (46 composantes exactes) ;
- **`T25a` (`LockCEoOneGOneVoletADeep`, 100 % `ℕ`)** : `P.s ≠ 1` (`3 ≤ P.s`), `q₀ = 3 ∨ q₀ % 12 = 11`,
  somme pur-`v` `≤ 1` (et `0` pour `q₀ ∈ {3, 11}`), et préimage forcée `q₁ ∈ P.index.primeFactors` ;
- **`T25b` (`KanoldUniformExponentsV3`, 100 % `ℕ` / `ZMod`)** : 3 classes infinies (`mod 35 = 17`,
  `mod 25 = 12` / `5^w`, `mod 51 = 25`) et 5 contradictions uniformes (`e_q ∈ {25, 31, 34, 49, 62}`). -/
theorem odd_perfect_unconditional_master_summary_v10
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
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False) ∧
    -- T25a (LockCEoOneGOneVoletADeep, 100 % ℕ) :
    (P.α = 1 → ∀ {q₀ : ℕ}, q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      P.m.factorization q₀ = 1 → eulerGeneratorCofactor P q₀ = 1 →
      P.s ≠ 1 ∧ 3 ≤ P.s ∧
      (q₀ = 3 ∨ q₀ % 12 = 11) ∧
      (q₀ = 3 → P.p = 13 ∧ P.s = 7 ∧ P.v = 1 ∧ ¬ (5 ∣ n) ∧ 5 ≤ omega P.index) ∧
      (omega P.index ≤ 4 → q₀ % 12 = 11 ∧ 11 ≤ q₀ ∧ ∀ r : ℕ, ¬ (q₀ ∣ r ^ 2 + r + 1))) ∧
    (P.α = 1 → ∀ {q₀ : ℕ}, q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      P.m.factorization q₀ = 1 → eulerGeneratorCofactor P q₀ = 1 →
      (∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
        ¬ (q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r)))) ∧
      (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1 ∧
      ((q₀ = 3 ∨ q₀ = 11) →
        (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
          (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 0) ∧
      (∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧
        q₀ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧
        (q₀ ≠ 3 → 2 ≤ P.m.factorization q₁))) ∧
    -- T25b (KanoldUniformExponentsV3, 100 % ℕ / ZMod) :
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17) →
      5 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧
      43 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors) ∧
    (((∀ q ∈ P.m.primeFactors, P.m.factorization q % 25 = 12) →
        5 ∣ n ∧ (5 ∈ P.m.primeFactors → 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors)) ∧
      ((∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 5 ^ w) →
        5 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧ 71 ∈ P.m.primeFactors ∧ P.p ≠ 5)) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q % 51 = 25) →
      3 ∈ P.m.primeFactors ∧ 1871 ∈ P.m.primeFactors ∧ 34511 ∈ P.m.primeFactors ∧ 17 ∣ n) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) ∧
    ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False) := by
  rcases odd_perfect_unconditional_master_summary_v9 n hodd hperf P with
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
     c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34,
     c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46⟩
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34,
    c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46,
    fun hα1 {_q₀} hq₀ hp_dvd he0 hg1 ↦
      alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀ hp_dvd he0 hg1,
    fun hα1 {_q₀} hq₀ hp_dvd he0 hg1 ↦
      alpha_one_e0_one_g_one_pure_v_val_sum_le_one hodd hperf P hα1 hq₀ hp_dvd he0 hg1,
    fun hm ↦ five_seven_eleven_fortythree_seventyone_mem_m_of_all_mod_thirtyfive_eq_seventeen
      hodd hperf P hm,
    five_eleven_seventyone_mem_m_of_all_mod_twentyfive_eq_twelve hodd hperf P,
    fun hm ↦ three_1871_34511_mem_m_and_seventeen_dvd_of_all_mod_fiftyone_eq_twentyfive
      hodd hperf P hm,
    fun hm ↦ no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P hm,
    fun hm ↦ no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P hm,
    fun hm ↦ no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P hm,
    fun hm ↦ no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P hm,
    fun hm ↦ no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P hm⟩

/-! ### Volet A — Réductions maîtresses v10 sous `EffectiveABC` seul (zéro `Poly = 0`, anti-`IMP-12`) -/

/-- **[Volet A — Thm 2 : Borne explicite v10 sous `EffectiveABC` seul (0 `Poly = 0`)]** :
Si les **6 verrous résiduels v10** sont exclus, alors **tout** nombre parfait impair vérifie `n < B`.
L'upgrade `hR_v10` (`M₀ ^ 33 ≤ 9 ^ 21 * M₀ ^ 33 ≤ R`) active `T25a` (`assembly_v9_e0_one_g_one_tight_bridge`)
à **coût nul sur `B`**. -/
theorem odd_perfect_lt_bound_of_effective_abc_and_locks_v10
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
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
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
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V10 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V10 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V10 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V10 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V10 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ → False) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
  have hR_v3 := hR_v10_imp_v3_as10 K hABC M₀ M₉₆ M₄₈₀ R hM₀ hR_v10
  have hR_K33 := hR_v10_imp_K24_pow33_as10 K hABC M₀ M₉₆ M₄₈₀ R hM₀ hR_v10
  exact odd_perfect_lt_bound_of_effective_abc_and_locks_v9 K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v3 hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192
    (fun n hodd hperf P h ↦ hResB_not3 n hodd hperf P
      ⟨h, no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩)
    (fun n hodd hperf P h ↦ hResB_alpha5 n hodd hperf P
      ⟨h, no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩)
    (fun n hodd hperf P h ↦ hResB_alpha_ge17 n hodd hperf P
      ⟨h, no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩)
    (fun n hodd hperf P h ↦ hResC_alpha_ge5 n hodd hperf P
      ⟨h, no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩)
    (fun n hodd hperf P q₀ h ↦ hResC_g1 n hodd hperf P q₀
      ⟨h, (assembly_v9_e0_one_g_one_tight_bridge K hABC R K_d M hR_K33 hodd hperf P).1 h,
        no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩)
    (fun n hodd hperf P q₀ h ↦ hResC_gt1 n hodd hperf P q₀
      ⟨h, (assembly_v9_e0_one_g_one_tight_bridge K hABC R K_d M hR_K33 hodd hperf P).2 h,
        no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩)

/-- **[Volet A — Thm 3 : Réduction maîtresse v10 sous `EffectiveABC` seul (anti-`IMP-12`, 0 `Poly = 0`)]** :
Sous `EffectiveABCConjectureStmt K` et une **unique** vérification finie `GoalNoOddPerfectBelowStmt B`,
réduit `OddPerfectTarget` aux 6 verrous v10. -/
theorem no_odd_perfect_of_effective_abc_and_locks_v10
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
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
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
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V10 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V10 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V10 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V10 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V10 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  fun n hodd hperf ↦ hBelow n
    (odd_perfect_lt_bound_of_effective_abc_and_locks_v10 K hABC a b hb_pos hab
      R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
      hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v10 hXs hXS hV
      hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192
      hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1 n hodd hperf)
    hodd hperf

/-- **[Volet A — Thm 4 : Variante `NTermABC` v10 (anti-`IMP-12`, 0 `Poly = 0`)]** :
Spécialise `no_odd_perfect_of_effective_abc_and_locks_v10` via `effective_abc_of_nterm_abc`. -/
theorem no_odd_perfect_of_nterm_abc_and_locks_v10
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
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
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
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V10 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V10 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V10 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V10 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V10 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  no_odd_perfect_of_effective_abc_and_locks_v10 (K 3) (effective_abc_of_nterm_abc K hNT)
    a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v10 hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192 hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1

/-- **[Volet A — Thm 5 : Majoration uniforme et finitude v10 sous Baker (0 `Poly = 0`)]** :
Sous `BakerExplicitABCStmt`, si les 6 verrous v10 sont exclus au-delà d'un seuil `R₀` quelconque,
il existe une borne uniforme `B` et l'ensemble des nombres parfaits impairs est fini. -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v10
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d S M : ℕ)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V10 a b R₀ S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V10 a b R₀ S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V10 a b R₀ S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V10 a b R₀ K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V10 R₀ K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V10 R₀ K_d M n P q₀ → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨K, hABC⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₁₉₂, hM₁₉₂⟩ := exists_nat_gt (K (1 / 192))
  obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239))
  obtain ⟨M₄₈₀, hM₄₈₀⟩ := exists_nat_gt (max (K (1 / 480)) 1)
  set R : ℕ := max R₀ (max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745))
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R := le_max_right _ _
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
  have hbound := odd_perfect_lt_bound_of_effective_abc_and_locks_v10 K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    (le_max_right _ _) (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _) (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    hM₀ hM₉₆.le hM₁₉₂ hM₂₃₉ hM₄₈₀.le hR_v10 hXs₀.le hXS₀.le hV₀.le
    (le_trans hB_A₀.le (by exact_mod_cast hBA_le))
    (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
    (le_trans hB_S₀.le (by exact_mod_cast hBS_le))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (fun n ho hp P h ↦ hResB_not3 n ho hp P (resLockBNot3V10_mono_R_as10 hR₀_le h))
    (fun n ho hp P h ↦ hResB_alpha5 n ho hp P (resLockBAlpha5V10_mono_R_as10 hR₀_le h))
    (fun n ho hp P h ↦ hResB_alpha_ge17 n ho hp P (resLockBAlphaGe17V10_mono_R_as10 hR₀_le h))
    (fun n ho hp P h ↦ hResC_alpha_ge5 n ho hp P (resLockCAlphaGe5V10_mono_R_as10 hR₀_le h))
    (fun n ho hp P q₀ h ↦ hResC_g1 n ho hp P q₀ (resLockCOmegaGe3G1V10_mono_R_as10 hR₀_le h))
    (fun n ho hp P q₀ h ↦ hResC_gt1 n ho hp P q₀ (resLockCOmegaGe3GGt1V10_mono_R_as10 hR₀_le h))
  exact ⟨⟨B, hbound⟩, (Set.finite_lt_nat B).subset fun n ⟨ho, hp⟩ ↦ hbound n ho hp⟩

/-! ### Volet B — Assemblage maître v10 sous `JointRadicalBoundStmt` SEUL (`5` verrous, zéro `Poly_plane`) -/

/-- **[Volet B — Thm 6 : Assemblage maître v10 sous `JointRadicalBoundStmt` SEUL (zéro `Poly_plane`)]** :
Sous l'**UNIQUE** hypothèse `hJ : JointRadicalBoundStmt` (sans `(K, hABC)` séparé),
il existe 6 familles polynomiales (avec **zéro `Poly_plane`**) et une borne uniforme `B : ℕ`,
tels que si les **5 verrous résiduels Volet B v10** (enrichis par `T25a` + `T25b`) sont exclus,
alors tout nombre parfait impair échappant aux hypersurfaces propres vérifie `n < B`. -/
theorem odd_perfect_bounded_of_joint_radical_and_five_locks_v10
    (hJ : JointRadicalBoundStmt)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d K_p S M : ℕ)
    (hResB_not3_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBNot3V10 a b R₀ S n P → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
    (hResB_alpha_ge17_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBAlphaGe17V10 a b R₀ S n P → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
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
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False) →
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) →
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) →
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) →
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) →
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False) → False)
    (hResC_g1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3G1V10 R₀ K_d M n P q₀ →
      4 ≤ omega P.index → K_d < omega P.index → False)
    (hResC_gt1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3GGt1V10 R₀ K_d M n P q₀ →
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
          n < B :=
  odd_perfect_bounded_of_joint_radical_and_five_locks_v9 hJ a b hb_pos hab R₀ K_d K_p S M
    (fun n hodd hperf P h hKd hKp ↦ hResB_not3_J n hodd hperf P
      ⟨h, no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩ hKd hKp)
    (fun n hodd hperf P h hKd hKp ↦ hResB_alpha_ge17_J n hodd hperf P
      ⟨h, no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩ hKd hKp)
    (fun n hodd hperf P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ↦
      hResC_alpha_ge5_J n hodd hperf P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
        (no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P)
        (no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P)
        (no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P)
        (no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P)
        (no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P))
    (fun n hodd hperf P q₀ hG1 hω4 hKd ↦
      let hv5 : ResLockCOmegaGe3G1V5 R₀ K_d M n P q₀ := hG1.1.1.1.1
      let hα1 : P.α = 1 := hv5.1
      let hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
      let hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
      let hg1 : eulerGeneratorCofactor P q₀ = 1 := hv5.2.2.2.2.2.2.2.2.2.2.1
      hResC_g1_J n hodd hperf P q₀
        ⟨hG1, fun he0 ↦
          let hT1 := alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀_m hp_dvd he0 hg1
          let hT2 := alpha_one_e0_one_g_one_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0 hg1
          ⟨hT1.1, hT1.2.1, hT1.2.2.1, hT2.2.1, fun hω3 ↦ absurd hω3 (by omega)⟩,
          no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
          no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
          no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
          no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
          no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩
        hω4 hKd)
    (fun n hodd hperf P q₀ hGt1 hω4 hKd ↦
      hResC_gt1_J n hodd hperf P q₀
        ⟨hGt1, fun hω3 _ _ _ _ ↦ absurd hω3 (by omega),
          no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
          no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
          no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
          no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
          no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩
        hω4 hKd)

/-! ### Volet C — Finitude globale unifiée v10 (4 variantes *abc*, 0 `Poly = 0`) & Filtre anti-*spoof* -/

/-- **[Volet C — Thm 7 : Finitude globale unifiée v10 sous les 4 variantes *abc* (zéro `Poly = 0`)]** :
Étend `CapturedV9` par la strate `S_cap` de `T25a` (`alpha_one_omega_three_e0_one_sq_preimage_finite_of_abc`)
et démontre la finitude de `CapturedV10` sous les 4 variantes d'*abc*. -/
theorem global_captured_odd_perfect_finite_v10_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (D M M₂ Q₁ Q R K_d S : ℕ) (S_p : Finset ℕ) :
    let CapturedV10 : Set ℕ :=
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
                       (∀ q ∈ eulerPreimages P, 6 ≤ P.m.factorization q))))) ∨
        (P.α = 1 ∧ omega P.index = 3 ∧
          ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            P.m.factorization q₀ = 1 ∧
            ∃ q₁ ∈ P.index.primeFactors,
              q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧
              (eulerGeneratorCofactor P q₀ = 1 ∨ 2 ≤ P.m.factorization q₁))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV10.Finite) ∧
    (ABCConjectureStmt → CapturedV10.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedV10.Finite) ∧
    (BakerExplicitABCStmt → CapturedV10.Finite) := by
  intro CapturedV10
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV10.Finite := by
    intro K hABC
    have hv9 := (global_captured_odd_perfect_finite_v9_of_abc
      a b hb_pos hab D M M₂ Q₁ Q R K_d S S_p).1 K hABC
    have hT25a := (alpha_one_omega_three_e0_one_sq_preimage_finite_of_abc.1 K hABC).2.2
    refine (hv9.union hT25a).subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    rcases hcap with h1 | h2 | h3 | h4 | hω2 | hm0 | ht9_2 | ht9_3 | ht9_4 | hL1c |
        hCAc | hV3_1 | hV3_2 | hLB | hPP | hPM_c | hT25a_c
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
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPP))))))))))))))⟩
    · exact Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hPM_c))))))))))))))⟩
    · exact Or.inr ⟨hodd, hperf, P, hT25a_c⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as10 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

set_option maxRecDepth 1024 in
/-- **[Volet C — Thm 8 : Filtre anti-*spoof* v10 complet (`100 % ℕ`)]** :
Regroupe les filtres anti-*spoof* et témoins exacts de `AssemblyStatusV9`,
`LockCEoOneGOneVoletADeep` (`T25a`), et `KanoldUniformExponentsV3` (`T25b`). -/
theorem descartesSpoof_assembly_status_v10_filter :
    ((((let N := (spoofValue descartesSpoof).natAbs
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
       (Nat.Prime 292661 ∧ Nat.Prime 307189 ∧ Nat.Prime 293459 ∧ Nat.Prime 299861))) ∧
    (((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
        ¬ Nat.Prime 22021 ∧
        ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
      (Nat.Prime 59 ∧ 59 % 12 = 11 ∧ Nat.Prime 3541 ∧
        59 ^ 2 + 59 + 1 = 3541 ∧ 59 ^ 2 + 59 + 2 = 2 * 1771 ∧ 1771 ≠ 1) ∧
      (3 ^ 2 + 3 + 1 = 13 ∧ 18 ^ 2 + 18 + 1 = 7 ^ 3)) ∧
    (((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
        ¬ Nat.Prime 22021 ∧
        ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
      (Nat.Prime 11 ∧ Nat.Prime 43 ∧ Nat.Prime 71 ∧ Nat.Prime 1871 ∧ Nat.Prime 34511 ∧
        5 ^ 5 - 1 = 4 * (11 * 71) ∧ 11 ^ 7 - 1 = 10 * (43 * 45319) ∧
        3 ^ 17 - 1 = 2 * (1871 * 34511)) ∧
      (2 * 25 + 1 = 3 * 17 ∧ 2 * 31 + 1 = 3 ^ 2 * 7 ∧ 2 * 34 + 1 = 3 * 23 ∧
        2 * 49 + 1 = 3 ^ 2 * 11 ∧ 2 * 62 + 1 = 5 ^ 3)) :=
  ⟨descartesSpoof_assembly_status_v9_filter,
    descartesSpoof_and_eo_one_g_one_volet_a_filter,
    descartesSpoof_kanold_uniform_exponents_v3_filter⟩

end Strategy.Proofs

end
