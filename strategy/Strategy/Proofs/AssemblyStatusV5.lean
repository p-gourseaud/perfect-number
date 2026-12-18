module

public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatusV4
public import Strategy.Proofs.CyclotomicValuations
public import Strategy.Proofs.LockBAlphaFiveAndPadicTight
public import Strategy.Proofs.LockCOmegaGeThreeTight
public import Strategy.Proofs.LockCJointRadicalTight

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
# Synthèse maîtresse v5 — Consolidation `Lots 1 + 2 + 3` (`45` modules, Volets A & B)

Point d'entrée unifié de la bibliothèque `Strategy.Proofs` (**45 modules**, zéro `sorry`, zéro `axiom`,
zéro `native_decide`, zéro nouvelle `instance` [`IMP-06`], strictement anti-`IMP-12`).

Sépare strictement les deux volets d'hypothèses :
- **Volet A (`EffectiveABC` seul — zéro hypersurface exceptionnelle `Poly = 0`)** :
  1. **Lot 1** ([CyclotomicValuations.lean], [LockBAlphaFiveAndPadicTight.lean]) :
     - brise le mur de genre 1 (Sprint 05) à `α = 5` en fermant `s₁ * s₂ ≤ S` (`p³⁸`) et
       `s₀ * s₂ ≤ S` (`p¹³`) à `ε = 1 / 24` (**sans augmenter `B_S` ni `X_S`**), imposant
       `S < sB ∧ S < s₁ * s₂ ∧ S < s₀ * s₂ ∧ S < s₀ * s₁ ∧ S ^ 3 < 81 * P.s ^ 2`,
       `P.p % 3 = 1 → 3 ∣ P.s ∧ ¬ 3 ∣ P.v ∧ sB = s₀ * s₁ ∧ S ^ 3 < P.s ^ 2`, et les formes normiques
       d'Eisenstein (`u² + uv + v²`, `4 · = A² + 3 B²`) ;
     - ajoute les critères **`Padic.log` LTE duaux** (`ℓ ∣ P.p - 1` et `ℓ ∣ P.p + 1`) sur les 3
       verrous Verrou B (`hResB_not3`, `hResB_alpha5`, `hResB_alpha_ge17`) ;
     - ajoute à `α = 5` sur `hResC_alpha_ge5_tight` les coupes `S < s₁ * s₂` et `S < s₀ * s₂`
       via le pont de Nielsen (sans augmenter `X_S`).
  2. **Lot 2 (`T12`)** ([LockCOmegaGeThreeTight.lean]) :
     - remplace `¬ IsLockCOmegaThreeCaptured P q₀` par **`¬ IsLockCOmegaThreeCapturedV2 P q₀`** sur
       `hResC_omega_ge3_g1_tight` et `hResC_omega_ge3_g_gt1_tight`, fermant **100 %** de
       `ω(d) = 3, q₀ = q_max, e₀ = 3, g = 1` (éliminant les 5 clauses résiduelles), **100 %** de
       `ω(d) = 3, q₀ = q_max, 5 ≤ e₀` pour **tout `g ≥ 1`** (y compris `1 < g_unram`), et **100 %**
       de `ω(d) = 3, q₀ < q_max, 2 ≤ e_max`.
- **Volet B (`EffectiveABC + JointRadicalBound`, hors hypersurfaces propres `Poly = 0`)** :
  3. **Lot 3** ([LockCJointRadicalTight.lean]) :
     - **Percée 3A** (`5 ≤ P.α ∧ ω(d) ≤ K_d`, indépendante de `ω(v)`) : effondre intégralement
       `hResC_alpha_ge5_tight` en **uniquement `K_d < omega P.index`**, et impose **`K_d < omega P.index`**
       sur les 3 verrous Verrou B ;
     - **Percée 3B** (`ω(d) ≤ K_d ∧ 5 ≤ e₀`, tout `q₀`, tout `g ≥ 1`) : élimine `5 ≤ e₀` sur
       `ω(d) ≤ K_d` dans `hResC_omega_ge3_g1_tight` et `hResC_omega_ge3_g_gt1_tight` ;
     - **Percée 3C** (`100 %` de `P.α = 1 ∧ ω(d) = 3 ∧ q₀ < q_max` hors UN SEUL `Poly_3C ≠ 0`) :
       force `q₀ = max(P.index.primeFactors)` dès `ω(d) = 3` dans les deux verrous Verrou C.
- **Volet C** : finitude globale unifiée **`CapturedV5`** (4 variantes *abc*, zéro `Poly = 0`) et
  filtre anti-*spoof* v5 (`descartesSpoof_assembly_status_v5_filter`).
-/

open scoped ArithmeticFunction.sigma
open Assumptions Strategy

public section

namespace Strategy.Proofs

/-! ### Prédicats transparents des 6 verrous résiduels resserrés v5 (Volet A) -/

/-- Critère dual `Padic.log` LTE (`ℓ ∣ P.p - 1` et `ℓ ∣ P.p + 1`) sur les deux demi-équations
`σ 1 (P.p ^ (k - 1)) = sA * x ^ 2` et `P.p ^ k + 1 = 2 * sB * y ^ 2` (`k = (P.α + 1) / 2`). -/
@[expose] def PadicDualLTECriteria {n : ℕ} (P : OddPerfectParams n) (sA sB x y : ℕ) : Prop :=
  (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ℓ ∣ P.p - 1 →
    ¬ ℓ ∣ sB ∧ ¬ ℓ ∣ y ∧
    (ℓ ∣ sA ↔ Odd (multiplicity ℓ ((P.α + 1) / 2))) ∧
    (¬ ℓ ∣ (P.α + 1) / 2 → ¬ ℓ ∣ sA ∧ ¬ ℓ ∣ x)) ∧
  (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ℓ ∣ P.p + 1 →
    ¬ ℓ ∣ sA ∧ ¬ ℓ ∣ x ∧
    (ℓ ∣ sB ↔ Odd (multiplicity ℓ (P.p + 1) + multiplicity ℓ ((P.α + 1) / 2))))

/-- **Verrou B1 resserré v5 (`hResB_not3`)** : ajoute `PadicDualLTECriteria` à `AssemblyStatusV4`. -/
@[expose] def ResLockBNot3V5 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  9 ≤ P.α ∧ ¬ (3 ∣ (P.α + 1) / 2) ∧ P.m < P.p ^ P.α ∧
  (P.p ^ P.α) ^ a < P.s ^ b ∧ R < radical P.index ∧
  10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 15 * P.s ≤ P.m ∧ 984555 ≤ P.m ∧ 19 ≤ bigOmega n ∧
  34453125 * (radical n) ^ 2 ≤ n ∧ (radical n) ^ 8 < n ^ 5 ∧
  ∃ sA sB x y : ℕ,
    0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
    σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
    P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
    P.s = sA * sB ∧ P.v = x * y ∧
    ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
    (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
    (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
    (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
    S < sA ∧ S < sB ∧
    PadicDualLTECriteria P sA sB x y

/-- **Verrou B2 resserré v5 (`hResB_alpha5`)** : ajoute la percée `s₁ * s₂ > S`, `s₀ * s₂ > S`,
`s₀ * s₁ > S`, `S ^ 3 < 81 * P.s ^ 2`, `gcd s₀ s₁ ∣ 3`, `P.p % 3 = 1 → 3 ∣ P.s ∧ S ^ 3 < P.s ^ 2`,
la descente d'Eisenstein et `PadicDualLTECriteria` à `AssemblyStatusV4`. -/
@[expose] def ResLockBAlpha5V5 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  P.α = 5 ∧ 13 ≤ P.p ∧ 3 ∣ P.m ∧ 3 ∣ n ∧ n % 36 = 9 ∧
  P.m < P.p ^ 5 ∧ (P.p ^ 5) ^ a < P.s ^ b ∧ R < radical P.index ∧
  10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 217 ≤ P.s ∧ 15 * P.s ≤ P.m ∧ 984555 ≤ P.m ∧
  19 ≤ bigOmega n ∧ 968877 * (radical n) ^ 2 ≤ n ∧ (radical n) ^ 8 < n ^ 5 ∧
  ∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
    0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
    Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
    (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
    P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
    sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
    219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧
    S < sB ∧ S < s₁ * s₂ ∧ S < s₀ * s₂ ∧ S < s₀ * s₁ ∧ S ^ 3 < 81 * P.s ^ 2 ∧
    Nat.gcd s₀ s₁ ∣ 3 ∧ sB * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁ ∧
    (P.p % 3 = 1 → 3 ∣ P.s ∧ ¬ 3 ∣ P.v ∧ sB = s₀ * s₁ ∧ S ^ 3 < P.s ^ 2) ∧
    (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81)) ∧
    (∃ u₁ v₁ : ℕ, s₁ = u₁ ^ 2 + u₁ * v₁ + v₁ ^ 2) ∧
    (∃ u₂ v₂ : ℕ, s₂ = u₂ ^ 2 + u₂ * v₂ + v₂ ^ 2) ∧
    (∃ u v : ℕ, s₁ * s₂ = u ^ 2 + u * v + v ^ 2) ∧
    PadicDualLTECriteria P s₂ sB z₂ y

/-- **Verrou B3 resserré v5 (`hResB_alpha_ge17`)** : ajoute la descente d'Eisenstein et
`PadicDualLTECriteria` à `AssemblyStatusV4`. -/
@[expose] def ResLockBAlphaGe17V5 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧ 13 ≤ P.p ∧ 3 ∣ P.m ∧ 3 ∣ n ∧ n % 36 = 9 ∧
  P.m < P.p ^ P.α ∧ (P.p ^ P.α) ^ a < P.s ^ b ∧ R < radical P.index ∧
  10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 217 ≤ P.s ∧ 15 * P.s ≤ P.m ∧ 984555 ≤ P.m ∧
  19 ≤ bigOmega n ∧ 34453125 * (radical n) ^ 2 ≤ n ∧ (radical n) ^ 8 < n ^ 5 ∧
  ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
    0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
    0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
    Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
    σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
    P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
    P.s = sA * sB ∧ P.v = x * y ∧
    219 ≤ s₁ * s₂ ∧ s₁ * s₂ ∣ 3 * P.s ∧ 5 * (s₁ * s₂) ≤ P.m ∧
    S < s₀ ∧ S < s₁ ∧ S < s₂ ∧ S < sA ∧ S < sB ∧
    (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81)) ∧
    (∃ u₁ v₁ : ℕ, s₁ = u₁ ^ 2 + u₁ * v₁ + v₁ ^ 2) ∧
    (∃ u₂ v₂ : ℕ, s₂ = u₂ ^ 2 + u₂ * v₂ + v₂ ^ 2) ∧
    (∃ u v : ℕ, s₁ * s₂ = u ^ 2 + u * v + v ^ 2) ∧
    PadicDualLTECriteria P sA sB x y

/-- **Verrou C1 resserré v5 (`hResC_alpha_ge5_tight`)** : ajoute à `P.α = 5` les coupes
`S < s₁ * s₂` et `S < s₀ * s₂` (via le pont de Nielsen à même `X_S`). -/
@[expose] def ResLockCAlphaGe5V5 (a b R K_d S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  5 ≤ P.α ∧ P.p ^ P.α < P.m ∧ R < radical P.index ∧
  10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 984555 ≤ P.m ∧ 1575289 ≤ P.index ∧
  (K_d < omega P.index ∨
    ((P.p ^ P.α) ^ a < P.s ^ b ∧
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
      (P.α = 5 →
        (∀ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ → 0 < s₂ → 0 < z₁ → 0 < z₂ →
          P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 → P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 → S < s₁ * s₂) ∧
        (∀ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ → 0 < s₂ → 0 < y₀ → 0 < z₂ →
          (P.p + 1) / 2 = s₀ * y₀ ^ 2 → P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 → S < s₀ * s₂)) ∧
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA) ∧
      (17 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
        (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ →
          (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 → S < s₀) ∧
        (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ →
          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
          S < s₁) ∧
        (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ →
          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
          S < s₂))))

/-- **Verrou C2 resserré v5 (`hResC_omega_ge3_g1_tight`)** : remplace `¬ IsLockCOmegaThreeCaptured`
par **`¬ IsLockCOmegaThreeCapturedV2`** (**T12** : ferme `e₀ = 3, g = 1`, `5 ≤ e₀`, et `q₀ < q_max, 2 ≤ e_max`). -/
@[expose] def ResLockCOmegaGe3G1V5 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  P.α = 1 ∧ P.p < P.m ∧ R < radical P.index ∧ 3 ≤ omega P.index ∧ 345 ≤ radical P.index ∧
  10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 984555 ≤ P.m ∧
  q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
  eulerGeneratorCofactor P q₀ = 1 ∧
  3315 ≤ nonGeneratorPart P q₀ ∧ 10989227 ≤ P.index ∧
  (P.m.factorization q₀ = 1 → 49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index) ∧
  (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index) ∧
  ¬ IsLockCOmegaThreeCapturedV2 P q₀ ∧
  (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < P.s)

/-- **Verrou C3 resserré v5 (`hResC_omega_ge3_g_gt1_tight`)** : remplace `¬ IsLockCOmegaThreeCaptured`
par **`¬ IsLockCOmegaThreeCapturedV2`** (**T12** : ferme `5 ≤ e₀` pour TOUT `g > 1`, y compris
`1 < g_unram`, et `q₀ < q_max, 2 ≤ e_max`). -/
@[expose] def ResLockCOmegaGe3GGt1V5 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  P.α = 1 ∧ P.p < P.m ∧ R < radical P.index ∧ 3 ≤ omega P.index ∧ 345 ≤ radical P.index ∧
  10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 984555 ≤ P.m ∧
  q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
  1 < eulerGeneratorCofactor P q₀ ∧
  3315 ≤ nonGeneratorPart P q₀ ∧ 32967681 ≤ P.index ∧
  (P.m.factorization q₀ = 1 →
    49725 ≤ nonGeneratorPart P q₀ ∧ 7417726881 ≤ P.index ∧
    ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) ∧
  (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 296709081 ≤ P.index) ∧
  (eulerGeneratorCofactor P q₀ = 3 → P.m.factorization q₀ = 1 ∧ q₀ % 12 = 1 ∧ P.p % 12 = 1) ∧
  (eulerGeneratorCofactor P q₀ = 5 → P.m.factorization q₀ = 2 ∧ q₀ % 5 = 1 ∧ P.p % 20 = 1) ∧
  ¬ IsLockCOmegaThreeCapturedV2 P q₀ ∧
  (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < eulerGeneratorCofactor P q₀ * P.s)

/-! ### Auxiliaires privés (`_as5`) -/

private theorem exists_effective_abc_of_abc_as5 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem real_lt_cube_of_lt_as5 {x M : ℝ} (hx : 1 ≤ x) (hlt : x < M) : x < M ^ 3 := by
  have hM1 : 1 < M := lt_of_le_of_lt hx hlt
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hMle : M ≤ M ^ 3 := by
    have : M ^ 3 = M * M ^ 2 := by ring
    nlinarith
  exact lt_of_lt_of_le hlt hMle

private theorem padic_dual_from_half_eqs_as5 {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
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

private theorem lock_b_effective_bound_as5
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
    (hResB_not3 : ResLockBNot3V5 a b R S n P → False)
    (hResB_alpha5 : ResLockBAlpha5V5 a b R S n P → False)
    (hResB_alpha_ge17 : ResLockBAlphaGe17V5 a b R S n P → False)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) :
    n < B := by
  -- Réutilise `odd_perfect_lt_bound_of_effective_abc_and_locks_v4` sur le verrou B en comblant
  -- uniquement les nouvelles clauses `Lot 1` (`s₁ * s₂ > S`, `s₀ * s₂ > S`, Eisenstein, `Padic.log`).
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
        exact Nat.cast_lt.mp (lt_of_lt_of_le (real_lt_cube_of_lt_as5 hn_rge1 hM_lt) hB_S)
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
          obtain ⟨s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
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
                have hpadic' := padic_dual_from_half_eqs_as5 P hα5 hs₂'_pos hsB'_pos hz₂'_pos hy'_pos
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
                  ⟨hα_eq5, hp13, h3m, h3n, hn36, hα_eq5 ▸ hm_lt, hα_eq5 ▸ hsb_lt, hR_lt,
                    hn17, hω6, h217, h15s, hm984, hΩ19, h968, hrad8,
                    s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
                    hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
                    hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, hF0', hF1', hF2', hB_fac', hsBy2',
                    hPs', hPv', h219'.1, h219'.2, hS_B, hS_12, hS_02, hS_c.1, hS_c.2.1,
                    hstruc.1, hstruc.2.1,
                    fun hp31 ↦ let h := hstruc.2.2.2.1 hp31; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 S hS_B hS_12 hS_02⟩,
                    hp32', hstruc.2.2.2.2.1, hstruc.2.2.2.2.2.2.1, hstruc.2.2.2.2.2.2.2.2.1, hpadic'⟩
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
                    have hα6 : P.α % 6 = 5 := by
                      have := P.hα4; rcases hk3 with ⟨r, hr⟩; omega
                    have hdiv6 : (P.α + 1) / 2 / 3 = (P.α + 1) / 6 := by omega
                    have heis := lock_b_alpha_mod_six_eq_five_eisenstein_descent P hα6
                      hs₁_pos hs₂_pos (hdiv6 ▸ hF1) (hdiv6 ▸ hF2)
                    have hpadic := padic_dual_from_half_eqs_as5 P hα5 hsA_pos hsB_pos hx_pos hy_pos
                      hsA_sf hsB_sf hA_fac hB_fac
                    exact hResB_alpha_ge17
                      ⟨hα_ge17, hk3, hp13, h3m, h3n, hn36, hm_lt, hsb_lt, hR_lt,
                        hn17, hω6, h217, h15s, hm984, hΩ19, h3445 (by omega), hrad8,
                        s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
                        hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos,
                        hx_pos, hy_pos, hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
                        hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv,
                        h219_5m.1, hs12_dvd, h219_5m.2,
                        Nat.lt_of_not_ge hs₀_le, Nat.lt_of_not_ge hs₁_le, Nat.lt_of_not_ge hs₂_le,
                        Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le, hp32_clause,
                        heis.1, heis.2.2.1, heis.2.2.2.2.1, hpadic⟩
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
            have hpadic := padic_dual_from_half_eqs_as5 P hα5 hsA_pos hsB_pos hx_pos hy_pos
              hsA_sf hsB_sf hA_fac hB_fac
            exact hResB_not3
              ⟨hα9, hk3, hm_lt, hsb_lt, hR_lt, hn17, hω6, h15s, hm984, hΩ19, h3445 hα9, hrad8,
                sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf,
                hA_fac, hB_fac, hPs, hPv, hT3_w.1, hT3_w.2.2.2.2.2.1,
                hT3_w.2.2.1, hT3_w.2.2.2.1, fun hk5 ↦ (hT3_w.2.2.2.2.2.2.1 hk5).2.2,
                Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le, hpadic⟩

private theorem lock_c_effective_bound_as5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hR_v2 : max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169) ≤ R)
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockCAlphaGe5V5 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3G1V5 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ → False)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hcond : (5 ≤ P.α ∧ P.p ^ P.α < P.m) ∨ (P.α = 1 ∧ 3 ≤ omega P.index)) :
    n < B := by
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
              refine hResC_alpha_ge5 n hodd hperf P ⟨hα5, hp_lt, hrad_gt, hn17, hω6, hm_ge, hd_ge,
                Or.inr ⟨by omega, ?_, ?_, ?_, ?_⟩⟩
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
        exact hResC_alpha_ge5 n hodd hperf P ⟨hα5, hp_lt, hrad_gt, hn17, hω6, hm_ge, hd_ge, Or.inl (by omega)⟩
    · have hp_lt : P.p < P.m :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mpr (by omega)
      obtain ⟨q₀, hq₀, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      by_cases hcap2 : IsLockCOmegaThreeCapturedV2 P q₀
      · exfalso
        have hrad_v2 := lock_c_omega_three_captured_v2_explicit_rad_bound
          K hABC M₀ M₉₆ hM₀ hM₉₆ n hodd hperf P q₀ hcap2
        exact absurd (le_trans (le_of_lt hrad_v2) hR_v2) hrad
      · by_cases hsm : omega P.index ≤ K_d ∧ 3 ≤ P.m.factorization q₀ ∧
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
          · refine hResC_g1 n hodd hperf P q₀
              ⟨hα1, hp_lt, hrad_gt, hω3, h345, hn17, hω6, hm_ge, hq₀, hp_dvd, hg1,
                hm₀_3315, hd_univ, he1_T2, he2_T2, hcap2, ?_⟩
            intro hKd he3; by_contra hle; exact hsm ⟨hKd, he3, by rw [hg1, one_mul]; omega⟩
          · have hg_gt1 : 1 < eulerGeneratorCofactor P q₀ := by omega
            refine hResC_gt1 n hodd hperf P q₀
              ⟨hα1, hp_lt, hrad_gt, hω3, h345, hn17, hω6, hm_ge, hq₀, hp_dvd, hg_gt1,
                hm₀_3315, (hT2.2.2.1 hg_gt1).1, ?_, ?_, ?_, ?_, hcap2, ?_⟩
            · intro he1
              have h1 := hT2.2.2.2.1 he1; have hobs := hT3.2.1 he1
              exact ⟨h1.1, h1.2.2.2 hg_gt1, hobs.2.1, hobs.2.2⟩
            · intro he2
              have h2 := hT2.2.2.2.2.1 he2; exact ⟨h2.1, h2.2.2.2 hg_gt1⟩
            · intro hg3; have h3 := hT3.2.2.2.1 hg3; exact ⟨h3.1, h3.2.1, h3.2.2.2.1⟩
            · intro hg5; have h5 := hT3.2.2.2.2 hg5; exact ⟨h5.1, h5.2.1, h5.2.2.2.1⟩
            · intro hKd he3; by_contra hle; exact hsm ⟨hKd, he3, by omega⟩

/-! ### Volet A — Réductions maîtresses v5 sous `EffectiveABC` seul (zéro `Poly = 0`, anti-`IMP-12`) -/

/-- **[Volet A — Thm 1 : Borne explicite v5 sous `EffectiveABC` seul (0 `Poly = 0`)]** :
Si les **6 verrous résiduels v5** (strictement resserrés par les Lots 1 & 2 : percée `s₁ * s₂`,
`s₀ * s₂` à `α = 5`, `Padic.log` dual, Eisenstein, et `¬ IsLockCOmegaThreeCapturedV2` **`T12`**)
sont exclus, alors **tout** nombre parfait impair vérifie `n < B`. -/
theorem odd_perfect_lt_bound_of_effective_abc_and_locks_v5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hR_v2 : max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169) ≤ R)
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
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V5 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V5 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V5 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V5 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V5 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ → False) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
  have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans (hABC (1 / 24) (by norm_num)).1 hM₀)
  have hR_M₀ : M₀ ^ 9 ≤ R := by
    have h1 : M₀ ^ 9 ≤ 9 ^ 21 * M₀ ^ 17 := by
      calc
        M₀ ^ 9 = 1 * M₀ ^ 9 := (one_mul _).symm
        _ ≤ 9 ^ 21 * M₀ ^ 17 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hM₀_ge1 (by decide))
    exact le_trans h1 (le_trans (le_max_left _ _) hR_v2)
  intro n hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · have hp_lt_m : P.p < P.m := by rwa [hα1, pow_one] at hp_lt
      have hω2_ge : 2 ≤ omega P.index :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt_m
      rcases (by omega : omega P.index = 2 ∨ 3 ≤ omega P.index) with hω2 | hω3
      · rcases alpha_one_omega_two_radical_bound_or_s1_s2 K hABC M₀ hM₀ n hodd hperf P hα1 hω2 with
          hrad_lt | hsurv
        · have hrad_le : radical P.index ≤ R := le_trans (le_of_lt hrad_lt) hR_M₀
          have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
            hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad_le
          exact lt_of_le_of_lt hle hB_rad
        · exact lt_of_lt_of_le
            (s1_s2_unified_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉ n hodd hperf P hα1 hω2 hsurv)
            hB_s1s2
      · exact lock_c_effective_bound_as5 K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆
          X_s X_S V B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hR_v2 hXs hXS hV hB_rad hB_niel
          hResC_alpha_ge5 hResC_g1 hResC_gt1 n hodd hperf P (Or.inr ⟨hα1, hω3⟩)
    · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
      obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
        dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
      exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_A)
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · exact lock_c_effective_bound_as5 K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆
        X_s X_S V B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hR_v2 hXs hXS hV hB_rad hB_niel
        hResC_alpha_ge5 hResC_g1 hResC_gt1 n hodd hperf P (Or.inl ⟨hα5, hp_lt⟩)
    · exact lock_b_effective_bound_as5 K hABC a b hb_pos hab R S B₁ B_p B₂ B
        hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_s hB_S hB_rad n hodd hperf P
        (hResB_not3 n hodd hperf P) (hResB_alpha5 n hodd hperf P) (hResB_alpha_ge17 n hodd hperf P)
        hα5 hm_lt

/-- **[Volet A — Thm 2 : Réduction maîtresse v5 sous `EffectiveABC` seul (anti-`IMP-12`, 0 `Poly = 0`)]** :
Sous `EffectiveABCConjectureStmt K` et une **unique** vérification finie `GoalNoOddPerfectBelowStmt B`,
réduit `OddPerfectTarget` aux 6 verrous v5 (Lots 1 + 2). -/
theorem no_odd_perfect_of_effective_abc_and_locks_v5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hR_v2 : max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169) ≤ R)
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
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V5 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V5 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V5 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V5 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V5 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  fun n hodd hperf ↦ hBelow n
    (odd_perfect_lt_bound_of_effective_abc_and_locks_v5 K hABC a b hb_pos hab
      R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ X_s X_S V B
      hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₂₃₉ hR_v2 hXs hXS hV
      hB_A hB_s hB_S hB_rad hB_niel hB_s1s2
      hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1 n hodd hperf)
    hodd hperf

/-- **[Volet A — Thm 3 : Variante `NTermABC` v5 (anti-`IMP-12`, 0 `Poly = 0`)]** :
Spécialise `no_odd_perfect_of_effective_abc_and_locks_v5` via `effective_abc_of_nterm_abc`. -/
theorem no_odd_perfect_of_nterm_abc_and_locks_v5
    (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K 3 (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K 3 (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K 3 (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K 3 (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K 3 (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₂₃₉ : K 3 (1 / 239) < (M₂₃₉ : ℝ))
    (hR_v2 : max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169) ≤ R)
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
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V5 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V5 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V5 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V5 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V5 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  no_odd_perfect_of_effective_abc_and_locks_v5 (K 3) (effective_abc_of_nterm_abc K hNT)
    a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₂₃₉ hR_v2 hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1

/-- **[Volet A — Thm 4 : Majoration uniforme et finitude v5 sous Baker (0 `Poly = 0`)]** :
Sous `BakerExplicitABCStmt`, si les 6 verrous v5 sont exclus au-delà d'un seuil `R₀` quelconque,
il existe une borne uniforme `B` et l'ensemble des nombres parfaits impairs est fini. -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v5
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d S M : ℕ)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V5 a b R₀ S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V5 a b R₀ S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V5 a b R₀ S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V5 a b R₀ K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V5 R₀ K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V5 R₀ K_d M n P q₀ → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨K, hABC⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239))
  set R : ℕ := max R₀ (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169))
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR_v2 : max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169) ≤ R := le_max_right _ _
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
  have hbound := odd_perfect_lt_bound_of_effective_abc_and_locks_v5 K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ M₉₆ M₂₃₉ X_s X_S V B
    (le_max_right _ _) (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _) (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    hM₀ hM₉₆.le hM₂₃₉ hR_v2 hXs₀.le hXS₀.le hV₀.le
    (le_trans hB_A₀.le (by exact_mod_cast hBA_le))
    (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
    (le_trans hB_S₀.le (by exact_mod_cast hBS_le))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
    (fun n ho hp P h ↦ hResB_not3 n ho hp P ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      lt_of_le_of_lt hR₀_le h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (fun n ho hp P h ↦ hResB_alpha5 n ho hp P ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, lt_of_le_of_lt hR₀_le h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2⟩)
    (fun n ho hp P h ↦ hResB_alpha_ge17 n ho hp P ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt hR₀_le h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩)
    (fun n ho hp P h ↦ hResC_alpha_ge5 n ho hp P ⟨h.1, h.2.1, lt_of_le_of_lt hR₀_le h.2.2.1,
      h.2.2.2⟩)
    (fun n ho hp P q₀ h ↦ hResC_g1 n ho hp P q₀ ⟨h.1, h.2.1, lt_of_le_of_lt hR₀_le h.2.2.1,
      h.2.2.2⟩)
    (fun n ho hp P q₀ h ↦ hResC_gt1 n ho hp P q₀ ⟨h.1, h.2.1, lt_of_le_of_lt hR₀_le h.2.2.1,
      h.2.2.2⟩)
  exact ⟨⟨B, hbound⟩, (Set.finite_lt_nat B).subset fun n ⟨ho, hp⟩ ↦ hbound n ho hp⟩

/-! ### Volet B — Assemblage maître v5 sous `EffectiveABC + JointRadicalBound` (hors `Poly = 0`) -/

/-- **[Volet B — Thm 5 : Assemblage `EffectiveABC + JointRadicalBound` (Percées 3A + 3B + 3C)]** :
Sous `JointRadicalBoundStmt` et `EffectiveABCConjectureStmt K`, il existe :
- une famille de polynômes non nuls `Poly_alpha5 k ∈ ℚ[X₀,…,X_k]` (**Percée 3A**, `5 ≤ α ∧ ω(d) ≤ K_d`),
- un unique polynôme non nul `Poly_3C ∈ ℚ[X₀, X₁, X₂]` (**Percée 3C**, `100 %` de `ω(d) = 3 ∧ q₀ < q_max`),
- une famille de polynômes non nuls `Poly_3B k ∈ ℚ[X₀,…,X_{k-1}]` (**Percée 3B**, `ω(d) ≤ K_d ∧ 5 ≤ e₀`),
- et une unique borne uniforme `B : ℕ`,
tels que si les **6 verrous résiduels Volet B** (où `hResC_alpha_ge5` s'effondre en **uniquement
`K_d < omega P.index`**, les 3 verrous Verrou B gagnent **`K_d < omega P.index`**, et les 2 verrous
Verrou C gagnent `ω(d) = 3 → q₀ = max(d.pf)` et `ω(d) ≤ K_d → e₀ ≤ 4`) sont exclus, alors tout
nombre parfait impair échappant aux hypersurfaces propres `Poly = 0` vérifie `n < B`. -/
theorem odd_perfect_bounded_of_effective_abc_and_joint_radical_and_locks_v5
    (hJ : JointRadicalBoundStmt)
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d S M : ℕ)
    (hResB_not3_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBNot3V5 a b R₀ S n P → K_d < omega P.index → False)
    (hResB_alpha5_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBAlpha5V5 a b R₀ S n P → K_d < omega P.index → False)
    (hResB_alpha_ge17_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBAlphaGe17V5 a b R₀ S n P → K_d < omega P.index → False)
    (hResC_alpha_ge5_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      5 ≤ P.α → P.p ^ P.α < P.m → R₀ < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m → 1575289 ≤ P.index →
      K_d < omega P.index → False)
    (hResC_g1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3G1V5 R₀ K_d M n P q₀ →
      (omega P.index = 3 → ∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      (omega P.index ≤ K_d → P.m.factorization q₀ ≤ 4) → False)
    (hResC_gt1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3GGt1V5 R₀ K_d M n P q₀ →
      (omega P.index = 3 → ∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      (omega P.index ≤ K_d → P.m.factorization q₀ ≤ 4) → False) :
    ∃ (Poly_alpha5 : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_3C : MvPolynomial (Fin 3) ℚ)
      (Poly_3B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (B : ℕ),
      (∀ k, Poly_alpha5 k ≠ 0) ∧ Poly_3C ≠ 0 ∧ (∀ k, Poly_3B k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ),
          Function.Injective q →
          Finset.image q Finset.univ = P.index.primeFactors →
          (5 ≤ P.α → k ≤ K_d →
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly_alpha5 k) ≠ 0) →
          (P.α = 1 → ∀ hk3 : k = 3,
            MvPolynomial.aeval
              (fun i : Fin 3 ↦ (1 : ℚ) / ((q (Fin.cast hk3.symm i) : ℚ) ^
                (2 * P.m.factorization (q (Fin.cast hk3.symm i)) + 1)))
              Poly_3C ≠ 0) →
          (P.α = 1 → k ≤ K_d →
            MvPolynomial.aeval
              (fun i : Fin k ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)))
              (Poly_3B k) ≠ 0) →
          n < B := by
  classical
  -- Percée 3A (`5 ≤ α ∧ ω(d) ≤ K_d`)
  obtain ⟨Poly_alpha5, B_3A, hP3A_ne, h3A⟩ := lock_c_alpha_ge_five_bounded_omega_d_bound hJ K_d
  -- Percée 3C (`α = 1 ∧ ω(d) = 3 ∧ q₀ < q_max`)
  obtain ⟨Poly_3C, _, B_3C, hP3C_ne, h3C⟩ :=
    lock_c_omega_three_non_max_complete_of_effective_abc_and_joint_radical hJ K hABC
  -- Percée 3B (`α = 1 ∧ ω(d) ≤ K_d ∧ 5 ≤ e₀`)
  let Poly_3B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ := fun k ↦
    (lock_c_any_k_e0_ge_five_effective_abc_and_joint_radical hJ K hABC k).choose
  let M_3B : ℕ → ℝ := fun k ↦
    (lock_c_any_k_e0_ge_five_effective_abc_and_joint_radical hJ K hABC k).choose_spec.choose
  let B_3B_fn : ℕ → ℕ := fun k ↦
    (lock_c_any_k_e0_ge_five_effective_abc_and_joint_radical hJ K hABC k).choose_spec.choose_spec.choose
  have h3B_spec : ∀ k, Poly_3B k ≠ 0 ∧ 1 ≤ M_3B k ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        5 ≤ P.m.factorization (q i₀) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)))
          (Poly_3B k) ≠ 0 →
        (q i₀ : ℝ) ^ (2 * P.m.factorization (q i₀) + 1) < M_3B k ^ 270 ∧
        (q i₀ : ℝ) < M_3B k ^ 25 ∧
        ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * P.m.factorization (q j) - 1) : ℕ) : ℝ) < M_3B k ^ 35 ∧
        (radical P.index : ℝ) < M_3B k ^ 60 ∧
        n < B_3B_fn k :=
    fun k ↦ (lock_c_any_k_e0_ge_five_effective_abc_and_joint_radical hJ K hABC k).choose_spec.choose_spec.choose_spec
  set B_3B : ℕ := (Finset.range (K_d + 1)).sup B_3B_fn
  -- Paramètres Volet A pour `EffectiveABC`
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239))
  set R : ℕ := max R₀ (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169))
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR_v2 : max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169) ≤ R := le_max_right _ _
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
  set B : ℕ := max B_volA (max B_3A (max B_3C B_3B))
  have hB_volA_le : B_volA ≤ B := le_max_left _ _
  have hB_3A_le : B_3A ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_3C_le : B_3C ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hB_3B_le : B_3B ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Poly_alpha5, Poly_3C, Poly_3B, B, hP3A_ne, hP3C_ne, fun k ↦ (h3B_spec k).1,
    fun n hodd hperf P k q hq_inj hq_img hne_3A hne_3C hne_3B ↦ ?_⟩
  have hω_eq : omega P.index = k := by
    unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  by_cases hlt : n < B
  · exact hlt
  · exfalso
    -- Tout contre-exemple `B ≤ n` tombe forcément dans l'un des 6 verrous Volet A ; on applique
    -- alors 3A, 3B ou 3C selon la strate pour contredire `B ≤ n` ou clore par les 6 verrous Volet B !
    have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans (hABC (1 / 24) (by norm_num)).1 hM₀)
    have hR_M₀ : M₀ ^ 9 ≤ R := by
      have h1 : M₀ ^ 9 ≤ 9 ^ 21 * M₀ ^ 17 := by
        calc
          M₀ ^ 9 = 1 * M₀ ^ 9 := (one_mul _).symm
          _ ≤ 9 ^ 21 * M₀ ^ 17 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hM₀_ge1 (by decide))
      exact le_trans h1 (le_trans (le_max_left _ _) hR_v2)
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
    -- Si `5 ≤ P.α ∧ k ≤ K_d`, Percée 3A donne immédiatement `n < B_3A ≤ B` !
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
        · -- `P.α = 1 ∧ 3 ≤ ω(d)` : on utilise `lock_c_effective_bound_as5` sur le seul `(n, P)` !
          have hvolA_lt : n < B_volA := by
            by_cases hrad : radical P.index ≤ R
            · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
                (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt n hodd hperf P hrad
              exact lt_of_le_of_lt hle hB_rad_lt
            · have hrad_gt : R < radical P.index := by omega
              have hrad_gt0 : R₀ < radical P.index := lt_of_le_of_lt hR₀_le hrad_gt
              have hn17 : 10 ^ 17 ≤ n := by
                by_contra h; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
              have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
              have hm_ge : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
              obtain ⟨q₀, hq₀, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
              have hq₀_d : q₀ ∈ P.index.primeFactors := by
                have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.1
                exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀, hd,
                  (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩
              have hq₀_img : q₀ ∈ Finset.image q Finset.univ := hq_img.symm ▸ hq₀_d
              obtain ⟨i₀, -, hi₀_eq⟩ := Finset.mem_image.mp hq₀_img
              -- Si `ω(d) = 3` et `∃ r ∈ d.pf, q₀ < r` → Percée 3C donne `n < B_3C ≤ B` !
              have hmax_if_3 : omega P.index = 3 → ∀ r ∈ P.index.primeFactors, r ≤ q₀ := by
                intro hω3_eq r hr
                by_contra hgt
                have hk3 : k = 3 := hω_eq.symm.trans hω3_eq
                let q3 : Fin 3 → ℕ := fun i ↦ q (Fin.cast hk3.symm i)
                have hq3_inj : Function.Injective q3 := fun x y hxy ↦
                  (Fin.cast_injective hk3.symm) (hq_inj hxy)
                have hq3_img : Finset.image q3 Finset.univ = P.index.primeFactors := by
                  rw [← hq_img]; ext x
                  simp only [Finset.mem_image, Finset.mem_univ, true_and, q3]
                  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk3.symm i, hi⟩,
                    fun ⟨i, hi⟩ ↦ ⟨Fin.cast hk3 i, by simpa using hi⟩⟩
                let i₀' : Fin 3 := Fin.cast hk3 i₀
                have hi₀'_eq : q3 i₀' = q₀ := by dsimp only [q3, i₀']; simpa using hi₀_eq
                have hr_img : r ∈ Finset.image q3 Finset.univ := hq3_img.symm ▸ hr
                obtain ⟨j_gt, -, hj_eq⟩ := Finset.mem_image.mp hr_img
                have hn3C := (h3C n hodd hperf P q3 i₀' hα1 hq3_inj hq3_img
                  (by dsimp only; rwa [hi₀'_eq]) ⟨j_gt, by omega⟩ (hne_3C hα1 hk3)).2
                exact hlt (lt_of_lt_of_le hn3C hB_3C_le)
              -- Si `ω(d) ≤ K_d` et `5 ≤ e₀` → Percée 3B donne `n < B_3B ≤ B` !
              have he0_le_4 : omega P.index ≤ K_d → P.m.factorization q₀ ≤ 4 := by
                intro hKd
                by_contra h5
                have hk_le : k ≤ K_d := hω_eq ▸ hKd
                have hn3B := ((h3B_spec k).2.2 n hodd hperf P q i₀ hα1 hq_inj hq_img
                  (hi₀_eq.symm ▸ hp_dvd) (by rw [hi₀_eq]; omega) (hne_3B hα1 hk_le)).2.2.2.2
                have hle_sup : B_3B_fn k ≤ B_3B :=
                  Finset.le_sup (f := B_3B_fn) (Finset.mem_range.mpr (by omega))
                exact hlt (lt_of_lt_of_le (lt_of_lt_of_le hn3B hle_sup) hB_3B_le)
              -- Reste : Volet A (`IsLockCOmegaThreeCapturedV2` ou `g*s ≤ M` ou verrou B-renforcé)
              by_cases hcap2 : IsLockCOmegaThreeCapturedV2 P q₀
              · exfalso
                have hrad_v2 := lock_c_omega_three_captured_v2_explicit_rad_bound
                  K hABC M₀ M₉₆ hM₀ hM₉₆.le n hodd hperf P q₀ hcap2
                exact absurd (le_trans (le_of_lt hrad_v2) hR_v2) hrad
              · by_cases hsm : omega P.index ≤ K_d ∧ 3 ≤ P.m.factorization q₀ ∧
                    eulerGeneratorCofactor P q₀ * P.s ≤ M
                · have hT1 := nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P
                  have hn_lt := (hT1.2.2 K hABC |>.2.2 K_d M V hα1 hsm.1 hV₀.le q₀ hq₀ hp_dvd
                    hsm.2.1 hsm.2.2).2
                  exact lt_of_lt_of_le hn_lt (le_trans (le_max_right _ _) hB_niel_le)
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
                  · refine hResC_g1_J n hodd hperf P q₀
                      ⟨hα1, hp_lt_m, hrad_gt0, hω3, h345, hn17, hω6, hm_ge, hq₀, hp_dvd, hg1,
                        hm₀_3315, hd_univ, he1_T2, he2_T2, hcap2, ?_⟩ hmax_if_3 he0_le_4
                    intro hKd he3; by_contra hle; exact hsm ⟨hKd, he3, by rw [hg1, one_mul]; omega⟩
                  · have hg_gt1 : 1 < eulerGeneratorCofactor P q₀ := by omega
                    refine hResC_gt1_J n hodd hperf P q₀
                      ⟨hα1, hp_lt_m, hrad_gt0, hω3, h345, hn17, hω6, hm_ge, hq₀, hp_dvd, hg_gt1,
                        hm₀_3315, (hT2.2.2.1 hg_gt1).1, ?_, ?_, ?_, ?_, hcap2, ?_⟩ hmax_if_3 he0_le_4
                    · intro he1; have h1 := hT2.2.2.2.1 he1; have hobs := hT3.2.1 he1
                      exact ⟨h1.1, h1.2.2.2 hg_gt1, hobs.2.1, hobs.2.2⟩
                    · intro he2; have h2 := hT2.2.2.2.2.1 he2; exact ⟨h2.1, h2.2.2.2 hg_gt1⟩
                    · intro hg3; have h3 := hT3.2.2.2.1 hg3; exact ⟨h3.1, h3.2.1, h3.2.2.2.1⟩
                    · intro hg5; have h5 := hT3.2.2.2.2 hg5; exact ⟨h5.1, h5.2.1, h5.2.2.2.1⟩
                    · intro hKd he3; by_contra hle; exact hsm ⟨hKd, he3, by omega⟩
          exact hlt (lt_of_lt_of_le hvolA_lt hB_volA_le)
      · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
        obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
          dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
        have hn1 : n < B_volA :=
          Nat.cast_lt.mp (lt_of_lt_of_le hn_lt (le_trans hB_A₀.le (by exact_mod_cast hBA_le)))
        exact hlt (lt_of_lt_of_le hn1 hB_volA_le)
    · -- `5 ≤ P.α` : d'abord, si `k ≤ K_d`, Percée 3A clôt IMMÉDIATEMENT (Verrou B ET Verrou C) !
      by_cases hk_le : k ≤ K_d
      · have hn3A := h3A n hodd hperf P k q hα5 hk_le hq_inj hq_img (hne_3A hα5 hk_le)
        exact hlt (lt_of_lt_of_le hn3A hB_3A_le)
      · have hKd_lt : K_d < omega P.index := by omega
        rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
        · -- `5 ≤ P.α ∧ P.p ^ P.α < P.m` avec `K_d < omega P.index` : `hResC_alpha_ge5_J` !
          by_cases hrad : radical P.index ≤ R
          · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
              (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt n hodd hperf P hrad
            exact hlt (lt_of_lt_of_le (lt_of_le_of_lt hle hB_rad_lt) hB_volA_le)
          · have hn17 : 10 ^ 17 ≤ n := by
              by_contra h; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
            have hT1 := nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P
            exact hResC_alpha_ge5_J n hodd hperf P hα5 hp_lt (lt_of_le_of_lt hR₀_le (by omega))
              hn17 (kuhnel_omega_ge_six n hodd hperf) (m_ge_984555 n hodd hperf P)
              (hT1.2.1 hα5 hp_lt).2 hKd_lt
        · -- `5 ≤ P.α ∧ P.m < P.p ^ P.α` avec `K_d < omega P.index` : Verrou B renforcé !
          have hnB : n < B_volA := lock_b_effective_bound_as5 K hABC a b hb_pos hab R S B₁ B_p B₂ B_volA
            (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt
            (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
            (le_trans hB_S₀.le (by exact_mod_cast hBS_le)) hB_rad_lt n hodd hperf P
            (fun h ↦ hResB_not3_J n hodd hperf P ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
              lt_of_le_of_lt hR₀_le h.2.2.2.2.1, h.2.2.2.2.2⟩ hKd_lt)
            (fun h ↦ hResB_alpha5_J n hodd hperf P ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
              h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, lt_of_le_of_lt hR₀_le h.2.2.2.2.2.2.2.1,
              h.2.2.2.2.2.2.2.2⟩ hKd_lt)
            (fun h ↦ hResB_alpha_ge17_J n hodd hperf P ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
              h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
              lt_of_le_of_lt hR₀_le h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩ hKd_lt)
            hα5 hm_lt
          exact hlt (lt_of_lt_of_le hnB hB_volA_le)

/-! ### Volet C — Finitude globale unifiée v5 (4 variantes *abc*, 0 `Poly = 0`) & Filtre anti-*spoof* -/

/-- **[Volet C — Thm 6 : Finitude globale unifiée v5 sous les 4 variantes *abc* (zéro `Poly = 0`)]** :
Étend strictement `CapturedV4` en ajoutant :
- les deux nouvelles strates Verrou B / Nielsen à `α = 5` (`s₁ * s₂ ≤ S` et `s₀ * s₂ ≤ S`, Lot 1) ;
- toute la réunion **`CapturedT12`** (`IsLockCOmegaThreeCapturedV2` + `T12.1` `k + 1 ≤ 2 e_max` +
  `T12.3` `3 k + 3 ≤ 2 e₀` pour **tout `g ≥ 1`**, Lot 2). -/
theorem global_captured_odd_perfect_finite_v5_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (D M M₂ Q₁ Q R K_d S : ℕ) (S_p : Finset ℕ) :
    let CapturedV5 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        -- (1) Toute la strate `CapturedV4` (Lock A, `rad(d) ≤ R`, friable, Verrou B v4, `ω(d) = 2`, `T9`)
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
        -- (2) Nouvelles strates Lot 1 : paires `s₁ * s₂ ≤ S` et `s₀ * s₂ ≤ S` à `α = 5`
        (P.α = 5 ∧ (P.m < P.p ^ 5 ∨ omega P.index ≤ K_d) ∧
          ((∃ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
              P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ s₁ * s₂ ≤ S) ∨
           (∃ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₂ ∧
              (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ s₀ * s₂ ≤ S))) ∨
        -- (3) Nouvelles strates Lot 2 (`T12`) : `IsLockCOmegaThreeCapturedV2` + `T12.1` + `T12.3`
        (∃ q₀ : ℕ, IsLockCOmegaThreeCapturedV2 P q₀) ∨
        (P.α = 1 ∧ 2 ≤ omega P.index ∧ omega P.index ≤ K_d ∧
          ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            ((∃ q_max ∈ P.index.primeFactors,
                (∀ q ∈ P.index.primeFactors, q ≤ q_max) ∧
                q_max ≠ q₀ ∧ omega P.index + 1 ≤ 2 * P.m.factorization q_max) ∨
             ((∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧
                3 * omega P.index + 3 ≤ 2 * P.m.factorization q₀)))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV5.Finite) ∧
    (ABCConjectureStmt → CapturedV5.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedV5.Finite) ∧
    (BakerExplicitABCStmt → CapturedV5.Finite) := by
  intro CapturedV5
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV5.Finite := by
    intro K hABC
    have hv4 := (global_captured_odd_perfect_finite_v4_of_abc
      a b hb_pos hab D M M₂ Q₁ Q R K_d S S_p).1 K hABC
    have hL1 := (alpha_five_pairwise_nielsen_and_finite_of_abc K_d S).2.1 K hABC
    have hL2 := (lock_c_t12_captured_finite_of_abc K_d).1 K hABC
    refine ((hv4.union hL1).union hL2).subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    rcases hcap with h1 | h2 | h3 | h4 | hω2 | hm0 | ht9_2 | ht9_3 | ht9_4 | hL1c | hT12_1 | hT12_2
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inl h1⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inl h2)⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inl h3))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hω2))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm0)))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht9_2)))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht9_3))))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht9_4))))))))⟩)
    · exact Or.inl (Or.inr ⟨hodd, hperf, P, hL1c⟩)
    · exact Or.inr ⟨hodd, hperf, P, Or.inl hT12_1⟩
    · exact Or.inr ⟨hodd, hperf, P, Or.inr hT12_2⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as5 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Volet C — Thm 7 : Filtre anti-*spoof* v5 complet (`IMP-04` / `IMP-13`)]** :
Certifie symboliquement `descartesSpoof` et tous les témoins critiques des Lots 1, 2, 3 et v4
(`p = 313`, `p = 17`, `G = 25`, `45^10 * 30 < 64^10`, `q₁ = 3, q₀ = 13, q₃ ≥ 19`). -/
theorem descartesSpoof_assembly_status_v5_filter :
    let N := (spoofValue descartesSpoof).natAbs
    (N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧ N < 10 ^ 17) ∧
    (313 ^ 2 + 313 + 1 = 3 * 181 ^ 2 ∧
      16 * (313 * 156 * 157 * 1993 * 7 * 3 * 181) ^ 2 < 313 ^ 10 * (1993 * 3) ∧
      8 * (313 * 156 * (313 ^ 2 - 313 + 1) * 157 * 1 * 3 * 181) ^ 2 < 313 ^ 11 * (157 * 3)) ∧
    (Nat.gcd (5 ^ 3) (19 * (5 - 1) - 1) = 25 ∧ 45 ^ 10 * 30 < 64 ^ 10) ∧
    (18 ^ 2 + 18 + 1 < 27 * 13 ∧ 13 ^ 3 < (3 * 19) ^ 2 ∧ 2 * 31 ^ 2 ≤ 5 ^ 5) := by
  have hv4 := descartesSpoof_assembly_status_v4_filter
  have hL1 := descartesSpoof_and_alpha_five_pairwise_filter
  have hL2 := descartesSpoof_and_t12_filter
  have hL3 := descartesSpoof_and_joint_radical_tight_filter
  exact ⟨⟨hv4.1.1, hv4.1.2.1, hv4.1.2.2.1, hv4.1.2.2.2.1⟩,
    ⟨hL1.1.2.2.1, hL1.1.2.2.2.2.1, hL1.1.2.2.2.2.2⟩,
    ⟨hL2.1.1, hL2.2.1⟩,
    ⟨hL3.2.1.1, hL3.2.1.2.1, hL3.2.1.2.2⟩⟩

end Strategy.Proofs
