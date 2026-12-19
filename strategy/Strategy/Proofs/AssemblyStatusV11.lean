module

public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatusV10
public import Strategy.Proofs.LockCEoOneOmegaThreeB5Complete
public import Strategy.Proofs.LockCOmegaThreeEoFourComplete
public import Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2
public import Strategy.Proofs.LockCOmegaThreeEoFourAllQ0Complete

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.SmallEulerPowerBounds

/-!
# Synthèse maîtresse v11 — Consolidation `T26 + T27 + T28a + T28b (S1–2) + T29a` (`AssemblyStatusV10` → `V11`)

Point d'entrée unifié de la bibliothèque `Strategy.Proofs` (**78 modules**, zéro `sorry`, zéro `axiom`,
zéro `native_decide`, zéro nouvelle `instance` [`IMP-06`], strictement anti-`IMP-12`).

Consolide intégralement les nouvelles avancées vérifiées depuis `AssemblyStatusV10.lean` à **coût
strictement NUL sur `hR_v10` et `B`** :
1. **Volet 0 — Inconditionnel (`odd_perfect_unconditional_master_summary_v11`)** :
   - Socle inconditionnel maître `v10` (`10^17 ≤ n`, `6 ≤ ω`, `15 ≤ Ω`, `984555 ≤ P.m`,
     `2621440 * rad(n)^8 < n^5`, dichotomie `31/50 ∨ 327 * K^4`, `16` exposants uniformes Kanold,
     `P.s ≠ 1 ∧ sum_pure_v ≤ 1`, Miracle Produit Verrou B) ;
   - **`T27`** (`sigma_prime_pow_ne_three_pow`, Lemme Nucléaire `100 % ℕ`) ;
   - **`T28a`** (`omega_three_q0_max_universal_product_miracle_pure_nat`, Miracle Produit universel) ;
   - **`T28b` Slices 1–2** (`not_49_dvd_phi7_pure_nat`, `(1,1)/(2,2)/(3,3)`, `sector2_v1_eb1_ab2`,
     `sector2_v0_u1_a0_ge_three`, `sector2_v1_u0_a0_eq_two`) ;
   - **`T29a`** (`sector2_e0_four_caseB_q3_dvd_phi3`, `sector2_v1_eb1_ab1_a0_ne_u_add_three`,
     `sector2_v1_eb1_ab1_e0_four`).
2. **Volet A (`EffectiveABC` / `NTermABC` / `BakerExplicitABC` — zéro `Poly = 0`, 6 verrous v11)** :
   - Conserve exactement `hR_v10 := max (max (9^21 * M₀^33) (M₉₆^169)) (M₄₈₀^745) ≤ R` et `B` inchangé ;
   - Resserre `ResLockCOmegaGe3G1V11` et `ResLockCOmegaGe3GGt1V11` par **`T27`** (clôture `100 %` de
     `ω(d) = 3 ∧ e₀ = 1` pour tout `g ≥ 1`, d'où `e₀ = 1 → 4 ≤ ω(d)`, `ω(d) = 3 → 2 ≤ e₀`, et
     `ω(d) = 3 → g ≠ 3`) et par **`T29a`** (clôture `100 %` de `ω(d) = 3 ∧ e₀ = 4` pour **tout `q₀`**
     et tout `g ≥ 1`, **sans** `q₀ = q_max` !) ;
   - Combiné avec `¬ IsLockCOmegaThreeCapturedV2`, impose à `ω(d) = 3 ∧ q₀ = q_max` :
     **`e₀ = 2` unique** pour `g = 1` (`ResLockCOmegaGe3G1V11`), et **`e₀ ∈ {2, 3}`** pour `g > 1`
     (`ResLockCOmegaGe3GGt1V11`).
3. **Volet B (`JointRadicalBoundStmt` SEUL — 5 verrous, zéro `Poly_plane`, `K_d < ω(d)` sur 5/5)** :
   - `odd_perfect_bounded_of_joint_radical_and_five_locks_v11` propage `ResLock*V11` directement sur
     `odd_perfect_bounded_of_joint_radical_and_five_locks_v10`.
4. **Volet C** : finitude globale unifiée **`CapturedV11`** (étendant `CapturedV10` par `100 %` de
   `ω(d) = 3 ∧ e₀ = 1` [`T27`] et `100 %` de `ω(d) = 3 ∧ e₀ = 4` [`T29a`], sous les 4 variantes
   *abc*, zéro `Poly = 0`) et filtre anti-*spoof* v11 (`descartesSpoof_assembly_status_v11_filter`).
-/

open scoped ArithmeticFunction.sigma
open Assumptions Strategy

public section

namespace Strategy.Proofs

/-! ### Prédicats transparents des 6 verrous résiduels resserrés v11 (Volet A) -/

/-- **Verrou B1 resserré v11 (`hResB_not3`)** : identique à `ResLockBNot3V10`. -/
@[expose] def ResLockBNot3V11 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBNot3V10 a b R S n P

/-- **Verrou B2 resserré v11 (`hResB_alpha5`)** : identique à `ResLockBAlpha5V10`. -/
@[expose] def ResLockBAlpha5V11 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBAlpha5V10 a b R S n P

/-- **Verrou B3 resserré v11 (`hResB_alpha_ge17`)** : identique à `ResLockBAlphaGe17V10`. -/
@[expose] def ResLockBAlphaGe17V11 (a b R S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockBAlphaGe17V10 a b R S n P

/-- **Verrou C1 resserré v11 (`hResC_alpha_ge5_tight`)** : identique à `ResLockCAlphaGe5V10`. -/
@[expose] def ResLockCAlphaGe5V11 (a b R K_d S : ℕ) (n : ℕ) (P : OddPerfectParams n) : Prop :=
  ResLockCAlphaGe5V10 a b R K_d S n P

/-- **Verrou C2 resserré v11 (`hResC_omega_ge3_g1_tight`)** : étend `ResLockCOmegaGe3G1V10` par :
- **`T27`** : `e₀ = 1 → 4 ≤ omega P.index` et `omega P.index = 3 → 2 ≤ e₀` ;
- **`T29a`** : `omega P.index = 3 → e₀ ≠ 4` (**sans** `q₀ = q_max` !) ;
- **Unicité `q₀ = q_max`** (`T27 + T29a + T12`) : `omega P.index = 3 → (∀ q ∈ d.pf, q ≤ q₀) → e₀ = 2`. -/
@[expose] def ResLockCOmegaGe3G1V11 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  ResLockCOmegaGe3G1V10 R K_d M n P q₀ ∧
  (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
  (omega P.index = 3 → 2 ≤ P.m.factorization q₀) ∧
  (omega P.index = 3 → P.m.factorization q₀ ≠ 4) ∧
  (omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) → P.m.factorization q₀ = 2)

/-- **Verrou C3 resserré v11 (`hResC_omega_ge3_g_gt1_tight`)** : étend `ResLockCOmegaGe3GGt1V10` par :
- **`T27`** : `e₀ = 1 → 4 ≤ omega P.index`, `omega P.index = 3 → 2 ≤ e₀`, et `omega P.index = 3 → g ≠ 3` ;
- **`T29a`** : `omega P.index = 3 → e₀ ≠ 4` (**sans** `q₀ = q_max` !) ;
- **Dichotomie `q₀ = q_max`** (`T27 + T29a + T12`) : `omega P.index = 3 → (∀ q ∈ d.pf, q ≤ q₀) → e₀ = 2 ∨ e₀ = 3`. -/
@[expose] def ResLockCOmegaGe3GGt1V11 (R K_d M : ℕ) (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ ∧
  (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
  (omega P.index = 3 → 2 ≤ P.m.factorization q₀) ∧
  (omega P.index = 3 → P.m.factorization q₀ ≠ 4) ∧
  (omega P.index = 3 → eulerGeneratorCofactor P q₀ ≠ 3) ∧
  (omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
    P.m.factorization q₀ = 2 ∨ P.m.factorization q₀ = 3)

/-! ### Auxiliaires privés (`_as11`) -/

private theorem exists_effective_abc_of_abc_as11 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem resLockBNot3V11_mono_R_as11 {a b R₀ R S n : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockBNot3V11 a b R S n P) : ResLockBNot3V11 a b R₀ S n P :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, h.1.1.1.1.1.2.2.1, h.1.1.1.1.1.2.2.2.1,
    lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2⟩,
    h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockBAlpha5V11_mono_R_as11 {a b R₀ R S n : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockBAlpha5V11 a b R S n P) : ResLockBAlpha5V11 a b R₀ S n P :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, h.1.1.1.1.1.2.2.1, h.1.1.1.1.1.2.2.2.1,
    h.1.1.1.1.1.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.2.1,
    lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.2.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.2.2.2⟩,
    h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockBAlphaGe17V11_mono_R_as11 {a b R₀ R S n : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockBAlphaGe17V11 a b R S n P) :
    ResLockBAlphaGe17V11 a b R₀ S n P :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, h.1.1.1.1.1.2.2.1, h.1.1.1.1.1.2.2.2.1,
    h.1.1.1.1.1.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.1, h.1.1.1.1.1.2.2.2.2.2.2.1,
    h.1.1.1.1.1.2.2.2.2.2.2.2.1, lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.2.2.2.2.2.2.1,
    h.1.1.1.1.1.2.2.2.2.2.2.2.2.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockCAlphaGe5V11_mono_R_as11 {a b R₀ R K_d S n : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockCAlphaGe5V11 a b R K_d S n P) :
    ResLockCAlphaGe5V11 a b R₀ K_d S n P :=
  ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, lt_of_le_of_lt hR₀ h.1.1.1.1.1.2.2.1,
    h.1.1.1.1.1.2.2.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockCOmegaGe3G1V11_mono_R_as11 {R₀ R K_d M n q₀ : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockCOmegaGe3G1V11 R K_d M n P q₀) :
    ResLockCOmegaGe3G1V11 R₀ K_d M n P q₀ :=
  ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, lt_of_le_of_lt hR₀ h.1.1.1.1.1.1.2.2.1,
    h.1.1.1.1.1.1.2.2.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem resLockCOmegaGe3GGt1V11_mono_R_as11 {R₀ R K_d M n q₀ : ℕ} {P : OddPerfectParams n}
    (hR₀ : R₀ ≤ R) (h : ResLockCOmegaGe3GGt1V11 R K_d M n P q₀) :
    ResLockCOmegaGe3GGt1V11 R₀ K_d M n P q₀ :=
  ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, lt_of_le_of_lt hR₀ h.1.1.1.1.1.1.2.2.1,
    h.1.1.1.1.1.1.2.2.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem omega_three_q0_max_pair_as11
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω3 : omega P.index = 3)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hmax : ∀ q ∈ P.index.primeFactors, q ≤ q₀) :
    ∃ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂, q₀} ∧ q₁ < q₂ ∧ q₂ < q₀ := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq₀_dvd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
  have hq₀_d : q₀ ∈ P.index.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hq₀_dvd, hd_pos.ne'⟩
  have hcard_er : (P.index.primeFactors.erase q₀).card = 2 := by
    rw [Finset.card_erase_of_mem hq₀_d]; unfold omega at hω3; omega
  obtain ⟨a, b, hab_ne, hpair⟩ := Finset.card_eq_two.mp hcard_er
  have hpf_ab : P.index.primeFactors = {a, b, q₀} := by
    rw [← Finset.insert_erase hq₀_d, hpair]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have ha_lt : a < q₀ := by
    have ha_er : a ∈ P.index.primeFactors.erase q₀ := by rw [hpair]; simp
    exact lt_of_le_of_ne (hmax a (Finset.mem_erase.mp ha_er).2) (Finset.mem_erase.mp ha_er).1
  have hb_lt : b < q₀ := by
    have hb_er : b ∈ P.index.primeFactors.erase q₀ := by rw [hpair]; simp
    exact lt_of_le_of_ne (hmax b (Finset.mem_erase.mp hb_er).2) (Finset.mem_erase.mp hb_er).1
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · exact ⟨a, b, hpf_ab, hab, hb_lt⟩
  · refine ⟨b, a, ?_, hba, ha_lt⟩
    rw [hpf_ab]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-! ### Volet 0 — Synthèse inconditionnelle maîtresse v11 -/

/-- **[Volet 0 — Thm 1 : Synthèse inconditionnelle maîtresse v11 (0 *abc*, 0 `Poly = 0`)]** :
Agrège le socle inconditionnel maître `v10` (dont `10^17 ≤ n`, `6 ≤ ω`, `15 ≤ Ω`,
`2 621 440 * rad(n)^8 < n^5`, dichotomie `31/50 ∨ 327 * K^4`, `16` exposants uniformes Kanold,
`P.s ≠ 1 ∧ sum_pure_v ≤ 1`, Miracle Produit Verrou B) avec les percées `100 % ℕ` de **`T27`**,
**`T28a`**, **`T28b` (Slices 1–2)** et **`T29a`**. -/
theorem odd_perfect_unconditional_master_summary_v11
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    -- 1. Socle inconditionnel v10 : bornes maîtresses, radical V4 & Kanold V3 (16 exposants)
    ((10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 15 ≤ bigOmega n ∧ 984555 ≤ P.m ∧
        2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5) ∧
      ((radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 5) → False) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) → False) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) → False) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) → False) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) ∧
      ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False)) ∧
    -- 2. T27 (100 % ℕ) : Lemme Nucléaire `σ(t^(2e)) ≠ 3^a`
    (∀ {t e a : ℕ}, t.Prime → 1 ≤ e → σ 1 (t ^ (2 * e)) ≠ 3 ^ a) ∧
    -- 3. T28a (100 % ℕ) : Miracle Produit Universel sur `ω(d) = 3, q₀ = q_max`
    (P.α = 1 → ∀ {q₁ q₂ q₀ : ℕ}, q₁ < q₂ → q₂ < q₀ →
      P.index.primeFactors = {q₁, q₂, q₀} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      let e₁ := P.m.factorization q₁
      let e₂ := P.m.factorization q₂
      let g := eulerGeneratorCofactor P q₀
      let a₀ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
      let b₀ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀
      let a₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
      let b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
      let g₁ := g.factorization q₁
      let g₂ := g.factorization q₂
      g = q₁ ^ g₁ * q₂ ^ g₂ ∧
      σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ ^ a₀ ∧
      σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀ ^ b₀ ∧
      g₁ + b₁ ≤ 2 * e₁ ∧ g₂ + a₂ ≤ 2 * e₂ ∧
      1 ≤ a₀ + b₀ ∧
      g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) < q₀ ^ (a₀ + b₀) ∧
      (a₀ + b₀ ≤ 2 → g < q₀ ^ 2 ∧ (q₀ ∣ P.v → g = q₀ ^ 2 - q₀ - 1))) ∧
    -- 4. T28b Slices 1–2 (100 % ℕ) : `49 ∤ Φ₇`, `(1,1)/(2,2)/(3,3)`, Secteur 2 pur `ℕ`
    (∀ x : ℕ, ¬ (49 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1)) ∧
    (∀ {q₁ q₂ q₀ e a₂ b₁ : ℕ}, q₁.Prime → q₂.Prime → q₀.Prime → q₁ < q₂ → q₂ < q₀ →
      (e = 1 ∨ e = 2 ∨ e = 3) →
      σ 1 (q₁ ^ (2 * e)) = q₂ ^ a₂ * q₀ → σ 1 (q₂ ^ (2 * e)) = q₁ ^ b₁ * q₀ → False) ∧
    (∀ {L M qb q₃ : ℕ}, Odd L → Odd qb → Odd q₃ → qb < q₃ → 3 ≤ qb →
      qb ^ 2 + qb + 1 = L * q₃ → q₃ ^ 2 + q₃ + 1 = M * qb ^ 2 → False) ∧
    (∀ {q₀ qb q₃ a₀ ab eb : ℕ}, qb.Prime → 1 ≤ eb → 3 ≤ a₀ → 1 ≤ ab →
      σ 1 (qb ^ (2 * eb)) = q₀ → q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * qb ^ ab →
      (q₀ * qb) ^ 7 < 8 * q₃ ^ 6) ∧
    (∀ {q₀ q₃ eb : ℕ}, q₀.Prime → 1 ≤ eb →
      σ 1 (3 ^ (2 * eb)) = q₃ → q₃ ^ 2 + q₃ + 1 = 3 * q₀ ^ 2 → False) ∧
    -- 5. T29a (100 % ℕ) : kills Secteur 2 `e₀ = 4`
    (∀ {q₀ q_b q₃ a₀ ab gb g₃ : ℕ}, q₀.Prime → q_b.Prime → q₃.Prime →
      3 ≤ q₀ → q₀ < q₃ → q_b < q₃ → 1 ≤ a₀ →
      q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab →
      q₀ ^ 2 + q₀ + 1 ∣ q_b ^ gb * q₃ ^ g₃ → g₃ ≤ 2 → q₃ ∣ q₀ ^ 2 + q₀ + 1 → False) ∧
    (∀ {q₀ q_b q₃ u : ℕ}, q₀.Prime → 3 ≤ q₀ → q_b < q₃ → 1 ≤ u →
      q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃ → q₃ ^ 2 + q₃ + 1 = q₀ ^ (u + 3) * q_b → False) ∧
    (∀ {q₀ q_b q₃ u a₀ : ℕ}, q₀.Prime → q_b.Prime → q₃.Prime →
      3 ≤ q₀ → q_b < q₃ → 1 ≤ u →
      q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃ → q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b →
      ((q₀ ^ 2 + q₀ + 1 ∣ q_b * q₃) ∨ (q₀ ^ 6 + q₀ ^ 3 + 1 ∣ q_b * q₃)) → False) := by
  rcases odd_perfect_unconditional_master_summary_v10 n hodd hperf P with
    ⟨c1, _, _, _, _, _, _, c8, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c25,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c43, c44, c45, c46,
      _, _, _, _, _, c52, c53, c54, c55, c56⟩
  refine ⟨⟨⟨c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2.1⟩,
    c25, c8, c43, c44, c45, c46, c52, c53, c54, c55, c56⟩,
    fun ht he ↦ sigma_prime_pow_ne_three_pow ht he,
    fun hα1 {_q₁ _q₂ _q₀} h12 h20 hpf hq₀ hp_dvd ↦
      omega_three_q0_max_universal_product_miracle_pure_nat hodd hperf P hα1 h12 h20 hpf hq₀ hp_dvd,
    not_49_dvd_phi7_pure_nat,
    fun hq₁ hq₂ hq₀ h12 h20 he h1 h2 ↦
      omega_three_q0_max_equal_small_exps_impossible_pure_nat hq₁ hq₂ hq₀ h12 h20 he h1 h2,
    fun hL hqb hq3 hlt h3 h1 h2 ↦ sector2_v1_eb1_ab2_impossible_pure_nat hL hqb hq3 hlt h3 h1 h2,
    fun hqb heb ha0 hab h1 h2 ↦ sector2_v0_u1_a0_ge_three_pure_nat hqb heb ha0 hab h1 h2,
    fun hq₀ heb h1 h2 ↦ sector2_v1_u0_a0_eq_two_impossible_pure_nat hq₀ heb h1 h2,
    fun hq₀ hqb hq₃ h3 h03 hb3 ha0 hσ3 hphi hg3 hdvd ↦
      sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat hq₀ hqb hq₃ h3 h03 hb3 ha0 hσ3 hphi hg3 hdvd,
    fun hq₀ h3 hlt hu h1 h2 ↦ sector2_v1_eb1_ab1_a0_ne_u_add_three_pure_nat hq₀ h3 hlt hu h1 h2,
    fun hq₀ hqb hq₃ h3 hlt hu h1 h2 hdiv ↦
      sector2_v1_eb1_ab1_e0_four_impossible_pure_nat hq₀ hqb hq₃ h3 hlt hu h1 h2 hdiv⟩

/-! ### Volet A — Réductions maîtresses v11 sous `EffectiveABC` seul (zéro `Poly = 0`, anti-`IMP-12`) -/

/-- **[Volet A — Thm 2 : Borne explicite v11 sous `EffectiveABC` seul (0 `Poly = 0`)]** :
Si les **6 verrous résiduels v11** sont exclus, alors **tout** nombre parfait impair vérifie `n < B`.
Active **`T27`** (`100 %` `ω(d) = 3 ∧ e₀ = 1`) et **`T29a`** (`100 %` `ω(d) = 3 ∧ e₀ = 4`, tous `q₀`)
à **coût strictement NUL sur `hR_v10` et `B`**. -/
theorem odd_perfect_lt_bound_of_effective_abc_and_locks_v11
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
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V11 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V11 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V11 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V11 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V11 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V11 R K_d M n P q₀ → False) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
  have hR_480 : M₄₈₀ ^ 745 ≤ R := le_trans (le_max_right _ _) hR_v10
  have hR_29a : max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169) ≤ R := le_trans (le_max_left _ _) hR_v10
  exact odd_perfect_lt_bound_of_effective_abc_and_locks_v10 K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v10 hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5
    (fun n hodd hperf P q₀ hG1 ↦ by
      have hT27 := (assembly_v10_e0_one_omega_three_complete_bridge K hABC R K_d M M₄₈₀ hM₄₈₀ hR_480
        hodd hperf P).1 hG1
      have hT29a := (assembly_v10_e0_four_all_q0_bridge K hABC R K_d M M₀ M₉₆ hM₀ hM₉₆ hR_29a
        hodd hperf P).1 hG1
      have huniq : omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
          P.m.factorization q₀ = 2 := by
        intro hω3 hmax
        rcases hG1.1.1.1.1.1 with
          ⟨hα1, _, _, _, _, _, _, _, hq₀_m, hp_dvd, hg1, _, _, _, _, hncapV2, _⟩
        obtain ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀⟩ :=
          omega_three_q0_max_pair_as11 hodd hperf P hα1 hω3 hq₀_m hp_dvd hmax
        have he_ge2 : 2 ≤ P.m.factorization q₀ := hT27.2 hω3
        have he_ne4 : P.m.factorization q₀ ≠ 4 := hT29a hω3
        have he_ne3 : P.m.factorization q₀ ≠ 3 := fun he3 ↦
          hncapV2 (Or.inr ⟨hα1, hω3, hq₀_m, hp_dvd, Or.inl ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀, Or.inl ⟨he3, hg1⟩⟩⟩)
        have he_lt5 : ¬ (5 ≤ P.m.factorization q₀) := fun he5 ↦
          hncapV2 (Or.inr ⟨hα1, hω3, hq₀_m, hp_dvd, Or.inl ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀, Or.inr he5⟩⟩)
        omega
      exact hResC_g1 n hodd hperf P q₀ ⟨hG1, hT27.1, hT27.2, hT29a, huniq⟩)
    (fun n hodd hperf P q₀ hGt1 ↦ by
      have hT27 := (assembly_v10_e0_one_omega_three_complete_bridge K hABC R K_d M M₄₈₀ hM₄₈₀ hR_480
        hodd hperf P).2 hGt1
      have hT29a := (assembly_v10_e0_four_all_q0_bridge K hABC R K_d M M₀ M₉₆ hM₀ hM₉₆ hR_29a
        hodd hperf P).2 hGt1
      have hne3 : omega P.index = 3 → eulerGeneratorCofactor P q₀ ≠ 3 := by
        intro hω3 hg3
        rcases hGt1.1.1.1.1.1 with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hg3_spec, _, _, _⟩
        have he1 := (hg3_spec hg3).1
        have he2 := hT27.2 hω3
        omega
      have hdich : omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
          P.m.factorization q₀ = 2 ∨ P.m.factorization q₀ = 3 := by
        intro hω3 hmax
        rcases hGt1.1.1.1.1.1 with
          ⟨hα1, _, _, _, _, _, _, _, hq₀_m, hp_dvd, _, _, _, _, _, _, _, hncapV2, _⟩
        obtain ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀⟩ :=
          omega_three_q0_max_pair_as11 hodd hperf P hα1 hω3 hq₀_m hp_dvd hmax
        have he_ge2 : 2 ≤ P.m.factorization q₀ := hT27.2 hω3
        have he_ne4 : P.m.factorization q₀ ≠ 4 := hT29a hω3
        have he_lt5 : ¬ (5 ≤ P.m.factorization q₀) := fun he5 ↦
          hncapV2 (Or.inr ⟨hα1, hω3, hq₀_m, hp_dvd, Or.inl ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀, Or.inr he5⟩⟩)
        omega
      exact hResC_gt1 n hodd hperf P q₀ ⟨hGt1, hT27.1, hT27.2, hT29a, hne3, hdich⟩)

/-- **[Volet A — Thm 3 : Réduction maîtresse v11 sous `EffectiveABC` seul (anti-`IMP-12`, 0 `Poly = 0`)]** :
Sous `EffectiveABCConjectureStmt K` et une **unique** vérification finie `GoalNoOddPerfectBelowStmt B`,
réduit `OddPerfectTarget` aux 6 verrous v11. -/
theorem no_odd_perfect_of_effective_abc_and_locks_v11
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
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V11 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V11 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V11 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V11 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V11 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V11 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  fun n hodd hperf ↦ hBelow n
    (odd_perfect_lt_bound_of_effective_abc_and_locks_v11 K hABC a b hb_pos hab
      R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
      hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v10 hXs hXS hV
      hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192
      hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1 n hodd hperf)
    hodd hperf

/-- **[Volet A — Thm 4 : Variante `NTermABC` v11 (anti-`IMP-12`, 0 `Poly = 0`)]** :
Spécialise `no_odd_perfect_of_effective_abc_and_locks_v11` via `effective_abc_of_nterm_abc`. -/
theorem no_odd_perfect_of_nterm_abc_and_locks_v11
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
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V11 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V11 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V11 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V11 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V11 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V11 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  no_odd_perfect_of_effective_abc_and_locks_v11 (K 3) (effective_abc_of_nterm_abc K hNT)
    a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v10 hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192 hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1

/-- **[Volet A — Thm 5 : Majoration uniforme et finitude v11 sous Baker (0 `Poly = 0`)]** :
Sous `BakerExplicitABCStmt`, si les 6 verrous v11 sont exclus au-delà d'un seuil `R₀` quelconque,
il existe une borne uniforme `B` et l'ensemble des nombres parfaits impairs est fini. -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v11
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d S M : ℕ)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3V11 a b R₀ S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5V11 a b R₀ S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17V11 a b R₀ S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5V11 a b R₀ K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1V11 R₀ K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1V11 R₀ K_d M n P q₀ → False) :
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
  have hbound := odd_perfect_lt_bound_of_effective_abc_and_locks_v11 K hABC a b hb_pos hab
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
    (fun n ho hp P h ↦ hResB_not3 n ho hp P (resLockBNot3V11_mono_R_as11 hR₀_le h))
    (fun n ho hp P h ↦ hResB_alpha5 n ho hp P (resLockBAlpha5V11_mono_R_as11 hR₀_le h))
    (fun n ho hp P h ↦ hResB_alpha_ge17 n ho hp P (resLockBAlphaGe17V11_mono_R_as11 hR₀_le h))
    (fun n ho hp P h ↦ hResC_alpha_ge5 n ho hp P (resLockCAlphaGe5V11_mono_R_as11 hR₀_le h))
    (fun n ho hp P q₀ h ↦ hResC_g1 n ho hp P q₀ (resLockCOmegaGe3G1V11_mono_R_as11 hR₀_le h))
    (fun n ho hp P q₀ h ↦ hResC_gt1 n ho hp P q₀ (resLockCOmegaGe3GGt1V11_mono_R_as11 hR₀_le h))
  exact ⟨⟨B, hbound⟩, (Set.finite_lt_nat B).subset fun n ⟨ho, hp⟩ ↦ hbound n ho hp⟩

/-! ### Volet B — Assemblage maître v11 sous `JointRadicalBoundStmt` SEUL (`5` verrous, zéro `Poly_plane`) -/

/-- **[Volet B — Thm 6 : Assemblage maître v11 sous `JointRadicalBoundStmt` SEUL (zéro `Poly_plane`)]** :
Sous l'**UNIQUE** hypothèse `hJ : JointRadicalBoundStmt` (sans `(K, hABC)` séparé),
il existe 6 familles polynomiales (avec **zéro `Poly_plane`**) et une borne uniforme `B : ℕ`,
tels que si les **5 verrous résiduels Volet B v11** (`K_d < ω(d)` sur 5/5) sont exclus,
alors tout nombre parfait impair échappant aux hypersurfaces propres vérifie `n < B`. -/
theorem odd_perfect_bounded_of_joint_radical_and_five_locks_v11
    (hJ : JointRadicalBoundStmt)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d K_p S M : ℕ)
    (hResB_not3_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBNot3V11 a b R₀ S n P → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
    (hResB_alpha_ge17_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBAlphaGe17V11 a b R₀ S n P → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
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
      ResLockCOmegaGe3G1V11 R₀ K_d M n P q₀ →
      4 ≤ omega P.index → K_d < omega P.index → False)
    (hResC_gt1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3GGt1V11 R₀ K_d M n P q₀ →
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
  odd_perfect_bounded_of_joint_radical_and_five_locks_v10 hJ a b hb_pos hab R₀ K_d K_p S M
    hResB_not3_J hResB_alpha_ge17_J hResC_alpha_ge5_J
    (fun n hodd hperf P q₀ hG1 hω4 hKd ↦
      hResC_g1_J n hodd hperf P q₀
        ⟨hG1, fun _ ↦ hω4, fun hω3 ↦ absurd hω3 (by omega),
          fun hω3 ↦ absurd hω3 (by omega), fun hω3 _ ↦ absurd hω3 (by omega)⟩
        hω4 hKd)
    (fun n hodd hperf P q₀ hGt1 hω4 hKd ↦
      hResC_gt1_J n hodd hperf P q₀
        ⟨hGt1, fun _ ↦ hω4, fun hω3 ↦ absurd hω3 (by omega),
          fun hω3 ↦ absurd hω3 (by omega), fun hω3 ↦ absurd hω3 (by omega),
          fun hω3 _ ↦ absurd hω3 (by omega)⟩
        hω4 hKd)

/-! ### Volet C — Finitude globale unifiée v11 (4 variantes *abc*, 0 `Poly = 0`) & Filtre anti-*spoof* -/

/-- **[Volet C — Thm 7 : Finitude globale unifiée v11 sous les 4 variantes *abc* (zéro `Poly = 0`)]** :
Étend `CapturedV10` par les deux clôtures complètes `ω(d) = 3` (`T27` : `100 %` de `e₀ = 1` pour tout
`g ≥ 1` ; `T29a` : `100 %` de `e₀ = 4` pour tout `q₀` et tout `g ≥ 1`) et démontre la finitude de
`CapturedV11` sous les 4 variantes d'*abc*. -/
theorem global_captured_odd_perfect_finite_v11_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (D M M₂ Q₁ Q R K_d S : ℕ) (S_p : Finset ℕ) :
    let CapturedV11 : Set ℕ :=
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
            P.m.factorization q₀ = 1) ∨
        (P.α = 1 ∧ omega P.index = 3 ∧
          ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            P.m.factorization q₀ = 4)}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV11.Finite) ∧
    (ABCConjectureStmt → CapturedV11.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedV11.Finite) ∧
    (BakerExplicitABCStmt → CapturedV11.Finite) := by
  intro CapturedV11
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV11.Finite := by
    intro K hABC
    have hv10 := (global_captured_odd_perfect_finite_v10_of_abc
      a b hb_pos hab D M M₂ Q₁ Q R K_d S S_p).1 K hABC
    have hT27 := (alpha_one_omega_three_e0_one_complete_finite_of_abc.1 K hABC).2.2
    have hT29a := (alpha_one_omega_three_e0_four_all_q0_finite_of_abc.1 K hABC).2.2
    refine ((hv10.union hT27).union hT29a).subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    rcases hcap with h1 | h2 | h3 | h4 | hω2 | hm0 | ht9_2 | ht9_3 | ht9_4 | hL1c |
        hCAc | hV3_1 | hV3_2 | hLB | hPP | hPM_c | hT27_c | hT29a_c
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
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCAc))))))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hV3_1)))))))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hV3_2))))))))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hLB)))))))))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPP))))))))))))))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPM_c)))))))))))))))⟩)
    · exact Or.inl (Or.inr ⟨hodd, hperf, P, hT27_c⟩)
    · exact Or.inr ⟨hodd, hperf, P, hT29a_c⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as11 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Volet C — Thm 8 : Filtre anti-*spoof* v11 complet (`100 % ℕ`)]** :
Regroupe les témoins anti-*spoof* et exacts de `descartesSpoof`, `T27` (`LockCEoOneOmegaThreeB5Complete`),
`T28a` (`LockCOmegaThreeEoFourComplete`), `T28b` (`not_49_dvd_phi7_pure_nat`) et
`T29a` (`LockCOmegaThreeEoFourAllQ0Complete`). -/
theorem descartesSpoof_assembly_status_v11_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (σ 1 (7 ^ 2) ≠ 3 ^ 4 ∧ σ 1 (13 ^ 2) ≠ 3 ^ 5 ∧ σ 1 (5 ^ 4) ≠ 3 ^ 6) ∧
    (Nat.Prime 11 ∧ σ 1 (3 ^ 4) = 11 ^ 2 ∧ 49 ∣ (41 + 7 + 1) ∧ σ 1 (7 ^ 4) % 49 = 8) ∧
    (¬ (49 ∣ 3 ^ 6 + 3 ^ 5 + 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1)) ∧
    ((13 ^ 2 + 13 + 1 = 3 * 61 ∧ 97 ∣ 61 ^ 2 + 61 + 1 ∧ Nat.Prime 97) ∧
      (3 ^ 2 + 3 + 1 = 13 ∧ 61 ∣ 13 ^ 2 + 13 + 1 ∧ Nat.Prime 61) ∧
      (σ 1 (3 ^ 8) = (3 ^ 2 + 3 + 1) * (3 ^ 6 + 3 ^ 3 + 1) ∧
        σ 1 (5 ^ 8) = (5 ^ 2 + 5 + 1) * (5 ^ 6 + 5 ^ 3 + 1))) :=
  ⟨descartesSpoof_and_b5_complete_filter.1,
    descartesSpoof_and_b5_complete_filter.2.1,
    ⟨descartesSpoof_and_t28a_filter.2.1.1, descartesSpoof_and_t28a_filter.2.1.2,
      descartesSpoof_and_t28a_filter.2.2.1, descartesSpoof_and_t28a_filter.2.2.2⟩,
    not_49_dvd_phi7_pure_nat 3,
    descartesSpoof_and_t29a_filter.2⟩

end Strategy.Proofs

end
