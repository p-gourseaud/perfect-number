# Sprint 41 (Cycle 67) — Track B : DAGs prêts-à-formaliser **`T25a` (`LockCEoOneGOneVoletADeep.lean`)** & **`T25b` (`KanoldUniformExponentsV3.lean`)**

- **Horodatage** : `2026-12-19T03:13+01:00`
- **Isolation absolue respectée** : `100 %` lecture seule sur tous les `.lean`, `.lake/`, `PROGRESS.md` et `state/backlog.md` ; zéro `lake build` exécuté ; zéro chevauchement avec **Track A Sprint 41** (qui formalise **`T24`** `OmegaIndexLeTwoComplete.lean`).
- **Artefacts produits & validés** (`proofs_or_notes/scripts/`) :
  1. [sprint_41_trackB_t25_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25_exact_verify.py) — Batterie `100 %` exacte (`int` / `Fraction` / `SymPy`, **zéro `float`** vérifié par auto-audit AST) : **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`exit 0`, `0.936 s`, `4/4` batteries PASS).
  2. [sprint_41_trackB_t25a_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25a_lean_probe.py) — Sonde Lean `v4.37.0` bout-en-bout (`lake env lean --stdin -DwarningAsError=true`) de **`T25a`** (`LockCEoOneGOneVoletADeep.lean`, `1 290` lignes, `7` théorèmes publics, `0 sorry`, `0 instance`, `0 Poly = 0`) : **`[PROUVÉ LEAN]`** (`exit 0`, `12.46 s`, **`7/7` `#print axioms` = `[propext, Classical.choice, Quot.sound]`**).
  3. [sprint_41_trackB_t25b_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25b_lean_probe.py) — Sonde Lean `v4.37.0` bout-en-bout (`lake env lean --stdin -DwarningAsError=true`) de **`T25b`** (`KanoldUniformExponentsV3.lean`, `1 154` lignes, `9` théorèmes publics, `100 % ℕ / ZMod`, `0 ℝ`, `0 sorry`, `0 instance`, `254` arêtes élaguées, `max_p = 305 771 < 310 000`) : **`[PROUVÉ LEAN]`** (`exit 0`, `8.90 s`, **`9/9` `#print axioms` = `[propext, Classical.choice, Quot.sound]`**).
  4. [sprint_41_trackB_t25_scout.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25_scout.py) — Explorateur multi-frontières (inclut la falsification rapide de `e_q = 6` sans Pocklington et l'identité de réciprocité `Φ₅`).

---

## Vue d'ensemble des percées prêtes pour Track A (Sprint 42)

| Piste | Module cible (`strategy/Strategy/Proofs/`) | Nature & Gain mathématique | Statut sonde Lean `--stdin -DwarningAsError=true` | Priorité Sprint 42 |
| :--- | :--- | :--- | :---: | :---: |
| **`T25a`** | **`LockCEoOneGOneVoletADeep.lean`** | **Volet A Verrou C (`P.α = 1, e₀ = 1, g = 1` & `g ≥ 1`, ZERO `Poly = 0`, ZERO hausse `B`)** : (1) **élimination `100 % ℕ` de `P.s = 1`** pour `e₀ = 1, g = 1` tout `ω(d) ≥ 1` (4 lignes via `q₀(q₀+1) = 2(v-1)(v+1)`) + `q₀ = 3 ∨ q₀ % 12 = 11` ; (2) borne pur-`v` **`∑_{r ∉ d.pf} v_{q₀}(σ(r^(2e_r))) ≤ 1`** (`100 % ℕ` via `NagellLjunggren` + `15/16`) forçant un préimage `q₁ ∈ d.pf` avec `2 ≤ e₁` ; (3) **fermeture `100 %` sous `EffectiveABC` seul à `N = 24`** (`rad(d) < K(1/24)^33`) de TOUT `(ω(d) = 3, e₀ = 1, q₀ ^ 2 ∣ σ(q₁ ^ (2 e₁)))` (pour `g = 1` tous `e₁, e₂ ≥ 1` ET pour `g ≥ 1` dès `2 ≤ e₁`, couvrant `e₂ = 1 [c = 1, c ≥ 3]` et `2 ≤ e₂`) ; (4) pont `AssemblyStatusV9` forçant la scission **`1 + 1`** de `q₀` sur `ResLockCOmegaGe3G1V9` ! | **`[PROUVÉ LEAN]`** (`exit 0`, `12.46 s`, **`7/7` `#print axioms` purs**) | **P1** |
| **`T25b`** | **`KanoldUniformExponentsV3.lean`** | **Axe 3 (`100 % ℕ / ZMod`, `0 ℝ`, zéro branchement, zéro Pocklington)** : **3 nouvelles classes infinies** (`mod 35 = 17` → `5, 7, 11, 43, 71 ∈ P.m.pf`, `mod 25 = 12` / `5^w` → `5, 11, 71 ∈ P.m.pf`, `mod 51 = 25` → `3, 1871, 34511 ∈ P.m.pf ∧ 17 ∣ n`) et **5 nouvelles contradictions uniformes complètes** **`e_q ∈ {25, 31, 34, 49, 62}`** (`M^50, M^62, M^68, M^98, M^124`), strictement disjointes de `mod 15 = 7`, `mod 27 = 13` et `T23`, portant le nombre total d'exposants pairs uniformes éliminés de **`11` → `16`** en **`254` arêtes** (`max_p = 305 771`) ! | **`[PROUVÉ LEAN]`** (`exit 0`, `8.90 s`, **`9/9` `#print axioms` purs**) | **P1** |

---

## PARTIE I — DAG **`T25a`** : `strategy/Strategy/Proofs/LockCEoOneGOneVoletADeep.lean`

### 1. Architecture & imports (système `module` Lean `v4.37.0`, `0 instance` [`IMP-06`], anti-`IMP-12`)

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV9

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneDeep
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.NagellLjunggren
import Strategy.Proofs.OmegaSixComplete
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds
```

### 2. Chaîne déductive (DAG de 4 Blocs / 7 théorèmes publics — **`[PROUVÉ LEAN]`**, `exit 0`, `12.46 s`, `7/7` `#print axioms` = `[propext, Classical.choice, Quot.sound]`)

#### Bloc 1 — Obstructions `100 % ℕ` (valables pour **TOUT** `ω(d) ≥ 1`, sans *abc* ni `JRB`)

1. **`alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve`** — **`[PROUVÉ LEAN]`** / **`[VÉRIFIÉ NUMÉRIQUEMENT]`**
   - **Idée clé (nouvelle, 4 lignes pures `ℕ`)** : lorsque `P.α = 1, e₀ = 1, g = 1`, on a `P.p = q₀ ^ 2 + q₀ + 1` et `2 * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 2`. Si `P.s = 1`, alors `q₀ * (q₀ + 1) = 2 * (P.v - 1) * (P.v + 1)`. Comme `q₀` est premier impair, `q₀ ∣ (P.v - 1)` ou `q₀ ∣ (P.v + 1)`, d'où `P.v ≥ q₀ - 1` (car `P.v = 1` implique `q₀ = 0`). Alors `2 * (q₀ - 1) ^ 2 ≤ 2 * P.v ^ 2 = q₀ ^ 2 + q₀ + 2`, forçant `q₀ ≤ 5` : `q₀ = 3` donne `P.v ^ 2 = 7` (impossible) et `q₀ = 5` donne `P.v = 4` (pair, impossible) ! *(Note : `LockCStrataTight` ne donnait que `P.s = 1 → q₀ % 16 = 15` ; ceci ferme **100 %** de `P.s = 1` à `e₀ = 1, g = 1` inconditionnellement.)*
   - De plus `P.p % 4 = 1 ⇒ q₀ % 4 = 3`, et `q₀ % 3 = 1 ⇒ 3 ∣ q₀ ^ 2 + q₀ + 1 = P.p` (absurde), donc **`q₀ = 3 ∨ q₀ % 12 = 11`**.
   - Si `q₀ = 3` : `P.p = 13`, `P.s = 7`, `P.v = 1` (donc `P.m.primeFactors = P.index.primeFactors`), `¬ (5 ∣ n)` (par `sylvester_not_dvd_105`) et **`5 ≤ omega P.index`** (par `kuhnel_omega_ge_six`).
   - Corollaire immédiat : dès `omega P.index ≤ 4`, **`q₀ % 12 = 11 ∧ 11 ≤ q₀ ∧ ∀ r, ¬ (q₀ ∣ r ^ 2 + r + 1)`** (via `not_dvd_phi3_of_prime_mod_three_eq_two`).
   - **Signature Lean exacte** :
     ```lean
     theorem alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve
         {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
         (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
         (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
         (he0 : P.m.factorization q₀ = 1) (hg1 : eulerGeneratorCofactor P q₀ = 1) :
         P.s ≠ 1 ∧ 3 ≤ P.s ∧
         (q₀ = 3 ∨ q₀ % 12 = 11) ∧
         (q₀ = 3 → P.p = 13 ∧ P.s = 7 ∧ P.v = 1 ∧ ¬ (5 ∣ n) ∧ 5 ≤ omega P.index) ∧
         (omega P.index ≤ 4 → q₀ % 12 = 11 ∧ 11 ≤ q₀ ∧ ∀ r : ℕ, ¬ (q₀ ∣ r ^ 2 + r + 1))
     ```

2. **`alpha_one_e0_one_g_one_pure_v_val_sum_le_one`** — **`[PROUVÉ LEAN]`** / **`[VÉRIFIÉ NUMÉRIQUEMENT]`**
   - **Idée clé (nouvelle, `100 % ℕ` via `NagellLjunggren`)** : pour tout premier pur-`v` `r ∈ P.m.primeFactors \ P.index.primeFactors`, `r ^ e_r ∣ P.v` entraîne `σ 1 (r ^ (2 * e_r)) < 2 * r ^ (2 * e_r) ≤ 2 * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 2`. Si `q₀ ^ 2 ∣ σ 1 (r ^ (2 * e_r))`, alors **`σ 1 (r ^ (2 * e_r)) = q₀ ^ 2`**, réfuté pour `5 ≤ r` par `no_sq_sigma_prime_pow_even_of_prime_ge_five` et pour `r = 3` par `sq_sigma_three_pow_even_iff` (`e = 2, q₀ = 11` ⇒ `2 * 3 ^ 4 = 162 > 134`).
   - Si deux premiers pur-`v` distincts `r₁ ≠ r₂` vérifiaient `q₀ ∣ σ(rᵢ ^ (2 * eᵢ))`, alors `{r₁, r₂} ≥ {3, 5}` donne `8 * q₀ ^ 2 < 15 * r₁ ^ (2 * e₁) * r₂ ^ (2 * e₂) ≤ 15 * P.v ^ 2`, d'où `16 * q₀ ^ 2 < 15 * (q₀ ^ 2 + q₀ + 2)`, impossible dès `17 ≤ q₀` (et à `q₀ ∈ {3, 11}` la somme pur-`v` vaut `0`).
   - Comme `P.index.factorization q₀ = 2` (`alpha_one_e0_one_v_index_eq_two`), la somme sur `P.index.primeFactors` est `≥ 1`, forçant **`∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧ q₀ ∣ σ 1 (q₁ ^ (2 * e₁)) ∧ (q₀ ≠ 3 → 2 ≤ P.m.factorization q₁)`**.
   - **Signature Lean exacte** :
     ```lean
     theorem alpha_one_e0_one_g_one_pure_v_val_sum_le_one
         {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
         (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
         (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
         (he0 : P.m.factorization q₀ = 1) (hg1 : eulerGeneratorCofactor P q₀ = 1) :
         (∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
           ¬ (q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r)))) ∧
         (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
           (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1 ∧
         ((q₀ = 3 ∨ q₀ = 11) →
           (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
             (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 0) ∧
         (∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧
           q₀ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧
           (q₀ ≠ 3 → 2 ≤ P.m.factorization q₁))
     ```

#### Bloc 2 — Fermeture `EffectiveABC` seul à `N = 24` (ZERO `Poly = 0`, ZERO coût `B`)

3. **`phi3_odd_prime_pow_ge_three_effective_abc`** — **`[PROUVÉ LEAN]`** / **`[VÉRIFIÉ NUMÉRIQUEMENT]`**
   - Si `q₂ ^ 2 + q₂ + 1 = q₁ ^ c` (`q₁, q₂` premiers, `q₂` impair, `1 ≤ c`) : (a) `Odd c ∧ q₁ ≠ 3` (`9 ∤ x² + x + 1`), (b) pour `3 ≤ c`, `EffectiveABC` à `N = 24` sur `3 + (2 q₂ + 1) ^ 2 = 4 q₁ ^ c` (`10 < K (1 / 24)`, `36 ^ 25 ≤ 4 ^ 23 * 10 ^ 26`, `6 * c ≤ 23 * c - 50`) donne **`((q₁ ^ c : ℕ) : ℝ) < K (1 / 24) ^ 13 ∧ (q₂ : ℝ) < K (1 / 24) ^ 7`**.

4. **`alpha_one_omega_three_sq_preimage_disjoint_complete_abc`** (Théorème Maître, valable pour **TOUT `e₀ ≥ 1` et TOUT `g ≥ 1`** !) — **`[PROUVÉ LEAN]`** / **`[VÉRIFIÉ NUMÉRIQUEMENT]`**
   - Hypothèses : `P.α = 1`, `P.index.primeFactors = {q₀, q₁, q₂}`, `2 ≤ e₁`, `q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * e₁))`, `¬ (q₀ ∣ σ 1 (q₂ ^ (2 * e₂)))`.
   - Core *abc* sur `q₁` à `N = 24` (avec `q₀ ^ 2 < 2 * q₁ ^ (2 * e₁)`) : **`q₁ ^ (46 * e₁ - 52) < 2 ^ 25 * K (1 / 24) ^ 48 * q₂ ^ 50`**.
   - **3 sous-cas exhaustifs sur `e₂ ≥ 1`** (tous fermés à `N = 24` !) :
     - **Cas 4.1 (`e₂ = 1, c = 1`)** : `q₂ ^ 2 + q₂ + 1 = q₁` ⇒ `q₂ ^ 50 < q₁ ^ 25` ⇒ `7 * e₁ ≤ 46 * e₁ - 77` ⇒ `q₁ ^ e₁ < K^8, rad(d) < K^15`.
     - **Cas 4.2 (`e₂ = 1, 3 ≤ c`)** : Thm 3 ⇒ `q₂ ^ 50 < K ^ 325` ⇒ `20 * e₁ ≤ 46 * e₁ - 52` ⇒ `q₁ ^ e₁ < K^20, q₀ < K^21, rad(d) < K^33`.
     - **Cas 4.3 (`2 ≤ e₂`)** : composante *abc* sur `q₂` **sans `q₀` dans le radical** (`rad ≤ q₂ ^ 2 * q₁`) donne `q₂ ^ 70 < K ^ 24 * q₁ ^ 25` ; couplée à la puissance `7` du Core : `77 * e₁ ≤ 322 * e₁ - 489`, `q₁ ^ e₁ < K^7, q₂ < K^2, rad(d) < K^14`.
   - **Borne unifiée** : **`((q₁ ^ e₁ : ℕ) : ℝ) < K(1/24)^20 ∧ q₀ < K(1/24)^21 ∧ q₁ < K(1/24)^5 ∧ q₂ < K(1/24)^7 ∧ (radical P.index : ℝ) < K(1/24)^33`**.

#### Blocs 3 & 4 — Finitude 4-variantes *abc*, Pont `AssemblyStatusV9` & Anti-*spoof*

5. **`alpha_one_omega_three_e0_one_sq_preimage_finite_of_abc`** — **`[PROUVÉ LEAN]`** : finitude complète (`EffectiveABC / ABC / NTermABC / BakerExplicitABC`, zéro `Poly = 0`, anti-`IMP-12`) de `{n | P.α = 1 ∧ ω(d) = 3 ∧ e₀ = 1 ∧ q₀ ^ 2 ∣ σ(q₁ ^ (2 e₁)) ∧ (g = 1 ∨ 2 ≤ e₁)}` via `bounded_radical_index_odd_perfect_effective_bound`.
6. **`assembly_v9_e0_one_g_one_tight_bridge`** — **`[PROUVÉ LEAN]`** : resserre `ResLockCOmegaGe3G1V9` (dès `K (1 / 24) ^ 33 ≤ R`, coût nul sur `B` : `P.s ≠ 1`, `q₀ % 12 = 11`, somme pur-`v` `≤ 1`, aucun `q ∈ d.pf` n'a `q₀ ^ 2 ∣ σ(q ^ (2 e_q))` ⇒ **scission forcée `1 + 1` de `q₀` avec `∃ q₁ ∈ d.pf, v_{q₀}(σ(q₁^(2e₁))) = 1 ∧ 2 ≤ e₁`**) et `ResLockCOmegaGe3GGt1V9` (`ω(d) = 3, e₀ = 1, 2 ≤ e_q ⇒ ¬ (q₀ ^ 2 ∣ σ(q ^ (2 e_q)))`).
7. **`descartesSpoof_and_eo_one_g_one_volet_a_filter`** — **`[PROUVÉ LEAN]`** : anti-*spoof* `100 % ℕ` (`IMP-04`) + témoins `q₀ = 59, p = 3541, s = 1771 ≠ 1` et `3^2+3+1=13, 18^2+18+1=7^3`.

### 3. Plan de tranches pour Track A (Sprint 42)
- **Tranche 1 (`~400` l.)** : Bloc 0 + Bloc 1 (`Thm 1–2`, `100 % ℕ`).
- **Tranche 2 (`~500` l.)** : Bloc 2 (`Thm 3–4`, `EffectiveABC` à `N = 24`).
- **Tranche 3 (`~350` l.)** : Blocs 3–4 (`Thm 5–7`, finitude 4-variantes, pont `V9` & anti-*spoof*) + export `Strategy/Proofs.lean`.

---

## PARTIE II — DAG **`T25b`** : `strategy/Strategy/Proofs/KanoldUniformExponentsV3.lean`

### 1. Statut de vérification : **`[PROUVÉ LEAN]`** (`exit 0`, `8.90 s`, `9/9` `#print axioms` purs)
- Sonde complète [sprint_41_trackB_t25b_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25b_lean_probe.py) (`1 154` lignes, `-DwarningAsError=true`, `exit 0`, `0 sorry`, `0 instance`, `100 % ℕ / ZMod`, `0 ℝ`, zéro Pocklington).
- Importe uniquement `public import Strategy.Proofs.KanoldUniformExponentsV2` + `NormNum.Prime` + `Ring`.

### 2. Inventaire des `9` théorèmes publics (tous `#print axioms` = `[propext, Classical.choice, Quot.sound]`)

1. **`five_seven_eleven_fortythree_seventyone_mem_m_of_all_mod_thirtyfive_eq_seventeen`** (`e % 35 = 17` ⇒ `5, 7, 11, 43, 71 ∈ P.m.primeFactors`, chaîne `5 → 11, 71 → 43 → 7`, améliorant `T23`).
2. **`five_eleven_seventyone_mem_m_of_all_mod_twentyfive_eq_twelve`** (`e % 25 = 12` ⇒ `5 ∣ n ∧ (5 ∈ m.pf → 11, 71 ∈ m.pf)` ; et `2e + 1 = 5 ^ w` ⇒ `5, 11, 71 ∈ P.m.primeFactors ∧ P.p ≠ 5`).
3. **`three_1871_34511_mem_m_and_seventeen_dvd_of_all_mod_fiftyone_eq_twentyfive`** (`e % 51 = 25` ⇒ `3, 1871, 34511 ∈ P.m.primeFactors ∧ 17 ∣ n`, via `Φ₁₇(3) = 1871 · 34511`).
4. **`no_odd_perfect_all_m_factorization_eq_twentyfive`** (`e_q = 25`, `M ^ 50`, `2e+1 = 51 = 3·17`, `55` arêtes, `|S₃| = 52`, `max_p = 135 559`).
5. **`no_odd_perfect_all_m_factorization_eq_thirtyone`** (`e_q = 31`, `M ^ 62`, `2e+1 = 63 = 3²·7`, `33` arêtes, `|S₃| = 33`, `max_p = 189 463`).
6. **`no_odd_perfect_all_m_factorization_eq_thirtyfour`** (`e_q = 34`, `M ^ 68`, `2e+1 = 69 = 3·23`, `73` arêtes, `|S₃| = 70`, `max_p = 146 833`).
7. **`no_odd_perfect_all_m_factorization_eq_fortynine`** (`e_q = 49`, `M ^ 98`, `2e+1 = 99 = 3²·11`, `52` arêtes, `|S₃| = 51`, `max_p = 300 961`).
8. **`no_odd_perfect_all_m_factorization_eq_sixtytwo`** (`e_q = 62`, `M ^ 124`, `2e+1 = 125 = 5³`, `41` arêtes, `|S₅| = 43`, `max_p = 305 771`).
9. **`descartesSpoof_kanold_uniform_exponents_v3_filter`** (`100 % ℕ` anti-*spoof* + certificats `5^5 - 1`, `11^7 - 1`, `3^17 - 1` et `51, 63, 69, 99, 125`).

> **Note technique `IMP-04` validée dans la sonde** : utiliser `contra_of_S_ell_pow_list_k3` sur `L : List ℕ` (avec `List.Nodup` + `List.toFinset_card_of_nodup`) plutôt que des littéraux `Finset` de taille `70`, ce qui évite totalement `maxRecDepth` en `e_q = 34` et compile le module entier de `1 154` lignes en **`8.90 s`** !
> **Gain cumulé Axe 3** : porte les exposants pairs uniformes complètement éliminés de **`11` → `16`** (`e_q ∈ {1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17, 25, 31, 34, 49, 62}`, plus `e_q ∈ {64, 73}` déjà identifiés en réserve dans `sprint_41_trackB_t25_scout.py`).

---

## PARTIE III — Fiche de falsifications & murs ouverts vérifiés au Sprint 41

1. **`e_q = 6` (`M ^ 12`, `2e + 1 = 13`, `Blocage 4`) — `[RÉFUTÉ + CONTRE-EXEMPLE]` (sans Pocklington multi-étages + séparation `P.p ≠ 13`)** :
   - Sur `13 ∈ P.m.pf`, la chaîne `13 → {264031, 1803647} → 131 → 79` s'arrête à `5/14` pour `r ≤ 600 000` (`Φ₁₃(79)` n'a aucun diviseur `≤ 600 000`) ;
   - Sur `P.p = 13`, `7 ∣ (13+1)/2` donne `Φ₁₃(7) = 16148168401` (premier `≡ 1 [4]`) et `α` n'est pas borné par `12`.
2. **Résiduel Volet A `ω(d) = 3, e₀ = 1, g = 1` après `T25a` — `[CONJECTURE / NON PROUVÉ]`** :
   - Après `T25a` (`Thm 1–6`), le seul survivant de `ResLockCOmegaGe3G1V9` à `ω(d) = 3, e₀ = 1` vérifie **`P.s ≠ 1`**, **`q₀ % 12 = 11`**, et la scission **`v_{q₀} = 1 + 1`** sur deux premiers distincts (`{q₁, q₂}` avec `2 ≤ e₁, e₂`, ou `{q₁, r}` avec `2 ≤ e₁`, `e₂ = 1`, `q₂² + q₂ + 1 = q₁^c` et un unique pur-`v` `r` à `2 ≤ e_r`, `2 r^{2 e_r} ≤ q₀² + q₀ + 2`).
   - Le verrou résiduel provient du fait que `2 s v² = q₀² + q₀ + 2` est une conique (genre `0`) à paramètre `s` variable (`s ∣ q₁ q₂`) et que `q₁^{2e₁+1}, q₂^{2e₂+1}` à `v_{q₀} = 1` ne donnent que `q₁ q₂ ≲ q₀^{1+ε}` sous *abc* 3-termes seul.
3. **Résiduel Volet A Verrou B (`S_1^s`, `P.p % 12 = 1` & `α = 5, p % 3 = 2`, `Blocage 2`) — `[CONJECTURE / NON PROUVÉ]`** :
   - Pour `D * q = p² ± p + 1` et `p² ∣ Φ₅(q)`, l'identité exacte vérifiée par SymPy donne `D⁴ Φ₅(q) ≡ Φ₅(D) ± p(D³ + 2D² + 3D + 4) (mod p²)`, ce qui ne borne `D` qu'à `D ≫ p^{1/4}` (`q ≪ p^{7/4}`), insuffisant contre la borne *abc* `q > p^{97/102}`.
