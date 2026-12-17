# Track B — Sprint 12 (Cycle 38) : DAG complet prêt-à-formaliser pour **T8** (`LockCOmegaTwoDeep.lean`)

- **Piste sélectionnée (`state/backlog.md`)** : **T8** (`Track B (Math+SymPy) → Track A`, priorité `P2`, statut `in-progress`, `sprints_bloques = 1` avant cette livraison) — *Verrou C profond (`α = 1 ∧ ω(d) = 2`, `strategy/Strategy/Proofs/LockCOmegaTwoDeep.lean`)* : effondrement structurel complet de `ω(d) = 2`, LTE exact `g = q₁^b ∣ 2e₀ + 1`, lemme universel `c₁ = 1` (`¬ (q₀ ∣ g + 1)`, `D = 1`, `P.s ∈ {1, q₁}`, `a₂ = 2e₀`), **élimination inconditionnelle des cas S3 et S4**, obstructions profondes sur les **2 seuls survivants S1 et S2** (incluant `kuhnel_omega_ge_six` fraîchement `[PROUVÉ LEAN]` au Sprint 11), fermeture *abc* 3-termes ($\varepsilon = 1/24$) **de toute la strate `ω(d) = 2` hors `{S1, S2}`** (sans aucune borne `Q₁, Q, R, S, M`), finitude 4-variantes (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`), réduction globale anti-`IMP-12` et filtre anti-*spoof*.
- **Scripts de vérification exacts (`int`/`Fraction`/`sympy`, zéro `float`, `exit 0`)** :
  - Script consolidé final Sprint 12 : [`proofs_or_notes/scripts/sprint_12_trackB_t8_verify.py`](../scripts/sprint_12_trackB_t8_verify.py) (`PYTHONDONTWRITEBYTECODE=1 python3 -B proofs_or_notes/scripts/sprint_12_trackB_t8_verify.py` → **`exit 0`**) ;
  - Scripts historiques complémentaires (Sprints 10–11) : [`sprint_10_trackB_t8_verify.py`](../scripts/sprint_10_trackB_t8_verify.py) (`831` l., `exit 0`) et [`sprint_11_trackB_t8_probes.py`](../scripts/sprint_11_trackB_t8_probes.py) (`520` l., `exit 0`).
- **Statut global de livraison** : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]`** — DAG atomique en **`4` blocs (`~1 350–1 500` lignes Lean, `1` `@[expose] def` + `11` théorèmes publics, `0 instance` [`IMP-06`], `0 sorry`, strict anti-`IMP-12`, zéro modification des modules gelés)**, validé par **`5` sondes Lean `v4.37.0` lecture seule (`3.82 s` à `5.77 s`, `-DwarningAsError=true`, `#print axioms = [propext, Classical.choice, Quot.sound]`)**.

---

## 0. Arbitrage du backlog (`state/backlog.md`) & Isolation absolue

Lecture complète de [`state/backlog.md`](../../state/backlog.md), [`PROGRESS.md`](../../PROGRESS.md) (`IMP-01` à `IMP-14`), [`PROOF_PLAN.md`](../../PROOF_PLAN.md) et [`reports/sprint_11_{progress,blockers}.md`](../../reports/sprint_11_progress.md) :
- **T1a** (`OmegaSixBase.lean` + `OmegaSixRegimes.lean`) et **T1b** (`OmegaSixComplete.lean`, `kuhnel_omega_ge_six`) : `proved` `[PROUVÉ LEAN]` (clos aux Sprints 10–11).
- **T2** (`OmegaSixLowerBoundTight.lean`, $B = 10^{17}$) : `todo` — **priorité `P1` de Track A au Sprint 12** (DAG Track B déjà livré & benchmarké dans [`sprint_02_trackB_dag.md`](sprint_02_trackB_dag.md)).
- **T3**, **T4**, **T6** : `proved` `[PROUVÉ LEAN]` et exportés dans `Strategy.Proofs`.
- **T5** (`EvenExponentsTight.lean`) : `blocked` (`sprints_bloques = 2`, maintenu `blocked` jusqu'à clôture de T2 et T7).
- **T7** (`AssemblyStatusV3.lean`) : `todo` — DAG Track B déjà livré & benchmarké au Sprint 09 ([`sprint_09_trackB_dag.md`](sprint_09_trackB_dag.md)), prêt pour Track A immédiatement après T2.
- **T8 (`LockCOmegaTwoDeep.lean`)** : **seule piste Track B active (`in-progress`, `sprints_bloques = 1`)** sans fiche DAG Markdown sur disque à l'issue des Sprints 10–11. La livraison du présent DAG complet lève le risque de rotation (`sprints_bloques = 2`) et rend T8 100 % prêt pour Track A après T2 → T7.

**Isolation absolue Track B vérifiée à 100 %** : zéro modification sur `strategy/`, `assumptions/`, `PerfectNumber/`, `PROGRESS.md`, `state/backlog.md` et `.lake/` ; zéro `lake build` ; écritures exclusives dans `proofs_or_notes/scripts/sprint_12_trackB_t8_verify.py` et `proofs_or_notes/track_b/sprint_12_trackB_dag.md` (exécutions Python en `-B` sans `__pycache__`).

---

## 1. Avancées mathématiques authentiques de T8 & Pièges réfutés avant formalisation

### 1.1 Saut qualitatif par rapport à T3 (`LockCStrataTight.lean`)

Dans **T3 (`LockCStrataTight.lean`)** (`[PROUVÉ LEAN]`), la strate `α = 1 ∧ ω(d) = 2` ne fermait sous *abc* que `g = 1 ∧ (3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))` ainsi que les sous-strates à premier borné (`q₁ ≤ Q₁` ou `q ≤ Q`), laissant ouvert **tout le régime `1 < g`** ainsi que `g = 1 ∧ e₀ ∈ {1, 2}` avec `P.s` arbitraire.

**T8 (`LockCOmegaTwoDeep.lean`)** accomplit un effondrement complet de `α = 1 ∧ ω(d) = 2` :
1. **Collapse structurel total & LTE exact (`[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`)** :
   - Soit `q₀ = q₁` (**Branche 1** : `σ(q₂^(2e₂)) = q₁^b`, `Odd b`, `3 ≤ b`), soit `q₀ = q₂` avec `g = q₁^b` et `σ(q₁^(2e₁)) = q₂^(c₁)` avec **`Odd c₁`** (le piège `c₁ = 2` au cas `q₁ = 3, σ(3^4) = 11^2` est fermé sans trou par `NagellLjunggren.sq_sigma_three_pow_even_iff` + `q₁ = 3 → q₂ ≠ 11` de `alpha_one_omega_index_eq_two_tight`).
   - Sous **`c₁ = 1`** (`q₀ = σ(q₁^(2e₁))`, `(2e₁+1).Prime`, `13 ≤ q₀`, `q₁ ∣ q₀ - 1`), le lemme **LTE** (`Nat.multiplicity_pow_sub_pow`) force **`v_{q₁}(σ(q₀^(2e₀))) = v_{q₁}(2e₀ + 1)`**, donc **`g = q₁^b ∣ 2e₀ + 1 ∧ g ≤ 2e₀ + 1`**.
   - **Lemme universel `c₁ = 1`** : puisque `q₁^(2e₁+1) ≡ 1 [MOD q₀]` avec `2e₁ + 1` impair, on a toujours **`¬ (q₀ ∣ q₁^b + 1)`**, ce qui entraîne gratuitement pour **tout** `b ≥ 0` :
     * `¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)` ;
     * **`P.s = 1 ∨ P.s = q₁`** ;
     * **`a₂ = P.index.factorization q₀ = 2 * e₀`** ;
     * **`Nat.Coprime (g * (q₀ - 1) - 1) (q₀ ^ (2 * e₀ + 1))`** (`D = 1` automatique dans l'identité *abc* !).
2. **Élimination INCONDITIONNELLE de S3 et S4 — tout `1 < g ∧ e₀ ≤ 2` est tué (`[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`)** :
   - Pour `e₀ ≤ 2`, `g ∣ 2e₀ + 1` ne laisse que `g ∈ {1, 3}` (`e₀ = 1`) et `g ∈ {1, 5}` (`e₀ = 2`).
   - **S3 (`g = 3, e₀ = 1, q₁ = 3`)** : tué en `15` lignes inconditionnellement (`a₂ = 2 * e₀ = 2`, contredisant `3 ≤ a₂` de `alpha_one_omega_index_eq_two_tight` pour `q₁ < 7`, compilé en Sonde B).
   - **S4 (`g = 5, e₀ = 2, q₁ = 5`)** : tué inconditionnellement (`a₂ = 2 * e₀ = 4` ; `q₀ % 3 = 1 ⇒ P.p % 3 = 1 ⇒ 3 ∤ P.v, P.s, P.u ⇒ ¬ (3 ∣ n)` ⇒ `8 ≤ omega n` par `eight_le_omega_of_not_three_dvd` ⇒ `6 ≤ omega m₀ ≤ a₂ = 4`, contradiction, compilé en Sonde B).
3. **Fermeture *abc* 3-termes ($\varepsilon = 1/24$) unifiée de TOUTES les branches hors `{S1, S2}` (`[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`)** :
   - **Branches 1 (`q₀ = q₁`) et 2a (`q₀ = q₂, 3 ≤ c₁`)** : lemme unifié de Nagell–Ljunggren `rad^9 < c_abc^8` ⇒ `c_abc^2 < K(1/24)^27` ⇒ **`(q₁ * q₂ : ℝ) < K(1/24)^9`** (compilé en Sonde C).
   - **Branche 2b unifiée (`c₁ = 1 ∧ 3 ≤ e₀`, couvrant SIMULTANÉMENT `g = 1` ET `1 < g`)** :
     * **Modèle 1 (retenu comme preuve canonique — compilé en Sonde C en `5.77 s`, puissance `72`)** : `R₀ = a * q₀ * (q₀ - 1) * P.v < g * q₀^3 * P.v < (2e₀ + 1) * q₀^(e₀ + 3)` ⇒ **`(q₀ : ℝ) ^ 18 < K (1 / 24) ^ 24 * (7 : ℝ) ^ 25`**.
     * **Borne automatique `3 < K(1/24)`** (triplet copremier `3 + 125 = 128`, `rad = 30`, compilé en Sonde C) : dès `K (1 / 24) < M₀`, on a automatiquement **`4 ≤ M₀`**, d'où `7^25 < 3^57 < M₀^57` et `rad(d)^9 < q₀^18 < M₀^24 * M₀^57 = (M₀^9)^9` ⇒ **`radical P.index < M₀ ^ 9`** unifié avec Branches 1 & 2a !
     * *(Bonus vérifié numériquement, optionnel : **Modèle 1b** via `R₀^2 < g * q₀^(2e₀ + 6)` donne `(q₀ : ℝ)^36 < K(1/24)^48 * 7^25` et `rad(d) < M₀^7` dès `2 ≤ M₀`, mais n'améliore pas le goulot global `M₀^9` fixé par Branches 1 & 2a et demande puissance `144`.)*
   - **Conséquence globale** : sous `EffectiveABC`, `ABC`, `NTermABC` ou `BakerExplicitABCStmt`, l'ensemble **`{n | Odd n ∧ Nat.Perfect n ∧ ∃ P, P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}`** (contenant **100 % de `1 < g`**, **100 % de `P.s ≠ 1`**, **100 % de `q₀ = q₁`**, **100 % de `c₁ ≥ 3`** et **100 % de `e₀ ≥ 3`**) est **effectivement borné et FINI sans aucun paramètre `Q₁, Q, R, S, M`** !
4. **Obstructions profondes sur les 2 seuls survivants hyper-rigides S1 & S2 (`P.s = 1 ∧ g = 1 ∧ q₀ = q₂ = σ(q₁^(2e₁))`) (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`)** :
   - **S1 (`e₀ = 1`)** : `P.s = 1`, `a₁ = 2e₁`, `a₂ = 2`, `3, 5, 7 ∤ n` (nouveau : `4*(q₀² + q₀ + 2) = (2q₀ + 1)² + 7` ⇒ `49 ∤ q₀² + q₀ + 2` ⇒ `7 ∤ P.v`), **`27 ≤ omega n`**, **`24 ≤ omega P.v`**, `q₀ % 16 = 15`, `q₀ % 3 = 2`, `q₁ % 12 = 1`, `13 ≤ q₁`, `(2e₁ + 1) % 12 = 11`, **`47 ≤ 2e₁ + 1`**, `23 ≤ e₁`, **`13^46 < q₀`**, **`13^92 < P.p`**, **et dichotomie gratuite** : soit `∃ r ∈ P.v.primeFactors, ∃ c, Odd c ∧ 3 ≤ c ∧ σ(r^(2e_r)) = q₁^c` (cas bornant `r * q₁ < K(1/24)^9` via Thm 6 !), soit tous les `≥ 23` premiers `r ∣ v` ont `c_r = 1` (`23` exposants premiers impairs distincts ⇒ max `≥ 89`, `r ≥ 11` ⇒ **`11^88 < q₁ ∧ 11^4048 < q₀`** !).
   - **S2 (`e₀ = 2`)** : **kill complet de `P.s = q₁`** (mod `81` pour `2 ≤ e₁`, `71² < 5157 < 72²` pour `e₁ = 1`) ⇒ **`P.s = 1`**, `a₁ = 2e₁`, `a₂ = 4`, `q₀ % 8 = 7`, `q₀ % 5 ≠ 1`, `q₁ % 4 = 1`, `13 ≤ q₁`, `Odd e₁`, **`5, 7, 11 ∤ n`**, **`13 ∤ P.v`**, **`6 ≤ omega n ∧ 3 ≤ omega P.v`** (via `kuhnel_omega_ge_six`, `[PROUVÉ LEAN]`), et **disjonction `3 ∤ n` vs `3 ∣ P.v`** :
     * `¬ (3 ∣ n)` ⇒ `27 ≤ omega n ∧ 24 ≤ omega P.v ∧ 23 ≤ 2e₁ + 1 ∧ 11 ≤ e₁ ∧ 13^22 < q₀ ∧ 13^88 < P.p` ;
     * `3 ∣ P.v` ⇒ `q₀ % 9 = 4 ∧ q₀ % 72 = 31 ∧ σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ q₁ ^ (2 * e₁) * q₀ ^ 3`.

### 1.2 Pièges et fausses intuitions réfutés avant formalisation (`[RÉFUTÉ + CONTRE-EXEMPLE]`)

| # | Affirmation candidate testée | Verdict | Contre-exemple exact & Correctif retenu |
| :---: | :--- | :--- | :--- |
| **1** | Omettre `hq₀.Prime` ou `Odd p` dans le lemme LTE | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | `q₀ = 49, p = 3, m = 5` (`v₃(σ(49⁴)) ≠ v₃(5)`), `q₀ = 1` (`v₃(σ(1)) = 0 ≠ 1`), et `p = 2, q₀ = 3` (`(3²-1)/2 = 4 ≡ 0 [MOD 4]`). **Correctif** : imposer explicitement `hp : p.Prime`, `hp_odd : Odd p`, `hq : q.Prime`, `hmod : p ∣ q - 1`, `hm : 1 ≤ m` (validé en Sonde A). |
| **2** | Omettre `¬ (q₀ ∣ P.v)` ou `¬ (q₀ ∣ P.s)` dans `a₂ = 2 * e₀` | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | `s = 1, u = 13, v = 13` donne `e₀ = 2` mais `a₂ = 2 ≠ 4` ; `s = 13, u = 13, v = 1` donne `e₀ = 2` mais `a₂ = 3 ≠ 4`. **Correctif** : toujours fournir `hns : ¬ (q₀ ∣ P.s)` et `hnv : ¬ (q₀ ∣ P.v)` (livrés par le lemme universel `c₁ = 1`, compilé en Sonde B). |
| **3** | Dans Modèle 1 (`q₀^18 < K(1/24)^24 * 7^25`), déduire `rad(d) < M₀^9` depuis `2 ≤ M₀` seul | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | À `M₀ = 2`, `2^24 * 7^25 > 2^90 > 2^81 = (2^9)^9` (et `225 * 2^3 = 1800 > 512`). **Correctif** : prouver `three_lt_K_one_twentyfourth_lc2` (`3 + 125 = 128` ⇒ `3 < K(1/24)`), qui force automatiquement `4 ≤ M₀` dès `K(1/24) < M₀` (et `7^25 < 3^57 < M₀^57`, validé en Sonde C). |
| **4** | Déduire `13 ≤ omega P.v` depuis `15 ≤ omega n` dans S1 | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | Piège off-by-1 : `omega n = 3 + omega P.v` (`{P.p, q₁, q₀}` disjoints de `P.v.primeFactors`), donc `15 ≤ omega n` donne `12 ≤ omega P.v` (et `27 ≤ omega n` donne **`24 ≤ omega P.v`**). |
| **5** | Forcer `q₀ % 16` ou une obstruction 2-adique supplémentaire dans S2 | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | Identité exacte `f(8t - 1) / 2 = 2048t⁴ - 768t³ + 128t² - 8t + 1 ≡ 1 [MOD 8]` pour tout `t ∈ ℤ` : par Hensel sur `ℤ₂`, **tous** les résidus `q₀ ≡ 7 [MOD 8]` survivent mod `16, 32, 64, 128`. Ne pas tenter d'obstruction 2-adique au-delà de `q₀ % 8 = 7`. |
| **6** | Supposer période `6` pour `σ(q₁^(k-1)) mod 9` dans S2 (`3 ∣ P.v`) | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | Pour `q₁ % 9 ∈ {1, 4, 7}`, la période mod `9` est **`9`** (et non `6`), forçant `k % 9 = 4` (`k % 36 = 31`). |
| **7** | Éliminer S1 ou S2 par un système fini de congruences seul | **`[CONJECTURE / NON PROUVÉ]`** | S1 et S2 restent les deux seuls verrous résiduels authentiques de `ω(d) = 2` (courbe de genre 1 `2v² = q₀⁴+q₀³+q₀²+q₀+2` pour S2 ; équation de Goormaghtigh `σ(r_i^(2e_i)) = q₁` / Pell `2v² = q₀²+q₀+2` pour S1). Ils sont encapsulés proprement par `IsLockCOmegaTwoSurvivorS1S2`. |

---

## 2. Imports exacts, conventions Lean `v4.37.0` & pièges tactiques pré-détectés (`[BENCHMARK LEAN OK]`)

- **Fichier cible** : `strategy/Strategy/Proofs/LockCOmegaTwoDeep.lean` (puis ajouter `public import Strategy.Proofs.LockCOmegaTwoDeep` dans `strategy/Strategy/Proofs.lean`).
- **Invariants (`IMP-01` à `IMP-14`)** : `module`, `public section`, `namespace Strategy.Proofs`, suffixe privé **`_lc2`**, **zéro `instance`** (`IMP-06`), **zéro `sorry`**, **zéro `axiom`/`admit`/`unsafe`/`native_decide`**, `@[expose]` sur `IsLockCOmegaTwoSurvivorS1S2`, strict anti-`IMP-12`.
- **Header d'imports exact (validé en Sondes A–E sous `-DwarningAsError=true`, `3.82–5.77 s`, `0` collision, `0` warning)** :
```lean
module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockCStrataTight
public import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.OmegaSixComplete
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma
```

> **Visibilité confirmée (Sonde E, `4.44 s`)** : tous les `20` théorèmes amont nécessaires (`alpha_one_omega_index_eq_two_classification`, `alpha_one_omega_index_eq_two_tight`, `alpha_one_cofactor_one_tight_structure`, `alpha_one_unique_euler_generator`, `alpha_one_euler_generator_cofactor_structure`, `radical_sigma_component_dvd_index`, `coprime_prime_sigma_one_prime_pow`, `no_sq_sigma_prime_pow_even_of_prime_ge_five`, `sq_sigma_three_pow_even_iff`, `eight_le_omega_of_not_three_dvd`, `twentyseven_le_omega_of_not_three_five_seven_dvd`, `kuhnel_omega_ge_six`, `bounded_radical_index_odd_perfect_effective_bound`, `bounded_radical_index_and_primeFactors_finite_of_abc`, `baker_explicit_abc_imp_effective_abc`, `effective_abc_of_nterm_abc`, `no_odd_perfect_of_effective_abc_and_alpha_one_strata`, `descartesSpoof_lock_c_strata_tight_filter`, `Nat.multiplicity_pow_sub_pow`, `Nat.multiplicity_eq_factorization`) sont directement visibles sans aucun import supplémentaire.

### Pièges Lean `v4.37.0` (`-DwarningAsError=true`) pré-détectés par Sondes A–E
1. **Dépréciations interdites** :
   - Utiliser `add_apply` (jamais `Finsupp.add_apply` ni `Finsupp.coe_add`) ;
   - Utiliser `Finset.prod_le_prod_of_subset_of_one_le` (sans `'`) ;
   - Utiliser `push Not` (jamais `push_neg`) ;
   - Utiliser `have : Fact p.Prime := ⟨hp⟩` (jamais `haveI`, interdit par `linter.style.haveILetI`) ;
   - Utiliser `Nat.multiplicity_pow_sub_pow` + `Nat.multiplicity_eq_factorization` (jamais `padicValNat.pow_sub_pow`).
2. **Signature `EffectiveABCConjectureStmt K`** : `(hABC (1 / 24) (by norm_num)).1` donne `0 < K (1 / 24)` et `.2 a b c ha hb heq hcop` prend **4** arguments (`0 < a`, `0 < b`, `a + b = c`, `Nat.Coprime a b`, pas de `0 < c`).
3. **Éviter `simp only [Nat.add_mod, Nat.pow_mod]`** (risque de boucle `maxRecDepth`) : dans S4, écrire `have ⟨t, ht⟩ : ∃ t, q₀ = 3 * t + 1 := ...` puis `omega` ; pour les petits modules fixes (`5, 7, 9, 11, 13, 49, 72, 81`), les lemmes `∀ r < M, ...` passent instantanément par `by decide` (tous validés en Sonde E).
4. **Anti-`IMP-04` (pas de gros entiers dans `decide`/`norm_num`)** :
   - `3^24 * 30^25 < 128^24` : factoriser via `3^5 < 2^8`, `3^4 * 5 < 2^9`, `5^3 < 2^7` (`by decide`, validé Sonde E) ;
   - `7^25 < 3^57` : factoriser via `(7^5)^5 < (3^9)^5` (`7^5 < 3^9` donne déjà `7^25 < 3^45 < 3^57`, validé Sonde E !).
5. **Soustraction `ℕ` (`IMP-01`)** : dans Thm 1, utiliser `Nat.sub_add_cancel hm` ; dans Modèle 1, utiliser `(alpha_one_euler_generator_cofactor_structure ...)` qui fournit déjà `1 ≤ g * (q₀ - 1) - 1` et l'identité exacte `(g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2` ; dans la soustraction d'exposants réels `44 * e₀ - 78`, réécrire `(q₀ : ℝ) ^ (72 * (2 * e₀ + 1)) = (q₀ : ℝ) ^ (44 * e₀ - 78) * (q₀ : ℝ) ^ (100 * e₀ + 150)`.
6. **Unicité de `(q₁, q₀)`** : dans Thms 3, 4, 5, 7, identifier `(q₁, q₀)` aux témoins de Thm 2 via `Finset.pair_eq_pair_iff` + `hlt` + `alpha_one_unique_euler_generator` (exactement comme `LockCStrataTight.lean:1170`).

---

## 3. DAG atomique complet en `4` blocs (`~1 350–1 500` lignes Lean, `1` `def` + `11` théorèmes publics)

### Bloc 1 (`~350` lignes) — Auxiliaires `_lc2`, LTE exact (`Nat.multiplicity_pow_sub_pow`), Collapse `ω(d) = 2` & Lemme universel `c₁ = 1` `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`

**Auxiliaires privés `_lc2`** (~130 l.) :
- `m_pos_lc2`, `index_pos_lc2`, `index_odd_lc2`, `v_odd_lc2`, `s_pos_lc2`, `u_pos_lc2`, `v_pos_lc2` ;
- `not_dvd_pow_add_one_of_eq_sigma_even_lc2` (**compilé Sonde A**, ~25 l., `Int.ModEq`, zéro import `ZMod`) : si `q₁.Prime`, `q₀.Prime`, `Odd q₀`, `q₀ = σ 1 (q₁ ^ (2 * e₁))`, alors `∀ b : ℕ, ¬ (q₀ ∣ q₁ ^ b + 1)` ;
- `prime_of_sigma_prime_pow_prime_lc2` (~25 l.) : si `r.Prime`, `1 ≤ e`, `(σ 1 (r ^ (2 * e))).Prime`, alors `(2 * e + 1).Prime` (si `1 < d < 2 * e + 1` divise `2 * e + 1`, `σ 1 (r ^ (d - 1))` est un diviseur strict de `σ 1 (r ^ (2 * e))`) ;
- `a2_eq_two_mul_e0_lc2` (**compilé Sonde B**, ~20 l.) : `q₀.Prime → ¬ (q₀ ∣ P.s) → ¬ (q₀ ∣ P.v) → P.index.factorization q₀ = 2 * P.m.factorization q₀`.

**Thm 1 — LTE exact sur `σ 1 (q ^ (m - 1))`** (~30 l., **compilé Sonde A en `3.95 s`**) :
```lean
theorem factorization_sigma_prime_pow_eq_of_mod_one
    {p q m : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime)
    (hmod : p ∣ q - 1) (hm : 1 ≤ m) :
    (σ 1 (q ^ (m - 1))).factorization p = m.factorization p
```
*Esquisse validée* : `(q - 1) * σ 1 (q ^ (m - 1)) = q ^ m - 1` (`one_add_pred_mul_sigma_one_prime_pow` + `Nat.sub_add_cancel hm`) ; `have : Fact p.Prime := ⟨hp⟩` ; `Nat.multiplicity_pow_sub_pow hp_odd hq.one_lt hmod hp_ndvd_q (by omega)` + `Nat.multiplicity_eq_factorization hp` + `Nat.factorization_mul` + `add_apply` + `omega`.

**Thm 2 — Effondrement structurel complet de `α = 1 ∧ ω(d) = 2`** (~190 l.) :
```lean
theorem alpha_one_omega_two_generator_collapse
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2) :
    ∃ q₁ q₂ q₀ : ℕ,
      let e₁ := P.m.factorization q₁
      let e₂ := P.m.factorization q₂
      let e₀ := P.m.factorization q₀
      let g := eulerGeneratorCofactor P q₀
      q₁.Prime ∧ q₂.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ q₁ < q₂ ∧
      P.index.primeFactors = {q₁, q₂} ∧ radical P.index = q₁ * q₂ ∧
      q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * e₀)) ∧ (q₀ = q₁ ∨ q₀ = q₂) ∧
      (q₀ = q₁ →
        ∃ b : ℕ, σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b ∧ Odd b ∧ 3 ≤ b ∧
          b ≤ P.index.factorization q₁) ∧
      (q₀ = q₂ →
        (∃ b : ℕ, g = q₁ ^ b ∧ b ≤ P.index.factorization q₁) ∧
        ∃ c₁ : ℕ, σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ c₁ ∧ Odd c₁ ∧ 1 ≤ c₁ ∧
          c₁ ≤ P.index.factorization q₂ ∧
          (c₁ = 1 →
            q₀ = σ 1 (q₁ ^ (2 * e₁)) ∧ (2 * e₁ + 1).Prime ∧
            13 ≤ q₀ ∧ q₁ ∣ q₀ - 1 ∧ g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1 ∧
            ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧
            (P.s = 1 ∨ P.s = q₁) ∧ P.index.factorization q₀ = 2 * e₀ ∧
            Nat.Coprime (g * (q₀ - 1) - 1) (q₀ ^ (2 * e₀ + 1))))
```
*Esquisse validée* : `alpha_one_omega_index_eq_two_classification` + `alpha_one_omega_index_eq_two_tight` ; pour `q₀ = q₂` : `g ∣ d` et `Nat.Coprime g q₀` donnent `g = q₁^b` (`b ≤ a₁`) ; unicité `alpha_one_unique_euler_generator` + `(radical_sigma_component_dvd_index n P q₁ hq₁_m).2` + `coprime_prime_sigma_one_prime_pow` donnent `σ(q₁^(2e₁)) = q₂^c₁` (`1 ≤ c₁ ≤ a₂`) ; `Odd c₁` via `no_sq_sigma_prime_pow_even_of_prime_ge_five` (`5 ≤ q₁`) et `sq_sigma_three_pow_even_iff` + `q₁ = 3 → q₂ ≠ 11` (`q₁ = 3`) ; pour `c₁ = 1` : `Thm 1` donne `b ≤ (2e₀ + 1).factorization q₁` ⇒ `g ∣ 2e₀ + 1 ∧ g ≤ 2e₀ + 1` ; `not_dvd_pow_add_one_of_eq_sigma_even_lc2` + `alpha_one_euler_generator_cofactor_structure` + `a2_eq_two_mul_e0_lc2` donnent `¬ (q₀ ∣ g + 1)`, `¬ (q₀ ∣ P.s)`, `¬ (q₀ ∣ P.v)`, `P.s ∈ {1, q₁}`, `a₂ = 2e₀` et `Nat.Coprime (g*(q₀-1)-1) (q₀^(2e₀+1))`.

---

### Bloc 2 (`~420` lignes) — Kills inconditionnels S3 & S4 + Structures hyper-rigides S1 & S2 (`100 % ℕ`) `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`

**Auxiliaires privés `_lc2`** (~110 l.) :
- `omega_n_eq_three_add_omega_v_lc2` : sous `P.s = 1`, `P.index.primeFactors = {q₁, q₀}`, `¬ (q₁ ∣ P.v)`, `¬ (q₀ ∣ P.v)`, prouve `omega n = 3 + omega P.v` et `∀ r ∈ P.v.primeFactors, r ≠ q₁ ∧ r ≠ q₀ ∧ r ≠ P.p` ;
- `card_v_primes_sigma_eq_q1_pow_lc2` : dans `P.s = 1`, `P.index = q₁^(2e₁) * q₀^a₂`, `σ(q₁^(2e₁)) = q₀`, montre que `∏_{r ∈ P.v.primeFactors} σ(r^(2e_r)) = q₁^(2e₁) * q₀^(a₂ - 1)`, donc l'ensemble `S_v := P.v.primeFactors.filter (fun r ↦ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))))` vérifie **`omega P.v ≤ S_v.card + (a₂ - 1)`**, `∀ r ∈ S_v, ∃ c, Odd c ∧ 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c`, et **`S_v.card ≤ 2 * e₁`** ;
- `sigma_even_strictMono_base_lc2` (`1 ≤ e → r₁ < r₂ → σ 1 (r₁ ^ (2 * e)) < σ 1 (r₂ ^ (2 * e))`) et `odd_primes_le_88_card_lc2 : ((Finset.range 89).filter (fun p ↦ Odd p ∧ Nat.Prime p)).card = 22 := by decide` (validé Sonde E).

**Thm 3 — Élimination inconditionnelle de S3 (`g = 3, e₀ = 1`) et S4 (`g = 5, e₀ = 2`) + `P.s = 1` forcé sur S1–S2** (~110 l., **cœur S3 & S4 compilé Sonde B en `5.13 s`**) :
```lean
theorem alpha_one_omega_two_kill_s3_s4
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₂ : ℕ} (hpf : P.index.primeFactors = {q₁, q₂}) (hlt : q₁ < q₂)
    (hq₂_m : q₂ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₂)
    (he₀_le2 : P.m.factorization q₂ ≤ 2) :
    eulerGeneratorCofactor P q₂ = 1 ∧ P.s = 1 ∧
    (P.m.factorization q₂ = 1 ∨ P.m.factorization q₂ = 2)
```
*Esquisse validée* : `e₀ ∈ {1, 2}` ; par Thm 2, `g = q₁^b ∣ 2e₀ + 1` :
- Si `1 < g` et `e₀ = 1` (**S3**) : `g = 3, q₁ = 3`, `a₂ = 2 * 1 = 2`, contredit `3 ≤ a₂` (`alpha_one_omega_index_eq_two_tight`).
- Si `1 < g` et `e₀ = 2` (**S4**) : `g = 5, q₁ = 5`, `a₂ = 2 * 2 = 4`, `5^(2e₁+1) % 3 = 2 ⇒ q₂ % 3 = 1 ⇒ P.p % 3 = 1 ⇒ ¬ (3 ∣ n)` ⇒ `8 ≤ omega n` (`eight_le_omega_of_not_three_dvd`) ⇒ `6 ≤ omega m₀ ≤ a₂ = 4`, contradiction.
- Donc `g = 1`. Reste à exclure `P.s = q₁` (seule alternative à `P.s = 1` d'après Thm 2) :
  * si `e₀ = 1` : `2 * q₁ * P.v^2 = q₂^2 + q₂ + 2 ≡ 4 [MOD q₁]`, impossible (`Odd q₁`) ;
  * si `e₀ = 2` : `2 * q₁ * P.v^2 = q₂^4 + q₂^3 + q₂^2 + q₂ + 2 ≡ 6 [MOD q₁]` ⇒ `q₁ = 3` ; si `e₁ = 1`, `q₂ = 13`, `P.v^2 = 5157` (`71^2 < 5157 < 72^2`, `omega`) ; si `2 ≤ e₁`, `3^(2e₁+1) % 162 = 81` (`q₂ % 81 = 40`) ⇒ `(6 * P.v^2) % 81 = 27`, contredisant `∀ r < 81, (6 * r ^ 2) % 81 ≠ 27` (`by decide`, validé Sonde E). Donc `P.s = 1`.

**Thm 4 — Structure hyper-rigide du survivant S1 (`g = 1, e₀ = 1`)** (~105 l.) :
```lean
theorem alpha_one_omega_two_survivor_s1_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 1) :
    let e₁ := P.m.factorization q₁
    eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧
    P.p = q₀ ^ 2 + q₀ + 1 ∧ 2 * P.v ^ 2 = q₀ ^ 2 + q₀ + 2 ∧
    P.index.factorization q₁ = 2 * e₁ ∧ P.index.factorization q₀ = 2 ∧
    ¬ (3 ∣ n) ∧ ¬ (5 ∣ n) ∧ ¬ (7 ∣ n) ∧ 27 ≤ omega n ∧ 24 ≤ omega P.v ∧
    q₀ % 16 = 15 ∧ q₀ % 3 = 2 ∧ q₁ % 12 = 1 ∧ 13 ≤ q₁ ∧
    (2 * e₁ + 1).Prime ∧ (2 * e₁ + 1) % 12 = 11 ∧ 47 ≤ 2 * e₁ + 1 ∧ 23 ≤ e₁ ∧
    13 ^ 46 < q₀ ∧ 13 ^ 92 < P.p ∧
    ((∃ r ∈ P.v.primeFactors, ∃ c : ℕ,
        Odd c ∧ 3 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c) ∨
      (11 ^ 88 < q₁ ∧ 11 ^ 4048 < q₀))
```
*Esquisse validée* : `Thm 3` + `alpha_one_cofactor_one_tight_structure` donnent `g = 1, P.s = 1, q₀ % 16 = 15, q₀ % 3 = 2` ⇒ `q₁ % 12 = 1, 13 ≤ q₁, (2e₁+1) % 12 = 11` ; `3 ∤ P.v`, `5 ∤ P.v`, `7 ∤ P.v` (`∀ r < 49, (r^2 + r + 2) % 49 ≠ 0`, validé Sonde E) ⇒ `¬ (3 ∣ n) ∧ ¬ (5 ∣ n) ∧ ¬ (7 ∣ n)` ⇒ `27 ≤ omega n` (`twentyseven_le_omega_of_not_three_five_seven_dvd`) ⇒ `24 ≤ omega P.v` ⇒ `23 ≤ S_v.card ≤ 2 * e₁` ⇒ `24 ≤ 2 * e₁` ⇒ `47 ≤ 2 * e₁ + 1` (seuls `11, 23` sont `< 47` et `≡ 11 [MOD 12]`, `35` est composé), `13^46 < q₀`, `13^92 < P.p` ; enfin si tous `r ∈ S_v` ont `c_r = 1`, `r ↦ 2 * e_r + 1` est injective (`sigma_even_strictMono_base_lc2`) à valeurs dans les premiers impairs (`prime_of_sigma_prime_pow_prime_lc2`), donc contre `odd_primes_le_88_card_lc2 = 22` il existe `r ∈ S_v` (`11 ≤ r`) avec `89 ≤ 2 * e_r + 1`, d'où `11^88 < q₁` et `11^4048 = (11^88)^46 < q₁^46 < q₀`.

**Thm 5 — Structure hyper-rigide du survivant S2 (`g = 1, e₀ = 2`)** (~95 l.) :
```lean
theorem alpha_one_omega_two_survivor_s2_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 2) :
    let e₁ := P.m.factorization q₁
    eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧
    P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ∧
    2 * P.v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 ∧
    P.index.factorization q₁ = 2 * e₁ ∧ P.index.factorization q₀ = 4 ∧
    q₀ % 8 = 7 ∧ q₀ % 5 ≠ 1 ∧ q₁ % 4 = 1 ∧ 13 ≤ q₁ ∧
    (2 * e₁ + 1).Prime ∧ Odd e₁ ∧
    ¬ (5 ∣ n) ∧ ¬ (7 ∣ n) ∧ ¬ (11 ∣ n) ∧ ¬ (13 ∣ P.v) ∧
    6 ≤ omega n ∧ 3 ≤ omega P.v ∧
    ((¬ (3 ∣ n) ∧ 27 ≤ omega n ∧ 24 ≤ omega P.v ∧
        23 ≤ 2 * e₁ + 1 ∧ 11 ≤ e₁ ∧ 13 ^ 22 < q₀ ∧ 13 ^ 88 < P.p) ∨
      (3 ∣ P.v ∧ q₀ % 9 = 4 ∧ q₀ % 72 = 31 ∧
        σ 1 (3 ^ (2 * P.m.factorization 3)) ∣ q₁ ^ (2 * e₁) * q₀ ^ 3))
```
*Esquisse validée* : `Thm 3` + `alpha_one_cofactor_one_tight_structure` donnent `g = 1, P.s = 1, q₀ % 8 = 7, q₀ % 5 ≠ 1` ⇒ `q₁ % 4 = 1, 13 ≤ q₁, Odd e₁` ; les `decide` validés en Sonde E sur `mod 5, 7, 11, 13` donnent `¬ (5 ∣ n) ∧ ¬ (7 ∣ n) ∧ ¬ (11 ∣ n) ∧ ¬ (13 ∣ P.v)` ; `kuhnel_omega_ge_six` donne `6 ≤ omega n` ⇒ `3 ≤ omega P.v` ; enfin disjonction `by_cases h3 : 3 ∣ n` :
- `¬ (3 ∣ n)` : `twentyseven_le_omega_of_not_three_five_seven_dvd` ⇒ `24 ≤ omega P.v` ⇒ `21 ≤ S_v.card ≤ 2 * e₁` ⇒ `22 ≤ 2 * e₁` ⇒ `23 ≤ 2 * e₁ + 1` (`11 ≤ e₁`, `13^22 < q₀`, `13^88 < P.p`).
- `3 ∣ n` : comme `3 ∉ {P.p, q₁, q₀}` et `P.s = 1`, on a `3 ∣ P.v` ⇒ `9 ∣ f(q₀)` ⇒ `q₀ % 9 = 4` et `q₀ % 72 = 31` (`decide`, validé Sonde E), et `σ(3^(2e₃)) ∣ σ(P.v^2) = q₁^(2e₁) * q₀^3`.

---

### Bloc 3 (`~330` lignes) — *abc* à `ε = 1/24` (Nagell–Ljunggren + Modèle 1 unifié `g ≥ 1` + `rad(d) < M₀^9`) `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`

**Auxiliaires privés `_lc2` (tous compilés en Sonde C en `5.77 s`)** :
- `three_lt_K_one_twentyfourth_lc2 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) : (3 : ℝ) < K (1 / 24)` (`3 + 125 = 128`, `rad = 30`, factorisé `3^5 < 2^8`, `3^4*5 < 2^9`, `5^3 < 2^7`, `IMP-04`-proof) ;
- `radical_le_of_primeFactors_subset_lc2` ;
- `two_mul_add_one_le_seven_mul_pow_two_lc2 (e : ℕ) (he : 3 ≤ e) : 2 * e + 1 ≤ 7 * 2 ^ (e - 3)`.

**Définition publique `@[expose]`** (validée Sonde E) :
```lean
@[expose] def IsLockCOmegaTwoSurvivorS1S2 {n : ℕ} (P : OddPerfectParams n) : Prop :=
  ∃ q₁ q₀ : ℕ,
    P.index.primeFactors = {q₁, q₀} ∧ q₁ < q₀ ∧
    q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
    σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ ∧
    eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧
    (P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2)
```

**Thm 6 — Borne *abc* 3-termes de Nagell–Ljunggren ($\varepsilon = 1/24$, Branches 1 & 2a)** (~75 l., **compilé Sonde C**) :
```lean
theorem nagell_ljunggren_sigma_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r e c : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hr : r.Prime) (hr3 : 3 ≤ r)
    (he : 1 ≤ e) (hc : 3 ≤ c) (hσ : σ 1 (q ^ (2 * e)) = r ^ c) :
    ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ 2 < K (1 / 24) ^ 27 ∧
    ((q * r : ℕ) : ℝ) < K (1 / 24) ^ 9
```

**Thm 7 — Borne *abc* 3-termes de Branche 2b unifiée (`g ≥ 1`, `3 ≤ e₀`, Modèle 1)** (~125 l., **cœur compilé Sonde C**) :
```lean
theorem omega_two_branch2b_ge_three_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : 3 ≤ P.m.factorization q₀) :
    (q₀ : ℝ) ^ 18 < K (1 / 24) ^ 24 * (7 : ℝ) ^ 25 ∧
    (∀ M₀ : ℕ, K (1 / 24) < (M₀ : ℝ) → radical P.index < M₀ ^ 9)
```
*Esquisse validée* : fonctionne uniformément pour `g = 1` et `1 < g` (`g = q₁^b`, `P.s ∈ {1, q₁}`, `a = g*(q₀-1) - 1`, `b = q₀^(2e₀+1)`, `c = 2*g*(q₀-1)*P.s*P.v^2`, `Nat.Coprime a b` par Thm 2, `g*P.s*P.v^2 < q₀^(2e₀)`, `rad(a*b*c) < g*q₀^(e₀+3) ≤ (2e₀+1)*q₀^(e₀+3)` ⇒ `(rad)^3 < 7^3 * q₀^(4e₀+6)` ⇒ puissance `72` ⇒ `q₀^(44e₀-78) < K(1/24)^72 * 7^75` ⇒ `q₀^18 < K(1/24)^24 * 7^25`). Puis `three_lt_K_one_twentyfourth_lc2` + `K(1/24) < M₀` donne `4 ≤ M₀`, et `7^25 < 3^45 < 3^57 ≤ M₀^57` (`7^5 < 3^9`) donne `(rad d)^9 < q₀^18 < M₀^24 * M₀^57 = (M₀^9)^9` ⇒ `radical P.index < M₀^9`.

**Thm 8 — Dichotomie globale `rad(d) < M₀^9 ∨ IsLockCOmegaTwoSurvivorS1S2 P`** (~65 l.) :
```lean
theorem alpha_one_omega_two_radical_bound_or_s1_s2 (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (M₀ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2) :
    radical P.index < M₀ ^ 9 ∨ IsLockCOmegaTwoSurvivorS1S2 P
```
*Esquisse validée* : décomposer via `Thm 2` :
- `q₀ = q₁` ⇒ `Thm 6` ⇒ `radical P.index = q₁ * q₂ < M₀^9` ;
- `q₀ = q₂ ∧ 3 ≤ c₁` ⇒ `Thm 6` ⇒ `radical P.index = q₁ * q₂ < M₀^9` ;
- `q₀ = q₂ ∧ c₁ = 1 ∧ 3 ≤ e₀` ⇒ `Thm 7` ⇒ `radical P.index < M₀^9` ;
- `q₀ = q₂ ∧ c₁ = 1 ∧ e₀ ≤ 2` ⇒ `Thm 3` ⇒ `Or.inr ⟨q₁, q₂, ...⟩ : IsLockCOmegaTwoSurvivorS1S2 P`.

---

### Bloc 4 (`~300` lignes) — Finitude 4-variantes, Réduction globale anti-`IMP-12` & Filtre anti-*spoof* `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`

**Thm 9 — Borne effective & finitude 4-variantes de toute la strate `ω(d) = 2` hors `{S1, S2}` (et en particulier tout `1 < g` et tout `P.s ≠ 1`)** (~115 l.) :
```lean
theorem alpha_one_omega_two_non_s1_s2_finite_of_abc :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → ¬ IsLockCOmegaTwoSurvivorS1S2 P → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧
        ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          1 < eulerGeneratorCofactor P q₀}.Finite) ∧
    (ABCConjectureStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧
        ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          1 < eulerGeneratorCofactor P q₀}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → ¬ IsLockCOmegaTwoSurvivorS1S2 P → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite) ∧
    (BakerExplicitABCStmt →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → ¬ IsLockCOmegaTwoSurvivorS1S2 P → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2 ∧ ¬ IsLockCOmegaTwoSurvivorS1S2 P}.Finite)
```
*Esquisse validée* : cœur `EffectiveABC` via `exists_nat_gt (K (1 / 24))` + `Thm 8` + `SmallEulerPowerBounds.bounded_radical_index_odd_perfect_effective_bound K hABC (M₀ ^ 9)` + `Set.finite_lt_nat B` ; noter que `1 < eulerGeneratorCofactor P q₀` implique `¬ IsLockCOmegaTwoSurvivorS1S2 P` par unicité de `q₀` (`alpha_one_unique_euler_generator`) ; puis transfert immédiat à `ABC` (`exists_effective_abc_of_abc_lc2`), `NTermABC` (`effective_abc_of_nterm_abc K hNT`) et `BakerExplicitABCStmt` (`baker_explicit_abc_imp_effective_abc.2 hBaker`).

**Thm 10 — Réduction globale anti-`IMP-12` réduisant tout `ω(d) = 2` aux 2 seuls survivants hyper-rigides S1 & S2** (~115 l.) :
```lean
theorem no_odd_perfect_of_effective_abc_and_lock_c_omega2_deep (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hR_M₀ : M₀ ^ 9 ≤ R)
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResC_omega2_s1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      ∀ q₁ q₀ : ℕ, P.index.primeFactors = {q₁, q₀} → q₁ < q₀ →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ →
        eulerGeneratorCofactor P q₀ = 1 → P.s = 1 → P.m.factorization q₀ = 1 →
        ¬ (3 ∣ n) → ¬ (5 ∣ n) → ¬ (7 ∣ n) → 27 ≤ omega n → 24 ≤ omega P.v →
        47 ≤ 2 * P.m.factorization q₁ + 1 → 13 ^ 46 < q₀ → 13 ^ 92 < P.p → False)
    (hResC_omega2_s2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      ∀ q₁ q₀ : ℕ, P.index.primeFactors = {q₁, q₀} → q₁ < q₀ →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ →
        eulerGeneratorCofactor P q₀ = 1 → P.s = 1 → P.m.factorization q₀ = 2 →
        q₀ % 8 = 7 → q₁ % 4 = 1 → 13 ≤ q₁ → Odd (P.m.factorization q₁) →
        ¬ (5 ∣ n) → ¬ (7 ∣ n) → ¬ (11 ∣ n) → ¬ (13 ∣ P.v) →
        6 ≤ omega n → 3 ≤ omega P.v → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget
```
*Esquisse validée* : délégation en ~20 lignes à `LockCAlphaOneStrata.no_odd_perfect_of_effective_abc_and_alpha_one_strata` ! Sur la branche `omega P.index = 2 ∧ R < radical P.index`, `Thm 8` donne `radical P.index < M₀^9` (impossible car `M₀^9 ≤ R < radical P.index`) ou `IsLockCOmegaTwoSurvivorS1S2 P`, qui disjoncte en `e₀ = 1` (`Thm 4` → `hResC_omega2_s1`) et `e₀ = 2` (`Thm 5` → `hResC_omega2_s2`). **Gain de propreté majeur** : élimine les 4 paramètres `B₀, hB₀_pos, hB₀, hB_omega2` et `hM₀_ge2` de T3 tout en fermant `1 < g` et `P.s ≠ 1` !

**Thm 11 — Filtre anti-*spoof* (`100 %` symbolique `IMP-04`, validé Sonde D en `3.82 s`)** (~70 l.) :
```lean
theorem descartesSpoof_lock_c_omega_two_deep_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    (omega 819 = 3 ∧ omega 819 ≠ 2) ∧
    ¬ Nat.Prime 22021 ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    σ 1 (3 ^ 2) = 13 ∧
    σ 1 (13 ^ 2) = 3 * 61 ∧
    (σ 1 (13 ^ 2)).factorization 3 = 1 ∧
    (2 * 1 + 1).factorization 3 = 1 ∧
    (13 ^ 2 + 13 + 4) % 9 = 6 ∧
    σ 1 (5 ^ 2) = 31 ∧
    σ 1 (31 ^ 4) = 5 * 190861 ∧
    (31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 6) % 25 = 10 ∧
    13 ^ 4 + 13 ^ 3 + 13 ^ 2 + 13 + 2 = 6 * 5157 ∧
    71 ^ 2 < 5157 ∧ 5157 < 72 ^ 2
```

---

## 4. Batterie de vérifications exactes & Benchmarks Lean `v4.37.0`

### 4.1 Vérifications exactes Python/SymPy (`[VÉRIFIÉ NUMÉRIQUEMENT]`, zéro `float`)

| Script | Périmètre vérifié | Résultat |
| :--- | :--- | :---: |
| [`sprint_10_trackB_t8_verify.py`](../scripts/sprint_10_trackB_t8_verify.py) | Nagell–Ljunggren `q ≤ 500, e ≤ 20`, LTE `q₁ ≤ 50, e₀ ≤ 100`, `¬ (q₀ ∣ q₁^b + 1)`, S1–S4 `P.s = 1`, *abc* `ε = 1/24` | **`exit 0`** (`0` échec) |
| [`sprint_11_trackB_t8_probes.py`](../scripts/sprint_11_trackB_t8_probes.py) | `a₂ = 2e₀` (`380` configs + 2 contre-exemples), kills S3 (`e₁ ≤ 100`) & S4 (`e₁ ≤ 60`), S1 `7 ∤ v`, S2 points entiers `q₀ ≤ 10000`, `3 + 125 = 128`, piège `M₀ = 2`, `descartesSpoof` | **`exit 0`** (`0` échec) |
| [`sprint_12_trackB_t8_verify.py`](../scripts/sprint_12_trackB_t8_verify.py) | Cas limite `c₁ = 2` (`167` premiers `≤ 1000` + `q₁ = 3, e₁ ≤ 200`, unique solution `(3,2,11,2)`), audit frontières Branche 2b Modèle 1 vs Modèle 1b (`665` coprimalités, `382` bornes `v`), S1 filtre `(-7/r)` (`r < 2000`) & injectivité `c_r = 1` (`89` = 23e premier impair), S2 piège 2-adique `f(8t-1)/2 ≡ 1 [MOD 8]` & période mod 9 (`9` vs `6`) + scan `σ(3^(2e₃))` (`e₃ ≤ 35`), couplage anti-`IMP-12` avec `SmallEulerPowerBounds` (`R = M₀^9`) | **`exit 0`** (`0` échec) |

### 4.2 Sondes Lean `v4.37.0` lecture seule (`-DwarningAsError=true`, zéro `lake build`) (`[BENCHMARK LEAN OK]`)

| Sonde | Contenu compilé sans `sorry` | Temps (`real`) | Axiomes | Statut |
| :--- | :--- | :---: | :---: | :---: |
| **Sonde A** | Header `module` + `valuation_sigma_prime_pow_even_eq_lc2` (LTE) + `not_dvd_pow_add_one_of_eq_sigma_even_lc2` | **`3.95 s`** | `[propext, Classical.choice, Quot.sound]` | **PASS** |
| **Sonde B** | `a2_eq_two_mul_e0_lc2` + `kill_s3_lc2` + `kill_s4_lc2` | **`5.13 s`** | `[propext, Classical.choice, Quot.sound]` | **PASS** |
| **Sonde C** | `three_lt_K_one_twentyfourth_lc2` + `nagell_ljunggren_abc_core_lc2` + `branch2b_model1_abc_core_lc2` (`rad < M₀^9`) | **`5.77 s`** | `[propext, Classical.choice, Quot.sound]` | **PASS** |
| **Sonde D** | `descartesSpoof_lc2_anti_spoof` (`198585576189`, `omega 819 = 3`, `¬ Prime 22021`, `v₃(σ(13²)) = 1`) | **`3.82 s`** | `[propext, Classical.choice, Quot.sound]` | **PASS** |
| **Sonde E** | Visibilité des `20` théorèmes amont + `@[expose] def IsLockCOmegaTwoSurvivorS1S2_probe` + `11` certificats `by decide` (dont `odd_primes_le_88 = 22`, `mod 81`, `mod 49`, `mod 9/72`, `IMP-04` `7^5 < 3^9`) | **`4.44 s`** | Standard | **PASS** |

---

## 5. Plan de déploiement recommandé pour Track A (`lean-prover` + `proof-auditor`)

1. **Ordonnancement** : formaliser **`T8` (`strategy/Strategy/Proofs/LockCOmegaTwoDeep.lean`)** sur Track A dès clôture de **T2** (`OmegaSixLowerBoundTight.lean`) et **T7** (`AssemblyStatusV3.lean`) — ou avant T7 si l'on souhaite déjà intégrer `IsLockCOmegaTwoSurvivorS1S2` dans `AssemblyStatusV3`.
2. **Découpage anti-rollback (`IMP-11`)** :
   - **Passe 1 (~770 l.)** : Blocs 1 + 2 (`Thm 1` à `Thm 5`), compilation `lake env lean -DwarningAsError=true strategy/Strategy/Proofs/LockCOmegaTwoDeep.lean` puis `lake build Strategy.Proofs.LockCOmegaTwoDeep`.
   - **Passe 2 (~630 l.)** : Blocs 3 + 4 (`IsLockCOmegaTwoSurvivorS1S2`, `Thm 6` à `Thm 11`), ajout de `public import Strategy.Proofs.LockCOmegaTwoDeep` dans `strategy/Strategy/Proofs.lean`, puis audit complet `proof-auditor` (`lake build`, `grep` primitives interdites, `#print axioms` sur les `11` théorèmes publics, `rfl`-dépliage aval de `IsLockCOmegaTwoSurvivorS1S2`, vérification `0 instance` [`IMP-06`] et fidélité anti-`IMP-12`).
3. **Statut des pistes après T8** :
   - Toute la strate `α = 1 ∧ ω(d) = 2` est réduite aux **2 seuls survivants hyper-rigides S1 & S2** (`P.s = 1 ∧ g = 1 ∧ e₀ ∈ {1, 2}`).
   - Prochain front de recherche Track B après ce DAG : **Verrou C strate `3 ≤ ω(d)`** (`g = 1` vs `1 < g` avec `kuhnel_omega_ge_six`), ou **Verrou B `α = 5`** / **réouverture ciblée T5** (`Kanold e_q = 5 / 6`, `≤ 2` théorèmes) après clôture de T2 et T7.
