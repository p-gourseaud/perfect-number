# Track B — Sprint 15 (Cycle 41) : DAG complet prêt-à-formaliser pour **T9** (`LockCOmegaGeThreeDeep.lean`)

- **Piste sélectionnée (`state/backlog.md`)** : **T9** (`Track B (Math+SymPy) → Track A`, priorité `P2`, statut `in-progress`, `sprints_bloques = 1` — dernière chance avant rotation) — *Verrou C résiduel (`3 ≤ ω(d)` & `5 ≤ α ∧ p^α < m`, `strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean`)* :
  1. **Pont de Nielsen** universel (`P.s * P.v^2 < P.p^P.α`, `9 ^ ω(P.v) < P.p^P.α`, `ω(n) ≤ 1 + ω(P.index) + ω(P.v)`) et fermeture *abc* + Nielsen de **`hResC_alpha_ge5`** (`5 ≤ P.α ∧ P.p^P.α < P.m`) dès `ω(P.index) ≤ K_d` sans jamais borner `rad(P.index)`, plus relèvement inconditionnel **`1575289 ≤ P.index`** (×51 sur `30889`) et bonus `α = 1, 3 ≤ e₀, g * P.s ≤ M` ;
  2. **Relèvements inconditionnels universels sur `α = 1` pour TOUT `g ≥ 1`** (100 % `ℕ`, zéro `ℝ`, strict anti-*spoof*) : **`3315 ≤ m₀`**, **`10989227 ≤ P.index`**, **`e₀ = 1 → 49725 ≤ m₀ ∧ 2472575627 ≤ P.index`** (corrigeant le piège `45045` réfuté), **`e₀ = 2 → 9945 ≤ m₀ ∧ 98903027 ≤ P.index`**, et **`3 ≤ ω(P.index) → 345 ≤ radical P.index`** (élimination cyclotomique élémentaire des 6 triples `< 345`, dont `{3, 7, 13} = 273` de `descartesSpoof`) ;
  3. **Décomposition LTE exacte `g = g_ram * g_unram`** (coupe sur `q₀ % r = 1`, réutilisant `LockCOmegaTwoDeep.factorization_sigma_prime_pow_eq_of_mod_one`, évitant les 2 contre-exemples LTE `(11, 10, 7)` et `(37, 10, 7)`), obstruction universelle `e₀ = 1 → ¬(q₀ ∣ g + 1) ∧ ¬(q₀ ∣ P.s) ∧ ¬(q₀ ∣ P.v)`, et rigidité complète `g = 3` (`e₀ = 1, q₀ % 12 = 1, P.p % 12 = 1, 7417726881 ≤ P.index`) et `g = 5` (`e₀ = 2, q₀ % 5 = 1, P.p % 20 = 1, 494515135 ≤ P.index`) ;
  4. **Moteurs *abc* affinés** (`R₀'` absorbant `s₂ ∣ q₀ * g * (q₀ - 1) * P.v`, borne maître paramétrique `(c, j, e₀ ≥ (3c + j + 6) / 2)`, Nagell–Ljunggren *abc* à `ε = 1 / 24` sans constante parasite), **enveloppe explicite `rad(d) < 9^21 * M₀^17` sur `IsLockCOmegaThreeCaptured`** (fermant `4 ≤ e₀`, `e₀ = 3 ∧ 1 < g ∣ 7`, `e₀ = 3 ∧ g = 1 ∧ (P.s ≤ q₀ ∨ qᵢ ∣ (q₀-1)v ∨ ¬(q₀ ∣ σ(q₂^(2e₂))))`), **fermeture paramétrique pour tout `ω(d) = k ≥ 2` dès `k + 4 ≤ 2 * e₀`**, **finitude 4-variantes**, **réduction effective anti-`IMP-12`** resserrant les 3 verrous résiduels du Verrou C (`hResC_alpha_ge5`, `hResC_omega_ge3_g1`, `hResC_omega_ge3_g_gt1`), et **filtre anti-*spoof***.
- **Scripts de vérification exacts (`int` / `Fraction` / `sympy`, zéro `float`)** :
  - Campagne de falsification & vérification exacte Sprint 15 : [`proofs_or_notes/scripts/sprint_15_trackB_t9_falsify.py`](../scripts/sprint_15_trackB_t9_falsify.py) (`PYTHONDONTWRITEBYTECODE=1 python3 -B` → **`exit 0` en `0.72 s`**) ;
  - Sonde Lean `v4.37.0` & vérification croisée finale : [`proofs_or_notes/scripts/sprint_15_trackB_t9_lean_probes.py`](../scripts/sprint_15_trackB_t9_lean_probes.py) *(en cours de validation à l'étape suivante)* ;
  - Scripts historiques Sprint 13 ré-exécutés (`exit 0` en `3.95 s`) : [`sprint_13_trackB_t9_verify.py`](../scripts/sprint_13_trackB_t9_verify.py) et [`sprint_13_trackB_t9_probe.py`](../scripts/sprint_13_trackB_t9_probe.py).
- **Statut global de livraison** : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** — DAG atomique serré en **`4` blocs (`~1 400–1 580` lignes Lean, `1` `@[expose] def` + `8` théorèmes publics `T1–T8`, `0 instance` [`IMP-06`], `0 sorry`, strict anti-`IMP-12`, anti-`IMP-04`, anti-`IMP-02`, zéro modification des modules gelés)**.

---

## 0. Arbitrage du backlog (`state/backlog.md`) & Isolation absolue

Lecture complète de [`state/backlog.md`](../../state/backlog.md), [`PROGRESS.md`](../../PROGRESS.md) (`IMP-01` à `IMP-14`), [`PROOF_PLAN.md`](../../PROOF_PLAN.md) et [`reports/sprint_14_{progress,blockers}.md`](../../reports/sprint_14_progress.md) :
- **T1a, T1b, T2, T3, T4, T6, T7** : `proved` `[PROUVÉ LEAN]` et exportés dans `Strategy.Proofs`.
- **T8 (`LockCOmegaTwoDeep.lean`)** : `in-progress`, **priorité `P1` de Track A au Sprint 15 (Passe 2 : Blocs 3 + 4)** après livraison `[PROUVÉ LEAN]` de Passe 1 (`1 512` l., `5` théorèmes publics dont `factorization_sigma_prime_pow_eq_of_mod_one`) au Sprint 14.
- **T5 (`EvenExponentsTight.lean`)** : `blocked` (`sprints_bloques = 2`, maintenu `blocked`).
- **T9 (`LockCOmegaGeThreeDeep.lean`)** : **seule piste Track B active (`in-progress`, `sprints_bloques = 1`)** ; le présent DAG livré sur disque en périmètre serré (`≤ 8` théorèmes publics) lève le risque de rotation et rend T9 directement formalisable par Track A dès la clôture de T8 Passe 2.

**Isolation absolue Track B respectée à 100 %** : zéro modification sur `strategy/`, `assumptions/`, `PerfectNumber/`, `PROGRESS.md`, `state/backlog.md`, `reports/` et `.lake/` ; zéro `lake build` ; écritures exclusives dans `proofs_or_notes/track_b/sprint_15_trackB_dag.md` et `proofs_or_notes/scripts/sprint_15_trackB_*.py`.

---

## 1. Avancées mathématiques de T9 & Pièges réfutés avant formalisation

### 1.1 Saut qualitatif par rapport à `AssemblyStatusV3.lean` (T7)

Dans `AssemblyStatusV3.lean` (`[PROUVÉ LEAN]`), les trois derniers verrous du Verrou C présentaient quatre lacunes majeures que **T9 (`LockCOmegaGeThreeDeep.lean`)** referme :
1. **`hResC_alpha_ge5` (`5 ≤ P.α ∧ P.p ^ P.α < P.m`)** ne disposait d'aucun pont vers `n` à `ω(d)` borné (car `P.m < P.p ^ P.α` fait défaut) et n'avait que `30889 ≤ P.index`. **T9** établit le **pont de Nielsen** (`9 ^ ω(P.v) < P.p ^ P.α`, `ω(n) ≤ 1 + ω(d) + ω(v)` ⇒ toute borne `P.p ^ P.α < X` + `ω(d) ≤ K_d` donne `n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X))`), relève `P.index` à **`1575289`** (×51), et propage les 6 bornes Lock B (`P.s^b ≤ (P.p^P.α)^a`, `sB/sA/s₀/s₁/s₂ ≤ S`) vers `hResC_alpha_ge5` sans jamais borner `rad(d)` ni supposer `1 ≤ K` **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`**.
2. **`hResC_omega_ge3_g1` & `hResC_omega_ge3_g_gt1`** ne connaissaient `993 ≤ m₀` que pour `g = 1` et `1969111 ≤ P.index`. **T9** prouve pour **TOUT `g ≥ 1`** : **`3315 ≤ m₀`** (éliminant les 4 entiers `{2145, 2805, 3003, 3135}`, y compris `3003` de `descartesSpoof`), **`10989227 ≤ P.index`** (×5.58), **`e₀ = 1 → 49725 ≤ m₀ ∧ 2472575627 ≤ P.index`**, **`e₀ = 2 → 9945 ≤ m₀ ∧ 98903027 ≤ P.index`**, et **`3 ≤ ω(d) → 345 ≤ rad(d)`** (éliminant les 6 triples `< 345` dont `{3, 7, 13} = 273` de `descartesSpoof`) **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`**.
3. **Structure du cofacteur `g` dans `3 ≤ ω(d)`** : décomposition LTE exacte `g = g_ram * g_unram` par la coupe **`q₀ % r = 1`** (`g_ram ∣ 2e₀ + 1`, `r ∣ g_unram → 7 ≤ r ∧ ∃ ℓ ∣ 2e₀ + 1, 2ℓ ∣ r - 1`), obstruction universelle `e₀ = 1 → ¬(q₀ ∣ g + 1) ∧ ¬(q₀ ∣ P.s) ∧ ¬(q₀ ∣ P.v)`, et rigidité complète des premiers de Fermat `g = 3` (`e₀ = 1, q₀ % 12 = 1, P.p % 12 = 1, 7417726881 ≤ P.index`) et `g = 5` (`e₀ = 2, q₀ % 5 = 1, P.p % 20 = 1, 494515135 ≤ P.index`) **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`**.
4. **Fermetures *abc* fines sur `ω(d) = 3` (`ε = 1 / 24`) & `ω(d) = k` arbitraire (`ε = 1 / (2k + 10)`)** : grâce au raffinement `R₀'` absorbant `s₂ ∣ q₀ * g * (q₀ - 1) * P.v` (`q₀` toujours absorbable, et `g = 7` absorbé dans `e₀ = 3 ∧ 1 < g ∣ 7`) et au lemme Nagell–Ljunggren *abc* à `ε = 1 / 24` (`q * q₁ < K(1/24)^9`, zéro constante parasite), T9 ferme uniformément `IsLockCOmegaThreeCaptured` (`rad(d) < 9^21 * M₀^17`, et `< M₀^17` / `< M₀^5` si `g = 1`) ainsi que tout `ω(d) = k ≥ 2` avec `q₀ = max(d.pf)`, `g ∣ 2e₀ + 1` et `k + 4 ≤ 2 * e₀` **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`**.

### 1.2 Pièges et fausses intuitions réfutés avant formalisation (`[RÉFUTÉ + CONTRE-EXEMPLE]`)

| # | Affirmation candidate testée | Verdict | Contre-exemple exact & Correctif retenu |
| :---: | :--- | :--- | :--- |
| **1** | Borne `45045 ≤ m₀` pour `e₀ = 1` via `15 * 3003` (`sprint_13_trackB_t9_verify.py`) | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | `45045 = 15 · 3003 = 3²·5·7·11·13` viole **deux** conditions (`105 ∣ 45045` et `45045 / rad(45045) = 3 ≠ 15`). **Correctif vérifié exhaustivement (`m₀ < 150000`)** : la vraie borne sharp accessible en 4 branches est **`49725 = 15 · 3315 ≤ m₀`** (et `2472575627 ≤ P.index`, `7417726881 ≤ P.index` si `1 < g`). |
| **2** | Partition LTE naïve de `g` sur le prédicat `r ∣ 2e₀ + 1` | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | Deux contre-exemples exacts : **`q₀ = 11, e₀ = 10, r = 7`** (`7 ∣ 21`, `11 % 7 = 4 ≠ 1`, `v₇(σ(11²⁰)) = 2 > 1 = v₇(21)`) et **`q₀ = 37, e₀ = 10, r = 7`** (`37 % 7 = 2 ≠ 1`, `v₇(σ(37²⁰)) = 2`). **Correctif** : couper sur **`q₀ % r = 1`** (prouvé exact sans exception sur 3 000 paires + LTE `LockCOmegaTwoDeep.factorization_sigma_prime_pow_eq_of_mod_one`). |
| **3** | Rigidité de `g` premier au-delà des premiers de Fermat (ex. `g = 7 → e₀ = 3 ∧ q₀ % 7 = 1`) | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | **`q₀ = 53, e₀ = 1`** donne `σ(53²) = 2863 = 7 · 409` avec `409` premier `≡ 1 [MOD 4]`, `e₀ = 1 ≠ 3`, `53 % 7 = 4 ≠ 1` (et pour `p % 4 = 3`, `q₀ = 11, σ(11²) = 7 · 19`). **Correctif** : énoncer la rigidité générale sous `g.Prime ∧ q₀ % g = 1 → 2e₀ + 1 = g` et spécialiser uniquement aux premiers de Fermat `g ∈ {3, 5}` (où `g < 7` force automatiquement `q₀ % g = 1`). |
| **4** | Absorption `(x₀ + 2d)³ ≤ x₀³ · 3^d` pour `x₀ = 3` | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | Échoue à `x₀ = 3, d = 1` : `(3 + 2)³ = 125 > 81 = 3³ · 3¹`. **Correctif** : imposer `5 ≤ x₀` (toujours vérifié dans `T4.2` où `x₀ = 2E₀ + 1 ≥ 7`, et dans `T5.1` où `x₀ = 9`). |
| **5** | Extension de `e₀ = 1 → ¬(q₀ ∣ g + 1)` au cas `e₀ = 2` par taille/congruences seules | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | Famille infinie par Vieta jumping (`x_{n+1} = 9 x_n - 1 - x_{n-1}`) produisant des `q₀` premiers arbitrairement grands avec `2q₀ ∣ g + 1`, `2q₀ ∣ p + 1`, `g ≡ p ≡ 1 [MOD 4]` (composés ; aucune obstruction élémentaire sans primalité de `p`). **Correctif** : limiter `¬(q₀ ∣ g + 1)` à `e₀ = 1` et aux cas explicites (`g = 3, 5, 7` avec `q₀ ≥ 11`). |
| **6** | Hypothèse `1 ≤ K(ε)` implicite dans les bornes *abc* (`P.s ≤ S` ou `M₀^C`) | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | `K⁹⁶ ≤ (K⁴)²⁵` échoue si `K < 1`, et `9²²⁵ ≤ 4³⁵⁷` échoue pour `M₀ ∈ {1, 2, 3}`. **Correctif** : dans `T1.3` utiliser la borne unifiée `(3:ℝ)^25 * K(1/24)^48 * (max S 1)^25 ≤ X_S` (valable même si `K < 1` et `S = 0`) et garder `9 ≤ P.α` sur `sA ≤ S` (`α = 5` donne `23k - 75 = -6 < 0`) ; dans `T5.1` garder la constante explicite `9^21 * M₀^17` (valable dès `1 ≤ M₀`, automatique depuis `0 < K(1/24) < M₀`). |
| **7** | Supposer `(3, 5, 23) = 345` premier triple survivant en `ω(d) = 3` | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | `(3, 5, 23)` est lui aussi tué (`L = {11}`, `forbidden = [3, 5, 23]`), et même les **140 triples `< 2379`** le sont jusqu'au vrai premier survivant `(3, 13, 61) = 2379` (`σ(3²)=13, σ(13²)=3·61`). **Choix d'ingénierie Lean** : retenir `345 ≤ rad(d)` dans `T2` (6 cas directs ultra-courts, tue déjà `{3, 7, 13} = 273` de `descartesSpoof`) pour garder un budget Lean minimal (`~60` l.), avec possibilité d'extension ultérieure vers `2379` via `decide`. |

---

## 2. Imports exacts, conventions Lean `v4.37.0` & pièges tactiques

- **Fichier cible** : `strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean` (puis ajouter `public import Strategy.Proofs.LockCOmegaGeThreeDeep` dans `strategy/Strategy/Proofs.lean`).
- **Invariants (`IMP-01` à `IMP-14`)** : `module`, `public section`, `namespace Strategy.Proofs`, suffixe privé **`_lc3`**, **zéro `instance`** (`IMP-06`), **zéro `sorry`**, **zéro `axiom`/`admit`/`unsafe`/`native_decide`**, `@[expose]` sur `IsLockCOmegaThreeCaptured`, strict anti-`IMP-12`.
- **Header d'imports exact** :
```lean
module

public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.Proofs.Nielsen
public import Strategy.Proofs.AssemblyStatusV3
public import Strategy.Proofs.LockCOmegaTwoDeep
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma
```
*(Zéro cycle d'import : `Assumptions` n'importe jamais `Strategy` ; `AssemblyStatusV3` et `LockCOmegaTwoDeep` sont indépendants et ré-exportent transitivement toute la pile amont : `SmallEulerPowerBounds`, `ResidualLocksTight`, `LockBTightBounds`, `LockCStrataTight`, `EvenExponentsObstructions`, `OmegaSixComplete`, `OmegaSixLowerBoundTight`, `CyclotomicAndGraph`, `NagellLjunggren`, `Sylvester`, `bounded_radical_index_pointwise_explicit_abc_bound`.)*

### Pièges Lean `v4.37.0` (`-DwarningAsError=true`) à respecter
1. **Dépréciations interdites** : `add_apply` (jamais `Finsupp.add_apply`/`Finsupp.coe_add`), `Finset.prod_le_prod_of_subset_of_one_le` (sans `'`), `push Not` (jamais `push_neg`), `have : Fact r.Prime := ⟨hr⟩` (jamais `haveI`).
2. **Anti-`IMP-04` (pas de gros entiers dans `decide`)** : utiliser `norm_num` pour `3315 ^ 2`, `3317 ^ 2`, `9945 ^ 2`, `49725 ^ 2`, `16105`, `198585576189` ; prouver `(7 ^ 2 : ℕ) ∣ σ 1 (q ^ 20)` (`q ∈ {11, 37}`) par `pow_mul` + `Nat.pow_mod` (`((q ^ 3) % 49) ^ 7 % 49 = 1`) ; utiliser `Nat.pow_le_pow_left`/`right` pour `7 ^ 21 ≤ 9 ^ 21` et `9 ^ 8 ≤ 9 ^ 21`.
3. **Soustraction tronquée `ℕ`** : dans `T4.2` paramétrer additivement `e₀ = E₀ + d` et `2 * E₀ = m + 5 + r` ; dans `T4.3` écrire multiplicativement `(q : ℝ) ^ (94 * e - 78) * (q : ℝ) ^ (50 * e + 150) = (q : ℝ) ^ (144 * e + 72)` avec `have : 78 ≤ 94 * e := by omega`.
4. **Signature `EffectiveABCConjectureStmt K`** : `(hABC ε hε).1 : 0 < K ε` et `(hABC ε hε).2 a b c ha hb heq hcop` (4 arguments, pas de `0 < c`).

---

## 3. DAG atomique complet en `4` blocs (`~1 400–1 580` lignes Lean, `1` `@[expose] def` + `8` théorèmes publics)

### Bloc 0 (`~190` lignes) — Auxiliaires privés (`_lc3`, `0` déclaration publique) `[ESQUISSE COMPLÈTE]`
- Positivité & parité : `m_pos_lc3`, `index_pos_lc3`, `odd_of_dvd_odd_lc3`, `m_odd_lc3`, `index_odd_lc3`, `u_odd_lc3`, `v_odd_lc3`, `s_odd_lc3`, `sigma_prime_pow_pos_lc3`, `prime_pow_lt_sigma_lc3` (`m₀^2 + 2 ≤ σ 1 (m₀^2)` dès `3 ≤ m₀`).
- Arithmétique `ℕ` :
  * `three_pow_omega_le_of_odd_lc3` (`Odd v → 0 < v → 3 ^ omega v ≤ radical v ∧ radical v ≤ v`) ;
  * `radical_prod_ge_of_subset_avoiding_lc3` (exactement comme `LockCStrataTight.lean`, pour `4 ≤ omega m₀` et `4 ≤ omega P.index`) ;
  * `cube_linear_le_lc3` (`5 ≤ x₀ → (x₀ + 2 * d) ^ 3 ≤ x₀ ^ 3 * 3 ^ d`, déjà vérifié en sonde Lean en `3.95 s`) ;
  * `sigma_prime_pow_mul_split_lc3` (`σ 1 (q ^ (a * b - 1)) = σ 1 (q ^ (a - 1)) * ...` pour `g.Prime ∧ q₀ % g = 1 → 2e₀ + 1 = g`) ;
  * `prime_pow_dvd_of_primeFactors_dvd_lc3`.
- Utilitaires *abc* / `ℝ` :
  * `exists_effective_abc_of_abc_lc3`, `le_pow_self_of_prime_pow_lt_lc3`, `rpow_div_nat_pow_lc3` (`0 ≤ x → 0 < N → (x ^ ((a : ℝ) / (N : ℝ))) ^ N = x ^ a`), `n_lt_of_alpha_one_radical_bound_lc3` (`radical P.index ≤ R → K (1 / 6) ^ 6 * (R : ℝ) ^ 7 < B₀ → P.p < P.m → n < (B₀ ^ B₀) ^ 12`).

---

### Bloc 1 (`~360` lignes) — Pont de Nielsen (`hResC_alpha_ge5`) & Minorations inconditionnelles `m₀` / `ω(d) ≥ 3` (`T1–T2`) `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`

#### **Thm 1 (`~160` l.) — `nielsen_bridge_and_alpha_ge_five_small_euler_bounds`**
```lean
theorem nielsen_bridge_and_alpha_ge_five_small_euler_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    -- (1) Pont de Nielsen universel (100 % ℕ, tous α)
    (P.s * P.v ^ 2 < P.p ^ P.α ∧ P.v ^ 2 < P.p ^ P.α ∧
      3 ^ omega P.v ≤ P.v ∧ 9 ^ omega P.v < P.p ^ P.α ∧
      omega n ≤ 1 + omega P.index + omega P.v ∧
      (∀ K_d V : ℕ, omega P.index ≤ K_d → P.v < V →
        omega P.v ≤ Nat.log 3 V ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ∧
      (∀ K_d X : ℕ, omega P.index ≤ K_d → P.p ^ P.α < X →
        omega P.v ≤ Nat.log 9 X ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X)))) ∧
    -- (2) Relèvement inconditionnel sur hResC_alpha_ge5 (×51 sur 30889)
    (5 ≤ P.α → P.p ^ P.α < P.m → 8 * P.m < 5 * P.index ∧ 1575289 ≤ P.index) ∧
    -- (3) Couplages abc + Nielsen sans P.m < P.p ^ P.α ni 1 ≤ K
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∀ (a b K_d X_s : ℕ), 5 ≤ P.α → 0 < b → 5 * a < 3 * b →
        omega P.index ≤ K_d →
        K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ) →
        P.s ^ b ≤ (P.p ^ P.α) ^ a →
        P.p ^ P.α < X_s ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s))) ∧
      (∀ (K_d S X_S : ℕ), 5 ≤ P.α → omega P.index ≤ K_d →
        (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ) →
        ((∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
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
               s₂ ≤ S)))) →
        P.p ^ P.α < X_S ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S))) ∧
      (∀ (K_d M V : ℕ), P.α = 1 → omega P.index ≤ K_d →
        K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ) →
        ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        3 ≤ P.m.factorization q₀ → eulerGeneratorCofactor P q₀ * P.s ≤ M →
        P.v < V ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 3 V))))
```
- **Preuve** :
  1. `P.s * P.v ^ 2 < P.p ^ P.α` par `P.p ≤ 2 * (P.p - 1)` + `one_add_pred_mul_sigma_one_prime_pow` ; `9 ^ omega P.v = (3 ^ omega P.v) ^ 2 ≤ P.v ^ 2 < P.p ^ P.α` ; `P.m.primeFactors ⊆ P.index.primeFactors ∪ P.v.primeFactors` (`P.m = P.s * P.u * P.v`, `P.index = P.s * P.u ^ 2`) + `omega_and_radical_eq_of_params` ⇒ `omega n ≤ 1 + omega P.index + omega P.v` ; conclure par `Nat.le_log_of_pow_le` + `nielsen_upper_bound`.
  2. `small_euler_power_unconditional_structure` (`8 * P.m < 5 * P.index`) + `m_ge_984555` + `index_odd_lc3` ⇒ `8 * 984555 = 7876440 < 5 * P.index` ⇒ `1575289 ≤ P.index`.
  3. Directement depuis `alpha_ge_five_euler_abc_continuous_s_family` (exposant `15 * b`, `1 ≤ 3 * b - 5 * a`), `alpha_ge_five_half_equations_abc_one_twentyfourth_bounds`, `alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds` (tous majorés par `3^25 * K(1/24)^48 * (max S 1)^25 ≤ X_S` via `((P.p^P.α : ℕ) : ℝ) ≤ ((P.p^P.α : ℕ) : ℝ)^j` sans `1 ≤ K`), et `alpha_one_generator_cofactor_abc_bounds` (`(P.v : ℝ) ≤ (P.v : ℝ)^4 < K(1/12)^24 * (g^3 * P.s)^13 ≤ K(1/12)^24 * (max M 1)^39 ≤ V`), puis (1).

#### **Thm 2 (`~200` l., `100 % ℕ`) — `alpha_one_universal_m0_and_omega_ge_three_radical_bounds`**
```lean
theorem alpha_one_universal_m0_and_omega_ge_three_radical_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let m₀ := nonGeneratorPart P q₀
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    (4 ≤ omega m₀ ∧ 2145 ≤ radical m₀ ∧ 3315 ≤ m₀ ∧
      10989227 ≤ σ 1 (m₀ ^ 2) ∧ 10989227 ≤ P.index ∧ 10989227 * P.p < 2 * P.m ^ 2) ∧
    (P.s = 1 → 3317 ≤ P.u ∧ 11002489 ≤ P.index ∧ 11002489 * P.p < 2 * P.m ^ 2) ∧
    (1 < g → 32967681 ≤ P.index ∧ 32967681 * P.p < 2 * P.m ^ 2) ∧
    (e₀ = 1 → 49725 ≤ m₀ ∧ 2472575627 ≤ σ 1 (m₀ ^ 2) ∧ 2472575627 ≤ P.index ∧
      (1 < g → 7417726881 ≤ P.index)) ∧
    (e₀ = 2 → 9945 ≤ m₀ ∧ 98903027 ≤ σ 1 (m₀ ^ 2) ∧ 98903027 ≤ P.index ∧
      (1 < g → 296709081 ≤ P.index)) ∧
    (3 ≤ omega P.index → 345 ≤ radical P.index ∧ ∃ q ∈ P.index.primeFactors, 11 ≤ q) ∧
    (omega P.index = 3 →
      ∃ q₁ q₂ q₃ : ℕ,
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ Odd q₃ ∧
        q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} ∧
        radical P.index = q₁ * q₂ * q₃ ∧ 345 ≤ q₁ * q₂ * q₃ ∧ 11 ≤ q₃ ∧
        (q₀ = q₁ ∨ q₀ = q₂ ∨ q₀ = q₃))
```
- **Preuve** :
  - `4 ≤ omega m₀` par `kuhnel_omega_ge_six` + `omega_and_radical_eq_of_params` + `alpha_one_non_generator_part_spec` ; `¬(105 ∣ m₀)` par `sylvester_not_dvd_105` ⇒ `2145 ≤ radical m₀`.
  - **`3315 ≤ m₀`** : si `m₀ < 3315`, `k₀ = m₀ / rad(m₀) = 1` (sinon `3 * 2145 = 6435`), donc `∀ r ∈ m₀.pf, P.m.factorization r = 1` :
    * `3 ∉ m₀.pf` ⇒ `5005 ≤ rad(m₀)` ;
    * `3, 5 ∈ m₀.pf` ⇒ si `11 ∉ m₀.pf`, `3315 ≤ rad(m₀)` ; si `11 ∈ m₀.pf`, `v₁₁(m) = 1 ⇒ 7 ∣ σ(11²) = 133 ∣ σ(m₀²) ∣ n ⇒ 105 ∣ n`, contradiction ;
    * `3 ∈ m₀.pf, 5 ∉ m₀.pf` ⇒ si `{7, 11, 13} ⊄ m₀.pf` ou `∃ w ∉ {3,7,11,13}`, `3927 ≤ rad(m₀)` ; sinon `m₀.pf = {3, 7, 11, 13}`, `19 ∣ σ(7²) = 57` et `61 ∣ σ(13²) = 183` donnent `19, 61 ∈ P.m.pf \ m₀.pf = {q₀} ⇒ 19 = 61`, contradiction !
  - **`e₀ = 1 → 49725 ≤ m₀`** : `k = P.m / rad(P.m) = m₀ / rad(m₀)` vérifie `15 ≤ k` (`fifteen_mul_radical_m_le`), `Odd k`, `¬ k.Prime` (`no_odd_perfect_brauer`), `k.pf ⊆ m₀.pf`. Quatre branches : `3 ∉ m₀.pf` (`15 * 5005 = 75075`), `3 ∈, 5 ∉` (`5 ∤ k ⇒ 21 ≤ k ⇒ 21 * 3003 = 63063`), `3,5 ∈, 11 ∉` (`15 * 3315 = 49725`), `3,5,11 ∈` (`11 ∣ k` sinon `7 ∣ σ(11²) ⇒ 105 ∣ n`, et `¬ k.Prime` ⇒ `33 ≤ k ⇒ 33 * 2145 = 70785`).
  - **`e₀ = 2 → 9945 ≤ m₀`** : `k = q₀ * k₀` et `¬ k.Prime` (`no_odd_perfect_brauer`) ⇒ `k₀ ≠ 1` ⇒ `3 ≤ k₀`. Mêmes 4 branches (`3 * 5005`, `3 * 3315 = 9945`, `11 * 2145 = 23595`, et sur `{3, 7, 11, 13}` : `7 ∣ k₀ ∨ 13 ∣ k₀` sinon `19 = q₀ = 61`, donnant `7 * 3003 = 21021`).
  - **Passage à `P.index` et `P.u`** : `m₀^2 + 2 ≤ σ 1 (m₀^2) ≤ P.index`, `1 < g → 3 ≤ g` (`Odd g`), `P.s = 1 → P.index = P.u^2` + `Odd P.u` ⇒ `3317 ≤ P.u`, `P.index * P.p < 2 * P.m^2` (`2 * P.m^2 = P.index * σ(P.p) = P.index * (P.p + 1)`).
  - **`3 ≤ omega P.index → 345 ≤ radical P.index`** : si `4 ≤ ω(d)`, `2145 ≤ rad(d)`. Si `ω(d) = 3`, `T = {q₁, q₂, q₃}` (`q₁ < q₂ < q₃`). Pour chaque `r ∈ T ∩ m₀.pf`, poser `ℓ := (2 * P.m.factorization r + 1).minFac` (premier impair) : `σ(r^(ℓ - 1)) ∣ σ(r^(2e_r)) ∣ P.index`, et `σ(r^(ℓ - 1))` a un facteur premier `t ∈ T` tel que `ℓ ∣ t - 1` (car `v_ℓ(σ(r^(ℓ-1))) ≤ 1` et `ℓ < r^(ℓ-1) < σ(r^(ℓ-1))`, donc `∃ t ∣ σ(r^(ℓ-1)), t ≠ ℓ` ; puis `ord_t(r) = ℓ ∣ t - 1` via `ZMod.pow_card_sub_one_eq_one` — 100 % élémentaire sans Zsigmondy externe !). Si `q₁ * q₂ * q₃ < 345`, `q₁ = 3, q₂ ∈ {5, 7}` laisse exactement les 6 triples `{3,5,11}, {3,5,13}, {3,7,11}, {3,5,17}, {3,7,13}, {3,5,19}` (car `105 ∤ d`) ; sur chacun, ≥ 2 éléments de `T` sont interdits dans `m₀.pf`, contredisant `T \ m₀.pf ⊆ {q₀}`.

---

### Bloc 2 (`~370` lignes) — Décomposition LTE exacte de `g`, rigidité `g ∈ {3, 5}` & moteurs *abc* (`T3–T4`) `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`

#### **Thm 3 (`~190` l., `100 % ℕ / ZMod`) — `alpha_one_cofactor_lte_decomposition_and_small_rigidity`**
```lean
theorem alpha_one_cofactor_lte_decomposition_and_small_rigidity
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    let m₀ := nonGeneratorPart P q₀
    (∃ g_ram g_unram : ℕ,
      0 < g_ram ∧ 0 < g_unram ∧ Odd g_ram ∧ Odd g_unram ∧ Nat.Coprime g_ram g_unram ∧
      g = g_ram * g_unram ∧ g_ram ∣ 2 * e₀ + 1 ∧
      (∀ r ∈ g_ram.primeFactors,
        q₀ % r = 1 ∧ r ∣ 2 * e₀ + 1 ∧ g.factorization r ≤ (2 * e₀ + 1).factorization r) ∧
      (∀ r ∈ g_unram.primeFactors,
        q₀ % r ≠ 1 ∧ 7 ≤ r ∧
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 2 * e₀ + 1 ∧ (2 * ℓ) ∣ (r - 1)) ∧
      (g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1)) ∧
    (e₀ = 1 → ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) ∧
    (g.Prime → q₀ % g = 1 → 2 * e₀ + 1 = g) ∧
    (g = 3 →
      e₀ = 1 ∧ q₀ % 12 = 1 ∧ 13 ≤ q₀ ∧ P.p % 12 = 1 ∧ 3 * P.p = q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 49725 ≤ m₀ ∧ 7417726881 ≤ P.index) ∧
    (g = 5 →
      e₀ = 2 ∧ q₀ % 5 = 1 ∧ 11 ≤ q₀ ∧ P.p % 20 = 1 ∧
      5 * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 9945 ≤ m₀ ∧ 494515135 ≤ P.index)
```
- **Preuve** :
  - Partition `S_ram := g.primeFactors.filter (fun r ↦ q₀ % r = 1)`, `S_unram := g.primeFactors.filter (fun r ↦ q₀ % r ≠ 1)` ; `g_ram := ∏ r ∈ S_ram, r ^ g.factorization r`, `g_unram := ∏ r ∈ S_unram, r ^ g.factorization r`.
  - Sur `S_ram` : `LockCOmegaTwoDeep.factorization_sigma_prime_pow_eq_of_mod_one` donne `g.factorization r ≤ (σ 1 (q₀ ^ (2 * e₀))).factorization r = (2 * e₀ + 1).factorization r` ⇒ `g_ram ∣ 2 * e₀ + 1`.
  - Sur `S_unram` : `(q₀ : ZMod r) ^ (2 * e₀ + 1) = 1` et `(q₀ : ZMod r) ≠ 0, 1` ⇒ `k := orderOf (q₀ : ZMod r) > 1` divise `2 * e₀ + 1` (impair) et `r - 1` (`ZMod.pow_card_sub_one_eq_one`), donc `ℓ := k.minFac` est premier impair `≥ 3` avec `2 * ℓ ∣ r - 1` ⇒ `7 ≤ r`.
  - `e₀ = 1` : si `q₀ ∣ g + 1`, alors `2 * q₀ - 1 ≤ g` et `2 * q₀ - 1 ≤ P.p` (car `q₀ ∣ P.p + 1 ↔ q₀ ∣ g + 1`), d'où `(2 * q₀ - 1)^2 ≤ P.p * g = q₀^2 + q₀ + 1`, absurde pour `3 ≤ q₀`.
  - `g.Prime ∧ q₀ % g = 1 → 2 * e₀ + 1 = g` : `g ∣ 2 * e₀ + 1` par LTE ; si `2 * e₀ + 1 = g * b` avec `3 ≤ b`, `P.p * g = σ(q₀^(g - 1)) * (1 + q₀^g + ... + q₀^(g*(b-1)))` avec chaque facteur `> g`, contredisant `P.p.Prime`.
  - `g = 3` et `g = 5` : `3, 5 < 7 ⇒ g_unram = 1 ⇒ q₀ % g = 1 ⇒ 2 * e₀ + 1 = g` ; mod `12` / mod `20` via `alpha_one_euler_generator_cofactor_structure` + identités exactes `q₀ = 3t + 1` / `q₀ = 5t + 1` (`5 * P.p = 5 * (125t^4 + 125t^3 + 50t^2 + 10t + 1)` ⇒ `P.p % 5 = 1`, et `P.p % 4 = 1` ⇒ `P.p % 20 = 1`) ; `m₀` et `P.index` via `T2`.

#### **Thm 4 (`~180` l.) — `alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds`**
```lean
theorem alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    -- (1) Raffinement abc R₀' absorbant tout s₂ dont les facteurs premiers divisent q₀*g*(q₀-1)*P.v
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      ∀ s₁ s₂ : ℕ, P.s = s₁ * s₂ →
      (∀ r ∈ s₂.primeFactors, r ∣ q₀ * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.v) →
      ∀ ε : ℝ, 0 < ε →
        (s₂ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (4 * P.m.factorization q₀ + 2) <
          K ε ^ 2 * ((eulerGeneratorCofactor P q₀ ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + ε) *
            (q₀ : ℝ) ^ (((2 * P.m.factorization q₀ + 6 : ℕ) : ℝ) * (1 + ε))) ∧
    -- (2) Borne maître paramétrique (c, j, E₀ = (3c + j + 6) / 2) absorbant (2e₀ + 1)^3
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      ∀ s₁ s₂ c j : ℕ, P.s = s₁ * s₂ →
      (∀ r ∈ s₂.primeFactors, r ∣ q₀ * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.v) →
      s₁ ≤ q₀ ^ j →
      eulerGeneratorCofactor P q₀ ≤ (2 * P.m.factorization q₀ + 1) * q₀ ^ c →
      let m := 3 * c + j
      let N := 2 * m + 12
      let E₀ := (m + 6) / 2
      E₀ ≤ P.m.factorization q₀ →
        (q₀ : ℝ) < K (1 / (N : ℝ)) ^ (2 * N) * ((2 * E₀ + 1 : ℕ) : ℝ) ^ (3 * (N + 1)) ∧
        (eulerGeneratorCofactor P q₀ = 1 → c = 0 →
          (q₀ : ℝ) < K (1 / ((2 * j + 12 : ℕ) : ℝ)) ^ (4 * j + 24))) ∧
    -- (3) Nagell–Ljunggren abc à ε = 1 / 24 (zéro constante parasite, exact à e = 1)
    (∀ q q₁ e b : ℕ, q.Prime → Odd q → q₁.Prime → 1 ≤ e → 3 ≤ b →
      σ 1 (q ^ (2 * e)) = q₁ ^ b →
      (q : ℝ) ^ (94 * e - 78) < K (1 / 24) ^ 72 ∧
      (q : ℝ) ^ (2 * e) < K (1 / 24) ^ 9 ∧
      ((q * q₁ : ℕ) : ℝ) < K (1 / 24) ^ 9)
```
- **Preuve** :
  1. Avec `a = g * (q₀ - 1) - 1`, `b = q₀^(2e₀ + 1)`, `c = 2 * g * (q₀ - 1) * P.s * P.v^2`, `G = gcd a b`, `R₀' = (a/G) * q₀ * g * (q₀ - 1) * s₁ * P.v`, on a `2 ∣ q₀ - 1` (car `Odd q₀`), donc `radical (a' * b' * c') ≤ R₀'` et l'identité exacte `2 * s₂ * (G * R₀')^2 = (a^2 * q₀^2 * g * (q₀ - 1) * s₁) * c < 2 * g^3 * s₁ * q₀^(2e₀ + 6)` (via `3 * g < q₀^(2e₀) ⇒ c < 2 * q₀^(2e₀ + 1)`), d'où `s₂ * (G * R₀')^2 < g^3 * s₁ * q₀^(2e₀ + 6)`. Conclure via `G ≤ G^(1+ε)`.
  2. Écrire `e₀ = E₀ + d`, `2 * E₀ = m + 5 + r` (`r ∈ {0, 1}`), appliquer `cube_linear_le_lc3` (`x₀ = 2 * E₀ + 1 ≥ 7 ≥ 5`, `3 ≤ q₀`), élever (1) à la puissance `N = 2 * m + 12` avec identité exacte `N * (4 * e₀ + 2) = (N + 1) * (2 * e₀ + 6 + m + d) + (1 + (N - 1) * r + (N - 3) * d)` (`1 ≤ 1 + (N - 1) * r + (N - 3) * d`).
  3. Triplet copremier `1 + (q - 1) * q₁^b = q^(2e + 1)` à `ε = 1 / 24` : `(q * (q - 1) * q₁)^3 = q^3 * (q - 1)^2 * ((q - 1) * q₁^3) < q^(2e + 6)` ⇒ puissance `72` donne `q^(94e - 78) < K(1/24)^72`. Puis `16e ≤ 94e - 78` ⇒ `q^(2e) < K^9`, et `q₁^3 < (q - 1) * q₁^3 < q^(2e + 1)` (`2 ≤ q - 1`) ⇒ `(q * q₁)^24 < q^(16e + 32) ≤ q^(3*(94e - 78)) < (K^9)^24` ⇒ `q * q₁ < K^9`.

---

### Bloc 3 (`~390` lignes) — Prédicat capturé `ω(d) = 3`, Fermetures *abc* (`ω(d) = 3` & `ω(d) = k`) & Finitude 4-variantes (`1 def` + `T5–T6`) `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`

#### **`@[expose] def`** — `IsLockCOmegaThreeCaptured` (`~15` l.)
```lean
@[expose] def IsLockCOmegaThreeCaptured {n : ℕ} (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  let e₀ := P.m.factorization q₀
  let g := eulerGeneratorCofactor P q₀
  P.α = 1 ∧ omega P.index = 3 ∧
  q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * e₀)) ∧
  g ∣ 2 * e₀ + 1 ∧
  ∃ q₁ q₂ : ℕ,
    P.index.primeFactors = {q₁, q₂, q₀} ∧ q₁ < q₂ ∧ q₂ < q₀ ∧
    (4 ≤ e₀ ∨
      (e₀ = 3 ∧ (1 < g ∨ P.s ≤ q₀ ∨
        q₁ ∣ (q₀ - 1) * P.v ∨ q₂ ∣ (q₀ - 1) * P.v ∨
        ¬ (q₀ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))))))
```

#### **Thm 5 (`~235` l.) — `alpha_one_omega_three_and_parametric_k_effective_abc_bounds`**
```lean
theorem alpha_one_omega_three_and_parametric_k_effective_abc_bounds
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    -- (1) Enveloppe explicite à ε = 1 / 24 sur toute la strate IsLockCOmegaThreeCaptured (valide dès 1 ≤ M₀)
    (∀ (M₀ B₀ B : ℕ),
      K (1 / 24) < (M₀ : ℝ) →
      K (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ) →
      (B₀ ^ B₀) ^ 12 ≤ B →
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        IsLockCOmegaThreeCaptured P q₀ →
        radical P.index < 9 ^ 21 * M₀ ^ 17 ∧ n < B ∧
        (eulerGeneratorCofactor P q₀ = 1 →
          radical P.index < M₀ ^ 17 ∧
          (4 ≤ P.m.factorization q₀ → radical P.index < M₀ ^ 5))) ∧
    -- (2) Fermeture paramétrique pour TOUT ω(d) = k ≥ 2, q₀ = max(d.pf), g ∣ 2e₀+1, k+4 ≤ 2e₀
    (∀ (k : ℕ), 2 ≤ k →
      let N_k := 2 * k + 10
      let E_k := (k + 5) / 2
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = k →
        ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
        eulerGeneratorCofactor P q₀ ∣ 2 * P.m.factorization q₀ + 1 →
        k + 4 ≤ 2 * P.m.factorization q₀ →
        (q₀ : ℝ) < K (1 / (N_k : ℝ)) ^ (2 * N_k) * ((2 * E_k + 1 : ℕ) : ℝ) ^ (3 * (N_k + 1)) ∧
        (radical P.index : ℝ) <
          (K (1 / (N_k : ℝ)) ^ (2 * N_k) * ((2 * E_k + 1 : ℕ) : ℝ) ^ (3 * (N_k + 1))) ^ k ∧
        (eulerGeneratorCofactor P q₀ = 1 →
          (radical P.index : ℝ) < K (1 / (N_k : ℝ)) ^ (2 * k * N_k)))
```
- **Preuve** :
  1. Absorber `s₂ := Nat.gcd P.s q₀`, `s₁ := P.s / s₂` (`s₁ ∣ q₁ * q₂ < q₀^2`, même si `q₀ ∣ P.s`) :
     - `4 ≤ e₀` : `T4.1` (`ε = 1 / 24`) + `cube_linear_le_lc3` (`x₀ = 9`) ⇒ `q₀ ^ (21 * e₀ - 52) < 9^75 * K^48` ⇒ `q₀^32 < 9^75 * K^48` ⇒ `rad(d) < 9^8 * M₀^5 ≤ 9^21 * M₀^17` (et si `g = 1`, `rad(d) < M₀^5`).
     - `e₀ = 3 ∧ 1 < g` : `g = 7 ∈ {q₁, q₂}`, `11 ≤ q₀` (`T2`) ⇒ `¬(q₀ ∣ 8 = g + 1) ⇒ ¬(q₀ ∣ P.s)` ; absorber `s₂' := Nat.gcd P.s 7 ∣ g` ⇒ `s₁' < q₀`, `T4.1` ⇒ `q₀^11 < 7^75 * K^48` ⇒ `rad(d) < 7^21 * M₀^14 ≤ 9^21 * M₀^17`.
     - `e₀ = 3 ∧ g = 1 ∧ (P.s ≤ q₀ ∨ q₁ ∣ (q₀-1)*P.v ∨ q₂ ∣ (q₀-1)*P.v)` : absorber `Nat.gcd P.s qᵢ` ⇒ `s₁' ≤ q₀`, `T4.1` ⇒ `q₀^11 < K^48` ⇒ `rad(d) < M₀^14 ≤ M₀^17`.
     - `e₀ = 3 ∧ g = 1 ∧ ¬(q₀ ∣ σ 1 (q₂^(2e₂)))` : `σ(q₂^(2e₂)) = q₁^b` avec `5 ≤ q₂`, `Odd b` (`no_sq_sigma_prime_pow_even_of_prime_ge_five`), `q₁ < q₂ < σ(q₂^(2e₂))` ⇒ `3 ≤ b` ⇒ `T4.3` donne `q₁ * q₂ < K(1/24)^9`, puis `T4.1` donne `q₀^36 < K^273`, donc `rad(d)^36 < K^597 ≤ (M₀^17)^36 ⇒ rad(d) < M₀^17`.
     - Passage à `n < B` : `omega P.index = 3 ≥ 2 ⇒ P.p < P.m`, puis `n_lt_of_alpha_one_radical_bound_lc3` (`n < m₀^12 ≤ (B₀^B₀)^12 ≤ B`).
  2. Absorber `s₂ := Nat.gcd P.s q₀`, `s₁ := P.s / s₂` (`s₁.pf ⊆ P.index.pf.erase q₀`, cardinal `k - 1` ⇒ `s₁ ≤ q₀^(k - 1)`), appliquer `T4.2` avec `c = 0, j = k - 1` (`N = 2k + 10`, `E₀ = (k + 5) / 2 ≤ e₀ ↔ k + 4 ≤ 2 * e₀`), puis `radical P.index ≤ q₀^k`.

#### **Thm 6 (`~140` l.) — `lock_c_omega_ge_three_captured_finite_of_abc`**
```lean
theorem lock_c_omega_ge_three_captured_finite_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b) (K_d S M : ℕ) :
    let CapturedT9 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        (∃ q₀ : ℕ, IsLockCOmegaThreeCaptured P q₀) ∨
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
                  s₂ ≤ S)))))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedT9.Finite) ∧
    (ABCConjectureStmt → CapturedT9.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedT9.Finite) ∧
    (BakerExplicitABCStmt → CapturedT9.Finite)
```
- **Preuve** : sous `EffectiveABCConjectureStmt K`, union de 4 ensembles finis via `T5.1`, `Finset.Icc 2 K_d` + `T5.2` + `bounded_radical_index_odd_perfect_effective_bound`, `T1.3` (`α = 1`, `V`), `T1.3` (`5 ≤ P.α`, `X_s`, `X_S`) ; puis `exists_effective_abc_of_abc_lc3`, `effective_abc_of_nterm_abc`, `baker_explicit_abc_imp_effective_abc.2`.

---

### Bloc 4 (`~260` lignes) — Réduction effective anti-`IMP-12` sur les 3 verrous résiduels du Verrou C & Filtre anti-*spoof* (`T7–T8`) `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`

#### **Thm 7 (`~170` l., strict anti-`IMP-12`) — `close_lock_c_residual_strata_of_effective_abc`**
```lean
theorem close_lock_c_residual_strata_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ B₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB₀ : K (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_w3 : (B₀ ^ B₀) ^ 12 ≤ B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hResC_alpha_ge5_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m → 1575289 ≤ P.index →
      (K_d < omega P.index ∨
        ((P.p ^ P.α) ^ a < P.s ^ b ∧
          (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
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
              S < s₂)))) → False)
    (hResC_omega_ge3_g1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        3315 ≤ nonGeneratorPart P q₀ → 10989227 ≤ P.index →
        (P.m.factorization q₀ = 1 → 49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < P.s) → False)
    (hResC_omega_ge3_g_gt1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        3315 ≤ nonGeneratorPart P q₀ → 32967681 ≤ P.index →
        (P.m.factorization q₀ = 1 →
          49725 ≤ nonGeneratorPart P q₀ ∧ 7417726881 ≤ P.index ∧
          ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 296709081 ≤ P.index) →
        (eulerGeneratorCofactor P q₀ = 3 →
          P.m.factorization q₀ = 1 ∧ q₀ % 12 = 1 ∧ P.p % 12 = 1) →
        (eulerGeneratorCofactor P q₀ = 5 →
          P.m.factorization q₀ = 2 ∧ q₀ % 5 = 1 ∧ P.p % 20 = 1) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ →
          M < eulerGeneratorCofactor P q₀ * P.s) → False) :
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ((5 ≤ P.α ∧ P.p ^ P.α < P.m) ∨ (P.α = 1 ∧ 3 ≤ omega P.index)) → n < B) ∧
    (GoalNoOddPerfectBelowStmt B →
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        ((5 ≤ P.α ∧ P.p ^ P.α < P.m) ∨ (P.α = 1 ∧ 3 ≤ omega P.index)) → False)
```

#### **Thm 8 (`~90` l., `100 % ℕ` symbolique, anti-`IMP-02` / `IMP-04`) — `descartesSpoof_and_lte_counterexamples_lock_c_omega_ge_three_filter`**
```lean
theorem descartesSpoof_and_lte_counterexamples_lock_c_omega_ge_three_filter :
    let N := (spoofValue descartesSpoof).natAbs
    (N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧ 22021 = 19 ^ 2 * 61) ∧
    (819 = 3 ^ 2 * 7 * 13 ∧ omega 819 = 3 ∧ radical 819 = 273 ∧ 273 < 345 ∧
      3003 < 3315 ∧ 819 < 10989227 ∧
      σ 1 (7 ^ 2) = 3 * 19 ∧ σ 1 (13 ^ 2) = 3 * 61) ∧
    (11 % 7 = 4 ∧ 7 ∣ 21 ∧ (7 ^ 2 : ℕ) ∣ σ 1 (11 ^ 20) ∧ ¬ ((7 ^ 2 : ℕ) ∣ 21) ∧
      37 % 7 = 2 ∧ (7 ^ 2 : ℕ) ∣ σ 1 (37 ^ 20)) ∧
    ((Nat.Prime 13 ∧ Nat.Prime 61 ∧ 13 % 12 = 1 ∧ 61 % 12 = 1 ∧ σ 1 (13 ^ 2) = 3 * 61) ∧
      (Nat.Prime 11 ∧ Nat.Prime 3221 ∧ 11 % 5 = 1 ∧ 3221 % 20 = 1 ∧ σ 1 (11 ^ 4) = 5 * 3221) ∧
      (Nat.Prime 53 ∧ Nat.Prime 409 ∧ 53 % 7 = 4 ∧ 409 % 4 = 1 ∧ σ 1 (53 ^ 2) = 7 * 409) ∧
      (Nat.Prime 757 ∧ 3 % 13 = 3 ∧ σ 1 (3 ^ 8) = 13 * 757) ∧
      3 ^ 3 * 3 ^ 1 < (3 + 2 * 1) ^ 3)
```

---

## 4. Verrous résiduels qui restent ouverts `[CONJECTURE / NON PROUVÉ]`

1. **`hResC_alpha_ge5`** (`5 ≤ P.α ∧ P.p ^ P.α < P.m`) : régime `K_d < ω(P.index)` sans borne sur `rad(P.index)`, ou `ω(P.index) ≤ K_d` avec `(P.p ^ P.α) ^ a < P.s ^ b` et tous les facteurs `sB, sA, s₀, s₁, s₂ > S`.
2. **`α = 1 ∧ ω(d) = 3`** : (i) `q₀ < max(P.index.primeFactors)` (`q₀ ∈ {q₁, q₂}`), (ii) `1 < g_unram` (cofacteur non ramifié, ex. `g = 7` à `q₀ = 53, e₀ = 1` ou `g = 13` à `q₀ = 3, e₀ = 4`), (iii) `e₀ ∈ {1, 2}`, (iv) sous-cas résiduel `e₀ = 3 ∧ g = 1 ∧ P.s = q₁ * q₂ ∧ q₀ < q₁ * q₂ ∧ ¬(q₁ ∣ (q₀ - 1)v) ∧ ¬(q₂ ∣ (q₀ - 1)v) ∧ q₀ ∣ σ(q₂^(2e₂))`.
3. **`α = 1 ∧ 4 ≤ ω(d)`** : `2 * e₀ < ω(d) + 4`, `q₀ < max(d.pf)`, `1 < g_unram`, ou `K_d < ω(d)` sans borne sur `rad(d)`.

---

## 5. Plan de découpage Track A (recommandation en 2 passes atomiques, anti-`IMP-11`)

- **Passe 1 (~750 l., `100 % ℕ / ZMod` + Bloc 1)** : Bloc 0 (auxiliaires `_lc3`) + Bloc 1 (`T1`, `T2`) + `T3` (LTE + rigidité `g ∈ {3, 5}`) — compilation `lake build Strategy.Proofs.LockCOmegaGeThreeDeep` + export dans `Strategy/Proofs.lean`.
- **Passe 2 (~700 l., *abc* + finitude + réduction + anti-*spoof*)** : `T4` (`R₀'`, borne maître, Nagell–Ljunggren `ε = 1/24`) + Bloc 3 (`IsLockCOmegaThreeCaptured`, `T5`, `T6`) + Bloc 4 (`T7`, `T8`) + audit complet `proof-auditor` (`-DwarningAsError=true`, dépliage `rfl`, `#print axioms` sur 8/8 théorèmes, `0` `instance`).

---

## 6. Journal des sondes Lean `v4.37.0` (`-DwarningAsError=true`)

*(À compléter par l'exécution de `proofs_or_notes/scripts/sprint_15_trackB_t9_lean_probes.py` à l'étape suivante.)*
