# DAG Track B — Sprint 26 (Cycle 52) : **`T15a` — Verrou C Volet B `e₀ = 2` COMPLET (`LockCEoTwoComplete.lean`) & Déblocage Batteries 2–3 (`T17`)**

- **Date** : `2026-12-18` (Sprint 26 / Cycle 52 — Voie exploratoire parallèle Track B, isolation absolue : lecture seule sur tous les `.lean`, `.lake/`, `PROGRESS.md`, `state/backlog.md` et `reports/`, zéro `lake build`)
- **Piste cible** : **`T15a`** (`state/backlog.md`, 1re piste `todo` Track B, distincte de la piste P1 active Track A `T13a` Passe 2 `KanoldUniformExponents.lean`)
- **Exécution synchrone intégrale** : tous les scripts Python/SymPy et toutes les sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`) ont été exécutés et validés dans le tour principal avant rédaction du présent DAG.
- **Statut global (strict anti-hallucination)** :
  - **Vérification computationnelle 100 % exacte (`int` / `Fraction` / `SymPy`, ZÉRO `float`)** — **`[VÉRIFIÉ NUMÉRIQUEMENT]`** :
    * [`sprint_26_trackB_e0_two_verify.py`](../scripts/sprint_26_trackB_e0_two_verify.py) (`969` l., **`exit 0` en `0.46 s`**, **4/4 batteries PASS** : **1A** Cas A `Fin (k+1)` `N = 38`, **1B** Cas B unifié `Fin k` `N = 336`, **2** `e₀ = 1, g = 1` corrigé [correctif l. 755 : `402` premiers `q₀ ∈ (5, 50000)`], **3** LP exact `e₀ = 1, 1 < g` sur `ω(d) ∈ {3, 4}`).
  - **Sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`, `0 sorry`, `0 warning`)** — **`[ESQUISSE COMPLÈTE]` + `[SONDE LEAN PASS]`** *(non encore `[PROUVÉ LEAN]` tant que Track A n'a pas créé `LockCEoTwoComplete.lean` et passé `lake build` + `#print axioms`)* :
    * [`sprint_26_trackB_e0_two_lean_probes.py`](../scripts/sprint_26_trackB_e0_two_lean_probes.py) (`1 050` l.) : **SONDE 1 PASS (`6.42 s`)** & **SONDE 2 PASS (`7.83 s`)** ;
    * [`sprint_26_trackB_e0_two_lean_probes_34.py`](../scripts/sprint_26_trackB_e0_two_lean_probes_34.py) (`993` l.) : **SONDE 3 PASS (`20.81 s`)** & **SONDE 4 PASS (`4.07 s`)**.
  - **Frontières résiduelles post-`T15a` (`e₀ = 1, 1 < g` & `ω(d) → ∞` / `|S_p| → ∞`)** : **`[CONJECTURE / NON PROUVÉ]`** / **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (fiche de blocage stricte en 5 sections en Section 6).

---

## 1. Synthèse des percées & tableau des statuts (anti-hallucination)

| ID | Cible | Résultat mathématique exact | Statut | Gain sur `AssemblyStatusV6` (`→ V7`) |
| :---: | :---: | :--- | :---: | :--- |
| **3F (Cas A)** | `LockCEoTwoComplete.lean` (Bloc 2) | **Percée 3F `Fin (k + 1)`** (`∃ r ∈ P.m.primeFactors \ P.index.primeFactors, q₀ ∣ σ(r^(2 e_r))`) : puisque `r ^ e_r ∣ P.v`, `r ^ e_r * R_joint ≤ a₀' (q₀ - 1) q₀ R'^2 r^2 P.v` ; identité uniforme `∀ e_r ≥ 1` : `(6 e_r - 2) N - (4 e_r + 2) - 2 e_r (2 N - 3) = 2 (e_r - 1)(N + 1) ≥ 0` ⇒ `N_min = 20` ; à **`N = 38`** (`3 * 38 = 6 * 19` exact) : **`(radical P.index : ℝ) < 16 * M ^ 6 ∧ n < B_fin`** sous **`JointRadicalBoundStmt` SEUL**, pour **TOUT `k ≥ 1`, TOUT `g ≥ 1`, TOUS `e_r, e_j ≥ 1`** ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (30 témoins, rang `10/10` & `15/15`) + **`[SONDE LEAN PASS]`** (`7.83 s`) | Couvre 100 % des préimages `r ∣ P.v, r ∤ P.index` de `q₀` à `e₀ = 2` (un seul `Poly_3F k : MvPolynomial (Fin (k + 1)) ℚ`) |
| **3F-Mod (Cas B)** | `LockCEoTwoComplete.lean` (Blocs 1 & 3) | **Cas B unifié `Fin k` à `N = 336`** (`∀ r ∈ m.pf \ d.pf, ¬(q₀ ∣ σ(r^(2 e_r)))` ⇒ `v_{q₀}(d) = ∑_{j ∈ J} v_{q₀}(σ(q_j^(2 e_j))) ≥ 1`, réutilisant **directement** `lock_c_mixed_eq2_jrb_pow2N_master` et `alpha_one_eq1_cofactor_abc_bound` de `LockCEoGeThreeComplete.lean`) : **(B.0)** `g = 1`, **(B.1)** `v_{q₀}(d) = 1 ⇒ q₀^3 < 2g` (`N_min = 37`), **(B.2)** `∃ j₀ ∈ J, 2 ≤ e_{j₀}`, **(B.3.b)** `∃ j* ∈ J, v_{q_{j*}}(g) ≤ 1` via **l'astuce `g³`** (zéro `Finset S₂`, `N_min = 49` !), **(B.3.c)** `∀ j ∈ J, e_j = 1 ∧ q_j² ∣ g` via **`25 ∤ Φ₅(x)`**, critère unifié **`q_j ∣ Φ₅(t_j)`** (`a_j ∈ {1, 2}` ⇒ `2 ≤ t_j` et `q₀^(4 a_j) < 32 q_j^7`), **`q₀^8 < 1024 R'^7`**, `N_min = 169` et miracle **`N = 336`** (`21 * 336 = 42 * 168`, `1008 + 42 * 352 = 48 * 329`) ⇒ **`q₀ < 2^20 M^42`**, **`B < 2^22 M^48`**, **`rad(d) < 2^42 M^90`**, `n < B_fin` avec **UN SEUL `Poly : MvPolynomial (Fin k) ℚ`** ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (0 échec `< 5000`) + **`[SONDE LEAN PASS]`** (`6.42 s` + `20.81 s`) | **ÉLIMINE 100 % DE `e₀ = 2`** (tous `k, g, e_j`) sous `JointRadicalBoundStmt` seul ⇒ **abaisse le plafond Volet B de `e₀ ≤ 2` à `e₀ = 1` exact !** |
| **V7-Bridge** | `AssemblyStatusV7.lean` (`T16`) | Compatibilité directe avec `ResLockCOmegaGe3G1V6` & `ResLockCOmegaGe3GGt1V6` : remplace les 2 clauses `e₀ ≤ 2` + `e₀ = 2 → ...` par **`omega P.index ≤ K_d → P.m.factorization q₀ = 1`** | **`[ESQUISSE COMPLÈTE]`** + **`[SONDE LEAN PASS]`** (`4.07 s`) | Simplifie et renforce les 2 verrous `hResC_g1_J` & `hResC_gt1_J` en Volet B |
| **T17-B2** | `LockCEoOneDeep.lean` (`T17`) | **`e₀ = 1, g = 1` (tout `k ≥ 2`)** : découverte pure `ℕ` **`q₀ > 3 ⇒ q₀ % 3 = 2 ⇒ ∀ r, ¬(q₀ ∣ r² + r + 1)`** (prouvé en Sonde 1 !) rendant `e₁ = 1` & `e_r = 1` 100 % vacus ; `q₀ = 3 ⇒ p = 13, s = 7, v = 1` (Nielsen pur `ℕ`) ; unification Br1 (`N_min = 14`) + Br2 (`N_min = 13`, `rad < c C^4` à `N = 48`) | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`402` premiers, `28` témoins, rang `10/10` & `15/15`) + **`[SONDE LEAN PASS]`** (vacuité pure `ℕ`) | Prépare l'élimination complète de `e₀ = 1, g = 1` dans `T17` |
| **T17-B3** | Frontière `e₀ = 1, 1 < g` (`T17`) | Cartographie exacte `Fraction` LP (`ω(d) = 3` : **12 fermés + 1 tué en pur `ℕ` / 14 survivants** ; `ω(d) = 4` : **6 fermés / 5 survivants** ; **100 % des cas `+Eq_ex` fermés**) + kills purs `ℕ` (`9 ∤ Φ₃`, `q₀ ≥ 13`, `a₁ = a₂ = 1, q₁² q₂ ∣ g → False`) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (fermés & kills purs `ℕ`) / **`[CONJECTURE / NON PROUVÉ]`** (survivants LP) | Cartographie exacte du dernier mur résiduel à `k ≤ K_d` |

---

## 2. Vérifications computationnelles, sondes Lean `v4.37.0` & pièges captés

### 2.1 Batteries exactes Python / SymPy / `Fraction` (`[VÉRIFIÉ NUMÉRIQUEMENT]`, ZÉRO `float`)
Exécution directe de [`sprint_26_trackB_e0_two_verify.py`](../scripts/sprint_26_trackB_e0_two_verify.py) (**`exit 0` en `0.46 s`**) :
1. **Batterie 1A (Cas A — Percée 3F `Fin (k + 1)`)** :
   - Identité exacte SymPy `∀ e_r ≥ 1` : `(2N - 2)(2e_r + 1) + 2N e_r - 4N - 2 e_r (2N - 3) = 2 (e_r - 1)(N + 1) ≥ 0`.
   - `N_min = 20` ; à **`N = 38`** : `q₀^19 * R'^31 < 2^73 * M^114` (`73 ≤ 4 * 19 = 76`, `114 = 6 * 19` exact) ⇒ **`radical P.index < 16 * M ^ 6`**.
   - **30 vrais témoins premiers** `(q₀, g, p, s, v, r, e_r)` vérifiés (`0` échec, `min(RHS/LHS carré) = 29758672432801 / 39312900 > 1`), **plein rang exact sur `ℚ` (monômes `deg ≤ 2`) : `10/10` (`Fin 3`) et `15/15` (`Fin 4`)**.
2. **Batterie 1B (Cas B unifié `Fin k` à `N = 336`, zéro facteur `4^(k - 1)` requis)** :
   - **B.0 (`g = 1`)** : `q₀ < 4 M^5, B < 8 M^9, rad(d) < 32 M^14`.
   - **B.1 (`v_{q₀}(d) = 1`)** : `2(q₀³ - q₀² - q₀ - 1) > q₀³` vérifié sur tous les premiers `q₀ ∈ [3, 2000)` (y compris `q₀ = 3` : `28 > 27`) ; `N_min = 37` avec l'inégalité `Eq1` faible (`g^N`, directement issue de `alpha_one_eq1_cofactor_abc_bound` sans la modifier !) ; à `N = 336` : `q₀^100490 < 2^110544 * M^450240 ≤ (4 M^5)^100490` ⇒ `q₀ < 4 M^5, B < 8 M^9, rad(d) < 32 M^14`.
   - **B.2 (`∃ j₀ ∈ J, 2 ≤ e_{j₀}`)** : à `N = 336`, `q₀^64 < 2^416 * M^1008 ≤ (2^7 M^16)^64` ⇒ `q₀ < 2^7 M^16, B < 2^8 M^21`.
   - **B.3.b (NOUVELLE ASTUCE `g³` — zéro `Finset S₂`)** : multiplier `★_JRB(N)` par `g³` ; identité exacte SymPy : `3 v_j + (2N - 2)(2e_j + 1) - (N v_j + 4N) ≥ 2 (e_j - 1)(N + 1) ≥ 0` pour **tout** `e_j ≥ 1, v_j ≤ 2 e_j, N ≥ 3`, et `≥ N - 3` pour `j*` (`e_{j*} = 1, v_{j*} ≤ 1`) ; `N_min = 49` ; à `N = 336` : `(q j*)^333 < C^672 * q₀^22` ⇒ `q₀^144 < 2^166 * C^672 ≤ (4 M^5)^144` ⇒ `q₀ < 4 M^5, B < 8 M^9, rad(d) < 32 M^14`.
   - **B.3.c (Percée 3F-Mod)** : `25 ∤ Φ₅(x)` exhaustif mod `25` ; `N_min = 169` (`8(N - 7) - 7(N + 16) = N - 168 > 0`) ; miracle **`N = 336`** : `21 * 336 = 7056 = 42 * 168` exact et `1008 + 42 * 352 = 15792 = 48 * 329` exact ⇒ **`q₀ < 2^20 M^42`**, **`B < 2^22 M^48`**, **`rad(d) < 2^42 M^90`** (majorant tous les 5 sous-cas B.0..B.3.c !).
   - **Contre-exemples & anti-*spoof* (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
     * `10 * q_j^7 > q₀^4` **RÉFUTÉ** à `(q_j = 5, q₀ = 31, t_j = 1)` : `10 * 5^7 = 781 250 < 923 521 = 31^4` (éliminé en B.3.c par `25 ∤ Φ₅(q₀) ⇒ q_j ≠ 5 ⇒ 2 ≤ t_j`, donnant `q₀^(4 a_j) < 32 q_j^7` pour `a_j ∈ {1, 2}` sans exception !) ;
     * survivant Pell Sprint 23 `(q₀ = 181, q₁ = 313, t₁ = 3)` **TUÉ** : `3^5 - 1 = 242 = 2 * 11^2`, `313 ∤ 242`, `313 ∤ Φ₅(181)` ;
     * `descartesSpoof` (`198585576189 = 22021 * 3003^2`) : `¬ Nat.Prime 22021` et tous `e_q = 1 ≠ 2`.
3. **Batterie 2 corrigée (`e₀ = 1, g = 1`, correctif de l'assertion l. 755 de `sprint_24_trackB_verify.py`)** :
   - Le nombre exact de premiers `q₀ ∈ (5, 50000)` tels que `Φ₃(q₀)` soit premier est **`402`** (légèrement sous le seuil arbitraire `500` de Sprint 24) ; **402/402 (`100 %`)** vérifient `q₀ ≡ 2 [3]`.
   - Test exhaustif `q₀ ∈ (5, 500), q₀ ≡ 2 [3]` : `∀ r, q₀ ∤ r² + r + 1`.
   - `28` vrais témoins `3G.2-J` (`e₁ ≥ 2, q₀ ≡ 11 [12]`), plein rang exact `10/10` et `15/15` sur `ℚ` ; unification `e₀ = 1, g = 1` à `N_min = 14` (Br1) / `13` (Br2, `rad(d) < c * C^4` à `N = 48`).
4. **Batterie 3 (LP exact `Fraction` sur `e₀ = 1, 1 < g`)** :
   - Identités modulaires vérifiées `< 5000` (`0` échec, `9 ∤ Φ₃(q₀)`, `q₀ ≥ 13`, `a₁ = a₂ = 1, q₁² q₂ ∣ g → False` en pur `ℕ` via `1372/3249 > 57/245`).
   - **`ω(d) = 3`** : **12 scénarios FERMÉS au LP** (dont **8/8 `+Eq_ex`**) + **1 tué en pur `ℕ`** (`w3 e=(1,1) a=(1,1) v=(2,1) +mod`) / **14 survivants d'échelle**.
   - **`ω(d) = 4`** : **6 scénarios FERMÉS au LP** (dont **3/3 `+Eq_ex`**) / **5 survivants d'échelle**.

### 2.2 Sondes Lean `v4.37.0` validées (`lake env lean --stdin -DwarningAsError=true`)

| Sonde | Script | Périmètre compilé sans `sorry` ni avertissement | Durée | Résultat |
| :---: | :--- | :--- | :---: | :---: |
| **SONDE 1** | [`sprint_26_trackB_e0_two_lean_probes.py`](../scripts/sprint_26_trackB_e0_two_lean_probes.py) | `not_twentyfive_dvd_phi5`, `prime_dvd_phi5_t_of_dvd_phi3_and_phi5` (`a ∈ {1, 2}`), `q0_pow_eight_lt_32_mul_qj_pow_seven_of_ge_three`, `q0_cube_lt_two_mul_g_of_v_index_eq_one`, `not_dvd_phi3_of_prime_mod_three_eq_two` (`T17`), `descartesSpoof_and_eo_two_complete_filter` | `6.42 s` | **PASS (`exit 0`)** |
| **SONDE 2** | [`sprint_26_trackB_e0_two_lean_probes.py`](../scripts/sprint_26_trackB_e0_two_lean_probes.py) | `@[expose] def mixedEq2ExtraEvalPoint`, `lock_c_mixed_eq2_extra_jrb_pow2N_master` (`Fin (k+1)`), `lock_c_any_k_e0_two_extra_v_prime_of_joint_radical` (`N = 38`, `rad < 16 M^6 ∧ n < B_fin`) | `7.83 s` | **PASS (`exit 0`)** |
| **SONDE 3** | [`sprint_26_trackB_e0_two_lean_probes_34.py`](../scripts/sprint_26_trackB_e0_two_lean_probes_34.py) | `lock_c_any_k_e0_two_no_extra_v_prime_of_joint_radical` (`Fin k`, `N = 336`, **tous les 5 sous-cas B.0 + B.1 + B.2 + B.3.b [`g³`] + B.3.c [3F-Mod]** réutilisant `LockCEoGeThreeComplete`) | `20.81 s` | **PASS (`exit 0`)** |
| **SONDE 4** | [`sprint_26_trackB_e0_two_lean_probes_34.py`](../scripts/sprint_26_trackB_e0_two_lean_probes_34.py) | `probe_assembly_v7_e0_eq_one_drop` (compatibilité exacte avec `ResLockCOmegaGe3G1V6` / `ResLockCOmegaGe3GGt1V6`, abaissement du plafond à `P.m.factorization q₀ = 1`) | `4.07 s` | **PASS (`exit 0`)** |

### 2.3 Les 6 pièges API Lean `v4.37.0` / Mathlib captés & éliminés par les sondes (guide anti-friction Track A)
1. **Ouverture namespace `Strategy`** : `OddPerfectParams` est dans `Strategy` (ouvrir `Strategy` ou écrire dans `namespace Strategy.Proofs`).
2. **Seuil `ring` sur grands exposants (`IMP-04`, `exponent 336 exceeds threshold 256`)** : ne jamais appeler `by ring` sur une égalité contenant un littéral `(2 : ℝ) ^ k` avec `k > 256` (`336, 416, 3290, 7040`) — utiliser `simp only [mul_assoc]` ou `rw [← pow_add]` !
3. **Dépréciations Mathlib `v4.37.0` (`IMP-05`)** : utiliser `FunLike.coe_zero` (pas `Finsupp.coe_zero`), `Finset.prod_le_prod` à 1 argument sur `ℕ` (pas `Finset.prod_le_prod'`), `Finsupp.notMem_support_iff` avec `Nat.support_factorization` (pas `Nat.factorization_eq_zero_of_not_mem_primeFactors`), et `have : Fact q₀.Prime := ⟨hq₀⟩` (pas `haveI`, linter `linter.style.haveILetI`).
4. **Produit de factorisation sur `primeFactors`** : `Nat.prod_factorization_pow_eq_self` porte sur `Finsupp.prod` ; réécrire d'abord `rw [← Nat.support_factorization]` pour passer à `∏ r ∈ m.primeFactors, r ^ m.factorization r`.
5. **Ordres de réécriture `σ 1 (P.p ^ P.α)`** : faire `rw [hα1, sigma_one_prime_pow P.hp_prime]` **avant** `pow_one`, et `exact ArithmeticFunction.isMultiplicative_sigma.1` pour `σ 1 1 = 1` (pas `map_one`).
6. **`import Mathlib.Tactic.Omega` inexistant** : `omega` est dans le noyau Lean (`Init`).

---

## 3. DAG prêt-à-formaliser — `strategy/Strategy/Proofs/LockCEoTwoComplete.lean` (~980 l., 1–2 passes, `0 instance`)

- **Imports publics** :
  ```lean
  module

  public import Mathlib.Analysis.SpecialFunctions.Pow.Real
  public import Mathlib.Data.Finset.Card
  public import Mathlib.Data.Set.Finite.Basic
  public import Assumptions.ExternalConjectures
  public import Strategy.Proofs.LockCEoGeThreeComplete
  ```
- **Imports privés** : `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Data.Nat.ModEq`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`.
- **Export** : ajouter `public import Strategy.Proofs.LockCEoTwoComplete` à la fin de `strategy/Strategy/Proofs.lean`.
- **Invariants** : `module`, `public section`, `namespace Strategy.Proofs`, **`0 sorry`**, **`0 axiom`**, **`0 native_decide`**, **`0 instance` (`IMP-06`)**, strict anti-`IMP-01..14`, `-DwarningAsError=true` `exit 0`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.
- **Accélérateur Track A** : les preuves complètes et déjà compilées (`0 sorry`, `0 warning`) des Blocs 1, 2 et 3 sont **directement copiables** depuis `PROBE_1`, `PROBE_2` ([`sprint_26_trackB_e0_two_lean_probes.py`](../scripts/sprint_26_trackB_e0_two_lean_probes.py)) et `PROBE_3` ([`sprint_26_trackB_e0_two_lean_probes_34.py`](../scripts/sprint_26_trackB_e0_two_lean_probes_34.py)) en dédupliquant simplement les auxiliaires privés `_e2` !

### Bloc 0 — Point canonique `@[expose]` et auxiliaires privés (`_e2`, ~130 l.)
```lean
/-- Point d'évaluation canonique `Fin (k + 1) → ℚ` de la Percée 3F (Cas A : prime extra
`r ∈ P.m.primeFactors \ P.index.primeFactors`). -/
@[expose] def mixedEq2ExtraEvalPoint {n k : ℕ} (P : OddPerfectParams n)
    (q : Fin k → ℕ) (i₀ : Fin k) (r : ℕ) : Fin (k + 1) → ℚ :=
  Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * P.m.factorization r + 1)))
    (mixedEq2EvalPoint P q i₀)
```
Auxiliaires privés `_e2` (tous validés en Sondes 1–3) : `m_pos_e2`, `index_pos_e2`, `odd_of_dvd_odd_e2`, `sigma_pp_pos_e2`, `prime_dvd_prod_iff_e2`, `radical_le_of_prime_dvd_e2`, `prime_mem_m_of_mem_index_e2`, `sigma_other_dvd_index_e2`, `bound_n_of_rad_bound_e2`, `q0_lt_two_mul_pow_e2`, `factorization_prod_apply_e2`, `sigma_prod_prime_pows_e2`.

### Bloc 1 — Lemmes modulaires purs `ℕ` (Percée 3F-Mod & B.1, ~170 l., validé SONDE 1)
1. **`not_twentyfive_dvd_phi5`** : `∀ x : ℕ, ¬ (25 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1)`
2. **`prime_dvd_phi5_t_of_dvd_phi3_and_phi5`** :
   ```lean
   theorem prime_dvd_phi5_t_of_dvd_phi3_and_phi5
       {q₀ qj t a : ℕ} (hqj : qj.Prime) (hqj_ne5 : qj ≠ 5)
       (hqj_phi5 : qj ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
       (hphi3 : qj ^ 2 + qj + 1 = t * q₀ ^ a) (ha : a = 1 ∨ a = 2) :
       2 ≤ t ∧ qj ∣ t ^ 4 + t ^ 3 + t ^ 2 + t + 1 ∧ q₀ ^ (4 * a) < 32 * qj ^ 7
   ```
3. **`q0_pow_eight_lt_32_mul_qj_pow_seven_of_ge_three`** :
   ```lean
   theorem q0_pow_eight_lt_32_mul_qj_pow_seven_of_ge_three
       {q₀ qj t a : ℕ} (hqj2 : 2 ≤ qj) (hq0_ge1 : 1 ≤ q₀) (ht_pos : 0 < t)
       (hphi3 : qj ^ 2 + qj + 1 = t * q₀ ^ a) (ha : 3 ≤ a) :
       q₀ ^ 8 < 32 * qj ^ 7
   ```
4. **`q0_cube_lt_two_mul_g_of_v_index_eq_one`** :
   ```lean
   theorem q0_cube_lt_two_mul_g_of_v_index_eq_one
       {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
       (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
       (he0 : P.m.factorization q₀ = 2) (hvd : P.index.factorization q₀ = 1) :
       q₀ ^ 3 < 2 * eulerGeneratorCofactor P q₀
   ```

### Bloc 2 — Cas A : Percée 3F `Fin (k + 1)` à `N = 38` (~260 l., validé SONDE 2)
5. **`lock_c_mixed_eq2_extra_jrb_pow2N_master`** (`hJ : JointRadicalBoundStmt`, `k N : ℕ`, `2 ≤ N`) :
   établit pour tout `r ∈ P.m.primeFactors \ P.index.primeFactors`, hors `Poly (mixedEq2ExtraEvalPoint P q i₀ r) = 0` :
   `(q₀ : ℝ) ^ ((2 * N - 2) * (2 * e i₀ + 1)) * P_rest ^ (2 * N - 2) * (r : ℝ) ^ ((2 * N - 2) * (2 * er + 1) + 2 * N * er) < C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * e i₀ + 6)) * (r : ℝ) ^ (4 * N)`.
6. **`lock_c_any_k_e0_two_extra_v_prime_of_joint_radical`** (`hJ : JointRadicalBoundStmt`, `k : ℕ`, `N = 38`) :
   ```lean
   theorem lock_c_any_k_e0_two_extra_v_prime_of_joint_radical
       (hJ : JointRadicalBoundStmt) (k : ℕ) :
       ∃ (Poly : MvPolynomial (Fin (k + 1)) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
         ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
           (i₀ : Fin k) (r : ℕ),
           P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
           P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
           P.m.factorization (q i₀) = 2 →
           r ∈ P.m.primeFactors → r ∉ P.index.primeFactors →
           q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
           MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly ≠ 0 →
           (radical P.index : ℝ) < 16 * M ^ 6 ∧ n < B_fin
   ```

### Bloc 3 — Cas B unifié `Fin k` à `N = 336` : B.0 + B.1 + B.2 + B.3.b (`g³`) + B.3.c (3F-Mod) (~320 l., validé SONDE 3)
7. **`lock_c_any_k_e0_two_no_extra_v_prime_of_joint_radical`** (`hJ : JointRadicalBoundStmt`, `k : ℕ`, `N = 336`, réutilisant directement `lock_c_mixed_eq2_jrb_pow2N_master` et `alpha_one_eq1_cofactor_abc_bound` de `LockCEoGeThreeComplete.lean`) :
   ```lean
   theorem lock_c_any_k_e0_two_no_extra_v_prime_of_joint_radical
       (hJ : JointRadicalBoundStmt) (k : ℕ) :
       ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
         ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
           P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
           P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
           P.m.factorization (q i₀) = 2 →
           (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
             ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))) →
           MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
           ((q i₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 42 ∧
             ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * P.m.factorization (q j) - 1) : ℕ) : ℝ) <
               (2 : ℝ) ^ 22 * M ^ 48 ∧
             (radical P.index : ℝ) < (2 : ℝ) ^ 42 * M ^ 90 ∧
             n < B_fin)
   ```

### Bloc 4 — Fermeture 100 % `e₀ = 2` (tous `k, g, e_j`), enveloppe uniforme `k ≤ K_d` & anti-*spoof* (~100 l.)
8. **`lock_c_any_k_e0_two_complete_of_joint_radical`** (`by_cases` sur `∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧ q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))`, combinant Thm 6 & Thm 7 avec `B_fin := max B_A B_B`) :
   ```lean
   theorem lock_c_any_k_e0_two_complete_of_joint_radical
       (hJ : JointRadicalBoundStmt) (k : ℕ) :
       ∃ (Poly_B : MvPolynomial (Fin k) ℚ) (Poly_A : MvPolynomial (Fin (k + 1)) ℚ) (B_fin : ℕ),
         Poly_B ≠ 0 ∧ Poly_A ≠ 0 ∧
         ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
           P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
           P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
           P.m.factorization (q i₀) = 2 →
           MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly_B ≠ 0 →
           (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
             q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
             MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A ≠ 0) →
           n < B_fin
   ```
9. **`lock_c_bounded_omega_d_e0_two_uniform_bound`** (`k ≤ K_d`, via `(Finset.range (K_d + 1)).sup B_fn`, identique au patron de `lock_c_bounded_omega_d_e0_ge_three_uniform_bound`) :
   ```lean
   theorem lock_c_bounded_omega_d_e0_two_uniform_bound
       (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
       ∃ (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
         (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ) (B_J : ℕ),
         (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
         ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ)
           (q : Fin k → ℕ) (i₀ : Fin k),
           P.α = 1 → k ≤ K_d →
           Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
           P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
           P.m.factorization (q i₀) = 2 →
           MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0 →
           (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
             q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
             MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
           n < B_J
   ```
10. **`descartesSpoof_and_eo_two_complete_filter`** (`100 % ℕ`, validé SONDE 1).

---

## 4. Impact direct sur `AssemblyStatusV7.lean` (`T16`)

Dans le futur théorème Volet B **`odd_perfect_bounded_of_joint_radical_and_five_locks_v7`** (validé par **SONDE 4**) :
- `Poly_3Ep k` absorbe `Poly_B k` par simple produit `P_3E k * Poly_B k ≠ 0` (même point d'évaluation `mixedEq2EvalPoint P q i₀` — zéro variable en plus !), et les deux anciens bonus `P_e2_all` / `P_e2_g1` deviennent entièrement superflus ;
- On ajoute une unique famille `Poly_3F : ∀ k, MvPolynomial (Fin (k + 1)) ℚ` (`≠ 0`) évaluée en `mixedEq2ExtraEvalPoint P q i₀ r` pour `r ∈ P.m.primeFactors \ P.index.primeFactors` avec `q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))` ;
- Les deux verrous Verrou C (`hResC_g1_J` et `hResC_gt1_J`) perdent intégralement leurs clauses résiduelles `e₀ = 2` et se simplifient en :
  ```lean
  (omega P.index = 3 → ∀ q ∈ P.index.primeFactors, q ≤ q₀) →
  (omega P.index ≤ K_d → P.m.factorization q₀ = 1) → False
  ```
  **Plafond Volet B abaissé de `e₀ ≤ 4` (V5) → `e₀ ≤ 2` (V6) → `e₀ = 1` EXACT (V7) !**

---

## 5. Tremplin acquis pour **`T17` (`LockCEoOneDeep.lean`)** (`[VÉRIFIÉ NUMÉRIQUEMENT]` + Sonde 1)

Grâce au correctif ligne 755 et à l'exécution complète des Batteries 2 et 3 dans [`sprint_26_trackB_e0_two_verify.py`](../scripts/sprint_26_trackB_e0_two_verify.py), le prochain chantier `T17` dispose déjà de :
1. **Vacuité pure `ℕ` déjà compilée en SONDE 1** (`not_dvd_phi3_of_prime_mod_three_eq_two`) : pour `e₀ = 1, g = 1, q₀ > 3`, `p = q₀^2 + q₀ + 1` premier impose `q₀ % 3 = 2`, d'où `∀ r, ¬(q₀ ∣ r^2 + r + 1)` — rendant `e_r = 1` et `e_j = 1` (`j ∈ J`) **100 % vacus** !
2. **Cas limite `q₀ = 3` pur `ℕ`** : `p = 13, s = 7, v = 1 ⇒ P.m = 7 * u ⇒ ω(n) ≤ k + 1 ⇒ n < 2 ^ (4 ^ (k + 1))` (par `Nielsen`, zéro *abc*, zéro `Poly = 0` !).
3. **Fermeture `e₀ = 1, g = 1` pour tout `k ≥ 2` (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`)** : ne requiert plus que **2 branches** (Br1 `3G.2-A` à `e_r ≥ 2`, `N_min = 14`, et Br2 `3G.1-B2` à `∀ j ∈ J, e_j ≥ 2`, `N_min = 13`, `rad(d) < c * C^4` à `N = 48`), avec l'équation complétée `7 + (2 q₀ + 1)^2 = 8 s v^2` (`G_sq ∈ {1, 7}`).
4. **Cartographie exacte `e₀ = 1, 1 < g`** : tous les scénarios `+Eq_ex` (`8/8` à `ω(d) = 3`, `3/3` à `ω(d) = 4`) sont **infeasibles au LP exact**, ainsi que `v = (2, 2)`, `a = (2, 0), v = (2, 0)` et `v = (2, 1)` (tué en pur `ℕ` via `1372/3249 > 57/245`, `9 ∤ Φ₃`, `q₀ ≥ 13`).

---

## 6. Fiche de blocage résiduelle (format strict 5 sections, prête pour `reports/sprint_26_blockers.md`)

### Frontière ultime Volet B post-`T15a` — Régime quadratique `e₀ = 1, 1 < g` & nombre de variables non borné (`K_d < ω(d)`, `K_p < |S_p|`)

- **Sous-problème visé** : (1) Éliminer le dernier exposant `e₀ = 1` en Volet B sous `JointRadicalBoundStmt` seul pour `1 < g` (`hResC_gt1_J` à `k ≤ K_d`) après clôture de `e₀ = 2` (`T15a`) et préparation de `e₀ = 1, g = 1` (`T17`) ; (2) Supprimer la dépendance de `C(k, η)` en `k = ω(d)` ou `|S_p|` dans `JointRadicalBoundStmt` (`K_d < ω(d)`, `K_p < |S_p|`). Statut : **`[CONJECTURE / NON PROUVÉ]`** (14 survivants d'échelle LP à `ω(d) = 3`, 5 survivants à `ω(d) = 4`).
- **Chaîne déductive atteinte (`1 → k`)** :
  1. `AssemblyStatusV6.lean` (`52` modules, `7 817` jobs, `5` verrous Volet B, plafond `e₀ ≤ 2`) — **`[PROUVÉ LEAN]`**.
  2. `T15a` (`LockCEoTwoComplete.lean`) : fermeture 100 % de `P.α = 1 ∧ e₀ = 2` (tous `k ≥ 1, g ≥ 1, e_j ≥ 1`) via Percée 3F (`Fin (k+1)`, `N = 38`, `rad < 16 M^6`) + Percée 3F-Mod (`Fin k`, `N = 336`, `g³`, `25 ∤ Φ₅`, `q_j ∣ Φ₅(t_j)`, `rad < 2^42 M^90`) — **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[SONDE LEAN PASS]` (4/4 sondes, `0 sorry`, `0 warning`)**.
  3. `T17` (`e₀ = 1, g = 1`) : vacuité pure `ℕ` `q₀ ≡ 2 [3] ⇒ ∀ r, q₀ ∤ r² + r + 1` (`[SONDE LEAN PASS]`), 402 premiers `q₀ ∈ (5, 50000)` (`100 % ≡ 2 [3]`), unification Br1+Br2 (`N_min = 14 / 13`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  4. `T17` (`e₀ = 1, 1 < g`) : 12/27 scénarios `ω(d) = 3` (dont 8/8 `+Eq_ex`) + 1 pur `ℕ` et 6/11 scénarios `ω(d) = 4` (dont 3/3 `+Eq_ex`) fermés au LP exact `Fraction` — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (les 2 murs résiduels)** :
  1. **Mur quadratique `e₀ = 1, 1 < g` (14 survivants `ω(d) = 3`, 5 survivants `ω(d) = 4`, où vit `descartesSpoof`)** : lorsque `v = (1, 1)`, `(2, 0)`, `(1, 0)`, `(0, 2)`, `(0, 1)` à `e = (1, 1)` (sans `Eq_ex`), le système LP exact (`Eq0 + Eq1 + JRB + Eq_i + modulaire`) admet des solutions d'échelle non triviales avec `γ_g ≤ 2` et `∑ α_i ∈ [1, 2]` (ex. `w3 e=(1,1) a=(1,1) v=(1,1) +mod` : `α = (4/3, 2/3), γ_g = 2, σ_s = β_v = 0` ; `w3 e=(1,1) a=(2,0) v=(0,1) +mod` : `α = (1, 0), γ_g = 0, σ_s = 1, β_v = 1/2`, saturant la courbe de Pell `q₁^2 + q₁ + 1 = t₁ q₀^2`).
  2. **Mur structurel `ω(d) → ∞` & `|S_p| → ∞`** : dans `JointRadicalBoundStmt`, la constante `C(k, η)` et l'hypersurface `Poly_k` dépendent de la dimension `k`, empêchant de borner uniformément les régimes `K_d < ω(d)` et `K_p < |S_p|` sans hypothèse uniforme sur `k`.
- **Tentatives écartées + contre-exemples (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
  - Inégalité candidate `10 * q_j^7 > q₀^4` (pour `a_j = 1` en `e₀ = 2`) : **réfutée** à `(q_j = 5, q₀ = 31, t_j = 1)` (`10 * 5^7 = 781 250 < 923 521 = 31^4`) ; corrigée proprement par `25 ∤ Φ₅(q₀) ⇒ q_j ≠ 5 ⇒ 2 ≤ t_j` donnant `q₀^(4 a_j) < 32 q_j^7` pour `a_j ∈ {1, 2}`.
  - Assertion arbitraire `len(g1_primes_gt3) > 500` (`sprint_24_trackB_verify.py:755`) : **réfutée** (le compte exact sur `(5, 50000)` est **`402`**, corrigé dans `sprint_26_trackB_e0_two_verify.py`).
  - Usage de `by ring` sur des puissances littérales `(2 : ℝ) ^ k` avec `k > 256` (`N = 336`) : **rejeté par Lean `v4.37.0`** (`exponent 336 exceeds threshold 256`, `IMP-04`), remplacé par `simp only [mul_assoc]` / `rw [← pow_add]`.
- **Action suivante proposée** :
  1. **Track A (Sprint 27 — priorité P1)** : formaliser directement **`strategy/Strategy/Proofs/LockCEoTwoComplete.lean`** (Blocs 0–4, ~980 l., code des Blocs 1–3 déjà validé par Sondes 1–3) + export `Strategy/Proofs.lean` + `lake build` + `#print axioms`, abaissant définitivement le plafond Volet B à **`e₀ = 1`** et débloquant **`T16` (`AssemblyStatusV7.lean`)**.
  2. **Track B (Sprint 27)** : soit valider **`T15b` (`RadicalRegimeTightV3.lean` : `403`, `116467`, `161 * rad^18 < n^11`, `1024 * rad^8 < n^5`, seuil `8128 < n`, mur LP `5/8`)** pour compléter les pré-requis d'`AssemblyStatusV7.lean`, soit formaliser en DAG le module **`T17` (`LockCEoOneDeep.lean`)** pour fermer **100 % de `e₀ = 1, g = 1`** (tous `k ≥ 2`) + les 13 sous-cas `e₀ = 1, 1 < g` déjà fermés au LP exact / pur `ℕ`.
