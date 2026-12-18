# DAG Track B — Sprint 27 (Cycle 53) : **`T15b` — Axe 4 Raffinement Radical V3 (`RadicalRegimeTightV3.lean` : `403 / 116467 / 1402843`, 3 régimes sous-`5/8`, `3072 * rad(n)^8 < n^5`, seuil optimal `8128 < n` & mur LP exact `5/8`)**

- **Date** : `2026-12-18` (Sprint 27 / Cycle 53 — Voie exploratoire parallèle Track B, isolation absolue : lecture seule sur tous les `.lean`, `.lake/`, `PROGRESS.md`, `state/backlog.md` et `reports/`, zéro `lake build`)
- **Piste cible** : **`T15b`** (`state/backlog.md`, 1re piste `todo` Track B, strictement distincte de la piste P1 Track A `T15a` `LockCEoTwoComplete.lean`)
- **Exécution synchrone intégrale** : le script Python/SymPy/Fraction 100 % exact et les **4 sondes Lean `v4.37.0` lecture seule** (`lake env lean --stdin -DwarningAsError=true`) ont été exécutés et validés dans le tour principal avant rédaction du présent DAG.
- **Statut global (strict anti-hallucination)** :
  - **Vérification computationnelle 100 % exacte (`int` / `Fraction` / `SymPy`, ZÉRO `float`)** — **`[VÉRIFIÉ NUMÉRIQUEMENT]`** :
    * [`sprint_27_trackB_radical_v3_verify.py`](../scripts/sprint_27_trackB_radical_v3_verify.py) (**`exit 0` en `3.381 s`**, **6/6 batteries PASS** : **B1** `403 / 116467 / 1402843` & contraposée `P.m ≤ 14 * P.p`, **B2** 3 régimes sous-`5/8`, **B3** audit exhaustif de toutes les branches de `3072 * rad(n)^8 < n^5` [`C_max = 3 267`], **B4** parfaits pairs `8192 * rad^8 < n^5` & optimalité exacte `8128`, **B5** mur LP exact `5/8` dans `ℚ` par énumération des sommets + diagnostic `T18`, **B6** filtre anti-*spoof* `O(1)` complet).
  - **Sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`, `0 sorry`, `0 warning`)** — **`[ESQUISSE COMPLÈTE]` + `[SONDE LEAN PASS]`** *(non encore `[PROUVÉ LEAN]` tant que Track A n'a pas créé `RadicalRegimeTightV3.lean` et passé `lake build` + `#print axioms`)* :
    * [`sprint_27_trackB_radical_v3_lean_probes.py`](../scripts/sprint_27_trackB_radical_v3_lean_probes.py) : **SONDE 1 PASS (`6.82 s`)**, **SONDE 2 PASS (`4.74 s`)**, **SONDE 4 PASS (`4.71 s`)** ;
    * [`sprint_27_trackB_radical_v3_lean_probe3.py`](../scripts/sprint_27_trackB_radical_v3_lean_probe3.py) : **SONDE 3 PASS (`7.58 s`)**.
  - **Percée future `T18` (`rad(n) < n^(5/8 - δ)` inconditionnel)** : **`[CONJECTURE / NON PROUVÉ]`** (fiche de blocage stricte en 5 sections en Section 5, prête à fusionner dans `reports/sprint_27_blockers.md`).

---

## 1. Synthèse des percées & tableau des statuts (anti-hallucination)

**Dépassement des objectifs de `state/backlog.md` (`T15b`) sur chaque levier :**

| Cible backlog (`T15b`) | Résultat renforcé validé (Sprint 27 Track B) | Statut | Gain exact |
| :--- | :--- | :---: | :--- |
| `403 * P.p^2 < 3 * P.m^2` & `116467 * P.p^2 < 614 * P.m^2` (`2 * P.m ≤ 27 * P.p`) | **Triple chaîne unifiée** (`Thm 1–2`, 0 hypothèse superflue) : `403 * q^2 ≤ P.index`, `403 * P.p^2 < 3 * P.m^2`, `116467 * P.p^2 < 614 * P.m^2`, et **percée `k = 1` vs `3 ≤ k` (`q = 59` 1er premier `> 3`)** ⇒ **`1402843 * P.p^2 < 7082 * P.m^2`** (`1402843 * P.p^3 < 7082 * n`) et contraposée **`P.m ≤ 14 * P.p → 2 ≤ v_q(m)`** ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** (`6.82 s`) | Ratio `198.086` vs `189.686` (`116467/614`) & `134.333` (`403/3`) ; seuil entier `P.m ≤ 14 * P.p` (vs `13.5 * P.p` et `11.5 * P.p`) |
| `161 * rad(n)^18 < n^11` (H2 `f ≥ 3`, 0 `N_MIN`) | **`1020 * (radical n)^18 < n^11`** (`935` via `116467`, `469` via `403`, **`161`** immédiat) — **ZÉRO `N_MIN`**, **ZÉRO `Hagis–McDaniel`**, **ZÉRO `Dris`** (`Thm 4`) ; plus **Régime 1** (`2 ≤ e_* → 52488 * rad^12 < n^7` et `3 ≤ e_* → rad^9 < n^5`, `Thm 3`) et **Régime 3** (`P.p^2 ≤ P.m → 759375 * rad^5 < n^3`, tous `α`, **0 `N_MIN`**, `Thm 5`) | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** (`4.74 s`) | **`> 6.3×`** plus fort que `161` en H2 `f ≥ 3` (0 `N_MIN`) ; 3 régimes sous-`5/8` complets en `100 % ℕ` |
| `1024 * rad(n)^8 < n^5` (impairs) & seuil optimal `8128 < n` (tous parfaits) | **Triple relèvement global `3072 * rad(n)^8 < n^5 ∧ 2048 * rad(n)^8 < n^5 ∧ 1024 * rad(n)^8 < n^5`** (`C_max = 3 267`, **`3 072×`** plus fort que `RadicalRegimeTightV2` et **`3×`** plus fort que `1024` !) via le **kill pur `ℕ` de `t = 3, e_t = 4` en `C2(2d-iii)`** (`σ(3^8) = 13 * 757`, aucun premier `q ∈ [17, 2 r₂)` ne divise `r₂² + r₂ + 1` !) + **`8192 * rad(n)^8 < n^5`** pour tout parfait pair `> 8128` + preuve formelle `O(1)` d'**optimalité exacte** : `Nat.Perfect 8128 ∧ radical 8128 = 254 ∧ 2 * 254^8 < 8128^5 < 3 * 254^8` (`Thm 6–7`) | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** (`7.58 s` + `4.71 s`) | Relève `rad^8 < n^5` d'un facteur **`3 072×`** (`2^10` et `2^11` en corollaires directs) avec seuil **`8128 < n`** prouvé optimal pour tout `C ∈ [3, 3267]` |
| Mur LP `5/8` (`100 % ℕ / ℚ`) & `descartesSpoof` | **Certificats primaux & duaux exacts dans `ℚ`** (`Thm 8`, zéro `ℝ`) prouvant `max x_rad = 5/8` sur **H2a** `(1/3, 1/3, 1/6, 1/24, 5/8)` **ET** sur **C1/C2** `(1/4, 3/8, 1/8, 1/8, 5/8)` sous toutes les 9 parois multiplicatives (Klurman + AK/`1402843` + Dris + Zelinsky `P₁²P₂²` & `P₂⁵`) + **filtre anti-*spoof* `O(1)`** (`Thm 9`) | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** (`4.71 s`) | Formalise le mur structurel `5/8` en Lean pur `ℚ` et cartographie le double mur pour `T18` |

---

## 2. Vérifications computationnelles, sondes Lean `v4.37.0` & pièges captés

### 2.1 Batteries exactes Python / SymPy / `Fraction` (`[VÉRIFIÉ NUMÉRIQUEMENT]`, ZÉRO `float`)
Exécution directe de [`sprint_27_trackB_radical_v3_verify.py`](../scripts/sprint_27_trackB_radical_v3_verify.py) (**`exit 0` en `3.381 s`**, **6/6 batteries PASS**) :
1. **Batterie 1 (`403 / 116467 / 1402843`)** :
   - Sur tous les premiers impairs `q < 2000` (`18` paires `k = 1, q > 3`), `0` contre-exemple à `q ∤ h` et `k = 1 ∧ q > 3 ⇒ q % 12 = 11`.
   - `q ∈ {11, 23, 47}` donnent `q² + q + 1 ∈ {7·19, 7·79, 37·61}` composés ⇒ **1er premier `k = 1, q > 3` est exactement `q = 59` (`p = 3541`)** ; identité exacte `3541 q² - 3481 (q² + q + 1) = (q - 59)(60 q + 59) ≥ 0`.
   - Hiérarchie exacte : `403/3 < 116467/614 < 1402843/7082 < 111321/169 (q=3) < 3627/4 (k ≥ 3)`.
   - Contraposées exactes : `7082 * 14² = 1 388 072 < 1 402 843` ⇒ **`P.m ≤ 14 * P.p → 2 ≤ v_q(m)`** (`15` échoue : `7082 * 225 = 1 593 450 > 1 402 843`).
2. **Batterie 2 (3 régimes sous-`5/8`)** :
   - **Régime 1 (`2 ≤ e_*`)** : `e = 2` (Brauer) ⇒ `52488 * rad^12 < n^7` (0 `N_MIN`) ; `e = 3` (Hagis–McDaniel cubique) ⇒ `11337408 * rad^18 < n^10` ⇒ `rad^9 < n^5` & `52488 * rad^12 < n^7` (dès `n ≥ 2`, 0 `N_MIN`) ; `4 ≤ e` ⇒ `512 * rad^24 < 59049 * n^13` ⇒ `52488 * rad^12 < n^7` & `rad^9 < n^5` (`C_max = 22` à `10^17`).
   - **Régime 2 (H2 `3 ≤ f`, ZÉRO `N_MIN`)** : `469 * rad^18 < n^11` (`403`), `935 * rad^18 < n^11` (`116467`), **`1020 * rad^18 < n^11`** (`1402843`, exact : `1020 * 19683 * 7082² ≤ 512 * 1402843² < 1021 * ...`).
   - **Régime 3 (`P.p^2 ≤ P.m`, tous `α`, ZÉRO `N_MIN`)** : `225^5 = (15^5)^2 = 759375^2` ⇒ **`759375 * rad^5 < n^3`**.
3. **Batterie 3 (Audit exhaustif de toutes les branches de `C * rad^8 < n^5` à `N_MIN = 10^17`)** :
   - `5 ≤ α` (`> 10^40`), `H1` (`99 175`), `H2a` (`261 144` via `403` / `385 078` via `1402843`), `H2b f = 3 H-M` (`37 790`), `H2b f ≥ 4` (`9 015`), `C1` (`11 250` déjà prouvé en V2), `C2 q < 17` (`> 10^19`), `C2 non-(2d-iii, e_t ≥ 2)` (`≥ 15 820 312`), `C2(2d-iii) e_t = 2` Brauer (`65 286` / `96 269`), `C2(2d-iii) e_t = 3` H-M (`5 951`), **`C2(2d-iii) e_t = 4, t = 3` VIDE** (`σ(3^8) = 13 · 757`, `13²+13+1 = 3·61`, `757²+757+1 = 3·13·14713`, aucun premier `q ∈ [17, 2 r₂)`), **`C2(2d-iii) e_t = 4, 5 ≤ t` (`C_max = 3 267` via `1402843` / `3 151` via `116467`)**, **`C2(2d-iii) 5 ≤ e_t` (`4 663`)**.
   - **Minimum global exact : `C_max = 3 267`** (`3 072`, `2 048`, `1 024` passent tous avec marge !).
   - *(Route ultra-courte alternative si souhaité : sans split H2b ni `t = 3`, `min(1683, 1890) = 1 683 > 1 024`.)*
4. **Batterie 4 (Parfaits pairs & seuil `8128`)** :
   - Parfaits `≤ 10000` : `[6, 28, 496, 8128]` ; aucun ne vérifie `3 * rad^8 < n^5` ; en `8128` (`rad = 254`), `2 * 254^8 < 8128^5 < 3 * 254^8`.
   - Témoins composés `O(1)` pour `k + 1 ∈ {8, 9, 10, 11, 12}` : `3 ∣ 255`, `7 ∣ 511`, `3 ∣ 1023`, `23 ∣ 2047`, `3 ∣ 4095`.
   - Pour tout parfait pair `n > 8128` (`k + 1 ≥ 13`), `21 + 3(k + 1) ≤ 5k` ⇒ **`8192 * (radical n)^8 < n^5`** (`8195` exact à `k + 1 = 13`).
5. **Batterie 5 (Mur LP exact `5/8` dans `ℚ` par énumération exacte des sommets)** :
   - **Système H2a (9 parois)** : `max x_rad = 5/8` atteint en `(xp, xq, xr, xrad) = (1/3, 1/6, 1/24, 5/8)` ; identité duale exacte `4·W2 + 1·W3 + 2·W4 + 1·W5 = 8·xrad ≤ 5`.
   - **Système C1/C2 (9 parois)** : `max x_rad = 5/8` atteint en `(xp, xq, xr, xrad) = (1/4, 1/8, 1/8, 5/8)` ; identité duale exacte `4·W1 + 2·C1a + 2·C1b + 1·C1c = 8·xrad ≤ 5`.
   - **Double mur `T18`** : ajouter `xp ≤ 1/4` abaisse H2a à `19/32` mais laisse C1/C2 à `5/8` ; ajouter `k = m/rad(m) ≥ n^(1/40)` abaisse C1/C2 à `3/5` mais laisse H2a à `5/8` (`xr = 1/24 > 1/40`).
6. **Batterie 6 (`descartesSpoof`)** :
   - Viole `403`, `116467`, `1402843` (`3 * 3003^2 < 403 * 22021^2`, etc.), viole `3072 * rad^8 < n^5` sur `F` (preuve `O(1)` directe : `3072 * 3003^2 < 22021^3`), et même le vrai `rad(N) = 3480477` viole Régime 3 (`N^3 < 759375 * rad(N)^5`), tout en passant `3072 * rad(N)^8 < N^5` (`N^5 / rad(N)^8 ≈ 14 342.6`) et `1020 * rad(N)^18 < N^11`.

### 2.2 Sondes Lean `v4.37.0` validées (`lake env lean --stdin -DwarningAsError=true`)

| Sonde | Script | Périmètre compilé (`0 sorry`, `0 warning`) | Durée | Résultat |
| :---: | :--- | :--- | :---: | :---: |
| **SONDE 1** | [`sprint_27_trackB_radical_v3_lean_probes.py`](../scripts/sprint_27_trackB_radical_v3_lean_probes.py) | `hagis_mcdaniel_cubic_three_mul_q_sq_rad_le`, `alpha_one_euler_gen_exp_one_index_and_ratio_bounds` (`403 / 116467 / 1402843`), `alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p` | `6.82 s` | **PASS (`exit 0`)** |
| **SONDE 2** | [`sprint_27_trackB_radical_v3_lean_probes.py`](../scripts/sprint_27_trackB_radical_v3_lean_probes.py) | `odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two` (`52488 * rad^12 < n^7` & `rad^9 < n^5`), `odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three` (`1020 * rad^18 < n^11`, 0 `N_MIN`), `odd_perfect_radical_three_fifths_of_p_sq_le_m` (`759375 * rad^5 < n^3`, 0 `N_MIN`) | `4.74 s` | **PASS (`exit 0`)** |
| **SONDE 3** | [`sprint_27_trackB_radical_v3_lean_probe3.py`](../scripts/sprint_27_trackB_radical_v3_lean_probe3.py) | `branch_H_3072_probe` (`H1 + H2a + H2b f=3 H-M + f≥4`), `c2_2diii_et_ge_two_3072_probe` (`e_t=2, 3, 4 [t=3 kill + t≥5], 5+`), `alpha_ge_five_and_c1_3072_probe` (`5 ≤ α` & `C1`) | `7.58 s` | **PASS (`exit 0`)** |
| **SONDE 4** | [`sprint_27_trackB_radical_v3_lean_probes.py`](../scripts/sprint_27_trackB_radical_v3_lean_probes.py) | `even_perfect_8192_and_8128_optimal` (`8192 * rad^8 < n^5` pour `8128 < n`, `Nat.Perfect 8128`, `rad 8128 = 254`, `2*254^8 < 8128^5 < 3*254^8`), `klurman_five_eighths_lp_wall_exact_certificates` (`ℚ`), `descartesSpoof_radical_regime_tight_v3_filter` (`O(1)`) | `4.71 s` | **PASS (`exit 0`)** |

### 2.3 Les 5 pièges API Lean `v4.37.0` captés & éliminés par les sondes (guide anti-friction Track A)
1. **Dépréciations `Finsupp` (`IMP-05`)** : `Finsupp.coe_add`, `Finsupp.coe_smul`, `Finsupp.add_apply` et `Finsupp.smul_apply` sont **dépréciés** en Lean `v4.37.0` (`-DwarningAsError=true` rejette) — utiliser **`add_apply`** et **`smul_apply`** directement (sans préfixe `Finsupp.`).
2. **`by decide` interdit sur entiers `> 100` (`IMP-04`)** : `by decide` sur `2 * 111321 = ...` ou `757^2 + 757 + 1 = ...` déclenche un timeout `whnf` (réduction unaire `Nat.succ`) — utiliser systématiquement **`by norm_num`** !
3. **Jamais de `nlinarith` nu dans un gros contexte `Finset.prod` / `σ 1`** : dans `alpha_one_euler_gen_exp_one_index_and_ratio_bounds`, un `nlinarith` nu timeout `isDefEq` en scannant les produits `Finset.prod` ; remplacer par `Nat.mul_le_mul`, `Nat.pow_le_pow_left` et `omega` (`0 ms`, zéro `nlinarith` !).
4. **Parité `q % 2 = 1` avant `interval_cases q % 4`** : `0^2 + 0 + 1 ≡ 1 [4]`, donc ajouter explicitement `have hq_m2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd` avant `interval_cases h : q % 4 <;> omega`.
5. **Preuve `O(1)` de `3072 * N^5 < F^8` sur `descartesSpoof`** : ne pas réutiliser `hviol_core` de `V2` avec `7^3 = 343 < 3072` — utiliser directement `3072 * a ^ 2 < b ^ 3` (`3072 * 3003^2 < 22021^3`, `by norm_num`) multiplié par `a ^ 8 * b ^ 5` (`3` lignes) ; et dans `rw [hradN, hN_val]`, réécrire **`hradN` AVANT `hN_val`**.

---

## 3. DAG prêt-à-formaliser — `strategy/Strategy/Proofs/RadicalRegimeTightV3.lean` (~980 l., 1–2 passes, `0 instance`)

- **Imports publics** :
  ```lean
  module

  public import Strategy.Proofs.RadicalRegimeTightV2
  public import Strategy.Proofs.OmegaSixComplete
  public import Strategy.Proofs.OmegaSixLowerBoundTight
  public import Strategy.Proofs.EvenExponentsTight
  ```
- **Imports privés** : `Mathlib.Tactic.IntervalCases`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum.Prime`.
- **Export** : ajouter `public import Strategy.Proofs.RadicalRegimeTightV3` à la fin de `strategy/Strategy/Proofs.lean`.
- **Invariants** : `module`, `public section`, `namespace Strategy.Proofs`, **`100 % ℕ`** (+ `ℚ` uniquement pour `Thm 8`, zéro `ℝ`), **`0 sorry`**, **`0 axiom`**, **`0 native_decide`**, **`0 instance` (`IMP-06`)**, `-DwarningAsError=true` `exit 0`, `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur 9/9 théorèmes publics.
- **Accélérateur Track A** : les preuves complètes et déjà compilées (`0 sorry`, `0 warning`) des Blocs 0, 1, 2, 3a (Branche H + `C2(2d-iii) e_t ≥ 2` + `5 ≤ α` + `C1`), 3b (parfaits pairs `8192` + `8128`) et 4 (Mur LP `ℚ` + anti-*spoof*) sont **directement copiables** depuis `SONDE_1`, `SONDE_2`, `SONDE_4` ([`sprint_27_trackB_radical_v3_lean_probes.py`](../scripts/sprint_27_trackB_radical_v3_lean_probes.py)) et `SONDE_3` ([`sprint_27_trackB_radical_v3_lean_probe3.py`](../scripts/sprint_27_trackB_radical_v3_lean_probe3.py)). Le seul raccordement restant (~240 l.) est le wrapper `odd_perfect_radical_tight_of_case_C2_v3` copiant la structure exacte de `RadicalRegimeTight.lean:1192–1596` (en remplaçant `rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt` / `p_pow8_lt_rrt` par `c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3 3072` / `p_pow8_lt_rrt3 3072` et la branche `2 ≤ e` de `2d-iii` par `c2_2diii_et_ge_two_3072_rrt3`, et en appelant en 1 ligne `odd_perfect_radical_five_eighths_of_case_C1` de `RadicalRegimeTightV2` pour C1 !).

### Bloc 0 — Auxiliaires privés (`_rrt3`) & lemme Hagis–McDaniel cubique (~150 l., validé SONDES 1–3)
Auxiliaires privés dédupliqués : `m_pos_rrt3`, `n_ge_10_pow_17_rrt3`, `odd_of_dvd_odd_rrt3`, `odd_of_mem_m_primeFactors_rrt3`, `alpha_one_basic_eqs_rrt3`, `sigma_one_prime_sq_rrt3`, `sigma_prime_pow_ge_quad_rrt3`, `radical_sq_le_225_rrt3`, `euler_prime_cube_lt_three_mul_rrt3`, `pow_pred_mul_radical_le_rrt3`, `two_mul_sigma_prime_pow_lt_three_mul_rrt3`, `four_mul_sigma_prime_pow_lt_five_mul_rrt3`, `q_dvd_h_contra_rrt3`, `brauer_or_cubic_mul_rad_le_rrt3`, `c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3`, `c_mul_rad_pow8_lt_n_pow5_of_p_pow8_lt_rrt3`.

### Bloc 1 — Lemme Maître `403 / 116467 / 1402843` & contraposée (`~220 l.`, validé SONDE 1)
1. **`hagis_mcdaniel_cubic_three_mul_q_sq_rad_le`** *(public)* :
   ```lean
   theorem hagis_mcdaniel_cubic_three_mul_q_sq_rad_le {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
       (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he3 : P.m.factorization q = 3) :
       P.m / radical P.m ≠ q ^ 2 ∧ 3 * q ^ 2 * radical n ≤ P.p * P.m
   ```
2. **`alpha_one_euler_gen_exp_one_index_and_ratio_bounds`** *(public)* :
   ```lean
   theorem alpha_one_euler_gen_exp_one_index_and_ratio_bounds
       {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
       (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
       403 * q ^ 2 ≤ P.index ∧
       403 * P.p ^ 2 < 3 * P.m ^ 2 ∧ 403 * P.p ^ 3 < 3 * n ∧
       116467 * P.p ^ 2 < 614 * P.m ^ 2 ∧ 116467 * P.p ^ 3 < 614 * n ∧
       1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧ 1402843 * P.p ^ 3 < 7082 * n
   ```
3. **`alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p`** *(public)* :
   ```lean
   theorem alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p
       {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
       (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
       (P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q) ∧
       (2 * P.m ≤ 27 * P.p → 2 ≤ P.m.factorization q)
   ```

### Bloc 2 — Les 3 régimes sous-`5/8` inconditionnels en pur `ℕ` (`~190 l.`, validé SONDE 2)
4. **`odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two`** *(public, Régime 1)* :
   ```lean
   theorem odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two
       (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
       {q : ℕ} (hq_mem : q ∈ P.m.primeFactors)
       (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q)) (he2 : 2 ≤ P.m.factorization q) :
       52488 * (radical n) ^ 12 < n ^ 7 ∧ (3 ≤ P.m.factorization q → (radical n) ^ 9 < n ^ 5)
   ```
5. **`odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three`** *(public, Régime 2 — ZÉRO `N_MIN`)* :
   ```lean
   theorem odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three
       (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
       {q r : ℕ} (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
       (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
       (hr_mem : r ∈ P.m.primeFactors) (hf3 : 3 ≤ P.m.factorization r)
       (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
       1020 * (radical n) ^ 18 < n ^ 11 ∧ 935 * (radical n) ^ 18 < n ^ 11 ∧
       469 * (radical n) ^ 18 < n ^ 11 ∧ 161 * (radical n) ^ 18 < n ^ 11
   ```
   *(Note : obtient `1402843 * P.p ^ 3 < 7082 * n` directement en interne via `Thm 2` — 0 hypothèse superflue !)*
6. **`odd_perfect_radical_three_fifths_of_p_sq_le_m`** *(public, Régime 3 — tous `α`, ZÉRO `N_MIN`)* :
   ```lean
   theorem odd_perfect_radical_three_fifths_of_p_sq_le_m
       (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hp2_le : P.p ^ 2 ≤ P.m) :
       759375 * (radical n) ^ 5 < n ^ 3
   ```

### Bloc 3 — Relèvement global `3072 / 2048 / 1024 * rad(n)^8 < n^5` & seuil optimal `8128 < n` (`~340 l.`, cœurs validés SONDES 3 & 4)
Auxiliaires privés : `branch_H_3072_rrt3`, `c2_2diii_et_ge_two_3072_rrt3`, `case_C2_3072_rrt3`, `even_perfect_decomp_rrt3`, `sigma_gt_succ_of_proper_dvd_rrt3`.
7. **`odd_perfect_radical_pow_eight_tight_v3`** *(public, théorème phare impairs)* :
   ```lean
   theorem odd_perfect_radical_pow_eight_tight_v3
       (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
       3072 * (radical n) ^ 8 < n ^ 5 ∧
       2048 * (radical n) ^ 8 < n ^ 5 ∧
       1024 * (radical n) ^ 8 < n ^ 5
   ```
   *(Dispatch exact sur `P.α = 1 ∨ 5 ≤ P.α` : `5 ≤ α` via `radical_m_quotient_and_alpha_ge_five_tight` ; `α = 1` via `alpha_one_unique_euler_generator` → `2 ≤ e` (`branch_H_3072_rrt3`), `e = 1` (`Thm 2` donne `1402843 * P.p^3 < 7082 * n`, `q ∤ h` par `q_dvd_h_contra_rrt3`, split `q^2 ∣ ∏ σ` → `2 ≤ f` (`branch_H_3072_rrt3`), `C1` en 1 ligne via `odd_perfect_radical_five_eighths_of_case_C1` [`11250 ≥ 3072`], ou `C2` (`case_C2_3072_rrt3`)).)*
8. **`perfect_radical_pow_eight_tight_v3_all_perfect`** *(public, tous parfaits + optimalité `8128`)* :
   ```lean
   theorem perfect_radical_pow_eight_tight_v3_all_perfect :
       (∀ k : ℕ, 13 ≤ k → Nat.Prime (2 ^ k - 1) →
         8192 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
       (∀ n : ℕ, Even n → Nat.Perfect n → 8128 < n → 8192 * (radical n) ^ 8 < n ^ 5) ∧
       (∀ n : ℕ, Nat.Perfect n → 8128 < n →
         3072 * (radical n) ^ 8 < n ^ 5 ∧ 2048 * (radical n) ^ 8 < n ^ 5 ∧ 1024 * (radical n) ^ 8 < n ^ 5) ∧
       (Nat.Perfect 8128 ∧ radical 8128 = 254 ∧
         2 * (radical 8128) ^ 8 < 8128 ^ 5 ∧ 8128 ^ 5 < 3 * (radical 8128) ^ 8)
   ```

### Bloc 4 — Certificats exacts du Mur LP `5/8` dans `ℚ` & Filtre anti-*spoof* `O(1)` (`~80 l.`, validé SONDE 4)
9. **`klurman_five_eighths_lp_wall_exact_certificates`** *(public, 100 % `ℚ`)* :
   Certificats duaux (`≤ 5/8`) + primaux (`= 5/8`) pour H2a `(1/3, 1/3, 1/6, 1/24, 5/8)` et C1/C2 `(1/4, 3/8, 1/8, 1/8, 5/8)` sous toutes les 9 parois multiplicatives (code exact dans `SONDE_4`).
10. **`descartesSpoof_radical_regime_tight_v3_filter`** *(public, 100 % `ℕ` `O(1)`)* :
    Violation des 3 ratios `403 / 116467 / 1402843`, violation `3072 * N ^ 5 < F ^ 8`, violation du Régime 3 même sur le vrai radical `N ^ 3 < 759375 * (radical N) ^ 5`, et vérification honnête `radical N = 3480477 ∧ 3072 * (radical N) ^ 8 < N ^ 5 ∧ 1020 * (radical N) ^ 18 < N ^ 11` (code exact dans `SONDE_4`).

---

## 4. Intégration directe dans **`T16` (`AssemblyStatusV7.lean`)**

Une fois `RadicalRegimeTightV3.lean` compilé par Track A (Sprint 28), les **3/3 pré-requis** de `T16` (`KanoldUniformExponents` + `LockCEoTwoComplete` + `RadicalRegimeTightV3`) sont réunis ! Dans `AssemblyStatusV7.lean` :
- **Volet 0 (`odd_perfect_unconditional_master_summary_v7`)** gagne immédiatement :
  * **`3072 * (radical n) ^ 8 < n ^ 5`** (et `1024 * (radical n) ^ 8 < n ^ 5`, remplaçant `(radical n) ^ 8 < n ^ 5` de V6 par un gain **`> 3 000×`**) ;
  * **`P.α = 1 ∧ P.p ∣ σ 1 (q ^ (2 * v_q(m))) ∧ v_q(m) = 1 → 1402843 * P.p ^ 2 < 7082 * P.m ^ 2`** (et `P.m ≤ 14 * P.p → 2 ≤ v_q(m)`) ;
  * les 3 régimes sous-`5/8` (`52488 * rad^12 < n^7`, `1020 * rad^18 < n^11`, `759375 * rad^5 < n^3`) ;
  * Kanold–Fermat (`e_q = 5` impossible, `e_q ∈ {6, 8, 9, 10, 11, 12, 14, 15}`).
- **Volets A & B** : les 3 verrous Verrou C de `AssemblyStatusV7` peuvent remplacer `(radical n) ^ 8 < n ^ 5` par **`3072 * (radical n) ^ 8 < n ^ 5`** sans augmenter `B` ni `K_d`.

---

## 5. Fiche de blocage pour **`T18` (`RadicalRegimeTightV4.lean` — Franchir l'exposant `5/8`)** *(format strict 5 sections, prête pour `reports/sprint_27_blockers.md`)*

### Mur structurel de l'Axe 4 — Impossible de descendre sous l'exposant `5/8 = 0.625` par les seules parois multiplicatives

- **Sous-problème visé** : Améliorer inconditionnellement l'exposant global de `RadicalRegimeTightV2` / `V3` (`3072 * (radical n)^8 < n^5`, exposant `5/8 = 0.625`) vers un exposant strictement inférieur `5/8 - δ` (piste `T18` : ex. `rad(n)^13 < n^8` [`0.6154`] ou `rad(n)^5 < C * n^3` [`0.600`]). Statut : **`[CONJECTURE / NON PROUVÉ]`** (mur LP exact à `5/8` **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`**).
- **Chaîne déductive atteinte (`1 → k`)** :
  1. `RadicalRegimeTightV2.lean` (`(radical n)^8 < n^5` inconditionnel) — **`[PROUVÉ LEAN]`**.
  2. `T15b` (`RadicalRegimeTightV3.lean`) : relève la constante globale à **`3072 * (radical n)^8 < n^5`** (`C_max = 3 267` à `10^17`), ferme 3 régimes sous-`5/8` (`7/12`, `11/18` à `1020` sans `N_MIN`, `3/5` à `759375` sans `N_MIN`), et prouve `1402843 * P.p^2 < 7082 * P.m^2` (`P.m ≤ 14 * P.p → 2 ≤ v_q(m)`) — **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[SONDE LEAN PASS]` (4/4 sondes)**.
  3. Mur LP exact dans `ℚ` (`klurman_five_eighths_lp_wall_exact_certificates`, Batterie 5) : prouve par dualité + faisabilité primale que **deux branches distinctes** (`H2a` et `C1/C2`) atteignent simultanément l'exposant exact **`x_rad = 5/8`** sous les 9 parois multiplicatives connues — **`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[SONDE LEAN PASS]`**.
- **Point de rupture (le double mur à `5/8`)** :
  1. **Point primal 1 — Branche H2a (`e = 1, f = 2`)** : `(xp, xm, xq, xr, xrad) = (1/3, 1/3, 1/6, 1/24, 5/8)` — réalisé par la famille quasi-solution `p = q² + q + 1`, `m = q · r² · t₁ · M_T` (`M_T = O(1)`, `q ≈ r⁴ ≈ t₁²`, `h ≈ q² / 2`, `d = q² d'`, `d' = O(1)`), qui satisfait simultanément **toutes** les bornes connues (`Acquaah–Konyagin`, **`1402843 p² < 7082 m²`**, `Dris p < m`, `Zelinsky P₁² P₂² < n` & `P₂⁵ < n`, `8n < d³`, `15 rad(m) ≤ m`, `ω(n) ≥ 6`) avec `n^5 / rad(n)^8 = O(1)`.
  2. **Point primal 2 — Branches C1 & C2 (`e = 1, f = 1`)** : `(xp, xm, xq, xr, xrad) = (1/4, 3/8, 1/8, 1/8, 5/8)` — où **`p ≈ n^(1/4)`** (marge stricte par rapport à `p < n^(1/3)`) et **`m / rad(m) = n^o(1)`** (presque tous les premiers de `m` ont exposant `1`).
  3. **Incompatibilité de tout levier unique (Batterie 5)** : renforcer `p^3 < c n` vers `p^4 < c n` (`xp ≤ 1/4`) abaisse H2a à `19/32` mais **laisse C1/C2 bloqué à `5/8`** ; inversement, prouver `k = m / rad(m) ≥ n^(1/40)` abaisse C1/C2 à `3/5` mais **laisse H2a bloqué à `5/8`** (car `xr = 1/24 > 1/40`).
- **Tentatives écartées + contre-exemples (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
  - **Injecter une meilleure constante `C * P.p^3 < n` (`403`, `116467`, `1402843`) pour abaisser l'exposant sous `5/8`** : **réfuté** (l'exposant asymptotique reste `3 * xp ≤ 1`, inchangé en coordonnées logarithmiques ; améliore uniquement la constante multiplicative `1 → 3 072`).
  - **Réutiliser `hviol_core` (`7^3 = 343`) pour `3072 * N^5 < F^8` sur `descartesSpoof`** : **réfuté** (`343 < 3072`), corrigé en `O(1)` par `3072 * 3003^2 < 22021^3`.
  - **Utilisation de `by decide` sur entiers `> 100` ou `nlinarith` nu dans un contexte `Finset.prod`** : **rejeté par Lean `v4.37.0`** (timeout `whnf`/`isDefEq`, `IMP-04`), remplacé par `by norm_num` et `Nat.mul_le_mul` + `omega`.
- **Action suivante proposée** :
  1. **Track A (Sprint 28 — priorité P1)** : formaliser directement **`strategy/Strategy/Proofs/RadicalRegimeTightV3.lean`** (~980 l., Blocs 0–4 validés par 4/4 sondes Lean + 6/6 batteries SymPy) + export `Strategy/Proofs.lean` + `lake build` + `#print axioms`, puis déclencher immédiatement **`T16` (`AssemblyStatusV7.lean`)** (`3/3` pré-requis prouvés !).
  2. **Track B (Sprint 28)** : basculer sur **`T17` (`LockCEoOneDeep.lean`)** — formaliser le DAG prêt-à-compiler pour **100 % de `e₀ = 1, g = 1`** (tous `k ≥ 2`, vacuité pure `ℕ` déjà validée) + les 13 sous-cas `e₀ = 1, 1 < g` fermés au LP exact ; pour `T18`, une percée sous `5/8` nécessiterait une approche non-multiplicative (ex. crible/abc ou minoration polynomiale `m / rad(m) ≥ n^δ` + exclusion du régime quasi-Dris `p ~ m` en H2a via `σ(r⁴) ∣ d` et `r⁴ t₁² ∣ h`).
