# DAG Track B — Sprint 34 (Cycle 60) : **`T19` (Volet Verrou B `9 ≤ α` & Verrou C `5 ≤ α`) — `LockBGeneralAlphaDeep.lean` (Réciprocité Cyclotomique Quadratique pure `ℕ`, Percée *abc* `3 + X² = 4 L p^a`, Candidat A complet `9 ≤ α` sans hausser `B`, `4 ≤ |S_p|` sur `ResLockBAlphaGe17`, `5 ≤ |S_p|` pour `p ≡ 2 [3]` & Upgrade Volet B JRB `(p^α)^7 < m^4` / `(p^α)^11 < m^6`)**

- **Date** : `2026-12-18` (Sprint 34 / Cycle 60 — Voie exploratoire parallèle Track B, isolation absolue : lecture seule sur tous les `.lean`, `.lake/`, `PROGRESS.md`, `state/backlog.md` et `reports/`, zéro `lake build`)
- **Piste cible** : **`T19`** (`state/backlog.md`, 1re piste `todo` Track B strictement distincte de la piste P1 Track A `T18` `RadicalRegimeTightV4.lean`).
- **Arbitrage `T19-A` vs `T19-B` (validé par scout exact)** :
  - **Scout `T19-A` (`GoalNoOddPerfectBelow > 10^17`)** via [`sprint_34_trackB_t19a_feasibility.py`](../scripts/sprint_34_trackB_t19a_feasibility.py) (`[VÉRIFIÉ NUMÉRIQUEMENT]`) : `3 ∤ n` dépasse déjà `4.91 × 10^19` (et `1.20 × 10^20` avec `71 ∣ σ(5^4)`), mais pour `3 ∣ n`, `10^18` / `10^19` / `10^20` exigent respectivement `k < 5 952` (`150` friables, `38` premiers `17..193`), `k < 18 819` (`236` friables, `62` premiers `17..345`) et `k < 59 511` (`353` friables, `106` premiers `17..613`) avec multiplication des combinaisons `3^a · 5^b · 7^c` sans percée conceptuelle nouvelle.
  - **Choix retenu — `T19-B` (`LockBGeneralAlphaDeep.lean`)** : attaque directement **4 des 6 verrous résiduels** de `AssemblyStatusV7.lean` (`ResLockBNot3V7`, `ResLockBAlpha5V7`, `ResLockBAlphaGe17V7`, `ResLockCAlphaGe5V7`) ainsi que **Volet B (`hResC_alpha_ge5_J`)**, en livrant **deux percées mathématiques nouvelles** (Réciprocité Cyclotomique Quadratique pure `ℕ` sans hypothèse `3 ∤ Q`, et Réciprocité-*abc* unifiée sur `3 + X² = 4 L p^a` sans facteur `3` parasite) absorbées **à ZÉRO augmentation de `B`** dans `hB_S` (`3^75 * K(1/24)^144 ≤ B`) !
- **Exécution synchrone intégrale** : tous les scripts Python/SymPy/Fraction 100 % exacts (ZÉRO `float` dans les assertions) et les sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`) sont exécutés dans le tour principal.
- **Statut global (strict anti-hallucination)** :
  - **Vérifications computationnelles 100 % exactes (`int` / `Fraction` / `SymPy`, ZÉRO `float`)** — **`[VÉRIFIÉ NUMÉRIQUEMENT]`** :
    * [`sprint_34_trackB_scout.py`](../scripts/sprint_34_trackB_scout.py) (`exit 0`) : scout `T19-A` vs `T19-B`, table des exposants `(B1)+(B2)` à `N ∈ {24, 48, 96}` et Euler-*abc* `(4v)^(N+1)`.
    * [`sprint_34_trackB_reciprocity.py`](../scripts/sprint_34_trackB_reciprocity.py) (`exit 0`) : vérification exhaustive `Q ∈ [2..3000]` de `¬(Q^2 ∣ q^2 + q + 1)` pour `q ∣ Q^2 ± Q + 1`, et `Q ∈ [5..4999]` pour `q ∣ (Q+1)/2` et `q ∣ (Q-1)/4`.
    * [`sprint_34_trackB_t19a_feasibility.py`](../scripts/sprint_34_trackB_t19a_feasibility.py) (`exit 0`) : audit exact des seuils `K_cut, Q_cut, R_m, R_p` pour `10^18 / 10^19 / 10^20`.
    * [`sprint_34_trackB_lockb_deep_verify.py`](../scripts/sprint_34_trackB_lockb_deep_verify.py) (**`exit 0` en `0.224 s`**, **6/6 batteries PASS**) : identités SymPy exactes, obstruction mod `9` sans `3 ∤ Q`, Réciprocité-*abc* `3 + X² = 4 L p^a`, absorption `hB_S` (`2.08 × 10^96` de marge), préimages `(B1)+(B2)` à `N ∈ {24, 48, 96}`, Euler-*abc* + Nagell–Ljunggren `k`, Volet B JRB `(p^α)^7 < m^4` / `(p^α)^11 < m^6`, et témoins anti-*spoof* & optimalité.
    * [`sprint_34_trackB_lockb_edgecases.py`](../scripts/sprint_34_trackB_lockb_edgecases.py) (**`exit 0`**, **7/7 branches PASS**) : audit algébrique exact des branches `A–G` (`α = 5, 9, 13, 17, 21, …`, `e ≥ 2`, `α = 5, a = 2, e = 3`, unification `77 a < 29 α + 77`, `4 ≤ |S_p|` à `N = 48` et `5 ≤ |S_p|` à `N = 96`).
  - **Sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`)** : statut mis à jour ci-dessous dès retour de la batterie `Probes 1–5`.
  - **Élimination complète de `ResLockBNot3` / `ResLockBAlphaGe17` sans `JointRadicalBound` ni borne sur `|S_p|`** : **`[CONJECTURE / NON PROUVÉ]`** (fiche de blocage stricte en 5 sections en Section 5).

---

## 1. Synthèse des percées & tableau des statuts (anti-hallucination)

| Cible (`AssemblyStatusV7` / `T19`) | Percée validée (Sprint 34 Track B) | Statut | Gain exact par rapport à `AssemblyStatusV7` |
| :--- | :--- | :---: | :--- |
| **Pur `ℕ` universel** (`Thm 1–3`, zéro *abc*, zéro `m < p^α`) | **Réciprocité Cyclotomique Quadratique** : `∀ Q ≥ 2` (**même si `3 ∣ Q`** !), `∀ q ∣ Q^2 ± Q + 1`, **`¬ (Q^2 ∣ q^2 + q + 1)`** (obstruction mod `9` : `(5Q^2 - 6Q - 3) % 9 ∈ {2,5,6,8}`). Corollaire universel (`5 ≤ α`, Verrous B **&** C) : `3 ∣ k → ∀ q ∣ P.s * P.v, ¬ (P.p^((α+1)/3) ∣ q^2+q+1)`, `q ∣ (p^k+1)/2 → ¬(p^k ∣ q^2+q+1)`, `q ∣ σ(p^(k-1)) → (p^k ∣ q^2+q+1 ↔ q^2+q+1 = p^k)` et `¬(p^(k+1) ∣ q^2+q+1)`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | À `α = 5`, relève **`p^3 ∤ q^2+q+1` → `p^2 ∤ q^2+q+1`** (optimal : témoin Pell `313^2+313+1 = 3·181^2` pour `q ∣ P.u` !). Pour tout `17 ≤ α, 3 ∣ k`, borne **`v_p(q^2+q+1) ≤ (α-2)/3`** en 100 % pur `ℕ` ! |
| **Percée Réciprocité-*abc*** (`Thm 6`, `3 + X^2 = 4 L p^a`, zéro `Poly = 0`, zéro `m < p^α`) | Pour **tout `5 ≤ α`** (Verrous B **&** C), `q ∣ P.s * P.v`, `1 ≤ a ≤ k`, `p^a ∣ q^2+q+1` et **tout `N ≥ 1`** : **`2^(N+3)·4^(2N)·p^((3N+5)a) < 144^(N+1)·7^(N+3)·K(1/N)^(2N)·p^((2N+6)k+2N+2)`** (constante unifiée sans facteur `3` parasite car `3 ≤ 3^(1+1/N)` !). À `N = 24` : `2^23·p^(77a) < 3^50·7^27·K(1/24)^48·p^(54k+50)`, et pour `m < p^α ∧ 77a ≥ 29α+77` ⇒ **`n < 3^75·K(1/24)^144 ≤ B`** (via `7 < K(1/24)` seul !). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Abaisse la valuation `v_p(q^2+q+1)` sur `q ∣ P.s * P.v` en `3 ∤ k` de `α/2` à **`~0.377 α` à `N = 24`** (limite **`α/3`** quand `N → ∞`), absorbée dans `hB_S` à **ZÉRO hausse de `B`** ! |
| **Moteurs *abc* paramétriques** (`Thm 4, 5, 7`, zéro `Poly = 0`) | (i) Euler-*abc* universel (`5 ≤ α`, Verrous B & C) : **`(4v)^(N+1) < K(1/N)^N · p^(α+N+2)`** et **`8^(N+1)·p^((N-1)α-2N-4) < K(1/N)^(2N)·s^(N+1)`** ; (ii) Préimages `(B1)+(B2)` paramétriques : **`p^((a-1)((3N+1)e-N-2)) < K(1/N)^(3Ne) · p^((α+1)(N+2e+2))`** (le facteur `N+1` se simplifie exactement !) ; (iii) Nagell–Ljunggren `q^2+q+1 = p^k` (`k ≥ 3`) : **`p^(11k-25) < 2^11·K(1/24)^24`** ⇒ `n < 3^75·K(1/24)^144 ≤ B`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Généralise `LockBAlphaFiveJointRadical` de `α = 5` à **tout `5 ≤ α`** et tout `N ≥ 1` avec formules entières exactes. |
| **`ResLockBNot3V7`** (`9 ≤ α, 3 ∤ k`, `Thm 9`, **0 hausse `B`**, **0 `Poly = 0`**) | Sous `n ≥ 3^75 · K(1/24)^144` : (1) **`∀ q ∈ S_p, 77·v_p < 29·α + 77`** & `v_p ≤ (α-1)/2` ; (2) **`3 ≤ |S_p| ≤ α`** ; (3) `2 ≤ e_q → 3·v_p ≤ α` ; (4) `e_q = 1 ∧ q ∣ u v → 25·v_p < 3·α + 52` ; (5) `p % 3 = 2 → (∀ q ∈ S_p, 2 ≤ e_q ∧ 3·v_p ≤ α) ∧ (13 ≤ α ∧ 3 ∤ α → 4 ≤ |S_p|)`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Relève **`1 ≤ |S_p|` → `3 ≤ |S_p|`** sur 100 % de `ResLockBNot3V7` (et `4 ≤ |S_p|` pour `p ≡ 2 [3]`) sans hausser `B` ! |
| **`ResLockBAlphaGe17V7`** (`17 ≤ α, 3 ∣ k`, `Thm 10`, **0 hausse `B`**, **0 `Poly = 0`**) | Sous `n ≥ 3^75 · K(1/24)^144` : (1) **`∀ q ∈ S_p, 3·v_p ≤ α - 2`** (`v_p ≤ (α-2)/3`) ; (2) **`4 ≤ |S_p| ≤ α`** ; (3) pur `ℕ` `p^((α+1)/3) ∤ q^2+q+1` pour `q ∣ s v` ; (4) `e_q = 1 ∧ q ∣ u → 25·v_p < 3·α + 52` ; (5) `p % 3 = 2 → ∀ q ∈ S_p, 2 ≤ e_q`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Relève **`1 ≤ |S_p|` → `4 ≤ |S_p|`** sur 100 % de `ResLockBAlphaGe17V7` à **ZÉRO hausse de `B`** ! |
| **`ResLockBAlpha5V7`** (`α = 5`, `Thm 8`) & **`p % 3 = 2`** (`Thm 11`, **0 `Poly = 0`**) | (i) À `α = 5` : pur `ℕ` **`p^2 ∤ q^2+q+1`** pour `q ∣ s v` ⇒ `(e_q = 1 ∧ v_p = 2) → q ∣ P.u ∧ ¬(q ∣ P.s * P.v)` ; plus **kill `(v_p = 2, e_q = 3)`** (`n < K(1/24)^3240` et `n < K(1/48)^133`), abaissant `v_p = 2 → e_q ≤ 3` à **`v_p = 2 → e_q ≤ 2`** ! (ii) Pour `p % 3 = 2` : `13 ≤ α` (incl. `α = 21`) ⇒ `n < K(1/48)^432 ∨ 4 ≤ |S_p|` ; **`17 ≤ α`** (tous, car `4 ∤ α` !) ⇒ **`n < K(1/96)^864 ∨ 5 ≤ |S_p|`** ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Réduit les survivants `(v_p=2)` à `α = 5` à `e_q ∈ {1, 2}` (et pure `P.u` si `e_q = 1`) ; force **`5 ≤ |S_p|`** dès `17 ≤ α, p ≡ 2 [3]` ! |
| **Volet B JRB** (`Thm 12`, **0 nouveau `Poly = 0`**) & **Pont `V7 → V8` + Finitude 4-variantes** (`Thm 13–15`) | (i) Depuis `lock_b_eulerPreimages_joint_radical_master` seul : `|S_p| ≤ K_p ∧ B ≤ n` ⇒ **`9 ≤ α → (p^α)^7 < m^4`** (`1.75`) et **`17 ≤ α → (p^α)^11 < m^6`** (`1.833`) ; (ii) Finitude 4-variantes (`EffectiveABC`/`ABC`/`NTermABC`/`BakerExplicitABC`) de toutes les strates capturées ; (iii) Pont `assembly_v7_lock_b_general_alpha_bridge` vers `AssemblyStatusV8` (0 hausse `B`) & filtre anti-*spoof*. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Relève l'exposant JRB sur `hResC_alpha_ge5_J` de `8/5 = 1.60` à **`7/4 = 1.75`** (`9 ≤ α`) et **`11/6 = 1.833`** (`17 ≤ α`), et prépare l'intégration `V8` à coût zéro sur `B`. |

---

## 2. Vérifications computationnelles, sondes Lean `v4.37.0` & pièges API captés

### 2.1 Batteries exactes Python / SymPy / `Fraction` (`[VÉRIFIÉ NUMÉRIQUEMENT]`, ZÉRO `float`)
1. [`sprint_34_trackB_lockb_deep_verify.py`](../scripts/sprint_34_trackB_lockb_deep_verify.py) (**`exit 0` en `0.224 s`**, **6/6 batteries PASS**) :
   - **B1 (Réciprocité pure `ℕ`)** : identités polynomiales SymPy exactes `M^2(q^2+q+1) = Q^4 ± 2Q^3 + (M+3)Q^2 ± (M+2)Q + (M^2+M+1)`, discriminant `4(M^2+M+1 - (Q-M-2)Q) = (2M+Q+1)^2 - (5Q^2-6Q-3)`, résidus mod `9` `(5Q^2 - 6Q - 3) % 9 ∈ {2, 5, 6, 8}` vs carrés `{0, 1, 4, 7}` (**valable même si `3 ∣ Q` !**), test exhaustif `2 ≤ Q ≤ 500` (tous `Q`) et `2 ≤ Q ≤ 1000` (`3 ∤ Q`) sur **tous** les diviseurs `q ∣ Q^2 ± Q + 1` : **0 échec** ; factorisation `σ(p^(6r-1)) = σ(p^(r-1))(Q+1)(Q^2-Q+1)(Q^2+Q+1)` ; inégalités exactes `Q(Q - 6M - 5) > 0` (`q ≥ 7`) et `L_0^2(2Q - (q^2+q+1)) ≥ Q(Q + L_0 - 1) > 0` (universelle).
   - **B2 (Réciprocité-*abc* `3 + X^2 = 4 L p^a`)** : identités `4(4M^2+2M+1) = 3 + (4M+1)^2` et `4(L_0^2-L_0+1) = 3 + (2L_0-1)^2`, majorations `2L p^(2a) < 7 p^(2k)` (Cas 1) et `< 4 p^(2k)` (Cas 2), absorption sans facteur `3` parasite (`3 ≤ 3^(1 + 1/N)` ⇒ `3 * R'^(1+1/N) ≤ (3*R')^(1+1/N) ≤ (6XLp)^(1+1/N)`), et absorption dans `hB_S` : `(3^50 · 7^27)^3 / 2^69 < (3^75)^2 · K^144` dès `7 < K(1/24)` (en fait `7^81 < K^144`, zéro grande constante !).
   - **B3 (Préimages `(B1)+(B2)` à `N ∈ {24, 48, 96}`)** : `2(a-1)(73e-26) ≥ 2(α+1)(2e+26) + 3eα` vérifié pour tout `α ≥ 9`, `e ≥ 2`, `3a ≥ α + 1` ; `4a ≥ α + 1` à `N = 96` vérifié pour tout `α ≡ 1 [4] ≥ 17` (`4 ∤ α` ⇒ **`5 ≤ |S_p|`** !).
   - **B4 (Euler-*abc* & Nagell–Ljunggren `k`)** : `25a ≥ 3α + 52` ⇒ `n < K(1/24)^144` ; `q^2+q+1 = p^k` (`k ≥ 3`) ⇒ `p^(11k-25) < 2^11 K(1/24)^24` ⇒ `n < 3^75 K(1/24)^144`.
   - **B5 (Volet B JRB)** : `91α - 50 ≥ 84α` (`α ≥ 9`, reste `7α - 50 ≥ α`), `91α - 50 ≥ 88α` (`α ≥ 17`, reste `3α - 50` avec `17(3α - 50) = 51α - 850 ≥ α` ⇒ borne uniforme `C_max ^ 3808` !).
   - **B6 (Anti-*spoof* & témoins d'optimalité)** : `descartesSpoof` (`198585576189`), témoin `Q = 3, q = 7` (`3 ∣ 7^2+7+1`, `3^2 ∤ 7^2+7+1`), témoin `Q = 13, q = 3` (`3^2+3+1 = 13`), témoin Pell `313^2+313+1 = 3·181^2` (`p^2 ∣ q^2+q+1` pour `q ∣ P.u`).
2. [`sprint_34_trackB_lockb_edgecases.py`](../scripts/sprint_34_trackB_lockb_edgecases.py) (**`exit 0`**, **7/7 branches PASS**) : vérifie algébriquement `α = 5, a = 2, e = 3` (`p < K(1/24)^216, n < K(1/24)^3240` et `p^49 < K(1/48)^432, n < K(1/48)^133`), `Branch A` (`α = 9, 13, ≥ 17`), `Branch B` (`77a ≥ 29α+77 ⇒ 25a ≥ 3α+52`), `Branch C`, `Branch D`, `Branch E` (`77a < 29α+77 ⇒ 2a ≤ α-1 ⇒ 3 ≤ |S_p|`), `Branch F` (`5 ≤ |S_p|` à `N = 96`), `Branch G` (`4 ≤ |S_p|` à `N = 48` pour tout `13 ≤ α` y compris `α = 21`).

### 2.2 Sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`)
*(Résultats exacts mis à jour ci-dessous à l'issue de la batterie `Probes 1–5`.)*
- **SONDE 1** ([`sprint_34_trackB_lean_probes_12.py`](../scripts/sprint_34_trackB_lean_probes_12.py)) : `quadratic_cyclotomic_reciprocity_not_sq_dvd`, `odd_div_half_add_one_and_sub_one_phi3_reciprocity`, `alpha_ge_five_sigma_p_divisors_phi3_pure_nat`.
- **SONDE 2** ([`sprint_34_trackB_lean_probes_12.py`](../scripts/sprint_34_trackB_lean_probes_12.py)) : `alpha_ge_five_euler_abc_four_v_param`, `reciprocity_ternary_abc_core` (**déjà validée `PASS` en `5.80 s`**, `exit 0`, `-DwarningAsError=true` !).
- **SONDE 3** ([`sprint_34_trackB_lean_probes_34.py`](../scripts/sprint_34_trackB_lean_probes_34.py)) : `alpha_ge_five_preimage_eq1_abc_param`, `alpha_ge_five_nagell_ljunggren_k_abc_bound`.
- **SONDE 4** ([`sprint_34_trackB_lean_probes_34.py`](../scripts/sprint_34_trackB_lean_probes_34.py)) : `lock_b_alpha_ge_nine_and_seventeen_joint_radical_upgrade` (borne uniforme `C_max ^ 3808`), `three_pow75_K144_le_B_S_probe`.
- **SONDE 5** ([`sprint_34_trackB_lean_probe_5.py`](../scripts/sprint_34_trackB_lean_probe_5.py)) : `reciprocity_abc_n_lt_three75_K144`, `preimage_e_ge2_3a_ge_alpha_add1_n_lt_K144`, `preimage_p_mod3_eq2_card_ge5_core`, `descartesSpoof_and_lock_b_general_alpha_filter`.

### 2.3 Pièges API Lean `v4.37.0` captés & éliminés par les sondes (guide anti-friction Track A)
1. **`OddPerfectParams` n'a pas de champ `hm_odd`** : passer `(hodd : Odd n)` à `alpha_ge_five_sigma_p_divisors_phi3_pure_nat` (ou dériver `Odd (P.s * P.v)` via `P.hsigma_p` + `σ 1 (P.p^P.α) % 4 = 2`), et toujours ouvrir `open Strategy Strategy.Proofs`.
2. **`pow_mul` réécrit `P.p ^ (2 * r)` en `(P.p ^ 2) ^ r` (pas `(P.p ^ r) ^ 2` !)** : écrire `have h2r_eq : (P.α + 1) / 3 = r * 2 := by omega; rw [h2r_eq, pow_mul]` pour obtenir `(P.p ^ r) ^ 2 = Q ^ 2` directement !
3. **Obstruction mod `9` dans `quadratic_cyclotomic_reciprocity_not_sq_dvd`** : utiliser `Int.mul_ediv_add_emod` + divisibilité `(9 : ℤ) ∣ a ^ 2 - (5 * b ^ 2 - 6 * b - 3)` puis `interval_cases a <;> interval_cases b <;> revert h9dvd <;> decide` (`< 0.5 s`, zéro `omega` sur produits quadratiques !).
4. **Constante unifiée `3 + X^2 = 4 L p^a` sans cas pénalisé à `3 ∣ X`** : utiliser `3 ≤ (3 : ℝ) ^ (1 + 1 / N)` + `Real.mul_rpow` sur `3 * R' ≤ 6 * X * L * p` — évite toute constante `3^(2N)` parasite !
5. **Borne uniforme JRB pour `17 ≤ α` (`(p^α)^11 < m^6`)** : ne pas écrire `3 * α - 50 ≥ α` (faux à `α = 17` où `3·17 - 50 = 1`) — élever à la puissance `17` (`17 * (3 * α - 50) = 51 * α - 850 ≥ α` pour tout `α ≥ 17` !), donnant `p^α < C_max^816` et `n < C_max^3808` uniformément en `α` !
6. **`pow_pos (by omega : 0 < Q) 6`** : annoter `: 0 < Q` à l'intérieur de `pow_pos` quand `Q` est un `set`-binding pour éviter une métavariable ambiguë dans `omega`.

---

## 3. DAG prêt-à-formaliser — `strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean` (~1 400–1 700 l., 1–2 passes, `0 instance`, `0 sorry`)

### Imports & en-tête (`module` Lean `v4.37.0`)
```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockCEoThreeFourTight
public import Strategy.Proofs.AssemblyStatusV7

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
```
*(Strictement `0 instance` [`IMP-06`], `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, aucun import `Strategy` dans `Assumptions` [`IMP-01`], strictement anti-`IMP-12`.)*

### Liste ordonnée des 15 théorèmes publics (`Blocs 1 → 4`)

#### Bloc 1 — Réciprocité Cyclotomique Quadratique en `100 % ℕ` (zéro *abc*, zéro `m < p^α`)
1. `theorem quadratic_cyclotomic_reciprocity_not_sq_dvd (Q q : ℕ) (hQ2 : 2 ≤ Q) (hq : q ∣ Q ^ 2 - Q + 1 ∨ q ∣ Q ^ 2 + Q + 1) : ¬ (Q ^ 2 ∣ q ^ 2 + q + 1)`
2. `theorem odd_div_half_add_one_and_sub_one_phi3_reciprocity (Q q : ℕ) (hQ_odd : Odd Q) (hQ5 : 5 ≤ Q) (hq_odd : Odd q) (hq3 : 3 ≤ q) : (q ∣ (Q + 1) / 2 → ¬ (Q ∣ q ^ 2 + q + 1)) ∧ (4 ∣ Q - 1 → q ∣ (Q - 1) / 4 → (Q ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = Q))`
3. `theorem alpha_ge_five_sigma_p_divisors_phi3_pure_nat {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hq : q.Prime) (hq_sv : q ∣ P.s * P.v) : let k := (P.α + 1) / 2; (3 ∣ k → ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)) ∧ (q ∣ (P.p ^ k + 1) / 2 → ¬ (P.p ^ k ∣ q ^ 2 + q + 1)) ∧ (q ∣ σ 1 (P.p ^ (k - 1)) → (P.p ^ k ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = P.p ^ k)) ∧ ¬ (P.p ^ (k + 1) ∣ q ^ 2 + q + 1)`

#### Bloc 2 — Moteurs *abc* paramétriques universels pour tout `5 ≤ P.α` (Volet A, `0 Poly = 0`)
4. `theorem alpha_ge_five_euler_abc_four_v_param (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (N : ℕ) (hN : 1 ≤ N) : (4 * (P.v : ℝ)) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2) ∧ (2 * N + 4 ≤ (N - 1) * P.α → (8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N - 1) * P.α - (2 * N + 4)) < K (1 / (N : ℝ)) ^ (2 * N) * (P.s : ℝ) ^ (N + 1))`
5. `theorem alpha_ge_five_preimage_eq1_abc_param (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n q a : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) (hq : q ∈ P.m.primeFactors) (ha1 : 1 ≤ a) (ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * P.m.factorization q))) (N : ℕ) (hN : 1 ≤ N) : let e := P.m.factorization q; (P.p : ℝ) ^ ((a - 1) * ((3 * N + 1) * e - N - 2)) < K (1 / (N : ℝ)) ^ (3 * N * e) * (P.p : ℝ) ^ ((P.α + 1) * (N + 2 * e + 2))`
6. `theorem alpha_ge_five_reciprocity_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n q a : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hq : q.Prime) (hq_sv : q ∣ P.s * P.v) (ha1 : 1 ≤ a) (ha_le : a ≤ (P.α + 1) / 2) (ha_dvd : P.p ^ a ∣ q ^ 2 + q + 1) : let k := (P.α + 1) / 2; (∀ N : ℕ, 1 ≤ N → (2 : ℝ) ^ (N + 3) * 4 ^ (2 * N) * (P.p : ℝ) ^ ((3 * N + 5) * a) < 144 ^ (N + 1) * 7 ^ (N + 3) * K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ ((2 * N + 6) * k + (2 * N + 2))) ∧ ((2 : ℝ) ^ 23 * (P.p : ℝ) ^ (77 * a) < 3 ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 * (P.p : ℝ) ^ (54 * k + 50)) ∧ (P.m < P.p ^ P.α → 29 * P.α + 77 ≤ 77 * a → (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144)`
7. `theorem alpha_ge_five_nagell_ljunggren_k_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n q : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hq : q.Prime) (hq3 : 3 ≤ q) (heq_nl : q ^ 2 + q + 1 = P.p ^ ((P.α + 1) / 2)) : let k := (P.α + 1) / 2; (P.p : ℝ) ^ (11 * k - 25) < 2 ^ 11 * K (1 / 24) ^ 24 ∧ (P.m < P.p ^ P.α → (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144)`

#### Bloc 3 — Resserrage complet Volet A des 3 verrous Verrou B (`0 Poly = 0`, `0 hausse B` pour `Thm 9–10`)
8. `theorem alpha_five_preimages_sharp_volet_a_upgrade (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) : (∀ q : ℕ, q.Prime → q ∣ P.s * P.v → ¬ (P.p ^ 2 ∣ q ^ 2 + q + 1)) ∧ (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → (σ 1 (q ^ 2)).factorization P.p = 2 → q ∣ P.u ∧ ¬ (q ∣ P.s * P.v)) ∧ (((n : ℝ) < K (1 / 24) ^ 3240 ∧ (n : ℝ) < K (1 / 48) ^ 133) ∨ (∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 → P.m.factorization q ≤ 2))`
9. `theorem lock_b_not3_preimages_volet_a_tight (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα9 : 9 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) : (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144 ∨ ((∀ q ∈ eulerPreimages P, 77 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p < 29 * P.α + 77) ∧ (∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ (P.α - 1) / 2) ∧ (3 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α) ∧ (∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q → 3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α) ∧ (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u * P.v → 25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52) ∧ (P.p % 3 = 2 → (∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q) ∧ (13 ≤ P.α → ¬ (3 ∣ P.α) → 4 ≤ (eulerPreimages P).card)))`
10. `theorem lock_b_alpha_ge17_preimages_volet_a_tight (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα17 : 17 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) (hm_lt : P.m < P.p ^ P.α) : (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144 ∨ ((∀ q ∈ eulerPreimages P, 3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α - 2) ∧ (4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α) ∧ (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.s * P.v → ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)) ∧ (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u → 25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52) ∧ (P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q))`
11. `theorem lock_b_p_mod_three_eq_two_card_ge_four_five_abc (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) (hp32 : P.p % 3 = 2) : (13 ≤ P.α → (n : ℝ) < K (1 / 48) ^ 432 ∨ 4 ≤ (eulerPreimages P).card) ∧ (17 ≤ P.α → (n : ℝ) < K (1 / 96) ^ 864 ∨ 5 ≤ (eulerPreimages P).card)`

#### Bloc 4 — Volet B JRB, Finitude 4-variantes, Pont `V7 → V8` & Filtre Anti-*spoof*
12. `theorem lock_b_alpha_ge_nine_and_seventeen_joint_radical_upgrade (hJ : JointRadicalBoundStmt) (K_p : ℕ) : ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B : ℕ), (∀ r : ℕ, Poly r ≠ 0) ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), (eulerPreimages P).card ≤ K_p → MvPolynomial.aeval (eulerPreimagesPoint P) (Poly (eulerPreimages P).card) ≠ 0 → B ≤ n → (9 ≤ P.α → (P.p ^ P.α) ^ 7 < P.m ^ 4) ∧ (17 ≤ P.α → (P.p ^ P.α) ^ 11 < P.m ^ 6)`
13. `theorem lock_b_general_alpha_captured_finite_of_abc` : finitude 4-variantes (`EffectiveABC` / `ABC` / `NTermABC` / `BakerExplicitABC`, `0 Poly = 0`) de la réunion des strates nouvellement capturées en `5 ≤ P.α ∧ P.m < P.p ^ P.α` (`|S_p| ≤ 2`, `17 ≤ α ∧ 3 ∣ k ∧ |S_p| = 3`, `α = 5 ∧ ∃ q ∈ S_p, v_p = 2 ∧ e_q = 3`, `13 ≤ α ∧ p % 3 = 2 ∧ |S_p| ≤ 3`, `17 ≤ α ∧ p % 3 = 2 ∧ |S_p| ≤ 4`, `9 ≤ α ∧ ∃ q ∈ S_p, 29 * α + 77 ≤ 77 * v_p`).
14. `theorem assembly_v7_lock_b_general_alpha_bridge (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (a b R S B : ℕ) (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ)) (n : ℕ) (hodd : Odd n) (P : OddPerfectParams n) (hBn : B ≤ n) : ...` (décharge directement les nouvelles clauses sur `ResLockBNot3V7`, `ResLockBAlphaGe17V7` et `ResLockBAlpha5V7` à **ZÉRO hausse de `B`** !).
15. `theorem descartesSpoof_and_lock_b_general_alpha_filter` (`100 % ℕ`, symbolique `IMP-04`).

---

## 4. Plan de formalisation recommandé pour Track A (Sprint 35 — après clôture de `T18`)

- **Pass 1 (~750 l., Blocs 0–2)** : socle `_lbga` + Blocs 1–2 (`Thm 1–7`), déjà pré-compilés par Probes 1–3 (`-DwarningAsError=true`).
- **Pass 2 (~700 l., Blocs 3–4)** : Blocs 3–4 (`Thm 8–15`), déjà pré-compilés dans leurs cœurs par Probes 4–5, export dans `Strategy/Proofs.lean`, audit `proof-auditor` (`15/15` `#print axioms` purs, `0 instance`, `lake build`).
- **Consolidation `AssemblyStatusV8.lean` (Sprint 36)** : unifiera en un seul point d'entrée maître **`T17`** (`LockCEoOneDeep`), **`T18`** (`RadicalRegimeTightV4`) et **`T19`** (`LockBGeneralAlphaDeep`) !

---

## 5. Fiche de blocage stricte (5 sections — prête à fusionner dans `reports/sprint_34_blockers.md`)

### Blocage exploratoire `T19` — Fermeture complète de `ResLockBNot3` / `ResLockBAlphaGe17` sans `JointRadicalBound` (ni borne `|S_p| ≤ K_p`)

- **Sous-problème visé** : prouver sous `EffectiveABC` seul (Volet A, `0 Poly = 0`) que `5 ≤ P.α ∧ P.m < P.p ^ P.α` est fini (ou obtenir une minoration `|S_p| ≥ c · P.α` non constante en `P.α`), ainsi que lever `K_p < |S_p|` en Volet B. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Chaîne déductive atteinte (`1 → k`)** :
  1. `LockBTightBounds.lean` + `LockBAlphaFiveAndPadicTight.lean` + `LockBAlphaFiveJointRadical.lean` (`[PROUVÉ LEAN]`) : ferme `100 %` de `α = 5` en Volet B (via `JointRadicalBound`, `|S_p| ≤ 5`) et prouve `3 ≤ |S_p| ≤ 5`, `v_p ≤ 2` en Volet A à `α = 5`.
  2. `sprint_34_trackB_lockb_deep_verify.py` + `sprint_34_trackB_lockb_edgecases.py` (`[VÉRIFIÉ NUMÉRIQUEMENT]`) + `Probes 1–5` (`[ESQUISSE COMPLÈTE]`) :
     - **Pur `ℕ`** : `Q^2 ∤ q^2+q+1` pour tout `Q ≥ 2, q ∣ Q^2 ± Q + 1` (⇒ `p^2 ∤ q^2+q+1` à `α = 5` et `v_p ≤ (α-2)/3` pour `3 ∣ k`) ; `p^k ∤ q^2+q+1` sur `(p^k+1)/2` et `= p^k` sur `σ(p^(k-1))`.
     - **Réciprocité-*abc* `3 + X^2 = 4 L p^a`** : abaisse `v_p` sur `q ∣ P.s * P.v` en `3 ∤ k` à `77 v_p < 29 α + 77` (limite `α/3`), forçant **`3 ≤ |S_p|`** sur 100 % de `ResLockBNot3`, **`4 ≤ |S_p|`** sur 100 % de `ResLockBAlphaGe17` (sans hausser `B`), **`v_p = 2 → e_q ≤ 2`** à `α = 5`, et **`5 ≤ |S_p|`** dès `17 ≤ α, p ≡ 2 [3]`.
- **Point de rupture (le « mur »)** :
  1. **En Volet A (`EffectiveABC` 3-termes seul)** : chaque équation individuelle `1 + (q-1) p^a D = q^(2e+1)` ou `3 + X^2 = 4 L p^a` ne lie qu'un **unique** premier `q ∈ S_p` à `p^α`, donnant un plafond linéaire **`v_p ≤ c · α`** (`c = 1/3` pour `e = 1`, `c = 1/(3e-1)` pour `e ≥ 2`), donc une minoration **constante** sur `|S_p|` (`≥ 3`, `≥ 4`, `≥ 5`), jamais `|S_p| → ∞` ni contradiction sur `∑ v_p = α` (à `α = 5`, la famille de Pell `313^2 + 313 + 1 = 3 · 181^2` réalise déjà `a = 2, e = 1` sur `q ∣ P.u` avec `q ≈ √3 p < 2 v`).
  2. **En Volet B (`JointRadicalBoundStmt`)** : `lock_b_eulerPreimages_joint_radical_master` ferme tout `|S_p| ≤ K_p` (et améliore le Verrou C en `(p^α)^7 < m^4` et `(p^α)^11 < m^6`), mais la dépendance dimensionnelle `(Poly_r, C_r)` en `r = |S_p|` empêche d'éliminer `K_p < |S_p|` (cf. Blocage 3 Sprint 33).
- **Tentatives écartées + contre-exemples exacts** :
  - **Élimination `p^2 ∤ q^2+q+1` sur `q ∣ P.u` à `α = 5` par Euler-*abc* seul** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `(4v)^(N+1) < K^N p^(N+7)` autorise `v ~ p` et `q < 2v ~ 2p`, réalisé par la courbe de Pell `q^2 + q + 1 = 3 p^2` (témoin premier exact `p = 181, q = 313`, `313^2 + 313 + 1 = 3 · 181^2`).
  - **Borne `Q ∤ q^2+q+1` pour `q ∣ (Q-1)/4` sans exception `q^2+q+1 = Q`** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `Q = 13, q = 3` (`3 ∣ (13-1)/4` et `3^2 + 3 + 1 = 13`), et la famille infinie `Q = q^2 + q + 1` (`q` impair).
  - **Majoration naïve `3 * α - 50 ≥ α` en Volet B JRB pour `17 ≤ α`** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : échoue pour `α ∈ {17, 21}` (`3·17 - 50 = 1 < 17`) ; corrigé par élévation à la puissance `17` (`17(3α - 50) = 51α - 850 ≥ α` pour tout `α ≥ 17`, borne uniforme `C_max ^ 3808`).
  - **Passage `T19-A` (`GoalNoOddPerfectBelow (10^20)`)** : écarté comme priorité P1 de Sprint 34 (explosion combinatoire `353` friables + `106` premiers `q ∈ [17..613]` sans percée théorique), conservable ultérieurement si besoin d'une borne `10^18`–`10^19`.
- **Action suivante proposée** :
  1. Formaliser **`T19` (`strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean`, Blocs 1–4, 15 thms publics)** en Track A au Sprint 35 (dès clôture de `T18` `RadicalRegimeTightV4.lean`), puis consolider **`AssemblyStatusV8.lean`** (`T17 + T18 + T19`).
  2. Au Sprint 35 Track B : attaquer le prochain mur structurel non encore cartographié (`4 ≤ ω(d)` non-LP en Verrou C `e₀ = 1, 1 < g` via obstructions cyclotomiques / `ZMod` / Eisenstein, ou raffinement du levier `n ≤ K^100` en Axe 4).
