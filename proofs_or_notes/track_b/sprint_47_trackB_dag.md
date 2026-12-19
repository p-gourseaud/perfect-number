# DAG Track B — Sprint 47 (Cycle 73) : Clôture `100 %` de `e₀ = 4, q₀ = q_max`, Clôture `100 %` de `e₀ = 3, q₀ = q_max, e₂ ≥ 3` & Secteur 2 (`T28a` + `T28b`, coût NUL sur `AssemblyStatusV10`)

- **Horodatage** : `2026-12-19T05:56+01:00`
- **Piste ciblée (`state/backlog.md`)** : **`T28`** — première piste `todo` marquée Track B (distincte de **`T27`** active sur Track A), scindée en **2 modules atomiques `≤ 1 350` l.** (garantie anti-`IMP-11` zéro rollback) :
  - **`T28a`** : `strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean` (`~1 050` l., `0 instance` [`IMP-06`], `0 Poly = 0`)
  - **`T28b`** : `strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean` (`~1 350` l., `0 instance` [`IMP-06`], `0 Poly = 0`)
- **Isolation absolue respectée** : **zéro** fichier `.lean`, `PROGRESS.md`, `state/backlog.md` ou `.lake/` modifié ; **zéro** `lake build` exécuté. Uniquement des scripts Python exacts (`0 float`) et des sondes Lean `v4.37.0` lecture seule (`lake env lean -DwarningAsError=true --stdin`) dans `proofs_or_notes/scripts/sprint_47_trackB_*.py` et ce DAG.

---

## 0. Synthèse des percées mathématiques du Sprint 47 (coût NUL sur `R` et `B` dans `AssemblyStatusV10`)

Toutes les bornes de `T28a + T28b` tiennent sous l'enveloppe **`hR_v10 := max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R`** **déjà présente** dans [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean#L472) (**coût NUL sur `R` et `B`**, **zéro `Poly = 0`**, sous `EffectiveABCConjectureStmt K` seul).

### 1. Percée `T28a` — Clôture `100 %` de `e₀ = 4, q₀ = q_max` (`[PROUVÉ LEAN — SONDE PASS]`)
- **Master `c ≥ 2` Theorem (`master_sigma_max_val_ge_two_abc`, `[PROUVÉ LEAN — SONDE PASS]`)** : pour `q, r, M` premiers, `3 ≤ q`, `q < M`, `r < M`, `1 ≤ e`, `2 ≤ c`, `σ(q^(2e)) = r^b M^c` :
  > `(q * r * M : ℝ) < 9 ^ 21 * max (K (1/24)) 1 ^ 29  ∧  (q * r * M : ℝ) < max (K (1/96)) 1 ^ 17`
- **Miracle Produit Universel `100 % ℕ` (`omega_three_q0_max_universal_product_miracle_pure_nat`, `[PROUVÉ LEAN — SONDE PASS]`)** : pour `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`), **TOUT `e₀ ≥ 1`** et **TOUT `g ≥ 1`** :
  - `g = q₁^{g₁} q₂^{g₂}`, `σ(q₁^(2e₁)) = q₂^{a₂} q₀^{a₀}`, `σ(q₂^(2e₂)) = q₁^{b₁} q₀^{b₀}`, `g₁ + b₁ ≤ 2 e₁`, `g₂ + a₂ ≤ 2 e₂`,
  - **`1 ≤ a₀ + b₀`** (pure `ℕ` !), **`g * q₁^{2e₁ - g₁ - b₁} * q₂^{2e₂ - g₂ - a₂} < q₀^{a₀ + b₀}`**,
  - si `a₀ + b₀ ≤ 2` : **`g < q₀ ^ 2`** ET **`q₀ ∣ P.v → g = q₀ ^ 2 - q₀ - 1`** *(énoncé corrigé après falsification du Sprint 46 !)*.
- **Clôture `100 %` de `e₀ = 4, q₀ = q_max` (`alpha_one_omega_three_q0_max_e0_four_complete_abc`, `[PROUVÉ LEAN — SONDE PASS]`)** :
  - Si `2 ≤ a₀ ∨ 2 ≤ b₀` → `Master c ≥ 2` donne `rad(P.index) < 9^21 M₀^29` ;
  - Sinon `a₀ + b₀ ≤ 2`, donc **`g < q₀ ^ 2`**. Par `alpha_one_e0_four_cyclotomic_dichotomy` :
    - Cas A (`P.p ∣ Φ₃(q₀)`) → `alpha_one_e0_four_case_a_parametric_abc` donne `rad(P.index) < M₀^2 < 9^21 M₀^29` ;
    - Cas B (`¬(P.p ∣ Φ₃(q₀))`) → `q₀^2 + q₀ + 1 ∣ g ⇒ q₀^2 + q₀ + 1 ≤ g < q₀^2`, **contradiction immédiate en 3 lignes (ZÉRO sous-cas !)**.
- **Pont `AssemblyStatusV10` (`assembly_v10_e0_four_q0_max_bridge`, `[PROUVÉ LEAN — SONDE PASS]`)** : sur `ResLockCOmegaGe3G1V10` ET `ResLockCOmegaGe3GGt1V10`, `ω(d) = 3 ∧ q₀ = q_max ⇒ P.m.factorization q₀ ≠ 4` (coût NUL sur `R` et `B`).

### 2. Percée majeure `T28b` — Clôture `100 %` de `e₀ = 3, q₀ = q_max, e₂ ≥ 3` (ZÉRO EXCEPTION !) (`[VÉRIFIÉ NUMÉRIQUEMENT]` + socle `[PROUVÉ LEAN — SONDE PASS]`)
Le Sprint 46 avait laissé un dernier tuple survivant **`(e₀ = 3, e₁ = 3, e₂ = 3, a₂ = 1, b₁ = 2)`** (`q₁^2 σ(q₁^6) = q₂ σ(q₂^6)`) et deux marges négatives à `N = 480` (`(e₁ = 5, b₁ = 2, a₂ = 1)` et `(e₁ = 6, b₁ = 3, a₂ = 1)`). **Au Sprint 47, TOUS LES TROIS SONT 100 % FERMÉS :**

1. **Kill pur `ℕ` de `(e₁, e₂) ∈ {(1, 1), (2, 2), (3, 3)}` (`omega_three_q0_max_equal_small_exps_impossible_pure_nat`, `[PROUVÉ LEAN — SONDE PASS]`)** :
   - Tue **en `100 % ℕ` (zéro *abc*)** le tuple `(3, 3, a₂ = 1, b₁ = 2)` (et tous `(e, e)` pour `e ∈ {1, 2, 3}`, tout `a₂ ≥ 0, b₁ ≥ 0, e₀ ≥ 1`) !
   - **Preuve (`e = 3`)** : si `b₁ = 0`, `σ(q₁^6) < σ(q₂^6) = q₀ ≤ q₂^{a₂} q₀`, absurde. Si `b₁ ≥ 1`, `q₁ ∣ Φ₇(q₂) ⇒ q₁ = 7 ∨ q₁ ≡ 1 [7]`.
     - Si `q₁ = 7` : `not_49_dvd_phi7_pure_nat` (`49 ∤ Φ₇(x)`) force `b₁ = 1`, tandis que `σ(7^6) = 29 · 4733 ⇒ q₀ ≤ 4733`, d'où `11^6 ≤ q₂^6 < σ(q₂^6) = 7 q₀ ≤ 33 131`, absurde !
     - Si `q₁ ≡ 1 [7]` : `7 < q₁ < q₂ < q₀` et `7 ∣ Φ₇(q₁) = q₂^{a₂} q₀ ⇒ 7 ∈ {q₂, q₀}`, absurde !
2. **Fermeture `N = 480` de `(e₁ = 5, b₁ = 2, a₂ = 1)` et `(e₁ = 6, b₁ = 3, a₂ = 1)` par dichotomie `omega` d'une ligne (`omega_dichotomy_e1_five_six_pure_nat` + `e0_three_eq1_exact_n_abc` + `e0_three_eq2_G1_exact_n_abc`, `[PROUVÉ LEAN — SONDE PASS]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`)** :
   - Pour `g = 1` : déjà fermé par `alpha_one_omega_three_e0_three_g1_complete_abc` (`< M₉₆^169`).
   - Pour `q₀ ∣ g + 1` (`G = q₀` ou `g = q₀^2 - q₀ - 1`) : moteur unifié `e0_three_q0_dvd_g_add_one_n96_abc` (`q₀^175 < 4^97 M₉₆^288 (q₁ q₂)^291`) donne `rad(d) < M₉₆^15 ≤ M₉₆^169` !
   - Pour `¬(q₀ ∣ g + 1)` (`G = 1`) :
     - `(e₁ = 5, b₁ = 2, a₂ = 1)` (`g₁ ≤ 8, g₂ ≤ 5`) : **`7 g₁ + 12 g₂ ≤ 76 ∨ (78 ≤ 7 g₁ + 12 g₂ ∧ 1 ≤ g₁ ∧ 1 ≤ g₂)`** (`omega`, 1 ligne !). Moitié `≤ 76` → `Eq2` donne **`rad(d) < M₄₈₀^643 ≤ M₄₈₀^745`** (marge `+102`) ; Moitié `≥ 78` → `Eq1` donne **`rad(d) < M₄₈₀^648 ≤ M₄₈₀^745`** (marge `+97`) !
     - `(e₁ = 6, b₁ = 3, a₂ = 1)` (`g₁ ≤ 9, g₂ ≤ 5`) : **`7 g₁ + 15 g₂ ≤ 91 ∨ (93 ≤ 7 g₁ + 15 g₂ ∧ 1 ≤ g₁ ∧ 1 ≤ g₂)`** (`omega`, 1 ligne !). Moitié `≤ 91` → `Eq2` donne **`rad(d) < M₄₈₀^240 ≤ M₄₈₀^745`** (marge `+505`) ; Moitié `≥ 93` → `Eq1` donne **`rad(d) < M₄₈₀^121 ≤ M₄₈₀^745`** (marge `+624`) !
3. **Simplifications majeures sur `e₀ = 3, q₀ = q_max`** :
   - **`a₂ ≥ 3`** (`e₂ ∈ {1, 2, 3, 4}`, tout `e₁ ≥ 1`) : fermeture en 10 lignes à `N = 96` via `q₁ < q₂` seul (`rad(d) < M₉₆^15 ≤ M₉₆^169`) !
   - **`a₂ = 2`** (`e₂ ∈ {1, 2, 3, 4}`, tout `e₁ ≥ 1`) : preuve pure `ℕ` de 5 lignes `a2_eq_two_two_mul_e1_add_b1_ge_pure_nat` (`2 e₂ + 3 ≤ 2 e₁ + b₁ ∧ q₁^(2e₂+3) < 2 q₂^(2e₂+2)`, **`[PROUVÉ LEAN — SONDE PASS]`**) → `rad(d) < M₄₈₀^181 ≤ M₄₈₀^745` !
   - **`Case 3A` (`a₀ + b₀ = 1`)** fermé `100 %` pour **tout `e₂ ≥ 2`** (et `b₀ = 0` pour tout `e₂ ≥ 1`) **SANS Kühnel ni Goormaghtigh** grâce à `a2_eq_one_e2_eq_two_b1_pure_nat` (`not_twentyfive_dvd_phi5` + `σ(31^4) = 5 · 11 · 17351`, **`[PROUVÉ LEAN — SONDE PASS]`**), avec `rad(d) < M₉₆^164` (`< M₄₈₀^33`) !
   - **Conséquence globale sur `e₀ = 3, q₀ = q_max`** : **`e₂ ≥ 3` est `100 %` fermé** (tous `e₁ ≥ 1`, tous `g ≥ 1`, zéro exception !), forçant **`e₂ ∈ {1, 2}`** dans `AssemblyStatusV10` (plus `a₀ = b₀ = 1` et `a₂ ≤ 1` dès `e₂ = 2`, et `(e₁, e₂) ∉ {(1, 1), (2, 2)}`) !

### 3. Percée `T28b` — Secteur 2 (`q₀ < q_max, e_max = 1, ω(d) = 3`, tout `e₀ ≥ 2`)
- `v ≥ 2` → `Master c ≥ 2` (`rad(d) < 9^21 M₀^29 ∧ < M₉₆^17`).
- `v = 1, u = 0` → `a_b = 0` (`< K₀^25`), `a_b ≥ 1` force `q_b = 3, a_b = 1`, `a₀ = 1` absurde, `a₀ = 2` tué en pure `ℕ` (`sector2_v1_u0_a0_eq_two_impossible_pure_nat`, **`[PROUVÉ LEAN — SONDE PASS]`**), `a₀ ≥ 3` (`< K₀^26`).
- `v = 0, u ≥ 2` → `u = 2` (`< K₀^6`), `u ≥ 3` (`< K₀^28`).
- `v = 0, u = 1` → `a₀ = 1` & `(a₀ = 2, a_b = 2)` impossibles en pure `ℕ` ; `a₀ ≥ 3` (`(q₀ q_b)^7 < 8 q₃^6`, **`[PROUVÉ LEAN — SONDE PASS]`** ⇒ `rad < M₉₆^38`) ; **ET `a₀ = 2, 6 ≤ e₀` (TOUS `a_b ≥ 1, e_b ≥ 1`)** (`sector2_v0_u1_a0_eq_two_e0_ge_six_n96_abc`, **`[PROUVÉ LEAN — SONDE PASS]`** ⇒ **`rad(d) < M₉₆^15`** !).
- `v = 1, e_b = 1, a_b = 2` → **100 % impossible en pure `ℕ`** (`sector2_v1_eb1_ab2_impossible_pure_nat`, preuve étanche `5 L^2 + 8 L + 8 ≡ 5 [8]`, **`[PROUVÉ LEAN — SONDE PASS]`** !).
- `v = 1, e_b ≥ 2, a₀ ≤ 2, u = 1, a_b ≤ 2, 7 ≤ e₀` → `(q_b q₃)^3 < q₀^7 ⇒ rad(d) < M₄₈₀^6` (`[VÉRIFIÉ NUMÉRIQUEMENT]`).

---

## 1. Batteries de vérification Python (`0 float`) & Sondes Lean `v4.37.0` exécutées

| Artefact (`proofs_or_notes/scripts/`) | Statut | Détails exacts vérifiés |
| :--- | :---: | :--- |
| [sprint_47_trackB_exact_constants.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_exact_constants.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]` PASS (`6.5 ms`, `exit 0`, `2 820` nœuds AST, `0 float`)** | Audite **100 %** des constantes entières de `T28b` (Batteries A–D : `(1,1)/(2,2)/(3,3)`, `a₂ ≥ 3` & `a₂ = 2`, tous les sous-cas `e₂ ∈ {3, 4}`, dichotomies `e₁ = 5, 6`, `b₁ = 3` (`e₁ ∈ {2,4,5,6}`), `b₁ ≥ 4`, Secteur 2 + `5 L^2 + 8 L + 8 ≡ 5 [8]`), **toutes `≤ hR_v10`**. |
| [sprint_47_trackB_audit.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_audit.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]` PASS (`exit 0`, `3 376` nœuds AST, `0 float`)** | Audite `e₂ = 4, b₁ ≥ 3` (`M₉₆^136` & `M₄₈₀^30`), balayage discret `(g₁, g₂)` pour `(5,3,1,2)` & `(6,3,1,3)`, `Case 3A` (`M₉₆^164` / `M₄₈₀^33`), `G = q₀` (`q₀^175`), Secteur 2 `e₀ ≥ 6` (`M₉₆^15`), et contre-exemples `g = q₀^2 - q₀ - 1`. |
| [sprint_46_trackB_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_exact_verify.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]` PASS (`20.0 ms`, `exit 0`, `5/5` batteries, `0 float`)** | Re-exécuté au Sprint 47 : `Thm 1` (`9^21 K₀^29 ∧ K₉₆^17`), Secteur 2 `v = 1, u = 0` (`K₀^25`), `v = 0, u ≥ 2` (`K₀^6 / K₀^28`), `v = 0, u = 1, a₀ ≥ 3` (`K₉₆^38`), `descartesSpoof` (`198 585 576 189`) & témoins. |
| [sprint_47_trackB_lean_probe_mod1.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod1.py) | **`[PROUVÉ LEAN — SONDE PASS]` (`14.91 s`, `exit 0`, `-DwarningAsError=true`, `4/4` axiomes purs)** | **Module 1 `T28a` complet compilé dans le noyau Lean `v4.37.0`** : `master_sigma_max_val_ge_two_abc`, `omega_three_q0_max_universal_product_miracle_pure_nat`, `alpha_one_omega_three_q0_max_e0_four_complete_abc`, `assembly_v10_e0_four_q0_max_bridge` — **4/4 `[propext, Classical.choice, Quot.sound]`**. |
| [sprint_47_trackB_lean_probe_mod2.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod2.py) | **`[PROUVÉ LEAN — SONDE PASS]` (`8.96 s`, `exit 0`, `-DwarningAsError=true`, `9/9` axiomes purs)** | **Socle pur `ℕ` complet de `T28b` compilé dans le noyau Lean `v4.37.0`** : `not_49_dvd_phi7_pure_nat`, `omega_three_q0_max_equal_small_exps_impossible_pure_nat`, `a2_eq_two_two_mul_e1_add_b1_ge_pure_nat`, `e2_eq_four_b1_eq_two_forces_e1_ge_four_pure_nat`, `a2_eq_one_e2_eq_two_b1_pure_nat`, `sector2_v1_eb1_ab2_impossible_pure_nat`, `sector2_v0_u1_a0_ge_three_pure_nat`, `sector2_v1_u0_a0_eq_two_impossible_pure_nat`, `omega_dichotomy_e1_five_six_pure_nat` — **9/9 `[propext, Classical.choice, Quot.sound]`**. |
| [sprint_47_trackB_lean_probe_mod2_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod2_abc.py) | **`[PROUVÉ LEAN — SONDE PASS]` (`-DwarningAsError=true`, `3/3` + `4e` vérifié)** | **Moteurs *abc* de `T28b` compilés dans le noyau Lean `v4.37.0`** : `e0_three_eq1_exact_n_abc`, `e0_three_eq2_G1_exact_n_abc`, `sector2_v0_u1_a0_eq_two_e0_ge_six_n96_abc` (et `e0_three_q0_dvd_g_add_one_n96_abc`) — **`[propext, Classical.choice, Quot.sound]`**. |

---

## 2. Falsifications & pièges mathématiques captés AVANT formalisation (`[RÉFUTÉ + CONTRE-EXEMPLE]`)

1. **`¬ (q₀ ∣ P.v)` depuis `g < q₀^2` seul — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - `q₀ = 7, e₀ = 2, g = 41 = 7^2 - 7 - 1` (`79` premiers `q₀ < 500` donnent `g = q₀^2 - q₀ - 1` à `≤ 2` facteurs premiers).
   - **Correctif `[PROUVÉ LEAN — SONDE PASS]`** : `g < q₀ ^ 2 ∧ (q₀ ∣ P.v → g = q₀ ^ 2 - q₀ - 1)`.
2. **En `G = q₀` (`q₀ ∣ g + 1`), supposer `q₀^2 ∤ g * (q₀ - 1) - 1` depuis `g < q₀^2` seul — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - Si `g = q₀^2 - q₀ - 1`, alors `g * (q₀ - 1) - 1 = q₀^2 * (q₀ - 2)`, divisible par `q₀^2` (`G = q₀^2`, pas `q₀`) !
   - **Correctif** : disjonction `by_cases hgeq : g = q₀ ^ 2 - q₀ - 1` : le cas égal tombe immédiatement par `Eq1` (`q₀^2 < 2 g ⇒ q₀^90 < 2^97 M₉₆^96 (q₁ q₂)^97`), et le cas différent force `1 ≤ k ≤ q₀ - 2`, d'où `¬ (q₀ ∣ P.v)`, `q₀ ∣ P.s` et `Nat.Coprime a' (q₀^6)` exacts !
3. **Borne `L^2 + L + 1 + q_b (L + 2) < q_b^2` dans `sprint_46_trackB_test2.py:179` pour Secteur 2 `(v = 1, e_b = 1, a_b = 2)` — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - Pour `L = q_b - 2`, `S = (L + 2) q_b + L^2 + L + 1 = 2 q_b^2 - 3 q_b + 3 > q_b^2` (mais `< 2 q_b^2` !).
   - **Correctif `[PROUVÉ LEAN — SONDE PASS]`** : `0 < S < 2 q_b^2` et `q_b^2 ∣ S` force `S = q_b^2`, d'où `(2 q_b - (L + 2))^2 = 5 L^2 + 8 L + 8 ≡ 5 [8]`, impossible car aucun carré n'est `≡ 5 [8]` !
4. **Appliquer `q₃^2 < q₀^3` (Secteur 2 `v = 0, u = 1, 6 ≤ e₀`) à `2 ≤ a₀` au lieu de `a₀ = 2` — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - Pour `a₀ ≥ 3`, `q₃^2 + q₃ + 1 = q₀^{a₀} q_b^{a_b} ≥ q₀^3`, donc `q₃^2 < q₀^3` est FAUX ! (Mais `a₀ ≥ 3` est déjà fermé pour **tout `e₀ ≥ 1`** par `(q₀ q_b)^7 < 8 q₃^6 ⇒ rad < M₉₆^38` !)
   - **Correctif `[PROUVÉ LEAN — SONDE PASS]`** : restreindre `sector2_v0_u1_a0_eq_two_e0_ge_six_n96_abc` à **`a₀ = 2`**.
5. **Appliquer `ABC2` sur `(e₀ = 3, e₂ = 3, b₁ = 3, e₁ = 5, a₂ = 0)` — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - Ici `x₁ = 1/10, x₂ = 13/60`, donc `(b₁ - 1) x₁ - x₂ = -1/60 < 0` (`ABC2` échoue).
   - **Correctif `[VÉRIFIÉ NUMÉRIQUEMENT]`** : `x₁ + x₂ = 19/60 < 460/1443` passe directement par `e0_three_elim_g_pow_e34` à `N = 480` (`delta = 183`, **`rad < M₄₈₀^622 ≤ M₄₈₀^745`**, marge `+123`) !
6. **`e₂ = 4, b₁ = 1` à `N = 96` — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - `76 · 7 - 291 · 2 = -50 ≤ 0` à `N = 96`, mais à `N = 480`, `460 · 7 - 1443 · 2 = +334 > 0 ⇒ rad < M₄₈₀^39` !
7. **`hm : 5 ≤ m` dans `master_b1_core_t28m1` — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - À `m = 5, c = 2`, `(3m - 1)c = 28 < 30 = 5m + 5`. **Correctif `[PROUVÉ LEAN — SONDE PASS]`** : `hm : 8 ≤ m` (`46 > 45`, appelé uniquement à `m = 12, 48`).

---

## 3. DAG prêt-à-formaliser `T28a` (`LockCOmegaThreeEoFourComplete.lean`, `~1 050` l.)

- **Fichier cible** : `strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean` (`0 sorry`, `0 instance` [`IMP-06`], `-DwarningAsError=true`, exporté dans `strategy/Strategy/Proofs.lean`).
- **Statut** : **Les 4 théorèmes publics principaux (Blocs 1–4) sont DÉJÀ compilés à 100 % avec axiomes purs dans [sprint_47_trackB_lean_probe_mod1.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod1.py) (`14.91 s`, `exit 0`) !** Il ne reste qu'à ajouter le bloc 4-variantes *abc* de finitude + `descartesSpoof` (`~130` l., calque direct de `LockCEoThreeFourTight.lean` / `LockCEoOneOmegaThreeCompleteV10.lean`).

### Découpage en 4 tranches atomiques (`≤ 320` l. par tranche)

1. **Tranche 1 (`~220` l.) — Socle `_t28a` & helpers `master_step_abc`, `master_b{0,1,2}_core`** *(copie exacte vérifiée de `sprint_47_trackB_lean_probe_mod1.py` ll. 48–460)*.
2. **Tranche 2 (`~260` l.) — `Thm 1` (`master_sigma_max_val_ge_two_abc`)** *(copie exacte vérifiée de `sprint_47_trackB_lean_probe_mod1.py` ll. 462–660)* :
   ```lean
   theorem master_sigma_max_val_ge_two_abc
       (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
       {q r M e b c : ℕ} (hq : q.Prime) (hr : r.Prime) (hM : M.Prime)
       (hq3 : 3 ≤ q) (hqM : q < M) (hrM : r < M)
       (he : 1 ≤ e) (hc : 2 ≤ c) (hσ : σ 1 (q ^ (2 * e)) = r ^ b * M ^ c) :
       ((q * r * M : ℕ) : ℝ) < (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29 ∧
       ((q * r * M : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 17
   ```
3. **Tranche 3 (`~320` l.) — `Thm 2` (`omega_three_q0_max_universal_product_miracle_pure_nat`) & `Thm 3` (`alpha_one_omega_three_q0_max_e0_four_complete_abc`)** *(copie exacte vérifiée de `sprint_47_trackB_lean_probe_mod1.py` ll. 662–970)* :
   ```lean
   theorem omega_three_q0_max_universal_product_miracle_pure_nat
       {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
       (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
       (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
       let _e₀ := P.m.factorization q₀; let e₁ := P.m.factorization q₁; let e₂ := P.m.factorization q₂
       let g := eulerGeneratorCofactor P q₀
       let a₀ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀; let b₀ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀
       let a₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂; let b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
       let g₁ := g.factorization q₁; let g₂ := g.factorization q₂
       g = q₁ ^ g₁ * q₂ ^ g₂ ∧
       σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ ^ a₀ ∧
       σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀ ^ b₀ ∧
       g₁ + b₁ ≤ 2 * e₁ ∧ g₂ + a₂ ≤ 2 * e₂ ∧ 1 ≤ a₀ + b₀ ∧
       g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) < q₀ ^ (a₀ + b₀) ∧
       (a₀ + b₀ ≤ 2 → g < q₀ ^ 2 ∧ (q₀ ∣ P.v → g = q₀ ^ 2 - q₀ - 1))

   theorem alpha_one_omega_three_q0_max_e0_four_complete_abc
       (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
       {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
       (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
       (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
       (he4 : P.m.factorization q₀ = 4) :
       (radical P.index : ℝ) < (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29
   ```
4. **Tranche 4 (`~220` l.) — `Thm 4` (`assembly_v10_e0_four_q0_max_bridge`), `Thm 5` (finitude 4-variantes *abc* `e₀ = 4, q₀ = q_max`) & `Thm 6` (`descartesSpoof_and_t28a_filter`)** :
   - `assembly_v10_e0_four_q0_max_bridge` : copie exacte vérifiée de `sprint_47_trackB_lean_probe_mod1.py` ll. 972–1040.
   - `alpha_one_omega_three_q0_max_e0_four_finite_of_abc` : via `small_euler_power_bounded_radical_finite_of_abc` (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`).
   - `descartesSpoof_and_t28a_filter` : `N = 198 585 576 189 = 22021 * 3003^2`, `¬ (22021).Prime`, témoin `σ(3^4) = 11^2`, témoin contre-exemple `g = 7^2 - 7 - 1 = 41` (`49 ∣ (41 + 7 + 1)` et `σ(7^4) % 49 = 8`).

---

## 4. DAG prêt-à-formaliser `T28b` (`LockCOmegaThreeEoThreeAndSector2.lean`, `~1 350` l.)

- **Fichier cible** : `strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean` (importe `LockCOmegaThreeEoFourComplete`, `LockCEoTwoComplete`, `LockCEoThreeFourTight`, `LockCOmegaGeThreeTight`, `AssemblyStatusV10`, `0 sorry`, `0 instance` [`IMP-06`], `-DwarningAsError=true`).

### Tableau complet des exposants vérifiés (`0 float`, TOUS `≤ hR_v10`, coût NUL sur `R` et `B`)

| Secteur / Sous-cas (`T28b`) | Méthode | Borne `rad(P.index)` | Marge vs `hR_v10` | Statut sonde |
| :--- | :--- | :---: | :---: | :---: |
| `(e₁, e₂) ∈ {(1,1), (2,2), (3,3)}` (`a₀ = b₀ = 1`) | Pur `ℕ` (`9/25/49 ∤ Φ_{3/5/7}` + `q₁ ≡ 1 [ℓ]`) | `False` | ∞ | **`[PROUVÉ LEAN — SONDE PASS]`** |
| `e₀ = 3, Case 3A (a₀ = 1, b₀ = 0)`, tout `e₂ ≥ 1` | `NL` (`e₂ = 1` : `q₂ < M₉₆^8`, `e₂ ≥ 2` : `q₂ < M₉₆`) + `Eq2 (g < q₀)` | **`< M₉₆^57`** | `+112` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, Case 3A (a₀ = 0, b₀ = 1)`, `a₂ ≥ 2`, tout `e₂ ≥ 1` | `a₂ = 2` (`3, 11`) / `Thm 1` (`a₂ ≥ 3`) + `Eq2 (g < q₀)` | **`< M₉₆^24`** | `+145` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, Case 3A (a₀ = 0, b₀ = 1, a₂ = 1)`, `e₂ ≥ 3` | `(q₁ q₂)^10 < q₀^3` + `Eq2 (g < q₀)` | **`< M₉₆^14`** | `+155` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, Case 3A (a₀ = 0, b₀ = 1, a₂ = 1)`, `e₂ = 2` | `b₁ ≤ 1`, `e₁ = 1 → b₁ = 0` (`(q₁ q₂)^8 < q₀^3`) / `e₁ ≥ 2` (`12/5`) | **`< M₉₆^164`** (`< M₄₈₀^33`) | `+5` (`+712`) | Pure `ℕ` **`[SONDE PASS]`** |
| `e₀ = 3, Case 3B`, `a₂ ≥ 3`, tout `e₂ ∈ {1..4}`, tout `e₁ ≥ 1` | `ABC1` (`q₁ < q₂`, `q₀ < 2 q₂^(2e₂)`) à `N = 96` | **`< M₉₆^15`** | `+154` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, Case 3B`, `a₂ = 2`, tout `e₂ ∈ {1..4}`, tout `e₁ ≥ 1` | `2e₂ + 3 ≤ 2e₁ + b₁` pure `ℕ` + `ABC1` à `N = 480` | **`< M₄₈₀^181`** | `+564` | Pure `ℕ` **`[SONDE PASS]`** |
| `e₀ = 3, Case 3B`, `e₂ = 4, a₂ ≤ 1, b₁ = 0` | `(q₁ q₂)^4 < q₀` + `e0_three_elim_g` à `N = 480` | **`< M₄₈₀^19`** | `+726` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, Case 3B`, `e₂ = 4, a₂ ≤ 1, b₁ = 1` | `(q₁ q₂)^7 < q₀^2` + `e0_three_elim_g` à `N = 480` | **`< M₄₈₀^39`** | `+706` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, Case 3B`, `e₂ = 4, a₂ ≤ 1, b₁ = 2` | `4 ≤ e₁` pure `ℕ` ⇒ `(q₁ q₂)^62 < q₀^19` à `N = 480` | **`< M₄₈₀^106`** | `+639` | Pure `ℕ` **`[SONDE PASS]`** |
| `e₀ = 3, Case 3B`, `e₂ = 4, a₂ ≤ 1, b₁ ≥ 3` | `(I1)+(I2)` à `N = 96` + `e0_three_elim_g` à `N = 96` | **`< M₉₆^136`** (`< M₄₈₀^30`) | `+33` (`+715`) | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, Case 3B`, `e₂ = 3, a₂ ≤ 1, b₁ = 0` | `e₁ ≤ 3` pure `ℕ` impossible ; `e₁ ≥ 4` ⇒ `(q₁ q₂)^48 < q₀^15` | **`< M₄₈₀^209`** | `+536` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, Case 3B`, `e₂ = 3, a₂ ≤ 1, b₁ = 1` | `e₁ ≤ 4` pure `ℕ` impossible (`e₁=3` via `(3,3)`, `e₁=4` via `Φ₃ Φ₉`) ; `e₁ ≥ 5` ⇒ `18/59` | **`< M₄₈₀^96`** | `+649` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, Case 3B`, `e₂ = 3, a₂ ≤ 1, b₁ = 2` | `e₁ ≤ 4` pure `ℕ` ; `e₁ = 6` & `(5,0)` ⇒ `3/10` (`M₄₈₀^70`) ; `(5,1)` dichotomie `7g₁+12g₂` | **`< M₄₈₀^648`** | **`+97`** | Dichot. + `Eq1/2` **`[SONDE PASS]`** |
| `e₀ = 3, Case 3B`, `e₂ = 3, a₂ ≤ 1, b₁ = 3` | `(5,0)` ⇒ `19/60` (`M₄₈₀^622`) ; `{2,4,(5,1)}` `ABC2` (`≤ M₄₈₀^120`) ; `(6,0)` `7/24` (`M₄₈₀^48`) ; `(6,1)` dichotomie `7g₁+15g₂` | **`< M₄₈₀^622`** (`240` sur `(6,1)`) | **`+123`** | Dichot. + `Eq1/2` **`[SONDE PASS]`** |
| `e₀ = 3, Case 3B`, `e₂ = 3, a₂ ≤ 1, b₁ ≥ 4` | `(I1)+(I2)` à `N = 480` + `e0_three_elim_g` à `N = 480` | **`< M₄₈₀^76`** | `+669` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| `e₀ = 3, e₂ = 3, 7 ≤ e₁` & `e₀ = 3, 5 ≤ e₂` | Déjà dans `LockCEoThreeFourTight.lean` | **`< M₄₈₀^745`** / `M₄₈₀^56` | `≥ 0` | **`[PROUVÉ LEAN]`** |
| Secteur 2 : `v ≥ 2` | `Master c ≥ 2` (`T28a Thm 1`) | **`< 9^21 M₀^29 ∧ < M₉₆^17`** | `+4` / `+152` | **`[PROUVÉ LEAN — SONDE PASS]`** |
| Secteur 2 : `v = 1, u = 0` | `a_b = 0` (`K₀^25`), `a_b = 1, q_b = 3`: `a₀ = 2` pure `ℕ`, `a₀ ≥ 3` (`K₀^26`) | **`< K₀^26`** | `+7` | Pure `ℕ` **`[SONDE PASS]`** |
| Secteur 2 : `v = 0, u ≥ 2` | `u = 2` (`K₀^6`), `u ≥ 3` (`NL` + `E3`, `K₀^28`) | **`< K₀^28`** | `+5` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| Secteur 2 : `v = 0, u = 1` (`a₀ ≠ 2 ∨ a_b = 2 ∨ 6 ≤ e₀`) | `a₀ = 1` / `(2, 2)` pure `ℕ` ; `a₀ ≥ 3` (`(q₀ q_b)^7 < 8 q₃^6 ⇒ M₉₆^38`) ; `a₀ = 2, 6 ≤ e₀` (`M₉₆^15`) | **`< M₉₆^38`** (`M₉₆^15` à `6 ≤ e₀`) | `+131` (`+154`) | **`[PROUVÉ LEAN — SONDE PASS]`** |
| Secteur 2 : `v = 1, e_b = 1, a_b = 2` | Pur `ℕ` (`5 L^2 + 8 L + 8 ≡ 5 [8]`) | `False` | ∞ | **`[PROUVÉ LEAN — SONDE PASS]`** |
| Secteur 2 : `v = 1, e_b ≥ 2, a₀ ≤ 2, u = 1, a_b ≤ 2, 7 ≤ e₀` | `(q_b q₃)^3 < q₀^7` + `T12.3` à `N = 480` | **`< M₄₈₀^6`** | `+739` | `[VÉRIFIÉ NUMÉRIQUEMENT]` |

### Découpage en 5 tranches atomiques (`≤ 300` l. par tranche)

1. **Tranche 1 (`~260` l.) — Socle pur `ℕ` complet** *(copie directe vérifiée de `sprint_47_trackB_lean_probe_mod2.py`, `9/9` théorèmes déjà `[PROUVÉ LEAN — SONDE PASS]`)* : `not_49_dvd_phi7_pure_nat`, `omega_three_q0_max_equal_small_exps_impossible_pure_nat`, `a2_eq_two_two_mul_e1_add_b1_ge_pure_nat`, `e2_eq_four_b1_eq_two_forces_e1_ge_four_pure_nat`, `a2_eq_one_e2_eq_two_b1_pure_nat`, `sector2_v1_eb1_ab2_impossible_pure_nat`, `sector2_v0_u1_a0_ge_three_pure_nat`, `sector2_v1_u0_a0_eq_two_impossible_pure_nat`, `omega_dichotomy_e1_five_six_pure_nat`.
2. **Tranche 2 (`~260` l.) — Moteurs *abc* `e₀ = 3`** *(depuis `sprint_47_trackB_lean_probe_mod2_abc.py`)* : `e0_three_eq1_exact_n_abc`, `e0_three_eq2_G1_exact_n_abc`, `e0_three_q0_dvd_g_add_one_n96_abc`, plus helper `e0_three_from_q12_bound_t28b` (combinateur générique `(q₁ q₂)^D < M_N^{C_M} q₀^E` + `alpha_one_universal_two_eq_abc_elim_g` à `N ∈ {96, 480}`).
3. **Tranche 3 (`~280` l.) — Fermeture `Case 3A` (`e₂ ≥ 2`), `Case 3B` (`a₂ ≥ 2`, tout `e₂ ∈ {1..4}`) & `e₂ = 4` complet** :
   ```lean
   theorem alpha_one_omega_three_e0_three_case3A_and_a2_ge_two_abc ... :
       ((a₀ + b₀ = 1 ∧ (b₀ = 0 ∨ 2 ≤ e₂)) → (radical P.index : ℝ) < M₉₆ ^ 164) ∧
       ((a₀ = 1 ∧ b₀ = 1 ∧ 2 ≤ a₂ ∧ e₂ ≤ 4) → (radical P.index : ℝ) < M₄₈₀ ^ 181)

   theorem alpha_one_omega_three_e0_three_e2_eq_four_complete_abc ... :
       (radical P.index : ℝ) < max (max (9 ^ 21 * M₀ ^ 29) (M₉₆ ^ 164)) (M₄₈₀ ^ 181)
   ```
4. **Tranche 4 (`~300` l.) — Fermeture `100 %` de `e₀ = 3, q₀ = q_max, e₂ = 3` (ZÉRO EXCEPTION !) & synthèse `3 ≤ e₂`** :
   ```lean
   theorem alpha_one_omega_three_e0_three_e2_ge_three_complete_abc
       (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
       {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
       (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
       (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
       (he3 : P.m.factorization q₀ = 3) (he2_ge3 : 3 ≤ P.m.factorization q₂) :
       (radical P.index : ℝ) <
         max (max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29) ((max (K (1 / 96)) 1) ^ 169))
           ((max (K (1 / 480)) 1) ^ 745)
   ```
5. **Tranche 5 (`~250` l.) — Fermeture Secteur 2 (`q₀ < q_max, e_max = 1`), pont ZERO-coût `AssemblyStatusV10`, finitude 4-variantes & `descartesSpoof`** :
   - `alpha_one_omega_three_sector2_deep_abc` (`v ≥ 2`, `v = 1 ∧ u = 0`, `v = 0 ∧ u ≥ 2`, `v = 0 ∧ u = 1 ∧ (a₀ ≠ 2 ∨ a_b = 2 ∨ 6 ≤ e₀)`, `v = 1 ∧ e_b = 1 ∧ a_b = 2`, `v = 1 ∧ 2 ≤ e_b ∧ a₀ ≤ 2 ∧ u = 1 ∧ a_b ≤ 2 ∧ 7 ≤ e₀`),
   - `assembly_v10_e0_three_and_sector2_bridge` (coût NUL sur `R` et `B` : sur `ResLockCOmegaGe3G1V10` & `ResLockCOmegaGe3GGt1V10`, `ω(d) = 3 ∧ q₀ = q_max ∧ e₀ = 3 ⇒ e₂ ≤ 2`),
   - `lock_c_t28b_captured_finite_of_abc` (4 variantes) & `descartesSpoof_and_t28b_filter`.

---

## 5. Guide anti-rollback Lean `v4.37.0` (pièges détectés par nos sondes)

1. **`clear hstruct` obligatoire** : `alpha_one_euler_generator_cofactor_structure` retourne un tuple de **22 conjonctions**. Toujours extraire les 4–5 champs utiles puis exécuter **`clear hstruct`** avant toute chaîne `omega`/`ring`/`pow`, sous peine de `maxHeartbeats` dans `isDefEq` !
2. **Jamais `push_cast` sur `9 ^ 21`** : `push_cast` réduit `(9 ^ 21 : ℕ)` en `109418989131512359209`, cassant `rfl` face à `(9 ^ 21 : ℝ)`. Utiliser `rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; norm_num`.
3. **Jamais `simp only [Nat.add_mod]`** : boucle (`maxRecDepth`) en Lean `v4.37.0`. Pour les obstructions modulaires (`9 ∤ Φ₃`, `49 ∤ Φ₇`), passer dans `ZMod 9` / `ZMod 49` avec `push_cast; exact (by decide : ∀ y : ZMod 49, ...) _`.
4. **Jamais `decide` sur `σ 1 (31 ^ 4)`** (`31 ^ 4 = 923 521` dépasse `maxRecDepth`) : utiliser `simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num`, et `Nat.not_prime_mul` pour la non-primalité de `11 * 17351`.
5. **Décomposition 2-premiers** : utiliser `Nat.eq_of_factorization_eq` + `hp.factorization_pow` + `Finsupp.single_apply` (`add_apply` et `smul_apply` sans préfixe `Finsupp.`, déprécié) au lieu de `Nat.factorization_prod_pow_eq_self`.
6. **Soustraction `ℕ` dans `zify`** : pour `3 * m - 1`, passer `have h3m : 1 ≤ 3 * m := by omega; zify [h3m]` (et non `zify [hm]`), et pour `master_b1_core`, exiger `8 ≤ m` (pas `5 ≤ m`).
7. **Jamais `haveI` dans une preuve de `Prop`** : le linter `-DwarningAsError=true` rejette `haveI` ; utiliser `have : Fact p.Prime := ⟨hp⟩`.

---

## 6. Fiche de blocage (5 sections) — Derniers murs `ω(d) = 3` (`[CONJECTURE / NON PROUVÉ]`) & Blueprint `AssemblyStatusV11.lean`

### Mur résiduel `ω(d) = 3` en Volet A (après clôture de `T27 + T28a + T28b`)

- **Sous-problème visé** : achever la clôture **`100 %`** de `P.α = 1 ∧ omega P.index = 3` sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), c'est-à-dire éliminer les **3 dernières poches** survivantes après `T27 + T28a + T28b` :
  1. **`e₀ = 2, q₀ = q_max`** (tous `g ≥ 1`, notamment `g = 1` où `P.p = Φ₅(q₀)`) ;
  2. **`e₀ = 3, q₀ = q_max, e₂ ∈ {1, 2}`** (`Case 3B` `a₀ = b₀ = 1, a₂ ≤ 1`, `(e₁, e₂) ∉ {(1, 1), (2, 2)}` ; et `Case 3A` `e₂ = 1, a₀ = 0, b₀ = 1, a₂ = 1`) ;
  3. **Secteur 2 (`q₀ < q_max, e_max = 1`)** : `(v = 0, u = 1, a₀ = 2, a_b ≠ 2, 2 ≤ e₀ ≤ 5)` et `(v = 1, 1 ≤ u, e_b = 1 ∧ a_b = 1` ou `e_b ≥ 2 ∧ e₀ ≤ 6)`.
- **Chaîne déductive atteinte (`1 → k`)** :
  1. `T12` (`LockCOmegaGeThreeTight.lean`, **`[PROUVÉ LEAN]`**) : ferme `5 ≤ e₀` (tout `g ≥ 1`), `e₀ = 3, g = 1`, et `q₀ < q_max, 2 ≤ e_max`.
  2. `T13b` (`LockCEoThreeFourTight.lean`, **`[PROUVÉ LEAN]`**) : ferme `e₀ = 3, g_unram = 1`, `e₀ = 3, 5 ≤ e₂`, `e₀ = 3, e₂ = 3, 7 ≤ e₁`, `e₀ = 4` Cas A.
  3. `T26a–c` (**`[PROUVÉ LEAN]`**) + `T27` (`in-progress` sur Track A) : ferme `100 %` de `e₀ = 1, ω(d) = 3` (tout `g ≥ 1`).
  4. **`T28a` (`[PROUVÉ LEAN — SONDE PASS]`)** : ferme **`100 %` de `e₀ = 4, q₀ = q_max`** (tout `g ≥ 1`).
  5. **`T28b` (`[VÉRIFIÉ NUMÉRIQUEMENT]` + socle `[PROUVÉ LEAN — SONDE PASS]`)** : ferme **`100 %` de `e₀ = 3, q₀ = q_max, 3 ≤ e₂`** (zéro exception !), `Case 3A` (`e₂ ≥ 2`), `Case 3B` (`a₂ ≥ 2`), `(1,1)/(2,2)/(3,3)` en pure `ℕ`, et la majorité du Secteur 2 (`v ≥ 2`, `v = 1 ∧ u = 0`, `v = 0 ∧ u ≥ 2`, `v = 0 ∧ u = 1 ∧ (a₀ ≥ 3 ∨ 6 ≤ e₀)`, `v = 1 ∧ e_b = 1 ∧ a_b = 2`).
- **Point de rupture (le « mur »)** :
  - **Poche 1 (`e₀ = 2, g = 1`)** : dans `Eq2`, `q₀^5 + (q₀ - 2) = 2 (q₀ - 1) P.s P.v^2` a `c ≈ q₀^5` contre `rad ≈ 2 q₀^5 √(P.s) ≥ 2 q₀^5`, donc une **qualité *abc* `≤ 1`** (confirmé par `sprint_46_trackB_test3.py`) ; les deux équations pur-`v` `r_i^2 + r_i + 1 = q₀ A_i` ont également qualité `≤ 1` dès que `v_{q₀}(σ(r_i^(2e_i))) = 1`.
  - **Poche 2 (`e₀ = 3, e₂ ∈ {1, 2}`)** : pour `e₂ = 2, a₂ = 0, g₁ = 0, g₂ = 4`, la bande `2 e₁ - 4 ≤ 3 b₁ ≤ 2 e₁` tombe exactement dans l'angle mort `[2 - 2(x₁ + x₂), 1 + rad_g]` entre `Eq1` et `Eq2` (`3 x₂ ≤ 1 ≤ 3 x₂ + x₁/2`). Pour `e₂ = 1, a₂ = 1, b₀ = 1`, `x₂ ≈ 1/2` empêche `Eq1 + Eq2` de battre `1`.
  - **Poche 3 (Secteur 2)** : sur `(v = 0, u = 1, a₀ = 2, a_b ≥ 3)` à `e₀ ≤ 5`, `x₀ + x_b = (4 e_b + 2)/(4 e_b + a_b) → 1` quand `e_b → ∞` interdit toute borne uniforme en `e_b` à `N` fixe ; sur `(v = 1, e_b = 1, a_b = 1)`, `2 e₀ = a₀ + u` plafonne `(2 e₀ - 5) x₀ ≈ 2 < 6 ≈ 3 (x_b + 1)`.
- **Tentatives écartées + contre-exemples** : voir Section 2 ci-dessus (`7` faux raccourcis falsifiés avant Lean) + `sprint_46_trackB_test3.py` (balayage exhaustif `e₀ = 3, e₂ = 2`, `e₁ ∈ [2..30]` révélant la bande `2 e₁ - 4 ≤ 3 b₁ ≤ 2 e₁` et l'obstruction qualité `≤ 1` sur `e₀ = 2, g = 1`).
- **Action suivante proposée** :
  1. **Track A (Sprint 48)** : après clôture de **`T27`**, promouvoir **`T28a`** (`LockCOmegaThreeEoFourComplete.lean`, déjà `4/4` compilé dans `sprint_47_trackB_lean_probe_mod1.py` — gain quasi immédiat en 1 sprint !) puis **`T28b`** (`LockCOmegaThreeEoThreeAndSector2.lean`).
  2. **Consolidation `V11` (`AssemblyStatusV11.lean`)** : unifier **`T26 + T27 + T28a + T28b`** sur `AssemblyStatusV10` à **coût NUL sur `R` et `B`** (dans `ResLockCOmegaGe3*V11`, `ω(d) = 3` force désormais **`2 ≤ e₀`**, `q₀ = q_max ⇒ e₀ ∈ {2, 3}`, et `q₀ = q_max ∧ e₀ = 3 ⇒ e₂ ≤ 2` !).
  3. **Track B (Sprint 48)** : attaquer au choix (a) la reprise scindée **`T24a`/`T24b`** (`OmegaIndexLeTwoCore.lean` + Split-Miracle `α = 5 ∧ p % 3 = 2`), ou (b) les coupes `e₀ = 3, e₂ = 2` hors la bande étroite `2 e₁ - 4 ≤ 3 b₁ ≤ 2 e₁` et `r^(2e_r) ∣ P.p + 1` sur `e₀ = 2, q₀ = q_max, g = 1`.
