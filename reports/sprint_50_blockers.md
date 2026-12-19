# Rapport de blocages — Sprint 50 (Cycle 76)

- **Horodatage** : `2026-12-19T07:21:26+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **ROTATION ACTIVÉE AU SPRINT 50** : **`T28b`** ([LockCOmegaThreeEoThreeAndSector2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean)) subit son **2e rollback hôte consécutif** (`statut Lean = 0`, `4` erreurs `pow_lt_pow_left₀` dans `LockCOmegaThreeEoThreeAndSector2Cases.lean` aux ll. `1530, 1538, 1547, 1577`, alors que `LockCOmegaThreeEoThreeAndSector2Sector2.lean` compilait sans erreur) → **`sprints_bloques = 2` → bascule en `blocked`** dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md).
  - **Réallocation immédiate de l'essaim (Sprint 51 Track A)** : promotion de **`T29a`** (`LockCOmegaThreeEoFourAllQ0Complete.lean`, `~1 250` l., `P1`, `100 %` sondes Lean `--stdin` `-DwarningAsError=true` `PASS`) et scission de `T29b` en **`T29b-1`** (`LockCOmegaThreeSector2EoGeFiveComplete.lean`, `P1`) + **`T29b-2`** (`LockCOmegaThreeEoThreeDeep.lean`, `P2`) selon [sprint_50_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_50_trackB_dag.md).
  - **`T5`** et **`T24`** (monolithique) demeurent archivés en `blocked` (`sprints_bloques = 2`).
  - Les **5 sections** ci-dessous consignent le blocage Lean actif ayant déclenché la rotation **`T28b`** (Blocage 1), les `4` dernières poches résiduelles Volet A `ω(d) = 3` au-delà de `T29a + T29b-1 + T29b-2` (Blocage 2), et les **3 murs structurels transversaux** (`[CONJECTURE / NON PROUVÉ]`, Blocages 3–5).

---

## Blocage 1 — `T28b : ROTATION ACTIVÉE (sprints_bloques = 2 → blocked) — Rollback hôte sur 4 appels pow_lt_pow_left₀ (ll. 1530–1577) dans LockCOmegaThreeEoThreeAndSector2Cases.lean`

- **Sous-problème visé** : achever les Slices 3–5 de `T28b` (`Case 3A` `e₂ ≥ 2`, `Case 3B` `a₂ ≥ 2`, `e₂ = 4`, `e₂ = 3` incl. `(5, 3, 1, 2)` et `(6, 3, 1, 3)`, Secteur 2 profond, pont `AssemblyStatusV10`, finitude 4-variantes et `descartesSpoof_and_t28b_filter`) et exporter dans `Strategy/Proofs.lean`. Statut : **`[BLOQUÉ LEAN]`** *(Slices 1–2 **`[PROUVÉ LEAN]`** préservées dans [LockCOmegaThreeEoThreeAndSector2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean), `1 477` l., `13` thms ; Slices 3–5 **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** dans [sprint_47_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_47_trackB_dag.md))*.
- **Compteur de stagnation** : **`sprints_bloques = 2` → ROTATION EN `blocked`** *(Sprint 48 : Slices 1–2 `+1 477` l. vertes ; Sprint 49 : rollback #1 sur `10` erreurs + `maxRecDepth` ; Sprint 50 : rollback #2 sur `4` erreurs `pow_lt_pow_left₀`)*.
- **Chaîne déductive atteinte** :
  1. `T28a` ([LockCOmegaThreeEoFourComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean), `1 151` l., `6` thms, `6/6` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `Master c ≥ 2` et `100 %` de `e₀ = 4, q₀ = q_max`.
  2. `T28b` Slices 1–2 ([LockCOmegaThreeEoThreeAndSector2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean), `1 477` l., `13` thms publics + `3` combinateurs, `13/13` `#print axioms` purs) — **`[PROUVÉ LEAN]`** (intact en `0d654fb` / `8c0f9c8`).
  3. Scission Sprint 50 : `LockCOmegaThreeEoThreeAndSector2Sector2.lean` a passé la vérification hôte sans erreur, mais a été supprimé avec `LockCOmegaThreeEoThreeAndSector2Cases.lean` par le rollback global.
- **Point de rupture (le « mur »)** : **`4` erreurs locales `Application type mismatch`** lors de la vérification ciblée hôte sur `strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2Cases.lean` (voir [lean_run_20261218_2009.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_2009.log), ll. `2560–2614`) :
  - ll. `1530:41` et `1538:41` : `pow_lt_pow_left₀` reçoit `Nat.cast_nonneg ?m` (type `0 ≤ ↑?m`) au lieu de `0 ≤ ↑(radical P.index) ^ 58` ;
  - l. `1547:38` : `pow_lt_pow_left₀` reçoit `Nat.cast_nonneg ?m` au lieu de `0 ≤ ↑q₀ ^ 175` ;
  - l. `1577:40` : `pow_lt_pow_left₀` reçoit `Nat.cast_nonneg ?m` au lieu de `0 ≤ ↑q₀ ^ (2 * 480 - 12)`.
  - Cause opérationnelle : absence de compilation finale sous `-DwarningAsError=true` avant la coupure `T-7 min` (`IMP-11`) et dépassement du plafond `1 500` l. sur `Cases.lean` (`> 1 577` l.).
- **Tentatives écartées** :
  - Sprint 49 : ajout monolithique des Slices 3–5 dans `LockCOmegaThreeEoThreeAndSector2.lean` (`> 3 319` l.) → `10` erreurs + `maxRecDepth`.
  - Sprint 50 : scission en deux fichiers sans quarantaine de `Cases.lean` (`> 1 577` l.) au cutoff `T-7 min`, causant la perte conjointe de `Sector2.lean` qui compilait pourtant proprement.
- **Action suivante proposée** : **bascule immédiate de `T28b` en `blocked`** dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et **réallocation de Track A (Sprint 51) vers `T29a`** (`LockCOmegaThreeEoFourAllQ0Complete.lean`, `~1 250` l., `100 %` des moteurs déjà validés sous `-DwarningAsError=true` par sondes `--stdin` et sans dépendance aux Slices 3–5 de `T28b`), puis **`T29b-1`** (`LockCOmegaThreeSector2EoGeFiveComplete.lean`). *(Si `T28b` est réouvert plus tard dans un sprint dédié, ne jamais passer `Nat.cast_nonneg _` à une puissance dans `pow_lt_pow_left₀` : utiliser systématiquement `pow_nonneg (Nat.cast_nonneg _) _` ou `by positivity`, et valider `Sector2.lean` seul d'abord.)*

---

## Blocage 2 — `Volet A ω(d) = 3 au-delà de T29a + T29b-1 + T29b-2 ([CONJECTURE / NON PROUVÉ]) : Les 4 dernières poches résiduelles (e₀ = 2 ; e₀ = 3, e₂ ≤ 2 ; Secteur 2 e_b = 1, a_b = 1)`

- **Sous-problème visé** : achever la fermeture `100 %` de `P.α = 1 ∧ ω(P.index) = 3` sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`, coût nul sur `hR_v10`), en éliminant les **4 dernières poches résiduelles** identifiées dans [sprint_50_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_50_trackB_dag.md) :
  1. `e₀ = 2, q₀ = q_max` (avec `a₀ + b₀ ≤ 2`, `g ≠ q₀^2 - q₀ - 1`) ;
  2. `e₀ = 3, q₀ = q_max` : (a) `e₂ = 2, a₂ = 0, g₁ = 0, g₂ = 4` sur la bande `3 b₁ = 2 e₁ ± 1` quand `e₁ → ∞` (`3 b₁ = 2 e₁` désormais tué mod `4` par D4.1) ; (b) `e₂ = 2, a₂ = 1, 1 ≤ b₁ < e₁` ; (c) `e₂ = 1, Case 3B` (`1 ≤ b₁` ou `a₂ = 1, b₁ = 0, g₂ = 0`) ;
  3. Secteur 2 `(v = 1, u ≥ 1, e_b = 1, a_b = 1)` pour `5 ≤ e₀` avec `a₀ - u ∈ {1, 2}` (`3 ∣ a₀ - u` désormais tué pur `ℕ` par D3.1) ;
  4. Secteur 2 à `e₀ ∈ {2, 3}` (`v = 0, u = 1, a₀ = 2` et `v = 1, u = 1, e_b ≥ 1`).
  Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0` *(les pistes prêtes `T29a`, `T29b-1`, `T29b-2` sont `todo`, `sprints_bloques = 0`, `32/32` sondes Lean `--stdin` `PASS`)*.
- **Chaîne déductive atteinte** :
  1. `T26a–c + T27` — **`[PROUVÉ LEAN]`** : `100 %` de `e₀ = 1` (tous `g ≥ 1`, tous `q₀`).
  2. `T12.1 + T12.3 + T28a` — **`[PROUVÉ LEAN]`** : `100 %` de `q₀ < q_max ∧ 2 ≤ e_max` et `100 %` de `q₀ = q_max ∧ 4 ≤ e₀`.
  3. **`T29a` (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + sondes `--stdin` `PASS`)** : **`100 %` de `e₀ = 4` sur TOUT `ω(d) = 3`** (`max rad < M₉₆^72`).
  4. **`T29b-1 + T29b-2` (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + sondes `--stdin` `PASS`)** : **`100 %` de `4 ≤ e₀` sur TOUT `ω(d) = 3`** hors le seul système `(5 ≤ e₀, e_b = 1, a_b = 1, v = 1, ¬ 3 ∣ a₀ - u)`, plus **`100 %` `Case 3A` tout `e₂ ≥ 1`**, `e₂ = 2, a₂ = 0, (g₁ ≥ 1 ∨ 1 ≤ g₂ ≤ 3)`, `100 %` de `e₂ = 2, a₂ = 1, b₁ = 0` (tout `e₁ ≥ 1`) et `e₂ = 1, Case 3B, b₁ = 0, (g₂ = 1 ∨ a₂ = 0)`.
- **Point de rupture (le « mur »)** :
  - Sur `e₀ = 2, q₀ = q_max` : `Eq2` a `rad ≥ 2 q₀^5 √g q₁ q₂ > q₀^5 = c` (qualité *abc* `< 1` même pour `g = 1` ou `G = q₀`).
  - Sur `e₀ = 3, e₂ = 2` : `3 b₁ = 2 e₁ ± 1` (`e₁ = 5, b₁ = 3` ; `e₁ = 7, b₁ = 5`, ...) fait tendre `x₂ → 1/3` quand `e₁ → ∞`, saturant simultanément `Eq1`, `Eq2` et `ABC2` à `ε` fixé ; même dégénérescence sur `a₂ = 1, 1 ≤ b₁ < e₁`.
  - Sur Secteur 2 `(e_b = 1, a_b = 1, v = 1, a₀ - u ∈ {1, 2})` : `x₃ - x_b = (a₀ - u)/3 ≤ 2/3 < 1`, donc `ABC(E₃)` a qualité `< 1` et `(q_b / q₀^u) ≈ q₀^((a₀ - u)/3)` est irrationnel (aucun sandwich entier comme `a₀ = u + 3 m`).
- **Tentatives écartées** :
  - `Eq1`/`Eq2` seuls sur `Tuple 1` et `Tuple 2` à `e₀ = 5` — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (contournés en pur `ℕ` via mod `11` et mod `4`, sondes `--stdin` `PASS`).
  - `ABC2` uniforme à `ε = 1/480` sur `2 b₁ ≥ e₁ + 3` pour `e₁ → ∞` dans `(e₀ = 3, e₂ = 2, a₂ = 1)` — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (`(4 b₁ - 2 e₁ - 5)/(8 e₁ - b₁) = 1/(8 e₁ - b₁) → 0` ; remplacé par la borne uniforme sur `b₁ ≥ e₁ ≥ 3`).
  - Balayage numérique sur `(e_b = 1, a_b = 1, v = 1)` (`q₀ ≤ 97, u ≤ 2, k < 200`, [sprint_50_trackB_explore_new.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_explore_new.py)) : `0` solution trouvée, suggérant une obstruction diophantienne (genre `≥ 1`) non encore élémentarisée.
- **Action suivante proposée** : Track A (Sprint 51) promeut **`T29a`** (`LockCOmegaThreeEoFourAllQ0Complete.lean`, `~1 250` l.) puis **`T29b-1`** (`LockCOmegaThreeSector2EoGeFiveComplete.lean`, `~1 350` l.) et **`T29b-2`** (`LockCOmegaThreeEoThreeDeep.lean`, `~1 300` l.) ; Track B (Sprint 51) explore `NTermABC` / *abc* à `4` termes ou une obstruction diophantienne élémentaire sur `(e₀ = 2, q₀ = q_max)` et `(e_b = 1, a_b = 1, a₀ - u ∈ {1, 2})`.

---

## Blocage 3 — `T21 / V10 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (mur commun aux `5/5` verrous résiduels Volet B de [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean)). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockCEoOneAllKComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean) (`T21`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `100 %` de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`).
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : aligne les `5` verrous Volet B sur `K_d < omega P.index`.
- **Point de rupture (le « mur »)** : `Assumptions.JointRadicalBoundStmt` ne contrôle pas la croissance en `k` de `C(k, η)` ni `deg(P_k)`, figeant chaque appel à `k = omega P.index`.
- **Tentatives écartées** : approche `T20` Blocs 2–4 en `Fin (k + 2)` (`[SUPERSÉDÉ]` par `T21`) ; `BakerExplicitABCStmt` uniforme sur `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**, qualité `< 1`).
- **Action suivante proposée** : conserver `T21`/`V10` clos et intégrer les avancées Volet A (`T26 + T27 + T28a + T29a + T29b-1`) dans la future consolidation **`V11` (`AssemblyStatusV11.lean`)**.

---

## Blocage 4 — `T19 / T22 / V10 (Frontière Volet A Verrou B — [CONJECTURE / NON PROUVÉ]) : Dominance S_1^s (P.p % 12 = 1) & α = 5, p % 3 = 2 sous EffectiveABC seul`

- **Sous-problème visé** : sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), fermer en Verrou B la concentration dans `S_1^s` (`P.p ≡ 1 [12]`, `|S_1^s| ≥ 3` / `≥ 4`) et le régime `α = 5, p % 3 = 2` (`W ≤ 24`, `3 ≤ |S_p|`) sur `ResLockB*V10`. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean) (`T22`, `10/10` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : élimine `100 %` de `P.p % 3 = 2` pour `9 ≤ P.α` sous `EffectiveABC` seul, prouve la dominance `S_1^s` et force `W ≤ 24` à `α = 5`.
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : propage `T22` à coût `B` nul dans `ResLockB*V10`.
- **Point de rupture (le « mur »)** : chaque équation *abc* 3-termes `q^2 + q + 1 = L_q p^{a_q}` plafonne `a_q ≤ α/3 + O(1)`, compatible avec `∑ a_q ≈ α` dès `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`).
- **Tentatives écartées** : réciprocité `Φ₅` sur `D * q = p^2 ± p + 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**) ; `p^2 ∤ q^2 + q + 1` sur `P.u` (`p = 181, q = 313`) ; `Q ∤ q^2 + q + 1` (`Q = 13, q = 3`).
- **Action suivante proposée** : garder **`T24a` / `T24b`** (`OmegaIndexLeTwoCore.lean` ≤ `1 500` l., incluant le Split-Miracle `α = 5 ∧ p % 3 = 2`) en réserve P2 après clôture de `T29a` et `T29b-1`.

---

## Blocage 5 — `T18 & T25b / V10 (Frontières Axes 3 & 4 — [CONJECTURE / NON PROUVÉ]) : Feuille radicale C1/C2 sous 5/8 (n ≤ K^100) & exposants uniformes premiers e_q ∈ {6, 8, 9, 11, 14, 15}`

- **Sous-problème visé** : (a) **Axe 4** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant `n ≤ K^100` ; (b) **Axe 3** : éliminer inconditionnellement (`100 % ℕ`) les `6` exposants uniformes `e_q ≤ 15` à `2 e_q + 1 = ℓ ∈ {13, 17, 19, 23, 29, 31}` premier (`M^{12}..M^{30}`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) & [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`19/19` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : `2 621 440 * rad^8 < n^5`, `2^21 * rad^8 < n^5` (`33 550 336 < n`), destruction `H2a` à `31/50`, dichotomie `327 * K^4`, mur LP `ℚ` `5/8`.
  2. `SteuerwaldExtended`, `EvenExponentsObstructions`, `KanoldUniformExponents{,V2,V3}` — **`[PROUVÉ LEAN]`** : **`16`** exposants uniformes éliminés + `6` classes infinies.
- **Point de rupture (le « mur »)** :
  - **Axe 4** : dépasser `5/8` globalement exige `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)`.
  - **Axe 3** : pour `2 e + 1 = ℓ ≥ 13` premier, seul `Φ_ℓ(q)` (degré `≥ 12`) est disponible ; sans Pocklington multi-étages `> 2^40` et branchement `r ≡ 1 [4]`, les chaînes zéro-branchement s'interrompent.
- **Tentatives écartées** : `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `8 589 869 056 = 2^16 * 131071`) ; recherche zéro-branchement `r < 2 × 10^6, r ≡ 3 [4]` sur `e_q ∈ {6, 8, 9, 11, 14, 15}` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**).
- **Action suivante proposée** : laisser `T18` et `T25b` clos (`proved`) ; réserver les extensions Axe 3 (ex. Kanold–Fermat V4) et Axe 4 à Track B / sprints ultérieurs après consolidation de `T29a`, `T29b-1` et `V11`.
