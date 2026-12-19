# Rapport de blocages — Sprint 41 (Cycle 67)

- **Horodatage** : `2026-12-19T03:15+01:00` (`2026-12-19T02:15Z`)
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Aucune nouvelle rotation déclenchée au Sprint 41** : **`T24`** (`OmegaIndexLeTwoComplete.lean`) subit son **1er** échec de validation hôte (`sprints_bloques : 0 → 1 < 2`) et reste donc `in-progress` (seuil de rotation `2` atteint si le Sprint 42 échoue également à valider `T24`).
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  - Les quatre autres entrées ci-dessous actualisent les **4 murs mathématiques ouverts** (`[CONJECTURE / NON PROUVÉ]`, `sprints_bloques = 0`, enrichis des falsifications Track B du Sprint 41).

---

## Blocage 1 — `T24 : Fermeture complète de omega P.index ≤ 2 (OmegaIndexLeTwoComplete.lean) — [BLOQUÉ LEAN]`

- **Sous-problème visé** : formaliser et auditer sans `sorry` ni avertissement (`-DwarningAsError=true`) `strategy/Strategy/Proofs/OmegaIndexLeTwoComplete.lean` (`1` `@[expose] def` `pureVPreimagesValSum` + `11` théorèmes publics : réciprocité demi-équations `100 % ℕ` + kill `(3*q₀ - 2)^2 - 16`, dominance Verrou C ≥ 92 %, fermeture `100 %` de `omega P.index ≤ 2` pour tous `P.α ≥ 1` sous 4 variantes *abc*, Split-Miracle `P.α = 5 ∧ P.p % 3 = 2`, ponts `V8` & `V9`, filtre `descartesSpoof`). Statut : **`[BLOQUÉ LEAN]`** *(esquisse `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`, `0` module committé après rollback)*.
- **Compteur de stagnation** : `sprints_bloques = 1` *(attention : dernière tentative au Sprint 42 avant rotation `blocked` à `sprints_bloques = 2`)*.
- **Chaîne déductive atteinte** :
  1. [sprint_39_trackB_t24_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_39_trackB_t24_exact_verify.py) (`exit 0`, `0.086 s`, `6/6` batteries PASS, `0` `float`, `5 895` paires exactes) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  2. [sprint_41_t24_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_41_t24_dag.md) (`11` tranches atomiques `Slice 0`–`Slice 10`) & [sprint_41_trackB_t24_v9_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t24_v9_lean_probe.py) (`3 072` l.) — **`[ESQUISSE COMPLÈTE]`**.
  3. Prérequis amont (`T10`, `T19`, `T22`, `V8`, `V9`) — **`[PROUVÉ LEAN]`** (`66` modules, `7 845` jobs, commit `a177c4a`).
  4. Formalisation Track A jusqu'à `~2 455+` lignes de `OmegaIndexLeTwoComplete.lean` (`Slices 0–5` franchies avant blocage sur `Slice 6–7` et expiration du budget `1500 s`).
- **Point de rupture (le « mur »)** : double blocage opérationnel/tactique lors de la validation hôte (`durée = 1503 s`, `logs/lean_run_20261218_2009.log`) :
  1. Volume monolithique (`~3 060` lignes en 11 tranches dans un seul fichier) ayant consommé tout le budget `1500 s` avant l'audit final ;
  2. `4` erreurs locales + `1` avertissement résiduels dans `OmegaIndexLeTwoComplete.lean` au moment de l'arrêt :
     - `l. 2113:35` & `l. 2236:35` : `error: Tactic 'rewrite' failed: Did not find an occurrence of the pattern` ;
     - `l. 2117:82` : `error: unsolved goals` (identité algébrique `6^286 * K(1/96)^96 * (z₁ * z₂)^572 * p^286 = 6^286 * K(1/96)^96 * (p^286 * ((z₁ * z₂)^2)^286)`) ;
     - `l. 2224:27` : `warning: This simp argument is unused: mul_assoc` ;
     - `l. 2455:37` : `error: invalid '▸' notation, the equality hPv : P.v = z₂ * y` (ni le membre gauche ni le droit n'apparaît dans `z₁ ∣ y`).
- **Tentatives écartées** : écrire tout `T24` (`~3 060` l.) en un seul fichier monolithique sur un seul sprint de `1500 s` (déclenche le timeout + rollback intégral).
- **Action suivante proposée** : au Sprint 42, **scinder `T24` en 2 modules indépendants plus courts** (`≤ 1 500` l. chacun, ex. `OmegaIndexLeTwoCore.lean` pour `Thm 1–4` puis `OmegaIndexLeTwoComplete.lean` pour `Thm 5–11`, ou corriger d'emblée les 5 lignes `2113/2117/2224/2236/2455` via `ring` / `rw [hPv]`) afin de valider `lake build` bien sous `1500 s`, ou prioriser `T25a` + `T25b` (`~1 290` l. et `~1 154` l., sondes `--stdin` déjà `exit 0` en `< 13 s`).

---

## Blocage 2 — `T21 / V9 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (mur unique commun aux **5/5** verrous résiduels Volet B de `AssemblyStatusV9.lean`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockCEoOneAllKComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean) (`T21`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `100 %` de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`).
  2. [AssemblyStatusV9.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV9.lean) (`Thm 6`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : aligne les `5` verrous Volet B sur `K_d < omega P.index`.
  3. [sprint_41_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_41_trackB_dag.md) (`T25a` Bloc 1, sonde `--stdin` `exit 0`) — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : élimine `100 % ℕ` `P.s = 1` et borne la somme pur-`v` `≤ 1` à `e₀ = 1, g = 1` **pour tout `ω(d) ≥ 1`** (indépendant de `K_d`).
- **Point de rupture (le « mur »)** : `Assumptions.JointRadicalBoundStmt` quantifie `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` sans contrôle effectif en `k` sur `C(k, η)` ni `deg(P_k)`, figeant chaque invocation à `k = omega P.index`.
- **Tentatives écartées** : approche cas-par-cas `T20` Blocs 2–4 en `Fin (k + 2)` (**`[SUPERSÉDÉ]`** par `T21`) ; borne uniforme en `k` par `BakerExplicitABCStmt` sur `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : qualité *abc* `< 1`).
- **Action suivante proposée** : formaliser `T25a` (obstructions valables pour tout `ω(d)`) en Track A, puis rechercher en Track B des invariants globaux indépendants de `ω(d)`.

---

## Blocage 3 — `T19 / T22 / T25a / V9 (Frontière Volet A Verrou B & Verrou C — [CONJECTURE / NON PROUVÉ]) : Dominance S_1^s (P.p % 12 = 1) & Scission 1 + 1 sur ResLockCOmegaGe3G1V9 sous EffectiveABC seul`

- **Sous-problème visé** : sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), fermer (a) en Verrou B la concentration dans `S_1^s` (`P.p ≡ 1 [12]`, `|S_1^s| ≥ 3` / `≥ 4`) et `α = 5, p % 3 = 2` (`W ≤ 24`, `4 ≤ |S_p|` après `T24`), et (b) en Verrou C la scission **`v_{q₀} = 1 + 1`** sur `ResLockCOmegaGe3G1V9` (`ω(d) = 3, e₀ = 1, g = 1, P.s ≠ 1, q₀ % 12 = 11`) résiduelle après `T25a`. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean) (`T22`) & [AssemblyStatusV9.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV9.lean) (`V9`) — **`[PROUVÉ LEAN]`** : éliminent `100 %` de `P.p % 3 = 2` pour `9 ≤ P.α`, imposent `> 91 %` de dominance `S_1^s` et `W ≤ 24` à `α = 5`.
  2. [sprint_41_t24_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_41_t24_dag.md) (`T24`, Split-Miracle `α = 5, p % 3 = 2` + dominance Verrou C ≥ 92 %) — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  3. [sprint_41_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_41_trackB_dag.md) (`T25a`, sonde `--stdin` `exit 0` `12.46 s`) — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : ferme `100 %` de `q₀^2 ∣ σ(q₁^(2e₁))` à `ω(d) = 3, e₀ = 1` sous `EffectiveABC` seul (`N = 24`, `rad(d) < K(1/24)^33`), réduisant `ResLockCOmegaGe3G1V9` (`ω = 3, e₀ = 1`) à la seule scission `1 + 1`.
- **Point de rupture (le « mur »)** :
  - En Verrou B (`S_1^s`) : chaque équation *abc* 3-termes `q^2 + q + 1 = L_q p^{a_q}` plafonne `a_q ≤ α/3 + O(1)`, compatible avec `∑ a_q ≈ α` dès `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`).
  - En Verrou C (scission `1 + 1` post-`T25a`) : `2 s v^2 = q₀^2 + q₀ + 2` est une conique (genre `0`) à paramètre `s ∣ q₁ q₂` variable, et deux composantes à `v_{q₀} = 1` ne donnent que `q₁ q₂ ≲ q₀^{1+ε}` sous *abc* 3-termes seul.
- **Tentatives écartées** :
  - **Sprint 41** ([sprint_41_trackB_t25_scout.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25_scout.py)) : réciprocité `Φ₅` sur `D * q = p^2 ± p + 1` (`p^2 ∣ Φ₅(q)`) — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (`D^4 Φ₅(q) ≡ Φ₅(D) ± p(D^3 + 2D^2 + 3D + 4) [p^2]` ne borne `D` qu'à `D ≫ p^{1/4}`, soit `q ≪ p^{7/4}`, insuffisant face à `q > p^{97/102}`).
  - Historiques : `p^2 ∤ q^2 + q + 1` sur `P.u` (`p = 181, q = 313`), `Q ∤ q^2 + q + 1` (`Q = 13, q = 3`), Miracle Produit `S_1^s` + `P.s < p^α / v^2` (donne seulement `v < p^{α/4}`).
- **Action suivante proposée** : formaliser `T25a` (`LockCEoOneGOneVoletADeep.lean`) et `T24` en Track A au Sprint 42 ; étudier en Track B des couplages multiplicatifs/Eisenstein sur la scission `1 + 1` et sur `S_1^s`.

---

## Blocage 4 — `T18 / V9 (Frontière Axe 4 — [CONJECTURE / NON PROUVÉ]) : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant inconditionnellement le levier `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) & [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`19/19` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : `2 621 440 * rad^8 < n^5`, `2^21 * rad^8 < n^5` (`33 550 336 < n`), destruction `H2a` à `31/50`, dichotomie `327 * K^4`, mur LP `ℚ` `5/8`.
  2. [AssemblyStatusV9.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV9.lean) — **`[PROUVÉ LEAN]`** : propage intégralement `T18` dans les Volets 0, A et B.
- **Point de rupture (le « mur »)** : après destruction de `H2a` et fermeture de `6/7` sous-branches `C2`, dépasser globalement `5/8` exige une minoration en puissance de `n` de `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)`.
- **Tentatives écartées** : viser `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `8 589 869 056 = 2^16 * 131071`).
- **Action suivante proposée** : laisser `T18` et `V9` clos (`proved`) ; poursuivre en Track B l'étude arithmétique de la feuille `C1 / C2(2d-iii, e_t = 1)`.

---

## Blocage 5 — `T23 / T25b (Frontière Axe 3 — [CONJECTURE / NON PROUVÉ]) : Exposants uniformes premiers e_q ∈ {6, 8, 9, 11, 14, 15} (2e + 1 premier)`

- **Sous-problème visé** : éliminer inconditionnellement (`100 % ℕ`) les `6` exposants uniformes restants `e_q ≤ 15` où `2 e_q + 1 = ℓ ∈ {13, 17, 19, 23, 29, 31}` est premier (`M^{12}, M^{16}, M^{18}, M^{22}, M^{28}, M^{30}`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(les `5` nouveaux cas composites `e_q ∈ {25, 31, 34, 49, 62}` de `T25b` sont `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`, prêts pour Track A Sprint 42)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `SteuerwaldExtended`, `EvenExponentsObstructions`, `KanoldUniformExponents`, `KanoldUniformExponentsV2` (`T23`, intégrés dans `V9`) — **`[PROUVÉ LEAN]`** : ferment `11` exposants uniformes `e_q ∈ {1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17}` + 3 classes infinies `mod 21, 33, 35`.
  2. [sprint_41_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_41_trackB_dag.md) & [sprint_41_trackB_t25b_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25b_lean_probe.py) (`T25b`, `exit 0` `8.90 s`, `254` arêtes `< 310 000`) — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : 3 nouvelles classes infinies (`mod 35, 25, 51`) et `5` nouvelles éliminations composites **`e_q ∈ {25, 31, 34, 49, 62}`** (portant l'objectif à `16` exposants).
- **Point de rupture (le « mur »)** : lorsque `2 e + 1 = ℓ` est premier (`ℓ ≥ 13`), seul `Φ_ℓ(q)` (degré `ℓ - 1 ≥ 12`) est disponible ; sans Pocklington multi-étages `> 2^40` ni séparation explicite `P.p ≠ ℓ` et branchement sur `r ≡ 1 [4]`, les chaînes zéro-branchement s'interrompent avant `cap + 1`.
- **Tentatives écartées** :
  - **Sprint 41** ([sprint_41_trackB_t25_scout.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25_scout.py)) : `e_q = 6` (`2e+1 = 13`) sans Pocklington multi-étages + séparation `P.p ≠ 13` — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (chaîne `13 → {264031, 1803647} → 131 → 79` arrêtée à `5/14` pour `r ≤ 600 000` ; `Φ₁₃(7) = 16148168401` premier `≡ 1 [4]` sur `P.p = 13`).
  - Historique : recherche zéro-branchement `r < 2 × 10^6, r ≡ 3 [4]` sur `e_q ∈ {6, 8, 9, 11, 14, 15}` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**).
- **Action suivante proposée** : formaliser **`T25b`** (`KanoldUniformExponentsV3.lean`) en Track A au Sprint 42 (zéro branchement, zéro Pocklington, `< 10 s` en sonde) pour passer de `11` → `16` exposants uniformes éliminés.
