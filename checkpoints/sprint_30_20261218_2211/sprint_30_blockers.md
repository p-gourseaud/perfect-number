# Rapport de blocages — Sprint 30 (Cycle 56 — Track A)

- **Horodatage** : `2026-12-18T22:06+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim. **Aucune rotation au Sprint 30** :
  - Track A : **`T17` Passe 1 / Checkpoint A (`LockCEoOneDeep.lean`, Blocs 0–2) a livré `9` théorèmes publics compilés & audités (`1 390` l., `0 sorry`, `0 instance`, `57` modules, `7 827` jobs, Gate 1 & Gate 2 `PASS`)** — le compteur demeure à **`sprints_bloques = 0`** et **`T17` passe à `in-progress`** pour achever les Blocs 3–5 en Sprint 31 (Passe 2) ;
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  *(Note : les scripts parallèles `proofs_or_notes/scripts/sprint_30_trackB_*.py` sont traités par la session Track B parallèle et restent hors du périmètre de vérification Track A.)*

---

## Blocage 1 — `T17 (Passe 2 — Blocs 3–5) : Finalisation Lean de T17-D, T17-C/A2 et T17-E`

- **Sous-problème visé** : formaliser les Blocs 3–5 (tranches 7–17, théorèmes 10–20) dans [LockCEoOneDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneDeep.lean) : Cas A complet `T17-D`, exposants élevés & cofacteurs bornés `g ≤ G₀` (`T17-C` / `T17-A2`), fermeture `100 %` de `ω(d) = 3` en `e₀ = 1` (`T17-E`), pont `assembly_v7_e0_one_omega_three_bridge` et filtre `descartesSpoof_and_eo_one_deep_filter`. Statut : `[ESQUISSE COMPLÈTE / NON ENCORE FORMALISÉ EN LEAN]` (vérifié numériquement `6/6` batteries dans `sprint_28_trackB_t17_verify.py`).
- **Compteur de stagnation** : `sprints_bloques = 0` (Checkpoint A Blocs 0–2 validé en Sprint 30).
- **Chaîne déductive atteinte** :
  1. `T17` Blocs 0–2 (`LockCEoOneDeep.lean`, `1 390` l., `9` théorèmes publics) : socle `_e1`, `T17-B`, bornes modulaires `a ∈ {1, 2}`, Goormaghtigh complet, et **`T17-A1`** (`e₀ = 1, g = 1` pour tout `k ≥ 1` + enveloppe uniforme `k ≤ K_d`) — **`[PROUVÉ LEAN]`**.
  2. `sprint_28_trackB_t17_verify.py` (`6/6` batteries `int`/`Fraction`/`SymPy`, `0.21 s` / `0.522 s`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : les sondes exploratoires `sprint_29_trackB_t17_probes_{3,4,5}.py` échouent à la compilation sur `HEAD` (`lake env lean --stdin -DwarningAsError=true`) pour des motifs purement tactiques/API (`maxRecDepth` / `maxHeartbeats` sur `ring`/`simp`/`ac_rfl` au-dessus des `set`-bindings `P_rest` et `R'`, dépréciations `push_neg` → `push Not` et `Finset.nonempty_iff_ne_empty` → `Finset.ne_empty_iff_nonempty`, champ inexistant `P.hp_mod_four` vs `P.hp_mod`, et `rfl` sur égalités de sommes/produits) ; l'exécution de Passe 2 a été interrompue proprement au seuil `IMP-11` (`21:05:00Z`) après Checkpoint A.
- **Tentatives écartées** : les sondes brutes non découpées (`sprint_28_trackB_t17_lean_probes.py` et `sprint_29_trackB_t17_probes_{3,4,5}.py`, toutes `[SONDE LEAN FAIL]`) ne compilent pas directement en bloc monolithique ; en Checkpoint A, il a été démontré qu'éviter `classical` sur `Finset.univ.erase`, utiliser `simp only` pour `mul_one`, et appliquer `generalize` avant `ring` élimine les dépassements `maxRecDepth`.
- **Action suivante proposée** : achever **`T17` Passe 2 (Blocs 3–5)** au Sprint 31 par tranches atomiques `≤ 350` lignes en réutilisant les lemmes du Bloc 0/1 et les schémas `generalize` + lemmes purement `ℝ` validés en Checkpoint A.

---

## Blocage 2 — `T17 : Mur quadratique Volet B en e₀ = 1, 1 < g, 4 ≤ ω(d)`

- **Sous-problème visé** : éliminer `e₀ = 1, 1 < g` sur `hResC_gt1_J` (`k ≤ K_d`) lorsque `4 ≤ ω(d)` (5 survivants quadratiques en `ω(d) = 4` sans `Eq_ex`, hors portée de `T17-E` qui ferme `ω(d) = 3` et de `T17-A2` qui borne `g ≤ G₀`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `AssemblyStatusV7.lean` (`[PROUVÉ LEAN]`) : abaisse le plafond Volet B à `e₀ = 1` exact.
  2. `LockCEoOneDeep.lean` Checkpoint A (`[PROUVÉ LEAN]`) : ferme `100 %` de `e₀ = 1, g = 1` (tous `k ≥ 1`) et prouve `T17-B` + Goormaghtigh complet.
  3. `sprint_28_trackB_t17_verify.py` (`[VÉRIFIÉ NUMÉRIQUEMENT]`, Batterie 6) : cartographie exacte de la frontière `4 ≤ ω(d)` et compatibilité avec `descartesSpoof`.
- **Point de rupture (le « mur »)** : dans les régimes quadratiques sans `Eq_ex` pour `1 < g` et `4 ≤ ω(d)`, les inégalités d'échelle LP (`Eq0 + Eq1 + JRB + Eq_i + modulaire`) admettent des solutions non triviales tant que `g` n'est pas borné.
- **Tentatives écartées** : les égalités d'échelle LP seules ne séparent pas ces régimes des solutions quadratiques de type Pell / `descartesSpoof`.
- **Action suivante proposée** : achever d'abord `LockCEoOneDeep.lean` Passe 2 (qui ferme `100 %` de `ω(d) = 3` et `g ≤ G₀`), puis explorer sur Track B des obstructions non-LP en `4 ≤ ω(d)`.

---

## Blocage 3 — `T18 : Mur structurel LP exact de l'Axe 4 à l'exposant 5/8 = 0.625 (double mur H2a + C1/C2)`

- **Sous-problème visé** : améliorer inconditionnellement `3072 * (radical n)^8 < n^5` (`RadicalRegimeTightV3.lean` / `AssemblyStatusV7.lean`, exposant `5/8 = 0.625`) vers un exposant strictement inférieur `5/8 - δ` (ex. `rad(n)^13 < n^8` ou `rad(n)^5 < C * n^3`). Statut : `[CONJECTURE / NON PROUVÉ]` (mur LP exact à `5/8` `[PROUVÉ LEAN]` dans `klurman_five_eighths_lp_wall_exact_certificates`).
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `RadicalRegimeTightV3.lean` + `AssemblyStatusV7.lean` : **`3072 * (radical n)^8 < n^5`**, 3 régimes sous-`5/8`, `1402843 * P.p^2 < 7082 * P.m^2`, `8128 < n` optimal et mur LP `5/8` dans `ℚ` — **`[PROUVÉ LEAN]`**.
  2. `sprint_27_trackB_radical_v3_verify.py` (`6/6` batteries PASS en `4.041 s` / `4.416 s`) — `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : double mur logarithmique exact à `x_rad = 5/8` atteint simultanément par **H2a** `(1/3, 1/3, 1/6, 1/24, 5/8)` et **C1/C2** `(1/4, 3/8, 1/8, 1/8, 5/8)` ; aucun levier multiplicatif unique (`xp ≤ 1/4` ou `k ≥ n^(1/40)`) n'abaisse les deux points simultanément.
- **Tentatives écartées** : raffiner la constante de `C * P.p^3 < n` (`403`, `116467`, `1402843`) ou tester `P.m ≤ 15 * P.p` (`7082 * 15² = 1 593 450 > 1 402 843`) — `[RÉFUTÉ + CONTRE-EXEMPLE]`.
- **Action suivante proposée** : explorer un levier non-multiplicatif couplant minoration polynomiale `m / rad(m) ≥ n^δ` et exclusion du régime quasi-Dris `p ~ m` en H2a, ou exploiter `3072 * rad^8 < n^5` dans `T19` (`GoalNoOddPerfectBelow > 10^17`).

---

## Blocage 4 — `Verrous B/C Volet B : Dépendance dimensionnelle k = ω(d) et |S_p| dans JointRadicalBoundStmt`

- **Sous-problème visé** : supprimer les hypothèses de dimension bornée `ω(d) ≤ K_d` et `|S_p| ≤ K_p` dans les réductions Volet B de `AssemblyStatusV7.lean` (`hResB_not3_J`, `hResB_alpha_ge17_J`, `hResC_alpha_ge5_J`, `hResC_g1_J`, `hResC_gt1_J`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `LockBAlphaFiveJointRadical.lean`, `LockCEoGeThreeComplete.lean`, `LockCEoTwoComplete.lean`, `AssemblyStatusV7.lean` (plafond `e₀ = 1`) et désormais `LockCEoOneDeep.lean` Checkpoint A (fermeture `e₀ = 1, g = 1` à `k ≤ K_d`) — **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : dans `JointRadicalBoundStmt`, `C(k, η)` et `Poly_k : MvPolynomial (Fin k) ℚ` dépendent explicitement de `k`, bloquant toute borne uniforme lorsque `K_d < ω(d)` ou `K_p < |S_p|`.
- **Tentatives écartées** : passage direct à un sup non borné sur `k : ℕ` (impossible sans hypothèse uniforme en `k` dans `JointRadicalBoundStmt`).
- **Action suivante proposée** : conserver `(K_d, K_p)` en Volet B et achever **`T17` Passe 2** (`LockCEoOneDeep.lean` Blocs 3–5) puis **`T19`** (`GoalNoOddPerfectBelow > 10^17`).
