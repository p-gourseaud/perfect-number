# Rapport d'avancement — Sprint 50 (Cycle 76)

- **Horodatage** : `2026-12-19T07:21:26+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009`
- **Voies actives** : Track A (Lean `xhigh`, `code=0`, rollback hôte) | Track B (Math+SymPy `xhigh`, `code=0`, DAG complet + `5` sondes `--stdin` PASS) | Track C (`code=0`)
- **Statut compilation Lean** : **`statut Lean = 0` (ÉCHEC DE VALIDATION HÔTE — rollback `.lean` automatique vers `0d654fb` / socle `.lean` `8c0f9c8`)**. Le socle restauré compile intégralement via `lake build` (`7 863` jobs, `75` modules exportés dans `Strategy.Proofs`, `0` `sorry` nouveau hors les `2` conjectures ouvertes `PerfectNumber/OddPerfect.lean:16-17` et `PerfectNumber/EvenPerfect.lean:70-71`).

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Aucun nouveau théorème `[PROUVÉ LEAN]` intégré au Sprint 50 (`statut Lean = 0`).**
- **Bilan exact de la tentative scindée sur `T28b`** (journal hôte [lean_run_20261218_2009.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_2009.log)) :
  - `lake build` sur les `75` modules exportés a réussi (`Build completed successfully (7863 jobs)`).
  - Track A a correctement appliqué la scission en deux fichiers séparés (`LockCOmegaThreeEoThreeAndSector2Sector2.lean` et `LockCOmegaThreeEoThreeAndSector2Cases.lean`) :
    - `strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2Sector2.lean` a passé la vérification ciblée hôte **sans erreur** ;
    - `strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2Cases.lean` a échoué sur **uniquement `4` erreurs identiques** de type `Application type mismatch` aux lignes `1530`, `1538`, `1547` et `1577` : passage de `Nat.cast_nonneg _` à `pow_lt_pow_left₀` là où `0 ≤ ↑(radical P.index) ^ 58`, `0 ≤ ↑q₀ ^ 175` ou `0 ≤ ↑q₀ ^ (2 * 480 - 12)` exigeait `pow_nonneg (Nat.cast_nonneg _) _` (ou `by positivity`).
  - Conformément à l'invariant d'intégrité, le harnais hôte a supprimé les deux fichiers non validés et restauré l'arborescence `.lean` au dernier commit vert (`8c0f9c8` / `0d654fb`) : [LockCOmegaThreeEoThreeAndSector2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean) conserve intactes ses **Slices 1–2 (`1 477` lignes, `13` théorèmes publics + `3` combinateurs, `13/13` `#print axioms` purs)** du Sprint 48.
  - **Règle de rotation appliquée** : après deux rollbacks consécutifs sans nouveau lemme Lean committé (Sprints 49 et 50), **`T28b` atteint `sprints_bloques = 2` et bascule en `blocked`** dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md). L'essaim bascule immédiatement en Sprint 51 Track A sur **`T29a`** (`LockCOmegaThreeEoFourAllQ0Complete.lean`, promue `P1`).
- **Socle `[PROUVÉ LEAN]` intact** : `75` modules exportés dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) (`7 863` jobs), dont `T26a–c + T27` (`100 %` `ω(d) = 3, e₀ = 1`) et `T28a` ([LockCOmegaThreeEoFourComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean), `1 151` l., `6` thms, `100 %` `e₀ = 4, q₀ = q_max`).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober` / Track B)

Six nouveaux scripts Python autonomes (zéro `.lean` modifié, zéro `lake build` invoqué) ont été produits et exécutés avec succès (`code=0`) dans `proofs_or_notes/scripts/` pour certifier **`T29a`**, **`T29b-1`** et **`T29b-2`** à **coût strictement NUL** sur `hR_v10 := max (max (9^21 * M₀^33) (M₉₆^169)) (M₄₈₀^745)` :

| Script (`proofs_or_notes/scripts/`) | Statut | Portée & résultat vérifié |
| :--- | :---: | :--- |
| [sprint_50_trackB_master_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_master_verify.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`exit 0`, `4/4` batteries `PASS`, `2 711` nœuds AST, **`0` `float`**) | Certifie en arithmétique exacte (`int`/`Fraction`/SymPy) toutes les constantes non asymptotiques des percées D1–D4 (`e₀ ≥ 7` `M₉₆^11`, `e₀ = 6` `M₉₆^12`/`M₉₆^11`, `e₀ = 5` `v = 0, u = 1` `M₄₈₀^142`/`M₉₆^14`/`M₉₆^33`, D3.1 `a₀ ≠ u + 3m`, D4.1 mod `4`, D4.2 `e₂ = 2, a₂ = 1, b₁ = 0` uniforme `M₄₈₀^75`/`M₄₈₀^302`, D4.3 `q₂ = 7 ⇒ q₀ = 57`) et le filtre `descartesSpoof`. |
| [sprint_50_trackB_explore_new.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_explore_new.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Exploration exacte des bornes D1–D4 et recherche exhaustive de solutions premières sur le système résiduel `(e_b = 1, a_b = 1, v = 1)` (`q₀ ≤ 97, u ≤ 2, k < 200` : `0` solution trouvée). |
| [sprint_49_trackB_lean_probe_pure_nat.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_pure_nat.py) | **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** *(sonde `--stdin` `-DwarningAsError=true` `exit 0`, `18.32 s`, `11/11` `#print axioms` purs ; non encore committé en `.lean`)* | Valide dans le noyau Lean `v4.37.0` les `11` théorèmes purs `ℕ` de Sprint 49 (`T29a`, `T29b-1`, `T29b-2`). |
| [sprint_50_trackB_lean_probe_new_pure_nat.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_lean_probe_new_pure_nat.py) | **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** *(sonde `--stdin` `-DwarningAsError=true` `exit 0`, `6.74 s`, `5/5` `#print axioms` purs ; non encore committé en `.lean`)* | Valide les `4` nouveaux théorèmes purs `ℕ` (D3.1 `¬ 3 ∣ a₀ - u`, D4.1 mod `4` `3 b₁ ≠ 2 e₁`, D4.2a `q₀ = 2801`, D4.3 `q₀ = 57`) + `descartesSpoof_and_t29_t30_filter`. |
| [sprint_50_trackB_lean_probe_t29a_verified.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_lean_probe_t29a_verified.py) | **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** *(sonde `--stdin` `-DwarningAsError=true` `exit 0`, `10.04 s`, `5/5` `#print axioms` purs ; non encore committé en `.lean`)* | Valide sans avertissement (`0` `mul_left_comm` inutilisé) les `5` moteurs *abc* de **`T29a`** (`max rad < M₉₆^72 << M₉₆^169`). |
| [sprint_50_trackB_lean_probe_t29b_new_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_lean_probe_t29b_new_abc.py) | **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** *(sonde `--stdin` `-DwarningAsError=true` `exit 0`, `10.55 s`, `8/8` `#print axioms` purs ; non encore committé en `.lean`)* | Valide les `4` moteurs *abc* de `T29b` + les `4` nouveaux moteurs D1 (`e₀ ≥ 7`, `e₀ = 6`), D2.1 (`ratio 8/13`, `M₄₈₀^142`) et D4.2b (`e₂ = 2, a₂ = 1, b₁ = 0` uniforme tout `e₁ ≥ 3`, `M₄₈₀^302`). |
| [sprint_50_trackB_lean_probe_d2_eb1_and_d1_6.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_lean_probe_d2_eb1_and_d1_6.py) | **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** *(sonde `--stdin` `-DwarningAsError=true` `exit 0`, `11.44 s`, `3/3` `#print axioms` purs ; non encore committé en `.lean`)* | Valide `alpha_one_eq2_any_G_n96_t50` et les `3` moteurs *abc* D2.2a/b (`e₀ = 5, v = 0, u = 1, a₀ = 2, e_b = 1` : `M₉₆^14`/`M₉₆^33`) et D1.5 (`e₀ = 6, e_b = 2, a₀ = 1, a_b = 3` : `M₉₆^11`). |

> *(Distinction stricte : les `32` théorèmes validés par sondes `--stdin` dans `proofs_or_notes/scripts/` sont classés `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`, et **non** `[PROUVÉ LEAN]`, tant qu'ils ne sont pas formalisés dans un module `.lean` exporté et validé par `lake build`.)*

### Points `[RÉFUTÉ + CONTRE-EXEMPLE]`

- **`ABC2` uniforme à `ε = 1/480` sur `2 b₁ ≥ e₁ + 3` quand `e₁ → ∞` dans `(e₀ = 3, e₂ = 2, a₂ = 1)` — `[RÉFUTÉ + CONTRE-EXEMPLE]`** : la marge `(4 b₁ - 2 e₁ - 5)/(8 e₁ - b₁)` s'effondre en `1/(8 e₁ - b₁) → 0` (remplacé par la borne uniforme sur `b₁ ≥ e₁ ≥ 3`, où l'excès reste strictement positif).
- **`Eq1`/`Eq2` seuls sur `Tuple 1` et `Tuple 2` à `e₀ = 5` (Secteur 2, `e_b = 2`) — `[RÉFUTÉ + CONTRE-EXEMPLE]`** : confirmé et contourné en pur `ℕ` (mod `11` et mod `4`, validé par sonde `--stdin`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **Fiche DAG consolidée** : [sprint_50_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_50_trackB_dag.md) — **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`**, structurée en **3 modules atomiques `≤ 1 400` lignes** (`0` `instance`, `0 Poly = 0`, coût NUL sur `hR_v10`) :
  1. **`T29a` (`LockCOmegaThreeEoFourAllQ0Complete.lean`, `~1 250` l., `11` thms)** : ferme **`100 %` de `e₀ = 4` sur TOUT `ω(d) = 3`** (supprime la condition `q₀ = q_max` de `T28a`, avec `ZERO GAPS` vérifié et `100 %` des moteurs validés par sonde `--stdin`).
  2. **`T29b-1` (`LockCOmegaThreeSector2EoGeFiveComplete.lean`, `~1 350` l., `15` thms)** : ferme **`100 %` de Secteur 2 `(v = 0, u = 1)` et `(v = 1, u ≥ 1, e_b ≥ 2)` pour TOUT `e₀ ≥ 5`** (donc **`100 %` de `4 ≤ e₀` sur TOUT `ω(d) = 3`** hors le seul système `(5 ≤ e₀, e_b = 1, a_b = 1, v = 1, ¬ 3 ∣ a₀ - u)` grâce aux percées **D1**, **D2** et **D3.1**).
  3. **`T29b-2` (`LockCOmegaThreeEoThreeDeep.lean`, `~1 300` l., `11` thms)** : ferme **`100 %` de `Case 3A` (`e₀ = 3`) tout `e₂ ≥ 1`**, `e₂ = 2, a₂ = 0, (g₁ ≥ 1 ∨ 1 ≤ g₂ ≤ 3)`, **`100 %` de `e₂ = 2, a₂ = 1, b₁ = 0`** (tout `e₁ ≥ 1`, théorème uniforme **D4.2** `M₄₈₀^302`), `e₂ = 1, Case 3B, b₁ = 0, (g₂ = 1 ∨ a₂ = 0)` (**D4.3**) et le kill mod `4` `3 b₁ ≠ 2 e₁` (**D4.1**).
- **Ce qui demeure `[CONJECTURE / NON PROUVÉ]`** : les `4` dernières poches de `ω(d) = 3` en Volet A (`e₀ = 2, q₀ = q_max` ; `e₀ = 3, e₂ = 2` sur `3 b₁ = 2 e₁ ± 1` et `a₂ = 1, 1 ≤ b₁ < e₁` ; `e₀ = 3, e₂ = 1, Case 3B` avec `1 ≤ b₁` ou `a₂ = 1, b₁ = 0, g₂ = 0` ; Secteur 2 `(e_b = 1, a_b = 1, v = 1, a₀ - u ∈ {1, 2})` pour `5 ≤ e₀` et `e₀ ∈ {2, 3}`), ainsi que les 3 murs transversaux (Volet B `K_d < ω(d)`, Verrou B dominance `S_1^s`, Axes 3/4).

---

## 4. Gain réel par rapport au sprint précédent

- **Track A (Lean)** : **gain net = `0` théorème committé** (rollback hôte sur seulement `4` arguments `Nat.cast_nonneg` dans `LockCOmegaThreeEoThreeAndSector2Cases.lean`, alors que `LockCOmegaThreeEoThreeAndSector2Sector2.lean` passait à `0` erreur). Conformément à la règle de rotation, **`T28b` passe à `blocked` (`sprints_bloques = 2`)** afin de ne pas gaspiller un 3e sprint sur la même piste.
- **Track B (Math + SymPy + Sondes noyau Lean)** : **percée décisive** par rapport au Sprint 49 — non seulement les `20` théorèmes de Sprint 49 sont désormais validés sous `-DwarningAsError=true` (`0` warning, `#print axioms` purs), mais **4 nouvelles percées (`D1–D4`, `+12` théorèmes validés par sondes `--stdin`, total `32/32` purs)** réduisent `100 %` de `ω(d) = 3, 4 ≤ e₀` au seul système `(5 ≤ e₀, e_b = 1, a_b = 1, v = 1, ¬ 3 ∣ a₀ - u)` et ferment intégralement `e₀ = 3, e₂ = 2, a₂ = 1, b₁ = 0`, le tout livré en **3 modules prêts-à-formaliser `≤ 1 400` l.** dans [sprint_50_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_50_trackB_dag.md).

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 51)** : **ROTATION IMMÉDIATE hors `T28b` (`blocked`)** vers **`T29a`** (`strategy/Strategy/Proofs/LockCOmegaThreeEoFourAllQ0Complete.lean`, `~1 250` l., promue `P1` — `100 %` des moteurs déjà validés par sondes `--stdin` `-DwarningAsError=true`, sans dépendance sur les Slices 3–5 de `T28b`), puis enchaîner sur **`T29b-1`** (`LockCOmegaThreeSector2EoGeFiveComplete.lean`, `~1 350` l.). *(Veiller strictement à utiliser `by positivity` / `pow_nonneg (Nat.cast_nonneg _) _` sur tout `pow_lt_pow_left₀` et à couper à `T-7 min` [`IMP-11`].)*
- **Track B (Sprint 51)** : explorer en parallèle (a) une obstruction pure `ℕ` ou `NTermABC` / *abc* à `4` termes sur `(e₀ = 2, q₀ = q_max)` et sur le dernier système `4 ≤ e₀` `(e_b = 1, a_b = 1, a₀ - u ∈ {1, 2})`, ou (b) un front orthogonal à haut rendement (`Axe 3` Kanold–Fermat V4 / `Verrou B` `S_1^s`) et préparer la spécification **`V11` / `V12`** post-`T29a`.
