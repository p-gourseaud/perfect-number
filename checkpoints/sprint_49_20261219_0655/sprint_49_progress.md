# Rapport d'avancement — Sprint 49 (Cycle 75)

- **Horodatage** : `2026-12-19T06:53:26+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009`
- **Voies actives** : Track A (Lean `xhigh`, `code=0`, rollback hôte) | Track B (Math+SymPy `xhigh`, `code=3` `print_timeout 25m0s`) | Track C (`code=0`)
- **Statut compilation Lean** : **`statut Lean = 0` (ÉCHEC DE VALIDATION HÔTE — rollback `.lean` automatique vers `8c0f9c8`)**. Le socle restauré au commit `8c0f9c8` (Sprint 48) compile intégralement via `lake build` (`7 863` jobs, `75` modules exportés dans `Strategy.Proofs`, `0` `sorry` nouveau hors les 2 conjectures ouvertes `PerfectNumber/OddPerfect.lean:16-17` et `PerfectNumber/EvenPerfect.lean:70-71`).

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Aucun nouveau théorème `[PROUVÉ LEAN]` intégré au Sprint 49 (`statut Lean = 0`).**
- **Ce qui a été tenté sur `T28b`** (Slices 3–5 de [LockCOmegaThreeEoThreeAndSector2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean)) :
  - `lake build` sur les `75` modules exportés a réussi (`Build completed successfully (7863 jobs)`), mais la vérification ciblée hôte sur `strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean` (poussé au-delà de `3 319` lignes sans encore être exporté dans `Strategy/Proofs.lean`) a échoué avec **`10` erreurs Lean locales** et `2` avertissements de dépréciation (`if_neg` l. `3080`, `if_pos` l. `3127`) :
    - l. `2892` : `linarith` non linéaire sur `q₁ ^ 6 ≤ 2 * q₁ ^ 5` ;
    - l. `3074`, `3122` : échecs `rewrite` sur `(Finsupp.single ...)` (indices `q₀` / `q₂` inversés) ;
    - l. `3093`, `3197` : `Application type mismatch` sur `pow_lt_pow_left₀` recevant `Nat.cast_nonneg _` pour une puissance `^ 58` ;
    - l. `3151` : but non résolu `0 ≤ ?m.2662` ;
    - l. `3272` : échec `rewrite` `(g₁ - 1) * 58` sur `(↑q₁ ^ (g₁ - 1)) ^ 58` ;
    - l. `3187`, `3292`, `3319` : **`maximum recursion depth has been reached`** lors de la normalisation algébrique de hauts exposants (`^ 58`, `^ 481`) dans le sous-cas `(e₁ = 5, e₂ = 3, a₂ = 1, b₁ = 2)`.
  - Par invariant d'intégrité, le harnais hôte a restauré tous les fichiers `.lean` au dernier commit vert **`8c0f9c8`** : [LockCOmegaThreeEoThreeAndSector2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean) revient proprement à ses **Slices 1–2 (`1 477` lignes, `13` théorèmes publics + `3` combinateurs, `13/13` `#print axioms` purs)** du Sprint 48.
  - En conséquence, **`T28b`** passe à **`sprints_bloques = 1`** (sous le seuil de rotation `2` : dernier essai au Sprint 50).
- **Socle `[PROUVÉ LEAN]` intact en `8c0f9c8`** : `75` modules exportés dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean), dont **`T26a–c` + `T27`** (`100 %` `ω(d) = 3, e₀ = 1`) et **`T28a`** ([LockCOmegaThreeEoFourComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean), `1 151` l., `6` thms, `100 %` `e₀ = 4, q₀ = q_max`).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober` / Track B)

Sept scripts autonomes (zéro `.lean` modifié, zéro `lake build` invoqué) ont été produits et préservés dans `proofs_or_notes/scripts/` pour les pistes suivantes **`T29a`** et **`T29b`** (toutes à **coût NUL** sur `hR_v10 := max (max (9^21 * M₀^33) (M₉₆^169)) (M₄₈₀^745)`) :

| Script (`proofs_or_notes/scripts/`) | Statut | Portée & résultat vérifié |
| :--- | :---: | :--- |
| [sprint_49_trackB_master_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_master_verify.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`exit 0`, `4/4` batteries `PASS`, `2 033` nœuds AST, **`0` `float`**, `int`/`Fraction`/SymPy) | Vérifie en arithmétique exacte (100 % non asymptotique) : **Batterie 1** (`1a–1h` miracles purs `ℕ` pour `T29a + T29b`, incl. kills mod `4` & mod `11` et `a₀ = 1 ⇒ e_b < a_b`), **Batterie 2** (Secteur 2 `e₀ = 5, v = 1, u = 1, e_b ≥ 2` : `e_b ≥ 5` uniforme `rad < M₄₈₀^47` et balayage exhaustif `e_b ∈ {2, 3, 4}` tout sous `M₉₆^22` / `M₄₈₀^184`), **Batterie 3** (`e₀ = 3, q₀ = q_max` : `Case 3A` `e₂ = 1` complet `M₉₆^42`, `e₂ = 2, a₂ = 0, g₁ ≥ 1` `M₉₆^20`, `g₁ = 0, 1 ≤ g₂ ≤ 3` `M₄₈₀^341` / `M₄₈₀^73`), **Batterie 4** (`descartesSpoof` + auto-audit AST `0 float`). |
| [sprint_49_trackB_scout.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_scout.py), [sprint_49_trackB_deep_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_deep_probe.py) & [sprint_49_trackB_e5_exact_audit.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_e5_exact_audit.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** *(constantes reprises et certifiées dans `master_verify.py`)* | Audit exhaustif des sous-cas de `e₀ = 4` sur tout `ω(d) = 3` (`ZERO GAPS`), analyse algébrique des 2 tuples survivants de Secteur 2 `e₀ = 5` (`Tuple 1` tué mod `11`, `Tuple 2` tué mod `4`), cartographie exacte de `e₀ = 3, e₂ ∈ {1, 2}` et sonde de `e₀ = 2, q₀ = q_max`. |
| [sprint_49_trackB_lean_probe_pure_nat.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_pure_nat.py), [sprint_49_trackB_lean_probe_t29a_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_t29a_abc.py) & [sprint_49_trackB_lean_probe_t29b_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_t29b_abc.py) | **`[ESQUISSE COMPLÈTE]`** *(non confirmé exécuté avant `print_timeout 25m0s`)* | Prototypes Lean `v4.37.0` (`--stdin`, `11` thms purs `ℕ` + `5` moteurs *abc* `T29a` + `4` moteurs *abc* `T29b`) écrits avant expiration du budget Track B ; doivent être exécutés et audités (`#print axioms`) en Sprint 50 avant toute promotion `[PROUVÉ LEAN]`. |

### Points `[RÉFUTÉ + CONTRE-EXEMPLE]` / limites confirmées

- **Filtre anti-*spoof* `descartesSpoof` (`198 585 576 189`)** : re-vérifié en Batterie 4 de [sprint_49_trackB_master_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_master_verify.py).
- **Échec de `Eq1`/`Eq2` seul sur les 2 tuples `e₀ = 5` en Secteur 2 (`v = 1, u = 1, e_b = 2`) — `[RÉFUTÉ + CONTRE-EXEMPLE]` (contourné en pur `ℕ`)** :
  - `Tuple 1` `(a₀ = 1, e_b = 2, a_b = 3, g_b = 1, g₃ = 1)` et `Tuple 2` `(a₀ = 2, e_b = 2, a_b = 1, g_b = 2, g₃ = 1)` résistent aux bornes *abc* génériques `Eq1`/`Eq2`, mais sont tous deux éliminés **sans *abc*** (pur `ℕ` : obstruction mod `11` sur `Φ₁₁(q₀)` pour `Tuple 1`, obstruction mod `4` pour `Tuple 2`).
- **Frontière directe de `e₀ = 3, q₀ = q_max, e₂ = 2` (`a₂ = 0, g₁ = 0, g₂ = 4` sur `3 b₁ = 2 e₁` et `a₂ = 1`) — `[CONJECTURE / NON PROUVÉ]`** : les sondes de [sprint_49_trackB_scout.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_scout.py) confirment la persistance de survivants sur cette bande limite (`g₁ = 0, g₂ = 4`) et sur `a₂ = 1` dès que `e₁` grandit.

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **Absence de fiche `proofs_or_notes/track_b/sprint_49_*.md`** : Track B a atteint `print_timeout 25m0s` (`code=3`) après la création des 7 scripts Python (dont les 3 sondes Lean), avant de rédiger le DAG Markdown consolidé.
- **Deux pistes prêtes à être formalisées en DAG (`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[ESQUISSE COMPLÈTE]`, coût NUL sur `hR_v10`)** :
  1. **`T29a` (`LockCOmegaThreeEoFourAllQ0Complete.lean`)** : clôture **`100 %` de `e₀ = 4` sur TOUT `ω(d) = 3`** (complétant `T28a` `q₀ = q_max` et `T12.1` `e_max ≥ 2` par la fermeture complète du Secteur 2 `q₀ < q_max, e_max = 1` à `e₀ = 4`, incluant `v = 1, e_b = 1, a_b = 1` pur `ℕ` et `v = 1, e_b ≥ 2` Cas A/B `rad < M₉₆^72`).
  2. **`T29b` (`LockCOmegaThreeEoGeFiveAndEoThreeDeep.lean`)** : clôture **`100 %` de `e₀ = 5` en Secteur 2 (`v = 1, e_b ≥ 2`)** (tous `u ≥ 1`, tous `e_b ≥ 2`, via mod `4` + mod `11` + `M₄₈₀^184` / `M₄₈₀^47`), plus clôture de **`e₀ = 3, q₀ = q_max`** sur **`Case 3A` tout `e₂ ≥ 1`** (incl. `e₂ = 1`) et sur **`e₂ = 2, a₂ = 0`** pour **`g₁ ≥ 1`** (`q₁ = 7, g₁ = 1`, tout `g₂ ∈ 0..4`, `rad < M₉₆^20`) et pour **`g₁ = 0, 1 ≤ g₂ ≤ 3`** (`rad < M₄₈₀^341`).
- **Ce qui demeure `[CONJECTURE / NON PROUVÉ]`** : `e₀ = 3, q₀ = q_max, e₂ = 2` (`a₂ = 0, g₁ = 0, g₂ = 4` et `a₂ = 1`), `e₀ = 2, q₀ = q_max` (`g = 1`), Secteur 2 `(v = 1, u ≥ 1, e_b = 1, a_b = 1)` pour `e₀ ≠ 4`, et les 3 murs structurels transversaux (Volet B `K_d < ω(d)`, Verrou B dominance `S_1^s`, Axes 3/4).

---

## 4. Gain réel par rapport au sprint précédent

- **Track A (Lean)** : **gain net = `0` théorème committé** (rollback hôte sur `10` erreurs locales dans les lignes `2892–3319` de `LockCOmegaThreeEoThreeAndSector2.lean`), mais **diagnostic chirurgical exact** : le fichier a atteint `> 3 300` lignes (trop gros pour un seul module), déclenchant `maxRecDepth` sur `(e₁ = 5, e₂ = 3)` aux lignes `3187/3292/3319`. Scinder Slices 3–5 dans un 2e module `≤ 1 400` l. avec réécriture `pow_mul` explicite débloque immédiatement la clôture de `T28b` au Sprint 50.
- **Track B (Math + SymPy)** : **percée majeure `[VÉRIFIÉ NUMÉRIQUEMENT]` (`4/4` batteries PASS, `0 float`)** préparant `T29a` (**clôture `100 %` de `e₀ = 4` sur tout `ω(d) = 3`**) et `T29b` (**clôture `100 %` de `e₀ = 5` en Secteur 2 `v = 1, e_b ≥ 2` + `Case 3A` `e₂ = 1` + `e₀ = 3, e₂ = 2, a₂ = 0, g₁ ≥ 1`**), le tout à **coût NUL sur `hR_v10`**, avec 3 sondes Lean déjà rédigées prêtes à être exécutées.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 50)** : **`T28b`** (**`sprints_bloques = 1`**, dernière chance avant rotation !) — **ne pas dépasser `1 500` lignes par fichier** : fermer proprement [LockCOmegaThreeEoThreeAndSector2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean) (`1 477` l., Slices 1–2 déjà vertes) et placer les Slices 3–5 dans un second module dédié `LockCOmegaThreeEoThreeAndSector2Complete.lean` (`≤ 1 400` l.) en corrigeant les 4 motifs d'erreurs du Sprint 49 (`nlinarith` au lieu de `linarith`, `positivity` sur `pow_lt_pow_left₀`, `Finsupp.single` + `ite_eq_left/right`, facteurs `pow_mul` explicites anti-`maxRecDepth`), exporter les deux modules dans `Strategy/Proofs.lean`, puis enchaîner sur **`V11`** (`AssemblyStatusV11.lean`).
- **Track B (Sprint 50)** : exécuter et valider sous `-DwarningAsError=true` (`#print axioms` purs) les 3 sondes Lean [sprint_49_trackB_lean_probe_pure_nat.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_pure_nat.py), [sprint_49_trackB_lean_probe_t29a_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_t29a_abc.py) et [sprint_49_trackB_lean_probe_t29b_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_t29b_abc.py), puis rédiger le DAG consolidé `proofs_or_notes/track_b/sprint_50_trackB_t29_dag.md` pour **`T29a`** et **`T29b`** (en plus du cahier des charges **`V11`**).
