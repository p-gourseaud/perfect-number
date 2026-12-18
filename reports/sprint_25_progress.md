# Rapport d'avancement — Sprint 25 (Cycle 51)

- **Horodatage** : `2026-12-18T17:56:23+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_1539` (`HEAD = 2fde3e7`)
- **Voies actives** : Track A (Lean `teamwork`, `xhigh`) | Track B (Math+SymPy `planner`, `xhigh`) | Track C (Math+SymPy `planner`, `xhigh`)
- **Statut compilation Lean** : **ÉCHEC DE VALIDATION HÔTE (`statut Lean = 0`, rollback `.lean` automatique)** — `lake build` sur le socle inchangé passe (`7 811` jobs), mais le nouveau fichier [LockBAlphaFiveJointRadical.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean) (`~983` lignes, non exporté) a échoué à la vérification ciblée `lake env lean` (erreurs API Lean `v4.37.0` + `end Proofs` manquant) et a été automatiquement supprimé par le rollback hôte ; l'arbre Lean est restauré à `2fde3e7` (`0` `sorry` nouveau, `#print axioms` inchangé = `[propext, Classical.choice, Quot.sound]`).
- **Journaux** : [lean_run_20261218_1703.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703.log) (durée `645s`, codes `A=0`, `B=0`, `C=0`), [lean_run_20261218_1703_sprint_25_trackB.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703_sprint_25_trackB.log), [lean_run_20261218_1703_sprint_25_trackC.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703_sprint_25_trackC.log).

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Nouveaux fichiers/lemmes `[PROUVÉ LEAN]` au Sprint 25 (`T14a`)** : **aucun** (`statut Lean = 0`, `0` fichier `.lean` conservé après rollback hôte).
  - Track A (`teamwork`) a rédigé un brouillon complet de `strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean` (`~983` lignes, non encore importé dans `Strategy/Proofs.lean`), mais la session `teamwork` s'est achevée à `645s` avant la passe de compilation/correction des erreurs Lean `v4.37.0` :
    - erreurs d'API Mathlib `v4.37.0` : `Nat.factorization_prod_pow_eq_self` (l. 172), ordre d'arguments de `IsMultiplicative.map_prod` (l. 162, 183), `Finsupp.finset_sum_apply` inexistant (l. 215, plus dépréciations `Finsupp.smul_apply` l. 88 et `Finsupp.add_apply` l. 205), `IsOrderedCancelMonoid ℕ` non synthétisé (l. 323), `Finset.mem_orderEmbOfFin.mp` inexistant (l. 622, 757, 914) ;
    - erreurs tactiques locales : `refine_1` + `simp` inutilisés (l. 457–458), `mul_le_mul_of_nonneg_right hconst (le_of_lt hη_pos)` (l. 574), `rw` sur `↑P.m < ↑P.p ^ 5` / `^ 8` (l. 639, 684), `No goals to be solved` (l. 942), et `end` au lieu de `end Proofs` (l. 983).
  - Ce brouillon a été supprimé par le rollback hôte ; son statut reste `[BLOQUÉ LEAN]` (et non `[PROUVÉ LEAN]`).
- **Règle de rotation appliquée** : `T14a` atteint **`sprints_bloques = 2`** (Sprint 24 : sondes sans `.lean` ; Sprint 25 : brouillon non compilé et annulé). Conformément à [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md), **`T14a` passe à `blocked`** et Track A bascule immédiatement sur **`T14b` (`AssemblyStatusV6.lean`)**.
- **Socle `[PROUVÉ LEAN]` préservé** : inchangé sur `2fde3e7` (`49` modules dans `Strategy.Proofs`, `9/20` `Assumptions` prouvés, `7 811` jobs, `0` `sorry` hors les 2 conjectures ouvertes).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)

- **Nouveaux scripts exécutés au Sprint 25** : **aucun** (`proofs_or_notes/scripts/sprint_25_*` inexistant sur disque).
  - Track B et Track C ont chacun instancié leurs sous-agents `computational-prober` en parallèle (respectivement pour `sprint_25_trackB_verify.py` / `sprint_25_trackB_lean_probes.py`, et pour `sprint_25_trackC_axe4_*.py` / `sprint_25_trackC_axe3_*.py`), mais les sessions pilotes `planner` ont rendu la main (`code=0`) avant la réception des retours et l'écriture des scripts sur disque.
- **Inventaire des statuts numériques hérités inchangés** :
  - `[VÉRIFIÉ NUMÉRIQUEMENT]` : `T14a` ([sprint_22_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_22_trackB_verify.py), [sprint_22_trackB_extra_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_22_trackB_extra_verify.py)), `T15a` Batterie 1 `e₀ = 2` ([sprint_24_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_trackB_verify.py)), `T13a` `e_q = 5` ([sprint_22_trackC_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_22_trackC_probe.py)).
  - `[RÉFUTÉ + CONTRE-EXEMPLE]` : aucun nouveau contre-exemple au Sprint 25 (le contre-exemple Sprint 24 `10 * q_j^7 > q₀^4` à `(5, 31, 1)` demeure enregistré).
  - **En attente d'exécution** : Batteries 2–3 de [sprint_24_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_trackB_verify.py) (`AssertionError` l. 755 non encore corrigée), sondes [sprint_24_t14a_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_t14a_lean_probes.py), et vérifications exactes Axe 3 / Axe 4 (`T13a` Passe 2, `T15b`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **Fichiers `proofs_or_notes/track_b/sprint_25_*.md` produits** : **aucun**.
  - **Track B (`T15a` — `LockCEoTwoComplete.lean` & `LockCEoOneDeep.lean`)** : [lean_run_20261218_1703_sprint_25_trackB.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703_sprint_25_trackB.log) confirme le lancement de 3 sous-agents (`math-strategist` #1/#2 + `computational-prober`), mais la session s'est arrêtée avant consolidation de `sprint_25_trackB_dag.md`. Les statuts restent inchangés par rapport au Sprint 24 :
    - `LockCEoTwoComplete.lean` (`e₀ = 2`, Percée 3F + 3F-Mod, `N = 336`) : `[ESQUISSE COMPLÈTE]` + Batterie 1 `[VÉRIFIÉ NUMÉRIQUEMENT]` ;
    - `LockCEoOneDeep.lean` (`e₀ = 1, g = 1` + frontière LP `e₀ = 1, 1 < g`) : `[CONJECTURE / NON PROUVÉ]` (Batteries 2–3 non exécutées).
  - **Track C (`T15b` Axe 4 `RadicalRegimeTightV3.lean` & `T13a` Passe 2 `KanoldUniformExponents.lean`)** : [lean_run_20261218_1703_sprint_25_trackC.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703_sprint_25_trackC.log) confirme le lancement de 4 sous-agents (2 `math-strategist` + 2 `computational-prober`), mais la session s'est arrêtée avant consolidation de `sprint_25_trackC_dag.md`. Les statuts restent inchangés par rapport au Sprint 24 :
    - Théorèmes Maîtres Fermat & Kanold–Fermat (`e_q ∈ {5, 6, 8, 10, 12}`) : `[ESQUISSE COMPLÈTE]` (vérification Python/sondes Lean en attente) ;
    - `RadicalRegimeTightV3.lean` (`403`, `116467`, `161 * rad^18 < n^11`, `1024 * rad^8 < n^5`, `8128 < n`, mur LP `5/8`) : `[ESQUISSE COMPLÈTE]` (vérification Python/sondes Lean en attente).

---

## 4. Gain réel par rapport au sprint précédent

- **Lean compilé** : **nul (`0` théorème ajouté)**, avec échec de compilation ciblée sur `LockBAlphaFiveJointRadical.lean` et rollback hôte propre (`7 811` jobs préservés).
- **Diagnostic concret acquis** :
  1. **Inventaire exact des incompatibilités API Lean `v4.37.0`** sur le brouillon `LockBAlphaFiveJointRadical.lean` (`Finsupp.finset_sum_apply`, `Finset.mem_orderEmbOfFin.mp`, `IsOrderedCancelMonoid ℕ`, `IsMultiplicative.map_prod`, `Nat.factorization_prod_pow_eq_self`, `end Proofs`) — permettant d'éviter ces pièges lors d'une reprise ultérieure ;
  2. **Déclenchement propre de la règle de rotation sur `T14a`** (`sprints_bloques = 2 → blocked`), débloquant immédiatement Track A vers **`T14b` (`AssemblyStatusV6.lean`)**, dont tous les pré-requis du périmètre v6 (`T13a` Passe 1 + `T13b` + `T13c`) sont déjà `[PROUVÉ LEAN]` ;
  3. **Détection d'un défaut d'orchestration critique sur les 3 voies** (`A/B/C` terminées à `645s` avec `code=0` dès le tour de lancement des sous-agents, sans attendre leurs retours ; plus un fichier résiduel vide `=` à la racine du dépôt à nettoyer).

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 26)** : **`T14b` (`AssemblyStatusV6.lean`, statut `in-progress`, priorité P1 suite à la rotation de `T14a → blocked`)** — consolider en un module maître v6 (`0 sorry`, `0 instance` [`IMP-06`], strict anti-`IMP-12`, export `Strategy/Proofs.lean`) les 4 modules déjà `[PROUVÉ LEAN]` depuis `AssemblyStatusV5` (`EvenExponentsTight`, `RadicalRegimeTightV2`, `LockCJointRadicalV2`, `LockCEoThreeFourTight`) et inclure l'audit `#print axioms` complet des 5 théorèmes Passe 2 de `LockCEoThreeFourTight.lean`.
- **Track B (Sprint 26)** : **`T15a` (`sprints_bloques = 1` — sprint décisif avant rotation)** — exécuter directement (sans laisser le tour se clore avant réception des résultats) le correctif l. 755 de [sprint_24_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_trackB_verify.py) (Batteries 2–3), les sondes Lean `--stdin`, et livrer `proofs_or_notes/track_b/sprint_26_trackB_dag.md` (`LockCEoTwoComplete.lean` + `LockCEoOneDeep.lean`).
- **Track C (Sprint 26)** : **`T13a` Passe 2 & `T15b` (`sprints_bloques = 1` — sprint décisif avant rotation)** — exécuter directement les vérifications exactes Python/SymPy + sondes Lean `--stdin` pour `KanoldUniformExponents.lean` et `RadicalRegimeTightV3.lean`, et livrer `proofs_or_notes/track_b/sprint_26_trackC_dag.md`.
