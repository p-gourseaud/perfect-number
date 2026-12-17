# Rapport d'avancement — Sprint 04 (Cycle 30)

- **Horodatage** : `2026-12-17T19:14:00+01:00`
- **Branche** : `exp/swarm-oddperfect-run4` (dernier commit vert `8eb4cef` ; rollback automatique des `.lean` après échec de validation hôte)
- **Voies actives** : Track A (Lean `xhigh`, T1a) | Track B (Math+SymPy `xhigh`, T4) | Track C (Math+SymPy `xhigh`, T5/T6)
- **Statut compilation Lean** : **`statut Lean=0` (ÉCHEC DE VALIDATION HÔTE — rollback `.lean` automatique)** — `lake build` a échoué sur `Strategy.Proofs.OmegaSixBase` (`[7595/7601]`, `12s`, durée totale du sprint `374s`, codes lanceurs `A=0, B=0, C=0`). Après restauration automatique des fichiers `.lean` au commit vert `8eb4cef`, le socle préexistant reste inchangé (`7 601` jobs validés au Sprint 03, `0` nouveau `sorry`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`).

## 1. Résultats `[PROUVÉ LEAN]` (Track A)
- **Aucun nouveau théorème ou lemme `[PROUVÉ LEAN]` validé au Sprint 04 (Cycle 30)** : Track A a ajouté ~960 lignes dans `strategy/Strategy/Proofs/OmegaSixBase.lean` (jusqu'à la ligne `3419`, tentative de Bloc B.2a / Régime 1 : `5 ≤ P.α ∧ P.p ∈ {5, q₃, q₄}`), mais `lake build` a échoué sur `Strategy.Proofs.OmegaSixBase` (`unsolved goals`, `Type mismatch`, `omega`/`linarith` failures, `maxRecDepth` ligne `3073`, `Unknown identifier a` lignes `3251–3256`, `subst` sur `P.p = 5` et `let r` lignes `3391`/`3419`, API dépréciées `Finset.prod_le_prod'`).
- **Rollback automatique** : tous les fichiers `.lean` modifiés ont été restaurés au commit vert `8eb4cef`. L'acquis `[PROUVÉ LEAN]` préservé reste donc `strategy/Strategy/Proofs/OmegaSixBase.lean` à **`2 458` lignes** (Blocs A + B.0 + B.1, `86` déclarations, dont `five_primes_classification_k6`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`).
- **Déclenchement de la règle de rotation (`state/backlog.md`)** : **T1a** enchaîne un second sprint sans lemme Lean compilé (Sprint 03 : `0` édition ; Sprint 04 : échec `lake build` + rollback) → **`sprints_bloques = 2`**, statut basculé à **`blocked`**, et réallocation immédiate de Track A vers **T3 (`LockCStrataTight.lean`)** dès le Sprint 05.

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)
- **Aucune nouvelle exécution `[VÉRIFIÉ NUMÉRIQUEMENT]` ni `[RÉFUTÉ + CONTRE-EXEMPLE]` produite au Sprint 04** :
  - `proofs_or_notes/scripts/` ne contient aucun nouveau script `sprint_04_*.py` (dernier état inchangé depuis le Sprint 03 : `sprint_03_trackB_t3_{probe,verify}.py` et `sprint_03_trackC_t4_probe.py`).
  - Les journaux `logs/lean_run_20261217_1816_sprint_04_trackB.log` et `logs/lean_run_20261217_1816_sprint_04_trackC.log` montrent que les lanceurs Track B et Track C ont retourné `code=0` immédiatement après l'accusé asynchrone `/teamwork` (`Your Teamwork run has started—execution is now under way.`) sans attendre ni écrire d'artefacts sur disque avant la fin du cycle (`374s`).
- **Acquis computationnels antérieurs préservés** :
  - **T2** (`sprint_02_trackB_t2_audit.py`) : `[VÉRIFIÉ NUMÉRIQUEMENT]` (`B = 10^17`, `0` cas `HARD`, `$10^{18}$` `[RÉFUTÉ + CONTRE-EXEMPLE]`).
  - **T3** (`sprint_03_trackB_t3_{probe,verify}.py`) : `[VÉRIFIÉ NUMÉRIQUEMENT]` + benchmark Lean OK (`5.25s`, `4` fausses pistes `[RÉFUTÉ + CONTRE-EXEMPLE]`).
  - **T4** (`sprint_03_trackC_t4_probe.py`, non corrigé au Sprint 04) : `2` bugs déjà `[RÉFUTÉ + CONTRE-EXEMPLE]` (`p % 24 = 17 → s₀ % 12 = 1` dès `p = 41` ; `Real.log 13` dès `p = 5`), batteries complètes restant `[CONJECTURE / NON PROUVÉ]`.

## 3. Avancées exploratoires en parallèle (Track B / Track C)
- **Aucun livrable produit dans `proofs_or_notes/track_b/` au Sprint 04** : aucun fichier `proofs_or_notes/track_b/sprint_04_*.md` n'a été généré avant la clôture du cycle (`374s`).
- **Statut des pistes exploratoires** :
  - **T4 (`LockBTightBounds.lean`)** : demeure **`[CONJECTURE / NON PROUVÉ]`** (script partiel `sprint_03_trackC_t4_probe.py` non finalisé en DAG Markdown ; `sprints_bloques` incrémenté à `1`).
  - **T5 (`EvenExponentsTight.lean`) / T6 (`RadicalRegimeTight.lean`)** : demeurent **`[CONJECTURE / NON PROUVÉ]`** (`todo`, `sprints_bloques = 0`, non entamés sur disque).
  - **Fiches `[ESQUISSE COMPLÈTE]` déjà prêtes pour Track A** :
    - **T3** (`proofs_or_notes/track_b/sprint_03_trackB_dag.md`, `211` l.) : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** (4 blocs, `~1 450–1 700` l. Lean, indépendant de T1a/T1b).
    - **T2** (`proofs_or_notes/track_b/sprint_02_trackB_dag.md`) : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** (`B = 10^17`, Blocs 0–3 paramétrés par `hk6`).

## 4. Gain réel par rapport au sprint précédent
- **Gain mathématique/Lean net : nul (`0` théorème Lean compilé, `0` nouveau script SymPy, `0` nouvelle fiche DAG)**, avec rollback complet des `.lean` suite à l'échec `lake build` sur `OmegaSixBase.lean`.
- **Gain opérationnel / diagnostic** :
  1. **Diagnostic précis des causes d'échec de Bloc B.2a (Régime 1)** dans `logs/lean_run_20261217_1816.log` (tentative trop monolithique de ~960 lignes d'un seul jet sans compilation intermédiaire, `maxRecDepth` ligne `3073`, pièges `subst` sur champs de structure/`let`, `Finset.prod_le_prod'` déprécié, manque de sous-lemmes modulaires isolés).
  2. **Déclenchement propre de la règle de rotation** (`T1a` → `blocked` à `sprints_bloques = 2`), débloquant l'essaim vers **T3 (`LockCStrataTight.lean`)** déjà 100 % spécifié, vérifié et benchmarké Lean au Sprint 03.
  3. **Identification d'un verrou d'orchestration critique** : l'invocation asynchrone `/teamwork` sur Track A/B/C retourne `code=0` avant la fin effective du travail (durée totale `374s` seulement, `0` fichier écrit par Track B/C et fichier `.lean` laissé en état non compilable par Track A).

## 5. Prochaines priorités (`state/backlog.md`)
- **Track A (Sprint 05)** : **Bascule immédiate sur `T3` (`strategy/Strategy/Proofs/LockCStrataTight.lean`)** suite à la rotation de **T1a (`blocked`, `sprints_bloques = 2`)** — formaliser incrémentalement depuis `proofs_or_notes/track_b/sprint_03_trackB_dag.md` en commençant par les **Blocs 0–1** (`~400–500` lignes, `alpha_one_omega_index_eq_two_tight` + `alpha_one_omega_two_cofactor_one_structure`), avec compilation `lake build Strategy.Proofs.LockCStrataTight` validée après chaque bloc de `250–350` lignes.
- **Track B (Sprint 05)** : **Finaliser `T4` (`LockBTightBounds.lean`, `sprints_bloques = 1`)** en mode bloquant jusqu'à écriture effective de `proofs_or_notes/scripts/sprint_05_trackB_t4_verify.py` (borner `r = 3` à `p ≤ 500`, corriger `p % 24 = 17` et `log 5`) et de la fiche `proofs_or_notes/track_b/sprint_05_trackB_dag.md` (+ sondes `lake env lean --stdin`).
- **Track C (Sprint 05)** : lancer **`T5` (`EvenExponentsTight.lean` — Axe 3, anti-`IMP-07`)** ou **`T6` (`RadicalRegimeTight.lean` — Axe 4, anti-`IMP-08`)** avec écriture précoce du script et du DAG dans `proofs_or_notes/`.
