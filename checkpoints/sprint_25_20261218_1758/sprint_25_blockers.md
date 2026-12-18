# Rapport de blocages — Sprint 25 (Cycle 51)

- **Horodatage** : `2026-12-18T17:56:23+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim. **ROTATION DÉCLENCHÉE AU SPRINT 25** : **`T14a`** atteint `sprints_bloques = 2` et bascule en **`blocked`** ; Track A est immédiatement réallouée vers **`T14b` (`AssemblyStatusV6.lean` sur `T13a + T13b + T13c`)**. `T5` reste archivé en `blocked`.

---

## Blocage 1 — `T14a : Formalisation Lean de LockBAlphaFiveJointRadical.lean & LockCEoGeThreeComplete.lean`

- **Sous-problème visé** : formaliser, compiler sans avertissement et exporter dans `strategy/Strategy/Proofs/` les deux modules de `T14a` issus de [sprint_22_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_22_trackB_dag.md) — `LockBAlphaFiveJointRadical.lean` (Percée 3D fermant 100 % de `hResB_alpha5_J` sous `JointRadicalBoundStmt` seul + Candidat A `v_p ≤ 2, 3 ≤ |S_p| ≤ 5` sous `EffectiveABC` sans `Poly = 0`) et `LockCEoGeThreeComplete.lean` (Percée 3E+/1B.2 abaissant le plafond Volet B à `e₀ ≤ 2`). Statut : **`[BLOQUÉ LEAN]`** (rollback hôte automatique, basculé en `blocked`).
- **Compteur de stagnation** : **`sprints_bloques = 2`** *(Sprint 24 : sondes rédigées sans `.lean` ; Sprint 25 : brouillon `LockBAlphaFiveJointRadical.lean` non compilé et supprimé par rollback hôte — **seuil de rotation atteint**)*.
- **Chaîne déductive atteinte** :
  1. DAG Track B complet et batteries exactes 1–3 & 4.1 validés au Sprint 22 ([sprint_22_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_22_trackB_dag.md), [sprint_22_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_22_trackB_verify.py), [sprint_22_trackB_extra_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_22_trackB_extra_verify.py)) (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`).
  2. Pré-requis `T13b` (`LockCJointRadicalV2.lean` + `LockCEoThreeFourTight.lean`) entièrement compilés et validés (`[PROUVÉ LEAN]`, Sprints 22–23).
  3. 4 sondes Lean autonomes rédigées dans [sprint_24_t14a_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_t14a_lean_probes.py) (`1 421` l.) au Sprint 24 (`[ESQUISSE COMPLÈTE]`).
  4. Au Sprint 25, un brouillon de `LockBAlphaFiveJointRadical.lean` (`~983` l.) a été généré sur disque avant l'arrêt de Track A, révélant la liste exacte des erreurs de compilation Lean `v4.37.0` dans [lean_run_20261218_1703.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703.log).
- **Point de rupture (le « mur »)** :
  1. **Compilation Lean `v4.37.0` (`LockBAlphaFiveJointRadical.lean`)** : échec de `lake env lean` sur `~12` erreurs non corrigées avant fin de session :
     - `l.172` : `Nat.factorization_prod_pow_eq_self hm2_ne` (argument attendu `∀ p ∈ support, Nat.Prime p`, pas `≠ 0`) ;
     - `l.162, 183` : `IsMultiplicative.map_prod` (ordre des arguments `Finset` vs `Pairwise Coprime`) ;
     - `l.215` : `Unknown constant Finsupp.finset_sum_apply` (+ dépréciations `Finsupp.smul_apply` l. 88, `Finsupp.add_apply` l. 205) ;
     - `l.323` : `failed to synthesize instance IsOrderedCancelMonoid ℕ` ;
     - `l.457–458` : `unsolved goals (case refine_1)` + `simp` inutilisés (`Fin.cases_zero`, `Fin.cases_succ`, `Nat.cast_pow`) ;
     - `l.574` : `mul_le_mul_of_nonneg_right hconst (le_of_lt hη_pos)` (mauvais facteur positif passé en 2e argument) ;
     - `l.622, 757, 914` : `Unknown constant Finset.mem_orderEmbOfFin.mp` ;
     - `l.639, 684` : `Tactic rewrite failed` (`?x ^ ↑?n` introuvable dans `↑P.m < ↑P.p ^ 5` / `^ 8`) ;
     - `l.942` : `No goals to be solved` ; `l.983` : `Missing name after end` (`end Proofs` attendu).
  2. **Orchestration** : Track A (`teamwork`) a rendu la main à `645s` (`code=0`) sans lancer la boucle de compilation/correction ni exporter le fichier, entraînant le rollback hôte automatique.
- **Tentatives écartées** :
  - Écrire ~983 lignes d'un seul bloc sans compiler par tranches atomiques de 250–300 lignes via `lake env lean` après chaque bloc (violation de la méthodologie atomique `AGENTS.md` §2.3) ;
  - Tenter de livrer `T14a` sans exécuter d'abord les sondes API Lean `v4.37.0` sur `orderEmbOfFin`, `Finsupp` et `IsMultiplicative.map_prod`.
- **Action suivante proposée** : **appliquer immédiatement la règle de rotation** : archiver **`T14a`** en **`blocked`** dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer **Track A au Sprint 26** sur **`T14b` (`strategy/Strategy/Proofs/AssemblyStatusV6.lean`)**, qui consolide les 4 modules déjà `[PROUVÉ LEAN]` (`EvenExponentsTight`, `RadicalRegimeTightV2`, `LockCJointRadicalV2`, `LockCEoThreeFourTight`). Une réouverture ultérieure de `T14a` (après `T14b`) devra découper `LockBAlphaFiveJointRadical.lean` en 3 blocs compilés un par un et corriger d'emblée les 6 noms d'API `v4.37.0` recensés ci-dessus.

---

## Blocage 2 — `T15a (Track B) : Interruption prématurée avant exécution des Batteries 2–3 et livraison du DAG`

- **Sous-problème visé** : (a) corriger l'assertion ligne 755 de [sprint_24_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_trackB_verify.py) et exécuter intégralement Batteries 2 (`e₀ = 1, g = 1`) & 3 (LP exact sur `e₀ = 1, 1 < g`), (b) passer 4 sondes Lean `--stdin`, et (c) livrer `proofs_or_notes/track_b/sprint_25_trackB_dag.md` (`LockCEoTwoComplete.lean` + `LockCEoOneDeep.lean`). Statut : `[ESQUISSE COMPLÈTE]` (`e₀ = 2`) / `[CONJECTURE / NON PROUVÉ]` (`e₀ = 1` + frontière `1 < g`).
- **Compteur de stagnation** : `sprints_bloques = 1` *(1er sprint sans fichier `sprint_25_trackB_*` livré sur disque ; Sprint 24 avait livré `sprint_24_trackB_verify.py` + Batterie 1 `100 % PASS`)*.
- **Chaîne déductive atteinte** :
  1. Esquisse complète `LockCEoTwoComplete.lean` (`e₀ = 2`, Percée 3F + 3F-Mod, `N_min = 169`, `N = 336`) et Batterie 1 `100 % PASS` au Sprint 24 (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`).
  2. Au Sprint 25, l'orchestrateur Track B a correctement instancié 3 sous-agents spécialisés (`math-strategist` #1/#2 + `computational-prober`) sur le périmètre exact ([lean_run_20261218_1703_sprint_25_trackB.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703_sprint_25_trackB.log)).
- **Point de rupture (le « mur »)** :
  1. **Technique (orchestration)** : le processus `planner` Track B s'est terminé (`code=0`) immédiatement après son premier message annonçant l'attente des sous-agents, sans réveil/récolte des résultats ni écriture de `sprint_25_trackB_verify.py`, `sprint_25_trackB_lean_probes.py` ou `sprint_25_trackB_dag.md`.
  2. **Mathématique (inchangé)** : sur `e₀ = 1, 1 < g`, la frontière d'échelle LP (`e = (1, 1)`, préimages internes) reste à certifier par Batterie 3.
- **Tentatives écartées** : déléguer 3 sous-agents lourds en mode asynchrone dans un runner non-interactif qui termine le tour principal dès qu'aucun appel d'outil n'est en cours ; le contre-exemple Sprint 24 (`10 * q_j^7 > q₀^4` faux à `(5, 31, 1)`) reste écarté.
- **Action suivante proposée** : au Sprint 26 (sprint décisif avant rotation `T15a`), exécuter directement dans le tour principal (ou avec attente explicite) le correctif ligne 755 de [sprint_24_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_trackB_verify.py), les sondes Lean `--stdin`, puis écrire immédiatement `proofs_or_notes/track_b/sprint_26_trackB_dag.md`.

---

## Blocage 3 — `T13a Passe 2 & T15b (Track C) : Interruption prématurée avant vérifications exactes et DAG Axe 3 / Axe 4`

- **Sous-problème visé** : valider numériquement (`int`/`Fraction`/`SymPy`) et par sondes Lean `--stdin` les deux esquisses Sprint 24 — `KanoldUniformExponents.lean` (`T13a` Passe 2 : Théorèmes Maîtres Fermat & Kanold–Fermat, `e_q ∈ {5, 6, 8, 10, 12}`) et `RadicalRegimeTightV3.lean` (`T15b` : Lemme `403`/`116467`, `161 * rad^18 < n^11`, `1024 * rad^8 < n^5`, seuil `8128 < n`, mur LP `5/8`) — et livrer `sprint_25_trackC_dag.md`. Statut : `[ESQUISSE COMPLÈTE]` (vérification Python et sondes Lean non livrées sur disque).
- **Compteur de stagnation** : `sprints_bloques = 1` *(1er sprint complet sans aucun script/DAG Track C écrit sur disque)*.
- **Chaîne déductive atteinte** :
  1. Deux esquisses théoriques complètes produites par `math-strategist` au Sprint 24 (`[ESQUISSE COMPLÈTE]`).
  2. Au Sprint 25, l'orchestrateur Track C a lancé 4 sous-agents en parallèle (2 `math-strategist` + 2 `computational-prober`, [lean_run_20261218_1703_sprint_25_trackC.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703_sprint_25_trackC.log)).
- **Point de rupture (le « mur »)** :
  1. **Technique (orchestration)** : même arrêt prématuré que Track B — la session `planner` Track C s'est conclue (`code=0`) sur le message d'attente des 4 sous-agents, sans écrire `sprint_25_trackC_axe{3,4}_{verify,lean_probes}.py` ni `sprint_25_trackC_dag.md`.
  2. **Mathématique (inchangé)** : mur LP à `5/8` sur les 5 parois de Klurman (`T15b`) et restriction de parité `ℓ ≡ 5 [MOD 8]` vs `ℓ ≡ 1 [MOD 8]` sur le Théorème Maître de Fermat (`T13a` Passe 2) à auditer formellement.
  3. **Hygiène dépôt** : un fichier vide non suivi nommé `=` (0 octet) a été créé à la racine du dépôt à `17:51` (`?? =` dans `git status -sb`) — à supprimer au début du Sprint 26.
- **Tentatives écartées** : lancer 4 sous-agents asynchrones simultanés dans un runner headless sans mécanisme de collecte synchrone.
- **Action suivante proposée** : au Sprint 26 (sprint décisif avant rotation sur `T15b`), privilégier l'exécution directe et incrémentale des scripts de vérification exacte (`sprint_26_trackC_axe4_verify.py` puis `sprint_26_trackC_axe3_verify.py`) et publier `proofs_or_notes/track_b/sprint_26_trackC_dag.md` avant la mi-sprint.
