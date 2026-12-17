# Rapport de blocages — Sprint 07 (Cycle 33)

- **Horodatage** : `2026-12-17T20:51:00+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(À l'issue du Sprint 07 : **ROTATION ACTIVÉE sur `T5`** [`sprints_bloques = 2`, passe en `blocked`] ; **`T6`** passe à `sprints_bloques = 1` [dernier sprint avant rotation] ; **`T1a`** reste `blocked` [`sprints_bloques = 2`] depuis le Sprint 04 ; **`T3`** est clos [`proved`].)*

---

## Blocage 1 — `T5 (Track B) : ROTATION ACTIVÉE — 3e sprint consécutif sans fiche DAG Markdown (EvenExponentsTight.lean)`

- **Sous-problème visé** : Livraison du DAG vérifié `proofs_or_notes/track_b/sprint_07_trackB_dag.md` + sorties reproductibles exactes et sondes Lean `v4.37.0` pour **T5 (`strategy/Strategy/Proofs/EvenExponentsTight.lean`)** (Hagis–McDaniel cubique complet, `15 ≤ bigOmega n`, familles Kanold/McDaniel `e_q % 5 = 2` / `e_q % 25 = 12` / `e_q = 12` / `e_q % 11 = 5` / `e_q % 13 = 6`, 2-Brauer infini, `two_brauer_three_dvd`, `117 * rad(m) ≤ m`) — statut **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : **`sprints_bloques = 2`** *(incrémenté `1 → 2` : Sprints 05, 06 et 07 achevés sans aucune fiche DAG Markdown sur disque → **ROTATION ACTIVÉE : `T5` passe à `blocked` dans `state/backlog.md`**)*.
- **Chaîne déductive atteinte** :
  1. Socle existant `[PROUVÉ LEAN]` : `SteuerwaldExtended.lean` (`2 037` l.) et `EvenExponentsObstructions.lean` (`2 673` l., Brauer 1943 complet, `15 * rad(m) ≤ m`, `2ω+3 ≤ Ω`, `13 ≤ Ω`).
  2. Scripts SymPy persistés sur disque sans sortie consolidée : `sprint_05_trackC_t5_*.py` (`4` scripts, `2 501` l.), `sprint_06_trackB_t5_audit.py` (`1 598` l.), et `sprint_07_trackB_t5_verify.py` (`1 282` l., signalant les corrections `Φ₁₁(5) = 12 207 031` premier, `c2_loose > 2` et simplification zéro-abondance `C3b/C3c/C3d`).
- **Point de rupture (le « mur »)** : **Non-respect de la discipline de livraison + dépassement budgétaire (`896 s`)** : malgré la consigne explicite du Sprint 06 d'interdire toute réécriture de script, un nouveau script monolithique de `1 282` lignes (`sprint_07_trackB_t5_verify.py`) a été rédigé, et le sprint s'est achevé (`logs/lean_run_20261217_1953_sprint_07_trackB.log` tronqué à la phase de lancement des sous-agents) sans produire `proofs_or_notes/track_b/sprint_07_trackB_dag.md` ni sauvegarder les sorties d'exécution.
- **Tentatives écartées** : Promouvoir `[VÉRIFIÉ NUMÉRIQUEMENT]` / `[ESQUISSE COMPLÈTE]` les théorèmes décrits dans la docstring de `sprint_07_trackB_t5_verify.py` sans sortie d'exécution reproductible ni fiche DAG écrite ; accorder un 4e sprint consécutif à T5 en violation de la règle de rotation.
- **Action suivante proposée** : **Basculer `T5` en `blocked` (`sprints_bloques = 2`)** et réallouer l'essaim dès le Sprint 08 (Track B reprend **T6** en dernière chance avant rotation ; Track C prépare la reprise modulaire de **T1a** ou le DAG de **T7**). Si T5 est réactivé ultérieurement, exiger un périmètre réduit à `2` théorèmes autonomes (ex. Hagis–McDaniel cubique + `15 ≤ bigOmega n`) et la rédaction du DAG avant tout script supplémentaire.

---

## Blocage 2 — `T6 (Track C) : Timeout print_timeout (code=3) avant livraison du DAG RadicalRegimeTight.lean`

- **Sous-problème visé** : Livraison du DAG complet et vérifié `proofs_or_notes/track_b/sprint_07_trackC_dag.md` pour **T6 (`strategy/Strategy/Proofs/RadicalRegimeTight.lean` — Axe 4, strict anti-`IMP-08`)** (effondrement `5/8` de Branche (H) / (B) / Cas C2, amélioration globale Klurman vers `19/30` ou `39/62`, régimes `p^α < m` / `5 ≤ α` et filtre `descartesSpoof`) — statut **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : **`sprints_bloques = 1`** *(incrémenté `0 → 1` : 2e sprint sur T6 sans fiche DAG livrée sur disque ; **dernier sprint avant rotation** au Sprint 08)*.
- **Chaîne déductive atteinte** :
  1. Socle existant `[PROUVÉ LEAN]` : `LucaPomeranceUpper.lean` (`rad(n)^14 < n^9`, `rad(n)^26 < n^17`, `8 * rad(n)^8 < 81 * n^5` dans `m < p`), `SmallEulerPowerBounds.lean` (`6125 * rad(n)^2 ≤ n`), `OmegaSixAndLowerBound.lean` (`19538715893697 ≤ n`).
  2. Sprint 06 : `proofs_or_notes/scripts/sprint_06_trackC_t6_probe.py` (`552` l., exécuté en `0.08 s`, exit `0` au démarrage du Sprint 07).
  3. Sprint 07 : nouveau script exact `proofs_or_notes/scripts/sprint_07_trackC_t6_verify.py` (`674` l., `4` batteries) persisté sur disque ; `logs/lean_run_20261217_1953_sprint_07_trackC.log` indique le retour de l'esquisse `math-strategist` (`4` blocs, `11` théorèmes `T1–T11`, `~1 400` l., percée annoncée `rad(n)^62 < n^39`), mais sans fichier DAG persisté.
- **Point de rupture (le « mur »)** : **Mur budgétaire (`DEADLINE_EXCEEDED` / `print_timeout` à `14m56s`, `code=3`)** atteint pendant l'attente de `computational-prober` sur `sprint_07_trackC_t6_verify.py`, empêchant la validation croisée finale et la rédaction de `proofs_or_notes/track_b/sprint_07_trackC_dag.md`.
- **Tentatives écartées** : Promouvoir `rad(n)^62 < n^39` ou `rad(n)^30 < n^19` en `[ESQUISSE COMPLÈTE]` / `[VÉRIFIÉ NUMÉRIQUEMENT]` à partir du seul résumé du journal `sprint_07_trackC.log` sans sortie consolidée ni DAG écrit sur disque.
- **Action suivante proposée** : **Dernière chance au Sprint 08 (sur Track B)** : **interdire toute réécriture de script**, exécuter directement `python3 proofs_or_notes/scripts/sprint_07_trackC_t6_verify.py` (et la sonde Lean `--stdin`), consigner les sorties exactes et écrire impérativement `proofs_or_notes/track_b/sprint_08_trackB_dag.md` dans la première moitié du sprint ; à défaut, basculer **T6** en `blocked` (`sprints_bloques = 2`).

---

## Blocage 3 — `T4 (Track A) : Découpage incrémental normal (Bloc 0 compilé, Blocs 1–3 reportés au Sprint 08)`

- **Sous-problème visé** : Formalisation complète des `11` théorèmes publics `T1–T11` de **T4 (`strategy/Strategy/Proofs/LockBTightBounds.lean`)** depuis le DAG validé `proofs_or_notes/track_b/sprint_05_trackB_dag.md` (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` ; Bloc 0 désormais **`[PROUVÉ LEAN]`**).
- **Compteur de stagnation** : **`sprints_bloques = 0`** *(avancée décisive sur Track A : clôture complète de **T3** `+639` l. + création/compilation/export du Bloc 0 de **T4** `+354` l., total `+994` l. Lean vertes à `7 605` jobs)*.
- **Chaîne déductive atteinte** :
  1. DAG vérifié `proofs_or_notes/track_b/sprint_05_trackB_dag.md` + `sprint_05_trackB_t4_verify.py` (`4.83 s`, `7` pièges réfutés, Sprint 05) `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`.
  2. Bloc 0 de `strategy/Strategy/Proofs/LockBTightBounds.lean` (`354` l., `25` auxiliaires privés `_lbt`, exporté dans `Strategy/Proofs.lean`, Sprint 07) **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : **Découpage incrémental volontaire (`IMP-11`)** : la clôture et l'audit du Bloc 3 de `T3` (`+639` l.) ont occupé la première partie du budget `896 s`, laissant exactement la marge nécessaire pour créer, compiler et valider proprement le Bloc 0 de `T4` sans risquer de rollback. Aucun mur mathématique ni tactique.
- **Tentatives écartées** : Injecter les Blocs 1–3 (~1 100 l.) dans les dernières minutes du sprint sans marge de compilation.
- **Action suivante proposée** : **Poursuivre `T4` (`LockBTightBounds.lean`) sur Track A au Sprint 08** par passes incrémentales (Bloc 1 `T1–T4` puis Bloc 2 `T5–T8`, avec `lake build Strategy.Proofs.LockBTightBounds` après chaque bloc).

---

## Blocage 4 — `T1a (Track A) : Statut blocked maintenu (Kühnel Bloc B.2, OmegaSixBase.lean)`

- **Sous-problème visé** : Régimes 1–3 sur les `220` paires de `five_primes_classification_k6` (`OmegaSixBase.lean` / futur `OmegaSixRegimes.lean`) — statut **`[BLOQUÉ LEAN]`**.
- **Compteur de stagnation** : **`sprints_bloques = 2`** *(statut **`blocked`** maintenu depuis la rotation du Sprint 04 ; piste non relancée sur Track A au Sprint 07)*.
- **Chaîne déductive atteinte** :
  1. Blocs A + B.0 + B.1 de `OmegaSixBase.lean` (`2 458` l., `86` déclarations, `five_primes_classification_k6`) `[PROUVÉ LEAN]`.
  2. Vérification exacte `kuhnel_190_verify.py` sur les `220` paires `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : Échec monolithique au Sprint 04 (`~960` l. ajoutées d'un coup, `maxRecDepth` l. `3073`, `subst` sur champs/`let`, `ZMod` inachevés).
- **Tentatives écartées** : Alourdir `OmegaSixBase.lean` au-delà de `2 458` lignes par gros blocs monolithiques.
- **Action suivante proposée** : Maintenir **T1a** en **`blocked`** sur Track A pendant l'exécution de **T4 (`LockBTightBounds.lean`)** ; confier éventuellement à **Track C (Sprint 08)** la préparation d'un DAG de reprise découpé en tranches `≤ 250` lignes pour un module séparé `OmegaSixRegimes.lean` (ou préparer le DAG de **T7 `AssemblyStatusV3.lean`**).
