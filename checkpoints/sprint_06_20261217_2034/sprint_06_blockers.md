# Rapport de blocages — Sprint 06 (Cycle 32)

- **Horodatage** : `2026-12-17T20:33:00+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(À l'issue du Sprint 06 : aucune nouvelle piste n'atteint `sprints_bloques >= 2` ; **T5** passe à `sprints_bloques = 1` [dernier sprint avant rotation] ; **T1a** reste `blocked` [`sprints_bloques = 2`] depuis la rotation du Sprint 04.)*

---

## Blocage 1 — `T5 (Track B) : 2e sprint consécutif sans fiche DAG Markdown (EvenExponentsTight.lean)`

- **Sous-problème visé** : Livraison du DAG vérifié `proofs_or_notes/track_b/sprint_06_trackB_dag.md` + sorties exactes et sondes Lean `v4.37.0` pour **T5 (`strategy/Strategy/Proofs/EvenExponentsTight.lean`)** (Hagis–McDaniel cubique complet, `15 ≤ bigOmega n`, familles Kanold/McDaniel `e_q % 5 = 2` / `e_q % 25 = 12` / `e_q = 12` / `11 ∣ n` / `13 ∣ n`, 2-Brauer infini et relèvement `C * rad(m) ≤ m`) — statut **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : **`sprints_bloques = 1`** *(incrémenté `0 → 1` : au Sprint 05 déjà, le DAG n'avait pas été écrit ; avertissement critique — si `sprint_07_trackB_dag.md` n'est pas livré au Sprint 07, T5 atteindra `sprints_bloques = 2` et basculera en `blocked`)*.
- **Chaîne déductive atteinte** :
  1. Socle existant `[PROUVÉ LEAN]` : `SteuerwaldExtended.lean` (`2 037` l.) et `EvenExponentsObstructions.lean` (`2 673` l., Brauer 1943 complet, `15 * rad(m) ≤ m`, `2ω+3 ≤ Ω`, `13 ≤ Ω`).
  2. Sprint 05 : `4` scripts SymPy exacts persistés (`proofs_or_notes/scripts/sprint_05_trackC_t5_*.py`, `2 501` l.).
  3. Sprint 06 : script d'audit unifié `proofs_or_notes/scripts/sprint_06_trackB_t5_audit.py` (`1 598` l., `7` batteries + `3` sondes Lean) écrit sur disque après esquisse `math-strategist` (`13` théorèmes `T1–T13` signalés en log).
- **Point de rupture (le « mur »)** : **Mur budgétaire (`1 080 s`)** atteint avant le retour final de `computational-prober` et la rédaction du fichier `proofs_or_notes/track_b/sprint_06_trackB_dag.md`. La piste a dépensé le budget à réécrire un gros script monolithique (`1 598` l.) plutôt qu'à exécuter/vérifier les briques déjà présentes et rédiger le DAG tôt dans le sprint.
- **Tentatives écartées** : Promouvoir en `[ESQUISSE COMPLÈTE]` ou `[VÉRIFIÉ NUMÉRIQUEMENT]` les 13 théorèmes mentionnés dans `logs/lean_run_20261217_1953_sprint_06_trackB.log` sans sortie reproductible ni fiche DAG persistée sur disque.
- **Action suivante proposée** : Au **Sprint 07 (Track B)**, **interdire toute nouvelle réécriture de script** : exécuter immédiatement `proofs_or_notes/scripts/sprint_06_trackB_t5_audit.py` (en ciblant les batteries si nécessaire), vérifier les sondes `lake env lean --stdin`, et écrire `proofs_or_notes/track_b/sprint_07_trackB_dag.md` dans la première moitié du sprint ; à défaut, appliquer la règle de rotation (`blocked`).

---

## Blocage 2 — `T6 (Track C) : Rapport math-strategist et DAG RadicalRegimeTight.lean interrompus au plafond 1 080 s`

- **Sous-problème visé** : Livraison du DAG complet et vérifié `proofs_or_notes/track_b/sprint_06_trackC_dag.md` pour **T6 (`strategy/Strategy/Proofs/RadicalRegimeTight.lean` — Axe 4, strict anti-`IMP-08`)** visant l'amélioration des majorations de `rad(n)` par régime (`9/14 → 19/30` ou `5/8` dans Klurman Cas (C), et raffinement `5 ≤ α`) — statut **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : **`sprints_bloques = 0`** *(premier sprint ouvert sur T6, avec avancée exploratoire concrète : `sprint_06_trackC_t6_probe.py` [`552` l.] écrit + sonde Lean passée en `6.17 s` selon le log ; vigilance : exiger `sprint_07_trackC_dag.md` au Sprint 07 pour éviter l'incrément à `1`)*.
- **Chaîne déductive atteinte** :
  1. Socle existant `[PROUVÉ LEAN]` : `LucaPomeranceUpper.lean` (`rad(n)^14 < n^9`, `rad(n)^26 < n^17`, `8 * rad(n)^8 < 81 * n^5` dans `m < p`), `SmallEulerPowerBounds.lean` (`6125 * rad(n)^2 ≤ n`), `OmegaSixAndLowerBound.lean` (`19538715893697 ≤ n`).
  2. Sprint 06 : script exact `proofs_or_notes/scripts/sprint_06_trackC_t6_probe.py` (`552` l., `4` batteries) exécuté + sonde Lean `v4.37.0` (`exit 0`, `6.17 s`) mentionnés dans `logs/lean_run_20261217_1953_sprint_06_trackC.log`.
- **Point de rupture (le « mur »)** : **Mur budgétaire (`1 080 s`)** atteint pendant l'analyse théorique `math-strategist` (notamment sur la profondeur 2 du Cas C1 vers `39/62` ou `5/8` et la correction de la branche (H) où `(81/8)^15 > 19538715893697`), empêchant l'écriture de `proofs_or_notes/track_b/sprint_06_trackC_dag.md`.
- **Tentatives écartées** : Valider `rad(n)^30 < n^19` ou `55 125 * rad(n)^2 ≤ n` comme `[VÉRIFIÉ NUMÉRIQUEMENT]` / `[ESQUISSE COMPLÈTE]` avant l'audit croisé écrit de `math-strategist` et la consignation des preuves complètes dans un DAG Markdown.
- **Action suivante proposée** : Poursuivre **T6 sur Track C au Sprint 07** en réutilisant directement `proofs_or_notes/scripts/sprint_06_trackC_t6_probe.py` (geler la cible sur ce qui est 100 % verrouillé : `19/30` + régimes `p^α < m` / `5 ≤ α` + Cas C2 `5/8`, sans bloquer la livraison du DAG sur la profondeur 2 spéculative) afin de livrer `proofs_or_notes/track_b/sprint_07_trackC_dag.md`.

---

## Blocage 3 — `T3 (Track A) : Découpage incrémental maintenu (Bloc 3 final de LockCStrataTight.lean reporté au Sprint 07)`

- **Sous-problème visé** : Achèvement du **Bloc 3 final** de `strategy/Strategy/Proofs/LockCStrataTight.lean` (`omega_two_cofactor_one_ge_three_and_one_prime_finite_of_abc`, `no_odd_perfect_of_effective_abc_and_tight_lock_c_strata`, `descartesSpoof_lock_c_strata_tight_filter`) — statut **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** (Blocs 0–2 déjà **`[PROUVÉ LEAN]`**).
- **Compteur de stagnation** : **`sprints_bloques = 0`** *(avancée décisive : **`+935` lignes Lean compilées** au Sprint 06, `2` nouveaux théorèmes publics validés, `LockCStrataTight.lean` à `2 283` l., `lake build` vert à `7 603` jobs)*.
- **Chaîne déductive atteinte** :
  1. DAG complet + vérifications SymPy + sondes Lean (`proofs_or_notes/track_b/sprint_03_trackB_dag.md`, Sprint 03) `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`.
  2. Blocs 0–1 de `LockCStrataTight.lean` (`1 348` l., Sprint 05) **`[PROUVÉ LEAN]`**.
  3. Bloc 2 de `LockCStrataTight.lean` (`+935` l., total `2 283` l., `alpha_one_cofactor_one_tight_structure` + `alpha_one_cofactor_one_tight_abc_and_baker_bounds`, `#print axioms` pur, Sprint 06) **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : **Découpage incrémental volontaire (`IMP-11`)** : le Bloc 2 (`935` lignes incluant les preuves `EffectiveABC` + `BakerExplicitABC` + `NTermABC`) a occupé le budget de `1 080 s` tout en garantissant un arbre 100 % vert et audité. Aucun mur mathématique ni tactique.
- **Tentatives écartées** : Forcer l'ajout simultané du Bloc 3 en fin de sprint sans marge de compilation.
- **Action suivante proposée** : **Achever T3 (Bloc 3, ~380 l.) sur Track A en première moitié du Sprint 07**, puis enchaîner immédiatement sur **T4 (`strategy/Strategy/Proofs/LockBTightBounds.lean`)** dès `LockCStrataTight.lean` clos et validé.

---

## Blocage 4 — `T1a (Track A) : Statut blocked maintenu (Kühnel Bloc B.2, OmegaSixBase.lean)`

- **Sous-problème visé** : Régimes 1–3 sur les `220` paires de `five_primes_classification_k6` (`OmegaSixBase.lean` / futur `OmegaSixRegimes.lean`) — statut **`[BLOQUÉ LEAN]`**.
- **Compteur de stagnation** : **`sprints_bloques = 2`** *(statut **`blocked`** maintenu depuis la rotation du Sprint 04 ; piste non relancée au Sprint 06)*.
- **Chaîne déductive atteinte** :
  1. Blocs A + B.0 + B.1 de `OmegaSixBase.lean` (`2 458` l., `86` déclarations, `five_primes_classification_k6`) `[PROUVÉ LEAN]`.
  2. Vérification exacte `kuhnel_190_verify.py` sur les `220` paires `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : Échec monolithique au Sprint 04 (`~960` l. ajoutées d'un coup, `maxRecDepth` l. `3073`, `subst` sur champs/`let`, `ZMod` inachevés).
- **Tentatives écartées** : Alourdir `OmegaSixBase.lean` au-delà de `2 458` lignes par gros blocs monolithiques.
- **Action suivante proposée** : Maintenir **T1a** en **`blocked`** pendant la clôture de **T3** et le démarrage de **T4 (`LockBTightBounds.lean`)** ; ne rouvrir T1a que dans un module séparé `OmegaSixRegimes.lean` par blocs `≤ 250` lignes.
