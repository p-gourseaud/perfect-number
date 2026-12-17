# Rapport de blocages — Sprint 02 (Cycle 28)

- **Horodatage** : `2026-12-17T18:47:24+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(Aucune piste n'atteint `sprints_bloques >= 2` à l'issue du Sprint 02.)*

---

## Blocage 1 — `T1a : Coupure temporelle sur Bloc B.2 (Régimes 1–3 de OmegaSixBase.lean)`

- **Sous-problème visé** : Fermeture en Lean des Régimes 1–3 (`P.p ∈ {5, q₃, q₄}`) sur les `220` paires de `{3, 5, q₃, q₄, q₅}` dans `strategy/Strategy/Proofs/OmegaSixBase.lean` (statut actuel : Blocs A + B.0 + B.1 `[PROUVÉ LEAN]` à `2 458` lignes ; Bloc B.2 `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`).
- **Compteur de stagnation** : `sprints_bloques = 0` *(progrès Lean substantiel ce sprint : `+1 290` lignes compilées et validées par `lake build` à `7 601` jobs, dont `cyclotomic_three_chain_contra_k6`, `cyclotomic_five_chain_contra_k6` et `five_primes_classification_k6`)*.
- **Chaîne déductive atteinte** :
  1. Bloc A (`OmegaSixBase.lean`, `1 168` l.) `[PROUVÉ LEAN]` : socle `_k6`, abondance, cyclotomie `A_r`/`B_r`, `phi5_not_square_k6`, checkers `fuel : ℕ`.
  2. Bloc B.0 (`OmegaSixBase.lean`, `+632` l.) `[PROUVÉ LEAN]` : `cyclotomic_three_chain_contra_k6` (`27 ∣ σ(q^e)`), `cyclotomic_five_chain_contra_k6` (`125 ∣ σ(q^e)`), `cyclotomic_five_two_contra_k6`.
  3. Bloc B.1 (`OmegaSixBase.lean`, `+658` l.) `[PROUVÉ LEAN]` : tables `@[expose] def` des `220` paires exactes + `classifyRangeK6` vérifié par `decide` + **`five_primes_classification_k6`**.
- **Point de rupture (le « mur »)** : Limite temporelle de sprint (`900s`) atteinte juste après la validation propre de `five_primes_classification_k6` ; aucun blocage mathématique ni erreur de compilation Lean (`lake build` vert, `0` erreur).
- **Tentatives écartées** : Démarrer la rédaction de Bloc B.2 en fin de sprint au risque de casser la compilation avant le contrôle hôte (écarté selon `IMP-11`).
- **Action suivante proposée** : Au Sprint 03, **CONTINUER `strategy/Strategy/Proofs/OmegaSixBase.lean`** sans modifier les `2 458` lignes déjà vertes pour ajouter **Bloc B.2 (Régimes 1–3)**, puis passer immédiatement à **T1b (`OmegaSixComplete.lean`)**.

---

## Blocage 2 — `T2 : Rejet de B = 10^18 (norm_num deep recursion & cas HARD) et dépendance T1b pour B = 10^17`

- **Sous-problème visé** : Relèvement de `GoalNoOddPerfectBelow` dans `strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean` — cible $B = 10^{18}$ (`[RÉFUTÉ + CONTRE-EXEMPLE]`) repliée sur $B = 10^{17}$ (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`, en attente de T1b pour le Bloc 4).
- **Compteur de stagnation** : `sprints_bloques = 0` *(livrable Track B complet et vérifié livré dès ce premier sprint consacré à T2 : `proofs_or_notes/track_b/sprint_02_trackB_dag.md` + `sprint_02_trackB_t2_audit.py`)*.
- **Chaîne déductive atteinte** :
  1. Audit exact Python (`sprint_02_trackB_t2_audit.py`, 0 `float`) `[VÉRIFIÉ NUMÉRIQUEMENT]` : `B = 10^17`, `k_max = 1 883`, `0` cas `HARD`, `0` cas `q^3`, `23` premiers `mid_q`, `8` cas `q^2`, `95` friables, témoin max `48 037 081`.
  2. Sondes Lean `lake env lean --stdin` `[VÉRIFIÉ NUMÉRIQUEMENT]` : imports/signatures validés, `40` témoins `≤ 30 941` (`decide` via `isPrimeK6`) + `19` témoins `45 319..48 037 081` (`norm_num` séparés) compilés en `3.52s` real / `1.15s` user.
  3. DAG complet en 4 blocs (`~1 650` l.) `[ESQUISSE COMPLÈTE]` dans `proofs_or_notes/track_b/sprint_02_trackB_dag.md`.
- **Point de rupture (le « mur »)** :
  1. **Mur `B = 10^18` (`[RÉFUTÉ + CONTRE-EXEMPLE]` + `[BENCHMARK LEAN KO]`)** : échec de base `5 ≤ P.α` (`13^5*(15*74613)^2 < 10^18`, `17^5*(15*40755)^2 < 10^18`), `3` cas `HARD` (`53, 59, 163`), `17^3`, et `norm_num : Nat.Prime 153436090543` échoue sur `(kernel) deep recursion detected`.
  2. **Dépendance structurelle de `B = 10^17` envers T1b (`kuhnel_omega_ge_six`)** : sans `6 ≤ ω(n)`, les branches `B1`/`B2` à `ω(n) = 5` font exploser `k_min` (`19 393` / `35 757`, et `k = 27` en `B1` reste à `3.84e14 < 10^17`).
- **Tentatives écartées** :
  - Viser `B = 10^18` en un sprint Lean (écarté par contre-exemples exacts et crash noyau `norm_num`).
  - Conserver l'ébauche Sprint 01 (`sprint_01_trackB_verify_10e17_dag.py`) contenant 5 failles (`P.p = 5, P.α = 5` à `1.350e16 < 10^17`, `k = 19` sous `984 555`, hypothèses illicites `5,7 ∈ P.m` et `11 ∈ P.m` pour `31^2`, témoin `917 087 137` déclenchant `deep recursion` sous `norm_num`).
  - Regrouper les `52` témoins `norm_num` dans une seule conjonction `∧` (déclenche `(kernel) deep recursion detected` ; remplacé par `40` via `isPrimeK6` + `19` lemmes `norm_num` séparés).
- **Action suivante proposée** : Garder **T2 (`B = 10^17`)** prêt en file Track A (formalisation de `OmegaSixLowerBoundTight.lean` dès achèvement de **T1a + T1b**, ou Blocs 0–3 paramétrés par `hk6` si besoin) et réallouer **Track B** au Sprint 03 sur **T3** (`LockCStrataTight.lean`).

---

## Blocage 3 — `Track C (Sprint 02) : Expiration du budget 900s sans livrable écrit sur disque`

- **Sous-problème visé** : Exploration parallèle Track C (Sprint 02 / Cycle 28, destinée à `proofs_or_notes/track_b/sprint_02_trackC_dag.md` et `proofs_or_notes/scripts/sprint_02_trackC_*.py`, statut `[CONJECTURE / NON PROUVÉ]`).
- **Compteur de stagnation** : `sprints_bloques = 0` *(incident opérationnel de budget temps sur une voie exploratoire secondaire ; aucune piste du backlog n'est bloquée mathématiquement)*.
- **Chaîne déductive atteinte** :
  1. Lancement propre de la session `teamwork` isolée (`logs/lean_run_20261217_1816_sprint_02_trackC.log`, aucune modification hors périmètre).
  2. Aucun fichier `sprint_02_trackC_*` créé sur disque avant l'échéance des `900s`.
- **Point de rupture (le « mur »)** : Fin de fenêtre temporelle (`900s`) atteinte avant la phase d'écriture des notes/scripts par la session `teamwork` de Track C (latence d'orchestration interne sans sauvegarde intermédiaire).
- **Tentatives écartées** : Attendre la fin complète de toutes les sondes avant d'écrire une première version du script et de la fiche DAG sur disque.
- **Action suivante proposée** : Au Sprint 03, cibler explicitement **T3** (Track B) et **T4** ou **T5** (Track C) avec livrable incrémental écrit dès les 5 premières minutes dans `proofs_or_notes/scripts/` et `proofs_or_notes/track_b/`.
