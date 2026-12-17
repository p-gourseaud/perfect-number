# Rapport de blocages — Sprint 09 (Cycle 35)

- **Horodatage** : `2026-12-17T23:39:45+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(À l'issue du Sprint 09 : **`T1a`** a livré, compilé vert et fait valider par l'hôte **Slice 0 + Slice 1** [`regime1_euler_alpha_ge_five_contra_k6r`, `1 157` l., `7 609` jobs PASS], donc `sprints_bloques` est réinitialisé `1 → 0` [`in-progress`] ; **`T7`** a livré son DAG Track B complet et benchmarké [`todo`, `sprints_bloques = 0`, prêt pour Track A] ; **`T5`** reste **`blocked`** [`sprints_bloques = 2`, règle de rotation maintenue].)*

---

## Blocage 1 — `T1a (Track A) : Découpage volontaire — Slices 2–3 de OmegaSixRegimes.lean reportées au Sprint 10 (IMP-11)`

- **Sous-problème visé** : Achèvement de **T1a (`strategy/Strategy/Proofs/OmegaSixRegimes.lean`)** — Régime 2 (`P.p = 5 ∧ P.α = 1`, `regime2_euler_five_alpha_one_contra_k6r`), Régime 3 (`P.p ∈ {q₃, q₄} ∧ P.α = 1`, `regime3_euler_q3_q4_alpha_one_contra_k6r`) et corollaire unifié `five_primes_forces_euler_eq_q5_k6r` — statut **`[ESQUISSE COMPLÈTE]`** (`proofs_or_notes/track_b/t1a_modular_regimes_dag.md` + `proofs_or_notes/scripts/sprint_08_t1a_edge_verify.py` **`[VÉRIFIÉ NUMÉRIQUEMENT]`**).
- **Compteur de stagnation** : `sprints_bloques = 0` *(réinitialisé `1 → 0` suite à la livraison compilée et validée `PASS` de Slice 0 + Slice 1 `regime1_euler_alpha_ge_five_contra_k6r`)*.
- **Chaîne déductive atteinte** :
  1. Socle `strategy/Strategy/Proofs/OmegaSixBase.lean` (`2 458` l., `five_primes_classification_k6`) — **`[PROUVÉ LEAN]`**.
  2. Slice 0 + Slice 1 de `strategy/Strategy/Proofs/OmegaSixRegimes.lean` (`1 157` l., `8` théorèmes publics + `7` `@[expose] def`, `regime1_euler_alpha_ge_five_contra_k6r`, exporté dans `Strategy/Proofs.lean`, `lake build` `7 609` jobs `PASS`) — **`[PROUVÉ LEAN]`**.
  3. Slices 2–3 (Régimes 2–3) décrites dans `proofs_or_notes/track_b/t1a_modular_regimes_dag.md` et vérifiées sur les `220` paires par `sprint_08_t1a_edge_verify.py` — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : **Aucun mur technique ou mathématique** — arrêt volontaire après Slice 1 (`~7.5 min` avant fin de budget) pour respecter strictement la marge d'audit `IMP-11` (`≥ 5 min`) et la consigne Sprint 09 (`Slice 0 + Slice 1` uniquement), évitant tout risque de rollback `.lean` comme au Sprint 08.
- **Tentatives écartées** :
  - Empiler Slices 2–3 dans la même passe après la compilation de Slice 1 (écarté par discipline anti-rollback `IMP-11`).
- **Action suivante proposée** : **Sprint 10 — CONTINUER `strategy/Strategy/Proofs/OmegaSixRegimes.lean`** (sans toucher aux `1 157` lignes déjà compilées) pour formaliser **Slice 2 (Régime 2)** puis **Slice 3 (Régime 3 + `five_primes_forces_euler_eq_q5_k6r`)**, en conservant des lots `by decide` `≤ 25` paires et une compilation ciblée après chaque tranche.

---

## Blocage 2 — `T5 (Track B) : Statut blocked maintenu (EvenExponentsTight.lean — rotation activée au Sprint 07)`

- **Sous-problème visé** : Formalisation de nouvelles familles d'exposants pairs (Hagis–McDaniel cubique complet, `15 ≤ bigOmega n`, Kanold `e_q = 5 / 6 / 12`) dans `strategy/Strategy/Proofs/EvenExponentsTight.lean` — statut **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 2` *(statut **`blocked`** maintenu depuis le Sprint 07 ; piste non relancée aux Sprints 08–09, règle de rotation respectée)*.
- **Chaîne déductive atteinte** :
  1. Socle existant **`[PROUVÉ LEAN]`** : `SteuerwaldExtended.lean` (`2 037` l.) et `EvenExponentsObstructions.lean` (`2 673` l., Brauer 1943 complet, `15 * rad(m) ≤ m`, `2ω+3 ≤ Ω`, `13 ≤ Ω`).
  2. Scripts SymPy historiques (`sprint_05_trackC_t5_*.py`, `sprint_06_trackB_t5_audit.py`, `sprint_07_trackB_t5_verify.py`) sans fiche DAG Markdown sur disque.
  3. À noter côté **T7 (`sprint_09_trackB_dag.md`)** : la cible `15 ≤ bigOmega n` sera obtenue gratuitement comme corollaire en 2 lignes de `kuhnel_omega_ge_six` (`T1b`) + `2 * omega n + 3 ≤ bigOmega n` via `kuhnel_t2_upgrade_bridge_v3` (**`[ESQUISSE COMPLÈTE]`** + sonde Lean 4 OK), réduisant encore l'urgence de réouvrir T5.
- **Point de rupture (le « mur »)** : Trois sprints consécutifs (Sprints 05–07) sans fiche DAG Markdown ni compilation Lean (`reports/sprint_07_blockers.md`), plus pièges anti-`IMP-07` sur les exposants mixtes `{2, 4}`.
- **Tentatives écartées** : Réactiver T5 avant la clôture de la chaîne prioritaire `P1` (**T1a → T1b → T2 → T7**).
- **Action suivante proposée** : Maintenir **T5** en **`blocked`** jusqu'à la clôture de Kühnel (**T1a/T1b**), puis ne réouvrir qu'avec périmètre réduit (`≤ 2` théorèmes, ex. Kanold `e_q = 5 / 6`) et DAG Markdown écrit avant tout script.

---

## Blocage 3 — `T7 (Track B → Track A) : Pièges d'assemblage réfutés en amont & file d'attente Track A`

- **Sous-problème visé** : Formalisation Lean de **`strategy/Strategy/Proofs/AssemblyStatusV3.lean`** (`11` théorèmes publics fusionnant T3 + T4 + T6 + pont paramétré T1b/T2) — statut **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`proofs_or_notes/track_b/sprint_09_trackB_dag.md`, `sprint_09_trackB_t7_verify.py`, 4 sondes Lean `3.70–5.42 s` OK ; pas encore `[PROUVÉ LEAN]`).
- **Compteur de stagnation** : `sprints_bloques = 0` *(aucune stagnation — DAG livré au premier sprint d'exploration Track B)*.
- **Chaîne déductive atteinte** :
  1. Prérequis directs **`[PROUVÉ LEAN]`** : `AssemblyStatusV2.lean`, `LockCStrataTight.lean` (T3), `LockBTightBounds.lean` (T4), `RadicalRegimeTight.lean` (T6).
  2. DAG 4 blocs (`~1 280–1 450` l.) + script exact `sprint_09_trackB_t7_verify.py` (`exit 0`) + 4 sondes Lean `v4.37.0` (`-DwarningAsError=true`, `0` collision) — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : **Aucun mur technique** (compilable immédiatement sans attendre T1b/T2) ; simplement en file d'attente Track A derrière la priorité `P1` **T1a → T1b** (puis **T2**).
- **Tentatives écartées (`[RÉFUTÉ + CONTRE-EXEMPLE]` lors de l'audit Track B)** :
  - `739 ≤ m₀` et `1066 ≤ m₀` sous `10^17 ≤ n` réfutés (`m₀ = 729 / 735` et `1053 / 1065`) → remplacés par **`993 ≤ m₀`** et **`1053 ≤ m₀`**.
  - `1974025 * P.p < 2 * P.m^2` depuis `P.p < P.m` seul réfuté (`m = 984555, p = 984541`) → fermé via `(sigma_m_sq_lt_two_mul_m_sq n P).2`.
  - `M ≤ M^3` sans `1 ≤ M` (`K(1/24) = 1/2`) et délégation `hB_S → AssemblyStatusV2.close_locks_bc_v2` réfutés → remplacés par `pow_lt_pow_left₀` et un cœur dédié `close_locks_bc_v3_bound`.
- **Action suivante proposée** : Garder **T7** en **`todo` (`sprints_bloques = 0`)** prêt pour formalisation Track A en 4 tranches dès la chaîne `P1` (**T1a → T1b**) avancée/clôturée, ou en voie de repli immédiate en cas de blocage sur T1a/T1b.
