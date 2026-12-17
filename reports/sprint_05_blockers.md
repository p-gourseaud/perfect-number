# Rapport de blocages — Sprint 05 (Cycle 31)

- **Horodatage** : `2026-12-17T20:12:00+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(À l'issue du Sprint 05 : aucune nouvelle piste n'atteint `sprints_bloques >= 2` ; **T4** est débloqué [`1 → 0`] grâce à son DAG complet ; **T1a** reste `blocked` [`sprints_bloques = 2`] depuis la rotation du Sprint 04.)*

---

## Blocage 1 — `T5 (Track C) : DAG Markdown EvenExponentsTight.lean non écrit avant la limite de 1 080 s`

- **Sous-problème visé** : Formalisation du DAG complet et sondes Lean lecture seule pour **T5 (`strategy/Strategy/Proofs/EvenExponentsTight.lean`)** — Hagis–McDaniel cubique complet (`q₀ % 3 = 1`), familles Kanold/McDaniel (`e_q = 5, 6, ...`, congruences), renforcement `15 ≤ bigOmega n` et 2-Brauer (`k = q₁ q₂`) — statut **`[CONJECTURE / NON PROUVÉ]`** (livrable exploratoire partiel).
- **Compteur de stagnation** : **`sprints_bloques = 0`** *(premier sprint ouvert sur T5, avec `4` scripts SymPy exacts écrits totalisant `2 501` lignes ; vigilance : exiger la fiche DAG consolidée au Sprint 06 pour éviter l'incrément à `1`)*.
- **Chaîne déductive atteinte** :
  1. Socle existant `[PROUVÉ LEAN]` : `SteuerwaldExtended.lean` (`2 037` l.) et `EvenExponentsObstructions.lean` (`2 673` l., Brauer 1943 complet, `15 * rad(m) ≤ m`, `2ω+3 ≤ Ω`, `13 ≤ Ω`).
  2. `4` scripts Python/SymPy exacts écrits sur disque dans `proofs_or_notes/scripts/` (`sprint_05_trackC_t5_probe.py` [`1 366` l.], `sprint_05_trackC_t5_verify.py` [`449` l.], `sprint_05_trackC_t5_refine.py` [`390` l.], `sprint_05_trackC_t5_extra.py` [`296` l.]).
  3. Croisement initial `math-strategist` + `computational-prober` achevé (selon `logs/lean_run_20261217_1953_sprint_05_trackC.log`), dernière passe chirurgicale `sprint_05_trackC_t5_verify.py` lancée avant la fin du budget.
- **Point de rupture (le « mur »)** : **Mur budgétaire (`1 080 s`)** atteint pendant la dernière passe de vérification chirurgicale et les sondes `lake env lean --stdin`, empêchant l'écriture du livrable consolidé `proofs_or_notes/track_b/sprint_05_trackC_dag.md`. De plus, le journal signale une obstruction sur `e_q = 6` (`P.p = 13`) et un arbitrage technique `norm_num` vs Pocklington (`IMP-14`) restant à certifier par écrit.
- **Tentatives écartées** : Considérer les résultats de T5 comme `[ESQUISSE COMPLÈTE]` ou `[VÉRIFIÉ NUMÉRIQUEMENT]` à partir du seul résumé de log sans fiche DAG vérifiée et reproductible sur disque.
- **Action suivante proposée** : Reprendre **T5** en priorité **Track B au Sprint 06** directement depuis les `4` scripts existants `proofs_or_notes/scripts/sprint_05_trackC_t5_*.py` (ne pas repartir de zéro), exécuter les vérifications exactes + sondes `lake env lean --stdin` et écrire `proofs_or_notes/track_b/sprint_06_trackB_dag.md` dès la première moitié du sprint.

---

## Blocage 2 — `T3 (Track A) : Découpage en 2 passes (Blocs 2–3 de LockCStrataTight.lean reportés au Sprint 06)`

- **Sous-problème visé** : Achèvement des **Blocs 2–3** de `strategy/Strategy/Proofs/LockCStrataTight.lean` (`alpha_one_cofactor_one_tight_structure`, `alpha_one_cofactor_one_tight_abc_and_baker_bounds`, percée finitude sans `(R, S, M, M₂)` `omega_two_cofactor_one_ge_three_and_one_prime_finite_of_abc`, réduction anti-`IMP-12` `no_odd_perfect_of_effective_abc_and_tight_lock_c_strata`, et filtre `descartesSpoof_lock_c_strata_tight_filter`) — statut **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** (Blocs 0–1 déjà **`[PROUVÉ LEAN]`**).
- **Compteur de stagnation** : **`sprints_bloques = 0`** *(avancée décisive : `+1 348` lignes Lean compilées, `2` théorèmes publics validés, `lake build` vert à `7 603` jobs)*.
- **Chaîne déductive atteinte** :
  1. DAG complet + vérifications SymPy + sondes Lean (`proofs_or_notes/track_b/sprint_03_trackB_dag.md`, Sprint 03) `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`.
  2. Blocs 0–1 de `strategy/Strategy/Proofs/LockCStrataTight.lean` (`1 348` l., exporté dans `Strategy/Proofs.lean`, `alpha_one_omega_index_eq_two_tight` et `alpha_one_omega_two_cofactor_one_structure`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`, Sprint 05) **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : **Découpage incrémental volontaire (`IMP-11`)** : les Blocs 0–1 (`1 348` lignes `100 % ℕ`) ont consommé le budget nominal de `1 080 s` afin de garantir une compilation et un export 100 % verts sans risquer un rollback comme au Sprint 04. Aucun mur mathématique ni tactique non résolu.
- **Tentatives écartées** : Forcer l'écriture des Blocs 2–3 en fin de sprint sans marge de compilation (cause du rollback Sprint 04 sur `OmegaSixBase.lean`).
- **Action suivante proposée** : **Poursuivre T3 sur Track A au Sprint 06** en ajoutant incrémentalement Bloc 2 (`~400` l.) puis Bloc 3 (`~380` l.) à `strategy/Strategy/Proofs/LockCStrataTight.lean` (sans modifier les `1 348` lignes déjà compilées), avec `lake build Strategy.Proofs.LockCStrataTight` validé après chaque bloc.

---

## Blocage 3 — `T1a (Track A) : Statut blocked maintenu (Kühnel Bloc B.2, OmegaSixBase.lean)`

- **Sous-problème visé** : Régimes 1–3 sur les `220` paires de `five_primes_classification_k6` (`OmegaSixBase.lean` / futur `OmegaSixRegimes.lean`) — statut **`[BLOQUÉ LEAN]`**.
- **Compteur de stagnation** : **`sprints_bloques = 2`** *(statut **`blocked`** maintenu depuis la rotation du Sprint 04 ; piste non relancée au Sprint 05)*.
- **Chaîne déductive atteinte** :
  1. Blocs A + B.0 + B.1 de `OmegaSixBase.lean` (`2 458` l., `86` déclarations, `five_primes_classification_k6`) `[PROUVÉ LEAN]`.
  2. Vérification exacte `kuhnel_190_verify.py` sur les `220` paires `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : Échec monolithique au Sprint 04 (`~960` lignes ajoutées d'un coup, `maxRecDepth` l. `3073`, `subst` sur champs/`let`, `ZMod` inachevés) ; piste gelée tant que Track A avance vite sur **T3** puis **T4**.
- **Tentatives écartées** : Alourdir `OmegaSixBase.lean` au-delà de `2 458` lignes par gros blocs monolithiques.
- **Action suivante proposée** : Maintenir **T1a** en **`blocked`** pendant l'achèvement de **T3** (Sprint 06) et la formalisation de **T4 (`LockBTightBounds.lean`)** ; ne rouvrir T1a que dans un module séparé `OmegaSixRegimes.lean` par blocs `≤ 250` lignes.

---

## Blocage 4 (résolu / frontière théorique) — `T4 (Track B) : Finitude α = 5 ∧ s₁ * s₂ ≤ S hors 3-termes abc`

- **Sous-problème visé** : Finitude de la sous-famille `P.α = 5 ∧ s₁ * s₂ ≤ S` dans `LockBTightBounds.lean` sous `EffectiveABCConjectureStmt` élémentaire — statut **`[CONJECTURE / NON PROUVÉ]`** *(piste T4 elle-même débloquée : `sprints_bloques` remis à `0`, DAG complet `T1–T11` livré)*.
- **Compteur de stagnation** : **`sprints_bloques = 0`** *(T4 débloqué au Sprint 05)*.
- **Chaîne déductive atteinte** :
  1. `LockBFactorization.lean` (`3 236` l.) et `ResidualLocksTight.lean` (`2 648` l.) `[PROUVÉ LEAN]`.
  2. `proofs_or_notes/track_b/sprint_05_trackB_dag.md` (`371` l., `T1–T11`) + `sprint_05_trackB_t4_verify.py` (`915` l., `4.83 s`, sondes Lean OK) `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : À `α = 5` (`r = 1`), les facteurs individuels `s₀, s₁, s₂` relèvent d'équations de Pell à infinité de solutions (`[RÉFUTÉ + CONTRE-EXEMPLE]`, ex. `s₂ = 3` à `p = 313`), et la borne sur le produit `s₁ * s₂ ≤ S` correspond à la courbe elliptique `D Y² = X⁴ + X² + 1` (genre 1, finitude par Siegel 1929 mais hors portée des identités 3-termes *abc* élémentaires où `rad = Ω(p³..p⁵) ≫ c`).
- **Tentatives écartées** : Forcer une borne *abc* 3-termes sur `s₀, s₁, s₂` ou `s₁ * s₂` à `r = 1` (`α = 5`).
- **Action suivante proposée** : Formaliser **T4 (`LockBTightBounds.lean`)** tel que spécifié dans `sprint_05_trackB_dag.md` dès que **T3** sera achevé sur Track A (les bornes individuelles sur `s₀, s₁, s₂` étant optimales dès `17 ≤ α ∧ 3 ∣ k`, soit `r ≥ 3`).
