# Rapport de blocages — Sprint 15 (Cycle 41)

- **Horodatage** : `2026-12-18T01:56:00+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(Bilan consolidé Track A + Track B à l'issue du Sprint 15 : **`T8`** passe à **`proved`** [`LockCOmegaTwoDeep.lean` complet, Blocs 1–4, `2 217` l., `11` théorèmes publics + `@[expose] def IsLockCOmegaTwoSurvivorS1S2`, `proof-auditor` = `PASS`, `sprints_bloques = 0`] ; **`T9`** est **débloquée avant rotation** grâce à la livraison sur disque de `proofs_or_notes/track_b/sprint_15_trackB_dag.md` + `sprint_15_trackB_t9_falsify.py` [`exit 0`, `7` contre-exemples filtrés] et passe à **`P1` / `in-progress` / `sprints_bloques = 0`** prête pour Track A Sprint 16 ; **`T5`** reste **`blocked`** [`sprints_bloques = 2`].)*

---

## Blocage 1 — `T8 (Track A) : Aucun blocage technique — Piste close (proved), mur résiduel S1/S2 sur α = 1 ∧ ω(d) = 2`

- **Sous-problème visé** : Achever la formalisation de **T8** (`strategy/Strategy/Proofs/LockCOmegaTwoDeep.lean`, Blocs 3 + 4 : `@[expose] def IsLockCOmegaTwoSurvivorS1S2`, `Thm 6–11` *abc* `ε = 1/24` `rad(d) < M₀^9`, finitude 4-variantes, réduction anti-`IMP-12`, filtre anti-*spoof*) — statut **`[PROUVÉ LEAN]`** pour l'ensemble des Blocs 1–4, et **`[CONJECTURE / NON PROUVÉ]`** pour l'élimination des deux survivants hyper-rigides `S1, S2`.
- **Compteur de stagnation** : `sprints_bloques = 0` *(piste **T8** clôturée en 2 passes atomiques aux Sprints 14–15, 0 rollback, `lake build` `7 619` jobs `exit 0`)*.
- **Chaîne déductive atteinte** :
  1. DAG Track B (`proofs_or_notes/track_b/sprint_12_trackB_dag.md`) + `sprint_12_trackB_t8_verify.py` (`exit 0`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  2. Passe 1 (Blocs 1 + 2, Sprint 14, `Thm 1–5`) : LTE exact, collapse `ω(d) = 2`, kills inconditionnels `S3/S4`, structures `S1/S2` — **`[PROUVÉ LEAN]`**.
  3. Passe 2 (Blocs 3 + 4, Sprint 15, `IsLockCOmegaTwoSurvivorS1S2` + `Thm 6–11`, `2 217` l. au total, `lake build` `7 619` jobs `exit 0`, `-DwarningAsError=true` `exit 0`, `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur 11/11 théorèmes, `proof-auditor` = `PASS`) — **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** :
  - **Aucun mur technique sur T8** (`LockCOmegaTwoDeep.lean` est 100 % complet et audité).
  - **Mur mathématique résiduel** : les 2 survivants `S1` (`P.s = 1, g = 1, e₀ = 1`, `2v² = q₀² + q₀ + 2`) et `S2` (`P.s = 1, g = 1, e₀ = 2`, `2v² = q₀⁴ + q₀³ + q₀² + q₀ + 2`) résistent à *abc* 3-termes (`ε = 1/24`) et aux congruences finies (`[CONJECTURE / NON PROUVÉ]`).
- **Tentatives écartées** : Ne pas tenter de tuer `S1`/`S2` par congruences finies (cf. relèvement de Hensel `2`-adique `q₀ % 8 = 7`, `sprint_12_trackB_dag.md` §1.2) ni de contourner `3 < K(1/24)` dans Modèle 1 (piège `M₀ = 2`).
- **Action suivante proposée** : Clôturer **T8** en `proved` et basculer immédiatement Track A (Sprint 16) sur **T9 (`LockCOmegaGeThreeDeep.lean`, Passe 1)**.

---

## Blocage 2 — `T9 (Track B → Track A) : DAG complet livré (rotation évitée) — Sondes Lean restantes & mur mathématique des strates résiduelles`

- **Sous-problème visé** : Verrou C résiduel (`3 ≤ ω(d)` & `5 ≤ α ∧ p^α < m`, `strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean`) — statut **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** pour les 8 théorèmes du DAG (`sprint_15_trackB_dag.md`), et **`[CONJECTURE / NON PROUVÉ]`** pour les strates non capturées.
- **Compteur de stagnation** : `sprints_bloques = 0` *(remis de `1` à `0` : la livraison sur disque de `proofs_or_notes/track_b/sprint_15_trackB_dag.md` + `proofs_or_notes/scripts/sprint_15_trackB_t9_falsify.py` lève le risque de rotation du Sprint 15)*.
- **Chaîne déductive atteinte** :
  1. Socle amont **`[PROUVÉ LEAN]`** : `AssemblyStatusV3.lean` (T7), `OmegaSixComplete.lean` (T1b), `OmegaSixLowerBoundTight.lean` (T2), `LockCOmegaTwoDeep.lean` complet (T8, dont `factorization_sigma_prime_pow_eq_of_mod_one`).
  2. Falsification exacte **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : `proofs_or_notes/scripts/sprint_15_trackB_t9_falsify.py` (`937` l., `exit 0` en `0.70 s`, zéro `float`) + ré-exécution `sprint_13_trackB_t9_{verify,probe}.py` (`exit 0` en `3.95 s`).
  3. DAG atomique complet **`[ESQUISSE COMPLÈTE]`** : `proofs_or_notes/track_b/sprint_15_trackB_dag.md` (`469` l., `4` blocs, `IsLockCOmegaThreeCaptured` + `8` théorèmes `T1–T8`, plan 2 passes atomiques `~750 l. + ~700 l.`).
- **Point de rupture (le « mur »)** :
  - **Point de vigilance technique (mineur)** : Track B s'est terminé avant de créer et exécuter le script optionnel de sondes Lean `proofs_or_notes/scripts/sprint_15_trackB_t9_lean_probes.py` (§6 du DAG) ; les signatures exactes et leçons d'API devront être vérifiées directement lors du démarrage de Passe 1 sur Track A.
  - **Mur mathématique résiduel hors T9 (`[CONJECTURE / NON PROUVÉ]`)** :
    1. `hResC_alpha_ge5` : `K_d < ω(d)` sans borne sur `rad(d)`, ou `ω(d) ≤ K_d` avec `(p^α)^a < s^b` et tous les facteurs `sB, sA, s₀, s₁, s₂ > S` ;
    2. `α = 1 ∧ ω(d) = 3` : `q₀ < max(d.pf)`, `1 < g_unram`, `e₀ ∈ {1, 2}`, ou sous-cas `e₀ = 3 ∧ g = 1 ∧ P.s = q₁ q₂ ∧ ¬(q₁ ∣ (q₀-1)v) ∧ ¬(q₂ ∣ (q₀-1)v) ∧ q₀ ∣ σ(q₂^(2e₂))` ;
    3. `α = 1 ∧ 4 ≤ ω(d)` : `2 e₀ < ω(d) + 4`, `q₀ < max(d.pf)`, `1 < g_unram`, ou `K_d < ω(d)` sans borne sur `rad(d)`.
- **Tentatives écartées (`7` `[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
  1. `45045 ≤ m₀` pour `e₀ = 1` (`105 ∣ 45045` et `k = 3 ≠ 15`) → remplacé par `49725 = 15 · 3315` ;
  2. Coupe LTE naïve `r ∣ 2e₀ + 1` (contre-exemples `(11, 10, 7)` et `(37, 10, 7)`) → remplacée par `q₀ % r = 1` ;
  3. Rigidité `g` premier au-delà de `{3, 5}` (contre-exemple `q₀ = 53, e₀ = 1, σ(53²) = 7 · 409`) → restreinte à `g.Prime ∧ q₀ % g = 1` et `g ∈ {3, 5}` ;
  4. `(x₀ + 2d)³ ≤ x₀³ · 3^d` pour `x₀ = 3` (`125 > 81` à `d = 1`) → restreinte à `5 ≤ x₀` ;
  5. `e₀ = 2 → ¬(q₀ ∣ g + 1)` par congruences seules (famille infinie Vieta jumping) → limitée à `e₀ = 1` et `g ∈ {3, 5, 7}` ;
  6. Hypothèse implicite `1 ≤ K(ε)` (`K⁹⁶ ≤ (K⁴)²⁵`, `M₀ ∈ {1, 2, 3}`) → remplacée par `3^25 * K(1/24)^48 * (max S 1)^25 ≤ X_S` et `9^21 * M₀^17` ;
  7. Supposer `345 = 3·5·23` premier triple survivant (140 triples `< 2379` tombent) → borne `345 ≤ rad(d)` conservée par parcimonie Lean (`6` cas).
- **Action suivante proposée** : Promouvoir **T9** en **`P1`** sur **Track A (Sprint 16, Passe 1)** pour formaliser `Bloc 0 + T1 + T2 + T3` dans `strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean` (en commençant par vérifier le header d'imports du DAG).

---

## Blocage 3 — `T5 (Track B) : Statut blocked maintenu (EvenExponentsTight.lean — rotation Sprint 07)`

- **Sous-problème visé** : Nouvelles familles d'exposants pairs (Hagis–McDaniel cubique complet, Kanold `e_q = 5 / 6`) dans `strategy/Strategy/Proofs/EvenExponentsTight.lean` — statut **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 2` *(règle de rotation appliquée depuis le Sprint 07, maintenu **`blocked`**)*.
- **Chaîne déductive atteinte** : `SteuerwaldExtended.lean` (`2 037` l.), `EvenExponentsObstructions.lean` (`2 673` l.), et `15 ≤ bigOmega n` prouvé inconditionnellement via `AssemblyStatusV3.odd_perfect_unconditional_master_summary_v3` — **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : Sprints historiques 05–07 sans fiche DAG Markdown + piège anti-`IMP-07` sur exposants mixtes `{2, 4}`.
- **Tentatives écartées** : Réouvrir T5 sans DAG réduit (`≤ 2` théorèmes) pré-validé par `computational-prober`.
- **Action suivante proposée** : Maintenir **T5** en **`blocked`** ; allouer Track B (Sprint 16) en priorité à la prochaine piste stratégique (**T10** : consolidation `AssemblyStatusV4.lean` post-T8/T9 ou attaque ciblée des strates résiduelles `ω(d) = 3` / `Verrou B α = 5`).
