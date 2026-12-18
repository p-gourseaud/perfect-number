# Rapport de blocages — Sprint 17 (Cycle 43)

- **Horodatage** : `2026-12-18T02:40:00+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(Bilan Sprint 17 : **`T9`** passe à **`proved`** [`LockCOmegaGeThreeDeep.lean` complet, Blocs 0–4, `4 169` l., `IsLockCOmegaThreeCaptured` + `8` théorèmes publics `T1–T8`, `lake build` `7 621` jobs `exit 0` re-vérifié en consolidation, Gate 1 & `proof-auditor` = `PASS`, `sprints_bloques = 0`, malgré code de retour runner Track A = `1`] ; **`T10`** (`LockCOmegaTwoComplete.lean`) est prêt en **`P1 / todo`** grâce au DAG Track B `sprint_17_trackB_dag.md` ; **`T5`** reste **`blocked`** [`sprints_bloques = 2`].)*

---

## Blocage 1 — `T9 (Track A) : Aucun blocage technique — Piste close (proved), mur mathématique des strates résiduelles hors T9`

- **Sous-problème visé** : Verrou C résiduel (`3 ≤ ω(d)` & `5 ≤ α ∧ p^α < m`, `strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean`) — statut **`[PROUVÉ LEAN]`** pour l'ensemble des Blocs 0–4 (`IsLockCOmegaThreeCaptured` + `T1–T8`), et **`[CONJECTURE / NON PROUVÉ]`** pour les strates non capturées hors `T9`.
- **Compteur de stagnation** : `sprints_bloques = 0` *(piste **T9** clôturée en 2 sprints [Passe 1 au Sprint 16, Passe 2 au Sprint 17], 0 rollback, `lake build` `7 621` jobs `exit 0`)*.
- **Chaîne déductive atteinte** :
  1. DAG Track B (`proofs_or_notes/track_b/sprint_15_trackB_dag.md`) + `sprint_15_trackB_t9_falsify.py` (`exit 0` en `0.70 s`) + `sprint_15_trackB_t9_lean_probes.py` (`exit 0` en `30.39 s`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  2. Passe 1 (Sprint 16, Blocs 0–2, `2 276` l., `T1–T3`) : pont Nielsen, `1575289 ≤ P.index`, `3315 ≤ m₀`, `49725`/`9945 ≤ m₀`, `345 ≤ rad(d)`, LTE `g_ram * g_unram`, rigidité `g ∈ {3, 5}` — **`[PROUVÉ LEAN]`**.
  3. Passe 2 (Sprint 17, Blocs 2b–4, `4 169` l. au total, `T4`, `IsLockCOmegaThreeCaptured`, `T5–T8`, `lake build` `7 621` jobs `exit 0`, `-DwarningAsError=true` `exit 0`, `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur 8/8 théorèmes, Gate 1 & `proof-auditor` = `PASS`) — **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** :
  - **Aucun mur technique sur T9** (`LockCOmegaGeThreeDeep.lean` est 100 % complet et audité).
  - **Mur mathématique résiduel hors T9 (`[CONJECTURE / NON PROUVÉ]`)** :
    1. `hResC_alpha_ge5_tight` : `K_d < ω(d)` sans borne sur `rad(d)`, ou `ω(d) ≤ K_d` avec `(p^α)^a < s^b` et tous les facteurs `sB, sA, s₀, s₁, s₂ > S` ;
    2. `α = 1 ∧ ω(d) = 3` : `q₀ < max(d.pf)`, `1 < g_unram`, `e₀ ∈ {1, 2}`, ou sous-cas `e₀ = 3 ∧ g = 1 ∧ P.s = q₁ q₂ ∧ ¬(q₁ ∣ (q₀-1)v) ∧ ¬(q₂ ∣ (q₀-1)v) ∧ q₀ ∣ σ(q₂^(2e₂))` ;
    3. `α = 1 ∧ 4 ≤ ω(d)` : `2 e₀ < ω(d) + 4`, `q₀ < max(d.pf)`, `1 < g_unram`, ou `K_d < ω(d)` sans borne sur `rad(d)`.
- **Tentatives écartées** : Consignées dans `sprint_15_trackB_dag.md` §1.2 (`7` pièges `[RÉFUTÉ + CONTRE-EXEMPLE]`, notamment `45045 ≤ m₀`, coupe LTE naïve `r ∣ 2e₀+1`, `g = 7` rigide sans `q₀ % 7 = 1`, `x₀ = 3` dans `cube_linear_le`, `1 ≤ K(ε)`).
- **Action suivante proposée** : Clôturer **T9** en `proved` dans `state/backlog.md` et basculer immédiatement Track A (Sprint 18) sur **T10 (`LockCOmegaTwoComplete.lean`, Passe 1)**.

---

## Blocage 2 — `T10 (Track B → Track A) : DAG complet & sondes A–F vertes — Reste formalisation complète en 2 passes`

- **Sous-problème visé** : Élimination complète de `S1` et `S2` (`IsLockCOmegaTwoSurvivorS1S2`) sous *abc* pour fermer **100 %** de `P.α = 1 ∧ omega P.index = 2` (`strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean`) — statut **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[PROUVÉ LEAN (sondes A–F)]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`.
- **Chaîne déductive atteinte** :
  1. Socle `LockCOmegaTwoDeep.lean` (`T8`, `2 217` l., **`[PROUVÉ LEAN]`**) et `AssemblyStatusV3.lean` (`T7`, `2 058` l., **`[PROUVÉ LEAN]`**).
  2. Falsification exacte **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : `sprint_16_trackB_t10_falsify.py` (`0.27 s`, `exit 0`) + `sprint_17_trackB_t10_full_verify.py` (`0.05 s`, `exit 0`).
  3. Sondes Lean `v4.37.0` sans `sorry` **`[PROUVÉ LEAN (sondes A–F, 6/6 vertes)]`** : Sondes A–C (`sprint_16_trackB_t10_lean_probes.py`, `31.28 s`, `exit 0`) + Sondes D–F (`sprint_17_trackB_t10_lean_probes.py`, `29.85 s`, `exit 0`) sous `-DwarningAsError=true`, `[propext, Classical.choice, Quot.sound]`.
  4. DAG atomique complet livré : `proofs_or_notes/track_b/sprint_17_trackB_dag.md` (`375` l., `6` maillons, `Thm 1–11`, `0 instance`).
- **Point de rupture (le « mur »)** : Pas encore formalisé dans `strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean` (prévu en 2 passes atomiques `~730 l. + ~670 l.`, et reste conditionnel à *abc* ; l'élimination inconditionnelle et les 6 verrous résiduels hors `ω(d) = 2` demeurent `[CONJECTURE / NON PROUVÉ]`).
- **Tentatives écartées** : `8` pièges `[RÉFUTÉ + CONTRE-EXEMPLE]` / `IMP-04` filtrés dans `sprint_17_trackB_dag.md` §3 (`σ 1 (90²) = 26257 ≠ 8191`, Goormaghtigh à `|S_v| = 3` `{3, 5, 7}`, bord `q₀ = 2`, `Coprime 7 ((2q₀+1)²)` sans `¬(7 ∣ P.v)` à `q₀ = 3`, seuils `R ≤ 10`, `s2_large_w_primes_nat_bound` sans `q₁.Prime` à `q₁ = 15`, `push_cast` sur `3^240` `IMP-04`, `push_neg` déprécié), ainsi que l'élimination par congruences finies sur `S1/S2` et l'hypothèse inutile `1 ≤ K(1/239)`.
- **Action suivante proposée** : Promouvoir **T10** en **`P1 / todo`** pour Track A Sprint 18 (Passe 1).

---

## Blocage 3 — `T5 (Track B) : Statut blocked maintenu (EvenExponentsTight.lean — rotation Sprint 07)`

- **Sous-problème visé** : Nouvelles familles d'exposants pairs (Hagis–McDaniel cubique complet, Kanold `e_q = 5 / 6`) dans `strategy/Strategy/Proofs/EvenExponentsTight.lean` — statut **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 2` *(maintenu **`blocked`** depuis le Sprint 07)*.
- **Chaîne déductive atteinte** : `SteuerwaldExtended.lean` (`2 037` l.), `EvenExponentsObstructions.lean` (`2 673` l.), `15 ≤ bigOmega n` (`AssemblyStatusV3.lean`) — **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : Absence de DAG Markdown réduit + piège `IMP-07` sur exposants mixtes `{2, 4}`.
- **Tentatives écartées** : Réouverture sans DAG réduit (`≤ 2` théorèmes) pré-validé par `computational-prober`.
- **Action suivante proposée** : Maintenir **T5** en **`blocked`** ; allouer Track B (Sprint 18) à **T11** (`AssemblyStatusV4.lean` ou strates résiduelles `ω(d) = 3` / `Verrou B α = 5`).
