# Rapport de blocages — Sprint 03 (Cycle 29)

- **Horodatage** : `2026-12-17T19:05:30+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(À l'issue du Sprint 03, aucune piste n'atteint `sprints_bloques >= 2`, mais **T1a** passe en vigilance à **`sprints_bloques = 1`**.)*

---

## Blocage 1 — `T1a : Stagnation Lean sur Bloc B.2 (Régimes 1–3 de OmegaSixBase.lean)`

- **Sous-problème visé** : Formalisation Lean dans `strategy/Strategy/Proofs/OmegaSixBase.lean` (Bloc B.2) de la fermeture des **Régimes 1–3** (`P.p ∈ {5, q₃, q₄}`) sur les `220` paires classifiées par `five_primes_classification_k6` (statut actuel : Blocs A + B.0 + B.1 `[PROUVÉ LEAN]` à `2 458` lignes ; Bloc B.2 `[BLOQUÉ LEAN]` / `[ESQUISSE COMPLÈTE]`).
- **Compteur de stagnation** : `sprints_bloques = 1` *(aucun lemme Lean compilé ni écrit sur disque au Sprint 03 ; `git diff` sur `.lean` vide après `903s` — un second sprint sans progrès au Sprint 04 déclenchera `sprints_bloques = 2` et la rotation obligatoire)*.
- **Chaîne déductive atteinte** :
  1. Bloc A (`OmegaSixBase.lean`, `1 168` l., Sprint 01) `[PROUVÉ LEAN]` : socle `_k6`, abondance, cyclotomie `A_r`/`B_r`, `phi5_not_square_k6`, checkers `fuel : ℕ`.
  2. Bloc B.0 & B.1 (`OmegaSixBase.lean`, `+1 290` l. → `2 458` l., Sprint 02) `[PROUVÉ LEAN]` : `cyclotomic_three_chain_contra_k6`, `cyclotomic_five_chain_contra_k6`, `6` tables `@[expose] def` des `220` paires exactes, `five_primes_classification_k6`.
  3. Vérification numérique complète des Régimes 1–3 sur les `220` paires (`proofs_or_notes/scripts/kuhnel_190_verify.py`, Sprint 01) `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : Expiration du budget de sprint (`900s`) de la session `teamwork` Track A sans aucune édition persistée sur `OmegaSixBase.lean` (overhead d'orchestration/planification ou tentative d'attaquer les 3 régimes d'un seul bloc sans jalon intermédiaire compilé). Aucune erreur de compilation dans l'arbre existant (`lake build` vert à `7 601` jobs).
- **Tentatives écartées** : Traiter simultanément les Régimes 1, 2 et 3 (`P.p ∈ {5, q₃, q₄}`) en une seule passe avant d'écrire et compiler sur disque.
- **Action suivante proposée** : Au Sprint 04, découper strictement **Bloc B.2** en sous-jalons atomiques de `250–350` lignes écrits et compilés un par un dès les `5` premières minutes : **B.2a** (Régime 1 : `5 ≤ P.α ∧ P.p ∈ {5, q₃, q₄}` via `A_r`/`B_r` + `powModK6`), puis **B.2b** (Régime 2 : `P.p = 5 ∧ P.α = 1`), puis **B.2c** (Régime 3 : `P.p ∈ {q₃, q₄} ∧ P.α = 1`). Si aucun sous-jalon ne compile au Sprint 04 (`sprints_bloques = 2`), passer **T1a** à `blocked` et réallouer Track A vers **T3 (`LockCStrataTight.lean`)** dès le Sprint 05.

---

## Blocage 2 — `T4 (Track C) : Expiration du budget 900s avant rédaction de sprint_03_trackC_dag.md & 2 bugs de spécification`

- **Sous-problème visé** : Conception et vérification numérique du DAG complet de **T4 (`strategy/Strategy/Proofs/LockBTightBounds.lean`)** — raffinement du Verrou B (`5 ≤ α`, congruences mod 24 sur `s₀, s₁, s₂, sA, sB, P.s, P.v`, branche `¬(3 ∣ k)` et bornes *abc* sur `p^(23α - 52)`) (statut : `[CONJECTURE / NON PROUVÉ]` pour le DAG complet ; `[RÉFUTÉ + CONTRE-EXEMPLE]` pour 2 assertions erronées).
- **Compteur de stagnation** : `sprints_bloques = 0` *(premier sprint consacré à T4 ; script de sonde substantiel `proofs_or_notes/scripts/sprint_03_trackC_t4_probe.py` de `481` lignes livré sur disque avec 2 contre-exemples exacts identifiés)*.
- **Chaîne déductive atteinte** :
  1. Socle existant `[PROUVÉ LEAN]` : `LockBFactorization.lean` (`3 236` l., 13 théorèmes publics) et `ResidualLocksTight.lean` (`2 648` l.).
  2. Script de 5 batteries exactes (`int` / `Fraction` / `sympy`, `0 float`) écrit dans `proofs_or_notes/scripts/sprint_03_trackC_t4_probe.py` (`481` l.).
  3. Falsification exacte de 2 bugs de spécification vérifiés en Python (`[RÉFUTÉ + CONTRE-EXEMPLE]`).
- **Point de rupture (le « mur »)** :
  1. **Temps de calcul de `test_1`** : la boucle `r = 3, p ≤ 10000` dans `sprint_03_trackC_t4_probe.py` factorise des entiers `Q^2 ± Q + 1` jusqu'à `~10^24`, ralentissant l'exécution et contribuant au dépassement du budget `900s` avant l'écriture de `proofs_or_notes/track_b/sprint_03_trackC_dag.md`.
  2. **Mur mathématique #1 (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : `p % 24 = 17 → s₀ % 12 = 1` est **faux** dès `p = 41` (`r = 1`, `F₀ = 21`, `s₀ = 21 ≡ 9 [MOD 12]`) et `p = 89` (`s₀ = 5 ≡ 5 [MOD 12]`).
  3. **Mur mathématique #2 (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : la minoration par `Real.log 13` (supposant `13 ≤ p`) dans `2^25 * p^(23α - 52) < s^25` échoue à `p = 5, α = 5, s = 217` (`2^25 * 13^63 > 217^25`).
- **Tentatives écartées** :
  - Lancer `sympy.factorint(Q^2 ± Q + 1)` pour `r = 3` jusqu'à `p = 10000` dans une sonde rapide.
  - Revendiquer `s₀ % 12 = 1` pour `p % 24 = 17` ou supposer `13 ≤ p` sans exclure `p = 5` (rappel `IMP-13`).
- **Action suivante proposée** : Au Sprint 04, affecter **Track B** à la finalisation rapide de **T4** : borner `r = 3` à `p ≤ 500` (exécution `< 2s`), corriger les deux énoncés (`s₀ % 4 = 1` uniquement pour `p % 24 = 17` et `5 ≤ p` / `Real.log 5` pour le cas `p = 5`), exécuter les sondes `lake env lean --stdin`, et livrer `proofs_or_notes/track_b/sprint_04_trackB_dag.md`.

---

## Blocage 3 — `T3 (Track B) : Obstructions résiduelles e₀ ∈ {1, 2} (g = 1) non fermables par abc / NTermABC`

- **Sous-problème visé** : Fermeture complète du régime `α = 1 ∧ ω(d) = 2 ∧ g = 1` pour `e₀ = 1` (`q₀ % 4 = 3`) et `e₀ = 2` (`¬(P.s = 1 ∧ q₀ % 4 = 1)`) dans **T3 (`LockCStrataTight.lean`)** (statut : `[RÉFUTÉ + CONTRE-EXEMPLE]` pour la fermeture par *abc* / `NTermABC` ; le reste de **T3** est `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`).
- **Compteur de stagnation** : `sprints_bloques = 0` *(DAG complet de T3 livré et vérifié dès ce premier sprint : `proofs_or_notes/track_b/sprint_03_trackB_dag.md`)*.
- **Chaîne déductive atteinte** :
  1. Élimination de `G = gcd(q₀ - 2, q₀^(2e₀+1)) = 1` et finitude sans `(R, S, M, M₂)` de `{ω(d) = 2 ∧ g = 1 ∧ (3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}` (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`).
  2. Obstructions modulaires fortes sur `e₀ = 1` (`q₀ % 3 ≠ 1`, `2475 ≤ m₀`, `P.s = 1 → q₀ % 16 = 15`) et `e₀ = 2` (`q₀ % 5 ≠ 1`, `P.s = 1 → q₀ % 8 = 7`).
- **Point de rupture (le « mur »)** :
  1. Sous `EffectiveABC` (`k = 3`), l'inégalité d'exposants `4e₀ + 2 > (2e₀ + 6)(1 + ε)` échoue pour `e₀ = 1` (`6 < 8`) et `e₀ = 2` (`10 ≤ 10`).
  2. Sous `NTermABCConjectureStmt` (`k = 4`, exposant Browkin–Brzeziński `2k - 5 + ε = 3 + ε`), `rad^(3+ε)` domine `q₀^(2e₀+1)` pour tout `e₀ ≥ 1`.
  3. L'équation de Pell `e₀ = 1, P.s = 1` (`8 v^2 - (2 q₀ + 1)^2 = 7`) possède une orbite infinie impaire (`q = 15, 527, 17919, ...`).
- **Tentatives écartées** : Forcer la fermeture de `e₀ ∈ {1, 2}` par *abc* / `NTermABC` ou par modularité élémentaire seule ; affirmer `q % 12 ∈ {1, 11} → ∃ k, 3^(2k+1) % q = 1` (faux dès `q = 37`).
- **Action suivante proposée** : Garder `e₀ = 1` et `e₀ = 2` explicitement isolés dans le résidu anti-`IMP-12` de `no_odd_perfect_of_effective_abc_and_tight_lock_c_strata`, et passer **T3 (`LockCStrataTight.lean`)** en file prête pour formalisation **Track A**.
