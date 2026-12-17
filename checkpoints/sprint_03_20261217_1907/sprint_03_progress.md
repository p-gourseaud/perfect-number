# Rapport d'avancement — Sprint 03 (Cycle 29)

- **Horodatage** : `2026-12-17T19:05:30+01:00`
- **Branche** : `exp/swarm-oddperfect-run4` (base `dd289ad`, `0` fichier `.lean` modifié sur ce sprint)
- **Voies actives** : Track A (Lean `xhigh`, T1a) | Track B (Math+SymPy `xhigh`, T3) | Track C (Math+SymPy `xhigh`, T4)
- **Statut compilation Lean** : **`statut Lean=1` (VALIDÉ — état inchangé depuis Sprint 02)** — `lake build` OK (`7 601` jobs, `0` nouveau `sorry`, `0` avertissement hors les 2 conjectures ouvertes `PerfectNumber/OddPerfect.lean` et `PerfectNumber/EvenPerfect.lean`), intégrité syntaxique OK (`0` primitive interdite, signatures intactes).

## 1. Résultats `[PROUVÉ LEAN]` (Track A)
- **Aucun nouveau théorème ou lemme Lean produit durant le Sprint 03 (Cycle 29)** : `git diff --stat` sur les fichiers `.lean` est vide ; le budget de `900s` (`903s` mesurés) sur **T1a** (`strategy/Strategy/Proofs/OmegaSixBase.lean`, Bloc B.2 : Régimes 1–3) s'est écoulé sans modification écrite sur disque.
- **Acquis `[PROUVÉ LEAN]` préservé (inchangé depuis Sprint 02)** : `strategy/Strategy/Proofs/OmegaSixBase.lean` reste vert à **`2 458` lignes** (Blocs A + B.0 + B.1 : `86` déclarations, dont `cyclotomic_three_chain_contra_k6`, `cyclotomic_five_chain_contra_k6` et `five_primes_classification_k6`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`, `lake build` `7 601` jobs).
- **Conséquence backlog (`state/backlog.md`)** : compteur de stagnation de **T1a** incrémenté de `0` à **`sprints_bloques = 1`** (seuil de rotation `>= 2` non encore atteint ; dernière chance au Sprint 04 avant bascule automatique).

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)
- **Track B — T3 (`LockCStrataTight.lean`)** : `proofs_or_notes/scripts/sprint_03_trackB_t3_probe.py` (`1.83s`, exit `0`) et `proofs_or_notes/scripts/sprint_03_trackB_t3_verify.py` (`0.16s` + `5.25s` Lean, arithmétique exacte `int` / `sympy.Rational`, `0 float`) :
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]`** :
    - Tables de non-résidus `(3, {7, 17, 19, 29, 31})` et `(5, {7, 13, 17, 23, 29})` certifiées par parité de `ord_q(a)` ; cas `(3, 11)` vérifié sur tous les premiers `5 ≤ r ≤ 5000, r ≠ 11` (`3 ∤ Φ₅(r)`, `Φ₅(r) ≠ 11^k`) ; `11 ∣ σ(5^(2k)) ⇒ 71 ∣ σ(5^(2k))` et `19 ∣ σ(5^(2k)) ⇒ 31 * 829 ∣ σ(5^(2k))` pour `1 ≤ k ≤ 500`.
    - Congruences `g = 1` (`q₀ % (2e₀+1) ≠ 1`, `e₀ = 1` et `e₀ = 2`) et minorations numériques (`115831 ≤ d`, `341^2 = 116281`, `241 ≤ m₀`, `2475`, `3003`, `1616615`) validées avec `0` contre-exemple.
    - Tous les exposants *abc* / Baker (`10e₀ - 30`, `46e₀ - 127`, `6e₀ - 22`, `q₁^167 < K(1/24)^1656`, `rad(d) < M₀^23`, `B = 12^12` et `B = 46656`) vérifiés exactement en `sympy.Rational`.
    - Sondes `lake env lean --stdin` (**`[VÉRIFIÉ NUMÉRIQUEMENT]`** / `[BENCHMARK LEAN OK]`, `5.25s` wall / `1.61s` user, exit `0`) : imports exacts, `#check` des `17` dépendances, `10` tables `decide` et témoins symboliques `descartesSpoof` compilent sans `maxRecDepth` ni avertissement.
  - **`[RÉFUTÉ + CONTRE-EXEMPLE]` (4 fausses pistes écartées avant Lean)** :
    1. `(∃ k, 3^(2k+1) % q = 1) ↔ q % 12 ∈ {1, 11}` : sens `←` faux dès **`q = 37`** (`ord_{37}(3) = 18` pair, `106` contre-exemples premiers `≤ 5000`).
    2. Fermeture de `e₀ ∈ {1, 2}` sous `g = 1` par `EffectiveABC` (`k = 3`, `6 < 8` et `10 ≤ 10`) ou `NTermABC` (`k = 4`, exposant Browkin–Brzeziński `2k - 5 + ε = 3 + ε` trop grand) ; sous Baker `B = 46656`, `2e₀ ≤ 4e₀ - 18` échoue dès **`e₀ = 5`** (`10 > 2`, ne vaut qu'à partir de `9 ≤ e₀`).
    3. Impossibilité élémentaire de `e₀ = 1, P.s = 1` (`8 v^2 - (2 q₀ + 1)^2 = 7`) : orbite infinie impaire `q = 15, 527, 17919, 608735, ...`.
    4. Application de `q₂^4 < K(1/6)^6 * q₁^7` sans `q₀ = q₁` (exige `q₂ ∈ m₀.primeFactors`).
- **Track C — T4 (`LockBTightBounds.lean`)** : `proofs_or_notes/scripts/sprint_03_trackC_t4_probe.py` (`481` lignes écrites sur disque ; exécution complète interrompue car `test_1` factorise `Q^2 - Q + 1` pour `r = 3, p ≤ 10000`) :
  - **`[RÉFUTÉ + CONTRE-EXEMPLE]` (2 bugs de spécification vérifiés en Python exact)** :
    1. L'assertion `p % 24 = 17 → s₀ % 12 = 1` est fausse dès **`p = 41`** (`r = 1`, `F₀ = 21`, `s₀ = 21`, `s₀ % 12 = 9`) ainsi qu'à `p = 89` (`s₀ = 5`, `s₀ % 12 = 5`), `p = 113, 137, 257`.
    2. L'usage de `Real.log 13` (`13 ≤ p`) dans `2^25 * p^(23α - 52) < s^25` échoue à **`p = 5, α = 5, s = 217`** (`2^25 * 13^63 > 217^25`, alors que `2^25 * 5^63 < 217^25` est vrai).
  - **`[CONJECTURE / NON PROUVÉ]`** : les 5 batteries complètes de `sprint_03_trackC_t4_probe.py` (congruences mod 24, scission mod 3, branche `¬(3 ∣ k)`, bornes *abc* `23α - 52`, `p^α < sA^5`, `p^α < 3^25 s₀^25`) restent à exécuter sur une plage rapide et à synthétiser dans une fiche DAG.

## 3. Avancées exploratoires en parallèle (Track B / Track C)
- **Track B — T3 (`proofs_or_notes/track_b/sprint_03_trackB_dag.md`, `211` lignes)** : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** — DAG atomique complet en 4 blocs (`~1 450–1 700` lignes Lean, `0 sorry`, `0 instance` [`IMP-06`], strict anti-`IMP-12`) pour `strategy/Strategy/Proofs/LockCStrataTight.lean` :
  - `alpha_one_omega_index_eq_two_tight` (`115831 ≤ d`, `35 ≤ q₁ * q₂`, `q₁ = 3 → 13 ≤ q₂`, `q₁ = 5 → 31 ≤ q₂`, `q₀ = q₁ → 77 ≤ q₁ * q₂`, `15 ≤ u * v`, Roberts, `2ω+3 ≤ Ω`) ;
  - `alpha_one_omega_two_cofactor_one_structure` ;
  - `alpha_one_cofactor_one_tight_structure` (`241 ≤ m₀`, `e₀ = 1 → 2475 ≤ m₀`, `3 * n < 2 * m₀^6`, `27 * n < 2 * m₀^6` si `P.s = 1`, `q₀ % (2e₀+1) ≠ 1`, congruences `e₀ = 1, 2`) ;
  - `alpha_one_cofactor_one_tight_abc_and_baker_bounds` (élimination `G = 1` → `10e₀ - 30`, `46e₀ - 127`, `6e₀ - 22`, Baker `B = 12^12` et `B = 46656`, `NTermABC`) ;
  - **Percée finitude** `omega_two_cofactor_one_ge_three_and_one_prime_finite_of_abc` : finitude **sans aucun paramètre `(R, S, M, M₂)`** de `{α = 1 ∧ ω(d) = 2 ∧ g = 1 ∧ (3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}` via `q₁^167 < K(1/24)^1656` et `rad(d) < M₀^23`, plus réduction anti-`IMP-12` `no_odd_perfect_of_effective_abc_and_tight_lock_c_strata` et filtre symbolique `descartesSpoof_lock_c_strata_tight_filter`.
- **Track C — T4 (`proofs_or_notes/scripts/sprint_03_trackC_t4_probe.py`)** : **`[CONJECTURE / NON PROUVÉ]`** (livrable partiel — script de sonde écrit sur disque avec 2 bugs réfutés ci-dessus, mais **`proofs_or_notes/track_b/sprint_03_trackC_dag.md` non écrit** avant l'échéance des `900s`).

## 4. Gain réel par rapport au sprint précédent
- **Track A** : **0 gain Lean net** (`sprints_bloques = 1` sur **T1a**), mais intégrité totale préservée (`lake build` vert à `7 601` jobs, aucun rollback nécessaire).
- **Track B (T3)** : **gain stratégique majeur** — un second DAG complet, vérifié et benchmarké Lean (`LockCStrataTight.lean`, incluant une percée de finitude sans `(R, S, M, M₂)` sur `ω(d) = 2 ∧ g = 1`) s'ajoute au DAG **T2** (`B = 10^17`) déjà prêt au Sprint 02, avec `4` fausses pistes éliminées avant formalisation.
- **Track C (T4)** : **gain partiel** — contrairement au Sprint 02 (0 fichier), Track C a persisté un script SymPy structuré (`481` lignes) et identifié `2` bugs de spécification (`p % 24 = 17` et `Real.log 13` à `p = 5`), mais n'a pas encore livré la fiche DAG Markdown.

## 5. Prochaines priorités (`state/backlog.md`)
- **Track A (Sprint 04)** : **Dernier sprint avant rotation sur `T1a` (`OmegaSixBase.lean` — Bloc B.2, Régimes 1–3)** : exiger un livrable incrémental découpé (Régime 1 seul d'abord, puis Régime 2, puis Régime 3, avec `lake build` dès le premier régime compilé) afin d'éviter `sprints_bloques = 2`. En cas de blocage de T1a, basculer immédiatement sur **T3 (`LockCStrataTight.lean`)** (indépendant de T1b) ou **T2 (`OmegaSixLowerBoundTight.lean` Blocs 0–3)**.
- **Track B (Sprint 04)** : achever **T4 (`LockBTightBounds.lean`)** à partir de `sprint_03_trackC_t4_probe.py` (réduire `p_limit` sur `r = 3` pour exécution `< 5s`, corriger les 2 bugs `p % 24 = 17` / `log 5`, livrer `proofs_or_notes/track_b/sprint_04_trackB_dag.md` + sondes Lean).
- **Track C (Sprint 04)** : attaquer **T5 (`EvenExponentsTight.lean` — Axe 3, anti-`IMP-07`)** ou **T6 (`RadicalRegimeTight.lean` — Axe 4, anti-`IMP-08`)** en écrivant la fiche DAG dès mi-sprint.
