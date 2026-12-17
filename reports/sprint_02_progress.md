# Rapport d'avancement — Sprint 02 (Cycle 28)

- **Horodatage** : `2026-12-17T18:47:24+01:00`
- **Branche** : `exp/swarm-oddperfect-run4` (base `3ecbf4d`, diff non committé en cours de checkpoint)
- **Voies actives** : Track A (Lean `xhigh`, T1a) | Track B (Math+SymPy `xhigh`, T2) | Track C (parallèle hôte — aucun livrable écrit avant fin de budget)
- **Statut compilation Lean** : **`statut Lean=1` (VALIDÉ)** — `lake build` OK (`7 601` jobs, `0 sorry` nouveau, `0` avertissement hors les 2 conjectures ouvertes `OddPerfect.lean` / `EvenPerfect.lean`), `lake env lean strategy/Strategy/Proofs/OmegaSixBase.lean` OK (code `0`), intégrité syntaxique OK (`0` primitive interdite), `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur les 3 nouveaux théorèmes publics.

## 1. Résultats `[PROUVÉ LEAN]` (Track A)
- **`strategy/Strategy/Proofs/OmegaSixBase.lean`** (**Bloc B.0 & Bloc B.1 ajoutés et compilés**, `+1 290` lignes → `2 458` lignes au total, 100 % `ℕ`/`ℤ`, zéro `ℝ`, zéro `sorry`, zéro `instance` [`IMP-06`], déjà exporté par `public import Strategy.Proofs.OmegaSixBase` dans `strategy/Strategy/Proofs.lean`) :
  - **Bloc B.0 (Chaînes cyclotomiques 3-adiques et 5-adiques dans `{3, 5, q₃, q₄, q₅}`)** `[PROUVÉ LEAN]` :
    - **`Strategy.Proofs.cyclotomic_three_chain_contra_k6`** (`q % 3 = 1 ∧ 27 ∣ σ 1 (q ^ n.factorization q) → False`) ;
    - **`Strategy.Proofs.cyclotomic_five_chain_contra_k6`** (`q % 5 = 1 ∧ 125 ∣ σ 1 (q ^ n.factorization q) → False`) ;
    - Auxiliaires privés prouvés : `three_pairwise_coprime_gt_one_dvd_two_primes_contra_k6`, `two_pairwise_coprime_gt_one_dvd_one_prime_contra_k6`, `twentyseven_dvd_exp_of_twentyseven_dvd_sigma_k6`, `twentyfive_dvd_exp_of_twentyfive_dvd_sigma_k6`, `onetwentyfive_dvd_exp_of_onetwentyfive_dvd_sigma_k6`, `prime_dvd_phi5_mod_five_k6`, `cyclotomic_five_two_contra_k6`.
  - **Bloc B.1 (Tables exactes `@[expose] def` des `220` paires & Classification exhaustive)** `[PROUVÉ LEAN]` :
    - `6` tables publiques `@[expose] def` couvrant les `190 + 30 = 220` paires exactes : `unboundedPairsGe17K6` (`70`), `boundedPairsGe17K6` (`92`), `unboundedPairsQ13K6` (`8`), `boundedPairsQ13K6` (`10` paires `q₄ ∈ [47..89]`), `unboundedPairsQ11K6` (`20`), `boundedPairsQ11K6` (`20` paires `q₄ ∈ [101..197]`) ;
    - Vérificateurs `classifyPairCheckK6` / `classifyRangeK6` (`fuel : ℕ`, `IMP-14`) prouvés sound (`classifyPairCheckK6_of_range`, `pair_from_classifyPairCheckK6`) et déchargés par `decide` (`classifyRange_17_{1..4}`, `classifyRange_19_{1..2}`, `classifyRange_{23,29,31,37,41,13}`, `classifyRange_11_{1,2}`) ;
    - **`Strategy.Proofs.five_primes_classification_k6`** : classification complète de tout nombre parfait impair avec `n.primeFactors = {3, 5, q₃, q₄, q₅}` (`q₃ ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41]`, branche `17 ≤ q₃`, branche `q₃ = 13` forçant `v₃(n) = 2 ∨ (P.p = 5 ∧ P.α = 1)`, branche `q₃ = 11` forçant `q₄ = 13 ∨ (P.p = 5 ∧ P.α = 1 ∧ ...)`).
  - **Vérification axiomes** : `#print axioms` vérifié sur `cyclotomic_three_chain_contra_k6`, `cyclotomic_five_chain_contra_k6` et `five_primes_classification_k6` → exclusivement `[propext, Classical.choice, Quot.sound]`.
  - **Partie restante de T1a (`Bloc B.2` — Régimes 1–3 : `P.p ∈ {5, q₃, q₄}`)** : non encore formalisée dans `OmegaSixBase.lean` (reste `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` pour le Sprint 03).

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)
- **`proofs_or_notes/scripts/sprint_02_trackB_t2_audit.py`** (arithmétique exacte `int`, 0 `float`, code sortie `0`, `0.02s`) + sondes `lake env lean --stdin` sur **T2 (`OmegaSixLowerBoundTight.lean`)** :
  - **`[RÉFUTÉ + CONTRE-EXEMPLE]` — Rejet de la cible $B = 10^{18}$** :
    - `5 ≤ P.α` échoue en ligne de base : `13^5 * (15 * 74613)^2 = 4.65e17 < 10^18` et `17^5 * (15 * 40755)^2 = 5.31e17 < 10^18` ;
    - Introduit `3` cas `HARD` (`q ∈ {53, 59, 163}`), `17^3 = 4913 < 5953`, `154` friables et le témoin `σ(73^6) → 153 436 090 543` qui déclenche `(kernel) deep recursion detected` sous `norm_num` (`[BENCHMARK LEAN KO]`).
  - **`[RÉFUTÉ + CONTRE-EXEMPLE]` — 5 failles exactes corrigées dans l'ébauche Sprint 01 (`sprint_01_trackB_verify_10e17_dag.py`)** :
    1. `P.p = 5, P.α = 5` donne `5^5 * (15 * 138567)^2 = 13 500 571 984 453 125 < 10^17` (corrigé via `σ(5^5) = 2 * 3^2 * 7 * 31 → 105 ∣ n`, forçant `9 ≤ P.α`).
    2. `m ≥ 984555` échoue pour `k = 19` en `B2` (`774 345 < 984 555`) et `B3/B4` (`969 969 < 984 555`) (corrigé via `σ(19^4) = 151 * 911` avec `911 % 4 = 3`).
    3. `B2a` (`P.p = 13, 7 ∤ n`) est vacueux ; la scission `B2_17`/`B2_29` et `B4_17`/`B4_29` abaisse `k_max` de `2 105` à `1 883`.
    4. Hypothèses illicites `5 ∈ P.m ∧ 7 ∈ P.m` (ex. `v₁₁(k) = 1, P.p = 3221` donne `7.65e16 < 10^17`) corrigées via 3 lemmes `rad_ge_mul_{five,seven,thirtyfive}_*` utilisant uniquement `5 ≤ omega P.m`.
    5. Hypothèse illicite `11 ∈ P.m` pour `k = 31^2 = 961` et témoin `917 087 137` (`[BENCHMARK LEAN KO]` sous `norm_num`) éliminés : `q ∈ {37, 41, 43}` ferment directement (`≥ 2.00e17`), `q ∈ {29, 31}` via `roberts_touchard_congruence_refinement` (`3 ∤ k ⇒ 13 ∣ n`), et `q = 19` directement via `70841 * (361 * 2145)^2 ≥ 10^17`.
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]` — Cible retenue $B = 10^{17}$ (`10 ^ 17`)** : `k_max = 1 883`, `0` cas `HARD`, `0` cas `q^3`, `23` premiers `mid_q ∈ [17..109]`, `8` cas `q^2`, `95` friables `< 1 883`, plus grand témoin premier `48 037 081` ; dépendance à `6 ≤ ω(n)` (T1b) confirmée numériquement.
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]` — Sondes Lean `lake env lean --stdin`** : signatures/imports vérifiés (exit `0`), `40` témoins `≤ 30 941` via `isPrimeK6` (`decide`) + `19` témoins `45 319..48 037 081` en lemmes séparés `norm_num` (`real 3.52s`, `user 1.15s`, exit `0`), calculs `σ(q^{2e})` / `powModK6` validés (`real 4.35s`, exit `0`).

## 3. Avancées exploratoires en parallèle (Track B / Track C)
- **Track B (`proofs_or_notes/track_b/sprint_02_trackB_dag.md`, `176` lignes) — Piste T2 (`OmegaSixLowerBoundTight.lean`, $B = 10^{17}$)** : **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (DAG atomique complet en 4 blocs + décharge T1b, `~1 650` lignes Lean estimées : `m_ge_984555_of_omega_ge_six`, `alpha_one_index_ge_1136867_of_omega_ge_six`, `no_odd_perfect_below_10_pow_17_of_omega_ge_six`, puis `no_odd_perfect_below_10_pow_17`, `instGoalNoOddPerfectBelow_10_pow_17` et `descartesSpoof_tight_lower_bound_filter` dès T1b compilé).
- **Track C (`logs/lean_run_20261217_1816_sprint_02_trackC.log`)** : **`[CONJECTURE / NON PROUVÉ]` (aucun livrable écrit)** — session démarrée en parallèle mais interrompue à l'échéance des `900s` sans créer `proofs_or_notes/track_b/sprint_02_trackC_dag.md` ni script `sprint_02_trackC_*.py`. Aucun résultat Track C n'est revendiqué pour ce sprint.

## 4. Gain réel par rapport au sprint précédent
- **Track A (`OmegaSixBase.lean`)** : **`+1 290` lignes Lean compilées, validées par `lake build` (`7 601` jobs) et `#print axioms`** — les chaînes cyclotomiques 3-adiques/5-adiques (`cyclotomic_three_chain_contra_k6`, `cyclotomic_five_chain_contra_k6`) et la **classification complète des `220` paires** (`five_primes_classification_k6`, incluant les `+30` paires `q₃ ∈ {11, 13}` découvertes au Sprint 01) sont désormais `[PROUVÉ LEAN]`.
- **Track B (`T2`)** : **5 failles subtiles de l'ébauche Sprint 01 et l'impasse `B = 10^18` / `norm_num` à 9–12 chiffres ont été réfutées et corrigées avant toute écriture Lean**, livrant un DAG `B = 10^17` (`> 5 118 ×` le record actuel `19 538 715 893 697`) prêt à coder avec benchmarks Lean verts.

## 5. Prochaines priorités (`state/backlog.md`)
- **Track A (Sprint 03)** : **CONTINUER `T1a` (`OmegaSixBase.lean` — Bloc B.2)** sans modifier les `2 458` lignes déjà compilées (Blocs A + B.0 + B.1) pour formaliser les **Régimes 1–3 (`P.p ∈ {5, q₃, q₄}`)**, puis basculer sur **`T1b` (`OmegaSixComplete.lean` — Régime 4 & `kuhnel_omega_ge_six`)** dès Bloc B.2 vert.
- **Track B (Sprint 03)** : attaquer **`T3` (Verrou C `α = 1`, strate `ω(d) = 2` & `g = 1` — `LockCStrataTight.lean`)** en Python/SymPy + sondes Lean, **T2** étant déjà `[ESQUISSE COMPLÈTE]` prêt pour Track A après T1b.
- **Track C (Sprint 03)** : attaquer **`T4` (Verrou B `5 ≤ α`, `LockBTightBounds.lean`)** ou **`T5` (Axe 3 `EvenExponentsTight.lean`)** avec écriture incrémentale obligatoire dans `proofs_or_notes/track_b/sprint_03_trackC_dag.md` dès mi-sprint.
