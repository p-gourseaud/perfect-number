# Rapport d'avancement — Sprint 15 (Cycle 41)

- **Horodatage** : `2026-12-18T01:56:00+01:00`
- **Branche** : `exp/swarm-oddperfect-run6` (base `a56638b`)
- **Voies actives** : Track A (Lean `xhigh`, **T8 — `LockCOmegaTwoDeep.lean` Passe 2**) | Track B (Math+SymPy `xhigh`, **T9 — `LockCOmegaGeThreeDeep.lean` DAG + falsification**)
- **Statut compilation Lean** : **`lake build` (`7 619` jobs, `exit 0`, `0` `sorry` nouveau — uniquement `PerfectNumber/OddPerfect.lean:16` et `PerfectNumber/EvenPerfect.lean:70`, `lake env lean -DwarningAsError=true` `exit 0` sur 5/5 fichiers vérifiés par Track A, `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur 11/11 théorèmes publics)**. *(Note factuelle sur `statut Lean=1` remonté par l'orchestrateur de fin de sprint : `lake build` complet compile avec `exit 0` ; seule l'option `--wfail` échoue sur les 2 `sorry` ouverts autorisés, et Track B s'est interrompu après l'écriture du DAG `sprint_15_trackB_dag.md` avant la génération du script optionnel `sprint_15_trackB_t9_lean_probes.py`.)*

## 1. Résultats `[PROUVÉ LEAN]` (Track A)
- **T8 COMPLET (Passe 2 — Blocs 3 + 4 achevés) — Verrou C profond `α = 1 ∧ ω(d) = 2` (`strategy/Strategy/Proofs/LockCOmegaTwoDeep.lean`, `2 217` lignes au total dont `+705` lignes nettes en Passe 2, `@[expose] def IsLockCOmegaTwoSurvivorS1S2` + `11` théorèmes publics, `0` `instance` [`IMP-06`], `0` `sorry`, déjà exporté dans `strategy/Strategy/Proofs.lean`, verdict `proof-auditor` Contrôles 1–5 = `PASS`) — `[PROUVÉ LEAN]`** :
  - **Passe 1 préservée (lignes `57–1524`, `Thm 1–5`)** : `factorization_sigma_prime_pow_eq_of_mod_one`, `alpha_one_omega_two_generator_collapse`, `alpha_one_omega_two_kill_s3_s4`, `alpha_one_omega_two_survivor_s1_structure`, `alpha_one_omega_two_survivor_s2_structure`.
  - **Bloc 3 (lignes `1525–2008`, *abc* `ε = 1/24` & dichotomie `rad(d) < M₀^9`)** :
    - Auxiliaires privés `three_lt_K_one_twentyfourth_lc2` (`3 < K(1/24)` via `3 + 125 = 128`, anti-`IMP-04` `3^5 < 2^8`, `3^4*5 < 2^9`, `5^3 < 2^7`) et `two_mul_add_one_le_seven_mul_pow_two_lc2` ;
    - **`@[expose] def Strategy.Proofs.IsLockCOmegaTwoSurvivorS1S2`** (encapsulant les deux seuls survivants `P.s = 1 ∧ g = 1 ∧ e₀ ∈ {1, 2}` avec dépliage `rfl` aval vérifié) ;
    - **`Strategy.Proofs.nagell_ljunggren_sigma_abc_bound`** (`Thm 6` — Branches 1 `q₀ = q₁` & 2a `c₁ ≥ 3` à `ε = 1/24` : `(q^(2e+1))^2 < K(1/24)^27 ∧ q*r < K(1/24)^9`) ;
    - **`Strategy.Proofs.omega_two_branch2b_ge_three_abc_bound`** (`Thm 7` — Branche 2b unifiée couvrant simultanément `g = 1` et `1 < g` pour `3 ≤ e₀` : `q₀^18 < K(1/24)^24 * 7^25` et `∀ M₀, K(1/24) < M₀ → radical P.index < M₀^9`) ;
    - **`Strategy.Proofs.alpha_one_omega_two_radical_bound_or_s1_s2`** (`Thm 8` — dichotomie globale `radical P.index < M₀^9 ∨ IsLockCOmegaTwoSurvivorS1S2 P`).
  - **Bloc 4 (lignes `2010–2215`, finitude 4-variantes, réduction anti-`IMP-12` & anti-*spoof*)** :
    - **`Strategy.Proofs.alpha_one_omega_two_non_s1_s2_finite_of_abc`** (`Thm 9` — borne effective + finitude sous `EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC` de toute la strate `ω(d) = 2` hors `{S1, S2}` et de tout `1 < g`, sans borne `Q₁, Q, R, S, M`) ;
    - **`Strategy.Proofs.no_odd_perfect_of_effective_abc_and_lock_c_omega2_deep`** (`Thm 10` — réduction anti-`IMP-12` à unique `GoalNoOddPerfectBelowStmt B` réduisant toute la strate `ω(d) = 2` aux deux survivants hyper-rigides `hResC_omega2_s1` et `hResC_omega2_s2`) ;
    - **`Strategy.Proofs.descartesSpoof_lock_c_omega_two_deep_filter`** (`Thm 11` — certification `100 %` symbolique `IMP-04` sur `198585576189`, `omega 819 = 3`, `¬ Prime 22021`, `v₃(σ(13²)) = 1`, `71² < 5157 < 72²`).
  - **Vérifications indépendantes (Gate 1 + Gate 2 `proof-auditor` + re-vérification consolidation)** : `lake build` (`7 619` jobs, `exit 0`), `lake env lean -DwarningAsError=true` (`exit 0` sur 5/5 fichiers), `grep` (`0` primitive interdite hors les 2 conjectures ouvertes, cloisonnement Lake respecté), `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur **11/11** théorèmes publics, dépliage `rfl` de `IsLockCOmegaTwoSurvivorS1S2` et `inferInstance` multi-modules sans collision.

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)
- **Track A (`T8`) — `[VÉRIFIÉ NUMÉRIQUEMENT]`** : re-exécution exacte de `proofs_or_notes/scripts/sprint_12_trackB_t8_verify.py` (`exit 0`, arithmétique exacte `int`/`Fraction`/`sympy`, zéro `float`, zéro échec) confirmant `3 + 125 = 128` (`3 < K(1/24)`), 665 coprimalités et 382 bornes `v` sur Branche 2b Modèle 1, couplage `R = M₀^9`.
- **Track B (`T9`) — `[VÉRIFIÉ NUMÉRIQUEMENT]`** : campagne exacte `proofs_or_notes/scripts/sprint_15_trackB_t9_falsify.py` (`937` l., `PYTHONDONTWRITEBYTECODE=1 python3 -B` → **`exit 0` en `0.70 s`**, arithmétique `int`/`Fraction`/`sympy`, zéro `float`), complétée par la ré-exécution de `sprint_13_trackB_t9_{verify,probe}.py` (`exit 0` en `3.95 s`), validant :
  - Balayage exhaustif `m₀ < 100 000` (général & `e₀ = 2`) et `m₀ < 150 000` (`e₀ = 1`) : **`3315 ≤ m₀`**, **`e₀ = 1 → 49725 ≤ m₀`**, **`e₀ = 2 → 9945 ≤ m₀`**, et `5 ≤ α ∧ p^α < m → 1575289 ≤ P.index` ;
  - Élimination cyclotomique des 6 triples `< 345` (`3 ≤ ω(d) → 345 ≤ rad(d)`, tuant `{3, 7, 13} = 273` de `descartesSpoof`), décomposition LTE `g = g_ram * g_unram` par coupe `q₀ % r = 1` sur `3 000` paires, rigidité `g ∈ {3, 5}`, enveloppes *abc* `R₀'`, `rad(d) < 9^21 * M₀^17`, Nagell–Ljunggren `ε = 1/24` et matrice PASS/ÉCHEC complète sur `descartesSpoof`.
- **Track B (`T9`) — `7` pièges falsifiés avant formalisation (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
  1. `45045 ≤ m₀` pour `e₀ = 1` via `15 * 3003` : **réfuté** (`45045 = 3²·5·7·11·13`, `105 ∣ 45045` et `45045 / rad(45045) = 3 ≠ 15`) → corrigé en **`49725 = 15 · 3315 ≤ m₀`** ;
  2. Partition LTE naïve de `g` sur `r ∣ 2e₀ + 1` : **réfuté** par `(q₀, e₀, r) = (11, 10, 7)` et `(37, 10, 7)` (`v₇(σ(q₀²⁰)) = 2 > 1 = v₇(21)`) → corrigé par la coupe exacte **`q₀ % r = 1`** ;
  3. Rigidité `g` premier au-delà de `{3, 5}` (`g = 7 → e₀ = 3 ∧ q₀ % 7 = 1`) : **réfuté** par `q₀ = 53, e₀ = 1` (`σ(53²) = 2863 = 7 · 409`, `409` premier `≡ 1 [MOD 4]`) → corrigé sous condition **`g.Prime ∧ q₀ % g = 1`** et spécialisé à `g ∈ {3, 5}` ;
  4. Absorption `(x₀ + 2d)³ ≤ x₀³ · 3^d` pour `x₀ = 3` : **réfuté** à `x₀ = 3, d = 1` (`125 > 81`) → corrigé par **`5 ≤ x₀`** ;
  5. Extension `e₀ = 2 → ¬(q₀ ∣ g + 1)` par congruences seules : **réfuté** par famille infinie de Vieta jumping (`x_{n+1} = 9 x_n - 1 - x_{n-1}`) → restreint à `e₀ = 1` et `g ∈ {3, 5, 7}` (`q₀ ≥ 11`) ;
  6. Hypothèse implicite `1 ≤ K(ε)` dans `K⁹⁶ ≤ (K⁴)²⁵` et `M₀ ∈ {1, 2, 3}` : **réfuté** → corrigé par `(3:ℝ)^25 * K(1/24)^48 * (max S 1)^25 ≤ X_S`, `9 ≤ P.α` sur `sA ≤ S`, et `9^21 * M₀^17` ;
  7. Supposer `(3, 5, 23) = 345` premier triple survivant en `ω(d) = 3` : **réfuté** (les 140 triples `< 2379` tombent jusqu'à `(3, 13, 61) = 2379`) → choix d'ingénierie Lean assumé : retenir `345 ≤ rad(d)` (`6` cas, tue `{3, 7, 13} = 273` de `descartesSpoof`) dans `T2`.

## 3. Avancées exploratoires en parallèle (Track B / Track C)
- **T8 (`LockCOmegaTwoDeep.lean`)** : promue de Passe 1 (Sprint 14) à **`[PROUVÉ LEAN]` complet (`proved`)** au Sprint 15.
- **T9 (`LockCOmegaGeThreeDeep.lean`) — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** :
  - Fiche DAG complète livrée sur disque : [`proofs_or_notes/track_b/sprint_15_trackB_dag.md`](../proofs_or_notes/track_b/sprint_15_trackB_dag.md) (`469` lignes, `4` blocs atomiques, `~1 400–1 580` lignes Lean estimées, **`1` `@[expose] def` (`IsLockCOmegaThreeCaptured`) + `8` théorèmes publics `T1–T8`**, `0 instance` [`IMP-06`], strict anti-`IMP-12`, plan 2 passes atomiques anti-`IMP-11`) :
    - **Bloc 1 (`T1–T2`)** : pont universel de Nielsen (`9^ω(v) < p^α`, `ω(n) ≤ 1 + ω(d) + ω(v)`), relèvement `1575289 ≤ P.index` (`5 ≤ α ∧ p^α < m`, ×51 sur `30889`), propagation des 6 bornes Lock B vers `hResC_alpha_ge5`, et minorations universelles `α = 1` tout `g ≥ 1` (`3315 ≤ m₀`, `10989227 ≤ P.index`, `e₀ = 1 → 49725 ≤ m₀`, `e₀ = 2 → 9945 ≤ m₀`, `3 ≤ ω(d) → 345 ≤ rad(d)`) ;
    - **Bloc 2 (`T3–T4`)** : décomposition LTE exacte `g = g_ram * g_unram` (coupe `q₀ % r = 1`), rigidité `g ∈ {3, 5}`, moteur *abc* affiné `R₀'` absorbant `s₂ ∣ q₀*g*(q₀-1)*v`, borne maître `(c, j, E₀)` et Nagell–Ljunggren *abc* `ε = 1/24` ;
    - **Bloc 3 (`IsLockCOmegaThreeCaptured`, `T5–T6`)** : enveloppe `rad(d) < 9^21 * M₀^17` sur `ω(d) = 3` capturé, fermeture paramétrique pour tout `ω(d) = k ≥ 2` dès `k + 4 ≤ 2 * e₀`, et finitude 4-variantes *abc* ;
    - **Bloc 4 (`T7–T8`)** : réduction effective anti-`IMP-12` resserrant `hResC_alpha_ge5`, `hResC_omega_ge3_g1` et `hResC_omega_ge3_g_gt1`, et filtre anti-*spoof* + contre-exemples LTE symboliques.
  - *(Point d'attention factuel : le script de sondes Lean `proofs_or_notes/scripts/sprint_15_trackB_t9_lean_probes.py` cité en §6 du DAG n'a pas encore été écrit sur disque ; les imports/signatures de `T1–T8` devront être vérifiés au démarrage de Passe 1 Track A.)*
- **Verrous demeurant `[CONJECTURE / NON PROUVÉ]`** :
  - Les 2 conjectures ouvertes du dépôt (`PerfectNumber.no_odd_perfect`, `PerfectNumber.infinite_even_perfect`) ;
  - Les 2 survivants `S1, S2` de `IsLockCOmegaTwoSurvivorS1S2` (`LockCOmegaTwoDeep.lean`) ;
  - Les strates résiduelles hors `T9` : `hResC_alpha_ge5` à `K_d < ω(d)` (ou `sB, sA, s₀, s₁, s₂ > S`), `ω(d) = 3` avec `q₀ < max(d.pf)` / `1 < g_unram` / `e₀ ∈ {1, 2}` / sous-cas `e₀ = 3, g = 1, P.s = q₁ q₂`, et `4 ≤ ω(d)` avec `2 e₀ < ω(d) + 4` ;
  - **T5** (`EvenExponentsTight.lean`, maintenue `blocked`).

## 4. Gain réel par rapport au sprint précédent
- **Track A (`[PROUVÉ LEAN]`)** : clôture complète et auditée de **T8** (`LockCOmegaTwoDeep.lean`, `2 217` l., `11` théorèmes publics + `@[expose] def IsLockCOmegaTwoSurvivorS1S2`), fermant sous *abc* (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`) **100 % de `1 < g`**, **100 % de `P.s ≠ 1`**, **100 % de `q₀ = q₁`**, **100 % de `c₁ ≥ 3`** et **100 % de `e₀ ≥ 3`** dans `α = 1 ∧ ω(d) = 2`, sans paramètre auxiliaire `Q₁, Q, R, S, M`, et réduisant tout `ω(d) = 2` à `{S1, S2}`.
- **Track B (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `7` `[RÉFUTÉ + CONTRE-EXEMPLE]`)** : déblocage total de **T9** au dernier sprint avant rotation grâce à la livraison sur disque du DAG serré (`sprint_15_trackB_dag.md`, `8` théorèmes) et de la campagne de falsification exacte (`sprint_15_trackB_t9_falsify.py`, `0.70 s`, `exit 0`), levant 7 pièges critiques avant toute écriture Lean.

## 5. Prochaines priorités (`state/backlog.md`)
- **Track A (Sprint 16)** : **T9 (`LockCOmegaGeThreeDeep.lean`) — Passe 1 (`~750` l., `100 % ℕ / ZMod` + Bloc 1)** : valider rapidement les signatures Lean du DAG (`Bloc 0` `_lc3` + `T1` pont de Nielsen + `T2` minorations `m₀`/`rad(d) ≥ 345` + `T3` LTE & rigidité `g ∈ {3, 5}`), compiler `lake build Strategy.Proofs.LockCOmegaGeThreeDeep` et exporter dans `Strategy/Proofs.lean` (`0 instance`, anti-`IMP-11`).
- **Track B (Sprint 16)** : concevoir le DAG suivant (**T10 — `AssemblyStatusV4.lean`** intégrant `LockCOmegaTwoDeep` (T8) + `LockCOmegaGeThreeDeep` (T9), ou attaque ciblée des strates résiduelles `ω(d) = 3` à `q₀ < max(d.pf)` / `1 < g_unram`, ou `Verrou B α = 5` / `S1, S2`), avec protocole DAG-first + sondes `lake env lean --stdin` obligatoires.
