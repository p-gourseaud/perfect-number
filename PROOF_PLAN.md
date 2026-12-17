# PROOF_PLAN.md — Cahier des charges pour le Run autonome #2 (4 heures — 6 cycles)

Ce document fixe le **cahier des charges strict** d'une exécution autonome multi-agents (`agy --agent proof-planner` ou `/teamwork`) de **4 heures** (6 cycles bornés de 35 min, seuil minimal 10 min) visant à progresser vers la démonstration en **Lean `v4.37.0` + Mathlib `v4.37.0`** de l'inexistence des nombres parfaits impairs.

---

## 1. Théorème cible exact et critères de complétion

### Énoncé cible (non modifiable)
Dans [PerfectNumber/OddPerfect.lean](PerfectNumber/OddPerfect.lean) :
```lean
theorem no_odd_perfect (n : ℕ) (hodd : Odd n) : ¬ Nat.Perfect n
```

### Critères de succès global (arrêt anticipé avant 4 h)
La mission est considérée **terminée** dès que **toutes** les conditions suivantes sont réunies simultanément :
1. `PerfectNumber/OddPerfect.lean` ne contient plus aucun `sorry`.
2. `lake build` se termine avec le code de retour `0` et **zéro avertissement inattendu** (seul le `sorry` de `PerfectNumber/EvenPerfect.lean` reste toléré).
3. `grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/` ne remonte aucun `sorry` (hors `EvenPerfect.lean`) ni aucune primitive interdite dans le code.
4. `#print axioms PerfectNumber.no_odd_perfect` renvoie exclusivement un sous-ensemble de `[propext, Classical.choice, Quot.sound]`.
5. Aucune signature cible (`no_odd_perfect`, `infinite_even_perfect`, ni aucun `...Stmt` dans `assumptions/` ou `strategy/`) n'a été affaiblie ou altérée.

---

## 2. Socle acquis avant Run #2 (NE PAS REFAIRE)

- **Bibliothèque `Assumptions`** (`assumptions/Assumptions/Proofs/`, **9 théorèmes prouvés & déchargés par `instance`**) :
  - `Euler`, `Touchard`, `Sylvester` (`105 ∤ N`), `SylvesterOmega` (`ω(N) ≥ 5`), `AcquaahKonyagin` (`P₁(N)^3 < 3N`), `Nielsen` (`N < 2^(4^ω(N))`), `Dickson`, `Silverman` (cond. *abc*), `HornfeckWirsing`.
- **Hypothèses externes disponibles en `Prop` / `class`** ([ExternalConjectures.lean](assumptions/Assumptions/ExternalConjectures.lean), **zéro `axiom` global**) :
  - `ABCConjectureStmt`, `EffectiveABCConjectureStmt K`, `BakerExplicitABCStmt`, `NTermABCConjectureStmt K`, `RiemannHypothesisStmt`, `GeneralizedRiemannHypothesisStmt`, `EffectiveLinnikERHStmt`.
- **Bibliothèque `Strategy`** (`strategy/Strategy/Proofs/`, **11 modules** + **9 réductions** dans [Reductions.lean](strategy/Strategy/Reductions.lean)) :
  - `CanonicalForm`, `EulerExponent`, `DrisAndIndex`, `CyclotomicAndGraph`, `RadicalAndSpoof`, `MultiComponentABC`, `NagellLjunggren` ($s = 1$ fermé + `GoalDrisTwoThirdsBound` + `sq_sigma_three_pow_even_iff`), `LucaPomeranceUpper` (Klurman 2016 $\operatorname{rad}(n)^{14} < n^9$, vrai Luca–Pomerance 2010 $\operatorname{rad}(n)^{26} < 2^{26} n^{17}$, `GoalNoOddPerfectBelow 538319925`), `SteuerwaldExtended` (Kanold 1941, McDaniel 1970, Brauer 1943 pour $q_0 \not\equiv 1 \pmod 3$), `DrisNarrowBandABC` (caractérisation rigide $m < p$ + finitude effective sous *abc* de $\{n \mid m < p\}$), `IndexBounds` (Chen–Chen 2012, `15 ≤ d`, `6435 ≤ m`, `α = 1 → 7431 ≤ d`, $(\prod_{r \mid m} r^{\operatorname{inDeg}_m(r)}) \mid d$).
- **Impasses définitivement écartées (NE PAS REJOUER — voir [PROGRESS.md](PROGRESS.md) section 3)** : `IMP-01` à `IMP-11` (en particulier `IMP-07` sur `GoalGRHBoundedEvenExponentsImpossible 2`, `IMP-08` sur `LucaPomeranceRadicalStmt`, `IMP-11` sur `53599 ≤ d` et la branche explosive Brauer `q₀ % 3 = 1`).

---

## 3. Plan calibré du Run #2 en 6 cycles (R1 → R6, 35 min/cycle)

Traiter les jalons **dans l'ordre exact ci-dessous** (vérifier [PROGRESS.md](PROGRESS.md) au début de chaque cycle pour reprendre au jalon actif et continuer tout fichier partiel) :

| Cycle cible | Jalon | Fichier Lean cible | Objectif précis & théorèmes atomiques attendus | Hypothèses autorisées |
| :---: | :--- | :--- | :--- | :--- |
| **Cycle 9** | **R1 — Couplage Axe 5.1 (`IndexBounds` + `MultiComponentABC`)** | `strategy/Strategy/Proofs/IndexABC.lean` (+ export `Strategy/Proofs.lean`) | 1. Prouver `(∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣ σ 1 (P.m ^ 2)` (`= P.p ^ P.α * P.index`, et `∣ P.p * P.index` pour `α = 1`).<br>2. Injecter dans `global_multicomponent_abc_bound` pour **éliminer complètement `primeFactorInDegreeFromM`** et borner `m ^ 2 * rad(m)` en fonction directe de `(rad(m), φ(rad(m)), P.p ^ P.α, P.index)` et `K ε ^ ω(m)`.<br>3. Variante sous `BakerExplicitABCStmt` (optimisation de `ε`) + filtre anti-*spoof* (`descartesSpoof`). | Inconditionnel (étape 1) + `EffectiveABC` / `BakerExplicitABC` (étapes 2–3) |
| **Cycle 10** | **R2 — Renforcements élémentaires (Grün 1952 & Sylvester $3 \nmid N$)** | `strategy/Strategy/Proofs/GrunAndMinFac.lean` (+ export `Strategy/Proofs.lean`) | 1. **Grün (1952)** : `3 * n.minFac < 2 * omega n + 6` (100 % sur `ℕ`, sans `ℝ`).<br>2. **Sylvester (1888) / Norton (1960)** : `¬ (3 ∣ n) → 8 ≤ omega n` (et bonus `¬ (3 ∣ n) ∧ ¬ (5 ∣ n) → 11 ≤ omega n` si direct).<br>3. Rehausser `GoalNoOddPerfectBelow` au-delà de `538 319 925` en combinant `m_ge_6435`, `alpha_one_index_ge_7431`, `fifteen_le_index` et `eight_le_omega_of_not_three_dvd`. | **100 % inconditionnel** (zéro conjecture externe) |
| **Cycle 11** | **R3 — Bande étroite de Dris (`m < p`) : nouvelles obstructions & bornes fortes** | Extension de `strategy/Strategy/Proofs/DrisNarrowBandABC.lean` (ou `DrisNarrowBandTight.lean`) | 1. Exploiter `σ 1 (r ^ (2 * e_r)) = q ^ c_r` (`Odd c_r`, `4 ≤ ω(v)` pair, `q ≥ 7`, `2e + 1` premier) de `dris_narrow_band_characterization` : obstructions modulaires/cyclotomiques sur `r = 3`, `q`, `e` et `ω(v)` (inconditionnel).<br>2. Sous `BakerExplicitABCStmt` et/ou `NTermABCConjectureStmt`, raffiner la borne effective sur `q ^ (2 * e)` et `n` dans le régime `m < p`.<br>3. Vérifier le pont vers `no_odd_perfect_alpha_one_of_narrow_band_bound`. | Inconditionnel (étape 1) + `EffectiveABC` / `BakerExplicitABC` / `NTermABC` (étapes 2–3) |
| **Cycle 12** | **R4 — Front D1 : Verrou B (`α ≥ 5, s ≠ 1`) sous *abc* / ERH** | `strategy/Strategy/Proofs/AlphaGeFiveStructure.lean` (+ export `Strategy/Proofs.lean`) | 1. Caractérisation inconditionnelle de `s` pour `5 ≤ P.α` : `s ∣ P.m`, `s ∣ P.index`, `Squarefree s`, `3 ≤ s`, tout `q ∈ s.primeFactors` divise un `Φ_c(P.p)` (`c ∣ P.α + 1`, `3 ≤ c`) et `q % c = 1 ∨ q ∣ c`.<br>2. Couplage avec `abc_lower_bound_on_s_pow_seven`, `IndexABC.lean` et `EffectiveLinnikERHStmt` / `EffectiveABCConjectureStmt` : finitude effective à `s` ou `ω(s)` borné, bornes sur `P.α` en fonction de `s` + filtre anti-*spoof*. | Inconditionnel (étape 1) + `EffectiveABC` / `BakerExplicitABC` / `EffectiveLinnikERH` (étape 2) |
| **Cycle 13** | **R5 — Front D2 : Régime `p ^ α < m` (Verrou C) & couplage global** | `strategy/Strategy/Proofs/SmallEulerPowerBounds.lean` (+ export `Strategy/Proofs.lean`) | 1. Exploiter `15 * P.p ^ P.α < 2 * P.m ^ 2`, `4n < 5d^3`, `7431 ≤ d` ($\alpha = 1$), `klurman_odd_perfect_radical_bound` ($\operatorname{rad}(n)^{14} < n^9$) et `IndexABC.lean`.<br>2. Prouver des obstructions sur des sous-familles concrètes du régime `p ^ α < m` (bornes sur `d / m`, `v / u`, `m / rad(m)`, ou finitude conditionnelle sous *abc* / `NTermABC` / `EffectiveLinnikERH`), validées par filtre anti-*spoof*. | Inconditionnel + hypothèses externes explicites |
| **Cycle 14** | **R6 — Synthèse, Réductions & Assemblage final** | `strategy/Strategy/Proofs/AssemblyStatus.lean` (+ `PerfectNumber/OddPerfect.lean` si voie complète) | 1. Instancier et relier **toutes** les réductions de [Reductions.lean](strategy/Strategy/Reductions.lean) aux `instance`s prouvées (`no_odd_perfect_alpha_one_of_narrow_band_bound` + `dris_narrow_band_effective_abc_bound`, réduction minimale de `OddPerfectTarget` sous *abc* effectif aux seuls verrous restants).<br>2. Si une voie complète sans `sorry` est déchargée, prouver `PerfectNumber.no_odd_perfect` dans `PerfectNumber/OddPerfect.lean`.<br>3. Audit final `proof-auditor` complet + bilan clair dans `PROGRESS.md`. | Toutes `instance`s prouvées + hypothèses explicitement nommées |

---

## 4. Règles strictes d'exécution par cycle (35 minutes)

1. **Lecture obligatoire en début de cycle** : lire `PROOF_PLAN.md`, `PROGRESS.md` et `AGENTS.md`. Ne jamais rejouer une impasse (`IMP-01` à `IMP-11`).
2. **Orchestration rigoureuse & marge d'audit (`IMP-11`)** :
   - **`math-strategist`** : DAG de lemmes atomiques, cas limites (`n = 0`, `c = 0`, `ℕ` vs `ℤ`), et **filtre anti-*spoof*** sur `descartesSpoof`.
   - **`lean-prover`** : écriture modulaire par blocs de **300–800 lignes**, compilation ciblée (`lake build <Module>` / `lake env lean <fichier>`) après chaque bloc.
   - **`proof-auditor`** : lancer l'audit **avec ≥ 7 min de marge avant la fin du cycle** (`lake build`, `lake env lean -DwarningAsError=true`, `grep` primitives interdites, `#print axioms`, fidélité sémantique). Ne jamais entamer un nouveau gros bloc à moins de 12 min du timeout !
3. **Architecture Lake inviolable** :
   - Système `module` Lean `v4.37.0`, zéro `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, zéro avertissement.
   - `Assumptions` ne doit **jamais** importer `Strategy`.
   - Ne jamais modifier `lakefile.toml`, `lean-toolchain`, `AGENTS.md`, `ExternalConjectures.lean`, ni affaiblir aucun `...Stmt` existant.
4. **Checkpoint disque obligatoire** : mettre à jour `PROGRESS.md` avant la fin du cycle et laisser l'arbre 100 % compilant pour le commit automatique du script hôte (`scripts/run_autonomous_teamwork.sh`).
