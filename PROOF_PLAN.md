# PROOF_PLAN.md — Cahier des charges pour le Run autonome #3 (4 heures — 6 cycles)

Ce document fixe le **cahier des charges strict** d'une exécution autonome multi-agents (`agy --agent proof-planner` ou `/teamwork`) de **4 heures** (6 cycles bornés de 35 min, seuil minimal 15 min) visant à progresser vers la démonstration en **Lean `v4.37.0` + Mathlib `v4.37.0`** de l'inexistence des nombres parfaits impairs.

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

## 2. Socle acquis avant Run #3 (NE PAS REFAIRE)

- **Bibliothèque `Assumptions`** (`assumptions/Assumptions/Proofs/`, **9 théorèmes prouvés & déchargés par `instance`**) :
  - `Euler`, `Touchard`, `Sylvester` (`105 ∤ N`), `SylvesterOmega` (`ω(N) ≥ 5`), `AcquaahKonyagin` (`P₁(N)^3 < 3N`, `r^4 < N` pour `r ≠ p`), `Nielsen` (`N < 2^(4^ω(N))`), `Dickson`, `Silverman` (cond. *abc*), `HornfeckWirsing`.
- **Hypothèses externes disponibles en `Prop` / `class`** ([ExternalConjectures.lean](assumptions/Assumptions/ExternalConjectures.lean), **zéro `axiom` global**) :
  - `ABCConjectureStmt`, `EffectiveABCConjectureStmt K`, `BakerExplicitABCStmt`, `NTermABCConjectureStmt K`, `RiemannHypothesisStmt`, `GeneralizedRiemannHypothesisStmt`, `EffectiveLinnikERHStmt`.
- **Bibliothèque `Strategy`** (`strategy/Strategy/Proofs/`, **18 modules** + **9 réductions** dans [Reductions.lean](strategy/Strategy/Reductions.lean), `7 587 jobs`, 0 `sorry`) :
  - **Run #1 (11 modules)** : `CanonicalForm`, `EulerExponent`, `DrisAndIndex`, `CyclotomicAndGraph`, `RadicalAndSpoof`, `MultiComponentABC`, `NagellLjunggren` ($s = 1$ fermé + `GoalDrisTwoThirdsBound`), `LucaPomeranceUpper` (Klurman $\operatorname{rad}(n)^{14} < n^9$, vrai Luca–Pomerance $\operatorname{rad}(n)^{26} < 2^{26} n^{17}$), `SteuerwaldExtended` (Kanold 1941, McDaniel 1970, Brauer 1943 pour $q_0 \not\equiv 1 \pmod 3$), `DrisNarrowBandABC`, `IndexBounds`.
  - **Run #2 (7 nouveaux modules)** :
    - `IndexABC` (élimination de `inDeg_m`, `sigmaPowerfulExcess`, `nonGeneratorPart`, bornes *abc* / Baker) ;
    - `GrunAndMinFac` (Grün 1952, Sylvester $3 \nmid n \Rightarrow 8 \le \omega(n)$, Norton $15 / 27 \le \omega(n)$, Brauer `7/9/25 * rad(m) ≤ m`, `19305 ≤ m`, `22291 ≤ d`, **`GoalNoOddPerfectBelow 48885890625`**) ;
    - `DrisNarrowBandTight` (`p % 16 = 1`, `8 ≤ e`, `13^16 ≤ d`, `10^53 < n`, `2 rad(n)^48 < 25 n^25`, seuil `K(2/11) > 28 561`, `Baker` $n < 10^{252}(\max C\,1)^{54}$, ponts `Reductions` & `OchemRao`) ;
    - `AlphaGeFiveStructure` (demi-factorisation `s = s_A s_B`, `3 ≤ s_A`, `¬ (s ∣ p + 1)`, dichotomie cyclotomique, finitude effective de $n$ à $d \le D$) ;
    - `SmallEulerPowerBounds` (`30889 ≤ d`, **Joyau #1** `α = 1 : p < m ↔ 2 ≤ ω(d)` & `38611 ≤ d`, **Joyau #2** `q₀ ∣ d ∧ d ∣ m₀^2 σ(m₀^2) ∧ n < 10 m₀^12`, **finitude globale de $n$ à $\operatorname{rad}(d) \le R$ ou $d$ $S$-friable** sous les 4 variantes *abc*) ;
    - `AssemblyStatus` (synthèse 14 bornes, fermeture Verrou A en 5 modes, réductions anti-`IMP-12` aux 2 verrous résiduels) ;
    - `ResidualLocksTight` (pont **`BakerExplicitABC → EffectiveABC → ABC`**, famille continue $\alpha_0 a < (\alpha_0 - 2)b$, borne universelle `16 v^4 < (max K(1/24) 1)^4 p^α`, finitude de $n$ dans $m < p^\alpha$ à $s_B \le S$ seul (`5 ≤ α`) ou $s_A \le S$ seul (`9 ≤ α`), cofacteur `g = σ(q₀^(2e₀))/p`, seuil `3125 < K(1/12)`, finitude 6-uplet à `g * s ≤ M`).
- **Impasses définitivement écartées (NE PAS REJOUER — voir [PROGRESS.md](PROGRESS.md) section 3)** : `IMP-01` à **`IMP-12`** (en particulier `IMP-06` instances nommées explicitement, `IMP-07` sur `E = 2` mixte `{2, 4}`, `IMP-08` sur `LucaPomeranceRadicalStmt`, `IMP-11` marge d'audit ≥ 7 min, **`IMP-12` interdiction de `∀ B, GoalNoOddPerfectBelowStmt B` en hypothèse et de `∃ B, GoalNoOddPerfectBelowStmt B → ... → OddPerfectTarget` en conclusion**).

---

## 3. Plan calibré du Run #3 en 6 cycles (`R7` → `R12`, 35 min/cycle) + Bonus `R13`

Traiter les jalons **dans l'ordre exact ci-dessous** (vérifier [PROGRESS.md](PROGRESS.md) au début de chaque cycle pour reprendre au jalon actif et continuer tout fichier partiel) :

| Cycle cible | Jalon | Fichier Lean cible | Objectif précis & théorèmes atomiques attendus | Hypothèses autorisées |
| :---: | :--- | :--- | :--- | :--- |
| **Cycle 17** | **R7 — Zelinsky (2019) $P_k(n)$, ponts Iannucci/Goto–Ohno & Roberts (2008)** | `strategy/Strategy/Proofs/ZelinskyAndRoberts.lean` (+ export `Strategy/Proofs.lean`) | 1. **Zelinsky (2019) sur `nthLargestPrimeFactor`** (en étendant `AcquaahKonyagin` : vérifier tous les cas limites $P_1 = p$, $P_2 = p$, $\alpha = 1$ via `math-strategist`) : bornes $P_2(n)^5 < n$, $P_1(n)^2 P_2(n)^2 < n$, $P_3(n)^6 < n$, $P_k(n)^{2k-1} < n$ (avec constantes exactes vérifiées sur `ℕ`).<br>2. **Ponts vers les hypothèses calculatoires** `IannucciSecondPrimeStmt`, `IannucciThirdPrimeStmt` et `GotoOhnoLargestPrimeStmt` : minorations explicites de $n, m, d$ (en combinant Zelinsky, Acquaah–Konyagin et `DrisTwoThirdsBound`).<br>3. **Roberts (2008) & `bigOmega n`** : raffinements de congruences sur $n$ (Touchard / mod 36 / 144) + minorations inconditionnelles de `bigOmega n` (`2 * ω(n) + 1 ≤ bigOmega n`, `11 ≤ bigOmega n`, `3 ∤ n → 17 ≤ bigOmega n`, `3, 5 ∤ n → 31 ≤ bigOmega n`) + filtre anti-*spoof*. | **100 % inconditionnel (`ℕ`)** (+ hypothèses explicites `Iannucci`/`GotoOhno` uniquement sur les ponts de l'étape 2) |
| **Cycle 18** | **R8 — Verrou B résiduel (`5 ≤ α`) : 3-factorisation cyclotomique (`α = 5` & `5 ≤ α`)** | `strategy/Strategy/Proofs/LockBFactorization.lean` (+ export `Strategy/Proofs.lean`) | 1. **3-factorisation exacte pour $\alpha = 5$** : $\sigma(p^5)/2 = \frac{p+1}{2}(p^2 - p + 1)(p^2 + p + 1) = s_B s_1 s_2 y^2 z_1^2 z_2^2$ ; prouver inconditionnellement que $p^2 \pm p + 1$ ne sont jamais des carrés ($\implies 3 \le s_1, 3 \le s_2$, $\gcd(s_1, s_2) = 1$, $21 \le s_A$, $2 \le \omega(s_A)$, $7 \le s$, et $p \equiv 1 \pmod 3 \implies 21 \le s \land 2 \le \omega(s)$) ; généraliser la scission $\Phi_3 \Phi_6$ aux $\alpha \equiv 5 \pmod 6$.<br>2. **Structure fine de $(s_A, s_B, \omega(s))$ pour tout $5 \le \alpha$** : congruences mod 6 / 12 et divisibilités cyclotomiques $\Phi_c(p)$.<br>3. **Couplage *abc* sur le Verrou B** : resserrer les bornes sur `(p^α, s_A, s_B, s_1, s_2, v, rad(d))` sous `EffectiveABC` / `BakerExplicitABC` + filtre anti-*spoof*. | Inconditionnel (étapes 1–2) + `EffectiveABC` / `BakerExplicitABC` / `NTermABC` (étape 3) |
| **Cycle 19** | **R9 — Verrou C résiduel (`α = 1 ∧ p < m`) : Strate `ω(d) = 2` & régime charnière `g = 1`** | `strategy/Strategy/Proofs/LockCAlphaOneStrata.lean` (+ export `Strategy/Proofs.lean`) | 1. **1re strate `α = 1 ∧ ω(d) = 2`** : $d = q_1^{a_1} q_2^{a_2}$, positionnement $q_0 \in \{q_1, q_2\}$ (Joyau #2), classification exacte des 4 parités $s \in \{1, q_1, q_2, q_1 q_2\}$, minorations de $d, m_0, n$, et élimination de sous-cas impossibles.<br>2. **Régime charnière `α = 1 ∧ p < m ∧ g = 1`** (`p = σ(q₀^(2e₀))`, `d = σ(m₀^2)`, `q₀ ∣ σ(m₀^2)`) : obstructions inconditionnelles (`2e₀ + 1` premier, `2 ≤ ω(d)`, `¬ (q₀ ∣ s)`, `¬ (q₀ ∣ v)`) et couplage *abc* sur `(q₀, e₀, m₀, s, v)`.<br>3. **Finitude effective & bornes *abc*** sur les sous-strates capturées (`ω(d) = 2` avec `g * s ≤ M` ou `s = 1`, etc.) sous les 4 variantes *abc* + filtre anti-*spoof*. | Inconditionnel (étape 1 & début 2) + `EffectiveABC` / `BakerExplicitABC` / `NTermABC` (étapes 2–3) |
| **Cycle 20** | **R10 — Axe 3 : Extensions classiques de Kanold (1941), Brauer (1943) & Hagis–McDaniel (`e_q` & `bigOmega`)** | `strategy/Strategy/Proofs/EvenExponentsObstructions.lean` (+ export `Strategy/Proofs.lean`) | *(Respect strict `IMP-07` — NE PAS tenter `GoalGRHBoundedEvenExponentsImpossible 2` mixte `{2, 4}`)*<br>1. **Nouvelles familles uniformes / congrues interdites** : prouver 2 à 3 théorèmes classiques vérifiés anti-*spoof* par `math-strategist` (ex. **Kanold 1941** $v_q(m) = 3$ i.e. $n = p^\alpha M^6$, $v_q(m) = 5$ ou $6$, et/ou cas mixte $v_q(m) \in \{1, 2\}$ sous $3 \nmid n$).<br>2. **Renforcement de Brauer (1943)** : fermer de petits cas $q_0 \equiv 1 \pmod 3$ (ex. $q_0 = 7$, $q_0 = 13$) ou prouver le renforcement sur `bigOmega n` (`2 * ω(n) + 3 ≤ bigOmega n` hors cas Brauer résiduel $q_0 \equiv 1 \pmod 3$).<br>3. Filtre anti-*spoof* (`descartesSpoof`). | **100 % inconditionnel (`ℕ`)** |
| **Cycle 21** | **R11 — Vers $\omega(n) \ge 6$ (Kühnel 1949, volet `5 ∤ n`) & Relèvement massif de `GoalNoOddPerfectBelow`** | `strategy/Strategy/Proofs/OmegaSixAndLowerBound.lean` (+ export `Strategy/Proofs.lean`) | 1. **Volet `5 ∤ n` de Kühnel (1949)** : sachant `3 ∤ n → 8 ≤ ω(n)` (`GrunAndMinFac`), éliminer `ω(n) = 5` dans les deux branches **`3 ∣ n ∧ 5 ∤ n ∧ 7 ∤ n`** (seul quintuplet admissible `{3, 11, 13, 17, 19}` par abondance !) et **`3 ∣ n ∧ 7 ∣ n ∧ 5 ∤ n`** ($q_3 \in \{11, 13, 17\}$), pour obtenir **`¬ (5 ∣ n) → 6 ≤ omega n`** (100 % sur `ℕ`, en réutilisant l'outillage abondance/killer de `SylvesterOmega`).<br>2. **Relèvement de `GoalNoOddPerfectBelow`** bien au-delà de `48 885 890 625` (avec **`instance` nommée explicitement**, cf. `IMP-06`), en combinant `GrunAndMinFac`, `ZelinskyAndRoberts`, `EvenExponentsObstructions` et `¬ (5 ∣ n) → 6 ≤ omega n`. | **100 % inconditionnel (`ℕ`)** |
| **Cycle 22** | **R12 — Consolidation globale, Réductions v2 & Assemblage final** | `strategy/Strategy/Proofs/AssemblyStatusV2.lean` (+ `PerfectNumber/OddPerfect.lean` si voie complète) | 1. **Synthèse maîtresse v2** intégrant tous les acquis inconditionnels de Run #2 + Run #3 (Zelinsky $P_k$, Roberts, `bigOmega`, `¬ (5 ∣ n) → 6 ≤ ω(n)`, `GoalNoOddPerfectBelow` relevé, 3-factorisation Verrou B $\alpha = 5$, strate $\omega(d) = 2$ & $g = 1$ Verrou C).<br>2. **Réduction anti-`IMP-12` la plus serrée** de `OddPerfectTarget` sous `EffectiveABC` / `BakerExplicitABC` / `NTermABC` aux 2 verrous résiduels encore rétrécis + finitude globale élargie.<br>3. Si une voie complète sans `sorry` ferme les deux verrous, prouver `PerfectNumber.no_odd_perfect`. Audit complet `proof-auditor` + bilan dans `PROGRESS.md`. | Toutes `instance`s prouvées + hypothèses explicitement nommées |

### Cibles Bonus Post-R12 (`R13`, si les 6 jalons `R7`–`R12` sont bouclés avant la fin des 4 h)
- **R13a (`OmegaSixComplete.lean`)** : si budget restant ≥ 25 min, attaquer le dernier cas de **Kühnel (1949)** (`3 ∣ n ∧ 5 ∣ n ∧ 7 ∤ n → 6 ≤ ω(n)`) en exploitant `Touchard` + chaînes cyclotomiques afin de prouver **`6 ≤ omega n`** inconditionnellement (commencer par le bloc $q_3 \ge 17$ ou $p = 5$ si un découpage en 2 passes est nécessaire).
- **R13b (extension `LockCAlphaOneStrata.lean` ou `RadicalTight.lean`)** : raffiner les exposants de radical dans $p^\alpha < m$ et $\alpha \ge 5$, ou resserrer la strate `ω(d) = 2` sous *abc* effectif.

---

## 4. Règles strictes d'exécution par cycle (35 minutes)

1. **Lecture obligatoire en début de cycle** : lire `PROOF_PLAN.md`, `PROGRESS.md` et `AGENTS.md`. Ne jamais rejouer une impasse (`IMP-01` à `IMP-12`).
2. **Orchestration rigoureuse & marge d'audit (`IMP-11`)** :
   - **`math-strategist`** : DAG de lemmes atomiques, vérification des cas limites (`P₁ = p`, `P₂ = p`, `α = 5`, `n = 0`, `ℕ` vs `ℤ`), et **filtre anti-*spoof*** sur `descartesSpoof`.
   - **`lean-prover`** : écriture modulaire par blocs de **300–800 lignes**, compilation ciblée (`lake build <Module>` / `lake env lean <fichier>`) après chaque bloc.
   - **`proof-auditor`** : lancer l'audit **avec ≥ 7 min de marge avant la fin du cycle** (`lake build`, `lake env lean -DwarningAsError=true`, `grep` primitives interdites, `#print axioms`, **contrôle anti-`IMP-12`**, fidélité sémantique, test aval multi-modules). Ne jamais entamer un nouveau gros bloc à moins de 12 min du timeout !
3. **Architecture Lake inviolable** :
   - Système `module` Lean `v4.37.0`, zéro `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, zéro avertissement.
   - `Assumptions` ne doit **jamais** importer `Strategy`.
   - Nommer explicitement toute nouvelle `instance` paramétrée par un littéral (`IMP-06`, ex. `instGoalNoOddPerfectBelow_...`).
   - Ne jamais modifier `lakefile.toml`, `lean-toolchain`, `AGENTS.md`, `ExternalConjectures.lean`, ni affaiblir aucun `...Stmt` existant.
4. **Checkpoint disque obligatoire** : mettre à jour `PROGRESS.md` avant la fin du cycle et laisser l'arbre 100 % compilant pour le commit automatique du script hôte (`scripts/run_autonomous_teamwork.sh`).
