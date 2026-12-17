# PROOF_PLAN.md — Cahier des charges pour les sessions autonomes (7 h max)

Ce document fixe le **cahier des charges strict** d'une exécution autonome multi-agents (`agy` + `proof-planner` ou `/teamwork`) visant la démonstration en **Lean `v4.37.0` + Mathlib `v4.37.0`** de l'inexistence des nombres parfaits impairs.

---

## 1. Théorème cible exact et critères de complétion

### Énoncé cible (non modifiable)
Dans [PerfectNumber/OddPerfect.lean](PerfectNumber/OddPerfect.lean) :
```lean
theorem no_odd_perfect (n : ℕ) (hodd : Odd n) : ¬ Nat.Perfect n
```

### Critères de succès global (arrêt anticipé avant 7 h)
La mission est considérée **terminée** dès que **toutes** les conditions suivantes sont réunies simultanément :
1. `PerfectNumber/OddPerfect.lean` ne contient plus aucun `sorry`.
2. `lake build` se termine avec le code de retour `0` et **zéro avertissement inattendu** (seul le `sorry` de `PerfectNumber/EvenPerfect.lean` reste toléré).
3. `grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/` ne remonte aucun `sorry` (hors `EvenPerfect.lean`) ni aucune primitive interdite dans le code.
4. `#print axioms PerfectNumber.no_odd_perfect` renvoie exclusivement un sous-ensemble de `[propext, Classical.choice, Quot.sound]`.
5. Aucune signature cible (`no_odd_perfect`, `infinite_even_perfect`, ni aucun `...Stmt` dans `assumptions/` ou `strategy/`) n'a été affaiblie ou altérée.

---

## 2. État de départ acquis après les Cycles 1–8 (NE PAS REFAIRE)

Socle entièrement prouvé, compilé (`lake build` vert à **7 573 jobs**) et vérifié par `#print axioms` (`[propext, Classical.choice, Quot.sound]`) :

- **Bibliothèque `Assumptions`** (`assumptions/Assumptions/Proofs/`, **9 théorèmes déchargés par `instance`**) :
  - `Euler.lean` (`AssumeEulerOddPerfect`), `Touchard.lean` (`AssumeTouchardCongruence`), `Sylvester.lean` (`AssumeSylvesterNotDvd105`), `SylvesterOmega.lean` (`AssumeSylvesterOmegaGeFive`), `AcquaahKonyagin.lean` (`AssumeAcquaahKonyaginUpperBound`), `Nielsen.lean` (`AssumeNielsenUpperBound`), `Dickson.lean` (`AssumeDicksonFinite`), `Silverman.lean` (`AssumeSilvermanNonWieferichOfABC`), `HornfeckWirsing.lean` (`AssumeHornfeckWirsingDensity`).
- **Bibliothèque `Strategy`** (`strategy/Strategy/Proofs/`, **11 modules** + `Reductions.lean`) :
  - `CanonicalForm.lean`, `EulerExponent.lean`, `DrisAndIndex.lean`, `CyclotomicAndGraph.lean`, `RadicalAndSpoof.lean`, `MultiComponentABC.lean`, `NagellLjunggren.lean` ($s = 1$ fermé + `GoalDrisTwoThirdsBound` + `sq_sigma_three_pow_even_iff`), `LucaPomeranceUpper.lean` (Klurman 2016 $\operatorname{rad}(n)^{14} < n^9$, vrai Luca–Pomerance 2010 $\operatorname{rad}(n)^{26} < 2^{26} n^{17}$, `GoalNoOddPerfectBelow 538319925`), `SteuerwaldExtended.lean` (Kanold 1941, McDaniel 1970, Brauer 1943 pour tout $q_0 \not\equiv 1 \pmod 3$), `DrisNarrowBandABC.lean` (caractérisation rigide $m < p$ + finitude effective sous *abc* de $\{n \mid m < p\}$), `IndexBounds.lean` (Chen–Chen 2012, `15 ≤ d`, `6435 ≤ m`, `α = 1 → 7431 ≤ d`, $(\prod_{r \mid m} r^{\operatorname{inDeg}_m(r)}) \mid d$).
- **Impasses définitivement écartées (NE PAS REJOUER — voir [PROGRESS.md](PROGRESS.md) section 3)** :
  - `IMP-07` : `GoalGRHBoundedEvenExponentsImpossible 2` (mixte $\{2, 4\}$) est un problème ouvert.
  - `IMP-08` : `LucaPomeranceRadicalStmt` (`8 * n < rad(n)^3`) inverse le vrai théorème de 2010 et est ouvert.
  - `IMP-11` : ne pas tenter `53599 ≤ P.index` ni la branche explosive Brauer `q₀ % 3 = 1` en fin de cycle.

---

## 3. File de jalons et axes de recherche prioritaires (Cycles 9+)

Consulter [PROGRESS.md](PROGRESS.md) au début de chaque cycle pour reprendre exactement au jalon actif :

| Priorité | Axe / Jalon | Fichier Lean cible | Énoncé / objectif | Niveau |
| :---: | :--- | :--- | :--- | :---: |
| **P1 (D0a)** | **Couplage Axe 5.1 (`IndexBounds` + `MultiComponentABC`)** | `strategy/Strategy/Proofs/IndexABC.lean` (ou extension `MultiComponentABC.lean`) | Prouver $(\prod_{r \mid n} r^{\operatorname{inDeg}_m(r)}) \mid p^\alpha d$ (et $\mid p d$ pour $\alpha = 1$), puis éliminer $\operatorname{inDeg}_m$ dans `global_multicomponent_abc_bound` pour obtenir des bornes *abc* multi-composantes explicites en $(d, p^\alpha, \operatorname{rad}(m))$ | 🔧 Niveau 1 |
| **P2 (D0b)** | **Classiques élémentaires de renforcement** | `assumptions/Assumptions/Proofs/` ou `strategy/Strategy/Proofs/` | **Grün (1952)** ($3 P_{\min}(N) < 2\omega(N) + 6$), **Sylvester étendu** ($3 \nmid N \implies 8 \le \omega(N)$), raffinements sur `P.index` / `GoalNoOddPerfectBelow` | 🔧 Niveau 1 |
| **P3 (D2a)** | **Bande étroite de Dris (`m < p` : finitude → impossibilité)** | `strategy/Strategy/Proofs/DrisNarrowBandABC.lean` | Exploiter `σ(r^(2 e_r)) = q^c` pour tout $r \mid v$ (équations de Nagell–Ljunggren couplées + *abc* / formes linéaires en logarithmes) vers `GoalAlphaOneDrisNarrowBandImpossible` | 🔬 Niveau 2 |
| **P4 (D1)** | **Axe 5.1 + variantes fortes d'*abc* / ERH (Chebotarev effectif)** | `strategy/Strategy/MultiComponentABCTrack.lean` + `Proofs/` | Explorer le contrôle de $s$ (**Verrou B**, $\alpha \ge 5, s \neq 1$) et des degrés entrants de $G(N)$ sous *abc* renforcé (`SharpHigherABC` / *n*-termes) et/ou Chebotarev effectif sous ERH (si ajoutés en `Prop`/typeclass dans `ExternalConjectures.lean`) | 🔬 Niveau 2 |
| **P5 (D2b)** | **Régime `p ^ α < m` (Verrou C)** | `strategy/Strategy/Proofs/` | Exploiter `15 * P.p ^ P.α < 2 * P.m ^ 2`, `4n < 5d^3`, `7431 ≤ d` ($\alpha = 1$) et Klurman ($\operatorname{rad}(n)^{14} < n^9$) vers `GoalNoOddPerfectSmallEulerPower` | 🔬 Niveau 2 |
| **P6 (E)** | **Assemblage final** | `PerfectNumber/OddPerfect.lean` | Prouver `no_odd_perfect` sans `sorry` dès qu'une voie complète de [Reductions.lean](strategy/Strategy/Reductions.lean) est déchargée | 🏁 Final |

---

## 4. Règles strictes d'exécution par cycle (35 minutes)

1. **Lecture obligatoire en début de cycle** : lire `PROOF_PLAN.md`, `PROGRESS.md` et `AGENTS.md`. Ne jamais rejouer une impasse de la section 3 de `PROGRESS.md` (`IMP-01` à `IMP-11`).
2. **Séparation exploration / formalisation / audit** :
   - **`math-strategist`** : DAG de lemmes atomiques, vérification des cas limites (`n = 0`, `c = 0`, `ℕ` vs `ℤ`) et **test anti-*spoof*** systématique sur `descartesSpoof`.
   - **`lean-prover`** : formalisation pas à pas + compilation ciblée (`lake build <Module>` / `lake env lean <fichier>`) après chaque édition.
   - **`proof-auditor`** : `lake build`, `lake env lean -DwarningAsError=true`, `grep` primitives interdites, `#print axioms` et fidélité sémantique (en gardant ≥ 7 min de marge avant le timeout).
3. **Architecture Lake inviolable** :
   - Système `module` Lean `v4.37.0`, zéro `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, zéro avertissement.
   - `Assumptions` ne doit **jamais** importer `Strategy` (DAG strict : `Assumptions` → `Strategy` → `PerfectNumber`).
   - Ne jamais modifier `lakefile.toml`, `lean-toolchain`, `AGENTS.md`, ni affaiblir un `...Stmt` existant.
4. **Checkpoint disque obligatoire** : mettre à jour `PROGRESS.md` dès qu'un bloc significatif compile, et laisser l'arbre 100 % vert pour le commit automatique du script hôte (`scripts/run_autonomous_teamwork.sh`).
