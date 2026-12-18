# PROOF_PLAN.md — Cahier des charges de l'essaim haute vélocité (`OddPerfect`)

Ce document fixe le **cahier des charges strict** d'une exécution autonome en **mode essaim haute vélocité** (`./scripts/run_autonomous_teamwork.sh --preset turbo-2h`) visant à consommer efficacement ~5 h de quota Gemini 4 Neon (`xhigh`) en **2 heures** via **parallélisme contrôlé (3–4 agents actifs simultanément)** et **sprints de 15–20 minutes** (6 à 7 sprints de 18 min), avec sauvegardes, rapports d'avancement/blocage et checkpoints systématiques.

---

## 1. Théorème cible exact et critères de complétion

### Énoncé cible (non modifiable)
Dans [PerfectNumber/OddPerfect.lean](PerfectNumber/OddPerfect.lean) :
```lean
theorem no_odd_perfect (n : ℕ) (hodd : Odd n) : ¬ Nat.Perfect n
```

### Critères de succès global (arrêt anticipé)
La mission est considérée **terminée** dès que **toutes** les conditions suivantes sont réunies simultanément :
1. `PerfectNumber/OddPerfect.lean` ne contient plus aucun `sorry`.
2. `lake build` se termine avec le code `0` et **zéro avertissement inattendu** (seul le `sorry` de `PerfectNumber/EvenPerfect.lean` reste toléré).
3. `grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/` ne remonte aucun `sorry` (hors `EvenPerfect.lean`) ni aucune primitive interdite dans le code.
4. `#print axioms PerfectNumber.no_odd_perfect` renvoie exclusivement un sous-ensemble de `[propext, Classical.choice, Quot.sound]`.
5. Aucune signature cible (`no_odd_perfect`, `infinite_even_perfect`, ni aucun `...Stmt` dans `assumptions/` ou `strategy/`) n'a été affaiblie ou altérée.

---

## 2. Socle acquis à l'issue des Runs #1 → #6, Sprints 19–25 & Consolidation v6 (NE PAS REFAIRE)

- **Bibliothèque `Assumptions`** (`assumptions/Assumptions/Proofs/`, **9 théorèmes déchargés par `instance`**) :
  - `Euler`, `Touchard`, `Sylvester` (`105 ∤ N`), `SylvesterOmega` (`5 ≤ ω(N)`), `AcquaahKonyagin` (`P₁(N)^3 < 3N`), `Nielsen` (`N < 2^(4^ω(N))`), `Dickson`, `Silverman` (*abc*), `HornfeckWirsing`.
- **Hypothèses externes en `Prop` / `class`** ([ExternalConjectures.lean](assumptions/Assumptions/ExternalConjectures.lean), zéro `axiom` global) :
  - `ABCConjectureStmt`, `EffectiveABCConjectureStmt K`, `BakerExplicitABCStmt`, `NTermABCConjectureStmt K`, `FourTermABCConjectureStmt`, `JointRadicalBoundStmt`, `RiemannHypothesisStmt`, `GeneralizedRiemannHypothesisStmt`, `EffectiveLinnikERHStmt`.
- **Bibliothèque `Strategy`** (`strategy/Strategy/Proofs/`, **52 modules** + `Reductions.lean`, **`7 817 jobs`**, `100 423` lignes totales vérifiées, 0 `sorry` — point d'entrée maître **[AssemblyStatusV6.lean](strategy/Strategy/Proofs/AssemblyStatusV6.lean)**, synthèse **[ETAT_DES_LIEUX.md](ETAT_DES_LIEUX.md)** et guide **[HANDOVER.md](HANDOVER.md)**) :
  - **Run #1 (11 modules)** : `CanonicalForm`, `EulerExponent`, `DrisAndIndex`, `CyclotomicAndGraph`, `RadicalAndSpoof`, `MultiComponentABC`, `NagellLjunggren` ($s = 1$), `LucaPomeranceUpper` (Klurman $\operatorname{rad}(n)^{14} < n^9$, vrai Luca–Pomerance $\operatorname{rad}(n)^{26} < 2^{26} n^{17}$), `SteuerwaldExtended`, `DrisNarrowBandABC`, `IndexBounds`.
  - **Run #2 (7 modules)** : `IndexABC`, `GrunAndMinFac` (Grün 1952, $3 \nmid n \Rightarrow 8 \le \omega(n)$, `Below 48.88G`), `DrisNarrowBandTight`, `AlphaGeFiveStructure`, `SmallEulerPowerBounds` (Joyau #1/#2, finitude $\operatorname{rad}(d) \le R$), `AssemblyStatus`, `ResidualLocksTight` (`Baker → EffectiveABC → ABC`, finitude $s_B \le S$ / $s_A \le S$, cofacteur $g$).
  - **Run #3 (6 modules)** : `ZelinskyAndRoberts` ($P_2^5, P_1^2 P_2^2, P_3^6, P_k^{2k-1} < n$, ponts Iannucci/Goto–Ohno, Roberts, `bigOmega`), `LockBFactorization` (3-factorisation $\alpha \equiv 5 \pmod 6$, `IMP-13`), `LockCAlphaOneStrata` (strate $\omega(d) = 2$ & $g = 1$), `EvenExponentsObstructions` (**Brauer 1943 complet**, `15 * rad(m) ≤ m`, `2ω+3 ≤ Ω ∧ 13 ≤ Ω`), `OmegaSixAndLowerBound` (`¬(5 ∣ n) → 6 ≤ ω(n)`, `Below 19538715893697`), `AssemblyStatusV2`.
  - **Runs #4 → #6 + consolidation v4 (12 modules)** : `OmegaSixBase` + `OmegaSixRegimes` + `OmegaSixComplete` (**Kühnel 1949 complet : `kuhnel_omega_ge_six`, $6 \le \omega(n)$ inconditionnel**), `OmegaSixLowerBoundTight` (**`GoalNoOddPerfectBelow (10^17)`**, $984\,555 \le m$), `RadicalRegimeTight` (**percée inconditionnelle `rad(n)^62 < n^39`**), `LockCStrataTight` (T3), `LockBTightBounds` (T4), `AssemblyStatusV3` (T7), `LockCOmegaTwoDeep` (T8), `LockCOmegaGeThreeDeep` (T9), `LockCOmegaTwoComplete` (T10 : **fermeture 100 % sous *abc* de `α = 1 ∧ ω(d) = 2`**), et `AssemblyStatusV4` (T11).
  - **Chantiers P1–P2 & Consolidation v5 (9 modules)** : `LogBounds`, `LockCJointRadical`, `PadicLogarithms`, `CyclotomicValuations` (**LTE `Padic.log` dual sur `a^k ± 1`**), `EisensteinDescent` (descente $\mathbb{Z}[\omega]$), `LockBAlphaFiveAndPadicTight` (**percée `s₁·s₂`, `s₀·s₂` à `α = 5`**, `S³ < 81·P.s²`), `LockCOmegaGeThreeTight` (**T12 clos**), `LockCJointRadicalTight` (**3A–3C**), et `AssemblyStatusV5`.
  - **Sprints 19–25 & Consolidation v6 (7 modules, `+12 888` lignes)** : `EvenExponentsTight` (**T13a Passe 1** : Hagis–McDaniel cubique complet + Kanold `11∣n, 13∣n, 5∣n`), `RadicalRegimeTightV2` (**T13c clos** : **`(radical n)^8 < n^5`** inconditionnel + `496 < n`), `LockCJointRadicalV2` (**T13b Volet B** : `JRB → EffectiveABC`, `drop_q0 Fin 2`, `e₀ = 4` norme cubique, obstruction boîte noire `Poly = 0`), `LockCEoThreeFourTight` (**T13b Volet A** : `IsLockCOmegaThreeCapturedV3`, `e₀ = 3, g_unram = 1`, `e₀ = 4` Cas A/B, `M₄₈₀`), `LockBAlphaFiveJointRadical` (**T14a.1 clos** : Percée 3D éliminant **100 % de `hResB_alpha5_J`** + `|S_p| ≤ K_p`, Candidat A complet `v_p ≤ 2, 3 ≤ |S_p| ≤ 5` sans hausser `B`), `LockCEoGeThreeComplete` (**T14a.2 clos** : Percée 3E+ fermant **100 % de `3 ≤ e₀`** sous `hJ` seul → plafond **`e₀ ≤ 2`** + coupes `e₀ = 2`), et **`AssemblyStatusV6`** (**T14b clos** : Volet 0, Volet A 6 verrous resserrés sans hausser `B`, **Volet B réduit à 5 verrous sous `JointRadicalBoundStmt` seul**, Volet C `CapturedV6`).
- **Impasses définitivement écartées (NE PAS REJOUER — [PROGRESS.md](PROGRESS.md) section 3)** : `IMP-01` à **`IMP-14`**.

---

## 3. Architecture de l'essaim haute vélocité (sprints de 18 min, 2 pistes parallèles)

La file active détaillée et le compteur `sprints_bloques` résident dans **[state/backlog.md](state/backlog.md)**.

### Répartition en parallèle sans conflit `.lake/`
Pendant chaque sprint de **15–20 minutes** (défaut `18 min` en `--preset turbo-2h`) :
- **Track A — Formalisation Lean 4 & Audit (`--effort xhigh`)** :
  - Travaille sur la piste **P1** active de `state/backlog.md` (prochaines cibles ouvertes : **`T15a`** abaissement Volet B `e₀ = 2 → e₀ = 1`, **`T13a` Passe 2** théorème maître Kanold–Fermat, **`T15b`** `1024 * rad(n)^8 < n^5`, puis murs `ω(d) → ∞` et `e₀ = 1` de `AssemblyStatusV6.lean`).
  - Orchestre `lean-prover` (blocs de 250–600 lignes compilés via `lake env lean` / `lake build <Module>`), `computational-prober` si besoin, et `proof-auditor` (6 contrôles complets).
- **Track B — Exploration mathématique & Falsification SymPy/Python (`--effort xhigh`, simultanée)** :
  - **Strictement lecture seule** sur tous les `.lean`, `.lake/`, `PROGRESS.md` et `state/backlog.md` (ne lance jamais `lake build`).
  - Travaille en parallèle sur la piste suivante de `state/backlog.md` (`T15a` `e₀ = 2 / e₀ = 1`, `T15b` `1024 * rad(n)^8 < n^5`, `T13a` Passe 2 Kanold–Fermat, ou murs `ω(d) → ∞` / `|S_p| → ∞` de `AssemblyStatusV6.lean`).
  - Orchestre `math-strategist` + `computational-prober` (scripts Python/SymPy/NumPy dans `proofs_or_notes/scripts/` + sondes `lake env lean --stdin`) et livre un DAG pré-vérifié ou une fiche de blocage dans `proofs_or_notes/track_b/sprint_XX_trackB_dag.md`.
- **Consolidateur rapide de fin de sprint (`--report-effort high`, max 2 min)** :
  - Fusionne Track A + Track B dans `reports/sprint_XX_progress.md` et `reports/sprint_XX_blockers.md`, met à jour `state/backlog.md`, puis le script hôte crée le snapshot `checkpoints/sprint_XX_<horodatage>/` et commite automatiquement.

---

## 4. Règles impératives de l'essaim

1. **Règle d'or anti-hallucination** : toute affirmation non triviale porte explicitement un statut `[PROUVÉ LEAN]`, `[VÉRIFIÉ NUMÉRIQUEMENT]`, `[ESQUISSE COMPLÈTE]`, `[CONJECTURE / NON PROUVÉ]` ou `[RÉFUTÉ + CONTRE-EXEMPLE]`.
2. **Falsifier avant de formaliser** : toute nouvelle borne ou identité candidate de Track B passe par `computational-prober` (Python/SymPy + test `descartesSpoof`) avant d'entrer en Track A.
3. **Règle de rotation (2 sprints)** : si une piste atteint `sprints_bloques = 2` dans `state/backlog.md`, la marquer `blocked`, consigner le mur exact (5 sections) dans `reports/sprint_XX_blockers.md` et basculer immédiatement sur la piste `todo` suivante.
4. **Marge d'audit (`IMP-11`)** : conserver **≥ 5 min** avant la fin d'un sprint de 18 min (≥ 7 min sur un cycle de 35 min) pour `proof-auditor` et la mise à jour de `reports/sprint_XX_{progress,blockers}.md`, `state/backlog.md` et `PROGRESS.md`.
5. **Invariants Lean `v4.37.0` inviolables** : système `module`, zéro `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, zéro avertissement, `Assumptions` n'importe jamais `Strategy`, instances nommées (`IMP-06`), zéro réduction tautologique (`IMP-12`), et aucun fichier protégé modifié.
