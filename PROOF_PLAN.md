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

## 2. Socle acquis à l'issue des Sprints 01–51 & Consolidation **`AssemblyStatusV11`** (NE PAS REFAIRE)

- **Bibliothèque `Assumptions`** (`assumptions/Assumptions/Proofs/`, **9 théorèmes déchargés par `instance`**) :
  - `Euler`, `Touchard`, `Sylvester` (`105 ∤ N`), `SylvesterOmega` (`5 ≤ ω(N)`), `AcquaahKonyagin` (`P₁(N)^3 < 3N`), `Nielsen` (`N < 2^(4^ω(N))`), `Dickson`, `Silverman` (*abc*), `HornfeckWirsing`.
- **Hypothèses externes en `Prop` / `class`** ([ExternalConjectures.lean](assumptions/Assumptions/ExternalConjectures.lean), zéro `axiom` global) :
  - `ABCConjectureStmt`, `EffectiveABCConjectureStmt K`, `BakerExplicitABCStmt`, `NTermABCConjectureStmt K`, `FourTermABCConjectureStmt`, `JointRadicalBoundStmt`, `RiemannHypothesisStmt`, `GeneralizedRiemannHypothesisStmt`, `EffectiveLinnikERHStmt`.
- **Bibliothèque `Strategy`** (`strategy/Strategy/Proofs/`, **`78` modules** + `Reductions.lean`, **`7 869 jobs`**, **`145 836` lignes Lean totales vérifiées**, `0 sorry` — point d'entrée maître **[AssemblyStatusV11.lean](strategy/Strategy/Proofs/AssemblyStatusV11.lean)**, synthèse **[ETAT_DES_LIEUX.md](ETAT_DES_LIEUX.md)** et guide **[HANDOVER.md](HANDOVER.md)**) :
  - **Runs #1 → #6 & Sprints 19–25 (`52` modules, jusqu'à `AssemblyStatusV6`)** : socle canonique, Ljunggren, Klurman/Luca–Pomerance, Kühnel `6 ≤ ω(n)`, `Below 10^17`, Brauer & Hagis–McDaniel cubique complets, `rad(n)^8 < n^5`, `100 %` `α = 1 ∧ ω(d) = 2` sous *abc*, `Padic.log` LTE dual, Eisenstein, `T12` + `T13b` (`CapturedV3`), `T14a` (`hResB_alpha5_J` éliminé, `3 ≤ e₀` clos en Volet B).
  - **Sprints 26–51 & Consolidation `V11` (`+26` modules → `78` modules, `+45 413` lignes)** :
    - **Volet B — Clôture `100 %` `ω(d) ≤ K_d`** : `LockCEoTwoComplete` (`T15a`), `LockCEoOneDeep` (`T17`, `4 931` l.), **`LockCEoOneAllKComplete`** (`T21` : `odd_perfect_bounded_omega_d_complete_of_joint_radical`, `0 Poly_plane`, `K_d < ω(d)` sur 5/5 verrous).
    - **Volet A — Fermetures `EffectiveABC` seul (`0 Poly = 0`, coût nul `hR_v10`/`B`)** : `LockBGeneralAlphaDeep` (`T19`) + `LockBProductMiracleAndVoletA` (`T22` : **`100 %` `P.p % 3 = 2` éliminé pour `9 ≤ P.α`**, `W ≤ 24` à `α = 5`), `CyclotomicReciprocityAndPurePower` (`T20` Bloc 1, `ALL-PURE-POWER-V_out`), `LockCEoOneGOneVoletADeep` (`T25a`) + `LockCEoOneOmegaThree{VoletAComplete,Mod3Eq2,CompleteV10,B5Bounds,B5Complete}` (`T26a–c + T27` : **`100 %` `ω(d) = 3 ∧ e₀ = 1` clos pour tout `g ≥ 1`**), `LockCOmegaThreeEoFourComplete` (`T28a`) + `LockCOmegaThreeEoThreeAndSector2` (`T28b` S1–2) + **`LockCOmegaThreeEoFourAllQ0Complete`** (`T29a` : **`100 %` `ω(d) = 3 ∧ e₀ = 4` clos pour tout `q₀` et tout `g ≥ 1`**).
    - **Inconditionnel (Axes 3 & 4, `100 % ℕ / ℚ`)** : `RadicalRegimeTightV3` + `RadicalRegimeTightV4` + `RadicalRegimeTightV4Close` (`T15b + T18` : **`2 621 440 * rad^8 < n^5`**, **`2^21 * rad^8 < n^5`** pour tout parfait `> 33 550 336`, mur `H2a` brisé à `31/50`, LP `ℚ`), `KanoldUniformExponents{,V2,V3}` (`T13a` P2 + `T23` + `T25b` : **`16` exposants uniformes éliminés + `6` classes infinies**).
    - **Consolidations maîtresses** : `AssemblyStatusV7` → `V8` → `V9` → `V10` → **`AssemblyStatusV11`** (`e₀ = 2` unique sur `ω(d) = 3, g = 1, q₀ = q_max` ; `e₀ ∈ {2, 3}` sur `1 < g, q₀ = q_max` ; `2 ≤ e₀ ∧ e₀ ≠ 4 ∧ g ≠ 3` sur tout `ω(d) = 3` ; `CapturedV11` 4-variantes *abc*).
- **Impasses définitivement écartées (NE PAS REJOUER — [PROGRESS.md](PROGRESS.md) section 3)** : `IMP-01` à **`IMP-14`**.

---

## 3. Architecture de l'essaim haute vélocité (sprints de 18 min, 2 pistes parallèles)

La file active détaillée et le compteur `sprints_bloques` résident dans **[state/backlog.md](state/backlog.md)**.

### Répartition en parallèle sans conflit `.lake/`
Pendant chaque sprint de **15–20 minutes** (défaut `18 min` en `--preset turbo-2h`) :
- **Track A — Formalisation Lean 4 & Audit (`--effort xhigh`)** :
  - Travaille sur la piste **P1** active de `state/backlog.md` (prochaines cibles ouvertes : **`T29b-1`** Secteur 2 `e₀ ≥ 5`, **`T29b-2`** `e₀ = 3, q₀ = q_max` profond, **`T24a/b`** `ω(d) ≤ 2` tous `α ≥ 1`, puis murs `ω(d) → ∞` et `|S_p| → ∞` de `AssemblyStatusV11.lean`).
  - Orchestre `lean-prover` (blocs de 250–600 lignes compilés via `lake env lean` / `lake build <Module>`), `computational-prober` si besoin, et `proof-auditor` (6 contrôles complets).
- **Track B — Exploration mathématique & Falsification SymPy/Python (`--effort xhigh`, simultanée)** :
  - **Strictement lecture seule** sur tous les `.lean`, `.lake/`, `PROGRESS.md` et `state/backlog.md` (ne lance jamais `lake build`).
  - Travaille en parallèle sur la piste suivante de `state/backlog.md` (`T29b-2`, `T24a/b`, Verrou B `α = 5` / `p % 3 = 1`, `e₀ = 2` sur `ω(d) = 3`, ou murs `ω(d) → ∞` / `|S_p| → ∞` de `AssemblyStatusV11.lean`).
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
