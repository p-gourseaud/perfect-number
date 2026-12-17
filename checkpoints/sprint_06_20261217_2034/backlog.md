# Backlog de l'essaim — `OddPerfect` (`state/backlog.md`)

Ce fichier pilote les priorités de l'essaim multi-agents entre sprints (15–20 min).
**Règle de rotation** : toute piste qui atteint **`sprints_bloques = 2`** sans lemme Lean compilé ni avancée décisive passe à `blocked` (avec diagnostic complet dans `reports/sprint_XX_blockers.md`) et l'essaim bascule immédiatement sur la piste `todo` suivante.

**Statuts autorisés** : `todo`, `in-progress`, `proved`, `refuted`, `blocked`.

---

## 1. File active (Run #5 — Mode essaim haute vélocité)

| ID | Voie | Priorité | Sous-problème & cible Lean | Statut | `sprints_bloques` | Notes / Pré-requis |
| :--- | :---: | :---: | :--- | :---: | :---: | :--- |
| **T1a** | Track A (Lean) | **P1** | **Kühnel (1949) complet — Passe 1 (`OmegaSixBase.lean`)** : socle `_k6`, `powModB` (`fuel : Nat`, `IMP-14`), `smoothUpTo`, 190+30 paires `(q₃, q₄)` et Régimes 1–3 (`P.p ∈ {5, q₃, q₄}`) | `blocked` | `2` | **Sprint 01** : Bloc A (`1 168` l.). **Sprint 02** : Blocs B.0 & B.1 (`2 458` l., `7 601` jobs, `five_primes_classification_k6`). **Sprint 03** : `0` nouvelle ligne Lean écrite (`sprints_bloques = 1`). **Sprint 04** : tentative Bloc B.2a (~960 l. d'un coup, `lake build` KO sur `OmegaSixBase` l. `2623–3419`, `maxRecDepth` l. `3073`, rollback `.lean` automatique vers `8eb4cef`) → **`sprints_bloques = 2`, ROTATION ACTIVÉE (`blocked`)** ; diagnostic dans `reports/sprint_04_blockers.md`. Maintenu `blocked` au Sprint 05 ; reprise ultérieure dans un module séparé `OmegaSixRegimes.lean` par blocs `≤ 250` l. |
| **T1b** | Track A (Lean) | **P1** | **Kühnel (1949) complet — Passe 2 (`OmegaSixComplete.lean`)** : Régime 4 (`P.p = q₅`), `not_five_primes_three_five_k6`, **`kuhnel_omega_ge_six`** (`6 ≤ omega n` inconditionnel) + export `Strategy/Proofs.lean` | `todo` | `0` | En attente du déblocage ultérieur de **T1a** Bloc B.2 ; inclure les `10` paires `(13, 47..89)` en Régime 4 (`(13, 53, 269)` fermé par `v₃=2`) et le filtre anti-*spoof* `descartesSpoof` |
| **T2** | Track B (Math+SymPy) → Track A | **P2** | **Relèvement `GoalNoOddPerfectBelow` au-delà de $10^{15}$** (`OmegaSixLowerBoundTight.lean`) : exploiter `kuhnel_omega_ge_six`, `fifteen_mul_radical_m_le`, `ZelinskyAndRoberts`, `Roberts` mod 324/468 (`instance` nommée `IMP-06`) | `todo` | `0` | **Sprint 02 (Track B terminé)** : DAG `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]` livré dans `proofs_or_notes/track_b/sprint_02_trackB_dag.md` + `sprint_02_trackB_t2_audit.py` (**cible retenue $B = 10^{17}$**, `k_max = 1 883`, `0` `HARD`, `48 037 081` max, `$10^{18}$` réfuté). **Prêt pour Track A** (Blocs 0–3 paramétrés par `hk6`, ou assemblage complet dès T1b compilé) |
| **T3** | Track B (Math+SymPy) → Track A | **P1** | **Verrou C (`α = 1`, strate `ω(d) = 2` & `g = 1`) — Obstructions renforcées** (`LockCStrataTight.lean`) : chasse aux contre-exemples Python/SymPy sur `d = q₁^a₁ q₂^a₂`, cas `s = 1` / `s.Prime` et couplage *abc* / `NTermABC` | `in-progress` | `0` | **CIBLE ACTIVE TRACK A (Sprint 07 — Passe 3 : Bloc 3 final)**. **Sprint 03 (Track B)** : DAG dans `sprint_03_trackB_dag.md`. **Sprint 05 (Passe 1 `[PROUVÉ LEAN]`)** : Blocs 0–1 (`1 348` l., `2` thms). **Sprint 06 (Passe 2 `[PROUVÉ LEAN]`)** : Bloc 2 complet (`+935` l., total **`2 283` l.**, `lake build` `7 603` jobs, `alpha_one_cofactor_one_tight_structure` + `alpha_one_cofactor_one_tight_abc_and_baker_bounds`, `#print axioms` pur). **Suite Sprint 07** : ajouter Bloc 3 final (finitude sans `(R,S,M,M₂)`, réduction anti-`IMP-12`, filtre `descartesSpoof`) puis basculer sur **T4** |
| **T4** | Track B (Math+SymPy) → Track A | **P2** | **Verrou B (`5 ≤ α`) — Raffinement `α = 5` / `α ≡ 5 [MOD 6]` & `rad(d)`** (`LockBTightBounds.lean`) : explorer de nouvelles bornes *abc* / cyclotomiques sur `(s₀, s₁, s₂, v, rad(d))` en respectant `IMP-13` (`p = 5, 313`) | `todo` | `0` | **PRÊT POUR TRACK A dès Bloc 3 de T3 achevé (Sprint 07/08)** : DAG `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]` livré dans `proofs_or_notes/track_b/sprint_05_trackB_dag.md` (`371` l., `4` blocs, `11` thms `T1–T11`, `~1 400–1 640` l. Lean) + `sprint_05_trackB_t4_verify.py` (`915` l., `4.83 s`, `7` pièges réfutés, percée *abc* unifiée `ε = 1/24` dès `17 ≤ α ∧ 3 ∣ k`) |
| **T5** | Track B (Math+SymPy) → Track A | **P3** | **Axe 3 — Nouvelles familles d'exposants pairs & `bigOmega`** (`EvenExponentsTight.lean`) : Kanold `e_q = 5` ($M^{10}$) ou `e_q = 6` ($M^{12}$), Hagis–McDaniel cubique complet ($q_0 \equiv 1 \pmod 3$), renforcement `bigOmega n` (`≥ 15`) | `in-progress` | `1` | **CIBLE ACTIVE TRACK B (Sprint 07 — DERNIER SPRINT AVANT ROTATION `sprints_bloques = 1 → 2`)** — Strict anti-`IMP-07`. **Sprint 05** : `4` scripts SymPy (`2 501` l.), pas de DAG. **Sprint 06** : script d'audit `proofs_or_notes/scripts/sprint_06_trackB_t5_audit.py` (`1 598` l., `7` batteries + `3` sondes Lean) écrit mais `sprint_06_trackB_dag.md` non livré au timeout `1 080 s` (`sprints_bloques` `0 → 1`). **Action Sprint 07** : ne plus réécrire de script, exécuter `sprint_06_trackB_t5_audit.py` et livrer `proofs_or_notes/track_b/sprint_07_trackB_dag.md` |
| **T6** | Track B (Math+SymPy) → Track A | **P4** | **Axe 4 — Raffinement Klurman / Luca–Pomerance par régime** (`RadicalRegimeTight.lean`) : améliorer l'exposant de $\operatorname{rad}(n)$ dans $p^\alpha < m$ (au-delà de $2/3$ / $9/14$) et dans $\alpha \ge 5$ | `in-progress` | `0` | **CIBLE ACTIVE TRACK C (Sprint 07)** — Strict anti-`IMP-08` (majorations uniquement, jamais `8n < rad(n)^3`). **Sprint 06 (Track C partiel)** : `proofs_or_notes/scripts/sprint_06_trackC_t6_probe.py` (`552` l., `4` batteries) écrit + sonde Lean (`6.17 s`), mais `math-strategist` interrompu avant écriture du DAG (`sprint_06_trackC_dag.md`). **Action Sprint 07** : verrouiller et livrer `proofs_or_notes/track_b/sprint_07_trackC_dag.md` |
| **T7** | Track A (Lean) | **P5** | **Consolidation `AssemblyStatusV3.lean`** : intégrer `kuhnel_omega_ge_six`, nouvelle borne `GoalNoOddPerfectBelow`, et tous les gains des pistes T2–T6 dans les réductions anti-`IMP-12` | `todo` | `0` | À exécuter après complétion de T1b + ≥ 2 pistes T2–T6 |

---

## 2. Socle déjà démontré (NE PAS REFAIRE)

- **Assumptions (`9/19` prouvés & déchargés par `instance`)** : `Euler`, `Touchard`, `Sylvester` (`105 ∤ n`), `SylvesterOmega` (`5 ≤ ω`), `AcquaahKonyagin`, `Nielsen` (`n < 2^(4^ω)`), `Dickson`, `Silverman` (*abc*), `HornfeckWirsing`.
- **Strategy (`26` modules dans `Strategy.Proofs`, `7 603 jobs`, 0 `sorry`)** :
  - Run #1 (11) : `CanonicalForm`, `EulerExponent`, `DrisAndIndex`, `CyclotomicAndGraph`, `RadicalAndSpoof`, `MultiComponentABC`, `NagellLjunggren` ($s = 1$), `LucaPomeranceUpper` (Klurman + Luca–Pomerance), `SteuerwaldExtended`, `DrisNarrowBandABC`, `IndexBounds`.
  - Run #2 (7) : `IndexABC`, `GrunAndMinFac` (Grün 1952, $3 \nmid n \Rightarrow 8 \le \omega$, Below `48.88G`), `DrisNarrowBandTight`, `AlphaGeFiveStructure`, `SmallEulerPowerBounds` (Joyau #1/#2, finitude `rad(d) ≤ R`), `AssemblyStatus`, `ResidualLocksTight` (`Baker → EffectiveABC → ABC`, finitude `sB ≤ S` / `sA ≤ S`, cofacteur `g`).
  - Run #3 (6) : `ZelinskyAndRoberts` ($P_2^5, P_1^2 P_2^2, P_3^6, P_k^{2k-1} < n$, Roberts, `bigOmega`), `LockBFactorization`, `LockCAlphaOneStrata`, `EvenExponentsObstructions` (**Brauer 1943 complet**, `15 * rad(m) ≤ m`, `2ω+3 ≤ Ω`), `OmegaSixAndLowerBound` (`¬(5 ∣ n) → 6 ≤ ω`, **Below `19 538 715 893 697`**), `AssemblyStatusV2`.
  - Run #4–#5 (2) : `OmegaSixBase` (Blocs A + B.0 + B.1, `2 458` l., `five_primes_classification_k6`), `LockCStrataTight` (Blocs 0–2, `2 283` l., `alpha_one_omega_index_eq_two_tight`, `alpha_one_omega_two_cofactor_one_structure`, `alpha_one_cofactor_one_tight_structure`, `alpha_one_cofactor_one_tight_abc_and_baker_bounds`).

---

## 3. Pistes réfutées ou hors périmètre (`refuted` / `blocked` permanents)

| ID | Piste | Statut | Raison exacte |
| :--- | :--- | :---: | :--- |
| **IMP-07** | `GoalGRHBoundedEvenExponentsImpossible 2` (exposants mixtes $\{2, 4\}$, même sous $3 \nmid n$) | `blocked` | Problème ouvert (ping-pong $\{\Phi_3, \Phi_5\}$). |
| **IMP-08** | `LucaPomeranceRadicalStmt` (`8 * n < rad(n)^3`) | `blocked` | Énoncé inversé par rapport à Luca–Pomerance (2010), conjecture ouverte majeure. |
| **IMP-09** | $p^k + 1 = 2 y^2$ ($k \ge 3$) élémentaire | `refuted` | Solution $23^3 + 1 = 2 \cdot 78^2$ ; $k \ge 5$ requiert courbes de Frey / modularité. |
| **IMP-12** | Réductions à prémisse `∀ B, GoalNoOddPerfectBelowStmt B` | `refuted` | Tautologiquement équivalent à `OddPerfectTarget`. |
| **IMP-13** | Bornes naïves `21 ≤ sA`, `P.s = s₀ s₁ s₂` pour $\alpha = 5$ | `refuted` | Contre-exemples exacts `p = 313` et `p = 5`. |
| **ERH-Linnik** | Utiliser `EffectiveLinnikERHStmt` pour forcer un diviseur de $n$ | `blocked` | Un petit premier en progression arithmétique n'appartient pas forcément à `n.primeFactors`. |
