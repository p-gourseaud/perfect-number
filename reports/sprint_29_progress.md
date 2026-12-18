# Rapport d'avancement — Sprint 29 (Cycle 55 — Track A)

- **Horodatage** : `2026-12-18T21:33+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = e500b76`)
- **Voies actives** : Track A (Lean `xhigh` — `T16` `AssemblyStatusV7.lean`) | Track B (session parallèle hors périmètre de vérification Track A)
- **Statut compilation Lean** : **`statut Lean = 1` (SUCCÈS)** — `lake build` (**`7 825` jobs, `exit 0`**, `0` avertissement inattendu, `-DwarningAsError=true` **`exit 0`** sur `AssemblyStatusV7.lean`, `Strategy/Proofs.lean`, `Strategy.lean` et `PerfectNumber.lean`, **`56` modules** dans `Strategy.Proofs`, `0` `sorry` nouveau hors les 2 conjectures ouvertes `OddPerfect.lean:16-17` et `EvenPerfect.lean:70-71`, `0` `instance` dans le nouveau module [`IMP-06`], **`8/8` `#print axioms` = `[propext, Classical.choice, Quot.sound]`**, `inferInstance` & `rfl` `PASS`, Gate 1 [`teamwork_test_writer`] & Gate 2 [`teamwork_reviewer` / `proof-auditor` + `teamwork_challenger`] **`PASS`**)

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Jalon clôturé (`T16`)** : [AssemblyStatusV7.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV7.lean) (**`1 419` lignes**, **`6` prédicats `@[expose]` + `8` théorèmes publics**, compilation atomique en 3 tranches `394 / 899 / 1 419` l. via `lake env lean -DwarningAsError=true`, `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `0 instance` [`IMP-06`], strictement anti-`IMP-12`), exporté à [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean#L58) (`public import Strategy.Proofs.AssemblyStatusV7`), verdict Gate 1 (`teamwork_test_writer`) & Gate 2 (`teamwork_reviewer` + `teamwork_challenger`) : **`PASS`**.
  - **6 prédicats `@[expose] def` (`ResLock*V7`, ll. 65–110)** :
    - `ResLockBNot3V7`, `ResLockBAlpha5V7`, `ResLockBAlphaGe17V7` : étendent les prédicats v6 avec `3072 * (radical n) ^ 8 < n ^ 5` (`odd_perfect_radical_pow_eight_tight_v3`).
    - `ResLockCAlphaGe5V7` : ajoute `3072 * (radical n) ^ 8 < n ^ 5` et `759375 * (radical n) ^ 5 < n ^ 3` (`odd_perfect_radical_three_fifths_of_p_sq_le_m`, via `5 ≤ P.α ∧ P.p ^ P.α < P.m → P.p ^ 2 ≤ P.m`).
    - `ResLockCOmegaGe3G1V7`, `ResLockCOmegaGe3GGt1V7` : ajoutent `3072 * (radical n) ^ 8 < n ^ 5`, la chaîne `403 / 1402843` proprement gardée par `P.m.factorization q₀ = 1 → 403 * q₀ ^ 2 ≤ P.index ∧ 1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧ 1402843 * P.p ^ 3 < 7082 * n`, et `P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q₀` (`alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p`).
  - **Volet 0 (`1` théorème public)** :
    1. `odd_perfect_unconditional_master_summary_v7` : agrège le socle v6, `hagis_mcdaniel_cubic_three_mul_q_sq_rad_le` (frère non sur-gardé sous `P.m.factorization q₀ = 3`), les résultats **Kanold–Fermat (`KanoldUniformExponents`)** (`e_q = 5 → False`, `P.p ≠ ℓ` pour `ℓ ∈ {5, 17, 29}`, `e_q ∈ {6, 8, 9, 10, 11, 12, 14, 15}`), et les résultats **Axe 4 (`RadicalRegimeTightV3`)** (`3072 / 2048 / 1024 * rad^8 < n^5`, `403 / 116467 / 1402843`, `P.m ≤ 14 * P.p → 2 ≤ v_q(m)`, 3 régimes sous-`5/8`, `8128 < n'` tous parfaits + optimalité `8128`, certificats LP `ℚ` du mur `5/8`).
  - **Volet A (`4` théorèmes publics — `EffectiveABC` / `NTermABC` / `BakerExplicitABC`, zéro `Poly = 0`, zéro gonflement de `B`, strictement anti-`IMP-12`)** :
    2. `odd_perfect_lt_bound_of_effective_abc_and_locks_v7` ;
    3. `no_odd_perfect_of_effective_abc_and_locks_v7` ;
    4. `no_odd_perfect_of_nterm_abc_and_locks_v7` ;
    5. `odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v7`.
  - **Volet B (`1` théorème public — `JointRadicalBoundStmt` seul, pont `V7-Bridge`, plafond abaissé à `e₀ = 1`)** :
    6. `odd_perfect_bounded_of_joint_radical_and_five_locks_v7` : consomme `lock_c_bounded_omega_d_e0_two_uniform_bound` (`Poly_3Ep k := P_3E k * Poly_B k` + `Poly_3F : ∀ k, MvPolynomial (Fin (k + 1)) ℚ` en `mixedEq2ExtraEvalPoint`), élimine `P_e2_all` / `P_e2_g1`, ajoute `3072 * (radical n)^8 < n^5` et `759375 * (radical n)^5 < n^3` à `hResC_alpha_ge5_J`, et abaisse définitivement le plafond de `hResC_g1_J` et `hResC_gt1_J` de `e₀ ≤ 2` (v6) à **`omega P.index ≤ K_d → P.m.factorization q₀ = 1`**.
  - **Volet C & Anti-*spoof* (`2` théorèmes publics)** :
    7. `global_captured_odd_perfect_finite_v7_of_abc` (`CapturedV7` préserve proprement `CapturedV6` sans strate vacue, finitude 4-variantes *abc*) ;
    8. `descartesSpoof_assembly_status_v7_filter` (`100 % ℕ`, combine les 4 filtres v6 + `KanoldUniformExponents` + `LockCEoTwoComplete` + `RadicalRegimeTightV3`).
  - **Vérification `#print axioms`, `inferInstance`, `rfl` et sondes limites (Gate 1 & Gate 2)** :
    - `8/8` théorèmes publics dépendent exclusivement de `[propext, Classical.choice, Quot.sound]` ;
    - `6/6` prédicats `@[expose] def` dépliés par `rfl` et `4/4` `inferInstance` multi-modules (`GoalNoOddPerfectBelow (10 ^ 17)`, `GoalDrisTwoThirdsBound`, `AssumeSylvesterOmegaGeFive`, `AssumeNielsenUpperBound`) validés sans collision ;
    - Sondes `teamwork_challenger` aux bornes `K_d = 0`, `K_d = 3`, projection de toutes les conjonctions de Volet 0, non-vacuité du garde `e₀ = 1` sur `ResLockCOmegaGe3*V7`, et `Poly_3Ep` / `Poly_3F` `PASS`.

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober` / `teamwork_challenger`)

- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (re-vérification complète des 3 suites exactes `int` / `Fraction` / `SymPy`, **zéro `float`**, `PYTHONDONTWRITEBYTECODE=1`) :
  - [sprint_26_trackB_e0_two_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py) (`exit 0`, **`0.52 s` interne / `0.853 s` réel**, **4/4 batteries PASS**) ;
  - [sprint_27_trackB_radical_v3_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_27_trackB_radical_v3_verify.py) (`exit 0`, **`4.041 s` interne / `4.416 s` réel**, **6/6 batteries PASS**) ;
  - [sprint_26_trackA_kanold_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackA_kanold_verify.py) (`exit 0`, **`14.477 s` interne / `15.053 s` réel**, **4/4 sections PASS**).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **Scripts parallèles Track B (`proofs_or_notes/scripts/sprint_29_trackB_*.py`)** : gérés par la session parallèle Track B et le consolidateur ; ces scripts sont hors du périmètre de vérification de Track A (aucune assertion non vérifiée n'est formulée à leur sujet dans le présent rapport Track A).

---

## 4. Gain réel par rapport au sprint précédent

- **Clôture complète de `T16` (`status = proved`, `[PROUVÉ LEAN]`)** : `Strategy.Proofs` passe de `55` à **`56` modules** et `lake build` passe de `7 823` à **`7 825` jobs** (`+1 419` lignes Lean, `6` prédicats `@[expose]`, `8` théorèmes publics `100 %` prouvés sans `sorry` ni `instance`).
- **Point d'entrée unique v7 opérationnel** : unifie en un seul module `KanoldUniformExponents` (`T13a` Passe 2), `LockCEoTwoComplete` (`T15a`, abaissant définitivement le plafond Volet B à **`e₀ = 1`** exact via `V7-Bridge`) et `RadicalRegimeTightV3` (`T15b`, **`3072 * rad^8 < n^5`**, `8128 < n` optimal, `1402843/7082`, 3 régimes sous-`5/8`, mur LP `5/8`), sans aucun gonflement de la borne `B` de Volet A ni aucune régression sur `K_d`.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 30)** : basculer vers la première piste prête parmi **`T17`** (`LockCEoOneDeep.lean` : fermeture `e₀ = 1, g = 1` + sous-cas `1 < g` dès livraison du DAG Track B validé) ou **`T19`** (`OmegaSixLowerBoundV2.lean` : relèvement `GoalNoOddPerfectBelow` au-delà de `10^17` via `3072 * rad^8 < n^5` + Hagis–McDaniel cubique + Kanold–Fermat).
- **Track B (Sprint 30)** : poursuivre **`T17`** (`LockCEoOneDeep.lean` — survivants quadratiques `e₀ = 1, 1 < g`), **`T19`** (`> 10^17`), ou **`T18`** (`rad(n) < n^(5/8 - δ)` au-delà du mur LP `5/8`).
