# Rapport d'avancement — Sprint 27 (Cycle 53 — Consolidation Track A + Track B)

- **Horodatage** : `2026-12-18T20:52+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = 6d6beb3`)
- **Voies actives** : Track A (Lean `xhigh` — `T15a` `LockCEoTwoComplete.lean`) | Track B (Math+SymPy+Sondes Lean lecture seule `xhigh` — `T15b` `RadicalRegimeTightV3.lean` & mur LP `5/8` pour `T18`)
- **Statut compilation Lean** : **`statut Lean = 1` (SUCCÈS)** — `lake build` (**`7 821` jobs, `exit 0`**, `-DwarningAsError=true` **`exit 0`**, **`54` modules** dans `Strategy.Proofs`, `0` `sorry` nouveau hors les 2 conjectures ouvertes `OddPerfect.lean:16-17` et `EvenPerfect.lean:70-71`, `0` `instance` dans le nouveau module [`IMP-06`], **`10/10` `#print axioms` = `[propext, Classical.choice]` / `[propext, Classical.choice, Quot.sound]`**, Gate 1 & Gate 2 [`teamwork_reviewer` + `teamwork_challenger`] **`PASS`**)

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Jalon clôturé (`T15a`)** : [LockCEoTwoComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoTwoComplete.lean) (**`1 695` lignes**, **`1` `@[expose] def` (`mixedEq2ExtraEvalPoint`) + `10` théorèmes publics**, `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `0 instance` [`IMP-06`], strictement anti-`IMP-12`), exporté à [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean#L56) (`public import Strategy.Proofs.LockCEoTwoComplete`), verdict Gate 1 & Gate 2 (`teamwork_reviewer` audit démarrage à froid + `teamwork_challenger` intégration `V7-Bridge` et vérifications limites/anti-*spoof* contre `AssemblyStatusV6.lean`) : **`PASS`**.
  - **Bloc 0 (`@[expose] def` & auxiliaires privés `_e2`)** :
    - `mixedEq2ExtraEvalPoint` (`Fin (k + 1) → ℚ`, étendant `mixedEq2EvalPoint` avec `1 / r ^ (2 * e_r + 1)` à l'indice `0`, déploiement `rfl` vérifié en aval).
  - **Bloc 1 (`4` théorèmes modulaires `ℕ`)** :
    1. `not_twentyfive_dvd_phi5` (`¬ (25 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1)`) ;
    2. `prime_dvd_phi5_t_of_dvd_phi3_and_phi5` (`2 ≤ t ∧ q_j ∣ Φ₅(t) ∧ q₀ ^ (4 * a) < 32 * q_j ^ 7` pour `a ∈ {1, 2}`) ;
    3. `q0_pow_eight_lt_32_mul_qj_pow_seven_of_ge_three` (`3 ≤ a → q₀ ^ 8 < 32 * q_j ^ 7`) ;
    4. `q0_cube_lt_two_mul_g_of_v_index_eq_one` (`P.index.factorization q₀ = 1 → q₀ ^ 3 < 2 * eulerGeneratorCofactor P q₀`).
  - **Bloc 2 (`2` théorèmes — Cas A `Fin (k + 1)` à `N = 38`, Percée 3F)** :
    5. `lock_c_mixed_eq2_extra_jrb_pow2N_master` (inégalité maîtresse `JointRadicalBoundStmt` à puissance `2 * N` sur `Fin (k + 1)`) ;
    6. `lock_c_any_k_e0_two_extra_v_prime_of_joint_radical` (à `N = 38` sous `Poly_A ≠ 0` : `(radical P.index : ℝ) < 16 * M ^ 6 ∧ n < B_fin`).
  - **Bloc 3 (`1` théorème — Cas B unifié `Fin k` à `N = 336`, Percée 3F-Mod)** :
    7. `lock_c_any_k_e0_two_no_extra_v_prime_of_joint_radical` (unifie **B.0** [`g = 1`], **B.1** [`v_{q₀}(d) = 1`], **B.2** [`∃ j₀, 2 ≤ e_{j₀}`], **B.3.b** [`g³`] et **B.3.c** [`3F-Mod`] sous `Poly_B ≠ 0` : `q₀ < 2^20 * M^42`, `B < 2^22 * M^48`, `radical P.index < 2^42 * M^90`, `n < B_fin`).
  - **Bloc 4 (`3` théorèmes — Fermeture complète `e₀ = 2`, enveloppe uniforme & anti-*spoof*)** :
    8. `lock_c_any_k_e0_two_complete_of_joint_radical` (fermeture 100 % de `P.α = 1 ∧ e₀ = 2` sous `JointRadicalBoundStmt` seul) ;
    9. `lock_c_bounded_omega_d_e0_two_uniform_bound` (enveloppe uniforme `k ≤ K_d` prête pour `AssemblyStatusV7`) ;
    10. `descartesSpoof_and_eo_two_complete_filter` (`198585576189 = 22021 * 3003 ^ 2`, contre-exemple `10 * 5^7 < 31^4 < 32 * 5^7 ∧ ¬(25 ∣ Φ₅(31))`, témoin Pell `313^2 + 313 + 1 = 3 * 181^2 ∧ ¬(313 ∣ 3^5 - 1)` et exposants `21 * 336 = 42 * 168`).
  - **Vérification `#print axioms`, `rfl`, `inferInstance` et `V7-Bridge` (Gate 1 & Gate 2)** :
    - `10/10` théorèmes publics strictement purs (`[propext, Classical.choice]` pour `not_twentyfive_dvd_phi5` ; `[propext, Classical.choice, Quot.sound]` pour les `9` autres) ;
    - `rfl` validé en aval sur `mixedEq2ExtraEvalPoint` (`Fin.cases`, indice `0`, indice `j.succ`) ;
    - `inferInstance` propre sans collision (`GoalNoOddPerfectBelow (10 ^ 17)`, `GoalDrisTwoThirdsBound`, `AssumeSylvesterOmegaGeFive`) ;
    - Pont **`V7-Bridge`** vérifié contre [AssemblyStatusV6.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV6.lean) (`teamwork_challenger`, **`PASS`**) : abaisse `omega P.index ≤ K_d → P.m.factorization q₀ ≤ 2` à `P.m.factorization q₀ = 1` (contrôles limites `K_d = 0`, `k = 0, 1, K_d` validés).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)

### Track A (`T15a`)
- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : re-vérification du script de référence [sprint_26_trackB_e0_two_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py) via `PYTHONDONTWRITEBYTECODE=1 python3 proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py` (`exit 0`, **`0.772 s` wall-clock / `0.48 s` interne**, **4/4 batteries PASS**, **zéro `float`**, arithmétique exacte `int` / `Fraction` / `SymPy`) :
  - **Batterie 1A** (`3F Fin (k + 1)` : `N_min = 20`, `N = 38 ⇒ rad < 16 M^6`, `30` témoins, plein rang `10/10` & `15/15`) ;
  - **Batterie 1B** (`3F-Mod Fin k` : `B.1 N_min = 37`, `B.3.b(g³) N_min = 49`, `B.3.c N_min = 169`, `N = 336 ⇒ rad < 2^42 M^90`) ;
  - **Batterie 2** (`e₀ = 1, g = 1` : `402/402` premiers `q₀ ∈ (5, 50000)` avec `Φ₃(q₀)` premier `≡ 2 [3]`, `N_min Br1 = 14 / Br2 = 13`, `28` témoins) ;
  - **Batterie 3** (`e₀ = 1, 1 < g` LP exact : `ω(d) = 3` `12F / 15S` dont `1` kill pur `ℕ`, `ω(d) = 4` `6F / 5S`).

### Track B (`T15b` — `RadicalRegimeTightV3.lean` & diagnostic `T18`)
- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : exécution complète de [sprint_27_trackB_radical_v3_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_27_trackB_radical_v3_verify.py) (**`exit 0` en `3.381 s`**, **6/6 batteries PASS**, arithmétique exacte `int` / `Fraction` / `SymPy`, **zéro `float`**) :
  - **Batterie 1 (`403 / 116467 / 1402843`)** : sur tous les premiers impairs `q < 2000` (`18` paires `k = 1, q > 3`), `0` contre-exemple à `q ∤ h` et `k = 1 ∧ q > 3 ⇒ q % 12 = 11` ; `q ∈ {11, 23, 47}` donnent `q² + q + 1` composé, donc le 1er premier `k = 1, q > 3` est exactement **`q = 59` (`p = 3541`)** ; hiérarchie exacte `403/3 < 116467/614 < 1402843/7082 < 111321/169 < 3627/4`, livrant la contraposée optimale **`P.m ≤ 14 * P.p → 2 ≤ v_q(m)`** (`7082 * 14² = 1 388 072 < 1 402 843`).
  - **Batterie 2 (3 régimes sous-`5/8`, `100 % ℕ`)** :
    * **Régime 1 (`2 ≤ e_*`)** : `52488 * rad^12 < n^7` et `3 ≤ e_* → rad^9 < n^5` (`e = 2` Brauer, `e = 3` Hagis–McDaniel cubique, `4 ≤ e` avec `C_max = 22` à `10^17`) ;
    * **Régime 2 (H2 `3 ≤ f`, ZÉRO `N_MIN`)** : `469 * rad^18 < n^11` (`403`), `935 * rad^18 < n^11` (`116467`), **`1020 * rad^18 < n^11`** (`1402843`, **`> 6.3×`** plus fort que `161`) ;
    * **Régime 3 (`P.p^2 ≤ P.m`, tous `α`, ZÉRO `N_MIN`)** : **`759375 * rad^5 < n^3`**.
  - **Batterie 3 (Audit exhaustif `C * rad^8 < n^5` à `N_MIN = 10^17`)** : toutes les branches vérifiées (`5 ≤ α`, `H1`, `H2a`, `H2b f = 3 / f ≥ 4`, `C1` [`11 250` déjà prouvé en V2], `C2 q < 17`, `C2 non-(2d-iii, e_t ≥ 2)`, `C2(2d-iii) e_t = 2, 3, 4, 5+`), incluant le **kill pur `ℕ` de `C2(2d-iii) e_t = 4, t = 3`** (`σ(3^8) = 13 · 757`, aucun premier `q ∈ [17, 2 r₂)` ne divise `r₂² + r₂ + 1`) ⇒ **minimum global exact `C_max = 3 267`** (`3 072`, `2 048`, `1 024` passent tous avec marge).
  - **Batterie 4 (Parfaits pairs & seuil `8128`)** : parfaits `≤ 10000` = `[6, 28, 496, 8128]`, témoins composés `O(1)` pour `k + 1 ∈ {8..12}`, **`8192 * rad(n)^8 < n^5`** pour tout parfait pair `> 8128` (`k + 1 ≥ 13`), et optimalité exacte `Nat.Perfect 8128 ∧ radical 8128 = 254 ∧ 2 * 254^8 < 8128^5 < 3 * 254^8`.
  - **Batterie 5 (Mur LP exact `5/8` dans `ℚ`)** : énumération exacte des sommets sur les 9 parois multiplicatives confirmant `max x_rad = 5/8` simultanément sur **H2a** `(1/3, 1/3, 1/6, 1/24, 5/8)` et **C1/C2** `(1/4, 3/8, 1/8, 1/8, 5/8)` + diagnostic du double mur `T18`.
  - **Batterie 6 (`descartesSpoof`)** : viole `403 / 116467 / 1402843`, viole `3072 * rad^8 < n^5` sur `F` (`3072 * 3003^2 < 22021^3`), viole Régime 3 même sur le vrai `rad(N) = 3480477`, tout en passant honnêtement `3072 * rad(N)^8 < N^5` (`≈ 14 342.6`) et `1020 * rad(N)^18 < N^11`.
- **`[RÉFUTÉ + CONTRE-EXEMPLE]`** :
  - **Améliorer l'exposant sous `5/8` en injectant une meilleure constante `C * P.p^3 < n` (`403`, `116467`, `1402843`)** : **réfuté** par le double mur LP `ℚ` (Batterie 5 : la pente logarithmique reste `3 * xp ≤ 1` ; gain purement multiplicatif `1 → 3 072`).
  - **Contraposée `P.m ≤ 15 * P.p → 2 ≤ v_q(m)` via `1402843 / 7082`** : **réfutée** (`7082 * 15² = 1 593 450 > 1 402 843`), le seuil entier maximal exact est **`14`** (`7082 * 14² = 1 388 072 < 1 402 843`).
  - **Réutiliser `hviol_core` (`7^3 = 343`) de `V2` pour `3072 * N^5 < F^8` sur `descartesSpoof`** : **réfuté** (`343 < 3072`), corrigé en `O(1)` par `3072 * 3003^2 < 22021^3`.
  - **Utilisation de `by decide` sur entiers `> 100` ou `nlinarith` nu dans un contexte `Finset.prod`** : **rejeté par Lean `v4.37.0`** (`IMP-04`, timeout `whnf`/`isDefEq`), remplacé par `by norm_num` et `Nat.mul_le_mul` + `omega` ; dépréciations `Finsupp.{add,smul}_apply` (`IMP-05`) remplacées par `add_apply` / `smul_apply`.

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **DAG prêt-à-formaliser (`T15b` — `RadicalRegimeTightV3.lean`)** : [sprint_27_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_27_trackB_dag.md) (`213` l.) — statut **`[ESQUISSE COMPLÈTE]`** *(non encore `[PROUVÉ LEAN]` tant que Track A n'a pas créé `strategy/Strategy/Proofs/RadicalRegimeTightV3.lean` et passé `lake build` + `#print axioms`)* :
  - **4/4 sondes Lean `v4.37.0` lecture seule PASS (`lake env lean --stdin -DwarningAsError=true`, `0 sorry`, `0 warning`)** :
    * [sprint_27_trackB_radical_v3_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_27_trackB_radical_v3_lean_probes.py) : **SONDE 1 PASS (`6.82 s`)** (`hagis_mcdaniel_cubic_three_mul_q_sq_rad_le`, `403 / 116467 / 1402843`, `P.m ≤ 14 * P.p`), **SONDE 2 PASS (`4.74 s`)** (3 régimes sous-`5/8` : `52488 * rad^12 < n^7`, `rad^9 < n^5`, `1020 * rad^18 < n^11`, `759375 * rad^5 < n^3`), **SONDE 4 PASS (`4.71 s`)** (`8192 * rad^8 < n^5` + optimalité `8128`, certificats primaux/duaux du mur LP `ℚ` à `5/8`, `descartesSpoof` `O(1)`).
    * [sprint_27_trackB_radical_v3_lean_probe3.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_27_trackB_radical_v3_lean_probe3.py) : **SONDE 3 PASS (`7.58 s`)** (`branch_H_3072_probe`, `c2_2diii_et_ge_two_3072_probe` incluant le kill `t = 3`, `alpha_ge_five_and_c1_3072_probe`).
  - Architecture complète de `strategy/Strategy/Proofs/RadicalRegimeTightV3.lean` (~980 l., Blocs 0–4, `10` théorèmes publics, `100 % ℕ` + `ℚ` uniquement pour `Thm 9`, zéro `ℝ`, `0 instance`, seul raccordement restant ~240 l. pour `odd_perfect_radical_tight_of_case_C2_v3`), avec 5 pièges API Lean `v4.37.0` captés et éliminés.
- **Frontières ouvertes (`[CONJECTURE / NON PROUVÉ]`)** :
  - **`T18`** (`rad(n) < n^(5/8 - δ)` inconditionnel) : mur structurel double `H2a` + `C1/C2` prouvé dans `ℚ` (Section 5 de `sprint_27_trackB_dag.md` et `reports/sprint_27_blockers.md`).
  - **`T17`** (`e₀ = 1, 1 < g` : `14` survivants `ω(d) = 3` + `5` survivants `ω(d) = 4`) et suppression de `(K_d, K_p)` dans `JointRadicalBoundStmt`.
- **Track C** : non activé séparément sur ce sprint (aucun fichier `sprint_27_trackC*`).

---

## 4. Gain réel par rapport au sprint précédent

- **Clôture complète de `T15a` (`status = proved`, `[PROUVÉ LEAN]`)** : `Strategy.Proofs` passe de `53` à **`54` modules** et `lake build` passe de `7 819` à **`7 821` jobs** (`+1 695` lignes Lean, `+1` `@[expose] def`, `+10` théorèmes publics `100 %` prouvés sans `sorry` ni `instance`).
- **Abaissement définitif du plafond Volet B à `e₀ = 1` (`k ≤ K_d`)** : l'hypothèse `e₀ = 2` sous `JointRadicalBoundStmt` seul est intégralement éliminée en Lean 4 pour tout `k`, portant à **`2/3` pré-requis `[PROUVÉ LEAN]`** la consolidation **`T16` (`AssemblyStatusV7.lean`)** (`T13a` Passe 2 + `T15a`), avec pont `V7-Bridge` validé contre `AssemblyStatusV6.lean`.
- **Déblocage clé-en-main de `T15b` (`RadicalRegimeTightV3.lean`) avec dépassement massif des objectifs** : Track B livre 6/6 batteries exactes PASS + 4/4 sondes Lean PASS dépassant chaque levier du backlog (`1402843/7082` & `P.m ≤ 14 * P.p`, `1020 * rad^18 < n^11` sans `N_MIN`, **`3072 * rad^8 < n^5`** [`3×` mieux que `1024`, `3 072×` mieux que `V2`] via kill pur `ℕ` `t = 3`, `8192 * rad^8 < n^5` + optimalité `8128`, 3 régimes sous-`5/8`, et certificats LP `ℚ` du double mur `5/8` pour `T18`), mettant **`T16` (`AssemblyStatusV7.lean`) à portée `3/3` complète dès le Sprint 28**.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 28)** : **`T15b`** (`strategy/Strategy/Proofs/RadicalRegimeTightV3.lean`, ~980 l., Blocs 0–4 déjà validés par 4/4 sondes Lean — 1 passe rapide depuis [sprint_27_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_27_trackB_dag.md)) suivi de **`T16`** (`strategy/Strategy/Proofs/AssemblyStatusV7.lean`, réunissant **`3/3` pré-requis `[PROUVÉ LEAN]`** : `KanoldUniformExponents` + `LockCEoTwoComplete` + `RadicalRegimeTightV3` ; ou `T16` en Sprint 29 si budget d'audit serré).
- **Track B (Sprint 28)** : **`T17`** (`LockCEoOneDeep.lean`) — produire le DAG prêt-à-formaliser (avec vérification SymPy et sondes Lean `--stdin`) pour **100 % de `e₀ = 1, g = 1`** (tous `k ≥ 2`, vacuité pure `ℕ` déjà validée) + les `13` sous-cas `e₀ = 1, 1 < g` déjà fermés au LP exact, et rechercher des obstructions arithmétiques anti-*spoof* sur les `14` survivants quadratiques `ω(d) = 3`.
