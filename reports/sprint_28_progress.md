# Rapport d'avancement — Sprint 28 (Cycle 54 — Track A)

- **Horodatage** : `2026-12-18T21:13+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = 9e27073`)
- **Voies actives** : Track A (Lean `xhigh` — `T15b` `RadicalRegimeTightV3.lean`) | Track B (session parallèle hors périmètre de vérification Track A)
- **Statut compilation Lean** : **`statut Lean = 1` (SUCCÈS)** — `lake build` (**`7 823` jobs, `exit 0`**, `0` avertissement inattendu, `-DwarningAsError=true` **`exit 0`** sur `RadicalRegimeTightV3.lean`, `Strategy/Proofs.lean`, `Strategy.lean` et `PerfectNumber.lean`, **`55` modules** dans `Strategy.Proofs`, `0` `sorry` nouveau hors les 2 conjectures ouvertes `OddPerfect.lean:16-17` et `EvenPerfect.lean:70-71`, `0` `instance` dans le nouveau module [`IMP-06`], **`10/10` `#print axioms` = `[propext, Classical.choice, Quot.sound]`**, `inferInstance` `PASS`, Gate 1 [`teamwork_test_writer`] & Gate 2 [`teamwork_reviewer` / `proof-auditor`] **`PASS`**)

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Jalon clôturé (`T15b`)** : [RadicalRegimeTightV3.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV3.lean) (**`2 702` lignes**, **`10` théorèmes publics** sur Blocs 0–4, `100 % ℕ` + `ℚ` uniquement pour les certificats LP du Bloc 4, zéro `ℝ`, `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `0 instance` [`IMP-06`]), exporté à [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean#L57) (`public import Strategy.Proofs.RadicalRegimeTightV3`), verdict Gate 1 (`teamwork_test_writer`) & Gate 2 (`teamwork_reviewer` / `proof-auditor`) : **`PASS`**.
  - **Bloc 0 (`1` théorème public + auxiliaires privés `_rrt3`)** :
    1. `hagis_mcdaniel_cubic_three_mul_q_sq_rad_le` (`P.m / radical P.m ≠ q ^ 2 ∧ 3 * q ^ 2 * radical n ≤ P.p * P.m` pour `v_q(m) = 3`).
  - **Bloc 1 (`2` théorèmes publics — chaîne unifiée `403 / 116467 / 1402843`)** :
    2. `alpha_one_euler_gen_exp_one_index_and_ratio_bounds` (`403 * q^2 ≤ P.index`, `403 * P.p^2 < 3 * P.m^2`, `403 * P.p^3 < 3 * n`, `116467 * P.p^2 < 614 * P.m^2`, `116467 * P.p^3 < 614 * n`, **`1402843 * P.p^2 < 7082 * P.m^2`**, **`1402843 * P.p^3 < 7082 * n`**) ;
    3. `alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p` (**`P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q`** et `2 * P.m ≤ 27 * P.p → 2 ≤ P.m.factorization q`).
  - **Bloc 2 (`3` théorèmes publics — 3 régimes sous-`5/8` inconditionnels en pur `ℕ`)** :
    4. `odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two` (`52488 * (radical n)^12 < n^7` et `3 ≤ P.m.factorization q → (radical n)^9 < n^5`) ;
    5. `odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three` (`1020 * (radical n)^18 < n^11 ∧ 935 * ... ∧ 469 * ... ∧ 161 * ...`, **zéro `N_MIN`**) ;
    6. `odd_perfect_radical_three_fifths_of_p_sq_le_m` (`P.p^2 ≤ P.m → 759375 * (radical n)^5 < n^3`, tous `α`, **zéro `N_MIN`**).
  - **Bloc 3 (`2` théorèmes publics — relèvement global `3072` & seuil optimal `8128 < n`)** :
    7. `odd_perfect_radical_pow_eight_tight_v3` (**`3072 * (radical n)^8 < n^5 ∧ 2048 * (radical n)^8 < n^5 ∧ 1024 * (radical n)^8 < n^5`** pour tout parfait impair, incluant le kill pur `ℕ` de `t = 3, e_t = 4` en `C2(2d-iii)` via `σ(3^8) = 13 * 757`) ;
    8. `perfect_radical_pow_eight_tight_v3_all_perfect` (`8192 * (radical n)^8 < n^5` pour tout parfait pair `> 8128` et pour tout `13 ≤ k` avec `2^k - 1` premier, `3072 / 2048 / 1024 * (radical n)^8 < n^5` pour tout parfait `> 8128`, et optimalité exacte `Nat.Perfect 8128 ∧ radical 8128 = 254 ∧ 2 * (radical 8128)^8 < 8128^5 ∧ 8128^5 < 3 * (radical 8128)^8`).
  - **Bloc 4 (`2` théorèmes publics — Mur LP exact `5/8` dans `ℚ` & filtre anti-*spoof* `O(1)`)** :
    9. `klurman_five_eighths_lp_wall_exact_certificates` (certificats duaux `≤ 5/8` et primaux `= 5/8` dans `ℚ` sur H2a `(1/3, 1/3, 1/6, 1/24, 5/8)` et C1/C2 `(1/4, 3/8, 1/8, 1/8, 5/8)`) ;
    10. `descartesSpoof_radical_regime_tight_v3_filter` (violation des 3 ratios `403 / 116467 / 1402843`, `3072 * N^5 < F^8`, `N^3 < 759375 * (radical N)^5`, et vérification honnête sur `radical N = 3480477`).
  - **Vérification `#print axioms` & `inferInstance` (Gate 1 & Gate 2)** :
    - `10/10` théorèmes publics dépendent exclusivement de `[propext, Classical.choice, Quot.sound]` ;
    - `inferInstance` vérifié sans collision (`GoalNoOddPerfectBelow (10 ^ 17)`, `GoalDrisTwoThirdsBound`, `AssumeSylvesterOmegaGeFive`).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)

- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`teamwork_challenger` / `computational-prober` Sprint 28) :
  - `PYTHONDONTWRITEBYTECODE=1 python3 proofs_or_notes/scripts/sprint_27_trackB_radical_v3_verify.py` (`exit 0`, **`2.696 s` interne / `3.00 s` wall-clock**, **6/6 batteries PASS**, arithmétique exacte `int` / `Fraction` / `SymPy`, **zéro `float`**) + audit exhaustif de toutes les branches de `case_C2_3072_rrt3` confirmant **`C_max = 3 267 > 3 072`** (avec `3 072`, `2 048`, `1 024` tous valides avec marge à `N_MIN = 10^17`).
  - `PYTHONDONTWRITEBYTECODE=1 python3 proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py` (`exit 0`, **`0.52 s` interne / `0.86 s` wall-clock**, **4/4 batteries PASS**, **zéro `float`**).
- **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (confirmé numériquement et structurellement) :
  - Contraposée `P.m ≤ 15 * P.p → 2 ≤ v_q(m)` via `1402843 / 7082` : **réfutée** (`7082 * 15² = 1 593 450 > 1 402 843`) ; le seuil entier maximal exact est **`14`** (désormais `[PROUVÉ LEAN]` dans `alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p`).
  - Abaisser l'exposant global sous `5/8` par les seules parois multiplicatives connues (`C * P.p^3 < n`, etc.) : **réfuté** par le double mur LP `H2a` + `C1/C2` à `x_rad = 5/8` (désormais `[PROUVÉ LEAN]` dans `klurman_five_eighths_lp_wall_exact_certificates`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **Workspace parallèle Track B (`proofs_or_notes/scripts/sprint_28_trackB_*.py`)** : géré par la session parallèle Track B et le consolidateur ; ces scripts sont hors du périmètre de vérification de Track A (aucune assertion non vérifiée n'est formulée à leur sujet dans le présent rapport Track A).
- **Préparation immédiate de `T16` (`AssemblyStatusV7.lean`)** : la clôture de `T15b` porte désormais à **`3/3` pré-requis `[PROUVÉ LEAN]`** l'ensemble des dépendances de `T16` (`T13a` Passe 2 `KanoldUniformExponents` + `T15a` `LockCEoTwoComplete` + `T15b` `RadicalRegimeTightV3`). Par application stricte de la marge d'audit `IMP-11` (`>= 5 min`), l'implémentation de `AssemblyStatusV7.lean` est différée au Sprint 29 Track A (`T16` reste `todo`, `sprints_bloques = 0`).

---

## 4. Gain réel par rapport au sprint précédent

- **Clôture complète de `T15b` (`status = proved`, `[PROUVÉ LEAN]`)** : `Strategy.Proofs` passe de `54` à **`55` modules** et `lake build` passe de `7 821` à **`7 823` jobs** (`+2 702` lignes Lean, `+10` théorèmes publics `100 %` prouvés sans `sorry` ni `instance`).
- **Relèvement inconditionnel `×3 072` de la borne radicale globale** : `(radical n)^8 < n^5` (`RadicalRegimeTightV2`) est relevé à **`3072 * (radical n)^8 < n^5`** (avec `2048` et `1024`), accompagné de **`8192 * (radical n)^8 < n^5`** pour tout parfait pair `> 8128` et d'une preuve formelle d'optimalité exacte en `8128` (`2 * 254^8 < 8128^5 < 3 * 254^8`), de la chaîne `403 / 116467 / 1402843` (`P.m ≤ 14 * P.p → 2 ≤ v_q(m)`), des 3 régimes sous-`5/8` (`7/12`, `11/18` à `1020`, `3/5` à `759375`), et de la formalisation en `ℚ` du double mur LP `5/8` (`klurman_five_eighths_lp_wall_exact_certificates`).
- **`T16` (`AssemblyStatusV7.lean`) débloqué à `3/3` pré-requis `[PROUVÉ LEAN]`** : prêt pour assemblage direct en début de Sprint 29 Track A.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 29)** : **`T16`** (`strategy/Strategy/Proofs/AssemblyStatusV7.lean`, 8 théorèmes publics + 6 prédicats `@[expose]`, unifiant `KanoldUniformExponents` + `LockCEoTwoComplete` [`V7-Bridge` abaissant le plafond Volet B à `e₀ = 1`] + `RadicalRegimeTightV3` [`3072 * rad^8 < n^5` + `8128 < n` + `1402843/7082` + 3 régimes sous-`5/8`]).
- **Track B (Sprint 29)** : **`T17`** (`LockCEoOneDeep.lean`) / **`T19`** (`> 10^17` via `3072 * rad^8 < n^5`) / **`T18`** (selon la consolidation Track B parallèle).
