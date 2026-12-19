# Rapport d'avancement — Sprint 36 (Cycle 62)

- **Horodatage** : `2026-12-19T01:06+01:00` (`2026-12-19T00:06Z`)
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = 01e1363` + livrables Sprint 36 Track A & Track B consolidés)
- **Voies actives** :
  - **Track A** (Lean `xhigh`, `code = 0`) — Clôture **`T18`** via [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) & export dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) ;
  - **Track B** (Math+SymPy `xhigh`, `code = 0`, lecture seule sur les `.lean`) — Pré-vol **`T20` Bloc 1** (`4/4` sondes Lean `PASS`) & percée majeure **`T21`** (`LockCEoOneAllKComplete.lean`, `8/8` sondes Lean `PASS`).
- **Statut compilation Lean** : **`statut Lean = 1` (VALIDÉ par le contrôle hôte — `T18` CLOS)** — `lake build` (`7 831` jobs, `exit 0`, `0` avertissement inattendu, `0` `sorry` nouveau — seuls les `2` `sorry` préexistants sur [OddPerfect.lean](file:///home/pg/projects/perfect-number/PerfectNumber/OddPerfect.lean#L16) et [EvenPerfect.lean](file:///home/pg/projects/perfect-number/PerfectNumber/EvenPerfect.lean#L70)), vérification ciblée hôte sur `Strategy/Proofs.lean` et `RadicalRegimeTightV4Close.lean` (`OK`), `-DwarningAsError=true` `exit 0`, **`19/19` `#print axioms` = `[propext, Classical.choice, Quot.sound]`**.

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Clôture complète de `T18` (`RadicalRegimeTightV4.lean` + `RadicalRegimeTightV4Close.lean` + export `Strategy/Proofs.lean`) — `[PROUVÉ LEAN]` (`PASS`)** :
  - **Module principal préexistant (intact depuis `a6ef7b8`)** : [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) (**`5 044` lignes, Blocs 0–4, `16` théorèmes publics**, `git diff` vide, `.olean` inchangé, `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `0 instance` [`IMP-06`], `100 % ℕ` sans `ℝ`) :
    - Bloc 0 (`euler_prime_le_3541_div_3481_mul_sq_of_gt_three`, `euler_prime_mod_three_eq_one_bounds`, `not_dvd_phi3_of_prime_mod_three_eq_two_v4`) ;
    - Bloc 1 (`odd_perfect_radical_thirtyone_fiftieths_of_branch_H2a`, `odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H` : destruction inconditionnelle de `H2a` sous `rad^50 < n^31`) ;
    - Bloc 2 (`odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul`, `c1_c2_leaf_k4_and_small_p_bridge`, `odd_perfect_case_C2_dichotomy_v4`) ;
    - Bloc 3 (`c1_branch_a_327_k_pow4`, `odd_perfect_case_C1_dichotomy_v4`, `odd_perfect_radical_master_dichotomy_v4`, `odd_perfect_radical_single_lever_v4` : dichotomie maîtresse & levier unique `n ≤ K^100 → rad^50 < n^31`) ;
    - Bloc 4 (`three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one`, `odd_perfect_branch_H2a_pow_eight_tight_v4`, `odd_perfect_branch_H2b_pow_eight_tight_v4`, **`odd_perfect_radical_pow_eight_tight_v4`** : `2 621 440 * (radical n)^8 < n^5 ∧ 2 097 152 * (radical n)^8 < n^5` inconditionnel sur tout parfait impair).
  - **Module compagnon de clôture (nouveau)** : [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (**`411` lignes, Bloc 5, `2` helpers privés** `even_perfect_decomp_v4c` / `sigma_gt_succ_of_proper_dvd_v4c` + **`3` théorèmes publics**, `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `0 instance` [`IMP-06`], `100 % ℕ` et `ℚ` sans `ℝ`) :
    1. **`Strategy.Proofs.perfect_radical_pow_eight_tight_v4_all_perfect`** : étend `2^21 = 2 097 152 * (radical n)^8 < n^5` à **tous les nombres parfaits `33 550 336 < n`** (Mersenne `17 ≤ k`, pairs via décomposition d'Euclide–Euler + élimination `k ∈ {13, 14, 15}`, impairs via `odd_perfect_radical_pow_eight_tight_v4`), avec optimalité duale exacte en `33 550 336 = 2^12 * 8191` et `8 589 869 056 = 2^16 * 131071` (`2^21` maximal) ;
    2. **`Strategy.Proofs.klurman_v4_lp_wall_and_h2a_broken_certificates`** : certificats LP primaux & duaux exacts `100 % ℚ` brisant le mur `H2a` à `31/50` (`6` cas `1a..2c` : `28/46, 31/50, 31/50, 26/44, 31/52, 32/52 ≤ 31/50`) et quantifiant le mur simple `C1/C2` à `5/8` face au levier unique (`123/200 < 31/50 < 5/8`) ;
    3. **`Strategy.Proofs.descartesSpoof_radical_regime_tight_v4_filter`** : filtre anti-*spoof* `O(1)` direct sur `descartesSpoof` (`198585576189`, `rad = 3480477`, vérifiant `146 * N^5 < 2^21 * (radical N)^8` et `(radical N)^50 < N^31 < F^50`).
  - **Export** : [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) (**`61` lignes**, `public import Strategy.Proofs.RadicalRegimeTightV4` & `public import Strategy.Proofs.RadicalRegimeTightV4Close`, portant `Strategy.Proofs` à **`59` modules**).
  - **Verdicts d'audit (Gate 1 + Gate 2 `proof-auditor` / `computational-prober` + contrôle hôte) — `PASS`** :
    - `lake build` : **`7 831` jobs**, `exit 0`, `0` avertissement inattendu ;
    - `lake env lean -DwarningAsError=true` sur `RadicalRegimeTightV4Close.lean`, `Strategy/Proofs.lean`, `Strategy.lean`, `PerfectNumber.lean` : `exit 0` ;
    - `grep` primitives interdites & `^instance` : `0` occurrence ; `git diff -- strategy/Strategy/Proofs/RadicalRegimeTightV4.lean` : vide ;
    - **`19/19` `#print axioms`** (`16` dans `RadicalRegimeTightV4` + `3` dans `RadicalRegimeTightV4Close`) : strictement `[propext, Classical.choice, Quot.sound]` ; **`3/3` `inferInstance`** : `PASS`.

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)

- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (arithmétique exacte `int` / `Fraction` / `SymPy`, ZÉRO `float`) :
  - **Track A (`T18`)** : [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (`exit 0`, `0.037 s` / `0.045 s`, **6/6 batteries PASS**) + vérification différentielle indépendante SymPy / `Fraction` en Gate 2 (`6` identités LP `H2a`, témoin `5/8`, `123/200 < 31/50 < 5/8`, `33 550 336` / `8 589 869 056`, `descartesSpoof`).
  - **Track B (`T21`)** : [sprint_36_trackB_t21_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t21_exact_verify.py) (`exit 0`, `0.179 s`, **5/5 batteries PASS**, zéro `float`) : `7/7` identités SymPy exactes à `η = 1/60`, 4 sous-cas entiers (`q₀ < 2^20 M^8`, `rad(d) < 2^44 M^18`), **`22 621`** configurations combinatoires `k = 1..5` (incluant `rest = ∅` et `V_out = ∅`), et filtre `descartesSpoof`.
  - **Track B — Sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`, non encore promues dans `strategy/`)** :
    - [sprint_36_trackB_t20_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t20_lean_probes.py) (`exit 0`, `11.99 s`, **`4/4` théorèmes `T20` Bloc 1 compilés**, `523` l., `0` avertissement, `0 sorry`, **`4/4` `#print axioms` = `[propext, Classical.choice, Quot.sound]`**) ;
    - [sprint_36_trackB_t21_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t21_lean_probes.py) (`exit 0`, `17.33 s`, **preuve complète bout en bout `T21` de `1 535` l.**, `2` `@[expose] def` + `8` théorèmes publics, `0` avertissement, `0 sorry`, `0 instance`, `2/2` `rfl` PASS, **`8/8` `#print axioms` = `[propext, Classical.choice, Quot.sound]`**).
- **`[RÉFUTÉ + CONTRE-EXEMPLE]`** :
  - `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` : réfuté par **`8 589 869 056 = 2^16 * 131071`** (`n^5 < 2 097 201 * rad^8 < 2^22 * rad^8`, prouvant `2^21` optimal — vérifié numériquement et prouvé Lean dans `T18`).
  - Survivants quadratiques `k = 5` de Sprint 35 (`W1`, `W2`, `S1`) dès que `g` est conservé dans `stdDPoint` (`g^20 B^19 ≤ (2M)^20 q₀^21`) : détruits exactement par `W1 = 17/6 > 1`, `W2 = 5/2 > 1`, `S1 ≥ 1 + 3α₂ > 1` (rendant obsolètes les Blocs 2–4 cas-par-cas `ω(d) = 4` de `T20`).
  - Borne uniforme en `k` via `BakerExplicitABCStmt` sur l'unique équation `Eq2` à `e₀ = 1` : réfutée car `c₀ ≈ g q₀^3` alors que `rad(a₀ b₀ c₀) ≥ a₀ q₀ (q₀ - 1) ≈ g q₀^3 ≥ c₀` (qualité *abc* `< 1` même à `ω = 3`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

*(Rappel d'intégrité : Track B étant strictement lecture seule sur `strategy/`, ses livrables — y compris les sondes `--stdin` validées — portent le statut `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` jusqu'à leur formalisation et leur `lake build` dans `strategy/` par Track A.)*

- **`[ESQUISSE COMPLÈTE]`** — **Percée majeure `T21` (`LockCEoOneAllKComplete.lean`) & pré-vol `T20` Bloc 1** dans [sprint_36_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_36_trackB_dag.md) :
  1. **Pré-vol `T20` Bloc 1 (`4/4` sondes Lean `PASS`, `11.99 s`)** : `super_cyclotomic_reciprocity_pure_nat` (`q^b * q₀^(2a) < q^(4e+2)`, constante `1`), `general_cyclotomic_reciprocity_sq_dvd_pure_nat`, `modular_bound_of_dvd_phi3_add_cofactor_general_e`, et `lock_c_any_k_all_extra_prime_power_nielsen_bound` (`EffectiveABC` seul, `0 Poly = 0`, tout `k`).
  2. **Percée `T21` (`LockCEoOneAllKComplete.lean`, `1 535` l. Lean déjà validées en `17.33 s` en sonde, `2` `@[expose] def` + `8` thms publics, 1 seule passe)** :
     - En conservant le cofacteur `g` dans `g * P.p < 2 * q₀^(2e₀)` (jeté à [LockCJointRadical.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCJointRadical.lean#L338-L344)), obtient à `η = 1/60` en puissances entières pures **`g^20 B^19 ≤ (2M)^20 q₀^21`** (`stdDPoint`, `Fin k`) et **`B^19 r^(19(2e_r-1)) ≤ (2M)^20 q₀^21`** (`stdDExtraPoint`, `Fin (k+1)`) ;
     - Ferme **`100 %` de Cas B `e₀ = 1`** (`rad(P.index) < 2^44 M^18`) puis **`100 %` de `P.α = 1 ∧ e₀ = 1`** (avec `T17-D` pour Cas A) pour **TOUT `k : ℕ`**, **TOUT `g ≥ 1`**, **TOUS `e_j ≥ 1`** ;
     - Livre la **clôture globale `odd_perfect_bounded_omega_d_complete_of_joint_radical`** : sous `JointRadicalBoundStmt` seul, pour **tout `K_d : ℕ`**, **100 %** des nombres parfaits impairs vérifiant **`omega P.index ≤ K_d`** (tous `P.α ≥ 1`, tous `e₀ ≥ 1`, tous `g ≥ 1`, tous `ω(v_out)`) hors hypersurfaces propres vérifient `n < B(K_d)` (**zéro `Poly_plane`**, **zéro verrou résiduel pour `ω(d) ≤ K_d`**, renforcement strict de Dickson–Nielsen `ω(n) ≤ K`) ;
     - Livre le pont **`assembly_v7_volet_b_all_k_bridge`** alignant **5/5** verrous Volet B sur l'unique frontière `K_d < omega P.index`.
  3. **Prêt Track A (inchangé depuis Sprint 35)** : **`T19` (`LockBGeneralAlphaDeep.lean`)** dans [sprint_34_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_34_trackB_dag.md) (`15` théorèmes publics, `5/5` sondes Lean `-DwarningAsError=true PASS`).
- **`[CONJECTURE / NON PROUVÉ]`** (frontières mathématiques ouvertes restantes) :
  - **Volet B (`JointRadicalBoundStmt`)** : unique mur résiduel global **`K_d < omega P.index`** (`ω(d) → ∞`, dépendance de `C(k, η)` et `Poly_k` en `k`) ;
  - **Volet A (`EffectiveABC` seul, `0 Poly = 0`)** : fermeture de `ResLockBNot3` / `ResLockBAlphaGe17` et nouvelles strates de `ResLockCOmegaGe3GGt1V7` sans `JointRadicalBoundStmt` ;
  - **Axe 4 inconditionnel** : levée du levier unique `n ≤ K^100` sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` (`rad^50 < n^31` sous `5/8`).

---

## 4. Gain réel par rapport au sprint précédent

- **Clôture Lean complète de `T18` & levée du rollback Sprint 35** : `sprints_bloques : 1 → 0`, **`T18` passe à `proved`** sans recompiler [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) ; la constante globale sur les parfaits impairs bondit de `3 072` à **`2 621 440`** (et **`2^21 = 2 097 152`** optimal pour tout parfait `33 550 336 < n`), le mur `H2a` est détruit sous `31/50`, et `Strategy.Proofs` atteint **`59` modules** (`7 831` jobs, `19/19` `#print axioms` purs).
- **Saut stratégique majeur en Track B (`ω(d) = 4` → TOUT `k = ω(d) ≤ K_d`)** : le blocage `k = 5` de Sprint 35 est pulvérisé et l'approche cas-par-cas `T20` Blocs 2–4 (`ω(d) = 4`) est **supersédée** par **`T21`** (`LockCEoOneAllKComplete.lean`), qui ferme **`100 %` de `OddPerfect` pour tout `omega P.index ≤ K_d`** sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`), avec `1 535` lignes Lean déjà validées bout en bout en `17.33 s` en sonde.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 37)** :
  1. Formaliser **`T19` (`strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean`)** en 2 passes atomiques (`5/5` sondes Lean déjà `PASS`) ;
  2. Formaliser directement **`T21` (`strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean`)** en **1 seule passe** (code déjà validé en `17.33 s` dans [sprint_36_trackB_t21_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t21_lean_probes.py), plus éventuellement **`T20` Bloc 1** dans un module léger `CyclotomicReciprocityAndPurePower.lean` pour les 4 outils pure `ℕ` / Volet A) — **ne pas dépenser 2 sprints sur les Blocs 2–4 `ω(d) = 4` de `T20`** ;
  3. Consolider **`AssemblyStatusV8.lean`** (`T17 + T18 + T19 + T21` : clôture `100 %` `ω(P.index) ≤ K_d` en Volet B, 5/5 verrous alignés sur `K_d < omega P.index`).
- **Track B (Sprint 37)** : pivoter hors `ω(d) ≤ K_d` Volet B vers les 3 fronts ouverts à plus fort levier :
  1. **Volet A (`EffectiveABC` seul, `0 Poly = 0`)** : exploiter `T20` Bloc 1 + Réciprocité Cyclotomique Quadratique (`T19`) sur `ResLockCOmegaGe3GGt1V7` (`ω(d) = 3`) et `ResLockBAlpha5V7` (`v_p = 2, e_q ∈ {1, 2}`) ;
  2. **Axe 3 inconditionnel (`KanoldUniformExponents` Passe 3)** : élimination complète de `e_q ∈ {6, 8, 10}` (`M^{12}, M^{16}, M^{20}`) en `100 % ℕ` via `powModFuelK6` ;
  3. **Axe 4 inconditionnel** : feuille résiduelle `C1 / C2(2d-iii, e_t = 1)` (au-delà de `2^21 * rad(n)^8 < n^5` ou levier `n ≤ K^100`).
