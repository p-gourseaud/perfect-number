# Rapport d'avancement — Sprint 34 (Cycle 60)

- **Horodatage** : `2026-12-18T23:59+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = 9e3a0a4`)
- **Voies actives** : Track A (Lean `xhigh` — **`T18`** `RadicalRegimeTightV4.lean`, Blocs 0–4) | Track B (Math+SymPy `xhigh` — **`T19`** `LockBGeneralAlphaDeep.lean`, DAG + batteries exactes + sondes Lean, arrêt par `print_timeout 25m0s` `code=3`)
- **Statut compilation Lean** : **`statut Lean = 1` (VALIDÉ par le contrôle hôte)** — `lake build` (`7 827` jobs, `exit 0`, seuls les 2 `sorry` ouverts préexistants sur `OddPerfect.lean:16` et `EvenPerfect.lean:70`) + vérification ciblée `lake env lean` sur `strategy/Strategy/Proofs/RadicalRegimeTightV4.lean` (`OK`, `0` primitive interdite `sorry`/`axiom`/`admit`/`unsafe`/`native_decide`, `0` `instance` [`IMP-06`], signatures protégées intactes). *Note d'audit* : l'export `public import Strategy.Proofs.RadicalRegimeTightV4` dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) (encore à `57` modules) et l'audit indépendant `proof-auditor` (`-DwarningAsError=true` + `#print axioms` sur tous les théorèmes publics) restent à exécuter après ajout du Bloc 5 au Sprint 35.

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Piste `T18` — Passe 1 (`in-progress`, Blocs 0–4 complets)** : [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) (**`5 044` lignes**, **`16` théorèmes publics**, `100 % ℕ` / `ZMod`, `0` `ℝ`, `0` `sorry`, `0` `axiom`, `0` `admit`, `0` `unsafe`, `0` `native_decide`, `0` `instance` [`IMP-06`]) — compilé et validé par le contrôle hôte (`Sprint 34 VALIDÉ par le compilateur Lean`), en attente du Bloc 5, de l'export dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) et de l'audit `#print axioms` / `proof-auditor` :
  - **Bloc 0 (`ll. 211–328`)** :
    1. `Strategy.Proofs.euler_prime_le_3541_div_3481_mul_sq_of_gt_three` (l. 211)
    2. `Strategy.Proofs.euler_prime_mod_three_eq_one_bounds` (l. 278)
    3. `Strategy.Proofs.not_dvd_phi3_of_prime_mod_three_eq_two_v4` (l. 328)
  - **Bloc 1 (`ll. 1104–1288`, destruction du Mur Primal #1 `H2a`, zéro `10^17`)** :
    4. `Strategy.Proofs.odd_perfect_radical_thirtyone_fiftieths_of_branch_H2a` (l. 1104)
    5. `Strategy.Proofs.odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H` (l. 1288) — prouve `(radical n)^50 < n^31` sur `100 %` de `5 ≤ α ∨ Branch H` sans `10^17`
  - **Bloc 2 (`ll. 1326–2339`, fermeture `6/7` sous-branches `C2` & upgrade `C2(2d-iii)`, zéro `10^17`)** :
    6. `Strategy.Proofs.odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul` (l. 1326)
    7. `Strategy.Proofs.c1_c2_leaf_k4_and_small_p_bridge` (l. 1596)
    8. `Strategy.Proofs.odd_perfect_case_C2_dichotomy_v4` (l. 2339)
  - **Bloc 3 (`ll. 2604–3498`, descente `C1`, dichotomie `327 * K^4` & levier unique `n ≤ K^100`, zéro `10^17`)** :
    9. `Strategy.Proofs.c1_branch_a_327_k_pow4` (l. 2604)
    10. `Strategy.Proofs.odd_perfect_case_C1_dichotomy_v4` (l. 3315)
    11. `Strategy.Proofs.odd_perfect_radical_master_dichotomy_v4` (l. 3425)
    12. `Strategy.Proofs.odd_perfect_radical_single_lever_v4` (l. 3498)
  - **Bloc 4 (`ll. 3775–5044`, percée 3-adique Brauer-généralisée & relèvement global `> 682×` V3)** :
    13. `Strategy.Proofs.three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one` (l. 3775)
    14. `Strategy.Proofs.odd_perfect_branch_H2a_pow_eight_tight_v4` (l. 3859)
    15. `Strategy.Proofs.odd_perfect_branch_H2b_pow_eight_tight_v4` (l. 4917)
    16. **`Strategy.Proofs.odd_perfect_radical_pow_eight_tight_v4`** (l. 4953) : prouve inconditionnellement pour tout nombre parfait impair `n` :
        `2621440 * (radical n) ^ 8 < n ^ 5 ∧ 2097152 * (radical n) ^ 8 < n ^ 5` (`2^21 = 2 097 152`).
- **Sonde Lean `v4.37.0` lecture seule Track B (`T19`)** : `SONDE 2` dans [sprint_34_trackB_lean_probes_12.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probes_12.py) (`alpha_ge_five_euler_abc_four_v_param`, `reciprocity_ternary_abc_core`) validée `PASS` en `5.80 s` (`-DwarningAsError=true`) selon le DAG Track B ; les sondes `1, 3, 4, 5` sont écrites mais interrompues avant consigne finale par le timeout Track B.

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober` / Track B)

- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (100 % exact `int` / `Fraction` / `SymPy`, zéro `float` dans les assertions) :
  - [sprint_34_trackB_t19a_feasibility.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_t19a_feasibility.py) (`145` l., `exit 0`) : audit exact des seuils `T19-A` (`GoalNoOddPerfectBelow > 10^17`) montrant `3 ∤ n > 4.91 × 10^19`, mais une explosion combinatoire en `3 ∣ n` (`150` / `236` / `353` friables et `38` / `62` / `106` premiers pour `10^18` / `10^19` / `10^20`), motivant l'arbitrage vers **`T19-B`**.
  - [sprint_34_trackB_scout.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_scout.py) (`233` l., `exit 0`) : arbitrage `T19-A` vs `T19-B`, table des exposants préimages `(B1)+(B2)` à `N ∈ {24, 48, 96}` et Euler-*abc* `(4v)^(N+1)`.
  - [sprint_34_trackB_reciprocity.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_reciprocity.py) (`187` l., `exit 0`) : vérification exhaustive `Q ∈ [2..3000]` de `¬(Q^2 ∣ q^2+q+1)` pour `q ∣ Q^2 ± Q + 1` (y compris `3 ∣ Q`), et `Q ∈ [5..4999]` pour `q ∣ (Q+1)/2` et `q ∣ (Q-1)/4`.
  - [sprint_34_trackB_lockb_deep_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lockb_deep_verify.py) (`518` l., **`exit 0` en `0.224 s`**, **6/6 batteries PASS**) : identités SymPy exactes de réciprocité cyclotomique quadratique + obstruction mod `9`, Réciprocité-*abc* `3 + X^2 = 4 L p^a` absorbée dans `hB_S` (`3^75 * K(1/24)^144 ≤ B`, marge `2.08 × 10^96`, zéro hausse de `B`), préimages à `N ∈ {24, 48, 96}`, Euler-*abc* + Nagell–Ljunggren `k`, upgrade Volet B JRB `(p^α)^7 < m^4` / `(p^α)^11 < m^6` (`C_max ^ 3808`), et témoins anti-*spoof* `descartesSpoof`.
  - [sprint_34_trackB_lockb_edgecases.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lockb_edgecases.py) (`161` l., **`exit 0`**, **7/7 branches PASS**) : audit algébrique exact des branches `A–G` (`α = 5, a = 2, e = 3`, unification `77a < 29α+77`, `4 ≤ |S_p|` à `N = 48` incl. `α = 21`, `5 ≤ |S_p|` à `N = 96` dès `17 ≤ α, p ≡ 2 [3]`).
- **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (falsifications rapides Track B empêchant des impasses Lean) :
  - *Élimination `p^2 ∤ q^2+q+1` sur `q ∣ P.u` à `α = 5` par Euler-*abc* seul* : réfuté par la courbe de Pell `q^2 + q + 1 = 3 p^2` avec témoin premier exact **`p = 181, q = 313`** (`313^2 + 313 + 1 = 3 · 181^2`).
  - *Borne `Q ∤ q^2+q+1` pour `q ∣ (Q-1)/4` sans l'exception `q^2+q+1 = Q`* : réfuté par **`Q = 13, q = 3`** (`3 ∣ (13-1)/4` et `3^2 + 3 + 1 = 13`) et la famille infinie `Q = q^2 + q + 1` (`q` impair).
  - *Majoration naïve `3α - 50 ≥ α` en Volet B JRB pour `17 ≤ α`* : réfuté à **`α ∈ {17, 21}`** (`3 · 17 - 50 = 1 < 17`) ; corrigé par élévation à la puissance `17` (`17(3α - 50) = 51α - 850 ≥ α`, borne uniforme `C_max ^ 3808`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **`[ESQUISSE COMPLÈTE]`** — **`T19` (`LockBGeneralAlphaDeep.lean`)** : DAG complet prêt-à-formaliser dans [sprint_34_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_34_trackB_dag.md) (`141` l., **15 théorèmes publics** en Blocs 1–4, ~1 400–1 700 l., `0 instance`, `0 sorry`) + 3 fichiers de sondes Lean (`1 625` l. : [sprint_34_trackB_lean_probes_12.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probes_12.py), [sprint_34_trackB_lean_probes_34.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probes_34.py), [sprint_34_trackB_lean_probe_5.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probe_5.py)), livrant :
  1. **Réciprocité Cyclotomique Quadratique pure `ℕ`** (valable même si `3 ∣ Q`, relevant à `α = 5` `p^3 ∤ q^2+q+1 → p^2 ∤ q^2+q+1` et imposant `v_p(q^2+q+1) ≤ (α-2)/3` pour `3 ∣ k`) ;
  2. **Percée Réciprocité-*abc* `3 + X^2 = 4 L p^a`** (constante unifiée sans facteur `3` parasite, absorbée à **ZÉRO hausse de `B`** dans `hB_S`) ;
  3. **Resserrage Volet A de `ResLockBNot3V7` (`3 ≤ |S_p|`), `ResLockBAlphaGe17V7` (`4 ≤ |S_p|`), `ResLockBAlpha5V7` (`v_p = 2 → e_q ≤ 2`) et `p ≡ 2 [3]` (`5 ≤ |S_p|` dès `17 ≤ α`)** ;
  4. **Upgrade Volet B JRB** sur `hResC_alpha_ge5_J` (`(p^α)^8 < m^5` → **`(p^α)^7 < m^4`** pour `9 ≤ α` et **`(p^α)^11 < m^6`** pour `17 ≤ α`, `0` nouveau `Poly = 0`) + pont `V7 → V8`.
- **`[CONJECTURE / NON PROUVÉ]`** :
  - Levée inconditionnelle du levier unique `n ≤ K^100` (`C1/C2`) sous `5/8` (`T18`) ;
  - Fermeture complète de `ResLockBNot3` / `ResLockBAlphaGe17` sous `EffectiveABC` seul (sans `JointRadicalBound` ni borne `|S_p| ≤ K_p`) ;
  - Fermeture des survivants quadratiques Volet B `e₀ = 1, 1 < g, 4 ≤ ω(d)` sans `Eq_ex` et levée de la dépendance dimensionnelle `(K_d, K_p)` dans `JointRadicalBoundStmt`.

---

## 4. Gain réel par rapport au sprint précédent

- **Percée inconditionnelle Axe 4 `[PROUVÉ LEAN]` (`T18`, Blocs 0–4)** : création et compilation valide (contrôle hôte `exit 0`) de **`5 044` lignes Lean** et **`16` théorèmes publics** dans [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean), portant la constante inconditionnelle de `3 072 * rad(n)^8 < n^5` (`RadicalRegimeTightV3`) à **`2 621 440 * rad(n)^8 < n^5`** (facteur **`> 853×`** sur la constante impaire et **`> 682×`** sur `2^21 = 2 097 152`), tout en prouvant `(radical n)^50 < n^31` sur `100 %` de `5 ≤ α ∨ Branch H` (zéro `10^17`) et la réduction au levier unique `n ≤ K^100`.
- **Feuille de route Track B prête pour Sprint 35 (`T19`)** : arbitrage rigoureux `T19-B` vs `T19-A`, 5 scripts exacts validés, 3 impasses réfutées par contre-exemples exacts, et DAG complet en 15 théorèmes pour attaquer 4 des 6 verrous résiduels de `AssemblyStatusV7` à zéro hausse de `B`.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 35)** :
  1. **Clôturer `T18` (`RadicalRegimeTightV4.lean`)** : ajouter le **Bloc 5** (parfaits pairs `33 550 336 < n` & optimalité `8 589 869 056`, certificats LP `ℚ`, filtre `descartesSpoof` `> 146×`), exporter `public import Strategy.Proofs.RadicalRegimeTightV4` dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean), et passer l'audit complet `proof-auditor` (`lake build`, `-DwarningAsError=true`, `#print axioms` sur tous les théorèmes publics, `inferInstance`) ;
  2. Enchaîner si budget suffisant (ou en Sprint 36) sur **`T19` (`LockBGeneralAlphaDeep.lean`, Passe 1 Blocs 0–2)** puis consolidation **`AssemblyStatusV8.lean`** (`T17 + T18 + T19`).
- **Track B (Sprint 35)** : achever l'exécution des sondes Lean `1, 3, 4, 5` de **`T19`** (`sprint_34_trackB_lean_probes_{12,34}.py` + `probe_5.py`) puis explorer les obstructions non-LP (`ZMod` / cyclotomiques / Eisenstein) sur `4 ≤ ω(d)` en Verrou C `e₀ = 1, 1 < g` et/ou le levier `n ≤ K^100` (`C1/C2`).
