# Rapport d'avancement — Sprint 37 (Cycle 63)

- **Horodatage** : `2026-12-19T01:29+01:00` (`2026-12-19T00:29Z`)
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = 398b109` + livrables Sprint 37 Track A)
- **Voies actives** :
  - **Track A** (Lean `xhigh`, formalisation & intégration `M1 + M2 + M3`) : **`T19`** ([LockBGeneralAlphaDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean)) & **`T21`** ([LockCEoOneAllKComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean)) + export dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) ;
  - **Track B** (exploration en parallèle — scripts `sprint_37_trackB_*` non audités ni promus ici).
- **Statut compilation Lean** : **`PASS` (Gate 1 + Gate 2 `proof-auditor` & `computational-prober` validés)** — `lake build` (`7 835` jobs, `exit 0`, `0` avertissement inattendu, `0` `sorry` nouveau — seuls les `2` `sorry` préexistants sur [OddPerfect.lean](file:///home/pg/projects/perfect-number/PerfectNumber/OddPerfect.lean#L16) et [EvenPerfect.lean](file:///home/pg/projects/perfect-number/PerfectNumber/EvenPerfect.lean#L70)), `61` modules dans `Strategy.Proofs`, `-DwarningAsError=true` `exit 0` sur les `5/5` fichiers vérifiés (`LockBGeneralAlphaDeep.lean`, `LockCEoOneAllKComplete.lean`, `Strategy/Proofs.lean`, `Strategy.lean`, `PerfectNumber.lean`), **`23/23` `#print axioms` = `[propext, Classical.choice, Quot.sound]`**, `2/2` contrôles `rfl` `PASS`, `3/3` `inferInstance` `PASS`, `grep` `Strategy` dans `assumptions/` vide (`IMP-01`).

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Clôture complète de `T19` (`strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean`) — `[PROUVÉ LEAN]` (`PASS`)** :
  - **Volume & hygiène** : **`2 548` lignes**, **`15` théorèmes publics** (Blocs 1–4), `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, **`0 instance`** (`IMP-06`), exporté à [Proofs.lean:62](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean#L62), **`15/15` `#print axioms`** = `[propext, Classical.choice, Quot.sound]`.
  - **Inventaire exact des `15` théorèmes publics** (`Strategy.Proofs.*`) :
    1. `quadratic_cyclotomic_reciprocity_not_sq_dvd` — Réciprocité Cyclotomique Quadratique pure `ℕ` : `∀ Q ≥ 2` (même si `3 ∣ Q`), `∀ q ∣ Q^2 ± Q + 1`, `¬(Q^2 ∣ q^2 + q + 1)` (obstruction mod `9`) ;
    2. `odd_div_half_add_one_and_sub_one_phi3_reciprocity` — extension aux diviseurs de `(Q + 1) / 2` et `(Q - 1) / 4` ;
    3. `alpha_ge_five_sigma_p_divisors_phi3_pure_nat` — conséquences universelles sur `σ(p^(α))` (`5 ≤ α`) pour `q ∣ P.s * P.v` et `3 ∣ (α + 1)/2` ;
    4. `alpha_ge_five_euler_abc_four_v_param` — moteur Euler-*abc* paramétrique `(4v)^(N+1) < K(1/N)^N · p^(α+N+2)` (`0 Poly = 0`) ;
    5. `alpha_ge_five_preimage_eq1_abc_param` — moteur préimages `(B1)+(B2)` paramétrique pour tout `N ≥ 1` ;
    6. `alpha_ge_five_reciprocity_abc_bound` — percée Réciprocité-*abc* sur `3 + X^2 = 4 L p^a` sans facteur `3` parasite ;
    7. `alpha_ge_five_nagell_ljunggren_k_abc_bound` — borne *abc* pour `q^2 + q + 1 = p^k` (`3 ≤ k`) absorbée sous `3^75 * K(1/24)^144 ≤ B` ;
    8. `alpha_five_preimages_sharp_volet_a_upgrade` — à `α = 5`, `p^2 ∤ q^2+q+1` pour `q ∣ P.s * P.v`, `(e_q = 1 ∧ v_p = 2) → q ∣ P.u` et kill `(v_p = 2, e_q = 3)` (`v_p = 2 → e_q ≤ 2`) ;
    9. `lock_b_not3_preimages_volet_a_tight` — resserrage `ResLockBNot3V7` (`77 * v_p < 29 * α + 77`, `3 ≤ |S_p| ≤ α`, `4 ≤ |S_p|` pour `p ≡ 2 [3]`) à zéro hausse de `B` ;
    10. `lock_b_alpha_ge17_preimages_volet_a_tight` — resserrage `ResLockBAlphaGe17V7` (`3 * v_p ≤ α - 2`, `4 ≤ |S_p| ≤ α`, pur `ℕ` `p^((α+1)/3) ∤ q^2+q+1`) à zéro hausse de `B` ;
    11. `lock_b_p_mod_three_eq_two_card_ge_four_five_abc` — `p % 3 = 2` (`13 ≤ α → 4 ≤ |S_p|`, `17 ≤ α → 5 ≤ |S_p|` hors bornes *abc*) ;
    12. `lock_b_alpha_ge_nine_and_seventeen_joint_radical_upgrade` — upgrade Volet B `JointRadicalBoundStmt` (`9 ≤ α → (p^α)^7 < m^4`, `17 ≤ α → (p^α)^11 < m^6`, borne uniforme `C_max^3808`) ;
    13. `lock_b_general_alpha_captured_finite_of_abc` — finitude 4-variantes (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`) de `CapturedLockBGeneralAlpha` (`0 Poly = 0`) ;
    14. `assembly_v7_lock_b_general_alpha_bridge` — pont direct vers `AssemblyStatusV7` (`ResLockBNot3V7`, `ResLockBAlphaGe17V7`, `ResLockBAlpha5V7`) à coût zéro sur `B` ;
    15. `descartesSpoof_and_lock_b_general_alpha_filter` — filtre anti-*spoof* `100 % ℕ` (`descartesSpoof`, témoins `Q = 3, q = 7`, `Q = 13, q = 3`, Pell `181/313`).

- **Clôture complète de `T21` (`strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean`) — `[PROUVÉ LEAN]` (`PASS`)** :
  - **Volume & hygiène** : **`1 520` lignes**, **`2` `@[expose] def` + `8` théorèmes publics** (Blocs 0–3), `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, **`0 instance`** (`IMP-06`), exporté à [Proofs.lean:63](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean#L63), **`8/8` `#print axioms`** = `[propext, Classical.choice, Quot.sound]`, **`2/2` `rfl` PASS** sur `stdDPoint` et `stdDExtraPoint`.
  - **Inventaire exact des `2` `@[expose] def` et `8` théorèmes publics** (`Strategy.Proofs.*`) :
    - `@[expose] def stdDPoint` (`Fin k → ℚ`) & `@[expose] def stdDExtraPoint` (`Fin (k + 1) → ℚ`) ;
    1. `lock_c_d_joint_radical_keeping_g` — inégalité maître `Fin k` conservant `g = eulerGeneratorCofactor P (q i₀)` : `(g : ℝ) * B^(1 - 3η) ≤ 2 * C * q₀^(1 + (2e₀ + 1)η)` ;
    2. `lock_c_d_extra_joint_radical_keeping_g` — version `Fin (k + 1)` sur `stdDExtraPoint` avec premier externe `r ∈ V_out` ;
    3. `lock_c_any_k_e0_one_casB_complete_of_joint_radical` — fermeture `100 %` de Cas B `e₀ = 1` pour **tout `k : ℕ`**, tout `g ≥ 1`, tous `e_j ≥ 1` (`rad(P.index) < 2^44 * M^18 ∧ n < B_fin`) ;
    4. `lock_c_any_k_e0_one_complete_of_joint_radical` — fermeture `100 %` de `P.α = 1 ∧ e₀ = 1` pour tout `k : ℕ` (Cas A `T17-D` + Cas B) ;
    5. `lock_c_bounded_omega_d_e0_one_uniform_bound` — enveloppe uniforme `k ≤ K_d` pour `e₀ = 1` ;
    6. `odd_perfect_bounded_omega_d_complete_of_joint_radical` — **clôture totale de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul** (tous `P.α ≥ 1`, tous `e₀ ≥ 1`, tous `g ≥ 1`, zéro `Poly_plane`, zéro verrou résiduel pour `ω(P.index) ≤ K_d`) ;
    7. `assembly_v7_volet_b_all_k_bridge` — relève simultanément `ResLockCOmegaGe3G1V7` et `ResLockCOmegaGe3GGt1V7` à l'unique frontière `K_d < omega P.index` ;
    8. `descartesSpoof_and_all_k_e0_one_filter` — filtre anti-*spoof* `100 % ℕ` (`22021`, témoin `13^2 + 13 + 1 = 3 * 61`).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)

- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (arithmétique exacte `int` / `Fraction` / `SymPy`, ZÉRO `float`) :
  - **Batteries exactes pour `T19`** : [sprint_34_trackB_lockb_deep_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lockb_deep_verify.py) (`exit 0`, `0.197 s` / `0.190 s` en Gate 1, **6/6 batteries PASS**), [sprint_34_trackB_lockb_edgecases.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lockb_edgecases.py) (`exit 0`, **7/7 branches PASS**), et [sprint_35_trackB_t19_probe5_fix.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t19_probe5_fix.py) (`exit 0`, `5.29 s`).
  - **Batteries exactes pour `T21`** : [sprint_36_trackB_t21_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t21_exact_verify.py) (`exit 0`, `0.167 s` / `0.199 s` en Gate 1, **5/5 batteries PASS**, `22 621` configurations `k = 1..5`, zéro `float`).
  - **Vérification différentielle Gate 2 (`teamwork_challenger`)** : re-vérification exacte (zéro `float`) des identités algébriques, bornes d'exposants et contre-exemples de **`T19` (`Thm 1–15`)** et **`T21` (`Thm 1–8`)** — verdict **`PASS`**.
- **`[RÉFUTÉ + CONTRE-EXEMPLE]`** :
  - `p^2 ∤ q^2 + q + 1` étendu à `q ∣ P.u` à `α = 5` via Euler-*abc* seul : réfuté par le témoin Pell **`p = 181, q = 313`** (`313^2 + 313 + 1 = 3 * 181^2`) ;
  - `Q ∤ q^2 + q + 1` pour `q ∣ (Q - 1) / 4` sans exception : réfuté par **`Q = 13, q = 3`** (`3^2 + 3 + 1 = 13`) ;
  - Majoration naïve `3 * α - 50 ≥ α` pour `17 ≤ α` : réfutée en **`α ∈ {17, 21}`** (`3·17 - 50 = 1 < 17`, `3·21 - 50 = 13 < 21`, corrigée dans `T19` par l'élévation à la puissance `17`) ;
  - Borne uniforme en `k` par `BakerExplicitABCStmt` sur l'unique équation `Eq2` à `e₀ = 1` : réfutée (`c₀ ≈ g q₀^3 ≤ rad(a₀ b₀ c₀)`, qualité *abc* `< 1` même à `ω = 3`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** (compagnon optionnel prêt Track A depuis le Sprint 36) : **`T20` Bloc 1** (`CyclotomicReciprocityAndPurePower.lean`, `4/4` sondes Lean `PASS` dans [sprint_36_trackB_t20_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t20_lean_probes.py)) — outils pure `ℕ` et Volet A (`super_cyclotomic_reciprocity_pure_nat`, `general_cyclotomic_reciprocity_sq_dvd_pure_nat`, `modular_bound_of_dvd_phi3_add_cofactor_general_e`, `lock_c_any_k_all_extra_prime_power_nielsen_bound`).
- **`[CONJECTURE / NON PROUVÉ]`** (frontières mathématiques ouvertes restantes) :
  1. **Volet B (`JointRadicalBoundStmt`)** : lever `K_d < omega P.index` (`ω(d) → ∞`, dépendance dimensionnelle de `C(k, η)` et `Poly_k`) ;
  2. **Volet A (`EffectiveABC` seul, `0 Poly = 0`)** : fermeture de `ResLockBNot3` / `ResLockBAlphaGe17` sans `JointRadicalBoundStmt` ni `|S_p| ≤ K_p` ;
  3. **Axe 4 inconditionnel** : levée du levier unique `n ≤ K^100` sur la feuille résiduelle `C1 / C2(2d-iii, e_t = 1)` sous `5/8`.
- *(Note d'intégrité : d'éventuels scripts exploratoires `proofs_or_notes/scripts/sprint_37_trackB_*` présents dans le répertoire de travail ne font l'objet d'aucune revendication dans ce rapport faute d'audit dédié.)*

---

## 4. Gain réel par rapport au sprint précédent

- **`T19` et `T21` tous deux `[PROUVÉ LEAN]` & intégrés** : `Strategy.Proofs` passe de **`59` → `61` modules** (`7 831` → **`7 835` jobs**, **`+4 068` lignes Lean** prouvées sans `sorry` ni `instance`, **`23/23` `#print axioms` purs**).
- **Clôture totale de `omega P.index ≤ K_d` en Volet B** : `LockCEoOneAllKComplete.lean` (`T21`) achève la fermeture de **`100 %` de `OddPerfect` pour tout `omega P.index ≤ K_d`** sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`, zéro verrou résiduel pour `ω(d) ≤ K_d`), tandis que `LockBGeneralAlphaDeep.lean` (`T19`) resserre `ResLockBNot3V7` (`3 ≤ |S_p|`), `ResLockBAlphaGe17V7` (`4 ≤ |S_p|`), `ResLockBAlpha5V7` (`v_p = 2 → e_q ≤ 2`) et renforce l'upgrade JRB Volet B (`7/4` et `11/6`) à zéro coût sur `B`.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 38)** :
  1. Consolider **`AssemblyStatusV8.lean`** unifiant **`T17 + T18 + T19 + T21`** (clôture globale `ω(P.index) ≤ K_d` en Volet B, **5/5** verrous alignés sur `K_d < omega P.index`, intégration de `LockBGeneralAlphaDeep` en Volet 0/A/B à coût zéro sur `B`) ;
  2. Formaliser le module compagnon léger optionnel **`T20` Bloc 1 (`CyclotomicReciprocityAndPurePower.lean`)** (`4/4` sondes déjà `PASS`).
- **Track B (Sprint 38)** : poursuivre l'attaque des 3 fronts ouverts hors `ω(d) ≤ K_d` Volet B (Volet A `EffectiveABC` seul sur `ResLockCOmegaGe3GGt1V7` / `ResLockB*`, Axe 3 `KanoldUniformExponents` Passe 3, Axe 4 feuille `C1/C2`).
