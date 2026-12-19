# DAG Track B — Sprint 50 (Cycle 76) : `T29a` (Clôture `100 %` `e₀ = 4` sur TOUT `ω(d) = 3`) + `T29b-1` (Clôture `100 %` Secteur 2 `v = 0` & `v = 1, e_b ≥ 2` pour TOUT `e₀ ≥ 4`) + `T29b-2` (`e₀ = 3, q₀ = q_max` profond)

- **Horodatage** : `2026-12-19T07:17+01:00`
- **Voie** : Track B exploratoire parallèle (strictement **lecture seule** sur tous les `.lean`, `PROGRESS.md`, `state/backlog.md` et `.lake/` ; zéro `lake build`).
- **Pistes couvertes** : **`T29a`** (`todo`, P2, Track B → Track A) et **`T29b`** (`todo`, P2, Track B → Track A), scindée en **3 modules atomiques `≤ 1 400` lignes** chacun (règle anti-`maxRecDepth` / anti-rollback tirée du Sprint 49) :
  1. **Module 1 (`T29a`)** : `strategy/Strategy/Proofs/LockCOmegaThreeEoFourAllQ0Complete.lean` (`~1 250` l.)
  2. **Module 2 (`T29b-1`)** : `strategy/Strategy/Proofs/LockCOmegaThreeSector2EoGeFiveComplete.lean` (`~1 350` l.)
  3. **Module 3 (`T29b-2`)** : `strategy/Strategy/Proofs/LockCOmegaThreeEoThreeDeep.lean` (`~1 300` l.)
- **Budget radical & borne `AssemblyStatusV10` / `V11`** : **COÛT STRICTEMENT NUL** sur
  `hR_v10 := max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745)` (`0 Poly = 0`, `EffectiveABCConjectureStmt K` seul, `0` hausse sur `R` ni sur `B`, anti-`IMP-12`).
- **Statut de vérification globale** :
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : `2` scripts SymPy/`int`/`Fraction` (`0` `float` vérifié par auto-audit AST) — `4/4` batteries PASS chacun (`sprint_49_trackB_master_verify.py` `2 033` nœuds + `sprint_50_trackB_master_verify.py` `2 711` nœuds).
  - **`[SONDE LEAN PASS]`** (`lake env lean -DwarningAsError=true --stdin`, `0` warning, `0` `sorry`, **`32/32` `#print axioms` purs `[propext, Classical.choice, Quot.sound]`**) sur **5 scripts autonomes** (`11 + 5 + 5 + 8 + 3 = 32` théorèmes validés directement dans le noyau Lean `v4.37.0`).

---

## 0. Synthèse des percées mathématiques du Sprint 50 (au-delà du Sprint 49)

Outre la **validation complète sous `-DwarningAsError=true`** des `20` théorèmes de Sprint 49 (`11` purs `ℕ` + `5` moteurs `T29a` corrigés de `3` `mul_left_comm` inutilisés + `4` moteurs `T29b` corrigés de `2` `mul_left_comm` inutilisés), Track B apporte **4 percées majeures supplémentaires** en Sprint 50 (toutes `[VÉRIFIÉ NUMÉRIQUEMENT]` et `[SONDE LEAN PASS]` à coût NUL sur `hR_v10`) :

1. **Percée D1 (`T29b-1` — Clôture `100 %` de Secteur 2 `v = 1, u ≥ 1, e_b ≥ 2` pour TOUT `e₀ ≥ 6`)** :
   - **Réutilisation directe de `T12.3`** (`alpha_one_universal_two_eq_abc_elim_g` déjà `[PROUVÉ LEAN]` dans `LockCOmegaGeThreeTight.lean:1375`, valable **sans** `q₀ = q_max` et pour **tout** `g ≥ 1` !) :
     - **TOUT `e₀ ≥ 7` uniforme** (`sector2_v1_eb_ge_two_e0_ge_seven_n96_abc`, `N = 96`) : `(q_b * q₃)^71 < q₀^174` ⇒ `q₀ < M₉₆^3` et **`rad(d) < M₉₆^11 << M₉₆^169`** !
     - **`e₀ = 6`, TOUT `e_b ≥ 3` et `(e_b = 2, a₀ = 2, a_b = 1)`** (`sector2_t12_ratio_n96_e0_six_abc`, `N = 96`) : `(q_b * q₃)^17 < q₀^32` ⇒ `q₀ < M₉₆^4` et **`rad(d) < M₉₆^12 << M₉₆^169`** !
     - **`e₀ = 6, e_b = 2, (a₀ = 1, a_b = 3)`** (`sector2_v1_eb2_a0_one_ab_three_e0_six_n96_abc`, `N = 96`, moteur `Eq2` tout `G ≥ 1`) : `q₀ < M₉₆^3` et **`rad(d) < M₉₆^11 << M₉₆^169`** !
   - **Conséquence** : combinée avec `T29a` (`e₀ = 4`) et `T29b` (`e₀ = 5`), **`100 %` de Secteur 2 `(v = 1, u ≥ 1, e_b ≥ 2)` est fermé pour TOUT `e₀ ≥ 4`** !
2. **Percée D2 (`T29b-1` — Clôture `100 %` de Secteur 2 `v = 0, u = 1, a₀ = 2` à `e₀ = 5`)** :
   - **TOUT `e_b ≥ 2` uniforme** (`sector2_t12_ratio_8_13_e0_five_n480_abc`, `N = 480` via `T12.3`) : `(q_b * q₃)^8 < q₀^13` ⇒ `q₀ < M₄₈₀^54` et **`rad(d) < M₄₈₀^142 << M₄₈₀^745`** (le **même théorème** couvre aussi le sous-cas `e₀ = 5, v = 1, e_b ≥ 3` de ratio `13/8` !).
   - **`e_b = 1, g₃ ≤ 1`** (`sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_le_one_n96_abc`, `N = 96`, tout `G ≥ 1`) : `q₀ < M₉₆^5` et **`rad(d) < M₉₆^14 << M₉₆^169`**.
   - **`e_b = 1, g₃ = 2`** (tous `g_b ∈ {0, 1}` simultanément via `radical g * q₃ ≤ g`, `sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_eq_two_n96_abc`, `N = 96`) : `q₀ < M₉₆^12` et **`rad(d) < M₉₆^33 << M₉₆^169`**.
   - **Conséquence** : combinée avec `T28b` (`e₀ ≥ 6` & `a₀ ≠ 2`) et `T29a` (`e₀ = 4`), **`100 %` de Secteur 2 `(v = 0, u = 1)` est fermé pour TOUT `e₀ ≥ 4`** !
3. **Percée D3.1 (`T29b-1` — Généralisation pur `ℕ` sur `(v = 1, e_b = 1, a_b = 1)`)** :
   - `sector2_v1_eb1_ab1_not_three_dvd_sub_pure_nat` : pour **TOUT `u ≥ 1`, TOUT `m ≥ 1` et TOUT `e₀ ≥ 1`**, **`a₀ = u + 3 * m` est IMPOSSIBLE en pur `ℕ`** (identité polynomiale exacte sur `A = 3 + a, Q = 3 + b` à `9` coefficients strictement positifs, constante `23`).
   - **Grand Corollaire sur `4 ≤ e₀`** : sur TOUT `P.α = 1 ∧ ω(d) = 3 ∧ 4 ≤ e₀` (tous `q₀`, tous `g ≥ 1`), **`rad(d) < hR_v10`** **SAUF** le seul système double-quadratique dégénéré `(5 ≤ e₀ ∧ q₀ < q_max ∧ e_max = 1 ∧ e_b = 1 ∧ a_b = 1 ∧ v = 1 ∧ ¬ (3 ∣ a₀ - u))` !
4. **Percée D4 (`T29b-2` — `e₀ = 3, q₀ = q_max` profond)** :
   - **D4.1 (Mod-4 pur `ℕ`)** : `e0_three_e2_two_a2_zero_g1_zero_g2_four_mod4_pure_nat` force `q₀ % 4 = 3 ∧ q₁ % 4 = 3 ∧ e₁ % 2 = 1 ∧ b₁ % 2 = 1 ∧ 3 * b₁ ≠ 2 * e₁` sur la bande limite `(e₂ = 2, a₂ = 0, g₁ = 0, g₂ = 4)` (tuant exactement la diagonale `3 b₁ = 2 e₁` !).
   - **D4.2 (Clôture `100 %` de `e₀ = 3, q₀ = q_max, e₂ = 2, a₂ = 1, b₁ = 0`, TOUT `e₁ ≥ 1`, TOUT `(g₁, g₂)`)** :
     - `e₁ = 1` impossible pur `ℕ` (`q₁^2 + q₁ + 1 < q₂ * q₀`) ; `e₁ = 2` tué par `(2, 2)` (`T28b`) ;
     - `g₂ ≥ 1` : `e0_three_e2_two_a2_one_b1_zero_g2_ge_one_impossible_pure_nat` (`q₂ = 7, q₀ = 2801, σ(q₁^(2e₁)) = 19607` impossible en pur `ℕ` !) ;
     - `g₂ = 0` : **un seul théorème uniforme** `e0_three_e2_two_a2_one_b1_zero_g2_zero_uniform_n480_abc` couvrant **TOUT `e₁ ≥ 3` sans disjonction sur `e₁`** (`g₁ = 2 e₁` → `Eq1` `rad < M₄₈₀^75` via `2^30 * g^24 > q₀^25 * q₁^24`, `g₁ ≤ 2 e₁ - 1` → `Eq2` `rad < M₄₈₀^302` via `(g * (q₁*q₂)^2)^24 < q₀^47`, `<< M₄₈₀^745` !).
   - **D4.3 (`e₀ = 3, q₀ = q_max, e₂ = 1, Case 3B, b₁ = 0`)** : `e0_three_e2_one_case3B_b1_zero_g2_eq_one_impossible_pure_nat` (`q₂ = 7 ⇒ q₀ = 57` composé !) + `a₂ = 0, b₁ = 0, g₁ ≥ 1 ⇒ q₁ = 7, g = 7 ⇒ rad < M₉₆^12`.

---

## 1. Batterie de vérification & preuves noyau (`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[SONDE LEAN PASS]`)

| Artefact (`proofs_or_notes/scripts/`) | Statut | Durée / Détails exacts | Axiomes `#print axioms` |
| :--- | :---: | :--- | :--- |
| [sprint_49_trackB_master_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_master_verify.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | `exit 0`, `4/4` batteries PASS, `2 033` nœuds AST, **`0` `float`** | N/A (SymPy/`Fraction`/`int`) |
| [sprint_50_trackB_master_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_master_verify.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | `exit 0`, `4/4` batteries PASS, `2 711` nœuds AST, **`0` `float`** (toutes constantes D1–D4 + `descartesSpoof`) | N/A (SymPy/`Fraction`/`int`) |
| [sprint_49_trackB_lean_probe_pure_nat.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_pure_nat.py) | **`[SONDE LEAN PASS]`** | `exit 0` (`18.32 s`), `-DwarningAsError=true`, `11` thms purs `ℕ` | **`11/11` purs** `[propext, Classical.choice, Quot.sound]` |
| [sprint_50_trackB_lean_probe_new_pure_nat.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_lean_probe_new_pure_nat.py) | **`[SONDE LEAN PASS]`** | `exit 0` (`6.74 s`), `-DwarningAsError=true`, `4` thms purs `ℕ` (D3.1, D4.1, D4.2a, D4.3) + `descartesSpoof_and_t29_t30_filter` | **`5/5` purs** `[propext, Classical.choice, Quot.sound]` |
| [sprint_50_trackB_lean_probe_t29a_verified.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_lean_probe_t29a_verified.py) | **`[SONDE LEAN PASS]`** | `exit 0` (`10.04 s`), `-DwarningAsError=true`, `5` moteurs *abc* `T29a` (`0` warning `mul_left_comm`) | **`5/5` purs** `[propext, Classical.choice, Quot.sound]` |
| [sprint_50_trackB_lean_probe_t29b_new_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_lean_probe_t29b_new_abc.py) | **`[SONDE LEAN PASS]`** | `exit 0` (`10.55 s`), `-DwarningAsError=true`, `4` moteurs `T29b` + `4` nouveaux moteurs D1/D2.1/D4.2b | **`8/8` purs** `[propext, Classical.choice, Quot.sound]` |
| [sprint_50_trackB_lean_probe_d2_eb1_and_d1_6.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_50_trackB_lean_probe_d2_eb1_and_d1_6.py) | **`[SONDE LEAN PASS]`** | `exit 0` (`11.44 s`), `-DwarningAsError=true`, `alpha_one_eq2_any_G_n96_t50` + `3` moteurs D2.2a/D2.2b/D1.5 | **`3/3` purs** `[propext, Classical.choice, Quot.sound]` |

> **Pièges Lean `v4.37.0` neutralisés lors des sondes (à appliquer strictement par Track A)** :
> 1. **`maxRecDepth` sur `norm_num` avec grands exposants `ℝ`** : `(2 : ℝ) ^ 53 < (10 : ℝ) ^ 16` et `(2 : ℝ) ^ 93 < (10 : ℝ) ^ 28` atteignent `maxRecDepth` sous `norm_num`. Utiliser **exclusivement** des blocs `≤ 2 ^ 43` (ex. `h30 : (2 : ℝ) ^ 30 < 1074 * (10 : ℝ) ^ 6` puis `pow_lt_pow_left₀` à `^ 3` → `h93`).
> 2. **`rwa [← pow_mul]` ambigu** : quand les deux membres ont des puissances imbriquées, toujours passer les arguments explicites (`rwa [← pow_mul (q₀ : ℝ) 47 481] at hmul`) pour éviter la boucle d'unification `maxRecDepth`.
> 3. **Linter `unusedSimpArgs`** : ne jamais ajouter `mul_left_comm` lorsque `simp only [mul_assoc, mul_comm]` suffit.
> 4. **`IMP-06` / `IMP-12` / `IMP-05`** : `0` `instance` globale, `add_apply`/`smul_apply` (jamais `Finsupp.add_apply`), modules strictement `≤ 1 400` lignes.

---

## 2. DAG prêt-à-formaliser — Module 1 (`T29a`) : `LockCOmegaThreeEoFourAllQ0Complete.lean` (`~1 250` l.)

**Objectif** : fermer **`100 %` de `P.m.factorization q₀ = 4` sur TOUT `ω(P.index) = 3`** (supprimant définitivement la condition `q₀ = q_max` de `T28a`), à **coût NUL** sur `hR_v10` (`max rad < max (9^21 * M₀^33) (M₉₆^169)`).

### Architecture par tranches (`4` tranches atomiques `≤ 350` l., `0` `instance`)

- **Tranche 1 — Socle pur `ℕ` Secteur 2 `e₀ = 4` (`~300` l.)** — `[SONDE LEAN PASS]` (copie directe de `sprint_49_trackB_lean_probe_pure_nat.py` Thms 5–7) :
  1. `sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat` :
     ```lean
     theorem sector2_e0_four_caseB_q3_dvd_phi3_impossible_pure_nat
         {q₀ q_b q₃ a₀ ab gb g₃ : ℕ}
         (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
         (hq₀_lt : q₀ < q₃) (hqb_lt : q_b < q₃) (hq₀_ne : q₀ ≠ q_b)
         (hq₀3 : 3 ≤ q₀) (ha₀ : 1 ≤ a₀) (hab : 1 ≤ ab) (hg₃ : 1 ≤ g₃) (hg₃_le : g₃ ≤ 2)
         (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ ab)
         (hphi : q₀ ^ 2 + q₀ + 1 ∣ q_b ^ gb * q₃ ^ g₃) (hq₃_dvd : q₃ ∣ q₀ ^ 2 + q₀ + 1) : False
     ```
  2. `sector2_v1_eb1_ab1_e0_four_impossible_pure_nat` :
     ```lean
     theorem sector2_v1_eb1_ab1_e0_four_impossible_pure_nat
         {q₀ q_b q₃ p u a₀ gb g₃ : ℕ}
         (hq₀ : q₀.Prime) (hqb : q_b.Prime) (hq₃ : q₃.Prime)
         (hq₀_lt : q₀ < q₃) (hqb_lt : q_b < q₃) (hq₀_ne : q₀ ≠ q_b)
         (hq₀3 : 3 ≤ q₀) (hu : 1 ≤ u) (ha₀ : 1 ≤ a₀) (hua : u + a₀ ≤ 8)
         (hgb : gb ≤ 1) (hg₃ : g₃ ≤ 1)
         (hσb : q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃)
         (hσ3 : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b)
         (hpg : p * (q_b ^ gb * q₃ ^ g₃) = σ 1 (q₀ ^ 8))
         (hdich : p ∣ q₀ ^ 2 + q₀ + 1 ∨ q₀ ^ 2 + q₀ + 1 ∣ q_b ^ gb * q₃ ^ g₃) : False
     ```
- **Tranche 2 — Moteurs *abc* `T29a` (`~450` l.)** — `[SONDE LEAN PASS]` (copie directe de `sprint_50_trackB_lean_probe_t29a_verified.py`, `5/5` purs) :
  3. `sector2_phi3_prime_pow_n24_abc` (`q₃^2 + q₃ + 1 = r^c, r < q₃ ⇒ q₃ < M₀^5`, ferme `a₀ = 0 ∨ ab = 0` & `Case B k ≥ 3`)
  4. `sector2_e3_threshold_n96_abc` (`(q₀ * q_b)^13 < q₃^12 ⇒ q₃ < M₉₆^22`, `rad < M₉₆^66`)
  5. `sector2_e0_four_caseA_branchA1_n96_abc` (`(q_b * q₃)^2 < q₀^9 ⇒ q₀ < M₉₆^4 ∧ rad < M₉₆^22`)
  6. `sector2_v1_eb_ge_two_e0_four_caseB_k1_n96_abc` (`q_b = q₀^2 + q₀ + 1, 2 ≤ eb, q₃^12 ≤ (q₀ q_b)^13 ⇒ q₀ < M₉₆ ∧ rad < M₉₆^8`)
  7. `sector2_v1_eb_ge_two_e0_four_caseA_branchA3_n96_abc` (`q₀^9 ≤ (q_b q₃)^2, q₃^12 ≤ (q₀ q_b)^13, u + a₀ ≤ 8, 2 ≤ eb ⇒ 4 ≤ u ∧ q₀ < M₉₆^9 ∧ rad < M₉₆^72`)
- **Tranche 3 — Assemblage complet `e₀ = 4` sur TOUT `ω(d) = 3` (`~300` l.)** — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` (`ZERO GAPS`, cf. `sprint_49_trackB_scout.py` Q1) :
  8. `alpha_one_omega_three_e0_four_all_q0_complete_abc` :
     ```lean
     theorem alpha_one_omega_three_e0_four_all_q0_complete_abc
         (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
         {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
         (hα1 : P.α = 1) (hω3 : omega P.index = 3)
         (hq₀ : q₀ ∈ P.m.primeFactors)
         (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
         (he4 : P.m.factorization q₀ = 4) :
         (radical P.index : ℝ) <
           max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169)
     ```
     *Chaîne de réduction exhaustive (0 trou)* :
     - `q₀ = q_max` → `alpha_one_omega_three_q0_max_e0_four_complete_abc` (`T28a`, `< 9^21 M₀^29`) ;
     - `q₀ < q_max ∧ 2 ≤ e_max` → `alpha_one_non_max_prime_large_exp_effective_abc` (`T12.1`, `< M₀^4`) ;
     - `q₀ < q_max ∧ e_max = 1` (Secteur 2, `d.primeFactors = {q₀, q_b, q₃}`, `q₃ = q_max`) :
       - `2 ≤ v` → `master_sigma_max_val_ge_two_abc` (`T28a`, `< 9^21 M₀^29`) ;
       - `a₀ = 0 ∨ ab = 0` → `sector2_phi3_prime_pow_n24_abc` (`< M₀^15`) ;
       - `v = 1 ∧ u = 0` / `v = 0 ∧ 2 ≤ u` → import `T28b` (`< M₀^26 / M₀^28`, ou helper autonome `25` l.) ;
       - `v = 0 ∧ u = 1` → `a₀ = 1` impossible, `3 ≤ a₀` par `sector2_v0_u1_a0_ge_three_pure_nat` (`T28b` S1), `a₀ = 2` Cas A → `BranchA1` (`< M₉₆^22`, car `(q_b q₃)^2 < q₀^4 < q₀^9`), Cas B → `q₃ ∣ Φ₃(q₀)` → Thm 1 (`False`) ;
       - `v = 1 ∧ 1 ≤ u ∧ eb = 1` → `ab = 2` (`sector2_v1_eb1_ab2_impossible_pure_nat`, `T28b` S1), `ab = 1` (Thm 2, `False`) ;
       - `v = 1 ∧ 1 ≤ u ∧ 2 ≤ eb` → dichotomie `alpha_one_e0_four_cyclotomic_dichotomy` :
         - Cas A (`P.p ∣ Φ₃(q₀)`) : `(q_b q₃)^2 < q₀^9` → Thm 5 (`M₉₆^22`), `(q₀ q_b)^13 < q₃^12` → Thm 4 (`M₉₆^66`), sinon → Thm 7 (`M₉₆^72`) ;
         - Cas B (`Φ₃(q₀) ∣ g`) : `q₃ ∣ Φ₃(q₀)` → Thm 1 (`False`), sinon `Φ₃(q₀) = q_b^k` (`k = 1` → Thm 4/6 `M₉₆^66`/`M₉₆^8`, `k = 2` impossible, `3 ≤ k` → `q_b < q₀` → Thm 3 `q₀ < M₀^5` + Thm 4 → `M₀^21` / `M₉₆^66`).
- **Tranche 4 — Pont ZERO-coût `AssemblyStatusV10`, finitude 4-variantes & anti-*spoof* (`~200` l.)** :
  9. `assembly_v10_e0_four_all_q0_bridge` : sur `ResLockCOmegaGe3G1V10` et `ResLockCOmegaGe3GGt1V10` (dès `max (9^21 * M₀^33) (M₉₆^169) ≤ R`), **`omega P.index = 3 → P.m.factorization q₀ ≠ 4`** (**SANS** `q₀ = q_max` !).
  10. `alpha_one_omega_three_e0_four_all_q0_finite_of_abc` (4 variantes : `EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`, strict anti-`IMP-12`).
  11. `descartesSpoof_and_t29a_filter` (`100 % ℕ`, `[SONDE LEAN PASS]`).

---

## 3. DAG prêt-à-formaliser — Module 2 (`T29b-1`) : `LockCOmegaThreeSector2EoGeFiveComplete.lean` (`~1 350` l.)

**Objectif** : fermer **`100 %` de Secteur 2 `(v = 0, u = 1)`** et **`100 %` de Secteur 2 `(v = 1, u ≥ 1, e_b ≥ 2)`** pour **TOUT `e₀ ≥ 5`** (donc **TOUT `e₀ ≥ 4`** avec `T29a` !), plus **`¬ (3 ∣ a₀ - u)`** en pur `ℕ` sur `(v = 1, e_b = 1, a_b = 1)`, à **coût NUL** sur `hR_v10`.

### Architecture par tranches (`4` tranches atomiques `≤ 350` l., `0` `instance`)

- **Tranche 1 — Socle pur `ℕ` Secteur 2 (`~320` l.)** — `[SONDE LEAN PASS]` (4/4 purs) :
  1. `sector2_v1_eb1_ab1_not_three_dvd_sub_pure_nat` (`sprint_50_trackB_lean_probe_new_pure_nat.py` Thm S1 : **D3.1** `a₀ ≠ u + 3 * m` pour tout `m ≥ 1`).
  2. `sector2_v1_eb2_u2_f2_f4_impossible_pure_nat` (`sprint_49_trackB_lean_probe_pure_nat.py` Thm 8 : `F2` & `F4` impossibles pur `ℕ`, tous `e₀ ≥ 1`).
  3. `sector2_v1_u1_a0_eq_one_eb_lt_ab_pure_nat` (`sprint_49_trackB_lean_probe_pure_nat.py` Thm 9 : `a₀ = 1 ⇒ eb < ab`).
  4. `sector2_v1_u1_eb_even_e0_odd_mod4_kill_pure_nat` & `sector2_e0_five_tuple1_mod11_kill_pure_nat` (`sprint_49_trackB_lean_probe_pure_nat.py` Thms 10–11 : tue **Tuple 2** & **Tuple 1** en pur `ℕ`).
- **Tranche 2 — Moteurs *abc* universels Secteur 2 tous `e₀ ≥ 1` & D1 (`e₀ ≥ 6`) (`~350` l.)** — `[SONDE LEAN PASS]` (6/6 purs) :
  5. `sector2_e3_threshold_n480_abc` (`(q₀ q_b)^25 < q₃^24 ⇒ rad < M₄₈₀^90`, `sprint_50_trackB_lean_probe_t29b_new_abc.py` B1).
  6. `sector2_v1_eb_ge_two_branch2_n480_abc` (`u ≥ 2, q_b^25 < q₀^(24*(u-1)), q₃^24 ≤ (q₀ q_b)^25 ⇒ rad < M₄₈₀^164`, B2) + corollaire `u ≥ 2, q₃^24 ≤ (q₀ q_b)^25 ⇒ (u = 2 ∧ eb = 2)` (`False` par Thm 2).
  7. `sector2_v1_eb_ge_two_u1_a0_ge_three_n96_abc` (`u = 1, 3 ≤ a₀, 2 ≤ eb ⇒ q₀ < 64 ∧ rad < M₉₆^7`, B3).
  8. `sector2_v1_eb_ge_two_e0_ge_seven_n96_abc` (**D1** : TOUT `7 ≤ e₀` uniforme via `T12.3`, `rad < M₉₆^11`, B5).
  9. `sector2_t12_ratio_n96_e0_six_abc` (**D1** : `e₀ = 6`, `3 ≤ eb ∨ (eb = 2 ∧ a₀ = 2 ∧ ab = 1)` via `T12.3`, `rad < M₉₆^12`, B6).
  10. `sector2_v1_eb2_a0_one_ab_three_e0_six_n96_abc` (**D1** : `e₀ = 6, eb = 2, a₀ = 1, ab = 3`, tout `G ≥ 1`, `rad < M₉₆^11`, `sprint_50_trackB_lean_probe_d2_eb1_and_d1_6.py` C3).
- **Tranche 3 — Clôture `e₀ = 5` (`v = 0, u = 1, a₀ = 2` [D2] & `v = 1, u = 1, eb ≥ 2`) (`~380` l.)** — `[SONDE LEAN PASS]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` :
  11. `sector2_t12_ratio_8_13_e0_five_n480_abc` (**D2.1 + `v = 1, eb ≥ 3`** : `(q_b q₃)^8 < q₀^13 ⇒ rad < M₄₈₀^142`, B7 — couvre SIMULTANÉMENT `v = 0, u = 1, a₀ = 2, 2 ≤ eb` ET tous les `(eb ≥ 3)` de `v = 1, u = 1` de ratio `≤ 13/8` !).
  12. `sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_le_one_n96_abc` (`rad < M₉₆^14`, C2) & `sector2_v0_u1_a0_eq_two_e0_five_eb1_g3_eq_two_n96_abc` (`rad < M₉₆^33`, C1) — ferme **`100 %` de `e₀ = 5, v = 0, u = 1, a₀ = 2`** !
  13. `sector2_v1_u1_eb2_e0_five_complete_n480_abc` : ferme les 2 derniers tuples `eb = 2` (`(a₀, ab) ∈ {(1, 3), (2, 1)}`) par `(gb, g₃)` (Tuple 1 mod 11, Tuple 2 & `gb` pair `g₃ = 1` mod 4, reste par `Eq2`/`Eq1` tout `G ≥ 1` → `rad < M₄₈₀^46 << M₄₈₀^745`, certifié dans `sprint_49_trackB_e5_exact_audit.py` & `master_verify.py`).
- **Tranche 4 — Théorème maître `4 ≤ e₀` sur TOUT `ω(d) = 3` & pont `AssemblyStatusV10` (`~300` l.)** :
  14. `alpha_one_omega_three_e0_ge_four_except_eb1_ab1_abc` : sur TOUT `P.α = 1, ω(d) = 3, 4 ≤ e₀`, `rad(d) < hR_v10` sauf `(5 ≤ e₀ ∧ q₀ < q_max ∧ e_max = 1 ∧ e_b = 1 ∧ a_b = 1 ∧ v = 1 ∧ ¬ (3 ∣ a₀ - u))`.
  15. `assembly_v10_omega_three_e0_ge_four_bridge` (coût NUL sur `hR_v10`) & `descartesSpoof_and_t29b1_filter`.

---

## 4. DAG prêt-à-formaliser — Module 3 (`T29b-2`) : `LockCOmegaThreeEoThreeDeep.lean` (`~1 300` l.)

**Objectif** : pousser en profondeur **`e₀ = 3, q₀ = q_max`** sous `EffectiveABC` seul (`0 Poly = 0`, coût NUL sur `hR_v10`) :
- Fermer **`100 %` de `Case 3A` (`a₀ + b₀ = 1`) pour TOUT `e₂ ≥ 1`** (incl. `e₂ = 1`) ;
- Fermer **`100 %` de `e₂ = 2, a₂ = 0, g₁ ≥ 1`** (tous `g₂ ∈ 0..4`, via `q₁ = 7, g₁ = 1`) ;
- Fermer **`e₂ = 2, a₂ = 0, g₁ = 0, 1 ≤ g₂ ≤ 3`** (`rad < M₄₈₀^341`) + kill mod-4 `3 * b₁ ≠ 2 * e₁` sur `g₂ = 4` ;
- Fermer **`100 %` de `e₂ = 2, a₂ = 1, b₁ = 0`** (tous `e₁ ≥ 1`, tous `(g₁, g₂)`, en **un seul théorème uniforme** `rad < M₄₈₀^302`) + **`e₂ = 1, Case 3B, b₁ = 0, (g₂ = 1 ∨ a₂ = 0)`** (`rad < M₉₆^12`).

### Architecture par tranches (`4` tranches atomiques `≤ 350` l., `0` `instance`)

- **Tranche 1 — Socle pur `ℕ` `e₀ = 3` (`~320` l.)** — `[SONDE LEAN PASS]` (7/7 purs) :
  1. `not_q0_sq_sub_q0_sub_one_dvd_sigma_four_or_six_pure_nat` (`g ≠ q₀^2 - q₀ - 1` pour `e₀ ∈ {2, 3}`, `sprint_49_trackB_lean_probe_pure_nat.py` Thm 1).
  2. `e0_three_a2_zero_g1_zero_q1_dvd_s_pure_nat` (`q₁ ∈ {11, 191}` / `43`, Thm 2).
  3. `e0_three_e2_two_a2_zero_e1_ne_one_and_g1_pure_nat` (`e₁ ≠ 1`, `g₁ ≥ 1 ⇒ q₁ = 7 ∧ g₁ = 1 ∧ (g₂ ≥ 1 ⇒ b₁ = 0)`, Thm 3).
  4. `e0_three_case3A_e2_one_pure_nat` (`3 ∤ Φ₇`, `b₁ ≥ 1 ⇒ q₁ = 3 ∧ b₁ = 1 ∧ g₁ = 0`, `b₁ = 0 ∧ g₂ = 1 → False`, `b₁ = 0 ∧ g₁ ≥ 1 ⇒ q₁ = 1093`, Thm 4).
  5. `e0_three_e2_two_a2_zero_g1_zero_g2_four_mod4_pure_nat` (**D4.1** : `3 * b₁ ≠ 2 * e₁`, `sprint_50_trackB_lean_probe_new_pure_nat.py` S2).
  6. `e0_three_e2_two_a2_one_b1_zero_g2_ge_one_impossible_pure_nat` (**D4.2a** : `q₂ = 7, q₀ = 2801` impossible, S3).
  7. `e0_three_e2_one_case3B_b1_zero_g2_eq_one_impossible_pure_nat` (**D4.3** : `q₂ = 7 ⇒ q₀ = 57` composé, S4).
- **Tranche 2 — Moteur unifié `N = 96` (`Case 3A e₂ = 1` + `e₂ = 2, a₂ = 0, g₁ ≥ 1` + `e₂ = 1, a₂ = 0, b₁ = 0`) (`~300` l.)** — `[SONDE LEAN PASS]` :
  8. `e0_three_small_q1_eq2_n96_abc` (`sprint_50_trackB_lean_probe_t29b_new_abc.py` B4 : `q₁ ≤ 1093, C_g ≤ 2186 ⇒ q₀ < M₉₆^27 ∧ rad < M₉₆^45 << M₉₆^169`) + instanciations sur `Case 3A e₂ = 1` (`q₁ = 3` & `q₁ = 1093`), `e₂ = 2, a₂ = 0, g₁ ≥ 1` (`q₁ = 7`, tous `g₂ ∈ 0..4`) et `e₂ = 1, a₂ = 0, b₁ = 0, g₁ ≥ 1` (`q₁ = 7, g = 7`).
- **Tranche 3 — Clôture uniforme `e₂ = 2, a₂ = 1, b₁ = 0` & `e₂ = 2, a₂ = 0, g₁ = 0, 1 ≤ g₂ ≤ 3` (`~380` l.)** — `[SONDE LEAN PASS]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` :
  9. `e0_three_e2_two_a2_one_b1_zero_g2_zero_uniform_n480_abc` (**D4.2b** : `sprint_50_trackB_lean_probe_t29b_new_abc.py` B8 : TOUT `e₁ ≥ 3`, `g₁ = 2 e₁ ⇒ M₄₈₀^75`, `g₁ ≤ 2 e₁ - 1 ⇒ M₄₈₀^302 << M₄₈₀^745`).
  10. `e0_three_e2_two_a2_zero_g1_zero_g2_le_three_n480_abc` (`q₁ ∣ P.s ⇒ q₁ ∈ {11, 191} ⇒ M₄₈₀^73`, `q₁ ∤ P.s ⇒ M₄₈₀^341 << M₄₈₀^745`, certifié dans `sprint_49_trackB_master_verify.py` Batterie 3.3).
- **Tranche 4 — Pont `AssemblyStatusV10` / `V11`, finitude 4-variantes & anti-*spoof* (`~300` l.)** :
  11. `assembly_v10_e0_three_deep_bridge` (coût NUL sur `hR_v10`), `e0_three_deep_captured_finite_of_abc` (4 variantes *abc*, anti-`IMP-12`), `descartesSpoof_and_t29_t30_filter` (`[SONDE LEAN PASS]` S5).

---

## 5. Spécification d'intégration **`V11`** (`AssemblyStatusV11.lean`)

Une fois **`T28b`** clos par Track A au Sprint 50, `AssemblyStatusV11.lean` unifie `V10 + T26a–c + T27 + T28a + T28b` à **coût NUL** sur `hR_v10` (aucune modification de `R` ni `B` !). Les 3 renforcements exacts propagés dans `ResLockCOmegaGe3G1V11` et `ResLockCOmegaGe3GGt1V11` pour `omega P.index = 3` sont :
1. **`2 ≤ P.m.factorization q₀`** (tous `g ≥ 1`, depuis `T26 + T27`) ;
2. **`(∀ q ∈ P.index.primeFactors, q ≤ q₀) → P.m.factorization q₀ ∈ ({2, 3} : Finset ℕ)`** (depuis `T12.3` + `T28a` + `T27`) ;
3. **`(∀ q ∈ P.index.primeFactors, q ≤ q₀) → P.m.factorization q₀ = 3 → e₂ ≤ 2`** (depuis `T28b`), plus exclusions Secteur 2 (`T28b`).
Puis dès `T29a + T29b-1 + T29b-2` promus (Sprint 51–52), **`V12`** renforce encore (`P.m.factorization q₀ ≠ 4` sans `q₀ = q_max`, `4 ≤ e₀ ⇒` seul `(eb = 1, ab = 1, v = 1, ¬ 3 ∣ a₀ - u)`, et `e₀ = 3 ⇒ Case 3B` avec `(e₂ = 2 ⇒ (a₂ = 0 ∧ g₁ = 0 ∧ g₂ = 4 ∧ 3*b₁ ≠ 2*e₁) ∨ (a₂ = 1 ∧ 1 ≤ b₁))`).

---

## 6. Fiche de blocage résiduelle (format strict 5 sections, prête à fusionner dans `reports/sprint_50_blockers.md`)

### Blocage résiduel Volet A `ω(d) = 3` (au-delà de `T29a + T29b-1 + T29b-2`) — `[CONJECTURE / NON PROUVÉ]`

- **Sous-problème visé** : achever la fermeture `100 %` de `P.α = 1 ∧ ω(P.index) = 3` sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`, coût nul sur `hR_v10`), en éliminant les **4 dernières poches résiduelles** :
  1. `e₀ = 2, q₀ = q_max` (avec `a₀ + b₀ ≤ 2`, `g ≠ q₀^2 - q₀ - 1`) ;
  2. `e₀ = 3, q₀ = q_max` : (a) `e₂ = 2, a₂ = 0, g₁ = 0, g₂ = 4` (`3 b₁ ≠ 2 e₁` prouvé mod 4, mais bande `3 b₁ = 2 e₁ ± 1` quand `e₁ → ∞`) ; (b) `e₂ = 2, a₂ = 1, 1 ≤ b₁ < e₁` ; (c) `e₂ = 1, Case 3B` (`1 ≤ b₁` ou `a₂ = 1, b₁ = 0, g₂ = 0`) ;
  3. Secteur 2 `(v = 1, u ≥ 1, e_b = 1, a_b = 1)` pour `5 ≤ e₀` avec `a₀ - u ∈ {1, 2}` (système `q_b^2 + q_b + 1 = q₀^u q₃`, `q₃^2 + q₃ + 1 = q₀^a₀ q_b`) ;
  4. Secteur 2 à `e₀ ∈ {2, 3}` (`v = 0, u = 1, a₀ = 2` et `v = 1, u = 1, eb ≥ 1`).
- **Chaîne déductive atteinte (`1 → k`)** :
  1. `T26a–c + T27` (`[PROUVÉ LEAN]`) : `100 %` de `e₀ = 1` (tous `g ≥ 1`, tous `q₀`).
  2. `T12.1 + T12.3 + T28a` (`[PROUVÉ LEAN]`) : `100 %` de `q₀ < q_max ∧ 2 ≤ e_max`, `100 %` de `q₀ = q_max ∧ 4 ≤ e₀`.
  3. `T28b` (Slices 1–2 `[PROUVÉ LEAN]`, Slices 3–5 en cours Track A) : `100 %` de `e₀ = 3, q₀ = q_max, 3 ≤ e₂` + `a₂ ≥ 2` + `Case 3A e₂ ≥ 2` + Secteur 2 (`v ≥ 2`, `v = 1 u = 0`, `v = 0 u ≥ 2`, `v = 0 u = 1 a₀ ≠ 2 ∨ 6 ≤ e₀`).
  4. **`T29a` (`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[SONDE LEAN PASS]`, `16` thms)** : **`100 %` de `e₀ = 4` sur TOUT `ω(d) = 3`**.
  5. **`T29b-1 + T29b-2` (`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[SONDE LEAN PASS]`, `16` thms)** : **`100 %` de `4 ≤ e₀` sur TOUT `ω(d) = 3`** hors le seul système `(eb = 1, ab = 1, v = 1, ¬ 3 ∣ a₀ - u)`, plus **`100 %` `Case 3A` tout `e₂ ≥ 1`**, `e₂ = 2, a₂ = 0, (g₁ ≥ 1 ∨ 1 ≤ g₂ ≤ 3)`, `e₂ = 2, a₂ = 1, b₁ = 0` (tout `e₁ ≥ 1`) et `e₂ = 1, Case 3B, b₁ = 0, (g₂ = 1 ∨ a₂ = 0)`.
- **Point de rupture (le « mur »)** :
  - Sur `e₀ = 2, q₀ = q_max` : `Eq2` a `rad ≥ 2 q₀^5 √g q₁ q₂ > q₀^5 = c` (qualité *abc* `< 1` même pour `g = 1` ou `G = q₀`).
  - Sur `e₀ = 3, e₂ = 2` : `3 b₁ = 2 e₁ ± 1` (ex. `e₁ = 5, b₁ = 3` ; `e₁ = 7, b₁ = 5`) fait tendre `x₂ → 1/3` quand `e₁ → ∞`, saturant simultanément `Eq1`, `Eq2` et `ABC2` à `ε` fixé ; même phénomène sur `a₂ = 1, 1 ≤ b₁ < e₁`.
  - Sur Secteur 2 `(eb = 1, ab = 1, v = 1, a₀ - u ∈ {1, 2})` : `x₃ - x_b = (a₀ - u)/3 ≤ 2/3 < 1`, donc `ABC(E₃)` a qualité `< 1`, et `(q_b / q₀^u) ≈ q₀^((a₀-u)/3)` est irrationnel (pas de sandwich entier comme `a₀ = u + 3 m`).
- **Tentatives écartées + contre-exemples** :
  - `Eq1`/`Eq2` seuls sur `Tuple 1` `(a₀ = 1, eb = 2, ab = 3, gb = 1, g₃ = 1)` et `Tuple 2` `(a₀ = 2, eb = 2, ab = 1, gb = 2, g₃ = 1)` à `e₀ = 5` — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (contournés en pur `ℕ` via mod `11` et mod `4`, `[SONDE LEAN PASS]`).
  - `ABC2` uniforme à `ε = 1/480` sur `2 b₁ ≥ e₁ + 3` pour `e₁ → ∞` dans `(e₀ = 3, e₂ = 2, a₂ = 1)` — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (`(4 b₁ - 2 e₁ - 5)/(8 e₁ - b₁) = 1/(8 e₁ - b₁) → 0` ; remplacé par `b₁ ≥ e₁ ≥ 3` uniforme où l'excès est `≥ 872/(480 * (8 e₁ - b₁))` borné inférieurement par `1894/8 > 0`).
  - Recherche numérique de solutions premières à `(eb = 1, ab = 1, v = 1)` (`q₀ ≤ 97, u ≤ 2, k < 200`) : **`0` solution trouvée** (suggère une obstruction diophantienne/courbe de genre `≥ 1`, non encore prouvée élémentairement pour `a₀ - u ∈ {1, 2}`).
- **Action suivante proposée** :
  1. **Track A (Sprint 51)** : promouvoir **`T29a`** (`LockCOmegaThreeEoFourAllQ0Complete.lean`, `~1 250` l., `100 %` sondes `PASS`) dès `T28b + V11` clos, puis **`T29b-1`** (`LockCOmegaThreeSector2EoGeFiveComplete.lean`) et **`T29b-2`** (`LockCOmegaThreeEoThreeDeep.lean`) en modules séparés `≤ 1 400` l.
  2. **Track B (Sprint 51)** : explorer (a) une obstruction pure `ℕ` / *abc* à `4` termes ou `NTermABC` sur `(e₀ = 2, q₀ = q_max)` et `(eb = 1, ab = 1, a₀ - u ∈ {1, 2})`, ou (b) un nouveau front orthogonal à fort rendement (`Axe 3` Kanold–Fermat V4 / `Verrou B` `S_1^s` / `T24a` vérification de reprise).
