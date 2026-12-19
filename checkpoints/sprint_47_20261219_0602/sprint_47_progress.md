# Rapport d'avancement — Sprint 47 (Cycle 73)

- **Horodatage** : `2026-12-19T05:59:51+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009`
- **Voies actives** : Track A (Lean `xhigh`, `code=0`, **VALIDÉ**) | Track B (Math+SymPy `xhigh`, `code=3` `print_timeout 25m0s`, DAG + `5` scripts livrés) | Track C (`code=0`)
- **Statut compilation Lean** : **`statut Lean = 1` — `lake build` VALIDÉ (`7 861` jobs, `74` modules dans `Strategy.Proofs`, `0` `sorry` nouveau hors les `2` conjectures ouvertes `OddPerfect.lean:16` et `EvenPerfect.lean:70`, `0` primitive interdite, `0 instance` nouvelle [`IMP-06`], vérification ciblée `Proofs.lean` + `LockCEoOneOmegaThreeB5Bounds.lean` + `LockCEoOneOmegaThreeB5Complete.lean` PASS, `#print axioms` vérifié = `[propext, Classical.choice, Quot.sound]`)**

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A — Clôture `100 %` de **`T27`**)

**Percée Volet A (`0 Poly = 0`, `EffectiveABCConjectureStmt K` seul à `N = 480`, coût NUL sur `R` et `B` dans `AssemblyStatusV10`)** : la 5e et dernière scission **`B5`** (`q₀ % 3 = 1, d.pf = {q₀, q₁, 3}, c₀ = 0, d₀ = 1, f₀ = 1`) est intégralement formalisée, fermant **`100 %` de `P.α = 1 ∧ omega P.index = 3 ∧ P.m.factorization q₀ = 1`** (tous `g ≥ 1`) en Volet A !

| Fichier (`strategy/Strategy/Proofs/`) | Taille & contenu | Verdict & axiomes |
| :--- | :--- | :--- |
| [LockCEoOneOmegaThreeB5Bounds.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Bounds.lean) | **`1 533` lignes**, `25` théorèmes publics (`20` utilitaires `_b5` + `5` théorèmes principaux : `sigma_prime_pow_ne_three_pow` [Lemme Nucléaire `σ(t^(2e)) ≠ 3^a`], `b1_and_b4_impossible_pure_nat`, `b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy`, `b5_c1_eq_one_extra_pure_v_q1_bound_n480`, `b5_q1_and_three_pow_bounds_n480_abc`), `0 instance` [`IMP-06`] | **`[PROUVÉ LEAN]`** — contrôle hôte + `lake build` `7 861` jobs PASS ; **`5/5` théorèmes principaux `#print axioms`** = `[propext, Classical.choice, Quot.sound]` |
| [LockCEoOneOmegaThreeB5Complete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean) | **`1 395` lignes**, **`5` théorèmes publics** (`alpha_one_omega_three_e0_one_b5_complete_n480_abc` [`rad(P.index) < K(1/480)^317`], **`alpha_one_omega_three_e0_one_complete_all_g_n480_abc`** [clôture `100 %` Volet A `P.α = 1 ∧ ω(d) = 3 ∧ e₀ = 1` tout `g ≥ 1`], **`assembly_v10_e0_one_omega_three_complete_bridge`** [pont coût nul sur `ResLockCOmegaGe3G1V10` et `ResLockCOmegaGe3GGt1V10`], `alpha_one_omega_three_e0_one_complete_finite_of_abc` [4 variantes *abc*], `descartesSpoof_and_b5_complete_filter`), `0 instance` [`IMP-06`] | **`[PROUVÉ LEAN]`** — contrôle hôte + `lake build` `7 861` jobs PASS ; **`5/5` théorèmes publics `#print axioms`** = `[propext, Classical.choice, Quot.sound]` |
| [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) | **`76` lignes** (`+2` exports : lignes `75–76`, portant `Strategy.Proofs` de `72` à **`74` modules**) | **`[PROUVÉ LEAN]`** — contrôle hôte + `lake build` PASS |

- **Bilan Track A** : `+2 930` lignes Lean nettes (`+2` modules, `30` déclarations publiques, `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `0 instance` nouvelle). Le compteur `sprints_bloques` de **`T27`** retombe de **`1 → 0`** et **`T27`** passe à **`proved`**.

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober` / Track B)

Cinq nouveaux scripts autonomes (`0 float`, arithmétique exacte + sondes Lean `v4.37.0` lecture seule `lake env lean -DwarningAsError=true --stdin`, zéro `.lean` modifié) ont été produits et vérifiés dans `proofs_or_notes/scripts/` pour la piste **`T28`** (scindée en **`T28a`** et **`T28b`**) :

| Artefact (`proofs_or_notes/scripts/`) | Statut | Portée & résultat vérifié |
| :--- | :---: | :--- |
| [sprint_47_trackB_exact_constants.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_exact_constants.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`exit 0`, `6.5 ms`, `2 820` nœuds AST, `0 float`) | Audite `100 %` des constantes entières de `T28b` (`(1,1)/(2,2)/(3,3)`, `a₂ ≥ 3`, `a₂ = 2`, tous les sous-cas `e₂ ∈ {3, 4}`, dichotomies `e₁ = 5, 6`, `b₁ = 3`, `b₁ ≥ 4`, Secteur 2 + `5 L^2 + 8 L + 8 ≡ 5 [8]`), toutes `≤ hR_v10` (**coût NUL sur `R` et `B`**). |
| [sprint_47_trackB_audit.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_audit.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`exit 0`, `3 376` nœuds AST, `0 float`) | Audite `e₂ = 4, b₁ ≥ 3` (`M₉₆^136` / `M₄₈₀^30`), balayage discret `(g₁, g₂)` pour `(5,3,1,2)` et `(6,3,1,3)`, `Case 3A` (`M₉₆^164` / `M₄₈₀^33`), `G = q₀` (`q₀^175`), Secteur 2 `e₀ ≥ 6` (`M₉₆^15`), et contre-exemples `g = q₀^2 - q₀ - 1`. |
| [sprint_47_trackB_lean_probe_mod1.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod1.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** *(sonde noyau Lean `-DwarningAsError=true` `exit 0`, `14.91 s`, `4/4` axiomes purs — non encore intégré en module `.lean`)* | Compile intégralement les 4 théorèmes principaux de **`T28a`** (`master_sigma_max_val_ge_two_abc`, `omega_three_q0_max_universal_product_miracle_pure_nat`, `alpha_one_omega_three_q0_max_e0_four_complete_abc`, `assembly_v10_e0_four_q0_max_bridge`). |
| [sprint_47_trackB_lean_probe_mod2.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod2.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** *(sonde noyau Lean `-DwarningAsError=true` `exit 0`, `8.96 s`, `9/9` axiomes purs)* | Compile intégralement les `9` lemmes purs `ℕ` de **`T28b`** (dont le kill pur `ℕ` `(e₁, e₂) ∈ {(1,1), (2,2), (3,3)}` supprimant le dernier tuple survivant `(3,3,1,2)`, `a₂ = 2`, `sector2_v1_eb1_ab2_impossible_pure_nat`, et les dichotomies `omega` pour `e₁ ∈ {5, 6}`). |
| [sprint_47_trackB_lean_probe_mod2_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod2_abc.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** *(sonde noyau Lean `-DwarningAsError=true`, `3/3` + `4e` vérifié, axiomes purs)* | Compile les moteurs *abc* de **`T28b`** (`e0_three_eq1_exact_n_abc`, `e0_three_eq2_G1_exact_n_abc`, `sector2_v0_u1_a0_eq_two_e0_ge_six_n96_abc`, `e0_three_q0_dvd_g_add_one_n96_abc`). |

### Falsifications captées avant formalisation (`[RÉFUTÉ + CONTRE-EXEMPLE]`)

1. **`¬ (q₀ ∣ P.v)` depuis `g < q₀^2` seul** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `q₀ = 7, e₀ = 2, g = 41 = 7^2 - 7 - 1` (`79` premiers `q₀ < 500` donnent `g = q₀^2 - q₀ - 1` à `≤ 2` facteurs premiers). Correctif validé : `q₀ ∣ P.v → g = q₀^2 - q₀ - 1`.
2. **`q₀^2 ∤ g * (q₀ - 1) - 1` en `G = q₀` depuis `g < q₀^2` seul** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : à `g = q₀^2 - q₀ - 1`, `g * (q₀ - 1) - 1 = q₀^2 * (q₀ - 2)` (`G = q₀^2`). Correctif : disjonction `g = q₀^2 - q₀ - 1` (fermé par `Eq1`, `q₀^2 < 2 g`).
3. **Borne `S < q_b^2` en Secteur 2 `(v = 1, e_b = 1, a_b = 2)`** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : à `L = q_b - 2`, `S = 2 q_b^2 - 3 q_b + 3 > q_b^2` (mais `< 2 q_b^2`, forçant `S = q_b^2` et `(2 q_b - (L + 2))^2 = 5 L^2 + 8 L + 8 ≡ 5 [8]`, impossible en `100 % ℕ`).
4. **`q₃^2 < q₀^3` appliqué à `2 ≤ a₀` (Secteur 2 `v = 0, u = 1, 6 ≤ e₀`)** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : faux pour `a₀ ≥ 3` (`q₃^2 + q₃ + 1 ≥ q₀^3`, déjà fermé par `(q₀ q_b)^7 < 8 q₃^6`). Correctif : restreint à `a₀ = 2`.
5. **`ABC2` sur `(e₀ = 3, e₂ = 3, b₁ = 3, e₁ = 5, a₂ = 0)`** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `(b₁ - 1) x₁ - x₂ = -1/60 < 0`. Correctif : `x₁ + x₂ = 19/60 < 460/1443` ferme directement à `N = 480` (`M₄₈₀^622 ≤ M₄₈₀^745`).
6. **`e₂ = 4, b₁ = 1` à `N = 96`** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : marge `-50 ≤ 0` à `N = 96`, mais `+334 > 0` à `N = 480` (`M₄₈₀^39`).
7. **`hm : 5 ≤ m` dans `master_b1_core_t28m1`** — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : à `m = 5, c = 2`, `(3m - 1)c = 28 < 30 = 5m + 5`. Correctif : `8 ≤ m`.

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **Fiche DAG complète livrée** : [sprint_47_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_47_trackB_dag.md) (`248` lignes) — **`[ESQUISSE COMPLÈTE]`** (avec sondes noyau Lean passées et guide anti-rollback Lean `v4.37.0` en `7` règles) scindant **`T28`** en deux modules atomiques `≤ 1 350` lignes à **coût NUL sur `R` et `B` dans `AssemblyStatusV10`** :
  1. **`T28a`** (`strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean`, `~1 050` l., `4` tranches) : Master `c ≥ 2` (`9^21 M₀^29 ∧ M₉₆^17`), Miracle Produit universel `100 % ℕ` (`g < q₀^2`), **clôture `100 %` de `e₀ = 4, q₀ = q_max`** (tout `g ≥ 1`), pont `AssemblyStatusV10`, finitude 4-variantes & `descartesSpoof`.
  2. **`T28b`** (`strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean`, `~1 350` l., `5` tranches) : kill pur `ℕ` `(e₁, e₂) ∈ {(1,1), (2,2), (3,3)}`, **clôture `100 %` de `e₀ = 3, q₀ = q_max, 3 ≤ e₂`** (**ZÉRO exception**, y compris `(3,3,1,2)`, `(5,3,1,2)` et `(6,3,1,3)`), `Case 3A` (`e₂ ≥ 2`), `Case 3B` (`a₂ ≥ 2`), fermetures majeures du Secteur 2 (`q₀ < q_max, e_max = 1`), pont `AssemblyStatusV10`, finitude 4-variantes & `descartesSpoof`.
- **Ce qui demeure `[CONJECTURE / NON PROUVÉ]`** : les `3` dernières poches de `ω(d) = 3` en Volet A après `T27 + T28a + T28b` (`e₀ = 2, q₀ = q_max` ; `e₀ = 3, q₀ = q_max, e₂ ∈ {1, 2}` ; résidus du Secteur 2 `e₀ ≤ 5`/`6`) ainsi que les 3 murs transversaux (`K_d < ω(d)` en Volet B, dominance `S_1^s` en Verrou B, feuille radicale `C1/C2` et exposants premiers `e_q ∈ {6,8,9,11,14,15}`).

---

## 4. Gain réel par rapport au sprint précédent

- **Track A (Lean)** : après le rollback du Sprint 46, **`T27` est 100 % `[PROUVÉ LEAN]` et validé par `lake build` (`7 861` jobs, `74` modules, `+2 930` l., `10/10` `#print axioms` purs)**. En Volet A sous `EffectiveABC` seul (`0 Poly = 0`), la branche **`P.α = 1 ∧ ω(P.index) = 3 ∧ e₀ = 1`** est désormais **intégralement fermée pour tout `g ≥ 1`** (plus aucune scission résiduelle `B1–B5`), et **`AssemblyStatusV10`** dispose d'un pont direct à coût nul forçant `2 ≤ P.m.factorization q₀` dès `ω(P.index) = 3` !
- **Track B (Math + SymPy + Sondes Lean)** : le DAG complet **`T28a + T28b`** élimine les 3 derniers obstacles de `e₀ = 3, e₂ ≥ 3` (`(3,3,1,2)` tué en `100 % ℕ` ; `(5,3,1,2)` et `(6,3,1,3)` fermés à `N = 480` avec marges `+97` et `+505`), compile déjà l'intégralité de **`T28a`** et tout le socle de **`T28b`** dans le noyau Lean `v4.37.0` (`-DwarningAsError=true`), et écarte **7 faux raccourcis** avant toute écriture `.lean`.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 48)** : promouvoir **`T28a`** (`strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean`, `~1 050` l. — les 4 théorèmes cœurs sont déjà compilés dans `sprint_47_trackB_lean_probe_mod1.py` !) puis enchaîner sur **`T28b`** (`strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean`, `~1 350` l.) en appliquant strictement la quarantaine `T-7 min` (`IMP-11`), avant la consolidation maîtresse **`V11`** (`AssemblyStatusV11.lean` unifiant `T26 + T27 + T28a + T28b`).
- **Track B (Sprint 48)** : au choix (a) préparer les coupes `e₀ = 3, q₀ = q_max, e₂ = 2` hors la bande étroite `2 e₁ - 4 ≤ 3 b₁ ≤ 2 e₁` et l'analyse `r^(2e_r) ∣ P.p + 1` sur `e₀ = 2, q₀ = q_max, g = 1`, ou (b) préparer les sondes Lean de la reprise scindée **`T24a` / `T24b`** (`OmegaIndexLeTwoCore.lean` ≤ `1 500` l. + Split-Miracle `α = 5 ∧ p % 3 = 2`) et du blueprint **`V11`**.
