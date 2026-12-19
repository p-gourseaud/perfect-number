# Rapport de blocages — Sprint 47 (Cycle 73)

- **Horodatage** : `2026-12-19T05:59:51+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Clôture sans rotation** : **`T27`** (`LockCEoOneOmegaThreeB5Bounds.lean` + `LockCEoOneOmegaThreeB5Complete.lean`) a été intégralement validé par `lake build` (`7 861` jobs, `74` modules, `10/10` `#print axioms` purs) au Sprint 47 : **`proved` (`sprints_bloques : 1 → 0`)**.
  - **Aucune nouvelle piste n'atteint `sprints_bloques >= 2`** au Sprint 47 ; **`T5`** et **`T24`** (monolithique) restent archivés en `blocked` (`sprints_bloques = 2`). **`T28`** est scindé en **`T28a` + `T28b`** (`todo`, `sprints_bloques = 0`) avec **`V11`** (`todo`, `sprints_bloques = 0`) en consolidation cible.
  - Les **5 sections** ci-dessous documentent les 3 dernières poches de `ω(d) = 3` en Volet A (Blocages 1–2) et les 3 murs structurels transversaux (`[CONJECTURE / NON PROUVÉ]`, Blocages 3–5).

---

## Blocage 1 — `T28 / Volet A ω(d) = 3 (Poches résiduelles e₀ = 2 et e₀ = 3, e₂ ∈ {1, 2}) : Murs de qualité abc ≤ 1 et bande aveugle 2 e₁ - 4 ≤ 3 b₁ ≤ 2 e₁`

- **Sous-problème visé** : après promotion de `T28a` (`100 % e₀ = 4, q₀ = q_max`) et `T28b` (`100 % e₀ = 3, q₀ = q_max, 3 ≤ e₂`), achever la clôture **`100 %`** de `P.α = 1 ∧ omega P.index = 3 ∧ q₀ = q_max` sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), soit éliminer les 2 dernières poches `q₀ = q_max` : (i) **`e₀ = 2, q₀ = q_max`** (tous `g ≥ 1`, notamment `g = 1` où `P.p = Φ₅(q₀)`), et (ii) **`e₀ = 3, q₀ = q_max, e₂ ∈ {1, 2}`** (`Case 3B` `a₀ = b₀ = 1, a₂ ≤ 1, (e₁, e₂) ∉ {(1,1), (2,2)}` et `Case 3A` `e₂ = 1, a₀ = 0, b₀ = 1, a₂ = 1`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0` *(nouvelle frontière dégagée par la clôture de `T27` et le DAG `T28a + T28b`)*.
- **Chaîne déductive atteinte** :
  1. `T12` ([LockCOmegaGeThreeTight.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaGeThreeTight.lean)) & `T13b` ([LockCEoThreeFourTight.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoThreeFourTight.lean)) — **`[PROUVÉ LEAN]`** : ferment `5 ≤ e₀`, `e₀ = 3, g_unram = 1`, `e₀ = 3, 5 ≤ e₂`, `e₀ = 3, e₂ = 3, 7 ≤ e₁`, `e₀ = 4` Cas A.
  2. `T26a–c` + **`T27`** ([LockCEoOneOmegaThreeB5Bounds.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Bounds.lean), [LockCEoOneOmegaThreeB5Complete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean)) — **`[PROUVÉ LEAN]`** : ferment **`100 %` de `e₀ = 1, ω(d) = 3`** (tous `g ≥ 1`).
  3. **`T28a`** ([sprint_47_trackB_lean_probe_mod1.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod1.py)) & **`T28b`** ([sprint_47_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_47_trackB_dag.md)) — **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** (sondes noyau Lean PASS) : ferment **`100 %` de `e₀ = 4, q₀ = q_max`** et **`100 %` de `e₀ = 3, q₀ = q_max, 3 ≤ e₂`** (zéro exception, y compris `(3,3,1,2)`, `(5,3,1,2)` et `(6,3,1,3)`).
- **Point de rupture (le « mur »)** :
  - **Poche `e₀ = 2, g = 1`** : dans `Eq2`, `q₀^5 + (q₀ - 2) = 2 (q₀ - 1) P.s P.v^2` a `c ≈ q₀^5` contre `rad ≈ 2 q₀^5 √(P.s) ≥ 2 q₀^5` (**qualité *abc* `≤ 1`**), et les équations pur-`v` `r_i^2 + r_i + 1 = q₀ A_i` ont aussi qualité `≤ 1` dès `v_{q₀}(σ(r_i^(2e_i))) = 1`.
  - **Poche `e₀ = 3, e₂ ∈ {1, 2}`** : pour `e₂ = 2, a₂ = 0, g₁ = 0, g₂ = 4`, la bande **`2 e₁ - 4 ≤ 3 b₁ ≤ 2 e₁`** tombe dans l'angle mort `[2 - 2(x₁ + x₂), 1 + rad_g]` entre `Eq1` et `Eq2` (`3 x₂ ≤ 1 ≤ 3 x₂ + x₁/2`) ; pour `e₂ = 1, a₂ = 1, b₀ = 1`, `x₂ ≈ 1/2` empêche `Eq1 + Eq2` de battre `1`.
- **Tentatives écartées** :
  - `¬ (q₀ ∣ P.v)` depuis `g < q₀^2` seul (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `q₀ = 7, e₀ = 2, g = 41 = 7^2 - 7 - 1`).
  - `ABC2` sur `(e₀ = 3, e₂ = 3, b₁ = 3, e₁ = 5, a₂ = 0)` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `(b₁ - 1) x₁ - x₂ = -1/60 < 0` ; remplacé par `x₁ + x₂ = 19/60` à `N = 480`).
  - `Eq2` direct à `e₀ = 2, g = 1` ([sprint_46_trackB_test3.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_test3.py), qualité *abc* `≤ 1`).
- **Action suivante proposée** : promouvoir d'abord **`T28a`** puis **`T28b`** sur Track A (Sprint 48), puis explorer en Track B les coupes `e₀ = 3, e₂ = 2` hors la bande `2 e₁ - 4 ≤ 3 b₁ ≤ 2 e₁` et l'approche `r^(2e_r) ∣ P.p + 1` (à la `T27`) sur `e₀ = 2, q₀ = q_max, g = 1`.

---

## Blocage 2 — `T28b / Volet A ω(d) = 3 (Secteur 2 : q₀ < q_max, e_max = 1) : Résidus non uniformes (v = 0, u = 1, a₀ = 2, e₀ ≤ 5) & (v = 1, u ≥ 1, e₀ ≤ 6)`

- **Sous-problème visé** : fermer les deux dernières poches du Secteur 2 (`P.α = 1, ω(d) = 3, q₀ < q_max, e_max = 1`) sous `EffectiveABCConjectureStmt K` seul : (i) **`v = 0, u = 1, a₀ = 2, a_b ≠ 2, 2 ≤ e₀ ≤ 5`**, et (ii) **`v = 1, 1 ≤ u, (e_b = 1 ∧ a_b = 1) ∨ (2 ≤ e_b ∧ e₀ ≤ 6)`**. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `T12` ([LockCOmegaGeThreeTight.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaGeThreeTight.lean)) — **`[PROUVÉ LEAN]`** : ferme `q₀ < q_max, 2 ≤ e_max` et `5 ≤ e₀` (via `T12.3` dès `g_unram` contrôlé).
  2. **`T28a` + `T28b`** ([sprint_47_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_47_trackB_dag.md), [sprint_47_trackB_lean_probe_mod2.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod2.py), [sprint_47_trackB_lean_probe_mod2_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_47_trackB_lean_probe_mod2_abc.py)) — **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** (sondes Lean PASS) : ferment `v ≥ 2` (`Master c ≥ 2`), `v = 1, u = 0` (`K₀^26`), `v = 0, u ≥ 2` (`K₀^28`), `v = 0, u = 1` pour `a₀ ≠ 2 ∨ a_b = 2 ∨ 6 ≤ e₀` (`M₉₆^38` / `M₉₆^15`), `v = 1, e_b = 1, a_b = 2` (pur `ℕ` `5 L^2 + 8 L + 8 ≡ 5 [8]`), et `v = 1, 2 ≤ e_b, a₀ ≤ 2, u = 1, a_b ≤ 2, 7 ≤ e₀` (`M₄₈₀^6`).
- **Point de rupture (le « mur »)** :
  - Sur `(v = 0, u = 1, a₀ = 2, a_b ≥ 3)` à `e₀ ≤ 5`, `x₀ + x_b = (4 e_b + 2) / (4 e_b + a_b) → 1` quand `e_b → ∞`, interdisant toute borne uniforme à `N` fixe en `e_b`.
  - Sur `(v = 1, e_b = 1, a_b = 1)`, `2 e₀ = a₀ + u` plafonne `(2 e₀ - 5) x₀ ≈ 2 < 6 ≈ 3 (x_b + 1)`.
- **Tentatives écartées** :
  - Borne `q₃^2 < q₀^3` pour `2 ≤ a₀` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : faux pour `a₀ ≥ 3`).
  - Borne `S < q_b^2` en `(v = 1, e_b = 1, a_b = 2)` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `L = q_b - 2 ⇒ S = 2 q_b^2 - 3 q_b + 3 > q_b^2` ; corrigé par `S < 2 q_b^2 ⇒ S = q_b^2` et obstruction mod `8`).
  - Borne uniforme en `e_b` sur `(v = 0, u = 1, a₀ = 2, a_b ≥ 3)` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `e_b = 100, a_b = 3 ⇒ x₀ + x_b = 402/403`).
- **Action suivante proposée** : formaliser la partie prouvée dans **`T28b`** (`LockCOmegaThreeEoThreeAndSector2.lean`) et sonder en Track B si `kuhnel_omega_ge_six` / diviseurs de `P.p + 1` brisent `(v = 0, u = 1, a₀ = 2, e₀ ∈ {2,3,4,5})`.

---

## Blocage 3 — `T21 / V10 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (mur unique commun aux **5/5** verrous résiduels Volet B de [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean)). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockCEoOneAllKComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean) (`T21`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `100 %` de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`).
  2. [LockCEoOneOmegaThreeVoletAComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeVoletAComplete.lean) (`T26a`) & [LockCEoOneOmegaThreeB5Complete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean) (`T27`) — **`[PROUVÉ LEAN]`** : `sum_pure_v ≤ 1` tout `g ≥ 1` tout `ω(d) ≥ 1`, et clôture `100 %` `ω(d) = 3, e₀ = 1` en Volet A sans `Poly_plane`.
  3. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : aligne les `5` verrous Volet B sur `K_d < omega P.index`.
- **Point de rupture (le « mur »)** : `Assumptions.JointRadicalBoundStmt` quantifie `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` sans contrôle effectif en `k` sur `C(k, η)` ni `deg(P_k)`, figeant chaque invocation à `k = omega P.index`.
- **Tentatives écartées** : approche cas-par-cas `T20` Blocs 2–4 en `Fin (k + 2)` (**`[SUPERSÉDÉ]`** par `T21`) ; borne uniforme en `k` par `BakerExplicitABCStmt` sur `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : qualité *abc* `< 1`).
- **Action suivante proposée** : consolider `T26 + T27 + T28a + T28b` dans **`V11`** (`AssemblyStatusV11.lean`) et poursuivre la recherche d'invariants indépendants de `ω(d)` en Volet A.

---

## Blocage 4 — `T19 / T22 / V10 (Frontière Volet A Verrou B — [CONJECTURE / NON PROUVÉ]) : Dominance S_1^s (P.p % 12 = 1) & α = 5, p % 3 = 2 sous EffectiveABC seul`

- **Sous-problème visé** : sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), fermer en Verrou B la concentration dans `S_1^s` (`P.p ≡ 1 [12]`, `|S_1^s| ≥ 3` / `≥ 4`) et `α = 5, p % 3 = 2` (`W ≤ 24`, `3 ≤ |S_p|`) sur `ResLockB*V10`. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean) (`T22`, `10/10` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : élimine `100 %` de `P.p % 3 = 2` pour `9 ≤ P.α` sous `EffectiveABC` seul, prouve la dominance `S_1^s` et force `W ≤ 24` à `α = 5`.
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : propage `T22` à coût `B` nul dans `ResLockB*V10`.
- **Point de rupture (le « mur »)** : chaque équation *abc* 3-termes `q^2 + q + 1 = L_q p^{a_q}` plafonne `a_q ≤ α/3 + O(1)`, compatible avec `∑ a_q ≈ α` dès `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`).
- **Tentatives écartées** : réciprocité `Φ₅` sur `D * q = p^2 ± p + 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**, `D ≫ p^{1/4}` insuffisant) ; `p^2 ∤ q^2 + q + 1` sur `P.u` (`p = 181, q = 313`) ; `Q ∤ q^2 + q + 1` (`Q = 13, q = 3`).
- **Action suivante proposée** : après promotion de `T28a + T28b` et consolidation `V11`, reprendre la scission **`T24a` / `T24b`** (`OmegaIndexLeTwoCore.lean` ≤ `1 500` l. incluant le Split-Miracle `α = 5 ∧ p % 3 = 2`) et explorer des couplages multi-composantes sur `S_1^s`.

---

## Blocage 5 — `T18 & T25b / V10 (Frontières Axes 3 & 4 — [CONJECTURE / NON PROUVÉ]) : Feuille radicale C1/C2 sous 5/8 (n ≤ K^100) & exposants uniformes premiers e_q ∈ {6, 8, 9, 11, 14, 15}`

- **Sous-problème visé** : (a) **Axe 4** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`) ; (b) **Axe 3** : éliminer inconditionnellement (`100 % ℕ`) les `6` exposants uniformes `e_q ≤ 15` à `2 e_q + 1 = ℓ ∈ {13, 17, 19, 23, 29, 31}` premier (`M^{12}..M^{30}`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) & [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`19/19` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : `2 621 440 * rad^8 < n^5`, `2^21 * rad^8 < n^5` (`33 550 336 < n`), destruction `H2a` à `31/50`, dichotomie `327 * K^4`, mur LP `ℚ` `5/8`.
  2. `SteuerwaldExtended`, `EvenExponentsObstructions`, `KanoldUniformExponents{,V2,V3}` — **`[PROUVÉ LEAN]`** : **`16`** exposants uniformes éliminés (`e_q ∈ {1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17, 25, 31, 34, 49, 62}`) + `6` classes infinies (`mod 21, 33, 35 [x2], 25, 51`).
- **Point de rupture (le « mur »)** :
  - **Axe 4** : dépasser `5/8` globalement requiert une minoration en puissance de `n` (`m / rad(m) ≥ n^(1/100)`) sur la feuille `C1 / C2(2d-iii, e_t = 1)`.
  - **Axe 3** : pour `2 e + 1 = ℓ ≥ 13` premier, seul `Φ_ℓ(q)` (degré `≥ 12`) est disponible ; sans Pocklington multi-étages `> 2^40` et branchement `r ≡ 1 [4]`, les chaînes zéro-branchement s'interrompent.
- **Tentatives écartées** : `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `8 589 869 056 = 2^16 * 131071`) ; recherche zéro-branchement `r < 2 × 10^6, r ≡ 3 [4]` sur `e_q ∈ {6, 8, 9, 11, 14, 15}` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**).
- **Action suivante proposée** : laisser `T18` et `T25b` clos (`proved`) ; réserver les pistes Axe 3/4 à des sprints ultérieurs (exposants composites `e_q ∈ {64, 73}` ou Pocklington multi-étages sur `e_q = 6`) une fois **`T28a + T28b + V11`** consolidés.
