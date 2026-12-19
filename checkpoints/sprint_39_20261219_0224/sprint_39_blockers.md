# Rapport de blocages — Sprint 39 (Cycle 65)

- **Horodatage** : `2026-12-19T02:10+01:00` (`2026-12-19T01:10Z`)
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Aucune rotation déclenchée au Sprint 39 (`sprints_bloques = 0`)** : **`T22`** ([LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean), `1 826` l., `5` `@[expose] def` + `10` thms publics) et **`T23`** ([KanoldUniformExponentsV2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean), `826` l., `8` thms publics) sont **`100 %` `[PROUVÉ LEAN]`**, exportés dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) (`65` modules, `lake build` `7 843` jobs `exit 0`, `-DwarningAsError=true` `exit 0`, `18/18` `#print axioms` purs, Gate 1 & Gate 2 `PASS`).
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  - Les quatre entrées ci-dessous recensent les **4 murs mathématiques ouverts** (`[CONJECTURE / NON PROUVÉ]`, `sprints_bloques = 0`).

---

## Blocage 1 — `T21 / V8 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (mur unique commun aux **5/5** verrous résiduels Volet B de `AssemblyStatusV8.lean`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T21 + V8` est **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `LockCEoOneAllKComplete.lean` (`T21`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `100 %` de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`).
  2. [AssemblyStatusV8.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV8.lean) (`Thm 6`, `odd_perfect_bounded_of_joint_radical_and_five_locks_v8`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : supprime totalement `Poly_plane`, épisse `T17` en `k = 3` (`4 ≤ omega P.index`), intègre `T14a + T19` dans `Poly_3D`, et aligne les 5 verrous Volet B sur `K_d < omega P.index`.
  3. [sprint_36_trackB_t21_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t21_exact_verify.py) (`exit 0`, `5/5` batteries PASS) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : `Assumptions.JointRadicalBoundStmt` (`ExternalConjectures.lean:126`) quantifie `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` sans fournir de borne effective en `k` sur `C(k, η)` ni `deg(P_k)`, figeant chaque invocation à `k = omega P.index`.
- **Tentatives écartées** : approche cas-par-cas `T20` Blocs 2–4 en `Fin (k + 2)` (**`[SUPERSÉDÉ]`** par `T21`) ; borne uniforme en `k` par `BakerExplicitABCStmt` sur `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : qualité *abc* `< 1`).
- **Action suivante proposée** : laisser `V8` et `T21` clos (`proved`) ; consolider `V9` (`AssemblyStatusV9.lean`) en Track A au Sprint 40 et poursuivre l'étude des verrous sous `EffectiveABC` seul en Track B.

---

## Blocage 2 — `T19 / V8 / T22 (Frontière ultime Volet A Verrou B — [CONJECTURE / NON PROUVÉ]) : Barrière de dominance S_1^s (P.p % 12 = 1) sous EffectiveABC seul (0 Poly = 0)`

- **Sous-problème visé** : prouver sous `EffectiveABCConjectureStmt K` seul (Volet A, `0 Poly = 0`, sans `JointRadicalBoundStmt`) la finitude de `5 ≤ P.α ∧ P.m < P.p ^ P.α` lorsque `P.p ≡ 1 [12]` et les préimages se concentrent dans `S_1^s` (`291 * A(S_1^s) > 266 * P.α - 2352`, `|S_1^s| ≥ 3` pour `3 ∣ k` ou `≥ 4` pour `3 ∤ k`), ainsi que le résiduel `α = 5, p % 3 = 2` (`W ≤ 24`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T19 + V8 + T22` est **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockBGeneralAlphaDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean) (`15/15` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : Réciprocité Cyclotomique Quadratique pure `ℕ`, Réciprocité-*abc* `3 + X^2 = 4 L p^a`, `3 a_q ≤ α - 2` (`3 ∣ k`), `77 a_q < 29 α + 77` (`3 ∤ k`), `v_p = 2 → e_q ≤ 2` à `α = 5`.
  2. [AssemblyStatusV8.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV8.lean) (`Thm 2–5` + `K_24_pow3240_le_B_s1s2_as8`) — **`[PROUVÉ LEAN]`** : intègre les resserrages `T19` à coût nul sur `B`.
  3. [LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean) (`T22`, `1 826` l., `5` `@[expose] def` + `10` thms, `10/10` `#print axioms` purs, `5/5` `rfl`) — **`[PROUVÉ LEAN]`** : Miracle Produit `P.p^A(T) < 2 (∏ q^e)^2`, élimination **`100 %`** de `P.p % 3 = 2` pour tout `9 ≤ P.α` sous `EffectiveABC` seul (`0 Poly = 0`), dominance `> 91 %` de `S_1^s`, `|S_1^s| ≥ 2, 3`, seuil `W ≤ 24` à `α = 5`, et pont `assembly_v7_lock_b_product_miracle_bridge` à coût `B` nul.
  4. [sprint_38_trackB_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_38_trackB_exact_verify.py) (`exit 0`, `0.025 s`, `4/4` batteries PASS) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : pour `q ∈ S_1^s`, on a `e_q = 1` et `q ∣ P.s` donc `q ∤ P.u · P.v` ; le Miracle Produit ne donne que `p^{A(S_1^s)} < 2 P.s^2 ≈ p^{2α}/(2 v^4)`, tandis que chaque équation *abc* 3-termes individuelle `q^2 + q + 1 = L_q p^{a_q}` plafonne chaque terme à `a_q ≤ α/3 + O(1)`, compatible avec `∑ a_q ≈ α` dès `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`). Fermer `S_1^s` sans `JointRadicalBoundStmt` requiert un couplage multiplicatif simultané multi-premiers sur `σ(p^α)/2` ou une majoration `P.s < p^{α/2}`.
- **Tentatives écartées** : `p^2 ∤ q^2 + q + 1` sur `P.u` à `α = 5` via Euler-*abc* seul (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `p = 181, q = 313`) ; `Q ∤ q^2 + q + 1` pour `q ∣ (Q-1)/4` sans exception (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `Q = 13, q = 3`) ; `1 < K(1/N)` pour `N = 1..4` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `1 + 1 = 2 < 4` en `N = 1`, corrigé à `5 ≤ N`) ; Miracle Produit sur `S_1^s` couplé à `P.s < p^α / v^2` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : donne `v < p^{α/4}`, plus faible qu'Euler-*abc* dès `α ≥ 5`) ; fermeture `(e₀ = 4, e₁ = 2, e₂ = 2)` en Volet A Verrou C par `Eq2` seul (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `rad > q₀^{37/4} > q₀^9`, qualité `< 1`).
- **Action suivante proposée** : intégrer **`T22`** dans `V9` (`AssemblyStatusV9.lean`) en Track A au Sprint 40 ; attaquer en Track B les congruences modulaires/Eisenstein couplées sur `S_1^s` et le cas résiduel `α = 5, p % 3 = 2` (`W ≤ 24`).

---

## Blocage 3 — `T18 / V8 (Frontière Axe 4 — [CONJECTURE / NON PROUVÉ]) : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant inconditionnellement le levier `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T18 + V8` est **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) (`16/16` `#print axioms` purs) & [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`3/3` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : `2 621 440 * rad^8 < n^5`, `2^21 * rad^8 < n^5` (`33 550 336 < n`), destruction `H2a` à `31/50`, dichotomie `327 * K^4`, mur LP `ℚ` `5/8`.
  2. [AssemblyStatusV8.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV8.lean) — **`[PROUVÉ LEAN]`** : propage `2 621 440 * rad^8 < n^5`, `(radical n)^50 < n^31` (sur `5 ≤ α`), et la dichotomie `327 * K^4` en Volet 0, Volet A et Volet B.
  3. [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (`exit 0`, `6/6` batteries PASS) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : après destruction de `H2a` et fermeture de `6/7` sous-branches `C2`, dépasser globalement `5/8` exige une minoration en puissance de `n` de `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)`.
- **Tentatives écartées** : viser `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `8 589 869 056 = 2^16 * 131071`).
- **Action suivante proposée** : laisser `T18` et `V8` clos (`proved`) ; poursuivre en Track B l'étude de la feuille `C1 / C2(2d-iii, e_t = 1)`.

---

## Blocage 4 — `T23 (Frontière Axe 3 — [CONJECTURE / NON PROUVÉ]) : Exposants uniformes premiers e_q ∈ {6, 8, 9, 11, 14, 15} (2e + 1 premier)`

- **Sous-problème visé** : éliminer inconditionnellement (`100 % ℕ`) les 6 exposants uniformes restants `e_q ≤ 15` où `2 e_q + 1 = ℓ ∈ {13, 17, 19, 23, 29, 31}` est premier (`M^{12}, M^{16}, M^{18}, M^{22}, M^{28}, M^{30}`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(les 4 cas composites `e_q ∈ {10, 12, 16, 17}` + 3 classes infinies `mod 21, 33, 35` sont désormais **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `SteuerwaldExtended.lean`, `EvenExponentsObstructions.lean`, `KanoldUniformExponents.lean` — **`[PROUVÉ LEAN]`** : ferment `e_q ∈ {1, 2, 3, 4, 5, 7, 13}` et prouvent `13 ∣ n`, `{17, 19, 23, 29, 31} ⊆ m.pf`.
  2. [KanoldUniformExponentsV2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean) (`T23`, `826` l., `8` thms publics, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme les **3 classes infinies** `mod 21, 33, 35` et les **4 exposants complets zéro-branchement** `e_q ∈ {10, 12, 16, 17}` (`118` arêtes `< 310 000`).
  3. [sprint_38_trackB_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_38_trackB_exact_verify.py) (`exit 0`, `0.025 s`, `118` arêtes `< 310 000`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : quand `2 e + 1 = ℓ` est premier, seul `Φ_ℓ(q)` (degré `ℓ - 1 ≥ 12`) est disponible ; les valeurs `Φ_ℓ(ℓ)` dépassent `10^14` et comportent très peu de facteurs premiers `< 2 × 10^6` congrus à `3 (mod 4)`, empêchant d'atteindre `cap + 1` sans certificats Pocklington multi-étages `> 2^40` ni branchement `P.p = r` pour `r ≡ 1 [4]`.
- **Tentatives écartées** : recherche zéro-branchement pure (`r < 2 × 10^6`, `r ≡ 3 [4]`) sur `e_q ∈ {6, 8, 9, 11, 14, 15}` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : s'arrête à `0/20` en `e = 9`, `0/32` en `e = 15`, `2/18` en `e = 8` avec `σ(17^16) = 10949 · 1749233 · 2699538733` tous `≡ 1 [4]`, `2/24` en `e = 11`, `5/14` en `e = 6`, `5/30` en `e = 14`).
- **Action suivante proposée** : intégrer **`T23`** dans `V9` (`AssemblyStatusV9.lean`) en Track A au Sprint 40 ; explorer ultérieurement en Track B `e_q = 6` (`σ(13^12) = 53 · 264031 · 1803647` avec `264031, 1803647 ≡ 3 [4]`, Pocklington `powModFuelK6 64`) et/ou `e_q ∈ {25, 31}`.
