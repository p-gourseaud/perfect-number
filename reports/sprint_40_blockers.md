# Rapport de blocages — Sprint 40 (Cycle 66)

- **Horodatage** : `2026-12-19T02:48+01:00` (`2026-12-19T01:48Z`)
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Aucune rotation déclenchée au Sprint 40 (`sprints_bloques = 0`)** : **`V9`** ([AssemblyStatusV9.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV9.lean), `1 893` l., `6` `@[expose] def` + `8` thms publics) est **`100 %` `[PROUVÉ LEAN]`**, exporté dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) (`66` modules, `lake build` `7 845` jobs `exit 0`, `-DwarningAsError=true` `exit 0`, `8/8` `#print axioms` purs, `6/6` `rfl` `PASS`, Gate 1 & Gate 2 `PASS`).
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  - Les quatre entrées ci-dessous recensent les **4 murs mathématiques ouverts** (`[CONJECTURE / NON PROUVÉ]`, `sprints_bloques = 0`).

---

## Blocage 1 — `T21 / V9 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (mur unique commun aux **5/5** verrous résiduels Volet B de `AssemblyStatusV9.lean`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T21 + V9` est **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `LockCEoOneAllKComplete.lean` (`T21`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `100 %` de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`).
  2. [AssemblyStatusV9.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV9.lean) (`Thm 6`, `odd_perfect_bounded_of_joint_radical_and_five_locks_v9`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : propage `T22 + T23` dans les 5 verrous Volet B (`ResLockBNot3V9`, `ResLockBAlphaGe17V9`, `hResC_alpha_ge5_J`, `ResLockCOmegaGe3G1V9`, `ResLockCOmegaGe3GGt1V9`) tout en conservant `0 Poly_plane` et l'alignement `K_d < omega P.index`.
  3. [sprint_40_trackA_v9_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_40_trackA_v9_verify.py) (`exit 0`, `4/4` batteries PASS) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : `Assumptions.JointRadicalBoundStmt` (`ExternalConjectures.lean:126`) quantifie `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` sans fournir de borne effective en `k` sur `C(k, η)` ni `deg(P_k)`, figeant chaque invocation à `k = omega P.index`.
- **Tentatives écartées** : approche cas-par-cas `T20` Blocs 2–4 en `Fin (k + 2)` (**`[SUPERSÉDÉ]`** par `T21`) ; borne uniforme en `k` par `BakerExplicitABCStmt` sur `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : qualité *abc* `< 1`).
- **Action suivante proposée** : laisser `V9` clos (`proved`) ; poursuivre en Track B l'étude de réductions ne dépendant pas de `ω(d)` borné (ou l'extension de `V9` via `T24` `ω(d) ≤ 2`).

---

## Blocage 2 — `T19 / T22 / V9 (Frontière ultime Volet A Verrou B — [CONJECTURE / NON PROUVÉ]) : Barrière de dominance S_1^s (P.p % 12 = 1) sous EffectiveABC seul (0 Poly = 0)`

- **Sous-problème visé** : prouver sous `EffectiveABCConjectureStmt K` seul (Volet A, `0 Poly = 0`, sans `JointRadicalBoundStmt`) la finitude de `5 ≤ P.α ∧ P.m < P.p ^ P.α` lorsque `P.p ≡ 1 [12]` et les préimages se concentrent dans `S_1^s` (`266 * P.α < 291 * A(S_1^s) + 2352`, `|S_1^s| ≥ 2` / `≥ 3`), ainsi que le résiduel `α = 5, p % 3 = 2` (`W ≤ 24`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T19 + T22 + V9` est **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockBGeneralAlphaDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean) (`15/15` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : Réciprocité Cyclotomique Quadratique pure `ℕ`, Réciprocité-*abc* `3 + X^2 = 4 L p^a`, `3 a_q ≤ α - 2` (`3 ∣ k`), `77 a_q < 29 α + 77` (`3 ∤ k`).
  2. [LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean) (`10/10` `#print axioms` purs, `5/5` `rfl`) — **`[PROUVÉ LEAN]`** : élimination **`100 %`** de `P.p % 3 = 2` pour `9 ≤ P.α`, dominance `> 91 %` de `S_1^s`, seuil `W ≤ 24` à `α = 5`.
  3. [AssemblyStatusV9.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV9.lean) (`Thm 2–5` + `K_96_pow6912_le_B_as9`) — **`[PROUVÉ LEAN]`** : intègre tous les resserrages `T22` dans `ResLockBNot3V9`, `ResLockBAlpha5V9` et `ResLockBAlphaGe17V9` à coût nul pour `N = 24, 96` et sans `M₄₈`.
  4. [sprint_40_trackA_v9_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_40_trackA_v9_verify.py) (`exit 0`, `4/4` batteries PASS) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : pour `q ∈ S_1^s`, on a `e_q = 1` et `q ∣ P.s` donc `q ∤ P.u · P.v` ; le Miracle Produit ne donne que `p^{A(S_1^s)} < 2 P.s^2 ≈ p^{2α}/(2 v^4)`, tandis que chaque équation *abc* 3-termes individuelle `q^2 + q + 1 = L_q p^{a_q}` plafonne chaque terme à `a_q ≤ α/3 + O(1)`, compatible avec `∑ a_q ≈ α` dès `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`). Fermer `S_1^s` sans `JointRadicalBoundStmt` requiert un couplage multiplicatif simultané multi-premiers sur `σ(p^α)/2` ou une majoration `P.s < p^{α/2}`.
- **Tentatives écartées** : `p^2 ∤ q^2 + q + 1` sur `P.u` à `α = 5` via Euler-*abc* seul (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `p = 181, q = 313`) ; `Q ∤ q^2 + q + 1` pour `q ∣ (Q-1)/4` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `Q = 13, q = 3`) ; `1 < K(1/N)` pour `N = 1..4` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `N = 1` faux) ; Miracle Produit sur `S_1^s` couplé à `P.s < p^α / v^2` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : donne `v < p^{α/4}`).
- **Action suivante proposée** : laisser `V9` clos (`proved`) ; attaquer en Track B les congruences modulaires/Eisenstein couplées sur `S_1^s` et le cas résiduel `α = 5, p % 3 = 2` (`W ≤ 24`).

---

## Blocage 3 — `T18 / V9 (Frontière Axe 4 — [CONJECTURE / NON PROUVÉ]) : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant inconditionnellement le levier `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T18 + V9` est **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) (`16/16` `#print axioms` purs) & [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`3/3` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : `2 621 440 * rad^8 < n^5`, `2^21 * rad^8 < n^5` (`33 550 336 < n`), destruction `H2a` à `31/50`, dichotomie `327 * K^4`, mur LP `ℚ` `5/8`.
  2. [AssemblyStatusV9.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV9.lean) — **`[PROUVÉ LEAN]`** : propage intégralement `2 621 440 * rad^8 < n^5`, `(radical n)^50 < n^31` (sur `5 ≤ α`), et la dichotomie `327 * K^4` en Volet 0, Volet A et Volet B.
  3. [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (`exit 0`, `6/6` batteries PASS) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : après destruction de `H2a` et fermeture de `6/7` sous-branches `C2`, dépasser globalement `5/8` exige une minoration en puissance de `n` de `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)`.
- **Tentatives écartées** : viser `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `8 589 869 056 = 2^16 * 131071`).
- **Action suivante proposée** : laisser `T18` et `V9` clos (`proved`) ; poursuivre en Track B l'étude de la feuille `C1 / C2(2d-iii, e_t = 1)`.

---

## Blocage 4 — `T23 / V9 (Frontière Axe 3 — [CONJECTURE / NON PROUVÉ]) : Exposants uniformes premiers e_q ∈ {6, 8, 9, 11, 14, 15} (2e + 1 premier)`

- **Sous-problème visé** : éliminer inconditionnellement (`100 % ℕ`) les 6 exposants uniformes restants `e_q ≤ 15` où `2 e_q + 1 = ℓ ∈ {13, 17, 19, 23, 29, 31}` est premier (`M^{12}, M^{16}, M^{18}, M^{22}, M^{28}, M^{30}`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(les 4 cas composites `e_q ∈ {10, 12, 16, 17}` + 3 classes infinies `mod 21, 33, 35` sont **100 % `[PROUVÉ LEAN]`** et intégrés dans `V9`)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `SteuerwaldExtended.lean`, `EvenExponentsObstructions.lean`, `KanoldUniformExponents.lean`, `KanoldUniformExponentsV2.lean` (`T23`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferment `e_q ∈ {1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17}` (`11` exposants uniformes) + 3 classes infinies `mod 21, 33, 35`.
  2. [AssemblyStatusV9.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV9.lean) (`Thm 1, 6, 8`) — **`[PROUVÉ LEAN]`** : intègre toutes les classes et éliminations `T23` en Volet 0, Volet B et dans `descartesSpoof_assembly_status_v9_filter`.
  3. [sprint_40_trackA_v9_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_40_trackA_v9_verify.py) (`exit 0`, `4/4` batteries PASS) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : quand `2 e + 1 = ℓ` est premier, seul `Φ_ℓ(q)` (degré `ℓ - 1 ≥ 12`) est disponible ; les valeurs `Φ_ℓ(ℓ)` dépassent `10^14` et comportent très peu de facteurs premiers `< 2 × 10^6` congrus à `3 (mod 4)`, empêchant d'atteindre `cap + 1` sans certificats Pocklington multi-étages `> 2^40` ni branchement `P.p = r` pour `r ≡ 1 [4]`.
- **Tentatives écartées** : recherche zéro-branchement pure (`r < 2 × 10^6`, `r ≡ 3 [4]`) sur `e_q ∈ {6, 8, 9, 11, 14, 15}` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : s'arrête à `0/20` en `e = 9`, `0/32` en `e = 15`, `2/18` en `e = 8`, `2/24` en `e = 11`, `5/14` en `e = 6`, `5/30` en `e = 14`).
- **Action suivante proposée** : laisser `T23` et `V9` clos (`proved`) ; explorer ultérieurement en Track B `e_q = 6` (`σ(13^12) = 53 · 264031 · 1803647`, Pocklington `powModFuelK6 64`) et/ou `e_q ∈ {25, 31}`.
