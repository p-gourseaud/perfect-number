# Rapport de blocages — Sprint 43 (Cycle 69)

- **Horodatage** : `2026-12-19T04:04+01:00` (`2026-12-19T03:04Z`)
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **`V10`** (`AssemblyStatusV10.lean`) a été menée à terme sans blocage (`proved`, `sprints_bloques = 0`, Gate 1 & Gate 2 `PASS`).
  - **`T24`** (`OmegaIndexLeTwoComplete.lean` monolithique) et **`T5`** demeurent archivées en `blocked` (`sprints_bloques = 2`), avec deux créneaux de reprise scindés prêts en `todo` (`T24a`, `T24b`).
  - Les quatre entrées ci-dessous consignent les **4 murs mathématiques ouverts** (`[CONJECTURE / NON PROUVÉ]`, `sprints_bloques = 0`), actualisés après intégration dans `AssemblyStatusV10.lean`.

---

## Blocage 1 — `T21 / T25a / V10 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (mur unique commun aux **5/5** verrous résiduels Volet B de `AssemblyStatusV10.lean`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockCEoOneAllKComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean) (`T21`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `100 %` de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`).
  2. [LockCEoOneGOneVoletADeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneGOneVoletADeep.lean) (`T25a`, `7/7` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : élimine `100 % ℕ` `P.s = 1` et borne la somme pur-`v` `≤ 1` à `e₀ = 1, g = 1` pour tout `ω(d) ≥ 1`.
  3. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `Thm 6`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : propage `T25a + T25b` dans les `5` verrous Volet B alignés sur `K_d < omega P.index`.
- **Point de rupture (le « mur »)** : `Assumptions.JointRadicalBoundStmt` quantifie `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` sans contrôle effectif en `k` sur `C(k, η)` ni `deg(P_k)`, figeant chaque invocation à `k = omega P.index`.
- **Tentatives écartées** : approche cas-par-cas `T20` Blocs 2–4 en `Fin (k + 2)` (**`[SUPERSÉDÉ]`** par `T21`) ; borne uniforme en `k` par `BakerExplicitABCStmt` sur `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : qualité *abc* `< 1`).
- **Action suivante proposée** : laisser `V10` clos (`proved`) et rechercher en Track B des invariants indépendants de `ω(d)` pour les cas résiduels.

---

## Blocage 2 — `T19 / T22 / T25a / V10 (Frontière Volet A Verrou B & Verrou C — [CONJECTURE / NON PROUVÉ]) : Dominance S_1^s (P.p % 12 = 1) & Scission 1 + 1 sur ResLockCOmegaGe3G1V10 sous EffectiveABC seul`

- **Sous-problème visé** : sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), fermer (a) en Verrou B la concentration dans `S_1^s` (`P.p ≡ 1 [12]`, `|S_1^s| ≥ 3` / `≥ 4`) et `α = 5, p % 3 = 2` (`W ≤ 24`, `3 ≤ |S_p|`), et (b) en Verrou C la scission **`v_{q₀} = 1 + 1`** sur `ResLockCOmegaGe3G1V10` (`ω(d) = 3, e₀ = 1, g = 1, P.s ≠ 1, q₀ % 12 = 11`) résiduelle après `T25a`. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean) (`T22`) & [LockCEoOneGOneVoletADeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneGOneVoletADeep.lean) (`T25a`) — **`[PROUVÉ LEAN]`** : éliminent `P.p % 3 = 2` pour `9 ≤ P.α`, `P.s = 1` pour `e₀ = 1, g = 1`, et `q₀^2 ∣ σ(q₁^(2e₁))` à `ω(d) = 3, e₀ = 1` sous `EffectiveABC` seul (`N = 24`).
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : propage `T25a` dans `ResLockCOmegaGe3G1V10` / `ResLockCOmegaGe3GGt1V10` via `hR_v10` à coût nul sur `B`.
- **Point de rupture (le « mur »)** :
  - En Verrou B (`S_1^s`) : chaque équation *abc* 3-termes `q^2 + q + 1 = L_q p^{a_q}` plafonne `a_q ≤ α/3 + O(1)`, compatible avec `∑ a_q ≈ α` dès `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`).
  - En Verrou C (scission `1 + 1` sur `ResLockCOmegaGe3G1V10`) : `2 s v^2 = q₀^2 + q₀ + 2` est une conique à paramètre `s ∣ q₁ q₂` variable, et deux composantes à `v_{q₀} = 1` ne donnent que `q₁ q₂ ≲ q₀^{1+ε}` sous *abc* 3-termes seul (une élimination par `N = 480` ou couplage multiplicatif reste à formaliser après validation de DAG Track B).
- **Tentatives écartées** : réciprocité `Φ₅` sur `D * q = p^2 ± p + 1` (`[RÉFUTÉ + CONTRE-EXEMPLE]`, `D ≫ p^{1/4}` insuffisant) ; `p^2 ∤ q^2 + q + 1` sur `P.u` (`p = 181, q = 313`) ; `Q ∤ q^2 + q + 1` (`Q = 13, q = 3`).
- **Action suivante proposée** : attendre le DAG Track B validé sur la scission `1 + 1` (Volet A `ω(d) = 3, e₀ = 1`) et poursuivre l'étude de `S_1^s`.

---

## Blocage 3 — `T18 / V10 (Frontière Axe 4 — [CONJECTURE / NON PROUVÉ]) : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant inconditionnellement le levier `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) & [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`19/19` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : `2 621 440 * rad^8 < n^5`, `2^21 * rad^8 < n^5` (`33 550 336 < n`), destruction `H2a` à `31/50`, dichotomie `327 * K^4`, mur LP `ℚ` `5/8`.
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) — **`[PROUVÉ LEAN]`** : conserve intégralement `T18` dans les Volets 0, A et B.
- **Point de rupture (le « mur »)** : après destruction de `H2a` et fermeture de `6/7` sous-branches `C2`, dépasser globalement `5/8` exige une minoration en puissance de `n` de `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)`.
- **Tentatives écartées** : viser `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `8 589 869 056 = 2^16 * 131071`).
- **Action suivante proposée** : laisser `T18` et `V10` clos (`proved`) ; poursuivre en Track B l'étude arithmétique de la feuille `C1 / C2(2d-iii, e_t = 1)`.

---

## Blocage 4 — `T23 / T25b / V10 (Frontière Axe 3 — [CONJECTURE / NON PROUVÉ]) : Exposants uniformes premiers e_q ∈ {6, 8, 9, 11, 14, 15} (2e + 1 premier)`

- **Sous-problème visé** : éliminer inconditionnellement (`100 % ℕ`) les `6` exposants uniformes restants `e_q ≤ 15` où `2 e_q + 1 = ℓ ∈ {13, 17, 19, 23, 29, 31}` est premier (`M^{12}, M^{16}, M^{18}, M^{22}, M^{28}, M^{30}`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `SteuerwaldExtended`, `EvenExponentsObstructions`, `KanoldUniformExponents`, `KanoldUniformExponentsV2`, `KanoldUniformExponentsV3`, et [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) — **`[PROUVÉ LEAN]`** : ferment **`16`** exposants uniformes `e_q ∈ {1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17, 25, 31, 34, 49, 62}` + `6` classes infinies (`mod 21, 33, 35 [x2], 25, 51`).
- **Point de rupture (le « mur »)** : lorsque `2 e + 1 = ℓ` est premier (`ℓ ≥ 13`), seul `Φ_ℓ(q)` (degré `ℓ - 1 ≥ 12`) est disponible ; sans Pocklington multi-étages `> 2^40` ni séparation explicite `P.p ≠ ℓ` et branchement sur `r ≡ 1 [4]`, les chaînes zéro-branchement s'interrompent avant `cap + 1`.
- **Tentatives écartées** : `e_q = 6` (`2e+1 = 13`) sans Pocklington multi-étages + séparation `P.p ≠ 13` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**) ; recherche zéro-branchement `r < 2 × 10^6, r ≡ 3 [4]` sur `e_q ∈ {6, 8, 9, 11, 14, 15}` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**).
- **Action suivante proposée** : explorer en Track B les exposants composites suivants (ex. `e_q ∈ {64, 73}`) ou des certificats Pocklington multi-étages sur `e_q = 6`.
