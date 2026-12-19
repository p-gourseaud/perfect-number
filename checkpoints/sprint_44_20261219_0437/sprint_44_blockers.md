# Rapport de blocages — Sprint 44 (Cycle 70)

- **Horodatage** : `2026-12-19T04:34+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **`T26`** (`LockCEoOneOmegaThreeVoletAComplete.lean`) a livré **`2 313` lignes compilées (`5` théorèmes publics, `0 sorry`, `0 instance`, `statut Lean = 1`)** + vérification computationnelle `6/6` batteries PASS : avancée décisive → **`in-progress`, `sprints_bloques = 0`** (aucune rotation déclenchée ; finalisation scindée en Sprint 45 pour éviter `IMP-11`).
  - **`T24`** (`OmegaIndexLeTwoComplete.lean` monolithique) et **`T5`** demeurent archivées en `blocked` (`sprints_bloques = 2`), avec `T24a` / `T24b` prêts en `todo`.
  - Les **5 sections** ci-dessous consignent le reste-à-faire opérationnel de **`T26`** (Blocage 1) et les **4 murs mathématiques ouverts** (`[CONJECTURE / NON PROUVÉ]`, Blocages 2–5), actualisés avec la percée `T26` (`B1–B4` fermés, mur `B5` isolé).

---

## Blocage 1 — `T26 (Volet A ω(d) = 3, e₀ = 1 — Fin de formalisation & mur partiel B5) : Reste-à-faire Case III-B / Partie B (B1–B4) / export + famille résiduelle B5`

- **Sous-problème visé** : (a) achever la formalisation Lean, le nettoyage (`warning he1` l. 2039), l'export dans `Strategy/Proofs.lean` et l'audit `#print axioms` de **`T26`** (`100 %` `g = 1 ∨ q₀ % 3 = 2` + `4/5` scissions `B1–B4` de `q₀ % 3 = 1` sous `EffectiveABC` seul à `N = 480`, `0 Poly = 0` — statut **`[ESQUISSE COMPLÈTE]` / `[VÉRIFIÉ NUMÉRIQUEMENT]`**), et (b) décider la 5e scission résiduelle **`B5`** (`q₀ % 3 = 1, 3 ∣ g, d.pf = {q₀, q₁, 3}, q₀ ∤ σ(3^(2e₂)), v_{q₀}(σ(q₁^(2e₁))) = 1, V_pure = 1` — statut **`[CONJECTURE / NON PROUVÉ]`**).
- **Compteur de stagnation** : `sprints_bloques = 0` *(avancée Lean majeure au Sprint 44 : Blocs 0–2 compilés, `2 313` l., `5` thms publics)*.
- **Chaîne déductive atteinte** :
  1. [LockCEoOneOmegaThreeVoletAComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeVoletAComplete.lean) (Blocs 0–2, `2 313` l., `5` thms publics, `0 sorry`, `0 instance`, `lake env lean` `exit 0`) — **`[PROUVÉ LEAN]`** *(avant nettoyage du warning `he1` l. 2039, export et `#print axioms`)* : obstructions pures `ℕ` tout `g ≥ 1` (`sum_pure_v ≤ 1`, `Φ₅/Φ₇/Φ₉`), et fermetures `Case I` (`K^34`), `Case II` (`K^61`), `Case III-A` (`K^61`) à `N = 480`.
  2. [sprint_44_trackB_t26_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_44_trackB_t26_verify.py) (`42 ms`, `6/6` PASS, `0 float`) & [sprint_44_trackB_verify_all.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_44_trackB_verify_all.py) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : `q₀ % 3 = 2, c = 1, e₁ = 2 → q₂ = 31` (`rad < K^51`), `100 %` Partie A (`max = K^107`), `4/5` scissions Partie B `B1–B4` (`max = K^101`).
  3. [sprint_44_trackB_t26_partb_v10_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_44_trackB_t26_partb_v10_probe.py) (`146 KB`) — **`[ESQUISSE COMPLÈTE]`** : prototype Lean de Partie B (`B1–B4`), pont `V10` et filtre anti-*spoof*.
- **Point de rupture (le « mur »)** :
  - **Opérationnel (Sprint 44)** : le budget de `1 500 s` (`25 min`) a interrompu Track A à `2 313` l. (fin Bloc 2, avant `Case III-B`, Partie B, export & Gate 2) et Track B (`code=3`) avant rédaction d'une fiche `proofs_or_notes/track_b/sprint_44_*.md` ; l'avertissement `he1` inutilisé (l. 2039) bloque `-DwarningAsError=true`.
  - **Mathématique (`B5`)** : pour `q₀ % 3 = 1` et `c₀ = 0, d₀ = 1, f₀ = 1`, `r^2 + r + 1 = q₀ q₁^{f₁} 3^{f₂}` (`e_r = 1`) laisse la qualité *abc* `< 1` sur deux familles algébriques (`B5.a` `c₁ ≥ 2, e_r = 1` ; `B5.b` `c₁ = 1, e₁ = 1, e_r = 1, f₁ = 1`).
- **Tentatives écartées** :
  - Empiler Blocs 3–5 dans le même fichier `LockCEoOneOmegaThreeVoletAComplete.lean` déjà à `2 313` l. (risque `IMP-11` / dépassement timeout comme `T24`).
  - Fermeture directe de `B5` par *abc* 3-termes seul (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : familles `B5.a` témoin `q₁ = 11, σ(3^4) = 11^2` et `B5.b` témoin `q₁ = 13, q₀ = 61, 13^2 + 13 + 1 = 3 * 61`).
- **Action suivante proposée** : en Sprint 45 Track A, corriger `he1` (`l. 2039`), exporter et auditer [LockCEoOneOmegaThreeVoletAComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeVoletAComplete.lean) tel quel (`T26a`), puis formaliser la suite dans **2 modules compagnons légers `≤ 1 500` l.** (`T26b` : `Case III-B` + `100 % g = 1 ∨ q₀ % 3 = 2` ; `T26c` : Partie B `B1–B4` + pont `V10` + anti-*spoof*). En Track B, chercher une obstruction cyclotomique/2-adique/modulaire sur `B5.a`/`B5.b`.

---

## Blocage 2 — `T21 / T25a / V10 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (mur unique commun aux **5/5** verrous résiduels Volet B de `AssemblyStatusV10.lean`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockCEoOneAllKComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean) (`T21`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `100 %` de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`).
  2. [LockCEoOneGOneVoletADeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneGOneVoletADeep.lean) (`T25a`, `7/7` `#print axioms` purs) & [LockCEoOneOmegaThreeVoletAComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeVoletAComplete.lean) (`Thm 1`, Bloc 1) — **`[PROUVÉ LEAN]`** : généralisent `sum_pure_v ≤ 1` et `2 * P.v^2 < q₀^2` à **tout `g ≥ 1`** et **tout `ω(d) ≥ 1`** en `100 % ℕ`.
  3. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `Thm 6`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : propage `T25a + T25b` dans les `5` verrous Volet B alignés sur `K_d < omega P.index`.
- **Point de rupture (le « mur »)** : `Assumptions.JointRadicalBoundStmt` quantifie `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` sans contrôle effectif en `k` sur `C(k, η)` ni `deg(P_k)`, figeant chaque invocation à `k = omega P.index`.
- **Tentatives écartées** : approche cas-par-cas `T20` Blocs 2–4 en `Fin (k + 2)` (**`[SUPERSÉDÉ]`** par `T21`) ; borne uniforme en `k` par `BakerExplicitABCStmt` sur `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : qualité *abc* `< 1`).
- **Action suivante proposée** : conserver `V10` clos (`proved`) et rechercher en Track B des invariants indépendants de `ω(d)` (en tirant parti du nouveau `Thm 1` `T26` valable pour tout `g ≥ 1` et tout `ω(d) ≥ 1`).

---

## Blocage 3 — `T19 / T22 / V10 (Frontière Volet A Verrou B — [CONJECTURE / NON PROUVÉ]) : Dominance S_1^s (P.p % 12 = 1) & α = 5, p % 3 = 2 sous EffectiveABC seul`

- **Sous-problème visé** : sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), fermer en Verrou B la concentration dans `S_1^s` (`P.p ≡ 1 [12]`, `|S_1^s| ≥ 3` / `≥ 4`) et `α = 5, p % 3 = 2` (`W ≤ 24`, `3 ≤ |S_p|`) sur `ResLockB*V10`. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean) (`T22`, `10/10` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : élimine `100 %` de `P.p % 3 = 2` pour `9 ≤ P.α` sous `EffectiveABC` seul, prouve la dominance `S_1^s` et force `W ≤ 24` à `α = 5`.
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : propage `T22` à coût `B` nul dans `ResLockB*V10`.
- **Point de rupture (le « mur »)** : chaque équation *abc* 3-termes `q^2 + q + 1 = L_q p^{a_q}` plafonne `a_q ≤ α/3 + O(1)`, ce qui reste compatible avec `∑ a_q ≈ α` dès `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`).
- **Tentatives écartées** : réciprocité `Φ₅` sur `D * q = p^2 ± p + 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**, `D ≫ p^{1/4}` insuffisant) ; `p^2 ∤ q^2 + q + 1` sur `P.u` (`p = 181, q = 313`) ; `Q ∤ q^2 + q + 1` (`Q = 13, q = 3`).
- **Action suivante proposée** : après clôture de `T26`, explorer en Track B la reprise scindée `T24a`/`T24b` (incluant le Split-Miracle `α = 5 ∧ p % 3 = 2`) et des couplages multi-composantes sur `S_1^s`.

---

## Blocage 4 — `T18 / V10 (Frontière Axe 4 — [CONJECTURE / NON PROUVÉ]) : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant inconditionnellement le levier `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) & [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`19/19` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : `2 621 440 * rad^8 < n^5`, `2^21 * rad^8 < n^5` (`33 550 336 < n`), destruction `H2a` à `31/50`, dichotomie `327 * K^4`, mur LP `ℚ` `5/8`.
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) — **`[PROUVÉ LEAN]`** : conserve intégralement `T18` dans les Volets 0, A et B.
- **Point de rupture (le « mur »)** : après destruction de `H2a` et fermeture de `6/7` sous-branches `C2`, dépasser globalement `5/8` exige une minoration en puissance de `n` de `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)`.
- **Tentatives écartées** : viser `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `8 589 869 056 = 2^16 * 131071`).
- **Action suivante proposée** : laisser `T18` et `V10` clos (`proved`) ; poursuivre ultérieurement en Track B l'étude arithmétique de la feuille `C1 / C2(2d-iii, e_t = 1)`.

---

## Blocage 5 — `T23 / T25b / V10 (Frontière Axe 3 — [CONJECTURE / NON PROUVÉ]) : Exposants uniformes premiers e_q ∈ {6, 8, 9, 11, 14, 15} (2e + 1 premier)`

- **Sous-problème visé** : éliminer inconditionnellement (`100 % ℕ`) les `6` exposants uniformes restants `e_q ≤ 15` où `2 e_q + 1 = ℓ ∈ {13, 17, 19, 23, 29, 31}` est premier (`M^{12}, M^{16}, M^{18}, M^{22}, M^{28}, M^{30}`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `SteuerwaldExtended`, `EvenExponentsObstructions`, `KanoldUniformExponents`, `KanoldUniformExponentsV2`, `KanoldUniformExponentsV3`, et [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) — **`[PROUVÉ LEAN]`** : ferment **`16`** exposants uniformes `e_q ∈ {1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17, 25, 31, 34, 49, 62}` + `6` classes infinies (`mod 21, 33, 35 [x2], 25, 51`).
- **Point de rupture (le « mur »)** : lorsque `2 e + 1 = ℓ` est premier (`ℓ ≥ 13`), seul `Φ_ℓ(q)` (degré `ℓ - 1 ≥ 12`) est disponible ; sans Pocklington multi-étages `> 2^40` ni séparation explicite `P.p ≠ ℓ` et branchement sur `r ≡ 1 [4]`, les chaînes zéro-branchement s'interrompent avant `cap + 1`.
- **Tentatives écartées** : `e_q = 6` (`2e+1 = 13`) sans Pocklington multi-étages + séparation `P.p ≠ 13` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**) ; recherche zéro-branchement `r < 2 × 10^6, r ≡ 3 [4]` sur `e_q ∈ {6, 8, 9, 11, 14, 15}` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**).
- **Action suivante proposée** : explorer en Track B les exposants composites suivants (ex. `e_q ∈ {64, 73}`) ou des certificats Pocklington multi-étages sur `e_q = 6`.
