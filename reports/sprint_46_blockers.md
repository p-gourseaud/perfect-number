# Rapport de blocages — Sprint 46 (Cycle 72)

- **Horodatage** : `2026-12-19T05:31:20+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **`T26a`**, **`T26b`** et **`T26c`** ayant été validés et committés au Sprint 45 (`1589b54`, `72` modules, `7 857` jobs), ils passent en **`proved` (`sprints_bloques = 0`)**.
  - **`T27`** (`LockCEoOneOmegaThreeB5Bounds.lean` + `LockCEoOneOmegaThreeB5Complete.lean`) a subi son **premier rollback hôte** au Sprint 46 (`statut Lean = 0`, `LockCEoOneOmegaThreeB5Bounds.lean` compilé, `11` erreurs tactiques locales dans `LockCEoOneOmegaThreeB5Complete.lean`) : **`in-progress`, `sprints_bloques = 1`** *(seuil de rotation `2` non atteint ; dernier essai alloué au Sprint 47 avant rotation obligatoire vers `T28` / `T24a`)*.
  - **`T5`** et **`T24`** (monolithique) demeurent archivés en `blocked` (`sprints_bloques = 2`).
  - Les **5 sections** ci-dessous consignent le blocage Lean actif **`T27`** (Blocage 1), la nouvelle frontière Volet A `ω(d) = 3` **`T28`** (Blocage 2), et les **3 murs structurels transversaux** (`[CONJECTURE / NON PROUVÉ]`, Blocages 3–5).

---

## Blocage 1 — `T27 (Volet A ω(d) = 3, e₀ = 1 — Scission B5) : Rollback hôte sur 11 erreurs tactiques dans LockCEoOneOmegaThreeB5Complete.lean`

- **Sous-problème visé** : formaliser la clôture `100 %` de la 5e scission **`B5`** (`q₀ % 3 = 1, d.pf = {q₀, q₁, 3}, c₀ = 0, d₀ = 1, f₀ = 1`) sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`, `N = 480`, `rad(P.index) < K(1/480)^317 ≤ M₄₈₀^745`), fermant totalement `P.α = 1 ∧ ω(P.index) = 3 ∧ e₀ = 1` dans `ResLockCOmegaGe3G1V10` et `ResLockCOmegaGe3GGt1V10`. Statut : **`[BLOQUÉ LEAN]`** *(mathématiquement **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** ; Lemme Nucléaire + trichotomie pure `ℕ` déjà **`[PROUVÉ LEAN — SONDE PASS]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 1` *(Sprint 46 : premier rollback hôte ; rotation obligatoire si encore bloqué en Sprint 47)*.
- **Chaîne déductive atteinte** :
  1. [sprint_45_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_45_trackB_dag.md), [sprint_45_trackB_b5_exact_audit.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_45_trackB_b5_exact_audit.py) & [sprint_45_trackB_master_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_45_trackB_master_verify.py) (`33 ms`, `6/6` batteries PASS, `0 float`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : tous les exposants `N = 480` (`max = 317 ≤ 745`, marge `+428`).
  2. [sprint_45_trackB_b5_pure_nat_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_45_trackB_b5_pure_nat_probe.py) (`exit 0`, `17.94 s`, `-DwarningAsError=true`, `3/3` axiomes purs) — **`[PROUVÉ LEAN — SONDE PASS]`** : `sigma_prime_pow_ne_three_pow`, `b1_and_b4_impossible_pure_nat` et `b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy`.
  3. Au Sprint 46, la moitié **`LockCEoOneOmegaThreeB5Bounds.lean`** a passé le contrôle ciblé `lake env lean` hôte sans erreur avant le rollback global déclenché par `LockCEoOneOmegaThreeB5Complete.lean`.
- **Point de rupture (le « mur »)** : **`11` erreurs tactiques locales** dans `strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean` (lignes `509, 524, 554, 601, 612, 619, 626, 653, 723, 728, 729`, voir [lean_run_20261218_2009.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_2009.log)) :
  - `linarith` échoue (l. `509, 554, 723`) car `1 + (r - 1) * (q₀ * q₁ ^ f₁) = r ^ (4 + 1)` vs `1 + (r - 1) * q₀ * q₁ ^ f₁ < r ^ 5` diffère par associativité (`mul_assoc` manquant).
  - `▸` invalide sur `hABC_eq : B_g + W_g = A_g` (l. `524`) au lieu d'un `rw [← hABC_eq]`.
  - **`maximum recursion depth has been reached`** (l. `612` et `626`) lors de la normalisation algébrique d'exposants élevés (`K0 ^ 109572 * (Q^963 * Y^963) * Y^1924 = ...`, résoluble en `O(1)` par `pow_add` / `pow_mul` / `mul_assoc` + `ring_nf` ciblé plutôt que `ring` sur de grands exposants ou `simp` profond).
  - `omega` non linéaire (l. `728`) et `rewrite` ne trouvant pas `Q` déjà déplié en `q₁ ^ (2 * e₁ + 1)` (l. `729`).
- **Tentatives écartées** : écrire tout `B5Complete` d'un bloc sans compiler tranche par tranche sous `-DwarningAsError=true` avant `T-7 min` (`IMP-11`), ce qui a provoqué la perte par rollback de `LockCEoOneOmegaThreeB5Bounds.lean` pourtant déjà vert !
- **Action suivante proposée** : en Sprint 47 Track A (dernier sprint avant rotation), **valider et exporter d'abord `LockCEoOneOmegaThreeB5Bounds.lean`** (ou utiliser `pow_add_eq`/`pow_mul_eq` + `mul_assoc` pour zéro `maxRecDepth` dans `LockCEoOneOmegaThreeB5Complete.lean`), compiler chaque bloc `≤ 250` l. sous `-DwarningAsError=true` et appliquer strictement la porte de quarantaine **`T-7 min`** (`IMP-11`) afin de ne jamais perdre un fichier vert.

---

## Blocage 2 — `T28 (Volet A ω(d) = 3 au-delà de e₀ = 1) : Finalisation sonde Lean / DAG & murs résiduels e₀ = 2 et (e₀ = 3, e₁ = e₂ = 3)`

- **Sous-problème visé** : (a) achever la sonde Lean et le DAG de **`T28`** (`100 % e₀ = 4, q₀ = q_max`, `e₀ = 3, q₀ = q_max` sur `e₂ ∈ {3, 4}`, et Secteur 2 `q₀ < q_max, e_max = 1` à coût nul sur `hR_v10` — statut **`[VÉRIFIÉ NUMÉRIQUEMENT]` / `[ESQUISSE COMPLÈTE]`**), et (b) résoudre les poches résiduelles `ω(d) = 3` (`e₀ = 2, q₀ = q_max`, tuple unique `(e₀ = 3, e₁ = 3, e₂ = 3, a₂ = 1, b₁ = 2)`, `e₀ = 3, e₂ ∈ {1, 2}`, et Secteur 2 `v = 0, u = 1, a₀ = 2, a_b ≥ 3` — statut **`[CONJECTURE / NON PROUVÉ]`**).
- **Compteur de stagnation** : `sprints_bloques = 0` *(nouvelle piste ouverte en Track B au Sprint 46)*.
- **Chaîne déductive atteinte** :
  1. [sprint_46_trackB_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_exact_verify.py) (`exit 0`, `17.4 ms`, `5/5` batteries `PASS`, `2 068` nœuds AST, `0 float`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : Blocs 1–5 de `T28` tous sous `hR_v10` (marge `> 0`, zéro hausse `R` ni `B`).
  2. [sprint_46_trackB_deep_test.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_deep_test.py), [sprint_46_trackB_test2.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_test2.py) & [sprint_46_trackB_test3.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_test3.py) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : `Case 3A` (`e₀ = 3, e₂ ≥ 2`), `49 ∤ Φ₇(σ(7^(2e)))`, et 0 solution première `q₁ < 5 000` à `q₁^2 σ(q₁^6) = q₂ σ(q₂^6)`.
  3. [sprint_46_trackB_t28_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_t28_lean_probe.py) (`896` l.) — **`[ESQUISSE COMPLÈTE]`** : prototype Lean des Blocs 1–3 interrompu avant exécution.
- **Point de rupture (le « mur »)** :
  - **Opérationnel (Sprint 46)** : Track B a atteint `print_timeout 25m0s` (`code=3`) juste après avoir corrigé la signature `q₀ ∣ P.v → g = q₀^2 - q₀ - 1` dans la sonde Lean, avant d'exécuter `lake env lean --stdin` et de rédiger `proofs_or_notes/track_b/sprint_46_trackB_dag.md`.
  - **Mathématique** : en Secteur 2 `(v = 0, u = 1, a₀ = 2, a_b ≥ 3)`, `x₀ + x_b = (4 e_b + 2)/(4 e_b + a_b) → 1` quand `e_b → ∞` interdit une borne uniforme à `N` fixe ; pour `e₀ = 3`, le tuple unique `(e₁ = 3, e₂ = 3, a₂ = 1, b₁ = 2)` équivaut à `q₁^2 σ(q₁^6) = q₂ σ(q₂^6)` dont la qualité *abc* directe est trop serrée ; pour `e₀ = 2, q₀ = q_max, g = 1`, un mur de qualité *abc* subsiste.
- **Tentatives écartées** :
  - Déduire `¬ (q₀ ∣ P.v)` de `g < q₀^2` seul (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `q₀ = 7, e₀ = 2, g = 41 < 49`, `σ(7^4) ≡ 8 ≡ -41 [49]`).
  - Borne uniforme à `N` fixe sur Secteur 2 `(v = 0, u = 1, a₀ = 2, a_b ≥ 3)` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `e_b = 100, a_b = 3 ⇒ x₀ + x_b = 402/403`).
  - Borne générique `N = 480` sur `e₀ = 3, e₂ = 3, b₁ ∈ {2, 3}` sans borner `e₁ ≤ 6` via `LockCEoThreeFourTight` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : marges `-737` et `-6`).
- **Action suivante proposée** : en Sprint 47 Track B, achever et compiler la sonde [sprint_46_trackB_t28_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_t28_lean_probe.py) (`#print axioms` purs) et rédiger `proofs_or_notes/track_b/sprint_47_trackB_t28_dag.md` (prêt pour Track A dès clôture de `T27`, scindé en modules `≤ 1 400` l.).

---

## Blocage 3 — `T21 / V10 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (mur unique commun aux **5/5** verrous résiduels Volet B de [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean)). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockCEoOneAllKComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean) (`T21`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `100 %` de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`).
  2. [LockCEoOneGOneVoletADeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneGOneVoletADeep.lean) (`T25a`) & [LockCEoOneOmegaThreeVoletAComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeVoletAComplete.lean) (`T26a`) — **`[PROUVÉ LEAN]`** : `sum_pure_v ≤ 1` et `2 * P.v^2 < q₀^2` pour **tout `g ≥ 1`** et **tout `ω(d) ≥ 1`** en `100 % ℕ`.
  3. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : aligne les `5` verrous Volet B sur `K_d < omega P.index`.
- **Point de rupture (le « mur »)** : `Assumptions.JointRadicalBoundStmt` quantifie `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` sans contrôle effectif en `k` sur `C(k, η)` ni `deg(P_k)`, figeant chaque invocation à `k = omega P.index`.
- **Tentatives écartées** : approche cas-par-cas `T20` Blocs 2–4 en `Fin (k + 2)` (**`[SUPERSÉDÉ]`** par `T21`) ; borne uniforme en `k` par `BakerExplicitABCStmt` sur `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : qualité *abc* `< 1`).
- **Action suivante proposée** : conserver `V10` clos (`proved`) ; une fois `T27` clos, intégrer `T26 + T27` dans `AssemblyStatusV11.lean` et chercher des invariants indépendants de `ω(d)` en Volet A.

---

## Blocage 4 — `T19 / T22 / V10 (Frontière Volet A Verrou B — [CONJECTURE / NON PROUVÉ]) : Dominance S_1^s (P.p % 12 = 1) & α = 5, p % 3 = 2 sous EffectiveABC seul`

- **Sous-problème visé** : sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), fermer en Verrou B la concentration dans `S_1^s` (`P.p ≡ 1 [12]`, `|S_1^s| ≥ 3` / `≥ 4`) et `α = 5, p % 3 = 2` (`W ≤ 24`, `3 ≤ |S_p|`) sur `ResLockB*V10`. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean) (`T22`, `10/10` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : élimine `100 %` de `P.p % 3 = 2` pour `9 ≤ P.α` sous `EffectiveABC` seul, prouve la dominance `S_1^s` et force `W ≤ 24` à `α = 5`.
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : propage `T22` à coût `B` nul dans `ResLockB*V10`.
- **Point de rupture (le « mur »)** : chaque équation *abc* 3-termes `q^2 + q + 1 = L_q p^{a_q}` plafonne `a_q ≤ α/3 + O(1)`, compatible avec `∑ a_q ≈ α` dès `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`).
- **Tentatives écartées** : réciprocité `Φ₅` sur `D * q = p^2 ± p + 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**, `D ≫ p^{1/4}` insuffisant) ; `p^2 ∤ q^2 + q + 1` sur `P.u` (`p = 181, q = 313`) ; `Q ∤ q^2 + q + 1` (`Q = 13, q = 3`).
- **Action suivante proposée** : après clôture de `T27` (et `V11`), reprendre la scission **`T24a` / `T24b`** (`OmegaIndexLeTwoCore.lean` ≤ `1 500` l. incluant le Split-Miracle `α = 5 ∧ p % 3 = 2`) et explorer des couplages multi-composantes sur `S_1^s`.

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
- **Action suivante proposée** : laisser `T18` et `T25b` clos (`proved`) ; réserver les pistes Axe 3/4 à des sprints ultérieurs (exposants composites `e_q ∈ {64, 73}` ou Pocklington multi-étages sur `e_q = 6`) une fois **`T27`** et **`T28`** consolidés.
