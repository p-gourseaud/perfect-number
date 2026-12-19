# Rapport de blocages — Sprint 37 (Cycle 63)

- **Horodatage** : `2026-12-19T01:29+01:00` (`2026-12-19T00:29Z`)
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Aucune rotation déclenchée au Sprint 37** : `sprints_bloques = 0` sur toutes les pistes actives et achevées ; **`T19`** (`LockBGeneralAlphaDeep.lean`, `2 548` l., `15` thms publics) et **`T21`** (`LockCEoOneAllKComplete.lean`, `1 520` l., `2` `@[expose] def` + `8` thms publics) sont désormais **`100 %` `[PROUVÉ LEAN]`** et exportés dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) (`61` modules, `7 835` jobs, `23/23` `#print axioms` purs).
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  - Les trois entrées ci-dessous recensent exclusivement les **murs mathématiques ouverts** (`[CONJECTURE / NON PROUVÉ]`, `sprints_bloques = 0`).

---

## Blocage 1 — `T18 (Frontière Axe 4 — [CONJECTURE / NON PROUVÉ]) : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant inconditionnellement le levier `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T18` est **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) (`16/16` `#print axioms` purs) : destruction de `H2a` sous `rad^50 < n^31`, dichotomie maîtresse `327 * K^4`, `odd_perfect_radical_single_lever_v4` et `odd_perfect_radical_pow_eight_tight_v4` (`2 621 440 * rad^8 < n^5 ∧ 2^21 * rad^8 < n^5`) — **`[PROUVÉ LEAN]`**.
  2. [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`3/3` `#print axioms` purs) : `perfect_radical_pow_eight_tight_v4_all_perfect` (`33 550 336 < n`, optimalité `8 589 869 056`), `klurman_v4_lp_wall_and_h2a_broken_certificates` (`ℚ` : `H2a` brisé à `31/50`, mur `5/8` vs `123/200`) et `descartesSpoof_radical_regime_tight_v4_filter` — **`[PROUVÉ LEAN]`**.
  3. [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (Batteries B1–B6, `0.037 s`, zéro `float`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : après destruction de `H2a` et fermeture de `6/7` sous-branches `C2`, dépasser globalement `5/8` exige une minoration en puissance de `n` de `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)` (mur LP `5/8` prouvé exactement dans `klurman_v4_lp_wall_and_h2a_broken_certificates`).
- **Tentatives écartées** : viser `2^22 * rad(n)^8 < n^5` pour tous les parfaits `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** par `8 589 869 056 = 2^16 * 131071`, où `n^5 < 2 097 201 * rad^8 < 2^22 * rad^8`).
- **Action suivante proposée** : laisser `T18` clos (`proved`), consolider `T17 + T18 + T19 + T21` dans **`AssemblyStatusV8.lean`** au Sprint 38, et poursuivre en Track B la recherche d'améliorations constantes/exposants sur la feuille `C1 / C2(2d-iii, e_t = 1)`.

---

## Blocage 2 — `T19 (Frontière Volet A/B Verrou B — [CONJECTURE / NON PROUVÉ]) : Fermeture complète de ResLockBNot3 / ResLockBAlphaGe17 sans JointRadicalBound ni borne |S_p| ≤ K_p`

- **Sous-problème visé** : prouver sous `EffectiveABC` seul (Volet A, `0 Poly = 0`) la finitude de `5 ≤ P.α ∧ P.m < P.p ^ P.α` (ou une minoration non constante `|S_p| ≥ c · P.α`), et lever la dépendance dimensionnelle `|S_p| ≤ K_p` dans `JointRadicalBoundStmt`. Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T19` est **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `LockBTightBounds.lean` + `LockBAlphaFiveAndPadicTight.lean` + `LockBAlphaFiveJointRadical.lean` (`α = 5` fermé à `100 %` en Volet B, `3 ≤ |S_p| ≤ 5` et `v_p ≤ 2` en Volet A à `α = 5`) — **`[PROUVÉ LEAN]`**.
  2. [LockBGeneralAlphaDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean) (`2 548` l., `15/15` `#print axioms` purs `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 instance`) : Réciprocité Cyclotomique Quadratique pure `ℕ`, Réciprocité-*abc* `3 + X^2 = 4 L p^a` (zéro hausse `B`), `3 ≤ |S_p|` sur `ResLockBNot3V7`, `4 ≤ |S_p|` sur `ResLockBAlphaGe17V7`, `v_p = 2 → e_q ≤ 2` à `α = 5`, `5 ≤ |S_p|` dès `17 ≤ α, p ≡ 2 [3]`, upgrade JRB `(p^α)^7 < m^4` / `(p^α)^11 < m^6` (borne uniforme `C_max^3808`), et pont `assembly_v7_lock_b_general_alpha_bridge` — **`[PROUVÉ LEAN]`**.
  3. [sprint_34_trackB_lockb_deep_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lockb_deep_verify.py) (`6/6` batteries PASS), [sprint_34_trackB_lockb_edgecases.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lockb_edgecases.py) (`7/7` branches PASS) et vérification Gate 2 — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : en Volet A, chaque équation *abc* 3-termes ne couple qu'un unique premier `q ∈ S_p` à `p^α` (plafond linéaire `v_p ≤ c · α`, minoration constante sur `|S_p|`) ; en Volet B, la constante `C(k, η)` et le polynôme `Poly_k` de `JointRadicalBoundStmt` dépendent de la dimension `k`.
- **Tentatives écartées** : élimination `p^2 ∤ q^2+q+1` à `α = 5` sur `P.u` par Euler-*abc* seul (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : témoin Pell `p = 181, q = 313`) ; `Q ∤ q^2+q+1` pour `q ∣ (Q-1)/4` sans exception (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `Q = 13, q = 3`) ; majoration naïve `3α - 50 ≥ α` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `α ∈ {17, 21}`).
- **Action suivante proposée** : intégrer `LockBGeneralAlphaDeep.lean` dans **`AssemblyStatusV8.lean`** au Sprint 38 (à coût zéro sur `B`), et explorer en Track B la réduction de `ResLockB*` sous `EffectiveABC` seul (Volet A).

---

## Blocage 3 — `T21 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever la borne K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (unique mur résiduel désormais commun aux **5/5** verrous de Volet B). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T21` est **100 % `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `LockCJointRadicalTight.lean` (`3A`), `LockCEoGeThreeComplete.lean` (`3E+`), `LockCEoTwoComplete.lean` (`3F`/`3F-Mod`), [LockCEoOneDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneDeep.lean) (`T17-D` Cas A tout `k`) — **`[PROUVÉ LEAN]`** : ferment `5 ≤ P.α ∧ k ≤ K_d`, `P.α = 1 ∧ 2 ≤ e₀ ∧ k ≤ K_d`, et Cas A `e₀ = 1` tout `k`.
  2. [LockCEoOneAllKComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean) (`1 520` l., `2` `@[expose] def` + `8/8` `#print axioms` purs `[propext, Classical.choice, Quot.sound]`, `2/2` `rfl` PASS, `0 sorry`, `0 instance`) : ferme `100 %` de Cas B `e₀ = 1` pour **tout `k : ℕ`** (`rad(P.index) < 2^44 M^18`), puis **`100 %` de `OddPerfect` pour tout `omega P.index ≤ K_d`** (`odd_perfect_bounded_omega_d_complete_of_joint_radical`, zéro `Poly_plane`, renforcement strict de Dickson–Nielsen `ω(n) ≤ K` vers `ω(P.index) ≤ K_d`), et aligne les verrous Volet B sur `K_d < omega P.index` (`assembly_v7_volet_b_all_k_bridge`) — **`[PROUVÉ LEAN]`**.
  3. [sprint_36_trackB_t21_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t21_exact_verify.py) (`exit 0`, `5/5` batteries PASS, `22 621` configs combinatoires) + vérification Gate 2 — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : dans `Assumptions.JointRadicalBoundStmt` (`ExternalConjectures.lean:126`), la quantification `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` ne fournit aucune borne effective sur `C(k, η)` ni sur `deg(P_k)` en fonction de la dimension `k`, et chaque application fixe `k = omega P.index`. Sans borne a priori `omega P.index ≤ K_d` (ni borne sur `omega P.index`), on ne peut pas passer de `∀ K_d, ∃ B(K_d), (ω(d) ≤ K_d → n < B(K_d))` à une borne uniforme indépendante de `ω(d)`.
- **Tentatives écartées** :
  - Approche cas-par-cas `T20` Blocs 2–4 (`ω(d) = 4`, puis `ω(d) = 5` en `Fin (k + 2)`) sur `mixedEq2EvalPoint` seul (**`[SUPERSÉDÉ]`** par `T21` qui conserve `g` dans `stdDPoint` et ferme tout `k : ℕ`).
  - Borner `n` uniformément en `k` par `BakerExplicitABCStmt` sur l'unique équation `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `c₀ ≈ g q₀^3 ≤ rad(a₀ b₀ c₀)`, qualité *abc* `< 1` même à `ω = 3`).
- **Action suivante proposée** :
  1. **Track A (Sprint 38)** : consolider **`AssemblyStatusV8.lean`** (`T17 + T18 + T19 + T21`, clôture `100 %` `ω(P.index) ≤ K_d` en Volet B, zéro `Poly_plane`) + optionnel `T20` Bloc 1 (`CyclotomicReciprocityAndPurePower.lean`).
  2. **Track B (Sprint 38)** : poursuivre l'attaque sur **Volet A (`EffectiveABC` seul, `0 Poly = 0`)**, **Axe 3** (`KanoldUniformExponents` Passe 3) et **Axe 4** (feuille `C1 / C2`).
