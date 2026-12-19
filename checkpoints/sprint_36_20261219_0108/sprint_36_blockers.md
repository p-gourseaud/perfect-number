# Rapport de blocages — Sprint 36 (Cycle 62)

- **Horodatage** : `2026-12-19T01:06+01:00` (`2026-12-19T00:06Z`)
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Aucune rotation déclenchée au Sprint 36** :
    - Le blocage de formalisation **`T18`** du Sprint 35 (`sprints_bloques = 1`) est **100 % résolu** via [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`sprints_bloques : 1 → 0`, statut `in-progress → proved`, Gate 1 & Gate 2 `PASS`, contrôle hôte `statut Lean = 1`, `19/19` `#print axioms` purs).
    - Le blocage exploratoire **`T20`** du Sprint 35 (survivants quadratiques à `ω(d) = 5` & timeout sonde Lean `T20`) est **100 % résolu** en Track B : pré-vol `T20` Bloc 1 `4/4 PASS` (`11.99 s`) et percée **`T21`** (`LockCEoOneAllKComplete.lean`, `8/8 PASS` en `17.33 s`) fermant **tout `k = ω(d) ≤ K_d`** d'un seul coup.
    - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  - Les trois entrées ci-dessous recensent exclusivement les **frontières mathématiques ouvertes** restantes (`sprints_bloques = 0`).

---

## Blocage 1 — `T18 (Frontière Axe 4 — [CONJECTURE / NON PROUVÉ]) : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant inconditionnellement le levier `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(le périmètre Lean `T18` est **100 % clos et audité `[PROUVÉ LEAN]`**)*.
- **Compteur de stagnation** : `sprints_bloques = 0` *(compteur de formalisation `T18` réinitialisé `1 → 0` au Sprint 36)*.
- **Chaîne déductive atteinte** :
  1. `odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H`, `odd_perfect_radical_master_dichotomy_v4`, `odd_perfect_radical_single_lever_v4` et `odd_perfect_radical_pow_eight_tight_v4` (`2 621 440 * rad^8 < n^5 ∧ 2^21 * rad^8 < n^5`) dans [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) (`16/16` `#print axioms` purs) — **`[PROUVÉ LEAN]`**.
  2. `perfect_radical_pow_eight_tight_v4_all_perfect` (`33 550 336 < n`, optimalité `8 589 869 056`), `klurman_v4_lp_wall_and_h2a_broken_certificates` (`6` cas LP `ℚ` brisant `H2a` à `31/50` et mur `5/8` vs `123/200`) et `descartesSpoof_radical_regime_tight_v4_filter` dans [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`3/3` `#print axioms` purs) — **`[PROUVÉ LEAN]`**.
  3. [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (Batteries B1–B6, `0.037 s`, `0 float`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : après destruction de `H2a` et fermeture de `6/7` sous-branches `C2`, dépasser globalement `5/8` exige une minoration en puissance de `n` de `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)` (mur LP `5/8` prouvé exactement dans `klurman_v4_lp_wall_and_h2a_broken_certificates`).
- **Tentatives écartées** : viser `2^22 * rad(n)^8 < n^5` pour tous les parfaits `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** par `8 589 869 056 = 2^16 * 131071`, où `n^5 < 2 097 201 * rad^8 < 2^22 * rad^8`).
- **Action suivante proposée** : laisser `T18` clos (`proved`), basculer Track A sur **`T19`**, et confier à Track B (Front 3 Sprint 37) l'exploration d'améliorations constantes/exposants sur la feuille `C1 / C2(2d-iii, e_t = 1)`.

---

## Blocage 2 — `T19 (Frontière Volet A/B Verrou B — [CONJECTURE / NON PROUVÉ]) : Fermeture complète de ResLockBNot3 / ResLockBAlphaGe17 sans JointRadicalBound ni borne |S_p| ≤ K_p`

- **Sous-problème visé** : prouver sous `EffectiveABC` seul (Volet A, `0 Poly = 0`) la finitude de `5 ≤ P.α ∧ P.m < P.p ^ P.α` (ou une minoration non constante `|S_p| ≥ c · P.α`), et lever la dépendance dimensionnelle `|S_p| ≤ K_p` dans `JointRadicalBoundStmt`. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0` (`5/5` sondes Lean `-DwarningAsError=true` validées au Sprint 35, prêt Track A).
- **Chaîne déductive atteinte** :
  1. `LockBTightBounds.lean` + `LockBAlphaFiveAndPadicTight.lean` + `LockBAlphaFiveJointRadical.lean` (`α = 5` fermé à `100 %` en Volet B, `3 ≤ |S_p| ≤ 5` et `v_p ≤ 2` en Volet A à `α = 5`) — **`[PROUVÉ LEAN]`**.
  2. [sprint_34_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_34_trackB_dag.md) (`15` thms publics) + `5/5` scripts exacts PASS + **`5/5` sondes Lean `PASS`** (`Probes 1–4` + [sprint_35_trackB_t19_probe5_fix.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t19_probe5_fix.py)) : Réciprocité Cyclotomique Quadratique pure `ℕ`, Réciprocité-*abc* `3 + X^2 = 4 L p^a` (`0` hausse `B`), `3 ≤ |S_p|` sur `ResLockBNot3`, `4 ≤ |S_p|` sur `ResLockBAlphaGe17`, `v_p = 2 → e_q ≤ 2` à `α = 5`, `5 ≤ |S_p|` dès `17 ≤ α, p ≡ 2 [3]`, et upgrade JRB `(p^α)^7 < m^4` / `(p^α)^11 < m^6` — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : en Volet A, chaque équation *abc* 3-termes ne couple qu'un unique premier `q ∈ S_p` à `p^α` (plafond linéaire `v_p ≤ c · α`, minoration constante sur `|S_p|`) ; en Volet B, la constante `C(k, η)` et le polynôme `Poly_k` de `JointRadicalBoundStmt` dépendent de la dimension `k`.
- **Tentatives écartées** : élimination `p^2 ∤ q^2+q+1` à `α = 5` par Euler-*abc* seul (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `p = 181, q = 313`) ; `Q ∤ q^2+q+1` pour `q ∣ (Q-1)/4` sans exception (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `Q = 13, q = 3`) ; majoration naïve `3α - 50 ≥ α` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `α ∈ {17, 21}`).
- **Action suivante proposée** : formaliser **`T19` (`LockBGeneralAlphaDeep.lean`, 15 thms publics en 2 passes)** en Track A Sprint 37, puis formaliser **`T21`** et consolider **`AssemblyStatusV8.lean`** (`T17 + T18 + T19 + T21`).

---

## Blocage 3 — `T21 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever la borne K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (unique frontière résiduelle désormais commune aux **5/5** verrous de Volet B). Statut : **`[CONJECTURE / NON PROUVÉ]`**. *(Le Blocage 2 de Sprint 35 — survivants quadratiques à `ω(d) = 5` et timeout sonde Lean `T20` — est **100 % RÉSOLU** au Sprint 36 !)*
- **Compteur de stagnation** : `sprints_bloques = 0` (`T21` prêt Track A en 1 passe après `T19`, `8/8` sondes Lean `PASS` en `17.33 s`).
- **Chaîne déductive atteinte** :
  1. `LockCJointRadicalTight.lean` (`3A`), `LockCEoGeThreeComplete.lean` (`3E+`), `LockCEoTwoComplete.lean` (`3F`/`3F-Mod`), [LockCEoOneDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneDeep.lean) (`T17-D` Cas A tout `k`) — **`[PROUVÉ LEAN]`** : ferment `5 ≤ P.α ∧ k ≤ K_d`, `P.α = 1 ∧ 2 ≤ e₀ ∧ k ≤ K_d`, et Cas A `e₀ = 1` tout `k`.
  2. [sprint_36_trackB_t21_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t21_exact_verify.py) (`exit 0`, `0.179 s`, `5/5` batteries PASS, `22 621` configs combinatoires) & [sprint_36_trackB_t20_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t20_lean_probes.py) (`exit 0`, `11.99 s`, `4/4` `#print axioms` purs) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  3. [sprint_36_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_36_trackB_dag.md) & [sprint_36_trackB_t21_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_36_trackB_t21_lean_probes.py) (`1 535` l. Lean, `exit 0` en `17.33 s` sous `-DwarningAsError=true`, `0 sorry`, `0 instance`, `2/2` `rfl` PASS, **`8/8` `#print axioms` purs**) — **`[ESQUISSE COMPLÈTE]`** : ferme `100 %` de Cas B `e₀ = 1` pour **tout `k : ℕ`** (`rad(d) < 2^44 M^18`) et **`100 %` de `OddPerfect` pour tout `omega P.index ≤ K_d`** (`odd_perfect_bounded_omega_d_complete_of_joint_radical`, zéro `Poly_plane`, renforcement strict de Dickson–Nielsen `ω(n) ≤ K` vers `ω(P.index) ≤ K_d`).
- **Point de rupture (le « mur »)** : dans `Assumptions.JointRadicalBoundStmt` (`ExternalConjectures.lean:126`), la quantification `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` ne fournit aucune borne effective sur `C(k, η)` ni sur `deg(P_k)` en fonction de la dimension `k`, et chaque application fixe `k = omega P.index`. Sans borne a priori `omega P.index ≤ K_d` (ni borne sur `omega P.index`), on ne peut pas passer de `∀ K_d, ∃ B(K_d), (ω(d) ≤ K_d → n < B(K_d))` à une borne uniforme indépendante de `ω(d)`.
- **Tentatives écartées** :
  - Poursuivre l'approche cas-par-cas `T20` Blocs 2–4 (`ω(d) = 4`, puis `ω(d) = 5` en `Fin (k + 2)`) sur `mixedEq2EvalPoint` seul : **rendu obsolète (`[SUPERSÉDÉ]`)** — `mixedEq2EvalPoint` perdait le signe négatif sur `γ_g` (créant les faux survivants `k = 5` `W1 = 17/6`, `W2 = 5/2`) ; conserver `g` dans `stdDPoint` ([LockCJointRadical.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCJointRadical.lean#L338-L344)) ferme **tout `k : ℕ`** en `17 s` de Lean sans `Fin (k + 2)`.
  - Borner `n` uniformément en `k` par `BakerExplicitABCStmt` sur l'unique équation `Eq2` à `e₀ = 1` : **`[RÉFUTÉ + CONTRE-EXEMPLE]`** — `c₀ = 2 g (q₀ - 1) P.s P.v^2 ≈ g q₀^3` alors que `rad(a₀ b₀ c₀) ≥ a₀ q₀ (q₀ - 1) ≈ g q₀^3 ≥ c₀` (qualité *abc* `< 1` même à `ω = 3`).
- **Action suivante proposée** :
  1. **Track A** : formaliser `T19` (`LockBGeneralAlphaDeep.lean`), puis **`T21`** (`LockCEoOneAllKComplete.lean`, 1 passe, + optionnel `T20` Bloc 1 `CyclotomicReciprocityAndPurePower.lean`), puis consolider **`AssemblyStatusV8.lean`** (`ω(d) ≤ K_d` 100 % clos en Volet B, zéro `Poly_plane`).
  2. **Track B (Sprint 37)** : pivoter hors `ω(d) ≤ K_d` Volet B vers **Volet A (`EffectiveABC` seul, `0 Poly = 0`)** (`T20` Bloc 1 + `T19` sur `ResLockCOmegaGe3GGt1V7` / `ResLockBAlpha5V7`), **Axe 3** (`KanoldUniformExponents` Passe 3 : `e_q ∈ {6, 8, 10}`) et **Axe 4** (feuille `C1 / C2`).
