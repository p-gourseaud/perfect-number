# Rapport de blocages — Sprint 29 (Cycle 55 — Track A)

- **Horodatage** : `2026-12-18T21:33+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim. **Aucune rotation ni stagnation sur Track A au Sprint 29** :
  - Track A : **`T16` (`AssemblyStatusV7.lean`) a abouti intégralement (`1 419` l., `6` prédicats `@[expose]`, `8` théorèmes publics, Gate 1 & Gate 2 `PASS`, `lake build` `7 825` jobs `exit 0`) et passe à `proved` (`sprints_bloques = 0`)** ;
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  *(Note : les scripts exploratoires parallèles `proofs_or_notes/scripts/sprint_29_trackB_*.py` sont traités par la session Track B parallèle et restent hors du périmètre de vérification Track A.)*
  Les trois entrées ci-dessous consignent les murs structurels ouverts hérités (tous de statut `[CONJECTURE / NON PROUVÉ]`).

---

## Blocage 1 — `T17 : Mur quadratique Volet B en e₀ = 1, 1 < g (14 survivants ω(d) = 3, 5 survivants ω(d) = 4)`

- **Sous-problème visé** : après l'abaissement officiel du plafond Volet B à **`e₀ = 1`** dans [AssemblyStatusV7.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV7.lean) (`odd_perfect_bounded_of_joint_radical_and_five_locks_v7`, `[PROUVÉ LEAN]`), éliminer le dernier exposant `e₀ = 1` sous `JointRadicalBoundStmt` seul pour `1 < g` (`hResC_gt1_J` à `k ≤ K_d`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `T15a` ([LockCEoTwoComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoTwoComplete.lean)) : fermeture 100 % de `P.α = 1 ∧ e₀ = 2` (tous `k ≥ 1, g ≥ 1, e_j ≥ 1`) — `[PROUVÉ LEAN]`.
  2. **`T16` ([AssemblyStatusV7.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV7.lean), `1 419` l., `8` théorèmes publics)** : intègre le pont `V7-Bridge` et abaisse officiellement le plafond Volet B de `e₀ ≤ 2` à **`e₀ = 1` exact** sur `hResC_g1_J` et `hResC_gt1_J` — **`[PROUVÉ LEAN]`**.
  3. `T17` (`e₀ = 1, g = 1` et `e₀ = 1, 1 < g`, Batteries 2–3 de [sprint_26_trackB_e0_two_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py)) : `402/402` premiers `q₀ ∈ (5, 50000)` `≡ 2 [3]`, `12/27` scénarios `ω(d) = 3` + `1` kill pur `ℕ` et `6/11` scénarios `ω(d) = 4` fermés au LP exact `Fraction` — `[VÉRIFIÉ NUMÉRIQUEMENT]` (re-vérifié au Sprint 29 en `0.52 s` / `0.853 s`, `4/4` batteries PASS).
- **Point de rupture (le « mur »)** : dans les **14 survivants `ω(d) = 3`** et **5 survivants `ω(d) = 4`** sans `Eq_ex` (régime quadratique où vit `descartesSpoof`), le système LP exact (`Eq0 + Eq1 + JRB + Eq_i + modulaire`) admet des solutions d'échelle non triviales avec `γ_g ≤ 2` et `∑ α_i ∈ [1, 2]`.
- **Tentatives écartées** : les égalités d'échelle LP seules ne séparent pas ces `14 + 5` régimes quadratiques des constructions de type Pell / `descartesSpoof`.
- **Action suivante proposée** : attaquer sur Track A dès livraison du DAG Track B validé la formalisation de `e₀ = 1, g = 1` (tous `k ≥ 2`) + les `13` sous-cas `e₀ = 1, 1 < g` déjà fermés (`LockCEoOneDeep.lean`), et explorer des obstructions non-LP sur les `14` survivants quadratiques.

---

## Blocage 2 — `T18 : Mur structurel LP exact de l'Axe 4 à l'exposant 5/8 = 0.625 (double mur H2a + C1/C2)`

- **Sous-problème visé** : améliorer inconditionnellement l'exposant global de `RadicalRegimeTightV3` (`3072 * (radical n)^8 < n^5`, désormais consolidé dans `AssemblyStatusV7.lean`, exposant `5/8 = 0.625`) vers un exposant strictement inférieur `5/8 - δ` (ex. `rad(n)^13 < n^8` ou `rad(n)^5 < C * n^3`). Statut : `[CONJECTURE / NON PROUVÉ]` (mur LP exact à `5/8` `[PROUVÉ LEAN]` dans `klurman_five_eighths_lp_wall_exact_certificates` et consolidé dans `odd_perfect_unconditional_master_summary_v7`).
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `RadicalRegimeTightV3.lean` + `AssemblyStatusV7.lean` : **`3072 * (radical n)^8 < n^5`**, 3 régimes sous-`5/8` (`52488 * rad^12 < n^7` / `rad^9 < n^5`, `1020 * rad^18 < n^11`, `759375 * rad^5 < n^3`), `1402843 * P.p^2 < 7082 * P.m^2`, `8128 < n` optimal, et mur LP `5/8` dans `ℚ` — **`[PROUVÉ LEAN]`**.
  2. Re-vérification [sprint_27_trackB_radical_v3_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_27_trackB_radical_v3_verify.py) (`6/6` batteries PASS en `4.041 s` / `4.416 s`) — `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : double mur logarithmique exact à `x_rad = 5/8` atteint simultanément par **H2a** `(1/3, 1/3, 1/6, 1/24, 5/8)` et **C1/C2** `(1/4, 3/8, 1/8, 1/8, 5/8)` ; aucun levier multiplicatif unique (`xp ≤ 1/4` ou `k ≥ n^(1/40)`) n'abaisse les deux points simultanément.
- **Tentatives écartées** : injecter une meilleure constante dans `C * P.p^3 < n` (`403`, `116467`, `1402843`) ou tester `P.m ≤ 15 * P.p` (`7082 * 15² = 1 593 450 > 1 402 843`) — `[RÉFUTÉ + CONTRE-EXEMPLE]`.
- **Action suivante proposée** : explorer un levier non-multiplicatif couplant minoration polynomiale `m / rad(m) ≥ n^δ` et exclusion du régime quasi-Dris `p ~ m` en H2a (`σ(r⁴) ∣ d` et `r⁴ t₁² ∣ h`), ou exploiter `3072 * rad^8 < n^5` dans `T19` (`GoalNoOddPerfectBelow > 10^17`).

---

## Blocage 3 — `Verrous B/C Volet B : Dépendance dimensionnelle k = ω(d) et |S_p| dans JointRadicalBoundStmt`

- **Sous-problème visé** : supprimer les hypothèses de dimension bornée `ω(d) ≤ K_d` et `|S_p| ≤ K_p` dans les fermetures Volet B de `AssemblyStatusV7.lean` (`hResB_not3_J`, `hResB_alpha_ge17_J`, `hResC_alpha_ge5_J`, `hResC_g1_J`, `hResC_gt1_J`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. Fermetures uniformes à dimension bornée `|S_p| ≤ K_p` (`LockBAlphaFiveJointRadical.lean`) et `ω(d) ≤ K_d` pour `3 ≤ e₀` (`LockCEoGeThreeComplete.lean`) et `e₀ = 2` (`LockCEoTwoComplete.lean`), désormais consolidées dans **`AssemblyStatusV7.lean`** (`odd_perfect_bounded_of_joint_radical_and_five_locks_v7`, plafond `e₀ = 1`) — **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : dans `JointRadicalBoundStmt`, `C(k, η)` et `Poly_k : MvPolynomial (Fin k) ℚ` dépendent explicitement de `k`, bloquant toute borne uniforme lorsque `K_d < ω(d)` ou `K_p < |S_p|`.
- **Tentatives écartées** : passage direct à un sup non borné sur `k : ℕ` (impossible sans hypothèse uniforme en `k` dans `JointRadicalBoundStmt`).
- **Action suivante proposée** : conserver `(K_d, K_p)` en Volet B et concentrer l'effort Track A sur **`T17`** (`e₀ = 1` sous `k ≤ K_d`) et **`T19`** (`GoalNoOddPerfectBelow > 10^17` inconditionnel).
