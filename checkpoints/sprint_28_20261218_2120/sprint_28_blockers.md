# Rapport de blocages — Sprint 28 (Cycle 54 — Track A)

- **Horodatage** : `2026-12-18T21:13+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim. **Aucune nouvelle rotation ni stagnation sur Track A au Sprint 28** :
  - Track A : **`T15b` (`RadicalRegimeTightV3.lean`) a abouti intégralement (`2 702` l., `10` théorèmes publics, Gate 1 & Gate 2 `PASS`, `lake build` `7 823` jobs `exit 0`) et passe à `proved` (`sprints_bloques = 0`)** ;
  - **`T16` (`AssemblyStatusV7.lean`)** : réunit désormais **`3/3` pré-requis `[PROUVÉ LEAN]`** (`T13a` Passe 2 + `T15a` + `T15b`), mais est volontairement différé au Sprint 29 Track A afin de respecter la marge d'audit obligatoire `>= 5 min` (`IMP-11`) — il reste donc `todo` avec `sprints_bloques = 0` ;
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  *(Note : les scripts exploratoires parallèles `proofs_or_notes/scripts/sprint_28_trackB_*.py` sont traités par la session Track B parallèle et restent hors du périmètre de vérification Track A.)*
  Les trois entrées ci-dessous documentent les murs structurels ouverts (tous de statut `[CONJECTURE / NON PROUVÉ]`).

---

## Blocage 1 — `T18 : Mur structurel LP exact de l'Axe 4 à l'exposant 5/8 = 0.625 (double mur H2a + C1/C2)`

- **Sous-problème visé** : améliorer inconditionnellement l'exposant global de `RadicalRegimeTightV2` / `V3` (`3072 * (radical n)^8 < n^5`, exposant `5/8 = 0.625`) vers un exposant strictement inférieur `5/8 - δ` (ex. `rad(n)^13 < n^8` [`0.6154`] ou `rad(n)^5 < C * n^3` [`0.600`]). Statut : `[CONJECTURE / NON PROUVÉ]` (mur LP exact à `5/8` désormais **`[PROUVÉ LEAN]`** dans `klurman_five_eighths_lp_wall_exact_certificates` de [RadicalRegimeTightV3.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV3.lean) et `[VÉRIFIÉ NUMÉRIQUEMENT]` dans [sprint_27_trackB_radical_v3_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_27_trackB_radical_v3_verify.py)).
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `RadicalRegimeTightV2.lean` (`(radical n)^8 < n^5` inconditionnel) — `[PROUVÉ LEAN]`.
  2. **`T15b` (`RadicalRegimeTightV3.lean`, `2 702` l., `10` théorèmes publics)** : relève la constante globale à **`3072 * (radical n)^8 < n^5`** (`C_max = 3 267` à `10^17`), ferme 3 régimes sous-`5/8` (`52488 * rad^12 < n^7` / `rad^9 < n^5`, `1020 * rad^18 < n^11` sans `N_MIN`, `759375 * rad^5 < n^3` sans `N_MIN`), et prouve `1402843 * P.p^2 < 7082 * P.m^2` (`P.m ≤ 14 * P.p → 2 ≤ v_q(m)`) — **`[PROUVÉ LEAN]`**.
  3. Mur LP exact dans `ℚ` (`klurman_five_eighths_lp_wall_exact_certificates`) : dualité + faisabilité primale prouvant que **deux branches distinctes** (`H2a` et `C1/C2`) atteignent simultanément l'exposant exact **`x_rad = 5/8`** sous les 9 parois multiplicatives connues — **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : double mur logarithmique exact à `x_rad = 5/8` :
  1. **Point primal 1 — Branche H2a (`e = 1, f = 2`)** : `(xp, xm, xq, xr, xrad) = (1/3, 1/3, 1/6, 1/24, 5/8)`, réalisé par la famille quasi-solution `p = q² + q + 1`, `m = q · r² · t₁ · M_T` (`M_T = O(1)`, `q ≈ r⁴ ≈ t₁²`, `h ≈ q² / 2`, `d = q² d'`), qui satisfait toutes les bornes multiplicatives connues (`Acquaah–Konyagin`, `1402843 p² < 7082 m²`, `Dris p < m`, `Zelinsky P₁² P₂² < n` & `P₂⁵ < n`, `8n < d³`, `15 rad(m) ≤ m`, `ω(n) ≥ 6`) avec `n^5 / rad(n)^8 = O(1)`.
  2. **Point primal 2 — Branches C1 & C2 (`e = 1, f = 1`)** : `(xp, xm, xq, xr, xrad) = (1/4, 3/8, 1/8, 1/8, 5/8)`, où `p ≈ n^(1/4)` et `m / rad(m) = n^o(1)`.
  3. **Incompatibilité de tout levier unique** : renforcer `p^3 < c n` vers `p^4 < c n` (`xp ≤ 1/4`) abaisse H2a à `19/32` mais **laisse C1/C2 bloqué à `5/8`** ; inversement, prouver `k = m / rad(m) ≥ n^(1/40)` abaisse C1/C2 à `3/5` mais **laisse H2a bloqué à `5/8`** (car `xr = 1/24 > 1/40`).
- **Tentatives écartées** :
  - Injecter une meilleure constante `C * P.p^3 < n` (`403`, `116467`, `1402843`) pour abaisser l'exposant sous `5/8` : `[RÉFUTÉ + CONTRE-EXEMPLE]` (la pente logarithmique reste `3 * xp ≤ 1`, gain purement multiplicatif `1 → 3 072`).
  - Contraposée `P.m ≤ 15 * P.p → 2 ≤ v_q(m)` : `[RÉFUTÉ + CONTRE-EXEMPLE]` (`7082 * 15² = 1 593 450 > 1 402 843`, seuil maximal exact `14`).
- **Action suivante proposée** : assembler d'abord **`T16` (`AssemblyStatusV7.lean`)** sur Track A au Sprint 29 (`3/3` pré-requis prouvés) ; pour `T18`, une percée ultérieure exige un levier non-multiplicatif couplant simultanément une minoration polynomiale `m / rad(m) ≥ n^δ` et l'exclusion du régime quasi-Dris `p ~ m` en H2a (`σ(r⁴) ∣ d` et `r⁴ t₁² ∣ h`).

---

## Blocage 2 — `T17 : Mur quadratique Volet B en e₀ = 1, 1 < g (14 survivants ω(d) = 3, 5 survivants ω(d) = 4)`

- **Sous-problème visé** : éliminer le dernier exposant `e₀ = 1` en Volet B sous `JointRadicalBoundStmt` seul pour `1 < g` (`hResC_gt1_J` à `k ≤ K_d`) après la clôture complète de `e₀ = 2` ([LockCEoTwoComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoTwoComplete.lean), `[PROUVÉ LEAN]`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `AssemblyStatusV6.lean` (`5` verrous Volet B, plafond `e₀ ≤ 2`) — `[PROUVÉ LEAN]`.
  2. `T15a` (`LockCEoTwoComplete.lean`, `1 695` l., `10` théorèmes publics) : fermeture 100 % de `P.α = 1 ∧ e₀ = 2` (tous `k ≥ 1, g ≥ 1, e_j ≥ 1`) + pont `V7-Bridge` abaissant le plafond Volet B à `e₀ = 1` — `[PROUVÉ LEAN]`.
  3. `T17` (`e₀ = 1, g = 1`) et `e₀ = 1, 1 < g` (Batteries 2–3 de [sprint_26_trackB_e0_two_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py)) : `402/402` premiers `q₀ ∈ (5, 50000)` `≡ 2 [3]`, `12/27` scénarios `ω(d) = 3` + `1` kill pur `ℕ` et `6/11` scénarios `ω(d) = 4` fermés au LP exact `Fraction` — `[VÉRIFIÉ NUMÉRIQUEMENT]` (re-vérifié au Sprint 28 en `0.52 s` / `0.86 s`, `4/4` batteries PASS).
- **Point de rupture (le « mur »)** : dans les **14 survivants `ω(d) = 3`** et **5 survivants `ω(d) = 4`** sans `Eq_ex` (régime quadratique où vit `descartesSpoof`), le système LP exact (`Eq0 + Eq1 + JRB + Eq_i + modulaire`) admet des solutions d'échelle non triviales avec `γ_g ≤ 2` et `∑ α_i ∈ [1, 2]`.
- **Tentatives écartées** : les égalités d'échelle LP seules ne séparent pas ces `14 + 5` régimes quadratiques des constructions de type Pell / `descartesSpoof`.
- **Action suivante proposée** : laisser la consolidation Track B parallèle finaliser le DAG `T17`, tout en lançant **`T16` (`AssemblyStatusV7.lean`)** sur Track A au Sprint 29.

---

## Blocage 3 — `Verrous B/C Volet B : Dépendance dimensionnelle k = ω(d) et |S_p| dans JointRadicalBoundStmt`

- **Sous-problème visé** : supprimer les hypothèses de dimension bornée `ω(d) ≤ K_d` et `|S_p| ≤ K_p` dans les fermetures Volet B (`hResB_gt1_J`, `hResC_g1_J`, `hResC_gt1_J` lorsque `K_d < ω(d)` ou `K_p < |S_p|`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. Fermetures uniformes à dimension bornée `|S_p| ≤ K_p` ([LockBAlphaFiveJointRadical.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean), `[PROUVÉ LEAN]`) et `ω(d) ≤ K_d, 3 ≤ e₀` ([LockCEoGeThreeComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoGeThreeComplete.lean), `[PROUVÉ LEAN]`).
  2. Extension complète à `ω(d) ≤ K_d, e₀ = 2` via `lock_c_bounded_omega_d_e0_two_uniform_bound` dans [LockCEoTwoComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoTwoComplete.lean) (`[PROUVÉ LEAN]`).
- **Point de rupture (le « mur »)** : dans `JointRadicalBoundStmt`, la constante `C(k, η)` et l'hypersurface exceptionnelle `Poly_k : MvPolynomial (Fin k) ℚ` dépendent explicitement du nombre de variables `k`, ce qui empêche toute borne uniforme sur `K_d < ω(d)` ou `K_p < |S_p|` sans hypothèse uniforme en `k`.
- **Tentatives écartées** : passage direct à un sup sur `k : ℕ` non borné (impossible car `k ↦ B_fn k` n'a pas de majorant uniforme garanti par `JointRadicalBoundStmt`, seulement `(Finset.range (K_d + 1)).sup B_fn`).
- **Action suivante proposée** : conserver le paramètre explicite `(K_d, K_p)` dans **`T16` (`AssemblyStatusV7.lean`)** dès le Sprint 29 Track A, tout en exploitant les avancées inconditionnelles `100 % ℕ` de **`T15b` (`RadicalRegimeTightV3.lean`)** désormais `[PROUVÉ LEAN]`.
